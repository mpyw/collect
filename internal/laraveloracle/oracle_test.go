//go:build laraveloracle

// Package laraveloracle holds collect to Laravel's LazyCollection. It runs
// third-party code: run it with the network blocked.
package laraveloracle

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"iter"
	"maps"
	"math"
	"math/rand/v2"
	"os"
	"os/exec"
	"slices"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

// requests is how many requests a run makes. Every floor below is met
// many times over at this count.
const requests = 6000

// TestCollectAgreesWithLaravel runs each generated request on Laravel and on
// collect. collect must do exactly what Laravel does, unless one of
// knownDifferences says why not.
func TestCollectAgreesWithLaravel(t *testing.T) {
	g := gen{r: rand.New(rand.NewPCG(6, 13))}
	reqs := make([]request, requests)
	for i := range reqs {
		reqs[i] = g.request()
	}
	laravel := askPHP(t, reqs)

	shapes := map[string]int{}
	seen := map[string]int{}
	reported := 0
	report := func(format string, args ...any) {
		if reported++; reported <= 10 {
			t.Errorf(format, args...)
		}
	}
	for i, req := range reqs {
		for _, s := range shapesOf(req, laravel[i]) {
			shapes[s]++
		}
		got := runCollect(req)
		if got.String() == laravel[i].String() {
			continue
		}
		if d := knownDifferenceOf(req, laravel[i], got); d != nil {
			seen[d.name]++
			continue
		}
		report("collect differs from Laravel on %s\nLaravel: %s\ncollect: %s", req, laravel[i], got)
	}
	if reported > 10 {
		t.Errorf("%d differences in all, the first 10 above", reported)
	}
	for _, d := range knownDifferences {
		if seen[d.name] == 0 {
			t.Errorf("no request showed the known difference %q (%s): the generator no longer reaches it, or it is gone", d.name, d.ref)
		}
	}
	for _, s := range slices.Sorted(maps.Keys(floors)) {
		if shapes[s] < floors[s] {
			t.Errorf("the generator made %d requests of the shape %q, under its floor of %d", shapes[s], s, floors[s])
		}
	}
	t.Logf("%d requests; known differences seen: %v", len(reqs), seen)
}

// knownDifference is a way collect differs from Laravel on purpose, which the
// README lists, or a difference this test found, which an issue tracks.
// applies says whether a request may show it. Then either still says what
// collect and Laravel must agree on even so, or likeLaravel changes each
// method of the request to one that does on collect what Laravel's does, and
// collect must agree with Laravel on that request. So the difference hides
// nothing else, and what the README says of Laravel is checked.
type knownDifference struct {
	name        string
	ref         string
	applies     func(request) bool
	still       func(r request, laravel, got answer) bool
	likeLaravel func(*op)
}

// knownDifferences lists the README's rows that the generator reaches. The
// others are not generated: percentage, a float range, the random methods, and
// the methods of several sources.
var knownDifferences = []knownDifference{
	{
		name: "Skip of a negative count yields every value, where Laravel's skips every value",
		ref:  `README.md, "Differences from Laravel", skip`,
		applies: func(r request) bool {
			return hasOp(r, func(o op) bool { return o.Op == "skip" && o.N < 0 })
		},
		likeLaravel: func(o *op) {
			if o.Op == "skip" && o.N < 0 {
				o.N = math.MaxInt
			}
		},
	},
	{
		name: "Chunk of a size under 1 panics, where Laravel's returns an empty collection",
		ref:  `README.md, "Differences from Laravel", chunk`,
		applies: func(r request) bool {
			return r.End != nil && r.End.Group == "chunk" && r.End.N < 1
		},
		still: func(_ request, laravel, got answer) bool {
			return got.Outcome == "error" && len(yields(laravel)) == 0
		},
	},
	{
		name: "a KeyedCollection's Nth and Multiply keep the keys, where Laravel numbers them again",
		ref:  `README.md, "Differences from Laravel", nth and multiply`,
		applies: func(r request) bool {
			return r.World == "keyed" && hasOp(r, func(o op) bool {
				return (o.Op == "nth" || o.Op == "multiply") && !o.Renumber
			})
		},
		// The keys flow into every later callback that reads them, and into
		// Keys, so any value may differ until collect numbers them again too.
		likeLaravel: func(o *op) { o.Renumber = o.Op == "nth" || o.Op == "multiply" },
	},
	{
		name: "Multiply yields as it reads, where Laravel's reads every value first",
		ref:  `README.md, "Differences from Laravel", multiply`,
		applies: func(r request) bool {
			return hasOp(r, func(o op) bool { return o.Op == "multiply" })
		},
		// On an endless source Laravel never yields. On a list, only the reads
		// differ.
		still: func(r request, laravel, got answer) bool {
			return r.Source.Kind == "endless" || sameButReads(laravel, got)
		},
	},
	{
		name: "SplitIn reads the source once, where Laravel's reads it twice",
		ref:  `README.md, "Differences from Laravel", splitIn`,
		applies: func(r request) bool {
			return r.End != nil && r.End.Group == "splitIn"
		},
		still: func(_ request, laravel, got answer) bool { return sameButReads(laravel, got) },
	},
}

// yields is what the consumer was given, in order, with its answers.
func yields(a answer) []string {
	return slices.DeleteFunc(slices.Clone(a.Events), func(e string) bool { return e == "r" })
}

// sameButReads says whether two runs differ only in their reads.
func sameButReads(a, b answer) bool {
	sameResult := (a.Result == nil) == (b.Result == nil) && (a.Result == nil || *a.Result == *b.Result)
	return slices.Equal(yields(a), yields(b)) && a.Outcome == b.Outcome && sameResult
}

// knownDifferenceOf returns the first known difference that explains how got
// differs from Laravel's run of r, or nil.
func knownDifferenceOf(r request, laravel, got answer) *knownDifference {
	for i, d := range knownDifferences {
		if d.applies(r) && d.explains(r, laravel, got) {
			return &knownDifferences[i]
		}
	}
	return nil
}

// explains says whether d is all that differs, for a request that d applies
// to. A request that likeLaravel changed may still show another known
// difference, but not d again.
func (d knownDifference) explains(r request, laravel, got answer) bool {
	if d.likeLaravel == nil {
		return d.still(r, laravel, got)
	}
	r.Ops = slices.Clone(r.Ops)
	for i := range r.Ops {
		d.likeLaravel(&r.Ops[i])
	}
	got = runCollect(r)
	return got.String() == laravel.String() || knownDifferenceOf(r, laravel, got) != nil
}

func hasOp(r request, match func(op) bool) bool { return slices.ContainsFunc(r.Ops, match) }

// floors is how many requests of each shape the generator must make. Without
// a floor, a branch that no request reaches passes every run.
var floors = func() map[string]int {
	m := map[string]int{
		"source:endless": 50, "source:empty": 50, "source:long": 50,
		"stop": 100, "outcome:diverged": 50, "outcome:error": 20,
		"take:negative": 20, "skip:negative": 20, "slice:negative": 20, "pad:negative": 20,
		"nth:negative offset": 10, "chunk:size under 1": 10, "sliding:step past size": 10,
		"sel:key": 50, "sel:sum": 50, "sole:none": 5, "sole:many": 5,
	}
	for _, o := range seqOps {
		m["seq:"+o] = 20
	}
	for _, o := range keyedOps {
		m["keyed:"+o] = 10
	}
	for _, s := range groups {
		m["group:"+s] = 20
	}
	for _, s := range terms {
		m["term:"+s] = 15
	}
	for _, s := range []string{"pairs", "keys", "values", "search"} {
		m["end:"+s] = 20
	}
	return m
}()

func shapesOf(r request, a answer) []string {
	var s []string
	switch {
	case r.Source.Kind == "endless":
		s = append(s, "source:endless")
	case len(r.Source.Items) == 0:
		s = append(s, "source:empty")
	case len(r.Source.Items) >= 10:
		s = append(s, "source:long")
	}
	if r.Stop != nil {
		s = append(s, "stop")
	}
	s = append(s, "outcome:"+a.Outcome)
	for _, o := range r.Ops {
		s = append(s, r.World+":"+o.Op)
		switch {
		case o.Sel != "":
			s = append(s, "sel:"+o.Sel)
		}
		switch {
		case (o.Op == "take" || o.Op == "skip") && o.N < 0:
			s = append(s, o.Op+":negative")
		case o.Op == "slice" && (o.Offset < 0 || o.Length < 0):
			s = append(s, "slice:negative")
		case o.Op == "pad" && o.Size < 0:
			s = append(s, "pad:negative")
		case o.Op == "nth" && o.Offset < 0 && o.Step > 0:
			s = append(s, "nth:negative offset")
		}
	}
	if e := r.End; e != nil {
		switch {
		case e.Group != "":
			s = append(s, "group:"+e.Group)
			if e.Group == "chunk" && e.N < 1 {
				s = append(s, "chunk:size under 1")
			}
			if e.Group == "sliding" && e.Size > 0 && e.Step > e.Size {
				s = append(s, "sliding:step past size")
			}
		case e.Term == "search":
			s = append(s, "end:search")
		case e.Term != "":
			s = append(s, "term:"+e.Term)
		default:
			s = append(s, "end:"+e.End)
		}
		if e.Term == "sole" && a.Result != nil {
			switch *a.Result {
			case "error:notfound":
				s = append(s, "sole:none")
			case "error:multiple":
				s = append(s, "sole:many")
			}
		}
	}
	return s
}

// askPHP runs oracle.php on Laravel with every request, and returns its
// answers in order. COLLECT_PHP is the PHP to run, gophper in CI, and
// COLLECT_LARAVEL the checkout of laravel/framework that scripts/laravel.sh
// makes. A missing one fails the test: an oracle that skips proves nothing.
func askPHP(t *testing.T, reqs []request) []answer {
	t.Helper()
	php, laravel := os.Getenv("COLLECT_PHP"), os.Getenv("COLLECT_LARAVEL")
	if php == "" || laravel == "" {
		t.Fatal("set COLLECT_PHP to a PHP binary, and COLLECT_LARAVEL to a checkout that scripts/laravel.sh makes")
	}
	return ask(t, exec.Command(php, "oracle.php", laravel), reqs)
}

func ask(t *testing.T, cmd *exec.Cmd, reqs []request) []answer {
	t.Helper()
	var input bytes.Buffer
	enc := json.NewEncoder(&input)
	for _, r := range reqs {
		if err := enc.Encode(r); err != nil {
			t.Fatal(err)
		}
	}
	cmd.Stdin = &input
	cmd.Stderr = os.Stderr
	out, err := cmd.Output()
	if err != nil {
		// PHP writes a fatal error to stdout.
		t.Fatalf("%s failed: %v\n%s", cmd, err, out[max(0, len(out)-2000):])
	}
	var answers []answer
	sc := bufio.NewScanner(bytes.NewReader(out))
	sc.Buffer(nil, 1<<24)
	for sc.Scan() {
		var a struct {
			answer
			Error *string `json:"error"`
		}
		if err := json.Unmarshal(sc.Bytes(), &a); err != nil {
			t.Fatalf("%s gave %q: %v", cmd, sc.Text(), err)
		}
		if a.Error != nil {
			t.Fatalf("%s refused a request: %s", cmd, *a.Error)
		}
		answers = append(answers, a.answer)
	}
	if len(answers) != len(reqs) {
		t.Fatalf("%s answered %d of %d requests", cmd, len(answers), len(reqs))
	}
	return answers
}

// fn is a function of the generator, as oracle.php's fn_of: x, x + c, x * c,
// -x, x % m, or comp, which is outer(inner(x)).
type fn struct {
	kind         string // id, add, mul, neg, rem or comp
	c            int    // add and mul, and m of rem
	outer, inner *fn
}

func (f fn) MarshalJSON() ([]byte, error) {
	m := map[string]any{"f": f.kind}
	switch f.kind {
	case "add", "mul":
		m["c"] = f.c
	case "rem":
		m["m"] = f.c
	case "comp":
		m["outer"], m["inner"] = f.outer, f.inner
	}
	return json.Marshal(m)
}

func (f fn) eval(x int) int {
	switch f.kind {
	case "add":
		return x + f.c
	case "mul":
		return x * f.c
	case "neg":
		return -x
	case "rem":
		return x % f.c
	case "comp":
		return f.outer.eval(f.inner.eval(x))
	}
	return x
}

// pred is a predicate of the generator, as oracle.php's pred_of.
type pred struct {
	kind string // true, false, lt, gt, rem, not, and or or
	t    int    // lt, gt
	m, r int    // rem
	a, b *pred  // not (a), and, or
}

func (p pred) MarshalJSON() ([]byte, error) {
	m := map[string]any{"p": p.kind}
	switch p.kind {
	case "lt", "gt":
		m["t"] = p.t
	case "rem":
		m["m"], m["r"] = p.m, p.r
	case "not":
		m["q"] = p.a
	case "and", "or":
		m["a"], m["b"] = p.a, p.b
	}
	return json.Marshal(m)
}

func (p pred) eval(x int) bool {
	switch p.kind {
	case "true":
		return true
	case "lt":
		return x < p.t
	case "gt":
		return x > p.t
	case "rem":
		return x%p.m == p.r
	case "not":
		return !p.a.eval(x)
	case "and":
		return p.a.eval(x) && p.b.eval(x)
	case "or":
		return p.a.eval(x) || p.b.eval(x)
	}
	return false
}

// source is a list of values, or an endless source that counts from start by
// step and is cut after limit reads.
type source struct {
	Kind  string `json:"kind"` // list or endless
	Items []int  `json:"items"`
	Start int    `json:"start"`
	Step  int    `json:"step"`
	Limit int    `json:"limit"`
}

// op is a method that returns a collection. Sel says what a callback of the
// keyed world reads of the pair: its value, its key, or their sum.
type op struct {
	Op      string `json:"op"`
	Sel     string `json:"sel,omitempty"`
	F       *fn    `json:"f"`
	Pred    *pred  `json:"pred"`
	N       int    `json:"n"`
	Step    int    `json:"step"`
	Offset  int    `json:"offset"`
	Size    int    `json:"size"`
	Fill    int    `json:"fill"`
	Length  int    `json:"length"`
	Page    int    `json:"page"`
	PerPage int    `json:"perPage"`
	// Renumber numbers the keys from 0 after the method, as Laravel's nth and
	// multiply do. Only knownDifferences sets it, for collect in the keyed world.
	Renumber bool `json:"-"`
}

// end is what reads the chain: a method that returns a value (Term), a method
// that cuts the chain into groups (Group), or, in the keyed world, the pairs,
// the keys or the values (End). With no end, the consumer reads the values.
type end struct {
	Term  string `json:"term,omitempty"`
	Group string `json:"group,omitempty"`
	End   string `json:"end,omitempty"`
	Sel   string `json:"sel,omitempty"`
	F     *fn    `json:"f,omitempty"`
	Pred  *pred  `json:"pred,omitempty"`
	N     int    `json:"n"`
	Size  int    `json:"size"`
	Step  int    `json:"step"`
	Init  int    `json:"init"`
	Glue  string `json:"glue"`
	Final string `json:"final"`
	// ChunkWhile's keep: always, never, ascending, shorter (K), sumBelow (T)
	// or sameParity.
	Keep string `json:"keep,omitempty"`
	K    int    `json:"k"`
	T    int    `json:"t"`
}

// request is one run. World is seq, a Collection[int] whose values are
// compared, or keyed, a KeyedCollection[int, int] from Keyed(), whose keys are
// compared too. The consumer stops at the Stop-th value, counting from 0, or
// never when Stop is nil.
type request struct {
	World  string `json:"world"`
	Source source `json:"source"`
	Ops    []op   `json:"ops"`
	End    *end   `json:"end"`
	Stop   *int   `json:"stop"`
}

// answer is what a run did: "r" for a read of the source and "y:v:t" or
// "y:v:f" for a value given to the consumer, which it answered true or false.
// A pair is written k,v and a group [a,b]. Outcome is returned, diverged (the
// source was cut where it would go on), or error (Laravel threw
// InvalidArgumentException, or collect panicked). Result is what a method
// that returns a value returned.
type answer struct {
	Events  []string `json:"events"`
	Outcome string   `json:"outcome"`
	Result  *string  `json:"result"`
}

func (a answer) String() string {
	b, _ := json.Marshal(a)
	return string(b)
}

func (r request) String() string {
	b, _ := json.Marshal(r)
	return string(b)
}

// The methods of each world, and the ends of the seq world.
var (
	seqOps   = []string{"map", "filter", "reject", "take", "skip", "takeWhile", "takeUntil", "skipWhile", "skipUntil", "reverse", "sortBy", "sortByDesc", "unique", "nth", "multiply", "pad", "slice", "forPage"}
	keyedOps = []string{"map", "filter", "reject", "take", "skip", "takeWhile", "takeUntil", "skipWhile", "skipUntil", "reverse", "sortBy", "unique", "nth", "multiply", "slice"}
	groups   = []string{"chunk", "chunkWhile", "chunkBy", "sliding", "split", "splitIn"}
	terms    = []string{"first", "firstWhere", "last", "count", "sum", "avg", "median", "min", "max", "contains", "every", "reduce", "implode", "join", "before", "after", "sole", "isEmpty", "isNotEmpty", "hasSole", "hasMany"}
	keeps    = []string{"always", "never", "ascending", "shorter", "sumBelow", "sameParity"}
	sels     = []string{"value", "key", "sum"}
)

// gen makes requests. Every value stays far inside 32 bits, since gophper's
// PHP is 32-bit, where an int past 2^31 turns into a float.
type gen struct{ r *rand.Rand }

func (g gen) between(lo, hi int) int { return lo + g.r.IntN(hi-lo+1) }

func (g gen) pick(of []string) string { return of[g.r.IntN(len(of))] }

func (g gen) fn(depth int) *fn {
	switch g.r.IntN(6) {
	case 0:
		return &fn{kind: "add", c: g.between(-3, 3)}
	case 1:
		return &fn{kind: "mul", c: g.between(-2, 3)}
	case 2:
		return &fn{kind: "neg"}
	case 3:
		return &fn{kind: "rem", c: g.between(2, 4)}
	case 4:
		if depth == 0 {
			return &fn{kind: "comp", outer: g.fn(1), inner: g.fn(1)}
		}
	}
	return &fn{kind: "id"}
}

func (g gen) pred(depth int) *pred {
	switch g.r.IntN(8) {
	case 0:
		return &pred{kind: "true"}
	case 1:
		return &pred{kind: "false"}
	case 2:
		return &pred{kind: "lt", t: g.between(-2, 8)}
	case 3:
		return &pred{kind: "gt", t: g.between(-2, 8)}
	case 4, 5:
		m := g.between(2, 3)
		return &pred{kind: "rem", m: m, r: g.between(-1, m-1)}
	case 6:
		if depth == 0 {
			return &pred{kind: "not", a: g.pred(1)}
		}
	case 7:
		if depth == 0 {
			return &pred{kind: g.pick([]string{"and", "or"}), a: g.pred(1), b: g.pred(1)}
		}
	}
	return &pred{kind: "gt", t: 2}
}

func (g gen) source() source {
	if g.r.IntN(5) == 0 {
		return source{Kind: "endless", Start: g.between(-3, 3), Step: g.between(-2, 3), Limit: 30}
	}
	n := g.r.IntN(9)
	if g.r.IntN(6) == 0 {
		n = g.between(10, 16)
	}
	items := make([]int, n)
	for i := range items {
		items[i] = g.between(-3, 9)
	}
	return source{Kind: "list", Items: items}
}

func (g gen) op(name string, keyed bool) op {
	o := op{Op: name}
	if keyed {
		o.Sel = g.pick(sels)
	}
	switch name {
	case "map", "sortBy", "sortByDesc", "unique":
		o.F = g.fn(0)
	case "filter", "reject", "takeWhile", "takeUntil", "skipWhile", "skipUntil":
		o.Pred = g.pred(0)
	case "take", "skip":
		o.N = g.between(-4, 6)
	case "nth":
		o.Step, o.Offset = g.between(-1, 3), g.between(-3, 3)
	case "multiply":
		o.N = g.between(-1, 3)
	case "pad":
		o.Size, o.Fill = g.between(-10, 10), g.between(-1, 1)
	case "slice":
		o.Offset, o.Length = g.between(-5, 5), g.between(-5, 5)
	case "forPage":
		o.Page, o.PerPage = g.between(-1, 3), g.between(-2, 4)
	}
	return o
}

func (g gen) end(keyed bool) *end {
	if keyed {
		switch g.r.IntN(10) {
		case 0:
			return &end{End: "keys"}
		case 1:
			return &end{End: "values"}
		case 2:
			return &end{Term: "search", Sel: g.pick(sels), Pred: g.pred(0)}
		}
		return &end{End: "pairs"}
	}
	switch g.r.IntN(10) {
	case 0, 1, 2, 3, 4:
		return nil
	case 5, 6:
		e := &end{Group: g.pick(groups)}
		switch e.Group {
		case "chunk", "split", "splitIn":
			e.N = g.between(-1, 4)
		case "chunkWhile":
			e.Keep, e.K, e.T = g.pick(keeps), g.between(1, 3), g.between(0, 10)
		case "chunkBy":
			e.F = g.fn(0)
		case "sliding":
			e.Size, e.Step = g.between(0, 4), g.between(0, 5)
		}
		return e
	}
	e := &end{Term: g.pick(terms), Glue: ","}
	switch e.Term {
	case "sum", "avg", "median", "min", "max", "reduce":
		e.F = g.fn(0)
	case "firstWhere", "contains", "every", "before", "after":
		e.Pred = g.pred(0)
	case "join":
		e.Final = g.pick([]string{"", " and "})
	}
	e.Init = g.between(-2, 2)
	return e
}

func (g gen) request() request {
	req := request{World: "seq", Source: g.source(), Ops: []op{}}
	ops := seqOps
	if g.r.IntN(4) == 0 {
		req.World, ops = "keyed", keyedOps
	}
	for range g.r.IntN(4) {
		req.Ops = append(req.Ops, g.op(g.pick(ops), req.World == "keyed"))
	}
	req.End = g.end(req.World == "keyed")
	if (req.End == nil || req.End.Term == "") && g.r.IntN(5) < 2 {
		stop := g.r.IntN(5)
		req.Stop = &stop
	}
	return req
}

// diverged is the panic of a source cut where it would read on.
type diverged struct{}

// runCollect runs req on collect, with a source that logs each read, and
// returns what the run did, written as oracle.php writes it.
func runCollect(req request) (a answer) {
	a.Events = []string{}
	defer func() {
		switch recover().(type) {
		case nil:
			a.Outcome = "returned"
		case diverged:
			a.Outcome, a.Result = "diverged", nil
		default:
			a.Outcome, a.Result = "error", nil
		}
	}()
	c := collect.FromSeq(sourceSeq(req.Source, &a.Events))
	if req.World == "keyed" {
		runKeyed(req, c.Keyed(), &a)
		return a
	}
	for _, o := range req.Ops {
		c = seqOp(c, o)
	}
	switch {
	case req.End == nil:
		consume(c.Seq(), req.Stop, &a.Events, strconv.Itoa)
	case req.End.Group != "":
		consume(seqGroup(c, req.End).Seq(), req.Stop, &a.Events, func(g collect.Collection[int]) string {
			return "[" + g.JoinBy(strconv.Itoa, ",") + "]"
		})
	default:
		r := seqTerm(c, req.End)
		a.Result = &r
	}
	return a
}

func sourceSeq(s source, events *[]string) iter.Seq[int] {
	if s.Kind == "list" {
		return func(yield func(int) bool) {
			for _, v := range s.Items {
				*events = append(*events, "r")
				if !yield(v) {
					return
				}
			}
		}
	}
	return func(yield func(int) bool) {
		for i, v := 0, s.Start; ; i, v = i+1, v+s.Step {
			if i == s.Limit {
				panic(diverged{})
			}
			*events = append(*events, "r")
			if !yield(v) {
				return
			}
		}
	}
}

// consume ranges over seq, and breaks at the stop-th value.
func consume[T any](seq iter.Seq[T], stop *int, events *[]string, show func(T) string) {
	n := 0
	for v := range seq {
		goOn := stop == nil || n != *stop
		*events = append(*events, fmt.Sprintf("y:%s:%s", show(v), map[bool]string{true: "t", false: "f"}[goOn]))
		if !goOn {
			break
		}
		n++
	}
}

func seqOp(c collect.Collection[int], o op) collect.Collection[int] {
	f := func(v int) int { return o.F.eval(v) }
	p := func(v int) bool { return o.Pred.eval(v) }
	switch o.Op {
	case "map":
		return c.Map(f)
	case "filter":
		return c.Filter(p)
	case "reject":
		return c.Reject(p)
	case "take":
		return c.Take(o.N)
	case "skip":
		return c.Skip(o.N)
	case "takeWhile":
		return c.TakeWhile(p)
	case "takeUntil":
		return c.TakeUntil(p)
	case "skipWhile":
		return c.SkipWhile(p)
	case "skipUntil":
		return c.SkipUntil(p)
	case "reverse":
		return c.Reverse()
	case "sortBy":
		return c.SortBy(f)
	case "sortByDesc":
		return c.SortByDesc(f)
	case "unique":
		return c.UniqueBy(f)
	case "nth":
		return c.Nth(o.Step, o.Offset)
	case "multiply":
		return c.Multiply(o.N)
	case "pad":
		return c.Pad(o.Size, o.Fill)
	case "slice":
		return c.Slice(o.Offset, o.Length)
	case "forPage":
		return c.ForPage(o.Page, o.PerPage)
	}
	panic("unknown op " + o.Op)
}

func seqGroup(c collect.Collection[int], e *end) collect.Collection[collect.Collection[int]] {
	switch e.Group {
	case "chunk":
		return c.Chunk(e.N)
	case "chunkWhile":
		return c.ChunkWhile(func(v int, chunk collect.Collection[int]) bool {
			return keep(e, v, chunk.All())
		})
	case "chunkBy":
		return c.ChunkBy(func(v int) int { return e.F.eval(v) })
	case "sliding":
		return c.Sliding(e.Size, e.Step)
	case "split":
		return c.Split(e.N)
	case "splitIn":
		return c.SplitIn(e.N)
	}
	panic("unknown group " + e.Group)
}

// keep is ChunkWhile's keep, as oracle.php's keep.
func keep(e *end, v int, run []int) bool {
	switch e.Keep {
	case "always":
		return true
	case "ascending":
		return v >= run[len(run)-1]
	case "shorter":
		return len(run) < e.K
	case "sumBelow":
		sum := v
		for _, w := range run {
			sum += w
		}
		return sum <= e.T
	case "sameParity":
		return v%2 == run[0]%2
	}
	return false
}

// The results of a method that returns a value, as oracle.php writes them.
func showInt(v int, ok bool) string {
	if !ok {
		return "none"
	}
	return strconv.Itoa(v)
}

func showFloat(f float64, ok bool) string {
	if !ok {
		return "none"
	}
	return fmt.Sprintf("f:%016x", math.Float64bits(f))
}

func showString(s string) string {
	b, _ := json.Marshal(s)
	return string(b)
}

func seqTerm(c collect.Collection[int], e *end) string {
	f := func(v int) int { return e.F.eval(v) }
	p := func(v int) bool { return e.Pred.eval(v) }
	switch e.Term {
	case "first":
		return showInt(c.First())
	case "firstWhere":
		return showInt(c.FirstWhere(p))
	case "last":
		return showInt(c.Last())
	case "count":
		return strconv.Itoa(c.Count())
	case "sum":
		return strconv.Itoa(c.SumBy(f))
	case "avg":
		return showFloat(c.AvgBy(f))
	case "median":
		return showFloat(c.MedianBy(f))
	case "min":
		return showInt(c.MinBy(f))
	case "max":
		return showInt(c.MaxBy(f))
	case "contains":
		return strconv.FormatBool(c.Contains(p))
	case "every":
		return strconv.FormatBool(c.Every(p))
	case "reduce":
		return strconv.Itoa(c.Reduce(func(carry, v int) int { return (carry*3 + f(v)) % 1000003 }, e.Init))
	case "implode":
		return showString(c.ImplodeBy(strconv.Itoa, e.Glue))
	case "join":
		return showString(c.JoinFinalBy(strconv.Itoa, e.Glue, e.Final))
	case "before":
		return showInt(c.Before(p))
	case "after":
		return showInt(c.After(p))
	case "sole":
		v, err := c.Sole()
		switch {
		case errors.Is(err, collect.ErrItemNotFound):
			return "error:notfound"
		case errors.Is(err, collect.ErrMultipleItemsFound):
			return "error:multiple"
		}
		return strconv.Itoa(v)
	case "isEmpty":
		return strconv.FormatBool(c.IsEmpty())
	case "isNotEmpty":
		return strconv.FormatBool(c.IsNotEmpty())
	case "hasSole":
		return strconv.FormatBool(c.HasSole())
	case "hasMany":
		return strconv.FormatBool(c.HasMany())
	}
	panic("unknown term " + e.Term)
}

// sel is what a callback of the keyed world reads of a pair.
func sel(s string) func(k, v int) int {
	switch s {
	case "key":
		return func(k, _ int) int { return k }
	case "sum":
		return func(k, v int) int { return k + v }
	}
	return func(_, v int) int { return v }
}

func runKeyed(req request, c collect.KeyedCollection[int, int], a *answer) {
	for _, o := range req.Ops {
		c = keyedOp(c, o)
		if o.Renumber {
			c = c.Values().Keyed()
		}
	}
	switch e := req.End; {
	case e.Term == "search":
		s := sel(e.Sel)
		k, ok := c.Search(func(k, v int) bool { return e.Pred.eval(s(k, v)) })
		r := showInt(k, ok)
		a.Result = &r
	case e.End == "keys":
		consume(c.Keys().Seq(), req.Stop, &a.Events, strconv.Itoa)
	case e.End == "values":
		consume(c.Values().Seq(), req.Stop, &a.Events, strconv.Itoa)
	default:
		consume(c.Entries().Seq(), req.Stop, &a.Events, func(p collect.Entry[int, int]) string {
			return fmt.Sprintf("%d,%d", p.Key, p.Value)
		})
	}
}

func keyedOp(c collect.KeyedCollection[int, int], o op) collect.KeyedCollection[int, int] {
	s := sel(o.Sel)
	f := func(k, v int) int { return o.F.eval(s(k, v)) }
	p := func(k, v int) bool { return o.Pred.eval(s(k, v)) }
	switch o.Op {
	case "map":
		return c.Map(f)
	case "filter":
		return c.Filter(p)
	case "reject":
		return c.Reject(p)
	case "take":
		return c.Take(o.N)
	case "skip":
		return c.Skip(o.N)
	case "takeWhile":
		return c.TakeWhile(p)
	case "takeUntil":
		return c.TakeUntil(p)
	case "skipWhile":
		return c.SkipWhile(p)
	case "skipUntil":
		return c.SkipUntil(p)
	case "reverse":
		return c.Reverse()
	case "sortBy":
		return c.SortBy(f)
	case "unique":
		return c.UniqueBy(f)
	case "nth":
		return c.Nth(o.Step, o.Offset)
	case "multiply":
		return c.Multiply(o.N)
	case "slice":
		return c.Slice(o.Offset, o.Length)
	}
	panic("unknown keyed op " + o.Op)
}
