//go:build leanmodel

package leanmodel

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"iter"
	"math"
	"math/rand/v2"
	"os"
	"os/exec"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/mpyw/collect"
)

// leanAnswer is what the Lean model says one run of a chain does:
// "r" is a read of the source, and "y:v:t" or "y:v:f" is a call of yield
// with v, which the consumer answered true or false.
type leanAnswer struct {
	Events  []string `json:"events"`
	Outcome string   `json:"outcome"`
	Built   int      `json:"built"`
	// Result is what a method that returns a value says it returned, as a
	// string, for a world whose runs end in one.
	Result string  `json:"result"`
	Error  *string `json:"error"`
}

// leanAsk sends each request to the Lean model, proof/Main.lean, and returns
// its answers in order. A missing model fails the test: a differential
// test that skips proves nothing.
func leanAsk[R any](t *testing.T, requests []R) []leanAnswer {
	t.Helper()
	bin := os.Getenv("COLLECT_LEAN_MODEL")
	if bin == "" {
		t.Fatal("COLLECT_LEAN_MODEL is not set: build it with `lake build` in proof/ and set it to proof/.lake/build/bin/collectmodel")
	}
	var input []byte
	for _, r := range requests {
		line, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		input = append(append(input, line...), '\n')
	}
	cmd := exec.Command(bin)
	cmd.Stdin = bytes.NewReader(input)
	cmd.Stderr = os.Stderr
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("the Lean model failed: %v", err)
	}
	var answers []leanAnswer
	sc := bufio.NewScanner(bytes.NewReader(out))
	sc.Buffer(nil, 1<<24)
	for sc.Scan() {
		var a leanAnswer
		if err := json.Unmarshal(sc.Bytes(), &a); err != nil {
			t.Fatalf("the Lean model gave %q: %v", sc.Text(), err)
		}
		if a.Error != nil {
			t.Fatalf("the Lean model refused a request: %s", *a.Error)
		}
		answers = append(answers, a)
	}
	if err := sc.Err(); err != nil {
		t.Fatalf("reading the answers of the Lean model: %v", err)
	}
	if len(answers) != len(requests) {
		t.Fatalf("the Lean model answered %d of %d requests", len(answers), len(requests))
	}
	return answers
}

// leanPred is a predicate of the generator. Lean's Pred and this are the
// same list, so a predicate reads the same on both sides.
type leanPred struct {
	kind string // true, false, lt, gt, rem, not, and, or or after
	t    int    // lt, gt
	m, r int    // rem
	not  *leanPred
	// and, or: both sides. after: left asked of what via makes.
	left, right *leanPred
	via         *leanFn
}

func (p leanPred) spec() map[string]any {
	switch p.kind {
	case "lt", "gt":
		return map[string]any{"p": p.kind, "t": p.t}
	case "rem":
		return map[string]any{"p": "rem", "m": p.m, "r": p.r}
	case "not":
		return map[string]any{"p": "not", "q": p.not.spec()}
	case "and", "or":
		return map[string]any{"p": p.kind, "a": p.left.spec(), "b": p.right.spec()}
	case "after":
		return map[string]any{"p": "after", "q": p.left.spec(), "fn": p.via.spec()}
	}
	return map[string]any{"p": p.kind}
}

func (p leanPred) fn() func(int) bool {
	switch p.kind {
	case "true":
		return func(int) bool { return true }
	case "false":
		return func(int) bool { return false }
	case "lt":
		return func(x int) bool { return x < p.t }
	case "gt":
		return func(x int) bool { return x > p.t }
	case "rem":
		return func(x int) bool { return x%p.m == p.r }
	case "and":
		left, right := p.left.fn(), p.right.fn()
		return func(x int) bool { return left(x) && right(x) }
	case "or":
		left, right := p.left.fn(), p.right.fn()
		return func(x int) bool { return left(x) || right(x) }
	case "after":
		inner, via := p.left.fn(), p.via.fn()
		return func(x int) bool { return inner(via(x)) }
	}
	inner := p.not.fn()
	return func(x int) bool { return !inner(x) }
}

// leanFn is a function of the generator: x, x + c, x * c, -x, x % m, or comp,
// which is outer(inner(x)).
type leanFn struct {
	kind         string // id, add, mul, neg, rem or comp
	c            int    // add, mul, and m of rem
	outer, inner *leanFn
}

func (f leanFn) spec() map[string]any {
	switch f.kind {
	case "add", "mul":
		return map[string]any{"f": f.kind, "c": f.c}
	case "rem":
		return map[string]any{"f": f.kind, "m": f.c}
	case "comp":
		return map[string]any{"f": f.kind, "outer": f.outer.spec(), "inner": f.inner.spec()}
	}
	return map[string]any{"f": f.kind}
}

func (f leanFn) fn() func(int) int {
	switch f.kind {
	case "add":
		return func(x int) int { return x + f.c }
	case "mul":
		return func(x int) int { return x * f.c }
	case "neg":
		return func(x int) int { return -x }
	case "rem":
		return func(x int) int { return x % f.c }
	case "comp":
		outer, inner := f.outer.fn(), f.inner.fn()
		return func(x int) int { return outer(inner(x)) }
	}
	return func(x int) int { return x }
}

// leanKeep is what ChunkWhile asks of a value and the run so far.
type leanKeep struct {
	kind string // always, never, ascending, shorter, sumBelow or sameParity
	n    int    // shorter: the length, sumBelow: the sum
}

func (k leanKeep) spec() map[string]any {
	switch k.kind {
	case "shorter":
		return map[string]any{"keep": k.kind, "k": k.n}
	case "sumBelow":
		return map[string]any{"keep": k.kind, "t": k.n}
	}
	return map[string]any{"keep": k.kind}
}

func (k leanKeep) fn() func(v int, run []int) bool {
	switch k.kind {
	case "always":
		return func(int, []int) bool { return true }
	case "never":
		return func(int, []int) bool { return false }
	case "ascending":
		return func(v int, run []int) bool { return v >= run[len(run)-1] }
	case "shorter":
		return func(_ int, run []int) bool { return len(run) < k.n }
	case "sumBelow":
		return func(v int, run []int) bool {
			sum := v
			for _, w := range run {
				sum += w
			}
			return sum <= k.n
		}
	}
	return func(v int, run []int) bool { return v%2 == run[0]%2 }
}

// leanGroup is the method that cuts the end of a chain into groups: Chunk,
// ChunkWhile, ChunkBy, SplitIn or Split. It may be followed by FlatMap of the
// identity, which undoes the cut.
type leanGroup struct {
	kind string // chunk, chunkWhile, chunkBy, splitIn or split
	n    int    // chunk, splitIn and split
	keep leanKeep
	key  leanFn // chunkBy
	sel  string // for a keyed collection
}

func (g leanGroup) MarshalJSON() ([]byte, error) {
	m := map[string]any{"kind": g.kind}
	switch g.kind {
	case "chunk", "splitIn", "split":
		m["n"] = g.n
	case "chunkWhile":
		for k, v := range g.keep.spec() {
			m[k] = v
		}
	case "chunkBy":
		m["f"] = g.key.spec()
	}
	if g.sel != "" {
		m["sel"] = g.sel
	}
	return json.Marshal(m)
}

// leanSel is what a function of a keyed method reads of the pair: its key,
// its value, or their sum.
func leanSel(sel string) func(k, v int) int {
	switch sel {
	case "key":
		return func(k, _ int) int { return k }
	case "sum":
		return func(k, v int) int { return k + v }
	}
	return func(_, v int) int { return v }
}

// leanOp is one method applied to a chain.
type leanOp struct {
	name   string // map, filter, filterMap, reject, take, skip, takeWhile, takeUntil, skipWhile, skipUntil, reverse, sortBy, sortByDesc, uniqueBy, multiply, pad or slice
	sel    string // for a keyed method
	n      int    // take, skip and multiply; the size of pad and the offset of slice
	length int    // slice
	fill   int    // pad
	pred   leanPred
	f      leanFn
}

func (o leanOp) MarshalJSON() ([]byte, error) {
	m := map[string]any{"op": o.name}
	if o.sel != "" {
		m["sel"] = o.sel
	}
	switch o.name {
	case "take", "skip", "multiply":
		m["n"] = o.n
	case "pad":
		m["size"], m["fill"] = o.n, o.fill
	case "slice":
		m["offset"], m["length"] = o.n, o.length
	case "reverse":
	case "map", "sortBy", "sortByDesc", "uniqueBy":
		m["arg"] = o.f.spec()
	case "filterMap":
		m["arg"], m["fn"] = o.pred.spec(), o.f.spec()
	default:
		m["arg"] = o.pred.spec()
	}
	return json.Marshal(m)
}

// leanSource describes where the values come from: a list of them, or an
// endless count. After limit reads it ends the run, as an endless source
// that Lean has to cut does, and Go cuts with a panic that the run
// reports as diverged.
type leanSource struct {
	Kind  string `json:"kind"` // list or endless
	Items any    `json:"items,omitempty"`
	Start int    `json:"start"`
	Step  int    `json:"step"`
	Limit int    `json:"limit"`

	ints  []int    // a list of values, for the world seq and adapt
	pairs [][2]int // a list of pairs, for the world seq2
}

// leanRequest is one run of a chain for the Lean model, which is also
// what the Go side runs.
type leanRequest struct {
	Fn      string       `json:"fn"`
	World   string       `json:"world"` // seq, seq2, adapt or multi
	Source  leanSource   `json:"source"`
	Adapter *leanAdapter `json:"adapter,omitempty"`
	Ops     []leanOp     `json:"ops"`
	End     string       `json:"end,omitempty"`   // pairs, keys or values
	After   []leanOp     `json:"after,omitempty"` // methods of Collection[int] after End of keys or values
	Group   *leanGroup   `json:"group,omitempty"`
	Flatten bool         `json:"flatten,omitempty"` // FlatMap of the identity after Group
	Stop    *int         `json:"stop"`              // the consumer stops at this value, or never

	// The world multi: a method over several sources, each with its own
	// methods, and then Ops, which apply to what the method returns.
	Method  string            `json:"method,omitempty"`
	Sources []leanMultiSource `json:"sources,omitempty"`

	// The set operations: the function f of the ones that take one, and the
	// equality of the Func ones.
	KeyFn map[string]any `json:"keyfn,omitempty"`
	Eq    string         `json:"eq,omitempty"`
	keyFn leanFn
}

// leanCase is a request and the shapes it is one of, which the floors count.
type leanCase struct {
	req  leanRequest
	tags []string
}

func leanIntArg(r *rand.Rand, choices ...int) int { return choices[r.IntN(len(choices))] }

func leanGenPred(r *rand.Rand, depth int) leanPred {
	switch r.IntN(8) {
	case 0:
		return leanPred{kind: "true"}
	case 1:
		return leanPred{kind: "false"}
	case 2, 3:
		return leanPred{kind: "lt", t: r.IntN(10) - 2}
	case 4:
		return leanPred{kind: "gt", t: r.IntN(10) - 3}
	case 5, 6:
		m := 2 + r.IntN(3)
		return leanPred{kind: "rem", m: m, r: r.IntN(m)}
	}
	if depth > 0 {
		return leanPred{kind: "not", not: &leanPred{kind: "lt", t: r.IntN(6)}}
	}
	return leanPred{kind: "rem", m: 2, r: 1}
}

func leanGenFn(r *rand.Rand) leanFn {
	switch r.IntN(7) {
	case 0:
		return leanFn{kind: "id"}
	case 1, 2:
		return leanFn{kind: "add", c: r.IntN(7) - 3}
	case 3:
		return leanFn{kind: "mul", c: r.IntN(5) - 1}
	case 4, 5:
		// Few values, so that keys tie: the sorts have to keep ties in
		// order, and UniqueBy and ChunkBy have keys to compare.
		return leanFn{kind: "rem", c: 2 + r.IntN(3)}
	}
	return leanFn{kind: "neg"}
}

func leanGenKeep(r *rand.Rand) leanKeep {
	switch r.IntN(6) {
	case 0:
		return leanKeep{kind: "always"}
	case 1:
		return leanKeep{kind: "never"}
	case 2:
		return leanKeep{kind: "ascending"}
	case 3:
		return leanKeep{kind: "shorter", n: 1 + r.IntN(4)}
	case 4:
		return leanKeep{kind: "sumBelow", n: r.IntN(12) - 2}
	}
	return leanKeep{kind: "sameParity"}
}

var leanOpNames = []string{
	"map", "filter", "filterMap", "reject", "take", "skip", "takeWhile", "takeUntil", "skipWhile", "skipUntil",
	"reverse", "sortBy", "sortByDesc", "uniqueBy", "multiply", "pad", "slice",
}

// leanWorldOps are the methods of a world: Pad has no keyed form.
func leanWorldOps(world string) []string {
	if world == "seq" {
		return leanOpNames
	}
	return slices.DeleteFunc(slices.Clone(leanOpNames), func(name string) bool { return name == "pad" })
}

var leanGroupKinds = []string{"chunk", "chunkWhile", "chunkBy", "splitIn", "split"}

// leanGenGroup makes the method that ends a chain in groups, with sizes
// that reach its edges: under 1, which panics, 1, and past the end.
func leanGenGroup(r *rand.Rand, kind string, keyed bool, length int) leanGroup {
	g := leanGroup{kind: kind}
	if keyed {
		g.sel = []string{"key", "value", "sum"}[r.IntN(3)]
	}
	switch kind {
	case "chunk":
		g.n = leanIntArg(r, 1, 1, 2, 2, 3, 4, length, length+1, 0, -1, math.MinInt, math.MaxInt)
	case "splitIn", "split":
		g.n = leanIntArg(r, 1, 2, 2, 3, 4, length, length+1, 0, -1, math.MinInt, math.MaxInt)
	case "chunkWhile":
		g.keep = leanGenKeep(r)
	case "chunkBy":
		g.key = leanGenFn(r)
	}
	return g
}

// leanGenOp picks a method, and arguments that reach its edges: counts of
// 0, past the end, negative, and the extremes of an int.
func leanGenOp(r *rand.Rand, name string, keyed bool, length int) leanOp {
	op := leanOp{name: name}
	if keyed {
		op.sel = []string{"key", "value", "sum"}[r.IntN(3)]
	}
	switch name {
	case "take":
		op.n = leanIntArg(r, 0, 1, 2, 3, length, length+1, 5, -1, -2, -3, -length-1, math.MinInt, math.MaxInt)
	case "skip":
		op.n = leanIntArg(r, 0, 1, 2, 3, length, length+1, -1, -2, math.MinInt, math.MaxInt)
	case "map", "sortBy", "sortByDesc", "uniqueBy":
		op.f = leanGenFn(r)
	case "filterMap":
		op.pred, op.f = leanGenPred(r, 1), leanGenFn(r)
	case "reverse":
	case "multiply":
		// Small: the run makes every copy, and the Lean model a list of them.
		op.n = leanIntArg(r, 0, 1, 2, 2, 3, 4, -1, math.MinInt)
	case "pad":
		op.n = r.IntN(17) - 8
		op.fill = 100 + r.IntN(3)
	case "slice":
		op.n = leanIntArg(r, 0, 1, 2, 3, length, length+1, -1, -2, -length, math.MinInt, math.MaxInt)
		op.length = leanIntArg(r, 0, 1, 2, 3, length, -1, -2, math.MinInt, math.MaxInt)
	default:
		op.pred = leanGenPred(r, 1)
	}
	return op
}

// leanGenSource makes a source of every shape the roadmap names: empty,
// short, longer than its limit, and endless.
func leanGenSource(r *rand.Rand, world string) (leanSource, []string) {
	if r.IntN(3) == 0 {
		return leanGenEndless(r)
	}
	// 16 is past the 12 values up to which a sort that is not stable is
	// still one: it takes this many to tell SortStableFunc from SortFunc.
	return leanGenList(r, world, leanIntArg(r, 0, 0, 1, 2, 3, 4, 5, 8, 16))
}

// leanGenEndless makes an endless source, which the run cuts after its
// limit of reads.
func leanGenEndless(r *rand.Rand) (leanSource, []string) {
	src := leanSource{Kind: "endless", Start: r.IntN(5) - 2, Step: r.IntN(4) - 1, Limit: 1 + r.IntN(8)}
	return src, []string{"src:endless"}
}

// leanGenList makes a source of n values, for the world seq2 pairs of them.
// It may be cut before its end.
func leanGenList(r *rand.Rand, world string, n int) (leanSource, []string) {
	keyed := world == "seq2"
	tags := []string{"src:list"}
	switch {
	case n == 0:
		tags = append(tags, "src:empty")
	case n == 1:
		tags = append(tags, "src:one")
	case n > 12:
		tags = append(tags, "src:long", "src:huge")
	case n >= 4:
		tags = append(tags, "src:long")
	default:
		tags = append(tags, "src:short")
	}
	src := leanSource{Kind: "list", Limit: n + 1 + r.IntN(2)}
	if n > 0 && r.IntN(6) == 0 {
		src.Limit = r.IntN(n) // the source is cut before its end
		tags = append(tags, "src:cut")
	}
	if keyed {
		src.pairs = make([][2]int, n)
		for i := range src.pairs {
			src.pairs[i] = [2]int{r.IntN(4), r.IntN(10) - 2}
		}
		src.Items = src.pairs
		if n == 0 {
			src.Items = [][2]int{}
		}
	} else {
		src.ints = make([]int, n)
		for i := range src.ints {
			src.ints[i] = r.IntN(10) - 2
		}
		src.Items = src.ints
		if n == 0 {
			src.Items = []int{}
		}
	}
	return src, tags
}

func (s leanSource) length() int {
	if s.Kind == "endless" {
		return s.Limit
	}
	return len(s.ints) + len(s.pairs)
}

// leanAdapter turns a Collection[int] into a KeyedCollection[int, int]:
// Keyed, KeyBy(key) or MapWithKeys(key, value).
type leanAdapter struct {
	kind  string // keyed, keyBy or mapWithKeys
	key   leanFn
	value leanFn
}

func (a leanAdapter) MarshalJSON() ([]byte, error) {
	m := map[string]any{"kind": a.kind}
	switch a.kind {
	case "keyBy":
		for k, v := range a.key.spec() {
			m[k] = v
		}
	case "mapWithKeys":
		m["k"] = a.key.spec()
		m["v"] = a.value.spec()
	}
	return json.Marshal(m)
}

func (a leanAdapter) apply(c collect.Collection[int]) collect.KeyedCollection[int, int] {
	key, value := a.key.fn(), a.value.fn()
	switch a.kind {
	case "keyed":
		return c.Keyed()
	case "keyBy":
		return c.KeyBy(key)
	}
	return c.MapWithKeys(func(x int) (int, int) { return key(x), value(x) })
}

var leanAdapters = []leanAdapter{
	{kind: "keyed"},
	{kind: "keyBy", key: leanFn{kind: "add", c: 1}},
	{kind: "keyBy", key: leanFn{kind: "mul", c: -1}},
	{kind: "mapWithKeys", key: leanFn{kind: "neg"}, value: leanFn{kind: "add", c: 2}},
}

// leanGenCases makes the cases of one world: for each chain, a run against
// a consumer that takes everything and one against a consumer that
// stops at each value in turn, which is every position of an early stop.
func leanGenCases(r *rand.Rand, world string, chains int) []leanCase {
	var cases []leanCase
	for i := 0; i < chains; i++ {
		src, tags := leanGenSource(r, world)
		keyed := world != "seq"
		// Each method comes first in a chain of its own, and then chains of
		// random methods: depth 1 to 3, so that every method sees a source
		// and a method as its source.
		var ops []leanOp
		depth := 1 + r.IntN(3)
		names := leanWorldOps(world)
		for d := 0; d < depth; d++ {
			name := names[r.IntN(len(names))]
			if d == 0 && i < len(names) {
				name = names[i]
			}
			ops = append(ops, leanGenOp(r, name, keyed, src.length()))
		}
		if r.IntN(10) == 0 {
			ops = nil
		}
		req := leanRequest{Fn: "run", World: world, Source: src, Ops: ops}
		if ops == nil {
			req.Ops = []leanOp{}
			tags = append(tags, "depth:0")
		} else {
			tags = append(tags, "depth:"+strconv.Itoa(len(ops)))
		}
		for _, op := range ops {
			tags = append(tags, world+":"+op.name)
			switch {
			case op.name == "take" && op.n < 0:
				tags = append(tags, "take:negative")
			case op.name == "take" && op.n == 0:
				tags = append(tags, "take:zero")
			case op.name == "take" && op.n > src.length():
				tags = append(tags, "take:past the end")
			case op.name == "take":
				tags = append(tags, "take:within")
			case op.name == "skip" && op.n < 0:
				tags = append(tags, "skip:negative")
			case op.name == "skip" && op.n > src.length():
				tags = append(tags, "skip:past the end")
			}
			if op.pred.kind == "true" || op.pred.kind == "false" {
				tags = append(tags, "pred:"+op.pred.kind)
			}
		}
		if world == "adapt" {
			adapter := leanAdapters[r.IntN(len(leanAdapters))]
			req.Adapter = &adapter
			tags = append(tags, "adapter:"+req.Adapter.kind)
		}
		// Every other chain ends in a method that cuts it into groups, each
		// kind in turn, and in the seq world every other round of them with
		// FlatMap of the identity after it. The rest end as a keyed
		// collection can: in its pairs, keys or values.
		if i%2 == 1 {
			g := leanGenGroup(r, leanGroupKinds[(i/2)%len(leanGroupKinds)], keyed, src.length())
			req.Group = &g
			req.Flatten = !keyed && (i/2/len(leanGroupKinds))%2 == 1
			tags = append(tags, leanGroupTags(world, g, src.length(), req.Flatten)...)
		} else if keyed {
			req.End = []string{"pairs", "keys", "values"}[r.IntN(3)]
			tags = append(tags, "end:"+req.End)
		}
		// Every position of an early stop, and one past the end. A method
		// that repeats or pads yields more than its source has, and the
		// positions go as far as that.
		for stop := -1; stop <= leanStopBound(ops, src.length())+1; stop++ {
			c := req
			stopTags := append([]string(nil), tags...)
			if stop < 0 {
				stopTags = append(stopTags, "stop:never")
			} else {
				s := stop
				c.Stop = &s
				stopTags = append(stopTags, "stop:at", "stop:"+strconv.Itoa(min(stop, 3)))
			}
			cases = append(cases, leanCase{c, stopTags})
		}
	}
	return cases
}

// leanGroupTags are the shapes of a group end that the floors count.
func leanGroupTags(world string, g leanGroup, length int, flatten bool) []string {
	tags := []string{world + ":" + g.kind, "group:" + g.kind}
	if flatten {
		tags = append(tags, "group:flatten:"+g.kind)
	}
	switch {
	case g.kind == "chunkWhile":
		tags = append(tags, "keep:"+g.keep.kind)
	case g.kind == "chunkBy":
		tags = append(tags, "key:"+g.key.kind)
	case g.n == math.MinInt:
		tags = append(tags, g.kind+":min int")
	case g.n < 0:
		tags = append(tags, g.kind+":negative")
	case g.n == 0:
		tags = append(tags, g.kind+":zero")
	case g.n > length:
		tags = append(tags, g.kind+":past the end")
	default:
		tags = append(tags, g.kind+":within")
	}
	return tags
}

// leanStopBound is how many values the chain can yield at most, up to a
// cap: as many as its source has, more after a method that repeats or pads.
func leanStopBound(ops []leanOp, length int) int {
	for _, op := range ops {
		switch op.name {
		case "multiply":
			length *= max(op.n, 1)
		case "pad":
			length = max(length, op.n, -op.n)
		}
	}
	return min(length, 24)
}

// leanDivergedValue is what a source that has read as many values as its limit
// panics with. A run it ends is one that Lean says diverges, which is a
// source that would go on.
type leanDivergedValue struct{}

// leanRun is what the Go side did in one run of a chain: the log has what
// the source and the consumer saw, in order, as the Lean model writes it.
type leanRun struct {
	log     []string
	reads   int
	built   int
	outcome string
	// cut is set when a source that would go on is cut, with a panic that
	// stands for a run that never ends. Deferred calls such as stop of an
	// iter.Pull run as the panic unwinds, and a run that never ends would
	// not get there, so nothing after the cut is logged.
	cut bool
}

// read logs a read of the source numbered tag, as the Lean model's
// `Proc.read t` does.
func (r *leanRun) read(tag int) {
	if r.cut {
		return
	}
	r.reads++
	r.log = append(r.log, "r"+strconv.Itoa(tag))
}

// leanSourceSeq is the source of a chain of Collection[int]: it counts each
// value it reads, as the Lean model's sources do, and returns after its
// consumer says stop. tag is its number, the one its reads are logged with.
// A closing source reads once more after the consumer says stop, as one does
// that closes what it reads before it returns.
func leanSourceSeq(run *leanRun, src leanSource, tag int, closing bool) iter.Seq[int] {
	return func(yield func(int) bool) {
		reads := 0
		for i := 0; ; i++ {
			if src.Kind == "list" && i == len(src.ints) {
				return
			}
			if reads == src.Limit {
				run.cut = true
				panic(leanDivergedValue{})
			}
			reads++
			run.read(tag)
			v := src.Start + src.Step*i
			if src.Kind == "list" {
				v = src.ints[i]
			}
			if !yield(v) {
				if closing {
					run.read(tag)
				}
				return
			}
		}
	}
}

// leanSourceSeq2 is the source of a chain of KeyedCollection[int, int]. An
// endless one has the keys 0, 1, 2, 0, 1, 2, ...
func leanSourceSeq2(run *leanRun, src leanSource, tag int, closing bool) iter.Seq2[int, int] {
	return func(yield func(int, int) bool) {
		reads := 0
		for i := 0; ; i++ {
			if src.Kind == "list" && i == len(src.pairs) {
				return
			}
			if reads == src.Limit {
				run.cut = true
				panic(leanDivergedValue{})
			}
			reads++
			run.read(tag)
			k, v := i%3, src.Start+src.Step*i
			if src.Kind == "list" {
				k, v = src.pairs[i][0], src.pairs[i][1]
			}
			if !yield(k, v) {
				if closing {
					run.read(tag)
				}
				return
			}
		}
	}
}

func leanApplySeq(c collect.Collection[int], op leanOp) collect.Collection[int] {
	switch op.name {
	case "map":
		return c.Map(op.f.fn())
	case "filter":
		return c.Filter(op.pred.fn())
	case "filterMap":
		keep, f := op.pred.fn(), op.f.fn()
		return c.FilterMap(func(v int) (int, bool) { return f(v), keep(v) })
	case "reject":
		return c.Reject(op.pred.fn())
	case "take":
		return c.Take(op.n)
	case "skip":
		return c.Skip(op.n)
	case "takeWhile":
		return c.TakeWhile(op.pred.fn())
	case "takeUntil":
		return c.TakeUntil(op.pred.fn())
	case "skipWhile":
		return c.SkipWhile(op.pred.fn())
	case "reverse":
		return c.Reverse()
	case "sortBy":
		return c.SortBy(op.f.fn())
	case "sortByDesc":
		return c.SortByDesc(op.f.fn())
	case "uniqueBy":
		return c.UniqueBy(op.f.fn())
	case "multiply":
		return c.Multiply(op.n)
	case "pad":
		return c.Pad(op.n, op.fill)
	case "slice":
		return c.Slice(op.n, op.length)
	}
	return c.SkipUntil(op.pred.fn())
}

// leanApplyAfter applies the methods that follow Keys() or Values().
func leanApplyAfter(c collect.Collection[int], ops []leanOp) collect.Collection[int] {
	for _, op := range ops {
		c = leanApplySeq(c, op)
	}
	return c
}

func leanApplySeq2(c collect.KeyedCollection[int, int], op leanOp) collect.KeyedCollection[int, int] {
	sel := leanSel(op.sel)
	match := func(k, v int) bool { return false }
	switch op.name {
	case "filter", "filterMap", "reject", "takeWhile", "takeUntil", "skipWhile", "skipUntil":
		pred := op.pred.fn()
		match = func(k, v int) bool { return pred(sel(k, v)) }
	}
	f := op.f.fn()
	key := func(k, v int) int { return f(sel(k, v)) }
	switch op.name {
	case "map":
		return c.Map(key)
	case "reverse":
		return c.Reverse()
	case "sortBy":
		return c.SortBy(key)
	case "sortByDesc":
		return c.SortByDesc(key)
	case "uniqueBy":
		return c.UniqueBy(key)
	case "multiply":
		return c.Multiply(op.n)
	case "slice":
		return c.Slice(op.n, op.length)
	case "filter":
		return c.Filter(match)
	case "filterMap":
		return c.FilterMap(func(k, v int) (int, bool) { return key(k, v), match(k, v) })
	case "reject":
		return c.Reject(match)
	case "take":
		return c.Take(op.n)
	case "skip":
		return c.Skip(op.n)
	case "takeWhile":
		return c.TakeWhile(match)
	case "takeUntil":
		return c.TakeUntil(match)
	case "skipWhile":
		return c.SkipWhile(match)
	}
	return c.SkipUntil(match)
}

// leanConsume ranges over seq as a terminal method would, and breaks after
// the stop'th value. A range loop is what makes Go panic when a method calls
// yield again after it returned false, and so the run is panicked.
func leanConsume[V any](run *leanRun, seq iter.Seq[V], format func(V) string, stop *int) {
	defer leanFinish(run)
	n := 0
	for v := range seq {
		more := stop == nil || n != *stop
		run.log = append(run.log, "y:"+format(v)+":"+map[bool]string{true: "t", false: "f"}[more])
		if !more {
			break
		}
		n++
	}
	run.outcome = "returned"
}

func leanConsume2(run *leanRun, seq iter.Seq2[int, int], stop *int) {
	defer leanFinish(run)
	n := 0
	for k, v := range seq {
		more := stop == nil || n != *stop
		run.log = append(run.log, "y:"+strconv.Itoa(k)+","+strconv.Itoa(v)+":"+map[bool]string{true: "t", false: "f"}[more])
		if !more {
			break
		}
		n++
	}
	run.outcome = "returned"
}

// leanFinish turns a panic of the run into its outcome.
func leanFinish(run *leanRun) {
	switch r := recover(); r.(type) {
	case nil:
	case leanDivergedValue:
		run.outcome = "diverged"
	case leanTryErr:
		// The error that TryCollection.Must panics with.
		run.outcome = "panicked"
	default:
		// MustCombine's own panic is the one the Lean model calls panicked.
		// Go's check of a range-over-func loop is another, and Lean never
		// says it happens.
		if err, ok := r.(error); ok && errors.Is(err, collect.ErrLengthMismatch) {
			run.outcome = "panicked"
		} else {
			run.outcome = "panicked: " + fmt.Sprint(r)
		}
	}
}

// leanCall makes the call of a method that panics when it is called, as
// Chunk does for a size under 1. Such a panic is the outcome "callpanicked",
// and the run ends before its consumer starts.
func leanCall[V any](run *leanRun, call func() V) (v V, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if err, isErr := r.(error); isErr && errors.Is(err, collect.ErrInvalidArgument) {
				run.outcome = "callpanicked"
			} else {
				run.outcome = "panicked: " + fmt.Sprint(r)
			}
			ok = false
		}
	}()
	return call(), true
}

// leanCutSeq is the method that ends a chain of Collection[int] in groups.
func leanCutSeq(c collect.Collection[int], g leanGroup) collect.Collection[collect.Collection[int]] {
	switch g.kind {
	case "chunk":
		return c.Chunk(g.n)
	case "chunkWhile":
		keep := g.keep.fn()
		return c.ChunkWhile(func(v int, run collect.Collection[int]) bool {
			return keep(v, slices.Collect(run.Seq()))
		})
	case "chunkBy":
		return c.ChunkBy(g.key.fn())
	case "splitIn":
		return c.SplitIn(g.n)
	}
	return c.Split(g.n)
}

// leanCutSeq2 is the same for a chain of KeyedCollection[int, int]. The
// functions read what leanSel says of each pair.
func leanCutSeq2(c collect.KeyedCollection[int, int], g leanGroup) collect.Collection[collect.KeyedCollection[int, int]] {
	sel := leanSel(g.sel)
	switch g.kind {
	case "chunk":
		return c.Chunk(g.n)
	case "chunkWhile":
		keep := g.keep.fn()
		return c.ChunkWhile(func(k, v int, run collect.KeyedCollection[int, int]) bool {
			var seen []int
			for rk, rv := range run.Seq() {
				seen = append(seen, sel(rk, rv))
			}
			return keep(sel(k, v), seen)
		})
	case "chunkBy":
		f := g.key.fn()
		return c.ChunkBy(func(k, v int) int { return f(sel(k, v)) })
	case "splitIn":
		return c.SplitIn(g.n)
	}
	return c.Split(g.n)
}

// leanFormatGroup writes a group as the Lean model does: [1,2,3].
func leanFormatGroup(c collect.Collection[int]) string {
	var parts []string
	for v := range c.Seq() {
		parts = append(parts, strconv.Itoa(v))
	}
	return "[" + strings.Join(parts, ",") + "]"
}

// leanFormatGroup2 writes a group of pairs: [0,1;2,3].
func leanFormatGroup2(c collect.KeyedCollection[int, int]) string {
	var parts []string
	for k, v := range c.Seq() {
		parts = append(parts, strconv.Itoa(k)+","+strconv.Itoa(v))
	}
	return "[" + strings.Join(parts, ";") + "]"
}

// leanGo runs the chain of the request on collect.
func leanGo(req leanRequest) leanRun {
	run := &leanRun{}
	if req.World == "multi" {
		return leanGoMulti(run, req)
	}
	if req.World == "seq" {
		c := collect.FromSeq(leanSourceSeq(run, req.Source, 0, false))
		for _, op := range req.Ops {
			c = leanApplySeq(c, op)
		}
		run.built = run.reads
		if req.Group != nil {
			cut, ok := leanCall(run, func() collect.Collection[collect.Collection[int]] {
				return leanCutSeq(c, *req.Group)
			})
			run.built = run.reads
			switch {
			case !ok:
			case req.Flatten:
				flat := cut.FlatMap(func(group collect.Collection[int]) collect.Collection[int] { return group })
				leanConsume(run, flat.Seq(), strconv.Itoa, req.Stop)
			default:
				leanConsume(run, cut.Seq(), leanFormatGroup, req.Stop)
			}
			return *run
		}
		leanConsume(run, c.Seq(), strconv.Itoa, req.Stop)
		return *run
	}
	var kc collect.KeyedCollection[int, int]
	if req.World == "seq2" {
		kc = collect.FromSeq2(leanSourceSeq2(run, req.Source, 0, false))
	} else {
		kc = req.Adapter.apply(collect.FromSeq(leanSourceSeq(run, req.Source, 0, false)))
	}
	for _, op := range req.Ops {
		kc = leanApplySeq2(kc, op)
	}
	run.built = run.reads
	if req.Group != nil {
		cut, ok := leanCall(run, func() collect.Collection[collect.KeyedCollection[int, int]] {
			return leanCutSeq2(kc, *req.Group)
		})
		run.built = run.reads
		if ok {
			leanConsume(run, cut.Seq(), leanFormatGroup2, req.Stop)
		}
		return *run
	}
	switch req.End {
	case "keys":
		leanConsume(run, leanApplyAfter(kc.Keys(), req.After).Seq(), strconv.Itoa, req.Stop)
	case "values":
		leanConsume(run, leanApplyAfter(kc.Values(), req.After).Seq(), strconv.Itoa, req.Stop)
	default:
		leanConsume2(run, kc.Seq(), req.Stop)
	}
	return *run
}

// leanFloors are the shapes the generator has to make at least this many
// times. A shape that is never generated is a branch no input reaches, and
// a test that passes without it proves nothing about it.
func leanFloors() map[string]int {
	floors := map[string]int{
		"src:empty": 30, "src:one": 30, "src:short": 30, "src:long": 30,
		"src:cut": 10, "src:endless": 60, "src:huge": 30,
		"stop:never": 100, "stop:0": 100, "stop:1": 100, "stop:2": 100, "stop:3": 100,
		"depth:0": 5, "depth:1": 100, "depth:2": 100, "depth:3": 100,
		"take:negative": 30, "take:zero": 30, "take:past the end": 30, "take:within": 30,
		"skip:negative": 20, "skip:past the end": 20,
		"pred:true": 20, "pred:false": 20,
		"adapter:keyed": 20, "adapter:keyBy": 20, "adapter:mapWithKeys": 20,
		"end:pairs": 20, "end:keys": 20, "end:values": 20,
	}
	for _, world := range []string{"seq", "seq2", "adapt"} {
		// Named here, not read from the generator's list: a method that the
		// list drops has to fail its floor.
		for _, name := range []string{
			"map", "filter", "filterMap", "reject", "take", "skip", "takeWhile", "takeUntil", "skipWhile", "skipUntil",
			"reverse", "sortBy", "sortByDesc", "uniqueBy", "multiply", "slice",
		} {
			floors[world+":"+name] = 20
		}
		if world == "seq" {
			floors["seq:pad"] = 20
		}
		for _, kind := range leanGroupKinds {
			floors[world+":"+kind] = 20
		}
	}
	for _, kind := range leanGroupKinds {
		floors["group:flatten:"+kind] = 12
	}
	for tag, floor := range leanMultiFloors() {
		floors[tag] = floor
	}
	for tag, floor := range leanSetFloors() {
		floors[tag] = floor
	}
	for _, kind := range []string{"chunk", "splitIn", "split"} {
		for _, edge := range []string{"zero", "negative", "min int", "past the end", "within"} {
			floors[kind+":"+edge] = 20
		}
	}
	for _, keep := range []string{"always", "never", "ascending", "shorter", "sumBelow", "sameParity"} {
		floors["keep:"+keep] = 10
	}
	for _, key := range []string{"id", "add", "mul", "neg", "rem"} {
		floors["key:"+key] = 5
	}
	return floors
}

func TestGoAgreesWithLean(t *testing.T) {
	r := rand.New(rand.NewPCG(20260710, 1))
	var cases []leanCase
	for _, world := range []string{"seq", "seq2", "adapt"} {
		cases = append(cases, leanGenCases(r, world, 300)...)
	}
	cases = append(cases, leanGenMultiCases(r, 1600, leanMultiMethods)...)
	cases = append(cases, leanGenMultiCases(r, 3000, leanSetMethods)...)
	requests := make([]leanRequest, len(cases))
	seen := map[string]int{}
	for i, c := range cases {
		requests[i] = c.req
		for _, tag := range c.tags {
			seen[tag]++
		}
	}
	for tag, floor := range leanFloors() {
		if seen[tag] < floor {
			t.Errorf("the generator made %d cases of %q, want at least %d", seen[tag], tag, floor)
		}
	}

	answers := leanAsk(t, requests)

	outcomes := map[string]int{}
	cutShort, disagree := 0, 0
	for i, want := range answers {
		got := leanGo(requests[i])
		outcomes[want.Outcome]++
		if want.Outcome == "returned" && requests[i].Source.Kind == "endless" && got.reads < requests[i].Source.Limit {
			cutShort++
		}
		if got.outcome == want.Outcome && got.built == want.Built && slices.Equal(got.log, want.Events) {
			continue
		}
		if disagree++; disagree <= 5 {
			line, err := json.Marshal(requests[i])
			if err != nil {
				t.Fatal(err)
			}
			t.Errorf("Go and Lean disagree on %s\n  go:   %s, built %d: %s\n  lean: %s, built %d: %s",
				line, got.outcome, got.built, strings.Join(got.log, " "), want.Outcome, want.Built, strings.Join(want.Events, " "))
		}
	}
	if disagree > 0 {
		t.Errorf("Go and Lean disagree on %d of %d runs", disagree, len(answers))
	}
	answerFloors := leanMultiAnswerFloors()
	for name, floor := range leanSetAnswerFloors() {
		answerFloors[name] = floor
	}
	for name, floor := range answerFloors {
		got := 0
		for i, want := range answers {
			if requests[i].World == "multi" && leanMultiAnswerShapes(requests[i], want)[name] {
				got++
			}
		}
		if got < floor {
			t.Errorf("the Lean model gave %d runs of %q, want at least %d", got, name, floor)
		}
	}
	// The answers have to include the runs the laws are about: a source cut
	// where it would go on, an endless source that a method or the consumer
	// ended, and runs that return. Lean never says a run panics.
	for outcome, floor := range map[string]int{
		"returned": 1000, "diverged": 100, "callpanicked": 100, "callerror": 30, "panicked": 50,
	} {
		if outcomes[outcome] < floor {
			t.Errorf("the Lean model gave %d runs that %s, want at least %d", outcomes[outcome], outcome, floor)
		}
	}
	// Only MustCombine, which panics on its own, makes Lean say a run panicked.
	for i, want := range answers {
		if want.Outcome == "panicked" && requests[i].Method != "mustCombine" {
			t.Errorf("the Lean model says a run panics: %v", requests[i])
			break
		}
	}
	if cutShort < 200 {
		t.Errorf("%d runs ended an endless source before its limit, want at least 200", cutShort)
	}
}
