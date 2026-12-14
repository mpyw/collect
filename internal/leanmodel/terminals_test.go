//go:build leanmodel

// The methods that return a value, on Collection and on KeyedCollection:
// First, Last, Count, Contains, Has, Sole, MaxBy, MarshalJSONTo and the rest.
// They are the world terminals of the Lean model. A run has no consumer: the
// method reads its source and calls the functions it is given, and both are
// logged, as `r<t>` and `c:<v>`. What it returned is compared as a string, and
// a float by its bits. Random is the one that is not compared: Lean lists the
// values it may choose, and the Go side checks what it chose is one of them.
//declscope:namespace lean

package leanmodel

import (
	"encoding/json"
	jsonv2 "encoding/json/v2"
	"errors"
	"fmt"
	"iter"
	"math"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/mpyw/collect"
)

var leanTermCommon = []string{
	"first", "mustFirst", "last", "mustLast", "count", "isEmpty", "isNotEmpty", "each",
	"firstWhere", "contains", "doesntContain", "every", "hasMany", "hasSole", "sole", "mustSole",
	"search", "after", "before", "sumBy", "reduce", "avgBy", "percentage", "maxBy", "minBy",
	"medianBy", "implodeBy", "joinBy", "joinFinalBy", "random", "marshalJSONTo",
}

var (
	leanTermSeqOnly   = []string{"all"}
	leanTermKeyedOnly = []string{"get", "mustGet", "has", "hasAny", "toMap"}
)

func leanTermMethods(keyed bool) []string {
	if keyed {
		return append(slices.Clone(leanTermCommon), leanTermKeyedOnly...)
	}
	return append(slices.Clone(leanTermCommon), leanTermSeqOnly...)
}

// leanTermEarly are the methods that return before the end of a source that
// has a value they were looking for.
var leanTermEarly = map[string]bool{
	"first": true, "mustFirst": true, "isEmpty": true, "isNotEmpty": true, "firstWhere": true,
	"contains": true, "doesntContain": true, "every": true, "hasMany": true, "hasSole": true,
	"sole": true, "mustSole": true, "search": true, "after": true, "before": true, "get": true,
	"mustGet": true, "has": true, "hasAny": true, "marshalJSONTo": true,
}

// leanTermRequest is one run of a method of the world terminals.
type leanTermRequest struct {
	Fn      string     `json:"fn"`
	World   string     `json:"world"`
	Method  string     `json:"method"`
	Keyed   bool       `json:"keyed"`
	Source  leanSource `json:"source"`
	Closing bool       `json:"closing,omitempty"`
	// Arg is the predicate or the function of the method, and Sel what a
	// keyed one reads of the pair.
	Arg       map[string]any `json:"arg,omitempty"`
	Sel       string         `json:"sel,omitempty"`
	Initial   int            `json:"initial"`   // Reduce
	Precision int            `json:"precision"` // Percentage
	Sep       string         `json:"sep"`       // ImplodeBy, JoinBy
	Glue      string         `json:"glue"`      // JoinFinalBy
	FinalGlue string         `json:"finalGlue"`
	Key       int            `json:"key"`            // Get, MustGet
	Keys      []int          `json:"keys,omitempty"` // Has, HasAny
	// BadMod makes a value that is a multiple of it fail to marshal, and
	// KeyShapes says what each key of 0 to 3 marshals to, for MarshalJSONTo.
	BadMod    int   `json:"badMod,omitempty"`
	KeyShapes []int `json:"keyShapes,omitempty"`

	pred leanPred
	fn   leanFn
}

type leanTermCase struct {
	req  leanTermRequest
	tags []string
}

// leanTermRun is what the Go side did: the log of the run, and what the
// method returned.
type leanTermRun struct {
	leanRun
	result string
}

// leanTermBadValue is an int that does not marshal when it is a multiple of
// mod.
type leanTermBadValue struct{ v, mod int }

var errLeanTermBad = errors.New("a value that does not marshal")

func (b leanTermBadValue) MarshalJSON() ([]byte, error) {
	if b.mod != 0 && b.v%b.mod == 0 {
		return nil, errLeanTermBad
	}
	return []byte(strconv.Itoa(b.v)), nil
}

// leanTermKey is a key that marshals as the shape of its number says: a
// string, a number, a boolean, an array or null.
type leanTermKey struct {
	k      int
	shapes [4]int
}

func (k leanTermKey) MarshalJSON() ([]byte, error) {
	switch k.shapes[k.k%4] {
	case 0:
		return []byte(`"k` + strconv.Itoa(k.k) + `"`), nil
	case 1:
		return []byte(strconv.Itoa(k.k)), nil
	case 2:
		return []byte(strconv.FormatBool(k.k%2 == 0)), nil
	case 3:
		return []byte(`[` + strconv.Itoa(k.k) + `]`), nil
	}
	return []byte("null"), nil
}

func leanTermPair(k, v int) string { return strconv.Itoa(k) + "," + strconv.Itoa(v) }

func leanTermBool(b bool) string { return strconv.FormatBool(b) }

func leanTermFloat(f float64, ok bool) string {
	if !ok {
		return "none"
	}
	return strconv.FormatUint(math.Float64bits(f), 10)
}

func leanTermOpt(v int, ok bool) string {
	if !ok {
		return "none"
	}
	return strconv.Itoa(v)
}

func leanTermOptPair(k, v int, ok bool) string {
	if !ok {
		return "none"
	}
	return leanTermPair(k, v)
}

// leanTermFinish turns a panic of the run into its outcome. The two errors of
// the Must methods are the panic that Lean calls panicked.
func leanTermFinish(run *leanTermRun) {
	switch r := recover(); r.(type) {
	case nil:
	case leanDivergedValue:
		run.outcome = "diverged"
	default:
		if err, ok := r.(error); ok &&
			(errors.Is(err, collect.ErrItemNotFound) || errors.Is(err, collect.ErrMultipleItemsFound)) {
			run.outcome = "panicked"
		} else {
			run.outcome = "panicked: " + fmt.Sprint(r)
		}
	}
}

func leanTermSole(err error) string {
	switch {
	case errors.Is(err, collect.ErrItemNotFound):
		return "notfound"
	case errors.Is(err, collect.ErrMultipleItemsFound):
		return "multiple"
	}
	return ""
}

func leanTermJSON(v any) string {
	out, err := jsonv2.Marshal(v)
	if err != nil {
		return "error"
	}
	return string(out)
}

// leanTermJSONEncode marshals as a diverging source does: the panic that cuts
// it passes through json.Marshal untouched.
func leanTermCall(run *leanTermRun, fn func() string) {
	defer leanTermFinish(run)
	run.result = fn()
}

func leanTermGo(req leanTermRequest) leanTermRun {
	run := &leanTermRun{}
	run.outcome = "returned"
	if req.Keyed {
		leanTermCall(run, func() string { return leanTermGoKeyed(run, req) })
	} else {
		leanTermCall(run, func() string { return leanTermGoSeq(run, req) })
	}
	if run.outcome != "returned" {
		run.result = ""
	}
	return *run
}

func (r *leanTermRun) call(label string) { r.log = append(r.log, "c:"+label) }

func leanTermGoSeq(run *leanTermRun, req leanTermRequest) string {
	src := leanSourceSeq(&run.leanRun, req.Source, 0, req.Closing)
	c := collect.FromSeq(src)
	p, f := req.pred.fn(), req.fn.fn()
	match := func(v int) bool { run.call(strconv.Itoa(v)); return p(v) }
	num := func(v int) int { run.call(strconv.Itoa(v)); return f(v) }
	str := func(v int) string { return strconv.Itoa(num(v)) }
	switch req.Method {
	case "first":
		return leanTermOpt(c.First())
	case "mustFirst":
		return strconv.Itoa(c.MustFirst())
	case "last":
		return leanTermOpt(c.Last())
	case "mustLast":
		return strconv.Itoa(c.MustLast())
	case "count":
		return strconv.Itoa(c.Count())
	case "isEmpty":
		return leanTermBool(c.IsEmpty())
	case "isNotEmpty":
		return leanTermBool(c.IsNotEmpty())
	case "all":
		vals := c.All()
		out := make([]string, len(vals))
		for i, v := range vals {
			out[i] = strconv.Itoa(v)
		}
		return strings.Join(out, " ")
	case "each":
		c.Each(func(v int) { run.call(strconv.Itoa(v)) })
		return ""
	case "firstWhere":
		return leanTermOpt(c.FirstWhere(match))
	case "contains":
		return leanTermBool(c.Contains(match))
	case "doesntContain":
		return leanTermBool(c.DoesntContain(match))
	case "every":
		return leanTermBool(c.Every(match))
	case "hasMany":
		return leanTermBool(c.HasMany())
	case "hasSole":
		return leanTermBool(c.HasSole())
	case "sole":
		v, err := c.Sole()
		if err != nil {
			return leanTermSole(err)
		}
		return strconv.Itoa(v)
	case "mustSole":
		return strconv.Itoa(c.MustSole())
	case "search":
		return leanTermOpt(c.Search(match))
	case "after":
		return leanTermOpt(c.After(match))
	case "before":
		return leanTermOpt(c.Before(match))
	case "sumBy":
		return strconv.Itoa(c.SumBy(num))
	case "reduce":
		return strconv.Itoa(c.Reduce(func(acc, v int) int { return acc*2 + num(v) }, req.Initial))
	case "avgBy":
		return leanTermFloat(c.AvgBy(func(v int) float64 { return float64(num(v)) }))
	case "percentage":
		return leanTermFloat(c.Percentage(match, req.Precision))
	case "maxBy":
		return leanTermOpt(c.MaxBy(num))
	case "minBy":
		return leanTermOpt(c.MinBy(num))
	case "medianBy":
		return leanTermFloat(c.MedianBy(func(v int) float64 { return float64(num(v)) }))
	case "implodeBy":
		return c.ImplodeBy(str, req.Sep)
	case "joinBy":
		return c.JoinBy(str, req.Sep)
	case "joinFinalBy":
		return c.JoinFinalBy(str, req.Glue, req.FinalGlue)
	case "random":
		v, ok := c.Random()
		if !ok {
			return "none"
		}
		return "some:" + strconv.Itoa(v)
	case "marshalJSONTo":
		bad := collect.FromSeq(src).Map(func(v int) leanTermBadValue { return leanTermBadValue{v, req.BadMod} })
		return leanTermJSON(bad)
	}
	panic("unknown method " + req.Method)
}

func leanTermGoKeyed(run *leanTermRun, req leanTermRequest) string {
	src := leanSourceSeq2(&run.leanRun, req.Source, 0, req.Closing)
	c := collect.FromSeq2(src)
	p, f, sel := req.pred.fn(), req.fn.fn(), leanSel(req.Sel)
	match := func(k, v int) bool { run.call(leanTermPair(k, v)); return p(sel(k, v)) }
	num := func(k, v int) int { run.call(leanTermPair(k, v)); return f(sel(k, v)) }
	str := func(k, v int) string { return strconv.Itoa(num(k, v)) }
	switch req.Method {
	case "first":
		return leanTermOptPair(c.First())
	case "mustFirst":
		return leanTermPair(c.MustFirst())
	case "last":
		return leanTermOptPair(c.Last())
	case "mustLast":
		return leanTermPair(c.MustLast())
	case "count":
		return strconv.Itoa(c.Count())
	case "isEmpty":
		return leanTermBool(c.IsEmpty())
	case "isNotEmpty":
		return leanTermBool(c.IsNotEmpty())
	case "each":
		c.Each(func(k, v int) { run.call(leanTermPair(k, v)) })
		return ""
	case "firstWhere":
		return leanTermOptPair(c.FirstWhere(match))
	case "contains":
		return leanTermBool(c.Contains(match))
	case "doesntContain":
		return leanTermBool(c.DoesntContain(match))
	case "every":
		return leanTermBool(c.Every(match))
	case "hasMany":
		return leanTermBool(c.HasMany())
	case "hasSole":
		return leanTermBool(c.HasSole())
	case "sole":
		k, v, err := c.Sole()
		if err != nil {
			return leanTermSole(err)
		}
		return leanTermPair(k, v)
	case "mustSole":
		return leanTermPair(c.MustSole())
	case "search":
		return leanTermOpt(c.Search(match))
	case "after":
		return leanTermOptPair(c.After(match))
	case "before":
		return leanTermOptPair(c.Before(match))
	case "sumBy":
		return strconv.Itoa(c.SumBy(num))
	case "reduce":
		return strconv.Itoa(c.Reduce(func(acc, k, v int) int { return acc*2 + num(k, v) }, req.Initial))
	case "avgBy":
		return leanTermFloat(c.AvgBy(func(k, v int) float64 { return float64(num(k, v)) }))
	case "percentage":
		return leanTermFloat(c.Percentage(match, req.Precision))
	case "maxBy":
		return leanTermOpt(c.MaxBy(num))
	case "minBy":
		return leanTermOpt(c.MinBy(num))
	case "medianBy":
		return leanTermFloat(c.MedianBy(func(k, v int) float64 { return float64(num(k, v)) }))
	case "implodeBy":
		return c.ImplodeBy(str, req.Sep)
	case "joinBy":
		return c.JoinBy(str, req.Sep)
	case "joinFinalBy":
		return c.JoinFinalBy(str, req.Glue, req.FinalGlue)
	case "random":
		k, v, ok := c.Random()
		if !ok {
			return "none"
		}
		return "some:" + leanTermPair(k, v)
	case "get":
		return leanTermOpt(c.Get(req.Key))
	case "mustGet":
		return strconv.Itoa(c.MustGet(req.Key))
	case "has":
		return leanTermBool(c.Has(req.Keys...))
	case "hasAny":
		return leanTermBool(c.HasAny(req.Keys...))
	case "toMap":
		m := c.ToMap()
		keys := make([]int, 0, len(m))
		for k := range m {
			keys = append(keys, k)
		}
		slices.Sort(keys)
		out := make([]string, len(keys))
		for i, k := range keys {
			out[i] = strconv.Itoa(k) + "=" + strconv.Itoa(m[k])
		}
		return strings.Join(out, " ")
	case "marshalJSONTo":
		bad := collect.FromSeq2(leanTermJSONPairs(src, req))
		return leanTermJSON(bad)
	}
	panic("unknown method " + req.Method)
}

func leanTermJSONPairs(src iter.Seq2[int, int], req leanTermRequest) iter.Seq2[leanTermKey, leanTermBadValue] {
	var shapes [4]int
	copy(shapes[:], req.KeyShapes)
	return func(yield func(leanTermKey, leanTermBadValue) bool) {
		for k, v := range src {
			if !yield(leanTermKey{k, shapes}, leanTermBadValue{v, req.BadMod}) {
				return
			}
		}
	}
}

// leanTermGen makes the cases of one round: a method, the form, a shape of
// source and the arguments, with and without a source that closes.
func leanTermGen(r *rand.Rand, round int) leanTermCase {
	keyed := round%2 == 1
	methods := leanTermMethods(keyed)
	method := methods[(round/2)%len(methods)]
	shape := (round / (2 * len(methods))) % 9
	src, tags := leanGroupsSource(r, keyed, shape)
	req := leanTermRequest{Fn: "run", World: "terminals", Method: method, Keyed: keyed, Source: src}
	form := "collection"
	if keyed {
		form = "keyed"
		req.Sel = []string{"key", "value", "sum"}[r.IntN(3)]
	}
	tags = append(tags, "m:"+method, "m:"+method+":"+form, method+":shape"+strconv.Itoa(shape))
	if r.IntN(3) == 0 {
		req.Closing = true
		tags = append(tags, "src:closing", method+":closing")
	}
	req.pred, req.fn = leanGenPred(r, 1), leanGenFn(r)
	req.Arg = req.pred.spec()
	switch method {
	case "sumBy", "reduce", "avgBy", "maxBy", "minBy", "medianBy", "implodeBy", "joinBy", "joinFinalBy":
		req.Arg = req.fn.spec()
		tags = append(tags, "fn:"+req.fn.kind)
	default:
		tags = append(tags, "pred:"+req.pred.kind)
	}
	req.Initial = r.IntN(5) - 2
	req.Precision = []int{-5, -3, -1, 0, 1, 2, 2, 3, 15, 16, 40}[r.IntN(11)]
	req.Sep = []string{"", ",", ", ", "--"}[r.IntN(4)]
	req.Glue = []string{", ", ",", ""}[r.IntN(3)]
	req.FinalGlue = []string{" and ", "&", ""}[r.IntN(3)]
	req.Key = r.IntN(5)
	for range r.IntN(4) {
		req.Keys = append(req.Keys, r.IntN(5))
	}
	switch len(req.Keys) {
	case 0:
		tags = append(tags, "keys:none")
	case 1:
		tags = append(tags, "keys:one")
	default:
		tags = append(tags, "keys:many")
	}
	if r.IntN(2) == 0 {
		req.BadMod = 2 + r.IntN(4)
	}
	req.KeyShapes = make([]int, 4)
	for i := range req.KeyShapes {
		req.KeyShapes[i] = []int{0, 0, 1, 2, 3, 4}[r.IntN(6)]
	}
	return leanTermCase{req, tags}
}

func leanTermFloors() map[string]int {
	floors := map[string]int{
		"src:closing": 500, "src:empty": 100, "src:one": 100, "src:short": 100, "src:long": 100,
		"src:huge": 100, "src:endless": 100, "groups:cut": 30,
		"fn:id": 50, "fn:add": 50, "fn:mul": 50, "fn:neg": 50, "fn:rem": 50,
		"pred:true": 30, "pred:false": 30, "pred:lt": 50, "pred:gt": 50, "pred:rem": 50,
		"keys:none": 30, "keys:one": 30, "keys:many": 30,
	}
	for _, keyed := range []bool{false, true} {
		form := map[bool]string{false: "collection", true: "keyed"}[keyed]
		for _, method := range leanTermMethods(keyed) {
			floors["m:"+method+":"+form] = 100
			for shape := 0; shape < 9; shape++ {
				floors[method+":shape"+strconv.Itoa(shape)] = 10
			}
		}
	}
	return floors
}

func leanTermReads(events []string) int {
	reads := 0
	for _, e := range events {
		if strings.HasPrefix(e, "r") {
			reads++
		}
	}
	return reads
}

// leanTermAnswerShapes says which shapes of answer a run is, which show it
// reached what the method does at the end: it returned before the end of its
// source, it went through everything, a source cut, it panicked.
func leanTermAnswerShapes(req leanTermRequest, want leanAnswer) map[string]bool {
	shapes := map[string]bool{}
	m := req.Method
	reads := leanTermReads(want.Events)
	calls := 0
	for _, e := range want.Events {
		if strings.HasPrefix(e, "c:") {
			calls++
		}
	}
	list := req.Source.Kind == "list"
	switch want.Outcome {
	case "returned":
		if leanTermEarly[m] && (!list || reads < req.Source.length()) {
			shapes[m+":returned before the end"] = true
		}
		if list && reads >= req.Source.length() {
			shapes[m+":went through every value"] = true
		}
		if req.Closing && reads > 0 && (!list || reads > req.Source.length()) {
			shapes[m+":closed"] = true
		}
		if want.Result == "none" || want.Result == "notfound" || want.Result == "error" {
			shapes[m+":no value"] = true
		} else {
			shapes[m+":a value"] = true
		}
		if want.Result == "multiple" {
			shapes[m+":more than one"] = true
		}
		if calls > 0 {
			shapes[m+":called"] = true
		}
	case "diverged":
		shapes[m+":diverges"] = true
	case "panicked":
		shapes[m+":panics"] = true
	}
	return shapes
}

func leanTermAnswerFloors() map[string]int {
	floors := map[string]int{}
	for _, keyed := range []bool{false, true} {
		for _, m := range leanTermMethods(keyed) {
			floors[m+":went through every value"] = 20
			floors[m+":a value"] = 20
			if leanTermEarly[m] && m != "mustSole" {
				floors[m+":returned before the end"] = 20
			}
		}
	}
	for _, m := range []string{"mustFirst", "mustLast", "mustSole", "mustGet"} {
		floors[m+":panics"] = 20
	}
	for _, m := range []string{"first", "last", "firstWhere", "after", "before", "search", "get", "avgBy", "maxBy",
		"minBy", "medianBy", "percentage", "random", "sole"} {
		floors[m+":no value"] = 20
	}
	floors["sole:more than one"] = 20
	floors["marshalJSONTo:no value"] = 30
	floors["each:called"] = 50
	for _, m := range []string{"first", "last", "count", "sumBy", "reduce", "toMap", "implodeBy", "maxBy", "random", "all"} {
		floors[m+":diverges"] = 3
	}
	for _, m := range []string{"first", "contains", "hasMany", "firstWhere"} {
		floors[m+":closed"] = 10
	}
	return floors
}

// leanTermCheckRandom checks Random against what Lean lists: it read what the
// Lean model says, and chose a value of the source, or none for an empty one.
func leanTermCheckRandom(got leanTermRun, want leanAnswer) string {
	if got.outcome != want.Outcome || !slices.Equal(got.log, want.Events) {
		return fmt.Sprintf("go: %s: %s\n  lean: %s: %s",
			got.outcome, strings.Join(got.log, " "), want.Outcome, strings.Join(want.Events, " "))
	}
	if want.Outcome != "returned" {
		return ""
	}
	if want.Result == "none" {
		if got.result != "none" {
			return "Random chose " + got.result + " from nothing"
		}
		return ""
	}
	values := strings.Fields(strings.TrimPrefix(want.Result, "some:"))
	if !strings.HasPrefix(got.result, "some:") || !slices.Contains(values, strings.TrimPrefix(got.result, "some:")) {
		return fmt.Sprintf("Random chose %q, not one of %v", got.result, values)
	}
	return ""
}

func TestGoAgreesWithLeanTerminals(t *testing.T) {
	r := rand.New(rand.NewPCG(20261214, 1))
	var cases []leanTermCase
	rounds := 2 * 38 * 9 * 16
	for round := 0; round < rounds; round++ {
		cases = append(cases, leanTermGen(r, round))
	}
	requests := make([]leanTermRequest, len(cases))
	seen := map[string]int{}
	for i, c := range cases {
		requests[i] = c.req
		for _, tag := range c.tags {
			seen[tag]++
		}
	}
	for tag, floor := range leanTermFloors() {
		if seen[tag] < floor {
			t.Errorf("the generator made %d cases of %q, want at least %d", seen[tag], tag, floor)
		}
	}

	answers := leanAsk(t, requests)

	disagree := 0
	outcomes := map[string]int{}
	answerShapes := map[string]int{}
	report := func(req leanTermRequest, problem string) {
		if disagree++; disagree <= 5 {
			line, err := json.Marshal(req)
			if err != nil {
				t.Fatal(err)
			}
			t.Errorf("Go and Lean disagree on %s\n  %s", line, problem)
		}
	}
	for i, want := range answers {
		req := requests[i]
		outcomes[want.Outcome]++
		for shape, is := range leanTermAnswerShapes(req, want) {
			if is {
				answerShapes[shape]++
			}
		}
		runs := 1
		if req.Method == "random" {
			runs = 4
		}
		for range runs {
			got := leanTermGo(req)
			if req.Method == "random" {
				if problem := leanTermCheckRandom(got, want); problem != "" {
					report(req, problem)
				}
				continue
			}
			if got.outcome != want.Outcome || !slices.Equal(got.log, want.Events) || got.result != want.Result {
				report(req, fmt.Sprintf("go:   %s, result %q: %s\n  lean: %s, result %q: %s",
					got.outcome, got.result, strings.Join(got.log, " "),
					want.Outcome, want.Result, strings.Join(want.Events, " ")))
			}
		}
	}
	if disagree > 0 {
		t.Errorf("Go and Lean disagree on %d of %d runs", disagree, len(answers))
	}
	t.Logf("%d runs, by outcome %v", len(answers), outcomes)
	for shape, floor := range leanTermAnswerFloors() {
		if answerShapes[shape] < floor {
			t.Errorf("the Lean model gave %d runs of %q, want at least %d", answerShapes[shape], shape, floor)
		}
	}
	for outcome, floor := range map[string]int{"returned": 5000, "diverged": 300, "panicked": 100} {
		if outcomes[outcome] < floor {
			t.Errorf("the Lean model gave %d runs that %s, want at least %d", outcomes[outcome], outcome, floor)
		}
	}
}
