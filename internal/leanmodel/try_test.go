//go:build leanmodel

// TryCollection and TryKeyedCollection: a chain of results, read lazily or
// by a method that returns a value. They are the world try of the Lean
// model. A value of the source is an error when errMod divides it, and a
// function of the generator fails where its fail predicate says so, with
// the error x + 100 of the number x it reads.
//declscope:namespace lean

package leanmodel

import (
	"encoding/json"
	"iter"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/mpyw/collect"
)

type leanTryRequest struct {
	Fn      string         `json:"fn"`
	World   string         `json:"world"`
	Keyed   bool           `json:"keyed"`
	Sel     string         `json:"sel,omitempty"`
	Entry   string         `json:"entry"` // try (Collection.Try) or fromSeq (TryFromSeq, TryFromEntries)
	ErrMod  int            `json:"errMod"`
	Closing bool           `json:"closing,omitempty"`
	Source  leanSource     `json:"source"`
	Ops     []leanTryOp    `json:"ops"`
	Project string         `json:"project,omitempty"` // keys or values, of a keyed chain
	End     string         `json:"end"`
	Fail    map[string]any `json:"fail,omitempty"` // the function of each
	Stop    *int           `json:"stop"`

	fail leanPred
}

// leanTryOp is Map, Filter, TakeWhile, Take or Skip of a chain of results.
type leanTryOp struct {
	name string
	n    int
	pred leanPred
	f    leanFn
	fail leanPred
}

func (o leanTryOp) MarshalJSON() ([]byte, error) {
	m := map[string]any{"op": o.name, "fail": o.fail.spec()}
	switch o.name {
	case "take", "skip":
		m["n"] = o.n
	case "map":
		m["fn"] = o.f.spec()
	default:
		m["arg"] = o.pred.spec()
	}
	return json.Marshal(m)
}

type leanTryCase struct {
	req  leanTryRequest
	tags []string
}

// leanTryErr is an error of the world: the value of the source that is one,
// or x + 100 of a function that failed on x.
type leanTryErr int

func (e leanTryErr) Error() string { return "e:" + strconv.Itoa(int(e)) }

var (
	leanTryLazyEnds     = []string{"seq", "skipErrors", "must", "partValues", "partErrors"}
	leanTryTerminalEnds = []string{"all", "eager", "count", "first", "each", "eagerJoinErrors"}
	leanTryOpNames      = []string{"map", "filter", "takeWhile", "take", "skip"}
)

// leanTryFailing is a function of the generator that fails where fail says.
func leanTryFailing[R any](fail leanPred, f func(int) R) func(int) (R, error) {
	failFn := fail.fn()
	return func(x int) (R, error) {
		if failFn(x) {
			var zero R
			return zero, leanTryErr(x + 100)
		}
		return f(x), nil
	}
}

func leanTryApply(c collect.TryCollection[int], op leanTryOp) collect.TryCollection[int] {
	switch op.name {
	case "map":
		return c.Map(leanTryFailing(op.fail, op.f.fn()))
	case "filter":
		return c.Filter(leanTryFailing(op.fail, op.pred.fn()))
	case "takeWhile":
		return c.TakeWhile(leanTryFailing(op.fail, op.pred.fn()))
	case "take":
		return c.Take(op.n)
	}
	return c.Skip(op.n)
}

func leanTryApply2(c collect.TryKeyedCollection[int, int], op leanTryOp, sel func(k, v int) int) collect.TryKeyedCollection[int, int] {
	switch op.name {
	case "map":
		f := leanTryFailing(op.fail, op.f.fn())
		return c.Map(func(k, v int) (int, error) { return f(sel(k, v)) })
	case "filter":
		p := leanTryFailing(op.fail, op.pred.fn())
		return c.Filter(func(k, v int) (bool, error) { return p(sel(k, v)) })
	case "takeWhile":
		p := leanTryFailing(op.fail, op.pred.fn())
		return c.TakeWhile(func(k, v int) (bool, error) { return p(sel(k, v)) })
	case "take":
		return c.Take(op.n)
	}
	return c.Skip(op.n)
}

func leanTryRes[V any](v V, err error, format func(V) string) string {
	if err != nil {
		return err.Error()
	}
	return format(v)
}

func leanTryPair(e collect.Entry[int, int]) string { return leanTermPair(e.Key, e.Value) }

// leanTryConsume ranges over the results as a terminal method would, and
// breaks after the stop'th.
func leanTryConsume[V any](run *leanRun, seq iter.Seq2[V, error], format func(V) string, stop *int) {
	leanConsume(run, func(yield func(string) bool) {
		for v, err := range seq {
			if !yield(leanTryRes(v, err, format)) {
				return
			}
		}
	}, func(s string) string { return s }, stop)
}

// leanTryEnd ends a chain of Collection-like results, values or pairs.
type leanTryEnd[V any] struct {
	run    *leanRun
	result *string
	req    leanTryRequest
	format func(V) string
	sel    func(V) int
}

func (e leanTryEnd[V]) values(seq iter.Seq[V]) {
	leanConsume(e.run, seq, e.format, e.req.Stop)
}

func (e leanTryEnd[V]) join(vs []V) string {
	parts := make([]string, len(vs))
	for i, v := range vs {
		parts[i] = e.format(v)
	}
	return strings.Join(parts, " ")
}

// terminal makes the call of a method that returns a value, and logs its
// result, or how the run ended.
func (e leanTryEnd[V]) terminal(call func() string) {
	defer leanFinish(e.run)
	*e.result = call()
	e.run.outcome = "returned"
}

func (e leanTryEnd[V]) each(each func(func(V) error) error) {
	fail := e.req.fail.fn()
	e.terminal(func() string {
		err := each(func(v V) error {
			e.run.log = append(e.run.log, "c:"+e.format(v))
			if x := e.sel(v); fail(x) {
				return leanTryErr(x + 100)
			}
			return nil
		})
		if err != nil {
			return err.Error()
		}
		return "none"
	})
}

func leanTryJoined(err error) string {
	if err == nil {
		return ""
	}
	joined, ok := err.(interface{ Unwrap() []error })
	if !ok {
		return err.Error()
	}
	var parts []string
	for _, e := range joined.Unwrap() {
		parts = append(parts, e.Error())
	}
	return strings.Join(parts, " ")
}

func leanTryGoSeq(run *leanRun, result *string, req leanTryRequest, c collect.TryCollection[int]) {
	e := leanTryEnd[int]{run: run, result: result, req: req, format: strconv.Itoa, sel: func(v int) int { return v }}
	switch req.End {
	case "seq":
		leanTryConsume(run, c.Seq2(), strconv.Itoa, req.Stop)
	case "skipErrors":
		e.values(c.SkipErrors().Seq())
	case "must":
		e.values(c.Must().Seq())
	case "partValues":
		values, _ := c.PartitionErrors()
		e.values(values.Seq())
	case "partErrors":
		_, errs := c.PartitionErrors()
		leanConsume(run, errs.Seq(), error.Error, req.Stop)
	case "all":
		e.terminal(func() string { vs, err := c.All(); return leanTryRes(vs, err, e.join) })
	case "eager":
		e.terminal(func() string {
			got, err := c.Eager()
			return leanTryRes(got, err, func(got collect.Collection[int]) string { return e.join(got.All()) })
		})
	case "count":
		e.terminal(func() string { n, err := c.Count(); return leanTryRes(n, err, strconv.Itoa) })
	case "first":
		e.terminal(func() string {
			v, ok, err := c.First()
			return leanTryRes(v, err, func(v int) string { return leanTermOpt(v, ok) })
		})
	case "each":
		e.each(c.Each)
	case "eagerJoinErrors":
		e.terminal(func() string { got, err := c.EagerJoinErrors(); return e.join(got.All()) + "|" + leanTryJoined(err) })
	}
}

func leanTryGoKeyed(run *leanRun, result *string, req leanTryRequest, c collect.TryKeyedCollection[int, int]) {
	sel := leanSel(req.Sel)
	e := leanTryEnd[collect.Entry[int, int]]{run: run, result: result, req: req, format: leanTryPair,
		sel: func(p collect.Entry[int, int]) int { return sel(p.Key, p.Value) }}
	pairs := func(kc collect.KeyedCollection[int, int]) iter.Seq[collect.Entry[int, int]] {
		return func(yield func(collect.Entry[int, int]) bool) {
			for k, v := range kc.Seq() {
				if !yield(collect.E(k, v)) {
					return
				}
			}
		}
	}
	all := func(kc collect.KeyedCollection[int, int]) string { return e.join(slices.Collect(pairs(kc))) }
	switch req.End {
	case "seq":
		leanTryConsume(run, c.Entries().Seq2(), leanTryPair, req.Stop)
	case "skipErrors":
		e.values(pairs(c.SkipErrors()))
	case "must":
		e.values(pairs(c.Must()))
	case "partValues":
		values, _ := c.PartitionErrors()
		e.values(pairs(values))
	case "partErrors":
		_, errs := c.PartitionErrors()
		leanConsume(run, errs.Seq(), error.Error, req.Stop)
	case "toMap":
		e.terminal(func() string { m, err := c.ToMap(); return leanTryRes(m, err, leanTryMap) })
	case "eager":
		e.terminal(func() string { got, err := c.Eager(); return leanTryRes(got, err, all) })
	case "count":
		e.terminal(func() string { n, err := c.Count(); return leanTryRes(n, err, strconv.Itoa) })
	case "first":
		e.terminal(func() string {
			k, v, ok, err := c.First()
			return leanTryRes(v, err, func(v int) string { return leanTermOptPair(k, v, ok) })
		})
	case "each":
		e.each(func(f func(collect.Entry[int, int]) error) error {
			return c.Each(func(k, v int) error { return f(collect.E(k, v)) })
		})
	case "eagerJoinErrors":
		e.terminal(func() string { got, err := c.EagerJoinErrors(); return all(got) + "|" + leanTryJoined(err) })
	}
}

// leanTryMap is a map as the Lean model writes one: its pairs by key.
func leanTryMap(m map[int]int) string {
	keys := slices.Sorted(func(yield func(int) bool) {
		for k := range m {
			if !yield(k) {
				return
			}
		}
	})
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = strconv.Itoa(k) + "=" + strconv.Itoa(m[k])
	}
	return strings.Join(parts, " ")
}

// leanTryGo runs a request on collect, and returns the run and what the
// method returned.
func leanTryGo(req leanTryRequest) (leanRun, string) {
	run := &leanRun{}
	var result string
	isErr := func(v int) bool { return req.ErrMod != 0 && v%req.ErrMod == 0 }
	if !req.Keyed {
		src := leanSourceSeq(run, req.Source, 0, req.Closing)
		var c collect.TryCollection[int]
		if req.Entry == "try" {
			c = collect.FromSeq(src).Try()
		} else {
			c = collect.TryFromSeq(func(yield func(int, error) bool) {
				for v := range src {
					if isErr(v) {
						if !yield(0, leanTryErr(v)) {
							return
						}
					} else if !yield(v, nil) {
						return
					}
				}
			})
		}
		for _, op := range req.Ops {
			c = leanTryApply(c, op)
		}
		leanTryGoSeq(run, &result, req, c)
		return *run, result
	}
	src := leanSourceSeq2(run, req.Source, 0, req.Closing)
	var c collect.TryKeyedCollection[int, int]
	if req.Entry == "try" {
		c = collect.FromSeq2(src).Try()
	} else {
		c = collect.TryFromEntries(func(yield func(collect.Entry[int, int], error) bool) {
			for k, v := range src {
				if isErr(v) {
					if !yield(collect.Entry[int, int]{}, leanTryErr(v)) {
						return
					}
				} else if !yield(collect.E(k, v), nil) {
					return
				}
			}
		})
	}
	sel := leanSel(req.Sel)
	for _, op := range req.Ops {
		c = leanTryApply2(c, op, sel)
	}
	switch req.Project {
	case "keys":
		leanTryGoSeq(run, &result, req, c.Keys())
	case "values":
		leanTryGoSeq(run, &result, req, c.Values())
	default:
		leanTryGoKeyed(run, &result, req, c)
	}
	return *run, result
}

// leanTryGenFail is a fail predicate: never, half of the time, so that most
// chains read on past their functions.
func leanTryGenFail(r *rand.Rand) leanPred {
	if r.IntN(2) == 0 {
		return leanPred{kind: "false"}
	}
	return leanGenPred(r, 1)
}

func leanTryGen(r *rand.Rand, round int) leanTryCase {
	keyed := round%2 == 1
	world := map[bool]string{false: "seq", true: "seq2"}[keyed]
	src, tags := leanGenSource(r, world)
	req := leanTryRequest{Fn: "run", World: "try", Keyed: keyed, Entry: "fromSeq", Source: src, Ops: []leanTryOp{}}
	kind := "C"
	if keyed {
		kind = "K"
		req.Sel = []string{"key", "value", "sum"}[r.IntN(3)]
		switch r.IntN(4) {
		case 0:
			req.Project, kind = "keys", "keys"
		case 1:
			req.Project, kind = "values", "values"
		}
	}
	tags = append(tags, "try:"+kind)
	if r.IntN(4) == 0 {
		req.Entry = "try"
		tags = append(tags, "try:entry:try")
	} else {
		req.ErrMod = leanIntArg(r, 0, 2, 3, 3, 4)
		if req.ErrMod != 0 {
			tags = append(tags, "try:source errors")
		}
	}
	if r.IntN(4) == 0 {
		req.Closing = true
		tags = append(tags, "try:closing")
	}
	for range r.IntN(4) {
		op := leanTryOp{name: leanTryOpNames[r.IntN(len(leanTryOpNames))], fail: leanTryGenFail(r)}
		switch op.name {
		case "take", "skip":
			op.n = leanIntArg(r, -2, -1, 0, 1, 2, 3, 5)
			if op.n < 0 {
				tags = append(tags, "try:"+op.name+":negative")
			}
		case "map":
			op.f = leanGenFn(r)
		default:
			op.pred = leanGenPred(r, 1)
		}
		if op.fail.kind != "false" && op.name != "take" && op.name != "skip" {
			tags = append(tags, "try:fail:"+op.name)
		}
		tags = append(tags, "try:op:"+op.name)
		req.Ops = append(req.Ops, op)
	}
	ends := slices.Concat(leanTryLazyEnds, leanTryTerminalEnds)
	if kind == "K" {
		ends[slices.Index(ends, "all")] = "toMap"
	}
	req.End = ends[r.IntN(len(ends))]
	tags = append(tags, "try:"+kind+":end:"+req.End)
	if req.End == "each" {
		req.fail = leanTryGenFail(r)
		req.Fail = req.fail.spec()
	}
	if slices.Contains(leanTryLazyEnds, req.End) && r.IntN(3) > 0 {
		stop := r.IntN(4)
		req.Stop = &stop
	}
	return leanTryCase{req: req, tags: tags}
}

func leanTryFloors() map[string]int {
	floors := map[string]int{
		"src:endless": 100, "src:empty": 50, "src:cut": 20,
		"try:entry:try": 200, "try:source errors": 300, "try:closing": 200,
		"try:take:negative": 50, "try:skip:negative": 50,
	}
	for _, name := range []string{"map", "filter", "takeWhile", "take", "skip"} {
		floors["try:op:"+name] = 300
	}
	for _, name := range []string{"map", "filter", "takeWhile"} {
		floors["try:fail:"+name] = 100
	}
	for _, kind := range []string{"C", "K", "keys", "values"} {
		floors["try:"+kind] = 200
		for _, end := range slices.Concat(leanTryLazyEnds, leanTryTerminalEnds) {
			if kind == "K" && end == "all" {
				end = "toMap"
			}
			floors["try:"+kind+":end:"+end] = 15
		}
	}
	return floors
}

func TestGoAgreesWithLeanTry(t *testing.T) {
	r := rand.New(rand.NewPCG(20261215, 1))
	var cases []leanTryCase
	for round := range 6000 {
		cases = append(cases, leanTryGen(r, round))
	}
	requests := make([]leanTryRequest, len(cases))
	seen := map[string]int{}
	for i, c := range cases {
		requests[i] = c.req
		for _, tag := range c.tags {
			seen[tag]++
		}
	}
	for tag, floor := range leanTryFloors() {
		if seen[tag] < floor {
			t.Errorf("the generator made %d cases of %q, want at least %d", seen[tag], tag, floor)
		}
	}

	answers := leanAsk(t, requests)

	outcomes := map[string]int{}
	shapes := map[string]int{}
	disagree := 0
	for i, want := range answers {
		got, result := leanTryGo(requests[i])
		outcomes[want.Outcome]++
		if strings.Contains(want.Result, "e:") || slices.ContainsFunc(want.Events, func(e string) bool { return strings.Contains(e, ":e:") }) {
			shapes["an error"]++
		}
		if requests[i].End == "eagerJoinErrors" && strings.Count(want.Result, "e:") > 1 {
			shapes["joined errors"]++
		}
		if slices.Contains(leanTryTerminalEnds, requests[i].End) && strings.HasPrefix(want.Result, "e:") && got.reads < requests[i].Source.length() {
			shapes["a terminal that stopped at an error"]++
		}
		if got.outcome == want.Outcome && result == want.Result && slices.Equal(got.log, want.Events) {
			continue
		}
		if disagree++; disagree <= 5 {
			line, err := json.Marshal(requests[i])
			if err != nil {
				t.Fatal(err)
			}
			t.Errorf("Go and Lean disagree on %s\n  go:   %s %q: %s\n  lean: %s %q: %s",
				line, got.outcome, result, strings.Join(got.log, " "), want.Outcome, want.Result, strings.Join(want.Events, " "))
		}
	}
	if disagree > 0 {
		t.Errorf("Go and Lean disagree on %d of %d runs", disagree, len(answers))
	}
	for outcome, floor := range map[string]int{"returned": 3000, "diverged": 300, "panicked": 100} {
		if outcomes[outcome] < floor {
			t.Errorf("the Lean model gave %d runs that %s, want at least %d", outcomes[outcome], outcome, floor)
		}
	}
	for shape, floor := range map[string]int{"an error": 1000, "joined errors": 50, "a terminal that stopped at an error": 200} {
		if shapes[shape] < floor {
			t.Errorf("the Lean model gave %d runs with %s, want at least %d", shapes[shape], shape, floor)
		}
	}
}
