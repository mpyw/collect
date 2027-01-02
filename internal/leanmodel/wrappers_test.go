//go:build leanmodel

// The wrapper methods, and the methods that no other world runs:
// WhereInBy, WhereNotInBy, WhereBetweenBy, WhereNotBetweenBy, Except, Only,
// TapEach, FlipBy, Entries, WhereInstanceOf, FlatMap, ForPage, Nth, Sliding,
// DuplicatesBy, When, Unless, PipeThrough, Pipe, SortFunc, SortKeysBy,
// SortKeysByDesc and SortKeysFunc, each on Collection and on KeyedCollection
// where it has both, and KeyBy and MapWithKeys of KeyedCollection. They are the world wrappers of the Lean
// model. The functions of the generator stand for the functions of a method,
// and what a method does with a function is what Lean says it does.
//declscope:namespace lean

package leanmodel

import (
	"cmp"
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/mpyw/collect"
)

var leanWrapMethods = []string{
	"whereInBy", "whereNotInBy", "whereBetweenBy", "whereNotBetweenBy", "except", "only", "tapEach",
	"flipBy", "entries", "whereInstanceOf", "flatMap", "forPage", "nth", "sliding", "duplicatesBy",
	"when", "unless", "pipeThrough", "pipe",
	"sortFunc", "sortKeysBy", "sortKeysByDesc", "sortKeysFunc", "keyBy", "mapWithKeys",
}

// leanWrapKeyedOnly are the methods that only KeyedCollection has, and the two
// whose form on Collection is the adapter of the world adapt.
func leanWrapKeyedOnly(method string) bool {
	switch method {
	case "except", "only", "flipBy", "sortKeysBy", "sortKeysByDesc", "sortKeysFunc", "keyBy", "mapWithKeys":
		return true
	}
	return false
}

// leanWrapTakesKey says whether the method is given a function of a value.
func leanWrapTakesKey(method string) bool {
	switch method {
	case "whereInBy", "whereNotInBy", "whereBetweenBy", "whereNotBetweenBy", "flipBy", "flatMap", "duplicatesBy",
		"sortFunc", "sortKeysBy", "sortKeysByDesc", "sortKeysFunc", "keyBy", "mapWithKeys":
		return true
	}
	return false
}

// leanWrapRequest is one run of a method of the world wrappers. Its source
// is that of the world groups, so that a source reads, closes and has strings
// in the same way.
type leanWrapRequest struct {
	leanGroupsRequest
	Keys    []int    `json:"keys"`    // WhereInBy, WhereNotInBy, Except, Only
	Low     int      `json:"low"`     // WhereBetweenBy, WhereNotBetweenBy
	High    int      `json:"high"`    //
	Fan     int      `json:"fan"`     // FlatMap: how many values a value makes
	Cond    bool     `json:"cond"`    // When, Unless
	Step    int      `json:"step"`    // Nth, Sliding
	Offset  int      `json:"offset"`  // Nth
	Size    int      `json:"size"`    // Sliding
	Page    string   `json:"page"`    // ForPage: an int written as a string
	PerPage string   `json:"perPage"` //
	Ops     []leanOp `json:"ops"`     // When, Unless, PipeThrough and the chain of Pipe
	Pipe    string   `json:"pipe"`    // count, first, isEmpty or chain
}

type leanWrapCase struct {
	req  leanWrapRequest
	tags []string
}

// leanWrapFan is what FlatMap's function makes of the number x: fan values.
func leanWrapFan(fan, x int) []int {
	out := make([]int, fan)
	for i := range out {
		out[i] = x + i
	}
	return out
}

// leanWrapOnSeq applies the methods to a Collection[int], in order.
func leanWrapOnSeq(c collect.Collection[int], ops []leanOp) collect.Collection[int] {
	for _, op := range ops {
		c = leanApplySeq(c, op)
	}
	return c
}

func leanWrapOnSeq2(c collect.KeyedCollection[int, int], ops []leanOp) collect.KeyedCollection[int, int] {
	for _, op := range ops {
		c = leanApplySeq2(c, op)
	}
	return c
}

// leanWrapGo runs the method of the request on collect. It gives the run,
// and what a method that returns a value returned, as a string.
func leanWrapGo(req leanWrapRequest) (leanRun, string) {
	run := &leanRun{}
	var result string
	if req.Keyed {
		result = leanWrapGoKeyed(run, &req)
	} else {
		result = leanWrapGoSeq(run, &req)
	}
	return *run, result
}

func leanWrapGoSeq(run *leanRun, req *leanWrapRequest) string {
	key := req.keyFn.fn()
	c := collect.FromSeq(leanGroupsInts(run, &req.leanGroupsRequest))
	ints := func(out collect.Collection[int]) {
		leanGroupsConsume(run, out.Seq(), strconv.Itoa, req.Stop)
	}
	switch req.Method {
	case "whereInBy":
		ints(c.WhereInBy(key, req.Keys...))
	case "whereNotInBy":
		ints(c.WhereNotInBy(key, req.Keys...))
	case "whereBetweenBy":
		ints(c.WhereBetweenBy(key, req.Low, req.High))
	case "whereNotBetweenBy":
		ints(c.WhereNotBetweenBy(key, req.Low, req.High))
	case "tapEach":
		ints(c.TapEach(func(v int) { run.log = append(run.log, "c:"+strconv.Itoa(v)) }))
	case "entries":
		leanGroupsConsume(run, c.Entries[collect.Entry[int, int]]().Seq(),
			func(e collect.Entry[int, int]) string { return leanGroupsPair(e.Key, e.Value) }, req.Stop)
	case "whereInstanceOf":
		anys := collect.FromSeq(leanGroupsAny(run, &req.leanGroupsRequest))
		ints(anys.WhereInstanceOf[int]())
	case "flatMap":
		ints(c.FlatMap(func(v int) collect.Collection[int] { return collect.Of(leanWrapFan(req.Fan, key(v))...) }))
	case "forPage":
		page, _ := strconv.Atoi(req.Page)
		perPage, _ := strconv.Atoi(req.PerPage)
		ints(c.ForPage(page, perPage))
	case "nth":
		if out, ok := leanCall(run, func() collect.Collection[int] { return c.Nth(req.Step, req.Offset) }); ok {
			ints(out)
		}
	case "sliding":
		out, ok := leanCall(run, func() collect.Collection[collect.Collection[int]] {
			return c.Sliding[collect.Collection[int]](req.Size, req.Step)
		})
		if ok {
			var (
				kept  []collect.Collection[int]
				texts []string
			)
			leanGroupsConsume(run, out.Seq(), func(w collect.Collection[int]) string {
				kept, texts = append(kept, w), append(texts, leanFormatGroup(w))
				return texts[len(texts)-1]
			}, req.Stop)
			for i, w := range kept {
				if leanFormatGroup(w) != texts[i] {
					run.outcome = "panicked: a window changed after it was yielded"
				}
			}
		}
	case "duplicatesBy":
		ints(c.DuplicatesBy(key))
	case "sortFunc":
		ints(c.SortFunc(func(a, b int) int { return cmp.Compare(key(a), key(b)) }))
	case "when":
		ints(c.When(req.Cond, func(c collect.Collection[int]) collect.Collection[int] { return leanWrapOnSeq(c, req.Ops) }))
	case "unless":
		ints(c.Unless(req.Cond, func(c collect.Collection[int]) collect.Collection[int] { return leanWrapOnSeq(c, req.Ops) }))
	case "pipeThrough":
		fs := make([]func(collect.Collection[int]) collect.Collection[int], len(req.Ops))
		for i, op := range req.Ops {
			fs[i] = func(c collect.Collection[int]) collect.Collection[int] { return leanApplySeq(c, op) }
		}
		ints(c.PipeThrough(fs...))
	case "pipe":
		return leanWrapPipeSeq(run, req, c, ints)
	}
	return ""
}

// leanWrapPipe runs a function that Pipe is given, and says what it returned.
// The function reads when Pipe calls it, so the call is the run.
func leanWrapPipe(run *leanRun, call func() string) string {
	result := ""
	if leanGroupsCall(run, func() { result = call() }) {
		run.outcome = "returned"
		return result
	}
	return ""
}

func leanWrapPipeSeq(run *leanRun, req *leanWrapRequest, c collect.Collection[int],
	ints func(collect.Collection[int])) string {
	switch req.Pipe {
	case "count":
		return leanWrapPipe(run, func() string {
			return strconv.Itoa(c.Pipe(func(c collect.Collection[int]) int { return c.Count() }))
		})
	case "first":
		return leanWrapPipe(run, func() string {
			type first struct {
				v  int
				ok bool
			}
			f := c.Pipe(func(c collect.Collection[int]) first {
				v, ok := c.First()
				return first{v, ok}
			})
			return leanTermOpt(f.v, f.ok)
		})
	case "isEmpty":
		return leanWrapPipe(run, func() string {
			return strconv.FormatBool(c.Pipe(func(c collect.Collection[int]) bool { return c.IsEmpty() }))
		})
	}
	ints(c.Pipe(func(c collect.Collection[int]) collect.Collection[int] { return leanWrapOnSeq(c, req.Ops) }))
	return ""
}

func leanWrapGoKeyed(run *leanRun, req *leanWrapRequest) string {
	sel := leanSel(req.Sel)
	key := req.keyFn.fn()
	byKey := func(k, v int) int { return key(sel(k, v)) }
	c := collect.FromSeq2(leanGroupsPairs(run, &req.leanGroupsRequest))
	pairs := func(out collect.KeyedCollection[int, int]) {
		leanGroupsConsume2(run, out.Seq(), leanGroupsPair, req.Stop)
	}
	switch req.Method {
	case "whereInBy":
		pairs(c.WhereInBy(byKey, req.Keys...))
	case "whereNotInBy":
		pairs(c.WhereNotInBy(byKey, req.Keys...))
	case "whereBetweenBy":
		pairs(c.WhereBetweenBy(byKey, req.Low, req.High))
	case "whereNotBetweenBy":
		pairs(c.WhereNotBetweenBy(byKey, req.Low, req.High))
	case "except":
		pairs(c.Except(req.Keys...))
	case "only":
		pairs(c.Only(req.Keys...))
	case "tapEach":
		pairs(c.TapEach(func(k, v int) { run.log = append(run.log, "c:"+leanGroupsPair(k, v)) }))
	case "flipBy":
		pairs(c.FlipBy(key))
	case "entries":
		leanGroupsConsume(run, c.Entries[collect.Entry[int, int]]().Seq(),
			func(e collect.Entry[int, int]) string { return leanGroupsPair(e.Key, e.Value) }, req.Stop)
	case "whereInstanceOf":
		anys := collect.FromSeq2(leanGroupsAnyPairs(run, &req.leanGroupsRequest))
		pairs(anys.WhereInstanceOf[int]())
	case "flatMap":
		pairs(c.FlatMap(func(k, v int) collect.KeyedCollection[int, int] {
			us := leanWrapFan(req.Fan, byKey(k, v))
			return collect.FromSeq2(func(yield func(int, int) bool) {
				for _, u := range us {
					if !yield(k+u, u) {
						return
					}
				}
			})
		}))
	case "forPage":
		page, _ := strconv.Atoi(req.Page)
		perPage, _ := strconv.Atoi(req.PerPage)
		pairs(c.ForPage(page, perPage))
	case "nth":
		if out, ok := leanCall(run, func() collect.KeyedCollection[int, int] { return c.Nth(req.Step, req.Offset) }); ok {
			pairs(out)
		}
	case "sliding":
		out, ok := leanCall(run, func() collect.Collection[collect.KeyedCollection[int, int]] {
			return c.Sliding[collect.KeyedCollection[int, int]](req.Size, req.Step)
		})
		if ok {
			var (
				kept  []collect.KeyedCollection[int, int]
				texts []string
			)
			leanGroupsConsume(run, out.Seq(), func(w collect.KeyedCollection[int, int]) string {
				kept, texts = append(kept, w), append(texts, leanFormatGroup2(w))
				return texts[len(texts)-1]
			}, req.Stop)
			for i, w := range kept {
				if leanFormatGroup2(w) != texts[i] {
					run.outcome = "panicked: a window changed after it was yielded"
				}
			}
		}
	case "duplicatesBy":
		pairs(c.DuplicatesBy(byKey))
	case "sortFunc":
		pairs(c.SortFunc(func(ak, av, bk, bv int) int { return cmp.Compare(byKey(ak, av), byKey(bk, bv)) }))
	case "sortKeysBy":
		pairs(c.SortKeysBy(key))
	case "sortKeysByDesc":
		pairs(c.SortKeysByDesc(key))
	case "sortKeysFunc":
		pairs(c.SortKeysFunc(func(a, b int) int { return cmp.Compare(key(a), key(b)) }))
	case "keyBy":
		pairs(c.KeyBy(byKey))
	case "mapWithKeys":
		pairs(c.MapWithKeys(func(k, v int) (int, int) { return byKey(k, v), k + v }))
	case "when":
		pairs(c.When(req.Cond, func(c collect.KeyedCollection[int, int]) collect.KeyedCollection[int, int] {
			return leanWrapOnSeq2(c, req.Ops)
		}))
	case "unless":
		pairs(c.Unless(req.Cond, func(c collect.KeyedCollection[int, int]) collect.KeyedCollection[int, int] {
			return leanWrapOnSeq2(c, req.Ops)
		}))
	case "pipeThrough":
		fs := make([]func(collect.KeyedCollection[int, int]) collect.KeyedCollection[int, int], len(req.Ops))
		for i, op := range req.Ops {
			fs[i] = func(c collect.KeyedCollection[int, int]) collect.KeyedCollection[int, int] {
				return leanApplySeq2(c, op)
			}
		}
		pairs(c.PipeThrough(fs...))
	case "pipe":
		return leanWrapPipeKeyed(run, req, c, pairs)
	}
	return ""
}

func leanWrapPipeKeyed(run *leanRun, req *leanWrapRequest, c collect.KeyedCollection[int, int],
	pairs func(collect.KeyedCollection[int, int])) string {
	switch req.Pipe {
	case "count":
		return leanWrapPipe(run, func() string {
			return strconv.Itoa(c.Pipe(func(c collect.KeyedCollection[int, int]) int { return c.Count() }))
		})
	case "first":
		return leanWrapPipe(run, func() string {
			type first struct {
				k, v int
				ok   bool
			}
			f := c.Pipe(func(c collect.KeyedCollection[int, int]) first {
				k, v, ok := c.First()
				return first{k, v, ok}
			})
			return leanTermOptPair(f.k, f.v, f.ok)
		})
	case "isEmpty":
		return leanWrapPipe(run, func() string {
			return strconv.FormatBool(c.Pipe(func(c collect.KeyedCollection[int, int]) bool { return c.IsEmpty() }))
		})
	}
	pairs(c.Pipe(func(c collect.KeyedCollection[int, int]) collect.KeyedCollection[int, int] {
		return leanWrapOnSeq2(c, req.Ops)
	}))
	return ""
}

// leanWrapPick makes a list of up to max numbers from the pool, which may
// repeat one.
func leanWrapPick(r *rand.Rand, pool []int, most int) []int {
	n := r.IntN(most + 1)
	out := make([]int, n)
	for i := range out {
		out[i] = pool[r.IntN(len(pool))]
	}
	return out
}

// leanWrapPageArgs makes a page and a number per page that reach the edges
// of forPageOffset: the first page, before it, far past it, negative sizes,
// and the extremes of an int, which wrap or clamp.
func leanWrapPageArgs(r *rand.Rand, length int) (page, perPage int) {
	// A page before the first with a negative size is Slice((1-page) *
	// -perPage, perPage), which has values only when both factors are small
	// and the source is long. Drawn from the lists below, that came about
	// once in forty requests, and never with a value on the page. The page
	// after math.MinInt is here too: 1-page wraps for it, and the offset must
	// clamp.
	if r.IntN(4) == 0 {
		return leanIntArg(r, 0, 0, -1, -2, math.MinInt+1), leanIntArg(r, -1, -1, -2, -3)
	}
	page = leanIntArg(r, 1, 1, 2, 2, 2, 3, 3, 4, length, 0, -1, -2, math.MaxInt, math.MinInt, math.MinInt+1, math.MaxInt/2+2)
	perPage = leanIntArg(r, 0, 1, 1, 2, 2, 3, 3, 4, length, -1, -3, math.MaxInt, math.MinInt, math.MaxInt/2+1, math.MinInt+1)
	return page, perPage
}

// leanWrapPageTags say which edge of ForPage a request reaches.
func leanWrapPageTags(page, perPage int) []string {
	switch {
	case perPage == 0:
		return []string{"forPage:zero per page"}
	case page == 1:
		return []string{"forPage:first page"}
	}
	product := new(big.Int).Mul(big.NewInt(int64(page)-1), big.NewInt(int64(perPage)))
	switch {
	case product.Sign() < 0:
		return []string{"forPage:negative product"}
	case product.Cmp(big.NewInt(math.MaxInt)) > 0:
		if page == math.MinInt+1 {
			return []string{"forPage:clamped", "forPage:clamped, negative page", "forPage:clamped, page after math.MinInt"}
		}
		if page < 1 {
			return []string{"forPage:clamped", "forPage:clamped, negative page"}
		}
		return []string{"forPage:clamped", "forPage:clamped, positive page"}
	case page < 1:
		return []string{"forPage:page before the first"}
	}
	return []string{"forPage:within"}
}

// leanWrapGen makes the cases of one chain: a method on a source, and a run
// against a consumer that takes everything and one that stops at each value
// in turn.
func leanWrapGen(r *rand.Rand, round int) []leanWrapCase {
	method := leanWrapMethods[round%len(leanWrapMethods)]
	keyed := leanWrapKeyedOnly(method) || (round/len(leanWrapMethods))%2 == 1
	shape := (round / (2 * len(leanWrapMethods))) % 9
	src, tags := leanGroupsSource(r, keyed, shape)
	req := leanWrapRequest{
		leanGroupsRequest: leanGroupsRequest{
			Fn: "run", World: "wrappers", Method: method, Keyed: keyed, Source: src,
		},
		Keys: []int{}, Step: 1, Size: 1, Ops: []leanOp{},
	}
	form := "collection"
	if keyed {
		form = "keyed"
	}
	tags = append(tags, "m:"+method, "m:"+method+":"+form, method+":shape"+strconv.Itoa(shape))
	if r.IntN(3) == 0 {
		req.Closing = true
		tags = append(tags, "src:closing", method+":closing")
	}
	if keyed {
		req.Sel = []string{"key", "value", "sum"}[r.IntN(3)]
	}
	length := src.length()
	if leanWrapTakesKey(method) {
		req.keyFn = leanGroupsKeyFn(r)
		if method == "whereBetweenBy" || method == "whereNotBetweenBy" {
			req.keyFn = leanGenFn(r)
		}
		req.Key = req.keyFn.spec()
		tags = append(tags, "key:"+req.keyFn.kind)
		if req.keyFn.kind == "mul" && req.keyFn.c == 0 {
			tags = append(tags, "key:constant")
		}
	}
	bound := length
	switch method {
	case "whereInBy", "whereNotInBy":
		req.Keys = leanWrapPick(r, []int{-2, -1, 0, 1, 2, 3, 4, 5}, 4)
		tags = append(tags, "keys:"+leanWrapKeysShape(req.Keys))
	case "except", "only":
		req.Keys = leanWrapPick(r, []int{0, 1, 2, 3, 4}, 4)
		tags = append(tags, "keys:"+leanWrapKeysShape(req.Keys))
	case "whereBetweenBy", "whereNotBetweenBy":
		req.Low = r.IntN(8) - 3
		req.High = req.Low + r.IntN(7) - 1
		switch {
		case req.High < req.Low:
			tags = append(tags, "between:empty range")
		case req.High == req.Low:
			tags = append(tags, "between:one point")
		default:
			tags = append(tags, "between:range")
		}
	case "whereInstanceOf":
		tags = append(tags, leanGroupsStrings(r, &req.leanGroupsRequest)...)
	case "flatMap":
		req.Fan = r.IntN(4)
		tags = append(tags, "fan:"+strconv.Itoa(req.Fan))
		bound = min(length*max(req.Fan, 1), 20)
	case "forPage":
		page, perPage := leanWrapPageArgs(r, length)
		req.Page, req.PerPage = strconv.Itoa(page), strconv.Itoa(perPage)
		tags = append(tags, leanWrapPageTags(page, perPage)...)
	case "nth":
		req.Step = leanIntArg(r, 1, 1, 1, 2, 3, length, length+1, 0, -1, math.MinInt, math.MaxInt)
		req.Offset = leanIntArg(r, 0, 0, 1, 2, length, length+1, -1, -2, -length-1, math.MinInt, math.MaxInt)
		switch {
		case req.Step < 1:
			tags = append(tags, "nth:invalid step")
		case req.Offset < 0:
			tags = append(tags, "nth:negative offset")
		case req.Offset > length:
			tags = append(tags, "nth:offset past the end")
		case req.Step == 1:
			tags = append(tags, "nth:step one")
		default:
			tags = append(tags, "nth:step within")
		}
	case "sliding":
		req.Size = leanIntArg(r, 1, 2, 2, 2, 3, 3, 4, length, length+1, 0, -1, math.MinInt, math.MaxInt)
		req.Step = leanIntArg(r, 1, 1, 1, 2, 2, 3, 4, length, 0, -1, math.MinInt, math.MaxInt)
		switch {
		case req.Size < 1 || req.Step < 1:
			tags = append(tags, "sliding:invalid")
		case req.Step < req.Size:
			tags = append(tags, "sliding:overlap")
		case req.Step == req.Size:
			tags = append(tags, "sliding:no gap")
		default:
			tags = append(tags, "sliding:gap")
		}
	case "when", "unless", "pipeThrough", "pipe":
		world := "seq"
		if keyed {
			world = "seq2"
		}
		names := leanWorldOps(world)
		for range r.IntN(4) {
			req.Ops = append(req.Ops, leanGenOp(r, names[r.IntN(len(names))], keyed, length))
		}
		req.Cond = r.IntN(2) == 0
		tags = append(tags, method+":ops"+strconv.Itoa(len(req.Ops)))
		if method == "when" || method == "unless" {
			tags = append(tags, method+":cond "+strconv.FormatBool(req.Cond))
		}
		if method == "pipe" {
			req.Pipe = []string{"count", "first", "isEmpty", "chain"}[r.IntN(4)]
			tags = append(tags, "pipe:"+req.Pipe)
		}
		bound = leanStopBound(req.Ops, length)
	}
	terminal := method == "pipe" && req.Pipe != "chain"
	var cases []leanWrapCase
	last := min(bound, 18) + 1
	if terminal {
		last = -1
	}
	for stop := -1; stop <= last; stop++ {
		c := req
		stopTags := append([]string(nil), tags...)
		if stop < 0 {
			stopTags = append(stopTags, "stop:never")
		} else {
			s := stop
			c.Stop = &s
			stopTags = append(stopTags, "stop:at", "stop:"+strconv.Itoa(min(stop, 3)))
		}
		cases = append(cases, leanWrapCase{c, stopTags})
	}
	return cases
}

func leanWrapKeysShape(keys []int) string {
	switch {
	case len(keys) == 0:
		return "empty"
	case len(slices.Compact(slices.Sorted(slices.Values(keys)))) < len(keys):
		return "repeated"
	}
	return "some"
}

// leanWrapFloors are the shapes the generator has to make at least this
// many times.
func leanWrapFloors() map[string]int {
	floors := map[string]int{
		"stop:never": 2500, "stop:at": 8000, "stop:0": 2000, "stop:1": 1500, "stop:2": 1000, "stop:3": 1000,
		"src:closing": 1500, "src:empty": 500, "src:one": 500, "src:short": 500, "src:long": 500,
		"src:huge": 500, "src:endless": 500, "groups:cut": 100,
		"groups:distinct values": 100, "groups:equal values": 100,
		"key:id": 100, "key:add": 100, "key:mul": 100, "key:constant": 50, "key:neg": 100, "key:rem": 100,
		"keys:empty": 100, "keys:some": 300, "keys:repeated": 100,
		"between:empty range": 100, "between:one point": 100, "between:range": 100,
		"strs:none": 100, "strs:first": 50, "strs:middle": 50, "strs:last": 50, "strs:all": 20,
		"strs:endless clean": 20, "strs:endless string": 10, "strs:endless string first": 10,
		"strs:endless string past the limit": 10,
		"fan:0":                              100, "fan:1": 100, "fan:2": 100, "fan:3": 100,
		"forPage:zero per page": 40, "forPage:first page": 50, "forPage:negative product": 100,
		"forPage:clamped": 100, "forPage:clamped, negative page": 30, "forPage:clamped, positive page": 50,
		"forPage:clamped, page after math.MinInt": 30, "forPage:page before the first": 15, "forPage:within": 150,
		"nth:invalid step": 100, "nth:negative offset": 100, "nth:offset past the end": 100,
		"nth:step one": 60, "nth:step within": 100,
		"sliding:invalid": 100, "sliding:overlap": 200, "sliding:no gap": 50, "sliding:gap": 50,
		"when:cond true": 100, "when:cond false": 100, "unless:cond true": 100, "unless:cond false": 100,
		"pipe:count": 20, "pipe:first": 20, "pipe:isEmpty": 20, "pipe:chain": 20,
		"pipeThrough:ops0": 20, "pipeThrough:ops1": 20, "pipeThrough:ops2": 20, "pipeThrough:ops3": 20,
	}
	for _, method := range leanWrapMethods {
		for _, form := range []string{"collection", "keyed"} {
			if form == "collection" && leanWrapKeyedOnly(method) {
				continue
			}
			floors["m:"+method+":"+form] = 100
		}
		floors[method+":closing"] = 50
		for shape := 0; shape < 9; shape++ {
			floors[method+":shape"+strconv.Itoa(shape)] = 10
		}
	}
	return floors
}

// leanWrapAnswerFloors are shapes of the answers of the Lean model, which
// show that a run reached the code it is about.
func leanWrapAnswerFloors() map[string]int {
	floors := map[string]int{
		"lazy:stopped, source not read to its end": 1000,
		"only:ends before the source does":         15,
		"nth:callpanicked":                         50,
		"sliding:callpanicked":                     50,
		"sliding:window with overlap":              50,
		"sliding:stopped after a window":           50,
		"tapEach:call before each yield":           200,
		"flatMap:stopped inside an inner":          30,
		"flatMap:stopped between inners":           30,
		"whereInstanceOf:string dropped":           50,
		"duplicatesBy:none found, source read":     30,
		"forPage:empty page, source read":          30,
		"forPage:page before the first yields":     100,
		"when:ops applied":                         50,
		"unless:ops applied":                       50,
		"when:ops skipped":                         50,
		"unless:ops skipped":                       50,
		"pipeThrough:two ops yield":                50,
		"pipe:count read all":                      10,
		"pipe:first stopped reading":               20,
		"pipe:isEmpty":                             20,
		"pipe:chain yields":                        50,
		"sortFunc:moved a value, a tie":            10,
		"sortKeysBy:moved a value, a tie":          10,
		"sortKeysByDesc:moved a value, a tie":      10,
		"sortKeysFunc:moved a value, a tie":        10,
		"diverged":                                 300,
	}
	for _, method := range leanWrapMethods {
		if method != "pipe" {
			floors[method+":yields"] = 50
		}
	}
	return floors
}

// leanWrapAnswerShapes says which of the answer shapes a run is.
func leanWrapAnswerShapes(req leanWrapRequest, want leanAnswer) map[string]bool {
	shapes := map[string]bool{}
	reads, yields, calls := 0, 0, 0
	tapped := true
	last := ""
	for _, e := range want.Events {
		switch {
		case strings.HasPrefix(e, "y:"):
			yields++
			tapped = tapped && strings.HasPrefix(last, "c:")
		case strings.HasPrefix(e, "c:"):
			calls++
		case strings.HasPrefix(e, "r"):
			reads++
		}
		last = e
	}
	m := req.Method
	n := req.Source.length()
	returned := want.Outcome == "returned"
	list := req.Source.Kind == "list"
	if m != "pipe" {
		shapes[m+":yields"] = yields > 0
	}
	shapes["lazy:stopped, source not read to its end"] = returned && req.Stop != nil && list && yields > 0 &&
		reads < n && m != "pipe"
	shapes["diverged"] = want.Outcome == "diverged"
	switch m {
	case "only":
		shapes["only:ends before the source does"] = returned && req.Stop == nil && list && reads < n && len(req.Keys) > 0
	case "nth":
		shapes["nth:callpanicked"] = want.Outcome == "callpanicked"
	case "sliding":
		shapes["sliding:callpanicked"] = want.Outcome == "callpanicked"
		shapes["sliding:window with overlap"] = returned && req.Step < req.Size && yields > 1
		shapes["sliding:stopped after a window"] = returned && req.Stop != nil && yields > 0 && req.Step > 0 &&
			req.Size > 0 && !req.Closing
	case "tapEach":
		shapes["tapEach:call before each yield"] = yields > 0 && calls == yields && tapped
	case "flatMap":
		fan := max(req.Fan, 1)
		if req.Stop != nil && returned && yields > 0 && req.Fan > 1 {
			shapes["flatMap:stopped inside an inner"] = *req.Stop%fan != fan-1
			shapes["flatMap:stopped between inners"] = *req.Stop%fan == fan-1
		}
	case "whereInstanceOf":
		shapes["whereInstanceOf:string dropped"] = returned && req.Stop == nil && yields < reads
	case "sortFunc", "sortKeysBy", "sortKeysByDesc", "sortKeysFunc":
		shapes[m+":moved a value, a tie"] = returned && req.Stop == nil && leanWrapSortTells(req, want)
	case "duplicatesBy":
		shapes["duplicatesBy:none found, source read"] = returned && yields == 0 && reads > 1
	case "forPage":
		shapes["forPage:empty page, source read"] = returned && yields == 0 && reads > 0
		page, _ := strconv.Atoi(req.Page)
		perPage, _ := strconv.Atoi(req.PerPage)
		shapes["forPage:page before the first yields"] = page < 1 && page > math.MinInt+1 && perPage < 0 &&
			perPage > math.MinInt && yields > 0
	case "when", "unless":
		applied := req.Cond == (m == "when")
		shapes[m+":ops applied"] = applied && len(req.Ops) > 0 && yields > 0
		shapes[m+":ops skipped"] = !applied && len(req.Ops) > 0 && yields > 0
	case "pipeThrough":
		shapes["pipeThrough:two ops yield"] = len(req.Ops) >= 2 && yields > 0
	case "pipe":
		switch req.Pipe {
		case "count":
			shapes["pipe:count read all"] = returned && list && reads >= n && n > 0 && want.Result != ""
		case "first":
			shapes["pipe:first stopped reading"] = returned && list && n > 1 && reads < n
		case "isEmpty":
			shapes["pipe:isEmpty"] = returned && (want.Result == "true" || want.Result == "false")
		default:
			shapes["pipe:chain yields"] = yields > 0
		}
	}
	return shapes
}

// leanWrapSortTells says whether a sort of this source moved a value, and had
// more than the 12 values up to which a sort that is not stable still is, with
// keys that tie.
func leanWrapSortTells(req leanWrapRequest, want leanAnswer) bool {
	if req.Source.length() <= 12 {
		return false
	}
	sel, key := leanSel(req.Sel), req.keyFn.fn()
	var source []string
	keys := map[int]bool{}
	for _, v := range req.Source.ints {
		source = append(source, strconv.Itoa(v))
		keys[key(v)] = true
	}
	for _, p := range req.Source.pairs {
		source = append(source, leanGroupsPair(p[0], p[1]))
		if req.Method == "sortFunc" {
			keys[key(sel(p[0], p[1]))] = true
		} else {
			keys[key(p[0])] = true
		}
	}
	return len(keys) > 1 && len(keys) < len(source) && !slices.Equal(leanYields(want.Events), source)
}

func TestGoAgreesWithLeanWrappers(t *testing.T) {
	r := rand.New(rand.NewPCG(20261214, 1))
	var cases []leanWrapCase
	for round := 0; round < 2*len(leanWrapMethods)*9*16; round++ {
		cases = append(cases, leanWrapGen(r, round)...)
	}
	requests := make([]leanWrapRequest, len(cases))
	seen := map[string]int{}
	for i, c := range cases {
		requests[i] = c.req
		for _, tag := range c.tags {
			seen[tag]++
		}
	}
	for tag, floor := range leanWrapFloors() {
		t.Logf("%s: %d (floor %d)", tag, seen[tag], floor)
		if seen[tag] < floor {
			t.Errorf("the generator made %d cases of %q, want at least %d", seen[tag], tag, floor)
		}
	}

	answers := leanAsk(t, requests)

	disagree := 0
	outcomes := map[string]int{}
	answerShapes := map[string]int{}
	report := func(req leanWrapRequest, problem string) {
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
		for shape, is := range leanWrapAnswerShapes(req, want) {
			if is {
				answerShapes[shape]++
			}
		}
		if want.Outcome == "panicked" || want.Outcome == "callerror" {
			t.Errorf("the Lean model says a run is %s: %+v", want.Outcome, req)
		}
		got, result := leanWrapGo(req)
		if got.outcome != want.Outcome || got.built != want.Built || !slices.Equal(got.log, want.Events) ||
			result != want.Result {
			report(req, fmt.Sprintf("go:   %s, built %d: %s %q\n  lean: %s, built %d: %s %q",
				got.outcome, got.built, strings.Join(got.log, " "), result,
				want.Outcome, want.Built, strings.Join(want.Events, " "), want.Result))
		}
	}
	if disagree > 0 {
		t.Errorf("Go and Lean disagree on %d of %d runs", disagree, len(answers))
	}
	t.Logf("%d runs, by outcome %v", len(answers), outcomes)
	for shape, floor := range leanWrapAnswerFloors() {
		t.Logf("answer %s: %d (floor %d)", shape, answerShapes[shape], floor)
		if answerShapes[shape] < floor {
			t.Errorf("the Lean model gave %d runs of %q, want at least %d", answerShapes[shape], shape, floor)
		}
	}
	for outcome, floor := range map[string]int{"returned": 8000, "diverged": 300, "callpanicked": 100} {
		if outcomes[outcome] < floor {
			t.Errorf("the Lean model gave %d runs that %s, want at least %d", outcomes[outcome], outcome, floor)
		}
	}
}
