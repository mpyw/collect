//go:build leanmodel

// The cases of the world multi are part of the differential test in lean_test.go.
//declscope:namespace lean

package leanmodel

import (
	"errors"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"

	"github.com/mpyw/collect"
)

// leanMultiSource is one source of a method over several: its values, the
// number it reads as (its position), whether it reads once more after yield
// returned false, and the methods applied to it before the method over
// several sources.
type leanMultiSource struct {
	leanSource
	Closing bool     `json:"closing"`
	Ops     []leanOp `json:"ops"`
}

// leanMultiMethods are the methods over several sources. concatKeyed is
// Concat of a KeyedCollection, a copy of the other's loop.
var leanMultiMethods = []string{
	"concat", "concatKeyed", "zip", "crossJoin", "union", "replace", "combine", "mustCombine",
}

// leanMultiPairs says whether the sources of the method are collections of
// pairs.
func leanMultiPairs(method string) bool {
	return method == "concatKeyed" || method == "union" || method == "replace" || leanSetKeyed(method)
}

// leanMultiKeyedResult says whether the method returns a KeyedCollection,
// which the request's Ops are then applied to.
func leanMultiKeyedResult(method string) bool {
	return method != "concat" && method != "zip" && method != "crossJoin" &&
		(!leanIsSet(method) || leanSetKeyed(method))
}

func leanGenOps(r *rand.Rand, world string, depth, length int) []leanOp {
	names := leanWorldOps(world)
	ops := []leanOp{}
	for d := 0; d < depth; d++ {
		ops = append(ops, leanGenOp(r, names[r.IntN(len(names))], world != "seq", length))
	}
	return ops
}

// leanGenMultiCases makes the cases of the world multi: for each chain a
// method over several sources, each source with a methods of its own, and for
// each chain a run against a consumer that takes everything and one against a
// consumer that stops at every position.
func leanGenMultiCases(r *rand.Rand, chains int, methods []string) []leanCase {
	var cases []leanCase
	for i := 0; i < chains; i++ {
		method := methods[i%len(methods)]
		round := i / len(methods)
		world := "seq"
		if leanMultiPairs(method) {
			world = "seq2"
		}
		n := 2
		switch method {
		case "concat", "concatKeyed":
			n = 1 + (round+r.IntN(2))%4
		case "zip":
			n = 2 + round%4
		}
		sources := make([]leanMultiSource, n)
		// A clean chain has sources that are lists with no methods of their
		// own, which are read to their end: the shapes whose lengths and keys
		// the laws talk about. The others are cut, endless, and changed by
		// methods, with the sources closing or not.
		clean := r.IntN(5) < 2
		equal := r.IntN(3) == 0
		disjoint := r.IntN(3) == 0
		firstLen := -1
		for s := range sources {
			var src leanSource
			switch {
			case clean:
				size := leanIntArg(r, 0, 1, 2, 3, 4, 5)
				if equal && s > 0 {
					size = firstLen
				}
				src, _ = leanGenList(r, world, size)
				src.Limit = size + 1
				if disjoint && world == "seq2" {
					for j := range src.pairs {
						src.pairs[j][0] += 4 * s // the keys of one source are the next's
					}
					src.Items = src.pairs
				}
				if s == 0 {
					firstLen = size
				}
			case equal && s > 0 && firstLen >= 0:
				src, _ = leanGenList(r, world, firstLen)
			default:
				src, _ = leanGenSource(r, world)
			}
			if s == 0 && src.Kind == "list" {
				firstLen = src.length()
			}
			sources[s] = leanMultiSource{leanSource: src, Closing: r.IntN(2) == 0, Ops: []leanOp{}}
			if !clean && r.IntN(2) == 0 {
				sources[s].Ops = leanGenOps(r, world, 1+r.IntN(2), src.length())
			}
		}
		// Zip stops its sources last first. That shows only in the reads of
		// two closing sources that are still open when the consumer stops,
		// so half the chains of each count close the last two, with no
		// methods of their own that could end them early.
		if method == "zip" && (round/4)%2 == 0 {
			for i := n - 2; i < n; i++ {
				sources[i].Closing, sources[i].Ops = true, []leanOp{}
			}
		}
		if leanIsSet(method) {
			leanShapeSetSources(r, method, clean, sources)
		}
		// CrossJoin of an empty collection reads none of the other one, which
		// matters when that one never ends.
		if method == "crossJoin" && round%4 == 0 {
			sources[0].leanSource, _ = leanGenEndless(r)
			sources[0].Ops = []leanOp{}
			sources[1].leanSource, _ = leanGenList(r, world, 0)
			sources[1].Ops = []leanOp{}
		}
		req := leanRequest{Fn: "run", World: "multi", Method: method, Sources: sources, Ops: []leanOp{}}
		if !clean && leanMultiKeyedResult(method) && r.IntN(2) == 0 {
			req.Ops = leanGenOps(r, "seq2", 1+r.IntN(2), 4)
		}
		if leanIsSet(method) {
			leanGenSetRequest(r, &req)
		}
		if !clean && (method == "concat" || (leanIsSet(method) && !leanSetKeyed(method))) && r.IntN(2) == 0 {
			req.Ops = leanGenOps(r, "seq", 1+r.IntN(2), 4)
		}
		tags := leanMultiTags(req)
		for stop := -1; stop <= leanMultiStopBound(req)+1; stop++ {
			c := req
			stopTags := slices.Clone(tags)
			if stop < 0 {
				stopTags = append(stopTags, "stop:never")
			} else {
				s := stop
				c.Stop = &s
				stopTags = append(stopTags, "stop:at", "multi:"+method+":stop")
				for _, src := range sources {
					if src.Closing {
						stopTags = append(stopTags, "multi:"+method+":stop closing")
						break
					}
				}
				if method == "zip" && leanMultiLastTwoOpen(sources, s) {
					stopTags = append(stopTags, "zip:n"+strconv.Itoa(len(sources))+":stop, last two open")
				}
			}
			cases = append(cases, leanCase{c, stopTags})
		}
	}
	return cases
}

// leanMultiLastTwoOpen says whether a consumer that stops after the stop'th
// value leaves the last two sources closing and not yet returned. Only then
// does the order in which Zip stops them show, as the reads they make when
// stopped: stopping a source that returned reads nothing.
func leanMultiLastTwoOpen(sources []leanMultiSource, stop int) bool {
	if len(sources) < 2 {
		return false
	}
	for _, src := range sources[len(sources)-2:] {
		left := src.Limit
		if src.Kind == "list" {
			left = min(src.length(), src.Limit)
		}
		if !src.Closing || len(src.Ops) > 0 || left <= stop+1 {
			return false
		}
	}
	return true
}

// leanMultiTags are the shapes of a request that the floors count.
func leanMultiTags(req leanRequest) []string {
	m := req.Method
	tags := []string{"multi:" + m, m + ":n" + strconv.Itoa(len(req.Sources))}
	complete := true // every source is a list that is not cut, with no methods
	lens := make([]int, len(req.Sources))
	for i, s := range req.Sources {
		pos := "middle"
		switch i {
		case 0:
			pos = "first"
		case len(req.Sources) - 1:
			pos = "last"
		}
		if len(s.Ops) > 0 {
			tags = append(tags, m+":ops")
			complete = false
		}
		if s.Closing {
			tags = append(tags, m+":closing")
		}
		lens[i] = s.length()
		switch {
		case s.Kind == "endless":
			tags = append(tags, m+":endless "+pos)
			complete = false
		case s.Limit < s.length():
			tags = append(tags, m+":cut "+pos)
			complete = false
		case s.length() == 0:
			tags = append(tags, m+":empty "+pos)
		}
	}
	if len(req.Ops) > 0 {
		tags = append(tags, m+":after")
	}
	if !complete || len(lens) < 2 {
		if m == "crossJoin" && req.Sources[0].Kind == "endless" && req.Sources[1].length() == 0 &&
			req.Sources[1].Kind == "list" {
			tags = append(tags, "crossJoin:empty other, endless c")
		}
		return tags
	}
	switch m {
	case "zip", "combine", "mustCombine", "crossJoin":
		switch {
		case slices.Max(lens) == slices.Min(lens):
			tags = append(tags, m+":equal")
		case lens[0] == slices.Max(lens):
			tags = append(tags, m+":first longer")
		case lens[len(lens)-1] == slices.Max(lens):
			tags = append(tags, m+":last longer")
		default:
			tags = append(tags, m+":middle longer")
		}
	case "union", "replace", "diffByKeyed", "intersectByKeyed", "diffFuncKeyed", "intersectFuncKeyed",
		"diffKeys", "intersectKeys", "diffAssocBy", "intersectAssocBy":
		tags = append(tags, leanSetTags(req)...)
		keys := func(s leanMultiSource) map[int]int {
			seen := map[int]int{}
			for _, p := range s.pairs {
				seen[p[0]]++
			}
			return seen
		}
		c, other := keys(req.Sources[0]), keys(req.Sources[1])
		for _, count := range other {
			if count > 1 {
				tags = append(tags, m+":other has a key twice")
				break
			}
		}
		for _, count := range c {
			if count > 1 {
				tags = append(tags, m+":c has a key twice")
				break
			}
		}
		shared := false
		for k := range other {
			if _, ok := c[k]; ok {
				shared = true
			}
		}
		if shared {
			tags = append(tags, m+":shared key")
		} else {
			tags = append(tags, m+":no shared key")
		}
	case "diffBy", "intersectBy", "diffFunc", "intersectFunc":
		tags = append(tags, leanSetTags(req)...)
	}
	return tags
}

// leanMultiStopBound is how many values the method can yield at most, up to
// a cap: the sources' lengths, summed, or the longest, or multiplied.
func leanMultiStopBound(req leanRequest) int {
	bounds := make([]int, len(req.Sources))
	for i, s := range req.Sources {
		bounds[i] = leanStopBound(s.Ops, s.length())
	}
	total := 0
	switch req.Method {
	case "zip", "combine", "mustCombine":
		total = slices.Max(bounds)
	case "crossJoin":
		total = bounds[0] * bounds[1]
	case "diffBy", "intersectBy", "diffFunc", "intersectFunc", "diffByKeyed", "intersectByKeyed",
		"diffFuncKeyed", "intersectFuncKeyed", "diffKeys", "intersectKeys", "diffAssocBy",
		"intersectAssocBy":
		total = bounds[0]
	default:
		for _, b := range bounds {
			total += b
		}
	}
	return leanStopBound(req.Ops, min(total, 24))
}

func leanMultiInts(run *leanRun, req leanRequest) []collect.Collection[int] {
	cs := make([]collect.Collection[int], len(req.Sources))
	for i, s := range req.Sources {
		c := collect.FromSeq(leanSourceSeq(run, s.leanSource, i, s.Closing))
		for _, op := range s.Ops {
			c = leanApplySeq(c, op)
		}
		cs[i] = c
	}
	return cs
}

func leanMultiPairSources(run *leanRun, req leanRequest) []collect.KeyedCollection[int, int] {
	cs := make([]collect.KeyedCollection[int, int], len(req.Sources))
	for i, s := range req.Sources {
		c := collect.FromSeq2(leanSourceSeq2(run, s.leanSource, i, s.Closing))
		for _, op := range s.Ops {
			c = leanApplySeq2(c, op)
		}
		cs[i] = c
	}
	return cs
}

// leanRow writes a row as the Lean model does: 1,2,3.
func leanRow(vs ...int) string {
	parts := make([]string, len(vs))
	for i, v := range vs {
		parts[i] = strconv.Itoa(v)
	}
	return strings.Join(parts, ",")
}

// leanConsumePairs applies the request's methods to a KeyedCollection that a
// method over several sources returned, and reads the result.
func leanConsumePairs(run *leanRun, req leanRequest, c collect.KeyedCollection[int, int]) {
	for _, op := range req.Ops {
		c = leanApplySeq2(c, op)
	}
	run.built = run.reads
	leanConsume2(run, c.Seq(), req.Stop)
}

// leanGoMulti runs the method of the request over its sources on collect.
func leanGoMulti(run *leanRun, req leanRequest) leanRun {
	if leanIsSet(req.Method) {
		return leanGoSets(run, req)
	}
	switch req.Method {
	case "concat":
		cs := leanMultiInts(run, req)
		c := cs[0].Concat(cs[1:]...)
		for _, op := range req.Ops {
			c = leanApplySeq(c, op)
		}
		run.built = run.reads
		leanConsume(run, c.Seq(), strconv.Itoa, req.Stop)
	case "concatKeyed":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].Concat(ks[1:]...))
	case "zip":
		cs := leanMultiInts(run, req)
		run.built = run.reads
		switch len(cs) {
		case 2:
			leanConsume(run, cs[0].Zip2(cs[1]).Seq(), func(z collect.Tuple2[int, int]) string {
				return leanRow(z.A, z.B)
			}, req.Stop)
		case 3:
			leanConsume(run, cs[0].Zip3(cs[1], cs[2]).Seq(), func(z collect.Tuple3[int, int, int]) string {
				return leanRow(z.A, z.B, z.C)
			}, req.Stop)
		case 4:
			leanConsume(run, cs[0].Zip4(cs[1], cs[2], cs[3]).Seq(), func(z collect.Tuple4[int, int, int, int]) string {
				return leanRow(z.A, z.B, z.C, z.D)
			}, req.Stop)
		default:
			leanConsume(run, cs[0].Zip5(cs[1], cs[2], cs[3], cs[4]).Seq(), func(z collect.Tuple5[int, int, int, int, int]) string {
				return leanRow(z.A, z.B, z.C, z.D, z.E)
			}, req.Stop)
		}
	case "crossJoin":
		cs := leanMultiInts(run, req)
		run.built = run.reads
		leanConsume(run, cs[0].CrossJoin(cs[1]).Seq(), func(z collect.Tuple2[int, int]) string {
			return leanRow(z.A, z.B)
		}, req.Stop)
	case "union":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].Union(ks[1]))
	case "replace":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].Replace(ks[1]))
	case "mustCombine":
		cs := leanMultiInts(run, req)
		leanConsumePairs(run, req, collect.MustCombine(cs[0], cs[1]))
	case "combine":
		cs := leanMultiInts(run, req)
		var c collect.KeyedCollection[int, int]
		var err error
		called := false
		// Combine reads both when it is called: a source that is cut makes
		// the call diverge, and leanFinish says so.
		func() {
			defer leanFinish(run)
			c, err = collect.Combine(cs[0], cs[1])
			called = true
		}()
		run.built = run.reads
		switch {
		case !called:
		case err != nil && errors.Is(err, collect.ErrLengthMismatch):
			run.outcome = "callerror"
		case err != nil:
			run.outcome = "panicked: " + err.Error()
		default:
			leanConsumePairs(run, req, c)
		}
	}
	return *run
}

// leanMultiFloors are the shapes of the world multi that the generator has
// to make at least this many times, each of a case with a position of the
// consumer's stop.
func leanMultiFloors() map[string]int {
	floors := map[string]int{}
	for _, m := range leanMultiMethods {
		floors["multi:"+m] = 200
		floors["multi:"+m+":stop"] = 100
		floors["multi:"+m+":stop closing"] = 50
		floors[m+":closing"] = 100
		floors[m+":ops"] = 100
		floors[m+":endless first"] = 20
		floors[m+":endless last"] = 20
		floors[m+":cut first"] = 10
		floors[m+":cut last"] = 10
		floors[m+":empty first"] = 20
		floors[m+":empty last"] = 20
		if m != "zip" && m != "crossJoin" {
			floors[m+":after"] = 50 // methods applied to what the method returns
		}
	}
	for n := 1; n <= 4; n++ {
		floors["concat:n"+strconv.Itoa(n)] = 30
		floors["concatKeyed:n"+strconv.Itoa(n)] = 30
	}
	for n := 2; n <= 5; n++ {
		floors["zip:n"+strconv.Itoa(n)] = 100
		floors["zip:n"+strconv.Itoa(n)+":stop, last two open"] = 20
	}
	for _, m := range []string{"concat", "concatKeyed", "zip"} {
		floors[m+":empty middle"] = 20
		floors[m+":cut middle"] = 10
		floors[m+":endless middle"] = 20
	}
	for _, m := range []string{"zip", "combine", "mustCombine", "crossJoin"} {
		floors[m+":equal"] = 30
		floors[m+":first longer"] = 20
		floors[m+":last longer"] = 20
	}
	floors["zip:middle longer"] = 20
	floors["crossJoin:empty other, endless c"] = 30
	for _, m := range []string{"union", "replace"} {
		floors[m+":other has a key twice"] = 30
		floors[m+":c has a key twice"] = 30
		floors[m+":shared key"] = 30
		floors[m+":no shared key"] = 30
	}
	return floors
}

// leanMultiAnswerFloors are shapes of the answers of the Lean model, which
// show that a run reached the code it is about: the answer, not the
// request, says whether it did.
func leanMultiAnswerFloors() map[string]int {
	return map[string]int{
		// Zip stops every source it pulled, last first, and each of them reads
		// once more as it is stopped.
		"zip:stops two sources":         30,
		"zip:stops three sources":       20,
		"mustCombine:stops values":      20,
		"mustCombine:panics after stop": 10,
		"concat:later source untouched": 30,
		"combine:error after reads":     30,
	}
}

// leanMultiAnswerShapes says which of the answer shapes a run is.
func leanMultiAnswerShapes(req leanRequest, want leanAnswer) map[string]bool {
	shapes := map[string]bool{}
	// The reads after the last call of yield that was answered false.
	var after []string
	for i, e := range want.Events {
		if strings.HasSuffix(e, ":f") {
			after = want.Events[i+1:]
		}
	}
	if leanIsSet(req.Method) {
		return leanSetAnswerShapes(req, want)
	}
	switch req.Method {
	case "zip":
		shapes["zip:stops two sources"] = len(after) >= 2
		shapes["zip:stops three sources"] = len(after) >= 3
	case "mustCombine":
		shapes["mustCombine:stops values"] = len(after) >= 1
		// More values than keys: the values are pulled once more, and
		// stopped as the panic goes by, which a closing source shows as a
		// second read at the end.
		ev, values := want.Events, req.Sources[1]
		shapes["mustCombine:panics after stop"] = want.Outcome == "panicked" && values.Closing &&
			len(values.Ops) == 0 && len(ev) >= 2 && ev[len(ev)-1] == "r1" && ev[len(ev)-2] == "r1"
	case "concat":
		if len(after) >= 0 && req.Stop != nil {
			shapes["concat:later source untouched"] = !slices.Contains(want.Events, "r1")
		}
	case "combine":
		shapes["combine:error after reads"] = want.Outcome == "callerror" && len(want.Events) > 0
	}
	return shapes
}
