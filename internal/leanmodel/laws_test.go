//go:build leanmodel

// The laws of the roadmap, held to Go as well as to Lean. A law is two chains
// that say the same thing, or a chain and a statement about what it yields.
// Each instance runs both sides on collect and on the Lean model, and then
// the check of the law, which is what the theorem says, is made of what Go
// did. A law with a condition, such as `Take(n)` and `Skip(n)` for a
// negative n, is generated on both sides of the condition, and the check
// says which side it is: the counterexample theorem is a shape that has to
// happen.
//declscope:namespace lean

package leanmodel

import (
	"encoding/json"
	"fmt"
	"math"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// leanLawCase is one instance of a law: the requests it runs, in the order
// that its check reads their runs, and the check. A check returns the shapes
// it saw, which the floors count, and a problem when the law does not hold of
// the runs.
type leanLawCase struct {
	law   string
	tags  []string
	reqs  []leanRequest
	check func(runs []leanRun) (shapes []string, problem string)
}

// leanYields are the values a run yielded, as the log wrote them.
func leanYields(log []string) []string {
	var out []string
	for _, e := range log {
		if strings.HasPrefix(e, "y:") {
			out = append(out, strings.Split(e, ":")[1])
		}
	}
	return out
}

// leanEqualRuns says that two runs did the same thing at every place: the
// same reads and yields in the same order, the same end, and the same reads
// when the methods were called.
func leanEqualRuns(a, b leanRun) bool {
	return a.outcome == b.outcome && a.built == b.built && slices.Equal(a.log, b.log)
}

// leanCountReads is how many reads of the source a run made.
func leanCountReads(log []string) int {
	return len(log) - len(leanYields(log))
}

func leanIsPrefix(prefix, of []string) bool {
	return len(prefix) <= len(of) && slices.Equal(prefix, of[:len(prefix)])
}

// leanFlattenGroups joins the groups of a run that yielded them: [1,2] and
// [3] are 1, 2, 3, and for pairs [0,1;2,3] is the pairs 0,1 and 2,3.
func leanFlattenGroups(groups []string, keyed bool) []string {
	sep := ","
	if keyed {
		sep = ";"
	}
	var out []string
	for _, g := range groups {
		if inner := g[1 : len(g)-1]; inner != "" {
			out = append(out, strings.Split(inner, sep)...)
		}
	}
	return out
}

// leanAtStops makes a case for a consumer that takes everything and one for a
// consumer that stops at each position up to the bound and one past it.
func leanAtStops(bound int, build func(stop *int) leanLawCase) []leanLawCase {
	var cases []leanLawCase
	for stop := -1; stop <= bound+1; stop++ {
		var at *int
		if stop >= 0 {
			s := stop
			at = &s
		}
		c := build(at)
		if at == nil {
			c.tags = append(c.tags, "stop:never")
		} else {
			c.tags = append(c.tags, "stop:at")
		}
		cases = append(cases, c)
	}
	return cases
}

func leanWithStop(req leanRequest, stop *int) leanRequest {
	req.Stop = stop
	return req
}

func leanWithOps(req leanRequest, ops ...[]leanOp) leanRequest {
	req.Ops = []leanOp{}
	for _, o := range ops {
		req.Ops = append(req.Ops, o...)
	}
	return req
}

func leanAnd(p, q leanPred) leanPred { return leanPred{kind: "and", left: &p, right: &q} }
func leanOr(p, q leanPred) leanPred  { return leanPred{kind: "or", left: &p, right: &q} }
func leanAfter(p leanPred, f leanFn) leanPred {
	return leanPred{kind: "after", left: &p, via: &f}
}
func leanComp(g, f leanFn) leanFn { return leanFn{kind: "comp", outer: &g, inner: &f} }

// leanLawBase is a request for a world with a source and no methods.
func leanLawBase(r *rand.Rand, world string) leanRequest {
	src, _ := leanGenSource(r, world)
	req := leanRequest{Fn: "run", World: world, Source: src, Ops: []leanOp{}}
	if world == "adapt" {
		adapter := leanAdapters[r.IntN(len(leanAdapters))]
		req.Adapter = &adapter
	}
	if world != "seq" {
		req.End = "pairs"
	}
	return req
}

func leanLawSel(r *rand.Rand, world string) string {
	if world == "seq" {
		return ""
	}
	return []string{"key", "value", "sum"}[r.IntN(3)]
}

var leanFusionKinds = []string{
	"mapMap", "filterFilter", "rejectReject", "filterMap", "filterComm",
	"filterMapIte", "filterMapSome", "filterMapId",
}

var leanLawWorlds = []string{"seq", "seq2", "adapt"}

// leanGenFusion makes the cases of one fusion law: two chains that the
// law says are one, which have to do the same at every place, for every
// consumer, whatever comes before and after them.
func leanGenFusion(r *rand.Rand, round int) []leanLawCase {
	kind := leanFusionKinds[round%len(leanFusionKinds)]
	world := leanLawWorlds[(round/len(leanFusionKinds))%len(leanLawWorlds)]
	base := leanLawBase(r, world)
	length := base.Source.length()
	before := leanGenOps(r, world, r.IntN(3), length)
	after := leanGenOps(r, world, r.IntN(2), length)
	if world != "seq" && r.IntN(3) == 0 {
		base.End = []string{"keys", "values"}[r.IntN(2)]
	}
	sel := leanLawSel(r, world)
	f, g := leanGenFn(r), leanGenFn(r)
	p, q := leanGenPred(r, 1), leanGenPred(r, 1)
	mapOp := func(f leanFn, sel string) leanOp { return leanOp{name: "map", f: f, sel: sel} }
	filterOp := func(name string, p leanPred, sel string) leanOp {
		return leanOp{name: name, pred: p, sel: sel}
	}
	valueSel := ""
	if world != "seq" {
		valueSel = "value"
	}
	var left, right []leanOp
	switch kind {
	case "mapMap":
		// The second Map reads the value the first made.
		left = []leanOp{mapOp(f, sel), mapOp(g, valueSel)}
		right = []leanOp{mapOp(leanComp(g, f), sel)}
	case "filterFilter":
		left = []leanOp{filterOp("filter", q, sel), filterOp("filter", p, sel)}
		right = []leanOp{filterOp("filter", leanAnd(q, p), sel)}
	case "rejectReject":
		left = []leanOp{filterOp("reject", q, sel), filterOp("reject", p, sel)}
		right = []leanOp{filterOp("reject", leanOr(q, p), sel)}
	case "filterMap":
		left = []leanOp{mapOp(f, sel), filterOp("filter", p, valueSel)}
		right = []leanOp{filterOp("filter", leanAfter(p, f), sel), mapOp(f, sel)}
	case "filterMapIte":
		// FilterMap is Filter, then Map: Collect.filterMap_ite.
		left = []leanOp{{name: "filterMap", pred: p, f: f, sel: sel}}
		right = []leanOp{filterOp("filter", p, sel), mapOp(f, sel)}
	case "filterMapSome":
		// Map is FilterMap that keeps every value: Collect.filterMap_some.
		left = []leanOp{{name: "filterMap", pred: leanPred{kind: "true"}, f: f, sel: sel}}
		right = []leanOp{mapOp(f, sel)}
	case "filterMapId":
		// Filter is FilterMap of the identity: Collect.filter_eq_filterMap.
		// The identity of a keyed FilterMap returns the value, so it reads
		// the value.
		left = []leanOp{filterOp("filter", p, valueSel)}
		right = []leanOp{{name: "filterMap", pred: p, f: leanFn{kind: "id"}, sel: valueSel}}
	default:
		left = []leanOp{filterOp("filter", q, sel), filterOp("filter", p, sel)}
		right = []leanOp{filterOp("filter", p, sel), filterOp("filter", q, sel)}
	}
	l := leanWithOps(base, before, left, after)
	rr := leanWithOps(base, before, right, after)
	tags := []string{"law:fusion:" + kind + ":" + world, "law:fusion"}
	return leanAtStops(leanStopBound(l.Ops, length), func(stop *int) leanLawCase {
		return leanLawCase{
			law:  "fusion " + kind,
			tags: slices.Clone(tags),
			reqs: []leanRequest{leanWithStop(l, stop), leanWithStop(rr, stop)},
			check: func(runs []leanRun) ([]string, string) {
				if !leanEqualRuns(runs[0], runs[1]) {
					return nil, fmt.Sprintf("the two sides differ: %v and %v", runs[0].log, runs[1].log)
				}
				return []string{"fusion:equal"}, ""
			},
		}
	})
}

// leanSatAdd is a + b, or math.MaxInt where that overflows: a count past the
// end skips or takes everything, in Go as in the model.
func leanSatAdd(a, b int) int {
	if a > math.MaxInt-b {
		return math.MaxInt
	}
	return a + b
}

// readable is how many values the source gives before it ends or is cut.
func (s leanSource) readable() int { return min(s.length(), s.Limit) }

var leanCountKinds = []string{"split", "split", "takeTake", "skipSkip", "skipTake"}

// leanGenCounting makes the cases of the counting laws: `Take(n)` and
// `Skip(n)` joined by `Concat`, `Take` of `Take`, `Skip` of `Skip`, and
// `Skip` of `Take`.
func leanGenCounting(r *rand.Rand, round int) []leanLawCase {
	kind := leanCountKinds[round%len(leanCountKinds)]
	world := "seq"
	if (round/len(leanCountKinds))%2 == 1 {
		world = "seq2"
	}
	base := leanLawBase(r, world)
	length := base.Source.length()
	before := leanGenOps(r, world, r.IntN(3), length)
	count := func() int {
		return leanIntArg(r, 0, 1, 2, 3, length, length+1, 5, math.MaxInt)
	}
	n, m := count(), count()
	take := func(n int) []leanOp { return []leanOp{{name: "take", n: n}} }
	skip := func(n int) []leanOp { return []leanOp{{name: "skip", n: n}} }
	tags := []string{"law:counting:" + kind + ":" + world}
	yieldsEqual := func(runs []leanRun) ([]string, string) {
		if !slices.Equal(leanYields(runs[0].log), leanYields(runs[1].log)) {
			return nil, fmt.Sprintf("the two sides yield %v and %v", leanYields(runs[0].log), leanYields(runs[1].log))
		}
		return []string{"counting:equal"}, ""
	}
	switch kind {
	case "split":
		// n of any sign: the split holds for n >= 0 only, or for a collection that
		// yields nothing.
		n = leanIntArg(r, 0, 1, 2, 3, length, length+1, 5, -1, -2, -3, -length-1, math.MinInt, math.MaxInt)
		method := "concat"
		if world == "seq2" {
			method = "concatKeyed"
		}
		sources := make([]leanMultiSource, 2)
		for i, ops := range [][]leanOp{take(n), skip(n)} {
			sources[i] = leanMultiSource{leanSource: base.Source, Ops: leanWithOps(leanRequest{}, before, ops).Ops}
		}
		plain := leanWithOps(base, before)
		joined := leanRequest{Fn: "run", World: "multi", Method: method, Sources: sources, Ops: []leanOp{}}
		sign := "nonneg"
		if n < 0 {
			sign = "negative"
		}
		tags = append(tags, "law:split:"+sign)
		if n >= 0 {
			return leanAtStops(leanStopBound(plain.Ops, length), func(stop *int) leanLawCase {
				return leanLawCase{
					law: "split", tags: slices.Clone(tags),
					reqs: []leanRequest{leanWithStop(plain, stop), leanWithStop(joined, stop)},
					check: func(runs []leanRun) ([]string, string) {
						if runs[0].outcome != runs[1].outcome {
							return nil, fmt.Sprintf("the two sides end %s and %s", runs[0].outcome, runs[1].outcome)
						}
						return yieldsEqual(runs)
					},
				}
			})
		}
		// A negative n: the split holds if and only if the collection yields
		// nothing, which `take_skip_concat_iff` says of every source.
		return []leanLawCase{{
			law: "split", tags: append(tags, "stop:never"),
			reqs: []leanRequest{plain, joined},
			check: func(runs []leanRun) ([]string, string) {
				same := slices.Equal(leanYields(runs[0].log), leanYields(runs[1].log))
				empty := len(leanYields(runs[0].log)) == 0
				if same != empty {
					return nil, fmt.Sprintf("the split holds: %v, the collection yields nothing: %v", same, empty)
				}
				if empty {
					return []string{"split:negative empty"}, ""
				}
				return []string{"split:fails"}, ""
			},
		}}
	case "takeTake":
		left := leanWithOps(base, before, take(n), take(m))
		right := leanWithOps(base, before, take(min(n, m)))
		return leanAtStops(leanStopBound(left.Ops, length), func(stop *int) leanLawCase {
			return leanLawCase{law: "take of take", tags: slices.Clone(tags),
				reqs:  []leanRequest{leanWithStop(left, stop), leanWithStop(right, stop)},
				check: yieldsEqual}
		})
	case "skipSkip":
		left := leanWithOps(base, before, skip(n), skip(m))
		right := leanWithOps(base, before, skip(leanSatAdd(n, m)))
		return leanAtStops(leanStopBound(left.Ops, length), func(stop *int) leanLawCase {
			return leanLawCase{law: "skip of skip", tags: slices.Clone(tags),
				reqs:  []leanRequest{leanWithStop(left, stop), leanWithStop(right, stop)},
				check: yieldsEqual}
		})
	}
	// Skip(n) of Take(n + m) and Take(m) of Skip(n) yield the same. Of the
	// source itself, at m = 0 the first reads n values and the second none.
	if r.IntN(2) == 0 {
		m = 0
	}
	if r.IntN(2) == 0 {
		before = nil
	}
	left := leanWithOps(base, before, take(leanSatAdd(n, m)), skip(n))
	right := leanWithOps(base, before, skip(n), take(m))
	avail := base.Source.readable()
	return leanAtStops(leanStopBound(left.Ops, length), func(stop *int) leanLawCase {
		return leanLawCase{law: "skip of take", tags: slices.Clone(tags),
			reqs: []leanRequest{leanWithStop(left, stop), leanWithStop(right, stop)},
			check: func(runs []leanRun) ([]string, string) {
				shapes, problem := yieldsEqual(runs)
				if problem != "" || stop != nil || m != 0 || len(before) > 0 {
					return shapes, problem
				}
				lr, rr := leanCountReads(runs[0].log), leanCountReads(runs[1].log)
				if rr != 0 || lr != min(n, avail) {
					return nil, fmt.Sprintf("the reads are %d and %d, want %d and 0", lr, rr, min(n, avail))
				}
				if lr > 0 {
					shapes = append(shapes, "skip of take:reads differ")
				}
				return shapes, ""
			}}
	})
}

// leanGroupHasSize says whether a method that cuts into groups panics when
// its size is under 1.
func leanGroupHasSize(kind string) bool {
	return kind == "chunk" || kind == "splitIn" || kind == "split"
}

// leanGenFlatten makes the cases of the law that cutting into groups, and
// then flattening, is the identity: Chunk, ChunkWhile, ChunkBy, SplitIn and
// Split, and the size under 1 that panics. A source that does not return is
// cut, and the plain law fails for Chunk exactly when the size does not divide
// the count of values.
func leanGenFlatten(r *rand.Rand, round int) []leanLawCase {
	kind := leanGroupKinds[round%len(leanGroupKinds)]
	world := "seq"
	if (round/len(leanGroupKinds))%2 == 1 {
		world = "seq2"
	}
	keyed := world == "seq2"
	plain := leanLawBase(r, world)
	length := plain.Source.length()
	plain = leanWithOps(plain, leanGenOps(r, world, r.IntN(3), length))
	g := leanGenGroup(r, kind, keyed, length)
	cut := plain
	cut.End = ""
	cut.Group = &g
	cut.Flatten = !keyed && (round/(2*len(leanGroupKinds)))%2 == 0
	tags := []string{"law:flatten:" + kind + ":" + world}
	if cut.Flatten {
		tags = append(tags, "law:flatten:FlatMap:"+kind)
	}
	sized := leanGroupHasSize(kind)
	return leanAtStops(leanStopBound(plain.Ops, length), func(stop *int) leanLawCase {
		return leanLawCase{
			law: "flatten of " + kind, tags: slices.Clone(tags),
			reqs: []leanRequest{leanWithStop(plain, nil), leanWithStop(cut, stop)},
			check: func(runs []leanRun) ([]string, string) {
				all, groups := runs[0], runs[1]
				if sized && g.n < 1 {
					if groups.outcome != "callpanicked" {
						return nil, fmt.Sprintf("size %d did not panic: %s", g.n, groups.outcome)
					}
					return []string{"flatten:size under 1 panics"}, ""
				}
				if groups.outcome == "callpanicked" {
					return nil, "a call panicked that should not"
				}
				want := leanYields(all.log)
				got := leanYields(groups.log)
				if !cut.Flatten {
					got = leanFlattenGroups(got, keyed)
				}
				if stop != nil {
					if !leanIsPrefix(got, want) {
						return nil, fmt.Sprintf("flattened %v is not a prefix of %v", got, want)
					}
					return []string{"flatten:stopped"}, ""
				}
				switch {
				case all.outcome == "returned":
					if !slices.Equal(got, want) {
						return nil, fmt.Sprintf("flattened %v is not %v", got, want)
					}
					return []string{"flatten:identity"}, ""
				case kind == "chunk":
					if exact := want[:len(want)/g.n*g.n]; !slices.Equal(got, exact) {
						return nil, fmt.Sprintf("flattened %v of a source cut, want %v", got, exact)
					}
				case !leanIsPrefix(got, want):
					return nil, fmt.Sprintf("flattened %v is not a prefix of %v", got, want)
				}
				if len(got) < len(want) {
					return []string{"flatten:proper prefix"}, ""
				}
				return []string{"flatten:cut but whole"}, ""
			},
		}
	})
}

// leanSourcePairs are the pairs the source of a keyed request can give.
func leanSourcePairs(req leanRequest) [][2]int {
	src := req.Source
	if req.World == "seq2" {
		if src.Kind == "list" {
			return src.pairs
		}
		pairs := make([][2]int, src.Limit)
		for i := range pairs {
			pairs[i] = [2]int{i % 3, src.Start + src.Step*i}
		}
		return pairs
	}
	values := src.ints
	if src.Kind == "endless" {
		values = make([]int, src.Limit)
		for i := range values {
			values[i] = src.Start + src.Step*i
		}
	}
	pairs := make([][2]int, len(values))
	key, value := req.Adapter.key.fn(), req.Adapter.value.fn()
	for i, v := range values {
		switch req.Adapter.kind {
		case "keyed":
			pairs[i] = [2]int{i, v}
		case "keyBy":
			pairs[i] = [2]int{key(v), v}
		default:
			pairs[i] = [2]int{key(v), value(v)}
		}
	}
	return pairs
}

func leanPairText(p [2]int) string { return strconv.Itoa(p[0]) + "," + strconv.Itoa(p[1]) }

// leanKeyOf and leanValueOf read the two halves of a pair as the run wrote it.
func leanKeyOf(pair string) string   { return strings.Split(pair, ",")[0] }
func leanValueOf(pair string) string { return strings.Split(pair, ",")[1] }

// leanProject is the log of a run that yields pairs, with each pair shown
// as its key or its value, as `Keys()` and `Values()` show it.
func leanProject(log []string, half func(string) string) []string {
	out := make([]string, len(log))
	for i, e := range log {
		if parts := strings.Split(e, ":"); parts[0] == "y" {
			parts[1] = half(parts[1])
			e = strings.Join(parts, ":")
		}
		out[i] = e
	}
	return out
}

// leanGenKeys makes the cases of keyed methods keep keys. Each chain is run
// to its pairs, to its keys and to its values. Keys() and Values() show one
// half of each pair, so those runs are the run of the pairs with each pair
// cut in half, at every place. A chain with no Map or FilterMap yields
// pairs of its source, a key with its own value, and one with either
// yields keys of its source, as Op.KeepsPair and Op.KeepsKey say.
func leanGenKeys(r *rand.Rand, round int) []leanLawCase {
	world := []string{"seq2", "adapt"}[round%2]
	base := leanLawBase(r, world)
	length := base.Source.length()
	ops := leanGenOps(r, world, 1+r.IntN(3), length)
	req := leanWithOps(base, ops)
	mapped := slices.ContainsFunc(ops, func(op leanOp) bool { return op.name == "map" || op.name == "filterMap" })
	srcPairs := leanSourcePairs(req)
	srcKeys := map[string]bool{}
	srcPairText := map[string]bool{}
	for _, p := range srcPairs {
		srcKeys[strconv.Itoa(p[0])] = true
		srcPairText[leanPairText(p)] = true
	}
	tags := []string{"law:keys:" + world}
	if mapped {
		tags = append(tags, "law:keys:map")
	} else {
		tags = append(tags, "law:keys:no map")
	}
	return leanAtStops(leanStopBound(ops, length), func(stop *int) leanLawCase {
		pairs, keys, values := req, req, req
		keys.End, values.End = "keys", "values"
		return leanLawCase{
			law: "keys", tags: slices.Clone(tags),
			reqs: []leanRequest{leanWithStop(pairs, stop), leanWithStop(keys, stop), leanWithStop(values, stop)},
			check: func(runs []leanRun) ([]string, string) {
				for i, half := range []func(string) string{leanKeyOf, leanValueOf} {
					got, want := runs[i+1], runs[0]
					if got.outcome != want.outcome || got.built != want.built ||
						!slices.Equal(got.log, leanProject(want.log, half)) {
						return nil, fmt.Sprintf("a projection differs from the pairs: %v and %v", got.log, want.log)
					}
				}
				for _, p := range leanYields(runs[0].log) {
					switch {
					case mapped && !srcKeys[leanKeyOf(p)]:
						return nil, fmt.Sprintf("the pair %s has a key that the source does not", p)
					case !mapped && !srcPairText[p]:
						return nil, fmt.Sprintf("the pair %s is not a pair of the source", p)
					}
				}
				return []string{"keys:kept"}, ""
			},
		}
	})
}

// leanGenAdapter makes the cases of the methods that give keys: Keyed,
// KeyBy and MapWithKeys, and then Keys() or Values(), which are the
// collection again, or Map of the key function, at every place.
func leanGenAdapter(r *rand.Rand, round int) []leanLawCase {
	base := leanLawBase(r, "adapt")
	length := base.Source.length()
	base.Adapter = &leanAdapters[round%len(leanAdapters)]
	ad := *base.Adapter
	half := []string{"keys", "values"}[(round/len(leanAdapters))%2]
	plain := leanLawBase(r, "seq")
	plain.Source = base.Source
	plain.End = ""
	tags := []string{"law:adapter:" + ad.kind + ":" + half}
	switch {
	case half == "values":
		// The values of Keyed and KeyBy are the collection, and those of
		// MapWithKeys are Map of its value function.
		if ad.kind == "mapWithKeys" {
			plain.Ops = []leanOp{{name: "map", f: ad.value}}
		}
	case ad.kind == "keyed":
		// The keys are the indexes: no collection says so, and there is no law
		// to compare. The model is what holds them to the Go run.
		return nil
	default:
		plain.Ops = []leanOp{{name: "map", f: ad.key}}
	}
	if plain.Ops == nil {
		plain.Ops = []leanOp{}
	}
	base.End = half
	return leanAtStops(length, func(stop *int) leanLawCase {
		return leanLawCase{
			law: "adapter", tags: slices.Clone(tags),
			reqs: []leanRequest{leanWithStop(base, stop), leanWithStop(plain, stop)},
			check: func(runs []leanRun) ([]string, string) {
				if !leanEqualRuns(runs[0], runs[1]) {
					return nil, fmt.Sprintf("the two sides differ: %v and %v", runs[0].log, runs[1].log)
				}
				return []string{"adapter:equal"}, ""
			},
		}
	})
}

// leanGenNatural makes the cases of the methods that look at positions only:
// the keys of Take(n) are Take(n) of the keys, and so are the values, for
// Take, Skip and Reverse.
func leanGenNatural(r *rand.Rand, round int) []leanLawCase {
	world := []string{"seq2", "adapt"}[round%2]
	base := leanLawBase(r, world)
	length := base.Source.length()
	before := leanGenOps(r, world, r.IntN(3), length)
	var op leanOp
	switch (round / 2) % 3 {
	case 0:
		op = leanGenOp(r, "take", true, length)
	case 1:
		op = leanGenOp(r, "skip", true, length)
	default:
		op = leanGenOp(r, "reverse", true, length)
	}
	half := []string{"keys", "values"}[(round/6)%2]
	inside := leanWithOps(base, before, []leanOp{op})
	inside.End = half
	outside := leanWithOps(base, before)
	outside.End = half
	outside.After = []leanOp{{name: op.name, n: op.n}}
	tags := []string{"law:natural:" + op.name + ":" + half}
	return leanAtStops(leanStopBound(inside.Ops, length), func(stop *int) leanLawCase {
		return leanLawCase{
			law: "natural " + op.name, tags: slices.Clone(tags),
			reqs: []leanRequest{leanWithStop(inside, stop), leanWithStop(outside, stop)},
			check: func(runs []leanRun) ([]string, string) {
				if !slices.Equal(leanYields(runs[0].log), leanYields(runs[1].log)) {
					return nil, fmt.Sprintf("the %s of the method are %v, and the method of the %s are %v",
						half, leanYields(runs[0].log), half, leanYields(runs[1].log))
				}
				return []string{"natural:equal"}, ""
			},
		}
	})
}

// leanGenKeyedMulti makes the cases of the methods of two collections that
// keep keys: Concat yields pairs of its sources, as they were, Union yields
// keys of the collection and of other, and so does Replace.
func leanGenKeyedMulti(r *rand.Rand, round int) []leanLawCase {
	method := []string{"concatKeyed", "union", "replace"}[round%3]
	sources := make([]leanMultiSource, 2)
	keysOf := make([]map[string]bool, 2)
	pairText := map[string]bool{}
	disjoint := r.IntN(2) == 0
	for i := range sources {
		src, _ := leanGenList(r, "seq2", leanIntArg(r, 0, 1, 2, 3, 4, 5))
		src.Limit = src.length() + 1
		keysOf[i] = map[string]bool{}
		for j := range src.pairs {
			if disjoint {
				src.pairs[j][0] += 4 * i
			}
			keysOf[i][strconv.Itoa(src.pairs[j][0])] = true
			pairText[leanPairText(src.pairs[j])] = true
		}
		src.Items = src.pairs
		sources[i] = leanMultiSource{leanSource: src, Ops: []leanOp{}}
	}
	req := leanRequest{Fn: "run", World: "multi", Method: method, Sources: sources, Ops: []leanOp{}}
	tags := []string{"law:keyed multi:" + method}
	return leanAtStops(leanMultiStopBound(req), func(stop *int) leanLawCase {
		return leanLawCase{
			law: "keyed " + method, tags: slices.Clone(tags),
			reqs: []leanRequest{leanWithStop(req, stop)},
			check: func(runs []leanRun) ([]string, string) {
				shapes := []string{"keyed multi:kept"}
				for _, p := range leanYields(runs[0].log) {
					k := leanKeyOf(p)
					switch {
					case method == "concatKeyed" && !pairText[p]:
						return nil, fmt.Sprintf("the pair %s is a pair of no source", p)
					case method != "concatKeyed" && !keysOf[0][k] && !keysOf[1][k]:
						return nil, fmt.Sprintf("the key %s is a key of no source", k)
					case method != "concatKeyed" && !keysOf[0][k]:
						shapes = append(shapes, "keyed multi:new key")
					}
				}
				return shapes, ""
			},
		}
	})
}

// leanLawFloors are the shapes that the cases have to be, and the shapes the
// checks have to see happen.
func leanLawFloors() map[string]int {
	floors := map[string]int{
		"fusion:equal": 500, "counting:equal": 500, "flatten:identity": 100, "flatten:stopped": 100,
		"flatten:size under 1 panics": 30, "flatten:proper prefix": 10, "flatten:cut but whole": 1,
		"split:fails": 20, "split:negative empty": 1, "skip of take:reads differ": 5,
		"keys:kept": 300, "adapter:equal": 100, "natural:equal": 300,
		"keyed multi:new key": 10, "keyed multi:kept": 100,
		"stop:never": 100, "stop:at": 500,
		"law:split:nonneg": 100, "law:split:negative": 20, "law:keys:map": 100, "law:keys:no map": 100,
	}
	for _, kind := range []string{
		"mapMap", "filterFilter", "rejectReject", "filterMap", "filterComm",
		"filterMapIte", "filterMapSome", "filterMapId",
	} {
		for _, world := range []string{"seq", "seq2", "adapt"} {
			floors["law:fusion:"+kind+":"+world] = 20
		}
	}
	for _, kind := range []string{"takeTake", "skipSkip", "skipTake"} {
		for _, world := range []string{"seq", "seq2"} {
			floors["law:counting:"+kind+":"+world] = 20
		}
	}
	for _, kind := range []string{"chunk", "chunkWhile", "chunkBy", "splitIn", "split"} {
		for _, world := range []string{"seq", "seq2"} {
			floors["law:flatten:"+kind+":"+world] = 20
		}
		floors["law:flatten:FlatMap:"+kind] = 10
	}
	for _, kind := range []string{"keyed", "keyBy", "mapWithKeys"} {
		floors["law:adapter:"+kind+":values"] = 20
	}
	for _, kind := range []string{"keyBy", "mapWithKeys"} {
		floors["law:adapter:"+kind+":keys"] = 20
	}
	for _, name := range []string{"take", "skip", "reverse"} {
		for _, half := range []string{"keys", "values"} {
			floors["law:natural:"+name+":"+half] = 20
		}
	}
	for _, method := range []string{"concatKeyed", "union", "replace"} {
		floors["law:keyed multi:"+method] = 100
	}
	return floors
}

func TestGoAgreesWithLeanLaws(t *testing.T) {
	r := rand.New(rand.NewPCG(20261212, 1))
	var cases []leanLawCase
	for round := 0; round < 240; round++ {
		cases = append(cases, leanGenFusion(r, round)...)
	}
	for round := 0; round < 400; round++ {
		cases = append(cases, leanGenCounting(r, round)...)
	}
	for round := 0; round < 400; round++ {
		cases = append(cases, leanGenFlatten(r, round)...)
	}
	for round := 0; round < 200; round++ {
		cases = append(cases, leanGenKeys(r, round)...)
		cases = append(cases, leanGenAdapter(r, round)...)
		cases = append(cases, leanGenNatural(r, round)...)
		cases = append(cases, leanGenKeyedMulti(r, round)...)
	}

	var requests []leanRequest
	for _, c := range cases {
		requests = append(requests, c.reqs...)
	}
	seen := map[string]int{}
	for _, c := range cases {
		for _, tag := range c.tags {
			seen[tag]++
		}
	}
	answers := leanAsk(t, requests)

	// Go and Lean do the same on every request.
	runs := make([]leanRun, len(requests))
	disagree, diverged, callPanicked := 0, 0, 0
	for i, want := range answers {
		runs[i] = leanGo(requests[i])
		got := runs[i]
		switch want.Outcome {
		case "diverged":
			diverged++
		case "callpanicked":
			callPanicked++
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

	// And what the law says holds of what Go did.
	next, broken := 0, 0
	for _, c := range cases {
		shapes, problem := c.check(runs[next : next+len(c.reqs)])
		if problem != "" {
			if broken++; broken <= 5 {
				line, err := json.Marshal(c.reqs)
				if err != nil {
					t.Fatal(err)
				}
				t.Errorf("the law %q does not hold of Go: %s\n  %s", c.law, problem, line)
			}
		}
		for _, shape := range shapes {
			seen[shape]++
		}
		next += len(c.reqs)
	}
	if broken > 0 {
		t.Errorf("a law does not hold of Go in %d of %d cases", broken, len(cases))
	}

	t.Logf("%d cases, %d requests, %d diverge, %d panic when called", len(cases), len(requests), diverged, callPanicked)
	for tag, floor := range leanLawFloors() {
		t.Logf("%s: %d (floor %d)", tag, seen[tag], floor)
		if seen[tag] < floor {
			t.Errorf("the generator made %d cases of %q, want at least %d", seen[tag], tag, floor)
		}
	}
	// A source that Lean cuts where it would go on, and a call that panics,
	// have to be among the runs the laws are checked against.
	if diverged < 500 || callPanicked < 100 {
		t.Errorf("the Lean model gave %d runs that diverge and %d that panic when called, want at least 500 and 100", diverged, callPanicked)
	}
}
