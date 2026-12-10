//go:build leanmodel

// The set operations are methods of the world multi: Diff and Intersect of a
// collection and another one, which they read whole first.
//declscope:namespace lean

package leanmodel

import (
	"math/rand/v2"
	"slices"
	"strconv"

	"github.com/mpyw/collect"
)

// leanSetMethods are the set operations. The ones with Keyed in the name are
// the KeyedCollection forms of DiffBy, IntersectBy, DiffFunc and
// IntersectFunc, which compare the values of the pairs.
var leanSetMethods = []string{
	"diffBy", "intersectBy", "diffFunc", "intersectFunc",
	"diffByKeyed", "intersectByKeyed", "diffFuncKeyed", "intersectFuncKeyed",
	"diffKeys", "intersectKeys", "diffAssocBy", "intersectAssocBy",
}

func leanIsSet(method string) bool { return slices.Contains(leanSetMethods, method) }

// leanSetKeyed says whether the method is one of a KeyedCollection.
func leanSetKeyed(method string) bool {
	return leanIsSet(method) && method != "diffBy" && method != "intersectBy" &&
		method != "diffFunc" && method != "intersectFunc"
}

// leanSetTakesKey says whether the method takes the function f.
func leanSetTakesKey(method string) bool {
	switch method {
	case "diffBy", "intersectBy", "diffByKeyed", "intersectByKeyed", "diffAssocBy", "intersectAssocBy":
		return true
	}
	return false
}

// leanSetTakesEq says whether the method takes an equality.
func leanSetTakesEq(method string) bool {
	switch method {
	case "diffFunc", "intersectFunc", "diffFuncKeyed", "intersectFuncKeyed":
		return true
	}
	return false
}

var leanSetEqs = []string{"eq", "sameParity", "lt", "always", "never"}

// leanSetEq is the equality of the generator: lt is not symmetric, so it
// shows which of its arguments is the collection's value.
func leanSetEq(kind string) func(a, b int) bool {
	switch kind {
	case "sameParity":
		return func(a, b int) bool { return a%2 == b%2 }
	case "lt":
		return func(a, b int) bool { return a < b }
	case "always":
		return func(int, int) bool { return true }
	case "never":
		return func(int, int) bool { return false }
	}
	return func(a, b int) bool { return a == b }
}

// leanGenSetRequest gives a request of a set operation the function and the
// equality that the method takes.
func leanGenSetRequest(r *rand.Rand, req *leanRequest) {
	if leanSetTakesKey(req.Method) {
		req.keyFn = leanGenFn(r)
		req.KeyFn = req.keyFn.spec()
	}
	if leanSetTakesEq(req.Method) {
		req.Eq = leanSetEqs[r.IntN(len(leanSetEqs))]
	}
}

// leanSetTags are the shapes of a set operation of two lists that are not
// cut, with no methods of their own, that the floors count.
func leanSetTags(req leanRequest) []string {
	m := req.Method
	var tags []string
	if leanSetTakesKey(m) {
		tags = append(tags, "set:keyfn:"+req.keyFn.kind)
	}
	if leanSetTakesEq(m) {
		tags = append(tags, "set:eq:"+req.Eq)
	}
	if !leanSetKeyed(m) {
		return tags
	}
	c, other := req.Sources[0].pairs, req.Sources[1].pairs
	keys := map[int]bool{}
	for _, p := range other {
		keys[p[0]] = true
	}
	for _, p := range c {
		if keys[p[0]] {
			continue
		}
		// The key is not one that other has, and its value is.
		for _, q := range other {
			if p[1] == q[1] {
				tags = append(tags, m+":value shared, key not")
				return append(tags, leanSetAssocTags(req)...)
			}
		}
	}
	return append(tags, leanSetAssocTags(req)...)
}

// leanSetAssocTags tell the shape that decides which value of a key
// counts: a key that other has twice, with values that differ, and the
// collection has it.
func leanSetAssocTags(req leanRequest) []string {
	m := req.Method
	if m != "diffAssocBy" && m != "intersectAssocBy" {
		return nil
	}
	f := req.keyFn.fn()
	c, other := req.Sources[0].pairs, req.Sources[1].pairs
	for _, p := range c {
		var first, last *int
		for _, q := range other {
			if q[0] == p[0] {
				v := f(q[1])
				if first == nil {
					first = &v
				}
				last = &v
			}
		}
		if first != nil && *first != *last {
			return []string{m + ":first and last value of a key differ"}
		}
	}
	return nil
}

// leanConsumeInts applies the request's methods to a Collection that a set
// operation returned, and reads the result.
func leanConsumeInts(run *leanRun, req leanRequest, c collect.Collection[int]) {
	for _, op := range req.Ops {
		c = leanApplySeq(c, op)
	}
	run.built = run.reads
	leanConsume(run, c.Seq(), strconv.Itoa, req.Stop)
}

// leanGoSets runs the set operation of the request on collect.
func leanGoSets(run *leanRun, req leanRequest) leanRun {
	f, eq := req.keyFn.fn(), leanSetEq(req.Eq)
	switch req.Method {
	case "diffBy":
		cs := leanMultiInts(run, req)
		leanConsumeInts(run, req, cs[0].DiffBy(cs[1], f))
	case "intersectBy":
		cs := leanMultiInts(run, req)
		leanConsumeInts(run, req, cs[0].IntersectBy(cs[1], f))
	case "diffFunc":
		cs := leanMultiInts(run, req)
		leanConsumeInts(run, req, cs[0].DiffFunc(cs[1], eq))
	case "intersectFunc":
		cs := leanMultiInts(run, req)
		leanConsumeInts(run, req, cs[0].IntersectFunc(cs[1], eq))
	case "diffByKeyed":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].DiffBy(ks[1], f))
	case "intersectByKeyed":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].IntersectBy(ks[1], f))
	case "diffFuncKeyed":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].DiffFunc(ks[1], eq))
	case "intersectFuncKeyed":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].IntersectFunc(ks[1], eq))
	case "diffKeys":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].DiffKeys(ks[1]))
	case "intersectKeys":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].IntersectKeys(ks[1]))
	case "diffAssocBy":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].DiffAssocBy(ks[1], f))
	case "intersectAssocBy":
		ks := leanMultiPairSources(run, req)
		leanConsumePairs(run, req, ks[0].IntersectAssocBy(ks[1], f))
	}
	return *run
}

// leanSetFloors are the shapes of the set operations that the generator has
// to make at least this many times.
func leanSetFloors() map[string]int {
	floors := map[string]int{}
	for _, m := range leanSetMethods {
		floors["multi:"+m] = 200
		floors["multi:"+m+":stop"] = 100
		floors["multi:"+m+":stop closing"] = 50
		floors[m+":closing"] = 100
		floors[m+":ops"] = 100
		floors[m+":after"] = 50
		for _, pos := range []string{"first", "last"} {
			floors[m+":endless "+pos] = 20
			floors[m+":cut "+pos] = 10
			floors[m+":empty "+pos] = 20
		}
		if leanSetKeyed(m) {
			floors[m+":other has a key twice"] = 30
			floors[m+":c has a key twice"] = 30
			floors[m+":shared key"] = 30
			floors[m+":no shared key"] = 30
		}
	}
	for _, kind := range []string{"id", "add", "mul", "neg", "rem"} {
		floors["set:keyfn:"+kind] = 100
	}
	// Named here, not read from the generator's list: an equality that the
	// list drops has to fail its floor.
	for _, kind := range []string{"eq", "sameParity", "lt", "always", "never"} {
		floors["set:eq:"+kind] = 100
	}
	for _, m := range []string{"diffByKeyed", "intersectByKeyed", "diffFuncKeyed", "intersectFuncKeyed"} {
		floors[m+":value shared, key not"] = 20
	}
	for _, m := range []string{"diffAssocBy", "intersectAssocBy"} {
		floors[m+":first and last value of a key differ"] = 20
	}
	return floors
}

// leanSetAnswerFloors are shapes of the answers of the Lean model that show
// a run reached the code it is about.
func leanSetAnswerFloors() map[string]int {
	floors := map[string]int{}
	for _, m := range leanSetMethods {
		floors[m+":other read before c"] = 100
		floors[m+":other never ends, c untouched"] = 20
		floors[m+":other empty, c read"] = 20
		floors[m+":keeps some, drops some"] = 10
		floors[m+":keeps all"] = 5
		floors[m+":keeps none"] = 5
	}
	return floors
}

// leanSetAnswerShapes says which of the answer shapes a run of a set
// operation is.
func leanSetAnswerShapes(req leanRequest, want leanAnswer) map[string]bool {
	m := req.Method
	var firstC, lastOther, yields, readsC int
	firstC, lastOther = -1, -1
	for i, e := range want.Events {
		switch {
		case e == "r0":
			readsC++
			if firstC < 0 {
				firstC = i
			}
		case e == "r1":
			lastOther = i
		case len(e) > 1 && e[0] == 'y':
			yields++
		}
	}
	complete := want.Outcome == "returned" && req.Stop == nil
	return map[string]bool{
		m + ":other read before c":           firstC >= 0 && lastOther >= 0 && lastOther < firstC,
		m + ":other never ends, c untouched": want.Outcome == "diverged" && lastOther >= 0 && firstC < 0,
		m + ":other empty, c read":           lastOther < 0 && firstC >= 0,
		m + ":keeps some, drops some":        complete && yields > 0 && yields < readsC,
		m + ":keeps all":                     complete && readsC > 0 && yields == readsC,
		m + ":keeps none":                    complete && readsC > 0 && yields == 0,
	}
}

// leanShapeSetSources gives the sources of a set operation the shapes that
// its laws are about. A clean request has two lists, and other is made from
// the collection's values: all of them and more, some of them, or the same
// keys with other values, and for a keyed method, a key twice with values
// that differ. Any other request has a source cut some of the time.
func leanShapeSetSources(r *rand.Rand, method string, clean bool, sources []leanMultiSource) {
	c, other := &sources[0], &sources[1]
	if !clean {
		if r.IntN(4) == 0 {
			s := &sources[r.IntN(2)]
			if s.Kind == "list" && s.length() > 0 {
				s.Limit = r.IntN(s.length())
			}
		}
		return
	}
	mode := r.IntN(5)
	if mode == 0 || c.Kind != "list" || other.Kind != "list" {
		return
	}
	if !leanSetKeyed(method) {
		var vs []int
		switch mode {
		case 1: // all of c's values, and more
			vs = append(slices.Clone(c.ints), r.IntN(10)-2, r.IntN(10)-2)
			r.Shuffle(len(vs), func(i, j int) { vs[i], vs[j] = vs[j], vs[i] })
		case 2: // some of c's values
			for _, v := range c.ints {
				if r.IntN(2) == 0 {
					vs = append(vs, v)
				}
			}
		default: // c's values, changed
			for _, v := range c.ints {
				vs = append(vs, v+1+r.IntN(2))
			}
		}
		if vs == nil {
			vs = []int{}
		}
		other.ints, other.Items, other.Limit = vs, vs, len(vs)+1
		return
	}
	ps := [][2]int{}
	switch mode {
	case 1:
		ps = append(ps, c.pairs...)
		ps = append(ps, [2]int{r.IntN(4), r.IntN(10) - 2})
		r.Shuffle(len(ps), func(i, j int) { ps[i], ps[j] = ps[j], ps[i] })
	case 2:
		for _, p := range c.pairs {
			if r.IntN(2) == 0 {
				ps = append(ps, p)
			}
		}
	case 3:
		for _, p := range c.pairs {
			ps = append(ps, [2]int{p[0], p[1] + 1 + r.IntN(2)})
		}
	default:
		// A key twice, with values that differ: the last one counts.
		for _, p := range c.pairs {
			switch r.IntN(3) {
			case 0:
				ps = append(ps, [2]int{p[0], p[1] + 1}, p)
			case 1:
				ps = append(ps, p, [2]int{p[0], p[1] + 1})
			default:
				ps = append(ps, p)
			}
		}
	}
	other.pairs, other.Items, other.Limit = ps, ps, len(ps)+1
}
