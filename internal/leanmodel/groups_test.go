//go:build leanmodel

// The group methods, and the methods that read every value before their
// first value or when they are called: GroupBy, MapToGroups, CountBy, ModeBy,
// Shuffle, Eager, Partition, Ensure, MustEnsure and RandomN, each on Collection and on
// KeyedCollection. They are the world groups of the Lean model. Their test is
// its own because Shuffle and RandomN are random: Lean says what they read,
// how many values they yield and how they end, and what the values may be.
//declscope:namespace lean

package leanmodel

import (
	"encoding/json"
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

var leanGroupsMethods = []string{
	"groupBy", "mapToGroups", "countBy", "modeBy", "shuffle", "eager", "partition", "ensure", "mustEnsure", "randomN",
}

// leanGroupsRequest is one run of a method of the world groups. The source
// has the numbers of a list or an endless count, and for Ensure and
// MustEnsure some of its values are strings.
type leanGroupsRequest struct {
	Fn     string     `json:"fn"`
	World  string     `json:"world"`
	Method string     `json:"method"`
	Keyed  bool       `json:"keyed"`
	Source leanSource `json:"source"`
	// StrFrom is the first position of an endless source whose value is a
	// string, for Ensure and MustEnsure.
	StrFrom *int `json:"strFrom,omitempty"`
	// Closing is a source that reads once more after yield returned false.
	Closing bool           `json:"closing,omitempty"`
	Key     map[string]any `json:"key,omitempty"`  // GroupBy, MapToGroups, CountBy, ModeBy
	Val     map[string]any `json:"val,omitempty"`  // MapToGroups
	Sel     string         `json:"sel,omitempty"`  // what a keyed function reads of the pair
	N       int            `json:"n"`              // RandomN
	Pred    map[string]any `json:"pred,omitempty"` // Partition
	Which   bool           `json:"which"`          // Partition: the consumer reads the values that match
	Stop    *int           `json:"stop"`

	pred         leanPred
	keyFn, valFn leanFn
	strs         []bool // for a list: which values are strings
}

type leanGroupsCase struct {
	req  leanGroupsRequest
	tags []string
}

// leanGroupsRandom says whether the method is random in Go, so that the test
// holds what it yields to what Lean allows and not to one value.
func leanGroupsRandom(method string) bool { return method == "shuffle" || method == "randomN" }

func leanGroupsTakesKey(method string) bool {
	switch method {
	case "groupBy", "mapToGroups", "countBy", "modeBy":
		return true
	}
	return false
}

func leanGroupsTypes(method string) bool { return method == "ensure" || method == "mustEnsure" }

// leanGroupsDrive is the source of a run, which counts each value it reads
// and logs the read, as the Lean model's sources do, and returns after yield
// says stop. A closing source reads once more then. emit is given the
// position, key and value, and whether the value is a string.
func leanGroupsDrive(run *leanRun, req *leanGroupsRequest, emit func(k, v int, str bool) bool) {
	src := req.Source
	n := len(src.ints) + len(src.pairs)
	reads := 0
	for i := 0; ; i++ {
		if src.Kind == "list" && i == n {
			return
		}
		if reads == src.Limit {
			run.cut = true
			panic(leanDivergedValue{})
		}
		reads++
		run.read(0)
		k, v, str := i%3, src.Start+src.Step*i, req.StrFrom != nil && i >= *req.StrFrom
		if src.Kind == "list" {
			if len(src.pairs) > 0 {
				k, v = src.pairs[i][0], src.pairs[i][1]
			} else {
				v = src.ints[i]
			}
			str = i < len(req.strs) && req.strs[i]
		}
		if !emit(k, v, str) {
			if req.Closing {
				run.read(0)
			}
			return
		}
	}
}

func leanGroupsInts(run *leanRun, req *leanGroupsRequest) iter.Seq[int] {
	return func(yield func(int) bool) {
		leanGroupsDrive(run, req, func(_, v int, _ bool) bool { return yield(v) })
	}
}

func leanGroupsPairs(run *leanRun, req *leanGroupsRequest) iter.Seq2[int, int] {
	return func(yield func(int, int) bool) {
		leanGroupsDrive(run, req, func(k, v int, _ bool) bool { return yield(k, v) })
	}
}

// leanGroupsAny is the source of Ensure: a value is an int, or the string of
// one, which is not.
func leanGroupsAny(run *leanRun, req *leanGroupsRequest) iter.Seq[any] {
	return func(yield func(any) bool) {
		leanGroupsDrive(run, req, func(_, v int, str bool) bool {
			if str {
				return yield(strconv.Itoa(v))
			}
			return yield(v)
		})
	}
}

func leanGroupsAnyPairs(run *leanRun, req *leanGroupsRequest) iter.Seq2[int, any] {
	return func(yield func(int, any) bool) {
		leanGroupsDrive(run, req, func(k, v int, str bool) bool {
			if str {
				return yield(k, strconv.Itoa(v))
			}
			return yield(k, v)
		})
	}
}

// leanGroupsFinish turns a panic of the run into its outcome. The error of
// MustEnsure is the one panic that the Lean model calls panicked.
func leanGroupsFinish(run *leanRun) {
	switch r := recover(); r.(type) {
	case nil:
	case leanDivergedValue:
		run.outcome = "diverged"
	default:
		if err, ok := r.(error); ok && errors.Is(err, collect.ErrUnexpectedValue) {
			run.outcome = "panicked"
		} else {
			run.outcome = "panicked: " + fmt.Sprint(r)
		}
	}
}

// leanGroupsCall runs a method that reads when it is called, and says whether
// it returned.
func leanGroupsCall(run *leanRun, call func()) bool {
	completed := false
	func() {
		defer leanGroupsFinish(run)
		call()
		completed = true
	}()
	return completed
}

// leanGroupsCalled records how a call ended: what it read, and the error that
// the Lean model says it returns. It says whether the collection is to be read.
func leanGroupsCalled(run *leanRun, completed bool, err, sentinel error) bool {
	run.built = run.reads
	switch {
	case !completed:
	case err != nil && errors.Is(err, sentinel):
		run.outcome = "callerror"
	case err != nil:
		run.outcome = "panicked: " + err.Error()
	default:
		return true
	}
	return false
}

func leanGroupsStop(stop *int, n int) bool { return stop == nil || n != *stop }

func leanGroupsLogYield(run *leanRun, v string, more bool) {
	run.log = append(run.log, "y:"+v+":"+map[bool]string{true: "t", false: "f"}[more])
}

func leanGroupsConsume[V any](run *leanRun, seq iter.Seq[V], format func(V) string, stop *int) {
	defer leanGroupsFinish(run)
	n := 0
	for v := range seq {
		more := leanGroupsStop(stop, n)
		leanGroupsLogYield(run, format(v), more)
		if !more {
			break
		}
		n++
	}
	run.outcome = "returned"
}

func leanGroupsConsume2[K, V any](run *leanRun, seq iter.Seq2[K, V], format func(K, V) string, stop *int) {
	defer leanGroupsFinish(run)
	n := 0
	for k, v := range seq {
		more := leanGroupsStop(stop, n)
		leanGroupsLogYield(run, format(k, v), more)
		if !more {
			break
		}
		n++
	}
	run.outcome = "returned"
}

func leanGroupsPair(k, v int) string { return strconv.Itoa(k) + "," + strconv.Itoa(v) }

func leanGroupsCount(k, n int) string { return strconv.Itoa(k) + "=" + strconv.Itoa(n) }

// leanGroupsOf writes a group of a collection: 3=[1,2]. A group is a
// collection of its own, which stops when its consumer does, so it is read
// once to its first value before it is read whole.
func leanGroupsOf(k int, g collect.Collection[int]) string {
	for range g.Seq() {
		break
	}
	return strconv.Itoa(k) + "=" + leanFormatGroup(g)
}

// leanGroupsOfPairs writes a group of a keyed collection: 3=[0,1;2,3], after
// it is read to its first pair, as leanGroupsOf does.
func leanGroupsOfPairs(k int, g collect.KeyedCollection[int, int]) string {
	for range g.Seq() {
		break
	}
	return strconv.Itoa(k) + "=" + leanFormatGroup2(g)
}

// leanGroupsGo runs the method of the request on collect.
func leanGroupsGo(req leanGroupsRequest) leanRun {
	run := &leanRun{}
	if req.Keyed {
		leanGroupsGoKeyed(run, req)
	} else {
		leanGroupsGoSeq(run, req)
	}
	return *run
}

func leanGroupsGoSeq(run *leanRun, req leanGroupsRequest) {
	key, val := req.keyFn.fn(), req.valFn.fn()
	c := collect.FromSeq(leanGroupsInts(run, &req))
	var (
		completed bool
		err       error
		out       collect.Collection[int]
	)
	switch req.Method {
	case "groupBy":
		kc := c.GroupBy(key)
		run.built = run.reads
		leanGroupsConsume2(run, kc.Seq(), leanGroupsOf, req.Stop)
	case "mapToGroups":
		kc := c.MapToGroups(func(v int) (int, int) { return key(v), val(v) })
		run.built = run.reads
		leanGroupsConsume2(run, kc.Seq(), leanGroupsOf, req.Stop)
	case "countBy":
		kc := c.CountBy(key)
		run.built = run.reads
		leanGroupsConsume2(run, kc.Seq(), leanGroupsCount, req.Stop)
	case "modeBy":
		modes := c.ModeBy(key)
		run.built = run.reads
		leanGroupsConsume(run, modes.Seq(), strconv.Itoa, req.Stop)
	case "shuffle":
		shuffled := c.Shuffle()
		run.built = run.reads
		leanGroupsConsume(run, shuffled.Seq(), strconv.Itoa, req.Stop)
	case "eager":
		completed = leanGroupsCall(run, func() { out = c.Eager() })
		if leanGroupsCalled(run, completed, nil, nil) {
			leanGroupsConsume(run, out.Seq(), strconv.Itoa, req.Stop)
		}
	case "partition":
		var in, others collect.Collection[int]
		completed = leanGroupsCall(run, func() { in, others = c.Partition(req.pred.fn()) })
		if leanGroupsCalled(run, completed, nil, nil) {
			out = others
			if req.Which {
				out = in
			}
			leanGroupsConsume(run, out.Seq(), strconv.Itoa, req.Stop)
		}
	case "ensure":
		anys := collect.FromSeq(leanGroupsAny(run, &req))
		completed = leanGroupsCall(run, func() { out, err = anys.Ensure[int]() })
		if leanGroupsCalled(run, completed, err, collect.ErrUnexpectedValue) {
			leanGroupsConsume(run, out.Seq(), strconv.Itoa, req.Stop)
		}
	case "mustEnsure":
		anys := collect.FromSeq(leanGroupsAny(run, &req))
		ints := anys.MustEnsure[int]()
		run.built = run.reads
		leanGroupsConsume(run, ints.Seq(), strconv.Itoa, req.Stop)
	case "randomN":
		completed = leanGroupsCall(run, func() { out, err = c.RandomN(req.N) })
		if leanGroupsCalled(run, completed, err, collect.ErrNotEnoughItems) {
			leanGroupsConsume(run, out.Seq(), strconv.Itoa, req.Stop)
		}
	}
}

func leanGroupsGoKeyed(run *leanRun, req leanGroupsRequest) {
	sel := leanSel(req.Sel)
	key, val := req.keyFn.fn(), req.valFn.fn()
	byKey := func(k, v int) int { return key(sel(k, v)) }
	c := collect.FromSeq2(leanGroupsPairs(run, &req))
	var (
		completed bool
		err       error
		out       collect.KeyedCollection[int, int]
	)
	switch req.Method {
	case "groupBy":
		kc := c.GroupBy(byKey)
		run.built = run.reads
		leanGroupsConsume2(run, kc.Seq(), leanGroupsOfPairs, req.Stop)
	case "mapToGroups":
		kc := c.MapToGroups(func(k, v int) (int, int) { return byKey(k, v), val(sel(k, v)) })
		run.built = run.reads
		leanGroupsConsume2(run, kc.Seq(), leanGroupsOf, req.Stop)
	case "countBy":
		kc := c.CountBy(byKey)
		run.built = run.reads
		leanGroupsConsume2(run, kc.Seq(), leanGroupsCount, req.Stop)
	case "modeBy":
		modes := c.ModeBy(byKey)
		run.built = run.reads
		leanGroupsConsume(run, modes.Seq(), strconv.Itoa, req.Stop)
	case "shuffle":
		shuffled := c.Shuffle()
		run.built = run.reads
		leanGroupsConsume2(run, shuffled.Seq(), leanGroupsPair, req.Stop)
	case "eager":
		completed = leanGroupsCall(run, func() { out = c.Eager() })
		if leanGroupsCalled(run, completed, nil, nil) {
			leanGroupsConsume2(run, out.Seq(), leanGroupsPair, req.Stop)
		}
	case "partition":
		match := req.pred.fn()
		var in, others collect.KeyedCollection[int, int]
		completed = leanGroupsCall(run, func() {
			in, others = c.Partition(func(k, v int) bool { return match(sel(k, v)) })
		})
		if leanGroupsCalled(run, completed, nil, nil) {
			out = others
			if req.Which {
				out = in
			}
			leanGroupsConsume2(run, out.Seq(), leanGroupsPair, req.Stop)
		}
	case "ensure":
		anys := collect.FromSeq2(leanGroupsAnyPairs(run, &req))
		completed = leanGroupsCall(run, func() { out, err = anys.Ensure[int]() })
		if leanGroupsCalled(run, completed, err, collect.ErrUnexpectedValue) {
			leanGroupsConsume2(run, out.Seq(), leanGroupsPair, req.Stop)
		}
	case "mustEnsure":
		anys := collect.FromSeq2(leanGroupsAnyPairs(run, &req))
		pairs := anys.MustEnsure[int]()
		run.built = run.reads
		leanGroupsConsume2(run, pairs.Seq(), leanGroupsPair, req.Stop)
	case "randomN":
		completed = leanGroupsCall(run, func() { out, err = c.RandomN(req.N) })
		if leanGroupsCalled(run, completed, err, collect.ErrNotEnoughItems) {
			leanGroupsConsume2(run, out.Seq(), leanGroupsPair, req.Stop)
		}
	}
}

// leanGroupsKeys is the key of each value of a list source that is read to
// its end, as the key function of the request makes it. It is nil for any
// other source.
func leanGroupsKeys(req leanGroupsRequest) []int {
	src := req.Source
	if src.Kind != "list" || src.Limit < src.length() {
		return nil
	}
	key, sel := req.keyFn.fn(), leanSel(req.Sel)
	keys := []int{}
	for _, v := range src.ints {
		keys = append(keys, key(v))
	}
	for _, p := range src.pairs {
		keys = append(keys, key(sel(p[0], p[1])))
	}
	return keys
}

// leanGroupsShapeTags are the shapes of the groups that a key function makes
// of a list: none, one, all of size one, and in between, and for ModeBy
// whether the most frequent key is one or tied.
func leanGroupsShapeTags(req leanGroupsRequest) []string {
	keys := leanGroupsKeys(req)
	if keys == nil || !leanGroupsTakesKey(req.Method) {
		return nil
	}
	count := map[int]int{}
	most := 0
	for _, k := range keys {
		count[k]++
		most = max(most, count[k])
	}
	var tags []string
	switch {
	case len(keys) == 0:
		tags = append(tags, "groups:empty")
	case len(keys) == 1:
		tags = append(tags, "groups:one value")
	case len(count) == 1:
		tags = append(tags, "groups:one group")
	case len(count) == len(keys):
		tags = append(tags, "groups:all of size one")
	default:
		tags = append(tags, "groups:mixed")
	}
	if req.Method == "modeBy" && len(keys) > 0 {
		modes := 0
		for _, n := range count {
			if n == most {
				modes++
			}
		}
		if modes > 1 {
			tags = append(tags, "mode:tied")
		} else {
			tags = append(tags, "mode:unique")
		}
	}
	return tags
}

func leanGroupsKeyFn(r *rand.Rand) leanFn {
	switch r.IntN(8) {
	case 0:
		return leanFn{kind: "id"}
	case 1:
		return leanFn{kind: "add", c: r.IntN(5) - 2}
	case 2:
		return leanFn{kind: "mul", c: 0} // the same key for every value
	case 3:
		return leanFn{kind: "mul", c: 1 + r.IntN(3)}
	case 4:
		return leanFn{kind: "neg"}
	case 5:
		return leanFn{kind: "rem", c: 2}
	case 6:
		return leanFn{kind: "rem", c: 3}
	}
	return leanGenFn(r)
}

// leanGroupsSource makes the source of a chain, of one shape of nine: empty,
// one value, a few, many, sixteen, cut before its end, endless, values that
// are all different, and values that are all equal.
func leanGroupsSource(r *rand.Rand, keyed bool, shape int) (leanSource, []string) {
	world := "seq"
	if keyed {
		world = "seq2"
	}
	var (
		src  leanSource
		tags []string
	)
	switch shape {
	case 0:
		src, tags = leanGenList(r, world, 0)
	case 1:
		src, tags = leanGenList(r, world, 1)
	case 2:
		src, tags = leanGenList(r, world, 2+r.IntN(2))
	case 3:
		src, tags = leanGenList(r, world, 4+r.IntN(5))
	case 4:
		src, tags = leanGenList(r, world, 16)
	case 5:
		src, tags = leanGenList(r, world, 3+r.IntN(5))
	case 6:
		src, tags = leanGenEndless(r)
	case 7:
		src, tags = leanGenList(r, world, 8+r.IntN(3))
		for i := range src.ints {
			src.ints[i] = i - 2
		}
		for i := range src.pairs {
			src.pairs[i][1] = i - 2
		}
	default:
		src, tags = leanGenList(r, world, 4+r.IntN(3))
		same := r.IntN(5) - 2
		for i := range src.ints {
			src.ints[i] = same
		}
		for i := range src.pairs {
			src.pairs[i][1] = same
		}
	}
	tags = append(tags, leanGroupsSourceTags(src)...)
	switch {
	case src.Kind == "endless":
	case keyed:
		src.Items = src.pairs
		if len(src.pairs) == 0 {
			src.Items = [][2]int{}
		}
	default:
		src.Items = src.ints
		if len(src.ints) == 0 {
			src.Items = []int{}
		}
	}
	return src, tags
}

// leanGroupsSourceTags are the shapes of a list source that the floors count,
// read from its values: cut before its end, or with eight values that are all
// different, or four that are all the same.
func leanGroupsSourceTags(src leanSource) []string {
	if src.Kind != "list" {
		return nil
	}
	var tags []string
	if src.Limit < src.length() {
		tags = append(tags, "groups:cut")
	}
	values := src.ints
	for _, p := range src.pairs {
		values = append(values, p[1])
	}
	distinct := map[int]bool{}
	for _, v := range values {
		distinct[v] = true
	}
	switch {
	case len(values) >= 8 && len(distinct) == len(values):
		tags = append(tags, "groups:distinct values")
	case len(values) >= 4 && len(distinct) == 1:
		tags = append(tags, "groups:equal values")
	}
	return tags
}

// leanGroupsStrings turns some values of a list source into strings, or
// gives an endless source strings from a position on, and tells which shape it
// made: none, the first value, one in the middle, the last, or every one.
func leanGroupsStrings(r *rand.Rand, req *leanGroupsRequest) []string {
	src := &req.Source
	if src.Kind == "endless" {
		switch r.IntN(4) {
		case 0:
			return []string{"strs:endless clean"}
		case 1:
			from := r.IntN(src.Limit)
			req.StrFrom = &from
			return []string{"strs:endless string"}
		case 2:
			from := src.Limit // never reached: the source is cut first
			req.StrFrom = &from
			return []string{"strs:endless string past the limit"}
		}
		from := 0
		req.StrFrom = &from
		return []string{"strs:endless string first"}
	}
	n := src.length()
	req.strs = make([]bool, n)
	pattern := r.IntN(6)
	for i := range req.strs {
		switch pattern {
		case 1:
			req.strs[i] = i == 0
		case 2:
			req.strs[i] = i == n/2
		case 3:
			req.strs[i] = i == n-1
		case 4:
			req.strs[i] = true
		case 5:
			req.strs[i] = r.IntN(3) == 0
		}
	}
	first := slices.Index(req.strs, true)
	var tag string
	switch {
	case first < 0:
		tag = "strs:none"
	case first == 0 && n == 1, first == 0 && slices.Contains(req.strs, false):
		tag = "strs:first"
	case first == 0:
		tag = "strs:all"
	case first == n-1:
		tag = "strs:last"
	default:
		tag = "strs:middle"
	}
	if src.Kind == "list" && n > 0 {
		if req.Keyed {
			items := make([][]any, n)
			for i, p := range src.pairs {
				items[i] = []any{p[0], p[1]}
				if req.strs[i] {
					items[i] = []any{p[0], strconv.Itoa(p[1])}
				}
			}
			src.Items = items
		} else {
			items := make([]any, n)
			for i, v := range src.ints {
				items[i] = v
				if req.strs[i] {
					items[i] = strconv.Itoa(v)
				}
			}
			src.Items = items
		}
	}
	return []string{tag}
}

// leanGroupsN gives RandomN a count that reaches its edges: under 0, 0,
// within the source, all of it, past it, and the extremes of an int.
func leanGroupsN(r *rand.Rand, length int) (int, string) {
	n := leanIntArg(r, 0, 0, 1, 2, max(length-1, 0), length, length, length+1, length+2, -1, -3, math.MinInt, math.MaxInt)
	switch {
	case n == math.MinInt:
		return n, "randomN:min int"
	case n == math.MaxInt:
		return n, "randomN:max int"
	case n < 0:
		return n, "randomN:negative"
	case n == 0:
		return n, "randomN:zero"
	case n > length:
		return n, "randomN:past the end"
	case n == length:
		return n, "randomN:all"
	}
	return n, "randomN:within"
}

// leanGroupsGen makes the cases of one chain: a method on a source, and a run
// against a consumer that takes everything and one that stops at each value in
// turn.
func leanGroupsGen(r *rand.Rand, round int) []leanGroupsCase {
	method := leanGroupsMethods[round%len(leanGroupsMethods)]
	keyed := (round/len(leanGroupsMethods))%2 == 1
	shape := (round / (2 * len(leanGroupsMethods))) % 9
	src, tags := leanGroupsSource(r, keyed, shape)
	req := leanGroupsRequest{Fn: "run", World: "groups", Method: method, Keyed: keyed, Source: src}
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
	if leanGroupsTakesKey(method) {
		req.keyFn, req.valFn = leanGroupsKeyFn(r), leanGenFn(r)
		req.Key, req.Val = req.keyFn.spec(), nil
		tags = append(tags, "key:"+req.keyFn.kind)
		if req.keyFn.kind == "mul" && req.keyFn.c == 0 {
			tags = append(tags, "key:constant")
		}
		if method == "mapToGroups" {
			req.Val = req.valFn.spec()
		}
		tags = append(tags, leanGroupsShapeTags(req)...)
	}
	if method == "partition" {
		req.pred = leanGenPred(r, 1)
		req.Pred = req.pred.spec()
		req.Which = r.IntN(2) == 0
		tags = append(tags, "partition:"+map[bool]string{true: "match", false: "no match"}[req.Which])
	}
	if leanGroupsTypes(method) {
		tags = append(tags, leanGroupsStrings(r, &req)...)
	}
	if method == "randomN" {
		n, tag := leanGroupsN(r, src.length())
		req.N = n
		tags = append(tags, tag)
	}
	var cases []leanGroupsCase
	for stop := -1; stop <= min(src.length(), 18)+1; stop++ {
		c := req
		stopTags := append([]string(nil), tags...)
		if stop < 0 {
			stopTags = append(stopTags, "stop:never")
		} else {
			s := stop
			c.Stop = &s
			stopTags = append(stopTags, "stop:at", "stop:"+strconv.Itoa(min(stop, 3)))
		}
		cases = append(cases, leanGroupsCase{c, stopTags})
	}
	return cases
}

// leanGroupsFloors are the shapes the generator has to make at least this
// many times.
func leanGroupsFloors() map[string]int {
	floors := map[string]int{
		"stop:never": 500, "stop:at": 2000, "stop:0": 500, "stop:1": 400, "stop:2": 300, "stop:3": 300,
		"src:closing": 500, "src:empty": 100, "src:one": 100, "src:short": 100, "src:long": 100,
		"src:huge": 100, "src:endless": 100, "groups:cut": 50,
		"groups:distinct values": 50, "groups:equal values": 50,
		"groups:empty": 20, "groups:one value": 20, "groups:one group": 50, "groups:all of size one": 50,
		"groups:mixed": 200, "mode:tied": 50, "mode:unique": 100,
		"key:id": 50, "key:add": 50, "key:mul": 50, "key:constant": 30, "key:neg": 50, "key:rem": 50,
		"strs:none": 100, "strs:first": 50, "strs:middle": 50, "strs:last": 50, "strs:all": 20,
		"strs:endless clean": 20, "strs:endless string": 20, "strs:endless string first": 10,
		"strs:endless string past the limit": 10,
		"partition:match":                    200, "partition:no match": 200,
		"randomN:zero": 50, "randomN:negative": 30, "randomN:min int": 30, "randomN:max int": 30,
		"randomN:within": 100, "randomN:all": 50, "randomN:past the end": 150,
	}
	for _, method := range leanGroupsMethods {
		for _, form := range []string{"collection", "keyed"} {
			floors["m:"+method+":"+form] = 200
		}
		floors[method+":closing"] = 100
		for shape := 0; shape < 9; shape++ {
			floors[method+":shape"+strconv.Itoa(shape)] = 20
		}
	}
	return floors
}

// leanGroupsAnswerFloors are shapes of the answers of the Lean model, which
// show that a run reached the code it is about.
func leanGroupsAnswerFloors() map[string]int {
	return map[string]int{
		// A consumer that stops at the first value saves a method that reads
		// first nothing.
		"groupBy:stopped at the first group, all read":     30,
		"mapToGroups:stopped at the first group, all read": 30,
		"countBy:stopped at the first count, all read":     30,
		"modeBy:stopped at the first mode, all read":       20,
		"shuffle:stopped at the first value, all read":     30,
		"eager:reads when called":                          50,
		"eager:reads when called, a source cut":            10,
		"partition:reads when called":                      50,
		"partition:reads when called, a source cut":        10,
		"partition:the other half is empty":                30,
		"ensure:error, source not read to its end":         30,
		"ensure:error, closing source closed":              20,
		"ensure:returns, all read":                         30,
		"ensure:diverges":                                  5,
		"mustEnsure:panics after values":                   30,
		"mustEnsure:stopped before the bad value, closed":  20,
		"mustEnsure:stopped, not panicked":                 30,
		"randomN:error":                                    30,
		"randomN:picked":                                   100,
		"randomN:zero values, all read":                    30,
		"randomN:diverges":                                 5,
		"groups:diverge":                                   50,
		"result:values":                                    100,
	}
}

// leanGroupsAnswerShapes says which of the answer shapes a run is.
func leanGroupsAnswerShapes(req leanGroupsRequest, want leanAnswer) map[string]bool {
	shapes := map[string]bool{}
	reads, firstYield, yields := 0, -1, 0
	for i, e := range want.Events {
		switch {
		case strings.HasPrefix(e, "y:"):
			yields++
			if firstYield < 0 {
				firstYield = i
			}
		case strings.HasPrefix(e, "r"):
			reads++
		}
	}
	m := req.Method
	n := req.Source.length()
	// The reads that come before the first yield are all there are to read.
	allRead := firstYield >= 2 && want.Outcome == "returned" && req.Stop != nil && *req.Stop == 0
	switch m {
	case "groupBy", "mapToGroups", "countBy", "modeBy", "shuffle":
		name := map[string]string{
			"groupBy": "first group", "mapToGroups": "first group",
			"countBy": "first count", "modeBy": "first mode", "shuffle": "first value",
		}[m]
		shapes[m+":stopped at the "+name+", all read"] = allRead && firstYield == reads
	case "eager":
		shapes["eager:reads when called"] = want.Built > 0 && want.Outcome == "returned"
		shapes["eager:reads when called, a source cut"] = want.Outcome == "diverged" && want.Built > 0
	case "partition":
		shapes["partition:reads when called"] = want.Built > 0 && want.Outcome == "returned"
		shapes["partition:reads when called, a source cut"] = want.Outcome == "diverged" && want.Built > 0
		// The consumer's half has no value though the source has some.
		shapes["partition:the other half is empty"] = want.Outcome == "returned" && yields == 0 && want.Built > 0 &&
			req.Source.Kind == "list" && n > 0
	case "ensure":
		shapes["ensure:error, source not read to its end"] = want.Outcome == "callerror" && want.Built < n &&
			req.Source.Kind == "list" && !req.Closing
		// The reads up to the bad value, and the one the source makes as the
		// call returns.
		bad := slices.Index(req.strs, true)
		if req.StrFrom != nil {
			bad = *req.StrFrom
		}
		shapes["ensure:error, closing source closed"] = want.Outcome == "callerror" && req.Closing &&
			bad >= 0 && want.Built == bad+2
		shapes["ensure:returns, all read"] = want.Outcome == "returned" && want.Built == n && n > 0
		shapes["ensure:diverges"] = want.Outcome == "diverged"
	case "mustEnsure":
		shapes["mustEnsure:panics after values"] = want.Outcome == "panicked" && yields > 0
		after := false
		for _, e := range want.Events {
			if strings.HasSuffix(e, ":f") {
				after = true
			} else if after && e == "r0" && req.Closing {
				shapes["mustEnsure:stopped before the bad value, closed"] = true
			}
		}
		shapes["mustEnsure:stopped, not panicked"] = req.Stop != nil && want.Outcome == "returned" && yields > 0 &&
			slices.Contains(req.strs, true)
	case "randomN":
		shapes["randomN:error"] = want.Outcome == "callerror"
		shapes["randomN:picked"] = want.Outcome == "returned" && yields > 0
		shapes["randomN:zero values, all read"] = req.N <= 0 && want.Outcome == "returned" && want.Built == n && n > 0
		shapes["randomN:diverges"] = want.Outcome == "diverged"
		shapes["result:values"] = want.Result != ""
	}
	if m == "shuffle" {
		shapes["result:values"] = want.Result != ""
	}
	shapes["groups:diverge"] = want.Outcome == "diverged"
	return shapes
}

// leanGroupsYielded is the values of the yields in a log, as they are written.
func leanGroupsYielded(log []string) []string {
	var values []string
	for _, e := range log {
		if v, ok := strings.CutPrefix(e, "y:"); ok {
			values = append(values, v[:strings.LastIndex(v, ":")])
		}
	}
	return values
}

// leanGroupsBlind writes a log with the values of its yields hidden, which is
// how a random method is compared: where it reads, how many values it yields
// and what the consumer answered, not which values.
func leanGroupsBlind(log []string) []string {
	blind := make([]string, len(log))
	for i, e := range log {
		blind[i] = e
		if v, ok := strings.CutPrefix(e, "y:"); ok {
			blind[i] = "y:_" + v[strings.LastIndex(v, ":"):]
		}
	}
	return blind
}

// leanGroupsSubset says whether got is some of the values of of, each no more
// often than it has: what a shuffle is, up to the values it did not get to.
func leanGroupsSubset(got, of []string) bool {
	left := slices.Clone(of)
	for _, v := range got {
		i := slices.Index(left, v)
		if i < 0 {
			return false
		}
		left = slices.Delete(left, i, i+1)
	}
	return true
}

// leanGroupsSubsequence says whether got is some of the values of of, in
// order, which is what RandomN picks.
func leanGroupsSubsequence(got, of []string) bool {
	i := 0
	for _, v := range of {
		if i < len(got) && got[i] == v {
			i++
		}
	}
	return i == len(got)
}

// leanGroupsSourceValues writes the values of a list source that is read to
// its end, as Lean writes the result.
func leanGroupsSourceValues(req leanGroupsRequest) (string, bool) {
	src := req.Source
	if src.Kind != "list" || src.Limit < src.length() {
		return "", false
	}
	values := []string{}
	for _, v := range src.ints {
		values = append(values, strconv.Itoa(v))
	}
	for _, p := range src.pairs {
		values = append(values, leanGroupsPair(p[0], p[1]))
	}
	return strings.Join(values, " "), true
}

// leanGroupsCheckRandom holds what a random method did to what Lean allows:
// the same reads, outcome and shape of yields, and values that are a
// permutation of the source, or a sublist of it, as far as the consumer took.
func leanGroupsCheckRandom(req leanGroupsRequest, got leanRun, want leanAnswer) string {
	if got.outcome != want.Outcome || got.built != want.Built ||
		!slices.Equal(leanGroupsBlind(got.log), leanGroupsBlind(want.Events)) {
		return "Go and Lean differ in what is read, when, and what the consumer answered"
	}
	values, of := leanGroupsYielded(got.log), strings.Fields(want.Result)
	if req.Method == "shuffle" && !leanGroupsSubset(values, of) {
		return fmt.Sprintf("Shuffle yielded %v, which is not some of the values %v", values, of)
	}
	if req.Method == "randomN" && !leanGroupsSubsequence(values, of) {
		return fmt.Sprintf("RandomN yielded %v, which is not some of the values %v in order", values, of)
	}
	if req.Method == "randomN" && want.Outcome == "returned" && req.Stop == nil && len(values) != max(req.N, 0) {
		return fmt.Sprintf("RandomN(%d) yielded %d values", req.N, len(values))
	}
	return ""
}

func TestGoAgreesWithLeanGroups(t *testing.T) {
	r := rand.New(rand.NewPCG(20261213, 1))
	var cases []leanGroupsCase
	for round := 0; round < 2*len(leanGroupsMethods)*9*8; round++ {
		cases = append(cases, leanGroupsGen(r, round)...)
	}
	requests := make([]leanGroupsRequest, len(cases))
	seen := map[string]int{}
	for i, c := range cases {
		requests[i] = c.req
		for _, tag := range c.tags {
			seen[tag]++
		}
	}
	for tag, floor := range leanGroupsFloors() {
		t.Logf("%s: %d (floor %d)", tag, seen[tag], floor)
		if seen[tag] < floor {
			t.Errorf("the generator made %d cases of %q, want at least %d", seen[tag], tag, floor)
		}
	}

	answers := leanAsk(t, requests)

	disagree := 0
	outcomes := map[string]int{}
	answerShapes := map[string]int{}
	report := func(req leanGroupsRequest, problem string) {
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
		for shape, is := range leanGroupsAnswerShapes(req, want) {
			if is {
				answerShapes[shape]++
			}
		}
		if want.Outcome == "panicked" && req.Method != "mustEnsure" {
			t.Errorf("the Lean model says a run panics: %v", req)
		}
		if values, ok := leanGroupsSourceValues(req); ok && leanGroupsRandom(req.Method) && !req.Closing &&
			want.Outcome != "callerror" && want.Result != values {
			report(req, fmt.Sprintf("the Lean model has the values %q, the source %q", want.Result, values))
		}
		runs := 1
		if leanGroupsRandom(req.Method) {
			runs = 4 // each a new order or choice
		}
		for range runs {
			got := leanGroupsGo(req)
			if leanGroupsRandom(req.Method) {
				if problem := leanGroupsCheckRandom(req, got, want); problem != "" {
					report(req, fmt.Sprintf("%s\n  go:   %s, built %d: %s\n  lean: %s, built %d: %s",
						problem, got.outcome, got.built, strings.Join(got.log, " "),
						want.Outcome, want.Built, strings.Join(want.Events, " ")))
				}
				continue
			}
			if got.outcome != want.Outcome || got.built != want.Built || !slices.Equal(got.log, want.Events) {
				report(req, fmt.Sprintf("go:   %s, built %d: %s\n  lean: %s, built %d: %s",
					got.outcome, got.built, strings.Join(got.log, " "),
					want.Outcome, want.Built, strings.Join(want.Events, " ")))
			}
		}
	}
	if disagree > 0 {
		t.Errorf("Go and Lean disagree on %d of %d runs", disagree, len(answers))
	}
	t.Logf("%d runs, by outcome %v", len(answers), outcomes)
	for shape, floor := range leanGroupsAnswerFloors() {
		t.Logf("answer %s: %d (floor %d)", shape, answerShapes[shape], floor)
		if answerShapes[shape] < floor {
			t.Errorf("the Lean model gave %d runs of %q, want at least %d", answerShapes[shape], shape, floor)
		}
	}
	// The answers have to include runs that return, a source Lean cuts where
	// it would go on, a call that returns an error, and the panic of MustEnsure.
	for outcome, floor := range map[string]int{"returned": 3000, "diverged": 300, "callerror": 100, "panicked": 50} {
		if outcomes[outcome] < floor {
			t.Errorf("the Lean model gave %d runs that %s, want at least %d", outcomes[outcome], outcome, floor)
		}
	}
}
