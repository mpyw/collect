//go:build leanmodel

// The sources: Of, FromSlice, FromSeq, FromSeq2, Empty, EmptyKeyed,
// FromEntries, FromMap, Seq, Range, RangeStep and Times. They are the world sources of the Lean model.
// A range is a loop over a machine integer or a float, so the test runs it
// for every type of Number, at the edges of the type, and holds Go to the
// model's `rangeSeq` and `floatSeq` value for value.
//declscope:namespace lean

package leanmodel

import (
	"encoding/json"
	"fmt"
	"iter"
	"math"
	"math/big"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/mpyw/collect"
)

var leanSourcesIntTypes = []string{
	"int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64", "uintptr",
}

// leanSourcesRequest is one run of a method of the world sources. A method
// of a collection that is run more than once has a consumer for each run in
// Stops, and the runs' events come back with "|" between them.
type leanSourcesRequest struct {
	Fn     string `json:"fn"`
	World  string `json:"world"`
	Method string `json:"method"`
	Keyed  bool   `json:"keyed"`

	// Of and FromSlice: the slice, and the writes the caller makes to its
	// elements before each run.
	Items []int      `json:"items"`
	Muts  [][][2]int `json:"muts"`
	Stops []*int     `json:"stops"`
	// FromMap: the pairs of the map.
	Pairs [][2]int `json:"pairs"`

	// FromSeq, FromSeq2 and FromEntries: the sequence they read.
	Source *leanSource `json:"source,omitempty"`

	// Range and RangeStep: the type, and the numbers as decimals (a float as
	// the bits of its value). Limit is how many numbers the run may yield
	// before the test cuts it, as it does an endless source.
	Ty    string `json:"ty,omitempty"`
	From  string `json:"from,omitempty"`
	To    string `json:"to,omitempty"`
	Step  string `json:"step,omitempty"`
	Limit int    `json:"limit"`

	// Times: n, and the function.
	N   string         `json:"n,omitempty"`
	Fun map[string]any `json:"fun,omitempty"`

	Stop *int `json:"stop"`

	// Go only.
	appends []bool // the caller appends to its slice before the run
	spare   int    // capacity beyond the length of the slice
	fun     leanFn
}

type leanSourcesCase struct {
	req  leanSourcesRequest
	tags []string
}

func leanSourcesIsRange(method string) bool { return method == "range" || method == "rangeStep" }

// leanSourcesBounds is the least and greatest value of an integer type.
func leanSourcesBounds(ty string) (lo, hi *big.Int, signed bool) {
	bits := 64
	switch ty {
	case "int8", "uint8":
		bits = 8
	case "int16", "uint16":
		bits = 16
	case "int32", "uint32":
		bits = 32
	}
	one := big.NewInt(1)
	if strings.HasPrefix(ty, "uint") {
		hi = new(big.Int).Sub(new(big.Int).Lsh(one, uint(bits)), one)
		return big.NewInt(0), hi, false
	}
	half := new(big.Int).Lsh(one, uint(bits-1))
	return new(big.Int).Neg(half), new(big.Int).Sub(half, one), true
}

func leanSourcesParse[N collect.Number](s string) N {
	var zero N
	if zero-1 < zero {
		v, err := strconv.ParseInt(s, 10, 64)
		if err != nil {
			panic(err)
		}
		return N(v)
	}
	v, err := strconv.ParseUint(s, 10, 64)
	if err != nil {
		panic(err)
	}
	return N(v)
}

// leanSourcesRuns joins the runs of a collection that is run more than
// once, as the Lean model does: "|" between their events, and their outcomes
// joined by commas.
func leanSourcesRuns(run *leanRun, stops []*int, consume func(sub *leanRun, k int, stop *int)) {
	var outcomes []string
	for k, stop := range stops {
		sub := &leanRun{}
		consume(sub, k, stop)
		if k > 0 {
			run.log = append(run.log, "|")
		}
		run.log = append(run.log, sub.log...)
		outcomes = append(outcomes, sub.outcome)
	}
	run.outcome = strings.Join(outcomes, ",")
}

// leanSourcesConsume ranges over seq as leanConsume does, and cuts the run
// when seq would yield more than limit values, as it does an endless
// source: Lean says such a run diverges.
func leanSourcesConsume[V any](run *leanRun, seq iter.Seq[V], format func(V) string, stop *int, limit int) {
	defer leanFinish(run)
	n := 0
	for v := range seq {
		if n == limit {
			run.cut = true
			panic(leanDivergedValue{})
		}
		more := stop == nil || n != *stop
		run.log = append(run.log, "y:"+format(v)+":"+map[bool]string{true: "t", false: "f"}[more])
		if !more {
			break
		}
		n++
	}
	run.outcome = "returned"
}

func leanSourcesGoSlice(run *leanRun, req leanSourcesRequest) {
	items := slices.Grow(slices.Clone(req.Items), req.spare)
	var c collect.Collection[int]
	if req.Method == "of" {
		c = collect.Of(items...)
	} else {
		c = collect.FromSlice(items)
	}
	leanSourcesRuns(run, req.Stops, func(sub *leanRun, k int, stop *int) {
		for _, w := range req.Muts[k] {
			items[w[0]] = w[1]
		}
		if req.appends[k] {
			// The caller's own slice grows, which is another header.
			_ = append(items, 99)
		}
		leanConsume(sub, c.Seq(), strconv.Itoa, stop)
	})
}

func leanSourcesGoSeq(run *leanRun, req leanSourcesRequest) {
	if req.Keyed {
		var c collect.KeyedCollection[int, int]
		switch req.Method {
		case "fromSeq":
			c = collect.FromSeq2(leanSourceSeq2(run, *req.Source, 0, false))
		case "fromSeqNil":
			c = collect.FromSeq2[int, int](nil)
		case "empty":
			c = collect.EmptyKeyed[int, int]()
		}
		run.built = run.reads
		leanConsume2(run, c.Seq(), req.Stop)
		return
	}
	var c collect.Collection[int]
	switch req.Method {
	case "fromSeq":
		c = collect.FromSeq(leanSourceSeq(run, *req.Source, 0, false))
	case "fromSeqNil":
		c = collect.FromSeq[int](nil)
	case "empty":
		c = collect.Empty[int]()
	}
	run.built = run.reads
	leanConsume(run, c.Seq(), strconv.Itoa, req.Stop)
}

func leanSourcesGoEntries(run *leanRun, req leanSourcesRequest) {
	entries := collect.FromSeq(func(yield func(collect.Entry[int, int]) bool) {
		for k, v := range leanSourceSeq2(run, *req.Source, 0, false) {
			if !yield(collect.E(k, v)) {
				return
			}
		}
	})
	c := collect.FromEntries(entries)
	run.built = run.reads
	leanConsume2(run, c.Seq(), req.Stop)
}

func leanSourcesGoMap(run *leanRun, req leanSourcesRequest) {
	m := map[int]int{}
	for _, p := range req.Pairs {
		m[p[0]] = p[1]
	}
	c := collect.FromMap(m)
	leanSourcesRuns(run, req.Stops, func(sub *leanRun, _ int, stop *int) {
		leanConsume2(sub, c.Seq(), stop)
	})
}

func leanSourcesIntRun[N collect.Number](run *leanRun, req leanSourcesRequest) {
	from, to := leanSourcesParse[N](req.From), leanSourcesParse[N](req.To)
	c, ok := leanCall(run, func() collect.Collection[N] {
		if req.Method == "range" {
			return collect.Range(from, to)
		}
		return collect.RangeStep(from, to, leanSourcesParse[N](req.Step))
	})
	if !ok {
		return
	}
	leanSourcesConsume(run, c.Seq(), func(v N) string { return fmt.Sprint(v) }, req.Stop, req.Limit)
}

func leanSourcesFloatRun[F float32 | float64](run *leanRun, req leanSourcesRequest,
	fromBits func(uint64) F, toBits func(F) uint64) {
	bits := func(s string) F {
		n, err := strconv.ParseUint(s, 10, 64)
		if err != nil {
			panic(err)
		}
		return fromBits(n)
	}
	from, to := bits(req.From), bits(req.To)
	c, ok := leanCall(run, func() collect.Collection[F] {
		if req.Method == "range" {
			return collect.Range(from, to)
		}
		return collect.RangeStep(from, to, bits(req.Step))
	})
	if !ok {
		return
	}
	leanSourcesConsume(run, c.Seq(), func(v F) string { return strconv.FormatUint(toBits(v), 10) }, req.Stop, req.Limit)
}

func leanSourcesGoRange(run *leanRun, req leanSourcesRequest) {
	switch req.Ty {
	case "int":
		leanSourcesIntRun[int](run, req)
	case "int8":
		leanSourcesIntRun[int8](run, req)
	case "int16":
		leanSourcesIntRun[int16](run, req)
	case "int32":
		leanSourcesIntRun[int32](run, req)
	case "int64":
		leanSourcesIntRun[int64](run, req)
	case "uint":
		leanSourcesIntRun[uint](run, req)
	case "uint8":
		leanSourcesIntRun[uint8](run, req)
	case "uint16":
		leanSourcesIntRun[uint16](run, req)
	case "uint32":
		leanSourcesIntRun[uint32](run, req)
	case "uint64":
		leanSourcesIntRun[uint64](run, req)
	case "uintptr":
		leanSourcesIntRun[uintptr](run, req)
	case "float64":
		leanSourcesFloatRun(run, req, math.Float64frombits, math.Float64bits)
	case "float32":
		leanSourcesFloatRun(run, req,
			func(n uint64) float32 { return math.Float32frombits(uint32(n)) },
			func(v float32) uint64 { return uint64(math.Float32bits(v)) })
	default:
		panic("unknown type " + req.Ty)
	}
}

// leanSourcesGoTimes runs Times, and returns how many times it called f.
func leanSourcesGoTimes(run *leanRun, req leanSourcesRequest) int {
	n, err := strconv.Atoi(req.N)
	if err != nil {
		panic(err)
	}
	f, calls := req.fun.fn(), 0
	c := collect.Times(n, func(i int) int {
		calls++
		return f(i)
	})
	leanSourcesConsume(run, c.Seq(), strconv.Itoa, req.Stop, req.Limit)
	return calls
}

// leanSourcesGo is what Go does in a run: its log, and for Times how many
// times it called f.
func leanSourcesGo(req leanSourcesRequest) (leanRun, int) {
	var run leanRun
	calls := -1
	switch req.Method {
	case "of", "fromSlice":
		leanSourcesGoSlice(&run, req)
	case "fromSeq", "fromSeqNil", "empty":
		leanSourcesGoSeq(&run, req)
	case "fromEntries":
		leanSourcesGoEntries(&run, req)
	case "fromMap":
		leanSourcesGoMap(&run, req)
	case "range", "rangeStep":
		leanSourcesGoRange(&run, req)
	case "times":
		calls = leanSourcesGoTimes(&run, req)
	default:
		panic("unknown method " + req.Method)
	}
	return run, calls
}

func leanSourcesClamp(v, lo, hi *big.Int) *big.Int {
	switch {
	case v.Cmp(lo) < 0:
		return new(big.Int).Set(lo)
	case v.Cmp(hi) > 0:
		return new(big.Int).Set(hi)
	}
	return v
}

// leanSourcesPick picks a number of the type, with a bias towards its edges
// and towards zero.
func leanSourcesPick(r *rand.Rand, lo, hi *big.Int) *big.Int {
	small := func(a, b int) *big.Int { return leanSourcesClamp(big.NewInt(int64(a+r.IntN(b-a+1))), lo, hi) }
	switch r.IntN(10) {
	case 0:
		return new(big.Int).Set(lo)
	case 1:
		return new(big.Int).Set(hi)
	case 2:
		return leanSourcesClamp(new(big.Int).Add(lo, big.NewInt(int64(r.IntN(3)))), lo, hi)
	case 3:
		return leanSourcesClamp(new(big.Int).Sub(hi, big.NewInt(int64(r.IntN(3)))), lo, hi)
	case 4:
		size := new(big.Int).Add(new(big.Int).Sub(hi, lo), big.NewInt(1))
		z := new(big.Int).SetUint64(r.Uint64())
		return z.Mod(z, size).Add(z, lo)
	case 5:
		return small(0, 5)
	}
	return small(-12, 12)
}

// leanSourcesStepOf picks a step: mostly a small one, and sometimes one as
// large as the type, so that its sum wraps.
func leanSourcesStepOf(r *rand.Rand, lo, hi *big.Int) *big.Int {
	half := new(big.Int).Rsh(hi, 1)
	switch r.IntN(14) {
	case 0:
		return big.NewInt(0)
	case 1:
		return new(big.Int).Set(hi)
	case 2:
		return new(big.Int).Set(lo)
	case 3:
		return leanSourcesClamp(new(big.Int).Sub(hi, big.NewInt(1)), lo, hi)
	case 4:
		return half
	case 5:
		return leanSourcesClamp(new(big.Int).Add(lo, big.NewInt(1)), lo, hi)
	case 6, 7:
		return leanSourcesClamp(big.NewInt(int64(1+r.IntN(3))), lo, hi)
	case 8:
		return leanSourcesClamp(big.NewInt(int64(-1-r.IntN(3))), lo, hi)
	}
	return leanSourcesPick(r, lo, hi)
}

// leanSourcesIntCase makes a range or a range with a step of an integer
// type, with the shapes it is one of.
func leanSourcesIntCase(r *rand.Rand, ty, method string) leanSourcesCase {
	lo, hi, signed := leanSourcesBounds(ty)
	step := big.NewInt(1)
	if method == "rangeStep" {
		step = leanSourcesStepOf(r, lo, hi)
	}
	from := leanSourcesPick(r, lo, hi)
	var to *big.Int
	switch r.IntN(6) {
	case 0:
		to = new(big.Int).Set(from)
	case 1, 2:
		// A whole number of steps away, or one short of that.
		k := big.NewInt(int64(r.IntN(8)))
		to = new(big.Int).Add(from, new(big.Int).Mul(k, step))
		if r.IntN(2) == 0 {
			to.Sub(to, big.NewInt(1))
		}
	case 3:
		to = new(big.Int).Sub(from, new(big.Int).Mul(big.NewInt(int64(r.IntN(8))), step))
	default:
		to = leanSourcesPick(r, lo, hi)
	}
	to = leanSourcesClamp(to, lo, hi)
	limit := 1 + r.IntN(14)
	if r.IntN(8) == 0 {
		limit = 40
	}
	req := leanSourcesRequest{
		Fn: "run", World: "sources", Method: method, Ty: ty, Limit: limit,
		From: from.String(), To: to.String(), Step: step.String(),
	}
	if method == "range" {
		req.Step = ""
	}
	tags := []string{"m:" + method, "range:" + ty, method + ":" + ty}
	if r.IntN(4) == 0 {
		s := r.IntN(limit + 2)
		req.Stop = &s
		tags = append(tags, "range:stop")
	}
	return leanSourcesIntShapes(req, lo, hi, signed, from, to, step, tags)
}

// leanSourcesIntShapes says which shapes of the guard of the loop a request
// reaches, from the exact arithmetic that Go's integer loop must agree with.
func leanSourcesIntShapes(req leanSourcesRequest, lo, hi *big.Int, signed bool, from, to, step *big.Int,
	tags []string) leanSourcesCase {
	if step.Sign() == 0 {
		return leanSourcesCase{req, append(tags, "range:step zero")}
	}
	up := from.Cmp(to) <= 0
	mag := new(big.Int).Abs(step)
	dist := new(big.Int).Abs(new(big.Int).Sub(to, from))
	count := new(big.Int).Add(new(big.Int).Div(dist, mag), big.NewInt(1))
	// The first number past to, as the numbers of the type would be if
	// they did not wrap.
	past := new(big.Int).Mul(count, mag)
	if up {
		past.Add(from, past)
	} else {
		past.Sub(from, past)
	}
	if up {
		tags = append(tags, "range:up")
	} else {
		tags = append(tags, "range:down")
	}
	if from.Cmp(to) == 0 {
		tags = append(tags, "range:one number")
	}
	if step.Sign() < 0 {
		tags = append(tags, "range:negative step")
		if signed && step.Cmp(lo) == 0 {
			tags = append(tags, "range:least step")
		}
	}
	if mag.Cmp(big.NewInt(1)) == 0 {
		tags = append(tags, "range:step one")
	}
	if new(big.Int).Mod(dist, mag).Sign() == 0 {
		tags = append(tags, "range:exact")
	} else {
		tags = append(tags, "range:past to")
	}
	switch {
	case count.Cmp(big.NewInt(int64(req.Limit))) > 0:
		tags = append(tags, "range:cut")
	case past.Cmp(lo) < 0 || past.Cmp(hi) > 0:
		tags = append(tags, "range:wraps at the edge")
	}
	if to.Cmp(hi) == 0 || to.Cmp(lo) == 0 {
		tags = append(tags, "range:to at the edge")
	}
	return leanSourcesCase{req, tags}
}

var leanSourcesFloats = []float64{
	0, math.Copysign(0, -1), 1, -1, 0.1, -0.1, 0.25, 0.3, 0.5, 2, 3, -2.5, 7.5, 10, 100,
	1e-9, 5e-324, 1e15, 1e16, 9007199254740992, 1e300, math.MaxFloat64, -math.MaxFloat64,
	math.Inf(1), math.Inf(-1), math.NaN(), math.SmallestNonzeroFloat32, math.MaxFloat32,
}

func leanSourcesFloatBits(ty string, v float64) string {
	if ty == "float32" {
		return strconv.FormatUint(uint64(math.Float32bits(float32(v))), 10)
	}
	return strconv.FormatUint(math.Float64bits(v), 10)
}

func leanSourcesFloatCase(r *rand.Rand, ty, method string) leanSourcesCase {
	pick := func() float64 {
		if r.IntN(3) == 0 {
			return float64(r.IntN(41)-20) / float64(1+r.IntN(10))
		}
		return leanSourcesFloats[r.IntN(len(leanSourcesFloats))]
	}
	from, to, step := pick(), pick(), pick()
	tags := []string{"m:" + method, "range:" + ty, method + ":" + ty}
	switch r.IntN(4) {
	case 0:
		// Whole decimals: the rounding that adding would build up.
		from, to, step = 0, float64(1+r.IntN(5)), []float64{0.1, 0.2, 0.25, 0.3, 0.7}[r.IntN(5)]
		tags = append(tags, "float:decimal steps")
	case 1:
		// A step too small to change from.
		from, to, step = 1e16, 1e16+float64(r.IntN(40)), float64(1+r.IntN(3))
		if ty == "float32" {
			from, to = 1<<24, 1<<24+float64(r.IntN(40))
		}
		tags = append(tags, "float:step too small")
	}
	limit := 1 + r.IntN(30)
	req := leanSourcesRequest{
		Fn: "run", World: "sources", Method: method, Ty: ty, Limit: limit,
		From: leanSourcesFloatBits(ty, from), To: leanSourcesFloatBits(ty, to), Step: leanSourcesFloatBits(ty, step),
	}
	if method == "range" {
		req.Step = ""
		step = 1
	}
	if r.IntN(4) == 0 {
		s := r.IntN(limit + 2)
		req.Stop = &s
		tags = append(tags, "range:stop")
	}
	switch {
	case math.IsNaN(from) || math.IsNaN(to) || math.IsNaN(step):
		tags = append(tags, "float:nan")
	case step == 0:
		tags = append(tags, "float:step zero")
	}
	if math.IsInf(from, 0) || math.IsInf(to, 0) || math.IsInf(step, 0) {
		tags = append(tags, "float:infinite")
	}
	if step < 0 {
		tags = append(tags, "float:negative step")
	}
	if from > to {
		tags = append(tags, "float:down")
	} else {
		tags = append(tags, "float:up")
	}
	if from == 0 && math.Signbit(from) || to == 0 && math.Signbit(to) {
		tags = append(tags, "float:negative zero")
	}
	return leanSourcesCase{req, tags}
}

func leanSourcesSliceCase(r *rand.Rand, method string) leanSourcesCase {
	n := leanIntArg(r, 0, 1, 2, 3, 4, 6)
	items := make([]int, n)
	for i := range items {
		items[i] = r.IntN(10)
	}
	runs := 1 + r.IntN(4)
	req := leanSourcesRequest{
		Fn: "run", World: "sources", Method: method, Items: items,
		Muts: make([][][2]int, runs), Stops: make([]*int, runs), appends: make([]bool, runs),
	}
	tags := []string{"m:" + method, "slice:" + method}
	if n == 0 {
		tags = append(tags, "slice:empty")
	}
	if r.IntN(2) == 0 {
		req.spare = 1 + r.IntN(3)
		tags = append(tags, "slice:spare capacity")
	}
	for k := range runs {
		req.Muts[k] = [][2]int{}
		if n > 0 && r.IntN(2) == 0 {
			for range 1 + r.IntN(2) {
				req.Muts[k] = append(req.Muts[k], [2]int{r.IntN(n), 10 + r.IntN(90)})
			}
			tags = append(tags, "slice:written")
			if k == 0 {
				tags = append(tags, "slice:written before the first run")
			} else {
				tags = append(tags, "slice:written between runs")
			}
		}
		if r.IntN(3) == 0 {
			req.appends[k] = true
			tags = append(tags, "slice:appended")
		}
		if r.IntN(3) == 0 {
			s := r.IntN(n + 2)
			req.Stops[k] = &s
			tags = append(tags, "slice:stop")
		}
	}
	if runs > 1 {
		tags = append(tags, "slice:runs more than once")
	}
	return leanSourcesCase{req, tags}
}

func leanSourcesSeqCase(r *rand.Rand, method string, keyed bool) leanSourcesCase {
	world := "seq"
	if keyed {
		world = "seq2"
	}
	src, tags := leanGenSource(r, world)
	req := leanSourcesRequest{Fn: "run", World: "sources", Method: method, Keyed: keyed, Source: &src}
	form := "collection"
	if keyed {
		form = "keyed"
	}
	tags = append(tags, "m:"+method, method+":"+form)
	if r.IntN(2) == 0 {
		s := r.IntN(src.length() + 2)
		req.Stop = &s
		tags = append(tags, "seq:stop")
	}
	return leanSourcesCase{req, tags}
}

func leanSourcesEntriesCase(r *rand.Rand) leanSourcesCase {
	c := leanSourcesSeqCase(r, "fromEntries", true)
	c.tags = append(c.tags, "m:fromEntries")
	return c
}

func leanSourcesMapCase(r *rand.Rand) leanSourcesCase {
	n := leanIntArg(r, 0, 1, 2, 3, 5, 8)
	keys := r.Perm(n + 3)[:n]
	pairs := make([][2]int, n)
	for i, k := range keys {
		pairs[i] = [2]int{k, r.IntN(10)}
	}
	runs := 1 + r.IntN(3)
	req := leanSourcesRequest{Fn: "run", World: "sources", Method: "fromMap", Pairs: pairs, Stops: make([]*int, runs)}
	tags := []string{"m:fromMap"}
	if n == 0 {
		tags = append(tags, "map:empty")
	}
	if n >= 3 {
		tags = append(tags, "map:several")
	}
	for k := range runs {
		if r.IntN(3) == 0 {
			s := r.IntN(n + 2)
			req.Stops[k] = &s
			tags = append(tags, "map:stop")
		}
	}
	if runs > 1 {
		tags = append(tags, "map:runs more than once")
	}
	return leanSourcesCase{req, tags}
}

func leanSourcesTimesCase(r *rand.Rand) leanSourcesCase {
	ns := []string{"-5", "-1", "0", "1", "2", "3", "5", "8", "20", "9223372036854775807", "1000000000000", "-9223372036854775808"}
	n := ns[r.IntN(len(ns))]
	limit := 1 + r.IntN(12)
	f := leanGenFn(r)
	req := leanSourcesRequest{Fn: "run", World: "sources", Method: "times", N: n, Limit: limit, Fun: f.spec(), fun: f}
	tags := []string{"m:times", "times:fn:" + f.kind}
	v, _ := strconv.ParseInt(n, 10, 64)
	switch {
	case v < 0:
		tags = append(tags, "times:negative")
	case v == 0:
		tags = append(tags, "times:zero")
	case v == 1:
		tags = append(tags, "times:one")
	case v <= int64(limit):
		tags = append(tags, "times:within")
	default:
		tags = append(tags, "times:cut")
	}
	if r.IntN(3) == 0 {
		s := r.IntN(limit + 2)
		req.Stop = &s
		tags = append(tags, "times:stop")
	}
	return leanSourcesCase{req, tags}
}

func leanSourcesGen(r *rand.Rand) []leanSourcesCase {
	var cases []leanSourcesCase
	for _, ty := range leanSourcesIntTypes {
		for range 500 {
			cases = append(cases, leanSourcesIntCase(r, ty, "rangeStep"))
		}
		for range 120 {
			cases = append(cases, leanSourcesIntCase(r, ty, "range"))
		}
	}
	for _, ty := range []string{"float64", "float32"} {
		for range 1200 {
			cases = append(cases, leanSourcesFloatCase(r, ty, "rangeStep"))
		}
		for range 200 {
			cases = append(cases, leanSourcesFloatCase(r, ty, "range"))
		}
	}
	for range 500 {
		cases = append(cases, leanSourcesSliceCase(r, "of"), leanSourcesSliceCase(r, "fromSlice"))
	}
	for _, method := range []string{"fromSeq", "fromSeqNil", "empty"} {
		for range 300 {
			cases = append(cases, leanSourcesSeqCase(r, method, false), leanSourcesSeqCase(r, method, true))
		}
	}
	for range 600 {
		cases = append(cases, leanSourcesEntriesCase(r), leanSourcesMapCase(r), leanSourcesTimesCase(r))
	}
	return cases
}

func leanSourcesFloors() map[string]int {
	floors := map[string]int{
		"m:of": 400, "m:fromSlice": 400, "m:fromSeq": 400, "m:fromSeqNil": 400, "m:empty": 400, "m:fromEntries": 400,
		"m:fromMap": 400, "m:range": 800, "m:rangeStep": 4000, "m:times": 400,
		"slice:empty": 100, "slice:spare capacity": 200, "slice:written": 400,
		"slice:written before the first run": 200, "slice:written between runs": 200,
		"slice:appended": 200, "slice:stop": 200, "slice:runs more than once": 400,
		"fromSeq:collection": 150, "fromSeq:keyed": 150, "fromSeqNil:collection": 150,
		"fromSeqNil:keyed": 150, "empty:collection": 150, "empty:keyed": 150, "seq:stop": 200, "src:empty": 40, "src:endless": 80, "src:cut": 20,
		"map:empty": 30, "map:several": 200, "map:stop": 200, "map:runs more than once": 200,
		"times:negative": 40, "times:zero": 40, "times:one": 25, "times:within": 100, "times:cut": 100,
		"times:stop": 100,
		"range:stop": 500, "range:step zero": 100, "range:up": 2000, "range:down": 1500,
		"range:one number": 200, "range:negative step": 600, "range:least step": 60, "range:step one": 600,
		"range:exact": 1500, "range:past to": 800, "range:cut": 600, "range:wraps at the edge": 300,
		"range:to at the edge": 400,
		"float:nan":            60, "float:step zero": 40, "float:infinite": 100, "float:negative step": 200,
		"float:down": 400, "float:up": 400, "float:negative zero": 40, "float:decimal steps": 400,
		"float:step too small": 400,
	}
	for _, ty := range leanSourcesIntTypes {
		floors["range:"+ty] = 400
		floors["rangeStep:"+ty] = 400
	}
	for _, ty := range []string{"float64", "float32"} {
		floors["range:"+ty] = 1000
		floors["rangeStep:"+ty] = 1000
	}
	for _, kind := range []string{"id", "add", "mul", "neg", "rem"} {
		floors["times:fn:"+kind] = 20
	}
	return floors
}

// leanSourcesAnswerShapes says which shapes the answer of the Lean model has,
// which show that a run reached the code it is about.
func leanSourcesAnswerShapes(req leanSourcesRequest, want leanAnswer) map[string]bool {
	shapes := map[string]bool{}
	var yielded []string
	for _, e := range want.Events {
		if strings.HasPrefix(e, "y:") {
			yielded = append(yielded, e)
		}
	}
	switch {
	case leanSourcesIsRange(req.Method) && want.Outcome == "callpanicked":
		shapes["range:call panics"] = true
	case leanSourcesIsRange(req.Method) && want.Outcome == "diverged":
		shapes["range:cut"] = true
	case leanSourcesIsRange(req.Method) && len(yielded) == 0:
		shapes["range:no numbers"] = true
	case leanSourcesIsRange(req.Method) && len(yielded) == 1 && want.Outcome == "returned" && req.Stop == nil:
		shapes["range:one number returned"] = true
	}
	if leanSourcesIsRange(req.Method) && !strings.HasPrefix(req.Ty, "float") && want.Outcome == "returned" &&
		len(yielded) > 0 && req.Stop == nil {
		lo, hi, _ := leanSourcesBounds(req.Ty)
		last := strings.Split(yielded[len(yielded)-1], ":")[1]
		if last == hi.String() || last == lo.String() {
			shapes["range:ends at the edge of the type"] = true
		}
		if len(yielded) > 1 {
			shapes["range:several numbers returned"] = true
		}
	}
	if req.Method == "fromSlice" || req.Method == "of" {
		// The writes are 10 and over, the elements under 10.
		wrote := false
		for _, run := range req.Muts {
			wrote = wrote || len(run) > 0
		}
		sees := false
		for _, e := range yielded {
			v, _ := strconv.Atoi(strings.Split(e, ":")[1])
			sees = sees || v >= 10
		}
		shapes["fromSlice:sees a write"] = req.Method == "fromSlice" && sees
		shapes["of:ignores the writes"] = req.Method == "of" && wrote && !sees
	}
	if req.Method == "times" {
		switch {
		case len(yielded) == 0:
			shapes["times:empty"] = true
		case want.Outcome == "diverged":
			shapes["times:cut"] = true
		default:
			shapes["times:values"] = true
		}
	}
	if req.Method == "fromSeqNil" || req.Method == "empty" {
		shapes[req.Method+":empty"] = len(want.Events) == 0 && want.Outcome == "returned"
	}
	return shapes
}

func leanSourcesAnswerFloors() map[string]int {
	return map[string]int{
		"range:call panics": 150, "range:cut": 600, "range:no numbers": 50, "range:one number returned": 300,
		"range:ends at the edge of the type": 300, "range:several numbers returned": 800,
		"fromSlice:sees a write": 200, "of:ignores the writes": 200,
		"times:empty": 100, "times:cut": 100, "times:values": 100, "fromSeqNil:empty": 300, "empty:empty": 300,
	}
}

// leanSourcesMapAgrees compares Go with the model for FromMap: the order of
// a map is not specified, so a run agrees when it yields the model's pairs as
// a bag, and a run that stops yields as many, with no pair twice.
func leanSourcesMapAgrees(req leanSourcesRequest, got leanRun, want leanAnswer) string {
	if got.outcome != want.Outcome {
		return "outcomes " + got.outcome + " and " + want.Outcome
	}
	split := func(log []string) [][]string {
		runs := [][]string{{}}
		for _, e := range log {
			if e == "|" {
				runs = append(runs, []string{})
			} else {
				runs[len(runs)-1] = append(runs[len(runs)-1], e)
			}
		}
		return runs
	}
	gotRuns, wantRuns := split(got.log), split(want.Events)
	if len(gotRuns) != len(wantRuns) {
		return "the number of runs differs"
	}
	flag := func(e string) string { return e[strings.LastIndex(e, ":")+1:] }
	value := func(e string) string { return e[:strings.LastIndex(e, ":")] }
	for i := range gotRuns {
		g, w := gotRuns[i], wantRuns[i]
		if len(g) != len(w) {
			return fmt.Sprintf("run %d yields %d pairs, the model %d", i, len(g), len(w))
		}
		var gv, wv []string
		for j := range g {
			if flag(g[j]) != flag(w[j]) {
				return fmt.Sprintf("run %d: the consumer's answers differ at %d", i, j)
			}
			gv, wv = append(gv, value(g[j])), append(wv, value(w[j]))
		}
		if req.Stops[i] == nil {
			slices.Sort(gv)
			slices.Sort(wv)
			if !slices.Equal(gv, wv) {
				return fmt.Sprintf("run %d yields %v, the model %v", i, gv, wv)
			}
			continue
		}
		var all []string
		for _, p := range req.Pairs {
			all = append(all, fmt.Sprintf("y:%d,%d", p[0], p[1]))
		}
		for _, v := range gv {
			at := slices.Index(all, v)
			if at < 0 {
				return fmt.Sprintf("run %d yields %s, which is not a pair of the map", i, v)
			}
			all = slices.Delete(all, at, at+1)
		}
	}
	return ""
}

func TestGoAgreesWithLeanSources(t *testing.T) {
	r := rand.New(rand.NewPCG(20261214, 1))
	cases := leanSourcesGen(r)
	requests := make([]leanSourcesRequest, len(cases))
	seen := map[string]int{}
	for i, c := range cases {
		requests[i] = c.req
		for _, tag := range c.tags {
			seen[tag]++
		}
	}
	for tag, floor := range leanSourcesFloors() {
		t.Logf("%s: %d (floor %d)", tag, seen[tag], floor)
		if seen[tag] < floor {
			t.Errorf("the generator made %d cases of %q, want at least %d", seen[tag], tag, floor)
		}
	}

	answers := leanAsk(t, requests)

	disagree := 0
	outcomes := map[string]int{}
	answerShapes := map[string]int{}
	report := func(req leanSourcesRequest, problem string) {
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
		outcomes[strings.Split(want.Outcome, ",")[0]]++
		for shape, is := range leanSourcesAnswerShapes(req, want) {
			if is {
				answerShapes[shape]++
			}
		}
		got, calls := leanSourcesGo(req)
		if req.Method == "fromMap" {
			if problem := leanSourcesMapAgrees(req, got, want); problem != "" {
				report(req, problem)
			}
			continue
		}
		if got.outcome != want.Outcome || got.built != want.Built || !slices.Equal(got.log, want.Events) {
			report(req, fmt.Sprintf("go:   %s, built %d: %s\n  lean: %s, built %d: %s",
				got.outcome, got.built, strings.Join(got.log, " "),
				want.Outcome, want.Built, strings.Join(want.Events, " ")))
			continue
		}
		if req.Method == "times" {
			// f is called once for each value, and for none when n < 1: the
			// value that the run is cut at is one it was called for.
			yields := 0
			for _, e := range got.log {
				if strings.HasPrefix(e, "y:") {
					yields++
				}
			}
			extra := 0
			if got.outcome == "diverged" {
				extra = 1
			}
			if calls != yields+extra {
				report(req, fmt.Sprintf("Times called f %d times for %d values", calls, yields))
			}
		}
	}
	if disagree > 0 {
		t.Errorf("Go and Lean disagree on %d of %d runs", disagree, len(answers))
	}
	t.Logf("%d runs, by outcome %v", len(answers), outcomes)
	for shape, floor := range leanSourcesAnswerFloors() {
		t.Logf("answer %s: %d (floor %d)", shape, answerShapes[shape], floor)
		if answerShapes[shape] < floor {
			t.Errorf("the Lean model gave %d runs of %q, want at least %d", answerShapes[shape], shape, floor)
		}
	}
	for outcome, floor := range map[string]int{"returned": 5000, "diverged": 600, "callpanicked": 150} {
		if outcomes[outcome] < floor {
			t.Errorf("the Lean model gave %d runs that %s, want at least %d", outcomes[outcome], outcome, floor)
		}
	}
	// A run that Lean says panicked would be a range function that Go
	// stopped, which none of these is.
	if outcomes["panicked"] > 0 {
		t.Errorf("the Lean model says %d runs panic", outcomes["panicked"])
	}
}
