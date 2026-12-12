//go:build leanmodel

// The methods that keep state across reads: Remember and Partition, each on
// Collection and on KeyedCollection. They are the world state of the Lean
// model. A run of this world is a session: the collection is built once and
// run several times, each time against its own consumer, and for Partition
// each time through one of the two results. The events of the runs come back
// with "|" between them, and their outcomes joined by commas.
//declscope:namespace lean

package leanmodel

import (
	"encoding/json"
	"fmt"
	"iter"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/mpyw/collect"
)

type leanStateRun struct {
	Which bool `json:"which"` // Partition: the values that match, or the others
	Stop  *int `json:"stop"`
}

type leanStateRequest struct {
	Fn      string         `json:"fn"`
	World   string         `json:"world"`
	Method  string         `json:"method"` // remember or partition
	Keyed   bool           `json:"keyed"`
	Source  leanSource     `json:"source"`
	Closing bool           `json:"closing,omitempty"`
	Pred    map[string]any `json:"pred,omitempty"`
	Sel     string         `json:"sel,omitempty"`
	Runs    []leanStateRun `json:"runs"`

	pred leanPred
}

type leanStateCase struct {
	req  leanStateRequest
	tags []string
}

// leanStateLog is the log of a session. Remember stops a source that no
// reader is left for when the collection is garbage collected, and a
// closing source reads once more then, from another goroutine: so the log
// is guarded, and frozen when the last run has ended.
type leanStateLog struct {
	mu     sync.Mutex
	log    []string
	reads  int
	frozen bool
}

func (l *leanStateLog) add(e string) {
	l.mu.Lock()
	defer l.mu.Unlock()
	if !l.frozen {
		l.log = append(l.log, e)
	}
}

func (l *leanStateLog) read() {
	l.mu.Lock()
	defer l.mu.Unlock()
	if !l.frozen {
		l.reads++
		l.log = append(l.log, "r0")
	}
}

func (l *leanStateLog) freeze() []string {
	l.mu.Lock()
	defer l.mu.Unlock()
	l.frozen = true
	return slices.Clone(l.log)
}

func (l *leanStateLog) readCount() int {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.reads
}

// leanStateSeq is the source of a Collection[int]: it reads one value at a
// time, counts the read, and after limit reads is cut with the panic that
// stands for a run that never ends.
func leanStateSeq(l *leanStateLog, src leanSource, closing bool) iter.Seq[int] {
	return func(yield func(int) bool) {
		reads := 0
		for i := 0; ; i++ {
			if src.Kind == "list" && i == len(src.ints) {
				return
			}
			if reads == src.Limit {
				panic(leanDivergedValue{})
			}
			reads++
			l.read()
			v := src.Start + src.Step*i
			if src.Kind == "list" {
				v = src.ints[i]
			}
			if !yield(v) {
				if closing {
					l.read()
				}
				return
			}
		}
	}
}

func leanStateSeq2(l *leanStateLog, src leanSource, closing bool) iter.Seq2[int, int] {
	return func(yield func(int, int) bool) {
		reads := 0
		for i := 0; ; i++ {
			if src.Kind == "list" && i == len(src.pairs) {
				return
			}
			if reads == src.Limit {
				panic(leanDivergedValue{})
			}
			reads++
			l.read()
			k, v := i%3, src.Start+src.Step*i
			if src.Kind == "list" {
				k, v = src.pairs[i][0], src.pairs[i][1]
			}
			if !yield(k, v) {
				if closing {
					l.read()
				}
				return
			}
		}
	}
}

// leanStateConsume ranges over seq, breaking after the stop'th value, and
// returns how the run ended.
func leanStateConsume[V any](l *leanStateLog, seq iter.Seq[V], format func(V) string, stop *int) (outcome string) {
	defer func() {
		switch r := recover(); r.(type) {
		case nil:
		case leanDivergedValue:
			outcome = "diverged"
		default:
			outcome = "panicked: " + fmt.Sprint(r)
		}
	}()
	n := 0
	for v := range seq {
		more := stop == nil || n != *stop
		l.add("y:" + format(v) + ":" + map[bool]string{true: "t", false: "f"}[more])
		if !more {
			break
		}
		n++
	}
	return "returned"
}

func leanStatePairs(seq iter.Seq2[int, int]) iter.Seq[[2]int] {
	return func(yield func([2]int) bool) {
		for k, v := range seq {
			if !yield([2]int{k, v}) {
				return
			}
		}
	}
}

// leanStateGo is what Go does in a session: the log of every run, with "|"
// between them, the outcomes joined by commas, and what building the
// collection read.
func leanStateGo(req leanStateRequest) leanRun {
	l := &leanStateLog{}
	var outcomes []string
	var built int
	seqRuns := func(halves [2]iter.Seq[int]) {
		for k, run := range req.Runs {
			if k > 0 {
				l.add("|")
			}
			half := halves[0]
			if !run.Which {
				half = halves[1]
			}
			outcomes = append(outcomes, leanStateConsume(l, half, strconv.Itoa, run.Stop))
		}
	}
	pairRuns := func(halves [2]iter.Seq2[int, int]) {
		for k, run := range req.Runs {
			if k > 0 {
				l.add("|")
			}
			half := halves[0]
			if !run.Which {
				half = halves[1]
			}
			outcomes = append(outcomes, leanStateConsume(l, leanStatePairs(half),
				func(p [2]int) string { return strconv.Itoa(p[0]) + "," + strconv.Itoa(p[1]) }, run.Stop))
		}
	}
	switch {
	case req.Method == "remember" && !req.Keyed:
		c := collect.FromSeq(leanStateSeq(l, req.Source, req.Closing)).Remember()
		built = l.readCount()
		seqRuns([2]iter.Seq[int]{c.Seq(), c.Seq()})
	case req.Method == "remember":
		c := collect.FromSeq2(leanStateSeq2(l, req.Source, req.Closing)).Remember()
		built = l.readCount()
		pairRuns([2]iter.Seq2[int, int]{c.Seq(), c.Seq()})
	case !req.Keyed:
		in, out := collect.FromSeq(leanStateSeq(l, req.Source, req.Closing)).Partition(req.pred.fn())
		built = l.readCount()
		seqRuns([2]iter.Seq[int]{in.Seq(), out.Seq()})
	default:
		sel, match := leanSel(req.Sel), req.pred.fn()
		in, out := collect.FromSeq2(leanStateSeq2(l, req.Source, req.Closing)).
			Partition(func(k, v int) bool { return match(sel(k, v)) })
		built = l.readCount()
		pairRuns([2]iter.Seq2[int, int]{in.Seq(), out.Seq()})
	}
	return leanRun{log: l.freeze(), built: built, outcome: strings.Join(outcomes, ",")}
}

var leanStateMethods = []string{"remember", "partition"}

func leanStateGen(r *rand.Rand, round int) leanStateCase {
	method := leanStateMethods[round%2]
	keyed := (round/2)%2 == 1
	world := "seq"
	if keyed {
		world = "seq2"
	}
	src, tags := leanGenSource(r, world)
	req := leanStateRequest{Fn: "run", World: "state", Method: method, Keyed: keyed, Source: src}
	form := "collection"
	if keyed {
		form = "keyed"
	}
	tags = append(tags, "m:"+method, "m:"+method+":"+form)
	if r.IntN(3) == 0 {
		req.Closing = true
		tags = append(tags, "src:closing")
	}
	if method == "partition" {
		req.pred = leanGenPred(r, 1)
		req.Pred = req.pred.spec()
		if keyed {
			req.Sel = []string{"key", "value", "sum"}[r.IntN(3)]
		}
	}
	length := src.length()
	runs := 1 + r.IntN(5)
	reach := -1 // the farthest value that an earlier run took
	for k := range runs {
		run := leanStateRun{Which: r.IntN(2) == 0}
		switch r.IntN(5) {
		case 0, 1:
			// Takes everything.
			reach = max(reach, length)
		default:
			s := r.IntN(min(length, 6) + 2)
			run.Stop = &s
			if k > 0 && method == "remember" {
				switch {
				case s < reach:
					tags = append(tags, "remember:stop inside the kept values")
				case s == reach:
					tags = append(tags, "remember:stop at the first new value")
				default:
					tags = append(tags, "remember:stop past the kept values")
				}
			}
			reach = max(reach, s+1)
		}
		if k > 0 && method == "partition" && run.Which == req.Runs[k-1].Which {
			tags = append(tags, "partition:same result again")
		} else if k > 0 && method == "partition" {
			tags = append(tags, "partition:the other result")
		}
		req.Runs = append(req.Runs, run)
	}
	switch runs {
	case 1:
		tags = append(tags, "runs:1")
	case 2:
		tags = append(tags, "runs:2")
	default:
		tags = append(tags, "runs:3 or more")
	}
	if req.Runs[0].Stop == nil {
		tags = append(tags, "state:first run takes everything")
	} else {
		tags = append(tags, "state:first run stops")
		if *req.Runs[0].Stop == 0 {
			tags = append(tags, "state:first run stops at the first value")
		}
	}
	return leanStateCase{req, tags}
}

func leanStateFloors() map[string]int {
	return map[string]int{
		"m:remember:collection": 400, "m:remember:keyed": 400, "m:partition:collection": 400,
		"m:partition:keyed": 400, "src:closing": 600, "src:empty": 100, "src:endless": 400,
		"src:cut": 50, "src:long": 200, "runs:1": 200, "runs:2": 400, "runs:3 or more": 800,
		"state:first run takes everything": 600, "state:first run stops": 600,
		"state:first run stops at the first value": 200,
		"remember:stop inside the kept values":     200, "remember:stop at the first new value": 100,
		"remember:stop past the kept values": 100,
		"partition:same result again":        200, "partition:the other result": 200,
	}
}

// leanStateAnswerShapes says which shapes the answer of the Lean model has.
func leanStateAnswerShapes(req leanStateRequest, want leanAnswer) map[string]bool {
	shapes := map[string]bool{}
	var runs [][]string
	cur := []string{}
	for _, e := range want.Events {
		if e == "|" {
			runs = append(runs, cur)
			cur = []string{}
			continue
		}
		cur = append(cur, e)
	}
	runs = append(runs, cur)
	outcomes := strings.Split(want.Outcome, ",")
	reads := func(run []string) int {
		n := 0
		for _, e := range run {
			if strings.HasPrefix(e, "r") {
				n++
			}
		}
		return n
	}
	yields := func(run []string) int { return len(run) - reads(run) }
	for k := 1; k < len(runs); k++ {
		prefix := req.Method + ":"
		if yields(runs[k]) > 0 && reads(runs[k]) == 0 {
			shapes[prefix+"a later run reads nothing"] = true
		}
		if reads(runs[k]) > 0 {
			shapes[prefix+"a later run reads on"] = true
		}
		if outcomes[k] == "diverged" && reads(runs[k]) == 0 && yields(runs[k]) > 0 {
			shapes[prefix+"a later run replays a cut source"] = true
		}
		if outcomes[k] == "diverged" && reads(runs[k]) > 0 && outcomes[k-1] == "diverged" {
			shapes[prefix+"a cut source is read again"] = true
		}
	}
	if req.Closing && req.Method == "remember" {
		for _, run := range runs {
			if len(run) > 0 && strings.HasSuffix(run[len(run)-1], ":f") {
				shapes["remember:a stopped run does not close the source"] = true
			}
		}
	}
	if req.Method == "partition" && len(runs) > 1 && len(runs[0]) > 0 {
		first := runs[0]
		if strings.HasSuffix(first[len(first)-1], ":f") && yields(first) == 1 && reads(first) > 1 {
			shapes["partition:stopped at the first value, all read"] = true
		}
	}
	return shapes
}

func leanStateAnswerFloors() map[string]int {
	return map[string]int{
		"remember:a later run reads nothing": 300, "remember:a later run reads on": 300,
		"remember:a later run replays a cut source": 20, "remember:a stopped run does not close the source": 150,
		"partition:a later run reads nothing": 300, "partition:a later run reads on": 10,
		"partition:a cut source is read again":           20,
		"partition:stopped at the first value, all read": 50,
	}
}

func TestGoAgreesWithLeanState(t *testing.T) {
	r := rand.New(rand.NewPCG(20261215, 1))
	var cases []leanStateCase
	for round := range 8000 {
		cases = append(cases, leanStateGen(r, round))
	}
	requests := make([]leanStateRequest, len(cases))
	seen := map[string]int{}
	for i, c := range cases {
		requests[i] = c.req
		for _, tag := range c.tags {
			seen[tag]++
		}
	}
	for tag, floor := range leanStateFloors() {
		t.Logf("%s: %d (floor %d)", tag, seen[tag], floor)
		if seen[tag] < floor {
			t.Errorf("the generator made %d cases of %q, want at least %d", seen[tag], tag, floor)
		}
	}

	answers := leanAsk(t, requests)

	disagree := 0
	outcomes := map[string]int{}
	answerShapes := map[string]int{}
	for i, want := range answers {
		req := requests[i]
		for _, o := range strings.Split(want.Outcome, ",") {
			outcomes[o]++
		}
		for shape, is := range leanStateAnswerShapes(req, want) {
			if is {
				answerShapes[shape]++
			}
		}
		got := leanStateGo(req)
		if got.outcome == want.Outcome && got.built == want.Built && slices.Equal(got.log, want.Events) {
			continue
		}
		if disagree++; disagree <= 5 {
			line, err := json.Marshal(req)
			if err != nil {
				t.Fatal(err)
			}
			t.Errorf("Go and Lean disagree on %s\n  go:   %s, built %d: %s\n  lean: %s, built %d: %s",
				line, got.outcome, got.built, strings.Join(got.log, " "),
				want.Outcome, want.Built, strings.Join(want.Events, " "))
		}
	}
	if disagree > 0 {
		t.Errorf("Go and Lean disagree on %d of %d runs", disagree, len(answers))
	}
	t.Logf("%d sessions, runs by outcome %v", len(answers), outcomes)
	for shape, floor := range leanStateAnswerFloors() {
		t.Logf("answer %s: %d (floor %d)", shape, answerShapes[shape], floor)
		if answerShapes[shape] < floor {
			t.Errorf("the Lean model gave %d sessions of %q, want at least %d", answerShapes[shape], shape, floor)
		}
	}
	for outcome, floor := range map[string]int{"returned": 5000, "diverged": 1000} {
		if outcomes[outcome] < floor {
			t.Errorf("the Lean model gave %d runs that %s, want at least %d", outcomes[outcome], outcome, floor)
		}
	}
	if outcomes["panicked"] > 0 {
		t.Errorf("the Lean model says %d runs panic", outcomes["panicked"])
	}
}
