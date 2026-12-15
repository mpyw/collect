package collect_test

import (
	"errors"
	"fmt"
	"math"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_Take() {
	c := collect.Range(0, 5)

	fmt.Println(c.Take(3).All())
	fmt.Println(c.Take(-2).All()) // The last 2, as in Laravel.
	// Output:
	// [0 1 2]
	// [4 5]
}

func ExampleKeyedCollection_Take() {
	c := collect.Of("a", "b", "c").Keyed()

	fmt.Println(c.Take(2).Keys().All(), c.Take(-1).Keys().All())
	// Output: [0 1] [2]
}

func TestTake(t *testing.T) {
	c := collect.Of(1, 2, 3)
	for _, tt := range []struct {
		n    int
		want []int
	}{
		{-5, []int{1, 2, 3}},
		{0, nil},
		{5, []int{1, 2, 3}},
	} {
		assertEqual(t, c.Take(tt.n).All(), tt.want)
		assertEqual(t, c.Keyed().Take(tt.n).Values().All(), tt.want)
	}
	assertEqual(t, collect.Of[int]().Take(-2).All(), nil)
}

// Take reads no value past the nth, so it ends an endless source.
func TestTakeReadsNoMore(t *testing.T) {
	for _, n := range []int{0, 3} {
		seq, read := countedSource()
		collect.FromSeq(seq).Take(n).All()
		if *read != n {
			t.Errorf("Take(%d) read %d values", n, *read)
		}
		seq, read = countedSource()
		collect.FromSeq(seq).Keyed().Take(n).ToMap()
		if *read != n {
			t.Errorf("Keyed().Take(%d) read %d values", n, *read)
		}
	}
}

func TestTakeStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().Take(100).Seq())
	assertStopsEarly2(t, endlessSource().Keyed().Take(100).Seq())
	assertStopsEarly(t, collect.Range(1, 9).Take(-5).Seq())
	assertStopsEarly2(t, collect.Range(1, 9).Keyed().Take(-5).Seq())
}

// math.MinInt, whose negation overflows, takes every value.
func TestTakeMinInt(t *testing.T) {
	assertEqual(t, collect.Of(1, 2).Take(math.MinInt).All(), []int{1, 2})
	assertEqual(t, collect.Of(1, 2).Keyed().Take(math.MinInt).Values().All(), []int{1, 2})
}

// Take(1) reads no result past the first, so the value that fails is not
// read.
func ExampleTryCollection_Take() {
	first, err := collect.Of("1", "x", "3").Try().Map(strconv.Atoi).Take(1).All()
	fmt.Println(first, err)
	// Output: [1] <nil>
}

func ExampleTryKeyedCollection_Take() {
	first, err := collect.FromEntries(collect.Of(collect.E("a", 1), collect.E("b", 2))).Try().Take(1).ToMap()
	fmt.Println(first, err)
	// Output: map[a:1] <nil>
}

// Take counts the results, values and errors alike.
func TestTryTake(t *testing.T) {
	boom := errors.New("boom")
	assertResults(t, trySource(1, boom, 3).Take(2).Seq2(), "1", "error: boom")
	assertResults(t, trySource(1, boom, 3).Take(0).Seq2())
	assertResults(t, trySource(1, boom, 3).Take(-2).Seq2(), "error: boom", "3")
	assertResults(t, tryKeyedSource(1, boom, 3).Take(-1).Entries().Seq2(), "{2 3}")
	assertStopsEarly2(t, endlessSource().Try().Take(5).Seq2())
	assertStopsEarly2(t, trySource(1, 2, 3, 4).Take(-4).Seq2())
	assertStopsEarly2(t, endlessSource().Keyed().Try().Take(5).Entries().Seq2())
}
