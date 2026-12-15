package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_Skip() {
	fmt.Println(collect.Range(1, 10).Skip(4).All())
	// Output: [5 6 7 8 9 10]
}

func ExampleKeyedCollection_Skip() {
	fmt.Println(collect.Of("a", "b", "c").Keyed().Skip(2).Keys().All())
	// Output: [2]
}

func TestSkip(t *testing.T) {
	c := collect.Of(1, 2, 3)
	for _, n := range []int{-1, 0} {
		assertEqual(t, c.Skip(n).All(), []int{1, 2, 3})
		assertEqual(t, c.Keyed().Skip(n).Values().All(), []int{1, 2, 3})
	}
	assertEqual(t, c.Skip(5).All(), nil)
}

func TestSkipStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().Skip(1).Seq())
	assertStopsEarly2(t, endlessSource().Keyed().Skip(1).Seq())
}

func ExampleTryCollection_Skip() {
	rest, err := collect.Of("1", "2", "3").Try().Map(strconv.Atoi).Skip(1).All()
	fmt.Println(rest, err)
	// Output: [2 3] <nil>
}

func ExampleTryKeyedCollection_Skip() {
	rest, err := collect.FromEntries(collect.Of(collect.E("a", 1), collect.E("b", 2))).Try().Skip(1).ToMap()
	fmt.Println(rest, err)
	// Output: map[b:2] <nil>
}

// Skip counts the results, values and errors alike.
func TestTrySkip(t *testing.T) {
	boom := errors.New("boom")
	assertResults(t, trySource(1, boom, 3).Skip(1).Seq2(), "error: boom", "3")
	assertResults(t, trySource(1, boom).Skip(-1).Seq2(), "1", "error: boom")
	assertResults(t, tryKeyedSource(1, boom, 3).Skip(2).Entries().Seq2(), "{2 3}")
	assertStopsEarly2(t, endlessSource().Try().Skip(1).Seq2())
	assertStopsEarly2(t, endlessSource().Keyed().Try().Skip(1).Entries().Seq2())
}
