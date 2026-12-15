package collect_test

import (
	"errors"
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's example of takeWhile.
func ExampleCollection_TakeWhile() {
	fmt.Println(collect.Of(1, 2, 3, 4).TakeWhile(func(n int) bool { return n < 3 }).All())
	// Output: [1 2]
}

func ExampleKeyedCollection_TakeWhile() {
	fmt.Println(collect.Of("a", "b", "c").Keyed().TakeWhile(func(i int, _ string) bool { return i < 1 }).Values().All())
	// Output: [a]
}

func TestTakeWhileStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().TakeWhile(func(int) bool { return true }).Seq())
	assertStopsEarly2(t, endlessSource().Keyed().TakeWhile(func(int, int) bool { return true }).Seq())
}

func ExampleTryCollection_TakeWhile() {
	ready := map[string]bool{"a": true, "b": true, "c": false, "d": true}
	rollout, err := collect.Of("a", "b", "c", "d").Try().
		TakeWhile(func(name string) (bool, error) { return ready[name], nil }).
		All()
	fmt.Println(rollout, err)
	// Output: [a b] <nil>
}

func ExampleTryKeyedCollection_TakeWhile() {
	healthy, err := collect.FromEntries(collect.Of(collect.E("a", 200), collect.E("b", 503), collect.E("c", 200))).Try().
		TakeWhile(func(_ string, status int) (bool, error) { return status == 200, nil }).
		ToMap()
	fmt.Println(healthy, err)
	// Output: map[a:200] <nil>
}

// An error from before stays in its place and the values go on. An error of
// match ends the collection.
func TestTryTakeWhile(t *testing.T) {
	boom := errors.New("boom")
	small := func(n int) (bool, error) {
		if n == 5 {
			return false, errors.New("five")
		}
		return n < 4, nil
	}
	assertResults(t, trySource(1, boom, 2, 4, 1).TakeWhile(small).Seq2(), "1", "error: boom", "2")
	assertResults(t, trySource(1, 5, 2).TakeWhile(small).Seq2(), "1", "error: five")
	assertResults(t, tryKeyedSource(1, boom, 5, 2).TakeWhile(func(_, n int) (bool, error) { return small(n) }).Entries().Seq2(),
		"{0 1}", "error: boom", "error: five")
	errs := collect.TryFromSeq(func(yield func(int, error) bool) {
		for yield(0, boom) {
		}
	})
	assertStopsEarly2(t, errs.TakeWhile(small).Seq2())
	assertStopsEarly2(t, endlessSource().Try().TakeWhile(func(int) (bool, error) { return true, nil }).Seq2())
	assertStopsEarly2(t, endlessSource().Keyed().Try().TakeWhile(func(int, int) (bool, error) { return true, nil }).Entries().Seq2())
}
