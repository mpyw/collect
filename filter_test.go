package collect_test

import (
	"errors"
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_Filter() {
	big := collect.Of(1, 2, 3, 4).
		Filter(func(n int) bool { return n > 2 }).
		All()

	fmt.Println(big)
	// Output: [3 4]
}

// Filter keeps the keys, and Values drops them: Laravel's filter and
// values, made explicit.
func ExampleKeyedCollection_Filter() {
	odd := collect.Of(10, 11, 12, 13).Keyed().
		Filter(func(_, n int) bool { return n%2 == 1 })

	fmt.Println(odd.Keys().All(), odd.Values().All())
	// Output: [1 3] [11 13]
}

func TestFilterStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().Filter(func(int) bool { return true }).Seq())
	assertStopsEarly2(t, endlessSource().Keyed().Filter(func(int, int) bool { return true }).Seq())
}

func ExampleTryCollection_Filter() {
	exists := map[string]bool{"web": true}
	lookup := func(name string) (bool, error) {
		if name == "" {
			return false, errors.New("empty name")
		}
		return exists[name], nil
	}

	live, err := collect.Of("web", "old").Try().Filter(lookup).All()
	fmt.Println(live, err)
	_, err = collect.Of("web", "").Try().Filter(lookup).All()
	fmt.Println(err)
	// Output:
	// [web] <nil>
	// empty name
}

func ExampleTryKeyedCollection_Filter() {
	ready, err := collect.FromEntries(collect.Of(collect.E("web", 3), collect.E("worker", 0))).Try().
		Filter(func(_ string, replicas int) (bool, error) { return replicas > 0, nil }).
		ToMap()
	fmt.Println(ready, err)
	// Output: map[web:3] <nil>
}

func TestTryFilter(t *testing.T) {
	boom := errors.New("boom")
	keep := func(n int) (bool, error) {
		if n == 3 {
			return true, errors.New("three")
		}
		return n%2 == 0, nil
	}
	assertResults(t, trySource(1, 2, boom, 3, 4).Filter(keep).Seq2(), "2", "error: boom", "error: three", "4")
	for v, err := range trySource(3).Filter(keep).Seq2() {
		if err == nil || v != 0 {
			t.Errorf("got %d, %v, want the zero value with an error", v, err)
		}
	}
	assertResults(t, tryKeyedSource(1, 2, boom, 3).Filter(func(_, n int) (bool, error) { return keep(n) }).Entries().Seq2(),
		"{1 2}", "error: boom", "error: three")
	assertStopsEarly2(t, endlessSource().Try().Filter(func(int) (bool, error) { return true, nil }).Seq2())
	assertStopsEarly2(t, endlessSource().Keyed().Try().Filter(func(int, int) (bool, error) { return true, nil }).Entries().Seq2())
}
