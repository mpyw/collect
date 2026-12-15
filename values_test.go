package collect_test

import (
	"errors"
	"fmt"
	"slices"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleKeyedCollection_Values() {
	c := collect.FromSeq2(slices.All([]string{"a", "b"})).
		Filter(func(i int, _ string) bool { return i > 0 })

	fmt.Println(c.Values().All())
	// Output: [b]
}

func TestValuesStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().Keyed().Values().Seq())
}

func ExampleTryKeyedCollection_Values() {
	replicas, err := collect.FromEntries(collect.Of(collect.E("web", 3), collect.E("db", 1))).Try().Values().All()
	fmt.Println(replicas, err)
	// Output: [3 1] <nil>
}

func TestTryValues(t *testing.T) {
	assertResults(t, tryKeyedSource(5, errors.New("boom"), 7).Values().Seq2(), "5", "error: boom", "7")
	assertStopsEarly2(t, endlessSource().Keyed().Try().Values().Seq2())
}
