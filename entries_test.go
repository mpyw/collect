package collect_test

import (
	"errors"
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_Entries() {
	for e := range collect.Of("a", "b").Entries().Seq() {
		fmt.Println(e.Key, e.Value)
	}
	// Output:
	// 0 a
	// 1 b
}

// Entries keeps the order and every repeated key, which ToMap does not.
func ExampleKeyedCollection_Entries() {
	c := collect.Of("apple", "avocado", "banana").KeyBy(func(s string) string { return s[:1] })

	fmt.Println(c.Entries().All())
	fmt.Println(c.ToMap())
	// Output:
	// [{a apple} {a avocado} {b banana}]
	// map[a:avocado b:banana]
}

// The entries are a Collection, so every method applies, Keyed and
// Entries again included.
func TestEntriesNest(t *testing.T) {
	deep := collect.Of("a", "b").Keyed().Entries().Keyed().Entries()
	got := deep.Map(func(e collect.Entry[int, collect.Entry[int, string]]) string { return e.Value.Value }).All()
	assertEqual(t, got, []string{"a", "b"})
}

func TestEntriesStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().Entries().Seq())
	assertStopsEarly(t, endlessSource().Keyed().Entries().Seq())
}

func ExampleTryKeyedCollection_Entries() {
	entries, err := collect.FromEntries(collect.Of(collect.E("web", 3), collect.E("web", 4))).Try().Entries().All()
	fmt.Println(entries, err)
	// Output: [{web 3} {web 4}] <nil>
}

func TestTryEntries(t *testing.T) {
	assertResults(t, tryKeyedSource(5, errors.New("boom")).Entries().Seq2(), "{0 5}", "error: boom")
	assertStopsEarly2(t, endlessSource().Keyed().Try().Entries().Seq2())
}
