package collect_test

import (
	"errors"
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// A key that comes more than once is there each time.
func ExampleKeyedCollection_Keys() {
	keys := collect.Of("apple", "avocado", "banana").
		KeyBy(func(s string) string { return s[:1] }).
		Keys().
		All()

	fmt.Println(keys)
	// Output: [a a b]
}

func TestKeysStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().Keyed().Keys().Seq())
}

func ExampleTryKeyedCollection_Keys() {
	names, err := collect.FromEntries(collect.Of(collect.E("web", 3), collect.E("db", 1))).Try().Keys().All()
	fmt.Println(names, err)
	// Output: [web db] <nil>
}

func TestTryKeys(t *testing.T) {
	assertResults(t, tryKeyedSource(5, errors.New("boom"), 7).Keys().Seq2(), "0", "error: boom", "2")
	assertStopsEarly2(t, endlessSource().Keyed().Try().Keys().Seq2())
}
