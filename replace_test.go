package collect_test

import (
	"fmt"
	"math"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's example of replace.
func ExampleKeyedCollection_Replace() {
	c := collect.Of("Taylor", "Abigail", "James").Keyed().
		Replace(keyedOf([]int{1, 3}, []string{"Victoria", "Finn"}))

	fmt.Println(c.Values().All())
	// Output: [Taylor Victoria James Finn]
}

// A key of other that comes twice counts once, with its last value.
func TestReplaceRepeatedKey(t *testing.T) {
	got := collect.Of("Taylor").Keyed().Replace(keyedOf([]int{5, 5}, []string{"x", "y"}))
	assertPairs(t, got, []int{0, 5}, []string{"Taylor", "y"})
}

// Every pair with a key of other gets its value, not only the first.
func TestReplaceRepeatedOwnKey(t *testing.T) {
	got := keyedOf([]int{1, 1, 2}, []string{"a", "b", "c"}).Replace(keyedOf([]int{1}, []string{"x"}))
	assertPairs(t, got, []int{1, 1, 2}, []string{"x", "x", "c"})
}

// A NaN key of other never equals a key, so each comes after the pairs with
// its own value.
func TestReplaceNaNKey(t *testing.T) {
	nan := math.NaN()
	got := keyedOf([]float64{1}, []string{"a"}).Replace(keyedOf([]float64{nan, nan}, []string{"x", "y"}))
	assertEqual(t, got.Values().All(), []string{"a", "x", "y"})
}

func TestReplaceStopsEarly(t *testing.T) {
	assertStopsEarly2(t, endlessSource().Keyed().Replace(collect.Of(1).Keyed()).Seq())
	assertStopsEarly2(t, collect.Of(1).Keyed().Replace(collect.Range(1, 9).Keyed()).Seq())
}
