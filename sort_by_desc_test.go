package collect_test

import (
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's sortDesc and sortByDesc.
func ExampleCollection_SortByDesc() {
	fmt.Println(collect.Of(5, 3, 1, 2, 4).SortByDesc(collect.Identity).All())
	// Output: [5 4 3 2 1]
}

func ExampleKeyedCollection_SortByDesc() {
	c := collect.Of(3, 1, 2).Keyed().SortByDesc(func(_, n int) int { return n })

	fmt.Println(c.Keys().All())
	// Output: [0 2 1]
}

func TestSortByDescStopsEarly(t *testing.T) {
	assertStopsEarly(t, collect.Range(1, 9).SortByDesc(collect.Identity).Seq())
	assertStopsEarly2(t, collect.Range(1, 9).Keyed().SortByDesc(collect.Value).Seq())
}

func TestSortByDescCallsOnceInOrder(t *testing.T) {
	var calls []int
	key := func(v int) int {
		calls = append(calls, v)
		return v
	}
	assertEqual(t, collect.Of(3, 1, 4, 1, 5).SortByDesc(key).All(), []int{5, 4, 3, 1, 1})
	assertEqual(t, calls, []int{3, 1, 4, 1, 5})

	calls = nil
	keyed := collect.Of(3, 1, 4).Keyed().SortByDesc(func(k, v int) int { return key(v) })
	assertPairs(t, keyed, []int{2, 0, 1}, []int{4, 3, 1})
	assertEqual(t, calls, []int{3, 1, 4})
}
