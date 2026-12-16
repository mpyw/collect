package collect_test

import (
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's examples of sort and sortBy.
func ExampleCollection_SortBy() {
	fmt.Println(collect.Of(5, 3, 1, 2, 4).SortBy(collect.Identity).All())

	type product struct {
		Name  string
		Price int
	}
	products := collect.Of(product{"Desk", 200}, product{"Chair", 100}, product{"Bookcase", 150})
	fmt.Println(products.SortBy(func(p product) int { return p.Price }).All())
	// Output:
	// [1 2 3 4 5]
	// [{Chair 100} {Bookcase 150} {Desk 200}]
}

func ExampleKeyedCollection_SortBy() {
	c := collect.Of(3, 1, 2).Keyed().SortBy(func(_, n int) int { return n })

	fmt.Println(c.Keys().All())
	// Output: [1 2 0]
}

func TestSortByIsStable(t *testing.T) {
	age := func(u userRow) int { return u.Age }
	users := collect.Of(userRow{"Alice", 31}, userRow{"Bob", 19}, userRow{"Carol", 31}).SortBy(age)
	assertEqual(t, users.Map(func(u userRow) string { return u.Name }).All(), []string{"Bob", "Alice", "Carol"})
}

func TestSortByStopsEarly(t *testing.T) {
	assertStopsEarly(t, collect.Range(9, 1).SortBy(collect.Identity).Seq())
	assertStopsEarly2(t, collect.Range(9, 1).Keyed().SortBy(collect.Value).Seq())
}

// Laravel's sortBy computes each key once, in order, and so does SortBy.
func TestSortByCallsOnceInOrder(t *testing.T) {
	var calls []int
	key := func(v int) int {
		calls = append(calls, v)
		return -v
	}
	assertEqual(t, collect.Of(3, 1, 4, 1, 5).SortBy(key).All(), []int{5, 4, 3, 1, 1})
	assertEqual(t, calls, []int{3, 1, 4, 1, 5})

	calls = nil
	keyed := collect.Of(3, 1, 4).Keyed().SortBy(func(k, v int) int { return key(v) })
	assertPairs(t, keyed, []int{2, 0, 1}, []int{4, 3, 1})
	assertEqual(t, calls, []int{3, 1, 4})
}
