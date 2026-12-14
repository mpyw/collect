package collect_test

import (
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's example of only.
func ExampleKeyedCollection_Only() {
	c := keyedOf([]string{"product_id", "name", "price", "discount"}, []any{1, "Desk", 100, false})

	fmt.Println(c.Only("product_id", "name").ToMap())
	// Output: map[name:Desk product_id:1]
}

// Only stops once it has each key, so it ends an endless source, and skips
// a key that comes again.
func TestOnly(t *testing.T) {
	assertPairs(t, collect.Of(1).Keyed().Only(), nil, nil)
	assertEqual(t, endlessSource().Keyed().Only(4, 2).Keys().All(), []int{2, 4})
	assertEqual(t, keyedOf([]int{1, 1}, []int{5, 6}).Only(1).Values().All(), []int{5})
}

func TestOnlyStopsEarly(t *testing.T) {
	assertStopsEarly2(t, endlessSource().Keyed().Only(1, 2, 3, 4).Seq())
}

// The keys are copied when Only is called, as Except copies them.
func TestOnlyCopiesKeys(t *testing.T) {
	keys := []string{"a"}
	c := keyedOf([]string{"a", "b"}, []int{1, 2}).Only(keys...)
	keys[0] = "b"
	assertEqual(t, c.Keys().All(), []string{"a"})
}
