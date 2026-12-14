package collect_test

import (
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// keyedOf returns a keyed collection of the keys and values, in order.
//
//declscope:shared // the tests of the methods of KeyedCollection
func keyedOf[K comparable, V any](keys []K, values []V) collect.KeyedCollection[K, V] {
	return collect.MustCombine(collect.FromSlice(keys), collect.FromSlice(values))
}

func ExampleCollection_Keyed() {
	for k, v := range collect.Of("a", "b", "c").Keyed().Seq() {
		fmt.Println(k, v)
	}
	// Output:
	// 0 a
	// 1 b
	// 2 c
}

func TestKeyedStopsEarly(t *testing.T) {
	assertStopsEarly2(t, endlessSource().Keyed().Seq())
}
