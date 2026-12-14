package collect_test

import (
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's example of whereNotIn.
func ExampleCollection_WhereNotInBy() {
	products := collect.Of(
		productRow{"Desk", 200},
		productRow{"Chair", 100},
		productRow{"Bookcase", 150},
		productRow{"Door", 100},
	)
	price := func(p productRow) int { return p.Price }

	fmt.Println(products.WhereNotInBy(price, 150, 200).All())
	// Output: [{Chair 100} {Door 100}]
}

func TestWhereNotInByStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().WhereNotInBy(collect.Identity, 2).Seq())
}

func ExampleKeyedCollection_WhereNotInBy() {
	c := collect.FromMap(map[string]int{"desk": 200, "chair": 100, "door": 150})

	fmt.Println(c.WhereNotInBy(func(_ string, price int) int { return price }, 100, 200).ToMap())
	// Output: map[door:150]
}

func TestKeyedWhereNotInByStopsEarly(t *testing.T) {
	assertStopsEarly2(t, endlessSource().Keyed().WhereNotInBy(func(k, _ int) int { return k }, -1).Seq())
}
