package collect_test

import (
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's example of whereNotBetween.
func ExampleCollection_WhereNotBetweenBy() {
	products := collect.Of(
		productRow{"Desk", 200},
		productRow{"Chair", 80},
		productRow{"Bookcase", 150},
		productRow{"Pencil", 30},
		productRow{"Door", 100},
	)
	price := func(p productRow) int { return p.Price }

	fmt.Println(products.WhereNotBetweenBy(price, 100, 200).All())
	// Output: [{Chair 80} {Pencil 30}]
}

func TestWhereNotBetweenByStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().WhereNotBetweenBy(collect.Identity, -2, -1).Seq())
}

func ExampleKeyedCollection_WhereNotBetweenBy() {
	c := collect.FromMap(map[string]int{"desk": 200, "chair": 80, "door": 100})

	fmt.Println(c.WhereNotBetweenBy(func(_ string, price int) int { return price }, 100, 200).ToMap())
	// Output: map[chair:80]
}

func TestKeyedWhereNotBetweenByStopsEarly(t *testing.T) {
	assertStopsEarly2(t, endlessSource().Keyed().WhereNotBetweenBy(func(k, _ int) int { return k }, -2, -1).Seq())
}
