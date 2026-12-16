package collect_test

import (
	"cmp"
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's sort with a callback. Equal values keep their order.
func ExampleCollection_SortFunc() {
	byLength := func(a, b string) int { return cmp.Compare(len(a), len(b)) }

	fmt.Println(collect.Of("ccc", "a", "bb", "d").SortFunc(byLength).All())
	// Output: [a d bb ccc]
}

func ExampleKeyedCollection_SortFunc() {
	byValue := func(_ int, a string, _ int, b string) int { return cmp.Compare(a, b) }
	c := collect.Of("b", "a").Keyed().SortFunc(byValue)

	fmt.Println(c.Keys().All(), c.Values().All())
	// Output: [1 0] [a b]
}

func TestSortFuncStopsEarly(t *testing.T) {
	assertStopsEarly(t, collect.Range(1, 9).SortFunc(cmp.Compare[int]).Seq())
	assertStopsEarly2(t, collect.Range(1, 9).Keyed().SortFunc(func(a, _, b, _ int) int { return cmp.Compare(a, b) }).Seq())
}

// slices.SortFunc is stable up to 12 values, so the test needs more.
func TestSortFuncIsStable(t *testing.T) {
	var values []int
	for i := range 40 {
		values = append(values, (i*7)%5*100+i)
	}
	byHundreds := func(a, b int) int { return cmp.Compare(a/100, b/100) }
	got := collect.Of(values...).SortFunc(byHundreds).All()
	for i := 1; i < len(got); i++ {
		if got[i-1]/100 == got[i]/100 && got[i-1] > got[i] {
			t.Fatalf("SortFunc is not stable: %v", got)
		}
	}
}
