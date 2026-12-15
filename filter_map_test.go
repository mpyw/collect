package collect_test

import (
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_FilterMap() {
	numbers := collect.Of("1", "x", "3").
		FilterMap(func(s string) (int, bool) {
			n, err := strconv.Atoi(s)
			return n, err == nil
		}).
		All()

	fmt.Println(numbers)
	// Output: [1 3]
}

// FilterMap keeps the key of each pair it keeps.
func ExampleKeyedCollection_FilterMap() {
	ports := collect.FromEntries(collect.Of(
		collect.E("http", "80"),
		collect.E("bad", "eighty"),
		collect.E("https", "443"),
	)).
		FilterMap(func(_, s string) (int, bool) {
			n, err := strconv.Atoi(s)
			return n, err == nil
		})

	fmt.Println(ports.Keys().All(), ports.Values().All())
	// Output: [http https] [80 443]
}

func TestFilterMapStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().FilterMap(func(n int) (int, bool) { return n, true }).Seq())
	assertStopsEarly2(t, endlessSource().Keyed().FilterMap(func(_, n int) (int, bool) { return n, true }).Seq())
}

func TestFilterMapDropsTheValuesItRejects(t *testing.T) {
	got := collect.Of(1, 2, 3, 4).
		FilterMap(func(n int) (string, bool) { return strconv.Itoa(n * 10), n%2 == 0 }).
		All()
	if fmt.Sprint(got) != "[20 40]" {
		t.Errorf("got %v, want [20 40]", got)
	}

	if got := collect.Of(1, 2).FilterMap(func(int) (int, bool) { return 0, false }).All(); len(got) != 0 {
		t.Errorf("got %v, want none", got)
	}
	if got := collect.Of[int]().FilterMap(func(n int) (int, bool) { return n, true }).All(); len(got) != 0 {
		t.Errorf("got %v, want none", got)
	}
}
