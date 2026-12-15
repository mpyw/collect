package collect_test

import (
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

// A key that comes more than once keeps its last value.
func ExampleKeyedCollection_ToMap() {
	byInitial := collect.Of("apple", "avocado", "banana").
		KeyBy(func(s string) string { return s[:1] }).
		ToMap()

	fmt.Println(byInitial)
	// Output: map[a:avocado b:banana]
}

func TestToMapOfNothing(t *testing.T) {
	if m := collect.Of[int]().Keyed().ToMap(); m == nil || len(m) != 0 {
		t.Errorf("ToMap() = %#v, want an empty map", m)
	}
}

func ExampleTryKeyedCollection_ToMap() {
	m, err := collect.FromEntries(collect.Of(collect.E("web", "3"), collect.E("db", "x"))).Try().
		Map(func(_, s string) (int, error) { return strconv.Atoi(s) }).
		ToMap()
	fmt.Println(m, err)
	// Output: map[] strconv.Atoi: parsing "x": invalid syntax
}

func TestTryToMap(t *testing.T) {
	m, err := tryKeyedSource(5, 6).ToMap()
	if fmt.Sprint(m) != "map[0:5 1:6]" || err != nil {
		t.Errorf("got %v, %v, want map[0:5 1:6], nil", m, err)
	}
}
