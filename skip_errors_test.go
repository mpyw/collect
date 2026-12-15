package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleTryCollection_SkipErrors() {
	numbers := collect.Of("1", "x", "3").Try().Map(strconv.Atoi).SkipErrors()
	fmt.Println(numbers.All())
	// Output: [1 3]
}

func ExampleTryKeyedCollection_SkipErrors() {
	ports := collect.FromEntries(collect.Of(collect.E("http", "80"), collect.E("bad", "x"))).Try().
		Map(func(_, s string) (int, error) { return strconv.Atoi(s) }).
		SkipErrors()
	fmt.Println(ports.ToMap())
	// Output: map[http:80]
}

func TestTrySkipErrors(t *testing.T) {
	assertPairs(t, tryKeyedSource(1, errors.New("boom"), 3).SkipErrors(), []int{0, 2}, []int{1, 3})
	assertStopsEarly(t, endlessSource().Try().SkipErrors().Seq())
	assertStopsEarly2(t, endlessSource().Keyed().Try().SkipErrors().Seq())
}
