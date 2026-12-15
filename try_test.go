package collect_test

import (
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_Try() {
	numbers, err := collect.Of("1", "2", "3").Try().
		Map(strconv.Atoi).
		All()
	fmt.Println(numbers, err)

	_, err = collect.Of("1", "x", "3").Try().
		Map(strconv.Atoi).
		All()
	fmt.Println(err)
	// Output:
	// [1 2 3] <nil>
	// strconv.Atoi: parsing "x": invalid syntax
}

func ExampleKeyedCollection_Try() {
	ports, err := collect.FromEntries(collect.Of(collect.E("http", "80"), collect.E("https", "443"))).Try().
		Map(func(_, port string) (int, error) { return strconv.Atoi(port) }).
		ToMap()
	fmt.Println(ports, err)
	// Output: map[http:80 https:443] <nil>
}

func TestTryStopsEarly(t *testing.T) {
	assertStopsEarly2(t, endlessSource().Try().Seq2())
	assertStopsEarly2(t, endlessSource().Keyed().Try().Entries().Seq2())
}
