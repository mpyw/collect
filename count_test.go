package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_Count() {
	fmt.Println(collect.Of(1, 2, 3, 4).Count())
	// Output: 4
}

// A key that comes more than once is counted each time.
func ExampleKeyedCollection_Count() {
	c := collect.Of("apple", "avocado").KeyBy(func(s string) string { return s[:1] })

	fmt.Println(c.Count(), len(c.ToMap()))
	// Output: 2 1
}

func ExampleTryCollection_Count() {
	n, err := collect.Of("1", "2", "3").Try().Map(strconv.Atoi).Count()
	fmt.Println(n, err)
	// Output: 3 <nil>
}

func ExampleTryKeyedCollection_Count() {
	n, err := collect.FromEntries(collect.Of(collect.E("web", 3), collect.E("db", 1))).Try().Count()
	fmt.Println(n, err)
	// Output: 2 <nil>
}

// Count stops at the first error, and returns it with 0.
func TestTryCount(t *testing.T) {
	boom := errors.New("boom")
	if n, err := trySource(1, boom, 3).Count(); n != 0 || !errors.Is(err, boom) {
		t.Errorf("got %d, %v, want 0, boom", n, err)
	}
	if n, err := tryKeyedSource(1, boom).Count(); n != 0 || !errors.Is(err, boom) {
		t.Errorf("got %d, %v, want 0, boom", n, err)
	}
}
