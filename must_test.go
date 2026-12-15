package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleTryCollection_Must() {
	numbers := collect.Of("1", "2").Try().Map(strconv.Atoi).Must()
	fmt.Println(numbers.All())
	// Output: [1 2]
}

func ExampleTryKeyedCollection_Must() {
	ports := collect.FromEntries(collect.Of(collect.E("http", "80"))).Try().
		Map(func(_, s string) (int, error) { return strconv.Atoi(s) }).
		Must()
	fmt.Println(ports.ToMap())
	// Output: map[http:80]
}

// Must panics with the error when it reads one, and not before.
func TestTryMust(t *testing.T) {
	boom := errors.New("boom")
	c := trySource(1, boom).Must()
	if v, ok := c.First(); v != 1 || !ok {
		t.Errorf("got %d, %t, want 1, true", v, ok)
	}
	mustPanicsWith(t, boom, func() { c.All() })
	mustPanicsWith(t, boom, func() { tryKeyedSource(boom).Must().ToMap() })
	assertStopsEarly(t, endlessSource().Try().Must().Seq())
	assertStopsEarly2(t, endlessSource().Keyed().Try().Must().Seq())
}

func mustPanicsWith(t *testing.T, want error, f func()) {
	t.Helper()
	defer func() {
		err, _ := recover().(error)
		if !errors.Is(err, want) {
			t.Errorf("got a panic with %v, want %v", err, want)
		}
	}()
	f()
}
