package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_All() {
	fmt.Println(collect.Of(1, 2, 3).All())
	// Output: [1 2 3]
}

func TestAllOfNothing(t *testing.T) {
	assertEqual(t, collect.Of[int]().All(), nil)
}

func ExampleTryCollection_All() {
	numbers, err := collect.Of("1", "2").Try().Map(strconv.Atoi).All()
	fmt.Println(numbers, err)
	// Output: [1 2] <nil>
}

// All stops at the first error, and returns no values with it.
func TestTryAll(t *testing.T) {
	boom := errors.New("boom")
	if got, err := trySource(1, boom, 3).All(); got != nil || !errors.Is(err, boom) {
		t.Errorf("got %v, %v, want nil, boom", got, err)
	}
	if got, err := (collect.TryCollection[int]{}).All(); got != nil || err != nil {
		t.Errorf("got %v, %v, want nil, nil", got, err)
	}
}
