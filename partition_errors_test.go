package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleTryCollection_PartitionErrors() {
	numbers, errs := collect.Of("1", "x", "3", "y").Try().Map(strconv.Atoi).PartitionErrors()
	fmt.Println(numbers.All())
	fmt.Println(errs.Count())
	// Output:
	// [1 3]
	// 2
}

func ExampleTryKeyedCollection_PartitionErrors() {
	ports, errs := collect.FromEntries(collect.Of(collect.E("http", "80"), collect.E("bad", "x"))).Try().
		Map(func(_, s string) (int, error) { return strconv.Atoi(s) }).
		PartitionErrors()
	fmt.Println(ports.ToMap())
	fmt.Println(errs.All())
	// Output:
	// map[http:80]
	// [strconv.Atoi: parsing "x": invalid syntax]
}

// PartitionErrors reads the collection once, so a source that can be read
// once fills both results.
func TestTryPartitionErrorsReadsOnce(t *testing.T) {
	boom := errors.New("boom")
	reads := 0
	source := collect.TryFromSeq(func(yield func(int, error) bool) {
		reads++
		_ = yield(1, nil) && yield(0, boom) && yield(3, nil)
	})
	values, errs := source.PartitionErrors()
	assertEqual(t, errs.All(), []error{boom})
	assertEqual(t, values.All(), []int{1, 3})
	assertEqual(t, values.All(), []int{1, 3})
	if reads != 1 {
		t.Errorf("the source was read %d times, want 1", reads)
	}
	pairs, kerrs := tryKeyedSource(1, boom, 3).PartitionErrors()
	assertPairs(t, pairs, []int{0, 2}, []int{1, 3})
	assertEqual(t, kerrs.All(), []error{boom})
}

func TestTryPartitionErrorsStopsEarly(t *testing.T) {
	boom := errors.New("boom")
	values, errs := trySource(1, boom, 2, boom, 3, boom).PartitionErrors()
	assertStopsEarly(t, values.Seq())
	assertStopsEarly(t, errs.Seq())
	pairs, _ := tryKeyedSource(1, 2, 3).PartitionErrors()
	assertStopsEarly2(t, pairs.Seq())
}

// A panic keeps nothing, so the next read starts again, rather than return
// what was read before the panic.
func TestTryPartitionErrorsAfterPanic(t *testing.T) {
	calls := 0
	values, errs := collect.Of(1, 2, 3).Try().Map(func(n int) (int, error) {
		if calls++; calls == 2 {
			panic("boom")
		}
		return n, nil
	}).PartitionErrors()
	func() {
		defer func() { _ = recover() }()
		values.All()
	}()
	assertEqual(t, values.All(), []int{1, 2, 3})
	assertEqual(t, errs.All(), nil)
}
