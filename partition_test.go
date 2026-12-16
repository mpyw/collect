package collect_test

import (
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's example of partition.
func ExampleCollection_Partition() {
	under3, over3 := collect.Of(1, 2, 3, 4, 5, 6).Partition(func(n int) bool { return n < 3 })

	fmt.Println(under3.All(), over3.All())
	// Output: [1 2] [3 4 5 6]
}

func ExampleKeyedCollection_Partition() {
	even, odd := collect.Of("a", "b", "c").Keyed().Partition(func(i int, _ string) bool { return i%2 == 0 })

	fmt.Println(even.Keys().All(), odd.Keys().All())
	// Output: [0 2] [1]
}

// Partition reads a source that can be read only once, and each result can
// be read any number of times.
func TestPartitionReadsOnce(t *testing.T) {
	small, big := readOnceSource(1, 2, 3, 4).Partition(func(v int) bool { return v < 3 })
	assertEqual(t, big.All(), []int{3, 4})
	assertEqual(t, small.All(), []int{1, 2})
	assertEqual(t, small.All(), []int{1, 2})
	even, odd := readOnceSource("a", "b", "c").Keyed().Partition(func(k int, _ string) bool { return k%2 == 0 })
	assertPairs(t, odd, []int{1}, []string{"b"})
	assertPairs(t, even, []int{0, 2}, []string{"a", "c"})
	assertPairs(t, even, []int{0, 2}, []string{"a", "c"})
}

// Partition reads every value when it is called, and the results read
// nothing of the source.
func TestPartitionReadsNow(t *testing.T) {
	seq, n := countedSource()
	in, out := collect.FromSeq(seq).Take(5).Partition(func(v int) bool { return v%2 == 0 })
	if *n != 5 {
		t.Errorf("Partition read %d values, want 5", *n)
	}
	in.All()
	out.All()
	if *n != 5 {
		t.Errorf("reading the results read the source again: %d reads, want 5", *n)
	}
	seq2, n2 := countedSource()
	collect.FromSeq(seq2).Take(4).Keyed().Partition(func(k, _ int) bool { return k%2 == 0 })
	if *n2 != 4 {
		t.Errorf("keyed Partition read %d values, want 4", *n2)
	}
}

func TestPartitionEmpty(t *testing.T) {
	in, out := collect.Of[int]().Partition(func(int) bool { return true })
	assertEqual(t, in.All(), []int(nil))
	assertEqual(t, out.All(), []int(nil))
	kin, kout := collect.Of[int]().Keyed().Partition(func(int, int) bool { return true })
	assertPairs(t, kin, []int(nil), []int(nil))
	assertPairs(t, kout, []int(nil), []int(nil))
}

// The results are slices, so they stop as soon as yield returns false.
func TestPartitionStopsEarly(t *testing.T) {
	in, out := collect.Range(1, 9).Partition(func(v int) bool { return v%2 == 0 })
	assertStopsEarly(t, out.Seq())
	assertStopsEarly(t, in.Seq())
	kin, kout := collect.Range(1, 9).Keyed().Partition(func(k, _ int) bool { return k%2 == 0 })
	assertStopsEarly2(t, kin.Seq())
	assertStopsEarly2(t, kout.Seq())
}

// partitionPanicsAtCall checks that f panics with "boom".
func partitionPanicsAtCall(t *testing.T, f func()) {
	t.Helper()
	defer func() {
		if r := recover(); r != "boom" {
			t.Errorf("panicked with %v, want boom", r)
		}
	}()
	f()
}

// A panic in match or in the source is a panic of the call, and no result
// is returned.
func TestPartitionPanicsWhenCalled(t *testing.T) {
	partitionPanicsAtCall(t, func() {
		collect.Of(1, 2, 3).Partition(func(v int) bool {
			if v == 2 {
				panic("boom")
			}
			return true
		})
	})
	partitionPanicsAtCall(t, func() {
		collect.Of(1, 2, 3).Keyed().Partition(func(k, _ int) bool {
			if k == 1 {
				panic("boom")
			}
			return true
		})
	})
	partitionPanicsAtCall(t, func() {
		collect.FromSeq(func(yield func(int) bool) { panic("boom") }).Partition(func(int) bool { return true })
	})
}
