package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

// Eager reads a source that can be read only once, and the result can be
// read any number of times.
func ExampleCollection_Eager() {
	c := readOnceSource(1, 2).Eager()

	fmt.Println(c.All(), c.All())
	// Output: [1 2] [1 2]
}

func ExampleKeyedCollection_Eager() {
	c := readOnceSource("a", "b").Keyed().Eager()

	fmt.Println(c.Keys().All(), c.Keys().All())
	// Output: [0 1] [0 1]
}

func TestEagerKeepsEveryKey(t *testing.T) {
	k := readOnceSource(1, 2).KeyBy(func(int) string { return "same" }).Eager()
	assertPairs(t, k, []string{"same", "same"}, []int{1, 2})
	assertPairs(t, k.Take(1), []string{"same"}, []int{1})
}

// Eager reads when it is called.
func TestEagerReadsNow(t *testing.T) {
	seq, n := countedSource()
	collect.FromSeq(seq).Take(3).Eager()
	if *n != 3 {
		t.Errorf("Eager read %d values, want 3", *n)
	}
}

func ExampleTryCollection_Eager() {
	numbers, err := collect.Of("1", "2").Try().Map(strconv.Atoi).Eager()
	if err != nil {
		fmt.Println(err)
		return
	}
	fmt.Println(numbers.SumBy(collect.Identity))
	// Output: 3
}

func ExampleTryKeyedCollection_Eager() {
	replicas, err := collect.FromEntries(collect.Of(collect.E("web", "3"), collect.E("web", "4"))).Try().
		Map(func(_, s string) (int, error) { return strconv.Atoi(s) }).
		Eager()
	fmt.Println(replicas.Entries().All(), err)
	// Output: [{web 3} {web 4}] <nil>
}

// Eager stops at the first error, and returns an empty collection with it.
// Without one, the collection can be read again, though the source could
// be read once.
func TestTryEager(t *testing.T) {
	boom := errors.New("boom")
	if c, err := trySource(1, boom).Eager(); c.Count() != 0 || !errors.Is(err, boom) {
		t.Errorf("got %v, %v, want an empty collection and boom", c.All(), err)
	}
	if c, err := tryKeyedSource(1, boom).Eager(); c.Count() != 0 || !errors.Is(err, boom) {
		t.Errorf("got %v, %v, want an empty collection and boom", c.ToMap(), err)
	}
	c, err := readOnceSource(1, 2).Try().Eager()
	if err != nil {
		t.Fatal(err)
	}
	assertEqual(t, c.All(), []int{1, 2})
	assertEqual(t, c.All(), []int{1, 2})
}
