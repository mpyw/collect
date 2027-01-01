package collect_test

import (
	"fmt"
	"slices"
	"testing"

	"github.com/mpyw/collect"
)

// The order is random, so the example shows what does not change.
func ExampleCollection_Shuffle() {
	shuffled := collect.Range(1, 5).Shuffle().All()
	slices.Sort(shuffled)

	fmt.Println(shuffled)
	// Output: [1 2 3 4 5]
}

func TestShuffle(t *testing.T) {
	got := collect.Range(1, 50).Shuffle().All()
	if slices.Equal(got, collect.Range(1, 50).All()) {
		t.Error("Shuffle kept the order of 50 values")
	}
	slices.Sort(got)
	assertEqual(t, got, collect.Range(1, 50).All())
}

func TestShuffleStopsEarly(t *testing.T) {
	assertStopsEarly(t, collect.Range(1, 9).Shuffle().Seq())
}

// Each pair keeps its key.
func ExampleKeyedCollection_Shuffle() {
	c := collect.Of(10, 20, 30).Keyed().Shuffle()

	fmt.Println(c.Every(func(i, n int) bool { return n == (i+1)*10 }), c.Count())
	// Output: true 3
}

func TestKeyedShuffleStopsEarly(t *testing.T) {
	assertStopsEarly2(t, collect.Range(1, 9).Keyed().Shuffle().Seq())
}

// A read keeps nothing for the next: after a whole read and after one that
// stopped, the next reads the source again, and sees the value that changed.
func TestShuffleKeepsNothing(t *testing.T) {
	values := []int{1, 2, 3}
	c, k := collect.FromSlice(values).Shuffle(), collect.FromSlice(values).Keyed().Shuffle()
	for _, n := range []int{3, 1} {
		c.Take(n).Each(func(int) {})
		k.Take(n).Each(func(int, int) {})
		values[0] += 10
		want := []int{2, 3, values[0]}
		if got := slices.Sorted(c.Seq()); !slices.Equal(got, want) {
			t.Errorf("after a read of %d, Shuffle() yields %v, want %v in any order", n, got, want)
		}
		if got := slices.Sorted(k.Values().Seq()); !slices.Equal(got, want) {
			t.Errorf("after a read of %d, the keyed Shuffle() yields %v, want %v in any order", n, got, want)
		}
	}
}

// Each read gives a new order, and every order of 3 values comes as often as
// any other.
func TestShuffleIsEven(t *testing.T) {
	c := collect.Of(1, 2, 3).Shuffle()
	assertEvenly(t, 6, func() string { return fmt.Sprint(c.All()) })
	k := collect.Of(1, 2, 3).Keyed().Shuffle()
	assertEvenly(t, 6, func() string { return fmt.Sprint(k.Entries().All()) })
}
