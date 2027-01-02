package property_test

import (
	"fmt"
	"slices"
	"testing"

	"github.com/mpyw/collect"
)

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
	randomEvenly(t, 6, func() string { return fmt.Sprint(c.All()) })
	k := collect.Of(1, 2, 3).Keyed().Shuffle()
	randomEvenly(t, 6, func() string { return fmt.Sprint(k.Entries().All()) })
}

// Every 2 of 4 values are chosen as often as any other 2.
func TestRandomNIsEven(t *testing.T) {
	randomEvenly(t, 6, func() string {
		c, err := collect.Range(1, 4).RandomN(2)
		if err != nil {
			t.Fatal(err)
		}
		return fmt.Sprint(c.All())
	})
	randomEvenly(t, 6, func() string {
		c, err := collect.Range(1, 4).Keyed().RandomN(2)
		if err != nil {
			t.Fatal(err)
		}
		return fmt.Sprint(c.Entries().All())
	})
}

// Each of 3 values is chosen as often as any other.
func TestRandomIsEven(t *testing.T) {
	randomEvenly(t, 3, func() string { return fmt.Sprint(collect.Range(1, 3).Random()) })
	randomEvenly(t, 3, func() string { return fmt.Sprint(collect.Range(1, 3).Keyed().Random()) })
}

// randomEvenly checks that draw gives each of n results, about as often as any
// other. The bounds are 10 standard deviations wide, which a fair draw misses
// less than once in 10^20 runs, so the test needs no seed, which the package
// has no way to take. They are narrow enough for the shuffle that swaps each
// value with any other: it gives some orders of 3 values 17,778 times, and some
// 22,222 times.
func randomEvenly(t *testing.T, n int, draw func() string) {
	t.Helper()
	seen := map[string]int{}
	for range 20_000 * n {
		seen[draw()]++
	}
	if len(seen) != n {
		t.Errorf("%d results, want %d: %v", len(seen), n, seen)
	}
	for result, times := range seen {
		if times < 18_700 || times > 21_300 {
			t.Errorf("%s came %d times, want about 20000: %v", result, times, seen)
		}
	}
}
