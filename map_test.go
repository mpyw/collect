package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_Map() {
	doubled := collect.Of(1, 2, 3, 4, 5).
		Map(func(n int) int { return n * 2 }).
		All()

	fmt.Println(doubled)
	// Output: [2 4 6 8 10]
}

// Map can change the type of the values in the middle of a chain.
func ExampleCollection_Map_newType() {
	labels := collect.Of(1, 2).
		Map(func(n int) string { return fmt.Sprintf("#%d", n) }).
		All()

	fmt.Println(labels)
	// Output: [#1 #2]
}

func ExampleKeyedCollection_Map() {
	c := collect.Of("a", "b").Keyed().
		Map(func(i int, s string) string { return strings.Repeat(s, i+1) })

	for k, v := range c.Seq() {
		fmt.Println(k, v)
	}
	// Output:
	// 0 a
	// 1 bb
}

func TestMapRunsNothingBeforeRead(t *testing.T) {
	seq, n := countedSource()
	calls := 0
	c := collect.FromSeq(seq).Map(func(v int) int { calls++; return v })
	if *n != 0 || calls != 0 {
		t.Fatalf("read %d values and made %d calls before any read", *n, calls)
	}
	assertEqual(t, c.Take(2).All(), []int{1, 2})
	if calls != 2 {
		t.Errorf("made %d calls for 2 values", calls)
	}
}

func TestMapStopsEarly(t *testing.T) {
	assertStopsEarly(t, endlessSource().Map(collect.Identity).Seq())
	assertStopsEarly2(t, endlessSource().Keyed().Map(func(_, v int) int { return v }).Seq())
}

func ExampleTryCollection_Map() {
	secrets := map[string]string{"alice": "s3cret"}
	fetch := func(name string) (string, error) {
		s, ok := secrets[name]
		if !ok {
			return "", fmt.Errorf("no secret for %s", name)
		}
		return s, nil
	}

	got, err := collect.Of("alice", "bob").Try().Map(fetch).All()
	fmt.Println(got, err)
	// Output: [] no secret for bob
}

func ExampleTryKeyedCollection_Map() {
	replicas, err := collect.FromEntries(collect.Of(collect.E("web", "3"), collect.E("worker", "2"))).Try().
		Map(func(_, s string) (int, error) { return strconv.Atoi(s) }).
		Eager()
	fmt.Println(replicas.Entries().All(), err)
	// Output: [{web 3} {worker 2}] <nil>
}

// Map calls f on values only. An error f returns takes the place of its
// value, with the zero value, and an error from before stays in its place.
func TestTryMap(t *testing.T) {
	boom := errors.New("boom")
	calls := 0
	double := func(n int) (int, error) {
		calls++
		if n == 3 {
			return 99, errors.New("three")
		}
		return n * 2, nil
	}
	assertResults(t, trySource(1, boom, 3, 4).Map(double).Seq2(), "2", "error: boom", "error: three", "8")
	if calls != 3 {
		t.Errorf("f was called %d times, want 3", calls)
	}
	for v, err := range trySource(3).Map(double).Seq2() {
		if err == nil || v != 0 {
			t.Errorf("got %d, %v, want the zero value with an error", v, err)
		}
	}
	assertResults(t, tryKeyedSource(1, boom, 3).Map(func(_, n int) (int, error) { return double(n) }).Entries().Seq2(),
		"{0 2}", "error: boom", "error: three")
	assertStopsEarly2(t, endlessSource().Try().Map(func(n int) (int, error) { return n, nil }).Seq2())
	assertStopsEarly2(t, endlessSource().Keyed().Try().Map(func(_, n int) (int, error) { return n, nil }).Entries().Seq2())
}
