package collect_test

import (
	"errors"
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_Each() {
	collect.Of("a", "b").Each(func(s string) { fmt.Println(s) })
	// Output:
	// a
	// b
}

func ExampleKeyedCollection_Each() {
	collect.Of("a", "b").Keyed().Each(func(i int, s string) { fmt.Println(i, s) })
	// Output:
	// 0 a
	// 1 b
}

func ExampleTryCollection_Each() {
	err := collect.Of("web", "worker", "db").Try().Each(func(name string) error {
		if name == "db" {
			return errors.New("db is protected")
		}
		fmt.Println("delete", name)
		return nil
	})
	fmt.Println(err)
	// Output:
	// delete web
	// delete worker
	// db is protected
}

func ExampleTryKeyedCollection_Each() {
	err := collect.FromEntries(collect.Of(collect.E("web", 3), collect.E("worker", 2))).Try().
		Each(func(name string, replicas int) error {
			fmt.Println("scale", name, "to", replicas)
			return nil
		})
	fmt.Println(err)
	// Output:
	// scale web to 3
	// scale worker to 2
	// <nil>
}

// Each stops at the first error, from before or from f.
func TestTryEach(t *testing.T) {
	boom := errors.New("boom")
	calls := 0
	count := func(int) error { calls++; return nil }
	if err := trySource(1, boom, 3).Each(count); !errors.Is(err, boom) || calls != 1 {
		t.Errorf("got %v after %d calls, want boom after 1", err, calls)
	}
	stop := errors.New("stop")
	if err := tryKeyedSource(1, 2).Each(func(int, int) error { return stop }); !errors.Is(err, stop) {
		t.Errorf("got %v, want stop", err)
	}
	if err := tryKeyedSource(1, 2).Each(func(int, int) error { return nil }); err != nil {
		t.Errorf("got %v, want nil", err)
	}
}
