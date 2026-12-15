package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleCollection_First() {
	v, ok := collect.Of(1, 2, 3).First()
	fmt.Println(v, ok)

	_, ok = collect.Of[int]().First()
	fmt.Println(ok)
	// Output:
	// 1 true
	// false
}

func ExampleKeyedCollection_First() {
	k, v, ok := collect.Of("a", "b").Keyed().First()

	fmt.Println(k, v, ok)
	// Output: 0 a true
}

func TestFirst(t *testing.T) {
	if v, ok := endlessSource().First(); v != 1 || !ok {
		t.Errorf("First() of an endless source = %v, %v", v, ok)
	}
	if k, v, ok := collect.FromMap(map[string]int{}).First(); k != "" || v != 0 || ok {
		t.Errorf("First() of nothing = %v, %v, %v", k, v, ok)
	}
}

func ExampleTryCollection_First() {
	n, ok, err := collect.Of("7", "x").Try().Map(strconv.Atoi).First()
	fmt.Println(n, ok, err)
	// Output: 7 true <nil>
}

func ExampleTryKeyedCollection_First() {
	k, v, ok, err := collect.FromEntries(collect.Of(collect.E("web", 3))).Try().First()
	fmt.Println(k, v, ok, err)
	// Output: web 3 true <nil>
}

func TestTryFirst(t *testing.T) {
	boom := errors.New("boom")
	if v, ok, err := trySource(boom, 2).First(); v != 0 || ok || !errors.Is(err, boom) {
		t.Errorf("got %d, %t, %v, want 0, false, boom", v, ok, err)
	}
	if v, ok, err := trySource().First(); v != 0 || ok || err != nil {
		t.Errorf("got %d, %t, %v, want 0, false, nil", v, ok, err)
	}
	if k, v, ok, err := tryKeyedSource(boom).First(); k != 0 || v != 0 || ok || !errors.Is(err, boom) {
		t.Errorf("got %d, %d, %t, %v, want 0, 0, false, boom", k, v, ok, err)
	}
	_, _, _ = endlessSource().Try().First()
}
