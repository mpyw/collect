package collect_test

import (
	"errors"
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

// A reconcile applies every member, and reports every failure.
func ExampleTryCollection_EagerJoinErrors() {
	applied, err := collect.Of("web", "db", "worker", "cache").Try().
		Map(func(name string) (string, error) {
			if name == "db" || name == "cache" {
				return "", fmt.Errorf("%s: forbidden", name)
			}
			return name + " applied", nil
		}).
		EagerJoinErrors()
	fmt.Println(applied.All())
	fmt.Println(err)
	// Output:
	// [web applied worker applied]
	// db: forbidden
	// cache: forbidden
}

func ExampleTryKeyedCollection_EagerJoinErrors() {
	replicas, err := collect.FromEntries(collect.Of(collect.E("web", "3"), collect.E("db", "x"))).Try().
		Map(func(_, s string) (int, error) { return strconv.Atoi(s) }).
		EagerJoinErrors()
	fmt.Println(replicas.ToMap())
	fmt.Println(err)
	// Output:
	// map[web:3]
	// strconv.Atoi: parsing "x": invalid syntax
}

func TestTryEagerJoinErrors(t *testing.T) {
	boom, bang := errors.New("boom"), errors.New("bang")
	c, err := trySource(1, boom, 3, bang).EagerJoinErrors()
	assertEqual(t, c.All(), []int{1, 3})
	if !errors.Is(err, boom) || !errors.Is(err, bang) {
		t.Errorf("got %v, want boom and bang", err)
	}
	if c, err := trySource(1, 2).EagerJoinErrors(); err != nil || c.Count() != 2 {
		t.Errorf("got %v, %v, want [1 2], nil", c.All(), err)
	}
	kc, err := tryKeyedSource(1, boom).EagerJoinErrors()
	assertPairs(t, kc, []int{0}, []int{1})
	if !errors.Is(err, boom) {
		t.Errorf("got %v, want boom", err)
	}
}
