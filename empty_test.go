package collect_test

import (
	"encoding/json/v2"
	"fmt"
	"testing"

	"github.com/mpyw/collect"
)

// Laravel's example of empty.
func ExampleEmpty() {
	fmt.Println(collect.Empty[int]().All())
	// Output: []
}

func ExampleEmptyKeyed() {
	fmt.Println(collect.EmptyKeyed[string, int]().ToMap())
	// Output: map[]
}

func TestEmptyIsEmpty(t *testing.T) {
	c := collect.Empty[int]()
	assertEqual(t, c.All(), nil)
	for range c.Seq() {
		t.Fatal("Empty yielded a value")
	}
	if c.IsNotEmpty() || c.Count() != 0 {
		t.Fatal("Empty is not empty")
	}
	got, err := json.Marshal(c)
	if err != nil || string(got) != "[]" {
		t.Fatalf("json.Marshal(Empty()) = %s, %v", got, err)
	}
}

func TestEmptyKeyedIsEmpty(t *testing.T) {
	c := collect.EmptyKeyed[string, int]()
	assertPairs(t, c, nil, nil)
	for range c.Seq() {
		t.Fatal("EmptyKeyed yielded a pair")
	}
	if c.IsNotEmpty() || c.Count() != 0 {
		t.Fatal("EmptyKeyed is not empty")
	}
	got, err := json.Marshal(c)
	if err != nil || string(got) != "{}" {
		t.Fatalf("json.Marshal(EmptyKeyed()) = %s, %v", got, err)
	}
}
