package collect_test

import (
	"errors"
	"fmt"
	"iter"
	"slices"
	"testing"

	"github.com/mpyw/collect"
)

//declscope:shared // every method test compares slices
func assertEqual[T comparable](t *testing.T, got, want []T) {
	t.Helper()
	if !slices.Equal(got, want) {
		t.Errorf("got %v, want %v", got, want)
	}
}

// assertPairs checks the keys and the values of c, in order.
//
//declscope:shared // the tests of the methods of KeyedCollection
func assertPairs[K comparable, V comparable](t *testing.T, c collect.KeyedCollection[K, V], keys []K, values []V) {
	t.Helper()
	var ks []K
	var vs []V
	for k, v := range c.Seq() {
		ks = append(ks, k)
		vs = append(vs, v)
	}
	assertEqual(t, ks, keys)
	assertEqual(t, vs, values)
}

// assertStopsEarly ranges over seq and breaks after 3 values. A lazy method
// that calls yield again after it returned false makes the range panic.
//
//declscope:shared // every lazy method's test
func assertStopsEarly[T any](t *testing.T, seq iter.Seq[T]) {
	t.Helper()
	n := 0
	for range seq {
		if n++; n == 3 {
			return
		}
	}
	t.Errorf("the sequence ended after %d values, want at least 3", n)
}

// assertStopsEarly2 is assertStopsEarly for an iter.Seq2.
//
//declscope:shared // every lazy method's test
func assertStopsEarly2[K, V any](t *testing.T, seq iter.Seq2[K, V]) {
	t.Helper()
	n := 0
	for range seq {
		if n++; n == 3 {
			return
		}
	}
	t.Errorf("the sequence ended after %d pairs, want at least 3", n)
}

// assertChunks checks a collection of collections against want.
//
//declscope:shared // the tests of the methods that return chunks
func assertChunks[T comparable](t *testing.T, c collect.Collection[collect.Collection[T]], want [][]T) {
	t.Helper()
	got := c.Map(collect.Collection[T].All).All()
	if !slices.EqualFunc(got, want, slices.Equal) {
		t.Errorf("got %v, want %v", got, want)
	}
}

// assertPanicsWith checks that f panics with an error that is target.
//
//declscope:shared // the tests of the Must methods
func assertPanicsWith(t *testing.T, target error, f func()) {
	t.Helper()
	defer func() {
		err, ok := recover().(error)
		if !ok || !errors.Is(err, target) {
			t.Errorf("panicked with %v, want %v", err, target)
		}
	}()
	f()
}

// assertResults checks the results of seq, in order: each value as fmt
// prints it, and each error as "error: " and its message.
//
//declscope:shared // the tests of the methods of TryCollection and TryKeyedCollection
func assertResults[T any](t *testing.T, seq iter.Seq2[T, error], want ...string) {
	t.Helper()
	var got []string
	for v, err := range seq {
		if err != nil {
			got = append(got, "error: "+err.Error())
			continue
		}
		got = append(got, fmt.Sprint(v))
	}
	assertEqual(t, got, want)
}
