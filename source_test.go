package collect_test

import (
	"iter"

	"github.com/mpyw/collect"
)

// countedSource returns 1, 2, 3, ... without end, and a pointer to how
// many values it has yielded, so that a test can see what a chain read.
//
//declscope:shared // every method test reads an endless source
func countedSource() (iter.Seq[int], *int) {
	n := 0
	return func(yield func(int) bool) {
		for {
			n++
			if !yield(n) {
				return
			}
		}
	}, &n
}

// endlessSource returns a collection of counted values, for a test that
// does not look at the count.
//
//declscope:shared // every method test reads an endless source
func endlessSource() collect.Collection[int] {
	seq, _ := countedSource()
	return collect.FromSeq(seq)
}

// letterSource returns a collection of each letter of s, as a string.
//
//declscope:shared // the tests that use Laravel's examples of letters
func letterSource(s string) collect.Collection[string] {
	return collect.FromSeq(func(yield func(string) bool) {
		for _, r := range s {
			if !yield(string(r)) {
				return
			}
		}
	})
}

// readOnceSource returns a sequence that yields values on its first read
// only, as a network stream or a database cursor would.
//
//declscope:shared // the tests of Eager and Remember
func readOnceSource[T any](values ...T) collect.Collection[T] {
	read := false
	return collect.FromSeq(func(yield func(T) bool) {
		if read {
			return
		}
		read = true
		for _, v := range values {
			if !yield(v) {
				return
			}
		}
	})
}
