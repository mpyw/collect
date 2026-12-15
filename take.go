package collect

import (
	"iter"
	"math"
)

// Take returns a collection of the first n values, or of all of them if
// there are fewer. It reads no value past the nth, so it ends an endless
// sequence.
//
// A negative n takes the last -n values instead, as Laravel does. Those
// are known only at the end, so it reads every value, and keeps -n of them.
func (c Collection[T]) Take(n int) Collection[T] {
	if n < 0 {
		return Collection[T]{seq: func(yield func(T) bool) {
			for _, v := range takeLast(c.Seq(), n) {
				if !yield(v) {
					return
				}
			}
		}}
	}
	return Collection[T]{seq: func(yield func(T) bool) {
		if n == 0 {
			return
		}
		i := 0
		for v := range c.Seq() {
			if !yield(v) {
				return
			}
			if i++; i == n {
				return
			}
		}
	}}
}

// Take returns the first n pairs, or all of them if there are fewer. It
// reads no pair past the nth. A negative n takes the last -n pairs, and
// reads every pair.
func (c KeyedCollection[K, V]) Take(n int) KeyedCollection[K, V] {
	if n < 0 {
		return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
			// takeLast reads to the end, so yield never returns false.
			pairs := func(yield func(Entry[K, V]) bool) {
				for k, v := range c.Seq() {
					yield(Entry[K, V]{k, v})
				}
			}
			for _, p := range takeLast(pairs, n) {
				if !yield(p.Key, p.Value) {
					return
				}
			}
		}}
	}
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		if n == 0 {
			return
		}
		i := 0
		for k, v := range c.Seq() {
			if !yield(k, v) {
				return
			}
			if i++; i == n {
				return
			}
		}
	}}
}

// takeLast returns the last -negative values of seq, in order, keeping no
// more than that many at a time. math.MinInt, whose negation overflows,
// takes them all.
func takeLast[E any](seq func(func(E) bool), negative int) []E {
	n := -negative
	if n < 0 {
		n = math.MaxInt
	}
	// The ring grows as values come, so a count far past the length of the
	// source allocates nothing up front.
	var ring []E
	next := 0
	for v := range seq {
		if len(ring) < n {
			ring = append(ring, v)
			continue
		}
		ring[next] = v
		next = (next + 1) % n
	}
	return append(ring[next:], ring[:next]...)
}

// Take returns the first n results, values and errors alike, or all of them
// if there are fewer. It reads no result past the nth. A negative n takes
// the last -n results, and reads every one.
func (c TryCollection[T]) Take(n int) TryCollection[T] {
	return TryCollection[T]{seq: takeTry(c.Seq2(), n)}
}

// Take returns the first n results, as [TryCollection.Take] does, with the
// keys of the pairs.
func (c TryKeyedCollection[K, V]) Take(n int) TryKeyedCollection[K, V] {
	return TryKeyedCollection[K, V]{seq: takeTry(c.results(), n)}
}

// takeTry is the loop of the Take of TryCollection and TryKeyedCollection.
func takeTry[E any](seq iter.Seq2[E, error], n int) iter.Seq2[E, error] {
	if n < 0 {
		return func(yield func(E, error) bool) {
			// takeLast reads to the end, so yield never returns false.
			results := func(yield func(tryResult[E]) bool) {
				for e, err := range seq {
					yield(tryResult[E]{e, err})
				}
			}
			for _, r := range takeLast(results, n) {
				if !yield(r.value, r.err) {
					return
				}
			}
		}
	}
	return func(yield func(E, error) bool) {
		if n == 0 {
			return
		}
		i := 0
		for e, err := range seq {
			if !yield(e, err) {
				return
			}
			if i++; i == n {
				return
			}
		}
	}
}
