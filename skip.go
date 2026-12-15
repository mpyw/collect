package collect

import "iter"

// Skip returns a collection of the values after the first n. A negative n
// is 0.
func (c Collection[T]) Skip(n int) Collection[T] {
	return Collection[T]{seq: func(yield func(T) bool) {
		i := 0
		for v := range c.Seq() {
			if i < n {
				i++
				continue
			}
			if !yield(v) {
				return
			}
		}
	}}
}

// Skip returns the pairs after the first n. A negative n is 0.
func (c KeyedCollection[K, V]) Skip(n int) KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		i := 0
		for k, v := range c.Seq() {
			if i < n {
				i++
				continue
			}
			if !yield(k, v) {
				return
			}
		}
	}}
}

// Skip returns the results after the first n, values and errors alike. A
// negative n is 0.
func (c TryCollection[T]) Skip(n int) TryCollection[T] {
	return TryCollection[T]{seq: skipTry(c.Seq2(), n)}
}

// Skip returns the results after the first n, as [TryCollection.Skip] does,
// with the keys of the pairs.
func (c TryKeyedCollection[K, V]) Skip(n int) TryKeyedCollection[K, V] {
	return TryKeyedCollection[K, V]{seq: skipTry(c.results(), n)}
}

// skipTry is the loop of the Skip of TryCollection and TryKeyedCollection.
func skipTry[E any](seq iter.Seq2[E, error], n int) iter.Seq2[E, error] {
	return func(yield func(E, error) bool) {
		i := 0
		for e, err := range seq {
			if i < n {
				i++
				continue
			}
			if !yield(e, err) {
				return
			}
		}
	}
}
