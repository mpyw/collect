package collect

import "iter"

// Filter returns a collection of the values for which keep returns true.
func (c Collection[T]) Filter(keep func(T) bool) Collection[T] {
	return Collection[T]{seq: func(yield func(T) bool) {
		for v := range c.Seq() {
			if keep(v) && !yield(v) {
				return
			}
		}
	}}
}

// Filter returns the pairs for which keep returns true, with their keys.
func (c KeyedCollection[K, V]) Filter(keep func(K, V) bool) KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		for k, v := range c.Seq() {
			if keep(k, v) && !yield(k, v) {
				return
			}
		}
	}}
}

// Filter returns a collection of the values for which keep returns true.
// An error keep returns takes the place of its value, and an error from
// before stays in its place.
func (c TryCollection[T]) Filter(keep func(T) (bool, error)) TryCollection[T] {
	return TryCollection[T]{seq: filterTry(c.Seq2(), keep)}
}

// Filter returns the pairs for which keep returns true, with their keys. An
// error keep returns takes the place of its pair.
func (c TryKeyedCollection[K, V]) Filter(keep func(K, V) (bool, error)) TryKeyedCollection[K, V] {
	return TryKeyedCollection[K, V]{seq: filterTry(c.results(), func(e Entry[K, V]) (bool, error) {
		return keep(e.Key, e.Value)
	})}
}

// filterTry is the loop of the Filter of TryCollection and
// TryKeyedCollection.
func filterTry[E any](seq iter.Seq2[E, error], keep func(E) (bool, error)) iter.Seq2[E, error] {
	return func(yield func(E, error) bool) {
		for e, err := range seq {
			if err == nil {
				var ok bool
				if ok, err = keep(e); err == nil && !ok {
					continue
				}
				if err != nil {
					var zero E
					e = zero
				}
			}
			if !yield(e, err) {
				return
			}
		}
	}
}
