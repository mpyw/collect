package collect

import "iter"

// Map returns a collection of f applied to each value.
func (c Collection[T]) Map[U any](f func(T) U) Collection[U] {
	return Collection[U]{seq: func(yield func(U) bool) {
		for v := range c.Seq() {
			if !yield(f(v)) {
				return
			}
		}
	}}
}

// Map returns the keys with f applied to each pair as their values.
func (c KeyedCollection[K, V]) Map[U any](f func(K, V) U) KeyedCollection[K, U] {
	return KeyedCollection[K, U]{seq: func(yield func(K, U) bool) {
		for k, v := range c.Seq() {
			if !yield(k, f(k, v)) {
				return
			}
		}
	}}
}

// Map returns a collection of the values f returns. An error f returns
// takes the place of its value, and an error from before stays in its
// place: f is called on values only.
func (c TryCollection[T]) Map[U any](f func(T) (U, error)) TryCollection[U] {
	return TryCollection[U]{seq: mapTry(c.Seq2(), f)}
}

// Map returns the pairs with the values f returns, and their keys. An error
// f returns takes the place of its pair.
func (c TryKeyedCollection[K, V]) Map[U any](f func(K, V) (U, error)) TryKeyedCollection[K, U] {
	return TryKeyedCollection[K, U]{seq: mapTry(c.results(), func(e Entry[K, V]) (Entry[K, U], error) {
		u, err := f(e.Key, e.Value)
		return Entry[K, U]{e.Key, u}, err
	})}
}

// mapTry is the loop of the Map of TryCollection and TryKeyedCollection.
//
//declscope:shared // Keys, Values and Entries of TryKeyedCollection are Map of a projection
func mapTry[E, F any](seq iter.Seq2[E, error], f func(E) (F, error)) iter.Seq2[F, error] {
	return func(yield func(F, error) bool) {
		for e, err := range seq {
			var u F
			if err == nil {
				if u, err = f(e); err != nil {
					var zero F
					u = zero
				}
			}
			if !yield(u, err) {
				return
			}
		}
	}
}
