package collect

import "iter"

// TakeWhile returns the values up to the first for which match returns
// false. It reads no value past that one.
func (c Collection[T]) TakeWhile(match func(T) bool) Collection[T] {
	return c.TakeUntil(func(v T) bool { return !match(v) })
}

// TakeWhile returns the pairs up to the first for which match returns
// false. It reads no pair past that one.
func (c KeyedCollection[K, V]) TakeWhile(match func(K, V) bool) KeyedCollection[K, V] {
	return c.TakeUntil(func(k K, v V) bool { return !match(k, v) })
}

// TakeWhile returns a collection of the values until the first for which
// match returns false. An error from before stays in its place, and the
// values go on after it. An error match returns ends the collection: it is
// its last result, as match could not say whether to go on.
func (c TryCollection[T]) TakeWhile(match func(T) (bool, error)) TryCollection[T] {
	return TryCollection[T]{seq: takeWhileTry(c.Seq2(), match)}
}

// TakeWhile returns the pairs until the first for which match returns
// false, with their keys. An error match returns ends the collection, as in
// [TryCollection.TakeWhile].
func (c TryKeyedCollection[K, V]) TakeWhile(match func(K, V) (bool, error)) TryKeyedCollection[K, V] {
	return TryKeyedCollection[K, V]{seq: takeWhileTry(c.results(), func(e Entry[K, V]) (bool, error) {
		return match(e.Key, e.Value)
	})}
}

// takeWhileTry is the loop of the TakeWhile of TryCollection and
// TryKeyedCollection.
func takeWhileTry[E any](seq iter.Seq2[E, error], match func(E) (bool, error)) iter.Seq2[E, error] {
	return func(yield func(E, error) bool) {
		for e, err := range seq {
			if err != nil {
				if !yield(e, err) {
					return
				}
				continue
			}
			ok, err := match(e)
			if err != nil {
				var zero E
				yield(zero, err)
				return
			}
			if !ok || !yield(e, nil) {
				return
			}
		}
	}
}
