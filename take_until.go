package collect

// TakeUntil returns the values before the first for which match returns
// true. It reads no value past that one.
func (c Collection[T]) TakeUntil(match func(T) bool) Collection[T] {
	return func(yield func(T) bool) {
		if c == nil {
			return
		}
		for v := range c {
			if match(v) || !yield(v) {
				return
			}
		}
	}
}

// TakeUntil returns the pairs before the first for which match returns
// true. It reads no pair past that one.
func (c KeyedCollection[K, V]) TakeUntil(match func(K, V) bool) KeyedCollection[K, V] {
	return func(yield func(K, V) bool) {
		if c == nil {
			return
		}
		for k, v := range c {
			if match(k, v) || !yield(k, v) {
				return
			}
		}
	}
}
