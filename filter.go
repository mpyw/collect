package collect

// Filter returns a collection of the values for which keep returns true.
func (c Collection[T]) Filter(keep func(T) bool) Collection[T] {
	return func(yield func(T) bool) {
		if c == nil {
			return
		}
		for v := range c {
			if keep(v) && !yield(v) {
				return
			}
		}
	}
}

// Filter returns the pairs for which keep returns true, with their keys.
func (c KeyedCollection[K, V]) Filter(keep func(K, V) bool) KeyedCollection[K, V] {
	return func(yield func(K, V) bool) {
		if c == nil {
			return
		}
		for k, v := range c {
			if keep(k, v) && !yield(k, v) {
				return
			}
		}
	}
}
