package collect

// FilterMap returns a collection of the values f returns, for the values
// for which it also returns true. It is Map and Filter in one pass, for a
// function that decides whether to keep a value as it makes the new one,
// as a parse does.
func (c Collection[T]) FilterMap[U any](f func(T) (U, bool)) Collection[U] {
	return func(yield func(U) bool) {
		if c == nil {
			return
		}
		for v := range c {
			if u, ok := f(v); ok && !yield(u) {
				return
			}
		}
	}
}

// FilterMap returns the pairs for which f returns true, with their keys and
// the values f returns.
func (c KeyedCollection[K, V]) FilterMap[U any](f func(K, V) (U, bool)) KeyedCollection[K, U] {
	return func(yield func(K, U) bool) {
		if c == nil {
			return
		}
		for k, v := range c {
			if u, ok := f(k, v); ok && !yield(k, u) {
				return
			}
		}
	}
}
