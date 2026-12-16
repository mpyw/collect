package collect

// KeyBy returns the values with f(v) as the key of each v.
func (c Collection[T]) KeyBy[K comparable](f func(T) K) KeyedCollection[K, T] {
	return func(yield func(K, T) bool) {
		if c == nil {
			return
		}
		for v := range c {
			if !yield(f(v), v) {
				return
			}
		}
	}
}

// KeyBy returns the values with the key f returns for each pair as their
// new key.
func (c KeyedCollection[K, V]) KeyBy[K2 comparable](f func(K, V) K2) KeyedCollection[K2, V] {
	return func(yield func(K2, V) bool) {
		if c == nil {
			return
		}
		for k, v := range c {
			if !yield(f(k, v), v) {
				return
			}
		}
	}
}
