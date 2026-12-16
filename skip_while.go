package collect

// SkipWhile returns the values from the first for which match returns
// false.
func (c Collection[T]) SkipWhile(match func(T) bool) Collection[T] {
	return func(yield func(T) bool) {
		skipping := true
		if c == nil {
			return
		}
		for v := range c {
			if skipping = skipping && match(v); !skipping && !yield(v) {
				return
			}
		}
	}
}

// SkipWhile returns the pairs from the first for which match returns false.
func (c KeyedCollection[K, V]) SkipWhile(match func(K, V) bool) KeyedCollection[K, V] {
	return func(yield func(K, V) bool) {
		skipping := true
		if c == nil {
			return
		}
		for k, v := range c {
			if skipping = skipping && match(k, v); !skipping && !yield(k, v) {
				return
			}
		}
	}
}
