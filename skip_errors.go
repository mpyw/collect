package collect

// SkipErrors returns the values as a [Collection], lazily, and drops the
// errors.
func (c TryCollection[T]) SkipErrors() Collection[T] {
	return Collection[T]{seq: func(yield func(T) bool) {
		for v, err := range c.Seq2() {
			if err == nil && !yield(v) {
				return
			}
		}
	}}
}

// SkipErrors returns the pairs as a [KeyedCollection], lazily, and drops
// the errors.
func (c TryKeyedCollection[K, V]) SkipErrors() KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		for e, err := range c.results() {
			if err == nil && !yield(e.Key, e.Value) {
				return
			}
		}
	}}
}
