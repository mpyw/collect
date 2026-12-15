package collect

// Try returns the values as a [TryCollection], whose methods take functions
// that may fail.
func (c Collection[T]) Try() TryCollection[T] {
	return TryCollection[T]{seq: func(yield func(T, error) bool) {
		for v := range c.Seq() {
			if !yield(v, nil) {
				return
			}
		}
	}}
}

// Try returns the pairs as a [TryKeyedCollection], whose methods take
// functions that may fail.
func (c KeyedCollection[K, V]) Try() TryKeyedCollection[K, V] {
	return TryKeyedCollection[K, V]{seq: func(yield func(Entry[K, V], error) bool) {
		for k, v := range c.Seq() {
			if !yield(Entry[K, V]{k, v}, nil) {
				return
			}
		}
	}}
}
