package collect

// Must returns the values as a [Collection], lazily. Reading an error
// panics with it, as [Collection.MustEnsure] panics: it is for a caller who
// knows that no step fails.
func (c TryCollection[T]) Must() Collection[T] {
	return Collection[T]{seq: func(yield func(T) bool) {
		for v, err := range c.Seq2() {
			if err != nil {
				panic(err)
			}
			if !yield(v) {
				return
			}
		}
	}}
}

// Must returns the pairs as a [KeyedCollection], lazily. Reading an error
// panics with it.
func (c TryKeyedCollection[K, V]) Must() KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		for e, err := range c.results() {
			if err != nil {
				panic(err)
			}
			if !yield(e.Key, e.Value) {
				return
			}
		}
	}}
}
