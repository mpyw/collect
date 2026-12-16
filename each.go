package collect

// Each calls f with each value, in order. To stop early, range over
// [Collection.Seq] and break.
func (c Collection[T]) Each(f func(T)) {
	if c != nil {
		for v := range c {
			f(v)
		}
	}
}

// Each calls f with each pair, in order. To stop early, range over
// [KeyedCollection.Seq] and break.
func (c KeyedCollection[K, V]) Each(f func(K, V)) {
	if c != nil {
		for k, v := range c {
			f(k, v)
		}
	}
}
