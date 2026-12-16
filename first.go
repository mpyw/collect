package collect

// First returns the first value. It is false if there is none. It reads
// at most one.
func (c Collection[T]) First() (T, bool) {
	if c != nil {
		for v := range c {
			return v, true
		}
	}
	var zero T
	return zero, false
}

// First returns the first pair. It is false if there is none. It reads at
// most one.
func (c KeyedCollection[K, V]) First() (K, V, bool) {
	if c != nil {
		for k, v := range c {
			return k, v, true
		}
	}
	var (
		zeroK K
		zeroV V
	)
	return zeroK, zeroV, false
}
