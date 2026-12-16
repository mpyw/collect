package collect

// Keys returns the keys without their values. A key that comes more than
// once is there each time.
func (c KeyedCollection[K, V]) Keys() Collection[K] {
	return func(yield func(K) bool) {
		if c == nil {
			return
		}
		for k := range c {
			if !yield(k) {
				return
			}
		}
	}
}
