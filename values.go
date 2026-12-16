package collect

// Values returns the values without their keys, as [maps.Values] does.
func (c KeyedCollection[K, V]) Values() Collection[V] {
	return func(yield func(V) bool) {
		if c == nil {
			return
		}
		for _, v := range c {
			if !yield(v) {
				return
			}
		}
	}
}
