package collect

// Keyed returns the values with their indexes, from 0, as keys.
func (c Collection[T]) Keyed() KeyedCollection[int, T] {
	return func(yield func(int, T) bool) {
		i := 0
		if c == nil {
			return
		}
		for v := range c {
			if !yield(i, v) {
				return
			}
			i++
		}
	}
}
