package collect

// CountBy counts the values by the key f returns for each. The counts are
// in the order their keys first come. It reads every value before it
// yields the first count. Pass [Identity] to count equal values.
func (c Collection[T]) CountBy[K comparable](f func(T) K) KeyedCollection[K, int] {
	return func(yield func(K, int) bool) {
		keys, groups := groupsOf(func(add func(K, struct{})) {
			if c == nil {
				return
			}
			for v := range c {
				add(f(v), struct{}{})
			}
		})
		for i, k := range keys {
			if !yield(k, len(groups[i])) {
				return
			}
		}
	}
}

// CountBy counts the pairs by the key f returns for each. The counts are in
// the order their keys first come. It reads every pair before it yields the
// first count.
func (c KeyedCollection[K, V]) CountBy[G comparable](f func(K, V) G) KeyedCollection[G, int] {
	return func(yield func(G, int) bool) {
		keys, groups := groupsOf(func(add func(G, struct{})) {
			if c == nil {
				return
			}
			for k, v := range c {
				add(f(k, v), struct{}{})
			}
		})
		for i, g := range keys {
			if !yield(g, len(groups[i])) {
				return
			}
		}
	}
}
