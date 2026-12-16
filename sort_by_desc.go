package collect

import "cmp"

// SortByDesc returns the values sorted by the key f returns for each,
// greatest first. Equal keys keep their order. Pass [Identity] for
// Laravel's sortDesc. It reads every value before the first, and calls f
// once for each, in order.
func (c Collection[T]) SortByDesc[K cmp.Ordered](f func(T) K) Collection[T] {
	return Collection[T]{seq: func(yield func(T) bool) {
		sorted := sortByKeys(func(add func(T)) {
			for v := range c.Seq() {
				add(v)
			}
		}, f, true)
		for _, e := range sorted {
			if !yield(e.value) {
				return
			}
		}
	}}
}

// SortByDesc returns the pairs sorted by the key f returns for each,
// greatest first, with their own keys. It reads every pair before the
// first, and calls f once for each, in order.
func (c KeyedCollection[K, V]) SortByDesc[O cmp.Ordered](f func(K, V) O) KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		sorted := sortByKeys(sortByPairs(c), func(e Entry[K, V]) O { return f(e.Key, e.Value) }, true)
		for _, e := range sorted {
			if !yield(e.value.Key, e.value.Value) {
				return
			}
		}
	}}
}
