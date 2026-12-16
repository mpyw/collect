package collect

import "cmp"

// SortKeysByDesc returns the pairs sorted by what f returns for each key,
// greatest first. Pass [Identity] for ordered keys. It reads every pair
// before the first, and calls f once for each, in order.
func (c KeyedCollection[K, V]) SortKeysByDesc[O cmp.Ordered](f func(K) O) KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		sorted := sortByKeys(sortByPairs(c), func(e Entry[K, V]) O { return f(e.Key) }, true)
		for _, e := range sorted {
			if !yield(e.value.Key, e.value.Value) {
				return
			}
		}
	}}
}
