package collect

import "cmp"

// SortKeysBy returns the pairs sorted by what f returns for each key, least
// first. Pass [Identity] for ordered keys. It reads every pair before the
// first, and calls f once for each, in order.
func (c KeyedCollection[K, V]) SortKeysBy[O cmp.Ordered](f func(K) O) KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		sorted := sortByKeys(sortByPairs(c), func(e Entry[K, V]) O { return f(e.Key) }, false)
		for _, e := range sorted {
			if !yield(e.value.Key, e.value.Value) {
				return
			}
		}
	}}
}
