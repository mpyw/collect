package collect

import (
	"cmp"
	"slices"
)

// SortBy returns the values sorted by the key f returns for each, least
// first. Equal keys keep their order. Pass [Identity] for Laravel's sort.
// It reads every value before the first, and calls f once for each, in
// order, as Laravel's sortBy does.
func (c Collection[T]) SortBy[K cmp.Ordered](f func(T) K) Collection[T] {
	return Collection[T]{seq: func(yield func(T) bool) {
		sorted := sortByKeys(func(add func(T)) {
			for v := range c.Seq() {
				add(v)
			}
		}, f, false)
		for _, e := range sorted {
			if !yield(e.value) {
				return
			}
		}
	}}
}

// SortBy returns the pairs sorted by the key f returns for each, least
// first, with their own keys. It reads every pair before the first, and
// calls f once for each, in order.
func (c KeyedCollection[K, V]) SortBy[O cmp.Ordered](f func(K, V) O) KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		sorted := sortByKeys(sortByPairs(c), func(e Entry[K, V]) O { return f(e.Key, e.Value) }, false)
		for _, e := range sorted {
			if !yield(e.value.Key, e.value.Value) {
				return
			}
		}
	}}
}

// sortByKeyed is a value with the key it is sorted by.
//
//declscope:shared // the sorts by a key keep each key beside its value
type sortByKeyed[E any, O cmp.Ordered] struct {
	key   O //declscope:private // only sortByKeys compares the keys
	value E
}

// sortByKeys calls key once for each value that each adds, in order, and
// returns the values with their keys, sorted stably by key: least first,
// or greatest first when desc is true.
//
//declscope:shared // SortByDesc, SortKeysBy and SortKeysByDesc sort the same way
func sortByKeys[E any, O cmp.Ordered](each func(add func(E)), key func(E) O, desc bool) []sortByKeyed[E, O] {
	var all []sortByKeyed[E, O]
	each(func(v E) {
		all = append(all, sortByKeyed[E, O]{key(v), v})
	})
	slices.SortStableFunc(all, func(a, b sortByKeyed[E, O]) int {
		if desc {
			return cmp.Compare(b.key, a.key)
		}
		return cmp.Compare(a.key, b.key)
	})
	return all
}

// sortByPairs adds each pair of c as an entry, for sortByKeys.
//
//declscope:shared // the keyed sorts by a key read their pairs this way
func sortByPairs[K comparable, V any](c KeyedCollection[K, V]) func(add func(Entry[K, V])) {
	return func(add func(Entry[K, V])) {
		for k, v := range c.Seq() {
			add(Entry[K, V]{k, v})
		}
	}
}
