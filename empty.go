package collect

// Empty returns a collection with no values, as Laravel's empty does. The
// zero value of [Collection] is empty too: Empty names it where a value is
// needed, as in return collect.Empty[T]().
func Empty[T any]() Collection[T] {
	return Collection[T]{seq: func(func(T) bool) {}}
}

// EmptyKeyed returns a keyed collection with no pairs. The zero value of
// [KeyedCollection] is empty too.
func EmptyKeyed[K comparable, V any]() KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(func(K, V) bool) {}}
}
