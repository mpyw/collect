package collect

// Values returns the values without their keys, as [maps.Values] does.
func (c KeyedCollection[K, V]) Values() Collection[V] {
	return Collection[V]{seq: func(yield func(V) bool) {
		for _, v := range c.Seq() {
			if !yield(v) {
				return
			}
		}
	}}
}

// Values returns the values of the pairs, in order. An error stays in its
// place.
func (c TryKeyedCollection[K, V]) Values() TryCollection[V] {
	return TryCollection[V]{seq: mapTry(c.results(), func(e Entry[K, V]) (V, error) { return e.Value, nil })}
}
