package collect

// Keys returns the keys without their values. A key that comes more than
// once is there each time.
func (c KeyedCollection[K, V]) Keys() Collection[K] {
	return Collection[K]{seq: func(yield func(K) bool) {
		for k := range c.Seq() {
			if !yield(k) {
				return
			}
		}
	}}
}

// Keys returns the keys of the pairs, in order. An error stays in its
// place.
func (c TryKeyedCollection[K, V]) Keys() TryCollection[K] {
	return TryCollection[K]{seq: mapTry(c.results(), func(e Entry[K, V]) (K, error) { return e.Key, nil })}
}
