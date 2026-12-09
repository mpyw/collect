package collect

// Union returns the pairs, then the pairs of other whose key is not the key
// of a pair before, as PHP's + on arrays does. When other has a key twice,
// its last value counts, as Laravel reads other into an array. It reads
// other whole before the first pair.
func (c KeyedCollection[K, V]) Union(other KeyedCollection[K, V]) KeyedCollection[K, V] {
	return KeyedCollection[K, V]{seq: func(yield func(K, V) bool) {
		// A pair of other is found by its position, not by looking its key
		// up again, so a NaN key keeps its value.
		index := map[K]int{}
		var (
			ks   []K
			vs   []V
			used []bool
		)
		for k, v := range other.Seq() {
			if i, ok := index[k]; ok {
				vs[i] = v
				continue
			}
			index[k] = len(ks)
			ks, vs, used = append(ks, k), append(vs, v), append(used, false)
		}
		for k, v := range c.Seq() {
			if i, ok := index[k]; ok {
				used[i] = true
			}
			if !yield(k, v) {
				return
			}
		}
		for i, k := range ks {
			if !used[i] && !yield(k, vs[i]) {
				return
			}
		}
	}}
}
