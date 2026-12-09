package collect

// Replace returns the pairs, with the value of other for each key that
// other has, then the pairs of other whose key the collection does not have. It
// reads other whole before the first pair. It is also Laravel's merge of
// keyed collections: a Go key is never renumbered.
func (c KeyedCollection[K, V]) Replace(other KeyedCollection[K, V]) KeyedCollection[K, V] {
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
				v, used[i] = vs[i], true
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
