package collect

// Partition returns the values for which match returns true, and those for
// which it returns false. It reads every value when it is called, as
// Laravel's partition does, so a call on an endless source never returns.
// Each result can then be read any number of times, and reads nothing of
// the source. If match or the source panics, the call panics.
func (c Collection[T]) Partition(match func(T) bool) (Collection[T], Collection[T]) {
	var in, out []T
	if c != nil {
		for v := range c {
			if match(v) {
				in = append(in, v)
			} else {
				out = append(out, v)
			}
		}
	}
	return FromSlice(in), FromSlice(out)
}

// Partition returns the pairs for which match returns true, and those for
// which it returns false, with their keys. It reads every pair when it is
// called, as [Collection.Partition] does.
func (c KeyedCollection[K, V]) Partition(match func(K, V) bool) (KeyedCollection[K, V], KeyedCollection[K, V]) {
	var (
		inKeys, outKeys []K
		inVals, outVals []V
	)
	if c != nil {
		for k, v := range c {
			if match(k, v) {
				inKeys, inVals = append(inKeys, k), append(inVals, v)
			} else {
				outKeys, outVals = append(outKeys, k), append(outVals, v)
			}
		}
	}
	return keyedOf(inKeys, inVals), keyedOf(outKeys, outVals)
}
