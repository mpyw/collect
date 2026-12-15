package collect

import "iter"

// First returns the first value. It is false if there is none. It reads
// at most one.
func (c Collection[T]) First() (T, bool) {
	for v := range c.Seq() {
		return v, true
	}
	var zero T
	return zero, false
}

// First returns the first pair. It is false if there is none. It reads at
// most one.
func (c KeyedCollection[K, V]) First() (K, V, bool) {
	for k, v := range c.Seq() {
		return k, v, true
	}
	var (
		zeroK K
		zeroV V
	)
	return zeroK, zeroV, false
}

// First returns the first value, and true. It reads one result: if it is
// an error, it returns the error. It returns false for no results.
func (c TryCollection[T]) First() (T, bool, error) {
	return firstTry(c.Seq2())
}

// First returns the key and value of the first pair, and true. It reads
// one result: if it is an error, it returns the error. It returns false for
// no results.
func (c TryKeyedCollection[K, V]) First() (K, V, bool, error) {
	e, ok, err := firstTry(c.results())
	return e.Key, e.Value, ok, err
}

// firstTry reads the first result of seq.
func firstTry[E any](seq iter.Seq2[E, error]) (E, bool, error) {
	for e, err := range seq {
		if err != nil {
			var zero E
			return zero, false, err
		}
		return e, true, nil
	}
	var zero E
	return zero, false, nil
}
