package collect

import "iter"

// Each calls f with each value, in order. To stop early, range over
// [Collection.Seq] and break.
func (c Collection[T]) Each(f func(T)) {
	for v := range c.Seq() {
		f(v)
	}
}

// Each calls f with each pair, in order. To stop early, range over
// [KeyedCollection.Seq] and break.
func (c KeyedCollection[K, V]) Each(f func(K, V)) {
	for k, v := range c.Seq() {
		f(k, v)
	}
}

// Each calls f with each value, in order, and stops at the first error,
// from before or from f, and returns it.
func (c TryCollection[T]) Each(f func(T) error) error {
	return eachTry(c.Seq2(), f)
}

// Each calls f with each pair, in order, and stops at the first error, from
// before or from f, and returns it.
func (c TryKeyedCollection[K, V]) Each(f func(K, V) error) error {
	return eachTry(c.results(), func(e Entry[K, V]) error { return f(e.Key, e.Value) })
}

// eachTry is the loop of the Each of TryCollection and TryKeyedCollection.
func eachTry[E any](seq iter.Seq2[E, error], f func(E) error) error {
	for e, err := range seq {
		if err != nil {
			return err
		}
		if err := f(e); err != nil {
			return err
		}
	}
	return nil
}
