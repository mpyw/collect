package collect

import "iter"

// Seq returns the sequence of the collection, for a range loop or for the
// iter, slices and maps packages. The zero value gives an empty sequence,
// where a range over the collection itself would call a nil function.
//
// A method of the package ranges over its receiver instead, after checking
// it for nil: Seq returns one of two functions, so the compiler cannot tell
// which one runs, and inlines neither.
func (c Collection[T]) Seq() iter.Seq[T] {
	if c == nil {
		return func(func(T) bool) {}
	}
	return iter.Seq[T](c)
}

// Seq returns the sequence of the keys and values, for a range loop or for
// the iter, slices and maps packages. The zero value gives an empty
// sequence, as [Collection.Seq] does.
func (c KeyedCollection[K, V]) Seq() iter.Seq2[K, V] {
	if c == nil {
		return func(func(K, V) bool) {}
	}
	return iter.Seq2[K, V](c)
}
