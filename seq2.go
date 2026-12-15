package collect

import "iter"

// Seq2 returns the sequence of the results: each value with a nil error,
// or an error with the zero value. It is what [TryFromSeq] reads.
func (c TryCollection[T]) Seq2() iter.Seq2[T, error] {
	return tryResultsOf(c.seq)
}
