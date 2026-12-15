package collect

import "iter"

// PartitionErrors returns the values and the errors, apart. It reads the
// collection once, when either result is first read, and keeps both, as
// [Collection.Partition] does. Later reads of either return the kept
// results. If the source panics, nothing is kept, and the next read starts
// again.
func (c TryCollection[T]) PartitionErrors() (Collection[T], Collection[error]) {
	values, errs := partitionErrorsOf(c.Seq2())
	return Collection[T]{seq: values}, Collection[error]{seq: errs}
}

// PartitionErrors returns the pairs and the errors, apart, as
// [TryCollection.PartitionErrors] does.
func (c TryKeyedCollection[K, V]) PartitionErrors() (KeyedCollection[K, V], Collection[error]) {
	pairs, errs := partitionErrorsOf(c.results())
	return keyedOfEntries(pairs), Collection[error]{seq: errs}
}

// partitionErrorsOf splits seq once, when either result is first read.
func partitionErrorsOf[E any](seq iter.Seq2[E, error]) (iter.Seq[E], iter.Seq[error]) {
	s := &partitionState[tryResult[E]]{}
	split := func() {
		s.split(func(add func(tryResult[E], bool)) {
			for e, err := range seq {
				add(tryResult[E]{e, err}, err == nil)
			}
		})
	}
	values := func(yield func(E) bool) {
		split()
		for _, r := range s.in {
			if !yield(r.value) {
				return
			}
		}
	}
	errs := func(yield func(error) bool) {
		split()
		for _, r := range s.out {
			if !yield(r.err) {
				return
			}
		}
	}
	return values, errs
}
