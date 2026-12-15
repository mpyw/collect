package collect

import (
	"errors"
	"iter"
	"slices"
)

// EagerJoinErrors reads every result now, and does not stop at an error. It
// returns a collection of the values, and every error joined by
// [errors.Join], which is nil when there was none. A value whose step
// failed is not in the collection: the error took its place.
func (c TryCollection[T]) EagerJoinErrors() (Collection[T], error) {
	values, err := eagerJoinErrorsOf(c.Seq2())
	return FromSlice(values), err
}

// EagerJoinErrors reads every result now, and does not stop at an error. It
// returns a keyed collection of the pairs, in order and with every key, and
// every error joined by [errors.Join], which is nil when there was none.
func (c TryKeyedCollection[K, V]) EagerJoinErrors() (KeyedCollection[K, V], error) {
	pairs, err := eagerJoinErrorsOf(c.results())
	return keyedOfEntries(slices.Values(pairs)), err
}

// eagerJoinErrorsOf reads every result of seq, and keeps the values and the
// errors apart.
func eagerJoinErrorsOf[E any](seq iter.Seq2[E, error]) ([]E, error) {
	var (
		values []E
		errs   []error
	)
	for e, err := range seq {
		if err != nil {
			errs = append(errs, err)
			continue
		}
		values = append(values, e)
	}
	return values, errors.Join(errs...)
}
