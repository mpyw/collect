package collect

import "iter"

// Count reads the collection and returns how many values it has.
func (c Collection[T]) Count() int {
	n := 0
	for range c.Seq() {
		n++
	}
	return n
}

// Count reads the collection and returns how many pairs it has. A key that
// comes more than once is counted each time.
func (c KeyedCollection[K, V]) Count() int {
	n := 0
	for range c.Seq() {
		n++
	}
	return n
}

// Count returns the number of values. It stops at the first error, and
// returns it with 0.
func (c TryCollection[T]) Count() (int, error) {
	return countTry(c.Seq2())
}

// Count returns the number of pairs. It stops at the first error, and
// returns it with 0.
func (c TryKeyedCollection[K, V]) Count() (int, error) {
	return countTry(c.results())
}

// countTry counts the values of seq, and stops at the first error.
func countTry[E any](seq iter.Seq2[E, error]) (int, error) {
	n := 0
	for _, err := range seq {
		if err != nil {
			return 0, err
		}
		n++
	}
	return n, nil
}
