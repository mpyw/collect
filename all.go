package collect

import (
	"slices"
)

// All reads the collection into a new slice. It is Laravel's all. Note that
// [slices.All] is an iterator: here, [Collection.Seq] is.
func (c Collection[T]) All() []T {
	return slices.Collect(c.Seq())
}

// All reads every value into a slice, in order. It stops at the first
// error, and returns it with no values.
func (c TryCollection[T]) All() ([]T, error) {
	var all []T
	for v, err := range c.Seq2() {
		if err != nil {
			return nil, err
		}
		all = append(all, v)
	}
	return all, nil
}
