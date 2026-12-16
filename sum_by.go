package collect

// SumBy returns the sum of the numbers f returns for the values. Pass
// [Identity] for a collection of numbers.
func (c Collection[T]) SumBy[N Number](f func(T) N) N {
	var sum N
	if c != nil {
		for v := range c {
			sum += f(v)
		}
	}
	return sum
}

// SumBy returns the sum of the numbers f returns for the pairs.
func (c KeyedCollection[K, V]) SumBy[N Number](f func(K, V) N) N {
	var sum N
	if c != nil {
		for k, v := range c {
			sum += f(k, v)
		}
	}
	return sum
}
