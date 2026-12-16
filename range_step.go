package collect

// RangeStep returns the numbers from from to to, both included, step apart.
// It counts down if to is less than from, whatever the sign of step. It
// yields to only if step divides the distance: RangeStep(0, 10, 3) ends at 9.
//
// It takes integers only. For floats, map an integer range, so that each
// number is rounded once: Range(0, 10).Map(func(i int) float64 { return
// float64(i) / 10 }) yields 0, 0.1, ..., 1, with 0.3 among them. Laravel's
// range takes floats and adds the step, and ends at 0.9999999999999999.
//
// It stops before a number that would wrap around the end of N. It panics
// with an error that wraps [ErrInvalidArgument] if step is 0, as Laravel
// throws.
func RangeStep[N Integer](from, to, step N) Collection[N] {
	if step == 0 {
		invalidArgument("RangeStep step must not be 0")
	}
	if step < 0 {
		step = -step
	}
	return Collection[N]{seq: func(yield func(N) bool) {
		up := from <= to
		for n := from; yield(n); {
			next := n - step
			if up {
				next = n + step
			}
			if up && (next <= n || next > to) || !up && (next >= n || next < to) {
				return
			}
			n = next
		}
	}}
}
