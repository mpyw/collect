# The controls of the sources: Of, FromSlice, FromSeq, FromSeq2, Empty,
# EmptyKeyed, FromEntries, FromMap, Seq, Range, RangeStep and Times. Sourced
# by scripts/controls.sh, which has control. The test of the world sources is run alone, so that a
# control is caught by it.
sources_test=(go test -tags leanmodel -count=1 -run '^TestGoAgreesWithLeanSources$' ./internal/leanmodel/)

# After yield returns false, a method must return.
control "sources: FromEntries goes on after yield returns false" collection.go \
    's/if !yield\(e\.Key, e\.Value\) \{\n\t\t\t\treturn\n\t\t\t\}/yield(e.Key, e.Value)/' \
    "${sources_test[@]}"
control "sources: RangeStep goes on after yield returns false" range_step.go \
    's/for n := from; yield\(n\); \{/for n := from; yield(n) || true; {/' \
    "${sources_test[@]}"
control "sources: FromMap goes on after yield returns false" collection.go \
    's/seq: maps\.All\(m\)\}/seq: func(yield func(K, V) bool) {\n\t\tfor k, v := range maps.All(m) {\n\t\t\tyield(k, v)\n\t\t}\n\t}}/' \
    "${sources_test[@]}"

# A source reads nothing until it is read.
control "sources: FromSeq reads a value when it is called" collection.go \
    's/(func FromSeq\[T any\]\(seq iter\.Seq\[T\]\) Collection\[T\] \{\n)/$1\tif seq != nil {\n\t\tfor range seq {\n\t\t\tbreak\n\t\t}\n\t}\n/' \
    "${sources_test[@]}"
control "sources: FromEntries reads a value when it is called" collection.go \
    's/(func FromEntries\[K comparable, V any\]\(c Collection\[Entry\[K, V\]\]\) KeyedCollection\[K, V\] \{\n)/$1\tfor range c.Seq() {\n\t\tbreak\n\t}\n/' \
    "${sources_test[@]}"

# A nil sequence is empty.
control "sources: Seq of a nil sequence is not empty" seq.go \
    's/(func \(c Collection\[T\]\) Seq\(\) iter\.Seq\[T\] \{\n\t)if c\.seq == nil/$1if false/' \
    "${sources_test[@]}"
control "sources: keyed Seq of a nil sequence is not empty" seq.go \
    's/(func \(c KeyedCollection\[K, V\]\) Seq\(\) iter\.Seq2\[K, V\] \{\n\t)if c\.seq == nil/$1if false/' \
    "${sources_test[@]}"

# Empty and EmptyKeyed yield nothing.
control "sources: Empty yields a value" empty.go \
    's/seq: func\(func\(T\) bool\) \{\}/seq: func(yield func(T) bool) { yield(*new(T)) }/' \
    "${sources_test[@]}"
control "sources: EmptyKeyed yields a pair" empty.go \
    's/seq: func\(func\(K, V\) bool\) \{\}/seq: func(yield func(K, V) bool) { yield(*new(K), *new(V)) }/' \
    "${sources_test[@]}"

# Of copies its arguments, FromSlice does not.
control "sources: Of does not copy its arguments" collection.go \
    's/FromSlice\(slices\.Clone\(values\)\)/FromSlice(values)/' \
    "${sources_test[@]}"
control "sources: FromSlice copies the slice" collection.go \
    's/Collection\[T\]\{seq: slices\.Values\(s\)\}/Collection[T]{seq: slices.Values(slices.Clone(s))}/' \
    "${sources_test[@]}"

# FromMap yields every pair of the map.
control "sources: FromMap leaves out a pair" collection.go \
    's/seq: maps\.All\(m\)\}/seq: func(yield func(K, V) bool) {\n\t\tskipped := false\n\t\tfor k, v := range maps.All(m) {\n\t\t\tif !skipped {\n\t\t\t\tskipped = true\n\t\t\t\tcontinue\n\t\t\t}\n\t\t\tif !yield(k, v) {\n\t\t\t\treturn\n\t\t\t}\n\t\t}\n\t}}/' \
    "${sources_test[@]}"

# A range counts from from to to, both included, and never wraps.
control "sources: RangeStep wraps around the end of its type going up" range_step.go \
    's/if up && \(next <= n \|\| next > to\)/if up \&\& next > to/' \
    "${sources_test[@]}"
control "sources: RangeStep wraps around the end of its type going down" range_step.go \
    's/\|\| !up && \(next >= n \|\| next < to\)/|| !up \&\& next < to/' \
    "${sources_test[@]}"
control "sources: RangeStep counts the wrong way for a negative step" range_step.go \
    's/\tif step < 0 \{\n\t\tstep = -step\n\t\}\n//' \
    "${sources_test[@]}"
control "sources: RangeStep of floats adds the step to the last number" range_step.go \
    's/(\t\t\tn = from \+ offset\n)/$1\t\t\tif i > 0 {\n\t\t\t\tn = last + step\n\t\t\t}\n/' \
    "${sources_test[@]}"
control "sources: RangeStep of floats goes on without end when a step is too small" range_step.go \
    's/n == last \|\| /n == last \&\& false || /' \
    "${sources_test[@]}"
control "sources: Range stops one number before to" range.go \
    's/RangeStep\(from, to, 1\)/RangeStep(from, to-1, 1)/' \
    "${sources_test[@]}"

# Times calls f for 1 to n.
control "sources: Times numbers from 0" times.go \
    's/Range\(1, n\)/Range(0, n)/' \
    "${sources_test[@]}"
control "sources: Times calls f for an n below 1" times.go \
    's/Take\(max\(n, 0\)\)/Take(max(n, 1))/' \
    "${sources_test[@]}"
