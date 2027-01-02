// Package property_test holds the properties that the Lean model in proof/
// cannot state. It is a package of its own, so that each mutant of
// mutants/properties compiles these tests alone: the tests at the
// root take 4.5 GB to compile.
package property_test

import (
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"iter"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/mpyw/collect"
)

// The properties below hold for every method that returns a collection. They
// are about what the Lean model in proof/ cannot say: it has no state that one
// read could leave for the next, its functions are pure, and no run of it
// follows a panic. Every source of up to 4 values out of 0, 1 and 2 is tried, the
// shortest first, so the first failure is a smallest one.

// propertySource is a source of values, and what one read of it saw.
type propertySource struct {
	values  []int
	reads   int
	calls   []int // the values that the function of the method was called with
	panicAt int   // the read that panics, or -1
}

var errProperty = errors.New("the source panicked")

func (s *propertySource) reset(panicAt int) { s.reads, s.calls, s.panicAt = 0, nil, panicAt }

func (s *propertySource) seq() collect.Collection[int] {
	return func(yield func(int) bool) {
		for i, v := range s.values {
			if i == s.panicAt {
				panic(errProperty)
			}
			s.reads++
			if !yield(v) {
				return
			}
		}
	}
}

// pairs gives each value v the key v + 10.
func (s *propertySource) pairs() collect.KeyedCollection[int, int] {
	return func(yield func(int, int) bool) {
		for v := range s.seq() {
			if !yield(v+10, v) {
				return
			}
		}
	}
}

// The functions that the methods are given. Each notes its call.
func (s *propertySource) mod(v int) int              { s.calls = append(s.calls, v); return v % 2 }
func (s *propertySource) mod2(_, v int) int          { return s.mod(v) }
func (s *propertySource) modKey(k int) int           { return s.mod(k - 10) }
func (s *propertySource) isOne(v int) bool           { return s.mod(v) == 1 }
func (s *propertySource) isOne2(_, v int) bool       { return s.isOne(v) }
func (s *propertySource) notOne(v int) bool          { return !s.isOne(v) }
func (s *propertySource) notOne2(_, v int) bool      { return !s.isOne(v) }
func (s *propertySource) pair(v int) (int, int)      { return s.mod(v), v }
func (s *propertySource) pair2(_, v int) (int, int)  { return s.mod(v), v }
func (s *propertySource) some(v int) (int, bool)     { return v, s.isOne(v) }
func (s *propertySource) some2(_, v int) (int, bool) { return v, s.isOne(v) }

// propertyText writes a value that a method yielded, a collection by what is
// in it.
func propertyText(v any) string {
	switch v := v.(type) {
	case collect.Collection[int]:
		return fmt.Sprint(v.All())
	case collect.KeyedCollection[int, int]:
		return fmt.Sprint(v.Entries().All())
	}
	return fmt.Sprint(v)
}

// propertyMust is the collection of a method that returns an error too.
func propertyMust[C any](c C, err error) C {
	if err != nil {
		panic(err)
	}
	return c
}

func propertyShow[T any](c collect.Collection[T]) iter.Seq[string] {
	return func(yield func(string) bool) {
		for v := range c.Seq() {
			if !yield(propertyText(v)) {
				return
			}
		}
	}
}

func propertyShow2[K comparable, V any](c collect.KeyedCollection[K, V]) iter.Seq[string] {
	return func(yield func(string) bool) {
		for k, v := range c.Seq() {
			if !yield(propertyText(k) + ":" + propertyText(v)) {
				return
			}
		}
	}
}

// propertyMethod is a method with its arguments. build calls it once.
type propertyMethod struct {
	name  string // "Collection.Map", and for a second row of a method "Collection.Take -2"
	build func(s *propertySource) iter.Seq[string]
	// calls says which values the function of the method is called with when
	// these values are read. It is nil where that is not a claim.
	calls func(read []int) []int
}

// propertyEach is a function called once for each value read, in order.
func propertyEach(read []int) []int { return read }

// propertyUntil is a function called up to the first value that decides, and
// on none after it.
func propertyUntil(decides func(v int) bool) func(read []int) []int {
	return func(read []int) []int {
		if i := slices.IndexFunc(read, decides); i >= 0 {
			return read[:i+1]
		}
		return read
	}
}

func propertyMethods() []propertyMethod {
	type src = *propertySource
	type seq = iter.Seq[string]
	type ints = collect.Collection[int]
	type pairs = collect.KeyedCollection[int, int]

	other, otherPairs := collect.Of(1, 2, 1), collect.FromSeq2(func(yield func(int, int) bool) {
		_ = yield(11, 1) && yield(12, 0) && yield(13, 2)
	})
	eq := func(a, b int) bool { return a == b }
	isOdd, isEven := func(v int) bool { return v%2 == 1 }, func(v int) bool { return v%2 == 0 }
	descending := func(a, b int) int { return b - a }
	shorter := func(_ int, run ints) bool { return run.Count() < 2 }
	shorter2 := func(_, _ int, run pairs) bool { return run.Count() < 2 }
	odd := func(c ints) ints { return c.Filter(isOdd) }
	odd2 := func(c pairs) pairs { return c.Filter(func(_, v int) bool { return isOdd(v) }) }
	// A method that asks other first calls its function with the values of it.
	otherFirst := func(read []int) []int { return append(other.All(), read...) }
	otherPairsFirst := func(read []int) []int { return append(otherPairs.Values().All(), read...) }

	return []propertyMethod{
		{"Collection.Chunk", func(s src) seq { return propertyShow(s.seq().Chunk(2)) }, nil},
		{"Collection.ChunkBy", func(s src) seq { return propertyShow(s.seq().ChunkBy(s.mod)) }, propertyEach},
		{"Collection.ChunkWhile", func(s src) seq { return propertyShow(s.seq().ChunkWhile(shorter)) }, nil},
		{"Collection.Concat", func(s src) seq { return propertyShow(s.seq().Concat(other, s.seq())) }, nil},
		{"Collection.CountBy", func(s src) seq { return propertyShow2(s.seq().CountBy(s.mod)) }, propertyEach},
		{"Collection.CrossJoin", func(s src) seq { return propertyShow(s.seq().CrossJoin(other)) }, nil},
		{"Collection.DiffBy", func(s src) seq { return propertyShow(s.seq().DiffBy(other.Take(1), s.mod)) },
			func(read []int) []int { return append([]int{1}, read...) }},
		{"Collection.DiffFunc", func(s src) seq { return propertyShow(s.seq().DiffFunc(other, eq)) }, nil},
		{"Collection.DuplicatesBy", func(s src) seq { return propertyShow(s.seq().DuplicatesBy(s.mod)) }, propertyEach},
		{"Collection.Eager", func(s src) seq { return propertyShow(s.seq().Eager()) }, nil},
		{"Collection.Ensure", func(s src) seq { return propertyShow(propertyMust(s.seq().Ensure[int]())) }, nil},
		{"Collection.Entries", func(s src) seq { return propertyShow(s.seq().Entries()) }, nil},
		{"Collection.Filter", func(s src) seq { return propertyShow(s.seq().Filter(s.isOne)) }, propertyEach},
		{"Collection.FilterMap", func(s src) seq { return propertyShow(s.seq().FilterMap(s.some)) }, propertyEach},
		{"Collection.FlatMap", func(s src) seq {
			return propertyShow(s.seq().FlatMap(func(v int) ints { return collect.Of(s.mod(v), v) }))
		}, propertyEach},
		{"Collection.ForPage", func(s src) seq { return propertyShow(s.seq().ForPage(2, 2)) }, nil},
		{"Collection.GroupBy", func(s src) seq { return propertyShow2(s.seq().GroupBy(s.mod)) }, propertyEach},
		{"Collection.IntersectBy", func(s src) seq { return propertyShow(s.seq().IntersectBy(other, s.mod)) }, otherFirst},
		{"Collection.IntersectFunc", func(s src) seq { return propertyShow(s.seq().IntersectFunc(other, eq)) }, nil},
		{"Collection.KeyBy", func(s src) seq { return propertyShow2(s.seq().KeyBy(s.mod)) }, propertyEach},
		{"Collection.Keyed", func(s src) seq { return propertyShow2(s.seq().Keyed()) }, nil},
		{"Collection.Map", func(s src) seq { return propertyShow(s.seq().Map(s.mod)) }, propertyEach},
		{"Collection.MapToGroups", func(s src) seq { return propertyShow2(s.seq().MapToGroups(s.pair)) }, propertyEach},
		{"Collection.MapWithKeys", func(s src) seq { return propertyShow2(s.seq().MapWithKeys(s.pair)) }, propertyEach},
		{"Collection.ModeBy", func(s src) seq { return propertyShow(s.seq().ModeBy(s.mod)) }, propertyEach},
		{"Collection.Multiply", func(s src) seq { return propertyShow(s.seq().Multiply(2)) }, nil},
		{"Collection.MustEnsure", func(s src) seq { return propertyShow(s.seq().MustEnsure[int]()) }, nil},
		{"Collection.Nth", func(s src) seq { return propertyShow(s.seq().Nth(2, 1)) }, nil},
		{"Collection.Nth -3", func(s src) seq { return propertyShow(s.seq().Nth(2, -3)) }, nil},
		{"Collection.Pad", func(s src) seq { return propertyShow(s.seq().Pad(3, 9)) }, nil},
		{"Collection.Pad -3", func(s src) seq { return propertyShow(s.seq().Pad(-3, 9)) }, nil},
		{"Collection.Partition", func(s src) seq {
			in, out := s.seq().Partition(s.isOne)
			return propertyShow(in.Concat(out))
		}, propertyEach},
		{"Collection.PipeThrough", func(s src) seq { return propertyShow(s.seq().PipeThrough(odd, odd)) }, nil},
		{"Collection.RandomN of all", func(s src) seq {
			return propertyShow(propertyMust(s.seq().RandomN(len(s.values))))
		}, nil},
		{"Collection.Reject", func(s src) seq { return propertyShow(s.seq().Reject(s.isOne)) }, propertyEach},
		{"Collection.Remember", func(s src) seq { return propertyShow(s.seq().Remember()) }, nil},
		{"Collection.Reverse", func(s src) seq { return propertyShow(s.seq().Reverse()) }, nil},
		{"Collection.Skip", func(s src) seq { return propertyShow(s.seq().Skip(1)) }, nil},
		{"Collection.SkipUntil", func(s src) seq { return propertyShow(s.seq().SkipUntil(s.isOne)) }, propertyUntil(isOdd)},
		{"Collection.SkipWhile", func(s src) seq { return propertyShow(s.seq().SkipWhile(s.isOne)) }, propertyUntil(isEven)},
		{"Collection.Slice", func(s src) seq { return propertyShow(s.seq().Slice(1, 2)) }, nil},
		{"Collection.Slice -2", func(s src) seq { return propertyShow(s.seq().Slice(-2, 2)) }, nil},
		{"Collection.Sliding", func(s src) seq { return propertyShow(s.seq().Sliding(2, 1)) }, nil},
		{"Collection.Sliding gap", func(s src) seq { return propertyShow(s.seq().Sliding(1, 3)) }, nil},
		{"Collection.SortBy", func(s src) seq { return propertyShow(s.seq().SortBy(s.mod)) }, propertyEach},
		{"Collection.SortByDesc", func(s src) seq { return propertyShow(s.seq().SortByDesc(s.mod)) }, propertyEach},
		{"Collection.SortFunc", func(s src) seq { return propertyShow(s.seq().SortFunc(descending)) }, nil},
		{"Collection.Split", func(s src) seq { return propertyShow(s.seq().Split(2)) }, nil},
		{"Collection.SplitIn", func(s src) seq { return propertyShow(s.seq().SplitIn(2)) }, nil},
		{"Collection.Take", func(s src) seq { return propertyShow(s.seq().Take(2)) }, nil},
		{"Collection.Take -2", func(s src) seq { return propertyShow(s.seq().Take(-2)) }, nil},
		{"Collection.TakeUntil", func(s src) seq { return propertyShow(s.seq().TakeUntil(s.isOne)) }, propertyUntil(isOdd)},
		{"Collection.TakeWhile", func(s src) seq { return propertyShow(s.seq().TakeWhile(s.notOne)) }, propertyUntil(isOdd)},
		{"Collection.TapEach", func(s src) seq {
			return propertyShow(s.seq().TapEach(func(v int) { s.calls = append(s.calls, v) }))
		}, propertyEach},
		{"Collection.UniqueBy", func(s src) seq { return propertyShow(s.seq().UniqueBy(s.mod)) }, propertyEach},
		{"Collection.Unless", func(s src) seq { return propertyShow(s.seq().Unless(false, odd)) }, nil},
		{"Collection.When", func(s src) seq { return propertyShow(s.seq().When(true, odd)) }, nil},
		{"Collection.WhereBetweenBy", func(s src) seq { return propertyShow(s.seq().WhereBetweenBy(s.mod, 1, 2)) }, propertyEach},
		{"Collection.WhereInBy", func(s src) seq { return propertyShow(s.seq().WhereInBy(s.mod, 1)) }, propertyEach},
		{"Collection.WhereInstanceOf", func(s src) seq { return propertyShow(s.seq().WhereInstanceOf[int]()) }, nil},
		{"Collection.WhereNotBetweenBy", func(s src) seq { return propertyShow(s.seq().WhereNotBetweenBy(s.mod, 1, 2)) }, propertyEach},
		{"Collection.WhereNotInBy", func(s src) seq { return propertyShow(s.seq().WhereNotInBy(s.mod, 1)) }, propertyEach},
		{"Collection.Zip2", func(s src) seq { return propertyShow(s.seq().Zip2(other)) }, nil},
		{"Collection.Zip3", func(s src) seq { return propertyShow(s.seq().Zip3(other, other)) }, nil},
		{"Collection.Zip4", func(s src) seq { return propertyShow(s.seq().Zip4(other, other, other)) }, nil},
		{"Collection.Zip5", func(s src) seq { return propertyShow(s.seq().Zip5(other, other, other, other)) }, nil},

		{"KeyedCollection.Chunk", func(s src) seq { return propertyShow(s.pairs().Chunk(2)) }, nil},
		{"KeyedCollection.ChunkBy", func(s src) seq { return propertyShow(s.pairs().ChunkBy(s.mod2)) }, propertyEach},
		{"KeyedCollection.ChunkWhile", func(s src) seq { return propertyShow(s.pairs().ChunkWhile(shorter2)) }, nil},
		{"KeyedCollection.Concat", func(s src) seq { return propertyShow2(s.pairs().Concat(otherPairs, s.pairs())) }, nil},
		{"KeyedCollection.CountBy", func(s src) seq { return propertyShow2(s.pairs().CountBy(s.mod2)) }, propertyEach},
		{"KeyedCollection.DiffAssocBy", func(s src) seq {
			return propertyShow2(s.pairs().DiffAssocBy(otherPairs, collect.Identity))
		}, nil},
		{"KeyedCollection.DiffBy", func(s src) seq { return propertyShow2(s.pairs().DiffBy(otherPairs.Take(1), s.mod)) },
			func(read []int) []int { return append([]int{1}, read...) }},
		{"KeyedCollection.DiffFunc", func(s src) seq { return propertyShow2(s.pairs().DiffFunc(otherPairs.Take(1), eq)) }, nil},
		{"KeyedCollection.DiffKeys", func(s src) seq { return propertyShow2(s.pairs().DiffKeys(otherPairs)) }, nil},
		{"KeyedCollection.DuplicatesBy", func(s src) seq { return propertyShow2(s.pairs().DuplicatesBy(s.mod2)) }, propertyEach},
		{"KeyedCollection.Eager", func(s src) seq { return propertyShow2(s.pairs().Eager()) }, nil},
		{"KeyedCollection.Ensure", func(s src) seq { return propertyShow2(propertyMust(s.pairs().Ensure[int]())) }, nil},
		{"KeyedCollection.Entries", func(s src) seq { return propertyShow(s.pairs().Entries()) }, nil},
		{"KeyedCollection.Except", func(s src) seq { return propertyShow2(s.pairs().Except(11)) }, nil},
		{"KeyedCollection.Filter", func(s src) seq { return propertyShow2(s.pairs().Filter(s.isOne2)) }, propertyEach},
		{"KeyedCollection.FilterMap", func(s src) seq { return propertyShow2(s.pairs().FilterMap(s.some2)) }, propertyEach},
		{"KeyedCollection.FlatMap", func(s src) seq {
			return propertyShow2(s.pairs().FlatMap(func(_, v int) pairs { return collect.Of(s.mod(v), v).Keyed() }))
		}, propertyEach},
		{"KeyedCollection.FlipBy", func(s src) seq { return propertyShow2(s.pairs().FlipBy(s.mod)) }, propertyEach},
		{"KeyedCollection.ForPage", func(s src) seq { return propertyShow2(s.pairs().ForPage(2, 2)) }, nil},
		{"KeyedCollection.GroupBy", func(s src) seq { return propertyShow2(s.pairs().GroupBy(s.mod2)) }, propertyEach},
		{"KeyedCollection.IntersectAssocBy", func(s src) seq {
			return propertyShow2(s.pairs().IntersectAssocBy(otherPairs, collect.Identity))
		}, nil},
		{"KeyedCollection.IntersectBy", func(s src) seq { return propertyShow2(s.pairs().IntersectBy(otherPairs, s.mod)) },
			otherPairsFirst},
		{"KeyedCollection.IntersectFunc", func(s src) seq { return propertyShow2(s.pairs().IntersectFunc(otherPairs, eq)) }, nil},
		{"KeyedCollection.IntersectKeys", func(s src) seq { return propertyShow2(s.pairs().IntersectKeys(otherPairs)) }, nil},
		{"KeyedCollection.KeyBy", func(s src) seq { return propertyShow2(s.pairs().KeyBy(s.mod2)) }, propertyEach},
		{"KeyedCollection.Keys", func(s src) seq { return propertyShow(s.pairs().Keys()) }, nil},
		{"KeyedCollection.Map", func(s src) seq { return propertyShow2(s.pairs().Map(s.mod2)) }, propertyEach},
		{"KeyedCollection.MapToGroups", func(s src) seq { return propertyShow2(s.pairs().MapToGroups(s.pair2)) }, propertyEach},
		{"KeyedCollection.MapWithKeys", func(s src) seq { return propertyShow2(s.pairs().MapWithKeys(s.pair2)) }, propertyEach},
		{"KeyedCollection.ModeBy", func(s src) seq { return propertyShow(s.pairs().ModeBy(s.mod2)) }, propertyEach},
		{"KeyedCollection.Multiply", func(s src) seq { return propertyShow2(s.pairs().Multiply(2)) }, nil},
		{"KeyedCollection.MustEnsure", func(s src) seq { return propertyShow2(s.pairs().MustEnsure[int]()) }, nil},
		{"KeyedCollection.Nth", func(s src) seq { return propertyShow2(s.pairs().Nth(2, 1)) }, nil},
		{"KeyedCollection.Nth -3", func(s src) seq { return propertyShow2(s.pairs().Nth(2, -3)) }, nil},
		{"KeyedCollection.Only", func(s src) seq { return propertyShow2(s.pairs().Only(11, 12)) }, nil},
		{"KeyedCollection.Partition", func(s src) seq {
			in, out := s.pairs().Partition(s.isOne2)
			return propertyShow2(in.Concat(out))
		}, propertyEach},
		{"KeyedCollection.PipeThrough", func(s src) seq { return propertyShow2(s.pairs().PipeThrough(odd2, odd2)) }, nil},
		{"KeyedCollection.RandomN of all", func(s src) seq {
			return propertyShow2(propertyMust(s.pairs().RandomN(len(s.values))))
		}, nil},
		{"KeyedCollection.Reject", func(s src) seq { return propertyShow2(s.pairs().Reject(s.isOne2)) }, propertyEach},
		{"KeyedCollection.Remember", func(s src) seq { return propertyShow2(s.pairs().Remember()) }, nil},
		{"KeyedCollection.Replace", func(s src) seq { return propertyShow2(s.pairs().Replace(otherPairs)) }, nil},
		{"KeyedCollection.Reverse", func(s src) seq { return propertyShow2(s.pairs().Reverse()) }, nil},
		{"KeyedCollection.Skip", func(s src) seq { return propertyShow2(s.pairs().Skip(1)) }, nil},
		{"KeyedCollection.SkipUntil", func(s src) seq { return propertyShow2(s.pairs().SkipUntil(s.isOne2)) }, propertyUntil(isOdd)},
		{"KeyedCollection.SkipWhile", func(s src) seq { return propertyShow2(s.pairs().SkipWhile(s.isOne2)) }, propertyUntil(isEven)},
		{"KeyedCollection.Slice", func(s src) seq { return propertyShow2(s.pairs().Slice(1, 2)) }, nil},
		{"KeyedCollection.Slice -2", func(s src) seq { return propertyShow2(s.pairs().Slice(-2, 2)) }, nil},
		{"KeyedCollection.Sliding", func(s src) seq { return propertyShow(s.pairs().Sliding(2, 1)) }, nil},
		{"KeyedCollection.Sliding gap", func(s src) seq { return propertyShow(s.pairs().Sliding(1, 3)) }, nil},
		{"KeyedCollection.SortBy", func(s src) seq { return propertyShow2(s.pairs().SortBy(s.mod2)) }, propertyEach},
		{"KeyedCollection.SortByDesc", func(s src) seq { return propertyShow2(s.pairs().SortByDesc(s.mod2)) }, propertyEach},
		{"KeyedCollection.SortFunc", func(s src) seq {
			return propertyShow2(s.pairs().SortFunc(func(_, a, _, b int) int { return b - a }))
		}, nil},
		{"KeyedCollection.SortKeysBy", func(s src) seq { return propertyShow2(s.pairs().SortKeysBy(s.modKey)) }, propertyEach},
		{"KeyedCollection.SortKeysByDesc", func(s src) seq { return propertyShow2(s.pairs().SortKeysByDesc(s.modKey)) }, propertyEach},
		{"KeyedCollection.SortKeysFunc", func(s src) seq { return propertyShow2(s.pairs().SortKeysFunc(descending)) }, nil},
		{"KeyedCollection.Split", func(s src) seq { return propertyShow(s.pairs().Split(2)) }, nil},
		{"KeyedCollection.SplitIn", func(s src) seq { return propertyShow(s.pairs().SplitIn(2)) }, nil},
		{"KeyedCollection.Take", func(s src) seq { return propertyShow2(s.pairs().Take(2)) }, nil},
		{"KeyedCollection.Take -2", func(s src) seq { return propertyShow2(s.pairs().Take(-2)) }, nil},
		{"KeyedCollection.TakeUntil", func(s src) seq { return propertyShow2(s.pairs().TakeUntil(s.isOne2)) }, propertyUntil(isOdd)},
		{"KeyedCollection.TakeWhile", func(s src) seq { return propertyShow2(s.pairs().TakeWhile(s.notOne2)) }, propertyUntil(isOdd)},
		{"KeyedCollection.TapEach", func(s src) seq {
			return propertyShow2(s.pairs().TapEach(func(_, v int) { s.calls = append(s.calls, v) }))
		}, propertyEach},
		{"KeyedCollection.Union", func(s src) seq { return propertyShow2(s.pairs().Union(otherPairs)) }, nil},
		{"KeyedCollection.UniqueBy", func(s src) seq { return propertyShow2(s.pairs().UniqueBy(s.mod2)) }, propertyEach},
		{"KeyedCollection.Unless", func(s src) seq { return propertyShow2(s.pairs().Unless(false, odd2)) }, nil},
		{"KeyedCollection.Values", func(s src) seq { return propertyShow(s.pairs().Values()) }, nil},
		{"KeyedCollection.When", func(s src) seq { return propertyShow2(s.pairs().When(true, odd2)) }, nil},
		{"KeyedCollection.WhereBetweenBy", func(s src) seq { return propertyShow2(s.pairs().WhereBetweenBy(s.mod2, 1, 2)) }, propertyEach},
		{"KeyedCollection.WhereInBy", func(s src) seq { return propertyShow2(s.pairs().WhereInBy(s.mod2, 1)) }, propertyEach},
		{"KeyedCollection.WhereInstanceOf", func(s src) seq { return propertyShow2(s.pairs().WhereInstanceOf[int]()) }, nil},
		{"KeyedCollection.WhereNotBetweenBy", func(s src) seq {
			return propertyShow2(s.pairs().WhereNotBetweenBy(s.mod2, 1, 2))
		}, propertyEach},
		{"KeyedCollection.WhereNotInBy", func(s src) seq { return propertyShow2(s.pairs().WhereNotInBy(s.mod2, 1)) }, propertyEach},
	}
}

// propertySources is every list of up to most values out of 0, 1 and 2, the
// shortest first.
func propertySources(most int) [][]int {
	all, last := [][]int{nil}, [][]int{nil}
	for range most {
		var longer [][]int
		for _, values := range last {
			for v := range 3 {
				longer = append(longer, append(slices.Clone(values), v))
			}
		}
		all, last = append(all, longer...), longer
	}
	return all
}

// propertyRead reads seq up to the stop-th value, or all of it for -1.
func propertyRead(seq iter.Seq[string], stop int) []string {
	var got []string
	for v := range seq {
		if got = append(got, v); len(got)-1 == stop {
			break
		}
	}
	return got
}

// A read leaves nothing behind for the next: after a whole read, after a read
// that stopped anywhere, and inside another read, a collection yields what it
// yielded before. A second whole read reads the source as often as the first,
// so no method keeps the values. Remember keeps them, and reads nothing then.
func TestPropertyReadsAreIndependent(t *testing.T) {
	for _, m := range propertyMethods() {
		t.Run(m.name, func(t *testing.T) {
			stopped := 0
			for _, values := range propertySources(4) {
				s := &propertySource{values: values, panicAt: -1}
				want := propertyRead(m.build(s), -1)
				for stop := range want {
					if stop < len(want)-1 {
						stopped++
					}
					seq := m.build(s)
					if got := propertyRead(seq, stop); !slices.Equal(got, want[:stop+1]) {
						t.Fatalf("source %v: a read that stops at %d yields %v, want %v", values, stop, got, want[:stop+1])
					}
					if got := propertyRead(seq, -1); !slices.Equal(got, want) {
						t.Fatalf("source %v: after a read that stopped at %d, a read yields %v, want %v", values, stop, got, want)
					}
				}
				seq := m.build(s)
				var reads [2]int
				for i := range reads {
					s.reset(-1)
					if got := propertyRead(seq, -1); !slices.Equal(got, want) {
						t.Fatalf("source %v: whole read %d yields %v, want %v", values, i+1, got, want)
					}
					reads[i] = s.reads
				}
				again := reads[0]
				if strings.HasSuffix(m.name, ".Remember") {
					again = 0
				}
				if reads[1] != again {
					t.Fatalf("source %v: the second whole read reads %d values, want %d", values, reads[1], again)
				}
				seq = m.build(s)
				var outer []string
				for v := range seq {
					outer = append(outer, v)
					if got := propertyRead(seq, -1); !slices.Equal(got, want) {
						t.Fatalf("source %v: a read inside another yields %v, want %v", values, got, want)
					}
				}
				if !slices.Equal(outer, want) {
					t.Fatalf("source %v: a read with another inside yields %v, want %v", values, outer, want)
				}
			}
			if stopped == 0 {
				t.Error("no read stopped before the last value")
			}
		})
	}
}

// A method calls its function once for each value it read, in order, and on no
// value it did not read, wherever the consumer stops.
func TestPropertyFunctionsAreCalledOnce(t *testing.T) {
	for _, m := range propertyMethods() {
		if m.calls == nil {
			continue
		}
		t.Run(m.name, func(t *testing.T) {
			called := 0
			for _, values := range propertySources(4) {
				s := &propertySource{values: values, panicAt: -1}
				all := len(propertyRead(m.build(s), -1))
				for stop := -1; stop < all; stop++ {
					s.reset(-1)
					propertyRead(m.build(s), stop)
					called += len(s.calls)
					if want := m.calls(slices.Clone(values[:s.reads])); !slices.Equal(s.calls, want) {
						t.Fatalf("source %v, stop %d: the function was called with %v, want %v", values, stop, s.calls, want)
					}
				}
			}
			if called == 0 {
				t.Error("the function was never called")
			}
		})
	}
}

// A panic of the source comes out of the read as it is, after no value that a
// whole read would not yield, and the next read is a whole one. A method that
// reads when it is called panics then, and its next call is whole. Remember is
// left out: it keeps the panic, which TestRememberAfterPanic checks.
func TestPropertySourcePanicsComeOut(t *testing.T) {
	for _, m := range propertyMethods() {
		if strings.HasSuffix(m.name, ".Remember") {
			continue
		}
		t.Run(m.name, func(t *testing.T) {
			panicked := 0
			for _, values := range propertySources(4) {
				s := &propertySource{values: values, panicAt: -1}
				want := propertyRead(m.build(s), -1)
				for at := range values {
					s.reset(at)
					var seq iter.Seq[string]
					got, r := propertyReadPanic(func() iter.Seq[string] {
						seq = m.build(s)
						return seq
					})
					switch {
					case r == nil && !slices.Equal(got, want):
						t.Fatalf("source %v: the panic of read %d is lost, and the read yields %v, want %v", values, at, got, want)
					case r != nil && r != any(errProperty):
						t.Fatalf("source %v: the panic of read %d came out as %v", values, at, r)
					case len(got) > len(want) || !slices.Equal(got, want[:len(got)]):
						t.Fatalf("source %v: before the panic of read %d it yields %v, want a start of %v", values, at, got, want)
					}
					if r != nil {
						panicked++
					}
					s.reset(-1)
					if seq == nil {
						seq = m.build(s)
					}
					if got := propertyRead(seq, -1); !slices.Equal(got, want) {
						t.Fatalf("source %v: after the panic of read %d, a read yields %v, want %v", values, at, got, want)
					}
				}
			}
			if panicked == 0 {
				t.Error("no read reached the panic of the source")
			}
		})
	}
}

// propertyReadPanic calls build and reads all of what it returns. It returns
// what that yielded, and the value that either of the two panicked with.
func propertyReadPanic(build func() iter.Seq[string]) (got []string, panicked any) {
	defer func() { panicked = recover() }()
	for v := range build() {
		got = append(got, v)
	}
	return got, nil
}

// Every method that returns a collection, alone or with something else, has a
// row in propertyMethods, so a new one cannot be left out.
func TestPropertyMethodsAreAll(t *testing.T) {
	exceptions := map[string]bool{
		// The order differs from one read to the next. TestShuffleKeepsNothing
		// checks its reads.
		"Collection.Shuffle": true, "KeyedCollection.Shuffle": true,
	}
	rows := map[string]bool{}
	for _, m := range propertyMethods() {
		name, _, _ := strings.Cut(m.name, " ")
		rows[name] = true
	}
	files, err := filepath.Glob("../../*.go")
	if err != nil {
		t.Fatal(err)
	}
	found := 0
	for _, file := range files {
		if strings.HasSuffix(file, "_test.go") {
			continue
		}
		f, err := parser.ParseFile(token.NewFileSet(), file, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, d := range f.Decls {
			fn, ok := d.(*ast.FuncDecl)
			if !ok || fn.Recv == nil || !fn.Name.IsExported() || fn.Type.Results == nil {
				continue
			}
			on := propertyTypeName(fn.Recv.List[0].Type)
			returns := slices.ContainsFunc(fn.Type.Results.List, func(r *ast.Field) bool {
				return propertyTypeName(r.Type) != ""
			})
			if on == "" || !returns {
				continue
			}
			found++
			if name := on + "." + fn.Name.Name; !rows[name] && !exceptions[name] {
				t.Errorf("propertyMethods has no row for %s", name)
			}
		}
	}
	if want := len(rows) + len(exceptions); found != want {
		t.Errorf("the package has %d methods that return a collection, and propertyMethods and its exceptions %d", found, want)
	}
}

// propertyTypeName is Collection or KeyedCollection for an instance of it,
// and empty for any other type.
func propertyTypeName(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.IndexExpr:
		e = x.X
	case *ast.IndexListExpr:
		e = x.X
	}
	if id, ok := e.(*ast.Ident); ok && (id.Name == "Collection" || id.Name == "KeyedCollection") {
		return id.Name
	}
	return ""
}
