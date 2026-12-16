package collect_test

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleOf() {
	values := []int{1, 2, 3}
	c := collect.Of(values...)
	values[0] = 100 // Of copied values, so c does not change.

	fmt.Println(c.All())
	fmt.Println(collect.Of("a", "b").All())
	// Output:
	// [1 2 3]
	// [a b]
}

func ExampleFromSlice() {
	values := []int{1, 2, 3}
	c := collect.FromSlice(values)
	values[0] = 100 // FromSlice did not copy, so the next read sees it.

	fmt.Println(c.All())
	// Output: [100 2 3]
}

func ExampleFromSeq() {
	naturals := func(yield func(int) bool) {
		for i := 1; ; i++ {
			if !yield(i) {
				return
			}
		}
	}

	squares := collect.FromSeq(naturals).
		Map(func(n int) int { return n * n }).
		Take(5).
		All()

	fmt.Println(squares)
	// Output: [1 4 9 16 25]
}

func ExampleFromSeq2() {
	c := collect.FromSeq2(slices.All([]string{"a", "b"}))

	for k, v := range c.Seq() {
		fmt.Println(k, v)
	}
	// Output:
	// 0 a
	// 1 b
}

func ExampleFromMap() {
	c := collect.FromMap(map[string]int{"apple": 3, "banana": 5})

	fmt.Println(c.Values().SumBy(collect.Identity), c.Count())
	// Output: 8 2
}

func ExampleIdentity() {
	c := collect.Of(3, 1, 2)

	fmt.Println(c.SumBy(collect.Identity))
	fmt.Println(c.SortBy(collect.Identity).All())
	// Output:
	// 6
	// [1 2 3]
}

func TestOfIsReusable(t *testing.T) {
	c := collect.Of(1, 2, 3).Map(func(v int) int { return v * 10 })
	assertEqual(t, c.All(), []int{10, 20, 30})
	assertEqual(t, c.All(), []int{10, 20, 30})
}

func TestFromNil(t *testing.T) {
	assertEqual(t, collect.FromSlice[int](nil).All(), nil)
	assertEqual(t, collect.FromSeq[int](nil).All(), nil)
	if n := collect.FromSeq2[int, int](nil).Count(); n != 0 {
		t.Errorf("FromSeq2(nil) has %d pairs, want 0", n)
	}
	if n := collect.FromMap[string, int](nil).Count(); n != 0 {
		t.Errorf("FromMap(nil) has %d pairs, want 0", n)
	}
}

// FromMap does not copy: a read sees the map as it is then.
func TestFromMapReadsWithNoCopy(t *testing.T) {
	m := map[string]int{"a": 1}
	c := collect.FromMap(m)
	m["b"] = 2
	if got := c.ToMap(); !maps.Equal(got, m) {
		t.Errorf("All() = %v, want %v", got, m)
	}
}

// The zero value is a nil function. Every method checks for it before it
// ranges over the receiver, since a range over a nil function panics.
func TestZeroValues(t *testing.T) {
	var c collect.Collection[int]
	var k collect.KeyedCollection[string, int]
	one, oneKeyed := collect.Of(1), collect.Of(1).KeyBy(strconv.Itoa)
	isOne := func(v int) bool { return v == 1 }
	keep := func(v int) (int, bool) { return v, true }
	keyedIsOne := func(_ string, v int) bool { return v == 1 }
	keyedKeep := func(_ string, v int) (int, bool) { return v, true }
	eq := func(a, b int) bool { return a == b }
	for name, n := range map[string]int{
		"Count":                  c.Count(),
		"Seq":                    collect.FromSeq(c.Seq()).Count(),
		"CountBy":                c.CountBy(collect.Identity).Count(),
		"CrossJoin":              c.CrossJoin(one).Count(),
		"DiffBy":                 c.DiffBy(one, collect.Identity).Count(),
		"DiffFunc":               c.DiffFunc(one, eq).Count(),
		"DuplicatesBy":           c.DuplicatesBy(collect.Identity).Count(),
		"Entries":                c.Entries().Count(),
		"Filter":                 c.Filter(isOne).Count(),
		"FilterMap":              c.FilterMap(keep).Count(),
		"FlatMap":                c.FlatMap(func(int) collect.Collection[int] { return one }).Count(),
		"GroupBy":                c.GroupBy(collect.Identity).Count(),
		"IntersectBy":            c.IntersectBy(one, collect.Identity).Count(),
		"IntersectFunc":          c.IntersectFunc(one, eq).Count(),
		"KeyBy":                  c.KeyBy(collect.Identity).Count(),
		"Keyed":                  c.Keyed().Count(),
		"Map":                    c.Map(strconv.Itoa).Count(),
		"MapToGroups":            c.MapToGroups(func(v int) (int, int) { return v, v }).Count(),
		"MapWithKeys":            c.MapWithKeys(func(v int) (int, int) { return v, v }).Count(),
		"ModeBy":                 c.ModeBy(collect.Identity).Count(),
		"MustEnsure":             c.MustEnsure[int]().Count(),
		"Remember":               c.Remember().Count(),
		"Skip":                   c.Skip(1).Count(),
		"SkipWhile":              c.SkipWhile(isOne).Count(),
		"Sliding":                c.Sliding(2, 1).Count(),
		"SortBy":                 c.SortBy(collect.Identity).Count(),
		"SortByDesc":             c.SortByDesc(collect.Identity).Count(),
		"Take":                   c.Take(1).Count(),
		"Take(-1)":               c.Take(-1).Count(),
		"TakeUntil":              c.TakeUntil(isOne).Count(),
		"UniqueBy":               c.UniqueBy(collect.Identity).Count(),
		"WhereInstanceOf":        c.WhereInstanceOf[int]().Count(),
		"keyed Count":            k.Count(),
		"keyed Seq":              collect.FromSeq2(k.Seq()).Count(),
		"keyed CountBy":          k.CountBy(collect.Key).Count(),
		"keyed DiffAssocBy":      k.DiffAssocBy(oneKeyed, collect.Identity).Count(),
		"keyed DiffBy":           k.DiffBy(oneKeyed, collect.Identity).Count(),
		"keyed DiffFunc":         k.DiffFunc(oneKeyed, eq).Count(),
		"keyed DiffKeys":         k.DiffKeys(oneKeyed).Count(),
		"keyed DuplicatesBy":     k.DuplicatesBy(collect.Value).Count(),
		"keyed Entries":          k.Entries().Count(),
		"keyed Filter":           k.Filter(keyedIsOne).Count(),
		"keyed FilterMap":        k.FilterMap(keyedKeep).Count(),
		"keyed FlatMap":          k.FlatMap(func(string, int) collect.KeyedCollection[string, int] { return oneKeyed }).Count(),
		"keyed FlipBy":           k.FlipBy(collect.Identity).Count(),
		"keyed GroupBy":          k.GroupBy(collect.Key).Count(),
		"keyed IntersectAssocBy": k.IntersectAssocBy(oneKeyed, collect.Identity).Count(),
		"keyed IntersectBy":      k.IntersectBy(oneKeyed, collect.Identity).Count(),
		"keyed IntersectFunc":    k.IntersectFunc(oneKeyed, eq).Count(),
		"keyed IntersectKeys":    k.IntersectKeys(oneKeyed).Count(),
		"keyed KeyBy":            k.KeyBy(collect.Key).Count(),
		"keyed Keys":             k.Keys().Count(),
		"keyed Map":              k.Map(collect.Value).Count(),
		"keyed MapToGroups":      k.MapToGroups(func(s string, v int) (string, int) { return s, v }).Count(),
		"keyed MapWithKeys":      k.MapWithKeys(func(s string, v int) (string, int) { return s, v }).Count(),
		"keyed ModeBy":           k.ModeBy(collect.Value).Count(),
		"keyed MustEnsure":       k.MustEnsure[int]().Count(),
		"keyed Only":             k.Only("1").Count(),
		"keyed Remember":         k.Remember().Count(),
		"keyed Skip":             k.Skip(1).Count(),
		"keyed SkipWhile":        k.SkipWhile(keyedIsOne).Count(),
		"keyed Sliding":          k.Sliding(2, 1).Count(),
		"keyed SortBy":           k.SortBy(collect.Value).Count(),
		"keyed SortByDesc":       k.SortByDesc(collect.Value).Count(),
		"keyed Take":             k.Take(1).Count(),
		"keyed Take(-1)":         k.Take(-1).Count(),
		"keyed TakeUntil":        k.TakeUntil(keyedIsOne).Count(),
		"keyed UniqueBy":         k.UniqueBy(collect.Value).Count(),
		"keyed Values":           k.Values().Count(),
		"keyed WhereInstanceOf":  k.WhereInstanceOf[int]().Count(),
	} {
		if n != 0 {
			t.Errorf("%s of a zero collection has %d values, want 0", name, n)
		}
	}
}

func ExampleValue() {
	prices := collect.FromMap(map[string]int{"desk": 200, "chair": 100})

	fmt.Println(prices.SumBy(collect.Value))
	// Output: 300
}

func ExampleKey() {
	c := collect.FromMap(map[string]int{"b": 2, "a": 1, "c": 3}).SortBy(collect.Key)

	fmt.Println(c.Keys().All())
	// Output: [a b c]
}

// Every source that reads the same values each time gives the same result
// to each read of a chain, with no Remember.
func TestReusableSources(t *testing.T) {
	chain := func(c collect.Collection[int]) []int {
		return c.
			Filter(func(v int) bool { return v != 3 }).
			Map(func(v int) int { return v * 10 }).
			SortByDesc(collect.Identity).
			Chunk(2).
			FlatMap(collect.Identity).
			All()
	}
	combined, err := collect.Combine(collect.Of("a", "b", "c", "d"), collect.Of(1, 2, 3, 4))
	if err != nil {
		t.Fatal(err)
	}
	for name, c := range map[string]collect.Collection[int]{
		"Of":        collect.Of(1, 2, 3, 4),
		"FromSlice": collect.FromSlice([]int{1, 2, 3, 4}),
		"FromMap":   collect.FromMap(map[string]int{"a": 1, "b": 2, "c": 3, "d": 4}).Values(),
		"FromSeq":   collect.FromSeq(slices.Values([]int{1, 2, 3, 4})),
		"Range":     collect.Range(1, 4),
		"Times":     collect.Times(4, collect.Identity[int]),
		"Combine":   combined.Values(),
		"Eager":     readOnceSource(1, 2, 3, 4).Eager(),
		"Remember":  readOnceSource(1, 2, 3, 4).Remember(),
	} {
		t.Run(name, func(t *testing.T) {
			for range 3 {
				assertEqual(t, chain(c), []int{40, 20, 10})
			}
		})
	}
}

// Each read of a chain reads its source again: nothing is kept between
// reads but by Remember, Eager and Partition.
func TestEachReadReadsTheSource(t *testing.T) {
	starts := 0
	source := collect.FromSeq(func(yield func(int) bool) {
		starts++
		for _, v := range []int{1, 2, 3} {
			if !yield(v) {
				return
			}
		}
	})
	chain := source.Map(func(v int) int { return v * 2 }).Filter(func(v int) bool { return v > 2 })
	chain.All()
	chain.All()
	if starts != 2 {
		t.Errorf("two reads started the source %d times, want 2", starts)
	}
	kept := chain.Remember()
	kept.All()
	kept.All()
	if starts != 3 {
		t.Errorf("two reads of Remember started the source %d more times, want 1", starts-2)
	}
}

// A source that can be read once is empty on its second read, unless
// Remember or Eager keeps it.
func TestSingleUseSource(t *testing.T) {
	c := readOnceSource(1, 2)
	assertEqual(t, c.All(), []int{1, 2})
	assertEqual(t, c.All(), nil)
	kept := readOnceSource(1, 2).Remember()
	assertEqual(t, kept.All(), []int{1, 2})
	assertEqual(t, kept.All(), []int{1, 2})
	eager := readOnceSource(1, 2).Eager()
	assertEqual(t, eager.All(), []int{1, 2})
	assertEqual(t, eager.All(), []int{1, 2})
}

func ExampleFromEntries() {
	entries := collect.Of(collect.E("a", 1), collect.E("b", 2))

	fmt.Println(collect.FromEntries(entries).ToMap())
	// Output: map[a:1 b:2]
}

func TestFromEntriesUndoesEntries(t *testing.T) {
	k := keyedOf([]string{"b", "a", "b"}, []int{1, 2, 3})
	assertPairs(t, collect.FromEntries(k.Entries()), []string{"b", "a", "b"}, []int{1, 2, 3})
	assertStopsEarly2(t, collect.FromEntries(endlessSource().Keyed().Entries()).Seq())
}

func ExampleE() {
	fmt.Println(collect.E("a", 1))
	// Output: {a 1}
}

func ExampleTA() {
	fmt.Println(collect.Of(1, 2).Zip2(collect.Of("a", "b")).Map(collect.TA).All())
	// Output: [1 2]
}

func ExampleTB() {
	fmt.Println(collect.Of(1, 2).Zip2(collect.Of("a", "b")).Map(collect.TB).All())
	// Output: [a b]
}

func ExampleTC() {
	fmt.Println(collect.Of(1, 2).Zip3(collect.Of("a", "b"), collect.Of(true, false)).Map(collect.TC).All())
	// Output: [true false]
}

func ExampleTD() {
	fmt.Println(collect.Of(1, 2).Zip4(collect.Of("a", "b"), collect.Of(true, false), collect.Of(1.5, 2.5)).Map(collect.TD).All())
	// Output: [1.5 2.5]
}

func ExampleTE() {
	fmt.Println(collect.Of(1, 2).Zip5(collect.Of("a", "b"), collect.Of(true, false), collect.Of(1.5, 2.5), collect.Of(3, 4)).Map(collect.TE).All())
	// Output: [3 4]
}

func ExampleT2() {
	fmt.Println(collect.Of(collect.T2(1, "a"), collect.T2(2, "b")).All())
	// Output: [{1 a} {2 b}]
}

func ExampleT3() {
	fmt.Println(collect.T3(1, "a", true))
	// Output: {1 a true}
}

func ExampleT4() {
	fmt.Println(collect.T4(1, "a", true, 1.5))
	// Output: {1 a true 1.5}
}

func ExampleT5() {
	t := collect.T5(1, "a", true, 1.5, 'x')
	fmt.Println(t.A, t.B, t.C, t.D, string(t.E))
	// Output: 1 a true 1.5 x
}

// Each getter works on every tuple that has its field.
func TestTupleGetters(t *testing.T) {
	t2, t3 := collect.T2(1, 2), collect.T3(1, 2, 3)
	t4, t5 := collect.T4(1, 2, 3, 4), collect.T5(1, 2, 3, 4, 5)
	assertEqual(t, []int{collect.TA(t2), collect.TA(t3), collect.TA(t4), collect.TA(t5)}, []int{1, 1, 1, 1})
	assertEqual(t, []int{collect.TB(t2), collect.TB(t3), collect.TB(t4), collect.TB(t5)}, []int{2, 2, 2, 2})
	assertEqual(t, []int{collect.TC(t3), collect.TC(t4), collect.TC(t5)}, []int{3, 3, 3})
	assertEqual(t, []int{collect.TD(t4), collect.TD(t5)}, []int{4, 4})
	assertEqual(t, []int{collect.TE(t5)}, []int{5})
}

// A chain of the small methods inlines into one loop, so it allocates
// nothing. Coverage counters push the methods past the compiler's inlining
// budget, so the test runs only without -cover, which CI does in a step of
// its own.
func TestChainsDoNotAllocate(t *testing.T) {
	if testing.CoverMode() != "" {
		t.Skip("coverage counters stop the inlining")
	}
	xs := []int{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
	odd := func(v int) bool { return v%2 == 1 }
	double := func(v int) int { return v * 2 }
	for name, chain := range map[string]func(){
		"Filter.Map.Count": func() { _ = collect.FromSlice(xs).Filter(odd).Map(double).Count() },
		"Filter.Map.First": func() { _, _ = collect.FromSlice(xs).Filter(odd).Map(double).First() },
		"Filter.Map.SumBy": func() { _ = collect.FromSlice(xs).Filter(odd).Map(double).SumBy(collect.Identity) },
		"Map.Reduce": func() {
			_ = collect.FromSlice(xs).Map(double).Reduce(func(acc, v int) int { return acc + v }, 0)
		},
		"Keyed.Filter.Values.Count": func() {
			_ = collect.FromSlice(xs).Keyed().Filter(func(_, v int) bool { return odd(v) }).Values().Count()
		},
	} {
		if n := testing.AllocsPerRun(10, chain); n != 0 {
			t.Errorf("%s allocates %v times, want 0", name, n)
		}
	}
}

// Every method ranges over its receiver only behind a nil check, since the
// zero value is a nil function, and a range over one panics. Coverage does
// not show a missing check, which has no branch to leave uncovered, so this
// reads the source. A method does not range over its receiver's Seq() either,
// which hides the function from the compiler's inlining.
func TestRangesOverReceiverBehindNilCheck(t *testing.T) {
	fset := token.NewFileSet()
	names, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	checked := 0
	for _, name := range names {
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		f, err := parser.ParseFile(fset, name, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, decl := range f.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Recv == nil || len(fn.Recv.List[0].Names) == 0 || fn.Body == nil {
				continue
			}
			recv := fn.Recv.List[0].Names[0].Name
			collectionTestWalkRanges(fn.Body, recv, nil, func(r *ast.RangeStmt, guarded bool) {
				checked++
				if !guarded {
					t.Errorf("%s: %s ranges over %s with no nil check before", fset.Position(r.Pos()), fn.Name.Name, recv)
				}
			}, func(r *ast.RangeStmt) {
				t.Errorf("%s: %s ranges over %s.Seq(); range over %s behind a nil check", fset.Position(r.Pos()), fn.Name.Name, recv, recv)
			})
		}
	}
	if checked < 100 {
		t.Errorf("checked %d ranges over a receiver, want at least 100", checked)
	}
}

// collectionTestWalkRanges calls found for each range over recv in n, with
// whether a nil check guards it, and seq for each range over recv.Seq().
// guarded is the stack of blocks that are inside if recv != nil.
func collectionTestWalkRanges(n ast.Node, recv string, guarded []bool, found func(*ast.RangeStmt, bool), seq func(*ast.RangeStmt)) {
	isRecv := func(e ast.Expr) bool {
		id, ok := e.(*ast.Ident)
		return ok && id.Name == recv
	}
	nilCheck := func(s ast.Stmt, op token.Token) (*ast.IfStmt, bool) {
		is, ok := s.(*ast.IfStmt)
		if !ok || is.Init != nil {
			return nil, false
		}
		b, ok := is.Cond.(*ast.BinaryExpr)
		if !ok || b.Op != op || !isRecv(b.X) {
			return nil, false
		}
		nilID, ok := b.Y.(*ast.Ident)
		return is, ok && nilID.Name == "nil"
	}
	block, ok := n.(*ast.BlockStmt)
	if !ok {
		ast.Inspect(n, func(m ast.Node) bool {
			if b, ok := m.(*ast.BlockStmt); ok {
				collectionTestWalkRanges(b, recv, guarded, found, seq)
				return false
			}
			return true
		})
		return
	}
	inGuard := len(guarded) > 0 && guarded[len(guarded)-1]
	returned := false // An earlier if recv == nil { return } in this block.
	for _, s := range block.List {
		if is, ok := nilCheck(s, token.EQL); ok && len(is.Body.List) == 1 {
			if _, ok := is.Body.List[0].(*ast.ReturnStmt); ok {
				returned = true
				continue
			}
		}
		if is, ok := nilCheck(s, token.NEQ); ok {
			collectionTestWalkRanges(is.Body, recv, append(guarded, true), found, seq)
			if is.Else != nil {
				collectionTestWalkRanges(is.Else, recv, append(guarded, false), found, seq)
			}
			continue
		}
		if r, ok := s.(*ast.RangeStmt); ok {
			if isRecv(r.X) {
				found(r, inGuard || returned)
			}
			if call, ok := r.X.(*ast.CallExpr); ok {
				if sel, ok := call.Fun.(*ast.SelectorExpr); ok && sel.Sel.Name == "Seq" && isRecv(sel.X) {
					seq(r)
				}
			}
		}
		// A closure is a new body: an outer check guards it, as the
		// receiver never changes.
		collectionTestWalkRanges(s, recv, append(guarded, inGuard || returned), found, seq)
	}
}
