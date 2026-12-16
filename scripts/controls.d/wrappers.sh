# The controls of the wrapper methods (WhereInBy, WhereNotInBy, WhereBetweenBy,
# WhereNotBetweenBy, Except, Only, TapEach, FlipBy, Entries, WhereInstanceOf,
# FlatMap, ForPage, When, Unless, PipeThrough, Pipe) and of the group methods
# that were left (DuplicatesBy, Nth, Sliding). Sourced by scripts/controls.sh,
# which has control. The test of the world wrappers is run alone, so that a
# control is caught by it.
wrappers_test=(go test -tags leanmodel -count=1 -run '^TestGoAgreesWithLeanWrappers$' ./internal/leanmodel/)

# The filters in disguise: what they keep, and which keys count.
control "wrappers: WhereInBy keeps what is not in the keys" where_in_by.go \
    's/_, ok := set\[f\(v\)\]\n\t\treturn ok/_, ok := set[f(v)]\n\t\treturn !ok/' \
    "${wrappers_test[@]}"
control "wrappers: keyed WhereInBy keeps what is not in the keys" where_in_by.go \
    's/_, ok := set\[f\(k, v\)\]\n\t\treturn ok/_, ok := set[f(k, v)]\n\t\treturn !ok/' \
    "${wrappers_test[@]}"
control "wrappers: WhereInBy forgets its first key" where_in_by.go \
    's/for _, k := range keys \{/for _, k := range keys[min(1, len(keys)):] {/' \
    "${wrappers_test[@]}"
control "wrappers: WhereNotInBy keeps what is in the keys" where_not_in_by.go \
    's/return c\.Reject\(func\(v T\) bool \{/return c.Filter(func(v T) bool {/' \
    "${wrappers_test[@]}"
control "wrappers: keyed WhereNotInBy keeps what is in the keys" where_not_in_by.go \
    's/return c\.Reject\(func\(k K, v V\) bool \{/return c.Filter(func(k K, v V) bool {/' \
    "${wrappers_test[@]}"
control "wrappers: WhereNotInBy forgets its last key" where_not_in_by.go \
    's/for _, k := range keys \{/for _, k := range keys[:max(len(keys)-1, 0)] {/' \
    "${wrappers_test[@]}"
control "wrappers: WhereBetweenBy leaves out the high end" where_between_by.go \
    's/cmp\.Compare\(k, high\) <= 0/cmp.Compare(k, high) < 0/' \
    "${wrappers_test[@]}"
control "wrappers: keyed WhereBetweenBy leaves out the low end" where_between_by.go \
    's/cmp\.Compare\(e, low\) >= 0/cmp.Compare(e, low) > 0/' \
    "${wrappers_test[@]}"
control "wrappers: WhereNotBetweenBy leaves out the low end" where_not_between_by.go \
    's/cmp\.Compare\(k, low\) >= 0/cmp.Compare(k, low) > 0/' \
    "${wrappers_test[@]}"
control "wrappers: keyed WhereNotBetweenBy keeps what is between" where_not_between_by.go \
    's/return c\.Reject\(func\(k K, v V\) bool \{/return c.Filter(func(k K, v V) bool {/' \
    "${wrappers_test[@]}"
control "wrappers: Except keeps the keys it is given" except.go \
    's/return c\.Reject\(func\(k K, _ V\) bool \{/return c.Filter(func(k K, _ V) bool {/' \
    "${wrappers_test[@]}"
control "wrappers: Except forgets its first key" except.go \
    's/for _, k := range keys \{/for _, k := range keys[min(1, len(keys)):] {/' \
    "${wrappers_test[@]}"

# Only stops as soon as it has every key, and reads nothing for no keys.
control "wrappers: Only reads on after it has every key" only.go \
    's/if delete\(wanted, k\); len\(wanted\) == 0 \{/if delete(wanted, k); false {/' \
    "${wrappers_test[@]}"
control "wrappers: Only yields every pair of a key" only.go \
    's/if delete\(wanted, k\); len\(wanted\) == 0 \{/if len(wanted) == 0 {/' \
    "${wrappers_test[@]}"
control "wrappers: Only reads the source for no keys" only.go \
    's/if len\(wanted\) == 0 \{\n\t\t\treturn\n\t\t\}\n\t\tif c == nil/if c == nil/' \
    "${wrappers_test[@]}"
control "wrappers: Only forgets its first key" only.go \
    's/for _, k := range keys \{/for _, k := range keys[min(1, len(keys)):] {/' \
    "${wrappers_test[@]}"

# The methods that map: the call is once for each value, before the yield.
control "wrappers: TapEach calls its function twice" tap_each.go \
    's/f\(v\)\n\t\treturn v/f(v)\n\t\tf(v)\n\t\treturn v/' \
    "${wrappers_test[@]}"
control "wrappers: keyed TapEach calls its function twice" tap_each.go \
    's/f\(k, v\)\n\t\treturn v/f(k, v)\n\t\tf(k, v)\n\t\treturn v/' \
    "${wrappers_test[@]}"
control "wrappers: FlipBy goes on after yield returns false" flip_by.go \
    's/if !yield\(f\(v\), k\) \{\n\t\t\t\treturn\n\t\t\t\}/_ = yield(f(v), k)/' \
    "${wrappers_test[@]}"
control "wrappers: Entries counts from one" entries.go \
    's/i := 0\n\t\tif c == nil \{/i := 1\n\t\tif c == nil {/' \
    "${wrappers_test[@]}"
control "wrappers: keyed Entries goes on after yield returns false" entries.go \
    's/if !yield\(E\(Entry\[K, V\]\{k, v\}\)\) \{\n\t\t\t\treturn\n\t\t\t\}/_ = yield(E(Entry[K, V]{k, v}))/' \
    "${wrappers_test[@]}"
control "wrappers: WhereInstanceOf stops at the first value of another type" where_instance_of.go \
    's/if u, ok := any\(v\)\.\(U\); ok && !yield\(u\) \{/if u, ok := any(v).(U); !ok || !yield(u) {/' \
    "${wrappers_test[@]}"
control "wrappers: keyed WhereInstanceOf stops at the first value of another type" where_instance_of.go \
    's/ok && !yield\(k, u\)/!ok || !yield(k, u)/' \
    "${wrappers_test[@]}"
control "wrappers: FlatMap goes on after yield returns false" flat_map.go \
    's/if !yield\(u\) \{\n\t\t\t\t\treturn/if !yield(u) {\n\t\t\t\t\tbreak/' \
    "${wrappers_test[@]}"
control "wrappers: keyed FlatMap goes on after yield returns false" flat_map.go \
    's/if !yield\(k2, u\) \{\n\t\t\t\t\treturn/if !yield(k2, u) {\n\t\t\t\t\tbreak/' \
    "${wrappers_test[@]}"

# ForPage: an offset that wraps or clamps wrongly.
control "wrappers: ForPage multiplies without a clamp" for_page.go \
    's/return c\.Slice\(forPageOffset\(page, perPage\), perPage\)/return c.Slice((page-1)*perPage, perPage)/' \
    "${wrappers_test[@]}"
control "wrappers: ForPage counts a negative page and a negative size as nothing" for_page.go \
    's/if page < 1 != \(perPage < 0\) \{/if page < 1 {/' \
    "${wrappers_test[@]}"
control "wrappers: ForPage does not clamp the page after math.MinInt" for_page.go \
    's/page == math\.MinInt \|\| a < 0/page == math.MinInt/' \
    "${wrappers_test[@]}"
control "wrappers: ForPage clamps every negative size of a page before the first" for_page.go \
    's/if b < 0 \{\n\t\t\tb = math\.MaxInt/if b >= 0 {\n\t\t\tb = math.MaxInt/' \
    "${wrappers_test[@]}"
control "wrappers: ForPage does not clamp a product" for_page.go \
    's/if a > math\.MaxInt\/b \{\n\t\treturn math\.MaxInt\n\t\}\n//' \
    "${wrappers_test[@]}"
control "wrappers: keyed ForPage starts a page late" for_page.go \
    's/(KeyedCollection\[K, V\]\) ForPage.*\n\treturn c\.Slice\()forPageOffset\(page, perPage\)/$1forPageOffset(page, perPage)+1/' \
    "${wrappers_test[@]}"

# Nth and Sliding: the arguments, and the values they pick.
control "wrappers: Nth takes a step of 0" nth.go \
    's/if step < 1 \{/if step < 0 {/' \
    "${wrappers_test[@]}"
control "wrappers: Nth keeps the values before the offset step" nth.go \
    's/return i%step == 0 \}\)/return i%step == step-1 })/' \
    "${wrappers_test[@]}"
control "wrappers: Nth does not take the last values for a negative offset" nth.go \
    's/if offset < 0 \{\n\t\tfrom = c\.Take\(offset\)\n\t\}\n\treturn from\.Keyed/if offset < 0 {\n\t\tfrom = c.Skip(0)\n\t}\n\treturn from.Keyed/' \
    "${wrappers_test[@]}"
control "wrappers: keyed Nth counts from one" nth.go \
    's/i := 0\n\t\tfor k, v := range from\.Seq\(\) \{/i := 1\n\t\tfor k, v := range from.Seq() {/' \
    "${wrappers_test[@]}"
control "wrappers: keyed Nth takes a step of 0" nth.go \
    's/(KeyedCollection\[K, V\]\) Nth.*\n\tif step < )1 \{/${1}0 {/' \
    "${wrappers_test[@]}"
control "wrappers: Sliding takes a step of 0" sliding.go \
    's/if size < 1 \|\| step < 1 \{/if size < 1 {/' \
    "${wrappers_test[@]}"
control "wrappers: Sliding yields a window that it changes after" sliding.go \
    's/C\(Of\(window\.\.\.\)\)/C(FromSlice(window))/' \
    "${wrappers_test[@]}"
control "wrappers: Sliding skips one value too many after a window" sliding.go \
    's/window, skip = window\[:0\], step-size\n/window, skip = window[:0], step-size+1\n/' \
    "${wrappers_test[@]}"
control "wrappers: Sliding moves on one value too few" sliding.go \
    's/window = append\(window\[:0\], window\[step:\]\.\.\.\)/window = append(window[:0], window[step-1:]...)/' \
    "${wrappers_test[@]}"
control "wrappers: Sliding yields a window one value long too soon" sliding.go \
    's/len\(window\) < size \{/len(window) < size-1 {/' \
    "${wrappers_test[@]}"
control "wrappers: keyed Sliding moves on one pair too few" sliding.go \
    's/vs = append\(ks\[:0\], ks\[step:\]\.\.\.\), append\(vs\[:0\], vs\[step:\]\.\.\.\)/vs = append(ks[:0], ks[step:]...), append(vs[:0], vs[step-1:]...)/' \
    "${wrappers_test[@]}"
control "wrappers: keyed Sliding does not clear after a window" sliding.go \
    's/ks, vs, skip = ks\[:0\], vs\[:0\], step-size/ks, vs, skip = ks[:0], vs, step-size/' \
    "${wrappers_test[@]}"

# DuplicatesBy yields from the second time of a key.
control "wrappers: DuplicatesBy yields the first value of a key" duplicates_by.go \
    's/seen\[k\] = struct\{\}\{\}\n\t\t\t\tcontinue/seen[k] = struct{}{}/' \
    "${wrappers_test[@]}"
control "wrappers: DuplicatesBy yields what it has not seen" duplicates_by.go \
    's/if _, ok := seen\[k\]; !ok \{/if _, ok := seen[k]; ok {/' \
    "${wrappers_test[@]}"
control "wrappers: keyed DuplicatesBy yields what it has not seen" duplicates_by.go \
    's/if _, ok := seen\[e\]; !ok \{/if _, ok := seen[e]; ok {/' \
    "${wrappers_test[@]}"
control "wrappers: keyed DuplicatesBy forgets what it has seen" duplicates_by.go \
    's/seen\[e\] = struct\{\}\{\}\n\t\t\t\tcontinue/continue/' \
    "${wrappers_test[@]}"

# When, Unless, PipeThrough and Pipe apply what they are given.
control "wrappers: When applies its function when the condition is false" when.go \
    's/if cond \{\n\t\treturn f\(c\)\n\t\}\n\treturn c/if !cond {\n\t\treturn f(c)\n\t}\n\treturn c/' \
    "${wrappers_test[@]}"
control "wrappers: keyed When applies its function when the condition is false" when.go \
    's/(KeyedCollection\[K, V\]\) When.*\n)\tif cond \{/$1\tif !cond {/' \
    "${wrappers_test[@]}"
control "wrappers: Unless is When" unless.go \
    's/return c\.When\(!cond, f\)/return c.When(cond, f)/' \
    "${wrappers_test[@]}"
control "wrappers: keyed Unless is When" unless.go \
    's/(KeyedCollection\[K, V\]\) Unless.*\n\treturn c\.When\()!cond/$1cond/' \
    "${wrappers_test[@]}"
control "wrappers: PipeThrough applies its functions in reverse" pipe_through.go \
    's/for _, f := range fs \{/for i := len(fs) - 1; i >= 0; i-- {\n\t\tf := fs[i]/' \
    "${wrappers_test[@]}"
control "wrappers: keyed PipeThrough applies only its first function" pipe_through.go \
    's/(KeyedCollection\[K, V\]\) PipeThrough.*\n\tfor _, f := range )fs \{/$1fs[:min(1, len(fs))] {/' \
    "${wrappers_test[@]}"
control "wrappers: Pipe reads the collection before it calls its function" pipe.go \
    's/(\(c Collection\[T\]\) Pipe.*\n\treturn f\()c\)/$1c.Eager())/' \
    "${wrappers_test[@]}"
control "wrappers: keyed Pipe reads the collection before it calls its function" pipe.go \
    's/(KeyedCollection\[K, V\]\) Pipe.*\n\treturn f\()c\)/$1c.Eager())/' \
    "${wrappers_test[@]}"

# The model, and the test that holds Go to it.
control --lean "wrappers: the model says WhereNotInBy for WhereInBy" proof/Main.lean \
    's/\(Proc\.whereInBy \(← key \(\)\) keys \(← intSrc \(\)\)\)/(Proc.whereNotInBy (← key ()) keys (← intSrc ()))/' \
    "${wrappers_test[@]}"
control --lean "wrappers: the model calls the function of TapEach after the yield" proof/Main.lean \
    's/s!"c:\{fmt v\}" :: showEvent fmt \(\.yield v b\) :: tapEvents fmt es/showEvent fmt (.yield v b) :: s!"c:{fmt v}" :: tapEvents fmt es/' \
    "${wrappers_test[@]}"
control --lean "wrappers: the model's FlatMap makes one value too many" proof/Main.lean \
    's/\(List\.range fan\)\.map \(fun \(i : Nat\) => x \+ \(i : Int\)\)/(List.range (fan + 1)).map (fun (i : Nat) => x + (i : Int))/' \
    "${wrappers_test[@]}"
control --lean "wrappers: the model's Sliding has the step of the size" proof/Main.lean \
    's/Proc\.slidingCall size step \(← pairSrc \(\)\)/Proc.slidingCall size size (← pairSrc ())/' \
    "${wrappers_test[@]}"
control --lean "wrappers: the model counts pages from zero" proof/Main.lean \
    's/\(Proc\.forPage page perPage \(← intSrc \(\)\)\)/(Proc.forPage (page - 1) perPage (← intSrc ()))/' \
    "${wrappers_test[@]}"
control --lean "wrappers: the model says a call of Nth that panics is a run" proof/Main.lean \
    's/(match Proc\.nthCallKV step offset \(← pairSrc \(\)\) with\n      )\| none => pure \(callPanicked 0\)/$1| none => pure (answer showPair (Proc.done.trace a) 0)/' \
    "${wrappers_test[@]}"
control --lean "wrappers: the model says IsNotEmpty for IsEmpty in Pipe" proof/Main.lean \
    's/\| "isEmpty" => pure \(tmAnswer fmt boolS \(isEmpty c\)\)\n  \| "chain"/| "isEmpty" => pure (tmAnswer fmt boolS (isNotEmpty c))\n  | "chain"/' \
    "${wrappers_test[@]}"
