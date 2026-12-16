# The controls of the group methods, Shuffle, Eager, Partition, Ensure,
# MustEnsure and RandomN. Sourced by scripts/controls.sh, which has control. The test of the
# world groups is run alone, so that a control is caught by it.
groups_test=(go test -tags leanmodel -count=1 -run '^TestGoAgreesWithLeanGroups$' ./internal/leanmodel/)

# After yield returns false, a method must return.
control "groups: GroupBy goes on after yield returns false" group_by.go \
    's/if !yield\(k, C\(FromSlice\(groups\[i\]\)\)\) \{\s*return\s*\}/yield(k, C(FromSlice(groups[i])))/' \
    "${groups_test[@]}"
control "groups: keyed GroupBy goes on after yield returns false" group_by.go \
    's/if !yield\(g, C\(members\)\) \{\s*return\s*\}/yield(g, C(members))/' \
    "${groups_test[@]}"
control "groups: a group of keyed GroupBy goes on after yield returns false" group_by.go \
    's/if !yield\(p\.Key, p\.Value\) \{\s*return\s*\}/yield(p.Key, p.Value)/' \
    "${groups_test[@]}"
control "groups: MapToGroups goes on after yield returns false" map_to_groups.go \
    's/if !yield\(k, FromSlice\(groups\[i\]\)\) \{\s*return\s*\}/yield(k, FromSlice(groups[i]))/' \
    "${groups_test[@]}"
control "groups: keyed MapToGroups goes on after yield returns false" map_to_groups.go \
    's/if !yield\(g, FromSlice\(groups\[i\]\)\) \{\s*return\s*\}/yield(g, FromSlice(groups[i]))/' \
    "${groups_test[@]}"
control "groups: CountBy goes on after yield returns false" count_by.go \
    's/if !yield\(k, len\(groups\[i\]\)\) \{\s*return\s*\}/yield(k, len(groups[i]))/' \
    "${groups_test[@]}"
control "groups: keyed CountBy goes on after yield returns false" count_by.go \
    's/if !yield\(g, len\(groups\[i\]\)\) \{\s*return\s*\}/yield(g, len(groups[i]))/' \
    "${groups_test[@]}"
control "groups: ModeBy goes on after yield returns false" mode_by.go \
    's/if len\(groups\[i\]\) == most && !yield\(k\) \{\s*return\s*\}/if len(groups[i]) == most {\n\t\t\tyield(k)\n\t\t}/' \
    "${groups_test[@]}"
control "groups: Shuffle goes on after yield returns false" shuffle.go \
    's/if !yield\(v\) \{\s*return\s*\}/yield(v)/' \
    "${groups_test[@]}"
control "groups: keyed Shuffle goes on after yield returns false" shuffle.go \
    's/if !yield\(k, v\) \{\s*return\s*\}/yield(k, v)/' \
    "${groups_test[@]}"
control "groups: keyed Eager goes on after yield returns false" eager.go \
    's/if !yield\(k, vs\[i\]\) \{\s*return\s*\}/yield(k, vs[i])/' \
    "${groups_test[@]}"
control "groups: MustEnsure goes on after yield returns false" must_ensure.go \
    's/if !yield\(u\) \{\s*return\s*\}/yield(u)/' \
    "${groups_test[@]}"
control "groups: keyed MustEnsure goes on after yield returns false" must_ensure.go \
    's/if !yield\(k, u\) \{\s*return\s*\}/yield(k, u)/' \
    "${groups_test[@]}"

# The group methods read every value before the first group.
control "groups: GroupBy reads only three values" group_by.go \
    's/for v := range c\.Seq\(\) \{\n(\t+)add\(f\(v\), v\)/for v := range c.Take(3).Seq() {\n$1add(f(v), v)/' \
    "${groups_test[@]}"
control "groups: keyed GroupBy reads only three pairs" group_by.go \
    's/for k, v := range c\.Seq\(\) \{\n(\t+)add\(f\(k, v\), Entry/for k, v := range c.Take(3).Seq() {\n$1add(f(k, v), Entry/' \
    "${groups_test[@]}"
control "groups: MapToGroups reads only three values" map_to_groups.go \
    's/for v := range c\.Seq\(\) \{\n(\t+)add\(f\(v\)\)/for v := range c.Take(3).Seq() {\n$1add(f(v))/' \
    "${groups_test[@]}"
control "groups: CountBy reads only three values" count_by.go \
    's/for v := range c\.Seq\(\) \{\n(\t+)add\(f\(v\), struct\{\}\{\}\)/for v := range c.Take(3).Seq() {\n$1add(f(v), struct{}{})/' \
    "${groups_test[@]}"
control "groups: ModeBy reads only three values" mode_by.go \
    's/for v := range c\.Seq\(\) \{\n(\t+)add\(f\(v\), struct\{\}\{\}\)/for v := range c.Take(3).Seq() {\n$1add(f(v), struct{}{})/' \
    "${groups_test[@]}"
control "groups: Shuffle reads only three values" shuffle.go \
    's/all := c\.All\(\)/all := c.Take(3).All()/' \
    "${groups_test[@]}"

# The groups, the counts and the modes.
control "groups: groupsOf puts a value at the front of its group" collection.go \
    's/groups\[i\] = append\(groups\[i\], e\)/groups[i] = append([]E{e}, groups[i]...)/' \
    "${groups_test[@]}"
control "groups: groupsOf makes a group of its own for each value" collection.go \
    's/i, ok := index\[k\]\n(\t+)if !ok \{/i, ok := index[k]\n$1if !ok || true {/' \
    "${groups_test[@]}"
control "groups: keyed GroupBy loses the keys of the pairs of a group" group_by.go \
    's/Entry\[K, V\]\{k, v\}/Entry[K, V]{Value: v}/' \
    "${groups_test[@]}"
control "groups: MapToGroups skips the first value" map_to_groups.go \
    's/for v := range c\.Seq\(\) \{\n(\t+)add\(f\(v\)\)/for v := range c.Skip(1).Seq() {\n$1add(f(v))/' \
    "${groups_test[@]}"
control "groups: keyed MapToGroups skips the first pair" map_to_groups.go \
    's/for k, v := range c\.Seq\(\) \{\n(\t+)add\(f\(k, v\)\)/for k, v := range c.Skip(1).Seq() {\n$1add(f(k, v))/' \
    "${groups_test[@]}"
control "groups: CountBy counts one too many" count_by.go \
    's/if !yield\(k, len\(groups\[i\]\)\)/if !yield(k, len(groups[i])+1)/' \
    "${groups_test[@]}"
control "groups: keyed CountBy counts one too few" count_by.go \
    's/if !yield\(g, len\(groups\[i\]\)\)/if !yield(g, len(groups[i])-1)/' \
    "${groups_test[@]}"
control "groups: ModeBy yields only the first mode" mode_by.go \
    's/if len\(groups\[i\]\) == most && !yield\(k\) \{\s*return\s*\}/if len(groups[i]) == most {\n\t\t\tyield(k)\n\t\t\treturn\n\t\t}/' \
    "${groups_test[@]}"
control "groups: ModeBy takes the size of the last group as the most" mode_by.go \
    's/most = max\(most, len\(g\)\)/most = len(g)/' \
    "${groups_test[@]}"

# Shuffle yields what it read, each value once.
control "groups: Shuffle drops its last value" shuffle.go \
    's/for _, v := range all \{/for _, v := range all[:max(len(all)-1, 0)] {/' \
    "${groups_test[@]}"
control "groups: keyed Shuffle drops its last pair" shuffle.go \
    's/keyedOf\(ks, vs\)\.Seq\(\)/keyedOf(ks[:max(len(ks)-1, 0)], vs[:max(len(vs)-1, 0)]).Seq()/' \
    "${groups_test[@]}"
control "groups: Shuffle repeats a value instead of swapping" shuffle.go \
    's/all\[i\], all\[j\] = all\[j\], all\[i\]/all[i] = all[j]/' \
    "${groups_test[@]}"
control "groups: keyed Shuffle moves the values and not the keys" shuffle.go \
    's/\t\t\tks\[i\], ks\[j\] = ks\[j\], ks\[i\]\n//' \
    "${groups_test[@]}"

# Eager reads every value when it is called.
control "groups: Eager reads nothing when it is called" eager.go \
    's/return FromSlice\(c\.All\(\)\)/return c/' \
    "${groups_test[@]}"
control "groups: Eager reads only the first value" eager.go \
    's/return FromSlice\(c\.All\(\)\)/return FromSlice(c.Take(1).All())/' \
    "${groups_test[@]}"
control "groups: keyed Eager reads only the first pair" eager.go \
    's/for k, v := range c\.Seq\(\) \{\n(\t+)ks, vs = append/for k, v := range c.Take(1).Seq() {\n$1ks, vs = append/' \
    "${groups_test[@]}"

# Partition reads every value when it is called, into two halves.
control "groups: Partition reads again when a result is read" partition.go \
    's/return FromSlice\(in\), FromSlice\(out\)/return Collection[T]{seq: func(yield func(T) bool) { for v := range c.Seq() { if match(v) \&\& !yield(v) { return } } }}, FromSlice(out)/' \
    "${groups_test[@]}"
control "groups: Partition swaps the halves" partition.go \
    's/return FromSlice\(in\), FromSlice\(out\)/return FromSlice(out), FromSlice(in)/' \
    "${groups_test[@]}"
control "groups: Partition stops keeping the values that fail match after two" partition.go \
    's/\t\t\tout = append\(out, v\)/\t\t\tif len(out) < 2 {\n\t\t\t\tout = append(out, v)\n\t\t\t}/' \
    "${groups_test[@]}"
control "groups: keyed Partition puts a matched pair on the other side" partition.go \
    's/return keyedOf\(inKeys, inVals\), keyedOf\(outKeys, outVals\)/return keyedOf(outKeys, outVals), keyedOf(inKeys, inVals)/' \
    "${groups_test[@]}"
control "groups: keyed Partition reads only the first pair" partition.go \
    's/for k, v := range c\.Seq\(\) \{\n(\t+)if match\(k, v\)/for k, v := range c.Take(1).Seq() {\n$1if match(k, v)/' \
    "${groups_test[@]}"

# Ensure reads up to the first value that is not a U and returns the error.
control "groups: Ensure drops the values that are not U" ensure.go \
    's/return Collection\[U\]\{\}, err/continue/' \
    "${groups_test[@]}"
control "groups: Ensure panics for a value that is not U" ensure.go \
    's/return Collection\[U\]\{\}, err/panic(err)/' \
    "${groups_test[@]}"
control "groups: Ensure reads only the first value" ensure.go \
    's/all = append\(all, u\)\n/all = append(all, u)\n\t\tbreak\n/' \
    "${groups_test[@]}"
control "groups: Ensure returns the values in reverse" ensure.go \
    's/return FromSlice\(all\), nil/for i, j := 0, len(all)-1; i < j; i, j = i+1, j-1 {\n\t\tall[i], all[j] = all[j], all[i]\n\t}\n\treturn FromSlice(all), nil/' \
    "${groups_test[@]}"
control "groups: keyed Ensure gives every pair the zero key" ensure.go \
    's/ks, us = append\(ks, k\), append\(us, u\)/var zero K\n\t\t_ = k\n\t\tks, us = append(ks, zero), append(us, u)/' \
    "${groups_test[@]}"

# MustEnsure is lazy, and panics at the first value that is not a U.
control "groups: MustEnsure skips a value that is not U" must_ensure.go \
    's/if err != nil \{\n(\t+)panic\(err\)\n(\t+)\}\n(\t+)if !yield\(u\)/if err != nil {\n$1continue\n$2}\n$3if !yield(u)/' \
    "${groups_test[@]}"
control "groups: keyed MustEnsure skips a pair whose value is not U" must_ensure.go \
    's/if err != nil \{\n(\t+)panic\(err\)\n(\t+)\}\n(\t+)if !yield\(k, u\)/if err != nil {\n$1continue\n$2}\n$3if !yield(k, u)/' \
    "${groups_test[@]}"
control "groups: MustEnsure reads every value before the first" must_ensure.go \
    's/for v := range c\.Seq\(\) \{\n(\t+)u, err := asType/for v := range c.Eager().Seq() {\n$1u, err := asType/' \
    "${groups_test[@]}"

# RandomN reads every value when it is called, and returns n of them in order.
control "groups: RandomN returns an error for exactly n values" random_n.go \
    's/if len\(all\) < n \{/if len(all) <= n {/' \
    "${groups_test[@]}"
control "groups: RandomN does not clamp a negative n" random_n.go \
    's/\tn = max\(n, 0\)\n\tall := c\.All\(\)/\tall := c.All()/' \
    "${groups_test[@]}"
control "groups: RandomN reads only three values" random_n.go \
    's/all := c\.All\(\)/all := c.Take(3).All()/' \
    "${groups_test[@]}"
control "groups: RandomN does not keep the order of the values" random_n.go \
    's/slices\.Sort\(picked\)/slices.Sort(picked)\n\tslices.Reverse(picked)/' \
    "${groups_test[@]}"
control "groups: RandomN picks the first value n times" random_n.go \
    's/chosen\[i\] = all\[p\]/chosen[i] = all[picked[0]+0*p]/' \
    "${groups_test[@]}"
control "groups: keyed RandomN picks the first pair n times" random_n.go \
    's/chosenK\[i\], chosenV\[i\] = ks\[p\], vs\[p\]/chosenK[i], chosenV[i] = ks[picked[0]+0*p], vs[picked[0]+0*p]/' \
    "${groups_test[@]}"

# The generator has to make every shape. Its floors fail when one is missing.
control "groups: the generator never stops the consumer early" internal/leanmodel/groups_test.go \
    's/for stop := -1; stop <= min\(src\.length\(\), 18\)\+1; stop\+\+/for stop := -1; stop < 0; stop++/' \
    "${groups_test[@]}"
control "groups: the generator makes no closing source" internal/leanmodel/groups_test.go \
    's/if r\.IntN\(3\) == 0 \{\n(\t+)req\.Closing = true/if r.IntN(3) < 0 {\n$1req.Closing = true/' \
    "${groups_test[@]}"
control "groups: the generator never makes a constant key" internal/leanmodel/groups_test.go \
    's/return leanFn\{kind: "mul", c: 0\}/return leanFn{kind: "mul", c: 2}/' \
    "${groups_test[@]}"
control "groups: the generator never makes an endless source" internal/leanmodel/groups_test.go \
    's/src, tags = leanGenEndless\(r\)/src, tags = leanGenList(r, world, 3)/' \
    "${groups_test[@]}"
control "groups: the generator never makes a source whose values are all different" internal/leanmodel/groups_test.go \
    's/(src\.(?:ints\[i\]|pairs\[i\]\[1\])) = i - 2/$1 = 7/g' \
    "${groups_test[@]}"
control "groups: the generator never cuts a list source" internal/leanmodel/lean_test.go \
    's/src\.Limit = r\.IntN\(n\)/src.Limit = n + 1/' \
    "${groups_test[@]}"
control "groups: the generator never gives a string to Ensure" internal/leanmodel/groups_test.go \
    's/pattern := r\.IntN\(6\)/pattern := 0/' \
    "${groups_test[@]}"
control "groups: the generator never asks RandomN for more than there is" internal/leanmodel/groups_test.go \
    's/length, length, length\+1, length\+2, -1/length, length, length, length, -1/' \
    "${groups_test[@]}"
control "groups: the generator never asks RandomN for a negative count" internal/leanmodel/groups_test.go \
    's/-1, -3, math\.MinInt, math\.MaxInt\)/0, 0, 0, 0)/' \
    "${groups_test[@]}"
control "groups: the generator never makes tied modes" internal/leanmodel/groups_test.go \
    's/if modes > 1 \{/if modes > 100 {/' \
    "${groups_test[@]}"

# The model as a program, which the proofs don't pin, so only the
# differential test sees a difference from the Go side.
control --lean "groups: the model's keyed GroupBy keys by the key of the pair" proof/Main.lean \
    's/Proc\.groupByKeyed \(fun k v => f \(sl \(k, v\)\)\)/Proc.groupByKeyed (fun k _ => f k)/' \
    "${groups_test[@]}"
control --lean "groups: the model's MapToGroups swaps the key and the value" proof/Main.lean \
    's/Proc\.mapToGroups \(fun v => \(f v, g v\)\)/Proc.mapToGroups (fun v => (g v, f v))/' \
    "${groups_test[@]}"
control --lean "groups: the model counts from one" proof/Main.lean \
    's/s!"\{g\.1\}=\{g\.2\}"/s!"{g.1}={g.2 + 1}"/' \
    "${groups_test[@]}"
control --lean "groups: the model ignores that a source closes" proof/Main.lean \
    's/:= if closing then Proc\.closeWith 0 p else p/:= p/' \
    "${groups_test[@]}"
control --lean "groups: the model's error of a call is a return" proof/Main.lean \
    's/\("outcome", Json\.str "callerror"\),\n(\s*)\("built", Json\.num call\.reads\),\n(\s*)\("result"/("outcome", Json.str "returned"),\n$1("built", Json.num call.reads),\n$2("result"/' \
    "${groups_test[@]}"
control --lean "groups: the model takes a string for an int" proof/Main.lean \
    's/def asInt \(p : Int × Bool\) : Option Int := if p\.2 then none else some p\.1/def asInt (p : Int × Bool) : Option Int := some p.1/' \
    "${groups_test[@]}"
control --lean "groups: the model picks the positions after the first n for RandomN" proof/Main.lean \
    's/let pick := fun \(_ : Nat\) => List\.range n\.toNat/let pick := fun (_ : Nat) => (List.range n.toNat).map (· + 1)/' \
    "${groups_test[@]}"
control --lean "groups: the model's keyed MustEnsure takes a string for an int" proof/Main.lean \
    's/let c := Proc\.mustEnsure \(valueAs asInt\) \(← strPairSrc \(\)\)/let c := Proc.mustEnsure (valueAs (fun q => some q.1)) (← strPairSrc ())/' \
    "${groups_test[@]}"
