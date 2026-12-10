#!/usr/bin/env bash
# Seeds known bugs one at a time and requires a check to catch each one.
# A check that still passes with its bug seeded proves nothing, so this
# fails when one does, or when a bug no longer applies to the code.
#
# It needs the Lean model built: cd proof && lake build.

set -uo pipefail
cd "$(dirname "$0")/.."

export COLLECT_LEAN_MODEL="$PWD/proof/.lake/build/bin/collectmodel"
failed=0

# control [--lean] <name> <file> <perl substitution> <command that must fail>
#
# With --lean, the bug is in the Lean model. collectmodel is built with it,
# and the bug must still build, so that the command catches it, not lake
# build. Then collectmodel is built again from the restored file, so that
# later controls run the real model.
control() {
    local lean=false
    if [ "$1" = --lean ]; then
        lean=true
        shift
    fi
    local name="$1" file="$2" subst="$3"
    shift 3
    if [ ! -f "$file" ]; then
        echo "BROKEN $name: no file $file"
        failed=1
        return
    fi
    local backup
    backup=$(mktemp)
    cp "$file" "$backup"
    perl -0pi -e "$subst" "$file"
    if cmp -s "$file" "$backup"; then
        echo "INCONCLUSIVE $name: the bug no longer applies to $file"
        failed=1
    elif ! $lean && ! go vet -tags leanmodel ./internal/leanmodel/ >/dev/null 2>&1; then
        echo "BROKEN $name: the Go code doesn't compile with the bug, so the compiler catches it, not the check"
        failed=1
    elif $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build with the bug, so lake build catches it, not the check"
        failed=1
    elif "$@" >/dev/null 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
        failed=1
    else
        echo "caught $name"
    fi
    cp "$backup" "$file"
    rm -f "$backup"
    if $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build once $file is restored"
        failed=1
    fi
}

rebuild_lean() { (cd proof && lake build collectmodel >/dev/null 2>&1); }

diff_test=(go test -tags leanmodel -count=1 -run TestGoAgreesWithLean ./internal/leanmodel/)

# After yield returns false, a method must return.
control "Filter goes on after yield returns false" filter.go \
    's/if keep\(v\) && !yield\(v\) \{\n\t\t\t\treturn\n\t\t\t\}/if keep(v) {\n\t\t\t\tyield(v)\n\t\t\t}/' \
    "${diff_test[@]}"
control "keyed Map goes on after yield returns false" map.go \
    's/if !yield\(k, f\(k, v\)\) \{\n\t\t\t\treturn\n\t\t\t\}/yield(k, f(k, v))/' \
    "${diff_test[@]}"
control "TakeUntil goes on after yield returns false" take_until.go \
    's/if match\(v\) \|\| !yield\(v\) \{\n\t\t\t\treturn\n\t\t\t\}/if match(v) {\n\t\t\t\treturn\n\t\t\t}\n\t\t\tyield(v)/' \
    "${diff_test[@]}"

# Take(n) reads at most n values.
control "Take yields one value more than n" take.go \
    's/if i\+\+; i == n \{\n\t\t\t\treturn\n\t\t\t\}\n\t\t\}\n\t\}\}\n\}\n\n\/\/ Take returns the first n pairs/if i++; i == n+1 {\n\t\t\t\treturn\n\t\t\t}\n\t\t}\n\t}}\n}\n\n\/\/ Take returns the first n pairs/' \
    "${diff_test[@]}"
control "keyed Take yields one value more than n" take.go \
    's/(for k, v := range c\.Seq\(\) \{\n\t\t\tif !yield\(k, v\) \{\n\t\t\t\treturn\n\t\t\t\}\n\t\t\tif i\+\+; i == n)/$1+1/' \
    "${diff_test[@]}"
control "Take(0) reads and yields" take.go \
    's/\t\tif n == 0 \{\n\t\t\treturn\n\t\t\}\n\t\ti := 0\n\t\tfor v := range c\.Seq\(\) \{\n\t\t\tif !yield\(v\)/\t\ti := 0\n\t\tfor v := range c.Seq() {\n\t\t\tif !yield(v)/' \
    "${diff_test[@]}"
control "the ring of Take(-n) is one too long" take.go \
    's/next = \(next \+ 1\) % n/next = (next + 1) % (n + 1)/' \
    "${diff_test[@]}"

# Skip and the filtering methods yield what the laws say.
control "Skip skips one value more" skip.go \
    's/(for v := range c\.Seq\(\) \{\n\t\t\tif i )< n/$1<= n/' \
    "${diff_test[@]}"
control "keyed Skip skips one value more" skip.go \
    's/(for k, v := range c\.Seq\(\) \{\n\t\t\tif i )< n/$1<= n/' \
    "${diff_test[@]}"
control "SkipWhile forgets that it has stopped skipping" skip_while.go \
    's/skipping = skipping && match\(v\)/skipping = match(v)/' \
    "${diff_test[@]}"
control "keyed Filter keeps every pair" filter.go \
    's/if keep\(k, v\) && !yield\(k, v\)/if !yield(k, v)/' \
    "${diff_test[@]}"
control "TakeUntil yields the value that matches" take_until.go \
    's/(for v := range c\.Seq\(\) \{\n\t\t\tif )match\(v\) \|\| !yield\(v\)/$1!yield(v) || match(v)/' \
    "${diff_test[@]}"
control "keyed TakeUntil yields the pair that matches" take_until.go \
    's/(for k, v := range c\.Seq\(\) \{\n\t\t\tif )match\(k, v\) \|\| !yield\(k, v\)/$1!yield(k, v) || match(k, v)/' \
    "${diff_test[@]}"
control "Reject drops what it should keep" reject.go \
    's/return !drop\(v\)/return drop(v)/' \
    "${diff_test[@]}"
control "Keyed numbers the values from 1" keyed.go \
    's/i := 0\n/i := 1\n/' \
    "${diff_test[@]}"

# A method reads nothing until it is read.
control "Map reads a value when it is called" map.go \
    's/(func \(c Collection\[T\]\) Map\[U any\]\(f func\(T\) U\) Collection\[U\] \{\n)/$1\tfor range c.Seq() {\n\t\tbreak\n\t}\n/' \
    "${diff_test[@]}"
control "Keys reads a value when it is called" keys.go \
    's/(func \(c KeyedCollection\[K, V\]\) Keys\(\) Collection\[K\] \{\n)/$1\tfor range c.Seq() {\n\t\tbreak\n\t}\n/' \
    "${diff_test[@]}"

# A method that reads every value first reads them all, and yields them as
# the law says.
control "Reverse does not reverse" reverse.go \
    's/for _, v := range slices\.Backward\(all\) \{\n\t\t\tif !yield\(v\)/for _, v := range slices.All(all) {\n\t\t\tif !yield(v)/' \
    "${diff_test[@]}"
control "Reverse reads only three values" reverse.go \
    's/(func \(c Collection\[T\]\) Reverse\(\) Collection\[T\] \{\n.*\n)\t\tall := c\.All\(\)/$1\t\tall := c.Take(3).All()/' \
    "${diff_test[@]}"
control "SortBy sorts the wrong way round" sort_by.go \
    's/return cmp\.Compare\(f\(a\), f\(b\)\) \}\)\n\}\n\n\/\/ SortBy returns the pairs/return cmp.Compare(f(b), f(a)) })\n}\n\n\/\/ SortBy returns the pairs/' \
    "${diff_test[@]}"
control "keyed SortByDesc sorts the wrong way round" sort_by_desc.go \
    's/cmp\.Compare\(f\(bk, bv\), f\(ak, av\)\)/cmp.Compare(f(ak, av), f(bk, bv))/' \
    "${diff_test[@]}"
control "SortFunc is not stable" sort_func.go \
    's/slices\.SortStableFunc\(all, cmp\)/slices.SortFunc(all, cmp)/' \
    "${diff_test[@]}"
control "UniqueBy drops only a key that came just before" unique_by.go \
    's/\t\t\tseen\[k\] = struct\{\}\{\}\n\t\t\tif !yield\(v\)/\t\t\tclear(seen)\n\t\t\tseen[k] = struct{}{}\n\t\t\tif !yield(v)/' \
    "${diff_test[@]}"
control "UniqueBy drops nothing" unique_by.go \
    's/\t\t\tif _, ok := seen\[k\]; ok \{\n\t\t\t\tcontinue\n\t\t\t\}\n\t\t\tseen\[k\] = struct\{\}\{\}\n\t\t\tif !yield\(v\)/\t\t\tseen[k] = struct{}{}\n\t\t\tif !yield(v)/' \
    "${diff_test[@]}"
control "Multiply makes one copy too many" multiply.go \
    's/for range n - 1 \{/for range n {/' \
    "${diff_test[@]}"
control "Multiply reads the source again for each copy" multiply.go \
    's/for _, v := range read \{\n\t\t\t\tif !yield\(v\)/for v := range c.Seq() {\n\t\t\t\tif !yield(v)/' \
    "${diff_test[@]}"
control "Pad adds one value too many" pad.go \
    's/for ; n < size; n\+\+ \{/for ; n <= size; n++ {/' \
    "${diff_test[@]}"
control "Pad of a negative size adds one value too few" pad.go \
    's/for range target - len\(all\) \{/for range target - len(all) - 1 {/' \
    "${diff_test[@]}"
control "Slice of a negative length stops one value late" slice.go \
    's/end = n \+ length\n/end = n + length + 1\n/' \
    "${diff_test[@]}"
control "Slice with both non-negative takes one value too many" slice.go \
    's/return c\.Skip\(offset\)\.Take\(length\)/return c.Skip(offset).Take(length + 1)/' \
    "${diff_test[@]}"

# A method that reads ahead reads what the law says, and cuts where it says.
control "Chunk makes chunks one value too big" chunk.go \
    's/len\(buf\) < size \{\n\t\t\t\tcontinue/len(buf) <= size {\n\t\t\t\tcontinue/' \
    "${diff_test[@]}"
control "Chunk drops the last, short chunk" chunk.go \
    's/\t\tif len\(buf\) > 0 \{\n\t\t\tyield\(C\(Of\(buf\.\.\.\)\)\)\n\t\t\}\n//' \
    "${diff_test[@]}"
control "Chunk(0) does not panic" chunk.go \
    's/if size < 1 \{/if size < 0 {/' \
    "${diff_test[@]}"
control "ChunkWhile cuts where the run goes on" chunk_while.go \
    's/len\(buf\) > 0 && !keep\(v, FromSlice\(buf\)\)/len(buf) > 0 \&\& keep(v, FromSlice(buf))/' \
    "${diff_test[@]}"
control "ChunkWhile asks about the first value of a run too" chunk_while.go \
    's/if len\(buf\) > 0 && !keep\(v, FromSlice\(buf\)\)/if !keep(v, FromSlice(buf))/' \
    "${diff_test[@]}"
control "ChunkBy cuts where the key stays" chunk_by.go \
    's/len\(buf\) > 0 && k != last/len(buf) > 0 \&\& k == last/' \
    "${diff_test[@]}"
control "SplitIn rounds the size up by two" split_in.go \
    's/if count%n != 0 \{\n\t\tsize\+\+\n\t\}/if count%n != 0 {\n\t\tsize += 2\n\t}/' \
    "${diff_test[@]}"
control "Split gives the extra values to the last groups" split.go \
    's/if i < extra \{\n\t\t\t\tend\+\+/if i >= n-extra {\n\t\t\t\tend++/' \
    "${diff_test[@]}"

# The generator has to make every shape. Its floors fail when one is missing.
control "the generator never stops the consumer early" internal/leanmodel/lean_test.go \
    's/for stop := -1; stop <= leanStopBound\(ops, src\.length\(\)\)\+1; stop\+\+/for stop := -1; stop < 0; stop++/' \
    "${diff_test[@]}"
control "the generator never makes an empty source" internal/leanmodel/lean_test.go \
    's/n := leanIntArg\(r, 0, 0, 1,/n := leanIntArg(r, 1, 1, 1,/' \
    "${diff_test[@]}"
control "the generator never makes a negative Take" internal/leanmodel/lean_test.go \
    's/length\+1, 5, -1, -2, -3, -length-1, math\.MinInt, math\.MaxInt\)/length+1, 5, math.MaxInt)/' \
    "${diff_test[@]}"

control "the generator never makes a chunk size under 1" internal/leanmodel/lean_test.go \
    's/length\+1, 0, -1, math\.MinInt, math\.MaxInt\)\n\tcase "splitIn"/length+1, math.MaxInt)\n\tcase "splitIn"/' \
    "${diff_test[@]}"
control "the generator never cuts a chain in groups" internal/leanmodel/lean_test.go \
    's/if i%2 == 1 \{/if i%2 == 3 {/' \
    "${diff_test[@]}"
control "the generator never makes a source of 16 values" internal/leanmodel/lean_test.go \
    's/3, 4, 5, 8, 16\)/3, 4, 5, 8, 8)/' \
    "${diff_test[@]}"
control "the generator never makes an ascending ChunkWhile" internal/leanmodel/lean_test.go \
    's/return leanKeep\{kind: "ascending"\}/return leanKeep{kind: "always"}/' \
    "${diff_test[@]}"
control "the generator never chains Slice" internal/leanmodel/lean_test.go \
    's/"multiply", "pad", "slice",/"multiply", "pad",/' \
    "${diff_test[@]}"

# The model as a program, which the proofs don't pin, so only the
# differential test sees a difference from the Go side.
control --lean "the model's lt is <=" proof/Main.lean \
    's/\| \.lt t, x => decide \(x < t\)/| .lt t, x => decide (x <= t)/' \
    "${diff_test[@]}"
control --lean "the model's remainder is Euclidean" proof/Main.lean \
    's/Int\.tmod x m == r/Int.emod x m == r/' \
    "${diff_test[@]}"
control --lean "the model's source is cut one read late" proof/Main.lean \
    's/pure \(stream \(fun i => items\[i\]\?\) limit 0\)/pure (stream (fun i => items[i]?) (limit + 1) 0)/' \
    "${diff_test[@]}"
control --lean "the model's keys of an endless source repeat every two" proof/Main.lean \
    's/\(i : Int\) % 3, v/(i : Int) % 2, v/' \
    "${diff_test[@]}"

control --lean "the model's ChunkWhile keeps a run one value short" proof/Main.lean \
    's/\| \.shorter k, _, buf => decide \(buf\.length < k\)/| .shorter k, _, buf => decide (buf.length <= k)/' \
    "${diff_test[@]}"
control --lean "the model's remainder function is Euclidean" proof/Main.lean \
    's/\| \.rem m, x => Int\.tmod x m/| .rem m, x => Int.emod x m/' \
    "${diff_test[@]}"
control --lean "the model says a call that panics is a run that panics" proof/Main.lean \
    's/Json\.str "callpanicked"/Json.str "panicked"/' \
    "${diff_test[@]}"
control --lean "the model separates the pairs of a group by commas" proof/Main.lean \
    's/groupEnd showPair ";"/groupEnd showPair ","/' \
    "${diff_test[@]}"
control --lean "the model pads with zero" proof/Main.lean \
    's/\(fun j => j\.getObjValAs\? Int "fill"\)/(fun _ => pure 0)/' \
    "${diff_test[@]}"
control --lean "the model's SplitIn is Split" proof/Main.lean \
    's/Proc\.splitInCall \(← g/Proc.splitCall (← g/' \
    "${diff_test[@]}"

exit $failed
