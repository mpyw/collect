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

# The generator has to make every shape. Its floors fail when one is missing.
control "the generator never stops the consumer early" internal/leanmodel/lean_test.go \
    's/for stop := -1; stop <= src\.length\(\)\+1; stop\+\+/for stop := -1; stop < 0; stop++/' \
    "${diff_test[@]}"
control "the generator never makes an empty source" internal/leanmodel/lean_test.go \
    's/n := leanIntArg\(r, 0, 0, 1,/n := leanIntArg(r, 1, 1, 1,/' \
    "${diff_test[@]}"
control "the generator never makes a negative Take" internal/leanmodel/lean_test.go \
    's/length\+1, 5, -1, -2, -3, -length-1, math\.MinInt, math\.MaxInt\)/length+1, 5, math.MaxInt)/' \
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

exit $failed
