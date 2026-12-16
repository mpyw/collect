#!/usr/bin/env bash
# Seeds known bugs one at a time and requires a check to catch each one.
# A check that still passes with its bug seeded proves nothing, so this
# fails when one does, or when a bug no longer applies to the code.
#
# It needs the Lean model built: cd proof && lake build. The controls of the
# Laravel oracle (scripts/controls.d/laravel.sh) also need COLLECT_PHP and
# COLLECT_LARAVEL, as internal/laraveloracle does.
# CONTROLS_ONLY=<slice> runs the controls of one file of scripts/controls.d.
# CONTROLS_SHARD=<i>/<n> runs every n-th control, starting at the i-th, so
# that CI can split the controls over n jobs.
# CONTROLS_FILTER, a bash regex, runs only the controls whose name, file, bug
# or command it matches, such as 'Zip2|Main\.lean'.
# CONTROLS_JOBS is how many controls on Go files run at once. The default is
# the number of CPUs.

set -uo pipefail
cd "$(dirname "$0")/.."

export COLLECT_LEAN_MODEL="$PWD/proof/.lake/build/bin/collectmodel"
failed=0
filter=${CONTROLS_FILTER:-}
jobs_max=${CONTROLS_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
if ! [[ $jobs_max =~ ^[1-9][0-9]*$ ]]; then
    echo "CONTROLS_JOBS is $jobs_max, not a positive number" >&2
    exit 2
fi

# Colors on a terminal and in GitHub Actions, unless NO_COLOR is set.
c_green= c_red= c_yellow= c_dim= c_off=
if [ -z "${NO_COLOR:-}" ] && { [ -t 1 ] || [ "${GITHUB_ACTIONS:-}" = true ]; }; then
    c_green=$'\033[32m' c_red=$'\033[1;31m' c_yellow=$'\033[33m' c_dim=$'\033[2m' c_off=$'\033[0m'
fi

# Each control writes its outcome to $work/<index>, then the seconds it took
# to $work/<index>.secs. A line is printed as each finishes, and the outcomes
# in the order of the controls once all have.
work=$(mktemp -d)
control_index=0 ran=0 counting=false finished=0 start=$SECONDS
running=()

# control [--lean] <name> <file> <perl substitution> <command that must fail>
#
# A bug in a Go file is never written to the checkout. The edited copy reaches
# the go command through -overlay, set in GOFLAGS so that the go commands the
# tests start build it too. So controls on Go files run in parallel. No test
# that a control runs writes a file, so they don't race on one.
#
# A bug in any other file (Lean, PHP) is written in place, so it runs alone:
# the running controls finish first, and later ones wait for it. So no Go
# control runs the Lean model while it is being rebuilt.
#
# With --lean, the bug is in the Lean model. collectmodel is built with it,
# and the bug must still build, so that the command catches it, not lake
# build. Then collectmodel is built again from the restored file, so that
# later controls run the real model.
control() {
    # CONTROLS_ONLY=<slice> runs only the controls of scripts/controls.d/<slice>.sh.
    if [ -n "${CONTROLS_ONLY:-}" ] && [ "${controls_slice:-}" != "$CONTROLS_ONLY" ]; then
        return
    fi
    control_index=$((control_index + 1))
    if [ -n "${CONTROLS_SHARD:-}" ] &&
        [ $(((control_index - 1) % ${CONTROLS_SHARD#*/} + 1)) -ne "${CONTROLS_SHARD%/*}" ]; then
        return
    fi
    if [ -n "$filter" ] && ! [[ "$*" =~ $filter ]]; then
        return
    fi
    ran=$((ran + 1))
    if $counting; then
        return
    fi
    # A file of scripts/controls.d may set slice_setup to a check that must
    # pass before its controls mean anything. It runs once, and only when one
    # of them runs.
    if [ -n "${slice_setup:-}" ]; then
        local setup=$slice_setup
        slice_setup=
        $setup
    fi
    local lean=false
    if [ "$1" = --lean ]; then
        lean=true
        shift
    fi
    if ! $lean && [[ $2 == *.go ]]; then
        # macOS has bash 3.2, which has no wait -n.
        while [ "$(jobs -rp | wc -l)" -ge "$jobs_max" ]; do
            print_finished
            sleep 0.2
        done
        timed overlay_control "$@" &
        running+=("$control_index")
    else
        if [ ${#running[@]} -gt 0 ]; then
            progress "${c_dim}$(printf "%-12s" waiting)${c_off}" "for $(jobs -rp | wc -l | tr -d " ") running controls, to run $1 alone"
            while [ ${#running[@]} -gt 0 ]; do
                print_finished
                sleep 0.2
            done
        fi
        wait
        running+=("$control_index")
        timed in_place_control "$lean" "$@"
        print_finished
    fi
}

# timed <function> <args> runs a control, writing its outcome and the seconds
# it took.
timed() {
    local t0=$SECONDS
    "$@" >"$work/$control_index" 2>&1
    echo $((SECONDS - t0)) >"$work/$control_index.secs"
}

# print_finished prints a line for each running control that has finished.
print_finished() {
    local i line still=()
    for i in ${running[@]+"${running[@]}"}; do
        if [ ! -f "$work/$i.secs" ]; then
            still+=("$i")
            continue
        fi
        finished=$((finished + 1))
        if [ ! -s "$work/$i" ]; then
            echo "BROKEN control $i: it wrote no outcome" >"$work/$i"
        fi
        while IFS= read -r line; do
            progress "$(colored "${line%% *}")" "${line#* }  ${c_dim}$(cat "$work/$i.secs")s${c_off}"
        done <"$work/$i"
    done
    running=(${still[@]+"${still[@]}"})
}

# progress <kind> <text> prints a line with the count of finished controls and
# the time since the start.
progress() {
    local secs=$((SECONDS - start))
    printf '%s%*d/%d  %d:%02d%s  %-12s  %s\n' "$c_dim" "${#total}" "$finished" "$total" \
        $((secs / 60)) $((secs % 60)) "$c_off" "$1" "$2"
}

colored() {
    case $1 in
    caught) printf '%s%-12s%s' "$c_green" "$1" "$c_off" ;;
    MISSED) printf '%s%-12s%s' "$c_red" "$1" "$c_off" ;;
    *) printf '%s%-12s%s' "$c_yellow" "$1" "$c_off" ;;
    esac
}

# seed <name> <file> <perl substitution> <copy> writes the file with the bug to
# copy. It prints why the control proves nothing when the bug does not apply.
seed() {
    local name="$1" file="$2" subst="$3" copy="$4"
    if [ ! -f "$file" ]; then
        echo "BROKEN $name: no file $file"
        return 1
    fi
    cp "$file" "$copy"
    perl -0pi -e "$subst" "$copy"
    if cmp -s "$file" "$copy"; then
        echo "INCONCLUSIVE $name: the bug no longer applies to $file"
        return 1
    fi
}

# compiles reports whether the Go code compiles, tests of both tags included.
# check <name> <log> <command> runs the command that must fail. A test that
# times out also fails, but proves nothing about the bug.
check() {
    local name="$1" log="$2"
    shift 2
    if "$@" >"$log" 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
    elif grep -q 'test timed out after' "$log"; then
        echo "INCONCLUSIVE $name: the check timed out, so it proves nothing"
    else
        echo "caught $name"
    fi
}

compiles() { go vet -tags leanmodel,laraveloracle ./internal/... >/dev/null 2>&1; }

overlay_control() {
    local name="$1" file="$2" subst="$3"
    shift 3
    local dir copy
    dir=$(mktemp -d "$work/overlay.XXXXXX")
    copy="$dir/$(basename "$file")"
    seed "$name" "$file" "$subst" "$copy" || return
    printf '{"Replace":{"%s":"%s"}}\n' "$PWD/$file" "$copy" >"$dir/overlay.json"
    export GOFLAGS="${GOFLAGS:+$GOFLAGS }-overlay=$dir/overlay.json"
    if ! compiles; then
        echo "BROKEN $name: the Go code doesn't compile with the bug, so the compiler catches it, not the check"
    else
        check "$name" "$dir/log" "$@"
    fi
}

in_place_control() {
    local lean="$1" name="$2" file="$3" subst="$4"
    shift 4
    local seeded
    seeded=$(mktemp "$work/seeded.XXXXXX")
    seed "$name" "$file" "$subst" "$seeded" || return
    pending_file=$file pending_backup=$(mktemp "$work/backup.XXXXXX")
    cp "$file" "$pending_backup"
    cp "$seeded" "$file"
    if [[ $file == *.php ]] && ! "${COLLECT_PHP:-php}" -l "$file" >/dev/null 2>&1; then
        echo "BROKEN $name: the PHP code doesn't parse with the bug, so PHP catches it, not the check"
    elif ! $lean && ! compiles; then
        echo "BROKEN $name: the Go code doesn't compile with the bug, so the compiler catches it, not the check"
    elif $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build with the bug, so lake build catches it, not the check"
    else
        check "$name" "$seeded.log" "$@"
    fi
    restore_pending
    if $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build once $file is restored"
    fi
}

rebuild_lean() { (cd proof && lake build collectmodel >/dev/null 2>&1); }

# restore_pending puts back the file a control edits in place. The trap runs it
# when the script stops, so an interrupted run leaves no bug seeded.
pending_file= pending_backup=
restore_pending() {
    if [ -n "$pending_file" ]; then
        cp "$pending_backup" "$pending_file"
        pending_file= pending_backup=
    fi
}
cleanup() {
    restore_pending
    if [ -n "$work" ] && [ -d "$work" ]; then
        rm -r -- "$work"
    fi
}
trap cleanup EXIT
trap 'kill $(jobs -p) 2>/dev/null; wait; cleanup; exit 130' INT TERM

diff_test=(go test -tags leanmodel -count=1 -run TestGoAgreesWithLean ./internal/leanmodel/)

# controls runs the control list. It runs twice: once to count the controls
# this run takes, and once to run them.
controls() {
controls_slice= slice_setup=

# After yield returns false, a method must return.
control "Filter goes on after yield returns false" filter.go \
    's/if keep\(v\) && !yield\(v\) \{\n\t\t\t\treturn\n\t\t\t\}/if keep(v) {\n\t\t\t\tyield(v)\n\t\t\t}/' \
    "${diff_test[@]}"
control "FilterMap goes on after yield returns false" filter_map.go \
    's/if u, ok := f\(v\); ok && !yield\(u\) \{\n\t\t\t\treturn\n\t\t\t\}/if u, ok := f(v); ok {\n\t\t\t\tyield(u)\n\t\t\t}/' \
    "${diff_test[@]}"
control "keyed Map goes on after yield returns false" map.go \
    's/if !yield\(k, f\(k, v\)\) \{\n\t\t\t\treturn\n\t\t\t\}/yield(k, f(k, v))/' \
    "${diff_test[@]}"
control "TakeUntil goes on after yield returns false" take_until.go \
    's/if match\(v\) \|\| !yield\(v\) \{\n\t\t\t\treturn\n\t\t\t\}/if match(v) {\n\t\t\t\treturn\n\t\t\t}\n\t\t\tyield(v)/' \
    "${diff_test[@]}"

# Take(n) reads at most n values.
control "Take yields one value more than n" take.go \
    's/if i\+\+; i == n \{\n\t\t\t\treturn\n\t\t\t\}\n\t\t\}\n\t\}\n\}\n\n\/\/ Take returns the first n pairs/if i++; i == n+1 {\n\t\t\t\treturn\n\t\t\t}\n\t\t}\n\t}\n}\n\n\/\/ Take returns the first n pairs/' \
    "${diff_test[@]}"
control "keyed Take yields one value more than n" take.go \
    's/(for k, v := range c \{\n\t\t\tif !yield\(k, v\) \{\n\t\t\t\treturn\n\t\t\t\}\n\t\t\tif i\+\+; i == n)/$1+1/' \
    "${diff_test[@]}"
control "Take(0) reads and yields" take.go \
    's/\t\tif n == 0 \{\n\t\t\treturn\n\t\t\}\n\t\ti := 0\n\t\tif c == nil \{\n\t\t\treturn\n\t\t\}\n\t\tfor v := range c \{\n\t\t\tif !yield\(v\)/\t\ti := 0\n\t\tif c == nil {\n\t\t\treturn\n\t\t}\n\t\tfor v := range c {\n\t\t\tif !yield(v)/' \
    "${diff_test[@]}"
control "the ring of Take(-n) is one too long" take.go \
    's/next = \(next \+ 1\) % n/next = (next + 1) % (n + 1)/' \
    "${diff_test[@]}"

# Skip and the filtering methods yield what the laws say.
control "Skip skips one value more" skip.go \
    's/(for v := range c \{\n\t\t\tif i )< n/$1<= n/' \
    "${diff_test[@]}"
control "keyed Skip skips one value more" skip.go \
    's/(for k, v := range c \{\n\t\t\tif i )< n/$1<= n/' \
    "${diff_test[@]}"
control "SkipWhile forgets that it has stopped skipping" skip_while.go \
    's/skipping = skipping && match\(v\)/skipping = match(v)/' \
    "${diff_test[@]}"
control "keyed Filter keeps every pair" filter.go \
    's/if keep\(k, v\) && !yield\(k, v\)/if !yield(k, v)/' \
    "${diff_test[@]}"
control "keyed FilterMap keeps the pairs it rejects" filter_map.go \
    's/if u, ok := f\(k, v\); ok && !yield\(k, u\)/if u, _ := f(k, v); !yield(k, u)/' \
    "${diff_test[@]}"
control "TakeUntil yields the value that matches" take_until.go \
    's/(for v := range c \{\n\t\t\tif )match\(v\) \|\| !yield\(v\)/$1!yield(v) || match(v)/' \
    "${diff_test[@]}"
control "keyed TakeUntil yields the pair that matches" take_until.go \
    's/(for k, v := range c \{\n\t\t\tif )match\(k, v\) \|\| !yield\(k, v\)/$1!yield(k, v) || match(k, v)/' \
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
    's/(\t\t\t\tadd\(v\)\n\t\t\t\}\n\t\t\}, f, )false\)/$1true)/' \
    "${diff_test[@]}"
control "keyed SortByDesc sorts the wrong way round" sort_by_desc.go \
    's/(return f\(e\.Key, e\.Value\) \}, )true\)/$1false)/' \
    "${diff_test[@]}"
control "SortBy is not stable" sort_by.go \
    's/slices\.SortStableFunc\(all, func\(a, b sortByKeyed/slices.SortFunc(all, func(a, b sortByKeyed/' \
    "${diff_test[@]}"
# The differential test reaches the sorts through SortBy, which no longer
# calls SortFunc, so a Go test holds SortFunc to a stable sort.
control "SortFunc is not stable" sort_func.go \
    's/slices\.SortStableFunc\(all, cmp\)/slices.SortFunc(all, cmp)/' \
    go test -count=1 -run '^TestSortFuncIsStable$' .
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
    's/len\(buf\) < size \{\n\t\t\t\t\tcontinue/len(buf) <= size {\n\t\t\t\t\tcontinue/' \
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
    's/leanGenList\(r, world, leanIntArg\(r, 0, 0, 1,/leanGenList(r, world, leanIntArg(r, 1, 1, 1,/' \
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
    's/pure \(stream tag \(fun i => items\[i\]\?\) limit 0\)/pure (stream tag (fun i => items[i]?) (limit + 1) 0)/' \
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
control --lean "the model's FilterMap keeps what its predicate drops" proof/Main.lean \
    's/if keep x then some \(f x\) else none/if keep x then some (f x) else some x/' \
    "${diff_test[@]}"
control --lean "the model pads with zero" proof/Main.lean \
    's/\(fun j => j\.getObjValAs\? Int "fill"\)/(fun _ => pure 0)/' \
    "${diff_test[@]}"
control --lean "the model's SplitIn is Split" proof/Main.lean \
    's/Proc\.splitInCall \(← g/Proc.splitCall (← g/' \
    "${diff_test[@]}"

# A method over several sources reads them in the order, and as far, as the
# laws say, and returns when yield returns false.
control "Concat goes on after yield returns false" concat.go \
    's/for v := range source\.Seq\(\) \{\n\t\t\t\tif !yield\(v\) \{\n\t\t\t\t\treturn\n\t\t\t\t\}/for v := range source.Seq() {\n\t\t\t\tyield(v)/' \
    "${diff_test[@]}"
control "keyed Concat goes on after yield returns false" concat.go \
    's/for k, v := range source\.Seq\(\) \{\n\t\t\t\tif !yield\(k, v\) \{\n\t\t\t\t\treturn\n\t\t\t\t\}/for k, v := range source.Seq() {\n\t\t\t\tyield(k, v)/' \
    "${diff_test[@]}"
control "Concat reads others before the collection" concat.go \
    's/slices\.Concat\(\[\]Collection\[T\]\{c\}, others\)/slices.Concat(others, []Collection[T]{c})/' \
    "${diff_test[@]}"
control "keyed Concat reads others before the collection" concat.go \
    's/slices\.Concat\(\[\]KeyedCollection\[K, V\]\{c\}, others\)/slices.Concat(others, []KeyedCollection[K, V]{c})/' \
    "${diff_test[@]}"
control "Concat drops its last source" concat.go \
    's/for _, source := range sources \{\n\t\t\tfor v := range/for _, source := range sources[:len(sources)-1] {\n\t\t\tfor v := range/' \
    "${diff_test[@]}"
control "keyed Concat drops its last source" concat.go \
    's/for _, source := range sources \{\n\t\t\tfor k, v := range/for _, source := range sources[:len(sources)-1] {\n\t\t\tfor k, v := range/' \
    "${diff_test[@]}"

control "Zip2 ends with the shorter one" zip2.go \
    's/if !okT && !okU \{/if !okT || !okU {/' \
    "${diff_test[@]}"
control "Zip2 pulls other before the collection" zip2.go \
    's/(\t\t\tt, okT := nextT\(\)\n)(\t\t\tu, okU := nextU\(\)\n)/$2$1/' \
    "${diff_test[@]}"
control "Zip2 does not stop the collection" zip2.go \
    's/\t\tdefer stopT\(\)\n/\t\t_ = stopT\n/' \
    "${diff_test[@]}"
control "Zip2 does not stop other" zip2.go \
    's/\t\tdefer stopU\(\)\n/\t\t_ = stopU\n/' \
    "${diff_test[@]}"
control "Zip2 stops the collection before other" zip2.go \
    's/\t\tdefer stopT\(\)\n(\t\tnextU, stopU := iter\.Pull\(other\.Seq\(\)\)\n\t\tdefer stopU\(\)\n)/$1\t\tdefer stopT()\n/' \
    "${diff_test[@]}"
control "Zip2 pads other with 1, not the zero value" zip2.go \
    's/(\t\t\tu, okU := nextU\(\)\n)/$1\t\t\tif !okU {\n\t\t\t\tif one, ok := any(1).(U); ok {\n\t\t\t\t\tu = one\n\t\t\t\t}\n\t\t\t}\n/' \
    "${diff_test[@]}"
control "Zip2 pads the collection with 1, not the zero value" zip2.go \
    's/(\t\t\tt, okT := nextT\(\)\n)/$1\t\t\tif !okT {\n\t\t\t\tif one, ok := any(1).(T); ok {\n\t\t\t\t\tt = one\n\t\t\t\t}\n\t\t\t}\n/' \
    "${diff_test[@]}"

control "Zip3 ends with the shortest" zip3.go \
    's/if !okT && !okU && !okV \{/if !okT || !okU || !okV {/' \
    "${diff_test[@]}"
control "Zip3 pulls the third before the second" zip3.go \
    's/(\t\t\tu, okU := nextU\(\)\n)(\t\t\tv, okV := nextV\(\)\n)/$2$1/' \
    "${diff_test[@]}"
control "Zip3 does not stop the second" zip3.go \
    's/\t\tdefer stopU\(\)\n/\t\t_ = stopU\n/' \
    "${diff_test[@]}"
control "Zip3 stops the first before the others" zip3.go \
    's/\t\tdefer stopT\(\)\n(\t\tnextU, stopU := iter\.Pull\(us\.Seq\(\)\)\n\t\tdefer stopU\(\)\n\t\tnextV, stopV := iter\.Pull\(vs\.Seq\(\)\)\n\t\tdefer stopV\(\)\n)/$1\t\tdefer stopT()\n/' \
    "${diff_test[@]}"
control "Zip3 pads the third with 1, not the zero value" zip3.go \
    's/(\t\t\tv, okV := nextV\(\)\n)/$1\t\t\tif !okV {\n\t\t\t\tif one, ok := any(1).(V); ok {\n\t\t\t\t\tv = one\n\t\t\t\t}\n\t\t\t}\n/' \
    "${diff_test[@]}"

control "Zip4 ends with the shortest" zip4.go \
    's/if !okT && !okU && !okV && !okW \{/if !okT || !okU || !okV || !okW {/' \
    "${diff_test[@]}"
control "Zip4 pulls the first after the last" zip4.go \
    's/(\t\t\tt, okT := nextT\(\)\n)(\t\t\tu, okU := nextU\(\)\n\t\t\tv, okV := nextV\(\)\n\t\t\tw, okW := nextW\(\)\n)/$2$1/' \
    "${diff_test[@]}"
control "Zip4 does not stop the third" zip4.go \
    's/\t\tdefer stopV\(\)\n/\t\t_ = stopV\n/' \
    "${diff_test[@]}"
control "Zip4 stops the last before the one before it" zip4.go \
    's/\t\tdefer stopV\(\)\n(\t\tnextW, stopW := iter\.Pull\(ws\.Seq\(\)\)\n\t\tdefer stopW\(\)\n)/$1\t\tdefer stopV()\n/' \
    "${diff_test[@]}"

control "Zip5 ends with the shortest" zip5.go \
    's/if !okT && !okU && !okV && !okW && !okX \{/if !okT || !okU || !okV || !okW || !okX {/' \
    "${diff_test[@]}"
control "Zip5 pulls the fourth before the third" zip5.go \
    's/(\t\t\tv, okV := nextV\(\)\n)(\t\t\tw, okW := nextW\(\)\n)/$2$1/' \
    "${diff_test[@]}"
control "Zip5 does not stop the last" zip5.go \
    's/\t\tdefer stopX\(\)\n/\t\t_ = stopX\n/' \
    "${diff_test[@]}"
control "Zip5 stops the second before the third" zip5.go \
    's/\t\tdefer stopU\(\)\n(\t\tnextV, stopV := iter\.Pull\(vs\.Seq\(\)\)\n\t\tdefer stopV\(\)\n)/$1\t\tdefer stopU()\n/' \
    "${diff_test[@]}"

control "CrossJoin of an empty other reads the collection" cross_join.go \
    's/\t\tif len\(others\) == 0 \{\n(\t\t\t\/\/.*\n)+\t\t\treturn\n\t\t\}\n//' \
    "${diff_test[@]}"
control "CrossJoin goes through other for each value of the collection the wrong way round" cross_join.go \
    's/for t := range c \{\n\t\t\tfor _, u := range others \{/for _, u := range others {\n\t\t\tfor t := range c.Seq() {/' \
    "${diff_test[@]}"
control "CrossJoin reads the collection whole before other" cross_join.go \
    's/(\t\tothers := other\.All\(\)\n)/\t\t_ = c.All()\n$1/' \
    "${diff_test[@]}"
control "CrossJoin reads only two values of other" cross_join.go \
    's/others := other\.All\(\)/others := other.Take(2).All()/' \
    "${diff_test[@]}"

control "Union keeps the first value of a key that other has twice" union.go \
    's/\t\t\t\tvs\[i\] = v\n\t\t\t\tcontinue/\t\t\t\t_ = i\n\t\t\t\tcontinue/' \
    "${diff_test[@]}"
control "Union yields a pair of other whose key the collection has" union.go \
    's/\t\t\t\tused\[i\] = true\n/\t\t\t\t_ = i\n/' \
    "${diff_test[@]}"
control "Union reads the collection before other" union.go \
    's/(\t\tindex := map\[K\]int\{\}\n)/\t\tfor range c.Seq() {\n\t\t}\n$1/' \
    "${diff_test[@]}"
control "Union loses the last pair of other" union.go \
    's/for i, k := range ks \{/for i, k := range ks[:max(len(ks)-1, 0)] {/' \
    "${diff_test[@]}"

control "Replace does not use the value of other" replace.go \
    's/v, used\[i\] = vs\[i\], true/used[i] = true/' \
    "${diff_test[@]}"
control "Replace does not yield the pairs of other that the collection lacks" replace.go \
    's/\t\tfor i, k := range ks \{\n\t\t\tif !used\[i\] && !yield\(k, vs\[i\]\) \{\n\t\t\t\treturn\n\t\t\t\}\n\t\t\}\n//' \
    "${diff_test[@]}"
control "Replace keeps the first value of a key that other has twice" replace.go \
    's/\t\t\t\tvs\[i\] = v\n\t\t\t\tcontinue/\t\t\t\t_ = i\n\t\t\t\tcontinue/' \
    "${diff_test[@]}"

control "Combine reads the values before the keys" combine.go \
    's/ks, vs := keys\.All\(\), values\.All\(\)/vs := values.All()\n\tks := keys.All()/' \
    "${diff_test[@]}"
control "Combine returns an error only when there are more keys" combine.go \
    's/if len\(ks\) != len\(vs\) \{/if len(ks) > len(vs) {/' \
    "${diff_test[@]}"
control "Combine returns an error every time" combine.go \
    's/if len\(ks\) != len\(vs\) \{/if true {/' \
    "${diff_test[@]}"

control "MustCombine does not panic for more values than keys" must_combine.go \
    's/\t\tif _, ok := next\(\); ok \{\n\t\t\tpanic\(fmt\.Errorf\("%w: more values than keys", ErrLengthMismatch\)\)\n\t\t\}\n//' \
    "${diff_test[@]}"
control "MustCombine does not stop the values" must_combine.go \
    's/\t\tdefer stop\(\)\n/\t\t_ = stop\n/' \
    "${diff_test[@]}"
control "MustCombine does not panic for more keys than values" must_combine.go \
    's/panic\(fmt\.Errorf\("%w: more keys than values", ErrLengthMismatch\)\)/return/' \
    "${diff_test[@]}"

control "Zip2 goes on after yield returns false" zip2.go \
    's/if !yield\(Z\(Tuple2\[T, U\]\{t, u\}\)\) \{\n\t\t\t\treturn\n\t\t\t\}/yield(Z(Tuple2[T, U]{t, u}))/' \
    "${diff_test[@]}"
control "CrossJoin goes on after yield returns false" cross_join.go \
    's/if !yield\(Z\(Tuple2\[T, U\]\{t, u\}\)\) \{\n\t\t\t\t\treturn\n\t\t\t\t\}/yield(Z(Tuple2[T, U]{t, u}))/' \
    "${diff_test[@]}"
control "Union goes on after yield returns false" union.go \
    's/if !yield\(k, v\) \{\n\t\t\t\t\treturn\n\t\t\t\t\}/yield(k, v)/' \
    "${diff_test[@]}"
control "Union goes on after yield returns false for the pairs of other" union.go \
    's/if !used\[i\] && !yield\(k, vs\[i\]\) \{\n\t\t\t\treturn\n\t\t\t\}/if !used[i] {\n\t\t\t\tyield(k, vs[i])\n\t\t\t}/' \
    "${diff_test[@]}"
control "Replace yields a pair of other that the collection replaced again" replace.go \
    's/v, used\[i\] = vs\[i\], true/v = vs[i]/' \
    "${diff_test[@]}"
control "Replace goes on after yield returns false" replace.go \
    's/if !yield\(k, v\) \{\n\t\t\t\t\treturn\n\t\t\t\t\}/yield(k, v)/' \
    "${diff_test[@]}"
control "Combine yields the values in the wrong order" combine.go \
    's/if !yield\(k, vs\[i\]\)/if !yield(k, vs[len(vs)-1-i])/' \
    "${diff_test[@]}"
control "MustCombine goes on after yield returns false" must_combine.go \
    's/if !yield\(k, v\) \{\n\t\t\t\treturn\n\t\t\t\}/yield(k, v)/' \
    "${diff_test[@]}"

# The generator has to make the shapes of a method over several sources.
control "the generator makes no closing source" internal/leanmodel/multi_test.go \
    's/Closing: r\.IntN\(2\) == 0/Closing: r.IntN(2) < 0/' \
    "${diff_test[@]}"
control "the generator makes sources of equal length only" internal/leanmodel/multi_test.go \
    's/equal := r\.IntN\(3\) == 0/equal := true/' \
    "${diff_test[@]}"
control "the generator never makes an endless collection with an empty other for CrossJoin" internal/leanmodel/multi_test.go \
    's/if method == "crossJoin" && round%4 == 0 \{/if method == "crossJoin" \&\& round%4 == 5 {/' \
    "${diff_test[@]}"
control "the generator never repeats a key" internal/leanmodel/lean_test.go \
    's/src\.pairs\[i\] = \[2\]int\{r\.IntN\(4\), r\.IntN\(10\) - 2\}/src.pairs[i] = [2]int{i, r.IntN(10) - 2}/' \
    "${diff_test[@]}"
control "the generator gives no method to what a method over several sources returns" internal/leanmodel/multi_test.go \
    's/if !clean && leanMultiKeyedResult\(method\) && r\.IntN\(2\) == 0 \{/if false {/' \
    "${diff_test[@]}"

control --lean "the model ignores that a source closes" proof/Main.lean \
    's/\(if closing then Proc\.closeWith i src else src\)/src/' \
    "${diff_test[@]}"
control --lean "the model writes a row of Zip with semicolons" proof/Main.lean \
    's/def showRow \(l : List Int\) : String := ","\.intercalate/def showRow (l : List Int) : String := ";".intercalate/' \
    "${diff_test[@]}"
control --lean "the model swaps the sources of a method over two" proof/Main.lean \
    's/\| \[x, y\] => pure \(x, y\)/| [x, y] => pure (y, x)/' \
    "${diff_test[@]}"
control --lean "the model drops the methods after Concat" proof/Main.lean \
    's/chain \(← opsOf intOp j\) \(Proc\.concat \(← ints\)\)/Proc.concat (← ints)/' \
    "${diff_test[@]}"
control --lean "the model drops the methods after Union" proof/Main.lean \
    's/chain \(← opsOf pairOp j\) \(Proc\.union c o\)/Proc.union c o/' \
    "${diff_test[@]}"
control --lean "the model forgets the reads of a call to Combine" proof/Main.lean \
    's/answerAfter showPair call\.events \(\(chain/answerAfter showPair [] ((chain/' \
    "${diff_test[@]}"
control --lean "the model's Combine error is a return" proof/Main.lean \
    's/\("outcome", Json\.str "callerror"\)/("outcome", Json.str "returned")/' \
    "${diff_test[@]}"

# The controls of a slice that has its own world are in scripts/controls.d,
# one file for each slice, which use control and diff_test above.
for slice_controls in scripts/controls.d/*.sh; do
    [ -e "$slice_controls" ] || continue
    controls_slice=$(basename "$slice_controls" .sh) slice_setup=
    . "$slice_controls"
done
}

# Count the controls this run takes, so that each line can say how far it is.
# control returns before a slice's setup, so counting runs nothing.
counting=true
controls
total=$ran
if [ "$total" -eq 0 ]; then
    echo "no control ran" >&2
    exit 2
fi
control_index=0 ran=0 counting=false
controls
while [ ${#running[@]} -gt 0 ]; do
    print_finished
    sleep 0.2
done
wait

echo
echo "== $total controls, in file order"
missed=0
for ((i = 1; i <= control_index; i++)); do
    [ -f "$work/$i" ] || continue
    while IFS= read -r line; do
        printf '%s  %s\n' "$(colored "${line%% *}")" "${line#* }"
    done <"$work/$i"
    if grep -qv '^caught ' "$work/$i"; then
        missed=$((missed + 1))
    fi
done
if [ "$missed" -ne 0 ]; then
    echo "$missed of $total controls not caught"
    exit 1
fi
if [ "$failed" -ne 0 ]; then
    echo "all $total controls caught, but a check fails with no bug seeded"
    exit 1
fi
echo "all $total controls caught"
