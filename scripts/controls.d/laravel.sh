# The controls of the Laravel oracle, internal/laraveloracle. Sourced by
# scripts/controls.sh, which has control. Each bug is in one of the three
# sides the oracle holds together, or in the oracle itself: the Lean port of
# Laravel, oracle.php that runs Laravel, collect, and the generator and the
# comparison of oracle_test.go. A bug in the port or in oracle.php makes the
# port differ from Laravel, and a bug in collect makes collect differ.
oracle_test=(go test -tags laraveloracle -count=1 ./internal/laraveloracle/)

# A check that fails with no bug seeded would "catch" every bug below. So the
# oracle must pass first, which also needs COLLECT_PHP and COLLECT_LARAVEL.
# control runs this before the first control below that it runs.
laravel_baseline() {
    if ! "${oracle_test[@]}" >/dev/null 2>&1; then
        echo "BROKEN laravel: the oracle fails with no bug seeded, so no control below can show it catches a bug"
        failed=1
    fi
}
slice_setup=laravel_baseline

# The port of Laravel must be Laravel.
control --lean "laravel port: take yields one value past the limit" proof/Collect/Laravel.lean \
    's/\(if i \+ 1 = n then \.brk else \.cont \(i \+ 1\)\)/(if i = n then .brk else .cont (i + 1))/' \
    "${oracle_test[@]}"
control --lean "laravel port: skip of a negative count skips nothing" proof/Collect/Laravel.lean \
    's/\| some count => if count ≠ 0 then/| some count => if count > 0 then/' \
    "${oracle_test[@]}"
control --lean "laravel port: chunk drops the last, short chunk" proof/Collect/Laravel.lean \
    's/\(fun buf => if buf\.isEmpty then \.done else Proc\.emitAll \[buf\]\)/(fun _ => .done)/' \
    "${oracle_test[@]}"
control --lean "laravel port: sortByDesc moves the later of two equal values first" proof/Collect/Laravel.lean \
    's/if desc then decide \(f x ≥ f y\)/if desc then decide (f x > f y)/' \
    "${oracle_test[@]}"
control --lean "laravel port: splitIn rounds the size of a group down" proof/Collect/Laravel.lean \
    's/chunk \(\(\(count : Int\) \+ n - 1\) \/ n\) c/chunk ((count : Int) \/ n) c/' \
    "${oracle_test[@]}"
control --lean "laravel port: nth numbers its values from 1" proof/Collect/Laravel.lean \
    's/Ctl\.yieldThen \(\(s\.2 : Int\), p\.2\)/Ctl.yieldThen (((s.2 + 1 : Nat) : Int), p.2)/' \
    "${oracle_test[@]}"
control --lean "laravel port: nth of a step under 1 yields nothing, where Laravel throws" proof/Collect/Laravel.lean \
    's/if step < 1 then none/if step < 1 then some .done/' \
    "${oracle_test[@]}"
control --lean "laravel port: sliding never skips a value" proof/Collect/Laravel.lean \
    's/\(\(put s\.1 p\)\.drop step, step - size\)/((put s.1 p).drop step, 0)/' \
    "${oracle_test[@]}"
control --lean "laravel port: before returns the value that matches" proof/Collect/Laravel.lean \
    's/if m p then \.ret prev else/if m p then .ret (.int p.2) else/' \
    "${oracle_test[@]}"
control --lean "laravel port: avg divides by one more" proof/Collect/Laravel.lean \
    's/Float\.ofInt s\.1 \/ Float\.ofNat s\.2/Float.ofInt s.1 \/ Float.ofNat (s.2 + 1)/' \
    "${oracle_test[@]}"
control --lean "laravel request: a callback of the key reads the value" proof/Main.lean \
    's/\| \.ok "key" => pure \(·\.1\)(\n  \| \.ok "sum")/| .ok "key" => pure (·.2)$1/' \
    "${oracle_test[@]}"

# oracle.php must run Laravel as the requests say.
control "oracle.php: a callback of the key reads the value" internal/laraveloracle/oracle.php \
    's/\x27key\x27 => fn \(int \$v, int \$k\): int => \$k,/\x27key\x27 => fn (int \$v, int \$k): int => \$v,/' \
    "${oracle_test[@]}"
control "oracle.php: the list source logs no read" internal/laraveloracle/oracle.php \
    's/(foreach \(\$items as \$v\) \{\n)\s*Log::\$events\[\] = \x27r\x27;\n/$1/' \
    "${oracle_test[@]}"

# collect must do what Laravel does.
control "laravel: Skip skips one value more" skip.go \
    's/(for v := range c \{\n\t\t\tif i )< n/$1<= n/' \
    "${oracle_test[@]}"
control "laravel: SortByDesc sorts up" sort_by_desc.go \
    's/(\t\t\t\tadd\(v\)\n\t\t\t\}\n\t\t\}, f, )true\)/$1false)/' \
    "${oracle_test[@]}"
control "laravel: JoinFinalBy adds the final glue to one value" join_final_by.go \
    's/\t\treturn values\[0\]\n/\t\treturn values[0] + finalGlue\n/' \
    "${oracle_test[@]}"
control "laravel: Sliding never skips a value" sliding.go \
    's/window, skip = window\[:0\], step-size/window, skip = window[:0], 0/' \
    "${oracle_test[@]}"
control "laravel: Before returns the value that matches" before.go \
    's/return previous, has/_, _ = previous, has\n\t\t\treturn v, true/' \
    "${oracle_test[@]}"
control "laravel: Pad adds one value too many" pad.go \
    's/for ; n < size; n\+\+/for ; n <= size; n++/' \
    "${oracle_test[@]}"
control "laravel: AvgBy divides by one more" avg_by.go \
    's/return sum \/ float64\(n\), true/return sum \/ float64(n+1), true/' \
    "${oracle_test[@]}"

# The generator must make each shape, and the comparison must compare.
control "laravel oracle: the generator makes no endless source" internal/laraveloracle/oracle_test.go \
    's/if g\.r\.IntN\(5\) == 0 \{\n\t\treturn source\{Kind: "endless"/if g.r.IntN(5) < 0 {\n\t\treturn source{Kind: "endless"/' \
    "${oracle_test[@]}"
control "laravel oracle: the consumer never stops" internal/laraveloracle/oracle_test.go \
    's/g\.r\.IntN\(5\) < 2 \{/g.r.IntN(5) < 0 {/' \
    "${oracle_test[@]}"
control "laravel oracle: the generator never makes a negative count for Take or Skip" internal/laraveloracle/oracle_test.go \
    's/o\.N = g\.between\(-4, 6\)/o.N = g.between(0, 6)/' \
    "${oracle_test[@]}"
control "laravel oracle: collect is compared with Laravel's run of the next request" internal/laraveloracle/oracle_test.go \
    's/if got\.String\(\) == laravel\[i\]\.String\(\) \{/if got.String() == laravel[(i+1)%len(laravel)].String() {/' \
    "${oracle_test[@]}"
control "laravel oracle: collect writes a float in decimal" internal/laraveloracle/oracle_test.go \
    's/return fmt\.Sprintf\("f:%016x", math\.Float64bits\(f\)\)/return fmt.Sprintf("f:%v", math.Float64bits(f))/' \
    "${oracle_test[@]}"
