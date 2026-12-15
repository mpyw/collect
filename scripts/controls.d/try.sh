# The controls of TryCollection and TryKeyedCollection. Sourced by
# scripts/controls.sh, which has control. The test of the world try is run
# alone, so that a control is caught by it.
try_test=(go test -tags leanmodel -count=1 -run '^TestGoAgreesWithLeanTry$' ./internal/leanmodel/)

control "try: Try goes on after yield returns false" try.go \
    's/\t\t\tif !yield\(v, nil\) \{\n\t\t\t\treturn\n\t\t\t\}\n\t\t\}\n\t\}\}\n\}\n\n/\t\t\tyield(v, nil)\n\t\t}\n\t}}\n}\n\n/' \
    "${try_test[@]}"
control "try: Map calls f with an error from before" map.go \
    's/\t\t\tif err == nil \{\n\t\t\t\tif u, err = f\(e\)/\t\t\tif true {\n\t\t\t\tif u, err = f(e)/' \
    "${try_test[@]}"
control "try: Map drops the error of f" map.go \
    's/if u, err = f\(e\); err != nil \{/if u, _ = f(e); err != nil {/' \
    "${try_test[@]}"
control "try: Filter drops an error from before" filter.go \
    's/(func filterTry.*?)\t\t\tif err == nil \{\n\t\t\t\tvar ok bool/$1\t\t\tif err != nil {\n\t\t\t\tcontinue\n\t\t\t}\n\t\t\t{\n\t\t\t\tvar ok bool/s' \
    "${try_test[@]}"
control "try: Filter keeps a value keep fails on" filter.go \
    's/if ok, err = keep\(e\); err == nil && !ok \{/if ok, _ = keep(e); !ok {/' \
    "${try_test[@]}"
control "try: TakeWhile ends at an error from before" take_while.go \
    's/(func takeWhileTry.*?)\t\t\t\tif !yield\(e, err\) \{\n\t\t\t\t\treturn\n\t\t\t\t\}\n\t\t\t\tcontinue/$1\t\t\t\tyield(e, err)\n\t\t\t\treturn/s' \
    "${try_test[@]}"
control "try: TakeWhile goes on after match fails" take_while.go \
    's/\t\t\t\tyield\(zero, err\)\n\t\t\t\treturn\n/\t\t\t\tif !yield(zero, err) {\n\t\t\t\t\treturn\n\t\t\t\t}\n\t\t\t\tcontinue\n/' \
    "${try_test[@]}"
control "try: Take does not count an error" take.go \
    's/(func takeTry.*?)\t\t\tif i\+\+; i == n \{/$1\t\t\tif err != nil {\n\t\t\t\tcontinue\n\t\t\t}\n\t\t\tif i++; i == n {/s' \
    "${try_test[@]}"
control "try: Take of a negative count takes the first" take.go \
    's/(func takeTry.*?)\tif n < 0 \{/$1\tif n < -100 {/s' \
    "${try_test[@]}"
control "try: Skip does not count an error" skip.go \
    's/(func skipTry.*?)\t\t\tif i < n \{/$1\t\t\tif i < n \&\& err == nil {/s' \
    "${try_test[@]}"
control "try: Each calls f after an error" each.go \
    's/(func eachTry.*?)\t\tif err != nil \{\n\t\t\treturn err\n\t\t\}\n/$1\t\t_ = err\n/s' \
    "${try_test[@]}"
control "try: First skips an error" first.go \
    's/(func firstTry.*?for e, err := range seq \{\n)/$1\t\tif err != nil {\n\t\t\tcontinue\n\t\t}\n/s' \
    "${try_test[@]}"
control "try: Count counts an error" count.go \
    's/(func countTry.*?)\t\tif err != nil \{\n\t\t\treturn 0, err\n\t\t\}\n/$1\t\t_ = err\n/s' \
    "${try_test[@]}"
control "try: All reads on past an error" all.go \
    's/(func \(c TryCollection\[T\]\) All.*?)\t\t\treturn nil, err\n/$1\t\t\tcontinue\n/s' \
    "${try_test[@]}"
control "try: ToMap keeps the first value of a key" to_map.go \
    's/(func \(c TryKeyedCollection.*?)\t\tm\[e\.Key\] = e\.Value\n/$1\t\tif _, ok := m[e.Key]; !ok {\n\t\t\tm[e.Key] = e.Value\n\t\t}\n/s' \
    "${try_test[@]}"
control "try: EagerJoinErrors keeps only the last error" eager_join_errors.go \
    's/\t\t\terrs = append\(errs, err\)\n/\t\t\terrs = []error{err}\n/' \
    "${try_test[@]}"
control "try: SkipErrors stops at an error" skip_errors.go \
    's/(func \(c TryCollection\[T\]\) SkipErrors.*?)if err == nil && !yield\(v\) \{/$1if err != nil || !yield(v) {/s' \
    "${try_test[@]}"
control "try: Must skips an error" must.go \
    's/(func \(c TryCollection\[T\]\) Must.*?)\t\t\t\tpanic\(err\)\n/$1\t\t\t\tcontinue\n/s' \
    "${try_test[@]}"
control "try: PartitionErrors puts an error with the values" partition_errors.go \
    's/add\(tryResult\[E\]\{e, err\}, err == nil\)/add(tryResult[E]{e, err}, true)/' \
    "${try_test[@]}"
control "try: keyed Map drops the key" map.go \
    's/return Entry\[K, U\]\{e\.Key, u\}, err/return Entry[K, U]{Value: u}, err/' \
    "${try_test[@]}"
control "try: the generator never fails a function" internal/leanmodel/try_test.go \
    's/\tif r\.IntN\(2\) == 0 \{\n\t\treturn leanPred\{kind: "false"\}\n\t\}\n\treturn leanGenPred\(r, 1\)/\treturn leanPred{kind: "false"}/' \
    "${try_test[@]}"
control "try: the generator makes no source error" internal/leanmodel/try_test.go \
    's/req\.ErrMod = leanIntArg\(r, 0, 2, 3, 3, 4\)/req.ErrMod = 0/' \
    "${try_test[@]}"

control --lean "try: the model's Map ignores the error of f" proof/Main.lean \
    's/pure \(mapV \(fun v => failing fail f\.eval \(sel v\)\)\)/pure (mapV (fun v => .ok (f.eval (sel v))))/' \
    "${try_test[@]}"
control --lean "try: the model's TakeWhile is Filter" proof/Main.lean \
    's/pure \(Proc\.takeWhileTry \(fun v => failing/pure (Proc.filterTry (fun v => failing/' \
    "${try_test[@]}"
control --lean "try: the model's Take is Skip" proof/Main.lean \
    's/\| "take" => pure \(Proc\.takeTry /| "take" => pure (Proc.skipTry /' \
    "${try_test[@]}"
control --lean "try: the model's Must is SkipErrors" proof/Main.lean \
    's/\| "must" => pure \(answer fmt \(\(Proc\.must c\)/| "must" => pure (answer fmt ((Proc.skipErrors c)/' \
    "${try_test[@]}"
