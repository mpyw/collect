# The controls of the laws: fusion, Take and Skip, Chunk then flatten, and the
# keys that keyed methods keep. Sourced by scripts/controls.sh, which has
# control. The laws test is run alone, so that a control is caught by it.
laws_test=(go test -tags leanmodel -count=1 -run '^TestGoAgreesWithLeanLaws$' ./internal/leanmodel/)

# The Go methods do what the laws say, on both sides of each law.
control "laws: Take yields one value more than n" take.go \
    's/if i\+\+; i == n \{\n\t\t\t\treturn\n\t\t\t\}\n\t\t\}\n\t\}\}\n\}\n\n\/\/ Take returns the first n pairs/if i++; i == n+1 {\n\t\t\t\treturn\n\t\t\t}\n\t\t}\n\t}}\n}\n\n\/\/ Take returns the first n pairs/' \
    "${laws_test[@]}"
control "laws: Skip skips one value more" skip.go \
    's/(for v := range c\.Seq\(\) \{\n\t\t\tif i )< n/$1<= n/' \
    "${laws_test[@]}"
control "laws: Reject keeps what it should drop" reject.go \
    's/return !drop\(v\)/return drop(v)/' \
    "${laws_test[@]}"
control "laws: Chunk drops the last, short chunk" chunk.go \
    's/\t\tif len\(buf\) > 0 \{\n\t\t\tyield\(C\(Of\(buf\.\.\.\)\)\)\n\t\t\}\n//' \
    "${laws_test[@]}"
control "laws: keyed Map gives every pair the zero key" map.go \
    's/if !yield\(k, f\(k, v\)\) \{/var zero K\n\t\t\tif !yield(zero, f(k, v)) {/' \
    "${laws_test[@]}"
control "laws: Keys skips the first key" keys.go \
    's/(\t\tfor k := range c\.Seq\(\) \{\n)/\t\ti := 0\n$1\t\t\tif i++; i == 1 {\n\t\t\t\tcontinue\n\t\t\t}\n/' \
    "${laws_test[@]}"
control "laws: Concat drops its last source" concat.go \
    's/for _, source := range sources \{\n\t\t\tfor v := range/for _, source := range sources[:len(sources)-1] {\n\t\t\tfor v := range/' \
    "${laws_test[@]}"
control "laws: Union yields a pair of other whose key the collection has" union.go \
    's/\t\t\t\tused\[i\] = true\n/\t\t\t\t_ = i\n/' \
    "${laws_test[@]}"

# The model, which the proofs don't pin, builds what a law says is one chain.
control --lean "laws: the model's and is or" proof/Main.lean \
    's/\| \.and p q, x => p\.eval x && q\.eval x/| .and p q, x => p.eval x || q.eval x/' \
    "${laws_test[@]}"
control --lean "laws: the model composes the functions the wrong way round" proof/Main.lean \
    's/\| \.comp g f, x => g\.eval \(f\.eval x\)/| .comp g f, x => f.eval (g.eval x)/' \
    "${laws_test[@]}"
control --lean "laws: the model asks a predicate of the value, not of what the function makes" proof/Main.lean \
    's/\| \.after p f, x => p\.eval \(f\.eval x\)/| .after p _, x => p.eval x/' \
    "${laws_test[@]}"
control --lean "laws: the model drops the methods after Keys()" proof/Main.lean \
    's/\(chain \(← afterOps j\) \(Proc\.keys c\)\)\.trace/(Proc.keys c).trace/' \
    "${laws_test[@]}"

# A check of a law fails on a law that is false of Go.
control "laws: the check says Map fusion composes the other way" internal/leanmodel/laws_test.go \
    's/mapOp\(leanComp\(g, f\), sel\)/mapOp(leanComp(f, g), sel)/' \
    "${laws_test[@]}"
control "laws: the check says Filter fusion is Or" internal/leanmodel/laws_test.go \
    's/leanAnd\(q, p\), sel\)\}\n\tcase "rejectReject"/leanOr(q, p), sel)}\n\tcase "rejectReject"/' \
    "${laws_test[@]}"
control "laws: the check says Take and Skip split for every n" internal/leanmodel/laws_test.go \
    's/if same != empty \{/if !same {/' \
    "${laws_test[@]}"
control "laws: the check says a cut source flattens whole" internal/leanmodel/laws_test.go \
    's/exact := want\[:len\(want\)\/g\.n\*g\.n\]/exact := want/' \
    "${laws_test[@]}"

# The generator has to make the shapes the laws are about.
control "laws: the generator never makes a negative split" internal/leanmodel/laws_test.go \
    's/5, -1, -2, -3, -length-1, math\.MinInt, math\.MaxInt\)\n\t\tmethod := "concat"/5, math.MaxInt)\n\t\tmethod := "concat"/' \
    "${laws_test[@]}"
control "laws: the generator never makes Skip of Take at a count of 0" internal/leanmodel/laws_test.go \
    's/\t\tm = 0\n/\t\tm = 1\n/' \
    "${laws_test[@]}"
control "laws: the generator never stops the consumer early" internal/leanmodel/laws_test.go \
    's/for stop := -1; stop <= bound\+1; stop\+\+/for stop := -1; stop < 0; stop++/' \
    "${laws_test[@]}"
control "laws: the generator never makes a Reverse after Keys()" internal/leanmodel/laws_test.go \
    's/leanGenOp\(r, "reverse", true, length\)/leanGenOp(r, "take", true, length)/' \
    "${laws_test[@]}"
control "laws: the generator never fuses Filter after Map" internal/leanmodel/laws_test.go \
    's/"rejectReject", "filterMap", "filterComm",\n/"rejectReject", "filterComm",\n/' \
    "${laws_test[@]}"
