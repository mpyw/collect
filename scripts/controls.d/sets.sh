# The controls of the set operations: Diff and Intersect. Sourced by
# scripts/controls.sh, which has control and diff_test.

# After yield returns false, a method must return.
control "DiffBy goes on after yield returns false" diff_by.go \
    's/if _, ok := in\[f\(v\)\]; !ok && !yield\(v\) \{\n\t\t\t\treturn\n\t\t\t\}/if _, ok := in[f(v)]; !ok {\n\t\t\t\tyield(v)\n\t\t\t}/' \
    "${diff_test[@]}"
control "keyed DiffBy goes on after yield returns false" diff_by.go \
    's/if _, ok := in\[f\(v\)\]; !ok && !yield\(k, v\) \{\n\t\t\t\treturn\n\t\t\t\}/if _, ok := in[f(v)]; !ok {\n\t\t\t\tyield(k, v)\n\t\t\t}/' \
    "${diff_test[@]}"
control "IntersectBy goes on after yield returns false" intersect_by.go \
    's/if _, ok := in\[f\(v\)\]; ok && !yield\(v\) \{\n\t\t\t\treturn\n\t\t\t\}/if _, ok := in[f(v)]; ok {\n\t\t\t\tyield(v)\n\t\t\t}/' \
    "${diff_test[@]}"
control "DiffKeys goes on after yield returns false" diff_keys.go \
    's/if _, ok := in\[k\]; !ok && !yield\(k, v\) \{\n\t\t\t\treturn\n\t\t\t\}/if _, ok := in[k]; !ok {\n\t\t\t\tyield(k, v)\n\t\t\t}/' \
    "${diff_test[@]}"
control "IntersectKeys goes on after yield returns false" intersect_keys.go \
    's/if _, ok := in\[k\]; ok && !yield\(k, v\) \{\n\t\t\t\treturn\n\t\t\t\}/if _, ok := in[k]; ok {\n\t\t\t\tyield(k, v)\n\t\t\t}/' \
    "${diff_test[@]}"
control "DiffAssocBy goes on after yield returns false" diff_assoc_by.go \
    's/if !yield\(k, v\) \{\n\t\t\t\treturn\n\t\t\t\}/yield(k, v)/' \
    "${diff_test[@]}"

# The set is of other, whole, and it is read before the collection.
control "DiffBy reads the collection before other" diff_by.go \
    's/(\t\tin := diffByKeySet\(other, f\)\n)/\t\tfor range c.Seq() {\n\t\t}\n$1/' \
    "${diff_test[@]}"
control "IntersectKeys reads the collection before other" intersect_keys.go \
    's/(\t\tin := map\[K\]struct\{\}\{\}\n)/\t\tfor range c.Seq() {\n\t\t}\n$1/' \
    "${diff_test[@]}"
control "DiffBy reads only the first value of other" diff_by.go \
    's/in := diffByKeySet\(other, f\)/in := diffByKeySet(other.Take(1), f)/' \
    "${diff_test[@]}"
control "IntersectBy stops reading other at its first value" intersect_by.go \
    's/(\t\t\tin\[f\(o\)\] = struct\{\}\{\}\n)/$1\t\t\tbreak\n/' \
    "${diff_test[@]}"
control "DiffFunc compares only the first value of other" diff_func.go \
    's/others := other\.All\(\)/others := other.Take(1).All()/' \
    "${diff_test[@]}"

# Which side is kept.
control "DiffBy keeps the values whose key other has" diff_by.go \
    's/if _, ok := in\[f\(v\)\]; !ok && !yield\(v\)/if _, ok := in[f(v)]; ok \&\& !yield(v)/' \
    "${diff_test[@]}"
control "keyed IntersectBy keeps the pairs whose key other lacks" intersect_by.go \
    's/if _, ok := in\[f\(v\)\]; ok && !yield\(k, v\)/if _, ok := in[f(v)]; !ok \&\& !yield(k, v)/' \
    "${diff_test[@]}"
control "IntersectFunc keeps the values that equal none" intersect_func.go \
    's/if FromSlice\(others\)\.Contains\(func\(o T\) bool \{ return eq\(v, o\) \}\) && !yield\(v\)/if !FromSlice(others).Contains(func(o T) bool { return eq(v, o) }) \&\& !yield(v)/' \
    "${diff_test[@]}"

# eq(v, o) has the collection's value first.
control "DiffFunc gives eq the values the wrong way round" diff_func.go \
    's/return eq\(v, o\) \}\) && !yield\(v\)/return eq(o, v) }) \&\& !yield(v)/' \
    "${diff_test[@]}"
control "IntersectFunc gives eq the values the wrong way round" intersect_func.go \
    's/return eq\(v, o\) \}\) && !yield\(v\)/return eq(o, v) }) \&\& !yield(v)/' \
    "${diff_test[@]}"
control "keyed DiffFunc gives eq the values the wrong way round" diff_func.go \
    's/return eq\(v, o\) \}\) && !yield\(k, v\)/return eq(o, v) }) \&\& !yield(k, v)/' \
    "${diff_test[@]}"

# When other has a key twice, its last value counts, and a pair stays if its
# value is not that one.
control "DiffAssocBy keeps the first value of a key that other has twice" diff_assoc_by.go \
    's/\t\t\ttheirs\[k\] = f\(v\)\n/\t\t\tif _, ok := theirs[k]; !ok {\n\t\t\t\ttheirs[k] = f(v)\n\t\t\t}\n/' \
    "${diff_test[@]}"
control "IntersectAssocBy keeps the first value of a key that other has twice" intersect_assoc_by.go \
    's/\t\t\ttheirs\[k\] = f\(v\)\n/\t\t\tif _, ok := theirs[k]; !ok {\n\t\t\t\ttheirs[k] = f(v)\n\t\t\t}\n/' \
    "${diff_test[@]}"
control "DiffAssocBy compares the keys only" diff_assoc_by.go \
    's/if e, ok := theirs\[k\]; ok && e == f\(v\) \{/if _, ok := theirs[k]; ok {/' \
    "${diff_test[@]}"
control "IntersectAssocBy compares the keys only" intersect_assoc_by.go \
    's/if e, ok := theirs\[k\]; ok && e == f\(v\) && !yield\(k, v\)/if _, ok := theirs[k]; ok \&\& !yield(k, v)/' \
    "${diff_test[@]}"

# The generator has to make the shapes the laws are about.
control "the generator makes no overlap between the sources of a set operation" internal/leanmodel/sets_test.go \
    's/mode := r\.IntN\(5\)\n\tif mode == 0/mode := 0\n\tif mode == 0/' \
    "${diff_test[@]}"
control "the generator makes no equality that is not symmetric" internal/leanmodel/sets_test.go \
    's/"sameParity", "lt", "always", "never"\}\n\n\/\/ leanSetEq/"sameParity", "always", "never"}\n\n\/\/ leanSetEq/' \
    "${diff_test[@]}"
control "the generator never gives a set operation a method of its own to run after" internal/leanmodel/multi_test.go \
    's/\(method == "concat" \|\| \(leanIsSet\(method\) && !leanSetKeyed\(method\)\)\)/method == "concat"/' \
    "${diff_test[@]}"

# The model.
control --lean "the model swaps the collection and other of DiffBy" proof/Main.lean \
    's/\(Proc\.diffBy \(← keyFnOf j\) c o\)/(Proc.diffBy (← keyFnOf j) o c)/' \
    "${diff_test[@]}"
control --lean "the model reads the equality of DiffFunc the wrong way round" proof/Main.lean \
    's/\| "lt" => pure fun a b => decide \(a < b\)/| "lt" => pure fun a b => decide (b < a)/' \
    "${diff_test[@]}"
control --lean "the model's DiffKeys is IntersectKeys" proof/Main.lean \
    's/\(Proc\.diffKeys c o\)/(Proc.intersectKeys c o)/' \
    "${diff_test[@]}"
control --lean "the model's keyed DiffBy is keyed IntersectBy" proof/Main.lean \
    's/Proc\.diffByKeyed/Proc.intersectByKeyed/' \
    "${diff_test[@]}"
control --lean "the model drops the methods after IntersectAssocBy" proof/Main.lean \
    's/chain \(← opsOf pairOp j\) \(Proc\.intersectAssocBy \(← keyFnOf j\) c o\)/Proc.intersectAssocBy (← keyFnOf j) c o/' \
    "${diff_test[@]}"
control --lean "the model gives DiffAssocBy the identity for f" proof/Main.lean \
    's/\(Proc\.diffAssocBy \(← keyFnOf j\) c o\)/(Proc.diffAssocBy id c o)/' \
    "${diff_test[@]}"
