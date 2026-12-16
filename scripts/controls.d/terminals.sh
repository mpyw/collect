# The controls of the methods that return a value: First, Last, Count,
# Contains, Has, Sole, MaxBy, MarshalJSONTo and the rest. Sourced by
# scripts/controls.sh, which has control. The test of the world terminals is
# run alone, so that a control is caught by it.
terminals_test=(go test -tags leanmodel -count=1 -run '^TestGoAgreesWithLeanTerminals$' ./internal/leanmodel/)

# What a method that stops early reads.
control "terminals: First goes on after the first value" first.go \
    's/for v := range c \{\n\t\t\treturn v, true\n\t\t\}/var firstV T\n\t\tfound := false\n\t\tfor v := range c {\n\t\t\tif !found {\n\t\t\t\tfirstV, found = v, true\n\t\t\t}\n\t\t}\n\t\tif found {\n\t\t\treturn firstV, true\n\t\t}/' \
    "${terminals_test[@]}"
control "terminals: keyed First goes on after the first pair" first.go \
    's/for k, v := range c \{\n\t\t\treturn k, v, true\n\t\t\}/var (\n\t\t\tfirstK K\n\t\t\tfirstV V\n\t\t)\n\t\tfound := false\n\t\tfor k, v := range c {\n\t\t\tif !found {\n\t\t\t\tfirstK, firstV, found = k, v, true\n\t\t\t}\n\t\t}\n\t\tif found {\n\t\t\treturn firstK, firstV, true\n\t\t}/' \
    "${terminals_test[@]}"
control "terminals: IsEmpty goes on after the first value" is_empty.go \
    's/if c != nil \{\n\t\tfor range c \{\n\t\t\treturn false\n\t\t\}\n\t\}\n\treturn true/empty := true\n\tfor range c.Seq() {\n\t\tempty = false\n\t}\n\treturn empty/' \
    "${terminals_test[@]}"
control "terminals: IsNotEmpty reads every value" is_not_empty.go \
    's/return !c\.IsEmpty\(\)/return c.Count() > 0/' \
    "${terminals_test[@]}"
control "terminals: Contains reads every value" contains.go \
    's/_, ok := c\.FirstWhere\(match\)\n\treturn ok/return c.Filter(match).Count() > 0/' \
    "${terminals_test[@]}"
control "terminals: FirstWhere returns the last match" first_where.go \
    's/return c\.Filter\(match\)\.First\(\)/return c.Filter(match).Last()/' \
    "${terminals_test[@]}"
control "terminals: Every reads every value" every.go \
    's/return !c\.Contains\(func\(v T\) bool \{ return !match\(v\) \}\)/return c.Count() == c.Filter(match).Count()/' \
    "${terminals_test[@]}"
control "terminals: DoesntContain reads every value" doesnt_contain.go \
    's/return !c\.Contains\(match\)/return c.Filter(match).Count() == 0/' \
    "${terminals_test[@]}"
control "terminals: HasMany reads a third value" has_many.go \
    's/return c\.Take\(2\)\.Count\(\) == 2/return c.Take(3).Count() >= 2/' \
    "${terminals_test[@]}"
control "terminals: HasSole reads a third value" has_sole.go \
    's/return c\.Take\(2\)\.Count\(\) == 1/return c.Take(3).Count() == 1/' \
    "${terminals_test[@]}"
control "terminals: Sole reads a third value" sole.go \
    's/values := c\.Take\(2\)\.All\(\)/values := c.Take(3).All()/' \
    "${terminals_test[@]}"
control "terminals: Sole mixes up its two errors" sole.go \
    's/case 0:\n\t\treturn zero, ErrItemNotFound/case 0:\n\t\treturn zero, ErrMultipleItemsFound/' \
    "${terminals_test[@]}"
control "terminals: MustSole does not panic for none" must_sole.go \
    's/v, err := c\.Sole\(\)\n\tif err != nil \{\n\t\tpanic\(err\)\n\t\}/v, err := c.Sole()\n\tif err != nil \&\& err != ErrItemNotFound {\n\t\tpanic(err)\n\t}/' \
    "${terminals_test[@]}"
control "terminals: MustFirst does not panic for none" must_first.go \
    's/v, ok := c\.First\(\)\n\tif !ok \{\n\t\tpanic\(ErrItemNotFound\)\n\t\}/v, _ := c.First()/' \
    "${terminals_test[@]}"
control "terminals: Search is off by one" search.go \
    's/k, _, ok := c\.Keyed\(\)\.FirstWhere\(func\(_ int, v T\) bool \{ return match\(v\) \}\)\n\treturn k, ok/k, _, ok := c.Keyed().FirstWhere(func(_ int, v T) bool { return match(v) })\n\treturn k + 1, ok/' \
    "${terminals_test[@]}"
control "terminals: After returns the value that matched" after.go \
    's/if found \{\n\t\t\t\treturn v, true\n\t\t\t\}\n\t\t\tfound = match\(v\)/found = match(v)\n\t\t\tif found {\n\t\t\t\treturn v, true\n\t\t\t}/' \
    "${terminals_test[@]}"
control "terminals: keyed After returns the pair that matched" after.go \
    's/if found \{\n\t\t\t\treturn k, v, true\n\t\t\t\}\n\t\t\tfound = match\(k, v\)/found = match(k, v)\n\t\t\tif found {\n\t\t\t\treturn k, v, true\n\t\t\t}/' \
    "${terminals_test[@]}"
control "terminals: Before returns the value that matched" before.go \
    's/return previous, has/_, _ = previous, has\n\t\t\treturn v, true/' \
    "${terminals_test[@]}"
control "terminals: Get returns the last pair of the key" get.go \
    's/_, v, ok := c\.FirstWhere\(func\(key K, _ V\) bool \{ return key == k \}\)/_, v, ok := c.Filter(func(key K, _ V) bool { return key == k }).Last()/' \
    "${terminals_test[@]}"
control "terminals: MustGet does not panic for a missing key" must_get.go \
    's/if !ok \{\n\t\tpanic/_ = ok\n\tif false {\n\t\tpanic/' \
    "${terminals_test[@]}"
control "terminals: Has of no keys reads a pair" has.go \
    's/\tif len\(missing\) == 0 \{\n\t\treturn true\n\t\}\n//' \
    "${terminals_test[@]}"
control "terminals: Has is true one key early" has.go \
    's/delete\(missing, k\); len\(missing\) == 0/delete(missing, k); len(missing) <= 1/' \
    "${terminals_test[@]}"

# What a method that goes through every value returns.
control "terminals: Last returns the first value" last.go \
    's/last, ok = v, true/if !ok {\n\t\t\tlast, ok = v, true\n\t\t}/' \
    "${terminals_test[@]}"
control "terminals: keyed Last returns the first pair" last.go \
    's/lastK, lastV, ok = k, v, true/if !ok {\n\t\t\tlastK, lastV, ok = k, v, true\n\t\t}/' \
    "${terminals_test[@]}"
control "terminals: Count counts twice" count.go \
    's/n := 0\n\tif c != nil \{\n\t\tfor range c \{\n\t\t\tn\+\+/n := 0\n\tif c != nil {\n\t\tfor range c {\n\t\t\tn++\n\t\t\tn++/' \
    "${terminals_test[@]}"
control "terminals: Reduce starts again from the initial value" reduce.go \
    's/result = f\(result, v\)/result = f(initial, v)/' \
    "${terminals_test[@]}"
control "terminals: SumBy keeps the last value" sum_by.go \
    's/sum \+= f\(v\)/sum = f(v)/' \
    "${terminals_test[@]}"
control "terminals: AvgBy divides by one more" avg_by.go \
    's/return sum \/ float64\(n\), true/return sum \/ float64(n+1), true/' \
    "${terminals_test[@]}"
control "terminals: MaxBy is MinBy" max_by.go \
    's/!ok \|\| cmp\.Less\(greatest, k\)/!ok || cmp.Less(k, greatest)/' \
    "${terminals_test[@]}"
control "terminals: MaxBy starts from the zero value" max_by.go \
    's/if k := f\(v\); !ok \|\| cmp\.Less\(greatest, k\)/if k := f(v); cmp.Less(greatest, k)/' \
    "${terminals_test[@]}"
control "terminals: keyed MinBy is MaxBy" min_by.go \
    's/!ok \|\| cmp\.Less\(o, least\)/!ok || cmp.Less(least, o)/' \
    "${terminals_test[@]}"
control "terminals: MedianBy takes the wrong middle of an even count" median_by.go \
    's/\(float64\(numbers\[n\/2-1\]\) \+ float64\(numbers\[n\/2\]\)\) \/ 2/float64(numbers[n\/2])/' \
    "${terminals_test[@]}"
control "terminals: Percentage rounds down" percentage.go \
    's/math\.Round\(p\*scale\)/math.Floor(p*scale)/' \
    "${terminals_test[@]}"
control "terminals: Percentage clamps the precision a place too soon" percentage.go \
    's/min\(max\(precision, -3\), 15\)/min(max(precision, -3), 14)/' \
    "${terminals_test[@]}"
control "terminals: Percentage does not clamp a precision to the left" percentage.go \
    's/max\(precision, -3\)/max(precision, -2)/' \
    "${terminals_test[@]}"
control "terminals: Random says false for one value" random.go \
    's/return chosen, n > 0\n\}\n\n\/\/ Random returns a pair/return chosen, n > 1\n}\n\n\/\/ Random returns a pair/' \
    "${terminals_test[@]}"
control "terminals: Random stops at the first value" random.go \
    's/chosen = v\n/chosen = v\n\t\t\treturn chosen, true\n/' \
    "${terminals_test[@]}"
control "terminals: ImplodeBy reverses the values" implode_by.go \
    's/c\.Map\(func\(v T\) string \{ return string\(f\(v\)\) \}\)\.All\(\)/c.Map(func(v T) string { return string(f(v)) }).Reverse().All()/' \
    "${terminals_test[@]}"
control "terminals: JoinFinalBy puts the final glue before the last two" join_final_by.go \
    's/ImplodeBy\(Identity, glue\) \+ finalGlue \+ values\[n-1\]/ImplodeBy(Identity, finalGlue) + glue + values[n-1]/' \
    "${terminals_test[@]}"
control "terminals: ToMap keeps the first value of a key" to_map.go \
    's/return maps\.Collect\(c\.Seq\(\)\)/m := map[K]V{}\n\tfor k, v := range c.Seq() {\n\t\tif _, ok := m[k]; !ok {\n\t\t\tm[k] = v\n\t\t}\n\t}\n\treturn maps.Clone(m)/' \
    "${terminals_test[@]}"
control "terminals: MarshalJSONTo goes on after a value that does not marshal" marshal_json_to.go \
    's/if err := json\.MarshalEncode\(enc, v\); err != nil \{\n\t\t\t\treturn err\n\t\t\t\}\n\t\t\}\n\t\}\n\treturn enc\.WriteToken\(jsontext\.EndArray\)/_ = json.MarshalEncode(enc, v)\n\t\t}\n\t}\n\treturn enc.WriteToken(jsontext.EndArray)/' \
    "${terminals_test[@]}"
control "terminals: keyed MarshalJSONTo has no boolean names" marshal_json_to.go \
    's/case \x270\x27, \x27t\x27, \x27f\x27:/case \x270\x27:/' \
    "${terminals_test[@]}"

# The model, and the test that holds Go to it.
control --lean "terminals: the model says HasSole for HasMany" proof/Main.lean \
    's/\| "hasMany" => pure \(tmAnswer fmt boolS \(hasMany c\)\)/| "hasMany" => pure (tmAnswer fmt boolS (hasSole c))/' \
    "${terminals_test[@]}"
control --lean "terminals: the model leaves a call out of the events" proof/Main.lean \
    's/\| \.call v k => s!"c:\{fmt v\}" :: tmEvents fmt k/| .call _ k => tmEvents fmt k/' \
    "${terminals_test[@]}"
control --lean "terminals: the model writes every key as a string" proof/Main.lean \
    's/\| 1 => some s!"\\"\{k\}\\""/| 1 => some s!"\\"k{k}\\""/' \
    "${terminals_test[@]}"
control "terminals: the generator makes no closing source" internal/leanmodel/terminals_test.go \
    's/if r\.IntN\(3\) == 0 \{\n\t\treq\.Closing = true/if r.IntN(3) == 7 {\n\t\treq.Closing = true/' \
    "${terminals_test[@]}"
control "terminals: the generator makes no endless source" internal/leanmodel/terminals_test.go \
    's/% 9\n\tsrc, tags := leanGroupsSource/% 6\n\tsrc, tags := leanGroupsSource/' \
    "${terminals_test[@]}"
control "terminals: the generator makes no key list" internal/leanmodel/terminals_test.go \
    's/for range r\.IntN\(4\) \{\n\t\treq\.Keys/for range 1 + r.IntN(3) {\n\t\treq.Keys/' \
    "${terminals_test[@]}"
