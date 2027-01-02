# collect

Lazy, chainable collections for Go 1.27, a port of Laravel's LazyCollection. See README.md for the API, and its tables for how each Laravel method maps.

## Rules

### Laziness

- Every operation is lazy unless it is a terminal one (`All`, `Count`, `First`, `SumBy` and the like). A lazy method returns a new value whose sequence runs only when read.
- A method that must read every value first, such as `SortBy` or `GroupBy`, does so when its result is read, not when it is called. Only `Eager`, `Partition`, `Ensure`, `Combine` and `RandomN` read when called, as their names or results say.
- A read of a result reads the source at most once. A method with two results reads once, when it is called, and keeps both, as `Partition` does. A method that repeats keeps what it read, as `Multiply` does. Laravel reads them once too.
- `IsEmpty`, `IsNotEmpty`, `HasSole` and `HasMany` read values only to answer. Laravel does too, but a PHP generator either keeps the value or throws when read again, and Go cannot tell. So their docs say that a source that can be read once loses them, and to call `Remember` first. Keep that note on any method like them.
- Every loop over a source returns as soon as `yield` returns false. Each lazy method's test calls `assertStopsEarly` or `assertStopsEarly2`, for every type that has the method. It reads an endless source, or a finite one for a method that reads every value first.
- `Of` copies its arguments. A chunk, a window or a group gets slices of its own. A value a caller holds never changes when the source does.
- `FromSlice` and `FromMap` do not copy, on purpose: they are the way to read a large slice or map without one. Do not add a copy to them. A source that copies has no reason to exist beside `Of`.

### Types and the instantiation cycle

- `Collection` and `KeyedCollection` are function types, as `iter.Seq` and `iter.Seq2` are. The compiler inlines a chain into one loop only when it can tell which function literal each method holds, and it does not look into a struct's field (`ir.StaticValue` in `cmd/compile/internal/ir/expr.go`). `TestChainsDoNotAllocate` holds it, and runs in CI without `-cover`, whose counters push the methods past the inlining budget.
- A method ranges over its receiver itself, `for v := range c`, after `if c == nil { return }` when the loop ends the closure, or inside `if c != nil { ... }` when code follows it. The zero value is a nil function, and a range over one panics. Do not range over `c.Seq()` inside a method: it returns one of two functions, so the compiler inlines neither. `TestRangesOverReceiverBehindNilCheck` reads the source and fails on either, since coverage cannot see a missing check. `c.Seq()` stays where the sequence goes to `iter.Pull`, `slices.Collect` or `maps.Collect`, which need a function that is not nil and are not inlined anyway.
- A method whose result nests the receiver's type pins a type parameter instead of naming the nested type. `Chunk` is `Chunk[C interface{ Collection[T] }](size int) Collection[C]`, and converts each chunk with `C(...)`. Go infers `C`, so callers never write it. `GroupBy`, `ChunkWhile`, `ChunkBy`, `Sliding`, `Split` and `SplitIn` do the same, and `Entries` pins `E interface{ Entry[...] }`. `Zip2` and `CrossJoin` pin `Z interface{ Tuple2[T, U] }`, and `Zip3` to `Zip5` the tuples of their counts.
- Never name a nested type in a method, in its signature or its body: `Collection[Collection[T]]`, or `Collection[Entry[K, V]]` in a method of `KeyedCollection`. It is an "instantiation cycle" (golang/go#80172): the compiler instantiates every method of the nested type, then of a deeper one, without end. A pinned `C` is instantiated only by a call, so only as deep as calls go. Package functions and the caller's code are not checked this way. `MapToGroups` names `Collection[U]` in its result, which is safe: `U` is its own type parameter, not the receiver's `T`.
- A method must not call a pinned method of the package's own types either, such as `c.Chunk(n)` inside `SplitIn`. The call instantiates `C` as the nested type, which is the same cycle. Loop by hand. To keep pairs, use `pairsOf` and `keyedOf` in `collection.go`, or a `rememberState[Entry[K, V]]`, which has no methods that lead back.
- `Collection[T any]` cannot add a constraint to `T` in a method. A method that needs numbers, an order or equality takes a key function with its own type parameter, such as `SumBy[N Number](f func(T) N)`. Callers pass `Identity` for Laravel's form with no key. Do not use `any` as a map key to get equality: it compiles for every `T` and panics on a slice.

### Proofs

- `proof/` proves the laziness rules above in Lean for `Map`, `Filter`, `FilterMap`, `Reject`, `Take`, `Skip`, `TakeWhile`, `TakeUntil`, `SkipWhile`, `SkipUntil`, `Keyed`, `KeyBy`, `MapWithKeys`, `Keys` and `Values`, and for the buffering methods `Chunk`, `ChunkWhile`, `ChunkBy`, `Split`, `SplitIn`, `Reverse`, `SortBy`, `SortByDesc`, `SortFunc`, `SortKeysBy`, `SortKeysByDesc`, `SortKeysFunc`, `UniqueBy`, `Multiply`, `Pad` and `Slice`, and for the methods of several sources `Concat`, `Zip2` to `Zip5`, `CrossJoin`, `Union`, `Replace`, `Combine` and `MustCombine`, and for the group methods `GroupBy`, `MapToGroups`, `CountBy`, `ModeBy`, `Shuffle`, `Eager`, `Partition`, `Ensure`, `MustEnsure` and `RandomN`, and for the methods that return a value (`First`, `Last`, `Count`, `Contains`, `Has`, `Sole`, `After`, `MaxBy`, `ToMap`, `MarshalJSONTo` and the rest). `proof/INVARIANTS.md` lists each claim, its theorems and what else checks it. The roadmap is in #12.
- `proof/Collect/Method.lean`, `proof/Collect/Buffer.lean`, `proof/Collect/Multi.lean` (with `Combine.lean`) and `proof/Collect/Groups.lean` (with `GroupsCalls.lean`) port each of those loops, with the Go file and lines in its comment. Change one of those methods, and its port, in the same PR. `TestGoAgreesWithLean` (build tag `leanmodel`) fails when they differ.
- `proof/Collect/Laws.lean`, `LawsKeyed.lean` and `LawsSplit.lean` hold the laws (fusion, `Take` and `Skip`, `Chunk` then flatten, the keys that keyed methods keep), and `TestGoAgreesWithLeanLaws` holds Go to them. A law that fails somewhere gets the exact statement and a counterexample theorem next to it. A change to a method that a law is about changes the law's row in `INVARIANTS.md` in the same PR.
- The methods that return a value are ported in `proof/Collect/Terminals.lean` (the loop, `consume`, and what it reads and calls), `TerminalsLoops.lean` (one `Loop` for each method, with the Go file and lines), `TerminalsGo.lean` (what each loop does to a list) and `TerminalsClaims.lean` (the claims), and held to Go by `TestGoAgreesWithLeanTerminals`. A change to one of those methods changes its `Loop` in the same PR.
- The wrapper methods (`WhereInBy`, `WhereNotInBy`, `WhereBetweenBy`, `WhereNotBetweenBy`, `Except`, `Only`, `TapEach`, `FlipBy`, `Entries`, `WhereInstanceOf`, `FlatMap`, `ForPage`, `When`, `Unless`, `Pipe`, `PipeThrough`) and `DuplicatesBy`, `Nth` and `Sliding` are ported in `proof/Collect/Wrappers.lean` (one definition for each, with its Go file and lines), `WrappersValues.lean`, `WrappersLoops.lean` and `WrappersWindows.lean`, and held to Go by `TestGoAgreesWithLeanWrappers`. A change to one of those methods changes its port and its row in `INVARIANTS.md` in the same PR.
- The sources (`Of`, `FromSlice`, `FromSeq`, `FromSeq2`, `FromEntries`, `FromMap`, `Seq`, `Range`, `RangeStep`, `Times`) and the method with state (`Remember`) are ported in `proof/Collect/Sources.lean`, `SourcesRange.lean`, `SourcesTimes.lean` and `State.lean`, and held to Go by `TestGoAgreesWithLeanSources` and `TestGoAgreesWithLeanState`. A change to `range_step.go`, `remember.go` or those constructors changes the port in the same PR. `RangeStep`'s overflow guard is only as good as `IntTy`, which has the least and greatest value of each integer type.
- `proof/Collect/Laravel.lean` ports Laravel's `LazyCollection`, with Laravel's file and lines in each comment, at the tag that `scripts/laravel.sh` pins. Port it from Laravel's source, never from collect. `TestCollectAgreesWithLaravel` (build tag `laraveloracle`) runs Laravel, the port and collect on the same requests. The port must agree with Laravel on every request, and collect must too, unless an entry of `knownDifferences` in `internal/laraveloracle/oracle_test.go` says why. That entry names the README row, or the issue filed for a difference the oracle found.
- An exported function or method that is not in the Coverage table of `proof/INVARIANTS.md` fails `proof/coverage.sh`, which `proof/verify.sh` runs. Add its row when you add it, with `Open` until a theorem covers it.
- A new method of that group gets a port, theorems, a line in `INVARIANTS.md`, a case in the generator of `internal/leanmodel/lean_test.go`, and a seeded bug in `mutants/`. A method that reads every value before its first yield is `readAllThen` of the list it computes, and says so in its doc comment; one that holds values and yields as it reads says when it yields, and has its reads proved.
- A method that returns a collection also gets a row in `propertyMethods` of `internal/property/property_test.go`, or `TestPropertyMethodsAreAll` fails. Those tests hold what the model cannot say: a read leaves nothing for the next, a function is called once for each value, and a panic of the source comes out. They use no module, as `go.mod` requires none: keep it so, and let a test try small cases in full instead of adding a property-testing library.

### Both types

- A method exists on both `Collection` and `KeyedCollection`. On `KeyedCollection`, its functions take `(K, V)`, it keeps each pair's key, and a result with an item returns `(K, V, bool)` or `(K, V, error)`. `Value` and `Key` are the `Identity` of such a function.
- The exception: a function that a method also applies to another collection, or to one side of a pair only, takes only what it compares. `DiffBy`, `IntersectBy`, `DiffAssocBy`, `IntersectAssocBy`, `DiffFunc`, `IntersectFunc` and `FlipBy` take values, and `SortKeysBy`, `SortKeysByDesc` and `SortKeysFunc` keys, so `Identity` fits them.
- A `KeyedCollection` keeps every key, even where Laravel numbers the pairs again (`Nth`, `Multiply`, `Shuffle`, `RandomN`, `Split`, `FlatMap`). The README lists this difference.
- These exist on one type only, by design. Keep it so, and add a new exception here with its reason.

| Only on | Methods | Why |
| --- | --- | --- |
| `Collection` | `Keyed` | A `KeyedCollection` has keys already |
| `Collection` | `All` | A `KeyedCollection` has `ToMap`, whose name says a map has no order, and `Entries().All()` in order |
| `Collection` | `Pad` | A value it adds has no key |
| `Collection` | `Zip2`, `Zip3`, `Zip4`, `Zip5`, `CrossJoin` | A pair has no key, and Laravel drops the keys too. Call `Values()` first |
| `KeyedCollection` | `Keys`, `Values`, `Get`, `MustGet`, `Has`, `HasAny`, `Only`, `Except`, `FlipBy`, `Union`, `Replace`, `DiffKeys`, `IntersectKeys`, `DiffAssocBy`, `IntersectAssocBy`, `SortKeysBy`, `SortKeysByDesc`, `SortKeysFunc`, `ToMap` | They work on keys. Call `Keyed()` first |

### Results and failures

| A method returns | When |
| --- | --- |
| `(T, bool)` | There may be nothing, and that is the only way to fail: `First`, `Get`, `MaxBy` |
| `(T, error)` | It can fail in more than one way, or the reason matters: `Sole`, `Ensure`, `Combine`, `RandomN` |
| `T`, and panics | `Must` plus the name of the method above, for a caller who knows it cannot fail. It panics with that method's error |
| A panic, with no `Must` | An int argument that cannot be right, where Laravel throws too: `Sliding(0, 1)`, `Nth(0, 0)`, `Split(0)`, `SplitIn(0)`, `RangeStep` with step 0. `Chunk(0)` panics as well, as `slices.Chunk` does, but Laravel's `chunk` returns an empty collection for a size of 0 or less, and the README lists that difference. It panics with an error that wraps `ErrInvalidArgument`, through `invalidArgument` |

- Every error is, or wraps, one of the package's `Err*` values, with the details in its message.
- A Laravel method that throws maps to a `Must` method: `firstOrFail` is `MustFirst`, `sole` is `MustSole`, `ensure` is `MustEnsure`.
- Otherwise follow Laravel's meaning, even where Go would differ: `Take(-n)` takes the last values, `Slice` and `ForPage` take array_slice's negative values, and `RandomN(-1)` is empty. `Skip(-n)` is the exception: Laravel's lazy and eager forms disagree, so a negative count is 0.
- An int argument may be anything from `math.MinInt` to `math.MaxInt`. Do not allocate by it before the values come (`Chunk` caps its first buffer), and do not let arithmetic on it overflow (`-math.MinInt`, `(page-1)*perPage`).
- A map keyed by what a key function returns finds a group by its position, through `groupsOf` in `collection.go`. Looking the key up again loses a NaN, which never equals itself.
- A method that keeps state across reads (`Remember`) keeps nothing from a read that panicked, or keeps the panic. A later read must never return part of the values as if they were all.

### Names

- A Laravel alias is not ported: `average`, `some`, `containsOneItem` and the like. List it in the README's table of other names instead.
- The exception is a name Go users expect: `JoinBy` is `ImplodeBy`, under the name of `strings.Join`. Laravel's `join` with a final glue is `JoinFinalBy`.
- A method whose function returns a key, to compare, order, group or add up, ends in `By`: `SumBy`, `UniqueBy`, `SortBy`, `ImplodeBy`, `WhereInBy`. It is the method that `Identity` turns into Laravel's form with no key. A method whose function returns a bool or a new value has no suffix: `Filter`, `Map`.
- A method whose function compares two values ends in `Func`, as in the standard library: `sort($callback)` is `SortFunc`, `diffUsing` is `DiffFunc`.
- `By` is only for a method that takes a key function. Laravel's `intersectByKeys` is `IntersectKeys`, as `diffKeys` is `DiffKeys`.
- A method that takes another collection takes it first, as Laravel does: `DiffBy(other, f)`, `DiffFunc(other, eq)`. Otherwise the function comes first: `WhereInBy(f, keys...)`, `ImplodeBy(f, sep)`.
- A method that returns a collection of a `KeyedCollection`'s own pairs pins a type parameter too, as `Entries` does: `Entries[E interface{ Entry[K, V] }]() Collection[E]`.

### JSON

- A collection implements only `MarshalJSONTo` of `encoding/json/v2`. Go 1.27's `encoding/json` calls it too, so there is no `MarshalJSON`.
- A `KeyedCollection` streams its pairs in order, always as an object. A key is encoded with the encoder's options, and a key that is not a JSON string, number or boolean is an error that wraps `ErrUnsupportedKey`. A key that comes twice is an error in `encoding/json/v2`, which rejects duplicate names by default, and two members in `encoding/json`.

### Tests

- Every exported function and method has an example in its `_test.go`. Prefer Laravel's own example for the method. An example's `Output` is the check.
- A `Test` covers what an example would not show: empty sources, negative and zero counts, panics, errors, laziness and early breaks.
- Keep statement coverage at 100%.
- Check every error, or drop it with `_ =` and a comment saying why. errcheck runs with none of its default exclusions. Only `fmt.Println` in `_test.go` files is excluded, for the examples.
- Release from GitHub's "Draft a new release", which creates the tag. Tag main's head only once its tests passed, as `vX.Y.Z`, and never reuse a tag: Go caches a version forever. The notes can be generated. There is nothing to build, so there is no release workflow.

## Skills

Read the matching one in `.agents/skills/` before you start.

| Skill | When |
| --- | --- |
| `declscope-authoring` | Adding, naming or moving any declaration |
| `declscope-adoption` | Changing declscope's configuration |
| `lean-proofs` | Adding or changing a theorem or definition in `proof/`, a method that it ports, or its differential test |

## Layout

| File | Holds |
| --- | --- |
| `collection.go` | Core and shared: every type, `Integer`, `Number` and the `Err*` values. It also holds the sources `Of` and `From*`, and `Identity`, `Value`, `Key`, `E`, `T2` to `T5` and `TA` to `TE`. `Range`, `Times` and the other sources have files of their own, and helpers several files use |
| `<method>.go` | One method, for every type that has it: `map.go` holds the `Map` of `Collection` and of `KeyedCollection` |
| `<method>_test.go` | The examples and tests of that method, for every type |
| `fixture_test.go` | Test helpers that several test files use, each `//declscope:shared` |
| `internal/property/` | The properties of every method that returns a collection, tried on every small source, and how evenly the random methods choose. They need no Lean. It has a package of its own, as `internal/leanmodel` has: the tests at the root take 4.5 GB to compile, so a few mutants at once ran a CI runner out of memory |
| `internal/leanmodel/lean_test.go` | Build tag `leanmodel`: the differential test that holds the Go methods to the Lean model, and its generator. It has a package of its own, so that each mutant of `mutants/` compiles it alone, not the test files of every method |
| `internal/laraveloracle/` | Build tag `laraveloracle`: the oracle. `oracle.php` runs Laravel's `LazyCollection` on the requests of `oracle_test.go`, which compares it with `Collect.Laravel` and with collect. It runs third-party code, so run it with the network blocked |
| `proof/` | The Lean model and its proofs (`Collect/`), the model as a program (`Main.lean`), and `INVARIANTS.md` |
| `mutants/` | A bug in each patch file, which its `Check` must catch: the differential test, the oracle for those in `mutants/laravel`, or a plain Go test for those in `mutants/properties`. [mutpatch](https://github.com/mpyw/mutpatch) runs them, and its README says how to write one. The other folders are named for the world that the bug is in, and `methods` and `sets` run every world |
| `.mutpatch.yaml` | What each check of `mutants/` reads and builds. A mutant that passed runs again only when one of those files changes. The files at the root of the repository, such as `README.md`, all count, as they are in the folder of the package |
| `scripts/laravel.sh` | Clones laravel/framework at the pinned tag for the oracle, and checks its commit |

A file is named for its method in snake case (`key_by.go` for `KeyBy`). So the method's name carries the file's declscope namespace, and a private helper of the file starts with it (`chunkCheckSize` in `chunk.go`). Two methods that mirror each other, such as `Filter` and `Reject`, still get a file each. A `Must` method gets its own file too (`must_first.go`).

## Before you finish

```sh
go vet ./... && go test -race ./...
mise exec -- golangci-lint run ./...
mise exec -- declscope shrink ./...
mise exec -- declscope ./...
```

When you touch `proof/`, a method it ports, or `internal/leanmodel/lean_test.go`, also run these. `lake` needs elan, which reads `proof/lean-toolchain`. The `leanmodel` files are not built without the tag, so run declscope and golangci-lint with it as well (`GOFLAGS=-tags=leanmodel`, `--build-tags leanmodel`).

```sh
./proof/verify.sh
COLLECT_LEAN_MODEL=$PWD/proof/.lake/build/bin/collectmodel go test -tags leanmodel -count=1 ./internal/leanmodel/
mise exec -- mutpatch --run=leanmodel
```

The last command takes long. Give it a folder, such as `mutants/groups`, or another `--run` to run fewer. CI runs all mutants.

The oracle and its mutants run Laravel's PHP, and gophper. Clone Laravel with network, then run them with the network blocked. `COLLECT_PHP` is a PHP binary: a symlink named `php` to gophper (`go install github.com/mpyw/gophper/cmd/gophper@v0.1.4`), as in CI, or a 64-bit PHP 8.3 or later. gophper's PHP is 32-bit, so the generator keeps every integer far inside 32 bits. Lint with both tags (`GOFLAGS=-tags=leanmodel,laraveloracle`, `--build-tags leanmodel,laraveloracle`).

```sh
./scripts/laravel.sh /tmp/laravel
export COLLECT_PHP=/path/to/php COLLECT_LARAVEL=/tmp/laravel
COLLECT_LEAN_MODEL=$PWD/proof/.lake/build/bin/collectmodel go test -tags laraveloracle -count=1 ./internal/laraveloracle/
mise exec -- mutpatch mutants/laravel
```

declscope runs with `.declscope.yaml` (`qualify: ondemand`, `exported: true`).

## Rejected designs

| Idea | Why not |
| --- | --- |
| A struct with a `seq` field for `Collection` and `KeyedCollection` | The compiler did not inline a closure stored in a field, so each step of a chain was an indirect call, and its `yield` escaped to the heap. #38 measured `Filter(on).Map(name).Count()` of 1,000 values at 6 allocations and 7.6 µs, and 0 allocations and 0.74 µs as a function type. |
| Package functions for `Map` and other type-changing operations | That is what the other ports do, and it breaks the chain. Go 1.27's generic methods are the reason this module exists. |
| A file per type, such as `keyed.go` for all of `KeyedCollection` | Most methods exist on both types. One file per method shows which types have it, and which lack it. |
| `Chunk` returning `Collection[Collection[T]]` | It does not compile: "instantiation cycle" (golang/go#80109, golang/go#80172). The Go team does not plan to relax it. The pinned `C` gives the same type. |
| `Chunks[T]` and `KeyedChunks[K, V]`, types of their own for chunks | They did compile, but each needed its own `Map`, `Count` and the rest. They could not chunk again or take `Keyed`, as both were cycles. With a pinned `C`, a chunk is a `Collection`, and every method applies. |
| A `Flatten` method on `Collection` | A method cannot require `T` to be a collection. `FlatMap` with a function that returns its argument does it. |
| `Unique()` with `any` as the key of a map | It compiles for every `T`, then panics at run time for a slice: "hash of unhashable type". `UniqueBy(Identity)` is checked by the compiler. |
| `FirstOrFail` returning `(T, error)` | Its only error was "not found", which `First`'s `bool` already says. Laravel's `firstOrFail` throws, so it is `MustFirst`. |
| `MustFirstWhere`, `MustMax` and other `Must` methods for every `(T, bool)` | `Filter(f).MustFirst()` does the first. For the rest, the caller knows whether the collection is empty. Add one only when it is asked for. |
| An eager `Collection` beside a lazy one, like Laravel | Each method would be written twice, and no interface can share them: interface methods cannot have type parameters. `All()` reads a lazy one into a slice. |
| Laravel's keys on every collection | Go has no ordered map, and the kept keys are a well-known trap (`values()` after `filter`). Keys are opt-in instead: `Keyed()` and `KeyBy()` return a `KeyedCollection` over `iter.Seq2`, and `Values()` drops them. |
| Unique keys in a `KeyedCollection` | A lazy sequence would have to remember every key it passed. Pairs flow as they come, and `ToMap()` collapses them into a map. |
| `MarshalJSON` of `encoding/json` | Go 1.27's `encoding/json` calls `MarshalJSONTo`, so `MarshalJSON` never ran. `MarshalJSONTo` also streams the values as they are read. |
| A single `From`, for `iter.Seq` only | The keyed collection needs its own source, and `From2` reads badly. `FromSeq` and `FromSeq2` follow `iter.Seq` and `iter.Seq2`. |
| `Unkeyed()` as the name of the way back from `Keyed()` | `Values()` pairs with `Keys()`, as `maps.Keys` and `maps.Values` do, and is Laravel's name. |
| `Sum`, `Unique`, `Implode` and the like, with no `By` | They took a key function as `SortBy` and `GroupBy` do, under another kind of name. Every method that takes a key ends in `By`, as in samber/lo. |
| `WithHeartbeat`, `Throttle`, `TakeUntilTimeout` | They looked at the clock only when a value came, so a slow source delayed every beat and every deadline. `Throttle` slept inside the iterator, which no `context` could stop. |
| `WhenEmpty`, `WhenNotEmpty` | Deciding when read meant reading the first value twice: a source that can be read once lost it. Deciding when called would read the source early. |
| `Partition` returning two `Filter`s, and `Multiply` reading the source `n` times | A source that can be read once gave an empty second half, or a single copy. |
| `IntersectByKeys`, Laravel's name | It has `By` and no key function. It is `IntersectKeys`, beside `DiffKeys`. |
| `ModeBy` returning `[]K` | Every other method that reads every value first returns a collection. It returns `Collection[K]`. |
| `Partition` reading when either result is first read | It read every value at that read anyway, so the timing only hid where `match` and the source ran, and it needed a mutex, a flag and bookkeeping for a panic. Laravel's partition reads when called, as do Rust's, Kotlin's and Java's. |
| `Remember` taking a source's panic as its end | iter.Pull reports the end after a panic, so later reads returned the kept values only. It keeps the panic, and repeats it. |
| `RangeStep` stopping when `to - n < step` | `to - n` overflows for a signed span past the type's maximum. It adds the step, then stops when the next number wraps or passes `to`. |
| `KeyedCollection.All` returning `map[K]V` | The name said "all", but a map drops the order and every repeated key: sorting, then `All()`, gave an unsorted map. It is `ToMap`, and `Entries().All()` keeps both. |
| `Pairs`, a package function, and `Pair{First, Second}` | A method can return the pairs lazily by pinning a type parameter, so it is `Entries`, after ECMAScript. `Entry{Key, Value}` names what a pair holds. |
| `Zip6` and more | Six collections zipped at once are rare, and each count is a method and a tuple type. Five covers Laravel's common uses. |
| `Combine` padding with zero values, as `Zip2` does | A missing key would be the zero value each time, so `ToMap` would merge them, and lose values without a word. Laravel's combine throws a ValueError, and `Combine` returns `ErrLengthMismatch`. |
| `Entry` for what `Zip2` returns | An entry is a key and its value. Neither value of a zip is the key of the other, so it is a `Tuple2`, beside `Tuple3` to `Tuple5`. |
| `Zip`, Laravel's name, for two collections | Beside `Zip3` to `Zip5` and `Tuple2`, a `Zip` with no count stood out. It is `Zip2`, as in samber/lo. |
| `Percentage` in Laravel's order, m / n * 100 | It rounds twice, so a tie can come out just below. m * 100 / n rounds the exact value once. |
| `RangeStep` of floats | Rounding decided whether it reached `to`. Adding the step ended 0 to 1 by 0.1 at 0.9999999999999999, as Laravel's lazy range does. Computing from + i * step, as PHP's range does, still ended 0 to 0.3 by 0.1 at 0.2, since 3 * 0.1 is 0.30000000000000004, and Lean could prove only the shape of the loop. `Range` and `RangeStep` take an `Integer`, and `Range(0, 10).Map(func(i int) float64 { return float64(i) / 10 })` rounds each number once. |
| `Try`, turning `func(T) (U, error)` into `func(T) Tuple2[U, error]` | It fits only a function of one argument. A real call takes a `ctx`, and needs a lambda anyway, and `T2(f(ctx, id))` inside the lambda works for any number of arguments. Its name promised error handling it did not do. |
| `NoError` or `Succeeded`, a predicate for `Tuple2[A, error]` | It served only the `T2(f())` pattern. Writing `r.B == nil` shows what counts as a failure, where a caller may change it (only `ErrNotFound`). |
| `Unzip2`, and `Unpack` methods on `Entry` and the tuples | `FromEntries` turns entries back into a `KeyedCollection`, and `TA` to `TE` with `Map` take one field of a tuple. Add them when they are asked for. |
| `Tap` | It called its function with the collection when called. Any look at the whole, such as `Count()`, read the source early. A source that can be read once was then empty for the rest of the chain. `TapEach` sees each value lazily, and `Pipe` calls a function in a chain. |
| `ReduceInto` | It passed the result by pointer, as Laravel passes it by reference, because PHP copies arrays. A Go map or slice shares its contents, so `Reduce` does the same with no `(*m)[k]`. |
| `Pluck("user.name")` and other string paths | They need reflection, and lose the types. Pass a function to `Map`. |
| `TryCollection` and `TryKeyedCollection`, whose functions return an `error` too (#33) | A chain with a failing step read worse than a loop with `return err`, and gave nothing a loop cannot do: `break` stops it, and a loop ranges over an `iter.Seq2[T, error]`. Each of about 200 methods needed a rule for an error, and the rules were hard to keep consistent. Where does an error go in a sorted order? Does a chunk cut short by one count? The README shows the loop, `errors.Join` and `Partition` instead. |
| `TryContinueCollection`, a second type whose lazy methods pass an error on and read past it | It needed its own rule for where an error goes in `SortBy`, `Chunk`, `Partition` and `Zip`, and reviews broke most of them. Pack each error as a value (`Tuple2[U, error]`) in a plain `Collection` instead: the caller then chooses where it goes. |
