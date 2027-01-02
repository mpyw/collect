---
name: lean-proofs
description: "Write or change the Lean proofs in collect's proof/ directory, or port a method's loop to Lean. Read before adding a theorem, changing a definition that Main.lean exposes, reviewing a PR that changes proof/, or answering whether the proofs are enough."
---

# Proofs that carry weight

`proof/verify.sh` checks the mechanics: every file is imported and built, no escape hatch such as `sorry`, `axiom`, or `implemented_by` is used, every theorem rests on the standard axioms only, and every theorem that `proof/INVARIANTS.md` names exists. This skill covers what no script can judge, which is whether a theorem says anything.

## Model what the Go code does, loop by loop

A method is one `for v := range c { ... }` loop, after a check that `c` is not nil, which the model's `Coll.seq` stands for. `forRange` in `Loop.lean` is that loop, and a method's body is written as the Go body, with the file and lines in its doc comment (`Method.lean`). Do not write a method as the list function it computes (`List.filter`). A theorem that `Filter` yields `List.filter` is then true by the definition, and says nothing about when the loop reads, or what it does after `yield` returns false. The list function is what the theorem proves (`Values.lean`), not what the model is.

`Take` checks `i == n` after it yields, so it never reads the value past the nth. `Counter.take_check_first_reads_past_n` is the loop that checks before, and it reads one more. A port that "simplifies" the check would pass every value theorem and lose that one.

## Do not hide the risk in a hypothesis

A theorem is only as good as its hypotheses. `Wf` and `Source` are hypotheses about the source: that it stops after `yield` returns false, and that it reads once for each value it gives. They are theorems for `ofList` and `endless` (`ofList_source`, `endless_source`). They are the stated hypothesis for a source that a caller writes and passes to `FromSeq`, since Go's own range-over-func rules are out of the roadmap's scope. When a new hypothesis says something about the Go code, prove it in a theorem of its own, or name the differential test that covers it in the doc comment.

## Pair a guard with its counterexample

When the Go code has a guard, also prove that the guard is needed, with a concrete run where the code without it is wrong. `Counter.lean` has them: `take_zero_guard_needed` for `if n == 0 { return }`, `skip_while_latch_needed` for the `skipping` flag, and `ignoring_stop_not_stops` for the `return` after `!yield(v)`. A guard with no counterexample can be deleted by the next reader.

## When the plain statement is false, find out why

When a theorem as first stated is false, find the counterexample, prove the strongest true statement, and keep the counterexample as a theorem.

| First statement | What was false | Where |
| --- | --- | --- |
| `Take(n)` reads at most `n` values | Behind a `Filter` it reads on until it has `n` values | `take_reads_le` needs `Source`, and `take_reads_past_filter` is the run |
| `Skip(n)` of `Take(n + m)` is `Take(m)` of `Skip(n)` | They yield the same, but at `m = 0` the first reads `n` values and the second reads none | `skip_take`, and `skip_take_reads` |
| `Take(-n)` yields the last `n` values | Not of a source that never returns: it reads for ever and yields nothing | `out_take_neg` needs `fin = returned` |
| `Take(n)` then `Skip(n)` yield the collection's values | Not for a negative `n`: `Take(-n)` is the last `n` values and `Skip(-n)` skips none | `take_skip_split_iff` is the exact statement, `take_skip_split_neg` the run |
| `Chunk(n)` then flatten is the identity | Not at `n = 0`, which panics, and not for a cut source at an `n` that does not divide its count | `chunk_flatten_iff` is the exact statement, `chunk_flatten_zero` and `chunk_flatten_cut_witness` the runs |
| `Map` and `Filter` commute | `Filter` of a predicate before a `Map` keeps other values than after it | `filter_map` takes the predicate back through `f`, and `map_filter_not_comm` is the run |

## Say when a method that buffers reads

A buffering method has an answer to "when does it read": every value before the first yield (`Reverse`, the sorts, `Split`, `SplitIn`, `Pad` of a negative size, `Slice` with a negative offset or length), or a value ahead of what it yields (`ChunkWhile` and `ChunkBy` yield a run after the value that ends it), or exactly what it yields (`Chunk`, which yields a chunk when it has read its last value). State it as a theorem about reads, not as the doc comment's claim. `readAllThen_reads_all`, `Source.chunk_reads` and `Source.chunkWhile_reads` are the three shapes. A method that is `readAllThen g` gets the reads of every such method with `g` as the only thing to prove: `g` is a list function (`List.reverse`, a stable sort), and what it says of the values is a theorem about that function.

A law about a buffering method usually needs the source to return. `Chunk` then flatten is the identity for a source that returns, and a prefix for one that was cut, and `Reverse` of `Reverse` of an endless source yields nothing. Prove both: the law with `fin = returned`, and the counterexample for a source that does not return (`chunk_flatten_drops_partial`, `reverse_involution_needs_finite`).

A seeded bug only shows in the generator if the generator can tell the right code from the buggy one. `slices.SortFunc` is insertion sort up to 12 values, which is stable, so `SortFunc` in place of `SortStableFunc` is only caught by a source of 16 values (`src:huge`).

## Give each source a number when a method has several

A read of `Proc.read t` says which source it is: `t` is the source's number. With one source the number is 0. A method over several sources (`Concat`, `Zip`, `CrossJoin`, `Union`, `Replace`, `Combine`, `MustCombine`) is stated as theorems about the order of the numbers: `Concat` reads `a`, then `b`; `CrossJoin` reads `other`, then `c`; `Combine` reads the keys, then the values, when it is called; `MustCombine` reads a key and a value for each pair. Give each source of a theorem or a test its own number, or the reads cannot tell the sources apart.

`iter.Pull` is a state, not a loop: `Pull.fresh` has not started, `Pull.susp k` is at a `yield` that answers `true` or `false` with `k`, and `Pull.fin` returned. `next` runs the sequence to its next `yield` (`pullRun`), and `stop` runs it on with `false` (`drain`), reading what it reads on the way, and does nothing for a sequence that has not started or returned. `defer stopT(); defer stopU()` runs the stops last first, which `stopAll` does. A source that reads once more as it is stopped (`closeWith`) is how the test and the examples see a `stop`; a source that returns at once makes `stop` invisible.

A loop that is stopped by its consumer and may panic needs more than `Wf`: `WfP` has a leaf for the panic, and `WfP.run_eq` is `Wf.run_eq` for it. Prove "the consumer stops before the mismatch, so the run returns" through it (`mustCombine_stop_returns`).

## Say whether a theorem is per method or per chain

`map_stops` says a source that stops makes `Map` stop. `chain_stops` says it of every chain of the methods. State the per-method theorem first, since the chain theorem is an induction over it. A claim about "every chain" is not shown by testing chains, so the theorem and the test cover different things: the theorem covers every chain of the methods in `Op`, and the test covers whether the Go code is what `Method.lean` says.

## Scope each hypothesis to what the call reads

A hypothesis over every source holds for no real program. Put it on the sources the chain reads, and prove a witness: a concrete run that meets the hypotheses, passed through the theorem itself (`take_ends_witness` passes through `take_ends`). A separate example that never calls the theorem doesn't show the hypotheses can be met.

## Test both sides of every theorem

A theorem is about the model. The model matches the Go code only through the differential test, so it has to be able to fail.

| Link | Checked by |
| --- | --- |
| The model's methods and the Go methods | `TestGoAgreesWithLean` (build tag `leanmodel`), through `proof/Main.lean` |
| The Go methods and Laravel's `LazyCollection` | `TestCollectAgreesWithLaravel` (build tag `laraveloracle`), which runs Laravel, its port in `Laravel.lean`, and collect on the same requests |

The test records the whole run, not only the final slice: every read of the source and every `yield` with its answer, in order, and whether the run returned, diverged, or panicked. A consumer that stops at each position finds a method that calls `yield` again, because Go panics then.

A generator has to vary every input the code branches on: the count of `Take` and `Skip` (zero, negative, past the end, `math.MinInt`, `math.MaxInt`), a predicate that is always or never true, an empty, short or long source, one cut by its limit, an endless one, and a consumer that stops at every position. Give it a floor that fails the test when a shape is never generated (`leanFloors`). Without the floor, a branch no input reaches passes every run.

Add a mutant to `mutants/` for each kind of difference the test must see, in the Go code and in the model. A bug in a definition that a proof pins fails `lake build` first. Seed those in `Main.lean` instead, which no proof is about.

## What Lean can't reach

Lean proves facts about the model. Whether the model is the code is settled by the differential test, for the chains it generates. Whether Go calls `yield` only as the language allows is Go's rule, which the model states as `Wf` and the runtime enforces by panicking. Whether collect does what Laravel does is the oracle's. When someone asks whether the proofs are enough, answer for each link, and say which one covers each claim. `proof/INVARIANTS.md` is that answer.

The model also leaves things out. A `Proc` has no state that one read could leave for the next, its functions are pure, no run follows a panic, and a draw is a parameter. Each run of the differential test is the first read of its chain, so a `seen` map that `UniqueBy` made outside the function it returns would pass every theorem and every run. `internal/property/property_test.go` holds such claims on the Go code itself, with no Lean: add a claim there, with the status `Go`, when the model cannot state it.

A theorem about a method that no request runs says nothing of Go. `SortFunc` and the `SortKeys` methods were proved while no request ran them. Run the differential test with `-coverpkg=github.com/mpyw/collect`, and look for a method at 0%.

## Hold a law to Go as two runs

A law is two chains that say one thing, or a chain and a statement about what it yields, so `TestGoAgreesWithLeanLaws` runs both sides of every instance on Go and on the model, and then checks the law itself on the Go runs. Two sides that are equal as processes are compared in full: the same reads and yields, the same end, the same reads when the methods were called, at every place a consumer stops. A law with a condition is generated on both sides of it, and the check names the side. `Take(n)` and `Skip(n)` for a negative `n` is a shape the test has to see, with a floor, as a counterexample theorem is a statement that has to be proved. A fused function or predicate (`comp`, `and`, `or`, `after`) is made by the generator, and `Main.lean` reads it, so a law does not need a method of its own.

## Take randomness as a parameter

A method that draws at random (`Shuffle`, `RandomN`) is modelled with the draw as an argument: `shuffle π c` takes the order `π`, and `randomN n pick c` takes the positions `pick`. Each theorem holds for every parameter that is a shuffle (`IsShuffle`) or a valid pick (`ValidPick`), so it does not depend on one draw. That Go's `rand` is a shuffle or a valid pick is a `Hypothesis` row, and that every order is possible is an `Open` row: a model with one function cannot say two reads differ.

The test cannot compare values it does not control. It compares the reads, the outcome and the shape of the yields with the model, and checks the values against what the model allows (a permutation of the source, a sublist of it, as many as `n`). Run each case a few times, so that a random method that yields the same on each run is not taken for a shuffle. Do not prove a weaker claim under the stronger one's name.

## A source that closes tells a stop from the end of a loop

`closeWith t c` is a source that reads once more after `yield` returns false, as a loop with a deferred read does. A method that reads every value first answers every `yield` of the source with true, so it never stops the source: `readAllThen g (closeWith t c) = readAllThen g c` (`readAllThen_closeWith`). `Ensure` breaks out of its loop at the first value that is not a `U`, so it reads once more there and not when every value is a `U` (`ensure_closeWith_reads`). `MustEnsure` panics from inside the loop, which Go does not close, so the source is not read once more after a panic and is after a consumer's stop (`mustEnsure_closing`). Prove each of the three, and put a closing source in the generator.

A `Call` that is cut by a consumer's break needs `Call.afterBreak`, as a `Proc` needs `Proc.afterBreak`: the read that follows the break is part of the call's reads.

## State that outlives a run is a session

A claim of `Remember` is about the runs of one collection, one after another, each against its own consumer, so a model of one run cannot state it. Model the state (how many reads of the source are done), the process a run is for that state (`remRun`), and the state after the run, which the run's events decide. "The source is read once" is then a theorem over every list of consumers (`remember_reads_once`), and each bug that keeps the wrong state has a run that shows it (`remember_keeps`).

`Partition` is not a session: it reads every value when it is called, and its results are slices. It is a `Call`, as `Eager` is (`partition`, in `GroupsCalls.lean`), and "reads once" is the law that its call reads the source and `Filter` with `Reject` read it twice (`partition_reads_once`, `partition_not_filter_reject`).

## Check a guard against the true sum, not against `Int`

A guard that exists for machine arithmetic (`RangeStep` stops when `n + step` wrapped) looks dead in Lean's `Int`, which does not wrap, and a proof about it proves nothing. Model the type (`IntTy`: its least and greatest value, `wrap`), prove the theorem for every valid type, and prove that the guard holds exactly when the true sum passes `to` (`rangeLoop_eq`). Cut a loop that may run for 2^64 values with fuel, as an endless source is cut. Give each clause of the guard the run that breaks without it (`rangeLoopNoWrap_goes_round`, `rangeLoopNoTo_passes_to`), and run the differential test at every type and at the edges of each. State where the loop ends too, not only that it ends: `rangeSeq_mem_to` says `to` is yielded exactly when the step divides the distance. That statement had no float version, which is why `RangeStep` takes integers only.

## A method that returns a value is a loop with a decisive value

Each terminal method is a `Loop`: a state, a body that says whether it called the caller's function and whether it continues or returns, and what it returns at the end. `consume` runs it over a `Proc`, and `consume_wf` says the run is the list function `Loop.go` over `c.out`: the calls are `go.calls`, the reads are the source's up to the value it returned at (`tagsBefore`), and it ends as `Go.end` says. State a method as a lemma about `go` on a list (`firstWhereLoop_go`: skipped is `findIdx`, calls are the take of one more, the result is `find?`) and the claims about reads and calls follow from `consume_reads_min` and `run_calls`. A method that reads every value is `Loop.foldl`, and has `foldl_reads_all` and `foldl_diverges` for free. A `Must` method is `Tm.check` of its plain one. A loop that `simp` unfolds in its own hypothesis needs a `_body` lemma proved by `rfl`, and the `Loop.go_cons_cont` and `Loop.go_cons_ret` lemmas, instead of `unfold`. Random methods are claimed by what they may return (`ValidDraw`), and the differential test checks the choice is one of those.

## A wrapper is the method it wraps, and a window is a recursive function

`WhereInBy`, `WhereBetweenBy`, `Except` and the rest of the filters in disguise are `filter`, `reject` or `map` of a test, as their Go code is `Filter` or `Reject` of it. Define each so, and every `out_`, `nreads_` and `fin_` theorem of the filter holds of it at once. A function the method is given is pure, so a call is no event, except where the call is the point (`TapEach`, whose `c:<v>` is placed by a theorem). A method that panics when it is called (`Nth`, `Sliding`) is a function that returns `none`, and the world answers `callpanicked`. For `Sliding` state the values with a function that recurses on the rest of the list (`windows`, by well-founded recursion on the length), prove the loop against it with an invariant on the window and the values to skip, and state the reads by counting the `tagsBefore` of the run, which is `size + j * step` before window `j`. Model `ForPage`'s `int` arithmetic with `wrap64` and `maxInt`, and prove the clamp for arguments in the range of an `int`.
