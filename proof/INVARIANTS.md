# Invariants

This file lists the claims that collect makes about its lazy methods and how each is checked.
It covers the one-to-one and filtering methods: `Map`, `MapWithKeys`, `KeyBy`, `Keyed`, `Keys`, `Values`, `Filter`, `Reject`, `Take`, `Skip`, `TakeWhile`, `TakeUntil`, `SkipWhile` and `SkipUntil`, on `Collection` and `KeyedCollection`.
It covers the buffering methods too, which read ahead or hold values: `Chunk`, `ChunkWhile`, `ChunkBy`, `Split`, `SplitIn`, `Reverse`, `SortBy`, `SortByDesc`, `SortFunc`, `SortKeysBy`, `SortKeysByDesc`, `SortKeysFunc`, `UniqueBy`, `Multiply`, `Pad` and `Slice`.
`SortFunc` and the `SortKeys` methods are proved, and the differential test reaches them through `SortBy`, which calls `SortFunc`, but not on their own.
It covers the methods of several sources too: `Concat`, `Zip2` to `Zip5`, `CrossJoin`, `Union`, `Replace`, `Combine` and `MustCombine`, on `Collection` and `KeyedCollection`. A read there says which source it is (`r<t>` in the model's output), so the order in which the sources are read is a claim.
`Union` and `Replace` take integer keys, so a float NaN key, which Go's map never finds, is out of the model, as for `UniqueBy`.
The set operations (`DiffBy`, `DiffFunc`, `DiffKeys`, `DiffAssocBy` and the `Intersect` family, twelve forms, which read `other` whole before the collection) are covered too. The laws that tie them together (fusion, the split of `Take` and `Skip`, `Chunk` then flatten, and the keys that keyed methods keep) are covered too, each with the counterexample to its plain form. The methods that remain come later, as the roadmap in [#12](https://github.com/mpyw/collect/issues/12) says. The [Coverage](#coverage) table at the end lists every exported function and method, with the claims that cover it or `Open`, and `proof/coverage.sh` fails when one is missing.
The group methods are covered too: `GroupBy`, `MapToGroups`, `CountBy` and `ModeBy`, which read the source whole before the first group, and `Shuffle`, `Eager`, `Ensure`, `MustEnsure` and `RandomN`, which read it whole before the first value or when they are called, on `Collection` and `KeyedCollection`. `Shuffle` and `RandomN` are random in Go. The model takes the order of the one and the positions of the other as parameters, every theorem holds for every parameter that is a shuffle or a valid pick, and `TestGoAgreesWithLeanGroups` checks what Go yields of them against what the model allows (V24). A float NaN key, which `GroupBy` and the others make a group of its own each time, is out of the model, as for `UniqueBy`.
The sources are covered too: `Of`, `FromSlice`, `FromSeq`, `FromSeq2`, `FromEntries`, `FromMap`, `Seq`, `Range`, `RangeStep` and `Times`. So are the two methods that keep state across reads, `Partition` and `Remember`, whose claims are about a session of runs, not about one run. `RangeStep` is modelled over a machine integer (`IntTy`), so its overflow guard is proved against the true sum, and over `Float` and `Float32`, where only the shape of the loop is proved and the values are compared with Go. Their tests are `TestGoAgreesWithLeanSources` and `TestGoAgreesWithLeanState`, which run `proof/Main.lean`'s worlds `sources` and `state`. The order of a Go map, a write to a slice's element during a run, the mutex of `Partition`, `runtime.AddCleanup`, a panicking `match` or source, and float arithmetic are outside the model, and are the Hypothesis rows P19, P33 and V28.

## Status key

| Status | Meaning |
| --- | --- |
| Lean | A theorem in `proof/Collect` states it, over a model that is a port of the Go loops. |
| Lean + diff | A theorem states it, and `TestGoAgreesWithLean` (build tag `leanmodel`) compares the model with the Go methods on generated chains, run by `proof/Main.lean`. For a law, `TestGoAgreesWithLeanLaws` runs both sides of it, and checks what the law says of the Go runs. |
| Hypothesis | Stated, not proved. Go's own rules for a range-over-func are the reason. |
| Open | Nothing checks it yet. The row says what would. |

A theorem is named with its module, as `proof/Axioms.lean` prints it. `proof/verify.sh` fails when a name in this file is not a theorem.

## How the links chain

1. **Lean proves the model.** The model is `Method.lean`, one `for range` loop for each method, and the theorems are about it. `proof/verify.sh` builds every file and fails on `sorry`, `axiom`, `implemented_by`, `native_decide` or an axiom beyond Lean's standard three.
2. **The differential test ties the model to Go.** `TestGoAgreesWithLean` runs each generated chain on `collect` and on the model, and compares every read of the source and every `yield` with its answer, the number of reads when the chain was built, and how the run ended. A consumer stops at every position of every chain.
3. **Controls show the test can fail.** `scripts/controls.sh` seeds a bug in the Go code or the model, and fails if the test still passes.
4. **The oracle ties collect to Laravel.** Not yet: step 6 of the roadmap.

## The protocol

| id | claim | status | theorems |
| --- | --- | --- | --- |
| P1 | After `yield` returns false a method calls it no more, reads no more, and returns: for every consumer, and for every source that stops | Lean + diff | `Collect.map_stops`, `Collect.filter_stops`, `Collect.reject_stops`, `Collect.takeUntil_stops`, `Collect.takeWhile_stops`, `Collect.skipWhile_stops`, `Collect.skipUntil_stops`, `Collect.skip_stops`, `Collect.take_stops`, `Collect.keyed_stops`, `Collect.keyBy_stops`, `Collect.mapWithKeys_stops`, `Collect.keys_stops`, `Collect.values_stops`, `Collect.mapKV_stops`, `Collect.filterKV_stops` |
| P2 | The same holds of every chain of these methods | Lean | `Collect.chain_stops`, `Collect.chain_wf` |
| P3 | `Stops`, which is about runs, is the structural `Wf` that the proofs use | Lean | `Collect.wf_iff_stops`, `Collect.Wf.stops`, `Collect.Stops.wf` |
| P4 | The sources the proofs and the tests use stop | Lean | `Collect.ofList_stops`, `Collect.endless_stops` |
| P5 | A loop that ignores the answer of `yield` is not `Stops`, and a range loop over it panics | Lean | `Collect.ignoring_stop_panics`, `Collect.ignoring_stop_not_stops` |
| P6 | A source passed to `FromSeq` stops after `yield` returns false | Hypothesis | Go's runtime panics when it does not |
| P7 | The buffering methods keep a source that stops stopping, and after `yield` returns false they call it no more | Lean + diff | `Collect.reverse_stops`, `Collect.sortFunc_stops`, `Collect.sortBy_stops`, `Collect.sortByDesc_stops`, `Collect.sortKeysBy_stops`, `Collect.sortKeysByDesc_stops`, `Collect.sortKeysFunc_stops`, `Collect.splitIn_stops`, `Collect.split_stops`, `Collect.pad_stops`, `Collect.slice_stops`, `Collect.uniqueBy_stops`, `Collect.multiply_stops`, `Collect.chunk_stops`, `Collect.chunkLoop_stops`, `Collect.chunkWhile_stops`, `Collect.chunkBy_stops`, `Collect.flatten_stops` |
| P8 | The chains of the buffering methods stop too, which is `chain_stops` with them in `Op` | Lean | `Collect.chain_stops`, `Collect.chain_wf` |
| P9 | `Concat`, `Zip2` to `Zip5`, `CrossJoin`, `Union` and `Replace` keep sources that stop stopping: after `yield` returns false they call it no more, read no more, and return. So does a chain after any of them | Lean + diff | `Collect.cat_wf`, `Collect.concat_wf`, `Collect.concat_stops`, `Collect.crossJoin_wf`, `Collect.crossJoin_stops`, `Collect.union_wf`, `Collect.union_stops`, `Collect.replace_wf`, `Collect.replace_stops`, `Collect.concat_chain_stops`, `Collect.crossJoin_chain_stops`, `Collect.union_chain_stops`, `Collect.replace_chain_stops`, `Collect.combine_chain_stops`, `Collect.zip_wf`, `Collect.zip_stops`, `Collect.zip_chain_stops` |
| P10 | `MustCombine` stops too, with one more leaf, the panic `ErrLengthMismatch`: a consumer that says stop is answered with a return, and the pulled values are stopped on every way out of it: the stop, a mismatch either way, and a panic of the keys | Lean + diff | `Collect.mustCombine_wfP`, `Collect.WfP.run_eq`, `Collect.PullTame.stop_done`, `Collect.mustCombine_stops_values`, `Collect.mustCombine_stops_values_on_panic`, `Collect.mustCombine_values_returned_on_panic`, `Collect.mustCombine_stops_values_on_key_panic` |
| P11 | `Zip` stops every source it pulled on every way out, last first, as its deferred `stop` calls run: a consumer that stops at row `j` ends the run with one read for each source that still had a value, the last source first. Stopped first to last it would differ. A consumer that stops after the last row never stops `Zip`. A source that is done is not stopped | Lean + diff | `Collect.zip_stop_cleanup`, `Collect.zip_stop_cols`, `Collect.zip_stop_silent`, `Collect.zip_stop_beyond`, `Collect.zip_stop_order_matters`, `Collect.zip_stop_skips_done`, `Collect.stopAll_eq`, `Collect.PullWf.stop` |
| P12 | The twelve set operations (`DiffBy`, `IntersectBy`, `DiffFunc`, `IntersectFunc` of both types, and `DiffKeys`, `IntersectKeys`, `DiffAssocBy`, `IntersectAssocBy`) are one loop that reads `other` whole, and then `Filter` of the collection by what it kept. The model is one definition, `setOp`, and each method is an instance of it, so the protocol is proved once: the process is well formed, and every chain of the earlier methods goes on after it and stops | Lean + diff | `Collect.setOp_wf`, `Collect.diffBy_wf`, `Collect.intersectBy_wf`, `Collect.diffByKeyed_wf`, `Collect.intersectByKeyed_wf`, `Collect.diffFunc_wf`, `Collect.intersectFunc_wf`, `Collect.diffFuncKeyed_wf`, `Collect.intersectFuncKeyed_wf`, `Collect.diffKeys_wf`, `Collect.intersectKeys_wf`, `Collect.diffAssocBy_wf`, `Collect.intersectAssocBy_wf`, `Collect.setOp_chain_stops`, `Collect.diffBy_chain_stops`, `Collect.intersectBy_chain_stops`, `Collect.diffFunc_chain_stops`, `Collect.intersectFunc_chain_stops`, `Collect.diffKeys_chain_stops`, `Collect.intersectKeys_chain_stops`, `Collect.diffAssocBy_chain_stops`, `Collect.intersectAssocBy_chain_stops`, `Collect.diffBy_chain_witness`, `Collect.setOp_stopAt` |
| P13 | An `other` that does not return as a whole (it diverges or panics) means the collection is not read at all and nothing is yielded. Calling a set operation reads nothing, as the loops are in the returned sequence | Lean + diff | `Collect.setOp_other_diverges`, `Collect.setOpCall_reads`, `Collect.setOp_then_chain_call_reads`, `Collect.tags_filter`, `Collect.tags_map`, `Collect.fin_setOp` |
| P14 | The group methods (`GroupBy`, `MapToGroups`, `CountBy`, `ModeBy`) and `Shuffle`, on both types, keep a source that stops stopping: after `yield` returns false they call it no more, read no more, and return, and so does a chain after any of them. They are one loop that reads the source whole and yields after it returned, so the model is `readAllThen` of a list function (`groupsLoop_eq`) and the protocol is that of `readAllThen`. A source that closes is never stopped by them, so it is the same run as an ordinary one | Lean + diff | `Collect.groupsLoop_eq`, `Collect.groupBy_eq`, `Collect.mapToGroups_eq`, `Collect.countBy_eq`, `Collect.modeBy_eq`, `Collect.groupsLoop_wf`, `Collect.groupBy_wf`, `Collect.mapToGroups_wf`, `Collect.countBy_wf`, `Collect.modeBy_wf`, `Collect.groupByKeyed_wf`, `Collect.mapToGroupsKeyed_wf`, `Collect.countByKeyed_wf`, `Collect.modeByKeyed_wf`, `Collect.groupBy_stops`, `Collect.mapToGroups_stops`, `Collect.countBy_stops`, `Collect.modeBy_stops`, `Collect.groupBy_chain_stops`, `Collect.mapToGroups_chain_stops`, `Collect.countBy_chain_stops`, `Collect.modeBy_chain_stops`, `Collect.shuffle_wf`, `Collect.shuffle_stops`, `Collect.shuffle_chain_stops`, `Collect.readAllThen_closeWith`, `Collect.groupBy_closeWith`, `Collect.shuffle_closeWith` |
| P15 | `MustEnsure` stops too, with a leaf for its own panic: a consumer that says stop at a value before the first that is not a `U` is answered with a return, and the panic is not reached. The panic is Go's own, from inside the loop body, so a source that closes is not read once more after it, where it is after a consumer's stop. The model is hand-written, as `Map` is, and its stop is `afterBreak` | Lean + diff | `Collect.mustEnsure_wfP`, `Collect.WfP.run_eq`, `Collect.WfP.yields_stopAt`, `Collect.WfP.outcome_stopAt`, `Collect.mustEnsure_stop_returns`, `Collect.mustEnsure_panics`, `Collect.mustEnsure_closing` |
| P16 | The collections that `Eager`, `Ensure` and `RandomN` return stop and read nothing of the source. The loop of `Ensure` breaks at the first value that is not a `U`, so a source that closes is read once more there, and is not when every value is a `U`. `Eager` and `RandomN` of a source that closes are as of one that does not, as they never break | Lean + diff | `Collect.eager_collection`, `Collect.ensure_collection`, `Collect.ensureLoop_closeWith`, `Collect.ensure_closeWith_final`, `Collect.ensure_closeWith_reads`, `Collect.ensure_closing`, `Collect.eager_closeWith`, `Collect.randomN_closeWith`, `Collect.Call.readAll_closeWith` |
| P17 | After `yield` returns false a run of `Remember` calls it no more and returns, for every state and every source that stops. It does not answer `false` to the source: `iter.Pull` leaves it suspended | Lean + diff | `Collect.remRun_wf`, `Collect.remRun_stops` |
| P18 | The same for both results of `Partition`, for every state of the split | Lean + diff | `Collect.partitionRun_wf`, `Collect.partitionRun_stops` |
| P19 | The mutex of `Partition`, which is for reads from several goroutines, and the `runtime.AddCleanup` of `Remember`, which stops a source that no reader is left for, are outside the model: a session is one reader after another | Hypothesis | Go's `sync.Mutex` and `runtime.AddCleanup`. `TestRememberStopsSourceWhenCollected` checks the second |
| P31 | After `yield` returns false `Of`, `FromSlice`, `FromEntries`, `FromMap`, `Range`, `RangeStep` (integers and floats) and `Times` call it no more and return, for every consumer, every type and every step | Lean + diff | `Collect.fromSlice_wf`, `Collect.fromSlice_stops`, `Collect.of_wf`, `Collect.of_stops`, `Collect.fromEntries_wf`, `Collect.fromEntries_stops`, `Collect.fromMap_wf`, `Collect.fromMap_stops`, `Collect.rangeLoop_wf`, `Collect.rangeSeq_wf`, `Collect.rangeSeq_stops`, `Collect.floatSeq_wf`, `Collect.floatSeq_stops`, `Collect.times_wf`, `Collect.times_stops` |
| P32 | `FromSeq`, `FromSeq2` and `Seq` add nothing to the sequence: `Seq` returns the sequence it was given, one that stops stays stopping (P6 is the hypothesis), and a nil one, as the zero value has, is empty: it yields nothing, reads nothing and returns | Lean + diff | `Collect.seq_fromSeq`, `Collect.seq_fromSeq_nil`, `Collect.seq_zero`, `Collect.seq_zero_out`, `Collect.fromSeq_wf`, `Collect.seq_wf`, `Collect.seq_evs` |
| P33 | Three rules of Go that the sources use: a range over a map yields each pair once, in an order that differs from one read to the next. A range over a slice reads each element as it is when the loop reaches it, so a write during a run is seen from there on (the model changes the elements only between runs). Float arithmetic is IEEE 754, so the values of a float range are checked against Go by the differential test, bit for bit, and no theorem says what a float is | Hypothesis | Go's spec for `range` over a map and a slice, and for floats. `TestGoAgreesWithLeanSources` compares every float value |

## Reads

| id | claim | status | theorems |
| --- | --- | --- | --- |
| R1 | An intermediate method reads nothing on its own: building any chain of these methods reads nothing, and `Eager`, which does, is told apart | Lean + diff | `Collect.Op.call_reads`, `Collect.chainCall_reads`, `Collect.eager_reads_when_called` |
| R2 | `Map` reads what its source reads, at the same places | Lean + diff | `Collect.nreads_map`, `Collect.evs_map`, `Collect.fin_map` |
| R3 | `Filter`, `Skip` and `SkipWhile` read every value their source gives, and no consumer makes a method read more than that | Lean + diff | `Collect.nreads_filter`, `Collect.nreads_skip`, `Collect.nreads_skipWhile`, `Collect.nreads_skipUntil`, `Collect.Wf.reads_le` |
| R4 | `Take(n)` reads at most `n` values of a source that reads once for each value | Lean + diff | `Collect.take_reads_le`, `Collect.Source.nreads_takeNat` |
| R5 | `Take(n)` of an endless source ends, for every consumer | Lean + diff | `Collect.take_ends`, `Collect.take_ends_witness` |
| R6 | An endless source that nothing cuts does not end, so R5 is the work of `Take` | Lean + diff | `Collect.map_endless_diverges`, `Collect.endless_not_cut_diverges` |
| R7 | `TakeWhile` and `TakeUntil` read no value past the first that ends them | Lean + diff | `Collect.Source.nreads_takeWhile`, `Collect.Source.nreads_takeUntil` |
| R8 | `Take(-n)` reads every value, even when its consumer stops at the first | Lean + diff | `Collect.take_last_reads_all` |
| R9 | A source that reads once for each value is needed for R4: a `Filter` in between reads on | Lean | `Collect.take_reads_past_filter` |
| R10 | A method that reads every value first (`Reverse`, `SortFunc`, `SortBy`, `SortByDesc`, `SortKeysBy`, `SortKeysByDesc`, `SortKeysFunc`, `Split`, `SplitIn`, `Pad` of a negative size, `Slice` with a negative offset or length, `Take(-n)`) makes its source read every value before it yields the first, for every consumer | Lean + diff | `Collect.readAllThen_reads_all`, `Collect.nreads_readAllThen`, `Collect.evs_readAllThen`, `Collect.fin_readAllThen`, `Collect.take_last_reads_all` |
| R11 | Over a source that never returns, such a method yields nothing and diverges | Lean + diff | `Collect.readAllThen_diverges`, `Collect.sort_endless_yields_nothing`, `Collect.reverse_involution_needs_finite` |
| R12 | `Chunk(n)` yields a chunk as soon as it has read its `n` values: a consumer that stops at the `j`th chunk made the source read `(j + 1) * n` values, or all of them if there are fewer | Lean + diff | `Collect.Source.chunk_reads`, `Collect.nreads_chunkLoop` |
| R13 | `ChunkWhile` yields a run when it has read the value that ends it: the lengths of the first `j + 1` runs, and one more value, or all of them. `ChunkBy` is `ChunkWhile` of "the key is the last one's" | Lean + diff | `Collect.Source.chunkWhile_reads`, `Collect.Source.chunkBy_reads`, `Collect.chunkBy_eq_chunkWhile`, `Collect.chunkWhile_reads_past_run` |
| R14 | `UniqueBy` and `Multiply` read their source once, however many copies `Multiply` makes, and `Multiply` of a count that is not positive reads nothing | Lean + diff | `Collect.nreads_uniqueBy`, `Collect.nreads_multiply`, `Collect.multiply_reads_once`, `Collect.multiply_nonpositive_reads_nothing` |
| R15 | `Concat` reads its sources one after the other: the numbers of its reads are the first source's, then the second's. A source that does not return is the last one read, and a consumer that stops inside a source never reads the next | Lean + diff | `Collect.tags_cat`, `Collect.tags_concat`, `Collect.concat_diverged_first`, `Collect.concat_stop_in_first`, `Collect.concat_order_witness`, `Collect.concat_endless_first_witness` |
| R16 | `CrossJoin`, `Union` and `Replace` read `other` whole before they read the collection, and before the first yield. A source that does not return as `other` means the collection is never read | Lean + diff | `Collect.tags_crossJoin`, `Collect.crossJoin_other_diverges`, `Collect.crossJoin_reads_other_first`, `Collect.evs_union`, `Collect.evs_replace`, `Collect.tags_union`, `Collect.tags_replace`, `Collect.union_other_diverges`, `Collect.replace_other_diverges`, `Collect.union_reads_other_first`, `Collect.tags_foldDo`, `Collect.evs_foldDo` |
| R17 | `CrossJoin` of an empty `other` reads none of the collection, so one that never ends is no trouble. Without the guard it would read for ever | Lean + diff | `Collect.crossJoin_empty_other`, `Collect.crossJoin_guard_needed` |
| R18 | `Combine` reads when it is called, the keys whole and then the values whole, which is why it is not in R1. A keys source that does not return is read for ever and the values are not read | Lean + diff | `Collect.combine_events`, `Collect.combine_reads`, `Collect.combine_reads_when_called`, `Collect.combine_reads_keys_first`, `Collect.combine_keys_diverge`, `Collect.Call.events_readAll`, `Collect.Call.reads_readAll` |
| R19 | `MustCombine` reads as it goes: a key and then a value for each pair, so a consumer that stops at the first pair has read one of each | Lean + diff | `Collect.mustCombine_lazy`, `Collect.mustCombine_reads_interleaved` |
| R20 | `Zip` pulls one value of each source that has one, in the order of the sources, for each row, and reads an exhausted source no more. A consumer that stops at row `j` made each source read `min (j + 1) length` times, and none reads more than `j + 1` times | Lean + diff | `Collect.zip_run`, `Collect.zip_trace_cols`, `Collect.zip_reads_lockstep`, `Collect.zip_reads_stop`, `Collect.zip_reads_no_ahead`, `Collect.zip_reads_stop_witness` |
| R21 | The reads of every set operation are the reads of `other`, whole and in order, and then, if `other` returned, the reads of the collection, whole: `other.tags ++ c.tags`. Against any consumer a run starts with all the reads of `other` | Lean + diff | `Collect.tags_setOp`, `Collect.evs_setOp`, `Collect.setOp_reads_other_first`, `Collect.tags_diffBy`, `Collect.tags_intersectBy`, `Collect.tags_diffFunc`, `Collect.tags_intersectFunc`, `Collect.tags_diffKeys`, `Collect.tags_intersectKeys`, `Collect.tags_diffAssocBy`, `Collect.tags_intersectAssocBy`, `Collect.diffBy_reads_other_first` |
| R22 | The keyed `DiffBy` and `DiffFunc` read `other.Values()`, which reads as `other` does, and keyed `IntersectBy` ranges over `other` itself: the reads are the same | Lean + diff | `Collect.tags_diffByKeyed`, `Collect.tags_diffFuncKeyed`, `Collect.tags_intersectByKeyed`, `Collect.tags_intersectFuncKeyed` |
| R23 | No consumer makes a set operation read more than `other` whole and the collection whole. The collection is read whole whatever `other` is: `IntersectBy` of an empty `other` reads all of the collection and yields nothing, and does not return when the collection never ends. There is no guard that returns first, as `CrossJoin`'s R17 is | Lean + diff | `Collect.nreads_setOp`, `Collect.setOp_reads_le`, `Collect.intersectBy_empty_other_reads_all`, `Collect.intersectBy_empty_other_endless_diverges` |
| R24 | `DiffBy` of an empty `other` is the collection itself, as a process: the same reads and the same yields for every consumer | Lean + diff | `Collect.diffBy_empty_other`, `Collect.diffFunc_empty_other`, `Collect.filter_all_eq` |
| R25 | The group methods and `Shuffle` read every value of their source before they yield the first, for every consumer: one that stops at the first group saves nothing. A source that does not return, an endless one cut by its limit, gives no group, and the run diverges | Lean + diff | `Collect.readAllThen_reads_all`, `Collect.groupBy_reads_all`, `Collect.mapToGroups_reads_all`, `Collect.countBy_reads_all`, `Collect.modeBy_reads_all`, `Collect.shuffle_reads_all`, `Collect.groupBy_diverges`, `Collect.mapToGroups_diverges`, `Collect.countBy_diverges`, `Collect.modeBy_diverges`, `Collect.shuffle_diverges`, `Collect.tags_groupsLoop`, `Collect.tags_groupBy`, `Collect.tags_mapToGroups`, `Collect.tags_countBy`, `Collect.tags_modeBy`, `Collect.tags_shuffle`, `Collect.groupBy_reads_all_witness`, `Collect.groupBy_endless_witness` |
| R26 | Calling a group method, `Shuffle` or `MustEnsure` reads nothing: the loop is in the sequence it returns. `Eager`, `Ensure` and `RandomN` are the ones of this slice that read when called (R27, R28, R30) | Lean + diff | `Collect.groupBy_call_reads`, `Collect.shuffle_call_reads`, `Collect.mustEnsure_call_reads` |
| R27 | `Eager` reads every value when it is called, as `Combine` does, and the collection it returns reads nothing of the original: `Eager(c).Take(n)` reads the whole source where `Take(n)` of the source reads `n`. A source that does not return makes the call read for ever | Lean + diff | `Collect.eager_events`, `Collect.eager_reads`, `Collect.eager_final`, `Collect.eager_diverges`, `Collect.eager_panics`, `Collect.eagerCall_reads_eq`, `Collect.take_reads_less_than_eager`, `Collect.eager_take_witness` |
| R28 | `Ensure` reads up to and including the first value that is not a `U`, and no further, so it reads fewer than the source has. With no such value it reads the whole source. A source that closes is read once more at that value | Lean + diff | `Collect.ensureLoop_reads`, `Collect.ensure_reads`, `Collect.ensure_reads_bad`, `Collect.ensure_reads_good`, `Collect.ensure_closeWith_reads`, `Collect.ensure_closing` |
| R29 | `MustEnsure` reads as it yields: up to and including the first value that is not a `U`, and none past it, for a consumer that takes everything. A consumer that stops reads less. It does not read the whole source first, as the groups do | Lean + diff | `Collect.Source.nreads_mustEnsure`, `Collect.mustEnsure_lazy_ensure_not`, `Collect.mustEnsure_witness` |
| R30 | `RandomN` reads every value when it is called, for every `n`, `n <= 0` too, as the clamp comes after `c.All()`. An `n` that is more than there are fails after the reads, not before them | Lean + diff | `Collect.randomN_events`, `Collect.randomN_reads`, `Collect.randomN_diverges`, `Collect.randomN_nonpos`, `Collect.randomN_witness` |
| R31 | Calling `Remember` or `Partition` reads nothing: the first read of the source is the first read of either result | Lean + diff | `Collect.remember_call_reads_nothing`, `Collect.partition_call_reads_nothing` |
| R32 | `Remember` reads the source once over any session: however many runs there are, and wherever each stops, they read no more than one run that takes everything. A run reads what is left of the source, and the state after it is the farthest value any run reached | Lean + diff | `Collect.remRun_reads_le`, `Collect.rememberRuns_reads_le`, `Collect.remember_reads_once`, `Collect.nreads_remRun`, `Collect.tags_remRun`, `Collect.Source.remRun_reads_stopAt`, `Collect.Source.remember_next`, `Collect.remember_stop_positions` |
| R33 | The first run of `Remember` is the source's own run, event for event. Every run after a run that took everything reads nothing, whatever its consumer | Lean + diff | `Collect.remember_first_run`, `Collect.remember_after_full_run`, `Collect.remember_second_run_reads_nothing`, `Collect.evs_remRun`, `Collect.fin_remRun` |
| R34 | The first run of either result of `Partition` reads the whole source, even when its consumer stops at the first value, when the source returns | Lean + diff | `Collect.partition_first_run_reads`, `Collect.partition_stop_first_keeps_both` |
| R35 | `Partition` reads the source once over any session of either result: the first run reads it, every later run reads nothing, so reading the second result after the first costs no read | Lean + diff | `Collect.partition_done_reads_nothing`, `Collect.partition_session_reads`, `Collect.partition_second_result_free` |
| R36 | A source that does not return (a cut one, or one that panics) leaves the split not ended, so `Partition` keeps nothing from it: every run reads it again, as far as it goes, and yields nothing | Lean + diff | `Collect.partitionNext_returned`, `Collect.partitionNext_not_returned`, `Collect.partition_cut_rereads` |
| R57 | Calling a source reads nothing, and a run of one reads nothing of its own: `FromSlice`, `Of`, `FromMap`, `Range`, `RangeStep`, `Times` and `FromSeq` of nil have no source to read, and `FromSeq` and `FromSeq2` do not run the sequence when called | Lean + diff | `Collect.fromSeq_call_reads`, `Collect.fromSeq_nil_nreads`, `Collect.fromSlice_tags`, `Collect.fromSlice_nreads`, `Collect.fromMap_tags`, `Collect.rangeSeq_tags`, `Collect.rangeSeq_nreads`, `Collect.floatSeq_tags`, `Collect.floatSeq_nreads`, `Collect.times_tags`, `Collect.times_nreads`, `Collect.rangeLoop_tags` |
| R58 | `FromEntries` reads what its collection reads, one for one and at the same places, and ends as it ends. It reads nothing when called | Lean + diff | `Collect.fromEntries_evs`, `Collect.fromEntries_nreads`, `Collect.fromEntries_tags`, `Collect.fromEntries_fin`, `Collect.fromEntries_eq_map` |
| R59 | `FromSlice` counted, as the tests count a source, is one read for each value: the sources that every other theorem uses are `FromSlice` | Lean | `Collect.ofList_eq_counted`, `Collect.counted_fromSlice_nreads` |
| R60 | `Times(n, f)` calls `f` once for each value it yields, never twice, and for none when `n < 1`: `Take(0)` returns before the range yields anything | Lean + diff | `Collect.times_nonpos`, `Collect.times_concrete`, `Collect.times_tags` |

## Values

| id | claim | status | theorems |
| --- | --- | --- | --- |
| V1 | Each method yields what its list function does: `List.map`, `List.filter`, `List.take`, `List.drop`, `List.takeWhile`, `List.dropWhile`, and the last `n` for a negative `Take` | Lean + diff | `Collect.out_map`, `Collect.out_filter`, `Collect.out_reject`, `Collect.out_takeUntil`, `Collect.out_takeWhile`, `Collect.out_skipWhile`, `Collect.out_skipUntil`, `Collect.out_skip`, `Collect.out_take_nonneg`, `Collect.out_take_neg`, `Collect.out_keyed` |
| V2 | A consumer that stops at the `j`th value sees the first `j + 1` of what a consumer that takes everything sees, and the run returns | Lean + diff | `Collect.Wf.yields_stopAt`, `Collect.Wf.outcome_stopAt`, `Collect.chain_stopAt`, `Collect.Wf.run_eq` |
| V3 | Keyed methods keep their keys | Lean + diff | `Collect.mapKV_keys`, `Collect.filterKV_out`, `Collect.values_keyed`, `Collect.keys_keyed`, `Collect.keyBy_out` |
| V4 | `Reverse` yields `List.reverse` of what its source yields, when the source returns | Lean + diff | `Collect.out_reverse`, `Collect.fin_reverse`, `Collect.out_readAllThen`, `Collect.out_readAllThen_of_ne` |
| V5 | A sort yields a permutation of its source in order, and equal keys keep theirs, as `slices.SortStableFunc` does: the model is `List.mergeSort` | Lean + diff | `Collect.out_sortFunc`, `Collect.stableSort_perm`, `Collect.stableSort_sorted`, `Collect.stableSort_stable`, `Collect.sortBy_sorted`, `Collect.sortBy_stable`, `Collect.sortByDesc_sorted`, `Collect.sortByDesc_stable`, `Collect.cmpInt_le_zero`, `Collect.sortKeysBy_eq_sortBy`, `Collect.sortKeysByDesc_eq_sortByDesc` |
| V6 | `UniqueBy` yields the first value of each key, and drops the later ones with a key seen before, not only a key that came just before | Lean + diff | `Collect.out_uniqueBy`, `Collect.dedupGo_cons`, `Collect.dedupGo_sublist`, `Collect.dedupGo_nodup`, `Collect.dedupGo_covers` |
| V7 | `Multiply`, `Pad` and `Slice` yield the list they compute: the values `n` times over, padded to the size at the end or the front, `array_slice` | Lean + diff | `Collect.out_multiply`, `Collect.out_multiplyLoop`, `Collect.out_pad_nonneg`, `Collect.out_pad_neg`, `Collect.out_padLoop`, `Collect.out_slice_nonneg` |
| V8 | `Chunk(n)`, `Split(n)` and `SplitIn(n)` yield the chunks that `chunksOf` says. `ChunkWhile` yields the runs that `runsFrom` says, and without the last when its source does not return | Lean + diff | `Collect.out_chunkLoop`, `Collect.out_splitIn`, `Collect.Source.out_chunkWhile`, `Collect.chunksOf_nil`, `Collect.chunksOf_cons`, `Collect.chunksOf_append_full` |
| V9 | `Concat` yields the values of its sources in order, and returns when they all do | Lean + diff | `Collect.evs_cat`, `Collect.out_cat`, `Collect.fin_cat`, `Collect.out_concat`, `Collect.fin_concat`, `Collect.fin_concat_cons` |
| V10 | `CrossJoin` yields, for each value of the collection in order, a row with each value of `other` in order: `c.out.length * other.out.length` rows | Lean + diff | `Collect.out_crossJoin`, `Collect.fin_crossJoin`, `Collect.length_out_crossJoin`, `Collect.crossLoop_all`, `Collect.out_readAllDo`, `Collect.tags_readAllDo`, `Collect.evs_readAllDo`, `Collect.fin_readAllDo` |
| V11 | `Union` yields the collection's pairs as they come, and then the pairs of `other` whose key the collection does not have. `other` leaves one place for a key: its first, with its last value. `Replace` yields the collection's pairs with `other`'s value for a key `other` has | Lean + diff | `Collect.out_union`, `Collect.out_replace`, `Collect.keyedLoop_all`, `Collect.lookupKey_upsert`, `Collect.lookupKey_collapse`, `Collect.mem_collapse_iff`, `Collect.mem_keys_collapse`, `Collect.nodup_keys_collapse`, `Collect.union_extra_iff`, `Collect.out_union_empty_left`, `Collect.union_last_value_wins`, `Collect.union_collection_wins`, `Collect.union_keeps_collection_pairs`, `Collect.replace_other_wins`, `Collect.union_ne_replace` |
| V12 | `Combine` returns the pairs, and reads nothing more, when the lengths are equal, and the error `ErrLengthMismatch` when they are not | Lean + diff | `Collect.combine_returns`, `Collect.combine_err`, `Collect.combine_collection` |
| V13 | `MustCombine` yields the pairs of the shorter length, and panics at the end if and only if the lengths differ, whichever is longer. A consumer that stops at a pair that is yielded is not made to panic | Lean + diff | `Collect.out_mustCombine`, `Collect.fin_mustCombine`, `Collect.mustCombine_stop_returns`, `Collect.mustCombineLoop_all`, `Collect.mustCombine_keys_longer`, `Collect.mustCombine_values_longer`, `Collect.mustCombine_equal` |
| V14 | `Zip2` to `Zip5` yield the rows of the padded transpose of their sources: row `i` has value `i` of each source, and the zero value of a source that has no value `i`. So the length is the longest source's. `Zip` of one source is its values as one-element rows. One source that does not return makes `Zip` not return, and a source that panics makes it panic | Lean + diff | `Collect.out_zip`, `Collect.fin_zip`, `Collect.length_out_zip`, `Collect.le_length_out_zip`, `Collect.length_out_zip_le`, `Collect.out_zip_singleton`, `Collect.zip_returns_iff`, `Collect.zip_returns_all`, `Collect.zip_diverges` |
| V15 | The values of `DiffBy`, `IntersectBy`, `DiffFunc` and `IntersectFunc` are the collection's values that are not (are) among those of `other`, by the key `f` gives or by `eq(v, o)` for some `o`, in the collection's order. Nothing is yielded when `other` does not return | Lean + diff | `Collect.out_setOp`, `Collect.out_diffBy`, `Collect.out_intersectBy`, `Collect.out_diffFunc`, `Collect.out_intersectFunc`, `Collect.fin_setOp`, `Collect.mem_foldl_cons`, `Collect.any_foldl_snoc` |
| V16 | Each pair of the keyed `DiffBy`, `IntersectBy`, `DiffFunc` and `IntersectFunc` keeps its own key, and only its value is compared, with the values of `other`. `DiffKeys` and `IntersectKeys` compare the keys only. The two are different methods: the pair `(1, 5)` is dropped by `DiffBy` of `(2, 5)` and kept by `DiffKeys` of it | Lean + diff | `Collect.out_diffByKeyed`, `Collect.out_intersectByKeyed`, `Collect.out_diffFuncKeyed`, `Collect.out_intersectFuncKeyed`, `Collect.out_diffKeys`, `Collect.out_intersectKeys`, `Collect.diffBy_ignores_keys`, `Collect.diffBy_by_key` |
| V17 | `DiffAssocBy` and `IntersectAssocBy` compare a pair with the last value of its key in `other`, as `f` gives it: a pair whose key `other` has twice stays in `DiffAssocBy` when its value differs from the last one, even if it is the first | Lean + diff | `Collect.lookupKey_assoc`, `Collect.out_diffAssocBy`, `Collect.out_intersectAssocBy`, `Collect.diffAssocBy_last_wins`, `Collect.intersectAssocBy_last_wins` |
| V18 | `DiffFunc` calls `eq(v, o)` with the collection's value first, so an equality that is not symmetric says which side is which. `DiffFunc` of `=` is `DiffBy` of the identity | Lean + diff | `Collect.diffFunc_arg_order`, `Collect.diffFunc_eq_diffBy` |
| V19 | `GroupBy` yields the keys as they first came, each once, and each group has the values of its key in the order of the source: no value is lost or repeated, no group is empty, and the groups together are a permutation of the source. `MapToGroups` groups what `f` returns by the key it returns, the same way. The keyed forms group the pairs, each with its own key. The model is a port of the loop of `groupsOf`, which finds a group by its position | Lean + diff | `Collect.groupAdd_perm`, `Collect.groupsOf_perm`, `Collect.groupsOf_keys_nodup`, `Collect.groupsOf_eq`, `Collect.groupsOf_keys`, `Collect.groupsOf_group`, `Collect.groupsOf_mem`, `Collect.groupsOf_ne_nil`, `Collect.groupsOf_sum_length`, `Collect.groupsOf_map_elem`, `Collect.out_groupBy`, `Collect.out_mapToGroups`, `Collect.groupBy_keys`, `Collect.groupBy_keys_nodup`, `Collect.groupBy_group`, `Collect.groupBy_mem`, `Collect.groupBy_perm`, `Collect.groupBy_nonempty`, `Collect.mapToGroups_keys`, `Collect.mapToGroups_group`, `Collect.mapToGroups_perm`, `Collect.groupByKeyed_perm`, `Collect.groupByKeyed_group`, `Collect.groupBy_witness` |
| V20 | `CountBy` yields each key of `GroupBy`, in its order, with the length of its group, and the counts add up to the number of values. `ModeBy` yields exactly the keys whose group is the longest, in the order they first came, each once, and nothing for an empty source. All the keys are modes when they are all different | Lean + diff | `Collect.out_countBy`, `Collect.out_modeBy`, `Collect.countBy_counts`, `Collect.countBy_sum`, `Collect.countBy_keys`, `Collect.modeBy_mem_iff`, `Collect.modeBy_empty`, `Collect.modeBy_ne_nil`, `Collect.modeBy_nodup`, `Collect.modeBy_distinct`, `Collect.countBy_witness`, `Collect.modeBy_witness`, `Collect.mem_modeKeys`, `Collect.modeKeys_nil`, `Collect.modeKeys_ne_nil`, `Collect.modeKeys_sublist`, `Collect.le_mostOf`, `Collect.mostOf_mem` |
| V21 | `Eager` yields the values of the source, in order. `Ensure` returns the values as `U`, in order, if the source returns and every value is a `U`, and the error if there is a value that is not, even when the source goes on for ever after it. `MustEnsure` yields the `U`s before the first value that is not a `U`, and then panics. It ends as the source does when every value is a `U` | Lean + diff | `Collect.eager_final`, `Collect.eager_emitAll`, `Collect.eager_idempotent`, `Collect.ensure_err`, `Collect.ensure_returned`, `Collect.ensure_diverges`, `Collect.ensure_returns_iff`, `Collect.out_mustEnsure`, `Collect.fin_mustEnsure`, `Collect.mustEnsure_good`, `Collect.mustEnsure_bad`, `Collect.mustEnsure_yields_stopAt`, `Collect.mustEnsure_witness` |
| V22 | `Shuffle` yields a permutation of the source, for every shuffle: the same values, as many of each, and as many of them. A consumer that stops at the `j`th value sees `j + 1` of them. The keyed form shuffles pairs, so each key stays with its value | Lean + diff | `Collect.out_shuffle_perm`, `Collect.length_out_shuffle`, `Collect.shuffle_stopAt_perm`, `Collect.shuffle_perm_witness` |
| V23 | `RandomN(n)` returns the error if there are fewer than `n` values (`n` is 0 if it is negative), and otherwise `n` of them, a sublist of the source in its order, for every valid pick. `RandomN` of 0 or less is the empty collection | Lean + diff | `Collect.randomN_err`, `Collect.randomN_returned`, `Collect.randomN_values`, `Collect.randomN_nonpos`, `Collect.pickAt_sublist`, `Collect.pickAt_valid`, `Collect.length_pickAt`, `Collect.validPick_range` |
| V24 | Go's `rand.Shuffle` puts the values in some order of them, and `rand.Perm(len)[:n]` sorted is `n` different positions in increasing order. The model takes both as parameters (`IsShuffle`, `ValidPick`) and the theorems of V22 and V23 hold for every one that meets them | Hypothesis | `TestGoAgreesWithLeanGroups` runs each random method four times for each case and checks the values it yields: a sub-multiset of the source for `Shuffle`, an ordered subsequence for `RandomN`, as many as `n`. A control seeds a method that repeats a value, loses a key, or does not sort |
| V25 | Go's `Shuffle` makes every order possible and a new one on each read, and `RandomN` picks every set of positions as often as any other. The model's shuffle is one function, so two reads of it are the same, and no theorem can say they differ | Open | A statistical test of `rand`, which is not Lean's to say. The model does not claim it, and the test would not catch a `Shuffle` that never shuffles |
| V26 | Every run of `Remember` yields the source's values, the same `j + 1` of them against a consumer that stops at the `j`th, whatever was read before, and ends as the source ends | Lean + diff | `Collect.out_remRun`, `Collect.remember_yields_stopAt`, `Collect.remember_outcome_stopAt`, `Collect.yields_dropReads`, `Collect.reads_dropReads`, `Collect.dropReads_zero` |
| V27 | The two results of `Partition` are the values that `match` says yes to and no to, in the order of the source, for a source that returns, in every state. Together they are the source and have no value in common, and each is a sublist of it | Lean + diff | `Collect.out_partitionRun`, `Collect.partition_covers`, `Collect.partition_disjoint`, `Collect.partition_sublist` |
| V28 | A `match` or a source that panics: `Partition` keeps nothing and the next read starts again, and `Remember` keeps the panic and every read past the kept values panics the same way. The model has no panic inside a source | Hypothesis | `TestPartitionAfterPanic` and `TestRememberAfterPanic`, which are examples, not proofs |
| V53 | `Of` and `FromSlice` yield the slice, in order, and return. Against a consumer that stops at the `j`th value they yield the first `j + 1`, and they return against every consumer | Lean + diff | `Collect.fromSlice_out`, `Collect.fromSlice_fin`, `Collect.fromSlice_yields_stopAt`, `Collect.fromSlice_returns` |
| V54 | A run of `FromMap` yields exactly the pairs of the map, each once, in some order. The keys of a run are distinct, and two runs yield the same pairs as a bag. The differential test compares the pairs as a bag, since Go fixes no order | Lean + diff | `Collect.fromMap_out`, `Collect.fromMap_fin`, `Collect.fromMap_perm`, `Collect.fromMap_keys_nodup`, `Collect.fromMap_two_runs`, `Collect.fromMap_yields_stopAt` |
| V55 | `FromEntries` yields the pairs of its collection, in order, as a key and a value | Lean + diff | `Collect.fromEntries_out`, `Collect.fromEntries_fin` |
| V56 | `RangeStep` of an integer type, for every valid type (`int`, `int8` to `int64`, `uint`, `uint8` to `uint64`, `uintptr`), every `from`, `to` and step of the type, the least value of a signed type included: it yields `from`, `from + \|step\|`, ... up to `to`, `(to - from) / \|step\| + 1` values, counting down if `to < from`, and never wraps. A negative step is its absolute value. `Range` is a step of 1. A step of 0 panics when called, before the sequence is built | Lean + diff | `Collect.rangeSeq_run`, `Collect.rangeLoop_eq`, `Collect.rangeStop_count`, `Collect.rangeStops_up`, `Collect.rangeStops_down`, `Collect.rangeVal_zero`, `Collect.rangeVal_succ`, `Collect.rangeStop_zero`, `Collect.unfoldUntil_wf`, `Collect.unfoldUntil_tags`, `Collect.unfoldUntil_run`, `Collect.unfoldUntil_endless`, `Collect.rangeSeq_yields_stopAt`, `Collect.rangeSeq_neg`, `Collect.rangeStep_zero_panics`, `Collect.rangeStep_returns`, `Collect.range_eq_rangeStep`, `Collect.range_returns`, `Collect.IntTy.wrap_in`, `Collect.IntTy.wrap_above`, `Collect.IntTy.wrap_below`, `Collect.IntTy.wrap_cases`, `Collect.IntTy.step_in`, `Collect.IntTy.mag_step`, `Collect.int8_valid`, `Collect.int16_valid`, `Collect.int32_valid`, `Collect.int64_valid`, `Collect.int_valid`, `Collect.uint8_valid`, `Collect.uint16_valid`, `Collect.uint32_valid`, `Collect.uint64_valid` |
| V57 | `RangeStep` of a float, for `float32` and `float64`: a NaN in any argument gives no numbers, the first number is `from` whatever the step, and if the check first holds at the `k`th number the range yields the numbers before it and returns. A step of 0 panics when called. What the numbers are is P33's | Lean + diff | `Collect.floatSeq_nan`, `Collect.floatSeq_first`, `Collect.floatSeq_run`, `Collect.floatStep_zero`, `Collect.floatStep_returns` |
| V58 | `Times(n, f)` yields `f(1)`, ..., `f(n)` for an `n` of `int`, and nothing for `n < 1` | Lean + diff | `Collect.times_run`, `Collect.times_nonpos` |

## Laws and their counterexamples

| id | claim | status | theorems |
| --- | --- | --- | --- |
| L1 | Map fusion: two `Map`s are one, for every source and in every run, with no condition on the source | Lean + diff | `Collect.map_map`, `Collect.afterBreak_afterBreak` |
| L2 | Filter fusion: two `Filter`s are one that keeps what both keep, for every source. Two `Filter`s commute | Lean + diff | `Collect.filter_filter`, `Collect.filter_comm` |
| L3 | A `Filter` after a `Map` is a `Map` after a `Filter` of the composed predicate, for every source | Lean + diff | `Collect.filter_map` |
| L4 | `Take(n)` and `Skip(n)` split a collection for `n >= 0`: joined by `Concat` they yield its values and end as it does, for every source that stops. `Take` of `Take` is the smaller count, `Skip` of `Skip` the sum | Lean + diff | `Collect.take_skip_split`, `Collect.take_skip_split_nonneg`, `Collect.take_skip_concat`, `Collect.Wf.fin_takeNat`, `Collect.take_take`, `Collect.skip_skip`, `Collect.skip_take` |
| L5 | `Take` and `Filter` do not commute | Lean | `Collect.filter_take_not_comm` |
| L6 | `Skip(n)` of `Take(n + m)` and `Take(m)` of `Skip(n)` yield the same, and read differently at `m = 0`: the first reads `n` values of the source, the second none | Lean + diff | `Collect.skip_take_reads`, `Collect.skip_take_reads_general` |
| L7 | The guards are needed: `Take`'s `n == 0` return and its check after the yield, and `SkipWhile`'s latch | Lean | `Collect.take_zero_guard_needed`, `Collect.take_check_first_reads_past_n`, `Collect.skip_while_latch_needed` |
| L8 | `Chunk(n)` then flatten is the identity for `n > 0`, for a source that returns. For one that does not it yields a prefix: the chunk that was cut is lost | Lean + diff | `Collect.chunk_flatten`, `Collect.chunk_flatten_prefix`, `Collect.flatten_chunksOf`, `Collect.full_chunksOf_prefix`, `Collect.chunk_flatten_drops_partial` |
| L9 | `Chunk` of a size under 1 panics when it is called, before any read, whatever the source. The check is a decision of the contract: without it a size of 0 acts as 1, and the law holds just the same | Lean + diff | `Collect.chunk_nonpositive_panics`, `Collect.chunk_positive_returns`, `Collect.chunk_unguarded_zero` |
| L10 | `ChunkWhile`, `ChunkBy`, `Split` and `SplitIn` then flatten are the identity as well, for a source that returns | Lean + diff | `Collect.chunkWhile_flatten`, `Collect.chunkWhile_flatten_prefix`, `Collect.chunkBy_flatten`, `Collect.splitIn_flatten`, `Collect.split_flatten`, `Collect.splitFrom_flatten`, `Collect.flatten_chunksOf_any` |
| L11 | `Chunk(n)` then flatten reads more than the collection does for a consumer that stops: the first value comes after the first `n` | Lean | `Collect.chunk_flatten_reads_ahead` |
| L67 | `Reject` fuses as `Filter` does: two `Reject`s are one that drops what either drops. `Map` and `Filter` do not commute: a `Filter` of the plain predicate before a `Map` keeps other values than after it | Lean + diff | `Collect.reject_eq`, `Collect.reject_reject`, `Collect.map_filter_not_comm` |
| L68 | The split fails for a negative `n`: `Take(-n)` yields the last `n` values and `Skip(-n)` skips none, so the two yield the last `n` and then all of them. For every source that stops, `Take(n)` then `Skip(n)` yield the collection's values if and only if `n >= 0` or the collection yields nothing | Lean + diff | `Collect.out_skip_neg`, `Collect.take_skip_split_iff`, `Collect.take_skip_concat_iff`, `Collect.take_skip_split_neg` |
| L69 | `Chunk(n)` then flatten, exactly: it yields the collection's values if and only if `n > 0` and the source returns or `n` divides the count of values it yielded before it was cut. A cut source gives the first `len / n * n` of them. `Chunk(0)` has no collection to flatten, which is the counterexample to the plain law | Lean + diff | `Collect.chunk_flatten_out`, `Collect.chunk_flatten_iff`, `Collect.chunk_flatten_zero`, `Collect.chunk_flatten_cut_witness`, `Collect.flatten_full_chunksOf` |
| L70 | A chain of the methods that yield a pair as they read it (`Filter`, `Reject`, `Take`, `Skip`, `TakeWhile`, `TakeUntil`, `SkipWhile`, `SkipUntil`, `Reverse`, `SortBy`, `SortByDesc`, `UniqueBy`, `Multiply` and `Slice`) yields only pairs of its source. A chain with a `Map` that keeps the key yields only keys of its source, whatever the values. `Concat` yields pairs of its sources, `Union` and `Replace` keys of the collection and of `other` | Lean + diff | `Collect.Op.keepsPair_mem`, `Collect.chain_keepsPair`, `Collect.Op.keepsKey_key`, `Collect.chain_keepsKey`, `Collect.concat_keepsPair`, `Collect.union_keys`, `Collect.replace_keys` |
| L71 | `Keys()` and `Values()` only look at the pairs: they yield each pair's key or value at the place the pair came, and end as the collection does. `Keyed` then `Values` is the collection, `KeyBy` then `Keys` is `Map` of the key function, and `KeyBy` then `Values` is the collection, as processes | Lean + diff | `Collect.keys_events`, `Collect.values_events`, `Collect.keys_fin`, `Collect.values_fin`, `Collect.values_keyed_eq`, `Collect.keys_keyBy`, `Collect.values_keyBy_eq` |
| L72 | The keyed methods fuse as the plain ones do: `MapKV` of `MapKV` and `FilterKV` of `FilterKV` are one, and a `FilterKV` after a `MapKV` is a `MapKV` after a `FilterKV` of the composed predicate. A method that looks at positions only is natural in `Keys()` and `Values()`: the keys of `Take(n)` are `Take(n)` of the keys, and so for `Skip` and `Reverse` | Lean + diff | `Collect.keys_mapKV`, `Collect.mapKV_mapKV`, `Collect.filterKV_filterKV`, `Collect.filterKV_mapKV`, `Collect.out_map_take`, `Collect.out_map_skip`, `Collect.out_map_reverse`, `Collect.keys_take`, `Collect.values_take`, `Collect.keys_skip`, `Collect.values_skip`, `Collect.keys_reverse` |
| L73 | Where keys are not kept: `Values()` then `Keyed` numbers the values again, `Union` yields a key that the collection did not have, and `Multiply` repeats a key with its value | Lean | `Collect.keyed_values_not_id`, `Collect.union_new_key`, `Collect.multiply_repeats_key` |
| L12 | `Reverse` is an involution on a source that returns. It is not on one that does not: the reverse of the reverse yields nothing | Lean + diff | `Collect.reverse_reverse`, `Collect.reverse_involution_needs_finite` |
| L13 | `SortByDesc` is not `Reverse` of `SortBy`: equal keys keep their order in each, so a tie comes out the other way round | Lean | `Collect.sortByDesc_not_reverse_sortBy` |
| L14 | `UniqueBy` is idempotent, and is not the dropping of a value equal to the one before | Lean + diff | `Collect.uniqueBy_idem`, `Collect.unique_not_adjacent`, `Collect.dedupGo_of_nodup`, `Collect.stableSort_idem` |
| L15 | `Concat` is associative, as a process: `a.Concat(b).Concat(c)` and `a.Concat(b.Concat(c))` read and yield the same in every run, for sources that stop | Lean + diff | `Collect.cat_assoc`, `Collect.concat_assoc`, `Collect.concat_flatten` |
| L16 | The empty collection is the identity of `Concat`, on either side, as a process | Lean + diff | `Collect.concat_empty_left`, `Collect.concat_empty_right`, `Collect.cat_done_right`, `Collect.concat_single` |
| L17 | `Concat` and `CrossJoin` are not commutative: the values come in the order of the sources, and the reads too | Lean | `Collect.concat_not_comm`, `Collect.crossJoin_not_comm` |
| L18 | `Union` with an empty `other` and `Replace` with one are the collection itself, as processes. They are not commutative: for a shared key the collection's value stays, and `Replace` is not `Union` | Lean + diff | `Collect.union_empty_other`, `Collect.replace_empty_other`, `Collect.keyedLoop_empty`, `Collect.union_not_comm`, `Collect.union_ne_replace` |
| L19 | The length of `Zip` is the MAX of the lengths, as `zip2.go` pads the shorter side with zero values, and not the min. "The length is the min" is false, and is kept as a counterexample | Lean + diff | `Collect.length_out_zip`, `Collect.zip_length_not_min` |
| L20 | `Diff` and `Intersect` split the collection: their values together are the collection's, as a permutation, for each of the pairs of methods | Lean + diff | `Collect.diffBy_intersectBy_perm`, `Collect.diffFunc_intersectFunc_perm`, `Collect.diffKeys_intersectKeys_perm`, `Collect.diffAssocBy_intersectAssocBy_perm`, `Collect.filter_perm_of_not` |
| L21 | The collection against itself: `DiffBy` yields nothing and `IntersectBy` yields all of it. Doing either twice with the same `other` changes nothing after the first | Lean + diff | `Collect.diffBy_self`, `Collect.intersectBy_self`, `Collect.diffBy_idem`, `Collect.intersectBy_idem` |
| L22 | `Diff` is not commutative: `DiffBy` of `[1, 2]` and `[2, 3]` is not that of `[2, 3]` and `[1, 2]` | Lean | `Collect.diffBy_not_comm` |
| L23 | `DiffKeys` yields less than `DiffAssocBy`, and `IntersectAssocBy` yields less than `IntersectKeys`: comparing the value too drops fewer from `Diff` and more from `Intersect`. They differ for a shared key with another value, which is the counterexample to taking the one for the other | Lean + diff | `Collect.diffKeys_sublist_diffAssocBy`, `Collect.intersectAssocBy_sublist_intersectKeys`, `Collect.diffKeys_ne_diffAssocBy`, `Collect.find_none_of_not_mem`, `Collect.filter_sublist_of_imp` |
| L24 | The set operations are kept as one `Filter` with a set, and the sets are lists: `lookupKey` of the first loop is the last pair of its key, and the membership of a key is the membership in the keys of the values. The counterexample to the first value counting is `diffAssocBy_last_wins` | Lean + diff | `Collect.diffAssocBy_last_wins`, `Collect.intersectAssocBy_last_wins`, `Collect.lookupKey_assoc` |
| L25 | `MapToGroups` of a function that returns the value itself with its key is `GroupBy`, as processes, and `CountBy` is `GroupBy` and then the length of each group: the same reads and the same yields for every consumer. `TestGoAgreesWithLeanGroups` compares each of the methods with the model, and does not run the two sides of the law against each other | Lean | `Collect.mapToGroups_pair`, `Collect.countBy_eq_map_groupBy`, `Collect.map_readAllThen`, `Collect.map_emitAll`, `Collect.groupBy_keys_eq_uniqueBy` |
| L26 | `GroupBy` is not `ChunkBy`: a key that comes back is one group for `GroupBy` and a run of its own for `ChunkBy` | Lean | `Collect.groupBy_not_chunkBy` |
| L27 | `GroupBy` and then `FlatMap` of the identity is a permutation of the source, and is not the source: `[1, 2, 1]` gives `[1, 1, 2]`. It is the source when all the keys are different, and when all are the same | Lean | `Collect.groupBy_perm`, `Collect.groupBy_flatten_not_id`, `Collect.groupBy_distinct`, `Collect.groupBy_const`, `Collect.groupsOf_distinct`, `Collect.groupsOf_const`, `Collect.groupAdd_new` |
| L28 | `ModeBy` yields keys of `CountBy`, in its order, and the ones with the largest count | Lean | `Collect.modeBy_sublist_countBy`, `Collect.modeBy_mem_iff` |
| L29 | `Eager` is not lazy, and a second `Eager` changes nothing: `Eager(c).Take(1)` reads all of a source that `Take(1)` reads one of. `Ensure` is not lazy where `MustEnsure` is: of `[1, "x"]`, `MustEnsure[int]().Take(1)` yields 1 and `Ensure[int]()` returns the error | Lean | `Collect.take_reads_less_than_eager`, `Collect.eager_take_witness`, `Collect.eager_idempotent`, `Collect.eager_emitAll`, `Collect.mustEnsure_lazy_ensure_not` |
| L30 | `Shuffle` of nothing or of one value is that, for every shuffle, and `Shuffle` with the reversing order is `Reverse` | Lean | `Collect.shuffle_small`, `Collect.shuffle_reverse`, `Collect.isShuffle_reverse`, `Collect.isShuffle_id` |
| L31 | `Remember` of `Remember` is `Remember`: the outer collection pulls the inner once, and the inner's run is the source's | Lean | `Collect.remRun_remRun` |
| L32 | `Remember` is not `Eager`: `Eager(c).Take(1)` has read all three values when it is called, and `Remember(c).Take(1)` has read one when it is run | Lean | `Collect.remember_not_eager`, `Collect.remember_call_reads_nothing` |
| L33 | A collection that kept nothing would read the source again on each run, so what `Remember` keeps is needed | Lean | `Collect.remember_keeps` |
| L34 | The first result of `Partition` is `Filter(match)` in values, and the second `Reject(match)`, for a source that returns | Lean + diff | `Collect.partition_values_filter` |
| L35 | And not in reads: a session that reads both results of `Partition` reads the source once, and one that reads `Filter(match)` and `Reject(match)` reads it twice, so the plain claim that they are the same is false | Lean | `Collect.partition_reads_less_than_filters` |
| L36 | The split must end only when the source returned: a split marked as ended before the read would keep what a cut source had given, and yield it on the next read as if it were all | Lean | `Collect.partition_ends_after_read_needed` |
| L61 | `Of` copies and `FromSlice` does not: `Of` yields the slice as it was when called at every run, and `FromSlice` the slice as it is when the run starts. They agree at the first run, so the plain claim that `Of(s...)` and `FromSlice(s)` are the same collection is false for a slice that changes, with a witness | Lean + diff | `Collect.ofAt_stable`, `Collect.fromSliceAt_sees`, `Collect.fromSlice_of_first`, `Collect.fromSlice_not_of`, `Collect.fromSlice_not_of_witness` |
| L62 | `FromEntries` is the identity on a collection of pairs that stops, as a process: `FromEntries(k.Entries())` reads the same pairs as `k`, the half of it that does not need `Entries` | Lean | `Collect.fromEntries_eq_self`, `Collect.fromEntries_ofList` |
| L63 | Each clause of the guard of `RangeStep` is needed: without the wrap check `RangeStep[int8](126, 127, 2)` goes round the type for ever, and the loop with it yields 126. Without the check against `to`, `RangeStep[int8](0, 5, 2)` yields 64 numbers, and with it 0, 2, 4. A negative step that was not made positive stops `RangeStep(0, 10, -2)` at once. A step of 0 would not loop for ever: its panic is the contract's | Lean | `Collect.rangeLoopNoWrap_goes_round`, `Collect.rangeSeq_int8_wrap_stops`, `Collect.rangeLoopNoTo_passes_to`, `Collect.rangeLoop_no_abs_needed`, `Collect.rangeLoop_zero_step` |
| L64 | The edges of the types are instances of V56: `Range(math.MaxInt - 1, math.MaxInt)` ends at `math.MaxInt`, `RangeStep(math.MinInt + 1, math.MinInt, -1)` ends at the least value, a step of `math.MinInt` adds 2^63, and an unsigned range counts down and up without wrapping at 0 or at the greatest value | Lean | `Collect.range_maxInt_ends`, `Collect.range_minInt_ends`, `Collect.rangeStep_minInt_step`, `Collect.rangeStep_unsigned_edges` |
| L65 | `Times` needs its `Take`: without it `Times(0, f)` would call `f(1)` and `f(0)`, and `Times(-1, f)` would call `f(1)`, `f(0)` and `f(-1)`, as the range counts down | Lean | `Collect.times_take_needed` |
| L66 | The order of `FromMap` is not fixed: two orders of the same pairs are two runs with the same pairs as a bag and different first values, so a consumer that depends on the order, as `First` does, is not a function of the map | Lean | `Collect.fromMap_order_not_fixed` |

## Coverage

Every exported function and method of the package has a row, and `proof/coverage.sh`, which `proof/verify.sh` runs, fails when one does not, or when a row names a claim that is not in a table above. `Open` means no theorem covers it yet. `C` is `Collection`, `K` is `KeyedCollection`, and `fn` is a package function.

| method | on | slice | claims |
| --- | --- | --- | --- |
| `Map` | C K | one-to-one and filtering | P1 P2 R1 R2 V1 L1 L3 L67 L70 L72 |
| `MapWithKeys` | C K | one-to-one and filtering | P1 R1 V3 |
| `KeyBy` | C K | one-to-one and filtering | P1 R1 V3 L70 L71 |
| `Keys` | K | one-to-one and filtering | P1 R1 V3 L70 L71 L72 |
| `Values` | K | one-to-one and filtering | P1 R1 V3 L70 L71 L72 |
| `Keyed` | C | one-to-one and filtering | P1 R1 V1 V3 L71 L73 |
| `Filter` | C K | one-to-one and filtering | P1 P2 R1 R3 V1 L2 L3 L5 L67 L70 L72 |
| `Reject` | C K | one-to-one and filtering | P1 R1 R3 V1 L67 L70 |
| `Take` | C K | one-to-one and filtering | P1 R1 R4 R5 R6 R8 R9 V1 L4 L5 L6 L7 L68 L70 L72 |
| `Skip` | C K | one-to-one and filtering | P1 R1 R3 V1 L4 L6 L68 L70 L72 |
| `TakeWhile` | C K | one-to-one and filtering | P1 R1 R7 V1 L70 |
| `TakeUntil` | C K | one-to-one and filtering | P1 R1 R7 V1 L70 |
| `SkipWhile` | C K | one-to-one and filtering | P1 R1 R3 V1 L7 L70 |
| `SkipUntil` | C K | one-to-one and filtering | P1 R1 R3 V1 L70 |
| `Chunk` | C K | buffering | P7 R12 V8 L8 L9 L11 L69 |
| `ChunkWhile` | C K | buffering | P7 R13 V8 L10 |
| `ChunkBy` | C K | buffering | P7 R13 V8 L10 |
| `Split` | C K | buffering | P7 R10 V8 L10 |
| `SplitIn` | C K | buffering | P7 R10 V8 L10 |
| `Reverse` | C K | buffering | P7 P8 R1 R10 R11 V4 L12 L70 L72 |
| `SortBy` | C K | buffering | P7 P8 R1 R10 R11 V5 L14 L70 |
| `SortByDesc` | C K | buffering | P7 P8 R1 R10 R11 V5 L13 L70 |
| `SortFunc` | C K | buffering | P7 R10 R11 V5 |
| `SortKeysBy` | K | buffering | P7 R10 R11 V5 |
| `SortKeysByDesc` | K | buffering | P7 R10 R11 V5 |
| `SortKeysFunc` | K | buffering | P7 R10 R11 V5 |
| `UniqueBy` | C K | buffering | P7 P8 R1 R14 V6 L14 L70 |
| `Multiply` | C K | buffering | P7 P8 R1 R14 V7 L70 L73 |
| `Pad` | C | buffering | P7 P8 R1 R10 V7 |
| `Slice` | C K | buffering | P7 P8 R1 R10 V7 L70 |
| `Concat` | C K | several sources | P9 R15 V9 L15 L16 L17 L68 L70 |
| `Zip2` | C | several sources | P9 P11 R20 V14 L19 |
| `Zip3` | C | several sources | P9 P11 R20 V14 L19 |
| `Zip4` | C | several sources | P9 P11 R20 V14 L19 |
| `Zip5` | C | several sources | P9 P11 R20 V14 L19 |
| `CrossJoin` | C | several sources | P9 R16 R17 V10 L17 |
| `Union` | K | several sources | P9 R16 V11 L18 L70 L73 |
| `Replace` | K | several sources | P9 R16 V11 L18 L70 |
| `Combine` | fn | several sources | P9 R18 V12 |
| `MustCombine` | fn | several sources | P10 R19 V13 |
| `DiffAssocBy` | K | sets | P12 P13 R21 V17 L20 L23 L24 |
| `DiffBy` | C K | sets | P12 P13 R21 R22 V15 V16 L20 L21 L22 |
| `DiffFunc` | C K | sets | P12 P13 R21 R22 R24 V15 V16 V18 L20 |
| `DiffKeys` | K | sets | P12 P13 R21 V16 L20 L23 |
| `IntersectAssocBy` | K | sets | P12 P13 R21 V17 L20 L23 L24 |
| `IntersectBy` | C K | sets | P12 P13 R21 R22 R23 V15 V16 L20 L21 |
| `IntersectFunc` | C K | sets | P12 P13 R21 R22 V15 V16 L20 |
| `IntersectKeys` | K | sets | P12 P13 R21 V16 L20 L23 |
| `CountBy` | C K | groups | P14 R25 R26 V20 L25 |
| `DuplicatesBy` | C K | groups | Open |
| `GroupBy` | C K | groups | P14 R25 R26 V19 L25 L26 L27 |
| `MapToGroups` | C K | groups | P14 R25 R26 V19 L25 |
| `ModeBy` | C K | groups | P14 R25 R26 V20 L28 |
| `Nth` | C K | groups | Open |
| `Shuffle` | C K | groups | P14 R25 R26 V22 V24 V25 L30 |
| `Sliding` | C K | groups | Open |
| `Eager` | C K | state | P16 R27 V21 L29 |
| `Ensure` | C K | state | P16 R28 V21 L29 |
| `Partition` | C K | state | P18 P19 R31 R34 R35 R36 V27 V28 L34 L35 L36 |
| `RandomN` | C K | state | P16 R30 V23 V24 V25 |
| `Remember` | C K | state | P17 P19 R31 R32 R33 V26 V28 L31 L32 L33 |
| `Entries` | C K | wrappers | Open |
| `Except` | K | wrappers | Open |
| `FlatMap` | C K | wrappers | Open |
| `FlipBy` | K | wrappers | Open |
| `ForPage` | C K | wrappers | Open |
| `MustEnsure` | C K | wrappers | P15 R26 R29 V21 L29 |
| `Only` | K | wrappers | Open |
| `Pipe` | C K | wrappers | Open |
| `PipeThrough` | C K | wrappers | Open |
| `TapEach` | C K | wrappers | Open |
| `Unless` | C K | wrappers | Open |
| `When` | C K | wrappers | Open |
| `WhereBetweenBy` | C K | wrappers | Open |
| `WhereInBy` | C K | wrappers | Open |
| `WhereInstanceOf` | C K | wrappers | Open |
| `WhereNotBetweenBy` | C K | wrappers | Open |
| `WhereNotInBy` | C K | wrappers | Open |
| `After` | C K | terminals | Open |
| `All` | C | terminals | Open |
| `AvgBy` | C K | terminals | Open |
| `Before` | C K | terminals | Open |
| `Contains` | C K | terminals | Open |
| `Count` | C K | terminals | Open |
| `DoesntContain` | C K | terminals | Open |
| `Each` | C K | terminals | Open |
| `Every` | C K | terminals | Open |
| `First` | C K | terminals | Open |
| `FirstWhere` | C K | terminals | Open |
| `Get` | K | terminals | Open |
| `Has` | K | terminals | Open |
| `HasAny` | K | terminals | Open |
| `HasMany` | C K | terminals | Open |
| `HasSole` | C K | terminals | Open |
| `ImplodeBy` | C K | terminals | Open |
| `IsEmpty` | C K | terminals | Open |
| `IsNotEmpty` | C K | terminals | Open |
| `JoinBy` | C K | terminals | Open |
| `JoinFinalBy` | C K | terminals | Open |
| `Last` | C K | terminals | Open |
| `MarshalJSONTo` | C K | terminals | Open |
| `MaxBy` | C K | terminals | Open |
| `MedianBy` | C K | terminals | Open |
| `MinBy` | C K | terminals | Open |
| `MustFirst` | C K | terminals | Open |
| `MustGet` | K | terminals | Open |
| `MustLast` | C K | terminals | Open |
| `MustSole` | C K | terminals | Open |
| `Percentage` | C K | terminals | Open |
| `Random` | C K | terminals | Open |
| `Reduce` | C K | terminals | Open |
| `Search` | C K | terminals | Open |
| `Sole` | C K | terminals | Open |
| `SumBy` | C K | terminals | Open |
| `ToMap` | K | terminals | Open |
| `FromEntries` | fn | sources | P31 R57 R58 V55 L62 |
| `FromMap` | fn | sources | P31 P33 R57 V54 L66 |
| `FromSeq` | fn | sources | P6 P32 R57 |
| `FromSeq2` | fn | sources | P6 P32 R57 |
| `FromSlice` | fn | sources | P31 P33 R57 R59 V53 L61 |
| `Of` | fn | sources | P31 R57 R59 V53 L61 |
| `Range` | fn | sources | P31 P33 R57 V56 V57 L63 L64 |
| `RangeStep` | fn | sources | P31 P33 R57 V56 V57 L63 L64 |
| `Seq` | C K | sources | P32 R57 |
| `Times` | fn | sources | P31 R57 R60 V58 L65 |
| `E` | fn | sources | n/a: a constructor of a pair or a tuple, with no behaviour |
| `T2` | fn | sources | n/a: a constructor of a pair or a tuple, with no behaviour |
| `T3` | fn | sources | n/a: a constructor of a pair or a tuple, with no behaviour |
| `T4` | fn | sources | n/a: a constructor of a pair or a tuple, with no behaviour |
| `T5` | fn | sources | n/a: a constructor of a pair or a tuple, with no behaviour |
| `Identity` | fn | sources | n/a: a pure function that a method is given |
| `Key` | fn | sources | n/a: a pure function that a method is given |
| `Value` | fn | sources | n/a: a pure function that a method is given |
