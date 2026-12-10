# Invariants

This file lists the claims that collect makes about its lazy methods and how each is checked.
It covers the one-to-one and filtering methods: `Map`, `MapWithKeys`, `KeyBy`, `Keyed`, `Keys`, `Values`, `Filter`, `Reject`, `Take`, `Skip`, `TakeWhile`, `TakeUntil`, `SkipWhile` and `SkipUntil`, on `Collection` and `KeyedCollection`.
It covers the buffering methods too, which read ahead or hold values: `Chunk`, `ChunkWhile`, `ChunkBy`, `Split`, `SplitIn`, `Reverse`, `SortBy`, `SortByDesc`, `SortFunc`, `SortKeysBy`, `SortKeysByDesc`, `SortKeysFunc`, `UniqueBy`, `Multiply`, `Pad` and `Slice`.
`SortFunc` and the `SortKeys` methods are proved, and the differential test reaches them through `SortBy`, which calls `SortFunc`, but not on their own.
It covers the methods of several sources too: `Concat`, `Zip2` to `Zip5`, `CrossJoin`, `Union`, `Replace`, `Combine` and `MustCombine`, on `Collection` and `KeyedCollection`. A read there says which source it is (`r<t>` in the model's output), so the order in which the sources are read is a claim.
`Union` and `Replace` take integer keys, so a float NaN key, which Go's map never finds, is out of the model, as for `UniqueBy`.
The set operations (`DiffBy`, `DiffFunc`, `DiffKeys`, `DiffAssocBy` and the `Intersect` family), and the methods that remain, come later, as the roadmap in [#12](https://github.com/mpyw/collect/issues/12) says.

## Status key

| Status | Meaning |
| --- | --- |
| Lean | A theorem in `proof/Collect` states it, over a model that is a port of the Go loops. |
| Lean + diff | A theorem states it, and `TestGoAgreesWithLean` (build tag `leanmodel`) compares the model with the Go methods on generated chains, run by `proof/Main.lean`. |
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

## Laws and their counterexamples

| id | claim | status | theorems |
| --- | --- | --- | --- |
| L1 | Map fusion: two `Map`s are one, in every run | Lean | `Collect.map_map` |
| L2 | Filter fusion: two `Filter`s are one | Lean | `Collect.filter_filter` |
| L3 | A `Filter` after a `Map` is a `Map` after a `Filter` of the composed predicate | Lean | `Collect.filter_map` |
| L4 | `Take(n)` and `Skip(n)` split a collection | Lean | `Collect.take_skip_split`, `Collect.take_take`, `Collect.skip_skip`, `Collect.skip_take` |
| L5 | `Take` and `Filter` do not commute | Lean | `Collect.filter_take_not_comm` |
| L6 | `Skip(n)` of `Take(n + m)` and `Take(m)` of `Skip(n)` yield the same, and read differently at `m = 0` | Lean | `Collect.skip_take_reads` |
| L7 | The guards are needed: `Take`'s `n == 0` return and its check after the yield, and `SkipWhile`'s latch | Lean | `Collect.take_zero_guard_needed`, `Collect.take_check_first_reads_past_n`, `Collect.skip_while_latch_needed` |
| L8 | `Chunk(n)` then flatten is the identity for `n > 0`, for a source that returns. For one that does not it yields a prefix: the chunk that was cut is lost | Lean + diff | `Collect.chunk_flatten`, `Collect.chunk_flatten_prefix`, `Collect.flatten_chunksOf`, `Collect.full_chunksOf_prefix`, `Collect.chunk_flatten_drops_partial` |
| L9 | `Chunk` of a size under 1 panics when it is called, before any read, whatever the source. The check is a decision of the contract: without it a size of 0 acts as 1, and the law holds just the same | Lean + diff | `Collect.chunk_nonpositive_panics`, `Collect.chunk_positive_returns`, `Collect.chunk_unguarded_zero` |
| L10 | `ChunkWhile`, `ChunkBy`, `Split` and `SplitIn` then flatten are the identity as well, for a source that returns | Lean + diff | `Collect.chunkWhile_flatten`, `Collect.chunkWhile_flatten_prefix`, `Collect.chunkBy_flatten`, `Collect.splitIn_flatten`, `Collect.split_flatten`, `Collect.splitFrom_flatten`, `Collect.flatten_chunksOf_any` |
| L11 | `Chunk(n)` then flatten reads more than the collection does for a consumer that stops: the first value comes after the first `n` | Lean | `Collect.chunk_flatten_reads_ahead` |
| L12 | `Reverse` is an involution on a source that returns. It is not on one that does not: the reverse of the reverse yields nothing | Lean + diff | `Collect.reverse_reverse`, `Collect.reverse_involution_needs_finite` |
| L13 | `SortByDesc` is not `Reverse` of `SortBy`: equal keys keep their order in each, so a tie comes out the other way round | Lean | `Collect.sortByDesc_not_reverse_sortBy` |
| L14 | `UniqueBy` is idempotent, and is not the dropping of a value equal to the one before | Lean + diff | `Collect.uniqueBy_idem`, `Collect.unique_not_adjacent`, `Collect.dedupGo_of_nodup`, `Collect.stableSort_idem` |
| L15 | `Concat` is associative, as a process: `a.Concat(b).Concat(c)` and `a.Concat(b.Concat(c))` read and yield the same in every run, for sources that stop | Lean + diff | `Collect.cat_assoc`, `Collect.concat_assoc`, `Collect.concat_flatten` |
| L16 | The empty collection is the identity of `Concat`, on either side, as a process | Lean + diff | `Collect.concat_empty_left`, `Collect.concat_empty_right`, `Collect.cat_done_right`, `Collect.concat_single` |
| L17 | `Concat` and `CrossJoin` are not commutative: the values come in the order of the sources, and the reads too | Lean | `Collect.concat_not_comm`, `Collect.crossJoin_not_comm` |
| L18 | `Union` with an empty `other` and `Replace` with one are the collection itself, as processes. They are not commutative: for a shared key the collection's value stays, and `Replace` is not `Union` | Lean + diff | `Collect.union_empty_other`, `Collect.replace_empty_other`, `Collect.keyedLoop_empty`, `Collect.union_not_comm`, `Collect.union_ne_replace` |
| L19 | The length of `Zip` is the MAX of the lengths, as `zip2.go` pads the shorter side with zero values, and not the min. "The length is the min" is false, and is kept as a counterexample | Lean + diff | `Collect.length_out_zip`, `Collect.zip_length_not_min` |
