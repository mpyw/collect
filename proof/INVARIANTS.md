# Invariants

This file lists the claims that collect makes about its lazy methods and how each is checked.
It covers the one-to-one and filtering methods: `Map`, `MapWithKeys`, `KeyBy`, `Keyed`, `Keys`, `Values`, `Filter`, `Reject`, `Take`, `Skip`, `TakeWhile`, `TakeUntil`, `SkipWhile` and `SkipUntil`, on `Collection` and `KeyedCollection`.
Buffering methods (`Chunk`, `Sort`) and multi-source methods (`Zip`, `Concat`) come later, as the roadmap in [#12](https://github.com/mpyw/collect/issues/12) says.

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

## Values

| id | claim | status | theorems |
| --- | --- | --- | --- |
| V1 | Each method yields what its list function does: `List.map`, `List.filter`, `List.take`, `List.drop`, `List.takeWhile`, `List.dropWhile`, and the last `n` for a negative `Take` | Lean + diff | `Collect.out_map`, `Collect.out_filter`, `Collect.out_reject`, `Collect.out_takeUntil`, `Collect.out_takeWhile`, `Collect.out_skipWhile`, `Collect.out_skipUntil`, `Collect.out_skip`, `Collect.out_take_nonneg`, `Collect.out_take_neg`, `Collect.out_keyed` |
| V2 | A consumer that stops at the `j`th value sees the first `j + 1` of what a consumer that takes everything sees, and the run returns | Lean + diff | `Collect.Wf.yields_stopAt`, `Collect.Wf.outcome_stopAt`, `Collect.chain_stopAt`, `Collect.Wf.run_eq` |
| V3 | Keyed methods keep their keys | Lean + diff | `Collect.mapKV_keys`, `Collect.filterKV_out`, `Collect.values_keyed`, `Collect.keys_keyed`, `Collect.keyBy_out` |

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
| L8 | `Chunk(n)` then flatten is the identity for `n > 0` | Open | Needs the buffering group |
