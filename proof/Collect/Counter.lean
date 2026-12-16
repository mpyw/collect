import Collect.Chain

/-!
# Counterexamples

Each guard in the Go code, and each law that is not true as first stated,
with the run that shows it. A theorem that holds without its guard, or a
law with no counterexample, would not say what the guard is for.
-/

namespace Collect

open Proc

/-! ## The guards of `Take` -/

/-- `Take(0)` without the `n == 0` return of `take.go:22-24`: the loop
returns after the `i`th value is yielded, and `i == 0` is never true, so it
takes every value. -/
theorem take_zero_guard_needed :
    (takeLoop 0 (ofList 0 [1, 2, 3])).out = [1, 2, 3] ∧ (takeNat 0 (ofList 0 [1, 2, 3])).out = [] := by
  decide

/-- `Take` as `if i == n { return }` before the yield, which reads one value
more than it yields. This is why `take.go:30-32` checks after the yield. -/
def takeCheckFirst (n : Nat) (c : Proc α) : Proc α :=
  forRange (fun i v => if i = n then .brk else Ctl.yieldThen v (i + 1)) (fun _ => .done) c 0

theorem take_check_first_reads_past_n :
    (takeCheckFirst 3 (endless 0 id 10)).nreads = 4 ∧ (takeNat 3 (endless 0 id 10)).nreads = 3 := by
  decide

/-- A loop that ignores the answer of `yield`, as `for v := range c.Seq() {
yield(f(v)) }` does: its consumer is called after it said stop, which is
Go's panic. This is what `Stops` rules out, and `Protocol` shows every
method of the slice is not this. -/
def mapIgnoringStop (f : α → β) (c : Proc α) : Proc β :=
  forRange (fun _ v => Ctl.emit (f v) (fun _ => .cont ())) (fun _ => .done) c ()

theorem ignoring_stop_panics :
    ((mapIgnoringStop id (ofList 0 [1, 2, 3])).trace (stopAt 0)).2 = .panicked := by
  decide

theorem ignoring_stop_not_stops : ¬ Stops (mapIgnoringStop id (ofList 0 [1, 2, 3])) := by
  intro h
  exact (h (stopAt 0)).1 ignoring_stop_panics

/-! ## The latch of `SkipWhile` -/

/-- `SkipWhile` that asks `match` of every value, and not of the values
before the first that fails it: it skips later matches too. This is why
`skip_while.go:9` keeps `skipping` and only asks while it holds. -/
def skipWhileNoLatch (m : α → Bool) (c : Proc α) : Proc α :=
  forRange (fun _ v => if !m v then Ctl.yieldThen v () else .cont ()) (fun _ => .done) c ()

theorem skip_while_latch_needed :
    (skipWhile (· < 3) (ofList 0 [1, 5, 1])).out = [5, 1] ∧
      (skipWhileNoLatch (· < 3) (ofList 0 [1, 5, 1])).out = [5] := by
  decide

/-! ## Laws that are not true as first stated -/

/-- `Take` and `Filter` don't commute. -/
theorem filter_take_not_comm :
    (filter (fun v => v % 2 == 0) (takeNat 2 (ofList 0 [1, 2, 3, 4]))).out = [2] ∧
      (takeNat 2 (filter (fun v => v % 2 == 0) (ofList 0 [1, 2, 3, 4]))).out = [2, 4] := by
  decide

/-- `Take(n)` reads at most `n` values of a source that reads once for each
value, `take_reads_le`. Behind a `Filter` it reads on until it has `n`
values, so the bound does not hold of every collection. -/
theorem take_reads_past_filter :
    (takeNat 1 (filter (fun v => v > 5) (ofList 0 [1, 2, 3, 10]))).nreads = 4 := by
  decide

/-- `Skip(n)` of `Take(n + m)` is `Take(m)` of `Skip(n)`, in what they
yield, `skip_take`. In what they read it fails at `m = 0`: `Take(0)` returns
before it reads, and the other side has read `n` values by then. -/
theorem skip_take_reads :
    (skip 2 (takeNat (2 + 0) (ofList 0 [1, 2, 3, 4]))).out = (takeNat 0 (skip 2 (ofList 0 [1, 2, 3, 4]))).out ∧
    (skip 2 (takeNat (2 + 0) (ofList 0 [1, 2, 3, 4]))).nreads = 2 ∧
    (takeNat 0 (skip 2 (ofList 0 [1, 2, 3, 4]))).nreads = 0 := by
  decide

/-- `Take` of a negative count reads every value, and yields only after
the source returned: against a consumer that stops at the first value, it
has read all of them. -/
theorem take_last_reads_all :
    reads ((take (-2) (ofList 0 [1, 2, 3, 4, 5])).trace (stopAt 0)).1 = 5 := by
  decide

theorem take_last_values :
    (take (-2) (ofList 0 [1, 2, 3, 4, 5])).out = [4, 5] ∧
      (take (-9223372036854775808) (ofList 0 [1, 2])).out = [1, 2] := by
  decide

/-! ## The buffering methods -/

/-- `Chunk` of a size under 1 panics when it is called, before it reads
anything (`chunk.go:13`, `chunkCheckSize`): it returns no collection, so no
flatten of it is the identity or anything else. The law has `n > 0` as a
condition of the call. -/
theorem chunk_nonpositive_panics (c : Proc Nat) :
    chunk 0 c = none ∧ chunk (-1) c = none ∧ chunk (-9223372036854775808) c = none := by
  simp [chunk]

theorem chunk_positive_returns (c : Proc Nat) : chunk 3 c = some (chunkLoop 3 c) := by
  simp [chunk]

/-- The panic is a decision of the contract (it is `slices.Chunk`'s too) and
not what keeps `Chunk` then flatten the identity: the loop, with the check
gone, treats a size of 0 as a size of 1, and flattens to the same values. -/
theorem chunk_unguarded_zero :
    (chunkLoop 0 (ofList 0 [1, 2, 3])).out = [[1], [2], [3]] ∧
      (flatten (chunkLoop 0 (ofList 0 [1, 2, 3]))).out = [1, 2, 3] := by
  decide

/-- `Chunk` then flatten yields what the collection yields, and reads more
than the collection does for a consumer that stops: the first value is not
yielded before its chunk is full. -/
theorem chunk_flatten_reads_ahead :
    reads ((flatten (chunkLoop 3 (ofList 0 [1, 2, 3, 4, 5, 6]))).trace (stopAt 0)).1 = 3 ∧
      reads ((ofList 0 [1, 2, 3, 4, 5, 6]).trace (stopAt 0)).1 = 1 := by
  decide

/-- For a source that does not return, `Chunk` then flatten loses the chunk
that was not full when the source was cut. So the law is an equality for a
source that returns (`chunk_flatten`) and a prefix for any source
(`chunk_flatten_prefix`). -/
theorem chunk_flatten_drops_partial :
    (flatten (chunkLoop 3 (endless 0 id 5))).out = [0, 1, 2] ∧ (endless 0 id 5).out = [0, 1, 2, 3, 4] := by
  decide

/-- `ChunkWhile` yields a run once it has read the value that ends it, one
more than the run: that value is read, and kept for the next run. `Chunk`
reads no more than its chunk. -/
theorem chunkWhile_reads_past_run :
    (chunkWhile (fun v buf => decide (v = buf.getLast?.getD 0 + 1)) (ofList 0 [1, 2, 3, 7, 8])).out =
        [[1, 2, 3], [7, 8]] ∧
      reads ((chunkWhile (fun v buf => decide (v = buf.getLast?.getD 0 + 1))
        (ofList 0 [1, 2, 3, 7, 8])).trace (stopAt 0)).1 = 4 ∧
      reads ((chunkLoop 3 (ofList 0 [1, 2, 3, 7, 8])).trace (stopAt 0)).1 = 3 := by
  decide

/-- `UniqueBy` is not `ChunkBy` that keeps one of each run: a value that
came before and is not next to it is dropped too, which is why it keeps every
key it has seen (`unique_by.go:7`). -/
theorem unique_not_adjacent :
    (uniqueBy id (ofList 0 [1, 2, 1])).out = [1, 2] ∧
      (chunkBy id (ofList 0 [1, 2, 1])).out = [[1], [2], [1]] := by
  decide

/-- `Multiply` reads its source once: three copies of two values read two. -/
theorem multiply_reads_once :
    (multiply 3 (ofList 0 [1, 2])).out = [1, 2, 1, 2, 1, 2] ∧ (multiply 3 (ofList 0 [1, 2])).nreads = 2 := by
  decide

/-- `Multiply` of a count that is not positive returns before it reads, as
`multiply.go:7-9` does: it does not read a source to find it has nothing to
repeat. -/
theorem multiply_nonpositive_reads_nothing :
    (multiply 0 (ofList 0 [1, 2])).nreads = 0 ∧ (multiply 1 (ofList 0 [1, 2])).nreads = 2 := by
  decide

/-- `Reverse` is an involution on a source that returns (`reverse_reverse`),
and not on one that does not: both reads see no end, and yield nothing. -/
theorem reverse_involution_needs_finite :
    (reverse (reverse (endless 0 id 3))).out = [] ∧ (endless 0 id 3).out = [0, 1, 2] := by
  decide

/-- A method that reads every value first, over a source that never
returns, yields nothing and diverges, whatever it is: the first value is not
the first of anything yet. -/
theorem sort_endless_yields_nothing (f : Nat → Int) :
    (sortBy f (endless 0 id 3)).out = [] ∧ (sortBy f (endless 0 id 3)).fin = .diverged := by
  refine ⟨?_, ?_⟩
  · rw [sortBy_eq_sortFunc, sortFunc, out_readAllThen_of_ne]
    simp [endless_fin_ne]
  · rw [sortBy_eq_sortFunc, sortFunc, fin_readAllThen, endless_fin_ne]

/-- `SortByDesc` is not `Reverse` of `SortBy`: equal keys keep their order in
each, so with a tie they come out in opposite orders. -/
theorem sortByDesc_not_reverse_sortBy :
    (sortByDesc (fun x => x / 10) (ofList 0 [10, 11])).out = [10, 11] ∧
      (reverse (sortBy (fun x => x / 10) (ofList 0 [10, 11]))).out = [11, 10] := by
  constructor
  · rw [sortByDesc_eq_sortFunc, sortFunc, out_readAllThen _ _ (ofList_fin _ _), ofList_out]
    simp [stableSort, cmpInt]
  · rw [reverse, out_readAllThen _ _ (by rw [sortBy_eq_sortFunc, sortFunc, fin_readAllThen, ofList_fin])]
    rw [sortBy_eq_sortFunc, sortFunc, out_readAllThen _ _ (ofList_fin _ _), ofList_out]
    simp [stableSort, cmpInt]

/-! ## The hypotheses can be met -/

/-- An endless source cut by `Take`, run against a consumer that stops
inside it: `take_ends` says it returns, and this is the run. -/
theorem take_ends_witness :
    ((takeNat 3 (endless 0 id 5)).trace (stopAt 1)).2 = .returned ∧
      yields ((takeNat 3 (endless 0 id 5)).trace allTrue).1 = [0, 1, 2] ∧
      reads ((takeNat 3 (endless 0 id 5)).trace allTrue).1 = 3 :=
  ⟨take_ends 0 id (by omega) (by omega) _, by decide, by decide⟩

/-- The same source, cut by nothing, does not end. -/
theorem endless_not_cut_diverges :
    ((map id (endless 0 id 5)).trace allTrue).2 = .diverged := map_endless_diverges 0 id id 5

end Collect
