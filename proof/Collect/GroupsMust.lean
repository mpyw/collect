import Collect.GroupsEnsure

/-!
# `MustEnsure`

`MustEnsure` is lazy: it builds a sequence that loops over the source and
yields each value as a `U`, and `panic`s at the first value that is not one.
The panic is Go's own, from inside the loop body, so the source is not given
a chance to read after it, where a consumer's `false` does (`afterBreak`).

A process that stops, `Wf`, has no leaf for a panic, so the claim that after
`yield` returns false it returns is for `WfP`, as for `MustCombine`.
-/

namespace Collect

open Proc

variable {α β γ κ ι : Type}

theorem takeWhile_of_all {p : α → Bool} {l : List α} (h : ∀ v ∈ l, p v = true) :
    l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    rw [List.takeWhile_cons_of_pos (h v (by simp)), ih (fun w hw => h w (by simp [hw]))]

/-! ## Protocol -/

theorem mustEnsure_wfP (as : α → Option β) {c : Proc α} (h : Wf c) : WfP (mustEnsure as c) := by
  induction h with
  | done => exact WfP.done
  | diverge => exact WfP.diverge
  | read _ ih => exact WfP.read ih
  | @emit v k hf _ ih =>
    cases hv : as v with
    | none => simp only [mustEnsure, hv]; exact WfP.panic
    | some u =>
      simp only [mustEnsure, hv]
      exact WfP.emit (by simp [hf]) (by simpa using ih)

/-- Building it reads nothing: it is lazy, as `Ensure` is not. -/
theorem mustEnsure_call_reads (as : α → Option β) (c : Proc α) :
    (Call.ret (mustEnsure as c)).reads = 0 := rfl

/-! ## Values and how it ends -/

theorem out_mustEnsure (as : α → Option β) (c : Proc α) :
    (mustEnsure as c).out = (c.out.takeWhile (fun v => (as v).isSome)).filterMap as := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa [mustEnsure] using ih
  | emit v k ih =>
    cases hv : as v with
    | none => simp [mustEnsure, hv]
    | some u => simp [mustEnsure, hv, ih]

/-- It ends with the panic if there is a value that is not a `U` among those
the source yields, and as the source does if not. -/
theorem fin_mustEnsure (as : α → Option β) (c : Proc α) :
    (mustEnsure as c).fin =
      if (c.out.takeWhile (fun v => (as v).isSome)).length < c.out.length then .panicked
      else c.fin := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simp only [mustEnsure, fin_read, out_read]; exact ih
  | emit v k ih =>
    cases hv : as v with
    | none => simp [mustEnsure, hv]
    | some u => simp [mustEnsure, hv, ih]

theorem length_filterMap_takeWhile (as : α → Option β) (l : List α) :
    ((l.takeWhile (fun v => (as v).isSome)).filterMap as).length =
      (l.takeWhile (fun v => (as v).isSome)).length := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    cases hv : as v with
    | none => simp [hv]
    | some u => simp [hv, ih]

/-- Every value a `U`: `MustEnsure` yields them all and ends as the source
does, without a panic. -/
theorem mustEnsure_good (as : α → Option β) (c : Proc α) (hg : ∀ v ∈ c.out, (as v).isSome) :
    (mustEnsure as c).out = c.out.filterMap as ∧ (mustEnsure as c).fin = c.fin := by
  have h1 : (c.out.takeWhile (fun v => (as v).isSome)).length = c.out.length :=
    takeWhile_length_of_all (by simpa using hg)
  refine ⟨?_, ?_⟩
  · rw [out_mustEnsure, takeWhile_of_all (by simpa using hg)]
  · rw [fin_mustEnsure, h1]; simp

/-- One that is not: the `U`s before it, and then the panic. -/
theorem mustEnsure_bad (as : α → Option β) (c : Proc α)
    (hb : (c.out.takeWhile (fun v => (as v).isSome)).length < c.out.length) :
    (mustEnsure as c).out = (c.out.takeWhile (fun v => (as v).isSome)).filterMap as ∧
      (mustEnsure as c).fin = .panicked := by
  refine ⟨out_mustEnsure as c, ?_⟩
  rw [fin_mustEnsure]; simp [hb]

/-! ## What it reads

One read for each value it yields, and one for the first bad value: as the
source's reads go, a value is read and then looked at. -/

theorem Source.nreads_mustEnsure {t : Nat} {c : Proc α} (h : Source t c) (as : α → Option β) :
    (mustEnsure as c).nreads =
      min ((c.out.takeWhile (fun v => (as v).isSome)).length + 1) c.nreads := by
  induction h with
  | done => simp [mustEnsure]
  | diverge => simp [mustEnsure]
  | @step v k hf _ ih =>
    cases hv : as v with
    | none => simp [mustEnsure, hv]
    | some u =>
      simp only [mustEnsure, hv, nreads_read, nreads_emit, out_read, out_emit,
        List.takeWhile_cons, Option.isSome_some, ↓reduceIte, List.length_cons]
      rw [ih]
      omega

/-! ## A consumer that stops before the bad value

A panic that the consumer did not get to is not the run's end: the loop
returns at the consumer's `false`, and the run returns. -/

theorem WfP.yields_stopAt {p : Proc α} (h : WfP p) (j : Nat) :
    yields (p.trace (stopAt j)).1 = p.out.take (j + 1) := by
  simp only [trace, h.run_eq, out]
  simpa using cutEvs_stopAt j p.evs 0 (Nat.zero_le _)

theorem WfP.outcome_stopAt {p : Proc α} (h : WfP p) (j : Nat) :
    (p.trace (stopAt j)).2 = if j < p.out.length then .returned else p.fin := by
  simp only [trace, h.run_eq, out]
  rw [cutFin_stopAt j p.evs p.fin 0 (Nat.zero_le _)]
  by_cases hh : j < (yields p.evs).length <;> simp [hh]

/-- A consumer that stops at a value before the bad one gets it, and the run
returns: the panic is not reached. -/
theorem mustEnsure_stop_returns (as : α → Option β) {c : Proc α} (h : Wf c) {j : Nat}
    (hj : j < (c.out.takeWhile (fun v => (as v).isSome)).length) :
    ((mustEnsure as c).trace (stopAt j)).2 = .returned := by
  rw [(mustEnsure_wfP as h).outcome_stopAt j, out_mustEnsure, length_filterMap_takeWhile]
  simp [hj]

/-- And a consumer that takes everything gets the panic, if there is a bad
value at all. -/
theorem mustEnsure_panics (as : α → Option β) {c : Proc α} (h : Wf c)
    (hb : (c.out.takeWhile (fun v => (as v).isSome)).length < c.out.length)
    (j : Nat) (hj : (c.out.takeWhile (fun v => (as v).isSome)).length ≤ j) :
    ((mustEnsure as c).trace (stopAt j)).2 = .panicked := by
  rw [(mustEnsure_wfP as h).outcome_stopAt j, out_mustEnsure, length_filterMap_takeWhile,
    fin_mustEnsure]
  have : ¬ j < (c.out.takeWhile (fun v => (as v).isSome)).length := by omega
  simp [this, hb]

/-- The values a consumer sees, up to where it stops, are the first of the
`U`s before the bad value. -/
theorem mustEnsure_yields_stopAt (as : α → Option β) {c : Proc α} (h : Wf c) (j : Nat) :
    yields ((mustEnsure as c).trace (stopAt j)).1 =
      ((c.out.takeWhile (fun v => (as v).isSome)).filterMap as).take (j + 1) := by
  rw [(mustEnsure_wfP as h).yields_stopAt j, out_mustEnsure]

/-! ## Where `Ensure` and `MustEnsure` differ

`Ensure` reads to the first bad value when it is called and returns the
error, so nothing is yielded; `MustEnsure` yields the `U`s before it, one at
a time, and a `Take` that stops before the bad value never meets it. -/

/-- The value `2` is not a `U` here, as the string `"x"` is not an `int`. -/
def isOne (v : Nat) : Option Nat := if v = 1 then some v else none

theorem mustEnsure_lazy_ensure_not :
    (Call.ret (mustEnsure isOne (ofList 0 [1, 2]))).reads = 0 ∧
      (takeNat 1 (mustEnsure isOne (ofList 0 [1, 2]))).out = [1] ∧
      (takeNat 1 (mustEnsure isOne (ofList 0 [1, 2]))).fin = .returned ∧
      (takeNat 1 (mustEnsure isOne (ofList 0 [1, 2]))).nreads = 1 ∧
      (ensure isOne (ofList 0 [1, 2])).reads = 2 ∧
      (ensure isOne (ofList 0 [1, 2])).final = .err := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | decide

/-- Run to the end, `MustEnsure` has the `U`s and the panic. -/
theorem mustEnsure_witness :
    (mustEnsure isOne (ofList 0 [1, 1, 2, 1])).out = [1, 1] ∧
      (mustEnsure isOne (ofList 0 [1, 1, 2, 1])).fin = .panicked ∧
      (mustEnsure isOne (ofList 0 [1, 1, 2, 1])).nreads = 3 := by
  decide

/-- A source that closes is closed when the consumer stops before the bad
value (the read after `yield` returned false), and not when the panic comes
(Go's panic does not return from the source's `yield`). -/
theorem mustEnsure_closing :
    ((mustEnsure isOne (closeWith 7 (ofList 0 [1, 1, 2]))).trace (stopAt 0) =
      ([Event.read 0, Event.yield 1 false, Event.read 7], .returned)) ∧
    ((mustEnsure isOne (closeWith 7 (ofList 0 [1, 1, 2]))).trace allTrue =
      ([Event.read 0, Event.yield 1 true, Event.read 0, Event.yield 1 true, Event.read 0],
        .panicked)) := by
  decide

/-- `Ensure` on the same closing source is closed at its bad value, where the
call has returned the error: one read more. -/
theorem ensure_closing :
    (ensure isOne (closeWith 7 (ofList 0 [1, 1, 2]))).reads = 4 ∧
      (ensure isOne (closeWith 7 (ofList 0 [1, 1, 2]))).final = .err := by
  refine ⟨?_, ?_⟩ <;> first | rfl | decide

end Collect
