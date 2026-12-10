import Collect.Stops

/-!
# The protocol theorems

For each method: when its source stops after an answer of false, so does
the method, in every run, against every consumer. That is "after `yield`
returns false, a method calls it no more". A method that reads past a
stop, or calls `yield` again, would fail it, and `Counter.lean` has the
bugs that do.
-/

namespace Collect

open Proc

/-! ## `Stops` is `Wf` -/

theorem run_shift (p : Proc α) (a : Nat → Bool) (b : Bool) :
    ∀ n st, p.run (fun m => if m = 0 then b else a (m - 1)) (n + 1) st = p.run a n st := by
  induction p with
  | done => intros; rfl
  | diverge => intros; rfl
  | panic => intros; rfl
  | read k ih => intro n st; simp only [run, ih]
  | emit v k ih =>
    intro n st
    simp only [run, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    simp only [ih]

/-- `Stops` and `Wf` are the same claim: a process stops against every
consumer exactly when the branch of each of its `yield`s for false is
`done`. -/
theorem Stops.wf {p : Proc α} (h : Stops p) : Wf p := by
  induction p with
  | done => exact Wf.done
  | diverge => exact Wf.diverge
  | panic => exact absurd rfl (h (fun _ => true)).1
  | read k ih =>
    exact Wf.read (ih fun a => Good.of_read (by simpa [trace, run] using h a))
  | emit v k ih =>
    have hf : k false = .done := by
      have := Good.of_yield_false (v := v) (by simpa [trace, run] using h (fun _ => false))
      generalize k false = q at this
      cases q <;> simp_all [run]
    refine Wf.emit hf (ih true fun a => ?_)
    have := h (fun m => if m = 0 then true else a (m - 1))
    have hr := run_shift (k true) a true 0 false
    simp only [trace, run] at this
    simp only [trace]
    rw [← hr]
    exact Good.of_yield_true (by simpa using this)

theorem wf_iff_stops {p : Proc α} : Wf p ↔ Stops p := ⟨Wf.stops, Stops.wf⟩

/-! ## Each method keeps a source that stops stopping

`X_wf` is the structural form, which the laws use, and `X_stops` says it of
every run, which is the claim. -/

theorem map_wf (f : α → β) {c : Proc α} (h : Wf c) : Wf (map f c) :=
  forRange_wf (fun _ _ => Ctl.yieldThen_wf _ _) (fun _ => Wf.done) h ()

theorem map_stops (f : α → β) {c : Proc α} (h : Stops c) : Stops (map f c) :=
  (map_wf f h.wf).stops

theorem filter_wf (keep : α → Bool) {c : Proc α} (h : Wf c) : Wf (filter keep c) :=
  forRange_wf (fun _ _ => by
    split
    · exact Ctl.yieldThen_wf _ _
    · exact Ctl.Wf.cont) (fun _ => Wf.done) h ()

theorem filter_stops (keep : α → Bool) {c : Proc α} (h : Stops c) : Stops (filter keep c) :=
  (filter_wf keep h.wf).stops

theorem reject_wf (drop : α → Bool) {c : Proc α} (h : Wf c) : Wf (reject drop c) :=
  filter_wf _ h

theorem reject_stops (drop : α → Bool) {c : Proc α} (h : Stops c) : Stops (reject drop c) :=
  (reject_wf drop h.wf).stops

theorem takeUntil_wf (m : α → Bool) {c : Proc α} (h : Wf c) : Wf (takeUntil m c) :=
  forRange_wf (fun _ _ => by
    split
    · exact Ctl.Wf.brk
    · exact Ctl.yieldThen_wf _ _) (fun _ => Wf.done) h ()

theorem takeUntil_stops (m : α → Bool) {c : Proc α} (h : Stops c) : Stops (takeUntil m c) :=
  (takeUntil_wf m h.wf).stops

theorem takeWhile_wf (m : α → Bool) {c : Proc α} (h : Wf c) : Wf (takeWhile m c) :=
  takeUntil_wf _ h

theorem takeWhile_stops (m : α → Bool) {c : Proc α} (h : Stops c) : Stops (takeWhile m c) :=
  (takeWhile_wf m h.wf).stops

theorem skipWhile_wf (m : α → Bool) {c : Proc α} (h : Wf c) : Wf (skipWhile m c) :=
  forRange_wf (fun _ _ => by
    unfold skipWhileBody
    split
    · exact Ctl.yieldThen_wf _ _
    · exact Ctl.Wf.cont) (fun _ => Wf.done) h true

theorem skipWhile_stops (m : α → Bool) {c : Proc α} (h : Stops c) : Stops (skipWhile m c) :=
  (skipWhile_wf m h.wf).stops

theorem skipUntil_wf (m : α → Bool) {c : Proc α} (h : Wf c) : Wf (skipUntil m c) :=
  skipWhile_wf _ h

theorem skipUntil_stops (m : α → Bool) {c : Proc α} (h : Stops c) : Stops (skipUntil m c) :=
  (skipUntil_wf m h.wf).stops

theorem skip_wf (n : Int) {c : Proc α} (h : Wf c) : Wf (skip n c) :=
  forRange_wf (fun _ _ => by
    unfold skipBody
    split
    · exact Ctl.Wf.cont
    · exact Ctl.yieldThen_wf _ _) (fun _ => Wf.done) h 0

theorem skip_stops (n : Int) {c : Proc α} (h : Stops c) : Stops (skip n c) :=
  (skip_wf n h.wf).stops

theorem takeLoop_wf (n : Nat) {c : Proc α} (h : Wf c) : Wf (takeLoop n c) :=
  forRange_wf (fun _ _ => Ctl.Wf.emit (by simp) (by
    simp only [ite_true]
    split
    · exact Ctl.Wf.brk
    · exact Ctl.Wf.cont)) (fun _ => Wf.done) h 0

theorem takeNat_wf (n : Nat) {c : Proc α} (h : Wf c) : Wf (takeNat n c) := by
  unfold takeNat
  split
  · exact Wf.done
  · exact takeLoop_wf n h

theorem emitAll_wf (l : List α) : Wf (emitAll l) := by
  induction l with
  | nil => exact Wf.done
  | cons v vs ih => exact Wf.emit (by simp) (by simpa [emitAll] using ih)

theorem takeLast_wf (n : Nat) {c : Proc α} (h : Wf c) : Wf (takeLast n c) :=
  forRange_wf (fun _ _ => Ctl.Wf.cont) (fun _ => emitAll_wf _) h []

theorem take_wf (n : Int) {c : Proc α} (h : Wf c) : Wf (take n c) := by
  unfold take
  split
  · exact takeLast_wf _ h
  · exact takeNat_wf _ h

theorem take_stops (n : Int) {c : Proc α} (h : Stops c) : Stops (take n c) :=
  (take_wf n h.wf).stops

theorem keyed_wf {c : Proc α} (h : Wf c) : Wf (keyed c) :=
  forRange_wf (fun _ _ => Ctl.yieldThen_wf _ _) (fun _ => Wf.done) h 0

theorem keyed_stops {c : Proc α} (h : Stops c) : Stops (keyed c) :=
  (keyed_wf h.wf).stops

theorem keyBy_stops (f : α → κ) {c : Proc α} (h : Stops c) : Stops (keyBy f c) :=
  map_stops _ h

theorem mapWithKeys_stops (f : α → κ × β) {c : Proc α} (h : Stops c) : Stops (mapWithKeys f c) :=
  map_stops _ h

theorem keys_stops {c : Proc (κ × α)} (h : Stops c) : Stops (keys c) :=
  map_stops _ h

theorem values_stops {c : Proc (κ × α)} (h : Stops c) : Stops (values c) :=
  map_stops _ h

theorem mapKV_stops (f : κ → α → β) {c : Proc (κ × α)} (h : Stops c) : Stops (mapKV f c) :=
  map_stops _ h

theorem filterKV_stops (keep : κ → α → Bool) {c : Proc (κ × α)} (h : Stops c) :
    Stops (filterKV keep c) :=
  filter_stops _ h

/-- A source that stops is the premise of all of the above, and the sources
meet it. `FromSeq` of a function that calls `yield` after it returned false
does not, and Go's range-over-func check is what stops it. -/
theorem ofList_stops (l : List α) : Stops (ofList l) := (ofList_wf l).stops

theorem endless_stops (f : Nat → α) (fuel : Nat) : Stops (endless f fuel) :=
  (endless_wf f fuel).stops

end Collect
