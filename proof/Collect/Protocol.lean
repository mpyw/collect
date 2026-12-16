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
  | read t k ih => intro n st; simp only [run, ih]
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
  | read t k ih =>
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

theorem filterMap_wf (f : α → Option β) {c : Proc α} (h : Wf c) : Wf (filterMap f c) :=
  forRange_wf (fun _ v => by
    split
    · exact Ctl.yieldThen_wf _ _
    · exact Ctl.Wf.cont) (fun _ => Wf.done) h ()

theorem filterMap_stops (f : α → Option β) {c : Proc α} (h : Stops c) :
    Stops (filterMap f c) :=
  (filterMap_wf f h.wf).stops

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

theorem readAllThen_wf (g : List α → List β) {c : Proc α} (h : Wf c) : Wf (readAllThen g c) :=
  forRange_wf (fun _ _ => Ctl.Wf.cont) (fun _ => emitAll_wf _) h []

theorem takeLast_wf (n : Nat) {c : Proc α} (h : Wf c) : Wf (takeLast n c) :=
  readAllThen_wf _ h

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

theorem filterMapKV_stops (f : κ → α → Option β) {c : Proc (κ × α)} (h : Stops c) :
    Stops (filterMapKV f c) :=
  filterMap_stops _ h

/-! ## The buffering methods keep a source that stops stopping -/

theorem reverse_wf {c : Proc α} (h : Wf c) : Wf (reverse c) := readAllThen_wf _ h

theorem reverse_stops {c : Proc α} (h : Stops c) : Stops (reverse c) :=
  (reverse_wf h.wf).stops

theorem sortFunc_wf (cmp : α → α → Int) {c : Proc α} (h : Wf c) : Wf (sortFunc cmp c) :=
  readAllThen_wf _ h

theorem sortFunc_stops (cmp : α → α → Int) {c : Proc α} (h : Stops c) : Stops (sortFunc cmp c) :=
  (sortFunc_wf cmp h.wf).stops

theorem sortBy_stops (f : α → Int) {c : Proc α} (h : Stops c) : Stops (sortBy f c) :=
  sortBy_eq_sortFunc f c ▸ sortFunc_stops _ h

theorem sortByDesc_stops (f : α → Int) {c : Proc α} (h : Stops c) : Stops (sortByDesc f c) :=
  sortByDesc_eq_sortFunc f c ▸ sortFunc_stops _ h

theorem sortKeysBy_stops (f : κ → Int) {c : Proc (κ × α)} (h : Stops c) :
    Stops (sortKeysBy f c) :=
  sortBy_stops _ h

theorem sortKeysByDesc_stops (f : κ → Int) {c : Proc (κ × α)} (h : Stops c) :
    Stops (sortKeysByDesc f c) :=
  sortByDesc_stops _ h

theorem sortKeysFunc_stops (cmp : κ → κ → Int) {c : Proc (κ × α)} (h : Stops c) :
    Stops (sortKeysFunc cmp c) :=
  sortFunc_stops _ h

theorem splitIn_wf (n : Nat) {c : Proc α} (h : Wf c) : Wf (splitIn n c) := readAllThen_wf _ h

theorem splitIn_stops (n : Nat) {c : Proc α} (h : Stops c) : Stops (splitIn n c) :=
  (splitIn_wf n h.wf).stops

theorem split_wf (n : Nat) {c : Proc α} (h : Wf c) : Wf (split n c) := readAllThen_wf _ h

theorem split_stops (n : Nat) {c : Proc α} (h : Stops c) : Stops (split n c) :=
  (split_wf n h.wf).stops

theorem pad_wf (size : Int) (v : α) {c : Proc α} (h : Wf c) : Wf (pad size v c) := by
  unfold pad
  split
  · exact readAllThen_wf _ h
  · exact forRange_wf (fun _ _ => Ctl.yieldThen_wf _ _) (fun _ => emitAll_wf _) h 0

theorem pad_stops (size : Int) (v : α) {c : Proc α} (h : Stops c) : Stops (pad size v c) :=
  (pad_wf size v h.wf).stops

theorem slice_wf (offset length : Int) {c : Proc α} (h : Wf c) : Wf (slice offset length c) := by
  unfold slice
  split
  · exact take_wf _ (skip_wf _ h)
  · exact readAllThen_wf _ h

theorem slice_stops (offset length : Int) {c : Proc α} (h : Stops c) :
    Stops (slice offset length c) :=
  (slice_wf offset length h.wf).stops

theorem uniqueBy_wf [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c) : Wf (uniqueBy f c) :=
  forRange_wf (fun _ _ => by
    unfold uniqueByBody
    split
    · exact Ctl.Wf.cont
    · exact Ctl.yieldThen_wf _ _) (fun _ => Wf.done) h []

theorem uniqueBy_stops [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Stops c) :
    Stops (uniqueBy f c) :=
  (uniqueBy_wf f h.wf).stops

theorem multiply_wf (n : Int) {c : Proc α} (h : Wf c) : Wf (multiply n c) := by
  unfold multiply
  split
  · exact Wf.done
  · exact forRange_wf (fun _ _ => Ctl.yieldThen_wf _ _) (fun _ => by
      unfold multiplyAfter
      split
      · exact Wf.done
      · exact emitAll_wf _) h []

theorem multiply_stops (n : Int) {c : Proc α} (h : Stops c) : Stops (multiply n c) :=
  (multiply_wf n h.wf).stops

theorem chunkAfter_wf (buf : List α) : Wf (chunkAfter buf) := by
  unfold chunkAfter
  split
  · exact Wf.done
  · exact Wf.emit rfl Wf.done

theorem chunkLoop_wf (n : Nat) {c : Proc α} (h : Wf c) : Wf (chunkLoop n c) :=
  forRange_wf (fun _ _ => by
    unfold chunkBody
    split
    · exact Ctl.Wf.cont
    · exact Ctl.Wf.emit (by simp) (by simpa using Ctl.Wf.cont)) (fun _ => chunkAfter_wf _) h []

theorem chunkLoop_stops (n : Nat) {c : Proc α} (h : Stops c) : Stops (chunkLoop n c) :=
  (chunkLoop_wf n h.wf).stops

/-- `Chunk` that panics when it is called has no process to stop. -/
theorem chunk_stops (n : Int) {c : Proc α} (h : Stops c) {p : Proc (List α)}
    (hp : chunk n c = some p) : Stops p := by
  unfold chunk at hp
  split at hp
  · simp at hp
  · simp only [Option.some.injEq] at hp
    subst hp
    exact chunkLoop_stops _ h

theorem chunkWhile_wf (keep : α → List α → Bool) {c : Proc α} (h : Wf c) :
    Wf (chunkWhile keep c) :=
  forRange_wf (fun _ _ => by
    unfold chunkWhileBody
    split
    · exact Ctl.Wf.emit (by simp) (by simpa using Ctl.Wf.cont)
    · exact Ctl.Wf.cont) (fun _ => chunkAfter_wf _) h []

theorem chunkWhile_stops (keep : α → List α → Bool) {c : Proc α} (h : Stops c) :
    Stops (chunkWhile keep c) :=
  (chunkWhile_wf keep h.wf).stops

theorem chunkBy_wf [DecidableEq κ] [Inhabited κ] (f : α → κ) {c : Proc α} (h : Wf c) :
    Wf (chunkBy f c) :=
  forRange_wf (fun _ _ => by
    unfold chunkByBody
    split
    · exact Ctl.Wf.emit (by simp) (by simpa using Ctl.Wf.cont)
    · exact Ctl.Wf.cont) (fun _ => chunkAfter_wf _) h _

theorem chunkBy_stops [DecidableEq κ] [Inhabited κ] (f : α → κ) {c : Proc α} (h : Stops c) :
    Stops (chunkBy f c) :=
  (chunkBy_wf f h.wf).stops

theorem Ctl.yieldAll_wf (l : List β) (s : σ) : (Ctl.yieldAll l s).Wf := by
  induction l with
  | nil => exact Ctl.Wf.cont
  | cons u us ih => exact Ctl.Wf.emit (by simp) (by simpa using ih)

theorem flatten_wf {c : Proc (List α)} (h : Wf c) : Wf (flatten c) :=
  forRange_wf (fun _ _ => Ctl.yieldAll_wf _ _) (fun _ => Wf.done) h ()

theorem flatten_stops {c : Proc (List α)} (h : Stops c) : Stops (flatten c) :=
  (flatten_wf h.wf).stops

/-- A source that stops is the premise of all of the above, and the sources
meet it. `FromSeq` of a function that calls `yield` after it returned false
does not, and Go's range-over-func check is what stops it. -/
theorem ofList_stops (t : Nat) (l : List α) : Stops (ofList t l) := (ofList_wf t l).stops

theorem endless_stops (t : Nat) (f : Nat → α) (fuel : Nat) : Stops (endless t f fuel) :=
  (endless_wf t f fuel).stops

end Collect
