import Collect.GroupsEnsure

/-!
# `RandomN`

`RandomN(n)` reads every value when it is called (`c.All()`), returns an error
if there are fewer than `n` (with `n` clamped at 0), and otherwise a collection
of `n` of them in source order. Which `n` is random, and the model takes it as
a parameter: `pick len` is the sorted positions `rand.Perm(len)[:n]` gave for
a source of `len` values. `ValidPick` says what Go's code makes of it, and
every theorem is for every valid pick.
-/

namespace Collect

open Proc

variable {α β γ κ ι : Type}

/-! ## What it reads, and how it ends -/

theorem randomN_events (n : Int) (pick : Nat → List Nat) (c : Proc α) :
    (randomN n pick c).events = (c.tags.map Event.read : List (Event α)) := by
  unfold randomN
  rw [Call.events_readAll]
  split <;> simp
  split <;> simp [Call.events]

/-- It reads every value when it is called, for any `n`, `n ≤ 0` too: the
clamp is after `c.All()`. -/
theorem randomN_reads (n : Int) (pick : Nat → List Nat) (c : Proc α) :
    (randomN n pick c).reads = c.nreads := by
  unfold randomN
  rw [Call.reads_readAll, nreads_eq_tags]
  split
  · split <;> simp [Call.reads]
  · simp

theorem randomN_diverges (n : Int) (pick : Nat → List Nat) (c : Proc α)
    (hc : c.fin = .diverged) : (randomN n pick c).final = .diverged :=
  Call.final_readAll_diverged _ _ _ hc

/-- Fewer values than `n`: the error. -/
theorem randomN_err (n : Int) (pick : Nat → List Nat) (c : Proc α) (hc : c.fin = .returned)
    (h : c.out.length < n.toNat) : (randomN n pick c).final = .err := by
  unfold randomN
  rw [Call.final_readAll_returned _ _ _ hc]
  simp [h, Call.final]

/-- At least `n`: the collection of the values at the picked positions. -/
theorem randomN_returned (n : Int) (pick : Nat → List Nat) (c : Proc α) (hc : c.fin = .returned)
    (h : ¬ c.out.length < n.toNat) :
    (randomN n pick c).final =
      .returned (emitAll (pickAt c.out (pick c.out.length))) := by
  unfold randomN
  rw [Call.final_readAll_returned _ _ _ hc]
  simp [h, Call.final]

/-- A source that closes is never stopped by `RandomN`. -/
theorem randomN_closeWith (n : Int) (pick : Nat → List Nat) (t : Nat) (c : Proc α) :
    randomN n pick (closeWith t c) = randomN n pick c :=
  Call.readAll_closeWith t c [] _

/-! ## What it picks

The positions are `n` of them, each under the length and each larger than the
one before, so the values are `n` of the source's, in its order. -/

theorem length_pickAt (all : List α) (ps : List Nat) (h : ∀ p ∈ ps, p < all.length) :
    (pickAt all ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : p < all.length := h p (by simp)
    have := ih (fun q hq => h q (by simp [hq]))
    simp [pickAt, List.getElem?_eq_getElem hp] at this ⊢
    exact this

theorem pickAt_sublist_drop (all : List α) :
    ∀ (ps : List Nat) (lo : Nat), ps.Pairwise (· < ·) → (∀ p ∈ ps, lo ≤ p ∧ p < all.length) →
      (pickAt all ps).Sublist (all.drop lo) := by
  intro ps
  induction ps with
  | nil => intro lo _ _; exact List.nil_sublist _
  | cons p ps ih =>
    intro lo hs hr
    have hp := hr p (by simp)
    have hrest := ih (p + 1) (List.pairwise_cons.1 hs).2
      (fun q hq => ⟨(List.pairwise_cons.1 hs).1 q hq, (hr q (by simp [hq])).2⟩)
    have hget : all[p]? = some (all[p]'hp.2) := List.getElem?_eq_getElem hp.2
    have hdrop : all.drop p = all[p]'hp.2 :: all.drop (p + 1) := List.drop_eq_getElem_cons hp.2
    have hsub : (all.drop p).Sublist (all.drop lo) := by
      have : all.drop p = (all.drop lo).drop (p - lo) := by
        rw [List.drop_drop]; congr 1; omega
      rw [this]; exact List.drop_sublist _ _
    have : (pickAt all (p :: ps)) = all[p]'hp.2 :: pickAt all ps := by
      simp [pickAt, hget]
    rw [this]
    refine List.Sublist.trans ?_ hsub
    rw [hdrop]
    exact hrest.cons_cons _

/-- The values a valid pick takes are a sublist of the source: in its order,
and none of them twice. -/
theorem pickAt_sublist (all : List α) (ps : List Nat) (h : ps.Pairwise (· < ·))
    (hr : ∀ p ∈ ps, p < all.length) : (pickAt all ps).Sublist all := by
  have := pickAt_sublist_drop all ps 0 h (fun p hp => ⟨Nat.zero_le _, hr p hp⟩)
  simpa using this

theorem pickAt_valid (all : List α) (n : Nat) {ps : List Nat} (h : ValidPick n all.length ps) :
    (pickAt all ps).Sublist all ∧ (pickAt all ps).length = n :=
  ⟨pickAt_sublist all ps h.2.1 h.2.2, by rw [length_pickAt all ps h.2.2]; exact h.1⟩

/-- `RandomN` of a source that returns, with a valid pick: a collection of the
source's values in its order, as many as `n` (clamped at 0), or the error when
there are fewer. -/
theorem randomN_values (n : Int) (pick : Nat → List Nat) (c : Proc α) (hc : c.fin = .returned)
    (hv : ∀ len, n.toNat ≤ len → ValidPick n.toNat len (pick len)) :
    (c.out.length < n.toNat ∧ (randomN n pick c).final = .err) ∨
    (n.toNat ≤ c.out.length ∧
      ∃ l, (randomN n pick c).final = .returned (emitAll l) ∧ l.Sublist c.out ∧
        l.length = n.toNat) := by
  by_cases h : c.out.length < n.toNat
  · exact Or.inl ⟨h, randomN_err n pick c hc h⟩
  · refine Or.inr ⟨by omega, _, randomN_returned n pick c hc h, ?_⟩
    exact pickAt_valid c.out n.toNat (hv c.out.length (by omega))

/-- Zero values from an empty `n`, or a negative one: it still reads the whole
source, and returns the empty collection. -/
theorem randomN_nonpos (n : Int) (hn : n ≤ 0) (pick : Nat → List Nat) (c : Proc α)
    (hc : c.fin = .returned) (hv : ∀ len, ValidPick 0 len (pick len)) :
    (randomN n pick c).final = .returned (emitAll []) ∧ (randomN n pick c).reads = c.nreads := by
  have h0 : n.toNat = 0 := by omega
  refine ⟨?_, randomN_reads n pick c⟩
  have := randomN_returned n pick c hc (by omega)
  rw [this]
  have hl := (hv c.out.length).1
  rw [List.length_eq_zero_iff.1 hl]
  rfl

/-! ### The hypotheses can be met

The first `n` positions are valid for every source of at least `n` values. -/

theorem validPick_range (n len : Nat) (h : n ≤ len) : ValidPick n len (List.range n) :=
  ⟨List.length_range, List.pairwise_lt_range, fun p hp => by
    have := List.mem_range.1 hp; omega⟩

theorem randomN_witness :
    (randomN 2 (fun _ => List.range 2) (ofList 0 [10, 20, 30])).reads = 3 ∧
      (randomN 2 (fun _ => List.range 2) (ofList 0 [10, 20, 30])).final =
        .returned (emitAll [10, 20]) ∧
      (randomN 4 (fun _ => List.range 4) (ofList 0 [10, 20, 30])).reads = 3 ∧
      (randomN 4 (fun _ => List.range 4) (ofList 0 [10, 20, 30])).final = .err ∧
      (randomN (-1) (fun _ => []) (ofList 0 [10, 20, 30])).reads = 3 ∧
      (randomN (-1) (fun _ => []) (ofList 0 [10, 20, 30])).final = .returned (emitAll []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | decide

end Collect
