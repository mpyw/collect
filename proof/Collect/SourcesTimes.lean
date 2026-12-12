import Collect.SourcesRange
import Collect.LawsSplit

/-!
# `Times`

`Times(n, f)` is `Range(1, n).Take(max(n, 0)).Map(f)` (`times.go:7`). The
`Take` is what makes `n < 1` empty: a range counts down, so `Range(1, 0)` is
1, 0, and `Take(0)` returns before it ranges over anything.
-/

namespace Collect

namespace Proc

/-- `Times(n, f)`, `times.go:6-8`, for the `int` that `Range` counts in. -/
def times (fuel : Nat) (n : Int) (f : Int → α) : Proc α :=
  map f (take (max n 0) (rangeSeq IntTy.int fuel 1 n 1))

/-- `Times` without its `Take`: `Range(1, n).Map(f)`. -/
def timesNoTake (fuel : Nat) (n : Int) (f : Int → α) : Proc α :=
  map f (rangeSeq IntTy.int fuel 1 n 1)

end Proc

open Proc

theorem tags_takeLoop_nil (n : Nat) {c : Proc α} (hw : Wf c) (h : c.tags = []) :
    ∀ i, (forRange (takeBody n) (fun _ => .done) c i).tags = [] := by
  induction hw with
  | done => intro i; simp [tags]
  | diverge => intro i; simp [tags]
  | read _ ih => simp [tags] at h
  | @emit v k hf _ ih =>
    intro i
    have hk : (k true).tags = [] := by simpa [tags] using h
    have := ih hk (i + 1)
    by_cases hn : i + 1 = n <;> simp [takeBody, hn, tags, this, hf]

theorem tags_takeNat_nil (n : Nat) {c : Proc α} (hw : Wf c) (h : c.tags = []) :
    (takeNat n c).tags = [] := by
  unfold takeNat
  split
  · rfl
  · exact tags_takeLoop_nil n hw h 0

/-- `Times` has no source, so it reads nothing, when called or when run. -/
theorem times_tags (fuel : Nat) (n : Int) (f : Int → α) : (times fuel n f).tags = [] := by
  unfold times
  rw [tags_map]
  unfold take
  split
  · omega
  · exact tags_takeNat_nil _ (rangeSeq_wf _ _ _ _ _) (rangeSeq_tags _ _ _ _ _)

theorem times_nreads (fuel : Nat) (n : Int) (f : Int → α) : (times fuel n f).nreads = 0 := by
  rw [nreads_eq_tags, times_tags]
  rfl

theorem times_wf (fuel : Nat) (n : Int) (f : Int → α) : Wf (times fuel n f) :=
  map_wf f (take_wf _ (rangeSeq_wf _ _ _ _ _))

theorem times_stops (fuel : Nat) (n : Int) (f : Int → α) : Stops (times fuel n f) :=
  (times_wf fuel n f).stops

/-- **`Times` with `n < 1` is empty, and calls `f` for nothing.** `Take(0)`
returns before it ranges over anything. -/
theorem times_nonpos {n : Int} (hn : n ≤ 0) (fuel : Nat) (f : Int → α) :
    times fuel n f = .done := by
  have : max n 0 = 0 := by omega
  simp [times, this, take, takeNat, map]

/-- **What `Times(n, f)` yields**, for an `n` that is a value of `int`: `f(1)`,
..., `f(n)`, as far as the fuel goes. It returns if it got there. -/
theorem times_run {n : Int} (hn : 1 ≤ n) (hn2 : n ≤ IntTy.int.hi) (fuel : Nat) (f : Int → α) :
    (times fuel n f).out =
        (List.range (min fuel n.toNat)).map (fun i : Nat => f ((i : Int) + 1)) ∧
      (times fuel n f).fin = if n.toNat ≤ fuel then .returned else .diverged := by
  have hv := int_valid
  have hr := rangeSeq_run hv (a := 1) (b := n) (s := 1) (by decide) (by decide)
    (by simp [IntTy.int, IntTy.signed] at hn2 ⊢; omega) hn2 (by decide) (by decide) (by decide) fuel
  have hcount : rangeCount 1 n 1 = n.toNat := by
    simp only [rangeCount, Int.natAbs_one, Nat.div_one]
    omega
  have hmax : max n 0 = n := by omega
  have hnn : ¬ n < 0 := by omega
  rw [hcount] at hr
  have hlen : ((List.range (min fuel n.toNat)).map (rangeVal 1 n 1)).length ≤ n.toNat := by
    simp only [List.length_map, List.length_range]
    omega
  constructor
  · rw [times, out_map, hmax, out_take_nonneg n (by omega), hr.1, List.take_of_length_le hlen,
      List.map_map]
    apply List.map_congr_left
    intro i _
    have : (1 : Int) ≤ n := hn
    simp [Function.comp, rangeVal, this]
    rw [Int.add_comm]
  · rw [times, fin_map]
    simp only [take, hnn, ↓reduceIte, hmax]
    rw [(rangeSeq_wf _ _ _ _ _).fin_takeNat, hr.1, hr.2]
    simp only [List.length_map, List.length_range]
    by_cases h : n.toNat ≤ fuel
    · simp [h]
    · simp [h]
      omega

/-- `Times` without its `Take` is not empty for `n < 1`: `Times(0, f)` would
call `f(1)` and `f(0)`, and `Times(-1, f)` would call `f(1)`, `f(0)` and `f(-1)`,
as the range counts down. -/
theorem times_take_needed :
    (timesNoTake 4 0 id).out = [1, 0] ∧ (times 4 0 id).out = [] ∧
      (timesNoTake 4 (-1) id).out = [1, 0, -1] ∧ (times 4 (-1) id).out = [] := by
  decide

/-- `Times` reads nothing and calls `f` for nothing, whatever `n`, until it is
run; and it calls it once for each value it yields, never twice. -/
theorem times_concrete :
    (times 8 3 (fun i => i * 10)).out = [10, 20, 30] ∧ (times 8 3 (fun i => i * 10)).fin = .returned := by
  decide

end Collect
