import Collect.ReadAll
import Collect.Protocol
import Collect.Counter

/-!
# `CrossJoin`

`c.CrossJoin(other)` yields every pair `(t, u)` of a value of `c` and a value
of `other`, with the values of `c` in the outer loop (`cross_join.go:7-22`).
It reads `other` whole first, since the inner loop runs once for each `t`,
and it reads none of `c` when `other` is empty: the `len(others) == 0` guard
makes the loop over `c` not start, which is what lets the call return at once
when `c` never ends.
-/

namespace Collect

open Proc

/-- The loop over `c` of `CrossJoin`, with `others` already read. -/
def crossLoop (others : List β) (c : Proc α) : Proc (α × β) :=
  forRange (fun _ t => Ctl.yieldAll (others.map (fun u => (t, u))) ()) (fun _ => .done) c ()

/-- `crossJoin` is `others := other.All()`, then the guard, then the loop. -/
theorem crossJoin_eq (c : Proc α) (other : Proc β) :
    crossJoin c other =
      readAllDo (fun others => if others = [] then .done else crossLoop others c) other := rfl

theorem crossLoop_wf (others : List β) {c : Proc α} (hc : Wf c) : Wf (crossLoop others c) :=
  forRange_wf (fun _ _ => Ctl.yieldAll_wf _ _) (fun _ => Wf.done) hc ()

/-- After a row that `yield` took, the loop is where its continuation is. -/
theorem yieldAll_run (l : List β) (s : σ) (go : σ → Proc β) (stop : Proc β) :
    ((Ctl.yieldAll l s).run go stop).out = l ++ (go s).out ∧
      ((Ctl.yieldAll l s).run go stop).tags = (go s).tags ∧
      ((Ctl.yieldAll l s).run go stop).fin = (go s).fin := by
  induction l with
  | nil => simp [Ctl.yieldAll]
  | cons u us ih =>
    simp only [Ctl.yieldAll, Ctl.run_emit]
    simp only [out_emit, tags, fin_emit]
    exact ⟨by simp [ih.1], ih.2.1, ih.2.2⟩

theorem crossLoop_all (others : List β) (c : Proc α) :
    (crossLoop others c).out = c.out.flatMap (fun t => others.map (fun u => (t, u))) ∧
      (crossLoop others c).tags = c.tags ∧ (crossLoop others c).fin = c.fin := by
  unfold crossLoop
  induction c with
  | done => simp [tags]
  | diverge => simp [tags]
  | panic => simp [tags]
  | read t k ih => simpa [tags] using ih
  | emit v k ih =>
    simp only [forRange_emit]
    have h := yieldAll_run (others.map (fun u => (v, u))) ()
      (fun s' => forRange (fun _ t => Ctl.yieldAll (others.map (fun u => (t, u))) ())
        (fun _ => .done) (k true) s') (Proc.afterBreak (k false))
    simp only [out_emit, tags, fin_emit]
    refine ⟨?_, ?_, ?_⟩
    · rw [h.1, (ih true).1]; simp
    · rw [h.2.1, (ih true).2.1]
    · rw [h.2.2, (ih true).2.2]

/-! ## What `CrossJoin` yields and reads -/

theorem crossJoin_wf {c : Proc α} {other : Proc β} (hc : Wf c) (ho : Wf other) :
    Wf (crossJoin c other) := by
  rw [crossJoin_eq]
  refine readAllDo_wf _ (fun buf => ?_) ho
  split
  · exact Wf.done
  · exact crossLoop_wf _ hc

theorem crossJoin_stops {c : Proc α} {other : Proc β} (hc : Stops c) (ho : Stops other) :
    Stops (crossJoin c other) :=
  (crossJoin_wf hc.wf ho.wf).stops

/-- The rows, when `other` returns: for each value of `c`, in order, a row for
each value of `other`, in order. The values of `c` are the outer loop. -/
theorem out_crossJoin (c : Proc α) (other : Proc β) :
    (crossJoin c other).out = if other.fin = .returned then
      c.out.flatMap (fun t => other.out.map (fun u => (t, u))) else [] := by
  rw [crossJoin_eq, out_readAllDo]
  split
  · by_cases h : other.out = []
    · simp [h]
    · simp [h, (crossLoop_all _ c).1]
  · rfl

/-- The reads: `other` whole, then `c`; and `c` not at all when `other` is
empty, which is what the guard is for. -/
theorem tags_crossJoin (c : Proc α) (other : Proc β) :
    (crossJoin c other).tags = other.tags ++
      (if other.fin = .returned ∧ other.out ≠ [] then c.tags else []) := by
  rw [crossJoin_eq, tags_readAllDo]
  congr 1
  by_cases hf : other.fin = .returned
  · by_cases h : other.out = []
    · simp [hf, h, tags]
    · simp [hf, h, (crossLoop_all _ c).2.1]
  · simp [hf]

theorem fin_crossJoin (c : Proc α) (other : Proc β) :
    (crossJoin c other).fin = if other.fin = .returned then
      (if other.out = [] then .returned else c.fin) else other.fin := by
  rw [crossJoin_eq, fin_readAllDo]
  by_cases hf : other.fin = .returned
  · by_cases h : other.out = []
    · simp [hf, h]
    · simp [hf, h, (crossLoop_all _ c).2.2]
  · simp [hf]

theorem length_out_crossJoin {c : Proc α} {other : Proc β} (h : other.fin = .returned) :
    (crossJoin c other).out.length = c.out.length * other.out.length := by
  rw [out_crossJoin]
  simp only [h, ↓reduceIte]
  generalize c.out = l
  induction l with
  | nil => simp
  | cons t ts ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- An empty `other` makes `CrossJoin` return having read none of `c`, so a
collection that never ends is no trouble to it. -/
theorem crossJoin_empty_other (c : Proc α) {other : Proc β} (hf : other.fin = .returned)
    (h : other.out = []) :
    (crossJoin c other).tags = other.tags ∧ (crossJoin c other).fin = .returned := by
  rw [tags_crossJoin, fin_crossJoin]
  simp [hf, h]

/-- A source that never returns, and the reads it makes (the harness cuts it
with `diverge`), keep `CrossJoin` from reading `c` at all. -/
theorem crossJoin_other_diverges (c : Proc α) {other : Proc β} (hf : other.fin ≠ .returned) :
    (crossJoin c other).tags = other.tags ∧ (crossJoin c other).fin = other.fin := by
  rw [tags_crossJoin, fin_crossJoin]
  simp [hf]

/-! ## The guard is needed, and the order matters -/

/-- `CrossJoin` as it would be without the guard: the loop over `c` runs even
when `other` is empty, though it yields nothing. -/
def crossJoinUnguarded (c : Proc α) (other : Proc β) : Proc (α × β) :=
  readAllDo (fun others => crossLoop others c) other

/-- Without the guard, `CrossJoin` of an empty `other` and a collection that
never ends reads `c` for ever. With it, it returns at once. -/
theorem crossJoin_guard_needed :
    (crossJoin (endless 0 id 3) (ofList 1 ([] : List Nat))).fin = .returned ∧
      (crossJoinUnguarded (endless 0 id 3) (ofList 1 ([] : List Nat))).fin = .diverged := by
  constructor
  · rw [fin_crossJoin]; simp [ofList_fin, ofList_out]
  · unfold crossJoinUnguarded
    rw [fin_readAllDo, (crossLoop_all _ _).2.2]
    simp [ofList_fin, endless_fin_ne]

/-- `CrossJoin` is not commutative: the rows of `other.CrossJoin(c)` are the
same pairs, turned round, in a different order. -/
theorem crossJoin_not_comm :
    (crossJoin (ofList 0 [1, 2]) (ofList 1 [3, 4])).out ≠
      ((crossJoin (ofList 1 [3, 4]) (ofList 0 [1, 2])).out.map Prod.swap) := by
  rw [out_crossJoin, out_crossJoin]
  simp [ofList_fin, ofList_out]

/-- It reads `other` first, and so the reads come in the other order too. -/
theorem crossJoin_reads_other_first :
    (crossJoin (ofList 0 [1, 2]) (ofList 1 [3, 4])).tags = [1, 1, 0, 0] := by
  rw [tags_crossJoin]
  simp [ofList_fin, ofList_out]
  decide

end Collect
