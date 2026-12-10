import Collect.Multi
import Collect.Cut
import Collect.Protocol
import Collect.Concat

/-!
# `MustCombine`

`MustCombine(keys, values)` loops over the keys and pulls one value for each
(`iter.Pull`), yields the pair, and panics with `ErrLengthMismatch` if the
values run out first or are left over at the end. `defer stop()` stops the
pulled values on every way out: the consumer's `false`, the mismatch panic
and the normal return.

A process that stops, `Wf`, does not panic, so the claim "after `yield`
returned false it returns" is proved for a process that may panic, `WfP`,
which has a leaf for the panic. A run that the consumer stops before the
mismatch returns normally, and a run that does not stop panics, which is
what `ErrLengthMismatch` is.
-/

namespace Collect

open Proc

/-- A process that stops when its consumer says stop, and may panic. -/
inductive WfP : Proc α → Prop
  | done : WfP .done
  | diverge : WfP .diverge
  | panic : WfP .panic
  | read {t : Nat} {k : Proc α} : WfP k → WfP (.read t k)
  | emit {v : α} {k : Bool → Proc α} : k false = .done → WfP (k true) → WfP (.emit v k)

theorem Wf.wfP {p : Proc α} (h : Wf p) : WfP p := by
  induction h with
  | done => exact WfP.done
  | diverge => exact WfP.diverge
  | read _ ih => exact WfP.read ih
  | emit hf _ ih => exact WfP.emit hf ih

/-- Every run of a process that stops is the full run, cut, and a panic
that is in the full run is in the run that is not cut. -/
theorem WfP.run_eq {p : Proc α} (h : WfP p) :
    ∀ a n, p.run a n false = (cutEvs a n p.evs, cutFin a n p.evs p.fin) := by
  induction h with
  | done => intro a n; rfl
  | diverge => intro a n; rfl
  | panic => intro a n; rfl
  | read _ ih => intro a n; simp [run, evs, fin, cutEvs, cutFin, ih]
  | @emit v k hf _ ih =>
    intro a n
    cases hb : a n with
    | true => simp [run, evs, fin, cutEvs, cutFin, hb, ih]
    | false => simp [run, evs, fin, cutEvs, cutFin, hb, hf]

/-! ## The pulled values -/

/-- A pulled sequence that stops: it has not started and stops, or it is at
a `yield` that answers false with a return. -/
inductive PullTame : Pull α → Prop
  | fresh {p : Proc α} : Wf p → PullTame (.fresh p)
  | susp {k : Bool → Proc α} : k false = .done → Wf (k true) → PullTame (.susp k)
  | fin : PullTame .fin

theorem pullRun_wfP {p : Proc α} (hp : Wf p) {f : Option α → Pull α → Proc γ}
    (hf : ∀ u pv, PullTame pv → WfP (f u pv)) : WfP (pullRun p f) := by
  induction hp with
  | done => exact hf none .fin PullTame.fin
  | diverge => exact WfP.diverge
  | read _ ih => exact WfP.read ih
  | emit hf' hk => exact hf _ _ (PullTame.susp hf' hk)

theorem pullNext_wfP {pv : Pull α} (h : PullTame pv) {f : Option α → Pull α → Proc γ}
    (hf : ∀ u pv, PullTame pv → WfP (f u pv)) : WfP (pv.next f) := by
  cases h with
  | fresh hp => exact pullRun_wfP hp hf
  | susp _ hk => exact pullRun_wfP hk hf
  | fin => exact hf none .fin PullTame.fin

/-- `stop()` of a pulled sequence that stops returns at once, with nothing
read: `iter.Pull`'s `stop` has the sequence return from its `yield`. -/
theorem PullTame.stop_done {pv : Pull α} (h : PullTame pv) : pv.stop (.done : Proc γ) = .done := by
  cases h with
  | fresh _ => rfl
  | susp hf _ => simp [Pull.stop, hf, drain]
  | fin => rfl

theorem PullTame.stop_wfP {pv : Pull α} (h : PullTame pv) {rest : Proc γ} (hr : WfP rest) :
    WfP (pv.stop rest) := by
  cases h with
  | fresh _ => exact hr
  | susp hf _ => simpa [Pull.stop, hf, drain] using hr
  | fin => exact hr

theorem mustCombineLoop_wfP {keys : Proc κ} (hk : Wf keys) :
    ∀ {pv : Pull α}, PullTame pv → WfP (mustCombineLoop pv keys) := by
  induction hk with
  | done =>
    intro pv hpv
    refine pullNext_wfP hpv (fun u pv' hpv' => ?_)
    cases u with
    | none => exact WfP.done
    | some _ => exact PullTame.stop_wfP hpv' WfP.panic
  | diverge => intro pv _; exact WfP.diverge
  | read _ ih => intro pv hpv; exact WfP.read (ih hpv)
  | @emit key k hf _ ih =>
    intro pv hpv
    refine pullNext_wfP hpv (fun u pv' hpv' => ?_)
    cases u with
    | none => exact PullTame.stop_wfP hpv' WfP.panic
    | some v =>
      refine WfP.emit ?_ ?_
      · simp [hf, afterBreakThen, PullTame.stop_done hpv']
      · simpa using ih hpv'

/-- `MustCombine` of sources that stop is a process that stops, with a leaf
for the panic: after `yield` returns false it returns, whatever the sources
and the consumer, and the values it pulled are stopped. -/
theorem mustCombine_wfP {keys : Proc κ} {vals : Proc α} (hk : Wf keys) (hv : Wf vals) :
    WfP (mustCombine keys vals) :=
  mustCombineLoop_wfP hk (PullTame.fresh hv)

/-! ## What `MustCombine` yields, and how it ends -/

/-- `ts.foldr`: these reads, and then `x`. -/
def readsThen (ts : List Nat) (x : Proc γ) : Proc γ := ts.foldr (fun t acc => .read t acc) x

theorem out_readsThen (ts : List Nat) (x : Proc γ) : (readsThen ts x).out = x.out := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [readsThen] using ih

theorem fin_readsThen (ts : List Nat) (x : Proc γ) : (readsThen ts x).fin = x.fin := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [readsThen] using ih

theorem tags_readsThen (ts : List Nat) (x : Proc γ) : (readsThen ts x).tags = ts ++ x.tags := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [readsThen, tags] at ih ⊢; exact ih

/-- What a pulled sequence has left to give. -/
def pullRest : Pull α → List α
  | .fresh p => p.out
  | .susp k => (k true).out
  | .fin => []

/-- How the rest of it ends. -/
def pullFin : Pull α → Outcome
  | .fresh p => p.fin
  | .susp k => (k true).fin
  | .fin => .returned

/-- A sequence that stops and returns, run to its next `yield`: the reads up
to it, and then either the end or the next value and where it stopped. -/
theorem pullRun_decomp {p : Proc α} (hp : Wf p) (hf : p.fin = .returned) :
    (p.out = [] ∧ ∃ ts : List Nat, ∀ f : Option α → Pull α → Proc γ,
        pullRun p f = readsThen ts (f none .fin)) ∨
    (∃ (v : α) (vs : List α) (ts : List Nat) (k : Bool → Proc α),
        p.out = v :: vs ∧ k false = .done ∧ Wf (k true) ∧ (k true).out = vs ∧
        (k true).fin = .returned ∧
        ∀ f : Option α → Pull α → Proc γ, pullRun p f = readsThen ts (f (some v) (.susp k))) := by
  induction hp with
  | done => exact Or.inl ⟨rfl, [], fun f => rfl⟩
  | diverge => simp at hf
  | @read t k _ ih =>
    rcases ih (by simpa using hf) with ⟨h1, ts, h2⟩ | ⟨v, vs, ts, k', h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨by simpa using h1, t :: ts, fun f => by simp [pullRun, readsThen, h2 f]⟩
    · exact Or.inr ⟨v, vs, t :: ts, k', by simpa using h1, h2, h3, h4, h5,
        fun f => by simp [pullRun, readsThen, h6 f]⟩
  | @emit v k hk hw _ =>
    exact Or.inr ⟨v, (k true).out, [], k, by simp, hk, hw, rfl, by simpa using hf,
      fun f => rfl⟩

theorem pullNext_decomp {pv : Pull α} (hp : PullTame pv) (hf : pullFin pv = .returned) :
    (pullRest pv = [] ∧ ∃ ts : List Nat, ∀ f : Option α → Pull α → Proc γ,
        pv.next f = readsThen ts (f none .fin)) ∨
    (∃ (v : α) (vs : List α) (ts : List Nat) (k : Bool → Proc α),
        pullRest pv = v :: vs ∧ k false = .done ∧ Wf (k true) ∧ (k true).out = vs ∧
        (k true).fin = .returned ∧
        ∀ f : Option α → Pull α → Proc γ, pv.next f = readsThen ts (f (some v) (.susp k))) := by
  cases hp with
  | fresh hw => exact pullRun_decomp hw hf
  | susp _ hw => exact pullRun_decomp hw hf
  | fin => exact Or.inl ⟨rfl, [], fun f => rfl⟩

theorem mustCombineLoop_all {keys : Proc κ} (hk : Wf keys) (hkf : keys.fin = .returned) :
    ∀ {pv : Pull α}, PullTame pv → pullFin pv = .returned →
      (mustCombineLoop pv keys).out = keys.out.zip (pullRest pv) ∧
      (mustCombineLoop pv keys).fin =
        if keys.out.length = (pullRest pv).length then .returned else .panicked := by
  induction hk with
  | done =>
    intro pv hpv hpf
    rcases pullNext_decomp (γ := κ × α) hpv hpf with
      ⟨h1, ts, h2⟩ | ⟨v, vs, ts, k, h1, h2, h3, h4, h5, h6⟩
    · simp only [mustCombineLoop]
      rw [h2, out_readsThen, fin_readsThen, h1]
      simp
    · simp only [mustCombineLoop]
      rw [h6, out_readsThen, fin_readsThen, h1]
      simp [Pull.stop, h2, drain]
  | diverge => simp at hkf
  | @read t k _ ih =>
    intro pv hpv hpf
    have := ih (by simpa using hkf) hpv hpf
    simp only [mustCombineLoop, out_read, fin_read]
    refine ⟨this.1, ?_⟩
    rw [this.2]
    rfl
  | @emit key k hf hw ih =>
    intro pv hpv hpf
    rcases pullNext_decomp (γ := κ × α) hpv hpf with
      ⟨h1, ts, h2⟩ | ⟨v, vs, ts, k', h1, h2, h3, h4, h5, h6⟩
    · simp only [mustCombineLoop]
      rw [h2, out_readsThen, fin_readsThen, h1]
      simp [Pull.stop]
    · simp only [mustCombineLoop]
      rw [h6, out_readsThen, fin_readsThen, h1]
      have := ih (by simpa using hkf) (PullTame.susp h2 h3) (by simpa [pullFin] using h5)
      simp only [pullRest, h4] at this
      simp only [out_emit, fin_emit, ↓reduceIte, this.1, List.zip_cons_cons, List.length_cons]
      refine ⟨by simp, ?_⟩
      rw [this.2]
      simp

/-- When both sources stop and return: `MustCombine` yields the pairs of the
shorter one's length, in order. -/
theorem out_mustCombine {keys : Proc κ} {vals : Proc α} (hk : Wf keys) (hv : Wf vals)
    (hkf : keys.fin = .returned) (hvf : vals.fin = .returned) :
    (mustCombine keys vals).out = keys.out.zip vals.out :=
  (mustCombineLoop_all hk hkf (PullTame.fresh hv) hvf).1

/-- And ends with the panic `ErrLengthMismatch` if and only if the lengths
differ, whichever is the longer. -/
theorem fin_mustCombine {keys : Proc κ} {vals : Proc α} (hk : Wf keys) (hv : Wf vals)
    (hkf : keys.fin = .returned) (hvf : vals.fin = .returned) :
    (mustCombine keys vals).fin =
      if keys.out.length = vals.out.length then .returned else .panicked :=
  (mustCombineLoop_all hk hkf (PullTame.fresh hv) hvf).2

/-- A consumer that stops at a pair that is yielded is not made to panic by a
mismatch after it: the run returns, and the mismatch is not reached. This is
`defer stop()` and the loop's `return` together. -/
theorem mustCombine_stop_returns {keys : Proc κ} {vals : Proc α} (hk : Wf keys) (hv : Wf vals)
    {j : Nat} (hj : j < (keys.out.zip vals.out).length) (hkf : keys.fin = .returned)
    (hvf : vals.fin = .returned) :
    ((mustCombine keys vals).trace (stopAt j)).2 = .returned := by
  have hw := mustCombine_wfP hk hv
  have h1 := hw.run_eq (stopAt j) 0
  have h2 := cutFin_stopAt j (mustCombine keys vals).evs (mustCombine keys vals).fin 0 (Nat.zero_le _)
  have h3 : (yields (mustCombine keys vals).evs).length = (keys.out.zip vals.out).length := by
    have := out_mustCombine hk hv hkf hvf
    simpa [Proc.out] using congrArg List.length this
  simp only [trace, h1, h2, h3, Nat.sub_zero, hj, ↓reduceIte]

/-! ## Examples: what it reads, and when the values are stopped

A source that reads once more as it is stopped, `closeWith`, shows when
`defer stop()` runs: the read after the consumer's `false` is the stop. -/

/-- The keys and values are read as the pairs are made, not before: a
consumer that stops at the first pair has read one of each. -/
theorem mustCombine_lazy :
    (mustCombine (ofList 0 [1, 2, 3]) (ofList 1 [7, 8, 9])).trace (stopAt 0) =
      ([Event.read 0, Event.read 1, Event.yield (1, 7) false], .returned) := by
  decide

/-- One key and then one value, for each pair. -/
theorem mustCombine_reads_interleaved :
    (mustCombine (ofList 0 [1, 2, 3]) (ofList 1 [7, 8, 9])).tags = [0, 1, 0, 1, 0, 1] := by
  decide

/-- More keys than values: the pairs there are, and then the panic. -/
theorem mustCombine_keys_longer :
    (mustCombine (ofList 0 [1, 2, 3]) (ofList 1 [7, 8])).out = [(1, 7), (2, 8)] ∧
      (mustCombine (ofList 0 [1, 2, 3]) (ofList 1 [7, 8])).fin = .panicked := by
  decide

/-- More values than keys: all the pairs, and then the panic at the end. -/
theorem mustCombine_values_longer :
    (mustCombine (ofList 0 [1, 2]) (ofList 1 [7, 8, 9])).out = [(1, 7), (2, 8)] ∧
      (mustCombine (ofList 0 [1, 2]) (ofList 1 [7, 8, 9])).fin = .panicked := by
  decide

theorem mustCombine_equal :
    (mustCombine (ofList 0 [1, 2]) (ofList 1 [7, 8])).out = [(1, 7), (2, 8)] ∧
      (mustCombine (ofList 0 [1, 2]) (ofList 1 [7, 8])).fin = .returned := by
  decide

/-- The consumer stops: the pulled values are stopped (the closing source
reads once more), and the run returns. -/
theorem mustCombine_stops_values :
    (mustCombine (ofList 0 [1, 2, 3]) (closeWith 1 (ofList 1 [7, 8, 9]))).trace (stopAt 0) =
      ([Event.read 0, Event.read 1, Event.yield (1, 7) false, Event.read 1], .returned) := by
  decide

/-- More values than keys: the values that are left are stopped, and then the
panic goes on. -/
theorem mustCombine_stops_values_on_panic :
    (mustCombine (ofList 0 [1]) (closeWith 1 (ofList 1 [7, 8]))).trace allTrue =
      ([Event.read 0, Event.read 1, Event.yield (1, 7) true, Event.read 1, Event.read 1],
        .panicked) := by
  decide

/-- More keys than values: the values returned, so there is nothing to
stop, and the panic is at once. -/
theorem mustCombine_values_returned_on_panic :
    (mustCombine (ofList 0 [1, 2]) (closeWith 1 (ofList 1 [7]))).trace allTrue =
      ([Event.read 0, Event.read 1, Event.yield (1, 7) true, Event.read 0], .panicked) := by
  decide

/-- The keys panic, and the values are stopped. -/
theorem mustCombine_stops_values_on_key_panic :
    (mustCombine (Proc.read 0 (.emit 1 (fun _ => .read 0 .panic))) (closeWith 1 (ofList 1 [7, 8]))).trace
      allTrue =
      ([Event.read 0, Event.read 1, Event.yield (1, 7) true, Event.read 0, Event.read 1], .panicked) := by
  decide

end Collect
