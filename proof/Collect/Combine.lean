import Collect.Chain
import Collect.Multi
import Collect.ReadAll

/-!
# `Combine`: the one multi-source method that reads when it is called

`Combine` calls `All` on its keys and then on its values, so it reads both
whole before it returns, and what it returns reads nothing more. Every other
method of `Multi.lean` is lazy, like the methods of the earlier slices
(`chainCall_reads`), and `Combine` is the one beside `Eager` that is not.
-/

namespace Collect

open Proc

/-- `slices.Collect(c.Seq())`, `all.go:8`, as a call: it reads every value, and
goes on with the list of them. A source that does not return makes the call
read for ever. -/
def Call.readAll : Proc α → List α → (List α → Call β) → Call β
  | .done, buf, f => f buf
  | .diverge, _, _ => .diverge
  | .panic, _, _ => .panic
  | .read t k, buf, f => .read t (Call.readAll k buf f)
  | .emit v k, buf, f => Call.readAll (k true) (buf ++ [v]) f

/-- `Combine(keys, values)`, `combine.go:9-20`: `ks, vs := keys.All(),
values.All()`, an error if `len(ks) != len(vs)`, and otherwise the collection
that yields `ks[i], vs[i]` for each `i`, and reads nothing. -/
def combineCall (keys : Proc κ) (vals : Proc α) : Call (κ × α) :=
  Call.readAll keys [] (fun ks => Call.readAll vals [] (fun vs =>
    if ks.length = vs.length then .ret (emitAll (ks.zip vs)) else .err))

/-- How a call ends: with the collection, or not: `diverged` is a call that
reads for ever, and `err` is the error `Combine` returns. -/
inductive CallEnd (α : Type) where
  | returned : Proc α → CallEnd α
  | diverged : CallEnd α
  | panicked : CallEnd α
  | err : CallEnd α

def Call.final : Call α → CallEnd α
  | .ret c => .returned c
  | .read _ k => k.final
  | .diverge => .diverged
  | .panic => .panicked
  | .err => .err

/-- The reads of a call, as events. -/
def Call.events : Call α → List (Event β)
  | .ret _ => []
  | .read t k => Event.read t :: k.events
  | .diverge => []
  | .panic => []
  | .err => []

/-! ## What `Combine` reads, and what it returns -/

theorem Call.events_readAll (c : Proc α) (buf : List α) (f : List α → Call β) :
    (Call.readAll c buf f).events = (c.tags.map Event.read : List (Event γ)) ++
      (if c.fin = .returned then (f (buf ++ c.out)).events else []) := by
  induction c generalizing buf with
  | done => simp [Call.readAll, tags]
  | diverge => simp [Call.readAll, tags, Call.events]
  | panic => simp [Call.readAll, tags, Call.events]
  | read t k ih =>
    have := ih buf
    simp only [Call.readAll, Call.events, tags, fin_read, out_read, List.map_cons, List.cons_append]
    exact congrArg (List.cons (Event.read t)) this
  | emit v k ih =>
    simp only [Call.readAll, tags, fin_emit, out_emit, ih true (buf ++ [v])]
    by_cases h : (k true).fin = .returned <;> simp [h]

theorem Call.reads_readAll (c : Proc α) (buf : List α) (f : List α → Call β) :
    (Call.readAll c buf f).reads =
      c.tags.length + (if c.fin = .returned then (f (buf ++ c.out)).reads else 0) := by
  induction c generalizing buf with
  | done => simp [Call.readAll, tags]
  | diverge => simp [Call.readAll, tags, Call.reads]
  | panic => simp [Call.readAll, tags, Call.reads]
  | read t k ih =>
    have := ih buf
    simp only [Call.readAll, Call.reads, tags, fin_read, out_read, List.length_cons]
    by_cases h : k.fin = .returned
    · simp only [h, ↓reduceIte] at this ⊢
      omega
    · simp only [h, ↓reduceIte] at this ⊢
      omega
  | emit v k ih =>
    have := ih true (buf ++ [v])
    simp only [Call.readAll, tags, fin_emit, out_emit]
    by_cases h : (k true).fin = .returned
    · simp only [h, ↓reduceIte] at this ⊢
      simpa using this
    · simp only [h, ↓reduceIte] at this ⊢
      exact this

/-- How the call ends: a source that does not return ends it. -/
theorem Call.final_readAll_diverged (c : Proc α) (buf : List α) (f : List α → Call β)
    (h : c.fin = .diverged) : (Call.readAll c buf f).final = .diverged := by
  induction c generalizing buf with
  | done => simp at h
  | diverge => rfl
  | panic => simp at h
  | read t k ih => exact ih buf (by simpa using h)
  | emit v k ih => exact ih true (buf ++ [v]) (by simpa using h)

theorem Call.final_readAll_panicked (c : Proc α) (buf : List α) (f : List α → Call β)
    (h : c.fin = .panicked) : (Call.readAll c buf f).final = .panicked := by
  induction c generalizing buf with
  | done => simp at h
  | diverge => simp at h
  | panic => rfl
  | read t k ih => exact ih buf (by simpa using h)
  | emit v k ih => exact ih true (buf ++ [v]) (by simpa using h)

theorem Call.final_readAll_returned (c : Proc α) (buf : List α) (f : List α → Call β)
    (h : c.fin = .returned) : (Call.readAll c buf f).final = (f (buf ++ c.out)).final := by
  induction c generalizing buf with
  | done => simp [Call.readAll]
  | diverge => simp at h
  | panic => simp at h
  | read t k ih => exact ih buf (by simpa using h)
  | emit v k ih =>
    have := ih true (buf ++ [v]) (by simpa using h)
    show (Call.readAll (k true) (buf ++ [v]) f).final = _
    rw [this]
    simp

/-- `Combine` reads both whole when it is called: the keys, and then the
values. This is the only multi-source method that reads before it is
consumed. -/
theorem combine_events (keys : Proc κ) (vals : Proc α) :
    (combineCall keys vals).events = (keys.tags.map Event.read : List (Event (κ × α))) ++
      (if keys.fin = .returned then (vals.tags.map Event.read : List (Event (κ × α))) else []) := by
  unfold combineCall
  rw [Call.events_readAll]
  by_cases hk : keys.fin = .returned
  · simp only [hk, ↓reduceIte]
    rw [Call.events_readAll]
    by_cases hv : vals.fin = .returned
    · simp only [hv, ↓reduceIte]
      split <;> simp [Call.events]
    · simp [hv]
  · simp [hk]

theorem combine_reads (keys : Proc κ) (vals : Proc α) :
    (combineCall keys vals).reads =
      keys.nreads + (if keys.fin = .returned then vals.nreads else 0) := by
  unfold combineCall
  rw [Call.reads_readAll, nreads_eq_tags]
  by_cases hk : keys.fin = .returned
  · simp only [hk, ↓reduceIte]
    rw [Call.reads_readAll, nreads_eq_tags]
    by_cases hv : vals.fin = .returned
    · simp only [hv, ↓reduceIte]
      split <;> simp [Call.reads]
    · simp [hv]
  · simp [hk]

/-- Where the lazy methods read nothing when called (`chainCall_reads`),
`Combine` has read both its sources: a call of it on lists of three reads six
times. -/
theorem combine_reads_when_called :
    (combineCall (ofList 0 [1, 2, 3]) (ofList 1 [4, 5, 6])).reads = 6 := by
  rw [combine_reads, ofList_nreads, ofList_nreads, ofList_fin]
  rfl

/-- The keys are read first, then the values. -/
theorem combine_reads_keys_first :
    (combineCall (ofList 0 [1, 2]) (ofList 1 [4, 5, 6])).events =
      ([0, 0, 1, 1, 1].map Event.read : List (Event (Nat × Nat))) := by
  rw [combine_events]
  simp [ofList_fin]
  decide

/-- A call that returns the collection, when the lengths are equal; the
collection yields the pairs and reads nothing. -/
theorem combine_returns (keys : Proc κ) (vals : Proc α) (hk : keys.fin = .returned)
    (hv : vals.fin = .returned) (h : keys.out.length = vals.out.length) :
    (combineCall keys vals).final = .returned (emitAll (keys.out.zip vals.out)) := by
  unfold combineCall
  rw [Call.final_readAll_returned _ _ _ hk, Call.final_readAll_returned _ _ _ hv]
  simp [h, Call.final]

/-- `Combine` returns an error if and only if the lengths differ. -/
theorem combine_err (keys : Proc κ) (vals : Proc α) (hk : keys.fin = .returned)
    (hv : vals.fin = .returned) (h : keys.out.length ≠ vals.out.length) :
    (combineCall keys vals).final = .err := by
  unfold combineCall
  rw [Call.final_readAll_returned _ _ _ hk, Call.final_readAll_returned _ _ _ hv]
  simp [h, Call.final]

/-- A source that never returns is read for ever by the call, and the values
are not read if it is the keys. -/
theorem combine_keys_diverge (keys : Proc κ) (vals : Proc α) (hk : keys.fin = .diverged) :
    (combineCall keys vals).final = .diverged ∧ (combineCall keys vals).events = (keys.tags.map Event.read : List (Event (κ × α))) := by
  refine ⟨Call.final_readAll_diverged _ _ _ hk, ?_⟩
  rw [combine_events]
  simp [hk]

/-- The collection a returned call makes reads nothing and stops. -/
theorem combine_collection (ks : List κ) (vs : List α) :
    Wf (emitAll (ks.zip vs)) ∧ (emitAll (ks.zip vs)).nreads = 0 :=
  ⟨emitAll_wf _, nreads_emitAll _⟩

end Collect
