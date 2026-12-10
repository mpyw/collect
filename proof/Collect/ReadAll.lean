import Collect.Multi
import Collect.Reads

/-!
# `foldDo`: read a source whole, folding what it gives, and then do more

`CrossJoin`, `Union` and `Replace` read `other` whole before they read the
collection. `readAllDo after c` keeps the values in a list, and `foldDo` keeps
what a fold of them makes (`Union` keeps the pairs by key), and then both go
on with `after`, which `readAllThen` makes yield a list. The laws below say
what the loop reads and yields for any `after`; the three methods are
instances.
-/

namespace Collect

open Proc

/-- A loop that reads its source whole and keeps `f` of every value. -/
def foldDo (f : σ → α → σ) (after : σ → Proc β) (c : Proc α) (s : σ) : Proc β :=
  forRange (fun s v => Ctl.cont (f s v)) after c s

theorem readAllDo_eq_foldDo (after : List α → Proc β) (c : Proc α) :
    readAllDo after c = foldDo (fun buf v => buf ++ [v]) after c [] := rfl

theorem fin_foldDo (f : σ → α → σ) (after : σ → Proc β) (c : Proc α) (s : σ) :
    (foldDo f after c s).fin = if c.fin = .returned then (after (c.out.foldl f s)).fin else c.fin := by
  unfold foldDo
  induction c generalizing s with
  | done => simp
  | diverge => simp
  | panic => simp
  | read t k ih => simp only [forRange_read, fin_read, out_read]; exact ih s
  | emit v k ih =>
    simp only [forRange_emit, Ctl.run_cont, fin_emit, out_emit, List.foldl_cons, ih true (f s v)]
    by_cases h : (k true).fin = .returned <;> simp [h]

theorem evs_foldDo (f : σ → α → σ) (after : σ → Proc β) (c : Proc α) (s : σ) :
    (foldDo f after c s).evs = c.tags.map Event.read ++
      (if c.fin = .returned then (after (c.out.foldl f s)).evs else []) := by
  unfold foldDo
  induction c generalizing s with
  | done => simp [tags]
  | diverge => simp [tags, evs]
  | panic => simp [tags, evs]
  | read t k ih =>
    have := ih s
    simp only [forRange_read, tags, fin_read, out_read, List.map_cons, List.cons_append]
    rw [evs]
    exact congrArg (List.cons (Event.read t)) this
  | emit v k ih =>
    simp only [forRange_emit, Ctl.run_cont, tags, fin_emit, out_emit, List.foldl_cons,
      ih true (f s v)]
    by_cases h : (k true).fin = .returned <;> simp [h]

theorem tags_foldDo (f : σ → α → σ) (after : σ → Proc β) (c : Proc α) (s : σ) :
    (foldDo f after c s).tags =
      c.tags ++ (if c.fin = .returned then (after (c.out.foldl f s)).tags else []) := by
  unfold foldDo
  induction c generalizing s with
  | done => simp [tags]
  | diverge => simp [tags]
  | panic => simp [tags]
  | read t k ih =>
    have := ih s
    simp only [forRange_read, tags, fin_read, out_read, List.cons_append]
    exact congrArg (List.cons t) this
  | emit v k ih =>
    simp only [forRange_emit, Ctl.run_cont, tags, fin_emit, out_emit, List.foldl_cons,
      ih true (f s v)]
    by_cases h : (k true).fin = .returned <;> simp [h]

theorem yields_append (l₁ l₂ : List (Event α)) : yields (l₁ ++ l₂) = yields l₁ ++ yields l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e es ih => cases e <;> simp [yields, ih]

theorem yields_map_read (ts : List Nat) : yields (ts.map (fun t => (Event.read t : Event α))) = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [yields] using ih

theorem out_foldDo (f : σ → α → σ) (after : σ → Proc β) (c : Proc α) (s : σ) :
    (foldDo f after c s).out = if c.fin = .returned then (after (c.out.foldl f s)).out else [] := by
  show yields (foldDo f after c s).evs = _
  rw [evs_foldDo, yields_append, yields_map_read]
  split
  · rfl
  · rfl

theorem foldDo_wf (f : σ → α → σ) (after : σ → Proc β) (ha : ∀ s, Wf (after s)) {c : Proc α}
    (hc : Wf c) (s : σ) : Wf (foldDo f after c s) :=
  forRange_wf (fun _ _ => Ctl.Wf.cont) ha hc s

theorem foldl_snoc (l : List α) (s : List α) : l.foldl (fun buf v => buf ++ [v]) s = s ++ l := by
  induction l generalizing s with
  | nil => simp
  | cons v vs ih => simp [ih]

theorem fin_readAllDo (after : List α → Proc β) (c : Proc α) :
    (readAllDo after c).fin = if c.fin = .returned then (after c.out).fin else c.fin := by
  rw [readAllDo_eq_foldDo, fin_foldDo, foldl_snoc]; simp

theorem evs_readAllDo (after : List α → Proc β) (c : Proc α) :
    (readAllDo after c).evs = c.tags.map Event.read ++
      (if c.fin = .returned then (after c.out).evs else []) := by
  rw [readAllDo_eq_foldDo, evs_foldDo, foldl_snoc]; simp

theorem tags_readAllDo (after : List α → Proc β) (c : Proc α) :
    (readAllDo after c).tags = c.tags ++ (if c.fin = .returned then (after c.out).tags else []) := by
  rw [readAllDo_eq_foldDo, tags_foldDo, foldl_snoc]; simp

theorem out_readAllDo (after : List α → Proc β) (c : Proc α) :
    (readAllDo after c).out = if c.fin = .returned then (after c.out).out else [] := by
  rw [readAllDo_eq_foldDo, out_foldDo, foldl_snoc]; simp

theorem readAllDo_wf (after : List α → Proc β) (ha : ∀ buf, Wf (after buf)) {c : Proc α}
    (hc : Wf c) : Wf (readAllDo after c) :=
  forRange_wf (fun _ _ => Ctl.Wf.cont) ha hc []

end Collect
