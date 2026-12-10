import Collect.Buffer

/-!
# A process stops when its consumer says stop

`Stops` is the claim of the roadmap: after `yield` returns false the
function calls it no more, reads no more, and returns. It is stated of the
runs, for every consumer, as Go's runtime sees it: a call of the loop body
after it returned false is a panic.

`Wf` is the same claim in the shape that an induction can use: the branch
of an `emit` for the answer false is `done`. `Wf.stops` is the bridge, so
a theorem that a method keeps `Wf` is a theorem about every run.
-/

namespace Collect

open Proc

/-- What `Stops` asks of one run: it does not panic, and once a `yield`
returned false nothing more happens and the process returns. -/
def Good (r : List (Event α) × Outcome) : Prop :=
  r.2 ≠ .panicked ∧
    ∀ pre v post o, r = (pre ++ Event.yield v false :: post, o) → post = [] ∧ o = .returned

/-- Every run, against every consumer, is `Good`. -/
def Stops (p : Proc α) : Prop := ∀ a, Good (p.trace a)

/-- The structural form of `Stops`: after an answer of false the process is
`done`, which neither reads nor calls `yield`. -/
inductive Wf : Proc α → Prop
  | done : Wf .done
  | diverge : Wf .diverge
  | read {t : Nat} {k : Proc α} : Wf k → Wf (.read t k)
  | emit {v : α} {k : Bool → Proc α} : k false = .done → Wf (k true) → Wf (.emit v k)

theorem Good.read (t : Nat) {r : List (Event α) × Outcome} (h : Good r) :
    Good (Event.read t :: r.1, r.2) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  intro pre v post o he
  cases pre with
  | nil => simp at he
  | cons e pre' =>
    simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at he
    exact h2 pre' v post o (Prod.ext he.1.2 he.2)

theorem Good.yield_true {r : List (Event α) × Outcome} (v : α) (h : Good r) :
    Good (Event.yield v true :: r.1, r.2) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  intro pre v' post o he
  cases pre with
  | nil => simp at he
  | cons e pre' =>
    simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at he
    exact h2 pre' v' post o (Prod.ext he.1.2 he.2)

theorem Good.of_read {t : Nat} {es : List (Event α)} {o : Outcome}
    (h : Good (Event.read t :: es, o)) :
    Good (es, o) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  intro pre v post o' he
  exact h2 (Event.read t :: pre) v post o' (by simp_all)

theorem Good.of_yield_true {es : List (Event α)} {o : Outcome} {v : α}
    (h : Good (Event.yield v true :: es, o)) : Good (es, o) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  intro pre v' post o' he
  exact h2 (Event.yield v true :: pre) v' post o' (by simp_all)

theorem Good.of_yield_false {es : List (Event α)} {o : Outcome} {v : α}
    (h : Good (Event.yield v false :: es, o)) : es = [] ∧ o = .returned :=
  h.2 [] v es o (by simp)

theorem Good.yield_false (v : α) : Good ([Event.yield v false], Outcome.returned) := by
  refine ⟨by simp, ?_⟩
  intro pre v' post o he
  cases pre with
  | nil =>
    simp only [List.nil_append, Prod.mk.injEq, List.cons.injEq] at he
    exact ⟨he.1.2.symm, he.2.symm⟩
  | cons e pre' =>
    simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at he
    exact absurd he.1.2 (by simp)

theorem Wf.good {p : Proc α} (h : Wf p) : ∀ a n, Good (p.run a n false) := by
  induction h with
  | done => intro a n; exact ⟨by simp [run], by simp [run]⟩
  | diverge => intro a n; exact ⟨by simp [run], by simp [run]⟩
  | @read t _ _ ih => intro a n; exact (ih a n).read t
  | @emit v k hf _ ih =>
    intro a n
    cases hb : a n with
    | true =>
      have := (ih a (n + 1)).yield_true v
      simpa [run, hb] using this
    | false =>
      have := Good.yield_false (α := α) v
      simp [run, hb, hf]
      exact this

theorem Wf.stops {p : Proc α} (h : Wf p) : Stops p := fun a => h.good a 0

/-! ## The sources stop -/

theorem ofList_wf (t : Nat) (l : List α) : Wf (ofList t l) := by
  induction l with
  | nil => exact Wf.done
  | cons v vs ih =>
    refine Wf.read (Wf.emit (by simp) ?_)
    simpa using ih

theorem stream_wf (t : Nat) (src : Nat → Option α) : ∀ fuel i, Wf (stream t src fuel i)
  | 0, i => by
    simp only [stream]
    split
    · exact Wf.done
    · exact Wf.diverge
  | fuel + 1, i => by
    simp only [stream]
    split
    · exact Wf.done
    · refine Wf.read (Wf.emit (by simp) ?_)
      simpa using stream_wf t src fuel (i + 1)

theorem endless_wf (t : Nat) (f : Nat → α) (fuel : Nat) : Wf (endless t f fuel) :=
  stream_wf t _ _ _

/-! ## A loop whose body stops when it is told to stops -/

/-- A body that, after `yield` returned false, returns. -/
inductive Ctl.Wf : Ctl β σ → Prop
  | cont {s : σ} : Ctl.Wf (.cont s)
  | brk : Ctl.Wf .brk
  | emit {v : β} {k : Bool → Ctl β σ} : k false = .brk → Ctl.Wf (k true) → Ctl.Wf (.emit v k)

theorem Ctl.run_wf {c : Ctl β σ} {go : σ → Proc β} (h : c.Wf) (hgo : ∀ s, Collect.Wf (go s)) :
    Collect.Wf (c.run go .done) := by
  induction h with
  | cont => exact hgo _
  | brk => exact Collect.Wf.done
  | @emit v k hf _ ih =>
    refine Collect.Wf.emit ?_ ih
    simp [Ctl.run, hf]

theorem Ctl.yieldThen_wf (v : β) (s : σ) : (Ctl.yieldThen v s).Wf :=
  Ctl.Wf.emit (by simp) (by simpa using Ctl.Wf.cont)

/-- A loop over a process that stops stops, when its body stops and what
it does after the source returns stops. This is the one place that "`yield`
returned false, so return" is proved, and every method below is an
instance of it. -/
theorem forRange_wf {body : σ → α → Ctl β σ} {after : σ → Proc β}
    (hb : ∀ s v, (body s v).Wf) (ha : ∀ s, Wf (after s)) {c : Proc α} (hc : Wf c) :
    ∀ s, Wf (forRange body after c s) := by
  induction hc with
  | done => intro s; exact ha s
  | diverge => intro s; exact Wf.diverge
  | read _ ih => intro s; exact Wf.read (ih s)
  | @emit v k hf _ ih =>
    intro s
    simp only [forRange, hf]
    exact Ctl.run_wf (hb s v) ih

end Collect
