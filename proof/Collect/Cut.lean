import Collect.Protocol

/-!
# A consumer that stops sees a prefix of the full run

A run against a consumer that answers false at some `yield` is the run
against a consumer that takes everything, cut after that `yield`. This is
what "early stop at every position" means, and it holds for every process
that stops. So what a method yields and reads is settled by its run against
the consumer that takes everything, and the cut says what any other
consumer sees of it.

`out p` is what `p` yields to a consumer that takes everything, and
`nreads p` is what it reads then. A run that is cut reads no more.
-/

namespace Collect

open Proc

namespace Proc

/-- The events of the run against a consumer that takes everything. -/
def evs : Proc α → List (Event α)
  | .done => []
  | .diverge => []
  | .panic => []
  | .read t k => Event.read t :: evs k
  | .emit v k => Event.yield v true :: evs (k true)

/-- How that run ends. -/
def fin : Proc α → Outcome
  | .done => .returned
  | .diverge => .diverged
  | .panic => .panicked
  | .read _ k => fin k
  | .emit _ k => fin (k true)

/-- What `p` yields to a consumer that takes everything. -/
def out (p : Proc α) : List α := yields p.evs

/-- The numbers of the sources it reads, in order, when its consumer takes
everything. -/
def tags : Proc α → List Nat
  | .done => []
  | .diverge => []
  | .panic => []
  | .read t k => t :: tags k
  | .emit _ k => tags (k true)

/-- How many values `p` reads when its consumer takes everything. -/
def nreads (p : Proc α) : Nat := reads p.evs

end Proc

theorem run_allTrue (p : Proc α) : ∀ n, p.run allTrue n false = (p.evs, p.fin) := by
  induction p with
  | done => intro n; rfl
  | diverge => intro n; rfl
  | panic => intro n; rfl
  | read t k ih => intro n; simp [run, evs, fin, ih]
  | emit v k ih => intro n; simp [run, evs, fin, allTrue, ih]

/-- The events a consumer `a` sees, from the full run's: they stop after the
first `yield` that `a` answers false, which is that `yield`. -/
def cutEvs (a : Nat → Bool) : Nat → List (Event α) → List (Event α)
  | _, [] => []
  | n, .read t :: es => .read t :: cutEvs a n es
  | n, .yield v _ :: es => if a n then .yield v true :: cutEvs a (n + 1) es else [.yield v false]

/-- How the run against `a` ends: returned if `a` stopped it, as the full
run does if not. -/
def cutFin (a : Nat → Bool) : Nat → List (Event α) → Outcome → Outcome
  | _, [], o => o
  | n, .read _ :: es, o => cutFin a n es o
  | n, .yield _ _ :: es, o => if a n then cutFin a (n + 1) es o else .returned

/-- Every run of a process that stops is the full run, cut. -/
theorem Wf.run_eq {p : Proc α} (h : Wf p) :
    ∀ a n, p.run a n false = (cutEvs a n p.evs, cutFin a n p.evs p.fin) := by
  induction h with
  | done => intro a n; rfl
  | diverge => intro a n; rfl
  | read _ ih => intro a n; simp [run, evs, fin, cutEvs, cutFin, ih]
  | @emit v k hf _ ih =>
    intro a n
    cases hb : a n with
    | true => simp [run, evs, fin, cutEvs, cutFin, hb, ih]
    | false => simp [run, evs, fin, cutEvs, cutFin, hb, hf]

theorem cutEvs_reads (a : Nat → Bool) (es : List (Event α)) :
    ∀ n, reads (cutEvs a n es) ≤ reads es := by
  induction es with
  | nil => intro n; simp [cutEvs]
  | cons e es ih =>
    intro n
    cases e with
    | read => simp [cutEvs, reads]; exact ih n
    | yield v b =>
      simp only [cutEvs, reads]
      split
      · simp [reads]; exact ih (n + 1)
      · simp [reads]

/-- A run reads no more than the full run: a consumer that stops reads
nothing after it stops. -/
theorem Wf.reads_le {p : Proc α} (h : Wf p) (a : Nat → Bool) :
    reads (p.trace a).1 ≤ p.nreads := by
  have := h.run_eq a 0
  simp only [trace, nreads, this]
  exact cutEvs_reads a _ 0

/-! ## Early stop at every position

A consumer that takes `j` values and stops at the next, `stopAt j`, is the
one the differential test uses for each position `j`. -/

theorem cutEvs_stopAt (j : Nat) (es : List (Event α)) :
    ∀ n, n ≤ j → yields (cutEvs (stopAt j) n es) = (yields es).take (j + 1 - n) := by
  induction es with
  | nil => intro n _; simp [cutEvs, yields]
  | cons e es ih =>
    intro n hn
    cases e with
    | read => simpa [cutEvs, yields] using ih n hn
    | yield v b =>
      by_cases h : n = j
      · subst h; simp [cutEvs, yields, stopAt]
      · have h1 : n < j := by omega
        have h2 : j + 1 - n = (j + 1 - (n + 1)) + 1 := by omega
        simp [cutEvs, yields, stopAt, h, ih (n + 1) h1, h2]

theorem cutFin_stopAt (j : Nat) (es : List (Event α)) (o : Outcome) :
    ∀ n, n ≤ j → cutFin (stopAt j) n es o =
      if j - n < (yields es).length then .returned else o := by
  induction es with
  | nil => intro n _; simp [cutFin, yields]
  | cons e es ih =>
    intro n hn
    cases e with
    | read => simp only [cutFin, yields]; exact ih n hn
    | yield v b =>
      by_cases h : n = j
      · subst h; simp [cutFin, yields, stopAt]
      · have h1 : n < j := by omega
        have hs : stopAt j n = true := by simp [stopAt, h]
        simp only [cutFin, yields, hs, ↓reduceIte, ih (n + 1) h1, List.length_cons]
        by_cases hh : j - (n + 1) < (yields es).length
        · have : j - n < (yields es).length + 1 := by omega
          simp [hh, this]
        · have : ¬ j - n < (yields es).length + 1 := by omega
          simp [hh, this]

/-- Against a consumer that stops at the `j`th value, a process that stops
yields the first `j + 1` of what it yields to one that takes everything. -/
theorem Wf.yields_stopAt {p : Proc α} (h : Wf p) (j : Nat) :
    yields (p.trace (stopAt j)).1 = p.out.take (j + 1) := by
  simp only [trace, h.run_eq, out]
  simpa using cutEvs_stopAt j p.evs 0 (Nat.zero_le _)

/-- And it returns if it was stopped, and ends as it does otherwise. -/
theorem Wf.outcome_stopAt {p : Proc α} (h : Wf p) (j : Nat) :
    (p.trace (stopAt j)).2 = if j < p.out.length then .returned else p.fin := by
  simp only [trace, h.run_eq, out]
  rw [cutFin_stopAt j p.evs p.fin 0 (Nat.zero_le _)]
  by_cases hh : j < (yields p.evs).length <;> simp [hh]

end Collect
