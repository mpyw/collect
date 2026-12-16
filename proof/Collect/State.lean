import Collect.GroupsCalls
import Collect.Sets

/-!
# `Remember`: state that outlives a run

Every proof before this one is about a run against a consumer. `Remember`
keeps state in the collection, so what it promises is about a session: the
runs, one after another, of one collection, each against its own consumer.
"The source is read once, however many times the result is read" is a claim
about a session, and no claim about one run can say it. So the model is a
state (how many reads of the source are done), the process a run is for that
state (`remRun`: the source without those reads), and the state after the run,
which the events of the run decide.

`Partition` was a session too, while it read the source at the first read of
either result. It reads when it is called now, and is a `Call` in
`GroupsCalls.lean`.

Outside the model, and in `INVARIANTS.md` as a hypothesis: the
`runtime.AddCleanup` of `Remember`, which stops a source that no reader is
left for when the collection is garbage collected.
-/

namespace Collect

namespace Proc

/-! ## `Remember` -/

/-- A run of `Remember` when `u` reads of the source are done, `remember.go:19-27`
and `remember.go:66-96`. The loop yields the kept values first, and then
pulls the source on from where it was left. The source is a deterministic
process, so the kept values and the values it would give again are the same,
and what tells the two apart is the reads: the first `u` reads are done, and
the run does not make them again.

`iter.Pull` resumes the source with `true`, so the run never answers false to
the source: it takes the consumer's `false` for its own return, and leaves the
source suspended, which is `k false = done`. -/
def remRun : Nat → Proc α → Proc α
  | _, .done => .done
  | _, .diverge => .diverge
  | _, .panic => .panic
  | u, .read t k => if u = 0 then .read t (remRun 0 k) else remRun (u - 1) k
  | u, .emit v k => .emit v (fun b => if b then remRun u (k true) else .done)

/-- The runs of a session of a `Remember` collection: each against its own
consumer, from `u` reads done. The state after a run is the reads done
before and the reads that run made. -/
def rememberRuns (s : Proc α) : Nat → List (Nat → Bool) → List (List (Event α) × Outcome)
  | _, [] => []
  | u, a :: as =>
    let r := (remRun u s).trace a
    r :: rememberRuns s (u + reads r.1) as

/-! ### The events that a run skips -/

/-- The events of the full run, without the first `u` reads. -/
def dropReads : Nat → List (Event α) → List (Event α)
  | _, [] => []
  | u, .read t :: es => if u = 0 then .read t :: dropReads 0 es else dropReads (u - 1) es
  | u, .yield v b :: es => .yield v b :: dropReads u es

end Proc

open Proc

theorem evs_remRun (s : Proc α) : ∀ u, (remRun u s).evs = dropReads u s.evs := by
  induction s with
  | done => intro u; rfl
  | diverge => intro u; rfl
  | panic => intro u; rfl
  | read t k ih =>
    intro u
    by_cases h : u = 0
    · subst h; simp [remRun, evs, dropReads, ih]
    · simp [remRun, evs, dropReads, h, ih]
  | emit v k ih =>
    intro u
    simp [remRun, evs, dropReads, ih]

theorem fin_remRun (s : Proc α) : ∀ u, (remRun u s).fin = s.fin := by
  induction s with
  | done => intro u; rfl
  | diverge => intro u; rfl
  | panic => intro u; rfl
  | read t k ih =>
    intro u
    by_cases h : u = 0
    · subst h; simp [remRun, fin, ih]
    · simp [remRun, fin, h, ih]
  | emit v k ih => intro u; simp [remRun, fin, ih]

theorem yields_dropReads (u : Nat) (es : List (Event α)) : yields (dropReads u es) = yields es := by
  induction es generalizing u with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | read t =>
      by_cases h : u = 0
      · subst h; simp [dropReads, yields, ih]
      · simp [dropReads, h, yields, ih]
    | yield v b => simp [dropReads, yields, ih]

theorem reads_dropReads (u : Nat) (es : List (Event α)) :
    reads (dropReads u es) = reads es - u := by
  induction es generalizing u with
  | nil => simp [dropReads, reads]
  | cons e es ih =>
    cases e with
    | read t =>
      by_cases h : u = 0
      · subst h; simp [dropReads, reads, ih]
      · simp only [dropReads, h, ↓reduceIte, reads, ih]
        omega
    | yield v b => simp [dropReads, reads, ih]

/-- The values do not depend on how far the source was read: the kept ones
and the pulled ones are the source's own. -/
theorem out_remRun (s : Proc α) (u : Nat) : (remRun u s).out = s.out := by
  simp only [out, evs_remRun, yields_dropReads]

/-- **The reads a run makes** are the source's, less those that are done. -/
theorem nreads_remRun (s : Proc α) (u : Nat) : (remRun u s).nreads = s.nreads - u := by
  simp only [nreads, evs_remRun, reads_dropReads]

theorem tags_remRun (s : Proc α) : ∀ u, (remRun u s).tags = s.tags.drop u := by
  induction s with
  | done => intro u; simp [remRun, tags]
  | diverge => intro u; simp [remRun, tags]
  | panic => intro u; simp [remRun, tags]
  | read t k ih =>
    intro u
    by_cases h : u = 0
    · subst h; simp [remRun, tags, ih]
    · obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
      simp [remRun, tags, ih]
  | emit v k ih => intro u; simp [remRun, tags, ih]

/-- **`Remember` stops**: a run against a consumer that says stop returns, and
does not call `yield` again, for every state and every source that stops. The
source is not answered `false`: it is left suspended. -/
theorem remRun_wf {s : Proc α} (h : Wf s) : ∀ u, Wf (remRun u s) := by
  induction h with
  | done => intro u; exact Wf.done
  | diverge => intro u; exact Wf.diverge
  | @read t p _ ih =>
    intro u
    by_cases h : u = 0
    · subst h; simpa [remRun] using Wf.read (ih 0)
    · simpa [remRun, h] using ih (u - 1)
  | @emit v k hf _ ih =>
    intro u
    simp only [remRun]
    exact Wf.emit (by simp) (by simpa using ih u)

theorem remRun_stops {s : Proc α} (h : Wf s) (u : Nat) : Stops (remRun u s) :=
  (remRun_wf h u).stops

/-! ### What a session reads -/

/-- A run reads at most what is left of the source. -/
theorem remRun_reads_le {s : Proc α} (h : Wf s) (u : Nat) (a : Nat → Bool) :
    reads ((remRun u s).trace a).1 ≤ s.nreads - u := by
  have := (remRun_wf h u).reads_le a
  rwa [nreads_remRun] at this

/-- **The source is read once, over any session.** However many runs there
are, whatever each does, the reads they make together are no more than one
run of the source that takes everything makes. -/
theorem rememberRuns_reads_le {s : Proc α} (h : Wf s) (as : List (Nat → Bool)) :
    ∀ u, u ≤ s.nreads →
      u + ((rememberRuns s u as).map (fun r => reads r.1)).sum ≤ s.nreads := by
  induction as with
  | nil => intro u hu; simpa [rememberRuns] using hu
  | cons a as ih =>
    intro u hu
    have h1 := remRun_reads_le h u a
    have h2 := ih (u + reads ((remRun u s).trace a).1) (by omega)
    simp only [rememberRuns, List.map_cons, List.sum_cons]
    omega

theorem remember_reads_once {s : Proc α} (h : Wf s) (as : List (Nat → Bool)) :
    ((rememberRuns s 0 as).map (fun r => reads r.1)).sum ≤ s.nreads := by
  have := rememberRuns_reads_le h as 0 (Nat.zero_le _)
  omega

theorem dropReads_zero (es : List (Event α)) : dropReads 0 es = es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [dropReads, ih]

/-- **The first run is the source's own run**: with nothing read, `Remember`
yields what the source yields, and reads what it reads, against every
consumer. -/
theorem remember_first_run {s : Proc α} (h : Wf s) (a : Nat → Bool) :
    (remRun 0 s).trace a = s.trace a := by
  have e1 : (remRun 0 s).evs = s.evs := by rw [evs_remRun, dropReads_zero]
  have e2 : (remRun 0 s).fin = s.fin := fin_remRun s 0
  simp only [trace, (remRun_wf h 0).run_eq, h.run_eq, e1, e2]

/-- **A run that took everything leaves nothing to read**: every run after it
reads nothing, against every consumer. -/
theorem remember_after_full_run {s : Proc α} (h : Wf s) {u : Nat} (hu : u ≤ s.nreads)
    (b : Nat → Bool) :
    reads ((remRun (u + reads ((remRun u s).trace allTrue).1) s).trace b).1 = 0 := by
  have h1 : reads ((remRun u s).trace allTrue).1 = s.nreads - u := by
    rw [trace, run_allTrue]
    exact nreads_remRun s u
  have := remRun_reads_le h (u + reads ((remRun u s).trace allTrue).1) b
  omega

/-- The same, for a session of two runs from the start: the first reads what
the source does, and the second reads nothing, whatever it is. -/
theorem remember_second_run_reads_nothing {s : Proc α} (h : Wf s) (b : Nat → Bool) :
    (rememberRuns s 0 [allTrue, b]).map (fun r => reads r.1) = [s.nreads, 0] := by
  have h1 : reads ((remRun 0 s).trace allTrue).1 = s.nreads := by
    rw [trace, run_allTrue]
    have := nreads_remRun s 0
    simp only [Nat.sub_zero] at this
    exact this
  have h2 := remember_after_full_run h (Nat.zero_le _) b
  simp only [rememberRuns, List.map_cons, List.map_nil]
  rw [h1] at h2 ⊢
  simp only [Nat.zero_add] at h2 ⊢
  rw [h2]

/-- Every run yields the source's values, to the consumer that stops at the
`j`th: the same `j + 1` of them on every run, whatever was read before. -/
theorem remember_yields_stopAt {s : Proc α} (h : Wf s) (u j : Nat) :
    yields ((remRun u s).trace (stopAt j)).1 = s.out.take (j + 1) := by
  rw [(remRun_wf h u).yields_stopAt, out_remRun]

theorem remember_outcome_stopAt {s : Proc α} (h : Wf s) (u j : Nat) :
    ((remRun u s).trace (stopAt j)).2 = if j < s.out.length then .returned else s.fin := by
  rw [(remRun_wf h u).outcome_stopAt, out_remRun, fin_remRun]

/-- **`Remember` of `Remember` is `Remember`**: the outer collection pulls
the inner once, and the inner's own run is the source's, so what the outer
does of it is what it does of the source. -/
theorem remRun_remRun (s : Proc α) : ∀ u, remRun u (remRun 0 s) = remRun u s := by
  induction s with
  | done => intro u; rfl
  | diverge => intro u; rfl
  | panic => intro u; rfl
  | read t k ih =>
    intro u
    by_cases h : u = 0
    · subst h; simp [remRun, ih]
    · simp [remRun, h, ih]
  | emit v k ih => intro u; simp [remRun, ih]

/-! ### A source that reads once for each value -/

/-- **The next run's first read is the next value's, and never a re-read.**
For a source that reads once for each value, a run that stops at the `j`th
value, from `u` reads done, reads what is not read yet: the first `j + 1`
values, less the `u` that are. -/
theorem Source.remRun_reads_stopAt {t : Nat} {c : Proc α} (h : Source t c) (u j : Nat) :
    reads ((remRun u c).trace (stopAt j)).1 = min (j + 1) c.out.length - u := by
  suffices ∀ (u n : Nat), n ≤ j →
      reads ((remRun u c).run (stopAt j) n false).1 = min (j - n + 1) c.out.length - u from
    this u 0 (Nat.zero_le _)
  induction h with
  | done => intro u n _; simp [remRun, run, reads, out, evs, yields]
  | diverge => intro u n _; simp [remRun, run, reads, out, evs, yields]
  | @step v k hf hk ih =>
    intro u n hn
    have hlen : (Proc.read t (Proc.emit v k)).out.length = (k true).out.length + 1 := by
      simp [out, evs, yields]
    rw [hlen]
    by_cases hu : u = 0
    · subst hu
      by_cases hnj : n = j
      · subst hnj
        simp [remRun, run, reads, stopAt]
      · have h1 := ih 0 (n + 1) (by omega)
        have h2 : stopAt j n = true := by simp [stopAt, hnj]
        simp [remRun, run, reads, h2, h1]
        omega
    · obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
      by_cases hnj : n = j
      · subst hnj
        simp [remRun, run, reads, stopAt]
      · have h1 := ih u' (n + 1) (by omega)
        have h2 : stopAt j n = true := by simp [stopAt, hnj]
        simp [remRun, run, reads, h2, h1]
        omega

/-- And so the state after it is the farthest value that any run reached. -/
theorem Source.remember_next {t : Nat} {c : Proc α} (h : Source t c) (u j : Nat)
    (hu : u ≤ c.out.length) :
    u + reads ((remRun u c).trace (stopAt j)).1 = max u (min (j + 1) c.out.length) := by
  rw [h.remRun_reads_stopAt]
  omega

/-! ### Remember is not what it is not

`Remember` reads nothing when it is called, which `Eager` does not; and a
collection that did not keep what it read would read the source again. -/

/-- `Remember` is lazy: it makes a collection, and reads nothing. -/
theorem remember_call_reads_nothing (s : Proc α) : (Call.ret (remRun 0 s)).reads = 0 := rfl

/-- A collection that ranges over the source again for each run, as a
collection that did not `Remember` does. -/
def rememberNoKeep (s : Proc α) (as : List (Nat → Bool)) : List (List (Event α) × Outcome) :=
  as.map (fun a => s.trace a)

theorem remember_keeps :
    (rememberRuns (ofList 0 [1, 2, 3]) 0 [allTrue, allTrue]).map (fun r => reads r.1) = [3, 0] ∧
      (rememberNoKeep (ofList 0 [1, 2, 3]) [allTrue, allTrue]).map (fun r => reads r.1) = [3, 3] := by
  decide

/-- `Remember` is not `Eager`: `Eager(c).Take(1)` has read all three values
when it is called, and `Remember(c).Take(1)` has read one when it is run. -/
theorem remember_not_eager :
    (Call.ret (remRun 0 (ofList 0 [1, 2, 3]))).reads = 0 ∧
      (takeNat 1 (remRun 0 (ofList 0 [1, 2, 3]))).nreads = 1 ∧
      (eager (ofList 0 [1, 2, 3])).reads = 3 := by
  refine ⟨rfl, by decide, ?_⟩
  rw [eager_reads, ofList_nreads]; rfl

/-- A session of runs that stop at different places, over a source that reads
once for each value: each reads what the ones before did not. -/
theorem remember_stop_positions :
    (rememberRuns (ofList 0 [1, 2, 3, 4]) 0 [stopAt 1, stopAt 3, stopAt 2, allTrue]).map
      (fun r => reads r.1) = [2, 2, 0, 0] := by
  decide

end Collect
