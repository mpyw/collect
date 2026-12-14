import Collect.GroupsCalls
import Collect.Sets

/-!
# `Remember` and `Partition`: state that outlives a run

Every proof before this one is about a run against a consumer. `Remember`
and `Partition` keep state in the collection, so what they promise is about
a session: the runs, one after another, of one collection, each against its
own consumer. "The source is read once, however many times the result is
read" is a claim about a session, and no claim about one run can say it. So
the model of a stateful collection is a state, the process a run is for that
state, and the state after the run, which the events of the run decide.

| Go | State | A run |
| --- | --- | --- |
| `Remember` (`remember.go`) | how many reads of the source are done | `remRun`: the source without those reads |
| `Partition` (`partition.go`) | whether the split has ended | `partitionRun`: `emitAll` of a half, or `readAllThen` |

Outside the model, and in `INVARIANTS.md` as hypotheses: the mutex of
`Partition`, which is for concurrent reads, and the `runtime.AddCleanup` of
`Remember`, which stops a source that no reader is left for when the
collection is garbage collected.
-/

namespace Collect

namespace Proc

/-! ## `Remember` -/

/-- A run of `Remember` when `u` reads of the source are done, `remember.go:19-27`
and `remember.go:63-93`. The loop yields the kept values first, and then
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

/-! ## `Partition` -/

namespace Proc

/-- The values of one half of the split: those that `match` says `sel` of. -/
def half (m : α → Bool) (sel : Bool) (l : List α) : List α := l.filter (fun v => m v == sel)

/-- A run of either result of `Partition`, `partition.go:11-28` and
`partition.go:72-85`: `split()` and then a loop over the kept half. When the
split has ended, it is the loop; if not, it reads the whole source first, and
keeps the halves only when the source returned. The loop is over a half of
what the source yielded, so it is `readAllThen` of the half. -/
def partitionRun (m : α → Bool) (done : Bool) (sel : Bool) (c : Proc α) : Proc α :=
  if done then emitAll (half m sel c.out) else readAllThen (half m sel) c

/-- Whether the split has ended after a run: it has if it had, or if the
source returned. The run's consumer is not in it: the split ends before the
first value is yielded. -/
def partitionNext (done : Bool) (c : Proc α) : Bool := done || decide (c.fin = .returned)

/-- The runs of a session over the two results, each of one result (`true` is
the values that match) against its own consumer, over one state. -/
def partitionRuns (m : α → Bool) (c : Proc α) :
    Bool → List (Bool × (Nat → Bool)) → List (List (Event α) × Outcome)
  | _, [] => []
  | d, (sel, a) :: rs => (partitionRun m d sel c).trace a :: partitionRuns m c (partitionNext d c) rs

end Proc

open Proc

theorem partitionRun_wf (m : α → Bool) (d sel : Bool) {c : Proc α} (h : Wf c) :
    Wf (partitionRun m d sel c) := by
  unfold partitionRun
  split
  · exact emitAll_wf _
  · exact readAllThen_wf _ h

theorem partitionRun_stops (m : α → Bool) (d sel : Bool) {c : Proc α} (h : Wf c) :
    Stops (partitionRun m d sel c) :=
  (partitionRun_wf m d sel h).stops

/-- **The two results are the values `match` says yes to, and no to**, in the
order of the source, for every state, when the source returns. -/
theorem out_partitionRun (m : α → Bool) (d sel : Bool) {c : Proc α} (hc : c.fin = .returned) :
    (partitionRun m d sel c).out = c.out.filter (fun v => m v == sel) := by
  unfold partitionRun
  split
  · simp [half, out_emitAll]
  · rw [out_readAllThen _ c hc]; rfl

/-- The two halves are disjoint, and together the source: a value is in the
one that its answer says, and in no other. -/
theorem partition_covers (m : α → Bool) (l : List α) :
    (half m true l ++ half m false l).Perm l := by
  unfold half
  have : (l.filter (fun v => m v == false)) = l.filter (fun v => !(m v == true)) := by
    apply List.filter_congr
    intro v _
    cases m v <;> rfl
  rw [this]
  exact List.filter_append_perm _ _

theorem partition_disjoint (m : α → Bool) (l : List α) (v : α) :
    ¬ (v ∈ half m true l ∧ v ∈ half m false l) := by
  intro ⟨h1, h2⟩
  simp [half] at h1 h2
  rw [h1.2] at h2
  simp at h2

/-- Each half is the source's values in order: it is a sublist of the source. -/
theorem partition_sublist (m : α → Bool) (sel : Bool) (l : List α) : (half m sel l).Sublist l :=
  List.filter_sublist

/-- Calling `Partition` reads nothing: the split is the first run's. -/
theorem partition_call_reads_nothing (m : α → Bool) (c : Proc α) :
    (Call.ret (partitionRun m false true c)).reads = 0 := rfl

/-- **The first run reads the whole source, whatever its consumer does**, when
the source returns: a consumer that stops at the first value of a half has
the split behind it already. -/
theorem partition_first_run_reads {m : α → Bool} {c : Proc α} (h : Wf c) (hc : c.fin = .returned)
    (sel : Bool) (a : Nat → Bool) :
    reads ((partitionRun m false sel c).trace a).1 = c.nreads := by
  simp only [partitionRun, Bool.false_eq_true, ↓reduceIte]
  exact readAllThen_reads_all _ h hc a

/-- **Later runs read nothing**: either result, against any consumer. -/
theorem partition_done_reads_nothing (m : α → Bool) (c : Proc α) (sel : Bool) (a : Nat → Bool) :
    reads ((partitionRun m true sel c).trace a).1 = 0 := by
  have hw : Wf (partitionRun m true sel c) := by
    simp only [partitionRun, ↓reduceIte]
    exact emitAll_wf _
  have := hw.reads_le a
  simpa [partitionRun, nreads_emitAll] using this

/-- The state after a run of a source that returned: the split has ended. -/
theorem partitionNext_returned (d : Bool) {c : Proc α} (hc : c.fin = .returned) :
    partitionNext d c = true := by
  simp [partitionNext, hc]

/-- A source that does not return keeps nothing: the split has not ended. -/
theorem partitionNext_not_returned {c : Proc α} (hc : c.fin ≠ .returned) :
    partitionNext false c = false := by
  simp [partitionNext, hc]

/-- **The source is read once, over any session of either result**: the first
run reads it all, and every run after reads nothing. -/
theorem partition_session_reads {m : α → Bool} {c : Proc α} (h : Wf c) (hc : c.fin = .returned)
    (rs : List (Bool × (Nat → Bool))) :
    ((partitionRuns m c false rs).map (fun r => reads r.1)).sum =
      if rs = [] then 0 else c.nreads := by
  have rest : ∀ rs : List (Bool × (Nat → Bool)),
      ((partitionRuns m c true rs).map (fun r => reads r.1)).sum = 0 := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      obtain ⟨sel, a⟩ := r
      simp only [partitionRuns, List.map_cons, List.sum_cons, partition_done_reads_nothing]
      have : partitionNext true c = true := by simp [partitionNext]
      rw [this, ih]
  cases rs with
  | nil => rfl
  | cons r rs =>
    obtain ⟨sel, a⟩ := r
    simp only [partitionRuns, List.map_cons, List.sum_cons, partition_first_run_reads h hc,
      partitionNext_returned false hc, rest]
    simp

/-- And the first run is the only one that reads, so reading the second result
after the first costs no read. -/
theorem partition_second_result_free {m : α → Bool} {c : Proc α} (h : Wf c)
    (hc : c.fin = .returned) (a b : Nat → Bool) :
    (partitionRuns m c false [(true, a), (false, b)]).map (fun r => reads r.1) = [c.nreads, 0] := by
  simp only [partitionRuns, List.map_cons, List.map_nil, partition_first_run_reads h hc,
    partitionNext_returned false hc, partition_done_reads_nothing]

/-- A consumer that stops at the first value of the first result still leaves
both halves kept: the second result's run yields all of its half. -/
theorem partition_stop_first_keeps_both {m : α → Bool} {c : Proc α} (h : Wf c)
    (hc : c.fin = .returned) (j : Nat) :
    yields ((partitionRuns m c false [(true, stopAt 0), (false, stopAt j)]).getD 1 ([], .returned)).1 =
      (half m false c.out).take (j + 1) := by
  simp only [partitionRuns, partitionNext_returned false hc, partitionRun, ↓reduceIte,
    List.getD_cons_succ, List.getD_cons_zero]
  rw [(emitAll_wf _).yields_stopAt, out_emitAll]

/-- A source that does not return keeps nothing: every run of either result
reads it again, as far as it goes, and yields nothing. -/
theorem partition_cut_rereads {m : α → Bool} {c : Proc α} (h : Wf c) (hc : c.fin = .diverged)
    (sel : Bool) (a : Nat → Bool) :
    reads ((partitionRun m false sel c).trace a).1 = c.nreads ∧
      yields ((partitionRun m false sel c).trace a).1 = [] ∧
      ((partitionRun m false sel c).trace a).2 = .diverged := by
  have hne : c.fin ≠ .returned := by rw [hc]; decide
  simp only [partitionRun, Bool.false_eq_true, ↓reduceIte]
  have h1 := readAllThen_diverges (half m sel) h hc a
  refine ⟨?_, h1.1, h1.2⟩
  have := (readAllThen_wf (half m sel) h).run_eq a 0
  simp only [trace, this, evs_readAllThen, hne, ↓reduceIte, List.append_nil]
  have e := cutEvs_map_read a c.tags 0 ([] : List (Event α))
  simp only [List.append_nil, cutEvs] at e
  rw [e, reads_map_read, nreads_eq_tags]

/-! ### `Partition` is `Filter` and `Reject`, in values, and not in reads -/

/-- The first result is `Filter(match)` in values, and the second `Reject(match)`,
for a source that returns. -/
theorem partition_values_filter {m : α → Bool} {c : Proc α} (hc : c.fin = .returned) (d : Bool) :
    (partitionRun m d true c).out = (filter m c).out ∧
      (partitionRun m d false c).out = (reject m c).out := by
  refine ⟨?_, ?_⟩
  · rw [out_partitionRun m d true hc, out_filter]
    exact List.filter_congr (fun v _ => by cases m v <;> rfl)
  · rw [out_partitionRun m d false hc, reject, out_filter]
    exact List.filter_congr (fun v _ => by cases m v <;> rfl)

/-- And not in reads: a session that reads both results of `Partition` reads
the source once, and one that reads `Filter(match)` and `Reject(match)` reads it
twice. -/
theorem partition_reads_less_than_filters {m : α → Bool} {c : Proc α} (h : Wf c)
    (hc : c.fin = .returned) (hpos : 0 < c.nreads) :
    ((partitionRuns m c false [(true, allTrue), (false, allTrue)]).map (fun r => reads r.1)).sum <
      reads ((filter m c).trace allTrue).1 + reads ((reject m c).trace allTrue).1 := by
  rw [partition_session_reads h hc]
  have e1 : reads ((filter m c).trace allTrue).1 = c.nreads := by
    rw [trace, run_allTrue]; exact nreads_filter m c
  have e2 : reads ((reject m c).trace allTrue).1 = c.nreads := by
    rw [trace, run_allTrue]; exact nreads_filter _ c
  rw [e1, e2]
  simp
  omega

/-! ### The guard: the split ends only when the source returned -/

/-- `Partition` with the split marked as ended before the source is read, as
a latch set at the start of `split` would. A source cut by its limit then
keeps what it had read, and the next read yields it as if it were all. -/
def partitionRunsEarly (m : α → Bool) (c : Proc α) :
    Bool → List (Bool × (Nat → Bool)) → List (List (Event α) × Outcome)
  | _, [] => []
  | d, (sel, a) :: rs => (partitionRun m d sel c).trace a :: partitionRunsEarly m c true rs

theorem partition_ends_after_read_needed :
    let c : Proc Nat := endless 0 id 3
    let m : Nat → Bool := fun v => v % 2 == 0
    (partitionRuns m c false [(true, allTrue), (true, allTrue)]).map
        (fun r => (reads r.1, yields r.1, r.2)) =
        [(3, [], .diverged), (3, [], .diverged)] ∧
      (partitionRunsEarly m c false [(true, allTrue), (true, allTrue)]).map
        (fun r => (reads r.1, yields r.1, r.2)) =
        [(3, [], .diverged), (0, [0, 2], .returned)] := by
  decide

end Collect
