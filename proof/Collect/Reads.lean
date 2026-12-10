import Collect.Values

/-!
# What each method reads

A source reads once for each value it gives: `read` and then `emit`, as
`slices.Values` and the test's counting source do. `Source` says that, and
that the source stops. Then the values a run reads are the values it
yields, plus the one a method looked at and dropped.

A method's `nreads` is what it reads when its consumer takes everything,
and `Wf.reads_le` says no consumer makes it read more.
-/

namespace Collect

open Proc

/-- A source: it reads a value and then yields it, once for each value,
and it stops. `ofList` and `stream` are sources. -/
inductive Source : Proc α → Prop
  | done : Source .done
  | diverge : Source .diverge
  | step {v : α} {k : Bool → Proc α} : k false = .done → Source (k true) → Source (.read (.emit v k))

theorem Source.wf {p : Proc α} (h : Source p) : Wf p := by
  induction h with
  | done => exact Wf.done
  | diverge => exact Wf.diverge
  | step hf _ ih => exact Wf.read (Wf.emit hf ih)

/-- Each value of a source costs one read. -/
theorem Source.nreads_eq {p : Proc α} (h : Source p) : p.nreads = p.out.length := by
  induction h with
  | done => rfl
  | diverge => rfl
  | step _ _ ih => simp [ih]

theorem ofList_source (l : List α) : Source (ofList l) := by
  induction l with
  | nil => exact Source.done
  | cons v vs ih => exact Source.step (by simp) (by simpa using ih)

theorem stream_source (src : Nat → Option α) : ∀ fuel i, Source (stream src fuel i)
  | 0, i => by
    simp only [stream]
    split
    · exact Source.done
    · exact Source.diverge
  | fuel + 1, i => by
    simp only [stream]
    split
    · exact Source.done
    · exact Source.step (by simp) (by simpa using stream_source src fuel (i + 1))

theorem endless_source (f : Nat → α) (fuel : Nat) : Source (endless f fuel) :=
  stream_source _ _ _

/-- An endless source yields as many values as its fuel lets it read. -/
theorem endless_out_length (f : Nat → α) (fuel : Nat) : (endless f fuel).out.length = fuel := by
  suffices ∀ fuel i, (stream (fun j => some (f j)) fuel i).out.length = fuel from this fuel 0
  intro fuel
  induction fuel with
  | zero => intro i; simp [stream]
  | succ fuel ih => intro i; simp [stream, ih]

theorem endless_fin_ne (f : Nat → α) (fuel : Nat) : (endless f fuel).fin = .diverged := by
  suffices ∀ fuel i, (stream (fun j => some (f j)) fuel i).fin = .diverged from this fuel 0
  intro fuel
  induction fuel with
  | zero => intro i; simp [stream]
  | succ fuel ih => intro i; simp [stream, ih]

theorem ofList_out (l : List α) : (ofList l).out = l := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [ofList, ih]

theorem ofList_nreads (l : List α) : (ofList l).nreads = l.length := by
  rw [(ofList_source l).nreads_eq, ofList_out]

theorem ofList_fin (l : List α) : (ofList l).fin = .returned := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [ofList, ih]

/-! ## The methods that read all of their source -/

theorem map_emit (f : α → β) (v : α) (k : Bool → Proc α) :
    map f (.emit v k) = .emit (f v) (fun b => if b then map f (k true) else (k false).afterBreak) := by
  simp only [map, forRange_emit, Ctl.run_yieldThen]

theorem nreads_map (f : α → β) (c : Proc α) : (map f c).nreads = c.nreads := by
  unfold map
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read k ih => simpa using ih
  | emit v k ih => simp [ih]

theorem fin_map (f : α → β) (c : Proc α) : (map f c).fin = c.fin := by
  unfold map
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read k ih => simpa using ih
  | emit v k ih => simp [ih]

/-- Map's full run is its source's, with the values mapped: the same reads,
in the same places, and the same end. -/
theorem evs_map (f : α → β) (c : Proc α) :
    (map f c).evs = c.evs.map (Event.map f) := by
  unfold map
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read k ih => simp [evs, ih, Event.map]
  | emit v k ih => simp [evs, ih, Event.map]

theorem nreads_filter (keep : α → Bool) (c : Proc α) : (filter keep c).nreads = c.nreads := by
  unfold filter
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read k ih => simpa using ih
  | emit v k ih => by_cases h : keep v = true <;> simp [h, ih]

theorem fin_filter (keep : α → Bool) (c : Proc α) : (filter keep c).fin = c.fin := by
  unfold filter
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read k ih => simpa using ih
  | emit v k ih => by_cases h : keep v = true <;> simp [h, ih]

theorem nreads_skip (n : Int) (c : Proc α) : (skip n c).nreads = c.nreads := by
  unfold skip
  suffices ∀ i : Nat, (forRange (skipBody n) (fun _ => .done) c i).nreads = c.nreads from this 0
  induction c with
  | done => intro i; rfl
  | diverge => intro i; rfl
  | panic => intro i; rfl
  | read k ih => intro i; simpa using ih i
  | emit v k ih =>
    intro i
    by_cases h : (i : Int) < n <;> simp [skipBody, h, ih]

theorem nreads_skipWhile (m : α → Bool) (c : Proc α) : (skipWhile m c).nreads = c.nreads := by
  unfold skipWhile
  suffices ∀ sk, (forRange (skipWhileBody m) (fun _ => .done) c sk).nreads = c.nreads from this true
  induction c with
  | done => intro sk; rfl
  | diverge => intro sk; rfl
  | panic => intro sk; rfl
  | read k ih => intro sk; simpa using ih sk
  | emit v k ih =>
    intro sk
    cases sk with
    | false => simp [skipWhileBody, ih]
    | true => by_cases h : m v = true <;> simp [skipWhileBody, h, ih]

theorem nreads_skipUntil (m : α → Bool) (c : Proc α) : (skipUntil m c).nreads = c.nreads :=
  nreads_skipWhile _ c

/-! ## The methods that read every value first

`readAllThen` reads all of its source before it yields one value. The
theorems below say what that costs a consumer: none that stops can make it
read less, and a source that never returns makes it yield nothing. -/

theorem reads_append (l₁ l₂ : List (Event α)) : reads (l₁ ++ l₂) = reads l₁ + reads l₂ := by
  induction l₁ with
  | nil => simp [reads]
  | cons e es ih => cases e <;> simp [reads, ih]; omega

theorem reads_replicate_read (n : Nat) : reads (List.replicate n (Event.read : Event α)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, reads, ih]

theorem reads_yields (l : List α) : reads (l.map (fun v => Event.yield v true)) = 0 := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [reads, ih]

theorem evs_emitAll (l : List α) : (emitAll l).evs = l.map (fun v => Event.yield v true) := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [emitAll, evs, ih]

theorem fin_emitAll (l : List α) : (emitAll l).fin = .returned := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [emitAll, ih]

theorem nreads_emitAll (l : List α) : (emitAll l).nreads = 0 := by
  simp [nreads, evs_emitAll, reads_yields]

theorem fin_readAllThen (g : List α → List β) (c : Proc α) : (readAllThen g c).fin = c.fin := by
  unfold readAllThen
  suffices ∀ buf : List α,
      (forRange readAllBody (fun buf => emitAll (g buf)) c buf).fin = c.fin from this []
  induction c with
  | done => intro buf; simp [fin_emitAll]
  | diverge => intro buf; simp
  | panic => intro buf; simp
  | read k ih => intro buf; simpa using ih buf
  | emit v k ih => intro buf; simp [readAllBody, ih]

theorem evs_readAllThen (g : List α → List β) (c : Proc α) :
    (readAllThen g c).evs = List.replicate c.nreads Event.read ++
      (if c.fin = .returned then (g c.out).map (fun v => Event.yield v true) else []) := by
  unfold readAllThen
  suffices ∀ buf : List α, (forRange readAllBody (fun buf => emitAll (g buf)) c buf).evs =
      List.replicate c.nreads Event.read ++
        (if c.fin = .returned then (g (buf ++ c.out)).map (fun v => Event.yield v true)
         else []) by simpa using this []
  induction c with
  | done => intro buf; simp [evs_emitAll, nreads, evs, reads]
  | diverge => intro buf; simp [nreads, evs, reads]
  | panic => intro buf; simp [nreads, evs, reads]
  | read k ih =>
    intro buf
    have := ih buf
    simp only [forRange_read, nreads_read, List.replicate_succ, fin_read, out_read, List.cons_append]
    rw [evs]
    exact congrArg (List.cons Event.read) this
  | emit v k ih =>
    intro buf
    simp only [forRange_emit, Ctl.run_cont, readAllBody, nreads_emit, fin_emit, out_emit,
      ih true (buf ++ [v])]
    by_cases h : (k true).fin = .returned <;> simp [h]

theorem nreads_readAllThen (g : List α → List β) (c : Proc α) :
    (readAllThen g c).nreads = c.nreads := by
  show reads (readAllThen g c).evs = reads c.evs
  rw [evs_readAllThen, reads_append, reads_replicate_read]
  split <;> simp [reads_yields, reads, nreads]

theorem cutEvs_replicate_read (a : Nat → Bool) (m n : Nat) (es : List (Event α)) :
    cutEvs a n (List.replicate m Event.read ++ es) = List.replicate m Event.read ++ cutEvs a n es := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, cutEvs, ih]

theorem reads_cutEvs_yields (a : Nat → Bool) (vs : List α) :
    ∀ n, reads (cutEvs a n (vs.map (fun v => Event.yield v true))) = 0 := by
  induction vs with
  | nil => intro n; simp [cutEvs, reads]
  | cons v vs ih =>
    intro n
    simp only [List.map_cons, cutEvs]
    split
    · simp [reads, ih]
    · simp [reads]

theorem cutFin_replicate_read (a : Nat → Bool) (m n : Nat) (o : Outcome) :
    cutFin a n (List.replicate m (Event.read : Event α)) o = o := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [List.replicate_succ, cutFin] using ih

/-- Reads at once: whatever its consumer does, a method that reads every
value first has made its source read every value when the first value
comes. A consumer that stops at the first value saves it nothing. -/
theorem readAllThen_reads_all (g : List α → List β) {c : Proc α} (h : Wf c)
    (hc : c.fin = .returned) (a : Nat → Bool) :
    reads ((readAllThen g c).trace a).1 = c.nreads := by
  have := (readAllThen_wf g h).run_eq a 0
  simp only [trace, this, evs_readAllThen, hc, ↓reduceIte, cutEvs_replicate_read, reads_append,
    reads_replicate_read, reads_cutEvs_yields]
  rfl

/-- And a source that does not return, such as an endless one cut by its
limit, makes it read all it is given and yield nothing, for every consumer:
the run diverges. -/
theorem readAllThen_diverges (g : List α → List β) {c : Proc α} (h : Wf c)
    (hc : c.fin = .diverged) (a : Nat → Bool) :
    yields ((readAllThen g c).trace a).1 = [] ∧ ((readAllThen g c).trace a).2 = .diverged := by
  have := (readAllThen_wf g h).run_eq a 0
  simp only [trace, this, evs_readAllThen, hc, reduceCtorEq, ↓reduceIte, List.append_nil,
    cutEvs_replicate_read, fin_readAllThen, cutFin_replicate_read]
  refine ⟨?_, trivial⟩
  generalize c.nreads = m
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, cutEvs, yields, ih]

/-! ## The methods that stop reading -/

theorem afterBreak_done : (Proc.done : Proc α).afterBreak = (Proc.done : Proc β) := rfl
attribute [simp] afterBreak_done

/-- `Take` reads one value for each it yields, and none past the last. -/
theorem Source.nreads_takeLoop {c : Proc α} (h : Source c) (n : Nat) :
    ∀ i, i < n → (forRange (takeBody n) (fun _ => .done) c i).nreads = min (n - i) c.nreads := by
  induction h with
  | done => intro i _; simp
  | diverge => intro i _; simp
  | @step v k hf _ ih =>
    intro i hi
    by_cases hn : i + 1 = n
    · have : n - i = 1 := by omega
      simp [takeBody, hn, hf, this]
    · have h2 : n - i = (n - (i + 1)) + 1 := by omega
      simp [takeBody, hn, hf, h2, ih (i + 1) (by omega)]

theorem Source.fin_takeLoop {c : Proc α} (h : Source c) (n : Nat) :
    ∀ i, i < n → (forRange (takeBody n) (fun _ => .done) c i).fin =
      if n - i ≤ c.out.length then .returned else c.fin := by
  induction h with
  | done => intro i hi; simp
  | diverge => intro i hi; simp; omega
  | @step v k hf _ ih =>
    intro i hi
    by_cases hn : i + 1 = n
    · have : n - i = 1 := by omega
      simp [takeBody, hn, hf, this]
    · have h2 : n - i = (n - (i + 1)) + 1 := by omega
      have e := ih (i + 1) (by omega)
      simp [takeBody, hn, hf, e, h2]

theorem Source.nreads_takeNat {c : Proc α} (h : Source c) (n : Nat) :
    (takeNat n c).nreads = min n c.nreads := by
  unfold takeNat
  split
  · simp_all
  · unfold takeLoop
    simpa using h.nreads_takeLoop n 0 (by omega)

theorem Source.fin_takeNat {c : Proc α} (h : Source c) (n : Nat) (hn : 0 < n) :
    (takeNat n c).fin = if n ≤ c.out.length then .returned else c.fin := by
  have : ¬ n = 0 := by omega
  simp only [takeNat, this, ↓reduceIte, takeLoop]
  simpa using h.fin_takeLoop n 0 hn

/-- `TakeUntil` reads no value past the first that matches, which it reads
and drops. -/
theorem Source.nreads_takeUntil {c : Proc α} (h : Source c) (m : α → Bool) :
    (takeUntil m c).nreads = min ((c.out.takeWhile (fun v => !m v)).length + 1) c.nreads := by
  unfold takeUntil
  induction h with
  | done => simp
  | diverge => simp
  | @step v k hf _ ih =>
    by_cases hm : m v = true
    · simp [hm, hf]
    · simp only [Bool.not_eq_true] at hm
      simp [hm, hf, ih]

theorem Source.fin_takeUntil {c : Proc α} (h : Source c) (m : α → Bool) :
    (takeUntil m c).fin =
      if (c.out.takeWhile (fun v => !m v)).length < c.out.length then .returned else c.fin := by
  unfold takeUntil
  induction h with
  | done => simp
  | diverge => simp
  | @step v k hf _ ih =>
    by_cases hm : m v = true
    · simp [hm, hf]
    · simp only [Bool.not_eq_true] at hm
      simp [hm, hf, ih]

/-- `TakeWhile` reads no value past the first for which `match` is false. -/
theorem Source.nreads_takeWhile {c : Proc α} (h : Source c) (m : α → Bool) :
    (takeWhile m c).nreads = min ((c.out.takeWhile m).length + 1) c.nreads := by
  simp only [takeWhile, h.nreads_takeUntil]
  simp

/-- `Take(n)` reads at most `n` values, whatever its consumer does. The
source must read once for each value it gives, as `Source` says: a `Filter`
between them reads on until it finds a value, and `Counter.take_reads_past_filter`
is the run that reads more. -/
theorem take_reads_le {c : Proc α} (h : Source c) (n : Nat) (a : Nat → Bool) :
    reads ((takeNat n c).trace a).1 ≤ n := by
  have := (takeNat_wf n h.wf).reads_le a
  rw [h.nreads_takeNat] at this
  exact Nat.le_trans this (Nat.min_le_left _ _)

theorem cutFin_allTrue (es : List (Event α)) (o : Outcome) : ∀ n, cutFin allTrue n es o = o := by
  induction es with
  | nil => intro n; rfl
  | cons e es ih =>
    intro n
    cases e with
    | read => simpa [cutFin] using ih n
    | yield v b => simp [cutFin, allTrue, ih]

theorem cutFin_returned (a : Nat → Bool) (es : List (Event α)) :
    ∀ n, cutFin a n es .returned = .returned := by
  induction es with
  | nil => intro n; rfl
  | cons e es ih =>
    intro n
    cases e with
    | read => simpa [cutFin] using ih n
    | yield v b =>
      simp only [cutFin]
      split
      · exact ih (n + 1)
      · rfl

/-- `Take(n)` of an endless source ends, against every consumer. An
endless source here is one that is read `fuel` times, which a chain that
asks for `n ≤ fuel` values never gets to the end of. -/
theorem take_ends (f : Nat → α) {n fuel : Nat} (hn : 0 < n) (hf : n ≤ fuel) (a : Nat → Bool) :
    ((takeNat n (endless f fuel)).trace a).2 = .returned := by
  have h := endless_source f fuel
  have hw := takeNat_wf n h.wf
  have hfin : (takeNat n (endless f fuel)).fin = .returned := by
    rw [h.fin_takeNat n hn, endless_out_length]
    simp [hf]
  have := hw.run_eq a 0
  simp only [trace, this, hfin]
  exact cutFin_returned a _ 0

/-- And the same source, read through `Map`, does not end: the fuel is
spent and the run diverges, for every fuel. So the endless source is
endless, and `take_ends` is the `Take`'s doing. -/
theorem map_endless_diverges (f : α → β) (g : Nat → α) (fuel : Nat) :
    ((map f (endless g fuel)).trace allTrue).2 = .diverged := by
  have hw := map_wf f (endless_wf g fuel)
  have := hw.run_eq allTrue 0
  simp only [trace, this, fin_map, endless_fin_ne]
  exact cutFin_allTrue _ _ 0

end Collect
