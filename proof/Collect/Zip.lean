import Collect.Multi
import Collect.Reads

/-!
# What `Zip2` to `Zip5` do

`Zip` pulls each source with `iter.Pull`, takes one value of each for each row,
and stops every source it pulled on every way out. It pads a source that is
done with the zero value, so it yields as many rows as its longest source. This
file proves, of the model `Proc.zip` of `Multi.lean`:

| Claim | Theorems |
| --- | --- |
| Sources that stop make `Zip` stop, and it reads nothing after `yield` returned false | `zip_wf`, `zip_stops` |
| `Zip` yields the padded transpose of what its sources yield, so its length is the longest, not the shortest | `out_zip`, `length_out_zip`, `zip_length_not_min` |
| `Zip` returns if and only if every source returns, and one that is cut makes `Zip` cut | `zip_returns_iff`, `zip_diverges` |
| The run of `Zip` is round after round: each source that has a value is read once, in order, then the row is yielded | `zip_run`, `zip_trace_cols`, `zip_reads_lockstep` |
| Stopped at row `j`, each source is read `min (j + 1)` of its length times | `zip_reads_stop`, `zip_reads_no_ahead` |
| Stopped at row `j`, the sources that are not done are stopped, last first, and a source that does not read when stopped adds nothing | `zip_stop_cleanup`, `zip_stop_silent`, `zip_stop_order_matters`, `zip_stop_skips_done` |

`zip_run` is the one theorem the rest follows from. It says the run of `Zip`
against any consumer is `zipSpec`, which is the Go loop written by rounds, for
every source that returns. The theorems about reads then compute `zipSpec` for
sources that read once for each value (`src`, of which `ofList` is the case
that closes with nothing, and `closeWith t (ofList t l)` the case that reads
itself once more).
-/

namespace Collect

open Proc

/-! ## `Zip` stops -/

/-- A pulled sequence that stops: before it started it is a process that stops,
and at a `yield` it returns when it is answered false, and goes on as a process
that stops when it is answered true. -/
def PullWf : Pull α → Prop
  | .fresh p => Wf p
  | .susp k => k false = .done ∧ Wf (k true)
  | .fin => True

theorem pullRun_wf {p : Proc α} (h : Wf p) {f : Option α → Pull α → Proc γ}
    (hf : ∀ u p', PullWf p' → Wf (f u p')) : Wf (pullRun p f) := by
  induction h with
  | done => exact hf none .fin trivial
  | diverge => exact Wf.diverge
  | read _ ih => exact Wf.read ih
  | @emit v k hk hk' _ => exact hf (some v) (.susp k) ⟨hk, hk'⟩

theorem Pull.next_wf {p : Pull α} (hp : PullWf p) {f : Option α → Pull α → Proc γ}
    (hf : ∀ u p', PullWf p' → Wf (f u p')) : Wf (p.next f) := by
  cases p with
  | fresh q => exact pullRun_wf hp hf
  | susp k => exact pullRun_wf hp.2 hf
  | fin => exact hf none .fin trivial

theorem PullWf.stop {p : Pull α} (hp : PullWf p) (rest : Proc γ) : p.stop rest = rest := by
  cases p with
  | fresh q => rfl
  | susp k => simp [Pull.stop, hp.1, drain]
  | fin => rfl

theorem stopAll_eq {ps : List (Pull α)} (h : ∀ p ∈ ps, PullWf p) (rest : Proc γ) :
    stopAll ps rest = rest := by
  induction ps generalizing rest with
  | nil => rfl
  | cons p ps ih =>
    simp only [stopAll]
    rw [(h p (by simp)).stop, ih (fun q hq => h q (by simp [hq]))]

theorem pullAll_wf {ps : List (Pull α)} (hps : ∀ p ∈ ps, PullWf p)
    {f : List (Option α) → List (Pull α) → Proc γ}
    (hf : ∀ us ps', (∀ p ∈ ps', PullWf p) → Wf (f us ps')) : Wf (pullAll ps f) := by
  induction ps generalizing f with
  | nil => exact hf [] [] (by simp)
  | cons p ps ih =>
    simp only [pullAll]
    refine Pull.next_wf (hps p (by simp)) (fun u p' hp' => ?_)
    refine ih (fun q hq => hps q (by simp [hq])) (fun us ps' hps' => ?_)
    exact hf (u :: us) (p' :: ps') (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp'
      · exact hps' q hq)

theorem Pull.resume_wf {p : Pull α} {d : Proc α} (hp : PullWf p) (h : p.resume = some d) : Wf d := by
  cases p with
  | fresh q => simp [Pull.resume] at h; subst h; exact hp
  | susp k => simp [Pull.resume] at h; subst h; exact hp.2
  | fin => simp [Pull.resume] at h

theorem zipDrive_wf [Inhabited α] {pad : Nat} {tail : List (Pull α) → Proc (List α)}
    (htail : ∀ ps, (∀ p ∈ ps, PullWf p) → Wf (tail ps)) {d : Proc α} (hd : Wf d) :
    ∀ ps : List (Pull α), (∀ p ∈ ps, PullWf p) → Wf (zipDrive pad tail ps d) := by
  induction hd with
  | done => intro ps hps; exact htail ps hps
  | diverge => intro ps hps; exact Wf.diverge
  | read _ ih => intro ps hps; exact Wf.read (ih ps hps)
  | @emit v k hk _ ih =>
    intro ps hps
    show Wf (pullAll ps _)
    refine pullAll_wf hps (fun us ps' hps' => ?_)
    refine Wf.emit ?_ (by simpa using ih ps' hps')
    simp [hk, drain, stopAll_eq hps']

theorem zipTail_wf [Inhabited α] (pad : Nat) :
    ∀ (n : Nat) (ps : List (Pull α)), (∀ p ∈ ps, PullWf p) → Wf (zipTail pad n ps)
  | 0, _, _ => Wf.done
  | _ + 1, [], _ => Wf.done
  | n + 1, p :: ps, h => by
    have hp : PullWf p := h p (by simp)
    have hps : ∀ q ∈ ps, PullWf q := fun q hq => h q (by simp [hq])
    simp only [zipTail]
    split
    · exact zipTail_wf (pad + 1) n ps hps
    · rename_i d hd
      exact zipDrive_wf (fun ps' hps' => zipTail_wf (pad + 1) n ps' hps') (Pull.resume_wf hp hd) ps hps

/-- `Zip2` to `Zip5` stop: over sources that stop, the loop stops at every
`yield` that is answered false, and it stops every source it pulled that is not
done, by `stop()`, which reads nothing more from a source that stops. -/
theorem zip_wf [Inhabited α] {cs : List (Proc α)} (h : ∀ c ∈ cs, Wf c) : Wf (zip cs) := by
  unfold zip
  refine zipTail_wf 0 _ _ (fun p hp => ?_)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact h c hc

/-- The same, for every consumer: after `yield` returns false `Zip` calls it no
more, reads no more, and returns (P1 for `Zip2` to `Zip5`). -/
theorem zip_stops [Inhabited α] {cs : List (Proc α)} (h : ∀ c ∈ cs, Stops c) : Stops (zip cs) :=
  (zip_wf (fun c hc => (h c hc).wf)).stops


/-! ## What `Zip` runs, round by round

A source is read through what it does first: the reads it makes, the value it
yields, and what it is then in. `zipSpec` is the run of `Zip` written by rounds
instead of by `iter.Pull` states. -/

namespace Proc

/-- The reads a process makes before its first `yield`, or before it ends. -/
def pre : Proc α → List Nat
  | .done => []
  | .diverge => []
  | .panic => []
  | .read t k => t :: pre k
  | .emit _ _ => []

/-- Its first value, if it yields one. -/
def hd : Proc α → Option α
  | .done => none
  | .diverge => none
  | .panic => none
  | .read _ k => hd k
  | .emit v _ => some v

/-- What is left of it after its first value: the process `iter.Pull` goes on
with when it is asked for the next. -/
def rest : Proc α → Proc α
  | .done => .done
  | .diverge => .diverge
  | .panic => .panic
  | .read _ k => rest k
  | .emit _ k => k true

/-- The state `iter.Pull` is in after it has run the process to its first value. -/
def post : Proc α → Pull α
  | .done => .fin
  | .diverge => .fin
  | .panic => .fin
  | .read _ k => post k
  | .emit _ k => .susp k

/-- What a pull state goes on with when it is asked for the next value. -/
def Pull.cur : Pull α → Proc α
  | .fresh p => p
  | .susp k => k true
  | .fin => .done

/-- The reads `ts`, then `q`. -/
def readsThen : List Nat → Proc γ → Proc γ
  | [], q => q
  | t :: ts, q => .read t (readsThen ts q)

/-- The length of the longest of the lists. -/
def maxLen (ls : List (List β)) : Nat := ls.foldr (fun l m => max l.length m) 0

/-- The events of `Zip` of the processes `cs` against the consumer `a`, written
by rounds: `m` rounds are left, `r` rows were yielded, and `pad` sources at the
front were done. A round makes the reads of each source in order, yields a row
with the first value of each source, and the default where it has none, and
asks the consumer. If the consumer answers true the sources are asked for their
next values. If it answers false, each source that was pulled is stopped, last
first. After the last round the sources that are not done are asked once more,
and they end. -/
def zipSpec [Inhabited α] (a : Nat → Bool) (pad : Nat) :
    Nat → Nat → List (Proc α) → List (Event (List α)) × Outcome
  | 0, _, cs => ((cs.flatMap pre).map Event.read, .returned)
  | m + 1, r, cs =>
    let head := (cs.flatMap pre).map Event.read ++
      [Event.yield (List.replicate pad default ++ cs.map (fun c => (hd c).getD default)) (a r)]
    if a r then
      let s := zipSpec a pad m (r + 1) (cs.map rest)
      (head ++ s.1, s.2)
    else
      let s := (stopAll (cs.map post) (Proc.done : Proc (List α))).run a (r + 1) true
      (head ++ s.1, s.2)

end Proc

theorem fin_rest (c : Proc α) : (rest c).fin = c.fin := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa [rest, Proc.fin] using ih
  | emit v k ih => simp [rest, Proc.fin]

theorem hd_eq (c : Proc α) : hd c = c.out.head? := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa [hd, Proc.out, Proc.evs, yields] using ih
  | emit v k ih => simp [hd, Proc.out, Proc.evs, yields]

theorem out_rest (c : Proc α) : (rest c).out = c.out.tail := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa [rest, Proc.out, Proc.evs, yields] using ih
  | emit v k ih => simp [rest, Proc.out, Proc.evs, yields]

theorem cur_post {c : Proc α} (h : c.fin = .returned) : (post c).cur = rest c := by
  induction c with
  | done => rfl
  | diverge => simp [Proc.fin] at h
  | panic => simp [Proc.fin] at h
  | read t k ih => exact ih (by simpa [Proc.fin] using h)
  | emit v k ih => rfl

theorem readsThen_append (l₁ l₂ : List Nat) (q : Proc γ) :
    readsThen (l₁ ++ l₂) q = readsThen l₁ (readsThen l₂ q) := by
  induction l₁ with
  | nil => rfl
  | cons t ts ih => simp [readsThen, ih]

theorem run_readsThen (ts : List Nat) (q : Proc α) (a : Nat → Bool) (n : Nat) (st : Bool) :
    (readsThen ts q).run a n st = (ts.map Event.read ++ (q.run a n st).1, (q.run a n st).2) := by
  induction ts with
  | nil => simp [readsThen]
  | cons t ts ih => simp [readsThen, Proc.run, ih]

/-- A source that returns is pulled by reading, and then by one of two things:
it gives its first value, or it is done. -/
theorem pullRun_returned {p : Proc α} (h : p.fin = .returned)
    (f : Option α → Pull α → Proc γ) :
    pullRun p f = readsThen (pre p) (f (hd p) (post p)) := by
  induction p with
  | done => rfl
  | diverge => simp [Proc.fin] at h
  | panic => simp [Proc.fin] at h
  | read t k ih =>
    simp only [pullRun, pre, hd, post, readsThen]
    rw [ih (by simpa [Proc.fin] using h)]
  | emit v k ih => rfl

theorem Pull.next_eq (p : Pull α) (f : Option α → Pull α → Proc γ) :
    p.next f = pullRun p.cur f := by
  cases p <;> rfl

/-- Pulling every source in order is the reads of each in order, and then the
values and the new states of all of them. -/
theorem pullAll_eq {ps : List (Pull α)} (hps : ∀ p ∈ ps, p.cur.fin = .returned)
    (f : List (Option α) → List (Pull α) → Proc γ) :
    pullAll ps f = readsThen (ps.flatMap (fun p => pre p.cur))
      (f (ps.map (fun p => hd p.cur)) (ps.map (fun p => post p.cur))) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [pullAll, Pull.next_eq]
    rw [pullRun_returned (hps p (by simp))]
    rw [ih (fun q hq => hps q (by simp [hq]))]
    simp [readsThen_append]

theorem maxLen_cons (l : List β) (ls : List (List β)) :
    maxLen (l :: ls) = max l.length (maxLen ls) := rfl

theorem maxLen_tails (ls : List (List β)) : maxLen (ls.map List.tail) = maxLen ls - 1 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, maxLen_cons, ih, List.length_tail]; omega

theorem zipSpec_done [Inhabited α] (a : Nat → Bool) (pad : Nat) :
    ∀ (m r : Nat) (cs : List (Proc α)),
      zipSpec a pad m r (.done :: cs) = zipSpec a (pad + 1) m r cs := by
  intro m
  induction m with
  | zero => intro r cs; simp [zipSpec, pre]
  | succ m ih =>
    intro r cs
    have hrow : List.replicate pad (default : α) ++ default :: (cs.map (fun c => (hd c).getD default)) =
        List.replicate (pad + 1) default ++ cs.map (fun c => (hd c).getD default) := by
      simp [List.replicate_succ']
    simp [zipSpec, pre, hd, rest, post, stopAll, Pull.stop, hrow, ih]

theorem zipSpec_read [Inhabited α] (a : Nat → Bool) (pad : Nat) (t : Nat) (k : Proc α) :
    ∀ (m r : Nat) (cs : List (Proc α)),
      zipSpec a pad m r (.read t k :: cs) =
        (Event.read t :: (zipSpec a pad m r (k :: cs)).1, (zipSpec a pad m r (k :: cs)).2) := by
  intro m r cs
  cases m with
  | zero => simp [zipSpec, pre]
  | succ m =>
    by_cases hr : a r <;> simp [zipSpec, pre, hd, rest, post, hr]


theorem flatMap_pre_cur (ps : List (Pull α)) :
    (ps.map Pull.cur).flatMap pre = ps.flatMap (fun p => pre p.cur) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

theorem maxLen_rest (cs : List (Proc α)) :
    maxLen ((cs.map rest).map Proc.out) = maxLen (cs.map Proc.out) - 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, maxLen_cons, ih, out_rest, List.length_tail]; omega

theorem zipDrive_run [Inhabited α] (a : Nat → Bool) (pad : Nat)
    (tail : List (Pull α) → Proc (List α)) (n : Nat)
    (H : ∀ (ps : List (Pull α)) (r : Nat), ps.length = n → (∀ p ∈ ps, p.cur.fin = .returned) →
      (tail ps).run a r false =
        zipSpec a (pad + 1) (maxLen ((ps.map Pull.cur).map Proc.out)) r (ps.map Pull.cur)) :
    ∀ (d : Proc α), d.fin = .returned → ∀ (ps : List (Pull α)) (r : Nat), ps.length = n →
      (∀ p ∈ ps, p.cur.fin = .returned) →
      (zipDrive pad tail ps d).run a r false =
        zipSpec a pad (maxLen ((d :: ps.map Pull.cur).map Proc.out)) r (d :: ps.map Pull.cur) := by
  intro d
  induction d with
  | done =>
    intro _ ps r hl hps
    have hM : maxLen ((Proc.done :: ps.map Pull.cur).map Proc.out) =
        maxLen ((ps.map Pull.cur).map Proc.out) := by
      simp [maxLen_cons, Proc.out, Proc.evs, yields]
    rw [hM, zipSpec_done]
    exact H ps r hl hps
  | diverge => intro h; simp [Proc.fin] at h
  | panic => intro h; simp [Proc.fin] at h
  | read t k ih =>
    intro h ps r hl hps
    have hk : k.fin = .returned := by simpa [Proc.fin] using h
    have hM : maxLen ((Proc.read t k :: ps.map Pull.cur).map Proc.out) =
        maxLen ((k :: ps.map Pull.cur).map Proc.out) := by
      simp [maxLen_cons, out_read]
    rw [hM, zipSpec_read]
    show (Proc.read t (zipDrive pad tail ps k)).run a r false = _
    simp only [Proc.run]
    rw [ih hk ps r hl hps]
  | emit v k ih =>
    intro h ps r hl hps
    have hk : (k true).fin = .returned := by simpa [Proc.fin] using h
    have hL : zipDrive pad tail ps (.emit v k) =
        readsThen (ps.flatMap (fun p => pre p.cur))
          (.emit (List.replicate pad default ++ v :: (ps.map (fun p => hd p.cur)).map (·.getD default))
            (fun b => if b then zipDrive pad tail (ps.map (fun p => post p.cur)) (k true)
              else stopAll (ps.map (fun p => post p.cur)) (drain (k false) .done))) := by
      simp only [zipDrive]
      rw [pullAll_eq hps]
    have hpos : 0 < maxLen ((Proc.emit v k :: ps.map Pull.cur).map Proc.out) := by
      rw [List.map_cons, maxLen_cons]
      refine Nat.lt_of_lt_of_le ?_ (Nat.le_max_left _ _)
      simp [Proc.out, Proc.evs, yields]
    obtain ⟨m, hm⟩ : ∃ m, maxLen ((Proc.emit v k :: ps.map Pull.cur).map Proc.out) = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hcs : (ps.map (fun p => post p.cur)).map Pull.cur = (ps.map Pull.cur).map rest := by
      simp only [List.map_map]
      exact List.map_congr_left (fun p hp => cur_post (hps p hp))
    have hM : maxLen (((Proc.emit v k :: ps.map Pull.cur).map rest).map Proc.out) = m := by
      rw [maxLen_rest, hm]; rfl
    rw [hm, hL, run_readsThen]
    cases hr : a r with
    | false =>
      simp [zipSpec, Proc.run, hr, pre, hd, post, stopAll, Pull.stop, Function.comp_def, flatMap_pre_cur]
    | true =>
      have ih' := ih true hk (ps.map (fun p => post p.cur)) (r + 1) (by simpa using hl) (by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        rw [cur_post (hps q hq), fin_rest]; exact hps q hq)
      rw [hcs] at ih'
      have hM' : maxLen ((k true :: (ps.map Pull.cur).map rest).map Proc.out) = m := by
        simpa [rest] using hM
      rw [hM'] at ih'
      simp [zipSpec, Proc.run, hr, pre, hd, rest, Function.comp_def, flatMap_pre_cur, ih']


theorem zipTail_cons [Inhabited α] (pad n : Nat) (p : Pull α) (ps : List (Pull α)) :
    zipTail pad (n + 1) (p :: ps) =
      zipDrive pad (fun ps' => zipTail (pad + 1) n ps') ps p.cur := by
  cases p <;> rfl

theorem zipTail_run [Inhabited α] (a : Nat → Bool) :
    ∀ (n pad : Nat) (ps : List (Pull α)) (r : Nat), ps.length = n →
      (∀ p ∈ ps, p.cur.fin = .returned) →
      (zipTail pad n ps).run a r false =
        zipSpec a pad (maxLen ((ps.map Pull.cur).map Proc.out)) r (ps.map Pull.cur) := by
  intro n
  induction n with
  | zero =>
    intro pad ps r hl _
    have : ps = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    simp [zipTail, Proc.run, zipSpec, maxLen]
  | succ n ih =>
    intro pad ps r hl hps
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      rw [zipTail_cons]
      have := zipDrive_run a pad (fun ps' => zipTail (pad + 1) n ps') n
        (fun ps' r' hl' hps' => ih (pad + 1) ps' r' hl' hps') p.cur
        (hps p (by simp)) ps r (by simpa using hl) (fun q hq => hps q (by simp [hq]))
      simpa using this

theorem map_cur_fresh (cs : List (Proc α)) : (cs.map Pull.fresh).map Pull.cur = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, ih]; rfl

/-- Whatever the consumer answers, the run of `Zip` over sources that return is
`zipSpec`: it is round after round, as the Go loop is. -/
theorem zip_run [Inhabited α] {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned)
    (a : Nat → Bool) :
    (zip cs).trace a = zipSpec a 0 (maxLen (cs.map Proc.out)) 0 cs := by
  have hc := map_cur_fresh cs
  have := zipTail_run a cs.length 0 (cs.map Pull.fresh) 0 (by simp) (by
    intro p hp
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hp
    simpa [Pull.cur] using h c hc')
  rw [hc] at this
  exact this


/-! ## What `Zip` yields

Row `i` has value `i` of each source, and the zero value of a source that is
done. So the rows run to the longest source, not the shortest. -/

/-- The rows of the lists `ls`: row `i` holds element `i` of each list, and
`default` of a list that has no element `i`, for every `i` below the length of
the longest. -/
def rows [Inhabited α] (ls : List (List α)) : List (List α) :=
  (List.range (maxLen ls)).map (fun i => ls.map (fun l => l.getD i default))

theorem yields_map_read (ts : List Nat) : yields (ts.map (Event.read : Nat → Event α)) = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [yields, ih]

theorem yields_append (l₁ l₂ : List (Event α)) : yields (l₁ ++ l₂) = yields l₁ ++ yields l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e es ih => cases e <;> simp [yields, ih]

theorem zipSpec_allTrue_fin [Inhabited α] (pad : Nat) :
    ∀ (m r : Nat) (cs : List (Proc α)), (zipSpec allTrue pad m r cs).2 = .returned := by
  intro m
  induction m with
  | zero => intro r cs; simp [zipSpec]
  | succ m ih => intro r cs; simp [zipSpec, allTrue, ih]

theorem zipSpec_allTrue_yields [Inhabited α] (pad : Nat) :
    ∀ (m r : Nat) (cs : List (Proc α)),
      yields (zipSpec allTrue pad m r cs).1 =
        (List.range m).map (fun i => List.replicate pad default ++ cs.map (fun c => c.out.getD i default)) := by
  intro m
  induction m with
  | zero => intro r cs; simp [zipSpec, yields_map_read]
  | succ m ih =>
    intro r cs
    have hrow : cs.map (fun c => (hd c).getD default) = cs.map (fun c => c.out.getD 0 default) := by
      refine List.map_congr_left (fun c _ => ?_)
      rw [hd_eq]; cases c.out <;> simp
    simp only [zipSpec, allTrue, ite_true, yields_append, yields_map_read, ih, List.range_succ_eq_map,
      List.map_cons, List.map_map, hrow, yields, List.nil_append, List.cons_append]
    congr 1
    refine List.map_congr_left (fun i _ => ?_)
    simp only [Function.comp]
    congr 1
    refine List.map_congr_left (fun c _ => ?_)
    simp only [Function.comp, out_rest]
    cases c.out <;> simp

/-- `Zip` of sources that return yields the rows of what they yield, and
returns. -/
theorem zip_returns_rows [Inhabited α] {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned) :
    (zip cs).out = rows (cs.map Proc.out) ∧ (zip cs).fin = .returned := by
  have hr := zip_run h allTrue
  have ht : (zip cs).trace allTrue = ((zip cs).evs, (zip cs).fin) := run_allTrue _ 0
  rw [ht] at hr
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  simp only at h1 h2
  refine ⟨?_, by rw [h2]; exact zipSpec_allTrue_fin _ _ _ _⟩
  simp only [Proc.out, h1, zipSpec_allTrue_yields, rows]
  simp [List.map_map, Function.comp_def]
  intro i _ c _
  rfl

/-- What `Zip` yields: the rows of the lists its sources yield. -/
theorem out_zip [Inhabited α] {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned) :
    (zip cs).out = rows (cs.map Proc.out) :=
  (zip_returns_rows h).1

/-- `Zip` of sources that return returns. -/
theorem fin_zip [Inhabited α] {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned) :
    (zip cs).fin = .returned :=
  (zip_returns_rows h).2


theorem le_maxLen {l : List β} {ls : List (List β)} (h : l ∈ ls) : l.length ≤ maxLen ls := by
  induction ls with
  | nil => simp at h
  | cons m ms ih =>
    rw [maxLen_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxLen_le {ls : List (List β)} {n : Nat} (h : ∀ l ∈ ls, l.length ≤ n) : maxLen ls ≤ n := by
  induction ls with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    rw [maxLen_cons]
    exact Nat.max_le.mpr ⟨h m (by simp), ih (fun l hl => h l (by simp [hl]))⟩

/-- `Zip` yields as many rows as its longest source yields values. -/
theorem length_out_zip [Inhabited α] {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned) :
    (zip cs).out.length = maxLen (cs.map Proc.out) := by
  rw [out_zip h]; simp [rows]

/-- `Zip2` yields the length of the longer of its two sources: `Zip2` pads
the shorter with zero values. -/
theorem length_out_zip₂ [Inhabited α] {c d : Proc α} (hc : c.fin = .returned) (hd : d.fin = .returned) :
    (zip [c, d]).out.length = max c.out.length d.out.length := by
  rw [length_out_zip (by simp [hc, hd])]
  simp [maxLen]

/-- Every source yields no more values than `Zip` yields rows. -/
theorem le_length_out_zip [Inhabited α] {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned)
    {c : Proc α} (hc : c ∈ cs) : c.out.length ≤ (zip cs).out.length := by
  rw [length_out_zip h]
  exact le_maxLen (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- And no more rows than the longest source has values. -/
theorem length_out_zip_le [Inhabited α] {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned)
    {n : Nat} (hn : ∀ c ∈ cs, c.out.length ≤ n) : (zip cs).out.length ≤ n := by
  rw [length_out_zip h]
  exact maxLen_le (fun l hl => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    exact hn c hc)

/-- The plain law "`Zip` yields as many rows as its shortest source" is false:
a source of two values and a source of one give two rows, and the second has
the zero value where the shorter source has none. -/
theorem zip_length_not_min :
    (zip [ofList 0 [1, 2], ofList 1 [3]]).out = [[1, 3], [2, 0]] ∧
    (zip [ofList 0 [1, 2], ofList 1 [3]]).out.length ≠ min [1, 2].length [3].length := by
  have h : ∀ c ∈ [ofList 0 [1, 2], ofList 1 [3]], c.fin = .returned := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ofList_fin _ _
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ofList_fin _ _
      · simp at hc
  have h1 : (zip [ofList 0 [1, 2], ofList 1 [3]]).out = [[1, 3], [2, 0]] := by
    rw [out_zip h]
    simp [ofList_out, rows, maxLen]
    decide
  refine ⟨h1, ?_⟩
  rw [h1]; decide

theorem rows_singleton [Inhabited α] (l : List α) : rows [l] = l.map (fun v => [v]) := by
  apply List.ext_getElem
  · simp [rows, maxLen]
  · intro i h1 h2
    have : i < l.length := by simpa [rows, maxLen] using h1
    simp [rows, maxLen, List.getElem?_eq_getElem this]

/-- `Zip` of one source yields its values, each as a row of one. -/
theorem out_zip_singleton [Inhabited α] {c : Proc α} (h : c.fin = .returned) :
    (zip [c]).out = c.out.map (fun v => [v]) := by
  rw [out_zip (by simpa using h)]
  simpa using rows_singleton c.out


/-! ## `Zip` of a source that does not return

The loop returns only when every source is done. A source that is cut by its
limit (`diverge`) is never done, so the loop is cut too. -/

theorem pullRun_fin {p : Proc α} {f : Option α → Pull α → Proc γ}
    (h : (pullRun p f).fin = .returned) :
    ∃ (u : Option α) (s : Pull α), p.fin = s.cur.fin ∧ (f u s).fin = .returned := by
  induction p with
  | done => exact ⟨none, .fin, rfl, h⟩
  | diverge => simp [pullRun] at h
  | panic => simp [pullRun] at h
  | read t k ih =>
    have h' : (pullRun k f).fin = .returned := by simpa [pullRun, Proc.fin] using h
    obtain ⟨u, s, h1, h2⟩ := ih h'
    exact ⟨u, s, by simpa [Proc.fin] using h1, h2⟩
  | emit v k ih => exact ⟨some v, .susp k, rfl, h⟩

theorem pullAll_fin {ps : List (Pull α)} {f : List (Option α) → List (Pull α) → Proc γ}
    (h : (pullAll ps f).fin = .returned) :
    ∃ (us : List (Option α)) (ps' : List (Pull α)),
      ps.map (fun p => p.cur.fin) = ps'.map (fun p => p.cur.fin) ∧ (f us ps').fin = .returned := by
  induction ps generalizing f with
  | nil => exact ⟨[], [], rfl, h⟩
  | cons p ps ih =>
    simp only [pullAll, Pull.next_eq] at h
    obtain ⟨u, s, h1, h2⟩ := pullRun_fin h
    obtain ⟨us, ps', h3, h4⟩ := ih h2
    exact ⟨u :: us, s :: ps', by simp [h1, h3], h4⟩

theorem zipDrive_fin [Inhabited α] (pad : Nat) (tail : List (Pull α) → Proc (List α)) (n : Nat)
    (H : ∀ ps : List (Pull α), ps.length = n → (tail ps).fin = .returned →
      ∀ p ∈ ps, p.cur.fin = .returned) :
    ∀ (d : Proc α) (ps : List (Pull α)), ps.length = n →
      (zipDrive pad tail ps d).fin = .returned →
      d.fin = .returned ∧ ∀ p ∈ ps, p.cur.fin = .returned := by
  intro d
  induction d with
  | done => intro ps hl h; exact ⟨rfl, H ps hl h⟩
  | diverge => intro ps hl h; simp [zipDrive] at h
  | panic => intro ps hl h; simp [zipDrive] at h
  | read t k ih =>
    intro ps hl h
    have h' : (zipDrive pad tail ps k).fin = .returned := by simpa [zipDrive, Proc.fin] using h
    simpa [Proc.fin] using ih ps hl h'
  | emit v k ih =>
    intro ps hl h
    simp only [zipDrive] at h
    obtain ⟨us, ps', h1, h2⟩ := pullAll_fin h
    have h3 : (zipDrive pad tail ps' (k true)).fin = .returned := by simpa [Proc.fin] using h2
    have hl' : ps'.length = n := by
      have := congrArg List.length h1
      simp at this
      omega
    obtain ⟨h4, h5⟩ := ih true ps' hl' h3
    refine ⟨by simpa [Proc.fin] using h4, ?_⟩
    intro p hp
    have hmem : p.cur.fin ∈ ps'.map (fun p => p.cur.fin) := by
      rw [← h1]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hq'⟩ := List.mem_map.mp hmem
    rw [← hq']; exact h5 q hq

theorem zipTail_fin [Inhabited α] :
    ∀ (n pad : Nat) (ps : List (Pull α)), ps.length = n →
      (zipTail pad n ps).fin = .returned → ∀ p ∈ ps, p.cur.fin = .returned := by
  intro n
  induction n with
  | zero =>
    intro pad ps hl _ p hp
    have : ps = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    simp at hp
  | succ n ih =>
    intro pad ps hl h
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      rw [zipTail_cons] at h
      obtain ⟨h1, h2⟩ := zipDrive_fin pad (fun ps' => zipTail (pad + 1) n ps') n
        (fun ps₁ hl₁ h₁ => ih (pad + 1) ps₁ hl₁ h₁) p.cur ps (by simpa using hl) h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h1
      · exact h2 q hq

/-- `Zip` returns only if every source returns. -/
theorem zip_returns_all [Inhabited α] {cs : List (Proc α)} (h : (zip cs).fin = .returned) :
    ∀ c ∈ cs, c.fin = .returned := by
  intro c hc
  have := zipTail_fin cs.length 0 (cs.map Pull.fresh) (by simp) h (Pull.fresh c)
    (List.mem_map.mpr ⟨c, hc, rfl⟩)
  simpa [Pull.cur] using this

/-- `Zip` returns if and only if every source returns. -/
theorem zip_returns_iff [Inhabited α] {cs : List (Proc α)} :
    (zip cs).fin = .returned ↔ ∀ c ∈ cs, c.fin = .returned :=
  ⟨zip_returns_all, fin_zip⟩

theorem Wf.fin_ne_panicked {p : Proc α} (h : Wf p) : p.fin ≠ .panicked := by
  induction h with
  | done => simp [Proc.fin]
  | diverge => simp [Proc.fin]
  | read _ ih => simpa [Proc.fin] using ih
  | emit _ _ ih => simpa [Proc.fin] using ih

/-- If one source of a `Zip` that stops is cut by its limit and never
returns, `Zip` is cut: it does not return, and it does not panic. -/
theorem zip_diverges [Inhabited α] {cs : List (Proc α)} (hw : ∀ c ∈ cs, Wf c)
    {c : Proc α} (hc : c ∈ cs) (hd : c.fin = .diverged) : (zip cs).fin = .diverged := by
  have hz := zip_wf hw
  cases hf : (zip cs).fin with
  | returned =>
    have := zip_returns_all hf c hc
    rw [hd] at this
    exact absurd this (by decide)
  | diverged => rfl
  | panicked => exact absurd hf hz.fin_ne_panicked


/-! ## `Zip` of sources that read once for each value

`src t close l` is a source of the list `l`, numbered `t`. It reads once for
each value, yields it, and after `yield` returns false it reads the sources
`close` and returns. `ofList t` is the source with nothing to close, and
`closeWith t (ofList t l)` the source that reads itself once more. -/

namespace Proc

/-- A source of the list `l`, numbered `t`: it reads once for each value and
yields it. When its consumer stops it, it reads the sources `close` and
returns. -/
def src (t : Nat) (close : List Nat) : List α → Proc α
  | [] => .done
  | v :: vs => .read t (.emit v (fun b => if b then src t close vs else readsThen close .done))

end Proc

/-- A source for `Zip`: its number, what it reads when it is stopped, and the
values it has left. -/
structure Col (α : Type) where
  tag : Nat
  close : List Nat
  vals : List α

/-- The process of a source. -/
def Col.proc (c : Col α) : Proc α := src c.tag c.close c.vals

/-- The source after it gave its first value. -/
def Col.tail (c : Col α) : Col α := { c with vals := c.vals.tail }

/-- The source after it gave `j` values. -/
def Col.advance (j : Nat) (c : Col α) : Col α := { c with vals := c.vals.drop j }

/-- The numbers of the sources that read in a round, in order: those that have
a value left. -/
def colReads (ss : List (Col α)) : List Nat :=
  (ss.filter (fun c => !c.vals.isEmpty)).map Col.tag

/-- The row of a round: the first value of each source, or `default`. -/
def colRow [Inhabited α] (ss : List (Col α)) : List α :=
  ss.map (fun c => c.vals.headD default)

/-- What the sources read when `Zip` is stopped, in the order they are read:
last source first. Each source that has a value left is stopped, and the
others are done. -/
def cleanup : List (Col α) → List Nat
  | [] => []
  | c :: ss => cleanup ss ++ (if c.vals.isEmpty then [] else c.close)

/-- The events of one round, if the consumer answers `b`. -/
def colRound [Inhabited α] (ss : List (Col α)) (b : Bool) : List (Event (List α)) :=
  (colReads ss).map Event.read ++ [Event.yield (colRow ss) b]

/-- The events of `m` rounds, each taken by the consumer. -/
def colRounds [Inhabited α] : Nat → List (Col α) → List (Event (List α))
  | 0, _ => []
  | m + 1, ss => colRound ss true ++ colRounds m (ss.map Col.tail)

/-- The events of `Zip` of the sources `ss` against the consumer `a`, `m` rounds
from the `r`th: the reads of each round, then its row and the answer, then the
next round if the answer is true, or else what the sources read when stopped. -/
def colRun [Inhabited α] (a : Nat → Bool) : Nat → Nat → List (Col α) → List (Event (List α))
  | 0, _, ss => (colReads ss).map Event.read
  | m + 1, r, ss =>
    (colReads ss).map Event.read ++ Event.yield (colRow ss) (a r) ::
      (if a r then colRun a m (r + 1) (ss.map Col.tail) else (cleanup ss).map Event.read)

theorem src_nil (t : Nat) (cl : List Nat) : (src t cl ([] : List α)) = .done := rfl

theorem pre_src (t : Nat) (cl : List Nat) (l : List α) :
    pre (src t cl l) = if l.isEmpty then [] else [t] := by
  cases l <;> simp [src, pre]

theorem hd_src (t : Nat) (cl : List Nat) (l : List α) : hd (src t cl l) = l.head? := by
  cases l <;> simp [src, hd]

theorem rest_src (t : Nat) (cl : List Nat) (l : List α) : rest (src t cl l) = src t cl l.tail := by
  cases l <;> simp [src, rest]

theorem fin_src (t : Nat) (cl : List Nat) (l : List α) : (src t cl l).fin = .returned := by
  induction l with
  | nil => rfl
  | cons v vs ih => simpa [src] using ih

theorem out_src (t : Nat) (cl : List Nat) (l : List α) : (src t cl l).out = l := by
  induction l with
  | nil => rfl
  | cons v vs ih => simpa [src] using ih

theorem ofList_eq_src (t : Nat) (l : List α) : ofList t l = src t [] l := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [ofList, src, ih, readsThen]

theorem closeWith_ofList (t : Nat) (l : List α) : closeWith t (ofList t l) = src t [t] l := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [ofList, src, closeWith, ih, readsThen]

theorem drain_readsThen (cl : List Nat) (q : Proc γ) :
    drain (readsThen cl (Proc.done : Proc α)) q = readsThen cl q := by
  induction cl with
  | nil => rfl
  | cons t ts ih => simp [readsThen, drain, ih]

theorem stop_post_src (t : Nat) (cl : List Nat) (l : List α) (q : Proc γ) :
    (post (src t cl l)).stop q = if l.isEmpty then q else readsThen cl q := by
  cases l with
  | nil => rfl
  | cons v vs => simp [src, post, Pull.stop, drain_readsThen]

theorem stopAll_cols (ss : List (Col α)) :
    ∀ q : Proc γ, stopAll ((ss.map Col.proc).map post) q = readsThen (cleanup ss) q := by
  induction ss with
  | nil => intro q; rfl
  | cons c ss ih =>
    intro q
    simp only [List.map_cons, stopAll, Col.proc, ih, stop_post_src, cleanup]
    split
    · simp
    · simp [readsThen_append]

theorem flatMap_pre_cols (ss : List (Col α)) : (ss.map Col.proc).flatMap pre = colReads ss := by
  induction ss with
  | nil => rfl
  | cons c ss ih =>
    simp only [List.map_cons, List.flatMap_cons, ih, Col.proc, pre_src]
    by_cases h : c.vals.isEmpty <;> simp [colReads, h]

theorem row_cols [Inhabited α] (ss : List (Col α)) :
    (ss.map Col.proc).map (fun c => (hd c).getD default) = colRow ss := by
  induction ss with
  | nil => rfl
  | cons c ss ih =>
    simp only [List.map_cons, colRow, Col.proc, hd_src] at ih ⊢
    rw [ih]
    cases c.vals <;> simp

theorem rest_cols (ss : List (Col α)) :
    (ss.map Col.proc).map rest = (ss.map Col.tail).map Col.proc := by
  induction ss with
  | nil => rfl
  | cons c ss ih => simp [Col.proc, Col.tail, rest_src, ih]

theorem zipSpec_cols [Inhabited α] (a : Nat → Bool) :
    ∀ (m r : Nat) (ss : List (Col α)),
      zipSpec a 0 m r (ss.map Col.proc) = (colRun a m r ss, .returned) := by
  intro m
  induction m with
  | zero => intro r ss; simp [zipSpec, colRun, flatMap_pre_cols]
  | succ m ih =>
    intro r ss
    cases hr : a r with
    | true =>
      simp only [zipSpec, hr, flatMap_pre_cols, row_cols, rest_cols, ih, colRun, List.replicate_zero,
        List.nil_append, ↓reduceIte]
      simp
    | false =>
      simp only [zipSpec, hr, flatMap_pre_cols, row_cols, colRun, List.replicate_zero,
        List.nil_append, Bool.false_eq_true, ↓reduceIte]
      rw [stopAll_cols, run_readsThen]
      simp [Proc.run]


/-- Against any consumer, `Zip` of sources that read once for each value is
`colRun`: the reads and the row of each round, as long as the consumer takes
the rows, and then what the sources read when they are stopped. -/
theorem zip_trace_cols [Inhabited α] (ss : List (Col α)) (a : Nat → Bool) :
    (zip (ss.map Col.proc)).trace a = (colRun a (maxLen (ss.map Col.vals)) 0 ss, .returned) := by
  have hf : ∀ c ∈ ss.map Col.proc, c.fin = .returned := by
    intro c hc
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    exact fin_src _ _ _
  have hm : (ss.map Col.proc).map Proc.out = ss.map Col.vals := by
    simp only [List.map_map]
    exact List.map_congr_left (fun c _ => out_src _ _ _)
  rw [zip_run hf a, hm, zipSpec_cols]

theorem advance_zero (c : Col α) : c.advance 0 = c := by
  cases c; simp [Col.advance]

theorem map_advance_zero (ss : List (Col α)) : ss.map (Col.advance 0) = ss := by
  induction ss with
  | nil => rfl
  | cons c ss ih => simp [advance_zero, ih]

theorem advance_tail (m : Nat) (c : Col α) : (c.tail).advance m = c.advance (m + 1) := by
  cases c with
  | mk t cl vals => cases vals <;> simp [Col.advance, Col.tail]

theorem colRun_allTrue [Inhabited α] :
    ∀ (m r : Nat) (ss : List (Col α)),
      colRun allTrue m r ss = colRounds m ss ++ (colReads (ss.map (Col.advance m))).map Event.read := by
  intro m
  induction m with
  | zero => intro r ss; simp [colRun, colRounds, map_advance_zero]
  | succ m ih =>
    intro r ss
    simp [colRun, colRounds, colRound, allTrue, ih, List.map_map, Function.comp_def, advance_tail]

theorem colReads_advance_max [Inhabited α] (ss : List (Col α)) :
    colReads (ss.map (Col.advance (maxLen (ss.map Col.vals)))) = [] := by
  unfold colReads
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  have hle : d.vals.length ≤ maxLen (ss.map Col.vals) := le_maxLen (List.mem_map.mpr ⟨d, hd, rfl⟩)
  simp [Col.advance, List.drop_eq_nil_of_le hle]

/-- Zip of sources that read once for each value, against a consumer that takes
every row: round after round, each source that has a value is read once, in
the order of the sources, and then the row is yielded. A source that is done is
not read again. -/
theorem zip_reads_lockstep [Inhabited α] (ss : List (Col α)) :
    (zip (ss.map Col.proc)).trace allTrue = (colRounds (maxLen (ss.map Col.vals)) ss, .returned) := by
  rw [zip_trace_cols, colRun_allTrue, colReads_advance_max]
  simp

theorem colRun_stop [Inhabited α] (j : Nat) :
    ∀ (d m r : Nat) (ss : List (Col α)), r + d = j → d < m →
      colRun (stopAt j) m r ss =
        colRounds d ss ++ colRound (ss.map (Col.advance d)) false ++
          (cleanup (ss.map (Col.advance d))).map Event.read := by
  intro d
  induction d with
  | zero =>
    intro m r ss hr hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have : stopAt j r = false := by simp [stopAt]; omega
    simp [colRun, colRounds, colRound, this, map_advance_zero]
  | succ d ih =>
    intro m r ss hr hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have : stopAt j r = true := by simp [stopAt]; omega
    simp only [colRun, colRounds, colRound, this, ite_true, ih (r := r + 1) (m := m) (ss := ss.map Col.tail) (by omega) (by omega)]
    simp [List.map_map, Function.comp_def, advance_tail]


/-- A consumer that takes `j` rows and refuses the next, over sources that read
once for each value: the rounds `0` to `j - 1` as for a consumer that takes
everything, the reads and row of round `j`, with the answer false, and then
what the sources read when they are stopped. -/
theorem zip_stop_cols [Inhabited α] (ss : List (Col α)) {j : Nat}
    (hj : j < maxLen (ss.map Col.vals)) :
    (zip (ss.map Col.proc)).trace (stopAt j) =
      (colRounds j ss ++ colRound (ss.map (Col.advance j)) false ++
        (cleanup (ss.map (Col.advance j))).map Event.read, .returned) := by
  rw [zip_trace_cols, colRun_stop j j _ 0 ss (by omega) hj]

theorem colRun_congr [Inhabited α] (j : Nat) :
    ∀ (m r : Nat) (ss : List (Col α)), r + m ≤ j → colRun (stopAt j) m r ss = colRun allTrue m r ss := by
  intro m
  induction m with
  | zero => intro r ss _; rfl
  | succ m ih =>
    intro r ss h
    have : stopAt j r = true := by simp [stopAt]; omega
    simp only [colRun, this, allTrue, ite_true]
    rw [ih (r + 1) _ (by omega)]

/-- A consumer that stops after the last row never stops `Zip`. -/
theorem zip_stop_beyond [Inhabited α] (ss : List (Col α)) {j : Nat}
    (hj : maxLen (ss.map Col.vals) ≤ j) :
    (zip (ss.map Col.proc)).trace (stopAt j) = (colRounds (maxLen (ss.map Col.vals)) ss, .returned) := by
  rw [zip_trace_cols, colRun_congr j _ 0 ss (by omega), ← zip_trace_cols (a := allTrue), zip_reads_lockstep]

/-- The numbers of the sources that have more than `j` values, in order. -/
def liveTags (j : Nat) (ss : List (Col α)) : List Nat :=
  (ss.filter (fun c => decide (j < c.vals.length))).map Col.tag

theorem cleanup_closing (j : Nat) (ss : List (Col α)) (hcl : ∀ c ∈ ss, c.close = [c.tag]) :
    cleanup (ss.map (Col.advance j)) = (liveTags j ss).reverse := by
  induction ss with
  | nil => rfl
  | cons c ss ih =>
    have h1 : c.close = [c.tag] := hcl c (by simp)
    have ih' := ih (fun d hd => hcl d (by simp [hd]))
    simp only [List.map_cons, cleanup, ih']
    by_cases h : j < c.vals.length
    · have : ¬ (c.vals.drop j).isEmpty := by simpa [List.isEmpty_iff, List.drop_eq_nil_iff] using h
      simp [liveTags, Col.advance, h, this, h1]
    · have : (c.vals.drop j).isEmpty := by simpa [List.isEmpty_iff, List.drop_eq_nil_iff] using h
      simp [liveTags, Col.advance, h, this]

theorem cleanup_silent (ss : List (Col α)) (hcl : ∀ c ∈ ss, c.close = []) : cleanup ss = [] := by
  induction ss with
  | nil => rfl
  | cons c ss ih =>
    simp [cleanup, hcl c (by simp), ih (fun d hd => hcl d (by simp [hd]))]

/-- When `Zip` is stopped at the row `j`, each source that has more than `j`
values and closes by reading itself once more is read once more, last source
first, and then `Zip` returns. A source that is done is not read. -/
theorem zip_stop_cleanup [Inhabited α] (ss : List (Col α)) (hcl : ∀ c ∈ ss, c.close = [c.tag])
    {j : Nat} (hj : j < maxLen (ss.map Col.vals)) :
    (zip (ss.map Col.proc)).trace (stopAt j) =
      (colRounds j ss ++ colRound (ss.map (Col.advance j)) false ++
        (liveTags j ss).reverse.map Event.read, .returned) := by
  rw [zip_stop_cols ss hj, cleanup_closing j ss hcl]

/-- A source with nothing to close is not read after `Zip` is stopped: the run
ends with the `yield` that was refused (P1 for `Zip`, as `zip_stops` says). -/
theorem zip_stop_silent [Inhabited α] (ss : List (Col α)) (hcl : ∀ c ∈ ss, c.close = [])
    {j : Nat} (hj : j < maxLen (ss.map Col.vals)) :
    (zip (ss.map Col.proc)).trace (stopAt j) =
      (colRounds j ss ++ colRound (ss.map (Col.advance j)) false, .returned) := by
  rw [zip_stop_cols ss hj, cleanup_silent _ (by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hcl d hd)]
  simp


/-! ## How many times each source is read -/

/-- The numbers of the sources that a run reads, in order. -/
def readTags : List (Event α) → List Nat
  | [] => []
  | .read t :: es => t :: readTags es
  | .yield _ _ :: es => readTags es

theorem readTags_append (l₁ l₂ : List (Event α)) :
    readTags (l₁ ++ l₂) = readTags l₁ ++ readTags l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e es ih => cases e <;> simp [readTags, ih]

theorem readTags_map_read (ts : List Nat) : readTags (ts.map (Event.read : Nat → Event α)) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [readTags, ih]

theorem colReads_cons (c : Col α) (ss : List (Col α)) :
    colReads (c :: ss) = (if c.vals.isEmpty then [] else [c.tag]) ++ colReads ss := by
  by_cases h : c.vals.isEmpty <;> simp [colReads, h]

theorem mem_colReads {ss : List (Col α)} {t : Nat} (h : t ∈ colReads ss) : t ∈ ss.map Col.tag := by
  simp only [colReads, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨c, ⟨hc, _⟩, rfl⟩ := h
  exact ⟨c, hc, rfl⟩

theorem count_colReads (ss : List (Col α)) (hnd : (ss.map Col.tag).Nodup) {c : Col α}
    (hc : c ∈ ss) : (colReads ss).count c.tag = if c.vals.isEmpty then 0 else 1 := by
  induction ss with
  | nil => simp at hc
  | cons d ss ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    rcases List.mem_cons.mp hc with rfl | hc
    · have h0 : (colReads ss).count c.tag = 0 :=
        List.count_eq_zero_of_not_mem (fun h => hnot (mem_colReads h))
      by_cases h : c.vals.isEmpty <;> simp [colReads_cons, h, h0]
    · have hne : d.tag ≠ c.tag := fun h => hnot (h ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)
      have := ih hnd' hc
      by_cases h : d.vals.isEmpty <;> simp [colReads_cons, h, this, hne]

theorem count_colRound [Inhabited α] (ss : List (Col α)) (b : Bool) (hnd : (ss.map Col.tag).Nodup)
    {c : Col α} (hc : c ∈ ss) :
    (readTags (colRound ss b)).count c.tag = if c.vals.isEmpty then 0 else 1 := by
  simp [colRound, readTags_append, readTags_map_read, readTags, count_colReads ss hnd hc]

theorem count_colRounds [Inhabited α] :
    ∀ (j : Nat) (ss : List (Col α)), (ss.map Col.tag).Nodup → ∀ {c : Col α}, c ∈ ss →
      (readTags (colRounds j ss)).count c.tag = min j c.vals.length := by
  intro j
  induction j with
  | zero => intro ss _ c _; simp [colRounds, readTags]
  | succ j ih =>
    intro ss hnd c hc
    have hnd' : ((ss.map Col.tail).map Col.tag).Nodup := by
      simpa [List.map_map, Function.comp_def, Col.tail] using hnd
    have h1 := ih (ss.map Col.tail) hnd' (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [colRounds, readTags_append, List.count_append, count_colRound ss true hnd hc]
    simp only [Col.tail] at h1
    rw [h1]
    by_cases h : c.vals.isEmpty
    · simp [List.isEmpty_iff.mp h]
    · have : 0 < c.vals.length := by simpa [List.isEmpty_iff, List.length_pos_iff] using h
      simp [h, List.length_tail]; omega


theorem map_advance_tag (j : Nat) (ss : List (Col α)) :
    (ss.map (Col.advance j)).map Col.tag = ss.map Col.tag := by
  simp [List.map_map, Function.comp_def, Col.advance]

/-- Each source of `Zip` is read exactly as many times as it has values among
the rows `0` to `j`, when the consumer stops at row `j`: `min (j + 1)` of its
length. The sources have different numbers, and none of them reads when it is
stopped. -/
theorem zip_reads_stop [Inhabited α] (ss : List (Col α)) (hnd : (ss.map Col.tag).Nodup)
    (hcl : ∀ c ∈ ss, c.close = []) {c : Col α} (hc : c ∈ ss) (j : Nat) :
    (readTags ((zip (ss.map Col.proc)).trace (stopAt j)).1).count c.tag =
      min (j + 1) c.vals.length := by
  by_cases hj : j < maxLen (ss.map Col.vals)
  · rw [zip_stop_silent ss hcl hj]
    simp only [readTags_append, List.count_append]
    have hadv : (ss.map (Col.advance j)).map Col.tag |>.Nodup := by rw [map_advance_tag]; exact hnd
    have hcr : (readTags (colRound (ss.map (Col.advance j)) false)).count c.tag =
        if (c.advance j).vals.isEmpty then 0 else 1 :=
      count_colRound _ false hadv (c := c.advance j) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [count_colRounds j ss hnd hc, hcr]
    by_cases h : j < c.vals.length
    · have : ¬ (c.vals.drop j).isEmpty := by simpa [List.isEmpty_iff, List.drop_eq_nil_iff] using h
      simp [Col.advance, this]; omega
    · have : (c.vals.drop j).isEmpty := by simpa [List.isEmpty_iff, List.drop_eq_nil_iff] using h
      simp [Col.advance, this]; omega
  · have hj' : maxLen (ss.map Col.vals) ≤ j := by omega
    have hle : c.vals.length ≤ maxLen (ss.map Col.vals) :=
      le_maxLen (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [zip_stop_beyond ss hj', count_colRounds _ ss hnd hc]
    omega

/-- `Zip` never reads a value past the row it is stopped at: each source is read
at most `j + 1` times. -/
theorem zip_reads_no_ahead [Inhabited α] (ss : List (Col α)) (hnd : (ss.map Col.tag).Nodup)
    (hcl : ∀ c ∈ ss, c.close = []) {c : Col α} (hc : c ∈ ss) (j : Nat) :
    (readTags ((zip (ss.map Col.proc)).trace (stopAt j)).1).count c.tag ≤ j + 1 := by
  rw [zip_reads_stop ss hnd hcl hc j]
  exact Nat.min_le_left _ _

/-! ## Concrete runs -/

/-- Two sources that close by reading themselves once more, and a consumer that
stops at the first row: they are read in the order of the sources, then the row
is refused, and then they are read again, the last source first. Taking them
first to last would be a different run. -/
theorem zip_stop_order_matters :
    (zip [closeWith 0 (ofList 0 [1, 2]), closeWith 1 (ofList 1 [3, 4])]).trace (stopAt 0) =
      ([.read 0, .read 1, .yield [1, 3] false, .read 1, .read 0], .returned) ∧
    ([.read 0, .read 1, .yield [1, 3] false, .read 1, .read 0] : List (Event (List Nat))) ≠
      [.read 0, .read 1, .yield [1, 3] false, .read 0, .read 1] := by
  constructor
  · have := zip_stop_cleanup [⟨0, [0], [1, 2]⟩, ⟨1, [1], [3, 4]⟩] (by simp) (j := 0) (by simp [maxLen])
    simpa [Col.proc, ← closeWith_ofList, colRounds, colRound, colReads, colRow, liveTags,
      Col.advance, ofList_eq_src] using this
  · decide


/-- Three sources that close by reading themselves once more, the middle one of
a single value, and a consumer that stops at the second row: the middle source
is done by then, so it is not read again, and the other two are, last first. -/
theorem zip_stop_skips_done :
    (zip [closeWith 0 (ofList 0 [1, 2, 3]), closeWith 1 (ofList 1 [4]),
        closeWith 2 (ofList 2 [5, 6, 7])]).trace (stopAt 1) =
      ([.read 0, .read 1, .read 2, .yield [1, 4, 5] true,
        .read 0, .read 2, .yield [2, 0, 6] false, .read 2, .read 0], .returned) := by
  have := zip_stop_cleanup [⟨0, [0], [1, 2, 3]⟩, ⟨1, [1], [4]⟩, ⟨2, [2], [5, 6, 7]⟩] (by simp)
    (j := 1) (by simp [maxLen])
  simpa [Col.proc, ← closeWith_ofList, colRounds, colRound, colReads, colRow, liveTags,
    Col.advance, Col.tail, ofList_eq_src] using this

/-- The hypotheses of `zip_reads_stop` can be met: two sources of three values
and one, stopped at the second row, are read twice and once. -/
theorem zip_reads_stop_witness :
    (readTags ((zip [ofList 0 [1, 2, 3], ofList 1 [4]]).trace (stopAt 1)).1).count 0 = 2 ∧
    (readTags ((zip [ofList 0 [1, 2, 3], ofList 1 [4]]).trace (stopAt 1)).1).count 1 = 1 := by
  have h := fun (c : Col Nat) (hc : c ∈ [(⟨0, [], [1, 2, 3]⟩ : Col Nat), ⟨1, [], [4]⟩]) =>
    zip_reads_stop [⟨0, [], [1, 2, 3]⟩, ⟨1, [], [4]⟩] (by simp) (by simp) hc 1
  have h0 := h ⟨0, [], [1, 2, 3]⟩ (by simp)
  have h1 := h ⟨1, [], [4]⟩ (by simp)
  simp only [Col.proc, List.map_cons, List.map_nil, ← ofList_eq_src] at h0 h1
  exact ⟨by simpa using h0, by simpa using h1⟩

end Collect
