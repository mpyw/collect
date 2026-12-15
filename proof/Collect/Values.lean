import Collect.Cut

/-!
# What each method yields

`out` is what a process yields to a consumer that takes everything, and
`Wf.run_eq` cuts it for any other consumer. Each theorem here says what a
method's `out` is, as a function of its source's, in the list functions
that Go programmers and Laravel's docs name. They hold for every source,
a source that stops or not, endless or not (the values read before the cut
of an endless source are its `out`).
-/

namespace Collect

open Proc

theorem out_done : (Proc.done : Proc α).out = [] := rfl
theorem out_diverge : (Proc.diverge : Proc α).out = [] := rfl
theorem out_panic : (Proc.panic : Proc α).out = [] := rfl
theorem out_read (t : Nat) (k : Proc α) : (Proc.read t k).out = k.out := rfl
theorem out_emit (v : α) (k : Bool → Proc α) : (Proc.emit v k).out = v :: (k true).out := rfl
attribute [simp] out_done
attribute [simp] out_diverge
attribute [simp] out_panic
attribute [simp] out_read
attribute [simp] out_emit

theorem nreads_done : (Proc.done : Proc α).nreads = 0 := rfl
theorem nreads_diverge : (Proc.diverge : Proc α).nreads = 0 := rfl
theorem nreads_panic : (Proc.panic : Proc α).nreads = 0 := rfl
theorem nreads_read (t : Nat) (k : Proc α) : (Proc.read t k).nreads = k.nreads + 1 := rfl
theorem nreads_emit (v : α) (k : Bool → Proc α) : (Proc.emit v k).nreads = (k true).nreads := rfl
attribute [simp] nreads_done
attribute [simp] nreads_diverge
attribute [simp] nreads_panic
attribute [simp] nreads_read
attribute [simp] nreads_emit

theorem fin_done : (Proc.done : Proc α).fin = .returned := rfl
theorem fin_diverge : (Proc.diverge : Proc α).fin = .diverged := rfl
theorem fin_panic : (Proc.panic : Proc α).fin = .panicked := rfl
theorem fin_read (t : Nat) (k : Proc α) : (Proc.read t k).fin = k.fin := rfl
theorem fin_emit (v : α) (k : Bool → Proc α) : (Proc.emit v k).fin = (k true).fin := rfl
attribute [simp] fin_done
attribute [simp] fin_diverge
attribute [simp] fin_panic
attribute [simp] fin_read
attribute [simp] fin_emit

/-- After a stop, the source yields nothing more to a loop that has ended. -/
theorem out_afterBreak (x : Proc α) : (x.afterBreak : Proc β).out = [] := by
  induction x <;> simp_all [afterBreak]
attribute [simp] out_afterBreak

theorem forRange_done (body : σ → α → Ctl β σ) (after : σ → Proc β) (s : σ) :
    forRange body after .done s = after s := rfl
attribute [simp] forRange_done

theorem forRange_diverge (body : σ → α → Ctl β σ) (after : σ → Proc β) (s : σ) :
    forRange body after .diverge s = .diverge := rfl
attribute [simp] forRange_diverge

theorem forRange_panic (body : σ → α → Ctl β σ) (after : σ → Proc β) (s : σ) :
    forRange body after .panic s = .panic := rfl
attribute [simp] forRange_panic

theorem forRange_read (body : σ → α → Ctl β σ) (after : σ → Proc β) (t : Nat) (k : Proc α) (s : σ) :
    forRange body after (.read t k) s = .read t (forRange body after k s) := rfl
attribute [simp] forRange_read

theorem forRange_emit (body : σ → α → Ctl β σ) (after : σ → Proc β) (v : α)
    (k : Bool → Proc α) (s : σ) :
    forRange body after (.emit v k) s =
      (body s v).run (fun s' => forRange body after (k true) s') (Proc.afterBreak (k false)) := rfl
attribute [simp] forRange_emit

theorem Ctl.run_cont (s : σ) (go : σ → Proc β) (stop : Proc β) :
    (Ctl.cont s).run go stop = go s := rfl
attribute [simp] Ctl.run_cont

theorem Ctl.run_brk (go : σ → Proc β) (stop : Proc β) :
    (Ctl.brk : Ctl β σ).run go stop = stop := rfl
attribute [simp] Ctl.run_brk

theorem Ctl.run_yieldThen (v : β) (s : σ) (go : σ → Proc β) (stop : Proc β) :
    (Ctl.yieldThen v s).run go stop = .emit v (fun b => if b then go s else stop) := by
  simp only [Ctl.yieldThen, Ctl.run]
  congr 1
  funext b
  cases b <;> rfl
attribute [simp] Ctl.run_yieldThen

theorem out_map (f : α → β) (c : Proc α) : (map f c).out = c.out.map f := by
  unfold map
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih => simp [ih]

theorem out_filter (keep : α → Bool) (c : Proc α) : (filter keep c).out = c.out.filter keep := by
  unfold filter
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih =>
    by_cases h : keep v = true <;> simp [h, ih]

theorem out_filterMap (f : α → Option β) (c : Proc α) :
    (filterMap f c).out = c.out.filterMap f := by
  unfold filterMap
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih =>
    cases h : f v <;> simp [h, ih]

theorem Ctl.run_emit (v : β) (k : Bool → Ctl β σ) (go : σ → Proc β) (stop : Proc β) :
    (Ctl.emit v k).run go stop = .emit v (fun b => (k b).run go stop) := rfl
attribute [simp] Ctl.run_emit

theorem out_reject (drop : α → Bool) (c : Proc α) :
    (reject drop c).out = c.out.filter (fun v => !drop v) := out_filter _ c

theorem out_takeUntil (m : α → Bool) (c : Proc α) :
    (takeUntil m c).out = c.out.takeWhile (fun v => !m v) := by
  unfold takeUntil
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih =>
    by_cases h : m v = true <;> simp [h, ih]

theorem out_takeWhile (m : α → Bool) (c : Proc α) :
    (takeWhile m c).out = c.out.takeWhile m := by
  simp [takeWhile, out_takeUntil]

theorem out_skipWhile (m : α → Bool) (c : Proc α) :
    (skipWhile m c).out = c.out.dropWhile m := by
  unfold skipWhile
  suffices ∀ sk, (forRange (skipWhileBody m) (fun _ => .done) c sk).out
      = if sk = true then c.out.dropWhile m else c.out by simpa using this true
  induction c with
  | done => intro sk; cases sk <;> rfl
  | diverge => intro sk; cases sk <;> rfl
  | panic => intro sk; cases sk <;> rfl
  | read t k ih => intro sk; simpa using ih sk
  | emit v k ih =>
    intro sk
    cases sk with
    | false => simp [skipWhileBody, ih]
    | true =>
      by_cases h : m v = true <;> simp [skipWhileBody, h, ih]

theorem out_skipUntil (m : α → Bool) (c : Proc α) :
    (skipUntil m c).out = c.out.dropWhile (fun v => !m v) := by
  simp [skipUntil, out_skipWhile]

theorem out_skip (n : Int) (c : Proc α) : (skip n c).out = c.out.drop n.toNat := by
  unfold skip
  suffices ∀ i : Nat, (forRange (skipBody n) (fun _ => .done) c i).out
      = c.out.drop (n.toNat - i) by simpa using this 0
  induction c with
  | done => intro i; simp
  | diverge => intro i; simp
  | panic => intro i; simp
  | read t k ih => intro i; simpa using ih i
  | emit v k ih =>
    intro i
    by_cases h : (i : Int) < n
    · have h' : i < n.toNat := by omega
      have : n.toNat - i = (n.toNat - (i + 1)) + 1 := by omega
      simp [skipBody, h, ih, this]
    · have h' : n.toNat - i = 0 := by omega
      simp [skipBody, h, ih, h']

theorem out_takeLoop (n : Nat) (c : Proc α) :
    ∀ i, i < n → (forRange (takeBody n) (fun _ => Proc.done) c i).out = c.out.take (n - i) := by
  induction c with
  | done => intro i _; simp
  | diverge => intro i _; simp
  | panic => intro i _; simp
  | read t k ih => intro i hi; simpa using ih i hi
  | emit v k ih =>
    intro i hi
    by_cases h : i + 1 = n
    · have : n - i = 1 := by omega
      simp [takeBody, h, this]
    · have h2 : n - i = (n - (i + 1)) + 1 := by omega
      simp [takeBody, h, h2, ih _ (i + 1) (by omega)]

theorem out_takeNat (n : Nat) (c : Proc α) : (takeNat n c).out = c.out.take n := by
  unfold takeNat
  split
  · simp_all
  · exact out_takeLoop n c 0 (by omega)

theorem out_emitAll (l : List α) : (emitAll l).out = l := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [emitAll, ih]

/-- A method that reads every value first yields only once its source has
returned: a source that never returns, such as an endless one, makes it read
for ever and yield nothing, which Lean models as `diverge`. -/
theorem out_readAllThen_of_ne (g : List α → List β) (c : Proc α) :
    (readAllThen g c).out = if c.fin = .returned then g c.out else [] := by
  unfold readAllThen
  suffices ∀ buf : List α, (forRange readAllBody
      (fun buf => emitAll (g buf)) c buf).out =
        if c.fin = .returned then g (buf ++ c.out) else [] by
    simpa using this []
  induction c with
  | done => intro buf; simp [out_emitAll]
  | diverge => intro buf; simp
  | panic => intro buf; simp
  | read t k ih => intro buf; simp only [forRange_read, out_read, fin_read]; exact ih buf
  | emit v k ih =>
    intro buf
    simp only [forRange_emit, Ctl.run_cont, readAllBody, fin_emit, out_emit, ih (true) (buf ++ [v])]
    by_cases h : (k true).fin = .returned <;> simp [h]

theorem out_readAllThen (g : List α → List β) (c : Proc α) (hc : c.fin = .returned) :
    (readAllThen g c).out = g c.out := by
  simp [out_readAllThen_of_ne, hc]

theorem out_takeLast (n : Nat) (c : Proc α) (hc : c.fin = .returned) :
    (takeLast n c).out = keepLast n c.out :=
  out_readAllThen _ c hc

theorem out_take_nonneg (n : Int) (hn : 0 ≤ n) (c : Proc α) :
    (take n c).out = c.out.take n.toNat := by
  have : ¬ n < 0 := by omega
  simp only [take, this, ↓reduceIte]
  exact out_takeNat _ c

theorem out_take_neg (n : Int) (hn : n < 0) (c : Proc α) (hc : c.fin = .returned) :
    (take n c).out = keepLast n.natAbs c.out := by
  simp only [take, hn, ↓reduceIte]
  exact out_takeLast _ c hc

theorem out_keyed (c : Proc α) : (keyed c).out = c.out.mapIdx (fun i v => (i, v)) := by
  unfold keyed
  suffices ∀ i : Nat, (forRange keyedBody (fun _ => Proc.done) c i).out
      = c.out.mapIdx (fun j v => (i + j, v)) by simpa using this 0
  induction c with
  | done => intro i; simp
  | diverge => intro i; simp
  | panic => intro i; simp
  | read t k ih => intro i; simpa using ih i
  | emit v k ih =>
    intro i
    simp [keyedBody, ih, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]

end Collect
