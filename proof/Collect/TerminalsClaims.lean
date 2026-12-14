import Collect.TerminalsGo
import Collect.LawsSplit

/-!
# The claims of the terminal methods

For every method: it never makes a source that stops panic (`X_stops`), what
it returns is a function of the values the source gives (`X_value`), and what
it reads is the values up to the one it needed (`X_reads`). A source that
returns is `c.fin = .returned`, and one that reads once for each value it gives
is `Source t c`.
-/

namespace Collect

open Proc

variable {α β γ σ ρ ρ' κ ν : Type} {t : Nat}

/-! ## What the steps after the loop do -/

theorem Tm.final_map (f : ρ → ρ') (m : Tm α ρ) : (m.map f).final = m.final.map f := by
  induction m <;> simp_all [Tm.map, Tm.final, TEnd.map]

theorem Tm.tags_map (f : ρ → ρ') (m : Tm α ρ) : (m.map f).tags = m.tags := by
  induction m <;> simp_all [Tm.map, Tm.tags]

theorem Tm.calls_map (f : ρ → ρ') (m : Tm α ρ) : (m.map f).calls = m.calls := by
  induction m <;> simp_all [Tm.map, Tm.calls]

theorem Tm.final_check (f : ρ → Option ρ') (m : Tm α ρ) :
    (m.check f).final = m.final.check f := by
  induction m with
  | ret r => cases h : f r <;> simp [Tm.check, Tm.final, TEnd.check, h]
  | read t k ih => simp_all [Tm.check, Tm.final]
  | call v k ih => simp_all [Tm.check, Tm.final]
  | diverge => simp [Tm.check, Tm.final, TEnd.check]
  | panic => simp [Tm.check, Tm.final, TEnd.check]

theorem Tm.tags_check (f : ρ → Option ρ') (m : Tm α ρ) : (m.check f).tags = m.tags := by
  induction m with
  | ret r => cases h : f r <;> simp [Tm.check, Tm.tags, h]
  | read t k ih => simp_all [Tm.check, Tm.tags]
  | call v k ih => simp_all [Tm.check, Tm.tags]
  | diverge => simp [Tm.check, Tm.tags]
  | panic => simp [Tm.check, Tm.tags]

theorem Tm.calls_check (f : ρ → Option ρ') (m : Tm α ρ) : (m.check f).calls = m.calls := by
  induction m with
  | ret r => cases h : f r <;> simp [Tm.check, Tm.calls, h]
  | read t k ih => simp_all [Tm.check, Tm.calls]
  | call v k ih => simp_all [Tm.check, Tm.calls]
  | diverge => simp [Tm.check, Tm.calls]
  | panic => simp [Tm.check, Tm.calls]

theorem Tm.reads_map (f : ρ → ρ') (m : Tm α ρ) : (m.map f).reads = m.reads := by
  simp [Tm.reads, Tm.tags_map]

theorem Tm.reads_check (f : ρ → Option ρ') (m : Tm α ρ) : (m.check f).reads = m.reads := by
  simp [Tm.reads, Tm.tags_check]

theorem Tm.map_stops {m : Tm α ρ} (h : m.final ≠ .panicked) (f : ρ → ρ') :
    (m.map f).final ≠ .panicked := by
  rw [Tm.final_map]; cases hm : m.final <;> simp_all [TEnd.map]

/-! ## Reads: a loop reads up to the value it needed, and no more -/

/-- **What every terminal reads.** A source that reads once for each value is
read once for each value the loop goes past, and once for the value it returns
at: `min (skipped + 1)` of the number of values. -/
theorem consume_reads_min (L : Loop α σ ρ) {c : Proc α} (h : Source t c) (s : σ) :
    (consume L c s).reads = min ((L.go c.out s).skipped + 1) c.out.length := by
  rw [consume_reads L h s]
  cases hr : (L.go c.out s).res with
  | inr r => have := L.go_inr_lt _ _ r hr; simp only [hr]; omega
  | inl s' => rw [L.go_inl_skipped _ _ _ hr]; simp only [hr]; omega

/-- **Closing.** A source that reads once more after its `yield` returned
false is read once more when the loop returned early, and not when it went
through every value. -/
theorem consume_closeWith_reads (L : Loop α σ ρ) (t' : Nat) {c : Proc α} (h : Source t c) (s : σ) :
    (consume L (closeWith t' c) s).reads =
      (consume L c s).reads + (match (L.go c.out s).res with | .inr _ => 1 | .inl _ => 0) := by
  have hc := h.wf
  rw [consume_reads L h s]
  unfold Tm.reads
  rw [(consume_closeWith L t' hc s).2.1]
  cases hr : (L.go c.out s).res with
  | inr r =>
    simp only [List.length_append, List.length_singleton]
    rw [h.tagsBefore_length _ (L.go_inr_lt _ _ r hr)]
  | inl s' =>
    simp only [Nat.add_zero]
    rw [← nreads_eq_tags, h.nreads_eq]

/-! ## The methods that go through every value

`Count`, `Last`, `All`, `Each`, `SumBy`, `Reduce`, `AvgBy`, `Percentage`,
`MaxBy`, `MinBy`, `MedianBy`, `Random`, `ImplodeBy`, `JoinBy`, `JoinFinalBy`
and `ToMap` have no `return` in their loop. Each reads every value of its
source, so it does not return over a source that does not. -/

theorem count_value {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (count c).final = .ret c.out.length := by
  unfold count countLoop
  rw [foldl_returns _ _ _ _ hc hr, foldl_count]; simp

theorem last_value {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (last c).final = .ret c.out.getLast? := by
  unfold last lastLoop
  rw [foldl_returns _ _ _ _ hc hr, foldl_last]; cases c.out.getLast? <;> rfl

theorem all_value {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (all c).final = .ret c.out := by
  unfold all allLoop
  rw [foldl_returns _ _ _ _ hc hr, foldl_snoc]; simp

theorem each_value {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (each c).final = .ret () ∧ (each c).calls = c.out := by
  unfold each eachLoop
  exact ⟨by rw [foldl_returns _ _ _ _ hc hr], by rw [foldl_calls _ _ _ _ hc]; simp⟩

theorem sumBy_value (f : α → Int) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (sumBy f c).final = .ret (c.out.map f).sum := by
  unfold sumBy sumLoop
  rw [foldl_returns _ _ _ _ hc hr, foldl_sum]; simp

theorem reduce_value {A : Type} (f : A → α → A) (initial : A) {c : Proc α} (hc : Wf c)
    (hr : c.fin = .returned) :
    (reduce f initial c).final = .ret (c.out.foldl f initial) ∧
    (reduce f initial c).calls = c.out := by
  unfold reduce reduceLoop
  exact ⟨by rw [foldl_returns _ _ _ _ hc hr]; rfl, by rw [foldl_calls _ _ _ _ hc]; simp⟩

theorem maxBy_value (f : α → Int) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (maxBy f c).final = .ret (c.out.map f).max? := by
  unfold maxBy maxLoop
  rw [foldl_returns _ _ _ _ hc hr, foldl_max f]; simp

theorem minBy_value (f : α → Int) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (minBy f c).final = .ret (c.out.map f).min? := by
  unfold minBy minLoop
  rw [foldl_returns _ _ _ _ hc hr, foldl_min f]; simp

theorem implodeBy_value (f : α → String) (sep : String) {c : Proc α} (hc : Wf c)
    (hr : c.fin = .returned) :
    (implodeBy f sep c).final = .ret (sep.intercalate (c.out.map f)) := by
  unfold implodeBy partsLoop
  rw [Tm.final_map, foldl_returns _ _ _ _ hc hr, foldl_snoc_map]; simp [TEnd.map]

theorem joinBy_eq (f : α → String) (sep : String) (c : Proc α) :
    joinBy f sep c = implodeBy f sep c := rfl

theorem joinFinalBy_value (f : α → String) (glue finalGlue : String) {c : Proc α} (hc : Wf c)
    (hr : c.fin = .returned) :
    (joinFinalBy f glue finalGlue c).final = .ret (joinFinal glue finalGlue (c.out.map f)) := by
  unfold joinFinalBy partsLoop
  rw [Tm.final_map, foldl_returns _ _ _ _ hc hr, foldl_snoc_map]; simp [TEnd.map]

theorem medianBy_value (f : α → Int) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (medianBy f c).final = .ret (medianOf (c.out.map f)) := by
  unfold medianBy medianLoop
  rw [foldl_returns _ _ _ _ hc hr, foldl_snoc_map]; simp

theorem toMap_value [DecidableEq κ] {c : Proc (κ × ν)} (hc : Wf c) (hr : c.fin = .returned) :
    (toMap c).final = .ret (collapse c.out) := by
  unfold toMap toMapLoop
  rw [foldl_returns _ _ _ _ hc hr, foldl_snoc]; simp

/-- The map keeps the last value of a key. -/
theorem toMap_last_wins [DecidableEq κ] (l : List (κ × ν)) (q : κ) :
    lookupKey (collapse l) q = (l.reverse.find? (fun p => p.1 = q)).map (·.2) :=
  lookupKey_collapse l q

/-! ### The floats, the counts and the choice -/

theorem foldl_avg_count (f : α → Float) (l : List α) (q : Float × Nat) :
    (l.foldl (fun p v => (p.1 + f v, p.2 + 1)) q).2 = q.2 + l.length := by
  induction l generalizing q with
  | nil => simp
  | cons v vs ih => simp [ih]; omega

/-- `AvgBy` is the sum over the number of values, and has none for no value.
What the sum is, in floats, is the differential test's. -/
theorem avgBy_value (f : α → Float) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (avgBy f c).final = .ret (if c.out.length = 0 then none else
      some ((c.out.foldl (fun p v => (p.1 + f v, p.2 + 1)) (0, 0)).1 / c.out.length.toFloat)) := by
  unfold avgBy avgLoop
  rw [foldl_returns _ _ _ _ hc hr]
  simp only [foldl_avg_count]
  simp

theorem avgBy_none_iff (f : α → Float) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (avgBy f c).final = .ret none ↔ c.out = [] := by
  rw [avgBy_value f hc hr]
  cases hl : c.out with
  | nil => simp
  | cons v vs => simp

theorem foldl_pct (m : α → Bool) (l : List α) (q : Nat × Nat) :
    (l.foldl (fun p v => (p.1 + 1, p.2 + if m v then 1 else 0)) q) =
      (q.1 + l.length, q.2 + l.countP m) := by
  induction l generalizing q with
  | nil => simp
  | cons v vs ih => simp [ih, List.countP_cons]; omega

/-- `Percentage` counts every value and the values `match` says yes to, and has
none for no value. -/
theorem percentage_value (m : α → Bool) (precision : Int) {c : Proc α} (hc : Wf c)
    (hr : c.fin = .returned) :
    (percentage m precision c).final = .ret (if c.out.length = 0 then none else
      some (percentageRound ((c.out.countP m).toFloat * 100 / c.out.length.toFloat) precision)) := by
  unfold percentage pctLoop
  rw [foldl_returns _ _ _ _ hc hr, foldl_pct]
  simp

theorem percentage_none_iff (m : α → Bool) (precision : Int) {c : Proc α} (hc : Wf c)
    (hr : c.fin = .returned) : (percentage m precision c).final = .ret none ↔ c.out = [] := by
  rw [percentage_value m precision hc hr]
  cases hl : c.out with
  | nil => simp
  | cons v vs => simp

theorem medianOf_none_iff (nums : List Int) : medianOf nums = none ↔ nums = [] := by
  have hl : (nums.mergeSort (fun a b => decide (a ≤ b))).length = nums.length :=
    (List.mergeSort_perm nums _).length_eq
  unfold medianOf
  simp only [hl]
  cases nums with
  | nil => simp
  | cons v vs =>
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, reduceCtorEq, iff_false]
    split <;> simp

/-- A median needs a value. -/
theorem medianBy_none_iff (f : α → Int) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (medianBy f c).final = .ret none ↔ c.out = [] := by
  rw [medianBy_value f hc hr]
  simp [medianOf_none_iff]

/-- **`Random` picks a value of the source** for every valid draw, and none if
and only if there is none. -/
theorem random_value (draw : Nat → Nat) (hd : ValidDraw draw) {c : Proc α} (hc : Wf c)
    (hr : c.fin = .returned) :
    ∃ r, (random draw c).final = .ret r ∧ (r = none ↔ c.out = []) ∧
      (∀ x, r = some x → x ∈ c.out) := by
  unfold random randomLoop
  refine ⟨(c.out.foldl (randomStep draw) (none, 0)).1, ?_, ?_, ?_⟩
  · rw [foldl_returns _ _ _ _ hc hr]
  · have := (foldl_random draw hd c.out (none, 0) (by simp)).2.1
    simpa using this
  · intro x hx
    have := (foldl_random draw hd c.out (none, 0) (by simp)).2.2 x hx
    simpa using this

/-! ### Reads, for the methods that go through every value -/

theorem count_reads (h : Source t c) : (count c).reads = c.out.length := foldl_reads_all _ _ _ _ h
theorem last_reads (h : Source t c) : (last c).reads = c.out.length := foldl_reads_all _ _ _ _ h
theorem all_reads (h : Source t c) : (all c).reads = c.out.length := foldl_reads_all _ _ _ _ h
theorem each_reads (h : Source t c) : (each c).reads = c.out.length := foldl_reads_all _ _ _ _ h
theorem sumBy_reads (f : α → Int) (h : Source t c) : (sumBy f c).reads = c.out.length :=
  foldl_reads_all _ _ _ _ h
theorem reduce_reads {A : Type} (f : A → α → A) (initial : A) (h : Source t c) :
    (reduce f initial c).reads = c.out.length := foldl_reads_all _ _ _ _ h
theorem avgBy_reads (f : α → Float) (h : Source t c) : (avgBy f c).reads = c.out.length :=
  foldl_reads_all _ _ _ _ h
theorem percentage_reads (m : α → Bool) (precision : Int) (h : Source t c) :
    (percentage m precision c).reads = c.out.length := foldl_reads_all _ _ _ _ h
theorem maxBy_reads (f : α → Int) (h : Source t c) : (maxBy f c).reads = c.out.length :=
  foldl_reads_all _ _ _ _ h
theorem minBy_reads (f : α → Int) (h : Source t c) : (minBy f c).reads = c.out.length :=
  foldl_reads_all _ _ _ _ h
theorem medianBy_reads (f : α → Int) (h : Source t c) : (medianBy f c).reads = c.out.length :=
  foldl_reads_all _ _ _ _ h
theorem random_reads (draw : Nat → Nat) (h : Source t c) :
    (random draw c).reads = c.out.length := foldl_reads_all _ _ _ _ h
theorem implodeBy_reads (f : α → String) (sep : String) (h : Source t c) :
    (implodeBy f sep c).reads = c.out.length := by
  unfold implodeBy; rw [Tm.reads_map]; exact foldl_reads_all _ _ _ _ h
theorem joinFinalBy_reads (f : α → String) (glue finalGlue : String) (h : Source t c) :
    (joinFinalBy f glue finalGlue c).reads = c.out.length := by
  unfold joinFinalBy; rw [Tm.reads_map]; exact foldl_reads_all _ _ _ _ h
theorem toMap_reads [DecidableEq κ] {c : Proc (κ × ν)} (h : Source t c) :
    (toMap c).reads = c.out.length := foldl_reads_all _ _ _ _ h

/-- Over a source that never returns, a method that goes through every value
does not return: `Count`, `Last`, `All` and `ToMap` read to the cut. -/
theorem count_endless_diverges (t : Nat) (f : Nat → α) (fuel : Nat) :
    (count (endless t f fuel)).final = .diverged :=
  foldl_diverges _ _ _ _ (endless_wf t f fuel) (endless_fin_ne t f fuel)
theorem last_endless_diverges (t : Nat) (f : Nat → α) (fuel : Nat) :
    (last (endless t f fuel)).final = .diverged :=
  foldl_diverges _ _ _ _ (endless_wf t f fuel) (endless_fin_ne t f fuel)
theorem all_endless_diverges (t : Nat) (f : Nat → α) (fuel : Nat) :
    (all (endless t f fuel)).final = .diverged :=
  foldl_diverges _ _ _ _ (endless_wf t f fuel) (endless_fin_ne t f fuel)
theorem toMap_endless_diverges [DecidableEq κ] (t : Nat) (f : Nat → κ × ν) (fuel : Nat) :
    (toMap (endless t f fuel)).final = .diverged :=
  foldl_diverges _ _ _ _ (endless_wf t f fuel) (endless_fin_ne t f fuel)

/-- A source that closes is not stopped by a method that goes through every
value: it reads what the source reads, and no more. -/
theorem foldl_closing (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) (t' : Nat)
    {c : Proc α} (h : Source t c) :
    ((Loop.foldl init f called fin).run (closeWith t' c)).reads = c.out.length := by
  have h1 := foldl_reads_all init f called fin h
  unfold Loop.run at h1 ⊢
  rw [consume_closeWith_reads _ t' h, h1, (Loop.foldl_go init f called fin _ _).1]
  simp

/-! ## The same, for every loop -/

theorem run_value (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (L.run c).final = .ret (L.value c.out) := consume_value L hc hr L.init

theorem run_early (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (r : ρ)
    (h : (L.go c.out L.init).res = .inr r) : (L.run c).final = .ret r :=
  consume_returns_early L hc L.init r h

theorem run_diverges (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (hf : c.fin = .diverged) (s' : σ)
    (h : (L.go c.out L.init).res = .inl s') : (L.run c).final = .diverged :=
  consume_diverges L hc hf L.init s' h

theorem run_reads (L : Loop α σ ρ) (h : Source t c) :
    (L.run c).reads = min ((L.go c.out L.init).skipped + 1) c.out.length :=
  consume_reads_min L h L.init

theorem run_calls (L : Loop α σ ρ) (hc : Wf c) : (L.run c).calls = (L.go c.out L.init).calls :=
  (consume_wf L hc L.init).1

/-- What `Take(n)` yields is still read once for each value. -/
theorem takeLoop_source {c : Proc α} (h : Source t c) (n : Nat) :
    ∀ i, i < n → Source t (forRange (takeBody n) (fun _ => .done) c i) := by
  induction h with
  | done => intro i _; simp [forRange]; exact Source.done
  | diverge => intro i _; simp [forRange]; exact Source.diverge
  | @step v k hf _ ih =>
    intro i hi
    by_cases hn : i + 1 = n
    · simp [takeBody, hn, hf]
      exact Source.step (by simp) Source.done
    · have := ih (i + 1) (by omega)
      simp [takeBody, hn, hf]
      exact Source.step (by simp) this

theorem takeNat_source {c : Proc α} (h : Source t c) (n : Nat) : Source t (takeNat n c) := by
  unfold takeNat
  split
  · exact Source.done
  · exact takeLoop_source h n 0 (by omega)

theorem searchLoop_init (m : α → Bool) : (searchLoop m).init = 0 := rfl
theorem afterLoop_init (m : α → Bool) : (afterLoop m).init = false := rfl
theorem beforeLoop_init (m : α → Bool) : (beforeLoop m).init = none := rfl

/-! ## `First` and `IsEmpty` read no more than one value -/

theorem first_value {c : Proc α} (hc : Wf c) {v : α} {vs : List α} (h : c.out = v :: vs) :
    (first c).final = .ret (some v) :=
  run_early _ hc _ (by rw [h]; exact (firstLoop_go _ _).1)

theorem first_none {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) (h : c.out = []) :
    (first c).final = .ret none := by
  unfold first
  have := run_value firstLoop hc hr
  rw [Loop.value, Loop.valueFrom, h] at this
  simpa [Loop.go_nil, firstLoop] using this

theorem first_reads (h : Source t c) : (first c).reads = min 1 c.out.length := by
  unfold first
  rw [run_reads _ h, (firstLoop_go _ _).2.1]

theorem first_calls (hc : Wf c) : (first c).calls = [] := by
  unfold first; rw [run_calls _ hc, (firstLoop_go _ _).2.2]

theorem isEmpty_value {c : Proc α} (hc : Wf c) {v : α} {vs : List α} (h : c.out = v :: vs) :
    (isEmpty c).final = .ret false :=
  run_early _ hc _ (by rw [h]; exact (isEmptyLoop_go _ _).1)

theorem isEmpty_true {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) (h : c.out = []) :
    (isEmpty c).final = .ret true := by
  unfold isEmpty
  have := run_value isEmptyLoop hc hr
  rw [Loop.value, Loop.valueFrom, h] at this
  simpa [Loop.go_nil, isEmptyLoop] using this

theorem isEmpty_reads (h : Source t c) : (isEmpty c).reads = min 1 c.out.length := by
  unfold isEmpty
  rw [run_reads _ h, (isEmptyLoop_go _ _).2.1]

theorem isNotEmpty_reads (h : Source t c) : (isNotEmpty c).reads = min 1 c.out.length := by
  unfold isNotEmpty; rw [Tm.reads_map]; exact isEmpty_reads h

/-- Over a source that never returns, `First` and `IsEmpty` still return, as
long as the source has a value. -/
theorem first_endless (t : Nat) (f : Nat → α) (fuel : Nat) (hf : 0 < fuel) :
    (∃ v, (first (endless t f fuel)).final = .ret (some v)) ∧
      (first (endless t f fuel)).reads = 1 := by
  have hl := endless_out_length t f fuel
  have hs := endless_source t f fuel
  obtain ⟨v, vs, h⟩ : ∃ v vs, (endless t f fuel).out = v :: vs := by
    cases hh : (endless t f fuel).out with
    | nil => rw [hh] at hl; simp at hl; omega
    | cons v vs => exact ⟨v, vs, rfl⟩
  refine ⟨⟨v, first_value hs.wf h⟩, ?_⟩
  rw [first_reads hs, hl]; omega

/-! ## `FirstWhere` and `Contains`, `Every`, `Get`, `HasAny`, `Search` -/

theorem firstWhere_some (log : Bool) (m : α → Bool) {c : Proc α} (hc : Wf c) {x : α}
    (h : c.out.find? m = some x) : ((firstWhereLoop log m).run c).final = .ret (some x) :=
  run_early _ hc _ (by rw [(firstWhereLoop_go log m c.out).2.2, h])

theorem firstWhere_none (log : Bool) (m : α → Bool) {c : Proc α} (hc : Wf c)
    (hr : c.fin = .returned) (h : c.out.find? m = none) :
    ((firstWhereLoop log m).run c).final = .ret none := by
  have := run_value (firstWhereLoop log m) hc hr
  rw [Loop.value, Loop.valueFrom, (firstWhereLoop_go log m c.out).2.2, h] at this
  simpa [firstWhereLoop] using this

theorem firstWhere_diverges (log : Bool) (m : α → Bool) {c : Proc α} (hc : Wf c)
    (hf : c.fin = .diverged) (h : c.out.find? m = none) :
    ((firstWhereLoop log m).run c).final = .diverged :=
  run_diverges _ hc hf () (by rw [(firstWhereLoop_go log m c.out).2.2, h])

/-- It reads up to the first value that matches, and no more. -/
theorem firstWhere_reads (log : Bool) (m : α → Bool) (h : Source t c) :
    ((firstWhereLoop log m).run c).reads = min (c.out.findIdx m + 1) c.out.length := by
  rw [run_reads _ h, (firstWhereLoop_go log m c.out).1]

/-- It calls `match` on the values up to the first that matches and on no
other. -/
theorem firstWhere_calls (log : Bool) (m : α → Bool) (hc : Wf c) :
    ((firstWhereLoop log m).run c).calls = if log then c.out.take (c.out.findIdx m + 1) else [] := by
  rw [run_calls _ hc, (firstWhereLoop_go log m c.out).2.1]

theorem firstWhere_reads_le (m : α → Bool) (h : Source t c) :
    (firstWhere m c).reads ≤ c.out.findIdx m + 1 := by
  unfold firstWhere; rw [firstWhere_reads _ _ h]; omega

theorem contains_true (m : α → Bool) {c : Proc α} (hc : Wf c) {v : α} (hv : v ∈ c.out) (hm : m v = true) :
    (contains m c).final = .ret true := by
  obtain ⟨x, hx⟩ : ∃ x, c.out.find? m = some x := by
    cases h : c.out.find? m with
    | none => have := List.find?_eq_none.mp h v hv; simp [hm] at this
    | some x => exact ⟨x, rfl⟩
  unfold contains firstWhere
  rw [Tm.final_map, firstWhere_some true m hc hx]; rfl

theorem contains_false (m : α → Bool) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned)
    (h : ∀ v ∈ c.out, m v = false) : (contains m c).final = .ret false := by
  have hn : c.out.find? m = none := List.find?_eq_none.mpr (by intro v hv; simp [h v hv])
  unfold contains firstWhere
  rw [Tm.final_map, firstWhere_none true m hc hr hn]; rfl

theorem contains_reads (m : α → Bool) (h : Source t c) :
    (contains m c).reads = min (c.out.findIdx m + 1) c.out.length := by
  unfold contains firstWhere; rw [Tm.reads_map]; exact firstWhere_reads _ _ h

theorem contains_calls (m : α → Bool) (hc : Wf c) :
    (contains m c).calls = c.out.take (c.out.findIdx m + 1) := by
  unfold contains firstWhere; rw [Tm.calls_map, firstWhere_calls _ _ hc]; simp

theorem doesntContain_reads (m : α → Bool) (h : Source t c) :
    (doesntContain m c).reads = min (c.out.findIdx m + 1) c.out.length := by
  unfold doesntContain; rw [Tm.reads_map]; exact contains_reads _ h

theorem doesntContain_value (m : α → Bool) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned)
    (h : ∀ v ∈ c.out, m v = false) : (doesntContain m c).final = .ret true := by
  unfold doesntContain
  rw [Tm.final_map, contains_false m hc hr h]; rfl

theorem doesntContain_false (m : α → Bool) {c : Proc α} (hc : Wf c) {v : α} (hv : v ∈ c.out)
    (hm : m v = true) : (doesntContain m c).final = .ret false := by
  unfold doesntContain
  rw [Tm.final_map, contains_true m hc hv hm]; rfl

/-- `Every` is false at the first value that fails, and reads no more. -/
theorem every_false (m : α → Bool) {c : Proc α} (hc : Wf c) {v : α} (hv : v ∈ c.out)
    (hm : m v = false) : (every m c).final = .ret false := by
  unfold every
  rw [Tm.final_map, contains_true (fun v => !m v) hc hv (by simp [hm])]; rfl

theorem every_true (m : α → Bool) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned)
    (h : ∀ v ∈ c.out, m v = true) : (every m c).final = .ret true := by
  unfold every
  rw [Tm.final_map, contains_false (fun v => !m v) hc hr (by intro v hv; simp [h v hv])]; rfl

theorem every_reads (m : α → Bool) (h : Source t c) :
    (every m c).reads = min (c.out.findIdx (fun v => !m v) + 1) c.out.length := by
  unfold every; rw [Tm.reads_map]; exact contains_reads _ h

/-- `Every` calls `match` up to the first value it fails on. -/
theorem every_calls (m : α → Bool) (hc : Wf c) :
    (every m c).calls = c.out.take (c.out.findIdx (fun v => !m v) + 1) := by
  unfold every; rw [Tm.calls_map]; exact contains_calls _ hc

/-- `Get` is the first pair of the key, and does not look at the rest. -/
theorem get_first [DecidableEq κ] (k : κ) {c : Proc (κ × ν)} (hc : Wf c) {w : ν}
    (h : c.out.find? (fun p => decide (p.1 = k)) = some (k, w)) :
    (get k c).final = .ret (some w) := by
  unfold get
  rw [Tm.final_map, firstWhere_some false _ hc h]; rfl

theorem get_none [DecidableEq κ] (k : κ) {c : Proc (κ × ν)} (hc : Wf c) (hr : c.fin = .returned)
    (h : ∀ p ∈ c.out, p.1 ≠ k) : (get k c).final = .ret none := by
  have hn : c.out.find? (fun p => decide (p.1 = k)) = none :=
    List.find?_eq_none.mpr (by intro p hp; simp [h p hp])
  unfold get
  rw [Tm.final_map, firstWhere_none false _ hc hr hn]; rfl

theorem get_reads [DecidableEq κ] (k : κ) {c : Proc (κ × ν)} (h : Source t c) :
    (get k c).reads = min (c.out.findIdx (fun p => decide (p.1 = k)) + 1) c.out.length := by
  unfold get; rw [Tm.reads_map]; exact firstWhere_reads _ _ h

/-- `Get` does not call anything. -/
theorem get_calls [DecidableEq κ] (k : κ) {c : Proc (κ × ν)} (hc : Wf c) : (get k c).calls = [] := by
  unfold get; rw [Tm.calls_map, firstWhere_calls _ _ hc]; simp

/-- `MustGet` panics for a key that no pair has, and is `Get` for the others. -/
theorem mustGet_panics [DecidableEq κ] (k : κ) {c : Proc (κ × ν)} (hc : Wf c) (hr : c.fin = .returned)
    (h : ∀ p ∈ c.out, p.1 ≠ k) : (mustGet k c).final = .panicked := by
  unfold mustGet
  rw [Tm.final_check, get_none k hc hr h]; rfl

theorem mustGet_value [DecidableEq κ] (k : κ) {c : Proc (κ × ν)} (hc : Wf c) {w : ν}
    (h : c.out.find? (fun p => decide (p.1 = k)) = some (k, w)) :
    (mustGet k c).final = .ret w := by
  unfold mustGet
  rw [Tm.final_check, get_first k hc h]; rfl

theorem mustGet_reads [DecidableEq κ] (k : κ) {c : Proc (κ × ν)} (h : Source t c) :
    (mustGet k c).reads = min (c.out.findIdx (fun p => decide (p.1 = k)) + 1) c.out.length := by
  unfold mustGet; rw [Tm.reads_check]; exact get_reads k h

theorem hasAny_true [DecidableEq κ] (keys : List κ) {c : Proc (κ × ν)} (hc : Wf c) {p : κ × ν}
    (hp : p ∈ c.out) (hk : p.1 ∈ keys) : (hasAny keys c).final = .ret true := by
  obtain ⟨x, hx⟩ : ∃ x, c.out.find? (fun p => decide (p.1 ∈ keys)) = some x := by
    cases h : c.out.find? (fun p => decide (p.1 ∈ keys)) with
    | none => have := List.find?_eq_none.mp h p hp; simp [hk] at this
    | some x => exact ⟨x, rfl⟩
  unfold hasAny
  rw [Tm.final_map, firstWhere_some false _ hc hx]; rfl

theorem hasAny_false [DecidableEq κ] (keys : List κ) {c : Proc (κ × ν)} (hc : Wf c)
    (hr : c.fin = .returned) (h : ∀ p ∈ c.out, p.1 ∉ keys) : (hasAny keys c).final = .ret false := by
  have hn : c.out.find? (fun p => decide (p.1 ∈ keys)) = none :=
    List.find?_eq_none.mpr (by intro p hp; simp [h p hp])
  unfold hasAny
  rw [Tm.final_map, firstWhere_none false _ hc hr hn]; rfl

theorem hasAny_reads [DecidableEq κ] (keys : List κ) {c : Proc (κ × ν)} (h : Source t c) :
    (hasAny keys c).reads = min (c.out.findIdx (fun p => decide (p.1 ∈ keys)) + 1) c.out.length := by
  unfold hasAny; rw [Tm.reads_map]; exact firstWhere_reads _ _ h

/-- `Search` is the index of the first value that matches. -/
theorem search_value (m : α → Bool) {c : Proc α} (hc : Wf c) {j : Nat}
    (h : c.out.findIdx? m = some j) : (search m c).final = .ret (some j) :=
  run_early _ hc _ (by rw [searchLoop_init, (searchLoop_go m c.out 0).2.2, h]; simp [searchLoop])

theorem search_none (m : α → Bool) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned)
    (h : c.out.findIdx? m = none) : (search m c).final = .ret none := by
  unfold search
  have := run_value (searchLoop m) hc hr
  rw [Loop.value, Loop.valueFrom, searchLoop_init, (searchLoop_go m c.out 0).2.2, h] at this
  simpa [searchLoop] using this

theorem search_reads (m : α → Bool) (h : Source t c) :
    (search m c).reads = min (c.out.findIdx m + 1) c.out.length := by
  unfold search; rw [run_reads _ h, searchLoop_init, (searchLoop_go m c.out 0).1]

/-- `Search` of a keyed collection is the key of `FirstWhere`. -/
theorem searchKey_reads (m : κ × ν → Bool) {c : Proc (κ × ν)} (h : Source t c) :
    (searchKey m c).reads = min (c.out.findIdx m + 1) c.out.length := by
  unfold searchKey; rw [Tm.reads_map]; exact firstWhere_reads _ _ h

theorem searchKey_value (m : κ × ν → Bool) {c : Proc (κ × ν)} (hc : Wf c) {p : κ × ν}
    (h : c.out.find? m = some p) : (searchKey m c).final = .ret (some p.1) := by
  unfold searchKey firstWhere
  rw [Tm.final_map, firstWhere_some true m hc h]; rfl

/-! ## `After` and `Before` -/

theorem after_value (m : α → Bool) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (after m c).final = .ret (afterOf m c.out) := by
  unfold after
  rw [run_value _ hc hr, Loop.value]
  exact congrArg _ (afterLoop_go m c.out).2.2

/-- `After` goes one value past the first that matches, and calls `match` on
the values up to the first match and not on the one it returns. -/
theorem after_reads (m : α → Bool) (h : Source t c) :
    (after m c).reads = min (min (c.out.findIdx m + 1) c.out.length + 1) c.out.length := by
  unfold after; rw [run_reads _ h, afterLoop_init, (afterLoop_go m c.out).1]

theorem after_calls (m : α → Bool) (hc : Wf c) :
    (after m c).calls = c.out.take (c.out.findIdx m + 1) := by
  unfold after; rw [run_calls _ hc, afterLoop_init, (afterLoop_go m c.out).2.1]

theorem before_value (m : α → Bool) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (before m c).final = .ret (beforeOf m c.out none) := by
  unfold before
  rw [run_value _ hc hr, Loop.value]
  exact congrArg _ (beforeLoop_go m c.out none).2.2

theorem before_reads (m : α → Bool) (h : Source t c) :
    (before m c).reads = min (c.out.findIdx m + 1) c.out.length := by
  unfold before; rw [run_reads _ h, beforeLoop_init, (beforeLoop_go m c.out none).1]

theorem before_calls (m : α → Bool) (hc : Wf c) :
    (before m c).calls = c.out.take (c.out.findIdx m + 1) := by
  unfold before; rw [run_calls _ hc, beforeLoop_init, (beforeLoop_go m c.out none).2.1]


/-! ## `Last`, `MustFirst`, `MustLast` -/

theorem mustFirst_panics {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) (h : c.out = []) :
    (mustFirst c).final = .panicked := by
  unfold mustFirst; rw [Tm.final_check, first_none hc hr h]; rfl

theorem mustFirst_value {c : Proc α} (hc : Wf c) {v : α} {vs : List α} (h : c.out = v :: vs) :
    (mustFirst c).final = .ret v := by
  unfold mustFirst; rw [Tm.final_check, first_value hc h]; rfl

theorem mustFirst_reads (h : Source t c) : (mustFirst c).reads = min 1 c.out.length := by
  unfold mustFirst; rw [Tm.reads_check]; exact first_reads h

theorem mustLast_panics {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) (h : c.out = []) :
    (mustLast c).final = .panicked := by
  unfold mustLast; rw [Tm.final_check, last_value hc hr, h]; rfl

theorem mustLast_value {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) {v : α} {vs : List α}
    (h : c.out = vs ++ [v]) : (mustLast c).final = .ret v := by
  unfold mustLast; rw [Tm.final_check, last_value hc hr, h]; simp [TEnd.check]

/-! ## `Has` -/

/-- `Has` of no keys is true before it reads anything, from a source that
never returns as well. -/
theorem has_nil [DecidableEq κ] (c : Proc (κ × ν)) :
    (has ([] : List κ) c).final = .ret true ∧ (has ([] : List κ) c).reads = 0 ∧
      (has ([] : List κ) c).calls = [] := by
  simp [has, Tm.final, Tm.reads, Tm.tags, Tm.calls]

open Classical in
theorem has_value [DecidableEq κ] (keys : List κ) (hne : keys ≠ []) {c : Proc (κ × ν)}
    (hc : Wf c) (hr : c.fin = .returned) :
    (has keys c).final = .ret (if Covers keys c.out then true else false) := by
  unfold has
  rw [if_neg hne, run_value _ hc hr, hasLoop_value keys c.out hne]

/-- `Has` reads up to the pair that completes the keys, and no more. -/
theorem has_reads [DecidableEq κ] (keys : List κ) (hne : keys ≠ []) {c : Proc (κ × ν)}
    (h : Source t c) (hcov : Covers keys c.out) :
    ∃ n, 1 ≤ n ∧ n ≤ c.out.length ∧ (has keys c).reads = n ∧
      Covers keys (c.out.take n) ∧ ¬ Covers keys (c.out.take (n - 1)) := by
  unfold has
  rw [if_neg hne, run_reads _ h]
  have hi : (hasLoop (ν := ν) keys).init = keys := rfl
  rw [hi]
  rcases hasLoop_go keys c.out keys hne with ⟨h1, h2, h3, _⟩ | ⟨_, h2, _⟩
  · have hlt := (hasLoop keys).go_inr_lt _ _ true h1
    refine ⟨((hasLoop keys).go c.out keys).skipped + 1, by omega, by omega, ?_, h2, ?_⟩
    · omega
    · simpa using h3
  · exact absurd hcov h2

theorem has_reads_le [DecidableEq κ] (keys : List κ) {c : Proc (κ × ν)} (h : Source t c) :
    (has keys c).reads ≤ c.out.length := by
  unfold has
  split
  · simp [Tm.reads, Tm.tags]
  · exact consume_reads_le _ h _

/-! ## `HasMany`, `HasSole`, `Sole`, `MustSole` read at most two values -/

theorem take2_out (c : Proc α) : (takeNat 2 c).out = c.out.take 2 := out_takeNat 2 c

/-- Whether the `Take(2)` returns, for a source that has two values or returns. -/
theorem take2_returned {c : Proc α} (hc : Wf c) (h : 2 ≤ c.out.length ∨ c.fin = .returned) :
    (takeNat 2 c).fin = .returned := by
  rw [hc.fin_takeNat]
  rcases h with h | h
  · simp [h]
  · split <;> simp [h]

theorem hasMany_value {c : Proc α} (hc : Wf c) (h : 2 ≤ c.out.length ∨ c.fin = .returned) :
    (hasMany c).final = .ret (decide (2 ≤ c.out.length)) := by
  unfold hasMany
  rw [Tm.final_map]
  have := count_value (takeNat_wf 2 hc) (take2_returned hc h)
  unfold count at this
  rw [this, take2_out]
  simp only [TEnd.map, List.length_take]
  congr 1
  simp only [decide_eq_decide]
  omega

theorem hasSole_value {c : Proc α} (hc : Wf c) (h : 2 ≤ c.out.length ∨ c.fin = .returned) :
    (hasSole c).final = .ret (decide (c.out.length = 1)) := by
  unfold hasSole
  rw [Tm.final_map]
  have := count_value (takeNat_wf 2 hc) (take2_returned hc h)
  unfold count at this
  rw [this, take2_out]
  simp only [TEnd.map, List.length_take]
  congr 1
  simp only [decide_eq_decide]
  omega

theorem hasMany_reads_le {c : Proc α} (h : Source t c) : (hasMany c).reads ≤ 2 := by
  unfold hasMany
  rw [Tm.reads_map]
  have := count_reads (takeNat_source h 2)
  rw [take2_out] at this
  unfold count at this
  rw [this]; simp only [List.length_take]; omega

theorem hasMany_reads {c : Proc α} (h : Source t c) : (hasMany c).reads = min 2 c.out.length := by
  unfold hasMany
  rw [Tm.reads_map]
  have := count_reads (takeNat_source h 2)
  rw [take2_out] at this
  unfold count at this
  rw [this]; simp

theorem hasSole_reads {c : Proc α} (h : Source t c) : (hasSole c).reads = min 2 c.out.length := by
  unfold hasSole
  rw [Tm.reads_map]
  have := hasMany_reads h
  unfold hasMany at this
  rwa [Tm.reads_map] at this

theorem sole_reads {c : Proc α} (h : Source t c) : (sole c).reads = min 2 c.out.length := by
  unfold sole
  rw [Tm.reads_map]
  have := all_reads (takeNat_source h 2)
  rw [take2_out] at this
  unfold all at this
  rw [this]; simp

theorem sole_value {c : Proc α} (hc : Wf c) (h : 2 ≤ c.out.length ∨ c.fin = .returned) :
    (sole c).final = .ret (soleOf (c.out.take 2)) := by
  unfold sole
  rw [Tm.final_map]
  have := all_value (takeNat_wf 2 hc) (take2_returned hc h)
  unfold all at this
  rw [this, take2_out]
  rfl

theorem mustSole_reads {c : Proc α} (h : Source t c) : (mustSole c).reads = min 2 c.out.length := by
  unfold mustSole; rw [Tm.reads_check]; exact sole_reads h

/-- `MustSole` is the value of a collection of one, and panics for none and
for more than one. -/
theorem mustSole_value {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) {v : α}
    (h : c.out = [v]) : (mustSole c).final = .ret v := by
  unfold mustSole
  rw [Tm.final_check, sole_value hc (Or.inr hr), h]; rfl

theorem mustSole_none {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) (h : c.out = []) :
    (mustSole c).final = .panicked := by
  unfold mustSole
  rw [Tm.final_check, sole_value hc (Or.inr hr), h]; rfl

theorem mustSole_many {c : Proc α} (hc : Wf c) {a b : α} {vs : List α}
    (h : c.out = a :: b :: vs) : (mustSole c).final = .panicked := by
  unfold mustSole
  rw [Tm.final_check, sole_value hc (Or.inl (by simp [h]))]
  simp [h, soleOf, TEnd.check]

/-- Over a source that never returns, `HasMany` and `Sole` still return, and
read two values. -/
theorem hasMany_endless (t : Nat) (f : Nat → α) (fuel : Nat) (hf : 2 ≤ fuel) :
    (hasMany (endless t f fuel)).final = .ret true ∧ (hasMany (endless t f fuel)).reads = 2 := by
  have hl := endless_out_length t f fuel
  refine ⟨?_, ?_⟩
  · rw [hasMany_value (endless_wf t f fuel) (Or.inl (by omega))]; simp [hl]; omega
  · rw [hasMany_reads (endless_source t f fuel), hl]; omega

/-! ## `MarshalJSONTo` -/

theorem marshalArray_value (enc : α → Option String) {c : Proc α} (hc : Wf c) (hr : c.fin = .returned) :
    (marshalArray enc c).final = .ret (if c.out.all (fun v => (enc v).isSome) then
      .doc ("[" ++ ",".intercalate (c.out.filterMap enc) ++ "]") else .err) := by
  unfold marshalArray
  rw [run_value _ hc hr, Loop.value]
  have := (jsonArrayLoop_go enc c.out []).2.2
  show TEnd.ret ((jsonArrayLoop enc).valueFrom c.out []) = _
  rw [this]; simp

/-- The error is at the first value that does not marshal: the values after it
are not read. -/
theorem marshalArray_reads (enc : α → Option String) (h : Source t c) :
    (marshalArray enc c).reads = min (c.out.findIdx (fun v => (enc v).isNone) + 1) c.out.length := by
  unfold marshalArray
  rw [run_reads _ h, (jsonArrayLoop_go enc c.out (jsonArrayLoop enc).init).1]

theorem marshalObject_reads_le (name : κ → Option String) (enc : ν → Option String)
    {c : Proc (κ × ν)} (h : Source t c) : (marshalObject name enc c).reads ≤ c.out.length :=
  consume_reads_le _ h _

theorem marshalObject_value (name : κ → Option String) (enc : ν → Option String)
    {c : Proc (κ × ν)} (hc : Wf c) (hr : c.fin = .returned) :
    (marshalObject name enc c).final = .ret (jsonObjectOf name enc [] [] c.out) := by
  unfold marshalObject
  rw [run_value _ hc hr, Loop.value]
  exact congrArg _ (jsonObjectLoop_value name enc c.out [] [])

/-- A name that is written twice is an error under JSON v2, so a collection
whose first two pairs have the same name is an error whatever follows. -/
theorem marshalObject_duplicate (name : κ → Option String) (enc : ν → Option String)
    (k k' : κ) (a b : ν) (n s : String) (hk : name k = some n) (hk' : name k' = some n)
    (ha : enc a = some s) (rest : List (κ × ν)) :
    jsonObjectOf name enc [] [] ((k, a) :: (k', b) :: rest) = .err := by
  simp [jsonObjectOf, hk, ha, hk']

/-! ## Things that must not be true -/

/-- `Get` returns the first value of a key, not the last, and `ToMap` the last. -/
theorem get_toMap_differ :
    (get (0 : Nat) (ofList 1 [((0 : Nat), 1), (0, 2)])).final = .ret (some (1 : Nat)) ∧
    (toMap (ofList 1 [((0 : Nat), (1 : Nat)), (0, 2)])).final = .ret [(0, 2)] := by
  constructor <;> rfl

/-- `MaxBy` is the largest key, not the value that has it. -/
theorem maxBy_key :
    (maxBy (fun v : Nat => (v : Int) % 3) (ofList 1 [2, 3, 1])).final = .ret (some 2) := by rfl

/-- `HasMany` reads two values, where `Count` reads every value. -/
theorem hasMany_vs_count :
    (hasMany (ofList 1 [1, 2, 3, 4])).reads = 2 ∧ (count (ofList 1 [1, 2, 3, 4])).reads = 4 := by
  constructor <;> rfl

/-- `Last` reads every value, where `First` reads one. -/
theorem last_vs_first :
    (last (ofList 1 [1, 2, 3])).reads = 3 ∧ (first (ofList 1 [1, 2, 3])).reads = 1 := by
  constructor <;> rfl

/-- `After` does not call `match` on the value it returns, and `Before`
does call it on the value that matched. -/
theorem after_before_calls :
    (after (fun v : Nat => v = 1) (ofList 1 [1, 2, 3])).calls = [1] ∧
    (before (fun v : Nat => v = 2) (ofList 1 [1, 2, 3])).calls = [1, 2] := by
  constructor <;> rfl

/-- `Has` of no keys is true over an endless source too. -/
theorem has_nil_endless (t : Nat) (f : Nat → Nat × Nat) (fuel : Nat) :
    (has [] (endless t f fuel)).final = .ret true := by
  simp [has, Tm.final]

/-! ## A source that closes -/

theorem first_closing (t' : Nat) {c : Proc α} (h : Source t c) {v : α} {vs : List α}
    (hv : c.out = v :: vs) : (first (closeWith t' c)).reads = 2 := by
  have hr : ((firstLoop : Loop α Unit (Option α)).go c.out ()).res = .inr (some v) := by
    rw [hv]; exact (firstLoop_go _ _).1
  have h1 := first_reads h
  unfold first Loop.run at h1 ⊢
  rw [consume_closeWith_reads _ t' h, h1, hr, hv]
  simp

/-- A source that closes is read once more by `Contains` when it found a
value, and not when it did not. -/
theorem contains_closing (t' : Nat) (m : α → Bool) {c : Proc α} (h : Source t c) {v : α}
    (hv : v ∈ c.out) (hm : m v = true) :
    (contains m (closeWith t' c)).reads = c.out.findIdx m + 2 := by
  have hr : ((firstWhereLoop true m).go c.out (firstWhereLoop true m).init).res =
      .inr (c.out.find? m) := by
    have := (firstWhereLoop_go true m c.out).2.2
    cases hf : c.out.find? m with
    | none => have := List.find?_eq_none.mp hf v hv; simp [hm] at this
    | some x => rw [this, hf]
  have h1 := contains_reads m h
  have hlt : c.out.findIdx m < c.out.length := List.findIdx_lt_length_of_exists ⟨v, hv, hm⟩
  unfold contains firstWhere at h1 ⊢
  rw [Tm.reads_map] at h1 ⊢
  unfold Loop.run at h1 ⊢
  rw [consume_closeWith_reads _ t' h, h1]
  rw [hr]
  simp only
  omega

end Collect
