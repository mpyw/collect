import Collect.Sources

/-!
# `Range`, `RangeStep` and `Times`

`RangeStep` (`range_step.go`) is a loop over a counter, and what makes it
work is a guard that depends on the machine integer: it adds the step, and
stops when the sum wrapped around the end of the type, did not change, or
passed `to`. Lean's `Int` does not wrap, so a port of the guard to `Int`
would look dead. The model is over an integer type of Go, `IntTy`, which is
its least and greatest value, and `IntTy.wrap` is Go's arithmetic on it:
the value of the type that is congruent to the result. One type stands for
`int`, `int8` to `int64` and `uint`, `uint8` to `uint64`. A theorem holds
for every valid type, and a concrete theorem at `int8` and `int64` is the
instance that shows it is not empty.

A loop that may run for 2^64 values is not a finite process. As with an
endless source (`stream`), the loop has `fuel`, the number of values it may
yield. If it would yield one more, it is `diverge`. A theorem that says
what it yields holds for every fuel, and the one that says it ends takes a
fuel that is at least the number of values. Calling `RangeStep` reads
nothing and runs nothing, and a range has no source: its process has no
`read`.

| Go | Model |
| --- | --- |
| `RangeStep(from, to, step)` of an integer type | `rangeStep T fuel a b step` |
| `Range(from, to)` | `range T fuel a b` |
| `Times(n, f)` | `times fuel n f` |
-/

namespace Collect


/-! ## The integer types -/

/-- An integer type of Go: its least and greatest value. -/
structure IntTy where
  lo : Int
  hi : Int

namespace IntTy

/-- The number of values of the type, which a sum wraps around. -/
def size (T : IntTy) : Int := T.hi - T.lo + 1

/-- Go's arithmetic: the value of the type that is congruent to `z`. A sum
of two values of `int8` that is 128 is -128. -/
def wrap (T : IntTy) (z : Int) : Int := T.lo + (z - T.lo) % T.size

/-- `intN`: the values from -2^(N-1) to 2^(N-1) - 1. -/
def signed (bits : Nat) : IntTy := ⟨-(2 ^ (bits - 1)), 2 ^ (bits - 1) - 1⟩

/-- `uintN`: the values from 0 to 2^N - 1. -/
def unsigned (bits : Nat) : IntTy := ⟨0, 2 ^ bits - 1⟩

/-- `int` is `int64` on the 64-bit machines that the test runs on. -/
def int : IntTy := signed 64

/-- The step `RangeStep` uses, `range_step.go:19-21`: `if step < 0 { step =
-step }`. `-step` wraps, so the least value of a signed type stays negative. -/
def step (T : IntTy) (s : Int) : Int := if s < 0 then T.wrap (-s) else s

/-- What a stored step adds: itself if it is positive, and a negative one,
which is the least value of the type after `-step`, is that value and the
size, as Go's arithmetic adds it. -/
def mag (T : IntTy) (m : Int) : Int := if m < 0 then m + T.size else m

/-- The shape of the types that Go has: they hold 0, they have a positive
greatest value, and either start at 0 or are symmetric but for one more
negative value. -/
structure Valid (T : IntTy) : Prop where
  lo_le : T.lo ≤ 0
  hi_pos : 0 < T.hi
  shape : T.lo = 0 ∨ T.lo = -(T.hi + 1)

end IntTy

namespace Proc

/-! ## A loop that yields `g 0, g 1, ...` until `stop` -/

/-- The shape of the loop of `RangeStep`: it yields `g i` for `i = 0,
1, ...`, and returns at the first `i` for which `stop i` holds, before it
yields `g i`. `fuel` is the number of values it may yield: with no fuel left
it returns if it would stop, and otherwise it is cut (`diverge`), as an
endless source is. -/
def unfoldUntil (g : Nat → α) (stop : Nat → Bool) : Nat → Nat → Proc α
  | 0, i => if stop i then .done else .diverge
  | fuel + 1, i =>
    if stop i then .done
    else .emit (g i) (fun b => if b then unfoldUntil g stop fuel (i + 1) else .done)

/-! ## The loop of an integer `RangeStep` -/

/-- The guard of `range_step.go:29`: `if up && (next <= n || next > to) ||
!up && (next >= n || next < to) { return }`. -/
def rangeStops (up : Bool) (b n next : Int) : Bool :=
  (up && (decide (next ≤ n) || decide (b < next))) ||
    (!up && (decide (n ≤ next) || decide (next < b)))

/-- The loop of `range_step.go:24-33`: `for n := from; yield(n); { next := n
- step; if up { next = n + step }; if <guard> { return }; n = next }`. `m` is
the step after `-step`, and `next` is a sum of the type, which wraps. -/
def rangeLoop (T : IntTy) (up : Bool) (b m : Int) : Nat → Int → Proc Int
  | 0, _ => .diverge
  | fuel + 1, n =>
    .emit n (fun c =>
      if c then
        let next := T.wrap (if up then n + m else n - m)
        if rangeStops up b n next then .done else rangeLoop T up b m fuel next
      else .done)

/-- The collection that `RangeStep` makes of an integer type, for a step
that is not 0: `range_step.go:19-34`. `up := from <= to`, and a negative step
is taken as `-step`. -/
def rangeSeq (T : IntTy) (fuel : Nat) (a b s : Int) : Proc Int :=
  rangeLoop T (decide (a ≤ b)) b (T.step s) fuel a

/-- `RangeStep` of an integer type, `range_step.go:15-35`. A step of 0
panics when called, with `ErrInvalidArgument`, before the sequence is built,
so the call returns none, as `Chunk(0)` does. -/
def rangeStep (T : IntTy) (fuel : Nat) (a b s : Int) : Option (Proc Int) :=
  if s = 0 then none else some (rangeSeq T fuel a b s)

/-- `Range`, `range.go:5-7`: `RangeStep(from, to, 1)`. -/
def range (T : IntTy) (fuel : Nat) (a b : Int) : Option (Proc Int) := rangeStep T fuel a b 1

/-- What a run yields, for a start `a` that goes towards `b` in steps of `s`:
`a` plus or minus `i` times `|s|`. -/
def rangeVal (a b s : Int) (i : Nat) : Int :=
  if a ≤ b then a + (i : Int) * (s.natAbs : Int) else a - (i : Int) * (s.natAbs : Int)

/-- How many values there are: the steps that fit in the distance, and `a`. -/
def rangeCount (a b s : Int) : Nat := (b - a).natAbs / s.natAbs + 1

/-- The values that lie past `b`, which the loop does not yield. -/
def rangeStop (a b s : Int) (i : Nat) : Bool :=
  if a ≤ b then decide (b < rangeVal a b s i) else decide (rangeVal a b s i < b)

end Proc

open Proc

theorem IntTy.size_pos {T : IntTy} (h : T.Valid) : 2 ≤ T.size := by
  have := h.lo_le; have := h.hi_pos; unfold size; omega

/-- A value of the type, wrapped, is the value, when it is in range. -/
theorem IntTy.wrap_in {T : IntTy} (h : T.Valid) {z : Int} (h1 : T.lo ≤ z) (h2 : z ≤ T.hi) :
    T.wrap z = z := by
  have := IntTy.size_pos h
  unfold IntTy.wrap IntTy.size at *
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem IntTy.wrap_above {T : IntTy} (h : T.Valid) {z : Int} (h1 : T.hi < z) (h2 : z ≤ T.hi + T.size) :
    T.wrap z = z - T.size := by
  have := IntTy.size_pos h
  have e : (z - T.lo) % T.size = (z - T.lo - T.size) % T.size := by
    rw [← Int.add_mul_emod_self_right (z - T.lo - T.size) 1 T.size]
    congr 1
    omega
  unfold IntTy.wrap
  rw [e]
  have hs : T.size = T.hi - T.lo + 1 := rfl
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem IntTy.wrap_below {T : IntTy} (h : T.Valid) {z : Int} (h1 : T.lo - T.size ≤ z) (h2 : z < T.lo) :
    T.wrap z = z + T.size := by
  have := IntTy.size_pos h
  have e : (z - T.lo) % T.size = (z - T.lo + T.size) % T.size := by
    rw [← Int.add_mul_emod_self_right (z - T.lo) 1 T.size]
    congr 1
    omega
  unfold IntTy.wrap
  rw [e]
  have hs : T.size = T.hi - T.lo + 1 := rfl
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The three places a sum of two values can fall. -/
theorem IntTy.wrap_cases {T : IntTy} (h : T.Valid) {z : Int} (h1 : T.lo - T.size ≤ z)
    (h2 : z ≤ T.hi + T.size) :
    (T.lo ≤ z ∧ z ≤ T.hi ∧ T.wrap z = z) ∨ (T.hi < z ∧ T.wrap z = z - T.size) ∨
      (z < T.lo ∧ T.wrap z = z + T.size) := by
  by_cases a : z < T.lo
  · exact Or.inr (Or.inr ⟨a, IntTy.wrap_below h h1 a⟩)
  by_cases b : T.hi < z
  · exact Or.inr (Or.inl ⟨b, IntTy.wrap_above h b h2⟩)
  exact Or.inl ⟨by omega, by omega, IntTy.wrap_in h (by omega) (by omega)⟩

/-- The step is a value of the type, and the guard's reading of it. -/
theorem IntTy.step_in {T : IntTy} (h : T.Valid) {s : Int} (h1 : T.lo ≤ s) (h2 : s ≤ T.hi) :
    T.lo ≤ T.step s ∧ T.step s ≤ T.hi := by
  have := IntTy.size_pos h
  have := h.lo_le
  have := h.hi_pos
  have hs : T.size = T.hi - T.lo + 1 := rfl
  unfold IntTy.step
  by_cases hn : s < 0
  · simp only [hn, ↓reduceIte]
    rcases IntTy.wrap_cases h (z := -s) (by omega) (by omega) with ⟨a, b, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ <;>
      omega
  · simp only [hn, ↓reduceIte]
    omega

/-- A step that is not 0 is not 0 after `-step`, and what it adds is its
absolute value, for the least value of a signed type too: `-math.MinInt` is
still negative, and adding it adds 2^63. -/
theorem IntTy.mag_step {T : IntTy} (h : T.Valid) {s : Int} (h1 : T.lo ≤ s) (h2 : s ≤ T.hi) :
    T.mag (T.step s) = s.natAbs := by
  have := IntTy.size_pos h
  have := h.lo_le
  have := h.hi_pos
  have hs : T.size = T.hi - T.lo + 1 := rfl
  have hsh := h.shape
  unfold IntTy.mag IntTy.step
  by_cases hn : s < 0
  · simp only [hn, ↓reduceIte]
    rcases IntTy.wrap_cases h (z := -s) (by omega) (by omega) with ⟨a, b, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ <;>
      omega
  · simp only [hn, ↓reduceIte]
    omega


/-! ## The generic loop: what it yields, how it ends, that it stops -/

theorem unfoldUntil_wf (g : Nat → α) (stop : Nat → Bool) :
    ∀ fuel i, Wf (unfoldUntil g stop fuel i)
  | 0, i => by
    unfold unfoldUntil
    split
    · exact Wf.done
    · exact Wf.diverge
  | fuel + 1, i => by
    unfold unfoldUntil
    split
    · exact Wf.done
    · exact Wf.emit (by simp) (by simpa using unfoldUntil_wf g stop fuel (i + 1))

/-- It reads nothing: its process has no `read`. -/
theorem unfoldUntil_tags (g : Nat → α) (stop : Nat → Bool) :
    ∀ fuel i, (unfoldUntil g stop fuel i).tags = []
  | 0, i => by
    unfold unfoldUntil
    split <;> rfl
  | fuel + 1, i => by
    unfold unfoldUntil
    split
    · rfl
    · simpa [tags] using unfoldUntil_tags g stop fuel (i + 1)

/-- If `stop` first holds at `i + k`, the loop yields `g i`, ..., `g (i + k -
1)`, as far as its fuel goes, and returns if it got there, and is cut if not. -/
theorem unfoldUntil_run (g : Nat → α) (stop : Nat → Bool) :
    ∀ (fuel k i : Nat), stop (i + k) = true → (∀ j, j < k → stop (i + j) = false) →
      (unfoldUntil g stop fuel i).out = (List.range (min fuel k)).map (fun j => g (i + j)) ∧
      (unfoldUntil g stop fuel i).fin = if k ≤ fuel then .returned else .diverged
  | 0, k, i, hk, hb => by
    cases k with
    | zero =>
      have : stop i = true := by simpa using hk
      simp [unfoldUntil, this]
    | succ k =>
      have : stop i = false := by simpa using hb 0 (by omega)
      simp [unfoldUntil, this]
  | fuel + 1, k, i, hk, hb => by
    cases k with
    | zero =>
      have : stop i = true := by simpa using hk
      simp [unfoldUntil, this]
    | succ k =>
      have h0 : stop i = false := by simpa using hb 0 (by omega)
      have ih := unfoldUntil_run g stop fuel k (i + 1)
        (by rw [show i + 1 + k = i + (k + 1) by omega]; exact hk)
        (fun j hj => by
          have := hb (j + 1) (by omega)
          rwa [show i + (j + 1) = i + 1 + j by omega] at this)
      simp only [unfoldUntil, h0, Bool.false_eq_true, ↓reduceIte, out_emit, fin_emit]
      refine ⟨?_, ?_⟩
      · simp only [↓reduceIte, ih.1]
        rw [Nat.succ_min_succ, List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
        congr 1
        apply List.map_congr_left
        intro j _
        simp [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j]
      · simp only [↓reduceIte, ih.2]
        by_cases hh : k ≤ fuel
        · have : k + 1 ≤ fuel + 1 := by omega
          simp [hh, this]
        · have : ¬ k + 1 ≤ fuel + 1 := by omega
          simp [hh, this]

/-- A loop that never stops yields as many values as it has fuel, and is cut. -/
theorem unfoldUntil_endless (g : Nat → α) (stop : Nat → Bool) :
    ∀ (fuel i : Nat), (∀ j, stop (i + j) = false) →
      (unfoldUntil g stop fuel i).out = (List.range fuel).map (fun j => g (i + j)) ∧
      (unfoldUntil g stop fuel i).fin = .diverged
  | 0, i, hs => by
    have : stop i = false := by simpa using hs 0
    simp [unfoldUntil, this]
  | fuel + 1, i, hs => by
    have h0 : stop i = false := by simpa using hs 0
    have ih := unfoldUntil_endless g stop fuel (i + 1)
      (fun j => by have := hs (j + 1); rwa [show i + (j + 1) = i + 1 + j by omega] at this)
    simp only [unfoldUntil, h0, Bool.false_eq_true, ↓reduceIte, out_emit, fin_emit]
    refine ⟨?_, ?_⟩
    · simp only [↓reduceIte, ih.1]
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      simp [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j]
    · simpa using ih.2

/-! ## The guard of the integer loop

`next` is the sum of the type, which wraps. The guard says stop when the sum
did not go the way it should, which is how it sees a wrap, or when it passed
`to`. For a step of `1` to `size - 1` that is the same as asking whether the
number that is not wrapped, `n + mag m`, passes `to`, and when the loop goes
on, `next` is that number. -/

theorem rangeStops_up {T : IntTy} (h : T.Valid) {n b m : Int} (hn1 : T.lo ≤ n) (hn2 : n ≤ T.hi)
    (hb : b ≤ T.hi) (hm1 : T.lo ≤ m) (hm2 : m ≤ T.hi) (hm0 : m ≠ 0) :
    (rangeStops true b n (T.wrap (n + m)) = true ↔ b < n + T.mag m) ∧
      (¬ b < n + T.mag m → T.wrap (n + m) = n + T.mag m) := by
  have hs : T.size = T.hi - T.lo + 1 := rfl
  have := h.lo_le
  have := h.hi_pos
  have := IntTy.size_pos h
  have hw := IntTy.wrap_cases h (z := n + m) (by omega) (by omega)
  unfold IntTy.mag
  simp only [rangeStops, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
    Bool.or_eq_true, decide_eq_true_eq]
  by_cases hm : m < 0 <;> simp only [hm, ↓reduceIte] <;>
    rcases hw with ⟨a, c, d⟩ | ⟨a, d⟩ | ⟨a, d⟩ <;> omega

theorem rangeStops_down {T : IntTy} (h : T.Valid) {n b m : Int} (hn1 : T.lo ≤ n) (hn2 : n ≤ T.hi)
    (hb : T.lo ≤ b) (hm1 : T.lo ≤ m) (hm2 : m ≤ T.hi) (hm0 : m ≠ 0) :
    (rangeStops false b n (T.wrap (n - m)) = true ↔ n - T.mag m < b) ∧
      (¬ n - T.mag m < b → T.wrap (n - m) = n - T.mag m) := by
  have hs : T.size = T.hi - T.lo + 1 := rfl
  have := h.lo_le
  have := h.hi_pos
  have := IntTy.size_pos h
  have hw := IntTy.wrap_cases h (z := n - m) (by omega) (by omega)
  unfold IntTy.mag
  simp only [rangeStops, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq]
  by_cases hm : m < 0 <;> simp only [hm, ↓reduceIte] <;>
    rcases hw with ⟨a, c, d⟩ | ⟨a, d⟩ | ⟨a, d⟩ <;> omega

/-! ## The values -/

theorem rangeVal_zero (a b s : Int) : rangeVal a b s 0 = a := by
  unfold rangeVal
  split <;> simp

theorem rangeVal_succ (a b s : Int) (i : Nat) :
    rangeVal a b s (i + 1) =
      if a ≤ b then rangeVal a b s i + s.natAbs else rangeVal a b s i - s.natAbs := by
  unfold rangeVal
  split
  · simp [Int.add_mul]; omega
  · simp [Int.add_mul]; omega

/-- The loop is `unfoldUntil` of the numbers, and it stops where the numbers
pass `to`. This is the theorem that the guard and its wrap are for: as long
as the number is a value of the type, the loop's next value is the true sum
of `n` and the step, and the guard is true exactly when that sum passes `to`. -/
theorem rangeLoop_eq {T : IntTy} (h : T.Valid) {a b s : Int} (hb1 : T.lo ≤ b) (hb2 : b ≤ T.hi)
    (hs1 : T.lo ≤ s) (hs2 : s ≤ T.hi) (hs0 : s ≠ 0) :
    ∀ (fuel i : Nat), T.lo ≤ rangeVal a b s i → rangeVal a b s i ≤ T.hi →
      rangeStop a b s i = false →
      rangeLoop T (decide (a ≤ b)) b (T.step s) fuel (rangeVal a b s i) =
        unfoldUntil (rangeVal a b s) (rangeStop a b s) fuel i
  | 0, i, _, _, hst => by simp [rangeLoop, unfoldUntil, hst]
  | fuel + 1, i, hl, hh, hst => by
    have hm := IntTy.step_in h hs1 hs2
    have hmag := IntTy.mag_step h hs1 hs2
    have hm0 : T.step s ≠ 0 := by
      intro e
      rw [e] at hmag
      simp [IntTy.mag] at hmag
      omega
    have hsucc := rangeVal_succ a b s i
    unfold rangeLoop unfoldUntil
    simp only [hst, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext c
    cases c with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      by_cases hup : a ≤ b
      · simp only [hup, decide_true, ↓reduceIte] at hsucc ⊢
        have key := rangeStops_up h (n := rangeVal a b s i) (b := b) (m := T.step s) hl hh hb2
          hm.1 hm.2 hm0
        rw [hmag] at key
        simp only [rangeStop, hup, ↓reduceIte, decide_eq_false_iff_not] at hst
        by_cases hs' : b < rangeVal a b s i + (s.natAbs : Int)
        · have e1 : rangeStops true b (rangeVal a b s i)
              (T.wrap (rangeVal a b s i + T.step s)) = true := key.1.2 hs'
          have e2 : rangeStop a b s (i + 1) = true := by
            simp only [rangeStop, hup, ↓reduceIte, decide_eq_true_eq]
            omega
          rw [e1]
          cases fuel <;> simp [unfoldUntil, e2]
        · have e1 : rangeStops true b (rangeVal a b s i)
              (T.wrap (rangeVal a b s i + T.step s)) = false := by
            cases hr : rangeStops true b (rangeVal a b s i)
                (T.wrap (rangeVal a b s i + T.step s))
            · rfl
            · exact absurd (key.1.1 hr) hs'
          have e2 : rangeStop a b s (i + 1) = false := by
            simp only [rangeStop, hup, ↓reduceIte, decide_eq_false_iff_not]
            omega
          rw [e1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [key.2 hs', ← hsucc]
          have ih := rangeLoop_eq (a := a) h hb1 hb2 hs1 hs2 hs0 fuel (i + 1) (by omega) (by omega) e2
          simpa [hup] using ih
      · simp only [hup, decide_false, Bool.false_eq_true, ↓reduceIte] at hsucc ⊢
        have key := rangeStops_down h (n := rangeVal a b s i) (b := b) (m := T.step s) hl hh hb1
          hm.1 hm.2 hm0
        rw [hmag] at key
        simp only [rangeStop, hup, ↓reduceIte, decide_eq_false_iff_not] at hst
        by_cases hs' : rangeVal a b s i - (s.natAbs : Int) < b
        · have e1 : rangeStops false b (rangeVal a b s i)
              (T.wrap (rangeVal a b s i - T.step s)) = true := key.1.2 hs'
          have e2 : rangeStop a b s (i + 1) = true := by
            simp only [rangeStop, hup, ↓reduceIte, decide_eq_true_eq]
            omega
          rw [e1]
          cases fuel <;> simp [unfoldUntil, e2]
        · have e1 : rangeStops false b (rangeVal a b s i)
              (T.wrap (rangeVal a b s i - T.step s)) = false := by
            cases hr : rangeStops false b (rangeVal a b s i)
                (T.wrap (rangeVal a b s i - T.step s))
            · rfl
            · exact absurd (key.1.1 hr) hs'
          have e2 : rangeStop a b s (i + 1) = false := by
            simp only [rangeStop, hup, ↓reduceIte, decide_eq_false_iff_not]
            omega
          rw [e1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [key.2 hs', ← hsucc]
          have ih := rangeLoop_eq (a := a) h hb1 hb2 hs1 hs2 hs0 fuel (i + 1) (by omega) (by omega) e2
          simpa [hup] using ih

/-! ## Where the numbers pass `to` -/

/-- The numbers are in `[a, b]` or `[b, a]` as long as they are yielded, and
the first one past `b` is the `rangeCount`th: `(b - a) / |s|` steps fit, and
`a` is one more. -/
theorem rangeStop_count {a b s : Int} (hs0 : s ≠ 0) :
    rangeStop a b s (rangeCount a b s) = true ∧
      ∀ j, j < rangeCount a b s → rangeStop a b s j = false := by
  have hpos : 0 < s.natAbs := by omega
  have hdm := Nat.div_add_mod' (b - a).natAbs s.natAbs
  have hlt := Nat.mod_lt (b - a).natAbs hpos
  generalize hq : (b - a).natAbs / s.natAbs = q at hdm
  generalize hr : (b - a).natAbs % s.natAbs = r at hdm hlt
  have hc : rangeCount a b s = q + 1 := by simp [rangeCount, hq]
  rw [hc]
  by_cases hup : a ≤ b
  · refine ⟨?_, ?_⟩
    · simp only [rangeStop, rangeVal, hup, ↓reduceIte, decide_eq_true_eq]
      have : ((q + 1 : Nat) : Int) * (s.natAbs : Int) = (q : Int) * (s.natAbs : Int) + s.natAbs := by
        simp [Int.add_mul]
      have h2 : ((q * s.natAbs : Nat) : Int) = (q : Int) * (s.natAbs : Int) := by simp
      omega
    · intro j hj
      simp only [rangeStop, rangeVal, hup, ↓reduceIte, decide_eq_false_iff_not]
      have h1 : j * s.natAbs ≤ q * s.natAbs := Nat.mul_le_mul_right _ (by omega)
      have h2 : ((j * s.natAbs : Nat) : Int) = (j : Int) * (s.natAbs : Int) := by simp
      have h3 : ((q * s.natAbs : Nat) : Int) = (q : Int) * (s.natAbs : Int) := by simp
      omega
  · refine ⟨?_, ?_⟩
    · simp only [rangeStop, rangeVal, hup, ↓reduceIte, decide_eq_true_eq]
      have : ((q + 1 : Nat) : Int) * (s.natAbs : Int) = (q : Int) * (s.natAbs : Int) + s.natAbs := by
        simp [Int.add_mul]
      have h2 : ((q * s.natAbs : Nat) : Int) = (q : Int) * (s.natAbs : Int) := by simp
      omega
    · intro j hj
      simp only [rangeStop, rangeVal, hup, ↓reduceIte, decide_eq_false_iff_not]
      have h1 : j * s.natAbs ≤ q * s.natAbs := Nat.mul_le_mul_right _ (by omega)
      have h2 : ((j * s.natAbs : Nat) : Int) = (j : Int) * (s.natAbs : Int) := by simp
      have h3 : ((q * s.natAbs : Nat) : Int) = (q : Int) * (s.natAbs : Int) := by simp
      omega

theorem rangeStop_zero {a b : Int} (s : Int) : rangeStop a b s 0 = false := by
  by_cases hup : a ≤ b
  · simp [rangeStop, rangeVal, hup]
  · simp [rangeStop, rangeVal, hup]; omega

/-- **What `RangeStep` yields, and how it ends.** For an integer type, a
`from`, `to` and `step` that are values of it, and a step that is not 0, the
run yields `from`, `from + |step|`, ... up to `to` (down, if `to < from`),
as far as the fuel goes: `rangeCount` values in all, which is
`(to - from) / |step| + 1`. It returns if it got there, and is cut if not.
Nothing wraps: the guard stopped the loop before the sum left the type. -/
theorem rangeSeq_run {T : IntTy} (h : T.Valid) {a b s : Int} (ha1 : T.lo ≤ a) (ha2 : a ≤ T.hi)
    (hb1 : T.lo ≤ b) (hb2 : b ≤ T.hi) (hs1 : T.lo ≤ s) (hs2 : s ≤ T.hi) (hs0 : s ≠ 0)
    (fuel : Nat) :
    (rangeSeq T fuel a b s).out =
        (List.range (min fuel (rangeCount a b s))).map (rangeVal a b s) ∧
      (rangeSeq T fuel a b s).fin = if rangeCount a b s ≤ fuel then .returned else .diverged := by
  have e : rangeSeq T fuel a b s = unfoldUntil (rangeVal a b s) (rangeStop a b s) fuel 0 := by
    have := rangeLoop_eq h hb1 hb2 hs1 hs2 hs0 fuel 0
      (by rw [rangeVal_zero]; exact ha1) (by rw [rangeVal_zero]; exact ha2) (rangeStop_zero s)
    rw [rangeVal_zero] at this
    exact this
  have hc := rangeStop_count (a := a) (b := b) hs0
  have := unfoldUntil_run (rangeVal a b s) (rangeStop a b s) fuel (rangeCount a b s) 0
    (by simpa using hc.1) (fun j hj => by simpa using hc.2 j hj)
  rw [e]
  simpa using this

/-- **The last number of `RangeStep`.** With fuel for every number, the run
ends at the number `(to - from) / |step|` steps from `from`: the last that
does not pass `to`. `RangeStep(0, 10, 3)` ends at 9. -/
theorem rangeSeq_last {T : IntTy} (h : T.Valid) {a b s : Int} (ha1 : T.lo ≤ a) (ha2 : a ≤ T.hi)
    (hb1 : T.lo ≤ b) (hb2 : b ≤ T.hi) (hs1 : T.lo ≤ s) (hs2 : s ≤ T.hi) (hs0 : s ≠ 0)
    {fuel : Nat} (hfuel : rangeCount a b s ≤ fuel) :
    (rangeSeq T fuel a b s).out.getLast? =
      some (rangeVal a b s ((b - a).natAbs / s.natAbs)) := by
  rw [(rangeSeq_run h ha1 ha2 hb1 hb2 hs1 hs2 hs0 fuel).1, Nat.min_eq_right hfuel]
  simp [rangeCount, List.range_succ]

/-- **When `RangeStep` yields `to`.** With fuel for every number, `to` is
among them exactly when `|step|` divides the distance from `from`:
`RangeStep(0, 9, 3)` yields 9, and `RangeStep(0, 10, 3)` does not yield 10.
This is why a float range is not offered: whether `3 * 0.1` reaches `0.3`
is rounding's, not the distance's. -/
theorem rangeSeq_mem_to {T : IntTy} (h : T.Valid) {a b s : Int} (ha1 : T.lo ≤ a) (ha2 : a ≤ T.hi)
    (hb1 : T.lo ≤ b) (hb2 : b ≤ T.hi) (hs1 : T.lo ≤ s) (hs2 : s ≤ T.hi) (hs0 : s ≠ 0)
    {fuel : Nat} (hfuel : rangeCount a b s ≤ fuel) :
    b ∈ (rangeSeq T fuel a b s).out ↔ s.natAbs ∣ (b - a).natAbs := by
  rw [(rangeSeq_run h ha1 ha2 hb1 hb2 hs1 hs2 hs0 fuel).1, Nat.min_eq_right hfuel]
  simp only [List.mem_map, List.mem_range]
  have hpos : 0 < s.natAbs := by omega
  constructor
  · rintro ⟨i, -, hi⟩
    refine ⟨i, ?_⟩
    have h2 : ((s.natAbs * i : Nat) : Int) = (i : Int) * (s.natAbs : Int) := by
      simp [Int.mul_comm]
    by_cases hup : a ≤ b <;> simp only [rangeVal, hup, ↓reduceIte] at hi <;> omega
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_, ?_⟩
    · simp [rangeCount, hq, Nat.mul_div_cancel_left _ hpos]
    · have h2 : ((s.natAbs * q : Nat) : Int) = (q : Int) * (s.natAbs : Int) := by
        simp [Int.mul_comm]
      by_cases hup : a ≤ b <;> simp only [rangeVal, hup, ↓reduceIte] <;> omega

/-! ## It stops, and reads nothing, whatever the type and the step -/

theorem rangeLoop_wf (T : IntTy) (up : Bool) (b m : Int) :
    ∀ fuel n, Wf (rangeLoop T up b m fuel n)
  | 0, n => by simp only [rangeLoop]; exact Wf.diverge
  | fuel + 1, n => by
    simp only [rangeLoop]
    refine Wf.emit (by simp) ?_
    simp only [↓reduceIte]
    generalize T.wrap (if up = true then n + m else n - m) = next
    by_cases hst : rangeStops up b n next = true
    · simp only [hst, ↓reduceIte]
      exact Wf.done
    · simp only [hst, ↓reduceIte]
      exact rangeLoop_wf T up b m fuel _

theorem rangeLoop_tags (T : IntTy) (up : Bool) (b m : Int) :
    ∀ fuel n, (rangeLoop T up b m fuel n).tags = []
  | 0, n => by simp [rangeLoop, tags]
  | fuel + 1, n => by
    simp only [rangeLoop, tags, ↓reduceIte]
    generalize T.wrap (if up = true then n + m else n - m) = next
    by_cases hst : rangeStops up b n next = true
    · simp only [hst, ↓reduceIte, tags]
    · simp only [hst, ↓reduceIte]
      exact rangeLoop_tags T up b m fuel _

/-- After `yield` returns false, `RangeStep` calls it no more and returns, for
every consumer, every type, and every step: this does not depend on the
arithmetic. -/
theorem rangeSeq_wf (T : IntTy) (fuel : Nat) (a b s : Int) : Wf (rangeSeq T fuel a b s) :=
  rangeLoop_wf T _ b _ fuel a

theorem rangeSeq_stops (T : IntTy) (fuel : Nat) (a b s : Int) : Stops (rangeSeq T fuel a b s) :=
  (rangeSeq_wf T fuel a b s).stops

/-- A range has no source, so it reads nothing, when called or when run. -/
theorem rangeSeq_tags (T : IntTy) (fuel : Nat) (a b s : Int) : (rangeSeq T fuel a b s).tags = [] :=
  rangeLoop_tags T _ b _ fuel a

theorem rangeSeq_nreads (T : IntTy) (fuel : Nat) (a b s : Int) :
    (rangeSeq T fuel a b s).nreads = 0 := by
  rw [nreads_eq_tags, rangeSeq_tags]
  rfl

/-- Against a consumer that stops at the `j`th value, it yields the first
`j + 1` numbers, and returns. -/
theorem rangeSeq_yields_stopAt (T : IntTy) (fuel : Nat) (a b s : Int) (j : Nat) :
    yields ((rangeSeq T fuel a b s).trace (stopAt j)).1 = (rangeSeq T fuel a b s).out.take (j + 1) :=
  (rangeSeq_wf T fuel a b s).yields_stopAt j

/-- Calling `RangeStep` with a step of 0 panics, before the sequence is
built. -/
theorem rangeStep_zero_panics (T : IntTy) (fuel : Nat) (a b : Int) :
    rangeStep T fuel a b 0 = none := by
  simp [rangeStep]

theorem rangeStep_returns (T : IntTy) (fuel : Nat) (a b s : Int) (h : s ≠ 0) :
    rangeStep T fuel a b s = some (rangeSeq T fuel a b s) := by
  simp [rangeStep, h]

/-- `Range` is `RangeStep` with a step of 1. -/
theorem range_eq_rangeStep (T : IntTy) (fuel : Nat) (a b : Int) :
    range T fuel a b = rangeStep T fuel a b 1 := rfl

theorem range_returns (T : IntTy) (fuel : Nat) (a b : Int) :
    range T fuel a b = some (rangeSeq T fuel a b 1) := rangeStep_returns T fuel a b 1 (by omega)

/-! ## A negative step counts as its absolute value -/

/-- `RangeStep(a, b, -s)` is `RangeStep(a, b, s)`, as processes, for every
step that has a negation in the type. The least value of a signed type has
none (`-math.MinInt` is `math.MinInt`), and is covered by `rangeSeq_run`: it
adds `2^63`. -/
theorem rangeSeq_neg {T : IntTy} (h : T.Valid) {s : Int} (hs1 : T.lo ≤ s) (hs2 : s ≤ T.hi)
    (hn1 : T.lo ≤ -s) (hn2 : -s ≤ T.hi) (fuel : Nat) (a b : Int) :
    rangeSeq T fuel a b (-s) = rangeSeq T fuel a b s := by
  unfold rangeSeq IntTy.step
  by_cases h1 : s < 0
  · have h2 : ¬ -s < 0 := by omega
    simp only [h1, h2, ↓reduceIte, Int.neg_neg]
    rw [IntTy.wrap_in h hn1 hn2]
  · by_cases h3 : s = 0
    · subst h3; simp
    · have h2 : -s < 0 := by omega
      simp only [h1, h2, ↓reduceIte, Int.neg_neg]
      rw [IntTy.wrap_in h hs1 hs2]

/-! ## Each guard needs its counterexample

The guard of the loop has two clauses for each direction, and a step has two
rules before it. Each is shown by the run of the loop without it. -/

/-- The guard without its first clause: it stops when the next number passes
`to`, and does not see a sum that wrapped. -/
def rangeStopsNoWrap (up : Bool) (b next : Int) : Bool :=
  (up && decide (b < next)) || (!up && decide (next < b))

/-- The loop with that guard. -/
def rangeLoopNoWrap (T : IntTy) (up : Bool) (b m : Int) : Nat → Int → Proc Int
  | 0, _ => .diverge
  | fuel + 1, n =>
    .emit n (fun c =>
      if c then
        let next := T.wrap (if up then n + m else n - m)
        if rangeStopsNoWrap up b next then .done else rangeLoopNoWrap T up b m fuel next
      else .done)

/-- The guard without its second clause: it stops when the sum wrapped, and
does not look at `to`. -/
def rangeStopsNoTo (up : Bool) (n next : Int) : Bool :=
  (up && decide (next ≤ n)) || (!up && decide (n ≤ next))

def rangeLoopNoTo (T : IntTy) (up : Bool) (m : Int) : Nat → Int → Proc Int
  | 0, _ => .diverge
  | fuel + 1, n =>
    .emit n (fun c =>
      if c then
        let next := T.wrap (if up then n + m else n - m)
        if rangeStopsNoTo up n next then .done else rangeLoopNoTo T up m fuel next
      else .done)

/-- Without the check that the sum wrapped, `RangeStep[int8](126, 127, 2)`
goes round the type for ever: 126, then 128, which is -128, which is not past
127, and so on, whatever the fuel. -/
theorem rangeLoopNoWrap_goes_round :
    ∀ (fuel : Nat) (n : Int), -128 ≤ n → n ≤ 126 → n % 2 = 0 →
      (rangeLoopNoWrap (IntTy.signed 8) true 127 2 fuel n).fin = .diverged
  | 0, n, _, _, _ => by simp [rangeLoopNoWrap]
  | fuel + 1, n, h1, h2, h3 => by
    have hw : (IntTy.signed 8).wrap (n + 2) = if n + 2 = 128 then -128 else n + 2 := by
      simp only [IntTy.wrap, IntTy.signed, IntTy.size, Nat.reduceSub, Int.reducePow,
        Int.reduceSub, Int.reduceNeg, Int.reduceAdd]
      split <;> omega
    simp only [rangeLoopNoWrap, fin_emit, ↓reduceIte, hw]
    by_cases h4 : n + 2 = 128
    · have := rangeLoopNoWrap_goes_round fuel (-128) (by omega) (by omega) (by omega)
      simp [h4, rangeStopsNoWrap, this]
    · have h5 : ¬ 127 < n + 2 := by omega
      have := rangeLoopNoWrap_goes_round fuel (n + 2) (by omega) (by omega) (by omega)
      simp [h4, rangeStopsNoWrap, h5, this]

/-- And the loop that has the check stops after the one value. -/
theorem rangeSeq_int8_wrap_stops :
    (rangeSeq (IntTy.signed 8) 3 126 127 2).out = [126] ∧
      (rangeSeq (IntTy.signed 8) 3 126 127 2).fin = .returned := by
  decide

/-- Without the check that the number passed `to`, `RangeStep[int8](0, 5, 2)`
goes on to the end of the type: 0 to 126, which is 64 numbers, where the loop
that has it yields 0, 2 and 4. -/
theorem rangeLoopNoTo_passes_to :
    (rangeLoopNoTo (IntTy.signed 8) true 2 70 0).out.length = 64 ∧
      (rangeSeq (IntTy.signed 8) 70 0 5 2).out = [0, 2, 4] := by
  decide

/-- A negative step that is not made positive makes `RangeStep(0, 10, -2)`
stop at once: the next number is below `0`, which the guard reads as a wrap.
With `-step` it counts 0, 2, ..., 10. -/
theorem rangeLoop_no_abs_needed :
    (rangeLoop (IntTy.signed 8) true 10 (-2) 8 0).out = [0] ∧
      (rangeSeq (IntTy.signed 8) 8 0 10 (-2)).out = [0, 2, 4, 6, 8, 10] := by
  decide

/-- A step of 0 would not loop for ever: the guard stops it after the first
number. The panic is a decision of the contract, as Laravel throws, and not a
guard against a loop that does not end. -/
theorem rangeLoop_zero_step {T : IntTy} (h : T.Valid) {up : Bool} {b n : Int} (h1 : T.lo ≤ n)
    (h2 : n ≤ T.hi) (fuel : Nat) :
    (rangeLoop T up b 0 (fuel + 1) n).out = [n] ∧
      (rangeLoop T up b 0 (fuel + 1) n).fin = .returned := by
  have hw : T.wrap n = n := IntTy.wrap_in h h1 h2
  cases up <;> simp [rangeLoop, rangeStops, hw]

/-! ### The edges of the types, which are instances of `rangeSeq_run` -/

theorem int8_valid : (IntTy.signed 8).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem int16_valid : (IntTy.signed 16).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem int32_valid : (IntTy.signed 32).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem int64_valid : (IntTy.signed 64).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem int_valid : IntTy.int.Valid := int64_valid

theorem uint8_valid : (IntTy.unsigned 8).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem uint16_valid : (IntTy.unsigned 16).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem uint32_valid : (IntTy.unsigned 32).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem uint64_valid : (IntTy.unsigned 64).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `Range(math.MaxInt - 1, math.MaxInt)` ends at `math.MaxInt`: the sum
after it wraps to `math.MinInt`, and the guard sees it. -/
theorem range_maxInt_ends :
    (rangeSeq IntTy.int 4 9223372036854775806 9223372036854775807 1).out =
      [9223372036854775806, 9223372036854775807] ∧
    (rangeSeq IntTy.int 4 9223372036854775806 9223372036854775807 1).fin = .returned := by
  decide

/-- `RangeStep(math.MinInt + 1, math.MinInt, -1)` counts down to the least
value and ends: the next number wraps to `math.MaxInt`. -/
theorem range_minInt_ends :
    (rangeSeq IntTy.int 4 (-9223372036854775807) (-9223372036854775808) (-1)).out =
      [-9223372036854775807, -9223372036854775808] ∧
    (rangeSeq IntTy.int 4 (-9223372036854775807) (-9223372036854775808) (-1)).fin = .returned := by
  decide

/-- A step of `math.MinInt`, whose negation is itself, adds 2^63: from -1 it
reaches `math.MaxInt`, and from 0 it goes nowhere. -/
theorem rangeStep_minInt_step :
    (rangeSeq IntTy.int 4 (-1) 9223372036854775807 (-9223372036854775808)).out =
      [-1, 9223372036854775807] ∧
    (rangeSeq IntTy.int 4 0 9223372036854775807 (-9223372036854775808)).out = [0] ∧
    (rangeSeq IntTy.int 4 9223372036854775807 (-1) (-9223372036854775808)).out =
      [9223372036854775807, -1] := by
  decide

/-- An unsigned range counts down and up, and does not wrap at `0` or at the
greatest value. -/
theorem rangeStep_unsigned_edges :
    (rangeSeq (IntTy.unsigned 8) 4 250 255 5).out = [250, 255] ∧
    (rangeSeq (IntTy.unsigned 8) 4 255 255 1).out = [255] ∧
    (rangeSeq (IntTy.unsigned 8) 4 3 0 2).out = [3, 1] ∧
    (rangeSeq (IntTy.unsigned 8) 4 0 255 255).out = [0, 255] := by
  decide

/-- The instances: `RangeStep(0, 9, 3)` yields 9, and `RangeStep(0, 10, 3)`
ends at 9 without 10, through the theorems. -/
theorem rangeSeq_mem_to_instances :
    (9 ∈ (rangeSeq IntTy.int 4 0 9 3).out) ∧ ¬ (10 ∈ (rangeSeq IntTy.int 4 0 10 3).out) ∧
      (rangeSeq IntTy.int 4 0 10 3).out.getLast? = some 9 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (rangeSeq_mem_to int_valid (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).2 ⟨3, rfl⟩
  · rw [rangeSeq_mem_to int_valid (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [rangeSeq_last int_valid (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide

end Collect
