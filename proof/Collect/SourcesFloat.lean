import Collect.SourcesRange

/-!
# `RangeStep` of a float

A float range does not add the step: it computes `from ± i * step`, as PHP's
`range` does, so that rounding does not build up (`range_step.go:46-73`). The
value of a float sum is Lean's `Float`, which the kernel cannot compute, so
no theorem here says what a float is. What the theorems say is the shape of
the loop, over the operations of any float type: where it stops, that it reads
nothing, and that it yields `from` first. The values themselves are checked
against Go by the differential test, bit for bit.

The operations are a record, `FOps`, so that the one definition is `float64`
and `float32`: Go's `N(N(i) * step)` rounds the product to the type before it
adds.
-/

namespace Collect

namespace Proc

/-- The operations of a float type that the loop uses. -/
structure FOps (F : Type) where
  ofNat : Nat → F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  neg : F → F
  lt : F → F → Bool
  le : F → F → Bool
  beq : F → F → Bool

/-- `float64`. -/
def FOps.f64 : FOps Float where
  ofNat := Float.ofNat
  add := Float.add
  sub := Float.sub
  mul := Float.mul
  neg := Float.neg
  lt x y := decide (x < y)
  le x y := decide (x ≤ y)
  beq := Float.beq

/-- `float32`. -/
def FOps.f32 : FOps Float32 where
  ofNat := Float32.ofNat
  add := Float32.add
  sub := Float32.sub
  mul := Float32.mul
  neg := Float32.neg
  lt x y := decide (x < y)
  le x y := decide (x ≤ y)
  beq := Float32.beq

variable {F : Type} (O : FOps F)

/-- A NaN is the only value that is not equal to itself, `range_step.go:25`. -/
def FOps.isNaN (x : F) : Bool := !O.beq x x

/-- The `i`th number, `range_step.go:56-67`: `from` for `i == 0`, and for the
rest `from + N(N(i) * step)`, or `from - ` that when counting down. The first
is `from` plus a zero, as Go has it, because `0 * step` of an infinite step is
NaN. -/
def FOps.val (up : Bool) (a step : F) (i : Nat) : F :=
  let offset := if 0 < i then O.mul (O.ofNat i) step else O.ofNat 0
  if up then O.add a offset else O.sub a offset

/-- The check of `range_step.go:68-70`, before the `i`th number is yielded
(and never before the first): it is NaN, it did not change from the last, or
it passed `to`. -/
def FOps.stop (up : Bool) (a b step : F) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let n := O.val up a step (i + 1)
    let last := O.val up a step i
    O.isNaN n || O.beq n last || (up && O.lt b n) || (!up && O.lt n b)

/-- What `RangeStep` makes of a float, for a step that is not 0 and has been
made positive. A NaN in any argument gives no numbers, `range_step.go:27-29`. -/
def floatSeq (fuel : Nat) (a b step : F) : Proc F :=
  if O.isNaN a || O.isNaN b || O.isNaN step then .done
  else
    let up := O.le a b
    unfoldUntil (O.val up a step) (O.stop up a b step) fuel 0

/-- `RangeStep` of a float, `range_step.go:15-24`: `step == 0` panics when
called, and a negative step is negated. -/
def floatStep (fuel : Nat) (a b step : F) : Option (Proc F) :=
  if O.beq step (O.ofNat 0) then none
  else some (floatSeq O fuel a b (if O.lt step (O.ofNat 0) then O.neg step else step))

end Proc

open Proc

variable {F : Type} (O : FOps F)

/-- Every method of the slice may be run against a consumer that stops where
it likes: a float range stops when `yield` says so, and does not call it
again, whatever its values are. -/
theorem floatSeq_wf (fuel : Nat) (a b step : F) : Wf (floatSeq O fuel a b step) := by
  unfold floatSeq
  split
  · exact Wf.done
  · exact unfoldUntil_wf _ _ _ _

theorem floatSeq_stops (fuel : Nat) (a b step : F) : Stops (floatSeq O fuel a b step) :=
  (floatSeq_wf O fuel a b step).stops

/-- A float range has no source: it reads nothing. -/
theorem floatSeq_tags (fuel : Nat) (a b step : F) : (floatSeq O fuel a b step).tags = [] := by
  unfold floatSeq
  split
  · rfl
  · exact unfoldUntil_tags _ _ _ _

theorem floatSeq_nreads (fuel : Nat) (a b step : F) : (floatSeq O fuel a b step).nreads = 0 := by
  rw [nreads_eq_tags, floatSeq_tags]
  rfl

/-- A NaN in `from`, `to` or `step` gives no numbers. -/
theorem floatSeq_nan (fuel : Nat) (a b step : F)
    (h : (O.isNaN a || O.isNaN b || O.isNaN step) = true) : floatSeq O fuel a b step = .done := by
  simp [floatSeq, h]

/-- The check is not made before the first number, so a range of floats that
is not NaN yields `from` (plus a zero) first, whatever the step. -/
theorem floatSeq_first (fuel : Nat) (a b step : F)
    (h : (O.isNaN a || O.isNaN b || O.isNaN step) = false) :
    (floatSeq O (fuel + 1) a b step).out.head? = some (O.val (O.le a b) a step 0) := by
  simp [floatSeq, h, unfoldUntil, FOps.stop, out_emit]

/-- If the check first holds at the `k`th number, the range yields the
numbers before it, as far as the fuel goes, and returns if it got there. -/
theorem floatSeq_run (fuel : Nat) (a b step : F)
    (h : (O.isNaN a || O.isNaN b || O.isNaN step) = false) (k : Nat)
    (hk : O.stop (O.le a b) a b step k = true)
    (hb : ∀ j, j < k → O.stop (O.le a b) a b step j = false) :
    (floatSeq O fuel a b step).out = (List.range (min fuel k)).map (O.val (O.le a b) a step) ∧
      (floatSeq O fuel a b step).fin = if k ≤ fuel then .returned else .diverged := by
  simp only [floatSeq, h, Bool.false_eq_true, ↓reduceIte]
  simpa using unfoldUntil_run (O.val (O.le a b) a step) (O.stop (O.le a b) a b step) fuel k 0
    (by simpa using hk) (fun j hj => by simpa using hb j hj)

/-- A step of 0 panics when called. -/
theorem floatStep_zero (fuel : Nat) (a b step : F) (h : O.beq step (O.ofNat 0) = true) :
    floatStep O fuel a b step = none := by
  simp [floatStep, h]

theorem floatStep_returns (fuel : Nat) (a b step : F) (h : O.beq step (O.ofNat 0) = false) :
    floatStep O fuel a b step =
      some (floatSeq O fuel a b (if O.lt step (O.ofNat 0) then O.neg step else step)) := by
  simp [floatStep, h]

end Collect
