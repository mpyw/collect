import Collect.Laws

/-!
# Chains

A chain is a list of methods applied one after another, as
`c.Filter(...).Map(...).Take(...)` is. The theorems here are about every
chain, not the ones a test builds.

`Op` is a method that keeps the type of its values, with the function it was
given. The methods that change the type (`Keyed`, `KeyBy`, `MapWithKeys`,
`Keys`, `Values`, and `Chunk` and the methods that cut into groups) have
theorems of their own in `Protocol`.
-/

namespace Collect

open Proc

/-- A method of the slice that keeps the type of the values. -/
inductive Op (α : Type) where
  | map (f : α → α)
  | filter (keep : α → Bool)
  | filterMap (f : α → Option α)
  | reject (drop : α → Bool)
  | take (n : Int)
  | skip (n : Int)
  | takeWhile (m : α → Bool)
  | takeUntil (m : α → Bool)
  | skipWhile (m : α → Bool)
  | skipUntil (m : α → Bool)
  | reverse
  | sortBy (f : α → Int)
  | sortByDesc (f : α → Int)
  | uniqueBy (f : α → Int)
  | multiply (n : Int)
  | pad (size : Int) (v : α)
  | slice (offset length : Int)

/-- What the method returns. -/
def Op.apply : Op α → Proc α → Proc α
  | .map f => Proc.map f
  | .filter keep => Proc.filter keep
  | .filterMap f => Proc.filterMap f
  | .reject drop => Proc.reject drop
  | .take n => Proc.take n
  | .skip n => Proc.skip n
  | .takeWhile m => Proc.takeWhile m
  | .takeUntil m => Proc.takeUntil m
  | .skipWhile m => Proc.skipWhile m
  | .skipUntil m => Proc.skipUntil m
  | .reverse => Proc.reverse
  | .sortBy f => Proc.sortBy f
  | .sortByDesc f => Proc.sortByDesc f
  | .uniqueBy f => Proc.uniqueBy f
  | .multiply n => Proc.multiply n
  | .pad size v => Proc.pad size v
  | .slice offset length => Proc.slice offset length

/-- The chain `c.M1(...).M2(...)...`. -/
def chain (ops : List (Op α)) (c : Proc α) : Proc α :=
  ops.foldl (fun c op => op.apply c) c

theorem Op.wf (op : Op α) {c : Proc α} (h : Wf c) : Wf (op.apply c) := by
  cases op with
  | map f => exact map_wf f h
  | filter keep => exact filter_wf keep h
  | filterMap f => exact filterMap_wf f h
  | reject drop => exact reject_wf drop h
  | take n => exact take_wf n h
  | skip n => exact skip_wf n h
  | takeWhile m => exact takeWhile_wf m h
  | takeUntil m => exact takeUntil_wf m h
  | skipWhile m => exact skipWhile_wf m h
  | skipUntil m => exact skipUntil_wf m h
  | reverse => exact reverse_wf h
  | sortBy f =>
    show Wf (Proc.sortBy f c); rw [sortBy_eq_sortFunc]; exact sortFunc_wf _ h
  | sortByDesc f =>
    show Wf (Proc.sortByDesc f c); rw [sortByDesc_eq_sortFunc]; exact sortFunc_wf _ h
  | uniqueBy f => exact uniqueBy_wf f h
  | multiply n => exact multiply_wf n h
  | pad size v => exact pad_wf size v h
  | slice offset length => exact slice_wf offset length h

/-- Every chain of the slice, over a source that stops, stops, against every
consumer. -/
theorem chain_wf (ops : List (Op α)) {c : Proc α} (h : Wf c) : Wf (chain ops c) := by
  induction ops generalizing c with
  | nil => exact h
  | cons op ops ih => exact ih (op.wf h)

theorem chain_stops (ops : List (Op α)) {c : Proc α} (h : Stops c) : Stops (chain ops c) :=
  (chain_wf ops h.wf).stops

/-- A chain, from a list, over a source that stops, yields to a consumer that
stops after `j + 1` values the first `j + 1` of what it yields to one that
takes everything, and reads no more than that one reads. -/
theorem chain_stopAt (ops : List (Op α)) {c : Proc α} (h : Wf c) (j : Nat) :
    yields ((chain ops c).trace (stopAt j)).1 = (chain ops c).out.take (j + 1) ∧
      reads ((chain ops c).trace (stopAt j)).1 ≤ (chain ops c).nreads :=
  ⟨(chain_wf ops h).yields_stopAt j, (chain_wf ops h).reads_le _⟩

/-! ## Calling a method reads nothing

A method call happens before any consumer exists, and a method may read
then, as `Eager` does (`eager.go:6-8`: `FromSlice(c.All())`). `Call` is a
call: it reads some number of values and returns the collection. -/

/-- What calling a method does: read, as many times as it reads, and return
the collection. `Combine` can also read for ever when a source does not
return (`diverge`), panic (`panic`), and return an error (`err`). -/
inductive Call (α : Type) where
  | ret : Proc α → Call α
  | read : Nat → Call α → Call α
  | diverge : Call α
  | panic : Call α
  | err : Call α

def Call.reads : Call α → Nat
  | .ret _ => 0
  | .read _ k => k.reads + 1
  | .diverge => 0
  | .panic => 0
  | .err => 0

/-- The collection a call returns. A call that did not return one gives a
process that does not run: `Combine`'s error comes with the zero
`KeyedCollection`, which has no sequence to read. -/
def Call.result : Call α → Proc α
  | .ret c => c
  | .read _ k => k.result
  | .diverge => .diverge
  | .panic => .panic
  | .err => .panic

/-- Call a method on what an earlier call returned: its reads come after
the earlier call's. -/
def Call.bind (f : Proc α → Call β) : Call α → Call β
  | .ret c => f c
  | .read t k => .read t (k.bind f)
  | .diverge => .diverge
  | .panic => .panic
  | .err => .err

/-- The call returns a collection: it neither reads for ever nor panics nor
fails. -/
inductive Call.Returns : Call α → Prop
  | ret (c : Proc α) : Call.Returns (.ret c)
  | read (t : Nat) {k : Call α} : Call.Returns k → Call.Returns (.read t k)

theorem Call.Returns.bind {f : Proc α → Call β} {k : Call α} (hk : k.Returns)
    (hf : ∀ c, (f c).Returns) : (k.bind f).Returns := by
  induction hk with
  | ret c => exact hf c
  | read t _ ih => exact Call.Returns.read t ih

theorem Call.reads_bind (f : Proc α → Call β) {k : Call α} (hk : k.Returns) :
    (k.bind f).reads = k.reads + (f k.result).reads := by
  induction hk with
  | ret c => simp [Call.bind, Call.reads, Call.result]
  | read t _ ih => simp [Call.bind, Call.reads, Call.result, ih]; omega

/-- Calling a lazy method returns the process it builds, which has not
run, and reads nothing. -/
def Op.call (op : Op α) (c : Proc α) : Call α := .ret (op.apply c)

/-- `c.M1(...).M2(...)...`, each call on what the one before returned. -/
def chainCall (ops : List (Op α)) (c : Proc α) : Call α :=
  ops.foldl (fun acc op => acc.bind op.call) (.ret c)

theorem Op.call_reads (op : Op α) (c : Proc α) : (op.call c).reads = 0 := rfl

/-- Building any chain of the slice reads nothing: a read is of the run,
and a run is a consumer's. -/
theorem chainCall_reads (ops : List (Op α)) (c : Proc α) : (chainCall ops c).reads = 0 := by
  suffices ∀ (acc : Call α), acc.Returns → acc.reads = 0 →
      (ops.foldl (fun acc op => acc.bind op.call) acc).reads = 0 from
    this _ (Call.Returns.ret c) rfl
  induction ops with
  | nil => intro acc _ h; exact h
  | cons op ops ih =>
    intro acc hr h
    apply ih _ (hr.bind (fun c' => Call.Returns.ret _))
    rw [Call.reads_bind _ hr, h]
    rfl

/-- `Eager` reads every value when it is called, which a lazy method does
not. So `chainCall_reads` tells the two apart: it does not hold of a chain
with `Eager` in it. -/
def eagerCall (c : Proc α) : Call α :=
  c.tags.foldr (fun t acc => Call.read t acc) (.ret (ofList 0 c.out))

theorem eagerCall_reads (c : Proc α) : (eagerCall c).reads = c.nreads := by
  unfold eagerCall
  rw [nreads_eq_tags]
  generalize c.tags = ts
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Call.reads, ih]

theorem eager_reads_when_called : (eagerCall (ofList 0 [1, 2, 3])).reads = 3 := by
  rw [eagerCall_reads, ofList_nreads]; rfl

end Collect
