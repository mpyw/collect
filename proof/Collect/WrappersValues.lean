import Collect.Wrappers
import Collect.GroupsMust

/-!
# What the wrapper methods yield and read

For each method, the values it yields as a list function of its source's
values, and the reads it makes. A claim about reads is for a source that reads
once for each value it gives (`Source`), as `Reads.lean` has it, and holds for
every consumer through `Wf.reads_le`.
-/

namespace Collect

open Proc

variable {α β γ κ ε ρ : Type}

/-! ## Filters in disguise

`WhereInBy`, `WhereNotInBy`, `WhereBetweenBy`, `WhereNotBetweenBy` and
`Except` are `Filter` or `Reject` of a test on the key, so they yield the
values `List.filter` keeps, and read what `Filter` reads: every value their
source gives, and the end of it. -/

theorem out_whereInBy [DecidableEq κ] (f : α → κ) (keys : List κ) (c : Proc α) :
    (whereInBy f keys c).out = c.out.filter (fun v => decide (f v ∈ keys)) := out_filter _ c

theorem out_whereInByKV [DecidableEq ε] (f : κ → α → ε) (keys : List ε) (c : Proc (κ × α)) :
    (whereInByKV f keys c).out = c.out.filter (fun p => decide (f p.1 p.2 ∈ keys)) :=
  out_filter _ c

theorem out_whereNotInBy [DecidableEq κ] (f : α → κ) (keys : List κ) (c : Proc α) :
    (whereNotInBy f keys c).out = c.out.filter (fun v => !decide (f v ∈ keys)) :=
  out_reject _ c

theorem out_whereNotInByKV [DecidableEq ε] (f : κ → α → ε) (keys : List ε)
    (c : Proc (κ × α)) :
    (whereNotInByKV f keys c).out = c.out.filter (fun p => !decide (f p.1 p.2 ∈ keys)) :=
  out_reject _ c

theorem out_whereBetweenBy (f : α → Int) (low high : Int) (c : Proc α) :
    (whereBetweenBy f low high c).out =
      c.out.filter (fun v => decide (low ≤ f v) && decide (f v ≤ high)) := out_filter _ c

theorem out_whereBetweenByKV (f : κ → α → Int) (low high : Int) (c : Proc (κ × α)) :
    (whereBetweenByKV f low high c).out =
      c.out.filter (fun p => decide (low ≤ f p.1 p.2) && decide (f p.1 p.2 ≤ high)) :=
  out_filter _ c

theorem out_whereNotBetweenBy (f : α → Int) (low high : Int) (c : Proc α) :
    (whereNotBetweenBy f low high c).out =
      c.out.filter (fun v => !(decide (low ≤ f v) && decide (f v ≤ high))) := out_reject _ c

theorem out_whereNotBetweenByKV (f : κ → α → Int) (low high : Int) (c : Proc (κ × α)) :
    (whereNotBetweenByKV f low high c).out =
      c.out.filter (fun p => !(decide (low ≤ f p.1 p.2) && decide (f p.1 p.2 ≤ high))) :=
  out_reject _ c

theorem out_except [DecidableEq κ] (keys : List κ) (c : Proc (κ × α)) :
    (except keys c).out = c.out.filter (fun p => !decide (p.1 ∈ keys)) := out_reject _ c

theorem nreads_reject (drop : α → Bool) (c : Proc α) : (reject drop c).nreads = c.nreads :=
  nreads_filter _ c

theorem fin_reject (drop : α → Bool) (c : Proc α) : (reject drop c).fin = c.fin :=
  fin_filter _ c

/-- The five read every value their source gives, and end as it does. -/
theorem nreads_whereInBy [DecidableEq κ] (f : α → κ) (keys : List κ) (c : Proc α) :
    (whereInBy f keys c).nreads = c.nreads := nreads_filter _ c

theorem nreads_whereInByKV [DecidableEq ε] (f : κ → α → ε) (keys : List ε) (c : Proc (κ × α)) :
    (whereInByKV f keys c).nreads = c.nreads := nreads_filter _ c

theorem nreads_whereNotInBy [DecidableEq κ] (f : α → κ) (keys : List κ) (c : Proc α) :
    (whereNotInBy f keys c).nreads = c.nreads := nreads_reject _ c

theorem nreads_whereNotInByKV [DecidableEq ε] (f : κ → α → ε) (keys : List ε)
    (c : Proc (κ × α)) : (whereNotInByKV f keys c).nreads = c.nreads := nreads_reject _ c

theorem nreads_whereBetweenBy (f : α → Int) (low high : Int) (c : Proc α) :
    (whereBetweenBy f low high c).nreads = c.nreads := nreads_filter _ c

theorem nreads_whereBetweenByKV (f : κ → α → Int) (low high : Int) (c : Proc (κ × α)) :
    (whereBetweenByKV f low high c).nreads = c.nreads := nreads_filter _ c

theorem nreads_whereNotBetweenBy (f : α → Int) (low high : Int) (c : Proc α) :
    (whereNotBetweenBy f low high c).nreads = c.nreads := nreads_reject _ c

theorem nreads_whereNotBetweenByKV (f : κ → α → Int) (low high : Int) (c : Proc (κ × α)) :
    (whereNotBetweenByKV f low high c).nreads = c.nreads := nreads_reject _ c

theorem nreads_except [DecidableEq κ] (keys : List κ) (c : Proc (κ × α)) :
    (except keys c).nreads = c.nreads := nreads_reject _ c

theorem fin_whereInBy [DecidableEq κ] (f : α → κ) (keys : List κ) (c : Proc α) :
    (whereInBy f keys c).fin = c.fin := fin_filter _ c

theorem fin_whereNotInBy [DecidableEq κ] (f : α → κ) (keys : List κ) (c : Proc α) :
    (whereNotInBy f keys c).fin = c.fin := fin_reject _ c

theorem fin_whereBetweenBy (f : α → Int) (low high : Int) (c : Proc α) :
    (whereBetweenBy f low high c).fin = c.fin := fin_filter _ c

theorem fin_whereNotBetweenBy (f : α → Int) (low high : Int) (c : Proc α) :
    (whereNotBetweenBy f low high c).fin = c.fin := fin_reject _ c

theorem fin_except [DecidableEq κ] (keys : List κ) (c : Proc (κ × α)) :
    (except keys c).fin = c.fin := fin_reject _ c

/-- The test and its complement split the values: what `WhereInBy` keeps and
what `WhereNotInBy` keeps are the source's values, in two lists. -/
theorem whereInBy_partition [DecidableEq κ] (f : α → κ) (keys : List κ) (c : Proc α) :
    ((whereInBy f keys c).out ++ (whereNotInBy f keys c).out).Perm c.out := by
  rw [out_whereInBy, out_whereNotInBy]
  exact List.filter_append_perm _ _

theorem whereBetweenBy_partition (f : α → Int) (low high : Int) (c : Proc α) :
    ((whereBetweenBy f low high c).out ++ (whereNotBetweenBy f low high c).out).Perm c.out := by
  rw [out_whereBetweenBy, out_whereNotBetweenBy]
  exact List.filter_append_perm _ _

/-- No keys: `WhereInBy` yields nothing, and `WhereNotInBy` all of them. -/
theorem whereInBy_nil [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (whereInBy f [] c).out = [] := by
  rw [out_whereInBy]
  simp

theorem whereNotInBy_nil [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (whereNotInBy f [] c).out = c.out := by
  rw [out_whereNotInBy]
  simp

/-- A range of one point is a key: `WhereBetweenBy(f, k, k)` is
`WhereInBy(f, k)`. -/
theorem whereBetweenBy_point (f : α → Int) (k : Int) (c : Proc α) :
    (whereBetweenBy f k k c).out = (whereInBy f [k] c).out := by
  rw [out_whereBetweenBy, out_whereInBy]
  apply List.filter_congr
  intro v _
  rw [← Bool.decide_and, decide_eq_decide]
  simp
  omega

/-- A range with `high < low` is empty, and so `WhereBetweenBy` yields nothing and
`WhereNotBetweenBy` everything. -/
theorem whereBetweenBy_empty (f : α → Int) (low high : Int) (h : high < low) (c : Proc α) :
    (whereBetweenBy f low high c).out = [] ∧ (whereNotBetweenBy f low high c).out = c.out := by
  rw [out_whereBetweenBy, out_whereNotBetweenBy]
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro v _
    rw [← Bool.decide_and]
    simp
    omega
  · apply List.filter_eq_self.mpr
    intro v _
    rw [← Bool.decide_and]
    simp
    omega

/-! ## `TapEach`, `FlipBy` and `Entries`: `Map` -/

theorem tapEach_eq_map (c : Proc α) : tapEach c = map id c := rfl

/-- `TapEach` yields what its source does, and reads as it does. -/
theorem out_tapEach (c : Proc α) : (tapEach c).out = c.out := by
  unfold tapEach
  rw [out_map]
  simp

theorem out_tapEachKV (c : Proc (κ × α)) : (tapEachKV c).out = c.out := by
  show (map _ c).out = _
  rw [out_map]
  simp

theorem nreads_tapEach (c : Proc α) : (tapEach c).nreads = c.nreads := nreads_map _ c

theorem fin_tapEach (c : Proc α) : (tapEach c).fin = c.fin := fin_map _ c

/-- `f` is called with the value right before it is yielded: a consumer that
stops at the `j`th value has made `j + 1` calls, with the first `j + 1` values
of the source, and no more. -/
theorem tapEach_calls {c : Proc α} (h : Wf c) (j : Nat) :
    yields ((tapEach c).trace (stopAt j)).1 = c.out.take (j + 1) := by
  rw [(tapEach_wf h).yields_stopAt j, out_tapEach]

theorem tapEachKV_calls {c : Proc (κ × α)} (h : Wf c) (j : Nat) :
    yields ((tapEachKV c).trace (stopAt j)).1 = c.out.take (j + 1) := by
  rw [(tapEachKV_wf h).yields_stopAt j, out_tapEachKV]

theorem out_flipBy (f : α → ε) (c : Proc (κ × α)) :
    (flipBy f c).out = c.out.map (fun p => (f p.2, p.1)) := out_map _ c

theorem nreads_flipBy (f : α → ε) (c : Proc (κ × α)) : (flipBy f c).nreads = c.nreads :=
  nreads_map _ c

theorem fin_flipBy (f : α → ε) (c : Proc (κ × α)) : (flipBy f c).fin = c.fin := fin_map _ c

/-- Flipped twice with `Identity`, the pairs are the source's. -/
theorem flipBy_flipBy (c : Proc (κ × α)) :
    (flipBy (fun x : κ => x) (flipBy (fun x : α => x) c)).out = c.out := by
  rw [out_flipBy, out_flipBy, List.map_map]
  simp [Function.comp_def]

theorem entries_eq_keyed (c : Proc α) : entries c = keyed c := rfl

theorem out_entries (c : Proc α) : (entries c).out = c.out.mapIdx (fun i v => (i, v)) :=
  out_keyed c

theorem out_entriesKV (c : Proc (κ × α)) : (entriesKV c).out = c.out := by
  unfold entriesKV
  rw [out_map]
  simp

theorem nreads_entries (c : Proc α) : (entries c).nreads = c.nreads := by
  unfold entries
  suffices ∀ i : Nat, (forRange keyedBody (fun _ => Proc.done) c i).nreads = c.nreads from this 0
  induction c with
  | done => intro i; rfl
  | diverge => intro i; rfl
  | panic => intro i; rfl
  | read t k ih => intro i; simpa using ih i
  | emit v k ih => intro i; simp [keyedBody, ih]

theorem fin_entries (c : Proc α) : (entries c).fin = c.fin := by
  unfold entries
  suffices ∀ i : Nat, (forRange keyedBody (fun _ => Proc.done) c i).fin = c.fin from this 0
  induction c with
  | done => intro i; rfl
  | diverge => intro i; rfl
  | panic => intro i; rfl
  | read t k ih => intro i; simpa using ih i
  | emit v k ih => intro i; simp [keyedBody, ih]

theorem nreads_entriesKV (c : Proc (κ × α)) : (entriesKV c).nreads = c.nreads := nreads_map _ c

/-- The keyed `Entries` and the plain one number differently: the keys of the
pairs are kept, and the index is a new key. -/
theorem entries_vs_entriesKV :
    (entries (ofList 0 [7, 8, 9])).out = [(0, 7), (1, 8), (2, 9)] ∧
      (entriesKV (ofList 0 [(5, 7), (5, 8)])).out = [(5, 7), (5, 8)] := by
  constructor <;> rfl

/-! ## `WhereInstanceOf` -/

theorem whereInstanceOfBody_none (as : α → Option β) (v : α) (h : as v = none) :
    whereInstanceOfBody as v = .cont () := by simp [whereInstanceOfBody, h]

theorem whereInstanceOfBody_some (as : α → Option β) (v : α) (u : β) (h : as v = some u) :
    whereInstanceOfBody as v = Ctl.yieldThen u () := by simp [whereInstanceOfBody, h]

theorem whereInstanceOfBodyKV_none (as : α → Option β) (p : κ × α) (h : as p.2 = none) :
    whereInstanceOfBodyKV as p = .cont () := by simp [whereInstanceOfBodyKV, h]

theorem whereInstanceOfBodyKV_some (as : α → Option β) (p : κ × α) (u : β) (h : as p.2 = some u) :
    whereInstanceOfBodyKV as p = Ctl.yieldThen (p.1, u) () := by simp [whereInstanceOfBodyKV, h]

theorem out_whereInstanceOf (as : α → Option β) (c : Proc α) :
    (whereInstanceOf as c).out = c.out.filterMap as := by
  unfold whereInstanceOf
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih =>
    cases hv : as v with
    | none => simp [whereInstanceOfBody_none _ _ hv, ih, List.filterMap_cons, hv]
    | some u => simp [whereInstanceOfBody_some _ _ _ hv, ih, List.filterMap_cons, hv]

theorem out_whereInstanceOfKV (as : α → Option β) (c : Proc (κ × α)) :
    (whereInstanceOfKV as c).out = c.out.filterMap (fun p => (as p.2).map (fun u => (p.1, u))) := by
  unfold whereInstanceOfKV
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih =>
    cases hv : as v.2 with
    | none => simp [whereInstanceOfBodyKV_none _ _ hv, ih, List.filterMap_cons, hv]
    | some u => simp [whereInstanceOfBodyKV_some _ _ _ hv, ih, List.filterMap_cons, hv]

theorem nreads_whereInstanceOf (as : α → Option β) (c : Proc α) :
    (whereInstanceOf as c).nreads = c.nreads := by
  unfold whereInstanceOf
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih =>
    cases hv : as v with
    | none => simp [whereInstanceOfBody_none _ _ hv, ih]
    | some u => simp [whereInstanceOfBody_some _ _ _ hv, ih]

theorem fin_whereInstanceOf (as : α → Option β) (c : Proc α) :
    (whereInstanceOf as c).fin = c.fin := by
  unfold whereInstanceOf
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih =>
    cases hv : as v with
    | none => simp [whereInstanceOfBody_none _ _ hv, ih]
    | some u => simp [whereInstanceOfBody_some _ _ _ hv, ih]

theorem nreads_whereInstanceOfKV (as : α → Option β) (c : Proc (κ × α)) :
    (whereInstanceOfKV as c).nreads = c.nreads := by
  unfold whereInstanceOfKV
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih =>
    cases hv : as v.2 with
    | none => simp [whereInstanceOfBodyKV_none _ _ hv, ih]
    | some u => simp [whereInstanceOfBodyKV_some _ _ _ hv, ih]

/-- Where `MustEnsure` panics at the first value that is not a `U`,
`WhereInstanceOf` goes on past it: a collection of `1, 2, 1` has the `1`s, and
`MustEnsure` panics at the `2`. -/
theorem whereInstanceOf_vs_mustEnsure :
    (whereInstanceOf isOne (ofList 0 [1, 2, 1])).out = [1, 1] ∧
      (mustEnsure isOne (ofList 0 [1, 2, 1])).fin = .panicked := by
  constructor <;> rfl

/-- When every value is a `U` they are the same: the values as `U`s, read to
the end. -/
theorem whereInstanceOf_all (as : α → Option β) (c : Proc α) (hg : ∀ v ∈ c.out, (as v).isSome) :
    (whereInstanceOf as c).out = (mustEnsure as c).out := by
  rw [out_whereInstanceOf, (mustEnsure_good as c hg).1]

/-! ## `FlatMap` -/

theorem out_flatMap (f : α → List β) (c : Proc α) : (flatMap f c).out = c.out.flatMap f := by
  unfold flatMap
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih => simp [out_yieldAll_run, ih]

theorem out_flatMapKV (f : κ → α → List (ε × β)) (c : Proc (κ × α)) :
    (flatMapKV f c).out = c.out.flatMap (fun p => f p.1 p.2) := by
  unfold flatMapKV
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih => simp [out_yieldAll_run, ih]

theorem nreads_yieldAll_run (l : List β) (s : σ) (go : σ → Proc β) (stop : Proc β) :
    ((Ctl.yieldAll l s).run go stop).nreads = (go s).nreads := by
  induction l with
  | nil => simp [Ctl.yieldAll]
  | cons u us ih => simp [Ctl.yieldAll, ih]

theorem fin_yieldAll_run (l : List β) (s : σ) (go : σ → Proc β) (stop : Proc β) :
    ((Ctl.yieldAll l s).run go stop).fin = (go s).fin := by
  induction l with
  | nil => simp [Ctl.yieldAll]
  | cons u us ih => simp [Ctl.yieldAll, ih]

/-- The collections `f` returns are slices, so they add no read: `FlatMap` reads
what its source does, and ends as it does. -/
theorem nreads_flatMap (f : α → List β) (c : Proc α) : (flatMap f c).nreads = c.nreads := by
  unfold flatMap
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih => simp [nreads_yieldAll_run, ih]

theorem fin_flatMap (f : α → List β) (c : Proc α) : (flatMap f c).fin = c.fin := by
  unfold flatMap
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih => simp [fin_yieldAll_run, ih]

theorem nreads_flatMapKV (f : κ → α → List (ε × β)) (c : Proc (κ × α)) :
    (flatMapKV f c).nreads = c.nreads := by
  unfold flatMapKV
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih => simp [nreads_yieldAll_run, ih]

/-- `FlatMap` of `Chunk`, with the function that returns its argument, undoes
the cut: `flatten` is `FlatMap`. -/
theorem flatten_eq_flatMap (c : Proc (List α)) : flatten c = flatMap id c := rfl

theorem flatMap_chunk (n : Nat) (hn : 0 < n) (c : Proc α) (hc : c.fin = .returned) :
    (flatMap id (chunkLoop n c)).out = c.out := chunk_flatten n hn c hc

/-- `FlatMap` of one value for each is `Map`. -/
theorem flatMap_singleton (g : α → β) (c : Proc α) :
    (flatMap (fun v => [g v]) c).out = (map g c).out := by
  rw [out_flatMap, out_map]
  generalize c.out = l
  induction l with
  | nil => rfl
  | cons v vs ih => simp [ih]

/-- A consumer that stops inside the collection of the first value is answered
before the source is read again: the source is read once. -/
theorem flatMap_stop_inside :
    reads ((flatMap (fun v => [v, v]) (ofList 0 [1, 2, 3])).trace (stopAt 0)).1 = 1 := rfl

end Collect
