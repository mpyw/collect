import Collect.BufferReads

/-!
# Laws

Two kinds. A fusion law is an equation between two processes, so the two
chains do the same thing in every run: the same values at the same places,
the same reads at the same places, against every consumer. It holds of every
source, one that stops or not. The laws of counting (`Take`, `Skip`) are
equations between what the two sides yield, since the two sides read
differently where the count is 0, and `Counter.skip_take_reads` is that
difference.

A law that is false as first stated has its counterexample as a theorem
next to it, and the strongest true statement: `take_skip_split_iff` says for
which counts `Take(n)` and `Skip(n)` split a collection, and
`map_filter_not_comm` that `Map` and `Filter` do not commute.
-/

namespace Collect

open Proc

theorem map_read (f : α → β) (t : Nat) (k : Proc α) : map f (.read t k) = .read t (map f k) := rfl

theorem filter_read (keep : α → Bool) (t : Nat) (k : Proc α) :
    filter keep (.read t k) = .read t (filter keep k) := rfl

theorem filter_emit (keep : α → Bool) (v : α) (k : Bool → Proc α) :
    filter keep (.emit v k) =
      if keep v = true then
        .emit v (fun b => if b then filter keep (k true) else (k false).afterBreak)
      else filter keep (k true) := by
  unfold filter
  by_cases h : keep v = true <;> simp [h]

theorem filterMap_read (f : α → Option β) (t : Nat) (k : Proc α) :
    filterMap f (.read t k) = .read t (filterMap f k) := rfl

theorem filterMap_emit (f : α → Option β) (v : α) (k : Bool → Proc α) :
    filterMap f (.emit v k) =
      match f v with
      | some u => .emit u (fun b => if b then filterMap f (k true) else (k false).afterBreak)
      | none => filterMap f (k true) := by
  unfold filterMap
  cases h : f v <;> simp [h]

/-- Map fusion: two `Map`s are one, in every run, for every source. -/
theorem map_map (g : β → γ) (f : α → β) (c : Proc α) :
    map g (map f c) = map (g ∘ f) c := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read _ _ ih => simp only [map_read, ih]
  | emit v k ih =>
    simp only [map_emit]
    congr 1
    funext b
    cases b
    · simp [afterBreak_afterBreak]
    · simp [ih true]

/-- Filter fusion: two `Filter`s are one that asks both. `q` is asked
first, and `p` only of what `q` keeps. -/
theorem filter_filter (p q : α → Bool) (c : Proc α) :
    filter p (filter q c) = filter (fun v => q v && p v) c := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read _ _ ih => simp only [filter_read, ih]
  | emit v k ih =>
    by_cases hq : q v = true <;> by_cases hp : p v = true <;>
      simp [filter_emit, hq, hp, ih] <;>
      (congr 1; funext b; cases b <;> simp [afterBreak_afterBreak, *])

/-- Map and Filter fuse: filtering what `f` makes is mapping what is
filtered by `p ∘ f`, so a chain that maps and then filters is one pass. -/
theorem filter_map (p : β → Bool) (f : α → β) (c : Proc α) :
    filter p (map f c) = map f (filter (fun v => p (f v)) c) := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read _ _ ih => simp only [map_read, filter_read, ih]
  | emit v k ih =>
    by_cases hp : p (f v) = true <;> simp [map_emit, filter_emit, hp, ih] <;>
      (congr 1; funext b; cases b <;> simp [afterBreak_afterBreak, *])

/-- `FilterMap` of a function that keeps every value is `Map`, as a
process: the same reads and the same yields, in every run. -/
theorem filterMap_some (f : α → β) (c : Proc α) : filterMap (fun v => some (f v)) c = map f c := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read _ _ ih => simp only [filterMap_read, map_read, ih]
  | emit v k ih =>
    simp only [filterMap_emit, map_emit]
    congr 1

/-- `FilterMap` that keeps what `p` keeps, as `f` makes it, is `Map` of `f`
after `Filter` of `p`: one pass of what the two do, as a process. For `f`
the identity, `filter_eq_filterMap` drops the `Map`. -/
theorem filterMap_ite (p : α → Bool) (f : α → β) (c : Proc α) :
    filterMap (fun v => if p v then some (f v) else none) c = map f (filter p c) := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read _ _ ih => simp only [filterMap_read, filter_read, map_read, ih]
  | emit v k ih =>
    by_cases hp : p v = true <;> simp [filterMap_emit, filter_emit, map_emit, hp, ih] <;>
      (congr 1; funext b; cases b <;> simp [afterBreak_afterBreak, *])

/-- `Filter` is `FilterMap` of a function that returns the value it keeps. -/
theorem filter_eq_filterMap (p : α → Bool) (c : Proc α) :
    filter p c = filterMap (fun v => if p v then some v else none) c := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read _ _ ih => simp only [filter_read, filterMap_read, ih]
  | emit v k ih =>
    by_cases hp : p v = true <;> simp [filter_emit, filterMap_emit, hp, ih]

/-- Two `Filter`s commute: the predicates are pure, so the order in which
they are asked is not seen. -/
theorem filter_comm (p q : α → Bool) (c : Proc α) :
    filter p (filter q c) = filter q (filter p c) := by
  rw [filter_filter, filter_filter]
  congr 1
  funext v
  exact Bool.and_comm _ _

/-- Map and Filter do not commute. `filter_map` is the law that holds: the
predicate has to be taken back through `f`. -/
theorem map_filter_not_comm :
    (filter (fun v => v % 2 == 0) (map (· + 1) (ofList 0 [1, 2, 3]))).out = [2, 4] ∧
      (map (· + 1) (filter (fun v => v % 2 == 0) (ofList 0 [1, 2, 3]))).out = [3] := by
  decide

/-- `Reject` is `Filter` of the negation, by what the Go code does. -/
theorem reject_eq (drop : α → Bool) (c : Proc α) : reject drop c = filter (fun v => !drop v) c := rfl

/-- Two `Reject`s are one that drops what either drops. -/
theorem reject_reject (p q : α → Bool) (c : Proc α) :
    reject p (reject q c) = reject (fun v => q v || p v) c := by
  rw [reject_eq, reject_eq, reject_eq, filter_filter]
  congr 1
  funext v
  cases q v <;> cases p v <;> rfl

/-! ## Counting -/

/-- `Take(n)` and `Skip(n)` split a collection: what they yield, joined,
is what the collection yields. -/
theorem toNat_add (n m : Nat) : ((n : Int) + (m : Int)).toNat = n + m := by omega

theorem take_skip_split (n : Nat) (c : Proc α) :
    (takeNat n c).out ++ (skip n c).out = c.out := by
  simp [out_takeNat, out_skip]

theorem take_take (n m : Nat) (c : Proc α) :
    (takeNat n (takeNat m c)).out = (takeNat (min n m) c).out := by
  simp [out_takeNat, List.take_take]

theorem skip_skip (n m : Nat) (c : Proc α) :
    (skip m (skip n c)).out = (skip (n + m) c).out := by
  simp [out_skip, List.drop_drop, toNat_add]

/-- Skipping `n` of the first `n + m` is taking `m` after skipping `n`. -/
theorem skip_take (n m : Nat) (c : Proc α) :
    (skip n (takeNat (n + m) c)).out = (takeNat m (skip n c)).out := by
  simp [out_skip, out_takeNat, List.drop_take]

/-! ## Where the split fails

`Take(n)` and `Skip(n)` split a collection for every `n` that is not
negative. For a negative `n` they do not, and the reason is in the Go code,
not in the law: `Take(-n)` takes the last `n` values (`take.go:12`), and
`Skip(-n)` skips none (`skip.go:3`: "a negative n is 0"). So the two yield
the last `n` values and then all of them. -/

theorem take_skip_split_nonneg (n : Int) (hn : 0 ≤ n) (c : Proc α) :
    (take n c).out ++ (skip n c).out = c.out := by
  rw [out_take_nonneg n hn, out_skip]
  exact List.take_append_drop _ _

theorem out_skip_neg (n : Int) (hn : n < 0) (c : Proc α) : (skip n c).out = c.out := by
  have : n.toNat = 0 := by omega
  simp [out_skip, this]

/-- The exact statement: for a source that returns, `Take(n)` then `Skip(n)`
yield the collection's values if and only if `n` is not negative or the
collection has none. -/
theorem take_skip_split_iff (n : Int) (c : Proc α) (hc : c.fin = .returned) :
    (take n c).out ++ (skip n c).out = c.out ↔ 0 ≤ n ∨ c.out = [] := by
  constructor
  · intro h
    by_cases hn : 0 ≤ n
    · exact Or.inl hn
    · right
      rw [out_take_neg n (by omega) c hc, out_skip_neg n (by omega) c] at h
      have hl := congrArg List.length h
      simp only [keepLast, List.length_append, List.length_drop] at hl
      have : c.out.length = 0 := by omega
      exact List.length_eq_zero_iff.mp this
  · rintro (hn | hnil)
    · exact take_skip_split_nonneg n hn c
    · by_cases hn : 0 ≤ n
      · exact take_skip_split_nonneg n hn c
      · rw [out_take_neg n (by omega) c hc, out_skip_neg n (by omega) c]
        simp [keepLast, hnil]

/-- The counterexample: `Take(-1)` is the last value, and `Skip(-1)` is all
of them. -/
theorem take_skip_split_neg :
    (take (-1) (ofList 0 [1, 2, 3])).out ++ (skip (-1) (ofList 0 [1, 2, 3])).out = [3, 1, 2, 3] ∧
      (ofList 0 [1, 2, 3]).out = [1, 2, 3] := by
  decide

/-- A method that yields what it is given, with a key put in or taken out,
and the methods of `KeyedCollection`: keys are kept. -/
theorem mapKV_keys (f : κ → α → β) (c : Proc (κ × α)) :
    (mapKV f c).out.map Prod.fst = c.out.map Prod.fst := by
  simp [mapKV, out_map, Function.comp_def]

theorem filterKV_out (keep : κ → α → Bool) (c : Proc (κ × α)) :
    (filterKV keep c).out = c.out.filter (fun p => keep p.1 p.2) := by
  simp [filterKV, out_filter]

/-- Keyed `FilterMap` keeps the key of each pair it keeps. -/
theorem filterMapKV_out (f : κ → α → Option β) (c : Proc (κ × α)) :
    (filterMapKV f c).out = c.out.filterMap (fun p => (f p.1 p.2).map (p.1, ·)) := by
  simp [filterMapKV, out_filterMap]

theorem filterMapKV_keys (f : κ → α → Option β) (c : Proc (κ × α)) :
    (filterMapKV f c).out.map Prod.fst =
      (c.out.filter (fun p => (f p.1 p.2).isSome)).map Prod.fst := by
  rw [filterMapKV_out]
  generalize c.out = l
  induction l with
  | nil => rfl
  | cons p ps ih => cases h : f p.1 p.2 <;> simp [h, ih]

theorem mapIdx_fst (l : List α) (i : Nat) :
    (l.mapIdx (fun j v => (i + j, v))).map Prod.fst = List.range' i l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mapIdx_cons, List.map_cons, List.length_cons, List.range'_succ]
    congr 1
    have := ih (i + 1)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem mapIdx_snd (l : List α) (i : Nat) :
    (l.mapIdx (fun j v => (i + j, v))).map Prod.snd = l := by
  induction l generalizing i with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mapIdx_cons, List.map_cons]
    congr 1
    have := ih (i + 1)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem values_keyed (c : Proc α) : (values (keyed c)).out = c.out := by
  have := mapIdx_snd c.out 0
  simpa [values, out_map, out_keyed] using this

theorem keys_keyed (c : Proc α) : (keys (keyed c)).out = List.range c.out.length := by
  have := mapIdx_fst c.out 0
  simpa [keys, out_map, out_keyed, List.range_eq_range'] using this

theorem keyBy_out (f : α → κ) (c : Proc α) : (keyBy f c).out = c.out.map (fun v => (f v, v)) :=
  out_map _ c

end Collect
