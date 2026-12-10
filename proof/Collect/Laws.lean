import Collect.BufferReads

/-!
# Laws

Two kinds. A fusion law is an equation between two processes, so the two
chains do the same thing in every run: the same values at the same places,
the same reads at the same places, against every consumer. It is stated for
a source that stops, which is what `Wf` says and what an induction over the
process needs. The laws of counting (`Take`, `Skip`) are equations between
what the two sides yield, since the two sides read differently where the
count is 0, and `Counter.skip_take_reads` is that difference.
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

/-- Map fusion: two `Map`s are one. -/
theorem map_map (g : β → γ) (f : α → β) {c : Proc α} (h : Wf c) :
    map g (map f c) = map (g ∘ f) c := by
  induction h with
  | done => rfl
  | diverge => rfl
  | read _ ih => simp only [map_read, ih]
  | @emit v k hf _ ih =>
    simp only [map_emit, hf]
    congr 1
    funext b
    cases b <;> simp [ih]

/-- Filter fusion: two `Filter`s are one that asks both. -/
theorem filter_filter (p q : α → Bool) {c : Proc α} (h : Wf c) :
    filter p (filter q c) = filter (fun v => q v && p v) c := by
  induction h with
  | done => rfl
  | diverge => rfl
  | read _ ih => simp only [filter_read, ih]
  | @emit v k hf _ ih =>
    by_cases hq : q v = true <;> by_cases hp : p v = true <;>
      simp [filter_emit, hq, hp, hf, ih] <;>
      (congr 1; funext b; cases b <;> simp [ih])

/-- Map and Filter fuse: filtering what `f` makes is mapping what is
filtered by `p ∘ f`, so a chain that maps and then filters is one pass. -/
theorem filter_map (p : β → Bool) (f : α → β) {c : Proc α} (h : Wf c) :
    filter p (map f c) = map f (filter (fun v => p (f v)) c) := by
  induction h with
  | done => rfl
  | diverge => rfl
  | read _ ih => simp only [map_read, filter_read, ih]
  | @emit v k hf _ ih =>
    by_cases hp : p (f v) = true <;> simp [map_emit, filter_emit, hp, hf, ih] <;>
      (congr 1; funext b; cases b <;> simp [ih])

/-- `Reject` is `Filter` of the negation, by what the Go code does. -/
theorem reject_eq (drop : α → Bool) (c : Proc α) : reject drop c = filter (fun v => !drop v) c := rfl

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

/-- A method that yields what it is given, with a key put in or taken out,
and the methods of `KeyedCollection`: keys are kept. -/
theorem mapKV_keys (f : κ → α → β) (c : Proc (κ × α)) :
    (mapKV f c).out.map Prod.fst = c.out.map Prod.fst := by
  simp [mapKV, out_map, Function.comp_def]

theorem filterKV_out (keep : κ → α → Bool) (c : Proc (κ × α)) :
    (filterKV keep c).out = c.out.filter (fun p => keep p.1 p.2) := by
  simp [filterKV, out_filter]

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
