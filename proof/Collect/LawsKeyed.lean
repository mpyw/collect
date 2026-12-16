import Collect.Concat
import Collect.Keyed

/-!
# Keyed methods keep keys

The README says of `KeyedCollection`: it has every method of `Collection`
but a few, "and each keeps the keys". The model of a keyed method is the
loop of the other type over `(key, value)` pairs, so the claim is about the
loops: a method that yields a pair as it got it keeps the key with its
value, and `Map` keeps the key and changes the value.

`Op.KeepsPair` and `Op.KeepsKey` pick the methods of `Op` of which each is
true. `Pad` has neither: it adds a value, and a value has no key, which is
why a `KeyedCollection` has no `Pad`. The theorems are about every chain of
such methods over every source, as `chain_stops` is.

The keys are not kept by the methods that are about keys. `KeyBy`,
`MapWithKeys` and `Keyed` give the keys, `Union` adds the keys of `other`,
and the counterexamples at the end are the runs.
-/

namespace Collect

open Proc

/-- A method of `Op` that yields a pair as it got it, key and value
together: every pair it yields is one it read. -/
def Op.KeepsPair : Op (κ × α) → Prop
  | .map _ => False
  | .filterMap _ => False
  | .pad _ _ => False
  | _ => True

/-- A method of `Op` that keeps the key of every pair, with the value as it
was or not: `Map` of a function that returns the key it was given is one,
and so is `FilterMap` of one. -/
def Op.KeepsKey : Op (κ × α) → Prop
  | .map f => ∀ p, (f p).1 = p.1
  | .filterMap f => ∀ p q, f p = some q → q.1 = p.1
  | .pad _ _ => False
  | _ => True

theorem mem_readAllThen {g : List α → List α} (hg : ∀ l, ∀ x ∈ g l, x ∈ l) (c : Proc α) :
    ∀ x ∈ (readAllThen g c).out, x ∈ c.out := by
  intro x hx
  rw [out_readAllThen_of_ne] at hx
  split at hx
  · exact hg _ x hx
  · simp at hx

theorem mem_take (n : Int) (c : Proc α) : ∀ x ∈ (take n c).out, x ∈ c.out := by
  intro x hx
  unfold take at hx
  split at hx
  · exact mem_readAllThen (fun l y hy => List.mem_of_mem_drop hy) c x hx
  · rw [out_takeNat] at hx
    exact List.mem_of_mem_take hx

theorem mem_skip (n : Int) (c : Proc α) : ∀ x ∈ (skip n c).out, x ∈ c.out := by
  intro x hx
  rw [out_skip] at hx
  exact List.mem_of_mem_drop hx

/-- A method that yields what it read, as it got it, yields no pair that
the source did not. -/
theorem Op.keepsPair_mem (op : Op (κ × α)) (h : op.KeepsPair) (c : Proc (κ × α)) :
    ∀ p ∈ (op.apply c).out, p ∈ c.out := by
  intro p hp
  cases op with
  | map f => exact h.elim
  | filterMap f => exact h.elim
  | pad size v => exact h.elim
  | filter keep =>
    simp only [Op.apply, out_filter] at hp
    exact (List.mem_filter.mp hp).1
  | reject drop =>
    simp only [Op.apply, out_reject] at hp
    exact (List.mem_filter.mp hp).1
  | take n => exact mem_take n c p hp
  | skip n => exact mem_skip n c p hp
  | takeWhile m =>
    simp only [Op.apply, out_takeWhile] at hp
    exact (List.takeWhile_sublist _).subset hp
  | takeUntil m =>
    simp only [Op.apply, out_takeUntil] at hp
    exact (List.takeWhile_sublist _).subset hp
  | skipWhile m =>
    simp only [Op.apply, out_skipWhile] at hp
    exact (List.dropWhile_suffix _).subset hp
  | skipUntil m =>
    simp only [Op.apply, out_skipUntil] at hp
    exact (List.dropWhile_suffix _).subset hp
  | reverse =>
    exact mem_readAllThen (fun l y hy => List.mem_reverse.mp hy) c p hp
  | sortBy f =>
    change p ∈ (Proc.sortBy f c).out at hp
    rw [sortBy_eq_sortFunc] at hp
    exact mem_readAllThen (fun l y hy => (stableSort_perm _ l).mem_iff.mp hy) c p hp
  | sortByDesc f =>
    change p ∈ (Proc.sortByDesc f c).out at hp
    rw [sortByDesc_eq_sortFunc] at hp
    exact mem_readAllThen (fun l y hy => (stableSort_perm _ l).mem_iff.mp hy) c p hp
  | uniqueBy f =>
    simp only [Op.apply, out_uniqueBy] at hp
    exact (dedupGo_sublist _ _ _).subset hp
  | multiply n =>
    simp only [Op.apply, out_multiply] at hp
    split at hp
    · simp at hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact hp
      · split at hp
        · obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
          exact hpl
        · simp at hp
  | slice offset length =>
    by_cases hh : 0 ≤ offset ∧ 0 ≤ length
    · simp only [Op.apply, Proc.slice, hh, and_self, ↓reduceIte] at hp
      exact mem_skip _ c p (mem_take _ _ p hp)
    · simp only [Op.apply, Proc.slice, hh, ↓reduceIte] at hp
      exact mem_readAllThen
        (fun l y hy => List.mem_of_mem_drop (List.mem_of_mem_take hy)) c p hp

/-- Every chain of such methods yields only pairs of its source: a key with
its own value. -/
theorem chain_keepsPair (ops : List (Op (κ × α))) (h : ∀ op ∈ ops, op.KeepsPair)
    (c : Proc (κ × α)) : ∀ p ∈ (chain ops c).out, p ∈ c.out := by
  induction ops generalizing c with
  | nil => intro p hp; exact hp
  | cons op ops ih =>
    intro p hp
    have h1 := ih (fun o ho => h o (List.mem_cons_of_mem _ ho)) (op.apply c) p hp
    exact Op.keepsPair_mem op (h op List.mem_cons_self) c p h1

/-- Every pair a method that keeps the key yields has the key of a pair of
its source. -/
theorem Op.keepsKey_key (op : Op (κ × α)) (h : op.KeepsKey) (c : Proc (κ × α)) :
    ∀ p ∈ (op.apply c).out, ∃ q ∈ c.out, p.1 = q.1 := by
  intro p hp
  by_cases hm : ∃ f, op = Op.map f
  · obtain ⟨f, rfl⟩ := hm
    simp only [Op.apply, out_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq, h q⟩
  by_cases hfm : ∃ f, op = Op.filterMap f
  · obtain ⟨f, rfl⟩ := hfm
    simp only [Op.apply, out_filterMap, List.mem_filterMap] at hp
    obtain ⟨q, hq, hfq⟩ := hp
    exact ⟨q, hq, h q p hfq⟩
  · have hp' : op.KeepsPair := by
      cases op <;> simp_all [Op.KeepsKey, Op.KeepsPair]
    exact ⟨p, Op.keepsPair_mem op hp' c p hp, rfl⟩

/-- Keyed methods keep keys: every key a chain of them yields is a key of its
source, for every source. -/
theorem chain_keepsKey (ops : List (Op (κ × α))) (h : ∀ op ∈ ops, op.KeepsKey)
    (c : Proc (κ × α)) : ∀ p ∈ (chain ops c).out, ∃ q ∈ c.out, p.1 = q.1 := by
  induction ops generalizing c with
  | nil => intro p hp; exact ⟨p, hp, rfl⟩
  | cons op ops ih =>
    intro p hp
    obtain ⟨q, hq, hpq⟩ := ih (fun o ho => h o (List.mem_cons_of_mem _ ho)) (op.apply c) p hp
    obtain ⟨r, hr, hqr⟩ := Op.keepsKey_key op (h op List.mem_cons_self) c q hq
    exact ⟨r, hr, hpq.trans hqr⟩

/-! ## `Keys` and `Values` only look

`Keys` and `Values` are `Map` of a projection, so a chain that ends in one
does what the chain does, and shows one half of each pair: the same reads
and the same yields at the same places, for every consumer. -/

theorem keys_events (c : Proc (κ × α)) :
    (keys c).evs = c.evs.map (Event.map Prod.fst) := evs_map _ c

theorem values_events (c : Proc (κ × α)) :
    (values c).evs = c.evs.map (Event.map Prod.snd) := evs_map _ c

theorem keys_fin (c : Proc (κ × α)) : (keys c).fin = c.fin := fin_map _ c

theorem values_fin (c : Proc (κ × α)) : (values c).fin = c.fin := fin_map _ c

/-- `Map` of a keyed collection changes no key: its keys are the keys of
what it was given, as processes. -/
theorem keys_mapKV (f : κ → α → β) (c : Proc (κ × α)) : keys (mapKV f c) = keys c := by
  unfold keys mapKV
  rw [map_map]
  rfl

/-- Two `Map`s of a keyed collection are one that applies both. -/
theorem mapKV_mapKV (g : κ → β → γ) (f : κ → α → β) (c : Proc (κ × α)) :
    mapKV g (mapKV f c) = mapKV (fun k v => g k (f k v)) c := by
  unfold mapKV
  rw [map_map]
  rfl

/-- Two `Filter`s of a keyed collection are one that asks both. -/
theorem filterKV_filterKV (p q : κ → α → Bool) (c : Proc (κ × α)) :
    filterKV p (filterKV q c) = filterKV (fun k v => q k v && p k v) c := by
  unfold filterKV
  rw [filter_filter]

/-- A `Filter` after a `Map` of a keyed collection is the `Map` after a
`Filter` of the predicate taken back through `f`. -/
theorem filterKV_mapKV (p : κ → β → Bool) (f : κ → α → β) (c : Proc (κ × α)) :
    filterKV p (mapKV f c) = mapKV f (filterKV (fun k v => p k (f k v)) c) := by
  unfold filterKV mapKV
  rw [filter_map]

theorem map_id_of_wf {c : Proc α} (h : Wf c) : map id c = c := by
  induction h with
  | done => rfl
  | diverge => rfl
  | read _ ih => simp only [map_read, ih]
  | @emit v k hf _ ih =>
    simp only [map_emit, hf]
    congr 1
    funext b
    cases b <;> simp [ih, hf]

/-- `Keyed` then `Values` is the identity, as a process: the same reads and
yields at the same places, against every consumer. -/
theorem values_keyed_eq {c : Proc α} (h : Wf c) : values (keyed c) = c := by
  unfold values keyed
  suffices ∀ i, map Prod.snd (forRange keyedBody (fun _ => Proc.done) c i) = c from this 0
  induction h with
  | done => intro i; rfl
  | diverge => intro i; rfl
  | read _ ih => intro i; simp only [forRange_read, map_read, ih]
  | @emit v k hf _ ih =>
    intro i
    simp only [forRange_emit, keyedBody, Ctl.run_yieldThen, map_emit, hf, ↓reduceIte]
    congr 1
    funext b
    cases b <;> simp [ih, hf]

/-- `KeyBy` then `Keys` is `Map` of the key function, and then `Values` is
the identity. -/
theorem keys_keyBy (f : α → κ) (c : Proc α) : keys (keyBy f c) = map f c := by
  unfold keys keyBy
  rw [map_map]
  rfl

theorem values_keyBy_eq (f : α → κ) {c : Proc α} (h : Wf c) : values (keyBy f c) = c := by
  unfold values keyBy
  rw [map_map]
  exact map_id_of_wf h

/-! ## Methods that look at positions only

`Take`, `Skip` and `Reverse` do not look at a value, so `Keys` and `Values`
commute with them: the keys of `Take(n)` are `Take(n)` of the keys. -/

theorem out_map_take (f : α → β) (n : Int) (c : Proc α) :
    (map f (take n c)).out = (take n (map f c)).out := by
  simp only [out_map]
  unfold take takeLast
  split
  · rw [out_readAllThen_of_ne, out_readAllThen_of_ne, fin_map, out_map]
    split
    · simp [keepLast, List.map_drop]
    · rfl
  · rw [out_takeNat, out_takeNat, out_map, List.map_take]

theorem out_map_skip (f : α → β) (n : Int) (c : Proc α) :
    (map f (skip n c)).out = (skip n (map f c)).out := by
  rw [out_map, out_skip, out_skip, out_map, List.map_drop]

theorem out_map_reverse (f : α → β) (c : Proc α) :
    (map f (reverse c)).out = (reverse (map f c)).out := by
  simp only [out_map, reverse]
  rw [out_readAllThen_of_ne, out_readAllThen_of_ne, fin_map, out_map]
  split
  · simp
  · rfl

theorem keys_take (n : Int) (c : Proc (κ × α)) : (keys (take n c)).out = (take n (keys c)).out :=
  out_map_take _ n c

theorem values_take (n : Int) (c : Proc (κ × α)) :
    (values (take n c)).out = (take n (values c)).out := out_map_take _ n c

theorem keys_skip (n : Int) (c : Proc (κ × α)) : (keys (skip n c)).out = (skip n (keys c)).out :=
  out_map_skip _ n c

theorem values_skip (n : Int) (c : Proc (κ × α)) :
    (values (skip n c)).out = (skip n (values c)).out := out_map_skip _ n c

theorem keys_reverse (c : Proc (κ × α)) : (keys (reverse c)).out = (reverse (keys c)).out :=
  out_map_reverse _ c

/-! ## The methods of several sources -/

/-- `Concat` yields pairs of its sources, as it got them. -/
theorem concat_keepsPair (cs : List (Proc (κ × α))) :
    ∀ p ∈ (concat cs).out, ∃ c ∈ cs, p ∈ c.out := by
  induction cs with
  | nil => intro p hp; simp [concat_nil] at hp
  | cons c cs ih =>
    intro p hp
    rw [concat_cons, out_cat] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨c, List.mem_cons_self, hp⟩
    · split at hp
      · obtain ⟨d, hd, hpd⟩ := ih p hp
        exact ⟨d, List.mem_cons_of_mem _ hd, hpd⟩
      · simp at hp

/-- `Union` yields the keys of the collection and of `other`, and no
others. -/
theorem union_keys [DecidableEq κ] (c other : Proc (κ × α)) :
    ∀ p ∈ (union c other).out, p.1 ∈ c.out.map (·.1) ∨ p.1 ∈ other.out.map (·.1) := by
  intro p hp
  rw [out_union] at hp
  split at hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact Or.inl (List.mem_map_of_mem hp)
    · split at hp
      · rw [mem_unseen] at hp
        exact Or.inr ((mem_keys_collapse _ _).mp (List.mem_map_of_mem hp.1))
      · simp at hp
  · simp at hp

/-- `Replace` yields the keys of the collection and of `other`, and no
others. -/
theorem replace_keys [DecidableEq κ] (c other : Proc (κ × α)) :
    ∀ p ∈ (replace c other).out, p.1 ∈ c.out.map (·.1) ∨ p.1 ∈ other.out.map (·.1) := by
  intro p hp
  rw [out_replace] at hp
  split at hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact Or.inl (List.mem_map.mpr ⟨q, hq, rfl⟩)
    · split at hp
      · rw [mem_unseen] at hp
        exact Or.inr ((mem_keys_collapse _ _).mp (List.mem_map_of_mem hp.1))
      · simp at hp
  · simp at hp

/-! ## Where keys are not kept

The methods that are about keys give them or add them, and `Values` drops
them, so `Keyed` of `Values` renumbers. `Multiply` keeps every key of every
copy, so the keys of a chain are not each of one pair. -/

/-- `Values` then `Keyed` is not the identity: the keys are gone. -/
theorem keyed_values_not_id :
    (keyed (values (ofList 0 [(5, 1), (7, 2)]))).out = [(0, 1), (1, 2)] ∧
      (ofList 0 [(5, 1), (7, 2)]).out = [(5, 1), (7, 2)] := by
  decide

/-- `Union` yields a key that the collection does not have. -/
theorem union_new_key :
    (union (ofList 0 [(1, 10)]) (ofList 1 [(2, 20)])).out = [(1, 10), (2, 20)] := by
  decide

/-- A key may come more than once in a chain of methods that keep keys:
`Multiply` repeats the pairs, and keeps each key with its value. -/
theorem multiply_repeats_key :
    (multiply 2 (ofList 0 [(1, 10), (2, 20)])).out = [(1, 10), (2, 20), (1, 10), (2, 20)] := by
  decide

end Collect
