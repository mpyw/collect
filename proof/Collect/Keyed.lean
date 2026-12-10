import Collect.ReadAll
import Collect.Protocol
import Collect.Counter

/-!
# `Union` and `Replace`

Both read `other` whole into a list of pairs in which a key has one place
(`ks`, `vs`, `index`: a repeated key keeps its first place and takes its last
value), and then loop over the collection: `Union` yields the collection's
pairs as they come, `Replace` yields them with `other`'s value for a key
`other` has, and both end with the pairs of `other` whose key the collection
did not have. The keys here are numbers: a key that is not equal to itself
(NaN) is outside the model.
-/

namespace Collect

open Proc

variable {κ : Type} [DecidableEq κ]

/-- What the first loop leaves of `other`: the pairs by key, a repeated key in
the place of its first pair, with its last value. -/
def collapse (l : List (κ × α)) : List (κ × α) := l.foldl (fun acc p => upsert acc p.1 p.2) []

/-- The loop over the collection, `union.go:24-33` and `replace.go:24-33`:
`g` is what it yields for a pair, and `seen` is the keys it has met. -/
def keyedLoop (g : κ × α → κ × α) (acc : List (κ × α)) (c : Proc (κ × α)) (seen : List κ) :
    Proc (κ × α) :=
  forRange (fun seen p => Ctl.yieldThen (g p) (p.1 :: seen))
    (fun seen => emitAll (unseen acc seen)) c seen

theorem union_eq (c other : Proc (κ × α)) :
    union c other = foldDo (fun acc p => upsert acc p.1 p.2)
      (fun acc => keyedLoop id acc c []) other [] := rfl

theorem replace_eq (c other : Proc (κ × α)) :
    replace c other = foldDo (fun acc p => upsert acc p.1 p.2)
      (fun acc => keyedLoop (fun p => (p.1, (lookupKey acc p.1).getD p.2)) acc c []) other [] := rfl

theorem keyedLoop_wf (g : κ × α → κ × α) (acc : List (κ × α)) {c : Proc (κ × α)} (hc : Wf c)
    (seen : List κ) : Wf (keyedLoop g acc c seen) :=
  forRange_wf (fun _ _ => Ctl.yieldThen_wf _ _) (fun _ => emitAll_wf _) hc seen

theorem unseen_congr (acc : List (κ × α)) {s s' : List κ} (h : ∀ k, k ∈ s ↔ k ∈ s') :
    unseen acc s = unseen acc s' := by
  unfold unseen
  apply List.filter_congr
  intro e _
  have h1 : s.contains e.1 = s'.contains e.1 := by
    rw [Bool.eq_iff_iff]
    simp [h e.1]
  rw [h1]

theorem tags_emitAll (l : List α) : (emitAll l).tags = [] := by
  induction l with
  | nil => rfl
  | cons v vs ih => simpa [emitAll, tags] using ih

theorem keyedLoop_all (g : κ × α → κ × α) (acc : List (κ × α)) (c : Proc (κ × α))
    (seen : List κ) :
    (keyedLoop g acc c seen).out = c.out.map g ++
        (if c.fin = .returned then unseen acc (c.out.map (·.1) ++ seen) else []) ∧
      (keyedLoop g acc c seen).tags = c.tags ∧ (keyedLoop g acc c seen).fin = c.fin := by
  unfold keyedLoop
  induction c generalizing seen with
  | done => simp [tags, out_emitAll, fin_emitAll, tags_emitAll]
  | diverge => simp [tags]
  | panic => simp [tags]
  | read t k ih =>
    simp only [forRange_read, tags, fin_read, out_read]
    have h := ih seen
    exact ⟨h.1, by rw [h.2.1], h.2.2⟩
  | emit v k ih =>
    simp only [forRange_emit, Ctl.run_yieldThen, out_emit, tags, fin_emit, ↓reduceIte]
    have h := ih true (v.1 :: seen)
    refine ⟨?_, h.2.1, h.2.2⟩
    rw [h.1, List.map_cons, List.cons_append]
    have hc : (if (k true).fin = .returned then
        unseen acc ((k true).out.map (·.1) ++ v.1 :: seen) else []) =
        (if (k true).fin = .returned then
          unseen acc (v.1 :: ((k true).out.map (·.1) ++ seen)) else []) := by
      split
      · exact unseen_congr acc (by intro q; simp only [List.mem_append, List.mem_cons, or_left_comm])
      · rfl
    rw [hc]
    rfl

/-! ## What `other` leaves: the last value, in the first place -/

theorem lookupKey_map_set (acc : List (κ × α)) (k : κ) (v : α) (q : κ) :
    lookupKey (acc.map (fun e => if e.1 = k then (k, v) else e)) q =
      if q = k then (if acc.any (fun e => e.1 = k) then some v else none) else lookupKey acc q := by
  induction acc with
  | nil => simp [lookupKey]
  | cons e es ih =>
    by_cases h1 : e.1 = q
    · by_cases hq : q = k
      · subst hq
        simp [lookupKey, h1]
      · have hk : ¬ e.1 = k := fun h => hq (h1 ▸ h)
        simp [lookupKey, h1, hq]
    · have h2 : ¬ (if e.1 = k then (k, v) else e).1 = q := by
        by_cases hk : e.1 = k
        · simp [hk]; intro h; exact h1 (hk.trans h)
        · simpa [hk] using h1
      have ih' := ih
      simp only [lookupKey, List.map_cons, List.find?_cons, h1, h2, decide_false] at ih' ⊢
      rw [ih']
      by_cases hq : q = k
      · subst hq
        have h3 : decide (e.fst = q) = false := decide_eq_false h1
        simp only [↓reduceIte, List.any_cons, h3, Bool.false_or]
      · simp [hq]

theorem lookupKey_upsert (acc : List (κ × α)) (k : κ) (v : α) (q : κ) :
    lookupKey (upsert acc k v) q = if q = k then some v else lookupKey acc q := by
  unfold upsert
  by_cases hk : acc.any (fun e => e.1 = k) = true
  · simp only [hk, ↓reduceIte, lookupKey_map_set]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    have hn : ∀ e ∈ acc, ¬ e.1 = k := by
      intro e he h
      exact hk (by simp only [List.any_eq_true]; exact ⟨e, he, by simpa using h⟩)
    unfold lookupKey
    rw [List.find?_append]
    by_cases hq : q = k
    · subst hq
      have : acc.find? (fun e => e.1 = q) = none := by
        rw [List.find?_eq_none]; intro e he; simpa using hn e he
      simp [this]
    · simp [hq, Ne.symm hq]

theorem keys_upsert (acc : List (κ × α)) (k : κ) (v : α) :
    (upsert acc k v).map (·.1) =
      if k ∈ acc.map (·.1) then acc.map (·.1) else acc.map (·.1) ++ [k] := by
  unfold upsert
  by_cases hk : acc.any (fun e => e.1 = k) = true
  · have hm : k ∈ acc.map (·.1) := by
      simp only [List.any_eq_true] at hk
      obtain ⟨e, he, h⟩ := hk
      exact List.mem_map.2 ⟨e, he, by simpa using h⟩
    simp only [hk, ↓reduceIte, hm, List.map_map]
    apply List.map_congr_left
    intro e _
    by_cases h : e.1 = k <;> simp [h]
  · have hm : k ∉ acc.map (·.1) := by
      intro h
      obtain ⟨e, he, h⟩ := List.mem_map.1 h
      exact hk (by simp only [List.any_eq_true]; exact ⟨e, he, by simpa using h⟩)
    simp [hk, hm]

theorem lookupKey_foldl_upsert (l : List (κ × α)) (s : List (κ × α)) (q : κ) :
    lookupKey (l.foldl (fun acc p => upsert acc p.1 p.2) s) q =
      ((l.reverse.find? (fun p => p.1 = q)).map (·.2)).or (lookupKey s q) := by
  induction l generalizing s with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, lookupKey_upsert, List.reverse_cons, List.find?_append]
    cases h : ps.reverse.find? (fun p => decide (p.1 = q)) with
    | some e => simp
    | none =>
      by_cases hq : q = p.1
      · simp [hq]
      · simp [hq, Ne.symm hq]

/-- What the first loop leaves of `other`: a key has the last value it was
given. -/
theorem lookupKey_collapse (l : List (κ × α)) (q : κ) :
    lookupKey (collapse l) q = (l.reverse.find? (fun p => p.1 = q)).map (·.2) := by
  unfold collapse
  rw [lookupKey_foldl_upsert]
  simp [lookupKey]

theorem mem_keys_foldl_upsert (l : List (κ × α)) (s : List (κ × α)) (q : κ) :
    q ∈ (l.foldl (fun acc p => upsert acc p.1 p.2) s).map (·.1) ↔
      q ∈ s.map (·.1) ∨ q ∈ l.map (·.1) := by
  induction l generalizing s with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, keys_upsert]
    by_cases hm : p.1 ∈ s.map (·.1)
    · simp only [hm, ↓reduceIte, List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inl (h ▸ hm)
        · exact Or.inr h
    · simp [hm, or_assoc]

/-- `other` leaves a key if and only if it has it. -/
theorem mem_keys_collapse (l : List (κ × α)) (q : κ) :
    q ∈ (collapse l).map (·.1) ↔ q ∈ l.map (·.1) := by
  unfold collapse
  rw [mem_keys_foldl_upsert]
  simp

theorem nodup_keys_foldl_upsert (l : List (κ × α)) (s : List (κ × α))
    (h : (s.map (·.1)).Nodup) : ((l.foldl (fun acc p => upsert acc p.1 p.2) s).map (·.1)).Nodup := by
  induction l generalizing s with
  | nil => simpa using h
  | cons p ps ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    rw [keys_upsert]
    by_cases hm : p.1 ∈ s.map (·.1)
    · simpa [hm] using h
    · simp only [hm, ↓reduceIte]
      rw [List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      exact fun hab => hm (hab ▸ ha)

/-- A key has one place in what `other` leaves. -/
theorem nodup_keys_collapse (l : List (κ × α)) : ((collapse l).map (·.1)).Nodup :=
  nodup_keys_foldl_upsert l [] (by simp)

/-! ## What `Union` and `Replace` yield and read -/

theorem union_wf {c other : Proc (κ × α)} (hc : Wf c) (ho : Wf other) : Wf (union c other) := by
  rw [union_eq]
  exact foldDo_wf _ _ (fun acc => keyedLoop_wf id acc hc []) ho []

theorem replace_wf {c other : Proc (κ × α)} (hc : Wf c) (ho : Wf other) :
    Wf (replace c other) := by
  rw [replace_eq]
  exact foldDo_wf _ _ (fun acc => keyedLoop_wf _ acc hc []) ho []

theorem union_stops {c other : Proc (κ × α)} (hc : Stops c) (ho : Stops other) :
    Stops (union c other) :=
  (union_wf hc.wf ho.wf).stops

theorem replace_stops {c other : Proc (κ × α)} (hc : Stops c) (ho : Stops other) :
    Stops (replace c other) :=
  (replace_wf hc.wf ho.wf).stops

/-- `other` whole first, with no yield before the end of it, and then the
collection. -/
theorem evs_union (c other : Proc (κ × α)) :
    (union c other).evs = other.tags.map Event.read ++
      (if other.fin = .returned then (keyedLoop id (collapse other.out) c []).evs else []) := by
  rw [union_eq, evs_foldDo]
  rfl

theorem evs_replace (c other : Proc (κ × α)) :
    (replace c other).evs = other.tags.map Event.read ++
      (if other.fin = .returned then (keyedLoop
        (fun p => (p.1, (lookupKey (collapse other.out) p.1).getD p.2))
        (collapse other.out) c []).evs else []) := by
  rw [replace_eq, evs_foldDo]
  rfl

/-- The pairs: the collection's, as they come, and then the pairs `other`
leaves whose key the collection does not have. -/
theorem out_union (c other : Proc (κ × α)) :
    (union c other).out = if other.fin = .returned then
      c.out ++ (if c.fin = .returned then unseen (collapse other.out) (c.out.map (·.1)) else [])
      else [] := by
  rw [union_eq, out_foldDo]
  split
  · have := (keyedLoop_all id (collapse other.out) c []).1
    simp only [List.map_id, List.append_nil] at this
    exact this
  · rfl

/-- `Replace` yields the collection's pairs with the value `other` has for the
key, and the same pairs of `other` after them. -/
theorem out_replace (c other : Proc (κ × α)) :
    (replace c other).out = if other.fin = .returned then
      c.out.map (fun p => (p.1, (lookupKey (collapse other.out) p.1).getD p.2)) ++
        (if c.fin = .returned then unseen (collapse other.out) (c.out.map (·.1)) else [])
      else [] := by
  rw [replace_eq, out_foldDo]
  split
  · have := (keyedLoop_all (fun p => (p.1, (lookupKey (collapse other.out) p.1).getD p.2))
      (collapse other.out) c []).1
    simp only [List.append_nil] at this
    exact this
  · rfl

theorem tags_union (c other : Proc (κ × α)) :
    (union c other).tags = other.tags ++ (if other.fin = .returned then c.tags else []) := by
  rw [union_eq, tags_foldDo]
  congr 1
  split
  · exact (keyedLoop_all id _ c []).2.1
  · rfl

theorem tags_replace (c other : Proc (κ × α)) :
    (replace c other).tags = other.tags ++ (if other.fin = .returned then c.tags else []) := by
  rw [replace_eq, tags_foldDo]
  congr 1
  split
  · exact (keyedLoop_all _ _ c []).2.1
  · rfl

theorem fin_union (c other : Proc (κ × α)) :
    (union c other).fin = if other.fin = .returned then c.fin else other.fin := by
  rw [union_eq, fin_foldDo]
  split
  · exact (keyedLoop_all id _ c []).2.2
  · rfl

theorem fin_replace (c other : Proc (κ × α)) :
    (replace c other).fin = if other.fin = .returned then c.fin else other.fin := by
  rw [replace_eq, fin_foldDo]
  split
  · exact (keyedLoop_all _ _ c []).2.2
  · rfl

/-! ## The laws -/

theorem mem_unseen (acc : List (κ × α)) (seen : List κ) (e : κ × α) :
    e ∈ unseen acc seen ↔ e ∈ acc ∧ e.1 ∉ seen := by
  simp [unseen]

theorem lookupKey_eq_some_of_mem {acc : List (κ × α)} (hn : (acc.map (·.1)).Nodup) {k : κ} {v : α}
    (h : (k, v) ∈ acc) : lookupKey acc k = some v := by
  induction acc with
  | nil => simp at h
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h
    · simp [lookupKey]
    · have hk : e.1 ≠ k := fun he => hn.1 (he ▸ List.mem_map.2 ⟨(k, v), h, rfl⟩)
      simpa [lookupKey, hk] using ih hn.2 h

theorem mem_of_lookupKey_eq_some {acc : List (κ × α)} {k : κ} {v : α}
    (h : lookupKey acc k = some v) : (k, v) ∈ acc := by
  unfold lookupKey at h
  cases hf : acc.find? (fun e => e.1 = k) with
  | none => simp [hf] at h
  | some e =>
    rw [hf] at h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp at h2 h
    subst h2; subst h
    exact h1

/-- A pair is what `other` leaves if and only if its value is the last one
that `other` gave its key. -/
theorem mem_collapse_iff (l : List (κ × α)) (k : κ) (v : α) :
    (k, v) ∈ collapse l ↔ (l.reverse.find? (fun p => p.1 = k)).map (·.2) = some v := by
  constructor
  · intro h
    rw [← lookupKey_collapse]
    exact lookupKey_eq_some_of_mem (nodup_keys_collapse l) h
  · intro h
    rw [← lookupKey_collapse] at h
    exact mem_of_lookupKey_eq_some h

/-- The pairs `Union` yields after the collection's own, when both return:
those of `other` whose last value is for a key the collection does not have. -/
theorem union_extra_iff (c other : Proc (κ × α)) (k : κ) (v : α) :
    (k, v) ∈ unseen (collapse other.out) (c.out.map (·.1)) ↔
      (other.out.reverse.find? (fun p => p.1 = k)).map (·.2) = some v ∧ k ∉ c.out.map (·.1) := by
  rw [mem_unseen, mem_collapse_iff]

/-- `Union` of an empty collection is what `other` leaves. -/
theorem out_union_empty_left (t : Nat) (other : Proc (κ × α)) (ho : other.fin = .returned) :
    (union (ofList t []) other).out = collapse other.out := by
  rw [out_union]
  simp [ho, ofList_fin, ofList_out, unseen]

/-- A source that does not return stops `Union` before it reads the
collection, with nothing yielded. -/
theorem union_other_diverges (c : Proc (κ × α)) {other : Proc (κ × α)}
    (ho : other.fin ≠ .returned) :
    (union c other).tags = other.tags ∧ (union c other).out = [] ∧
      (union c other).fin = other.fin := by
  rw [tags_union, out_union, fin_union]
  simp [ho]

/-- `Replace` the same. -/
theorem replace_other_diverges (c : Proc (κ × α)) {other : Proc (κ × α)}
    (ho : other.fin ≠ .returned) :
    (replace c other).tags = other.tags ∧ (replace c other).out = [] ∧
      (replace c other).fin = other.fin := by
  rw [tags_replace, out_replace, fin_replace]
  simp [ho]

theorem keyedLoop_empty (g : κ × α → κ × α) (hg : ∀ p, g p = p) {c : Proc (κ × α)} (hc : Wf c)
    (seen : List κ) : keyedLoop g [] c seen = c := by
  unfold keyedLoop
  induction hc generalizing seen with
  | done => simp [unseen, emitAll]
  | diverge => rfl
  | read _ ih => simp only [forRange_read]; rw [ih]
  | @emit v k hf _ ih =>
    simp only [hg] at ih
    simp only [forRange_emit, Ctl.run_yieldThen, hg, hf]
    rw [ih (v.1 :: seen)]
    congr 1
    funext b
    cases b
    · simp [hf, Proc.afterBreak]
    · simp

/-- Nothing in `other` to give: `Union` is the collection, as a process, so
the reads and the yields are the same for every consumer. -/
theorem union_empty_other {c : Proc (κ × α)} (hc : Wf c) (t : Nat) :
    union c (ofList t []) = c :=
  keyedLoop_empty id (fun _ => rfl) hc []

/-- And `Replace`: there is no value to replace one with. -/
theorem replace_empty_other {c : Proc (κ × α)} (hc : Wf c) (t : Nat) :
    replace c (ofList t []) = c :=
  keyedLoop_empty _ (fun p => by simp [lookupKey]) hc []

/-! ## Examples: the order and the values -/

/-- A key `other` has twice keeps the place of its first pair, with the value
of its last. -/
theorem union_last_value_wins :
    (union (ofList 0 []) (ofList 1 [(1, 10), (2, 5), (1, 20)])).out = [(1, 20), (2, 5)] := by
  decide

/-- A key the collection has is not taken from `other`: its pair is the
collection's. -/
theorem union_collection_wins :
    (union (ofList 0 [(1, 10)]) (ofList 1 [(1, 99), (2, 5)])).out = [(1, 10), (2, 5)] := by
  decide

/-- A key the collection has twice is yielded twice: the collection's pairs
come as they are. -/
theorem union_keeps_collection_pairs :
    (union (ofList 0 [(1, 1), (1, 2)]) (ofList 1 [(1, 3), (2, 4)])).out = [(1, 1), (1, 2), (2, 4)] := by
  decide

/-- `Union` is not commutative: for a shared key it is the collection's value
that stays. -/
theorem union_not_comm :
    (union (ofList 0 [(1, 10)]) (ofList 1 [(1, 99)])).out ≠
      (union (ofList 1 [(1, 99)]) (ofList 0 [(1, 10)])).out := by
  decide

/-- `other` is read whole before the collection. -/
theorem union_reads_other_first :
    (union (ofList 0 [(1, 10), (2, 20)]) (ofList 1 [(3, 30), (4, 40)])).tags = [1, 1, 0, 0] := by
  decide

/-- `Replace` gives a pair of the collection the value of `other`, where
`Union` leaves its own. -/
theorem replace_other_wins :
    (replace (ofList 0 [(1, 10), (2, 20)]) (ofList 1 [(2, 99), (3, 5)])).out =
      [(1, 10), (2, 99), (3, 5)] := by
  decide

theorem union_ne_replace :
    (union (ofList 0 [(1, 10), (2, 20)]) (ofList 1 [(2, 99), (3, 5)])).out =
      [(1, 10), (2, 20), (3, 5)] := by
  decide

end Collect
