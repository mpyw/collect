import Collect.Sets

/-!
# The laws of the set operations, and what is not a law

`DiffBy` and `IntersectBy` split a collection: a value is in one and not the
other. `Diff` is not `Intersect`'s complement in what it reads: the
`Intersect` of an empty `other` reads the whole collection, which a guard
would have saved, and the `Diff` of it is the collection.
-/

namespace Collect

open Proc

variable {α β σ κ ε ι : Type}

/-- A `Filter` that keeps everything is the collection, as a process. -/
theorem filter_all_eq (keep : α → Bool) (hk : ∀ v, keep v = true) {c : Proc α} (hc : Wf c) :
    filter keep c = c := by
  unfold filter
  simp only [hk, ↓reduceIte]
  induction hc with
  | done => rfl
  | diverge => rfl
  | read _ ih => simp only [forRange_read]; rw [ih]
  | @emit v k hf _ ih =>
    simp only [forRange_emit, Ctl.run_yieldThen, hf]
    rw [ih]
    congr 1
    funext b
    cases b
    · simp [hf, Proc.afterBreak]
    · simp

/-- Two filters by a predicate and its negation keep every value once. -/
theorem filter_perm_of_not (p q : α → Bool) (h : ∀ x, q x = !p x) (l : List α) :
    (l.filter p ++ l.filter q).Perm l := by
  have : q = fun x => !p x := funext h
  subst this
  exact List.filter_append_perm p l

theorem filter_sublist_of_imp (p q : α → Bool) (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter p).Sublist (l.filter q)
  | [] => List.Sublist.slnil
  | a :: l => by
    have ih := filter_sublist_of_imp p q h l
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (h a hp)]
      exact ih.cons_cons a
    · by_cases hq : q a = true
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos hq]
        exact ih.cons a
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_neg hq]
        exact ih

/-! ## Values: the two halves of a collection -/

theorem diffBy_intersectBy_perm [DecidableEq κ] (f : α → κ) (c other : Proc α)
    (h : other.fin = .returned) :
    ((diffBy f c other).out ++ (intersectBy f c other).out).Perm c.out := by
  rw [out_diffBy, out_intersectBy]
  simp only [h, ↓reduceIte]
  exact filter_perm_of_not _ _ (fun v => by simp only [decide_not, Bool.not_not]) _

theorem diffFunc_intersectFunc_perm (eq : α → α → Bool) (c other : Proc α)
    (h : other.fin = .returned) :
    ((diffFunc eq c other).out ++ (intersectFunc eq c other).out).Perm c.out := by
  rw [out_diffFunc, out_intersectFunc]
  simp only [h, ↓reduceIte]
  exact filter_perm_of_not _ _ (fun v => by simp) _

theorem diffKeys_intersectKeys_perm [DecidableEq κ] (c other : Proc (κ × β))
    (h : other.fin = .returned) :
    ((diffKeys c other).out ++ (intersectKeys c other).out).Perm c.out := by
  rw [out_diffKeys, out_intersectKeys]
  simp only [h, ↓reduceIte]
  exact filter_perm_of_not _ _ (fun v => by simp) _

theorem diffAssocBy_intersectAssocBy_perm [DecidableEq κ] [DecidableEq ε] (f : β → ε)
    (c other : Proc (κ × β)) (h : other.fin = .returned) :
    ((diffAssocBy f c other).out ++ (intersectAssocBy f c other).out).Perm c.out := by
  rw [out_diffAssocBy, out_intersectAssocBy]
  simp only [h, ↓reduceIte]
  exact filter_perm_of_not _ _ (fun v => by simp) _

/-- A collection against itself: `Diff` has nothing left, and `Intersect` has
everything. -/
theorem diffBy_self [DecidableEq κ] (f : α → κ) (c other : Proc α) (h : other.fin = .returned)
    (hs : other.out = c.out) : (diffBy f c other).out = [] := by
  rw [out_diffBy]
  simp only [h, ↓reduceIte, hs]
  rw [List.filter_eq_nil_iff]
  intro v hv
  simp [List.mem_map_of_mem hv]

theorem intersectBy_self [DecidableEq κ] (f : α → κ) (c other : Proc α)
    (h : other.fin = .returned) (hs : other.out = c.out) :
    (intersectBy f c other).out = c.out := by
  rw [out_intersectBy]
  simp only [h, ↓reduceIte, hs]
  rw [List.filter_eq_self]
  intro v hv
  simp [List.mem_map_of_mem hv]

/-- Taking the difference twice with the same `other` changes nothing, and so
does the intersection. -/
theorem diffBy_idem [DecidableEq κ] (f : α → κ) (c other : Proc α) (h : other.fin = .returned) :
    (diffBy f (diffBy f c other) other).out = (diffBy f c other).out := by
  rw [out_diffBy f (diffBy f c other) other, out_diffBy f c other]
  simp only [h, ↓reduceIte, List.filter_filter, Bool.and_self]

theorem intersectBy_idem [DecidableEq κ] (f : α → κ) (c other : Proc α)
    (h : other.fin = .returned) :
    (intersectBy f (intersectBy f c other) other).out = (intersectBy f c other).out := by
  rw [out_intersectBy f (intersectBy f c other) other, out_intersectBy f c other]
  simp only [h, ↓reduceIte, List.filter_filter, Bool.and_self]

/-- `DiffFunc` with `=` is `DiffBy` of the identity. -/
theorem diffFunc_eq_diffBy [DecidableEq α] (c other : Proc α) :
    (diffFunc (fun a b => decide (a = b)) c other).out = (diffBy id c other).out := by
  rw [out_diffFunc, out_diffBy]
  split
  · congr 1
    funext v
    rw [Bool.eq_iff_iff]
    simp
    exact ⟨fun h hv => h v hv rfl, fun h x hx hvx => h (hvx ▸ hx)⟩
  · rfl

/-! ## An empty `other` -/

/-- `Diff` of nothing is the collection, as a process: the same reads and the
same yields for every consumer. -/
theorem diffBy_empty_other [DecidableEq κ] (f : α → κ) {c : Proc α} (hc : Wf c) (t : Nat) :
    diffBy f c (ofList t []) = c := by
  unfold diffBy setOp foldDo
  exact filter_all_eq _ (by simp) hc

theorem diffFunc_empty_other (eq : α → α → Bool) {c : Proc α} (hc : Wf c) (t : Nat) :
    diffFunc eq c (ofList t []) = c := by
  unfold diffFunc setOp foldDo
  exact filter_all_eq _ (by simp) hc

/-- `Intersect` of nothing yields nothing, and still reads the whole
collection: there is no guard that returns before the loop, as `CrossJoin`'s
`len(others) == 0` is. -/
theorem intersectBy_empty_other_reads_all [DecidableEq κ] (f : α → κ) (c : Proc α) (t : Nat) :
    (intersectBy f c (ofList t [])).tags = c.tags ∧ (intersectBy f c (ofList t [])).out = [] ∧
      (intersectBy f c (ofList t [])).fin = c.fin := by
  unfold intersectBy
  rw [tags_setOp, out_setOp, fin_setOp]
  simp [ofList_fin, ofList_out, ofList, tags]

/-- So an empty `other` and a collection that never ends: `Diff` yields the
collection, and `Intersect` never returns and yields nothing. -/
theorem intersectBy_empty_other_endless_diverges :
    (intersectBy id (endless 0 id 3) (ofList 1 ([] : List Nat))).fin = .diverged ∧
      (intersectBy id (endless 0 id 3) (ofList 1 ([] : List Nat))).out = [] := by
  unfold intersectBy
  rw [fin_setOp, out_setOp]
  simp [ofList_fin, endless_fin_ne, ofList_out]

/-! ## The keys and the values of a pair -/

theorem find_none_of_not_mem [DecidableEq κ] (l : List (κ × β)) (k : κ)
    (h : k ∉ l.map (·.1)) : l.reverse.find? (fun q => q.1 = k) = none := by
  rw [List.find?_eq_none]
  intro q hq hd
  have hm : q ∈ l := List.mem_reverse.1 hq
  have h1 : q.1 ∈ l.map (·.1) := List.mem_map_of_mem hm
  exact h ((of_decide_eq_true hd) ▸ h1)

/-- `DiffKeys` drops more than `DiffAssocBy`: a pair that `DiffKeys` yields is
a pair whose key `other` does not have, so `DiffAssocBy` yields it too. -/
theorem diffKeys_sublist_diffAssocBy [DecidableEq κ] [DecidableEq ε] (f : β → ε)
    (c other : Proc (κ × β)) :
    (diffKeys c other).out.Sublist (diffAssocBy f c other).out := by
  rw [out_diffKeys, out_diffAssocBy]
  split
  · apply filter_sublist_of_imp
    intro p hp
    have hk : p.1 ∉ other.out.map (·.1) := by simpa using hp
    rw [find_none_of_not_mem _ _ hk]
    simp
  · exact List.Sublist.slnil

/-- And `IntersectAssocBy` yields less than `IntersectKeys`. -/
theorem intersectAssocBy_sublist_intersectKeys [DecidableEq κ] [DecidableEq ε] (f : β → ε)
    (c other : Proc (κ × β)) :
    (intersectAssocBy f c other).out.Sublist (intersectKeys c other).out := by
  rw [out_intersectKeys, out_intersectAssocBy]
  split
  · apply filter_sublist_of_imp
    intro p hp
    by_cases hk : p.1 ∈ other.out.map (·.1)
    · simpa using hk
    · rw [find_none_of_not_mem _ _ hk] at hp
      simp at hp
  · exact List.Sublist.slnil

/-! ## Counterexamples and examples -/

/-- `Diff` is not symmetric. -/
theorem diffBy_not_comm :
    (diffBy id (ofList 0 [1, 2]) (ofList 1 [2, 3])).out ≠
      (diffBy id (ofList 0 [2, 3]) (ofList 1 [1, 2])).out := by
  rw [out_diffBy, out_diffBy]
  simp [ofList_fin, ofList_out]

/-- The key `f` gives decides, not the value: with the parity as the key,
5 is dropped by the 3 in `other`. -/
theorem diffBy_by_key :
    (diffBy (fun x : Nat => x % 2) (ofList 0 [1, 2, 3, 4]) (ofList 1 [5])).out = [2, 4] := by
  rw [out_diffBy]
  simp [ofList_fin, ofList_out]

/-- `eq(v, o)` has the collection's value first: with `<`, a value is dropped
when `other` has a greater one. -/
theorem diffFunc_arg_order :
    (diffFunc (fun a b : Nat => decide (a < b)) (ofList 0 [1, 2, 3]) (ofList 1 [2])).out = [2, 3] ∧
      (diffFunc (fun a b : Nat => decide (b < a)) (ofList 0 [1, 2, 3]) (ofList 1 [2])).out =
        [1, 2] := by
  rw [out_diffFunc, out_diffFunc]
  simp [ofList_fin, ofList_out]

/-- `Diff` of the keys is not `Diff` of the values: the pair `(1, 5)` has a
key that `other` has not, and a value that it has. -/
theorem diffBy_ignores_keys :
    (diffByKeyed id (ofList 0 [(1, 5)]) (ofList 1 [(2, 5)])).out = [] ∧
      (diffKeys (ofList 0 [(1, 5)]) (ofList 1 [(2, 5)])).out = [(1, 5)] := by
  rw [out_diffByKeyed, out_diffKeys]
  simp [ofList_fin, ofList_out]

/-- `DiffKeys` is not `DiffAssocBy`: the same key with another value stays. -/
theorem diffKeys_ne_diffAssocBy :
    (diffKeys (ofList 0 [(1, 5)]) (ofList 1 [(1, 6)])).out = [] ∧
      (diffAssocBy id (ofList 0 [(1, 5)]) (ofList 1 [(1, 6)])).out = [(1, 5)] := by
  rw [out_diffKeys, out_diffAssocBy]
  simp [ofList_fin, ofList_out]

/-- When `other` has a key twice, its last value counts: `(1, 10)` of the
collection differs from the last value 20, and stays, and `(1, 20)` goes. With
the first value counting, `(1, 10)` would go and `(1, 20)` stay. -/
theorem diffAssocBy_last_wins :
    (diffAssocBy id (ofList 0 [(1, 10), (1, 20)]) (ofList 1 [(1, 10), (1, 20)])).out =
      [(1, 10)] := by
  rw [out_diffAssocBy]
  simp [ofList_fin, ofList_out]

theorem intersectAssocBy_last_wins :
    (intersectAssocBy id (ofList 0 [(1, 10), (1, 20)]) (ofList 1 [(1, 10), (1, 20)])).out =
      [(1, 20)] := by
  rw [out_intersectAssocBy]
  simp [ofList_fin, ofList_out]

/-- `other` is read whole before the collection, for both. -/
theorem diffBy_reads_other_first :
    (diffBy id (ofList 0 [1, 2]) (ofList 1 [3, 4])).tags = [1, 1, 0, 0] := by
  rw [tags_diffBy]
  simp [ofList_fin]
  decide

/-- The chain theorem has a witness: the sources of a real call meet its
hypotheses, and a chain runs after the call. -/
theorem diffBy_chain_witness :
    Stops (chain [Op.take 2, Op.map (· + 1)] (diffBy id (ofList 0 [1, 2, 3]) (ofList 1 [2]))) :=
  diffBy_chain_stops _ _ (ofList_wf 0 _) (ofList_wf 1 _)

/-- For every consumer that stops after `j + 1` values, a set operation yields
the first `j + 1` of what it yields to a consumer that takes everything. -/
theorem setOp_stopAt (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) {c : Proc α}
    {other : Proc β} (hc : Wf c) (ho : Wf other) (j : Nat) :
    yields ((setOp step s keep c other).trace (stopAt j)).1 =
      (setOp step s keep c other).out.take (j + 1) :=
  (setOp_wf step s keep hc ho).yields_stopAt j

theorem nreads_setOp (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) (c : Proc α)
    (other : Proc β) :
    (setOp step s keep c other).nreads =
      other.nreads + (if other.fin = .returned then c.nreads else 0) := by
  rw [nreads_eq_tags, tags_setOp, nreads_eq_tags, nreads_eq_tags]
  split <;> simp

/-- No consumer makes a set operation read more than that. -/
theorem setOp_reads_le (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) {c : Proc α}
    {other : Proc β} (hc : Wf c) (ho : Wf other) (a : Nat → Bool) :
    reads ((setOp step s keep c other).trace a).1 ≤ other.nreads +
      (if other.fin = .returned then c.nreads else 0) := by
  rw [← nreads_setOp]
  exact (setOp_wf step s keep hc ho).reads_le a

end Collect
