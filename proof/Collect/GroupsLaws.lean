import Collect.GroupsProofs

/-!
# The laws of the group methods, and the counterexamples

| Law | Statement | Where |
| --- | --- | --- |
| `MapToGroups(v => (f(v), v))` is `GroupBy(f)` | the same process | `mapToGroups_pair` |
| `CountBy(f)` is `GroupBy(f)` and then the length of each group | the same process | `countBy_eq_map_groupBy` |
| The keys of `GroupBy(f)` are `Map(f)` and then `UniqueBy` | the same values | `groupBy_keys_eq_uniqueBy` |
| `GroupBy` then `FlatMap` of the identity is a permutation of the source | and is the source for keys that are all different, or all the same | `groupBy_perm`, `groupBy_distinct`, `groupBy_const` |
| `GroupBy` is not `ChunkBy` | a key that comes back is one group for the first and two runs for the second | `groupBy_not_chunkBy` |
| `GroupBy` then `FlatMap` of the identity is not the source | the values come out by key | `groupBy_flatten_not_id` |
-/

namespace Collect

open Proc

variable {α β γ ε κ ι : Type}

theorem map_emitAll (h : α → β) (l : List α) : map h (emitAll l) = emitAll (l.map h) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    simp only [emitAll, map_emit, List.map_cons]
    congr 1
    funext b
    cases b <;> simp [ih]

/-- `Map` after a method that reads every value first is that method with
the function applied to what it yields: the same reads, in the same places. -/
theorem map_readAllThen (h : β → γ) (g : List α → List β) (c : Proc α) :
    map h (readAllThen g c) = readAllThen (fun l => (g l).map h) c := by
  unfold readAllThen
  suffices ∀ buf : List α, map h (forRange readAllBody (fun buf => emitAll (g buf)) c buf) =
      forRange readAllBody (fun buf => emitAll ((g buf).map h)) c buf from this []
  induction c with
  | done => intro buf; simp only [forRange_done, map_emitAll]
  | diverge => intro buf; rfl
  | panic => intro buf; rfl
  | read t k ih => intro buf; simp only [forRange_read, map_read, ih buf]
  | emit v k ih =>
    intro buf
    simp only [forRange_emit, Ctl.run_cont, readAllBody]
    exact ih true (buf ++ [v])

/-! ## The methods are each other's instances -/

/-- `MapToGroups` of a function that returns the value itself with its key is
`GroupBy`: the same process, so the same reads and the same groups for every
consumer. -/
theorem mapToGroups_pair [DecidableEq κ] (f : α → κ) (c : Proc α) :
    mapToGroups (fun v => (f v, v)) c = groupBy f c := rfl

/-- `CountBy` is `GroupBy` and then the length of each group, as processes:
the reads are the same, and so is every yield, for every consumer. -/
theorem countBy_eq_map_groupBy [DecidableEq κ] (f : α → κ) (c : Proc α) :
    countBy f c = map (fun p => (p.1, p.2.length)) (groupBy f c) := by
  rw [countBy_eq, groupBy_eq, map_readAllThen]
  congr 1
  funext l
  have := groupsOf_map_elem (fun v => (f v, v)) (fun _ => ()) l
  simp only at this
  rw [this, List.map_map]
  simp [Function.comp_def]

/-- `GroupBy`'s keys are what `Map(f)` and then `UniqueBy` yield. -/
theorem groupBy_keys_eq_uniqueBy [DecidableEq κ] (f : α → κ) (c : Proc α)
    (hc : c.fin = .returned) :
    (groupBy f c).out.map (·.1) = (uniqueBy id (map f c)).out := by
  rw [groupBy_keys f c hc, out_uniqueBy, out_map]

/-! ## Keys that are all different, and keys that are all the same -/

theorem groupAdd_new [DecidableEq κ] (acc : List (κ × List ε)) (k : κ) (e : ε)
    (h : k ∉ acc.map (·.1)) : groupAdd acc k e = acc ++ [(k, [e])] := by
  induction acc with
  | nil => rfl
  | cons g gs ih =>
    have h1 : ¬ g.1 = k := fun e => h (e ▸ List.mem_cons_self)
    have h2 : k ∉ gs.map (·.1) := fun e => h (List.mem_cons_of_mem _ e)
    simp [groupAdd, h1, ih h2]

/-- A value with a key of its own is a group of one, and the groups are in
the order of the source: so `GroupBy` then `FlatMap` of the identity is the
source for keys that are all different. -/
theorem groupsOf_distinct [DecidableEq κ] (add : α → κ × ε) (l : List α)
    (h : (l.map (fun v => (add v).1)).Nodup) :
    groupsOf add l = l.map (fun v => ((add v).1, [(add v).2])) := by
  induction l using groups_snoc_induction with
  | nil => rfl
  | snoc l v ih =>
    rw [List.map_append, List.nodup_append] at h
    have hl := ih h.1
    rw [groupsOf_snoc, hl, groupAdd_new, List.map_append]
    · simp
    · intro hm
      obtain ⟨g, hg, hk⟩ := List.mem_map.1 hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
      exact h.2.2 _ (List.mem_map.2 ⟨x, hx, rfl⟩) _ (by simp) hk

theorem groupBy_distinct [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned)
    (h : (c.out.map f).Nodup) :
    (groupBy f c).out.flatMap (·.2) = c.out := by
  rw [out_groupBy f c hc, groupsOf_distinct _ _ h]
  generalize c.out = l
  induction l with
  | nil => rfl
  | cons v vs ih => simpa using ih

/-- And with one key, there is one group, with every value in its place. -/
theorem groupsOf_const [DecidableEq κ] (add : α → κ × ε) (l : List α) (k : κ)
    (h : ∀ v ∈ l, (add v).1 = k) (hne : l ≠ []) :
    groupsOf add l = [(k, l.map (fun v => (add v).2))] := by
  induction l using groups_snoc_induction with
  | nil => exact absurd rfl hne
  | snoc l v ih =>
    rw [groupsOf_snoc]
    by_cases hl : l = []
    · subst hl
      simp [groupsOf, groupAdd, h v (by simp)]
    · rw [ih (fun w hw => h w (List.mem_append_left _ hw)) hl]
      simp [groupAdd, h v (by simp)]

theorem groupBy_const [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) (k : κ)
    (h : ∀ v ∈ c.out, f v = k) (hne : c.out ≠ []) :
    (groupBy f c).out = [(k, c.out)] := by
  rw [out_groupBy f c hc, groupsOf_const _ _ k h hne]
  simp

/-- Every key different means every group is of one, and every mode: all of
the keys. -/
theorem modeBy_distinct [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned)
    (h : (c.out.map f).Nodup) : (modeBy f c).out = c.out.map f := by
  rw [out_modeBy f c hc]
  have hg := groupsOf_distinct (fun v => (f v, ())) c.out h
  unfold modeKeys
  rw [hg]
  by_cases hne : c.out = []
  · simp [hne]
  · have hm : mostOf (c.out.map (fun v => (f v, [()]))) = 1 := by
      obtain ⟨g, hg1, hl⟩ := mostOf_mem (c.out.map (fun v => (f v, [()]))) (by simpa using hne)
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hg1
      simpa using hl.symm
    rw [hm, List.filter_eq_self.2 (by simp), List.map_map]
    rfl

/-! ## The keyed forms keep their pairs

`KeyedCollection.GroupBy` is the loop over pairs, with `f(k, v)` for the key,
and a group of pairs: each pair is in a group with its own key. -/

theorem groupByKeyed_perm [DecidableEq γ] (f : κ → α → γ) (c : Proc (κ × α))
    (hc : c.fin = .returned) :
    ((groupByKeyed f c).out.flatMap (·.2)).Perm c.out := groupBy_perm _ c hc

theorem groupByKeyed_group [DecidableEq γ] (f : κ → α → γ) (c : Proc (κ × α))
    (hc : c.fin = .returned) {g : γ} {ps : List (κ × α)} (h : (g, ps) ∈ (groupByKeyed f c).out) :
    ps = c.out.filter (fun p => f p.1 p.2 = g) := groupBy_group _ c hc h

/-! ## A source that closes is never stopped by them

A method that reads every value first answers every `yield` of the source
with true: it only stops when the source has returned. So a source that
reads once more after `yield` returned false (`closeWith`) makes no
difference to it, and the differential test's closing source is the same run
as an ordinary one. -/

theorem readAllThen_closeWith (g : List α → List β) (t : Nat) (c : Proc α) :
    readAllThen g (closeWith t c) = readAllThen g c := by
  unfold readAllThen
  suffices ∀ buf : List α, forRange readAllBody (fun buf => emitAll (g buf)) (closeWith t c) buf =
      forRange readAllBody (fun buf => emitAll (g buf)) c buf from this []
  induction c with
  | done => intro buf; rfl
  | diverge => intro buf; rfl
  | panic => intro buf; rfl
  | read s k ih => intro buf; simp only [closeWith, forRange_read, ih buf]
  | emit v k ih =>
    intro buf
    simp only [closeWith, forRange_emit, Ctl.run_cont, readAllBody, ite_true]
    exact ih true (buf ++ [v])

theorem groupBy_closeWith [DecidableEq κ] (f : α → κ) (t : Nat) (c : Proc α) :
    groupBy f (closeWith t c) = groupBy f c := by
  rw [groupBy_eq, groupBy_eq, readAllThen_closeWith]

/-! ## The counterexamples, and runs that meet the hypotheses -/

/-- `GroupBy` is not `ChunkBy`: a key that comes back is one group for the
first, and a run of its own for the second. -/
theorem groupBy_not_chunkBy :
    (groupBy id (ofList 0 [1, 2, 1])).out = [(1, [1, 1]), (2, [2])] ∧
      (chunkBy id (ofList 0 [1, 2, 1])).out = [[1], [2], [1]] := by
  decide

/-- `GroupBy` then `FlatMap` of the identity is not the source: the values
come out by key (`groupBy_perm` is the law that holds). -/
theorem groupBy_flatten_not_id :
    (groupBy id (ofList 0 [1, 2, 1])).out.flatMap (·.2) = [1, 1, 2] ∧
      (ofList 0 [1, 2, 1] : Proc Nat).out = [1, 2, 1] := by
  decide

/-- A key is the whole key: `GroupBy` of the values does not count one group
a key could be in: a key that comes back is not a group of its own. -/
theorem groupBy_witness :
    (groupBy (· % 2) (ofList 0 [1, 2, 3, 4, 5])).out = [(1, [1, 3, 5]), (0, [2, 4])] ∧
      yields ((groupBy (· % 2) (ofList 0 [1, 2, 3, 4, 5])).trace (stopAt 0)).1 = [(1, [1, 3, 5])] := by
  decide

/-- A consumer that stops at the first group has made `GroupBy` read all of
five values: `groupBy_reads_all` through a source that meets its hypotheses. -/
theorem groupBy_reads_all_witness :
    reads ((groupBy (· % 2) (ofList 0 [1, 2, 3, 4, 5])).trace (stopAt 0)).1 = 5 := by
  rw [groupBy_reads_all _ (ofList_wf 0 _) (ofList_fin 0 _), ofList_nreads]
  rfl

/-- An endless source cut by its limit gives no group, whatever the consumer. -/
theorem groupBy_endless_witness (a : Nat → Bool) :
    yields ((groupBy id (endless 0 id 3)).trace a).1 = [] ∧
      ((groupBy id (endless 0 id 3)).trace a).2 = .diverged :=
  groupBy_diverges _ (endless_wf 0 id 3) (endless_fin_ne 0 id 3) a

/-- `CountBy` counts what `GroupBy` collects, key by key in the order they
came. -/
theorem countBy_witness :
    (countBy id (ofList 0 [3, 1, 3])).out = [(3, 2), (1, 1)] := by
  decide

/-- `ModeBy` yields every key that is as frequent as the most frequent, in
the order they came, and not just one. -/
theorem modeBy_witness :
    (modeBy id (ofList 0 [1, 2, 2, 3, 3])).out = [2, 3] ∧
      (modeBy id (ofList 0 [3, 1, 3, 1])).out = [3, 1] ∧
      (modeBy id (ofList 0 ([] : List Nat))).out = [] := by
  decide

end Collect
