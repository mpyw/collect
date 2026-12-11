import Collect.GroupsValues
import Collect.Chain
import Collect.Keyed

/-!
# What `GroupBy`, `MapToGroups`, `CountBy` and `ModeBy` do

The protocol, the reads, the values and the laws of the four methods. They
are `readAllThen` of a function of the groups (`Groups.lean`), so the
protocol and the reads are the theorems of `readAllThen` for that function,
and what is new is what the groups are (`GroupsValues.lean`) and how the
methods relate to one another and to `ChunkBy`.
-/

namespace Collect

open Proc

variable {α β γ ε κ ι : Type}

/-! ## Protocol: after `yield` returns false they return

A source that stops makes a group method stop, for every consumer. The keyed
forms are the same loops, so the theorems of the collection forms say it of
them as well. -/

theorem groupsLoop_wf [DecidableEq κ] (add : α → κ × ε) (g : List (κ × List ε) → List β)
    {c : Proc α} (h : Wf c) : Wf (groupsLoop add (fun acc => emitAll (g acc)) c) := by
  rw [groupsLoop_eq]; exact readAllThen_wf _ h

theorem groupBy_wf [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c) : Wf (groupBy f c) :=
  groupsLoop_wf _ (fun acc => acc) h

theorem mapToGroups_wf [DecidableEq κ] (f : α → κ × ε) {c : Proc α} (h : Wf c) :
    Wf (mapToGroups f c) :=
  groupsLoop_wf _ (fun acc => acc) h

theorem countBy_wf [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c) : Wf (countBy f c) :=
  groupsLoop_wf _ _ h

theorem modeBy_wf [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c) : Wf (modeBy f c) := by
  rw [modeBy_eq]; exact readAllThen_wf _ h

theorem groupByKeyed_wf [DecidableEq γ] (f : κ → α → γ) {c : Proc (κ × α)} (h : Wf c) :
    Wf (groupByKeyed f c) := groupBy_wf _ h

theorem mapToGroupsKeyed_wf [DecidableEq γ] (f : κ → α → γ × ε) {c : Proc (κ × α)} (h : Wf c) :
    Wf (mapToGroupsKeyed f c) := mapToGroups_wf _ h

theorem countByKeyed_wf [DecidableEq γ] (f : κ → α → γ) {c : Proc (κ × α)} (h : Wf c) :
    Wf (countByKeyed f c) := countBy_wf _ h

theorem modeByKeyed_wf [DecidableEq γ] (f : κ → α → γ) {c : Proc (κ × α)} (h : Wf c) :
    Wf (modeByKeyed f c) := modeBy_wf _ h

theorem groupBy_stops [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Stops c) :
    Stops (groupBy f c) := (groupBy_wf f h.wf).stops

theorem mapToGroups_stops [DecidableEq κ] (f : α → κ × ε) {c : Proc α} (h : Stops c) :
    Stops (mapToGroups f c) := (mapToGroups_wf f h.wf).stops

theorem countBy_stops [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Stops c) :
    Stops (countBy f c) := (countBy_wf f h.wf).stops

theorem modeBy_stops [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Stops c) :
    Stops (modeBy f c) := (modeBy_wf f h.wf).stops

/-- A chain of the earlier methods goes on after a group method and stops. -/
theorem groupBy_chain_stops [DecidableEq κ] (ops : List (Op (κ × List α))) (f : α → κ)
    {c : Proc α} (h : Wf c) : Stops (chain ops (groupBy f c)) :=
  chain_stops ops (groupBy_wf f h).stops

theorem mapToGroups_chain_stops [DecidableEq κ] (ops : List (Op (κ × List ε))) (f : α → κ × ε)
    {c : Proc α} (h : Wf c) : Stops (chain ops (mapToGroups f c)) :=
  chain_stops ops (mapToGroups_wf f h).stops

theorem countBy_chain_stops [DecidableEq κ] (ops : List (Op (κ × Nat))) (f : α → κ)
    {c : Proc α} (h : Wf c) : Stops (chain ops (countBy f c)) :=
  chain_stops ops (countBy_wf f h).stops

theorem modeBy_chain_stops [DecidableEq κ] (ops : List (Op κ)) (f : α → κ)
    {c : Proc α} (h : Wf c) : Stops (chain ops (modeBy f c)) :=
  chain_stops ops (modeBy_wf f h).stops

/-! ## Reads: all of the source, and then the first group

The reads of the loop are the source's own: `tags` is the numbers of the
sources it reads, in order, and a group method has the one's. -/

theorem tags_readAllThen (g : List α → List β) (c : Proc α) : (readAllThen g c).tags = c.tags := by
  have := tags_readAllDo (fun buf => emitAll (g buf)) c
  rw [readAllThen_eq_readAllDo, this]
  simp [tags_emitAll]

theorem tags_groupsLoop [DecidableEq κ] (add : α → κ × ε) (g : List (κ × List ε) → List β)
    (c : Proc α) : (groupsLoop add (fun acc => emitAll (g acc)) c).tags = c.tags := by
  rw [groupsLoop_eq, tags_readAllThen]

theorem tags_groupBy [DecidableEq κ] (f : α → κ) (c : Proc α) : (groupBy f c).tags = c.tags :=
  tags_groupsLoop _ (fun acc => acc) c

theorem tags_mapToGroups [DecidableEq κ] (f : α → κ × ε) (c : Proc α) :
    (mapToGroups f c).tags = c.tags := tags_groupsLoop _ (fun acc => acc) c

theorem tags_countBy [DecidableEq κ] (f : α → κ) (c : Proc α) : (countBy f c).tags = c.tags :=
  tags_groupsLoop _ _ c

theorem tags_modeBy [DecidableEq κ] (f : α → κ) (c : Proc α) : (modeBy f c).tags = c.tags := by
  rw [modeBy_eq, tags_readAllThen]

/-- Whatever its consumer does, a group method has made its source read
every value when its first group comes: a consumer that stops at the first
group saves it nothing. -/
theorem groupBy_reads_all [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c)
    (hc : c.fin = .returned) (a : Nat → Bool) :
    reads ((groupBy f c).trace a).1 = c.nreads := by
  rw [groupBy_eq]; exact readAllThen_reads_all _ h hc a

theorem mapToGroups_reads_all [DecidableEq κ] (f : α → κ × ε) {c : Proc α} (h : Wf c)
    (hc : c.fin = .returned) (a : Nat → Bool) :
    reads ((mapToGroups f c).trace a).1 = c.nreads := by
  rw [mapToGroups_eq]; exact readAllThen_reads_all _ h hc a

theorem countBy_reads_all [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c)
    (hc : c.fin = .returned) (a : Nat → Bool) :
    reads ((countBy f c).trace a).1 = c.nreads := by
  rw [countBy_eq]; exact readAllThen_reads_all _ h hc a

theorem modeBy_reads_all [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c)
    (hc : c.fin = .returned) (a : Nat → Bool) :
    reads ((modeBy f c).trace a).1 = c.nreads := by
  rw [modeBy_eq]; exact readAllThen_reads_all _ h hc a

/-- A source that never returns, such as an endless one cut by its limit,
makes every group method read for ever and yield no group. -/
theorem groupBy_diverges [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c)
    (hc : c.fin = .diverged) (a : Nat → Bool) :
    yields ((groupBy f c).trace a).1 = [] ∧ ((groupBy f c).trace a).2 = .diverged := by
  rw [groupBy_eq]; exact readAllThen_diverges _ h hc a

theorem mapToGroups_diverges [DecidableEq κ] (f : α → κ × ε) {c : Proc α} (h : Wf c)
    (hc : c.fin = .diverged) (a : Nat → Bool) :
    yields ((mapToGroups f c).trace a).1 = [] ∧ ((mapToGroups f c).trace a).2 = .diverged := by
  rw [mapToGroups_eq]; exact readAllThen_diverges _ h hc a

theorem countBy_diverges [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c)
    (hc : c.fin = .diverged) (a : Nat → Bool) :
    yields ((countBy f c).trace a).1 = [] ∧ ((countBy f c).trace a).2 = .diverged := by
  rw [countBy_eq]; exact readAllThen_diverges _ h hc a

theorem modeBy_diverges [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c)
    (hc : c.fin = .diverged) (a : Nat → Bool) :
    yields ((modeBy f c).trace a).1 = [] ∧ ((modeBy f c).trace a).2 = .diverged := by
  rw [modeBy_eq]; exact readAllThen_diverges _ h hc a

theorem fin_groupBy [DecidableEq κ] (f : α → κ) (c : Proc α) : (groupBy f c).fin = c.fin := by
  rw [groupBy_eq, fin_readAllThen]

/-- Building a group method reads nothing: the loop is in the sequence it
returns, as `chainCall_reads` says of the lazy methods. -/
theorem groupBy_call_reads [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (Call.ret (groupBy f c)).reads = 0 := rfl

/-! ## Values -/

theorem out_groupBy_of_ne [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (groupBy f c).out =
      if c.fin = .returned then groupsOf (fun v => (f v, v)) c.out else [] := by
  rw [groupBy_eq, out_readAllThen_of_ne]

theorem out_groupBy [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    (groupBy f c).out = groupsOf (fun v => (f v, v)) c.out := by
  simp [out_groupBy_of_ne, hc]

theorem out_mapToGroups [DecidableEq κ] (f : α → κ × ε) (c : Proc α) (hc : c.fin = .returned) :
    (mapToGroups f c).out = groupsOf f c.out := by
  rw [mapToGroups_eq, out_readAllThen _ _ hc]

theorem out_countBy [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    (countBy f c).out =
      (groupsOf (fun v => (f v, ())) c.out).map (fun g => (g.1, g.2.length)) := by
  rw [countBy_eq, out_readAllThen _ _ hc]

theorem out_modeBy [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    (modeBy f c).out = modeKeys (groupsOf (fun v => (f v, ())) c.out) := by
  rw [modeBy_eq, out_readAllThen _ _ hc]

/-- `GroupBy` yields the keys of the source as they first came, once each. -/
theorem groupBy_keys [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    (groupBy f c).out.map (·.1) = dedupGo id [] (c.out.map f) := by
  rw [out_groupBy f c hc, groupsOf_keys]

theorem groupBy_keys_nodup [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    ((groupBy f c).out.map (·.1)).Nodup := by
  rw [out_groupBy f c hc]; exact groupsOf_keys_nodup _ _

/-- A group has the values with its key, in the order of the source. -/
theorem groupBy_group [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned)
    {k : κ} {g : List α} (h : (k, g) ∈ (groupBy f c).out) :
    g = c.out.filter (fun v => f v = k) := by
  rw [out_groupBy f c hc] at h
  have := groupsOf_group _ _ h
  simpa using this

/-- Every value is in the group of its key: no value is lost. -/
theorem groupBy_mem [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned)
    {v : α} (hv : v ∈ c.out) : f v ∈ (groupBy f c).out.map (·.1) := by
  rw [out_groupBy f c hc]; exact groupsOf_mem _ _ hv

/-- The groups together are the values of the source, as a permutation: so
`FlatMap` of the identity over them has what the source had, and not
necessarily in its order (`groupBy_flatten_not_id`). -/
theorem groupBy_perm [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    ((groupBy f c).out.flatMap (·.2)).Perm c.out := by
  rw [out_groupBy f c hc]
  simpa using groupsOf_perm (fun v => (f v, v)) c.out

theorem groupBy_nonempty [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned)
    {k : κ} {g : List α} (h : (k, g) ∈ (groupBy f c).out) : g ≠ [] := by
  rw [out_groupBy f c hc] at h
  exact groupsOf_ne_nil _ _ h

theorem mapToGroups_keys [DecidableEq κ] (f : α → κ × ε) (c : Proc α) (hc : c.fin = .returned) :
    (mapToGroups f c).out.map (·.1) = dedupGo id [] (c.out.map (fun v => (f v).1)) := by
  rw [out_mapToGroups f c hc, groupsOf_keys]

theorem mapToGroups_group [DecidableEq κ] (f : α → κ × ε) (c : Proc α) (hc : c.fin = .returned)
    {k : κ} {g : List ε} (h : (k, g) ∈ (mapToGroups f c).out) :
    g = (c.out.filter (fun v => (f v).1 = k)).map (fun v => (f v).2) := by
  rw [out_mapToGroups f c hc] at h
  exact groupsOf_group _ _ h

theorem mapToGroups_perm [DecidableEq κ] (f : α → κ × ε) (c : Proc α) (hc : c.fin = .returned) :
    ((mapToGroups f c).out.flatMap (·.2)).Perm (c.out.map (fun v => (f v).2)) := by
  rw [out_mapToGroups f c hc]; exact groupsOf_perm _ _

/-- `CountBy` yields each key of `GroupBy`, in its order, with the length of
its group. -/
theorem countBy_counts [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    (countBy f c).out = (dedupGo id [] (c.out.map f)).map
      (fun k => (k, (c.out.filter (fun v => f v = k)).length)) := by
  rw [out_countBy f c hc, groupsOf_eq]
  simp [List.map_map, Function.comp_def]

/-- The counts add up to the number of values. -/
theorem countBy_sum [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    ((countBy f c).out.map (·.2)).sum = c.out.length := by
  rw [out_countBy f c hc, List.map_map]
  have := groupsOf_sum_length (fun v => (f v, ())) c.out
  simpa [Function.comp_def] using this

theorem countBy_keys [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    (countBy f c).out.map (·.1) = dedupGo id [] (c.out.map f) := by
  rw [countBy_counts f c hc]
  simp [List.map_map, Function.comp_def]

/-- `ModeBy` yields a key if and only if it is a key of the source and no key
comes more often: the counts of the keys are the lengths of their groups. -/
theorem modeBy_mem_iff [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) (k : κ) :
    k ∈ (modeBy f c).out ↔
      (∃ v ∈ c.out, f v = k) ∧
        ∀ v ∈ c.out, (c.out.filter (fun w => f w = f v)).length ≤
          (c.out.filter (fun w => f w = k)).length := by
  rw [out_modeBy f c hc, mem_modeKeys]
  constructor
  · rintro ⟨g, hg, rfl, hall⟩
    rw [groupsOf_eq] at hg
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hg
    have hk'm : k' ∈ c.out.map f := (dedupGo_sublist id [] _).subset hk'
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hk'm
    refine ⟨⟨v0, hv0, rfl⟩, fun v hv => ?_⟩
    have hv' : (f v, (c.out.filter (fun w => f w = f v)).map (fun _ => ())) ∈
        groupsOf (fun v => (f v, ())) c.out := by
      rw [groupsOf_eq]
      refine List.mem_map.2 ⟨f v, ?_, rfl⟩
      rcases dedupGo_covers id [] (c.out.map f) _ (List.mem_map.2 ⟨v, hv, rfl⟩) with h | ⟨w, hw, hwe⟩
      · simp at h
      · have : w = f v := hwe
        exact this ▸ hw
    have := hall _ hv'
    simpa using this
  · rintro ⟨⟨v0, hv0, rfl⟩, hall⟩
    have hmem : f v0 ∈ dedupGo id [] (c.out.map f) := by
      rcases dedupGo_covers id [] (c.out.map f) _ (List.mem_map.2 ⟨v0, hv0, rfl⟩) with h | ⟨w, hw, hwe⟩
      · simp at h
      · have : w = f v0 := hwe
        exact this ▸ hw
    refine ⟨(f v0, (c.out.filter (fun w => f w = f v0)).map (fun _ => ())), ?_, rfl, ?_⟩
    · rw [groupsOf_eq]
      exact List.mem_map.2 ⟨f v0, hmem, by simp⟩
    · intro h hh
      rw [groupsOf_eq] at hh
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hh
      have hk'm : k' ∈ c.out.map f := (dedupGo_sublist id [] _).subset hk'
      obtain ⟨v1, hv1, rfl⟩ := List.mem_map.1 hk'm
      simpa using hall v1 hv1

/-- Nothing for an empty source, as Laravel's `mode` returns null: and no
mode of a source with a value is empty. -/
theorem modeBy_empty [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned)
    (h : c.out = []) : (modeBy f c).out = [] := by
  rw [out_modeBy f c hc, h]; rfl

theorem modeBy_ne_nil [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned)
    (h : c.out ≠ []) : (modeBy f c).out ≠ [] := by
  rw [out_modeBy f c hc]
  apply modeKeys_ne_nil
  intro hnil
  have := groupsOf_sum_length (fun v => (f v, ())) c.out
  rw [hnil] at this
  simp only [List.map_nil, List.sum_nil] at this
  exact h (List.length_eq_zero_iff.1 this.symm)

theorem modeBy_nodup [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    (modeBy f c).out.Nodup := by
  rw [out_modeBy f c hc]
  exact (groupsOf_keys_nodup _ _).sublist (modeKeys_sublist _)

/-- The modes are keys of `CountBy`, in its order. -/
theorem modeBy_sublist_countBy [DecidableEq κ] (f : α → κ) (c : Proc α) (hc : c.fin = .returned) :
    (modeBy f c).out.Sublist ((countBy f c).out.map (·.1)) := by
  rw [out_modeBy f c hc, out_countBy f c hc, List.map_map]
  simpa [Function.comp_def] using modeKeys_sublist (groupsOf (fun v => (f v, ())) c.out)

end Collect
