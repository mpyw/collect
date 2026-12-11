import Collect.Groups

/-!
# What the groups hold

`groupsOf` keeps the groups in a list of `(key, values)` pairs. Four things
are true of it for every source, and are what a user of `GroupBy`,
`CountBy` and `ModeBy` relies on:

* the keys are the keys of the source as they first came, with no repeat;
* each group has the values of its key, in the order of the source;
* the values of the groups together are the values of the source, as a
  permutation, so no value is lost or doubled;
* no group is empty.

`CountBy` is the length of each group, which sum to the length of the
source, and `ModeBy` is the keys of the longest groups.
-/

namespace Collect

open Proc

variable {α β γ ε κ ι : Type}

/-- Induction on a list from its end: what holds of the list before a value
is added, holds after. `groupsOf` adds one value at a time. -/
theorem groups_snoc_induction {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ l v, motive l → motive (l ++ [v])) (l : List α) : motive l := by
  have : ∀ r : List α, motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons x xs ih => simpa using snoc _ x ih
  simpa using this l.reverse

/-! ## The keys: the first of each, in order -/

/-- Keeping the first of each key and adding one more key at the end: the
key is new, or it was there. -/
theorem dedupGo_id_snoc [DecidableEq κ] (ks : List κ) (x : κ) :
    ∀ seen : List κ, dedupGo id seen (ks ++ [x]) =
      dedupGo id seen ks ++ (if x ∈ seen ∨ x ∈ ks then [] else [x]) := by
  induction ks with
  | nil => intro seen; by_cases h : x ∈ seen <;> simp [dedupGo, h]
  | cons k ks ih =>
    intro seen
    by_cases h : k ∈ seen
    · simp only [List.cons_append, dedupGo, id, h, ↓reduceIte, ih seen, List.mem_cons]
      by_cases hx : x ∈ seen
      · simp [hx]
      · have : ¬ x = k := fun e => hx (e ▸ h)
        simp [hx, this]
    · simp only [List.cons_append, dedupGo, id, h, ↓reduceIte, ih (k :: seen), List.mem_cons,
        List.cons_append]
      by_cases hx : x ∈ seen <;> by_cases hk : x = k <;> simp [hx, hk]

/-- A key that was added is in the groups, and the groups have no key twice. -/
theorem groupAdd_keys [DecidableEq κ] (acc : List (κ × List ε)) (k : κ) (e : ε) :
    (groupAdd acc k e).map (·.1) = if k ∈ acc.map (·.1) then acc.map (·.1) else acc.map (·.1) ++ [k] := by
  induction acc with
  | nil => simp [groupAdd]
  | cons g gs ih =>
    by_cases h : g.1 = k
    · simp [groupAdd, h]
    · have h' : ¬ k = g.1 := fun e => h e.symm
      by_cases hk : k ∈ gs.map (·.1) <;> simp [groupAdd, h, h', ih, hk]

theorem groupAdd_perm [DecidableEq κ] (acc : List (κ × List ε)) (k : κ) (e : ε) :
    (groupAdd acc k e).flatMap (·.2) |>.Perm (acc.flatMap (·.2) ++ [e]) := by
  induction acc with
  | nil => simp [groupAdd]
  | cons g gs ih =>
    by_cases h : g.1 = k
    · simp only [groupAdd, h, ↓reduceIte, List.flatMap_cons, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm.symm |>.trans (by simp)
    · simp only [groupAdd, h, ↓reduceIte, List.flatMap_cons, List.append_assoc]
      exact List.Perm.append_left _ ih

/-- The groups have the values of the source, as a permutation: nothing is
lost and nothing is doubled. -/
theorem groupsOf_perm [DecidableEq κ] (add : α → κ × ε) (l : List α) :
    ((groupsOf add l).flatMap (·.2)).Perm (l.map (fun v => (add v).2)) := by
  induction l using groups_snoc_induction with
  | nil => simp [groupsOf]
  | snoc l v ih =>
    rw [groupsOf_snoc, List.map_append]
    exact (groupAdd_perm _ _ _).trans (List.Perm.append_right _ ih)

theorem groupsOf_keys_nodup [DecidableEq κ] (add : α → κ × ε) (l : List α) :
    ((groupsOf add l).map (·.1)).Nodup := by
  induction l using groups_snoc_induction with
  | nil => simp [groupsOf]
  | snoc l v ih =>
    rw [groupsOf_snoc, groupAdd_keys]
    split
    · exact ih
    · rename_i hn
      refine List.nodup_append.2 ⟨ih, by simp, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact fun hab => hn (hab ▸ ha)

/-! ## The closed form -/

/-- A group is added to by position: where the key is in the keys, which have
no repeat, the group there takes the value, and a key that is not there goes
last with a group of its own. -/
theorem groupAdd_map_mem [DecidableEq κ] (G : κ → List ε) (ks : List κ) (k : κ) (e : ε)
    (hn : ks.Nodup) (hk : k ∈ ks) :
    groupAdd (ks.map (fun k' => (k', G k'))) k e =
      ks.map (fun k' => (k', G k' ++ (if k' = k then [e] else []))) := by
  induction ks with
  | nil => simp at hk
  | cons j js ih =>
    simp only [List.nodup_cons] at hn
    by_cases h : j = k
    · subst h
      have : ∀ x ∈ js, ¬ x = j := fun x hx hxj => hn.1 (hxj ▸ hx)
      simp only [List.map_cons, groupAdd, ↓reduceIte]
      congr 1
      exact (List.map_congr_left (fun x hx => by simp [this x hx])).symm
    · have hk' : k ∈ js := by simpa [Ne.symm h] using hk
      simp only [List.map_cons, groupAdd, h, ↓reduceIte, ih hn.2 hk', List.append_nil]

theorem groupAdd_map_not_mem [DecidableEq κ] (G : κ → List ε) (ks : List κ) (k : κ) (e : ε)
    (hk : k ∉ ks) :
    groupAdd (ks.map (fun k' => (k', G k'))) k e = ks.map (fun k' => (k', G k')) ++ [(k, [e])] := by
  induction ks with
  | nil => simp [groupAdd]
  | cons j js ih =>
    have h : ¬ j = k := fun e => hk (e ▸ List.mem_cons_self)
    have hk' : k ∉ js := fun e => hk (List.mem_cons_of_mem _ e)
    simp [groupAdd, h, ih hk']

/-- What `groupsOf` makes, in one line: the keys that come first, in order,
each with the values `add` gave for it, in the order of the source. -/
theorem groupsOf_eq [DecidableEq κ] (add : α → κ × ε) (l : List α) :
    groupsOf add l = (dedupGo id [] (l.map (fun v => (add v).1))).map
      (fun k => (k, (l.filter (fun v => (add v).1 = k)).map (fun v => (add v).2))) := by
  induction l using groups_snoc_induction with
  | nil => simp [groupsOf, dedupGo]
  | snoc l v ih =>
    rw [groupsOf_snoc, ih, List.map_append, List.map_singleton, dedupGo_id_snoc]
    obtain ⟨ks, hks⟩ : ∃ ks, ks = l.map (fun v => (add v).1) := ⟨_, rfl⟩
    rw [← hks]
    by_cases hm : (add v).1 ∈ ks
    · have hmem : (add v).1 ∈ dedupGo id [] ks := by
        rcases dedupGo_covers id [] ks _ hm with h | ⟨w, hw, hwe⟩
        · simp at h
        · have : w = (add v).1 := hwe
          exact this ▸ hw
      have hc : (add v).1 ∈ ([] : List κ) ∨ (add v).1 ∈ ks := Or.inr hm
      simp only [hc, ↓reduceIte, List.append_nil]
      rw [groupAdd_map_mem _ _ _ _ (by simpa using dedupGo_nodup id [] ks) hmem]
      refine List.map_congr_left (fun k hk => ?_)
      simp only [List.filter_append, List.map_append]
      by_cases hkv : (add v).1 = k
      · simp [hkv]
      · have hkv' : ¬ k = (add v).1 := fun e => hkv e.symm
        simp [hkv, hkv']
    · have hnm : (add v).1 ∉ dedupGo id [] ks := fun h =>
        hm ((dedupGo_sublist id [] ks).subset h)
      have hnil : l.filter (fun x => decide ((add x).1 = (add v).1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hdec
        exact hm (by rw [hks]; exact List.mem_map.2 ⟨x, hx, by simpa using hdec⟩)
      have hc : ¬((add v).1 ∈ ([] : List κ) ∨ (add v).1 ∈ ks) := by simp [hm]
      simp only [hc, ↓reduceIte]
      rw [groupAdd_map_not_mem _ _ _ _ hnm, List.map_append]
      congr 1
      · refine List.map_congr_left (fun k hk => ?_)
        have hkm : k ∈ ks := (dedupGo_sublist id [] ks).subset hk
        have hne : ¬ (add v).1 = k := fun e => hm (e ▸ hkm)
        simp [List.filter_append, hne]
      · simp [List.filter_append, hnil]

theorem groupsOf_keys [DecidableEq κ] (add : α → κ × ε) (l : List α) :
    (groupsOf add l).map (·.1) = dedupGo id [] (l.map (fun v => (add v).1)) := by
  simp [groupsOf_eq, List.map_map, Function.comp_def]

/-- Each group has the values of its key, in the order of the source. -/
theorem groupsOf_group [DecidableEq κ] (add : α → κ × ε) (l : List α) {k : κ} {g : List ε}
    (h : (k, g) ∈ groupsOf add l) :
    g = (l.filter (fun v => (add v).1 = k)).map (fun v => (add v).2) := by
  rw [groupsOf_eq] at h
  obtain ⟨k', _, he⟩ := List.mem_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rfl

/-- A key of the source has a group: no key is lost. -/
theorem groupsOf_mem [DecidableEq κ] (add : α → κ × ε) (l : List α) {v : α} (hv : v ∈ l) :
    (add v).1 ∈ (groupsOf add l).map (·.1) := by
  rw [groupsOf_keys]
  rcases dedupGo_covers id [] (l.map (fun v => (add v).1)) _ (List.mem_map.2 ⟨v, hv, rfl⟩) with
    h | ⟨w, hw, hwe⟩
  · simp at h
  · have : w = (add v).1 := hwe
    exact this ▸ hw

/-- No group is empty: a key has a group only because a value gave it. -/
theorem groupsOf_ne_nil [DecidableEq κ] (add : α → κ × ε) (l : List α) {k : κ} {g : List ε}
    (h : (k, g) ∈ groupsOf add l) : g ≠ [] := by
  have hk : k ∈ (groupsOf add l).map (·.1) := List.mem_map.2 ⟨(k, g), h, rfl⟩
  rw [groupsOf_keys] at hk
  have hk' : k ∈ l.map (fun v => (add v).1) := (dedupGo_sublist id [] _).subset hk
  obtain ⟨v, hv, hvk⟩ := List.mem_map.1 hk'
  rw [groupsOf_group add l h]
  intro hnil
  have := List.map_eq_nil_iff.1 hnil
  rw [List.filter_eq_nil_iff] at this
  exact this v hv (by simpa using hvk)

/-- The lengths of the groups add up to the length of the source. -/
theorem groupsOf_sum_length [DecidableEq κ] (add : α → κ × ε) (l : List α) :
    ((groupsOf add l).map (fun g => g.2.length)).sum = l.length := by
  have := (groupsOf_perm add l).length_eq
  simpa [List.length_flatMap] using this

/-- Counting by a key changes nothing about which keys there are and in what
order, and the groups are as long as the groups of the values: what a group
holds does not matter to how many it holds. -/
theorem groupsOf_map_elem [DecidableEq κ] (add : α → κ × ε) (h : ε → ι) (l : List α) :
    groupsOf (fun v => ((add v).1, h (add v).2)) l =
      (groupsOf add l).map (fun g => (g.1, g.2.map h)) := by
  simp [groupsOf_eq, List.map_map, Function.comp_def]

/-! ## `ModeBy`: the longest groups -/

theorem foldl_max_ge (l : List (κ × List ε)) (m : Nat) :
    m ≤ l.foldl (fun m g => max m g.2.length) m := by
  induction l generalizing m with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_ge_mem (l : List (κ × List ε)) (m : Nat) {g : κ × List ε} (hg : g ∈ l) :
    g.2.length ≤ l.foldl (fun m g => max m g.2.length) m := by
  induction l generalizing m with
  | nil => simp at hg
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hg with rfl | hg
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge xs _)
    · exact ih _ hg

theorem foldl_max_cases (l : List (κ × List ε)) (m : Nat) :
    l.foldl (fun m g => max m g.2.length) m = m ∨
      ∃ g ∈ l, g.2.length = l.foldl (fun m g => max m g.2.length) m := by
  induction l generalizing m with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max m x.2.length) with h | ⟨g, hg, hl⟩
    · by_cases hx : x.2.length ≤ m
      · left; rw [h]; exact Nat.max_eq_left hx
      · right
        refine ⟨x, List.mem_cons_self, ?_⟩
        rw [h]; exact (Nat.max_eq_right (by omega)).symm
    · right; exact ⟨g, List.mem_cons_of_mem _ hg, hl⟩

/-- The largest group is at least as long as any group. -/
theorem le_mostOf (acc : List (κ × List ε)) {g : κ × List ε} (hg : g ∈ acc) :
    g.2.length ≤ mostOf acc :=
  foldl_max_ge_mem acc 0 hg

/-- And it is one of the groups, if there are any. -/
theorem mostOf_mem (acc : List (κ × List ε)) (hne : acc ≠ []) :
    ∃ g ∈ acc, g.2.length = mostOf acc := by
  rcases foldl_max_cases acc 0 with h | h
  · cases acc with
    | nil => exact absurd rfl hne
    | cons g gs =>
      refine ⟨g, List.mem_cons_self, ?_⟩
      have := le_mostOf (g :: gs) (List.mem_cons_self : g ∈ g :: gs)
      unfold mostOf at this ⊢
      omega
  · exact h

/-- `ModeBy` yields exactly the keys of the groups as long as the longest: a
key is in it if and only if no group is longer than its. -/
theorem mem_modeKeys [DecidableEq κ] (acc : List (κ × List ε)) (k : κ) :
    k ∈ modeKeys acc ↔
      ∃ g ∈ acc, g.1 = k ∧ ∀ h ∈ acc, h.2.length ≤ g.2.length := by
  unfold modeKeys
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨g, ⟨hg, hl⟩, hk⟩
    exact ⟨g, hg, hk, fun h hh => hl ▸ le_mostOf acc hh⟩
  · rintro ⟨g, hg, hk, hall⟩
    refine ⟨g, ⟨hg, ?_⟩, hk⟩
    obtain ⟨m, hm, hlm⟩ := mostOf_mem acc (List.ne_nil_of_mem hg)
    exact Nat.le_antisymm (le_mostOf acc hg) (hlm ▸ hall m hm)

theorem modeKeys_nil : (modeKeys ([] : List (κ × List ε))) = [] := rfl

/-- Some group is longest, so a collection with a value has a mode. -/
theorem modeKeys_ne_nil (acc : List (κ × List ε)) (hne : acc ≠ []) : modeKeys acc ≠ [] := by
  obtain ⟨g, hg, hl⟩ := mostOf_mem acc hne
  intro h
  have : g.1 ∈ modeKeys acc := by
    unfold modeKeys
    exact List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simpa using hl⟩, rfl⟩
  simp [h] at this

/-- The modes are among the keys, in the order the keys first came: they are
a sublist of the keys of the groups. -/
theorem modeKeys_sublist (acc : List (κ × List ε)) : (modeKeys acc).Sublist (acc.map (·.1)) :=
  (List.filter_sublist).map _

end Collect
