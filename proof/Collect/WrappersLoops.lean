import Collect.WrappersValues

/-!
# `Only`, `DuplicatesBy`, `Nth`, `Sliding` and `ForPage`

The methods whose loop carries a state: the keys still wanted, the keys seen,
a position, a window. Each has a list function that says what its loop yields
(`onlyList`, `dupGoWith`, `everyNth`, `windows`), and the theorems tie the loop
to it. The list function is written for a reader, with no state of a loop in
it where one can be avoided.
-/

namespace Collect

open Proc

variable {α β γ κ ε ρ : Type}

/-! ## `Only` -/

/-- What `Only` yields of a list of pairs when it still wants `w`: a pair whose
key is wanted is yielded, and the key is wanted no more. -/
def onlyList [DecidableEq κ] (w : List κ) : List (κ × α) → List (κ × α)
  | [] => []
  | p :: ps =>
    if p.1 ∈ w then p :: onlyList (w.filter (fun x => x != p.1)) ps else onlyList w ps

theorem onlyList_nil_wanted [DecidableEq κ] (l : List (κ × α)) : onlyList ([] : List κ) l = [] := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [onlyList, ih]

theorem out_onlyLoop [DecidableEq κ] (c : Proc (κ × α)) :
    ∀ w : List κ, (forRange onlyBody (fun _ => .done) c w).out = onlyList w c.out := by
  induction c with
  | done => intro w; simp [onlyList]
  | diverge => intro w; simp [onlyList]
  | panic => intro w; simp [onlyList]
  | read t k ih => intro w; simpa using ih w
  | emit v k ih =>
    intro w
    by_cases h : v.1 ∈ w
    · by_cases hw : w.filter (fun x => x != v.1) = []
      · simp [onlyBody, h, hw, onlyList, onlyList_nil_wanted]
      · simp [onlyBody, h, hw, onlyList, ih]
    · simp [onlyBody, h, onlyList, ih]

theorem out_only [DecidableEq κ] (keys : List κ) (c : Proc (κ × α)) :
    (only keys c).out = onlyList keys c.out := by
  unfold only
  split
  · subst_vars; simp [onlyList_nil_wanted]
  · exact out_onlyLoop c keys

/-- The pairs `Only` yields are the first pair of each key, as `UniqueBy` of
the key keeps them, that have a key of `keys`. -/
theorem onlyList_eq_dedup [DecidableEq κ] (w : List κ) (l : List (κ × α)) :
    ∀ s : List κ, onlyList (w.filter (fun x => !decide (x ∈ s))) l =
      (dedupGo Prod.fst s l).filter (fun p => decide (p.1 ∈ w)) := by
  induction l with
  | nil => intro s; simp [onlyList, dedupGo]
  | cons p ps ih =>
    intro s
    by_cases hs : p.1 ∈ s
    · have h1 : p.1 ∉ w.filter (fun x => !decide (x ∈ s)) := by
        simp [hs]
      simp only [onlyList, h1, ↓reduceIte, dedupGo, hs]
      exact ih s
    · by_cases hw : p.1 ∈ w
      · have h1 : p.1 ∈ w.filter (fun x => !decide (x ∈ s)) := by simp [hw, hs]
        have h2 : (w.filter (fun x => !decide (x ∈ s))).filter (fun x => x != p.1) =
            w.filter (fun x => !decide (x ∈ p.1 :: s)) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro x _
          by_cases a : x = p.1 <;> by_cases b : x ∈ s <;> simp [a, b]
        simp only [onlyList, h1, ↓reduceIte, dedupGo, hs, hw, decide_true, List.filter_cons, h2]
        rw [ih (p.1 :: s)]
      · have h1 : p.1 ∉ w.filter (fun x => !decide (x ∈ s)) := by simp [hw]
        have h2 : w.filter (fun x => !decide (x ∈ p.1 :: s)) =
            w.filter (fun x => !decide (x ∈ s)) := by
          apply List.filter_congr
          intro x hx
          have : x ≠ p.1 := fun h => hw (h ▸ hx)
          simp [this]
        simp only [onlyList, h1, ↓reduceIte, dedupGo, hs, hw, decide_false, List.filter_cons]
        rw [← h2]
        exact ih (p.1 :: s)

theorem only_eq_dedup [DecidableEq κ] (keys : List κ) (c : Proc (κ × α)) :
    (only keys c).out = (dedupGo Prod.fst [] c.out).filter (fun p => decide (p.1 ∈ keys)) := by
  rw [out_only]
  have h := onlyList_eq_dedup keys c.out []
  have e : keys.filter (fun x => !decide (x ∈ ([] : List κ))) = keys :=
    List.filter_eq_self.mpr (by simp)
  rw [e] at h
  exact h

/-- What `Only` reads of a list of pairs: a pair at a time, up to the one that
leaves nothing wanted. -/
def onlyReads [DecidableEq κ] (w : List κ) : List (κ × α) → Nat
  | [] => 0
  | p :: ps =>
    if p.1 ∈ w then
      (if w.filter (fun x => x != p.1) = [] then 1
        else 1 + onlyReads (w.filter (fun x => x != p.1)) ps)
    else 1 + onlyReads w ps

theorem Source.nreads_onlyLoop [DecidableEq κ] {t : Nat} {c : Proc (κ × α)} (h : Source t c) :
    ∀ w : List κ, (forRange onlyBody (fun _ => .done) c w).nreads = onlyReads w c.out := by
  induction h with
  | done => intro w; simp [onlyReads]
  | diverge => intro w; simp [onlyReads]
  | @step v k hf _ ih =>
    intro w
    by_cases hw : v.1 ∈ w
    · by_cases hf2 : w.filter (fun x => x != v.1) = []
      · simp [onlyBody, hw, hf2, onlyReads, hf]
      · simp [onlyBody, hw, hf2, onlyReads, ih]
        omega
    · simp [onlyBody, hw, onlyReads, ih]
      omega

theorem Source.nreads_only [DecidableEq κ] {t : Nat} {c : Proc (κ × α)} (h : Source t c)
    (keys : List κ) (hk : keys ≠ []) : (only keys c).nreads = onlyReads keys c.out := by
  unfold only
  simp only [hk, ↓reduceIte]
  exact h.nreads_onlyLoop keys

/-- No keys: it returns before the first read, whatever the source. -/
theorem only_nil [DecidableEq κ] (c : Proc (κ × α)) :
    (only ([] : List κ) c) = .done := rfl

/-- It reads no pair past the one that completes the keys: given a prefix of
the pairs that has every key, it has read no more of it. -/
theorem onlyReads_le_prefix [DecidableEq κ] (pre : List (κ × α)) :
    ∀ (w : List κ) (post : List (κ × α)), w ≠ [] → (∀ k ∈ w, k ∈ pre.map Prod.fst) →
      onlyReads w (pre ++ post) ≤ pre.length := by
  induction pre with
  | nil =>
    intro w post hw hk
    obtain ⟨k, hk'⟩ := List.exists_mem_of_ne_nil w hw
    simpa using hk k hk'
  | cons p ps ih =>
    intro w post hw hk
    by_cases hp : p.1 ∈ w
    · by_cases hf : w.filter (fun x => x != p.1) = []
      · simp [onlyReads, hp, hf]
      · have := ih (w.filter (fun x => x != p.1)) post hf (by
          intro k hk'
          simp only [List.mem_filter, bne_iff_ne, ne_eq, decide_eq_true_eq] at hk'
          have := hk k hk'.1
          simp only [List.map_cons, List.mem_cons] at this
          rcases this with h | h
          · exact absurd h hk'.2
          · exact h)
        simp [onlyReads, hp, hf]
        omega
    · have := ih w post hw (by
        intro k hk'
        have := hk k hk'
        simp only [List.map_cons, List.mem_cons] at this
        rcases this with h | h
        · exact absurd (h ▸ hk') hp
        · exact h)
      simp [onlyReads, hp]
      omega

/-- A key that no pair has leaves `Only` reading to the end. -/
theorem onlyReads_missing [DecidableEq κ] (l : List (κ × α)) :
    ∀ (w : List κ) (k : κ), k ∈ w → k ∉ l.map Prod.fst → onlyReads w l = l.length := by
  induction l with
  | nil => intro w k _ _; rfl
  | cons p ps ih =>
    intro w k hk hn
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    by_cases hp : p.1 ∈ w
    · have hne : w.filter (fun x => x != p.1) ≠ [] := by
        intro h
        have : k ∈ w.filter (fun x => x != p.1) := by
          simp [hk, hn.1]
        rw [h] at this
        simp at this
      have := ih (w.filter (fun x => x != p.1)) k (by simp [hk, hn.1]) hn.2
      simp [onlyReads, hp, hne, this]
      omega
    · simp [onlyReads, hp, ih w k hk hn.2]
      omega

/-- `Only` keeps the first pair of a key where `WhereInBy` on the key keeps
them all. -/
theorem only_first_pair_only :
    (only [1] (ofList 0 [(1, 7), (1, 8)])).out = [(1, 7)] ∧
      (whereInByKV (fun k _ => k) [1] (ofList 0 [(1, 7), (1, 8)])).out = [(1, 7), (1, 8)] := by
  constructor <;> rfl

/-- And it does not read past the pair that completes the keys, from a source
that never ends. -/
theorem only_ends_on_endless :
    (only [2] (endless 0 (fun i => (i, 0)) 10)).fin = .returned := by rfl

/-- `Except` drops every pair of the keys, and `Only` keeps one of each. -/
theorem except_vs_only :
    (except [1] (ofList 0 [(1, 7), (2, 8), (1, 9)])).out = [(2, 8)] ∧
      (only [1] (ofList 0 [(1, 7), (2, 8), (1, 9)])).out = [(1, 7)] := by
  constructor <;> rfl

/-! ## `DuplicatesBy` -/

/-- What `DuplicatesBy` yields of a list when it has seen the keys `seen`:
`out v` of each value whose `key` was seen, and what it yields of a pair is the
pair's own key with `f`'s. -/
def dupGoWith [DecidableEq κ] (key : α → κ) (out : α → β) (seen : List κ) : List α → List β
  | [] => []
  | v :: vs =>
    if key v ∈ seen then out v :: dupGoWith key out seen vs
    else dupGoWith key out (key v :: seen) vs

theorem out_duplicatesByLoop [DecidableEq κ] (f : α → κ) (c : Proc α) :
    ∀ seen : List κ, (forRange (duplicatesByBody f) (fun _ => .done) c seen).out =
      dupGoWith f f seen c.out := by
  induction c with
  | done => intro seen; simp [dupGoWith]
  | diverge => intro seen; simp [dupGoWith]
  | panic => intro seen; simp [dupGoWith]
  | read t k ih => intro seen; simpa using ih seen
  | emit v k ih =>
    intro seen
    by_cases h : f v ∈ seen <;> simp [duplicatesByBody, h, dupGoWith, ih]

theorem out_duplicatesBy [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (duplicatesBy f c).out = dupGoWith f f [] c.out := out_duplicatesByLoop f c []

theorem out_duplicatesByKV [DecidableEq ε] (f : κ → α → ε) (c : Proc (κ × α)) :
    (duplicatesByKV f c).out =
      dupGoWith (fun p => f p.1 p.2) (fun p => (p.1, f p.1 p.2)) [] c.out := by
  unfold duplicatesByKV
  suffices ∀ seen : List ε, (forRange (duplicatesByBodyKV f) (fun _ => .done) c seen).out =
      dupGoWith (fun p => f p.1 p.2) (fun p => (p.1, f p.1 p.2)) seen c.out from this []
  induction c with
  | done => intro seen; simp [dupGoWith]
  | diverge => intro seen; simp [dupGoWith]
  | panic => intro seen; simp [dupGoWith]
  | read t k ih => intro seen; simpa using ih seen
  | emit v k ih =>
    intro seen
    by_cases h : f v.1 v.2 ∈ seen <;> simp [duplicatesByBodyKV, h, dupGoWith, ih]

theorem nreads_duplicatesBy [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (duplicatesBy f c).nreads = c.nreads := by
  unfold duplicatesBy
  suffices ∀ seen : List κ, (forRange (duplicatesByBody f) (fun _ => .done) c seen).nreads =
      c.nreads from this []
  induction c with
  | done => intro seen; rfl
  | diverge => intro seen; rfl
  | panic => intro seen; rfl
  | read t k ih => intro seen; simpa using ih seen
  | emit v k ih =>
    intro seen
    by_cases h : f v ∈ seen <;> simp [duplicatesByBody, h, ih]

theorem fin_duplicatesBy [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (duplicatesBy f c).fin = c.fin := by
  unfold duplicatesBy
  suffices ∀ seen : List κ, (forRange (duplicatesByBody f) (fun _ => .done) c seen).fin =
      c.fin from this []
  induction c with
  | done => intro seen; rfl
  | diverge => intro seen; rfl
  | panic => intro seen; rfl
  | read t k ih => intro seen; simpa using ih seen
  | emit v k ih =>
    intro seen
    by_cases h : f v ∈ seen <;> simp [duplicatesByBody, h, ih]

theorem nreads_duplicatesByKV [DecidableEq ε] (f : κ → α → ε) (c : Proc (κ × α)) :
    (duplicatesByKV f c).nreads = c.nreads := by
  unfold duplicatesByKV
  suffices ∀ seen : List ε, (forRange (duplicatesByBodyKV f) (fun _ => .done) c seen).nreads =
      c.nreads from this []
  induction c with
  | done => intro seen; rfl
  | diverge => intro seen; rfl
  | panic => intro seen; rfl
  | read t k ih => intro seen; simpa using ih seen
  | emit v k ih =>
    intro seen
    by_cases h : f v.1 v.2 ∈ seen <;> simp [duplicatesByBodyKV, h, ih]

/-- A value that is appended yields its key exactly when an earlier value had
it. -/
theorem dupGoWith_snoc [DecidableEq κ] (key : α → κ) (out : α → β) (v : α) (l : List α) :
    ∀ s : List κ, dupGoWith key out s (l ++ [v]) =
      dupGoWith key out s l ++ (if key v ∈ s ++ l.map key then [out v] else []) := by
  induction l with
  | nil => intro s; by_cases h : key v ∈ s <;> simp [dupGoWith, h]
  | cons u us ih =>
    intro s
    by_cases h : key u ∈ s
    · have e : key v ∈ s ++ (u :: us).map key ↔ key v ∈ s ++ us.map key := by
        simp only [List.map_cons, List.mem_append, List.mem_cons]
        constructor
        · rintro (h1 | h1 | h1)
          · exact Or.inl h1
          · exact Or.inl (h1 ▸ h)
          · exact Or.inr h1
        · rintro (h1 | h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h1)
      show dupGoWith key out s (u :: (us ++ [v])) = _
      rw [dupGoWith, if_pos h, ih s, dupGoWith, if_pos h, List.cons_append]
      simp only [e]
    · have e : key v ∈ (key u :: s) ++ us.map key ↔ key v ∈ s ++ (u :: us).map key := by
        simp only [List.map_cons, List.mem_append, List.mem_cons]
        constructor
        · rintro ((h1 | h1) | h1)
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h1)
        · rintro (h1 | h1 | h1)
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl h1)
          · exact Or.inr h1
      show dupGoWith key out s (u :: (us ++ [v])) = _
      rw [dupGoWith, if_neg h, ih (key u :: s), dupGoWith, if_neg h]
      simp only [e]

theorem dupGoWith_length [DecidableEq κ] (key : α → κ) (out : α → β) (l : List α) :
    ∀ s : List κ, (dupGoWith key out s l).length + (dedupGo key s l).length = l.length := by
  induction l with
  | nil => intro s; simp [dupGoWith, dedupGo]
  | cons v vs ih =>
    intro s
    by_cases h : key v ∈ s
    · have := ih s
      simp [dupGoWith, dedupGo, h]
      omega
    · have := ih (key v :: s)
      simp [dupGoWith, dedupGo, h]
      omega

/-- Each value is either the first of its key, which `UniqueBy` yields, or a
repeat, which `DuplicatesBy` yields: the two yield as many values as there are. -/
theorem duplicatesBy_count [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (duplicatesBy f c).out.length + (uniqueBy f c).out.length = c.out.length := by
  rw [out_duplicatesBy, out_uniqueBy]
  exact dupGoWith_length f f c.out []

theorem dupGoWith_const [DecidableEq κ] (k : κ) (out : α → β) (l : List α) :
    ∀ s : List κ, k ∈ s → dupGoWith (fun _ => k) out s l = l.map out := by
  induction l with
  | nil => intro s _; simp [dupGoWith]
  | cons v vs ih => intro s hs; simp [dupGoWith, hs, ih s hs]

/-- One key for every value: the first is not a repeat and the others are. -/
theorem duplicatesBy_const [DecidableEq κ] (k : κ) (c : Proc α) :
    (duplicatesBy (fun _ => k) c).out = List.replicate (c.out.length - 1) k := by
  rw [out_duplicatesBy]
  cases hl : c.out with
  | nil => simp [dupGoWith]
  | cons v vs =>
    simp [dupGoWith, dupGoWith_const k (fun _ => k) vs [k] (by simp), List.map_const']

/-- All the keys different: nothing is yielded. -/
theorem duplicatesBy_distinct [DecidableEq κ] (f : α → κ) (c : Proc α)
    (hn : (c.out.map f).Nodup) : (duplicatesBy f c).out = [] := by
  have h1 := duplicatesBy_count f c
  have h2 : (uniqueBy f c).out.length = c.out.length := by
    rw [out_uniqueBy]
    have : ∀ (l : List α) (s : List κ), (l.map f).Nodup → (∀ x ∈ l, f x ∉ s) →
        dedupGo f s l = l := by
      intro l
      induction l with
      | nil => intro s _ _; rfl
      | cons v vs ih =>
        intro s hn hs
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
        have hv : f v ∉ s := hs v (by simp)
        simp only [dedupGo, hv, ↓reduceIte]
        rw [ih (f v :: s) hn.2 (by
          intro x hx
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hn.1 ⟨x, hx, h⟩, hs x (by simp [hx])⟩)]
    rw [this c.out [] hn (by simp)]
  rw [out_duplicatesBy] at h1 ⊢
  have : (dupGoWith f f [] c.out).length = 0 := by omega
  exact List.length_eq_zero_iff.mp this

end Collect
