import Collect.TerminalsLoops

/-!
# What each loop that returns early does with a list

The loop on a list, as a function: how many values it went past, which it
called its function with, and what it returned. `consume_wf` turns each of
these into a claim about a call, so what is proved here is the loop's own,
with no source in it.
-/

namespace Collect

open Proc

variable {α β γ σ ρ ρ' κ ν : Type}

/-! ## `First`, `IsEmpty` -/

theorem firstLoop_body (s : Unit) (v : α) :
    (firstLoop : Loop α Unit (Option α)).body s v = (false, .ret (some v)) := rfl

theorem isEmptyLoop_body (s : Unit) (v : α) :
    (isEmptyLoop : Loop α Unit Bool).body s v = (false, .ret false) := rfl

theorem firstWhereLoop_body (log : Bool) (m : α → Bool) (s : Unit) (v : α) :
    (firstWhereLoop log m).body s v = (log, if m v then .ret (some v) else .cont ()) := rfl

theorem firstLoop_go (l : List α) (s : Unit) :
    (firstLoop.go l s).res = (match l with | [] => .inl () | v :: _ => .inr (some v)) ∧
    (firstLoop.go l s).skipped = 0 ∧ (firstLoop.go l s).calls = [] := by
  cases l with
  | nil => simp [Loop.go_nil]
  | cons v vs => simp [Loop.go_cons_ret _ v vs s false (some v) (firstLoop_body s v)]

theorem isEmptyLoop_go (l : List α) (s : Unit) :
    (isEmptyLoop.go l s).res = (match l with | [] => .inl () | _ :: _ => .inr false) ∧
    (isEmptyLoop.go l s).skipped = 0 ∧ (isEmptyLoop.go l s).calls = [] := by
  cases l with
  | nil => simp [Loop.go_nil]
  | cons v vs => simp [Loop.go_cons_ret _ v vs s false false (isEmptyLoop_body s v)]

/-! ## `FirstWhere` and what is built on it -/

/-- `FirstWhere` goes past the values before the first that matches, calls
`match` on each of them and on that one, and returns it. -/
theorem firstWhereLoop_go (log : Bool) (m : α → Bool) (l : List α) :
    ((firstWhereLoop log m).go l ()).skipped = l.findIdx m ∧
    ((firstWhereLoop log m).go l ()).calls = (if log then l.take (l.findIdx m + 1) else []) ∧
    ((firstWhereLoop log m).go l ()).res = (match l.find? m with
      | some x => .inr (some x)
      | none => .inl ()) := by
  induction l with
  | nil => simp [Loop.go_nil]
  | cons v vs ih =>
    by_cases hm : m v = true
    · rw [Loop.go_cons_ret _ v vs () log (some v) (by simp [firstWhereLoop_body, hm])]
      simp [hm, List.findIdx_cons]
    · simp only [Bool.not_eq_true] at hm
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Loop.go_cons_cont _ v vs () () log (by simp [firstWhereLoop_body, hm])]
      simp only [h1, h2, h3, hm, List.findIdx_cons, List.find?_cons, Bool.false_eq_true,
        ↓reduceIte, List.take_succ_cons]
      cases log <;> simp

/-! ## `Search` -/

theorem searchLoop_body (m : α → Bool) (i : Nat) (v : α) :
    (searchLoop m).body i v = (true, if m v then .ret (some i) else .cont (i + 1)) := rfl

/-- `Search` counts the values it goes past, so it returns the index of the
first match, from where it started. -/
theorem searchLoop_go (m : α → Bool) (l : List α) (i : Nat) :
    ((searchLoop m).go l i).skipped = l.findIdx m ∧
    ((searchLoop m).go l i).calls = l.take (l.findIdx m + 1) ∧
    ((searchLoop m).go l i).res = (match l.findIdx? m with
      | some j => .inr (some (i + j))
      | none => .inl (i + l.length)) := by
  induction l generalizing i with
  | nil => simp [Loop.go_nil]
  | cons v vs ih =>
    by_cases hm : m v = true
    · rw [Loop.go_cons_ret _ v vs i true (some i) (by simp [searchLoop_body, hm])]
      simp [hm, List.findIdx_cons, List.findIdx?_cons]
    · simp only [Bool.not_eq_true] at hm
      obtain ⟨h1, h2, h3⟩ := ih (i + 1)
      rw [Loop.go_cons_cont _ v vs i (i + 1) true (by simp [searchLoop_body, hm])]
      simp only [h1, h2, h3, hm, List.findIdx_cons, List.findIdx?_cons, Bool.false_eq_true,
        ↓reduceIte, List.take_succ_cons, List.length_cons]
      refine ⟨trivial, by simp, ?_⟩
      cases List.findIdx? m vs with
      | none => simp; omega
      | some j => simp; omega

/-! ## `After` -/

theorem afterLoop_body (m : α → Bool) (found : Bool) (v : α) :
    (afterLoop m).body found v =
      (if found then (false, .ret (some v)) else (true, .cont (m v))) := rfl

/-- What follows the first value that `match` says yes to. -/
def afterOf (m : α → Bool) (l : List α) : Option α :=
  match l.dropWhile (fun v => !m v) with
  | _ :: x :: _ => some x
  | _ => none

theorem afterLoop_true (m : α → Bool) (vs : List α) :
    ((afterLoop m).go vs true).skipped = 0 ∧ ((afterLoop m).go vs true).calls = [] ∧
    (afterLoop m).valueFrom vs true = vs.head? ∧
    ((afterLoop m).go vs true).res = (match vs with | [] => .inl true | x :: _ => .inr (some x)) := by
  cases vs with
  | nil => simp [Loop.go_nil, Loop.valueFrom, afterLoop]
  | cons x xs =>
    have e := Loop.go_cons_ret (afterLoop m) x xs true false (some x) (by simp [afterLoop_body])
    simp [Loop.valueFrom, e]

/-- `After` calls `match` on the values up to the first match and not on
the one it returns, so it goes past one value more than that. -/
theorem afterLoop_go (m : α → Bool) (l : List α) :
    ((afterLoop m).go l false).skipped = min (l.findIdx m + 1) l.length ∧
    ((afterLoop m).go l false).calls = l.take (l.findIdx m + 1) ∧
    (afterLoop m).valueFrom l false = afterOf m l := by
  induction l with
  | nil => simp [Loop.go_nil, Loop.valueFrom, afterOf, afterLoop]
  | cons v vs ih =>
    by_cases hm : m v = true
    · obtain ⟨h1, h2, h3, h4⟩ := afterLoop_true m vs
      have e := Loop.go_cons_cont (afterLoop m) v vs false true true (by simp [afterLoop_body, hm])
      refine ⟨?_, ?_, ?_⟩
      · rw [e]; simp [h1, hm, List.findIdx_cons]
      · rw [e]; simp [h2, hm, List.findIdx_cons]
      · unfold Loop.valueFrom at h3 ⊢
        rw [e]
        simp only [afterOf, List.dropWhile_cons, hm, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, h4]
        cases vs <;> simp [afterLoop]
    · simp only [Bool.not_eq_true] at hm
      obtain ⟨h1, h2, h3⟩ := ih
      have e := Loop.go_cons_cont (afterLoop m) v vs false false true (by simp [afterLoop_body, hm])
      refine ⟨?_, ?_, ?_⟩
      · rw [e]; simp only [h1, List.findIdx_cons, hm, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]; omega
      · rw [e]; simp [h2, hm, List.findIdx_cons]
      · unfold Loop.valueFrom at h3 ⊢
        rw [e]
        simp only [afterOf, List.dropWhile_cons, hm, Bool.not_false, ↓reduceIte]
        exact h3

/-! ## `Before` -/

theorem beforeLoop_body (m : α → Bool) (prev : Option α) (v : α) :
    (beforeLoop m).body prev v = (true, if m v then .ret prev else .cont (some v)) := rfl

/-- The value before the first that `match` says yes to, or `prev` if that is
the first value. -/
def beforeOf (m : α → Bool) (l : List α) (prev : Option α) : Option α :=
  match l.findIdx? m with
  | none => none
  | some 0 => prev
  | some (i + 1) => l[i]?

/-- `Before` calls `match` on the values up to the first match, and returns
the value before it. -/
theorem beforeLoop_go (m : α → Bool) (l : List α) (prev : Option α) :
    ((beforeLoop m).go l prev).skipped = l.findIdx m ∧
    ((beforeLoop m).go l prev).calls = l.take (l.findIdx m + 1) ∧
    (beforeLoop m).valueFrom l prev = beforeOf m l prev := by
  induction l generalizing prev with
  | nil => simp [Loop.go_nil, Loop.valueFrom, beforeOf, beforeLoop]
  | cons v vs ih =>
    by_cases hm : m v = true
    · have e := Loop.go_cons_ret (beforeLoop m) v vs prev true prev (by simp [beforeLoop_body, hm])
      simp [Loop.valueFrom, hm, List.findIdx_cons, e, beforeOf, List.findIdx?_cons]
    · simp only [Bool.not_eq_true] at hm
      obtain ⟨h1, h2, h3⟩ := ih (some v)
      have e := Loop.go_cons_cont (beforeLoop m) v vs prev (some v) true (by simp [beforeLoop_body, hm])
      refine ⟨?_, ?_, ?_⟩
      · rw [e]; simp [h1, hm, List.findIdx_cons]
      · rw [e]; simp [h2, hm, List.findIdx_cons]
      · unfold Loop.valueFrom at h3 ⊢
        rw [e]
        simp only
        rw [h3]
        unfold beforeOf
        cases hj : vs.findIdx? m with
        | none => simp [List.findIdx?_cons, hm, hj]
        | some j =>
          cases j <;> simp [List.findIdx?_cons, hm, hj]

/-! ## `Has` -/

theorem hasLoop_body [DecidableEq κ] (keys : List κ) (missing : List κ) (p : κ × ν) :
    (hasLoop keys).body missing p =
      (false, if (missing.filter (fun x => decide (x ≠ p.1))).isEmpty then .ret true
        else .cont (missing.filter (fun x => decide (x ≠ p.1)))) := rfl

/-- Every key of `missing` is the key of a pair of `pre`. -/
def Covers [DecidableEq κ] (missing : List κ) (pre : List (κ × ν)) : Prop :=
  ∀ k ∈ missing, k ∈ pre.map Prod.fst

/-- **`Has` goes past the pairs up to the one that completes the keys.** From
a set of keys still missing that is not empty, the loop returns true at the
first pair after which no key is missing, and has gone past the pairs before
it, which did not cover the keys. -/
theorem hasLoop_go [DecidableEq κ] (keys : List κ) (l : List (κ × ν)) (missing : List κ)
    (hne : missing ≠ []) :
    (((hasLoop keys).go l missing).res = .inr true ∧
      Covers missing (l.take (((hasLoop keys).go l missing).skipped + 1)) ∧
      ¬ Covers missing (l.take ((hasLoop keys).go l missing).skipped) ∧ Covers missing l) ∨
    (((hasLoop keys).go l missing).skipped = l.length ∧ ¬ Covers missing l ∧
      ∃ s', ((hasLoop keys).go l missing).res = .inl s') := by
  induction l generalizing missing with
  | nil =>
    right
    refine ⟨by simp [Loop.go_nil], ?_, missing, by simp [Loop.go_nil]⟩
    intro h
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
    simpa using h k hk
  | cons p ps ih =>
    by_cases he : (missing.filter (fun x => decide (x ≠ p.1))).isEmpty = true
    · have e := Loop.go_cons_ret (hasLoop keys) p ps missing false true (by rw [hasLoop_body]; simp only [he, ↓reduceIte])
      left
      have hk : ∀ k ∈ missing, k = p.1 := by
        intro k hk
        by_cases hkp : k = p.1
        · exact hkp
        · have h1 : k ∈ missing.filter (fun x => decide (x ≠ p.1)) :=
            List.mem_filter.mpr ⟨hk, by simpa using hkp⟩
          rw [List.isEmpty_iff.mp he] at h1
          simp at h1
      refine ⟨by rw [e], ?_, ?_, ?_⟩
      · rw [e]; intro k hk'; simp [hk k hk']
      · rw [e]
        intro h
        obtain ⟨k, hk'⟩ := List.exists_mem_of_ne_nil _ hne
        simpa using h k hk'
      · intro k hk'; simp [hk k hk']
    · have e := Loop.go_cons_cont (hasLoop keys) p ps missing
        (missing.filter (fun x => decide (x ≠ p.1))) false (by rw [hasLoop_body]; simp only [he]; rfl)
      have hne' : missing.filter (fun x => decide (x ≠ p.1)) ≠ [] := by
        intro h; rw [h] at he; simp at he
      have cov : ∀ pre : List (κ × ν), Covers missing (p :: pre) ↔
          Covers (missing.filter (fun x => decide (x ≠ p.1))) pre := by
        intro pre
        constructor
        · intro h k hk
          have hk' := List.mem_filter.mp hk
          have := h k hk'.1
          simp only [List.map_cons, List.mem_cons] at this
          rcases this with h1 | h1
          · simp at hk'; exact absurd h1 hk'.2
          · exact h1
        · intro h k hk
          by_cases hkp : k = p.1
          · simp [hkp]
          · simp only [List.map_cons, List.mem_cons]
            right
            exact h k (List.mem_filter.mpr ⟨hk, by simp [hkp]⟩)
      rcases ih _ hne' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
      · left
        rw [e]
        refine ⟨h1, ?_, ?_, (cov ps).mpr h4⟩
        · simp only [List.take_succ_cons]; exact (cov _).mpr h2
        · simp only [List.take_succ_cons]; exact fun h => h3 ((cov _).mp h)
      · right
        rw [e]
        refine ⟨by simp only [List.length_cons, h1], fun h => h2 ((cov ps).mp h), h3⟩

open Classical in
/-- `Has` returns true exactly when every key is a key of a pair. -/
theorem hasLoop_value [DecidableEq κ] (keys : List κ) (l : List (κ × ν)) (hne : keys ≠ []) :
    (hasLoop keys).value l = (if Covers keys l then true else false) := by
  unfold Loop.value
  show (hasLoop keys).valueFrom l keys = _
  unfold Loop.valueFrom
  rcases hasLoop_go keys l keys hne with ⟨h1, _, _, h4⟩ | ⟨_, h2, s', h3⟩
  · rw [h1]; simp [h4]
  · rw [h3]; simp [h2, hasLoop]

/-! ## `MarshalJSONTo` of a collection -/

theorem jsonArrayLoop_body (enc : α → Option String) (acc : List String) (v : α) :
    (jsonArrayLoop enc).body acc v = (false, match enc v with
      | some s => .cont (acc ++ [s])
      | none => .ret .err) := rfl

/-- The array that `MarshalJSONTo` writes, or the error at the first value
that does not marshal. -/
theorem jsonArrayLoop_go (enc : α → Option String) (l : List α) (acc : List String) :
    ((jsonArrayLoop enc).go l acc).skipped = l.findIdx (fun v => (enc v).isNone) ∧
    ((jsonArrayLoop enc).go l acc).calls = [] ∧
    (jsonArrayLoop enc).valueFrom l acc =
      (if l.all (fun v => (enc v).isSome) then
        .doc ("[" ++ ",".intercalate (acc ++ l.filterMap enc) ++ "]") else .err) := by
  induction l generalizing acc with
  | nil => simp [Loop.go_nil, Loop.valueFrom, jsonArrayLoop]
  | cons v vs ih =>
    cases hv : enc v with
    | none =>
      have e := Loop.go_cons_ret (jsonArrayLoop enc) v vs acc false .err (by simp [jsonArrayLoop_body, hv])
      simp [Loop.valueFrom, e, hv, List.findIdx_cons]
    | some s =>
      obtain ⟨h1, h2, h3⟩ := ih (acc ++ [s])
      have e := Loop.go_cons_cont (jsonArrayLoop enc) v vs acc (acc ++ [s]) false
        (by simp [jsonArrayLoop_body, hv])
      refine ⟨?_, ?_, ?_⟩
      · rw [e]; simp [h1, hv, List.findIdx_cons]
      · rw [e]; simp [h2]
      · unfold Loop.valueFrom at h3 ⊢
        rw [e]
        simp only
        rw [h3]
        simp [hv, List.filterMap_cons, List.append_assoc]

/-! ## `MarshalJSONTo` of a keyed collection -/

theorem jsonObjectLoop_body (name : κ → Option String) (enc : ν → Option String)
    (st : List String × List String) (p : κ × ν) :
    (jsonObjectLoop name enc).body st p = (false, match name p.1 with
      | none => .ret .err
      | some n =>
        if n ∈ st.1 then .ret .err
        else match enc p.2 with
          | some s => .cont (st.1 ++ [n], st.2 ++ [n ++ ":" ++ s])
          | none => .ret .err) := rfl

/-- The object that `MarshalJSONTo` writes, as a list function: a pair whose
key is not a name, a name that is written already, or a value that does not
marshal, is the error, and the pairs after it are not looked at. -/
def jsonObjectOf (name : κ → Option String) (enc : ν → Option String) :
    List String → List String → List (κ × ν) → JsonR
  | _, acc, [] => .doc ("{" ++ ",".intercalate acc ++ "}")
  | seen, acc, p :: ps =>
    match name p.1 with
    | none => .err
    | some n =>
      if n ∈ seen then .err
      else match enc p.2 with
        | some s => jsonObjectOf name enc (seen ++ [n]) (acc ++ [n ++ ":" ++ s]) ps
        | none => .err

theorem jsonObjectLoop_value (name : κ → Option String) (enc : ν → Option String)
    (l : List (κ × ν)) (seen acc : List String) :
    (jsonObjectLoop name enc).valueFrom l (seen, acc) = jsonObjectOf name enc seen acc l := by
  induction l generalizing seen acc with
  | nil => simp [Loop.go_nil, Loop.valueFrom, jsonObjectLoop, jsonObjectOf]
  | cons p ps ih =>
    cases hn : name p.1 with
    | none =>
      have e := Loop.go_cons_ret (jsonObjectLoop name enc) p ps (seen, acc) false .err
        (by simp [jsonObjectLoop_body, hn])
      simp [Loop.valueFrom, e, jsonObjectOf, hn]
    | some n =>
      by_cases hd : n ∈ seen
      · have e := Loop.go_cons_ret (jsonObjectLoop name enc) p ps (seen, acc) false .err
          (by simp [jsonObjectLoop_body, hn, hd])
        simp [Loop.valueFrom, e, jsonObjectOf, hn, hd]
      · cases hv : enc p.2 with
        | none =>
          have e := Loop.go_cons_ret (jsonObjectLoop name enc) p ps (seen, acc) false .err
            (by simp [jsonObjectLoop_body, hn, hd, hv])
          simp [Loop.valueFrom, e, jsonObjectOf, hn, hd, hv]
        | some s =>
          have e := Loop.go_cons_cont (jsonObjectLoop name enc) p ps (seen, acc)
            (seen ++ [n], acc ++ [n ++ ":" ++ s]) false (by simp [jsonObjectLoop_body, hn, hd, hv])
          have := ih (seen ++ [n]) (acc ++ [n ++ ":" ++ s])
          unfold Loop.valueFrom at this ⊢
          rw [e]
          simp only
          rw [this]
          simp [jsonObjectOf, hn, hd, hv]

theorem jsonObjectLoop_calls (name : κ → Option String) (enc : ν → Option String)
    (l : List (κ × ν)) (st : List String × List String) :
    ((jsonObjectLoop name enc).go l st).calls = [] := by
  induction l generalizing st with
  | nil => simp [Loop.go_nil]
  | cons p ps ih =>
    cases hn : name p.1 with
    | none =>
      rw [Loop.go_cons_ret (jsonObjectLoop name enc) p ps st false .err
        (by simp [jsonObjectLoop_body, hn])]
      simp
    | some n =>
      by_cases hd : n ∈ st.1
      · rw [Loop.go_cons_ret (jsonObjectLoop name enc) p ps st false .err
          (by simp [jsonObjectLoop_body, hn, hd])]
        simp
      · cases hv : enc p.2 with
        | none =>
          rw [Loop.go_cons_ret (jsonObjectLoop name enc) p ps st false .err
            (by simp [jsonObjectLoop_body, hn, hd, hv])]
          simp
        | some s =>
          rw [Loop.go_cons_cont (jsonObjectLoop name enc) p ps st
            (st.1 ++ [n], st.2 ++ [n ++ ":" ++ s]) false (by simp [jsonObjectLoop_body, hn, hd, hv])]
          simp [ih]

/-! ## The folds: what each list function is -/

theorem foldl_snoc_map (f : α → β) (l : List α) (s : List β) :
    l.foldl (fun parts v => parts ++ [f v]) s = s ++ l.map f := by
  induction l generalizing s with
  | nil => simp
  | cons v vs ih => simp [ih]

theorem foldl_last (l : List α) (s : Option α) :
    l.foldl (fun _ v => some v) s = (match l.getLast? with | none => s | some x => some x) := by
  induction l generalizing s with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih]
    cases hl : vs.getLast? with
    | none => simp [List.getLast?_cons, hl]
    | some x => simp [List.getLast?_cons, hl]

theorem foldl_count (l : List α) (n : Nat) : l.foldl (fun n _ => n + 1) n = n + l.length := by
  induction l generalizing n with
  | nil => simp
  | cons v vs ih => simp [ih]; omega

theorem foldl_sum (f : α → Int) (l : List α) (s : Int) :
    l.foldl (fun s v => s + f v) s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons v vs ih => simp [ih]; omega

theorem foldl_max (f : α → Int) (l : List α) (g : Option Int) :
    l.foldl (maxStep f) g =
      (match g with
        | none => (l.map f).max?
        | some g => some ((l.map f).foldl max g)) := by
  induction l generalizing g with
  | nil => cases g <;> simp
  | cons v vs ih =>
    cases g with
    | none =>
      simp only [List.foldl_cons, ih, List.map_cons, maxStep]
      rfl
    | some g =>
      simp only [List.foldl_cons, ih, List.map_cons, maxStep]
      by_cases hlt : g < f v
      · have : max g (f v) = f v := by rw [Int.max_def]; split <;> omega
        simp [hlt, this]
      · have : max g (f v) = g := by rw [Int.max_def]; split <;> omega
        simp [hlt, this]

theorem foldl_min (f : α → Int) (l : List α) (g : Option Int) :
    l.foldl (minStep f) g =
      (match g with
        | none => (l.map f).min?
        | some g => some ((l.map f).foldl min g)) := by
  induction l generalizing g with
  | nil => cases g <;> simp
  | cons v vs ih =>
    cases g with
    | none =>
      simp only [List.foldl_cons, ih, List.map_cons, minStep]
      rfl
    | some g =>
      simp only [List.foldl_cons, ih, List.map_cons, minStep]
      by_cases hlt : f v < g
      · have : min g (f v) = f v := by rw [Int.min_def]; split <;> omega
        simp [hlt, this]
      · have : min g (f v) = g := by rw [Int.min_def]; split <;> omega
        simp [hlt, this]

/-- A valid draw of `rand.IntN(n)` is below `n`. -/
def ValidDraw (draw : Nat → Nat) : Prop := ∀ n, 0 < n → draw n < n

theorem foldl_random (draw : Nat → Nat) (hd : ValidDraw draw) (l : List α) (p : Option α × Nat)
    (hp : p.1 = none ↔ p.2 = 0) :
    (l.foldl (randomStep draw) p).2 = p.2 + l.length ∧
      ((l.foldl (randomStep draw) p).1 = none ↔ p.1 = none ∧ l = []) ∧
      (∀ x, (l.foldl (randomStep draw) p).1 = some x → x ∈ l ∨ p.1 = some x) := by
  induction l generalizing p with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons]
    by_cases h0 : draw (p.2 + 1) = 0
    · obtain ⟨i1, i2, i3⟩ := ih (some v, p.2 + 1) (by simp)
      simp only [randomStep, h0, ↓reduceIte]
      refine ⟨by simp [i1]; omega, ?_, ?_⟩
      · simp [i2]
      · intro x hx
        rcases i3 x hx with h | h
        · left; exact List.mem_cons_of_mem _ h
        · left; simp at h; simp [h]
    · have hp1 : p.1 = none → False := by
        intro hn
        have h20 := hp.mp hn
        have hlt := hd (p.2 + 1) (by omega)
        rw [h20] at hlt h0
        omega
      obtain ⟨i1, i2, i3⟩ := ih (p.1, p.2 + 1) (by
        constructor
        · intro h; exact absurd h hp1
        · intro h; omega)
      simp only [randomStep, h0, ↓reduceIte]
      refine ⟨by simp [i1]; omega, ?_, ?_⟩
      · constructor
        · intro h; exact absurd (i2.mp h).1 hp1
        · intro h; exact absurd h.1 hp1
      · intro x hx
        rcases i3 x hx with h | h
        · left; exact List.mem_cons_of_mem _ h
        · right; exact h

end Collect
