import Collect.Buffering

/-!
# When the buffering methods that hold values read

`Chunk` yields a chunk when it has read its last value, and reads nothing
ahead. `ChunkWhile` and `ChunkBy` yield a run when they have read the value
that ends it, one ahead. `UniqueBy` and `Multiply` read their source once.
Each is stated for a source that reads once for each value (`Source`), by
writing what the loop does on the list of values, event by event (`chunkEvs`,
`cwEvs`), and counting the reads before the consumer stops.
The methods that read every value first need none of this: they are
`readAllThen`, in `Reads.lean`.
-/

namespace Collect

open Proc

/-! ## When Chunk reads -/

/-- The events of `Chunk` over a source that reads once for each value
and yields it, written on the list of its values: one read for each value,
and the chunk right after the read of its last value. -/
def chunkEvs (t n : Nat) : List α → List α → Outcome → List (Event (List α))
  | buf, [], fin => if fin = .returned then (if buf = [] then [] else [.yield buf true]) else []
  | buf, v :: vs, fin =>
    .read t :: (if (buf ++ [v]).length < n then chunkEvs t n (buf ++ [v]) vs fin
              else .yield (buf ++ [v]) true :: chunkEvs t n [] vs fin)

/-- `Source t c` gives a list of its values, read one by one. -/
theorem Source.evs_eq {c : Proc α} (h : Source t c) :
    c.evs = c.out.flatMap (fun v => [Event.read t, Event.yield v true]) := by
  induction h with
  | done => rfl
  | diverge => rfl
  | step hf _ ih => simp [evs, ih]

theorem Source.evs_chunkLoop {c : Proc α} (h : Source t c) (n : Nat) :
    ∀ buf : List α, (forRange (chunkBody n) chunkAfter c buf).evs = chunkEvs t n buf c.out c.fin := by
  induction h with
  | done => intro buf; simp [chunkEvs, chunkAfter, evs]; split <;> simp [evs]
  | diverge => intro buf; simp [chunkEvs, evs]
  | @step v k hf _ ih =>
    intro buf
    simp only [forRange_read, forRange_emit, hf, out_read, out_emit, fin_read, fin_emit, chunkEvs]
    rw [evs]
    congr 1
    unfold chunkBody
    by_cases hl : (buf ++ [v]).length < n
    · simp only [hl, ↓reduceIte, Ctl.run_cont]; exact ih _
    · simp only [hl, ↓reduceIte, Ctl.run_emit, evs, ite_true, Ctl.run_cont]
      exact congrArg (List.cons (Event.yield (buf ++ [v]) true)) (ih [])


theorem reads_chunkEvs (t n : Nat) (hn : 0 < n) (j : Nat) (l : List α) :
    ∀ (buf : List α) (m : Nat) (fin : Outcome), buf.length < n → m ≤ j →
      reads (cutEvs (stopAt j) m (chunkEvs t n buf l fin)) = min ((j - m + 1) * n - buf.length) l.length := by
  induction l with
  | nil =>
    intro buf m fin hb hm
    simp only [chunkEvs, List.length_nil, Nat.min_zero]
    split
    · split
      · simp [reads, cutEvs]
      · simp only [cutEvs]; split <;> simp [reads]
    · simp [cutEvs, reads]
  | cons v vs ih =>
    intro buf m fin hb hm
    simp only [chunkEvs, cutEvs, reads, List.length_cons]
    by_cases hl : (buf ++ [v]).length < n
    · simp only [hl, ↓reduceIte]
      have := ih (buf ++ [v]) m fin hl hm
      rw [this]
      simp only [List.length_append, List.length_singleton] at hl ⊢
      have h1 : n ≤ (j - m + 1) * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    · simp only [hl, ↓reduceIte, cutEvs]
      have hlen : (buf ++ [v]).length = n := by simp at hl hb ⊢; omega
      by_cases hmj : m = j
      · subst hmj
        simp [stopAt, reads]
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      · have hs : stopAt j m = true := by simp [stopAt, hmj]
        simp only [hs, ↓reduceIte, reads]
        have := ih [] (m + 1) fin (by omega) (by omega)
        rw [this]
        have e1 : j - (m + 1) + 1 = j - m := by omega
        have e2 : (j - m + 1) * n = (j - m) * n + n := Nat.succ_mul _ _
        rw [e1]
        simp only [List.length_nil, Nat.sub_zero]
        simp only [List.length_append, List.length_singleton] at hlen
        omega


/-- `Chunk(n)` reads a chunk's values and yields it at once: a consumer that
stops at the `j`th chunk (counting from 0) has made its source read `(j + 1) *
n` values, or all of them if there are fewer. No read goes ahead of the chunk
that is asked for. -/
theorem Source.chunk_reads {c : Proc α} (hs : Source t c) (hn : 0 < n) (j : Nat) :
    reads ((chunkLoop n c).trace (stopAt j)).1 = min ((j + 1) * n) c.nreads := by
  have h := (chunkLoop_wf n hs.wf).run_eq (stopAt j) 0
  unfold chunkLoop at h
  simp only [trace, chunkLoop, h, hs.evs_chunkLoop n [], hs.nreads_eq]
  have := reads_chunkEvs t n hn j c.out [] 0 c.fin (by simpa using hn) (Nat.zero_le _)
  simpa using this

/-! ## How much the stateful methods read -/

theorem nreads_uniqueBy [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (uniqueBy f c).nreads = c.nreads := by
  unfold uniqueBy
  suffices ∀ seen : List κ,
      (forRange (uniqueByBody f) (fun _ => .done) c seen).nreads = c.nreads from this []
  induction c with
  | done => intro seen; rfl
  | diverge => intro seen; rfl
  | panic => intro seen; rfl
  | read t k ih => intro seen; simpa using ih seen
  | emit v k ih =>
    intro seen
    by_cases h : f v ∈ seen <;> simp [uniqueByBody, h, ih]

/-- `Multiply` reads its source once, however many times it repeats it:
what it reads is `nreads` of the source, or nothing for a count that is not
positive. -/
theorem nreads_multiply (n : Int) (c : Proc α) :
    (multiply n c).nreads = if n ≤ 0 then 0 else c.nreads := by
  unfold multiply
  split
  · rfl
  · unfold multiplyAfter
    suffices ∀ rd : List α, (forRange multiplyBody (fun read =>
        if read = [] then Proc.done else emitAll (List.replicate (n.toNat - 1) read).flatten) c rd).nreads
          = c.nreads from this []
    induction c with
    | done =>
      intro rd
      simp only [forRange_done, nreads_done]
      split <;> simp [nreads_emitAll]
    | diverge => intro rd; rfl
    | panic => intro rd; rfl
    | read t k ih => intro rd; simpa using ih rd
    | emit v k ih => intro rd; simp [multiplyBody, ih]

theorem nreads_chunkLoop (n : Nat) (c : Proc α) : (chunkLoop n c).nreads = c.nreads := by
  unfold chunkLoop
  suffices ∀ buf : List α, (forRange (chunkBody n) chunkAfter c buf).nreads = c.nreads from this []
  induction c with
  | done =>
    intro buf
    simp only [forRange_done, nreads_done, chunkAfter]
    split <;> simp [nreads_emitAll]
  | diverge => intro buf; rfl
  | panic => intro buf; rfl
  | read t k ih => intro buf; simpa using ih buf
  | emit v k ih =>
    intro buf
    rw [forRange_emit]
    by_cases h : (buf ++ [v]).length < n
    · rw [show chunkBody n buf v = Ctl.cont (buf ++ [v]) from by unfold chunkBody; rw [if_pos h]]
      simp only [Ctl.run_cont, nreads_emit]
      exact ih true _
    · rw [show chunkBody n buf v = Ctl.emit (buf ++ [v])
          (fun b => if b then Ctl.cont [] else Ctl.brk) from by unfold chunkBody; rw [if_neg h]]
      simp only [Ctl.run_emit, nreads_emit, ite_true, Ctl.run_cont]
      exact ih true []

theorem cmpInt_le_zero (a b : Int) : cmpInt a b ≤ 0 ↔ a ≤ b := by
  unfold cmpInt
  by_cases h1 : a < b <;> by_cases h2 : a = b <;> simp [h1, h2] <;> omega

theorem stableSort_idem (cmp : α → α → Int)
    (trans : ∀ a b c, cmp a b ≤ 0 → cmp b c ≤ 0 → cmp a c ≤ 0)
    (total : ∀ a b, cmp a b ≤ 0 ∨ cmp b a ≤ 0) (l : List α) :
    stableSort cmp (stableSort cmp l) = stableSort cmp l := by
  have h := stableSort_sorted cmp trans total l
  unfold stableSort at h ⊢
  refine List.mergeSort_of_pairwise ?_
  simpa using h

/-- `SortBy` puts the least key first. -/
theorem sortBy_sorted (f : α → Int) (l : List α) :
    (stableSort (fun a b => cmpInt (f a) (f b)) l).Pairwise (fun a b => f a ≤ f b) := by
  have := stableSort_sorted (fun a b => cmpInt (f a) (f b))
    (by intro a b c h1 h2; rw [cmpInt_le_zero] at *; omega)
    (by intro a b; simp only [cmpInt_le_zero]; omega) l
  simpa [cmpInt_le_zero] using this

/-- `SortByDesc` puts the greatest key first. -/
theorem sortByDesc_sorted (f : α → Int) (l : List α) :
    (stableSort (fun a b => cmpInt (f b) (f a)) l).Pairwise (fun a b => f b ≤ f a) := by
  have := stableSort_sorted (fun a b => cmpInt (f b) (f a))
    (by intro a b c h1 h2; rw [cmpInt_le_zero] at *; omega)
    (by intro a b; simp only [cmpInt_le_zero]; omega) l
  simpa [cmpInt_le_zero] using this

theorem sortByDesc_stable (f : α → Int) (k : Int) (l : List α) :
    (stableSort (fun a b => cmpInt (f b) (f a)) l).filter (fun x => decide (f x = k)) =
      l.filter (fun x => decide (f x = k)) := by
  refine stableSort_stable _ ?_ ?_ _ ?_ l
  · intro a b c h1 h2; rw [cmpInt_le_zero] at *; omega
  · intro a b; simp only [cmpInt_le_zero]; omega
  · intro a b ha hb; simp only [decide_eq_true_eq] at ha hb; rw [cmpInt_le_zero]; omega

/-- `SortKeysBy` and `SortKeysByDesc` are `SortBy` and `SortByDesc` of the
key, as `sort_keys_by.go` and `sort_keys_by_desc.go` write them. -/
theorem sortKeysBy_eq_sortBy (f : κ → Int) (c : Proc (κ × α)) :
    sortKeysBy f c = sortBy (fun p => f p.1) c := rfl

theorem sortKeysByDesc_eq_sortByDesc (f : κ → Int) (c : Proc (κ × α)) :
    sortKeysByDesc f c = sortByDesc (fun p => f p.1) c := rfl

/-! ## When ChunkWhile and ChunkBy read -/

/-- The runs `ChunkWhile` cuts a list into, when `buf` is the run so far. -/
def runsFrom (keep : α → List α → Bool) : List α → List α → List (List α)
  | buf, [] => if buf = [] then [] else [buf]
  | buf, v :: vs =>
    if buf ≠ [] ∧ keep v buf = false then buf :: runsFrom keep [v] vs
    else runsFrom keep (buf ++ [v]) vs

/-- What a `ChunkWhile` loop does on a list of values read one by one: one
read for each value, and a run right after the read of the value that ends it. -/
def cwEvs (t : Nat) (keep : α → List α → Bool) : List α → List α → Outcome → List (Event (List α))
  | buf, [], fin => if fin = .returned then (if buf = [] then [] else [.yield buf true]) else []
  | buf, v :: vs, fin =>
    .read t :: (if buf ≠ [] ∧ keep v buf = false then .yield buf true :: cwEvs t keep [v] vs fin
              else cwEvs t keep (buf ++ [v]) vs fin)

theorem Source.evs_chunkWhile {c : Proc α} (h : Source t c) (keep : α → List α → Bool) :
    ∀ buf : List α, (forRange (chunkWhileBody keep) chunkAfter c buf).evs
      = cwEvs t keep buf c.out c.fin := by
  induction h with
  | done => intro buf; simp [cwEvs, chunkAfter, evs]; split <;> simp [evs]
  | diverge => intro buf; simp [cwEvs, evs]
  | @step v k hf _ ih =>
    intro buf
    simp only [forRange_read, forRange_emit, hf, out_read, out_emit, fin_read, fin_emit, cwEvs]
    rw [evs]
    congr 1
    unfold chunkWhileBody
    by_cases hl : buf ≠ [] ∧ keep v buf = false
    · rw [if_pos hl, if_pos hl]
      simp only [Ctl.run_emit, evs, ite_true, Ctl.run_cont]
      exact congrArg (List.cons (Event.yield buf true)) (ih [v])
    · rw [if_neg hl, if_neg hl]
      simp only [Ctl.run_cont]; exact ih _

theorem runsFrom_head (keep : α → List α → Bool) (l : List α) :
    ∀ buf : List α, buf ≠ [] → ∃ r rs, runsFrom keep buf l = r :: rs ∧ buf.length ≤ r.length := by
  induction l with
  | nil => intro buf hb; exact ⟨buf, [], by simp [runsFrom, hb], Nat.le_refl _⟩
  | cons v vs ih =>
    intro buf hb
    by_cases h : buf ≠ [] ∧ keep v buf = false
    · exact ⟨buf, runsFrom keep [v] vs, by simp [runsFrom, h], Nat.le_refl _⟩
    · obtain ⟨r, rs, hr, hle⟩ := ih (buf ++ [v]) (by simp)
      refine ⟨r, rs, by simp only [runsFrom, if_neg h]; exact hr, ?_⟩
      simp only [List.length_append, List.length_singleton] at hle
      omega

theorem reads_cwEvs (t : Nat) (keep : α → List α → Bool) (j : Nat) (l : List α) :
    ∀ (buf : List α) (m : Nat) (fin : Outcome), m ≤ j →
      reads (cutEvs (stopAt j) m (cwEvs t keep buf l fin)) =
        min ((((runsFrom keep buf l).take (j - m + 1)).map List.length).sum + 1 - buf.length) l.length := by
  induction l with
  | nil =>
    intro buf m fin hm
    simp only [List.length_nil, Nat.min_zero]
    simp only [cwEvs]
    split
    · split
      · simp [reads, cutEvs]
      · simp only [cutEvs]; split <;> simp [reads]
    · simp [cutEvs, reads]
  | cons v vs ih =>
    intro buf m fin hm
    by_cases hc : buf ≠ [] ∧ keep v buf = false
    · have hb : buf ≠ [] := hc.1
      have hbl : 0 < buf.length := List.length_pos_iff.mpr hb
      have e1 : cwEvs t keep buf (v :: vs) fin
          = .read t :: (.yield buf true :: cwEvs t keep [v] vs fin) := by
        rw [cwEvs, if_pos hc]
      have e2 : runsFrom keep buf (v :: vs) = buf :: runsFrom keep [v] vs := by
        rw [runsFrom, if_pos hc]
      rw [e1, e2]
      simp only [cutEvs, reads, List.length_cons]
      by_cases hmj : m = j
      · subst hmj
        simp [stopAt, reads]
      · have hs : stopAt j m = true := by simp [stopAt, hmj]
        simp only [hs, ↓reduceIte, reads]
        rw [ih [v] (m + 1) fin (by omega)]
        have e : j - m + 1 = (j - (m + 1) + 1) + 1 := by omega
        rw [e, List.take_succ_cons]
        simp only [List.map_cons, List.sum_cons, List.length_singleton]
        omega
    · have e1 : cwEvs t keep buf (v :: vs) fin = .read t :: cwEvs t keep (buf ++ [v]) vs fin := by
        rw [cwEvs, if_neg hc]
      have e2 : runsFrom keep buf (v :: vs) = runsFrom keep (buf ++ [v]) vs := by
        rw [runsFrom, if_neg hc]
      rw [e1, e2]
      simp only [cutEvs, reads, List.length_cons]
      rw [ih (buf ++ [v]) m fin hm]
      obtain ⟨r, rs, hr, hle⟩ := runsFrom_head keep vs (buf ++ [v]) (by simp)
      rw [hr]
      have e : (((r :: rs).take (j - m + 1)).map List.length).sum ≥ r.length := by
        rw [List.take_succ_cons]; simp
      simp only [List.length_append, List.length_singleton] at hle ⊢
      omega

theorem yields_cwEvs (keep : α → List α → Bool) (l : List α) :
    ∀ (buf : List α) (fin : Outcome), yields (cwEvs t keep buf l fin) =
      if fin = .returned then runsFrom keep buf l else (runsFrom keep buf l).dropLast := by
  induction l with
  | nil =>
    intro buf fin
    simp only [cwEvs, runsFrom]
    by_cases hf : fin = .returned <;> by_cases hb : buf = [] <;> simp [hf, hb, yields]
  | cons v vs ih =>
    intro buf fin
    by_cases hc : buf ≠ [] ∧ keep v buf = false
    · have e1 : cwEvs t keep buf (v :: vs) fin
          = .read t :: (.yield buf true :: cwEvs t keep [v] vs fin) := by
        rw [cwEvs, if_pos hc]
      have e2 : runsFrom keep buf (v :: vs) = buf :: runsFrom keep [v] vs := by
        rw [runsFrom, if_pos hc]
      obtain ⟨r, rs, hr, _⟩ := runsFrom_head keep vs [v] (by simp)
      rw [e1, e2]
      simp only [yields, ih [v] fin]
      by_cases hf : fin = .returned
      · simp [hf]
      · simp only [hf, ↓reduceIte, hr, List.dropLast_cons_of_ne_nil (by simp : r :: rs ≠ [])]
    · have e1 : cwEvs t keep buf (v :: vs) fin = .read t :: cwEvs t keep (buf ++ [v]) vs fin := by
        rw [cwEvs, if_neg hc]
      have e2 : runsFrom keep buf (v :: vs) = runsFrom keep (buf ++ [v]) vs := by
        rw [runsFrom, if_neg hc]
      rw [e1, e2]
      simp only [yields]
      exact ih _ fin

/-- `ChunkWhile` yields the runs of `runsFrom`: all of them if its source
returns, and without the last, which is cut, if not. -/
theorem Source.out_chunkWhile {c : Proc α} (hs : Source t c) (keep : α → List α → Bool) :
    (chunkWhile keep c).out =
      if c.fin = .returned then runsFrom keep [] c.out else (runsFrom keep [] c.out).dropLast := by
  have h := yields_cwEvs (t := t) keep c.out [] c.fin
  unfold Proc.out at h ⊢
  have e := Source.evs_chunkWhile hs keep []
  unfold chunkWhile
  rw [e]
  exact h

theorem Source.chunkWhile_reads {c : Proc α} (hs : Source t c) (keep : α → List α → Bool) (j : Nat) :
    reads ((chunkWhile keep c).trace (stopAt j)).1 =
      min ((((runsFrom keep [] c.out).take (j + 1)).map List.length).sum + 1) c.nreads := by
  have h := (chunkWhile_wf keep hs.wf).run_eq (stopAt j) 0
  unfold chunkWhile at h
  simp only [trace, chunkWhile, h, hs.evs_chunkWhile keep [], hs.nreads_eq]
  have := reads_cwEvs t keep j c.out [] 0 c.fin (Nat.zero_le _)
  simpa using this

/-- `ChunkBy` is `ChunkWhile` of "the key stays the same". -/
theorem Source.chunkBy_reads [DecidableEq κ] [Inhabited κ] {c : Proc α} (hs : Source t c)
    (f : α → κ) (j : Nat) :
    reads ((chunkBy f c).trace (stopAt j)).1 =
      min ((((runsFrom (keepSameKey f) [] c.out).take (j + 1)).map List.length).sum + 1) c.nreads := by
  rw [chunkBy_eq_chunkWhile]
  exact hs.chunkWhile_reads _ j

end Collect
