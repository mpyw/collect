import Collect.Reads

/-!
# What the buffering methods yield

`Buffer.lean` has the loops. The theorems here say, for each, what it yields
as a function of what its source yields, and the laws that follow: `Chunk`
then flatten, `Reverse` twice, `UniqueBy` twice. `BufferReads.lean` says when
each reads. The methods that read every value first are instances of the
theorems of `readAllThen` (`Values.lean`, `Reads.lean`): their values differ,
and their reads do not.
-/

namespace Collect

open Proc

/-! ## uniqueBy -/

/-- The values `UniqueBy` yields, as a list function with the loop's `seen`. -/
def dedupGo [DecidableEq κ] (f : α → κ) (seen : List κ) : List α → List α
  | [] => []
  | v :: vs => if f v ∈ seen then dedupGo f seen vs else v :: dedupGo f (f v :: seen) vs

theorem out_uniqueBy [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (uniqueBy f c).out = dedupGo f [] c.out := by
  unfold uniqueBy
  suffices ∀ seen : List κ, (forRange (uniqueByBody f) (fun _ => .done) c seen).out =
      dedupGo f seen c.out from this []
  induction c with
  | done => intro seen; simp [dedupGo]
  | diverge => intro seen; simp [dedupGo]
  | panic => intro seen; simp [dedupGo]
  | read t k ih => intro seen; simpa using ih seen
  | emit v k ih =>
    intro seen
    by_cases h : f v ∈ seen <;> simp [uniqueByBody, h, dedupGo, ih]

theorem dedupGo_sublist [DecidableEq κ] (f : α → κ) (seen : List κ) (l : List α) :
    (dedupGo f seen l).Sublist l := by
  induction l generalizing seen with
  | nil => simp [dedupGo]
  | cons v vs ih =>
    by_cases h : f v ∈ seen
    · simp only [dedupGo, h, ↓reduceIte]; exact (ih seen).cons _
    · simp only [dedupGo, h, ↓reduceIte]; exact (ih _).cons_cons _

theorem dedupGo_new [DecidableEq κ] (f : α → κ) (seen : List κ) (l : List α) :
    ∀ x ∈ dedupGo f seen l, f x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [dedupGo]
  | cons v vs ih =>
    by_cases h : f v ∈ seen
    · simp only [dedupGo, h, ↓reduceIte]; exact ih seen
    · simp only [dedupGo, h, ↓reduceIte, List.mem_cons]
      intro x hx
      rcases hx with rfl | hx
      · exact h
      · have := ih (f v :: seen) x hx
        simp only [List.mem_cons, not_or] at this
        exact this.2

theorem dedupGo_nodup [DecidableEq κ] (f : α → κ) (seen : List κ) (l : List α) :
    ((dedupGo f seen l).map f).Nodup := by
  induction l generalizing seen with
  | nil => simp [dedupGo]
  | cons v vs ih =>
    by_cases h : f v ∈ seen
    · simp only [dedupGo, h, ↓reduceIte]; exact ih seen
    · simp only [dedupGo, h, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih _⟩
      intro hm
      obtain ⟨x, hx, hfx⟩ := List.mem_map.1 hm
      have := dedupGo_new f (f v :: seen) vs x hx
      simp only [List.mem_cons, not_or] at this
      exact this.1 hfx

/-- Every key that is read is yielded once, or was already seen. -/
theorem dedupGo_covers [DecidableEq κ] (f : α → κ) (seen : List κ) (l : List α) :
    ∀ v ∈ l, f v ∈ seen ∨ ∃ w ∈ dedupGo f seen l, f w = f v := by
  induction l generalizing seen with
  | nil => simp
  | cons u us ih =>
    intro v hv
    by_cases h : f u ∈ seen
    · simp only [dedupGo, h, ↓reduceIte]
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl h
      · exact ih seen v hv
    · simp only [dedupGo, h, ↓reduceIte]
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨v, List.mem_cons_self, rfl⟩
      · rcases ih (f u :: seen) v hv with h1 | ⟨w, hw, hwv⟩
        · rcases List.mem_cons.1 h1 with h2 | h2
          · exact Or.inr ⟨u, List.mem_cons_self, h2.symm⟩
          · exact Or.inl h2
        · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hwv⟩

/-- The first value is kept, and the later ones with its key are dropped. -/
theorem dedupGo_append [DecidableEq κ] (f : α → κ) (t : List κ) (l : List α) :
    ∀ s : List κ, dedupGo f (s ++ t) l = dedupGo f s (l.filter (fun x => decide (f x ∉ t))) := by
  induction l with
  | nil => intro s; simp [dedupGo]
  | cons v vs ih =>
    intro s
    by_cases hs : f v ∈ s
    · by_cases ht : f v ∈ t
      · simp [dedupGo, hs, ht, ih]
      · simp [dedupGo, hs, ht, ih]
    · by_cases ht : f v ∈ t
      · simp [dedupGo, hs, ht, ih]
      · have := ih (f v :: s)
        simp only [List.cons_append] at this
        simp [dedupGo, hs, ht, this]

theorem dedupGo_cons [DecidableEq κ] (f : α → κ) (v : α) (vs : List α) :
    dedupGo f [] (v :: vs) = v :: dedupGo f [] (vs.filter (fun w => f w ≠ f v)) := by
  have := dedupGo_append f [f v] vs []
  simp only [List.nil_append, List.mem_singleton] at this
  simp [dedupGo, this]

theorem dedupGo_of_nodup [DecidableEq κ] (f : α → κ) (l : List α) (seen : List κ)
    (hn : (l.map f).Nodup) (hs : ∀ x ∈ l, f x ∉ seen) : dedupGo f seen l = l := by
  induction l generalizing seen with
  | nil => simp [dedupGo]
  | cons v vs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    have h1 : f v ∉ seen := hs v List.mem_cons_self
    simp only [dedupGo, h1, ↓reduceIte]
    congr 1
    refine ih (f v :: seen) hn.2 ?_
    intro x hx
    simp only [List.mem_cons, not_or]
    refine ⟨?_, hs x (List.mem_cons_of_mem _ hx)⟩
    intro hfx
    exact hn.1 ⟨x, hx, hfx⟩

/-- `UniqueBy` of what `UniqueBy` yielded yields the same. -/
theorem uniqueBy_idem [DecidableEq κ] (f : α → κ) (c : Proc α) :
    (uniqueBy f (uniqueBy f c)).out = (uniqueBy f c).out := by
  rw [out_uniqueBy, out_uniqueBy]
  exact dedupGo_of_nodup f _ [] (dedupGo_nodup f [] c.out) (by simp)

/-! ## chunksOf -/

theorem chunksOf_nil (n : Nat) : chunksOf n ([] : List α) = [] := by simp [chunksOf]

theorem chunksOf_cons (n : Nat) (hn : 0 < n) (v : α) (vs : List α) :
    chunksOf n (v :: vs) = (v :: vs).take n :: chunksOf n ((v :: vs).drop n) := by
  rw [chunksOf]
  simp [Nat.pos_iff_ne_zero.1 hn]

theorem chunksOf_of_length_lt (n : Nat) (l : List α) (h : l.length < n) :
    chunksOf n l = if l = [] then [] else [l] := by
  cases l with
  | nil => simp [chunksOf]
  | cons v vs =>
    have hn : 0 < n := by simp at h; omega
    rw [chunksOf_cons n hn]
    have h1 : (v :: vs).take n = v :: vs := List.take_of_length_le (by omega)
    have h2 : (v :: vs).drop n = [] := List.drop_of_length_le (by omega)
    simp [h1, h2, chunksOf]

/-- A full chunk first: it comes out of `chunksOf` whole. -/
theorem chunksOf_append_full (n : Nat) (hn : 0 < n) (b x : List α) (hb : b.length = n) :
    chunksOf n (b ++ x) = b :: chunksOf n x := by
  cases b with
  | nil => simp at hb; omega
  | cons v vs =>
    rw [List.cons_append, chunksOf_cons n hn]
    have h1 : (v :: (vs ++ x)).take n = v :: vs := by
      have : (v :: vs ++ x).take n = (v :: vs).take n ++ x.take (n - (v :: vs).length) :=
        List.take_append
      simp only [List.length_cons] at hb
      rw [← List.cons_append, this]
      simp [List.take_of_length_le (by simp; omega : (v :: vs).length ≤ n), hb]
    have h2 : (v :: (vs ++ x)).drop n = x := by
      rw [← List.cons_append, List.drop_append]
      simp only [List.length_cons] at hb ⊢
      simp [hb]
    rw [h1, h2]

/-- `Chunk` then flatten is the identity on a list. -/
theorem flatten_chunksOf (n : Nat) (hn : 0 < n) (l : List α) : (chunksOf n l).flatten = l := by
  induction hl : l.length using Nat.strongRecOn generalizing l with
  | _ m ih =>
    cases l with
    | nil => simp [chunksOf]
    | cons v vs =>
      rw [chunksOf_cons n hn]
      simp only [List.flatten_cons]
      have hlt : ((v :: vs).drop n).length < m := by rw [← hl]; simp only [List.length_drop, List.length_cons]; omega
      rw [ih ((v :: vs).drop n).length hlt _ rfl]
      simp

/-- What is left of a list of chunks when only the whole ones count is a
prefix of the list. -/
theorem full_chunksOf_prefix (n : Nat) (hn : 0 < n) (l : List α) :
    (((chunksOf n l).filter (fun ch => decide (ch.length = n))).flatten).IsPrefix l := by
  induction hl : l.length using Nat.strongRecOn generalizing l with
  | _ m ih =>
    cases l with
    | nil => simp [chunksOf]
    | cons v vs =>
      rw [chunksOf_cons n hn]
      by_cases h : n ≤ (v :: vs).length
      · have hlen : ((v :: vs).take n).length = n := by simp only [List.length_take]; omega
        simp only [List.filter_cons, hlen, decide_true, ↓reduceIte, List.flatten_cons]
        have hlt : ((v :: vs).drop n).length < m := by rw [← hl]; simp only [List.length_drop, List.length_cons]; omega
        have := ih ((v :: vs).drop n).length hlt _ rfl
        obtain ⟨t, ht⟩ := this
        refine ⟨t, ?_⟩
        rw [List.append_assoc, ht, List.take_append_drop]
      · have hlen : ((v :: vs).take n).length ≠ n := by simp only [List.length_take]; omega
        simp only [List.filter_cons, hlen, decide_false]
        have h2 : (v :: vs).drop n = [] := List.drop_of_length_le (by omega)
        simp [h2, chunksOf]

/-! ## Chunk -/

theorem out_chunkLoop (n : Nat) (hn : 0 < n) (c : Proc α) :
    (chunkLoop n c).out =
      if c.fin = .returned then chunksOf n c.out
      else (chunksOf n c.out).filter (fun ch => decide (ch.length = n)) := by
  unfold chunkLoop
  suffices ∀ buf : List α, buf.length < n → (forRange (chunkBody n) chunkAfter c buf).out =
      if c.fin = .returned then chunksOf n (buf ++ c.out)
      else (chunksOf n (buf ++ c.out)).filter (fun ch => decide (ch.length = n)) by
    simpa using this [] hn
  induction c with
  | done =>
    intro buf hb
    simp only [forRange_done, fin_done, ↓reduceIte, List.append_nil, out_done]
    unfold chunkAfter
    rw [chunksOf_of_length_lt n buf hb]
    split <;> simp_all
  | diverge =>
    intro buf hb
    simp only [forRange_diverge, fin_diverge, reduceCtorEq, ↓reduceIte, out_diverge, List.append_nil]
    rw [chunksOf_of_length_lt n buf hb]
    split <;> simp_all [List.filter_cons]; omega
  | panic =>
    intro buf hb
    simp only [forRange_panic, fin_panic, reduceCtorEq, ↓reduceIte, out_panic, List.append_nil]
    rw [chunksOf_of_length_lt n buf hb]
    split <;> simp_all [List.filter_cons]; omega
  | read t k ih => intro buf hb; simp only [forRange_read, out_read, fin_read]; exact ih buf hb
  | emit v k ih =>
    intro buf hb
    simp only [forRange_emit, chunkBody]
    by_cases h : (buf ++ [v]).length < n
    · simp only [h, ↓reduceIte, Ctl.run_cont, fin_emit, out_emit]
      have := ih true (buf ++ [v]) h
      simp only [List.append_assoc, List.singleton_append, List.cons_append] at this ⊢
      exact this
    · have hl : (buf ++ [v]).length = n := by simp at h hb ⊢; omega
      simp only [h, ↓reduceIte, Ctl.run_emit, fin_emit, out_emit]
      have := ih true [] (by omega)
      simp only [↓reduceIte, Ctl.run_cont, List.nil_append] at this ⊢
      have hc : chunksOf n (buf ++ v :: (k true).out) = (buf ++ [v]) :: chunksOf n (k true).out := by
        have := chunksOf_append_full n hn (buf ++ [v]) (k true).out hl
        simpa using this
      rw [hc]
      by_cases hf : (k true).fin = .returned
      · simp [hf, this]
      · simp [hf, this, List.filter_cons, hl]

/-! ## flatten -/

theorem out_yieldAll_run (l : List β) (s : σ) (go : σ → Proc β) (stop : Proc β) :
    ((Ctl.yieldAll l s).run go stop).out = l ++ (go s).out := by
  induction l with
  | nil => simp [Ctl.yieldAll]
  | cons u us ih => simp [Ctl.yieldAll, ih]

theorem out_flatten (c : Proc (List α)) : (flatten c).out = c.out.flatten := by
  unfold flatten
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit v k ih => simp [out_yieldAll_run, ih]

/-! ## chunkWhile and chunkBy -/

theorem chunkAfter_out (buf : List α) : (chunkAfter buf).out = if buf = [] then [] else [buf] := by
  unfold chunkAfter; split <;> simp_all

/-- Every run is kept: the runs, joined, are what was read, and when the
source does not return, the runs that were yielded are a prefix of it. -/
theorem out_chunkWhile_flatten (keep : α → List α → Bool) (c : Proc α) :
    ∀ buf : List α,
      ((forRange (chunkWhileBody keep) chunkAfter c buf).out.flatten).IsPrefix (buf ++ c.out) ∧
        (c.fin = .returned →
          (forRange (chunkWhileBody keep) chunkAfter c buf).out.flatten = buf ++ c.out) := by
  induction c with
  | done =>
    intro buf
    simp only [forRange_done, out_done, fin_done, chunkAfter_out, List.append_nil]
    split <;> simp_all
  | diverge => intro buf; simp
  | panic => intro buf; simp
  | read t k ih => intro buf; simpa using ih buf
  | emit v k ih =>
    intro buf
    simp only [forRange_emit, chunkWhileBody, fin_emit, out_emit]
    by_cases h : buf ≠ [] ∧ keep v buf = false
    · rw [if_pos h]
      simp only [Ctl.run_emit, out_emit]
      obtain ⟨h1, h2⟩ := ih true [v]
      simp only [Ctl.run_cont, ↓reduceIte, List.flatten_cons]
      refine ⟨?_, fun hf => ?_⟩
      · obtain ⟨t, ht⟩ := h1
        refine ⟨t, ?_⟩
        rw [List.append_assoc, ht]
        simp
      · simp [h2 hf]
    · rw [if_neg h]
      simp only [Ctl.run_cont]
      obtain ⟨h1, h2⟩ := ih true (buf ++ [v])
      simp only [List.append_assoc, List.singleton_append, List.cons_append] at h1 h2 ⊢
      exact ⟨h1, h2⟩

/-! ## Sorting -/

theorem out_sortFunc (cmp : α → α → Int) (c : Proc α) (hc : c.fin = .returned) :
    (sortFunc cmp c).out = stableSort cmp c.out := out_readAllThen _ c hc

theorem stableSort_perm (cmp : α → α → Int) (l : List α) : (stableSort cmp l).Perm l :=
  List.mergeSort_perm _ _

/-- The sort puts each value before those it is not greater than. -/
theorem stableSort_sorted (cmp : α → α → Int)
    (trans : ∀ a b c, cmp a b ≤ 0 → cmp b c ≤ 0 → cmp a c ≤ 0)
    (total : ∀ a b, cmp a b ≤ 0 ∨ cmp b a ≤ 0) (l : List α) :
    (stableSort cmp l).Pairwise (fun a b => cmp a b ≤ 0) := by
  have := List.pairwise_mergeSort (le := fun a b => decide (cmp a b ≤ 0))
    (by intro a b c h1 h2; simpa using trans a b c (by simpa using h1) (by simpa using h2))
    (by intro a b; simpa using total a b) l
  simpa [stableSort] using this

/-- Stable: the values of a class that no value of is greater than another,
come out in the order they came in. This is what "equal keys keep their
order" says, and the standard library's `SortStableFunc` is held to it by the
differential test. -/
theorem stableSort_stable (cmp : α → α → Int)
    (trans : ∀ a b c, cmp a b ≤ 0 → cmp b c ≤ 0 → cmp a c ≤ 0)
    (total : ∀ a b, cmp a b ≤ 0 ∨ cmp b a ≤ 0) (p : α → Bool)
    (hp : ∀ a b, p a = true → p b = true → cmp a b ≤ 0) (l : List α) :
    (stableSort cmp l).filter p = l.filter p := by
  have hsub : (l.filter p).Sublist (stableSort cmp l) := by
    refine List.sublist_mergeSort (le := fun a b => decide (cmp a b ≤ 0))
      (by intro a b c h1 h2; simpa using trans a b c (by simpa using h1) (by simpa using h2))
      (by intro a b; simpa using total a b) ?_ (List.filter_sublist)
    rw [List.pairwise_iff_forall_sublist]
    intro a b hab
    have ha : a ∈ l.filter p := hab.subset (by simp)
    have hb : b ∈ l.filter p := hab.subset (by simp)
    simp only [List.mem_filter] at ha hb
    simpa using hp a b ha.2 hb.2
  have h1 : ((stableSort cmp l).filter p).length = (l.filter p).length :=
    ((stableSort_perm cmp l).filter p).length_eq
  have h2 : (l.filter p).Sublist ((stableSort cmp l).filter p) := by
    simpa [List.filter_filter] using hsub.filter p
  exact (h2.eq_of_length h1.symm).symm

theorem sortBy_stable (f : α → Int) (k : Int) (l : List α) :
    (stableSort (fun a b => cmpInt (f a) (f b)) l).filter (fun x => decide (f x = k)) =
      l.filter (fun x => decide (f x = k)) := by
  refine stableSort_stable _ ?_ ?_ _ ?_ l
  · intro a b c h1 h2; unfold cmpInt at *; split at h1 <;> split at h2 <;> split <;> simp_all <;> omega
  · intro a b; unfold cmpInt; split <;> split <;> simp_all <;> omega
  · intro a b ha hb; simp only [decide_eq_true_eq] at ha hb; unfold cmpInt; simp [ha, hb]

/-! ## Chunk then flatten -/

theorem chunk_flatten (n : Nat) (hn : 0 < n) (c : Proc α) (hc : c.fin = .returned) :
    (flatten (chunkLoop n c)).out = c.out := by
  rw [out_flatten, out_chunkLoop n hn c]
  simp [hc, flatten_chunksOf n hn]

theorem chunk_flatten_prefix (n : Nat) (hn : 0 < n) (c : Proc α) :
    ((flatten (chunkLoop n c)).out).IsPrefix c.out := by
  rw [out_flatten, out_chunkLoop n hn c]
  split
  · simp [flatten_chunksOf n hn]
  · exact full_chunksOf_prefix n hn _

/-! ## chunkBy -/

def keepSameKey [DecidableEq κ] (f : α → κ) (v : α) (buf : List α) : Bool :=
  match buf.getLast? with
  | some w => decide (f v = f w)
  | none => true

theorem chunkBy_eq_chunkWhile [DecidableEq κ] [Inhabited κ] (f : α → κ) (c : Proc α) :
    chunkBy f c = chunkWhile (keepSameKey f) c := by
  unfold chunkBy chunkWhile
  suffices ∀ (buf : List α) (last : κ), (∀ w, buf.getLast? = some w → last = f w) →
      forRange (chunkByBody f) (fun s => chunkAfter s.1) c (buf, last) =
        forRange (chunkWhileBody (keepSameKey f)) chunkAfter c buf from
    this [] default (by simp)
  induction c with
  | done => intro buf last _; rfl
  | diverge => intro buf last _; rfl
  | panic => intro buf last _; rfl
  | read t k ih => intro buf last hi; simp only [forRange_read, ih buf last hi]
  | emit v k ih =>
    intro buf last hi
    simp only [forRange_emit, chunkByBody, chunkWhileBody]
    by_cases hb : buf = []
    · subst hb
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Ctl.run_cont, List.nil_append]
      exact ih true [v] (f v) (by simp)
    · by_cases hk : f v = last
      · have h1 : keepSameKey f v buf = true := by
          obtain ⟨w, hw⟩ : ∃ w, buf.getLast? = some w := by
            cases h : buf.getLast? with
            | none => simp at h; exact absurd h hb
            | some w => exact ⟨w, rfl⟩
          simp [keepSameKey, hw, hk, hi w hw]
        have h2 : ¬ (f v ≠ last) := by simp [hk]
        have h3 : ¬ (buf ≠ [] ∧ keepSameKey f v buf = false) := by simp [h1]
        rw [if_neg (by simp [h2]), if_neg h3]
        simp only [Ctl.run_cont]
        exact ih true (buf ++ [v]) (f v) (by simp)
      · have h1 : keepSameKey f v buf = false := by
          obtain ⟨w, hw⟩ : ∃ w, buf.getLast? = some w := by
            cases h : buf.getLast? with
            | none => simp at h; exact absurd h hb
            | some w => exact ⟨w, rfl⟩
          simp [keepSameKey, hw, ← hi w hw, hk]
        rw [if_pos ⟨hb, hk⟩, if_pos ⟨hb, h1⟩]
        simp only [Ctl.run_emit]
        congr 1
        funext b
        cases b with
        | false => rfl
        | true => simpa using ih true [v] (f v) (by simp)

/-! ## Reverse -/

theorem out_reverse (c : Proc α) (hc : c.fin = .returned) : (reverse c).out = c.out.reverse :=
  out_readAllThen _ c hc

theorem fin_reverse (c : Proc α) : (reverse c).fin = c.fin := fin_readAllThen _ c

/-- `Reverse` is an involution on a source that returns. -/
theorem reverse_reverse (c : Proc α) (hc : c.fin = .returned) :
    (reverse (reverse c)).out = c.out := by
  rw [out_reverse _ (by rw [fin_reverse, hc]), out_reverse _ hc, List.reverse_reverse]

/-! ## ChunkWhile and ChunkBy: flatten -/

theorem chunkWhile_flatten (keep : α → List α → Bool) (c : Proc α) (hc : c.fin = .returned) :
    (chunkWhile keep c).out.flatten = c.out := by
  simpa [chunkWhile] using (out_chunkWhile_flatten keep c []).2 hc

theorem chunkWhile_flatten_prefix (keep : α → List α → Bool) (c : Proc α) :
    (chunkWhile keep c).out.flatten.IsPrefix c.out := by
  simpa [chunkWhile] using (out_chunkWhile_flatten keep c []).1

theorem chunkBy_flatten [DecidableEq κ] [Inhabited κ] (f : α → κ) (c : Proc α)
    (hc : c.fin = .returned) : (chunkBy f c).out.flatten = c.out := by
  rw [chunkBy_eq_chunkWhile]; exact chunkWhile_flatten _ c hc

/-! ## Pad -/

theorem out_padLoop (size : Nat) (v : α) (c : Proc α) : ∀ i : Nat,
    (forRange padBody (fun n => emitAll (List.replicate (size - n) v)) c i).out =
      c.out ++ (if c.fin = .returned then List.replicate (size - (i + c.out.length)) v else []) := by
  induction c with
  | done => intro i; simp [out_emitAll]
  | diverge => intro i; simp
  | panic => intro i; simp
  | read t k ih => intro i; simp only [forRange_read, out_read, fin_read]; exact ih i
  | emit v' k ih =>
    intro i
    simp only [forRange_emit, padBody, Ctl.run_yieldThen, out_emit, fin_emit, ih _ (i + 1),
      List.length_cons, List.cons_append, ite_true]
    have : i + 1 + (k true).out.length = i + ((k true).out.length + 1) := by omega
    by_cases h : (k true).fin = .returned <;> simp [h, this]

theorem out_pad_nonneg (size : Int) (hs : 0 ≤ size) (v : α) (c : Proc α) :
    (pad size v c).out =
      c.out ++ (if c.fin = .returned then List.replicate (size.toNat - c.out.length) v else []) := by
  have : ¬ size < 0 := by omega
  simp only [pad, this, ↓reduceIte]
  simpa using out_padLoop size.toNat v c 0

theorem out_pad_neg (size : Int) (hs : size < 0) (v : α) (c : Proc α) (hc : c.fin = .returned) :
    (pad size v c).out = padFront size v c.out := by
  simp only [pad, hs, ↓reduceIte]
  exact out_readAllThen _ c hc

/-! ## Multiply -/

theorem out_multiplyLoop (n : Nat) (c : Proc α) : ∀ rd : List α,
    (forRange multiplyBody (multiplyAfter n) c rd).out =
      c.out ++ (if c.fin = .returned then (List.replicate (n - 1) (rd ++ c.out)).flatten else []) := by
  induction c with
  | done =>
    intro rd
    simp only [forRange_done, out_done, fin_done, ↓reduceIte, List.append_nil, multiplyAfter]
    by_cases h : rd = []
    · simp [h]
    · simp [h, out_emitAll]
  | diverge => intro rd; simp
  | panic => intro rd; simp
  | read t k ih => intro rd; simp only [forRange_read, out_read, fin_read]; exact ih rd
  | emit v k ih =>
    intro rd
    simp only [forRange_emit, multiplyBody, Ctl.run_yieldThen, out_emit, fin_emit, ih _ (rd ++ [v]),
      List.cons_append, ite_true]
    by_cases h : (k true).fin = .returned <;> simp [h]

/-- `Multiply` yields its source, and then its source `n - 1` more times from
what it kept: it does not read the source again. -/
theorem out_multiply (n : Int) (c : Proc α) :
    (multiply n c).out = if n ≤ 0 then [] else
      c.out ++ (if c.fin = .returned then (List.replicate (n.toNat - 1) c.out).flatten else []) := by
  unfold multiply
  split
  · rfl
  · simpa using out_multiplyLoop n.toNat c []

/-! ## Slice -/

theorem out_slice_nonneg (offset length : Int) (ho : 0 ≤ offset) (hl : 0 ≤ length) (c : Proc α) :
    (slice offset length c).out = (c.out.drop offset.toNat).take length.toNat := by
  have h : 0 ≤ offset ∧ 0 ≤ length := ⟨ho, hl⟩
  simp only [slice, h, and_self, ↓reduceIte]
  rw [out_take_nonneg _ hl, out_skip]

/-! ## SplitIn and Split -/

theorem flatten_chunksOf_any (n : Nat) (l : List α) : (chunksOf n l).flatten = l := by
  by_cases hn : 0 < n
  · exact flatten_chunksOf n hn l
  · have : n = 0 := by omega
    subst this
    cases l with
    | nil => simp [chunksOf]
    | cons v vs => simp [chunksOf]

theorem out_splitIn (n : Nat) (c : Proc α) (hc : c.fin = .returned) :
    (splitIn n c).out = chunksOf (splitInSize c.out.length n) c.out :=
  out_readAllThen _ c hc

/-- `SplitIn` cuts without losing or repeating a value. -/
theorem splitIn_flatten (n : Nat) (c : Proc α) (hc : c.fin = .returned) :
    (splitIn n c).out.flatten = c.out := by
  rw [out_splitIn n c hc, flatten_chunksOf_any]

theorem splitFrom_flatten (size extra : Nat) (hex : extra ≤ n) :
    ∀ (fuel i : Nat) (rest : List α), fuel = n - i → i ≤ n →
      rest.length = fuel * size + (extra - i) → (splitFrom size extra fuel i rest).flatten = rest := by
  intro fuel
  induction fuel with
  | zero =>
    intro i rest hf hi hl
    simp only [splitFrom, List.flatten_nil]
    have : rest.length = 0 := by omega
    exact (List.length_eq_zero_iff.1 this).symm
  | succ fuel ih =>
    intro i rest hf hi hl
    simp only [splitFrom]
    by_cases hz : size + (if i < extra then 1 else 0) = 0
    · simp only [hz, ↓reduceIte, List.flatten_nil]
      have : rest.length = 0 := by
        split at hz <;> simp_all <;> omega
      exact (List.length_eq_zero_iff.1 this).symm
    · simp only [hz, ↓reduceIte, List.flatten_cons]
      rw [ih (i + 1) _ (by omega) (by omega)]
      · simp
      · have hlen : (rest.drop (size + (if i < extra then 1 else 0))).length =
            rest.length - (size + (if i < extra then 1 else 0)) := List.length_drop ..
        rw [hlen, hl]
        have : (fuel + 1) * size = fuel * size + size := Nat.succ_mul fuel size
        split <;> omega

/-- `Split` cuts without losing or repeating a value, for any number of
groups. -/
theorem split_flatten (n : Nat) (hn : 0 < n) (c : Proc α) (hc : c.fin = .returned) :
    (split n c).out.flatten = c.out := by
  unfold split
  rw [out_readAllThen _ c hc]
  refine splitFrom_flatten _ _ (n := n) ?_ n 0 _ (by omega) (by omega) ?_
  · exact Nat.le_of_lt (Nat.mod_lt _ hn)
  · simp only [Nat.sub_zero]
    exact (Nat.div_add_mod c.out.length n).symm

end Collect
