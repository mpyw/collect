import Collect.Concat
import Collect.Laws

/-!
# Splitting a collection, and cutting it into chunks

`Take(n)` and `Skip(n)` split a collection when `Concat` joins them, and
`Chunk(n)` then flatten gives the collection back. Each law has a
condition, and the theorem that says exactly what it is:

| Law | Holds if and only if |
| --- | --- |
| `c.Take(n).Concat(c.Skip(n))` yields what `c` does | `n` is not negative, or `c` yields nothing |
| `c.Chunk(n)` then flatten yields what `c` does | `n > 0`, and `c` returns or has a count of values that `n` divides |

`Laws.lean` states the first as lists, and these are the same laws about
the processes that Go runs: the reads of both sides, and how each ends.
-/

namespace Collect

open Proc

/-! ## Take and Skip, joined by Concat -/

theorem fin_skip (n : Int) (c : Proc α) : (skip n c).fin = c.fin := by
  unfold skip
  suffices ∀ i : Nat, (forRange (skipBody n) (fun _ => .done) c i).fin = c.fin from this 0
  induction c with
  | done => intro i; rfl
  | diverge => intro i; rfl
  | panic => intro i; rfl
  | read t k ih => intro i; simpa using ih i
  | emit v k ih =>
    intro i
    by_cases h : (i : Int) < n <;> simp [skipBody, h, ih]

/-- `Take` of a source that stops returns once it has `n` values, and ends
as its source does when it has fewer. -/
theorem Wf.fin_takeLoop {c : Proc α} (h : Wf c) (n : Nat) :
    ∀ i, i < n → (forRange (takeBody n) (fun _ => .done) c i).fin =
      if n - i ≤ c.out.length then .returned else c.fin := by
  induction h with
  | done => intro i hi; simp <;> omega
  | diverge => intro i hi; simp <;> omega
  | read _ ih => intro i hi; simpa using ih i hi
  | @emit v k hf _ ih =>
    intro i hi
    by_cases hn : i + 1 = n
    · have : n - i = 1 := by omega
      simp [takeBody, hn, hf, this]
    · have h2 : n - i = (n - (i + 1)) + 1 := by omega
      have e := ih (i + 1) (by omega)
      simp [takeBody, hn, hf, e, h2]

theorem Wf.fin_takeNat {c : Proc α} (h : Wf c) (n : Nat) :
    (takeNat n c).fin = if n ≤ c.out.length then .returned else c.fin := by
  by_cases hn : n = 0
  · simp [takeNat, hn]
  · simp only [takeNat, hn, ↓reduceIte, takeLoop]
    simpa using h.fin_takeLoop n 0 (by omega)

/-- `Take(n)` then `Skip(n)`, joined by `Concat`, yield what the collection
does and end as it does, for every `n` that is not negative and every source
that stops. -/
theorem take_skip_concat (n : Nat) {c : Proc α} (h : Wf c) :
    (concat [takeNat n c, skip n c]).out = c.out ∧
      (concat [takeNat n c, skip n c]).fin = c.fin := by
  have hs : (concat [skip n c]).fin = c.fin := by
    rw [concat_cons, fin_cat, concat_nil, fin_skip]
    by_cases hc : c.fin = .returned <;> simp [hc]
  have ho : (concat [skip n c]).out = (skip n c).out := by
    rw [concat_cons, out_cat, concat_nil]
    simp
  rw [concat_cons, out_cat, fin_cat, ho, hs, out_takeNat, out_skip, h.fin_takeNat]
  by_cases hn : n ≤ c.out.length
  · simp [hn, List.take_append_drop]
  · by_cases hc : c.fin = .returned
    · simp [hn, hc, List.take_append_drop]
    · have : c.out.length ≤ n := by omega
      simp [hn, hc, List.take_of_length_le this]

/-- The exact statement, for every `n` and every source that stops:
`Take(n)` then `Skip(n)`, joined, yield what the collection does if and only
if `n` is not negative or the collection yields nothing. For a negative `n`,
`Take` yields the last `-n` values, or nothing for a source that does not
return, and `Skip` yields all of them. -/
theorem take_skip_concat_iff (n : Int) {c : Proc α} (h : Wf c) :
    (concat [take n c, skip n c]).out = c.out ↔ 0 ≤ n ∨ c.out = [] := by
  by_cases hn : 0 ≤ n
  · have : ¬ n < 0 := by omega
    have e : concat [take n c, skip n c] = concat [takeNat n.toNat c, skip n c] := by
      simp [take, this]
    have e2 : skip n c = skip (n.toNat : Nat) c := by
      congr 1; omega
    rw [e, e2]
    simp only [(take_skip_concat n.toNat h).1, true_iff]
    exact Or.inl hn
  · have hneg : n < 0 := by omega
    have hfin : (take n c).fin = c.fin := by
      simp only [take, hneg, ↓reduceIte, takeLast]
      exact fin_readAllThen _ c
    have hs : (concat [skip n c]).out = (skip n c).out := by
      rw [concat_cons, out_cat, concat_nil]
      simp
    rw [concat_cons, out_cat, hs, hfin, out_skip_neg n hneg c]
    simp only [hn, false_or]
    by_cases hc : c.fin = .returned
    · simp only [hc, ↓reduceIte]
      rw [out_take_neg n hneg c hc]
      constructor
      · intro he
        have hl := congrArg List.length he
        simp only [keepLast, List.length_append, List.length_drop] at hl
        have : c.out.length = 0 := by omega
        exact List.length_eq_zero_iff.mp this
      · intro he
        simp [keepLast, he]
    · simp only [hc, ↓reduceIte, List.append_nil]
      have : (take n c).out = [] := by
        simp only [take, hneg, ↓reduceIte, takeLast]
        rw [out_readAllThen_of_ne]
        simp [hc]
      rw [this]
      constructor
      · intro he; exact he.symm
      · intro he; exact he.symm

/-- `Skip(n)` of `Take(n)` reads `n` values of a source, or all of them if it
has fewer, and `Take(0)` of `Skip(n)` reads none: the two yield the same,
`skip_take`, and read differently. `skip_take_reads` is this for one `n`. -/
theorem skip_take_reads_general (n : Nat) {t : Nat} {c : Proc α} (h : Source t c) :
    (skip n (takeNat n c)).nreads = min n c.nreads ∧ (takeNat 0 (skip n c)).nreads = 0 := by
  refine ⟨?_, ?_⟩
  · rw [nreads_skip, h.nreads_takeNat]
  · simp [takeNat]

/-! ## Chunk, then flatten -/

/-- The whole chunks of a list, joined, are its first `len / n * n` values. -/
theorem flatten_full_chunksOf (n : Nat) (hn : 0 < n) (l : List α) :
    ((chunksOf n l).filter (fun ch => decide (ch.length = n))).flatten =
      l.take (l.length / n * n) := by
  induction hl : l.length using Nat.strongRecOn generalizing l with
  | _ m ih =>
    cases l with
    | nil => simp [chunksOf]
    | cons v vs =>
      subst hl
      rw [chunksOf_cons n hn]
      by_cases h : n ≤ (v :: vs).length
      · have hlen : ((v :: vs).take n).length = n := by simp only [List.length_take]; omega
        simp only [List.filter_cons, hlen, decide_true, ↓reduceIte, List.flatten_cons]
        have hlt : ((v :: vs).drop n).length < (v :: vs).length := by
          simp only [List.length_drop, List.length_cons]; omega
        rw [ih _ hlt _ rfl]
        have hdiv : (v :: vs).length / n = ((v :: vs).length - n) / n + 1 := by
          have := Nat.add_div_right ((v :: vs).length - n) hn
          rwa [Nat.sub_add_cancel h] at this
        have hlen2 : ((v :: vs).drop n).length = (v :: vs).length - n := List.length_drop ..
        rw [hlen2, hdiv, Nat.add_mul, Nat.one_mul, Nat.add_comm _ n, List.take_add]
      · have hlen : ((v :: vs).take n).length ≠ n := by simp only [List.length_take]; omega
        have hlt : (v :: vs).length / n = 0 := Nat.div_eq_of_lt (by omega)
        simp only [List.filter_cons, hlen, decide_false]
        have h2 : (v :: vs).drop n = [] := List.drop_of_length_le (by omega)
        simp only [h2, chunksOf, List.filter_nil, hlt, Nat.zero_mul, List.take_zero]
        simp

/-- What `Chunk(n)` then flatten yields: the collection, when it returns,
and its first `len / n * n` values when it does not, since the chunk that
was cut is lost. -/
theorem chunk_flatten_out (n : Nat) (hn : 0 < n) (c : Proc α) :
    (flatten (chunkLoop n c)).out =
      if c.fin = .returned then c.out else c.out.take (c.out.length / n * n) := by
  rw [out_flatten, out_chunkLoop n hn c]
  split
  · simp [flatten_chunksOf n hn]
  · exact flatten_full_chunksOf n hn _

/-- The exact statement of the law: `Chunk(n)` then flatten yields what the
collection does if and only if `n > 0` and the collection returns or has a
count of values that `n` divides. For `n < 1` there is no chunked collection,
since the call panics. -/
theorem chunk_flatten_iff (n : Int) (c : Proc α) :
    (∃ g, chunk n c = some g ∧ (flatten g).out = c.out) ↔
      0 < n ∧ (c.fin = .returned ∨ c.out.length % n.toNat = 0) := by
  by_cases hn : n < 1
  · have : chunk n c = none := by simp [chunk, hn]
    simp only [this]
    constructor
    · rintro ⟨g, hg, _⟩; exact absurd hg (by simp)
    · rintro ⟨h, _⟩; omega
  · have hpos : 0 < n := by omega
    have hpos' : 0 < n.toNat := by omega
    simp only [chunk, hn, ↓reduceIte, Option.some.injEq, exists_eq_left', hpos, true_and]
    rw [chunk_flatten_out n.toNat hpos' c]
    by_cases hc : c.fin = .returned
    · simp [hc]
    · simp only [hc, ↓reduceIte, false_or]
      have hdm := Nat.div_add_mod' c.out.length n.toNat
      constructor
      · intro he
        have hl := congrArg List.length he
        simp only [List.length_take] at hl
        omega
      · intro he
        have : c.out.length / n.toNat * n.toNat = c.out.length := by omega
        rw [this]
        exact List.take_length

/-- The plain law fails at `Chunk(0)`: there is no chunked collection to
flatten. The strongest true statement is `chunk_flatten_iff`, and this is
its counterexample. -/
theorem chunk_flatten_zero (c : Proc α) : ¬ ∃ g, chunk 0 c = some g ∧ (flatten g).out = c.out := by
  rw [chunk_flatten_iff]
  omega

/-- The same law for a source that does not return fails at a size that
does not divide the count of values: the chunk that was cut is lost. -/
theorem chunk_flatten_cut_witness :
    ¬ ∃ g, chunk 3 (endless 0 id 5) = some g ∧ (flatten g).out = (endless 0 id 5).out := by
  rw [chunk_flatten_iff]
  have h1 : (endless 0 id 5).fin = .diverged := endless_fin_ne 0 id 5
  have h2 : (endless 0 id 5).out.length = 5 := endless_out_length 0 id 5
  rw [h1, h2]
  decide

end Collect
