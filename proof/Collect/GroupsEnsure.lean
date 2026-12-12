import Collect.GroupsCalls
import Collect.MustCombine

/-!
# `Ensure`, `MustEnsure` and `RandomN`

`Ensure` and `RandomN` are calls that read when they are called: `Ensure` up
to the first value that is not a `U`, `RandomN` every value. `MustEnsure` is
lazy, and panics at the first value that is not a `U`.

A value that is a `U` is `as v = some u`, and one that is not is `as v =
none`. "Up to the first bad value" is `c.out.takeWhile (fun v => (as v).isSome)`:
its length is the number of good values before the first bad one, and it is
shorter than `c.out` if and only if there is a bad value.
-/

namespace Collect

open Proc

variable {α β γ κ ι : Type}

theorem takeWhile_length_of_all {p : α → Bool} {l : List α} (h : ∀ v ∈ l, p v = true) :
    (l.takeWhile p).length = l.length := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    rw [List.takeWhile_cons_of_pos (h v (by simp)), List.length_cons, List.length_cons,
      ih (fun w hw => h w (by simp [hw]))]

/-! ## `Ensure`: what it reads -/

/-- `Ensure` reads each value, and stops at the first that is not a `U`,
which it reads and drops. A source with no bad value is read to its end. -/
theorem ensureLoop_reads {t : Nat} {c : Proc α} (h : Source t c) (as : α → Option β) :
    ∀ buf, (ensureLoop as c buf).reads =
      min ((c.out.takeWhile (fun v => (as v).isSome)).length + 1) c.nreads := by
  induction h with
  | done => intro buf; simp [ensureLoop, Call.reads]
  | diverge => intro buf; simp [ensureLoop, Call.reads]
  | @step v k hf _ ih =>
    intro buf
    cases hv : as v with
    | none => simp [ensureLoop, Call.reads, hv, hf, Call.afterBreak]
    | some u =>
      have := ih (buf ++ [u])
      simp only [ensureLoop, Call.reads, hv, out_read, out_emit, nreads_read, nreads_emit,
        List.takeWhile_cons, Option.isSome_some, ↓reduceIte, List.length_cons, this]
      omega

theorem ensure_reads {t : Nat} {c : Proc α} (h : Source t c) (as : α → Option β) :
    (ensure as c).reads =
      min ((c.out.takeWhile (fun v => (as v).isSome)).length + 1) c.nreads :=
  ensureLoop_reads h as []

/-- With a bad value, `Ensure` has read as far as it and no further: not the
rest of the source. -/
theorem ensure_reads_bad {t : Nat} {c : Proc α} (h : Source t c) (as : α → Option β)
    (hb : (c.out.takeWhile (fun v => (as v).isSome)).length < c.out.length) :
    (ensure as c).reads = (c.out.takeWhile (fun v => (as v).isSome)).length + 1 := by
  rw [ensure_reads h, h.nreads_eq]
  omega

/-- Without one, it has read all of the source. -/
theorem ensure_reads_good {t : Nat} {c : Proc α} (h : Source t c) (as : α → Option β)
    (hg : ∀ v ∈ c.out, (as v).isSome) : (ensure as c).reads = c.nreads := by
  have : (c.out.takeWhile (fun v => (as v).isSome)).length = c.out.length := by
    exact takeWhile_length_of_all (by simpa using hg)
  rw [ensure_reads h, this, h.nreads_eq]
  omega

/-! ## `Ensure`: how it ends -/

theorem ensureLoop_final_err {c : Proc α} (h : Wf c) (as : α → Option β)
    (hb : ∃ v ∈ c.out, as v = none) : ∀ buf, (ensureLoop as c buf).final = .err := by
  induction h with
  | done => simp at hb
  | diverge => simp at hb
  | read _ ih => intro buf; exact ih (by simpa using hb) buf
  | @emit v k hf _ ih =>
    intro buf
    cases hv : as v with
    | none => simp [ensureLoop, hv, hf, Call.afterBreak, Call.final]
    | some u =>
      have hb' : ∃ w ∈ (k true).out, as w = none := by
        obtain ⟨w, hw, hn⟩ := hb
        rw [out_emit, List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [hv] at hn; cases hn
        · exact ⟨w, hw, hn⟩
      simpa [ensureLoop, hv] using ih hb' (buf ++ [u])

theorem ensureLoop_final_returned {c : Proc α} (h : Wf c) (as : α → Option β)
    (hc : c.fin = .returned) (hg : ∀ v ∈ c.out, (as v).isSome) :
    ∀ buf, (ensureLoop as c buf).final = .returned (emitAll (buf ++ c.out.filterMap as)) := by
  induction h with
  | done => intro buf; simp [ensureLoop, Call.final]
  | diverge => simp at hc
  | read _ ih => intro buf; exact ih (by simpa using hc) (by simpa using hg) buf
  | @emit v k hf _ ih =>
    intro buf
    have hv : (as v).isSome := hg v (by simp)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hv
    have := ih (by simpa using hc) (fun w hw => hg w (by simp [hw])) (buf ++ [u])
    simpa [ensureLoop, hu, List.filterMap_cons, List.append_assoc] using this

theorem ensureLoop_final_diverged {c : Proc α} (h : Wf c) (as : α → Option β)
    (hc : c.fin = .diverged) (hg : ∀ v ∈ c.out, (as v).isSome) :
    ∀ buf, (ensureLoop as c buf).final = .diverged := by
  induction h with
  | done => simp at hc
  | diverge => intro buf; rfl
  | read _ ih => intro buf; exact ih (by simpa using hc) (by simpa using hg) buf
  | @emit v k hf _ ih =>
    intro buf
    have hv : (as v).isSome := hg v (by simp)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hv
    have := ih (by simpa using hc) (fun w hw => hg w (by simp [hw])) (buf ++ [u])
    simpa [ensureLoop, hu] using this

/-- A value that is not a `U`, anywhere in what the source yields, makes the
call return the error: whether the source returns or not. -/
theorem ensure_err {c : Proc α} (h : Wf c) (as : α → Option β)
    (hb : ∃ v ∈ c.out, as v = none) : (ensure as c).final = .err :=
  ensureLoop_final_err h as hb []

/-- Every value a `U` and the source returns: the collection of the `U`s, in
order, which reads nothing. -/
theorem ensure_returned {c : Proc α} (h : Wf c) (as : α → Option β)
    (hc : c.fin = .returned) (hg : ∀ v ∈ c.out, (as v).isSome) :
    (ensure as c).final = .returned (emitAll (c.out.filterMap as)) := by
  have := ensureLoop_final_returned h as hc hg []
  simpa only [ensure, List.nil_append] using this

/-- Every value a `U` and the source never returns: the call reads for ever. -/
theorem ensure_diverges {c : Proc α} (h : Wf c) (as : α → Option β)
    (hc : c.fin = .diverged) (hg : ∀ v ∈ c.out, (as v).isSome) :
    (ensure as c).final = .diverged :=
  ensureLoop_final_diverged h as hc hg []

/-- The call returns a collection if and only if the source returns and every
value is a `U`: there is no third way to succeed. -/
theorem ensure_returns_iff {c : Proc α} (h : Wf c) (as : α → Option β) :
    (∃ p, (ensure as c).final = .returned p) ↔
      c.fin = .returned ∧ ∀ v ∈ c.out, (as v).isSome := by
  constructor
  · rintro ⟨p, hp⟩
    by_cases hb : ∃ v ∈ c.out, as v = none
    · rw [ensure_err h as hb] at hp; cases hp
    · have hg : ∀ v ∈ c.out, (as v).isSome := by
        intro v hv
        cases hx : as v with
        | none => exact absurd ⟨v, hv, hx⟩ hb
        | some _ => rfl
      refine ⟨?_, hg⟩
      cases hf : c.fin with
      | returned => rfl
      | diverged => rw [ensure_diverges h as hf hg] at hp; cases hp
      | panicked => exact absurd hf h.fin_ne_panicked
  · rintro ⟨hc, hg⟩
    exact ⟨_, ensure_returned h as hc hg⟩

/-! ### The source that closes

A source that reads once after `yield` returned false is read once more when
`Ensure` meets a bad value, which is the loop's `return`. A source with no
bad value is not stopped, so it is read as it was. -/

theorem ensureLoop_closeWith (as : α → Option β) (t : Nat) {c : Proc α} (h : Wf c) :
    ∀ buf, (ensureLoop as (closeWith t c) buf).final = (ensureLoop as c buf).final ∧
      (ensureLoop as (closeWith t c) buf).events =
        (ensureLoop as c buf).events ++
          (if (c.out.takeWhile (fun v => (as v).isSome)).length < c.out.length
           then [Event.read t] else ([] : List (Event γ))) ∧
      (ensureLoop as (closeWith t c) buf).reads =
        (ensureLoop as c buf).reads +
          (if (c.out.takeWhile (fun v => (as v).isSome)).length < c.out.length then 1 else 0) := by
  induction h with
  | done => intro buf; simp [closeWith, ensureLoop]
  | diverge => intro buf; simp [closeWith, ensureLoop]
  | @read s k _ ih =>
    intro buf
    obtain ⟨h1, h2, h3⟩ := ih buf
    refine ⟨?_, ?_, ?_⟩
    · simpa [closeWith, ensureLoop, Call.final] using h1
    · simp only [closeWith, ensureLoop, Call.events, List.cons_append, out_read]
      exact congrArg (List.cons (Event.read s)) h2
    · simp only [closeWith, ensureLoop, Call.reads, out_read]
      by_cases hb : (k.out.takeWhile (fun v => (as v).isSome)).length < k.out.length
      · simp only [hb, ↓reduceIte] at h3 ⊢; omega
      · simp only [hb, ↓reduceIte] at h3 ⊢; omega
  | @emit v k hf _ ih =>
    intro buf
    cases hv : as v with
    | none =>
      simp [closeWith, ensureLoop, hv, hf, Call.afterBreak, Call.final, Call.events, Call.reads]
    | some u =>
      obtain ⟨h1, h2, h3⟩ := ih (buf ++ [u])
      refine ⟨?_, ?_, ?_⟩
      · simpa [closeWith, ensureLoop, hv] using h1
      · simpa [closeWith, ensureLoop, hv, List.takeWhile_cons] using h2
      · simpa [closeWith, ensureLoop, hv, List.takeWhile_cons] using h3

theorem ensure_closeWith_final (as : α → Option β) (t : Nat) {c : Proc α} (h : Wf c) :
    (ensure as (closeWith t c)).final = (ensure as c).final :=
  (ensureLoop_closeWith (γ := β) as t h []).1

theorem ensure_closeWith_reads (as : α → Option β) (t : Nat) {c : Proc α} (h : Wf c) :
    (ensure as (closeWith t c)).reads = (ensure as c).reads +
      (if (c.out.takeWhile (fun v => (as v).isSome)).length < c.out.length then 1 else 0) :=
  (ensureLoop_closeWith (γ := β) as t h []).2.2

/-! ### The collection it returns -/

/-- What the collection `Ensure` returns does is what `Eager`'s does: it
stops, reads nothing, and yields the `U`s. -/
theorem ensure_collection (l : List β) :
    Wf (emitAll l) ∧ (emitAll l).nreads = 0 ∧ (emitAll l).out = l :=
  eager_collection l

end Collect
