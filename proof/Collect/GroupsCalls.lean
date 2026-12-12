import Collect.GroupsLaws
import Collect.Combine

/-!
# `Shuffle`, `Eager`, `Ensure`, `MustEnsure` and `RandomN`

| Method | Reads | Yields |
| --- | --- | --- |
| `Shuffle` | every value, before the first `yield` (`readAllThen`) | a permutation of them |
| `Eager` | every value, when it is called | what it read, in order, from a source that reads nothing of the original |
| `Ensure` | every value, when it is called, or up to and including the first that is not a `U` | the values as `U`, or an error |
| `MustEnsure` | as it goes, one value for each it yields | the values as `U`, until a value that is not a `U`, where it panics |
| `RandomN(n)` | every value, when it is called | `n` of them, in source order, or an error when there are fewer |

`Eager`, `Ensure` and `RandomN` read when they are called, as `Combine` does,
so they are `Call`s (`Chain.lean`): the reads come before any consumer
exists, and a call can read for ever, panic in the source, or return an
error.

Two things are random in Go, and the model takes both as a parameter:
`Shuffle`'s order, a function `π` of the list that is a permutation of it,
and `RandomN`'s choice, which positions it picks. Every theorem holds for
every such parameter. That Go's `rand` is one of them is a hypothesis, which
`INVARIANTS.md` lists, and the differential test checks what follows from it
(the multiset of the values, and that `RandomN` gives a sublist of `n`).
That a second read of `Shuffle` gives another order is not provable: the
model's `π` is one function.

A value that "is a `U`" is a partial function `as : α → Option β` in the
model, `asType` of `collection.go:230-237`: `some u` when the value is a
`U`, and `none` when it is not. The error that `Ensure` returns, and the
panic of `MustEnsure`, are for a `none`.
-/

namespace Collect

open Proc

variable {α β γ κ ι : Type}

namespace Proc

/-- `Collection.Shuffle`, `shuffle.go:7-17`: `all := c.All()`, `rand.Shuffle`
puts `all` in an order `π all`, and then `for _, v := range all { if
!yield(v) { return } }`. The keyed `Shuffle`, `shuffle.go:21-34`, shuffles
the keys and the values together as one list of pairs, which is `π` over
pairs. -/
def shuffle (π : List α → List α) (c : Proc α) : Proc α := readAllThen π c

/-- What a loop that is `break`-ing out of its source does: the source reads
what it reads after its `yield` returned false, and then goes on as `r`. -/
def mustEnsure (as : α → Option β) : Proc α → Proc β
  | .done => .done
  | .diverge => .diverge
  | .panic => .panic
  | .read t k => .read t (mustEnsure as k)
  | .emit v k =>
    match as v with
    | some u => .emit u (fun b => if b then mustEnsure as (k true) else (k false).afterBreak)
    | none => .panic

end Proc

/-- What a loop that breaks out of its source does when it is a call: the
source reads what it reads after `yield` returned false, as the loop's
`afterBreak`, and then the call ends as `r`. A call of `yield` there is
Go's panic. -/
def Call.afterBreak : Proc α → Call β → Call β
  | .done, r => r
  | .diverge, _ => .diverge
  | .panic, _ => .panic
  | .read t k, r => .read t (Call.afterBreak k r)
  | .emit _ _, _ => .panic

/-- `Collection.Eager`, `eager.go:5-7`: `FromSlice(c.All())`. It reads every
value when it is called, and returns a collection of the slice, which reads
nothing of the original, so its reads are none of the source's: `emitAll`. A
source that does not return makes the call read for ever. The keyed `Eager`,
`eager.go:11-26`, keeps the pairs in two slices. -/
def eager (c : Proc α) : Call α := Call.readAll c [] (fun all => .ret (emitAll all))

/-- The loop of `Collection.Ensure`, `ensure.go:7-17`: `for v := range c.Seq()
{ u, err := asType[T, U](v); if err != nil { return Collection[U]{}, err };
all = append(all, u) }`, and then `FromSlice(all)`. The `return` in the loop
is a break: the source reads what it reads after `yield` returned false. -/
def ensureLoop (as : α → Option β) : Proc α → List β → Call β
  | .done, buf => .ret (emitAll buf)
  | .diverge, _ => .diverge
  | .panic, _ => .panic
  | .read t k, buf => .read t (ensureLoop as k buf)
  | .emit v k, buf =>
    match as v with
    | some u => ensureLoop as (k true) (buf ++ [u])
    | none => Call.afterBreak (k false) .err

/-- `Collection.Ensure`, `ensure.go:7-17`, and the keyed `Ensure`,
`ensure.go:22-35`, which tests the value of each pair. -/
def ensure (as : α → Option β) (c : Proc α) : Call β := ensureLoop as c []

/-- The test of a pair's value, in the keyed forms: the pair keeps its key. -/
def valueAs (as : α → Option β) (p : κ × α) : Option (κ × β) := (as p.2).map (fun u => (p.1, u))

/-- The values that the picked positions of `all` have: `chosen[i] =
all[p]` for each `p` of `picked`, `random_n.go:19-23`. -/
def pickAt (all : List α) (ps : List Nat) : List α := ps.filterMap (fun p => all[p]?)

/-- `Collection.RandomN`, `random_n.go:12-25`: `n = max(n, 0)`, `all :=
c.All()`, an error if `len(all) < n`, and otherwise the values at `picked`,
which is `n` positions of `all`, sorted. The model takes `pick len`, the
sorted positions for a collection of `len` values, as a parameter. -/
def randomN (n : Int) (pick : Nat → List Nat) (c : Proc α) : Call α :=
  Call.readAll c [] (fun all =>
    if all.length < n.toNat then .err else .ret (emitAll (pickAt all (pick all.length))))

/-- What `slices.Sort(rand.Perm(len(all))[:n])` is: `n` positions, each less
than `len`, and no two the same, so strictly increasing. -/
def ValidPick (n len : Nat) (ps : List Nat) : Prop :=
  ps.length = n ∧ ps.Pairwise (· < ·) ∧ ∀ p ∈ ps, p < len

/-- What a `Shuffle` is: an order of the values that has each of them once. -/
def IsShuffle (π : List α → List α) : Prop := ∀ l, (π l).Perm l

/-! ## `Shuffle`: the protocol, the reads, and the values

`Shuffle` is `readAllThen π`, so its protocol and its reads are those of every
method that reads every value first, whatever `π` is. -/

theorem shuffle_wf (π : List α → List α) {c : Proc α} (h : Wf c) : Wf (shuffle π c) :=
  readAllThen_wf π h

theorem shuffle_stops (π : List α → List α) {c : Proc α} (h : Stops c) : Stops (shuffle π c) :=
  (shuffle_wf π h.wf).stops

theorem shuffle_chain_stops (ops : List (Op α)) (π : List α → List α) {c : Proc α} (h : Wf c) :
    Stops (chain ops (shuffle π c)) :=
  chain_stops ops (shuffle_wf π h).stops

theorem tags_shuffle (π : List α → List α) (c : Proc α) : (shuffle π c).tags = c.tags :=
  tags_readAllThen π c

/-- Calling `Shuffle` reads nothing: its loop is in the sequence it returns. -/
theorem shuffle_call_reads (π : List α → List α) (c : Proc α) :
    (Call.ret (shuffle π c)).reads = 0 := rfl

/-- Every value is read before the first is yielded, and a consumer that
stops at the first value saves nothing. -/
theorem shuffle_reads_all (π : List α → List α) {c : Proc α} (h : Wf c)
    (hc : c.fin = .returned) (a : Nat → Bool) :
    reads ((shuffle π c).trace a).1 = c.nreads :=
  readAllThen_reads_all π h hc a

theorem shuffle_diverges (π : List α → List α) {c : Proc α} (h : Wf c)
    (hc : c.fin = .diverged) (a : Nat → Bool) :
    yields ((shuffle π c).trace a).1 = [] ∧ ((shuffle π c).trace a).2 = .diverged :=
  readAllThen_diverges π h hc a

/-- A source that closes when it is stopped is never stopped by `Shuffle`. -/
theorem shuffle_closeWith (π : List α → List α) (t : Nat) (c : Proc α) :
    shuffle π (closeWith t c) = shuffle π c :=
  readAllThen_closeWith π t c

/-- What `Shuffle` yields is a permutation of the source for every shuffle:
the same values, as many of each, in some order. For the keyed form `α` is a
pair, so each key stays with its value. -/
theorem out_shuffle_perm {π : List α → List α} (hπ : IsShuffle π) (c : Proc α)
    (hc : c.fin = .returned) : (shuffle π c).out.Perm c.out := by
  rw [shuffle, out_readAllThen _ _ hc]; exact hπ _

theorem length_out_shuffle {π : List α → List α} (hπ : IsShuffle π) (c : Proc α)
    (hc : c.fin = .returned) : (shuffle π c).out.length = c.out.length :=
  (out_shuffle_perm hπ c hc).length_eq

/-- A consumer that stops at the `j`th value sees the first `j + 1` values
of a permutation of the source: those, and what it did not see, are the
source's values, each as often as the source has it. -/
theorem shuffle_stopAt_perm {π : List α → List α} (hπ : IsShuffle π) {c : Proc α}
    (h : Wf c) (hc : c.fin = .returned) (j : Nat) :
    ∃ rest, (yields ((shuffle π c).trace (stopAt j)).1 ++ rest).Perm c.out := by
  rw [(shuffle_wf π h).yields_stopAt j]
  exact ⟨(shuffle π c).out.drop (j + 1), by
    rw [List.take_append_drop]; exact out_shuffle_perm hπ c hc⟩

/-- Whatever `π` is, an empty or one-element source comes out as it went in:
the one thing a shuffle of a short list has no choice about. -/
theorem shuffle_small {π : List α → List α} (hπ : IsShuffle π) (l : List α)
    (h : l.length ≤ 1) : π l = l := by
  match l, h with
  | [], _ => exact List.perm_nil.1 (hπ [])
  | [x], _ => exact List.perm_singleton.1 (hπ [x])

/-! ### The hypotheses can be met

`Reverse` is a shuffle: it is an order of the values that has each once. The
identity is another. -/

theorem isShuffle_reverse : IsShuffle (List.reverse : List α → List α) :=
  fun l => List.reverse_perm l

theorem isShuffle_id : IsShuffle (id : List α → List α) := fun _ => List.Perm.refl _

/-- `Shuffle` with the reversing order is `Reverse`. -/
theorem shuffle_reverse (c : Proc α) : shuffle List.reverse c = reverse c := rfl

/-- A run that passes through `out_shuffle_perm`: `Reverse` of `[1, 2, 3]` is a
permutation of it. -/
theorem shuffle_perm_witness :
    ((shuffle List.reverse (ofList 0 [1, 2, 3])).out.Perm (ofList 0 [1, 2, 3]).out) ∧
      (shuffle List.reverse (ofList 0 [1, 2, 3])).out = [3, 2, 1] :=
  ⟨out_shuffle_perm isShuffle_reverse _ (ofList_fin _ _), by decide⟩

/-! ## `Eager` -/

theorem eager_events (c : Proc α) :
    (eager c).events = (c.tags.map Event.read : List (Event β)) := by
  unfold eager
  rw [Call.events_readAll]
  split <;> simp [Call.events]

/-- It reads every value, when it is called: the reads of its source. -/
theorem eager_reads (c : Proc α) : (eager c).reads = c.nreads := by
  unfold eager
  rw [Call.reads_readAll, nreads_eq_tags]
  split <;> simp [Call.reads]

/-- A source that returns makes the call return a collection of what it
yielded, in order. -/
theorem eager_final (c : Proc α) (hc : c.fin = .returned) :
    (eager c).final = .returned (emitAll c.out) := by
  unfold eager
  rw [Call.final_readAll_returned _ _ _ hc]
  simp [Call.final]

/-- A source that never returns makes the call read for ever. -/
theorem eager_diverges (c : Proc α) (hc : c.fin = .diverged) : (eager c).final = .diverged :=
  Call.final_readAll_diverged _ _ _ hc

theorem eager_panics (c : Proc α) (hc : c.fin = .panicked) : (eager c).final = .panicked :=
  Call.final_readAll_panicked _ _ _ hc

/-- What the collection it returns does: it reads nothing, stops, and yields
what the source did. -/
theorem eager_collection (l : List α) :
    Wf (emitAll l) ∧ (emitAll l).nreads = 0 ∧ (emitAll l).out = l :=
  ⟨emitAll_wf l, nreads_emitAll l, out_emitAll l⟩

/-- `Eager` of what `Eager` returned returns the same, and reads nothing: its
reads are none of the original's, and a second `Eager` yields what the first
does. -/
theorem eager_emitAll (l : List α) : eager (emitAll l) = .ret (emitAll l) := by
  unfold eager
  suffices ∀ buf : List α, Call.readAll (emitAll l) buf (fun all => .ret (emitAll all)) =
      .ret (emitAll (buf ++ l)) by simpa using this []
  induction l with
  | nil => intro buf; simp [emitAll, Call.readAll]
  | cons v vs ih =>
    intro buf
    have := ih (buf ++ [v])
    simpa [emitAll, Call.readAll, List.append_assoc] using this

theorem eager_idempotent (c : Proc α) (hc : c.fin = .returned) :
    (eager c).final = .returned (emitAll c.out) ∧
      (eager (emitAll c.out)).final = .returned (emitAll c.out) ∧
      (eager (emitAll c.out)).reads = 0 := by
  refine ⟨eager_final c hc, ?_, ?_⟩
  · rw [eager_emitAll]; rfl
  · rw [eager_emitAll]; rfl

/-- A source that closes when it is stopped is never stopped by `Eager`. -/
theorem Call.readAll_closeWith (t : Nat) (c : Proc α) (buf : List α) (f : List α → Call β) :
    Call.readAll (closeWith t c) buf f = Call.readAll c buf f := by
  induction c generalizing buf with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read s k ih => simp only [closeWith, Call.readAll, ih buf]
  | emit v k ih => simp only [closeWith, Call.readAll, ite_true, ih true (buf ++ [v])]

theorem eager_closeWith (t : Nat) (c : Proc α) : eager (closeWith t c) = eager c :=
  Call.readAll_closeWith t c [] _

/-- R1's `eagerCall` reads what `Eager` does. -/
theorem eagerCall_reads_eq (c : Proc α) : (eagerCall c).reads = (eager c).reads := by
  rw [eagerCall_reads, eager_reads]

/-- `Eager` is not lazy: `Eager` and then `Take(n)` has read every value of a
source that `Take(n)` alone reads `n` of. For a source that reads once for
each value, and any `n` under their number, the call alone reads more than
the whole run of `Take(n)`. -/
theorem take_reads_less_than_eager {t : Nat} {c : Proc α} (h : Source t c) (n : Nat)
    (hn : n < c.nreads) : (takeNat n c).nreads < (eager c).reads := by
  rw [h.nreads_takeNat, eager_reads]
  omega

theorem eager_take_witness :
    (eager (ofList 0 [1, 2, 3])).reads = 3 ∧ (takeNat 1 (ofList 0 [1, 2, 3])).nreads = 1 ∧
      (takeNat 1 (emitAll [1, 2, 3])).nreads = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eager_reads, ofList_nreads]; rfl
  · rw [(ofList_source 0 [1, 2, 3]).nreads_takeNat, ofList_nreads]; rfl
  · decide

end Collect
