import Collect.LawsKeyed
import Collect.Groups
import Collect.Sets

/-!
# The sources: `Of`, `FromSlice`, `FromSeq`, `FromSeq2`, `Empty`, `EmptyKeyed`, `FromEntries`, `FromMap` and `Seq`

A source is where a chain starts. The proofs so far take a source as a
process (`ofList`, `stream`) and say what a method does to it. This file
says what the sources themselves do, for each constructor of `collection.go`.

| Method | What it makes | Reads |
| --- | --- | --- |
| `Of`, `FromSlice` | a loop over a slice (`slices.Values`) | the elements, one for each value yielded; nothing when called |
| `FromSeq`, `FromSeq2` | the collection's `seq`, which is the sequence it was given, or nil | what the sequence reads; nothing when called |
| `Seq` | that `seq`, or an empty one for nil | the same |
| `Empty`, `EmptyKeyed` | a `seq` that is not nil and returns at once | nothing |
| `FromEntries` | a loop over a collection of entries that yields each as a key and a value | what the collection reads, one for one |
| `FromMap` | a loop over a Go map | nothing: a map is not a counted source |

`Collection[T]` and `KeyedCollection[K, V]` are one structure around a
`seq` that may be nil. The model of a collection is a `Coll`, an optional
process, and the model of a keyed collection is the same with pairs, as for
every method before. `Entry[K, V]` and the pair `(K, V)` are one type, since
a keyed method yields the pair as two values and `FromEntries` yields one
entry as two.

`Range`, `RangeStep` and `Times` are in `SourcesRange.lean`.
-/

namespace Collect

namespace Proc

/-! ## `Of` and `FromSlice` -/

/-- `FromSlice`, `collection.go:64-66`: `Collection[T](slices.Values(s))`.
`slices.Values` is `for _, v := range s { if !yield(v) { return } }`, which
is `emitAll`: it reads an element, and yields it, for each value. An element
of a slice is not a read of a source that a test could count, so the process
has no `read`; `counted` is the one that does, as the differential test's
counting source. -/
def fromSlice (s : List α) : Proc α := emitAll s

/-- `Of`, `collection.go:58-60`: `FromSlice(slices.Clone(values))`. A clone
has the elements the slice had when `Of` was called. -/
def of (values : List α) : Proc α := fromSlice values

/-- A slice's elements as the array holds them when run `k` starts. The
array is shared with the code that made the slice, which may change an
element between two runs. The length is that of the slice header, which
`FromSlice` copies when called, so appending to the caller's slice is not a
change of the store. -/
abbrev Store (α : Type) := Nat → List α

/-- Run `k` of `FromSlice(s)`: "Each read sees s as it is then",
`collection.go:62-63`. -/
def fromSliceAt (store : Store α) (k : Nat) : Proc α := fromSlice (store k)

/-- Run `k` of `Of(values...)`: it reads the clone, which is the array as it
was when `Of` was called, before run 0. -/
def ofAt (store : Store α) (_k : Nat) : Proc α := of (store 0)

/-- A source that counts: `read t` before each value it yields, as the
differential test's counting source does, and the process `ofList t` is.
It is for a process that reads nothing of its own. -/
def counted (t : Nat) : Proc α → Proc α
  | .done => .done
  | .diverge => .diverge
  | .panic => .panic
  | .read s k => .read s (counted t k)
  | .emit v k => .read t (.emit v (fun b => counted t (k b)))

/-! ## `FromSeq`, `FromSeq2` and `Seq` -/

/-- A collection, which is a function that may be nil: the zero value and
`FromSeq(nil)` are nil. -/
abbrev Coll (α : Type) := Option (Proc α)

/-- `Collection.Seq`, `seq.go:12-17` and `KeyedCollection.Seq`,
`seq.go:20-26`: `if c == nil { return func(func(T) bool) {} }; return
iter.Seq[T](c)`. An empty sequence returns at once. Each method checks
`if c == nil { return }` before it ranges over `c`, which is the same. -/
def Coll.seq : Coll α → Proc α
  | none => .done
  | some p => p

/-- `FromSeq`, `collection.go:69-71`, and `FromSeq2`, `collection.go:74-76`:
`Collection[T](seq)`. It keeps the sequence it was given, nil or not. -/
def fromSeq (seq : Coll α) : Coll α := seq

/-- The zero `Collection` and the zero `KeyedCollection`, `collection.go:30-32`
("The zero value is an empty collection"). -/
def Coll.zero : Coll α := none

/-! ## `Empty` and `EmptyKeyed` -/

/-- `Empty`, `empty.go:6-8`, and `EmptyKeyed`, `empty.go:12-14`:
`func(func(T) bool) {}`. It is not nil, unlike the zero value, and returns
at once. -/
def empty : Coll α := some .done

/-! ## `FromEntries` -/

/-- `FromEntries`, `collection.go:81-90`: `for e := range c { if
!yield(e.Key, e.Value) { return } }`. An entry and a pair are one type here. -/
def fromEntries (c : Proc (κ × α)) : Proc (κ × α) :=
  forRange (fun _ e => Ctl.yieldThen (e.1, e.2) ()) (fun _ => .done) c ()

/-! ## `FromMap` -/

/-- `FromMap`, `collection.go:94-96`: `maps.All(m)`, which ranges over the
map. A map has its pairs in no order that is specified, and that differs from
one run to the next, so a run takes the order as an argument: `order` is the
pairs in the order that run gets. Every theorem holds for every order that is
a permutation of the map's pairs. A map is not a source that a test counts,
so a run has no `read`. -/
def fromMap (order : List (κ × α)) : Proc (κ × α) := emitAll order

end Proc

open Proc

/-! ## `FromSlice` and `Of` stop, read nothing when called, and yield the slice -/

theorem fromSlice_wf (s : List α) : Wf (fromSlice s) := emitAll_wf s

/-- After `yield` returns false, `FromSlice` calls it no more and returns, for
every consumer. -/
theorem fromSlice_stops (s : List α) : Stops (fromSlice s) := (fromSlice_wf s).stops

theorem of_wf (values : List α) : Wf (of values) := fromSlice_wf values

theorem of_stops (values : List α) : Stops (of values) := fromSlice_stops values

/-- What a consumer that takes everything gets: the slice, in order. -/
theorem fromSlice_out (s : List α) : (fromSlice s).out = s := out_emitAll s

theorem fromSlice_fin (s : List α) : (fromSlice s).fin = .returned := fin_emitAll s

/-- It reads no source, when called or when run: its process has no `read`. -/
theorem fromSlice_tags (s : List α) : (fromSlice s).tags = [] := tags_emitAll s

theorem fromSlice_nreads (s : List α) : (fromSlice s).nreads = 0 := nreads_emitAll s

/-- Against a consumer that stops at the `j`th value, it yields the first
`j + 1` values of the slice, and returns. -/
theorem fromSlice_yields_stopAt (s : List α) (j : Nat) :
    yields ((fromSlice s).trace (stopAt j)).1 = s.take (j + 1) := by
  rw [(fromSlice_wf s).yields_stopAt, fromSlice_out]

/-- And it returns against every consumer, whatever it answers. -/
theorem fromSlice_returns (s : List α) (a : Nat → Bool) : ((fromSlice s).trace a).2 = .returned := by
  have := (fromSlice_wf s).run_eq a 0
  simp only [trace, this, fromSlice_fin]
  exact cutFin_returned a _ 0

/-- The sources that every theorem about a method has used, `ofList`, are
`FromSlice` with the reads that the tests count: one for each value, before
it, and none after the last. -/
theorem ofList_eq_counted (t : Nat) (s : List α) : ofList t s = counted t (fromSlice s) := by
  induction s with
  | nil => rfl
  | cons v vs ih =>
    simp only [ofList, fromSlice, emitAll, counted]
    congr 2
    funext b
    cases b with
    | true => simpa [fromSlice] using ih
    | false => rfl

/-- So `FromSlice` counted gives one read for each value, which is the
count of every theorem that is about a source of the tests. -/
theorem counted_fromSlice_nreads (t : Nat) (s : List α) :
    (counted t (fromSlice s)).nreads = s.length := by
  rw [← ofList_eq_counted, ofList_nreads]

/-! ### `Of` copies and `FromSlice` does not -/

/-- `Of` is the same collection at every run: the clone does not change when
the slice it came from does. -/
theorem ofAt_stable (store : Store α) (k : Nat) : ofAt store k = ofAt store 0 := rfl

/-- `FromSlice` sees the slice as it is when the run starts. -/
theorem fromSliceAt_sees (store : Store α) (k : Nat) :
    (fromSliceAt store k).out = store k := fromSlice_out _

/-- So `Of` and `FromSlice` are the same at the first run and are told apart
by a run after the slice changed: the plain claim "`Of(s...)` and
`FromSlice(s)` are the same collection" is false for a slice that changes. -/
theorem fromSlice_not_of (store : Store α) (k : Nat) (h : store k ≠ store 0) :
    (fromSliceAt store k).out ≠ (ofAt store k).out := by
  simp only [fromSliceAt, ofAt, of, fromSlice_out]
  exact h

/-- At the first run they agree, and so the difference is only of a change
after the call. -/
theorem fromSlice_of_first (store : Store α) : fromSliceAt store 0 = ofAt store 0 := rfl

/-- A witness: a slice whose second run differs, so `FromSlice` yields `9`
where `Of` yields `2`. -/
theorem fromSlice_not_of_witness :
    (fromSliceAt (fun k => if k = 0 then [1, 2] else [1, 9]) 1).out = [1, 9] ∧
      (ofAt (fun k => if k = 0 then [1, 2] else [1, 9]) 1).out = [1, 2] := by
  decide

/-! ## `FromSeq`, `FromSeq2` and `Seq` -/

/-- `FromSeq` gives back the sequence it was given, and `Seq` returns it. -/
theorem seq_fromSeq (p : Proc α) : (fromSeq (some p)).seq = p := rfl

/-- A nil sequence is empty: it yields nothing, reads nothing, and returns. -/
theorem seq_fromSeq_nil : (fromSeq (none : Coll α)).seq = .done := rfl

theorem seq_zero : (Coll.zero : Coll α).seq = .done := rfl

theorem seq_zero_out : (Coll.zero : Coll α).seq.out = [] ∧ (Coll.zero : Coll α).seq.tags = [] ∧
    (Coll.zero : Coll α).seq.fin = .returned := ⟨rfl, rfl, rfl⟩

/-- `FromSeq` of a sequence that stops is a collection that stops: "a source
passed to `FromSeq` stops" (P6) is the one hypothesis, and what `FromSeq` and
`Seq` add to it is nothing. -/
theorem fromSeq_wf {c : Coll α} (h : ∀ p, c = some p → Wf p) : Wf (fromSeq c).seq := by
  cases c with
  | none => exact Wf.done
  | some p => exact h p rfl

theorem seq_wf {c : Coll α} (h : ∀ p, c = some p → Wf p) : Wf c.seq := fromSeq_wf h

/-- `Seq()` never makes a source stop where it did not: its run is the
run of the sequence, event for event. -/
theorem seq_evs (p : Proc α) : (fromSeq (some p)).seq.evs = p.evs := rfl

/-- Calling `FromSeq` reads nothing: it makes the collection, and the
sequence is run by whoever ranges over it. -/
def fromSeqCall (c : Coll α) : Call α := .ret (fromSeq c).seq

theorem fromSeq_call_reads (c : Coll α) : (fromSeqCall c).reads = 0 := rfl

/-- The collection a chain starts from reads what its source reads, so the
chain of a source with a nil `seq` reads nothing. -/
theorem fromSeq_nil_nreads : (fromSeq (none : Coll α)).seq.nreads = 0 := rfl

/-! ## `Empty` and `EmptyKeyed` -/

/-- `Empty` is a sequence, not the zero value's nil. -/
theorem empty_ne_zero : (empty : Coll α) ≠ Coll.zero := nofun

/-- `Seq` of it is the sequence that returns at once, as for the zero value:
it yields nothing, reads nothing, and returns. -/
theorem seq_empty : (empty : Coll α).seq = .done := rfl

theorem seq_empty_eq_zero : (empty : Coll α).seq = (Coll.zero : Coll α).seq := rfl

theorem seq_empty_out : (empty : Coll α).seq.out = [] ∧ (empty : Coll α).seq.tags = [] ∧
    (empty : Coll α).seq.fin = .returned := ⟨rfl, rfl, rfl⟩

theorem empty_wf : Wf (empty : Coll α).seq := Wf.done

theorem empty_nreads : (empty : Coll α).seq.nreads = 0 := rfl

/-! ## `FromEntries` -/

/-- `FromEntries` is `Map` of the entry's two fields: the same loop. -/
theorem fromEntries_eq_map (c : Proc (κ × α)) : fromEntries c = map id c := rfl

/-- After `yield` returns false it calls it no more, reads no more, and
returns, as `Map` does. -/
theorem fromEntries_wf {c : Proc (κ × α)} (h : Wf c) : Wf (fromEntries c) := map_wf id h

theorem fromEntries_stops {c : Proc (κ × α)} (h : Stops c) : Stops (fromEntries c) :=
  map_stops id h

/-- It reads what the collection reads, one for one, and the same pairs. -/
theorem fromEntries_evs (c : Proc (κ × α)) : (fromEntries c).evs = c.evs := by
  rw [fromEntries_eq_map, evs_map]
  induction c.evs with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [List.map, Event.map, ih]

theorem fromEntries_out (c : Proc (κ × α)) : (fromEntries c).out = c.out := by
  rw [fromEntries_eq_map, out_map, List.map_id]

theorem fromEntries_nreads (c : Proc (κ × α)) : (fromEntries c).nreads = c.nreads :=
  nreads_map id c

theorem fromEntries_fin (c : Proc (κ × α)) : (fromEntries c).fin = c.fin := fin_map id c

theorem fromEntries_tags (c : Proc (κ × α)) : (fromEntries c).tags = c.tags := tags_map id c

/-- For a collection that stops it is the collection itself, as a process:
the same reads and yields at the same places, against every consumer. -/
theorem fromEntries_eq_self {c : Proc (κ × α)} (h : Wf c) : fromEntries c = c :=
  map_id_of_wf h

/-- The half of `FromEntries(k.Entries()) = k` that does not need `Entries`
(a method of another slice): `FromEntries` of the entries of a list is the
pairs of the list, as a source that counts. -/
theorem fromEntries_ofList (t : Nat) (l : List (κ × α)) : fromEntries (ofList t l) = ofList t l :=
  fromEntries_eq_self (ofList_wf t l)

/-! ## `FromMap`: the pairs of the map, in an order that nothing fixes -/

theorem fromMap_wf (order : List (κ × α)) : Wf (fromMap order) := emitAll_wf order

theorem fromMap_stops (order : List (κ × α)) : Stops (fromMap order) := (fromMap_wf order).stops

theorem fromMap_out (order : List (κ × α)) : (fromMap order).out = order := out_emitAll order

theorem fromMap_fin (order : List (κ × α)) : (fromMap order).fin = .returned := fin_emitAll order

/-- A map is not a counted source: it reads nothing, when called or when run. -/
theorem fromMap_tags (order : List (κ × α)) : (fromMap order).tags = [] := tags_emitAll order

theorem fromMap_yields_stopAt (order : List (κ × α)) (j : Nat) :
    yields ((fromMap order).trace (stopAt j)).1 = order.take (j + 1) := by
  rw [(fromMap_wf order).yields_stopAt, fromMap_out]

/-- **A run yields exactly the pairs of the map**, each once, in some order:
the order that run got is a permutation of the pairs. -/
theorem fromMap_perm {m order : List (κ × α)} (h : order.Perm m) : (fromMap order).out.Perm m := by
  rw [fromMap_out]
  exact h

/-- The keys of a map are distinct, so the keys of a run are. -/
theorem fromMap_keys_nodup {m order : List (κ × α)} (hm : (m.map Prod.fst).Nodup)
    (h : order.Perm m) : ((fromMap order).out.map Prod.fst).Nodup := by
  rw [fromMap_out]
  exact (h.map Prod.fst).nodup_iff.mpr hm

/-- Two runs of the same map, whatever order each got, yield the same pairs
as a bag. This is what `FromMap` promises, and it is all the test can ask of
two runs. -/
theorem fromMap_two_runs {m o₁ o₂ : List (κ × α)} (h₁ : o₁.Perm m) (h₂ : o₂.Perm m) :
    (fromMap o₁).out.Perm (fromMap o₂).out := by
  rw [fromMap_out, fromMap_out]
  exact h₁.trans h₂.symm

/-- And the order is not the same, so a consumer that depends on it, as
`First` does, is not a function of the map: two orders of the same pairs are
two runs whose first values differ. -/
theorem fromMap_order_not_fixed :
    ((fromMap [(1, 'a'), (2, 'b')]).out.Perm (fromMap [(2, 'b'), (1, 'a')]).out) ∧
      (fromMap [(1, 'a'), (2, 'b')]).out.head? ≠ (fromMap [(2, 'b'), (1, 'a')]).out.head? := by
  refine ⟨?_, ?_⟩
  · simp only [fromMap_out]
    exact List.Perm.swap _ _ _
  · simp [fromMap_out]

end Collect
