import Collect.ReadAll
import Collect.Buffering
import Collect.Concat
import Collect.Counter

/-!
# `GroupBy`, `MapToGroups`, `CountBy` and `ModeBy`

The four methods are one loop, `groupsOf` (`collection.go:270-286`): it reads
every value of the collection, and `add`s what it finds to a group by key. A
group is found by its position, in the order its keys first came, and the
groups are yielded after the source returned, as `Reverse` and the sorts
yield what they read. So the model has the loop once (`groupsLoop`, whose
state is the groups so far) and each method is an instance of it, with the
two lines of Go that differ: what is added, and what is yielded.

| Method | adds | yields, for each group in order |
| --- | --- | --- |
| `GroupBy` | `f(v)` and `v` | the key and the group of values |
| `MapToGroups` | `f(v)`, which is a key and a value | the key and the group of values |
| `CountBy` | `f(v)` and nothing | the key and the number in the group |
| `ModeBy` | `f(v)` and nothing | the key, if its group is as long as the longest |

A group is a list here, as a chunk of `Chunk` is: `FromSlice(groups[i])`.
`KeyedCollection.GroupBy` yields groups of pairs. The keys are compared with
`DecidableEq`, so a key that is not equal to itself (a float NaN, which
`groupsOf` gives a group of its own each time) is outside the model, as for
`Union` and `UniqueBy`.
-/

namespace Collect

open Proc

variable {α β γ ε κ ι : Type}

namespace Proc

/-- What `add(k, e)` does to the groups, `collection.go:277-285`. `index[k]`
is the position of the group of `k`, which is the only one, since each key
has one group, and a key that has none gets one at the end: `keys, groups =
append(keys, k), append(groups, nil)`, and then `groups[i] = append(groups[i],
e)`. -/
def groupAdd [DecidableEq κ] : List (κ × List ε) → κ → ε → List (κ × List ε)
  | [], k, e => [(k, [e])]
  | g :: gs, k, e => if g.1 = k then (k, g.2 ++ [e]) :: gs else g :: groupAdd gs k e

/-- The loop of `groupsOf`, `collection.go:270-286`, run by the `each` of the
four methods: `for v := range c.Seq() { add(add v) }`. The state is `keys` and
`groups` as one list of pairs, and `after` is what the method does with them
once the source returned. -/
def groupsLoop [DecidableEq κ] (add : α → κ × ε) (after : List (κ × List ε) → Proc β)
    (c : Proc α) : Proc β :=
  forRange (fun acc v => Ctl.cont (groupAdd acc (add v).1 (add v).2)) after c []

/-- `Collection.GroupBy`, `group_by.go:7-20`: `groupsOf` of `add(f(v), v)`, and
then `for i, k := range keys { if !yield(k, C(FromSlice(groups[i]))) { return
} }`. -/
def groupBy [DecidableEq κ] (f : α → κ) (c : Proc α) : Proc (κ × List α) :=
  groupsLoop (fun v => (f v, v)) emitAll c

/-- `KeyedCollection.GroupBy`, `group_by.go:26-47`: the loop over pairs, with
`f(k, v)` for the key, and the group is of pairs, which keep their keys. -/
def groupByKeyed [DecidableEq γ] (f : κ → α → γ) (c : Proc (κ × α)) :
    Proc (γ × List (κ × α)) :=
  groupBy (fun p => f p.1 p.2) c

/-- `Collection.MapToGroups`, `map_to_groups.go:7-20`: `add(f(v))`, where `f`
gives the key and the value. -/
def mapToGroups [DecidableEq κ] (f : α → κ × ε) (c : Proc α) : Proc (κ × List ε) :=
  groupsLoop f emitAll c

/-- `KeyedCollection.MapToGroups`, `map_to_groups.go:24-37`. -/
def mapToGroupsKeyed [DecidableEq γ] (f : κ → α → γ × ε) (c : Proc (κ × α)) :
    Proc (γ × List ε) :=
  mapToGroups (fun p => f p.1 p.2) c

/-- `Collection.CountBy`, `count_by.go:6-19`: `add(f(v), struct{}{})`, and
`yield(k, len(groups[i]))`. -/
def countBy [DecidableEq κ] (f : α → κ) (c : Proc α) : Proc (κ × Nat) :=
  groupsLoop (fun v => (f v, ())) (fun acc => emitAll (acc.map (fun g => (g.1, g.2.length)))) c

/-- `KeyedCollection.CountBy`, `count_by.go:24-37`. -/
def countByKeyed [DecidableEq γ] (f : κ → α → γ) (c : Proc (κ × α)) : Proc (γ × Nat) :=
  countBy (fun p => f p.1 p.2) c

/-- The size of the largest group, `mode_by.go:34-37`: `most = max(most,
len(g))` for each group, starting at 0. -/
def mostOf (acc : List (κ × List ε)) : Nat := acc.foldl (fun m g => max m g.2.length) 0

/-- `modeByYield`, `mode_by.go:33-43`: for each group in order, `if
len(groups[i]) == most && !yield(k) { return }`. -/
def modeByAfter (most : Nat) : List (κ × List ε) → Proc κ
  | [] => .done
  | g :: gs =>
    if g.2.length = most then .emit g.1 (fun b => if b then modeByAfter most gs else .done)
    else modeByAfter most gs

/-- `Collection.ModeBy`, `mode_by.go:7-16`: `add(f(v), struct{}{})`, and then
`modeByYield`. -/
def modeBy [DecidableEq κ] (f : α → κ) (c : Proc α) : Proc κ :=
  groupsLoop (fun v => (f v, ())) (fun acc => modeByAfter (mostOf acc) acc) c

/-- `KeyedCollection.ModeBy`, `mode_by.go:21-30`. -/
def modeByKeyed [DecidableEq γ] (f : κ → α → γ) (c : Proc (κ × α)) : Proc γ :=
  modeBy (fun p => f p.1 p.2) c

end Proc

/-- The groups that `groupsOf` has made once it has added each of `l`: the
state of the loop after it. -/
def groupsOf [DecidableEq κ] (add : α → κ × ε) (l : List α) : List (κ × List ε) :=
  l.foldl (fun acc v => groupAdd acc (add v).1 (add v).2) []

/-- The keys whose groups are as long as the longest, in order: what
`modeByYield` yields. -/
def modeKeys (acc : List (κ × List ε)) : List κ :=
  (acc.filter (fun g => g.2.length = mostOf acc)).map (·.1)

theorem groupsOf_snoc [DecidableEq κ] (add : α → κ × ε) (l : List α) (v : α) :
    groupsOf add (l ++ [v]) = groupAdd (groupsOf add l) (add v).1 (add v).2 := by
  simp [groupsOf, List.foldl_append]

/-! ## The four methods are `readAllThen` of a list function

The loop keeps the groups, and yields them when the source returned. A loop
that keeps the values and then yields what a function says of them is
`readAllThen` (`Method.lean`), whose reads, ends and yields are proved once.
The state of one is the groups of what the other has kept. -/

theorem groupsLoop_eq [DecidableEq κ] (add : α → κ × ε) (g : List (κ × List ε) → List β)
    (c : Proc α) :
    groupsLoop add (fun acc => emitAll (g acc)) c = readAllThen (fun l => g (groupsOf add l)) c := by
  unfold groupsLoop readAllThen
  suffices ∀ buf : List α,
      forRange (fun acc v => Ctl.cont (groupAdd acc (add v).1 (add v).2))
        (fun acc => emitAll (g acc)) c (groupsOf add buf) =
      forRange readAllBody (fun buf => emitAll (g (groupsOf add buf))) c buf by
    simpa [groupsOf] using this []
  induction c with
  | done => intro buf; rfl
  | diverge => intro buf; rfl
  | panic => intro buf; rfl
  | read t k ih => intro buf; simp only [forRange_read, ih buf]
  | emit v k ih =>
    intro buf
    simp only [forRange_emit, Ctl.run_cont, readAllBody]
    rw [← groupsOf_snoc]
    exact ih true (buf ++ [v])

theorem modeByAfter_eq (most : Nat) (acc : List (κ × List ε)) :
    modeByAfter most acc = emitAll ((acc.filter (fun g => g.2.length = most)).map (·.1)) := by
  induction acc with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : g.2.length = most
    · simp [modeByAfter, h, emitAll, ih]
    · simp [modeByAfter, h, ih]

theorem groupBy_eq [DecidableEq κ] (f : α → κ) (c : Proc α) :
    groupBy f c = readAllThen (groupsOf (fun v => (f v, v))) c :=
  groupsLoop_eq _ (fun acc => acc) c

theorem mapToGroups_eq [DecidableEq κ] (f : α → κ × ε) (c : Proc α) :
    mapToGroups f c = readAllThen (groupsOf f) c :=
  groupsLoop_eq _ (fun acc => acc) c

theorem countBy_eq [DecidableEq κ] (f : α → κ) (c : Proc α) :
    countBy f c = readAllThen
      (fun l => (groupsOf (fun v => (f v, ())) l).map (fun g => (g.1, g.2.length))) c :=
  groupsLoop_eq _ _ c

theorem modeBy_eq [DecidableEq κ] (f : α → κ) (c : Proc α) :
    modeBy f c = readAllThen (fun l => modeKeys (groupsOf (fun v => (f v, ())) l)) c := by
  unfold modeBy
  have : (fun acc : List (κ × List Unit) => modeByAfter (mostOf acc) acc) =
      fun acc => emitAll (modeKeys acc) := by
    funext acc
    exact modeByAfter_eq _ _
  rw [this]
  exact groupsLoop_eq _ _ c

end Collect
