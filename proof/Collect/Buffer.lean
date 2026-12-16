import Collect.Method

/-!
# The buffering methods

A buffering method holds values that it has read and not yet yielded. Two
kinds, and they read differently:

| Kind | What it reads before its first `yield` | Methods |
| --- | --- | --- |
| Reads every value first | every value of its source: `readAllThen` | `Reverse`, `SortFunc`, `SortBy`, `SortByDesc`, `SortKeysBy`, `SortKeysByDesc`, `SortKeysFunc`, `Split`, `SplitIn`, `Pad` of a negative size, `Slice` with a negative argument |
| Keeps what it reads and yields as it goes | as many values as the first `yield` needs, or one more | `Chunk` (a full chunk), `ChunkWhile` and `ChunkBy` (the value that ends the run), `UniqueBy`, `Multiply` |

Each definition is the Go loop written the same way, with the file and
lines it comes from. A keyed method is the same loop over `(key, value)`
pairs, and its Go code is a copy of the other's, so the differential test
holds each copy to these.
-/

namespace Collect.Proc

/-! ## The methods that read every value first -/

/-- `Collection.Reverse`, `reverse.go:7-16`: `all := c.All()`, then
`slices.Backward(all)`. The keyed `Reverse`, `reverse.go:20-35`, appends to
two slices and counts down: the same order. -/
def reverse (c : Proc α) : Proc α := readAllThen List.reverse c

/-- `cmp.Compare` of the standard library for integers: -1, 0 or 1. -/
def cmpInt (x y : Int) : Int := if x < y then -1 else if x = y then 0 else 1

/-- `slices.SortStableFunc(all, cmp)`, `sort_func.go:11`. A stable sort puts
a value before the values it is not greater than, and keeps the order of
values that neither is greater than: this is what Lean's merge sort proves
(`Buffer.sortFunc_stable`), so the model is the specification, and the
differential test holds the Go sort to it on inputs with ties. -/
def stableSort (cmp : α → α → Int) (l : List α) : List α :=
  l.mergeSort (fun a b => decide (cmp a b ≤ 0))

/-- `Collection.SortFunc`, `sort_func.go:8-18`. The keyed `SortFunc`,
`sort_func.go:22-35`, sorts the entries by `cmp` of their pairs. -/
def sortFunc (cmp : α → α → Int) (c : Proc α) : Proc α := readAllThen (stableSort cmp) c

/-- `sortByKeys`, `sort_by.go:54-66`: the key of each value, once and in
order, then a stable sort of the values with their keys by key, least first,
or greatest first for `desc`: the arguments of `cmp.Compare` swapped, not a
reversed sort. -/
def sortByKeys (key : α → Int) (desc : Bool) (l : List α) : List α :=
  (stableSort (fun a b => if desc then cmpInt b.1 a.1 else cmpInt a.1 b.1)
    (l.map fun v => (key v, v))).map Prod.snd

/-- `Collection.SortBy`, `sort_by.go:12-25`. -/
def sortBy (f : α → Int) (c : Proc α) : Proc α := readAllThen (sortByKeys f false) c

/-- `Collection.SortByDesc`, `sort_by_desc.go:9-22`. -/
def sortByDesc (f : α → Int) (c : Proc α) : Proc α := readAllThen (sortByKeys f true) c

/-- `KeyedCollection.SortKeysBy`, `sort_keys_by.go:8-17`: `sortByKeys` of the
key of each pair. -/
def sortKeysBy (f : κ → Int) (c : Proc (κ × α)) : Proc (κ × α) :=
  sortBy (fun p => f p.1) c

/-- `KeyedCollection.SortKeysByDesc`, `sort_keys_by_desc.go:8-17`. -/
def sortKeysByDesc (f : κ → Int) (c : Proc (κ × α)) : Proc (κ × α) :=
  sortByDesc (fun p => f p.1) c

/-- Sorting the values with their keys is sorting the values by their keys:
the order of `sortByKeys` is that of `SortFunc` with the keys compared, as
the Go code had it before it computed each key once (#41). -/
theorem sortByKeys_eq (key : α → Int) (desc : Bool) :
    sortByKeys key desc =
      stableSort (fun a b => if desc then cmpInt (key b) (key a) else cmpInt (key a) (key b)) := by
  funext l
  unfold sortByKeys stableSort
  rw [← List.map_mergeSort (f := fun v => (key v, v))
    (r := fun a b => decide ((if desc then cmpInt (key b) (key a) else cmpInt (key a) (key b)) ≤ 0))
    (fun _ _ _ _ => rfl), List.map_map]
  exact List.map_id _

theorem sortBy_eq_sortFunc (f : α → Int) (c : Proc α) :
    sortBy f c = sortFunc (fun a b => cmpInt (f a) (f b)) c := by
  rw [sortBy, sortFunc, sortByKeys_eq]; rfl

theorem sortByDesc_eq_sortFunc (f : α → Int) (c : Proc α) :
    sortByDesc f c = sortFunc (fun a b => cmpInt (f b) (f a)) c := by
  rw [sortByDesc, sortFunc, sortByKeys_eq]; rfl

/-- `KeyedCollection.SortKeysFunc`, `sort_keys_func.go:5-7`. -/
def sortKeysFunc (cmp : κ → κ → Int) (c : Proc (κ × α)) : Proc (κ × α) :=
  sortFunc (fun a b => cmp a.1 b.1) c

/-- The runs of `size` values that a list is cut into, the last with what is
left: `for start := 0; start < len(all); start += size { yield
all[start:min(start+size, len(all))] }`, `split_in.go:15-19`. A `size` of 0
makes no progress, and is one run: `SplitIn` computes `size >= 1` for a
source with a value in it, so it never asks of this. -/
def chunksOf (size : Nat) : List α → List (List α)
  | [] => []
  | v :: vs =>
    if h : size = 0 then [v :: vs]
    else (v :: vs).take size :: chunksOf size ((v :: vs).drop size)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- `splitInSize`, `split_in.go:44-50`: the size of each of `n` groups of
`count` values, rounded up. -/
def splitInSize (count n : Nat) : Nat := count / n + (if count % n ≠ 0 then 1 else 0)

/-- `Collection.SplitIn`, `split_in.go:6-21`, for `n >= 1`. -/
def splitIn (n : Nat) (c : Proc α) : Proc (List α) :=
  readAllThen (fun all => chunksOf (splitInSize all.length n) all) c

/-- `SplitIn` and `Split` panic when they are called with `n < 1`, before a
read (`split_in.go:7-9`, `split.go:9-11`): `none` is that panic. -/
def splitInCall (n : Int) (c : Proc α) : Option (Proc (List α)) :=
  if n < 1 then none else some (splitIn n.toNat c)

/-- The groups of `Collection.Split`, `split.go:14-28`, for `n >= 1`: group
`i` has `len/n` values, and one more while `i < len%n`, and the loop returns
at the first group with none. `fuel` is the number of groups left to
cut. -/
def splitFrom (size extra : Nat) : Nat → Nat → List α → List (List α)
  | 0, _, _ => []
  | fuel + 1, i, rest =>
    let sz := size + (if i < extra then 1 else 0)
    if sz = 0 then [] else rest.take sz :: splitFrom size extra fuel (i + 1) (rest.drop sz)

/-- `Collection.Split`, `split.go:8-30`, for `n >= 1`. -/
def split (n : Nat) (c : Proc α) : Proc (List α) :=
  readAllThen (fun all => splitFrom (all.length / n) (all.length % n) n 0 all) c

/-- `Split` of a count under 1, as `splitInCall`. -/
def splitCall (n : Int) (c : Proc α) : Option (Proc (List α)) :=
  if n < 1 then none else some (split n.toNat c)

/-- The values `Pad` of a negative size yields: `size - len(all)` copies of
`v`, then `all`, `pad.go:11-24`. Go makes the target `math.MaxInt` for
`math.MinInt`, whose negation overflows. -/
def padFront (size : Int) (v : α) (all : List α) : List α :=
  List.replicate (min size.natAbs 9223372036854775807 - all.length) v ++ all

/-- The body of `Pad`'s loop for a size that is not negative, `pad.go:30-35`.
The state is Go's `n`: `if !yield(w) { return }; n++`. -/
def padBody (n : Nat) (w : α) : Ctl α Nat := Ctl.yieldThen w (n + 1)

/-- `Collection.Pad`, `pad.go:8-42`. -/
def pad (size : Int) (v : α) (c : Proc α) : Proc α :=
  if size < 0 then readAllThen (padFront size v) c
  else forRange padBody (fun n => emitAll (List.replicate (size.toNat - n) v)) c 0

/-- `sliceBounds`, `slice.go:47-60`: the indexes of `array_slice`'s result in
a list of `n`. -/
def sliceBounds (n : Nat) (offset length : Int) : Nat × Nat :=
  let start : Int := min (if offset < 0 then max (n + offset) 0 else offset) n
  let stop : Int :=
    if length < 0 then n + length else if length < n - start then start + length else n
  (start.toNat, (min (max stop start) n).toNat)

/-- `Collection.Slice`, `slice.go:7-20`: `Skip(offset).Take(length)` when
neither is negative, and otherwise every value first. -/
def slice (offset length : Int) (c : Proc α) : Proc α :=
  if 0 ≤ offset ∧ 0 ≤ length then take length (skip offset c)
  else readAllThen (fun all =>
    let b := sliceBounds all.length offset length
    (all.drop b.1).take (b.2 - b.1)) c

/-! ## The methods that keep what they read, and yield as they go -/

/-- The body of `UniqueBy`'s loop, `unique_by.go:8-17`. The state is Go's
`seen`, the keys so far: `if k in seen { continue }; seen[k] = {}; if
!yield(v) { return }`. -/
def uniqueByBody [DecidableEq κ] (f : α → κ) (seen : List κ) (v : α) : Ctl α (List κ) :=
  if f v ∈ seen then .cont seen else Ctl.yieldThen v (f v :: seen)

/-- `Collection.UniqueBy`, `unique_by.go:5-19`. A float key that is NaN is
never `seen`, as Go's map never finds it: that is a fact about Go's `float64`
that a model over integers does not have. -/
def uniqueBy [DecidableEq κ] (f : α → κ) (c : Proc α) : Proc α :=
  forRange (uniqueByBody f) (fun _ => .done) c []

/-- The body of `Multiply`'s loop, `multiply.go:12-17`. The state is Go's
`read`: `if !yield(v) { return }; read = append(read, v)`. -/
def multiplyBody (read : List α) (v : α) : Ctl α (List α) := Ctl.yieldThen v (read ++ [v])

/-- What `Multiply` does when the source returns, `multiply.go:18-27`: it
yields what it read `n - 1` more times, unless it read nothing. -/
def multiplyAfter (n : Nat) (read : List α) : Proc α :=
  if read = [] then .done else emitAll (List.replicate (n - 1) read).flatten

/-- `Collection.Multiply`, `multiply.go:6-29`. `n <= 0` returns before it
reads anything. -/
def multiply (n : Int) (c : Proc α) : Proc α :=
  if n ≤ 0 then .done else forRange multiplyBody (multiplyAfter n.toNat) c []

/-- What `Chunk` yields when its source returns with `buf` not empty,
`chunk.go:27-29`: the result of that `yield` is not asked, since the loop is
over. -/
def chunkAfter (buf : List α) : Proc (List α) :=
  if buf = [] then .done else .emit buf (fun _ => .done)

/-- The body of `Collection.Chunk`'s loop for `size >= 1`, `chunk.go:18-26`.
The state is Go's `buf`: `if buf = append(buf, v); len(buf) < size {
continue }; if !yield(C(Of(buf...))) { return }; buf = buf[:0]`. A chunk
comes out as soon as its last value is read. -/
def chunkBody (size : Nat) (buf : List α) (v : α) : Ctl (List α) (List α) :=
  if (buf ++ [v]).length < size then .cont (buf ++ [v])
  else .emit (buf ++ [v]) (fun b => if b then .cont [] else .brk)

/-- The loop of `Collection.Chunk`, `chunk.go:14-30`, for `size >= 1`. -/
def chunkLoop (size : Nat) (c : Proc α) : Proc (List α) :=
  forRange (chunkBody size) chunkAfter c []

/-- `Collection.Chunk`, `chunk.go:12-31`. A size under 1 panics when `Chunk`
is called (`chunkCheckSize`, `chunk.go:63-67`), before a read is asked of
anything: `none` is that panic. -/
def chunk (size : Int) (c : Proc α) : Option (Proc (List α)) :=
  if size < 1 then none else some (chunkLoop size.toNat c)

/-- The body of `Collection.ChunkWhile`'s loop, `chunk_while.go:12-20`. The
state is Go's `buf`: `if len(buf) > 0 && !keep(v, buf) { if !yield(buf) {
return }; buf = buf[:0] }; buf = append(buf, v)`. The run is yielded when the
value that ends it has been read. -/
def chunkWhileBody (keep : α → List α → Bool) (buf : List α) (v : α) :
    Ctl (List α) (List α) :=
  if buf ≠ [] ∧ keep v buf = false then .emit buf (fun b => if b then .cont [v] else .brk)
  else .cont (buf ++ [v])

/-- `Collection.ChunkWhile`, `chunk_while.go:9-25`. -/
def chunkWhile (keep : α → List α → Bool) (c : Proc α) : Proc (List α) :=
  forRange (chunkWhileBody keep) chunkAfter c []

/-- The body of `Collection.ChunkBy`'s loop, `chunk_by.go:13-22`. The state
is Go's `buf` and `last`: `k := f(v); if len(buf) > 0 && k != last { if
!yield(buf) { return }; buf = buf[:0] }; buf, last = append(buf, v), k`. -/
def chunkByBody [DecidableEq κ] (f : α → κ) (s : List α × κ) (v : α) :
    Ctl (List α) (List α × κ) :=
  if s.1 ≠ [] ∧ f v ≠ s.2 then .emit s.1 (fun b => if b then .cont ([v], f v) else .brk)
  else .cont (s.1 ++ [v], f v)

/-- `Collection.ChunkBy`, `chunk_by.go:7-27`. `last` starts as the zero value
of the key, which is never compared: `buf` is empty then. -/
def chunkBy [DecidableEq κ] [Inhabited κ] (f : α → κ) (c : Proc α) : Proc (List α) :=
  forRange (chunkByBody f) (fun s => chunkAfter s.1) c ([], default)

/-- `Collection.FlatMap` of a function that returns its argument, over
collections made by `Of`, `flat_map.go:7-16`: `for v := range c.Seq() { for
u := range f(v).Seq() { if !yield(u) { return } } }`, where `f(v)` is a slice
that no read of the source counts. It undoes `Chunk`. -/
def flatten (c : Proc (List α)) : Proc α :=
  forRange (fun _ l => Ctl.yieldAll l ()) (fun _ => .done) c ()

end Collect.Proc
