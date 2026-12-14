import Collect.TerminalsLoops

/-!
# The wrapper methods and the group methods that were left

The methods here are small loops over a source, or a call of a method that is
modelled already:

| Methods | What they are |
| --- | --- |
| `WhereInBy`, `WhereNotInBy`, `WhereBetweenBy`, `WhereNotBetweenBy`, `Except` | `Filter` or `Reject` of a test on the key |
| `TapEach`, `FlipBy`, `Entries` | `Map` of a function that changes the value, the pair or nothing |
| `WhereInstanceOf` | a loop that yields the values that are of the type |
| `FlatMap` | a loop in a loop |
| `Only`, `DuplicatesBy`, `Nth`, `Sliding` | a loop that carries a state: the keys wanted, the keys seen, a position, a window |
| `ForPage` | `Slice` of an offset that `forPageOffset` computes with no overflow |
| `When`, `Unless`, `Pipe`, `PipeThrough` | a call of the function that was given, which is the method |

Each definition is the Go loop written the same way, with the file and lines
it comes from, as `Method.lean` does. The functions of the caller are pure
functions of the value, and a keyed method is the same loop over pairs.
-/

namespace Collect.Proc

variable {α β γ κ ε ρ : Type}

/-! ## Filters in disguise -/

/-- `Collection.WhereInBy`, `where_in_by.go:5-11`: `Filter` of
"`f(v)` is one of `keys`". -/
def whereInBy [DecidableEq κ] (f : α → κ) (keys : List κ) (c : Proc α) : Proc α :=
  filter (fun v => decide (f v ∈ keys)) c

/-- `KeyedCollection.WhereInBy`, `where_in_by.go:21-27`. -/
def whereInByKV [DecidableEq ε] (f : κ → α → ε) (keys : List ε) (c : Proc (κ × α)) :
    Proc (κ × α) :=
  filterKV (fun k v => decide (f k v ∈ keys)) c

/-- `Collection.WhereNotInBy`, `where_not_in_by.go:8-17`: `Reject` of
"`f(v)` is one of `keys`". -/
def whereNotInBy [DecidableEq κ] (f : α → κ) (keys : List κ) (c : Proc α) : Proc α :=
  reject (fun v => decide (f v ∈ keys)) c

/-- `KeyedCollection.WhereNotInBy`, `where_not_in_by.go:21-30`. -/
def whereNotInByKV [DecidableEq ε] (f : κ → α → ε) (keys : List ε) (c : Proc (κ × α)) :
    Proc (κ × α) :=
  reject (fun p => decide (f p.1 p.2 ∈ keys)) c

/-- `Collection.WhereBetweenBy`, `where_between_by.go:8-13`: `Filter` of
`low <= f(v) && f(v) <= high`, which is `cmp.Compare` for an integer. -/
def whereBetweenBy (f : α → Int) (low high : Int) (c : Proc α) : Proc α :=
  filter (fun v => decide (low ≤ f v) && decide (f v ≤ high)) c

/-- `KeyedCollection.WhereBetweenBy`, `where_between_by.go:19-24`. -/
def whereBetweenByKV (f : κ → α → Int) (low high : Int) (c : Proc (κ × α)) : Proc (κ × α) :=
  filterKV (fun k v => decide (low ≤ f k v) && decide (f k v ≤ high)) c

/-- `Collection.WhereNotBetweenBy`, `where_not_between_by.go:8-13`: `Reject`
of the same test. -/
def whereNotBetweenBy (f : α → Int) (low high : Int) (c : Proc α) : Proc α :=
  reject (fun v => decide (low ≤ f v) && decide (f v ≤ high)) c

/-- `KeyedCollection.WhereNotBetweenBy`, `where_not_between_by.go:19-24`. -/
def whereNotBetweenByKV (f : κ → α → Int) (low high : Int) (c : Proc (κ × α)) :
    Proc (κ × α) :=
  reject (fun p => decide (low ≤ f p.1 p.2) && decide (f p.1 p.2 ≤ high)) c

/-- `KeyedCollection.Except`, `except.go:5-14`: `Reject` of the pairs whose
key is one of `keys`. -/
def except [DecidableEq κ] (keys : List κ) (c : Proc (κ × α)) : Proc (κ × α) :=
  reject (fun p => decide (p.1 ∈ keys)) c

/-! ## `Map` of the value, the pair or nothing -/

/-- `Collection.TapEach`, `tap_each.go:5-10`: `Map` of a function that calls
`f(v)` and returns `v`. The call of `f` is not an event of the model: it comes
right before the `yield` of the value, so the calls are the values yielded
(`tapEach_calls`). -/
def tapEach (c : Proc α) : Proc α := map id c

/-- `KeyedCollection.TapEach`, `tap_each.go:14-19`. -/
def tapEachKV (c : Proc (κ × α)) : Proc (κ × α) := mapKV (fun _ v => v) c

/-- `KeyedCollection.FlipBy`, `flip_by.go:9-17`: the pair `(f(v), k)` for
each pair `(k, v)`. -/
def flipBy (f : α → ε) (c : Proc (κ × α)) : Proc (ε × κ) := map (fun p => (f p.2, p.1)) c

/-- `Collection.Entries`, `entries.go:8-17`: the index and the value, as the
pair that `Entry[int, T]` is. The loop is `Keyed`'s. -/
def entries (c : Proc α) : Proc (Nat × α) := forRange keyedBody (fun _ => .done) c 0

/-- `KeyedCollection.Entries`, `entries.go:23-29`: each pair as an `Entry`. -/
def entriesKV (c : Proc (κ × α)) : Proc (κ × α) := map id c

/-! ## `WhereInstanceOf` and `FlatMap` -/

/-- The body of `Collection.WhereInstanceOf`'s loop, `where_instance_of.go:9-14`.
`as v` is `some u` when `v` is a `U`: `if u, ok := any(v).(U); ok &&
!yield(u) { return }`. -/
def whereInstanceOfBody (as : α → Option β) (v : α) : Ctl β Unit :=
  match as v with
  | some u => Ctl.yieldThen u ()
  | none => .cont ()

/-- `Collection.WhereInstanceOf`, `where_instance_of.go:7-17`. -/
def whereInstanceOf (as : α → Option β) (c : Proc α) : Proc β :=
  forRange (fun _ v => whereInstanceOfBody as v) (fun _ => .done) c ()

/-- The body of `KeyedCollection.WhereInstanceOf`'s loop,
`where_instance_of.go:25-30`: the pair keeps its key. -/
def whereInstanceOfBodyKV (as : α → Option β) (p : κ × α) : Ctl (κ × β) Unit :=
  match as p.2 with
  | some u => Ctl.yieldThen (p.1, u) ()
  | none => .cont ()

/-- `KeyedCollection.WhereInstanceOf`, `where_instance_of.go:22-33`. -/
def whereInstanceOfKV (as : α → Option β) (c : Proc (κ × α)) : Proc (κ × β) :=
  forRange (fun _ p => whereInstanceOfBodyKV as p) (fun _ => .done) c ()

/-- `Collection.FlatMap`, `flat_map.go:7-16`: `for v := range c.Seq() { for u
:= range f(v).Seq() { if !yield(u) { return } } }`, where `f(v)` is a
collection over a slice, so that no read of the source is made inside it. -/
def flatMap (f : α → List β) (c : Proc α) : Proc β :=
  forRange (fun _ v => Ctl.yieldAll (f v) ()) (fun _ => .done) c ()

/-- `KeyedCollection.FlatMap`, `flat_map.go:23-33`. -/
def flatMapKV (f : κ → α → List (ε × β)) (c : Proc (κ × α)) : Proc (ε × β) :=
  forRange (fun _ p => Ctl.yieldAll (f p.1 p.2) ()) (fun _ => .done) c ()

/-! ## `Only`, `DuplicatesBy`, `Nth` and `Sliding` -/

/-- The body of `Only`'s loop, `only.go:21-32`. The state is Go's `wanted`,
the keys not yet found: `if k not in wanted { continue }; if !yield(k, v) {
return }; if delete(wanted, k); len(wanted) == 0 { return }`. -/
def onlyBody [DecidableEq κ] (wanted : List κ) (p : κ × α) : Ctl (κ × α) (List κ) :=
  if p.1 ∈ wanted then
    .emit p (fun b =>
      if b then (if wanted.filter (fun x => x != p.1) = [] then .brk
        else .cont (wanted.filter (fun x => x != p.1)))
      else .brk)
  else .cont wanted

/-- `KeyedCollection.Only`, `only.go:12-35`. `wanted` is the set of `keys`,
which the model keeps as the list, since removing a key removes every copy of
it, and no keys is a return before the first read. -/
def only [DecidableEq κ] (keys : List κ) (c : Proc (κ × α)) : Proc (κ × α) :=
  if keys = [] then .done else forRange onlyBody (fun _ => .done) c keys

/-- The body of `Collection.DuplicatesBy`'s loop, `duplicates_by.go:9-18`. The
state is Go's `seen`: `if k not in seen { seen[k] = {}; continue }; if
!yield(k) { return }`. -/
def duplicatesByBody [DecidableEq κ] (f : α → κ) (seen : List κ) (v : α) :
    Ctl κ (List κ) :=
  if f v ∈ seen then Ctl.yieldThen (f v) seen else .cont (f v :: seen)

/-- `Collection.DuplicatesBy`, `duplicates_by.go:7-21`. -/
def duplicatesBy [DecidableEq κ] (f : α → κ) (c : Proc α) : Proc κ :=
  forRange (duplicatesByBody f) (fun _ => .done) c []

/-- The body of `KeyedCollection.DuplicatesBy`'s loop,
`duplicates_by.go:30-39`: the pair's own key goes with `f`'s. -/
def duplicatesByBodyKV [DecidableEq ε] (f : κ → α → ε) (seen : List ε) (p : κ × α) :
    Ctl (κ × ε) (List ε) :=
  if f p.1 p.2 ∈ seen then Ctl.yieldThen (p.1, f p.1 p.2) seen
  else .cont (f p.1 p.2 :: seen)

/-- `KeyedCollection.DuplicatesBy`, `duplicates_by.go:27-43`. -/
def duplicatesByKV [DecidableEq ε] (f : κ → α → ε) (c : Proc (κ × α)) : Proc (κ × ε) :=
  forRange (duplicatesByBodyKV f) (fun _ => .done) c []

/-- What `Nth` starts from, `nth.go:10-13` and `nth.go:28-31`: `Skip(offset)`,
and for a negative `offset` `Take(offset)`, the last `-offset` values. -/
def nthSource (offset : Int) (c : Proc α) : Proc α :=
  if offset < 0 then take offset c else skip offset c

/-- `Collection.Nth`, `nth.go:6-18`, for `step >= 1`:
`from.Keyed().Filter(i%step == 0).Values()`. -/
def nth (step : Nat) (offset : Int) (c : Proc α) : Proc α :=
  values (filterKV (fun i _ => decide (i % step = 0)) (keyed (nthSource offset c)))

/-- The body of `KeyedCollection.Nth`'s loop, `nth.go:33-39`. The state is
Go's `i`: `if i%step == 0 && !yield(k, v) { return }; i++`. -/
def nthBodyKV (step : Nat) (i : Nat) (p : κ × α) : Ctl (κ × α) Nat :=
  if i % step = 0 then Ctl.yieldThen p (i + 1) else .cont (i + 1)

/-- `KeyedCollection.Nth`, `nth.go:22-41`, for `step >= 1`. -/
def nthKV (step : Nat) (offset : Int) (c : Proc (κ × α)) : Proc (κ × α) :=
  forRange (nthBodyKV step) (fun _ => .done) (nthSource offset c) 0

/-- `Nth` with a step under 1 panics when it is called (`nth.go:8-10`,
`nth.go:24-26`), before a read is asked of anything: `none` is that panic. -/
def nthCall (step : Int) (offset : Int) (c : Proc α) : Option (Proc α) :=
  if step < 1 then none else some (nth step.toNat offset c)

/-- `KeyedCollection.Nth`, with the panic. -/
def nthCallKV (step : Int) (offset : Int) (c : Proc (κ × α)) : Option (Proc (κ × α)) :=
  if step < 1 then none else some (nthKV step.toNat offset c)

/-- The body of `Sliding`'s loop, `sliding.go:15-32`. The state is Go's
`window` and `skip`: a value is skipped while `skip > 0`; otherwise it joins
the window, and a full window is yielded, after which `step >= size` empties
the window and skips `step - size` values, and a smaller `step` drops its
first `step` values. -/
def slidingBody (size step : Nat) (s : List α × Nat) (v : α) : Ctl (List α) (List α × Nat) :=
  if s.2 > 0 then .cont (s.1, s.2 - 1)
  else if (s.1 ++ [v]).length < size then .cont (s.1 ++ [v], 0)
  else .emit (s.1 ++ [v]) (fun b =>
    if b then (if size ≤ step then .cont ([], step - size) else .cont ((s.1 ++ [v]).drop step, 0))
    else .brk)

/-- `Collection.Sliding`, `sliding.go:11-37`, for `size >= 1` and `step >= 1`.
A window is a collection over a copy of the values, so it does not change
when the loop goes on. -/
def sliding (size step : Nat) (c : Proc α) : Proc (List α) :=
  forRange (slidingBody size step) (fun _ => .done) c ([], 0)

/-- `KeyedCollection.Sliding`, `sliding.go:44-72`: the same loop over pairs, in
two slices that are cloned for each window. -/
def slidingKV (size step : Nat) (c : Proc (κ × α)) : Proc (List (κ × α)) := sliding size step c

/-- `Sliding` with a size or step under 1 panics when it is called
(`sliding.go:12-14`, `sliding.go:45-47`): `none` is that panic. -/
def slidingCall (size step : Int) (c : Proc α) : Option (Proc (List α)) :=
  if size < 1 ∨ step < 1 then none else some (sliding size.toNat step.toNat c)

/-! ## `ForPage` -/

/-- Go's `int`, 64 bits: the value that `x` wraps to. -/
def wrap64 (x : Int) : Int := (x + 2 ^ 63) % 2 ^ 64 - 2 ^ 63

/-- `math.MaxInt`. -/
def maxInt : Int := 2 ^ 63 - 1

/-- `forPageOffset`, `for_page.go:25-43`: `max(0, (page-1)*perPage)`, with a
product past `math.MaxInt` as `math.MaxInt`. The two negations and `page-1` wrap
as Go's do, and the code says where. -/
def forPageOffset (page perPage : Int) : Int :=
  if page = 1 ∨ perPage = 0 then 0
  else if decide (page < 1) != decide (perPage < 0) then 0
  else
    let a0 := wrap64 (page - 1)
    let a := if page < 1 then (if page = -2 ^ 63 ∨ wrap64 (-a0) < 0 then maxInt else wrap64 (-a0)) else a0
    let b := if page < 1 then (if wrap64 (-perPage) < 0 then maxInt else wrap64 (-perPage)) else perPage
    if a > maxInt / b then maxInt else wrap64 (a * b)

/-- `Collection.ForPage`, `for_page.go:11-13`, and the keyed one,
`for_page.go:17-19`: `Slice(forPageOffset(page, perPage), perPage)`. -/
def forPage (page perPage : Int) (c : Proc α) : Proc α := slice (forPageOffset page perPage) perPage c

/-! ## `When`, `Unless`, `Pipe` and `PipeThrough` -/

/-- `When`, `when.go:6-11`: `f(c)` if `cond`, and `c` if not. -/
def whenIf (cond : Bool) (f : Proc α → Proc α) (c : Proc α) : Proc α := if cond then f c else c

/-- `Unless`, `unless.go:6-8`: `When` of the negation. -/
def unlessIf (cond : Bool) (f : Proc α → Proc α) (c : Proc α) : Proc α := whenIf (!cond) f c

/-- `PipeThrough`, `pipe_through.go:5-10`: each of `fs` in turn. -/
def pipeThrough (fs : List (Proc α → Proc α)) (c : Proc α) : Proc α :=
  fs.foldl (fun c f => f c) c

/-- `Pipe`, `pipe.go:5-7`: what `f` returns for the collection. -/
def pipe (f : Proc α → ρ) (c : Proc α) : ρ := f c

end Collect.Proc
