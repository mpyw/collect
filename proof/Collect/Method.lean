import Collect.Loop

/-!
# The one-to-one and filtering methods

Each definition is the Go loop written the same way, with the file and
lines it comes from. A keyed method is the same loop over `(key, value)`
pairs, since `iter.Seq2[K, V]` calls `yield` with the two where `iter.Seq`
gives one, and a pair is both. The Go code of the keyed methods is a copy
of the other's, so it is the differential test that holds each copy to
these.
-/

namespace Collect.Proc

/-- `Collection.Map`, `map.go:5-11`:
`for v := range c.Seq() { if !yield(f(v)) { return } }`. -/
def map (f : α → β) (c : Proc α) : Proc β :=
  forRange (fun _ v => Ctl.yieldThen (f v) ()) (fun _ => .done) c ()

/-- `Collection.Filter`, `filter.go:5-11`:
`if keep(v) && !yield(v) { return }`. -/
def filter (keep : α → Bool) (c : Proc α) : Proc α :=
  forRange (fun _ v => if keep v then Ctl.yieldThen v () else .cont ()) (fun _ => .done) c ()

/-- `Collection.FilterMap`, `filter_map.go:8-14`:
`if u, ok := f(v); ok && !yield(u) { return }`. Go's `(U, bool)` is an
`Option`: the `U` that comes with false is never read. -/
def filterMap (f : α → Option β) (c : Proc α) : Proc β :=
  forRange (fun _ v => match f v with
    | some u => Ctl.yieldThen u ()
    | none => .cont ()) (fun _ => .done) c ()

/-- `Collection.Reject`, `reject.go:5-7`: `Filter` of the negation. -/
def reject (drop : α → Bool) (c : Proc α) : Proc α :=
  filter (fun v => !drop v) c

/-- `Collection.TakeUntil`, `take_until.go:6-12`:
`if match(v) || !yield(v) { return }`. -/
def takeUntil (m : α → Bool) (c : Proc α) : Proc α :=
  forRange (fun _ v => if m v then .brk else Ctl.yieldThen v ()) (fun _ => .done) c ()

/-- `Collection.TakeWhile`, `take_while.go:5-7`: `TakeUntil` of the
negation. -/
def takeWhile (m : α → Bool) (c : Proc α) : Proc α :=
  takeUntil (fun v => !m v) c

/-- The body of `SkipWhile`'s loop, `skip_while.go:9-11`. The state is Go's
`skipping`, which starts true and once false stays false:
`if skipping = skipping && match(v); !skipping && !yield(v) { return }`. -/
def skipWhileBody (m : α → Bool) (skipping : Bool) (v : α) : Ctl α Bool :=
  if !(skipping && m v) then Ctl.yieldThen v (skipping && m v) else .cont (skipping && m v)

/-- `Collection.SkipWhile`, `skip_while.go:6-14`. -/
def skipWhile (m : α → Bool) (c : Proc α) : Proc α :=
  forRange (skipWhileBody m) (fun _ => .done) c true

/-- `Collection.SkipUntil`, `skip_until.go:4-6`: `SkipWhile` of the
negation. -/
def skipUntil (m : α → Bool) (c : Proc α) : Proc α :=
  skipWhile (fun v => !m v) c

/-- The body of `Skip`'s loop, `skip.go:9-16`. The state is Go's `i`, and a
negative `n` never skips:
`if i < n { i++; continue }; if !yield(v) { return }`. -/
def skipBody (n : Int) (i : Nat) (v : α) : Ctl α Nat :=
  if (i : Int) < n then .cont (i + 1) else Ctl.yieldThen v i

/-- `Collection.Skip`, `skip.go:6-18`. -/
def skip (n : Int) (c : Proc α) : Proc α := forRange (skipBody n) (fun _ => .done) c 0

/-- The body of `Take`'s loop for `n >= 1`, `take.go:27-32`. The state is
Go's `i`: `if !yield(v) { return }; if i++; i == n { return }`. It returns
after the `n`th value is yielded, so it never reads a value past it. -/
def takeBody (n : Nat) (i : Nat) (v : α) : Ctl α Nat :=
  .emit v (fun b => if b then (if i + 1 = n then .brk else .cont (i + 1)) else .brk)

/-- `Collection.Take` for `n >= 1`, `take.go:25-34`. -/
def takeLoop (n : Nat) (c : Proc α) : Proc α := forRange (takeBody n) (fun _ => .done) c 0

/-- `Collection.Take` for `n >= 0`, `take.go:21-34`. `n == 0` returns
before it ranges over anything, so it reads nothing. -/
def takeNat (n : Nat) (c : Proc α) : Proc α :=
  if n = 0 then .done else takeLoop n c

/-- The values `takeLast` yields, `take.go:72-93`: the last `n` of the
values it read. -/
def keepLast (n : Nat) (l : List α) : List α := l.drop (l.length - n)

/-- `yield` each of `l` in order, and return at the first false:
`for _, v := range l { if !yield(v) { return } }`, `take.go:14-18`. -/
def emitAll : List α → Proc α
  | [] => .done
  | v :: vs => .emit v (fun b => if b then emitAll vs else .done)

/-- The body of the loop of `All`, `all.go:8`, which `slices.Collect` runs:
it keeps the value. -/
def readAllBody (buf : List α) (v : α) : Ctl β (List α) := .cont (buf ++ [v])

/-- A method that reads every value of its source before it yields any: its
loop only keeps what it reads, as `All` does, and when the source returns,
it yields `g` of what it kept, with `if !yield(w) { return }` for each.
`takeLast` is one, and so are `Reverse`, `SortFunc` and the others of
`Buffer.lean`: they differ in `g`. -/
def readAllThen (g : List α → List β) (c : Proc α) : Proc β :=
  forRange readAllBody (fun buf => emitAll (g buf)) c []

/-- `Collection.Take` for `n < 0`, `take.go:12-19`. `takeLast` reads every
value and then yields the last `n` of them, and `yield` is called only
after the source returned. The Go code keeps no more than `n` values at a
time, in a ring, and the model keeps them all and drops what the ring
would have: the same values come out, so the differential test is what
holds the ring to this. -/
def takeLast (n : Nat) (c : Proc α) : Proc α := readAllThen (keepLast n) c

/-- `Collection.Take`, `take.go:12-34`. A negative `n` takes the last `-n`
values. `math.MinInt`, whose negation overflows in Go, takes them all, as
`Int.natAbs` of it is more than any list holds. -/
def take (n : Int) (c : Proc α) : Proc α :=
  if n < 0 then takeLast n.natAbs c else takeNat n.toNat c

/-- The body of `Keyed`'s loop, `keyed.go:8-11`. The state is Go's `i`:
`if !yield(i, v) { return }; i++`. -/
def keyedBody (i : Nat) (v : α) : Ctl (Nat × α) Nat := Ctl.yieldThen (i, v) (i + 1)

/-- `Collection.Keyed`, `keyed.go:5-13`. -/
def keyed (c : Proc α) : Proc (Nat × α) := forRange keyedBody (fun _ => .done) c 0

/-- `Collection.KeyBy`, `key_by.go:5-11`: the value with `f(v)` as its key. -/
def keyBy (f : α → κ) (c : Proc α) : Proc (κ × α) := map (fun v => (f v, v)) c

/-- `Collection.MapWithKeys`, `map_with_keys.go:5-11`. -/
def mapWithKeys (f : α → κ × β) (c : Proc α) : Proc (κ × β) := map f c

/-- `KeyedCollection.Keys`, `keys.go:6-12`. -/
def keys (c : Proc (κ × α)) : Proc κ := map Prod.fst c

/-- `KeyedCollection.Values`, `values.go:5-11`. -/
def values (c : Proc (κ × α)) : Proc α := map Prod.snd c

/-- `KeyedCollection.Map`, `map.go:16-24`: the key stays and `f` makes the
value. -/
def mapKV (f : κ → α → β) (c : Proc (κ × α)) : Proc (κ × β) :=
  map (fun p => (p.1, f p.1 p.2)) c

/-- `KeyedCollection.Filter`, `filter.go:16-24`. -/
def filterKV (keep : κ → α → Bool) (c : Proc (κ × α)) : Proc (κ × α) :=
  filter (fun p => keep p.1 p.2) c

/-- `KeyedCollection.FilterMap`, `filter_map.go:20-26`: the key stays with
the value `f` makes. -/
def filterMapKV (f : κ → α → Option β) (c : Proc (κ × α)) : Proc (κ × β) :=
  filterMap (fun p => (f p.1 p.2).map (p.1, ·)) c

end Collect.Proc
