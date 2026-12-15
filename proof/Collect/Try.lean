import Collect.TerminalsLoops

/-!
# The two `Try` types: results that may fail

A `TryCollection[T]` is a sequence of results, `iter.Seq2[T, error]`: each
is a value with a nil error, or an error. The model's result is an
`Except ε α`, with `.ok v` for a value and `.error e` for an error. Go yields
the zero value with an error, and no method reads it, so the model leaves
it out. A `TryKeyedCollection[K, V]` is the same over `Entry[K, V]`, which
is a pair here, as for the earlier keyed methods.

Each Go method is one loop over `iter.Seq2[E, error]` (`mapTry`,
`filterTry`, ...) that both types call. Each definition is that loop
written the same way, with the file and lines it comes from. The keyed
forms are the loop over pairs, with the caller's function of a key and a
value made a function of the pair, as the Go wrappers do.
-/

namespace Collect

variable {ε α β κ : Type}

namespace Proc

/-- `Collection.Try`, `try.go:6-12`:
`for v := range c.Seq() { if !yield(v, nil) { return } }`. -/
def tryOf (c : Proc α) : Proc (Except ε α) :=
  forRange (fun _ v => Ctl.yieldThen (.ok v) ()) (fun _ => .done) c ()

/-- The body of `mapTry`'s loop, `map.go:48-58`: `f` is called on a value
only, and its error takes the place of the value. An error from before is
yielded as it is. -/
def mapTryBody (f : α → Except ε β) (_ : Unit) : Except ε α → Ctl (Except ε β) Unit
  | .error e => Ctl.yieldThen (.error e) ()
  | .ok v => Ctl.yieldThen (f v) ()

/-- `TryCollection.Map`, `map.go:46-61`. -/
def mapTry (f : α → Except ε β) (c : Proc (Except ε α)) : Proc (Except ε β) :=
  forRange (mapTryBody f) (fun _ => .done) c ()

/-- The body of `filterTry`'s loop, `filter.go:46-59`:
`ok, err = keep(e); if err == nil && !ok { continue }`, and then the value
or `keep`'s error is yielded. -/
def filterTryBody (keep : α → Except ε Bool) (_ : Unit) : Except ε α → Ctl (Except ε α) Unit
  | .error e => Ctl.yieldThen (.error e) ()
  | .ok v => match keep v with
    | .error e => Ctl.yieldThen (.error e) ()
    | .ok true => Ctl.yieldThen (.ok v) ()
    | .ok false => .cont ()

/-- `TryCollection.Filter`, `filter.go:44-62`. -/
def filterTry (keep : α → Except ε Bool) (c : Proc (Except ε α)) : Proc (Except ε α) :=
  forRange (filterTryBody keep) (fun _ => .done) c ()

/-- The body of `takeWhileTry`'s loop, `take_while.go:38-53`. An error from
before is yielded, and the loop goes on. An error of `match` is yielded,
and the loop returns whatever `yield` answers:
`if err != nil { yield(zero, err); return }`. -/
def takeWhileTryBody (m : α → Except ε Bool) (_ : Unit) : Except ε α → Ctl (Except ε α) Unit
  | .error e => Ctl.yieldThen (.error e) ()
  | .ok v => match m v with
    | .error e => .emit (.error e) (fun _ => .brk)
    | .ok true => Ctl.yieldThen (.ok v) ()
    | .ok false => .brk

/-- `TryCollection.TakeWhile`, `take_while.go:36-56`. -/
def takeWhileTry (m : α → Except ε Bool) (c : Proc (Except ε α)) : Proc (Except ε α) :=
  forRange (takeWhileTryBody m) (fun _ => .done) c ()

/-- `TryCollection.Take`, `take.go:112-142`: the loop of `Collection.Take`
over the results, values and errors alike, `take.go:12-34`. -/
def takeTry (n : Int) (c : Proc (Except ε α)) : Proc (Except ε α) := take n c

/-- `TryCollection.Skip`, `skip.go:51-64`: the loop of `Collection.Skip`
over the results, `skip.go:6-18`. -/
def skipTry (n : Int) (c : Proc (Except ε α)) : Proc (Except ε α) := skip n c

/-- `TryCollection.SkipErrors`, `skip_errors.go:6-12`:
`if err == nil && !yield(v) { return }`. -/
def skipErrors (c : Proc (Except ε α)) : Proc α :=
  forRange (fun _ r => match r with
    | .ok v => Ctl.yieldThen v ()
    | .error _ => .cont ()) (fun _ => .done) c ()

/-- `TryCollection.Must`, `must.go:7-16`: reading an error panics, from
inside the loop, so the source is not told to stop, as for `MustEnsure`. -/
def must : Proc (Except ε α) → Proc α
  | .done => .done
  | .diverge => .diverge
  | .panic => .panic
  | .read t k => .read t (must k)
  | .emit r k =>
    match r with
    | .ok v => .emit v (fun b => if b then must (k true) else (k false).afterBreak)
    | .error _ => .panic

/-- The errors of a list of results, in order. -/
def errorsOf : List (Except ε α) → List ε
  | [] => []
  | .ok _ :: rs => errorsOf rs
  | .error e :: rs => e :: errorsOf rs

/-- The values half of `PartitionErrors`, `partition_errors.go:32-39`, on
its first read: `split()` reads every result, and the values are yielded
from what it kept, as `Partition`'s halves are. A later read of either half
yields the kept results and reads nothing, which is `Partition`'s state,
`partitionState`, shared with it. -/
def partitionErrorsValues (c : Proc (Except ε α)) : Proc α :=
  readAllThen (fun l => l.filterMap Except.toOption) c

/-- The errors half of `PartitionErrors`, `partition_errors.go:40-47`. -/
def partitionErrorsErrors (c : Proc (Except ε α)) : Proc ε :=
  readAllThen errorsOf c

/-! ### The keyed forms -/

/-- `KeyedCollection.Try`, `try.go:18-24`. -/
def tryOfKV (c : Proc (κ × α)) : Proc (Except ε (κ × α)) := tryOf c

/-- `TryKeyedCollection.Map`, `map.go:36-41`: the key stays with the value
`f` makes, and `f`'s error takes the place of the pair. -/
def mapTryKV (f : κ → α → Except ε β) (c : Proc (Except ε (κ × α))) : Proc (Except ε (κ × β)) :=
  mapTry (fun p => (f p.1 p.2).map (p.1, ·)) c

/-- `TryKeyedCollection.Filter`, `filter.go:36-40`. -/
def filterTryKV (keep : κ → α → Except ε Bool) (c : Proc (Except ε (κ × α))) :
    Proc (Except ε (κ × α)) :=
  filterTry (fun p => keep p.1 p.2) c

/-- `TryKeyedCollection.TakeWhile`, `take_while.go:28-32`. -/
def takeWhileTryKV (m : κ → α → Except ε Bool) (c : Proc (Except ε (κ × α))) :
    Proc (Except ε (κ × α)) :=
  takeWhileTry (fun p => m p.1 p.2) c

/-- `TryKeyedCollection.Keys`, `keys.go:17-19`: `mapTry` of the key. -/
def keysTry (c : Proc (Except ε (κ × α))) : Proc (Except ε κ) := mapTry (fun p => .ok p.1) c

/-- `TryKeyedCollection.Values`, `values.go:16-18`. -/
def valuesTry (c : Proc (Except ε (κ × α))) : Proc (Except ε α) := mapTry (fun p => .ok p.2) c

end Proc

/-! ### The loops that return a value -/

/-- `TryCollection.All`, `all.go:16-23`: it keeps each value, and returns at
the first error. -/
def allTryLoop : Loop (Except ε α) (List α) (Except ε (List α)) :=
  ⟨[], fun buf r => match r with
    | .error e => (false, .ret (.error e))
    | .ok v => (false, .cont (buf ++ [v])), fun buf => .ok buf⟩

/-- `TryCollection.Each`, `each.go:34-44`: it returns an error from before,
and otherwise calls `f`, which the test sees, and returns its error. `none`
is a nil error. -/
def eachTryLoop (f : α → Except ε Unit) : Loop (Except ε α) Unit (Option ε) :=
  ⟨(), fun _ r => match r with
    | .error e => (false, .ret (some e))
    | .ok v => (true, match f v with
      | .error e => .ret (some e)
      | .ok () => .cont ()), fun _ => none⟩

/-- `TryCollection.First`, `first.go:43-53`: it returns at the first result,
a value or an error. -/
def firstTryLoop : Loop (Except ε α) Unit (Except ε (Option α)) :=
  ⟨(), fun _ r => (false, .ret (r.map some)), fun _ => .ok none⟩

/-- `TryCollection.Count`, `count.go:37-46`. -/
def countTryLoop : Loop (Except ε α) Nat (Except ε Nat) :=
  ⟨0, fun n r => match r with
    | .error e => (false, .ret (.error e))
    | .ok _ => (false, .cont (n + 1)), fun n => .ok n⟩

/-- `TryKeyedCollection.ToMap`, `to_map.go:16-23`: the pairs into a map, the
last value of a key winning, as `ToMap` does, and it returns at the first
error. -/
def toMapTryLoop [DecidableEq κ] : Loop (Except ε (κ × α)) (List (κ × α)) (Except ε (List (κ × α))) :=
  ⟨[], fun buf r => match r with
    | .error e => (false, .ret (.error e))
    | .ok p => (false, .cont (buf ++ [p])), fun buf => .ok (collapse buf)⟩

/-- `EagerJoinErrors`, `eager_join_errors.go:28-41`: it reads every result,
and keeps the values and the errors apart. -/
def joinStep (acc : List α × List ε) : Except ε α → List α × List ε
  | .ok v => (acc.1 ++ [v], acc.2)
  | .error e => (acc.1, acc.2 ++ [e])

def eagerJoinErrorsLoop : Loop (Except ε α) (List α × List ε) (List α × List ε) :=
  Loop.foldl ([], []) joinStep false id

/-- `TryCollection.All`. -/
def allTry (c : Proc (Except ε α)) : Tm (Except ε α) (Except ε (List α)) := allTryLoop.run c

/-- `TryCollection.Eager`, `eager.go:33-39`: `All`, and a collection of what
it returned. The keyed form, `eager.go:44-53`, is the same loop over pairs. -/
def eagerTry (c : Proc (Except ε α)) : Tm (Except ε α) (Except ε (List α)) := allTryLoop.run c

def eachTry (f : α → Except ε Unit) (c : Proc (Except ε α)) : Tm (Except ε α) (Option ε) :=
  (eachTryLoop f).run c

def firstTry (c : Proc (Except ε α)) : Tm (Except ε α) (Except ε (Option α)) := firstTryLoop.run c

def countTry (c : Proc (Except ε α)) : Tm (Except ε α) (Except ε Nat) := countTryLoop.run c

def toMapTry [DecidableEq κ] (c : Proc (Except ε (κ × α))) :
    Tm (Except ε (κ × α)) (Except ε (List (κ × α))) :=
  toMapTryLoop.run c

def eagerJoinErrors (c : Proc (Except ε α)) : Tm (Except ε α) (List α × List ε) :=
  eagerJoinErrorsLoop.run c

end Collect
