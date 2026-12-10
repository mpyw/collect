import Collect.Buffer

/-!
# The methods that read more than one source

`Concat`, `Zip2` to `Zip5`, `CrossJoin`, `Union`, `Replace`, `Combine` and
`MustCombine` take other collections. Each source is a process of its own,
and its reads carry its number (`Proc.read t`), so a run shows which source
was read when.

| Method | How it reads its sources |
| --- | --- |
| `Concat` | one after the other: a source is read when the one before it returned |
| `Zip2` to `Zip5` | all at once, with `iter.Pull`: one value of each, in order, for each row |
| `CrossJoin` | `other` whole, then the collection |
| `Union`, `Replace` | `other` whole, then the collection |
| `Combine` | when it is called: the keys whole, then the values whole |
| `MustCombine` | the keys as it goes, and the values with `iter.Pull` |

Each definition is the Go loop written the same way, with the file and lines
it comes from. A keyed `Concat` is the same loop over pairs, and its Go code
is a copy of the other's, so the differential test holds each copy to these.
-/

namespace Collect

namespace Proc

/-! ## A loop over a list of sources: `Concat` -/

/-- `Collection.Concat`, `concat.go:7-19`: `for _, source := range sources {
for v := range source.Seq() { if !yield(v) { return } } }`, where `sources`
is the collection and then `others`. A source is read when the one before it
has returned, and a source that does not return is the last one read. -/
def concat : List (Proc α) → Proc α
  | [] => .done
  | c :: cs => forRange (fun _ v => Ctl.yieldThen v ()) (fun _ => concat cs) c ()

/-! ## `iter.Pull`

`iter.Pull(seq)` gives `next` and `stop`. The sequence has not started when
it is pulled: it runs, on `next`, up to its next `yield`, which `next` answers
with the value, or up to its return, which `next` answers with `false`.
`stop` runs the sequence on from the `yield` that it is at, with the answer
false, and waits for it to return. A sequence that has not started, or has
returned, is not run by `stop`. After its return, `next` runs nothing and
answers `false`. -/

/-- What a pulled sequence is: not started, at a `yield` (with what it does
next for each answer), or returned. -/
inductive Pull (α : Type) where
  | fresh : Proc α → Pull α
  | susp : (Bool → Proc α) → Pull α
  | fin : Pull α

/-- Run a sequence up to its next `yield`, and go on with what `next`
answers and the state it leaves the sequence in. A sequence that never
returns, or panics, makes `next` do the same. -/
def pullRun : Proc α → (Option α → Pull α → Proc γ) → Proc γ
  | .done, f => f none .fin
  | .diverge, _ => .diverge
  | .panic, _ => .panic
  | .read t k, f => .read t (pullRun k f)
  | .emit v k, f => f (some v) (.susp k)

/-- `next()`: the sequence goes on from where it is, with `yield` answering
true. -/
def Pull.next : Pull α → (Option α → Pull α → Proc γ) → Proc γ
  | .fresh p, f => pullRun p f
  | .susp k, f => pullRun (k true) f
  | .fin, f => f none .fin

/-- What a sequence does when its `yield` answers false and it is left to
return: it reads on if it wants to, and `yield` answers false again to every
call. Unlike a loop's `afterBreak`, a call of `yield` is not a panic: it is
`iter.Pull`'s `yield`, which answers false once `stop` was called. -/
def drain : Proc α → Proc γ → Proc γ
  | .done, rest => rest
  | .diverge, _ => .diverge
  | .panic, _ => .panic
  | .read t k, rest => .read t (drain k rest)
  | .emit _ k, rest => drain (k false) rest

/-- `stop()`, and then `rest`. -/
def Pull.stop : Pull α → Proc γ → Proc γ
  | .fresh _, rest => rest
  | .susp k, rest => drain (k false) rest
  | .fin, rest => rest

/-- What `next` runs, if there is anything to run. -/
def Pull.resume : Pull α → Option (Proc α)
  | .fresh p => some p
  | .susp k => some (k true)
  | .fin => none

/-- `next()` of each pulled sequence in order, `t, u, v := nextT(), nextU(),
nextV()`: the reads of each come before those of the next. -/
def pullAll : List (Pull α) → (List (Option α) → List (Pull α) → Proc γ) → Proc γ
  | [], f => f [] []
  | p :: ps, f => p.next (fun u p' => pullAll ps (fun us ps' => f (u :: us) (p' :: ps')))

/-- `defer stopT(); defer stopU(); defer stopV()`: deferred calls run last
first, so the last pulled sequence is stopped first, then `rest`. -/
def stopAll : List (Pull α) → Proc γ → Proc γ
  | [], rest => rest
  | p :: ps, rest => stopAll ps (p.stop rest)

/-! ## `Zip2` to `Zip5` -/

/-- The loop of `Collection.Zip2`, `zip2.go:13-26`, and of `Zip3` to `Zip5`
(`zip3.go:12-28`, `zip4.go:12-31`, `zip5.go:12-34`), which are the same loop
with more sources. A row is the values, and the zero value `default` for a
source that has returned. The loop goes on while some source gives a value.

The loop pulls the sources in order, so the first one that has not returned
is the one the model recurses on, `driver`: the sources before it have
returned and give the zero value, which is `pad` of them. `ps` are the
sources after it, and `tail` is the loop for them once the driver returns. -/
def zipDrive [Inhabited α] (pad : Nat) (tail : List (Pull α) → Proc (List α))
    (ps : List (Pull α)) : Proc α → Proc (List α)
  | .done => tail ps
  | .diverge => .diverge
  | .panic => .panic
  | .read t k => .read t (zipDrive pad tail ps k)
  | .emit v k =>
    pullAll ps (fun us ps' =>
      .emit (List.replicate pad default ++ v :: us.map (·.getD default)) (fun b =>
        if b then zipDrive pad tail ps' (k true) else stopAll ps' (drain (k false) .done)))

/-- The loop for `n` sources, the first `pad` of which have returned, in the
state `ps`: the first one that has not is the driver. -/
def zipTail [Inhabited α] (pad : Nat) : Nat → List (Pull α) → Proc (List α)
  | 0, _ => .done
  | _ + 1, [] => .done
  | n + 1, p :: ps =>
    match p.resume with
    | none => zipTail (pad + 1) n ps
    | some d => zipDrive pad (fun ps' => zipTail (pad + 1) n ps') ps d

/-- `c.Zip2(other)`, `c.Zip3(us, vs)`, `c.Zip4(us, vs, ws)` and
`c.Zip5(us, vs, ws, xs)`: a row of one value of each source. -/
def zip [Inhabited α] (cs : List (Proc α)) : Proc (List α) :=
  zipTail 0 cs.length (cs.map Pull.fresh)

/-! ## `CrossJoin`, `Union` and `Replace`: `other` first -/

/-- The loop of `All`, `all.go:8`, which `slices.Collect` runs, and then
`after` of what it kept: `readAllThen` for a method that goes on to do more
than yield the list. -/
def readAllDo (after : List α → Proc β) (c : Proc α) : Proc β :=
  forRange readAllBody after c []

/-- `Collection.CrossJoin`, `cross_join.go:7-22`: `others := other.All()`,
`if len(others) == 0 { return }`, and then `for t := range c.Seq() { for _, u
:= range others { if !yield(Z{t, u}) { return } } }`. `other` is read whole
before the first row, and `c` is not read at all if `other` is empty. -/
def crossJoin (c : Proc α) (other : Proc β) : Proc (α × β) :=
  readAllDo (fun others =>
    if others = [] then .done
    else forRange (fun _ t => Ctl.yieldAll (others.map (fun u => (t, u))) ()) (fun _ => .done) c ())
    other

/-- What the first loop of `Union` and `Replace` does with a pair of `other`,
`union.go:15-22`: a key that `other` has had before keeps its place and takes
the new value (`vs[i] = v`), and a new key goes last. -/
def upsert [DecidableEq κ] (acc : List (κ × α)) (k : κ) (v : α) : List (κ × α) :=
  if acc.any (fun e => e.1 = k) then acc.map (fun e => if e.1 = k then (k, v) else e)
  else acc ++ [(k, v)]

/-- The pairs of `other` that no pair of the collection had the key of,
which the last loop of `Union` and `Replace` yields (`!used[i]`):
`seen` is the keys of the collection. -/
def unseen [DecidableEq κ] (acc : List (κ × α)) (seen : List κ) : List (κ × α) :=
  acc.filter (fun e => !seen.contains e.1)

/-- `KeyedCollection.Union`, `union.go:7-38`: `other` whole into `ks` and
`vs`, then the collection's pairs as they come, and then the pairs of
`other` whose key the collection did not have. -/
def union [DecidableEq κ] (c other : Proc (κ × α)) : Proc (κ × α) :=
  forRange (fun acc p => Ctl.cont (upsert acc p.1 p.2))
    (fun acc =>
      forRange (fun seen p => Ctl.yieldThen p (p.1 :: seen))
        (fun seen => emitAll (unseen acc seen)) c [])
    other []

/-- The value of `other` for a key, `replace.go:27-30`: `index[k]` and
`vs[i]`. -/
def lookupKey [DecidableEq κ] (acc : List (κ × α)) (k : κ) : Option α :=
  (acc.find? (fun e => e.1 = k)).map (·.2)

/-- `KeyedCollection.Replace`, `replace.go:7-38`: as `Union`, but a pair of
the collection whose key `other` has is yielded with `other`'s value. -/
def replace [DecidableEq κ] (c other : Proc (κ × α)) : Proc (κ × α) :=
  forRange (fun acc p => Ctl.cont (upsert acc p.1 p.2))
    (fun acc =>
      forRange (fun seen p =>
          Ctl.yieldThen (p.1, (lookupKey acc p.1).getD p.2) (p.1 :: seen))
        (fun seen => emitAll (unseen acc seen)) c [])
    other []

/-! ## A source that closes -/

/-- A source that reads once after `yield` returned false, as one does that
closes what it reads before it returns. `Zip` and `MustCombine` stop the
sources they pulled, which is invisible when a source returns at once, so the
differential test uses this source to see it. The read is of the number `t`. -/
def closeWith (t : Nat) : Proc α → Proc α
  | .done => .done
  | .diverge => .diverge
  | .panic => .panic
  | .read s k => .read s (closeWith t k)
  | .emit v k => .emit v (fun b => if b then closeWith t (k true) else .read t .done)

/-! ## `MustCombine` -/

/-- What a loop does after its body returned false, `afterBreak`, and then
`rest`. -/
def afterBreakThen : Proc α → Proc β → Proc β
  | .done, rest => rest
  | .diverge, _ => .diverge
  | .panic, _ => .panic
  | .read t k, rest => .read t (afterBreakThen k rest)
  | .emit _ _, _ => .panic

/-- The loop of `MustCombine`, `must_combine.go:13-28`, with `pv` the pulled
`values`: `for k := range keys.Seq() { v, ok := next(); if !ok { panic } ; if
!yield(k, v) { return } }`, and then `if _, ok := next(); ok { panic }`. The
panic is `ErrLengthMismatch`, and `defer stop()` runs on every way out of it:
`pv'.stop` is what runs, and then the panic goes on. -/
def mustCombineLoop : Pull α → Proc κ → Proc (κ × α)
  | pv, .done =>
    pv.next (fun u pv' => match u with
      | none => .done
      | some _ => pv'.stop .panic)
  | _, .diverge => .diverge
  | pv, .panic => pv.stop .panic
  | pv, .read t k => .read t (mustCombineLoop pv k)
  | pv, .emit key k =>
    pv.next (fun u pv' => match u with
      | none => pv'.stop .panic
      | some v =>
        .emit (key, v) (fun b =>
          if b then mustCombineLoop pv' (k true)
          else afterBreakThen (k false) (pv'.stop .done)))

/-- `MustCombine(keys, values)`, `must_combine.go:12-29`. -/
def mustCombine (keys : Proc κ) (vals : Proc α) : Proc (κ × α) :=
  mustCombineLoop (.fresh vals) keys

end Proc

open Proc

theorem readAllThen_eq_readAllDo (g : List α → List β) (c : Proc α) :
    readAllThen g c = readAllDo (fun buf => emitAll (g buf)) c := rfl

end Collect
