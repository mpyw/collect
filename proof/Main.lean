import Lean.Data.Json
import Collect

/-!
The model as a program, for the differential test in the Go package.
Each line on stdin is a JSON object that describes one run of a chain:
the source, the methods applied to it, and the consumer. Each line on
stdout is what the run did, as the consumer and the source saw it.

A run is `{"fn": "run", ...}`. Its fields:

| Field | Meaning |
| --- | --- |
| `world` | `seq` (a `Collection[int]`), `seq2` (a `KeyedCollection[int, int]`), or `adapt` (a `Collection[int]` turned keyed by `adapter`) |
| `source` | `{"kind": "list", "items": [...], "limit": n}` or `{"kind": "endless", "start": s, "step": d, "limit": n}` |
| `adapter` | for `adapt`: `keyed`, `keyBy` with `f`, or `mapWithKeys` with `k` and `f` |
| `ops` | the methods, in order |
| `end` | for `seq2` and `adapt`: `pairs`, `keys` or `values` |
| `after` | for `end` of `keys` or `values`: methods of `Collection[int]` applied to what `Keys()` or `Values()` returns |
| `group` | instead of `end`: a method that cuts the chain into groups, `chunk`, `chunkWhile`, `chunkBy`, `splitIn` or `split`, with its `n`, `keep` or `f`, and `sel` for pairs |
| `flatten` | after `group`: `FlatMap` of the identity, which undoes the cut |
| `stop` | the consumer stops at this value, counting from 0, or never when null |

A run of `{"world": "multi", ...}` is a method over several sources, each
with its own number (its position in `sources`), its own `limit`, the `ops`
applied to it, and `closing` for a source that reads once more after `yield`
returned false. `method` is `concat`, `concatKeyed`, `zip`, `crossJoin`,
`union`, `replace`, `combine`, `mustCombine`, or one of the set operations
(`diffBy`, `intersectBy`, `diffFunc`, `intersectFunc` of two `Collection[int]`,
and `diffByKeyed`, `intersectByKeyed`, `diffFuncKeyed`, `intersectFuncKeyed`,
`diffKeys`, `intersectKeys`, `diffAssocBy`, `intersectAssocBy` of two
`KeyedCollection[int, int]`, the first source being the collection and the
second `other`; `keyfn` is the function `f` of the ones that take one, and
`eq` the equality of the `Func` ones), and the request's own `ops` apply to
what it returns, where that is a `Collection[int]` or a
`KeyedCollection[int, int]`.

A run of `{"world": "groups", ...}` is one of the group methods, `Shuffle`,
`Eager`, `Ensure`, `MustEnsure` or `RandomN` (`method`), on a `Collection[int]`
or, with `keyed`, a `KeyedCollection[int, int]`. `key` and `val` are the
functions of the generator, `sel` what a keyed function reads of the pair,
`n` the count of `RandomN`, and `strFrom` the position from which an endless
source of `Ensure` gives strings (a list gives them as JSON strings). Its
answer has a `result` as well: the values of the source that `Shuffle` and
`RandomN` choose from, which the Go side checks what it yields against.

A run of `{"world": "terminals", ...}` is a method that returns a value
(`method`), on a `Collection[int]` or, with `keyed`, a `KeyedCollection[int, int]`.
There is no consumer. `arg` is the predicate or function, `sel` what a keyed one
reads of the pair, and `initial`, `precision`, `sep`, `glue`, `finalGlue`, `key`,
`keys`, `badMod` and `keyShapes` are the other arguments of the methods that
take them. An event is `r<t>` for a read and `c:<v>` for a call of the caller's
function with `v`, and the answer has a `result`: what the method returned as a
string, a float as its bits, and for `random` the values it may choose from.

A run of `{"world": "wrappers", ...}` is one of `WhereInBy`, `WhereNotInBy`,
`WhereBetweenBy`, `WhereNotBetweenBy`, `Except`, `Only`, `TapEach`, `FlipBy`, `Entries`,
`WhereInstanceOf`, `FlatMap`, `ForPage`, `Nth`, `Sliding`, `DuplicatesBy`, `When`, `Unless`,
`Pipe` and `PipeThrough` (`method`), on a `Collection[int]` or, with `keyed`, a
`KeyedCollection[int, int]`. `key` is the function of the generator and `sel` what a keyed one
reads of the pair, `keys`, `low`, `high`, `fan`, `step`, `offset`, `size` and `cond` the other
arguments, `page` and `perPage` an integer written as a string, `ops` the methods that `When`,
`Unless` and `PipeThrough` apply, and `pipe` the function of `Pipe`. The call of the function
of `TapEach` is an event, `c:<v>`, right before the `yield` of `v`: it is not in the model, and
is placed there by `tapEach_calls`. A run that is `Nth` or `Sliding` of a step or size under 1 is
`callpanicked`.

A request of `{"fn": "laravel", ...}` asks the port of Laravel's LazyCollection,
`Collect.Laravel`, what Laravel does, for the oracle test in `internal/laraveloracle`. Its
fields are `oracle_test.go`'s `request`, and its answer that test's `answer`.

The answer is `{"events": [...], "outcome": ..., "built": n}`. An event is
`"r<t>"` for a read of the source numbered `t` and `"y:v:t"` or `"y:v:f"` for a call of
`yield` with `v`, which the consumer answered true or false. A pair is
written `k,v`, a group `[a,b]` or `[k,v;k,v]`. `built` is what calling the
methods read. The outcome is `returned`, `diverged`, `panicked`, or
`callpanicked` for a call that panics before any read, as `Chunk(0)` does.
-/

open Lean (Json)
open Collect

/-- A function of the generator: it is Go's `x + c`, `x * c`, `-x`, `x % m`,
or `g(f(x))` of two of them, which is what a law that fuses two methods needs
for the function of the fused one. -/
inductive Fn where
  | id | add (c : Int) | mul (c : Int) | neg | rem (m : Nat)
  | comp (g f : Fn)

def Fn.eval : Fn → Int → Int
  | .id, x => x
  | .add c, x => x + c
  | .mul c, x => x * c
  | .neg, x => -x
  | .rem m, x => Int.tmod x m
  | .comp g f, x => g.eval (f.eval x)

/-- What a predicate of the generator says of an integer: it may combine two
(`and`, `or`) or ask another of what a function makes (`after p f` is Go's
`p(f(x))`). -/
inductive Pred where
  | tt | ff
  | lt (t : Int) | gt (t : Int)
  | rem (m : Nat) (r : Int)
  | not (p : Pred)
  | and (p q : Pred) | or (p q : Pred)
  | after (p : Pred) (f : Fn)

def Pred.eval : Pred → Int → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .lt t, x => decide (x < t)
  | .gt t, x => decide (x > t)
  | .rem m r, x => Int.tmod x m == r
  | .not p, x => !p.eval x
  | .and p q, x => p.eval x && q.eval x
  | .or p q, x => p.eval x || q.eval x
  | .after p f, x => p.eval (f.eval x)

/-- What `ChunkWhile` asks of a value and the run so far, in the generator:
Go's `keep(v, chunk)`. -/
inductive Keep where
  | always | never | ascending | shorter (k : Nat) | sumBelow (t : Int) | sameParity

def Keep.eval : Keep → Int → List Int → Bool
  | .always, _, _ => true
  | .never, _, _ => false
  | .ascending, v, buf => decide (v ≥ buf.getLast?.getD v)
  | .shorter k, _, buf => decide (buf.length < k)
  | .sumBelow t, v, buf => decide (buf.foldl (· + ·) 0 + v ≤ t)
  | .sameParity, v, buf => decide (Int.tmod v 2 = Int.tmod (buf.headD 0) 2)

partial def fnOf (j : Json) : Except String Fn := do
  match (← j.getObjValAs? String "f") with
  | "id" => pure .id
  | "add" => pure (.add (← j.getObjValAs? Int "c"))
  | "mul" => pure (.mul (← j.getObjValAs? Int "c"))
  | "neg" => pure .neg
  | "rem" => pure (.rem (← j.getObjValAs? Nat "m"))
  | "comp" => pure (.comp (← fnOf (← j.getObjVal? "outer")) (← fnOf (← j.getObjVal? "inner")))
  | other => throw s!"unknown function {other}"

partial def predOf (j : Json) : Except String Pred := do
  match (← j.getObjValAs? String "p") with
  | "true" => pure .tt
  | "false" => pure .ff
  | "lt" => pure (.lt (← j.getObjValAs? Int "t"))
  | "gt" => pure (.gt (← j.getObjValAs? Int "t"))
  | "rem" => pure (.rem (← j.getObjValAs? Nat "m") (← j.getObjValAs? Int "r"))
  | "not" => pure (.not (← predOf (← j.getObjVal? "q")))
  | "and" => pure (.and (← predOf (← j.getObjVal? "a")) (← predOf (← j.getObjVal? "b")))
  | "or" => pure (.or (← predOf (← j.getObjVal? "a")) (← predOf (← j.getObjVal? "b")))
  | "after" => pure (.after (← predOf (← j.getObjVal? "q")) (← fnOf (← j.getObjVal? "fn")))
  | other => throw s!"unknown predicate {other}"

def keepOf (j : Json) : Except String Keep := do
  match (← j.getObjValAs? String "keep") with
  | "always" => pure .always
  | "never" => pure .never
  | "ascending" => pure .ascending
  | "shorter" => pure (.shorter (← j.getObjValAs? Nat "k"))
  | "sumBelow" => pure (.sumBelow (← j.getObjValAs? Int "t"))
  | "sameParity" => pure .sameParity
  | other => throw s!"unknown keep {other}"

/-- What a function of a keyed method reads of the pair. -/
def selOf (j : Json) : Except String ((Int × Int) → Int) :=
  match j.getObjValAs? String "sel" with
  | .ok "key" => pure (·.1)
  | .ok "value" => pure (·.2)
  | .ok "sum" => pure (fun p => p.1 + p.2)
  | .ok other => throw s!"unknown selector {other}"
  | .error _ => throw "a keyed method needs a selector"

/-- A method, from its JSON. `pred` and `fn` say how a function of the
generator becomes the function of the method: the identity for a
collection, and a read of the pair for a keyed collection, whose `Map` keeps
the key. -/
def opOf (pred : Json → Pred → Except String (α → Bool))
    (fn : Json → Fn → Except String (α → α))
    (key : Json → Fn → Except String (α → Int)) (fill : Json → Except String α)
    (j : Json) : Except String (Op α) := do
  let p := fun (_ : Unit) => do pred j (← predOf (← j.getObjVal? "arg"))
  let k := fun (_ : Unit) => do key j (← fnOf (← j.getObjVal? "arg"))
  match (← j.getObjValAs? String "op") with
  | "map" => pure (.map (← fn j (← fnOf (← j.getObjVal? "arg"))))
  | "filter" => pure (.filter (← p ()))
  | "filterMap" =>
    let keep ← p ()
    let f ← fn j (← fnOf (← j.getObjVal? "fn"))
    pure (.filterMap (fun x => if keep x then some (f x) else none))
  | "reject" => pure (.reject (← p ()))
  | "take" => pure (.take (← j.getObjValAs? Int "n"))
  | "skip" => pure (.skip (← j.getObjValAs? Int "n"))
  | "takeWhile" => pure (.takeWhile (← p ()))
  | "takeUntil" => pure (.takeUntil (← p ()))
  | "skipWhile" => pure (.skipWhile (← p ()))
  | "skipUntil" => pure (.skipUntil (← p ()))
  | "reverse" => pure .reverse
  | "sortBy" => pure (.sortBy (← k ()))
  | "sortByDesc" => pure (.sortByDesc (← k ()))
  | "uniqueBy" => pure (.uniqueBy (← k ()))
  | "multiply" => pure (.multiply (← j.getObjValAs? Int "n"))
  | "pad" => pure (.pad (← j.getObjValAs? Int "size") (← fill j))
  | "slice" => pure (.slice (← j.getObjValAs? Int "offset") (← j.getObjValAs? Int "length"))
  | other => throw s!"unknown method {other}"

def intOp : Json → Except String (Op Int) :=
  opOf (fun _ p => pure p.eval) (fun _ f => pure f.eval) (fun _ f => pure f.eval)
    (fun j => j.getObjValAs? Int "fill")

/-- `Pad` has no keyed form: a value it adds has no key. -/
def pairOp : Json → Except String (Op (Int × Int)) :=
  opOf (fun j p => do let s ← selOf j; pure fun x => p.eval (s x))
    (fun j f => do let s ← selOf j; pure fun x => (x.1, f.eval (s x)))
    (fun j f => do let s ← selOf j; pure fun x => f.eval (s x))
    (fun _ => throw "Pad has no keyed form")

def opsOf (op : Json → Except String (Op α)) (j : Json) : Except String (List (Op α)) := do
  (← j.getObjValAs? (Array Json) "ops").toList.mapM op

/-- The source `s`, numbered `tag`, with its `limit` of reads: after that
many a source that has more is cut, and the run diverges. -/
def sourceFrom (tag : Nat) (s : Json) (item : Nat → Int → α) (listItem : Json → Except String α) :
    Except String (Proc α) := do
  let limit ← s.getObjValAs? Nat "limit"
  match (← s.getObjValAs? String "kind") with
  | "list" =>
    let items ← (← s.getObjValAs? (Array Json) "items").toList.mapM listItem
    pure (stream tag (fun i => items[i]?) limit 0)
  | "endless" =>
    let start ← s.getObjValAs? Int "start"
    let step ← s.getObjValAs? Int "step"
    pure (stream tag (fun i => some (item i (start + step * i))) limit 0)
  | other => throw s!"unknown source {other}"

def sourceOf (j : Json) (item : Nat → Int → α) (listItem : Json → Except String α) :
    Except String (Proc α) := do
  sourceFrom 0 (← j.getObjVal? "source") item listItem

def pairOfJson (j : Json) : Except String (Int × Int) := do
  let a ← j.getArr?
  match a.toList with
  | [k, v] => pure (← k.getInt?, ← v.getInt?)
  | _ => throw "a pair has a key and a value"

def showEvent (fmt : α → String) : Event α → String
  | .read t => s!"r{t}"
  | .yield v b => s!"y:{fmt v}:{if b then "t" else "f"}"

def showPair (p : Int × Int) : String := s!"{p.1},{p.2}"

def outcomeName : Outcome → String
  | .returned => "returned"
  | .diverged => "diverged"
  | .panicked => "panicked"

def answer (fmt : α → String) (r : List (Event α) × Outcome) (built : Nat) : Json :=
  Json.mkObj [
    ("events", Json.arr (r.1.map (fun e => Json.str (showEvent fmt e))).toArray),
    ("outcome", Json.str (outcomeName r.2)),
    ("built", Json.num built)]

/-- The consumer answers true to every value but the `stop`th. -/
def consumerOf (j : Json) : Except String (Nat → Bool) :=
  match j.getObjVal? "stop" with
  | .ok .null => pure Proc.allTrue
  | .ok v => do pure (Proc.stopAt (← v.getNat?))
  | .error _ => pure Proc.allTrue

def showList (fmt : α → String) (sep : String) (l : List α) : String :=
  "[" ++ sep.intercalate (l.map fmt) ++ "]"

/-- A method that panics when it is called, before any read: there is no run
to log, and the reads are those of the chain it was called on. -/
def callPanicked (built : Nat) : Json :=
  Json.mkObj [("events", Json.arr #[]), ("outcome", Json.str "callpanicked"), ("built", Json.num built)]

/-- The method at the end of a chain that cuts it into groups (`group`), and
then, if `flatten`, `FlatMap` of the identity over the groups. `sel` reads
the number that a function of the generator looks at in a value. -/
def groupEnd (fmt : α → String) (sep : String) (sel : α → Int) (j : Json) (c : Proc α)
    (a : Nat → Bool) (built : Nat) : Except String Json := do
  let g ← j.getObjVal? "group"
  let flat := (j.getObjValAs? Bool "flatten").toOption.getD false
  let finish (p : Proc (List α)) : Json :=
    if flat then answer fmt ((Proc.flatten p).trace a) built
    else answer (showList fmt sep) (p.trace a) built
  let cut (p : Option (Proc (List α))) : Json := match p with
    | none => callPanicked built
    | some p => finish p
  match (← g.getObjValAs? String "kind") with
  | "chunk" => pure (cut (Proc.chunk (← g.getObjValAs? Int "n") c))
  | "chunkWhile" =>
    let keep ← keepOf g
    pure (finish (Proc.chunkWhile (fun v buf => keep.eval (sel v) (buf.map sel)) c))
  | "chunkBy" =>
    let f ← fnOf (← g.getObjVal? "f")
    pure (finish (Proc.chunkBy (fun v => f.eval (sel v)) c))
  | "splitIn" => pure (cut (Proc.splitInCall (← g.getObjValAs? Int "n") c))
  | "split" => pure (cut (Proc.splitCall (← g.getObjValAs? Int "n") c))
  | other => throw s!"unknown group {other}"

/-- The methods that follow `Keys()` or `Values()`, when the request has
`after`. -/
def afterOps (j : Json) : Except String (List (Op Int)) :=
  match j.getObjVal? "after" with
  | .ok v => do (← v.getArr?).toList.mapM intOp
  | .error _ => pure []

def endOf (j : Json) (c : Proc (Int × Int)) (a : Nat → Bool) (built : Nat) : Except String Json := do
  match (← j.getObjValAs? String "end") with
  | "pairs" => pure (answer showPair (c.trace a) built)
  | "keys" => pure (answer toString ((chain (← afterOps j) (Proc.keys c)).trace a) built)
  | "values" => pure (answer toString ((chain (← afterOps j) (Proc.values c)).trace a) built)
  | other => throw s!"unknown end {other}"

/-- The end of a chain of pairs: a method that cuts it into groups, or its
pairs, keys or values. -/
def finishKeyed (j : Json) (c : Proc (Int × Int)) (a : Nat → Bool) (built : Nat) :
    Except String Json := do
  match j.getObjVal? "group" with
  | .ok g => groupEnd showPair ";" (← selOf g) j c a built
  | .error _ => endOf j c a built

/-- The sources of a multi-source run, numbered by their position, each
with the methods applied to it, and `closing` for one that reads once more
after `yield` returned false. -/
def multiSources (j : Json) (item : Nat → Int → α) (listItem : Json → Except String α)
    (op : Json → Except String (Op α)) : Except String (List (Proc α)) := do
  let srcs ← j.getObjValAs? (Array Json) "sources"
  srcs.toList.zipIdx.mapM fun (s, i) => do
    let src ← sourceFrom i s item listItem
    let closing := (s.getObjValAs? Bool "closing").toOption.getD false
    pure (chain (← opsOf op s) (if closing then Proc.closeWith i src else src))

def showRow (l : List Int) : String := ",".intercalate (l.map toString)

/-- What the model says of a run of `p` that follows a call that read `call`. -/
def answerAfter (fmt : α → String) (call : List (Event α)) (r : List (Event α) × Outcome)
    (built : Nat) : Json :=
  answer fmt (call ++ r.1, r.2) built

/-- The equality of `DiffFunc` and `IntersectFunc`, in the generator: Go's
`eq(a, b)`, which is asymmetric for `lt`. -/
def eqOf (j : Json) : Except String (Int → Int → Bool) := do
  match (← j.getObjValAs? String "eq") with
  | "eq" => pure fun a b => decide (a = b)
  | "sameParity" => pure fun a b => Int.tmod a 2 == Int.tmod b 2
  | "lt" => pure fun a b => decide (a < b)
  | "always" => pure fun _ _ => true
  | "never" => pure fun _ _ => false
  | other => throw s!"unknown equality {other}"

def keyFnOf (j : Json) : Except String (Int → Int) := do
  pure (← fnOf (← j.getObjVal? "keyfn")).eval

def runMulti (j : Json) (a : Nat → Bool) : Except String Json := do
  let ints := multiSources j (fun _ v => v) (·.getInt?) intOp
  let pairs := multiSources j (fun i v => ((i : Int) % 3, v)) pairOfJson pairOp
  let two {β : Type} (l : List β) : Except String (β × β) :=
    match l with
    | [x, y] => pure (x, y)
    | _ => throw "this method takes two sources"
  match (← j.getObjValAs? String "method") with
  | "concat" =>
    let c := chain (← opsOf intOp j) (Proc.concat (← ints))
    pure (answer toString (c.trace a) 0)
  | "concatKeyed" =>
    let c := chain (← opsOf pairOp j) (Proc.concat (← pairs))
    pure (answer showPair (c.trace a) 0)
  | "zip" => pure (answer showRow ((Proc.zip (← ints)).trace a) 0)
  | "crossJoin" =>
    let (c, o) ← two (← ints)
    pure (answer showPair ((Proc.crossJoin c o).trace a) 0)
  | "union" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair ((chain (← opsOf pairOp j) (Proc.union c o)).trace a) 0)
  | "replace" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair ((chain (← opsOf pairOp j) (Proc.replace c o)).trace a) 0)
  | "mustCombine" =>
    let (k, v) ← two (← ints)
    pure (answer showPair ((chain (← opsOf pairOp j) (Proc.mustCombine k v)).trace a) 0)
  | "combine" =>
    let (k, v) ← two (← ints)
    let call := combineCall k v
    match call.final with
    | .returned c =>
      pure (answerAfter showPair call.events ((chain (← opsOf pairOp j) c).trace a) call.reads)
    | .diverged => pure (answerAfter showPair call.events ([], .diverged) call.reads)
    | .panicked => pure (answerAfter showPair call.events ([], .panicked) call.reads)
    | .err =>
      pure (Json.mkObj [("events", Json.arr (call.events.map
        (fun e => Json.str (showEvent showPair e))).toArray),
        ("outcome", Json.str "callerror"), ("built", Json.num call.reads)])
  | "diffBy" =>
    let (c, o) ← two (← ints)
    pure (answer toString ((chain (← opsOf intOp j) (Proc.diffBy (← keyFnOf j) c o)).trace a) 0)
  | "intersectBy" =>
    let (c, o) ← two (← ints)
    pure (answer toString ((chain (← opsOf intOp j) (Proc.intersectBy (← keyFnOf j) c o)).trace a) 0)
  | "diffFunc" =>
    let (c, o) ← two (← ints)
    pure (answer toString ((chain (← opsOf intOp j) (Proc.diffFunc (← eqOf j) c o)).trace a) 0)
  | "intersectFunc" =>
    let (c, o) ← two (← ints)
    pure (answer toString ((chain (← opsOf intOp j) (Proc.intersectFunc (← eqOf j) c o)).trace a) 0)
  | "diffByKeyed" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair ((chain (← opsOf pairOp j) (Proc.diffByKeyed (← keyFnOf j) c o)).trace a) 0)
  | "intersectByKeyed" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair
      ((chain (← opsOf pairOp j) (Proc.intersectByKeyed (← keyFnOf j) c o)).trace a) 0)
  | "diffFuncKeyed" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair ((chain (← opsOf pairOp j) (Proc.diffFuncKeyed (← eqOf j) c o)).trace a) 0)
  | "intersectFuncKeyed" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair
      ((chain (← opsOf pairOp j) (Proc.intersectFuncKeyed (← eqOf j) c o)).trace a) 0)
  | "diffKeys" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair ((chain (← opsOf pairOp j) (Proc.diffKeys c o)).trace a) 0)
  | "intersectKeys" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair ((chain (← opsOf pairOp j) (Proc.intersectKeys c o)).trace a) 0)
  | "diffAssocBy" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair ((chain (← opsOf pairOp j) (Proc.diffAssocBy (← keyFnOf j) c o)).trace a) 0)
  | "intersectAssocBy" =>
    let (c, o) ← two (← pairs)
    pure (answer showPair
      ((chain (← opsOf pairOp j) (Proc.intersectAssocBy (← keyFnOf j) c o)).trace a) 0)
  | other => throw s!"unknown method {other}"

/-! ## The group methods, `Shuffle`, `Eager`, `Ensure`, `MustEnsure` and `RandomN`

`Shuffle` and `RandomN` are random in Go. The model takes the identity order
for `Shuffle` and the first `n` positions for `RandomN`, so the reads, the
number of values yielded and the outcome are the model's, and what the values
are is the Go side's to check against `result` (a permutation, a sublist). -/

/-- An item of the source of `Ensure`: an integer, or a string that holds
one, which is not an `int`. -/
def flagged (j : Json) : Except String (Int × Bool) :=
  match j with
  | .str s =>
    match s.toInt? with
    | some v => pure (v, true)
    | none => throw "a string item holds an integer"
  | other => do pure (← other.getInt?, false)

def flaggedPair (j : Json) : Except String (Int × (Int × Bool)) := do
  match (← j.getArr?).toList with
  | [k, v] => pure (← k.getInt?, ← flagged v)
  | _ => throw "a pair has a key and a value"

/-- `Ensure[int]` of an `any`: a string is not an `int`. -/
def asInt (p : Int × Bool) : Option Int := if p.2 then none else some p.1

def closeIf (closing : Bool) (p : Proc α) : Proc α := if closing then Proc.closeWith 0 p else p

def showGroup (fmt : α → String) (sep : String) (g : Int × List α) : String :=
  s!"{g.1}={showList fmt sep g.2}"

def showCount (g : Int × Nat) : String := s!"{g.1}={g.2}"

def showResult (fmt : α → String) (l : List α) : String := " ".intercalate (l.map fmt)

/-- The answer of a run that ends in a `result`, after a call that read
`pre`. -/
def answerResult (fmt : α → String) (pre : List (Event α)) (r : List (Event α) × Outcome)
    (built : Nat) (result : String) : Json :=
  Json.mkObj [
    ("events", Json.arr ((pre ++ r.1).map (fun e => Json.str (showEvent fmt e))).toArray),
    ("outcome", Json.str (outcomeName r.2)),
    ("built", Json.num built),
    ("result", Json.str result)]

/-- A method that reads when it is called: its reads, and then the run of the
collection it returned. A call that returns an error ends there. -/
def callAnswer (fmt : α → String) (call : Call α) (a : Nat → Bool) (result : String) : Json :=
  match call.final with
  | .returned c => answerResult fmt call.events (c.trace a) call.reads result
  | .diverged => answerResult fmt call.events ([], .diverged) call.reads result
  | .panicked => answerResult fmt call.events ([], .panicked) call.reads result
  | .err =>
    Json.mkObj [
      ("events", Json.arr (call.events.map (fun e => Json.str (showEvent fmt e))).toArray),
      ("outcome", Json.str "callerror"),
      ("built", Json.num call.reads),
      ("result", Json.str result)]

def runGroups (j : Json) (a : Nat → Bool) : Except String Json := do
  let keyed := (j.getObjValAs? Bool "keyed").toOption.getD false
  let closing := (j.getObjValAs? Bool "closing").toOption.getD false
  let strFrom := (j.getObjValAs? Int "strFrom").toOption.getD (-1)
  let s ← j.getObjVal? "source"
  let intSrc := fun (_ : Unit) => do
    pure (closeIf closing (← sourceFrom 0 s (fun _ v => v) (·.getInt?)))
  let pairSrc := fun (_ : Unit) => do
    pure (closeIf closing (← sourceFrom 0 s (fun i v => ((i : Int) % 3, v)) pairOfJson))
  let strSrc := fun (_ : Unit) => do
    pure (closeIf closing (← sourceFrom 0 s
      (fun i v => (v, decide (0 ≤ strFrom ∧ strFrom ≤ (i : Int)))) flagged))
  let strPairSrc := fun (_ : Unit) => do
    pure (closeIf closing (← sourceFrom 0 s
      (fun i v => ((i : Int) % 3, (v, decide (0 ≤ strFrom ∧ strFrom ≤ (i : Int))))) flaggedPair))
  let keyFn := fun (_ : Unit) => do pure (← fnOf (← j.getObjVal? "key")).eval
  let valFn := fun (_ : Unit) => do pure (← fnOf (← j.getObjVal? "val")).eval
  match (← j.getObjValAs? String "method") with
  | "groupBy" =>
    let f ← keyFn ()
    if keyed then
      let sl ← selOf j
      let c := Proc.groupByKeyed (fun k v => f (sl (k, v))) (← pairSrc ())
      pure (answerResult (showGroup showPair ";") [] (c.trace a) 0 "")
    else
      let c := Proc.groupBy f (← intSrc ())
      pure (answerResult (showGroup toString ",") [] (c.trace a) 0 "")
  | "mapToGroups" =>
    let f ← keyFn ()
    let g ← valFn ()
    if keyed then
      let sl ← selOf j
      let c := Proc.mapToGroupsKeyed (fun k v => (f (sl (k, v)), g (sl (k, v)))) (← pairSrc ())
      pure (answerResult (showGroup toString ",") [] (c.trace a) 0 "")
    else
      let c := Proc.mapToGroups (fun v => (f v, g v)) (← intSrc ())
      pure (answerResult (showGroup toString ",") [] (c.trace a) 0 "")
  | "countBy" =>
    let f ← keyFn ()
    if keyed then
      let sl ← selOf j
      let c := Proc.countByKeyed (fun k v => f (sl (k, v))) (← pairSrc ())
      pure (answerResult showCount [] (c.trace a) 0 "")
    else
      let c := Proc.countBy f (← intSrc ())
      pure (answerResult showCount [] (c.trace a) 0 "")
  | "modeBy" =>
    let f ← keyFn ()
    if keyed then
      let sl ← selOf j
      let c := Proc.modeByKeyed (fun k v => f (sl (k, v))) (← pairSrc ())
      pure (answerResult toString [] (c.trace a) 0 "")
    else
      let c := Proc.modeBy f (← intSrc ())
      pure (answerResult toString [] (c.trace a) 0 "")
  | "shuffle" =>
    if keyed then
      let src ← pairSrc ()
      pure (answerResult showPair [] ((Proc.shuffle id src).trace a) 0 (showResult showPair src.out))
    else
      let src ← intSrc ()
      pure (answerResult toString [] ((Proc.shuffle id src).trace a) 0 (showResult toString src.out))
  | "eager" =>
    if keyed then pure (callAnswer showPair (eager (← pairSrc ())) a "")
    else pure (callAnswer toString (eager (← intSrc ())) a "")
  | "ensure" =>
    if keyed then pure (callAnswer showPair (ensure (valueAs asInt) (← strPairSrc ())) a "")
    else pure (callAnswer toString (ensure asInt (← strSrc ())) a "")
  | "mustEnsure" =>
    if keyed then
      let c := Proc.mustEnsure (valueAs asInt) (← strPairSrc ())
      pure (answerResult showPair [] (c.trace a) 0 "")
    else
      let c := Proc.mustEnsure asInt (← strSrc ())
      pure (answerResult toString [] (c.trace a) 0 "")
  | "randomN" =>
    let n ← j.getObjValAs? Int "n"
    let pick := fun (_ : Nat) => List.range n.toNat
    if keyed then
      let src ← pairSrc ()
      pure (callAnswer showPair (randomN n pick src) a (showResult showPair src.out))
    else
      let src ← intSrc ()
      pure (callAnswer toString (randomN n pick src) a (showResult toString src.out))
  | other => throw s!"unknown method {other}"

/-! ## The world `sources` -/

/-- An integer written as a JSON string: a 64-bit value does not fit a JSON
number that Go and Lean both read exactly. -/
def bigOf (j : Json) (k : String) : Except String Int := do
  let s ← j.getObjValAs? String k
  match s.toInt? with
  | some v => pure v
  | none => throw s!"{k} is not an integer: {s}"

/-- The consumer of each run, from `stops`: null takes everything. -/
def stopsOf (j : Json) : Except String (List (Nat → Bool)) := do
  (← j.getObjValAs? (Array Json) "stops").toList.mapM fun v =>
    match v with
    | .null => pure Proc.allTrue
    | v => do pure (Proc.stopAt (← v.getNat?))

/-- The answer for a collection that is run more than once: the events of
each run, with `|` between runs, and the outcomes joined by commas. -/
def runsAnswer (fmt : α → String) (rs : List (List (Event α) × Outcome)) : Json :=
  let evs := ((rs.map fun r => r.1.map (showEvent fmt)).intersperse ["|"]).flatten
  Json.mkObj [
    ("events", Json.arr (evs.map Json.str).toArray),
    ("outcome", Json.str (",".intercalate (rs.map fun r => outcomeName r.2))),
    ("built", Json.num 0)]

/-- The elements of the array of a slice before run `k`: the slice's own,
with the writes that the caller made before each run so far. -/
def storeOf (items : List Int) (muts : List (List (Nat × Int))) : Proc.Store Int :=
  fun k => (muts.take k).foldl (fun l m => m.foldl (fun l p => l.set p.1 p.2) l) items

def mutsOf (j : Json) : Except String (List (List (Nat × Int))) := do
  (← j.getObjValAs? (Array Json) "muts").toList.mapM fun run => do
    (← run.getArr?).toList.mapM fun p => do
      match (← p.getArr?).toList with
      | [i, v] => pure (← i.getNat?, ← v.getInt?)
      | _ => throw "a write has an index and a value"

def intTyOf : String → Except String IntTy
  | "int" | "int64" => pure (IntTy.signed 64)
  | "int32" => pure (IntTy.signed 32)
  | "int16" => pure (IntTy.signed 16)
  | "int8" => pure (IntTy.signed 8)
  | "uint" | "uint64" | "uintptr" => pure (IntTy.unsigned 64)
  | "uint32" => pure (IntTy.unsigned 32)
  | "uint16" => pure (IntTy.unsigned 16)
  | "uint8" => pure (IntTy.unsigned 8)
  | other => throw s!"unknown integer type {other}"

/-- `Range` and `RangeStep` of a float: the numbers are written as the bits of
the float, since a decimal does not carry a NaN or the sign of a zero. -/
def floatRange {F : Type} (O : Proc.FOps F) (ofBits : Nat → F) (bits : F → Nat) (j : Json)
    (a : Nat → Bool) : Except String Json := do
  let fuel ← j.getObjValAs? Nat "limit"
  let x ← pure (ofBits (← bigOf j "from").toNat)
  let y ← pure (ofBits (← bigOf j "to").toNat)
  let step ← match (← j.getObjValAs? String "method") with
    | "range" => pure (O.ofNat 1)
    | _ => pure (ofBits (← bigOf j "step").toNat)
  match Proc.floatStep O fuel x y step with
  | none => pure (callPanicked 0)
  | some p => pure (answer (fun v => toString (bits v)) (p.trace a) 0)

def runSources (j : Json) (a : Nat → Bool) : Except String Json := do
  let method ← j.getObjValAs? String "method"
  match method with
  | "of" | "fromSlice" =>
    let items ← (← j.getObjValAs? (Array Json) "items").toList.mapM (·.getInt?)
    let store := storeOf items (← mutsOf j)
    let stops ← stopsOf j
    let runs := stops.zipIdx.map fun (c, k) =>
      ((if method = "of" then Proc.ofAt store (k + 1) else Proc.fromSliceAt store (k + 1)).trace c)
    pure (runsAnswer toString runs)
  | "fromSeq" | "fromSeqNil" | "zero" =>
    let keyed := (j.getObjValAs? Bool "keyed").toOption.getD false
    let nilSeq := method != "fromSeq"
    if keyed then
      let src ← sourceOf j (fun i v => ((i : Int) % 3, v)) pairOfJson
      let c : Proc.Coll (Int × Int) := if nilSeq then none else some src
      pure (answer showPair ((Proc.fromSeq c).seq.trace a) 0)
    else
      let src ← sourceOf j (fun _ v => v) (·.getInt?)
      let c : Proc.Coll Int := if nilSeq then none else some src
      pure (answer toString ((Proc.fromSeq c).seq.trace a) 0)
  | "fromEntries" =>
    let src ← sourceOf j (fun i v => ((i : Int) % 3, v)) pairOfJson
    pure (answer showPair ((Proc.fromEntries src).trace a) 0)
  | "fromMap" =>
    let pairs ← (← j.getObjValAs? (Array Json) "pairs").toList.mapM pairOfJson
    let stops ← stopsOf j
    pure (runsAnswer showPair (stops.map fun c => (Proc.fromMap pairs).trace c))
  | "range" | "rangeStep" =>
    let ty ← j.getObjValAs? String "ty"
    match ty with
    | "float64" =>
      floatRange Proc.FOps.f64 (fun n => Float.ofBits (UInt64.ofNat n)) (fun x => x.toBits.toNat) j a
    | "float32" =>
      floatRange Proc.FOps.f32 (fun n => Float32.ofBits (UInt32.ofNat n)) (fun x => x.toBits.toNat) j a
    | _ =>
      let T ← intTyOf ty
      let fuel ← j.getObjValAs? Nat "limit"
      let x ← bigOf j "from"
      let y ← bigOf j "to"
      let step ← if method = "range" then pure 1 else bigOf j "step"
      match Proc.rangeStep T fuel x y step with
      | none => pure (callPanicked 0)
      | some p => pure (answer toString (p.trace a) 0)
  | "times" =>
    let n ← bigOf j "n"
    let f ← fnOf (← j.getObjVal? "fun")
    let fuel ← j.getObjValAs? Nat "limit"
    pure (answer toString ((Proc.times fuel n f.eval).trace a) 0)
  | other => throw s!"unknown method {other}"

/-! ## The world `state` -/

/-- A run of a collection that keeps state: which of the two results it reads,
for `Partition`, and where its consumer stops. -/
def stateRunsOf (j : Json) : Except String (List (Bool × (Nat → Bool))) := do
  (← j.getObjValAs? (Array Json) "runs").toList.mapM fun r => do
    let stop ← match r.getObjVal? "stop" with
      | .ok .null => pure Proc.allTrue
      | .ok v => do pure (Proc.stopAt (← v.getNat?))
      | .error _ => pure Proc.allTrue
    pure ((r.getObjValAs? Bool "which").toOption.getD true, stop)

def runState (j : Json) : Except String Json := do
  let keyed := (j.getObjValAs? Bool "keyed").toOption.getD false
  let closing := (j.getObjValAs? Bool "closing").toOption.getD false
  let runs ← stateRunsOf j
  let s ← j.getObjVal? "source"
  match (← j.getObjValAs? String "method") with
  | "remember" =>
    let as := runs.map (·.2)
    if keyed then
      let src ← sourceFrom 0 s (fun i v => ((i : Int) % 3, v)) pairOfJson
      pure (runsAnswer showPair (Proc.rememberRuns (closeIf closing src) 0 as))
    else
      let src ← sourceFrom 0 s (fun _ v => v) (·.getInt?)
      pure (runsAnswer toString (Proc.rememberRuns (closeIf closing src) 0 as))
  | "partition" =>
    let p ← predOf (← j.getObjVal? "pred")
    if keyed then
      let sl ← selOf j
      let src ← sourceFrom 0 s (fun i v => ((i : Int) % 3, v)) pairOfJson
      pure (runsAnswer showPair
        (Proc.partitionRuns (fun x => p.eval (sl x)) (closeIf closing src) false runs))
    else
      let src ← sourceFrom 0 s (fun _ v => v) (·.getInt?)
      pure (runsAnswer toString (Proc.partitionRuns p.eval (closeIf closing src) false runs))
  | other => throw s!"unknown method {other}"


/-! ## The world `terminals` -/

/-- The events of a call of a terminal method, in order: `r<t>` for a read
of the source numbered `t`, and `c:<v>` for a call of the caller's function
with `v`. -/
def tmEvents (fmt : α → String) : Tm α ρ → List String
  | .ret _ => []
  | .read t k => s!"r{t}" :: tmEvents fmt k
  | .call v k => s!"c:{fmt v}" :: tmEvents fmt k
  | .diverge => []
  | .panic => []

def tmAnswer (fmt : α → String) (res : ρ → String) (m : Tm α ρ) : Json :=
  let (outcome, result) := match m.final with
    | .ret r => ("returned", res r)
    | .diverged => ("diverged", "")
    | .panicked => ("panicked", "")
  Json.mkObj [
    ("events", Json.arr ((tmEvents fmt m).map Json.str).toArray),
    ("outcome", Json.str outcome), ("built", Json.num 0), ("result", Json.str result)]

def optS (fmt : α → String) : Option α → String
  | some v => fmt v
  | none => "none"

def boolS (b : Bool) : String := if b then "true" else "false"

def floatS (f : Float) : String := toString f.toBits

def jsonS : JsonR → String
  | .doc s => s
  | .err => "error"

def soleS (fmt : α → String) : SoleR α → String
  | .found v => fmt v
  | .notFound => "notfound"
  | .multiple => "multiple"

/-- The methods that a `Collection` and a `KeyedCollection` both have, over
the values `c`, which are integers or pairs. `pr` and `fn` are what the
generator's predicate and function make of a value. -/
def runCommon (j : Json) (fmt : α → String) (pr : Json → Except String (α → Bool))
    (fn : Json → Except String (α → Int)) (c : Proc α) : Except String Json := do
  let arg := fun (_ : Unit) => j.getObjVal? "arg"
  let p := fun (_ : Unit) => do pr (← arg ())
  let f := fun (_ : Unit) => do fn (← arg ())
  let sep := (j.getObjValAs? String "sep").toOption.getD ""
  match (← j.getObjValAs? String "method") with
  | "first" => pure (tmAnswer fmt (optS fmt) (first c))
  | "mustFirst" => pure (tmAnswer fmt fmt (mustFirst c))
  | "last" => pure (tmAnswer fmt (optS fmt) (last c))
  | "mustLast" => pure (tmAnswer fmt fmt (mustLast c))
  | "count" => pure (tmAnswer fmt toString (count c))
  | "isEmpty" => pure (tmAnswer fmt boolS (isEmpty c))
  | "isNotEmpty" => pure (tmAnswer fmt boolS (isNotEmpty c))
  | "each" => pure (tmAnswer fmt (fun _ => "") (each c))
  | "firstWhere" => pure (tmAnswer fmt (optS fmt) (firstWhere (← p ()) c))
  | "contains" => pure (tmAnswer fmt boolS (contains (← p ()) c))
  | "doesntContain" => pure (tmAnswer fmt boolS (doesntContain (← p ()) c))
  | "every" => pure (tmAnswer fmt boolS (every (← p ()) c))
  | "hasMany" => pure (tmAnswer fmt boolS (hasMany c))
  | "hasSole" => pure (tmAnswer fmt boolS (hasSole c))
  | "sole" => pure (tmAnswer fmt (soleS fmt) (sole c))
  | "mustSole" => pure (tmAnswer fmt fmt (mustSole c))
  | "after" => pure (tmAnswer fmt (optS fmt) (after (← p ()) c))
  | "before" => pure (tmAnswer fmt (optS fmt) (before (← p ()) c))
  | "sumBy" => pure (tmAnswer fmt toString (sumBy (← f ()) c))
  | "reduce" =>
    let g ← f ()
    let initial ← j.getObjValAs? Int "initial"
    pure (tmAnswer fmt toString (reduce (fun (acc : Int) v => acc * 2 + g v) initial c))
  | "avgBy" =>
    let g ← f ()
    pure (tmAnswer fmt (optS floatS) (avgBy (fun v => Float.ofInt (g v)) c))
  | "percentage" =>
    let precision ← j.getObjValAs? Int "precision"
    pure (tmAnswer fmt (optS floatS) (percentage (← p ()) precision c))
  | "maxBy" => pure (tmAnswer fmt (optS toString) (maxBy (← f ()) c))
  | "minBy" => pure (tmAnswer fmt (optS toString) (minBy (← f ()) c))
  | "medianBy" => pure (tmAnswer fmt (optS floatS) (medianBy (← f ()) c))
  | "implodeBy" =>
    let g ← f ()
    pure (tmAnswer fmt id (implodeBy (fun v => toString (g v)) sep c))
  | "joinBy" =>
    let g ← f ()
    pure (tmAnswer fmt id (joinBy (fun v => toString (g v)) sep c))
  | "joinFinalBy" =>
    let g ← f ()
    let glue ← j.getObjValAs? String "glue"
    let finalGlue ← j.getObjValAs? String "finalGlue"
    pure (tmAnswer fmt id (joinFinalBy (fun v => toString (g v)) glue finalGlue c))
  | "random" =>
    -- Random is not compared: the answer lists the values it may choose
    -- from, and the events of its run are exact.
    let m := random (fun _ => 0) c
    pure (tmAnswer fmt (fun r => match r with
      | none => "none"
      | some _ => "some:" ++ " ".intercalate (c.out.map fmt)) m)
  | other => throw s!"unknown method {other}"

/-- What a key of the JSON test is named, by its shape: a string, a number,
a boolean, and the two that are not a name (an array, `null`). -/
def keyName (shapes : List Int) (k : Int) : Option String :=
  match shapes.getD (k.toNat % 4) 0 with
  | 0 => some s!"\"k{k}\""
  | 1 => some s!"\"{k}\""
  | 2 => some (if k % 2 = 0 then "\"true\"" else "\"false\"")
  | _ => none

def badEnc (m : Int) (v : Int) : Option String :=
  if m ≠ 0 ∧ Int.tmod v m = 0 then none else some (toString v)

def showMap (m : List (Int × Int)) : String :=
  " ".intercalate (((m.mergeSort (fun a b => decide (a.1 ≤ b.1)))).map fun p => s!"{p.1}={p.2}")

def runTerminals (j : Json) : Except String Json := do
  let keyed := (j.getObjValAs? Bool "keyed").toOption.getD false
  let closing := (j.getObjValAs? Bool "closing").toOption.getD false
  let s ← j.getObjVal? "source"
  let method ← j.getObjValAs? String "method"
  let badMod := (j.getObjValAs? Int "badMod").toOption.getD 0
  let shapes := match j.getObjVal? "keyShapes" with
    | .ok (.arr a) => a.toList.map fun x => (x.getInt?.toOption.getD 0)
    | _ => []
  if !keyed then
    let c := closeIf closing (← sourceFrom 0 s (fun _ v => v) (·.getInt?))
    match method with
    | "all" => pure (tmAnswer toString (fun l => " ".intercalate (l.map toString)) (all c))
    | "search" =>
      let p ← predOf (← j.getObjVal? "arg")
      pure (tmAnswer toString (optS toString) (search p.eval c))
    | "marshalJSONTo" =>
      pure (tmAnswer toString jsonS (marshalArray (badEnc badMod) c))
    | _ => runCommon j toString (fun a => do pure (← predOf a).eval) (fun a => do pure (← fnOf a).eval) c
  else
    let c := closeIf closing (← sourceFrom 0 s (fun i v => ((i : Int) % 3, v)) pairOfJson)
    let sl ← selOf j
    let kp := fun (a : Json) => do
      let p ← predOf a
      pure (fun (x : Int × Int) => p.eval (sl x))
    let kf := fun (a : Json) => do
      let f ← fnOf a
      pure (fun (x : Int × Int) => f.eval (sl x))
    match method with
    | "search" =>
      let p ← kp (← j.getObjVal? "arg")
      pure (tmAnswer showPair (optS toString) (searchKey p c))
    | "get" =>
      let k ← j.getObjValAs? Int "key"
      pure (tmAnswer showPair (optS toString) (get k c))
    | "mustGet" =>
      let k ← j.getObjValAs? Int "key"
      pure (tmAnswer showPair toString (mustGet k c))
    | "has" | "hasAny" =>
      let keys := ((j.getObjValAs? (Array Json) "keys").toOption.getD #[]).toList.filterMap (·.getInt?.toOption)
      if method == "has" then pure (tmAnswer showPair boolS (has keys c))
      else pure (tmAnswer showPair boolS (hasAny keys c))
    | "toMap" => pure (tmAnswer showPair showMap (toMap c))
    | "marshalJSONTo" =>
      pure (tmAnswer showPair jsonS (marshalObject (keyName shapes) (badEnc badMod) c))
    | _ => runCommon j showPair kp kf c

/-! ## The world `try` -/

/-- A result of the world `try`: the value, or `e:<n>` for an error. -/
def showRes (fmt : α → String) : Except Int α → String
  | .ok v => fmt v
  | .error e => s!"e:{e}"

/-- A value of the source is an error when `errMod` divides it, with the
value as its number. -/
def resultOf (errMod : Int) (v : Int) : Except Int Int :=
  if errMod ≠ 0 ∧ Int.tmod v errMod = 0 then .error v else .ok v

def resultOfKV (errMod : Int) (p : Int × Int) : Except Int (Int × Int) :=
  (resultOf errMod p.2).map (fun _ => p)

/-- A function of the generator that fails where `fail` says so, with the
error `x + 100`, of the number `x` it reads. -/
def failing (fail : Pred) (f : Int → β) (x : Int) : Except Int β :=
  if fail.eval x then .error (x + 100) else .ok (f x)

/-- One method of a chain of results: `Map`, `Filter`, `TakeWhile`, `Take`
or `Skip`. `sel` is what the function reads of a value. -/
def tryOpOf (sel : α → Int) (mapV : (α → Except Int Int) → Proc (Except Int α) → Proc (Except Int α))
    (j : Json) : Except String (Proc (Except Int α) → Proc (Except Int α)) := do
  let fail ← predOf (← j.getObjVal? "fail")
  match (← j.getObjValAs? String "op") with
  | "map" =>
    let f ← fnOf (← j.getObjVal? "fn")
    pure (mapV (fun v => failing fail f.eval (sel v)))
  | "filter" =>
    let p ← predOf (← j.getObjVal? "arg")
    pure (Proc.filterTry (fun v => failing fail p.eval (sel v)))
  | "takeWhile" =>
    let p ← predOf (← j.getObjVal? "arg")
    pure (Proc.takeWhileTry (fun v => failing fail p.eval (sel v)))
  | "take" => pure (Proc.takeTry (← j.getObjValAs? Int "n"))
  | "skip" => pure (Proc.skipTry (← j.getObjValAs? Int "n"))
  | other => throw s!"unknown try op {other}"

def tryChain (sel : α → Int) (mapV : (α → Except Int Int) → Proc (Except Int α) → Proc (Except Int α))
    (j : Json) (c : Proc (Except Int α)) : Except String (Proc (Except Int α)) := do
  let ops ← ((j.getObjValAs? (Array Json) "ops").toOption.getD #[]).toList.mapM (tryOpOf sel mapV)
  pure (ops.foldl (fun p op => op p) c)

def showErrs (es : List Int) : String := " ".intercalate (es.map fun e => s!"e:{e}")

/-- How a chain of results ends: read lazily (`seq`, `skipErrors`, `must`,
and a half of `partitionErrors`), or by a method that returns a value. `each`
calls a function that fails where `fail` says so. -/
def tryEnd (fmt : α → String) (sel : α → Int) (j : Json) (a : Nat → Bool) (c : Proc (Except Int α)) :
    Except String Json := do
  let fail := (do predOf (← j.getObjVal? "fail")).toOption.getD .ff
  match (← j.getObjValAs? String "end") with
  | "seq" => pure (answer (showRes fmt) (c.trace a) 0)
  | "skipErrors" => pure (answer fmt ((Proc.skipErrors c).trace a) 0)
  | "must" => pure (answer fmt ((Proc.must c).trace a) 0)
  | "partValues" => pure (answer fmt ((Proc.partitionErrorsValues c).trace a) 0)
  | "partErrors" => pure (answer (fun e => s!"e:{e}") ((Proc.partitionErrorsErrors c).trace a) 0)
  | "all" => pure (tmAnswer (showRes fmt) (showRes (fun l => " ".intercalate (l.map fmt))) (allTry c))
  | "eager" => pure (tmAnswer (showRes fmt) (showRes (fun l => " ".intercalate (l.map fmt))) (eagerTry c))
  | "count" => pure (tmAnswer (showRes fmt) (showRes toString) (countTry c))
  | "first" => pure (tmAnswer (showRes fmt) (showRes (optS fmt)) (firstTry c))
  | "each" =>
    let m := eachTry (fun v => failing fail (fun _ => ()) (sel v)) c
    pure (tmAnswer (showRes fmt) (optS (fun e => s!"e:{e}")) m)
  | "eagerJoinErrors" =>
    pure (tmAnswer (showRes fmt) (fun r => " ".intercalate (r.1.map fmt) ++ "|" ++ showErrs r.2)
      (eagerJoinErrors c))
  | other => throw s!"unknown try end {other}"

def runTry (j : Json) (a : Nat → Bool) : Except String Json := do
  let keyed := (j.getObjValAs? Bool "keyed").toOption.getD false
  let closing := (j.getObjValAs? Bool "closing").toOption.getD false
  let errMod := (j.getObjValAs? Int "errMod").toOption.getD 0
  -- `try`: the results of Collection.Try, which has no error. Otherwise the
  -- source is TryFromSeq of one that gives errors.
  let entry := (j.getObjValAs? String "entry").toOption.getD "fromSeq"
  let s ← j.getObjVal? "source"
  if !keyed then
    let src := closeIf closing (← sourceFrom 0 s (fun _ v => v) (·.getInt?))
    let c : Proc (Except Int Int) :=
      if entry == "try" then Proc.tryOf src else Proc.map (resultOf errMod) src
    tryEnd toString id j a (← tryChain id Proc.mapTry j c)
  else
    let sl ← selOf j
    let src := closeIf closing (← sourceFrom 0 s (fun i v => ((i : Int) % 3, v)) pairOfJson)
    let c : Proc (Except Int (Int × Int)) :=
      if entry == "try" then Proc.tryOfKV src else Proc.map (resultOfKV errMod) src
    let c ← tryChain sl (fun f => Proc.mapTryKV (fun k v => f (k, v))) j c
    match (j.getObjValAs? String "project").toOption with
    | some "keys" => tryEnd toString id j a (Proc.keysTry c)
    | some "values" => tryEnd toString id j a (Proc.valuesTry c)
    | _ =>
      if (j.getObjValAs? String "end").toOption == some "toMap" then
        pure (tmAnswer (showRes showPair) (showRes showMap) (toMapTry c))
      else tryEnd showPair sl j a c

/-! ## The world `wrappers` -/

def showEntry (p : Nat × Int) : String := s!"{p.1},{p.2}"

/-- The events of a run of `TapEach`: a call of the function with each value,
right before the `yield` of it. -/
def tapEvents (fmt : α → String) : List (Event α) → List String
  | [] => []
  | .read t :: es => s!"r{t}" :: tapEvents fmt es
  | .yield v b :: es => s!"c:{fmt v}" :: showEvent fmt (.yield v b) :: tapEvents fmt es

def answerTap (fmt : α → String) (r : List (Event α) × Outcome) : Json :=
  Json.mkObj [
    ("events", Json.arr ((tapEvents fmt r.1).map Json.str).toArray),
    ("outcome", Json.str (outcomeName r.2)),
    ("built", Json.num 0)]

def intsOf (j : Json) (k : String) : List Int :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList.filterMap (·.getInt?.toOption)
  | _ => []

/-- What `FlatMap`'s function makes of a value `v` with the number `g v`: `fan`
values, `g v`, `g v + 1`, and so on. -/
def fanOf (fan : Nat) (x : Int) : List Int := (List.range fan).map (fun (i : Nat) => x + (i : Int))

/-- The result of `Pipe`, by the function it is given. -/
def pipeAnswer (j : Json) (fmt : α → String) (a : Nat → Bool) (c : Proc α)
    (ops : List (Op α)) : Except String Json := do
  match (← j.getObjValAs? String "pipe") with
  | "count" => pure (tmAnswer fmt toString (count c))
  | "first" => pure (tmAnswer fmt (optS fmt) (first c))
  | "isEmpty" => pure (tmAnswer fmt boolS (isEmpty c))
  | "chain" => pure (answer fmt ((chain ops c).trace a) 0)
  | other => throw s!"unknown pipe {other}"

def runWrappers (j : Json) (a : Nat → Bool) : Except String Json := do
  let keyed := (j.getObjValAs? Bool "keyed").toOption.getD false
  let closing := (j.getObjValAs? Bool "closing").toOption.getD false
  let strFrom := (j.getObjValAs? Int "strFrom").toOption.getD (-1)
  let s ← j.getObjVal? "source"
  let intSrc := fun (_ : Unit) => do
    pure (closeIf closing (← sourceFrom 0 s (fun _ v => v) (·.getInt?)))
  let pairSrc := fun (_ : Unit) => do
    pure (closeIf closing (← sourceFrom 0 s (fun i v => ((i : Int) % 3, v)) pairOfJson))
  let strSrc := fun (_ : Unit) => do
    pure (closeIf closing (← sourceFrom 0 s
      (fun i v => (v, decide (0 ≤ strFrom ∧ strFrom ≤ (i : Int)))) flagged))
  let strPairSrc := fun (_ : Unit) => do
    pure (closeIf closing (← sourceFrom 0 s
      (fun i v => ((i : Int) % 3, (v, decide (0 ≤ strFrom ∧ strFrom ≤ (i : Int))))) flaggedPair))
  let key := fun (_ : Unit) => do pure (← fnOf (← j.getObjVal? "key")).eval
  let keys := intsOf j "keys"
  let low := (j.getObjValAs? Int "low").toOption.getD 0
  let high := (j.getObjValAs? Int "high").toOption.getD 0
  let fan := (j.getObjValAs? Nat "fan").toOption.getD 0
  let cond := (j.getObjValAs? Bool "cond").toOption.getD false
  let step := (j.getObjValAs? Int "step").toOption.getD 1
  let offset := (j.getObjValAs? Int "offset").toOption.getD 0
  let size := (j.getObjValAs? Int "size").toOption.getD 1
  match (← j.getObjValAs? String "method") with
  | "whereInBy" =>
    if keyed then
      let sl ← selOf j
      let f ← key ()
      pure (answer showPair ((Proc.whereInByKV (fun k v => f (sl (k, v))) keys (← pairSrc ())).trace a) 0)
    else pure (answer toString ((Proc.whereInBy (← key ()) keys (← intSrc ())).trace a) 0)
  | "whereNotInBy" =>
    if keyed then
      let sl ← selOf j
      let f ← key ()
      pure (answer showPair ((Proc.whereNotInByKV (fun k v => f (sl (k, v))) keys (← pairSrc ())).trace a) 0)
    else pure (answer toString ((Proc.whereNotInBy (← key ()) keys (← intSrc ())).trace a) 0)
  | "whereBetweenBy" =>
    if keyed then
      let sl ← selOf j
      let f ← key ()
      pure (answer showPair
        ((Proc.whereBetweenByKV (fun k v => f (sl (k, v))) low high (← pairSrc ())).trace a) 0)
    else pure (answer toString ((Proc.whereBetweenBy (← key ()) low high (← intSrc ())).trace a) 0)
  | "whereNotBetweenBy" =>
    if keyed then
      let sl ← selOf j
      let f ← key ()
      pure (answer showPair
        ((Proc.whereNotBetweenByKV (fun k v => f (sl (k, v))) low high (← pairSrc ())).trace a) 0)
    else
      pure (answer toString ((Proc.whereNotBetweenBy (← key ()) low high (← intSrc ())).trace a) 0)
  | "except" => pure (answer showPair ((Proc.except keys (← pairSrc ())).trace a) 0)
  | "only" => pure (answer showPair ((Proc.only keys (← pairSrc ())).trace a) 0)
  | "tapEach" =>
    if keyed then pure (answerTap showPair ((Proc.tapEachKV (← pairSrc ())).trace a))
    else pure (answerTap toString ((Proc.tapEach (← intSrc ())).trace a))
  | "flipBy" => pure (answer showPair ((Proc.flipBy (← key ()) (← pairSrc ())).trace a) 0)
  | "entries" =>
    if keyed then pure (answer showPair ((Proc.entriesKV (← pairSrc ())).trace a) 0)
    else pure (answer showEntry ((Proc.entries (← intSrc ())).trace a) 0)
  | "whereInstanceOf" =>
    if keyed then
      pure (answer showPair ((Proc.whereInstanceOfKV asInt (← strPairSrc ())).trace a) 0)
    else pure (answer toString ((Proc.whereInstanceOf asInt (← strSrc ())).trace a) 0)
  | "flatMap" =>
    let g ← key ()
    if keyed then
      let sl ← selOf j
      let f := fun (k : Int) (v : Int) => (fanOf fan (g (sl (k, v)))).map fun u => (k + u, u)
      pure (answer showPair ((Proc.flatMapKV f (← pairSrc ())).trace a) 0)
    else pure (answer toString ((Proc.flatMap (fun v => fanOf fan (g v)) (← intSrc ())).trace a) 0)
  | "forPage" =>
    let page ← bigOf j "page"
    let perPage ← bigOf j "perPage"
    if keyed then pure (answer showPair ((Proc.forPage page perPage (← pairSrc ())).trace a) 0)
    else pure (answer toString ((Proc.forPage page perPage (← intSrc ())).trace a) 0)
  | "nth" =>
    if keyed then
      match Proc.nthCallKV step offset (← pairSrc ()) with
      | none => pure (callPanicked 0)
      | some p => pure (answer showPair (p.trace a) 0)
    else
      match Proc.nthCall step offset (← intSrc ()) with
      | none => pure (callPanicked 0)
      | some p => pure (answer toString (p.trace a) 0)
  | "sliding" =>
    if keyed then
      match Proc.slidingCall size step (← pairSrc ()) with
      | none => pure (callPanicked 0)
      | some p => pure (answer (showList showPair ";") (p.trace a) 0)
    else
      match Proc.slidingCall size step (← intSrc ()) with
      | none => pure (callPanicked 0)
      | some p => pure (answer (showList toString ",") (p.trace a) 0)
  | "duplicatesBy" =>
    let g ← key ()
    if keyed then
      let sl ← selOf j
      pure (answer showPair
        ((Proc.duplicatesByKV (fun k v => g (sl (k, v))) (← pairSrc ())).trace a) 0)
    else pure (answer toString ((Proc.duplicatesBy g (← intSrc ())).trace a) 0)
  | "when" | "unless" | "pipeThrough" | "pipe" =>
    let method ← j.getObjValAs? String "method"
    if keyed then
      let ops ← opsOf pairOp j
      let c ← pairSrc ()
      match method with
      | "when" => pure (answer showPair ((Proc.whenIf cond (chain ops) c).trace a) 0)
      | "unless" => pure (answer showPair ((Proc.unlessIf cond (chain ops) c).trace a) 0)
      | "pipeThrough" =>
        pure (answer showPair ((Proc.pipeThrough (ops.map fun op => op.apply) c).trace a) 0)
      | _ => pipeAnswer j showPair a c ops
    else
      let ops ← opsOf intOp j
      let c ← intSrc ()
      match method with
      | "when" => pure (answer toString ((Proc.whenIf cond (chain ops) c).trace a) 0)
      | "unless" => pure (answer toString ((Proc.unlessIf cond (chain ops) c).trace a) 0)
      | "pipeThrough" =>
        pure (answer toString ((Proc.pipeThrough (ops.map fun op => op.apply) c).trace a) 0)
      | _ => pipeAnswer j toString a c ops
  | other => throw s!"unknown method {other}"

def run (j : Json) : Except String Json := do
  let a ← consumerOf j
  match (← j.getObjValAs? String "world") with
  | "seq" =>
    let src ← sourceOf j (fun _ v => v) (·.getInt?)
    let ops ← opsOf intOp j
    if (j.getObjVal? "group").isOk then
      groupEnd toString "," id j (chain ops src) a (chainCall ops src).reads
    else
      pure (answer toString ((chain ops src).trace a) (chainCall ops src).reads)
  | "seq2" =>
    let src ← sourceOf j (fun i v => ((i : Int) % 3, v)) pairOfJson
    let ops ← opsOf pairOp j
    finishKeyed j (chain ops src) a (chainCall ops src).reads
  | "adapt" =>
    let src ← sourceOf j (fun _ v => v) (·.getInt?)
    let ad ← j.getObjVal? "adapter"
    let keyed : Proc (Int × Int) ← match (← ad.getObjValAs? String "kind") with
      | "keyed" => pure ((Proc.keyed src).map fun p => ((p.1 : Int), p.2))
      | "keyBy" => pure (Proc.keyBy (← fnOf ad).eval src)
      | "mapWithKeys" =>
        let k ← fnOf (← ad.getObjVal? "k")
        let v ← fnOf (← ad.getObjVal? "v")
        pure (Proc.mapWithKeys (fun x => (k.eval x, v.eval x)) src)
      | other => throw s!"unknown adapter {other}"
    let ops ← opsOf pairOp j
    finishKeyed j (chain ops keyed) a (chainCall ops keyed).reads
  | "multi" => runMulti j a
  | "groups" => runGroups j a
  | "sources" => runSources j a
  | "state" => runState j
  | "terminals" => runTerminals j
  | "wrappers" => runWrappers j a
  | "try" => runTry j a
  | other => throw s!"unknown world {other}"

/-! ## The port of Laravel's LazyCollection, for the oracle -/

namespace LaravelRequest

open Collect.Laravel (KV Res)

/-- What a callback reads of a value and its key, as the oracle's `sel`. -/
def selOf (j : Json) : Except String (KV → Int) :=
  match j.getObjValAs? String "sel" with
  | .ok "key" => pure (·.1)
  | .ok "sum" => pure (fun p => p.1 + p.2)
  | .ok "value" | .error _ => pure (·.2)
  | .ok other => throw s!"unknown sel {other}"

def fnAt (j : Json) : Except String (KV → Int) := do
  let f ← fnOf (← j.getObjVal? "f")
  let sel ← selOf j
  pure (fun p => f.eval (sel p))

def predAt (j : Json) : Except String (KV → Bool) := do
  let q ← predOf (← j.getObjVal? "pred")
  let sel ← selOf j
  pure (fun p => q.eval (sel p))

/-- A method applied to the chain, or none when Laravel throws as it is called. -/
def opOf (c : Collect.Proc KV) (j : Json) : Except String (Option (Collect.Proc KV)) := do
  let int (k : String) : Except String Int := j.getObjValAs? Int k
  match (← j.getObjValAs? String "op") with
  | "map" => pure (some (Collect.Laravel.map (← fnAt j) c))
  | "filter" => pure (some (Collect.Laravel.filter (← predAt j) c))
  | "reject" => pure (some (Collect.Laravel.reject (← predAt j) c))
  | "take" => pure (some (Collect.Laravel.take (← int "n") c))
  | "skip" => pure (some (Collect.Laravel.skip (← int "n") c))
  | "takeWhile" => pure (some (Collect.Laravel.takeWhile (← predAt j) c))
  | "takeUntil" => pure (some (Collect.Laravel.takeUntil (← predAt j) c))
  | "skipWhile" => pure (some (Collect.Laravel.skipWhile (← predAt j) c))
  | "skipUntil" => pure (some (Collect.Laravel.skipUntil (← predAt j) c))
  | "reverse" => pure (some (Collect.Laravel.reverse c))
  | "sortBy" => pure (some (Collect.Laravel.sortBy (← fnAt j) c))
  | "sortByDesc" => pure (some (Collect.Laravel.sortByDesc (← fnAt j) c))
  | "unique" => pure (some (Collect.Laravel.unique (← fnAt j) c))
  | "nth" => pure (Collect.Laravel.nth (← int "step") (← int "offset") c)
  | "multiply" => pure (some (Collect.Laravel.multiply (← int "n") c))
  | "pad" => pure (some (Collect.Laravel.pad (← int "size") (← int "fill") c))
  | "slice" => pure (some (Collect.Laravel.slice (← int "offset") (some (← int "length")) c))
  | "forPage" => pure (some (Collect.Laravel.forPage (← int "page") (← int "perPage") c))
  | other => throw s!"unknown op {other}"

def sourceAt (j : Json) : Except String (Collect.Proc KV) := do
  match (← j.getObjValAs? String "kind") with
  | "list" => pure (Collect.Laravel.listSource (← j.getObjValAs? (List Int) "items"))
  | "endless" =>
    pure (Collect.Laravel.endlessSource (← j.getObjValAs? Int "start") (← j.getObjValAs? Int "step")
      (← j.getObjValAs? Nat "limit"))
  | other => throw s!"unknown source {other}"

def hex16 (n : Nat) : String :=
  let d := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (16 - d.length) '0') ++ d

def showRes : Res → String
  | .int v => toString v
  | .float f => "f:" ++ hex16 f.toBits.toNat
  | .str s => (Json.str s).compress
  | .bool b => if b then "true" else "false"
  | .null => "none"
  | .notFound => "error:notfound"
  | .multiple => "error:multiple"

def outcomeOf : Outcome → String
  | .returned => "returned"
  | .diverged => "diverged"
  | .panicked => "error"

def reply (events : List String) (outcome : String) (result : Option String) : Json :=
  Json.mkObj [
    ("events", Json.arr (events.map Json.str).toArray),
    ("outcome", Json.str outcome),
    ("result", match result with | some r => Json.str r | none => Json.null)]

/-- The run of a sequence against the consumer, with each value written by `fmt`. -/
def runSeq (fmt : α → String) (p : Collect.Proc α) (a : Nat → Bool) : Json :=
  let r := p.trace a
  reply (r.1.map fun
    | .read _ => "r"
    | .yield v b => s!"y:{fmt v}:{if b then "t" else "f"}") (outcomeOf r.2) none

/-- The run of a method that returns a value. -/
def runTerm : Collect.Tm KV Res → List String → Json
  | .ret r, es => reply es.reverse "returned" (some (showRes r))
  | .read _ k, es => runTerm k ("r" :: es)
  | .call _ k, es => runTerm k es
  | .diverge, es => reply es.reverse "diverged" none
  | .panic, es => reply es.reverse "error" none

def termOf (c : Collect.Proc KV) (j : Json) : Except String (Collect.Tm KV Res) := do
  match (← j.getObjValAs? String "term") with
  | "first" => pure (Collect.Laravel.first c)
  | "firstWhere" => pure (Collect.Laravel.firstWhere (← predAt j) c)
  | "last" => pure (Collect.Laravel.last c)
  | "count" => pure (Collect.Laravel.count c)
  | "sum" => pure (Collect.Laravel.sum (← fnAt j) c)
  | "avg" => pure (Collect.Laravel.avg (← fnAt j) c)
  | "median" => pure (Collect.Laravel.median (Collect.Laravel.map (← fnAt j) c))
  | "min" => pure (Collect.Laravel.minBy (← fnAt j) c)
  | "max" => pure (Collect.Laravel.maxBy (← fnAt j) c)
  | "contains" => pure (Collect.Laravel.contains (← predAt j) c)
  | "every" => pure (Collect.Laravel.every (← predAt j) c)
  | "reduce" => pure (Collect.Laravel.reduce (← fnAt j) (← j.getObjValAs? Int "init") c)
  | "implode" => pure (Collect.Laravel.implode (← j.getObjValAs? String "glue") c)
  | "join" =>
    pure (Collect.Laravel.join (← j.getObjValAs? String "glue") (← j.getObjValAs? String "final") c)
  | "before" => pure (Collect.Laravel.before (← predAt j) c)
  | "after" => pure (Collect.Laravel.after (← predAt j) c)
  | "search" => pure (Collect.Laravel.search (← predAt j) c)
  | "sole" => pure (Collect.Laravel.sole c)
  | "isEmpty" => pure (Collect.Laravel.isEmpty c)
  | "isNotEmpty" => pure (Collect.Laravel.isNotEmpty c)
  | "hasSole" => pure (Collect.Laravel.hasSole c)
  | "hasMany" => pure (Collect.Laravel.hasMany c)
  | other => throw s!"unknown term {other}"

def groupOf (c : Collect.Proc KV) (j : Json) : Except String (Option (Collect.Proc (List KV))) := do
  let int (k : String) : Except String Int := j.getObjValAs? Int k
  match (← j.getObjValAs? String "group") with
  | "chunk" => pure (some (Collect.Laravel.chunk (← int "n") c))
  | "chunkWhile" =>
    let keep ← keepOf j
    pure (some (Collect.Laravel.chunkWhile (fun p ch => keep.eval p.2 (ch.map Prod.snd)) c))
  | "chunkBy" => pure (some (Collect.Laravel.chunkBy (← fnAt j) c))
  | "sliding" => pure (Collect.Laravel.sliding (← int "size") (← int "step") c)
  | "split" => pure (Collect.Laravel.split (← int "n") c)
  | "splitIn" => pure (Collect.Laravel.splitIn (← int "n") c)
  | other => throw s!"unknown group {other}"

def run (j : Json) : Except String Json := do
  let a ← consumerOf j
  let mut c ← sourceAt (← j.getObjVal? "source")
  for op in ← j.getObjValAs? (Array Json) "ops" do
    match ← opOf c op with
    | some c' => c := c'
    | none => return reply [] "error" none
  match j.getObjVal? "end" with
  | .error _ | .ok .null => pure (runSeq (fun (p : KV) => toString p.2) c a)
  | .ok e =>
    if let .ok _ := e.getObjVal? "term" then
      pure (runTerm (← termOf c e) [])
    else if let .ok _ := e.getObjVal? "group" then
      let showGroup (g : List KV) : String := "[" ++ ",".intercalate (g.map (toString ·.2)) ++ "]"
      match ← groupOf c e with
      | some g => pure (runSeq showGroup g a)
      | none => pure (reply [] "error" none)
    else match (← e.getObjValAs? String "end") with
      | "pairs" => pure (runSeq showPair c a)
      | "keys" => pure (runSeq (fun (p : KV) => toString p.2) (Collect.Laravel.keys c) a)
      | "values" => pure (runSeq (fun (p : KV) => toString p.2) (Collect.Laravel.values c) a)
      | other => throw s!"unknown end {other}"

end LaravelRequest

def handle (line : String) : Json :=
  match Json.parse line >>= fun j => do
    match (← j.getObjValAs? String "fn") with
    | "run" => run j
    | "laravel" => LaravelRequest.run j
    | other => throw s!"unknown function {other}" with
  | .ok r => r
  | .error e => Json.mkObj [("error", Json.str e)]

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  if !line.isEmpty then
    stdout.putStrLn (handle line).compress
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
