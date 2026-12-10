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
| `stop` | the consumer stops at this value, counting from 0, or never when null |

The answer is `{"events": [...], "outcome": ..., "built": n}`. An event is
`"r"` for a read of the source and `"y:v:t"` or `"y:v:f"` for a call of
`yield` with `v`, which the consumer answered true or false. A pair is
written `k,v`. `built` is what calling the methods read.
-/

open Lean (Json)
open Collect

/-- What a predicate of the generator says of an integer. -/
inductive Pred where
  | tt | ff
  | lt (t : Int) | gt (t : Int)
  | rem (m : Nat) (r : Int)
  | not (p : Pred)

def Pred.eval : Pred → Int → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .lt t, x => decide (x < t)
  | .gt t, x => decide (x > t)
  | .rem m r, x => Int.tmod x m == r
  | .not p, x => !p.eval x

/-- A function of the generator: it is Go's `x + c`, `x * c`, `-x`. -/
inductive Fn where
  | id | add (c : Int) | mul (c : Int) | neg

def Fn.eval : Fn → Int → Int
  | .id, x => x
  | .add c, x => x + c
  | .mul c, x => x * c
  | .neg, x => -x

partial def predOf (j : Json) : Except String Pred := do
  match (← j.getObjValAs? String "p") with
  | "true" => pure .tt
  | "false" => pure .ff
  | "lt" => pure (.lt (← j.getObjValAs? Int "t"))
  | "gt" => pure (.gt (← j.getObjValAs? Int "t"))
  | "rem" => pure (.rem (← j.getObjValAs? Nat "m") (← j.getObjValAs? Int "r"))
  | "not" => pure (.not (← predOf (← j.getObjVal? "q")))
  | other => throw s!"unknown predicate {other}"

def fnOf (j : Json) : Except String Fn := do
  match (← j.getObjValAs? String "f") with
  | "id" => pure .id
  | "add" => pure (.add (← j.getObjValAs? Int "c"))
  | "mul" => pure (.mul (← j.getObjValAs? Int "c"))
  | "neg" => pure .neg
  | other => throw s!"unknown function {other}"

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
    (fn : Json → Fn → Except String (α → α)) (j : Json) : Except String (Op α) := do
  let p : Except String (α → Bool) := do pred j (← predOf (← j.getObjVal? "arg"))
  match (← j.getObjValAs? String "op") with
  | "map" => pure (.map (← fn j (← fnOf (← j.getObjVal? "arg"))))
  | "filter" => pure (.filter (← p))
  | "reject" => pure (.reject (← p))
  | "take" => pure (.take (← j.getObjValAs? Int "n"))
  | "skip" => pure (.skip (← j.getObjValAs? Int "n"))
  | "takeWhile" => pure (.takeWhile (← p))
  | "takeUntil" => pure (.takeUntil (← p))
  | "skipWhile" => pure (.skipWhile (← p))
  | "skipUntil" => pure (.skipUntil (← p))
  | other => throw s!"unknown method {other}"

def intOp : Json → Except String (Op Int) :=
  opOf (fun _ p => pure p.eval) (fun _ f => pure f.eval)

def pairOp : Json → Except String (Op (Int × Int)) :=
  opOf (fun j p => do let s ← selOf j; pure fun x => p.eval (s x))
    (fun j f => do let s ← selOf j; pure fun x => (x.1, f.eval (s x)))

def opsOf (op : Json → Except String (Op α)) (j : Json) : Except String (List (Op α)) := do
  (← j.getObjValAs? (Array Json) "ops").toList.mapM op

/-- The source, with its `limit` of reads: after that many a source that
has more is cut, and the run diverges. -/
def sourceOf (j : Json) (item : Nat → Int → α) (listItem : Json → Except String α) :
    Except String (Proc α) := do
  let s ← j.getObjVal? "source"
  let limit ← s.getObjValAs? Nat "limit"
  match (← s.getObjValAs? String "kind") with
  | "list" =>
    let items ← (← s.getObjValAs? (Array Json) "items").toList.mapM listItem
    pure (stream (fun i => items[i]?) limit 0)
  | "endless" =>
    let start ← s.getObjValAs? Int "start"
    let step ← s.getObjValAs? Int "step"
    pure (stream (fun i => some (item i (start + step * i))) limit 0)
  | other => throw s!"unknown source {other}"

def pairOfJson (j : Json) : Except String (Int × Int) := do
  let a ← j.getArr?
  match a.toList with
  | [k, v] => pure (← k.getInt?, ← v.getInt?)
  | _ => throw "a pair has a key and a value"

def showEvent (fmt : α → String) : Event α → String
  | .read => "r"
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

def endOf (j : Json) (c : Proc (Int × Int)) (a : Nat → Bool) (built : Nat) : Except String Json := do
  match (← j.getObjValAs? String "end") with
  | "pairs" => pure (answer showPair (c.trace a) built)
  | "keys" => pure (answer toString ((Proc.keys c).trace a) built)
  | "values" => pure (answer toString ((Proc.values c).trace a) built)
  | other => throw s!"unknown end {other}"

def run (j : Json) : Except String Json := do
  let a ← consumerOf j
  match (← j.getObjValAs? String "world") with
  | "seq" =>
    let src ← sourceOf j (fun _ v => v) (·.getInt?)
    let ops ← opsOf intOp j
    pure (answer toString ((chain ops src).trace a) (chainCall ops src).reads)
  | "seq2" =>
    let src ← sourceOf j (fun i v => ((i : Int) % 3, v)) pairOfJson
    let ops ← opsOf pairOp j
    endOf j (chain ops src) a (chainCall ops src).reads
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
    endOf j (chain ops keyed) a (chainCall ops keyed).reads
  | other => throw s!"unknown world {other}"

def handle (line : String) : Json :=
  match Json.parse line >>= fun j => do
    match (← j.getObjValAs? String "fn") with
    | "run" => run j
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
