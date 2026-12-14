import Collect.Terminals

/-!
# The loops of the terminal methods

Each definition is the Go loop written the same way, with the file and lines
it comes from. A keyed method is the same loop over `(key, value)` pairs, as
for the earlier methods: its `α` is `κ × ν`, and a function of the caller that
takes the key and the value is `fun p => f p.1 p.2`. The Go code of the keyed
methods is a copy of the other's, so it is the differential test that holds
each copy to these.

| Loops that go through every value | Loops that return early |
| --- | --- |
| `Count`, `Last`, `All`, `Each`, `SumBy`, `Reduce`, `AvgBy`, `Percentage`, `MaxBy`, `MinBy`, `Random`, `ToMap`, `ImplodeBy`, `JoinBy`, `JoinFinalBy`, `MedianBy` | `First`, `IsEmpty`, `FirstWhere` and what is built on it, `Search`, `After`, `Before`, `Has`, `MarshalJSONTo` (at an error) |

`HasMany`, `HasSole`, `Sole` and their `Must` forms are a loop over
`Take(2)`, and the `Must` forms and `Get`/`MustGet` check what a method
returns and panic.
-/

namespace Collect

open Proc

variable {α β γ σ ρ ρ' κ ν : Type}

/-- A loop whose body never returns: it folds each value into the state with
`f`, and calls a function of the caller with the value if `called`. -/
def Loop.foldl (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) : Loop α σ ρ :=
  ⟨init, fun s v => (called, .cont (f s v)), fin⟩

theorem Loop.foldl_body (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) (s : σ) (v : α) :
    (Loop.foldl init f called fin).body s v = (called, .cont (f s v)) := rfl

theorem Loop.foldl_fin (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) :
    (Loop.foldl init f called fin).fin = fin := rfl

theorem Loop.foldl_init (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) :
    (Loop.foldl init f called fin).init = init := rfl

attribute [simp] Loop.foldl_fin Loop.foldl_init

theorem Loop.foldl_go (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) (l : List α)
    (s : σ) :
    ((Loop.foldl init f called fin).go l s).res = .inl (l.foldl f s) ∧
    ((Loop.foldl init f called fin).go l s).skipped = l.length ∧
    ((Loop.foldl init f called fin).go l s).calls = (if called then l else []) := by
  induction l generalizing s with
  | nil => simp [Loop.go]
  | cons v vs ih =>
    obtain ⟨h1, h2, h3⟩ := ih (f s v)
    simp only [Loop.go, Loop.foldl_body, h1, h2, h3, List.foldl_cons, List.length_cons]
    cases called <;> simp

theorem Loop.foldl_valueFrom (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) (l : List α)
    (s : σ) : (Loop.foldl init f called fin).valueFrom l s = fin (l.foldl f s) := by
  simp [Loop.valueFrom, (Loop.foldl_go init f called fin l s).1]

/-- **A loop that goes through every value** reads every value of a source
that reads once for each, and calls its function with each, in order. -/
theorem foldl_reads_all {t : Nat} (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ)
    {c : Proc α} (h : Source t c) :
    ((Loop.foldl init f called fin).run c).reads = c.out.length := by
  unfold Loop.run
  rw [consume_reads _ h, (Loop.foldl_go init f called fin _ _).1]

theorem foldl_calls (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) {c : Proc α}
    (h : Wf c) : ((Loop.foldl init f called fin).run c).calls = (if called then c.out else []) := by
  unfold Loop.run
  rw [(consume_wf _ h _).1, (Loop.foldl_go init f called fin _ _).2.2]

/-- Over a source that returns it returns `fin` of the fold of the values. -/
theorem foldl_returns (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) {c : Proc α}
    (h : Wf c) (hf : c.fin = .returned) :
    ((Loop.foldl init f called fin).run c).final = .ret (fin (c.out.foldl f init)) := by
  unfold Loop.run
  rw [consume_value _ h hf, Loop.foldl_valueFrom]
  rfl

/-- A loop that goes through every value does not return over a source that
does not: it reads on to the cut, and never gets to say what it is. -/
theorem foldl_diverges (init : σ) (f : σ → α → σ) (called : Bool) (fin : σ → ρ) {c : Proc α}
    (h : Wf c) (hf : c.fin = .diverged) :
    ((Loop.foldl init f called fin).run c).final = .diverged := by
  unfold Loop.run
  exact consume_diverges _ h hf _ _ (Loop.foldl_go init f called fin _ _).1

/-! ## The loops that go through every value -/

/-- `Count`, `count.go:6-12`: `for range c.Seq() { n++ }`. -/
def countLoop : Loop α Nat Nat := Loop.foldl 0 (fun n _ => n + 1) false id

/-- `Last`, `last.go:6-16`: `for v := range c.Seq() { last, ok = v, true }`. -/
def lastLoop : Loop α (Option α) (Option α) := Loop.foldl none (fun _ v => some v) false id

/-- `All`, `all.go:8`: `slices.Collect(c.Seq())`, which keeps each value. -/
def allLoop : Loop α (List α) (List α) := Loop.foldl [] (fun buf v => buf ++ [v]) false id

/-- `Each`, `each.go:6-10`: `for v := range c.Seq() { f(v) }`. -/
def eachLoop : Loop α Unit Unit := Loop.foldl () (fun _ _ => ()) true id

/-- `SumBy`, `sum_by.go:6-12`: `for v := range c.Seq() { sum += f(v) }`. A
number is an integer here: an overflow, and a float sum, are not in the
model. -/
def sumLoop (f : α → Int) : Loop α Int Int := Loop.foldl 0 (fun s v => s + f v) true id

/-- `Reduce`, `reduce.go:6-12`: `result = f(result, v)`, from `initial`. -/
def reduceLoop {A : Type} (f : A → α → A) (initial : A) : Loop α A A :=
  Loop.foldl initial f true id

/-- `AvgBy`, `avg_by.go:5-17`: `sum += float64(f(v)); n++`, and the mean when
`n` is not 0. Float arithmetic is IEEE 754, which the differential test holds
Go to, bit for bit. -/
def avgLoop (f : α → Float) : Loop α (Float × Nat) (Option Float) :=
  Loop.foldl (0, 0) (fun p v => (p.1 + f v, p.2 + 1)) true
    (fun p => if p.2 = 0 then none else some (p.1 / p.2.toFloat))

/-- `math.Pow10` of the clamped precision, `percentage.go:30-33`: the powers
of ten that a float64 holds exactly, and their inverses. -/
def pow10 (n : Int) : Float :=
  if 0 ≤ n then Float.ofNat (10 ^ n.toNat) else 1.0 / Float.ofNat (10 ^ (-n).toNat)

/-- `percentageRound`, `percentage.go:30-34`: `p` rounded to `precision`
places, from 3 to the left to 15 to the right. -/
def percentageRound (p : Float) (precision : Int) : Float :=
  let scale := pow10 (min (max precision (-3)) 15)
  (p * scale).round / scale

/-- `Percentage`, `percentage.go:6-18`: `all++; if match(v) { matched++ }`, and
`matched * 100 / all`, rounded, when `all` is not 0. -/
def pctLoop (m : α → Bool) (precision : Int) : Loop α (Nat × Nat) (Option Float) :=
  Loop.foldl (0, 0) (fun p v => (p.1 + 1, p.2 + if m v then 1 else 0)) true
    (fun p => if p.1 = 0 then none
      else some (percentageRound (p.2.toFloat * 100 / p.1.toFloat) precision))

/-- What `MaxBy` keeps after a value, `max_by.go:7-17`: `if k := f(v); !ok ||
cmp.Less(greatest, k) { greatest, ok = k, true }`. The keys are integers. -/
def maxStep (f : α → Int) (g : Option Int) (v : α) : Option Int :=
  match g with
  | none => some (f v)
  | some g => if g < f v then some (f v) else some g

/-- `MaxBy`, `max_by.go:7-17`. -/
def maxLoop (f : α → Int) : Loop α (Option Int) (Option Int) := Loop.foldl none (maxStep f) true id

/-- What `MinBy` keeps after a value, `min_by.go:7-17`: `cmp.Less(k, least)`. -/
def minStep (f : α → Int) (g : Option Int) (v : α) : Option Int :=
  match g with
  | none => some (f v)
  | some g => if f v < g then some (f v) else some g

/-- `MinBy`, `min_by.go:7-17`. -/
def minLoop (f : α → Int) : Loop α (Option Int) (Option Int) := Loop.foldl none (minStep f) true id

/-- What `Random` keeps after a value, `random.go:8-20`: reservoir sampling.
`draw n` is what `rand.IntN(n)` gives, which the model takes as a parameter:
`if n++; rand.IntN(n) == 0 { chosen = v }`. -/
def randomStep (draw : Nat → Nat) (p : Option α × Nat) (v : α) : Option α × Nat :=
  if draw (p.2 + 1) = 0 then (some v, p.2 + 1) else (p.1, p.2 + 1)

/-- `Random`, `random.go:8-20`. -/
def randomLoop (draw : Nat → Nat) : Loop α (Option α × Nat) (Option α) :=
  Loop.foldl (none, 0) (randomStep draw) false (fun p => p.1)

/-- The strings `ImplodeBy` joins, `implode_by.go:7-9`: `f(v)` for each value,
kept in order, which `strings.Join` of `Map(f).All()` is. -/
def partsLoop (f : α → String) : Loop α (List String) (List String) :=
  Loop.foldl [] (fun parts v => parts ++ [f v]) true id

/-- `JoinFinalBy`, `join_final_by.go:11-23`: an empty `finalGlue` is `glue`,
and otherwise the last one comes after `finalGlue` and the others after
`glue`. -/
def joinFinal (glue finalGlue : String) (parts : List String) : String :=
  if finalGlue = "" then glue.intercalate parts
  else match parts with
    | [] => ""
    | [x] => x
    | _ => glue.intercalate parts.dropLast ++ finalGlue ++ parts.getLast!

/-- The numbers `MedianBy` sorts, `median_by.go:7`: `slices.Sorted` of
`Map(f)`. The numbers are integers. -/
def medianOf (nums : List Int) : Option Float :=
  let sorted := nums.mergeSort (fun a b => decide (a ≤ b))
  let n := sorted.length
  if n = 0 then none
  else if n % 2 = 1 then some (Float.ofInt sorted[n / 2]!)
  else some ((Float.ofInt sorted[n / 2 - 1]! + Float.ofInt sorted[n / 2]!) / 2)

/-- `MedianBy`, `median_by.go:6-17`. -/
def medianLoop (f : α → Int) : Loop α (List Int) (Option Float) :=
  Loop.foldl [] (fun nums v => nums ++ [f v]) true medianOf

/-- `ToMap`, `to_map.go:7-9`: `maps.Collect(c.Seq())`, which keeps the last
value of a key. The map has no order, so this keeps the place of the first. -/
def toMapLoop [DecidableEq κ] : Loop (κ × ν) (List (κ × ν)) (List (κ × ν)) :=
  Loop.foldl [] (fun buf p => buf ++ [p]) false collapse

/-! ## The loops that return early -/

/-- `First`, `first.go:6-11`: `for v := range c.Seq() { return v, true }`. It
reads one value, and the source is told to stop. -/
def firstLoop : Loop α Unit (Option α) := ⟨(), fun _ v => (false, .ret (some v)), fun _ => none⟩

/-- `IsEmpty`, `is_empty.go:6-11`: `for range c.Seq() { return false }`. -/
def isEmptyLoop : Loop α Unit Bool := ⟨(), fun _ _ => (false, .ret false), fun _ => true⟩

/-- `FirstWhere`, `first_where.go:6-8`: `c.Filter(match).First()`, which is one
loop: the `Filter` calls `match` on each value it reads, until the first
that `First` takes. `log` is whether `match` is the caller's, so a test can
see its calls: it is not for `Get` and `HasAny`, which make their own. -/
def firstWhereLoop (log : Bool) (m : α → Bool) : Loop α Unit (Option α) :=
  ⟨(), fun _ v => (log, if m v then .ret (some v) else .cont ()), fun _ => none⟩

/-- `Search`, `search.go:6-9`: `FirstWhere` of `Keyed()`, which counts the
values it has gone past. -/
def searchLoop (m : α → Bool) : Loop α Nat (Option Nat) :=
  ⟨0, fun i v => (true, if m v then .ret (some i) else .cont (i + 1)), fun _ => none⟩

/-- `After`, `after.go:6-17`: `if found { return v, true }; found = match(v)`.
`match` is not called on the value that is returned. -/
def afterLoop (m : α → Bool) : Loop α Bool (Option α) :=
  ⟨false, fun found v => if found then (false, .ret (some v)) else (true, .cont (m v)), fun _ => none⟩

/-- `Before`, `before.go:6-20`: `if match(v) { return previous, has }`. The
state is `previous` and `has` in one: `some` of the last value, or `none`. -/
def beforeLoop (m : α → Bool) : Loop α (Option α) (Option α) :=
  ⟨none, fun prev v => (true, if m v then .ret prev else .cont (some v)), fun _ => none⟩

/-- The loop of `Has`, `has.go:11-16`: `if delete(missing, k); len(missing) ==
0 { return true }`. The set of the keys still missing is a list, and `delete`
takes every copy out of it. -/
def hasLoop [DecidableEq κ] (keys : List κ) : Loop (κ × ν) (List κ) Bool :=
  ⟨keys, fun missing p =>
    (false, if (missing.filter (fun x => decide (x ≠ p.1))).isEmpty then .ret true
      else .cont (missing.filter (fun x => decide (x ≠ p.1)))), fun _ => false⟩

/-- What `MarshalJSONTo` returns: the document written, or an error. -/
inductive JsonR where
  | doc : String → JsonR
  | err : JsonR
  deriving DecidableEq, Repr

/-- `MarshalJSONTo` of a `Collection`, `marshal_json_to.go:14-24`: the token
`[`, then `json.MarshalEncode(enc, v)` for each value, which returns at the
first error, and the token `]`. `enc` is what a value marshals to, or `none`
for an error. -/
def jsonArrayLoop (enc : α → Option String) : Loop α (List String) JsonR :=
  ⟨[], fun acc v => (false, match enc v with
    | some s => .cont (acc ++ [s])
    | none => .ret .err), fun acc => .doc ("[" ++ ",".intercalate acc ++ "]")⟩

/-- `MarshalJSONTo` of a `KeyedCollection`, `marshal_json_to.go:26-46`: for
each pair the name from the key (`marshalJSONToName`, an error for a key that
is not a string, a number or a boolean), then `WriteValue(name)`, which is an
error for a name that came before, and then the value. The state is the names
written and the members. -/
def jsonObjectLoop (name : κ → Option String) (enc : ν → Option String) :
    Loop (κ × ν) (List String × List String) JsonR :=
  ⟨([], []), fun st p => (false, match name p.1 with
    | none => .ret .err
    | some n =>
      if n ∈ st.1 then .ret .err
      else match enc p.2 with
        | some s => .cont (st.1 ++ [n], st.2 ++ [n ++ ":" ++ s])
        | none => .ret .err), fun st => .doc ("{" ++ ",".intercalate st.2 ++ "}")⟩

/-- What `Sole` returns: the only value, or an error. -/
inductive SoleR (α : Type) where
  | found : α → SoleR α
  | notFound : SoleR α
  | multiple : SoleR α
  deriving DecidableEq, Repr

/-- `Sole`, `sole.go:6-16`: of the at most two values `Take(2).All()` gives. -/
def soleOf : List α → SoleR α
  | [] => .notFound
  | [v] => .found v
  | _ :: _ :: _ => .multiple

/-! ## The methods, as calls

What each method does when it is called: the loop over the collection, and
what is done with what the loop returns, which reads nothing and calls
nothing. The keyed methods are these over pairs. -/

def first (c : Proc α) : Tm α (Option α) := firstLoop.run c
def mustFirst (c : Proc α) : Tm α α := (first c).check id
def last (c : Proc α) : Tm α (Option α) := lastLoop.run c
def mustLast (c : Proc α) : Tm α α := (last c).check id
def count (c : Proc α) : Tm α Nat := countLoop.run c
def isEmpty (c : Proc α) : Tm α Bool := isEmptyLoop.run c
def isNotEmpty (c : Proc α) : Tm α Bool := (isEmpty c).map not
def all (c : Proc α) : Tm α (List α) := allLoop.run c
def each (c : Proc α) : Tm α Unit := eachLoop.run c
def firstWhere (m : α → Bool) (c : Proc α) : Tm α (Option α) := (firstWhereLoop true m).run c
def contains (m : α → Bool) (c : Proc α) : Tm α Bool := (firstWhere m c).map Option.isSome
def doesntContain (m : α → Bool) (c : Proc α) : Tm α Bool := (contains m c).map not
def every (m : α → Bool) (c : Proc α) : Tm α Bool := (contains (fun v => !m v) c).map not
def get [DecidableEq κ] (k : κ) (c : Proc (κ × ν)) : Tm (κ × ν) (Option ν) :=
  ((firstWhereLoop false (fun p => decide (p.1 = k))).run c).map (Option.map Prod.snd)
def mustGet [DecidableEq κ] (k : κ) (c : Proc (κ × ν)) : Tm (κ × ν) ν := (get k c).check id
def hasAny [DecidableEq κ] (keys : List κ) (c : Proc (κ × ν)) : Tm (κ × ν) Bool :=
  ((firstWhereLoop false (fun p => decide (p.1 ∈ keys))).run c).map Option.isSome
/-- `Has` of no keys is true before any read, `has.go:12-14`. -/
def has [DecidableEq κ] (keys : List κ) (c : Proc (κ × ν)) : Tm (κ × ν) Bool :=
  if keys = [] then .ret true else (hasLoop keys).run c
def hasMany (c : Proc α) : Tm α Bool := (countLoop.run (takeNat 2 c)).map (fun n => decide (n = 2))
def hasSole (c : Proc α) : Tm α Bool := (countLoop.run (takeNat 2 c)).map (fun n => decide (n = 1))
def sole (c : Proc α) : Tm α (SoleR α) := (allLoop.run (takeNat 2 c)).map soleOf
def mustSole (c : Proc α) : Tm α α :=
  (sole c).check (fun r => match r with | .found v => some v | _ => none)
def search (m : α → Bool) (c : Proc α) : Tm α (Option Nat) := (searchLoop m).run c
/-- `Search` of a keyed collection, `search.go:13-16`: the key of `FirstWhere`. -/
def searchKey (m : κ × ν → Bool) (c : Proc (κ × ν)) : Tm (κ × ν) (Option κ) :=
  (firstWhere m c).map (Option.map Prod.fst)
def after (m : α → Bool) (c : Proc α) : Tm α (Option α) := (afterLoop m).run c
def before (m : α → Bool) (c : Proc α) : Tm α (Option α) := (beforeLoop m).run c
def sumBy (f : α → Int) (c : Proc α) : Tm α Int := (sumLoop f).run c
def reduce {A : Type} (f : A → α → A) (initial : A) (c : Proc α) : Tm α A := (reduceLoop f initial).run c
def avgBy (f : α → Float) (c : Proc α) : Tm α (Option Float) := (avgLoop f).run c
def percentage (m : α → Bool) (precision : Int) (c : Proc α) : Tm α (Option Float) :=
  (pctLoop m precision).run c
def maxBy (f : α → Int) (c : Proc α) : Tm α (Option Int) := (maxLoop f).run c
def minBy (f : α → Int) (c : Proc α) : Tm α (Option Int) := (minLoop f).run c
def medianBy (f : α → Int) (c : Proc α) : Tm α (Option Float) := (medianLoop f).run c
def random (draw : Nat → Nat) (c : Proc α) : Tm α (Option α) := (randomLoop draw).run c
def implodeBy (f : α → String) (sep : String) (c : Proc α) : Tm α String :=
  ((partsLoop f).run c).map sep.intercalate
def joinBy (f : α → String) (sep : String) (c : Proc α) : Tm α String := implodeBy f sep c
def joinFinalBy (f : α → String) (glue finalGlue : String) (c : Proc α) : Tm α String :=
  ((partsLoop f).run c).map (joinFinal glue finalGlue)
def toMap [DecidableEq κ] (c : Proc (κ × ν)) : Tm (κ × ν) (List (κ × ν)) := toMapLoop.run c
def marshalArray (enc : α → Option String) (c : Proc α) : Tm α JsonR := (jsonArrayLoop enc).run c
def marshalObject (name : κ → Option String) (enc : ν → Option String)
    (c : Proc (κ × ν)) : Tm (κ × ν) JsonR :=
  (jsonObjectLoop name enc).run c

end Collect
