/-!
# The data shape: a sequence is a process that talks to its consumer

Go's `iter.Seq[T]` is `func(yield func(T) bool)`. Calling it runs a
function that calls `yield` with values, and `yield` answers whether to go
on. The function has to return after an answer of false, because Go panics
when the body of a range-over-func loop runs again after it has exited.

A process is that function seen from outside, as a tree. Each node is one
thing the function does next, and the consumer's answer to a `yield`
chooses the branch:

| Node | The function |
| --- | --- |
| `done` | returns |
| `diverge` | never returns (a source cut off where it would go on) |
| `panic` | is stopped by Go's range-over-func check |
| `read t k` | takes a value from the source numbered `t`, which is counted, then goes on as `k` |
| `emit v k` | calls `yield(v)` and goes on as `k` of the answer |

Only a source `read`s. A method never makes one: it relays the `read`
nodes of what it ranges over, so what a run reads is what the source was
asked for. The number `t` of a `read` says which source it is. A chain over
one source has them all the same, and a method over several (`Concat`,
`Zip`) shows in which order it reads them.

An endless source is a process that never reaches `done`. Lean can't run
one, so `stream` cuts it after a number of reads, the fuel, and ends it
with `diverge`. A theorem that quantifies over the fuel holds for an
endless source, and `diverge` shows in the outcome when a chain would
have read on.
-/

namespace Collect

inductive Proc (α : Type) where
  | done : Proc α
  | diverge : Proc α
  | panic : Proc α
  | read : Nat → Proc α → Proc α
  | emit : α → (Bool → Proc α) → Proc α

/-- What a consumer sees of a run, in order. -/
inductive Event (α : Type) where
  | read : Nat → Event α
  | yield : α → Bool → Event α
  deriving DecidableEq, Repr

/-- The event of the same step with its value mapped. -/
def Event.map (f : α → β) : Event α → Event β
  | .read t => .read t
  | .yield v b => .yield (f v) b

/-- How a run ends. `diverged` is a source cut by the fuel, and
`panicked` is Go's "range function continued iteration after function for
loop body returned false". -/
inductive Outcome where
  | returned
  | diverged
  | panicked
  deriving DecidableEq, Repr

namespace Proc

/-- One run of `p` against a consumer. `answers n` is what the consumer
answers to the `n`th call of `yield`, counting from `n`, which is the number
of calls so far. A consumer is fixed by its answers for the length of one
run: the process sees nothing else of it. `stopped` is true after an answer
of false, when a further call of `yield` is Go's panic, and the body is
not run. -/
def run : Proc α → (Nat → Bool) → Nat → Bool → List (Event α) × Outcome
  | .done, _, _, _ => ([], .returned)
  | .diverge, _, _, _ => ([], .diverged)
  | .panic, _, _, _ => ([], .panicked)
  | .read t k, a, n, st => ((Event.read t :: (k.run a n st).1), (k.run a n st).2)
  | .emit v k, a, n, st =>
    if st then ([], .panicked)
    else (Event.yield v (a n) :: ((k (a n)).run a (n + 1) (!a n)).1,
          ((k (a n)).run a (n + 1) (!a n)).2)

/-- The run a `for range` loop makes: the consumer's answers are `answers`. -/
def trace (p : Proc α) (answers : Nat → Bool) : List (Event α) × Outcome :=
  p.run answers 0 false

/-- A consumer that takes every value. -/
def allTrue : Nat → Bool := fun _ => true

/-- A consumer that takes `j` values and answers false to the next one,
as a loop that breaks at the `j`th value, counting from 0. -/
def stopAt (j : Nat) : Nat → Bool := fun n => decide (n ≠ j)

end Proc

def yields : List (Event α) → List α
  | [] => []
  | .read _ :: es => yields es
  | .yield v _ :: es => v :: yields es

def reads : List (Event α) → Nat
  | [] => 0
  | .read _ :: es => reads es + 1
  | .yield _ _ :: es => reads es

/-- A source of a list: one `read` for each value, which is Go's
`slices.Values` as the tests count it. `t` is the number of the source. -/
def ofList (t : Nat) : List α → Proc α
  | [] => .done
  | v :: vs => .read t (.emit v (fun b => if b then ofList t vs else .done))

/-- A source of `src 0, src 1, ...` until `src` gives none, cut with `diverge`
after `fuel` reads. With `src` always some, it is an endless source. -/
def stream (t : Nat) (src : Nat → Option α) : Nat → Nat → Proc α
  | 0, i => match src i with
    | none => .done
    | some _ => .diverge
  | fuel + 1, i => match src i with
    | none => .done
    | some v => .read t (.emit v (fun b => if b then stream t src fuel (i + 1) else .done))

/-- The endless source of `f 0, f 1, ...`, cut after `fuel` reads. -/
def endless (t : Nat) (f : Nat → α) (fuel : Nat) : Proc α := stream t (fun i => some (f i)) fuel 0

end Collect
