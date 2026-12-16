import Collect.Proc

/-!
# A range loop over a sequence

Every method of this slice is one `for v := range c { ... }` loop, or is
built from one. The loop comes after `if c == nil { return }`, since the
zero value is a nil function: the model takes `Coll.seq`, which is `.done`
for it, so the check is no step of its own. `forRange` is that loop as a function on a process:
it runs the body at each value the source emits, and the body decides what
the loop does, as Go's body does, with the three things it can do.

| Body | Go |
| --- | --- |
| `cont s` | the body ends, and the loop goes on with the state `s` |
| `brk` | `return` or `break`: the body's `yield` returns false to the source |
| `emit v k` | `yield(v)`, then `k` of its answer |

When the body returns false the source gets to run what it has after its
own `yield`, which is `afterBreak`. A source that stops there returns. A
source that calls `yield` again is Go's runtime panic.
-/

namespace Collect

/-- What the body of a loop does for one value: `β` is what it yields, and
`σ` is the state the loop carries to the next value (Go's local
variables). -/
inductive Ctl (β σ : Type) where
  | cont : σ → Ctl β σ
  | brk : Ctl β σ
  | emit : β → (Bool → Ctl β σ) → Ctl β σ

/-- `if !yield(v) { return }`, and then the body ends with state `s`. -/
def Ctl.yieldThen (v : β) (s : σ) : Ctl β σ :=
  .emit v (fun b => if b then .cont s else .brk)

/-- `for _, u := range l { if !yield(u) { return } }`, and then the body ends
with the state `s`. -/
def Ctl.yieldAll : List β → σ → Ctl β σ
  | [], s => .cont s
  | u :: us, s => .emit u (fun b => if b then Ctl.yieldAll us s else .brk)

namespace Proc

/-- What a source does after its `yield` returned false and the loop
stopped: it reads on if it wants to, and returns. A call of `yield` is
Go's panic. -/
def afterBreak : Proc α → Proc β
  | .done => .done
  | .diverge => .diverge
  | .panic => .panic
  | .read t k => .read t k.afterBreak
  | .emit _ _ => .panic

end Proc

/-- What a source does after its loop stopped, a second time, is the same:
the first `afterBreak` left no `yield` to turn into a panic. -/
theorem afterBreak_afterBreak (p : Proc α) :
    ((p.afterBreak : Proc β).afterBreak : Proc γ) = p.afterBreak := by
  induction p with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simp only [Proc.afterBreak, ih]
  | emit v k ih => rfl

/-- Run a body: `cont` resumes the source with `go`, and `brk` with `stop`. -/
def Ctl.run : Ctl β σ → (σ → Proc β) → Proc β → Proc β
  | .cont s, go, _ => go s
  | .brk, _, stop => stop
  | .emit v k, go, stop => .emit v (fun b => (k b).run go stop)

/-- `for v := range c { body }` followed by `after`, which runs when the
source returns and the loop did not. `s` is the state before the first
value. Reads are relayed, and a source that never returns makes a loop that
never returns. -/
def forRange (body : σ → α → Ctl β σ) (after : σ → Proc β) : Proc α → σ → Proc β
  | .done, s => after s
  | .diverge, _ => .diverge
  | .panic, _ => .panic
  | .read t k, s => .read t (forRange body after k s)
  | .emit v k, s =>
    (body s v).run (fun s' => forRange body after (k true) s') (Proc.afterBreak (k false))

end Collect
