import Collect.Chain
import Collect.Multi

/-!
# `Combine`: the one multi-source method that reads when it is called

`Combine` calls `All` on its keys and then on its values, so it reads both
whole before it returns, and what it returns reads nothing more. Every other
method of `Multi.lean` is lazy, like the methods of the earlier slices
(`chainCall_reads`), and `Combine` is the one beside `Eager` that is not.
-/

namespace Collect

open Proc

/-- `slices.Collect(c.Seq())`, `all.go:8`, as a call: it reads every value, and
goes on with the list of them. A source that does not return makes the call
read for ever. -/
def Call.readAll : Proc α → List α → (List α → Call β) → Call β
  | .done, buf, f => f buf
  | .diverge, _, _ => .diverge
  | .panic, _, _ => .panic
  | .read t k, buf, f => .read t (Call.readAll k buf f)
  | .emit v k, buf, f => Call.readAll (k true) (buf ++ [v]) f

/-- `Combine(keys, values)`, `combine.go:9-20`: `ks, vs := keys.All(),
values.All()`, an error if `len(ks) != len(vs)`, and otherwise the collection
that yields `ks[i], vs[i]` for each `i`, and reads nothing. -/
def combineCall (keys : Proc κ) (vals : Proc α) : Call (κ × α) :=
  Call.readAll keys [] (fun ks => Call.readAll vals [] (fun vs =>
    if ks.length = vs.length then .ret (emitAll (ks.zip vs)) else .err))

/-- How a call ends: with the collection, or not: `diverged` is a call that
reads for ever, and `err` is the error `Combine` returns. -/
inductive CallEnd (α : Type) where
  | returned : Proc α → CallEnd α
  | diverged : CallEnd α
  | panicked : CallEnd α
  | err : CallEnd α

def Call.final : Call α → CallEnd α
  | .ret c => .returned c
  | .read _ k => k.final
  | .diverge => .diverged
  | .panic => .panicked
  | .err => .err

/-- The reads of a call, as events. -/
def Call.events : Call α → List (Event β)
  | .ret _ => []
  | .read t k => Event.read t :: k.events
  | .diverge => []
  | .panic => []
  | .err => []

end Collect
