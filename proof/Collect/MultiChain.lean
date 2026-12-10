import Collect.Chain
import Collect.Concat
import Collect.CrossJoin
import Collect.Keyed
import Collect.Combine
import Collect.Zip

/-!
# Chains over the result of a multi-source method

A method of several sources returns a collection like any other, so the
methods of the earlier slices go on after it: `a.Concat(b).Map(f).Take(n)`.
The chain theorems (`chain_wf`) need only that its source stops, which the
multi-source methods keep.
-/

namespace Collect

open Proc

theorem concat_chain_stops (ops : List (Op α)) {cs : List (Proc α)} (h : ∀ c ∈ cs, Wf c) :
    Stops (chain ops (concat cs)) :=
  chain_stops ops (concat_wf h).stops

theorem crossJoin_chain_stops (ops : List (Op (α × β))) {c : Proc α} {other : Proc β}
    (hc : Wf c) (ho : Wf other) : Stops (chain ops (crossJoin c other)) :=
  chain_stops ops (crossJoin_wf hc ho).stops

theorem union_chain_stops {κ : Type} [DecidableEq κ] (ops : List (Op (κ × α)))
    {c other : Proc (κ × α)} (hc : Wf c) (ho : Wf other) :
    Stops (chain ops (union c other)) :=
  chain_stops ops (union_wf hc ho).stops

theorem replace_chain_stops {κ : Type} [DecidableEq κ] (ops : List (Op (κ × α)))
    {c other : Proc (κ × α)} (hc : Wf c) (ho : Wf other) :
    Stops (chain ops (replace c other)) :=
  chain_stops ops (replace_wf hc ho).stops

/-- `Zip2` to `Zip5` too: the rows are lists, and a chain of the methods goes
on over them. -/
theorem zip_chain_stops [Inhabited α] (ops : List (Op (List α))) {cs : List (Proc α)}
    (h : ∀ c ∈ cs, Wf c) : Stops (chain ops (zip cs)) :=
  chain_stops ops (zip_wf h).stops

/-- `Combine` returns a collection that stops, so a chain on it does. -/
theorem combine_chain_stops (ops : List (Op (κ × α))) (ks : List κ) (vs : List α) :
    Stops (chain ops (emitAll (ks.zip vs))) :=
  chain_stops ops (emitAll_wf _).stops

end Collect
