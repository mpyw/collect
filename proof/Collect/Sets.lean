import Collect.Keyed
import Collect.Chain

/-!
# The set operations: `Diff` and `Intersect`

`DiffBy`, `DiffFunc`, `DiffKeys`, `DiffAssocBy` and `IntersectBy`,
`IntersectFunc`, `IntersectKeys`, `IntersectAssocBy` take another collection,
`other`, and read it whole before they read the collection: a first loop
keeps what they need of it (a set of keys, the values, or the last value of
each key), and a second loop is `Filter` of the collection by that.

The Go loops of the eight are the same loop with a different set (a copy for
`KeyedCollection`), so one definition, `setOp`, is the shape: `step` is what
the first loop keeps for a value of `other`, `s` is what it has kept before
the first, and `keep` says, with what it kept, whether the second loop
yields a value. `diff_by.go:6-23` is `keep = f v ∉ in`, and
`intersect_by.go:6-18` is `keep = f v ∈ in`; the differential test holds each
Go copy to its instance.
-/

namespace Collect

open Proc

variable {α β σ κ ε ι : Type}

namespace Proc

/-- The first loop, `for o := range other.Seq() { ... }`, and then
`for v := range c.Seq() { if keep(v) && !yield(v) { return } }`, which is the
loop of `Filter` (`filter.go:5-11`). -/
def setOp (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) (c : Proc α) (other : Proc β) :
    Proc α :=
  foldDo step (fun st => filter (keep st) c) other s

/-- `Collection.DiffBy`, `diff_by.go:6-23`: the values whose key, as `f`
gives it, is not the key of a value of `other`. -/
def diffBy [DecidableEq κ] (f : α → κ) (c other : Proc α) : Proc α :=
  setOp (fun ks v => f v :: ks) [] (fun ks v => decide (f v ∉ ks)) c other

/-- `Collection.IntersectBy`, `intersect_by.go:6-18`. -/
def intersectBy [DecidableEq κ] (f : α → κ) (c other : Proc α) : Proc α :=
  setOp (fun ks v => f v :: ks) [] (fun ks v => decide (f v ∈ ks)) c other

/-- `KeyedCollection.DiffBy`, `diff_by.go:28-37`: `other.Values()` is read,
and a pair is dropped when the key of its value is among them. -/
def diffByKeyed [DecidableEq κ] (f : β → κ) (c other : Proc (ι × β)) : Proc (ι × β) :=
  setOp (fun ks v => f v :: ks) [] (fun ks p => decide (f p.2 ∉ ks)) c (values other)

/-- `KeyedCollection.IntersectBy`, `intersect_by.go:23-35`. -/
def intersectByKeyed [DecidableEq κ] (f : β → κ) (c other : Proc (ι × β)) : Proc (ι × β) :=
  setOp (fun ks p => f p.2 :: ks) [] (fun ks p => decide (f p.2 ∈ ks)) c other

/-- `Collection.DiffFunc`, `diff_func.go:5-14`: `others := other.All()`, and a
value is dropped when `eq(v, o)` holds for some `o`. `eq` takes the
collection's value first. -/
def diffFunc (eq : α → α → Bool) (c other : Proc α) : Proc α :=
  setOp (fun os v => os ++ [v]) [] (fun os v => !os.any (eq v)) c other

/-- `Collection.IntersectFunc`, `intersect_func.go:6-15`. -/
def intersectFunc (eq : α → α → Bool) (c other : Proc α) : Proc α :=
  setOp (fun os v => os ++ [v]) [] (fun os v => os.any (eq v)) c other

/-- `KeyedCollection.DiffFunc`, `diff_func.go:18-27`: `other.Values().All()`,
and `eq` of the pair's value. -/
def diffFuncKeyed (eq : β → β → Bool) (c other : Proc (ι × β)) : Proc (ι × β) :=
  setOp (fun os v => os ++ [v]) [] (fun os p => !os.any (eq p.2)) c (values other)

/-- `KeyedCollection.IntersectFunc`, `intersect_func.go:19-28`. -/
def intersectFuncKeyed (eq : β → β → Bool) (c other : Proc (ι × β)) : Proc (ι × β) :=
  setOp (fun os v => os ++ [v]) [] (fun os p => os.any (eq p.2)) c (values other)

/-- `KeyedCollection.DiffKeys`, `diff_keys.go:5-17`. -/
def diffKeys [DecidableEq κ] (c other : Proc (κ × β)) : Proc (κ × β) :=
  setOp (fun ks p => p.1 :: ks) [] (fun ks p => decide (p.1 ∉ ks)) c other

/-- `KeyedCollection.IntersectKeys`, `intersect_keys.go:6-18`. -/
def intersectKeys [DecidableEq κ] (c other : Proc (κ × β)) : Proc (κ × β) :=
  setOp (fun ks p => p.1 :: ks) [] (fun ks p => decide (p.1 ∈ ks)) c other

/-- `KeyedCollection.DiffAssocBy`, `diff_assoc_by.go:7-22`: `theirs[k] =
f(v)`, so a key `other` has twice keeps the last, and a pair is dropped
(`continue`) when `theirs` has its key with `f` of its value. -/
def diffAssocBy [DecidableEq κ] [DecidableEq ε] (f : β → ε) (c other : Proc (κ × β)) :
    Proc (κ × β) :=
  setOp (fun acc p => upsert acc p.1 (f p.2)) []
    (fun acc p => !decide (lookupKey acc p.1 = some (f p.2))) c other

/-- `KeyedCollection.IntersectAssocBy`, `intersect_assoc_by.go:7-19`. -/
def intersectAssocBy [DecidableEq κ] [DecidableEq ε] (f : β → ε) (c other : Proc (κ × β)) :
    Proc (κ × β) :=
  setOp (fun acc p => upsert acc p.1 (f p.2)) []
    (fun acc p => decide (lookupKey acc p.1 = some (f p.2))) c other

end Proc

/-! ## What every set operation does -/

theorem tags_filter (keep : α → Bool) (c : Proc α) : (filter keep c).tags = c.tags := by
  unfold filter
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa [tags] using ih
  | emit v k ih => by_cases h : keep v = true <;> simp [h, ih, tags]

theorem tags_map (f : α → β) (c : Proc α) : (map f c).tags = c.tags := by
  unfold map
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa [tags] using ih
  | emit v k ih => simp [ih, tags]

theorem setOp_wf (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) {c : Proc α} {other : Proc β}
    (hc : Wf c) (ho : Wf other) : Wf (setOp step s keep c other) :=
  foldDo_wf _ _ (fun _ => filter_wf _ hc) ho s

/-- `other` whole first, and then the collection: the reads in order. A source
that does not return as `other` means the collection is never read. -/
theorem tags_setOp (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) (c : Proc α)
    (other : Proc β) :
    (setOp step s keep c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) := by
  unfold setOp
  rw [tags_foldDo, tags_filter]

theorem fin_setOp (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) (c : Proc α)
    (other : Proc β) :
    (setOp step s keep c other).fin = if other.fin = .returned then c.fin else other.fin := by
  unfold setOp
  rw [fin_foldDo]
  split
  · exact fin_filter _ c
  · rfl

/-- The values: those of the collection that `keep` says yes to, with what the
first loop kept of `other`. Nothing is yielded when `other` does not return. -/
theorem out_setOp (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) (c : Proc α)
    (other : Proc β) :
    (setOp step s keep c other).out =
      if other.fin = .returned then c.out.filter (keep (other.out.foldl step s)) else [] := by
  unfold setOp
  rw [out_foldDo]
  split
  · exact out_filter _ c
  · rfl

theorem evs_setOp (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) (c : Proc α)
    (other : Proc β) :
    (setOp step s keep c other).evs = other.tags.map Event.read ++
      (if other.fin = .returned then (filter (keep (other.out.foldl step s)) c).evs else []) := by
  unfold setOp
  rw [evs_foldDo]

/-- For every consumer, the reads of `other` come first and no `yield` before
them: a run of `setOp` against any consumer starts with all of the reads of
`other`, when `other` returns. -/
theorem setOp_reads_other_first (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) {c : Proc α}
    {other : Proc β} (hc : Wf c) (ho : Wf other) (a : Nat → Bool) (n : Nat)
    (h : other.fin = .returned) :
    ∃ rest, ((setOp step s keep c other).run a n false).1 =
      other.tags.map Event.read ++ rest := by
  rw [(setOp_wf step s keep hc ho).run_eq, evs_setOp, if_pos h]
  generalize (filter (keep (other.out.foldl step s)) c).evs = es
  refine ⟨cutEvs a n es, ?_⟩
  induction other.tags with
  | nil => rfl
  | cons t ts ih => simpa [cutEvs] using ih

/-- A source that does not return, as `other`: nothing is yielded and the
collection is not read. -/
theorem setOp_other_diverges (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) (c : Proc α)
    {other : Proc β} (ho : other.fin ≠ .returned) :
    (setOp step s keep c other).tags = other.tags ∧ (setOp step s keep c other).out = [] ∧
      (setOp step s keep c other).fin = other.fin := by
  rw [tags_setOp, out_setOp, fin_setOp]
  simp [ho]

/-! ## The eight methods: protocol -/

theorem diffBy_wf [DecidableEq κ] (f : α → κ) {c other : Proc α} (hc : Wf c) (ho : Wf other) :
    Wf (diffBy f c other) := setOp_wf _ _ _ hc ho

theorem intersectBy_wf [DecidableEq κ] (f : α → κ) {c other : Proc α} (hc : Wf c)
    (ho : Wf other) : Wf (intersectBy f c other) := setOp_wf _ _ _ hc ho

theorem diffByKeyed_wf [DecidableEq κ] (f : β → κ) {c other : Proc (ι × β)} (hc : Wf c)
    (ho : Wf other) : Wf (diffByKeyed f c other) := setOp_wf _ _ _ hc (map_wf _ ho)

theorem intersectByKeyed_wf [DecidableEq κ] (f : β → κ) {c other : Proc (ι × β)} (hc : Wf c)
    (ho : Wf other) : Wf (intersectByKeyed f c other) := setOp_wf _ _ _ hc ho

theorem diffFunc_wf (eq : α → α → Bool) {c other : Proc α} (hc : Wf c) (ho : Wf other) :
    Wf (diffFunc eq c other) := setOp_wf _ _ _ hc ho

theorem intersectFunc_wf (eq : α → α → Bool) {c other : Proc α} (hc : Wf c) (ho : Wf other) :
    Wf (intersectFunc eq c other) := setOp_wf _ _ _ hc ho

theorem diffFuncKeyed_wf (eq : β → β → Bool) {c other : Proc (ι × β)} (hc : Wf c)
    (ho : Wf other) : Wf (diffFuncKeyed eq c other) := setOp_wf _ _ _ hc (map_wf _ ho)

theorem intersectFuncKeyed_wf (eq : β → β → Bool) {c other : Proc (ι × β)} (hc : Wf c)
    (ho : Wf other) : Wf (intersectFuncKeyed eq c other) := setOp_wf _ _ _ hc (map_wf _ ho)

theorem diffKeys_wf [DecidableEq κ] {c other : Proc (κ × β)} (hc : Wf c) (ho : Wf other) :
    Wf (diffKeys c other) := setOp_wf _ _ _ hc ho

theorem intersectKeys_wf [DecidableEq κ] {c other : Proc (κ × β)} (hc : Wf c) (ho : Wf other) :
    Wf (intersectKeys c other) := setOp_wf _ _ _ hc ho

theorem diffAssocBy_wf [DecidableEq κ] [DecidableEq ε] (f : β → ε) {c other : Proc (κ × β)}
    (hc : Wf c) (ho : Wf other) : Wf (diffAssocBy f c other) := setOp_wf _ _ _ hc ho

theorem intersectAssocBy_wf [DecidableEq κ] [DecidableEq ε] (f : β → ε) {c other : Proc (κ × β)}
    (hc : Wf c) (ho : Wf other) : Wf (intersectAssocBy f c other) := setOp_wf _ _ _ hc ho

/-- Every chain of the earlier methods goes on after a set operation, and
stops, for sources that stop. One theorem for the eight: the chain needs only
that what the set operation returns stops. -/
theorem setOp_chain_stops (ops : List (Op α)) (step : σ → β → σ) (s : σ)
    (keep : σ → α → Bool) {c : Proc α} {other : Proc β} (hc : Wf c) (ho : Wf other) :
    Stops (chain ops (setOp step s keep c other)) :=
  chain_stops ops (setOp_wf step s keep hc ho).stops

theorem diffBy_chain_stops [DecidableEq κ] (ops : List (Op α)) (f : α → κ) {c other : Proc α}
    (hc : Wf c) (ho : Wf other) : Stops (chain ops (diffBy f c other)) :=
  setOp_chain_stops ops _ _ _ hc ho

theorem intersectBy_chain_stops [DecidableEq κ] (ops : List (Op α)) (f : α → κ)
    {c other : Proc α} (hc : Wf c) (ho : Wf other) :
    Stops (chain ops (intersectBy f c other)) :=
  setOp_chain_stops ops _ _ _ hc ho

theorem diffFunc_chain_stops (ops : List (Op α)) (eq : α → α → Bool) {c other : Proc α}
    (hc : Wf c) (ho : Wf other) : Stops (chain ops (diffFunc eq c other)) :=
  setOp_chain_stops ops _ _ _ hc ho

theorem intersectFunc_chain_stops (ops : List (Op α)) (eq : α → α → Bool) {c other : Proc α}
    (hc : Wf c) (ho : Wf other) : Stops (chain ops (intersectFunc eq c other)) :=
  setOp_chain_stops ops _ _ _ hc ho

theorem diffKeys_chain_stops [DecidableEq κ] (ops : List (Op (κ × β))) {c other : Proc (κ × β)}
    (hc : Wf c) (ho : Wf other) : Stops (chain ops (diffKeys c other)) :=
  setOp_chain_stops ops _ _ _ hc ho

theorem intersectKeys_chain_stops [DecidableEq κ] (ops : List (Op (κ × β)))
    {c other : Proc (κ × β)} (hc : Wf c) (ho : Wf other) :
    Stops (chain ops (intersectKeys c other)) :=
  setOp_chain_stops ops _ _ _ hc ho

theorem diffAssocBy_chain_stops [DecidableEq κ] [DecidableEq ε] (ops : List (Op (κ × β)))
    (f : β → ε) {c other : Proc (κ × β)} (hc : Wf c) (ho : Wf other) :
    Stops (chain ops (diffAssocBy f c other)) :=
  setOp_chain_stops ops _ _ _ hc ho

theorem intersectAssocBy_chain_stops [DecidableEq κ] [DecidableEq ε] (ops : List (Op (κ × β)))
    (f : β → ε) {c other : Proc (κ × β)} (hc : Wf c) (ho : Wf other) :
    Stops (chain ops (intersectAssocBy f c other)) :=
  setOp_chain_stops ops _ _ _ hc ho

/-! ## Reads, method by method

All of them are `tags_setOp`: `other` whole, then the collection. The keyed
`DiffBy` and `DiffFunc` read `other.Values()`, which reads as `other` does. -/

theorem tags_diffBy [DecidableEq κ] (f : α → κ) (c other : Proc α) :
    (diffBy f c other).tags = other.tags ++ (if other.fin = .returned then c.tags else []) :=
  tags_setOp _ _ _ _ _

theorem tags_intersectBy [DecidableEq κ] (f : α → κ) (c other : Proc α) :
    (intersectBy f c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) :=
  tags_setOp _ _ _ _ _

theorem tags_diffFunc (eq : α → α → Bool) (c other : Proc α) :
    (diffFunc eq c other).tags = other.tags ++ (if other.fin = .returned then c.tags else []) :=
  tags_setOp _ _ _ _ _

theorem tags_intersectFunc (eq : α → α → Bool) (c other : Proc α) :
    (intersectFunc eq c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) :=
  tags_setOp _ _ _ _ _

theorem tags_diffByKeyed [DecidableEq κ] (f : β → κ) (c other : Proc (ι × β)) :
    (diffByKeyed f c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) := by
  unfold diffByKeyed
  rw [tags_setOp, values, tags_map, fin_map]

theorem tags_diffFuncKeyed (eq : β → β → Bool) (c other : Proc (ι × β)) :
    (diffFuncKeyed eq c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) := by
  unfold diffFuncKeyed
  rw [tags_setOp, values, tags_map, fin_map]

theorem tags_intersectByKeyed [DecidableEq κ] (f : β → κ) (c other : Proc (ι × β)) :
    (intersectByKeyed f c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) :=
  tags_setOp _ _ _ _ _

theorem tags_intersectFuncKeyed (eq : β → β → Bool) (c other : Proc (ι × β)) :
    (intersectFuncKeyed eq c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) := by
  unfold intersectFuncKeyed
  rw [tags_setOp, values, tags_map, fin_map]

theorem tags_diffKeys [DecidableEq κ] (c other : Proc (κ × β)) :
    (diffKeys c other).tags = other.tags ++ (if other.fin = .returned then c.tags else []) :=
  tags_setOp _ _ _ _ _

theorem tags_intersectKeys [DecidableEq κ] (c other : Proc (κ × β)) :
    (intersectKeys c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) :=
  tags_setOp _ _ _ _ _

theorem tags_diffAssocBy [DecidableEq κ] [DecidableEq ε] (f : β → ε) (c other : Proc (κ × β)) :
    (diffAssocBy f c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) :=
  tags_setOp _ _ _ _ _

theorem tags_intersectAssocBy [DecidableEq κ] [DecidableEq ε] (f : β → ε)
    (c other : Proc (κ × β)) :
    (intersectAssocBy f c other).tags =
      other.tags ++ (if other.fin = .returned then c.tags else []) :=
  tags_setOp _ _ _ _ _

/-- Calling any of them reads nothing, which `Eager` does not manage: a call
is a `Call.ret` of the process, and the reads are of the run. -/
def setOpCall (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) (c : Proc α) (other : Proc β) :
    Call α := .ret (setOp step s keep c other)

theorem setOpCall_reads (step : σ → β → σ) (s : σ) (keep : σ → α → Bool) (c : Proc α)
    (other : Proc β) : (setOpCall step s keep c other).reads = 0 := rfl

/-- Building a chain with a set operation in it reads nothing either. -/
theorem setOp_then_chain_call_reads (ops : List (Op α)) (step : σ → β → σ) (s : σ)
    (keep : σ → α → Bool) (c : Proc α) (other : Proc β) :
    ((setOpCall step s keep c other).bind (fun p => chainCall ops p)).reads = 0 := by
  have h : (setOpCall step s keep c other).Returns := Call.Returns.ret _
  rw [Call.reads_bind _ h]
  show 0 + (chainCall ops _).reads = 0
  rw [chainCall_reads]

/-! ## Values -/

theorem mem_foldl_cons (g : β → κ) (l : List β) (s : List κ) (x : κ) :
    x ∈ l.foldl (fun ks v => g v :: ks) s ↔ x ∈ s ∨ x ∈ l.map g := by
  induction l generalizing s with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.mem_cons, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

theorem any_foldl_snoc (p : β → Bool) (l s : List β) :
    (l.foldl (fun os v => os ++ [v]) s).any p = (s ++ l).any p := by
  rw [foldl_snoc]

theorem out_diffBy [DecidableEq κ] (f : α → κ) (c other : Proc α) :
    (diffBy f c other).out = if other.fin = .returned then
      c.out.filter (fun v => decide (f v ∉ other.out.map f)) else [] := by
  unfold diffBy
  rw [out_setOp]
  split
  · congr 1
    funext v
    simp only [decide_eq_decide, mem_foldl_cons, List.not_mem_nil, false_or]
  · rfl

theorem out_intersectBy [DecidableEq κ] (f : α → κ) (c other : Proc α) :
    (intersectBy f c other).out = if other.fin = .returned then
      c.out.filter (fun v => decide (f v ∈ other.out.map f)) else [] := by
  unfold intersectBy
  rw [out_setOp]
  split
  · congr 1
    funext v
    simp only [decide_eq_decide, mem_foldl_cons, List.not_mem_nil, false_or]
  · rfl

theorem out_diffFunc (eq : α → α → Bool) (c other : Proc α) :
    (diffFunc eq c other).out = if other.fin = .returned then
      c.out.filter (fun v => !other.out.any (eq v)) else [] := by
  unfold diffFunc
  rw [out_setOp]
  split
  · congr 1
    funext v
    simp only [foldl_snoc, List.nil_append]
  · rfl

theorem out_intersectFunc (eq : α → α → Bool) (c other : Proc α) :
    (intersectFunc eq c other).out = if other.fin = .returned then
      c.out.filter (fun v => other.out.any (eq v)) else [] := by
  unfold intersectFunc
  rw [out_setOp]
  split
  · congr 1
    funext v
    simp only [foldl_snoc, List.nil_append]
  · rfl

/-- Each pair keeps its own key: only the value is compared, with the values
of `other`. -/
theorem out_diffByKeyed [DecidableEq κ] (f : β → κ) (c other : Proc (ι × β)) :
    (diffByKeyed f c other).out = if other.fin = .returned then
      c.out.filter (fun p => decide (f p.2 ∉ other.out.map (fun q => f q.2))) else [] := by
  unfold diffByKeyed
  rw [out_setOp, values, out_map, fin_map]
  split
  · congr 1
    funext v
    simp only [decide_eq_decide, mem_foldl_cons, List.not_mem_nil, false_or, List.map_map,
      Function.comp_def]
  · rfl

theorem out_intersectByKeyed [DecidableEq κ] (f : β → κ) (c other : Proc (ι × β)) :
    (intersectByKeyed f c other).out = if other.fin = .returned then
      c.out.filter (fun p => decide (f p.2 ∈ other.out.map (fun q => f q.2))) else [] := by
  unfold intersectByKeyed
  rw [out_setOp]
  split
  · congr 1
    funext v
    simp only [decide_eq_decide, mem_foldl_cons, List.not_mem_nil, false_or]
  · rfl

theorem out_diffFuncKeyed (eq : β → β → Bool) (c other : Proc (ι × β)) :
    (diffFuncKeyed eq c other).out = if other.fin = .returned then
      c.out.filter (fun p => !(other.out.map (·.2)).any (eq p.2)) else [] := by
  unfold diffFuncKeyed
  rw [out_setOp, values, out_map, fin_map]
  split
  · congr 1
    funext v
    simp only [foldl_snoc, List.nil_append]
  · rfl

theorem out_intersectFuncKeyed (eq : β → β → Bool) (c other : Proc (ι × β)) :
    (intersectFuncKeyed eq c other).out = if other.fin = .returned then
      c.out.filter (fun p => (other.out.map (·.2)).any (eq p.2)) else [] := by
  unfold intersectFuncKeyed
  rw [out_setOp, values, out_map, fin_map]
  split
  · congr 1
    funext v
    simp only [foldl_snoc, List.nil_append]
  · rfl

theorem out_diffKeys [DecidableEq κ] (c other : Proc (κ × β)) :
    (diffKeys c other).out = if other.fin = .returned then
      c.out.filter (fun p => decide (p.1 ∉ other.out.map (·.1))) else [] := by
  unfold diffKeys
  rw [out_setOp]
  split
  · congr 1
    funext v
    simp only [decide_eq_decide, mem_foldl_cons, List.not_mem_nil, false_or]
  · rfl

theorem out_intersectKeys [DecidableEq κ] (c other : Proc (κ × β)) :
    (intersectKeys c other).out = if other.fin = .returned then
      c.out.filter (fun p => decide (p.1 ∈ other.out.map (·.1))) else [] := by
  unfold intersectKeys
  rw [out_setOp]
  split
  · congr 1
    funext v
    simp only [decide_eq_decide, mem_foldl_cons, List.not_mem_nil, false_or]
  · rfl

/-- What `theirs[k]` is after the first loop of `DiffAssocBy`: the value `f`
gave for the last pair of `other` with the key. -/
theorem lookupKey_assoc [DecidableEq κ] (f : β → ε) (l : List (κ × β)) (q : κ) :
    lookupKey (l.foldl (fun acc p => upsert acc p.1 (f p.2)) []) q =
      (l.reverse.find? (fun p => p.1 = q)).map (fun p => f p.2) := by
  have h : l.foldl (fun acc p => upsert acc p.1 (f p.2)) [] =
      collapse (l.map (fun p => (p.1, f p.2))) := by
    unfold collapse
    rw [List.foldl_map]
  rw [h, lookupKey_collapse, ← List.map_reverse, List.find?_map]
  simp [Function.comp_def, Option.map_map]

theorem out_diffAssocBy [DecidableEq κ] [DecidableEq ε] (f : β → ε) (c other : Proc (κ × β)) :
    (diffAssocBy f c other).out = if other.fin = .returned then
      c.out.filter (fun p => !decide
        ((other.out.reverse.find? (fun q => q.1 = p.1)).map (fun q => f q.2) = some (f p.2)))
      else [] := by
  unfold diffAssocBy
  rw [out_setOp]
  split
  · congr 1
    funext p
    rw [lookupKey_assoc]
  · rfl

theorem out_intersectAssocBy [DecidableEq κ] [DecidableEq ε] (f : β → ε)
    (c other : Proc (κ × β)) :
    (intersectAssocBy f c other).out = if other.fin = .returned then
      c.out.filter (fun p => decide
        ((other.out.reverse.find? (fun q => q.1 = p.1)).map (fun q => f q.2) = some (f p.2)))
      else [] := by
  unfold intersectAssocBy
  rw [out_setOp]
  split
  · congr 1
    funext p
    rw [lookupKey_assoc]
  · rfl

end Collect
