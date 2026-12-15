import Collect.Try
import Collect.TerminalsClaims
import Collect.GroupsMust

/-!
# What the `Try` types do

The lazy methods of the `Try` types are the earlier methods over results:
`Map` is `map` of `bind`, `Filter` and `SkipErrors` are `filterMap`, `Take`
and `Skip` are `take` and `skip`, and `Must` is `mustEnsure` of `toOption`.
Each `_eq` says so, so each has the protocol, the reads and the values that
were proved of the method it is. `TakeWhile` is a loop of its own, proved
here. The methods that return a value are `Loop`s, so `run_value`,
`run_early` and `run_reads` give what each returns and reads.
-/

namespace Collect

open Proc

variable {ε α β κ : Type} {t : Nat}

/-! ## The list functions -/

/-- Whether a result is a value. -/
def isOkR : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- The first error of a list of results. -/
def firstErr (l : List (Except ε α)) : Option ε := (Proc.errorsOf l).head?

/-- The values of a list of results. -/
def oks (l : List (Except ε α)) : List α := l.filterMap Except.toOption

/-- What `Filter` does to a result: an error passes, and so does a value
`keep` says yes to. An error of `keep` takes the place of the value. -/
def filterTryOpt (keep : α → Except ε Bool) : Except ε α → Option (Except ε α)
  | .error e => some (.error e)
  | .ok v => match keep v with
    | .error e => some (.error e)
    | .ok true => some (.ok v)
    | .ok false => none

/-- What `TakeWhile` yields of a list of results. -/
def takeWhileTryL (m : α → Except ε Bool) : List (Except ε α) → List (Except ε α)
  | [] => []
  | .error e :: rs => .error e :: takeWhileTryL m rs
  | .ok v :: rs => match m v with
    | .error e => [.error e]
    | .ok true => .ok v :: takeWhileTryL m rs
    | .ok false => []

/-- How many results `TakeWhile` reads of a list: up to and including the
value that ends it, or all of them. -/
def takeWhileTryReads (m : α → Except ε Bool) : List (Except ε α) → Nat
  | [] => 0
  | .error _ :: rs => takeWhileTryReads m rs + 1
  | .ok v :: rs => match m v with
    | .ok true => takeWhileTryReads m rs + 1
    | _ => 1

/-! ## The lazy methods are the earlier ones -/

theorem tryOf_eq (c : Proc α) : (tryOf c : Proc (Except ε α)) = map .ok c := rfl

theorem mapTry_eq (f : α → Except ε β) (c : Proc (Except ε α)) :
    mapTry f c = map (fun r => r.bind f) c := by
  unfold mapTry map
  congr 1
  funext s r
  cases r <;> rfl

theorem filterTry_eq (keep : α → Except ε Bool) (c : Proc (Except ε α)) :
    filterTry keep c = filterMap (filterTryOpt keep) c := by
  unfold filterTry filterMap
  congr 1
  funext s r
  cases r with
  | error e => rfl
  | ok v =>
    simp only [filterTryBody, filterTryOpt]
    cases keep v with
    | error e => rfl
    | ok b => cases b <;> rfl

theorem skipErrors_eq (c : Proc (Except ε α)) : skipErrors c = filterMap Except.toOption c := by
  unfold skipErrors filterMap
  congr 1
  funext s r
  cases r <;> rfl

theorem must_eq (c : Proc (Except ε α)) : must c = mustEnsure Except.toOption c := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simp [must, mustEnsure, ih]
  | emit r k ih =>
    cases r with
    | error e => rfl
    | ok v => simp [must, mustEnsure, Except.toOption, ih]

/-! ## T1: the lazy methods stop -/

theorem tryOf_stops {c : Proc α} (h : Stops c) : Stops (tryOf c : Proc (Except ε α)) :=
  map_stops _ h

theorem mapTry_stops (f : α → Except ε β) {c : Proc (Except ε α)} (h : Stops c) :
    Stops (mapTry f c) := by
  rw [mapTry_eq]; exact map_stops _ h

theorem filterTry_stops (keep : α → Except ε Bool) {c : Proc (Except ε α)} (h : Stops c) :
    Stops (filterTry keep c) := by
  rw [filterTry_eq]; exact filterMap_stops _ h

theorem takeWhileTry_wf (m : α → Except ε Bool) {c : Proc (Except ε α)} (h : Wf c) :
    Wf (takeWhileTry m c) :=
  forRange_wf (fun _ r => by
    unfold takeWhileTryBody
    split
    · exact Ctl.yieldThen_wf _ _
    · split
      · exact Ctl.Wf.emit rfl Ctl.Wf.brk
      · exact Ctl.yieldThen_wf _ _
      · exact Ctl.Wf.brk) (fun _ => Wf.done) h ()

theorem takeWhileTry_stops (m : α → Except ε Bool) {c : Proc (Except ε α)} (h : Stops c) :
    Stops (takeWhileTry m c) :=
  (takeWhileTry_wf m h.wf).stops

theorem takeTry_stops (n : Int) {c : Proc (Except ε α)} (h : Stops c) : Stops (takeTry n c) :=
  take_stops n h

theorem skipTry_stops (n : Int) {c : Proc (Except ε α)} (h : Stops c) : Stops (skipTry n c) :=
  skip_stops n h

theorem skipErrors_stops {c : Proc (Except ε α)} (h : Stops c) : Stops (skipErrors c) := by
  rw [skipErrors_eq]; exact filterMap_stops _ h

theorem keysTry_stops {c : Proc (Except ε (κ × α))} (h : Stops c) : Stops (keysTry c) :=
  mapTry_stops _ h

theorem valuesTry_stops {c : Proc (Except ε (κ × α))} (h : Stops c) : Stops (valuesTry c) :=
  mapTry_stops _ h

theorem partitionErrors_stops {c : Proc (Except ε α)} (h : Stops c) :
    Stops (partitionErrorsValues c) ∧ Stops (partitionErrorsErrors c) :=
  ⟨(readAllThen_wf _ h.wf).stops, (readAllThen_wf _ h.wf).stops⟩

/-! ## T2: what they yield. An error stays where it was -/

theorem out_mapTry (f : α → Except ε β) (c : Proc (Except ε α)) :
    (mapTry f c).out = c.out.map (fun r => r.bind f) := by
  rw [mapTry_eq, out_map]

/-- An error from before `Map` is yielded as it is, at its place, and `f`
is not called with it. -/
theorem mapTry_error (f : α → Except ε β) (e : ε) : (Except.error e : Except ε α).bind f = .error e :=
  rfl

theorem out_filterTry (keep : α → Except ε Bool) (c : Proc (Except ε α)) :
    (filterTry keep c).out = c.out.filterMap (filterTryOpt keep) := by
  rw [filterTry_eq, out_filterMap]

theorem out_skipErrors (c : Proc (Except ε α)) : (skipErrors c).out = oks c.out := by
  rw [skipErrors_eq, out_filterMap]; rfl

theorem out_takeWhileTry (m : α → Except ε Bool) (c : Proc (Except ε α)) :
    (takeWhileTry m c).out = takeWhileTryL m c.out := by
  unfold takeWhileTry
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simpa using ih
  | emit r k ih =>
    cases r with
    | error e => simp [takeWhileTryBody, takeWhileTryL, Ctl.yieldThen, ih]
    | ok v =>
      cases hm : m v with
      | error e => simp [takeWhileTryBody, takeWhileTryL, hm]
      | ok b => cases b <;> simp [takeWhileTryBody, takeWhileTryL, hm, Ctl.yieldThen, ih]

theorem out_partitionErrors (c : Proc (Except ε α)) (hc : c.fin = .returned) :
    (partitionErrorsValues c).out = oks c.out ∧
      (partitionErrorsErrors c).out = Proc.errorsOf c.out :=
  ⟨out_readAllThen _ _ hc, out_readAllThen _ _ hc⟩

/-- `Must` yields the values up to the first error, and panics there. -/
theorem isSome_toOption : (fun r : Except ε α => r.toOption.isSome) = isOkR := by
  funext r; cases r <;> rfl

theorem out_must (c : Proc (Except ε α)) :
    (must c).out = oks (c.out.takeWhile isOkR) := by
  rw [must_eq, out_mustEnsure, isSome_toOption]; rfl

/-! ## T3: what they read -/

theorem nreads_mapTry (f : α → Except ε β) (c : Proc (Except ε α)) :
    (mapTry f c).nreads = c.nreads := by
  rw [mapTry_eq, nreads_map]

theorem nreads_filterTry (keep : α → Except ε Bool) (c : Proc (Except ε α)) :
    (filterTry keep c).nreads = c.nreads := by
  rw [filterTry_eq, nreads_filterMap]

theorem nreads_skipErrors (c : Proc (Except ε α)) : (skipErrors c).nreads = c.nreads := by
  rw [skipErrors_eq, nreads_filterMap]

/-- `TakeWhile` reads no result past the value that ends it: one that
`match` says no to, or one `match` fails on. An error from before does not
end it. -/
theorem Source.nreads_takeWhileTry {c : Proc (Except ε α)} (h : Source t c)
    (m : α → Except ε Bool) : (takeWhileTry m c).nreads = takeWhileTryReads m c.out := by
  unfold takeWhileTry
  induction h with
  | done => rfl
  | diverge => rfl
  | @step r k hf _ ih =>
    cases r with
    | error e => simp [takeWhileTryBody, takeWhileTryReads, Ctl.yieldThen, ih]
    | ok v =>
      cases hm : m v with
      | error e => simp [takeWhileTryBody, takeWhileTryReads, hm, hf]
      | ok b =>
        cases b <;> simp [takeWhileTryBody, takeWhileTryReads, hm, hf, Ctl.yieldThen, ih]

/-- The halves of `PartitionErrors` read every result before they yield the
first, as `Partition`'s do. -/
theorem nreads_partitionErrors (c : Proc (Except ε α)) :
    (partitionErrorsValues c).nreads = c.nreads ∧ (partitionErrorsErrors c).nreads = c.nreads :=
  ⟨nreads_readAllThen _ c, nreads_readAllThen _ c⟩

theorem Source.nreads_must {c : Proc (Except ε α)} (h : Source t c) :
    (must c).nreads = min ((c.out.takeWhile isOkR).length + 1) c.nreads := by
  rw [must_eq, h.nreads_mustEnsure, isSome_toOption]

/-! ## T4: the methods that return a value stop at the first error -/

theorem allTryLoop_go (l : List (Except ε α)) (buf : List α) :
    (allTryLoop.go l buf).res = (match firstErr l with
      | some e => .inr (.error e)
      | none => .inl (buf ++ oks l)) ∧
    (allTryLoop.go l buf).skipped = (l.takeWhile isOkR).length := by
  induction l generalizing buf with
  | nil => simp [Loop.go, firstErr, Proc.errorsOf, oks]
  | cons r rs ih =>
    cases r with
    | error e =>
      rw [Loop.go_cons_ret _ _ _ _ false _ rfl]
      simp [firstErr, Proc.errorsOf, isOkR]
    | ok v =>
      obtain ⟨h1, h2⟩ := ih (buf ++ [v])
      rw [Loop.go_cons_cont _ _ _ _ _ false rfl]
      refine ⟨?_, by rw [h2]; rfl⟩
      simp only [h1, firstErr, Proc.errorsOf]
      cases (Proc.errorsOf rs).head? <;> simp [oks, Except.toOption]

/-- `All` returns the first error, wherever it is, and whatever the source
does after it: one cut where it would go on, even. -/
theorem allTry_error {c : Proc (Except ε α)} (hc : Wf c) (e : ε) (he : firstErr c.out = some e) :
    (allTry c).final = .ret (.error e) :=
  run_early _ hc _ (by show (allTryLoop.go c.out []).res = _; rw [(allTryLoop_go c.out []).1, he])

theorem allTry_ok {c : Proc (Except ε α)} (hc : Wf c) (hr : c.fin = .returned)
    (he : firstErr c.out = none) : (allTry c).final = .ret (.ok (oks c.out)) := by
  have := run_value allTryLoop hc hr
  unfold allTry
  rw [this]
  unfold Loop.value Loop.valueFrom
  rw [(allTryLoop_go c.out allTryLoop.init).1, he]
  rfl

/-- `All` reads up to and including the first error, and no further. -/
theorem allTry_reads {c : Proc (Except ε α)} (h : Source t c) :
    (allTry c).reads = min ((c.out.takeWhile isOkR).length + 1) c.out.length := by
  unfold allTry
  rw [run_reads _ h, (allTryLoop_go c.out _).2]

theorem eagerTry_eq (c : Proc (Except ε α)) : eagerTry c = allTry c := rfl

theorem countTryLoop_go (l : List (Except ε α)) (n : Nat) :
    (countTryLoop.go l n).res = (match firstErr l with
      | some e => .inr (.error e)
      | none => .inl (n + (oks l).length)) ∧
    (countTryLoop.go l n).skipped = (l.takeWhile isOkR).length := by
  induction l generalizing n with
  | nil => simp [Loop.go, firstErr, Proc.errorsOf, oks]
  | cons r rs ih =>
    cases r with
    | error e =>
      rw [Loop.go_cons_ret _ _ _ _ false _ rfl]
      simp [firstErr, Proc.errorsOf, isOkR]
    | ok v =>
      obtain ⟨h1, h2⟩ := ih (n + 1)
      rw [Loop.go_cons_cont _ _ _ _ _ false rfl]
      refine ⟨?_, by rw [h2]; rfl⟩
      simp only [h1, firstErr, Proc.errorsOf]
      cases (Proc.errorsOf rs).head? <;> simp [oks, Except.toOption]; omega

theorem countTry_error {c : Proc (Except ε α)} (hc : Wf c) (e : ε) (he : firstErr c.out = some e) :
    (countTry c).final = .ret (.error e) :=
  run_early _ hc _ (by show (countTryLoop.go c.out 0).res = _; rw [(countTryLoop_go c.out 0).1, he])

theorem countTry_reads {c : Proc (Except ε α)} (h : Source t c) :
    (countTry c).reads = min ((c.out.takeWhile isOkR).length + 1) c.out.length := by
  unfold countTry
  rw [run_reads _ h, (countTryLoop_go c.out _).2]

/-- `First` reads one result, and returns it: a value, or an error. -/
theorem firstTry_reads {c : Proc (Except ε α)} (h : Source t c) :
    (firstTry c).reads = min 1 c.out.length := by
  unfold firstTry
  rw [run_reads _ h]
  cases c.out <;> simp [Loop.go, firstTryLoop]

theorem firstTry_head {c : Proc (Except ε α)} (hc : Wf c) (r : Except ε α) (rs : List (Except ε α))
    (hv : c.out = r :: rs) : (firstTry c).final = .ret (r.map some) :=
  run_early _ hc _ (by rw [hv]; rfl)

/-- `EagerJoinErrors` reads every result, and keeps every value and every
error, in order. -/
theorem eagerJoinErrors_reads {c : Proc (Except ε α)} (h : Source t c) :
    (eagerJoinErrors c).reads = c.out.length :=
  foldl_reads_all _ _ _ _ h

theorem eagerJoinErrorsFold (l : List (Except ε α)) (a : List α) (es : List ε) :
    l.foldl joinStep (a, es) = (a ++ oks l, es ++ Proc.errorsOf l) := by
  induction l generalizing a es with
  | nil => simp [oks, Proc.errorsOf]
  | cons r rs ih =>
    cases r with
    | error e => simp only [List.foldl_cons, joinStep, ih, Proc.errorsOf, List.append_assoc]; rfl
    | ok v => simp only [List.foldl_cons, joinStep, ih, Proc.errorsOf, List.append_assoc]; rfl

theorem eagerJoinErrors_returns {c : Proc (Except ε α)} (hc : Wf c) (hr : c.fin = .returned) :
    (eagerJoinErrors c).final = .ret (oks c.out, Proc.errorsOf c.out) := by
  unfold eagerJoinErrors eagerJoinErrorsLoop
  rw [foldl_returns _ _ _ _ hc hr, eagerJoinErrorsFold]
  simp

end Collect
