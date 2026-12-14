import Collect.WrappersDefs

/-!
# What the wrapper methods are, and that they stop

`WrappersDefs.lean` has the methods. Here is the protocol of each: after
`yield` returns false it calls it no more, so a chain after it stops too.
-/

namespace Collect

open Proc

variable {α β γ κ ε ρ : Type}

/-! ## The protocol: after `yield` returns false, they call it no more -/

theorem filterKV_wf (keep : κ → α → Bool) {c : Proc (κ × α)} (h : Wf c) :
    Wf (filterKV keep c) := filter_wf _ h

theorem mapKV_wf (f : κ → α → β) {c : Proc (κ × α)} (h : Wf c) : Wf (mapKV f c) :=
  map_wf _ h

theorem values_wf {c : Proc (κ × α)} (h : Wf c) : Wf (values c) := map_wf _ h

theorem whereInBy_wf [DecidableEq κ] (f : α → κ) (keys : List κ) {c : Proc α} (h : Wf c) :
    Wf (whereInBy f keys c) := filter_wf _ h

theorem whereInBy_stops [DecidableEq κ] (f : α → κ) (keys : List κ) {c : Proc α} (h : Stops c) :
    Stops (whereInBy f keys c) := (whereInBy_wf f keys h.wf).stops

theorem whereInByKV_wf [DecidableEq ε] (f : κ → α → ε) (keys : List ε) {c : Proc (κ × α)}
    (h : Wf c) : Wf (whereInByKV f keys c) := filterKV_wf _ h

theorem whereInByKV_stops [DecidableEq ε] (f : κ → α → ε) (keys : List ε) {c : Proc (κ × α)}
    (h : Stops c) : Stops (whereInByKV f keys c) := (whereInByKV_wf f keys h.wf).stops

theorem whereNotInBy_wf [DecidableEq κ] (f : α → κ) (keys : List κ) {c : Proc α} (h : Wf c) :
    Wf (whereNotInBy f keys c) := reject_wf _ h

theorem whereNotInBy_stops [DecidableEq κ] (f : α → κ) (keys : List κ) {c : Proc α}
    (h : Stops c) : Stops (whereNotInBy f keys c) := (whereNotInBy_wf f keys h.wf).stops

theorem whereNotInByKV_wf [DecidableEq ε] (f : κ → α → ε) (keys : List ε) {c : Proc (κ × α)}
    (h : Wf c) : Wf (whereNotInByKV f keys c) := reject_wf _ h

theorem whereNotInByKV_stops [DecidableEq ε] (f : κ → α → ε) (keys : List ε)
    {c : Proc (κ × α)} (h : Stops c) : Stops (whereNotInByKV f keys c) :=
  (whereNotInByKV_wf f keys h.wf).stops

theorem whereBetweenBy_wf (f : α → Int) (low high : Int) {c : Proc α} (h : Wf c) :
    Wf (whereBetweenBy f low high c) := filter_wf _ h

theorem whereBetweenBy_stops (f : α → Int) (low high : Int) {c : Proc α} (h : Stops c) :
    Stops (whereBetweenBy f low high c) := (whereBetweenBy_wf f low high h.wf).stops

theorem whereBetweenByKV_wf (f : κ → α → Int) (low high : Int) {c : Proc (κ × α)} (h : Wf c) :
    Wf (whereBetweenByKV f low high c) := filterKV_wf _ h

theorem whereBetweenByKV_stops (f : κ → α → Int) (low high : Int) {c : Proc (κ × α)}
    (h : Stops c) : Stops (whereBetweenByKV f low high c) :=
  (whereBetweenByKV_wf f low high h.wf).stops

theorem whereNotBetweenBy_wf (f : α → Int) (low high : Int) {c : Proc α} (h : Wf c) :
    Wf (whereNotBetweenBy f low high c) := reject_wf _ h

theorem whereNotBetweenBy_stops (f : α → Int) (low high : Int) {c : Proc α} (h : Stops c) :
    Stops (whereNotBetweenBy f low high c) := (whereNotBetweenBy_wf f low high h.wf).stops

theorem whereNotBetweenByKV_wf (f : κ → α → Int) (low high : Int) {c : Proc (κ × α)}
    (h : Wf c) : Wf (whereNotBetweenByKV f low high c) := reject_wf _ h

theorem whereNotBetweenByKV_stops (f : κ → α → Int) (low high : Int) {c : Proc (κ × α)}
    (h : Stops c) : Stops (whereNotBetweenByKV f low high c) :=
  (whereNotBetweenByKV_wf f low high h.wf).stops

theorem except_wf [DecidableEq κ] (keys : List κ) {c : Proc (κ × α)} (h : Wf c) :
    Wf (except keys c) := reject_wf _ h

theorem except_stops [DecidableEq κ] (keys : List κ) {c : Proc (κ × α)} (h : Stops c) :
    Stops (except keys c) := (except_wf keys h.wf).stops

theorem tapEach_wf {c : Proc α} (h : Wf c) : Wf (tapEach c) := map_wf _ h

theorem tapEach_stops {c : Proc α} (h : Stops c) : Stops (tapEach c) := (tapEach_wf h.wf).stops

theorem tapEachKV_wf {c : Proc (κ × α)} (h : Wf c) : Wf (tapEachKV c) := mapKV_wf _ h

theorem tapEachKV_stops {c : Proc (κ × α)} (h : Stops c) : Stops (tapEachKV c) :=
  (tapEachKV_wf h.wf).stops

theorem flipBy_wf (f : α → ε) {c : Proc (κ × α)} (h : Wf c) : Wf (flipBy f c) := map_wf _ h

theorem flipBy_stops (f : α → ε) {c : Proc (κ × α)} (h : Stops c) : Stops (flipBy f c) :=
  (flipBy_wf f h.wf).stops

theorem entries_wf {c : Proc α} (h : Wf c) : Wf (entries c) := keyed_wf h

theorem entries_stops {c : Proc α} (h : Stops c) : Stops (entries c) := (entries_wf h.wf).stops

theorem entriesKV_wf {c : Proc (κ × α)} (h : Wf c) : Wf (entriesKV c) := map_wf _ h

theorem entriesKV_stops {c : Proc (κ × α)} (h : Stops c) : Stops (entriesKV c) :=
  (entriesKV_wf h.wf).stops

theorem whereInstanceOf_wf (as : α → Option β) {c : Proc α} (h : Wf c) :
    Wf (whereInstanceOf as c) :=
  forRange_wf (fun _ v => by
    unfold whereInstanceOfBody
    split
    · exact Ctl.yieldThen_wf _ _
    · exact Ctl.Wf.cont) (fun _ => Wf.done) h ()

theorem whereInstanceOf_stops (as : α → Option β) {c : Proc α} (h : Stops c) :
    Stops (whereInstanceOf as c) := (whereInstanceOf_wf as h.wf).stops

theorem whereInstanceOfKV_wf (as : α → Option β) {c : Proc (κ × α)} (h : Wf c) :
    Wf (whereInstanceOfKV as c) :=
  forRange_wf (fun _ p => by
    unfold whereInstanceOfBodyKV
    split
    · exact Ctl.yieldThen_wf _ _
    · exact Ctl.Wf.cont) (fun _ => Wf.done) h ()

theorem whereInstanceOfKV_stops (as : α → Option β) {c : Proc (κ × α)} (h : Stops c) :
    Stops (whereInstanceOfKV as c) := (whereInstanceOfKV_wf as h.wf).stops

/-- `Ctl.yieldAll` is a body that stops: after an answer of false it breaks, out
of the inner loop and so the outer. -/
theorem yieldAll_wf (l : List β) (s : σ) : (Ctl.yieldAll l s).Wf := by
  induction l with
  | nil => exact Ctl.Wf.cont
  | cons u us ih => exact Ctl.Wf.emit (by simp) (by simpa using ih)

theorem flatMap_wf (f : α → List β) {c : Proc α} (h : Wf c) : Wf (flatMap f c) :=
  forRange_wf (fun _ v => yieldAll_wf _ _) (fun _ => Wf.done) h ()

theorem flatMap_stops (f : α → List β) {c : Proc α} (h : Stops c) : Stops (flatMap f c) :=
  (flatMap_wf f h.wf).stops

theorem flatMapKV_wf (f : κ → α → List (ε × β)) {c : Proc (κ × α)} (h : Wf c) :
    Wf (flatMapKV f c) :=
  forRange_wf (fun _ p => yieldAll_wf _ _) (fun _ => Wf.done) h ()

theorem flatMapKV_stops (f : κ → α → List (ε × β)) {c : Proc (κ × α)} (h : Stops c) :
    Stops (flatMapKV f c) := (flatMapKV_wf f h.wf).stops

theorem only_wf [DecidableEq κ] (keys : List κ) {c : Proc (κ × α)} (h : Wf c) :
    Wf (only keys c) := by
  unfold only
  split
  · exact Wf.done
  · refine forRange_wf (fun s p => ?_) (fun _ => Wf.done) h _
    unfold onlyBody
    split
    · refine Ctl.Wf.emit (by simp) ?_
      simp only [↓reduceIte]
      split
      · exact Ctl.Wf.brk
      · exact Ctl.Wf.cont
    · exact Ctl.Wf.cont

theorem only_stops [DecidableEq κ] (keys : List κ) {c : Proc (κ × α)} (h : Stops c) :
    Stops (only keys c) := (only_wf keys h.wf).stops

theorem duplicatesBy_wf [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Wf c) :
    Wf (duplicatesBy f c) :=
  forRange_wf (fun s v => by
    unfold duplicatesByBody
    split
    · exact Ctl.yieldThen_wf _ _
    · exact Ctl.Wf.cont) (fun _ => Wf.done) h []

theorem duplicatesBy_stops [DecidableEq κ] (f : α → κ) {c : Proc α} (h : Stops c) :
    Stops (duplicatesBy f c) := (duplicatesBy_wf f h.wf).stops

theorem duplicatesByKV_wf [DecidableEq ε] (f : κ → α → ε) {c : Proc (κ × α)} (h : Wf c) :
    Wf (duplicatesByKV f c) :=
  forRange_wf (fun s p => by
    unfold duplicatesByBodyKV
    split
    · exact Ctl.yieldThen_wf _ _
    · exact Ctl.Wf.cont) (fun _ => Wf.done) h []

theorem duplicatesByKV_stops [DecidableEq ε] (f : κ → α → ε) {c : Proc (κ × α)} (h : Stops c) :
    Stops (duplicatesByKV f c) := (duplicatesByKV_wf f h.wf).stops

theorem nthSource_wf (offset : Int) {c : Proc α} (h : Wf c) : Wf (nthSource offset c) := by
  unfold nthSource
  split
  · exact take_wf _ h
  · exact skip_wf _ h

theorem nth_wf (step : Nat) (offset : Int) {c : Proc α} (h : Wf c) : Wf (nth step offset c) :=
  values_wf (filterKV_wf _ (keyed_wf (nthSource_wf offset h)))

theorem nth_stops (step : Nat) (offset : Int) {c : Proc α} (h : Stops c) :
    Stops (nth step offset c) := (nth_wf step offset h.wf).stops

theorem nthKV_wf (step : Nat) (offset : Int) {c : Proc (κ × α)} (h : Wf c) :
    Wf (nthKV step offset c) :=
  forRange_wf (fun i p => by
    unfold nthBodyKV
    split
    · exact Ctl.yieldThen_wf _ _
    · exact Ctl.Wf.cont) (fun _ => Wf.done) (nthSource_wf offset h) 0

theorem nthKV_stops (step : Nat) (offset : Int) {c : Proc (κ × α)} (h : Stops c) :
    Stops (nthKV step offset c) := (nthKV_wf step offset h.wf).stops

theorem sliding_wf (size step : Nat) {c : Proc α} (h : Wf c) : Wf (sliding size step c) :=
  forRange_wf (fun s v => by
    unfold slidingBody
    split
    · exact Ctl.Wf.cont
    · split
      · exact Ctl.Wf.cont
      · refine Ctl.Wf.emit (by simp) ?_
        simp only [↓reduceIte]
        split <;> exact Ctl.Wf.cont) (fun _ => Wf.done) h ([], 0)

theorem sliding_stops (size step : Nat) {c : Proc α} (h : Stops c) :
    Stops (sliding size step c) := (sliding_wf size step h.wf).stops

theorem slidingKV_wf (size step : Nat) {c : Proc (κ × α)} (h : Wf c) :
    Wf (slidingKV size step c) := sliding_wf size step h

theorem slidingKV_stops (size step : Nat) {c : Proc (κ × α)} (h : Stops c) :
    Stops (slidingKV size step c) := (slidingKV_wf size step h.wf).stops

theorem forPage_wf (page perPage : Int) {c : Proc α} (h : Wf c) : Wf (forPage page perPage c) :=
  slice_wf _ _ h

theorem forPage_stops (page perPage : Int) {c : Proc α} (h : Stops c) :
    Stops (forPage page perPage c) := (forPage_wf page perPage h.wf).stops

theorem whenIf_wf (cond : Bool) {f : Proc α → Proc α} (hf : ∀ c, Wf c → Wf (f c)) {c : Proc α}
    (h : Wf c) : Wf (whenIf cond f c) := by
  unfold whenIf
  split
  · exact hf c h
  · exact h

theorem whenIf_stops (cond : Bool) {f : Proc α → Proc α} (hf : ∀ c, Wf c → Wf (f c))
    {c : Proc α} (h : Stops c) : Stops (whenIf cond f c) := (whenIf_wf cond hf h.wf).stops

theorem unlessIf_wf (cond : Bool) {f : Proc α → Proc α} (hf : ∀ c, Wf c → Wf (f c))
    {c : Proc α} (h : Wf c) : Wf (unlessIf cond f c) := whenIf_wf _ hf h

theorem unlessIf_stops (cond : Bool) {f : Proc α → Proc α} (hf : ∀ c, Wf c → Wf (f c))
    {c : Proc α} (h : Stops c) : Stops (unlessIf cond f c) := (unlessIf_wf cond hf h.wf).stops

theorem pipeThrough_wf (fs : List (Proc α → Proc α)) (hf : ∀ f ∈ fs, ∀ c, Wf c → Wf (f c))
    {c : Proc α} (h : Wf c) : Wf (pipeThrough fs c) := by
  unfold pipeThrough
  induction fs generalizing c with
  | nil => exact h
  | cons f fs ih =>
    exact ih (fun g hg => hf g (by simp [hg])) (hf f (by simp) c h)

theorem pipeThrough_stops (fs : List (Proc α → Proc α)) (hf : ∀ f ∈ fs, ∀ c, Wf c → Wf (f c))
    {c : Proc α} (h : Stops c) : Stops (pipeThrough fs c) :=
  (pipeThrough_wf fs hf h.wf).stops

end Collect
