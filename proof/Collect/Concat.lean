import Collect.Multi
import Collect.ReadAll
import Collect.Reads
import Collect.Protocol

/-!
# `Concat`

`Concat` is a loop over a list of sources, each one a loop of its own
(`Proc.concat`). `cat c d` is the loop over `c` and then `d`, which is what
`concat [c, d]` is up to the loop over `d`, and `concat (c :: cs) = cat c
(concat cs)`.

The laws are equations between processes, so the two sides do the same thing
in every run: the same values and reads at the same places, against every
consumer.
-/

namespace Collect

open Proc

/-- `for v := range c.Seq() { if !yield(v) { return } }`, and then `d`: the
loop `Concat` makes for its first source, with the loops of the others as
`d`. -/
def cat (c d : Proc α) : Proc α := forRange (fun _ v => Ctl.yieldThen v ()) (fun _ => d) c ()

theorem concat_nil : (concat ([] : List (Proc α))) = .done := rfl

theorem concat_cons (c : Proc α) (cs : List (Proc α)) : concat (c :: cs) = cat c (concat cs) := rfl

theorem cat_done_left (d : Proc α) : cat .done d = d := rfl

theorem evs_cat (c d : Proc α) :
    (cat c d).evs = c.evs ++ (if c.fin = .returned then d.evs else []) := by
  unfold cat
  induction c with
  | done => simp [evs, fin]
  | diverge => simp [evs, fin]
  | panic => simp [evs, fin]
  | read t k ih => simp [evs, fin, ih]; rfl
  | emit v k ih => simp [evs, fin, ih true]; rfl

theorem fin_cat (c d : Proc α) : (cat c d).fin = if c.fin = .returned then d.fin else c.fin := by
  unfold cat
  induction c with
  | done => simp [fin]
  | diverge => simp [fin]
  | panic => simp [fin]
  | read t k ih => simp [fin, ih]; rfl
  | emit v k ih => simp [fin, ih true]; rfl

theorem out_cat (c d : Proc α) :
    (cat c d).out = c.out ++ (if c.fin = .returned then d.out else []) := by
  unfold Proc.out
  rw [evs_cat, yields_append]
  split <;> simp [yields]

theorem tags_cat (c d : Proc α) :
    (cat c d).tags = c.tags ++ (if c.fin = .returned then d.tags else []) := by
  unfold cat
  induction c with
  | done => simp [tags, fin]
  | diverge => simp [tags, fin]
  | panic => simp [tags, fin]
  | read t k ih => simp [tags, fin, ih]; rfl
  | emit v k ih => simp [tags, fin, ih true]; rfl

theorem afterBreak_afterBreak (p : Proc α) :
    ((p.afterBreak : Proc β).afterBreak : Proc γ) = p.afterBreak := by
  induction p with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simp only [afterBreak, ih]
  | emit v k ih => rfl

theorem cat_emit (v : α) (k : Bool → Proc α) (d : Proc α) :
    cat (.emit v k) d = .emit v (fun b => if b then cat (k true) d else (k false).afterBreak) := by
  simp [cat]

theorem cat_read (t : Nat) (k d : Proc α) : cat (.read t k) d = .read t (cat k d) := rfl

/-- `Concat` is associative as a loop: the loop over `c` and then over `d`,
and then over `e`, is the loop over `c` and then the loop over `d` and then
`e`. It holds for every process, a source that stops or not. -/
theorem cat_assoc (c d e : Proc α) : cat (cat c d) e = cat c (cat d e) := by
  induction c with
  | done => rfl
  | diverge => rfl
  | panic => rfl
  | read t k ih => simp only [cat_read, ih]
  | emit v k ih =>
    simp only [cat_emit]
    congr 1
    funext b
    cases b <;> simp [afterBreak_afterBreak, ih true]

theorem cat_wf {c d : Proc α} (hc : Wf c) (hd : Wf d) : Wf (cat c d) :=
  forRange_wf (fun s v => Ctl.yieldThen_wf v s) (fun _ => hd) hc ()

/-- A source that stops is what `Concat` of it alone yields: the loop over it,
which yields what it is given, does what the source does. -/
theorem cat_done_right {c : Proc α} (hc : Wf c) : cat c .done = c := by
  induction hc with
  | done => rfl
  | diverge => rfl
  | read _ ih => simp only [cat_read, ih]
  | @emit v k hf _ ih =>
    simp only [cat_emit, ih, hf]
    congr 1
    funext b
    cases b <;> simp [hf]

theorem concat_wf {cs : List (Proc α)} (h : ∀ c ∈ cs, Wf c) : Wf (concat cs) := by
  induction cs with
  | nil => exact Wf.done
  | cons c cs ih =>
    rw [concat_cons]
    exact cat_wf (h c (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- After `yield` returns false `Concat` calls it no more, reads no more, and
returns, for every consumer, when each of its sources stops. -/
theorem concat_stops {cs : List (Proc α)} (h : ∀ c ∈ cs, Stops c) : Stops (concat cs) :=
  (concat_wf (fun c hc => (h c hc).wf)).stops

/-! ## The laws -/

theorem concat_single {c : Proc α} (h : Wf c) : concat [c] = c := by
  rw [concat_cons, concat_nil]
  exact cat_done_right h

theorem concat_pair {c d : Proc α} (hd : Wf d) : concat [c, d] = cat c d := by
  rw [concat_cons, concat_single hd]

/-- The empty collection is an identity of `Concat`, on the left. -/
theorem concat_empty_left {c : Proc α} (h : Wf c) (t : Nat) : concat [ofList t [], c] = c := by
  show concat [(.done : Proc α), c] = c
  rw [concat_pair h]
  rfl

/-- And on the right. -/
theorem concat_empty_right {c : Proc α} (h : Wf c) (t : Nat) : concat [c, ofList t []] = c := by
  show concat [c, (.done : Proc α)] = c
  rw [concat_pair Wf.done]
  exact cat_done_right h

/-- `Concat` is associative: `a.Concat(b).Concat(c)` and `a.Concat(b.Concat(c))`
are the same process, so they read the same sources at the same places, and
yield the same values, for every consumer. -/
theorem concat_assoc {a b c : Proc α} (hb : Wf b) (hc : Wf c) :
    concat [concat [a, b], c] = concat [a, concat [b, c]] := by
  have hbc : Wf (concat [b, c]) := concat_wf (by simp [hb, hc])
  rw [concat_pair hc, concat_pair hb, concat_pair hbc, concat_pair hc, cat_assoc]

/-- `a.Concat(b, c)`, which loops over three sources, is `a.Concat(b).Concat(c)`. -/
theorem concat_flatten {a b c : Proc α} (hb : Wf b) (hc : Wf c) :
    concat [a, b, c] = concat [concat [a, b], c] := by
  rw [concat_pair hc, concat_pair hb, concat_cons a [b, c], concat_pair hc, cat_assoc]

/-- `Concat` is not commutative, since the sources are read in order: the
values come out in the order of the sources, and the reads too. -/
theorem concat_not_comm :
    (concat [ofList 0 [1], ofList 1 [2]]).out ≠ (concat [ofList 1 [2], ofList 0 [1]]).out := by
  decide

/-! ## What `Concat` yields and reads -/

theorem fin_concat_cons (c : Proc α) (cs : List (Proc α)) :
    (concat (c :: cs)).fin = if c.fin = .returned then (concat cs).fin else c.fin :=
  fin_cat c _

theorem out_concat {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned) :
    (concat cs).out = (cs.map Proc.out).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [concat_cons, out_cat, ih (fun x hx => h x (by simp [hx]))]
    simp [h c (by simp)]

/-- The sources are read one after the other, in order: the numbers of the
reads of `c` and then of `d`. A source that is numbered by its position is
read from first to last, and none is read before the one before it returned. -/
theorem tags_concat {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned) :
    (concat cs).tags = (cs.map Proc.tags).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [concat_cons, tags_cat, ih (fun x hx => h x (by simp [hx]))]
    simp [h c (by simp)]

theorem fin_concat {cs : List (Proc α)} (h : ∀ c ∈ cs, c.fin = .returned) :
    (concat cs).fin = .returned := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [fin_concat_cons]
    simpa [h c (by simp)] using ih (fun x hx => h x (by simp [hx]))

/-- A source that does not return, such as an endless one cut by its limit,
keeps `Concat` from reading the sources after it: it reads what that source
reads and diverges, whatever the consumer. -/
theorem concat_diverged_first {c : Proc α} (cs : List (Proc α)) (h : c.fin ≠ .returned) :
    (concat (c :: cs)).tags = c.tags ∧ (concat (c :: cs)).fin = c.fin := by
  rw [concat_cons, tags_cat, fin_cat]
  simp [h]

theorem cutEvs_stopAt_append (j : Nat) (fs es : List (Event α)) :
    ∀ n, n ≤ j → j - n < (yields es).length →
      cutEvs (stopAt j) n (es ++ fs) = cutEvs (stopAt j) n es := by
  induction es with
  | nil => intro n _ h; simp [yields] at h
  | cons e es ih =>
    intro n hn h
    cases e with
    | read t =>
      simp only [yields] at h
      simp only [List.cons_append, cutEvs]
      rw [ih n hn h]
    | yield v b =>
      by_cases hnj : n = j
      · subst hnj
        simp [cutEvs, stopAt]
      · have hs : stopAt j n = true := by simp [stopAt, hnj]
        simp only [yields, List.length_cons] at h
        simp only [List.cons_append, cutEvs, hs, ↓reduceIte]
        rw [ih (n + 1) (by omega) (by omega)]

/-- A consumer that stops inside the first source never makes `Concat` read
the second: its run is the first source's run, the same reads and the same
yields, and the second source is not read at all. -/
theorem concat_stop_in_first {c d : Proc α} (hc : Wf c) (hd : Wf d) {j : Nat}
    (hj : j < c.out.length) : (cat c d).trace (stopAt j) = c.trace (stopAt j) := by
  have h1 := (cat_wf hc hd).run_eq (stopAt j) 0
  have h2 := hc.run_eq (stopAt j) 0
  have hy : j - 0 < (yields c.evs).length := by simpa [Proc.out] using hj
  have hy' : j - 0 < (yields (c.evs ++ if c.fin = .returned then d.evs else [])).length := by
    rw [yields_append]; simp only [List.length_append]; omega
  simp only [trace, h1, h2, evs_cat]
  refine Prod.ext ?_ ?_
  · exact cutEvs_stopAt_append j _ c.evs 0 (Nat.zero_le _) hy
  · simp only
    rw [cutFin_stopAt j _ _ 0 (Nat.zero_le _), cutFin_stopAt j _ _ 0 (Nat.zero_le _)]
    simp only [hy, hy', ↓reduceIte]

/-- The numbers of the reads, for sources that are numbered by their place:
`Concat` of two lists reads the first list's source, and then the second's. -/
theorem concat_order_witness :
    (concat [ofList 0 [1, 2], ofList 1 [3]]).tags = [0, 0, 1] := by
  rw [tags_concat (by simp [ofList_fin])]
  decide

/-- A source that never ends is read until its limit, and `Concat` reads no
further: here its fuel is spent, and the second source is not read. -/
theorem concat_endless_first_witness :
    (concat [endless 0 id 3, ofList 1 [9]]).tags = [0, 0, 0] ∧
      (concat [endless 0 id 3, ofList 1 [9]]).fin = .diverged := by
  have h := concat_diverged_first (c := endless 0 id 3) [ofList 1 [9]] (by simp [endless_fin_ne])
  rw [endless_fin_ne] at h
  refine ⟨?_, h.2⟩
  rw [h.1]
  decide

end Collect
