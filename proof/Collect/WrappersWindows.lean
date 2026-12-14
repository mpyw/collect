import Collect.WrappersLoops
import Collect.LawsSplit

/-!
# `Nth`, `Sliding` and `ForPage`

`Nth` and `Sliding` are positions of the source: every `step`th value from an
offset, and the windows of `size` values that start every `step` values. Their
list functions are `everyNth` and `windows`. `ForPage` is `Slice` of an offset
that is computed with care for overflow.
-/

namespace Collect

open Proc

variable {α β γ κ ε ρ : Type}

/-! ## `Nth` -/

/-- What `Nth`'s loop yields of a list, from position `i`: the value when
`i % step = 0`, as `nth.go:35-37`. -/
def nthGo (step : Nat) (i : Nat) : List α → List α
  | [] => []
  | v :: vs => (if i % step = 0 then [v] else []) ++ nthGo step (i + 1) vs

/-- Every `step`th value of a list, from the first. -/
def everyNth (step : Nat) (l : List α) : List α := nthGo step 0 l

theorem nthGo_eq (step i : Nat) (l : List α) :
    nthGo step i l = ((l.mapIdx fun j v => (i + j, v)).filter (fun p => p.1 % step = 0)).map Prod.snd := by
  induction l generalizing i with
  | nil => simp [nthGo]
  | cons v vs ih =>
    by_cases h : i % step = 0
    · simp [nthGo, h, List.mapIdx_cons, ih (i + 1), Nat.add_assoc, Nat.add_comm 1]
    · simp [nthGo, h, List.mapIdx_cons, ih (i + 1), Nat.add_assoc, Nat.add_comm 1]

/-- The values at the positions `0`, `step`, `2 * step`, and so on. -/
theorem everyNth_eq (step : Nat) (l : List α) :
    everyNth step l = ((l.mapIdx fun j v => (j, v)).filter (fun p => p.1 % step = 0)).map Prod.snd := by
  simpa [everyNth] using nthGo_eq step 0 l

theorem everyNth_one (l : List α) : everyNth 1 l = l := by
  have : ∀ i (l : List α), nthGo 1 i l = l := by
    intro i l
    induction l generalizing i with
    | nil => rfl
    | cons v vs ih => simp [nthGo, ih, Nat.mod_one]
  exact this 0 l

theorem everyNth_example : everyNth 3 [0, 1, 2, 3, 4, 5, 6, 7] = [0, 3, 6] := by
  simp [everyNth, nthGo]

theorem out_nthSource_nonneg (offset : Int) (h : 0 ≤ offset) (c : Proc α) :
    (nthSource offset c).out = c.out.drop offset.toNat := by
  have : ¬ offset < 0 := by omega
  simp only [nthSource, this, ↓reduceIte]
  exact out_skip _ c

theorem out_nthSource_neg (offset : Int) (h : offset < 0) (c : Proc α) (hc : c.fin = .returned) :
    (nthSource offset c).out = keepLast offset.natAbs c.out := by
  simp only [nthSource, h, ↓reduceIte]
  exact out_take_neg _ h c hc

theorem out_nth (step : Nat) (offset : Int) (c : Proc α) :
    (nth step offset c).out = everyNth step (nthSource offset c).out := by
  unfold nth values filterKV
  rw [out_map, out_filter, out_keyed]
  rw [everyNth_eq]

theorem out_nthLoop (step : Nat) (c : Proc (κ × α)) :
    ∀ i : Nat, (forRange (nthBodyKV step) (fun _ => .done) c i).out = nthGo step i c.out := by
  induction c with
  | done => intro i; simp [nthGo]
  | diverge => intro i; simp [nthGo]
  | panic => intro i; simp [nthGo]
  | read t k ih => intro i; simpa using ih i
  | emit v k ih =>
    intro i
    by_cases h : i % step = 0 <;> simp [nthBodyKV, h, nthGo, ih]

theorem out_nthKV (step : Nat) (offset : Int) (c : Proc (κ × α)) :
    (nthKV step offset c).out = everyNth step (nthSource offset c).out :=
  out_nthLoop step (nthSource offset c) 0

/-- The keyed `Nth` yields the pairs that the plain one yields of them. -/
theorem nthKV_eq_nth (step : Nat) (offset : Int) (c : Proc (κ × α)) :
    (nthKV step offset c).out = (nth step offset c).out := by
  rw [out_nthKV, out_nth]

/-- `Nth(1, offset)` is `Skip(offset)`: every value is the 1st. -/
theorem nth_one_skip (offset : Int) (h : 0 ≤ offset) (c : Proc α) :
    (nth 1 offset c).out = (skip offset c).out := by
  rw [out_nth, everyNth_one, out_nthSource_nonneg offset h, out_skip]

theorem nthSource_nreads (offset : Int) (c : Proc α) :
    (nthSource offset c).nreads = c.nreads := by
  unfold nthSource
  split
  · simp only [take, ‹offset < 0›, ↓reduceIte]
    exact nreads_readAllThen _ c
  · exact nreads_skip _ c

theorem nthSource_fin (offset : Int) (c : Proc α) :
    (nthSource offset c).fin = c.fin := by
  unfold nthSource
  split
  · simp only [take, ‹offset < 0›, ↓reduceIte]
    exact fin_readAllThen _ c
  · exact fin_skip _ c

theorem nreads_nth (step : Nat) (offset : Int) (c : Proc α) : (nth step offset c).nreads = c.nreads := by
  unfold nth values filterKV
  rw [nreads_map, nreads_filter]
  have := nreads_entries (nthSource offset c)
  rw [entries_eq_keyed, nthSource_nreads] at this
  exact this

theorem nreads_nthLoop (step : Nat) (c : Proc (κ × α)) :
    ∀ i : Nat, (forRange (nthBodyKV step) (fun _ => .done) c i).nreads = c.nreads := by
  induction c with
  | done => intro i; rfl
  | diverge => intro i; rfl
  | panic => intro i; rfl
  | read t k ih => intro i; simpa using ih i
  | emit v k ih =>
    intro i
    by_cases h : i % step = 0 <;> simp [nthBodyKV, h, ih]

theorem nreads_nthKV (step : Nat) (offset : Int) (c : Proc (κ × α)) :
    (nthKV step offset c).nreads = c.nreads := by
  unfold nthKV
  rw [nreads_nthLoop, nthSource_nreads]

/-- A step under 1 is the panic of `Nth`, before any read. -/
theorem nthCall_panics (step offset : Int) (h : step < 1) (c : Proc α) :
    nthCall step offset c = none := by simp [nthCall, h]

theorem nthCallKV_panics (step offset : Int) (h : step < 1) (c : Proc (κ × α)) :
    nthCallKV step offset c = none := by simp [nthCallKV, h]

/-- With a negative offset every value is read before the first is yielded, and
with a positive one the first is yielded as soon as it is past the offset. -/
theorem nth_neg_reads_first :
    reads ((nth 2 (-2) (ofList 0 [1, 2, 3, 4, 5])).trace (stopAt 0)).1 = 5 := rfl

theorem nth_nonneg_reads_first :
    reads ((nth 2 1 (ofList 0 [1, 2, 3, 4, 5])).trace (stopAt 0)).1 = 2 := rfl

/-- `Nth` counts positions, not values: of `1, 1, 1` the 2nd is the third value,
and what `Filter` keeps of them is another list. -/
theorem nth_positions :
    (nth 2 0 (ofList 0 [5, 7, 5, 7, 5])).out = [5, 5, 5] ∧
      (filter (fun v => decide (v = 5)) (ofList 0 [5, 7, 5, 7, 5])).out = [5, 5, 5] ∧
      (nth 2 0 (ofList 0 [5, 5, 7, 5, 5])).out = [5, 7, 5] := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## `Sliding` -/

/-- The windows of `size` values, one every `step` values, of a list: only the
full ones. Window `j` is the values at the positions `j * step` to
`j * step + size - 1`. -/
def windows (size step : Nat) (hs : 0 < size) (hp : 0 < step) (l : List α) : List (List α) :=
  if h : l.length < size then [] else l.take size :: windows size step hs hp (l.drop step)
termination_by l.length
decreasing_by
  simp only [List.length_drop]
  omega

theorem windows_lt (size step : Nat) (hs : 0 < size) (hp : 0 < step) (l : List α)
    (h : l.length < size) : windows size step hs hp l = [] := by
  rw [windows]
  simp [h]

theorem windows_ge (size step : Nat) (hs : 0 < size) (hp : 0 < step) (l : List α)
    (h : size ≤ l.length) :
    windows size step hs hp l = l.take size :: windows size step hs hp (l.drop step) := by
  rw [windows]
  have : ¬ l.length < size := by omega
  simp [this]

theorem out_slidingLoop (size step : Nat) (hs : 0 < size) (hp : 0 < step) (c : Proc α) :
    ∀ (w : List α) (n : Nat), w.length < size → (0 < n → w = []) →
      (forRange (slidingBody size step) (fun _ => .done) c (w, n)).out =
        windows size step hs hp (w ++ c.out.drop n) := by
  induction c with
  | done => intro w n hw _; simp [windows_lt size step hs hp w hw]
  | diverge => intro w n hw _; simp [windows_lt size step hs hp w hw]
  | panic => intro w n hw _; simp [windows_lt size step hs hp w hw]
  | read t k ih => intro w n hw hn; simpa using ih w n hw hn
  | emit v k ih =>
    intro w n hw hn
    by_cases h0 : 0 < n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hw0 := hn h0
      simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, Ctl.run_cont, out_emit,
        List.drop_succ_cons, Nat.add_sub_cancel]
      exact ih true w m hw (fun _ => hw0)
    · have hn0 : n = 0 := by omega
      subst hn0
      by_cases hl : (w ++ [v]).length < size
      · simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl, Ctl.run_cont, out_emit,
          List.drop_zero]
        have := ih true (w ++ [v]) 0 hl (by simp)
        simpa using this
      · have hlen : (w ++ [v]).length = size := by
          simp only [List.length_append, List.length_singleton] at hl hw ⊢; omega
        have e2 : (w ++ v :: (k true).out).length = w.length + 1 + (k true).out.length := by
          simp only [List.length_append, List.length_cons]; omega
        have e1 : (w ++ [v]).length = w.length + 1 := by simp
        have hge : size ≤ (w ++ v :: (k true).out).length := by omega
        have hsplit : w ++ v :: (k true).out = (w ++ [v]) ++ (k true).out := by simp
        simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl, Ctl.run_emit, out_emit,
          List.drop_zero]
        rw [windows_ge size step hs hp _ (by simpa using hge), hsplit,
          List.take_left' hlen]
        congr 1
        by_cases hss : size ≤ step
        · simp only [hss, ↓reduceIte, Ctl.run_cont]
          have := ih true [] (step - size) (by simpa using hs) (fun _ => rfl)
          have hd : (w ++ [v]).drop step = [] := List.drop_of_length_le (by omega)
          rw [this, List.drop_append, hd, hlen]
        · simp only [hss, ↓reduceIte, Ctl.run_cont]
          have := ih true ((w ++ [v]).drop step) 0 (by rw [List.length_drop]; omega) (by simp)
          have hd2 : ((w ++ [v]) ++ (k true).out).drop step =
              (w ++ [v]).drop step ++ (k true).out := List.drop_append_of_le_length (by omega)
          rw [this, hd2]
          simp

theorem out_sliding (size step : Nat) (hs : 0 < size) (hp : 0 < step) (c : Proc α) :
    (sliding size step c).out = windows size step hs hp c.out := by
  have := out_slidingLoop size step hs hp c [] 0 (by simpa using hs) (by simp)
  unfold sliding
  simpa using this

theorem out_slidingKV (size step : Nat) (hs : 0 < size) (hp : 0 < step) (c : Proc (κ × α)) :
    (slidingKV size step c).out = windows size step hs hp c.out := out_sliding size step hs hp c

theorem windows_full (size step : Nat) (hs : 0 < size) (hp : 0 < step) (l : List α) :
    ∀ w ∈ windows size step hs hp l, w.length = size := by
  by_cases h : l.length < size
  · simp [windows_lt size step hs hp l h]
  · rw [windows_ge size step hs hp l (by omega)]
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp; omega
    · exact windows_full size step hs hp (l.drop step) w hw
termination_by l.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- There are `(n - size) / step + 1` windows of `n` values, and none for fewer
than `size`. -/
theorem windows_length (size step : Nat) (hs : 0 < size) (hp : 0 < step) (l : List α) :
    (windows size step hs hp l).length =
      if l.length < size then 0 else (l.length - size) / step + 1 := by
  by_cases h : l.length < size
  · simp [windows_lt size step hs hp l h, h]
  · rw [windows_ge size step hs hp l (by omega), List.length_cons,
      windows_length size step hs hp (l.drop step)]
    simp only [List.length_drop, h, ↓reduceIte]
    by_cases h2 : l.length - step < size
    · have : (l.length - size) / step = 0 := Nat.div_eq_of_lt (by omega)
      simp [h2, this]
    · have e : l.length - size = (l.length - step - size) + step := by omega
      rw [if_neg h2, e, Nat.add_div_right _ hp]
termination_by l.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- A step of `size` is `Chunk`, without the last chunk when it is short. -/
theorem windows_size_size (size : Nat) (hs : 0 < size) (l : List α) :
    windows size size hs hs l = (chunksOf size l).filter (fun w => decide (w.length = size)) := by
  by_cases h : l.length < size
  · rw [windows_lt size size hs hs l h, chunksOf_of_length_lt size l h]
    split
    · simp
    · have : ¬ l.length = size := by omega
      simp [this]
  · rw [windows_ge size size hs hs l (by omega)]
    cases l with
    | nil => simp at h; omega
    | cons v vs =>
      rw [chunksOf_cons size hs]
      have hl : ((v :: vs).take size).length = size := by simp at h ⊢; omega
      simp only [List.filter_cons, hl, decide_true, ↓reduceIte]
      rw [windows_size_size size hs ((v :: vs).drop size)]
termination_by l.length
decreasing_by
  simp only [List.length_drop]
  omega

theorem sliding_size_size (size : Nat) (hs : 0 < size) (c : Proc α) :
    (sliding size size c).out = (chunksOf size c.out).filter (fun w => decide (w.length = size)) := by
  rw [out_sliding size size hs hs c, windows_size_size]

/-- And of those, `Chunk` of a source that returns has every chunk. -/
theorem sliding_size_size_chunk (size : Nat) (hs : 0 < size) (c : Proc α)
    (hc : c.fin ≠ .returned) : (sliding size size c).out = (chunkLoop size c).out := by
  rw [sliding_size_size size hs c, out_chunkLoop size hs c, if_neg hc]

/-- A step of 1 overlaps the windows, so they do not join to the values: the
windows of `1, 2, 3` are `1, 2` and `2, 3`. -/
theorem sliding_overlaps :
    windows 2 1 (by decide) (by decide) [1, 2, 3] = [[1, 2], [2, 3]] ∧
      ([[1, 2], [2, 3]] : List (List Nat)).flatten ≠ [1, 2, 3] := by
  refine ⟨?_, by decide⟩
  rw [windows_ge 2 1 _ _ _ (by decide), windows_ge 2 1 _ _ _ (by decide)]
  rw [windows_lt 2 1 _ _ _ (by decide)]
  rfl

theorem nreads_slidingLoop (size step : Nat) (c : Proc α) :
    ∀ s : List α × Nat, (forRange (slidingBody size step) (fun _ => .done) c s).nreads = c.nreads := by
  induction c with
  | done => intro s; rfl
  | diverge => intro s; rfl
  | panic => intro s; rfl
  | read t k ih => intro s; simpa using ih s
  | emit v k ih =>
    intro s
    obtain ⟨w, n⟩ := s
    by_cases h0 : 0 < n
    · simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, Ctl.run_cont, nreads_emit, ih]
    · by_cases hl : (w ++ [v]).length < size
      · simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl, Ctl.run_cont,
          nreads_emit, ih]
      · by_cases hss : size ≤ step
        · simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl, hss, Ctl.run_emit,
            Ctl.run_cont, nreads_emit, ih]
        · simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl, hss, Ctl.run_emit,
            Ctl.run_cont, nreads_emit, ih]

theorem fin_slidingLoop (size step : Nat) (c : Proc α) :
    ∀ s : List α × Nat, (forRange (slidingBody size step) (fun _ => .done) c s).fin = c.fin := by
  induction c with
  | done => intro s; rfl
  | diverge => intro s; rfl
  | panic => intro s; rfl
  | read t k ih => intro s; simpa using ih s
  | emit v k ih =>
    intro s
    obtain ⟨w, n⟩ := s
    by_cases h0 : 0 < n
    · simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, Ctl.run_cont, fin_emit, ih]
    · by_cases hl : (w ++ [v]).length < size
      · simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl, Ctl.run_cont,
          fin_emit, ih]
      · by_cases hss : size ≤ step
        · simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl, hss, Ctl.run_emit,
            Ctl.run_cont, fin_emit, ih]
        · simp only [forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl, hss, Ctl.run_emit,
            Ctl.run_cont, fin_emit, ih]

/-- It reads every value its source gives, and ends as it does. -/
theorem nreads_sliding (size step : Nat) (c : Proc α) : (sliding size step c).nreads = c.nreads :=
  nreads_slidingLoop size step c _

theorem fin_sliding (size step : Nat) (c : Proc α) : (sliding size step c).fin = c.fin :=
  fin_slidingLoop size step c _

/-- The reads a consumer that stops at the `j`th value makes are the reads
before the `j`th `emit`. -/
theorem reads_stopAt_tagsBefore {p : Proc α} (h : Wf p) :
    ∀ (n j : Nat), n ≤ j → j - n < p.out.length →
      reads (p.run (stopAt j) n false).1 = (tagsBefore (j - n) p).length := by
  induction h with
  | done => intro n j _ hj; simp at hj
  | diverge => intro n j _ hj; simp at hj
  | read _ ih =>
    intro n j hn hj
    simp only [run, reads, tagsBefore, List.length_cons]
    rw [ih n j hn (by simpa using hj)]
  | @emit v k hf _ ih =>
    intro n j hn hj
    by_cases hnj : n = j
    · subst hnj
      simp [run, stopAt, reads, tagsBefore, hf]
    · have hlt : n < j := by omega
      have hs : stopAt j n = true := by simp [stopAt, hnj]
      have e : j - n = (j - (n + 1)) + 1 := by omega
      simp only [run, hs, ↓reduceIte, reads, e, tagsBefore]
      simp only [out_emit, List.length_cons] at hj
      have := ih (n + 1) j (by omega) (by omega)
      simpa [stopAt, hnj, reads] using this

/-- Where the first window is complete, from state `(w, n)`: `n` values to skip
and then `size`, or what is missing of the window that is begun. -/
def slideFirst (size : Nat) (w : List α) (n : Nat) : Nat :=
  if 0 < n then n + size else size - w.length

theorem Source.slidingLoop_tags {t : Nat} {c : Proc α} (h : Source t c) (size step : Nat)
    (hs : 0 < size) (hp : 0 < step) :
    ∀ (j : Nat) (w : List α) (n : Nat), w.length < size → (0 < n → w = []) →
      slideFirst size w n + j * step ≤ c.out.length →
      (tagsBefore j (forRange (slidingBody size step) (fun _ => .done) c (w, n))).length =
        slideFirst size w n + j * step := by
  induction h with
  | done =>
    intro j w n hw hn hle
    simp only [slideFirst, out_done, List.length_nil] at hle
    split at hle <;> omega
  | diverge =>
    intro j w n hw hn hle
    simp only [slideFirst, out_diverge, List.length_nil] at hle
    split at hle <;> omega
  | @step v k hf _ ih =>
    intro j w n hw hn hle
    simp only [out_read, out_emit, List.length_cons] at hle
    by_cases h0 : 0 < n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hw0 := hn h0
      have e : slideFirst size w (m + 1) = slideFirst size w m + 1 := by
        subst hw0
        simp only [slideFirst]
        by_cases hm : 0 < m <;> simp [hm] <;> omega
      simp only [forRange_read, forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte,
        Ctl.run_cont, Nat.add_sub_cancel, tagsBefore, List.length_cons]
      have := ih j w m hw (fun _ => hw0) (by omega)
      omega
    · have hn0 : n = 0 := by omega
      subst hn0
      by_cases hl : (w ++ [v]).length < size
      · have e : slideFirst size w 0 = slideFirst size (w ++ [v]) 0 + 1 := by
          simp only [slideFirst, Nat.lt_irrefl, ↓reduceIte, List.length_append, List.length_singleton] at hl ⊢
          omega
        simp only [forRange_read, forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl,
          Ctl.run_cont, tagsBefore, List.length_cons]
        have := ih j (w ++ [v]) 0 hl (by simp) (by omega)
        omega
      · have hlen : w.length + 1 = size := by
          simp only [List.length_append, List.length_singleton] at hl; omega
        have e0 : slideFirst size w 0 = 1 := by
          simp only [slideFirst, Nat.lt_irrefl, ↓reduceIte]; omega
        cases j with
        | zero =>
          simp only [forRange_read, forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl,
            Ctl.run_emit, tagsBefore, List.length_cons, e0]
          simp
        | succ j =>
          have hmul : (j + 1) * step = j * step + step := by rw [Nat.add_mul, Nat.one_mul]
          simp only [forRange_read, forRange_emit, slidingBody, gt_iff_lt, h0, ↓reduceIte, hl,
            Ctl.run_emit, tagsBefore, List.length_cons, e0]
          by_cases hss : size ≤ step
          · have e1 : slideFirst size ([] : List α) (step - size) = step := by
              simp only [slideFirst, List.length_nil]
              by_cases hq : 0 < step - size <;> simp [hq] <;> omega
            simp only [hss, ↓reduceIte, Ctl.run_cont]
            have := ih j [] (step - size) (by simpa using hs) (fun _ => rfl)
              (by rw [e1]; rw [e0] at hle; omega)
            rw [e1] at this
            omega
          · have e1 : slideFirst size ((w ++ [v]).drop step) 0 = step := by
              simp only [slideFirst, Nat.lt_irrefl, ↓reduceIte, List.length_drop, List.length_append,
                List.length_singleton]
              omega
            simp only [hss, ↓reduceIte, Ctl.run_cont]
            have := ih j ((w ++ [v]).drop step) 0 (by rw [List.length_drop, List.length_append, List.length_singleton]; omega) (by simp)
              (by rw [e1]; rw [e0] at hle; omega)
            rw [e1] at this
            omega

/-- **Reads.** `Sliding` reads no value past the end of the window it yields:
a consumer that stops at window `j` has read `size + j * step` values, when the
source has them. It does not read ahead for the next window. -/
theorem Source.sliding_reads_stopAt {t : Nat} {c : Proc α} (h : Source t c) (size step : Nat)
    (hs : 0 < size) (hp : 0 < step) (j : Nat) (hj : size + j * step ≤ c.out.length) :
    reads ((sliding size step c).trace (stopAt j)).1 = size + j * step := by
  have hw := sliding_wf size step h.wf
  have hlen : j < (sliding size step c).out.length := by
    rw [out_sliding size step hs hp, windows_length]
    have : ¬ c.out.length < size := by omega
    simp only [this, ↓reduceIte]
    have := (Nat.le_div_iff_mul_le hp).mpr (show j * step ≤ c.out.length - size by omega)
    omega
  have h1 := reads_stopAt_tagsBefore hw 0 j (Nat.zero_le _) (by simpa using hlen)
  have h2 := h.slidingLoop_tags size step hs hp j [] 0 (by simpa using hs) (by simp)
    (by simp only [slideFirst]; simpa using hj)
  simp only [trace]
  rw [h1, Nat.sub_zero]
  simp only [slideFirst, List.length_nil, Nat.sub_zero] at h2
  simpa [sliding] using h2

/-- The first window of `Sliding(3, 2)` is complete at the third value, and the
second at the fifth. -/
theorem sliding_reads_example :
    reads ((sliding 3 2 (ofList 0 [1, 2, 3, 4, 5, 6])).trace (stopAt 0)).1 = 3 ∧
      reads ((sliding 3 2 (ofList 0 [1, 2, 3, 4, 5, 6])).trace (stopAt 1)).1 = 5 := by
  constructor <;> rfl

/-- A size or step under 1 is the panic of `Sliding`, before any read. -/
theorem slidingCall_panics (size step : Int) (h : size < 1 ∨ step < 1) (c : Proc α) :
    slidingCall size step c = none := by simp [slidingCall, h]

/-! ## `ForPage` -/

theorem forPage_eq_slice (page perPage : Int) (c : Proc α) :
    forPage page perPage c = slice (forPageOffset page perPage) perPage c := rfl

/-- The first page is at the start, and so is a page of nothing. -/
theorem forPageOffset_first (perPage : Int) : forPageOffset 1 perPage = 0 := by
  simp [forPageOffset]

theorem forPageOffset_empty (page : Int) : forPageOffset page 0 = 0 := by
  simp [forPageOffset]

/-- A page before the first is the first, when `perPage` is not negative. -/
theorem forPageOffset_before (page perPage : Int) (hp : page < 1) (hq : 0 < perPage) :
    forPageOffset page perPage = 0 := by
  have h1 : page ≠ 1 := by omega
  have h2 : perPage ≠ 0 := by omega
  have h3 : ¬ perPage < 0 := by omega
  simp [forPageOffset, h1, h2, hp, h3]

theorem forPageOffset_after_negative (page perPage : Int) (hp : 1 < page) (hq : perPage < 0) :
    forPageOffset page perPage = 0 := by
  have h1 : page ≠ 1 := by omega
  have h2 : perPage ≠ 0 := by omega
  have h3 : ¬ page < 1 := by omega
  simp [forPageOffset, h1, h2, h3, hq]

theorem wrap64_of_range (x : Int) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) : wrap64 x = x := by
  unfold wrap64
  have e : (x + 2 ^ 63) % 2 ^ 64 = x + 2 ^ 63 := by
    apply Int.emod_eq_of_lt <;> omega
  omega

/-- A page past the first is `(page - 1) * perPage` values in, when that is a
count of values. -/
theorem forPageOffset_mul (page perPage : Int) (hp : 1 < page) (hp2 : page < 2 ^ 63)
    (hq : 0 < perPage) (hq2 : perPage < 2 ^ 63) (hov : (page - 1) * perPage ≤ maxInt) :
    forPageOffset page perPage = (page - 1) * perPage := by
  have h1 : page ≠ 1 := by omega
  have h2 : perPage ≠ 0 := by omega
  have h3 : ¬ page < 1 := by omega
  have h4 : ¬ perPage < 0 := by omega
  have ha : wrap64 (page - 1) = page - 1 := wrap64_of_range _ (by omega) (by omega)
  have hle : page - 1 ≤ maxInt / perPage := (Int.le_ediv_iff_mul_le hq).mpr hov
  have hpos : 0 < (page - 1) * perPage := Int.mul_pos (by omega) hq
  have hb : wrap64 ((page - 1) * perPage) = (page - 1) * perPage :=
    wrap64_of_range _ (by omega) (by unfold maxInt at hov; omega)
  simp only [forPageOffset, h1, h2, h3, h4, decide_false, bne_self_eq_false, ha, ↓reduceIte, Bool.false_or]
  have : ¬ (page - 1 > maxInt / perPage) := by omega
  simp [this, hb]

/-- A page past the first, of a product past `math.MaxInt`, is `math.MaxInt`
and does not wrap to a small count. -/
theorem forPageOffset_clamp (page perPage : Int) (hp : 1 < page) (hp2 : page < 2 ^ 63)
    (hq : 0 < perPage) (hq2 : perPage < 2 ^ 63) (hov : maxInt < (page - 1) * perPage) :
    forPageOffset page perPage = maxInt := by
  have h1 : page ≠ 1 := by omega
  have h2 : perPage ≠ 0 := by omega
  have h3 : ¬ page < 1 := by omega
  have h4 : ¬ perPage < 0 := by omega
  have ha : wrap64 (page - 1) = page - 1 := wrap64_of_range _ (by omega) (by omega)
  have hgt : maxInt / perPage < page - 1 := by
    by_cases hc : page - 1 ≤ maxInt / perPage
    · have := (Int.le_ediv_iff_mul_le hq).mp hc
      omega
    · omega
  simp only [forPageOffset, h1, h2, h3, h4, decide_false, bne_self_eq_false, ha, ↓reduceIte, Bool.false_or]
  simp [show page - 1 > maxInt / perPage by omega]

/-- Both negative is a product of the two, and the ends of `int` are clamped,
not wrapped. -/
theorem forPageOffset_negative_example :
    forPageOffset 0 (-3) = 3 ∧ forPageOffset (-2) (-3) = 9 ∧
      forPageOffset (-2 ^ 63) (-2 ^ 63) = maxInt ∧ forPageOffset 0 (-2 ^ 63) = maxInt ∧
      forPageOffset (-2 ^ 63) (-1) = maxInt ∧ forPageOffset 3 4 = 8 := by
  decide

theorem out_forPage (page perPage : Int) (hp : 1 < page) (hp2 : page < 2 ^ 63)
    (hq : 0 < perPage) (hq2 : perPage < 2 ^ 63) (hov : (page - 1) * perPage ≤ maxInt)
    (c : Proc α) :
    (forPage page perPage c).out = (c.out.drop ((page - 1) * perPage).toNat).take perPage.toNat := by
  rw [forPage_eq_slice, forPageOffset_mul page perPage hp hp2 hq hq2 hov]
  exact out_slice_nonneg _ _ (Int.mul_nonneg (by omega) (by omega)) (by omega) c

theorem forPage_examples :
    (forPage 2 2 (ofList 0 [1, 2, 3, 4, 5])).out = [3, 4] ∧
      (forPage 0 2 (ofList 0 [1, 2, 3, 4, 5])).out = [1, 2] ∧
      (forPage 3 2 (ofList 0 [1, 2, 3, 4, 5])).out = [5] ∧
      (forPage 9 2 (ofList 0 [1, 2, 3, 4, 5])).out = [] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## `When`, `Unless`, `Pipe` and `PipeThrough` -/

theorem whenIf_true (f : Proc α → Proc α) (c : Proc α) : whenIf true f c = f c := rfl

theorem whenIf_false (f : Proc α → Proc α) (c : Proc α) : whenIf false f c = c := rfl

theorem unlessIf_false (f : Proc α → Proc α) (c : Proc α) : unlessIf false f c = f c := rfl

theorem unlessIf_true (f : Proc α → Proc α) (c : Proc α) : unlessIf true f c = c := rfl

/-- `When` and `Unless` are each other's negation. -/
theorem unlessIf_eq_whenIf (cond : Bool) (f : Proc α → Proc α) (c : Proc α) :
    unlessIf cond f c = whenIf (!cond) f c := rfl

theorem pipeThrough_nil (c : Proc α) : pipeThrough [] c = c := rfl

theorem pipeThrough_cons (f : Proc α → Proc α) (fs : List (Proc α → Proc α)) (c : Proc α) :
    pipeThrough (f :: fs) c = pipeThrough fs (f c) := rfl

theorem pipeThrough_append (fs gs : List (Proc α → Proc α)) (c : Proc α) :
    pipeThrough (fs ++ gs) c = pipeThrough gs (pipeThrough fs c) := List.foldl_append

theorem pipe_eq (f : Proc α → ρ) (c : Proc α) : pipe f c = f c := rfl

/-- `When` of a chain of methods is the chain when the condition holds, and
the collection when not. -/
theorem whenIf_chain (cond : Bool) (ops : List (Op α)) (c : Proc α) :
    whenIf cond (chain ops) c = chain (if cond then ops else []) c := by
  cases cond <;> rfl

theorem unlessIf_chain (cond : Bool) (ops : List (Op α)) (c : Proc α) :
    unlessIf cond (chain ops) c = chain (if cond then [] else ops) c := by
  cases cond <;> rfl

/-- `PipeThrough` of single methods is the chain of them. -/
theorem pipeThrough_chain (ops : List (Op α)) (c : Proc α) :
    pipeThrough (ops.map (fun op => op.apply)) c = chain ops c := by
  unfold pipeThrough chain
  rw [List.foldl_map]

/-- The order is the order of the list: `+ 1` and then `* 2` is not `* 2` and
then `+ 1`. -/
theorem pipeThrough_order :
    (pipeThrough [map (fun x : Nat => x + 1), map (fun x => x * 2)] (ofList 0 [1])).out = [4] ∧
      (pipeThrough [map (fun x : Nat => x * 2), map (fun x => x + 1)] (ofList 0 [1])).out = [3] := by
  constructor <;> rfl

/-- What `When` and `PipeThrough` call is a method that is lazy when it is
called: it reads nothing. `Pipe` returns what its function returns, and with a
terminal method that is the value, read when `Pipe` is called. -/
theorem whenCall_reads (cond : Bool) (ops : List (Op α)) (c : Proc α) :
    (Call.ret (whenIf cond (chain ops) c)).reads = 0 := rfl

theorem pipe_terminal_reads :
    (pipe first (ofList 0 [1, 2, 3])).reads = 1 ∧
      (pipe count (ofList 0 [1, 2, 3])).reads = 3 := by
  constructor <;> rfl

theorem pipe_terminal_value :
    (pipe count (ofList 0 [1, 2, 3])).final = .ret 3 := rfl

end Collect
