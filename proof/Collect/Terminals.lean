import Collect.GroupsCalls
import Collect.Zip

/-!
# The terminal methods: a loop that consumes a source and returns a value

A terminal method ranges over `c`, after checking it for nil, and returns
a value, where every earlier method returns a sequence. It is the consumer
of a process, so it is the one that answers each `yield`: with true while the loop goes on, and
with false when the loop returns or breaks. The source has to stop then, which
`Wf` says (`afterBreak`: it reads what it reads and returns).

| Piece | Go |
| --- | --- |
| `Loop` | `for v := range c { body }` and then `return fin(state)`. `init` is the state before the first value, `body` is what the loop does with one value, and `fin` is what the method returns when the source returns and the loop did not |
| `Step.cont s` | the body ends, and the loop goes on with the state `s` |
| `Step.ret r` | `return r` from inside the loop: the source's `yield` returns false |
| `called` | the body called a function of the caller (`match`, `f`) with the value, which a test can see |
| `Tm` | what a call of the method does: the reads it makes, the functions it calls, and how it ends |

A terminal method is a call, as `Eager` and `Combine` are: the reads happen
when it is called. `Tm` is a `Call` that returns a value in place of a
collection, with the callbacks added.

Functions of the caller are pure functions of the value, so the log of calls
holds the value each was called with. A function that is not the caller's
(the closure `HasAny` makes) is not logged: `called` is false.
-/

namespace Collect

open Proc

variable {α β γ σ ρ ρ' : Type}

/-- What the body of a terminal's loop does after one value. -/
inductive Step (σ ρ : Type) where
  | cont : σ → Step σ ρ
  | ret : ρ → Step σ ρ

/-- `for v := range c { body }; return fin(state)`. -/
structure Loop (α σ ρ : Type) where
  init : σ
  body : σ → α → Bool × Step σ ρ
  fin : σ → ρ

/-- How a terminal call ends: with the value it returns, by reading for ever
(a source cut off where it would go on), or by a panic of the source, which
is Go's range-over-func check, or the method's own panic. -/
inductive TEnd (ρ : Type) where
  | ret : ρ → TEnd ρ
  | diverged : TEnd ρ
  | panicked : TEnd ρ
  deriving DecidableEq, Repr

/-- A call of a terminal method, in the order things happen. -/
inductive Tm (α ρ : Type) where
  | ret : ρ → Tm α ρ
  | read : Nat → Tm α ρ → Tm α ρ
  | call : α → Tm α ρ → Tm α ρ
  | diverge : Tm α ρ
  | panic : Tm α ρ

namespace Tm

/-- The numbers of the sources it reads, in order. -/
def tags : Tm α ρ → List Nat
  | .ret _ => []
  | .read t k => t :: k.tags
  | .call _ k => k.tags
  | .diverge => []
  | .panic => []

/-- The values the caller's functions are called with, in order. -/
def calls : Tm α ρ → List α
  | .ret _ => []
  | .read _ k => k.calls
  | .call v k => v :: k.calls
  | .diverge => []
  | .panic => []

def final : Tm α ρ → TEnd ρ
  | .ret r => .ret r
  | .read _ k => k.final
  | .call _ k => k.final
  | .diverge => .diverged
  | .panic => .panicked

/-- How many values the call reads. -/
def reads (m : Tm α ρ) : Nat := m.tags.length

/-- The call, and then `f` of what it returned, which neither reads nor calls
anything: `strings.Join`, the `ok` of an `Option`, and so on. -/
def map (f : ρ → ρ') : Tm α ρ → Tm α ρ'
  | .ret r => .ret (f r)
  | .read t k => .read t (k.map f)
  | .call v k => .call v (k.map f)
  | .diverge => .diverge
  | .panic => .panic

/-- The call, and then a check of what it returned that panics when `f`
says none: `MustFirst`, `MustSole`. -/
def check (f : ρ → Option ρ') : Tm α ρ → Tm α ρ'
  | .ret r => match f r with
    | some r' => .ret r'
    | none => .panic
  | .read t k => .read t (k.check f)
  | .call v k => .call v (k.check f)
  | .diverge => .diverge
  | .panic => .panic

/-- What a source does after its `yield` returned false and the loop
returned `r`: it reads what it reads, and returns. A call of `yield` there
is Go's panic. -/
def afterBreak : Proc β → ρ → Tm α ρ
  | .done, r => .ret r
  | .diverge, _ => .diverge
  | .panic, _ => .panic
  | .read t k, r => .read t (afterBreak k r)
  | .emit _ _, _ => .panic

/-- The body called a function with `v`: log it, and go on as `m`. -/
def callIf (b : Bool) (v : α) (m : Tm α ρ) : Tm α ρ := if b then .call v m else m

end Tm

namespace TEnd

def map (f : ρ → ρ') : TEnd ρ → TEnd ρ'
  | .ret r => .ret (f r)
  | .diverged => .diverged
  | .panicked => .panicked

def check (f : ρ → Option ρ') : TEnd ρ → TEnd ρ'
  | .ret r => match f r with
    | some r' => .ret r'
    | none => .panicked
  | .diverged => .diverged
  | .panicked => .panicked

end TEnd

/-- The loop `L` over the process `c`, with the state `s` before the first
value. It is `forRange`, for a body that returns a value. -/
def consume (L : Loop α σ ρ) : Proc α → σ → Tm α ρ
  | .done, s => .ret (L.fin s)
  | .diverge, _ => .diverge
  | .panic, _ => .panic
  | .read t k, s => .read t (consume L k s)
  | .emit v k, s =>
    Tm.callIf (L.body s v).1 v
      (match (L.body s v).2 with
       | .cont s' => consume L (k true) s'
       | .ret r => Tm.afterBreak (k false) r)

/-- A call of the terminal method that the loop `L` is. -/
def Loop.run (L : Loop α σ ρ) (c : Proc α) : Tm α ρ := consume L c L.init

/-- What a loop does with a list of values, where the source reads once for
each and yields it: `skipped` values it went on after, the calls it made, and
how it ended, with the state after all of them or with what it returned. -/
structure Go (α σ ρ : Type) where
  skipped : Nat
  calls : List α
  res : σ ⊕ ρ

def Loop.go (L : Loop α σ ρ) : List α → σ → Go α σ ρ
  | [], s => ⟨0, [], .inl s⟩
  | v :: vs, s =>
    match L.body s v with
    | (b, .cont s') =>
      let g := L.go vs s'
      ⟨g.skipped + 1, (if b then [v] else []) ++ g.calls, g.res⟩
    | (b, .ret r) => ⟨0, if b then [v] else [], .inr r⟩

theorem Loop.go_nil (L : Loop α σ ρ) (s : σ) : L.go [] s = ⟨0, [], .inl s⟩ := rfl

theorem Loop.go_cons_cont (L : Loop α σ ρ) (v : α) (vs : List α) (s s' : σ) (b : Bool)
    (hb : L.body s v = (b, .cont s')) :
    L.go (v :: vs) s = ⟨(L.go vs s').skipped + 1, (if b then [v] else []) ++ (L.go vs s').calls,
      (L.go vs s').res⟩ := by
  simp only [Loop.go, hb]

theorem Loop.go_cons_ret (L : Loop α σ ρ) (v : α) (vs : List α) (s : σ) (b : Bool) (r : ρ)
    (hb : L.body s v = (b, .ret r)) :
    L.go (v :: vs) s = ⟨0, if b then [v] else [], .inr r⟩ := by
  simp only [Loop.go, hb]

/-- The values a loop is called with, as a list function: what the loop did,
without the source. -/
def Loop.eval (L : Loop α σ ρ) (l : List α) : σ ⊕ ρ := (L.go l L.init).res

/-- The reads before the `(n + 1)`th value is yielded, of the run against a
consumer that takes everything: a loop that returns at the `(n + 1)`th value
has read this much of its source. -/
def tagsBefore : Nat → Proc α → List Nat
  | _, .done => []
  | _, .diverge => []
  | _, .panic => []
  | n, .read t k => t :: tagsBefore n k
  | 0, .emit _ _ => []
  | n + 1, .emit _ k => tagsBefore n (k true)

theorem Tm.tags_callIf (b : Bool) (v : α) (m : Tm α ρ) : (Tm.callIf b v m).tags = m.tags := by
  cases b <;> rfl

theorem Tm.calls_callIf (b : Bool) (v : α) (m : Tm α ρ) :
    (Tm.callIf b v m).calls = (if b then [v] else []) ++ m.calls := by
  cases b <;> rfl

theorem Tm.final_callIf (b : Bool) (v : α) (m : Tm α ρ) : (Tm.callIf b v m).final = m.final := by
  cases b <;> rfl

/-- What the loop returns, when its source does or does not: `final` of the
call. `res` is how the loop ended on the values the source gave. -/
def Go.end (L : Loop α σ ρ) (c : Proc α) : σ ⊕ ρ → TEnd ρ
  | .inr r => .ret r
  | .inl s => match c.fin with
    | .returned => .ret (L.fin s)
    | .diverged => .diverged
    | .panicked => .panicked

/-- The tags a call reads: all of the source's if the loop ran through the
values, and up to the value it returned at if not. -/
def Go.tagsOf (c : Proc α) (g : Go α σ ρ) : List Nat :=
  match g.res with
  | .inr _ => tagsBefore g.skipped c
  | .inl _ => c.tags

/-- **A terminal over a source that stops.** The values the caller's
functions are called with, the reads, and how the call ends are those of the
loop on the list of values that the source yields, whatever the source's
reads are between them. The call reads exactly up to the value it returned
at: nothing after the `yield` that returned false. -/
theorem consume_wf (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (s : σ) :
    (consume L c s).calls = (L.go c.out s).calls ∧
    (consume L c s).tags = Go.tagsOf c (L.go c.out s) ∧
    (consume L c s).final = Go.end L c (L.go c.out s).res := by
  induction hc generalizing s with
  | done => simp [consume, Loop.go, Tm.calls, Tm.tags, Tm.final, Go.tagsOf, Go.end, Proc.tags, Proc.fin]
  | diverge => simp [consume, Loop.go, Tm.calls, Tm.tags, Tm.final, Go.tagsOf, Go.end, Proc.tags, Proc.fin]
  | @read t k _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih s
    simp only [consume, Tm.calls, Tm.tags, Tm.final, out_read, Go.end, Proc.fin]
    refine ⟨h1, ?_, h3⟩
    rw [h2]
    unfold Go.tagsOf
    cases (L.go k.out s).res <;> simp [tagsBefore, Proc.tags]
  | @emit v k hf hk ih =>
    rw [out_emit]
    rcases hb : L.body s v with ⟨b, st⟩
    cases st with
    | cont s' =>
      obtain ⟨h1, h2, h3⟩ := ih s'
      simp only [consume, hb, Loop.go, Tm.calls_callIf, Tm.tags_callIf, Tm.final_callIf, h1, h2, h3,
        Go.tagsOf, Go.end, Proc.fin, Proc.tags]
      cases (L.go (k true).out s').res <;> simp [tagsBefore]
    | ret r =>
      simp [consume, hb, Loop.go, hf, Tm.afterBreak, Tm.calls_callIf, Tm.tags_callIf, Tm.final_callIf,
        Tm.calls, Tm.tags, Tm.final, Go.tagsOf, Go.end, tagsBefore]

/-! ## What a terminal reads, returns and calls

`consume_wf` in the three things it says, one by one. -/

/-- The value a loop returns on a list: what it returned, or `fin` of the
state after all of the values. -/
def Loop.valueFrom (L : Loop α σ ρ) (l : List α) (s : σ) : ρ :=
  match (L.go l s).res with
  | .inl s' => L.fin s'
  | .inr r => r

def Loop.value (L : Loop α σ ρ) (l : List α) : ρ := L.valueFrom l L.init

theorem Loop.go_inr_lt (L : Loop α σ ρ) (l : List α) (s : σ) (r : ρ)
    (h : (L.go l s).res = .inr r) : (L.go l s).skipped < l.length := by
  induction l generalizing s with
  | nil => simp [Loop.go] at h
  | cons v vs ih =>
    rcases hb : L.body s v with ⟨b, st⟩
    cases st with
    | cont s' =>
      simp only [Loop.go, hb] at h ⊢
      have := ih s' h
      simp only [List.length_cons]
      omega
    | ret r' => simp [Loop.go, hb]

theorem Loop.go_inl_skipped (L : Loop α σ ρ) (l : List α) (s : σ) (s' : σ)
    (h : (L.go l s).res = .inl s') : (L.go l s).skipped = l.length := by
  induction l generalizing s with
  | nil => simp [Loop.go]
  | cons v vs ih =>
    rcases hb : L.body s v with ⟨b, st⟩
    cases st with
    | cont s'' =>
      simp only [Loop.go, hb] at h ⊢
      simp [ih s'' h]
    | ret r' => simp [Loop.go, hb] at h

/-- **No terminal makes a source that stops panic.** A terminal answers
every `yield` with true, or false once, and then returns: the source is
never asked to go on after false. So over a source that stops the call
returns or reads for ever, and never ends in Go's range-over-func panic. -/
theorem consume_not_panicked (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (s : σ) :
    (consume L c s).final ≠ .panicked := by
  rw [(consume_wf L hc s).2.2]
  unfold Go.end
  have := hc.fin_ne_panicked
  cases hr : (L.go c.out s).res with
  | inr r => simp
  | inl s' =>
    simp only
    cases hf : c.fin <;> simp_all

/-- The call returns the loop's value when the source returns. -/
theorem consume_value (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (hf : c.fin = .returned) (s : σ) :
    (consume L c s).final = .ret (L.valueFrom c.out s) := by
  rw [(consume_wf L hc s).2.2]
  unfold Go.end Loop.valueFrom
  cases hr : (L.go c.out s).res <;> simp [hf]

/-- A loop that returns at a value returns, whatever the source does after
it: a source cut where it would go on, even. -/
theorem consume_returns_early (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (s : σ) (r : ρ)
    (h : (L.go c.out s).res = .inr r) : (consume L c s).final = .ret r := by
  rw [(consume_wf L hc s).2.2]
  simp [Go.end, h]

/-- A loop that goes through every value of a source that does not return
does not return. -/
theorem consume_diverges (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (hf : c.fin = .diverged) (s : σ)
    (s' : σ) (h : (L.go c.out s).res = .inl s') : (consume L c s).final = .diverged := by
  rw [(consume_wf L hc s).2.2]
  simp [Go.end, h, hf]

/-- The tags of a loop that returned early are the source's up to the value
it returned at, and no more. -/
theorem consume_tags_early (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (s : σ) (r : ρ)
    (h : (L.go c.out s).res = .inr r) :
    (consume L c s).tags = tagsBefore (L.go c.out s).skipped c := by
  rw [(consume_wf L hc s).2.1]
  simp [Go.tagsOf, h]

theorem consume_tags_through (L : Loop α σ ρ) {c : Proc α} (hc : Wf c) (s : σ) (s' : σ)
    (h : (L.go c.out s).res = .inl s') : (consume L c s).tags = c.tags := by
  rw [(consume_wf L hc s).2.1]
  simp [Go.tagsOf, h]

theorem Source.tagsBefore_length {t : Nat} {c : Proc α} (h : Source t c) :
    ∀ n, n < c.out.length → (tagsBefore n c).length = n + 1 := by
  induction h with
  | done => intro n hn; simp at hn
  | diverge => intro n hn; simp at hn
  | @step v k hf hk ih =>
    intro n hn
    cases n with
    | zero => simp [tagsBefore]
    | succ n =>
      simp only [out_read, out_emit, List.length_cons] at hn
      have := ih n (by omega)
      simp [tagsBefore, this]

/-- **Reads.** A source that reads once for each value is read once for each
value the loop looks at: a loop that returned at the `(n + 1)`th value read
`n + 1` values, and one that went through all of them read all of them. -/
theorem consume_reads {t : Nat} (L : Loop α σ ρ) {c : Proc α} (h : Source t c) (s : σ) :
    (consume L c s).reads = match (L.go c.out s).res with
      | .inr _ => (L.go c.out s).skipped + 1
      | .inl _ => c.out.length := by
  have hc := h.wf
  unfold Tm.reads
  cases hr : (L.go c.out s).res with
  | inr r =>
    rw [consume_tags_early L hc s r hr]
    exact h.tagsBefore_length _ (L.go_inr_lt _ _ r hr)
  | inl s' =>
    rw [consume_tags_through L hc s s' hr, ← nreads_eq_tags, h.nreads_eq]

/-- A loop never reads past the values of its source. -/
theorem consume_reads_le {t : Nat} (L : Loop α σ ρ) {c : Proc α} (h : Source t c) (s : σ) :
    (consume L c s).reads ≤ c.out.length := by
  rw [consume_reads L h s]
  cases hr : (L.go c.out s).res with
  | inr r => exact L.go_inr_lt _ _ r hr
  | inl s' => exact Nat.le_refl _

/-- **A source that closes.** One that reads once more after its `yield`
returned false (`closeWith`) is read once more when the loop returned early,
and not when it went through every value: the same calls, the same end. -/
theorem consume_closeWith (L : Loop α σ ρ) (t : Nat) {c : Proc α} (hc : Wf c) (s : σ) :
    (consume L (closeWith t c) s).calls = (L.go c.out s).calls ∧
    (consume L (closeWith t c) s).tags = (match (L.go c.out s).res with
      | .inr _ => tagsBefore (L.go c.out s).skipped c ++ [t]
      | .inl _ => c.tags) ∧
    (consume L (closeWith t c) s).final = Go.end L c (L.go c.out s).res := by
  induction hc generalizing s with
  | done => simp [closeWith, consume, Loop.go, Tm.calls, Tm.tags, Tm.final, Go.end, Proc.tags, Proc.fin]
  | diverge => simp [closeWith, consume, Loop.go, Tm.calls, Tm.tags, Tm.final, Go.end, Proc.tags, Proc.fin]
  | @read t' k _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih s
    simp only [closeWith, consume, Tm.calls, Tm.tags, Tm.final, out_read, Go.end, Proc.fin]
    refine ⟨h1, ?_, h3⟩
    rw [h2]
    cases (L.go k.out s).res <;> simp [tagsBefore, Proc.tags]
  | @emit v k hf hk ih =>
    rw [out_emit]
    rcases hb : L.body s v with ⟨b, st⟩
    cases st with
    | cont s' =>
      obtain ⟨h1, h2, h3⟩ := ih s'
      simp only [closeWith, consume, hb, Loop.go, Tm.calls_callIf, Tm.tags_callIf, Tm.final_callIf,
        ↓reduceIte, h1, h2, h3, Go.end, Proc.fin, Proc.tags]
      cases (L.go (k true).out s').res <;> simp [tagsBefore]
    | ret r =>
      simp [closeWith, consume, hb, Loop.go, Tm.afterBreak, Tm.calls_callIf, Tm.tags_callIf,
        Tm.final_callIf, Tm.calls, Tm.tags, Tm.final, Go.end, tagsBefore]

end Collect
