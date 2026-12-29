/-
  Lean 4.19.0, only Init. Bit i represents vertex i (0 <= i < 11).
  A proof of success is a chronological sequence of legal single forces.
  The negative checks use certificates of non-entry into a white set.
-/
import Init

namespace Leaky
abbrev V := Fin 11
abbrev Seed := Fin 2048
abbrev Leak := Option V

def bit (i : V) : Nat := 2 ^ i.val
def nbr (i : V) : Nat :=
  [18,429,1602,514,65,1026,788,258,194,76,36].getD i.val 0

theorem simple : (∀ i, nbr i < 2048 ∧ nbr i &&& bit i = 0) ∧
    (∀ i j, nbr i &&& bit j ≠ 0 ↔ nbr j &&& bit i ≠ 0) := by decide +kernel

def white (s : Nat) := 2047 ^^^ s
def pop : Nat → Nat → Nat
  | 0, _ => 0
  | h+1, m => pop h (m / 2) + m % 2
def size (s : Nat) := pop 11 s
def Sub (s t : Seed) : Prop := s.val &&& t.val = s.val

/-- The source is blue and is not the leak. Its white neighborhood is {y}. -/
def Legal (l : Leak) (w : Nat) (x y : V) : Prop :=
  w &&& bit x = 0 ∧ l ≠ some x ∧ nbr x &&& w = bit y

instance (l w x y) : Decidable (Legal l w x y) := by unfold Legal; infer_instance

inductive Clears (l : Leak) : Nat → Prop
  | done : Clears l 0
  | step {w : Nat} {x y : V} : Legal l w x y → Clears l (w ^^^ bit y) → Clears l w

def Zero (s : Seed) := Clears none (white s.val)
def One (s : Seed) := ∀ i : V, Clears (some i) (white s.val)
def Minimum (P : Seed → Prop) (s : Seed) := P s ∧ ∀ t, P t → size s.val ≤ size t.val

/-- A nonleaking source outside f cannot have exactly one neighbor in f.
    For y in f the equality in the premise would make y that unique neighbor. -/
def Block (l : Leak) (f : Nat) : Prop :=
  f ≠ 0 ∧ ∀ x : V, f &&& bit x = 0 → l ≠ some x →
    ∀ y : V, nbr x &&& f = bit y &&& f → bit y &&& f = 0

instance (l f) : Decidable (Block l f) := by unfold Block; infer_instance

theorem trapped {l w f} (b : Block l f) (c : Clears l w) : f &&& w ≠ f := by
  induction c with
  | done =>
    intro h
    exact b.1 (h.symm.trans (Nat.and_zero f))
  | @step w x y legal _ ih =>
    intro h
    obtain ⟨hx, hl, hy⟩ := legal
    have src : f &&& bit x = 0 := by
      rw [← h, Nat.and_assoc, hx, Nat.and_zero]
    have eq : nbr x &&& f = bit y &&& f := by
      rw [← hy, Nat.and_assoc, Nat.and_comm w f, h]
    have off := b.2 x src hl y eq
    apply ih
    rw [Nat.and_xor_distrib_left, h, Nat.and_comm f, off, Nat.xor_zero]

/-- A script lists the actual (source,target) pairs in order. -/
abbrev Script := List (V × V)

def replay (l : Leak) : Nat → Script → Bool
  | w, [] => w == 0
  | w, (x,y)::ms => decide (Legal l w x y) && replay l (w ^^^ bit y) ms

theorem replay_ok {l w ms} (h : replay l w ms = true) : Clears l w := by
  induction ms generalizing w with
  | nil =>
    have e : w = 0 := by simpa [replay] using h
    subst w
    exact .done
  | cons a ms ih =>
    obtain ⟨x,y⟩ := a
    rw [replay, Bool.and_eq_true] at h
    exact .step (of_decide_eq_true h.1) (ih h.2)

/-- Enumerate bit strings, keeping both their values and their weights. -/
def sweep (h : Nat) : (Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => (Nat → Nat → Bool) → Bool) (fun p => p 0 0)
    (fun _ recFn p => recFn (fun s c => p (s*2) c && p (s*2+1) (c+1))) h

theorem sweep_ok {h : Nat} {p : Nat → Nat → Bool} (b : sweep h p = true) (m : Nat)
    (hm : m < 2^h) : p m (pop h m) = true := by
  induction h generalizing p m with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact b
  | succ h ih =>
    rw [Nat.pow_succ] at hm
    have h' := ih (p := fun s c => p (s*2) c && p (s*2+1) (c+1)) b (m / 2) (by omega)
    rw [Bool.and_eq_true] at h'
    rw [pop]
    by_cases r : m % 2 = 0
    · rw [r, Nat.add_zero]
      rw [show m / 2 * 2 = m by omega] at h'
      exact h'.1
    · rw [show m % 2 = 1 by omega]
      rw [show m / 2 * 2 + 1 = m by omega] at h'
      exact h'.2

end Leaky
