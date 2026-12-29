import Std

/-!
Exact comparison and expansion fragment for the two paths in Reachable.mjs.
The surrounding projection is common and order preserving. The reduction
from the full formulas, including the zero multiplier, is in 证明.md.
-/

namespace Projection.Reachable

inductive Argument where
  | initial                     -- D
  | endpoint                    -- Ω_{OFP_{α+2}+OFP_{α+1}}
  | atD (argument : Argument)
  | atSecondAlpha (argument : Argument)
  deriving DecidableEq

open Argument

-- The four ranges, in ascending order, are (α,D), D, (D,OFP_{α+1}), endpoint.
def band : Argument → Nat
  | atD _ => 0
  | initial => 1
  | atSecondAlpha _ => 2
  | endpoint => 3

def smaller : Argument → Argument → Prop
  | atD x, atD y | atSecondAlpha x, atSecondAlpha y => smaller x y
  | x, y => band x < band y

def repeatPair : Nat → Argument → Argument
  | 0, x => x
  | n+1, x => atSecondAlpha (repeatPair n x)

def parent (n : Nat) := atD (repeatPair n initial)

-- All the repeated pairs except the innermost one survive the zero step.
def visibleChild (n : Nat) := atD (repeatPair n endpoint)

-- At parent 1 the self-binding D iterates the entire argument.
def selfSequence : Nat → Argument
  | 0 => atD endpoint
  | n+1 => atD (atSecondAlpha (selfSequence n))

theorem repeat_strict {x y : Argument} (h : smaller x y) (n : Nat) :
    smaller (repeatPair n x) (repeatPair n y) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [repeatPair, smaller] using ih

theorem parent_increases (n : Nat) : smaller (parent n) (parent (n+1)) := by
  induction n with
  | zero => exact Nat.lt_succ_self 1
  | succ n ih => simpa only [parent, repeatPair, smaller] using ih

theorem exceeds_parent (n : Nat) : smaller (parent (n+1)) (visibleChild n) := by
  induction n with
  | zero => exact Nat.lt_succ_self 2
  | succ n ih => simpa only [parent, visibleChild, repeatPair, smaller] using ih

theorem clears_bound (n : Nat) : smaller (parent n) (visibleChild n) := by
  exact repeat_strict (x := initial) (y := endpoint) (by simp [smaller, band]) n

theorem visible_descends (n : Nat) :
    smaller (visibleChild (n+1)) (visibleChild n) := by
  induction n with
  | zero => exact Nat.lt_succ_self 2
  | succ n ih => simpa only [visibleChild, repeatPair, smaller] using ih

theorem self_descends (n : Nat) : smaller (selfSequence (n+1)) (selfSequence n) := by
  induction n with
  | zero => exact Nat.lt_succ_self 2
  | succ n ih => simpa only [selfSequence, smaller] using ih

theorem strict_direct (n : Nat) :
    smaller (parent 0) (selfSequence (n+1)) ∧
    smaller (selfSequence (n+1)) (parent 1) := by
  cases n <;> simp [parent, repeatPair, selfSequence, smaller, band]

theorem descending_not_wellFounded {A : Type} {r : A → A → Prop} (f : Nat → A)
    (h : ∀ n, r (f (n+1)) (f n)) : ¬ WellFounded r := by
  intro wf
  have impossible : ∀ a, Acc r a → ∀ n, a ≠ f n := by
    intro a accessible
    induction accessible with
    | intro a _ ih =>
      intro n eq
      subst a
      exact ih _ (h n) (n+1) rfl
  exact impossible _ (wf.apply (f 0)) 0 rfl

def restriction (domain : Argument → Prop) (x y : Subtype domain) := smaller x.val y.val

theorem visible_obstruction (domain : Argument → Prop)
    (contains : ∀ n, domain (visibleChild n)) : ¬ WellFounded (restriction domain) :=
  descending_not_wellFounded (fun n => (⟨visibleChild n, contains n⟩ : Subtype domain))
    visible_descends

theorem direct_obstruction (domain : Argument → Prop)
    (contains : ∀ n, domain (selfSequence (n+1))) : ¬ WellFounded (restriction domain) :=
  descending_not_wellFounded (fun n => (⟨selfSequence (n+1), contains n⟩ : Subtype domain))
    (fun n => self_descends (n+1))

/- The common context is injective on the four tested arguments.
   This finite restriction uses the three relevant comparison rules,
   in particular the different treatment of a folded argument against Ω₂. -/
namespace Cycle

inductive Body where
  | nested        -- ψ_β(ψ_γ(γ·ω))
  | third         -- α₃
  | boundary      -- Ω_{α+2}
  deriving DecidableEq

inductive Slot where
  | project (body : Body)
  | omegaTwo
  deriving DecidableEq

open Body Slot

-- In the same subscript comparison the first two have the same
-- comparison argument ψ_{α₃}(α₃). The lifted one wins the tie.
def sameSubscriptLess : Body → Body → Prop
  | boundary, b => b ≠ boundary
  | third, b => b = nested
  | nested, _ => False

-- Against Ω₂ the implementation uses the ordinary argument relative to D.
def less : Slot → Slot → Prop
  | project x, project y => sameSubscriptLess x y
  | project x, omegaTwo => x = nested
  | omegaTwo, project x => x ≠ nested
  | omegaTwo, omegaTwo => False

theorem notTransitive : ¬ ∀ a b c, less a b → less b c → less a c := by
  intro trans
  have h := trans (project nested) omegaTwo (project third) rfl (by simp [less])
  exact h

def descend : Nat → Slot
  | 0 => project nested
  | n+1 => match descend n with
    | project nested => project third
    | project third => omegaTwo
    | project boundary => omegaTwo
    | omegaTwo => project nested

theorem notWellFounded : ¬ WellFounded less := by
  apply descending_not_wellFounded descend
  intro n
  rw [descend]
  cases descend n with
  | omegaTwo => rfl
  | project b => cases b <;> simp [less, sameSubscriptLess]

theorem incompatible {A : Type} (r : A → A → Prop) (x y z : A)
    (xy : r x y) (yz : r y z) (zx : r z x) : ¬ WellFounded r := by
  let embed : Slot → A
    | .project .nested => x
    | .omegaTwo => y
    | .project _ => z
  apply descending_not_wellFounded (fun n => embed (descend n))
  intro n
  rw [descend]
  cases descend n with
  | omegaTwo => exact xy
  | project b => cases b <;> first | exact yz | exact zx

end Cycle

end Projection.Reachable
