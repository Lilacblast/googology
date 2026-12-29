import Std

namespace Fold

/-- The fragment of the order theory of the first uncountable ordinal
needed for a simultaneous finite reflection frame. -/
structure OmegaSpace where
  L : Type
  lt : L → L → Prop
  wf : WellFounded lt
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  tri : ∀ a b, lt a b ∨ a = b ∨ lt b a
  zero : L
  next : ∀ a, ∃ b, lt a b
  enum : ∀ a, ∃ f : Nat → L, ∀ x, lt x a → ∃ n, f n = x
  union : ∀ f : Nat → L, ∃ b, ∀ x, lt x b ↔ ∃ n, lt x (f n)

end Fold
