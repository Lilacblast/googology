import Presentation

namespace Fold
open Relation

variable {α β : Type} {R : α → α → Prop} {S : β → β → Prop}

theorem StrictWell.collapse (w : StrictWell R) {x y : α} (p : TransGen R x y) : R x y := by
  induction p with
  | single e => exact e
  | tail _ e ih => exact w.trans ih e

theorem StrictWell.least (w : StrictWell R) (p : α → Prop) (h : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, R y x → ¬p y := by
  obtain ⟨x,hx⟩ := h
  induction x using w.wf.induction with
  | h x ih =>
    by_cases l : ∃ y, R y x ∧ p y
    · obtain ⟨y,e,k⟩ := l
      exact ih y e k
    · exact ⟨x,hx,fun y e k => l ⟨y,e,k⟩⟩

structure Initial (R : α → α → Prop) (S : β → β → Prop) (f : α → β) : Prop where
  strict : ∀ i j, R i j → S (f i) (f j)
  reflect : ∀ i j, S (f i) (f j) → R i j
  onto : ∀ x b, S b (f x) → ∃ a, R a x ∧ f a = b

theorem initialSegment (u : StrictWell R) (w : StrictWell S)
    {top : α} {y : β} (all : ∀ a, R a top ∨ a = top) (h : Fits R S top y) :
    ∃ f, Initial R S f ∧ (S (f top) y ∨ f top = y) := by
  have seed (x : α) : ∃ b, Fits R S x b := by
    rcases all x with l|rfl
    · obtain ⟨b,_,fit⟩ := h.step l
      exact ⟨b,fit⟩
    · exact ⟨y,h⟩
  let f (x : α) := (w.least _ (seed x)).choose
  have fit (x : α) : Fits R S x (f x) := (w.least _ (seed x)).choose_spec.1
  have least (x : α) (b : β) : S b (f x) → ¬Fits R S x b := (w.least _ (seed x)).choose_spec.2 b
  have bound (x : α) (b : β) (k : Fits R S x b) : S (f x) b ∨ f x = b :=
    by
      rcases w.tri (f x) b with l|e|r
      · exact .inl l
      · exact .inr e
      · exact (least x b r k).elim
  have mono (x z : α) (e : R x z) : S (f x) (f z) := by
    obtain ⟨b,p,k⟩ := (fit z).step e
    rcases bound x b k with l|eq
    · exact w.trans l (w.collapse p)
    · rw [eq]; exact w.collapse p
  refine ⟨f,⟨mono,?_,?_⟩,bound _ _ h⟩
  · intro i j e
    rcases u.tri i j with l|rfl|r
    · exact l
    · exact (w.irrefl _ e).elim
    · exact (w.irrefl _ (w.trans e (mono _ _ r))).elim
  · intro x b bx
    obtain ⟨a,ha,before⟩ := u.least (fun a => ¬S (f a) b)
      ⟨x,fun r => w.irrefl _ (w.trans bx r)⟩
    have k : Fits R S a b := by
      apply Fits.node
      intro t ta
      have tb := Classical.byContradiction (before t ta)
      exact ⟨f t,.single tb, fit _⟩
    have eq := (bound a b k).resolve_left ha
    refine ⟨a,?_,eq⟩
    rcases u.tri a x with l|rfl|r
    · exact l
    · rw [eq] at bx; exact (w.irrefl _ bx).elim
    · rw [←eq] at bx; exact (w.irrefl _ (w.trans bx (mono _ _ r))).elim

end Fold
