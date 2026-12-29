import Std

/-! A relation-only comparison of well-founded ranks.
A source edge must be matched by a nonempty target path.
There is no injectivity or branch consistency assumption. -/
namespace Fold
open Relation

variable {α β γ : Type} {R : α → α → Prop} {S : β → β → Prop} {T : γ → γ → Prop}

def Simulation (R : α → α → Prop) (S : β → β → Prop) (f : α → β → Prop) : Prop :=
  ∀ {x y}, f x y → ∀ x', R x' x → ∃ y', TransGen S y' y ∧ f x' y'

def Fits (R : α → α → Prop) (S : β → β → Prop) (x : α) (y : β) : Prop :=
  ∃ f, f x y ∧ Simulation R S f

def LowerRank (R : α → α → Prop) (S : β → β → Prop) (x : α) (y : β) :=
  Fits R S x y ∧ ¬Fits S R y x

variable {x u : α} {y v : β} {z : γ}

theorem Simulation.lift {f : α → β → Prop} (sim : Simulation R S f)
    (a : f x y) (p : TransGen R u x) : ∃ v, TransGen S v y ∧ f u v := by
  induction p generalizing y with
  | single edge => exact sim a _ edge
  | tail _ edge ih =>
    obtain ⟨w,d,b⟩ := sim a _ edge
    obtain ⟨v,e,c⟩ := ih b
    exact ⟨v,e.trans d,c⟩

theorem Fits.refl (R : α → α → Prop) (x : α) : Fits R R x x :=
  ⟨Eq,rfl,by rintro _ _ rfl a e; exact ⟨a,.single e,rfl⟩⟩

theorem Fits.trans (a : Fits R S x y) (b : Fits S T y z) : Fits R T x z := by
  obtain ⟨f,fx,hf⟩ := a
  obtain ⟨g,gy,hg⟩ := b
  refine ⟨fun i k => ∃ j, f i j ∧ g j k, ⟨y,fx,gy⟩,?_⟩
  rintro i k ⟨j,ij,jk⟩ i' e
  obtain ⟨j',p,ij'⟩ := hf ij i' e
  obtain ⟨k',q,jk'⟩ := hg.lift jk p
  exact ⟨k',q,j',ij',jk'⟩

theorem Fits.step (a : Fits R S x y) (e : R u x) :
    ∃ v, TransGen S v y ∧ Fits R S u v := by
  obtain ⟨f,h,s⟩ := a
  obtain ⟨v,p,b⟩ := s h _ e
  exact ⟨v,p,f,b,s⟩

theorem Fits.lift (a : Fits R S x y) (e : TransGen R u x) :
    ∃ v, TransGen S v y ∧ Fits R S u v := by
  obtain ⟨f,h,s⟩ := a
  obtain ⟨v,p,b⟩ := s.lift h e
  exact ⟨v,p,f,b,s⟩

theorem Fits.node (h : ∀ u, R u x → ∃ v, TransGen S v y ∧ Fits R S u v) :
    Fits R S x y := by
  refine ⟨fun a b => (a = x ∧ b = y) ∨ Fits R S a b, .inl ⟨rfl,rfl⟩,?_⟩
  rintro a b rel a' e
  have k : ∃ v, TransGen S v b ∧ Fits R S a' v := by
    rcases rel with ⟨rfl,rfl⟩|q
    · exact h _ e
    · exact q.step e
  obtain ⟨v,d,g⟩ := k
  exact ⟨v,d,.inr g⟩

theorem Fits.up (a : Fits R S x v) (d : TransGen S v y) : Fits R S x y := by
  apply Fits.node
  intro i e
  obtain ⟨j,k,g⟩ := a.step e
  exact ⟨j,k.trans d,g⟩

theorem accPath (a : Acc R x) : Acc (TransGen R) x := by
  induction a with
  | intro x _ ih =>
    constructor
    intro u p
    cases p with
    | single e => exact ih _ e
    | tail prior e => exact (ih _ e).inv prior

theorem noReverse (a : Acc R x) (d : TransGen R u x) : ¬Fits R R x u := by
  have h := accPath a
  clear a
  induction h generalizing u with
  | intro x _ ih =>
    intro f
    obtain ⟨v,k,e⟩ := f.lift d
    exact ih u d k e

theorem Fits.strict (a : Fits R S x v) (d : TransGen S v y) (wf : Acc S y) :
    LowerRank R S x y :=
  ⟨a.up d,fun f => noReverse wf d (f.trans a)⟩

end Fold
