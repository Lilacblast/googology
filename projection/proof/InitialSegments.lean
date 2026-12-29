import Commutation

/-! Equality of all strict initial segments. An absent bound means the
whole proper segment below the four-row seed. These sets are generated
independently, using the numeric and the projection step respectively. -/
namespace Projection.Binding
open Slot

abbrev Code := List (List Nat)
def matrix (t : Expression) : Code := t.write rows 0
def projected (t : Expression) : Code := t.write word 0

inductive Numeric : Code → Prop
  | first (m : Mode) (n : Nat) : Numeric (diagonalRows 0 (topIndex m n))
  | step {t : Expression} (valid : t.standardContext) (prev : Numeric (matrix t))
      (m : Mode) (n : Nat) : Numeric (matrixStep m n t)

inductive Generated : Expression → Prop
  | first (m : Mode) (n : Nat) : Generated (diagonal 0 (topIndex m n))
  | step {t : Expression} (prev : Generated t) (m : Mode) (n : Nat) :
      Generated (projectionStep m n t)

theorem Generated.read {t : Expression} (h : Generated t) :
    t.standardContext ∧ Numeric (matrix t) := by
  induction h with
  | first m n =>
    refine ⟨(top m n).1,?_⟩
    rw [matrix,(top m n).2]
    exact .first m n
  | step _ m n ih =>
    have e := commute ih.1 m n
    refine ⟨e.1,?_⟩
    rw [matrix,e.2]
    exact .step ih.1 ih.2 m n

theorem Numeric.read {c : Code} (h : Numeric c) :
    ∃ t, Generated t ∧ matrix t = c := by
  induction h with
  | first m n => exact ⟨_,.first m n,(top m n).2⟩
  | @step t valid prev m n ih =>
    obtain ⟨u,hu,e⟩ := ih
    have eq := Expression.injective hu.read.1 valid (.inl e)
    subst u
    exact ⟨_,.step hu m n,(commute valid m n).2⟩

def Named (c : Code) := ∃ t, Generated t ∧ projected t = c

-- Both erasures can be inverted on their standard domains.
noncomputable def decodeMatrix (c : {c // Numeric c}) := Classical.choose c.property.read
noncomputable def decodeName (c : {c // Named c}) := Classical.choose c.property

theorem decode_matrix (c : {c // Numeric c}) :
    Generated (decodeMatrix c) ∧ matrix (decodeMatrix c) = c.val :=
  Classical.choose_spec c.property.read

theorem decode_name (c : {c // Named c}) :
    Generated (decodeName c) ∧ projected (decodeName c) = c.val :=
  Classical.choose_spec c.property

def under (f : Expression → Code) (bound : Option Expression) (c : Code) : Prop :=
  ∀ t, bound = some t → c < f t

def admissible (bound : Option Expression) := ∀ t, bound = some t → Generated t

abbrev Matrices (b : Option Expression) := {c // Numeric c ∧ under matrix b c}
abbrev Projections (b : Option Expression) := {c // Named c ∧ under projected b c}

theorem restrict_order {t : Expression} {b : Option Expression} (hb : admissible b)
    (h : Generated t) : under matrix b (matrix t) ↔ under projected b (projected t) := by
  constructor
  · exact fun r x e => (Expression.strict h.read.1 (hb x e).read.1).mp (r x e)
  · exact fun r x e => (Expression.strict h.read.1 (hb x e).read.1).mpr (r x e)

variable {b : Option Expression}

noncomputable def toName (hb : admissible b) (x : Matrices b) : Projections b :=
  let c : {c // Numeric c} := ⟨x.val,x.property.1⟩
  let t := decodeMatrix c
  have h := decode_matrix c
  ⟨projected t,⟨t,h.1,rfl⟩,(restrict_order hb h.1).mp (h.2.symm ▸ x.property.2)⟩

noncomputable def toMatrix (hb : admissible b) (y : Projections b) : Matrices b :=
  let c : {c // Named c} := ⟨y.val,y.property.1⟩
  let t := decodeName c
  have h := decode_name c
  ⟨matrix t,h.1.read.2,(restrict_order hb h.1).mpr (h.2.symm ▸ y.property.2)⟩

theorem name_at (hb : admissible b) (x : Matrices b) {t : Expression}
    (h : Generated t) (e : matrix t = x.val) : (toName hb x).val = projected t := by
  have u := decode_matrix ⟨x.val,x.property.1⟩
  exact congrArg projected (Expression.injective u.1.read.1 h.read.1 (.inl (u.2.trans e.symm)))

theorem matrix_at (hb : admissible b) (y : Projections b) {t : Expression}
    (h : Generated t) (e : projected t = y.val) : (toMatrix hb y).val = matrix t := by
  have u := decode_name ⟨y.val,y.property.1⟩
  exact congrArg matrix (Expression.injective u.1.read.1 h.read.1 (.inr (u.2.trans e.symm)))

theorem initialSegments (hb : admissible b) :
    (∀ x : Matrices b, toMatrix hb (toName hb x) = x) ∧
    (∀ y : Projections b, toName hb (toMatrix hb y) = y) ∧
    (∀ x y : Matrices b, x.val < y.val ↔ (toName hb x).val < (toName hb y).val) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨t,h,e⟩ := x.property.1.read
    exact Subtype.ext ((matrix_at hb _ h (name_at hb x h e).symm).trans e)
  · intro y
    obtain ⟨t,h,e⟩ := y.property.1
    exact Subtype.ext ((name_at hb _ h (matrix_at hb y h e).symm).trans e)
  · intro x y
    obtain ⟨t,h,e⟩ := x.property.1.read
    obtain ⟨u,k,f⟩ := y.property.1.read
    rw [name_at hb x h e,name_at hb y k f,←e,←f]
    exact Expression.strict h.read.1 k.read.1

theorem belowTop : admissible none := by
  intro t e
  cases e

theorem belowNode {t : Expression} (h : Generated t) : admissible (some t) := by
  rintro y eq
  exact (Option.some.inj eq) ▸ h

theorem transfer (hb : admissible b)
    (wf : WellFounded (fun x y : Matrices b => x.val < y.val)) :
    WellFounded (fun x y : Projections b => x.val < y.val) := by
  apply Subrelation.wf _ (InvImage.wf (toMatrix hb) wf)
  intro x y h
  have iso := initialSegments hb
  apply (iso.2.2 _ _).mpr
  rwa [iso.2.1,iso.2.1]

#print axioms commute
#print axioms initialSegments
#print axioms transfer

end Projection.Binding
