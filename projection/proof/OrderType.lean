import Recognition
import Mathlib.SetTheory.Ordinal.Basic

noncomputable section
namespace Projection.Binding.Parameters
open Ordinal Boards

def matrixBefore (a b : Matrices none) := a.val < b.val
def valueBefore (a b : Written none) := Sum.Less a.val b.val

def projectionIso : matrixBefore ≃r valueBefore where
  toEquiv := Equiv.ofBijective (toWritten belowTop) <| by
    obtain ⟨_,inj,surj⟩ := written_segments belowTop
    exact ⟨fun _ _ eq => inj _ _ eq,surj⟩
  map_rel_iff' := fun {a b} => ((written_segments belowTop).1 a b).symm

local instance ordinaryOrder : IsWellOrder Fold.OrdinaryTerms Fold.ordLt where
  wf := Fold.ordinaryWellOrder.wf
  trichotomous a b h k := ((Fold.ordinaryWellOrder.tri a b).resolve_left h).resolve_right k

local instance matrixOrder : IsWellOrder _ matrixBefore where
  wf := matrix_wf
  trichotomous := by
    intro x y l r
    exact Subtype.ext (le_antisymm (le_of_not_gt r) (le_of_not_gt l))

local instance valueOrder : IsWellOrder _ valueBefore :=
  projectionIso.symm.toRelEmbedding.isWellOrder

theorem matrix_lt {x y : Matrices none} (l : x.val < y.val) :
    Fold.ordLt (original x) (original y) := term_lt _ _ l

def fullMatrices : PrincipalSeg matrixBefore Fold.ordLt where
  toFun := original
  inj' := by
    intro x y e
    rcases lt_trichotomy x.val y.val with l|h|l
    · exact False.elim (Fold.ordinaryWellOrder.irrefl _ (e ▸ matrix_lt l))
    · exact Subtype.ext h
    · exact False.elim (Fold.ordinaryWellOrder.irrefl _ (e ▸ matrix_lt l))
  map_rel_iff' := by
    intro x y
    change Fold.ordLt (original x) (original y) ↔ x.val < y.val
    refine ⟨fun lt => ?_,matrix_lt⟩
    rcases lt_trichotomy x.val y.val with l|h|l
    · exact l
    · have eq : x = y := Subtype.ext h
      exact False.elim (Fold.ordinaryWellOrder.irrefl _ (eq ▸ lt))
    · exact False.elim (Fold.ordinaryWellOrder.irrefl _ (Fold.ordinaryWellOrder.trans lt (matrix_lt l)))
  top := ceiling
  mem_range_iff_rel' := fun x => (original_range x).symm

def bmsRank (x : Fold.OrdinaryTerms) : Ordinal := typein Fold.ordLt x
def valueRank (y : Written none) : Ordinal := typein valueBefore y

theorem corresponding_rank (x : Matrices none) :
    bmsRank (original x) = valueRank (toWritten belowTop x) := by
  have a := typein_apply (fullMatrices : InitialSeg matrixBefore Fold.ordLt) x
  exact a.trans (typein_apply projectionIso.toInitialSeg x).symm

theorem executable_rank (x : Matrices none) :
    ∃ y : Written none, translate x.val = some y.val ∧ bmsRank (original x) = valueRank y :=
  ⟨_,translate_at belowTop x,corresponding_rank x⟩

theorem all_bms (b : Fold.OrdinaryTerms) (h : Fold.ordLt b ceiling) :
    ∃ x : Matrices none, ∃ y : Written none, original x = b ∧
      translate x.val = some y.val ∧ bmsRank b = valueRank y := by
  obtain ⟨a,rfl⟩ := (original_range b).mp h
  obtain ⟨y,t,e⟩ := executable_rank a
  exact ⟨a,y,rfl,t,e⟩

-- A failed short spelling falls back to the fully written argument.
theorem printed_rank (x : Matrices none) (read : Reader) (s : String) :
    ∃ y : Written none, translate x.val = some y.val ∧
      evaluate read (checked read s y.val) = some y.val ∧ bmsRank (original x) = valueRank y := by
  obtain ⟨y,eq,r⟩ := executable_rank x
  exact ⟨y,eq,accepted read s y.val,r⟩

theorem converter_correct (goal : Fold.Surface) (read : Reader) (s : String) :
    Found goal (Boards.initial goal.len) ↔
      ∃ x : Matrices none, ∃ y : Written none, (original x).val = some goal ∧
        translate x.val = some y.val ∧ evaluate read (checked read s y.val) = some y.val ∧
        bmsRank (original x) = valueRank y := by
  rw [accepted_iff]
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨y,t,a,h⟩ := printed_rank x read s
    exact ⟨x,y,e,t,a,h⟩
  · rintro ⟨x,_,e,_⟩
    exact ⟨x,e⟩

theorem returned_rank (x : Matrices none) {read : Reader} {s : String} (out : Returned read x.val s) :
    ∃ y : Written none, read s = some y.val ∧ bmsRank (original x) = valueRank y := by
  obtain ⟨t,ok,e,r⟩ := out.value
  obtain ⟨u,g,f⟩ := x.property.1.read
  have eq := Expression.injective ok g.read.1 (.inl (e.trans f.symm))
  subst t
  exact ⟨_,(toWritten_at belowTop x g f).symm ▸ r,corresponding_rank x⟩

theorem value_wf : WellFounded valueBefore := valueOrder.wf

theorem boundary_rank : bmsRank ceiling = type valueBefore :=
  (typein_top fullMatrices).trans projectionIso.ordinalType_congr

#print axioms executable_rank
#print axioms all_bms
#print axioms printed_rank
#print axioms converter_correct
#print axioms returned_rank
#print axioms value_wf
#print axioms boundary_rank
end Projection.Binding.Parameters
