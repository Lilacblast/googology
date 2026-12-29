import Converter
import Commutation

/-! The ordinary sequence of 0 111 222 33 421 53. As in Expansion,
the last coordinate in the lists of columns is one-based. -/
namespace Projection.Binding.Tower
open Slot

def alpha := start.next 2
def beta := alpha.next 3
def aboveBeta := beta.next 1
def alphaTwo := alpha.next 2
def endpoint := alphaTwo.next 1

def chain (t : Expression) : Expression :=
  .call start (.call alpha (.call beta (.call aboveBeta t .zero) .zero) .zero) .zero

def parent : Expression := chain (.call alphaTwo (.call endpoint .zero .zero) .zero)

theorem parent_columns : parent.write rows 0 =
    [[0,0,1],[1,1,2],[2,2,3],[3,3,1],[4,2,2],[5,3,1]] := by rfl

theorem valid : parent.standardContext := by
  simp only [Expression.standardContext, parent, chain, Expression.valid, and_true]
  exact ⟨rfl, .inr ⟨2, by decide, by decide, rfl⟩, .inr ⟨3, by decide, by decide, rfl⟩,
    .inr ⟨1, by decide, by decide, rfl⟩,
    .inl ⟨.inl ⟨.inr ⟨2, by decide, by decide, rfl⟩, .inl (by decide)⟩, .inl (by decide)⟩,
    .inr ⟨1, by decide, by decide, rfl⟩⟩

def nested (p : Slot) : Nat → Expression
  | 0 => .zero
  | n+1 => .call p (nested p n) .zero

private theorem copies (p z : Slot) (h : z.point.family = 1) (n : Nat)
    (ss : List Slot) (x : Slot) :
    (Segment.mk p .zero .hole z).iterate false ss x n = nested p n := by
  induction n generalizing ss x with
  | zero => rfl
  | succ n ih =>
    simp only [Segment.iterate, Segment.copy, h, if_true, Segment.source, Ray.fill, ih, nested]
    rfl

theorem normal (n : Nat) :
    projectionStep .normal n parent = chain (nested alphaTwo (n+1)) := by
  change chain (.call alphaTwo ((Segment.mk alphaTwo .zero .hole endpoint).iterate false
    [alphaTwo,aboveBeta,beta,alpha,start] endpoint n) .zero) = _
  rw [copies alphaTwo endpoint rfl]
  rfl

private theorem write_nested (n d : Nat) :
    (nested alphaTwo n).write rows d = (List.range' d n).map (fun i => [i,2,2]) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [nested, Expression.write, List.range'_succ, List.map_cons, ih, List.append_nil]
    rfl

def ordinaryColumns (n : Nat) :=
  [[0,0,1],[1,1,2],[2,2,3],[3,3,1]] ++ (List.range' 4 (n+1)).map (fun i => [i,2,2])

theorem columns (n : Nat) : (projectionStep .normal n parent).write rows 0 = ordinaryColumns n := by
  rw [normal, ordinaryColumns]
  simp only [chain, Expression.write, List.append_nil, write_nested]
  rfl

theorem matrix_and_decode (n : Nat) :
    matrixStep .normal n parent = ordinaryColumns n ∧
    Parameters.decode (ordinaryColumns n) = some (chain (nested alphaTwo (n+1))) := by
  obtain ⟨v,h⟩ := commute valid .normal n
  rw [← h, ← columns n]
  exact ⟨rfl, (Parameters.decode_eq v).trans (congrArg some (normal n))⟩

end Projection.Binding.Tower
