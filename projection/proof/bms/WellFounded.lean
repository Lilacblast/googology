import Transfer
import Margin

namespace Fold.Board

def arcs (B : Board) (h : Nat) : Arc := fun z i j =>
  (z < h ∧ anc B.M (z+1) i j) ∨ (0 < B.s i j ∧ z < h + B.s i j)

def graph (h : Nat) (B : Board) : Graph := ⟨B.len, B.arcs h⟩

def rankColor (B : Board) (h : Nat) (c : Cut) (t : Nat) :=
  if B.s c.r c.x = 0 then t-1 else h + B.s c.r c.x - 1

variable {B : Board} {c : Cut} {h m n t : Nat}

namespace Eligible
variable (e : B.Eligible h c t) (v : B.Valid h m)
include e

theorem rootColor : B.arcs h (B.rankColor h c t) c.r c.x := by
  obtain ⟨p,th,_⟩ := e.active
  unfold rankColor
  split
  · left; rw [Nat.sub_add_cancel p]; exact ⟨by omega,e.parent⟩
  · right; omega

theorem covers {z : Nat} (l : z+1 < t ∨ (z+1 = t ∧ ¬Parent B.M t c.r c.x)) :
    z < B.rankColor h c t := by
  have th := e.active.2.1
  unfold rankColor
  split
  · next eq =>
    have near := e.permit.resolve_right (by omega)
    rcases l with h|h
    · omega
    · exact (h.2 near).elim
  · omega

include v

theorem color_lt : B.rankColor h c t < h + m := by
  obtain ⟨p,th,_⟩ := e.active
  have bound := v.bound c.r c.x c.rx (by rw [e.last]; omega)
  unfold rankColor; split <;> omega

theorem trace (n : Nat) {z i j : Nat} (ij : i < j) (a : (B.copy c t n).arcs h z i j) :
    c.copied (B.arcs h) (B.rankColor h c t) z i j := by
  change (z < h ∧ anc (expand B.M c t) (z+1) i j) ∨
    (0 < c.carry B.s i j ∧ z < h + c.carry B.s i j) at a
  by_cases se : c.seam i j
  · rw [Cut.copied, if_pos se, Cut.through, if_neg (Nat.not_lt.mpr se.1)]
    rcases a with ⟨zh,rel⟩|⟨pos,zs⟩
    · obtain ⟨cut,xr,next⟩ := e.pivot.crossing (e.safe v) zh se rel
      refine ⟨e.covers cut, .inl ⟨zh,xr⟩, ?_⟩
      exact next.imp_right fun w => .inl ⟨zh,w⟩
    · obtain ⟨left,top,right⟩ := (Cut.carry_across (s := B.s) se).mp (Nat.le_refl _)
      refine ⟨?_,.inr (by omega),?_⟩
      · unfold rankColor; split <;> omega
      · exact right.imp_right fun r => .inr (by omega)
  · rw [Cut.copied, if_neg se]
    rcases a with ⟨zh,rel⟩|rest
    · exact .inl ⟨zh,(e.pivot.inherited (e.safe v) zh ij se).mp rel⟩
    · rw [Cut.carry_inherit _ se] at rest
      exact .inr rest

theorem step (n : Nat) : Step (h + m) (graph h (B.copy c t n)) (graph h B) :=
  .inr ⟨⟨c,B.rankColor h c t, e.color_lt v, e.last, e.rootColor, fun _ _ _ _ ij _ a =>
    e.trace v n ij a⟩⟩

end Eligible

/-- Larger than the actual fixed-height rule: every positive-margin
ancestor is allowed, as are truncations and any finite prefix of a copy ray. -/
inductive Move (h : Nat) : Board → Board → Prop where
  | trim {B : Board} {n : Nat} (lt : n < B.len) : Move h (B.take n) B
  | expand {B : Board} {c : Cut} {t : Nat} (e : B.Eligible h c t) (n : Nat) :
      Move h (B.copy c t n) B

theorem Move.preserves {D : Board} (a : Move h D B) (v : B.Valid h m) :
    D.Valid h m := by
  cases a with
  | trim lt => exact v.take (Nat.le_of_lt lt)
  | expand e n => exact e.valid v n

theorem Move.step {D : Board} (a : Move h D B) (v : B.Valid h m) :
    Step (h + m) (graph h D) (graph h B) := by
  cases a with
  | trim lt => exact .inl ⟨lt,fun _ _ _ _ _ _ z => z⟩
  | expand e n => exact e.step v n

theorem accessible (v : B.Valid h m) : Acc (Move h) B := by
  induction B using (InvImage.wf (graph h) (graph_wellFounded (h+m))).induction with
  | h B ih =>
    constructor
    intro D s
    exact ih D (s.step v) (s.preserves v)

theorem diagonal_accessible (h m : Nat) : Acc (Move h) (diag (m+1)) :=
  accessible (diag_valid h m)

end Fold.Board
