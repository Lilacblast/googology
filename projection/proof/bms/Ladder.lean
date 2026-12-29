import Spine

namespace Fold.Board

variable {B : Board} {h X k i j R : Nat}

theorem ladder_stays (B : Board) (h X k : Nat) (hi : i ≤ X+1) :
    (B.ladder h X k).M h i = B.M h i :=
  expand_stays _ (ladderCut X) _ _ _ (show i < X+2 by omega)

theorem ladder_inherits (B : Board) (h X k : Nat) (ij : i < j) (hj : j ≤ X+1) :
    (B.ladder h X k).s i j = B.s i j :=
  Cut.carry_old (c := ladderCut X) ij (show j < X+2 by omega) _

theorem ladder_endpoint (B : Board) (h X k : Nat) (iX : i < X) :
    (B.ladder h X k).s i (X+2*k) = B.s i X := by
  have eq : X+2*k = (ladderCut X).start k := by simp [Cut.start, Cut.width,ladderCut,Nat.mul_comm]
  have ix : i < (ladderCut X).x := show i < X+2 by omega
  change (ladderCut X).carry B.s i (X+2*k) = _
  rw [eq,Cut.carry_inherit _ ((ladderCut X).oldNoLeft iX),
    Cut.src_id _ ix, Cut.start_src]
  rfl

variable (L : B.Spine h) (m : B.Mark h X)
include L

theorem ladder_spine (X k : Nat) : (B.ladder h X k).Spine h :=
  L.preserved _ _

theorem ladder_anc (X k : Nat) (hj : j ≤ X+1) :
    anc (B.ladder h X k).M h i j ↔ anc B.M h i j := by
  rw [(ladder_spine L X k).ancestors,L.ancestors]
  apply and_congr_right
  intro ij
  constructor <;> intro a v iv vj <;> have b := a v iv vj <;>
    simpa only [ladder_stays _ _ _ _ (show i ≤ X+1 by omega),
      ladder_stays _ _ _ _ (show v ≤ X+1 by omega)] using b

theorem ladder_mark (X k : Nat) (ix : i+2 < X) (prior : B.Mark h i) :
    (B.ladder h X k).Mark h i := by
  constructor
  · apply (ladder_spine L _ _).fresh.mpr
    intro j e
    rw [ladder_stays _ _ _ _ (by omega), ladder_stays _ _ _ _ (by omega)]
    exact L.fresh.mp prior.fresh j e
  · rw [ladder_stays _ _ _ _ (by omega), ladder_stays _ _ _ _ (by omega)]
    exact prior.one
  · rw [ladder_stays _ _ _ _ (by omega), ladder_stays _ _ _ _ (by omega)]
    exact prior.two
  · rw [ladder_inherits _ _ _ _ (by omega) (by omega)]
    exact prior.reserve

include m

theorem ladder_values (k n : Nat) :
    (B.ladder h X k).M h (X + 2*n) = B.M h X + n ∧
    (B.ladder h X k).M h (X + 2*n+1) = B.M h X + n + 1 := by
  have root : anc B.M h (ladderCut X).r (ladderCut X).x := (L.attached m).1
  have dx : delta B.M (ladderCut X) h h = 1 := by
    simp only [delta,ladderCut,if_true,m.two]; omega
  have x1 := L.moved root n (Nat.le_refl X) (show X < X+2 by omega)
  have x2 := L.moved root n (Nat.le_succ X) (show X+1 < X+2 by omega)
  have eq1 : (ladderCut X).pos n X = X+2*n := by
    simp [Cut.pos,ladderCut,Cut.width,Nat.mul_comm]
  have eq2 : (ladderCut X).pos n (X+1) = X+2*n+1 := by
    simp [Cut.pos,ladderCut,Cut.width,Nat.mul_comm]; omega
  rw [eq1,dx,Nat.mul_one] at x1
  rw [eq2,dx,Nat.mul_one,m.one,Nat.add_right_comm (B.M h X) 1 n] at x2
  exact ⟨x1,x2⟩

theorem ladder_rise (big : 0 < k) : anc (B.ladder h X k).M h X (X+2*k) := by
  apply (ladder_spine L X k).ancestors.mpr
  refine ⟨by omega,?_⟩
  intro a ha _
  rw [ladder_stays _ _ _ _ (by omega)]
  let n := (a-X)/2
  have cases : (a = X + 2*n ∧ 0 < n) ∨ a = X + 2*n+1 := by unfold n; omega
  obtain ⟨even,odd⟩ := ladder_values L m k n
  rcases cases with ⟨eq,pos⟩|eq
  · rw [eq,even]; omega
  · rw [eq,odd]; omega

theorem ladder_center (big : 0 < k) : Center (B.ladder h X k).M h X (X+2*k) := by
  have L' := ladder_spine L X k
  refine ⟨ladder_rise L m big,?_,?_⟩
  · apply L'.fresh.mpr
    intro a eq
    rw [ladder_stays _ _ _ _ (by omega), ladder_stays _ _ _ _ (by omega)]
    exact L.fresh.mp m.fresh a eq
  · intro a edge xa
    obtain ⟨ay,less⟩ := L'.ancestors.mp edge
    let n := (a-X-1)/2
    have cases : a = X+2*n+1 ∨ a = X+2*(n+1) := by unfold n; omega
    have eq : (B.ladder h X k).M h (X+2*n+1) = (B.ladder h X k).M h (X+2*(n+1)) := by
      rw [(ladder_values L m k n).2, (ladder_values L m k (n+1)).1]
      omega
    rcases cases with same|same
    · have z := less (X+2*(n+1)) (by omega) (by omega)
      rw [same,eq] at z
      omega
    · exact L'.flat.mpr ⟨X+2*n+1, by omega, by rw [same]; exact eq⟩

theorem ladder_fire (big : 3 ≤ k) (a : anc B.M h R X)
    (diff : k = B.M h X - B.M h R) (reserve : 0 < B.s R X) :
    (B.ladder h X k).Fire .fold h
      ⟨R,X+2*k,by have := (forest _ _).lt a; omega⟩ h := by
  have rx := (forest _ _).lt a
  have rise := ladder_rise L m (show 0 < k by omega)
  have old := (ladder_anc L X k (Nat.le_succ X)).mpr a
  have e := (ladder_values L m k k).1
  have lt := higher L.pos a
  refine ⟨rfl,(ladder_spine L X k).top ?_,.inl ⟨⟨(forest _ _).trans old rise,X,
    ladder_center L m (by omega),?_⟩,?_⟩⟩
  · change 0 < (B.ladder h X k).M h (X+2*k)
    omega
  · change (B.ladder h X k).M h R + (B.ladder h X k).M h (X+2*k) =
      2 * (B.ladder h X k).M h X
    rw [e,ladder_stays _ _ _ _ (by omega), ladder_stays _ _ _ _ (by omega)]
    omega
  · change 0 < (B.ladder h X k).s R (X+2*k)
    rw [ladder_endpoint _ _ _ _ rx]
    exact reserve

theorem ladder_last (big : 0 < k) :
    (B.ladder h X k).M h (X+2*k-1) = (B.ladder h X k).M h (X+2*k) := by
  have eq : X+2*k-1 = X+2*(k-1)+1 := by omega
  rw [eq,(ladder_values L m k (k-1)).2,(ladder_values L m k k).1]
  omega

end Fold.Board
