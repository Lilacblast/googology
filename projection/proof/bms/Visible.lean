import Lex

namespace Fold.Board

variable {A B D : Board} {h k t u i j : Nat} {c : Cut}

theorem length (eq : showBoard h A = showBoard k B) : A.len = B.len :=
  congrArg Surface.len eq

theorem sameValue (eq : showBoard h A = showBoard k B)
    (hi : i < A.len) (up : 0 < u) (ah : u ≤ h) (bk : u ≤ k) :
    A.M u i = B.M u i := by
  have bi := hi
  rw [length eq] at bi
  rw [←cell hi up ah,eq,cell bi up bk]

theorem visibleAnc (eq : showBoard h A = showBoard k B)
    (ah : u ≤ h) (bk : u ≤ k) (hj : j < A.len) :
    anc A.M u i j ↔ anc B.M u i j := by
  induction u generalizing i j with
  | zero => exact Iff.rfl
  | succ u ih =>
    have a : u ≤ h := by omega
    have b : u ≤ k := by omega
    rw [anc,anc]
    simp only [record,On,ih a b hj]
    refine and_congr_right fun ij => forall_congr' fun r =>
      imp_congr_right fun _ => imp_congr_right fun rj => ?_
    have F := forest B.M u
    rw [sameValue eq (Nat.lt_trans (F.lt ij) hj) (by omega) ah bk,
        sameValue eq (Nat.lt_of_le_of_lt (F.le rj) hj) (by omega) ah bk]

theorem visibleTop (eq : showBoard h A = showBoard k B) (hj : j < A.len)
    (a : A.Top h t j) : B.Top k t j := by
  obtain ⟨pos,th,high,off⟩ := a
  have self := cell hj pos th
  rw [eq] at self
  have tk : t ≤ k := by
    by_cases le : t ≤ k
    · exact le
    rw [zeroCell (Nat.lt_of_not_le le)] at self
    omega
  have bj := hj
  rw [length eq] at bj
  rw [cell bj pos tk] at self
  refine ⟨pos,tk,by omega,?_⟩
  intro v tv vk
  rw [←cell bj (by omega) vk,←eq]
  by_cases vh : v ≤ h
  · rw [cell hj (by omega) vh,off v tv vh]
  · exact zeroCell (by omega)

theorem visibleCopy (eq : showBoard h A = showBoard k B)
    (last : A.len = c.x+1) (th : t ≤ h) (tk : t ≤ k) (n : Nat) :
    showBoard h (A.copy c t n) = showBoard k (B.copy c t n) := by
  classical
  have src (i : Nat) : c.src i < A.len := by rw [last]; exact Nat.lt_succ_of_lt (c.src_lt i)
  have post (i : Nat) : c.src i < B.len := by rw [←length eq]; exact src _
  unfold showBoard
  refine congrArg (Surface.mk n) ?_
  funext i u
  by_cases a : i < n ∧ 0 < u
  · obtain ⟨hi,up⟩ := a
    by_cases low : u ≤ t
    · have ah := Nat.le_trans low th
      have bk := Nat.le_trans low tk
      have old (v : Nat) (vt : v ≤ t) : anc A.M v c.r (c.src i) ↔ anc B.M v c.r (c.src i) :=
        visibleAnc eq (Nat.le_trans vt th) (Nat.le_trans vt tk) (src i)
      have congr : c.follows (anc A.M (u-1)) (A.M u) (c.src i) ↔
          c.follows (anc B.M (u-1)) (B.M u) (c.src i) := by
        cases u with
        | zero => contradiction
        | succ v => exact or_congr Iff.rfl (old (v+1) low)
      have a1 : c.r < A.len := by rw [last]; exact Nat.lt_succ_of_lt c.rx
      have a2 : c.x < A.len := by rw [last]; omega
      simp only [copy,hi,up,ah,bk,and_self,if_true,expand,low,Cut.shift,
        delta,sameValue eq (src i) up ah bk,sameValue eq a1 up ah bk,sameValue eq a2 up ah bk]
      exact congrArg (Nat.add _) (ite_congr (propext congr) (fun _ => rfl) (fun _ => rfl))
    · have e := congrArg (fun v : Surface => v.cell (c.src i) u) eq
      simpa only [showBoard,copy,hi,up,src i,post i,true_and,expand,if_neg low] using e
  · simp only [copy]
    rw [if_neg (fun l => a ⟨l.1,l.2.1⟩),if_neg (fun l => a ⟨l.1,l.2.1⟩)]

theorem visibleTake (eq : showBoard h A = showBoard k B) (hj : j ≤ A.len) :
    showBoard h (A.take j) = showBoard k (B.take j) := by
  unfold showBoard
  refine congrArg (Surface.mk j) ?_
  funext i u
  by_cases hi : i < j
  · have ia := Nat.lt_of_lt_of_le hi hj
    have ib := ia
    rw [length eq] at ib
    have e := congrArg (fun v : Surface => v.cell i u) eq
    simpa only [showBoard,take,hi,ia,ib] using e
  · simp [take,hi]

theorem ordinaryLift (eq : showBoard h A = showBoard k B)
    (s : Raw .ordinary h D A) :
    ∃ E, Raw .ordinary k E B ∧ showBoard h D = showBoard k E := by
  have len := length eq
  cases s with
  | crop last => exact ⟨_,.crop (len.symm.trans last),visibleTake eq (by omega)⟩
  | @pos A c t f n nz =>
    have hx : c.x < A.len := by rw [f.last]; omega
    have top := visibleTop eq hx f.active
    have th := f.active.2.1
    have tk := top.2.1
    have tp := top.1
    have sel : Parent A.M t c.r c.x := f.selected
    have parent : Parent B.M t c.r c.x :=
      ⟨(visibleAnc eq th tk hx).mp sel.1,by
        rw [←sameValue eq hx tp th tk, ←sameValue eq (Nat.lt_trans c.rx hx) tp th tk,sel.2]⟩
    have g : B.Fire .ordinary k c t := ⟨len.symm.trans f.last,top,parent⟩
    exact ⟨_,.pos g n nz,visibleCopy eq f.last th tk _⟩

end Fold.Board
