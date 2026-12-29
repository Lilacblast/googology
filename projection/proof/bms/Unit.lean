import Row

namespace Fold.Shift
open Cut

variable {c : Cut} {A : Ancestry} {v : Heights} {d i j m : Nat}
variable (S : Shift c A v d) (unit : UnitRow (record A v) v (c.x+1))

include S
theorem atShift (e : c.follows A v i) (ix : i < c.x) (n : Nat) :
    c.shift A v d (c.pos n i) = v i + n*d := by
  have ri := (S.F.records v).le e
  have h : c.follows A v (c.src (c.pos n i)) := by rw [c.src_pos n ri ix]; exact e
  rw [moved d h,c.src_pos n ri ix,c.block_pos n ri ix]

include unit
theorem inactive (h : ¬c.follows A v (c.src j)) (lt : m < c.shift A v d j) :
    ∃ i, c.shifted A v d i j ∧ c.shift A v d i = m := by
  rw [unmoved d h] at lt
  obtain ⟨a,aj,eq⟩ := unit (c.src j) (Nat.lt_succ_of_lt (c.src_lt j)) m lt
  have ax := Nat.lt_trans (S.F.lt aj.1) (c.src_lt j)
  have dead : ¬c.follows A v (c.src (c.atBlock (c.block j) a)) := by
    rw [c.src_at _ ax]
    exact fun ha => h ((S.F.records v).join ha (.inr aj))
  exact ⟨_,atLift (S.F.records v) aj,by rw [unmoved d dead,c.src_at _ ax,eq]⟩

theorem prefixUnit (h : c.follows A v (c.src j)) (lt : m < v c.r) :
    ∃ i, c.shifted A v d i j ∧ c.shift A v d i = m := by
  obtain ⟨a,ar,eq⟩ := unit c.r (Nat.lt_succ_of_lt c.rx) m lt
  have p := (S.F.records v).up ar h
  have lo := S.F.lt ar.1
  refine ⟨_, atLift (S.F.records v) p, ?_⟩
  rw [c.at_old lo,old_shift d (Nat.lt_trans lo c.rx),eq]

theorem sameUnit (h : c.follows A v (c.src j))
    (lo : v c.r + c.block j*d ≤ m) (lt : m < c.shift A v d j) :
    ∃ i, c.shifted A v d i j ∧ c.shift A v d i = m := by
  rw [moved d h] at lt
  obtain ⟨a,aj,eq⟩ := unit (c.src j) (Nat.lt_succ_of_lt (c.src_lt j))
    (m - c.block j*d) (by omega)
  have ax := Nat.lt_trans (S.F.lt aj.1) (c.src_lt j)
  have ra := S.F.ordered h (.inr aj) (by omega)
  have ha := S.F.segment h (.inr aj.1) ra
  refine ⟨_, atLift (S.F.records v) aj, ?_⟩
  rw [c.at_new ra,S.atShift ha ax]
  omega

theorem crossUnit (h : c.follows A v (c.src j))
    (lo : v c.r ≤ m) (lt : m < v c.r + c.block j*d) :
    ∃ i, c.shifted A v d i j ∧ c.shift A v d i = m := by
  have hd : 0 < d := by
    by_cases e : d = 0
    · rw [e,Nat.mul_zero] at lt; omega
    · omega
  let a := v c.r + (m - v c.r) % d
  let n := (m - v c.r) / d
  have ltBlock : n < c.block j := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  have low : v c.r ≤ a := Nat.le_add_right _ _
  have high : a < v c.r + d := Nat.add_lt_add_left (Nat.mod_lt _ hd) _
  obtain ⟨i,ix,eq⟩ := unit c.x (Nat.lt_succ_self c.x) a (Nat.lt_of_lt_of_le high S.ceiling)
  have ri := S.F.ordered (.inr S.root) (.inr ix) (by omega)
  have bound := S.F.lt ix.1
  have gap : c.seam (c.pos n i) j :=
    ⟨c.after_root ri n,by rw [c.block_pos _ ri bound]; exact ltBlock⟩
  refine ⟨c.pos n i,?_,?_⟩
  · rw [shifted,cloneFar gap,c.src_pos _ ri bound,eq]
    exact ⟨⟨ix,high⟩,h⟩
  · rw [S.atShift (S.main ri ix.1) bound,eq]
    unfold a n
    rw [Nat.mul_comm ((m - v c.r)/d),Nat.add_assoc,Nat.mod_add_div]
    omega

theorem unitRow (n : Nat) : UnitRow (c.shifted A v d) (c.shift A v d) n := by
  intro j _ m lt
  by_cases h : c.follows A v (c.src j)
  · by_cases l : m < v c.r
    · exact S.prefixUnit unit h l
    · by_cases r : m < v c.r + c.block j*d
      · exact S.crossUnit unit h (by omega) r
      · exact S.sameUnit unit h (by omega) lt
  · exact S.inactive unit h lt

end Fold.Shift
