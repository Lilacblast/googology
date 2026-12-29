import Matrix

namespace Fold

abbrev Margin := Nat → Nat → Nat

namespace Cut

/-- Diagonal values need no infinity constructor: equal endpoints simply
remove the rightmost comparison from the minimum. -/
def across (c : Cut) (s : Margin) (a b : Nat) :=
  let w := min (s a c.x) (s c.r c.x - 1)
  if c.r = b then w else min w (s c.r b)

def carry (c : Cut) (s : Margin) : Margin := fun i j =>
  if c.seam i j then c.across s (c.src i) (c.src j) else s (c.src i) (c.src j)

variable {c : Cut} {s : Margin} {i j a b u : Nat}

theorem across_le :
    u ≤ c.across s a b ↔
    u ≤ s a c.x ∧ u ≤ s c.r c.x - 1 ∧ (c.r = b ∨ u ≤ s c.r b) := by
  by_cases h : c.r = b
  · simp [across,h]; omega
  · simp [across,h]; omega

theorem carry_old (ij : i < j) (jx : j < c.x) (s : Margin) :
    c.carry s i j = s i j := by
  rw [carry, if_neg (c.oldNo jx), c.src_id jx, c.src_id (Nat.lt_trans ij jx)]

theorem carry_inherit (s : Margin) (no : ¬c.seam i j) :
    c.carry s i j = s (c.src i) (c.src j) := if_neg no

theorem carry_across (h : c.seam i j) :
    u ≤ c.carry s i j ↔ u ≤ s (c.src i) c.x ∧ u ≤ s c.r c.x - 1 ∧
    (c.r = c.src j ∨ u ≤ s c.r (c.src j)) := by
  rw [carry, if_pos h, across_le]

end Cut

def diagonal : Matrix := fun _ i => i
def distances : Margin := fun i j => j - i

theorem diagonal_anc (u : Nat) : anc diagonal u = fun i j => i < j := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [anc,ih]
    funext i j
    exact propext ⟨fun e => e.1,fun e => ⟨e,fun _ ik _ => ik⟩⟩

structure Board where
  M : Matrix
  s : Margin
  len : Nat

namespace Board

def diag (n : Nat) : Board := ⟨diagonal,distances,n⟩
def take (B : Board) (n : Nat) : Board := {B with len := n}
noncomputable def copy (B : Board) (c : Cut) (t n : Nat) : Board :=
  ⟨expand B.M c t,c.carry B.s,n⟩

def Top (B : Board) (h t x : Nat) :=
  0 < t ∧ t ≤ h ∧ 0 < B.M t x ∧ ∀ u, t < u → u ≤ h → B.M u x = 0

structure Valid (B : Board) (h m : Nat) : Prop where
  unit : Mountain B.M h B.len
  bound : ∀ i j, i < j → j < B.len → B.s i j ≤ m
  high : ∀ i j, i < j → j < B.len → B.s i j ≤ B.M h j

structure Eligible (B : Board) (h : Nat) (c : Cut) (t : Nat) : Prop where
  last : B.len = c.x+1
  active : B.Top h t c.x
  parent : anc B.M t c.r c.x
  permit : Parent B.M t c.r c.x ∨ 0 < B.s c.r c.x

theorem diag_valid (h m : Nat) : (diag (m+1)).Valid h m := by
  constructor
  · intro u _ _ j _ d dh
    refine ⟨d,?_,rfl⟩
    change anc diagonal u d j
    rw [diagonal_anc]; exact dh
  · intro i j ij hj
    change j < m+1 at hj
    change j-i ≤ m
    omega
  · intro i j _ _
    exact Nat.sub_le j i

variable {B : Board} {c : Cut} {h m n t : Nat}

theorem Valid.take (v : B.Valid h m) (l : n ≤ B.len) : (B.take n).Valid h m :=
  ⟨v.unit.cut l,fun i j ij hj => v.bound i j ij (Nat.lt_of_lt_of_le hj l),
    fun i j ij hj => v.high i j ij (Nat.lt_of_lt_of_le hj l)⟩

theorem Eligible.pivot (e : B.Eligible h c t) : Pivot B.M c t := ⟨e.active.1,e.parent⟩

theorem Eligible.safe (e : B.Eligible h c t) (v : B.Valid h m) :
    t = h ∨ Parent B.M t c.r c.x := by
  rcases e.permit with near|pos
  · exact .inr near
  · have l := v.high c.r c.x c.rx (by rw [e.last]; omega)
    obtain ⟨_,th,_,off⟩ := e.active
    by_cases same : t = h
    · exact .inl same
    · have := off h (by omega) (Nat.le_refl _); omega

theorem Eligible.valid (e : B.Eligible h c t) (v : B.Valid h m) (n : Nat) :
    (B.copy c t n).Valid h m := by
  have a := e.pivot
  have vx : c.x < B.len := by rw [e.last]; omega
  have bound := v.bound c.r c.x c.rx vx
  have hi := v.high c.r c.x c.rx vx
  constructor
  · apply a.preserves (e.safe v)
    rw [←e.last]
    exact v.unit
  · intro i j ij _
    change c.carry B.s i j ≤ m
    by_cases se : c.seam i j
    · have k := (Cut.carry_across (s := B.s) se).mp (Nat.le_refl _)
      exact Nat.le_trans k.1 (v.bound _ _ (c.src_lt i) vx)
    · rw [Cut.carry_inherit _ se]
      exact v.bound _ _ (c.near_lt ij se) (Nat.lt_trans (c.src_lt j) vx)
  · intro i j ij _
    change c.carry B.s i j ≤ expand B.M c t h j
    have ge := expand_ge B.M c t h j
    by_cases se : c.seam i j
    · obtain ⟨_,root,arm⟩ := (Cut.carry_across (s := B.s) se).mp (Nat.le_refl _)
      by_cases equal : c.r = c.src j
      · have jr := Nat.le_trans se.1 (Nat.le_of_lt ij)
        have e1 : 1 ≤ c.block j := Nat.le_trans (Nat.succ_pos _) se.2
        have below := e.active.2.1
        by_cases atTop : t = h
        · subst t
          rw [expand_value _ _ _ _ _ a.pos (Nat.le_refl _)
            (show On (anc B.M h) c.r (c.src j) from .inl equal),←equal]
          have extra := Nat.le_mul_of_pos_left (delta B.M c h h) e1
          simp only [delta,if_true] at *
          omega
        · have := e.active.2.2.2 h (by omega) (Nat.le_refl _); omega
      · have jr := c.src_ge (Nat.le_trans se.1 (Nat.le_of_lt ij))
        exact Nat.le_trans (arm.resolve_left equal)
          (Nat.le_trans (v.high _ _ (by omega) (Nat.lt_trans (c.src_lt j) vx)) ge)
    · rw [Cut.carry_inherit _ se]
      exact Nat.le_trans (v.high _ _ (c.near_lt ij se) (Nat.lt_trans (c.src_lt j) vx)) ge

end Board
end Fold
