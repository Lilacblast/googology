import Sites

namespace Fold
abbrev Marks := Nat → Nat

def image (c p : Cut) (a : Marks) (i : Nat) := p.pos (c.block i) (a (c.src i))

/-- Replacing a logical column by a separated mark and two following
columns commutes with taking a copy. -/
structure Stretch (c p : Cut) (a : Marks) : Prop where
  root : a c.r = p.r
  fits : ∀ i, i < c.x → a i+2 < p.x
  apart : ∀ i j, i < j → j < c.x → a i+3 ≤ a j

namespace Stretch

variable {c p : Cut} {a : Marks} {i j d : Nat} (s : Stretch c p a)
include s

theorem low (ir : i < c.r) : a i+2 < p.r := by
  have := s.apart i c.r ir c.rx
  rw [s.root] at this
  omega

theorem high (ri : c.r ≤ i) (ix : i < c.x) : p.r ≤ a i := by
  rw [← s.root]
  rcases Nat.eq_or_lt_of_le ri with rfl|h
  · exact Nat.le_refl _
  · have := s.apart _ _ h ix
    omega

theorem before (ir : i < c.r) : image c p a i = a i ∧ a i+2 < p.r := by
  have ix := Nat.lt_trans ir c.rx
  rw [image,c.block_zero ix,c.src_id ix,p.pos_identity]
  exact ⟨rfl,s.low ir⟩

theorem site (i : Nat) (hd : d ≤ 2) :
    p.src (image c p a i+d) = a (c.src i)+d ∧
    p.block (image c p a i+d) = c.block i ∧
    (p.r ≤ image c p a i+d ↔ c.r ≤ i) := by
  by_cases ir : i < c.r
  · have ix := Nat.lt_trans ir c.rx
    have low := s.low ir
    have px := p.rx
    rw [(s.before ir).1,c.src_id ix,c.block_zero ix,p.src_id (by omega),p.block_zero (by omega)]
    exact ⟨rfl,rfl,by omega⟩
  have ri := Nat.le_of_not_lt ir
  have high := s.high (c.src_ge ri) (c.src_lt _)
  have fit := s.fits _ (c.src_lt i)
  have eq : image c p a i + d = p.pos (c.block i) (a (c.src i)+d) := by unfold image Cut.pos; omega
  have lo : p.r ≤ a (c.src i)+d := by omega
  have hi : a (c.src i)+d < p.x := by omega
  rw [eq,p.src_pos _ lo hi,p.block_pos _ lo hi]
  exact ⟨rfl,rfl,iff_of_true (p.after_root lo _) ri⟩

theorem proj (i : Nat) : p.src (image c p a i) = a (c.src i) := (s.site i (Nat.zero_le 2)).1
theorem group (i : Nat) : p.block (image c p a i) = c.block i := (s.site i (Nat.zero_le 2)).2.1
theorem side (i : Nat) : p.r ≤ image c p a i ↔ c.r ≤ i := (s.site i (Nat.zero_le 2)).2.2

theorem seam (i j : Nat) : p.seam (image c p a i) (image c p a j) ↔ c.seam i j := by
  rw [Cut.seam,Cut.seam,s.group,s.group,s.side]

theorem aligned (i : Nat) (hd : d ≤ 2) : ¬p.seam (image c p a i) (image c p a i+d) :=
  p.together ((s.group i).trans (s.site i hd).2.1.symm)

theorem sep (ij : i < j) : image c p a i+3 ≤ image c p a j := by
  by_cases se : c.seam i j
  · have lt : p.block (image c p a i+2) < p.block (image c p a j) := by
      rw [(s.site i (Nat.le_refl _)).2.1,s.group]; exact se.2
    exact p.before lt
  · have gap := s.apart _ _ (c.near_lt ij se) (c.src_lt j)
    have monot := Nat.mul_le_mul_right p.width (c.block_mono (Nat.le_of_lt ij))
    unfold image Cut.pos
    omega

theorem mono (ij : i < j) : image c p a i < image c p a j := by
  have := s.sep ij
  omega

theorem available (i : Nat) : a (c.src i)+2 < p.x := s.fits _ (c.src_lt i)

theorem expanded {n : Nat} (long : c.x < n) : p.x < image c p a (n-1)+3 := by
  have rx := c.rx
  have low : c.r ≤ n-1 := by omega
  have h : 0 < c.block (n-1) := by
    by_cases z : c.block (n-1) = 0
    · have x := (c.block_bounds low).2
      rw [z,c.startNext,c.start0,Cut.width] at x
      omega
    · omega
  have le := s.high (c.src_ge low) (c.src_lt _)
  have ge := Nat.le_mul_of_pos_left p.width h
  unfold image Cut.pos
  unfold Cut.width at *
  omega

end Stretch
end Fold
