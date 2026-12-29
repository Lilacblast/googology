import Graph

namespace Fold.Cut

variable (c : Cut)

theorem block_zero {i : Nat} (hi : i < c.x) : c.block i = 0 := by
  have := c.rx
  exact Nat.div_eq_of_lt (by unfold width; omega)

theorem pos_identity (i : Nat) : c.pos 0 i = i := by simp [pos]

theorem pos_bound (i : Nat) : c.src i ≤ i := by
  by_cases h : c.r ≤ i
  · have e := c.pos_decomp h
    unfold pos at e
    omega
  · rw [c.src_id (Nat.lt_trans (Nat.lt_of_not_le h) c.rx)]
    exact Nat.le_refl _

theorem at_origin (i : Nat) : c.pos (c.block i) (c.src i) = i := by
  by_cases h : c.r ≤ i
  · exact c.pos_decomp h
  · have l := Nat.lt_trans (Nat.lt_of_not_le h) c.rx
    rw [c.block_zero l, c.src_id l, c.pos_identity]

theorem block_mono {i j : Nat} (h : i ≤ j) : c.block i ≤ c.block j :=
  Nat.div_le_div_right (Nat.sub_le_sub_right h c.r)

theorem same_le {i j : Nat} (eq : c.block i = c.block j) :
    i ≤ j ↔ c.src i ≤ c.src j := by
  have h := c.at_origin i
  have k := c.at_origin j
  rw [eq] at h
  unfold pos at h k
  omega

theorem same_lt {i j : Nat} (eq : c.block i = c.block j) :
    i < j ↔ c.src i < c.src j := by
  have h := c.at_origin i
  have k := c.at_origin j
  rw [eq] at h
  unfold pos at h k
  omega

theorem before {i j : Nat} (less : c.block i < c.block j) : i < j := by
  by_cases h : i < j
  · exact h
  · have := c.block_mono (Nat.le_of_not_lt h)
    omega

theorem after_root {i : Nat} (hi : c.r ≤ i) (n : Nat) : c.r ≤ c.pos n i :=
  Nat.le_trans hi (Nat.le_add_right _ _)

theorem start_block (m : Nat) : c.block (c.start m) = m :=
  c.block_pos m (Nat.le_refl _) c.rx

theorem start_src (m : Nat) : c.src (c.start m) = c.r :=
  c.src_pos m (Nat.le_refl _) c.rx

theorem oldNo {i j : Nat} (hj : j < c.x) : ¬c.seam i j := by
  simp [seam,c.block_zero hj]

theorem oldNoLeft {i j : Nat} (hi : i < c.r) : ¬c.seam i j :=
  fun h => (Nat.not_le.mpr hi) h.1

theorem together {i j : Nat} (h : c.block i = c.block j) : ¬c.seam i j :=
  fun k => (Nat.ne_of_lt k.2) h

theorem distinct {i j : Nat} (h : c.r ≤ i) (le : i ≤ j)
    (no : ¬c.seam i j) : c.block i = c.block j := by
  have m := c.block_mono le
  by_cases e : c.block i = c.block j
  · exact e
  · exact (no ⟨h,by omega⟩).elim

theorem within {i j k : Nat} (eq : c.block i = c.block j) (ik : i ≤ k) (kj : k ≤ j) :
    c.block k = c.block j := by
  have := c.block_mono ik
  have := c.block_mono kj
  omega

theorem near_lt {i j : Nat} (lt : i < j) (no : ¬c.seam i j) : c.src i < c.src j := by
  by_cases rj : c.r ≤ j
  · by_cases ri : c.r ≤ i
    · exact (c.same_lt (c.distinct ri (Nat.le_of_lt lt) no)).mp lt
    · exact Nat.lt_of_le_of_lt (c.pos_bound i)
        (Nat.lt_of_lt_of_le (Nat.lt_of_not_le ri) (c.src_ge rj))
  · have jx := Nat.lt_trans (Nat.lt_of_not_le rj) c.rx
    rw [c.src_id jx, c.src_id (Nat.lt_trans lt jx)]
    exact lt

/-- Reinsert a source position at the end of the requested block, except
that the prefix is shared by all copies. -/
def atBlock (n i : Nat) : Nat := if i < c.r then i else c.pos n i

theorem src_at {i : Nat} (n : Nat) (ix : i < c.x) :
    c.src (c.atBlock n i) = i := by
  unfold atBlock
  split
  · exact c.src_id ix
  · next h => exact c.src_pos n (Nat.le_of_not_lt h) ix

theorem at_self (i : Nat) : c.atBlock (c.block i) (c.src i) = i := by
  unfold atBlock
  split
  · next h =>
    by_cases hi : i < c.r
    · exact c.src_id (Nat.lt_trans hi c.rx)
    · exact ((Nat.not_le.mpr h) (c.src_ge (Nat.le_of_not_lt hi))).elim
  · exact c.at_origin i

theorem at_old {i : Nat} (hi : i < c.r) (n : Nat) : c.atBlock n i = i :=
  if_pos hi

theorem at_new {i : Nat} (hi : c.r ≤ i) (n : Nat) : c.atBlock n i = c.pos n i :=
  if_neg (Nat.not_lt.mpr hi)

theorem at_hi {i : Nat} (hi : c.r ≤ i) (n : Nat) : c.r ≤ c.atBlock n i := by
  rw [c.at_new hi n]; exact c.after_root hi n

theorem at_pre {i : Nat} (ix : i < c.x) (n : Nat) : ¬c.seam (c.atBlock n i) (c.start n) := by
  by_cases hi : i < c.r
  · rw [c.at_old hi]
    exact c.oldNoLeft hi
  · have lo := Nat.le_of_not_lt hi
    rw [c.at_new lo]
    exact c.together ((c.block_pos n lo ix).trans (c.start_block n).symm)

theorem at_same {i j : Nat} (ix : i < c.x) :
    ¬c.seam (c.atBlock (c.block j) i) j := by
  by_cases hi : i < c.r
  · rw [c.at_old hi]; exact c.oldNoLeft hi
  · have h := Nat.le_of_not_lt hi
    rw [c.at_new h]; exact c.together (c.block_pos _ h ix)

theorem at_mono (n : Nat) {i j : Nat} (lt : i < j) : c.atBlock n i < c.atBlock n j := by
  unfold atBlock pos
  split <;> split <;> omega

theorem at_le (n : Nat) {i j : Nat} (lt : i ≤ j) : c.atBlock n i ≤ c.atBlock n j := by
  rcases Nat.eq_or_lt_of_le lt with e|k
  · rw [e]; exact Nat.le_refl _
  · exact Nat.le_of_lt (c.at_mono n k)

theorem at_near {i j : Nat} (le : i ≤ j) (no : ¬c.seam i j) :
    c.atBlock (c.block j) (c.src i) = i := by
  by_cases ri : c.r ≤ i
  · rw [← c.distinct ri le no, c.at_self]
  · have h := Nat.lt_of_not_le ri
    rw [c.src_id (Nat.lt_trans h c.rx), c.at_old h]

theorem at_lt {i j : Nat} (lt : i < c.src j) : c.atBlock (c.block j) i < j := by
  have := c.at_mono (c.block j) lt
  rwa [c.at_self] at this

theorem at_le_end {i j : Nat} (lt : i ≤ c.src j) : c.atBlock (c.block j) i ≤ j := by
  have := c.at_le (c.block j) lt
  rwa [c.at_self] at this

end Fold.Cut
