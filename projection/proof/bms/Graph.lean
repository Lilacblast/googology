import Closure
import OmegaNat

/-! Finite positive diagrams under copying with a strict loss at a seam. -/
namespace Fold

abbrev Arc := Nat → Nat → Nat → Prop

/-- A point is given by its position, a colour is a natural number.
Colour, left endpoint, right endpoint come in that order. -/
structure Graph where
  len : Nat
  arc : Arc

structure Cut where
  r : Nat
  x : Nat
  rx : r < x

namespace Cut
variable (c : Cut)
def width := c.x - c.r
def start (n : Nat) := c.r + n * c.width
def pos (n i : Nat) := i + n * c.width
def block (i : Nat) := (i - c.r) / c.width
def src (i : Nat) := if i < c.r then i else c.r + (i - c.r) % c.width
def seam (i j : Nat) : Prop := c.r ≤ i ∧ c.block i < c.block j
instance (i j : Nat) : Decidable (c.seam i j) := by unfold seam; infer_instance

theorem posWidth : 0 < c.width := Nat.sub_pos_of_lt c.rx
theorem start0 : c.start 0 = c.r := by simp [start]
theorem startNext (m : Nat) : c.start (m+1) = c.start m + c.width := by
  simp [start, Nat.succ_mul, Nat.add_assoc]
theorem posStart (m : Nat) : c.pos m c.r = c.start m := rfl
theorem startLarge (m : Nat) : m ≤ c.start m := by
  have := Nat.le_mul_of_pos_right m c.posWidth
  unfold start
  omega
theorem leStart (m : Nat) : c.r ≤ c.start m := Nat.le_add_right _ _
theorem pos_lt {i : Nat} (hi : i < c.x) (n : Nat) : c.pos n i < c.start (n+1) := by
  rw [startNext]
  unfold pos start width
  omega
theorem src_lt (i : Nat) : c.src i < c.x := by
  have := Nat.mod_lt (i-c.r) c.posWidth
  have hr := c.rx
  unfold src width at *
  split <;> omega
theorem src_ge {i : Nat} (hi : c.r ≤ i) : c.r ≤ c.src i := by
  unfold src
  rw [if_neg (Nat.not_lt.mpr hi)]
  omega
theorem src_id {i : Nat} (hi : i < c.x) : c.src i = i := by
  unfold src
  split
  · rfl
  · rw [Nat.mod_eq_of_lt (show i-c.r < c.width by unfold width; omega)]
    omega
theorem pos_decomp {i : Nat} (hi : c.r ≤ i) : c.pos (c.block i) (c.src i) = i := by
  unfold pos block src
  rw [if_neg (Nat.not_lt.mpr hi), Nat.mul_comm ((i-c.r) / c.width)]
  have := Nat.mod_add_div (i-c.r) c.width
  omega
theorem src_pos (m : Nat) {i : Nat} (lo : c.r ≤ i) (hi : i < c.x) :
    c.src (c.pos m i) = i := by
  have e : c.r ≤ c.pos m i := by unfold pos; omega
  unfold src
  rw [if_neg (Nat.not_lt.mpr e)]
  unfold pos
  rw [show i+m*c.width-c.r = i-c.r + m*c.width by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (show i-c.r < c.width by unfold width; omega)]
  omega
theorem block_pos (m : Nat) {i : Nat} (lo : c.r ≤ i) (hi : i < c.x) :
    c.block (c.pos m i) = m := by
  unfold block pos
  rw [show i+m*c.width-c.r = i-c.r + m*c.width by omega, Nat.add_mul_div_right _ _ c.posWidth,
      Nat.div_eq_of_lt (show i-c.r < c.width by unfold width; omega), Nat.zero_add]
theorem block_bounds {i : Nat} (lo : c.r ≤ i) :
    c.start (c.block i) ≤ i ∧ i < c.start (c.block i+1) := by
  have he := c.pos_decomp lo
  have h₁ := c.src_ge lo
  have h₂ := c.pos_lt (c.src_lt i) (c.block i)
  rw [he] at h₂
  unfold pos at he
  exact ⟨by unfold start; omega, h₂⟩
theorem start_mono {m n : Nat} (le : m ≤ n) : c.start m ≤ c.start n :=
  Nat.add_le_add_left (Nat.mul_le_mul_right c.width le) c.r
theorem block_before {i m : Nat} (lo : c.r ≤ i) (hi : i < c.start m) :
    c.block i < m := by
  have h := (c.block_bounds lo).1
  by_cases e : m ≤ c.block i
  · have := c.start_mono e
    omega
  · omega
theorem block_here {i m : Nat} (lo : c.start m ≤ i) (hi : i < c.start (m+1)) :
    c.block i = m := by
  have l := Nat.le_trans (c.leStart m) lo
  have h := c.block_before l hi
  by_cases e : c.block i < m
  · exact False.elim ((Nat.not_le_of_lt (c.block_bounds l).2) (Nat.le_trans (c.start_mono e) lo))
  · omega

/-- The requirements from a left point to an arbitrary later block. -/
def through (A : Arc) (q z i v : Nat) : Prop :=
  if i < c.r then A z i v
  else z < q ∧ A z (c.src i) c.x ∧ (c.r = v ∨ A z c.r v)

def copied (A : Arc) (q : Nat) : Arc := fun z i j =>
  if c.seam i j then c.through A q z i (c.src j)
  else A z (c.src i) (c.src j)

theorem earlier {i j m : Nat} (hi : i < c.start m)
    (lo : c.start m ≤ j) (hj : j < c.start (m+1)) (A : Arc) (q z : Nat) :
    c.copied A q z i j ↔ c.through A q z i (c.src j) := by
  by_cases h : i < c.r
  · have e : ¬c.seam i j := fun s => (Nat.not_le.mpr h) s.1
    simp [copied,e,through,h,c.src_id (Nat.lt_trans h c.rx)]
  · have e : c.seam i j := ⟨Nat.le_of_not_lt h, by
      rw [c.block_here lo hj]
      exact c.block_before (Nat.le_of_not_lt h) hi⟩
    simp [copied,e]

end Cut

structure Copy (K : Nat) (B A : Graph) where
  c : Cut
  q : Nat
  below : q < K
  last : A.len = c.x+1
  pivot : A.arc q c.r c.x
  trace : ∀ z, z < K → ∀ i j, i < j → j < B.len → B.arc z i j → c.copied A.arc q z i j

def Step (K : Nat) (B A : Graph) : Prop :=
  (B.len < A.len ∧ ∀ z, z < K → ∀ i j, i < j → j < B.len → B.arc z i j → A.arc z i j) ∨
  Nonempty (Copy K B A)

/-- Only positive facts are used to insert a block. The same interface
works for semantic ordinal labels and for finite lists of proof lines. -/
structure Canvas where
  L : Type
  lt : L → L → Prop
  edge : Nat → Nat → L → L → Prop
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  edge_trans : ∀ {K z a b c}, edge K z a b → edge K z b c → edge K z a c
  insert : ∀ {K q l n : Nat} {a b : L} {f : Nat → L}, l ≤ n → edge K q a b →
    (∀ i, i < n → lt (f i) b) →
    (∀ i, i < l → lt (f i) a) →
    (∀ i, l ≤ i → i < n → lt a (f i) ∨ a = f i) →
    ∃ g : Nat → L, (∀ i, i < n → lt (g i) a) ∧
      (∀ i, i < l → g i = f i) ∧
      (∀ i j, i < j → j < n → lt (f i) (f j) → lt (g i) (g j)) ∧
      (∀ z, z < K → ∀ i j, i < j → j < n → edge K z (f i) (f j) → edge K z (g i) (g j)) ∧
      (∀ z, z < q → ∀ i, l ≤ i → i < n → edge K z (f i) b → edge K z (g i) a)

namespace Canvas
variable (O : Canvas)

def Placed (K : Nat) (d : Nat) (A : Arc) (f : Nat → O.L) : Prop :=
  (∀ i j, i < j → j < d → O.lt (f i) (f j)) ∧
  (∀ z, z < K → ∀ i j, i < j → j < d → A z i j → O.edge K z (f i) (f j))

def Represents (K : Nat) (G : Graph) (b : O.L) : Prop :=
  ∃ f, O.Placed K G.len G.arc f ∧ ∀ i, i < G.len → O.lt (f i) b

end Canvas
end Fold
