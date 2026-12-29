import Choice

namespace Fold.Board

/-- In the lower bound, all rows below h store the column number. -/
structure Spine (B : Board) (h : Nat) : Prop where
  pos : 0 < h
  lower : ∀ u, 0 < u → u < h → ∀ i, B.M u i = i

structure Mark (B : Board) (h i : Nat) : Prop where
  fresh : ¬Flat B.M h i
  one : B.M h (i+1) = B.M h i + 1
  two : B.M h (i+2) = B.M h i + 2
  reserve : 0 < B.s i (i+2)

variable {B : Board} {h i j n : Nat} {c : Cut}

namespace Spine
variable (L : B.Spine h)
include L

theorem order {u : Nat} (lt : u < h) : anc B.M u = fun i j => i < j := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [anc,ih (by omega),funext (L.lower (u+1) (by omega) lt)]
    funext a b
    exact propext ⟨fun e => e.1,fun e => ⟨e,fun k ak _ => ak⟩⟩

theorem ancestors : anc B.M h i j ↔
    i < j ∧ ∀ k, i < k → k ≤ j → B.M h i < B.M h k := by
  have ph := L.pos
  cases h with
  | zero => contradiction
  | succ h =>
    rw [anc,L.order (Nat.lt_succ_self h)]
    exact ⟨fun e => ⟨e.1,fun k ik le => e.2 k ik (Nat.eq_or_lt_of_le le)⟩,
      fun e => ⟨e.1,fun k ik on' => e.2 k ik (orderForest.le on')⟩⟩

theorem flat : Flat B.M h j ↔ ∃ i, j = i+1 ∧ B.M h i = B.M h j := by
  have pos := L.pos
  unfold Flat LowerParent
  rw [L.order (by omega)]
  constructor
  · rintro ⟨a,⟨aj,g⟩,eq⟩
    have := g (j-1) (by omega)
    exact ⟨a,by omega,eq⟩
  · rintro ⟨a,rfl,eq⟩
    exact ⟨a,⟨Nat.lt_succ_self _,fun _ l => Nat.le_of_lt_succ l⟩,eq⟩

theorem fresh : ¬Flat B.M h j ↔ (∀ i, j = i+1 → B.M h i ≠ B.M h j) := by
  rw [L.flat]
  simp

theorem live (root : anc B.M h c.r c.x) {i : Nat} (ri : c.r ≤ i) (ix : i < c.x) :
    On (anc B.M h) c.r i := by
  rcases Nat.eq_or_lt_of_le ri with rfl|lt
  · exact .inl rfl
  refine .inr (L.ancestors.mpr ⟨lt,?_⟩)
  exact fun k rk ki => (L.ancestors.mp root).2 _ rk (by omega)

theorem top (m : 0 < B.M h i) : B.Top h h i :=
  ⟨L.pos, Nat.le_refl _, m, fun _ a b => (Nat.not_le_of_lt a b).elim⟩

theorem preserved (c : Cut) (n : Nat) : (B.copy c h n).Spine h := by
  refine ⟨L.pos,?_⟩
  intro u pos lt i
  change expand B.M c h u i = i
  by_cases r : i < c.r
  · rw [expand_stays _ _ _ _ _ (Nat.lt_trans r c.rx), L.lower u pos lt]
  have ri := Nat.le_of_not_lt r
  have a : On (anc B.M u) c.r (c.src i) := by rw [L.order lt]; exact Nat.eq_or_lt_of_le (c.src_ge ri)
  rw [expand_value _ _ _ _ _ pos (Nat.le_of_lt lt) a,delta,if_neg (Nat.ne_of_lt lt)]
  simp only [L.lower u pos lt,Nat.sub_zero]
  exact c.at_origin i

theorem moved (root : anc B.M h c.r c.x) (n : Nat) {i : Nat} (ri : c.r ≤ i) (ix : i < c.x) :
    expand B.M c h h (c.pos n i) = B.M h i + n * delta B.M c h h := by
  have a : On (anc B.M h) c.r (c.src (c.pos n i)) := by
    rw [c.src_pos _ ri ix]; exact L.live root ri ix
  rw [expand_value _ _ _ _ _ L.pos (Nat.le_refl _) a,c.src_pos _ ri ix,c.block_pos _ ri ix]

theorem attached (m : B.Mark h i) : anc B.M h i (i+2) ∧ anc B.M h (i+1) (i+2) := by
  have one := m.one
  have two := m.two
  constructor
  · apply L.ancestors.mpr
    refine ⟨by omega,?_⟩
    intro k ik kj
    have : k = i+1 ∨ k = i+2 := by omega
    rcases this with rfl|rfl <;> omega
  · apply L.ancestors.mpr
    refine ⟨by omega,?_⟩
    intro k ik kj
    have he : k = i+2 := by omega
    rw [he]
    omega

theorem firstReady (m : B.Mark h i) : B.Ready h i (i+2) := by
  obtain ⟨root,parent⟩ := L.attached m
  refine ⟨⟨root,i+1,⟨parent,?_,?_⟩,?_⟩,m.reserve⟩
  · apply L.fresh.mpr
    intro j e
    rw [← Nat.add_right_cancel e,m.one]
    omega
  · intro k a ik
    have := (forest _ _).lt a
    omega
  · rw [m.one,m.two]
    omega

theorem firstFire (m : B.Mark h i) (last : B.len = i+3) :
    B.Fire .fold h ⟨i,i+2,by omega⟩ h := by
  refine ⟨last,L.top ?_,.inl (L.firstReady m)⟩
  change 0 < B.M h (i+2)
  rw [m.two]
  omega

end Spine

def ladderCut (i : Nat) : Cut := ⟨i,i+2,by omega⟩
noncomputable def ladder (B : Board) (h i k : Nat) : Board :=
  B.copy (ladderCut i) h (i+2*k+1)

theorem ladder_step (L : B.Spine h) (m : B.Mark h i) (last : B.len = i+3)
    (k : Nat) (big : 3 ≤ k) :
    Hop .fold h (B.ladder h i k) B :=
  .pos (L.firstFire m last) (show i+2 < i+2*k+1 by omega)

end Fold.Board
