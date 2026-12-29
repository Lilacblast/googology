import Band

namespace Fold

open Board Node Relation

variable {h k n : Nat} {x y z : Node} {A B D : Board}

theorem rawFork {r : Rule} (a : Raw r h A B) (d : Raw r h D B)
    (le : A.len ≤ D.len) : showBoard h A = showBoard h (D.take A.len) := by
  cases a with
  | @crop B i l =>
    cases d with
    | @crop B j e =>
      have := Nat.add_right_cancel (l.symm.trans e)
      subst j; rfl
    | @pos B c t f n nz =>
      have eq := Nat.add_right_cancel (l.symm.trans f.last)
      subst i
      unfold showBoard
      refine congrArg (Surface.mk c.x) ?_
      funext i u
      by_cases lt : i < c.x
      · simp only [Board.take,Board.copy,expand_stays _ _ _ _ _ lt]
      · simp [Board.take,lt]
  | @pos B c t f n nz =>
    cases d with
    | crop last =>
      have l := f.last
      have extra := Nat.mul_pos nz c.posWidth
      simp only [Board.take,Board.copy] at le
      omega
    | @pos B p u g m mz =>
      obtain ⟨e,r⟩ := f.unique g
      subst p; subst u; rfl

theorem ordinaryTrim (h : Nat) (le : n ≤ B.len) :
    Reach Ordinary (word h (B.take n)) (word h B) := by
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · rw [eq]; exact .inr rfl
  · left
    have path := raw_take .ordinary h lt
    generalize B.take n = D at path ⊢
    clear lt le
    induction path with
    | single e => exact .single (.run e)
    | tail _ e ih => exact .tail ih (.run e)

theorem foldedTrim {h : Nat} (pos : 0 < h) (l : 2 ≤ n) (le : n ≤ B.len) :
    Reach Folding (word h (B.take n)) (word h B) := by
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · rw [eq]; exact .inr rfl
  · exact .inl (foldingTrim pos lt l)

theorem zeroTrim (le : h ≤ k) :
    Reach Folding (word 0 (Board.diag h)) (word 0 (Board.diag k)) := by
  induction le with
  | refl => exact .inr rfl
  | step _ ih => exact ih.trans (.one (.zero rfl))

theorem foldDiagTrim (h : Nat) (pos : 0 < n) (le : n ≤ k) :
    Reach Folding (word h (Board.diag (n+1))) (word h (Board.diag (k+1))) := by
  cases h with
  | zero => exact zeroTrim (by omega)
  | succ h =>
    exact foldedTrim (B := Board.diag (k+1)) (n := n+1)
      (by omega) (by omega) (show n+1 ≤ k+1 by omega)

theorem foldDiagOne (h k : Nat) (pos : 0 < k) :
    Reach Folding (word 0 (Board.diag 1)) (word h (Board.diag (k+1))) := by
  cases h with
  | zero => exact zeroTrim (by omega)
  | succ h =>
    have first : Folding (word 0 (Board.diag 1)) (seed (h+1)) := .one rfl
    exact (Reach.one first).trans (foldDiagTrim _ (n := 1) (by decide) pos)

theorem foldSeedTrim (le : h ≤ k) : Reach Folding (seed h) (seed k) := by
  induction le with
  | refl => exact .inr rfl
  | step _ ih => exact ih.trans (.one (.diag rfl 1 (by decide)))

def Projects (R : Node → Node → Prop) (x y : Node) :=
  ∃ u, Reach R u y ∧ view u = view x

theorem Projects.of_reach {R : Node → Node → Prop} (e : Reach R x y) : Projects R x y :=
  ⟨_,e,rfl⟩

theorem ordinaryFork (a : Raw .ordinary h A B) (b : Raw .ordinary h D B) (l : A.len ≤ D.len) :
    Projects Ordinary (word h A) (word h D) :=
  ⟨_,ordinaryTrim h l, congrArg some (rawFork a b l).symm⟩

theorem foldFork (pos : 0 < h) (more : 2 < B.len) (a : Raw .fold h A B) (b : Raw .fold h D B)
    (l : A.len ≤ D.len) : Projects Folding (word h A) (word h D) := by
  have len : 2 ≤ A.len := by
    cases a with
    | crop eq => simp only [Board.take]; omega
    | @pos B c t f n _ =>
      have := f.last
      simp only [Board.copy]; omega
  exact ⟨_,foldedTrim pos len l,congrArg some (rawFork a b l).symm⟩

theorem foldedNested (a : Folding x z) (b : Folding y z) :
    Projects Folding x y ∨ Projects Folding y x := by
  cases a with
  | start h p =>
    cases b with
    | start k q =>
      rcases Nat.le_total h k with l|l
      · exact .inl (.of_reach (foldSeedTrim l))
      · exact .inr (.of_reach (foldSeedTrim l))
  | @run h A B p m e =>
    cases b with
    | @run h D B _ _ g =>
      rcases Nat.le_total A.len D.len with l|l
      · exact .inl (foldFork p m e g l)
      · exact .inr (foldFork p m g e l)
    | one t => omega
    | diag t _ _ => omega
    | zero _ => omega
  | diag t i ip =>
    cases b with
    | run _ m _ => omega
    | diag _ j jp =>
      rcases Nat.le_total i j with l|l
      · exact .inl (.of_reach (foldDiagTrim _ ip l))
      · exact .inr (.of_reach (foldDiagTrim _ jp l))
    | one _ => exact .inr (.of_reach (foldDiagOne _ _ ip))
  | one t =>
    cases b with
    | run _ m _ => omega
    | diag _ j jp => exact .inl (.of_reach (foldDiagOne _ _ jp))
    | one _ => exact .inl (.of_reach (.refl _ _))
  | zero last =>
    cases b with
    | run p _ _ => omega
    | zero prev =>
      rw [Nat.add_right_cancel (last.symm.trans prev)]
      exact .inl (.of_reach (.refl _ _))

end Fold
