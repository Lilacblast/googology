import BoardSteps

namespace Projection.Binding.Boards
open Fold

variable {B D : Board} {n : Nat} {a b : Code}

/-- An ordinary step with its actual index, including the crop at zero. -/
inductive AtIndex (B : Board) : Nat → Board → Prop
  | crop {x : Nat} (last : B.len = x+1) : AtIndex B 0 (B.take x)
  | pos {c : Cut} {t : Nat} (fire : B.Fire .ordinary 4 c t) (n : Nat) (nz : 0 < n) :
      AtIndex B n (B.copy c t (c.x+n*c.width))

theorem AtIndex.some (r : Board.Raw .ordinary 4 D B) : ∃ n, AtIndex B n D := by
  cases r with
  | crop l => exact ⟨_,.crop l⟩
  | pos f n p => exact ⟨_,.pos f n p⟩

theorem Copied.back (h : Copied B n false a) (r : AtIndex B n D) : Filled D a := by
  obtain ⟨c,t,f,u,l⟩ := h
  simp only [Bool.false_eq_true,if_false,Nat.add_zero] at l
  cases r with
  | @crop x last =>
    have e := f.last
    rw [Nat.zero_mul,Nat.add_zero] at l
    refine ⟨show x = a.length by omega,?_⟩
    exact u.copy (k := 0) (fun i _ lt j _ _ => (expand_stays _ _ _ _ _ (by omega)).symm)
  | pos q n _ =>
    obtain ⟨rfl,rfl⟩ := f.unique q
    exact ⟨l.symm,u⟩

theorem reflect_step {t z : Expression} (e : Expansion .normal n t z a)
    (v : B.Valid 4 1) (h : Filled B (matrix t)) (r : AtIndex B n D) : Filled D a := by
  cases e with
  | zero =>
    have l : B.len = 0 := h.1
    cases r with
    | crop e => omega
    | pos f _ _ => have := f.last;omega
  | successor t =>
    rw [matrix,Expression.write_append] at h
    obtain ⟨len,u⟩ := h
    simp only [Expression.write,Slot.rows,List.nil_append,List.length_append,List.length_cons,
      List.length_nil,start,Point.family] at len u
    rw [append,Nat.zero_add] at u
    obtain ⟨a,t₁,t₂,t₃,t₄,_⟩ := And.intro u.1 (cons.mp u.2)
    cases r with
    | @crop x e => exact ⟨show x = _ by omega,a⟩
    | @pos c j f n _ =>
      have eq := f.last
      have p := f.active
      have g := Nat.add_right_cancel (eq.symm.trans len)
      rw [g] at p
      obtain ⟨lo,hi,active,_⟩ := p
      rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl <;> omega
  | parallel p x l j extra idx =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (n,false) = (j,extra) from idx)
    exact (side_step h _ _).back r
  | nested _ _ j extra _ idx _ sel _ good _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (n,false) = (j,extra) from idx)
    exact (nested_step good sel v h _ _).back r

theorem reflected (g : Numeric a) (h : Filled B a) (v : B.Valid 4 1)
    (r : AtIndex B n D) : ∃ b, Numeric b ∧ Filled D b := by
  obtain ⟨t,m,rfl⟩ := g.read
  obtain ⟨u,b,e,_,_⟩ := expand m.read.1 .normal n
  refine ⟨b,?_,reflect_step e v h r⟩
  rw [←e.computes.2]
  exact .step m.read.1 m.read.2 _ _

def represented (x : Node) := ∃ B : Board, x = .word 4 B ∧ B.Valid 4 1 ∧
  ∃ a, Numeric a ∧ Filled B a

theorem represented.next {x y : Node} (p : represented y) (s : Ordinary x y) :
    represented x := by
  obtain ⟨B,rfl,v,a,g,h⟩ := p
  cases s with
  | run r =>
    obtain ⟨_,q⟩ := AtIndex.some r
    exact ⟨_,rfl,r.hop.valid v,reflected g h v q⟩

theorem represented.first {x : Node} (p : Ordinary x (seed 4)) : represented x := by
  have valid := Board.diag_valid 4 1
  cases p with
  | run r =>
    refine ⟨_,rfl,r.hop.valid valid,?_⟩
    cases r with
    | @crop _ w l =>
      change 2 = w+1 at l
      have e : w = 1 := by omega
      subst w
      exact ⟨_,.first .normal 0,rfl,by simp [topIndex,diagonalRows,Board.take,Board.diag,Fold.diagonal]⟩
    | pos f n _ =>
      obtain ⟨rfl,rfl⟩ := f.unique ((bandDiag 4 1 Nat.zero_lt_one).fire rfl .ordinary)
      rw [show seedCut.x+n*seedCut.width = n+1 by simp [seedCut,Cut.width,Nat.add_comm]]
      exact ⟨_,.first .normal n,seed_rows n⟩

def ceiling : OrdinaryTerms := Fold.visible view (.one (.start 4 (by decide)))

theorem from_below {x : OrdinaryTerms} (l : ordLt x ceiling) :
    ∃ B : Board, x.val = some (showBoard 4 B) ∧ ∃ a, Numeric a ∧ Filled B a := by
  obtain ⟨a,path,e⟩ := ordinaryPresentation.between
    (Reach.one (Ordinary.start 4 (by decide))) (e := x) l
  obtain ⟨t,g,p⟩ := Reach.split path
  have next {b y : Node} (h : Reach Ordinary b y) : represented y → represented b := by
    rcases h with h|rfl
    · induction h with
      | single e => exact fun q => q.next e
      | tail _ f ih => exact fun q => ih (q.next f)
    · exact id
  obtain ⟨B,rfl,_,u⟩ := next p (represented.first g)
  exact ⟨B,e.symm,u⟩

theorem Reads.agree {M N : Matrix} {i j : Nat} (m : Reads M i a) (n : Reads N i a)
    (lo : i ≤ j) (hi : j < i+a.length) (k : Nat) (p : 0 < k) (q : k ≤ 4) :
    M k j = N k j := by
  induction a generalizing i with
  | nil => simp at hi;omega
  | cons x a ih =>
    rcases Nat.eq_or_lt_of_le lo with rfl|g
    · have l := m.1.trans n.1.symm
      simp only [column,List.cons.injEq,Nat.add_right_cancel_iff,and_true] at l
      rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl
      · exact l.1
      · exact l.2.1
      · exact l.2.2
      · exact m.2.1.trans n.2.1.symm
    · exact ih m.2.2 n.2.2 g (by simp only [List.length_cons] at hi;omega)

theorem surface_eq (p : Filled B a) (q : Filled D a) : showBoard 4 B = showBoard 4 D := by
  unfold showBoard
  rw [p.1,q.1]
  refine congrArg (Surface.mk _) ?_
  funext i k
  split
  · rename_i g
    exact p.2.agree q.2 (Nat.zero_le _) (by omega) k g.2.1 g.2.2
  · rfl

theorem board_bound (v : B.Valid 4 1) (j : Nat) (l : j < B.len) {u : Nat}
    (p : 0 < u) (q : u ≤ 4) : B.M u j ≤ j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases z : B.M u j = 0
    · omega
    obtain ⟨k,e⟩ := parentExists v.unit p q l (Nat.pos_of_ne_zero z)
    have lt := (forest _ _).lt e.1
    have := ih k lt (by omega)
    rw [e.2]
    omega

theorem below_seed (p : Covered a) : ordLt (term p) ceiling := by
  let B := p.choose
  obtain ⟨_,v,le,r⟩ := p.choose_spec
  change B.Valid 4 1 at v
  change B.len = a.length at le
  change Reads B.M 0 a at r
  change Lex (showBoard 4 B) (showBoard 4 (Board.diag 2))
  by_cases z : B.len = 0
  · exact ⟨0,by decide,by intros;omega,.inl z.symm⟩
  have prev (j : Nat) (l : j < 1) :
      (showBoard 4 B).cell j = (showBoard 4 (Board.diag 2)).cell j := by
    funext k
    simp only [showBoard,Board.diag,Fold.diagonal,show j < B.len by omega,show j < 2 by omega,true_and]
    split
    · rename_i h
      have := board_bound v j (by omega) h.1 h.2
      omega
    · rfl
  refine ⟨1,by decide,prev,?_⟩
  by_cases e : B.len = 1
  · exact .inl e.symm
  have l : 1 < B.len := by omega
  have h (k : Nat) (a : 0 < k) (b : k ≤ 4) : (showBoard 4 B).cell 1 k ≤ 1 := by
    simpa [showBoard,l,a,b] using board_bound v 1 l a b
  have h₀ : B.M 4 1 = 0 := by
    cases a with
    | nil => simp at le; omega
    | cons u a =>
      cases a with
      | nil => simp at le;omega
      | cons y a => exact r.2.2.2.1
  have g : (showBoard 4 B).cell 1 4 = 0 := by simp [showBoard,l,h₀]
  refine .inr ⟨l,?_⟩
  let x := (showBoard 4 B).cell 1
  have low (k : Nat) (p : 0 < k) (q : k ≤ 4) (r : x k < 1) (t : ∀ j, 0 < j → j < k → x j = 1) :
      Low x ((showBoard 4 (Board.diag 2)).cell 1) := by
    refine ⟨k,p,?_,fun j a b => ?_⟩
    · simpa [showBoard,Board.diag,Fold.diagonal,p,q] using r
    · simpa [showBoard,Board.diag,Fold.diagonal,a,show j ≤ 4 by omega] using t j a b
  rcases Nat.lt_or_eq_of_le (h 1 (by decide) (by decide)) with u|u
  · exact low 1 (by decide) (by decide) u (by intros;omega)
  rcases Nat.lt_or_eq_of_le (h 2 (by decide) (by decide)) with y|y
  · exact low 2 (by decide) (by decide) y (by intro j a b;rw [show j=1 by omega];exact u)
  rcases Nat.lt_or_eq_of_le (h 3 (by decide) (by decide)) with z|z
  · exact low 3 (by decide) (by decide) z (by
      intro j a b
      rcases (show j=1 ∨ j=2 by omega) with rfl|rfl <;> assumption)
  exact low 4 (by decide) (by decide) (by unfold x;omega) (by
    intro j a b
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl <;> assumption)

noncomputable def original (x : Matrices none) : OrdinaryTerms := term (embed x.property.1)

theorem original_range (x : OrdinaryTerms) :
    ordLt x ceiling ↔ ∃ a, original a = x := by
  constructor
  · intro l
    obtain ⟨B,e,a,g,r⟩ := from_below l
    let b : Matrices none := ⟨a,g,by intro t u;cases u⟩
    have p := embed g
    refine ⟨b,Subtype.ext ?_⟩
    rw [e]
    exact congrArg some (surface_eq (B := p.choose) p.choose_spec.2.2 r)
  · rintro ⟨a,rfl⟩
    exact below_seed _

#print axioms original_range

end Projection.Binding.Boards
