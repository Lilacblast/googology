import OutputOrder
import VerifiedBMS.Theorem

namespace Projection.Binding.Boards
open Fold

/-! A board has a zero fourth row throughout the proper segment.
The third component of a converter column is the family number. -/
def column (M : Matrix) (i : Nat) := [M 1 i, M 2 i, M 3 i + 1]

def Reads (M : Matrix) : Nat → Code → Prop
  | _, [] => True
  | i, a::r => column M i = a ∧ M 4 i = 0 ∧ Reads M (i+1) r

variable {M N : Matrix} {i j d h f : Nat} {u v : Code}

@[simp] theorem nil : Reads M i [] := trivial

@[simp] theorem cons :
    Reads M i ([d,h,f]::u) ↔
      M 1 i = d ∧ M 2 i = h ∧ M 3 i + 1 = f ∧ M 4 i = 0 ∧ Reads M (i+1) u := by
  simp [Reads,column,and_assoc]

@[simp] theorem append : Reads M i (u ++ v) ↔ Reads M i u ∧ Reads M (i+u.length) v := by
  induction u generalizing i with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append,Reads,List.length_cons,ih,and_assoc]
    rw [show i+1+u.length = i+(u.length+1) by omega]

theorem Reads.copy {k : Nat} (hu : Reads M i u)
    (e : ∀ a, i ≤ a → a < i+u.length → ∀ b, 0 < b → b ≤ 4 → N b (a+k) = M b a) :
    Reads N (i+k) u := by
  induction u generalizing i with
  | nil => trivial
  | cons a u ih =>
    have he := e i (by omega) (by simp)
    have rest := ih hu.2.2 (fun a ha g => e a (by omega) (by simp only [List.length_cons]; omega))
    refine ⟨?_,(he 4 (by decide) (by decide)).trans hu.2.1,?_⟩
    · rw [←hu.1]
      unfold column
      rw [he 1 (by decide) (by decide),he 2 (by decide) (by decide),he 3 (by decide) (by decide)]
    · rwa [show i+k+1 = i+1+k by omega]

theorem Reads.before (hu : Reads M i u) (c : Cut) (t : Nat) (le : i+u.length ≤ c.x) :
    Reads (Fold.expand M c t) i u := by
  exact hu.copy (k := 0) (fun a _ l b _ _ => expand_stays _ _ _ _ _ (by omega))

-- All four rows, including the zero padding, are used by the existing BMS theorem.
def Covered (u : Code) :=
  ∃ B : Board, Reach Ordinary (.word 4 B) .limit ∧ B.Valid 4 1 ∧
    B.len = u.length ∧ Reads B.M 0 u

theorem ordinary_hop {B D : Board} (s : Board.Hop .ordinary 4 D B) :
    Relation.TransGen Ordinary (.word 4 D) (.word 4 B) := by
  have q := s.raw
  clear s
  induction q with
  | single a => exact .single (.run a)
  | tail _ e ih => exact .tail ih (.run e)

theorem reach_hop {B D : Board} (s : Board.Hop .ordinary 4 D B)
    (p : Reach Ordinary (.word 4 B) .limit) : Reach Ordinary (.word 4 D) .limit :=
  Reach.trans (.inl (ordinary_hop s)) p

theorem Covered.crop (g : Covered (u ++ v)) : Covered u := by
  obtain ⟨B,p,t,n,r⟩ := g
  rw [List.length_append] at n
  by_cases e : v = []
  · subst v
    exact ⟨B,p,t,by simpa using n,(append.mp r).1⟩
  have lt : u.length < B.len := by
    have := List.length_pos_iff.mpr e
    omega
  have q : Board.Hop .ordinary 4 (B.take u.length) B := .trim lt
  exact ⟨_,reach_hop q p,q.valid t,rfl,(append.mp r).1⟩

theorem diagonal_rows (d n : Nat) (q : ∀ j, d ≤ j → j ≤ d+n →
    M 1 j = j ∧ M 2 j = j ∧ M 3 j = j ∧ M 4 j = 0) :
    (diagonalRows d n).length = n+1 ∧ Reads M d (diagonalRows d n) := by
  induction n generalizing d with
  | zero =>
    obtain ⟨a,b,c,e⟩ := q d (by omega) (by omega)
    simp [diagonalRows,a,b,c,e]
  | succ n ih =>
    obtain ⟨a,b,c,e⟩ := q d (by omega) (by omega)
    obtain ⟨l,r⟩ := ih (d+1) (fun j h u => q j (by omega) (by omega))
    simp [diagonalRows,l,a,b,c,e,r]

theorem seed_rows (n : Nat) :
    let B := (Board.diag 2).copy seedCut 4 (n+1)
    B.len = (diagonalRows 0 n).length ∧ Reads B.M 0 (diagonalRows 0 n) := by
  let B := (Board.diag 2).copy seedCut 4 (n+1)
  have cell (u j : Nat) (a : 0 < u) (b : u ≤ 4) :
      B.M u j = j * (1 - if u = 4 then 1 else 0) := by
    have e : On (anc (Board.diag 2).M u) seedCut.r (seedCut.src j) := .inl (seedOrigin j).symm
    have g := expand_value _ _ _ _ _ a b e
    rw [seedOrigin,seedIndex] at g
    simpa [B,Board.copy,Board.diag,Fold.diagonal,Fold.delta,seedCut] using g
  have shape := diagonal_rows (M := B.M) 0 n (fun j _ _ => by
    simp [cell 1 j (by decide) (by decide),cell 2 j (by decide) (by decide),
      cell 3 j (by decide) (by decide),cell 4 j (by decide) (by decide)])
  exact ⟨shape.1.symm,shape.2⟩

theorem covered_diagonal (n : Nat) : Covered (diagonalRows 0 n) := by
  have v := Board.diag_valid 4 1
  have p : Reach Ordinary (seed 4) .limit := .one (.start 4 (by decide))
  cases n with
  | zero =>
    have step : Board.Hop .ordinary 4 ((Board.diag 2).take 1) (Board.diag 2) :=
      .trim (by decide)
    exact ⟨_,reach_hop step p,step.valid v,rfl,by simp [diagonalRows,Board.take,Board.diag,Fold.diagonal]⟩
  | succ n =>
    have fire := (bandDiag 4 1 Nat.zero_lt_one).fire rfl .ordinary
    let B := (Board.diag 2).copy seedCut 4 (n+1+1)
    have step : Board.Hop .ordinary 4 B (Board.diag 2) :=
      .pos fire (show 1 < n+1+1 by omega)
    exact ⟨B,reach_hop step p,step.valid v,seed_rows (n+1)⟩

theorem column_low (lt : column M i < column N i) :
    ∃ t, 0 < t ∧ t ≤ 3 ∧ M t i < N t i ∧ ∀ r, 0 < r → r < t → M r i = N r i := by
  have tri {a b : Nat} {x y : List Nat} (l : a::x < b::y) :
      a < b ∨ a = b ∧ x < y := by
    cases l with
    | rel e => exact .inl e
    | cons e => exact .inr ⟨rfl,e⟩
  rcases tri lt with h|⟨h,l⟩
  · exact ⟨1,by decide,by decide,h,by intros; omega⟩
  rcases tri l with g|⟨g,l⟩
  · exact ⟨2,by decide,by decide,g,by intro u a b; rw [show u=1 by omega,h]⟩
  rcases tri l with w|⟨_,w⟩
  · exact ⟨3,by decide,by decide,by omega,by
      intro u a b
      rcases (show u=1 ∨ u=2 by omega) with rfl|rfl <;> assumption⟩
  · exact False.elim (List.lt_irrefl _ w)

theorem lexical {A B : Board} (lt : u < v)
    (ha : Reads A.M i u) (hb : Reads B.M i v)
    (la : A.len = i+u.length) (lb : B.len = i+v.length)
    (before : ∀ j, j < i → (showBoard 4 A).cell j = (showBoard 4 B).cell j) :
    Lex (showBoard 4 A) (showBoard 4 B) := by
  induction lt generalizing i with
  | nil =>
    exact ⟨i,show i < B.len by simp only [List.length_cons] at lb; omega,before,
      .inl (by simpa [showBoard] using la.symm)⟩
  | @rel a r b s l =>
    have x : i < A.len := by simp only [List.length_cons] at la; omega
    have y : i < B.len := by simp only [List.length_cons] at lb; omega
    have h : column A.M i < column B.M i := by rw [ha.1,hb.1]; exact l
    obtain ⟨t,p,le,q,w⟩ := column_low h
    have m : t ≤ 4 := by omega
    exact ⟨i,y,before,.inr ⟨x,t,p,by simpa [showBoard,x,y,p,m] using q,fun z a b => by
      have e := Nat.le_trans (Nat.le_of_lt b) m
      simpa [showBoard,x,y,a,e] using w z a b⟩⟩
  | cons _ ih =>
    have x : i < A.len := by simp only [List.length_cons] at la; omega
    have y : i < B.len := by simp only [List.length_cons] at lb; omega
    refine ih ha.2.2 hb.2.2 (by simp only [List.length_cons] at la; omega)
      (by simp only [List.length_cons] at lb; omega) ?_
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with a|rfl
    · exact before j a
    · have eq := ha.1.trans hb.1.symm
      simp only [column,List.cons.injEq,Nat.add_right_cancel_iff,and_true] at eq
      funext u
      simp only [showBoard,x,y,true_and]
      split
      · rename_i g
        rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 by omega) with rfl|rfl|rfl|rfl
        · exact eq.1
        · exact eq.2.1
        · exact eq.2.2
        · exact ha.2.1.trans hb.2.1.symm
      · rfl

noncomputable def term (hu : Covered u) : OrdinaryTerms :=
  Fold.visible view hu.choose_spec.1

theorem term_lt (hu : Covered u) (hv : Covered v) (l : u < v) : ordLt (term hu) (term hv) := by
  obtain ⟨_,la,ha⟩ := hu.choose_spec.2
  obtain ⟨_,lb,hb⟩ := hv.choose_spec.2
  exact lexical l ha hb (by omega) (by omega) (by intros; omega)

theorem covered_wf (existsBoard : ∀ a, Numeric a → Covered a) :
    WellFounded (fun a b : Matrices none => a.val < b.val) := by
  let f := fun x : Matrices none => term (existsBoard x.val x.property.1)
  exact Subrelation.wf (fun {x y} l => term_lt (existsBoard _ x.property.1) (existsBoard _ y.property.1) l) (InvImage.wf f ordinaryWellOrder.wf)

end Projection.Binding.Boards
