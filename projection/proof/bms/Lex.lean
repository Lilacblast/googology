import System
import Initial

namespace Fold

abbrev Column := Nat → Nat

structure Surface where
  len : Nat
  cell : Nat → Column

/-- Empty column ranges and rows outside the active rectangle are zero
padded, so equality is extensional on the visible matrix. -/
def showBoard (h : Nat) (B : Board) : Surface :=
  ⟨B.len,fun i u => if i < B.len ∧ 0 < u ∧ u ≤ h then B.M u i else 0⟩

def view : Node → Option Surface
  | .limit => none
  | .word h B => some (showBoard h B)

def Low (a b : Column) :=
  ∃ t, 0 < t ∧ a t < b t ∧ ∀ u, 0 < u → u < t → a u = b u

theorem Low.ne {a b : Column} (e : Low a b) : a ≠ b := by
  obtain ⟨t,_,g,_⟩ := e
  intro h
  rw [h] at g
  omega

theorem Low.trans {a b d : Column} (ab : Low a b) (bd : Low b d) : Low a d := by
  obtain ⟨u,up,l,p⟩ := ab
  obtain ⟨t,tp,r,q⟩ := bd
  refine ⟨min u t,by omega,?_,fun i ip il =>
    (p i ip (by omega)).trans (q i ip (by omega))⟩
  rcases Nat.lt_trichotomy u t with lt|eq|gt
  · rw [Nat.min_eq_left (by omega),←q u up lt]; exact l
  · subst u; rw [Nat.min_self]; exact Nat.lt_trans l r
  · rw [Nat.min_eq_right (by omega),p t tp gt]; exact r

def Lex (a b : Surface) :=
  ∃ i, i < b.len ∧ (∀ j, j < i → a.cell j = b.cell j) ∧
    (i = a.len ∨ i < a.len ∧ Low (a.cell i) (b.cell i))

theorem Lex.ir (a : Surface) : ¬Lex a a := by
  rintro ⟨i,l,_,e|e⟩
  · omega
  · exact e.2.ne rfl

theorem Lex.trans {a b d : Surface} (ab : Lex a b) (bd : Lex b d) : Lex a d := by
  obtain ⟨i,ib,e,u⟩ := ab
  obtain ⟨j,jd,f,v⟩ := bd
  refine ⟨min i j,by omega,fun k hk => (e k (by omega)).trans (f k (by omega)),?_⟩
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · rw [Nat.min_eq_left (by omega),←f i lt]; exact u
  · subst j; rw [Nat.min_self]
    rcases v with h|⟨_,l⟩
    · omega
    exact u.imp_right (fun q => ⟨q.1,q.2.trans l⟩)
  · rw [Nat.min_eq_right (by omega),e j gt]
    exact .inr ⟨by rcases u with u|u <;> omega, (v.resolve_left (by omega)).2⟩

def Prior : Option Surface → Option Surface → Prop
  | none, none => False
  | some _, none => True
  | none, some _ => False
  | some a, some b => Lex a b

theorem Prior.ir (a : Option Surface) : ¬Prior a a := by
  cases a with
  | none => exact id
  | some a => exact Lex.ir a

theorem Prior.tr {a b c : Option Surface} (ab : Prior a b) (bc : Prior b c) : Prior a c := by
  cases a <;> cases b <;> cases c <;> simp only [Prior] at * <;> try contradiction
  exact ab.trans bc

namespace Board

variable {A B : Board} {h k u i j : Nat}

theorem cell (hi : i < B.len) (p : 0 < u) (l : u ≤ h) :
    (showBoard h B).cell i u = B.M u i := if_pos ⟨hi,p,l⟩

theorem zeroCell (high : h < u) : (showBoard h B).cell i u = 0 :=
  if_neg (fun q => Nat.not_le_of_lt high q.2.2)

theorem sameColumn (a : i < A.len) (b : i < B.len)
    (eq : ∀ u, 0 < u → u ≤ h → A.M u i = B.M u i) :
    (showBoard h A).cell i = (showBoard h B).cell i := by
  funext u
  by_cases ok : 0 < u ∧ u ≤ h
  · rw [cell a ok.1 ok.2,cell b ok.1 ok.2,eq _ ok.1 ok.2]
  · simp [showBoard,a,b,ok]

theorem raw_lex {r : Rule} (s : Raw r h A B) :
    Lex (showBoard h A) (showBoard h B) := by
  cases s with
  | @crop B x last =>
    refine ⟨x,show x < B.len by omega,?_,.inl rfl⟩
    intro i ix
    exact sameColumn ix (by omega) fun _ _ _ => rfl
  | @pos B c t f n nz =>
    have l : c.x < B.len := by rw [f.last]; omega
    let D := B.copy c t (c.x+n*c.width)
    have a : c.x < D.len := Nat.lt_add_of_pos_right (Nat.mul_pos nz c.posWidth)
    refine ⟨c.x,l,?_,.inr ⟨a,?_⟩⟩
    · intro i ix
      exact sameColumn (Nat.lt_trans ix a) (Nat.lt_trans ix l) fun u _ _ =>
        expand_stays B.M c t u i ix
    · obtain ⟨tp,th,pos,_⟩ := f.active
      have drop := f.eligible.pivot.firstDrop
      refine ⟨t,tp,?_,?_⟩
      · rw [cell a tp th,cell l tp th]
        change expand B.M c t t c.x < B.M t c.x
        rw [drop t tp (Nat.le_refl _),if_pos rfl]
        omega
      · intro u up ut
        have uh := Nat.le_trans (Nat.le_of_lt ut) th
        rw [cell a up uh,cell l up uh]
        exact (drop u up (Nat.le_of_lt ut)).trans (by simp [Nat.ne_of_lt ut])

end Board
end Fold
