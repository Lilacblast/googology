import WellFounded

namespace Fold

/-- The closest strict ancestor on the lower row (row 0 is the preceding column). -/
def LowerParent (M : Matrix) (t i j : Nat) :=
  anc M (t-1) i j ∧ ∀ k, anc M (t-1) k j → k ≤ i

def Flat (M : Matrix) (t j : Nat) :=
  ∃ i, LowerParent M t i j ∧ M t i = M t j

def Center (M : Matrix) (t i j : Nat) :=
  anc M t i j ∧ ¬Flat M t i ∧ ∀ k, anc M t k j → i < k → Flat M t k

/-- Unit differences turn equality of path lengths into equality of height differences. -/
def Mirror (M : Matrix) (t r x : Nat) :=
  anc M t r x ∧ ∃ p, Center M t p x ∧ M t r + M t x = 2 * M t p

theorem center_unique {M : Matrix} {t i j x : Nat} (a : Center M t i x) (b : Center M t j x) :
    i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (b.2.1 (a.2.2 j b.1 lt)).elim
  · exact eq
  · exact (a.2.1 (b.2.2 i a.1 gt)).elim

theorem mirror_unique {M : Matrix} {t i j x : Nat} (p : 0 < t)
    (a : Mirror M t i x) (b : Mirror M t j x) : i = j := by
  obtain ⟨ax,u,ua,eq⟩ := a
  obtain ⟨bx,w,wb,eq'⟩ := b
  have he := center_unique ua wb
  subst w
  have e : M t i = M t j := by omega
  cases t with
  | zero => contradiction
  | succ t => exact (forest M t).unique (.inr ax) (.inr bx) e

inductive Rule
  | ordinary
  | fold

namespace Board

def Ready (B : Board) (t r x : Nat) := Mirror B.M t r x ∧ 0 < B.s r x

def Pick (B : Board) (k : Rule) (t r x : Nat) : Prop :=
  match k with
  | .ordinary => Parent B.M t r x
  | .fold => B.Ready t r x ∨ (Parent B.M t r x ∧ ¬∃ j, B.Ready t j x)

structure Fire (B : Board) (k : Rule) (h : Nat) (c : Cut) (t : Nat) : Prop where
  last : B.len = c.x+1
  active : B.Top h t c.x
  selected : B.Pick k t c.r c.x

variable {B : Board} {c d : Cut} {k : Rule} {h m n t u x i j : Nat}

theorem Pick.eligible (a : B.Pick k t i x) :
    anc B.M t i x ∧ (Parent B.M t i x ∨ 0 < B.s i x) := by
  cases k with
  | ordinary => exact ⟨a.1,.inl a⟩
  | fold =>
    rcases a with a|a
    · exact ⟨a.1.1,.inr a.2⟩
    · exact ⟨a.1.1,.inl a.1⟩

theorem Pick.unique (p : 0 < t) (a : B.Pick k t i x) (b : B.Pick k t j x) : i = j := by
  cases k with
  | ordinary => exact parentUnique p a b
  | fold =>
    rcases a with a|a <;> rcases b with b|b
    · exact mirror_unique p a.1 b.1
    · exact (b.2 ⟨i,a⟩).elim
    · exact (a.2 ⟨j,b⟩).elim
    · exact parentUnique p a.1 b.1

theorem Top.unique (a : B.Top h t x) (b : B.Top h u x) : t = u := by
  obtain ⟨_,ha,pa,za⟩ := a
  obtain ⟨_,hb,pb,zb⟩ := b
  rcases Nat.lt_trichotomy t u with lt|eq|gt
  · have := za u lt hb; omega
  · exact eq
  · have := zb t gt ha; omega

theorem Fire.eligible (f : B.Fire k h c t) : B.Eligible h c t :=
  ⟨f.last,f.active,f.selected.eligible.1,f.selected.eligible.2⟩

theorem Fire.unique (f : B.Fire k h c t) (g : B.Fire k h d u) : t = u ∧ c = d := by
  have eq := Nat.add_right_cancel (f.last.symm.trans g.last)
  have ga := g.active
  have gp := g.selected
  rw [←eq] at ga gp
  have tu := f.active.unique ga
  subst u
  have root := f.selected.unique f.active.1 gp
  exact ⟨rfl, by cases c; cases d; simp_all⟩

theorem can_fire (k : Rule) (v : B.Valid h m) (last : B.len = x+1)
    (top : B.Top h t x) : ∃ c, B.Fire k h c t := by
  obtain ⟨i,a⟩ := parentExists v.unit top.1 top.2.1 (by rw [last]; omega) top.2.2.1
  cases k with
  | ordinary => exact ⟨⟨i,x,(forest _ _).lt a.1⟩,last,top,a⟩
  | fold =>
    by_cases yes : ∃ j, B.Ready t j x
    · obtain ⟨j,jh⟩ := yes
      exact ⟨⟨j,x,(forest _ _).lt jh.1.1⟩,last,top,.inl jh⟩
    · exact ⟨⟨i,x,(forest _ _).lt a.1⟩,last,top,.inr ⟨a,yes⟩⟩

/-- Atomic moves with literal positive copy counts. -/
inductive Raw (k : Rule) (h : Nat) : Board → Board → Prop where
  | crop {B : Board} {x : Nat} (last : B.len = x+1) : Raw k h (B.take x) B
  | pos {B : Board} {c : Cut} {t : Nat} (fire : B.Fire k h c t)
      (n : Nat) (nz : 0 < n) : Raw k h (B.copy c t (c.x+n*c.width)) B

/-- A compressed move is a nonempty sequence of actual moves. -/
inductive Hop (k : Rule) (h : Nat) : Board → Board → Prop where
  | trim {B : Board} {n : Nat} (lt : n < B.len) : Hop k h (B.take n) B
  | pos {B : Board} {c : Cut} {t n : Nat} (fire : B.Fire k h c t)
      (long : c.x < n) : Hop k h (B.copy c t n) B

variable {D : Board}

theorem Raw.hop (s : Raw k h D B) : Hop k h D B := by
  cases s with
  | crop last => exact .trim (by omega)
  | pos fire n nz => exact .pos fire (Nat.lt_add_of_pos_right (Nat.mul_pos nz (Cut.posWidth _)))

theorem Hop.move (s : Hop k h D B) : Move h D B := by
  cases s with
  | trim lt => exact .trim lt
  | pos f _ => exact .expand f.eligible _

theorem Hop.valid (s : Hop k h D B) (v : B.Valid h m) : D.Valid h m :=
  s.move.preserves v

theorem raw_take (k : Rule) (h : Nat) (lt : n < B.len) :
    Relation.TransGen (Raw k h) (B.take n) B := by
  suffices a : ∀ m, n+m+1 = B.len → Relation.TransGen (Raw k h) (B.take n) B by
    exact a (B.len-n-1) (by omega)
  intro m
  induction m generalizing B with
  | zero =>
    intro eq
    exact .single (.crop (by omega))
  | succ m ih =>
    intro eq
    have e : (B.take (n+m+1)).len = n+m+1 := rfl
    exact .tail (ih (B := B.take (n+m+1)) (by omega) (by omega)) (.crop (by omega))

theorem Hop.raw (s : Hop k h D B) : Relation.TransGen (Raw k h) D B := by
  cases s with
  | trim lt => exact raw_take k h lt
  | @pos B c t n f long =>
    have bound := Nat.le_mul_of_pos_right (n+1) c.posWidth
    have cut : n < (B.copy c t (c.x+(n+1)*c.width)).len := by
      change n < c.x+(n+1)*c.width; omega
    exact .tail (raw_take k h cut) (.pos f _ (Nat.succ_pos _))

theorem validAcc (k : Rule) (v : B.Valid h m) : Acc (Hop k h) B :=
  Subrelation.accessible (fun e => Hop.move e) (accessible v)

end Board
end Fold
