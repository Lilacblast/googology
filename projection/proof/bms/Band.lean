import Visible

namespace Fold

open Board Node Relation

/-- A nonzero height has the entire seed as a fixed prefix. -/
structure Band (h : Nat) (B : Board) : Prop where
  len : 2 ≤ B.len
  first : ∀ u, 0 < u → u ≤ h → B.M u 0 = 0
  second : ∀ u, 0 < u → u ≤ h → B.M u 1 = 1
  source : ∃ m, Reach (Hop .fold h) B (Board.diag (m+1))

def Normal : Node → Prop
  | .limit => True
  | .word h B => 0 < h → Band h B

variable {h k : Nat} {A B : Board} {x y z : Node}

theorem bandDiag (h n : Nat) (nz : 0 < n) : Band h (Board.diag (n+1)) :=
  ⟨show 2 ≤ n+1 by omega,fun _ _ _ => rfl,fun _ _ _ => rfl, n,.refl _ _⟩

theorem Band.move (v : Band h B) (more : 2 < B.len) (s : Raw .fold h A B) : Band h A := by
  obtain ⟨m,r⟩ := v.source
  have path := (Reach.one s.hop).trans r
  cases s with
  | crop last =>
    exact ⟨by simp only [take]; omega,v.first,v.second,m,path⟩
  | @pos B c t f n nz =>
    have x := f.last
    refine ⟨show 2 ≤ c.x + n*c.width by omega,?_,?_,m,path⟩
    · intro u p l
      exact (expand_stays _ _ _ _ _ (show 0 < c.x by omega)).trans (v.first u p l)
    · intro u p l
      exact (expand_stays _ _ _ _ _ (show 1 < c.x by omega)).trans (v.second u p l)

theorem Normal.step (a : Normal y) (s : Folding x y) : Normal x := by
  cases s with
  | start h _ => exact fun _ => bandDiag h 1 (by decide)
  | run p more e => exact fun _ => (a p).move more e
  | diag _ n nz => exact fun _ => bandDiag _ n nz
  | one _ => exact fun e => (Nat.lt_irrefl _ e).elim
  | zero _ => exact fun e => (Nat.lt_irrefl _ e).elim

theorem normal (p : Reach Folding x limit) : Normal x := by
  rcases p with p|rfl
  · have init : Normal limit := trivial
    generalize limit = w at p init
    induction p with
    | single e => exact Normal.step init e
    | tail _ e ih => exact ih (Normal.step init e)
  · exact trivial

theorem visibleHeight (a : Normal (word h A)) (eq : showBoard h A = showBoard k B) : h ≤ k := by
  by_cases l : h ≤ k
  · exact l
  have ph : 0 < h := by omega
  have va := a ph
  have hi : 1 < A.len := va.len
  have e := cell hi ph (Nat.le_refl _)
  rw [va.second _ ph (Nat.le_refl _),eq,zeroCell (by omega)] at e
  contradiction

theorem foldedLift (a : Normal (word h A)) (b : Normal (word k B))
    (eq : showBoard h A = showBoard k B) (s : Folding x (word h A)) :
    ∃ y, Folding y (word k B) ∧ view x = view y := by
  have hh := Nat.le_antisymm (visibleHeight a eq) (visibleHeight b eq.symm)
  subst k
  have ll := Board.length eq
  cases s with
  | one two => exact ⟨_,.one (ll.symm.trans two),rfl⟩
  | zero last => exact ⟨_,.zero (ll.symm.trans last),rfl⟩
  | diag two n p => exact ⟨_,.diag (ll.symm.trans two) n p,rfl⟩
  | run pos more e =>
    have mb : 2 < B.len := by omega
    obtain ⟨m,p⟩ := (a pos).source
    obtain ⟨m',q⟩ := (b pos).source
    cases e with
    | crop last =>
      exact ⟨_,.run pos mb (.crop (ll.symm.trans last)),congrArg some (visibleTake eq (by omega))⟩
    | @pos A c t f n nz =>
      have g := readbackFire p q ll (fun _ up l _ hi => sameValue eq hi up l l) f
      exact ⟨_,.run pos mb (.pos g n nz),congrArg some
        (visibleCopy eq f.last f.active.2.1 f.active.2.1 _)⟩

theorem foldedDecrease (a : Reach Folding y limit) (s : Folding x y) :
    Prior (view x) (view y) := by
  have v := normal a
  cases s with
  | start => trivial
  | run _ _ e => exact raw_lex e
  | @zero B n last =>
    refine show Lex (showBoard 0 (Board.diag n)) (showBoard 0 B) from
      ⟨n,show n < B.len by omega,?_,.inl rfl⟩
    intro i hi
    exact sameColumn hi (by omega) fun _ p l => by omega
  | @one h B two =>
    have vb := v (Nat.succ_pos _)
    refine show Lex (showBoard 0 (Board.diag 1)) (showBoard (h+1) B) from
      ⟨1,show 1 < B.len by omega,?_,.inl rfl⟩
    intro i hi
    have eq : i = 0 := by omega
    subst i
    funext u
    by_cases ok : 0 < u ∧ u ≤ h+1
    · rw [zeroCell ok.1,cell (show 0 < B.len by omega) ok.1 ok.2, vb.first _ ok.1 ok.2]
    · simp [showBoard,Board.diag,diagonal,ok]
  | @diag h B two n nz =>
    have vb := v (Nat.succ_pos _)
    refine show Lex (showBoard h (Board.diag (n+1))) (showBoard (h+1) B) from
      ⟨1,show 1 < B.len by omega,?_,.inr ⟨show 1 < n+1 by omega,
      h+1, Nat.succ_pos _, ?_,?_⟩⟩
    · intro i hi
      have eq : i = 0 := by omega
      subst i
      funext u
      by_cases ok : 0 < u ∧ u ≤ h+1
      · rw [cell (show 0 < B.len by omega) ok.1 ok.2,vb.first _ ok.1 ok.2]
        simp [showBoard,Board.diag,diagonal]
      · simp [showBoard,Board.diag,diagonal,ok]
    · rw [zeroCell (Nat.lt_succ_self h),cell (show 1 < B.len by omega) (Nat.succ_pos _) (Nat.le_refl _),
        vb.second _ (Nat.succ_pos _) (Nat.le_refl _)]
      exact Nat.succ_pos _
    · intro u up uh
      have l := Nat.le_of_lt_succ uh
      rw [cell (show 1 < (Board.diag (n+1)).len from (show 1 < n+1 by omega)) up l,
        cell (show 1 < B.len by omega) up (by omega),vb.second _ up (by omega)]
      rfl

end Fold
