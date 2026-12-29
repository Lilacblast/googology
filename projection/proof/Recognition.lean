import BoardDomain

namespace Projection.Binding.Boards
open Fold

/-! Standardness at a fixed target length. At a first disagreement,
crop the bound there and take just enough of its copies to reach the end
of the target. The initial bound uses the same rule at the four-row seed. -/

variable {B A D : Board} {c : Cut} {t i n : Nat} {goal : Surface}

theorem lex_prefix {a b u : Surface} (length : a.len ≤ u.len)
    (agree : ∀ i, i < b.len → i < u.len → b.cell i = u.cell i)
    (h : ¬Lex b a) : ¬Lex u a := by
  rintro ⟨j,small,eq,p⟩
  apply h
  by_cases short : b.len ≤ j
  · exact ⟨b.len,by omega,fun k l => (agree k l (by omega)).trans (eq k (by omega)),.inl rfl⟩
  have l := (p.resolve_left (by omega)).2
  exact ⟨j,small,fun k lt => (agree k (by omega) (by omega)).trans (eq k lt),
    .inr ⟨by omega,by rwa [agree j (by omega) (by omega)]⟩⟩

theorem copy_agrees (r : Board.Raw .ordinary 4 D B) (f : B.Fire .ordinary 4 c t)
    (li : i < D.len) (lt : i < n) :
    (showBoard 4 D).cell i = (showBoard 4 (B.copy c t n)).cell i := by
  funext u
  simp only [showBoard,li,show i < (B.copy c t n).len from lt,true_and]
  split
  · cases r with
    | @crop _ x h =>
      have eq := Nat.add_right_cancel (h.symm.trans f.last)
      change i < x at li
      exact (expand_stays _ _ _ _ _ (eq ▸ li)).symm
    | pos g k _ =>
      obtain ⟨rfl,rfl⟩ := f.unique g
      rfl
  · rfl

-- The goal lies below some ordinary child of B. Any child shorter than
-- the chosen copy is its prefix. Longer children agree through length n.
theorem copy_covers (p : Reach Ordinary (.word 4 B) .limit)
    (f : B.Fire .ordinary 4 c t) (len : goal.len ≤ n)
    (x : OrdinaryTerms) (eq : x.val = some goal) (lt : Lex goal (showBoard 4 B)) :
    ¬Lex (showBoard 4 (B.copy c t n)) goal := by
  have e : Prior x.val (view (.word 4 B)) := by rw [eq];exact lt
  obtain ⟨m,path,a⟩ := ordinaryPresentation.between p (e := x) e
  obtain ⟨d,l,s⟩ := Reach.split path
  have low : ¬Prior (view d) (some goal) := by
    rw [←eq,←a]
    rcases s with h|rfl
    · intro w
      have strict := ordinaryPresentation.strict ((Reach.one l).trans p) h
      exact Prior.ir _ (Prior.tr w strict)
    · exact Prior.ir _
  cases l with
  | run r =>
    exact lex_prefix len (fun _ q u => copy_agrees r f q u) low

theorem first_greater (p : B.Valid 4 1) (l : i < B.len)
    (g : Low (goal.cell i) ((showBoard 4 B).cell i)) :
    ∃ c : Cut, ∃ t, (B.take (i+1)).Fire .ordinary 4 c t := by
  obtain ⟨k,nz,h,_⟩ := g
  simp only [showBoard,l,nz,true_and] at h
  split at h
  case isFalse => omega
  rename_i le
  have v : (B.take (i+1)).Valid 4 1 := by
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ B.len from l) with e|m
    · have same : B.take (i+1) = B := by rw [e]; cases B; rfl
      exact same.symm ▸ p
    · exact (Board.Hop.trim (k := .ordinary) m).valid p
  have find (r : Nat) (a : (B.take (i+1)).Top 4 r i) :
      ∃ c : Cut, ∃ t, (B.take (i+1)).Fire .ordinary 4 c t := by
    obtain ⟨c,q⟩ := Board.can_fire .ordinary v rfl a
    exact ⟨c,r,q⟩
  by_cases d : 0 < B.M 4 i
  · exact find 4 ⟨by decide,by decide,d,by intros;omega⟩
  by_cases c : 0 < B.M 3 i
  · exact find 3 ⟨by decide,by decide,c,by
      intro r u g
      change B.M r i = 0
      rw [show r=4 by omega];omega⟩
  by_cases b : 0 < B.M 2 i
  · exact find 2 ⟨by decide,by decide,b,by
      intro r u g
      change B.M r i = 0
      rcases (show r=3 ∨ r=4 by omega) with rfl|rfl <;> omega⟩
  have a : 0 < B.M 1 i := by
    rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl <;> omega
  exact find 1 ⟨by decide,by decide,a,by
    intro r u g
    change B.M r i = 0
    rcases (show r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl <;> omega⟩

inductive Pivot (goal : Surface) : Board → Board → Prop
  | step {B : Board} {i t : Nat} {c : Cut} (l : i < B.len) (g : i < goal.len)
      (e : ∀ j, j < i → goal.cell j = (showBoard 4 B).cell j)
      (q : Low (goal.cell i) ((showBoard 4 B).cell i))
      (f : (B.take (i+1)).Fire .ordinary 4 c t) :
      Pivot goal ((B.take (i+1)).copy c t goal.len) B

theorem Pivot.unique (l : Pivot goal A B) (r : Pivot goal D B) : A = D := by
  cases l with
  | @step B i t c _ _ e h f =>
    cases r with
    | @step _ j u d _ _ q g y =>
      rcases Nat.lt_trichotomy i j with a|rfl|a
      · exact (h.ne (q i a)).elim
      · obtain ⟨rfl,rfl⟩ := f.unique y
        rfl
      · exact (g.ne (e j a)).elim

def path (B : Board) := Reach Ordinary (.word 4 B) .limit

theorem prefix_eq (h : i < B.len) (j : Nat) (l : j ≤ i) :
    (showBoard 4 (B.take (i+1))).cell j = (showBoard 4 B).cell j := by
  funext k
  simp [showBoard,Board.take,show j < i+1 by omega,show j < B.len by omega]

theorem trim_or_eq (l : i < B.len) :
    B.take (i+1) = B ∨ Board.Hop .ordinary 4 (B.take (i+1)) B := by
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ B.len from l) with e|lt
  · left; rw [e];cases B;rfl
  · exact .inr (.trim lt)

theorem Pivot.keep (h : Pivot goal D B) (p : path B)
    (x : OrdinaryTerms) (eq : x.val = some goal) : ¬Lex (showBoard 4 D) goal := by
  cases h with
  | @step B i t c l g e q f =>
    have a : path (B.take (i+1)) := by
      rcases trim_or_eq l with same|s
      · rwa [same]
      · exact reach_hop s p
    refine copy_covers a f (Nat.le_refl _) x eq ⟨i,show i < i+1 by omega,?_,?_⟩
    · intro j v
      rw [prefix_eq l _ (by omega),e _ v]
    · exact .inr ⟨g,by rwa [prefix_eq l _ (Nat.le_refl _)]⟩

theorem Pivot.progress (h : Pivot goal D B) (p : path B) (v : B.Valid 4 1) :
    path D ∧ D.Valid 4 1 ∧ D.len = goal.len ∧ Lex (showBoard 4 D) (showBoard 4 B) := by
  cases h with
  | @step B i t c l g e q f =>
    have a : path (B.take (i+1)) ∧ (B.take (i+1)).Valid 4 1 := by
      rcases trim_or_eq l with same|s
      · rw [same]; exact ⟨p,v⟩
      · exact ⟨reach_hop s p,s.valid v⟩
    have eq : i = c.x := Nat.add_right_cancel f.last
    let z := (B.take (i+1)).copy c t goal.len
    have s : Board.Hop .ordinary 4 z (B.take (i+1)) := .pos f (by omega)
    refine ⟨reach_hop s a.1,s.valid a.2,rfl,?_⟩
    have lt : Lex (showBoard 4 z) (showBoard 4 (B.take (i+1))) :=
      ordinaryPresentation.strict a.1 (ordinary_hop s)
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ B.len from l) with eq'|b
    · have same : B.take (i+1) = B := by rw [eq'];cases B;rfl
      change Lex (showBoard 4 z) (showBoard 4 B)
      exact Eq.mp (congrArg (fun a => Lex (showBoard 4 z) (showBoard 4 a)) same) lt
    · exact lt.trans ⟨i+1,b,fun j u => prefix_eq l j (by omega),.inl rfl⟩

inductive Found (goal : Surface) : Board → Prop
  | here {B : Board} (eq : showBoard 4 B = goal) : Found goal B
  | search {B D : Board} (s : Pivot goal D B) (later : Found goal D) : Found goal B

theorem Found.sound (h : Found goal B) (p : path B) (v : B.Valid 4 1)
    (b : Prior (some (showBoard 4 B)) ceiling.val) :
    ∃ x : OrdinaryTerms, ordLt x ceiling ∧ x.val = some goal := by
  induction h with
  | here e => exact ⟨Fold.visible view p,b,congrArg some e⟩
  | search s _ ih =>
    obtain ⟨q,w,_,l⟩ := s.progress p v
    exact ih q w (Lex.trans (d := showBoard 4 (Board.diag 2)) l b)

theorem Found.complete (x : OrdinaryTerms) (eq : x.val = some goal) (p : path B)
    (v : B.Valid 4 1) (size : B.len = goal.len) (bound : ¬Lex (showBoard 4 B) goal) :
    Found goal B := by
  suffices visit : ∀ y : OrdinaryTerms, ∀ C : Board, path C → C.Valid 4 1 →
      C.len = goal.len → y.val = some (showBoard 4 C) → ¬Lex (showBoard 4 C) goal → Found goal C from
    visit (Fold.visible view p) B p v size rfl bound
  intro y
  induction y using ordinaryWellOrder.wf.induction with
  | h y ih =>
    intro C q w len value limit
    rcases ordinaryWellOrder.tri x y with l|e|l
    · change Prior x.val y.val at l
      rw [eq,value] at l
      change Lex goal (showBoard 4 C) at l
      obtain ⟨i,lt,a,u⟩ := l
      change i < C.len at lt
      have b := u.resolve_left (by omega)
      obtain ⟨c,t,f⟩ := first_greater w lt b.2
      have step : Pivot goal ((C.take (i+1)).copy c t goal.len) C := .step lt b.1 a b.2 f
      obtain ⟨p',v',s',l'⟩ := step.progress q w
      refine .search step (ih (Fold.visible view p') ?_ _ p' v' s' rfl (step.keep q x eq))
      change Prior _ y.val
      rw [value]
      exact l'
    · exact .here (Option.some.inj (value.symm.trans ((congrArg Subtype.val e.symm).trans eq)))
    · change Prior y.val x.val at l
      rw [eq,value] at l
      exact (limit l).elim

noncomputable def initial (n : Nat) :=
  if n ≤ 1 then (Board.diag 2).take n else (Board.diag 2).copy seedCut 4 n

theorem initial_hop (n : Nat) : Board.Hop .ordinary 4 (initial n) (Board.diag 2) := by
  unfold initial
  split
  · exact .trim (show n < 2 by omega)
  · exact .pos ((bandDiag 4 1 Nat.zero_lt_one).fire rfl .ordinary) (show 1 < n by omega)

theorem initial_rows (n : Nat) : Filled (initial (n+1)) (diagonalRows 0 n) := by
  cases n with
  | zero => exact ⟨rfl,by simp [initial,diagonalRows,Board.take,Board.diag,Fold.diagonal]⟩
  | succ n =>
    rw [initial,if_neg (by omega)]
    exact seed_rows _

theorem initial_cover (x : OrdinaryTerms) (l : ordLt x ceiling) (eq : x.val = some goal) :
    ¬Lex (showBoard 4 (initial goal.len)) goal := by
  have h : path (Board.diag 2) := .one (.start _ (by decide))
  change Prior x.val (some (showBoard 4 (Board.diag 2))) at l
  rw [eq] at l
  have y := copy_covers h ((bandDiag 4 1 Nat.zero_lt_one).fire rfl .ordinary)
    (Nat.le_refl _) x eq l
  rw [initial]
  split
  · refine lex_prefix (Nat.le_refl _) ?_ y
    intro j a _
    change j < goal.len at a
    funext u
    simp only [showBoard,Board.copy,Board.take,expand_stays _ _ _ _ _
      (show j < seedCut.x from (show j < 1 by omega))]
    rfl
  · exact y

theorem correct (goal : Surface) :
    Found goal (initial goal.len) ↔
      ∃ x : OrdinaryTerms, ordLt x ceiling ∧ x.val = some goal := by
  have p : path (Board.diag 2) := .one (.start 4 (by decide))
  have s := initial_hop goal.len
  have v := s.valid (Board.diag_valid 4 1)
  have a := reach_hop s p
  constructor
  · intro h
    exact h.sound a v (ordinaryPresentation.strict p (ordinary_hop s))
  · rintro ⟨x,l,e⟩
    exact Found.complete x e a v (by unfold initial;split <;> rfl) (initial_cover x l e)

theorem accepted_iff (goal : Surface) :
    Found goal (initial goal.len) ↔ ∃ x : Matrices none, (original x).val = some goal := by
  rw [correct]
  constructor
  · rintro ⟨b,l,e⟩
    obtain ⟨x,rfl⟩ := (original_range b).mp l
    exact ⟨x,e⟩
  · rintro ⟨x,e⟩
    exact ⟨original x,(original_range _).mpr ⟨x,rfl⟩,e⟩

#print axioms Pivot.unique
#print axioms correct
#print axioms accepted_iff

end Projection.Binding.Boards
