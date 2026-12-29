import Choice

namespace Fold.Board

variable {A B D : Board} {c : Cut} {k : Rule} {h n x t : Nat}

/- The ray left by a cut can differ from the ray used to read the prefix.
   Agreement here is internal to the proof, including rows outside 1..h. -/
private structure Agree (n : Nat) (A B : Board) : Prop where
  cell : ∀ u i, i < n → A.M u i = B.M u i
  margin : ∀ i j, i < n → j < n → A.s i j = B.s i j

namespace Agree
variable (e : Agree n A B)
include e

private theorem records (u v : Nat)
    (prior : ∀ j, j < n → ∀ i, anc A.M u i j ↔ anc B.M u i j)
    (j : Nat) (hj : j < n) (i : Nat) :
    record (anc A.M u) (A.M v) i j ↔ record (anc B.M u) (B.M v) i j := by
  simp only [record, On, prior j hj]
  refine and_congr_right fun ij => forall_congr' fun a =>
    imp_congr_right fun _ => imp_congr_right fun aj => ?_
  have F := forest B.M u
  rw [e.cell v i (Nat.lt_trans (F.lt ij) hj), e.cell v a (Nat.lt_of_le_of_lt (F.le aj) hj)]

private theorem ancestry (u j : Nat) (hj : j < n) (i : Nat) :
    anc A.M u i j ↔ anc B.M u i j := by
  induction u generalizing i j with
  | zero => rfl
  | succ u ih => exact e.records u (u+1) ih j hj i

private theorem flat (t j : Nat) (hj : j < n) : Flat A.M t j ↔ Flat B.M t j := by
  simp only [Flat, LowerParent, e.ancestry (t-1) j hj]
  refine exists_congr fun i => and_congr_right fun p => ?_
  rw [e.cell t i (Nat.lt_trans ((forest B.M _).lt p.1) hj), e.cell t j hj]

private theorem center (t : Nat) (hx : x < n) (p : Nat) :
    Center A.M t p x ↔ Center B.M t p x := by
  simp only [Center, e.ancestry t x hx]
  apply and_congr_right
  intro px
  rw [e.flat t p (Nat.lt_trans ((forest B.M t).lt px) hx)]
  refine and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun ix => ?_
  rw [e.flat t i (Nat.lt_trans ((forest B.M t).lt ix) hx)]

private theorem ready (t : Nat) (hx : x < n) (r : Nat) :
    A.Ready t r x ↔ B.Ready t r x := by
  simp only [Ready, Mirror, and_assoc, e.ancestry t x hx, e.center t hx]
  apply and_congr_right
  intro rx
  have hr := Nat.lt_trans ((forest B.M t).lt rx) hx
  rw [e.margin r x hr hx, e.cell t r hr, e.cell t x hx]
  refine and_congr_left fun _ => exists_congr fun p => and_congr_right fun cp => ?_
  rw [e.cell t p (Nat.lt_trans ((forest B.M t).lt cp.1) hx)]

private theorem old (le : n ≤ c.x) (t m : Nat) : Agree n (A.copy c t m) B := by
  constructor
  · intro u i hi
    exact (expand_stays _ _ _ _ _ (Nat.lt_of_lt_of_le hi le)).trans (e.cell u i hi)
  · intro i j hi hj
    have ix := Nat.lt_of_lt_of_le hi le
    have jx := Nat.lt_of_lt_of_le hj le
    change c.carry A.s i j = B.s i j
    rw [Cut.carry_inherit _ (c.oldNo jx), c.src_id ix, c.src_id jx, e.margin i j hi hj]

end Agree

private theorem Agree.fire (e : Agree (c.x+1) A B) (f : A.Fire k h c t) :
    (B.take (c.x+1)).Fire k h c t := by
  have hx := Nat.lt_succ_self c.x
  refine ⟨rfl, ?_, ?_⟩
  · change B.Top h t c.x
    simpa only [Top, fun u => e.cell u c.x hx] using f.active
  · change B.Pick k t c.r c.x
    have sel := f.selected
    cases k <;> simpa only [Pick, Parent, e.ancestry t c.x hx, e.cell t c.x hx,
      e.cell t c.r (Nat.lt_succ_of_lt c.rx), e.ready t hx] using sel

private theorem Agree.copy_eq (e : Agree (c.x+1) A B) (t : Nat) :
    A.copy c t 0 = B.copy c t 0 := by
  have hx := Nat.lt_succ_self c.x
  have hr := Nat.lt_succ_of_lt c.rx
  have src (i : Nat) := Nat.lt_succ_of_lt (c.src_lt i)
  have mat : expand A.M c t = expand B.M c t := by
    classical
    funext u i
    have follows : c.follows (anc A.M (u-1)) (A.M u) (c.src i) ↔
        c.follows (anc B.M (u-1)) (B.M u) (c.src i) :=
      or_congr Iff.rfl (e.records (u-1) u (e.ancestry (u-1)) _ (src i) c.r)
    simp only [expand, Cut.shift, delta, e.cell u _ (src i), e.cell u c.x hx,
      e.cell u c.r hr]
    split
    · exact congrArg (Nat.add _) (ite_congr (propext follows) (fun _ => rfl) (fun _ => rfl))
    · rfl
  have margins : c.carry A.s = c.carry B.s := by
    funext i j
    simp only [Cut.carry, Cut.across, e.margin _ _ (src i) (src j),
      e.margin _ _ (src i) hx, e.margin _ _ hr hx, e.margin _ _ hr (src j)]
  rw [copy, copy, mat, margins]

private def ColumnLT (h x : Nat) (B A : Board) :=
  ∃ t, 0 < t ∧ t ≤ h ∧ B.M t x < A.M t x ∧
    ∀ u, 0 < u → u < t → B.M u x = A.M u x

private theorem ColumnLT.trans (p : ColumnLT h x D B) (q : ColumnLT h x B A) :
    ColumnLT h x D A := by
  obtain ⟨t, tp, th, lt, low⟩ := p
  obtain ⟨u, up, uh, lt', low'⟩ := q
  refine ⟨min t u, by omega, by omega, ?_, fun v vp l =>
    (low v vp (by omega)).trans (low' v vp (by omega))⟩
  rcases Nat.lt_trichotomy t u with less | rfl | more
  · rw [Nat.min_eq_left (Nat.le_of_lt less), ← low' t tp less]
    exact lt
  · rw [Nat.min_self]
    exact Nat.lt_trans lt lt'
  · rw [Nat.min_eq_right (Nat.le_of_lt more), low u up more]
    exact lt'

private theorem first_lt (f : (A.take (x+1)).Fire k h c t) :
    ColumnLT h x (A.copy c t 0) A := by
  have hx : x = c.x := Nat.add_right_cancel f.last
  subst x
  have drop := f.eligible.pivot.firstDrop
  obtain ⟨tp, th, pos, _⟩ := f.active
  refine ⟨t, tp, th, ?_, ?_⟩
  · have eq := drop t tp (Nat.le_refl _)
    rw [if_pos rfl] at eq
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Nat.sub_lt pos (Nat.succ_pos _))
  · intro u up ut
    have d := drop u up (Nat.le_of_lt ut)
    rw [if_neg (Nat.ne_of_lt ut),Nat.sub_zero] at d
    exact d

/- Store rays at length zero. The scan position x supplies the length at
   which the next root is selected. A run only changes column x and later. -/
private inductive Run (k : Rule) (h x : Nat) : Board → Board → Prop
  | done {A : Board} : Run k h x A A
  | lower {A B : Board} {c : Cut} {t : Nat}
      (fire : (A.take (x+1)).Fire k h c t)
      (rest : Run k h x (A.copy c t 0) B) : Run k h x A B

private theorem Run.append (r : Run k h x A B) (f : (B.take (x+1)).Fire k h c t) :
    Run k h x A (B.copy c t 0) := by
  induction r with
  | done => exact .lower f .done
  | lower g _ ih => exact .lower g (ih f)

private theorem Run.before (r : Run k h x A B) (u i : Nat) (hi : i < x) :
    B.M u i = A.M u i := by
  induction r with
  | done => rfl
  | @lower A B c t f _ ih =>
    have hx : x = c.x := Nat.add_right_cancel f.last
    exact ih.trans (expand_stays A.M c t u i (hx ▸ hi))

private theorem Run.eq_of_last (r : Run k h x A B)
    (same : ∀ u, 0 < u → u ≤ h → B.M u x = A.M u x) : B = A := by
  have result : B = A ∨ ColumnLT h x B A := by
    clear same
    induction r with
    | done => exact .inl rfl
    | lower f _ ih =>
      rcases ih with rfl | lt
      · exact .inr (first_lt f)
      · exact .inr (lt.trans (first_lt f))
  rcases result with eq | ⟨u, up, uh, lt, _⟩
  · exact eq
  · exact (Nat.ne_of_lt lt (same u up uh)).elim

private theorem Run.unique (p : Run k h x A B) (q : Run k h x A D)
    (same : ∀ u, 0 < u → u ≤ h → B.M u x = D.M u x) : B = D := by
  induction p generalizing D with
  | done => exact (q.eq_of_last fun u up uh => (same u up uh).symm).symm
  | lower f rest ih =>
    cases q with
    | done => exact (Run.lower f rest).eq_of_last same
    | lower g tail =>
      obtain ⟨rfl, rfl⟩ := f.unique g
      exact ih tail same

private inductive Seen (k : Rule) (h : Nat) : Nat → Board → Prop
  | start : Seen k h 0 (diag 0)
  | read {x : Nat} {A B : Board} (prev : Seen k h x A) (steps : Run k h x A B) : Seen k h (x+1) B

private theorem Seen.extend (s : Seen k h x A) (le : x ≤ n) : Seen k h n A := by
  induction le with
  | refl => exact s
  | step _ ih => exact .read ih .done

private theorem Seen.lower (s : Seen k h (c.x+1) A) (f : (A.take (c.x+1)).Fire k h c t) :
    Seen k h (c.x+1) (A.copy c t 0) := by
  cases s with
  | read prev steps => exact .read prev (steps.append f)

private theorem Seen.unique (p : Seen k h n A) (q : Seen k h n B)
    (same : ∀ u, 0 < u → u ≤ h → ∀ i, i < n → A.M u i = B.M u i) : A = B := by
  induction n generalizing A B with
  | zero => cases p; cases q; rfl
  | succ x ih =>
    cases p with
    | read a r =>
      cases q with
      | read b s =>
        have eq := ih a b (fun u up uh i hi =>
          (r.before u i hi).symm.trans ((same u up uh i (Nat.lt_succ_of_lt hi)).trans
            (s.before u i hi)))
        cases eq
        exact r.unique s (fun u up uh => same u up uh x (Nat.lt_succ_self x))

private def Readable (k : Rule) (h : Nat) (A : Board) :=
  ∀ n, n ≤ A.len → ∃ B, Seen k h n B ∧ Agree n A B

private theorem Readable.hop (r : Readable k h A) (step : Hop k h D A) : Readable k h D := by
  cases step with
  | trim lt =>
    intro n le
    obtain ⟨B, s, e⟩ := r n (Nat.le_trans le (Nat.le_of_lt lt))
    exact ⟨B, s, e.cell, e.margin⟩
  | @pos A c t m f _ =>
    intro n _
    by_cases le : n ≤ c.x
    · obtain ⟨B, s, e⟩ := r n (by rw [f.last]; omega)
      exact ⟨B, s, e.old le t m⟩
    · obtain ⟨B, s, e⟩ := r (c.x+1) (Nat.le_of_eq f.last.symm)
      have seen := s.lower (e.fire f)
      rw [← e.copy_eq t] at seen
      exact ⟨_, seen.extend (by omega), ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩

private theorem readable {m : Nat}
    (p : Relation.TransGen (Hop k h) A (diag (m+1)) ∨ A = diag (m+1)) :
    Readable k h A := by
  have start : Readable k h (diag (m+1)) := fun n _ =>
    ⟨diag 0, Seen.start.extend (Nat.zero_le n), ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
  rcases p with p | rfl
  · generalize diag (m+1) = D at start p
    induction p with
    | single step => exact start.hop step
    | tail _ step ih => exact ih (start.hop step)
  · exact start

private theorem readbackAgree {m m' : Nat}
    (p : Relation.TransGen (Hop k h) A (diag (m+1)) ∨ A = diag (m+1))
    (q : Relation.TransGen (Hop k h) B (diag (m'+1)) ∨ B = diag (m'+1))
    (len : A.len = B.len)
    (same : ∀ u, 0 < u → u ≤ h → ∀ i, i < A.len → A.M u i = B.M u i) :
    Agree A.len A B := by
  obtain ⟨C, a, ac⟩ := readable p A.len (Nat.le_refl _)
  obtain ⟨D, b, bd⟩ := readable q A.len (Nat.le_of_eq len)
  have eq := a.unique b (fun u up uh i hi =>
    (ac.cell u i hi).symm.trans ((same u up uh i hi).trans (bd.cell u i hi)))
  subst D
  exact ⟨fun u i hi => (ac.cell u i hi).trans (bd.cell u i hi).symm,
    fun i j hi hj => (ac.margin i j hi hj).trans (bd.margin i j hi hj).symm⟩

/-- At fixed height and rule, the visible matrix determines all its margins,
    independently of both the initial diagonal and the descent path. -/
theorem readback {m m' : Nat}
    (p : Relation.TransGen (Hop k h) A (diag (m+1)) ∨ A = diag (m+1))
    (q : Relation.TransGen (Hop k h) B (diag (m'+1)) ∨ B = diag (m'+1))
    (len : A.len = B.len)
    (same : ∀ u, 0 < u → u ≤ h → ∀ i, i < A.len → A.M u i = B.M u i) :
    ∀ i j, i < j → j < A.len → A.s i j = B.s i j :=
  fun i j ij hj => (readbackAgree p q len same).margin i j (Nat.lt_trans ij hj) hj

theorem readbackFire {m m' : Nat}
    (p : Relation.TransGen (Hop k h) A (diag (m+1)) ∨ A = diag (m+1))
    (q : Relation.TransGen (Hop k h) B (diag (m'+1)) ∨ B = diag (m'+1))
    (len : A.len = B.len)
    (same : ∀ u, 0 < u → u ≤ h → ∀ i, i < A.len → A.M u i = B.M u i)
    (f : A.Fire k h c t) : B.Fire k h c t := by
  have e := readbackAgree p q len same
  rw [f.last] at e
  have g := e.fire f
  exact ⟨len.symm.trans f.last,g.active,g.selected⟩

end Fold.Board
