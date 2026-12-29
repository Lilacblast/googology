import Unit

namespace Fold
abbrev Matrix := Nat → Heights

/-- Rows run from 1 (bottom) to h (top); row 0 means column order. -/
def anc (M : Matrix) : Nat → Ancestry
  | 0 => fun i j => i < j
  | u+1 => record (anc M u) (M (u+1))

theorem forest (M : Matrix) (u : Nat) : Forest (anc M u) := by
  induction u with
  | zero => exact orderForest
  | succ u ih => exact ih.records _

theorem ancestor_lower {M : Matrix} {u t i j : Nat}
    (le : u ≤ t) (e : anc M t i j) : anc M u i j := by
  induction le with
  | refl => exact e
  | step _ ih => exact ih e.1

theorem higher {M : Matrix} {u i j : Nat} (pos : 0 < u) (e : anc M u i j) :
    M u i < M u j := by
  cases u with
  | zero => contradiction
  | succ u => exact (forest M u).higher e

theorem onHigher {M : Matrix} {u i j : Nat} (pos : 0 < u) (e : On (anc M u) i j) :
    M u i ≤ M u j := by
  rcases e with rfl|e
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (higher pos e)

def Mountain (M : Matrix) (h n : Nat) :=
  ∀ u, 0 < u → u ≤ h → UnitRow (anc M u) (M u) n

theorem Mountain.cut {M : Matrix} {h n m : Nat} (H : Mountain M h n) (le : m ≤ n) :
    Mountain M h m :=
  fun u pos hi j hj => H u pos hi j (Nat.lt_of_lt_of_le hj le)

def Parent (M : Matrix) (u i j : Nat) := anc M u i j ∧ M u j = M u i + 1

theorem parentExists {M : Matrix} {h n u j : Nat} (H : Mountain M h n)
    (p : 0 < u) (hi : u ≤ h) (hj : j < n) (l : 0 < M u j) :
    ∃ i, Parent M u i j := by
  obtain ⟨i,a,v⟩ := H u p hi j hj (M u j - 1) (by omega)
  exact ⟨i,a,by omega⟩

theorem parentUnique {M : Matrix} {u i k j : Nat} (p : 0 < u)
    (a : Parent M u i j) (b : Parent M u k j) : i = k := by
  have e : M u i = M u k := Nat.add_right_cancel (a.2.symm.trans b.2)
  cases u with
  | zero => contradiction
  | succ u => exact (forest M u).unique (.inr a.1) (.inr b.1) e

theorem parentFirst {M : Matrix} {u i k j : Nat} (p : 0 < u)
    (a : Parent M u i j) (b : anc M u k j) : k ≤ i := by
  have e := higher p b
  rw [a.2] at e
  cases u with
  | zero => contradiction
  | succ u => exact (forest M u).ordered (.inr b) (.inr a.1) (Nat.le_of_lt_succ e)

def delta (M : Matrix) (c : Cut) (t u : Nat) :=
  M u c.x - M u c.r - if u = t then 1 else 0

/-- The whole infinite ray. Taking a finite prefix gives all copy counts. -/
noncomputable def expand (M : Matrix) (c : Cut) (t : Nat) : Matrix :=
  fun u i => if u ≤ t then c.shift (anc M (u-1)) (M u) (delta M c t u) i
    else M u (c.src i)

theorem expand_value (M : Matrix) (c : Cut) (t u i : Nat) (p : 0 < u) (le : u ≤ t)
    (e : On (anc M u) c.r (c.src i)) :
    expand M c t u i = M u (c.src i) + c.block i * delta M c t u := by
  cases u with
  | zero => contradiction
  | succ u =>
    rw [expand, if_pos le]
    exact Cut.moved _ e

theorem expand_stays (M : Matrix) (c : Cut) (t u i : Nat) (ix : i < c.x) :
    expand M c t u i = M u i := by
  unfold expand
  split
  · exact Cut.old_shift _ ix _ _
  · rw [c.src_id ix]

theorem expand_head (M : Matrix) (c : Cut) (t u n : Nat) (le : u ≤ t) :
    expand M c t u (c.start n) = M u c.r + n * delta M c t u := by
  rw [expand, if_pos le, c.head_shift]

theorem expand_ge (M : Matrix) (c : Cut) (t u i : Nat) :
    M u (c.src i) ≤ expand M c t u i := by
  unfold expand
  split
  · exact c.never_lower _ _ _ _
  · exact Nat.le_refl _

structure Pivot (M : Matrix) (c : Cut) (t : Nat) : Prop where
  pos : 0 < t
  root : anc M t c.r c.x

namespace Pivot

variable {M : Matrix} {c : Cut} {t h u : Nat} (P : Pivot M c t)
include P
open Cut

theorem gap (le : u ≤ t) (p : 0 < u) : M u c.r < M u c.x :=
  higher p (ancestor_lower le P.root)

theorem rise (le : u+1 ≤ t) :
    Shift c (anc M u) (M (u+1)) (delta M c t (u+1)) := by
  have := P.gap le (by omega)
  exact ⟨forest M u, ancestor_lower le P.root,by unfold delta; split <;> omega⟩

theorem nextRow (le : u+1 ≤ t) (prior : anc (expand M c t) u = c.link (anc M u)) :
    anc (expand M c t) (u+1) =
      c.shifted (anc M u) (M (u+1)) (delta M c t (u+1)) := by
  have eq : expand M c t (u+1) =
      c.shift (anc M u) (M (u+1)) (delta M c t (u+1)) := by
    funext i
    rw [expand, if_pos le, Nat.add_sub_cancel]
  rw [anc, prior, eq, (P.rise le).transport]

theorem lower (lt : u < t) : anc (expand M c t) u = c.link (anc M u) := by
  induction u with
  | zero => exact c.ground.symm
  | succ u ih =>
    rw [P.nextRow (by omega) (ih (by omega))]
    have gap := P.gap (Nat.le_of_lt lt) (by omega)
    have e : M (u+1) c.r + delta M c t (u+1) = M (u+1) c.x := by
      rw [delta, if_neg (Nat.ne_of_lt lt)]
      omega
    unfold shifted link
    rw [e]
    refine congrArg (c.clone _) ?_
    funext a
    exact propext ⟨fun e => e.1, fun w => ⟨w,(forest M u).higher w⟩⟩

theorem active : anc (expand M c t) t =
    c.clone (anc M t) (fun a => anc M t a c.x ∧ M t a + 1 < M t c.x) := by
  cases t with
  | zero => exact (Nat.lt_irrefl 0 P.pos).elim
  | succ t =>
    rw [P.nextRow (Nat.le_refl _) (P.lower (by omega))]
    have h := P.gap (Nat.le_refl _) P.pos
    unfold shifted
    refine congrArg (c.clone _) ?_
    funext a
    apply propext
    apply and_congr_right
    intro _
    rw [delta, if_pos rfl]
    omega

theorem above (near : Parent M t c.r c.x) (le : t ≤ u) :
    anc (expand M c t) u = c.separate (anc M u) := by
  induction le with
  | refl =>
    rw [P.active, separate]
    funext i j
    apply propext
    by_cases s : c.seam i j
    · rw [cloneFar s, cloneFar s]
      refine ⟨fun e => ?_,fun e => e.1.elim⟩
      have first := parentFirst P.pos near e.1.1
      have eq := Nat.le_antisymm first (c.src_ge s.1)
      have := e.1.2
      rw [eq, near.2] at this
      exact (Nat.lt_irrefl _ this).elim
    · simp only [clone,if_neg s]
  | @step u le ih =>
    have h : t ≤ u := le
    have eq : expand M c t (u+1) = fun i => M (u+1) (c.src i) := by
      funext i
      rw [expand, if_neg (show ¬u+1 ≤ t by omega)]
    rw [anc,ih,eq,Cut.separate_record (forest M u)]
    rfl

theorem preserves (safe : t = h ∨ Parent M t c.r c.x)
    (old : Mountain M h (c.x+1)) (n : Nat) : Mountain (expand M c t) h n := by
  intro u pos hi
  by_cases le : u ≤ t
  · cases u with
    | zero => contradiction
    | succ u =>
      have rise := P.rise le
      have eq : expand M c t (u+1) =
          c.shift (anc M u) (M (u+1)) (delta M c t (u+1)) := by
        funext i
        rw [expand, if_pos le, Nat.add_sub_cancel]
      rw [P.nextRow le (P.lower (by omega)),eq]
      exact rise.unitRow (old (u+1) pos hi) n
  · have near := safe.resolve_left (by omega)
    have eq : expand M c t u = fun i => M u (c.src i) := by
      funext i
      rw [expand, if_neg le]
    rw [P.above near (by omega),eq]
    exact Cut.separate_unit (forest M u) c (old u pos hi) n

theorem inherited (safe : t = h ∨ Parent M t c.r c.x) (hi : u ≤ h)
    {i j : Nat} (ij : i < j) (no : ¬c.seam i j) :
    anc (expand M c t) u i j ↔ anc M u (c.src i) (c.src j) := by
  rcases Nat.lt_trichotomy u t with lt|eq|gt
  · rw [P.lower lt]; exact cloneNear ij no
  · rw [eq,P.active]; exact cloneNear ij no
  · rw [P.above (safe.resolve_left (by omega)) (Nat.le_of_lt gt)]
    exact cloneNear ij no

theorem crossing (safe : t = h ∨ Parent M t c.r c.x) (hi : u ≤ h)
    {i j : Nat} (s : c.seam i j) (e : anc (expand M c t) u i j) :
    (u < t ∨ (u = t ∧ ¬Parent M t c.r c.x)) ∧
    anc M u (c.src i) c.x ∧ On (anc M u) c.r (c.src j) := by
  by_cases lt : u < t
  · rw [P.lower lt] at e
    exact ⟨.inl lt,(cloneFar s).mp e⟩
  have far : ¬Parent M t c.r c.x := by
    intro near
    rw [P.above near (Nat.le_of_not_lt lt)] at e
    exact ((cloneFar s).mp e).1
  have eq : u = t := by have := safe.resolve_right far; omega
  subst u
  rw [P.active] at e
  obtain ⟨⟨l,_⟩,r⟩ := (cloneFar s).mp e
  exact ⟨.inr ⟨rfl,far⟩,l,r⟩

theorem firstDrop (u : Nat) (pos : 0 < u) (le : u ≤ t) :
    expand M c t u c.x = M u c.x - if u = t then 1 else 0 := by
  have e : c.start 1 = c.x := by
    have := c.rx
    rw [start,Nat.one_mul,width]
    omega
  have eq := expand_head M c t u 1 le
  rw [e,Nat.one_mul,delta] at eq
  have := P.gap le pos
  by_cases same : u = t <;> simp only [same, if_true, if_false] at eq this ⊢ <;> omega

end Pivot
end Fold
