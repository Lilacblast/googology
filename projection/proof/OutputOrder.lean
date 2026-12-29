import Converter

/-! Checks on the actual returned text. A successful check does not
require an expansion path or the use of a particular abbreviation. -/
namespace Projection.Binding.Parameters

-- The source check in columnsOf uses the first strictly smaller
-- enclosing point. A positive family is allowed through one level up.
def available (ss : List Slot) (x : Slot) : Prop :=
  match viaPoint x ss with
  | none => x = ⟨0,.first 1⟩
  | some s => ∃ j, 0 < j ∧ j ≤ s.point.family+1 ∧ x = s.next j

theorem available_iff {ss : List Slot} (p : Path ss) (x : Slot) :
    available ss x ↔ visible ss x := by
  induction p with
  | root => rfl
  | @push ss s h hs ih =>
    by_cases e : s.word < x.word
    · rw [available,viaPoint,if_pos e]
      constructor
      · intro t
        exact .inr t
      · rintro (⟨_,g|rfl⟩|u)
        · exact (noLoop e g).elim
        · exact (List.lt_irrefl _ e).elim
        · exact u
    · rw [available,viaPoint,if_neg e]
      change available ss x ↔ Slot.enter (visible ss) s x
      rw [ih]
      constructor
      · intro hx
        rcases Sum.names x.word s.word with u|u|u
        · exact .inl ⟨hx,.inl u⟩
        · exact .inl ⟨hx,.inr ((h.pool.aligned hx hs).unique u)⟩
        · exact (e u).elim
      · rintro (⟨v,_⟩|⟨j,_,_,rfl⟩)
        · exact v
        · exact (e (s.before_next j).2).elim

def inScope : Expression → List Slot → Prop
  | .zero, _ => True
  | .call x a r, ss => available ss x ∧ inScope a (x::ss) ∧ inScope r ss

theorem scoped_iff {ss : List Slot} (p : Path ss) (t : Expression) :
    inScope t ss ↔ t.valid (visible ss) := by
  induction t generalizing ss with
  | zero => rfl
  | call x a r ha hr =>
    rw [inScope,Expression.valid,available_iff p]
    constructor
    · rintro ⟨e,l,u⟩
      exact ⟨e,(ha (p.push e)).mp l,(hr p).mp u⟩
    · rintro ⟨e,l,u⟩
      exact ⟨e,(ha (p.push e)).mpr l,(hr p).mpr u⟩

-- A coefficient is a run. On equal heads the executable comparison
-- consumes the minimum of the two remaining multiplicities at once.
def runOf (k : Name) (a : Sum) : Nat → Sum → Sum
  | 0, r => r
  | n+1, r => .add k a (runOf k a n r)

theorem cancel (k : Name) (a : Sum) (n : Nat) (r s : Sum) :
    Sum.Less (runOf k a n r) (runOf k a n s) ↔ Sum.Less r s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine ⟨fun e => ?_, fun e => .rest (ih.mpr e)⟩
    cases e with
    | head l => exact (List.lt_irrefl _ l).elim
    | arg l => exact (Sum.irrefl _ l).elim
    | rest l => exact ih.mp l

theorem consume (k : Name) (a : Sum) (m n : Nat) (r s : Sum) :
    Sum.Less (runOf k a m r) (runOf k a n s) ↔
    Sum.Less (runOf k a (m-min m n) r) (runOf k a (n-min m n) s) := by
  have split (i j : Nat) (h : i ≤ j) (x : Sum) :
      runOf k a j x = runOf k a i (runOf k a (j-i) x) := by
    induction i generalizing j with
    | zero => rfl
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [runOf,Nat.succ_sub_succ_eq_sub]
        exact congrArg (Sum.add k a) (ih j (by omega))
  conv => lhs; lhs; rw [split (min m n) m (Nat.min_le_left m n) r]
  conv => lhs; rhs; rw [split (min m n) n (Nat.min_le_right m n) s]
  exact cancel _ _ _ _ _

-- The read-back and the column reconstruction are two separate checks.
def Returned (read : Reader) (c : Code) (s : String) :=
  ∃ t v, inScope t [] ∧ matrix t = c ∧ read s = some v ∧
    ¬Sum.Less v (written t) ∧ ¬Sum.Less (written t) v

theorem Returned.value {read : Reader} {c : Code} {s : String} (h : Returned read c s) :
    ∃ t, t.standardContext ∧ matrix t = c ∧ read s = some (written t) := by
  obtain ⟨t,v,ht,e,r,u,g⟩ := h
  rcases Sum.tri v (written t) with l|l|l
  · exact (u l).elim
  · exact ⟨t,(scoped_iff .root _).mp ht,e,l ▸ r⟩
  · exact (g l).elim

theorem returned_order {read : Reader} {c d : Code} {s t : String}
    (p : Returned read c s) (q : Returned read d t) :
    ∃ x y, read s = some x ∧ read t = some y ∧
       (c < d ↔ Sum.Less x y) ∧ (c = d ↔ x = y) := by
  obtain ⟨a,ha,rfl,e⟩ := p.value
  obtain ⟨b,hb,rfl,f⟩ := q.value
  refine ⟨_,_,e,f,written_order ha hb,?_,?_⟩
  · exact fun h => congrArg written (Expression.injective ha hb (.inl h))
  · intro h
    rcases Sum.tri (calls a) (calls b) with u|u|u
    · have l := (written_order ha hb).mp ((direct_order ha hb).mpr (Sum.run_strict.mpr u))
      rw [h] at l
      exact (Sum.irrefl _ l).elim
    · exact congrArg matrix (Expression.injective ha hb (.inr (by rw [←calls_word,←calls_word,u])))
    · have l := (written_order hb ha).mp ((direct_order hb ha).mpr (Sum.run_strict.mpr u))
      rw [h] at l
      exact (Sum.irrefl _ l).elim

abbrev LowerMatrices (c : Code) := {x : Code // Numeric x ∧ x < c}
abbrev LowerValues (v : Sum) :=
  {y : Sum // (∃ t, Generated t ∧ written t = y) ∧ Sum.Less y v}

-- The right side ranges over all generated projection values below
-- the value of the returned string, independently of the converter.
theorem returned_segments {read : Reader} {c : Code} {s : String}
    (h : Numeric c) (p : Returned read c s) :
    ∃ v, read s = some v ∧
    ∃ f : LowerMatrices c → LowerValues v,
      (∀ x y, x.val < y.val ↔ Sum.Less (f x).val (f y).val) ∧
      (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) := by
  obtain ⟨t,u,rfl⟩ := h.read
  obtain ⟨a,ha,e,q⟩ := p.value
  have eq := Expression.injective ha u.read.1 (.inl e)
  subst a
  have ad : admissible (some t) := by intro b r; cases r; exact u
  let embed (x : LowerMatrices (matrix t)) : Matrices (some t) :=
    ⟨x.val,x.property.1,by intro b r; cases r; exact x.property.2⟩
  let f (x : LowerMatrices (matrix t)) : LowerValues (written t) :=
    let y := toWritten ad (embed x)
    ⟨y.val,y.property.1,y.property.2 t rfl⟩
  obtain ⟨order,inj,surj⟩ := written_segments ad
  refine ⟨_,q,f,fun x y => order (embed x) (embed y),?_,?_⟩
  · intro x y g
    have eq : toWritten ad (embed x) = toWritten ad (embed y) :=
      Subtype.ext (congrArg (fun w : LowerValues (written t) => w.val) g)
    exact Subtype.ext (congrArg (fun w : Matrices (some t) => w.val) (inj _ _ eq))
  · intro y
    let z : Written (some t) := ⟨y.val,y.property.1,by intro b r; cases r; exact y.property.2⟩
    obtain ⟨x,e⟩ := surj z
    exact ⟨⟨x.val,x.property.1,x.property.2 t rfl⟩,Subtype.ext (congrArg (fun w : Written (some t) => w.val) e)⟩

#print axioms consume
#print axioms returned_order
#print axioms returned_segments

end Projection.Binding.Parameters
