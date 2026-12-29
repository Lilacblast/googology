import Sites

namespace Fold

abbrev Ancestry := Nat → Nat → Prop
abbrev Heights := Nat → Nat

structure Forest (A : Ancestry) : Prop where
  lt : ∀ {i j}, A i j → i < j
  trans : ∀ {i j k}, A i j → A j k → A i k
  path : ∀ {i j k}, A i k → A j k → i < j → A i j

def On (A : Ancestry) (i j : Nat) := i = j ∨ A i j

def record (A : Ancestry) (v : Heights) (i j : Nat) :=
  A i j ∧ ∀ k, i < k → On A k j → v i < v k

/-- Every strict smaller height occurs on the ancestor chain. -/
def UnitRow (A : Ancestry) (v : Heights) (n : Nat) :=
  ∀ j, j < n → ∀ d, d < v j → ∃ i, A i j ∧ v i = d

theorem orderForest : Forest (fun i j => i < j) :=
  ⟨fun h => h,fun h k => Nat.lt_trans h k,fun _ _ h => h⟩

namespace Forest

variable {A : Ancestry} {v : Heights} (F : Forest A)
include F

theorem le {i j : Nat} (e : On A i j) : i ≤ j := by
  rcases e with rfl|e
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (F.lt e)

theorem join {i j k : Nat} (a : On A i j) (b : On A j k) : On A i k := by
  rcases a with rfl | a
  · exact b
  rcases b with rfl | b
  · exact .inr a
  exact .inr (F.trans a b)

theorem up {i j k : Nat} (a : A i j) (b : On A j k) : A i k := by
  rcases b with rfl | b
  · exact a
  exact F.trans a b

theorem down {i j k : Nat} (a : On A i j) (b : A j k) : A i k := by
  rcases a with rfl | a
  · exact b
  exact F.trans a b

theorem before {i j k : Nat} (a : On A i k) (b : On A j k) (h : i < j) : A i j := by
  have := F.le b
  rcases a with rfl | a
  · omega
  rcases b with rfl | b
  · exact a
  exact F.path a b h

theorem earlier {i j k : Nat} (a : On A i k) (b : On A j k) (h : i ≤ j) : On A i j := by
  rcases Nat.eq_or_lt_of_le h with rfl|e
  · exact .inl rfl
  · exact .inr (F.before a b e)

theorem higher {i j : Nat} (h : record A v i j) : v i < v j :=
  h.2 j (F.lt h.1) (.inl rfl)

theorem records (v : Heights) : Forest (record A v) := by
  refine ⟨fun h => F.lt h.1,?_,?_⟩
  · intro i j k e d
    refine ⟨F.trans e.1 d.1,?_⟩
    intro x ix xk
    by_cases h : x ≤ j
    · exact e.2 x ix (F.earlier xk (.inr d.1) h)
    · exact Nat.lt_trans (F.higher e) (d.2 x (by omega) xk)
  · intro i j k e d ij
    exact ⟨F.path e.1 d.1 ij,fun x ix xj => e.2 x ix (F.join xj (.inr d.1))⟩

theorem onRecord {i j : Nat} :
    On (record A v) i j ↔ On A i j ∧ ∀ k, i < k → On A k j → v i < v k := by
  constructor
  · rintro (rfl | h)
    · refine ⟨.inl rfl,?_⟩
      intro k ik ki
      have := F.le ki
      omega
    · exact ⟨.inr h.1,h.2⟩
  · rintro ⟨e,h⟩
    rcases e with e|e
    · exact .inl e
    · exact .inr ⟨e,h⟩

theorem below {i j : Nat} (e : On (record A v) i j) : On A i j :=
  (F.onRecord.mp e).1

theorem v_le {i j : Nat} (e : On (record A v) i j) : v i ≤ v j := by
  rcases e with rfl | e
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (F.higher e)

theorem segment {i j k : Nat} (e : On (record A v) i k) (jk : On A j k) (ij : i ≤ j) :
    On (record A v) i j := by
  refine F.onRecord.mpr ⟨F.earlier (F.below e) jk ij, ?_⟩
  exact fun x ix xj => (F.onRecord.mp e).2 _ ix (F.join xj jk)

theorem blocked {i j : Nat} (a : On A i j) (b : ¬ On (record A v) i j) :
    ∃ k, i < k ∧ On A k j ∧ v k ≤ v i := by
  apply Classical.byContradiction
  intro h
  apply b
  refine F.onRecord.mpr ⟨a,?_⟩
  intro k l e
  exact Nat.lt_of_not_le fun p => h ⟨k,l,e,p⟩

theorem ordered {i j k : Nat} (e : On (record A v) i k)
    (f : On (record A v) j k) (l : v i ≤ v j) : i ≤ j := by
  by_cases h : i ≤ j
  · exact h
  · have := F.higher ((F.records v).before f e (Nat.lt_of_not_le h))
    omega

theorem unique {i j k : Nat} (e : On (record A v) i k)
    (f : On (record A v) j k) (eq : v i = v j) : i = j :=
  Nat.le_antisymm (F.ordered e f (Nat.le_of_eq eq)) (F.ordered f e (Nat.le_of_eq eq.symm))

end Forest
end Fold
