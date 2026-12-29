import Forest

namespace Fold

namespace Cut

variable (c : Cut)

/-- Strict lower-row copy transport; L describes exactly which columns
of the earlier block can survive the seam. -/
def clone (A : Ancestry) (L : Nat → Prop) : Ancestry := fun i j => i < j ∧
  if c.seam i j then L (c.src i) ∧ On A c.r (c.src j)
  else A (c.src i) (c.src j)

def link (A : Ancestry) := c.clone A (fun a => A a c.x)
def separate (A : Ancestry) := c.clone A (fun _ => False)

theorem ground : c.link (fun i j => i < j) = (fun i j => i < j) := by
  funext i j
  apply propext
  unfold link clone
  refine ⟨fun h => h.1,fun ij => ⟨ij,?_⟩⟩
  split
  · next e =>
    have h := c.src_ge (Nat.le_trans e.1 (Nat.le_of_lt ij))
    exact ⟨c.src_lt i, Nat.eq_or_lt_of_le h⟩
  · next no => exact c.near_lt ij no

variable {c : Cut} {A : Ancestry} {L : Nat → Prop} {i j : Nat}

theorem cloneNear (l : i < j) (h : ¬c.seam i j) :
    c.clone A L i j ↔ A (c.src i) (c.src j) := by
  simp [clone,l,h]

theorem cloneFar (h : c.seam i j) :
    c.clone A L i j ↔ L (c.src i) ∧ On A c.r (c.src j) := by
  simp [clone,h,c.before h.2]

theorem nearOn (l : i ≤ j) (h : ¬c.seam i j) :
    On (c.clone A L) i j ↔ On A (c.src i) (c.src j) := by
  rcases Nat.eq_or_lt_of_le l with rfl|lt
  · simp [On]
  · simp [On,cloneNear lt h,Nat.ne_of_lt lt,Nat.ne_of_lt (c.near_lt lt h)]

theorem farOn (h : c.seam i j) :
    On (c.clone A L) i j ↔ L (c.src i) ∧ On A c.r (c.src j) := by
  simp [On,cloneFar h,Nat.ne_of_lt (c.before h.2)]

theorem lead (h : c.seam i j) :
    c.start (c.block i + 1) ≤ j :=
  Nat.le_trans (c.start_mono h.2)
    (c.block_bounds (Nat.le_trans h.1 (Nat.le_of_lt (c.before h.2)))).1

theorem nearLift (F : Forest A) {a : Nat} (h : On A a (c.src j)) :
    On (c.clone A L) (c.atBlock (c.block j) a) j := by
  have l := F.le h
  have lo := c.at_le_end l
  have ix := Nat.lt_of_le_of_lt l (c.src_lt j)
  rw [nearOn lo (c.at_same ix), c.src_at _ ix]
  exact h

theorem atLift (F : Forest A) {a : Nat} (h : A a (c.src j)) :
    c.clone A L (c.atBlock (c.block j) a) j := by
  have ix := Nat.lt_trans (F.lt h) (c.src_lt j)
  rw [cloneNear (c.at_lt (F.lt h)) (c.at_same ix), c.src_at _ ix]
  exact h

theorem on_le (e : On (c.clone A L) i j) : i ≤ j := by
  rcases e with eq|e
  · exact Nat.le_of_eq eq
  · exact Nat.le_of_lt e.1

theorem onNo (e : On (c.separate A) i j) : ¬c.seam i j := by
  intro h
  exact ((farOn h).mp e).1

theorem separate_record (F : Forest A) (v : Heights) (c : Cut) :
    record (c.separate A) (fun i => v (c.src i)) = c.separate (record A v) := by
  funext i j
  apply propext
  constructor
  · intro e
    have l := e.1.1
    have no := onNo (.inr e.1)
    rw [separate, cloneNear l no]
    refine ⟨(cloneNear l no).mp e.1,?_⟩
    intro k ik kj
    have kx := Nat.lt_of_le_of_lt (F.le kj) (c.src_lt j)
    have lt := c.at_mono (c.block j) ik
    rw [c.at_near (Nat.le_of_lt l) no] at lt
    have h := e.2 _ lt (nearLift F kj)
    simpa only [c.src_at _ kx] using h
  · intro e
    have l := e.1
    have no := onNo (.inr e)
    have d := (cloneNear l no).mp e
    refine ⟨(cloneNear l no).mpr d.1,?_⟩
    intro k ik kj
    have kn := onNo kj
    have le := on_le kj
    have a := (nearOn le kn).mp kj
    apply d.2 _ _ a
    have h : ¬c.seam i k := fun s =>
      no ⟨s.1, Nat.lt_of_lt_of_le s.2 (c.block_mono le)⟩
    exact c.near_lt ik h

theorem separate_unit (F : Forest A) (c : Cut) {v : Heights} (e : UnitRow A v (c.x+1))
    (n : Nat) : UnitRow (c.separate A) (fun i => v (c.src i)) n := by
  intro j _ d dh
  obtain ⟨a,aj,eq⟩ := e (c.src j) (Nat.lt_succ_of_lt (c.src_lt j)) d dh
  exact ⟨c.atBlock (c.block j) a, atLift F aj,
    by simp only [c.src_at _ (Nat.lt_trans (F.lt aj) (c.src_lt j)), eq]⟩

end Cut
end Fold
