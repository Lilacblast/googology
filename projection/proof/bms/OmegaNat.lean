import OmegaSpace

namespace Fold
namespace OmegaNat

/- A tree denotes the supremum of the successors of its children's ranks.
   Allowing an empty domain gives a tree of rank zero. -/
private inductive Tree where
  | node (dom : Nat → Prop) (child : ∀ i, dom i → Tree)

private def Tree.dom : Tree → Nat → Prop
  | .node d _ => d

private def Tree.child (t : Tree) : ∀ i, t.dom i → Tree :=
  match t with
  | .node _ f => f

private def Sim : Tree → Tree → Prop
  | .node d f, b =>
    ∀ i (hi : d i), ∃ j, ∃ hj : b.dom j, Sim (f i hi) (b.child j hj)

private theorem sim_iff (a b : Tree) :
    Sim a b ↔ ∀ i (hi : a.dom i), ∃ j, ∃ hj : b.dom j, Sim (a.child i hi) (b.child j hj) := by
  cases a
  rfl

private theorem Sim.refl (a : Tree) : Sim a a := by
  induction a with
  | node d f ih => exact fun i hi => ⟨i, hi, ih i hi⟩

private theorem Sim.trans {a b c : Tree} (ab : Sim a b) (bc : Sim b c) : Sim a c := by
  induction a generalizing b c with
  | node d f ih =>
    intro i hi
    obtain ⟨j, hj, ij⟩ := ab i hi
    obtain ⟨k, hk, jk⟩ := (sim_iff b c).mp bc j hj
    exact ⟨k, hk, ih i hi ij jk⟩

private theorem child_sim (a : Tree) : ∀ i hi, Sim (a.child i hi) a := by
  induction a with
  | node d f ih =>
    intro i hi
    apply (sim_iff _ _).mpr
    exact fun j hj => ⟨i, hi, ih i hi j hj⟩

/- Failure of simulation singles out a child dominating the other tree.
   Induction on the left tree suffices even when the two roles reverse. -/
private theorem not_sim (a b : Tree) :
    ¬ Sim a b ↔ ∃ i, ∃ hi : a.dom i, Sim b (a.child i hi) := by
  induction a generalizing b with
  | node d f ih =>
    constructor
    · intro h
      obtain ⟨i, h⟩ := Classical.not_forall.mp h
      obtain ⟨hi, h⟩ := Classical.not_forall.mp h
      refine ⟨i, hi, (sim_iff b _).mpr ?_⟩
      intro j hj
      exact (ih i hi _).mp fun s => h ⟨j, hj, s⟩
    · rintro ⟨i, hi, h⟩ ab
      obtain ⟨j, hj, s⟩ := ab i hi
      exact (ih i hi _).mpr ((sim_iff b _).mp h j hj) s

private def equiv : Setoid Tree where
  r a b := Sim a b ∧ Sim b a
  iseqv := {
    refl := fun a => ⟨Sim.refl a, Sim.refl a⟩
    symm := fun h => ⟨h.2, h.1⟩
    trans := fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩
  }

private abbrev Rank := Quotient equiv
private def rank : Tree → Rank := Quotient.mk equiv

private def lt : Rank → Rank → Prop :=
  Quotient.lift₂ (fun a b => ¬ Sim b a) (by
    intro a b c d ac bd
    apply propext
    exact ⟨fun h s => h (bd.1.trans (s.trans ac.2)),
           fun h s => h (bd.2.trans (s.trans ac.1))⟩)

private theorem trans {x y z : Rank} : lt x y → lt y z → lt x z := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c ab bc ca
  obtain ⟨i, hi, h⟩ := (not_sim b a).mp ab
  exact bc (ca.trans (h.trans (child_sim b i hi)))

private theorem tri (x y : Rank) : lt x y ∨ x = y ∨ lt y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  by_cases h : Sim b a
  · by_cases g : Sim a b
    · exact .inr (.inl (Quotient.sound ⟨g, h⟩))
    exact .inr (.inr g)
  exact .inl h

private theorem cover {x : Rank} {a : Tree} (h : lt x (rank a)) :
    ∃ i, ∃ hi : a.dom i, x = rank (a.child i hi) ∨ lt x (rank (a.child i hi)) := by
  obtain ⟨b, rfl⟩ := Quotient.exists_rep x
  obtain ⟨i, hi, s⟩ := (not_sim a b).mp h
  refine ⟨i, hi, ?_⟩
  by_cases g : Sim (a.child i hi) b
  · exact .inl (Quotient.sound ⟨s, g⟩)
  exact .inr g

private theorem wf : WellFounded lt := by
  constructor
  intro x
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  induction a with
  | node d f ih =>
    constructor
    intro y hy
    obtain ⟨i, hi, rfl | h⟩ := cover hy
    · exact ih i hi
    exact (ih i hi).inv h

private def zero : Rank := rank (.node (fun _ => False) (fun _ h => False.elim h))

private theorem next (x : Rank) : ∃ y, lt x y := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  let b := Tree.node (fun _ => True) (fun _ _ => a)
  exact ⟨rank b, (not_sim b a).mpr ⟨0, trivial, Sim.refl a⟩⟩

/- The pairing argument from IHMS2.Supply (SupplyRank.lean), specialized
   to its use here. Only a left inverse is needed. -/
private def pair (i j : Nat) := (i + j) * (i + j) + i

private theorem pair_lt {i j k l : Nat} (h : i + j < k + l) : pair i j < pair k l := by
  have bound := Nat.mul_le_mul h h
  change (i + j + 1) * (i + j + 1) ≤ _ at bound
  rw [Nat.succ_mul, Nat.mul_succ] at bound
  unfold pair
  omega

private theorem pair_inj {i j k l : Nat} (h : pair i j = pair k l) : i = k ∧ j = l := by
  have e : i + j = k + l := by
    rcases Nat.lt_trichotomy (i + j) (k + l) with a | a | a
    · exact False.elim (Nat.ne_of_lt (pair_lt a) h)
    · exact a
    exact False.elim (Nat.ne_of_gt (pair_lt a) h)
  unfold pair at h
  rw [e] at h
  omega

private noncomputable def unpair (n : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ p : Nat × Nat, pair p.1 p.2 = n then Classical.choose h else (0, 0)

private theorem unpair_pair (i j : Nat) : unpair (pair i j) = (i, j) := by
  have h : ∃ p : Nat × Nat, pair p.1 p.2 = pair i j := ⟨(i, j), rfl⟩
  unfold unpair
  rw [dif_pos h]
  exact Prod.ext (pair_inj (Classical.choose_spec h)).1 (pair_inj (Classical.choose_spec h)).2

/- Slot zero lists the child itself. The other slots enumerate its strict
   predecessors, and inactive branches may be filled with any rank. -/
private theorem enumerate (x : Rank) :
    ∃ e : Nat → Rank, ∀ y, lt y x → ∃ n, e n = y := by
  classical
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  induction a with
  | node d f ih =>
    let row (i n : Nat) : Rank :=
      if hi : d i then
        match n with
        | 0 => rank (f i hi)
        | k + 1 => Classical.choose (ih i hi) k
      else zero
    refine ⟨fun n => row (unpair n).1 (unpair n).2, ?_⟩
    intro y hy
    obtain ⟨i, hi, hit⟩ := cover hy
    change d i at hi
    rcases hit with h | h
    · refine ⟨pair i 0, ?_⟩
      simp only [unpair_pair, row, dif_pos hi]
      exact h.symm
    obtain ⟨k, hk⟩ := Classical.choose_spec (ih i hi) y h
    refine ⟨pair i (k + 1), ?_⟩
    simpa only [unpair_pair, row, dif_pos hi] using hk

/- Flatten the child families, so a maximum in the sequence stays a
   maximum and the empty initial segment stays empty. -/
private noncomputable def join (s : Nat → Tree) : Tree :=
  .node (fun k => (s (unpair k).1).dom (unpair k).2)
    (fun k h => (s (unpair k).1).child (unpair k).2 h)

private theorem lt_join (a : Tree) (s : Nat → Tree) :
    lt (rank a) (rank (join s)) ↔ ∃ n, lt (rank a) (rank (s n)) := by
  change (¬ Sim (join s) a) ↔ ∃ n, ¬ Sim (s n) a
  rw [not_sim]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨(unpair k).1, (not_sim _ _).mpr ⟨(unpair k).2, hk, h⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨i, hi, h⟩ := (not_sim _ _).mp hn
    refine ⟨pair n i, ?_⟩
    let hit (p : Nat × Nat) := ∃ hp : (s p.1).dom p.2, Sim a ((s p.1).child p.2 hp)
    change hit (unpair (pair n i))
    rw [unpair_pair]
    exact ⟨hi, h⟩

private theorem countableUnion (f : Nat → Rank) :
    ∃ b, ∀ x, lt x b ↔ ∃ n, lt x (f n) := by
  let s n := Classical.choose (Quotient.exists_rep (f n))
  have rep (n) : rank (s n) = f n := Classical.choose_spec (Quotient.exists_rep (f n))
  refine ⟨rank (join s), ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  have h := lt_join a s
  simp only [rep] at h
  exact h

end OmegaNat

theorem omegaSpace_exists : Nonempty OmegaSpace :=
  ⟨{
    L := OmegaNat.Rank
    lt := OmegaNat.lt
    wf := OmegaNat.wf
    trans := OmegaNat.trans
    tri := OmegaNat.tri
    zero := OmegaNat.zero
    next := OmegaNat.next
    enum := OmegaNat.enumerate
    union := OmegaNat.countableUnion
  }⟩

end Fold
