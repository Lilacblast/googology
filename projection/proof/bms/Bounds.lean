import Reflection

/-! Every family used in a finite specification has bounded image. -/
namespace Fold.OmegaSpace
variable (O : OmegaSpace)

def Small (A : Type) : Prop := ∀ f : A → O.L, ∃ b, ∀ x, O.lt (f x) b

theorem smallNat : O.Small Nat := by
  intro f
  let g n := (O.next (f n)).choose
  obtain ⟨b,h⟩ := O.union g
  exact ⟨b, fun x => (h _).mpr ⟨x,(O.next (f x)).choose_spec⟩⟩

theorem smallMap {A B : Type} (h : O.Small A) (p : A → B)
    (surj : ∀ y, ∃ x, p x = y) : O.Small B := by
  intro f
  obtain ⟨b,H⟩ := h fun x => f (p x)
  refine ⟨b, ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := surj y
  exact H x

theorem smallSub {A B : Type} (h : O.Small A) (p : B → A)
    (inj : ∀ x y, p x = p y → x = y) : O.Small B := by
  classical
  intro f
  let g (a : A) := if e : ∃ x, p x = a then f e.choose else O.zero
  obtain ⟨b,H⟩ := h g
  refine ⟨b, ?_⟩
  intro x
  have he : ∃ y, p y = p x := ⟨x, rfl⟩
  have h₀ := H (p x)
  unfold g at h₀
  rw [dif_pos he, inj _ _ he.choose_spec] at h₀
  exact h₀

theorem smallProd {A B : Type} (ha : O.Small A) (hb : O.Small B) : O.Small (A × B) := by
  intro f
  let w x := hb (fun y => f (x,y))
  obtain ⟨b,H⟩ := ha (fun x => (w x).choose)
  exact ⟨b, fun (x,y) => O.trans ((w x).choose_spec y) (H x)⟩

theorem smallProp : O.Small Prop := by
  apply O.smallMap O.smallNat (fun n => n = 0)
  intro p
  rcases Classical.propComplete p with h | h
  · exact ⟨0, (propext ⟨fun _ => trivial, fun _ => rfl⟩).trans h.symm⟩
  · exact ⟨1, (propext ⟨fun e => Nat.succ_ne_zero _ e, False.elim⟩).trans h.symm⟩

theorem smallFin (n : Nat) : O.Small (Fin n) :=
  O.smallSub O.smallNat Fin.val (fun _ _ h => Fin.ext h)

theorem smallTuple {A : Type} (ha : O.Small A) (n : Nat) : O.Small (Fin n → A) := by
  induction n with
  | zero =>
    apply O.smallMap O.smallNat (fun _ i => Fin.elim0 i)
    exact fun f => ⟨0,funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    apply O.smallMap (O.smallProd ha ih) fun p i => Fin.cases p.1 p.2 i
    intro f
    refine ⟨(f 0, fun i => f i.succ), ?_⟩
    funext i
    cases i using Fin.cases <;> rfl

abbrev Param (a : O.L) := Option {x : O.L // O.lt x a}

theorem smallParam (a : O.L) : O.Small (O.Param a) := by
  classical
  obtain ⟨f,h⟩ := O.enum a
  let pick (n : Nat) : O.Param a := if s : O.lt (f n) a then some ⟨f n,s⟩ else none
  apply O.smallMap O.smallNat (fun n => Nat.casesOn n none pick)
  intro y
  match y with
  | none => exact ⟨0,rfl⟩
  | some ⟨x,hx⟩ =>
    obtain ⟨i,e⟩ := h x hx
    refine ⟨i+1, ?_⟩
    change pick i = _
    simp [pick,e,hx]

theorem smallBound {A : Type} (ha : O.Small A) (p : A → O.L → Prop)
    (ht : ∀ x, ∃ b, ∀ b', O.lt b b' → p x b') :
    ∃ b, ∀ x, p x b := by
  obtain ⟨b,h⟩ := ha (fun x => (ht x).choose)
  exact ⟨b,fun x => (ht x).choose_spec b (h x)⟩

end Fold.OmegaSpace
