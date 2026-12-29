import OmegaSpace

/-!
A finite reflection frame. The point below the collapsing cut is allowed to
be the endpoint of a lower colour; this also covers unchanged parameters.
-/
namespace Fold
namespace OmegaSpace

variable (O : OmegaSpace)

abbrev Paint := Nat → O.L → O.L → Prop
abbrev Ends := Nat → O.L → Prop

theorem irrefl (a : O.L) : ¬O.lt a a := by
  intro l
  induction a using O.wf.induction with
  | h a ih => exact ih a l l

theorem asym {a b : O.L} (l : O.lt a b) : ¬O.lt b a :=
  fun r => O.irrefl a (O.trans l r)

def Matches (K : Nat) (P : O.Paint) (T : O.Ends) (q : Nat) (a : O.L)
    {n : Nat} (f g : Fin n → O.L) : Prop :=
  (∀ i, O.lt (g i) a) ∧
  (∀ i, O.lt (f i) a → g i = f i) ∧
  (∀ i j, O.lt (f i) (f j) → O.lt (g i) (g j)) ∧
  (∀ z, z < K → ∀ i j, P z (f i) (f j) → P z (g i) (g j)) ∧
  (∀ z, z < q → ∀ i, T z (f i) → P z (g i) a)

def Push (K : Nat) (P : O.Paint) (T : O.Ends) (cap : O.L → Prop)
    (q : Nat) (a : O.L) : Prop :=
  ∀ n (f : Fin n → O.L), (∀ i, cap (f i)) → ∃ g, O.Matches K P T q a f g

def tower (K : Nat) (P : O.Paint) (cap : O.L → Prop) (q : Nat) (a : O.L) : Prop :=
  cap a ∧ O.Push K P
    (fun z x => ∃ _ : z < q, tower K P cap z x) cap q a
termination_by q
decreasing_by assumption

def spectrum (K : Nat) : O.L → O.Ends :=
  O.wf.fix fun b prev =>
    O.tower K (fun z x y => ∃ h : O.lt y b, prev y h z x) (fun y => O.lt y b)

theorem matchedCongr {K : Nat} {P Q : O.Paint} {T U : O.Ends}
    {cap : O.L → Prop} {q : Nat} {a : O.L} (low : cap a)
    (sub : ∀ y, O.lt y a → cap y)
    (ip : ∀ z x y, cap y → (P z x y ↔ Q z x y))
    (it : ∀ z, z < q → ∀ x, cap x → (T z x ↔ U z x)) :
    O.Push K P T cap q a ↔ O.Push K Q U cap q a := by
  have go : ∀ (R S : O.Paint) (A B : O.Ends),
      (∀ z x y, cap y → (R z x y ↔ S z x y)) →
      (∀ z, z < q → ∀ x, cap x → (A z x ↔ B z x)) →
      O.Push K R A cap q a → O.Push K S B cap q a := by
    intro R S A B ep et h n f hf
    obtain ⟨g, gl, fixed, mono, keep, ends⟩ := h n f hf
    refine ⟨g, gl, fixed, mono, ?_, ?_⟩
    · intro z zK i j e
      exact (ep z _ _ (sub _ (gl j))).mp (keep z zK i j ((ep z _ _ (hf j)).mpr e))
    · intro z zq i e
      exact (ep z _ _ low).mp (ends z zq i ((et z zq _ (hf i)).mpr e))
  exact ⟨go P Q T U ip it, go Q P U T
    (fun z x y h => (ip z x y h).symm) (fun z hz x h => (it z hz x h).symm)⟩

def edge (K : Nat) : O.Paint := fun q a b => O.spectrum K b q a

def global (K : Nat) : O.Ends := O.tower K (O.edge K) (fun _ => True)

theorem spec (K q : Nat) (a b : O.L) :
    O.edge K q a b ↔ O.lt a b ∧
    O.Push K (O.edge K) (O.spectrum K b) (fun y => O.lt y b) q a := by
  have E : O.spectrum K b =
      O.tower K (fun z x y => ∃ _ : O.lt y b, O.spectrum K y z x) (fun y => O.lt y b) := by
    unfold spectrum
    rw [WellFounded.fix_eq]
  change O.spectrum K b q a ↔ _
  conv => lhs; rw [E, tower]
  apply and_congr_right
  intro low
  apply O.matchedCongr (cap := fun y => O.lt y b) (a := a) low (fun _ h => O.trans h low)
  · exact fun _ _ _ h => ⟨fun e => e.choose_spec, fun e => ⟨h,e⟩⟩
  · intro z hz x _
    rw [E]
    exact ⟨fun e => e.choose_spec, fun e => ⟨hz,e⟩⟩

theorem global_spec (K q : Nat) (a : O.L) :
    O.global K q a ↔ O.Push K (O.edge K) (O.global K) (fun _ => True) q a := by
  conv => lhs; unfold global; rw [tower, true_and]
  apply O.matchedCongr trivial (fun _ _ => trivial)
  · exact fun _ _ _ _ => Iff.rfl
  · intro z hz _ _
    exact ⟨fun e => e.choose_spec, fun e => ⟨hz,e⟩⟩

theorem edge_trans {K q : Nat} {a b c : O.L}
    (ab : O.edge K q a b) (bc : O.edge K q b c) : O.edge K q a c := by
  obtain ⟨la,h⟩ := (O.spec K q a b).mp ab
  obtain ⟨lb,k⟩ := (O.spec K q b c).mp bc
  refine (O.spec K q a c).mpr ⟨O.trans la lb, ?_⟩
  intro n f hf
  obtain ⟨g,l₁,f₁,m₁,p₁,t₁⟩ := k n f hf
  obtain ⟨u,l₂,f₂,m₂,p₂,t₂⟩ := h n g l₁
  refine ⟨u,l₂,?_,fun i j e => m₂ i j (m₁ i j e),
    fun z hz i j e => p₂ z hz i j (p₁ z hz i j e),
    fun z hz i e => t₂ z hz i (t₁ z hz i e)⟩
  intro i hi
  have eq := f₁ i (O.trans hi la)
  exact (f₂ i (eq.symm ▸ hi)).trans eq

end OmegaSpace
end Fold
