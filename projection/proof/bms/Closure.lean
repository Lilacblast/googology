import Bounds

/-! Realise every finite positive type over a countable initial segment,
then close under this operation. No infinitary syntax is required. -/
namespace Fold.OmegaSpace

variable (O : OmegaSpace)

abbrev TypeCode (a : O.L) (K n : Nat) :=
  (Fin n → O.Param a) × (Fin n → Fin n → Prop) ×
  (Fin K → Fin n → Fin n → Prop) × (Fin K → Fin n → Prop)

theorem smallCode (a : O.L) (K n : Nat) : O.Small (O.TypeCode a K n) := by
  have row := O.smallTuple O.smallProp n
  have square := O.smallTuple row n
  exact O.smallProd (O.smallTuple (O.smallParam a) n)
    (O.smallProd square (O.smallProd (O.smallTuple square K) (O.smallTuple row K)))

noncomputable def record (a : O.L) (K : Nat) {n : Nat} (f : Fin n → O.L) :
    O.TypeCode a K n := by
  classical
  exact (fun i => if h : O.lt (f i) a then some ⟨f i,h⟩ else none,
    fun i j => O.lt (f i) (f j), fun z i j => O.edge K z (f i) (f j),
    fun z i => O.global K z (f i))

def Realize (K : Nat) (a b : O.L) (n : Nat) : Prop :=
  ∀ c : O.TypeCode a K n, (∃ f, O.record a K f = c) →
    ∃ g, O.record a K g = c ∧ ∀ i, O.lt (g i) b

theorem realizeAbove (a : O.L) (K n : Nat) : ∃ b, O.Realize K a b n := by
  apply O.smallBound (O.smallCode a K n)
    (fun c b => (∃ f, O.record a K f = c) → ∃ g, O.record a K g = c ∧ ∀ i, O.lt (g i) b)
  intro c
  by_cases h : ∃ f, O.record a K f = c
  · obtain ⟨f,hf⟩ := h
    obtain ⟨v,hv⟩ := O.smallFin n f
    exact ⟨v,fun _ l _ => ⟨f,hf,fun i => O.trans (hv i) l⟩⟩
  · exact ⟨O.zero, fun _ _ he => (h he).elim⟩

def Lift (K : Nat) (a b : O.L) : Prop :=
  ∀ n (f : Fin n → O.L), ∃ g : Fin n → O.L,
    (∀ i, O.lt (g i) b) ∧
    (∀ i, O.lt (f i) a → g i = f i) ∧
    (∀ i j, O.lt (f i) (f j) → O.lt (g i) (g j)) ∧
    (∀ z, z < K → ∀ i j, O.edge K z (f i) (f j) → O.edge K z (g i) (g j)) ∧
    (∀ z, z < K → ∀ i, O.global K z (f i) → O.global K z (g i))

theorem liftAbove (K : Nat) (a : O.L) : ∃ b, O.lt a b ∧ O.Lift K a b := by
  classical
  obtain ⟨b,hb⟩ := O.smallNat (fun n => (O.realizeAbove a K n).choose)
  obtain ⟨c,hc⟩ := O.smallNat fun n => if n = 0 then a else b
  refine ⟨c, by simpa using hc 0, ?_⟩
  have bc : O.lt b c := by simpa using hc 1
  intro n f
  obtain ⟨g,he,gl⟩ := (O.realizeAbove a K n).choose_spec (O.record a K f) ⟨f,rfl⟩
  simp only [record, Prod.mk.injEq] at he
  obtain ⟨fix,po,im,tm⟩ := he
  refine ⟨g, fun i => O.trans (gl i) (O.trans (hb n) bc), ?_, ?_, ?_, ?_⟩
  · intro i h
    have hi := congrFun fix i
    simp only [dif_pos h] at hi
    split at hi
    · exact congrArg Subtype.val (Option.some.inj hi)
    · contradiction
  · intro i j h
    exact (congrFun (congrFun po i) j).mpr h
  · intro z hz i j h
    exact (congrFun (congrFun (congrFun im ⟨z,hz⟩) i) j).mpr h
  · intro z hz i h
    exact (congrFun (congrFun tm ⟨z,hz⟩) i).mpr h

theorem boundedTuple {n : Nat} {a : O.L} {v : Nat → O.L} {f : Fin n → O.L}
    (hv : ∀ x, O.lt x a ↔ ∃ m, O.lt x (v m)) (hm : ∀ m, O.lt (v m) (v (m+1))) :
    ∃ m, ∀ i, O.lt (f i) a → O.lt (f i) (v m) := by
  have up : ∀ (x : O.L) (m k : Nat), m ≤ k → O.lt x (v m) → O.lt x (v k) := by
    intro x m k hk h
    induction hk with
    | refl => exact h
    | step _ ih => exact O.trans ih (hm _)
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,h⟩ := ih (f := fun i => f i.succ)
    have first : ∃ k, O.lt (f 0) a → O.lt (f 0) (v k) := by
      by_cases e : O.lt (f 0) a
      · obtain ⟨k,hk⟩ := (hv _).mp e
        exact ⟨k,fun _ => hk⟩
      · exact ⟨0,fun j => (e j).elim⟩
    obtain ⟨k,hk⟩ := first
    refine ⟨max m k, ?_⟩
    intro i hi
    cases i using Fin.cases with
    | zero => exact up _ _ _ (Nat.le_max_right m k) (hk hi)
    | succ i => exact up _ _ _ (Nat.le_max_left m k) (h i hi)

theorem club (K : Nat) (a : O.L) : ∃ b, O.lt a b ∧ O.Lift K b b := by
  let v (n : Nat) : O.L := Nat.rec a (fun _ x => (O.liftAbove K x).choose) n
  have step : ∀ m, O.lt (v m) (v (m+1)) ∧ O.Lift K (v m) (v (m+1)) :=
    fun m => (O.liftAbove K (v m)).choose_spec
  obtain ⟨b,hb⟩ := O.union v
  have below : ∀ m, O.lt (v m) b := fun m => (hb _).mpr ⟨m+1,(step m).1⟩
  refine ⟨b, below 0, ?_⟩
  intro n f
  obtain ⟨m,hm⟩ := O.boundedTuple (f := f) hb fun i => (step i).1
  obtain ⟨g,gl,fix,rest⟩ := (step m).2 n f
  exact ⟨g,fun i => O.trans (gl i) (below (m+1)), fun i h => fix i (hm i h), rest⟩

theorem absolute {K : Nat} {b : O.L} (closed : O.Lift K b b)
    (q : Nat) (hq : q ≤ K) (a : O.L) (ab : O.lt a b) :
    O.edge K q a b ↔ O.global K q a := by
  induction q using Nat.strongRecOn generalizing a with
  | ind q ih =>
    rw [O.spec, O.global_spec]
    constructor
    · rintro ⟨_,push⟩ n f _
      obtain ⟨g,gl,gf,gm,gp,gt⟩ := closed n f
      obtain ⟨u,ul,uf,um,up,ut⟩ := push n g gl
      refine ⟨u,ul,?_,fun i j e => um i j (gm i j e),
        fun z hz i j e => up z hz i j (gp z hz i j e), ?_⟩
      · intro i hi
        have eq := gf i (O.trans hi ab)
        exact (uf i (eq.symm ▸ hi)).trans eq
      · intro z hz i e
        exact ut z hz i ((ih z hz (by omega) (g i) (gl i)).mpr (gt z (by omega) i e))
    · intro push
      refine ⟨ab,?_⟩
      intro n f hf
      obtain ⟨g,gl,gf,gm,gp,gt⟩ := push n f fun _ => trivial
      refine ⟨g,gl,gf,gm,gp,?_⟩
      intro z hz i e
      exact gt z hz i ((ih z hz (by omega) (f i) (hf i)).mp e)

theorem dense {K q : Nat} {a : O.L} (closed : O.Lift K a a) (hq : q ≤ K) :
    O.global K q a := by
  apply (O.global_spec K q a).mpr
  intro n f _
  obtain ⟨g,gl,gf,gm,gp,gt⟩ := closed n f
  refine ⟨g,gl,gf,gm,gp,?_⟩
  intro z hz i e
  exact (O.absolute closed z (by omega) (g i) (gl i)).mpr (gt z (by omega) i e)

theorem homogeneous (K : Nat) : ∃ f : Nat → O.L,
    (∀ i j, i < j → O.lt (f i) (f j)) ∧
    (∀ i j, i < j → ∀ z, z < K → O.edge K z (f i) (f j)) := by
  let v (n : Nat) : O.L := Nat.rec (O.club K O.zero).choose
    (fun _ x => (O.club K x).choose) n
  have closed : ∀ m, O.Lift K (v m) (v m) := by
    intro m
    cases m with
    | zero => exact (O.club K O.zero).choose_spec.2
    | succ i => exact (O.club K (v i)).choose_spec.2
  have step : ∀ m, O.lt (v m) (v (m+1)) := fun m => (O.club K (v m)).choose_spec.1
  have mono : ∀ i j, i < j → O.lt (v i) (v j) := by
    intro i j hij
    induction hij with
    | refl => exact step i
    | step _ ih => exact O.trans ih (step _)
  exact ⟨v,mono,fun i j hij z hz =>
    (O.absolute (closed j) z (Nat.le_of_lt hz) _ (mono i j hij)).mpr
      (O.dense (closed i) (Nat.le_of_lt hz))⟩

end Fold.OmegaSpace
