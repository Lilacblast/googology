import Diagonal
import Standard

/-!
Assemble the two finite-level comparisons and then take the union of
the intervals actually searched or expanded. All remaining hypotheses
describe node fields, their local rules and the diagonal expressions.
In particular no gap theorem or well-foundedness of the input order is
assumed in the conclusion of System.wellOrder.
-/
namespace Projection
open PathOrder

/-- Local data of the canonical comparison values. For the diagonal one
    supplies its nodes, with distinct point families on the spine.
    The label of each first point may be any fixed mark at its level. -/
structure System (A : Type) where
  lt : A → A → Prop
  level : A → Nat
  pieces : ∀ n : Nat, Code.Representation {x : A // level x ≤ n} (fun x y => lt x.val y.val)
  top : A
  diag : Nat → A
  labels : ∀ n : Nat, Nat → Code.Scope (pieces n).priorities
  chain : ∀ n i (small : level (diag i) ≤ n), Code.Spine.Chain
    (I := (pieces n).Label) .ordinary (labels n) false 0 i ((pieces n).code ⟨diag i,small⟩)
  distinct : ∀ n i, level (diag i) ≤ n → Code.Spine.distinguished
    (Code.fullLabels (pieces n).classify) (labels n) (pieces n).priorities 0 i
  plainTop : ∀ n (small : level top ≤ n), Code.Spine.Plain (I := (pieces n).Label)
    .ordinary ((pieces n).code ⟨top,small⟩) (Code.Spine.top .ordinary)

namespace System
variable {A : Type} (q : System A)

def scope (n i : Nat) := (Code.fullLabels (q.pieces n).classify).mark (q.labels n i)

theorem row (n i : Nat) (small : q.level (q.diag i) ≤ n) :
    (q.pieces n).result ⟨q.diag i,small⟩ = Code.Spine.term .ordinary (q.scope n) i :=
  Code.Spine.Chain.read (Code.fullLabels (q.pieces n).classify) (q.labels n)
    (q.chain n i small) (q.distinct n i small)

theorem topRow (n : Nat) (small : q.level q.top ≤ n) :
    (q.pieces n).result ⟨q.top,small⟩ = Code.Spine.top .ordinary :=
  Code.Spine.Plain.read (Code.fullLabels (q.pieces n).classify) (q.plainTop n small)

theorem linear : Linear q.lt := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact (q.pieces (q.level x)).wellOrder.1.1 ⟨x,Nat.le_refl _⟩
  · intro x y z xy yz
    let n := q.level x + q.level y + q.level z
    exact (q.pieces n).wellOrder.1.2.1 (x := ⟨x,by unfold n; omega⟩) (y := ⟨y,by unfold n; omega⟩)
      (z := ⟨z,by unfold n; omega⟩) xy yz
  · intro x y
    let n := q.level x + q.level y
    rcases (q.pieces n).wellOrder.1.2.2 ⟨x,by unfold n; omega⟩ ⟨y,by unfold n; omega⟩ with h|e|h
    · exact .inl h
    · exact .inr (.inl (congrArg Subtype.val e))
    exact .inr (.inr h)

theorem diagonal (i j : Nat) (ij : i < j) : q.lt (q.diag i) (q.diag j) := by
  let n := q.level (q.diag i) + q.level (q.diag j)
  have a : q.level (q.diag i) ≤ n := Nat.le_add_right _ _
  have b : q.level (q.diag j) ≤ n := Nat.le_add_left _ _
  apply ((q.pieces n).compare ⟨q.diag i,a⟩ ⟨q.diag j,b⟩).mpr
  change Code.less _ ((q.pieces n).result _) ((q.pieces n).result _)
  rw [q.row n i a,q.row n j b]
  exact Code.Spine.increasing _ _ _ 0 i j ij

theorem below (i : Nat) : q.lt (q.diag i) q.top := by
  let n := q.level (q.diag i) + q.level q.top
  have a : q.level (q.diag i) ≤ n := Nat.le_add_right _ _
  have b : q.level q.top ≤ n := Nat.le_add_left _ _
  apply ((q.pieces n).compare ⟨q.diag i,a⟩ ⟨q.top,b⟩).mpr
  change Code.less _ ((q.pieces n).result _) ((q.pieces n).result _)
  rw [q.row n i a,q.topRow n b]
  exact Code.Spine.below _ _ _ _

def layers : Standard.Layers A where
  lt := q.lt
  irrefl := q.linear.1
  trans := q.linear.2.1
  top := q.top
  diag := q.diag
  increases := fun {_ _} h => q.diagonal _ _ h
  below := q.below
  level := q.level
  finitePart := fun n => (q.pieces n).wellOrder.2

/-- Simultaneous well-ordering and strict cofinality for any subfamily
    of the certified intervals, provided the diagonal itself belongs.
    The family may include successes of more than one search mode. -/
theorem wellOrder (reachable : A → Prop)
    (intervals : ∀ x, reachable x → q.layers.standard x)
    (present : ∀ i, reachable (q.diag i)) :
    let r := fun x y : {a : A // reachable a} => q.lt x.val y.val
    Linear r ∧ WellFounded r ∧
    (∀ i j, i < j → q.lt (q.diag i) (q.diag j)) ∧
    (∀ i, reachable (q.diag i) ∧ q.lt (q.diag i) q.top) ∧
    (∀ x, reachable x → x ≠ q.top → ∃ i, q.lt x (q.diag i)) := by
  let incl := fun x : {a : A // reachable a} => (⟨x.val,intervals _ x.property⟩ : q.layers.Closed)
  refine ⟨⟨fun _ => q.linear.1 _,fun xy yz => q.linear.2.1 xy yz,?_⟩,
    InvImage.wf incl q.layers.wellFounded,q.diagonal,fun i => ⟨present i,q.below i⟩,?_⟩
  · intro x y
    rcases q.linear.2.2 x.val y.val with l|e|g
    · exact .inl l
    · exact .inr (.inl (Subtype.ext e))
    exact .inr (.inr g)
  exact fun x hx h => q.layers.cofinal (intervals _ hx) h

end System

/- Terms and their comparison values are separate types. An input can
   contain a part erased by normalization. The syntactic induction is
   on the term that was generated, not on the spelling typed by a user. -/
structure Explorer {A : Type} (q : System A) (T M : Type) where
  value : T → A
  top : T
  zero : T
  fs : M → T → Nat → T
  offset : M → Nat
  small : ∀ m, offset m ≤ 1
  normal : M
  unshifted : offset normal = 0
  ceiling : value top = q.top
  base : q.layers.le (value zero) (q.diag 0)
  baseLevel : q.level (value zero) ≤ 2
  root : ∀ m n, value (fs m top n) = q.diag (n+offset m)
  /-- Syntactic induction invariant in branch i. -/
  fragment : Nat → T → Prop
  sound : ∀ {i t}, fragment i t → q.level (value t) ≤ i+2
  start : ∀ m n, fragment (n+offset m) (fs m top n)
  searchStep : ∀ {i x t m j}, fragment i t → q.layers.le x (q.diag i) →
    (∀ k, k < j → q.lt (value (fs m t k)) x) → fragment i (fs m t j)
  treeStep : ∀ {i t}, fragment i t → q.layers.le (value t) (q.diag i) →
    ∀ m j, fragment i (fs m t j)

namespace Explorer
variable {A T M : Type} {q : System A} (e : Explorer q T M)

/-- A completed search. In particular this does not impose a decrease
    on an intermediate search step. -/
inductive Search (m : M) (x : A) : T → Prop
  | found {t} (eq : x = e.value t) : Search m x t
  | next {t} (smaller : q.lt x (e.value t)) (j : Nat)
      (passed : ∀ k, k < j → q.lt (e.value (e.fs m t k)) x)
      (rest : Search m x (e.fs m t j)) : Search m x t

theorem Search.upper {e : Explorer q T M} {m x t} (h : e.Search m x t) :
    q.layers.le x (e.value t) := by
  cases h with
  | found eq => exact .inl eq
  | next sm => exact .inr sm

theorem searchLevel {i m x t} (found : e.Search m x t)
    (upper : q.layers.le x (q.diag i)) (start : e.fragment i t) : q.level x ≤ i+2 := by
  induction found with
  | found eq => rw [eq]; exact e.sound start
  | next _ _ passed _ ih => exact ih (e.searchStep start upper passed)

theorem searched {m x} (h : e.Search m x e.top) : q.layers.standard x := by
  cases h with
  | found eq => exact .inl (eq.trans e.ceiling)
  | next _ j passed rest =>
    have ub := rest.upper
    rw [e.root] at ub
    apply q.layers.of_search (i := j) (e.small m) _ ub
      (e.searchLevel rest ub (e.start m j))
    intro k lt
    have ok := passed k lt
    rw [e.root] at ok
    exact ok

/-- A valid expansion can switch modes. The next lower neighbour is
    the old one or a later insertion between it and the new child. -/
inductive Walk : Nat → T → A → Prop
  | first (m : M) (n : Nat) (bound : A)
      (prev : 1 < n + e.offset m → q.layers.le (q.diag (n + e.offset m - 1)) bound) :
      Walk (n+e.offset m) (e.fs m e.top n) bound
  | expand {i t b} (old : Walk i t b) (m : M) (j : Nat) (next : A)
      (up : q.layers.le b next)
      (above : q.lt next (e.value (e.fs m t j)))
      (down : q.lt (e.value (e.fs m t j)) (e.value t)) :
      Walk i (e.fs m t j) next

theorem walked {i t b} (h : e.Walk i t b) :
    e.fragment i t ∧ q.layers.le (e.value t) (q.diag i) ∧
    (1 < i → q.lt (q.diag (i-1)) (e.value t)) ∧
    (1 < i → q.layers.le (q.diag (i-1)) b) := by
  induction h with
  | first m n b prev =>
    refine ⟨e.start m n,.inl (e.root m n),?_,prev⟩
    intro l
    rw [e.root]
    exact q.diagonal _ _ (by omega)
  | expand _ m j _ up above down ih =>
    obtain ⟨f,u,_,prev⟩ := ih
    have higher (l) := q.layers.lt_of_le_lt (prev l) (q.layers.lt_of_le_lt up above)
    refine ⟨e.treeStep f u m j,.inr (q.layers.lt_of_lt_le down u),higher,?_⟩
    intro l
    rcases prev l with eq|lt
    · exact eq.symm ▸ up
    exact .inr (q.layers.lt_of_lt_le lt up)

def reachable (x : A) :=
  x = e.value e.zero ∨ (∃ m, e.Search m x e.top) ∨
    ∃ i t b, e.Walk i t b ∧ x = e.value t

theorem interval (x) (h : e.reachable x) : q.layers.standard x := by
  rcases h with eq|⟨_,found⟩|⟨i,t,b,w,eq⟩
  · subst x
    exact .inr ⟨0,e.baseLevel,e.base,fun h => (by omega)⟩
  · exact e.searched found
  · subst x
    obtain ⟨f,u,l,_⟩ := e.walked w
    exact .inr ⟨i,e.sound f,u,l⟩

theorem diagonalReachable (i) : e.reachable (q.diag i) := by
  have eq : q.diag i = e.value (e.fs e.normal e.top i) := by
    rw [e.root,e.unshifted,Nat.add_zero]
  refine .inr (.inl ⟨e.normal,.next (e.ceiling.symm ▸ q.below i) i ?_ (.found eq)⟩)
  intro j ji
  rw [e.root,e.unshifted,Nat.add_zero]
  exact q.diagonal j i ji

theorem wellOrder :
    let r := fun x y : {a : A // e.reachable a} => q.lt x.val y.val
    Linear r ∧ WellFounded r ∧
    (∀ i j, i < j → q.lt (q.diag i) (q.diag j)) ∧
    (∀ i, e.reachable (q.diag i) ∧ q.lt (q.diag i) q.top) ∧
    (∀ x, e.reachable x → x ≠ q.top → ∃ i, q.lt x (q.diag i)) :=
  q.wellOrder e.reachable e.interval e.diagonalReachable

end Explorer
end Projection

#print axioms Projection.Gap.Tree.gap
#print axioms Projection.Code.Spine.Chain.read
#print axioms Projection.Code.Spine.increasing
#print axioms Projection.Code.Spine.below
#print axioms Projection.Code.Spine.descending
#print axioms Projection.Code.Spine.above_diagonal
#print axioms Projection.Explorer.wellOrder
