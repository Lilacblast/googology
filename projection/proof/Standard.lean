import Std

/-!
Pass from the fixed finite alphabets in PathOrder to the union observed
by the explorer. The lower endpoint of the first interval may vary with
the choice of the normal or shifted sequence.
-/

namespace Projection.Standard

structure Layers (A : Type) where
  lt : A → A → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  top : A
  diag : Nat → A
  increases : ∀ {i j}, i < j → lt (diag i) (diag j)
  below : ∀ i, lt (diag i) top
  level : A → Nat
  finitePart : ∀ m : Nat, WellFounded
    (fun x y : {a : A // level a ≤ m} => lt x.val y.val)

variable {A : Type}
namespace Layers

variable (l : Layers A)

def le (x y : A) := x = y ∨ l.lt x y

def branch (i : Nat) (x : A) :=
  l.level x ≤ i+2 ∧ l.le x (l.diag i) ∧ (1 < i → l.lt (l.diag (i-1)) x)

def standard (x : A) := x = l.top ∨ ∃ i, l.branch i x

abbrev Closed := {x : A // l.standard x}
abbrev Smaller (x y : l.Closed) := l.lt x.val y.val

theorem lt_of_lt_le {a b c : A} (ab : l.lt a b) (bc : l.le b c) : l.lt a c := by
  rcases bc with e | h
  · exact e ▸ ab
  · exact l.trans ab h

theorem lt_of_le_lt {a b c : A} (ab : l.le a b) (bc : l.lt b c) : l.lt a c := by
  rcases ab with e | h
  · exact e.symm ▸ bc
  · exact l.trans h bc

theorem cofinal {x : A} (hx : l.standard x) (proper : x ≠ l.top) :
    ∃ i, l.lt x (l.diag i) := by
  rcases hx with h | ⟨i,_,upper,_⟩
  · exact (proper h).elim
  exact ⟨i+1,l.lt_of_le_lt upper (l.increases (Nat.lt_succ_self _))⟩

theorem bounded (m : Nat) (x : l.Closed) (h : l.le x.val (l.diag m)) :
    l.level x.val ≤ m+3 := by
  rcases x.property with eq | ⟨i,lev,_,lower⟩
  · have lt := l.lt_of_le_lt h (l.below m)
    rw [eq] at lt
    exact (l.irrefl _ lt).elim
  by_cases hi : 1 < i
  · have mt : l.lt (l.diag (i-1)) (l.diag m) := l.lt_of_lt_le (lower hi) h
    have p : i-1 < m := by
      by_cases e : i-1 = m
      · rw [e] at mt
        exact (l.irrefl _ mt).elim
      by_cases rev : m < i-1
      · exact (l.irrefl _ (l.trans mt (l.increases rev))).elim
      omega
    omega
  omega

theorem accessible_below (m : Nat) (x : l.Closed) (hx : l.le x.val (l.diag m)) :
    Acc l.Smaller x := by
  let part := {a : A // l.level a ≤ m+3}
  let r := fun a b : part => l.lt a.val b.val
  have lift : ∀ p : part, Acc r p → ∀ z : l.Closed,
      p.val = z.val → l.le z.val (l.diag m) → Acc l.Smaller z := by
    intro p hp
    induction hp with
    | intro a _ ih =>
      intro z eq hz
      constructor
      intro w hw
      have wm : l.le w.val (l.diag m) := .inr (l.lt_of_lt_le hw hz)
      let v : part := ⟨w.val,l.bounded m w wm⟩
      have va : r v a := by
        change l.lt w.val a.val
        rw [eq]
        exact hw
      exact ih v va w rfl wm
  exact lift ⟨x.val,l.bounded m x hx⟩ ((l.finitePart _).apply _) x rfl hx

theorem wellFounded : WellFounded l.Smaller := by
  constructor
  intro x
  rcases x.property with eq | ⟨i,_,h,_⟩
  · constructor
    intro y hy
    have proper : y.val ≠ l.top := by
      intro yt
      change l.lt y.val x.val at hy
      rw [eq,yt] at hy
      exact l.irrefl _ hy
    obtain ⟨i,h⟩ := l.cofinal y.property proper
    exact l.accessible_below i y (.inr h)
  · exact l.accessible_below i x h

/-- Search returns this interval independently of how many later steps
were needed. The proof of the local level bound can use syntax alone. -/
theorem of_search {i shift : Nat} {x : A}
    (start : shift ≤ 1)
    (skipped : ∀ j, j < i → l.lt (l.diag (j+shift)) x)
    (found : l.le x (l.diag (i+shift)))
    (levels : l.level x ≤ i+shift+2) : l.standard x := by
  refine .inr ⟨i+shift,levels,found,?_⟩
  intro large
  have eq : i + shift - 1 = i - 1 + shift := by omega
  rw [eq]
  exact skipped (i-1) (by omega)

/-- Edges carry the level estimate separately. Equivalent spellings need
not have the same number of symbols, or the same spelling of the next
term. Edge may include different variants in a single path. -/
inductive Steps (edge : A → A → Prop) (i : Nat) : A → A → Prop
  | refl (a : A) : Steps edge i a a
  | cons {a b x : A} (step : edge a b) (down : l.lt b a)
      (above : 1 < i → l.lt (l.diag (i-1)) b)
      (rest : Steps edge i b x) : Steps edge i a x

theorem of_steps {i : Nat} {edge : A → A → Prop} {x : A}
    (initial : l.level (l.diag i) ≤ i+2)
    (closed : ∀ {a b}, edge a b → l.lt a l.top → l.level a ≤ i+2 → l.level b ≤ i+2)
    (path : l.Steps edge i (l.diag i) x) : l.standard x := by
  have aux : ∀ a b, l.Steps edge i a b → l.lt a l.top → l.level a ≤ i+2 →
      (1 < i → l.lt (l.diag (i-1)) a) →
      l.level b ≤ i+2 ∧ l.le b a ∧ (1 < i → l.lt (l.diag (i-1)) b) := by
    intro a b reach
    induction reach with
    | refl => exact fun _ ha h => ⟨ha,.inl rfl,h⟩
    | cons step down above _ ih =>
      intro ht ha _
      obtain ⟨lev,le,hb⟩ := ih (l.trans down ht) (closed step ht ha) above
      exact ⟨lev,.inr (l.lt_of_le_lt le down),hb⟩
  exact .inr ⟨i,aux _ _ path (l.below i) initial (fun _ => l.increases (by omega))⟩

/-- No sibling condition is needed to rule out a single infinite
strictly decreasing path inside a fixed finite alphabet. -/
theorem no_infinite_path (m : Nat) (a : Nat → A)
    (small : ∀ n, l.level (a n) ≤ m)
    (down : ∀ n, l.lt (a (n+1)) (a n)) : False := by
  let v := fun n => (⟨a n,small n⟩ : {x : A // l.level x ≤ m})
  have all : ∀ x : {x : A // l.level x ≤ m}, ∀ n, x ≠ v n := by
    intro x
    induction x using (l.finitePart m).induction with
    | h x ih =>
      intro n eq
      subst x
      exact ih (v (n+1)) (down n) (n+1) rfl
  exact all (v 0) 0 rfl

end Layers
end Projection.Standard
