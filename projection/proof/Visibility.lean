import Std

/-! Point names and visible choices in a projection. Heights only occur on the
comparison side. No well-order assumption is needed for these local lemmas. -/
namespace Projection.Binding

inductive Point where
  | first (family : Nat)
  | step (base : Point) (family : Nat)

namespace Point

def family : Point → Nat
  | .first k | .step _ k => k

def word : Point → List Nat
  | .first k => [k]
  | .step p k => p.word ++ [k]

def extend (p : Point) (j : Nat) :=
  if j = p.family then p.step j else (p.step (p.family-1)).step j

def after : Point → Nat → Point
  | .first k, j => if k < j then .first j else extend (.first k) j
  | .step p k, j => if k < j then p.after j else extend (.step p k) j

theorem family_extend (p : Point) (j : Nat) : (p.extend j).family = j := by
  rw [extend]; split <;> rfl

theorem family_after (p : Point) (j : Nat) : (p.after j).family = j := by
  induction p with
  | first k => rw [after]; split <;> first | rfl | apply family_extend
  | step p k ih => rw [after]; split <;> first | exact ih | apply family_extend

theorem word_low (p : Point) {j : Nat} (h : j ≤ p.family) :
    (p.after j).word = p.word ++ (if j = p.family then [j] else [p.family-1,j]) := by
  have e : p.after j = p.extend j := by
    cases p <;> simp only [family] at h <;> rw [after, if_neg (Nat.not_lt_of_ge h)]
  rw [e]
  by_cases t : j = p.family <;> simp [t,extend,word]

theorem prefix_lt (l : List Nat) {a b : List Nat} (h : a < b) : l ++ a < l ++ b := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact List.Lex.cons ih

theorem rise (p : Point) {j : Nat} (h : p.family < j) (tail : List Nat) :
    p.word ++ tail < (p.after j).word := by
  induction p generalizing tail with
  | first k =>
    change k < j at h
    rw [after, if_pos h]
    exact List.Lex.rel h
  | step p k ih =>
    change k < j at h
    rw [after, if_pos h, word, List.append_assoc]
    by_cases u : p.family < j
    · exact ih u _
    rw [word_low p (Nat.le_of_not_gt u)]
    apply prefix_lt
    split
    · exact List.Lex.rel h
    · have hj : k < p.family - 1 := by omega
      exact List.Lex.rel hj

theorem before (p : Point) (j : Nat) : p.word < (p.after j).word := by
  by_cases h : p.family < j
  · simpa using p.rise h []
  rw [word_low p (Nat.le_of_not_gt h)]
  split
  · simpa using prefix_lt p.word (show [] < [j] from List.Lex.nil)
  · simpa using prefix_lt p.word (show [] < [p.family-1,j] from List.Lex.nil)

theorem after_mono (p : Point) {i j : Nat} (h : i < j) (u : j ≤ p.family + 1) :
    (p.after i).word < (p.after j).word := by
  rw [word_low p (show i ≤ p.family by omega)]
  by_cases hi : p.family < j
  · exact p.rise hi _
  rw [word_low p (Nat.le_of_not_gt hi), if_neg (show i ≠ p.family by omega)]
  apply prefix_lt
  split
  · exact List.Lex.rel (show p.family - 1 < j by omega)
  · exact List.Lex.cons (List.Lex.rel h)

end Point

structure Slot where
  height : Nat
  point : Point

namespace Slot

def rows (x : Slot) := [x.height, x.point.family]
def word (x : Slot) := x.point.word
def next (s : Slot) (j : Nat) : Slot := ⟨s.height+1,s.point.after j⟩

def Match (x y : Slot) : Prop :=
  (x.rows < y.rows ∧ x.word < y.word) ∨ x = y ∨
  (y.rows < x.rows ∧ y.word < x.word)

theorem Match.flip {x y : Slot} (h : Match x y) : Match y x := by
  rcases h with h|h|h
  · exact .inr (.inr h)
  · exact .inr (.inl h.symm)
  · exact .inl h

theorem Match.strict {x y : Slot} (h : Match x y) :
    x.rows < y.rows ↔ x.word < y.word := by
  rcases h with h|rfl|h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false (List.lt_irrefl _) (List.lt_irrefl _)
  · exact iff_of_false (fun e => List.lt_irrefl _ (List.lt_trans e h.1))
      (fun e => List.lt_irrefl _ (List.lt_trans e h.2))

theorem Match.equal {x y : Slot} (h : Match x y) :
    x.rows = y.rows ↔ x.word = y.word := by
  rcases h with h|rfl|h
  · exact iff_of_false (fun e => List.lt_irrefl _ (e ▸ h.1 : y.rows < y.rows))
      (fun e => List.lt_irrefl _ (e ▸ h.2 : y.word < y.word))
  · exact iff_of_true rfl rfl
  · exact iff_of_false (fun e => List.lt_irrefl _ (e ▸ h.1 : y.rows < y.rows))
      (fun e => List.lt_irrefl _ (e ▸ h.2 : y.word < y.word))

theorem Match.unique {x y : Slot} (h : Match x y) (e : x.word = y.word) : x = y := by
  rcases h with h|h|h
  · exact False.elim (List.lt_irrefl _ (e ▸ h.2 : y.word < y.word))
  · exact h
  · exact False.elim (List.lt_irrefl _ (e ▸ h.2 : y.word < y.word))

theorem next_rows (s : Slot) (j : Nat) : (s.next j).rows = [s.height+1,j] := by
  simp [rows,next,Point.family_after]

theorem next_strict (s : Slot) {i j : Nat} (h : i < j) (hj : j ≤ s.point.family+1) :
    (s.next i).rows < (s.next j).rows ∧ (s.next i).word < (s.next j).word := by
  rw [next_rows,next_rows]
  exact ⟨List.Lex.cons (List.Lex.rel h),s.point.after_mono h hj⟩

theorem before_next (s : Slot) (j : Nat) :
    s.rows < (s.next j).rows ∧ s.word < (s.next j).word := by
  rw [next_rows]
  exact ⟨List.Lex.rel (Nat.lt_succ_self s.height),s.point.before j⟩

def enter (a : Slot → Prop) (s x : Slot) : Prop :=
  (a x ∧ (x.word < s.word ∨ x = s)) ∨
    ∃ j, 0 < j ∧ j ≤ s.point.family+1 ∧ x = s.next j

inductive Scope : (Slot → Prop) → Prop
  | root : Scope (· = ⟨0,.first 1⟩)
  | inside {a s} : Scope a → a s → Scope (enter a s)

theorem match_next {a : Slot → Prop} {s x : Slot} (hs : a s)
    (ih : ∀ {x y}, a x → a y → Match x y)
    (hx : a x ∧ (x.word < s.word ∨ x = s)) (j : Nat) : Match x (s.next j) := by
  have u := s.before_next j
  rcases hx with ⟨hx,e|e⟩
  · exact .inl ⟨List.lt_trans ((ih hx hs).strict.mpr e) u.1, List.lt_trans e u.2⟩
  · rw [e]
    exact .inl u

theorem Scope.aligned {a : Slot → Prop} (v : Scope a) {x y : Slot}
    (hx : a x) (hy : a y) : Match x y := by
  induction v generalizing x y with
  | root => exact .inr (.inl (hx.trans hy.symm))
  | @inside a s _ hs ih =>
    rcases hx with hx | ⟨i,_,hi,rfl⟩ <;> rcases hy with hy | ⟨j,_,hj,rfl⟩
    · exact ih hx.1 hy.1
    · exact match_next hs ih hx j
    · exact (match_next hs ih hy i).flip
    · rcases Nat.lt_trichotomy i j with h|rfl|h
      · exact .inl (s.next_strict h hj)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (s.next_strict h hi))

theorem Scope.enter_iff {a : Slot → Prop} (v : Scope a) {s : Slot}
    (hs : a s) (x : Slot) :
    enter a s x ↔ (a x ∧ (x.rows < s.rows ∨ x.rows = s.rows)) ∨
      ∃ j, 0 < j ∧ j ≤ s.point.family+1 ∧ x = s.next j := by
  apply or_congr_left
  constructor
  · rintro ⟨hx,e|rfl⟩
    · exact ⟨hx,.inl ((v.aligned hx hs).strict.mpr e)⟩
    · exact ⟨hx,.inr rfl⟩
  · rintro ⟨hx,e|e⟩
    · exact ⟨hx,.inl ((v.aligned hx hs).strict.mp e)⟩
    · have m := v.aligned hx hs
      exact ⟨hx,.inr (m.unique (m.equal.mp e))⟩

end Slot
end Projection.Binding
