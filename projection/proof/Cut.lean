import Expansion

/-! The two computations use the same brackets. One chooses a cut by
name and one by row. Both must recover the particular occurrence of a
repeated label, not merely a label equal to the selected one. -/
namespace Projection.Binding
open Slot

namespace Expression

def focus : Expression → Option (Expression × Ray × Slot)
  | .zero => none
  | .call s i r =>
    match r.focus with
    | some (l,p,x) => some (.call s i l,p,x)
    | none =>
      match i.focus with
      | none => some (.zero,.hole,s)
      | some (l,p,x) => some (.zero,.frame s l p,x)

theorem focus_append (l : Expression) {t a : Expression} {p : Ray} {x : Slot}
    (h : t.focus = some (a,p,x)) :
    (l.append t).focus = some (l.append a,p,x) := by
  induction l with
  | zero => exact h
  | call s i r hi hr => simp only [append,focus,hr]

theorem append_empty (l : Expression) : l.append .zero = l := by
  induction l with
  | zero => rfl
  | call _ _ _ _ ih => simp only [append,ih]

theorem focus_fill (l : Expression) (p : Ray) (x : Slot) :
    (l.append (p.fill (.call x .zero .zero))).focus = some (l,p,x) := by
  induction p generalizing l with
  | hole =>
    have h : (Expression.call x .zero .zero).focus = some (.zero,.hole,x) := by rfl
    simpa only [append_empty,Ray.fill] using focus_append l h
  | frame s i r ih =>
    have h : (Ray.frame s i r |>.fill (.call x .zero .zero)).focus =
        some (.zero,.frame s i r,x) := by simp only [Ray.fill,focus,ih]
    simpa only [append_empty] using focus_append l h

end Expression

namespace Ray

def split (test : Slot → Bool) : Ray → Option (Ray × Slot × Expression × Ray)
  | .hole => none
  | .frame s l r =>
    match r.split test with
    | some (p,x,i,t) => some (.frame s l p,x,i,t)
    | none => if test s then some (.hole,s,l,r) else none

theorem find_last (test : Slot → Bool) {s : Slot} {r : Ray} (p : Ray) (l : Expression)
    (yes : test s = true) (no : r.split test = none) :
    (p.attach (.frame s l r)).split test = some (p,s,l,r) := by
  induction p with
  | hole => simp only [attach,split,no,yes,↓reduceIte]
  | frame z u q ih => simp only [attach,split,ih]

theorem skip_height {k : Nat} {r : Ray} (h : r.high k) :
    r.split (fun s => s.height == k) = none := by
  induction r with
  | hole => rfl
  | frame x l t ih =>
    have ne : x.height ≠ k := Nat.ne_of_gt h.1
    simp [split,ih h.2,ne]

theorem skip_name {a : Slot → Prop} {s : Slot} {r : Ray} (v : Scope a) (hs : a s)
    (hr : r.valid a) (h : r.high s.height) :
    r.split (fun z => z.word == s.word) = none := by
  induction r generalizing a with
  | hole => rfl
  | frame x l t ih =>
    have e := (v.aligned hs hr.1).strict.mp (List.Lex.rel h.1)
    have ne : x.word ≠ s.word := fun eq => List.lt_irrefl _ (eq ▸ e : s.word < s.word)
    have prev := ih (.inside v hr.1) (.inl ⟨hs,.inl e⟩) hr.2.2 h.2
    simp [split,prev,ne]

end Ray

theorem root_visible {a : Slot → Prop} (v : Scope a) : a start := by
  induction v with
  | root => rfl
  | @inside a s v hs ih =>
    have positive := level_pos v hs
    exact .inl ⟨ih,(bounds v ih hs).mpr (by change 0 < _ ∨ 0 = _ ∧ 1 ≤ _; omega)⟩

theorem root_word {a : Slot → Prop} {x : Slot} (v : Scope a) (hx : a x) :
    x.word = start.word ↔ x.height = 0 := by
  constructor
  · intro eq
    have same := (v.aligned hx (root_visible v)).unique eq
    rw [same]
    rfl
  · intro h
    rw [at_zero v hx h]
    rfl

end Projection.Binding
