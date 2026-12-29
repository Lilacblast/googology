import Visibility

/-! Recovering a point's source, including through repeated calls of the
same name.  The two tests for the source have different inputs in the two
notations. Here a witness contains both inputs so they can be compared. -/
namespace Projection.Binding
open Slot

def visible : List Slot → Slot → Prop
  | [] => (· = ⟨0,.first 1⟩)
  | s::ss => enter (visible ss) s

inductive Path : List Slot → Prop
  | root : Path []
  | push {ss s} : Path ss → visible ss s → Path (s::ss)

theorem Path.pool {ss : List Slot} (p : Path ss) : Scope (visible ss) := by
  induction p with
  | root => exact .root
  | push _ hs ih => exact .inside ih hs

def viaHeight (x : Slot) : List Slot → Option Slot
  | [] => none
  | s::ss => if s.height < x.height then some s else viaHeight x ss

def viaPoint (x : Slot) : List Slot → Option Slot
  | [] => none
  | s::ss => if s.word < x.word then some s else viaPoint x ss

theorem Path.source {ss : List Slot} (p : Path ss) {x : Slot} (hx : visible ss x) :
    viaHeight x ss = viaPoint x ss ∧
    match viaPoint x ss with
    | none => x = ⟨0,.first 1⟩
    | some s => x = s.next x.point.family := by
  induction p with
  | root => exact ⟨rfl,hx⟩
  | @push ss s h hs ih =>
    rw [viaHeight,viaPoint]
    rcases hx with ⟨hx,e⟩|⟨j,_,_,rfl⟩
    · have nw : ¬s.word < x.word := by
        intro l
        rcases e with lt|rfl
        · exact List.lt_irrefl _ (List.lt_trans lt l)
        · exact List.lt_irrefl _ l
      have nh : ¬s.height < x.height := by
        intro l
        exact nw ((h.pool.aligned hs hx).strict.mp (List.Lex.rel l))
      rw [if_neg nh,if_neg nw]
      exact ih hx
    · rw [if_pos (s.before_next j).2,if_pos (show s.height < (s.next j).height from Nat.lt_succ_self _)]
      simp [next,Point.family_after]

inductive Expression where
  | zero
  | call (x : Slot) (arg rest : Expression)

namespace Expression

def valid (a : Slot → Prop) : Expression → Prop
  | .zero => True
  | .call x arg rest => a x ∧ arg.valid (enter a x) ∧ rest.valid a

-- Reading in preorder gives ordinary columns for 'rows' (the final
-- coordinate shifted by one), and bracket depths with names for 'word'.
def write (k : Slot → List Nat) (d : Nat) : Expression → List (List Nat)
  | .zero => []
  | .call x arg rest => (d :: k x) :: (arg.write k (d+1) ++ rest.write k d)

def Earlier (d : Nat) : List (List Nat) → Prop
  | [] => True
  | []::_ => False
  | (n::_)::_ => n < d

def precedes (k : Slot → List Nat) (x y : Expression) :=
  ∀ (d : Nat) (u v : List (List Nat)), Earlier d u → Earlier d v →
    x.write k d ++ u < y.write k d ++ v

theorem finish {k : Slot → List Nat} {d : Nat} {u : List (List Nat)}
    (h : Earlier d u) (x : Expression) : Earlier (d+1) (x.write k d ++ u) := by
  cases x with
  | zero =>
    cases u with
    | nil => trivial
    | cons v vs =>
      cases v with
      | nil => exact False.elim h
      | cons _ _ => exact Nat.lt_succ_of_lt h
  | call => exact Nat.lt_succ_self d

theorem empty {k : Slot → List Nat} {s : Slot} {x y : Expression} :
    precedes k .zero (.call s x y) := by
  intro d u v hu _
  cases u with
  | nil => exact List.Lex.nil
  | cons z zs =>
    cases z with
    | nil => exact False.elim hu
    | cons a as => exact List.Lex.rel (List.Lex.rel (show a < d from hu))

theorem head {k : Slot → List Nat} {a b : Slot} {x y z w : Expression} (h : k a < k b) :
    precedes k (.call a x z) (.call b y w) := by
  intro _ _ _ _ _
  exact List.Lex.rel (List.Lex.cons h)

theorem argument {k : Slot → List Nat} {s : Slot} {x y z w : Expression} (h : precedes k x y) :
    precedes k (.call s x z) (.call s y w) := by
  intro d u v hu hv
  simp only [write,List.cons_append,List.append_assoc]
  exact List.Lex.cons (h _ _ _ (finish hu z) (finish hv w))

theorem tail {k : Slot → List Nat} {s : Slot} {x z w : Expression} (h : precedes k z w) :
    precedes k (.call s x z) (.call s x w) := by
  intro d u v hu hv
  simp only [write,List.cons_append,List.append_assoc]
  apply List.Lex.cons
  have aux (l : List (List Nat)) :
      l ++ (z.write k d ++ u) < l ++ (w.write k d ++ v) := by
    induction l with
    | nil => exact h d u v hu hv
    | cons _ _ ih => exact List.Lex.cons ih
  exact aux _

def Smaller (x y : Expression) := precedes rows x y ∧ precedes word x y

theorem aligned {a : Slot → Prop} (h : Scope a) {x y : Expression}
    (hx : x.valid a) (hy : y.valid a) : Smaller x y ∨ x = y ∨ Smaller y x := by
  induction x generalizing a y with
  | zero =>
    cases y with
    | zero => exact .inr (.inl rfl)
    | call => exact .inl ⟨empty,empty⟩
  | call s i r hi hr =>
    cases y with
    | zero => exact .inr (.inr ⟨empty,empty⟩)
    | call t j w =>
      rcases h.aligned hx.1 hy.1 with e|rfl|e
      · exact .inl ⟨head e.1,head e.2⟩
      · rcases hi (.inside h hx.1) hx.2.1 hy.2.1 with u|rfl|u
        · exact .inl ⟨argument u.1,argument u.2⟩
        · rcases hr h hx.2.2 hy.2.2 with v|rfl|v
          · exact .inl ⟨tail v.1,tail v.2⟩
          · exact .inr (.inl rfl)
          · exact .inr (.inr ⟨tail v.1,tail v.2⟩)
        · exact .inr (.inr ⟨argument u.1,argument u.2⟩)
      · exact .inr (.inr ⟨head e.1,head e.2⟩)

def standardContext (t : Expression) := t.valid (visible [])

theorem strict {x y : Expression} (hx : standardContext x) (hy : standardContext y) :
    x.write rows 0 < y.write rows 0 ↔ x.write word 0 < y.write word 0 := by
  rcases aligned (.root) hx hy with e|rfl|e
  · exact iff_of_true (by simpa using e.1 0 [] [] trivial trivial)
      (by simpa using e.2 0 [] [] trivial trivial)
  · exact iff_of_false (List.lt_irrefl _) (List.lt_irrefl _)
  · have r : y.write rows 0 < x.write rows 0 := by simpa using e.1 0 [] [] trivial trivial
    have p : y.write word 0 < x.write word 0 := by simpa using e.2 0 [] [] trivial trivial
    exact iff_of_false (fun t => List.lt_irrefl _ (List.lt_trans t r))
      (fun t => List.lt_irrefl _ (List.lt_trans t p))

theorem injective {x y : Expression} (hx : standardContext x) (hy : standardContext y)
    (e : x.write rows 0 = y.write rows 0 ∨ x.write word 0 = y.write word 0) : x = y := by
  have aux {s t : Expression} (l : Smaller s t) :
      s.write rows 0 ≠ t.write rows 0 ∧ s.write word 0 ≠ t.write word 0 := by
    have r : s.write rows 0 < t.write rows 0 := by simpa using l.1 0 [] [] trivial trivial
    have p : s.write word 0 < t.write word 0 := by simpa using l.2 0 [] [] trivial trivial
    exact ⟨fun h => List.lt_irrefl _ (h ▸ r : t.write rows 0 < t.write rows 0),
      fun h => List.lt_irrefl _ (h ▸ p : t.write word 0 < t.write word 0)⟩
  rcases aligned (.root) hx hy with l|l|l
  · exact False.elim (e.elim (aux l).1 (aux l).2)
  · exact l
  · exact False.elim (e.elim (fun t => (aux l).1 t.symm) (fun t => (aux l).2 t.symm))

end Expression
end Projection.Binding
