import Substitution

/-! The rightmost open argument of a projection. A frame has an actual
point, a sum before the continuation, and the next enclosing operation. -/
namespace Projection.Binding

open Slot

theorem Slot.smaller_family {a : Slot → Prop} (v : Scope a) {s : Slot}
    (hs : a s) {j : Nat} (pj : 0 < j) (hj : j ≤ s.point.family) :
    ∃ y, a y ∧ y.height = s.height ∧ y.point.family = j := by
  induction v generalizing s with
  | root =>
    change s = ⟨0,.first 1⟩ at hs
    subst s
    change j ≤ 1 at hj
    exact ⟨_,rfl,rfl,show 1 = j by omega⟩
  | @inside a x v hx ih =>
    rcases hs with ⟨m,l⟩|⟨i,_,hi,rfl⟩
    · obtain ⟨y,t,e,f⟩ := ih m hj
      have before := (bounds v m hx).mp l
      exact ⟨y,.inl ⟨t,(bounds v t hx).mpr (by omega)⟩,e,f⟩
    · simp only [next,Point.family_after] at hj
      exact ⟨x.next j,.inr ⟨j,pj,Nat.le_trans hj hi,rfl⟩,rfl,Point.family_after _ _⟩

theorem same_height {x y : Slot} (e : x.height = y.height) (ss : List Slot) :
    viaHeight x ss = viaHeight y ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [viaHeight,e,ih]

theorem Path.same_source {ss : List Slot} (v : Path ss) {x y : Slot}
    (hx : visible ss x) (hy : visible ss y) (e : x.height = y.height) :
    viaPoint x ss = viaPoint y ss := by
  rw [←(v.source hx).1,←(v.source hy).1,same_height e]

namespace Expression

def append (t : Expression) (u : Expression) : Expression :=
  match t with
  | .zero => u
  | .call x i r => .call x i (r.append u)

theorem append_valid {a : Slot → Prop} {t u : Expression} (ht : t.valid a) (hu : u.valid a) :
    (t.append u).valid a := by
  induction t with
  | zero => exact hu
  | call _ _ _ _ ih => exact ⟨ht.1,ht.2.1,ih ht.2.2⟩

theorem write_append (t u : Expression) (k : Slot → List Nat) (d : Nat) :
    (t.append u).write k d = t.write k d ++ u.write k d := by
  induction t with
  | zero => rfl
  | call _ _ _ _ ih => simp only [append,write,ih,List.cons_append,List.append_assoc]

end Expression

inductive Ray where
  | hole
  | frame (s : Slot) (left : Expression) (tail : Ray)

namespace Ray

def valid (a : Slot → Prop) : Ray → Prop
  | .hole => True
  | .frame s l r => a s ∧ l.valid (enter a s) ∧ r.valid (enter a s)

def last (a : Slot → Prop) : Ray → Slot → Prop
  | .hole => a
  | .frame s _ r => r.last (enter a s)

def length : Ray → Nat
  | .hole => 0
  | .frame _ _ r => r.length+1

def high (k : Nat) : Ray → Prop
  | .hole => True
  | .frame s _ r => k < s.height ∧ r.high k

def fill (t : Expression) : Ray → Expression
  | .hole => t
  | .frame s l r => .call s (l.append (r.fill t)) .zero

def write (d : Nat) : Ray → List (List Nat)
  | .hole => []
  | .frame s l r => (d::s.rows) :: (l.write rows (d+1) ++ r.write (d+1))

def shift (k delta d : Nat) : Ray → List (List Nat)
  | .hole => []
  | .frame s l r => [d,s.height+delta,s.point.family] ::
      (l.shift k delta (d+1) ++ r.shift k delta (d+1))

def change (es : Changes) : Ray → Ray
  | .hole => .hole
  | .frame s l r =>
      let y := image es s
      let next := (s,y)::trim s es
      .frame y (l.change next) (r.change next)

def exit (es : Changes) : Ray → Changes
  | .hole => es
  | .frame s _ r => r.exit ((s,image es s)::trim s es)

variable {a b : Slot → Prop} {r : Ray} {t : Expression} {k delta : Nat} {es : Changes}

theorem pool (v : Scope a) (hr : r.valid a) : Scope (r.last a) := by
  induction r generalizing a with
  | hole => exact v
  | frame _ _ _ ih => exact ih (.inside v hr.1) hr.2.2

theorem keep (v : Scope a) (hr : r.valid a) (h : r.high k)
    {z : Slot} (hz : a z) (low : z.height ≤ k) : r.last a z := by
  induction r generalizing a with
  | hole => exact hz
  | frame s l r ih =>
    have le := (bounds v hz hr.1).mpr (.inl (Nat.lt_of_le_of_lt low h.1))
    exact ih (.inside v hr.1) hr.2.2 h.2 (.inl ⟨hz,le⟩)

theorem fill_valid (v : r.valid a) (e : t.valid (r.last a)) : (r.fill t).valid a := by
  induction r generalizing a with
  | hole => exact e
  | frame _ _ _ ih => exact ⟨v.1,Expression.append_valid v.2.1 (ih v.2.2 e),trivial⟩

theorem write_fill (r : Ray) (t : Expression) (d : Nat) :
    (r.fill t).write rows d = r.write d ++ t.write rows (d+r.length) := by
  induction r generalizing d with
  | hole => rfl
  | frame s l r ih =>
    have e : d+1+r.length = d+(r.length+1) := by omega
    simp only [fill,Expression.write,Expression.write_append,ih,write,length,e,List.cons_append,
      List.append_nil,List.append_assoc]

theorem length_change (r : Ray) (es : Changes) : (r.change es).length = r.length := by
  induction r generalizing es with
  | hole => rfl
  | frame _ _ _ ih => exact congrArg Nat.succ (ih _)

theorem substitute (va : Scope a) (vb : Scope b) (g : Good k delta es a b)
    (v : r.valid a) (h : r.high k) (d : Nat) :
    (r.change es).valid b ∧ (r.change es).high k ∧
    Good k delta (r.exit es) (r.last a) ((r.change es).last b) ∧
    (r.change es).write d = r.shift k delta d := by
  induction r generalizing es a b d with
  | hole => exact ⟨trivial,trivial,g,rfl⟩
  | frame s l r ih =>
    obtain ⟨hs,hl,hr⟩ := v
    obtain ⟨high,rest⟩ := h
    obtain ⟨_,m,e⟩ := g hs
    rw [if_pos high] at e
    have g' := openAt va vb hs m (Nat.le_of_lt high) e (image_level es s)
      (es := es) (fun _ q _ => g q)
    have va' := Scope.inside va hs
    have vb' := Scope.inside vb m
    obtain ⟨ll,le⟩ := Expression.substitute va' vb' g' hl (d+1)
    obtain ⟨rr,hh,last,eq⟩ := ih va' vb' g' hr rest (d+1)
    refine ⟨⟨m,ll,rr⟩,⟨?_,hh⟩,last,?_⟩
    · change k < (image es s).height
      omega
    · simp only [change,write,le,eq,shift,rows,e,image_level]

end Ray
end Projection.Binding
