import Displayed

/-! An executable map from columns to the arguments of the written formula.
The third field is the positive family number (the BM4 row plus one). -/
namespace Projection.Binding.Parameters

def fromHeight (h : Nat) : List Slot → Option Slot
  | [] => none
  | s::ss => if s.height < h then some s else fromHeight h ss

theorem fromHeight_eq (x : Slot) (ss : List Slot) :
    fromHeight x.height ss = viaHeight x ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [fromHeight,viaHeight,ih]

def readPoint (ss : List Slot) (h k : Nat) : Slot :=
  match fromHeight h ss with
  | none => ⟨0,.first 1⟩
  | some s => s.next k

theorem readPoint_eq {ss : List Slot} (path : Path ss) {x : Slot} (hx : visible ss x) :
    readPoint ss x.height x.point.family = x := by
  obtain ⟨eq,src⟩ := path.source hx
  rw [readPoint,fromHeight_eq,eq]
  cases e : viaPoint x ss with
  | none => rw [e] at src; exact src.symm
  | some s => rw [e] at src; exact src.symm

def readRows : Nat → Nat → List Slot → Code → Option (Expression × Code)
  | 0, _, _, _ => none
  | _+1, _, _, [] => some (.zero,[])
  | n+1, d, ss, row::rows => do
    if row.headD 0 < d then return (.zero,row::rows)
    let [level,h,k] := row | none
    if level != d then none else
      let x := readPoint ss h k
      let (a,ys) ← readRows n (d+1) (x::ss) rows
      let (r,zs) ← readRows n d ss ys
      return (.call x a r,zs)

open Expression in
theorem readRows_eq {ss : List Slot} (path : Path ss) {t : Expression}
    (h : t.valid (visible ss)) (d : Nat) (u : Code) (hu : Earlier d u)
    (n : Nat) (hn : (t.write Slot.rows d).length < n) :
    readRows n d ss (t.write Slot.rows d ++ u) = some (t,u) := by
  induction t generalizing ss d u n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      cases u with
      | nil => rfl
      | cons k r =>
        cases k with
        | nil => exact False.elim hu
        | cons i k =>
          change i < d at hu
          simp [Expression.write,readRows,hu]
  | call x a r ha hr =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Expression.write,List.length_cons,List.length_append] at hn
      have ia := ha (path.push h.1) h.2.1 (d+1) (r.write Slot.rows d ++ u)
        (Expression.finish hu r) n (by omega)
      have ir := hr path h.2.2 d u hu n (by omega)
      simp only [Expression.write,List.cons_append,List.append_assoc]
      rw [Slot.rows,readRows]
      simp [readPoint_eq path h.1,ia,ir]

def decode (c : Code) : Option Expression := do
  let (t,[]) ← readRows (c.length+1) 0 [] c | none
  return t

theorem decode_eq {t : Expression} (h : t.standardContext) : decode (matrix t) = some t := by
  have e := readRows_eq .root h 0 [] trivial _ (Nat.lt_succ_self _)
  rw [List.append_nil] at e
  simp [decode,matrix,e]

def translate (c : Code) := (decode c).map written

theorem translate_eq {t : Expression} (h : t.standardContext) :
    translate (matrix t) = some (written t) := by
  rw [translate,decode_eq h]
  rfl

theorem translate_at {b : Option Expression} (hb : admissible b) (x : Matrices b) :
    translate x.val = some (toWritten hb x).val := by
  obtain ⟨t,h,e⟩ := x.property.1.read
  rw [toWritten_at hb x h e,←e,translate_eq h.read.1]

theorem executable_order {x y : Code} (hx : Numeric x) (hy : Numeric y) :
    ∃ a b, translate x = some a ∧ translate y = some b ∧
      (x < y ↔ Sum.Less a b) ∧ (x = y ↔ a = b) := by
  let l : Matrices none := ⟨x,hx,by intro t h; contradiction⟩
  let r : Matrices none := ⟨y,hy,by intro t h; contradiction⟩
  have ad : admissible none := by intro t h; contradiction
  have w := written_segments ad
  refine ⟨_,_,translate_at ad l,translate_at ad r,w.1 l r,?_,?_⟩
  · intro e
    exact congrArg (fun m => (toWritten ad m).val) (show l = r from Subtype.ext e)
  · intro e
    exact congrArg Subtype.val (w.2.1 l r (Subtype.ext e))

#print axioms translate_at
#print axioms executable_order

end Projection.Binding.Parameters
