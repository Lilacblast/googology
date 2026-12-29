import Iteration

/-! Executable steps. The projection procedure selects by point name and
rebinds individual occurrences. The numeric procedure selects by height
and family and writes the row displacements. Both use bracket structure. -/
namespace Projection.Binding
open Slot

def selectName (r : Ray) (x : Slot) : Slot → Bool :=
  if x.word == start.word then fun _ => true
  else match r.origin x with
    | none => fun _ => false
    | some s => fun y => y.word == s.word

def selectRow (r : Ray) (x : Slot) : Slot → Bool :=
  if x.height == 0 then fun _ => true
  else match r.ancestor x with
    | none => fun _ => false
    | some s => fun y => y.height == s.height

def projectionStep (m : Mode) (n : Nat) (t : Expression) : Expression :=
  match t.focus with
  | none => .zero
  | some (l,r,x) =>
    match r.split (selectName r x) with
    | none => l
    | some (before,s,i,tail) =>
      let p : Outside := ⟨l,before⟩
      let (j,long) := count m n (single i tail)
      if x.word == start.word then p.put (.repeatAt s i long (j+1)) else
        let seg : Segment := ⟨s,i,tail,x⟩
        p.put (seg.source.fill (seg.iterate long r.nodes.reverse x j))

def matrixStep (m : Mode) (n : Nat) (t : Expression) : List (List Nat) :=
  match t.focus with
  | none => []
  | some (l,r,x) =>
    match r.split (selectRow r x) with
    | none => l.write rows 0
    | some (before,s,i,tail) =>
      let p : Outside := ⟨l,before⟩
      let (j,long) := count m n (single i tail)
      if x.height == 0 then p.columns ++ Expression.siblings s i long p.depth (j+1) else
        let seg : Segment := ⟨s,i,tail,x⟩
        p.columns ++ (seg.source.write p.depth ++ seg.columns long j 0 (p.depth + seg.width))

theorem Outside.focus (p : Outside) (r : Ray) (x : Slot) :
    (p.put (r.fill (.call x .zero .zero))).focus =
      some (p.left,p.before.attach r,x) := by
  rw [Outside.put,←Ray.fill_attach,Expression.focus_fill]

theorem Expansion.computes {m : Mode} {n : Nat} {t u : Expression} {cols : List (List Nat)}
    (e : Expansion m n t u cols) :
    projectionStep m n t = u ∧ matrixStep m n t = cols := by
  cases e with
  | zero => exact ⟨rfl,rfl⟩
  | successor =>
    have focus := Expression.focus_fill u .hole start
    simp only [Ray.fill] at focus
    simp only [projectionStep,matrixStep,focus,Ray.split,and_self]
  | parallel p s l j long idx =>
    have focus := p.focus (.frame s l .hole) start
    simp only [Ray.fill] at focus
    have found := Ray.find_last (fun _ => true) (s := s) (r := .hole) p.before l rfl rfl
    have first : start.height = 0 := rfl
    simp only [projectionStep,matrixStep,focus,selectRow,selectName,first,beq_self_eq_true,
      ↓reduceIte,found,idx]
    exact ⟨trivial,trivial⟩
  | nested p s j long t idx origin ancestor outside usable iter =>
    let r := p.before.attach s.source
    have full : r.valid (visible []) := by
      have gen {a : Slot → Prop} {q u : Ray} (v : q.valid a) (h : u.valid (q.last a)) :
          (q.attach u).valid a := by
        induction q generalizing a with
        | hole => exact h
        | frame x l q ih => exact ⟨v.1,v.2.1,ih v.2.2 h⟩
      exact gen outside.2 usable.2.1
    obtain ⟨path,eq⟩ := Ray.path .root full
    simp only [List.append_nil] at path eq
    rw [show r = p.before.attach s.source from rfl,Ray.last_attach] at eq
    change visible r.nodes.reverse = s.source.last p.scope at eq
    have stop := usable.2.2.2.1
    have init := Segment.first usable
    rw [←eq] at iter stop init
    have height := usable.2.2.2.2.1
    have computation := Segment.computes usable path init stop (by simp) iter
    have notZero : s.stop.height ≠ 0 := by omega
    have notStart : s.stop.word ≠ start.word :=
      fun e => notZero ((root_word path.pool stop).mp e)
    have high := usable.2.2.1
    have root := usable.2.1.1
    have ns := Ray.skip_name (.inside usable.1 root) (.inl ⟨root,.inr rfl⟩)
      usable.2.1.2.2 high
    have foundN := Ray.find_last _ (s := s.root) p.before s.left (by simp) ns
    have foundM := Ray.find_last _ (s := s.root) p.before s.left (by simp) (Ray.skip_height high)
    have focus := p.focus s.source s.stop
    change (p.put (s.source.fill (.call s.stop .zero .zero))).focus = some (p.left,r,s.stop) at focus
    change r.origin s.stop = some s.root at origin
    change r.ancestor s.stop = some s.root at ancestor
    change r.split _ = _ at foundN foundM
    simp only [projectionStep,matrixStep,focus,selectName,selectRow,
      beq_iff_eq,notStart,notZero,↓reduceIte,origin,ancestor,foundN,foundM,idx]
    exact ⟨congrArg (fun z => p.put (s.source.fill z)) computation,trivial⟩

theorem commute {t : Expression} (h : t.standardContext) (m : Mode) (n : Nat) :
    (projectionStep m n t).standardContext ∧
      (projectionStep m n t).write rows 0 = matrixStep m n t := by
  obtain ⟨u,cols,e,v,agree⟩ := expand h m n
  rw [e.computes.1,e.computes.2]
  exact ⟨v,agree⟩

end Projection.Binding
