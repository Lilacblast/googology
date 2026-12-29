import Selection

/-! All rightmost cuts in the projected syntax, with a separate reading of
the resulting list of columns. The last coordinate is still one-based. -/
namespace Projection.Binding
open Slot

inductive Mode where
  | normal | long | short

def count (m : Mode) (n : Nat) (single : Bool) : Nat × Bool :=
  match m, n, single with
  | .long, n, _ => (n,true)
  | .short, n+1, false => (n,n == 0)
  | _, n, _ => (n,false)

def single : Expression → Ray → Bool
  | .zero,.hole => true
  | _,_ => false

namespace Expression

theorem rightmost {a : Slot → Prop} {t : Expression}
    (v : t.valid a) (ne : t ≠ .zero) :
    ∃ (l : Expression) (r : Ray) (x : Slot),
      t = l.append (r.fill (.call x .zero .zero)) ∧
      l.valid a ∧ r.valid a ∧ r.last a x := by
  induction t generalizing a with
  | zero => exact False.elim (ne rfl)
  | call s i rest hi hr =>
    obtain ⟨hs,vi,vr⟩ := v
    by_cases tail : rest = .zero
    · subst rest
      by_cases leaf : i = .zero
      · subst i
        exact ⟨.zero,.hole,s,rfl,trivial,trivial,hs⟩
      obtain ⟨l,r,x,e,u,p,q⟩ := hi vi leaf
      exact ⟨.zero,.frame s l r,x,by rw [e];rfl,trivial,⟨hs,u,p⟩,q⟩
    obtain ⟨l,r,x,e,u,p,q⟩ := hr vr tail
    exact ⟨.call s i l,r,x,by rw [e];rfl,⟨hs,vi,u⟩,p,q⟩

def repeatAt (x : Slot) (l : Expression) (extra : Bool) : Nat → Expression
  | 0 => if extra then .call x .zero .zero else .zero
  | n+1 => .call x l (repeatAt x l extra n)

def siblings (x : Slot) (l : Expression) (extra : Bool) (d : Nat) : Nat → List (List Nat)
  | 0 => if extra then [d::x.rows] else []
  | n+1 => (d::x.rows)::(l.write rows (d+1) ++ siblings x l extra d n)

theorem parallel {a : Slot → Prop} {x : Slot} {l : Expression} (hx : a x)
    (hl : l.valid (enter a x)) (extra : Bool) (d n : Nat) :
    (repeatAt x l extra n).valid a ∧
    (repeatAt x l extra n).write rows d = siblings x l extra d n := by
  induction n with
  | zero => cases extra <;> simp [repeatAt,siblings,write,valid,hx]
  | succ n ih => exact ⟨⟨hx,hl,ih.1⟩,by rw [repeatAt,write,ih.2,siblings]⟩

end Expression

theorem Ray.final_frame {r : Ray} (ne : r ≠ .hole) :
    ∃ (p : Ray) (x : Slot) (l : Expression), r = p.attach (.frame x l .hole) := by
  induction r with
  | hole => exact False.elim (ne rfl)
  | frame s l r ih =>
    by_cases last : r = .hole
    · exact ⟨.hole,s,l,by rw [last];rfl⟩
    obtain ⟨p,x,u,e⟩ := ih last
    exact ⟨.frame s l p,x,u,by rw [e];rfl⟩

structure Outside where
  left : Expression
  before : Ray

namespace Outside

def put (p : Outside) (t : Expression) := p.left.append (p.before.fill t)
def valid (p : Outside) := p.left.standardContext ∧ p.before.valid (visible [])
def scope (p : Outside) := p.before.last (visible [])
def depth (p : Outside) := p.before.length
def columns (p : Outside) := p.left.write rows 0 ++ p.before.write 0

theorem result {p : Outside} {t : Expression} (h : p.valid) (v : t.valid p.scope) :
    (p.put t).standardContext ∧ (p.put t).write rows 0 = p.columns ++ t.write rows p.depth := by
  exact ⟨Expression.append_valid h.1 (Ray.fill_valid h.2 v),by
    simp only [put,Expression.write_append,Ray.write_fill,Nat.zero_add,columns,
      List.append_assoc,depth]⟩

end Outside

def start : Slot := ⟨0,.first 1⟩

-- Both readings use the very same cut. No precomputed row is used
-- to construct the name of the next projection in a template.
inductive Expansion (m : Mode) (n : Nat) :
    Expression → Expression → List (List Nat) → Prop
  | zero : Expansion m n .zero .zero []
  | successor (l : Expression) :
      Expansion m n (l.append (.call start .zero .zero)) l (l.write rows 0)
  | parallel (p : Outside) (x : Slot) (l : Expression) (j : Nat) (long : Bool)
      (idx : count m n (single l .hole) = (j,long)) :
      Expansion m n (p.put (.call x (l.append (.call start .zero .zero)) .zero))
        (p.put (Expression.repeatAt x l long (j+1)))
        (p.columns ++ Expression.siblings x l long p.depth (j+1))
  | nested (p : Outside) (s : Segment) (j : Nat) (long : Bool) (t : Expression)
      (idx : count m n (single s.left s.tail) = (j,long))
      (origin : (p.before.attach s.source).origin s.stop = some s.root)
      (ancestor : (p.before.attach s.source).ancestor s.stop = some s.root)
      (outside : p.valid) (usable : s.usable p.scope)
      (iter : s.Iterates (s.source.last p.scope) 0 j long t) :
      Expansion m n (p.put (s.source.fill (.call s.stop .zero .zero)))
        (p.put (s.source.fill t))
        (p.columns ++ (s.source.write p.depth ++ s.columns long j 0 (p.depth+s.width)))

theorem expand {t : Expression} (v : t.standardContext) (m : Mode) (n : Nat) :
    ∃ u cols, Expansion m n t u cols ∧ u.standardContext ∧ u.write rows 0 = cols := by
  by_cases empty : t = .zero
  · subst t
    exact ⟨_,_,.zero,trivial,rfl⟩
  obtain ⟨l,r,x,e,vl,vr,hx⟩ := Expression.rightmost v empty
  by_cases low : x.height = 0
  · have first := at_zero (Ray.pool .root vr) hx low
    change x = start at first
    subst x
    by_cases root : r = .hole
    · subst r
      rw [e]
      exact ⟨_,_,.successor l,vl,rfl⟩
    obtain ⟨b,s,left,rfl⟩ := Ray.final_frame root
    obtain ⟨vb,vs⟩ := Ray.split_valid vr
    let p : Outside := ⟨l,b⟩
    obtain ⟨j,long,cut⟩ : ∃ j long, count m n (single left .hole) = (j,long) :=
      ⟨_,_,rfl⟩
    obtain ⟨ok,write⟩ := Expression.parallel vs.1 vs.2.1 long p.depth (j+1)
    obtain ⟨out,cols⟩ := Outside.result (p := p) ⟨vl,vb⟩ ok
    rw [e,Ray.fill_attach]
    exact ⟨_,_,.parallel p s left j long cut,out,cols.trans (by rw [write])⟩
  obtain ⟨b,s,rfl,vb,vs,rfl,orig,anc⟩ := Ray.select vr hx (Nat.pos_of_ne_zero low)
  let p : Outside := ⟨l,b⟩
  obtain ⟨j,long,cut⟩ : ∃ j long, count m n (single s.left s.tail) = (j,long) :=
    ⟨_,_,rfl⟩
  obtain ⟨u,iter,ok,write⟩ := Segment.fundamental vs j p.depth long
  obtain ⟨out,cols⟩ := Outside.result (p := p) ⟨vl,vb⟩ ok
  rw [e,Ray.fill_attach]
  exact ⟨_,_,.nested p s j long u cut orig anc ⟨vl,vb⟩ vs iter,out,cols.trans (by rw [write])⟩

def first (d : Nat) : Slot := ⟨d,.first (d+1)⟩

def diagonal (d : Nat) : Nat → Expression
  | 0 => .call (first d) .zero .zero
  | n+1 => .call (first d) (diagonal (d+1) n) .zero

def diagonalRows (d : Nat) : Nat → List (List Nat)
  | 0 => [[d,d,d+1]]
  | n+1 => [d,d,d+1] :: diagonalRows (d+1) n

theorem diagonal_valid {a : Slot → Prop} {d : Nat} (start : a (first d)) (n : Nat) :
    (diagonal d n).valid a := by
  induction n generalizing a d with
  | zero => exact ⟨start,trivial,trivial⟩
  | succ n ih =>
    have u : first (d+1) = (first d).next (d+2) := by
      simp only [first,next,Point.after,if_pos (Nat.lt_succ_self (d+1))]
    exact ⟨start,ih (a := enter a (first d)) (.inr ⟨d+2,by omega,Nat.le_refl _,u⟩),trivial⟩

theorem diagonal_read (d n : Nat) : (diagonal d n).write rows d = diagonalRows d n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [diagonal,Expression.write,ih,List.append_nil,diagonalRows,rows,first,Point.family]

def topIndex (m : Mode) (n : Nat) :=
  match m with
  | .long => n+1
  | _ => n

theorem top (m : Mode) (n : Nat) :
    (diagonal 0 (topIndex m n)).standardContext ∧
    (diagonal 0 (topIndex m n)).write rows 0 = diagonalRows 0 (topIndex m n) :=
  ⟨diagonal_valid (show visible [] (first 0) from rfl) _,diagonal_read _ _⟩

end Projection.Binding
