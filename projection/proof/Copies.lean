import Template

/-! Iteration of the open argument on the right. The ordinary sequence plugs
n further copies. A final bare application gives the long variant. -/
namespace Projection.Binding

open Slot

theorem Expression.shift_zero (t : Expression) (k d : Nat) :
    t.shift k 0 d = t.write rows d := by
  induction t generalizing d with
  | zero => rfl
  | call z i r hi hr => simp [Expression.shift,Expression.write,hi,hr,rows]

theorem Ray.shift_zero (r : Ray) (k d : Nat) : r.shift k 0 d = r.write d := by
  induction r generalizing d with
  | hole => rfl
  | frame s l r ih => simp only [Ray.shift,Ray.write,Expression.shift_zero,ih,rows,Nat.add_zero]

theorem Ray.widen {a b : Slot → Prop} {r : Ray} (v : r.valid a) (ab : ∀ z, a z → b z) :
    r.valid b ∧ ∀ z, r.last a z → r.last b z := by
  induction r generalizing a b with
  | hole => exact ⟨trivial,ab⟩
  | frame s l r ih =>
    have le : ∀ z, enter a s z → enter b s z := by
      rintro z (⟨m,l⟩|l)
      · exact .inl ⟨ab _ m,l⟩
      · exact .inr l
    obtain ⟨u,w⟩ := ih v.2.2 le
    exact ⟨⟨ab _ v.1,Expression.widen v.2.1 le,u⟩,w⟩

structure Segment where
  root : Slot
  left : Expression
  tail : Ray
  stop : Slot

namespace Segment

def source (s : Segment) := Ray.frame s.root s.left s.tail
def width (s : Segment) := s.tail.length+1

def usable (s : Segment) (a : Slot → Prop) :=
  Scope a ∧ s.source.valid a ∧ s.tail.high s.root.height ∧ s.source.last a s.stop ∧
  s.root.height < s.stop.height ∧ 0 < s.root.point.family ∧
    (s.stop.point.family = 1 ∨ s.stop.point.family = s.root.point.family+1)

def delta (s : Segment) :=
  if s.stop.point.family = 1 then 0 else s.stop.height - s.root.height

def copy (s : Segment) (y : Slot) :=
  if s.stop.point.family = 1 then s.source else
    Ray.frame y (s.left.change [(s.root,y)]) (s.tail.change [(s.root,y)])

def shifted (s : Segment) (n d : Nat) :=
  [d,s.root.height+n,s.root.point.family] ::
    (s.left.shift s.root.height n (d+1) ++ s.tail.shift s.root.height n (d+1))

def ready (s : Segment) (a b : Slot → Prop) (w : Nat) :=
  Scope b ∧
  (∀ z, a z → (z.word < s.root.word ∨ z = s.root) → b z) ∧
  ∃ z, b z ∧ z.height = s.stop.height + w*s.delta ∧ z.point.family = s.stop.point.family

def choice (s : Segment) (b : Slot → Prop) (w : Nat) (y : Slot) :=
  b y ∧ y.height = s.root.height + (w+1)*s.delta ∧ y.point.family = s.root.point.family

variable {s : Segment} {a b : Slot → Prop} {w : Nat} {y : Slot}

theorem first (v : s.usable a) : s.ready a (s.source.last a) 0 := by
  obtain ⟨va,vs,high,stop,_⟩ := v
  refine ⟨Ray.pool va vs,?_,s.stop,stop,by simp,rfl⟩
  intro z hz low
  have ord := (bounds va hz vs.1).mp low
  exact Ray.keep (.inside va vs.1) vs.2.2 high (.inl ⟨hz,low⟩) (by omega)

theorem choose (v : s.usable a) (r : s.ready a b w) : ∃ y, s.choice b w y := by
  obtain ⟨_,vs,_,_,ht,ps,lev⟩ := v
  obtain ⟨vb,keep,z,hz,depth,level⟩ := r
  by_cases f : s.stop.point.family = 1
  · exact ⟨s.root,keep _ vs.1 (.inr rfl),by simp [delta,f],rfl⟩
  have inc := lev.resolve_left f
  obtain ⟨y,hy,e,l⟩ := smaller_family vb hz ps (by omega)
  refine ⟨y,hy,?_,l⟩
  rw [e,depth,Nat.succ_mul,delta,if_neg f]
  omega

theorem unique (vb : Scope b) {z : Slot} (hy : s.choice b w y) (hz : s.choice b w z) :
    y = z := by
  have m := vb.aligned hy.1 hz.1
  exact m.unique (m.equal.mp (by rw [rows,rows,hy.2.1,hz.2.1,hy.2.2,hz.2.2]))

-- For a rise, this is exactly the original opening of the lower family
-- at the source of the current hole. In the other case reuse the old root.
theorem name {ss : List Slot} (p : Path ss) {z : Slot}
    (v : s.usable a) (r : s.ready a (visible ss) w)
    (hz : visible ss z) (e : z.height = s.stop.height + w*s.delta)
    (hy : s.choice (visible ss) w y) :
    (s.stop.point.family = 1 ∧ y = s.root) ∨
    ∃ u, viaPoint z ss = some u ∧ y = u.next s.root.point.family := by
  by_cases f : s.stop.point.family = 1
  · exact .inl ⟨f,unique r.1 hy ⟨r.2.1 _ v.2.1.1 (.inr rfl),by simp [delta,f],rfl⟩⟩
  have ht := v.2.2.2.2.1
  have eq : y.height = z.height := by
    rw [hy.2.1,e,Nat.succ_mul,delta,if_neg f]
    omega
  have look := p.same_source hy.1 hz eq
  have top := (p.source hy.1).2
  rw [look] at top
  cases pos : viaPoint z ss with
  | none =>
    rw [pos] at top
    change y = ⟨0,.first 1⟩ at top
    have he : y.height = 0 := by rw [top]
    omega
  | some u =>
    rw [pos] at top
    exact .inr ⟨u,rfl,by rwa [←hy.2.2]⟩

theorem properties (v : s.usable a) (r : s.ready a b w)
    (hy : s.choice b w y) (d : Nat) :
    (s.copy y).valid b ∧ (s.copy y).length = s.width ∧
    (s.copy y).write d = s.shifted ((w+1)*s.delta) d ∧
    s.ready a ((s.copy y).last b) (w+1) := by
  obtain ⟨va,vs,high,stop,height,_⟩ := v
  obtain ⟨vb,keep,_⟩ := r
  have hx := vs.1
  have inside := Scope.inside va hx
  by_cases f : s.stop.point.family = 1
  · have le : ∀ z, enter a s.root z → enter b s.root z := by
      rintro z (⟨m,l⟩|l)
      · exact .inl ⟨keep z m l,l⟩
      · exact .inr l
    have nxt := Scope.inside vb (keep _ hx (.inr rfl))
    obtain ⟨u,t⟩ := Ray.widen vs.2.2 le
    have ok : s.source.valid b := ⟨keep _ hx (.inr rfl),Expression.widen vs.2.1 le,u⟩
    rw [copy,if_pos f]
    refine ⟨ok,rfl,?_,Ray.pool vb ok,?_,s.stop,t _ stop,by simp [delta,f],rfl⟩
    · simp only [source,Ray.write,shifted,delta,f,↓reduceIte,Nat.mul_zero,Nat.add_zero,
        Ray.shift_zero,Expression.shift_zero,rows]
    · intro z hz l
      have ord := (bounds va hz hx).mp l
      exact Ray.keep nxt u high (le _ (.inl ⟨hz,l⟩)) (by omega)
  · have next := Scope.inside vb hy.1
    have g := initial va vb hx hy.1 keep hy.2.1 hy.2.2
    obtain ⟨left,le⟩ := Expression.substitute inside next g vs.2.1 (d+1)
    obtain ⟨tail,above,last,eq⟩ := Ray.substitute inside next g vs.2.2 high (d+1)
    obtain ⟨_,z,hz⟩ := last stop
    rw [if_pos height] at hz
    rw [copy,if_neg f]
    refine ⟨⟨hy.1,left,tail⟩,?_,?_,Ray.pool (a := enter b y) next tail,?_,_,z,hz,image_level _ _⟩
    · simp only [Ray.length,Ray.length_change,width]
    · simp only [Ray.write,shifted,rows,hy.2.1,hy.2.2,le,eq]
    · intro u hu lu
      have ord := (bounds va hu hx).mp lu
      have both := keep u hu lu
      have bound : u.word < y.word ∨ u = y := by
        apply (bounds vb both hy.1).mpr
        rw [hy.2.1,hy.2.2]
        omega
      exact Ray.keep next tail above (.inl ⟨both,bound⟩) (by omega)

-- The right side is written in columns, with the displacement w*delta
-- on the second row. The first row is the current bracket depth d.
def columns (s : Segment) (extra : Bool) (n w d : Nat) : List (List Nat) :=
  match n with
  | 0 => if extra then [[d,s.root.height+(w+1)*s.delta,s.root.point.family]] else []
  | n+1 => s.shifted ((w+1)*s.delta) d ++ s.columns extra n (w+1) (d+s.width)

inductive Iterates (s : Segment) : (Slot → Prop) → Nat → Nat → Bool → Expression → Prop
  | stop {b : Slot → Prop} {w : Nat} : Iterates s b w 0 false .zero
  | extra {b : Slot → Prop} {w : Nat} {y : Slot} : s.choice b w y → Iterates s b w 0 true (.call y .zero .zero)
  | again {b : Slot → Prop} {w n : Nat} {y : Slot} {long : Bool} {t : Expression} : s.choice b w y →
      Iterates s ((s.copy y).last b) (w+1) n long t →
      Iterates s b w (n+1) long ((s.copy y).fill t)

theorem total (v : s.usable a) (r : s.ready a b w) (n : Nat) (extra : Bool) :
    ∃ t, s.Iterates b w n extra t := by
  induction n generalizing b w with
  | zero =>
    cases extra with
    | false => exact ⟨_,.stop⟩
    | true =>
      obtain ⟨_,e⟩ := choose v r
      exact ⟨_,.extra e⟩
  | succ n ih =>
    obtain ⟨_,e⟩ := choose v r
    obtain ⟨_,t⟩ := ih (properties v r e 0).2.2.2
    exact ⟨_,.again e t⟩

theorem expansion (v : s.usable a) (r : s.ready a b w)
    {n : Nat} {extra : Bool} {t : Expression} (h : s.Iterates b w n extra t) (d : Nat) :
    t.valid b ∧ t.write rows d = s.columns extra n w d := by
  induction h generalizing d with
  | stop => exact ⟨trivial,rfl⟩
  | extra e =>
    refine ⟨⟨e.1,trivial,trivial⟩,?_⟩
    simp [Expression.write,rows,e.2.1,e.2.2,columns]
  | again e _ ih =>
    obtain ⟨ok,width,step,q⟩ := properties v r e d
    obtain ⟨h,he⟩ := ih q (d+s.width)
    exact ⟨Ray.fill_valid ok h,by rw [Ray.write_fill,width,step,he,columns]⟩

theorem fundamental (v : s.usable a) (n d : Nat) (extra : Bool) :
    ∃ t, s.Iterates (s.source.last a) 0 n extra t ∧ (s.source.fill t).valid a ∧
      (s.source.fill t).write rows d = s.source.write d ++ s.columns extra n 0 (d+s.width) := by
  have init := first v
  obtain ⟨t,h⟩ := total v init n extra
  obtain ⟨ok,e⟩ := expansion v init h (d+s.width)
  refine ⟨t,h,Ray.fill_valid v.2.1 ok,?_⟩
  rw [Ray.write_fill,show s.source.length = s.width from rfl,e]

end Segment
end Projection.Binding
