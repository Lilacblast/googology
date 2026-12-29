import BoardCopy

namespace Projection.Binding.Boards
open Fold

variable {B : Board} {c : Cut} {s : Segment} {d n : Nat} {u : Code}

def Filled (B : Board) (u : Code) := B.len = u.length ∧ Reads B.M 0 u

def Copied (B : Board) (n : Nat) (extra : Bool) (u : Code) :=
  ∃ c : Cut, ∃ t, B.Fire .ordinary 4 c t ∧ Reads (Fold.expand B.M c t) 0 u ∧
    u.length = c.x + n*c.width + if extra then 1 else 0

theorem Copied.covered {extra : Bool} (g : Copied B n extra u)
    (p : Reach Ordinary (.word 4 B) .limit) (v : B.Valid 4 1) : Covered u := by
  obtain ⟨c,t,f,r,l⟩ := g
  exact covered_copy p v f r (by omega)

theorem window_of (h : Filled B (u ++ (s.source.write d ++
    [[d+s.width,s.stop.height,s.stop.point.family]]))) :
    ∃ c : Cut,
      c.r = u.length ∧ Reads B.M 0 u ∧ Window B c s d := by
  obtain ⟨l,q⟩ := h
  have pos : 0 < (s.source.write d).length := by simp [Segment.source,Ray.write]
  let c : Cut := ⟨u.length,u.length+(s.source.write d).length,by omega⟩
  simp only [append,Nat.zero_add] at q
  simp only [List.length_append,List.length_cons,List.length_nil] at l
  exact ⟨c,rfl,q.1,by change B.len = u.length+(s.source.write d).length+1;omega,
    rfl,q.2.1,q.2.2⟩

theorem Window.size (w : Window B c s d) : (s.source.write d).length = c.width := by
  have := w.span
  unfold Cut.width
  omega

theorem Window.bottom (w : Window B c s d) (e : s.tail = .hole) (z : s.stop = start) :
    B.Fire .ordinary 4 c 1 := by
  obtain ⟨m,t,b,h,_⟩ := cons.mp w.tip
  have r := w.root.1
  have u : B.M 1 c.x = d+1 := by simpa [Segment.width,e,Ray.length] using m
  have y : B.M 2 c.x = 0 := by rw [z] at t;exact t
  have a : B.M 3 c.x = 0 := by
    rw [z] at b
    exact Nat.add_right_cancel b
  refine ⟨w.last,⟨by decide,by decide,by omega,?_⟩,?_,by omega⟩
  · intro i l g
    rcases (show i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl <;> assumption
  · exact (w.within (Nat.le_of_lt c.rx) (Nat.le_refl _)).resolve_left (Nat.ne_of_lt c.rx)

theorem bottom_block (f : B.Fire .ordinary 4 c 1) (a : Reads B.M c.r u)
    (size : u.length = c.width) (n : Nat) :
    Reads (Fold.expand B.M c 1) (c.start n) u := by
  have parent : Parent B.M 1 c.r c.x := f.selected
  have dz : Fold.delta B.M c 1 1 = 0 := by simp [Fold.delta,parent.2]
  apply a.copy (k := n*c.width)
  intro j lo hi u p _
  have lt : j < c.x := by
    have := c.rx
    unfold Cut.width at size
    omega
  change Fold.expand B.M c 1 u (c.pos n j) = _
  rw [Fold.expand]
  split
  · rw [show u=1 by omega]
    simp [Cut.shift,dz,c.src_pos n lo lt]
  · rw [c.src_pos n lo lt]

def side (y : Slot) (l : Expression) : Segment := ⟨y,l,.hole,start⟩

theorem side_block (y : Slot) (l : Expression) (d : Nat) :
    (side y l).source.write d = (d::y.rows)::l.write Slot.rows (d+1) := by
  simp [side,Segment.source,Ray.write]

theorem parallel_blocks {y : Slot} {l : Expression} (w : Window B c (side y l) d)
    (extra : Bool) (n k : Nat) :
    Reads (Fold.expand B.M c 1) (c.start k) (Expression.siblings y l extra d n) := by
  have size := w.size
  rw [side_block] at size
  have a (k : Nat) := bottom_block (w.bottom rfl rfl) w.read w.size k
  induction n generalizing k with
  | zero =>
    rw [Expression.siblings]
    split
    · have r := a k
      rw [side_block] at r
      exact ⟨r.1,r.2.1,trivial⟩
    · trivial
  | succ n ih =>
    have e : Expression.siblings y l extra d (n+1) =
        (side y l).source.write d ++ Expression.siblings y l extra d n := by
      rw [side_block,Expression.siblings,List.cons_append]
    rw [e,append,w.size,←c.startNext]
    exact ⟨a k,ih _⟩

theorem matrix_put (p : Outside) (t : Expression) :
    matrix (p.put t) = p.columns ++ t.write Slot.rows p.depth := by
  simp only [matrix,Outside.put,Expression.write_append,Ray.write_fill,Nat.zero_add,
    Outside.columns,List.append_assoc,Outside.depth]

theorem Window.length_nested (w : Window B c s d) (f : B.Fire .ordinary 4 c (Window.row s))
    (high : s.tail.high s.root.height) (n k : Nat) (extra : Bool) :
    (s.columns extra n k (d+(k+1)*s.width)).length = n*c.width + if extra then 1 else 0 := by
  induction n generalizing k with
  | zero => cases extra <;> simp [Segment.columns]
  | succ n ih =>
    rw [Segment.columns,List.length_append,(w.block f high (k+1)).2,
      show d+(k+1)*s.width+s.width = d+(k+1+1)*s.width by rw [Nat.succ_mul (k+1)];omega,
      ih,Nat.succ_mul];omega

theorem Window.length_side {y : Slot} {l : Expression} (w : Window B c (side y l) d)
    (n : Nat) (extra : Bool) :
    (Expression.siblings y l extra d n).length = n*c.width + if extra then 1 else 0 := by
  have size := w.size
  rw [side_block,List.length_cons] at size
  induction n with
  | zero => cases extra <;> simp [Expression.siblings]
  | succ n ih =>
    rw [Expression.siblings,List.length_cons,List.length_append,ih,Nat.succ_mul];omega

theorem nested_step {p : Outside} {s : Segment} (good : s.usable p.scope)
    (chosen : (p.before.attach s.source).ancestor s.stop = some s.root)
    (v : B.Valid 4 1) (h : Filled B (matrix (p.put (s.source.fill (.call s.stop .zero .zero)))))
    (n : Nat) (extra : Bool) :
    Copied B n extra (p.columns ++ (s.source.write p.depth ++
      s.columns extra n 0 (p.depth+s.width))) := by
  rw [matrix_put,Ray.write_fill] at h
  obtain ⟨c,a,r,w⟩ := window_of (s := s) (d := p.depth) (u := p.columns) h
  have f := w.fires v good chosen
  have bound := w.span
  rw [a] at bound
  refine ⟨c,_,f,?_,?_⟩
  · have b := w.blocks f good.2.2.1 extra n 0
    have first : c.start (0+1) = c.x := by
      have := c.rx
      simp only [Cut.start,Cut.width];omega
    rw [first,show 0+1 = 1 from rfl,Nat.one_mul] at b
    rw [append,Nat.zero_add,append,←bound,←a]
    exact ⟨r.before _ _ (by omega),w.read.before _ _ (Nat.le_of_eq w.span.symm),b⟩
  · have len := w.length_nested f good.2.2.1 n 0 extra
    rw [show 0+1 = 1 from rfl,Nat.one_mul] at len
    simp only [List.length_append,len];omega

theorem side_step {p : Outside} {y : Slot} {l : Expression}
    (h : Filled B (matrix (p.put (.call y (l.append (.call start .zero .zero)) .zero))))
    (n : Nat) (extra : Bool) :
    Copied B n extra (p.columns ++ Expression.siblings y l extra p.depth (n+1)) := by
  have a : Filled B (p.columns ++ ((side y l).source.write p.depth ++
      [[p.depth+(side y l).width,(side y l).stop.height,(side y l).stop.point.family]])) := by
    rw [side_block]
    simpa only [matrix_put,Expression.write,Expression.write_append,Slot.rows,
      List.append_nil,List.cons_append,side,Segment.width,Ray.length,Nat.zero_add] using h
  obtain ⟨c,b,r,w⟩ := window_of a
  have f := w.bottom rfl rfl
  have bound := w.span
  rw [b,side_block,List.length_cons] at bound
  refine ⟨c,_,f,?_,?_⟩
  · rw [append,Nat.zero_add,←b]
    have u := parallel_blocks w extra (n+1) 0
    rw [Cut.start0] at u
    exact ⟨r.before _ _ (by omega),u⟩
  · rw [List.length_append,w.length_side,Nat.succ_mul]
    have sz := w.size
    rw [side_block,List.length_cons] at sz
    omega

theorem step {m : Mode} {t z : Expression} {a : Code} (e : Expansion m n t z a)
    (h : Covered (matrix t)) : Covered a := by
  cases e with
  | zero => exact h
  | successor l =>
    rw [matrix,Expression.write_append] at h
    exact h.crop
  | parallel =>
    obtain ⟨B,q,v,r⟩ := h
    exact (side_step (B := B) r _ _).covered q v
  | nested _ _ _ _ _ _ _ anc _ usable _ =>
    obtain ⟨B,q,v,r⟩ := h
    exact (nested_step usable anc v r _ _).covered q v

theorem embed {a : Code} (h : Numeric a) : Covered a := by
  induction h with
  | first m n => exact covered_diagonal _
  | @step t valid prev m n ih =>
    obtain ⟨u,c,e,_,_⟩ := expand valid m n
    rw [e.computes.2]
    exact step e ih

theorem matrix_wf : WellFounded (fun a b : Matrices none => a.val < b.val) :=
  covered_wf (fun _ h => embed h)

theorem projection_wf : WellFounded (fun a b : Projections none => a.val < b.val) :=
  transfer belowTop matrix_wf

#print axioms embed
#print axioms matrix_wf
#print axioms projection_wf

end Projection.Binding.Boards
