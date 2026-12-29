import Cut

/-! Iteration using only visible names. The new stop is the image of
the original stop under the changes made along the copied branch. -/
namespace Projection.Binding
open Slot

namespace Segment

def nextName (s : Segment) (ss : List Slot) (z : Slot) : Slot :=
  if s.stop.point.family = 1 then s.root
  else match viaPoint z ss with
    | none => s.root
    | some u => u.next s.root.point.family

def nextStop (s : Segment) (y : Slot) : Slot :=
  if s.stop.point.family = 1 then s.stop
  else image (s.tail.exit [(s.root,y)]) s.stop

def iterate (s : Segment) (extra : Bool) (ss : List Slot) (z : Slot) : Nat → Expression
  | 0 => if extra then .call (s.nextName ss z) .zero .zero else .zero
  | n+1 =>
    let y := s.nextName ss z
    let copy := s.copy y
    copy.fill (s.iterate extra (copy.nodes.reverse ++ ss) (s.nextStop y) n)

variable {a b : Slot → Prop} {s : Segment} {w : Nat} {y z : Slot}

theorem next_eq {ss : List Slot} (p : Path ss) (v : s.usable a)
    (r : s.ready a (visible ss) w) (hz : visible ss z)
    (e : z.height = s.stop.height + w*s.delta) (hy : s.choice (visible ss) w y) :
    s.nextName ss z = y := by
  by_cases f : s.stop.point.family = 1
  · have h : s.choice (visible ss) w s.root :=
      ⟨r.2.1 _ v.2.1.1 (.inr rfl),by simp [delta,f],rfl⟩
    rw [nextName,if_pos f,unique r.1 h hy]
  · obtain ⟨u,found,rfl⟩ := (name p v r hz e hy).resolve_left (fun t => f t.1)
    rw [nextName,if_neg f,found]

theorem stop_visible (v : s.usable a) (r : s.ready a b w) (hy : s.choice b w y) :
    (s.copy y).last b (s.nextStop y) ∧
      (s.nextStop y).height = s.stop.height + (w+1)*s.delta := by
  obtain ⟨va,vs,high,stop,height,_⟩ := v
  obtain ⟨vb,keep,_⟩ := r
  by_cases f : s.stop.point.family = 1
  · have le : ∀ z, enter a s.root z → enter b s.root z := by
      rintro z (⟨m,l⟩|l)
      · exact .inl ⟨keep z m l,l⟩
      · exact .inr l
    rw [copy,nextStop,if_pos f,if_pos f]
    exact ⟨(Ray.widen vs.2.2 le).2 _ stop,by simp [delta,f]⟩
  · have g := initial va vb vs.1 hy.1 keep hy.2.1 hy.2.2
    obtain ⟨_,_,last,_⟩ := Ray.substitute (.inside va vs.1) (.inside vb hy.1) g vs.2.2 high 0
    obtain ⟨_,ok,ht⟩ := last stop
    rw [if_pos height] at ht
    rw [copy,nextStop,if_neg f,if_neg f]
    exact ⟨ok,ht⟩

theorem computes {ss : List Slot} {n : Nat} {long : Bool} {t : Expression}
    (v : s.usable a) (p : Path ss) (r : s.ready a (visible ss) w)
    (hz : visible ss z) (e : z.height = s.stop.height + w*s.delta)
    (h : s.Iterates (visible ss) w n long t) :
    s.iterate long ss z n = t := by
  induction n generalizing ss z w t with
  | zero =>
    cases h with
    | stop => rfl
    | extra hy => simp [iterate,next_eq p v r hz e hy]
  | succ n ih =>
    cases h with
    | @again _ _ _ y _ t hy rest =>
      have choice := next_eq p v r hz e hy
      obtain ⟨valid,_,_,ready⟩ := properties v r hy 0
      obtain ⟨path,eq⟩ := Ray.path p valid
      obtain ⟨ok,ht⟩ := stop_visible v r hy
      rw [←eq] at ready ok rest
      simp only [iterate,choice,ih path ready ok ht rest]

end Segment
end Projection.Binding
