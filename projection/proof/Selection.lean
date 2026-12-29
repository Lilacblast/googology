import Copies

/-! Identifying the last hole's source or first lower family. 'byName'
walks through projection points. 'byRow' reads the two last rows. -/
namespace Projection.Binding
open Slot

theorem Slot.level_pos {a : Slot → Prop} (v : Scope a) {x : Slot} (hx : a x) :
    0 < x.point.family := by
  induction v generalizing x with
  | root =>
    change x = ⟨0,.first 1⟩ at hx
    subst x
    exact Nat.zero_lt_one
  | inside _ _ ih =>
    rcases hx with h|⟨j,p,_,rfl⟩
    · exact ih h.1
    · simpa only [next,Point.family_after] using p

theorem Slot.at_zero {a : Slot → Prop} (v : Scope a) {x : Slot} (hx : a x)
    (e : x.height = 0) : x = ⟨0,.first 1⟩ := by
  induction v generalizing x with
  | root => exact hx
  | inside _ _ ih =>
    rcases hx with h|⟨j,_,_,rfl⟩
    · exact ih h.1 e
    · simp [next] at e

def byRow (j : Nat) (x : Slot) : List Slot → Option Slot
  | [] => none
  | s::ss =>
    if s.height < x.height then
      if j = 1 ∨ s.point.family < j then some s else byRow j s ss
    else byRow j x ss

def byName (j : Nat) (x : Slot) : List Slot → Option Slot
  | [] => none
  | s::ss =>
    if s.word < x.word then
      if j = 1 ∨ s.point.family < j then some s else byName j s ss
    else byName j x ss

theorem Path.agree {ss : List Slot} (v : Path ss) {x : Slot}
    (hx : visible ss x) (j : Nat) : byRow j x ss = byName j x ss := by
  induction v generalizing x with
  | root => rfl
  | @push ss s v hs ih =>
    rw [byRow,byName]
    rcases hx with ⟨h,t⟩|⟨i,_,_,rfl⟩
    · have u := (bounds v.pool h hs).mp t
      have l : ¬s.height < x.height := by omega
      have p : ¬s.word < x.word := by
        intro e
        rcases t with w|rfl
        · exact List.lt_irrefl _ (List.lt_trans w e)
        · exact List.lt_irrefl _ e
      rw [if_neg l,if_neg p,ih h]
    · rw [if_pos (show s.height < (s.next i).height from Nat.lt_succ_self _),
        if_pos (s.before_next i).2,ih hs]

theorem Path.locate {ss : List Slot} (v : Path ss) {x : Slot} (hx : visible ss x)
    (pos : 0 < x.height) {j : Nat} (pj : 0 < j) (hj : j ≤ x.point.family) :
    ∃ pre h post, ss = pre ++ h :: post ∧ byRow j x ss = some h ∧
      h.height < x.height ∧ (∀ t ∈ pre, h.height < t.height) ∧
      0 < h.point.family ∧ (j = 1 ∨ j = h.point.family+1) := by
  induction v generalizing x with
  | root =>
    change x = ⟨0,.first 1⟩ at hx
    subst x
    exact False.elim (Nat.lt_irrefl _ pos)
  | @push ss s v hs ih =>
    rw [byRow]
    rcases hx with ⟨h,t⟩|⟨i,_,hi,rfl⟩
    · have u := (bounds v.pool h hs).mp t
      rw [if_neg (show ¬s.height < x.height by omega)]
      obtain ⟨pre,b,post,eq,l,lt,earlier,hb,step⟩ := ih h pos hj
      exact ⟨s::pre,b,post,by rw [eq];rfl,l,lt,List.forall_mem_cons.mpr ⟨by omega,earlier⟩,hb,step⟩
    · have lt : s.height < (s.next i).height := Nat.lt_succ_self _
      rw [if_pos lt]
      simp only [next,Point.family_after] at hj
      by_cases stop : j = 1 ∨ s.point.family < j
      · rw [if_pos stop]
        exact ⟨[],s,ss,rfl,rfl,lt,by simp,level_pos v.pool hs,by omega⟩
      · rw [if_neg stop]
        have hpos : 0 < s.height := by
          by_cases e : s.height = 0
          · have one : s.point.family = 1 := by rw [at_zero v.pool hs e];rfl
            omega
          · omega
        obtain ⟨pre,b,post,eq,l,u,earlier,hb,step⟩ := ih hs hpos (by omega)
        exact ⟨s::pre,b,post,by rw [eq];rfl,l,Nat.lt_trans u lt,
          List.forall_mem_cons.mpr ⟨u,earlier⟩,hb,step⟩


namespace Ray

def nodes : Ray → List Slot
  | .hole => []
  | .frame s _ r => s::r.nodes

def attach (p r : Ray) :=
  match p with
  | .hole => r
  | .frame s l t => Ray.frame s l (attach t r)

theorem path {ss : List Slot} (v : Path ss) {r : Ray} (h : r.valid (visible ss)) :
    Path (r.nodes.reverse ++ ss) ∧ visible (r.nodes.reverse ++ ss) = r.last (visible ss) := by
  induction r generalizing ss with
  | hole => exact ⟨v,rfl⟩
  | frame s l r ih =>
    simpa only [nodes,List.reverse_cons,List.append_assoc,List.singleton_append,last,visible] using
      ih (.push v h.1) h.2.2

theorem separate {r : Ray} {h : Slot} {a b : List Slot} (e : r.nodes = a ++ h::b) :
    ∃ (p : Ray) (l : Expression) (t : Ray), r = p.attach (.frame h l t) ∧ t.nodes = b := by
  induction a generalizing r with
  | nil =>
    cases r with
    | hole => cases e
    | frame s l t =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      exact ⟨.hole,l,t,rfl,eq⟩
  | cons s a ih =>
    cases r with
    | hole => cases e
    | frame z u r =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      obtain ⟨p,l,t,rfl,b'⟩ := ih eq
      exact ⟨.frame z u p,l,t,rfl,b'⟩

theorem split_valid {p r : Ray} {a : Slot → Prop} (v : (p.attach r).valid a) :
    p.valid a ∧ r.valid (p.last a) := by
  induction p generalizing a with
  | hole => exact ⟨trivial,v⟩
  | frame s l p ih =>
    have q := ih (a := enter a s) v.2.2
    exact ⟨⟨v.1,v.2.1,q.1⟩,q.2⟩

theorem last_attach (p r : Ray) (a : Slot → Prop) :
    (p.attach r).last a = r.last (p.last a) := by
  induction p generalizing a with
  | hole => rfl
  | frame s l p ih => exact ih (enter a s)

theorem fill_attach (p r : Ray) (t : Expression) :
    (p.attach r).fill t = p.fill (r.fill t) := by
  induction p with
  | hole => rfl
  | frame s l p ih => simp only [attach,fill,ih]

theorem above {r : Ray} {k : Nat} (h : ∀ t ∈ r.nodes, k < t.height) : r.high k := by
  induction r with
  | hole => trivial
  | frame s _ r ih => exact ⟨h _ (.head _),ih (fun t u => h t (.tail _ u))⟩

def origin (r : Ray) (x : Slot) := byName x.point.family x r.nodes.reverse
def ancestor (r : Ray) (x : Slot) := byRow x.point.family x r.nodes.reverse

theorem select {r : Ray} (v : r.valid (visible []))
    {x : Slot} (hx : r.last (visible []) x) (pos : 0 < x.height) :
    ∃ p : Ray, ∃ s : Segment, r = p.attach s.source ∧ p.valid (visible []) ∧
      s.usable (p.last (visible [])) ∧ s.stop = x ∧
      r.origin x = some s.root ∧ r.ancestor x = some s.root := by
  have q := path .root v
  simp only [List.append_nil] at q
  have u : visible r.nodes.reverse x := q.2.symm ▸ hx
  obtain ⟨pre,h,post,e,idx,lt,earlier,hp,step⟩ :=
    q.1.locate u pos (level_pos q.1.pool u) (Nat.le_refl _)
  have forward : r.nodes = post.reverse ++ h::pre.reverse := by
    rw [← List.reverse_reverse r.nodes,e,List.reverse_append,List.reverse_cons,
        List.append_assoc,List.singleton_append]
  obtain ⟨p,l,t,eq,tail⟩ := separate forward
  let s : Segment := ⟨h,l,t,x⟩
  have vv := split_valid (p := p) (r := s.source) (a := visible []) (eq ▸ v)
  refine ⟨p,s,eq,vv.1,?_,rfl,(q.1.agree u _).symm.trans idx,idx⟩
  rw [eq,last_attach] at hx
  refine ⟨pool .root vv.1,vv.2,above ?_,hx,lt,hp,step⟩
  change ∀ z ∈ t.nodes, h.height < z.height
  rw [tail]
  simpa only [List.mem_reverse] using earlier

end Ray
end Projection.Binding
