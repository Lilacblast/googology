import BoardColumns

namespace Projection.Binding.Boards
open Fold

variable {M : Matrix} {i j k d x : Nat}

theorem first_iff : anc M 1 i j ↔ i < j ∧ ∀ a, i < a → a ≤ j → M 1 i < M 1 a := by
  change (i < j ∧ ∀ a, i < a → (a = j ∨ a < j) → M 1 i < M 1 a) ↔ _
  simp only [Nat.le_iff_lt_or_eq,or_comm]

theorem tree_depth {l : Expression} (h : Reads M i (l.write Slot.rows d))
    (lo : i ≤ k) (hi : k < i + (l.write Slot.rows d).length) : d ≤ M 1 k := by
  induction l generalizing i d with
  | zero => simp [Expression.write] at hi; omega
  | call s a b ha hb =>
    simp only [Expression.write,Slot.rows,cons,append] at h
    simp only [Expression.write,List.length_cons,List.length_append] at hi
    rcases h with ⟨e,_,_,_,h₁,h₂⟩
    by_cases eq : i = k
    · rw [←eq,e]; exact Nat.le_refl _
    by_cases lt : k < i+1+(a.write Slot.rows (d+1)).length
    · exact Nat.le_trans (Nat.le_succ _) (ha h₁ (by omega) lt)
    exact hb h₂ (by omega) (by omega)

theorem ray_depth {r : Ray} (h : Reads M i (r.write d))
    (lo : i ≤ k) (hi : k < i + (r.write d).length) : d ≤ M 1 k := by
  induction r generalizing i d with
  | hole => simp [Ray.write] at hi; omega
  | frame s a b ih =>
    simp only [Ray.write,Slot.rows,cons,append] at h
    simp only [Ray.write,List.length_cons,List.length_append] at hi
    rcases h with ⟨e,_,_,_,h₁,h₂⟩
    by_cases eq : i = k
    · rw [←eq,e]; exact Nat.le_refl _
    by_cases lt : k < i+1+(a.write Slot.rows (d+1)).length
    · exact Nat.le_trans (Nat.le_succ _) (tree_depth h₁ (by omega) lt)
    have z := ih (d := d+1) h₂ (by omega) (by omega)
    omega

theorem ray_start {r : Ray} (h : Reads M i (r.write d))
    (e : x = i + (r.write d).length) (u : M 1 x = d+r.length) : M 1 i = d := by
  cases r with
  | hole => simpa [Ray.write,Ray.length,e] using u
  | frame s a b => exact (cons.mp h).1

-- The left siblings of a frame cannot be ancestors of the hole.
-- For a frame on the second-row path, all later frames are strictly higher.
theorem spine {r : Ray} (h : Reads M i (r.write d))
    (e : x = i + (r.write d).length) (u : M 1 x = d+r.length) :
    (∀ a ∈ r.nodes, ∃ j, i ≤ j ∧ anc M 1 j x ∧ M 2 j = a.height) ∧
    (∀ j, i ≤ j → anc M 1 j x →
      ∃ l a b, r.nodes = l ++ a::b ∧ M 2 j = a.height ∧ M 3 j + 1 = a.point.family ∧
        (anc M 2 j x → ∀ z ∈ b, a.height < z.height)) := by
  induction r generalizing i d with
  | hole =>
    simp only [Ray.write,List.length_nil,Nat.add_zero] at e
    refine ⟨by simp [Ray.nodes],fun j lo a => ?_⟩
    have := (first_iff.mp a).1
    omega
  | frame s l r ih =>
    simp only [Ray.write,Slot.rows,cons,append] at h
    obtain ⟨m₁,m₂,m₃,_,hl,hr⟩ := h
    simp only [Ray.write,List.length_cons,List.length_append] at e
    simp only [Ray.length] at u
    let b := i+1+(l.write Slot.rows (d+1)).length
    have len : x = b+(r.write (d+1)).length := by unfold b; omega
    have last : M 1 x = d+1+r.length := by omega
    obtain ⟨hit,path⟩ := ih hr len last
    have a : anc M 1 i x := by
      apply first_iff.mpr
      refine ⟨by omega,fun k lo hi => ?_⟩
      by_cases left : k < b
      · have w := tree_depth hl (k := k) lo left
        omega
      by_cases endAt : k = x
      · rw [endAt]; omega
      have w := ray_depth hr (k := k) (Nat.le_of_not_gt left) (by unfold b at len; omega)
      omega
    refine ⟨?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|q
      · exact ⟨i,Nat.le_refl _,a,m₂⟩
      obtain ⟨k,g,t,p⟩ := hit _ q
      exact ⟨k,by omega,t,p⟩
    · intro j lo w
      by_cases eq : i = j
      · subst j
        refine ⟨[],s,r.nodes,rfl,m₂,m₃,?_⟩
        intro anc₂ z hz
        obtain ⟨k,g,t,p⟩ := hit z hz
        have step : M 2 i < M 2 k := anc₂.2 k (by omega) (.inr t)
        omega
      have ge : b ≤ j := by
        apply Nat.le_of_not_gt
        intro small
        have k := tree_depth hl (k := j) (by omega) small
        have q := (first_iff.mp w).2 b small (by omega)
        have head := ray_start hr len last
        unfold b at q
        omega
      obtain ⟨p,z,y,f,t,v,inner⟩ := path j ge w
      exact ⟨s::p,z,y,by simp [Ray.nodes,f],t,v,inner⟩

theorem byRow_skip {s z y : Slot} {a b : List Slot} {f : Nat}
    (ret : byRow f s (a ++ y::b) = some z)
    (low : z.height < y.height) (lt : y.height < s.height)
    (pre : ∀ t ∈ a, y.height < t.height) :
    f ≠ 1 ∧ f ≤ y.point.family := by
  induction a generalizing s with
  | nil =>
    have ne : y ≠ z := by intro e; subst z; omega
    simp only [List.nil_append,byRow,if_pos lt] at ret
    split at ret
    · exact False.elim (ne (Option.some.inj ret))
    · omega
  | cons t a ih =>
    have g := pre t (.head _)
    have h := fun u v => pre u (.tail _ v)
    rw [List.cons_append,byRow] at ret
    split at ret
    · split at ret
      · have e := Option.some.inj ret
        subst t
        omega
      · exact ih ret g h
    · exact ih ret lt h

theorem attach_nodes (p r : Ray) : (p.attach r).nodes = p.nodes ++ r.nodes := by
  induction p with
  | hole => rfl
  | frame a b t ih => simp [Ray.attach,Ray.nodes,ih]

theorem high_nodes {r : Ray} {z : Nat} (h : r.high z) : ∀ y ∈ r.nodes, z < y.height := by
  induction r with
  | hole => simp [Ray.nodes]
  | frame a b t ih => exact List.forall_mem_cons.mpr ⟨h.1,ih h.2⟩

-- The last column follows a complete template, whose first column
-- is the prospective root of the next copy.
structure Window (B : Board) (c : Cut) (s : Segment) (d : Nat) : Prop where
  last : B.len = c.x+1
  span : c.x = c.r + (s.source.write d).length
  read : Reads B.M c.r (s.source.write d)
  tip : Reads B.M c.x [[d+s.width,s.stop.height,s.stop.point.family]]

namespace Window
variable {B : Board} {c : Cut} {s : Segment} (w : Window B c s d)

theorem root (w : Window B c s d) :
    B.M 1 c.r = d ∧ B.M 2 c.r = s.root.height ∧ B.M 3 c.r + 1 = s.root.point.family ∧
    B.M 4 c.r = 0 := by
  have a := cons.mp w.read
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩

theorem tail (w : Window B c s d) :
    let b := c.r+1+(s.left.write Slot.rows (d+1)).length
    Reads B.M (c.r+1) (s.left.write Slot.rows (d+1)) ∧ Reads B.M b (s.tail.write (d+1)) ∧
      c.x = b + (s.tail.write (d+1)).length ∧ B.M 1 c.x = d+1+s.tail.length := by
  have a := w.read
  have e := w.span
  have t := (cons.mp w.tip).1
  simp only [Segment.source,Ray.write,Slot.rows,cons,append] at a
  simp only [Segment.source,Ray.write,List.length_cons,List.length_append] at e
  unfold Segment.width at t
  exact ⟨a.2.2.2.2.1,a.2.2.2.2.2,by omega,by omega⟩

theorem within (w : Window B c s d) (lo : c.r ≤ j) (hi : j ≤ c.x) :
    On (anc B.M 1) c.r j := by
  rcases Nat.eq_or_lt_of_le lo with eq|lt
  · exact .inl eq
  obtain ⟨hl,hr,e,t⟩ := w.tail
  have m := w.root.1
  refine .inr (first_iff.mpr ⟨lt,fun k g l => ?_⟩)
  by_cases left : k < c.r+1+(s.left.write Slot.rows (d+1)).length
  · have := tree_depth hl g left
    omega
  by_cases tip : k = c.x
  · rw [tip]; omega
  have := ray_depth hr (k := k) (Nat.le_of_not_gt left) (by omega)
  omega

theorem intermediate (w : Window B c s d) (lo : c.r < j) (path : anc B.M 1 j c.x) :
    ∃ a y b, s.tail.nodes = a ++ y::b ∧ B.M 2 j = y.height ∧
      B.M 3 j + 1 = y.point.family ∧
      (anc B.M 2 j c.x → ∀ z ∈ b, y.height < z.height) := by
  obtain ⟨hl,hr,e,t⟩ := w.tail
  apply (spine hr e t).2 j _ path
  apply Nat.le_of_not_gt
  intro small
  have l := tree_depth hl lo small
  have k := (first_iff.mp path).2 _ small (by omega)
  have r := ray_start hr e t
  omega

theorem second (w : Window B c s d) (high : s.tail.high s.root.height)
    (nz : s.root.height < s.stop.height) : anc B.M 2 c.r c.x := by
  refine ⟨(w.within (Nat.le_of_lt c.rx) (Nat.le_refl _)).resolve_left (Nat.ne_of_lt c.rx),?_⟩
  intro j lo path
  change B.M 2 c.r < B.M 2 j
  rw [w.root.2.1]
  rcases path with rfl|a
  · rwa [(cons.mp w.tip).2.1]
  obtain ⟨l,y,r,e,t,_,_⟩ := w.intermediate lo a
  rw [t]
  exact high_nodes high y (by rw [e]; simp)

theorem skipped (w : Window B c s d) {p : Ray}
    (chosen : (p.attach s.source).ancestor s.stop = some s.root)
    (high : s.tail.high s.root.height)
    (lo : c.r < j) (path : anc B.M 2 j c.x) :
    s.stop.point.family ≠ 1 ∧ s.stop.point.family ≤ B.M 3 j + 1 := by
  obtain ⟨a,y,b,e,t,v,g⟩ := w.intermediate lo path.1
  have lower := high_nodes high y (by rw [e]; simp)
  have lt := higher (u := 2) (by decide) path
  rw [t,(cons.mp w.tip).2.1] at lt
  rw [v]
  simp only [Ray.ancestor,attach_nodes,Segment.source,Ray.nodes,e,List.reverse_append,
    List.reverse_cons,List.append_assoc,List.singleton_append] at chosen
  exact byRow_skip chosen lower lt (by simpa using g path)

def row (s : Segment) : Nat := if s.stop.point.family = 1 then 2 else 3

theorem fires (w : Window B c s d) {p : Ray} {a : Slot → Prop}
    (valid : B.Valid 4 1) (good : s.usable a)
    (chosen : (p.attach s.source).ancestor s.stop = some s.root) :
    B.Fire .ordinary 4 c (row s) := by
  obtain ⟨_,_,high,_,nz,pos,fam⟩ := good
  obtain ⟨_,m,u,_,_⟩ := cons.mp w.tip
  have zero := (cons.mp w.tip).2.2.2.1
  have a₂ := w.second high nz
  have x := w.last
  have root := w.root
  unfold row
  split
  · rename_i low
    have h : 0 < B.M 2 c.x := by omega
    obtain ⟨k,par⟩ := parentExists valid.unit (by decide : 0 < 2) (by decide)
      (j := c.x) (by omega) h
    have ge := parentFirst (by decide : 0 < 2) par a₂
    have eq : c.r = k := Nat.le_antisymm ge (Nat.le_of_not_gt (fun l =>
      (w.skipped chosen high l par.1).1 low))
    refine ⟨w.last,⟨by decide,by decide,h,?_⟩,?_⟩
    · intro r l g
      rcases (show r = 3 ∨ r = 4 by omega) with rfl|rfl <;> omega
    · change Parent B.M 2 c.r c.x
      rwa [eq]
  · rename_i big
    have eq := fam.resolve_left big
    have v : B.M 3 c.x = B.M 3 c.r + 1 := by omega
    have a₃ : anc B.M 3 c.r c.x := by
      refine ⟨a₂,?_⟩
      intro j l h
      change B.M 3 c.r < B.M 3 j
      rcases h with rfl|e
      · omega
      have := (w.skipped chosen high l e).2
      omega
    refine ⟨w.last,⟨by decide,by decide,by omega,?_⟩,a₃,v⟩
    intro r l g
    rwa [show r=4 by omega]

end Window

end Projection.Binding.Boards
