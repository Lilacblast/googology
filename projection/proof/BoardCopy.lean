import BoardAncestors

namespace Projection.Binding.Boards
open Fold

variable {M N : Matrix} {c : Cut} {i j k d n v b : Nat}

-- Only the ancestors between the root and the current position matter.
-- The current depth is supplied separately at the end of a subtree.
def Active (M : Matrix) (c : Cut) (i d : Nat) :=
  ∀ k, c.r < k → k < i → M 1 k < d →
    (∀ a, k < a → a < i → M 1 k < M 1 a) → M 2 c.r < M 2 k

theorem after_left (le : i ≤ j) (ge : ∀ a, i ≤ a → a < j → d ≤ M 1 a) :
    Active M c j d ↔ Active M c i d := by
  constructor
  · intro h k p q l s
    refine h k p (by omega) l ?_
    intro a g t
    by_cases r : a < i
    · exact s a g r
    exact Nat.lt_of_lt_of_le l (ge a (by omega) t)
  · intro h k p q l s
    have t : k < i := Nat.lt_of_not_ge (fun m => Nat.not_le.mpr l (ge k m q))
    exact h k p t l (fun a f e => s a f (by omega))

theorem inside (lo : c.r < i) (depth : M 1 i = d) :
    Active M c (i+1) (d+1) ↔ Active M c i d ∧ M 2 c.r < M 2 i := by
  constructor
  · intro g
    refine ⟨?_,g i lo (by omega) (by omega) (by intros; omega)⟩
    intro k p q l s
    refine g k p (by omega) (by omega) ?_
    intro a f e
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with u|rfl
    · exact s a f u
    · omega
  · rintro ⟨act,above⟩ k p q l s
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ q) with u|rfl
    · have r := s i u (by omega)
      exact act k p u (by omega) (fun a t w => s a t (by omega))
    · exact above

theorem second_iff (a : anc M 1 c.r i) (depth : M 1 i = d) :
    On (anc M 2) c.r i ↔ Active M c i d ∧ M 2 c.r < M 2 i := by
  have ne := Nat.ne_of_lt ((first_iff.mp a).1)
  constructor
  · intro h
    have p := h.resolve_left ne
    refine ⟨?_,higher (by decide : 0 < 2) p⟩
    intro k g lt l step
    apply p.2 k g
    refine .inr (first_iff.mpr ⟨lt,fun j r s => ?_⟩)
    rcases Nat.lt_or_eq_of_le s with q|rfl
    · exact step j r q
    · omega
  · rintro ⟨e,g⟩
    refine .inr ⟨a,?_⟩
    intro k u v
    rcases v with rfl|p
    · exact g
    have t := first_iff.mp p
    exact e k u t.1 (by rw [←depth];exact higher (by decide : 0 < 1) p)
      (fun a b h => t.2 _ b (Nat.le_of_lt h))

structure Move (M N : Matrix) (c : Cut) (k d v : Nat) : Prop where
  first : ∀ i, c.r ≤ i → i < c.x → N 1 (i+k) = M 1 i + d
  second : ∀ i, c.r ≤ i → i < c.x →
    (On (anc M 2) c.r i → N 2 (i+k) = M 2 i + v) ∧
    (¬On (anc M 2) c.r i → N 2 (i+k) = M 2 i)
  third : ∀ i, c.r ≤ i → i < c.x → N 3 (i+k) = M 3 i
  fourth : ∀ i, c.r ≤ i → i < c.x → N 4 (i+k) = M 4 i
  tree : ∀ i, c.r < i → i < c.x → anc M 1 c.r i

namespace Move
variable {g : Nat}

theorem expr {l : Expression} (move : Move M N c k g v)
    (read : Reads M i (l.write Slot.rows d)) (lo : c.r < i)
    (hi : i+(l.write Slot.rows d).length ≤ c.x)
    (shift : (Active M c i d ∧ b = v) ∨ (¬Active M c i d ∧ b = 0)) :
    Reads N (i+k) (l.shift (M 2 c.r) b (d+g)) ∧
    (l.shift (M 2 c.r) b (d+g)).length = (l.write Slot.rows d).length := by
  induction l generalizing i d b with
  | zero => exact ⟨trivial,rfl⟩
  | call s l r left right =>
    simp only [Expression.write,Slot.rows,cons,append] at read
    obtain ⟨a,u,w,z,lh,rh⟩ := read
    simp only [Expression.write,List.length_cons,List.length_append] at hi
    have lt : i < c.x := by omega
    have h := Nat.le_of_lt lo
    have hd := move.first i h lt
    have hs := move.second i h lt
    have hf := move.third i h lt
    have hz := move.fourth i h lt
    have e := second_iff (move.tree _ lo lt) a
    rw [u] at e
    have under := inside lo a
    rw [u] at under
    have sibling : Active M c (i+1+(l.write Slot.rows (d+1)).length) d ↔ Active M c i d := by
      apply after_left (by omega)
      intro j f p
      rcases Nat.eq_or_lt_of_le f with rfl|q
      · omega
      have := tree_depth lh q p
      omega
    obtain ⟨rs,rl⟩ := right (b := b) rh (by omega) (by omega) (by rwa [sibling])
    have index : i+k+1 = i+1+k := by omega
    have dep : d+g+1 = d+1+g := by omega
    rw [Expression.shift]
    split
    · rename_i high
      have eq : N 2 (i+k) = s.height+b := by
        rcases shift with ⟨act,rfl⟩|⟨no,rfl⟩
        · exact (hs.1 (e.mpr ⟨act,high⟩)).trans (by rw [u])
        · exact (hs.2 (fun t => no (e.mp t).1)).trans u
      obtain ⟨ls,ll⟩ := left (b := b) lh (by omega) (by omega) (by simpa only [under,high,and_true] using shift)
      simp only [cons,append,Expression.write,List.length_cons,List.length_append,
        index,dep,hd,a,eq,hf,w,hz,z,ls,ll,rl]
      rw [show i+1+k+(l.write Slot.rows (d+1)).length =
        i+1+(l.write Slot.rows (d+1)).length+k by omega]
      simp only [rs,and_self]
    · rename_i low
      have eq := (hs.2 (fun t => low (e.mp t).2)).trans u
      obtain ⟨ls,ll⟩ := left (b := 0) lh (by omega) (by omega)
        (.inr ⟨fun h => low (under.mp h).2,rfl⟩)
      rw [Expression.shift_zero] at ls ll
      simp only [cons,append,Expression.write,List.length_cons,List.length_append,
        index,dep,hd,a,eq,hf,w,hz,z,ls,ll,rl]
      rw [show i+1+k+(l.write Slot.rows (d+1)).length =
        i+1+(l.write Slot.rows (d+1)).length+k by omega]
      simp only [rs,and_self]

theorem ray {r : Ray} (move : Move M N c k g v) (read : Reads M i (r.write d))
    (lo : c.r ≤ i) (hi : i+(r.write d).length ≤ c.x)
    (spine : match r with
      | .hole => True
      | .frame s _ t => (c.r = i ∨ (Active M c i d ∧ M 2 c.r < s.height)) ∧
          t.high (M 2 c.r)) :
    Reads N (i+k) (r.shift (M 2 c.r) v (d+g)) ∧
    (r.shift (M 2 c.r) v (d+g)).length = (r.write d).length := by
  induction r generalizing i d with
  | hole => exact ⟨trivial,rfl⟩
  | frame s l r ih =>
    obtain ⟨atRoot,high⟩ := spine
    simp only [Ray.write,Slot.rows,cons,append] at read
    obtain ⟨a,u,w,z,lh,rh⟩ := read
    simp only [Ray.write,List.length_cons,List.length_append] at hi
    have lt : i < c.x := by omega
    have good : On (anc M 2) c.r i ∧ Active M c (i+1) (d+1) := by
      rcases atRoot with e|⟨live,gt⟩
      · exact ⟨.inl e,fun _ _ _ => by omega⟩
      have p : c.r < i := by rw [←u] at gt; apply Nat.lt_of_le_of_ne lo; intro eq; rw [eq] at gt; omega
      have act : Active M c i d ∧ M 2 c.r < M 2 i := ⟨live,by rwa [u]⟩
      exact ⟨(second_iff (move.tree _ p lt) a).mpr act,(inside p a).mpr act⟩
    have hd := move.first i lo lt
    have hs := (move.second i lo lt).1 good.1
    have hf := move.third i lo lt
    have hz := move.fourth i lo lt
    obtain ⟨ls,ll⟩ := move.expr (b := v) lh (by omega) (by omega) (.inl ⟨good.2,rfl⟩)
    have next : Active M c (i+1+(l.write Slot.rows (d+1)).length) (d+1) :=
      (after_left (by omega) (fun _ q t => tree_depth lh q t)).mpr good.2
    obtain ⟨rs,rl⟩ := ih rh (by omega) (by omega) (by
      cases r with
      | hole => trivial
      | frame y b t => exact ⟨.inr ⟨next,high.1⟩,high.2⟩)
    have index : i+k+1 = i+1+k := by omega
    have dep : d+g+1 = d+1+g := by omega
    simp only [Ray.shift,cons,append,Ray.write,List.length_cons,List.length_append,
      index,dep,hd,a,hs,u,hf,w,hz,z,ls,ll,rl]
    rw [show i+1+k+(l.write Slot.rows (d+1)).length =
      i+1+(l.write Slot.rows (d+1)).length+k by omega]
    simp only [rs,and_self]

end Move

namespace Window
variable {B : Board} {s : Segment} {d : Nat}

theorem moves (w : Window B c s d)
    (f : B.Fire .ordinary 4 c (row s)) (n : Nat) :
    Move B.M (Fold.expand B.M c (row s)) c (n*c.width) (n*s.width) (n*s.delta) := by
  have range : row s = 2 ∨ row s = 3 := by unfold row; split <;> simp
  have a : Fold.delta B.M c (row s) 1 = s.width := by
    rw [Fold.delta,if_neg (show 1 ≠ row s by omega),Nat.sub_zero,w.root.1,(cons.mp w.tip).1]
    omega
  have p : Parent B.M (row s) c.r c.x := f.selected
  have b : Fold.delta B.M c (row s) 2 = s.delta := by
    unfold Fold.delta Segment.delta
    by_cases low : s.stop.point.family = 1
    · have eq : row s = 2 := by simp [row,low]
      rw [eq] at p ⊢
      rw [if_pos low,if_pos rfl,p.2]
      omega
    · have eq : row s = 3 := by simp [row,low]
      rw [if_neg low,eq,if_neg (show 2 ≠ 3 by decide),w.root.2.1,(cons.mp w.tip).2.1,Nat.sub_zero]
  constructor
  · intro j lo hi
    have src := c.src_pos n lo hi
    have on : On (anc B.M 1) c.r (c.src (c.pos n j)) :=
      src.symm ▸ w.within lo (Nat.le_of_lt hi)
    change Fold.expand B.M c (row s) 1 (c.pos n j) = _
    rw [expand_value _ _ _ _ _ (by decide) (by omega) on,src,c.block_pos n lo hi,a]
  · intro j lo hi
    change (On (anc B.M 2) c.r j → Fold.expand B.M c (row s) 2 (c.pos n j) = _) ∧
      (¬On (anc B.M 2) c.r j → Fold.expand B.M c (row s) 2 (c.pos n j) = _)
    rw [Fold.expand,if_pos (show 2 ≤ row s by omega),Cut.shift,b,c.src_pos n lo hi,
      c.block_pos n lo hi]
    constructor
    · intro on
      rw [if_pos (show c.follows (anc B.M (2-1)) (B.M 2) j from on)]
    · intro off
      rw [if_neg (show ¬c.follows (anc B.M (2-1)) (B.M 2) j from off),Nat.add_zero]
  · intro j lo hi
    change Fold.expand B.M c (row s) 3 (c.pos n j) = _
    rw [Fold.expand]
    split
    · have eq : row s = 3 := by omega
      rw [eq] at p ⊢
      have dz : Fold.delta B.M c 3 3 = 0 := by simp [Fold.delta,p.2]
      simp [Cut.shift,dz,c.src_pos n lo hi]
    · rw [c.src_pos n lo hi]
  · intro j lo hi
    change Fold.expand B.M c (row s) 4 (c.pos n j) = _
    rw [Fold.expand,if_neg (show ¬4 ≤ row s by omega),c.src_pos n lo hi]
  · intro j lo hi
    exact (w.within (Nat.le_of_lt lo) (Nat.le_of_lt hi)).resolve_left (Nat.ne_of_lt lo)

theorem block (w : Window B c s d) (f : B.Fire .ordinary 4 c (row s))
    (high : s.tail.high s.root.height) (n : Nat) :
    Reads (Fold.expand B.M c (row s)) (c.start n)
      (s.shifted (n*s.delta) (d+n*s.width)) ∧
    (s.shifted (n*s.delta) (d+n*s.width)).length = c.width := by
  have p := (w.moves f n).ray w.read (Nat.le_refl _) (Nat.le_of_eq w.span.symm) (by
    unfold Segment.source
    exact ⟨.inl rfl,by rwa [w.root.2.1]⟩)
  rw [w.root.2.1] at p
  have e : (s.source.write d).length = c.width := by
    have h := w.span
    unfold Cut.width
    omega
  exact ⟨p.1,p.2.trans e⟩

theorem blocks (w : Window B c s d) (f : B.Fire .ordinary 4 c (row s))
    (high : s.tail.high s.root.height) (extra : Bool) (n k : Nat) :
    Reads (Fold.expand B.M c (row s)) (c.start (k+1))
      (s.columns extra n k (d+(k+1)*s.width)) := by
  induction n generalizing k with
  | zero =>
    rw [Segment.columns]
    split
    · have h := (w.block f high (k+1)).1
      have h' := cons.mp h
      exact cons.mpr ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1,trivial⟩
    · trivial
  | succ n ih =>
    have e := w.block f high (k+1)
    rw [Segment.columns,append,e.2,←c.startNext,show d+(k+1)*s.width+s.width =
      d+(k+1+1)*s.width by rw [Nat.succ_mul (k+1)];omega]
    exact ⟨e.1,ih (k+1)⟩

end Window

theorem covered_copy {B : Board} {t : Nat} {a : Code}
    (p : Reach Ordinary (.word 4 B) .limit) (v : B.Valid 4 1)
    (f : B.Fire .ordinary 4 c t) (h : Reads (Fold.expand B.M c t) 0 a)
    (size : c.x ≤ a.length) : Covered a := by
  rcases Nat.eq_or_lt_of_le size with eq|lt
  · have step : Board.Hop .ordinary 4 (B.take a.length) B := .trim (by rw [f.last,eq];omega)
    refine ⟨_,reach_hop step p,step.valid v,rfl,?_⟩
    exact h.copy (k := 0) (fun i _ l j _ _ => (expand_stays _ _ _ _ _ (by omega)).symm)
  · have step : Board.Hop .ordinary 4 (B.copy c t a.length) B := .pos f lt
    exact ⟨_,reach_hop step p,step.valid v,rfl,h⟩

end Projection.Binding.Boards
