import Universe

/-!
Finite part of the ordinal upper bound. A picture retains just the
priority, finite colour, weight, and ordered children of each node.
The two rules below are the ordered version of the strong gap rules.
This file does not use the well-foundedness of the BMS order or assert
a formalization of the reverse mathematics of the gap theorem.
-/
noncomputable section
namespace Projection.Code
open PathOrder

inductive Picture (I : Type) where
  | node (label : I) (colour weight : Nat) (children : List (Picture I))

namespace Picture
variable {I : Type}

def priority : Picture I → I
  | .node i .. => i

inductive Into (lt : I → I → Prop) : Picture I → Picture I → Prop
  | root {i j c u v xs ys} : ¬lt j i → u ≤ v → Gap.Fits (Into lt) xs ys →
      Into lt (.node i c u xs) (.node j c v ys)
  | dive {x i c u xs y} : ¬lt i x.priority → y ∈ xs → Into lt x y →
      Into lt x (.node i c u xs)

theorem unpack {lt : I → I → Prop} {i j c d u v xs ys}
    (h : Into lt (.node i c u xs) (.node j d v ys)) :
    (¬lt j i ∧ c = d ∧ u ≤ v ∧ Gap.Fits (Into lt) xs ys) ∨
    (¬lt j i ∧ ∃ z ∈ ys, Into lt (.node i c u xs) z) := by
  cases h with
  | root l w t => exact .inl ⟨l,rfl,w,t⟩
  | dive l mem h => exact .inr ⟨l,_,mem,h⟩

end Picture

namespace Data
variable {I A : Type} {lt : I → I → Prop} (d : Data A I lt)

def picture (x : A) : Picture I :=
  .node (d.mark x) (d.paint x) (d.weight x)
    ((d.kids x).attach.map fun y => picture y.val)
termination_by d.height x
decreasing_by exact d.smaller y.property

theorem picture_eq (x : A) :
    d.picture x = .node (d.mark x) (d.paint x) (d.weight x) ((d.kids x).map d.picture) := by
  rw [picture]
  simp

theorem picture_priority (x : A) : (d.picture x).priority = d.mark x := by
  rw [picture_eq]
  rfl

theorem picture_colour (x : A) : d.paint x < d.roles * (d.classes+1) :=
  d.paint_end (d.roleBound x)

theorem picture_mono {x y : A} (h : Picture.Into lt (d.picture x) (d.picture y)) :
    d.forest.Embed x y := by
  suffices ∀ n, ∀ x y, d.height y < n → Picture.Into lt (d.picture x) (d.picture y) →
      d.forest.Embed x y from this _ _ _ (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro _ _ hm; omega
  | succ n ih =>
    intro a b hb h
    rw [picture_eq,picture_eq] at h
    rcases Picture.unpack h with ⟨l,e,w,f⟩ | ⟨l,z,hz,hz'⟩
    · have aux {us vs : List A} (v : ∀ s ∈ vs, d.height s < n)
          (t : Gap.Fits (Picture.Into lt) (us.map d.picture) (vs.map d.picture)) :
          Gap.Fits d.forest.Embed us vs := by
        induction vs generalizing us with
        | nil =>
          cases us with
          | nil => exact .nil _
          | cons => cases t
        | cons s ss rec =>
          have small := v s (.head _)
          have rest : ∀ u ∈ ss, d.height u < n := fun u m => v u (.tail s m)
          cases us with
          | nil => exact .nil _
          | cons u us =>
            cases t with
            | skip q => exact .skip (rec rest q)
            | pair ab q => exact .pair (ih u s small ab) (rec rest q)
      have kids := aux (fun s m => Nat.lt_of_lt_of_le (d.smaller m) (Nat.le_of_lt_succ hb)) f
      exact ⟨b,d.shape.pair l e w kids,.same l⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      have inside := ih a u (Nat.lt_of_lt_of_le (d.smaller hu) (Nat.le_of_lt_succ hb)) (by
        rwa [d.picture_eq a])
      exact Forest.dive inside hu l

theorem value_mono {x y : A} (e : d.mark x = d.mark y)
    (h : Picture.Into lt (d.picture x) (d.picture y)) :
    d.value x = d.value y ∨ less d.linear (d.value x) (d.value y) :=
  (d.encoding.embed_mono (d.picture_mono h)).2 e

theorem no_reverse {x y : A} (e : d.mark x = d.mark y)
    (h : less d.linear (d.value y) (d.value x)) :
    ¬Picture.Into lt (d.picture x) (d.picture y) := by
  intro f
  have r := (order d.linear).strictLinear
  rcases d.value_mono e f with eq | sl
  · exact r.1 _ (eq ▸ h : less d.linear (d.value y) (d.value y))
  · exact r.1 _ (r.2.1 h sl)

end Data

namespace Universe

def Layer (v : Row) (m : Nat) : Prop :=
  ∃ i, m = max 1 i + 2 ∧ available v (i+2) ∧ (v = diag i ∨ smaller v (diag i)) ∧
    (1 < i → smaller (diag (i-1)) v)

theorem has_layer {v : Row} (h : interval v) (e : v ≠ top) : ∃ m, Layer v m := by
  obtain ⟨i,a,b,c⟩ := h.resolve_left e
  exact ⟨_,i,rfl,a,b,c⟩

theorem Layer.image {v : Row} {m : Nat} (h : Layer v m) : Imaged m v := by
  obtain ⟨i,eq,a,_⟩ := h
  exact a m (by omega)

theorem layer_mono {v w : Row} {m n : Nat}
    (a : Layer v m) (b : Layer w n) (e : smaller v w) : m ≤ n := by
  obtain ⟨i,mi,_,_,lo⟩ := a
  obtain ⟨j,nj,_,hi,_⟩ := b
  by_cases ord : m ≤ n
  · exact ord
  have r := (order labels).strictLinear
  have u := r.2.1 (lo (by omega)) e
  have k : smaller (diag (i-1)) (diag j) := by
    rcases hi with rfl|h
    · exact u
    · exact r.2.1 u h
  by_cases eq : j = i-1
  · exact False.elim (r.1 _ (eq ▸ k : smaller (diag (i-1)) (diag (i-1))))
  exact False.elim (r.1 _ (r.2.1 k (advance (show j < i-1 by omega))))

def rawPicture {n : Nat} (v : (raw n).Range) : Picture Nat :=
  (raw n).picture (Classical.choose v.property)

theorem raw_priority {n : Nat} {v w : (raw n).Range}
    (f : Picture.Into (· < ·) (rawPicture v) (rawPicture w)) :
    ¬(raw n).earlier w v := by
  intro h
  obtain ⟨mv,ev⟩ := Classical.choose_spec v.property
  obtain ⟨mw,ew⟩ := Classical.choose_spec w.property
  exact (raw n).no_reverse (mv.trans mw.symm) (by rw [ev,ew]; exact h) f

theorem bad_pair {m : Nat} {v w : Row} {x y : Tree m}
    (a : Represents m v x) (b : Represents m w y) (h : smaller w v) :
    ¬Picture.Into (Mark.prior (raw (size m)).earlier) ((stage m).picture x) ((stage m).picture y) := by
  have l : smaller (read m y) (read m x) := by rw [a.2,b.2]; exact h
  exact (stage m).no_reverse (a.1.trans b.1.symm) ((reflect m).mp l)

end Universe
end Projection.Code
