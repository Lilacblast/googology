import Correspondence

/-! Rebinding captured occurrences.  The projection operation uses only the
visible names.  The comparison operation uses a depth increment on precisely
the branches whose second-row ancestor chain meets the copied root. -/
namespace Projection.Binding
open Slot

-- 'path' runs from the immediate parent back to, but excluding, the root.
-- Skip ancestors until the first strict decrease, then repeat.
def reaches (base x : Nat) : List Nat → Prop
  | [] => base < x
  | p::ps => if p < x then reaches base p ps else reaches base x ps

theorem reaches_iff (base x : Nat) (path : List Nat) :
    reaches base x path ↔ base < x ∧ ∀ p ∈ path, base < p := by
  induction path generalizing x with
  | nil => simp [reaches]
  | cons a as ih =>
    by_cases h : a < x
    · simp only [reaches,h,↓reduceIte,ih,List.forall_mem_cons]
      exact ⟨fun ⟨ha,t⟩ => ⟨Nat.lt_trans ha h,ha,t⟩,fun ⟨_,ha,t⟩ => ⟨ha,t⟩⟩
    · simp only [reaches,h,↓reduceIte,ih,List.forall_mem_cons]
      exact ⟨fun ⟨hx,t⟩ => ⟨hx,Nat.lt_of_lt_of_le hx (Nat.le_of_not_gt h),t⟩,
        fun ⟨hx,_,t⟩ => ⟨hx,t⟩⟩

namespace Slot

theorem rows_lt (x y : Slot) :
    x.rows < y.rows ↔ x.height < y.height ∨
      x.height = y.height ∧ x.point.family < y.point.family := by
  generalize hx : x.height = i
  generalize hy : y.height = j
  unfold rows
  rw [hx,hy]
  generalize x.point.family = u
  generalize y.point.family = v
  constructor
  · intro h
    cases h with
    | rel t => exact .inl t
    | cons l =>
      cases l with
      | rel t => exact .inr ⟨rfl,t⟩
      | cons z => cases z
  · rintro (h|⟨rfl,h⟩)
    · exact List.Lex.rel h
    · exact List.Lex.cons (List.Lex.rel h)

theorem bounds {a : Slot → Prop} {x y : Slot} (v : Scope a) (hx : a x) (hy : a y) :
    (x.word < y.word ∨ x = y) ↔
    x.height < y.height ∨ x.height = y.height ∧ x.point.family ≤ y.point.family := by
  have m := v.aligned hx hy
  rw [←m.strict,rows_lt]
  constructor
  · rintro ((l|⟨e,l⟩)|rfl)
    · exact .inl l
    · exact .inr ⟨e,Nat.le_of_lt l⟩
    · exact .inr ⟨rfl,Nat.le_refl _⟩
  · rintro (l|⟨e,u⟩)
    · exact .inl (.inl l)
    rcases Nat.lt_or_eq_of_le u with l|f
    · exact .inl (.inr ⟨e,l⟩)
    · exact .inr (m.unique (m.equal.mp (by simp only [rows,e,f])))

end Slot

abbrev Changes := List (Slot × Slot)

def trim (x : Slot) : Changes → Changes
  | [] => []
  | (s,t)::es => if s.word < x.word then (s,t)::es else trim x es

theorem trim_cons (x s t : Slot) (es : Changes) :
    trim x ((s,t)::es) = if s.word < x.word then (s,t)::es else trim x es := by rw [trim]

def image (es : Changes) (x : Slot) :=
  match trim x es with
  | [] => x
  | (_,t)::_ => t.next x.point.family

theorem image_level (es : Changes) (x : Slot) : (image es x).point.family = x.point.family := by
  unfold image
  cases trim x es <;> simp [next,Point.family_after]

theorem trim_twice {x z : Slot} (h : z.word < x.word ∨ z = x) (es : Changes) :
    trim z (trim x es) = trim z es := by
  induction es with
  | nil => rfl
  | cons u es ih =>
    obtain ⟨s,t⟩ := u
    by_cases l : s.word < x.word
    · rw [trim_cons x,if_pos l]
    · have r : ¬s.word < z.word := by
        intro e
        rcases h with h|rfl
        · exact l (List.lt_trans e h)
        · exact l e
      rw [trim_cons x,if_neg l,ih,trim_cons z s t es,if_neg r]

theorem trim_old {x z : Slot} (h : z.word < x.word ∨ z = x) (y : Slot) (es : Changes) :
    trim z ((x,y)::trim x es) = trim z es := by
  have l : ¬x.word < z.word := by
    intro u
    rcases h with h|rfl
    · exact List.lt_irrefl _ (List.lt_trans h u)
    · exact List.lt_irrefl _ u
  rw [trim_cons z,if_neg l,trim_twice h]

def Exact (k delta : Nat) (es : Changes) (b : Slot → Prop) (x : Slot) : Prop :=
  ((trim x es).isEmpty = true ↔ x.height ≤ k) ∧ b (image es x) ∧
    (image es x).height = (if k < x.height then x.height + delta else x.height)

def Good (k delta : Nat) (es : Changes) (a b : Slot → Prop) :=
  ∀ ⦃x⦄, a x → Exact k delta es b x

variable {k delta : Nat} {es : Changes} {a b : Slot → Prop} {x y : Slot}

-- Earlier names are never captured, even if they reuse a subscript.
-- Every newly opened name has a strictly greater height.
theorem openAt (va : Scope a) (vb : Scope b) (hx : a x) (hy : b y)
    (base : k ≤ x.height) (ht : y.height = x.height + delta)
    (lev : y.point.family = x.point.family)
    (old : ∀ z, a z → (z.word < x.word ∨ z = x) → Exact k delta es b z) :
    Good k delta ((x,y)::trim x es) (enter a x) (enter b y) := by
  intro z hz
  rcases hz with ⟨hz,h⟩|⟨j,pos,limit,rfl⟩
  · have eq := trim_old h y es
    have im : image ((x,y)::trim x es) z = image es z := by
      unfold image
      rw [eq]
    obtain ⟨p,m,q⟩ := old z hz h
    unfold Exact
    rw [eq,im]
    refine ⟨p,.inl ⟨m,(bounds vb m hy).mpr ?_⟩,q⟩
    rw [image_level,q,ht,lev]
    have ord := (bounds va hz hx).mp h
    split <;> omega
  · have eq : trim (x.next j) ((x,y)::trim x es) = (x,y)::trim x es := by
      rw [trim,if_pos (x.before_next j).2]
    have im : image ((x,y)::trim x es) (x.next j) = y.next j := by
      unfold image
      rw [eq]
      simp only [next,Point.family_after]
    have high : k < (x.next j).height := Nat.lt_succ_of_le base
    unfold Exact
    rw [eq,im,if_pos high]
    refine ⟨by simp [Nat.not_le_of_gt high],.inr ⟨j,pos,by rwa [lev],rfl⟩,?_⟩
    change y.height + 1 = x.height + 1 + delta
    omega

theorem initial (va : Scope a) (vb : Scope b) (hx : a x) (hy : b y)
    (keep : ∀ z, a z → (z.word < x.word ∨ z = x) → b z)
    (ht : y.height = x.height + delta) (lev : y.point.family = x.point.family) :
    Good x.height delta [(x,y)] (enter a x) (enter b y) := by
  apply openAt (es := []) va vb hx hy (Nat.le_refl _) ht lev
  intro z hz e
  have ord := (bounds va hz hx).mp e
  have h : z.height ≤ x.height := by omega
  exact ⟨iff_of_true rfl h,keep z hz e,by rw [if_neg (Nat.not_lt_of_ge h)];rfl⟩

namespace Expression

def change (es : Changes) : Expression → Expression
  | .zero => .zero
  | .call z i r =>
    if (trim z es).isEmpty then .call z i (r.change es)
    else .call (image es z) (i.change ((z,image es z)::trim z es)) (r.change es)

def shift (k delta d : Nat) : Expression → List (List Nat)
  | .zero => []
  | .call z i r =>
    if k < z.height then
      [d,z.height+delta,z.point.family] :: (i.shift k delta (d+1) ++ r.shift k delta d)
    else
      [d,z.height,z.point.family] :: (i.write rows (d+1) ++ r.shift k delta d)

theorem widen {t : Expression} (h : t.valid a) (ab : ∀ z, a z → b z) :
    t.valid b := by
  induction t generalizing a b with
  | zero => trivial
  | call s i r hi hr =>
    refine ⟨ab s h.1,hi h.2.1 ?_,hr h.2.2 ab⟩
    rintro z (⟨m,l⟩|l)
    · exact .inl ⟨ab _ m,l⟩
    · exact .inr l

theorem substitute (va : Scope a) (vb : Scope b) (g : Good k delta es a b)
    {t : Expression} (ht : t.valid a) (d : Nat) :
    (t.change es).valid b ∧ (t.change es).write rows d = t.shift k delta d := by
  induction t generalizing es a b d with
  | zero => exact ⟨trivial,rfl⟩
  | call z i r hi hr =>
    obtain ⟨hz,vi,vr⟩ := ht
    obtain ⟨rr,er⟩ := hr va vb g vr d
    obtain ⟨captured,img,depth⟩ := g hz
    rw [change,shift]
    by_cases h : k < z.height
    · have act : ¬(trim z es).isEmpty = true := fun e => Nat.not_le_of_gt h (captured.mp e)
      rw [if_neg act,if_pos h]
      rw [if_pos h] at depth
      have g' := openAt va vb hz img (Nat.le_of_lt h) depth (image_level es z)
        (es := es) (fun _ q _ => g q)
      obtain ⟨ii,ei⟩ := hi (.inside va hz) (.inside vb img) g' vi (d+1)
      exact ⟨⟨img,ii,rr⟩,by simp only [write,ei,er,rows,depth,image_level]⟩
    · have low := Nat.le_of_not_gt h
      rw [if_pos (captured.mpr low),if_neg h]
      have same : ∀ u, a u → u.height ≤ k → b u := by
        intro u hu le
        obtain ⟨e,p,_⟩ := g hu
        have t := e.mpr le
        simp only [List.isEmpty_iff] at t
        simpa only [image,t] using p
      have ii : i.valid (enter b z) := by
        apply widen vi
        rintro u (⟨m,l⟩|l)
        · have ord := (bounds va m hz).mp l
          exact .inl ⟨same u m (by omega),l⟩
        · exact .inr l
      exact ⟨⟨same z hz low,ii,rr⟩,by simp only [write,er,rows]⟩

end Expression
end Projection.Binding
