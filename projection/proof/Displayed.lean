import SurfaceOrder

/-! Visible projection points, leading factors and the opening
parameters which occur before a variable argument. -/
namespace Projection.Binding.Parameters
open _root_.Projection.Binding.Parameters.Sum

def D : Name := [2,1]
def edge : Name := [2,2,1]

def Narrow (k : Name) : Prop :=
  k < alpha ∨ k = alpha ∨ k = selfPoint ∨ k = second ∨ edge < k

def Allowed (f : Frame) (k : Name) : Prop :=
  match f with
  | .ordinary => True
  | .atSelf => k < alpha ∨ k = alpha ∨ k = selfPoint ∨ selfPoint < k
  | _ => Narrow k

theorem noLoop {i j : Name} (h : i < j) : ¬ j < i :=
  fun g => List.lt_irrefl _ (List.lt_trans h g)

theorem lowSelf : alpha < selfPoint := by decide
theorem lowNext : selfPoint < second := by decide
theorem nextEdge : second < edge := by decide

theorem narrow_wide {k : Name} (h : Narrow k) : Allowed .atSelf k := by
  rcases h with h|h|h|rfl|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr lowNext))
  · exact .inr (.inr (.inr (List.lt_trans lowNext (List.lt_trans nextEdge h))))

theorem allows_alpha (f : Frame) : Allowed f alpha := by
  cases f <;> first | exact True.intro | exact .inr (.inl rfl)

theorem allow_choice (f : Frame) (a : Option Name) {k : Name} (h : Allowed f k) :
    Allowed (choose f a) k := by
  cases f <;> simp only [choose] <;> repeat' first | exact h | trivial | exact narrow_wide h | split

theorem alpha_point {p : Point} (h : p.word = alpha) : p = .first 2 := by
  cases p with
  | first j => simp [Point.word,alpha] at h; rw [h]
  | step p j =>
    have u := congrArg List.length h
    cases p <;> simp [Point.word,alpha] at u

theorem second_point {p : Point} (h : p.word = second) :
    p = .step (.first 2) 2 := by
  cases p with
  | first j => simp [Point.word,second] at h
  | step p j =>
    have e : p.word ++ [j] = [2] ++ [2] := h
    obtain ⟨a,b⟩ := List.append_inj e (by
      have u := congrArg List.length e
      simp at u
      simpa using u)
    have z : j = 2 := by simpa using b
    rw [alpha_point a,z]

theorem new_alpha (x y : Slot) {pool : Slot → Prop} (e : x.word = alpha)
    (hy : Slot.enter pool x y) : Narrow y.word := by
  rcases hy with ⟨_,u|rfl⟩|⟨j,l,r,rfl⟩
  · exact .inl (e ▸ u)
  · exact .inr (.inl e)
  · have eq := alpha_point e
    rw [eq] at r
    change j ≤ 3 at r
    simp only [Slot.word,Slot.next,eq]
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr (by decide))))

theorem inner_allowed {f : Frame} {pool : Slot → Prop}
    (ok : ∀ y, pool y → Allowed f y.word) (x y : Slot) (hy : Slot.enter pool x y) :
    Allowed (Sum.enter f x.word) y.word := by
  rw [Sum.enter]
  split
  · rename_i e
    have u := new_alpha x y e hy
    split <;> exact u
  split
  · rename_i h
    obtain ⟨eq,rfl⟩ := h
    rcases hy with ⟨u,_⟩|⟨j,_,_,rfl⟩
    · exact ok _ u
    · exact .inr (.inr (.inr (eq ▸ (x.before_next j).2)))
  split
  · rename_i h
    obtain ⟨eq,rfl⟩ := h
    rcases hy with ⟨u,_⟩|⟨j,l,r,rfl⟩
    · exact ok _ u
    have e := second_point eq
    rw [e] at r
    change j ≤ 3 at r
    refine .inr (.inr (.inr (.inr ?_)))
    simp only [Slot.word,Slot.next,e]
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl <;> decide
  · exact True.intro

-- For a common point, its projections precede factors with that base.
-- The final digit is smaller than every digit of a point.
def mark (i : Name) (b : Bool) : Name :=
  i.map (·+2) ++ [if b then 1 else 0]

theorem mark_lt {i j : Name} (h : i < j) (b c : Bool) :
    mark i b < mark j c := by
  induction h with
  | nil =>
    unfold mark
    cases b <;> exact List.Lex.rel (by simp)
  | rel e => exact List.Lex.rel (Nat.add_lt_add_right e 2)
  | cons _ ih => exact List.Lex.cons ih

def upper (f : Frame) (k : Name) : Name :=
  if f = .atSecond then
    if k = selfPoint then mark edge false
    else if k = second then mark edge true else mark k false
  else mark k (decide (f = .atSelf ∧ k = selfPoint))


theorem outside {i : Name} (h : Allowed .atSecond i)
    (a : i ≠ selfPoint) (b : i ≠ second) : i < selfPoint ∨ edge < i := by
  rcases h with h|rfl|e|e|h
  · exact .inl (List.lt_trans h lowSelf)
  · exact .inl lowSelf
  · exact (a e).elim
  · exact (b e).elim
  · exact .inr h

theorem upper_order {f : Frame} {i j : Name} (h : i < j)
    (hi : Allowed f i) (hj : Allowed f j) : upper f i < upper f j := by
  by_cases q : f = .atSecond
  · subst f
    simp only [upper,if_true]
    by_cases a : i = selfPoint
    · subst i
      have u : j ≠ selfPoint := fun e => List.lt_irrefl _ (e ▸ h : selfPoint < selfPoint)
      rw [if_pos rfl,if_neg u]
      split
      · decide
      · rename_i b
        exact mark_lt ((outside hj u b).resolve_left (noLoop h)) _ _
    rw [if_neg a]
    by_cases b : i = second
    · subst i
      have e : j ≠ selfPoint := fun e => noLoop lowNext (e ▸ h : second < selfPoint)
      have g : j ≠ second := fun e => List.lt_irrefl _ (e ▸ h : second < second)
      rw [if_pos rfl,if_neg e,if_neg g]
      exact mark_lt ((outside hj e g).resolve_left (noLoop (List.lt_trans lowNext h))) _ _
    rw [if_neg b]
    split
    · rename_i e
      subst j
      exact mark_lt (List.lt_trans h (List.lt_trans lowNext nextEdge)) _ _
    split
    · rename_i e
      subst j
      exact mark_lt (List.lt_trans h nextEdge) _ _
    exact mark_lt h _ _
  rw [upper,upper,if_neg q,if_neg q]
  exact mark_lt h _ _

inductive Place where
  | start (frame : Frame)
  | row (frame : Frame)
  | powers (frame : Frame)
  deriving DecidableEq

namespace Place

def frame : Place → Frame
  | start f | row f | powers f => f

def packed : Place → Bool
  | powers _ => true
  | _ => false

def admits (z : Place) (i : Name) :=
  Allowed z.frame i ∧ (z.packed → ¬i < alpha) ∧ ¬i < [1]

def visibleKey (z : Place) (i : Name) : Name :=
  if i = alpha ∧ z.frame ≠ .ordinary then mark (if z.packed then [] else D) true
  else upper z.frame i

theorem above {f : Frame} (hf : f ≠ .ordinary) {j : Name}
    (hj : Allowed f j) (h : alpha < j) : mark D true < upper f j := by
  have e : j = selfPoint ∨ selfPoint < j := by
    have g : Allowed .atSelf j := by
      cases f <;> first | contradiction | exact hj | exact narrow_wide hj
    rcases g with u|u|u
    · exact (noLoop h u).elim
    · exact (List.lt_irrefl _ (u ▸ h : alpha < alpha)).elim
    · exact u
  have l : D < j := by
    rcases e with rfl|e
    · decide
    · exact List.lt_trans (by decide : D < selfPoint) e
  unfold upper
  split
  · split
    · decide
    · split
      · decide
      · exact mark_lt l _ _
  · exact mark_lt l _ _

theorem key_order {z : Place} {i j : Name} (h : i < j)
    (hi : z.admits i) (hj : z.admits j) : z.visibleKey i < z.visibleKey j := by
  unfold visibleKey
  by_cases t : z.frame = .ordinary
  · simp only [t,ne_eq,not_true_eq_false,and_false,if_false]
    exact upper_order h True.intro True.intro
  simp only [t,ne_eq,not_false_eq_true,and_true]
  by_cases a : i = alpha
  · subst i
    have ne : j ≠ alpha := fun e => List.lt_irrefl _ (e ▸ h : alpha < alpha)
    rw [if_pos rfl,if_neg ne]
    split
    · exact List.lt_trans (by decide : mark [] true < mark D true) (above t hj.1 h)
    · exact above t hj.1 h
  rw [if_neg a]
  split
  · rename_i b
    subst j
    have p : ¬z.packed := fun e => hi.2.1 e h
    have u : i ≠ selfPoint := fun e => noLoop lowSelf (e ▸ h : selfPoint < alpha)
    have v : i ≠ second := fun e => noLoop (List.lt_trans lowSelf lowNext) (e ▸ h : second < alpha)
    rw [if_neg p,upper]
    split
    · exact mark_lt (List.lt_trans h (by decide : alpha < D)) _ _
    · exact mark_lt (List.lt_trans h (by decide : alpha < D)) _ _
  · exact upper_order h hi.1 hj.1

end Place


namespace Place

def layer (z : Place) (i : Name) : Frame :=
  match z with
  | .start f => choose f (some i)
  | .row f | .powers f => f

def bucket (z : Place) (i : Name) := z = .start .atAlpha ∧ ¬ second < i

instance (z : Place) (i : Name) : Decidable (z.bucket i) := by unfold bucket; infer_instance

def inside (z : Place) (i : Name) : Place :=
  if z.bucket i then .powers (z.layer i) else .start (Sum.enter (z.layer i) i)

def following (z : Place) (i : Name) : Place :=
  if z.packed then z else .row (z.layer i)

end Place

def Safe : Sum → Place → Prop
  | .zero, _ => True
  | .add i a r, z => z.admits i ∧ Safe a (z.inside i) ∧ Safe r (z.following i)

theorem safe_parts {f : Frame} {x : Sum} (h : Safe x (.row f)) :
    Safe x.parts.1 (.powers f) ∧ Safe x.parts.2 (.row f) := by
  induction x with
  | zero => exact ⟨trivial,trivial⟩
  | add i a r _ ih =>
    rw [parts]
    split
    · exact ⟨True.intro,h⟩
    · rename_i u
      obtain ⟨ha,hb⟩ := ih h.2.2
      exact ⟨⟨⟨h.1.1,fun _ => u,h.1.2.2⟩,h.2.1,ha⟩,hb⟩

theorem safe_inc {f : Frame} {x : Sum} (h : Safe x (.powers f)) :
    Safe x.inc (.powers f) := by
  induction x with
  | zero => exact ⟨⟨allows_alpha f,fun _ => List.lt_irrefl _,by decide⟩,True.intro,True.intro⟩
  | add i a r _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem safe_shift {f : Frame} {x : Sum} (h : Safe x (.powers f)) (k : Name) :
    Safe (Sum.shift k x) (.powers f) := by
  rw [Sum.shift]
  split
  · exact safe_inc h
  · exact h

def AllowedHead (f : Frame) (x : Sum) := ∀ k, x.first = some k → Allowed f k

theorem sector_info {x : Sum} (h : AllowedHead .atAlpha x) :
    Allowed .atAlpha x.sector ∧
    choose .atAlpha (some x.sector) = choose .atAlpha x.first ∧
    (second < x.sector → x.first = some x.sector) := by
  cases x with
  | zero => exact ⟨allows_alpha _,rfl,fun u => False.elim ((by decide : ¬second < alpha) u)⟩
  | add i a r =>
    by_cases e : i < alpha
    · have s : (Sum.add i a r).sector = alpha := by simp [sector,parts,e,Sum.first]
      have t := List.lt_trans e lowSelf
      have v := List.lt_trans t lowNext
      rw [s]
      refine ⟨allows_alpha _,?_,fun u => False.elim ((by decide : ¬second < alpha) u)⟩
      simp only [choose,Sum.first,Option.getD_some, noLoop v,noLoop t,noLoop e,
        noLoop lowSelf,noLoop (List.lt_trans lowSelf lowNext),List.lt_irrefl,if_false]
    · have s : (Sum.add i a r).sector = i := by simp [sector,parts,e,Sum.first]
      rw [s]
      exact ⟨h _ rfl,rfl,fun _ => rfl⟩

theorem start_plain {f : Frame} {x : Sum} (h : AllowedHead f x)
    (ok : Safe x (.row (choose f x.first))) (hn : ∀ i, x.first = some i → ¬(Place.start f).bucket i) :
    Safe x (.start f) := by
  cases x with
  | zero => trivial
  | add i a r =>
    refine ⟨⟨h i rfl,by simp [Place.packed],ok.1.2.2⟩,?_,ok.2.2⟩
    rw [Place.inside, if_neg (hn i rfl)]
    exact ok.2.1

theorem safe_finish {f : Frame} {x : Sum} (h : AllowedHead f x)
    (ok : Safe x (.row (choose f x.first))) :
    Safe (finish f x) (.start f) := by
  unfold finish
  split
  · rename_i eq
    subst f
    obtain ⟨a,e,u⟩ := sector_info h
    rw [pack]
    split
    · rename_i t
      apply start_plain h ok
      intro i hi b
      have v := Option.some.inj (hi.symm.trans (u t))
      exact b.2 (v.symm ▸ t)
    · rename_i t
      obtain ⟨h₁,h₂⟩ := safe_parts ok
      have lower : ¬ x.sector < [1] := by
        have hi := parts_high x
        unfold sector
        generalize x.parts.1 = w at hi ⊢
        cases w with
        | zero => exact (by decide : ¬alpha < [1])
        | add k _ _ => exact fun l => hi.1 (List.lt_trans l (by decide : [1] < alpha))
      refine ⟨⟨a,by simp [Place.packed],lower⟩,?_,?_⟩
      · rw [Place.inside, if_pos (show (Place.start .atAlpha).bucket x.sector from ⟨rfl,t⟩),
          Place.layer,e]
        exact safe_shift h₁ _
      · change Safe x.parts.2 (.row (choose .atAlpha (some x.sector)))
        rw [e]
        exact h₂
  · rename_i e
    exact start_plain h ok (fun _ _ b => e (Place.start.inj b.1))

theorem run_first (x : Sum) (f : Frame) : (x.run f).first = x.first := by
  cases x <;> rfl

theorem safe_run {t : Expression} {pool : Slot → Prop} (h : t.valid pool)
    (positive : ∀ x, pool x → ¬ x.word < [1])
    (f : Frame) (env : ∀ x, pool x → Allowed f x.word) :
    Safe ((calls t).run f) (.row f) := by
  induction t generalizing pool f with
  | zero => trivial
  | call x a r ha hr =>
    let g := Sum.enter f x.word
    have u : ∀ y, Slot.enter pool x y → Allowed g y.word := inner_allowed env x
    let v := choose g (calls a).first
    have pos : ∀ y, Slot.enter pool x y → ¬ y.word < [1] := by
      intro y hy
      rcases hy with ⟨e,_⟩|⟨j,_,_,rfl⟩
      · exact positive _ e
      · exact fun l => positive x h.1 (List.lt_trans (x.before_next j).2 l)
    have ok := ha h.2.1 pos v (fun y e => allow_choice _ _ (u y e))
    have hh : AllowedHead g ((calls a).run v) := by
      intro i eq
      rw [run_first] at eq
      have va := h.2.1
      cases a with
      | zero => contradiction
      | call y b s =>
        have e : y.word = i := Option.some.inj eq
        exact e ▸ u y va.1
    have w : Safe (finish g ((calls a).run v)) (.start g) := by
      apply safe_finish hh
      rw [run_first]
      exact ok
    exact ⟨⟨env _ h.1,by simp [Place.packed],positive _ h.1⟩,w,hr h.2.2 positive f env⟩

theorem safe_value {t : Expression} (h : t.standardContext) :
    Safe (value t) (.row .ordinary) := by
  refine safe_run h ?_ _ (fun _ _ => True.intro)
  intro x hx
  change x = ⟨0,.first 1⟩ at hx
  subst x
  exact List.lt_irrefl _


-- A packed argument has one extra constructor. It doesn't open another
-- source for the point names below it.
abbrev Trail := List (Place × Name)

def proceed (p : Trail) (z : Place) (i : Name) : Trail :=
  if z.bucket i then p else (z,i)::p

def source (i : Name) : Trail → Option Name
  | [] => none
  | (_,k)::p => if k < i then some k else source i p

def raisedSelf : Trail → Bool
  | [] => false
  | (z,i)::_ => decide (i = selfPoint ∧ z.layer i = .atSelf)

def initial (p : Trail) (z : Place) (i : Name) : Sum :=
  if z.bucket i ∨ i = alpha then .zero
  else if i = selfPoint ∧ z.frame = .atSecond then .add (mark edge true) .zero .zero
  else if i = selfPoint ∧ z.frame = .atSelf ∨ i = second ∧ z.frame = .atSecond then .zero
  else match source i p with
    | none => .zero
    | some s =>
      let k := i.getLast?.getD 0
      let j := s.getLast?.getD 0
      if (raisedSelf p ∧ i = [2,1,1,1]) ∨ k < j then .add (mark i true) .zero .zero
      else if k = 1 then .zero
      else .add (mark (i ++ [k-1]) true)
        (if k = j then .zero else .add (mark [] true) .zero .zero) .zero

def prepend : Sum → Sum → Sum
  | .zero, x => x
  | .add k a r, x => .add k a (prepend r x)

theorem prepend_order (w : Sum) {x y : Sum} (h : Less x y) :
    Less (prepend w x) (prepend w y) := by
  induction w with
  | zero => exact h
  | add i a r _ ih => exact .rest ih

-- The numeral 1 is also the value of the empty projection at Ω.
def actual (z : Place) (i : Name) (a : Sum) :=
  if i = [1] ∧ a = .zero then mark [] true else z.visibleKey i

theorem first_key (z : Place) : z.visibleKey [1] = mark [1] false := by
  have e : [1] ≠ alpha := by decide
  have u : [1] ≠ selfPoint := by decide
  have v : [1] ≠ second := by decide
  simp [Place.visibleKey,e,upper,u,v]

theorem actual_order {z : Place} {i j : Name} {a b : Sum} (h : i < j)
    (hi : z.admits i) (hj : z.admits j) : actual z i a < actual z j b := by
  have e : ¬(j = [1] ∧ b = .zero) := fun u => hi.2.2 (u.1 ▸ h)
  have w := Place.key_order h hi hj
  rw [actual,actual,if_neg e]
  split
  · rename_i u
    rw [u.1,first_key] at w
    exact List.lt_trans (by decide : mark [] true < mark [1] false) w
  · exact w

def display : Sum → Place → Trail → Sum
  | .zero, _, _ => .zero
  | .add i a r, z, p =>
    .add (actual z i a) (prepend (initial p z i) (display a (z.inside i) (proceed p z i)))
      (display r (z.following i) p)

theorem display_order {x y : Sum} (h : Less x y) {z : Place} (p : Trail)
    (hx : Safe x z) (hy : Safe y z) : Less (display x z p) (display y z p) := by
  induction h generalizing z p with
  | empty => exact .empty
  | head t => exact .head (actual_order t hx.1 hy.1)
  | @arg i a b r s t ih =>
    have n : b ≠ .zero := by intro e; subst b; cases t
    rw [display,display,actual,actual,if_neg (show ¬(i = [1] ∧ b = .zero) from fun u => n u.2)]
    split
    · rename_i u
      apply Less.head
      rw [u.1,first_key]
      decide
    · exact .arg (prepend_order _ (ih _ hx.2.1 hy.2.1))
  | rest _ ih => exact .rest (ih _ hx.2.2 hy.2.2)

def written (x : Expression) : Sum := display (value x) (.row .ordinary) []

theorem written_order {x y : Expression} (hx : x.standardContext) (hy : y.standardContext) :
    matrix x < matrix y ↔ Less (written x) (written y) := by
  rw [direct_order hx hy]
  have f {a b : Expression} (ha : a.standardContext) (hb : b.standardContext)
      (l : Less (value a) (value b)) : Less (written a) (written b) :=
    display_order l _ (safe_value ha) (safe_value hb)
  refine ⟨fun h => f hx hy h,fun h => ?_⟩
  rcases tri (value x) (value y) with l|e|l
  · exact l
  · unfold written at h
    rw [e] at h
    exact (irrefl _ h).elim
  · exact (asymmetric h (f hy hx l)).elim

theorem checked_order (read : Reader) (s t : String) {x y : Expression}
    (hx : x.standardContext) (hy : y.standardContext) :
    matrix x < matrix y ↔
    ∃ a b, evaluate read (checked read s (written x)) = some a ∧
           evaluate read (checked read t (written y)) = some b ∧ Less a b := by
  rw [accepted,accepted,written_order hx hy]
  simp

def below (b : Option Expression) (x : Sum) :=
  ∀ t, b = some t → Less x (written t)

abbrev Written (b : Option Expression) :=
  {x : Sum // (∃ t, Generated t ∧ written t = x) ∧ below b x}

variable {b : Option Expression}

theorem below_iff (hb : admissible b) {t : Expression} (h : Generated t) :
    under matrix b (matrix t) ↔ below b (written t) :=
  ⟨fun l s e => (written_order h.read.1 (hb s e).read.1).mp (l s e),
   fun l s e => (written_order h.read.1 (hb s e).read.1).mpr (l s e)⟩

noncomputable def toWritten (hb : admissible b) (x : Matrices b) : Written b :=
  let c := (⟨x.val,x.property.1⟩ : {c // Numeric c})
  let q := decode_matrix c
  ⟨written (decodeMatrix c),⟨_,q.1,rfl⟩,(below_iff hb q.1).mp (q.2.symm ▸ x.property.2)⟩

theorem toWritten_at (hb : admissible b) (x : Matrices b)
    {t : Expression} (h : Generated t) (e : matrix t = x.val) : (toWritten hb x).val = written t := by
  have u := decode_matrix ⟨x.val,x.property.1⟩
  exact congrArg written (Expression.injective u.1.read.1 h.read.1 (.inl (u.2.trans e.symm)))

theorem written_segments (hb : admissible b) :
    (∀ x y : Matrices b, x.val < y.val ↔ Less (toWritten hb x).val (toWritten hb y).val) ∧
    (∀ x y : Matrices b, toWritten hb x = toWritten hb y → x = y) ∧
    (∀ y : Written b, ∃ x : Matrices b, toWritten hb x = y) := by
  have order (x y : Matrices b) :
      x.val < y.val ↔ Less (toWritten hb x).val (toWritten hb y).val := by
    obtain ⟨t,h,e⟩ := x.property.1.read
    obtain ⟨u,k,f⟩ := y.property.1.read
    rw [toWritten_at hb x h e,toWritten_at hb y k f,←e,←f]
    exact written_order h.read.1 k.read.1
  refine ⟨order,?_,?_⟩
  · intro x y eq
    obtain ⟨t,h,e⟩ := x.property.1.read
    obtain ⟨u,k,f⟩ := y.property.1.read
    rcases tri (calls t) (calls u) with l|same|l
    · have w := (direct_order h.read.1 k.read.1).mpr (run_strict.mpr l)
      rw [e,f,order,eq] at w
      exact (irrefl _ w).elim
    · have g : t = u := Expression.injective h.read.1 k.read.1 (.inr (by
        rw [←calls_word,←calls_word,same]))
      subst u
      exact Subtype.ext (e.symm.trans f)
    · have w := (direct_order k.read.1 h.read.1).mpr (run_strict.mpr l)
      rw [e,f,order,eq] at w
      exact (irrefl _ w).elim
  · intro y
    obtain ⟨t,h,e⟩ := y.property.1
    let x : Matrices b := ⟨matrix t,h.read.2,(below_iff hb h).mpr (e.symm ▸ y.property.2)⟩
    exact ⟨x,Subtype.ext ((toWritten_at hb x h rfl).trans e)⟩

#print axioms written_order
#print axioms checked_order
#print axioms written_segments

end Projection.Binding.Parameters
