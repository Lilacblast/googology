import PathOrder

/-!
Comparison fields used by the projection ranks. Every token is a number
or a marked recursive field. The flag records whether this field must
be strictly smaller than its parent. There is no order assumed on codes.
-/
noncomputable section
namespace Projection.Code
open PathOrder
variable {I : Type} {lt : I → I → Prop}

inductive Token (I X : Type) where
  | num (n : Nat)
  | link (strong : Bool) (mark : I) (v : X)

inductive Value (I : Type) where
  | mk (row : List (Token I (Value I)))

abbrev Field (I : Type) := Token I (Value I)
abbrev Label (I : Type) := Nat ⊕ I
abbrev Slot (I : Type) := Label I ⊕ Value I

def row : Value I → List (Field I)
  | .mk r => r

def pack : Field I → List (Slot I)
  | .num n => [.inl (.inl n)]
  | .link b i x => [.inl (.inr i),.inl (.inl b.toNat),.inr x]

def slots (r : List (Field I)) := r.flatMap pack

theorem inj {p q : List (Field I)} (eq : slots p = slots q) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons x xs => cases x <;> simp [slots,pack] at eq
  | cons x xs ih =>
    cases q with
    | nil => cases x <;> simp [slots,pack] at eq
    | cons y ys =>
      cases x <;> cases y <;> simp [slots,pack] at eq
      · exact eq.1 ▸ congrArg _ (ih eq.2)
      · obtain ⟨e,b,r,t⟩ := eq
        subst_vars
        rw [ih t]
        cases ‹Bool› <;> cases ‹Bool› <;> simp_all

theorem numOrder : Linear (fun i j : Nat => i < j) :=
  ⟨Nat.lt_irrefl,fun a b => Nat.lt_trans a b,fun i j => by omega⟩

theorem linearBefore {A B : Type} {a : A → A → Prop} {b : B → B → Prop}
    (ha : Linear a) (hb : Linear b) : Linear (before a b) := by
  refine ⟨?_,?_,?_⟩
  · rintro (x|x)
    · exact ha.1 x
    · exact hb.1 x
  · rintro (x|x) (y|y) (z|z) p q <;> simp only [before] at *
    all_goals first | exact ha.2.1 p q | exact hb.2.1 p q | contradiction | trivial
  · rintro (x|x) (y|y) <;> simp [before]
    · exact ha.2.2 x y
    · exact hb.2.2 x y

def spec (h : Linear lt) : Syntax (Value I) (Label I) where
  label := before (· < ·) lt
  linear := linearBefore numOrder h
  size := sizeOf
  fields x := slots (row x)
  injective := by
    rintro ⟨p⟩ ⟨q⟩ eq
    exact congrArg Value.mk (inj eq)
  smaller := by
    rintro ⟨p⟩ x mem
    obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp mem
    cases a with
    | num n => simp [pack] at hx
    | link b i y =>
      simp [pack] at hx
      subst y
      have l := List.sizeOf_lt_of_mem ha
      simp only [row,Value.mk.sizeOf_spec,Token.link.sizeOf_spec] at *
      omega
  dep u v := ∃ i, .link true i u ∈ row v
  present := by
    rintro u v ⟨i,mem⟩
    exact List.mem_flatMap.mpr ⟨_,mem,by simp [pack]⟩

abbrev order (h : Linear lt) := (spec h).comparison
abbrev less (h : Linear lt) := (order h).lt
abbrev lex (h : Linear lt) := List.Lex (before (spec h).label (less h))

/-- A comparison of prefixes that remains valid on appending any
    already ordered suffixes. An empty *final* optional field is
    handled only after all earlier positions have been dealt with. -/
def Weak (h : Linear lt) (xs ys : List (Field I)) :=
  xs = ys ∨ lex h (slots xs) (slots ys)

def Ahead (h : Linear lt) (xs ys : List (Field I)) :=
  ∀ a b, Weak h a b → Weak h (xs ++ a) (ys ++ b)

section
variable {h : Linear lt} {xs ys us vs : List (Field I)}

theorem weakPrepend (p : List (Slot I)) {x y : List (Slot I)} (l : lex h x y) :
    lex h (p ++ x) (p ++ y) := by
  induction p with
  | nil => exact l
  | cons _ _ ih => exact .cons ih

theorem Ahead.refl (x : List (Field I)) : Ahead h x x := by
  rintro a b (eq|l)
  · exact .inl (eq ▸ rfl)
  · right
    simp only [slots,List.flatMap_append]
    exact weakPrepend _ l

theorem Ahead.append (p : Ahead h xs ys) (q : Ahead h us vs) :
    Ahead h (xs ++ us) (ys ++ vs) := by
  intro a b ab
  simpa only [List.append_assoc] using p _ _ (q a b ab)

theorem Ahead.num {a b : Nat} (ab : a ≤ b) : Ahead h [.num a] [.num b] := by
  rcases Nat.eq_or_lt_of_le ab with e|l
  · exact e ▸ Ahead.refl _
  · exact fun _ _ _ => .inr (.rel l)

theorem Ahead.link {i j : I} {a b : Value I} {s t : Bool}
    (m : i = j ∨ lt i j)
    (v : i = j → s = t ∧ Le (order h) a b) :
    Ahead h [.link s i a] [.link t j b] := by
  rcases m with eq|l
  · obtain ⟨e,ab⟩ := v eq
    subst j t
    rcases ab with e|l
    · exact e ▸ Ahead.refl _
    exact fun _ _ _ => .inr (.cons (.cons (.rel l)))
  exact fun _ _ _ => .inr (.rel l)

/-- Each padding slot is either a constant or the coefficient. -/
def fill (w : Nat) (p : List (Option Nat)) : List (Field I) :=
  p.map fun u => .num (u.getD w)

theorem fill_ahead {w v : Nat} (p : List (Option Nat)) (wv : w ≤ v) :
    Ahead h (fill w p) (fill v p) := by
  induction p with
  | nil => exact Ahead.refl []
  | cons a as ih =>
    exact Ahead.append (Ahead.num (show a.getD w ≤ a.getD v by
      cases a with
      | none => exact wv
      | some => exact Nat.le_refl _)) ih

theorem no_link {w p b i} {x : Value I} : .link b i x ∉ fill w p := by
  simp [fill]

theorem weak_le {p q : List (Field I)} (l : Weak h p q) :
    Value.mk p = Value.mk q ∨ (order h).head (.mk p) (.mk q) := by
  rcases l with e|l
  · exact .inl (e ▸ rfl)
  · exact .inr l

theorem weak_arity {u v : Nat} (p : List (Field I)) (uv : u < v) :
    Weak h (p ++ (.num u :: xs)) (p ++ (.num v :: ys)) :=
  Ahead.refl p _ _ (.inr (.rel uv))

end

/- Values of all exposed parameters at one fixed cutoff. -/
section
open Forest
variable {A : Type} (f : Forest A I)

structure FiniteBranches (f : Forest A I) where
  kids : A → List A
  mem : ∀ {x y}, x ∈ kids y ↔ f.child x y

theorem FiniteBranches.cover {f : Forest A I} (t : FiniteBranches f) (x : A) :
    ∃ l : List A, ∀ {i a}, f.Path i a x → a ∈ l := by
  classical
  generalize e : f.height x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have ranges (z : A) : ∃ l : List A, ∀ {i a}, f.child z x → f.Path i a z → a ∈ l := by
      by_cases ch : f.child z x
      · obtain ⟨l,hl⟩ := ih _ (e ▸ f.smaller ch) z rfl
        exact ⟨l,fun _ => hl⟩
      exact ⟨[],fun h => (ch h).elim⟩
    let below (z : A) := Classical.choose (ranges z)
    refine ⟨x :: (t.kids x).flatMap below,?_⟩
    intro i a p
    cases p with
    | same => exact .head _
    | more prev ch _ =>
      exact .tail _ (List.mem_flatMap.mpr
        ⟨_,t.mem.mpr ch,Classical.choose_spec (ranges _) ch prev⟩)

theorem FiniteBranches.visible {f : Forest A I} (t : FiniteBranches f) (i : I) (x : A) :
    ∃ l : List A, ∀ a, a ∈ l ↔ f.Visible i a x := by
  classical
  let below (z : A) := Classical.choose (t.cover z)
  let all := (t.kids x).flatMap below
  refine ⟨all.filter (fun a => decide (f.Visible i a x)),?_⟩
  intro a
  simp only [List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨⟨z,ch,p⟩,_⟩ := h
  exact List.mem_flatMap.mpr ⟨z,t.mem.mpr ch,Classical.choose_spec (t.cover z) p⟩

variable (h : Linear lt)

open Classical in
def biggest : List (Value I) → Option (Value I)
  | [] => none
  | a::as =>
    match biggest as with
    | none => some a
    | some b => if (order h).lt a b then some b else some a

theorem biggest_spec (as : List (Value I)) :
    (∀ b, biggest h as = some b → b ∈ as) ∧
    (∀ a ∈ as, ∃ b, biggest h as = some b ∧ Le (order h) a b) := by
  classical
  induction as with
  | nil => simp [biggest]
  | cons x xs ih =>
    obtain ⟨att,cov⟩ := ih
    rw [biggest]
    cases m : biggest h xs with
    | none =>
      simp only [Option.some.injEq,List.mem_cons,exists_eq_left']
      constructor
      · exact fun _ e => .inl e.symm
      intro a mem
      rcases mem with e|z
      · exact .inl e
      obtain ⟨_,bx,_⟩ := cov a z
      rw [m] at bx
      contradiction
    | some y =>
      have mem := att y m
      have bound : ∀ a ∈ xs, Le (order h) a y := by
        intro a z
        obtain ⟨v,bv,av⟩ := cov a z
        rw [m] at bv
        exact (Option.some.inj bv).symm ▸ av
      change (∀ b, (if (order h).lt x y then some y else some x) = some b → _) ∧
        (∀ a ∈ x :: xs, ∃ b, (if (order h).lt x y then some y else some x) = some b ∧ _)
      by_cases l : (order h).lt x y
      · rw [if_pos l]
        refine ⟨fun b e => Option.some.inj e ▸ List.mem_cons_of_mem _ mem,?_⟩
        intro a ma
        refine ⟨y,rfl,?_⟩
        rcases List.mem_cons.mp ma with eq|z
        · exact .inr (eq.symm ▸ l)
        exact bound a z
      · rw [if_neg l]
        have yx : Le (order h) y x := by
          rcases (order h).total x y with lt|e|r
          · exact (l lt).elim
          · exact .inl e.symm
          exact .inr r
        refine ⟨fun b e => Option.some.inj e ▸ List.Mem.head _,?_⟩
        intro a ma
        refine ⟨x,rfl,?_⟩
        rcases List.mem_cons.mp ma with eq|z
        · exact .inl eq
        exact (bound a z).trans yx

variable {f : Forest A I}

def cap (t : FiniteBranches f) (g : I → A → Value I) (i : I) (x : A) :=
  biggest h ((Classical.choose (t.visible i x)).map (g i))

theorem cap_spec (t : FiniteBranches f) (g : I → A → Value I) (i : I) (x : A) :
    (∀ b, cap h t g i x = some b → ∃ a, f.Visible i a x ∧ g i a = b) ∧
    (∀ a, f.Visible i a x → ∃ b, cap h t g i x = some b ∧ Le (order h) (g i a) b) := by
  have occ := Classical.choose_spec (t.visible i x)
  obtain ⟨p,q⟩ := biggest_spec h ((Classical.choose (t.visible i x)).map (g i))
  constructor
  · intro b hb
    obtain ⟨a,ha,e⟩ := List.mem_map.mp (p b hb)
    exact ⟨a,(occ a).mp ha,e⟩
  intro a va
  exact q _ (List.mem_map.mpr ⟨a,(occ a).mpr va,rfl⟩)

theorem cap_congr (t : FiniteBranches f) {g u : I → A → Value I} {i : I} {x : A}
    (agree : ∀ a, f.Visible i a x → g i a = u i a) : cap h t g i x = cap h t u i x :=
  congrArg (biggest h) (List.map_congr_left fun a mem =>
    agree a ((Classical.choose_spec (t.visible i x) a).mp mem))

end

end Projection.Code
