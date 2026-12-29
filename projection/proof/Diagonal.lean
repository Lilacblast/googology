import Ranks

namespace Projection.Diagonal

/-- The part of the language appearing in the top sequence. A positive
    level is an actual family (1 for Ω, 2 for α, ...). -/
inductive Expression where
  | one
  | omegaIndex (level : Nat)
  | project (level : Nat) (body : Expression)
  | omegaLayer
  deriving DecidableEq

open Expression

def tail (level : Nat) : Nat → Expression
  | 0 => omegaIndex level
  | n+1 => project (level+1) (tail (level+1) n)

def diagonal : Nat → Expression
  | 0 => one
  | n+1 => project 1 (tail 1 n)

def root := project 1 omegaLayer

/-- Only the comparison cases needed when two spines share a prefix. -/
inductive Smaller : Expression → Expression → Prop
  | initial (x : Expression) : Smaller one (project 1 x)
  | next (level n : Nat) :
      Smaller (omegaIndex level) (project (level+1) (tail (level+1) n))
  | lift {x y : Expression} (level : Nat) (h : Smaller x y) :
      Smaller (project level x) (project level y)
  | ceiling (n : Nat) : Smaller (tail 1 n) omegaLayer

theorem tail_increases (level m n : Nat) (h : m < n) :
    Smaller (tail level m) (tail level n) := by
  induction m generalizing n level with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact Smaller.next level n
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => exact Smaller.lift _ (ih _ n (by omega))

theorem increases (m n : Nat) (h : m < n) : Smaller (diagonal m) (diagonal n) := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => exact Smaller.initial _
    | succ m => exact Smaller.lift _ (tail_increases _ m n (by omega))

theorem below_root (n : Nat) : Smaller (diagonal n) root := by
  cases n with
  | zero => exact Smaller.initial _
  | succ n => exact Smaller.lift 1 (Smaller.ceiling n)

/-- A successful search for an actual term ends at it, or compares
    strictly below the first upper node before searching inside it. -/
inductive Found {A : Type} (less : A → A → Prop) (fs : A → Nat → A) (target : A) :
    A → Prop
  | hit : Found less fs target target
  | descend {parent : A} (index : Nat) (lt : less target parent)
      (rest : Found less fs target (fs parent index)) : Found less fs target parent

theorem cofinal_at_search {A : Type} {less : A → A → Prop} {fs : A → Nat → A}
    {top target : A} (step : ∀ i, less (fs top i) (fs top (i+1)))
    (proper : target ≠ top) (found : Found less fs target top) :
    ∃ n, less target (fs top n) := by
  cases found with
  | hit => exact (proper rfl).elim
  | descend index _ rest =>
    have either : ∀ u, Found less fs target u → target = u ∨ less target u := by
      intro u reach
      cases reach with
      | hit => exact .inl rfl
      | descend _ lt _ => exact .inr lt
    rcases either _ rest with eq | lt
    · exact ⟨index+1, eq.symm ▸ step index⟩
    · exact ⟨index, lt⟩

/-- Independent of the search algorithm. A genuine transitive order needs
    only decreasing edges, not a global well-foundedness premise. -/
inductive Reached {A : Type} (less : A → A → Prop) (fs : A → Nat → A) :
    A → A → Prop
  | refl (a : A) : Reached less fs a a
  | extend {a b : A} (n : Nat) (lt : less (fs a n) a)
      (rest : Reached less fs (fs a n) b) : Reached less fs a b

theorem cofinal_at_descent {A : Type} {less : A → A → Prop} {fs : A → Nat → A}
    {top target : A} (trans : ∀ {a b c}, less a b → less b c → less a c)
    (step : ∀ i, less (fs top i) (fs top (i+1)))
    (proper : target ≠ top) (reached : Reached less fs top target) :
    ∃ n, less target (fs top n) := by
  have convert : ∀ u v, Reached less fs u v → Found less fs v u ∧ (v = u ∨ less v u) := by
    intro u v h
    induction h with
    | refl => exact ⟨.hit, .inl rfl⟩
    | extend n lt _ ih =>
      have below := ih.2.elim (fun eq => eq.symm ▸ lt) (fun h => trans h lt)
      exact ⟨.descend n below ih.1, .inr below⟩
  exact cofinal_at_search step proper (convert _ _ reached).1

end Projection.Diagonal

/-!
Read the actual rows of the diagonal in the two-sorted comparison.
The numeric priorities are order-preserving names for the finitely many
tags in the ambient fragment. k = 0 denotes the outside of the Ω projection.
-/
noncomputable section
namespace Projection.Code.Spine
open PathOrder

variable {I : Type} (high : I) (scope : Nat → I)

def empty : Value I := .mk [.num 1,.num 2,.num 1,.num 0,.num 0]

def unary (tag : Nat) (x : Value I) : Value I :=
  .mk [.num (tag+1),.num 3,.link true high x,.num 1,.num 0,.num 0]

def one := unary high 2 empty
def omega := unary high 2 (one high)
def top := unary high 4 (one high)

/-- Body, position zero, no secondary argument, no upper field. -/
def argument (x : Value I) : Value I :=
  .mk [.num 0,.num 3,.link false high x,.num 0,.num 0]

def point (k : Nat) (x : Value I) := unary high (32*k) x
def band (k : Nat) := if k = 0 then 3 else 32*k+31
def start (k : Nat) := if k = 0 then one high else point high k (one high)

def project (k : Nat) (low x : Value I) : Value I :=
  .mk [.num (band k+1),.num 3,.link true high (start high k),.num 1,.num 1,
    .link false (scope (k+1)) (argument high x),.num 1,.link true high low]

def tail (k : Nat) : Nat → Value I
  | 0 => if k = 0 then one high else point high k (omega high)
  | n+1 => project high scope k (omega high) (tail (k+1) n)

abbrev term := tail high scope 0

variable {lt : I → I → Prop} (h : Linear lt)

theorem unary_dep (k : Nat) (a u : Value I) :
    (order h).dep u (unary high k a) ↔ u = a := by
  change (∃ i, .link true i u ∈ row (unary high k a)) ↔ _
  simp [unary,row]

theorem project_dep (k : Nat) (low x u : Value I) :
    (order h).dep u (project high scope k low x) ↔ u = start high k ∨ u = low := by
  change (∃ i, .link true i u ∈ row (project high scope k low x)) ↔ _
  simp [project,row,exists_or]

theorem argument_lt {x y : Value I} (xy : less h x y) :
    less h (argument high x) (argument high y) := by
  apply ((order h).branch (x := argument high x) (y := argument high y)
    (.cons (.cons (.cons (.cons (.rel xy)))))).mpr
  intro u hu
  change ∃ i, .link true i u ∈ row (argument high x) at hu
  simp [argument,row] at hu

theorem project_lt (k : Nat) (low : Value I) {x y : Value I} (xy : less h x y) :
    less h (project high scope k low x) (project high scope k low y) := by
  have a := argument_lt high h xy
  apply ((order h).branch (x := project high scope k low x) (y := project high scope k low y)
    (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.rel
       a))))))))))).mpr
  intro u hu
  exact (order h).subterm ((project_dep high scope h k low y u).mpr
    ((project_dep high scope h k low x u).mp hu))

theorem separates (k n : Nat) : less h (tail high scope k 0) (tail high scope k (n+1)) := by
  rw [tail,tail]
  generalize tail high scope (k+1) n = x
  split
  next e =>
    exact (order h).subterm ((project_dep high scope h k _ x _).mpr
      (.inl (by simp [start,e])))
  next e =>
    have lt : 32 * k + 1 < band k + 1 := by simp [band,e]
    apply ((order h).branch (x := point high k (omega high))
      (y := project high scope k (omega high) x) (.rel lt)).mpr
    intro u hu
    exact (order h).subterm ((project_dep high scope h k _ x _).mpr
      (.inr ((unary_dep high h _ _ u).mp hu)))

theorem increasing (k m n : Nat) (mn : m < n) :
    less h (tail high scope k m) (tail high scope k n) := by
  induction m generalizing k n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact separates high scope h k n
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [tail,tail]
      exact project_lt high scope h k _ (ih _ n (by omega))

theorem oneSmall : less h (one high) (top high) :=
  (order h).subterm ((unary_dep high h _ _ _).mpr rfl)

theorem omegaSmall : less h (omega high) (top high) := by
  apply ((order h).branch (x := omega high) (y := top high)
    (.rel (by exact show 2 + 1 < 4 + 1 by decide))).mpr
  intro u hu
  have e : u = one high := (unary_dep high h _ _ _).mp hu
  exact e.symm ▸ oneSmall high h

theorem below (n : Nat) : less h (term high scope n) (top high) := by
  cases n with
  | zero => exact oneSmall high h
  | succ n =>
    apply ((order h).branch (x := term high scope (n+1)) (y := top high)
      (.rel (by exact show band 0 + 1 < 4 + 1 by decide))).mpr
    intro u hu
    rcases (project_dep high scope h 0 _ _ u).mp hu with e|e
    · exact e.symm ▸ oneSmall high h
    · exact e.symm ▸ omegaSmall high h


/-- Test the boundary of the statement. Leaving the next family free
    at the end produces a strictly descending chain above the diagonal.
    Its members have no origin in a completed standard search. -/
def free (k : Nat) : Nat → Value I
  | 0 => point high (k+1) (one high)
  | n+1 => project high scope k (one high) (free (k+1) n)

theorem pow_below {x : Value I} {b : Nat} (hx : less h (one high) x)
    (has : ∃ p, x = .mk (.num (b+1) :: p)) (two : 2 < b) :
    less h (omega high) x := by
  obtain ⟨p,rfl⟩ := has
  apply ((order h).branch (x := omega high) (y := .mk (.num (b+1) :: p))
    (.rel (Nat.succ_lt_succ two))).mpr
  intro u hu
  have e : u = one high := (unary_dep high h _ _ _).mp hu
  exact e.symm ▸ hx

theorem pt_hi (k : Nat) : less h (one high) (point high (k+1) (one high)) :=
  (order h).subterm ((unary_dep high h _ _ _).mpr rfl)

theorem pr_hi (k : Nat) (x : Value I) :
    less h (one high) (project high scope k (one high) x) :=
  (order h).subterm ((project_dep high scope h _ _ _ _).mpr (.inr rfl))

theorem below_free (k : Nat) (x low : Value I)
    (l : low = one high ∨ low = omega high) :
    less h (project high scope k low x) (point high (k+1) (one high)) := by
  have tag : band k < 32*(k+1) := by unfold band; split <;> omega
  have lt := pt_hi high h k
  apply ((order h).branch (x := project high scope k low x)
    (y := point high (k+1) (one high)) (.rel (Nat.succ_lt_succ tag))).mpr
  intro u dep
  rcases (project_dep high scope h _ _ _ _).mp dep with rfl|rfl
  · unfold start
    split
    · exact lt
    · apply ((order h).branch (x := point high k (one high)) (y := point high (k+1) (one high))
        (.rel (Nat.succ_lt_succ (show 32*k < 32*(k+1) by omega)))).mpr
      intro v hv
      exact ((unary_dep high h _ _ _).mp hv).symm ▸ lt
  rcases l with rfl|rfl
  · exact lt
  · exact pow_below high h (b := 32*(k+1)) lt ⟨_,rfl⟩ (by omega)

theorem descending (k n : Nat) : less h (free high scope k (n+1)) (free high scope k n) := by
  induction n generalizing k with
  | zero => exact below_free high scope h k _ _ (.inl rfl)
  | succ n ih => exact project_lt high scope h k _ (ih _)

theorem freeTop (n : Nat) : less h (free high scope 0 (n+1)) (top high) := by
  apply ((order h).branch (x := free high scope 0 (n+1)) (y := top high)
    (.rel (by exact show band 0 + 1 < 4 + 1 by decide))).mpr
  intro u hu
  rcases (project_dep high scope h 0 _ _ u).mp hu with e|e <;> exact e.symm ▸ oneSmall high h

theorem above_diagonal (k m n : Nat) :
    less h (tail high scope k m) (free high scope k n) := by
  induction m generalizing k n with
  | zero =>
    cases n with
    | zero =>
      have lt := pt_hi high h k
      rw [tail]
      split
      · exact lt
      · apply ((order h).branch (x := point high k (omega high))
          (y := free high scope k 0)
          (.rel (Nat.succ_lt_succ (show 32*k < 32*(k+1) by omega)))).mpr
        intro u hu
        have e : u = omega high := (unary_dep high h _ _ _).mp hu
        exact e.symm ▸ pow_below high h (b := 32*(k+1)) lt ⟨_,rfl⟩ (by omega)
    | succ n =>
      have lt := pr_hi high scope h k (free high scope (k+1) n)
      rw [tail]
      split
      · exact lt
      next e =>
        have tag : 32*k < band k := by simp [band,e]
        apply ((order h).branch (x := point high k (omega high))
          (y := free high scope k (n+1)) (.rel (Nat.succ_lt_succ tag))).mpr
        intro u hu
        have a : u = omega high := (unary_dep high h _ _ _).mp hu
        exact a.symm ▸ pow_below high h (b := band k) lt ⟨_,rfl⟩ (by unfold band; split <;> omega)
  | succ m ih =>
    cases n with
    | zero => exact below_free high scope h k _ _ (.inr rfl)
    | succ n =>
      have v := argument_lt high h (ih (k+1) n)
      apply ((order h).branch (x := tail high scope k (m+1)) (y := free high scope k (n+1))
        (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.rel
          v))))))))))).mpr
      intro u hu
      rcases (project_dep high scope h k _ _ u).mp hu with e|e
      · exact (order h).subterm ((project_dep high scope h _ _ _ _).mpr (.inl e))
      · exact e.symm ▸ pow_below high h (b := band k)
          (pr_hi high scope h k (free high scope (k+1) n)) ⟨_,rfl⟩ (by unfold band; split <;> omega)

end Projection.Code.Spine
end


/-!
Recover the diagonal comparison rows from actual two-sort nodes.
In particular the absence of an upper field is a consequence of
distinct families on the spine, not a monotonicity hypothesis.
-/
noncomputable section
namespace Projection.Code.Spine
open PathOrder

variable {I P : Type} {lt : I → I → Prop} {n : Nat}
variable (lab : Node.Labels P I lt)

inductive Plain (high : I) : Node n P → Value I → Prop
  | zero (t : Fin n) (ht : t.val = 0) :
    Plain high (.value t [] 0 false none none) empty
  | arg (t : Fin n) (ht : t.val ≠ 1) {a u} (p : Plain high a u) :
    Plain high (.value t [a] 0 false none none) (unary high t.val u)

abbrev tree (n : Nat) := Node.data lab n

theorem headRow (t : Fin n) (args : List (Node n P)) (w : Nat) (b : Bool)
    (f l : Option (Node n P)) :
    let d := tree lab n
    let x := Node.value t args w b f l
    d.value x = Value.mk ([.num (t.val+1),.num (args.length+2)] ++
      d.block true d.read w (fun j =>
        (if t.val = 1 ∧ j = 1 then [none] else []) ++
        (if j = args.length then [some (!b).toNat,some f.isSome.toNat] else []) ++
        (if j = args.length+f.isSome.toNat then [some l.isSome.toNat] else []))
        0 (args ++ f.toList ++ l.toList)) := by
  let d := tree lab n
  let x := Node.value t args w b f l
  have m : d.ordinary (d.mark x) = true := d.ord_iff.mpr rfl
  obtain ⟨tag,len,pad⟩ := Node.value_layout t args w b f l
  change (d.layout x).priority = _ at tag
  change (d.kids x).length + (d.layout x).offset = _ at len
  change (d.layout x).pad (d.kids x).length = _ at pad
  change d.read (d.mark x) x = _
  rw [d.formula]
  unfold Data.assemble Data.main
  rw [tag,len,pad,m]
  simp only [Data.finalPart,List.append_nil]
  rfl

theorem Plain.high {x : Node n P} {v} (p : Plain lab.high x v) :
    (tree lab n).mark x = lab.high := by cases p <;> rfl

theorem Plain.read {x : Node n P} {v} (p : Plain lab.high x v) :
    (tree lab n).value x = v := by
  induction p with
  | zero t e =>
    rw [headRow]
    simp [e,Data.block,fill,empty]
  | @arg t h a u p ih =>
    rw [headRow]
    simp [h,Data.block,fill,unary]
    let d := tree lab n
    have hi : d.ordinary (d.mark a) = true := d.ord_iff.mpr (Plain.high lab p)
    change d.field _ _ _ = _
    unfold Data.field
    rw [hi]
    change Token.link true (d.mark a) (d.value a) = _
    rw [ih,Plain.high lab p]

theorem Plain.only {x : Node n P} {v} (p : Plain lab.high x v) {i a}
    (path : (tree lab n).forest.Path i a x) : (tree lab n).mark a = lab.high := by
  induction p with
  | zero =>
    cases path with
    | same => rfl
    | more _ ch _ => cases ch
  | arg t h p ih =>
    cases path with
    | same => rfl
    | more q ch _ =>
      have e := List.mem_singleton.mp (show _ ∈ [_] from ch)
      exact ih (e ▸ q)

/-- A projection frame over a body that has no visible occurrence of
    the frame's class never acquires an upper field. -/
theorem frameRow (i : P) (x : Node n P)
    (hi : (tree lab n).mark x = lab.high)
    (lower : lab.mark i ≠ lab.high)
    (diff : ∀ a, (tree lab n).forest.Path (lab.mark i) a x →
        (tree lab n).group (lab.mark i) ≠ (tree lab n).group ((tree lab n).mark a)) :
    (tree lab n).value (.frame i x 0 none) = argument lab.high ((tree lab n).value x) := by
  let d := tree lab n
  let z := Node.frame i x 0 none
  have lo : d.ordinary (d.mark z) = false := by
    rw [Bool.eq_false_iff]
    exact fun h => lower (d.ord_iff.mp h)
  have m : d.maximum (lab.mark i) z = none := by
    cases e : d.maximum (lab.mark i) z with
    | none => rfl
    | some u =>
      obtain ⟨a,⟨⟨b,ch,p⟩,eq⟩,_⟩ :=
        (cap_spec d.linear d.finite d.read (lab.mark i) z).1 u e
      have ex : b = x := List.mem_singleton.mp (show b ∈ [x] from ch)
      subst b
      exact (diff a p eq).elim
  obtain ⟨tag,len,pad⟩ := Node.frame_layout i x 0 none
  change (d.layout z).priority = _ at tag
  change (d.kids z).length + (d.layout z).offset = _ at len
  change (d.layout z).pad (d.kids z).length = _ at pad
  change d.read (d.mark z) z = _
  rw [d.formula]
  unfold Data.assemble Data.main
  rw [tag,len,pad,lo]
  change Value.mk (_ ++ d.finalPart false (d.maximum (lab.mark i) z)) = _
  rw [m]
  have kid : d.kids z = [x] := rfl
  simp [kid,Data.finalPart,Data.block,fill,Data.field,argument]
  exact ⟨hi,rfl⟩

theorem mainField {a : Node n P} {u} (p : Plain lab.high a u) :
    (tree lab n).field true (tree lab n).read a = .link true lab.high u := by
  let d := tree lab n
  have hi : d.ordinary (d.mark a) = true := d.ord_iff.mpr (Plain.high lab p)
  unfold Data.field
  rw [hi]
  change Token.link true (d.mark a) (d.value a) = _
  rw [Plain.read lab p,Plain.high lab p]

theorem mainProjection (i : P) (t : Fin n) (k : Nat) {x a l : Node n P} {u v : Value I}
    (tag : t.val = band k)
    (a0 : Plain lab.high a (start lab.high k)) (a1 : Plain lab.high l u)
    (lo : lab.mark i ≠ lab.high)
    (fr : (tree lab n).value (.frame i x 0 none) = argument lab.high v) :
    (tree lab n).value (.value t [a] 0 false (some (.frame i x 0 none)) (some l)) =
    project lab.high (fun _ => lab.mark i) k u v := by
  let d := tree lab n
  let f := Node.frame i x 0 none
  have b : d.ordinary (d.mark f) = false := by
    rw [Bool.eq_false_iff]
    exact fun h => lo (d.ord_iff.mp h)
  have key : d.field true d.read f = .link false (lab.mark i) (argument lab.high v) := by
    unfold Data.field
    rw [b]
    change Token.link false (lab.mark i) (d.value f) = _
    rw [fr]
  have notOne : t.val ≠ 1 := by rw [tag]; unfold band; split <;> omega
  rw [headRow]
  simp [notOne,Data.block,fill,project,mainField lab a0,mainField lab a1]
  rw [key,tag]
  exact ⟨rfl,rfl⟩

variable (labels : Nat → P)
def endValue (high : I) (openEnd : Bool) (k : Nat) :=
  if openEnd then point high (k+1) (one high)
  else if k = 0 then one high else point high k (omega high)

def lowValue (high : I) (openEnd : Bool) := if openEnd then one high else omega high

inductive Chain (high : I) (labels : Nat → P) (openEnd : Bool) :
    Nat → Nat → Node n P → Prop
  | stop {k x} (v : Plain high x (endValue high openEnd k)) :
      Chain high labels openEnd k 0 x
  | step {k j a x l} (t : Fin n) (tag : t.val = band k)
      (base : Plain high a (start high k))
      (arg : Chain high labels openEnd (k+1) j x)
      (low : Plain high l (lowValue high openEnd)) :
      Chain high labels openEnd k (j+1)
        (.value t [a] 0 false (some (.frame (labels (k+1)) x 0 none)) (some l))

variable {openEnd : Bool} {k j : Nat} {x : Node n P}

theorem Chain.high (p : Chain lab.high labels openEnd k j x) :
    (tree lab n).mark x = lab.high := by
  cases p with
  | stop v => exact Plain.high lab v
  | step => rfl

theorem Chain.occurs (p : Chain lab.high labels openEnd k j x) {i z}
    (path : (tree lab n).forest.Path i z x) :
    (tree lab n).mark z = lab.high ∨ ∃ m, k < m ∧ m ≤ k+j ∧
       (tree lab n).mark z = lab.mark (labels m) := by
  induction p with
  | stop v => exact .inl (Plain.only lab v path)
  | @step k j a x l t _ pa _ pl ih =>
    cases path with
    | same => exact .inl rfl
    | @more b _ prev ch _ =>
      have h : b ∈ [a,Node.frame (labels (k+1)) x 0 none,l] := ch
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact .inl (Plain.only lab pa prev)
      · cases prev with
        | same => exact .inr ⟨k+1,by omega,by omega,rfl⟩
        | @more c _ q hc _ =>
          have cx : c = x := List.mem_singleton.mp (show c ∈ [x] from hc)
          subst c
          rcases ih q with h|⟨m,h,e,v⟩
          · exact .inl h
          exact .inr ⟨m,by omega,by omega,v⟩
      exact .inl (Plain.only lab pl prev)

def distinguished (n k j : Nat) :=
  (∀ i, k < i → i ≤ k+j → lab.mark (labels i) ≠ lab.high) ∧
  (∀ i m, k < i → i < m → m ≤ k+j →
    (tree lab n).group (lab.mark (labels i)) ≠ (tree lab n).group (lab.mark (labels m)))

theorem Chain.read (p : Chain lab.high labels openEnd k j x)
    (diff : distinguished lab labels n k j) :
    (tree lab n).value x =
      if openEnd then free lab.high (fun i => lab.mark (labels i)) k j
      else tail lab.high (fun i => lab.mark (labels i)) k j := by
  induction p with
  | stop v =>
    rw [Plain.read lab v]
    cases openEnd <;> rfl
  | @step k j a x l t tag base arg low ih =>
    have lo := diff.1 (k+1) (by omega) (by omega)
    have inside : distinguished lab labels n (k+1) j :=
      ⟨fun i _ _ => diff.1 i (by omega) (by omega),
        fun i m _ l _ => diff.2 i m (by omega) l (by omega)⟩
    have frame := frameRow lab (labels (k+1)) x (Chain.high lab labels arg) lo (by
      intro z path eq
      rcases Chain.occurs lab labels arg path with e|⟨m,lt,ub,mk⟩
      · rw [e] at eq
        exact lo ((tree lab n).group_high.mp eq)
      rw [mk] at eq
      exact diff.2 (k+1) m (by omega) lt (by omega) eq)
    rw [mainProjection lab _ t k tag base low lo frame,ih inside]
    cases openEnd <;> rfl

end Projection.Code.Spine
end
