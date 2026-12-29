import Reading

/-!
Instantiate the local encoding and the two passes over the ranks. The
only obligations for a concrete syntax are the finite node data, and
the assignments of those nodes to the expressions one wants to order.
-/
noncomputable section
namespace Projection.Code
open PathOrder

theorem fitLength {A : Type} {r : A → A → Prop} {u v : List A} (p : Gap.Fits r u v) :
    u.length ≤ v.length := by
  induction p with
  | nil => exact Nat.zero_le _
  | skip _ ih => exact Nat.le.step ih
  | pair _ _ ih => exact Nat.succ_le_succ ih

namespace Data
variable {A I : Type} {lt : I → I → Prop} (d : Data A I lt)

theorem equalBlock {u v : List A} (p : Gap.Fits d.forest.Embed u v)
    (len : u.length = v.length) (hard : Bool) {w z : Nat} (wz : w ≤ z)
    (pad : Nat → List (Option Nat)) (j : Nat)
    (rel : ∀ a ∈ u, ∀ b ∈ v, d.forest.Embed a b → Ordered (order d.linear) d.forest d.read a b) :
    Ahead d.linear (d.block hard d.read w pad j u) (d.block hard d.read z pad j v) := by
  induction p generalizing j with
  | nil v =>
    cases v with
    | nil => exact fill_ahead _ wz
    | cons => cases len
  | skip t =>
    have le := fitLength t
    simp only [List.length_cons] at len
    omega
  | @pair a b u v e _ ih =>
    have l := rel a (.head _) b (.head _) e
    have head : Ahead d.linear [d.field hard d.read a] [d.field hard d.read b] := by
      apply Ahead.link (d.le_cases l.1)
      intro eq
      exact ⟨congrArg (fun i => hard && d.ordinary i) eq,l.2 eq⟩
    have tail := ih (Nat.succ.inj len) (j+1)
      (fun x hx y hy => rel x (.tail _ hx) y (.tail _ hy))
    exact (fill_ahead _ wz).append (head.append tail)

theorem mainBefore {x y : A} (p : d.forest.paired x y)
    (rel : ∀ {a b}, d.forest.child a x → d.forest.child b y → d.forest.Embed a b →
      Ordered (order d.linear) d.forest d.read a b) :
    Ahead d.linear (d.main x d.read) (d.main y d.read) := by
  obtain ⟨_,e,w,m⟩ := p
  have fits : Gap.Fits d.forest.Embed (d.kids x) (d.kids y) := d.peel m
  obtain ⟨roles,types⟩ := d.unpaint e
  have l : d.layout x = d.layout y := congrArg d.pattern roles
  unfold main
  rw [l,d.same_high types]
  rcases Nat.eq_or_lt_of_le (fitLength fits) with eq|lt
  · rw [eq]
    exact (Ahead.refl _).append (d.equalBlock fits eq _ w _ _ fun _ a _ b => rel a b)
  · intro a b _
    simp only [List.cons_append,List.nil_append]
    exact weak_arity [.num (d.layout y).priority] (Nat.add_lt_add_right lt _)

theorem lastBefore {i : I} {x y : A} (p : d.forest.paired x y)
    (deps : ∀ u, (order d.linear).dep u (d.read i x) →
      ∃ v, (order d.linear).dep v (d.read i y) ∧ Le (order d.linear) u v) :
    Weak d.linear
      (d.finalPart (d.ordinary (d.mark x)) (d.maximum i x))
      (d.finalPart (d.ordinary (d.mark y)) (d.maximum i y)) := by
  have eq := d.same_high (d.unpaint p.2.1).2
  rw [eq]
  cases b : d.ordinary (d.mark y) with
  | true => exact .inl rfl
  | false =>
    have notHi {k} (hk : d.ordinary k = false) : k ≠ d.high := by
      intro h
      have eq' := d.ord_iff.mpr h
      rw [hk] at eq'
      contradiction
    cases m : d.maximum i x with
    | none =>
      cases d.maximum i y with
      | none => exact .inl rfl
      | some => exact .inr .nil
    | some u =>
      obtain ⟨v,yv,uv⟩ := deps u ((d.strong _ _ _).mpr (.inr ⟨notHi (eq.trans b),m⟩))
      have m' := ((d.strong _ _ _).mp yv).resolve_left fun q => notHi b q.1
      rw [m'.2]
      rcases uv with e|l
      · exact .inl (e ▸ rfl)
      exact .inr (.cons (.cons (.rel l)))

def encoding : Encoding (order d.linear) d.forest where
  read := d.read
  edges := d.edges
  attained := d.attained
  dominated := d.dominated
  fields := by
    intro i x y _ p rel deps
    rw [d.formula x i,d.formula y i]
    exact weak_le (d.mainBefore p @rel _ _ (d.lastBefore p deps))

/-- Order only the actual values. Two different source trees giving
    identical comparison rows are identified. -/
def value (a : A) := d.read (d.mark a) a

def model {B : Type} {r : B → B → Prop} (code : B → A)
    (root : ∀ a, d.mark (code a) = d.high)
    (inj : ∀ {x y}, d.value (code x) = d.value (code y) → x = y)
    (comp : ∀ x y, r x y ↔ less d.linear (d.value (code x)) (d.value (code y))) :
    Model B I r lt where
  Node := A
  Value := Code.Value I
  Label := Code.Label I
  forest := d.forest
  marks := fun _ _ => ⟨Classical.byContradiction,fun l neg => neg l⟩
  shape := d.shape
  scheme := order d.linear
  enc := d.encoding
  code := code
  common := fun a b => (root a).trans (root b).symm
  inj := inj
  read := comp

def Range := {v : Value I // ∃ x, d.mark x = d.high ∧ d.value x = v}
def earlier (x y : d.Range) := less d.linear x.val y.val

def rangeModel : Model d.Range I d.earlier lt := by
  let code (x : d.Range) := Classical.choose x.property
  have pick (x : d.Range) : d.mark (code x) = d.high ∧ d.value (code x) = x.val :=
    Classical.choose_spec x.property
  apply d.model code (fun x => (pick x).1)
  · intro x y eq
    rw [(pick x).2,(pick y).2] at eq
    exact Subtype.ext eq
  intro x y
  rw [(pick x).2,(pick y).2]
  rfl

theorem wellOrder (h : WellFounded lt) : Linear d.earlier ∧ WellFounded d.earlier :=
  d.rangeModel.wellOrder h

end Data

theorem markLinear {R : Type} {r : R → R → Prop} (h : Linear r) : Linear (Mark.prior r) := by
  have no := h.1
  refine ⟨?_,?_,?_⟩
  · rintro (_|⟨x,b⟩|_) <;> simp [Mark.prior,no]
  · rintro (_|⟨x,b⟩|_) (_|⟨y,c⟩|_) (_|⟨z,a⟩|_) p q <;>
      simp only [Mark.prior] at * <;> first | contradiction | trivial | skip
    rcases p with l|⟨e,l⟩ <;> rcases q with t|⟨f,u⟩
    · exact .inl (h.2.1 l t)
    · exact .inl (f ▸ l)
    · exact .inl (e.symm ▸ t)
    · exact .inr ⟨e.trans f,Nat.lt_trans l u⟩
  · rintro (_|⟨x,b⟩|_) (_|⟨y,c⟩|_) <;> simp [Mark.prior]
    rcases h.2.2 x y with a|e|a
    · exact .inl (.inl a)
    · subst y
      simp only [true_and,no,false_or]
      exact numOrder.2.2 b c
    exact .inr (.inr (.inl a))

/-- Raw and full ranks share these two constructors. An ordinary
    projection has one argument (the current origin), a frame and
    possibly a lower bound. The label of a frame is compared by its
    parent, not inside the comparison of two frame contents. -/
inductive Node (n : Nat) (P : Type) where
  | value (tag : Fin n) (args : List (Node n P)) (count : Nat) (before : Bool)
      (frame lower : Option (Node n P))
  | frame (label : P) (body : Node n P) (position : Fin 3) (rest : Option (Node n P))

namespace Node
variable {n : Nat} {P I : Type} {lt : I → I → Prop}

def children : Node n P → List (Node n P)
  | .value _ args _ _ f l => args ++ f.toList ++ l.toList
  | .frame _ x _ r => x :: r.toList

theorem small {u v : Node n P} (m : u ∈ v.children) : sizeOf u < sizeOf v := by
  have opt {z : Option (Node n P)} (h : u ∈ z.toList) : sizeOf u < sizeOf z := by
    cases z with
    | none => cases h
    | some y =>
      simp only [Option.toList,List.mem_singleton] at h
      subst y
      simp [Option.some.sizeOf_spec]
  cases v with
  | value t as w b f l =>
    rw [Node.value.sizeOf_spec]
    rcases List.mem_append.mp m with a|z
    · rcases List.mem_append.mp a with h|h
      · have := List.sizeOf_lt_of_mem h
        omega
      · have := opt h
        omega
    · have := opt z
      omega
  | frame i x p r =>
    rw [Node.frame.sizeOf_spec]
    rcases List.mem_cons.mp m with e|z
    · subst x; omega
    · have := opt z
      omega

def role : Node n P → Nat
  | .frame _ _ pos r => 2 * pos.val + r.isSome.toNat
  | .value tag _ _ b f l =>
    6 + 8 * tag.val + 4 * (!b).toNat + 2 * f.isSome.toNat + l.isSome.toNat

theorem bounded (x : Node n P) : x.role < 6 + 8 * n := by
  have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  cases x with
  | frame _ _ p r => have := bit r.isSome; rw [role]; omega
  | value t _ _ b f l =>
    have hb := bit (!b)
    have hf := bit f.isSome
    have hl := bit l.isSome
    rw [role]
    omega

/-- Pads at position j go before child j (zero based). A missing
    literal in a pad inserts the coefficient at this position.
    The offsets give all frames arity field 3 and all ordinary nodes
    arity field 2 + args.length, independent of optional children. -/
def pattern (r : Nat) : Layout :=
  if r < 6 then
    ⟨0,2 - r%2,fun _ j => if j = 1 then [some (r/2),some (r%2)] else []⟩
  else
    let v := r - 6
    let tag := v / 8
    let after := (v / 4) % 2
    let hasFrame := (v / 2) % 2
    let hasLower := v % 2
    ⟨tag+1,2-hasFrame-hasLower,fun len j =>
      let arity := len-hasFrame-hasLower
      (if tag = 1 ∧ j = 1 then [none] else []) ++
      (if j = arity then [some after,some hasFrame] else []) ++
      (if j = arity+hasFrame then [some hasLower] else [])⟩

structure Labels (P I : Type) (lt : I → I → Prop) where
  linear : Linear lt
  high : I
  mark : P → I
  ceiling : ∀ i, ¬lt high (mark i)
  classes : Nat
  group : I → Fin classes

variable (lab : Labels P I lt)

def stamp : Node n P → I
  | .value .. => lab.high
  | .frame i .. => lab.mark i

def data (n : Nat) : Data (Node n P) I lt where
  linear := lab.linear
  high := lab.high
  mark := stamp lab
  ceiling := by
    rintro (_|⟨i,_⟩)
    · exact lab.linear.1 _
    exact lab.ceiling i
  classOf i := (lab.group i).val
  classes := lab.classes
  classBound _ := Fin.isLt _
  role := role
  roles := 6 + 8 * n
  roleBound := bounded
  pattern := pattern
  weight x := match x with
    | .value _ _ w .. => w
    | .frame .. => 0
  height := sizeOf
  kids := children
  smaller := small


theorem frame_layout (i : P) (v : Node n P) (p : Fin 3) (r : Option (Node n P)) :
    let x := frame i v p r
    let z := pattern x.role
    z.priority = 0 ∧ x.children.length + z.offset = 3 ∧
      z.pad x.children.length = (fun j => if j = 1 then
        [some p.val,some r.isSome.toNat] else []) := by
  have b : r.isSome.toNat ≤ 1 := by cases r <;> simp [Bool.toNat]
  have l : r.toList.length = r.isSome.toNat := by cases r <;> rfl
  have k : 2 * p.val + r.isSome.toNat < 6 := by omega
  have a : (2 * p.val + r.isSome.toNat)/2 = p.val := by omega
  have e : (2 * p.val + r.isSome.toNat)%2 = r.isSome.toNat := by omega
  simp only [role,children,List.length_cons,pattern,k,if_true,a,e,l]
  exact ⟨trivial,by omega,trivial⟩

theorem value_layout (t : Fin n) (args : List (Node n P)) (w : Nat) (b : Bool)
    (f l : Option (Node n P)) :
    let x := value t args w b f l
    let z := pattern x.role
    z.priority = t.val+1 ∧ x.children.length + z.offset = args.length+2 ∧
      z.pad x.children.length = (fun j =>
        (if t.val = 1 ∧ j = 1 then [none] else []) ++
        (if j = args.length then [some (!b).toNat,some f.isSome.toNat] else []) ++
        (if j = args.length+f.isSome.toNat then [some l.isSome.toNat] else [])) := by
  have bit (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
  have len (u : Option (Node n P)) : u.toList.length = u.isSome.toNat := by cases u <;> rfl
  have hb := bit (!b)
  have hf := bit f.isSome
  have hl := bit l.isSome
  let r := (value t args w b f l).role
  have e : r = 6+8*t.val+4*(!b).toNat+2*f.isSome.toNat+l.isSome.toNat := rfl
  have k : ¬r < 6 := by omega
  have a : (r-6)/8 = t.val := by omega
  have c : (r-6)/4%2 = (!b).toNat := by clear a; omega
  have i : (r-6)/2%2 = f.isSome.toNat := by clear a c; omega
  have j : (r-6)%2 = l.isSome.toNat := by clear a c i; omega
  have art : args.length+f.isSome.toNat+l.isSome.toNat-f.isSome.toNat-l.isSome.toNat = args.length := by
    clear a c i j; omega
  change (pattern r).priority = _ ∧ _ + (pattern r).offset = _ ∧
    (pattern r).pad _ = _
  simp only [children,List.length_append,len,pattern,k,if_false,a,c,i,j,
    art]
  exact ⟨trivial,by clear a c i j; omega,trivial⟩

end Node

/-- First pass. All projection nodes use the same mark. -/
def rawLabels : Node.Labels Unit Nat (· < ·) where
  linear := numOrder
  high := 1
  mark _ := 0
  ceiling _ := by decide
  classes := 1
  group _ := 0

abbrev raw (n : Nat) := Node.data rawLabels n

theorem rawOrder (n : Nat) : Linear (raw n).earlier ∧ WellFounded (raw n).earlier :=
  (raw n).wellOrder Nat.lt_wfRel.wf

abbrev Scope (n : Nat) := Option ((raw n).Range × Nat)

variable {n c : Nat}

/-- Second pass. A label contains a raw rank and the position within
    that scope (secondary/main, projection priority, endpoint side).
    Only the number of constructor classes needs to be finite. -/
def fullLabels (group : (raw n).Range → Nat → Fin c) :
    Node.Labels (Scope n) (Mark (raw n).Range) (Mark.prior (raw n).earlier) where
  linear := markLinear (rawOrder n).1
  high := .ordinary
  mark
    | none => .initial
    | some (r,b) => .frame r b
  ceiling := by
    rintro (_ | ⟨x,b⟩) <;> exact fun h => h
  classes := c+1
  group
    | .frame r b => (group r b).succ
    | _ => 0

abbrev full (group : (raw n).Range → Nat → Fin c) := Node.data (fullLabels group) n

def rankPiece (group : (raw n).Range → Nat → Fin c) :
    Piece (full group).Range (full group).earlier where
  Raw := (raw n).Range
  less := (raw n).earlier
  raw := (raw n).rangeModel
  full := (full group).rangeModel

/-- No gap theorem, well-foundedness, or local monotonicity assumptions.
    All finite levels, any finite classification of the raw labels. -/
theorem rankOrder (group : (raw n).Range → Nat → Fin c) :
    Linear (full group).earlier ∧ WellFounded (full group).earlier :=
  (rankPiece group).wellOrder

/-- A family of expressions in a bounded set of point families needs
    only an injective assignment of its comparison values to the two
    constructors above. No embedding properties have to be supplied. -/
structure Representation (A : Type) (r : A → A → Prop) where
  priorities : Nat
  classes : Nat
  classify : (raw priorities).Range → Nat → Fin classes
  code : A → Node priorities (Scope priorities)
  root : ∀ a, (full classify).mark (code a) = .ordinary
  inj : ∀ {a b}, (full classify).value (code a) = (full classify).value (code b) → a = b
  compare : ∀ a b, r a b ↔ less (full classify).linear
    ((full classify).value (code a)) ((full classify).value (code b))

namespace Representation
variable {A : Type} {r : A → A → Prop} (e : Representation A r)
abbrev Label := Mark (raw e.priorities).Range
abbrev result (a : A) := (full e.classify).value (e.code a)

def piece : Piece A r where
  Raw := (raw e.priorities).Range
  less := (raw e.priorities).earlier
  raw := (raw e.priorities).rangeModel
  full := (full e.classify).model e.code e.root e.inj e.compare

include e in
theorem wellOrder : Linear r ∧ WellFounded r := e.piece.wellOrder
end Representation

end Projection.Code
#print axioms Projection.Code.rankOrder
