import OrderProof
/-!
The same comparison tree can be read in any larger finite fragment.
Transporting the labels by a strict map preserves and reflects the
recursive comparison, including both kinds of strong children.
The final theorem is on the actual interval cover of rows, with no
order, representation or well-foundedness hypothesis.
-/

noncomputable section
namespace Projection.Code
open PathOrder
namespace Rename

variable {I J : Type} (f : I → J)

def val : Value I → Value J :=
  Value.rec (motive_1 := fun _ => Value J) (motive_2 := fun _ => List (Field J))
    (motive_3 := fun _ => Field J) (fun _ v => .mk v) []
    (fun _ _ a l => a :: l) Token.num (fun b i _ u => .link b (f i) u)

def field : Field I → Field J
  | .num n => .num n
  | .link b i x => .link b (f i) (val f x)

theorem mk (l : List (Field I)) : val f (.mk l) = .mk (l.map (field f)) := by
  induction l with
  | nil => rfl
  | cons t s ih =>
    have e := congrArg row ih
    cases t
    · exact congrArg Value.mk (congrArg (List.cons _) e)
    · exact congrArg Value.mk (congrArg (List.cons _) e)

def slot : Slot I → Slot J
  | .inl (.inl n) => .inl (.inl n)
  | .inl (.inr i) => .inl (.inr (f i))
  | .inr x => .inr (val f x)

variable {r : I → I → Prop} {s : J → J → Prop} (h : Linear r) (k : Linear s)

theorem fields (x : Value I) :
    (spec k).fields (val f x) = ((spec h).fields x).map (slot f) := by
  cases x with
  | mk l =>
    rw [mk]
    change slots (l.map (field f)) = (slots l).map (slot f)
    unfold slots
    rw [List.flatMap_map,List.map_flatMap]
    congr 1
    funext a
    cases a <;> rfl

theorem dep (x : Value I) (u : Value J) :
    (order k).dep u (val f x) ↔ ∃ v, (order h).dep v x ∧ val f v = u := by
  cases x with
  | mk l =>
    rw [mk]
    change (∃ j, Token.link true j u ∈ l.map (field f)) ↔
      ∃ v, (∃ i, Token.link true i v ∈ l) ∧ val f v = u
    constructor
    · rintro ⟨j,m⟩
      obtain ⟨t,ht,e⟩ := List.mem_map.mp m
      cases t with
      | num => cases e
      | link b i v =>
        simp only [field,Token.link.injEq] at e
        exact ⟨v,⟨i,e.1 ▸ ht⟩,e.2.2⟩
    · rintro ⟨v,⟨i,m⟩,rfl⟩
      exact ⟨f i,List.mem_map.mpr ⟨_,m,rfl⟩⟩

variable (strict : ∀ {i j}, r i j → s (f i) (f j))
include strict

theorem lexMap {a b : List (Slot I)} (p : lex h a b)
    (localLt : ∀ x, .inr x ∈ a → ∀ y, .inr y ∈ b →
      less h x y → less k (val f x) (val f y)) :
    lex k (a.map (slot f)) (b.map (slot f)) := by
  induction p with
  | nil => exact .nil
  | rel l =>
    apply List.Lex.rel
    rename_i x _ y _
    rcases x with (x|i)|x <;> rcases y with (y|j)|y
    all_goals first | exact l | exact strict l | exact l.elim | exact trivial | skip
    exact localLt _ (by simp) _ (by simp) l
  | cons _ ih =>
    exact .cons (ih (fun x a y b => localLt x (.tail _ a) y (.tail _ b)))

theorem mono {x y : Value I} (p : less h x y) : less k (val f x) (val f y) := by
  suffices ∀ n, ∀ u v, (spec h).size u + (spec h).size v = n →
      less h u v → less k (val f u) (val f v) from this _ _ _ rfl p
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v eq uv
    apply ((order k).rule _ _).mpr
    rcases ((order h).rule _ _).mp uv with ⟨w,mem,e|l⟩|⟨l,a⟩
    · exact .inl ⟨_,(dep f h k v _).mpr ⟨_,mem,rfl⟩,.inl (congrArg _ e)⟩
    · have sm := (spec h).smaller ((spec h).present mem)
      exact .inl ⟨_,(dep f h k v _).mpr ⟨_,mem,rfl⟩,.inr (ih _ (by omega) u w rfl l)⟩
    right
    constructor
    · change lex k ((spec k).fields _) ((spec k).fields _)
      rw [fields f h k,fields f h k]
      apply lexMap f h k strict l
      intro i mi j mj
      have si := (spec h).smaller mi
      have sj := (spec h).smaller mj
      exact ih _ (by omega) i j rfl
    intro z mem
    obtain ⟨w,m,rfl⟩ := (dep f h k u z).mp mem
    have sm := (spec h).smaller ((spec h).present m)
    exact ih _ (by omega) w v rfl (a w m)

theorem reflects {x y : Value I} :
    less k (val f x) (val f y) ↔ less h x y := by
  refine ⟨?_,mono f h k strict⟩
  intro xy
  have no := (order k).strictLinear
  rcases (order h).strictLinear.2.2 x y with p|e|p
  · exact p
  · subst y; exact (no.1 _ xy).elim
  exact (no.1 _ (no.2.1 xy (mono f h k strict p))).elim

end Rename
end Projection.Code

namespace Projection.Code.Universe
open PathOrder
open Classical

/- An absolute label consists of a raw value, secondary/main, and the
   position (projection priority, comparison with the next point).
   No upper bound on the finite families is used in this type. -/
abbrev Absolute := Mark (Mark (Value Nat))
abbrev Row := Value Absolute
theorem labels : Linear (Mark.prior (Mark.prior (less numOrder))) :=
  markLinear (markLinear (order numOrder).strictLinear)
abbrev smaller := less labels

def liftMark (p : Nat) : Mark (raw p).Range → Absolute
  | .initial => .initial
  | .ordinary => .ordinary
  | .frame a b =>
    .frame (.frame a.val (if b < 2*p then 0 else 1)) (b - (if b < 2*p then 0 else 2*p))

theorem liftStrict (p : Nat) {a b} (lt : Mark.prior (raw p).earlier a b) :
    Mark.prior (Mark.prior (less numOrder)) (liftMark p a) (liftMark p b) := by
  cases a <;> cases b <;> simp only [liftMark,Mark.prior] at * <;>
    first | contradiction | trivial | skip
  rcases lt with l|⟨e,l⟩
  · exact .inl (.inl l)
  subst_vars
  simp only [true_and]
  split <;> split <;> simp <;> omega

def parts (x : Value Nat) : List (Value Nat) :=
  (row x).filterMap fun t => match t with | .link true _ a => some a | _ => none

def tag (x : Value Nat) : Nat :=
  match row x with | .num i :: _ => i - 1 | _ => 0

def coeff (x : Value Nat) : Nat :=
  match row x with | _ :: _ :: _ :: .num i :: _ => i | _ => 0

def last (x : Value Nat) := ((parts x).getLast?).getD Spine.empty
def first (x : Value Nat) := (parts x).headD Spine.empty

/-- Constructor of the index predecessor in the raw label. -/
def origin (x : Value Nat) : Nat :=
  let i := last x
  let u := first i
  let t := last i
  if i = Spine.one 1 then 0
  else if tag i ≠ 1 then 1
  else if u = Spine.one 1 then 2
  else if tag t = 1 ∧ first t = Spine.one 1 then 3
  else if t ≠ Spine.one 1 ∨ 1 < coeff i then 4
  else 5 + 2 * tag u + (if last u = Spine.one 1 then 1 else 0)

def pair {m n : Nat} (x : Fin m) (y : Fin n) : Fin (m*n) :=
  ⟨x.val + m * y.val,by
    have a := Nat.mul_le_mul_left m y.isLt
    rw [Nat.mul_succ] at a
    omega⟩

theorem pairLeft {m n : Nat} {x z : Fin m} {y w : Fin n} (e : pair x y = pair z w) :
    x = z := by
  have a := congrArg (fun t => t.val % m) e
  simp only [pair,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.isLt,
    Nat.mod_eq_of_lt z.isLt] at a
  exact Fin.ext a

def digit (n v : Nat) : Fin (n+1) := ⟨v % (n+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

def classify (p : Nat) (a : (raw p).Range) (pos : Nat) :
    Fin ((p+1) * ((4*p+1) * (4+2*p+1))) :=
  pair (digit p (tag a.val)) (pair (digit (4*p) pos) (digit (4+2*p) (origin a.val)))

abbrev size (m : Nat) := 32*(m+1)
abbrev stage (m : Nat) := full (classify (size m))
abbrev Tree (m : Nat) := Node (size m) (Scope (size m))
abbrev inject (m : Nat) := Rename.val (liftMark (size m))

theorem reflect (m : Nat) {x y} :
    smaller (inject m x) (inject m y) ↔ less (stage m).linear x y :=
  Rename.reflects (liftMark (size m)) (stage m).linear labels (liftStrict (size m))

theorem pairEq {m n : Nat} {x z : Fin m} {y w : Fin n} :
    pair x y = pair z w ↔ x = z ∧ y = w := by
  constructor
  · intro e
    have a := pairLeft e
    subst z
    have k : x.val + m*y.val = x.val + m*w.val := congrArg Fin.val e
    exact ⟨rfl,Fin.ext (Nat.mul_left_cancel (by omega) (Nat.add_left_cancel k))⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem digitEq {n i j : Nat} (lo : i ≤ n) (hi : j ≤ n) :
    digit n i = digit n j ↔ i = j := by
  rw [Fin.ext_iff]
  exact show i % (n+1) = j % (n+1) ↔ i = j by
    rw [Nat.mod_eq_of_lt (by omega : i < n+1),Nat.mod_eq_of_lt (by omega : j < n+1)]

def position (p : Nat) (main : Bool) (rank : Nat) (above : Bool) :=
  (if main then 2*p else 0) + 2*rank + above.toNat

theorem positionLt (p : Nat) (main : Bool) {rank : Nat} (r : rank < p) (above : Bool) :
    position p main rank above < 4*p := by
  cases main <;> cases above <;> simp [position] <;> omega

theorem originBound {p : Nat} {x : Value Nat} (a : tag (first (last x)) < p) :
    origin x ≤ 4+2*p := by
  simp only [origin]
  repeat' first | omega | split

theorem classEq {p : Nat} {a b : (raw p).Range} {i j : Nat}
    (ra : tag a.val < p) (rb : tag b.val < p)
    (ka : tag (first (last a.val)) < p) (kb : tag (first (last b.val)) < p)
    (ia : i < 4*p) (jb : j < 4*p) :
    classify p a i = classify p b j ↔
      tag a.val = tag b.val ∧ i = j ∧ origin a.val = origin b.val := by
  unfold classify
  rw [pairEq,pairEq,digitEq (Nat.le_of_lt ra) (Nat.le_of_lt rb),
    digitEq (Nat.le_of_lt ia) (Nat.le_of_lt jb),digitEq (originBound ka) (originBound kb)]

theorem positionEq {p i j : Nat} {a b c d : Bool} (hi : i < p) (hj : j < p) :
    position p a i c = position p b j d ↔ a = b ∧ i = j ∧ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [position] <;> omega

theorem liftPosition {p i : Nat} {x : (raw p).Range} (main high : Bool) (hi : i < p) :
    liftMark p (.frame x (position p main i high)) =
      .frame (.frame x.val main.toNat) (2*i+high.toNat) := by
  cases main <;> cases high <;> simp [position,liftMark] <;> split <;> simp_all <;> omega

def leaf {P : Type} (m : Nat) : Node (size m) P :=
  .value ⟨0,by unfold size; omega⟩ [] 0 false none none

def unary {P : Type} {m : Nat} (i : Nat) (hi : i < size m) (v : Node (size m) P) :
    Node (size m) P :=
  .value ⟨i,hi⟩ [v] 0 false none none

def one {P : Type} (m : Nat) : Node (size m) P :=
  unary (m := m) 2 (by unfold size; omega) (leaf m)

def omegaTree (m : Nat) : Tree m :=
  unary (m := m) 2 (by unfold size; omega) (one m)

def ceiling (m : Nat) : Tree m :=
  unary (m := m) 4 (by unfold size; omega) (one m)

theorem plainOne {P J : Type} (h : J) (m : Nat) :
    Spine.Plain h (one (P := P) m) (Spine.one h) :=
  .arg ⟨2,by unfold size; omega⟩ (by change 2 ≠ 1; decide) (.zero ⟨0,by unfold size; omega⟩ rfl)

variable {m k j : Nat}

def point {P : Type} (sm : k ≤ m) (u : Node (size m) P) : Node (size m) P :=
  unary (m := m) (32*k) (by unfold size; omega) u

theorem plainPoint {I P : Type} {u : Node (size m) P} {h : I} {v : Value I}
    (sm : k ≤ m) (p : Spine.Plain h u v) :
    Spine.Plain h (point sm u) (Spine.point h k v) :=
  .arg ⟨32*k,by unfold size; omega⟩ (by change 32*k ≠ 1; omega) p

def rawPoint (sm : k ≤ m) : (raw (size m)).Range :=
  ⟨Spine.point 1 k (Spine.one 1),_,rfl,
    Spine.Plain.read rawLabels (plainPoint sm (plainOne (P := Unit) 1 m))⟩

def place (m k : Nat) := 2*size m + 2*Spine.band (k-1)+1

def scope (m k : Nat) : Scope (size m) :=
  if h : k ≤ m then some (rawPoint h,place m k) else none

def mark (k : Nat) : Absolute :=
  .frame (.frame (Spine.point 1 k (Spine.one 1)) 1) (2*Spine.band (k-1)+1)

abbrev lab (m : Nat) := fullLabels (classify (size m))

theorem atScope (sm : k ≤ m) : (lab m).mark (scope m k) = .frame (rawPoint sm) (place m k) := by
  rw [scope,dif_pos sm]
  rfl

theorem renamed (sm : k ≤ m) : liftMark (size m) ((lab m).mark (scope m k)) = mark k := by
  have no : ¬place m k < 2*size m := by unfold place; omega
  have pos : place m k - 2*size m = 2*Spine.band (k-1)+1 := by unfold place; omega
  rw [atScope sm,liftMark,if_neg no,if_neg no,pos]
  rfl

theorem distinct (sm : k+j ≤ m) :
    Spine.distinguished (lab m) (scope m) (size m) k j := by
  constructor
  · intro i _ a
    rw [atScope (Nat.le_trans a sm)]
    intro h; cases h
  intro i t _ it up
  have ti := Nat.le_trans up sm
  have ii : i ≤ m := by omega
  rw [atScope ii,atScope ti]
  intro e
  let d := stage m
  have group {x : (raw (size m)).Range} {b : Nat} :
      d.group (.frame x b) = (classify (size m) x b).val+1+1 := by
    rw [Data.group,if_neg (by intro eq; cases eq)]
    rfl
  change d.group _ = d.group _ at e
  rw [group,group] at e
  have w := pairLeft (Fin.ext (Nat.succ.inj (Nat.succ.inj e)))
  have t0 : 32*t < size m+1 := by unfold size; omega
  have i0 : 32*i < size m+1 := by unfold size; omega
  have a : 32*i % (size m+1) = 32*t % (size m+1) := congrArg Fin.val w
  rw [Nat.mod_eq_of_lt t0,Nat.mod_eq_of_lt i0] at a
  omega

theorem makeChain (sm : k+j ≤ m) :
    ∃ x : Tree m, Spine.Chain (lab m).high (scope m) false k j x := by
  have om : Spine.Plain (lab m).high (omegaTree m) (Spine.omega (lab m).high) :=
    .arg ⟨2,by unfold size; omega⟩ (by change 2 ≠ 1; decide) (plainOne _ _)
  induction j generalizing k with
  | zero =>
    by_cases eq : k = 0
    · refine ⟨one m,.stop ?_⟩
      simp only [Spine.endValue,eq,↓reduceIte,Bool.false_eq_true]
      exact plainOne _ _
    · have h : k ≤ m := by omega
      refine ⟨point h (omegaTree m),.stop ?_⟩
      simp only [Spine.endValue,eq,↓reduceIte,Bool.false_eq_true]
      exact plainPoint h om
  | succ j ih =>
    obtain ⟨x,ch⟩ := ih (k := k+1) (by omega)
    have start : ∃ y : Tree m, Spine.Plain (lab m).high y (Spine.start (lab m).high k) := by
      unfold Spine.start
      split
      · exact ⟨_,plainOne _ m⟩
      exact ⟨_,plainPoint (by omega) (plainOne _ m)⟩
    obtain ⟨a,p⟩ := start
    have b : Spine.band k < size m := by unfold Spine.band size; split <;> omega
    exact ⟨_,.step ⟨_,b⟩ rfl p ch om⟩

abbrev top : Row := Spine.top .ordinary
abbrev diag := Spine.term (I := Absolute) .ordinary mark
abbrev localMark (m k : Nat) := (lab m).mark (scope m k)

theorem moveTail (sm : k+j ≤ m) :
    inject m (Spine.tail (lab m).high (localMark m) k j) =
      Spine.tail .ordinary mark k j := by
  induction j generalizing k with
  | zero => rw [Spine.tail,Spine.tail]; split <;> rfl
  | succ j ih =>
    rw [Spine.tail,Spine.tail]
    have st : inject m (Spine.start (lab m).high k) = Spine.start .ordinary k := by
      unfold Spine.start; split <;> rfl
    change Value.mk [_,_,.link true .ordinary (inject m (Spine.start (lab m).high k)),_,_,
      .link false (liftMark (size m) ((lab m).mark (scope m (k+1)))) (Spine.argument .ordinary
        (inject m (Spine.tail (lab m).high (localMark m) (k+1) j))),_,_] = _
    rw [st,renamed (by omega),ih (by omega)]
    rfl

/-- A row obtained at the stated finite fragment. Distinct spellings
    are identified by equality of the actual recursive rows. -/
def read (m : Nat) (x : Tree m) := inject m ((stage m).value x)
def Represents (m : Nat) (v : Row) (x : Tree m) :=
  (stage m).mark x = .ordinary ∧ read m x = v
def Imaged (m : Nat) (v : Row) := ∃ x : Tree m, Represents m v x

theorem topPlain (m : Nat) :
    Spine.Plain (lab m).high (ceiling m) (Spine.top (lab m).high) :=
  .arg ⟨4,by unfold size; omega⟩ (by change 4 ≠ 1; decide) (plainOne _ m)

theorem topRep (m : Nat) : Represents m top (ceiling m) := by
  refine ⟨rfl,?_⟩
  unfold read
  change inject m ((Spine.tree (lab m) (size m)).value _) = _
  rw [Spine.Plain.read (lab m) (topPlain m)]
  rfl

theorem diagRep (sm : j ≤ m) {x : Tree m}
    (ch : Spine.Chain (lab m).high (scope m) false 0 j x) :
    Represents m (diag j) x := by
  refine ⟨Spine.Chain.high (lab m) (scope m) ch,?_⟩
  have a : 0 + j ≤ m := by omega
  have row := Spine.Chain.read (lab m) (scope m) ch (distinct a)
  unfold read
  change inject m ((Spine.tree (lab m) (size m)).value _) = _
  rw [row]
  exact moveTail a

theorem advance {i j} (l : i < j) : smaller (diag i) (diag j) :=
  Spine.increasing .ordinary mark labels 0 i j l

theorem different (i : Nat) : diag i ≠ top := by
  intro h
  have a : Spine.term .ordinary mark i = Spine.top .ordinary := h
  have b := Spine.below (I := Absolute) .ordinary mark labels i
  rw [a] at b
  exact (order labels).strictLinear.1 _ b

theorem unique {i j} (eq : diag i = diag j) : i = j := by
  rcases Nat.lt_trichotomy i j with l|e|l
  · exact ((order labels).strictLinear.1 _ (show smaller (diag j) (diag j) by
      simpa [eq] using advance l)).elim
  · exact e
  exact ((order labels).strictLinear.1 _ (show smaller (diag j) (diag j) by
    simpa [eq] using advance l)).elim

/-- Choose the canonical spine when a row is one of the endpoints.
    No restrictions are imposed on the other trees. -/
def Canonical (m : Nat) (v : Row) (x : Tree m) :=
  Represents m v x ∧
  (v = top → Spine.Plain (lab m).high x (Spine.top (lab m).high)) ∧
  ∀ i, v = diag i → i ≤ m ∧ Spine.Chain (lab m).high (scope m) false 0 i x

theorem canonTop (m : Nat) : Canonical m top (ceiling m) :=
  ⟨topRep m,fun _ => topPlain m,fun i eq => (different i eq.symm).elim⟩

theorem canonDiag (sm : j ≤ m) : ∃ x, Canonical m (diag j) x := by
  obtain ⟨x,p⟩ := makeChain (k := 0) (j := j) (m := m) (by omega)
  refine ⟨x,diagRep sm p,fun e => (different j e).elim,?_⟩
  intro i eq
  cases unique eq
  exact ⟨sm,p⟩

theorem canonical {v : Row} (h : Imaged m v) (cap : ∀ i, v = diag i → i ≤ m) :
    ∃ x, Canonical m v x := by
  by_cases eq : v = top
  · subst v; exact ⟨_,canonTop m⟩
  by_cases isD : ∃ i, v = diag i
  · obtain ⟨i,e⟩ := isD
    subst v; exact canonDiag (cap i rfl)
  obtain ⟨x,p⟩ := h
  exact ⟨x,p,fun e => (eq e).elim,fun i e => (isD ⟨i,e⟩).elim⟩

def Fits (v : Row) (b : Nat) := ∀ m, b ≤ m → ∃ x, Canonical m v x
abbrev Carrier := {v : Row // ∃ b, Fits v b}

theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ j, P j → n ≤ j := by
  obtain ⟨n,p⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lo : ∃ j, j < n ∧ P j
    · obtain ⟨j,l,a⟩ := lo
      exact ih j l a
    exact ⟨n,p,fun j q => Nat.le_of_not_lt (fun l => lo ⟨j,l,q⟩)⟩

def level (a : Carrier) := Classical.choose (least a.property)
theorem fits (a : Carrier) : Fits a.val (level a) :=
  (Classical.choose_spec (least a.property)).1

abbrev Part (m : Nat) := {v : Carrier // level v ≤ m}
def tree (m : Nat) (x : Part m) := Classical.choose (fits x.val m x.property)
theorem specTree (m : Nat) (x : Part m) : Canonical m x.val.val (tree m x) :=
  Classical.choose_spec (fits x.val m x.property)

def space (m : Nat) : Representation (Part m) (fun x y => smaller x.val.val y.val.val) where
  priorities := size m
  classes := _
  classify := classify (size m)
  code := tree m
  root x := (specTree m x).1.1
  inj := by
    intro a b e
    apply Subtype.ext
    apply Subtype.ext
    exact (specTree m a).1.2.symm.trans ((congrArg (inject m) e).trans (specTree m b).1.2)
  compare := by
    intro a b
    rw [← (specTree m a).1.2,← (specTree m b).1.2]
    exact reflect m

def system : System Carrier where
  lt a b := smaller a.val b.val
  level := level
  pieces := space
  top := ⟨top,0,fun m _ => ⟨_,canonTop m⟩⟩
  diag j := ⟨diag j,j,fun _ h => canonDiag h⟩
  labels := scope
  chain m i h := ((specTree m ⟨_,h⟩).2.2 i rfl).2
  distinct m i h := distinct (k := 0) (j := i) (by
    simpa using ((specTree m ⟨_,h⟩).2.2 i rfl).1)
  plainTop m h := (specTree m ⟨_,h⟩).2.1 rfl

/-- The interval cover uses actual values, without a presupposed order
    on a notation or any supplied embedding, sequence or level function. -/
def available (v : Row) (b : Nat) := ∀ m, b ≤ m → Imaged m v
def interval (v : Row) := v = top ∨ ∃ i, available v (i+2) ∧
  (v = diag i ∨ smaller v (diag i)) ∧ (1 < i → smaller (diag (i-1)) v)

theorem bounded {v : Row} {i : Nat} (a : available v (i+2))
    (b : v = diag i ∨ smaller v (diag i)) : Fits v (i+2) := by
  intro m up
  refine canonical (a m up) ?_
  intro j eq
  subst v
  rcases b with e|l
  · have := unique e; omega
  by_cases h : j ≤ m
  · exact h
  have hi := advance (show i < j by omega)
  have r := (order labels).strictLinear
  exact (r.1 _ (r.2.1 l hi)).elim

theorem atLevel {a : Carrier} {b : Nat} (h : Fits a.val b) : level a ≤ b :=
  (Classical.choose_spec (least a.property)).2 b h

theorem member {v : Row} (h : interval v) : ∃ b, Fits v b := by
  rcases h with e|⟨i,a,b,_⟩
  · subst v; exact system.top.property
  exact ⟨_,bounded a b⟩

theorem covered (a : Carrier) (h : interval a.val) : system.layers.standard a := by
  rcases h with e|⟨i,level,upper,lower⟩
  · exact .inl (Subtype.ext e)
  refine .inr ⟨i,atLevel (bounded level upper),?_,lower⟩
  rcases upper with e|l
  · exact .inl (Subtype.ext e)
  exact .inr l

theorem present (i : Nat) : interval (diag i) := by
  refine .inr ⟨i,?_,.inl rfl,fun l => advance (by omega)⟩
  intro m l
  obtain ⟨x,p⟩ := canonDiag (j := i) (m := m) (by omega)
  exact ⟨x,p.1⟩

abbrev Standard := {v : Row // interval v}
abbrev prior (x y : Standard) := smaller x.val y.val

theorem wellFounded : WellFounded prior := by
  let includeRow (x : Standard) : Carrier := ⟨x.val,member x.property⟩
  let incl (x : Standard) : system.layers.Closed :=
    ⟨includeRow x,covered (includeRow x) x.property⟩
  exact InvImage.wf incl system.layers.wellFounded

theorem cofinal {v} (h : interval v) (proper : v ≠ top) : ∃ i, smaller v (diag i) := by
  rcases h with eq|⟨i,_,e|l,_⟩
  · exact (proper eq).elim
  · subst v; exact ⟨i+1,advance (Nat.lt_succ_self i)⟩
  exact ⟨i,l⟩

theorem wellOrder :
    Linear prior ∧ WellFounded prior ∧ interval top ∧
    (∀ i j, i < j → smaller (diag i) (diag j)) ∧
    (∀ i, interval (diag i) ∧ smaller (diag i) top) ∧
    ∀ v, interval v → v ≠ top → ∃ i, smaller v (diag i) := by
  have lin := (order labels).strictLinear
  refine ⟨⟨fun x => lin.1 x.val,fun a b => lin.2.1 a b,?_⟩,wellFounded,.inl rfl,
    fun _ _ => advance,fun i => ⟨present i,?_⟩,fun _ => cofinal⟩
  · intro x y
    rcases lin.2.2 x.val y.val with a|e|a
    · exact .inl a
    · exact .inr (.inl (Subtype.ext e))
    exact .inr (.inr a)
  exact Spine.below (I := Absolute) .ordinary mark labels i

theorem interval_iff (a : Carrier) : interval a.val ↔ system.layers.standard a := by
  refine ⟨covered a,?_⟩
  rintro (e|⟨i,h,b,l⟩)
  · subst a; exact .inl rfl
  refine .inr ⟨i,?_,?_,l⟩
  · intro m le
    obtain ⟨x,p⟩ := fits a m (Nat.le_trans h le)
    exact ⟨x,p.1⟩
  rcases b with e|u
  · exact .inl (congrArg Subtype.val e)
  exact .inr u

theorem reachable {T M : Type} (e : Explorer system T M) {a : Carrier} (w : e.reachable a) :
    interval a.val :=
  (interval_iff a).mpr (e.interval _ w)

theorem outside (n : Nat) :
    ¬interval (Spine.free .ordinary mark 0 (n+1)) := by
  intro h
  have root := Spine.freeTop (I := Absolute) .ordinary mark labels n
  have pr : Spine.free .ordinary mark 0 (n+1) ≠ Spine.top .ordinary := by
    intro eq
    rw [eq] at root
    exact (order labels).strictLinear.1 _ root
  obtain ⟨i,l⟩ := cofinal h pr
  have d := Spine.above_diagonal (I := Absolute) .ordinary mark labels 0 i (n+1)
  have r := (order labels).strictLinear
  exact r.1 _ (r.2.1 d l)

#print axioms wellOrder
#print axioms reachable
#print axioms outside

end Projection.Code.Universe
end
