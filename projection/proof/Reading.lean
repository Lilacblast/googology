import Fields

/-!
Attach gap embeddings to the unexpanded tree (no edges to the
derived maxima). A role specifies the local layout of the numeric
fields. The unbounded coefficient is stored separately.
-/
noncomputable section
namespace Projection.Code
open PathOrder

structure Layout where
  priority : Nat
  offset : Nat
  pad : Nat → Nat → List (Option Nat)

structure Data (A I : Type) (lt : I → I → Prop) where
  linear : Linear lt
  high : I
  mark : A → I
  ceiling : ∀ x, ¬ lt high (mark x)
  classOf : I → Nat
  classes : Nat
  classBound : ∀ x, classOf (mark x) < classes
  role : A → Nat
  roles : Nat
  roleBound : ∀ x, role x < roles
  pattern : Nat → Layout
  weight : A → Nat
  height : A → Nat
  kids : A → List A
  smaller : ∀ {x y}, x ∈ kids y → height x < height y

namespace Data
variable {A I : Type} {lt : I → I → Prop} (d : Data A I lt)
open Classical

def ordinary (i : I) : Bool := decide (i = d.high)

theorem ord_iff {i : I} : d.ordinary i = true ↔ i = d.high := by simp [ordinary]

def group (i : I) := if i = d.high then 0 else d.classOf i + 1

theorem group_high {i : I} : d.group i = d.group d.high ↔ i = d.high := by
  by_cases h : i = d.high <;> simp [group,h]

theorem same_high {i j : I} (eq : d.group i = d.group j) :
    d.ordinary i = d.ordinary j := by
  have e : i = d.high ↔ j = d.high := by rw [←d.group_high,eq,d.group_high]
  simp only [ordinary, e]

include d in
theorem le_cases {i j : I} (h : ¬ lt j i) : i = j ∨ lt i j :=
  (d.linear.2.2 _ _).elim Or.inr (fun e => e.elim Or.inl (h · |>.elim))

include d in
theorem le_trans {i j k : I} (ij : ¬ lt j i) (jk : ¬ lt k j) : ¬ lt k i := by
  intro ki
  rcases d.le_cases ij with e|l
  · exact jk (e ▸ ki)
  exact jk (d.linear.2.1 ki l)

def paint (x : A) := d.role x * (d.classes+1) + d.group (d.mark x)

theorem group_bound (x : A) : d.group (d.mark x) < d.classes+1 := by
  unfold group
  split
  · omega
  · exact Nat.succ_lt_succ (d.classBound x)

theorem paint_start (x : A) : d.role x * (d.classes+1) ≤ d.paint x :=
  Nat.le_add_right _ _

theorem paint_end {x : A} {r : Nat} (lt : d.role x < r) : d.paint x < r * (d.classes+1) := by
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right _ lt)
  change d.role x * (d.classes+1) + d.group (d.mark x) < (d.role x + 1) * (d.classes+1)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left (d.group_bound _) _

theorem unpaint {x y : A} (e : d.paint x = d.paint y) :
    d.role x = d.role y ∧ d.group (d.mark x) = d.group (d.mark y) := by
  have r : d.role x = d.role y := by
    rcases Nat.lt_trichotomy (d.role x) (d.role y) with l|r|l
    · exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (d.paint_end l) (d.paint_start y)) e).elim
    · exact r
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (d.paint_end l) (d.paint_start x)) e.symm).elim
  unfold paint at e
  exact ⟨r,Nat.add_left_cancel (r ▸ e)⟩

def base (p : A → A → Prop) : Forest A I where
  below i j := ¬ lt j i
  refl := d.linear.1
  trans := d.le_trans
  mark := d.mark
  classOf := d.group
  height := d.height
  child a x := a ∈ d.kids x
  smaller := d.smaller
  paired x y := ¬lt (d.mark y) (d.mark x) ∧ d.paint x = d.paint y ∧
    d.weight x ≤ d.weight y ∧ p x y
  labels := fun h => h.1
  kinds := fun h => (d.unpaint h.2.1).2

def matchKids (p : A → A → Prop) (x y : A) :=
  Gap.Fits (d.base p).Embed (d.kids x) (d.kids y)

theorem pathChange {i : I} {x y : A} {p q : A → A → Prop} (h : (d.base p).Path i x y) :
    (d.base q).Path i x y := by
  induction h with
  | same eq => exact .same eq
  | more _ a eq ih => exact .more ih a eq

theorem matchMono {p q : A → A → Prop} (inc : ∀ a b, p a b → q a b)
    {x y : A} (h : d.matchKids p x y) : d.matchKids q x y := by
  have aux {u v : List A} (z : Gap.Fits (d.base p).Embed u v) :
      Gap.Fits (d.base q).Embed u v := by
    induction z with
    | nil => exact .nil _
    | skip _ ih => exact .skip ih
    | pair ab _ ih =>
      obtain ⟨w,⟨l,e,c,r⟩,gap⟩ := ab
      exact .pair ⟨w,⟨l,e,c,inc _ _ r⟩,d.pathChange gap⟩ ih
  exact aux h

def matched (x y : A) :=
  ∃ p : A → A → Prop, (∀ a b, p a b → d.matchKids p a b) ∧ p x y

theorem peel {x y : A} (t : d.matched x y) : d.matchKids d.matched x y := by
  obtain ⟨p,h,xy⟩ := t
  exact d.matchMono (fun _ _ r => ⟨p,h,r⟩) (h _ _ xy)

theorem push {x y : A} (t : d.matchKids d.matched x y) : d.matched x y :=
  ⟨d.matchKids d.matched,fun _ _ h => d.matchMono (fun _ _ r => d.peel r) h,t⟩

abbrev forest := d.base d.matched

def finite : FiniteBranches d.forest := ⟨d.kids,Iff.rfl⟩

def shape : Shape d.forest where
  children := d.kids
  mem := Iff.rfl
  kind := d.paint
  count := d.roles * (d.classes+1)
  finite x := d.paint_end (d.roleBound x)
  weight := d.weight
  pair := fun l e w t => ⟨l,e,w,d.push t⟩

theorem edges : d.forest.Edges := by
  have aux {u v : List A} (t : Gap.Fits d.forest.Embed u v) {z} (mem : z ∈ u) :
      ∃ a ∈ v, d.forest.Embed z a := by
    induction t with
    | nil => cases mem
    | skip _ ih =>
      obtain ⟨a,h,e⟩ := ih mem
      exact ⟨a,.tail _ h,e⟩
    | pair h _ ih =>
      rcases List.mem_cons.mp mem with eq|m
      · exact ⟨_,.head _,eq.symm ▸ h⟩
      obtain ⟨a,ha,e⟩ := ih m
      exact ⟨a,.tail _ ha,e⟩
  intro x y a xy ax
  exact aux (d.peel xy.2.2.2) ax

def field (hard : Bool) (g : I → A → Value I) (x : A) : Field I :=
  .link (hard && d.ordinary (d.mark x)) (d.mark x) (g (d.mark x) x)

def block (hard : Bool) (g : I → A → Value I) (w : Nat)
    (pad : Nat → List (Option Nat)) (j : Nat) : List A → List (Field I)
  | [] => fill w (pad j)
  | a::as => fill w (pad j) ++ d.field hard g a :: block hard g w pad (j+1) as

theorem present {hard g w pad j l b i u} :
    .link b i u ∈ d.block hard g w pad j l ↔
      ∃ z ∈ l, d.field hard g z = .link b i u := by
  induction l generalizing j with
  | nil => simp [block,no_link]
  | cons a as ih =>
    simp only [block,List.mem_append,no_link,false_or,List.mem_cons,ih]
    constructor
    · rintro (e | ⟨z,hz,e⟩)
      · exact ⟨a,.inl rfl,e.symm⟩
      · exact ⟨z,.inr hz,e⟩
    rintro ⟨z,(e|hz),p⟩
    · exact .inl (e ▸ p.symm)
    exact .inr ⟨z,hz,p⟩

def finalPart (hard : Bool) (s : Option (Value I)) : List (Field I) :=
  match hard,s with
  | false,some y => [.link true d.high y]
  | _,_ => []

theorem in_final {hard s i u} :
    .link true i u ∈ d.finalPart hard s ↔ hard = false ∧ i = d.high ∧ s = some u := by
  cases hard <;> cases s <;> simp [finalPart,eq_comm]

def layout (x : A) := d.pattern (d.role x)

def main (x : A) (g : I → A → Value I) : List (Field I) :=
  [.num (d.layout x).priority,.num ((d.kids x).length+(d.layout x).offset)] ++
    d.block (d.ordinary (d.mark x)) g (d.weight x) ((d.layout x).pad (d.kids x).length)
      0 (d.kids x)

theorem in_main {x g i u} :
    .link true i u ∈ d.main x g ↔
      d.mark x = d.high ∧ i = d.high ∧
      ∃ z ∈ d.kids x, d.mark z = d.high ∧ g d.high z = u := by
  simp only [main,List.mem_append,List.mem_cons,List.not_mem_nil,reduceCtorEq,false_or,
    d.present,field,Token.link.injEq,Bool.and_eq_true,d.ord_iff]
  constructor
  · rintro ⟨z,m,⟨hx,hz⟩,e,v⟩
    exact ⟨hx,e.symm.trans hz,z,m,hz,hz ▸ v⟩
  rintro ⟨hx,ei,z,m,hz,v⟩
  exact ⟨z,m,⟨hx,hz⟩,hz.trans ei.symm,hz.symm ▸ v⟩

theorem block_congr {g u : I → A → Value I} {hard w pad j l}
    (same : ∀ z ∈ l, g (d.mark z) z = u (d.mark z) z) :
    d.block hard g w pad j l = d.block hard u w pad j l := by
  induction l generalizing j with
  | nil => rfl
  | cons a as ih =>
    rw [block,block,ih (fun z m => same z (.tail _ m))]
    simp only [field,same a (.head _)]

/-- Compute the dependent maximum only at a projection frame.
    The cutoff of the upper field stays fixed, while each child
    stored in the main row is read at its own mark. -/
def assemble (x : A) (g : I → A → Value I) (i : I) :=
  Value.mk (d.main x g ++
    d.finalPart (d.ordinary (d.mark x)) (cap d.linear d.finite g i x))

theorem assemble_congr {x : A} {g u : I → A → Value I}
    (sm : ∀ z, d.height z < d.height x → ∀ i, g i z = u i z) :
    d.assemble x g = d.assemble x u := by
  funext i
  unfold assemble main
  rw [d.block_congr (g := g) (u := u) (fun z m => sm z (d.smaller m) _),
    cap_congr d.linear d.finite (g := g) (u := u) (fun z v => sm z v.height_lt _)]

def step (x : A) (sm : ∀ z, d.height z < d.height x → I → Value I) :=
  d.assemble x (fun i z => if h : d.height z < d.height x then sm z h i else .mk [])

def read (i : I) (x : A) := (measure d.height).wf.fix (C := fun _ => I → Value I) d.step x i

theorem formula (x : A) (i : I) : d.read i x = d.assemble x d.read i := by
  conv => lhs; unfold read; rw [WellFounded.fix_eq]
  apply congrFun _ i
  apply d.assemble_congr
  intro z h j
  exact dif_pos h

def maximum (i : I) (x : A) := cap d.linear d.finite d.read i x

theorem strong (i : I) (x : A) (u : Value I) :
    (order d.linear).dep u (d.read i x) ↔
    (d.mark x = d.high ∧ ∃ z ∈ d.kids x, d.mark z = d.high ∧ d.read d.high z = u) ∨
    (d.mark x ≠ d.high ∧ d.maximum i x = some u) := by
  rw [d.formula]
  change (∃ j, .link true j u ∈ d.main x d.read ++ d.finalPart _ (d.maximum i x)) ↔ _
  simp only [List.mem_append,d.in_main,d.in_final,Bool.eq_false_iff,ne_eq,d.ord_iff]
  constructor
  · rintro ⟨j,(⟨h,_,rest⟩|⟨h,_,rest⟩)⟩
    · exact .inl ⟨h,rest⟩
    · exact .inr ⟨h,rest⟩
  rintro (⟨h,r⟩|⟨h,r⟩)
  · exact ⟨_,.inl ⟨h,rfl,r⟩⟩
  exact ⟨_,.inr ⟨h,rfl,r⟩⟩

theorem above {a : A} (h : d.forest.below d.high (d.mark a)) : d.mark a = d.high :=
  ((d.le_cases h).resolve_right (d.ceiling a)).symm

theorem cutoff {i x} (h : d.forest.Marked i x) (e : d.mark x = d.high) : i = d.high :=
  d.group_high.mp (h.2.trans (congrArg _ e))

theorem attained {i x u} (h : d.forest.Marked i x) (pr : (order d.linear).dep u (d.read i x)) :
    ∃ a, d.forest.Visible i a x ∧ d.read i a = u := by
  rcases (d.strong i x u).mp pr with ⟨hx,a,m,ha,e⟩|⟨_,m⟩
  · have eq := d.cutoff h hx
    subst i
    have ge : d.forest.below d.high (d.mark a) := ha ▸ d.forest.refl _
    exact ⟨a,⟨⟨a,m,.same ge⟩,(congrArg d.group ha).symm⟩,e⟩
  exact (cap_spec d.linear d.finite d.read i x).1 u m

theorem strongPath {a b} (p : d.forest.Path d.high a b) :
    Le (order d.linear) (d.read d.high a) (d.read d.high b) := by
  induction p with
  | same => exact .inl rfl
  | more prev ch hb ih =>
    have dep := (d.strong d.high _ _).mpr (.inl ⟨d.above hb,_,ch,d.above prev.ending,rfl⟩)
    exact ih.trans (.inr ((order d.linear).subterm dep))

theorem dominated {i x a} (h : d.forest.Marked i x) (v : d.forest.Visible i a x) :
    ∃ u, (order d.linear).dep u (d.read i x) ∧ Le (order d.linear) (d.read i a) u := by
  by_cases hx : d.mark x = d.high
  · have eq := d.cutoff h hx
    subst i
    obtain ⟨⟨b,ch,p⟩,_⟩ := v
    exact ⟨_,(d.strong _ _ _).mpr (.inl ⟨hx,b,ch,d.above p.ending,rfl⟩),d.strongPath p⟩
  obtain ⟨u,m,l⟩ := (cap_spec d.linear d.finite d.read i x).2 a v
  exact ⟨u,(d.strong _ _ _).mpr (.inr ⟨hx,m⟩),l⟩

end Data
end Projection.Code
