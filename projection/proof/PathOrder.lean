import Gap

/-!
Two recursive comparisons occur in the projection order. This proves
the common path-order argument. Labels already have a linear order.
Each recursive field has smaller size. Only designated fields (the
ordinary arguments and the exposed lower value, or the maximum inner
frame) have the subterm property.
-/

namespace Projection.PathOrder

variable {X L : Type}

def before (lt : L → L → Prop) (r : X → X → Prop) :
    L ⊕ X → L ⊕ X → Prop
  | .inl a, .inl b => lt a b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => r a b

def Linear (r : X → X → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧ (∀ {x y z}, r x y → r y z → r x z) ∧
  (∀ x y, r x y ∨ x = y ∨ r y x)

private theorem lex_trans {r : X → X → Prop} {a b c : List X}
    (localTrans : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ c, r i j → r j k → r i k)
    (ab : List.Lex r a b) (bc : List.Lex r b c) : List.Lex r a c := by
  induction ab generalizing c with
  | nil => cases bc <;> exact .nil
  | rel hij =>
    cases bc with
    | rel hjk => exact .rel (localTrans _ (by simp) _ (by simp) _ (by simp) hij hjk)
    | cons => exact .rel hij
  | cons _ ih =>
    cases bc with
    | rel hjk => exact .rel hjk
    | cons h =>
      exact .cons (ih (fun i hi j hj k hk =>
        localTrans i (.tail _ hi) j (.tail _ hj) k (.tail _ hk)) h)

private theorem lex_irrefl {r : X → X → Prop} {a : List X}
    (h : ∀ i ∈ a, ¬ r i i) : ¬ List.Lex r a a := by
  induction a with
  | nil => intro h'; cases h'
  | cons x xs ih =>
    intro h'
    cases h' with
    | rel hx => exact h x (by simp) hx
    | cons hxs => exact ih (fun i hi => h i (.tail _ hi)) hxs

private theorem lex_total {r : X → X → Prop} (a b : List X)
    (h : ∀ i ∈ a, ∀ j ∈ b, r i j ∨ i = j ∨ r j i) :
    List.Lex r a b ∨ a = b ∨ List.Lex r b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .inr (.inl rfl)
    | cons => exact .inl .nil
  | cons a as ih =>
    cases b with
    | nil => exact .inr (.inr .nil)
    | cons b bs =>
      rcases h a (by simp) b (by simp) with lt | eq | gt
      · exact .inl (.rel lt)
      · subst b
        rcases ih bs (fun i hi j hj => h i (.tail _ hi) j (.tail _ hj)) with l | e | g
        · exact .inl (.cons l)
        · exact .inr (.inl (by rw [e]))
        · exact .inr (.inr (.cons g))
      · exact .inr (.inr (.rel gt))

/-- X is the type of canonical comparison trees. The encoding lists
all fields, including weak ones. Different node sorts have disjoint
initial labels. The direction of dep is from a child to its parent. -/
structure Syntax (X L : Type) where
  label : L → L → Prop
  linear : Linear label
  size : X → Nat
  fields : X → List (L ⊕ X)
  injective : ∀ {x y}, fields x = fields y → x = y
  smaller : ∀ {x a}, Sum.inr a ∈ fields x → size a < size x
  dep : X → X → Prop
  present : ∀ {u x}, dep u x → Sum.inr u ∈ fields x

structure Scheme (X L : Type) extends Syntax X L where
  lt : X → X → Prop
  rule : ∀ x y, lt x y ↔
    (∃ v, dep v y ∧ (x = v ∨ lt x v)) ∨
    (List.Lex (before label lt) (fields x) (fields y) ∧ ∀ u, dep u x → lt u y)


namespace Syntax
variable (s : Syntax X L)

def clause (r : X → X → Prop) (x y : X) :=
  (∃ v, s.dep v y ∧ (x = v ∨ r x v)) ∨
  (List.Lex (before s.label r) (s.fields x) (s.fields y) ∧ ∀ u, s.dep u x → r u y)

private theorem changeLex {r q : X → X → Prop} {a b : List (L ⊕ X)}
    (agree : ∀ x, Sum.inr x ∈ a → ∀ y, Sum.inr y ∈ b → (r x y ↔ q x y))
    (h : List.Lex (before s.label r) a b) : List.Lex (before s.label q) a b := by
  induction h with
  | nil => exact .nil
  | rel h =>
    apply List.Lex.rel
    rename_i u _ v _
    cases u <;> cases v <;> simp only [before] at h ⊢
    · exact h
    · exact (agree _ (by simp) _ (by simp)).mp h
  | cons _ ih =>
    exact .cons (ih (fun x hx y hy => agree x (.tail _ hx) y (.tail _ hy)))

private theorem change {r q : X → X → Prop} {x y : X}
    (agree : ∀ a b, s.size a + s.size b < s.size x + s.size y → (r a b ↔ q a b)) :
    s.clause r x y ↔ s.clause q x y := by
  have left (u) (h : s.dep u x) : r u y ↔ q u y :=
    agree u y (Nat.add_lt_add_right (s.smaller (s.present h)) _)
  have right (v) (h : s.dep v y) : r x v ↔ q x v :=
    agree x v (Nat.add_lt_add_left (s.smaller (s.present h)) _)
  have both (a) (ha : Sum.inr a ∈ s.fields x) (b) (hb : Sum.inr b ∈ s.fields y) : r a b ↔ q a b :=
    agree a b (Nat.add_lt_add (s.smaller ha) (s.smaller hb))
  unfold clause
  constructor
  · rintro (⟨v,h,w⟩ | ⟨h,d⟩)
    · exact .inl ⟨v,h,w.imp_right (right v h).mp⟩
    · exact .inr ⟨s.changeLex both h,fun u hu => (left u hu).mp (d u hu)⟩
  · rintro (⟨v,h,w⟩ | ⟨h,d⟩)
    · exact .inl ⟨v,h,w.imp_right (right v h).mpr⟩
    · exact .inr ⟨s.changeLex (fun a ha b hb => (both a ha b hb).symm) h,
        fun u hu => (left u hu).mpr (d u hu)⟩

private def approx : Nat → X → X → Prop
  | 0 => fun _ _ => False
  | n+1 => s.clause (approx n)

def less (x y : X) := s.approx (s.size x + s.size y + 1) x y

private theorem stable (m n : Nat) (x y : X)
    (hm : s.size x + s.size y < m) (hn : s.size x + s.size y < n) :
    s.approx m x y ↔ s.approx n x y := by
  induction m generalizing n x y with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [approx, approx]
      exact s.change fun a b h => ih n a b (by omega) (by omega)

/-- Existence: the recursive equation follows just from the syntax.
    No transitivity or well-foundedness of the answer is needed. -/
def comparison : Scheme X L where
  toSyntax := s
  lt := s.less
  rule := by
    intro x y
    change s.approx (s.size x + s.size y + 1) x y ↔ s.clause s.less x y
    rw [approx]
    exact s.change fun a b h => s.stable _ _ a b h (Nat.lt_succ_self _)

theorem unique (r : X → X → Prop)
    (rule : ∀ x y, r x y ↔ s.clause r x y) (x y : X) : r x y ↔ s.less x y := by
  generalize e : s.size x + s.size y = n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    have unroll : s.less x y ↔ s.clause s.less x y := s.comparison.rule x y
    exact (rule x y).trans ((s.change fun a b h => ih _ (e ▸ h) a b rfl).trans unroll.symm)
end Syntax

namespace Scheme

variable (s : Scheme X L)

abbrev head (x y : X) := List.Lex (before s.label s.lt) (s.fields x) (s.fields y)

theorem subterm {x y : X} (h : s.dep x y) : s.lt x y :=
  (s.rule x y).mpr (.inl ⟨x, h, .inl rfl⟩)

theorem trans {x y z : X} (a : s.lt x y) (b : s.lt y z) : s.lt x z := by
  generalize hh : s.size x + s.size y + s.size z = n
  induction n using Nat.strongRecOn generalizing x y z with
  | ind n ih =>
    rcases (s.rule y z).mp b with ⟨v,hv,eq | yv⟩ | ⟨hyz,hb⟩
    · exact (s.rule x z).mpr (.inl ⟨v,hv,.inr (eq ▸ a)⟩)
    · have hv' := s.smaller (s.present hv)
      exact (s.rule x z).mpr (.inl ⟨v,hv,.inr (ih (s.size x + s.size y + s.size v) (by omega) a yv rfl)⟩)
    rcases (s.rule x y).mp a with ⟨v,hv,eq | xv⟩ | ⟨hxy,ha⟩
    · exact eq.symm ▸ hb v hv
    · have hv' := s.smaller (s.present hv)
      exact ih (s.size x + s.size v + s.size z) (by omega) xv (hb v hv) rfl
    apply (s.rule x z).mpr
    refine .inr ⟨lex_trans ?_ hxy hyz, ?_⟩
    · intro i hi j hj k hk h g
      cases i <;> cases j <;> cases k <;> simp only [before] at h g ⊢
      · exact s.linear.2.1 h g
      · have pi := s.smaller hi
        have pj := s.smaller hj
        have pk := s.smaller hk
        rename_i i j k
        exact ih (s.size i + s.size j + s.size k) (by omega) h g rfl
    · intro v hv
      have hv' := s.smaller (s.present hv)
      exact ih (s.size v + s.size y + s.size z) (by omega) (ha v hv) b rfl

theorem irrefl (x : X) : ¬ s.lt x x := by
  generalize hx : s.size x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    intro bad
    rcases (s.rule x x).mp bad with ⟨v,hv,eq | xv⟩ | ⟨hh,_⟩
    · have hv' := s.smaller (s.present hv)
      subst v
      omega
    · have hv' := s.smaller (s.present hv)
      exact ih (s.size v) (by omega) v rfl (s.trans (s.subterm hv) xv)
    · refine lex_irrefl ?_ hh
      intro i hi
      cases i with
      | inl i => exact s.linear.1 i
      | inr i => exact ih _ (hx ▸ s.smaller hi) i rfl

private theorem total_of_head {x y : X} (h : s.head x y)
    (hsmall : ∀ a, s.dep a x → s.lt a y ∨ a = y ∨ s.lt y a) :
    s.lt x y ∨ s.lt y x := by
  by_cases h' : ∀ a, s.dep a x → s.lt a y
  · exact .inl ((s.rule x y).mpr (.inr ⟨h,h'⟩))
  · obtain ⟨a,bad⟩ := Classical.not_forall.mp h'
    have da : s.dep a x := Classical.byContradiction fun nd => bad (fun d => (nd d).elim)
    rcases hsmall a da with lt | eq | gt
    · exact (bad (fun _ => lt)).elim
    · exact .inr (eq ▸ s.subterm da)
    · exact .inr ((s.rule y x).mpr (.inl ⟨a,da,.inr gt⟩))

theorem total (x y : X) : s.lt x y ∨ x = y ∨ s.lt y x := by
  generalize hxy : s.size x + s.size y = n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    have lex : s.head x y ∨ s.fields x = s.fields y ∨ s.head y x := by
      apply lex_total
      intro i hi j hj
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          rcases s.linear.2.2 i j with h | e | h
          · exact .inl h
          · exact .inr (.inl (by rw [e]))
          · exact .inr (.inr h)
        | inr => exact .inl trivial
      | inr i =>
        cases j with
        | inl => exact .inr (.inr trivial)
        | inr j =>
          have pi := s.smaller hi
          have pj := s.smaller hj
          rcases ih (s.size i + s.size j) (by omega) i j rfl with h | e | h
          · exact .inl h
          · exact .inr (.inl (by rw [e]))
          · exact .inr (.inr h)
    rcases lex with a | eq | b
    · have h := s.total_of_head a (fun v hv => by
        have pv := s.smaller (s.present hv)
        exact ih (s.size v + s.size y) (by omega) v y rfl)
      exact h.imp_right Or.inr
    · exact .inr (.inl (s.injective eq))
    · have h := s.total_of_head b (fun v hv => by
        have pv := s.smaller (s.present hv)
        exact ih (s.size v + s.size x) (by omega) v x rfl)
      exact h.symm.imp_right Or.inr

theorem strictLinear : Linear s.lt := ⟨s.irrefl,s.trans,s.total⟩

/-- The single override tested by the program suffices. -/
theorem branch {x y : X} (h : s.head x y) :
    s.lt x y ↔ ∀ u, s.dep u x → s.lt u y := by
  exact ⟨fun xy _ ux => s.trans (s.subterm ux) xy,
         fun all => (s.rule x y).mpr (.inr ⟨h,all⟩)⟩

theorem reverse_of_block {x y u : X} (dep : s.dep u x) (block : ¬ s.lt u y) :
    s.lt y x := by
  rcases s.total u y with lt | eq | gt
  · exact (block lt).elim
  · exact eq ▸ s.subterm dep
  · exact s.trans gt (s.subterm dep)

theorem monotone {x y : X} (h : x = y ∨ s.head x y)
    (children : ∀ u, s.dep u x → ∃ v, s.dep v y ∧ (u = v ∨ s.lt u v)) :
    x = y ∨ s.lt x y := by
  rcases h with e | h
  · exact .inl e
  right
  apply (s.branch h).mpr
  intro u hu
  obtain ⟨v,hv,e|l⟩ := children u hu
  · exact e.symm ▸ s.subterm hv
  · exact s.trans l (s.subterm hv)


/-- Values reachable by strong edges, including the starting value. -/
inductive Part (s : Scheme X L) (a : X) : X → Prop
  | here : Part s a a
  | up {x y} : Part s a x → s.dep x y → Part s a y

theorem Part.order {s : Scheme X L} {x y : X} (h : Part s x y) : x = y ∨ s.lt x y := by
  induction h with
  | here => exact .inl rfl
  | up _ dep ih =>
    right
    rcases ih with eq | xy
    · exact eq.symm ▸ s.subterm dep
    exact s.trans xy (s.subterm dep)

/-- The root priority of an ordinary value is its first field. This
    also treats a priority tie with deeper children, not just leaves. -/
structure Priority (s : Scheme X L) where
  ordinary : X → Prop
  tag : X → Nat
  closed : ∀ {x y}, ordinary y → s.dep x y → ordinary x
  first : ∀ {x y}, ordinary x → ordinary y → tag x < tag y → s.head x y

namespace Priority
variable {s : Scheme X L} (p : Priority s)

/-- A low root is less than y once all large roots reached by strong
    edges are below y. Every path that is cut off is controlled. -/
theorem via_parts {x y : X} (hx : p.ordinary x) (hy : p.ordinary y)
    (test : ∀ a, Part s a x → p.tag y ≤ p.tag a → s.lt a y) : s.lt x y := by
  generalize eq : s.size x = m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    by_cases high : p.tag y ≤ p.tag x
    · exact test x .here high
    apply (s.branch (p.first hx hy (by omega))).mpr
    intro u hu
    exact ih _ (eq ▸ s.smaller (s.present hu)) (p.closed hx hu)
      (fun a path => test a (.up path hu)) rfl

theorem top_lt {x y b : X} (hx : p.ordinary x) (hy : p.ordinary y)
    (attained : Part s b y) (bound : ∀ a, Part s a x → p.tag a < p.tag b) : s.lt x y := by
  have hb : p.ordinary b := by
    induction attained with
    | here => exact hy
    | up _ d ih => exact ih (p.closed hy d)
  have xb := p.via_parts hx hb (fun a h le => (Nat.not_le.mpr (bound a h) le).elim)
  rcases attained.order with eq | lt
  · exact eq ▸ xb
  exact s.trans xb lt

theorem peak_lt {x y b : X} (hx : p.ordinary x) (hy : p.ordinary y)
    (attained : Part s b x)
    (dominates : ∀ a, Part s a x → p.tag y ≤ p.tag a → a = b ∨ s.lt a b) :
    s.lt x y ↔ s.lt b y := by
  constructor
  · intro xy
    rcases attained.order with eq | lt
    · exact eq.symm ▸ xy
    exact s.trans lt xy
  · intro by'
    refine p.via_parts hx hy ?_
    intro a path high
    rcases dominates a path high with eq | lt
    · exact eq.symm ▸ by'
    exact s.trans lt by'

end Priority

end Scheme
/-!
Gap comparison. A node is an ordinary value or a projection frame. max
priority is reserved for the former. classOf distinguishes the bottom
projection from the higher ones. The cutoff stays fixed on a path.
-/

variable {A I : Type}

structure Forest (A I : Type) where
  below : I → I → Prop
  refl : ∀ i, below i i
  trans : ∀ {i j k}, below i j → below j k → below i k
  mark : A → I
  classOf : I → Nat
  height : A → Nat
  child : A → A → Prop
  smaller : ∀ {x y}, child x y → height x < height y
  paired : A → A → Prop
  labels : ∀ {x y}, paired x y → below (mark x) (mark y)
  kinds : ∀ {x y}, paired x y → classOf (mark x) = classOf (mark y)

namespace Forest
variable {f : Forest A I}

inductive Path (f : Forest A I) (i : I) (x : A) : A → Prop
  | same : f.below i (f.mark x) → Path f i x x
  | more {a b} : Path f i x a → f.child a b → f.below i (f.mark b) → Path f i x b

def Across (f : Forest A I) (i : I) (x y : A) :=
  ∃ a, f.child a y ∧ f.Path i x a

def Embed (f : Forest A I) (x t : A) :=
  ∃ y, f.paired x y ∧ f.Path (f.mark x) y t

def Visible (f : Forest A I) (i : I) (x y : A) :=
  f.Across i x y ∧ f.classOf i = f.classOf (f.mark x)

def Marked (f : Forest A I) (i : I) (x : A) :=
  f.below i (f.mark x) ∧ f.classOf i = f.classOf (f.mark x)

theorem Path.beginning {i : I} {a b : A} (p : f.Path i a b) : f.below i (f.mark a) := by
  induction p with
  | same h => exact h
  | more _ _ _ ih => exact ih

theorem Path.ending {i : I} {a b : A} (p : f.Path i a b) : f.below i (f.mark b) := by
  cases p with
  | same h => exact h
  | more _ _ h => exact h

theorem Path.lower {i j : I} {a b : A} (p : f.Path j a b) (ij : f.below i j) :
    f.Path i a b := by
  induction p with
  | same h => exact .same (f.trans ij h)
  | more _ e h ih => exact .more ih e (f.trans ij h)

theorem Path.join {i : I} {a b c : A} (p : f.Path i a b) (q : f.Path i b c) :
    f.Path i a c := by
  induction q with
  | same => exact p
  | more _ e h ih => exact .more ih e h

theorem Path.height_le {i : I} {a b : A} (p : f.Path i a b) :
    f.height a ≤ f.height b := by
  induction p with
  | same => exact Nat.le_refl _
  | more _ e _ ih => exact Nat.le_trans ih (Nat.le_of_lt (f.smaller e))

theorem Visible.height_lt {i : I} {a b : A} (p : f.Visible i a b) :
    f.height a < f.height b := by
  obtain ⟨⟨u,hu,pu⟩,_⟩ := p
  exact Nat.lt_of_le_of_lt pu.height_le (f.smaller hu)

theorem Visible.marked {i : I} {a b : A} (p : f.Visible i a b) : f.Marked i a := by
  obtain ⟨⟨_,_,pu⟩,h⟩ := p
  exact ⟨pu.beginning,h⟩

def Edges (f : Forest A I) := ∀ {x y a}, f.paired x y → f.child a x →
    ∃ b, f.child b y ∧ f.Embed a b

/-- An edge that skips intermediate nodes is harmless. Its gap is at
least the mark of its source child, which is itself at least i. -/
theorem Path.transfer (edges : f.Edges) {i : I} {a x : A} (p : f.Path i a x)
    {y : A} (pair : f.paired x y) : ∃ b, f.paired a b ∧ f.Path i b y := by
  induction p generalizing y with
  | same h => exact ⟨y,pair,.same (f.trans h (f.labels pair))⟩
  | more prev ch h ih =>
    obtain ⟨z,hz,w,pw,gap⟩ := edges pair ch
    obtain ⟨b,hb,pb⟩ := ih pw
    exact ⟨b,hb,.more (pb.join (gap.lower prev.ending)) hz (f.trans h (f.labels pair))⟩

theorem Visible.transfer (edges : f.Edges) {i : I} {a x y : A}
    (p : f.Visible i a x) (pair : f.paired x y) :
    ∃ b, f.paired a b ∧ f.Visible i b y := by
  obtain ⟨⟨u,hu,pu⟩,cl⟩ := p
  obtain ⟨v,hv,w,pw,gap⟩ := edges pair hu
  obtain ⟨b,hb,pb⟩ := pu.transfer edges pw
  exact ⟨b,hb,⟨v,hv,pb.join (gap.lower pu.ending)⟩,cl.trans (f.kinds hb)⟩

end Forest

def Le (s : Scheme X L) (x y : X) := x = y ∨ s.lt x y

theorem Le.trans {s : Scheme X L} {a b c : X} (ab : Le s a b) (bc : Le s b c) : Le s a c := by
  rcases ab with e | h
  · exact e.symm ▸ bc
  rcases bc with e | h'
  · exact .inr (e ▸ h)
  exact .inr (s.trans h h')

def Ordered (s : Scheme X L) (f : Forest A I) (read : I → A → X) (x y : A) :=
  f.below (f.mark x) (f.mark y) ∧
    (f.mark x = f.mark y → Le s (read (f.mark x) x) (read (f.mark y) y))

/-- Local checks on the encoding. The last clause only concerns one
lexicographic head after comparison of its fields. No monotonicity of
the entire recursive comparison is assumed. -/
structure Encoding (s : Scheme X L) (f : Forest A I) where
  read : I → A → X
  edges : f.Edges
  attained : ∀ {i x u}, f.Marked i x → s.dep u (read i x) →
    ∃ a, f.Visible i a x ∧ read i a = u
  dominated : ∀ {i x a}, f.Marked i x → f.Visible i a x →
    ∃ u, s.dep u (read i x) ∧ Le s (read i a) u
  fields : ∀ {i x y}, f.Marked i x → f.paired x y →
    (∀ {a b}, f.child a x → f.child b y → f.Embed a b → Ordered s f read a b) →
    (∀ u, s.dep u (read i x) → ∃ v, s.dep v (read i y) ∧ Le s u v) →
    read i x = read i y ∨ s.head (read i x) (read i y)

namespace Encoding
variable {s : Scheme X L} {f : Forest A I} (e : Encoding s f)

/-- The root can move down a whole path. Equal priority at the two roots
is the only case in which the payload comparison is needed. -/
theorem through {x t : A} (h : f.Embed x t)
    (root : ∀ y, f.paired x y → Le s (e.read (f.mark x) x) (e.read (f.mark x) y)) :
    Ordered s f e.read x t := by
  obtain ⟨y,pair,p⟩ := h
  refine ⟨p.ending,fun eq => ?_⟩
  have xy := root y pair
  rw [← eq]
  cases p with
  | same => exact xy
  | more prev ch _ =>
    have vis : f.Visible (f.mark x) y t := ⟨⟨_,ch,prev⟩,f.kinds pair⟩
    have mt : f.Marked (f.mark x) t := by rw [eq]; exact ⟨f.refl _,rfl⟩
    obtain ⟨u,hu,h⟩ := e.dominated mt vis
    exact xy.trans (h.trans (.inr (s.subterm hu)))

theorem paired_mono {x y : A} {i : I} (m : f.Marked i x) (pair : f.paired x y) :
    Le s (e.read i x) (e.read i y) := by
  generalize hsize : f.height x = n
  induction n using Nat.strongRecOn generalizing x y i with
  | ind n ih =>
    have my : f.Marked i y := ⟨f.trans m.1 (f.labels pair),m.2.trans (f.kinds pair)⟩
    have deps : ∀ u, s.dep u (e.read i x) → ∃ v, s.dep v (e.read i y) ∧ Le s u v := by
      intro u hu
      obtain ⟨a,ha,ea⟩ := e.attained m hu
      obtain ⟨b,pb,hb⟩ := ha.transfer e.edges pair
      obtain ⟨v,hv,hbv⟩ := e.dominated my hb
      have ab := ih (f.height a) (hsize ▸ ha.height_lt) ha.marked pb rfl
      exact ⟨v,hv,ea ▸ ab.trans hbv⟩
    have children : ∀ {a b}, f.child a x → f.child b y → f.Embed a b →
        Ordered s f e.read a b := by
      intro a b ha _ h
      apply e.through h
      intro z p
      exact ih (f.height a) (hsize ▸ f.smaller ha) ⟨f.refl _,rfl⟩ p rfl
    exact s.monotone (e.fields m pair children deps) deps

theorem embed_mono {x y : A} (p : f.Embed x y) : Ordered s f e.read x y :=
  e.through p (fun _ pair => e.paired_mono ⟨f.refl _,rfl⟩ pair)

/-- Pull the order back to any set of formulas whose roots are value
nodes. The only global combinatorial input is the gap tree theorem. -/
theorem wellFounded {B : Type} (code : B → A)
    (common : ∀ x y, f.mark (code x) = f.mark (code y))
    (gapTheorem : ∀ a : Nat → A, ∃ i j, i < j ∧ f.Embed (a i) (a j)) :
    WellFounded (fun x y => s.lt (e.read (f.mark (code x)) (code x))
      (e.read (f.mark (code y)) (code y))) := by
  classical
  let val := fun x => e.read (f.mark (code x)) (code x)
  let r := fun x y => s.lt (val x) (val y)
  change WellFounded r
  constructor
  intro top
  apply Classical.byContradiction
  intro notAcc
  let Bad := {x : B // ¬ Acc r x}
  have next : ∀ x : Bad, ∃ y : Bad, r y.val x.val := by
    intro x
    apply Classical.byContradiction
    intro none
    apply x.property
    constructor
    intro y hy
    exact Classical.byContradiction fun bad => none ⟨⟨y,bad⟩,hy⟩
  let seq : Nat → Bad := Nat.rec ⟨top,notAcc⟩ fun _ x => Classical.choose (next x)
  have down (n : Nat) : r (seq (n+1)).val (seq n).val := Classical.choose_spec (next (seq n))
  have strict : ∀ i j, i < j → r (seq j).val (seq i).val := by
    intro i j h
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i = j
      · subst i; exact down j
      exact s.trans (down j) (ih (by omega))
  obtain ⟨i,j,ij,embed⟩ := gapTheorem (fun n => code (seq n).val)
  have le : Le s (val (seq i).val) (val (seq j).val) :=
    (e.embed_mono embed).2 (common _ _)
  have lt : s.lt (val (seq j).val) (val (seq i).val) := strict i j ij
  rcases le with eq | gt
  · rw [eq] at lt
    exact s.irrefl _ lt
  · exact s.irrefl _ (s.trans gt lt)

end Encoding

variable {A I X L : Type} {f : Forest A I}

/-- Local node data. Kinds include the optional fields, the exact
    class, the position flag and the priority of an ordinary node.
    Weights carry the natural multiplicity at sum nodes. -/
structure Shape (f : Forest A I) where
  children : A → List A
  mem : ∀ {x y}, x ∈ children y ↔ f.child x y
  kind : A → Nat
  count : Nat
  finite : ∀ x, kind x < count
  weight : A → Nat
  pair : ∀ {x y}, f.below (f.mark x) (f.mark y) →
    kind x = kind y → weight x ≤ weight y →
    Gap.Fits f.Embed (children x) (children y) → f.paired x y

theorem Forest.dive {x y z} (h : f.Embed x y) (yz : f.child y z)
    (xz : f.below (f.mark x) (f.mark z)) : f.Embed x z := by
  obtain ⟨a,p,path⟩ := h
  exact ⟨a,p,.more path yz xz⟩

theorem Shape.gap (sh : Shape f)
    (marks : WellFounded (fun i j => ¬f.below j i)) (seq : Nat → A) :
    ∃ i j, i < j ∧ f.Embed (seq i) (seq j) := by
  classical
  let o : Gap.Order A := {
    emb := f.Embed
    prior := fun x y => ¬ f.below (f.mark y) (f.mark x)
    wf := InvImage.wf f.mark marks
    tr := fun xy yz => fun h => h (f.trans (Classical.byContradiction xy) (Classical.byContradiction yz))
    ht := f.height }
  let trees : Gap.Tree o := {
    children := sh.children
    kind := sh.kind
    kinds := sh.count
    finite := sh.finite
    weight := sh.weight
    shorter := fun h => f.smaller (sh.mem.mp h)
    dive := fun e h q => Forest.dive e (sh.mem.mp h) (Classical.byContradiction q)
    root := fun h k w e => ⟨_,sh.pair (Classical.byContradiction h) k w e,.same (Classical.byContradiction h)⟩ }
  exact trees.gap seq

/-- The mark itself is not a child in the gap tree. Its order is
    supplied by an earlier, simpler comparison. -/
structure Model (B I : Type) (lt : B → B → Prop) (prior : I → I → Prop) where
  Node : Type
  Value : Type
  Label : Type
  forest : Forest Node I
  marks : ∀ i j, (¬forest.below j i) ↔ prior i j
  shape : Shape forest
  scheme : Scheme Value Label
  enc : Encoding scheme forest
  code : B → Node
  common : ∀ a b, forest.mark (code a) = forest.mark (code b)
  inj : ∀ {a b}, enc.read (forest.mark (code a)) (code a) =
    enc.read (forest.mark (code b)) (code b) → a = b
  read : ∀ a b, lt a b ↔ scheme.lt (enc.read (forest.mark (code a)) (code a))
    (enc.read (forest.mark (code b)) (code b))

variable {B : Type} {lt : B → B → Prop} {orderI : I → I → Prop}

theorem Model.wellOrder (m : Model B I lt orderI) (w : WellFounded orderI) :
    Linear lt ∧ WellFounded lt := by
  have linear : Linear lt := by
    refine ⟨fun x h => m.scheme.irrefl _ ((m.read x x).mp h),?_,?_⟩
    · exact fun {x y z} a b => (m.read x z).mpr
        (m.scheme.trans ((m.read x y).mp a) ((m.read y z).mp b))
    · intro x y
      rw [m.read x y, m.read y x]
      rcases m.scheme.total (m.enc.read (m.forest.mark (m.code x)) (m.code x))
          (m.enc.read (m.forest.mark (m.code y)) (m.code y)) with h|h|h
      · exact .inl h
      · exact .inr (.inl (m.inj h))
      exact .inr (.inr h)
  refine ⟨linear,?_⟩
  have marks : WellFounded (fun i j => ¬m.forest.below j i) := by
    have eq : (fun i j => ¬ m.forest.below j i) = orderI :=
      funext (fun i => funext fun j => propext (m.marks i j))
    rw [eq]; exact w
  have eq : lt = fun x y => m.scheme.lt (m.enc.read (m.forest.mark (m.code x)) (m.code x))
      (m.enc.read (m.forest.mark (m.code y)) (m.code y)) :=
    funext (fun x => funext fun y => propext (m.read x y))
  rw [eq]
  exact m.enc.wellFounded m.code m.common (m.shape.gap marks)

inductive Mark (R : Type) where
  | initial
  | frame (scope : R) (position : Nat)
  | ordinary

namespace Mark
variable {R : Type} (r : R → R → Prop)

def prior : Mark R → Mark R → Prop
  | .initial,.initial => False
  | .initial,_ => True
  | _,.initial => False
  | .ordinary,_ => False
  | .frame ..,.ordinary => True
  | .frame a i,.frame b j => r a b ∨ (a = b ∧ i < j)

theorem wellFounded (w : WellFounded r) : WellFounded (prior r) := by
  have low : Acc (prior r) initial := by
    constructor; rintro (_|⟨a,b⟩|_) h <;> exact h.elim
  have middle (v : R) (b : Nat) : Acc (prior r) (frame v b) := by
    induction v using w.induction generalizing b with
    | h a ih =>
      induction b using Nat.strongRecOn with
      | ind b localIH =>
        constructor
        intro y small
        cases y with
        | initial => exact low
        | ordinary => exact small.elim
        | frame z c =>
          change r z a ∨ z = a ∧ c < b at small
          rcases small with l|⟨e,h⟩
          · exact ih _ l _
          subst z
          exact localIH c h
  constructor
  intro a
  cases a with
  | initial => exact low
  | frame x b => exact middle x b
  | ordinary =>
    constructor
    intro z small
    cases z with
    | initial => exact low
    | frame x b => exact middle x b
    | ordinary => exact small.elim
end Mark

/-- The first pass only has the two priorities of raw frame and ordinary
    node. The second pass uses raw values, the secondary/main flag and
    the two endpoints. -/
structure Piece (B : Type) (lt : B → B → Prop) where
  Raw : Type
  less : Raw → Raw → Prop
  raw : Model Raw Nat less (· < ·)
  full : Model B (Mark Raw) lt (Mark.prior less)

theorem Piece.wellOrder (p : Piece B lt) : Linear lt ∧ WellFounded lt :=
  p.full.wellOrder (Mark.wellFounded _ (p.raw.wellOrder Nat.lt_wfRel.wf).2)

end Projection.PathOrder
