import Std

/-!
A gap lemma for the finite ordered trees used by the comparison.
We work with an abstract family of nodes and their lists of children.
There is no bound on the well-ordered priorities, the size of a node,
its weight or the number of children. No imported WQO theorem is needed.

The proof uses the minimal-family method of Kříž. See A. Freund,
Reverse mathematics of a uniform Kruskal–Friedman theorem, §3, for the
background. Here a chain with stable finite prefixes replaces the ordinal
recursion. The embedding can be any relation satisfying the two local
rules Tree.dive and Tree.root.
-/

namespace Projection.Gap

variable {U : Type}

private theorem least {r : U → U → Prop} (wf : WellFounded r)
    {p : U → Prop} (ex : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → ¬ r y x := by
  classical
  obtain ⟨x,hx⟩ := ex
  induction x using wf.induction with
  | h x ih =>
    by_cases e : ∃ y, p y ∧ r y x
    · obtain ⟨y,py,h⟩ := e
      exact ih y h py
    exact ⟨x,hx,fun y py h => e ⟨y,py,h⟩⟩

def Chain (le : U → U → Prop) (c : U → Prop) :=
  ∀ x, c x → ∀ y, c y → le x y ∨ le y x

/- A proof of the maximal principle, so that the file runs with Std
   alone. Initial segments formed by the same choice function agree. -/
namespace Maximal

variable {le : U → U → Prop}

def lt (le : U → U → Prop) (x y : U) := le x y ∧ ¬ le y x
def pred (le : U → U → Prop) (c : U → Prop) (y x : U) := c x ∧ lt le x y

structure Segment (le : U → U → Prop) (next : (U → Prop) → U) (c : U → Prop) : Prop where
  chain : Chain le c
  least : ∀ p : U → Prop, (∃ x, c x ∧ p x) →
    ∃ x, c x ∧ p x ∧ ∀ y, c y → p y → ¬ lt le y x
  step : ∀ x, c x → x = next (pred le c x)

variable (tr : ∀ {x y z}, le x y → le y z → le x z)
variable (anti : ∀ {x y}, le x y → le y x → x = y)

include tr in
private theorem together {x y z} (h : lt le x y) (k : lt le y z) : lt le x z :=
  ⟨tr h.1 k.1,fun zx => h.2 (tr k.1 zx)⟩

include tr anti in
private theorem agree {next : (U → Prop) → U} {c d : U → Prop}
    (a : Segment le next c) (b : Segment le next d) (x : U) (cx : c x) :
    (d x ∧ pred le c x = pred le d x) ∨ (∀ t, d t → pred le c x t) := by
  classical
  let ok (z : U) := (d z ∧ pred le c z = pred le d z) ∨ (∀ t, d t → pred le c z t)
  change ok x
  apply Classical.byContradiction
  intro no
  obtain ⟨z,cz,bad,minz⟩ := a.least (fun w => ¬ok w) ⟨x,cx,no⟩
  have known : ∀ w, pred le c z w → d w ∧ pred le c w = pred le d w := by
    intro w hw
    have prior : ok w := Classical.byContradiction (fun e => minz w hw.1 e hw.2)
    rcases prior with win | sub
    · exact win
    exact (bad (.inr (fun t ht => ⟨(sub t ht).1,together (le := le) @tr (sub t ht).2 hw.2⟩))).elim
  have existsNew : ∃ u, d u ∧ ¬ pred le c z u := by
    apply Classical.byContradiction
    exact fun ne => bad (.inr fun t ht => Classical.byContradiction (fun h => ne ⟨t,ht,h⟩))
  obtain ⟨u,du,new,minu⟩ := b.least _ existsNew
  have eq : pred le c z = pred le d u := by
    funext w
    apply propext
    constructor
    · intro hw
      obtain ⟨dw,eq⟩ := known w hw
      refine ⟨dw,?_⟩
      have ne : ¬ le u w := by
        intro uw
        by_cases wu : le w u
        · exact new (anti wu uw ▸ hw)
        have prev : pred le d w u := ⟨du,uw,wu⟩
        rw [← eq] at prev
        exact new ⟨prev.1,together (le := le) @tr prev.2 hw.2⟩
      exact ⟨(b.chain _ dw _ du).resolve_right ne,ne⟩
    · intro hw
      exact Classical.byContradiction fun nq => minu w hw.1 nq hw.2
  have zu : z = u := (a.step z cz).trans ((congrArg next eq).trans (b.step u du).symm)
  subst u
  exact bad (.inl ⟨du,eq⟩)

include tr anti in
theorem exists_max (le_refl : ∀ x, le x x) (ub : ∀ c, Chain le c → ∃ u, ∀ x, c x → le x u) :
    ∃ x, ∀ y, le x y → le y x := by
  classical
  apply Classical.byContradiction
  intro none
  have advance (c : U → Prop) : ∃ z, Chain le c → ∀ x, c x → lt le x z := by
    by_cases h : Chain le c
    · obtain ⟨a,ha⟩ := ub c h
      have more : ∃ z, lt le a z := by
        apply Classical.byContradiction
        intro no
        exact none ⟨a,fun y ay => Classical.byContradiction (fun h => no ⟨y,ay,h⟩)⟩
      obtain ⟨z,az⟩ := more
      exact ⟨z,fun _ x hx => ⟨tr (ha x hx) az.1,fun zx => az.2 (tr zx (ha x hx))⟩⟩
    · obtain ⟨u,_⟩ := ub (fun _ => False) (fun _ h => h.elim)
      exact ⟨u,fun e => (h e).elim⟩
  let pick (c : U → Prop) := Classical.choose (advance c)
  let all (x : U) := ∃ c, Segment le pick c ∧ c x
  have chain : Chain le all := by
    rintro x ⟨c,a,cx⟩ y ⟨d,b,dy⟩
    rcases agree (le := le) @tr @anti a b x cx with h|h
    · exact b.chain _ h.1 _ dy
    exact .inr (h _ dy).2.1
  have before {c} (a : Segment le pick c) {x : U} (cx : c x) :
      pred le all x = pred le c x := by
    funext t
    apply propext
    constructor
    · rintro ⟨⟨d,b,dt⟩,tx⟩
      rcases agree (le := le) @tr @anti b a t dt with h|h
      · exact ⟨h.1,tx⟩
      exact (tx.2 (h _ cx).2.1).elim
    · exact fun h => ⟨⟨c,a,h.1⟩,h.2⟩
  have joined : Segment le pick all := by
    refine ⟨chain,?_,?_⟩
    · rintro p ⟨x,⟨c,a,cx⟩,px⟩
      obtain ⟨y,cy,py,hy⟩ := a.least p ⟨x,cx,px⟩
      refine ⟨y,⟨c,a,cy⟩,py,?_⟩
      intro z hz pz zy
      have pr : pred le all y z := ⟨hz,zy⟩
      rw [before a cy] at pr
      exact hy z pr.1 pz zy
    · rintro x ⟨c,a,cx⟩
      rw [before a cx]
      exact a.step x cx
  let u := pick all
  have above (x) (h : all x) : lt le x u := Classical.choose_spec (advance all) chain x h
  let more := fun x => all x ∨ x = u
  have added : Segment le pick more := by
    constructor
    · rintro x (hx|rfl) y (hy|rfl)
      · exact chain _ hx _ hy
      · exact .inl (above _ hx).1
      · exact .inr (above _ hy).1
      · exact .inl (le_refl _)
    · intro p hp
      by_cases e : ∃ x, all x ∧ p x
      · obtain ⟨x,hx,px,h⟩ := joined.least _ e
        refine ⟨x,.inl hx,px,?_⟩
        rintro y (hy|rfl) py
        · exact h y hy py
        exact fun yx => (above _ hx).2 yx.1
      obtain ⟨x,hx,px⟩ := hp
      rcases hx with h|rfl
      · exact (e ⟨_,h,px⟩).elim
      refine ⟨u,.inr rfl,px,?_⟩
      rintro y (hy|rfl) py yy
      · exact e ⟨_,hy,py⟩
      exact yy.2 yy.1
    · rintro x (hx|rfl)
      · have eq : pred le more x = pred le all x := by
          funext z
          apply propext
          constructor
          · rintro ⟨hz|rfl,zx⟩
            · exact ⟨hz,zx⟩
            exact ((above _ hx).2 zx.1).elim
          exact fun h => ⟨.inl h.1,h.2⟩
        rw [eq]
        exact joined.step _ hx
      have eq : pred le more u = all := by
        funext z
        apply propext
        constructor
        · rintro ⟨hz|rfl,zu⟩
          · exact hz
          exact (zu.2 zu.1).elim
        exact fun hz => ⟨.inl hz,above _ hz⟩
      rw [eq]
  have hu : all u := ⟨more,added,.inr rfl⟩
  exact (above u hu).2 (above u hu).1

end Maximal

/- An infinite partial sequence is a graph on natural indices. -/
abbrev Entry (X : Type) := Nat × X
abbrev Pool (X : Type) := Entry X → Prop

variable {X : Type}

structure Bad (emb : X → X → Prop) (s : Pool X) : Prop where
  many : ∀ n, ∃ p, s p ∧ n < p.1
  single : ∀ {p q}, s p → s q → p.1 = q.1 → p = q
  avoids : ∀ {p q}, s p → s q → p.1 < q.1 → ¬ emb p.2 q.2

def Follows (emb : X → X → Prop) (p q : Entry X) := p.1 < q.1 ∧ ¬ emb p.2 q.2
def Admits (emb : X → X → Prop) (P : Pool X) := ∃ s, Bad emb s ∧ ∀ p, s p → P p

namespace Bad
variable {emb : X → X → Prop} {s t : Pool X}

theorem restrictTo (b : Bad emb s) (sub : ∀ p, t p → s p)
    (many : ∀ n, ∃ p, t p ∧ n < p.1) : Bad emb t :=
  ⟨many,fun a c => b.single (sub _ a) (sub _ c),fun a c => b.avoids (sub _ a) (sub _ c)⟩

theorem after (b : Bad emb s) (n : Nat) : Bad emb (fun p => s p ∧ n < p.1) := by
  refine b.restrictTo (fun _ h => h.1) ?_
  intro m
  obtain ⟨p,h,lt⟩ := b.many (n+m)
  exact ⟨p,⟨h,by omega⟩,by omega⟩

theorem fromIndex (b : Bad emb s) (n : Nat) : Bad emb (fun p => s p ∧ n ≤ p.1) := by
  refine b.restrictTo (fun _ h => h.1) ?_
  intro m
  obtain ⟨p,h,lt⟩ := b.many (n+m)
  exact ⟨p,⟨h,by omega⟩,by omega⟩

end Bad

/- Greedy minimization does not minimize the index. At each stage it
   compares all possible next values that leave an infinite continuation. -/
namespace Greedy
variable {emb r : X → X → Prop} {P s : Pool X}

def canStart (emb : X → X → Prop) (P : Pool X) (p : Entry X) :=
  P p ∧ Admits emb (fun q => P q ∧ Follows emb p q)

theorem available (b : Bad emb s) {p} (hp : s p) (inc : ∀ z, s z → P z) :
    canStart emb P p := by
  refine ⟨inc _ hp, _, b.after p.1, ?_⟩
  rintro q ⟨hq,h⟩
  exact ⟨inc _ hq,h,b.avoids hp hq h⟩

structure Stage (emb : X → X → Prop) where
  pool : Pool X
  run : Admits emb pool

structure Minimal (emb r : X → X → Prop) (P s : Pool X) : Prop where
  bad : Bad emb s
  inside : ∀ p, s p → P p
  leastNext : ∀ {p}, s p → ∀ t, Bad emb t → (∀ z, t z → P z) →
    (∀ z, t z → p.1 ≤ z.1) →
    (∀ u, s u → u.1 < p.1 → ∀ z, t z → ¬ emb u.2 z.2) →
    ∀ z, t z → ¬ r z.2 p.2

theorem build (wf : WellFounded r) (start : Admits emb P) :
    ∃ s, Minimal emb r P s := by
  classical
  have possible (a : Stage emb) : ∃ p, canStart emb a.pool p ∧
      ∀ q, canStart emb a.pool q → ¬ r q.2 p.2 := by
    let eligible := fun x => ∃ i, canStart emb a.pool (i,x)
    have ex : ∃ x, eligible x := by
      obtain ⟨s,b,inc⟩ := a.run
      obtain ⟨p,hp,_⟩ := b.many 0
      exact ⟨p.2,p.1,available b hp inc⟩
    obtain ⟨x,⟨i,hi⟩,h⟩ := least wf ex
    exact ⟨(i,x),hi,fun q hq => h _ ⟨q.1,hq⟩⟩
  let choose (a : Stage emb) := Classical.choose (possible a)
  have spec (a : Stage emb) := Classical.choose_spec (possible a)
  let step (a : Stage emb) : Stage emb :=
    ⟨fun q => a.pool q ∧ Follows emb (choose a) q,(spec a).1.2⟩
  let a := fun (i : Nat) => Nat.rec (motive := fun _ => Stage emb) ⟨P,start⟩ (fun _ => step) i
  let f := fun i => choose (a i)
  have hit (i) : (a i).pool (f i) := (spec (a i)).1.1
  have prior (i j) (h : i < j) (p) (hp : (a j).pool p) : Follows emb (f i) p := by
    induction j with
    | zero => omega
    | succ j ih =>
      change (a j).pool p ∧ Follows emb (f j) p at hp
      by_cases e : i = j
      · exact e.symm ▸ hp.2
      exact ih (by omega) hp.1
  have increasing (i j) (h : i < j) : (f i).1 < (f j).1 := (prior i j h _ (hit j)).1
  have grow (i) : i ≤ (f i).1 := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.lt_of_le_of_lt ih (increasing _ _ (Nat.lt_succ_self i))
  let seq := fun p => ∃ i, f i = p
  refine ⟨seq,⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
  · exact fun n => ⟨f (n+1),⟨n+1,rfl⟩,grow (n+1)⟩
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ e
    rcases Nat.lt_trichotomy i j with l | h | g
    · exact ((Nat.ne_of_lt (increasing i j l)) e).elim
    · rw [h]
    · exact ((Nat.ne_of_lt (increasing j i g)) e.symm).elim
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ lt
    rcases Nat.lt_trichotomy i j with l | h | g
    · exact (prior i j l _ (hit _)).2
    · subst i; omega
    · exact (Nat.lt_asymm lt (increasing _ _ g)).elim
  · rintro p ⟨i,hi⟩
    have hp : (a i).pool p := hi ▸ hit i
    clear hi
    induction i with
    | zero => exact hp
    | succ i ih => exact ih hp.1
  · rintro _ ⟨i,rfl⟩ t b good starts compat z hz
    have ready (u) (hu : t u) : (a i).pool u := by
      have aux (j) (h : j ≤ i) : (a j).pool u := by
        induction j with
        | zero => exact good _ hu
        | succ j ih =>
          have lt := increasing j i h
          exact ⟨ih (by omega),Nat.lt_of_lt_of_le lt (starts _ hu),
            compat _ ⟨_,rfl⟩ lt _ hu⟩
      exact aux i (Nat.le_refl _)
    exact (spec (a i)).2 z (available b hz ready)

theorem Minimal.ordered (m : Minimal emb r P s)
    {p q} (hp : s p) (hq : s q) (l : p.1 < q.1) : ¬ r q.2 p.2 := by
  refine m.leastNext hp _ (m.bad.after p.1) (fun _ h => m.inside _ h.1)
    (fun _ h => Nat.le_of_lt h.2) ?_ q ⟨hq,l⟩
  rintro u hu small v ⟨hv,big⟩
  exact m.bad.avoids hu hv (Nat.lt_trans small big)

end Greedy

/- Priorities need only be well-founded, with a transitive non-strict
   order. The embedding relation need not be assumed transitive. -/
structure Order (X : Type) where
  emb : X → X → Prop
  prior : X → X → Prop
  wf : WellFounded prior
  tr : ∀ {x y z}, ¬ prior y x → ¬ prior z y → ¬ prior z x
  ht : X → Nat

namespace Order
variable (o : Order X)

def le (x y : X) := ¬ o.prior y x

/-- A lower node can be passed over whenever the original source
    priority allows the passage. This includes every immediate child. -/
def sub (p q : Entry X) :=
  p.1 = q.1 ∧ o.ht p.2 < o.ht q.2 ∧
    ∀ a, o.le a q.2 → o.emb a p.2 → o.emb a q.2

def under (s : Pool X) (p : Entry X) := ∃ q, s q ∧ o.sub p q
def down (t s : Pool X) := ∀ p, t p → o.under s p

theorem compose {p q r : Entry X} (h : o.sub p q) (k : o.sub q r)
    (up : o.le r.2 q.2) : o.sub p r :=
  ⟨h.1.trans k.1,Nat.lt_trans h.2.1 k.2.1,
    fun a ar ap => k.2.2 a ar (h.2.2 a (o.tr ar up) ap)⟩

structure Tight (s : Pool X) : Prop where
  bad : Bad o.emb s
  regular : ∀ {p q}, s p → s q → p.1 < q.1 → o.le p.2 q.2
  higher : ∀ {t}, Bad o.emb t → o.down t s →
    ∀ {p q}, t p → s q → p.1 = q.1 → o.le q.2 p.2

theorem passes {s t : Pool X} (b : Bad o.emb s)
    (regular : ∀ {p q}, s p → s q → p.1 < q.1 → o.le p.2 q.2)
    (d : o.down t s) {p q} (sp : s p) (tq : t q) (lt : p.1 < q.1) :
    ¬ o.emb p.2 q.2 := by
  obtain ⟨r,sr,h⟩ := d q tq
  have pr := Nat.lt_of_lt_of_eq lt h.1
  exact fun e => b.avoids sp sr pr (h.2.2 _ (regular sp sr pr) e)

theorem minimize {P s : Pool X} (g : Greedy.Minimal o.emb o.prior P s)
    (closed : ∀ {t}, Bad o.emb t → o.down t s → ∀ p, t p → P p) : o.Tight s := by
  refine ⟨g.bad,g.ordered,?_⟩
  intro t b d p q tp sq same
  refine g.leastNext sq _ (b.fromIndex q.1) (fun z h => closed b d z h.1)
    (fun _ h => h.2) ?_ p ⟨tp,Nat.le_of_eq same.symm⟩
  intro u hu l v hv
  exact o.passes g.bad g.ordered d hu hv.1 (Nat.lt_of_lt_of_le l hv.2)

theorem start (bad : ∃ s, Bad o.emb s) : ∃ s, o.Tight s := by
  obtain ⟨s,b⟩ := bad
  obtain ⟨t,h⟩ := Greedy.build o.wf (emb := o.emb) (P := fun _ => True)
    ⟨s,b,fun _ _ => trivial⟩
  exact ⟨t,o.minimize h (fun _ _ _ _ => trivial)⟩

theorem improve {s : Pool X} (h : o.Tight s) (ex : Admits o.emb (o.under s)) :
    ∃ t, o.Tight t ∧ o.down t s := by
  obtain ⟨t,g⟩ := Greedy.build o.wf ex
  have d : o.down t s := g.inside
  refine ⟨t,o.minimize g ?_,d⟩
  intro u _ k p hp
  obtain ⟨q,tq,pq⟩ := k _ hp
  obtain ⟨r,sr,qr⟩ := d _ tq
  exact ⟨r,sr,o.compose pq qr (h.higher g.bad d tq sr qr.1)⟩

/- A change at an index is permanent. Deleting an index requires a
   strict height decrease at that index or at an earlier one. -/
def reduced (p q : Entry X) := p = q ∨ o.sub p q ∧ o.le q.2 p.2
def refines (s t : Pool X) :=
  (∀ p, t p → ∃ q, s q ∧ o.reduced p q) ∧
  (∀ q, s q → ¬t q → ∃ p, t p ∧ p.1 ≤ q.1 ∧ ¬s p)

theorem sameIndex {p q} (h : o.reduced p q) : p.1 = q.1 :=
  h.elim (fun e => congrArg Prod.fst e) (fun e => e.1.1)

theorem lowerHeight {p q} (h : o.reduced p q) : o.ht p.2 ≤ o.ht q.2 := by
  rcases h with e|e
  · subst p; exact Nat.le_refl _
  exact Nat.le_of_lt e.1.2.1

theorem smaller {p q r} (h : o.reduced p q) (k : o.reduced q r) : o.reduced p r := by
  rcases h with e|⟨u,lu⟩
  · exact e.symm ▸ k
  rcases k with e|⟨v,lv⟩
  · subst r; exact .inr ⟨u,lu⟩
  exact .inr ⟨o.compose u v lv,o.tr lv lu⟩

theorem squeeze {p q r} (h : o.reduced p q) (k : o.reduced q r)
    (le : o.ht r.2 ≤ o.ht p.2) : p = q := by
  rcases h with e|e
  · exact e
  exact (Nat.not_lt.mpr (Nat.le_trans (o.lowerHeight k) le) e.1.2.1).elim

theorem reflexive (s) : o.refines s s :=
  ⟨fun p h => ⟨p,h,.inl rfl⟩,fun _ h no => (no h).elim⟩

theorem noReturn {s t u} (b : Bad o.emb s)
    (h : o.refines s t) (k : o.refines t u) {p} (up : u p) (sp : s p) : t p := by
  obtain ⟨q,tq,pq⟩ := k.1 p up
  obtain ⟨r,sr,qr⟩ := h.1 q tq
  have eq := b.single sp sr ((o.sameIndex pq).trans (o.sameIndex qr))
  subst r
  exact (o.squeeze pq qr (Nat.le_refl _)).symm ▸ tq

theorem transitive {s t u} (b : Bad o.emb s) (h : o.refines s t)
    (k : o.refines t u) : o.refines s u := by
  classical
  constructor
  · intro p up
    obtain ⟨q,tq,pq⟩ := k.1 p up
    obtain ⟨r,sr,qr⟩ := h.1 q tq
    exact ⟨r,sr,o.smaller pq qr⟩
  intro q sq nq
  have last {r} (tr : t r) (nr : ¬ u r) (rl : r.1 ≤ q.1) :
      ∃ p, u p ∧ p.1 ≤ q.1 ∧ ¬s p := by
    obtain ⟨p,up,l,nt⟩ := k.2 _ tr nr
    exact ⟨p,up,Nat.le_trans l rl,fun sp => nt (o.noReturn b h k up sp)⟩
  by_cases tq : t q
  · exact last tq nq (Nat.le_refl _)
  obtain ⟨r,tr,rl,nr⟩ := h.2 _ sq tq
  by_cases ur : u r
  · exact ⟨r,ur,rl,nr⟩
  exact last tr ur rl

theorem antisymm {s t} (b : Bad o.emb s) (c : Bad o.emb t)
    (h : o.refines s t) (k : o.refines t s) : s = t := by
  funext p
  exact propext ⟨fun hp => o.noReturn b h k hp hp,fun hp => o.noReturn c k h hp hp⟩

/-- Replace the tail starting at the first retained position and keep
    every earlier position. The prefix requirement makes limits infinite. -/
theorem splice {s} (a : o.Tight s) (ex : Admits o.emb (o.under s)) :
    ∃ u, o.Tight u ∧ o.refines s u ∧ s ≠ u := by
  classical
  obtain ⟨t,b,d⟩ := o.improve a ex
  obtain ⟨z,tz,_⟩ := b.bad.many 0
  obtain ⟨k,⟨w,tw,kw⟩,minimal⟩ := least Nat.lt_wfRel.wf
    (p := fun i => ∃ p, t p ∧ p.1 = i) ⟨z.1,z,tz,rfl⟩
  have first {p} (tp : t p) : k ≤ p.1 := Nat.le_of_not_lt (minimal _ ⟨p,tp,rfl⟩)
  let u : Pool X := fun p => (s p ∧ p.1 < k) ∨ t p
  have sub {p} (up : u p) : ∃ q, s q ∧ o.reduced p q := by
    rcases up with ⟨sp,_⟩ | tp
    · exact ⟨p,sp,.inl rfl⟩
    obtain ⟨q,sq,l⟩ := d p tp
    exact ⟨q,sq,.inr ⟨l,a.higher b.bad d tp sq l.1⟩⟩
  have wt : ¬ s w := by
    obtain ⟨q,sq,l⟩ := d w tw
    intro sw
    have e := a.bad.single sw sq l.1
    subst q
    exact Nat.lt_irrefl _ l.2.1
  have mixed {p q} (sp : s p) (tq : t q) (lp : p.1 < k) :
      o.le p.2 q.2 ∧ ¬ o.emb p.2 q.2 := by
    obtain ⟨r,sr,l⟩ := d _ tq
    have lt := Nat.lt_of_lt_of_le lp (first tq)
    exact ⟨o.tr (a.regular sp sr (Nat.lt_of_lt_of_eq lt l.1)) (a.higher b.bad d tq sr l.1),
      o.passes a.bad a.regular d sp tq lt⟩
  have bad : Bad o.emb u := by
    constructor
    · intro n
      obtain ⟨p,tp,h⟩ := b.bad.many n
      exact ⟨p,.inr tp,h⟩
    · rintro p q (⟨sp,lp⟩|tp) (⟨sq,lq⟩|tq) e
      · exact a.bad.single sp sq e
      · have := first tq; omega
      · have := first tp; omega
      exact b.bad.single tp tq e
    · rintro p q (⟨sp,lp⟩|tp) (⟨sq,lq⟩|tq) l
      · exact a.bad.avoids sp sq l
      · exact (mixed sp tq lp).2
      · have := first tp; omega
      exact b.bad.avoids tp tq l
  refine ⟨u,⟨bad,?_,?_⟩,⟨fun _ => sub,?_⟩,fun eq => wt (eq.symm ▸ Or.inr tw : s w)⟩
  · rintro p q (⟨sp,lp⟩|tp) (⟨sq,lq⟩|tq) l
    · exact a.regular sp sq l
    · exact (mixed sp tq lp).1
    · have := first tp; omega
    exact b.regular tp tq l
  · intro v bv dv p q vp uq pq
    rcases uq with ⟨sq,_⟩|tq
    · apply a.higher bv _ vp sq pq
      intro r vr
      obtain ⟨u',hu,ru⟩ := dv _ vr
      obtain ⟨y,sy,eq|⟨l,up⟩⟩ := sub hu
      · subst y; exact ⟨_,sy,ru⟩
      exact ⟨_,sy,o.compose ru l up⟩
    · refine b.higher (bv.fromIndex k) ?_ (p := p) ⟨vp,pq.symm ▸ first tq⟩ tq pq
      rintro r ⟨vr,lr⟩
      obtain ⟨w',h,rw⟩ := dv _ vr
      rcases h with ⟨_,l⟩|h
      · have := rw.1; omega
      exact ⟨w',h,rw⟩
  · intro q sq nq
    have n : ¬ q.1 < k := fun l => nq (.inl ⟨sq,l⟩)
    exact ⟨w,.inr tw,by omega,wt⟩


/- Chain limits. At a fixed position the height can decrease only
   finitely often. Finite-prefix stability and the deletion condition together
   prevent an infinite chain from losing its whole domain. -/
structure Family (c : Pool X → Prop) : Prop where
  nonempty : ∃ s, c s
  good : ∀ {s}, c s → o.Tight s
  chain : Chain o.refines c

variable {o} {c : Pool X → Prop}

def stable (o : Order X) (c : Pool X → Prop) (s : Pool X) (n : Nat) :=
  ∀ t, c t → o.refines s t → ∀ p, p.1 ≤ n → (t p ↔ s p)

def limit (o : Order X) (c : Pool X → Prop) (p : Entry X) :=
  ∃ s, c s ∧ ∀ t, c t → o.refines s t → t p

namespace Family
variable (h : o.Family c)
include h

theorem common {s t} (cs : c s) (ct : c t) :
    ∃ u, c u ∧ o.refines s u ∧ o.refines t u := by
  rcases h.chain s cs t ct with st|ts
  · exact ⟨t,ct,st,o.reflexive _⟩
  exact ⟨s,cs,o.reflexive _,ts⟩

theorem position (i : Nat) : ∃ s, c s ∧
    ∀ t, c t → o.refines s t → ∀ p : Entry X, p.1 = i → (t p ↔ s p) := by
  classical
  by_cases e : ∀ s, c s → ∃ p, s p ∧ p.1 = i
  · let heights (k : Nat) := ∃ s, c s ∧ ∃ p, s p ∧ p.1 = i ∧ o.ht p.2 = k
    have ex : ∃ k, heights k := by
      obtain ⟨s,cs⟩ := h.nonempty
      obtain ⟨p,hp,hi⟩ := e _ cs
      exact ⟨_,s,cs,p,hp,hi,rfl⟩
    obtain ⟨k,⟨s,cs,p,sp,pi,pk⟩,minH⟩ := least Nat.lt_wfRel.wf ex
    refine ⟨s,cs,?_⟩
    intro t ct st v vi
    obtain ⟨q,tq,qi⟩ := e _ ct
    obtain ⟨r,sr,qr⟩ := st.1 q tq
    have rp := (h.good cs).bad.single sr sp ((o.sameIndex qr).symm.trans (qi.trans pi.symm))
    subst r
    have eq : q = p := by
      rcases qr with eq|l
      · exact eq
      exact (minH _ ⟨t,ct,q,tq,qi,rfl⟩ (Nat.lt_of_lt_of_eq l.1.2.1 pk)).elim
    subst q
    constructor
    · intro tv
      exact ((h.good ct).bad.single tv tq (vi.trans pi.symm)).symm ▸ sp
    · intro sv
      exact ((h.good cs).bad.single sv sp (vi.trans pi.symm)).symm ▸ tq
  have missing : ∃ s, c s ∧ ¬ ∃ p, s p ∧ p.1 = i := by
    apply Classical.byContradiction
    exact fun no => e (fun s cs => Classical.byContradiction fun m => no ⟨s,cs,m⟩)
  obtain ⟨s,cs,none⟩ := missing
  refine ⟨s,cs,?_⟩
  intro t _ st p pi
  constructor
  · intro tp
    obtain ⟨q,sq,pq⟩ := st.1 p tp
    exact (none ⟨q,sq,(o.sameIndex pq).symm.trans pi⟩).elim
  exact fun sp => (none ⟨p,sp,pi⟩).elim

theorem stabilizes (n : Nat) : ∃ s, c s ∧ o.stable c s n := by
  induction n with
  | zero =>
    obtain ⟨s,cs,h0⟩ := h.position 0
    exact ⟨s,cs,fun t ct st p l => h0 _ ct st _ (by omega)⟩
  | succ n ih =>
    obtain ⟨s,cs,pre⟩ := ih
    obtain ⟨t,ct,last⟩ := h.position (n+1)
    obtain ⟨u,cu,su,tu⟩ := h.common cs ct
    refine ⟨u,cu,?_⟩
    intro v cv uv p l
    by_cases sn : p.1 ≤ n
    · have sv := o.transitive (h.good cs).bad su uv
      exact (pre _ cv sv _ sn).trans (pre _ cu su _ sn).symm
    have tv := o.transitive (h.good ct).bad tu uv
    exact (last _ cv tv p (by omega)).trans (last _ cu tu p (by omega)).symm

theorem decided {s n} (cs : c s) (fixed : o.stable c s n) {p : Entry X}
    (pn : p.1 ≤ n) : o.limit c p ↔ s p := by
  constructor
  · rintro ⟨t,ct,ht⟩
    obtain ⟨u,cu,su,tu⟩ := h.common cs ct
    exact (fixed _ cu su p pn).mp (ht _ cu tu)
  exact fun sp => ⟨s,cs,fun t ct st => (fixed _ ct st p pn).mpr sp⟩

theorem above {s} (cs : c s) : o.refines s (o.limit c) := by
  constructor
  · rintro p ⟨t,ct,ht⟩
    obtain ⟨u,cu,su,tu⟩ := h.common cs ct
    exact su.1 _ (ht u cu tu)
  intro q sq gone
  obtain ⟨t,ct,ht⟩ := h.stabilizes q.1
  obtain ⟨u,cu,su,tu⟩ := h.common cs ct
  have same {p : Entry X} (l : p.1 ≤ q.1) : o.limit c p ↔ u p :=
    (h.decided ct ht l).trans (ht _ cu tu _ l).symm
  obtain ⟨p,up,l,ns⟩ := su.2 q sq (fun uq => gone ((same (Nat.le_refl _)).mpr uq))
  exact ⟨p,(same l).mpr up,l,ns⟩

theorem unbounded (n : Nat) : ∃ p, o.limit c p ∧ n < p.1 := by
  classical
  obtain ⟨s,cs,fixed⟩ := h.stabilizes n
  obtain ⟨x,sx,nx⟩ := (h.good cs).bad.many n
  obtain ⟨i,⟨p,sp,np,pi⟩,minI⟩ := least Nat.lt_wfRel.wf
    (p := fun i => ∃ p, s p ∧ n < p.1 ∧ p.1 = i) ⟨x.1,x,sx,nx,rfl⟩
  obtain ⟨t,ct,ht⟩ := h.stabilizes i
  obtain ⟨u,cu,su,tu⟩ := h.common cs ct
  have chooseP : ∃ q, u q ∧ q.1 = i := by
    by_cases up : u p
    · exact ⟨p,up,pi⟩
    obtain ⟨q,uq,l,ns⟩ := su.2 _ sp up
    have nq : n < q.1 := Nat.lt_of_not_ge (fun k => ns ((fixed u cu su q k).mp uq))
    obtain ⟨r,sr,qr⟩ := su.1 q uq
    have same := o.sameIndex qr
    have below : ¬q.1 < i := minI q.1 ⟨r,sr,by omega,same.symm⟩
    exact ⟨q,uq,by omega⟩
  obtain ⟨q,uq,qi⟩ := chooseP
  have le : q.1 ≤ i := Nat.le_of_eq qi
  exact ⟨q,(h.decided ct ht le).mpr ((ht u cu tu q le).mp uq),by omega⟩

theorem closed : o.Tight (o.limit c) := by
  have together {p q} (lp : o.limit c p) (lq : o.limit c q) : ∃ s, c s ∧ s p ∧ s q := by
    obtain ⟨s,cs,fix⟩ := h.stabilizes (p.1+q.1)
    exact ⟨s,cs,(h.decided cs fix (p := p) (by omega)).mp lp,
      (h.decided cs fix (p := q) (by omega)).mp lq⟩
  refine ⟨⟨h.unbounded,?_,?_⟩,?_,?_⟩
  · intro p q lp lq e
    obtain ⟨_,cs,sp,sq⟩ := together lp lq
    exact (h.good cs).bad.single sp sq e
  · intro p q lp lq l
    obtain ⟨_,cs,sp,sq⟩ := together lp lq
    exact (h.good cs).bad.avoids sp sq l
  · intro p q lp lq l
    obtain ⟨_,cs,sp,sq⟩ := together lp lq
    exact (h.good cs).regular sp sq l
  · intro t b d p q tp lq pq
    obtain ⟨s,cs,_,sq⟩ := together lq lq
    apply (h.good cs).higher b _ tp sq pq
    intro r tr
    obtain ⟨x,hx,rx⟩ := d _ tr
    obtain ⟨y,sy,eq|⟨l,up⟩⟩ := (h.above cs).1 _ hx
    · subst y; exact ⟨_,sy,rx⟩
    exact ⟨_,sy,o.compose rx l up⟩

end Family

/-- The special case of Kříž's minimality principle needed for trees:
    a regular bad family with no bad family of lower nodes at the same
    positions. It also works with a non-injective priority map. -/
theorem minimal (o : Order X) (bad : ∃ s, Bad o.emb s) :
    ∃ s, o.Tight s ∧ ¬Admits o.emb (o.under s) := by
  classical
  let D := {s : Pool X // o.Tight s}
  let le : D → D → Prop := fun a b => o.refines a.val b.val
  have trans : ∀ {a b c}, le a b → le b c → le a c :=
    fun {a _ _} h k => o.transitive a.property.bad h k
  have anti : ∀ {a b}, le a b → le b a → a = b :=
    fun {a b} h k => Subtype.ext (o.antisymm a.property.bad b.property.bad h k)
  have upper (d : D → Prop) (chain : Chain le d) : ∃ u, ∀ x, d x → le x u := by
    by_cases empty : ¬ ∃ x, d x
    · obtain ⟨s,b⟩ := o.start bad
      exact ⟨⟨s,b⟩,fun x dx => (empty ⟨x,dx⟩).elim⟩
    obtain ⟨x,dx⟩ := (Classical.byContradiction (fun h => empty h) : ∃ x, d x)
    let c := fun s => ∃ y : D, d y ∧ y.val = s
    have family : o.Family c := by
      refine ⟨⟨x.val,x,dx,rfl⟩,?_,?_⟩
      · rintro _ ⟨z,_,rfl⟩
        exact z.property
      rintro _ ⟨u,du,rfl⟩ _ ⟨v,dv,rfl⟩
      exact chain u du v dv
    exact ⟨⟨_,family.closed⟩,fun a da => family.above ⟨a,da,rfl⟩⟩
  obtain ⟨a,ma⟩ := Maximal.exists_max (le := le) @trans @anti (fun _ => o.reflexive _) upper
  refine ⟨a.val,a.property,?_⟩
  intro ex
  obtain ⟨u,hu,ref,ne⟩ := o.splice a.property ex
  exact ne (o.antisymm a.property.bad hu.bad ref (ma ⟨u,hu⟩ ref))

end Order

/- Infinite selections on the original indices, without relabelling. -/
def unbounded (s : Pool X) := ∀ n, ∃ p, s p ∧ n < p.1

def joint (r : X → X → Prop) (s : Pool X) :=
  ∀ p, s p → ∀ q, s q → p.1 < q.1 → r p.2 q.2

private theorem split {s : Pool X} (wide : unbounded s) (test : Entry X → Prop) :
    unbounded (fun p => s p ∧ test p) ∨ unbounded (fun p => s p ∧ ¬test p) := by
  classical
  by_cases h : unbounded (fun p => s p ∧ test p)
  · exact .inl h
  have miss : ∃ i, ¬ ∃ p, (s p ∧ test p) ∧ i < p.1 :=
    Classical.byContradiction (fun e => h (fun i => Classical.byContradiction fun n => e ⟨i,n⟩))
  obtain ⟨i,none⟩ := miss
  right
  intro n
  obtain ⟨p,hp,l⟩ := wide (i+n)
  exact ⟨p,⟨hp,fun t => none ⟨p,⟨hp,t⟩,by omega⟩⟩,by omega⟩

private theorem pigeonhole {s : Pool X} (color : X → Nat) (k : Nat)
    (wide : unbounded s) (small : ∀ p, s p → color p.2 < k) :
    ∃ t : Pool X, (∀ p, t p → s p) ∧ unbounded t ∧
      joint (fun x y => color x = color y) t := by
  induction k generalizing s with
  | zero =>
    obtain ⟨p,sp,_⟩ := wide 0
    exact (Nat.not_lt_zero _ (small p sp)).elim
  | succ k ih =>
    rcases split wide (fun p => color p.2 = k) with yes|no
    · exact ⟨_,fun _ h => h.1,yes,fun _ a _ b _ => a.2.trans b.2.symm⟩
    have fewer : ∀ p : Entry X, s p ∧ color p.2 ≠ k → color p.2 < k := by
      rintro p ⟨hp,ne⟩
      have := small _ hp
      omega
    obtain ⟨t,sub,w,e⟩ := ih no fewer
    exact ⟨t,fun _ h => (sub _ h).1,w,e⟩

private theorem homogeneous {s : Pool X} (wide : unbounded s) (r : X → X → Prop) :
    ∃ t : Pool X, (∀ p, t p → s p) ∧ unbounded t ∧
      (joint r t ∨ joint (fun x y => ¬r x y) t) := by
  classical
  let State := {u : Pool X // unbounded u}
  let head (a : State) := Classical.choose (a.property 0)
  have keep (a : State) : a.val (head a) := (Classical.choose_spec (a.property 0)).1
  let later (a : State) (p : Entry X) := a.val p ∧ (head a).1 < p.1
  let yes (a : State) := unbounded (fun p => later a p ∧ r (head a).2 p.2)
  let next (a : State) : State :=
    ⟨fun p => later a p ∧ (r (head a).2 p.2 ↔ yes a),by
      have more : unbounded (later a) := by
        intro n
        obtain ⟨p,h,l⟩ := a.property (n+(head a).1)
        exact ⟨p,⟨h,by omega⟩,by omega⟩
      intro n
      by_cases h : yes a
      · obtain ⟨p,⟨l,u⟩,gt⟩ := h n
        exact ⟨p,⟨l,iff_of_true u h⟩,gt⟩
      have neg := (split more (fun p => r (head a).2 p.2)).resolve_left h
      obtain ⟨p,⟨l,u⟩,gt⟩ := neg n
      exact ⟨p,⟨l,iff_of_false u h⟩,gt⟩⟩
  let a (i : Nat) := Nat.rec (motive := fun _ => State) ⟨s,wide⟩ (fun _ => next) i
  let f (i : Nat) := head (a i)
  have early (i j) (lt : i < j) (p) (hp : (a j).val p) :
      (f i).1 < p.1 ∧ (r (f i).2 p.2 ↔ yes (a i)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j
      · subst j; exact ⟨hp.1.2,hp.2⟩
      exact ih (by omega) hp.1.1
  have laterIndex (i j) (l : i < j) := early i j l _ (keep (a j))
  have grow (i) : i ≤ (f i).1 := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.lt_of_le_of_lt ih (laterIndex _ _ (Nat.lt_succ_self i)).1
  let seq := fun p => ∃ i, f i = p
  have inside (p) (hp : seq p) : s p := by
    obtain ⟨i,eq⟩ := hp
    have h : (a i).val p := eq ▸ keep (a i)
    clear eq
    induction i with
    | zero => exact h
    | succ i ih => exact ih h.1.1
  have infinite : unbounded seq := fun n => ⟨f (n+1),⟨n+1,rfl⟩,grow (n+1)⟩
  let marked (p : Entry X) := ∃ i, f i = p ∧ yes (a i)
  have pair {p q} (hp : seq p) (hq : seq q) (lt : p.1 < q.1) : r p.2 q.2 ↔ marked p := by
    obtain ⟨i,rfl⟩ := hp
    obtain ⟨j,rfl⟩ := hq
    have ij : i < j := by
      rcases Nat.lt_trichotomy i j with l|e|g
      · exact l
      · subst j; omega
      exact (Nat.lt_asymm lt (laterIndex _ _ g).1).elim
    constructor
    · exact fun h => ⟨i,rfl,(laterIndex i j ij).2.mp h⟩
    rintro ⟨k,e,h⟩
    rcases Nat.lt_trichotomy k i with l|eq|g
    · have a' : (f k).1 < (f i).1 := (laterIndex k i l).1
      rw [e] at a'; omega
    · subst k; exact (laterIndex i j ij).2.mpr h
    have a' : (f i).1 < (f k).1 := (laterIndex i k g).1
    rw [e] at a'; omega
  rcases split infinite marked with h|h
  · exact ⟨_,fun p u => inside p u.1,h,.inl (fun _ u _ v l => (pair u.1 v.1 l).mpr u.2)⟩
  exact ⟨_,fun p u => inside p u.1,h,.inr (fun _ u _ v l e => u.2 ((pair u.1 v.1 l).mp e))⟩

private theorem increasing {s : Pool X} (wide : unbounded s) (weight : X → Nat) :
    ∃ t : Pool X, (∀ p, t p → s p) ∧ unbounded t ∧
      joint (fun x y => weight x ≤ weight y) t := by
  obtain ⟨t,sub,w,h⟩ := homogeneous wide (fun x y => weight x ≤ weight y)
  rcases h with ok|rev
  · exact ⟨t,sub,w,ok⟩
  obtain ⟨p,tp,_⟩ := w 0
  obtain ⟨n,⟨q,tq,e⟩,minH⟩ := least Nat.lt_wfRel.wf
    (p := fun n => ∃ q, t q ∧ weight q.2 = n) ⟨_,p,tp,rfl⟩
  obtain ⟨u,tu,l⟩ := w q.1
  have low : weight u.2 < weight q.2 := Nat.lt_of_not_ge (rev q tq u tu l)
  exact (minH _ ⟨u,tu,rfl⟩ (Nat.lt_of_lt_of_eq low e)).elim

inductive Fits (emb : X → X → Prop) : List X → List X → Prop
  | nil (v) : Fits emb [] v
  | skip {a u v} : Fits emb u v → Fits emb u (a :: v)
  | pair {a b u v} : emb a b → Fits emb u v → Fits emb (a :: u) (b :: v)

/-- A node can carry one of finitely many exact kinds, an unbounded
    numerical field and a priority from a well-order. -/
structure Tree (o : Order X) where
  children : X → List X
  kind : X → Nat
  kinds : Nat
  finite : ∀ x, kind x < kinds
  weight : X → Nat
  shorter : ∀ {x y}, x ∈ children y → o.ht x < o.ht y
  dive : ∀ {x y z}, o.emb x y → y ∈ children z → o.le x z → o.emb x z
  root : ∀ {x y}, o.le x y → kind x = kind y → weight x ≤ weight y →
    Fits o.emb (children x) (children y) → o.emb x y

namespace Tree
variable {o : Order X} (t : Tree o)

private def image {Y : Type} (s : Pool X) (f : X → Y) : Pool Y :=
  fun q => ∃ p, s p ∧ (p.1,f p.2) = q

private theorem mapBad {Y : Type} {r : X → X → Prop} {s : Pool X} (b : Bad r s)
    {e : Y → Y → Prop} (f : X → Y) (h : joint (fun a b => ¬ e (f a) (f b)) s) :
    Bad e (image s f) := by
  constructor
  · intro n
    obtain ⟨p,sp,l⟩ := b.many n
    exact ⟨_,⟨p,sp,rfl⟩,l⟩
  · rintro _ _ ⟨p,sp,rfl⟩ ⟨q,sq,rfl⟩ e
    rw [b.single sp sq e]
  · rintro _ _ ⟨p,sp,rfl⟩ ⟨q,sq,rfl⟩ l
    exact h p sp q sq l

def permitted (s : Pool X) (p : Entry (List X)) :=
  ∃ q, s q ∧ p.1 = q.1 ∧ ∀ x ∈ p.2, x ∈ t.children q.2

/-- Indexed form of the list argument. If there were a bad family
    of lists of children, minimize its lengths at successive positions.
    A coherent subsequence of heads would allow deletion of the heads. -/
theorem lists {s : Pool X} (closed : ¬ Admits o.emb (o.under s)) :
    ¬ Admits (Fits o.emb) (t.permitted s) := by
  classical
  intro ex
  obtain ⟨g,m⟩ := Greedy.build (measure (List.length (α := X))).wf ex
  have ne {p} (gp : g p) : p.2 ≠ [] := by
    intro empty
    obtain ⟨q,gq,l⟩ := m.bad.many p.1
    exact m.bad.avoids gp gq l (empty.symm ▸ Fits.nil _)
  obtain ⟨p,gp,_⟩ := m.bad.many 0
  let head := fun l : List X => l.headD (p.2.head (ne gp))
  have eq {q} (gq : g q) : q.2 = head q.2 :: q.2.tail := by
    have h := ne gq
    cases e : q.2 with
    | nil => exact (h e).elim
    | cons => rfl
  obtain ⟨u,sub,wide,h⟩ := homogeneous (s := g) m.bad.many (fun a b => o.emb (head a) (head b))
  have bad := m.bad.restrictTo sub wide
  rcases h with yes|no
  · have jointTail : joint (fun a b => ¬ Fits o.emb a.tail b.tail) u := by
      intro a ua b ub l fit
      apply bad.avoids ua ub l
      have both := Fits.pair (yes a ua b ub l) fit
      rwa [← eq (sub _ ua),← eq (sub _ ub)] at both
    have tails := mapBad bad List.tail jointTail
    obtain ⟨q,uq,_⟩ := wide 0
    have ok {v} (hv : image u List.tail v) : t.permitted s v := by
      obtain ⟨w,uw,rfl⟩ := hv
      obtain ⟨r,sr,e,valid⟩ := m.inside w (sub _ uw)
      exact ⟨r,sr,e,fun _ h => valid _ (List.mem_of_mem_tail h)⟩
    have cmp := m.leastNext (sub q uq) _ (tails.fromIndex q.1)
      (fun _ a => ok a.1) (fun _ a => a.2)
    have forbid : ¬ (q.2.tail.length < q.2.length) := by
      refine cmp ?_ (q.1,q.2.tail) ⟨⟨q,uq,rfl⟩,Nat.le_refl _⟩
      rintro a ga l _ ⟨⟨w,uw,rfl⟩,le⟩ fit
      apply m.bad.avoids ga (sub _ uw) (Nat.lt_of_lt_of_le l le)
      have skip : Fits o.emb a.2 (head w.2 :: w.2.tail) := Fits.skip fit
      rwa [← eq (sub _ uw)] at skip
    have nonempty := ne (sub _ uq)
    cases e : q.2 with
    | nil => exact nonempty e
    | cons x xs =>
      rw [e] at forbid
      exact forbid (Nat.lt_succ_self _)
  · apply closed
    refine ⟨image u head,mapBad bad head no,?_⟩
    rintro _ ⟨w,uw,rfl⟩
    obtain ⟨q,sq,e,mem⟩ := m.inside w (sub _ uw)
    have isChild : head w.2 ∈ t.children q.2 := by
      apply mem
      exact (eq (sub _ uw)).symm ▸ List.mem_cons_self
    exact ⟨q,sq,e,t.shorter isChild,fun _ l h => t.dive h isChild l⟩

include t in
theorem no_bad : ¬ ∃ s, Bad o.emb s := by
  intro bad
  obtain ⟨s,h,closed⟩ := o.minimal bad
  obtain ⟨u,hu,wu,colors⟩ := pigeonhole (s := s) t.kind t.kinds h.bad.many (fun p _ => t.finite p.2)
  obtain ⟨v,hv,wv,weights⟩ := increasing wu t.weight
  have inside (p) (a : v p) := hu p (hv p a)
  have no : joint (fun x y => ¬Fits o.emb (t.children x) (t.children y)) v := by
    intro p vp q vq l fit
    have sp := inside p vp
    have sq := inside q vq
    exact h.bad.avoids sp sq l (t.root (h.regular sp sq l)
      (colors _ (hv _ vp) _ (hv _ vq) l) (weights _ vp _ vq l) fit)
  apply t.lists closed
  refine ⟨_,mapBad (h.bad.restrictTo inside wv) t.children no,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,inside _ hp,rfl,fun _ h => h⟩

include t in
/-- Strong gap tree theorem, in the form used by the projection order. -/
theorem gap (a : Nat → X) : ∃ i j, i < j ∧ o.emb (a i) (a j) := by
  classical
  apply Classical.byContradiction
  intro bad
  apply t.no_bad
  refine ⟨fun p => a p.1 = p.2,?_,?_,?_⟩
  · exact fun n => ⟨(n+1,a (n+1)),rfl,Nat.lt_succ_self n⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ (e : a i = x) (h : a j = y) (l : i = j)
    subst x y j
    rfl
  · exact fun {p q} hp hq l emb => bad ⟨p.1,q.1,l,hp.symm ▸ hq.symm ▸ emb⟩

end Tree

end Projection.Gap
