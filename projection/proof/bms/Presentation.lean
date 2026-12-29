import Dominance

namespace Fold
open Relation

variable {α β : Type} {R : α → α → Prop} {x y z : α}

def Reach (R : α → α → Prop) (x y : α) := TransGen R x y ∨ x = y

namespace Reach

theorem refl (R : α → α → Prop) (x : α) : Reach R x x := .inr rfl
theorem one (e : R x y) : Reach R x y := .inl (.single e)

theorem trans (a : Reach R x y) (b : Reach R y z) : Reach R x z := by
  rcases a with a|rfl
  · rcases b with b|rfl
    · exact .inl (a.trans b)
    · exact .inl a
  · exact b

theorem acc (p : Reach R x y) (a : Acc R y) : Acc R x := by
  rcases p with p|rfl
  · induction p with
    | single e => exact a.inv e
    | tail _ e ih => exact ih (a.inv e)
  · exact a

theorem split (p : TransGen R x y) : ∃ t, R t y ∧ Reach R x t := by
  cases p with
  | single e => exact ⟨x,e,.inr rfl⟩
  | tail e f => exact ⟨_,f,.inl e⟩

end Reach

structure StrictWell (r : α → α → Prop) : Prop where
  wf : WellFounded r
  trans : ∀ {i j k}, r i j → r j k → r i k
  tri : ∀ i j, r i j ∨ i = j ∨ r j i

theorem StrictWell.irrefl (w : StrictWell R) (x : α) : ¬R x x := by
  intro e
  induction x using w.wf.induction with
  | h x ih => exact ih x e e

/-- Every pair of children is nested after projection. Coherence ensures
that further choices depend only on the projected term. -/
structure Presentation (R : α → α → Prop) (top : α) (v : α → β) (lt : β → β → Prop) : Prop where
  acc : Acc R top
  ir : ∀ b, ¬lt b b
  tr : ∀ {a b c}, lt a b → lt b c → lt a c
  decrease : ∀ {x y}, Reach R y top → R x y → lt (v x) (v y)
  lift : ∀ {a b x}, Reach R a top → Reach R b top → v a = v b →
    R x a → ∃ y, R y b ∧ v x = v y
  nested : ∀ {x y z}, Reach R z top → R x z → R y z →
    (∃ u, Reach R u y ∧ v u = v x) ∨ (∃ u, Reach R u x ∧ v u = v y)

abbrev Domain (R : α → α → Prop) (top : α) (v : α → β) :=
  { e : β // ∃ x, Reach R x top ∧ v x = e }
def earlier {top : α} {v : α → β} (lt : β → β → Prop) (a b : Domain R top v) :=
  lt a.val b.val

def visible {R : α → α → Prop} {top : α} (v : α → β) {a : α}
    (p : Reach R a top) : Domain R top v := ⟨v a,a,p,rfl⟩

namespace Presentation

variable {v : α → β} {top : α} {lt : β → β → Prop}
variable (P : Presentation R top v lt) {a b c d : α}

include P
theorem strict (p : Reach R b top) (q : TransGen R a b) : lt (v a) (v b) := by
  induction q with
  | single e => exact P.decrease p e
  | tail path e ih => exact P.tr (ih ((Reach.one e).trans p)) (P.decrease p e)

theorem liftAll (pa : Reach R a top) (pb : Reach R b top) (eq : v a = v b)
    (p : Reach R x a) : ∃ y, Reach R y b ∧ v y = v x := by
  rcases p with p|rfl
  · induction p generalizing b with
    | single e =>
      obtain ⟨y,s,h⟩ := P.lift pa pb eq e
      exact ⟨y,.one s,h.symm⟩
    | tail _ e ih =>
      obtain ⟨y,s,h⟩ := P.lift pa pb eq e
      obtain ⟨z,k,l⟩ := ih ((Reach.one e).trans pa) ((Reach.one s).trans pb) h
      exact ⟨z,k.trans (.one s),l⟩
  · exact ⟨b,.refl _ _,eq.symm⟩

theorem switch (p : Reach R a top) (b' : Reach R b top) (e : v b = v a)
    (hit : ∃ t, Reach R t b ∧ v t = v x) : ∃ t, Reach R t a ∧ v t = v x := by
  obtain ⟨t,k,h⟩ := hit
  obtain ⟨u,r,s⟩ := P.liftAll b' p e k
  exact ⟨u,r,s.trans h⟩

theorem linear (pa : Reach R a top) (px : Reach R x a) (py : Reach R y a) :
    (∃ u, Reach R u y ∧ v u = v x) ∨ (∃ u, Reach R u x ∧ v u = v y) := by
  have acc := pa.acc P.acc
  induction acc generalizing x y with
  | intro a _ ih =>
    rcases px with ex|rfl
    · rcases py with ey|rfl
      · obtain ⟨b,ba,xb⟩ := Reach.split ex
        obtain ⟨c,ca,yc⟩ := Reach.split ey
        have pb := (Reach.one ba).trans pa
        have pc := (Reach.one ca).trans pa
        rcases P.nested pa ba ca with ⟨t,tc,tb⟩|⟨t,tb,tc⟩
        · obtain ⟨z,zt,zx⟩ := P.liftAll pb (tc.trans pc) tb.symm xb
          have zc := zt.trans tc
          rcases ih c ca pc zc yc with ⟨u,uy,uz⟩|hit
          · exact .inl ⟨u,uy,uz.trans zx⟩
          · exact .inr (P.switch (xb.trans pb) (zc.trans pc) zx hit)
        · obtain ⟨z,zt,zy⟩ := P.liftAll pc (tb.trans pb) tc.symm yc
          have zb := zt.trans tb
          rcases ih b ba pb xb zb with hit|⟨u,ux,uz⟩
          · exact .inl (P.switch (yc.trans pc) (zb.trans pb) zy hit)
          · exact .inr ⟨u,ux,uz.trans zy⟩
      · exact .inl ⟨x,.inl ex,rfl⟩
    · exact .inr ⟨y,py,rfl⟩

theorem realise (pa : Reach R a top) (pb : Reach R b top) (l : lt (v a) (v b)) :
    ∃ c, TransGen R c b ∧ v c = v a := by
  rcases P.linear (Reach.refl R top) pa pb with ⟨u,p,e⟩|⟨u,p,e⟩
  · rcases p with p|rfl
    · exact ⟨u,p,e⟩
    · rw [e] at l; exact (P.ir _ l).elim
  · rcases p with p|rfl
    · have g := P.strict pa p
      rw [e] at g
      exact (P.ir _ (P.tr l g)).elim
    · rw [e] at l; exact (P.ir _ l).elim

theorem between (p : Reach R a top) {e : Domain R top v} (lt' : lt e.val (v a)) :
    ∃ c, TransGen R c a ∧ v c = e.val := by
  obtain ⟨b,q,eq⟩ := e.property
  rw [←eq] at lt'
  obtain ⟨c,f,g⟩ := P.realise q p lt'
  exact ⟨c,f,g.trans eq⟩

theorem access (pa : Reach R a top) :
    ∀ e : Domain R top v, v a = e.val → Acc (earlier lt) e := by
  have acc := accPath (pa.acc P.acc)
  induction acc with
  | intro a _ ih =>
    intro e eq
    constructor
    intro z l
    change lt z.val e.val at l
    rw [←eq] at l
    obtain ⟨c,d,h⟩ := P.between pa (e := z) l
    exact ih c d ((Reach.trans (.inl d) pa)) z h

theorem well : StrictWell (earlier lt : Domain R top v → Domain R top v → Prop) := by
  refine ⟨⟨?_⟩,fun l r => P.tr l r,?_⟩
  · intro e
    obtain ⟨a,p,h⟩ := e.property
    exact P.access p e h
  intro i j
  obtain ⟨a,pa,ha⟩ := i.property
  obtain ⟨b,pb,hb⟩ := j.property
  rcases P.linear (.refl _ _) pa pb with ⟨u,p,e⟩|⟨u,p,e⟩
  · rcases p with p|rfl
    · have h := P.strict pb p
      rw [e,ha,hb] at h
      exact .inl h
    · exact .inr (.inl (Subtype.ext (ha.symm.trans (e.symm.trans hb))))
  · rcases p with p|rfl
    · have h := P.strict pa p
      rw [e,ha,hb] at h
      exact .inr (.inr h)
    · exact .inr (.inl (Subtype.ext (ha.symm.trans (e.trans hb))))

theorem belowTop (b : Domain R top v) :
    earlier lt b (visible v (Reach.refl R top)) ∨ b = visible v (Reach.refl R top) := by
  obtain ⟨a,p,e⟩ := b.property
  rcases p with hit|rfl
  · have l := P.strict (.refl _ _) hit
    rw [e] at l
    exact .inl l
  · exact .inr (Subtype.ext e.symm)

theorem forward (pa : Reach R a top) : Fits R (earlier lt) a (visible v pa) := by
  refine ⟨fun u e => Reach R u top ∧ v u = e.val,⟨pa,rfl⟩,?_⟩
  rintro x y ⟨p,e⟩ z step
  have q := (Reach.one step).trans p
  have l := P.decrease p step
  rw [e] at l
  exact ⟨visible v q,.single l,q,rfl⟩

theorem backward (pa : Reach R a top) : Fits (earlier lt) R (visible v pa) a := by
  refine ⟨fun e u => Reach R u top ∧ v u = e.val,⟨pa,rfl⟩,?_⟩
  rintro x y ⟨p,e⟩ z step
  change lt z.val x.val at step
  rw [←e] at step
  obtain ⟨w,d,g⟩ := P.between p (e := z) step
  exact ⟨w,d,Reach.trans (.inl d) p,g⟩

end Presentation
end Fold
