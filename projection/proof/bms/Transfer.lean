import Graph

namespace Fold.OmegaSpace

variable (O : OmegaSpace)

theorem pushNat {K q n : Nat} {a b : O.L} (cut : O.edge K q a b)
    {f : Nat → O.L} (bound : ∀ i, i < n → O.lt (f i) b) :
    ∃ g : Nat → O.L, (∀ i, i < n → O.lt (g i) a) ∧
      (∀ i, i < n → O.lt (f i) a → g i = f i) ∧
      (∀ i j, i < n → j < n → O.lt (f i) (f j) → O.lt (g i) (g j)) ∧
      (∀ z, z < K → ∀ i j, i < n → j < n → O.edge K z (f i) (f j) → O.edge K z (g i) (g j)) ∧
      (∀ z, z < q → ∀ i, i < n → O.edge K z (f i) b → O.edge K z (g i) a) := by
  obtain ⟨g,gl,fix,mo,keep,ends⟩ := (O.spec K q a b).mp cut |>.2 n
    (fun i => f i) fun i => bound i i.isLt
  let g' (i : Nat) := if h : i < n then g ⟨i,h⟩ else O.zero
  have eq : ∀ (i : Nat) (h : i < n), g' i = g ⟨i,h⟩ := fun i h => dif_pos h
  refine ⟨g',?_,?_,?_,?_,?_⟩
  · intro i hi; rw [eq i hi]; exact gl _
  · intro i hi e; rw [eq i hi]; exact fix _ e
  · intro i j hi hj e; rw [eq i hi, eq j hj]; exact mo _ _ e
  · intro z hz i j hi hj e; rw [eq i hi,eq j hj]; exact keep z hz _ _ e
  · intro z hz i hi e; rw [eq i hi]; exact ends z hz _ e

def canvas : Canvas where
  L := O.L
  lt := O.lt
  edge := O.edge
  trans := O.trans
  edge_trans := O.edge_trans
  insert := by
    intro K q l n a b f ln cut bound lo _
    obtain ⟨g,gl,gf,gm,gp,gt⟩ := O.pushNat cut bound
    exact ⟨g,gl,fun i hi => gf i (by omega) (lo i hi),
      fun i j ij hj => gm i j (by omega) hj,
      fun z hz i j ij hj => gp z hz i j (by omega) hj,
      fun z hz i _ hi => gt z hz i hi⟩

theorem initially (K : Nat) (G : Graph) : ∃ b, O.canvas.Represents K G b := by
  obtain ⟨f,mono,edges⟩ := O.homogeneous K
  exact ⟨f G.len,f,⟨fun i j ij _ => mono i j ij,fun z hz i j ij _ _ =>
    edges i j ij z hz⟩,fun i hi => mono i G.len hi⟩

end Fold.OmegaSpace

namespace Fold.Canvas
variable (O : Canvas)

/-- After placing n blocks, keep all incoming requirements to a final,
unchanged copy. This gives a reusable interface for the next reflection. -/
def Inserted (K : Nat) (c : Cut) (A : Arc) (q n : Nat) (f g : Nat → O.L) : Prop :=
  O.Placed K (c.start n) (c.copied A q) g ∧
  (∀ i, i < c.start n → O.lt (g i) (f c.r)) ∧
  (∀ z, z < K → ∀ i, i < c.start n → ∀ v, c.r ≤ v → v < c.x →
    c.through A q z i v → O.edge K z (g i) (f v))

variable {K q n : Nat} {c : Cut} {A : Arc} {f g : Nat → O.L}

theorem initialBlock (place : O.Placed K (c.x+1) A f) (q : Nat) :
    O.Inserted K c A q 0 f f := by
  unfold Inserted
  rw [c.start0]
  have rx := c.rx
  refine ⟨⟨fun i j ij hj => place.1 i j ij (by omega),?_⟩,
    fun i hi => place.1 _ _ hi (by omega),?_⟩
  · intro z hz i j ij hj e
    have hi : i < c.r := by omega
    have no : ¬c.seam i j := fun s => (Nat.not_le.mpr hi) s.1
    rw [Cut.copied, if_neg no, c.src_id (by omega), c.src_id (by omega)] at e
    exact place.2 z hz i j ij (by omega) e
  · intro z hz i hi v lo hv e
    rw [Cut.through, if_pos hi] at e
    exact place.2 z hz i v (by omega) (by omega) e

def stack (c : Cut) (n : Nat) (f g : Nat → O.L) (i : Nat) :=
  if i < c.start n then g i else f (c.src i)

theorem stack_bound (place : O.Placed K (c.x+1) A f)
    (state : O.Inserted K c A q n f g) (i : Nat) :
    O.lt (O.stack c n f g i) (f c.x) := by
  unfold stack
  split
  · next h => exact O.trans (state.2.1 i h) (place.1 _ _ c.rx (by omega))
  · exact place.1 _ _ (c.src_lt i) (by omega)

theorem stack_order (place : O.Placed K (c.x+1) A f)
    (state : O.Inserted K c A q n f g) (i j : Nat) (ij : i < j)
    (hj : j < c.start (n+1)) : O.lt (O.stack c n f g i) (O.stack c n f g j) := by
  unfold stack
  by_cases lj : j < c.start n
  · have li : i < c.start n := by omega
    rw [if_pos li,if_pos lj]
    exact state.1.1 _ _ ij lj
  rw [if_neg lj]
  have jr := Nat.le_trans (c.leStart n) (Nat.le_of_not_lt lj)
  have jlo := c.src_ge jr
  have jhi := c.src_lt j
  by_cases li : i < c.start n
  · rw [if_pos li]
    rcases Nat.eq_or_lt_of_le jlo with eq|lt
    · rw [← eq]; exact state.2.1 i li
    · exact O.trans (state.2.1 i li) (place.1 _ _ lt (by omega))
  rw [if_neg li]
  have ir := Nat.le_trans (c.leStart n) (Nat.le_of_not_lt li)
  have e₁ := c.pos_decomp ir
  have e₂ := c.pos_decomp jr
  rw [c.block_here (m := n) (by omega) (by omega), Cut.pos] at e₁ e₂
  exact place.1 _ _ (by omega) (by omega)

theorem stack_edges (place : O.Placed K (c.x+1) A f)
    (state : O.Inserted K c A q n f g) (z : Nat) (hz : z < K)
    (i j : Nat) (ij : i < j) (hj : j < c.start (n+1))
    (e : c.copied A q z i j) :
    O.edge K z (O.stack c n f g i) (O.stack c n f g j) := by
  unfold stack
  by_cases lj : j < c.start n
  · have li : i < c.start n := by omega
    rw [if_pos li, if_pos lj]
    exact state.1.2 z hz _ _ ij lj e
  rw [if_neg lj]
  have jr := Nat.le_trans (c.leStart n) (Nat.le_of_not_lt lj)
  by_cases li : i < c.start n
  · rw [if_pos li]
    exact state.2.2 z hz i li _ (c.src_ge jr) (c.src_lt j)
      ((c.earlier li (Nat.le_of_not_lt lj) hj A q z).mp e)
  rw [if_neg li]
  have ir := Nat.le_trans (c.leStart n) (Nat.le_of_not_lt li)
  have ei := c.block_here (m := n) (i := i) (by omega) (by omega)
  have ej := c.block_here (m := n) (i := j) (by omega) (by omega)
  have no : ¬c.seam i j := by simp [Cut.seam, ei, ej]
  rw [Cut.copied, if_neg no] at e
  have e₁ := c.pos_decomp ir
  have e₂ := c.pos_decomp jr
  rw [ei, Cut.pos] at e₁
  rw [ej, Cut.pos] at e₂
  have jhi := c.src_lt j
  exact place.2 z hz _ _ (by omega) (by omega) e

theorem addBlock (place : O.Placed K (c.x+1) A f)
    (pivot : O.edge K q (f c.r) (f c.x)) (state : O.Inserted K c A q n f g) :
    ∃ u, O.Inserted K c A q (n+1) f u := by
  have lo (i : Nat) (hi : i < c.start n) : O.lt (O.stack c n f g i) (f c.r) := by
    rw [stack, if_pos hi]; exact state.2.1 i hi
  have high (i : Nat) (hi : c.start n ≤ i) (_ : i < c.start (n+1)) :
      O.lt (f c.r) (O.stack c n f g i) ∨ f c.r = O.stack c n f g i := by
    rw [stack, if_neg (Nat.not_lt.mpr hi)]
    rcases Nat.eq_or_lt_of_le (c.src_ge (Nat.le_trans (c.leStart n) hi)) with eq|lt
    · exact .inr (congrArg f eq)
    · exact .inl (place.1 _ _ lt (Nat.lt_succ_of_lt (c.src_lt _)))
  obtain ⟨u,ul,uf,um,up,ut⟩ := O.insert (c.start_mono (Nat.le_succ n)) pivot
    (fun i _ => O.stack_bound place state i) lo high
  refine ⟨u, ⟨?_,?_⟩,ul,?_⟩
  · intro i j ij hj
    exact um i j ij hj (O.stack_order place state i j ij hj)
  · intro z hz i j ij hj e
    exact up z hz i j ij hj (O.stack_edges place state z hz i j ij hj e)
  intro z hz i hi v vr vx e
  by_cases prev : i < c.start n
  · have eq : O.stack c n f g i = g i := if_pos prev
    rw [uf i prev, eq]
    exact state.2.2 z hz i prev v vr vx e
  have ri := Nat.le_trans (c.leStart n) (Nat.le_of_not_lt prev)
  rw [Cut.through, if_neg (Nat.not_lt.mpr ri)] at e
  obtain ⟨zq,left,right⟩ := e
  have ending : O.edge K z (u i) (f c.r) := by
    apply ut z zq i (Nat.le_of_not_lt prev) hi
    rw [stack, if_neg prev]
    exact place.2 z hz _ _ (c.src_lt i) (by omega) left
  rcases Nat.eq_or_lt_of_le vr with eq|lt
  · rw [← eq]; exact ending
  · exact O.edge_trans ending
      (place.2 z hz _ _ lt (by omega) (right.resolve_left (Nat.ne_of_lt lt)))

theorem repeatBlocks (place : O.Placed K (c.x+1) A f)
    (pivot : O.edge K q (f c.r) (f c.x)) (n : Nat) :
    ∃ g, O.Inserted K c A q n f g := by
  induction n with
  | zero => exact ⟨f, O.initialBlock place q⟩
  | succ n ih =>
    obtain ⟨g,h⟩ := ih
    exact O.addBlock place pivot h

theorem descent {B A : Graph} {b : O.L} (s : Step K B A) (rep : O.Represents K A b) :
    ∃ v, O.lt v b ∧ O.Represents K B v := by
  obtain ⟨f,p,bound⟩ := rep
  rcases s with ⟨short,stay⟩ | hm
  · refine ⟨f B.len,bound _ short,f,⟨?_,?_⟩,?_⟩
    · intro i j ij hj; exact p.1 i j ij (by omega)
    · intro z hz i j ij hj e
      exact p.2 z hz i j ij (by omega) (stay z hz i j ij hj e)
    · intro i hi; exact p.1 _ _ hi short
  obtain ⟨move⟩ := hm
  rw [move.last] at p bound
  have rx := move.c.rx
  obtain ⟨g,state⟩ := O.repeatBlocks (c := move.c) p
    (p.2 move.q move.below _ _ rx (by omega) move.pivot) B.len
  have cover := move.c.startLarge B.len
  refine ⟨f move.c.r,bound _ (by omega),g,⟨?_,?_⟩,?_⟩
  · intro i j ij hj; exact state.1.1 i j ij (by omega)
  · intro z hz i j ij hj e
    exact state.1.2 z hz i j ij (by omega) (move.trace z hz i j ij hj e)
  · intro i hi; exact state.2.1 i (by omega)

end Fold.Canvas

namespace Fold.OmegaSpace
variable (O : OmegaSpace) {K : Nat}

theorem accessible {A : Graph} {b : O.L} (h : O.canvas.Represents K A b) : Acc (Step K) A := by
  induction b using O.wf.induction generalizing A with
  | h b ih =>
    constructor
    intro B s
    obtain ⟨v,vb,rep⟩ := O.canvas.descent s h
    exact ih v vb rep

end Fold.OmegaSpace

namespace Fold

theorem graph_wellFounded (K : Nat) : WellFounded (Step K) := by
  obtain ⟨O⟩ := omegaSpace_exists
  constructor
  intro G
  obtain ⟨b,h⟩ := O.initially K G
  exact O.accessible h

end Fold
