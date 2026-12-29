import Pack

namespace Fold.Board

def tip (a : Marks) : Nat → Nat
  | 0 => 2
  | n+1 => a n + 3

/-- No columns encoding the source occur in the selector. The marks
are an existential witness for comparison of the two descent trees. -/
structure Charts (h H : Nat) (a : Marks) (B S : Board) : Prop where
  spine : B.Spine h
  zero : a 0 = 0
  finish : B.len = tip a S.len
  spots : ∀ i, i < S.len → B.Mark h (a i)
  space : ∀ i j, i < j → j < S.len → a i+3 ≤ a j
  path : ∀ i j, i < j → j < S.len → anc B.M h (a i) (a j)
  gap : ∀ i j, i < j → j < S.len → B.M h (a i)+3 ≤ B.M h (a j)
  weight : ∀ u, 0 < u → u ≤ H → ∀ i j, j < S.len → anc S.M u i j → u ≤ B.s (a i) (a j)

variable {B S : Board} {a : Marks} {c p : Cut} {h H t k n : Nat}

namespace Charts

variable (C : Charts h H a B S)
include C

theorem long : 2 ≤ B.len := by
  rw [C.finish]
  cases S.len <;> simp [tip]

theorem cut {n : Nat} (lt : n < S.len) :
    Charts h H a (B.take (tip a n)) (S.take n) ∧ tip a n < B.len := by
  constructor
  · exact ⟨⟨C.spine.pos,C.spine.lower⟩,C.zero,rfl,fun i hi =>
        let m := C.spots i (Nat.lt_trans hi lt)
        ⟨m.fresh,m.one,m.two,m.reserve⟩,
      fun i j ij hj => C.space _ _ ij (Nat.lt_trans hj lt),
      fun i j ij hj => C.path _ _ ij (Nat.lt_trans hj lt),
      fun i j ij hj => C.gap _ _ ij (Nat.lt_trans hj lt),
      fun u pu uh i j hj => C.weight _ pu uh _ _ (Nat.lt_trans hj lt)⟩
  · rw [C.finish]
    cases e : S.len with
    | zero => omega
    | succ x =>
      rw [tip]
      cases n with
      | zero => simp [tip]
      | succ i =>
        rw [tip]
        have := C.space i x (by omega) (by omega)
        omega

theorem span (last : S.len = c.x+1) :
    3 ≤ B.M h (a c.x) - B.M h (a c.r) := by
  have := C.gap _ _ c.rx (by omega)
  omega

theorem prepare (last : S.len = c.x+1) (big : 3 ≤ k) :
    Hop .fold h (B.ladder h (a c.x) k) B := by
  exact ladder_step C.spine (C.spots _ (by omega)) (by rw [C.finish,last,tip]) _ big

theorem frame (last : S.len = c.x+1) (big : 3 ≤ k) (r : p.r = a c.r)
    (x : p.x = a c.x + 2*k) :
    (B.ladder h (a c.x) k).Pack h c p a := by
  have m := C.spots c.x (by omega)
  have L := C.spine
  have xl : c.x < S.len := by omega
  have active := ladder_rise L m (k := k) (by omega)
  have lk (i) (ix : i < c.x) : a i+2 < a c.x := by have := C.space _ _ ix xl; omega
  have pre (i) (ix : i < c.x) : anc (B.ladder h (a c.x) k).M h (a i) p.x := by
    have path := C.path i _ ix xl
    rw [x]
    exact (forest _ _).trans ((ladder_anc L _ _ (Nat.le_succ _)).mpr path) active
  refine ⟨ladder_spine L _ _,⟨r.symm,?_,?_⟩,by rw [r]; exact pre _ c.rx,?_,?_,?_,?_,pre,?_⟩
  · intro i ix
    have := lk i ix
    omega
  · exact fun i j ij jx => C.space _ _ ij (Nat.lt_trans jx xl)
  · rw [x]; exact ladder_last L m (by omega)
  · intro i ix
    exact ladder_mark L _ _ (lk i ix) (C.spots _ (Nat.lt_trans ix xl))
  · intro i j ij jx
    have := lk j jx
    exact (ladder_anc L _ _ (by omega)).mpr (C.path _ _ ij (Nat.lt_trans jx xl))
  · intro i j ij jx
    have := lk j jx
    have := lk i (Nat.lt_trans ij jx)
    rw [ladder_stays _ _ _ _ (by omega),ladder_stays _ _ _ _ (by omega)]
    exact C.gap _ _ ij (Nat.lt_trans jx xl)
  · intro i ix
    have := lk i ix
    rw [x,(ladder_values L m k k).1,ladder_stays _ _ _ _ (by omega)]
    have := C.gap _ _ ix xl
    omega

variable (f : S.Fire .ordinary H c t)
include f

theorem reserve : t ≤ B.s (a c.r) (a c.x) :=
  C.weight t f.active.1 f.active.2.1 _ _ (by rw [f.last]; omega) f.eligible.parent

theorem prepared (big : 3 ≤ k) (diff : k = B.M h (a c.x) - B.M h (a c.r))
    (r : p.r = a c.r) (x : p.x = a c.x + 2*k) :
    (B.ladder h (a c.x) k).Fire .fold h p h := by
  have xl : c.x < S.len := by rw [f.last]; omega
  have alive := Nat.lt_of_lt_of_le f.active.1 (C.reserve f)
  have ar := C.path _ _ c.rx xl
  have g := ladder_fire C.spine (C.spots _ xl) big ar diff alive
  have eq : p = (⟨a c.r,a c.x + 2*k, by have := C.space _ _ c.rx xl; omega⟩ : Cut) := by
    cases p
    simp_all
  rw [eq]
  exact g

theorem payment (big : 3 ≤ k) (r : p.r = a c.r) (x : p.x = a c.x + 2*k)
    {u i j : Nat} (pos : 0 < u) (hi : u ≤ H) (e : anc (expand S.M c t) u i j) :
    u ≤ p.carry (B.ladder h (a c.x) k).s (image c p a i) (image c p a j) := by
  have W := (C.frame f.last big r x).coords
  have ij := (forest _ _).lt e
  have xl : c.x < S.len := by rw [f.last]; omega
  have near : Parent S.M t c.r c.x := f.selected
  have src := f.eligible.pivot
  have room (i : Nat) (ix : i < c.x) : a i < a c.x := by have := C.space _ _ ix xl; omega
  have inherit (b d : Nat) (bd : b < d) (dx : d < c.x) (old : anc S.M u b d) :
      u ≤ (B.ladder h (a c.x) k).s (a b) (a d) := by
    have pre := room d dx
    have gap := C.space _ _ bd (Nat.lt_trans dx xl)
    rw [ladder_inherits _ _ _ _ (by omega) (by omega)]
    exact C.weight _ pos hi _ _ (Nat.lt_trans dx xl) old
  by_cases se : c.seam i j
  · obtain ⟨loss,left,right⟩ := src.crossing (h := H) (.inr near) hi se e
    have ut := loss.resolve_right (fun h => h.2 near)
    rw [Cut.carry_across ((W.seam i j).mpr se),W.proj,W.proj,r,x,
      ladder_endpoint _ _ _ _ (room _ (c.src_lt i)),ladder_endpoint _ _ _ _ (room _ c.rx)]
    refine ⟨C.weight _ pos hi _ _ xl left,?_,?_⟩
    · have := C.reserve f; omega
    · rcases right with same|old
      · exact .inl (congrArg a same)
      · exact .inr (inherit _ _ ((forest _ _).lt old) (c.src_lt _) old)
  · rw [Cut.carry_inherit _ (mt (W.seam i j).mp se),W.proj,W.proj]
    exact inherit _ _ (c.near_lt ij se) (c.src_lt _)
      ((src.inherited (h := H) (.inr near) hi ij se).mp e)

theorem replicate (big : 3 ≤ k) (r : p.r = a c.r) (x : p.x = a c.x + 2*k) (n : Nat) :
    Charts h H (image c p a) ((B.ladder h (a c.x) k).copy p h (tip (image c p a) n))
      (S.copy c t n) := by
  have P := C.frame f.last big r x
  have z : image c p a 0 = 0 := by
    have := c.rx
    rw [image, c.block_zero (by omega),c.src_id (by omega),p.pos_identity,C.zero]
  exact ⟨P.spine.preserved _ _,z,rfl,fun i _ => P.mark _ _,
    fun i j ij _ => P.coords.sep ij,fun i j ij _ => P.chain ij,
    fun i j ij _ => P.separated ij,fun u pos hi i j _ e => C.payment f big r x pos hi e⟩

omit f in
theorem advance {T : Board} (s : Hop .ordinary H T S) :
    ∃ D b, Charts h H b D T ∧
      ((Hop .fold h D B ∧ 2 < B.len) ∨
       ∃ W, Hop .fold h D W ∧ Hop .fold h W B ∧ 2 < W.len ∧ 2 < B.len) := by
  cases s with
  | trim lt =>
    obtain ⟨next,short⟩ := C.cut lt
    have len := next.long
    change 2 ≤ tip a _ at len
    exact ⟨_,_,next,.inl ⟨.trim short,by omega⟩⟩
  | @pos S c t n act long =>
    let k := B.M h (a c.x) - B.M h (a c.r)
    have big : 3 ≤ k := C.span act.last
    have gap := C.space _ _ c.rx (by rw [act.last]; omega)
    let p : Cut := ⟨a c.r,a c.x + 2*k,by omega⟩
    have first := C.prepare act.last big
    have second := C.prepared act big (p := p) rfl rfl rfl
    have chart := C.replicate act big (p := p) rfl rfl n
    have stretch := (C.frame act.last big (p := p) rfl rfl).coords
    have len : B.len = a c.x+3 := by rw [C.finish,act.last,tip]
    have final : p.x < tip (image c p a) n := by
      cases n with
      | zero => omega
      | succ n => exact stretch.expanded long
    exact ⟨_,_,chart,.inr ⟨_,.pos second final,first,
      show 2 < a c.x+2*k+1 by omega,by omega⟩⟩

end Charts

def stride (H : Nat) := max 3 H

theorem startChart (h H N : Nat) (pos : 0 < h) :
    Charts h H (fun i => i*stride H) (diag (N*stride H+3)) (diag (N+1)) := by
  have hi : H ≤ stride H := Nat.le_max_right _ _
  have base : 3 ≤ stride H := Nat.le_max_left _ _
  have sp : (diag (N*stride H+3)).Spine h := ⟨pos,fun _ _ _ _ => rfl⟩
  have sep (i j : Nat) (ij : i < j) : i*stride H + stride H ≤ j*stride H := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ ij
  refine ⟨sp,Nat.zero_mul _,rfl,?_,?_,?_,?_,?_⟩
  · intro i _
    refine ⟨sp.fresh.mpr ?_,rfl,rfl,?_⟩
    · intro j eq
      change j ≠ i*stride H; omega
    · change 0 < i*stride H+2 - i*stride H; omega
  · intro i j ij _; have := sep i j ij; omega
  · intro i j ij _
    change anc diagonal h _ _
    rw [diagonal_anc]
    have := sep i j ij
    omega
  · intro i j ij _
    change i*stride H+3 ≤ j*stride H
    have := sep i j ij
    omega
  · intro u _ uh i j _ ij
    change anc diagonal u i j at ij
    rw [diagonal_anc] at ij
    change u ≤ j*stride H - i*stride H
    have := sep i j ij
    omega
end Fold.Board
