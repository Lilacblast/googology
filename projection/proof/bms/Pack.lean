import Stretch
import Ladder

namespace Fold.Board

variable {B : Board} {h i j n : Nat} {p c : Cut} {a : Marks}

theorem Spine.replace (L : B.Spine h) (e : anc B.M h p.r p.x) (ix : i < p.x)
    (ok : n = 0 ∨ p.r ≤ i) :
    expand B.M p h h (p.pos n i) = B.M h i + n * delta B.M p h h := by
  rcases ok with rfl|ri
  · rw [p.pos_identity,expand_stays _ _ _ _ _ ix,Nat.zero_mul,Nat.add_zero]
  · exact L.moved e n ri ix

theorem Spine.freshHead (L : B.Spine h) (e : anc B.M h p.r p.x)
    (back : B.M h (p.x-1) = B.M h p.x) (n : Nat) :
    ¬ Flat (expand B.M p h) h (p.start (n+1)) := by
  apply (L.preserved p 0).fresh.mpr
  intro j eq
  have rx := p.rx
  have je : j = p.pos n (p.x-1) := by
    rw [p.startNext,Cut.start] at eq
    unfold Cut.pos
    unfold Cut.width at *
    omega
  change expand B.M p h h j ≠ expand B.M p h h (p.start (n+1))
  rw [je,L.moved e n (by omega) (by omega),back,expand_head _ _ _ _ _ (Nat.le_refl _),
    Nat.succ_mul]
  have gap := higher L.pos e
  simp only [delta,if_true] at *
  omega

theorem Spine.freshCopy (L : B.Spine h) (e : anc B.M h p.r p.x)
    (back : B.M h (p.x-1) = B.M h p.x) (ix : i < p.x)
    (ok : n = 0 ∨ p.r ≤ i) (fresh : ¬ Flat B.M h i) :
    ¬ Flat (expand B.M p h) h (p.pos n i) := by
  by_cases special : p.r = i ∧ 0 < n
  · obtain ⟨rfl,hn⟩ := special
    cases n with
    | zero => contradiction
    | succ n => exact L.freshHead e back n
  apply (L.preserved p 0).fresh.mpr
  intro j eq
  have ip : 0 < i := by
    by_cases z : n = 0
    · rw [z,p.pos_identity] at eq; omega
    · omega
  have je : j = p.pos n (i-1) := by unfold Cut.pos at *; omega
  have before := L.fresh.mp fresh (i-1) (by omega)
  change expand B.M p h h j ≠ expand B.M p h h (p.pos n i)
  rw [je,L.replace e (by omega) (show n = 0 ∨ p.r ≤ i-1 by omega),L.replace e ix ok]
  omega

/-- The footprint that a single physical expansion has to carry. -/
structure Pack (B : Board) (h : Nat) (c p : Cut) (a : Marks) : Prop where
  spine : B.Spine h
  coords : Stretch c p a
  root : anc B.M h p.r p.x
  back : B.M h (p.x-1) = B.M h p.x
  spot : ∀ i, i < c.x → B.Mark h (a i)
  path : ∀ i j, i < j → j < c.x → anc B.M h (a i) (a j)
  gap : ∀ i j, i < j → j < c.x → B.M h (a i)+3 ≤ B.M h (a j)
  live : ∀ i, i < c.x → anc B.M h (a i) p.x
  room : ∀ i, i < c.x → B.M h (a i)+4 ≤ B.M h p.x

namespace Pack
variable (P : B.Pack h c p a)
include P

theorem arm (i : Nat) : c.block i = 0 ∨ p.r ≤ a (c.src i) := by
  by_cases ri : c.r ≤ i
  · exact .inr (P.coords.high (c.src_ge ri) (c.src_lt _))
  · exact .inl (c.block_zero (Nat.lt_trans (Nat.lt_of_not_le ri) c.rx))

theorem atValue (i : Nat) {d : Nat} (hd : d ≤ 2) :
    expand B.M p h h (image c p a i+d) =
      B.M h (a (c.src i)+d) + c.block i * delta B.M p h h := by
  have := P.coords.available i
  have e : image c p a i + d = p.pos (c.block i) (a (c.src i)+d) := by unfold image Cut.pos; omega
  rw [e]
  exact P.spine.replace P.root (by omega) (by have := P.arm i; omega)

theorem atZero (i : Nat) :
    expand B.M p h h (image c p a i) =
      B.M h (a (c.src i)) + c.block i * delta B.M p h h :=
  P.atValue i (Nat.zero_le 2)

theorem mark (n i : Nat) : (B.copy p h n).Mark h (image c p a i) := by
  have m := P.spot _ (c.src_lt i)
  have avail := P.coords.available i
  have v := P.atZero i
  refine ⟨P.spine.freshCopy P.root P.back (by omega) (P.arm i) m.fresh,?_,?_,?_⟩
  · change expand B.M p h h (image c p a i+1) = expand B.M p h h (image c p a i) + 1
    rw [P.atValue i (show 1 ≤ 2 by omega),v,m.one]; omega
  · change expand B.M p h h (image c p a i+2) = expand B.M p h h (image c p a i) + 2
    rw [P.atValue i (show 2 ≤ 2 by omega),v,m.two]; omega
  · change 0 < p.carry B.s (image c p a i) (image c p a i+2)
    rw [Cut.carry_inherit _ (P.coords.aligned i (Nat.le_refl 2)),P.coords.proj,
      (P.coords.site i (Nat.le_refl 2)).1]
    exact m.reserve

theorem chain (ij : i < j) :
    anc (expand B.M p h) h (image c p a i) (image c p a j) := by
  have pivot : Pivot B.M p h := ⟨P.spine.pos,P.root⟩
  by_cases s : c.seam i j
  · rw [pivot.active,Cut.cloneFar ((P.coords.seam _ _).mpr s),
      P.coords.proj,P.coords.proj]
    have := P.room _ (c.src_lt i)
    refine ⟨⟨P.live _ (c.src_lt _),by omega⟩,?_⟩
    rw [←P.coords.root]
    have rj := Nat.le_trans s.1 (Nat.le_of_lt ij)
    rcases Nat.eq_or_lt_of_le (c.src_ge rj) with eq|lt
    · exact .inl (congrArg a eq)
    · exact .inr (P.path _ _ lt (c.src_lt _))
  · rw [pivot.active,Cut.cloneNear (P.coords.mono ij) (mt (P.coords.seam _ _).mp s),
      P.coords.proj,P.coords.proj]
    exact P.path _ _ (c.near_lt ij s) (c.src_lt _)

theorem separated (ij : i < j) :
    expand B.M p h h (image c p a i) + 3 ≤ expand B.M p h h (image c p a j) := by
  rw [P.atZero i,P.atZero j]
  by_cases s : c.seam i j
  · have ge := P.coords.high (c.src_ge (Nat.le_trans s.1 (Nat.le_of_lt ij))) (c.src_lt _)
    have fit := P.coords.available j
    have high := onHigher P.spine.pos (P.spine.live P.root ge (by omega))
    have room := P.room _ (c.src_lt i)
    have extra := Nat.mul_le_mul_right (delta B.M p h h) s.2
    rw [Nat.succ_mul] at extra
    have := higher P.spine.pos P.root
    simp only [delta,if_true] at *
    omega
  · have gap := P.gap _ _ (c.near_lt ij s) (c.src_lt j)
    have := Nat.mul_le_mul_right (delta B.M p h h) (c.block_mono (Nat.le_of_lt ij))
    omega

end Pack
end Fold.Board
