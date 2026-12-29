import Clone

namespace Fold
namespace Cut

def follows (c : Cut) (A : Ancestry) (v : Heights) (i : Nat) :=
  On (record A v) c.r i

noncomputable def shift (c : Cut) (A : Ancestry) (v : Heights) (d i : Nat) := by
  classical
  exact v (c.src i) + if c.follows A v (c.src i) then c.block i * d else 0

def shifted (c : Cut) (A : Ancestry) (v : Heights) (d : Nat) : Ancestry :=
  c.clone (record A v) (fun a => record A v a c.x ∧ v a < v c.r + d)

variable {c : Cut} {A : Ancestry} {v : Heights} {i j : Nat}

theorem moved (d : Nat) (e : c.follows A v (c.src i)) :
    c.shift A v d i = v (c.src i) + c.block i*d := by
  simp [shift,e]

theorem unmoved (d : Nat) (h : ¬c.follows A v (c.src i)) :
    c.shift A v d i = v (c.src i) := by
  simp [shift,h]

theorem never_lower (c : Cut) (A : Ancestry) (v : Heights) (d i : Nat) :
    v (c.src i) ≤ c.shift A v d i := by
  unfold shift
  exact Nat.le_add_right _ _

theorem old_shift (d : Nat) (ix : i < c.x) (A : Ancestry) (v : Heights) :
    c.shift A v d i = v i := by simp [shift,c.block_zero ix,c.src_id ix]

theorem head_shift (c : Cut) (d n : Nat) (A : Ancestry) (v : Heights) :
    c.shift A v d (c.start n) = v c.r + n*d := by
  have h : c.follows A v (c.src (c.start n)) := by
    rw [c.start_src]; exact .inl rfl
  rw [moved d h, c.start_src, c.start_block]

end Cut

/-- One genuine row of the BMS difference expansion. The offset d
ranges from zero to the full difference. -/
structure Shift (c : Cut) (A : Ancestry) (v : Heights) (d : Nat) : Prop where
  F : Forest A
  root : record A v c.r c.x
  ceiling : v c.r + d ≤ v c.x

namespace Shift
open Cut
variable {c : Cut} {A : Ancestry} {v : Heights} {d i j k : Nat}
variable (S : Shift c A v d)
include S

theorem main (ri : c.r ≤ i) (p : A i c.x) : c.follows A v i :=
  S.F.segment (.inr S.root) (.inr p) ri

theorem mainImage (ri : c.r ≤ i) (p : A (c.src i) c.x) : c.follows A v (c.src i) :=
  S.main (c.src_ge ri) p

theorem rootIn (hr : On A c.r (c.src j)) : On (c.link A) c.r j := by
  have lo := S.F.le hr
  have le := Nat.le_trans lo (c.pos_bound _)
  by_cases e : c.seam c.r j
  · exact (farOn e).mpr ⟨by rw [c.src_id c.rx]; exact S.root.1,hr⟩
  · rw [link, nearOn le e,c.src_id c.rx]
    exact hr

theorem near_forward (ij : i < j) (no : ¬c.seam i j)
    (old : record A v (c.src i) (c.src j)) :
    record (c.link A) (c.shift A v d) i j := by
  refine ⟨(cloneNear ij no).mpr old.1,?_⟩
  intro k ik kj
  have le := on_le kj
  by_cases sk : c.seam k j
  · obtain ⟨left,right⟩ := (farOn sk).mp kj
    have ir : i < c.r := by
      by_cases h : i < c.r
      · exact h
      · exact (no ⟨by omega,Nat.lt_of_le_of_lt (c.block_mono (Nat.le_of_lt ik)) sk.2⟩).elim
    have ix := Nat.lt_trans ir c.rx
    rw [old_shift d ix]
    rw [c.src_id ix] at old
    exact Nat.lt_of_lt_of_le (old.2 _ ir right)
      (Nat.le_trans (S.F.v_le (S.mainImage sk.1 left)) (c.never_lower _ _ _ _))
  · have pk := (nearOn le sk).mp kj
    have io : ¬c.seam i k :=
      fun h => no ⟨h.1,Nat.lt_of_lt_of_le h.2 (c.block_mono le)⟩
    have lt := c.near_lt ik io
    have rising := old.2 _ lt pk
    by_cases live : c.follows A v (c.src i)
    · have ir := Nat.le_trans ((S.F.records v).le live) (c.pos_bound i)
      have jlive := (S.F.records v).join live (.inr old)
      have klive := S.F.segment jlive pk (Nat.le_trans ((S.F.records v).le live) (Nat.le_of_lt lt))
      rw [moved d live, moved d (show c.follows A v (c.src k) from klive),
        c.distinct ir (Nat.le_of_lt ik) io]
      omega
    · rw [unmoved d live]
      exact Nat.lt_of_lt_of_le rising (c.never_lower _ _ _ _)

theorem near_back (ij : i < j) (no : ¬c.seam i j)
    (now : record (c.link A) (c.shift A v d) i j) :
    record A v (c.src i) (c.src j) := by
  have old := (cloneNear ij no).mp now.1
  refine ⟨old,?_⟩
  intro a ia aj
  have ax := Nat.lt_of_le_of_lt (S.F.le aj) (c.src_lt j)
  have lt := c.at_mono (c.block j) ia
  rw [c.at_near (Nat.le_of_lt ij) no] at lt
  have rise := now.2 _ lt (nearLift S.F aj)
  have eq := c.src_at (c.block j) ax
  by_cases live : c.follows A v a
  · have ar := (S.F.records v).le live
    by_cases ir : i < c.r
    · have h := now.2 _ ir (S.rootIn (S.F.join (S.F.below live) aj))
      rw [old_shift d c.rx] at h
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (c.never_lower _ _ _ _) h) (S.F.v_le live)
    · have ri := Nat.le_of_not_lt ir
      have alive : c.follows A v (c.src i) :=
        S.F.segment live (.inr (S.F.before (.inr old) aj ia)) (c.src_ge ri)
      have al : c.follows A v (c.src (c.atBlock (c.block j) a)) := by rw [eq]; exact live
      rw [moved d alive, moved d al, eq, c.at_new ar, c.block_pos _ ar ax,
        c.distinct ri (Nat.le_of_lt ij) no] at rise
      omega
  · have al : ¬c.follows A v (c.src (c.atBlock (c.block j) a)) := by rw [eq]; exact live
    rw [unmoved d al, eq] at rise
    exact Nat.lt_of_le_of_lt (c.never_lower _ _ _ _) rise

theorem startOn (seam : c.seam i j) (rj : On A c.r (c.src j)) :
    On (c.link A) (c.start (c.block i+1)) j := by
  have e := c.lead seam
  by_cases s : c.seam (c.start (c.block i+1)) j
  · rw [link, farOn s, c.start_src]
    exact ⟨S.root.1,rj⟩
  · rw [link,nearOn e s,c.start_src]
    exact rj

theorem far_back (seam : c.seam i j)
    (now : record (c.link A) (c.shift A v d) i j) :
    (record A v (c.src i) c.x ∧ v (c.src i) < v c.r + d) ∧ c.follows A v (c.src j) := by
  obtain ⟨left,right⟩ := (cloneFar seam).mp now.1
  have live := S.mainImage seam.1 left
  have next := now.2 _ (c.block_bounds seam.1).2 (S.startOn seam right)
  rw [moved d live, c.head_shift, Nat.succ_mul] at next
  have less : v (c.src i) < v c.r + d := by omega
  refine ⟨⟨⟨left,?_⟩,less⟩,?_⟩
  · intro a ia ax
    rcases ax with eq|ax
    · rw [eq]
      exact Nat.lt_of_lt_of_le less S.ceiling
    have ah := S.F.lt ax
    have ar := Nat.le_trans (c.src_ge seam.1) (Nat.le_of_lt ia)
    have eq := c.block_pos (c.block i) ar ah
    have se : c.seam (c.pos (c.block i) a) j :=
      ⟨c.after_root ar _, by rw [eq]; exact seam.2⟩
    have p : On (c.link A) (c.pos (c.block i) a) j := by
      rw [link,farOn se,c.src_pos _ ar ah]
      exact ⟨ax,right⟩
    have alt : i < c.pos (c.block i) a := by
      have h := c.at_origin i
      unfold pos at *
      omega
    have h := now.2 _ alt p
    have al : c.follows A v (c.src (c.pos (c.block i) a)) := by
      rw [c.src_pos _ ar ah]; exact S.main ar ax
    rw [moved d live, moved d al, c.src_pos _ ar ah, eq] at h
    omega
  · apply Classical.byContradiction
    intro dead
    obtain ⟨a,ra,aj,low⟩ := S.F.blocked right dead
    have ax := Nat.lt_of_le_of_lt (S.F.le aj) (c.src_lt j)
    have ar := Nat.le_of_lt ra
    have eq := c.src_at (c.block j) ax
    have lt : i < c.atBlock (c.block j) a := by
      apply c.before
      rw [c.at_new ar,c.block_pos _ ar ax]; exact seam.2
    have h := now.2 _ lt (nearLift S.F aj)
    have al : ¬c.follows A v (c.src (c.atBlock (c.block j) a)) := by
      rw [eq]
      intro ok
      have := (S.F.onRecord.mp ok).2 a ra (.inl rfl)
      omega
    rw [unmoved d al, eq] at h
    have := S.F.v_le live
    have := c.never_lower A v d i
    omega

theorem far_forward (seam : c.seam i j) (prior : record A v (c.src i) c.x)
    (below : v (c.src i) < v c.r + d) (live : c.follows A v (c.src j)) :
    record (c.link A) (c.shift A v d) i j := by
  refine ⟨(cloneFar seam).mpr ⟨prior.1,S.F.below live⟩,?_⟩
  intro k ik kj
  have rk := Nat.le_trans seam.1 (Nat.le_of_lt ik)
  have le := on_le kj
  have im := S.mainImage seam.1 prior.1
  have lift : c.follows A v (c.src k) := by
    by_cases se : c.seam k j
    · exact S.mainImage rk ((farOn se).mp kj).1
    · exact S.F.segment live ((nearOn le se).mp kj) (c.src_ge rk)
  rw [moved d im,moved d lift]
  rcases Nat.eq_or_lt_of_le (c.block_mono (Nat.le_of_lt ik)) with same|diff
  · have se : c.seam k j := ⟨rk,by rw [←same]; exact seam.2⟩
    have ax := ((farOn se).mp kj).1
    have := prior.2 _ ((c.same_lt same).mp ik) (.inr ax)
    rw [same]
    omega
  · have mul := Nat.mul_le_mul_right d diff
    rw [Nat.succ_mul] at mul
    have := S.F.v_le lift
    omega

theorem transport :
    record (c.link A) (c.shift A v d) = c.shifted A v d := by
  funext i j
  apply propext
  by_cases seam : c.seam i j
  · rw [shifted, cloneFar seam]
    exact ⟨S.far_back seam,fun h => S.far_forward seam h.1.1 h.1.2 h.2⟩
  · by_cases lt : i < j
    · rw [shifted, cloneNear lt seam]
      exact ⟨S.near_back lt seam,S.near_forward lt seam⟩
    · exact ⟨fun e => (lt e.1.1).elim,fun e => (lt e.1).elim⟩

end Shift
end Fold
