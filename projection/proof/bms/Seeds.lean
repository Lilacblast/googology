import Fork

namespace Fold

open Board Node Relation

def seedCut : Cut := ⟨0,1,Nat.zero_lt_one⟩
theorem seedOrigin (i : Nat) : seedCut.src i = 0 := by simp [Cut.src, Cut.width, seedCut,Nat.mod_one]
theorem seedIndex (i : Nat) : seedCut.block i = i := by simp [Cut.block, Cut.width, seedCut]

variable {A B : Board} {h k n : Nat} {x y z : Node}

namespace Band

variable (v : Band (h+1) B) (two : B.len = 2)
include v two

theorem fire (r : Rule) : B.Fire r (h+1) seedCut (h+1) := by
  have eq := v.second (h+1) (by omega) (by omega)
  have z := v.first (h+1) (by omega) (by omega)
  have a : B.Top (h+1) (h+1) 1 :=
    ⟨Nat.succ_pos _, Nat.le_refl _,by omega,fun _ l m => by omega⟩
  have parent : Parent B.M (h+1) 0 1 := by
    have stack : ∀ t, t ≤ h+1 → anc B.M t 0 1 := by
      intro t
      induction t with
      | zero => exact fun _ => Nat.zero_lt_one
      | succ t ih =>
        intro le
        refine ⟨ih (by omega),?_⟩
        intro i p l
        have hi := (forest _ _).le l
        have : i = 1 := by omega
        rw [this,v.first _ (by omega) le,v.second _ (by omega) le]
        omega
    exact ⟨stack _ (Nat.le_refl _),by omega⟩
  refine ⟨two,a,?_⟩
  cases r with
  | ordinary => exact parent
  | fold =>
    refine .inr ⟨parent,?_⟩
    rintro ⟨i,⟨m,u,center,e⟩,_⟩
    have l : i < 1 := (forest _ _).lt m
    have iz : i = 0 := by omega
    change B.M (h+1) i + B.M (h+1) 1 = 2 * B.M (h+1) u at e
    rw [iz] at e
    omega

theorem seedCopy (n : Nat) :
    showBoard (h+1) (B.copy seedCut (h+1) (n+1)) = showBoard h (Board.diag (n+1)) := by
  have col : 1 < B.len := by omega
  unfold showBoard
  refine congrArg (Surface.mk (n+1)) ?_
  funext i u
  by_cases inside : i < n+1 ∧ 0 < u ∧ u ≤ h+1
  · obtain ⟨small,up,uh⟩ := inside
    have e : On (anc B.M u) seedCut.r (seedCut.src i) := .inl (seedOrigin i).symm
    have m := expand_value B.M seedCut _ _ _ up uh e
    rw [seedOrigin,seedIndex,delta] at m
    change expand B.M seedCut (h+1) u i =
      B.M u 0 + i * (B.M u 1 - B.M u 0 - if u = h+1 then 1 else 0) at m
    rw [v.first _ up uh,v.second _ up uh] at m
    simp only [Board.copy,Board.diag,diagonal,small,up,uh,and_self,if_true,true_and,m]
    by_cases eq : u = h+1
    · simp [eq,Nat.not_succ_le_self]
    · simp [eq,show u ≤ h by omega]
  · simp only [Board.copy,Board.diag,if_neg inside]
    rw [if_neg (fun c => inside ⟨c.1,c.2.1,Nat.le.step c.2.2⟩)]

end Band

theorem ordinarySeedStep (h : Nat) :
    ∃ w, Ordinary w (seed (h+1)) ∧ view w = view (seed h) := by
  have v := bandDiag (h+1) 1 Nat.zero_lt_one
  have s := Ordinary.run (.pos (v.fire rfl .ordinary) 1 Nat.zero_lt_one)
  exact ⟨_,s,congrArg some (v.seedCopy rfl 1)⟩

theorem ordinaryLiftNode {a b u : Node} (e : view a = view b) (s : Ordinary u a) :
    ∃ w, Ordinary w b ∧ view u = view w := by
  cases a <;> cases b <;> simp only [view,Option.some.injEq] at e
  · exact ⟨_,s,rfl⟩
  · contradiction
  · contradiction
  · cases s with
    | run x =>
      obtain ⟨d,g,f⟩ := ordinaryLift e x
      exact ⟨_,.run g,congrArg some f⟩

theorem ordinarySeedPath (le : h ≤ k) : Projects Ordinary (seed h) (seed k) := by
  induction le with
  | refl => exact .of_reach (.refl _ _)
  | @step k _ ih =>
    obtain ⟨w,s,f⟩ := ordinarySeedStep k
    obtain ⟨u,p,e⟩ := ih
    suffices step : ∀ a b, Reach Ordinary u a → view a = view b →
        ∃ z, Reach Ordinary z b ∧ view z = view u by
      obtain ⟨z,k,h⟩ := step _ _ p f.symm
      exact ⟨z,k.trans (.one s),h.trans e⟩
    intro a b q eq
    rcases q with t|rfl
    · clear s p f
      induction t generalizing b with
      | single d =>
        obtain ⟨b',r,h⟩ := ordinaryLiftNode eq d
        exact ⟨_,.one r,h.symm⟩
      | tail _ d ih =>
        obtain ⟨b',r,h⟩ := ordinaryLiftNode eq d
        obtain ⟨z,k,l⟩ := ih b' h
        exact ⟨z,k.trans (.one r),l⟩
    · exact ⟨b,.refl _ _,eq.symm⟩

theorem ordinaryNested (a : Ordinary x z) (b : Ordinary y z) :
    Projects Ordinary x y ∨ Projects Ordinary y x := by
  cases a with
  | start h p =>
    cases b with
    | start k q =>
      exact (Nat.le_total h k).imp ordinarySeedPath ordinarySeedPath
  | @run h A B s =>
    cases b with
    | @run h D B g =>
      exact (Nat.le_total A.len D.len).imp (ordinaryFork s g) (ordinaryFork g s)

end Fold
