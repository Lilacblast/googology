import Seeds

namespace Fold
open Node

theorem ordinaryPresentation : Presentation Ordinary limit view Prior := by
  refine ⟨ordinaryLimit, Prior.ir, fun a b => Prior.tr a b,?_,?_,?_⟩
  · intro x y _ e
    cases e with
    | start => trivial
    | run s => exact Board.raw_lex s
  · exact fun _ _ eq s => ordinaryLiftNode eq s
  · exact fun _ a b => ordinaryNested a b

theorem foldPresentation : Presentation Folding limit view Prior := by
  refine ⟨foldLimit, Prior.ir, fun a b => Prior.tr a b,
    fun a b => foldedDecrease a b,?_,fun _ a b => foldedNested a b⟩
  intro a b x ra rb eq s
  cases a <;> cases b <;> simp only [view,Option.some.injEq] at eq
  · exact ⟨_,s,rfl⟩
  · contradiction
  · contradiction
  · exact foldedLift (normal ra) (normal rb) eq s

abbrev OrdinaryTerms := Domain Ordinary limit view
abbrev FoldTerms := Domain Folding limit view
abbrev ordLt : OrdinaryTerms → OrdinaryTerms → Prop := earlier Prior
abbrev foldLt : FoldTerms → FoldTerms → Prop := earlier Prior

def ordTop : OrdinaryTerms := visible view (Reach.refl Ordinary limit)
def foldTop : FoldTerms := visible view (Reach.refl Folding limit)
def foldedSeed (h : Nat) (p : 0 < h) : FoldTerms :=
  visible view (Reach.one (Folding.start h p))

theorem ordinaryWellOrder : StrictWell ordLt := ordinaryPresentation.well
theorem foldWellOrder : StrictWell foldLt := foldPresentation.well

theorem ordLeSeed {h : Nat} (ph : 0 < h) :
    Fits ordLt foldLt ordTop (foldedSeed (h+1) (Nat.succ_pos _)) :=
  (ordinaryPresentation.backward (.refl _ _)).trans <|
    (fullLower ph).trans (foldPresentation.forward (.one (.start _ (Nat.succ_pos h))))

theorem ordStrictSeed :
    LowerRank ordLt foldLt ordTop (foldedSeed 3 (by decide)) :=
  (ordLeSeed (h := 1) (by decide)).strict
    (.single (show foldLt (foldedSeed 2 (by decide)) (foldedSeed 3 (by decide)) from
       foldedDecrease (.one (.start _ (by decide))) (.diag rfl 1 (by decide))))
    (foldWellOrder.wf.apply _)

theorem ordStrictLimit : LowerRank ordLt foldLt ordTop foldTop :=
  (ordLeSeed (h := 1) (by decide)).strict (.single (show foldLt (foldedSeed 2 (by decide))
    foldTop from trivial)) (foldWellOrder.wf.apply _)

/-- Initial embedding on visible terms, including both formal maxima.
All non-limit ordinary terms map strictly below the two-row seed. -/
theorem visibleInitial :
    ∃ f, Initial ordLt foldLt f ∧
      (foldLt (f ordTop) (foldedSeed 2 (by decide)) ∨ f ordTop = foldedSeed 2 (by decide)) :=
  initialSegment ordinaryWellOrder foldWellOrder ordinaryPresentation.belowTop
    (ordLeSeed (h := 1) (by decide))

/-- No formal limit occurs in either of these types. -/
abbrev OrdinaryMatrices := {a : OrdinaryTerms // ordLt a ordTop}
abbrev FoldMatrices := {a : FoldTerms // foldLt a foldTop}

abbrev original (a b : OrdinaryMatrices) := ordLt a.val b.val
abbrev folded (a b : FoldMatrices) := foldLt a.val b.val

def smallSeed (h : Nat) (pos : 0 < h) : FoldMatrices :=
  ⟨foldedSeed h pos, show foldLt (foldedSeed h pos) foldTop from trivial⟩

theorem StrictWell.subtype {α : Type} {r : α → α → Prop}
    (w : StrictWell r) (p : α → Prop) :
    StrictWell (fun a b : Subtype p => r a.val b.val) := by
  refine ⟨InvImage.wf Subtype.val w.wf,fun a b => w.trans a b,?_⟩
  intro a b
  exact (w.tri a b).imp_right (fun e => e.imp_left (fun k => Subtype.ext k))

theorem originalWell : StrictWell original := ordinaryWellOrder.subtype _
theorem foldedWell : StrictWell folded := foldWellOrder.subtype _

/-- The actual BMS matrices embed as an initial segment, strictly
below the two-row seed of the fold system. The seed itself is another
standard finite matrix, so the total order type is strictly larger. -/
theorem strictMatrixEmbedding : ∃ f, Initial original folded f ∧
    ∀ x, folded (f x) (smallSeed 2 (by decide)) := by
  obtain ⟨f,k,cap⟩ := visibleInitial
  have below (x : OrdinaryMatrices) : foldLt (f x) (foldedSeed 2 (by decide)) := by
    have l := k.strict _ _ x.property
    rcases cap with step|eq
    · exact foldWellOrder.trans l step
    · rw [eq] at l; exact l
  have proper (x : OrdinaryMatrices) : foldLt (f x) foldTop :=
    foldWellOrder.trans (below x) (smallSeed 2 (by decide)).property
  let g (x : OrdinaryMatrices) : FoldMatrices := ⟨f x,proper x⟩
  refine ⟨g,⟨fun i j => k.strict i.val j.val,fun i j => k.reflect _ _,?_⟩,below⟩
  intro x b bx
  obtain ⟨a,lt,hit⟩ := k.onto x.val b.val bx
  exact ⟨⟨a,ordinaryWellOrder.trans lt x.property⟩,lt,Subtype.ext hit⟩

end Fold
