import Simulation
import Dominance
import Readback

namespace Fold
open Board Relation

/-- An occurrence in the descent tree. Infinite continuations and s are
witnesses; the visible part consists of the first len columns in rows 1..h. -/
inductive Node where
  | limit
  | word (h : Nat) (B : Board)

open Node

def seed (h : Nat) := word h (diag 2)

/-- Ordinary BMS: unused upper zero rows may be retained forever.
The height is a bound, and the ordinary root decision never consults s. -/
inductive Ordinary : Node → Node → Prop where
  | start (h : Nat) (pos : 0 < h) : Ordinary (seed h) limit
  | run {h : Nat} {D B : Board} (s : Raw .ordinary h D B) :
      Ordinary (word h D) (word h B)

/-- Fold: above a seed we use only actual one-step raw moves. At a seed
the unique root is column 0; the positive nth term is the shorter-height
diagonal of length n+1. All-zero words have height 0. -/
inductive Folding : Node → Node → Prop where
  | start (h : Nat) (pos : 0 < h) : Folding (seed h) limit
  | run {h : Nat} {D B : Board} (pos : 0 < h) (more : 2 < B.len)
      (s : Raw .fold h D B) : Folding (word h D) (word h B)
  | diag {h : Nat} {B : Board} (two : B.len = 2) (n : Nat) (pos : 0 < n) :
      Folding (word h (Board.diag (n+1))) (word (h+1) B)
  | one {h : Nat} {B : Board} (two : B.len = 2) :
      Folding (word 0 (Board.diag 1)) (word (h+1) B)
  | zero {B : Board} {n : Nat} (last : B.len = n+1) :
      Folding (word 0 (Board.diag n)) (word 0 B)

theorem ordinaryAcc {B : Board} {h m : Nat} (v : B.Valid h m) : Acc Ordinary (word h B) := by
  have a := validAcc .ordinary v
  clear v
  induction a with
  | intro B _ ih =>
    constructor
    intro D s
    cases s with
    | run e => exact ih _ e.hop

theorem ordinaryLimit : Acc Ordinary limit := by
  constructor
  intro D s
  cases s with
  | start h pos => exact ordinaryAcc (diag_valid h 1)

theorem zeroAcc (B : Board) : Acc Folding (word 0 B) := by
  suffices w : ∀ n, B.len = n → Acc Folding (word 0 B) from w _ rfl
  intro n
  induction n generalizing B with
  | zero =>
    intro eq
    constructor
    intro D s
    cases s with
    | run p _ _ => contradiction
    | zero l => omega
  | succ n ih =>
    intro eq
    constructor
    intro D s
    cases s with
    | run p _ _ => contradiction
    | zero l => exact ih _ (by simp only [Board.diag]; omega)

theorem foldAcc {B : Board} {h m : Nat} (v : B.Valid h m) : Acc Folding (word h B) := by
  induction h generalizing B m with
  | zero => exact zeroAcc _
  | succ h lower =>
    have a := validAcc .fold v
    clear v
    induction a with
    | intro B _ ih =>
      constructor
      intro D s
      cases s with
      | run p more e => exact ih _ e.hop
      | diag two n _ => exact lower (diag_valid h n)
      | one _ => exact zeroAcc _

theorem seedAcc {h : Nat} : Acc Folding (seed h) := foldAcc (diag_valid h 1)

theorem foldLimit : Acc Folding limit := by
  constructor
  intro D s
  cases s with
  | start h pos => exact seedAcc

theorem foldingTrim {h n : Nat} {B : Board} (ph : 0 < h) (lt : n < B.len) (enough : 2 ≤ n) :
    TransGen Folding (word h (B.take n)) (word h B) := by
  suffices go : ∀ m, n+m+1 = B.len → TransGen Folding (word h (B.take n)) (word h B) by
    exact go (B.len-n-1) (by omega)
  intro m
  induction m generalizing B with
  | zero =>
    intro eq
    exact .single (.run ph (by omega) (.crop (by omega)))
  | succ m ih =>
    intro eq
    have e : (B.take (n+m+1)).len = n+m+1 := rfl
    exact .tail (ih (B := B.take (n+m+1)) (by omega) (by omega))
      (.run ph (by omega) (.crop (by omega)))

theorem foldHop {B D : Board} {h : Nat} (s : Hop .fold h D B) (ph : 0 < h)
    (before : 2 < B.len) (after : 2 ≤ D.len) : TransGen Folding (word h D) (word h B) := by
  cases s with
  | trim lt => exact foldingTrim ph lt after
  | @pos B c t n f long =>
    have bound := Nat.le_mul_of_pos_right (n+1) c.posWidth
    have cut : n < (B.copy c t (c.x+(n+1)*c.width)).len := by
      change n < c.x+(n+1)*c.width; omega
    exact .tail (foldingTrim ph cut after) (.run ph before (.pos f _ (Nat.succ_pos _)))

/-- Comparison uses just the literal moves above 0(1^h); the source can
continue after any number of its own height drops. -/
theorem chartsFit {h H : Nat} {a : Marks} {B S : Board} (C : Charts h H a B S) :
    Fits Ordinary Folding (word H S) (word h B) := by
  let f (x y : Node) := ∃ S B a, x = word H S ∧ y = word h B ∧ Charts h H a B S
  refine ⟨f,⟨S,B,a,rfl,rfl,C⟩,?_⟩
  rintro x y ⟨s,b,a,rfl,rfl,chart⟩ next move
  cases move with
  | @run H d s e =>
    obtain ⟨t,g,c,hops⟩ := chart.advance e.hop
    refine ⟨word h t,?_,d,t,g,rfl,rfl,c⟩
    have ph := chart.spine.pos
    rcases hops with ⟨step,more⟩|⟨w,k,l,mw,mb⟩
    · exact foldHop step ph more c.long
    · exact (foldHop k ph mw c.long).trans (foldHop l ph mb (Nat.le_of_lt mw))

theorem finiteDiagonal {h : Nat} (ph : 0 < h) (H N : Nat) :
    Fits Ordinary Folding (word H (diag (N+1))) (word h (diag (N*stride H+3))) :=
  chartsFit (startChart h H N ph)

theorem fullLower {h : Nat} (ph : 0 < h) : Fits Ordinary Folding limit (seed (h+1)) := by
  apply Fits.node
  intro x e
  cases e with
  | start H _ =>
    refine ⟨_,?_,finiteDiagonal ph H 1⟩
    exact .single (.diag rfl (1 * stride H + 2) (by omega))

/-- The three-row seed and therefore also the total limit have strictly
greater descent rank than the entire ordinary system. -/
theorem strictSeed : LowerRank Ordinary Folding limit (seed 3) :=
  (fullLower (h := 1) (by decide)).strict (.single (.diag rfl 1 (by decide))) seedAcc

theorem strictLimit : LowerRank Ordinary Folding limit limit :=
  (fullLower (h := 1) (by decide)).strict (.single (.start 2 (by decide))) foldLimit

end Fold
