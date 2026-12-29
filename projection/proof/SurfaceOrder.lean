import InitialSegments

/-!
Order of the parameters in the printed projection. Labels are coordinates
in the ordered intervals of a single argument. The same tree type is used
on both sides of the calculation, but the trees need not have the same
shape. In particular pack changes both nesting and the number of units.
-/
namespace Projection.Binding.Parameters

abbrev Name := List Nat
def alpha : Name := [2]
def selfPoint : Name := [2,1,1]
def second : Name := [2,2]

inductive Sum where
  | zero
  | add (key : Name) (arg rest : Sum)
  deriving DecidableEq

namespace Sum

theorem names (i j : Name) : i < j ∨ i = j ∨ j < i := by
  induction i generalizing j with
  | nil =>
    cases j with
    | nil => exact .inr (.inl rfl)
    | cons => exact .inl List.Lex.nil
  | cons i u ih =>
    cases j with
    | nil => exact .inr (.inr List.Lex.nil)
    | cons j v =>
      rcases Nat.lt_trichotomy i j with h|rfl|h
      · exact .inl (List.Lex.rel h)
      · rcases ih v with h|rfl|h
        · exact .inl (List.Lex.cons h)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (List.Lex.cons h))
      · exact .inr (.inr (List.Lex.rel h))

inductive Less : Sum → Sum → Prop where
  | empty {k a r} : Less .zero (.add k a r)
  | head {i j a b r s} : i < j → Less (.add i a r) (.add j b s)
  | arg {i a b r s} : Less a b → Less (.add i a r) (.add i b s)
  | rest {i a r s} : Less r s → Less (.add i a r) (.add i a s)

theorem irrefl (x : Sum) : ¬Less x x := by
  induction x with
  | zero => intro h; cases h
  | add k a r ha hr =>
    intro h
    cases h with
    | head lt => exact List.lt_irrefl _ lt
    | arg lt => exact ha lt
    | rest lt => exact hr lt

theorem tri (x y : Sum) : Less x y ∨ x = y ∨ Less y x := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => exact .inr (.inl rfl)
    | add => exact .inl .empty
  | add i a r ha hr =>
    cases y with
    | zero => exact .inr (.inr .empty)
    | add j b s =>
      rcases names i j with h|rfl|h
      · exact .inl (.head h)
      · rcases ha b with h|rfl|h
        · exact .inl (.arg h)
        · rcases hr s with h|rfl|h
          · exact .inl (.rest h)
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.rest h))
        · exact .inr (.inr (.arg h))
      · exact .inr (.inr (.head h))

theorem asymmetric {x y : Sum} (h : Less x y) : ¬ Less y x := by
  induction h with
  | empty => intro g; cases g
  | head lt => intro g; cases g <;> rename_i e
               · exact List.lt_irrefl _ (List.lt_trans lt e)
               · exact List.lt_irrefl _ lt
               · exact List.lt_irrefl _ lt
  | arg lt ih =>
    intro g
    cases g with
    | head u => exact List.lt_irrefl _ u
    | arg u => exact ih u
    | rest => exact irrefl _ lt
  | rest lt ih =>
    intro g
    cases g with
    | head u => exact List.lt_irrefl _ u
    | arg u => exact irrefl _ u
    | rest u => exact ih u

def first : Sum → Option Name
  | zero => none
  | add k _ _ => some k

def high : Sum → Prop
  | zero => True
  | add i _ r => (¬ i < alpha) ∧ high r

-- Separate the part belonging to the current enumeration from its
-- exterior suffix. Only the former acquires a new projection.
def parts : Sum → Sum × Sum
  | zero => (.zero,.zero)
  | add i a r =>
    if i < alpha then (.zero,.add i a r)
    else (.add i a r.parts.1,r.parts.2)

theorem parts_high (x : Sum) : high x.parts.1 := by
  induction x with
  | zero => trivial
  | add i a r _ h =>
    rw [parts]
    split
    · trivial
    · exact ⟨by assumption,h⟩

theorem parts_order {x y : Sum} (h : Less x y) :
    Less x.parts.1 y.parts.1 ∨ x.parts.1 = y.parts.1 ∧ Less x.parts.2 y.parts.2 := by
  induction h with
  | @empty k a r =>
    simp only [parts]
    split
    · exact .inr ⟨rfl,.empty⟩
    · exact .inl .empty
  | @head i j a b r s lt =>
    rw [parts,parts]
    by_cases hi : i < alpha
    · rw [if_pos hi]
      split
      · exact .inr ⟨rfl,.head lt⟩
      · exact .inl .empty
    · have hj : ¬j < alpha := fun e => hi (List.lt_trans lt e)
      rw [if_neg hi,if_neg hj]
      exact .inl (.head lt)
  | arg lt _ =>
    rw [parts,parts]
    split
    · exact .inr ⟨rfl,.arg lt⟩
    · exact .inl (.arg lt)
  | rest lt ih =>
    rw [parts,parts]
    split
    · exact .inr ⟨rfl,.rest lt⟩
    · rcases ih with h|⟨e,h⟩
      · exact .inl (.rest h)
      · simp only [e]
        exact .inr ⟨trivial,h⟩

-- Inside this block α denotes ω^0 when the argument is empty.
def inc : Sum → Sum
  | zero => .add alpha .zero .zero
  | add i a r => .add i a r.inc

theorem smaller_inc (x : Sum) : Less x x.inc := by
  induction x with
  | zero => exact .empty
  | add _ _ _ _ h => exact .rest h

theorem next_or_less {x y : Sum} (h : Less x y) (hy : high y) :
    Less x.inc y ∨ x.inc = y := by
  induction h with
  | @empty k a r =>
    rcases names alpha k with u|e|u
    · exact .inl (.head u)
    · subst k
      cases a with
      | zero =>
        cases r with
        | zero => exact .inr rfl
        | add => exact .inl (.rest .empty)
      | add => exact .inl (.arg .empty)
    · exact False.elim (hy.1 u)
  | head u => exact .inl (.head u)
  | arg u => exact .inl (.arg u)
  | rest _ ih =>
    rcases ih hy.2 with u|u
    · exact .inl (.rest u)
    · simp only [inc,u]
      exact .inr trivial

theorem before_inc {x y : Sum} (h : Less x y) : Less x y.inc := by
  induction h with
  | empty => exact .empty
  | head u => exact .head u
  | arg u => exact .arg u
  | rest _ ih => exact .rest ih

def returns (i : Name) : Sum → Bool
  | zero => false
  | add k _ _ => !(decide (k < alpha)) && (decide (i = alpha) || !(decide (i < k)))

def raised (atSecond : Bool) : Sum → Bool
  | zero => false
  | add i a r => (atSecond && decide (i = selfPoint)) || a.returns i || raised atSecond r

def finite : Sum → Bool
  | zero => true
  | add i a r => decide (i = alpha) && decide (a = .zero) && r.finite

theorem raised_inc (s : Bool) (x : Sum) : raised s x.inc = raised s x := by
  induction x with
  | zero => cases s <;> decide
  | add _ _ _ _ ih => simp only [inc,raised,ih]

theorem finite_inc (x : Sum) : finite x.inc = finite x := by
  induction x with
  | zero => decide
  | add _ _ _ _ ih => simp only [inc,finite,ih]

def shift (k : Name) (x : Sum) :=
  if x.raised (decide (k = second)) || (decide (k = alpha) && x.finite) then x.inc else x

theorem shift_order (k : Name) {x y : Sum} (h : Less x y) (hy : high y) :
    Less (shift k x) (shift k y) := by
  rcases next_or_less h hy with g|rfl
  · unfold shift
    split <;> split
    · exact before_inc g
    · exact g
    · exact before_inc h
    · exact h
  · simp only [shift,raised_inc,finite_inc]
    split <;> apply smaller_inc

def sector (x : Sum) := x.parts.1.first.getD alpha

theorem sector_order {x y : Sum} (h : Less x y) :
    x.sector < y.sector ∨ x.sector = y.sector := by
  rcases parts_order h with g|⟨e,_⟩
  · have hy := parts_high y
    unfold sector
    generalize x.parts.1 = a at g ⊢
    generalize y.parts.1 = b at g hy ⊢
    cases g with
    | @empty k arg tail =>
      rcases names alpha k with u|u|u
      · exact .inl u
      · exact .inr u
      · exact False.elim (hy.1 u)
    | head lt => exact .inl lt
    | arg => exact .inr rfl
    | rest => exact .inr rfl
  · exact .inr (by unfold sector; rw [e])

def pack (x : Sum) :=
  if second < x.sector then x
  else add x.sector (shift x.sector x.parts.1) x.parts.2

theorem pack_key (x : Sum) : ∃ a b, x.pack = .add x.sector a b := by
  rw [pack]
  split
  · rename_i h
    cases x with
    | zero => exact False.elim ((by decide : ¬ second < alpha) h)
    | add i a r =>
      by_cases t : i < alpha
      · have g : (add i a r).sector = alpha := by simp [sector,parts,t,first]
        exact False.elim ((by decide : ¬ second < alpha) (g ▸ h))
      · exact ⟨a,r,by simp [sector,parts,t,first]⟩
  · exact ⟨_,_,rfl⟩

theorem pack_order {x y : Sum} (h : Less x y) : Less x.pack y.pack := by
  rcases sector_order h with e|e
  · obtain ⟨a,b,xh⟩ := x.pack_key
    obtain ⟨c,d,yh⟩ := y.pack_key
    rw [xh,yh]
    exact .head e
  · rw [pack,pack,e]
    split
    · exact h
    · rcases parts_order h with g|⟨g,j⟩
      · exact .arg (shift_order _ g y.parts_high)
      · rw [g]
        exact .rest j

-- In each argument the intervals can be numbered locally. The argument
-- of a power is its exponent, and the argument of ψ is read at its own
-- point. The ordinary, first, self and second intervals have these
-- coordinates even though their displayed leading factors differ.
inductive Frame where
  | ordinary | atAlpha | lower | atSelf | atSecond
  deriving DecidableEq

def choose (f : Frame) (h : Option Name) : Frame :=
  let k := h.getD alpha
  match f with
  | .ordinary => .ordinary
  | .atAlpha =>
    if second < k then .ordinary else if selfPoint < k then .atSecond
    else if alpha < k then .atSelf else .lower
  | .lower => if alpha < k then .ordinary else .lower
  | .atSelf => if selfPoint < k then .ordinary else .atSelf
  | .atSecond => if second < k then .ordinary else .atSecond

def enter (f : Frame) (k : Name) : Frame :=
  if k = alpha then
    if f = .ordinary then .atAlpha else .lower
  else if k = selfPoint ∧ f = .atSelf then .atSelf
  else if k = second ∧ f = .atSecond then .atSecond
  else .ordinary

def finish (f : Frame) (x : Sum) := if f = .atAlpha then x.pack else x

theorem finish_order (f : Frame) {x y : Sum} (h : Less x y) :
    Less (finish f x) (finish f y) := by
  unfold finish
  split
  · exact pack_order h
  · exact h

def run : Sum → Frame → Sum
  | zero, _ => zero
  | add i a r, f =>
    let g := enter f i
    add i (finish g (run a (choose g a.first))) (run r f)

-- The first summand determines the frame of the whole sum. In
-- particular appending terms does not change any previous argument.
theorem run_order {x y : Sum} (h : Less x y) (f g : Frame)
    (same : x.first = y.first → f = g) : Less (x.run f) (y.run g) := by
  induction h generalizing f g with
  | empty => exact .empty
  | head u => exact .head u
  | arg _ ih =>
    have e := same rfl
    subst g
    exact .arg (finish_order _ (ih _ _ (by intro eq; rw [eq])))
  | rest _ ih =>
    have e := same rfl
    subst g
    exact .rest (ih f f (fun _ => rfl))

def write : Sum → Nat → List (List Nat)
  | zero, _ => []
  | add k a r, d => (d :: k) :: (a.write (d+1) ++ r.write d)

open Expression in
theorem earlier (x : Sum) {d : Nat} {u : List (List Nat)} (h : Earlier d u) :
    Earlier (d+1) (x.write d ++ u) := by
  cases x with
  | zero =>
    cases u with
    | nil => trivial
    | cons k r =>
      cases k with
      | nil => exact False.elim h
      | cons i _ => exact Nat.lt_succ_of_lt (show i < d from h)
  | add => exact Nat.lt_succ_self d

open Expression in
theorem write_order {x y : Sum} (h : Less x y) (d : Nat) (u v : List (List Nat))
    (hu : Earlier d u) (hv : Earlier d v) :
    x.write d ++ u < y.write d ++ v := by
  induction h generalizing d u v with
  | empty =>
    cases u with
    | nil => exact List.Lex.nil
    | cons k _ =>
      cases k with
      | nil => exact False.elim hu
      | cons i _ => exact List.Lex.rel (List.Lex.rel (show i < d from hu))
  | head e => exact List.Lex.rel (List.Lex.cons e)
  | arg _ ih =>
    simp only [write,List.cons_append,List.append_assoc]
    exact List.Lex.cons (ih _ _ _ (earlier _ hu) (earlier _ hv))
  | @rest i a r s _ ih =>
    simp only [write,List.cons_append,List.append_assoc]
    apply List.Lex.cons
    have aux (l : List (List Nat)) :
        l ++ (r.write d ++ u) < l ++ (s.write d ++ v) := by
      induction l with
      | nil => exact ih d u v hu hv
      | cons _ _ h' => exact List.Lex.cons h'
    exact aux _

theorem write_strict {x y : Sum} : x.write 0 < y.write 0 ↔ Less x y := by
  have core {s t : Sum} (l : Less s t) : s.write 0 < t.write 0 := by
    simpa using write_order l 0 [] [] trivial trivial
  refine ⟨fun l => ?_,core⟩
  rcases tri x y with e|rfl|e
  · exact e
  · exact False.elim (List.lt_irrefl _ l)
  · exact False.elim (List.lt_irrefl _ (List.lt_trans l (core e)))

theorem run_strict {x y : Sum} :
    Less (x.run .ordinary) (y.run .ordinary) ↔ Less x y := by
  have core {s t : Sum} (h : Less s t) : Less (s.run .ordinary) (t.run .ordinary) :=
    run_order h _ _ (fun _ => rfl)
  refine ⟨fun h => ?_,core⟩
  rcases tri x y with e|rfl|e
  · exact e
  · exact False.elim (irrefl _ h)
  · exact False.elim (asymmetric h (core e))

end Sum

def calls : Expression → Sum
  | .zero => .zero
  | .call x a r => .add x.word (calls a) (calls r)

theorem calls_word (t : Expression) (d : Nat) :
    (calls t).write d = t.write Slot.word d := by
  induction t generalizing d with
  | zero => rfl
  | call _ _ _ ha hr => simp only [calls,Sum.write,Expression.write,ha,hr]

def value (t : Expression) := (calls t).run .ordinary

theorem direct_order {x y : Expression} (hx : x.standardContext) (hy : y.standardContext) :
    matrix x < matrix y ↔ Sum.Less (value x) (value y) := by
  rw [value,value,Sum.run_strict,← Sum.write_strict,calls_word,calls_word]
  exact Expression.strict hx hy

theorem unique {x y : Expression} (hx : x.standardContext) (hy : y.standardContext)
    (e : value x = value y) : x = y := by
  rcases Sum.tri (calls x) (calls y) with lt|eq|lt
  · have l : Sum.Less (value x) (value y) := Sum.run_strict.mpr lt
    rw [e] at l
    exact False.elim (Sum.irrefl _ l)
  · refine Expression.injective hx hy (.inr ?_)
    rw [← calls_word,← calls_word,eq]
  · have l : Sum.Less (value y) (value x) := Sum.run_strict.mpr lt
    rw [e] at l
    exact False.elim (Sum.irrefl _ l)

-- A full formula serializes the actual argument tree. No matrix, index
-- into a table, or expansion path is supplied to the reader.
inductive Token where
  | start (k : Name)
  | stop

def spell : Sum → List Token
  | .zero => [.stop]
  | .add k a r => .start k :: (spell a ++ spell r)

def parse : Nat → List Token → Option (Sum × List Token)
  | 0, _ => none
  | _+1, [] => none
  | _+1, .stop::xs => some (.zero,xs)
  | n+1, .start k::xs => do
    let (a,ys) ← parse n xs
    let (r,zs) ← parse n ys
    return (.add k a r,zs)

theorem read_spell (x : Sum) (rest : List Token) (n : Nat) (h : (spell x).length ≤ n) :
    parse n (spell x ++ rest) = some (x,rest) := by
  induction x generalizing n rest with
  | zero =>
    cases n with
    | zero => simp [spell] at h
    | succ => rfl
  | add k a r ha hr =>
    simp only [spell,List.length_cons,List.length_append] at h
    cases n with
    | zero => omega
    | succ n =>
      simp only [spell,List.cons_append,List.append_assoc,parse]
      rw [ha _ _ (by omega)]
      simp [hr rest n (by omega)]

-- The interpretation of a proposed abbreviation is independent of
-- the writer. It may be partial. The test is equality of parameters.
inductive Text where
  | full (ts : List Token)
  | short (s : String)

abbrev Reader := String → Option Sum

def evaluate (read : Reader) : Text → Option Sum
  | .short s => read s
  | .full ts => (parse ts.length ts).map Prod.fst

def checked (read : Reader) (s : String) (x : Sum) : Text :=
  if read s = some x then .short s else .full (spell x)

theorem accepted (read : Reader) (s : String) (x : Sum) :
    evaluate read (checked read s x) = some x := by
  rw [checked]
  split
  · exact ‹read s = some x›
  · have h := read_spell x [] (spell x).length (Nat.le_refl _)
    rw [List.append_nil] at h
    simp [evaluate,h]

theorem printed_order (read : Reader) (s t : String) {x y : Expression}
    (hx : x.standardContext) (hy : y.standardContext) :
    matrix x < matrix y ↔
    ∃ a b, evaluate read (checked read s (value x)) = some a ∧
           evaluate read (checked read t (value y)) = some b ∧ Sum.Less a b := by
  rw [accepted,accepted,direct_order hx hy]
  simp

-- Standard values are generated by the projection steps, independently
-- of numeric expansion. A missing bound means the whole proper segment.
def underValue (b : Option Expression) (x : Sum) :=
  ∀ t, b = some t → Sum.Less x (value t)

abbrev Values (b : Option Expression) :=
  {x : Sum // (∃ t, Generated t ∧ value t = x) ∧ underValue b x}

theorem restrictValue {b : Option Expression} (hb : admissible b)
    {t : Expression} (h : Generated t) :
    under matrix b (matrix t) ↔ underValue b (value t) :=
  ⟨fun l s e => (direct_order h.read.1 (hb s e).read.1).mp (l s e),
   fun l s e => (direct_order h.read.1 (hb s e).read.1).mpr (l s e)⟩

variable {b : Option Expression}

noncomputable def convert (hb : admissible b) (x : Matrices b) : Values b :=
  let a := (⟨x.val,x.property.1⟩ : {c // Numeric c})
  let q := decode_matrix a
  ⟨value (decodeMatrix a),⟨_,q.1,rfl⟩,(restrictValue hb q.1).mp (q.2.symm ▸ x.property.2)⟩

noncomputable def reverseValue (hb : admissible b) (y : Values b) : Matrices b :=
  let t := Classical.choose y.property.1
  let q := Classical.choose_spec y.property.1
  ⟨matrix t,q.1.read.2,(restrictValue hb q.1).mpr (q.2.symm ▸ y.property.2)⟩

theorem convert_at (hb : admissible b) (x : Matrices b)
    {t : Expression} (h : Generated t) (e : matrix t = x.val) : (convert hb x).val = value t := by
  have u := decode_matrix ⟨x.val,x.property.1⟩
  exact congrArg value (Expression.injective u.1.read.1 h.read.1 (.inl (u.2.trans e.symm)))

theorem reverse_at (hb : admissible b) (y : Values b)
    {t : Expression} (h : Generated t) (e : value t = y.val) : (reverseValue hb y).val = matrix t := by
  have u := Classical.choose_spec y.property.1
  exact congrArg matrix (unique u.1.read.1 h.read.1 (u.2.trans e.symm))

theorem all_segments (hb : admissible b) :
    (∀ x : Matrices b, reverseValue hb (convert hb x) = x) ∧
    (∀ y : Values b, convert hb (reverseValue hb y) = y) ∧
    (∀ x y : Matrices b, x.val < y.val ↔ Sum.Less (convert hb x).val (convert hb y).val) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨t,h,e⟩ := x.property.1.read
    exact Subtype.ext ((reverse_at hb _ h (convert_at hb x h e).symm).trans e)
  · intro y
    obtain ⟨t,h,e⟩ := y.property.1
    exact Subtype.ext ((convert_at hb _ h (reverse_at hb y h e).symm).trans e)
  · intro x y
    obtain ⟨t,h,e⟩ := x.property.1.read
    obtain ⟨u,k,f⟩ := y.property.1.read
    rw [convert_at hb x h e,convert_at hb y k f,←e,←f]
    exact direct_order h.read.1 k.read.1

#print axioms direct_order
#print axioms printed_order
#print axioms all_segments

end Projection.Binding.Parameters
