import SurfaceOrder

namespace Projection.Binding.Parameters

namespace Sum

def lead : Sum → Sum
  | .zero => .zero
  | .add i a _ => .add i a .zero

def Ordered : Sum → Prop
  | .zero => True
  | .add i a r => Ordered a ∧ Ordered r ∧ ¬Less (.add i a .zero) r.lead

def concat : Sum → Sum → Sum
  | .zero, x => x
  | .add i a r, x => .add i a (concat r x)

variable {x y z : Sum}

theorem transitive (h : Less x y) (l : Less y z) : Less x z :=
  write_strict.mp (List.lt_trans (write_strict.mpr h) (write_strict.mpr l))

theorem write_concat (x y : Sum) (d : Nat) :
    (concat x y).write d = x.write d ++ y.write d := by
  induction x with
  | zero => rfl
  | add i a r _ h => simp [concat,write,h]

theorem write_injective (e : x.write 0 = y.write 0) : x = y := by
  rcases tri x y with h|h|h
  · have l := write_strict.mpr h
    rw [e] at l
    exact (List.lt_irrefl _ l).elim
  · exact h
  · have l := write_strict.mpr h
    rw [e] at l
    exact (List.lt_irrefl _ l).elim

def Reduces (x y : Sum) :=
  Ordered x → Ordered y ∧ ¬Less x y ∧ ¬Less x.lead y.lead

theorem Reduces.before (h : Reduces x y) (p : Sum) : Reduces (concat p x) (concat p y) := by
  induction p with
  | zero => exact h
  | add i a r _ ih =>
    rintro ⟨u,v,w⟩
    obtain ⟨a₁,b,c⟩ := ih v
    refine ⟨⟨u,a₁,?_⟩,?_,irrefl _⟩
    · intro e
      rcases tri (concat r x).lead (concat r y).lead with le|le|le
      · exact c le
      · rw [le] at w;exact w e
      · exact w (transitive e le)
    · intro e
      cases e with
      | head t => exact List.lt_irrefl _ t
      | arg t => exact irrefl _ t
      | rest t => exact b t

theorem node_ordered (i : Name) (p : Ordered x) : Ordered (.add i x .zero) :=
  ⟨p,trivial,by intro h;cases h⟩

theorem Reduces.node (h : Reduces x y) (i : Name) :
    Reduces (.add i x .zero) (.add i y .zero) := by
  intro g
  have u := h g.1
  have l : ¬Less (.add i x .zero) (.add i y .zero) := by
    intro t
    cases t with
    | head p => exact List.lt_irrefl _ p
    | arg p => exact u.2.1 p
    | rest p => exact irrefl _ p
  exact ⟨node_ordered _ u.1,l,l⟩

theorem not_below_zero (x : Sum) : ¬Less x .zero := by intro l;cases l

theorem drop_last (x : Sum) : Reduces x .zero :=
  fun _ => ⟨trivial,not_below_zero x,not_below_zero x.lead⟩

theorem ordered_left (h : Ordered (concat x y)) : Ordered x := by
  induction x with
  | zero => trivial
  | add i a r _ ih =>
    refine ⟨h.1,ih h.2.1,?_⟩
    cases r with
    | zero => intro l;cases l
    | add => exact h.2.2

theorem ordered_right (h : Ordered (concat x y)) : Ordered y := by
  induction x with
  | zero => exact h
  | add i a r _ ih => exact ih h.2.1

-- Increase only the active second-row heights in a copied subtree.
def raiseKey (k n : Nat) : Name → Name
  | [] => []
  | h::s => (if k < h then h+n else h)::s

def raise (k n : Nat) : Sum → Sum
  | .zero => .zero
  | .add i a r => .add (raiseKey k n i)
      (if k < i.headD 0 then raise k n a else a) (raise k n r)

theorem raiseKey_lt {i j : Name} (h : i < j) (k n : Nat) : raiseKey k n i < raiseKey k n j := by
  cases h with
  | nil => exact List.Lex.nil
  | cons l => exact List.Lex.cons l
  | rel l =>
    unfold raiseKey
    apply List.Lex.rel
    split <;> split <;> omega

theorem raise_lt (h : Less x y) (k n : Nat) : Less (raise k n x) (raise k n y) := by
  induction h with
  | empty => exact .empty
  | head e => exact .head (raiseKey_lt e k n)
  | arg e ih =>
    apply Less.arg
    split <;> assumption
  | rest _ ih => exact .rest ih

theorem raise_not_lt (h : ¬Less x y) (k n : Nat) : ¬Less (raise k n x) (raise k n y) := by
  rcases tri x y with l|rfl|l
  · exact False.elim (h l)
  · exact irrefl _
  · exact asymmetric (raise_lt l k n)

theorem raise_ordered (h : Ordered x) (k n : Nat) : Ordered (raise k n x) := by
  induction x with
  | zero => trivial
  | add i a r ha hr =>
    rw [raise,Ordered]
    refine ⟨?_,hr h.2.1,?_⟩
    · split
      · exact ha h.1
      · exact h.1
    · have e : (raise k n r).lead = raise k n r.lead := by cases r <;> rfl
      rw [e]
      exact raise_not_lt h.2.2 k n

theorem raise_concat (x y : Sum) (k n : Nat) :
    raise k n (concat x y) = concat (raise k n x) (raise k n y) := by
  induction x with
  | zero => rfl
  | add i a r _ h => simp [concat,raise,h]

theorem raise_zero (x : Sum) (k : Nat) : raise k 0 x = x := by
  induction x with
  | zero => rfl
  | add i a r ha hr =>
    cases i <;> simp [raise,raiseKey,ha,hr]

end Sum

open _root_.Projection.Binding.Parameters.Sum

def numbers : Expression → Sum
  | .zero => .zero
  | .call s a r => .add s.rows (numbers a) (numbers r)

theorem numbers_write (t : Expression) (d : Nat) :
    (numbers t).write d = t.write Slot.rows d := by
  induction t generalizing d with
  | zero => rfl
  | call s a r ha hr => simp only [numbers,write,ha,hr,Expression.write]

theorem numbers_append (t u : Expression) :
    numbers (t.append u) = concat (numbers t) (numbers u) := by
  induction t with
  | zero => rfl
  | call s a r _ hr => simp [Expression.append,numbers,concat,hr]

theorem raised_write (t : Expression) (k n d : Nat) :
    (raise k n (numbers t)).write d = t.shift k n d := by
  induction t generalizing d with
  | zero => rfl
  | call s a r ha hr =>
    by_cases h : k < s.height <;>
      simp [numbers,Slot.rows,raise,raiseKey,h,write,ha,hr,numbers_write,Expression.shift]

def insert (r : Ray) (x : Sum) : Sum :=
  match r with
  | .hole => x
  | .frame s l t => .add s.rows (concat (numbers l) (insert t x)) .zero

theorem numbers_insert (r : Ray) (x : Expression) :
    numbers (r.fill x) = insert r (numbers x) := by
  induction r with
  | hole => rfl
  | frame s l r ih => simp only [Ray.fill,insert,numbers,numbers_append,ih]

theorem insert_reduces {x y : Sum} (h : Reduces x y) (r : Ray) :
    Reduces (insert r x) (insert r y) := by
  induction r with
  | hole => exact h
  | frame s l r ih => exact (ih.before (numbers l)).node s.rows

theorem put_reduces {t u : Expression} (p : Outside) (h : Reduces (numbers t) (numbers u)) :
    Reduces (numbers (p.put t)) (numbers (p.put u)) := by
  simp only [Outside.put,numbers_append,numbers_insert]
  exact (insert_reduces h _).before _

def leaf (k : Name) : Sum := .add k .zero .zero

theorem shorter (x : Sum) (k : Name) : Less x (concat x (leaf k)) := by
  induction x with
  | zero => exact .empty
  | add i a r _ ih => exact .rest ih

theorem parallel_sorted (s : Slot) {l : Expression} (h : Ordered (numbers l))
    (extra : Bool) (n : Nat) : Ordered (numbers (Expression.repeatAt s l extra n)) := by
  induction n with
  | zero =>
    cases extra
    · trivial
    · exact node_ordered _ trivial
  | succ n ih =>
    refine ⟨h,ih,?_⟩
    cases n with
    | zero =>
      cases extra
      · exact not_below_zero _
      · have stop {x : Sum} : ¬Less (.add s.rows x .zero) (leaf s.rows) := by
          intro e
          cases e with
          | head g => exact List.lt_irrefl _ g
          | arg g => exact not_below_zero _ g
          | rest g => exact irrefl _ g
        exact stop
    | succ => exact irrefl _

theorem parallel_reduces (s : Slot) (l : Expression) (n : Nat) (extra : Bool) :
    Reduces (numbers (.call s (l.append (.call start .zero .zero)) .zero))
      (numbers (Expression.repeatAt s l extra (n+1))) := by
  simp only [numbers,numbers_append]
  intro h
  have g := shorter (numbers l) start.rows
  refine ⟨parallel_sorted s (ordered_left h.1) extra (n+1),?_,?_⟩
  · exact asymmetric (Less.arg g)
  · exact asymmetric (Less.arg g)

def along (k n : Nat) (r : Ray) (x : Sum) : Sum :=
  match r with
  | .hole => x
  | .frame s l t => .add [s.height+n,s.point.family]
      (concat (raise k n (numbers l)) (along k n t x)) .zero

theorem along_write (k n : Nat) (r : Ray) (x : Sum) (d : Nat) :
    (along k n r x).write d = r.shift k n d ++ x.write (d+r.length) := by
  induction r generalizing d with
  | hole => rfl
  | frame s l t ih =>
    simp only [along,write,write_concat,raised_write,ih,Ray.shift,Ray.length,
      List.append_nil,List.cons_append,List.append_assoc]
    rw [show d+1+t.length=d+(t.length+1) by omega]

theorem raise_insert {k : Nat} {r : Ray} (high : r.high k) (n : Nat) (x : Sum) :
    raise k n (insert r x) = along k n r (raise k n x) := by
  induction r with
  | hole => rfl
  | frame s l t ih =>
    obtain ⟨g,h⟩ := high
    simp [insert,raise,Slot.rows,raiseKey,g,raise_concat,ih h,along]

theorem along_reduces {x y : Sum} (h : Reduces x y) (k n : Nat) (r : Ray) :
    Reduces (along k n r x) (along k n r y) := by
  induction r with
  | hole => exact h
  | frame s l t ih =>
    exact (ih.before (raise k n (numbers l))).node [s.height+n,s.point.family]

namespace Nested

def body (s : Segment) (x : Sum) :=
  concat (numbers s.left) (insert s.tail x)

def moved (s : Segment) (m : Nat) (x : Sum) :=
  concat (raise s.root.height m (numbers s.left)) (along s.root.height m s.tail x)

def base (s : Segment) (w : Nat) :=
  [s.root.height+w*s.delta,s.root.point.family]

def tip (s : Segment) (w : Nat) :=
  [s.stop.height+w*s.delta,s.stop.point.family]

def copies (s : Segment) (extra : Bool) : Nat → Nat → Sum
  | 0, w => if extra then leaf (base s (w+1)) else .zero
  | n+1, w => .add (base s (w+1))
      (moved s ((w+1)*s.delta) (copies s extra n (w+1))) .zero

theorem copies_write (s : Segment) (extra : Bool) (n w d : Nat) :
    (copies s extra n w).write d = s.columns extra n w d := by
  induction n generalizing d w with
  | zero => cases extra <;> simp [copies,Segment.columns,base,leaf,write]
  | succ n ih =>
    simp only [copies,base,moved,write,write_concat,along_write,raised_write,ih,
      Segment.columns,Segment.shifted,List.append_nil,List.cons_append,List.append_assoc]
    rw [show d+1+s.tail.length=d+s.width by unfold Segment.width; omega]

variable {s : Segment} {a : Slot → Prop}

theorem smaller (v : s.usable a) (w : Nat) : base s (w+1) < tip s w := by
  obtain ⟨_,_,_,_,u,_,f⟩ := v
  unfold base tip
  by_cases g : s.stop.point.family = 1
  · have e : s.delta = 0 := by simp [Segment.delta,g]
    simp only [e,Nat.mul_zero,Nat.add_zero]
    exact List.Lex.rel u
  · have e : s.delta = s.stop.height-s.root.height := by simp [Segment.delta,g]
    rw [Nat.succ_mul,show s.root.height+(w*s.delta+s.delta)=s.stop.height+w*s.delta by omega]
    have eq := f.resolve_left g
    exact List.Lex.cons (List.Lex.rel (show s.root.point.family < s.stop.point.family by omega))

theorem moved_ordered (v : s.usable a)
    (ok : Ordered (body s (leaf s.stop.rows))) (w : Nat) :
    Ordered (moved s (w*s.delta) (leaf (tip s w))) := by
  have h := raise_ordered ok s.root.height (w*s.delta)
  obtain ⟨_,_,high,_,lt,_⟩ := v
  unfold body at h
  rw [raise_concat,raise_insert high] at h
  simpa [leaf,raise,raiseKey,Slot.rows,lt,moved,tip] using h

theorem copies_reduce (v : s.usable a)
    (ok : Ordered (body s (leaf s.stop.rows))) (extra : Bool) (n w : Nat) :
    Reduces (leaf (tip s w)) (copies s extra n w) := by
  induction n generalizing w with
  | zero =>
    cases extra
    · exact drop_last _
    · have l := smaller v w
      exact fun _ => ⟨node_ordered _ trivial,asymmetric (.head l),asymmetric (.head l)⟩
  | succ n ih =>
    have h := (along_reduces (ih (w+1)) s.root.height ((w+1)*s.delta) s.tail).before
      (raise s.root.height ((w+1)*s.delta) (numbers s.left))
    have inner := (h (moved_ordered v ok (w+1))).1
    have l := smaller v w
    exact fun _ => ⟨node_ordered _ inner,asymmetric (.head l),asymmetric (.head l)⟩

theorem reduces (v : s.usable a) {n : Nat} {extra : Bool} {t : Expression}
    (it : s.Iterates (s.source.last a) 0 n extra t) :
    Reduces (numbers (s.source.fill (.call s.stop .zero .zero))) (numbers (s.source.fill t)) := by
  have e : numbers t = copies s extra n 0 := by
    apply write_injective
    rw [numbers_write,copies_write]
    exact (Segment.expansion v (Segment.first v) it 0).2
  rw [numbers_insert,numbers_insert,e]
  change Reduces (.add s.root.rows (body s (leaf s.stop.rows)) .zero)
    (.add s.root.rows (body s (copies s extra n 0)) .zero)
  intro h
  have q := copies_reduce v h.1 extra n 0
  rw [show tip s 0 = s.stop.rows by simp [tip,Slot.rows]] at q
  exact (((insert_reduces q s.tail).before (numbers s.left)).node s.root.rows) h

end Nested

theorem expansion_reduces {m : Mode} {n : Nat} {t u : Expression} {cols : Code}
    (e : Expansion m n t u cols) : Reduces (numbers t) (numbers u) := by
  cases e with
  | zero => exact drop_last _
  | successor =>
    rw [numbers_append]
    have endEq (x : Sum) : x.concat .zero = x := by
      induction x with
      | zero => rfl
      | add i a r _ h => simp only [concat,h]
    have cut (x : Sum) : Reduces (x.concat (numbers (.call start .zero .zero))) x := by
      simpa only [endEq] using (drop_last (numbers (.call start .zero .zero))).before x
    exact cut _
  | parallel => exact put_reduces _ (parallel_reduces _ _ _ _)
  | nested _ _ _ _ _ _ _ _ _ v it => exact put_reduces _ (Nested.reduces v it)

theorem numbers_ordered {t : Expression} (h : Generated t) : Ordered (numbers t) := by
  induction h with
  | first m n =>
    have diag (n d : Nat) : Ordered (numbers (diagonal d n)) := by
      induction n generalizing d with
      | zero => exact node_ordered _ trivial
      | succ n ih => exact node_ordered _ (ih _)
    exact diag _ _
  | @step t prev m n ih =>
    obtain ⟨u,a,e,_⟩ := expand prev.read.1 m n
    rw [e.computes.1]
    exact (expansion_reduces e ih).1

theorem lead_names {t u : Expression} {a : Slot → Prop} (v : Slot.Scope a)
    (p : t.valid a) (q : u.valid a) (l : Less (calls t) (calls u)) : Less (numbers t) (numbers u) := by
  have s := write_strict.mpr l
  rw [calls_word,calls_word] at s
  apply write_strict.mp
  rw [numbers_write,numbers_write]
  rcases Expression.aligned v p q with lt|rfl|gt
  · simpa using lt.1 0 [] [] trivial trivial
  · exact (List.lt_irrefl _ s).elim
  · have g : u.write Slot.word 0 < t.write Slot.word 0 := by
      simpa using gt.2 0 [] [] trivial trivial
    exact (List.lt_irrefl _ (List.lt_trans s g)).elim

theorem named_order {t : Expression} {a : Slot → Prop} (v : Slot.Scope a)
    (p : t.valid a) (o : Ordered (numbers t)) : Ordered (calls t) := by
  induction t generalizing a with
  | zero => trivial
  | call s i r hi hr =>
    refine ⟨hi (.inside v p.1) p.2.1 o.1,hr v p.2.2 o.2.1,?_⟩
    cases r with
    | zero => exact not_below_zero _
    | call z j u =>
      intro lt
      have l : (Expression.call s i .zero).valid a := ⟨p.1,p.2.1,trivial⟩
      have b : (Expression.call z j .zero).valid a := ⟨p.2.2.1,p.2.2.2.1,trivial⟩
      exact o.2.2 (lead_names v l b lt)

theorem siblings_ordered {t : Expression} (h : Generated t) : Ordered (calls t) :=
  named_order .root h.read.1 (numbers_ordered h)

#print axioms siblings_ordered

end Projection.Binding.Parameters
