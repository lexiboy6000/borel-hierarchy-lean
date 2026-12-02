import Mathlib.MeasureTheory.Measure.MeasureSpace


#print Set
#print MeasurableSpace
#print MeasurableSet


--stfu::
set_option linter.tacticAnalysis.introMerge false
/-

structure Foo where
  bar: ℕ → ℕ

f : Foo

then, these are the same! --

Foo.bar f
f.bar

-/


/-

measurable space gives a class,
an instance of measurable space is then
a structure containing....
  (1) a set-rule given by instance.MeasurableSet' (of type Set α → Prop)
  (2) proof empty satisfies set-rule
  (3) proof if s satisfies, then compliment of s does
  (4) proof if countable s_α satisfy, then union of s_α does


MeasurableSet is a test as to wether an s satisfies the set-rule of an
instance of MeasurableSpace:

MeasurableSet (α : Type) (instance : MeasurableSpace α) (s : Set α) := instance.MeasurableSet' s

so, a proof of -- MeasurableSet α instance s --  ...
is a proof that s is in the sigma algebra instance

-/

#print Set

-- does sigma algebra m contain all the open sets?
def open_containing: MeasurableSpace ℝ → Prop :=

 fun (m : MeasurableSpace ℝ) => (∀(s : Set ℝ), IsOpen s → m.MeasurableSet' s)


-- is a set contained in all the sigma algebras that contain all the open sets?
def borel: (Set ℝ) → Prop :=

  fun (s : Set ℝ) => ∀(m : MeasurableSpace ℝ), open_containing m → m.MeasurableSet' s


theorem open_sets_are_borel : ∀(s: Set ℝ), IsOpen s → borel s := by
  intro s
  intro h_s_is_open
  intro m
  intro h_m_is_open_containing
  exact h_m_is_open_containing s h_s_is_open

-- MeasurableSpace.mk.{u_6} {α : Type u_6} (MeasurableSet' : Set α → Prop) (measurableSet_empty : MeasurableSet' ∅)
--    (measurableSet_compl : ∀ (s : Set α), MeasurableSet' s → MeasurableSet' sᶜ)
--    (measurableSet_iUnion : ∀ (f : ℕ → Set α), (∀ (i : ℕ), MeasurableSet' (f i)) → MeasurableSet' (⋃ i, f i)) :
 --   MeasurableSpace α

 theorem empty_borel: borel ∅ :=
  fun (m : MeasurableSpace ℝ) => fun (_ : open_containing m) => m.measurableSet_empty



 theorem compl_borel: ∀ s, borel s → borel sᶜ :=
  fun (s : Set ℝ) =>
    fun (h : borel s) =>
     fun (m : MeasurableSpace ℝ) =>
      fun (hm : open_containing m) =>
        m.measurableSet_compl s (h m hm)

  -- basically we have proof of a → b from m.measurableSet_compl
  -- a → b ---> P a → P b, which is exactly the theorem. <-- dont think this idea works

 --theorem union_borel (f: ℕ → Set ℝ) (h: ∀(n : ℕ), borel (f n)) : borel (⋃ (n: ℕ), f n) :=
 -- fun (m : MeasurableSpace ℝ) =>
 --   fun (h_m_is_open_containing : open_containing m) =>
---    m.measurableSet_iUnion f (fun n => h n m h_m_is_open_containing)

theorem union_borel (f: ℕ → Set ℝ) (h : ∀(n: ℕ), borel (f n)) : borel (⋃ (n: ℕ), f n) := by

  --is the same as have mini: (measurableSpace ℝ) → (∀m : ___, ...)
  have mini (m : MeasurableSpace ℝ)
            (m_is_open_containing : open_containing m):
            ∀(n : ℕ), m.MeasurableSet' (f n) :=
              fun n => h n m m_is_open_containing

  have mini2 (m : MeasurableSpace ℝ)
             (h_m :  ∀(n : ℕ), m.MeasurableSet' (f n) ):
            m.MeasurableSet' (⋃ (n: ℕ), f n) := m.measurableSet_iUnion f h_m

  intro (m : MeasurableSpace ℝ)
  intro (m_is_open_containing: open_containing m)
  exact mini2 m (mini m m_is_open_containing)





def borel_measure: MeasurableSpace ℝ :=
 @MeasurableSpace.mk (ℝ)
 (borel) (empty_borel) (compl_borel) (union_borel)


 -- the interesting thing we notice is that we never had to first prove there exists an (m : MeasurableSpace ℝ), open_containing m
 -- we immediately get this is true by wittness of the borel sets!
 -- this was not initially clear to me when thinking intuitively because I never intuitively consider the "empty intersection"

 theorem exists_open_containing : ∃(m : MeasurableSpace ℝ), open_containing m :=
  Exists.intro borel_measure  open_sets_are_borel







----------------------


-- can practise proving by contradiction
theorem backward (α : Type) (P : α → Prop) : ( ∃m, ¬ (P m)  )  → ¬ ( ∀m, (P m) ) := by
  intro exists_m
  intro h
  let m0 := Classical.choose exists_m
  have h_P_m0 : P m0 := h m0
  have neg_h_P_m0 : ¬ (P m0) := Classical.choose_spec (exists_m)
  exact neg_h_P_m0 h_P_m0


axiom p_not_p (P : Prop) : Or P ¬P


theorem classic (P : Prop) : ( (¬P) → False) → P :=

  fun not_p_false =>
    Or.rec
      (motive := fun _=> P) -- damn compiler doesnt like unused so write "_" to remove warning
      (fun (h : P) => h)
      (fun (hh : ¬P) =>
        False.elim (not_p_false hh))
      (p_not_p P)


theorem forward (α : Type) (P : α → Prop) :
¬ ( Exists (fun m => ¬(P m)) ) → ∀m, P m := by
   intro h -- : ∃m, ¬P m → False
   intro m
   -- now we are trying to prove P m
   have lemma1 : ¬ (P m) → False := by
    intro hh -- : ¬ (P m)
    have l2 : ∃m, ¬(P m) := by
      exact Exists.intro m hh
    exact h l2
   exact classic (P m) lemma1





#print Or.rec


--theorem contrapos (P Q : Prop) (h : P → Q) : ¬ Q → ¬ P := by sorry
--theorem exists_forall (α : Type) (m : α) (P : α → Prop) :
--¬ ( ∀m, (P m) )  ↔ ( ∃m, ¬ (P m)  ) :=  sorry


-- def borel_contains_open_sets:

-- v1 : proof by contradiction then follows


-- v2 : proof by direct from making measure space 2^ℝ



/-
#check Classical.em

#check And
#print And

inductive my_And (P Q : Prop) : Prop where
 | intro : P → Q → my_And P Q


#print my_And
#print my_And.rec


#print Nat.rec

#check Exists

#check Or.elim

#check Classical.em

#check False

#check True

#print Iff

#print And

#print Iff


theorem backward (α : Type) (P : α → Prop) : ( ∃m, ¬ (P m)  )  → ¬ ( ∀m, (P m) ) := by
  intro exists_m
  intro h
  let m0 := Classical.choose exists_m
  have h_P_m0 : P m0 := h m0
  have neg_h_P_m0 : ¬ (P m0) := Classical.choose_spec (exists_m)
  exact neg_h_P_m0 h_P_m0


theorem exists_forall (α : Type) (m : α) (P : α → Prop) :
¬ ( ∀m, (P m) )  ↔ ( ∃m, ¬ (P m)  ) := by

have backward : ( ∃m, ¬ (P m)  )  → ¬ ( ∀m, (P m) ) := by
  intro exists_m
  intro m
  intro h
  exact Classical.choose_spec (exists_m) h


Iff.intro
  -- proof of ( ∀m, ¬ (P m) ) → ( ∃m, P m )

  -- proof of ( ∃m, P m ) → ( ∀m, ¬ (P m) )


-- ¬ (∃ m, ¬ (P m)) → ∀m, P m



--theorem lemma1 (α : Type) (P : α → Prop) : ¬ (∃ m, ¬ (P m)) → ∀m, P m :=


#print Exists








theorem classic (P : Prop) : ( (¬P) → False) → P := sorry

theorem forward (α : Type) (P : α → Prop) :
¬ ( Exists (fun m => ¬(P m)) ) → ∀m, P m := by
   intro h -- : ∃m, ¬P m → False
   intro m
   -- now we are trying to prove P m
   have lemma1 : ¬ (P m) → False := by
    intro hh -- : ¬ (P m)
    have l2 : ∃m, ¬(P m) := by
      exact Exists.intro m hh
    exact h l2
   exact classic (P m) lemma1





#print Exists




#print And
#check And.rec

#print Eq.rec


inductive MyEven : Nat → Prop where
  | zero : MyEven 0
  | succ : (n : Nat) → MyEven n → MyEven (n + 2)

#print MyEven.rec



inductive my_thing : Nat → Type where
  | first : my_thing 0

    -- need (n : Nat) cuz the next type is dependent on n
  | next : (n : Nat) → my_thing n → my_thing (n+1)


#print my_thing.rec


#print Or.rec


/-
inductive myEq {α : Type} (a : α) : α → Prop where
  | rfl : (myEq a) a

#print myEq.rec

theorem transi {α : Type} (a b : α) (P : α → Prop): myEq a b → myEq (P a) (P b) := by

  intro h
  exact myEq.rec (motive := fun (x : α) => fun (h : (myEq a) x) => myEq (P a) (P x) ) ( @myEq.rfl Prop (P a) ) h
-/


-- example

#print Iff

inductive myIff (A B : Prop) : Prop where
  | make_iff : (A → B) → (B → A) → myIff A B


inductive myEq {α : Type} (a : α) : α → Prop where
  | rfl : (myEq a) a

#print myEq.rec

theorem eq_iff (a b : Prop) : myEq a b → myIff a b := by
  intro h -- proves myEq a b
  have lemm (p: Prop) : myIff p p :=
    myIff.make_iff (fun (z:p) => z) (fun (z:p) => z)
  exact myEq.rec
    -- motive : Prop(x) -> myEq a x -> Type(Prop)
    (motive := fun (x: Prop) => fun (h : myEq a x) => myIff a x)
    (lemm a)
    (h)


#print And

#print MeasurableSpace
structure ordered_thing where
  make_ordered_thing ::
  X : Type
  leq : X → X  → Prop
  symm (x y : X) :  ( And (leq x y) (leq y x) )  → Eq x y
  trans (x y z: X) : leq x y → leq y z → leq x z

inductive inductive_ordered where
  | make_ordered : (X : Type) →
                  (leq : X → X  → Prop) →
                  (symm : (x : X) → (y : X) →  ( And (leq x y) (leq y x) )  → Eq x y) →
                  (trans : (x : X) → (y : X) → (z : X) →  leq x y → leq y z → leq x z ) →
                  inductive_ordered

#print inductive_ordered.rec


-/
