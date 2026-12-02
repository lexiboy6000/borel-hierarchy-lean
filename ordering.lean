

/-

And

Or

Iff

Neg

Exists

impl/forall

---------
---------

Eq

-/


structure my_partial_leq (X : Type) where
  leq : X → X → Prop
  reflexivity (x : X): leq x x
  antisymmetry (x y : X) : And (leq x y) (leq y x) → Eq x y
  transitivity (x y z : X) : And (leq x y) (leq y z) → (leq x z)

structure my_partial_le (X :Type) where
  le : X → X → Prop
  irreflexivity (x : X) : (le x x) → False
  transitivity (x y z : X) : And (le x y) (le y z) → (le x z)

/-
we want to show that given something of type my_partial_leq,
we build a thing of type my_partial_le & vise-versa
-/


#print And.rec


-- from leq to le
def le {X : Type} (inst : my_partial_leq X) : X → X → Prop :=
  fun (x: X) => fun (y : X) => And (inst.leq x y) ¬(Eq x y)



theorem and_impl_right {a b : Prop} (h : And a b) : b :=
  And.rec
    -- motive of type And a b → Prop
    (motive := fun (_ : And a b) => b)
    -- proof of given by fun (left : a) -> (right : b) -> (h : motive And a b)
    (fun (_ : a) => fun (right : b) => right)
    -- proof of And a b
    h

theorem and_impl_left {a b : Prop} (h : And a b) : a :=
  And.rec
    -- motive of type And a b → Prop
    (motive := fun (_ : And a b) => a)
    -- proof of motive given I build And a b from And.intro
    (fun (left : a) => fun (_ : b) => left)
    -- proof of And a b
    h




def partial_le_from_leq {X : Type} (inst: my_partial_leq X):
my_partial_le X :=
  my_partial_le.mk (le inst)

  ( -- goal:  ∀ (x : X), le inst x x → False
  fun (x : X) => fun (h : le inst x x) => by

  have ll (z : le inst x x): ¬(Eq x x) :=
    and_impl_right h
  have lll (h : ¬(Eq x x)) : False :=
  h (Eq.refl x)

  exact lll (ll h)

  )

  ( --goal: ∀ (x y z : X), le inst x y ∧ le inst y z → le inst x z

  fun (x : X) => fun (y : X) => fun (z : X) =>
  fun (h : le inst x y ∧ le inst y z) => by
  -- goal: le inst x z := And (inst.leq x z) ¬(Eq x z)

  -- goal 1: prove (inst.leq x z)

    have le_x_y : le inst x y := and_impl_left h
    have le_y_z : le inst y z := and_impl_right h

    have leq_x_y: inst.leq x y := and_impl_left le_x_y
    have leq_y_z : inst.leq y z := and_impl_left le_y_z

    have leq_x_z : inst.leq x z :=
      inst.transitivity x y z (And.intro leq_x_y leq_y_z)

  -- goal 2: ¬(Eq x z)
    have not_eq_x_z : ¬(Eq x z) := by
      intro h

      -- from le x y, Eq x z, get le z y
      have le_z_y : le inst z y :=
        -- motive : w to Eq x w to le inst w y
        -- when w is x, we have a proof of motive, its just le_x_y
        -- then give a proof of Eq x z -- just h
          -- we are returned a proof of le inst z y
        Eq.rec
          (motive := (fun (w :X) => fun (h : Eq x w) => le inst w y))
          (le_x_y)
          (h)

      -- from le z y and le y z get leq z y and leq y z ...
      have leq_z_y : inst.leq z y := and_impl_left le_z_y
      -- already have leq_y_z

      -- this then implies Eq y z by inst.antisymmetry
      have eq_y_z : Eq y z := inst.antisymmetry y z (And.intro leq_y_z leq_z_y)

      -- le_y_z gives us that Eq y z is false
      have not_eq_y_z : ¬ Eq y z := and_impl_right le_y_z

      --hence can build proof of false
      exact not_eq_y_z eq_y_z


  -- goal 3: build the And, putting it all together
    exact And.intro leq_x_z not_eq_x_z

  )


-- from le to leq
def leq {X : Type} (inst: my_partial_le X) : X → X → Prop :=
  fun (x: X) => fun (y : X) =>
  Or (inst.le x y) (Eq x y)

def partial_leq_from_le {X : Type} (inst: my_partial_le X) :
my_partial_leq X :=
  my_partial_leq.mk (leq inst)
  (
    -- proving intro x ==> leq inst x x := Or (inst.le x x) (Eq x x)
    -- lean implicitly understands the former input or Or as "(inst.le x x)"
    -- to be more explicit, (@Or.inr (inst.le x x) (Eq x x)) (Eq.refl x)
    -- i.e. the params of of inductive become implicits in the constructors
    fun (x : X) => Or.inr (Eq.refl x)

  )

  ( -- proving ∀ (x y : X), leq inst x y ∧ leq inst y x → x = y

  fun (x : X) => fun (y : X) =>

    fun (h : leq inst x y ∧ leq inst y x) =>

      And.rec
        (motive := fun (hh: And (leq inst x y) (leq inst y x)) => Eq x y)
        ( -- prove (l : leq inst x y) -> (r : leq inst y x) -> motive And.intro ...
          fun (l : leq inst x y) => fun (r : leq inst y x) =>

            Or.rec
              (motive := fun (ll : leq inst x y) => Eq x y)
              (fun (le_x_y : inst.le x y) =>

                -- given x < y, y ≤ x , prove x = y
                Or.rec
                  (motive := fun (rr : leq inst y x) => Eq x y)
                  (fun (le_y_x : inst.le y x) =>
                    -- x < y & y < x
                    have le_x_x : inst.le x x :=
                      inst.transitivity x y x (And.intro le_x_y le_y_x)

                    False.elim (inst.irreflexivity x le_x_x)

                  )
                  (fun (eq_y_x : Eq y x) =>
                    -- x < y & y = x
                    -- note we could do this via y = x implies x = y, and be done
                    -- or... we could rewrite x < y as x < x since x = y:
                    have le_x_x : inst.le x x :=
                      Eq.rec
                        (motive := fun (z : X) => fun (_ : Eq y z) => inst.le x z)
                        (le_x_y)
                        eq_y_x

                    False.elim (inst.irreflexivity x le_x_x)
                  )
                  r


              )
              (fun (eq_x_y : Eq x y) =>
                -- given x = y, y ≤ x , prove x = y

                Or.rec
                  (motive := fun (rr : leq inst y x) => Eq x y)
                  (fun (le_y_x : inst.le y x) =>

                  -- we could just return x = y, but i do the following to enphasize the contradiction...
                    -- x = y & y < x
                    --- so what we do is y < x , x = u -> y < u, use x = y to get y < y
                    have le_y_y : inst.le y y :=
                      Eq.rec
                        (motive := fun (z : X) => fun (_ : Eq x z) => inst.le y z)
                        (le_y_x)
                        (eq_x_y)

                    False.elim (inst.irreflexivity y le_y_y)
                  )
                  (fun (eq_y_x : Eq y x) =>
                    -- x = y & y = x

                    eq_x_y


                  )
                  r



              )
              l

        )
        h



  )
  (--∀ (x y z : X), leq inst x y ∧ leq inst y z → leq inst x z

    fun (x : X) => fun (y : X) => fun (z : X) =>
      fun (h : And (leq inst x y) (leq inst y z)) =>
        have leq_x_y : leq inst x y  := and_impl_left h
        have leq_y_z : leq inst y z := and_impl_right h

       sorry -- need to do the same or by cases
  )


/-
#print Or
#print False
#print False.rec

#print Or
#print Eq


inductive my_Or (a b : Prop) where
  | left : a → my_Or a b

#check my_Or.left
-/


/-
structure my_total (X : Type) where
  ppartial : my_partial X
  total (x y : X) : Or (ppartial.leq x y) (ppartial.leq y x)

-- want this but dont want to have to rewrite everything....
structure my_total (X : Type) where
  leq : X → X → Prop
  reflexivity (x : X): leq x x
  antisymmetry (x y : X) : And (leq x y) (leq y x) → Eq x x
  transitivity (x y z : X) : And (leq x y) (leq y z) → (leq x z)
  --new
  total (x y : X) : Or (leq x y) (leq y x)


--could do this but still not quite:

-- this wont quite work either
structure my_total {X : Type} (_partial : my_partial X) where
  total (x y : X) : Or (_partial.leq x y) (_partial.leq y x)


--THE ANSWER: YOU USE EXTENDS!!

  -/

structure my_total_leq (X : Type) extends my_partial_leq X where
  total (x y : X) : Or (leq x y) (leq y x)



-- i think the notion of a set now becomes useful ....




structure my_well_order (X : Type) extends my_total_leq X where
  -- given any f : X → Prop,
  -- ∃x_0 st ∀x f x → leq x_0 x & f x_0
  min (f: X → Prop) : ∃x_0, And (∀(x : X), (f x) → leq x_0 x) (f x_0)



/-
  #print Exists



inductive my_Eq {α : Type} (a : α) : α → Prop where
  | refl : my_Eq a a

#print my_Eq.refl
  -- motive : (x : α) → (proof : (my_Eq a) x) → Type/Prop
  -- case1 : (a : α) → (proof : (my_Eq a) a) → motive a refl
  --- give a instance of (my_Eq a) c
    --- returns motive c instance


inductive some_sets : Nat → Prop where
  | mapping_from_three : some_sets 0
  | next (n : Nat) : some_sets n → some_sets (n+2)



-- very good example i think (inductive must go to Type/Prop/Sort)
  inductive IsSeq {X : Type} (f : X → X) (x_0 : X) : Nat → X → Type where -- or → Prop
  | zero : IsSeq f x_0 0 x_0
  | next (n : Nat) (x : X) : IsSeq f x_0 n x → IsSeq f x_0 (n + 1) (f x)


#print IsSeq.zero
#print IsSeq.rec


-/
