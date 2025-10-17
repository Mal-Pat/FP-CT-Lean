--universe u v w

set_option diagnostics true

section Composition

opaque A : Type
opaque B : Type
opaque C : Type

variable [Inhabited B]
variable [Inhabited C]

opaque f : A → B

opaque g : B → C

-- Check the types
#check f
#check g
-- Arrow Composition
#check g ∘ f

end Composition



section Identity

variable [Inhabited B]

-- Define identity
def iden {A : Type} : A → A := fun a => a

#check iden 2
#eval iden 2

-- Check composition with identity
#check iden ∘ f
#check f ∘ iden
#check f ∘ (@iden A)

end Identity



section Types

-- `Empty` type is uninhabited.
-- A function from Empty can never be called as `Empty` type is empty.
def Absurd {A : Type} : Empty → A := Empty.elim

/-
  In the category of sets and functions,
  the empty set is the initial object,
  as it has one and only one morphism going to any object in the category,
  which is given by `Absurd`.
  The initial object is unique up to unique isomorphism.
-/

#check Absurd
#check @Absurd Nat

-- A function from `Unit` can always be called with `()`
-- Such a function is always one-to-one
-- What if A is `Empty`? That doesn't exist.
opaque Const {A : Type} [Inhabited A] : Unit → A

#check Const
#check @Const Nat

-- Let's define a specific function from `Unit` to `Nat`
def Const_7 : Unit → Nat := fun () => 7

#check Const_7
#eval Const_7 ()

-- A function to `Unit` always results in `()`
-- Such a function is always onto
-- What if A is `Empty`? Cannot be called.
def toUnit {A : Type} : A → Unit := fun _ => ()

#check toUnit
#check @toUnit Nat
#eval toUnit 2

/-
  In the category of sets and functions,
  the singleton set is the terminal object,
  as it has one and only one morphism coming to it from any object in the category,
  which is given by `toUnit`.
  The terminal object is unique up to unique isomorphism.
-/

def Absurd' : Empty → Unit := Empty.elim

end Types
