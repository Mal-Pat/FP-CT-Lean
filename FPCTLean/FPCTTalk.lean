set_option diagnostics true

section Composition

opaque X : Type
opaque Y : Type
opaque Z : Type

variable [Inhabited Y]
variable [Inhabited Z]

opaque f : X → Y

opaque g : Y → Z

-- Check the types
#check f
#check g
-- Arrow Composition
#check g ∘ f

end Composition



section Identity

variable [Inhabited Y]

-- Define identity
def iden {A : Type} : A → A := fun a => a

#check iden 2
#eval iden 2

-- Check composition with identity
#check iden ∘ f
#check f ∘ iden
#check f ∘ (@iden X)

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

section Monoid

-- Define the `Monoid` class
class Monoid (m : Type) where
  mempty : m
  mappend : m → m → m

-- Create an instance of `Monoid` class with `String` as `m`
instance : Monoid String where
  mempty := ""
  mappend := String.append

instance : Monoid Nat where
  mempty := 0
  mappend := Nat.add

-- Every monoid can be described as a single object category with a set of morphisms.

end Monoid



section MaybeFunctor

inductive Maybe (A : Type) : Type where
  | none : Maybe A
  | some (a : A) : Maybe A
  deriving Repr

def fmapMaybe {A B : Type} : (A → B) → Maybe A → Maybe B :=
  fun f ma =>
    match ma with
    | Maybe.none => Maybe.none
    | Maybe.some a => Maybe.some <| f a

#check fmapMaybe ∘ iden
#check (@fmapMaybe Nat Nat) (@iden Nat)
#check fmapMaybe (@iden Nat)

-- Proof that fmap preserves identity
theorem fmap_iden (A : Type) : fmapMaybe (@iden A) = (@iden <| Maybe A) := by
  ext x
  match x with
  | Maybe.none =>
      -- simp [iden, fmapMaybe]
      unfold fmapMaybe
      unfold iden
      simp
  | Maybe.some a =>
      simp [fmapMaybe, iden]

theorem fmap_iden' (A : Type) : fmapMaybe (@iden A) = (@iden <| Maybe A) := by
  ext x
  match x with
  | Maybe.none =>
      calc
        fmapMaybe iden Maybe.none = Maybe.none :=
          by simp [fmapMaybe]
        _ = iden Maybe.none :=
          by simp [iden]
  | Maybe.some a =>
      calc
        fmapMaybe iden (Maybe.some a) = Maybe.some (iden a) :=
          by simp [fmapMaybe]
        _ = Maybe.some a := by simp [iden]

#print fmap_iden'

#print fmap_iden

-- Proof that fmap preserves composition
theorem fmap_comp (A B C : Type) (f : A → B) (g : B → C) :
  fmapMaybe (g ∘ f) = (fmapMaybe g) ∘ (fmapMaybe f) := by
    ext x
    match x with
    | Maybe.none =>
        simp [fmapMaybe]
    | Maybe.some a =>
        simp [fmapMaybe]

#print fmap_comp

end MaybeFunctor



section Functors

class Functors (f : Type → Type) where
  fmap {A B : Type} : (A → B) → (f A → f B)

instance : Functors Maybe where
  fmap := fmapMaybe

end Functors



section Writer

structure Writer (A : Type) where
  a : A
  s : String

def fishWriter {A B C : Type} : (A → Writer B) → (B → Writer C) → (A → Writer C) :=
  fun m1 m2 x =>
    let ⟨y, s1⟩ := m1 x
    let ⟨z, s2⟩ := m2 y
    ⟨z, s1 ++ s2⟩

def square : Nat → Nat := fun n => n^2
-- Function which squares the input number along with message "square,"
def squareWriter : Nat → Writer Nat := fun n => ⟨n^2, "square,"⟩

def isMod5Even : Nat → Bool := fun n => if (n%5)%2 == 0 then true else false

-- Function which checks if input number mod 5 is even along with message "isMod5Even,"
def isMod5EvenWriter : Nat → Writer Bool :=
  fun n =>
    let b := if (n%5)%2 == 0 then true else false
    ⟨b, "isMod5Even,"⟩

-- You can compose the ordinary functions
#check isMod5Even ∘ square
#eval isMod5Even ∘ square <| 8

-- But you cannot do that for the writer functions; line below flags an error
-- #check isMod5EvenWriter ∘ squareWriter

-- That's where we use `fishWriter`
#check fishWriter squareWriter isMod5EvenWriter
#eval fishWriter squareWriter isMod5EvenWriter <| 8

end Writer

inductive Error (A : Type) : Type where
  | err (s : String) : Error A
  | fine (a : A) : Error A
  deriving Repr

section MonadIntro

def elem {A : Type} : List A → Nat → Maybe A :=
  fun l n => match l with
  | [] => Maybe.none
  | a :: l' => match n with
    | 0 => Maybe.some a
    | n => elem l' (n-1)

def get1357 {A : Type} : List A → Maybe (A × A × A × A) :=
  fun l =>
    match elem l 1 with
    | Maybe.none => Maybe.none
    | Maybe.some a1 =>
      match elem l 3 with
      | Maybe.none => Maybe.none
      | Maybe.some a3 =>
        match elem l 5 with
        | Maybe.none => Maybe.none
        | Maybe.some a5 =>
          match elem l 7 with
          | Maybe.none => Maybe.none
          | Maybe.some a7 =>
            Maybe.some (a1,a3,a5,a7)

def thenDo {A B : Type} : Maybe A → (A → Maybe B) → Maybe B :=
  fun opt f =>
    match opt with
    | Maybe.none => Maybe.none
    | Maybe.some a => f a

def get1357' {A : Type} : List A → Maybe (A × A × A × A) :=
  fun l =>
    thenDo (elem l 1) fun a1 =>
    thenDo (elem l 3) fun a3 =>
    thenDo (elem l 5) fun a5 =>
    thenDo (elem l 7) fun a7 =>
      Maybe.some (a1,a3,a5,a7)

#eval get1357 [1,2,3,4,5,6,7,8]

structure WithLog (logged : Type) (α : Type) where
  log : List logged
  val : α

def andThen {α β γ: Type} (result : WithLog α β) (next : β → WithLog α γ) : WithLog α γ :=
  let {log := thisOut, val := thisRes} := result
  let {log := nextOut, val := nextRes} := next thisRes
  {log := thisOut ++ nextOut, val := nextRes}

class Monads (m : Type → Type) where
  pures {α : Type} : α → m α
  binds {α β : Type} : m α → (α → m β) → m β

instance : Monads Maybe where
  pures x := Maybe.some x
  binds opt next :=
    match opt with
    | Maybe.none => Maybe.none
    | Maybe.some x => next x

instance : Monads Error where
  pures x := Error.fine x
  binds attempt next :=
    match attempt with
    | Error.err e => Error.err e
    | Error.fine x => next x

def get1357'' {A : Type} {m : Type → Type} [Monads m]
  (lookup : List A → Nat → m A) : List A → m (A × A × A × A) :=
  fun l =>
    Monads.binds (lookup l 1) fun a1 =>
    Monads.binds (lookup l 3) fun a3 =>
    Monads.binds (lookup l 5) fun a5 =>
    Monads.binds (lookup l 7) fun a7 =>
      Monads.pures (a1,a3,a5,a7)

#eval get1357'' elem [1,2,3,4,5,6,7,8,9]

end MonadIntro
