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
-- Function which squares the input number along with message "square|"
def squareWriter : Nat → Writer Nat := fun n => ⟨n^2, "square|"⟩

def isMod5Even : Nat → Bool := fun n => if (n%5)%2 == 0 then true else false
-- Function which checks if input number mod 5 is even along with message "isMod5Even|"
def isMod5EvenWriter : Nat → Writer Bool :=
  fun n =>
    let b := if (n%5)%2 == 0 then true else false
    ⟨b, "isMod5Even|"⟩

-- You can compose the ordinary functions
#check isMod5Even ∘ square
#eval isMod5Even ∘ square <| 8

-- But you cannot do that for the writer functions; line below flags an error
-- #check isMod5EvenWriter ∘ squareWriter

-- That's where we use `fishWriter`
#check fishWriter squareWriter isMod5EvenWriter
#eval fishWriter squareWriter isMod5EvenWriter <| 8

end Writer
