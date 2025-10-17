section Products

-- The product structure with two terms of types `A` and `B`
structure Product (A B : Type) where
  a : A
  b : B
  deriving Repr

-- The functions from a term of product type to one of its constituent terms
def fst {A B : Type} : Product A B → A := fun ⟨a, _⟩ => a
def snd {A B : Type} : Product A B → B := fun ⟨_, b⟩ => b

/-
  Any type which has two projections could be considered a "product",
  so we have to make the definition more specific.
-/

-- Example 1:
-- `Nat` can be considered a "product" of `Nat` and `String`
-- The projections could be:
def p1 : Nat → Nat := fun n => n
def q1 : Nat → String := fun _ => "product"

-- Example 2:
-- `Nat × Nat × String` can be considered a "product" of `Nat` and `String`
-- The projections could be:
def p2 : Nat × Nat × String → Nat := fun ⟨n, _, _⟩ => n
def q2 : Nat × Nat × String → String := fun ⟨_, _, s⟩ => s

/-
  Define a product of objects `A` and `B` to be the object `C`,
  equipped with two projections, `fst` and `snd`,
  such that for any other object `D` equipped with two projections, `p` and `q`,
  there is a unique morphism `m` from `D` to `C` that factorizes those projections.
-/

def prodFactorizer {A B C : Type} : (C → A) → (C → B) → (C → Product A B) :=
  fun p q c => ⟨p c, q c⟩

-- For Example 1, the unique morphism `m` is `prodFactorizer p1 q1`
#eval p1 3
#eval q1 3

#check prodFactorizer p1 q1 3
#eval prodFactorizer p1 q1 3

/-
  The reverse is not possile,
  as `snd` cannot be reconstructured from `q1`,
  as there are pairs whose second component is some string other than "product"
-/

-- For Example 2, the unique morphism m is `prodFactorizer p2 q2`
#eval p2 (3, 7, "yes")
#eval q2 (3, 7, "yes")

#check prodFactorizer p2 q2 (3, 7, "yes")
#eval prodFactorizer p2 q2 (3, 7, "yes")

/-
  The reverse is possile, but it is not unique
  as `snd` can be reconstructured from `q2` in infinitely many ways.
  For some `snd = q2 ∘ m'`, `m'` could put anything in the second component.
  Hence, infinite `m'` exist and it is not unique.
-/

-- The Category of Sets is a monoidal category w.r.t products with unit and cartesian product.

end Products



section Coproducts

-- The product structure with either a term of type `A` or type `B`
inductive Coproduct (A B : Type) where
  | inl (a : A) : Coproduct A B
  | inr (b : B) : Coproduct A B
  deriving Repr

/-
  Define a coproduct of objects `A` and `B` to be the object `C`,
  equipped with two injections, `inl` and `inr`,
  such that for any other object `D` equipped with two injections, `p` and `q`,
  there is a unique morphism `m` from `C` to `D` that factorizes those injections.
-/

def coprodFactorizer {A B C : Type} : (A → C) → (B → C) → Coproduct A B → C :=
  fun p q e =>
    match e with
    | Coproduct.inl a => p a
    | Coproduct.inr b => q b

-- The Category of Sets is a monoidal category w.r.t coproducts with initial object and disjoint sum.

end Coproducts



section Algebra

/-
  Consider the analogy:
  - Product is Multiplication
  - Coproduct is Addition
  Then the Distributive Property holds both ways.
-/

def prodToCoprod {A B C : Type} :
  Product A (Coproduct B C) → Coproduct (Product A B) (Product A C) :=
    fun ⟨a, e⟩ =>
      match e with
      | Coproduct.inl b => Coproduct.inl ⟨a, b⟩
      | Coproduct.inr c => Coproduct.inr ⟨a, c⟩

#check prodToCoprod ⟨2, @Coproduct.inl Bool String true⟩
#eval prodToCoprod ⟨2, @Coproduct.inl Bool String true⟩

def coprodToProd {A B C : Type} :
  Coproduct (Product A B) (Product A C) → Product A (Coproduct B C) :=
    fun e =>
      match e with
      | Coproduct.inl ⟨a, b⟩ => ⟨a, Coproduct.inl b⟩
      | Coproduct.inr ⟨a, c⟩ => ⟨a, Coproduct.inr c⟩

#check coprodToProd <| @Coproduct.inl (Product Nat Bool) (Product Nat String) ⟨2, true⟩
#eval coprodToProd <| @Coproduct.inl (Product Nat Bool) (Product Nat String) ⟨2, true⟩

end Algebra
