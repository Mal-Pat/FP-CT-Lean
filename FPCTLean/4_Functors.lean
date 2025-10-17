#check Functor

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

def iden {A : Type} : A → A := fun a => a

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



section ListFunctor

inductive Lists (A : Type) where
  | nil : Lists A
  | cons (a : A) (L : Lists A) : Lists A
  deriving Repr

def fmapLists {A B : Type} : (A → B) → (Lists A → Lists B) :=
  fun f la =>
    match la with
    | Lists.nil => Lists.nil
    | Lists.cons a L => Lists.cons (f a) (fmapLists f L)

instance : Functors Lists where
  fmap := fmapLists

-- Let's also define these for the in-built list so that we can use [] to make lists
def fmapList {A B : Type} : (A → B) → (List A → List B) :=
  fun f la =>
    match la with
    | List.nil => List.nil
    | List.cons a L => List.cons (f a) (fmapList f L)

instance : Functors List where
  fmap := fmapList

end ListFunctor



section ReaderFunctor

#check (Nat → .) Type

def fmapReader {A B X : Type} : (A → B) → ((X → A) → (X → B)) :=
  fun fab fxa x => fab ∘ fxa <| x

end ReaderFunctor



section FunctorComp

def square : Nat → Nat := fun n => n^2

def l1 : Maybe <| List Nat := Maybe.some [1,2,3]
def l2 : Maybe <| List Nat := Maybe.some []
def l3 : Maybe <| List Nat := Maybe.none

#eval Functors.fmap (Functors.fmap square) l1
#eval (Functors.fmap ∘ Functors.fmap) square l1

#eval Functors.fmap (Functors.fmap square) l2
#eval (Functors.fmap ∘ Functors.fmap) square l2

#eval Functors.fmap (Functors.fmap square) l3
#eval (Functors.fmap ∘ Functors.fmap) square l3

end FunctorComp



section ConstFunctor

opaque A : Type
opaque B : Type

def Const (b : B) : A → B :=
  fun _ => b

def iden' : B → B := fun b => b

def fmapConst : (A → A) → (B → B) :=
  fun f =>
    fun b =>
      b

end ConstFunctor
