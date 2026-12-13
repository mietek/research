{-# OPTIONS --guardedness --sized-types #-}

---------------------------------------------------------------------------------------------------------------
--
-- Stuttering colists

module A201903.0-1-1-Prelude-StutteringColists where

open import A201903.0-1-Prelude
import Codata.Musical.Colist as Colist
import Data.String as String
open import IO using (IO) renaming (pure to return ; bind to _>>=_)


---------------------------------------------------------------------------------------------------------------

fromMusical : ∀ {a} {A : Set a} → Colist.Colist A → Colist A
fromMusical Colist.[]       = []
fromMusical (x Colist.∷ xs) = x ∷ λ where .force → fromMusical (♭ xs)


---------------------------------------------------------------------------------------------------------------

mutual
  infixr 5 _∷_
  data Cocolist {a} (A : Set a) : Set a where
    []  : Cocolist A
    -∷_ : ∞Cocolist A → Cocolist A
    _∷_ : A → ∞Cocolist A → Cocolist A

  record ∞Cocolist {a} (A : Set a) : Set a where
    coinductive
    field
      force : Cocolist A

open ∞Cocolist public

fromColist : ∀ {a} {A : Set a} → Colist A → Cocolist A
fromColist []       = []
fromColist (x ∷ xs) = x ∷ λ where .force → fromColist (xs .force)

fromCostring : Costring → Cocolist Char
fromCostring = fromColist ∘ fromMusical

fromList : ∀ {a} {A : Set a} → List A → Cocolist A
fromList []       = []
fromList (x ∷ xs) = x ∷ λ where .force → fromList xs

fromString : String → Cocolist Char
fromString = fromList ∘ String.toList

toList : ∀ {a} {A : Set a} → Nat → Cocolist A → List A
toList zero    xs       = []
toList (suc n) []       = []
toList (suc n) (-∷ xs)  = toList n (xs .force)
toList (suc n) (x ∷ xs) = x ∷ toList n (xs .force)

map : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) → Cocolist A → Cocolist B
map f []       = []
map f (-∷ xs)  = -∷ λ where .force → map f (xs .force)
map f (x ∷ xs) = f x ∷ λ where .force → map f (xs .force)

sequence : ∀ {a} {A : Set a} → Cocolist (IO A) → IO (Cocolist A)
sequence []       = return []
sequence (-∷ as)  = do xs ← ♯ sequence (as .force)
                       ♯ return xs
sequence (a ∷ as) = do x ← ♯ a
                       ♯ (do xs ← ♯ sequence (as .force)
                             ♯ return (x ∷ λ where .force → xs))

sequence′ : ∀ {a} {A : Set a} → Cocolist (IO A) → IO (Lift a ⊤)
sequence′ []       = return _
sequence′ (-∷ as)  = do _ ← ♯ sequence (as .force)
                        ♯ return _
sequence′ (a ∷ as) = do _ ← ♯ a
                        ♯ (do _ ← ♯ sequence′ (as .force)
                              ♯ return _)

mapM : ∀ {a b} {A : Set a} {B : Set b} → (A → IO B) → Cocolist A → IO (Cocolist B)
mapM f = sequence ∘ map f

mapM′ : ∀ {a b} {A : Set a} {B : Set b} → (A → IO B) → Cocolist A → IO (Lift b ⊤)
mapM′ f = sequence′ ∘ map f


---------------------------------------------------------------------------------------------------------------
