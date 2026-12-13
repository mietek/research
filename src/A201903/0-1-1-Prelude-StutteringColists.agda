{-# OPTIONS --safe --guardedness #-}

---------------------------------------------------------------------------------------------------------------
--
-- Stuttering colists

module A201903.0-1-1-Prelude-StutteringColists where

open import A201903.0-1-Prelude
import Data.String as String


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


---------------------------------------------------------------------------------------------------------------
