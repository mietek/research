{-# OPTIONS --guardedness #-}

---------------------------------------------------------------------------------------------------------------

module A201903.Main where

open import A201903.0-1-Prelude
open import A201903.0-1-1-Prelude-StutteringColists
  using (Cocolist ; [] ; -∷_ ; _∷_ ; force ; fromColist ; map)
open import A201903.0-1-2-Prelude-MealyLikeMachines using (cocorun)
open import A201903.Interpreter
import Codata.Musical.Colist as Colist
open import Codata.Musical.Costring using (Costring)
open import Codata.Musical.Notation using (∞ ; ♯_ ; ♭)
open import IO using (IO ; bind ; seq ; _>>=_ ; _>>_) renaming (pure to return)


---------------------------------------------------------------------------------------------------------------
--
-- Conversion from musical colists

fromMusical : ∀ {a} {A : Set a} → Colist.Colist A → Colist A
fromMusical Colist.[]       = []
fromMusical (x Colist.∷ xs) = x ∷ λ where .force → fromMusical (♭ xs)


---------------------------------------------------------------------------------------------------------------
--
-- I/O for stuttering colists

fromCostring : Costring → Cocolist Char
fromCostring = fromColist ∘ fromMusical

-- In Agda 2.9.0, the stutter clauses fail guardedness checking if we η-expand `later` or omit `INLINE`.
later : ∀ {a} {A : Set a} → ∞ (IO A) → IO A
later = seq (♯ return tt)
{-# INLINE later #-}

sequence : ∀ {a} {A : Set a} → Cocolist (IO A) → IO (Cocolist A)
sequence []       = return []
sequence (-∷ as)  = later (♯ sequence (as .force))
sequence (a ∷ as) = bind (♯ a)                    λ x  → ♯
                    bind (♯ sequence (as .force)) λ xs → ♯
                    return (x ∷ λ where .force → xs)

sequence′ : ∀ {a} {A : Set a} → Cocolist (IO A) → IO ⊤
sequence′ []       = return tt
sequence′ (-∷ as)  = later     (♯ sequence′ (as .force))
sequence′ (a ∷ as) = seq (♯ a) (♯ sequence′ (as .force))

mapM : ∀ {a b} {A : Set a} {B : Set b} → (A → IO B) → Cocolist A → IO (Cocolist B)
mapM f = sequence ∘ map f

mapM′ : ∀ {a b} {A : Set a} {B : Set b} → (A → IO B) → Cocolist A → IO ⊤
mapM′ f = sequence′ ∘ map f


---------------------------------------------------------------------------------------------------------------
--
-- I/O handling

main : IO.Main
main = IO.run do disableBuffering
                 IO.putStr "> "
                 s ← IO.getContents
                 let ss = cocorun (RESL.loop []) (fromCostring s)
                 mapM′ (IO.putStr ∘ RESL.showAction) ss
  where
    disableBuffering : IO ⊤
    disableBuffering = do IO.hSetBuffering IO.stdout IO.noBuffering
                          IO.hSetBuffering IO.stderr IO.noBuffering
                          IO.hFlush IO.stdout
                          IO.hFlush IO.stderr


---------------------------------------------------------------------------------------------------------------
