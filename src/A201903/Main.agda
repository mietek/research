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
open import Codata.Musical.Notation using (♯_ ; ♭)
import IO.Primitive.Core as Prim
open import IO using (IO ; _>>_) renaming (pure to return ; bind to _>>=_)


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

sequence : ∀ {a} {A : Set a} → Cocolist (IO A) → IO (Cocolist A)
sequence []       = return []
sequence (-∷ as)  = do xs ← ♯ sequence (as .force)
                       ♯ return xs
sequence (a ∷ as) = do x ← ♯ a
                       ♯ (do xs ← ♯ sequence (as .force)
                             ♯ return (x ∷ λ where .force → xs))

sequence′ : ∀ {a} {A : Set a} → Cocolist (IO A) → IO (Lift a ⊤)
sequence′ []       = return _
sequence′ (-∷ as)  = do _ ← ♯ sequence′ (as .force)
                        ♯ return _
sequence′ (a ∷ as) = do _ ← ♯ a
                        ♯ (do _ ← ♯ sequence′ (as .force)
                              ♯ return _)

mapM : ∀ {a b} {A : Set a} {B : Set b} → (A → IO B) → Cocolist A → IO (Cocolist B)
mapM f = sequence ∘ map f

mapM′ : ∀ {a b} {A : Set a} {B : Set b} → (A → IO B) → Cocolist A → IO (Lift b ⊤)
mapM′ f = sequence′ ∘ map f


---------------------------------------------------------------------------------------------------------------
--
-- I/O handling

disableBuffering : IO (Lift 0ᴸ ⊤)
disableBuffering = do IO.hSetBuffering IO.stdout IO.noBuffering
                      IO.hSetBuffering IO.stderr IO.noBuffering
                      IO.hFlush IO.stdout
                      IO.hFlush IO.stderr

main : Prim.IO (Lift 0ᴸ ⊤)
main = IO.run do _ ← ♯ disableBuffering
                 ♯ do _ ← ♯ IO.putStr "> "
                      ♯ do s ← ♯ IO.getContents
                           let ss = cocorun (RESL.loop []) (fromCostring s)
                           ♯ mapM′ (IO.putStr ∘ RESL.showAction) ss


---------------------------------------------------------------------------------------------------------------
