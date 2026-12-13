{-# OPTIONS --guardedness --sized-types #-}

---------------------------------------------------------------------------------------------------------------
--
-- Equivalence of SS-CBN and BS-CBN
--
--        SS-CBN      ⎫     SS-CBN
--  5.1.1 ↓   ↑ 5.1.2 ⎬ 5.1.3 ↕
--        BS-CBN      ⎭     BS-CBN

module A201903.5-1-Equivalence-CBN where

open import A201903.1-2-Syntax-Predicates
import A201903.2-1-Semantics-BigStep as BS
import A201903.2-2-Semantics-SmallStep as SS
import A201903.3-1-Properties-BigStep-CBN as BS-CBN
import A201903.4-1-Properties-SmallStep-CBN as SS-CBN


---------------------------------------------------------------------------------------------------------------
--
-- Lemma 5.1.1.  SS-CBN to WHNF implies BS-CBN

module Lem-5-1-1 where
  open SS-CBN
  open BS-CBN

  bs←ss|bs : ∀ {n} {e : Tm n} {e′ e″} → e ⇒ e′ → e′ ⟱ e″ → e ⟱ e″
  bs←ss|bs applam    r′             = applam lam r′
  bs←ss|bs (app₁ r₁) (applam r₁′ r) = applam (bs←ss|bs r₁ r₁′) r
  bs←ss|bs (app₁ r₁) (app r₁′ p₁′)  = app (bs←ss|bs r₁ r₁′) p₁′

  bs←ss : ∀ {n} {e : Tm n} {e′} → e ⇒* e′ → WHNF e′ → e ⟱ e′
  bs←ss ε        p′ = refl-⟱ p′
  bs←ss (r ◅ rs) p′ = bs←ss|bs r (bs←ss rs p′)


---------------------------------------------------------------------------------------------------------------
--
-- Lemma 5.1.2.  BS-CBN implies SS-CBN

module Lem-5-1-2 where
  open SS-CBN
  open BS-CBN

  applam* : ∀ {n s} {e₁ : Tm (suc n)} {e₂ : Tm n} → app (lam s e₁) e₂ ⇒* e₁ [ e₂ ]
  applam* = applam ◅ ε

  app₁* : ∀ {n} {e₁ e₂ : Tm n} {e₁′} → e₁ ⇒* e₁′ → app e₁ e₂ ⇒* app e₁′ e₂
  app₁* = map* app₁

  bs-applam : ∀ {n s} {e₁ e₂ : Tm n} {e₁′ e′} → e₁ ⇒* lam s e₁′ → e₁′ [ e₂ ] ⇒* e′ → app e₁ e₂ ⇒* e′
  bs-applam rs₁ rs = app₁* rs₁ ◅◅ applam* ◅◅ rs

  bs-app : ∀ {n} {e₁ e₂ : Tm n} {e₁′} → e₁ ⇒* e₁′ → app e₁ e₂ ⇒* app e₁′ e₂
  bs-app = app₁*

  ss←bs : ∀ {n} {e : Tm n} {e′} → e ⟱ e′ → e ⇒* e′
  ss←bs (applam r₁ r) = bs-applam (ss←bs r₁) (ss←bs r)
  ss←bs var           = ε
  ss←bs lam           = ε
  ss←bs (app r₁ p₁′)  = bs-app (ss←bs r₁)


---------------------------------------------------------------------------------------------------------------
--
-- Theorem 5.1.3.  SS-CBN to WHNF and BS-CBN coincide

module Thm-5-1-3 where
  ss↔bs : ∀ {n} {e : Tm n} {e′} → (e SS.CBN.⇒* e′ × WHNF e′) ↔ e BS.CBN.⟱ e′
  ss↔bs = uncurry Lem-5-1-1.bs←ss , λ r → Lem-5-1-2.ss←bs r , BS-CBN.whnf-⟱ r


---------------------------------------------------------------------------------------------------------------
