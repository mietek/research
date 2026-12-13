{-# OPTIONS --guardedness --sized-types #-}

---------------------------------------------------------------------------------------------------------------
--
-- Equivalence of SS-HS and BS-HS
--
--        SS-HS       ⎫     SS-HS
--  5.6.1 ↓   ↑ 5.6.2 ⎬ 5.6.3 ↕
--        BS-HS       ⎭     BS-HS

module A201903.5-6-Equivalence-HS where

open import A201903.1-2-Syntax-Predicates
import A201903.2-1-Semantics-BigStep as BS
import A201903.2-2-Semantics-SmallStep as SS
import A201903.3-6-Properties-BigStep-HS as BS-HS
import A201903.4-6-Properties-SmallStep-HS as SS-HS


---------------------------------------------------------------------------------------------------------------
--
-- Lemma 5.6.1.  SS-HS to HNF implies BS-HS

module Lem-5-6-1 where
  open SS-HS
  open BS-HS

  bs←ss|bs : ∀ {n} {e : Tm n} {e′ e″} → e ⇒ e′ → e′ ⟱ e″ → e ⟱ e″
  bs←ss|bs (applam p₁) r′             = applam (refl-⟱ (lam p₁)) r′
  bs←ss|bs (lam r)     (lam r′)       = lam (bs←ss|bs r r′)
  bs←ss|bs (app₁ r₁)   (applam r₁′ r) = applam (bs←ss|bs r₁ r₁′) r
  bs←ss|bs (app₁ r₁)   (app r₁′ p₁′)  = app (bs←ss|bs r₁ r₁′) p₁′

  bs←ss : ∀ {n} {e : Tm n} {e′} → e ⇒* e′ → HNF e′ → e ⟱ e′
  bs←ss ε        p′ = refl-⟱ p′
  bs←ss (r ◅ rs) p′ = bs←ss|bs r (bs←ss rs p′)


---------------------------------------------------------------------------------------------------------------
--
-- Lemma 5.6.2.  BS-HS implies SS-HS

module Lem-5-6-2 where
  open SS-HS
  open BS-HS

  applam* : ∀ {n s} {e₁ : Tm (suc n)} {e₂ : Tm n} → HNF e₁ → app (lam s e₁) e₂ ⇒* e₁ [ e₂ ]
  applam* p₁ = applam p₁ ◅ ε

  lam* : ∀ {n s} {e : Tm (suc n)} {e′} → e ⇒* e′ → lam s e ⇒* lam s e′
  lam* = map* lam

  app₁* : ∀ {n} {e₁ e₂ : Tm n} {e₁′} → e₁ ⇒* e₁′ → app e₁ e₂ ⇒* app e₁′ e₂
  app₁* = map* app₁

  bs-applam : ∀ {n s} {e₁ e₂ : Tm n} {e₁′ e′} →
              e₁ ⇒* lam s e₁′ → HNF (lam s e₁′) → e₁′ [ e₂ ] ⇒* e′ →
              app e₁ e₂ ⇒* e′
  bs-applam rs₁ (lam p₁′) rs = app₁* rs₁ ◅◅ applam* p₁′ ◅◅ rs
  bs-applam rs₁ (hnf ())  rs

  bs-lam : ∀ {n s} {e : Tm (suc n)} {e′} → e ⇒* e′ → lam s e ⇒* lam s e′
  bs-lam = lam*

  bs-app : ∀ {n} {e₁ e₂ : Tm n} {e₁′} → e₁ ⇒* e₁′ → app e₁ e₂ ⇒* app e₁′ e₂
  bs-app = app₁*

  ss←bs : ∀ {n} {e : Tm n} {e′} → e ⟱ e′ → e ⇒* e′
  ss←bs (applam r₁ r) = bs-applam (ss←bs r₁) (hnf-⟱ r₁) (ss←bs r)
  ss←bs var           = ε
  ss←bs (lam r)       = bs-lam (ss←bs r)
  ss←bs (app r₁ p₁′)  = bs-app (ss←bs r₁)


---------------------------------------------------------------------------------------------------------------
--
-- Theorem 5.6.3.  SS-HS to HNF and BS-HS coincide

module Thm-5-6-3 where
  ss↔bs : ∀ {n} {e : Tm n} {e′} → (e SS.HS.⇒* e′ × HNF e′) ↔ e BS.HS.⟱ e′
  ss↔bs = uncurry Lem-5-6-1.bs←ss , λ r → Lem-5-6-2.ss←bs r , BS-HS.hnf-⟱ r


---------------------------------------------------------------------------------------------------------------
