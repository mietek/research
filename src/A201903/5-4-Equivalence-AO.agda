{-# OPTIONS --guardedness --sized-types #-}

---------------------------------------------------------------------------------------------------------------
--
-- Equivalence of SS-AO and BS-AO
--
--        SS-AO       ⎫     SS-AO
--  5.4.1 ↓   ↑ 5.4.2 ⎬ 5.4.3 ↕
--        BS-AO       ⎭     BS-AO

module A201903.5-4-Equivalence-AO where

open import A201903.1-2-Syntax-Predicates
import A201903.2-1-Semantics-BigStep as BS
import A201903.2-2-Semantics-SmallStep as SS
import A201903.3-4-Properties-BigStep-AO as BS-AO
import A201903.4-4-Properties-SmallStep-AO as SS-AO


---------------------------------------------------------------------------------------------------------------
--
-- Lemma 5.4.1.  SS-AO to NF implies BS-AO

module Lem-5-4-1 where
  open SS-AO
  open BS-AO

  bs←ss|bs : ∀ {n} {e : Tm n} {e′ e″} → e ⇒ e′ → e′ ⟱ e″ → e ⟱ e″
  bs←ss|bs (applam p₁ p₂) r                 = applam (refl-⟱ (lam p₁)) (refl-⟱ p₂) r
  bs←ss|bs (lam r)        (lam r′)          = lam (bs←ss|bs r r′)
  bs←ss|bs (app₁ r₁)      (applam r₁′ r₂ r) = applam (bs←ss|bs r₁ r₁′) r₂ r
  bs←ss|bs (app₁ r₁)      (app r₁′ p₁′ r₂)  = app (bs←ss|bs r₁ r₁′) p₁′ r₂
  bs←ss|bs (app₂ _ r₂)    (applam r₁ r₂′ r) = applam r₁ (bs←ss|bs r₂ r₂′) r
  bs←ss|bs (app₂ _ r₂)    (app r₁ p₁′ r₂′)  = app r₁ p₁′ (bs←ss|bs r₂ r₂′)

  bs←ss : ∀ {n} {e : Tm n} {e′} → e ⇒* e′ → NF e′ → e ⟱ e′
  bs←ss ε        p′ = refl-⟱ p′
  bs←ss (r ◅ rs) p′ = bs←ss|bs r (bs←ss rs p′)


---------------------------------------------------------------------------------------------------------------
--
-- Lemma 5.4.2.  BS-AO implies SS-AO

module Lem-5-4-2 where
  open SS-AO
  open BS-AO

  applam* : ∀ {n s} {e₁ : Tm (suc n)} {e₂ : Tm n} → NF e₁ → NF e₂ → app (lam s e₁) e₂ ⇒* e₁ [ e₂ ]
  applam* p₁ p₂ = applam p₁ p₂ ◅ ε

  lam* : ∀ {n s} {e : Tm (suc n)} {e′} → e ⇒* e′ → lam s e ⇒* lam s e′
  lam* = map* lam

  app₁* : ∀ {n} {e₁ e₂ : Tm n} {e₁′} → e₁ ⇒* e₁′ → app e₁ e₂ ⇒* app e₁′ e₂
  app₁* = map* app₁

  app₂* : ∀ {n} {e₁ e₂ : Tm n} {e₂′} → NF e₁ → e₂ ⇒* e₂′ → app e₁ e₂ ⇒* app e₁ e₂′
  app₂* p₁ = map* (app₂ p₁)

  bs-applam : ∀ {n s} {e₁ e₂ : Tm n} {e₁′ e₂′ e′} →
              e₁ ⇒* lam s e₁′ → NF (lam s e₁′) → e₂ ⇒* e₂′ → NF e₂′ → e₁′ [ e₂′ ] ⇒* e′ →
              app e₁ e₂ ⇒* e′
  bs-applam rs₁ (lam p₁′) rs₂ p₂′ rs = app₁* rs₁ ◅◅ app₂* (lam p₁′) rs₂ ◅◅ applam* p₁′ p₂′ ◅◅ rs
  bs-applam rs₁ (nf ())   rs₂ p₂′ rs

  bs-lam : ∀ {n s} {e : Tm (suc n)} {e′} → e ⇒* e′ → lam s e ⇒* lam s e′
  bs-lam = lam*

  bs-app : ∀ {n} {e₁ e₂ : Tm n} {e₁′ e₂′} →
           e₁ ⇒* e₁′ → NF e₁′ → e₂ ⇒* e₂′ →
           app e₁ e₂ ⇒* app e₁′ e₂′
  bs-app rs₁ p₁′ rs₂ = app₁* rs₁ ◅◅ app₂* p₁′ rs₂

  ss←bs : ∀ {n} {e : Tm n} {e′} → e ⟱ e′ → e ⇒* e′
  ss←bs (applam r₁ r₂ r) = bs-applam (ss←bs r₁) (nf-⟱ r₁) (ss←bs r₂) (nf-⟱ r₂) (ss←bs r)
  ss←bs var              = ε
  ss←bs (lam r)          = bs-lam (ss←bs r)
  ss←bs (app r₁ p₁′ r₂)  = bs-app (ss←bs r₁) (nf-⟱ r₁) (ss←bs r₂)


---------------------------------------------------------------------------------------------------------------
--
-- Theorem 5.4.3.  SS-AO to NF and BS-AO coincide

module Thm-5-4-3 where
  ss↔bs : ∀ {n} {e : Tm n} {e′} → (e SS.AO.⇒* e′ × NF e′) ↔ e BS.AO.⟱ e′
  ss↔bs = uncurry Lem-5-4-1.bs←ss , λ r → Lem-5-4-2.ss←bs r , BS-AO.nf-⟱ r


---------------------------------------------------------------------------------------------------------------
