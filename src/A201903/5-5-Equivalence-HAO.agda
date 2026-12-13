{-# OPTIONS --guardedness --sized-types #-}

---------------------------------------------------------------------------------------------------------------
--
-- Equivalence of SS-HAO and BS-HAO
--
--        SS-HAO      ⎫     SS-HAO
--  5.5.1 ↓   ↑ 5.5.2 ⎬ 5.5.3 ↕
--        BS-HAO      ⎭     BS-HAO

module A201903.5-5-Equivalence-HAO where

open import A201903.1-2-Syntax-Predicates
import A201903.2-1-Semantics-BigStep as BS
import A201903.2-2-Semantics-SmallStep as SS
import A201903.3-3-Properties-BigStep-CBV as BS-CBV
import A201903.3-5-Properties-BigStep-HAO as BS-HAO
import A201903.4-3-Properties-SmallStep-CBV as SS-CBV
import A201903.4-5-Properties-SmallStep-HAO as SS-HAO
import A201903.5-3-Equivalence-CBV as CBV


---------------------------------------------------------------------------------------------------------------
--
-- Lemma 5.5.1.  SS-HAO to NF implies BS-HAO

module Lem-5-5-1 where
  open SS-HAO
  open BS-HAO

  bs←ss|bs : ∀ {n} {e : Tm n} {e′ e″} → e ⇒ e′ → e′ ⟱ e″ → e ⟱ e″
  bs←ss|bs (applam p₂)   r                    = applam BS-CBV.lam (refl-⟱ p₂) r
  bs←ss|bs (lam r)       (lam r′)             = lam (bs←ss|bs r r′)
  bs←ss|bs (cbv-app₁ r₁) (applam r₁′ r₂ r)    = applam (CBV.Lem-5-3-1.bs←ss|bs r₁ r₁′) r₂ r
  bs←ss|bs (cbv-app₁ r₁) (app r₁′ p₁′ r₁″ r₂) = app (CBV.Lem-5-3-1.bs←ss|bs r₁ r₁′) p₁′ r₁″ r₂
  bs←ss|bs (app₁ p₁ r₁)  (applam r₁′ _ _)     = case na←nawnf-cbv-⟱ (nawnf-⇒ p₁ r₁) r₁′ of λ ()
  bs←ss|bs (app₁ p₁ r₁)  (app r₁′ _ r₁″ r₂)   with CBV.Lem-5-3-2.ss←bs r₁′
  ... | ε                                        = app (BS-CBV.refl-⟱′ p₁) (na←nawnf p₁)
                                                       (bs←ss|bs r₁ r₁″) r₂
  ... | r ◅ _                                    = r ↯ SS-CBV.nrf←nawnf (nawnf-⇒ p₁ r₁)
  bs←ss|bs (app₂ₐ r₂)    (applam r₁ r₂′ r)    = applam r₁ (bs←ss|bs r₂ r₂′) r
  bs←ss|bs (app₂ₐ r₂)    (app BS-CBV.lam () _ _)
  bs←ss|bs (app₂ _ r₂)   (applam r₁ r₂′ r)    = applam r₁ (bs←ss|bs r₂ r₂′) r
  bs←ss|bs (app₂ _ r₂)   (app r₁ p₁′ r₁′ r₂′) = app r₁ p₁′ r₁′ (bs←ss|bs r₂ r₂′)

  bs←ss : ∀ {n} {e : Tm n} {e′} → e ⇒* e′ → NF e′ → e ⟱ e′
  bs←ss ε        p′ = refl-⟱ p′
  bs←ss (r ◅ rs) p′ = bs←ss|bs r (bs←ss rs p′)


---------------------------------------------------------------------------------------------------------------
--
-- Lemma 5.5.2.  BS-HAO implies SS-HAO

module Lem-5-5-2 where
  open SS-HAO
  open BS-HAO

  applam* : ∀ {n s} {e₁ : Tm (suc n)} {e₂ : Tm n} → NF e₂ → app (lam s e₁) e₂ ⇒* e₁ [ e₂ ]
  applam* p₂ = applam p₂ ◅ ε

  lam* : ∀ {n s} {e : Tm (suc n)} {e′} → e ⇒* e′ → lam s e ⇒* lam s e′
  lam* = map* lam

  cbv-app₁* : ∀ {n} {e₁ e₂ : Tm n} {e₁′} → e₁ SS.CBV.⇒* e₁′ → app e₁ e₂ ⇒* app e₁′ e₂
  cbv-app₁* = map* cbv-app₁

  app₁* : ∀ {n} {e₁ e₂ : Tm n} {e₁′} → NAWNF e₁ → e₁ ⇒* e₁′ → app e₁ e₂ ⇒* app e₁′ e₂
  app₁* p₁ ε          = ε
  app₁* p₁ (r₁ ◅ rs₁) = app₁ p₁ r₁ ◅ app₁* (nawnf-⇒ p₁ r₁) rs₁

  app₂ₐ* : ∀ {n s} {e₁ : Tm (suc n)} {e₂ : Tm n} {e₂′} →
           e₂ ⇒* e₂′ →
           app (lam s e₁) e₂ ⇒* app (lam s e₁) e₂′
  app₂ₐ* = map* app₂ₐ

  app₂* : ∀ {n} {e₁ e₂ : Tm n} {e₂′} → NANF e₁ → e₂ ⇒* e₂′ → app e₁ e₂ ⇒* app e₁ e₂′
  app₂* p₁ = map* (app₂ p₁)

  bs-applam : ∀ {n s} {e₁ e₂ : Tm n} {e₁′ e₂′ e′} →
              e₁ SS.CBV.⇒* lam s e₁′ → e₂ ⇒* e₂′ → NF e₂′ → e₁′ [ e₂′ ] ⇒* e′ →
              app e₁ e₂ ⇒* e′
  bs-applam rs₁ rs₂ p₂′ rs = cbv-app₁* rs₁ ◅◅ app₂ₐ* rs₂ ◅◅ applam* p₂′ ◅◅ rs

  bs-lam : ∀ {n s} {e : Tm (suc n)} {e′} → e ⇒* e′ → lam s e ⇒* lam s e′
  bs-lam = lam*

  bs-app : ∀ {n} {e₁ e₂ : Tm n} {e₁′ e₁″ e₂′} →
           e₁ SS.CBV.⇒* e₁′ → NAWNF e₁′ → e₁′ ⇒* e₁″ → NANF e₁″ → e₂ ⇒* e₂′ →
           app e₁ e₂ ⇒* app e₁″ e₂′
  bs-app rs₁ p₁′ rs₁′ p₁″ rs₂ = cbv-app₁* rs₁ ◅◅ app₁* p₁′ rs₁′ ◅◅ app₂* p₁″ rs₂

  ss←bs : ∀ {n} {e : Tm n} {e′} → e ⟱ e′ → e ⇒* e′
  ss←bs (applam r₁ r₂ r)    = bs-applam (CBV.Lem-5-3-2.ss←bs r₁) (ss←bs r₂) (nf-⟱ r₂) (ss←bs r)
  ss←bs var                 = ε
  ss←bs (lam r)             = bs-lam (ss←bs r)
  ss←bs (app r₁ p₁′ r₁′ r₂) = bs-app (CBV.Lem-5-3-2.ss←bs r₁) p₁″ (ss←bs r₁′) p₁‴ (ss←bs r₂)
    where
      p₁″ = nawnf←wnf (BS-CBV.wnf-⟱ r₁) p₁′
      p₁‴ = nanf←nf (nf-⟱ r₁′) (na←wnf-⟱ (BS-CBV.wnf-⟱ r₁) p₁′ r₁′)


---------------------------------------------------------------------------------------------------------------
--
-- Theorem 5.5.3.  SS-HAO to NF and BS-HAO coincide

module Thm-5-5-3 where
  ss↔bs : ∀ {n} {e : Tm n} {e′} → (e SS.HAO.⇒* e′ × NF e′) ↔ e BS.HAO.⟱ e′
  ss↔bs = uncurry Lem-5-5-1.bs←ss , λ r → Lem-5-5-2.ss←bs r , BS-HAO.nf-⟱ r


---------------------------------------------------------------------------------------------------------------
