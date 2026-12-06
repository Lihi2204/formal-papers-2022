module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Armon, "A proof of the $\frac{n!}{2}$
   conjecture for hook shapes", arXiv:2203.15146 (v1), https://arxiv.org/abs/2203.15146.
   Original paper copyright (c) 2022 Sam Armon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_2203_15146.FoataMaps
public import Papers.arxiv_2203_15146.HookBasis
public import Papers.arxiv_2203_15146.OrbitHarmonics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ambient Hook Artin Transport, Bumping, and Word Extraction

This module provides the shared polynomial-ring transport for hook Artin subspaces, the bumping
equivalence and corner-comparison half-sets, and word-level extraction/reconstruction for hook
fillings used in Section 4 of `arXiv:2203.15146v1`:

1. **Ambient bivariate polynomial transport (`phiExpOfCard`, `phiPolyOfCard`,
   `artinSubspaceOfCard`)**: transports Artin inversion monomials $\varphi_S(X, Y)$ and Artin
   subspaces of $(a', 1^{\ell'})$ into `MvPolynomial (Fin n ⊕ Fin n) ℚ` whenever $a' + \ell' = n$,
   establishes linear isomorphism with `(hookDiagram a' ℓ').GarsiaHaimanModule`, and specializes
   to $\mu = (a, 1^{\ell - 1})$ and $\rho = (a - 1, 1^\ell)$.
2. **Bumping equivalence (`bumpFilling`) and half-sets (`sfLtMu`, `sfGtMu`, `sfLtRho`, `sfGtRho`)**:
   bijection $\mathsf{bump} : \mathrm{SF}(a, 1^{\ell - 1}) \simeq \mathrm{SF}(a - 1, 1^\ell)$ and
   corner-comparison half-sets of size $(a + \ell - 1)! / 2$.
3. **Word extraction (`rowWord`, `rowTailWord`, `colWord`, `colTailWord`, `hookFillingOfWords`)**:
   links row/column inversion counts of `HookFilling a' ℓ'` to `wordRowInvCount` /
   `wordColInvCount` and provides computable filling reconstruction.

## Main declarations

* `Papers.arxiv_2203_15146.phiExpOfCard`, `Papers.arxiv_2203_15146.phiPolyOfCard`,
  `Papers.arxiv_2203_15146.artinSubspaceOfCard`,
  `Papers.arxiv_2203_15146.artinSubspaceOfCardEquivGarsiaHaimanModule`
* `Papers.arxiv_2203_15146.muPhiExp`, `Papers.arxiv_2203_15146.muPhiPoly`,
  `Papers.arxiv_2203_15146.rhoPhiExp`, `Papers.arxiv_2203_15146.rhoPhiPoly`,
  `Papers.arxiv_2203_15146.muArtinSubspace`, `Papers.arxiv_2203_15146.rhoArtinSubspace`
* `Papers.arxiv_2203_15146.bumpFilling`, `Papers.arxiv_2203_15146.sfLtMu`,
  `Papers.arxiv_2203_15146.sfGtMu`, `Papers.arxiv_2203_15146.sfLtRho`,
  `Papers.arxiv_2203_15146.sfGtRho`, `Papers.arxiv_2203_15146.card_sfLtMu`,
  `Papers.arxiv_2203_15146.card_sfLtRho`
* `Papers.arxiv_2203_15146.rowWord`, `Papers.arxiv_2203_15146.colWord`,
  `Papers.arxiv_2203_15146.hookFillingOfWords`

## Source correspondence

* Section 4 (, lines 315–490 of `half-n-fact-hooks-short.tex`,
  `arXiv:2203.15146v1`): Definition 4.1 (`bumpFilling`, `sfLtMu`, `sfGtMu`, `sfLtRho`, `sfGtRho`,
  `card_sfLtMu`, `card_sfLtRho`) and word extraction preliminaries for Definition 4.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15146

/-! ### 1. Ambient Bivariate Polynomial Transport and Hook Artin Subspaces -/

section AmbientTransport

/-- Transported exponent vector `(Fin n ⊕ Fin n) →₀ ℕ` of the Artin monomial $\varphi_S(X, Y)$
for `S : HookFilling a' ℓ'` along `hn : a' + ℓ' = n`. -/
noncomputable def phiExpOfCard {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n)
    (S : HookFilling a' ℓ') : (Fin n ⊕ Fin n) →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.sumCongr (finCongr hn) (finCongr hn)) (phiExp ha' S)

/-- Definitional expansion of `phiExpOfCard`. -/
theorem phiExpOfCard_def {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n)
    (S : HookFilling a' ℓ') :
    phiExpOfCard ha' hn S =
      Finsupp.equivMapDomain (Equiv.sumCongr (finCongr hn) (finCongr hn)) (phiExp ha' S) := by rfl

@[simp, grind =] theorem phiExpOfCard_inl {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n)
    (S : HookFilling a' ℓ') (d : Fin n) :
    phiExpOfCard ha' hn S (.inl d) = colInvCount ha' S ((finCongr hn).symm d) := by
  simp [phiExpOfCard]

@[simp, grind =] theorem phiExpOfCard_inr {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n)
    (S : HookFilling a' ℓ') (r : Fin n) :
    phiExpOfCard ha' hn S (.inr r) = rowInvCount ha' S ((finCongr hn).symm r) := by
  simp [phiExpOfCard]

/-- Transported Artin inversion monomial $\varphi_S(X, Y)$ in `MvPolynomial (Fin n ⊕ Fin n) ℚ`
for `S : HookFilling a' ℓ'` along `hn : a' + ℓ' = n`. -/
noncomputable def phiPolyOfCard {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n)
    (S : HookFilling a' ℓ') : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  MvPolynomial.rename (Equiv.sumCongr (finCongr hn) (finCongr hn)) (phiPoly ha' S)

/-- Definitional expansion of `phiPolyOfCard`. -/
theorem phiPolyOfCard_def {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n)
    (S : HookFilling a' ℓ') :
    phiPolyOfCard ha' hn S =
      MvPolynomial.rename (Equiv.sumCongr (finCongr hn) (finCongr hn)) (phiPoly ha' S) := by rfl

/-- Monomial representation `phiPolyOfCard ha' hn S = monomial (phiExpOfCard ha' hn S) 1`. -/
theorem phiPolyOfCard_eq_monomial {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n)
    (S : HookFilling a' ℓ') :
    phiPolyOfCard ha' hn S = MvPolynomial.monomial (phiExpOfCard ha' hn S) 1 := by
  rw [phiPolyOfCard_def, phiPoly_eq_monomial, MvPolynomial.rename_monomial, phiExpOfCard_def,
    Finsupp.equivMapDomain_eq_mapDomain]

/-- `phiExpOfCard ha' hn` is injective on `HookFilling a' ℓ'`. -/
theorem phiExpOfCard_injective {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n) :
    Function.Injective (phiExpOfCard ha' hn) := by
  intro S₁ S₂ h
  apply phiExp_injective ha'
  ext (d | r)
  · have hv := Finsupp.ext_iff.mp h (.inl (finCongr hn d))
    simpa [phiExpOfCard] using hv
  · have hv := Finsupp.ext_iff.mp h (.inr (finCongr hn r))
    simpa [phiExpOfCard] using hv

/-- `phiPolyOfCard ha' hn` is injective on `HookFilling a' ℓ'`. -/
theorem phiPolyOfCard_injective {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n) :
    Function.Injective (phiPolyOfCard ha' hn) :=
  (MvPolynomial.rename_injective _
    (Equiv.sumCongr (finCongr hn) (finCongr hn)).injective).comp (phiPoly_injective ha')

/-- The transported Artin monomials `phiPolyOfCard ha' hn` are $\mathbb{Q}$-linearly independent
in `MvPolynomial (Fin n ⊕ Fin n) ℚ`. -/
theorem linearIndependent_phiPolyOfCard {a' ℓ' n : ℕ} (ha' : 1 ≤ a') (hn : a' + ℓ' = n) :
    LinearIndependent ℚ (phiPolyOfCard ha' hn) := by
  let e := (MvPolynomial.renameEquiv ℚ
    (Equiv.sumCongr (finCongr hn) (finCongr hn))).toLinearEquiv
  exact (linearIndependent_phiPoly (ℓ := ℓ') ha').map' e.toLinearMap e.ker

/-- Transported Artin monomial subspace of $(a', 1^{\ell'})$ inside
`MvPolynomial (Fin n ⊕ Fin n) ℚ` along `hn : a' + ℓ' = n`. -/
noncomputable def artinSubspaceOfCard (a' ℓ' : ℕ) (ha' : 1 ≤ a') {n : ℕ} (hn : a' + ℓ' = n) :
    Submodule ℚ (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  (artinSubspace a' ℓ' ha').map
    (MvPolynomial.renameEquiv ℚ (Equiv.sumCongr (finCongr hn) (finCongr hn))).toLinearMap

/-- Definitional expansion of `artinSubspaceOfCard`. -/
theorem artinSubspaceOfCard_def (a' ℓ' : ℕ) (ha' : 1 ≤ a') {n : ℕ} (hn : a' + ℓ' = n) :
    artinSubspaceOfCard a' ℓ' ha' hn =
      (artinSubspace a' ℓ' ha').map
        (MvPolynomial.renameEquiv ℚ (Equiv.sumCongr (finCongr hn) (finCongr hn))).toLinearMap := by
  rfl

/-- `artinSubspaceOfCard a' ℓ' ha' hn` equals the $\mathbb{Q}$-span of
`Set.range (phiPolyOfCard ha' hn)`. -/
theorem artinSubspaceOfCard_eq_span (a' ℓ' : ℕ) (ha' : 1 ≤ a') {n : ℕ} (hn : a' + ℓ' = n) :
    artinSubspaceOfCard a' ℓ' ha' hn = Submodule.span ℚ (Set.range (phiPolyOfCard ha' hn)) := by
  rw [artinSubspaceOfCard_def, artinSubspace_def, Submodule.map_span, ← Set.range_comp]; rfl

/-- Canonical monomial basis of `artinSubspaceOfCard a' ℓ' ha' hn` indexed by
`HookFilling a' ℓ'`. -/
noncomputable def artinSubspaceOfCardBasis (a' ℓ' : ℕ) (ha' : 1 ≤ a') {n : ℕ}
    (hn : a' + ℓ' = n) :
    Module.Basis (HookFilling a' ℓ') ℚ ↥(artinSubspaceOfCard a' ℓ' ha' hn) :=
  (Module.Basis.span (linearIndependent_phiPolyOfCard ha' hn)).map
    (LinearEquiv.ofEq _ _ (artinSubspaceOfCard_eq_span a' ℓ' ha' hn).symm)

@[simp, grind =] theorem coe_artinSubspaceOfCardBasis_apply (a' ℓ' : ℕ) (ha' : 1 ≤ a') {n : ℕ}
    (hn : a' + ℓ' = n) (S : HookFilling a' ℓ') :
    ((artinSubspaceOfCardBasis a' ℓ' ha' hn S :
      ↥(artinSubspaceOfCard a' ℓ' ha' hn)) : MvPolynomial (Fin n ⊕ Fin n) ℚ) =
      phiPolyOfCard ha' hn S := by
  simp [artinSubspaceOfCardBasis]

instance instFiniteDimensionalArtinSubspaceOfCard (a' ℓ' : ℕ) (ha' : 1 ≤ a') {n : ℕ}
    (hn : a' + ℓ' = n) : FiniteDimensional ℚ ↥(artinSubspaceOfCard a' ℓ' ha' hn) :=
  Module.Finite.of_basis (artinSubspaceOfCardBasis a' ℓ' ha' hn)

/-- The $\mathbb{Q}$-dimension of `artinSubspaceOfCard a' ℓ' ha' hn` equals `n.factorial`. -/
theorem finrank_artinSubspaceOfCard (a' ℓ' : ℕ) (ha' : 1 ≤ a') {n : ℕ} (hn : a' + ℓ' = n) :
    Module.finrank ℚ ↥(artinSubspaceOfCard a' ℓ' ha' hn) = n.factorial := by
  rw [artinSubspaceOfCard_def, LinearEquiv.finrank_map_eq, finrank_artinSubspace ha' ℓ', hn]

/-- Canonical $\mathbb{Q}$-linear isomorphism identifying `artinSubspaceOfCard a' ℓ' ha' hn`
with `(hookDiagram a' ℓ').GarsiaHaimanModule`. -/
noncomputable def artinSubspaceOfCardEquivGarsiaHaimanModule (a' ℓ' : ℕ) (ha' : 1 ≤ a')
    {n : ℕ} (hn : a' + ℓ' = n) :
    ↥(artinSubspaceOfCard a' ℓ' ha' hn) ≃ₗ[ℚ] (hookDiagram a' ℓ').GarsiaHaimanModule :=
  (((MvPolynomial.renameEquiv ℚ
      (Equiv.sumCongr (finCongr hn) (finCongr hn))).toLinearEquiv.submoduleMap
      (artinSubspace a' ℓ' ha')).symm.trans (artinSubspaceEquivHookGHModule ha' ℓ')).trans
    (hookGHModuleEquiv ha').toLinearEquiv

/-! #### Specializations to $\mu = (a, 1^{\ell - 1})$ and $\rho = (a - 1, 1^\ell)$ -/

/-- Ambient exponent vector of $\varphi_S(X, Y)$ for $S \in \mathrm{SF}(a, 1^{\ell - 1})$. -/
noncomputable def muPhiExp {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : HookFilling a (ℓ - 1)) : (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) →₀ ℕ :=
  phiExpOfCard (by omega : 1 ≤ a) (by omega : a + (ℓ - 1) = a + ℓ - 1) S

theorem muPhiExp_def {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) (S : HookFilling a (ℓ - 1)) :
    muPhiExp ha hℓ S =
      phiExpOfCard (by omega : 1 ≤ a) (by omega : a + (ℓ - 1) = a + ℓ - 1) S := by rfl

theorem muPhiExp_injective {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Function.Injective (muPhiExp ha hℓ) :=
  phiExpOfCard_injective (by omega) (by omega)

/-- Ambient Artin monomial $\varphi_S(X, Y)$ for $S \in \mathrm{SF}(a, 1^{\ell - 1})$. -/
noncomputable def muPhiPoly {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : HookFilling a (ℓ - 1)) : MvPolynomial (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) ℚ :=
  phiPolyOfCard (by omega : 1 ≤ a) (by omega : a + (ℓ - 1) = a + ℓ - 1) S

theorem muPhiPoly_def {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) (S : HookFilling a (ℓ - 1)) :
    muPhiPoly ha hℓ S =
      phiPolyOfCard (by omega : 1 ≤ a) (by omega : a + (ℓ - 1) = a + ℓ - 1) S := by rfl

theorem muPhiPoly_injective {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Function.Injective (muPhiPoly ha hℓ) :=
  phiPolyOfCard_injective (by omega) (by omega)

theorem muPhiPoly_eq_monomial {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) (S : HookFilling a (ℓ - 1)) :
    muPhiPoly ha hℓ S = MvPolynomial.monomial (muPhiExp ha hℓ S) 1 :=
  phiPolyOfCard_eq_monomial (by omega) (by omega) S

/-- Ambient exponent vector of $\varphi_T(X, Y)$ for $T \in \mathrm{SF}(a - 1, 1^\ell)$. -/
noncomputable def rhoPhiExp {a ℓ : ℕ} (ha : 2 ≤ a)
    (T : HookFilling (a - 1) ℓ) : (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) →₀ ℕ :=
  phiExpOfCard (by omega : 1 ≤ a - 1) (by omega : (a - 1) + ℓ = a + ℓ - 1) T

theorem rhoPhiExp_def {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) :
    rhoPhiExp ha T =
      phiExpOfCard (by omega : 1 ≤ a - 1) (by omega : (a - 1) + ℓ = a + ℓ - 1) T := by rfl

theorem rhoPhiExp_injective {a ℓ : ℕ} (ha : 2 ≤ a) :
    Function.Injective (rhoPhiExp (ℓ := ℓ) ha) :=
  phiExpOfCard_injective (by omega) (by omega)

/-- Ambient Artin monomial $\varphi_T(X, Y)$ for $T \in \mathrm{SF}(a - 1, 1^\ell)$. -/
noncomputable def rhoPhiPoly {a ℓ : ℕ} (ha : 2 ≤ a)
    (T : HookFilling (a - 1) ℓ) : MvPolynomial (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) ℚ :=
  phiPolyOfCard (by omega : 1 ≤ a - 1) (by omega : (a - 1) + ℓ = a + ℓ - 1) T

theorem rhoPhiPoly_def {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) :
    rhoPhiPoly ha T =
      phiPolyOfCard (by omega : 1 ≤ a - 1) (by omega : (a - 1) + ℓ = a + ℓ - 1) T := by rfl

theorem rhoPhiPoly_injective {a ℓ : ℕ} (ha : 2 ≤ a) :
    Function.Injective (rhoPhiPoly (ℓ := ℓ) ha) :=
  phiPolyOfCard_injective (by omega) (by omega)

theorem rhoPhiPoly_eq_monomial {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) :
    rhoPhiPoly ha T = MvPolynomial.monomial (rhoPhiExp ha T) 1 :=
  phiPolyOfCard_eq_monomial (by omega) (by omega) T

/-- Artin monomial subspace for $\mu = (a, 1^{\ell - 1})$ inside ambient polynomial space. -/
noncomputable def muArtinSubspace (a ℓ : ℕ) (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Submodule ℚ (MvPolynomial (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) ℚ) :=
  artinSubspaceOfCard a (ℓ - 1) (by omega : 1 ≤ a) (by omega : a + (ℓ - 1) = a + ℓ - 1)

theorem muArtinSubspace_def (a ℓ : ℕ) (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    muArtinSubspace a ℓ ha hℓ =
      artinSubspaceOfCard a (ℓ - 1) (by omega : 1 ≤ a) (by omega : a + (ℓ - 1) = a + ℓ - 1) := by
  rfl

theorem muArtinSubspace_eq_span (a ℓ : ℕ) (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    muArtinSubspace a ℓ ha hℓ = Submodule.span ℚ (Set.range (muPhiPoly ha hℓ)) :=
  artinSubspaceOfCard_eq_span a (ℓ - 1) (by omega) (by omega)

/-- Artin monomial subspace for $\rho = (a - 1, 1^\ell)$ inside ambient polynomial space. -/
noncomputable def rhoArtinSubspace (a ℓ : ℕ) (ha : 2 ≤ a) :
    Submodule ℚ (MvPolynomial (Fin (a + ℓ - 1) ⊕ Fin (a + ℓ - 1)) ℚ) :=
  artinSubspaceOfCard (a - 1) ℓ (by omega : 1 ≤ a - 1) (by omega : (a - 1) + ℓ = a + ℓ - 1)

theorem rhoArtinSubspace_def (a ℓ : ℕ) (ha : 2 ≤ a) :
    rhoArtinSubspace a ℓ ha =
      artinSubspaceOfCard (a - 1) ℓ (by omega : 1 ≤ a - 1)
        (by omega : (a - 1) + ℓ = a + ℓ - 1) := by rfl

theorem rhoArtinSubspace_eq_span (a ℓ : ℕ) (ha : 2 ≤ a) :
    rhoArtinSubspace a ℓ ha = Submodule.span ℚ (Set.range (rhoPhiPoly (ℓ := ℓ) ha)) :=
  artinSubspaceOfCard_eq_span (a - 1) ℓ (by omega) (by omega)

instance instFiniteDimensionalMuArtinSubspace (a ℓ : ℕ) (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    FiniteDimensional ℚ ↥(muArtinSubspace a ℓ ha hℓ) :=
  instFiniteDimensionalArtinSubspaceOfCard a (ℓ - 1) (by omega) (by omega)

instance instFiniteDimensionalRhoArtinSubspace (a ℓ : ℕ) (ha : 2 ≤ a) :
    FiniteDimensional ℚ ↥(rhoArtinSubspace a ℓ ha) :=
  instFiniteDimensionalArtinSubspaceOfCard (a - 1) ℓ (by omega) (by omega)

/-- Linear isomorphism identifying `muArtinSubspace` with
`(hookDiagram a (ℓ - 1)).GarsiaHaimanModule`. -/
noncomputable def muArtinSubspaceEquivGarsiaHaimanModule (a ℓ : ℕ) (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    ↥(muArtinSubspace a ℓ ha hℓ) ≃ₗ[ℚ] (hookDiagram a (ℓ - 1)).GarsiaHaimanModule :=
  artinSubspaceOfCardEquivGarsiaHaimanModule a (ℓ - 1) (by omega) (by omega)

/-- Linear isomorphism identifying `rhoArtinSubspace` with
`(hookDiagram (a - 1) ℓ).GarsiaHaimanModule`. -/
noncomputable def rhoArtinSubspaceEquivGarsiaHaimanModule (a ℓ : ℕ) (ha : 2 ≤ a) :
    ↥(rhoArtinSubspace a ℓ ha) ≃ₗ[ℚ] (hookDiagram (a - 1) ℓ).GarsiaHaimanModule :=
  artinSubspaceOfCardEquivGarsiaHaimanModule (a - 1) ℓ (by omega) (by omega)

end AmbientTransport

/-! ### 2. Bumping Equivalence and Half-Sets of Standard Fillings -/

section BumpAndHalfSets

/-- Cell-level bijection underlying `bumpFilling`: shifts column $0$ up one row and shifts the
remaining entries of row $0$ left one column. -/
def bumpCellEquiv {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    ↥(hookDiagram a (ℓ - 1)).cells ≃ ↥(hookDiagram (a - 1) ℓ).cells where
  toFun c :=
    if hc : (c : ℕ × ℕ).2 = 0 then
      ⟨((c : ℕ × ℕ).1 + 1, 0), (YoungDiagram.mem_cells _).mpr ((mem_hookDiagram_iff (by omega)).mpr
        (Or.inr ⟨rfl, by
          rcases (mem_hookDiagram_iff (by omega)).mp ((YoungDiagram.mem_cells _).mp c.2) with
            ⟨h1, _⟩ | ⟨_, hi⟩ <;> omega⟩))⟩
    else
      ⟨(0, (c : ℕ × ℕ).2 - 1), (YoungDiagram.mem_cells _).mpr ((mem_hookDiagram_iff (by omega)).mpr
        (Or.inl ⟨rfl, by
          rcases (mem_hookDiagram_iff (by omega)).mp ((YoungDiagram.mem_cells _).mp c.2) with
            ⟨_, hj⟩ | ⟨h2, _⟩
          · omega
          · exact absurd h2 hc⟩))⟩
  invFun d :=
    if hd : (d : ℕ × ℕ).1 = 0 then
      ⟨(0, (d : ℕ × ℕ).2 + 1), (YoungDiagram.mem_cells _).mpr ((mem_hookDiagram_iff (by omega)).mpr
        (Or.inl ⟨rfl, by
          rcases (mem_hookDiagram_iff (by omega)).mp ((YoungDiagram.mem_cells _).mp d.2) with
            ⟨_, hj⟩ | ⟨h2, _⟩ <;> omega⟩))⟩
    else
      ⟨((d : ℕ × ℕ).1 - 1, 0), (YoungDiagram.mem_cells _).mpr ((mem_hookDiagram_iff (by omega)).mpr
        (Or.inr ⟨rfl, by
          rcases (mem_hookDiagram_iff (by omega)).mp ((YoungDiagram.mem_cells _).mp d.2) with
            ⟨h1, _⟩ | ⟨_, hi⟩
          · exact absurd h1 hd
          · omega⟩))⟩
  left_inv := fun ⟨⟨i, j⟩, hc⟩ ↦ by
    have hmem := (mem_hookDiagram_iff (by omega)).mp ((YoungDiagram.mem_cells _).mp hc)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hi0 : i = 0 := by rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      subst hi0; have hj_ne : j ≠ 0 := by omega
      ext <;> simp [hj_ne]; omega
  right_inv := fun ⟨⟨i, j⟩, hd⟩ ↦ by
    have hmem := (mem_hookDiagram_iff (by omega)).mp ((YoungDiagram.mem_cells _).mp hd)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have hj0 : j = 0 := by rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      subst hj0; have hi_ne : i ≠ 0 := by omega
      ext <;> simp [hi_ne]; omega

/-- Bumping equivalence $\mathsf{bump} : \mathrm{SF}(a, 1^{\ell - 1}) \simeq
\mathrm{SF}(a - 1, 1^\ell)$, moving column $0$ up one row and pushing the rest of row $0$ left
one column. -/
def bumpFilling {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    HookFilling a (ℓ - 1) ≃ HookFilling (a - 1) ℓ :=
  Equiv.equivCongr (bumpCellEquiv ha hℓ) (finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ))

theorem bumpFilling_def {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    bumpFilling ha hℓ =
      Equiv.equivCongr (bumpCellEquiv ha hℓ)
        (finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ)) := by rfl

/-- Evaluating `bumpFilling ha hℓ S` at `(i + 1, 0)` returns the entry of `S` at `(i, 0)`. -/
@[simp, grind =] theorem bumpFilling_colCell_succ {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : HookFilling a (ℓ - 1)) (i : ℕ) (hi : i + 1 < ℓ + 1) :
    bumpFilling ha hℓ S (colCell (by omega) ⟨i + 1, hi⟩) =
      Fin.cast (by omega) (S (colCell (by omega) ⟨i, by omega⟩)) := by
  change finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ)
    (S ((bumpCellEquiv ha hℓ).symm (colCell (by omega) ⟨i + 1, hi⟩))) = _
  have hcell : (bumpCellEquiv ha hℓ).symm (colCell (a := a - 1) (ℓ := ℓ) (by omega) ⟨i + 1, hi⟩) =
      colCell (by omega) ⟨i, by omega⟩ :=
    Subtype.ext (by simp [bumpCellEquiv])
  rw [hcell]; rfl

/-- Evaluating `bumpFilling ha hℓ S` at `(0, j)` returns the entry of `S` at `(0, j + 1)`. -/
@[simp, grind =] theorem bumpFilling_rowCell {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : HookFilling a (ℓ - 1)) (j : Fin (a - 1)) :
    bumpFilling ha hℓ S (rowCell (by omega) j) =
      Fin.cast (by omega) (S (rowCell (by omega) ⟨j.1 + 1, by omega⟩)) := by
  change finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ)
    (S ((bumpCellEquiv ha hℓ).symm (rowCell (by omega) j))) = _
  have hcell : (bumpCellEquiv ha hℓ).symm (rowCell (a := a - 1) (ℓ := ℓ) (by omega) j) =
      rowCell (by omega) ⟨j.1 + 1, by omega⟩ :=
    Subtype.ext (by simp [bumpCellEquiv])
  rw [hcell]; rfl

/-- Predicate characterizing $\mathrm{SF}_<(\mu)$: $S_{0, 0} < S_{0, a - 1}$. -/
def IsSfLtMu {a ℓ : ℕ} (ha : 2 ≤ a) (S : HookFilling a (ℓ - 1)) : Prop :=
  S (rowCell (by omega) ⟨0, by omega⟩) < S (rowCell (by omega) ⟨a - 1, by omega⟩)

/-- Predicate characterizing $\mathrm{SF}_>(\mu)$: $S_{0, a - 1} < S_{0, 0}$. -/
def IsSfGtMu {a ℓ : ℕ} (ha : 2 ≤ a) (S : HookFilling a (ℓ - 1)) : Prop :=
  S (rowCell (by omega) ⟨a - 1, by omega⟩) < S (rowCell (by omega) ⟨0, by omega⟩)

instance instDecidableIsSfLtMu {a ℓ : ℕ} (ha : 2 ≤ a) (S : HookFilling a (ℓ - 1)) :
    Decidable (IsSfLtMu ha S) :=
  inferInstanceAs (Decidable
    (S (rowCell (by omega) ⟨0, by omega⟩) < S (rowCell (by omega) ⟨a - 1, by omega⟩)))

instance instDecidableIsSfGtMu {a ℓ : ℕ} (ha : 2 ≤ a) (S : HookFilling a (ℓ - 1)) :
    Decidable (IsSfGtMu ha S) :=
  inferInstanceAs (Decidable
    (S (rowCell (by omega) ⟨a - 1, by omega⟩) < S (rowCell (by omega) ⟨0, by omega⟩)))

/-- Half-set $\mathrm{SF}_<(\mu) = \{S \in \mathrm{SF}(\mu) : S_{0, 0} < S_{0, a - 1}\}$. -/
def sfLtMu {a ℓ : ℕ} (ha : 2 ≤ a) : Finset (HookFilling a (ℓ - 1)) :=
  Finset.univ.filter (fun S ↦ S (rowCell (by omega) ⟨0, by omega⟩) <
    S (rowCell (by omega) ⟨a - 1, by omega⟩))

/-- Half-set $\mathrm{SF}_>(\mu) = \{S \in \mathrm{SF}(\mu) : S_{0, a - 1} < S_{0, 0}\}$. -/
def sfGtMu {a ℓ : ℕ} (ha : 2 ≤ a) : Finset (HookFilling a (ℓ - 1)) :=
  Finset.univ.filter (fun S ↦ S (rowCell (by omega) ⟨a - 1, by omega⟩) <
    S (rowCell (by omega) ⟨0, by omega⟩))

@[simp, grind =] theorem mem_sfLtMu_iff {a ℓ : ℕ} {ha : 2 ≤ a} {S : HookFilling a (ℓ - 1)} :
    S ∈ sfLtMu ha ↔
      S (rowCell (by omega) ⟨0, by omega⟩) < S (rowCell (by omega) ⟨a - 1, by omega⟩) := by
  simp [sfLtMu]

@[simp, grind =] theorem mem_sfGtMu_iff {a ℓ : ℕ} {ha : 2 ≤ a} {S : HookFilling a (ℓ - 1)} :
    S ∈ sfGtMu ha ↔
      S (rowCell (by omega) ⟨a - 1, by omega⟩) < S (rowCell (by omega) ⟨0, by omega⟩) := by
  simp [sfGtMu]

/-- Predicate characterizing $\mathrm{SF}_<(\rho)$: $T_{\ell, 0} < T_{0, 0}$. -/
def IsSfLtRho {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) : Prop :=
  T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩) < T (colCell (by omega) 0)

/-- Predicate characterizing $\mathrm{SF}_>(\rho)$: $T_{0, 0} < T_{\ell, 0}$. -/
def IsSfGtRho {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) : Prop :=
  T (colCell (by omega) 0) < T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩)

instance instDecidableIsSfLtRho {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) :
    Decidable (IsSfLtRho ha T) :=
  inferInstanceAs (Decidable
    (T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩) < T (colCell (by omega) 0)))

instance instDecidableIsSfGtRho {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) :
    Decidable (IsSfGtRho ha T) :=
  inferInstanceAs (Decidable
    (T (colCell (by omega) 0) < T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩)))

/-- Half-set $\mathrm{SF}_<(\rho) = \{T \in \mathrm{SF}(\rho) : T_{\ell, 0} < T_{0, 0}\}$. -/
def sfLtRho {a ℓ : ℕ} (ha : 2 ≤ a) : Finset (HookFilling (a - 1) ℓ) :=
  Finset.univ.filter (fun T ↦ T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩) <
    T (colCell (by omega) 0))

/-- Half-set $\mathrm{SF}_>(\rho) = \{T \in \mathrm{SF}(\rho) : T_{0, 0} < T_{\ell, 0}\}$. -/
def sfGtRho {a ℓ : ℕ} (ha : 2 ≤ a) : Finset (HookFilling (a - 1) ℓ) :=
  Finset.univ.filter (fun T ↦ T (colCell (by omega) 0) <
    T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩))

@[simp, grind =] theorem mem_sfLtRho_iff {a ℓ : ℕ} {ha : 2 ≤ a} {T : HookFilling (a - 1) ℓ} :
    T ∈ sfLtRho ha ↔
      T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩) < T (colCell (by omega) 0) := by
  simp [sfLtRho]

@[simp, grind =] theorem mem_sfGtRho_iff {a ℓ : ℕ} {ha : 2 ≤ a} {T : HookFilling (a - 1) ℓ} :
    T ∈ sfGtRho ha ↔
      T (colCell (by omega) 0) < T (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩) := by
  simp [sfGtRho]

private lemma rowCell_zero_ne_end {a ℓ' : ℕ} (ha : 2 ≤ a) :
    rowCell (ℓ := ℓ') (by omega : 1 ≤ a) ⟨0, by omega⟩ ≠
      rowCell (by omega : 1 ≤ a) ⟨a - 1, by omega⟩ := by
  intro h
  have h1 := rowCell_injective (by omega : 1 ≤ a) h
  have h2 := congrArg Fin.val h1
  dsimp at h2; omega

private lemma colCell_end_ne_zero {a' ℓ : ℕ} (ha' : 1 ≤ a') (hℓ : 1 ≤ ℓ) :
    colCell (a := a') (ℓ := ℓ) ha' ⟨ℓ, Nat.lt_succ_self ℓ⟩ ≠ colCell ha' 0 := fun h ↦ by
  have hv := congrArg Fin.val (colCell_injective ha' h)
  simp only [Fin.val_zero] at hv; omega

private lemma two_mul_card_filter_cell_lt {a' ℓ' : ℕ} (ha' : 1 ≤ a')
    {c₁ c₂ : ↥(hookDiagram a' ℓ').cells} (hne : c₁ ≠ c₂) :
    2 * (Finset.univ.filter (fun S : HookFilling a' ℓ' ↦ S c₁ < S c₂)).card =
      (a' + ℓ').factorial ∧
    (Finset.univ.filter (fun S : HookFilling a' ℓ' ↦ S c₁ < S c₂)).card =
      (Finset.univ.filter (fun S : HookFilling a' ℓ' ↦ S c₂ < S c₁)).card := by
  classical
  let flt := Finset.univ.filter (fun S : HookFilling a' ℓ' ↦ S c₁ < S c₂)
  let fgt := Finset.univ.filter (fun S : HookFilling a' ℓ' ↦ S c₂ < S c₁)
  have heq_card : flt.card = fgt.card := by
    refine Finset.card_bij (fun S _ ↦ (Equiv.swap c₁ c₂).trans S) ?_ ?_ ?_
    · intro S hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using (Finset.mem_filter.mp hS).2⟩
    · intro S₁ _ S₂ _ h
      exact Equiv.ext fun c ↦ by simpa using Equiv.congr_fun h (Equiv.swap c₁ c₂ c)
    · intro T hT
      refine ⟨(Equiv.swap c₁ c₂).trans T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using (Finset.mem_filter.mp hT).2⟩,
        Equiv.ext fun c ↦ by simp⟩
  have hdisj : Disjoint flt fgt := Finset.disjoint_left.mpr fun S h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : flt ∪ fgt = Finset.univ := by
    ext S; simp only [flt, fgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (fun h ↦ hne (S.injective h))
  have hsum : flt.card + fgt.card = (a' + ℓ').factorial := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_hookFilling ha']
  dsimp only [flt, fgt] at heq_card hsum
  exact ⟨by omega, heq_card⟩

/-- Complement relation $\mathrm{SF}_>(\mu) = \mathrm{SF}(\mu) \setminus \mathrm{SF}_<(\mu)$. -/
theorem sfGtMu_eq_sdiff {a ℓ : ℕ} (ha : 2 ≤ a) :
    sfGtMu (ℓ := ℓ) ha = Finset.univ \ sfLtMu ha := by
  ext S; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_sfGtMu_iff, mem_sfLtMu_iff]
  exact ⟨not_lt_of_gt, fun h ↦
    (lt_or_gt_of_ne (fun heq ↦ rowCell_zero_ne_end ha (S.injective heq))).resolve_left h⟩

/-- Complement relation $\mathrm{SF}_>(\rho) = \mathrm{SF}(\rho) \setminus \mathrm{SF}_<(\rho)$
for $1 \le \ell$. -/
theorem sfGtRho_eq_sdiff {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    sfGtRho (ℓ := ℓ) ha = Finset.univ \ sfLtRho ha := by
  ext T; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_sfGtRho_iff, mem_sfLtRho_iff]
  exact ⟨not_lt_of_gt, fun h ↦ (lt_or_gt_of_ne
    (fun heq ↦ colCell_end_ne_zero (by omega) hℓ (T.injective heq))).resolve_left h⟩

/-- Twice the cardinality of `sfLtMu ha` equals `(a + ℓ - 1).factorial`. -/
theorem two_mul_card_sfLtMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    2 * (sfLtMu (ℓ := ℓ) ha).card = (a + ℓ - 1).factorial := by
  have h := (two_mul_card_filter_cell_lt (ℓ' := ℓ - 1) (by omega) (rowCell_zero_ne_end ha)).1
  have hcard : a + (ℓ - 1) = a + ℓ - 1 := by omega
  simpa [sfLtMu, hcard] using h

/-- Twice the cardinality of `sfGtMu ha` equals `(a + ℓ - 1).factorial`. -/
theorem two_mul_card_sfGtMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    2 * (sfGtMu (ℓ := ℓ) ha).card = (a + ℓ - 1).factorial := by
  obtain ⟨h1, h2⟩ := two_mul_card_filter_cell_lt (ℓ' := ℓ - 1) (by omega) (rowCell_zero_ne_end ha)
  have hcard : a + (ℓ - 1) = a + ℓ - 1 := by omega
  simpa [sfGtMu, hcard] using (congrArg (2 * ·) h2.symm).trans h1

/-- Cardinality of `sfLtMu ha` equals `(a + ℓ - 1).factorial / 2`. -/
theorem card_sfLtMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    (sfLtMu (ℓ := ℓ) ha).card = (a + ℓ - 1).factorial / 2 := by
  rw [← two_mul_card_sfLtMu ha hℓ, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Cardinality of `sfGtMu ha` equals `(a + ℓ - 1).factorial / 2`. -/
theorem card_sfGtMu {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    (sfGtMu (ℓ := ℓ) ha).card = (a + ℓ - 1).factorial / 2 := by
  rw [← two_mul_card_sfGtMu ha hℓ, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Twice the cardinality of `sfLtRho ha` equals `(a + ℓ - 1).factorial`. -/
theorem two_mul_card_sfLtRho {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    2 * (sfLtRho (ℓ := ℓ) ha).card = (a + ℓ - 1).factorial := by
  have h := (two_mul_card_filter_cell_lt (a' := a - 1) (by omega)
    (colCell_end_ne_zero (by omega) hℓ)).1
  have hcard : (a - 1) + ℓ = a + ℓ - 1 := by omega
  simpa [sfLtRho, hcard] using h

/-- Twice the cardinality of `sfGtRho ha` equals `(a + ℓ - 1).factorial`. -/
theorem two_mul_card_sfGtRho {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    2 * (sfGtRho (ℓ := ℓ) ha).card = (a + ℓ - 1).factorial := by
  obtain ⟨h1, h2⟩ := two_mul_card_filter_cell_lt (a' := a - 1) (by omega)
    (colCell_end_ne_zero (by omega) hℓ)
  have hcard : (a - 1) + ℓ = a + ℓ - 1 := by omega
  simpa [sfGtRho, hcard] using (congrArg (2 * ·) h2.symm).trans h1

/-- Cardinality of `sfLtRho ha` equals `(a + ℓ - 1).factorial / 2`. -/
theorem card_sfLtRho {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    (sfLtRho (ℓ := ℓ) ha).card = (a + ℓ - 1).factorial / 2 := by
  rw [← two_mul_card_sfLtRho ha hℓ, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Cardinality of `sfGtRho ha` equals `(a + ℓ - 1).factorial / 2`. -/
theorem card_sfGtRho {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    (sfGtRho (ℓ := ℓ) ha).card = (a + ℓ - 1).factorial / 2 := by
  rw [← two_mul_card_sfGtRho ha hℓ, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Evenness `2 ∣ (a + ℓ - 1).factorial` whenever $2 \le a$ and $1 \le \ell$. -/
theorem two_dvd_factorial_hook {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    2 ∣ (a + ℓ - 1).factorial :=
  ⟨(sfLtMu (ℓ := ℓ) ha).card, (two_mul_card_sfLtMu ha hℓ).symm⟩

end BumpAndHalfSets

/-! ### 3. Word Extraction and Computable Hook Filling Reconstruction -/

section WordExtraction

/-- Row word `[S_{0, 0}, ..., S_{0, a' - 1}]` read left-to-right along row $0$ of `S`. -/
def rowWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') : List (Fin (a' + ℓ')) :=
  List.ofFn (fun j : Fin a' ↦ S (rowCell ha' j))

/-- Strictly positive-column tail `[S_{0, 1}, ..., S_{0, a' - 1}]` of row $0$ of `S`. -/
def rowTailWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') : List (Fin (a' + ℓ')) :=
  List.ofFn (fun j : Fin (a' - 1) ↦ S (rowCell ha' ⟨j.1 + 1, by omega⟩))

/-- Column word `[S_{0, 0}, ..., S_{ℓ', 0}]` read bottom-to-top along column $0$ of `S`. -/
def colWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') : List (Fin (a' + ℓ')) :=
  List.ofFn (fun i : Fin (ℓ' + 1) ↦ S (colCell ha' i))

/-- Strictly positive-row tail `[S_{1, 0}, ..., S_{ℓ', 0}]` of column $0$ of `S`. -/
def colTailWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') : List (Fin (a' + ℓ')) :=
  List.ofFn (fun i : Fin ℓ' ↦ S (colCell ha' ⟨i.1 + 1, by omega⟩))

@[simp, grind =] theorem length_rowWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    (rowWord ha' S).length = a' := by simp [rowWord]

@[simp, grind =] theorem length_rowTailWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    (rowTailWord ha' S).length = a' - 1 := by simp [rowTailWord]

@[simp, grind =] theorem length_colWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    (colWord ha' S).length = ℓ' + 1 := by simp [colWord]

@[simp, grind =] theorem length_colTailWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    (colTailWord ha' S).length = ℓ' := by simp [colTailWord]

theorem getElem_rowWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') (j : ℕ)
    (hj : j < (rowWord ha' S).length) :
    (rowWord ha' S)[j] = S (rowCell ha' ⟨j, by simpa using hj⟩) := by
  simp [rowWord]

theorem getElem_colWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') (i : ℕ)
    (hi : i < (colWord ha' S).length) :
    (colWord ha' S)[i] = S (colCell ha' ⟨i, by simpa using hi⟩) := by
  have hi' : i < (List.ofFn (fun k : Fin (ℓ' + 1) ↦ S (colCell ha' k))).length := hi
  simpa [colWord] using List.getElem_ofFn (f := fun k : Fin (ℓ' + 1) ↦ S (colCell ha' k)) hi'

theorem getElem_colTailWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') (i : ℕ)
    (hi : i < (colTailWord ha' S).length) :
    (colTailWord ha' S)[i] = S (colCell ha' ⟨i + 1, by
      have hi' : i < ℓ' := by simpa using hi
      omega⟩) := by
  simp [colTailWord]

/-- Decomposition `rowWord ha' S = S (rowCell ha' ⟨0, ha'⟩) :: rowTailWord ha' S`. -/
theorem rowWord_eq_cons_rowTailWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    rowWord ha' S = S (rowCell ha' ⟨0, ha'⟩) :: rowTailWord ha' S := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    cases j with
    | zero => rw [getElem_rowWord]; rfl
    | succ k => rw [getElem_rowWord]; simp [rowTailWord]

/-- Decomposition `colWord ha' S = S (colCell ha' 0) :: colTailWord ha' S`. -/
theorem colWord_eq_cons_colTailWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    colWord ha' S = S (colCell ha' 0) :: colTailWord ha' S := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    cases i with
    | zero => rw [getElem_colWord]; rfl
    | succ k => rw [getElem_colWord]; simp [colTailWord]

/-- `rowWord ha' S` has no duplicate labels. -/
theorem nodup_rowWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    (rowWord ha' S).Nodup := by
  rw [rowWord, List.nodup_ofFn]
  exact fun _ _ h ↦ rowCell_injective ha' (S.injective h)

/-- `colWord ha' S` has no duplicate labels. -/
theorem nodup_colWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    (colWord ha' S).Nodup := by
  rw [colWord, List.nodup_ofFn]
  exact fun _ _ h ↦ colCell_injective ha' (S.injective h)

/-- `rowWord ha' S ++ colTailWord ha' S` has no duplicate labels. -/
theorem nodup_rowWord_append_colTailWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    (rowWord ha' S ++ colTailWord ha' S).Nodup := by
  refine List.nodup_append.mpr ⟨nodup_rowWord ha' S, ?_, ?_⟩
  · rw [colTailWord, List.nodup_ofFn]
    intro i₁ i₂ h
    ext; exact Nat.succ.inj (Fin.mk.inj (colCell_injective ha' (S.injective h)))
  · intro x hx y hy hxy
    rw [rowWord, List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
    rw [colTailWord, List.mem_ofFn] at hy; rcases hy with ⟨i, rfl⟩
    have hc := congrArg (fun c : ↥(hookDiagram a' ℓ').cells ↦ (c : ℕ × ℕ).1) (S.injective hxy)
    simp at hc

/-- `rowInv ha' S` agrees with `wordRowInv (rowWord ha' S)`. -/
theorem rowInv_eq_wordRowInv_rowWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    rowInv ha' S = wordRowInv (rowWord ha' S) := by
  ext ⟨t, r⟩; rw [mem_rowInv_iff, mem_wordRowInv_iff]
  refine ⟨fun ⟨hlt, j₁, j₂, hj, h1, h2⟩ ↦ ⟨⟨j₁.1, by simp [j₁.2]⟩, ⟨j₂.1, by simp [j₂.2]⟩, hj,
      hlt, by simpa [getElem_rowWord] using h1, by simpa [getElem_rowWord] using h2⟩,
    fun ⟨i, j, hij, hlt, hi, hj⟩ ↦ ⟨hlt, ⟨i.1, by simpa using i.2⟩, ⟨j.1, by simpa using j.2⟩, hij,
      by simpa [getElem_rowWord] using hi, by simpa [getElem_rowWord] using hj⟩⟩

/-- `rowInvCount ha' S r` agrees with `wordRowInvCount (rowWord ha' S) r`. -/
theorem rowInvCount_eq_wordRowInvCount_rowWord {a' ℓ' : ℕ} (ha' : 1 ≤ a')
    (S : HookFilling a' ℓ') (r : Fin (a' + ℓ')) :
    rowInvCount ha' S r = wordRowInvCount (rowWord ha' S) r := by
  rw [rowInvCount_def, wordRowInvCount_def, rowInv_eq_wordRowInv_rowWord]

/-- `colInv ha' S` agrees with `wordColInv (colWord ha' S)`. -/
theorem colInv_eq_wordColInv_colWord {a' ℓ' : ℕ} (ha' : 1 ≤ a') (S : HookFilling a' ℓ') :
    colInv ha' S = wordColInv (colWord ha' S) := by
  ext ⟨d, c⟩; rw [mem_colInv_iff, mem_wordColInv_iff]
  refine ⟨fun ⟨hlt, i₁, i₂, hi, h1, h2⟩ ↦ ⟨⟨i₁.1, by simp [i₁.2]⟩, ⟨i₂.1, by simp [i₂.2]⟩, hi,
      hlt, by simpa [getElem_colWord] using h1, by simpa [getElem_colWord] using h2⟩,
    fun ⟨i, j, hij, hlt, hi, hj⟩ ↦ ⟨hlt, ⟨i.1, by simpa using i.2⟩, ⟨j.1, by simpa using j.2⟩, hij,
      by simpa [getElem_colWord] using hi, by simpa [getElem_colWord] using hj⟩⟩

/-- `colInvCount ha' S d` agrees with `wordColInvCount (colWord ha' S) d`. -/
theorem colInvCount_eq_wordColInvCount_colWord {a' ℓ' : ℕ} (ha' : 1 ≤ a')
    (S : HookFilling a' ℓ') (d : Fin (a' + ℓ')) :
    colInvCount ha' S d = wordColInvCount (colWord ha' S) d := by
  rw [colInvCount_def, wordColInvCount_def, colInv_eq_wordColInv_colWord]

private lemma mem_of_nodup_length_eq_fin {n : ℕ} {l : List (Fin n)} (hnodup : l.Nodup)
    (hlen : l.length = n) (k : Fin n) : k ∈ l := by
  have hcard : l.toFinset.card = Fintype.card (Fin n) := by
    rw [List.toFinset_card_of_nodup hnodup, hlen, Fintype.card_fin]
  exact List.mem_toFinset.mp (Finset.eq_univ_of_card l.toFinset hcard ▸ Finset.mem_univ k)

/-- Computable construction of a `HookFilling a' ℓ'` from its row word `rowList` of length `a'`
and positive-row column word `colTail` of length `ℓ'` when `(rowList ++ colTail).Nodup`. -/
def hookFillingOfWords {a' ℓ' : ℕ} (ha' : 1 ≤ a')
    (rowList colTail : List (Fin (a' + ℓ')))
    (hrow : rowList.length = a') (hcol : colTail.length = ℓ')
    (hnodup : (rowList ++ colTail).Nodup) : HookFilling a' ℓ' :=
  let toF : ↥(hookDiagram a' ℓ').cells → Fin (a' + ℓ') := fun c ↦
    if hc : (c : ℕ × ℕ).1 = 0 then
      rowList[(c : ℕ × ℕ).2]'(by
        rcases (mem_hookDiagram_iff ha').mp ((YoungDiagram.mem_cells _).mp c.2) with
          ⟨_, hj⟩ | ⟨hj, _⟩ <;> omega)
    else
      colTail[(c : ℕ × ℕ).1 - 1]'(by
        rcases (mem_hookDiagram_iff ha').mp ((YoungDiagram.mem_cells _).mp c.2) with
          ⟨h1, _⟩ | ⟨_, hi⟩
        · exact absurd h1 hc
        · omega)
  let invF : Fin (a' + ℓ') → ↥(hookDiagram a' ℓ').cells := fun k ↦
    if hk : k ∈ rowList then
      rowCell ha' ⟨List.idxOf k rowList, (List.idxOf_lt_length_of_mem hk).trans_eq hrow⟩
    else
      have hmem_all := mem_of_nodup_length_eq_fin hnodup (by rw [List.length_append, hrow, hcol]) k
      have hk_col : k ∈ colTail := (List.mem_append.mp hmem_all).resolve_left hk
      colCell ha' ⟨List.idxOf k colTail + 1,
        Nat.succ_lt_succ ((List.idxOf_lt_length_of_mem hk_col).trans_eq hcol)⟩
  have hleft : Function.LeftInverse invF toF := fun ⟨⟨i, j⟩, hc⟩ ↦ by
    have hmem := (mem_hookDiagram_iff ha').mp ((YoungDiagram.mem_cells _).mp hc)
    obtain ⟨hnodup_row, hnodup_col, hdisj⟩ := List.nodup_append.mp hnodup
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hj : j < rowList.length := by rcases hmem with ⟨_, hj⟩ | ⟨rfl, _⟩ <;> omega
      have hmem_r : rowList[j] ∈ rowList := List.getElem_mem hj
      have hidx : List.idxOf rowList[j] rowList = j := List.Nodup.idxOf_getElem hnodup_row j hj
      dsimp only [toF, invF]
      apply Subtype.ext; simp [hmem_r, hidx]
    · have hj0 : j = 0 := by rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      subst hj0; have hi_ne : i ≠ 0 := by omega
      have hi1 : i - 1 < colTail.length := by rcases hmem with ⟨h1, _⟩ | ⟨_, hi'⟩ <;> omega
      have hmem_c : colTail[i - 1] ∈ colTail := List.getElem_mem hi1
      have hnot_r : colTail[i - 1] ∉ rowList := fun hr ↦ hdisj _ hr _ hmem_c rfl
      have hidx : List.idxOf colTail[i - 1] colTail = i - 1 :=
        List.Nodup.idxOf_getElem hnodup_col (i - 1) hi1
      dsimp only [toF, invF]
      apply Subtype.ext; simp [hi_ne, hnot_r, hidx]; omega
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := by
      have hbij : Function.Bijective toF :=
        (Fintype.bijective_iff_injective_and_card toF).mpr ⟨hleft.injective, by
          rw [Fintype.card_coe, ← YoungDiagram.card, card_hookDiagram ha', Fintype.card_fin]⟩
      intro k; obtain ⟨c, rfl⟩ := hbij.2 k; rw [hleft c] }

@[simp, grind =] theorem hookFillingOfWords_rowCell {a' ℓ' : ℕ} (ha' : 1 ≤ a')
    (rowList colTail : List (Fin (a' + ℓ')))
    (hrow : rowList.length = a') (hcol : colTail.length = ℓ')
    (hnodup : (rowList ++ colTail).Nodup) (j : Fin a') :
    hookFillingOfWords ha' rowList colTail hrow hcol hnodup (rowCell ha' j) =
      rowList[j.1]'(j.2.trans_eq hrow.symm) := by
  simp [hookFillingOfWords]

@[simp, grind =] theorem hookFillingOfWords_colCell_succ {a' ℓ' : ℕ} (ha' : 1 ≤ a')
    (rowList colTail : List (Fin (a' + ℓ')))
    (hrow : rowList.length = a') (hcol : colTail.length = ℓ')
    (hnodup : (rowList ++ colTail).Nodup) (i : ℕ) (hi : i + 1 < ℓ' + 1) :
    hookFillingOfWords ha' rowList colTail hrow hcol hnodup (colCell ha' ⟨i + 1, hi⟩) =
      colTail[i]'(by omega) := by
  simp [hookFillingOfWords]

@[simp, grind =] theorem rowWord_hookFillingOfWords {a' ℓ' : ℕ} (ha' : 1 ≤ a')
    (rowList colTail : List (Fin (a' + ℓ')))
    (hrow : rowList.length = a') (hcol : colTail.length = ℓ')
    (hnodup : (rowList ++ colTail).Nodup) :
    rowWord ha' (hookFillingOfWords ha' rowList colTail hrow hcol hnodup) = rowList := by
  apply List.ext_getElem
  · simp [hrow]
  · intro j hj1 hj2; rw [getElem_rowWord]; simp

@[simp, grind =] theorem colTailWord_hookFillingOfWords {a' ℓ' : ℕ} (ha' : 1 ≤ a')
    (rowList colTail : List (Fin (a' + ℓ')))
    (hrow : rowList.length = a') (hcol : colTail.length = ℓ')
    (hnodup : (rowList ++ colTail).Nodup) :
    colTailWord ha' (hookFillingOfWords ha' rowList colTail hrow hcol hnodup) = colTail := by
  apply List.ext_getElem
  · simp [hcol]
  · intro i hi1 hi2; rw [getElem_colTailWord]; simp

theorem colWord_hookFillingOfWords {a' ℓ' : ℕ} (ha' : 1 ≤ a')
    (rowList colTail : List (Fin (a' + ℓ')))
    (hrow : rowList.length = a') (hcol : colTail.length = ℓ')
    (hnodup : (rowList ++ colTail).Nodup) :
    colWord ha' (hookFillingOfWords ha' rowList colTail hrow hcol hnodup) =
      rowList[0]'(by omega) :: colTail := by
  rw [colWord_eq_cons_colTailWord, colCell_zero_eq_rowCell_zero,
    hookFillingOfWords_rowCell, colTailWord_hookFillingOfWords]

/-- Row word of `bumpFilling ha hℓ S` equals `(rowTailWord _ S).map (finCongr _)`. -/
theorem rowWord_bumpFilling {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) (S : HookFilling a (ℓ - 1)) :
    rowWord (by omega) (bumpFilling ha hℓ S) =
      (rowTailWord (by omega) S).map (finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ)) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2; rw [getElem_rowWord]; simp [rowTailWord]

/-- Positive-row column word of `bumpFilling ha hℓ S` equals `(colWord _ S).map (finCongr _)`. -/
theorem colTailWord_bumpFilling {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : HookFilling a (ℓ - 1)) :
    colTailWord (by omega) (bumpFilling ha hℓ S) =
      (colWord (by omega) S).map (finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2; rw [getElem_colTailWord]; simp [getElem_colWord]

/-- Pivot label $u = S_{0, 0}$ transported to `Fin ((a - 1) + ℓ)`. -/
def bumpPivotU {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) (S : HookFilling a (ℓ - 1)) :
    Fin ((a - 1) + ℓ) :=
  finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ) (S (rowCell (by omega) ⟨0, by omega⟩))

theorem bumpPivotU_def {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) (S : HookFilling a (ℓ - 1)) :
    bumpPivotU ha hℓ S =
      finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ) (S (rowCell (by omega) ⟨0, by omega⟩)) := by
  rfl

theorem map_rowWord_eq_cons_bumpFilling {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : HookFilling a (ℓ - 1)) :
    (rowWord (by omega) S).map (finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ)) =
      bumpPivotU ha hℓ S :: rowWord (by omega) (bumpFilling ha hℓ S) := by
  rw [rowWord_eq_cons_rowTailWord (by omega : 1 ≤ a) S, List.map_cons, rowWord_bumpFilling]; rfl

end WordExtraction

end Papers.arxiv_2203_15146
