module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "$\mu$-Hankel Operators on
   Compact Abelian Groups", arXiv:2208.06215, https://arxiv.org/abs/2208.06215. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2208_06215.Boundedness
public import Papers.arxiv_2208_06215.CircleBridge
public import Papers.arxiv_2208_06215.NonUnimodularSupercritical

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Section 4: $\nu$-Hankel Operators (`eq:nu`, Remark 2, and `Bdd:nu`)

This module formalizes Section 4 (`arXiv:2208.06215v1`, `main.tex:654-725`) on compact Abelian
groups $G$ whose Pontryagin dual $\widehat{G}$ carries a translation-invariant total order,
under standard Lean axioms:

1. **Dual Hankel equation (`eq:nu`)**: `IsNuHankelEq ν B`
   ($S_{\overline{\chi}}^* B = \nu(\chi) B S_\chi$ for all $\chi \in \widehat{G}_+$),
   `isNuHankelEq_of_isNuHankel` (without nonvanishing), `isNuHankel_of_isNuHankelEq` (assuming
   $\forall \chi,\, \nu(\chi) \ne 0$), and the equivalence `thm_eq_nu`.
2. **Remark 2 corollaries**: explicit $(\mu;\nu)$-Hankel subcritical and supercritical structure
   theorems (`remark2_muNu_subcritical`, `remark2_muNu_supercritical`,
   `remark2_muNu_supercritical_sufficiency`), together with the direct $\nu$-Hankel analogs of
   `thm3` and `thm4` (`remark2_nu_supercritical` for $|\nu(\chi_1)| > 1$, and
   `remark2_nu_subcritical` / `remark2_nu_subcritical_sufficiency` for $0 < |\nu(\chi_1)| < 1$).
3. **Boundedness theorem `Bdd:nu` Case-1 erratum and repair**:
   - `thmBddNu_literal_counterexample`: on `Circle`, $\nu(\chi) = \mathbf{1}_{\chi = 1}$,
     $a \equiv 1$, and $B = 0$ satisfy `IsSemiCharacter ν`, `Memℓp ν 2`, and `IsNuHankel ν a B`
     while $\nu(\chi_1) = 0$ and $a \notin \ell^2(\widehat{\mathbb{T}}_+ \setminus \{1\})$.
   - `thmBddNu_iff`, `thmBddNu_extend`, `thmBddNu_unique`, and `thmBddNu_repaired`: assuming
     `ν (posCharOfLeast hχ₁) ≠ 0`, a $\nu$-Hankel operator with $\nu \in \ell^2(\widehat{G}_+)$
     extends uniquely to a bounded operator $H^2(G) \to H^2_-(G)$ iff
     $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$, with the sharper norm bound
     $\|B\| \le \|\nu\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}
     \|a\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace Filter
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Dual Generalized Hankel Equation (`eq:nu`) -/

section NuHankelEquation

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- **Dual Hankel equation** (`eq:nu`): a bounded operator $B : H^2(G) \to H^2_-(G)$ satisfies
$S_{\overline{\chi}}^* B = \nu(\chi) B S_\chi$ for every $\chi \in \widehat{G}_+$. -/
def IsNuHankelEq (ν : positiveCone G → ℂ) (B : HardySpace G →L[ℂ] NegHardySpace G) : Prop :=
  ∀ χ : positiveCone G,
    ContinuousLinearMap.adjoint (negShift χ) ∘L B = ν χ • (B ∘L posShift χ)

/-- Definitional unfolding of `IsNuHankelEq`. -/
theorem isNuHankelEq_def (ν : positiveCone G → ℂ)
    (B : HardySpace G →L[ℂ] NegHardySpace G) :
    IsNuHankelEq ν B ↔
      ∀ χ : positiveCone G,
        ContinuousLinearMap.adjoint (negShift χ) ∘L B = ν χ • (B ∘L posShift χ) := by
  rfl

/-- Characterization of `IsNuHankelEq`. -/
@[simp]
theorem isNuHankelEq_iff (ν : positiveCone G → ℂ)
    (B : HardySpace G →L[ℂ] NegHardySpace G) :
    IsNuHankelEq ν B ↔
      ∀ χ : positiveCone G,
        ContinuousLinearMap.adjoint (negShift χ) ∘L B = ν χ • (B ∘L posShift χ) := by
  rfl

/-- Characterization of `IsNuHankelEq` in terms of `projMinus G` and `bilateralShift`. -/
theorem isNuHankelEq_iff_projMinus (ν : positiveCone G → ℂ)
    (B : HardySpace G →L[ℂ] NegHardySpace G) :
    IsNuHankelEq ν B ↔
      ∀ χ : positiveCone G,
        projMinus G ∘L bilateralShift χ.1 ∘L (negHardySubmodule G).subtypeL ∘L B =
          ν χ • (B ∘L posShift χ) := by
  simp only [isNuHankelEq_def, adjoint_negShift, ContinuousLinearMap.comp_assoc]

/-- Forward implication of Theorem `eq:nu`: every bounded $\nu$-Hankel operator with generalized
semicharacter $\nu$ satisfies `IsNuHankelEq ν B` (without nonvanishing assumptions on $\nu$). -/
theorem isNuHankelEq_of_isNuHankel {ν : positiveCone G → ℂ} (hν : IsSemiCharacter ν)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {B : HardySpace G →L[ℂ] NegHardySpace G}
    (hB : IsNuHankel ν a B) :
    IsNuHankelEq ν B := by
  rw [isNuHankelEq_iff]
  intro χ
  refine (hardyBasis G).ext_inner_apply (negHardyBasis G) fun ξ η ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    negShift_negHardyBasis]
  have hshift :
      (⟨χ.1 * ξ.1,
        lt_of_lt_of_le ξ.2 (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ.2))⟩ :
          {ζ : PontryaginDual G // 1 < ζ}) = posConeMulStrict χ ξ :=
    Subtype.ext (by simp)
  rw [hshift, (isNuHankel_iff ν a B).mp hB η (posConeMulStrict χ ξ),
    posConeStrictToPos_posConeMulStrict, hν.map_mul]
  rw [smul_apply, ContinuousLinearMap.comp_apply, posShift_hardyBasis, inner_smul_right,
    (isNuHankel_iff ν a B).mp hB (χ * η) ξ]
  have hmul : posConeMulStrict η (posConeMulStrict χ ξ) = posConeMulStrict (χ * η) ξ := by
    refine Subtype.ext ?_
    simp only [coe_posConeMulStrict, Submonoid.coe_mul]
    ac_rfl
  rw [hmul, mul_assoc]

/-- Converse implication of Theorem `eq:nu`: when $\nu$ never vanishes on `positiveCone G`,
every bounded operator satisfying `IsNuHankelEq ν B` is $\nu$-Hankel with symbol
$a(\xi) = \nu(\xi)^{-1} \langle \overline{\xi}, B \chi_0 \rangle$. -/
theorem isNuHankel_of_isNuHankelEq {ν : positiveCone G → ℂ} (hν : IsSemiCharacter ν)
    (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0)
    {B : HardySpace G →L[ℂ] NegHardySpace G} (hEq : IsNuHankelEq ν B) :
    IsNuHankel ν
      (fun ξ ↦ (ν (posConeStrictToPos ξ))⁻¹ * ⟪negHardyBasis G ξ, B (hardyBasis G 1)⟫_ℂ) B := by
  rw [isNuHankel_iff]
  intro χ ξ
  have hpos : hardyBasis G χ = posShift χ (hardyBasis G 1) := by
    rw [posShift_hardyBasis, mul_one]
  have hstep := congrArg (fun T : HardySpace G →L[ℂ] NegHardySpace G ↦ T (hardyBasis G 1))
    ((isNuHankelEq_iff ν B).mp hEq χ)
  rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hpos]
    at hstep
  have hBχ : B (hardyBasis G χ) =
      (ν χ)⁻¹ • ContinuousLinearMap.adjoint (negShift χ) (B (hardyBasis G 1)) := by
    rw [hstep, smul_smul, inv_mul_cancel₀ (hν_ne χ), one_smul]
  have hshift :
      (⟨χ.1 * ξ.1,
        lt_of_lt_of_le ξ.2 (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ.2))⟩ :
          {ζ : PontryaginDual G // 1 < ζ}) = posConeMulStrict χ ξ :=
    Subtype.ext (by simp)
  have hinner : ⟪negHardyBasis G ξ, B (hardyBasis G χ)⟫_ℂ =
      (ν χ)⁻¹ * ⟪negHardyBasis G (posConeMulStrict χ ξ), B (hardyBasis G 1)⟫_ℂ := by
    rw [hBχ, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      negShift_negHardyBasis, hshift]
  rw [hinner, posConeStrictToPos_posConeMulStrict, hν.map_mul, mul_inv]
  have hξ_ne : ν (posConeStrictToPos ξ) ≠ 0 := hν_ne (posConeStrictToPos ξ)
  calc (ν χ)⁻¹ * ⟪negHardyBasis G (posConeMulStrict χ ξ), B (hardyBasis G 1)⟫_ℂ
      = (ν (posConeStrictToPos ξ) * (ν (posConeStrictToPos ξ))⁻¹) *
          ((ν χ)⁻¹ * ⟪negHardyBasis G (posConeMulStrict χ ξ), B (hardyBasis G 1)⟫_ℂ) := by
          rw [mul_inv_cancel₀ hξ_ne, one_mul]
    _ = ν (posConeStrictToPos ξ) *
          (((ν χ)⁻¹ * (ν (posConeStrictToPos ξ))⁻¹) *
            ⟪negHardyBasis G (posConeMulStrict χ ξ), B (hardyBasis G 1)⟫_ℂ) := by ring

/-- **Theorem `eq:nu`**: for a nonvanishing generalized semicharacter $\nu$, a bounded operator
$B : H^2(G) \to H^2_-(G)$ is $\nu$-Hankel for some symbol $a$ iff it satisfies
$S_{\overline{\chi}}^* B = \nu(\chi) B S_\chi$ for all $\chi \in \widehat{G}_+$. -/
theorem thm_eq_nu {ν : positiveCone G → ℂ} (hν : IsSemiCharacter ν)
    (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0) (B : HardySpace G →L[ℂ] NegHardySpace G) :
    (∃ a : {ξ : PontryaginDual G // 1 < ξ} → ℂ, IsNuHankel ν a B) ↔ IsNuHankelEq ν B :=
  ⟨fun ⟨_, hB⟩ ↦ isNuHankelEq_of_isNuHankel hν hB,
    fun hEq ↦ ⟨_, isNuHankel_of_isNuHankelEq hν hν_ne hEq⟩⟩

end NuHankelEquation

/-! ### 2. Remark 2: $(\mu;\nu)$-Hankel and $\nu$-Hankel Structure Corollaries -/

private lemma mu_div_nu_mul_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [LinearOrder (PontryaginDual G)] [IsOrderedMonoid (PontryaginDual G)]
    (μ ν : positiveCone G → ℂ) (hν : IsSemiCharacter ν) (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ) (n : ℕ) (χ : positiveCone G) :
    (μ (posCharOfLeast hχ₁ ^ n * χ) / ν (posCharOfLeast hχ₁ ^ n * χ)) *
        (a (posConeMulStrict χ (strictPosPow hχ₁ n)) *
          ν (posConeStrictToPos (posConeMulStrict χ (strictPosPow hχ₁ n)))) =
      μ (posCharOfLeast hχ₁ ^ n * χ) * ν (posCharOfLeast hχ₁) *
        a (posConeMulStrict χ (strictPosPow hχ₁ n)) := by
  have hmul : posConeStrictToPos (posConeMulStrict χ (strictPosPow hχ₁ n)) =
      (posCharOfLeast hχ₁ ^ n * χ) * posCharOfLeast hχ₁ := by
    ext
    simp only [coe_posConeStrictToPos, coe_posConeMulStrict, coe_strictPosPow,
      Submonoid.coe_mul, SubmonoidClass.coe_pow, coe_posCharOfLeast, pow_succ]
    ac_rfl
  rw [hmul, hν.map_mul (posCharOfLeast hχ₁ ^ n * χ) (posCharOfLeast hχ₁)]
  have hne : ν (posCharOfLeast hχ₁ ^ n * χ) ≠ 0 := hν_ne _
  field_simp [hne]

section Remark2

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

private lemma opNorm_negShift_adjoint_le_one (χ : positiveCone G) :
    ‖ContinuousLinearMap.adjoint (negShift χ)‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, (isometry_negShift χ).norm_map_of_map_zero (map_zero _)]

/-- **Remark 2 (`(\mu;\nu)`-Hankel subcritical corollary)**: when $\nu$ is nonvanishing and
$0 < |\mu(\chi_1)/\nu(\chi_1)| < 1$, a bounded $(\mu;\nu)$-Hankel operator $A$ admits the
subcritical nuclear rank-one expansion from `thm3_necessity`. -/
theorem remark2_muNu_subcritical {μ ν : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hν : IsSemiCharacter ν) (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : IsMuNuHankel μ ν a A)
    (hq0 : 0 < ‖μ (posCharOfLeast hχ₁) / ν (posCharOfLeast hχ₁)‖)
    (hq1 : ‖μ (posCharOfLeast hχ₁) / ν (posCharOfLeast hχ₁)‖ < 1) :
    let q : ℂ := μ (posCharOfLeast hχ₁) / ν (posCharOfLeast hχ₁)
    let φ : ℕ → NegHardySpace G :=
      fun n ↦ (ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁)) ^ n)
        (A (hardyBasis G 1))
    HasSum
        (fun n : ℕ ↦
          q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (posCharOfLeast hχ₁ ^ n)))
        A ∧
      (∀ n : ℕ, ‖φ n‖ ≤ ‖φ 0‖) ∧
      (∀ (n : ℕ) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, φ n⟫_ℂ =
          a (posConeMulStrict (posCharOfLeast hχ₁ ^ n) ξ) *
            ν (posConeStrictToPos (posConeMulStrict (posCharOfLeast hχ₁ ^ n) ξ))) ∧
      (∀ f ∈ (hardySpanLeast (posCharOfLeast hχ₁))ᗮ, A f = 0) ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖A‖ ≤ ‖A (hardyBasis G 1)‖ / (1 - ‖q‖) := by
  have hdiv : IsSemiCharacter (fun χ ↦ μ χ / ν χ) := isSemiCharacter_div hμ hν hν_ne
  have hmu : IsMuHankel (fun χ ↦ μ χ / ν χ) (fun ξ ↦ a ξ * ν (posConeStrictToPos ξ)) A :=
    (isMuNuHankel_iff_isMuHankel_div hν hν_ne).mp hA
  simpa using thm3_necessity hdiv hχ₁ hmu hq0 hq1

/-- **Remark 2 (`(\mu;\nu)`-Hankel supercritical corollary)**: when $\nu$ is nonvanishing and
$|\mu(\chi_1)/\nu(\chi_1)| > 1$, a bounded $(\mu;\nu)$-Hankel operator $A$ admits the
supercritical nuclear rank-one expansion from `thm4_necessity` and has symbol supported on
$\{\chi_1^n : n \ge 1\}$. -/
theorem remark2_muNu_supercritical {μ ν : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (hν : IsSemiCharacter ν) (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : IsMuNuHankel μ ν a A)
    (hq1 : 1 < ‖μ (posCharOfLeast hχ₁) / ν (posCharOfLeast hχ₁)‖) :
    let q : ℂ := μ (posCharOfLeast hχ₁) / ν (posCharOfLeast hχ₁)
    let ψ : ℕ → HardySpace G :=
      fun n ↦ (ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) ^ n)
        (ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)))
    HasSum
        (fun n : ℕ ↦
          q⁻¹ ^ n •
            InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
        A ∧
      (∀ n : ℕ, ‖ψ n‖ ≤ ‖ψ 0‖) ∧
      (∀ (n : ℕ) (χ : positiveCone G),
        ⟪hardyBasis G χ, ψ n⟫_ℂ =
          star (μ (posCharOfLeast hχ₁ ^ n * χ) * ν (posCharOfLeast hχ₁) *
            a (posConeMulStrict χ (strictPosPow hχ₁ n)))) ∧
      (∀ f : HardySpace G, A f ∈ negHardySpanLeast hχ₁) ∧
      (∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
        ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → a ξ = 0) ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖A‖ ≤ ‖q‖ * ‖ψ 0‖ / (‖q‖ - 1) := by
  have hdiv : IsSemiCharacter (fun χ ↦ μ χ / ν χ) := isSemiCharacter_div hμ hν hν_ne
  have hmu : IsMuHankel (fun χ ↦ μ χ / ν χ) (fun ξ ↦ a ξ * ν (posConeStrictToPos ξ)) A :=
    (isMuNuHankel_iff_isMuHankel_div hν hν_ne).mp hA
  obtain ⟨hsum, hnorm, hcoeff, hmem, hsupp, hnuc, hbd⟩ := thm4_necessity hdiv hχ₁ hmu hq1
  refine ⟨hsum, hnorm, fun n χ ↦ ?_, hmem, fun ξ hξ ↦ ?_, hnuc, hbd⟩
  · rw [hcoeff n χ, mu_div_nu_mul_eq μ ν hν hν_ne hχ₁ a n χ]
  · exact (mul_eq_zero.mp (hsupp ξ hξ)).resolve_right (hν_ne (posConeStrictToPos ξ))

/-- **Remark 2 (`(\mu;\nu)`-Hankel supercritical sufficiency)**: series construction of a nuclear
$(\mu;\nu)$-Hankel operator from `thm4_sufficiency` when $|\mu(\chi_1)/\nu(\chi_1)| > 1$. -/
theorem remark2_muNu_supercritical_sufficiency {μ ν : positiveCone G → ℂ}
    (hμ : IsSemiCharacter μ) (hν : IsSemiCharacter ν) (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (hq1 : 1 < ‖μ (posCharOfLeast hχ₁) / ν (posCharOfLeast hχ₁)‖)
    {ψ : ℕ → HardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖ψ n‖ ≤ M)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    (ha_supp : ∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
      ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → a ξ = 0)
    (h21 : ∀ (n : ℕ) (χ : positiveCone G),
      ⟪hardyBasis G χ, ψ n⟫_ℂ =
        star (μ (posCharOfLeast hχ₁ ^ n * χ) * ν (posCharOfLeast hχ₁) *
          a (posConeMulStrict χ (strictPosPow hχ₁ n)))) :
    let q : ℂ := μ (posCharOfLeast hχ₁) / ν (posCharOfLeast hχ₁)
    let A : HardySpace G →L[ℂ] NegHardySpace G := supercriticalOperator hχ₁ q ψ
    HasSum
        (fun n : ℕ ↦
          q⁻¹ ^ n •
            InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
        A ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      IsMuNuHankel μ ν a A ∧
      (∀ f : HardySpace G, A f ∈ negHardySpanLeast hχ₁) ∧
      ‖A‖ ≤ ‖q‖ * M / (‖q‖ - 1) := by
  have hdiv : IsSemiCharacter (fun χ ↦ μ χ / ν χ) := isSemiCharacter_div hμ hν hν_ne
  have ha_supp' : ∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
      ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → a ξ * ν (posConeStrictToPos ξ) = 0 :=
    fun ξ hξ ↦ by rw [ha_supp ξ hξ, zero_mul]
  have h21' : ∀ (n : ℕ) (χ : positiveCone G),
      ⟪hardyBasis G χ, ψ n⟫_ℂ =
        star ((μ (posCharOfLeast hχ₁ ^ n * χ) / ν (posCharOfLeast hχ₁ ^ n * χ)) *
          (a (posConeMulStrict χ (strictPosPow hχ₁ n)) *
            ν (posConeStrictToPos (posConeMulStrict χ (strictPosPow hχ₁ n))))) := by
    intro n χ
    rw [h21 n χ, mu_div_nu_mul_eq μ ν hν hν_ne hχ₁ a n χ]
  obtain ⟨hsum, hnuc, hmu, hmem, hbd⟩ := thm4_sufficiency hdiv hχ₁ hq1 hM ha_supp' h21'
  exact ⟨hsum, hnuc, (isMuNuHankel_iff_isMuHankel_div hν hν_ne).mpr hmu, hmem, hbd⟩

/-- **Remark 2 (`\nu`-Hankel supercritical analog of `thm3`)**: when $|\nu(\chi_1)| > 1$, every
bounded $\nu$-Hankel operator $B$ (without requiring nonvanishing elsewhere on $\widehat{G}_+$)
is nuclear, vanishes on $H^2(\chi_1)^\perp$, admits the norm-convergent rank-one expansion
$\sum_{n=0}^\infty \nu(\chi_1)^{-n} (\varphi_n \otimes \chi_1^n)$, and satisfies
$\|B\| \le |\nu(\chi_1)| \|\varphi_0\| / (|\nu(\chi_1)| - 1)$. -/
theorem remark2_nu_supercritical {ν : positiveCone G → ℂ} (hν : IsSemiCharacter ν)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {B : HardySpace G →L[ℂ] NegHardySpace G}
    (hB : IsNuHankel ν a B) (hq1 : 1 < ‖ν (posCharOfLeast hχ₁)‖) :
    let q : ℂ := ν (posCharOfLeast hχ₁)
    let φ : ℕ → NegHardySpace G :=
      fun n ↦ (ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁)) ^ n)
        (B (hardyBasis G 1))
    HasSum
        (fun n : ℕ ↦
          q⁻¹ ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (posCharOfLeast hχ₁ ^ n)))
        B ∧
      (∀ n : ℕ, ‖φ n‖ ≤ ‖φ 0‖) ∧
      (∀ (n : ℕ) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, φ n⟫_ℂ =
          ν (posConeStrictToPos (posConeMulStrict (posCharOfLeast hχ₁ ^ n) ξ)) *
            a (posConeMulStrict (posCharOfLeast hχ₁ ^ n) ξ)) ∧
      (∀ f ∈ (hardySpanLeast (posCharOfLeast hχ₁))ᗮ, B f = 0) ∧
      B ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖B‖ ≤ ‖q‖ * ‖φ 0‖ / (‖q‖ - 1) := by
  let χ₁Pos : positiveCone G := posCharOfLeast hχ₁
  let q : ℂ := ν χ₁Pos
  let T : NegHardySpace G →L[ℂ] NegHardySpace G := ContinuousLinearMap.adjoint (negShift χ₁Pos)
  let φ : ℕ → NegHardySpace G := fun n ↦ (T ^ n) (B (hardyBasis G 1))
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq1)
  let Q : NegHardySpace G →L[ℂ] NegHardySpace G := q⁻¹ • T
  have hQ_norm : ‖Q‖ < 1 := by
    calc ‖Q‖ ≤ ‖q⁻¹‖ * ‖T‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖q⁻¹‖ * 1 := by gcongr; exact opNorm_negShift_adjoint_le_one χ₁Pos
      _ < 1 := by rw [mul_one, norm_inv]; exact inv_lt_one_of_one_lt₀ hq1
  have hQB : Q ∘L B = B ∘L posShift χ₁Pos := by
    have hEq := (isNuHankelEq_iff ν B).mp (isNuHankelEq_of_isNuHankel hν hB) χ₁Pos
    have hsm := congrArg (fun S ↦ q⁻¹ • S) hEq
    rwa [← ContinuousLinearMap.smul_comp, smul_smul, inv_mul_cancel₀ hq0, one_smul] at hsm
  obtain ⟨φ₀, hsum₀⟩ := (lemeq1 hχ₁ hQ_norm B).mp hQB
  have hφ₀ : φ₀ = B (hardyBasis G 1) := lemeq1_phi0 hχ₁ hsum₀
  have hQpow (n : ℕ) : (Q ^ n) φ₀ = q⁻¹ ^ n • φ n := by
    induction n with
    | zero => simp [φ, hφ₀]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change q⁻¹ • T (q⁻¹ ^ n • φ n) = q⁻¹ ^ (n + 1) • (T ^ (n + 1)) (B (hardyBasis G 1))
      rw [map_smul, smul_smul, ← pow_succ' q⁻¹ n, ← mul_apply_eq_comp T (T ^ n),
        ← pow_succ' T n]
  have hsum : HasSum
      (fun n : ℕ ↦
        q⁻¹ ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))) B :=
    hsum₀.congr_fun fun n ↦ by rw [hQpow n, map_smul, smul_apply]
  have hnorm : ∀ n : ℕ, ‖φ n‖ ≤ ‖φ 0‖ := fun n ↦ by
    have h0 : φ 0 = B (hardyBasis G 1) := by simp [φ]
    rw [h0]
    induction n with
    | zero => simp [φ]
    | succ n ih =>
      have hsucc : φ (n + 1) = T (φ n) := by dsimp [φ]; rw [pow_succ', mul_apply_eq_comp]
      rw [hsucc]
      calc ‖T (φ n)‖ ≤ ‖T‖ * ‖φ n‖ := T.le_opNorm _
        _ ≤ 1 * ‖B (hardyBasis G 1)‖ :=
            mul_le_mul (opNorm_negShift_adjoint_le_one χ₁Pos) ih (norm_nonneg _) zero_le_one
        _ = ‖B (hardyBasis G 1)‖ := one_mul _
  have hcoeff : ∀ (n : ℕ) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
      ⟪negHardyBasis G ξ, φ n⟫_ℂ =
        ν (posConeStrictToPos (posConeMulStrict (χ₁Pos ^ n) ξ)) *
          a (posConeMulStrict (χ₁Pos ^ n) ξ) := by
    intro n
    induction n with
    | zero =>
      intro ξ
      have h0 : φ 0 = B (hardyBasis G 1) := by simp [φ]
      rw [h0, pow_zero, posConeMulStrict_one, (isNuHankel_iff ν a B).mp hB 1 ξ,
        posConeMulStrict_one]
    | succ n ih =>
      intro ξ
      have hsucc : φ (n + 1) = T (φ n) := by dsimp [φ]; rw [pow_succ', mul_apply_eq_comp]
      rw [hsucc, show T = ContinuousLinearMap.adjoint (negShift χ₁Pos) from rfl,
        ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis]
      let ξ' : {ζ : PontryaginDual G // 1 < ζ} := ⟨χ₁Pos.1 * ξ.1,
        lt_of_lt_of_le ξ.2 (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ₁Pos.2))⟩
      change ⟪negHardyBasis G ξ', φ n⟫_ℂ = _
      rw [ih ξ']
      have hmul : posConeMulStrict (χ₁Pos ^ n) ξ' = posConeMulStrict (χ₁Pos ^ (n + 1)) ξ := by
        ext; simp only [coe_posConeMulStrict, SubmonoidClass.coe_pow, ξ', pow_succ]; ac_rfl
      rw [hmul]
  have hqinv1 : ‖q⁻¹‖ < 1 := by simpa [norm_inv] using inv_lt_one_of_one_lt₀ hq1
  obtain ⟨-, -, hker, hnuc, hbd⟩ := thm3_sufficiency_of_hasSum hχ₁ hqinv1 hnorm hcoeff
    (a := fun ζ ↦ ν (posConeStrictToPos ζ) * a ζ) hsum
  have hbd' : ‖B‖ ≤ ‖q‖ * ‖φ 0‖ / (‖q‖ - 1) := by
    have hq_norm_pos : 0 < ‖q‖ := lt_trans zero_lt_one hq1
    have hq_sub_ne : ‖q‖ - 1 ≠ 0 := by linarith
    refine hbd.trans_eq (by rw [norm_inv]; field_simp [hq_norm_pos.ne', hq_sub_ne])
  exact ⟨hsum, hnorm, hcoeff, hker, hnuc, hbd'⟩

/-- **Remark 2 (`\nu`-Hankel subcritical analog of `thm4`)**: when $\nu$ is nonvanishing and
$0 < |\nu(\chi_1)| < 1$, every bounded $\nu$-Hankel operator $B$ is nuclear, maps $H^2(G)$ into
$H^2(\overline{\chi_1})$, has symbol supported on $\{\chi_1^n : n \ge 1\}$, admits the
norm-convergent rank-one expansion $\sum_{n=0}^\infty \nu(\chi_1)^n (\overline{\chi_1}^{n+1}
\otimes \psi_n)$, and satisfies $\|B\| \le \|\psi_0\| / (1 - |\nu(\chi_1)|)$. -/
theorem remark2_nu_subcritical {ν : positiveCone G → ℂ} (hν : IsSemiCharacter ν)
    (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {B : HardySpace G →L[ℂ] NegHardySpace G}
    (hB : IsNuHankel ν a B)
    (hq0 : 0 < ‖ν (posCharOfLeast hχ₁)‖) (hq1 : ‖ν (posCharOfLeast hχ₁)‖ < 1) :
    let q : ℂ := ν (posCharOfLeast hχ₁)
    let ψ : ℕ → HardySpace G :=
      fun n ↦ (ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) ^ n)
        (ContinuousLinearMap.adjoint B (negHardyBasis G (strictPosPow hχ₁ 0)))
    HasSum
        (fun n : ℕ ↦
          q ^ n •
            InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
        B ∧
      (∀ n : ℕ, ‖ψ n‖ ≤ ‖ψ 0‖) ∧
      (∀ (n : ℕ) (χ : positiveCone G),
        ⟪hardyBasis G χ, ψ n⟫_ℂ =
          star (q * a (posConeMulStrict χ (strictPosPow hχ₁ n)))) ∧
      (∀ f : HardySpace G, B f ∈ negHardySpanLeast hχ₁) ∧
      (∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
        ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → a ξ = 0) ∧
      B ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖B‖ ≤ ‖ψ 0‖ / (1 - ‖q‖) := by
  have hqinv1 : 1 < ‖(1 : ℂ) / ν (posCharOfLeast hχ₁)‖ := by
    rw [norm_div, norm_one]; exact one_lt_one_div hq0 hq1
  obtain ⟨hsum, hnorm, hcoeff, hmem, hsupp, hnuc, hbd⟩ := remark2_muNu_supercritical
    isSemiCharacter_const_one hν hν_ne hχ₁ ((isNuHankel_def ν a B).mp hB) hqinv1
  dsimp only at hsum hnorm hcoeff hbd
  rw [one_div] at hsum hbd
  simp only [inv_inv] at hsum
  have hcoeff' : ∀ n χ,
      ⟪hardyBasis G χ,
        (ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) ^ n)
          (ContinuousLinearMap.adjoint B (negHardyBasis G (strictPosPow hχ₁ 0)))⟫_ℂ =
        star (ν (posCharOfLeast hχ₁) * a (posConeMulStrict χ (strictPosPow hχ₁ n))) :=
    fun n χ ↦ by simpa only [one_mul] using hcoeff n χ
  have hq_sub : 1 - ‖ν (posCharOfLeast hχ₁)‖ ≠ 0 := by linarith
  have hbd' :
      ‖B‖ ≤
        ‖(ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) ^ 0)
            (ContinuousLinearMap.adjoint B (negHardyBasis G (strictPosPow hχ₁ 0)))‖ /
          (1 - ‖ν (posCharOfLeast hχ₁)‖) := by
    refine hbd.trans_eq ?_
    rw [norm_inv]
    field_simp [hq0.ne', hq_sub]
  exact ⟨hsum, hnorm, hcoeff', hmem, hsupp, hnuc, hbd'⟩

/-- **Remark 2 (`\nu`-Hankel subcritical sufficiency)**: series construction of a nuclear
$\nu$-Hankel operator when $\nu$ is nonvanishing and $0 < |\nu(\chi_1)| < 1$. -/
theorem remark2_nu_subcritical_sufficiency {ν : positiveCone G → ℂ} (hν : IsSemiCharacter ν)
    (hν_ne : ∀ χ : positiveCone G, ν χ ≠ 0)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (hq0 : 0 < ‖ν (posCharOfLeast hχ₁)‖) (hq1 : ‖ν (posCharOfLeast hχ₁)‖ < 1)
    {ψ : ℕ → HardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖ψ n‖ ≤ M)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    (ha_supp : ∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
      ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → a ξ = 0)
    (h21 : ∀ (n : ℕ) (χ : positiveCone G),
      ⟪hardyBasis G χ, ψ n⟫_ℂ =
        star (ν (posCharOfLeast hχ₁) * a (posConeMulStrict χ (strictPosPow hχ₁ n)))) :
    let q : ℂ := ν (posCharOfLeast hχ₁)
    let B : HardySpace G →L[ℂ] NegHardySpace G := supercriticalOperator hχ₁ q⁻¹ ψ
    HasSum
        (fun n : ℕ ↦
          q ^ n •
            InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
        B ∧
      B ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      IsNuHankel ν a B ∧
      (∀ f : HardySpace G, B f ∈ negHardySpanLeast hχ₁) ∧
      ‖B‖ ≤ M / (1 - ‖q‖) := by
  have hqinv1 : 1 < ‖(1 : ℂ) / ν (posCharOfLeast hχ₁)‖ := by
    rw [norm_div, norm_one]; exact one_lt_one_div hq0 hq1
  have h21' : ∀ n χ, ⟪hardyBasis G χ, ψ n⟫_ℂ =
      star ((1 : ℂ) * ν (posCharOfLeast hχ₁) *
        a (posConeMulStrict χ (strictPosPow hχ₁ n))) := fun n χ ↦ by
    simpa only [one_mul] using h21 n χ
  obtain ⟨hsum, hnuc, hhank, hmem, hbd⟩ :=
    remark2_muNu_supercritical_sufficiency isSemiCharacter_const_one hν hν_ne hχ₁ hqinv1 hM
      ha_supp h21'
  rw [one_div] at hsum hnuc hhank hmem hbd
  simp only [inv_inv] at hsum
  have hq_sub : 1 - ‖ν (posCharOfLeast hχ₁)‖ ≠ 0 := by linarith
  have hbd' : ‖supercriticalOperator hχ₁ (ν (posCharOfLeast hχ₁))⁻¹ ψ‖ ≤
      M / (1 - ‖ν (posCharOfLeast hχ₁)‖) := by
    refine hbd.trans_eq ?_
    rw [norm_inv]
    field_simp [hq0.ne', hq_sub]
  exact ⟨hsum, hnuc, (isNuHankel_def ν a _).mpr hhank, hmem, hbd'⟩

end Remark2

/-! ### 3. Theorem `Bdd:nu`: Case-1 Erratum Counterexample and Repaired Theorem -/

section BddNuErratum

section CircleCounterexample

open scoped Papers.arxiv_2208_06215

private lemma mul_eq_one_iff_of_positiveCone {G : Type*} [CommGroup G] [TopologicalSpace G]
    [LinearOrder (PontryaginDual G)] [IsOrderedMonoid (PontryaginDual G)]
    (χ ψ : positiveCone G) :
    χ * ψ = 1 ↔ χ = 1 ∧ ψ = 1 := by
  constructor
  · intro h
    have hχ1 : 1 ≤ χ.1 := (mem_positiveCone_iff G _).mp χ.2
    have hψ1 : 1 ≤ ψ.1 := (mem_positiveCone_iff G _).mp ψ.2
    have hval : χ.1 * ψ.1 = 1 := congrArg Subtype.val h
    have hχ_le : χ.1 ≤ 1 := by
      calc χ.1 ≤ χ.1 * ψ.1 := le_mul_of_one_le_right' hψ1
        _ = 1 := hval
    have hχ_eq : χ = 1 := Subtype.ext (le_antisymm hχ_le hχ1)
    subst hχ_eq
    simpa using h
  · rintro ⟨rfl, rfl⟩
    exact mul_one 1

private lemma isSemiCharacter_indicator_one {G : Type*} [CommGroup G] [TopologicalSpace G]
    [LinearOrder (PontryaginDual G)] [IsOrderedMonoid (PontryaginDual G)] :
    IsSemiCharacter (fun χ : positiveCone G ↦ if χ = 1 then (1 : ℂ) else 0) := by
  classical
  refine (isSemiCharacter_iff _).mpr ⟨ite_eq_left_iff.mpr fun h ↦ absurd rfl h, fun χ ψ ↦ ?_⟩
  by_cases hχ : χ = 1 <;> by_cases hψ : ψ = 1
  · subst hχ hψ; simp
  · simp [hχ, hψ]
  · simp [hχ, hψ]
  · have hmul : χ * ψ ≠ 1 := fun h ↦ hχ ((mul_eq_one_iff_of_positiveCone χ ψ).mp h).1
    simp [hχ, hψ, hmul]

/-- **Case-1 erratum counterexample for literal Theorem `Bdd:nu`** (`main.tex:694-700`):
without assuming $\nu(\chi_1) \ne 0$, the literal $\ell^2$ necessity fails. On `Circle` with the
standard integer dual order, $\nu(\chi) := \mathbf{1}_{\chi = 1}$ is a generalized semicharacter
in $\ell^2(\widehat{\mathbb{T}}_+)$ with $\nu(\chi_1) = 0$, and $B = 0$ is $\nu$-Hankel with
constant symbol $a \equiv 1$, yet $a \notin \ell^2(\widehat{\mathbb{T}}_+ \setminus \{1\})$. -/
theorem thmBddNu_literal_counterexample :
    let ν : positiveCone Circle → ℂ := fun χ ↦ if χ = 1 then 1 else 0
    let a : {ξ : PontryaginDual Circle // 1 < ξ} → ℂ := fun _ ↦ 1
    let B : HardySpace Circle →L[ℂ] NegHardySpace Circle := 0
    IsSemiCharacter ν ∧
      Memℓp ν 2 ∧
      IsNuHankel ν a B ∧
      ν (posCharOfLeast zpowHom_one_isLeast_strictPosCone) = 0 ∧
      ¬ Memℓp a 2 := by
  classical
  dsimp only
  let ν : positiveCone Circle → ℂ := fun χ ↦ if χ = 1 then 1 else 0
  let a : {ξ : PontryaginDual Circle // 1 < ξ} → ℂ := fun _ ↦ 1
  let B : HardySpace Circle →L[ℂ] NegHardySpace Circle := 0
  have hν_semi : IsSemiCharacter ν := isSemiCharacter_indicator_one
  have hν_l2 : Memℓp ν 2 := by
    refine memℓp_gen ?_
    have hsupp : ∀ χ : positiveCone Circle, χ ∉ ({1} : Finset (positiveCone Circle)) →
        ‖ν χ‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      intro χ hχ
      rw [Finset.mem_singleton] at hχ
      simp [ν, hχ]
    exact summable_of_ne_finset_zero hsupp
  have hν_least : ν (posCharOfLeast zpowHom_one_isLeast_strictPosCone) = 0 := by
    have hne : posCharOfLeast zpowHom_one_isLeast_strictPosCone ≠ (1 : positiveCone Circle) :=
      fun h ↦ (one_lt_of_isLeast zpowHom_one_isLeast_strictPosCone).ne'
        (by simpa using congrArg Subtype.val h)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have hB : IsNuHankel ν a B := by
    rw [isNuHankel_iff]
    intro χ ξ
    have hne : posConeStrictToPos ξ ≠ (1 : positiveCone Circle) :=
      fun h ↦ ξ.2.ne' (by simpa using congrArg Subtype.val h)
    simp [B, ν, hne]
  have ha_not : ¬ Memℓp a 2 := by
    intro ha
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hs : Summable (fun ξ : {ξ : PontryaginDual Circle // 1 < ξ} ↦ ‖a ξ‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ha.summable hp
    have hnat : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
      (hs.comp_injective circleStrictChar_injective).congr fun _ ↦ by simp [a]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnat.tendsto_atTop_zero)
  exact ⟨hν_semi, hν_l2, hB, hν_least, ha_not⟩

end CircleCounterexample

section PosConeNuHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

private lemma summable_norm_sq_of_memℓp_nu {ι : Type*} {f : ι → ℂ} (hf : Memℓp f 2) :
    Summable (fun i ↦ ‖f i‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf.summable hp

private lemma tsum_norm_sq_eq_lp_norm_sq_nu {ι : Type*} {f : ι → ℂ} (hf : Memℓp f 2) :
    (∑' i : ι, ‖f i‖ ^ 2) = ‖(⟨f, hf⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) hp (⟨f, hf⟩ : lp (fun _ : ι ↦ ℂ) 2)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.symm

/-- `posConeStrictToPos` is injective from `{ξ : PontryaginDual G // 1 < ξ}` to
`positiveCone G`. -/
theorem posConeStrictToPos_injective :
    Function.Injective (posConeStrictToPos (G := G)) := fun _ _ h ↦
  Subtype.ext (by simpa only [coe_posConeStrictToPos] using congrArg Subtype.val h)

/-- Restricting an $\ell^2(\widehat{G}_+)$ function $\nu$ to $\{ \xi \in \widehat{G} : \xi > 1 \}$
preserves $\ell^2$ membership. -/
theorem memℓp_posConeStrictToPos {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2) :
    Memℓp (fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ)) 2 := by
  refine memℓp_gen ?_
  have hs := (summable_norm_sq_of_memℓp_nu hν2).comp_injective posConeStrictToPos_injective
  simp only [Function.comp_def] at hs
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs

/-- Equivalence between `positiveCone G` and `{ξ : PontryaginDual G // 1 < ξ}` induced by right
multiplication by the least strictly positive character `χ₁`. -/
def posConeMulLeastEquiv {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    positiveCone G ≃ {ξ : PontryaginDual G // 1 < ξ} where
  toFun χ := posConeMulStrict χ (strictPosPow hχ₁ 0)
  invFun ξ := ⟨ξ.1 * χ₁⁻¹, (mem_positiveCone_iff G _).mpr <| by
    have hle : χ₁ ≤ ξ.1 := hχ₁.2 ((mem_strictPosCone_iff G _).mpr ξ.2)
    have h := mul_le_mul_left hle χ₁⁻¹
    rwa [mul_inv_cancel] at h⟩
  left_inv χ := Subtype.ext (by simp)
  right_inv ξ := Subtype.ext (by simp)

/-- Forward evaluation of `posConeMulLeastEquiv hχ₁`. -/
@[simp]
theorem posConeMulLeastEquiv_apply {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (χ : positiveCone G) :
    posConeMulLeastEquiv hχ₁ χ = posConeMulStrict χ (strictPosPow hχ₁ 0) := by
  rfl

/-- Membership in $\ell^2$ for $\xi \mapsto \nu(\xi) a(\chi\xi)$ whenever
$\nu \in \ell^2(\widehat{G}_+)$ and $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$. -/
theorem memℓp_nu_mul_posConeMulStrict {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) (χ : positiveCone G) :
    Memℓp (fun ξ ↦ ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ)) 2 := by
  refine memℓp_gen ?_
  have ha_shift : Summable (fun ξ ↦ ‖a (posConeMulStrict χ ξ)‖ ^ 2) :=
    (summable_norm_sq_of_memℓp_nu ha).comp_injective (posConeMulStrict_injective χ)
  let νlp : lp (fun _ : positiveCone G ↦ ℂ) 2 := ⟨ν, hν2⟩
  have hle (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
      ‖ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ)‖ ^ (2 : ℝ≥0∞).toReal ≤
        ‖νlp‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2 := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _)
      (lp.norm_apply_le_norm two_ne_zero νlp (posConeStrictToPos ξ)) 2
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (ha_shift.mul_left (‖νlp‖ ^ 2))

end PosConeNuHelpers

section RepairedBddNu

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- **Necessity direction of `Bdd:nu`**: when `χ₁` is the least strictly positive character and
`ν (posCharOfLeast hχ₁) ≠ 0`, any bounded $\nu$-Hankel operator `B` has symbol
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$ with Parseval identity
$\sum_{\xi > 1} |a(\xi)|^2 = |\nu(\chi_1)|^{-2} \|B^* \overline{\chi_1}\|^2$. -/
theorem memLp_two_of_isNuHankel {ν : positiveCone G → ℂ} {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (hν_ne : ν (posCharOfLeast hχ₁) ≠ 0)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {B : HardySpace G →L[ℂ] NegHardySpace G}
    (hB : IsNuHankel ν a B) :
    Memℓp a 2 ∧
      (∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖a ξ‖ ^ 2) =
        ‖ν (posCharOfLeast hχ₁)‖⁻¹ ^ 2 *
          ‖ContinuousLinearMap.adjoint B (negHardyBasis G (strictPosPow hχ₁ 0))‖ ^ 2 := by
  let χ₁Strict := strictPosPow hχ₁ 0
  have hstrict_pos : posConeStrictToPos χ₁Strict = posCharOfLeast hχ₁ := by
    ext; simp [χ₁Strict]
  have hinner (χ : positiveCone G) :
      ⟪hardyBasis G χ, ContinuousLinearMap.adjoint B (negHardyBasis G χ₁Strict)⟫_ℂ =
        star (ν (posCharOfLeast hχ₁) * a (posConeMulStrict χ χ₁Strict)) := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.star_def,
      (isNuHankel_iff ν a B).mp hB χ χ₁Strict, hstrict_pos]
  have hs := (hardyBasis G).summable_norm_sq_inner
    (ContinuousLinearMap.adjoint B (negHardyBasis G χ₁Strict))
  have ht := (hardyBasis G).tsum_norm_sq_inner
    (ContinuousLinearMap.adjoint B (negHardyBasis G χ₁Strict))
  simp_rw [hinner, norm_star, norm_mul, mul_pow] at hs ht
  have hconst_ne : ‖ν (posCharOfLeast hχ₁)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hν_ne)
  have hs_shift : Summable (fun χ : positiveCone G ↦ ‖a (posConeMulStrict χ χ₁Strict)‖ ^ 2) := by
    have hsm := hs.mul_left (‖ν (posCharOfLeast hχ₁)‖ ^ 2)⁻¹
    refine hsm.congr fun χ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hconst_ne, one_mul]
  have hs_a : Summable (fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ‖a ξ‖ ^ 2) :=
    (Equiv.summable_iff (posConeMulLeastEquiv hχ₁)).mp hs_shift
  have ha2 : Memℓp a 2 := by
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs_a
  refine ⟨ha2, ?_⟩
  have htsum_eq : (∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖a ξ‖ ^ 2) =
      ∑' χ : positiveCone G, ‖a (posConeMulStrict χ χ₁Strict)‖ ^ 2 :=
    ((Equiv.tsum_eq (posConeMulLeastEquiv hχ₁) (fun ξ ↦ ‖a ξ‖ ^ 2))).symm
  rw [htsum_eq, ← ht, tsum_mul_left, ← mul_assoc, inv_pow, inv_mul_cancel₀ hconst_ne, one_mul]

/-- Countable support of the symbol $a$ of a bounded $\nu$-Hankel operator when
`ν (posCharOfLeast hχ₁) ≠ 0`. -/
theorem countable_support_of_isNuHankel {ν : positiveCone G → ℂ} {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (hν_ne : ν (posCharOfLeast hχ₁) ≠ 0)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {B : HardySpace G →L[ℂ] NegHardySpace G}
    (hB : IsNuHankel ν a B) :
    {ξ : {ξ : PontryaginDual G // 1 < ξ} | a ξ ≠ 0}.Countable := by
  have ha := (memLp_two_of_isNuHankel hχ₁ hν_ne hB).1
  have hsum_nn : Summable (fun ξ ↦ ‖a ξ‖₊ ^ 2) :=
    NNReal.summable_coe.mp (summable_norm_sq_of_memℓp_nu ha)
  have hsupp : {ξ : {ξ : PontryaginDual G // 1 < ξ} | a ξ ≠ 0} =
      Function.support (fun ξ ↦ ‖a ξ‖₊ ^ 2) := by
    ext ξ; simp [Function.mem_support]
  rw [hsupp]
  exact hsum_nn.countable_support_nnreal

/-- Algebraic $\nu$-Hankel operator on `hardyTrigSpan G` constructed from $\nu \in \ell^2(X_+)$
and $a \in \ell^2(X_+ \setminus \{1\})$. -/
def nuHankelOnSpan {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    hardyTrigSpan G →ₗ[ℂ] NegHardySpace G :=
  (hardyTrigBasis G).constr ℂ fun χ ↦
    (negHardyBasis G).repr.symm
      ⟨fun ξ ↦ ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ),
        memℓp_nu_mul_posConeMulStrict hν2 ha χ⟩

/-- Definitional unfolding of `nuHankelOnSpan`. -/
theorem nuHankelOnSpan_def {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    nuHankelOnSpan hν2 ha =
      (hardyTrigBasis G).constr ℂ fun χ ↦
        (negHardyBasis G).repr.symm
          ⟨fun ξ ↦ ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ),
            memℓp_nu_mul_posConeMulStrict hν2 ha χ⟩ := by
  rfl

/-- Action of `nuHankelOnSpan hν2 ha` on `hardyBasis G χ`. -/
@[simp]
theorem nuHankelOnSpan_apply_basis {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) (χ : positiveCone G) :
    nuHankelOnSpan hν2 ha ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩ =
      (negHardyBasis G).repr.symm
        ⟨fun ξ ↦ ν (posConeStrictToPos ξ) * a (posConeMulStrict χ ξ),
          memℓp_nu_mul_posConeMulStrict hν2 ha χ⟩ := by
  rw [← hardyTrigBasis_apply χ, nuHankelOnSpan_def]
  exact (hardyTrigBasis G).constr_basis ℂ _ χ

/-- `nuHankelOnSpan hν2 ha` is $\nu$-Hankel on `hardyTrigSpan G` with symbol $a$. -/
theorem isNuHankelOnSpan_nuHankelOnSpan {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    IsNuHankelOnSpan ν a (nuHankelOnSpan hν2 ha) := by
  rw [isNuHankelOnSpan_iff]
  intro χ ξ
  rw [nuHankelOnSpan_apply_basis, ← HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Parseval–Cauchy–Schwarz bound** (`main.tex:717-721`): for $\nu \in \ell^2(\widehat{G}_+)$,
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$, and $B_0$ $\nu$-Hankel on `hardyTrigSpan G`,
$\|B_0 f\| \le \|\nu\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}
\|a\|_{\ell^2(\widehat{G}_+ \setminus \{1\})} \|f\|$. -/
theorem norm_apply_le_of_isNuHankelOnSpan {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2)
    {B₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G} (hB₀ : IsNuHankelOnSpan ν a B₀)
    (f : hardyTrigSpan G) :
    ‖B₀ f‖ ≤
      ‖(⟨fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ),
          memℓp_posConeStrictToPos hν2⟩ :
        lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ *
        ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ * ‖f‖ := by
  let b := hardyTrigBasis G
  let c := b.repr f
  let s : Finset (positiveCone G) := c.support
  have hf_sum : f = ∑ χ ∈ s, c χ • b χ := by
    have hrep := b.linearCombination_repr f
    simpa [c, s, Finsupp.linearCombination_apply, Finsupp.sum] using hrep.symm
  have hf_coe : (f : HardySpace G) = ∑ χ ∈ s, c χ • hardyBasis G χ := by
    calc (f : HardySpace G) = ((hardyTrigSpan G).subtype f) := rfl
      _ = ∑ χ ∈ s, c χ • (b χ : HardySpace G) := by
          conv_lhs => rw [hf_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ by rw [map_smul]; rfl
      _ = ∑ χ ∈ s, c χ • hardyBasis G χ := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [hardyTrigBasis_apply]
  have hf_norm_sq : ‖f‖ ^ 2 = ∑ χ ∈ s, ‖c χ‖ ^ 2 := by
    have hin : ⟪(f : HardySpace G), (f : HardySpace G)⟫_ℂ = ∑ χ ∈ s, star (c χ) * c χ := by
      rw [hf_coe]
      exact (hardyBasis G).orthonormal.inner_sum c c s
    have hre := congrArg RCLike.re hin
    rw [← norm_sq_eq_re_inner] at hre
    change ‖(f : HardySpace G)‖ ^ 2 = RCLike.re (∑ χ ∈ s, star (c χ) * c χ) at hre
    rw [Submodule.norm_coe f] at hre
    rw [hre, map_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hmul : star (c χ) * c χ = ((‖c χ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hmul]
    exact Complex.ofReal_re _
  have hB₀_sum : B₀ f =
      ∑ χ ∈ s, c χ • B₀ ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩ := by
    conv_lhs => rw [hf_sum, map_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [map_smul, hardyTrigBasis_apply]
  have hinner (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
      ⟪negHardyBasis G ξ, B₀ f⟫_ℂ =
        ν (posConeStrictToPos ξ) * ∑ χ ∈ s, c χ * a (posConeMulStrict χ ξ) := by
    rw [hB₀_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [inner_smul_right, (isNuHankelOnSpan_iff ν a B₀).mp hB₀ χ ξ]
    ring
  have ha_sum : Summable (fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ‖a ξ‖ ^ 2) :=
    summable_norm_sq_of_memℓp_nu ha
  have hν_strict := memℓp_posConeStrictToPos hν2
  have hν_sum :
      Summable (fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ‖ν (posConeStrictToPos ξ)‖ ^ 2) :=
    summable_norm_sq_of_memℓp_nu hν_strict
  have hpt (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
      ‖⟪negHardyBasis G ξ, B₀ f⟫_ℂ‖ ^ 2 ≤
        ‖ν (posConeStrictToPos ξ)‖ ^ 2 *
          ((∑' ζ : {ζ : PontryaginDual G // 1 < ζ}, ‖a ζ‖ ^ 2) * ‖f‖ ^ 2) := by
    rw [hinner ξ, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have htri : ‖∑ χ ∈ s, c χ * a (posConeMulStrict χ ξ)‖ ≤
        ∑ χ ∈ s, ‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun χ _ ↦ norm_mul _ _
    have hsq : ‖∑ χ ∈ s, c χ * a (posConeMulStrict χ ξ)‖ ^ 2 ≤
        (∑ χ ∈ s, ‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ χ ∈ s, ‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖) ^ 2 ≤
        (∑ χ ∈ s, ‖c χ‖ ^ 2) * ∑ χ ∈ s, ‖a (posConeMulStrict χ ξ)‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun χ ↦ ‖c χ‖) (fun χ ↦ ‖a (posConeMulStrict χ ξ)‖)
    have hinj : Function.Injective (fun χ : positiveCone G ↦ posConeMulStrict χ ξ) := by
      intro χ₁ χ₂ h
      have hval : χ₁.1 * ξ.1 = χ₂.1 * ξ.1 := by
        simpa only [coe_posConeMulStrict] using congrArg Subtype.val h
      exact Subtype.ext (mul_right_cancel hval)
    have ha_s : ∑ χ ∈ s, ‖a (posConeMulStrict χ ξ)‖ ^ 2 ≤
        ∑' ζ : {ζ : PontryaginDual G // 1 < ζ}, ‖a ζ‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun ζ ↦ ‖a ζ‖ ^ 2) (fun χ₁ _ χ₂ _ h ↦ hinj h)]
      exact ha_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    calc ‖∑ χ ∈ s, c χ * a (posConeMulStrict χ ξ)‖ ^ 2
        ≤ (∑ χ ∈ s, ‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖) ^ 2 := hsq
      _ ≤ (∑ χ ∈ s, ‖c χ‖ ^ 2) * ∑ χ ∈ s, ‖a (posConeMulStrict χ ξ)‖ ^ 2 := hcs
      _ = ‖f‖ ^ 2 * ∑ χ ∈ s, ‖a (posConeMulStrict χ ξ)‖ ^ 2 := by rw [hf_norm_sq]
      _ ≤ ‖f‖ ^ 2 * ∑' ζ : {ζ : PontryaginDual G // 1 < ζ}, ‖a ζ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left ha_s (sq_nonneg _)
      _ = (∑' ζ : {ζ : PontryaginDual G // 1 < ζ}, ‖a ζ‖ ^ 2) * ‖f‖ ^ 2 := mul_comm _ _
  have hsq_le : ‖B₀ f‖ ^ 2 ≤
      (‖(⟨fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ),
            hν_strict⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ *
          ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ * ‖f‖) ^ 2 := by
    calc ‖B₀ f‖ ^ 2
        = ∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖⟪negHardyBasis G ξ, B₀ f⟫_ℂ‖ ^ 2 :=
          ((negHardyBasis G).tsum_norm_sq_inner (B₀ f)).symm
      _ ≤ ∑' ξ : {ξ : PontryaginDual G // 1 < ξ},
            ‖ν (posConeStrictToPos ξ)‖ ^ 2 *
              ((∑' ζ : {ζ : PontryaginDual G // 1 < ζ}, ‖a ζ‖ ^ 2) * ‖f‖ ^ 2) :=
          ((negHardyBasis G).summable_norm_sq_inner (B₀ f)).tsum_le_tsum hpt
            (hν_sum.mul_right _)
      _ = (∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖ν (posConeStrictToPos ξ)‖ ^ 2) *
            ((∑' ζ : {ζ : PontryaginDual G // 1 < ζ}, ‖a ζ‖ ^ 2) * ‖f‖ ^ 2) := tsum_mul_right
      _ = (‖(⟨fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ),
              hν_strict⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ *
            ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ * ‖f‖) ^ 2 := by
          rw [tsum_norm_sq_eq_lp_norm_sq_nu hν_strict, tsum_norm_sq_eq_lp_norm_sq_nu ha]
          ring
  exact le_of_sq_le_sq hsq_le (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg f))

/-- Explicit bounded $\nu$-Hankel operator constructed from $\nu \in \ell^2(\widehat{G}_+)$ and
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$ via Parseval, Cauchy–Schwarz, and dense
extension from `hardyTrigSpan G`. -/
def nuHankelOfMemLp {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    HardySpace G →L[ℂ] NegHardySpace G :=
  extendFromHardyTrigSpan (nuHankelOnSpan hν2 ha)
    (‖(⟨fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ),
          memℓp_posConeStrictToPos hν2⟩ :
        lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ *
      ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖)
    (norm_apply_le_of_isNuHankelOnSpan hν2 ha (isNuHankelOnSpan_nuHankelOnSpan hν2 ha))

/-- Definitional unfolding of `nuHankelOfMemLp`. -/
theorem nuHankelOfMemLp_def {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    nuHankelOfMemLp hν2 ha =
      extendFromHardyTrigSpan (nuHankelOnSpan hν2 ha)
        (‖(⟨fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ),
              memℓp_posConeStrictToPos hν2⟩ :
            lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ *
          ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖)
        (norm_apply_le_of_isNuHankelOnSpan hν2 ha (isNuHankelOnSpan_nuHankelOnSpan hν2 ha)) := by
  rfl

/-- `nuHankelOfMemLp hν2 ha` restricts to `nuHankelOnSpan hν2 ha` on `hardyTrigSpan G`. -/
theorem nuHankelOfMemLp_comp_subtype {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    (nuHankelOfMemLp hν2 ha).toLinearMap.comp (hardyTrigSpan G).subtype =
      nuHankelOnSpan hν2 ha :=
  extendFromHardyTrigSpan_comp_subtype _ _ _

/-- The constructed operator `nuHankelOfMemLp hν2 ha` is $\nu$-Hankel with symbol $a$. -/
theorem isNuHankel_nuHankelOfMemLp {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    IsNuHankel ν a (nuHankelOfMemLp hν2 ha) := by
  rw [isNuHankel_iff_isNuHankelOnSpan, nuHankelOfMemLp_comp_subtype]
  exact isNuHankelOnSpan_nuHankelOnSpan hν2 ha

/-- Tighter operator norm bound `‖nuHankelOfMemLp hν2 ha‖ ≤ ‖ν|_{>1}‖_{ℓ²} * ‖a‖_{ℓ²}`. -/
theorem norm_nuHankelOfMemLp_le {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    ‖nuHankelOfMemLp hν2 ha‖ ≤
      ‖(⟨fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ),
          memℓp_posConeStrictToPos hν2⟩ :
        lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ *
        ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ :=
  norm_extendFromHardyTrigSpan_le _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _

/-- Any bounded $\nu$-Hankel operator with $\nu \in \ell^2(\widehat{G}_+)$ and
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$ satisfies
$\|B\| \le \|\nu\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}
\|a\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}$. -/
theorem norm_le_of_isNuHankel {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2)
    {B : HardySpace G →L[ℂ] NegHardySpace G} (hB : IsNuHankel ν a B) :
    ‖B‖ ≤
      ‖(⟨fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ),
          memℓp_posConeStrictToPos hν2⟩ :
        lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ *
        ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ := by
  have heq : B = nuHankelOfMemLp hν2 ha :=
    eq_of_isMuNuHankel_eq ((isNuHankel_def _ _ _).mp hB)
      ((isNuHankel_def _ _ _).mp (isNuHankel_nuHankelOfMemLp hν2 ha))
  rw [heq]
  exact norm_nuHankelOfMemLp_le hν2 ha

private lemma comp_subtype_eq_of_isNuHankel_of_isNuHankelOnSpan {ν : positiveCone G → ℂ}
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {B : HardySpace G →L[ℂ] NegHardySpace G}
    {B₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G} (hB : IsNuHankel ν a B)
    (hB₀ : IsNuHankelOnSpan ν a B₀) :
    B.toLinearMap.comp (hardyTrigSpan G).subtype = B₀ := by
  refine (hardyTrigBasis G).ext fun χ ↦ ?_
  rw [hardyTrigBasis_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.subtype_apply]
  apply (negHardyBasis G).repr.injective
  apply lp.ext
  funext ξ
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    (isNuHankel_iff ν a B).mp hB χ ξ, (isNuHankelOnSpan_iff ν a B₀).mp hB₀ χ ξ]

/-- **Theorem `Bdd:nu`** (repaired bounded existence equivalence with
`ν (posCharOfLeast hχ₁) ≠ 0`): for a generalized semicharacter $\nu \in \ell^2(\widehat{G}_+)$
with $\nu(\chi_1) \ne 0$, a bounded $\nu$-Hankel operator with symbol $a$ exists iff
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$. -/
theorem thmBddNu_iff {ν : positiveCone G → ℂ} (_hν : IsSemiCharacter ν)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (hν_ne : ν (posCharOfLeast hχ₁) ≠ 0) (hν2 : Memℓp ν 2)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ) :
    (∃ B : HardySpace G →L[ℂ] NegHardySpace G, IsNuHankel ν a B) ↔ Memℓp a 2 := by
  constructor
  · rintro ⟨B, hB⟩
    exact (memLp_two_of_isNuHankel hχ₁ hν_ne hB).1
  · intro ha
    exact ⟨nuHankelOfMemLp hν2 ha, isNuHankel_nuHankelOfMemLp hν2 ha⟩

/-- **Theorem `Bdd:nu`** (extension from `hardyTrigSpan G`, repaired with
`ν (posCharOfLeast hχ₁) ≠ 0`): for a generalized semicharacter $\nu \in \ell^2(\widehat{G}_+)$
with $\nu(\chi_1) \ne 0$ and a $\nu$-Hankel operator $B_0$ on `hardyTrigSpan G`, $B_0$ extends to
a bounded operator $H^2(G) \to H^2_-(G)$ iff $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$. -/
theorem thmBddNu_extend {ν : positiveCone G → ℂ} (_hν : IsSemiCharacter ν)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (hν_ne : ν (posCharOfLeast hχ₁) ≠ 0) (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {B₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G}
    (hB₀ : IsNuHankelOnSpan ν a B₀) :
    (∃ B : HardySpace G →L[ℂ] NegHardySpace G,
        B.toLinearMap.comp (hardyTrigSpan G).subtype = B₀) ↔
      Memℓp a 2 := by
  constructor
  · rintro ⟨B, hB⟩
    exact (memLp_two_of_isNuHankel hχ₁ hν_ne
      (isNuHankel_iff_isNuHankelOnSpan.mpr (hB ▸ hB₀))).1
  · intro ha
    exact ⟨nuHankelOfMemLp hν2 ha, comp_subtype_eq_of_isNuHankel_of_isNuHankelOnSpan
      (isNuHankel_nuHankelOfMemLp hν2 ha) hB₀⟩

/-- **Theorem `Bdd:nu`** (unique extension and tighter norm bound): when
$\nu \in \ell^2(\widehat{G}_+)$ and $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$, a
$\nu$-Hankel operator $B_0$ on `hardyTrigSpan G` admits a unique bounded extension
$B : H^2(G) \to H^2_-(G)$, and it satisfies
$\|B\| \le \|\nu\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}
\|a\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}$. -/
theorem thmBddNu_unique {ν : positiveCone G → ℂ} (hν2 : Memℓp ν 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2)
    {B₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G} (hB₀ : IsNuHankelOnSpan ν a B₀) :
    ∃! B : HardySpace G →L[ℂ] NegHardySpace G,
      B.toLinearMap.comp (hardyTrigSpan G).subtype = B₀ ∧
        ‖B‖ ≤
          ‖(⟨fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ),
              memℓp_posConeStrictToPos hν2⟩ :
            lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ *
            ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ := by
  refine ⟨nuHankelOfMemLp hν2 ha,
    ⟨comp_subtype_eq_of_isNuHankel_of_isNuHankelOnSpan
        (isNuHankel_nuHankelOfMemLp hν2 ha) hB₀,
      norm_nuHankelOfMemLp_le hν2 ha⟩,
    fun B' ⟨hB', _⟩ ↦ eq_of_comp_hardyTrigSpan_eq hB'
      (comp_subtype_eq_of_isNuHankel_of_isNuHankelOnSpan
        (isNuHankel_nuHankelOfMemLp hν2 ha) hB₀)⟩

/-- **Repaired Theorem `Bdd:nu`** (`main.tex:694-725`): assuming `χ₁` is the least strictly
positive character, `ν` is a generalized semicharacter with `ν (posCharOfLeast hχ₁) ≠ 0`, and
`Memℓp ν 2`: (1) a bounded $\nu$-Hankel operator with symbol $a$ exists iff `Memℓp a 2`; and
(2) any $\nu$-Hankel operator $B_0$ on `hardyTrigSpan G` extends to a bounded operator
$B : H^2(G) \to H^2_-(G)$ iff `Memℓp a 2`, in which case the extension is unique and satisfies
$\|B\| \le \|\nu\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}
\|a\|_{\ell^2(\widehat{G}_+ \setminus \{1\})}$. -/
theorem thmBddNu_repaired {ν : positiveCone G → ℂ} (hν : IsSemiCharacter ν)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (hν_ne : ν (posCharOfLeast hχ₁) ≠ 0) (hν2 : Memℓp ν 2)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ) :
    ((∃ B : HardySpace G →L[ℂ] NegHardySpace G, IsNuHankel ν a B) ↔ Memℓp a 2) ∧
      (∀ {B₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G}, IsNuHankelOnSpan ν a B₀ →
        ((∃ B : HardySpace G →L[ℂ] NegHardySpace G,
            B.toLinearMap.comp (hardyTrigSpan G).subtype = B₀) ↔ Memℓp a 2) ∧
        (∀ ha : Memℓp a 2, ∃! B : HardySpace G →L[ℂ] NegHardySpace G,
          B.toLinearMap.comp (hardyTrigSpan G).subtype = B₀ ∧
            ‖B‖ ≤
              ‖(⟨fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ν (posConeStrictToPos ξ),
                  memℓp_posConeStrictToPos hν2⟩ :
                lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ *
                ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖)) :=
  ⟨thmBddNu_iff hν hχ₁ hν_ne hν2 a,
    fun hB₀ ↦ ⟨thmBddNu_extend hν hχ₁ hν_ne hν2 hB₀, fun ha ↦ thmBddNu_unique hν2 ha hB₀⟩⟩

end RepairedBddNu

end BddNuErratum

end Papers.arxiv_2208_06215
