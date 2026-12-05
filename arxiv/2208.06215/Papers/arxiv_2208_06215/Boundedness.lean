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
public import Papers.arxiv_2208_06215.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Boundedness of $\mu$-Hankel Operators and the Generalized Hankel Equation

This module formalizes Section 3.1 (`arXiv:2208.06215v1`, `main.tex:186-254`) on compact
Abelian groups $G$ whose Pontryagin dual $\widehat{G}$ carries a translation-invariant total
order under standard Lean axioms:

1. **Remark 1 (Fourier coefficients and $\ell^2$ necessity)**: for a $\mu$-Hankel operator
   $A_{\mu,a}$, the Fourier coefficients of $A_{\mu,a}\chi$ with respect to `negHardyBasis G`
   are $\mu(\chi) a(\chi\xi)$ (`fourierCoeff_isMuHankelOnSpan`, `fourierCoeff_isMuHankel`).
   Evaluating at $\chi = 1$ gives `Memℓp a 2`, the Parseval norm identity
   `∑' ξ, ‖a ξ‖ ^ 2 = ‖A₀ (hardyBasis G 1)‖ ^ 2`, and countable support of $a$
   (`memLp_two_of_isMuHankelOnSpan`, `countable_support_of_isMuHankelOnSpan`).
2. **Boundedness and unique extension (`thm01`)**: when $\mu \in \ell^2(\widehat{G}_+)$ and
   $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$, Parseval and Cauchy–Schwarz on
   `hardyTrigSpan G` yield `muHankelOfMemLp` extending `muHankelOnSpan` with operator norm bound
   `‖muHankelOfMemLp hμ2 ha‖ ≤ ‖(⟨μ, hμ2⟩ : lp _ 2)‖ * ‖(⟨a, ha⟩ : lp _ 2)‖`. Under
   `IsSemiCharacter μ` and `Memℓp μ 2`, a $\mu$-Hankel operator extends to a bounded operator
   `HardySpace G →L[ℂ] NegHardySpace G` iff `Memℓp a 2`, uniquely (`thm01_iff`, `thm01_extend`,
   `thm01_unique`, `thm01`).
3. **Generalized Hankel equation (`thm1`)**: a bounded operator
   $A : H^2(G) \to H^2_-(G)$ is $\mu$-Hankel for some symbol $a$ iff it satisfies
   $A S_\chi = \mu(\chi) P_- \mathcal{S}_\chi A$ for all $\chi \in \widehat{G}_+$
   (`IsMuHankelEq`, `isMuHankelEq_of_isMuHankel`, `isMuHankel_of_isMuHankelEq`, `thm1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace

section PosConeHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- Shifting a strictly positive character by `1` leaves it unchanged. -/
@[simp]
theorem posConeMulStrict_one (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    posConeMulStrict (1 : positiveCone G) ξ = ξ :=
  Subtype.ext (by simp)

/-- Compatibility of `posConeMulStrict` with multiplication in `positiveCone G`. -/
theorem posConeMulStrict_mul (χ η : positiveCone G)
    (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    posConeMulStrict (χ * η) ξ = posConeMulStrict η (posConeMulStrict χ ξ) :=
  Subtype.ext (by simp [mul_assoc, mul_left_comm])

/-- For each `χ : positiveCone G`, the shift `ξ ↦ posConeMulStrict χ ξ` is injective. -/
theorem posConeMulStrict_injective (χ : positiveCone G) :
    Function.Injective (posConeMulStrict χ) := by
  intro ξ₁ ξ₂ h
  have hval : χ.1 * ξ₁.1 = χ.1 * ξ₂.1 := by
    simpa using congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel hval)

private lemma summable_norm_sq_of_memℓp {ι : Type*} {f : ι → ℂ} (hf : Memℓp f 2) :
    Summable (fun i ↦ ‖f i‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf.summable hp

/-- Membership in $\ell^2$ is preserved by left-shifting along `posConeMulStrict χ` and scaling
by `μ χ`. -/
theorem memℓp_smul_posConeMulStrict (μ : positiveCone G → ℂ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) (χ : positiveCone G) :
    Memℓp (fun ξ ↦ μ χ * a (posConeMulStrict χ ξ)) 2 := by
  have hcomp : Memℓp (fun ξ ↦ a (posConeMulStrict χ ξ)) 2 := by
    refine memℓp_gen ?_
    have hs := (summable_norm_sq_of_memℓp ha).comp_injective (posConeMulStrict_injective χ)
    simp only [Function.comp_def] at hs
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
  exact hcomp.const_mul (μ χ)

end PosConeHelpers

section BoundednessAndGHE

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-! ### 1. Remark 1: Fourier Coefficients and $\ell^2$ Necessity -/

section RemarkOne

/-- Fourier coefficients of `A₀ χ` in `negHardyBasis G` for a $\mu$-Hankel operator on
`hardyTrigSpan G`. -/
theorem fourierCoeff_isMuHankelOnSpan {μ : positiveCone G → ℂ}
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G}
    (hA₀ : IsMuHankelOnSpan μ a A₀) (χ : positiveCone G)
    (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    (negHardyBasis G).repr (A₀ ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩) ξ =
      μ χ * a (posConeMulStrict χ ξ) := by
  rw [HilbertBasis.repr_apply_apply]
  exact (isMuHankelOnSpan_iff μ a A₀).mp hA₀ χ ξ

/-- Fourier coefficients of `A (hardyBasis G χ)` in `negHardyBasis G` for a bounded
$\mu$-Hankel operator. -/
theorem fourierCoeff_isMuHankel {μ : positiveCone G → ℂ}
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : IsMuHankel μ a A) (χ : positiveCone G)
    (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    (negHardyBasis G).repr (A (hardyBasis G χ)) ξ = μ χ * a (posConeMulStrict χ ξ) := by
  rw [HilbertBasis.repr_apply_apply]
  exact (isMuHankel_iff μ a A).mp hA χ ξ

/-- **Remark 1** (Parseval identity and $\ell^2$ membership on `hardyTrigSpan G`): if
$A_0 : \mathrm{span}(X_+) \to H^2_-(G)$ is $\mu$-Hankel with generalized semicharacter $\mu$
and symbol $a$, then $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$ and
$\sum_{\xi > 1} |a(\xi)|^2 = \|A_0 \chi_0\|^2$. -/
theorem memLp_two_of_isMuHankelOnSpan {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G}
    (hA₀ : IsMuHankelOnSpan μ a A₀) :
    Memℓp a 2 ∧
      (∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖a ξ‖ ^ 2) =
        ‖A₀ ⟨hardyBasis G 1, hardyBasis_mem_hardyTrigSpan 1⟩‖ ^ 2 := by
  have hinner (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
      ⟪negHardyBasis G ξ, A₀ ⟨hardyBasis G 1, hardyBasis_mem_hardyTrigSpan 1⟩⟫_ℂ = a ξ := by
    calc ⟪negHardyBasis G ξ, A₀ ⟨hardyBasis G 1, hardyBasis_mem_hardyTrigSpan 1⟩⟫_ℂ
        = μ 1 * a (posConeMulStrict 1 ξ) := (isMuHankelOnSpan_iff μ a A₀).mp hA₀ 1 ξ
      _ = a ξ := by rw [hμ.map_one, one_mul, posConeMulStrict_one]
  have hs := (negHardyBasis G).summable_norm_sq_inner
    (A₀ ⟨hardyBasis G 1, hardyBasis_mem_hardyTrigSpan 1⟩)
  have ht := (negHardyBasis G).tsum_norm_sq_inner
    (A₀ ⟨hardyBasis G 1, hardyBasis_mem_hardyTrigSpan 1⟩)
  simp_rw [hinner] at hs ht
  refine ⟨memℓp_gen ?_, ht⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs

/-- Bounded-operator version of Remark 1: every bounded $\mu$-Hankel operator with generalized
semicharacter $\mu$ has symbol $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$ satisfying
$\sum_{\xi > 1} |a(\xi)|^2 = \|A \chi_0\|^2$. -/
theorem memLp_two_of_isMuHankel {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : IsMuHankel μ a A) :
    Memℓp a 2 ∧
      (∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖a ξ‖ ^ 2) = ‖A (hardyBasis G 1)‖ ^ 2 := by
  have h := memLp_two_of_isMuHankelOnSpan hμ (isMuHankel_iff_isMuHankelOnSpan.mp hA)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply]

/-- The $\ell^2$ norm of the symbol $a$ equals $\|A_0 \chi_0\|$. -/
theorem norm_lp_eq_of_isMuHankelOnSpan {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G}
    (hA₀ : IsMuHankelOnSpan μ a A₀)
    (ha : Memℓp a 2 := (memLp_two_of_isMuHankelOnSpan hμ hA₀).1) :
    ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ =
      ‖A₀ ⟨hardyBasis G 1, hardyBasis_mem_hardyTrigSpan 1⟩‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hlp := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) hp
    (⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)
  have htsum : (∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖a ξ‖ ^ 2) =
      ‖A₀ ⟨hardyBasis G 1, hardyBasis_mem_hardyTrigSpan 1⟩‖ ^ 2 :=
    (memLp_two_of_isMuHankelOnSpan hμ hA₀).2
  have hlp2 : ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ ^ 2 =
      ∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖a ξ‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hlp2.trans htsum)

/-- **Remark 1** (countable support): the symbol $a$ of a $\mu$-Hankel operator on
`hardyTrigSpan G` has at most countable support. -/
theorem countable_support_of_isMuHankelOnSpan {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G}
    (hA₀ : IsMuHankelOnSpan μ a A₀) :
    {ξ : {ξ : PontryaginDual G // 1 < ξ} | a ξ ≠ 0}.Countable := by
  have ha : Memℓp a 2 := (memLp_two_of_isMuHankelOnSpan hμ hA₀).1
  have hsum : Summable (fun ξ ↦ ‖a ξ‖ ^ 2) := summable_norm_sq_of_memℓp ha
  have hsum_nn : Summable (fun ξ ↦ ‖a ξ‖₊ ^ 2) := NNReal.summable_coe.mp hsum
  have hsupp : {ξ : {ξ : PontryaginDual G // 1 < ξ} | a ξ ≠ 0} =
      Function.support (fun ξ ↦ ‖a ξ‖₊ ^ 2) := by
    ext ξ
    simp [Function.mem_support]
  rw [hsupp]
  exact hsum_nn.countable_support_nnreal

/-- Bounded-operator version of Remark 1's countable-support conclusion. -/
theorem countable_support_of_isMuHankel {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : IsMuHankel μ a A) :
    {ξ : {ξ : PontryaginDual G // 1 < ξ} | a ξ ≠ 0}.Countable :=
  countable_support_of_isMuHankelOnSpan hμ (isMuHankel_iff_isMuHankelOnSpan.mp hA)

end RemarkOne

/-! ### 2. Boundedness and Extension Criterion (`thm01`) -/

section BoundednessTheorem

private lemma tsum_norm_sq_eq_lp_norm_sq {ι : Type*} {f : ι → ℂ} (hf : Memℓp f 2) :
    (∑' i : ι, ‖f i‖ ^ 2) = ‖(⟨f, hf⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) hp (⟨f, hf⟩ : lp (fun _ : ι ↦ ℂ) 2)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.symm

private lemma tsum_finset_sum_eq {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' a : α, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a : α, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : Summable (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : Summable (fun a ↦ ∑ j ∈ s, f j a) :=
      summable_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [hfi.tsum_add hfs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma denseRange_hardyTrigSpan_subtypeL :
    DenseRange ((hardyTrigSpan G).subtypeL : hardyTrigSpan G →L[ℂ] HardySpace G) := by
  change Dense (Set.range (Subtype.val : hardyTrigSpan G → HardySpace G))
  rw [Subtype.range_coe]
  exact dense_hardyTrigSpan G

private lemma isUniformInducing_hardyTrigSpan_subtypeL :
    IsUniformInducing ((hardyTrigSpan G).subtypeL : hardyTrigSpan G →L[ℂ] HardySpace G) :=
  ((hardyTrigSpan G).subtypeₗᵢ.isometry).isUniformInducing

variable (G) in
/-- Algebraic $\mathbb{C}$-basis of `hardyTrigSpan G` given by `hardyBasis G`. -/
def hardyTrigBasis : Module.Basis (positiveCone G) ℂ (hardyTrigSpan G) :=
  (Module.Basis.span (hardyBasis G).orthonormal.linearIndependent).map
    (LinearEquiv.ofEq _ _ (hardyTrigSpan_def G).symm)

/-- Definitional unfolding of `hardyTrigBasis`. -/
theorem hardyTrigBasis_def :
    hardyTrigBasis G =
      (Module.Basis.span (hardyBasis G).orthonormal.linearIndependent).map
        (LinearEquiv.ofEq _ _ (hardyTrigSpan_def G).symm) := by
  rfl

/-- Evaluation of `hardyTrigBasis G` at a nonnegative character `χ`. -/
@[simp]
theorem hardyTrigBasis_apply (χ : positiveCone G) :
    hardyTrigBasis G χ = ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩ := by
  apply Subtype.ext
  rw [hardyTrigBasis_def, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]

/-- Algebraic $\mu$-Hankel operator on `hardyTrigSpan G` constructed from an $\ell^2$ symbol
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$. -/
def muHankelOnSpan (μ : positiveCone G → ℂ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    hardyTrigSpan G →ₗ[ℂ] NegHardySpace G :=
  (hardyTrigBasis G).constr ℂ fun χ ↦
    (negHardyBasis G).repr.symm
      ⟨fun ξ ↦ μ χ * a (posConeMulStrict χ ξ), memℓp_smul_posConeMulStrict μ ha χ⟩

/-- Definitional unfolding of `muHankelOnSpan`. -/
theorem muHankelOnSpan_def (μ : positiveCone G → ℂ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    muHankelOnSpan μ ha =
      (hardyTrigBasis G).constr ℂ fun χ ↦
        (negHardyBasis G).repr.symm
          ⟨fun ξ ↦ μ χ * a (posConeMulStrict χ ξ), memℓp_smul_posConeMulStrict μ ha χ⟩ := by
  rfl

/-- Action of `muHankelOnSpan μ ha` on the character basis `hardyBasis G χ`. -/
@[simp]
theorem muHankelOnSpan_apply_basis (μ : positiveCone G → ℂ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) (χ : positiveCone G) :
    muHankelOnSpan μ ha ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩ =
      (negHardyBasis G).repr.symm
        ⟨fun ξ ↦ μ χ * a (posConeMulStrict χ ξ), memℓp_smul_posConeMulStrict μ ha χ⟩ := by
  rw [← hardyTrigBasis_apply χ, muHankelOnSpan_def]
  exact (hardyTrigBasis G).constr_basis ℂ _ χ

/-- `muHankelOnSpan μ ha` is $\mu$-Hankel on `hardyTrigSpan G` with symbol $a$. -/
theorem isMuHankelOnSpan_muHankelOnSpan (μ : positiveCone G → ℂ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    IsMuHankelOnSpan μ a (muHankelOnSpan μ ha) := by
  rw [isMuHankelOnSpan_iff]
  intro χ ξ
  rw [muHankelOnSpan_apply_basis, ← HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Parseval–Cauchy–Schwarz bound** on `hardyTrigSpan G`: if $\mu \in \ell^2(\widehat{G}_+)$,
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$, and $A_0$ is $\mu$-Hankel on `hardyTrigSpan G`,
then $\|A_0 f\| \le \|\mu\|_{\ell^2} \|a\|_{\ell^2} \|f\|$ for all
$f \in \mathrm{span}(X_+)$. -/
theorem norm_apply_le_of_isMuHankelOnSpan {μ : positiveCone G → ℂ} (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2)
    {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G} (hA₀ : IsMuHankelOnSpan μ a A₀)
    (f : hardyTrigSpan G) :
    ‖A₀ f‖ ≤
      ‖(⟨μ, hμ2⟩ : lp (fun _ : positiveCone G ↦ ℂ) 2)‖ *
        ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ * ‖f‖ := by
  let b := hardyTrigBasis G
  let c := b.repr f
  let s : Finset (positiveCone G) := c.support
  have hf_sum : f = ∑ χ ∈ s, c χ • b χ := by
    have hrep := b.linearCombination_repr f
    simpa [c, s, Finsupp.linearCombination_apply, Finsupp.sum] using hrep.symm
  have hf_coe : (f : HardySpace G) = ∑ χ ∈ s, c χ • hardyBasis G χ := by
    calc (f : HardySpace G)
        = ((hardyTrigSpan G).subtype f) := rfl
      _ = ∑ χ ∈ s, c χ • (b χ : HardySpace G) := by
          conv_lhs => rw [hf_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ by rw [map_smul]; rfl
      _ = ∑ χ ∈ s, c χ • hardyBasis G χ := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [hardyTrigBasis_apply]
  have hf_norm_sq : ‖f‖ ^ 2 = ∑ χ ∈ s, ‖c χ‖ ^ 2 := by
    have hin : ⟪(f : HardySpace G), (f : HardySpace G)⟫_ℂ =
        ∑ χ ∈ s, star (c χ) * c χ := by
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
  have hA₀_sum : A₀ f =
      ∑ χ ∈ s, c χ • A₀ ⟨hardyBasis G χ, hardyBasis_mem_hardyTrigSpan χ⟩ := by
    conv_lhs => rw [hf_sum, map_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [map_smul, hardyTrigBasis_apply]
  have hinner (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
      ⟪negHardyBasis G ξ, A₀ f⟫_ℂ =
        ∑ χ ∈ s, c χ * (μ χ * a (posConeMulStrict χ ξ)) := by
    rw [hA₀_sum, inner_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [inner_smul_right, (isMuHankelOnSpan_iff μ a A₀).mp hA₀ χ ξ]
  have hμ_sum : Summable (fun χ : positiveCone G ↦ ‖μ χ‖ ^ 2) :=
    summable_norm_sq_of_memℓp hμ2
  have ha_sum : Summable (fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ‖a ξ‖ ^ 2) :=
    summable_norm_sq_of_memℓp ha
  have hshift_sum (χ : positiveCone G) :
      Summable (fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ‖a (posConeMulStrict χ ξ)‖ ^ 2) :=
    ha_sum.comp_injective (posConeMulStrict_injective χ)
  have hpt (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
      ‖⟪negHardyBasis G ξ, A₀ f⟫_ℂ‖ ^ 2 ≤
        (∑' χ : positiveCone G, ‖μ χ‖ ^ 2) *
          ∑ χ ∈ s, ‖c χ‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2 := by
    rw [hinner ξ]
    have htri : ‖∑ χ ∈ s, c χ * (μ χ * a (posConeMulStrict χ ξ))‖ ≤
        ∑ χ ∈ s, ‖μ χ‖ * (‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖) := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [norm_mul, norm_mul]
      ring
    have hsq : ‖∑ χ ∈ s, c χ * (μ χ * a (posConeMulStrict χ ξ))‖ ^ 2 ≤
        (∑ χ ∈ s, ‖μ χ‖ * (‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ χ ∈ s, ‖μ χ‖ * (‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖)) ^ 2 ≤
        (∑ χ ∈ s, ‖μ χ‖ ^ 2) *
          ∑ χ ∈ s, (‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun χ ↦ ‖μ χ‖)
        (fun χ ↦ ‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖)
    have hterm : ∑ χ ∈ s, (‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖) ^ 2 =
        ∑ χ ∈ s, ‖c χ‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2 :=
      Finset.sum_congr rfl fun χ _ ↦ by ring
    have hμ_le : ∑ χ ∈ s, ‖μ χ‖ ^ 2 ≤ ∑' χ : positiveCone G, ‖μ χ‖ ^ 2 :=
      hμ_sum.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have hrhs_nn : 0 ≤ ∑ χ ∈ s, ‖c χ‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc ‖∑ χ ∈ s, c χ * (μ χ * a (posConeMulStrict χ ξ))‖ ^ 2
        ≤ (∑ χ ∈ s, ‖μ χ‖ * (‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖)) ^ 2 := hsq
      _ ≤ (∑ χ ∈ s, ‖μ χ‖ ^ 2) *
            ∑ χ ∈ s, (‖c χ‖ * ‖a (posConeMulStrict χ ξ)‖) ^ 2 := hcs
      _ = (∑ χ ∈ s, ‖μ χ‖ ^ 2) *
            ∑ χ ∈ s, ‖c χ‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2 := by rw [hterm]
      _ ≤ (∑' χ : positiveCone G, ‖μ χ‖ ^ 2) *
            ∑ χ ∈ s, ‖c χ‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hμ_le hrhs_nn
  have hs_sum : Summable (fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦
      (∑' χ : positiveCone G, ‖μ χ‖ ^ 2) *
        ∑ χ ∈ s, ‖c χ‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2) := by
    refine Summable.mul_left _ (summable_sum fun χ _ ↦ ?_)
    exact (hshift_sum χ).mul_left (‖c χ‖ ^ 2)
  have hsq_le : ‖A₀ f‖ ^ 2 ≤
      (‖(⟨μ, hμ2⟩ : lp (fun _ : positiveCone G ↦ ℂ) 2)‖ *
        ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ * ‖f‖) ^ 2 := by
    calc ‖A₀ f‖ ^ 2
        = ∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖⟪negHardyBasis G ξ, A₀ f⟫_ℂ‖ ^ 2 :=
          ((negHardyBasis G).tsum_norm_sq_inner (A₀ f)).symm
      _ ≤ ∑' ξ : {ξ : PontryaginDual G // 1 < ξ},
            (∑' χ : positiveCone G, ‖μ χ‖ ^ 2) *
              ∑ χ ∈ s, ‖c χ‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2 :=
          ((negHardyBasis G).summable_norm_sq_inner (A₀ f)).tsum_le_tsum hpt hs_sum
      _ = (∑' χ : positiveCone G, ‖μ χ‖ ^ 2) *
            ∑' ξ : {ξ : PontryaginDual G // 1 < ξ},
              ∑ χ ∈ s, ‖c χ‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2 := tsum_mul_left
      _ = (∑' χ : positiveCone G, ‖μ χ‖ ^ 2) *
            ∑ χ ∈ s, ∑' ξ : {ξ : PontryaginDual G // 1 < ξ},
              ‖c χ‖ ^ 2 * ‖a (posConeMulStrict χ ξ)‖ ^ 2 := by
          congr 1
          exact tsum_finset_sum_eq s _ fun χ _ ↦ (hshift_sum χ).mul_left (‖c χ‖ ^ 2)
      _ = (∑' χ : positiveCone G, ‖μ χ‖ ^ 2) *
            ∑ χ ∈ s, ‖c χ‖ ^ 2 *
              ∑' ξ : {ξ : PontryaginDual G // 1 < ξ}, ‖a (posConeMulStrict χ ξ)‖ ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left
      _ ≤ (∑' χ : positiveCone G, ‖μ χ‖ ^ 2) *
            ∑ χ ∈ s, ‖c χ‖ ^ 2 * ∑' ζ : {ξ : PontryaginDual G // 1 < ξ}, ‖a ζ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ ↦ ?_)
            (tsum_nonneg fun _ ↦ sq_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (tsum_comp_le_tsum_of_inj ha_sum (fun _ ↦ sq_nonneg _)
              (posConeMulStrict_injective χ)) (sq_nonneg _)
      _ = (∑' χ : positiveCone G, ‖μ χ‖ ^ 2) *
            (∑' ζ : {ξ : PontryaginDual G // 1 < ξ}, ‖a ζ‖ ^ 2) * (∑ χ ∈ s, ‖c χ‖ ^ 2) := by
          rw [← Finset.sum_mul]
          ring
      _ = (‖(⟨μ, hμ2⟩ : lp (fun _ : positiveCone G ↦ ℂ) 2)‖ *
            ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ * ‖f‖) ^ 2 := by
          rw [tsum_norm_sq_eq_lp_norm_sq hμ2, tsum_norm_sq_eq_lp_norm_sq ha, ← hf_norm_sq]
          ring
  exact le_of_sq_le_sq hsq_le (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _))

/-- Unique continuous extension of a bounded linear map on `hardyTrigSpan G` to
`HardySpace G →L[ℂ] NegHardySpace G`. -/
def extendFromHardyTrigSpan (A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) (C : ℝ)
    (hbound : ∀ f : hardyTrigSpan G, ‖A₀ f‖ ≤ C * ‖f‖) :
    HardySpace G →L[ℂ] NegHardySpace G :=
  (A₀.mkContinuous C hbound).extend (hardyTrigSpan G).subtypeL

/-- Definitional unfolding of `extendFromHardyTrigSpan`. -/
theorem extendFromHardyTrigSpan_def (A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) (C : ℝ)
    (hbound : ∀ f : hardyTrigSpan G, ‖A₀ f‖ ≤ C * ‖f‖) :
    extendFromHardyTrigSpan A₀ C hbound =
      (A₀.mkContinuous C hbound).extend (hardyTrigSpan G).subtypeL := by
  rfl

/-- `extendFromHardyTrigSpan` restricts to `A₀` on `hardyTrigSpan G`. -/
theorem extendFromHardyTrigSpan_comp_subtype (A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G)
    (C : ℝ) (hbound : ∀ f : hardyTrigSpan G, ‖A₀ f‖ ≤ C * ‖f‖) :
    (extendFromHardyTrigSpan A₀ C hbound).toLinearMap.comp (hardyTrigSpan G).subtype = A₀ := by
  apply LinearMap.ext
  intro f
  exact ContinuousLinearMap.extend_eq (f := A₀.mkContinuous C hbound)
    denseRange_hardyTrigSpan_subtypeL isUniformInducing_hardyTrigSpan_subtypeL f

/-- Operator norm bound for `extendFromHardyTrigSpan`. -/
theorem norm_extendFromHardyTrigSpan_le (A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ f : hardyTrigSpan G, ‖A₀ f‖ ≤ C * ‖f‖) :
    ‖extendFromHardyTrigSpan A₀ C hbound‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  refine denseRange_hardyTrigSpan_subtypeL.induction_on x ?_ fun f ↦ ?_
  · exact isClosed_le (extendFromHardyTrigSpan A₀ C hbound).continuous.norm
      (continuous_const.mul continuous_norm)
  · have heq := ContinuousLinearMap.extend_eq (f := A₀.mkContinuous C hbound)
      denseRange_hardyTrigSpan_subtypeL isUniformInducing_hardyTrigSpan_subtypeL f
    change ‖extendFromHardyTrigSpan A₀ C hbound ((hardyTrigSpan G).subtypeL f)‖ ≤
      C * ‖(hardyTrigSpan G).subtypeL f‖
    rw [extendFromHardyTrigSpan_def, heq]
    exact hbound f

/-- Explicit bounded $\mu$-Hankel operator constructed from $\mu \in \ell^2(\widehat{G}_+)$ and
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$ via Parseval, Cauchy–Schwarz, and dense
extension from `hardyTrigSpan G`. -/
def muHankelOfMemLp {μ : positiveCone G → ℂ} (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    HardySpace G →L[ℂ] NegHardySpace G :=
  extendFromHardyTrigSpan (muHankelOnSpan μ ha)
    (‖(⟨μ, hμ2⟩ : lp (fun _ : positiveCone G ↦ ℂ) 2)‖ *
      ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖)
    (norm_apply_le_of_isMuHankelOnSpan hμ2 ha (isMuHankelOnSpan_muHankelOnSpan μ ha))

/-- Definitional unfolding of `muHankelOfMemLp`. -/
theorem muHankelOfMemLp_def {μ : positiveCone G → ℂ} (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    muHankelOfMemLp hμ2 ha =
      extendFromHardyTrigSpan (muHankelOnSpan μ ha)
        (‖(⟨μ, hμ2⟩ : lp (fun _ : positiveCone G ↦ ℂ) 2)‖ *
          ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖)
        (norm_apply_le_of_isMuHankelOnSpan hμ2 ha (isMuHankelOnSpan_muHankelOnSpan μ ha)) := by
  rfl

/-- `muHankelOfMemLp hμ2 ha` restricts on `hardyTrigSpan G` to `muHankelOnSpan μ ha`. -/
theorem muHankelOfMemLp_comp_subtype {μ : positiveCone G → ℂ} (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    (muHankelOfMemLp hμ2 ha).toLinearMap.comp (hardyTrigSpan G).subtype =
      muHankelOnSpan μ ha :=
  extendFromHardyTrigSpan_comp_subtype _ _ _

/-- The constructed operator `muHankelOfMemLp hμ2 ha` is $\mu$-Hankel with symbol $a$. -/
theorem isMuHankel_muHankelOfMemLp {μ : positiveCone G → ℂ} (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    IsMuHankel μ a (muHankelOfMemLp hμ2 ha) := by
  rw [isMuHankel_iff_isMuHankelOnSpan, muHankelOfMemLp_comp_subtype]
  exact isMuHankelOnSpan_muHankelOnSpan μ ha

/-- Operator norm bound for `muHankelOfMemLp hμ2 ha`. -/
theorem norm_muHankelOfMemLp_le {μ : positiveCone G → ℂ} (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2) :
    ‖muHankelOfMemLp hμ2 ha‖ ≤
      ‖(⟨μ, hμ2⟩ : lp (fun _ : positiveCone G ↦ ℂ) 2)‖ *
        ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ :=
  norm_extendFromHardyTrigSpan_le _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _

/-- Any bounded $\mu$-Hankel operator with $\mu \in \ell^2(\widehat{G}_+)$ and
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$ satisfies the $\ell^2$ norm bound
$\|A\| \le \|\mu\|_{\ell^2} \|a\|_{\ell^2}$. -/
theorem norm_le_of_isMuHankel {μ : positiveCone G → ℂ} (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2)
    {A : HardySpace G →L[ℂ] NegHardySpace G} (hA : IsMuHankel μ a A) :
    ‖A‖ ≤
      ‖(⟨μ, hμ2⟩ : lp (fun _ : positiveCone G ↦ ℂ) 2)‖ *
        ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ := by
  have heq : A = muHankelOfMemLp hμ2 ha :=
    eq_of_isMuNuHankel_eq ((isMuHankel_def _ _ _).mp hA)
      ((isMuHankel_def _ _ _).mp (isMuHankel_muHankelOfMemLp hμ2 ha))
  rw [heq]
  exact norm_muHankelOfMemLp_le hμ2 ha

/-- **Theorem `thm01`** (bounded existence equivalence): for a generalized semicharacter
$\mu \in \ell^2(\widehat{G}_+)$, a bounded $\mu$-Hankel operator with symbol $a$ exists iff
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$. -/
theorem thm01_iff {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ) (hμ2 : Memℓp μ 2)
    (a : {ξ : PontryaginDual G // 1 < ξ} → ℂ) :
    (∃ A : HardySpace G →L[ℂ] NegHardySpace G, IsMuHankel μ a A) ↔ Memℓp a 2 := by
  constructor
  · rintro ⟨A, hA⟩
    exact (memLp_two_of_isMuHankel hμ hA).1
  · intro ha
    exact ⟨muHankelOfMemLp hμ2 ha, isMuHankel_muHankelOfMemLp hμ2 ha⟩

private lemma comp_subtype_eq_of_isMuHankel_of_isMuHankelOnSpan {μ : positiveCone G → ℂ}
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G} (hA : IsMuHankel μ a A)
    (hA₀ : IsMuHankelOnSpan μ a A₀) :
    A.toLinearMap.comp (hardyTrigSpan G).subtype = A₀ := by
  refine (hardyTrigBasis G).ext fun χ ↦ ?_
  rw [hardyTrigBasis_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.subtype_apply]
  apply (negHardyBasis G).repr.injective
  apply lp.ext
  funext ξ
  rw [fourierCoeff_isMuHankel hA χ ξ, fourierCoeff_isMuHankelOnSpan hA₀ χ ξ]

/-- **Theorem `thm01`** (extension from `hardyTrigSpan G`): for a generalized semicharacter
$\mu \in \ell^2(\widehat{G}_+)$ and a $\mu$-Hankel operator $A_0$ on `hardyTrigSpan G`, $A_0$
extends to a bounded operator $A : H^2(G) \to H^2_-(G)$ iff
$a \in \ell^2(\widehat{G}_+ \setminus \{1\})$. -/
theorem thm01_extend {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ) (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G}
    (hA₀ : IsMuHankelOnSpan μ a A₀) :
    (∃ A : HardySpace G →L[ℂ] NegHardySpace G,
        A.toLinearMap.comp (hardyTrigSpan G).subtype = A₀) ↔
      Memℓp a 2 := by
  constructor
  · rintro ⟨A, hA⟩
    exact (memLp_two_of_isMuHankel hμ (isMuHankel_iff_isMuHankelOnSpan.mpr (hA ▸ hA₀))).1
  · intro ha
    exact ⟨muHankelOfMemLp hμ2 ha, comp_subtype_eq_of_isMuHankel_of_isMuHankelOnSpan
      (isMuHankel_muHankelOfMemLp hμ2 ha) hA₀⟩

/-- **Theorem `thm01`** (unique extension and norm bound): when $\mu \in \ell^2(\widehat{G}_+)$
and $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$, a $\mu$-Hankel operator $A_0$ on
`hardyTrigSpan G` admits a unique bounded extension $A : H^2(G) \to H^2_-(G)$, and it satisfies
$\|A\| \le \|\mu\|_{\ell^2} \|a\|_{\ell^2}$. -/
theorem thm01_unique {μ : positiveCone G → ℂ} (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} (ha : Memℓp a 2)
    {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G} (hA₀ : IsMuHankelOnSpan μ a A₀) :
    ∃! A : HardySpace G →L[ℂ] NegHardySpace G,
      A.toLinearMap.comp (hardyTrigSpan G).subtype = A₀ ∧
        ‖A‖ ≤
          ‖(⟨μ, hμ2⟩ : lp (fun _ : positiveCone G ↦ ℂ) 2)‖ *
            ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖ := by
  refine ⟨muHankelOfMemLp hμ2 ha,
    ⟨comp_subtype_eq_of_isMuHankel_of_isMuHankelOnSpan
        (isMuHankel_muHankelOfMemLp hμ2 ha) hA₀,
      norm_muHankelOfMemLp_le hμ2 ha⟩,
    fun A' ⟨hA', _⟩ ↦ eq_of_comp_hardyTrigSpan_eq hA'
      (comp_subtype_eq_of_isMuHankel_of_isMuHankelOnSpan
        (isMuHankel_muHankelOfMemLp hμ2 ha) hA₀)⟩

/-- **Theorem `thm01`** (full statement): for a generalized semicharacter
$\mu \in \ell^2(\widehat{G}_+)$, a $\mu$-Hankel operator $A_0$ on `hardyTrigSpan G` extends to
a bounded operator $H^2(G) \to H^2_-(G)$ iff $a \in \ell^2(\widehat{G}_+ \setminus \{1\})$, in
which case the bounded extension is unique and satisfies
$\|A\| \le \|\mu\|_{\ell^2} \|a\|_{\ell^2}$. -/
theorem thm01 {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ) (hμ2 : Memℓp μ 2)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A₀ : hardyTrigSpan G →ₗ[ℂ] NegHardySpace G}
    (hA₀ : IsMuHankelOnSpan μ a A₀) :
    ((∃ A : HardySpace G →L[ℂ] NegHardySpace G,
        A.toLinearMap.comp (hardyTrigSpan G).subtype = A₀) ↔ Memℓp a 2) ∧
      (∀ ha : Memℓp a 2, ∃! A : HardySpace G →L[ℂ] NegHardySpace G,
        A.toLinearMap.comp (hardyTrigSpan G).subtype = A₀ ∧
          ‖A‖ ≤
            ‖(⟨μ, hμ2⟩ : lp (fun _ : positiveCone G ↦ ℂ) 2)‖ *
              ‖(⟨a, ha⟩ : lp (fun _ : {ξ : PontryaginDual G // 1 < ξ} ↦ ℂ) 2)‖) :=
  ⟨thm01_extend hμ hμ2 hA₀, fun ha ↦ thm01_unique hμ2 ha hA₀⟩

end BoundednessTheorem

/-! ### 3. The Generalized Hankel Equation (`thm1`) -/

section GeneralizedHankelEquation

/-- **Generalized Hankel equation**: a bounded operator $A : H^2(G) \to H^2_-(G)$ satisfies
$A S_\chi = \mu(\chi) P_- \mathcal{S}_\chi A$ for every $\chi \in \widehat{G}_+$. -/
def IsMuHankelEq (μ : positiveCone G → ℂ) (A : HardySpace G →L[ℂ] NegHardySpace G) : Prop :=
  ∀ χ : positiveCone G,
    A ∘L posShift χ =
      μ χ • (projMinus G ∘L bilateralShift χ.1 ∘L (negHardySubmodule G).subtypeL ∘L A)

/-- Definitional unfolding of `IsMuHankelEq`. -/
theorem isMuHankelEq_def (μ : positiveCone G → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    IsMuHankelEq μ A ↔
      ∀ χ : positiveCone G,
        A ∘L posShift χ =
          μ χ • (projMinus G ∘L bilateralShift χ.1 ∘L (negHardySubmodule G).subtypeL ∘L A) := by
  rfl

/-- Characterization of `IsMuHankelEq` in terms of `ContinuousLinearMap.adjoint (negShift χ)`. -/
@[simp]
theorem isMuHankelEq_iff (μ : positiveCone G → ℂ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    IsMuHankelEq μ A ↔
      ∀ χ : positiveCone G,
        A ∘L posShift χ = μ χ • (ContinuousLinearMap.adjoint (negShift χ) ∘L A) := by
  simp only [isMuHankelEq_def, adjoint_negShift, ContinuousLinearMap.comp_assoc]

/-- Forward implication of Theorem `thm1`: every bounded $\mu$-Hankel operator with generalized
semicharacter $\mu$ satisfies the generalized Hankel equation `IsMuHankelEq μ A`. -/
theorem isMuHankelEq_of_isMuHankel {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : IsMuHankel μ a A) :
    IsMuHankelEq μ A := by
  rw [isMuHankelEq_iff]
  intro χ
  refine (hardyBasis G).ext_inner_apply (negHardyBasis G) fun ξ η ↦ ?_
  rw [ContinuousLinearMap.comp_apply, posShift_hardyBasis,
    (isMuHankel_iff μ a A).mp hA (χ * η) ξ, hμ.map_mul, posConeMulStrict_mul]
  rw [smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis]
  have hshift :
      (⟨χ.1 * ξ.1,
        lt_of_lt_of_le ξ.2 (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ.2))⟩ :
          {ζ : PontryaginDual G // 1 < ζ}) = posConeMulStrict χ ξ :=
    Subtype.ext (by simp)
  rw [hshift, (isMuHankel_iff μ a A).mp hA η (posConeMulStrict χ ξ), mul_assoc]

/-- Converse implication of Theorem `thm1`: a bounded operator satisfying `IsMuHankelEq μ A`
is $\mu$-Hankel with symbol $a(\xi) = \langle \overline{\xi}, A \chi_0 \rangle$ (Lean inner
product `⟪negHardyBasis G ξ, A (hardyBasis G 1)⟫_ℂ`). -/
theorem isMuHankel_of_isMuHankelEq {μ : positiveCone G → ℂ}
    {A : HardySpace G →L[ℂ] NegHardySpace G} (hEq : IsMuHankelEq μ A) :
    IsMuHankel μ (fun ξ ↦ ⟪negHardyBasis G ξ, A (hardyBasis G 1)⟫_ℂ) A := by
  rw [isMuHankel_iff]
  intro χ ξ
  have hpos : hardyBasis G χ = posShift χ (hardyBasis G 1) := by
    rw [posShift_hardyBasis, mul_one]
  have hshift :
      (⟨χ.1 * ξ.1,
        lt_of_lt_of_le ξ.2 (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ.2))⟩ :
          {ζ : PontryaginDual G // 1 < ζ}) = posConeMulStrict χ ξ :=
    Subtype.ext (by simp)
  calc ⟪negHardyBasis G ξ, A (hardyBasis G χ)⟫_ℂ
      = ⟪negHardyBasis G ξ, (A ∘L posShift χ) (hardyBasis G 1)⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ← hpos]
    _ = ⟪negHardyBasis G ξ,
          (μ χ • (ContinuousLinearMap.adjoint (negShift χ) ∘L A)) (hardyBasis G 1)⟫_ℂ := by
          rw [(isMuHankelEq_iff μ A).mp hEq χ]
    _ = μ χ * ⟪negHardyBasis G (posConeMulStrict χ ξ), A (hardyBasis G 1)⟫_ℂ := by
          rw [smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right,
            ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis, hshift]

/-- **Theorem `thm1`** (generalized Hankel equation): for a generalized semicharacter $\mu$, a
bounded operator $A : H^2(G) \to H^2_-(G)$ is $\mu$-Hankel for some symbol $a$ iff $A$ satisfies
the generalized Hankel equation $A S_\chi = \mu(\chi) P_- \mathcal{S}_\chi A$ for all
$\chi \in \widehat{G}_+$. -/
theorem thm1 {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    (A : HardySpace G →L[ℂ] NegHardySpace G) :
    (∃ a : {ξ : PontryaginDual G // 1 < ξ} → ℂ, IsMuHankel μ a A) ↔ IsMuHankelEq μ A :=
  ⟨fun ⟨_, ha⟩ ↦ isMuHankelEq_of_isMuHankel hμ ha,
    fun hEq ↦ ⟨_, isMuHankel_of_isMuHankelEq hEq⟩⟩

end GeneralizedHankelEquation

end BoundednessAndGHE

end Papers.arxiv_2208_06215
