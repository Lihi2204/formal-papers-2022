module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajit Desai, "Solving Stochastic PDEs Using
   FEniCS and UQtk", arXiv:2209.07882, https://arxiv.org/abs/2209.07882. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2209_07882.PolynomialChaos

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Non-Intrusive SSFEM and Smolyak Sparse Grid Gauss–Hermite Quadrature

This module formalizes Section 3.2 of Ajit Desai, *Solving Stochastic PDEs
Using FEniCS and UQtk* (`arXiv:2209.07882`), under standard Lean axioms. It covers:

1. **NISP Galerkin projection (`eq:apn_NISPpce`)**: exact recovery of PCE coefficients by `L²`
   orthogonal projection against multidimensional Hermite chaos polynomials, both for finite
   expansions and for arbitrary `L²(stdGaussianPi L)` random fields via the multivariate Gaussian
   Hermite Hilbert basis (`TauCeti.hasSum_gaussianHermitePi_expansion`).
2. **1D Probabilists' Gauss–Hermite quadrature (`eq:sg1D`, `table:sparseGrid`)**: the standard
   Gaussian integral functional `stdGaussianIntegralLinearMap`, ascending probabilists' Hermite
   quadrature nodes `gaussHermiteNode` and positive Christoffel weights `gaussHermiteWeight`,
   exactness for polynomials of degree `< 2 * l`, and exact symbolic verification of levels
   `l = 1, 2, 3` (`table:sparseGrid`).
3. **Smolyak sparse grid quadrature (`eq:sparseNodes`, `table:l2d2sparseGrid`, `alg:nisp_algo`)**:
   tensor-product quadrature `tensorGaussHermiteQuad`, Smolyak index set `smolyakLevelSet`,
   combination coefficients `smolyakCoeff`, sparse grid quadrature `smolyakQuad`, sparse nodal set
   `smolyakNodes`, Smolyak combination and exactness theorems for arbitrary dimension `d ≥ 1` and
   level `l ≥ 1` (covering total polynomial degree `≤ 2 * l - 1`), exact 13-point verification at
   `d = 2, l = 3` (`table:l2d2sparseGrid`), and exact NISP PCE coefficient recovery `nispCoeff`
   (`alg:nisp_algo`).

## Main declarations

* `Papers.arxiv_2209_07882.integral_multiHermite_sq_pos`,
  `Papers.arxiv_2209_07882.nisp_projection_eq_coeff`,
  `Papers.arxiv_2209_07882.pceIndexedExpansion_coeff_eq_galerkin`,
  `Papers.arxiv_2209_07882.nisp_projection_Lp_eq_coeff`,
  `Papers.arxiv_2209_07882.hasSum_nisp_expansion`.
* `Papers.arxiv_2209_07882.stdGaussianIntegralLinearMap`,
  `Papers.arxiv_2209_07882.gaussHermiteNode`,
  `Papers.arxiv_2209_07882.gaussHermiteWeight`,
  `Papers.arxiv_2209_07882.gaussHermiteQuad1D`,
  `Papers.arxiv_2209_07882.gaussHermiteWeight_pos`,
  `Papers.arxiv_2209_07882.gaussHermiteQuad1D_exact`,
  `Papers.arxiv_2209_07882.sum_gaussHermiteWeight_eq_one`,
  `Papers.arxiv_2209_07882.gaussHermiteNode_one`,
  `Papers.arxiv_2209_07882.gaussHermiteWeight_one`,
  `Papers.arxiv_2209_07882.gaussHermiteNode_two`,
  `Papers.arxiv_2209_07882.gaussHermiteWeight_two`,
  `Papers.arxiv_2209_07882.gaussHermiteNode_three`,
  `Papers.arxiv_2209_07882.gaussHermiteWeight_three`.
* `Papers.arxiv_2209_07882.tensorGaussHermiteQuad`,
  `Papers.arxiv_2209_07882.tensorGaussHermiteQuad_prod`,
  `Papers.arxiv_2209_07882.smolyakLevelSet`, `Papers.arxiv_2209_07882.smolyakCoeff`,
  `Papers.arxiv_2209_07882.smolyakQuad`, `Papers.arxiv_2209_07882.smolyakNodes`,
  `Papers.arxiv_2209_07882.smolyakQuad_const`,
  `Papers.arxiv_2209_07882.smolyakQuad_exact_of_tensor`,
  `Papers.arxiv_2209_07882.smolyakQuad_exact_multiHermite_mul`,
  `Papers.arxiv_2209_07882.smolyakQuad_two_three_eq`,
  `Papers.arxiv_2209_07882.smolyakSubLevelSet_biUnion_two_three_eq`,
  `Papers.arxiv_2209_07882.nispCoeff`, `Papers.arxiv_2209_07882.nispCoeff_eq_coeff`.

## Source correspondence

Corresponds to `myArxivTemplate.tex`, Section 3.2, lines 762–930:
* : `nisp_projection_eq_coeff`, `pceIndexedExpansion_coeff_eq_galerkin`,
  `nisp_projection_Lp_eq_coeff`, `hasSum_nisp_expansion`.
* : `gaussHermiteQuad1D`, `gaussHermiteQuad1D_exact`.
* : `gaussHermiteNode_one`, `gaussHermiteWeight_one`,
  `gaussHermiteNode_two`, `gaussHermiteWeight_two`, `gaussHermiteNode_three`,
  `gaussHermiteWeight_three`.
* : `smolyakLevelSet`, `smolyakNodes`,
  `smolyakSubLevelSet_biUnion_two_three_eq`.
* : `smolyakQuad_two_three_eq`.
* , : `nispCoeff`, `nispCoeff_eq_coeff`.

## Formalization Notes

The following discrepancies in `arXiv:2209.07882`, Section 3.2 (`myArxivTemplate.tex`, lines
762–930), are noted:
1. In `eq:apn_NISPpce` (line 766), the middle denominator prints `< \Psi_j(\xi) \Psi_k(\xi) >`
   rather than `< \Psi_k(\xi)^2 >` (the text immediately clarifies that `< \Psi_j \Psi_k >` is
   nonzero only for `j = k` and writes `< \Psi_k^2 >` in the third expression).
2. In `table:l2d2sparseGrid` (lines 818–821), the table headers print `\Theta_2^{(2)}` and
   `\mathcal{W}_2^{(2)}` instead of level `l = 3` (`\Theta_3^{(2)}` and `\mathcal{W}_3^{(2)}`),
   consistent with the caption and text. Both `table:sparseGrid` and `table:l2d2sparseGrid` also
   round irrational/rational values (`±√3` to `±1.7321`/`±1.732`, `1/6` to `0.167`, `2/3` to
   `0.667`, `4/3` to `1.333`, so the printed weights in `table:l2d2sparseGrid` sum to `1.001`
   rather than `1`). Exact symbolic values are used in the formalization.
-/

@[expose] public section

namespace Papers.arxiv_2209_07882

open MeasureTheory ProbabilityTheory Polynomial
open scoped Nat BigOperators

/-! ## Section 3.2 (Part 1): NISP Galerkin Projection Formula -/

section NISPProjection

/-- Every multidimensional Hermite chaos polynomial has strictly positive `L²(stdGaussianPi L)`
variance `∫ Ψ_α(ξ)² dγ^L(ξ) = ∏ i, (α i)! > 0`. -/
theorem integral_multiHermite_sq_pos {L : ℕ} (α : Fin L → ℕ) :
    0 < ∫ ξ : Fin L → ℝ, multiHermite α ξ ^ 2 ∂(stdGaussianPi L) := by
  rw [integral_multiHermite_sq]
  exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (α i).factorial_pos

/-- **NISP Galerkin projection formula** for any finite multidimensional Hermite chaos expansion
`u(ξ) = ∑ j, u_hat j * Ψ_{α j}(ξ)` with injective multi-index map `α`. -/
theorem nisp_projection_eq_coeff {L Pu : ℕ} {α : Fin Pu → Fin L → ℕ}
    (hα : Function.Injective α) (u_hat : Fin Pu → ℝ) (u : (Fin L → ℝ) → ℝ)
    (hu : ∀ ξ : Fin L → ℝ, u ξ = ∑ j : Fin Pu, u_hat j * multiHermite (α j) ξ)
    (k : Fin Pu) :
    (∫ ξ : Fin L → ℝ, u ξ * multiHermite (α k) ξ ∂(stdGaussianPi L)) /
        (∫ ξ : Fin L → ℝ, multiHermite (α k) ξ ^ 2 ∂(stdGaussianPi L)) = u_hat k := by
  have hfun : (fun ξ : Fin L → ℝ ↦ u ξ * multiHermite (α k) ξ) =
      fun ξ : Fin L → ℝ ↦
        ∑ j : Fin Pu, u_hat j * (multiHermite (α j) ξ * multiHermite (α k) ξ) := by
    ext ξ
    rw [hu ξ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin Pu)),
      Integrable (fun ξ : Fin L → ℝ ↦
        u_hat j * (multiHermite (α j) ξ * multiHermite (α k) ξ)) (stdGaussianPi L) :=
    fun j _ ↦ (integrable_multiHermite_mul (α j) (α k)).const_mul (u_hat j)
  rw [hfun, integral_finsetSum _ hint]
  have hsum :
      (∑ j : Fin Pu,
        ∫ ξ : Fin L → ℝ, u_hat j * (multiHermite (α j) ξ * multiHermite (α k) ξ)
          ∂(stdGaussianPi L)) =
        u_hat k * ∫ ξ : Fin L → ℝ, multiHermite (α k) ξ ^ 2 ∂(stdGaussianPi L) := by
    rw [Finset.sum_eq_single k]
    · simp_rw [integral_const_mul, sq]
    · intro j _ hjk
      rw [integral_const_mul, integral_multiHermite_mul, ite_eq_right (hα.ne hjk), mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum, mul_div_cancel_right₀ _ (integral_multiHermite_sq_pos (α k)).ne']

/-- **NISP Galerkin projection formula** for `pceIndexedExpansion`. -/
theorem pceIndexedExpansion_coeff_eq_galerkin {L p : ℕ}
    (u_hat : Fin (pceTermCount L p) → ℝ) (k : Fin (pceTermCount L p)) :
    (∫ ξ : Fin L → ℝ,
        pceIndexedExpansion L p u_hat ξ * multiHermite (pceBasisIndex L p k : Fin L →₀ ℕ) ξ
          ∂(stdGaussianPi L)) /
        (∫ ξ : Fin L → ℝ, multiHermite (pceBasisIndex L p k : Fin L →₀ ℕ) ξ ^ 2
          ∂(stdGaussianPi L)) =
      u_hat k := by
  refine nisp_projection_eq_coeff (fun j₁ j₂ h ↦ ?_) u_hat (pceIndexedExpansion L p u_hat)
    (fun ξ ↦ pceIndexedExpansion_def L p u_hat ξ) k
  exact (pceBasisIndex L p).injective (Subtype.ext (DFunLike.coe_injective h))

private lemma coeFn_finset_sum_ae {ι α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ j ∈ s, f j) =ᵐ[μ] fun x ↦ ∑ j ∈ s, (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum]

/-- **NISP Galerkin projection formula** in `L²(stdGaussianPi L)` for a finite PCE vector
`u = ∑ j, u_hat j • multiHermiteLp (α j)`. -/
theorem nisp_projection_Lp_eq_coeff {L Pu : ℕ} {α : Fin Pu → Fin L → ℕ}
    (hα : Function.Injective α) (u_hat : Fin Pu → ℝ) (u : Lp ℝ 2 (stdGaussianPi L))
    (hu : u = ∑ j : Fin Pu, u_hat j • multiHermiteLp (α j)) (k : Fin Pu) :
    (∫ ξ : Fin L → ℝ, u ξ * multiHermite (α k) ξ ∂(stdGaussianPi L)) /
        (∫ ξ : Fin L → ℝ, multiHermite (α k) ξ ^ 2 ∂(stdGaussianPi L)) = u_hat k := by
  have hae : (fun ξ : Fin L → ℝ ↦ u ξ * multiHermite (α k) ξ) =ᵐ[stdGaussianPi L]
      fun ξ : Fin L → ℝ ↦
        (∑ j : Fin Pu, u_hat j * multiHermite (α j) ξ) * multiHermite (α k) ξ := by
    have hcoeff : ∀ j : Fin Pu,
        ⇑(u_hat j • multiHermiteLp (α j)) =ᵐ[stdGaussianPi L]
          fun ξ : Fin L → ℝ ↦ u_hat j * multiHermite (α j) ξ := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (u_hat j) (multiHermiteLp (α j)),
        coeFn_multiHermiteLp (α j)] with ξ hs hm
      rw [hs, Pi.smul_apply, hm, smul_eq_mul]
    have hsum_ae : ⇑(∑ j : Fin Pu, u_hat j • multiHermiteLp (α j)) =ᵐ[stdGaussianPi L]
        fun ξ : Fin L → ℝ ↦ ∑ j : Fin Pu, u_hat j * multiHermite (α j) ξ := by
      have hfin : ⇑(∑ j : Fin Pu, u_hat j • multiHermiteLp (α j)) =ᵐ[stdGaussianPi L]
          fun ξ : Fin L → ℝ ↦ ∑ j : Fin Pu, (u_hat j • multiHermiteLp (α j)) ξ :=
        coeFn_finset_sum_ae Finset.univ fun j ↦ u_hat j • multiHermiteLp (α j)
      filter_upwards [hfin, ae_all_iff.mpr hcoeff] with ξ h1 h2
      rw [h1]
      exact Finset.sum_congr rfl fun j _ ↦ h2 j
    filter_upwards [hsum_ae] with ξ hξ
    rw [hu, hξ]
  rw [integral_congr_ae hae]
  exact nisp_projection_eq_coeff hα u_hat
    (fun ξ ↦ ∑ j : Fin Pu, u_hat j * multiHermite (α j) ξ) (fun _ ↦ rfl) k

/-- **Complete `L²(stdGaussianPi L)` NISP expansion**: every `u ∈ L²(stdGaussianPi L)` equals the
unconditional `L²` sum of `(⟨u Ψ_α⟩ / ⟨Ψ_α²⟩) • multiHermiteLp α`. -/
theorem hasSum_nisp_expansion {L : ℕ} (u : Lp ℝ 2 (stdGaussianPi L)) :
    HasSum (fun α : Fin L → ℕ ↦
      ((∫ ξ : Fin L → ℝ, u ξ * multiHermite α ξ ∂(stdGaussianPi L)) /
        (∫ ξ : Fin L → ℝ, multiHermite α ξ ^ 2 ∂(stdGaussianPi L))) •
        multiHermiteLp α)
      u := by
  have hexp := TauCeti.hasSum_gaussianHermitePi_expansion (𝕜 := ℝ) (ι := Fin L) u
  refine hexp.congr_fun fun α ↦ ?_
  rw [← TauCeti.gaussianHermitePiBasis_apply, multiHermiteLp_eq_smul_basis α, smul_smul]
  congr 1
  have hint :
      (∫ x : Fin L → ℝ, (∏ i : Fin L,
          (aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i)! : ℝ))) * u x
          ∂(stdGaussianPi L)) =
        (∏ i : Fin L, Real.sqrt ((α i)! : ℝ))⁻¹ *
          ∫ ξ : Fin L → ℝ, u ξ * multiHermite α ξ ∂(stdGaussianPi L) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [multiHermite_apply]
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, TauCeti.eval_hermiteℝ,
      ← Finset.prod_inv_distrib]
    ring
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hint ⊢
  rw [hint, integral_multiHermite_sq]
  have hsq : (∏ i : Fin L, Real.sqrt ((α i)! : ℝ)) * (∏ i : Fin L, Real.sqrt ((α i)! : ℝ)) =
      ∏ i : Fin L, ((α i)! : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hne : (∏ i : Fin L, Real.sqrt ((α i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (α i).factorial_pos)).ne'
  rw [← hsq]
  field_simp [hne]

end NISPProjection

/-! ## Section 3.2 (Part 2): 1D Probabilists' Gauss–Hermite Quadrature -/

section GaussHermite1D

/-- Standard Gaussian integral linear functional `p ↦ ∫ x, p(x) dγ(x)` on `ℝ[X]` with respect
to `gaussianReal 0 1`. -/
noncomputable def stdGaussianIntegralLinearMap : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x : ℝ, p.eval x ∂(gaussianReal 0 1)
  map_add' p q := by
    simp only [Polynomial.eval_add]
    exact integral_add (integrable_eval_gaussianReal p) (integrable_eval_gaussianReal q)
  map_smul' r p := by
    simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul r _

/-- Definitional formula for `stdGaussianIntegralLinearMap`. -/
theorem stdGaussianIntegralLinearMap_def (p : ℝ[X]) :
    stdGaussianIntegralLinearMap p = ∫ x : ℝ, p.eval x ∂(gaussianReal 0 1) :=
  rfl

/-- Application formula for `stdGaussianIntegralLinearMap`. -/
@[simp, grind =]
theorem stdGaussianIntegralLinearMap_apply (p : ℝ[X]) :
    stdGaussianIntegralLinearMap p = ∫ x : ℝ, p.eval x ∂(gaussianReal 0 1) :=
  rfl

/-- Every nonzero polynomial has strictly positive integral of its square against `N(0, 1)`. -/
theorem stdGaussianIntegralLinearMap_sq_pos (q : ℝ[X]) (hq : q ≠ 0) :
    0 < stdGaussianIntegralLinearMap (q ^ 2) := by
  have hex : ∃ x₀ : ℝ, q.eval x₀ ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    refine ⟨x₀, fun hev ↦ hx₀ ?_⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hev)
  obtain ⟨x₀, hx₀⟩ := hex
  let g : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x * (q.eval x) ^ 2
  have hg_cont : Continuous g := by
    rw [show g = fun x ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) *
        (q.eval x) ^ 2 from by
      ext x; simp only [g, TauCeti.Probability.gaussianPDFReal_zero_one]]
    fun_prop
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦
    mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (sq_nonneg _)
  have hg_int : Integrable g volume := by
    have h1 : Integrable (fun x : ℝ ↦ (q ^ 2).eval x) (gaussianReal 0 1) :=
      integrable_eval_gaussianReal (q ^ 2)
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at h1
    simpa only [smul_eq_mul, Polynomial.eval_pow] using h1
  have hg_pos : 0 < g x₀ :=
    mul_pos (gaussianPDFReal_pos 0 1 x₀ one_ne_zero) (sq_pos_of_ne_zero hx₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g x₀ / 2)
    (half_pos hg_pos)
  have hbound : ∀ x ∈ Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), g x₀ / 2 ≤ g x := by
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hclose := hδ hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith [hclose.1]
  have hle_set : (g x₀ / 2) * δ ≤ ∫ x in Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), g x := by
    have hconst : ∫ _ in Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), (g x₀ / 2) = (g x₀ / 2) * δ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hg_int.integrableOn measurableSet_Icc hbound
  have hle_all : ∫ x in Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), g x ≤ ∫ x, g x :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nonneg)
  have hI_eq : stdGaussianIntegralLinearMap (q ^ 2) = ∫ x, g x := by
    rw [stdGaussianIntegralLinearMap_apply, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, Polynomial.eval_pow, g]
  rw [hI_eq]
  have hpos_prod : 0 < (g x₀ / 2) * δ := mul_pos (half_pos hg_pos) hδ_pos
  linarith

private lemma exists_sum_C_mul_hermiteℝ_of_degree_lt {M : ℕ} :
    ∀ {Q : ℝ[X]}, Q.degree < M →
      ∃ α : ℕ → ℝ, Q = ∑ k ∈ Finset.range M, C (α k) * TauCeti.hermiteℝ k := by
  induction M with
  | zero =>
    intro Q hQ
    refine ⟨fun _ ↦ 0, ?_⟩
    by_contra hne
    rw [Finset.sum_range_zero] at hne
    rw [degree_eq_natDegree hne] at hQ
    exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hQ)
  | succ m ih =>
    intro Q hQ
    have hm_deg : (TauCeti.hermiteℝ m).degree = m := TauCeti.degree_hermiteℝ m
    have hm_ne : TauCeti.hermiteℝ m ≠ 0 := hermiteℝ_ne_zero m
    let c : ℝ := Q.coeff m / (TauCeti.hermiteℝ m).leadingCoeff
    let R : ℝ[X] := Q - C c * TauCeti.hermiteℝ m
    have hR_deg : R.degree < m := by
      by_contra hge
      push Not at hge
      have hR0 : R ≠ 0 := degree_ne_bot.mp (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
      have hk : m ≤ R.natDegree := by
        rw [degree_eq_natDegree hR0] at hge
        exact_mod_cast hge
      refine leadingCoeff_ne_zero.mpr hR0 ?_
      rw [leadingCoeff]
      rcases eq_or_lt_of_le hk with heq | hgt
      · dsimp only [R, c]
        rw [← heq, coeff_sub, coeff_C_mul,
          show (TauCeti.hermiteℝ m).coeff m = (TauCeti.hermiteℝ m).leadingCoeff by
            rw [leadingCoeff, natDegree_hermiteℝ m],
          div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hm_ne), sub_self]
      · dsimp only [R]
        rw [coeff_sub, coeff_C_mul,
          coeff_eq_zero_of_degree_lt (hQ.trans_le (by exact_mod_cast hgt)),
          coeff_eq_zero_of_degree_lt (by rw [hm_deg]; exact_mod_cast hgt),
          mul_zero, sub_zero]
    obtain ⟨α, hα⟩ := ih hR_deg
    refine ⟨fun k ↦ if k < m then α k else c, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_right (lt_irrefl m),
      show ∑ k ∈ Finset.range m, C (if k < m then α k else c) * TauCeti.hermiteℝ k = R by
        rw [hα]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.mp hk)]]
    exact (sub_add_cancel Q (C c * TauCeti.hermiteℝ m)).symm

private lemma stdGaussianIntegralLinearMap_hermiteℝ_mul_eq_zero {l : ℕ} {Q : ℝ[X]}
    (hQ : Q.degree < l) :
    stdGaussianIntegralLinearMap (TauCeti.hermiteℝ l * Q) = 0 := by
  obtain ⟨α, hα⟩ := exists_sum_C_mul_hermiteℝ_of_degree_lt hQ
  rw [hα, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [show TauCeti.hermiteℝ l * (C (α k) * TauCeti.hermiteℝ k) =
      α k • (TauCeti.hermiteℝ l * TauCeti.hermiteℝ k) by rw [smul_eq_C_mul]; ring,
    map_smul, smul_eq_mul, stdGaussianIntegralLinearMap_apply]
  simp_rw [Polynomial.eval_mul]
  rw [integral_hermiteℝ_mul_gaussianReal, ite_eq_right (Finset.mem_range.mp hk).ne', mul_zero]

private lemma hermiteℝ_eq_C_mul_nodal (l : ℕ) :
    TauCeti.hermiteℝ l =
      C (TauCeti.hermiteℝ l).leadingCoeff *
        Lagrange.nodal Finset.univ (Polynomial.probabilistsHermiteZero l) := by
  have hne : TauCeti.hermiteℝ l ≠ 0 := hermiteℝ_ne_zero l
  have hsub : Finset.univ.image (Polynomial.probabilistsHermiteZero l) ⊆
      (TauCeti.hermiteℝ l).roots.toFinset := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    exact eval_probabilistsHermiteZero l j
  have hcard_img :
      (Finset.univ.image (Polynomial.probabilistsHermiteZero l)).card = l := by
    rw [Finset.card_image_of_injective _ (strictMono_probabilistsHermiteZero l).injective,
      Finset.card_fin]
  have hcard_roots : (TauCeti.hermiteℝ l).roots.toFinset.card = l :=
    card_roots_toFinset_hermiteℝ l
  have hval : (TauCeti.hermiteℝ l).roots.toFinset.val = (TauCeti.hermiteℝ l).roots :=
    Multiset.dedup_eq_self.mpr (nodup_roots_hermiteℝ l)
  conv_lhs => rw [(splits_hermiteℝ l).eq_prod_roots, ← hval]
  congr 1
  rw [(Finset.eq_of_subset_of_card_le hsub (by rw [hcard_roots, hcard_img])).symm, Lagrange.nodal]
  exact Finset.prod_image fun i _ j _ hij ↦
    (strictMono_probabilistsHermiteZero l).injective hij

/-- The `l`-point 1D probabilists' Gauss–Hermite quadrature nodes `r_l^q`, ordered strictly
increasingly. -/
noncomputable def gaussHermiteNode (l : ℕ) : Fin l → ℝ :=
  Polynomial.probabilistsHermiteZero l

/-- Definitional formula for `gaussHermiteNode`. -/
theorem gaussHermiteNode_def (l : ℕ) :
    gaussHermiteNode l = Polynomial.probabilistsHermiteZero l :=
  rfl

/-- Strict monotonicity of the 1D Gauss–Hermite quadrature nodes. -/
theorem strictMono_gaussHermiteNode (l : ℕ) : StrictMono (gaussHermiteNode l) :=
  strictMono_probabilistsHermiteZero l

/-- Injectivity of the 1D Gauss–Hermite quadrature nodes. -/
theorem gaussHermiteNode_injective (l : ℕ) : Function.Injective (gaussHermiteNode l) :=
  (strictMono_gaussHermiteNode l).injective

/-- Every 1D Gauss–Hermite quadrature node is a root of `TauCeti.hermiteℝ l`. -/
theorem eval_gaussHermiteNode (l : ℕ) (q : Fin l) :
    (TauCeti.hermiteℝ l).eval (gaussHermiteNode l q) = 0 :=
  eval_probabilistsHermiteZero l q

/-- Reflection symmetry of 1D Gauss–Hermite quadrature nodes. -/
theorem gaussHermiteNode_rev (l : ℕ) (q : Fin l) :
    gaussHermiteNode l (Fin.rev q) = -gaussHermiteNode l q :=
  probabilistsHermiteZero_rev l q

/-- For odd level `2 * k + 1`, the middle 1D Gauss–Hermite node is `0`. -/
theorem gaussHermiteNode_mid_odd (k : ℕ) :
    gaussHermiteNode (2 * k + 1) ⟨k, by omega⟩ = 0 :=
  probabilistsHermiteZero_mid_odd k

/-- The `l`-point 1D probabilists' Gauss–Hermite quadrature weights `w_l^q`, defined as the
Christoffel numbers of `stdGaussianIntegralLinearMap` at `gaussHermiteNode l`. -/
noncomputable def gaussHermiteWeight (l : ℕ) : Fin l → ℝ :=
  Polynomial.christoffelNumber stdGaussianIntegralLinearMap (gaussHermiteNode l)

/-- Definitional formula for `gaussHermiteWeight`. -/
theorem gaussHermiteWeight_def (l : ℕ) :
    gaussHermiteWeight l =
      Polynomial.christoffelNumber stdGaussianIntegralLinearMap (gaussHermiteNode l) :=
  rfl

/-- **Positivity of 1D Gauss–Hermite quadrature weights**: `0 < gaussHermiteWeight l q` for every
`l` and `q : Fin l`. -/
theorem gaussHermiteWeight_pos (l : ℕ) (q : Fin l) : 0 < gaussHermiteWeight l q :=
  christoffelNumber_pos (leadingCoeff_ne_zero.mpr (hermiteℝ_ne_zero l))
    (gaussHermiteNode_injective l) (hermiteℝ_eq_C_mul_nodal l)
    (fun _ hQ ↦ stdGaussianIntegralLinearMap_hermiteℝ_mul_eq_zero hQ)
    stdGaussianIntegralLinearMap_sq_pos q

/-- The `l`-point 1D Gauss–Hermite quadrature rule `Q_l^{(1)} f = ∑ q, f(r_l^q) w_l^q`. -/
noncomputable def gaussHermiteQuad1D (l : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ q : Fin l, f (gaussHermiteNode l q) * gaussHermiteWeight l q

/-- Definitional formula for `gaussHermiteQuad1D`. -/
theorem gaussHermiteQuad1D_def (l : ℕ) (f : ℝ → ℝ) :
    gaussHermiteQuad1D l f = ∑ q : Fin l, f (gaussHermiteNode l q) * gaussHermiteWeight l q :=
  rfl

/-- Evaluation formula for `gaussHermiteQuad1D`. -/
@[simp, grind =]
theorem gaussHermiteQuad1D_apply (l : ℕ) (f : ℝ → ℝ) :
    gaussHermiteQuad1D l f = ∑ q : Fin l, f (gaussHermiteNode l q) * gaussHermiteWeight l q :=
  rfl

/-- Linearity of `gaussHermiteQuad1D` under addition. -/
theorem gaussHermiteQuad1D_add (l : ℕ) (f g : ℝ → ℝ) :
    gaussHermiteQuad1D l (fun x ↦ f x + g x) = gaussHermiteQuad1D l f + gaussHermiteQuad1D l g := by
  simp only [gaussHermiteQuad1D_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `gaussHermiteQuad1D` under scalar multiplication. -/
theorem gaussHermiteQuad1D_const_mul (l : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    gaussHermiteQuad1D l (fun x ↦ c * f x) = c * gaussHermiteQuad1D l f := by
  simp only [gaussHermiteQuad1D_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Linearity of `gaussHermiteQuad1D` over finite sums. -/
theorem gaussHermiteQuad1D_sum {ι : Type*} (l : ℕ) (s : Finset ι) (f : ι → ℝ → ℝ) :
    gaussHermiteQuad1D l (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, gaussHermiteQuad1D l (f i) := by
  simp only [gaussHermiteQuad1D_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Exactness of 1D Gauss–Hermite quadrature**: for every real polynomial `p` with
`p.degree < 2 * l`, `gaussHermiteQuad1D l (fun x ↦ p.eval x) = ∫ x, p.eval x dγ(x)`. -/
theorem gaussHermiteQuad1D_exact {l : ℕ} {p : ℝ[X]} (hp : p.degree < 2 * l) :
    gaussHermiteQuad1D l (fun x ↦ p.eval x) = ∫ x : ℝ, p.eval x ∂(gaussianReal 0 1) := by
  rw [← stdGaussianIntegralLinearMap_apply,
    quadrature_exact_of_degree_lt_two_mul (leadingCoeff_ne_zero.mpr (hermiteℝ_ne_zero l))
      (gaussHermiteNode_injective l) (hermiteℝ_eq_C_mul_nodal l)
      (fun _ hQ ↦ stdGaussianIntegralLinearMap_hermiteℝ_mul_eq_zero hQ) hp,
    gaussHermiteQuad1D_def]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm, gaussHermiteWeight_def]

/-- For every `0 < l`, the 1D Gauss–Hermite quadrature weights sum to `1`. -/
theorem sum_gaussHermiteWeight_eq_one {l : ℕ} (hl : 0 < l) :
    ∑ q : Fin l, gaussHermiteWeight l q = 1 := by
  have hdeg : (1 : ℝ[X]).degree < 2 * l := by
    rw [degree_one]
    exact_mod_cast (by omega : 0 < 2 * l)
  have h := gaussHermiteQuad1D_exact (l := l) (p := 1) hdeg
  simpa [gaussHermiteQuad1D_apply] using h

/-- For `0 < l`, `gaussHermiteQuad1D l` preserves constant functions. -/
theorem gaussHermiteQuad1D_const {l : ℕ} (hl : 0 < l) (c : ℝ) :
    gaussHermiteQuad1D l (fun _ ↦ c) = c := by
  rw [gaussHermiteQuad1D_def, ← Finset.mul_sum, sum_gaussHermiteWeight_eq_one hl, mul_one]

/-- Exact 1D Gauss–Hermite node at level `l = 1`: `r_1^0 = 0`. -/
theorem gaussHermiteNode_one : gaussHermiteNode 1 0 = 0 :=
  probabilistsHermiteZero_one

/-- Exact 1D Gauss–Hermite weight at level `l = 1`: `w_1^0 = 1`. -/
theorem gaussHermiteWeight_one : gaussHermiteWeight 1 0 = 1 := by
  have h := sum_gaussHermiteWeight_eq_one (l := 1) one_pos
  simpa using h

/-- Exact 1D Gauss–Hermite nodes at level `l = 2`: `r_2^0 = -1` and `r_2^1 = 1`. -/
theorem gaussHermiteNode_two :
    gaussHermiteNode 2 0 = -1 ∧ gaussHermiteNode 2 1 = 1 :=
  probabilistsHermiteZero_two

/-- Exact 1D Gauss–Hermite node vector at level `l = 2`: `gaussHermiteNode 2 = ![-1, 1]`. -/
theorem gaussHermiteNode_two_eq : gaussHermiteNode 2 = ![-1, 1] := by
  ext q
  fin_cases q
  · exact gaussHermiteNode_two.1
  · exact gaussHermiteNode_two.2

/-- Exact 1D Gauss–Hermite weights at level `l = 2`: `w_2^0 = 1 / 2` and `w_2^1 = 1 / 2`. -/
theorem gaussHermiteWeight_two :
    gaussHermiteWeight 2 0 = 1 / 2 ∧ gaussHermiteWeight 2 1 = 1 / 2 := by
  have h0 : ∑ q : Fin 2, gaussHermiteWeight 2 q = 1 :=
    sum_gaussHermiteWeight_eq_one (l := 2) (by norm_num)
  have h1 : gaussHermiteQuad1D 2 (fun x ↦ x) = 0 := by
    have hex := gaussHermiteQuad1D_exact (l := 2) (p := Polynomial.X)
      (by rw [degree_X]; exact_mod_cast (by norm_num : 1 < 2 * 2))
    have hint : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by
      simp
    simpa [Polynomial.eval_X, hint] using hex
  rw [Fin.sum_univ_two] at h0
  rw [gaussHermiteQuad1D_def, Fin.sum_univ_two,
    gaussHermiteNode_two.1, gaussHermiteNode_two.2] at h1
  constructor <;> linarith

/-- Exact 1D Gauss–Hermite nodes at level `l = 3`: `(-√3, 0, √3)`. -/
theorem gaussHermiteNode_three :
    gaussHermiteNode 3 0 = -Real.sqrt 3 ∧
      gaussHermiteNode 3 1 = 0 ∧
      gaussHermiteNode 3 2 = Real.sqrt 3 :=
  probabilistsHermiteZero_three

/-- Exact 1D Gauss–Hermite node vector at level `l = 3`:
`gaussHermiteNode 3 = ![-Real.sqrt 3, 0, Real.sqrt 3]`. -/
theorem gaussHermiteNode_three_eq :
    gaussHermiteNode 3 = ![-Real.sqrt 3, 0, Real.sqrt 3] := by
  ext q
  fin_cases q
  · exact gaussHermiteNode_three.1
  · exact gaussHermiteNode_three.2.1
  · exact gaussHermiteNode_three.2.2

/-- Exact 1D Gauss–Hermite weights at level `l = 3`: `(1 / 6, 2 / 3, 1 / 6)`. -/
theorem gaussHermiteWeight_three :
    gaussHermiteWeight 3 0 = 1 / 6 ∧
      gaussHermiteWeight 3 1 = 2 / 3 ∧
      gaussHermiteWeight 3 2 = 1 / 6 := by
  have h0 : ∑ q : Fin 3, gaussHermiteWeight 3 q = 1 :=
    sum_gaussHermiteWeight_eq_one (l := 3) (by norm_num)
  have h1 : gaussHermiteQuad1D 3 (fun x ↦ x) = 0 := by
    have hex := gaussHermiteQuad1D_exact (l := 3) (p := Polynomial.X)
      (by rw [degree_X]; exact_mod_cast (by norm_num : 1 < 2 * 3))
    have hint : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by
      simp
    simpa [Polynomial.eval_X, hint] using hex
  have h2 : gaussHermiteQuad1D 3 (fun x ↦ x ^ 2) = 1 := by
    have hex := gaussHermiteQuad1D_exact (l := 3) (p := Polynomial.X ^ 2)
      (by rw [degree_X_pow]; exact_mod_cast (by norm_num : 2 < 2 * 3))
    have hH2 : ∫ x : ℝ, (TauCeti.hermiteℝ 2).eval x ∂(gaussianReal 0 1) = 0 := by
      simpa using integral_hermiteℝ_gaussianReal 2
    have hH0 : ∫ x : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) = 1 := by simp
    have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
      (integrable_eval_gaussianReal (Polynomial.X ^ 2)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp)
    have hsub : (∫ x : ℝ, x ^ 2 - 1 ∂(gaussianReal 0 1)) =
        (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) - ∫ x : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) :=
      integral_sub hsq_int (integrable_const (1 : ℝ))
    simp only [eval_hermiteℝ_two] at hH2
    rw [hH2, hH0] at hsub
    have hint : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by linarith
    simpa [Polynomial.eval_pow, Polynomial.eval_X, hint] using hex
  rw [Fin.sum_univ_three] at h0
  rw [gaussHermiteQuad1D_def, Fin.sum_univ_three,
    gaussHermiteNode_three.1, gaussHermiteNode_three.2.1, gaussHermiteNode_three.2.2] at h1 h2
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsym : Real.sqrt 3 * (gaussHermiteWeight 3 2 - gaussHermiteWeight 3 0) = 0 := by
    linarith
  have hw02 : gaussHermiteWeight 3 0 = gaussHermiteWeight 3 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsym).resolve_left hs3) |>.symm
  have hw2_sq : (-Real.sqrt 3) ^ 2 = 3 := by rw [neg_sq, hsq3]
  rw [hw2_sq, hsq3] at h2
  refine ⟨by linarith, by linarith, by linarith⟩

end GaussHermite1D

/-! ## Section 3.2 (Part 3): Tensor-Product & Smolyak Sparse Grid Quadrature -/

section SmolyakSparseGrid

/-- Multidimensional tensor-product Gauss–Hermite quadrature on `Fin d → ℝ` for level tuple
`l' : Fin d → ℕ`. -/
noncomputable def tensorGaussHermiteQuad {d : ℕ} (l' : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ q : (i : Fin d) → Fin (l' i),
    f (fun i ↦ gaussHermiteNode (l' i) (q i)) * ∏ i : Fin d, gaussHermiteWeight (l' i) (q i)

/-- Definitional formula for `tensorGaussHermiteQuad`. -/
theorem tensorGaussHermiteQuad_def {d : ℕ} (l' : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    tensorGaussHermiteQuad l' f =
      ∑ q : (i : Fin d) → Fin (l' i),
        f (fun i ↦ gaussHermiteNode (l' i) (q i)) *
          ∏ i : Fin d, gaussHermiteWeight (l' i) (q i) :=
  rfl

/-- Evaluation formula for `tensorGaussHermiteQuad`. -/
@[simp, grind =]
theorem tensorGaussHermiteQuad_apply {d : ℕ} (l' : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    tensorGaussHermiteQuad l' f =
      ∑ q : (i : Fin d) → Fin (l' i),
        f (fun i ↦ gaussHermiteNode (l' i) (q i)) *
          ∏ i : Fin d, gaussHermiteWeight (l' i) (q i) :=
  rfl

/-- Linearity of `tensorGaussHermiteQuad` under addition. -/
theorem tensorGaussHermiteQuad_add {d : ℕ} (l' : Fin d → ℕ) (f g : (Fin d → ℝ) → ℝ) :
    tensorGaussHermiteQuad l' (fun x ↦ f x + g x) =
      tensorGaussHermiteQuad l' f + tensorGaussHermiteQuad l' g := by
  simp only [tensorGaussHermiteQuad_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `tensorGaussHermiteQuad` under scalar multiplication. -/
theorem tensorGaussHermiteQuad_const_mul {d : ℕ} (l' : Fin d → ℕ) (c : ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    tensorGaussHermiteQuad l' (fun x ↦ c * f x) = c * tensorGaussHermiteQuad l' f := by
  simp only [tensorGaussHermiteQuad_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Linearity of `tensorGaussHermiteQuad` over finite sums. -/
theorem tensorGaussHermiteQuad_sum {d : ℕ} {ι : Type*} (l' : Fin d → ℕ) (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) :
    tensorGaussHermiteQuad l' (fun x ↦ ∑ i ∈ s, f i x) =
      ∑ i ∈ s, tensorGaussHermiteQuad l' (f i) := by
  simp only [tensorGaussHermiteQuad_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- If any coordinate level `l' i = 0`, then `tensorGaussHermiteQuad l' f = 0`. -/
theorem tensorGaussHermiteQuad_eq_zero_of_exists_zero {d : ℕ} {l' : Fin d → ℕ}
    (h0 : ∃ i : Fin d, l' i = 0) (f : (Fin d → ℝ) → ℝ) :
    tensorGaussHermiteQuad l' f = 0 := by
  obtain ⟨i, hi⟩ := h0
  have hempty : IsEmpty ((j : Fin d) → Fin (l' j)) :=
    ⟨fun q ↦ (hi ▸ q i).elim0⟩
  rw [tensorGaussHermiteQuad_def, Fintype.sum_empty]

/-- **Tensor-product quadrature on separable functions**: on `x ↦ ∏ i, g i (x i)`,
`tensorGaussHermiteQuad l'` factors as `∏ i, gaussHermiteQuad1D (l' i) (g i)`. -/
theorem tensorGaussHermiteQuad_prod {d : ℕ} (l' : Fin d → ℕ) (g : Fin d → ℝ → ℝ) :
    tensorGaussHermiteQuad l' (fun x ↦ ∏ i : Fin d, g i (x i)) =
      ∏ i : Fin d, gaussHermiteQuad1D (l' i) (g i) := by
  simp_rw [gaussHermiteQuad1D_def, Fintype.prod_sum, tensorGaussHermiteQuad_def,
    Finset.prod_mul_distrib]

/-- For `∀ i, 0 < l' i`, `tensorGaussHermiteQuad l'` preserves constant functions. -/
theorem tensorGaussHermiteQuad_const {d : ℕ} {l' : Fin d → ℕ} (hl : ∀ i : Fin d, 0 < l' i)
    (c : ℝ) :
    tensorGaussHermiteQuad l' (fun _ ↦ c) = c := by
  have h1 : tensorGaussHermiteQuad l' (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [show (fun _ : Fin d → ℝ ↦ (1 : ℝ)) = fun _ ↦ ∏ _i : Fin d, (1 : ℝ) from
        funext fun _ ↦ (Finset.prod_const_one).symm,
      tensorGaussHermiteQuad_prod l' (fun _ _ ↦ (1 : ℝ))]
    exact Finset.prod_eq_one fun i _ ↦ gaussHermiteQuad1D_const (hl i) 1
  rw [show (fun _ : Fin d → ℝ ↦ c) = fun _ ↦ c * (1 : ℝ) from funext fun _ ↦ (mul_one c).symm,
    tensorGaussHermiteQuad_const_mul, h1, mul_one]

/-- **Exactness of tensor-product Gauss–Hermite quadrature on tensor products of 1D polynomials**:
if `∀ i, (p i).degree < 2 * l' i`, `tensorGaussHermiteQuad l'` reproduces the exact Gaussian
expectation under `stdGaussianPi d`. -/
theorem tensorGaussHermiteQuad_exact_prod {d : ℕ} {l' : Fin d → ℕ} (p : Fin d → ℝ[X])
    (hp : ∀ i : Fin d, (p i).degree < 2 * l' i) :
    tensorGaussHermiteQuad l' (fun x ↦ ∏ i : Fin d, (p i).eval (x i)) =
      ∫ x : Fin d → ℝ, (∏ i : Fin d, (p i).eval (x i)) ∂(stdGaussianPi d) := by
  rw [tensorGaussHermiteQuad_prod l' (fun i t ↦ (p i).eval t), stdGaussianPi_def,
    integral_fintype_prod_eq_prod (fun i t ↦ (p i).eval t)]
  exact Finset.prod_congr rfl fun i _ ↦ gaussHermiteQuad1D_exact (hp i)

/-- The Smolyak level index set `smolyakLevelSet d l`: all `l' : Fin d → ℕ` satisfying
`∀ i, 1 ≤ l' i` and `l ≤ ∑ i, l' i ≤ l + d - 1`. -/
def smolyakLevelSet (d l : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (l + d - 1)).filter
    fun l' ↦ l ≤ ∑ i : Fin d, l' i ∧ ∑ i : Fin d, l' i ≤ l + d - 1

/-- Definitional formula for `smolyakLevelSet`. -/
theorem smolyakLevelSet_def (d l : ℕ) :
    smolyakLevelSet d l =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (l + d - 1)).filter
        fun l' ↦ l ≤ ∑ i : Fin d, l' i ∧ ∑ i : Fin d, l' i ≤ l + d - 1 :=
  rfl

/-- Membership characterization for `smolyakLevelSet`. -/
@[simp, grind =]
theorem mem_smolyakLevelSet_iff {d l : ℕ} {l' : Fin d → ℕ} :
    l' ∈ smolyakLevelSet d l ↔
      (∀ i : Fin d, 1 ≤ l' i) ∧ l ≤ ∑ i : Fin d, l' i ∧ ∑ i : Fin d, l' i ≤ l + d - 1 := by
  simp only [smolyakLevelSet_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hmem, hlo, hhi⟩
    exact ⟨fun i ↦ (hmem i).1, hlo, hhi⟩
  · rintro ⟨h1, hlo, hhi⟩
    refine ⟨fun i ↦ ⟨h1 i, ?_⟩, hlo, hhi⟩
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hhi

/-- The Smolyak sub-level index set `{m : Fin d → ℕ | (∀ i, 1 ≤ m i) ∧ ∑ i, m i ≤ l + d - 1}`
used in the incremental difference representation. -/
def smolyakSubLevelSet (d l : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (l + d - 1)).filter
    fun m ↦ ∑ i : Fin d, m i ≤ l + d - 1

/-- Definitional formula for `smolyakSubLevelSet`. -/
theorem smolyakSubLevelSet_def (d l : ℕ) :
    smolyakSubLevelSet d l =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (l + d - 1)).filter
        fun m ↦ ∑ i : Fin d, m i ≤ l + d - 1 :=
  rfl

/-- Membership characterization for `smolyakSubLevelSet`. -/
@[simp, grind =]
theorem mem_smolyakSubLevelSet_iff {d l : ℕ} {m : Fin d → ℕ} :
    m ∈ smolyakSubLevelSet d l ↔
      (∀ i : Fin d, 1 ≤ m i) ∧ ∑ i : Fin d, m i ≤ l + d - 1 := by
  simp only [smolyakSubLevelSet_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hmem, hhi⟩
    exact ⟨fun i ↦ (hmem i).1, hhi⟩
  · rintro ⟨h1, hhi⟩
    refine ⟨fun i ↦ ⟨h1 i, ?_⟩, hhi⟩
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hhi

/-- Every element of `smolyakLevelSet d l` belongs to `smolyakSubLevelSet d l`. -/
theorem smolyakLevelSet_subset_smolyakSubLevelSet (d l : ℕ) :
    smolyakLevelSet d l ⊆ smolyakSubLevelSet d l := by
  intro l' hl'
  rw [mem_smolyakLevelSet_iff] at hl'
  rw [mem_smolyakSubLevelSet_iff]
  exact ⟨hl'.1, hl'.2.2⟩

/-- Smolyak combination coefficient
`(-1) ^ (l + d - 1 - ∑ i, l' i) * (d - 1).choose (l + d - 1 - ∑ i, l' i)`. -/
noncomputable def smolyakCoeff (d l : ℕ) (l' : Fin d → ℕ) : ℝ :=
  (-1 : ℝ) ^ (l + d - 1 - ∑ i : Fin d, l' i) *
    ((d - 1).choose (l + d - 1 - ∑ i : Fin d, l' i) : ℝ)

/-- Definitional formula for `smolyakCoeff`. -/
theorem smolyakCoeff_def (d l : ℕ) (l' : Fin d → ℕ) :
    smolyakCoeff d l l' =
      (-1 : ℝ) ^ (l + d - 1 - ∑ i : Fin d, l' i) *
        ((d - 1).choose (l + d - 1 - ∑ i : Fin d, l' i) : ℝ) :=
  rfl

/-- `d`-dimensional Smolyak sparse grid Gauss–Hermite quadrature at level `l`. -/
noncomputable def smolyakQuad {d : ℕ} (l : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ l' ∈ smolyakLevelSet d l, smolyakCoeff d l l' * tensorGaussHermiteQuad l' f

/-- Definitional formula for `smolyakQuad`. -/
theorem smolyakQuad_def {d : ℕ} (l : ℕ) (f : (Fin d → ℝ) → ℝ) :
    smolyakQuad l f =
      ∑ l' ∈ smolyakLevelSet d l, smolyakCoeff d l l' * tensorGaussHermiteQuad l' f :=
  rfl

/-- Evaluation formula for `smolyakQuad`. -/
@[simp, grind =]
theorem smolyakQuad_apply {d : ℕ} (l : ℕ) (f : (Fin d → ℝ) → ℝ) :
    smolyakQuad l f =
      ∑ l' ∈ smolyakLevelSet d l, smolyakCoeff d l l' * tensorGaussHermiteQuad l' f :=
  rfl

/-- Linearity of `smolyakQuad` under addition. -/
theorem smolyakQuad_add {d : ℕ} (l : ℕ) (f g : (Fin d → ℝ) → ℝ) :
    smolyakQuad l (fun x ↦ f x + g x) = smolyakQuad l f + smolyakQuad l g := by
  simp only [smolyakQuad_apply, tensorGaussHermiteQuad_add, mul_add, Finset.sum_add_distrib]

/-- Linearity of `smolyakQuad` under scalar multiplication. -/
theorem smolyakQuad_const_mul {d : ℕ} (l : ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    smolyakQuad l (fun x ↦ c * f x) = c * smolyakQuad l f := by
  simp only [smolyakQuad_apply, tensorGaussHermiteQuad_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l' _ ↦ by ring

/-- Linearity of `smolyakQuad` over finite sums. -/
theorem smolyakQuad_sum {d : ℕ} {ι : Type*} (l : ℕ) (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) :
    smolyakQuad l (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, smolyakQuad l (f i) := by
  simp only [smolyakQuad_apply, tensorGaussHermiteQuad_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- The `d`-dimensional Smolyak sparse grid nodal set `Θ_l^{(d)}` generated by
`smolyakLevelSet d l`. -/
noncomputable def smolyakNodes (d l : ℕ) : Finset (Fin d → ℝ) :=
  (smolyakLevelSet d l).biUnion fun l' ↦
    Finset.univ.image fun (q : (i : Fin d) → Fin (l' i)) (i : Fin d) ↦
      gaussHermiteNode (l' i) (q i)

/-- Definitional formula for `smolyakNodes`. -/
theorem smolyakNodes_def (d l : ℕ) :
    smolyakNodes d l =
      (smolyakLevelSet d l).biUnion fun l' ↦
        Finset.univ.image fun (q : (i : Fin d) → Fin (l' i)) (i : Fin d) ↦
          gaussHermiteNode (l' i) (q i) :=
  rfl

/-- Membership characterization for `smolyakNodes`. -/
theorem mem_smolyakNodes_iff {d l : ℕ} {x : Fin d → ℝ} :
    x ∈ smolyakNodes d l ↔
      ∃ l' ∈ smolyakLevelSet d l, ∃ q : (i : Fin d) → Fin (l' i),
        x = fun i ↦ gaussHermiteNode (l' i) (q i) := by
  simp only [smolyakNodes_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l', hl', q, hq⟩
    exact ⟨l', hl', q, hq.symm⟩
  · rintro ⟨l', hl', q, hq⟩
    exact ⟨l', hl', q, hq.symm⟩

/-- `smolyakQuad l f` depends only on the values of `f` on `smolyakNodes d l`. -/
theorem smolyakQuad_congr_on_nodes {d : ℕ} (l : ℕ) {f g : (Fin d → ℝ) → ℝ}
    (hfg : ∀ x ∈ smolyakNodes d l, f x = g x) :
    smolyakQuad l f = smolyakQuad l g := by
  simp only [smolyakQuad_apply]
  refine Finset.sum_congr rfl fun l' hl' ↦ ?_
  congr 1
  simp only [tensorGaussHermiteQuad_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hfg _ (mem_smolyakNodes_iff.mpr ⟨l', hl', q, rfl⟩)]

private lemma sum_range_neg_one_pow_mul_choose {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) =
      (-1 : ℝ) ^ M * ((d - 1).choose M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
    have hch : (d' + 1).choose (m + 1) = d'.choose m + d'.choose (m + 1) := by
      simpa [add_comm] using Nat.choose_succ_succ d' m
    have hdsub : d' + 1 - 1 = d' := Nat.add_sub_cancel d' 1
    rw [hdsub, hch, Nat.cast_add]
    ring

private noncomputable def smolyakDiffOp {d : ℕ} (B : (Fin d → ℕ) → ℝ)
    (m : Fin d → ℕ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * B (fun i ↦ if i ∈ S then m i - 1 else m i)

private lemma sum_smolyakDiffOp_eq_smolyakSum {d l : ℕ} (hd : 1 ≤ d)
    (B : (Fin d → ℕ) → ℝ) (hB0 : ∀ l' : Fin d → ℕ, (∃ i : Fin d, l' i = 0) → B l' = 0) :
    ∑ m ∈ smolyakSubLevelSet d l, smolyakDiffOp B m =
      ∑ l' ∈ smolyakLevelSet d l, smolyakCoeff d l l' * B l' := by
  classical
  let shift : Finset (Fin d) → (Fin d → ℕ) → (Fin d → ℕ) :=
    fun S l' i ↦ if i ∈ S then l' i + 1 else l' i
  have hshift_sum : ∀ S (l' : Fin d → ℕ),
      ∑ i : Fin d, shift S l' i = (∑ i : Fin d, l' i) + S.card := by
    intro S l'
    have hpt : (fun i : Fin d ↦ shift S l' i) =
        fun i ↦ l' i + (if i ∈ S then 1 else 0) := by
      ext i
      dsimp only [shift]
      split_ifs <;> simp
    rw [hpt, Finset.sum_add_distrib, Finset.sum_boole, Finset.card_filter]
    simp
  have hreindex : ∀ S : Finset (Fin d),
      (∑ m ∈ smolyakSubLevelSet d l, B (fun i ↦ if i ∈ S then m i - 1 else m i)) =
        ∑ l' ∈ (smolyakSubLevelSet d l).filter
          (fun l' ↦ ∑ i : Fin d, l' i + S.card ≤ l + d - 1), B l' := by
    intro S
    let A : Finset (Fin d → ℕ) :=
      (smolyakSubLevelSet d l).filter fun m ↦ ∀ i ∈ S, 2 ≤ m i
    have hA_eq :
        (∑ m ∈ smolyakSubLevelSet d l, B (fun i ↦ if i ∈ S then m i - 1 else m i)) =
          ∑ m ∈ A, B (fun i ↦ if i ∈ S then m i - 1 else m i) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (smolyakSubLevelSet d l) (fun m ↦ ∀ i ∈ S, 2 ≤ m i)]
      have hzero :
          (∑ m ∈ (smolyakSubLevelSet d l).filter (fun m ↦ ¬ ∀ i ∈ S, 2 ≤ m i),
            B (fun i ↦ if i ∈ S then m i - 1 else m i)) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_filter, mem_smolyakSubLevelSet_iff] at hm
        push Not at hm
        obtain ⟨i, hiS, hi2⟩ := hm.2
        have hi_eq : m i = 1 := by have := hm.1.1 i; omega
        exact hB0 _ ⟨i, by simp [hiS, hi_eq]⟩
      rw [hzero, add_zero]
    rw [hA_eq]
    refine Finset.sum_bij' (fun m _ i ↦ if i ∈ S then m i - 1 else m i)
      (fun l' _ ↦ shift S l') ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, mem_smolyakSubLevelSet_iff] at hm
      have h1' : ∀ i : Fin d, 1 ≤ if i ∈ S then m i - 1 else m i := fun i ↦ by
        split_ifs with hiS
        · have := hm.2 i hiS; omega
        · exact hm.1.1 i
      have hm_eq : shift S (fun i ↦ if i ∈ S then m i - 1 else m i) = m := funext fun i ↦ by
        dsimp only [shift]; split_ifs with hiS <;> [have := hm.2 i hiS; skip] <;> omega
      have hsum_m : (∑ i : Fin d, if i ∈ S then m i - 1 else m i) + S.card = ∑ i : Fin d, m i := by
        rw [← hshift_sum S, hm_eq]
      rw [Finset.mem_filter, mem_smolyakSubLevelSet_iff]; dsimp only
      have hm_hi := hm.1.2
      exact ⟨⟨h1', by omega⟩, by omega⟩
    · intro l' hl'
      rw [Finset.mem_filter, mem_smolyakSubLevelSet_iff] at hl'
      rw [Finset.mem_filter, mem_smolyakSubLevelSet_iff]
      refine ⟨⟨fun i ↦ ?_, by rw [hshift_sum S]; exact hl'.2⟩, fun i hiS ↦ ?_⟩
      · dsimp only [shift]; have := hl'.1.1 i; split_ifs <;> omega
      · dsimp only [shift]; have := hl'.1.1 i; simp only [hiS, ↓reduceIte]; omega
    · intro m hm
      rw [Finset.mem_filter] at hm
      ext i; dsimp only [shift]; split_ifs with hiS <;> [have := hm.2 i hiS; skip] <;> omega
    · intro l' _; ext i; dsimp only [shift]; split_ifs <;> simp
    · intro _ _; rfl
  have h1 :
      (∑ m ∈ smolyakSubLevelSet d l, smolyakDiffOp B m) =
        ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
          ∑ m ∈ smolyakSubLevelSet d l, B (fun i ↦ if i ∈ S then m i - 1 else m i) := by
    simp only [smolyakDiffOp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.mul_sum]
  rw [h1]
  have h2 :
      (∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
          ∑ m ∈ smolyakSubLevelSet d l, B (fun i ↦ if i ∈ S then m i - 1 else m i)) =
        ∑ l' ∈ smolyakSubLevelSet d l,
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦
            S.card ≤ l + d - 1 - ∑ i : Fin d, l' i), (-1 : ℝ) ^ S.card) * B l' := by
    have hstep :
        (∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
            ∑ m ∈ smolyakSubLevelSet d l, B (fun i ↦ if i ∈ S then m i - 1 else m i)) =
          ∑ S : Finset (Fin d), ∑ l' ∈ smolyakSubLevelSet d l,
            if ∑ i : Fin d, l' i + S.card ≤ l + d - 1 then (-1 : ℝ) ^ S.card * B l' else 0 :=
      Finset.sum_congr rfl fun S _ ↦ by rw [hreindex S, Finset.mul_sum, Finset.sum_filter]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' hl' ↦ ?_
    rw [mem_smolyakSubLevelSet_iff] at hl'
    have hle : ∑ i : Fin d, l' i ≤ l + d - 1 := hl'.2
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hiff : ∑ i : Fin d, l' i + S.card ≤ l + d - 1 ↔
        S.card ≤ l + d - 1 - ∑ i : Fin d, l' i := by omega
    by_cases hcond : S.card ≤ l + d - 1 - ∑ i : Fin d, l' i <;>
      simp only [hiff, hcond, ↓reduceIte]
  rw [h2]
  have hcoeff : ∀ l' ∈ smolyakSubLevelSet d l,
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦
        S.card ≤ l + d - 1 - ∑ i : Fin d, l' i), (-1 : ℝ) ^ S.card) = smolyakCoeff d l l' := by
    intro l' _
    let M : ℕ := l + d - 1 - ∑ i : Fin d, l' i
    have hpart :
        (Finset.univ.filter fun S : Finset (Fin d) ↦ S.card ≤ M) =
          (Finset.range (M + 1)).biUnion fun k ↦
            (Finset.univ : Finset (Fin d)).powersetCard k := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
      exact ⟨fun h ↦ ⟨S.card, h, rfl⟩, fun ⟨k, hk, hcard⟩ ↦ hcard ▸ hk⟩
    rw [show l + d - 1 - ∑ i : Fin d, l' i = M from rfl, hpart, Finset.sum_biUnion]
    · have hsum_k :
          (∑ k ∈ Finset.range (M + 1),
            ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, (-1 : ℝ) ^ S.card) =
            ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hconst :
            (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, (-1 : ℝ) ^ S.card) =
              ∑ _S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, (-1 : ℝ) ^ k :=
          Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
        rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_comm]
      rw [hsum_k, sum_range_neg_one_pow_mul_choose hd M, smolyakCoeff_def]
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hrew :
      (∑ l' ∈ smolyakSubLevelSet d l,
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦
          S.card ≤ l + d - 1 - ∑ i : Fin d, l' i), (-1 : ℝ) ^ S.card) * B l') =
        ∑ l' ∈ smolyakSubLevelSet d l, smolyakCoeff d l l' * B l' :=
    Finset.sum_congr rfl fun l' hl' ↦ by rw [hcoeff l' hl']
  rw [hrew]
  refine (Finset.sum_subset (smolyakLevelSet_subset_smolyakSubLevelSet d l)
    fun l' hl' hnot ↦ ?_).symm
  rw [mem_smolyakSubLevelSet_iff] at hl'
  rw [mem_smolyakLevelSet_iff] at hnot
  have hlt : ∑ i : Fin d, l' i < l := by
    by_contra hge
    exact hnot ⟨hl'.1, Nat.le_of_not_lt hge, hl'.2⟩
  have hM : d - 1 < l + d - 1 - ∑ i : Fin d, l' i := by omega
  simp [smolyakCoeff_def, Nat.choose_eq_zero_of_lt hM]

private lemma smolyakDiffOp_prod {d : ℕ} (A : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    smolyakDiffOp (fun l' ↦ ∏ i : Fin d, A i (l' i)) m =
      ∏ i : Fin d, (A i (m i) - A i (m i - 1)) := by
  classical
  have hprod :
      (∏ i : Fin d, (A i (m i) - A i (m i - 1))) =
        ∏ i ∈ Finset.univ, ((-A i (m i - 1)) + A i (m i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod, Finset.prod_add, Finset.powerset_univ]
  dsimp only [smolyakDiffOp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hneg : (∏ i ∈ S, (-A i (m i - 1))) = (-1 : ℝ) ^ S.card * ∏ i ∈ S, A i (m i - 1) := by
    rw [Finset.prod_neg]
  have hite :
      (∏ i : Fin d, A i (if i ∈ S then m i - 1 else m i)) =
        (∏ i ∈ S, A i (m i - 1)) * ∏ i ∈ Finset.univ \ S, A i (m i) := by
    have hpt : (fun i : Fin d ↦ A i (if i ∈ S then m i - 1 else m i)) =
        fun i : Fin d ↦ if i ∈ S then A i (m i - 1) else A i (m i) := by
      ext i; split_ifs <;> rfl
    rw [hpt, Finset.prod_ite]
    congr 1 <;> apply Finset.prod_congr <;>
      [ext x; (intro _ _; rfl); ext x; (intro _ _; rfl)]
    · simp
    · simp
  rw [hneg, hite, mul_assoc]

/-- **General Smolyak exactness on separable functions**: if for each coordinate `i`, the 1D
quadrature `gaussHermiteQuad1D k (g i)` equals `I i` for all `k ≥ k₀ i` (with `1 ≤ k₀ i`) and
`∑ i, k₀ i ≤ l + d - 1`, then `smolyakQuad l (fun x ↦ ∏ i, g i (x i)) = ∏ i, I i`. -/
theorem smolyakQuad_exact_prod {d l : ℕ} (hd : 1 ≤ d) (g : Fin d → ℝ → ℝ) (I : Fin d → ℝ)
    (k₀ : Fin d → ℕ) (hk₀_pos : ∀ i : Fin d, 1 ≤ k₀ i)
    (hk₀_sum : ∑ i : Fin d, k₀ i ≤ l + d - 1)
    (h1d : ∀ i : Fin d, ∀ k : ℕ, k₀ i ≤ k → gaussHermiteQuad1D k (g i) = I i) :
    smolyakQuad l (fun x ↦ ∏ i : Fin d, g i (x i)) = ∏ i : Fin d, I i := by
  let B : (Fin d → ℕ) → ℝ :=
    fun l' ↦ tensorGaussHermiteQuad l' (fun x ↦ ∏ i : Fin d, g i (x i))
  have hB_prod : ∀ l' : Fin d → ℕ, B l' = ∏ i : Fin d, gaussHermiteQuad1D (l' i) (g i) :=
    fun l' ↦ tensorGaussHermiteQuad_prod l' g
  have hB0 : ∀ l' : Fin d → ℕ, (∃ i : Fin d, l' i = 0) → B l' = 0 :=
    fun l' h0 ↦ tensorGaussHermiteQuad_eq_zero_of_exists_zero h0 _
  have hcomb := sum_smolyakDiffOp_eq_smolyakSum (d := d) (l := l) hd B hB0
  change ∑ m ∈ smolyakSubLevelSet d l, smolyakDiffOp B m =
    smolyakQuad l (fun x ↦ ∏ i : Fin d, g i (x i)) at hcomb
  rw [← hcomb]
  have hdiff : ∀ m : Fin d → ℕ,
      smolyakDiffOp B m =
        ∏ i : Fin d, (gaussHermiteQuad1D (m i) (g i) - gaussHermiteQuad1D (m i - 1) (g i)) :=
    fun m ↦ by
      simp_rw [smolyakDiffOp, hB_prod]
      exact smolyakDiffOp_prod (fun i k ↦ gaussHermiteQuad1D k (g i)) m
  simp_rw [hdiff]
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d ↦ Finset.Icc 1 (k₀ i)
  have hbox_sub : box ⊆ smolyakSubLevelSet d l := by
    intro m hm
    rw [Fintype.mem_piFinset] at hm
    rw [mem_smolyakSubLevelSet_iff]
    refine ⟨fun i ↦ (Finset.mem_Icc.mp (hm i)).1, ?_⟩
    exact (Finset.sum_le_sum fun i _ ↦ (Finset.mem_Icc.mp (hm i)).2).trans hk₀_sum
  have hbox_eq :
      (∑ m ∈ smolyakSubLevelSet d l,
        ∏ i : Fin d, (gaussHermiteQuad1D (m i) (g i) - gaussHermiteQuad1D (m i - 1) (g i))) =
        ∑ m ∈ box,
          ∏ i : Fin d, (gaussHermiteQuad1D (m i) (g i) - gaussHermiteQuad1D (m i - 1) (g i)) := by
    refine (Finset.sum_subset hbox_sub fun m hm hnot ↦ ?_).symm
    rw [mem_smolyakSubLevelSet_iff] at hm
    rw [Fintype.mem_piFinset] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    rw [Finset.mem_Icc] at hi
    have hik : k₀ i < m i := by
      by_contra hle
      exact hi ⟨hm.1 i, Nat.le_of_not_lt hle⟩
    have hk_le_m : k₀ i ≤ m i := hik.le
    have hk_le_pred : k₀ i ≤ m i - 1 := by omega
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [h1d i (m i) hk_le_m, h1d i (m i - 1) hk_le_pred, sub_self]
  rw [hbox_eq]
  have hprod_sum :
      (∑ m ∈ box,
        ∏ i : Fin d, (gaussHermiteQuad1D (m i) (g i) - gaussHermiteQuad1D (m i - 1) (g i))) =
        ∏ i : Fin d, ∑ k ∈ Finset.Icc 1 (k₀ i),
          (gaussHermiteQuad1D k (g i) - gaussHermiteQuad1D (k - 1) (g i)) := by
    have h1 :
        (∏ i : Fin d, ∑ k ∈ Finset.Icc 1 (k₀ i),
          (gaussHermiteQuad1D k (g i) - gaussHermiteQuad1D (k - 1) (g i))) =
          ∑ q : (i : Fin d) → ↥(Finset.Icc 1 (k₀ i)),
            ∏ i : Fin d,
              (gaussHermiteQuad1D (q i).1 (g i) - gaussHermiteQuad1D ((q i).1 - 1) (g i)) := by
      simp_rw [← Finset.sum_coe_sort (Finset.Icc 1 (k₀ _))]
      exact Fintype.prod_sum _
    rw [h1]
    refine Finset.sum_bij (fun m hm i ↦ ⟨m i, (Fintype.mem_piFinset.mp hm) i⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro m₁ _ m₂ _ h
      ext i
      exact congrArg Subtype.val (congrFun h i)
    · intro q _
      refine ⟨fun i ↦ (q i).1, Fintype.mem_piFinset.mpr fun i ↦ (q i).2, ?_⟩
      ext i; rfl
    · intro _ _; rfl
  rw [hprod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (gaussHermiteQuad1D k (g i) - gaussHermiteQuad1D (k - 1) (g i)) =
        gaussHermiteQuad1D n (g i) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
        have hz : gaussHermiteQuad1D 0 (g i) = 0 := by simp
        rw [hz, sub_zero]
      | succ r =>
        have hIcc : Finset.Icc 1 (r + 1 + 1) = insert (r + 1 + 1) (Finset.Icc 1 (r + 1)) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]
        ring
  rw [htel (k₀ i) (hk₀_pos i), h1d i (k₀ i) le_rfl]

/-- For `1 ≤ d` and `1 ≤ l`, the Smolyak sparse grid quadrature preserves constant functions
(equivalently, the Smolyak combination weights sum to `1`). -/
theorem smolyakQuad_const {d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l) (c : ℝ) :
    smolyakQuad l (fun _ : Fin d → ℝ ↦ c) = c := by
  have h1 : smolyakQuad l (fun _ : Fin d → ℝ ↦ (1 : ℝ)) = 1 := by
    have hsum1 : ∑ _i : Fin d, (1 : ℕ) ≤ l + d - 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    have hex := smolyakQuad_exact_prod (l := l) hd (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 1) (fun _ ↦ le_rfl) hsum1 (fun _ k hk ↦ gaussHermiteQuad1D_const hk 1)
    rw [show (fun _ : Fin d → ℝ ↦ (1 : ℝ)) = fun _ ↦ ∏ _i : Fin d, (1 : ℝ) from
        funext fun _ ↦ (Finset.prod_const_one).symm]
    simpa only [Finset.prod_const_one] using hex
  rw [show (fun _ : Fin d → ℝ ↦ c) = fun _ ↦ c * (1 : ℝ) from funext fun _ ↦ (mul_one c).symm,
    smolyakQuad_const_mul, h1, mul_one]

private lemma sum_div_two_add_one_le {d l : ℕ} (hl : 1 ≤ l) (a : Fin d → ℕ)
    (ha : ∑ i : Fin d, a i ≤ 2 * l - 1) :
    ∑ i : Fin d, (a i / 2 + 1) ≤ l + d - 1 := by
  have h2 : 2 * ∑ i : Fin d, (a i / 2) ≤ 2 * l - 1 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ ↦ by omega).trans ha
  have hhalf : ∑ i : Fin d, (a i / 2) ≤ l - 1 := by omega
  calc
    ∑ i : Fin d, (a i / 2 + 1)
        = (∑ i : Fin d, a i / 2) + d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
    _ ≤ (l - 1) + d := Nat.add_le_add_right hhalf d
    _ = l + d - 1 := by omega

/-- **Smolyak exactness on tensor-product polynomials** under the coordinate-degree bound
`∑ i, ((p i).natDegree / 2 + 1) ≤ l + d - 1`. -/
theorem smolyakQuad_exact_of_tensor {d l : ℕ} (hd : 1 ≤ d) (p : Fin d → ℝ[X])
    (hdeg : ∑ i : Fin d, ((p i).natDegree / 2 + 1) ≤ l + d - 1) :
    smolyakQuad l (fun x ↦ ∏ i : Fin d, (p i).eval (x i)) =
      ∫ x : Fin d → ℝ, (∏ i : Fin d, (p i).eval (x i)) ∂(stdGaussianPi d) := by
  rw [stdGaussianPi_def, integral_fintype_prod_eq_prod (fun i t ↦ (p i).eval t)]
  refine smolyakQuad_exact_prod hd (fun i t ↦ (p i).eval t)
    (fun i ↦ ∫ t : ℝ, (p i).eval t ∂(gaussianReal 0 1))
    (fun i ↦ (p i).natDegree / 2 + 1) (fun i ↦ by omega) hdeg fun i k hk ↦ ?_
  refine gaussHermiteQuad1D_exact ?_
  by_cases hp0 : p i = 0
  · rw [hp0, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree hp0]
    exact_mod_cast (by omega : (p i).natDegree < 2 * k)

/-- **Smolyak exactness on tensor-product polynomials of total degree `≤ 2 * l - 1`**. -/
theorem smolyakQuad_exact_of_sum_natDegree {d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (p : Fin d → ℝ[X]) (hdeg : ∑ i : Fin d, (p i).natDegree ≤ 2 * l - 1) :
    smolyakQuad l (fun x ↦ ∏ i : Fin d, (p i).eval (x i)) =
      ∫ x : Fin d → ℝ, (∏ i : Fin d, (p i).eval (x i)) ∂(stdGaussianPi d) :=
  smolyakQuad_exact_of_tensor hd p (sum_div_two_add_one_le hl (fun i ↦ (p i).natDegree) hdeg)

/-- **Smolyak exactness on products of multidimensional Hermite chaos polynomials** whenever
`∑ i, ((α i + β i) / 2 + 1) ≤ l + d - 1`. -/
theorem smolyakQuad_exact_multiHermite_mul_of_bound {d l : ℕ} (hd : 1 ≤ d)
    (α β : Fin d → ℕ) (hbound : ∑ i : Fin d, ((α i + β i) / 2 + 1) ≤ l + d - 1) :
    smolyakQuad l (fun ξ ↦ multiHermite α ξ * multiHermite β ξ) =
      ∫ ξ : Fin d → ℝ, multiHermite α ξ * multiHermite β ξ ∂(stdGaussianPi d) := by
  let p : Fin d → ℝ[X] := fun i ↦ TauCeti.hermiteℝ (α i) * TauCeti.hermiteℝ (β i)
  have hrew : (fun ξ : Fin d → ℝ ↦ multiHermite α ξ * multiHermite β ξ) =
      fun ξ : Fin d → ℝ ↦ ∏ i : Fin d, (p i).eval (ξ i) := by
    ext ξ
    simp only [multiHermite_apply, ← Finset.prod_mul_distrib, Polynomial.eval_mul, p]
  rw [hrew]
  refine smolyakQuad_exact_of_tensor hd p ?_
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hbound
  have hnd : (p i).natDegree ≤ α i + β i := by
    simpa [p, natDegree_hermiteℝ] using
      (natDegree_mul_le (p := TauCeti.hermiteℝ (α i)) (q := TauCeti.hermiteℝ (β i)))
  exact Nat.add_le_add_right (Nat.div_le_div_right hnd) 1

/-- **Smolyak exactness on products of multidimensional Hermite chaos polynomials** of total
degree `∑ i, (α i + β i) ≤ 2 * l - 1`. -/
theorem smolyakQuad_exact_multiHermite_mul {d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (α β : Fin d → ℕ) (hdeg : ∑ i : Fin d, (α i + β i) ≤ 2 * l - 1) :
    smolyakQuad l (fun ξ ↦ multiHermite α ξ * multiHermite β ξ) =
      ∫ ξ : Fin d → ℝ, multiHermite α ξ * multiHermite β ξ ∂(stdGaussianPi d) :=
  smolyakQuad_exact_multiHermite_mul_of_bound hd α β
    (sum_div_two_add_one_le hl (fun i ↦ α i + β i) hdeg)

/-- **Smolyak exactness for squared Hermite chaos polynomials** `multiHermite α ^ 2` when
`∑ i, α i ≤ l - 1`. -/
theorem smolyakQuad_exact_multiHermite_sq {d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (α : Fin d → ℕ) (hdeg : ∑ i : Fin d, α i ≤ l - 1) :
    smolyakQuad l (fun ξ ↦ multiHermite α ξ ^ 2) =
      ∫ ξ : Fin d → ℝ, multiHermite α ξ ^ 2 ∂(stdGaussianPi d) := by
  have hsq : (fun ξ : Fin d → ℝ ↦ multiHermite α ξ ^ 2) =
      fun ξ : Fin d → ℝ ↦ multiHermite α ξ * multiHermite α ξ := by
    ext ξ; exact sq _
  rw [hsq]
  refine smolyakQuad_exact_multiHermite_mul hd hl α α ?_
  have h2 : ∑ i : Fin d, (α i + α i) = 2 * ∑ i : Fin d, α i := by
    simp_rw [← two_mul, Finset.mul_sum]
  rw [h2]
  omega

/-- **Smolyak exactness for multivariate polynomials**: for `1 ≤ d` and `1 ≤ l`,
`smolyakQuad l` integrates every `P : MvPolynomial (Fin d) ℝ` of total degree `≤ 2 * l - 1`
exactly against `stdGaussianPi d`. -/
theorem smolyakQuad_exact_mvPolynomial {d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (P : MvPolynomial (Fin d) ℝ) (hdeg : P.totalDegree ≤ 2 * l - 1) :
    smolyakQuad l (fun x ↦ MvPolynomial.eval x P) =
      ∫ x : Fin d → ℝ, MvPolynomial.eval x P ∂(stdGaussianPi d) := by
  have hfun : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x P) =
      fun x : Fin d → ℝ ↦
        ∑ α ∈ P.support, P.coeff α * ∏ i : Fin d, ((Polynomial.X : ℝ[X]) ^ (α i)).eval (x i) := by
    ext x
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.eval_monomial]
    simp
  have hint : ∀ α ∈ P.support,
      Integrable (fun x : Fin d → ℝ ↦
        P.coeff α * ∏ i : Fin d, ((Polynomial.X : ℝ[X]) ^ (α i)).eval (x i))
        (stdGaussianPi d) := by
    intro α _
    rw [stdGaussianPi_def]
    exact (Integrable.fintype_prod fun i ↦
      integrable_eval_gaussianReal ((Polynomial.X : ℝ[X]) ^ (α i))).const_mul (P.coeff α)
  rw [hfun, smolyakQuad_sum, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [smolyakQuad_const_mul, integral_const_mul]
  congr 1
  refine smolyakQuad_exact_of_sum_natDegree hd hl (fun i ↦ (Polynomial.X : ℝ[X]) ^ (α i)) ?_
  have hle : ∑ i : Fin d, ((Polynomial.X : ℝ[X]) ^ (α i)).natDegree ≤ α.degree := by
    have hsum : ∑ i : Fin d, α i = α.degree := by
      rw [Finsupp.degree_apply]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).symm
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ ↦ by simp
  exact hle.trans ((MvPolynomial.le_totalDegree hα).trans hdeg)

/-! ### Explicit `d = 2, l = 3` Sparse Grid Verification -/

private lemma smolyakLevelSet_two_three :
    smolyakLevelSet 2 3 = {![1, 2], ![2, 1], ![1, 3], ![2, 2], ![3, 1]} := by
  ext l'
  rw [mem_smolyakLevelSet_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h0, h1⟩, hlo, hhi⟩
    have h0le : l' 0 ≤ 3 := by omega
    have h1le : l' 1 ≤ 3 := by omega
    interval_cases a : l' 0 <;> interval_cases b : l' 1
    · omega
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [a, b])
    · exact Or.inr (Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [a, b])))
    · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [a, b]))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [a, b]))))
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> simp [a, b]))))
    · omega
    · omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num

private lemma tensorGaussHermiteQuad_two (a b : ℕ) (f : (Fin 2 → ℝ) → ℝ) :
    tensorGaussHermiteQuad ![a, b] f =
      ∑ i : Fin a, ∑ j : Fin b,
        f ![gaussHermiteNode a i, gaussHermiteNode b j] *
          (gaussHermiteWeight a i * gaussHermiteWeight b j) := by
  let e : (Fin a × Fin b) ≃ ((i : Fin 2) → Fin (![a, b] i)) :=
    { toFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      invFun := fun q ↦ (q 0, q 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun q ↦ funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
  rw [tensorGaussHermiteQuad_def,
    ← Fintype.sum_prod_type (f := fun p : Fin a × Fin b ↦
      f ![gaussHermiteNode a p.1, gaussHermiteNode b p.2] *
        (gaussHermiteWeight a p.1 * gaussHermiteWeight b p.2))]
  refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
  rw [Fin.prod_univ_two, show (fun i : Fin 2 ↦ gaussHermiteNode (![a, b] i) (e p i)) =
    ![gaussHermiteNode a p.1, gaussHermiteNode b p.2] from
      funext fun i ↦ by fin_cases i <;> rfl]
  rfl

/-- **Exact 13-point Smolyak sparse grid quadrature at `d = 2, l = 3`**:
explicitly reproduces all 13 nodes and exact rational/radical weights. -/
theorem smolyakQuad_two_three_eq (f : (Fin 2 → ℝ) → ℝ) :
    smolyakQuad (d := 2) 3 f =
      (1 / 6 : ℝ) * (f ![-Real.sqrt 3, 0] + f ![0, -Real.sqrt 3] +
          f ![0, Real.sqrt 3] + f ![Real.sqrt 3, 0]) +
        (1 / 4 : ℝ) * (f ![-1, -1] + f ![-1, 1] + f ![1, -1] + f ![1, 1]) -
        (1 / 2 : ℝ) * (f ![-1, 0] + f ![0, -1] + f ![0, 1] + f ![1, 0]) +
        (4 / 3 : ℝ) * f ![0, 0] := by
  rw [smolyakQuad_def, smolyakLevelSet_two_three]
  rw [Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
    Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
    Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
    Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
    Finset.sum_singleton]
  have hc : smolyakCoeff 2 3 ![1, 2] = -1 ∧ smolyakCoeff 2 3 ![2, 1] = -1 ∧
      smolyakCoeff 2 3 ![1, 3] = 1 ∧ smolyakCoeff 2 3 ![2, 2] = 1 ∧
      smolyakCoeff 2 3 ![3, 1] = 1 := by
    norm_num [smolyakCoeff_def]
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, tensorGaussHermiteQuad_two 1 2 f,
    tensorGaussHermiteQuad_two 2 1 f, tensorGaussHermiteQuad_two 1 3 f,
    tensorGaussHermiteQuad_two 2 2 f, tensorGaussHermiteQuad_two 3 1 f]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
    gaussHermiteNode_one, gaussHermiteWeight_one,
    gaussHermiteNode_two.1, gaussHermiteNode_two.2,
    gaussHermiteWeight_two.1, gaussHermiteWeight_two.2,
    gaussHermiteNode_three.1, gaussHermiteNode_three.2.1, gaussHermiteNode_three.2.2,
    gaussHermiteWeight_three.1, gaussHermiteWeight_three.2.1, gaussHermiteWeight_three.2.2]
  ring

private lemma mem_image_two_nodes (a b : ℕ) (x : Fin 2 → ℝ) :
    x ∈ (Finset.univ : Finset ((i : Fin 2) → Fin (![a, b] i))).image
        (fun q i ↦ gaussHermiteNode (![a, b] i) (q i)) ↔
      ∃ i0 : Fin a, ∃ i1 : Fin b, ![gaussHermiteNode a i0, gaussHermiteNode b i1] = x := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨q 0, q 1, funext fun i ↦ by fin_cases i <;> rfl⟩
  · rintro ⟨i0, i1, rfl⟩
    exact ⟨fun i ↦ match i with | ⟨0, _⟩ => i0 | ⟨1, _⟩ => i1,
      funext fun i ↦ by fin_cases i <;> rfl⟩

private lemma exists_fin_three_iff (P : Fin 3 → Prop) :
    (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
   fun h ↦ by rcases h with h | h | h <;> exact ⟨_, h⟩⟩

/-- Exact 13-element nodal set `smolyakNodes 2 3` at `d = 2, l = 3`. -/
theorem smolyakNodes_two_three_eq :
    smolyakNodes 2 3 =
      {![-Real.sqrt 3, 0], ![-1, -1], ![-1, 0], ![-1, 1],
       ![0, -Real.sqrt 3], ![0, -1], ![0, 0], ![0, 1], ![0, Real.sqrt 3],
       ![1, -1], ![1, 0], ![1, 1], ![Real.sqrt 3, 0]} := by
  ext x
  rw [smolyakNodes_def, smolyakLevelSet_two_three]
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, or_and_right,
    exists_or, exists_eq_left, mem_image_two_nodes, Fin.exists_fin_one, Fin.exists_fin_two,
    exists_fin_three_iff, gaussHermiteNode_one, gaussHermiteNode_two.1, gaussHermiteNode_two.2,
    gaussHermiteNode_three.1, gaussHermiteNode_three.2.1, gaussHermiteNode_three.2.2,
    eq_comm (a := x)]
  tauto

/-- Agreement of the sublevel union over `|l'| ≤ l + d - 1` with
`smolyakNodes 2 3` at `d = 2, l = 3`: the level `(1, 1)` adds only `![0, 0]`, already present
in `(1, 3)`. -/
theorem smolyakSubLevelSet_biUnion_two_three_eq :
    ((smolyakSubLevelSet 2 3).biUnion fun l' ↦
      Finset.univ.image fun (q : (i : Fin 2) → Fin (l' i)) (i : Fin 2) ↦
        gaussHermiteNode (l' i) (q i)) = smolyakNodes 2 3 := by
  refine le_antisymm ?_ (Finset.biUnion_subset_biUnion_of_subset_left _
    (smolyakLevelSet_subset_smolyakSubLevelSet 2 3))
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨l', hl', hxq⟩
  rw [mem_smolyakSubLevelSet_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hl'
  by_cases hsum : 3 ≤ l' 0 + l' 1
  · rw [smolyakNodes_def]
    exact Finset.mem_biUnion.mpr
      ⟨l', mem_smolyakLevelSet_iff.mpr ⟨Fin.forall_fin_two.mpr hl'.1, hsum, hl'.2⟩, hxq⟩
  · have hl'eq : l' = ![1, 1] :=
      funext fun i ↦ by fin_cases i <;> simp <;> omega
    subst hl'eq
    rcases (mem_image_two_nodes 1 1 x).mp hxq with ⟨i0, i1, rfl⟩
    rw [Fin.eq_zero i0, Fin.eq_zero i1, gaussHermiteNode_one, smolyakNodes_two_three_eq]
    simp

/-- Exactness of the `d = 2, l = 3` Smolyak sparse grid quadrature on every bivariate polynomial
of total degree at most `5`. -/
theorem smolyakQuad_two_three_exact_mvPolynomial (P : MvPolynomial (Fin 2) ℝ)
    (hdeg : P.totalDegree ≤ 5) :
    smolyakQuad (d := 2) 3 (fun x ↦ MvPolynomial.eval x P) =
      ∫ x : Fin 2 → ℝ, MvPolynomial.eval x P ∂(stdGaussianPi 2) :=
  smolyakQuad_exact_mvPolynomial (d := 2) (l := 3) (by norm_num) (by norm_num) P hdeg

/-! ### NISP Sparse Grid Coefficient Recovery -/

/-- Non-intrusive spectral projection (NISP) PCE coefficient computed via `l`-level Smolyak
sparse grid Gauss–Hermite quadrature: `NR / DR`. -/
noncomputable def nispCoeff {d : ℕ} (l : ℕ) (u : (Fin d → ℝ) → ℝ) (α : Fin d → ℕ) : ℝ :=
  smolyakQuad l (fun ξ ↦ u ξ * multiHermite α ξ) /
    smolyakQuad l (fun ξ ↦ multiHermite α ξ ^ 2)

/-- Definitional formula for `nispCoeff`. -/
theorem nispCoeff_def {d : ℕ} (l : ℕ) (u : (Fin d → ℝ) → ℝ) (α : Fin d → ℕ) :
    nispCoeff l u α =
      smolyakQuad l (fun ξ ↦ u ξ * multiHermite α ξ) /
        smolyakQuad l (fun ξ ↦ multiHermite α ξ ^ 2) := rfl

/-- `nispCoeff l u α` depends only on the sample values of `u` at `smolyakNodes d l`. -/
theorem nispCoeff_congr_on_nodes {d : ℕ} (l : ℕ) {u v : (Fin d → ℝ) → ℝ}
    (huv : ∀ ξ ∈ smolyakNodes d l, u ξ = v ξ) (α : Fin d → ℕ) :
    nispCoeff l u α = nispCoeff l v α := by
  rw [nispCoeff_def, nispCoeff_def]
  congr 1
  exact smolyakQuad_congr_on_nodes l fun ξ hξ ↦ by rw [huv ξ hξ]

/-- Black-box sample invariance: if `u` and `v` both solve a family of invertible linear systems
`A ξ (u ξ) = f` at every Smolyak node `ξ ∈ smolyakNodes d l`, then they produce identical NISP PCE
coefficients. -/
theorem nispCoeff_eq_of_linear_system {d N : ℕ} (l : ℕ)
    (A : (Fin d → ℝ) → (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (f : Fin N → ℝ)
    (hbij : ∀ ξ ∈ smolyakNodes d l, Function.Bijective (A ξ))
    (u v : (Fin d → ℝ) → (Fin N → ℝ))
    (hu : ∀ ξ ∈ smolyakNodes d l, A ξ (u ξ) = f)
    (hv : ∀ ξ ∈ smolyakNodes d l, A ξ (v ξ) = f)
    (m : Fin N) (α : Fin d → ℕ) :
    nispCoeff l (fun ξ ↦ u ξ m) α = nispCoeff l (fun ξ ↦ v ξ m) α := by
  refine nispCoeff_congr_on_nodes l (fun ξ hξ ↦ ?_) α
  rw [(hbij ξ hξ).injective ((hu ξ hξ).trans (hv ξ hξ).symm)]

/-- **Exact NISP coefficient recovery** under the Smolyak degree bound:
if `u(ξ) = ∑ j, u_hat j * Ψ_{α j}(ξ)` with injective `α`, `∀ j, ∑ i, (α j i + α k i) ≤ 2 * l - 1`,
and `∑ i, α k i ≤ l - 1`, then `nispCoeff l u (α k) = u_hat k`. -/
theorem nispCoeff_eq_coeff {d l Pu : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    {α : Fin Pu → Fin d → ℕ} (hα : Function.Injective α)
    (u_hat : Fin Pu → ℝ) (u : (Fin d → ℝ) → ℝ)
    (hu : ∀ ξ : Fin d → ℝ, u ξ = ∑ j : Fin Pu, u_hat j * multiHermite (α j) ξ)
    (k : Fin Pu) (hdeg_num : ∀ j : Fin Pu, ∑ i : Fin d, (α j i + α k i) ≤ 2 * l - 1)
    (hdeg_den : ∑ i : Fin d, α k i ≤ l - 1) :
    nispCoeff l u (α k) = u_hat k := by
  rw [nispCoeff_def]
  have hnum : smolyakQuad l (fun ξ ↦ u ξ * multiHermite (α k) ξ) =
      ∫ ξ : Fin d → ℝ, u ξ * multiHermite (α k) ξ ∂(stdGaussianPi d) := by
    have hfun : (fun ξ : Fin d → ℝ ↦ u ξ * multiHermite (α k) ξ) = fun ξ : Fin d → ℝ ↦
        ∑ j : Fin Pu, u_hat j * (multiHermite (α j) ξ * multiHermite (α k) ξ) := by
      ext ξ; rw [hu ξ, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin Pu)), Integrable (fun ξ : Fin d → ℝ ↦
        u_hat j * (multiHermite (α j) ξ * multiHermite (α k) ξ)) (stdGaussianPi d) :=
      fun j _ ↦ (integrable_multiHermite_mul (α j) (α k)).const_mul (u_hat j)
    rw [hfun, smolyakQuad_sum, integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smolyakQuad_const_mul, integral_const_mul,
      smolyakQuad_exact_multiHermite_mul hd hl (α j) (α k) (hdeg_num j)]
  have hden : smolyakQuad l (fun ξ ↦ multiHermite (α k) ξ ^ 2) =
      ∫ ξ : Fin d → ℝ, multiHermite (α k) ξ ^ 2 ∂(stdGaussianPi d) :=
    smolyakQuad_exact_multiHermite_sq hd hl (α k) hdeg_den
  rw [hnum, hden]
  exact nisp_projection_eq_coeff hα u_hat u hu k

end SmolyakSparseGrid

end Papers.arxiv_2209_07882
