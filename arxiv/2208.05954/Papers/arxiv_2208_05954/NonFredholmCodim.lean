module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2208_05954.BoundedLinearization

import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Analytic Torus Spaces at `\sigma = 0` and Non-Fredholm Algebraic Codimension

This module formalizes the `\sigma \ge 0` analytic torus space characterization and the
non-Fredholm infinite algebraic codimension remark added in Section 3 of Wilkening and Zhao
(`arXiv:2208.05954v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* Definition 3.1 (`\sigma \ge 0`) specialization to `L^2(\mathbb{T}^2)` at `\sigma = 0`,
  exponential Fourier decay equivalence on `\mathcal{V}_\sigma` (`AnalyticTorusFn`), and an
  explicit `L^2(\mathbb{T}^2)` counterexample in `\mathcal{V}_0` without exponential decay;
* Infinite algebraic codimension of the radius-restriction embedding
  `\mathcal{V}_{\rho'} \hookrightarrow \mathcal{V}_\rho` (`\rho < \rho'`) via linearly
  independent horizontal-slice harmonics `sliceHarmonicFn \rho m`;
* Factorization and infinite algebraic codimension (non-Fredholmness) of the linearized
  water-wave residual operator `D_q \mathcal{R}[q^{\mathrm{per}}]`, instantiated also on
  `thm_bdd_nonvacuity_witness`.

## Main declarations

* `Papers.arxiv_2208_05954.norm_sq_analyticTorusFn_zero`,
  `Papers.arxiv_2208_05954.inner_analyticTorusFn_zero`,
  `Papers.arxiv_2208_05954.norm_coeff_le_norm_mul_exp_neg`,
  `Papers.arxiv_2208_05954.exists_analyticTorusFn_of_expDecay`,
  `Papers.arxiv_2208_05954.exists_not_expDecay_mem_analyticTorusFn_zero`:
  `L^2` norm specialization at `\sigma = 0` and exponential Fourier decay characterization.
* `Papers.arxiv_2208_05954.sliceHarmonicFn`,
  `Papers.arxiv_2208_05954.linearIndependent_mkQ_sliceHarmonicFn`,
  `Papers.arxiv_2208_05954.not_finite_coker_restrictRadius`,
  `Papers.arxiv_2208_05954.linResidualCLM_eq_restrictRadius_comp`,
  `Papers.arxiv_2208_05954.not_finite_coker_linResidualCLM`,
  `Papers.arxiv_2208_05954.thm_bdd_linResidual_not_fredholm`,
  `Papers.arxiv_2208_05954.thm_bdd_nonvacuity_not_fredholm`:
  infinite algebraic codimension and non-Fredholmness of `D_q \mathcal{R}[q^{\mathrm{per}}]`.

## Source correspondence

* `bifurcation.tex` lines 1186–1235, `def:V:sig`: `norm_sq_analyticTorusFn_zero`,
  `inner_analyticTorusFn_zero`, `norm_coeff_le_norm_mul_exp_neg`,
  `exists_analyticTorusFn_of_expDecay`, `exists_not_expDecay_mem_analyticTorusFn_zero`.
* `bifurcation.tex` lines 1437–1463, `rmk:crandall`: `sliceHarmonicFn`,
  `linearIndependent_mkQ_sliceHarmonicFn`, `not_finite_coker_restrictRadius`,
  `linResidualCLM_eq_restrictRadius_comp`, `not_finite_coker_linResidualCLM`,
  `thm_bdd_linResidual_not_fredholm`, `thm_bdd_nonvacuity_not_fredholm`.

## Formalization Notes

None.
-/

public section

open Complex
open scoped ComplexInnerProductSpace InnerProductSpace Real

namespace Papers.arxiv_2208_05954

/-! ### Section 1: `L^2` Norm at `\sigma = 0` & Exponential Fourier Decay (`def:V:sig`) -/

private theorem summable_inv_abs_add_one_sq :
    Summable fun j₁ : ℤ ↦ ((|(j₁ : ℝ)| + 1)⁻¹) ^ 2 := by
  have hp : Summable fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2) := by
    simpa [Function.comp_def, Nat.cast_succ] using hp.comp_injective Nat.succ_injective
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine hshift.congr fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), one_div, inv_pow]
  · refine hshift.congr fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      one_div, inv_pow]

private theorem not_forall_inv_add_one_le_const_mul_exp_neg {C δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ C * Real.exp (-δ * (n : ℝ)) := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (8 * (|C| + 1) / δ ^ 2))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn.le
  have hbound : 8 * (|C| + 1) / δ ^ 2 < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 1) * Real.exp (δ * (n : ℝ)) * ((n : ℝ) + 1)⁻¹ ≤
      ((n : ℝ) + 1) * Real.exp (δ * (n : ℝ)) * (C * Real.exp (-δ * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left (h n) (by positivity)
  have hL : ((n : ℝ) + 1) * Real.exp (δ * (n : ℝ)) * ((n : ℝ) + 1)⁻¹ =
      Real.exp (δ * (n : ℝ)) := by field_simp [hpos.ne']
  have hR : ((n : ℝ) + 1) * Real.exp (δ * (n : ℝ)) * (C * Real.exp (-δ * (n : ℝ))) =
      C * ((n : ℝ) + 1) := by
    rw [mul_assoc, mul_left_comm (Real.exp (δ * (n : ℝ))), ← Real.exp_add]
    simp [mul_comm]
  rw [hL, hR] at hmul
  have hsq : (1 + δ * (n : ℝ) / 2) ^ 2 ≤ Real.exp (δ * (n : ℝ)) := by
    have hadd : 1 + δ * (n : ℝ) / 2 ≤ Real.exp (δ * (n : ℝ) / 2) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) hadd 2).trans_eq ?_
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hquad : δ ^ 2 * (n : ℝ) ^ 2 / 4 ≤ C * ((n : ℝ) + 1) :=
    (show δ ^ 2 * (n : ℝ) ^ 2 / 4 ≤ (1 + δ * (n : ℝ) / 2) ^ 2 by nlinarith).trans
      (hsq.trans hmul)
  have hC_le : C * ((n : ℝ) + 1) ≤ (|C| + 1) * (2 * (n : ℝ)) :=
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hstrict : (|C| + 1) * (2 * (n : ℝ)) < δ ^ 2 * (n : ℝ) ^ 2 / 4 := by
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    rw [div_lt_iff₀ hδ2] at hbound
    nlinarith
  linarith

/-- At `\sigma = 0`, the squared norm on `AnalyticTorusFn 0` reduces to the unweighted
`L^2(\mathbb{T}^2)` Parseval sum `\sum_{j \in \mathbb{Z}^2} \|\hat{f}_j\|^2`. -/
theorem norm_sq_analyticTorusFn_zero (f : AnalyticTorusFn 0) :
    ‖f‖ ^ 2 = ∑' j : ℤ × ℤ, ‖f.coeff j‖ ^ 2 := by
  rw [AnalyticTorusFn.norm_sq_eq_tsum]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]

/-- At `\sigma = 0`, the inner product on `AnalyticTorusFn 0` is given by the unweighted
`L^2(\mathbb{T}^2)` Fourier coefficient inner product. -/
theorem inner_analyticTorusFn_zero (f g : AnalyticTorusFn 0) :
    ⟪f, g⟫_ℂ = ∑' j : ℤ × ℤ, starRingEnd ℂ (f.coeff j) * g.coeff j := by
  have h := (AnalyticTorusFn.hasSum_inner_coeff f g).tsum_eq.symm
  simp only [mul_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one] at h
  exact h

/-- Every `f \in \mathcal{V}_\sigma` satisfies the exponential Fourier decay estimate
`\|\hat{f}_j\| \le \|f\|_\sigma e^{-\sigma (|j_1| + |j_2|)}`. -/
theorem norm_coeff_le_norm_mul_exp_neg {σ : ℝ} (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    ‖f.coeff j‖ ≤ ‖f‖ * Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) :=
  (AnalyticTorusFn.norm_coeff_le f j).trans_eq (mul_comm _ _)

/-- Conversely, any Fourier sequence satisfying `\|c_j\| \le C e^{-\sigma(|j_1| + |j_2|)}`
defines an element of `AnalyticTorusFn \rho` for every `\rho < \sigma` (in particular,
`f \in \mathcal{V}_0` and real-analytic `f \in \mathcal{V}_\rho` for `0 < \rho < \sigma`). -/
theorem exists_analyticTorusFn_of_expDecay {c : ℤ × ℤ → ℂ} {C σ ρ : ℝ} (hρ_lt : ρ < σ)
    (hbound : ∀ j : ℤ × ℤ, ‖c j‖ ≤ C * Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) :
    ∃ f : AnalyticTorusFn ρ, ∀ j : ℤ × ℤ, f.coeff j = c j := by
  have hδ : 0 < 2 * (σ - ρ) := mul_pos two_pos (sub_pos.mpr hρ_lt)
  have hdom : Summable fun j : ℤ × ℤ ↦
      C ^ 2 * Real.exp (-2 * (σ - ρ) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
    refine ((AnalyticTorusFn.summable_strip_weight hδ).mul_left (C ^ 2)).congr fun j ↦ ?_
    congr 2; ring
  have hs : Summable fun j : ℤ × ℤ ↦
      ‖c j‖ ^ 2 * Real.exp (2 * ρ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
    refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    have hsq : ‖c j‖ ^ 2 ≤ (C * Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound j) 2
    calc ‖c j‖ ^ 2 * Real.exp (2 * ρ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))
        ≤ (C * Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) ^ 2 *
            Real.exp (2 * ρ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = C ^ 2 * Real.exp (-2 * (σ - ρ) * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
          rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2; ring
  exact ⟨AnalyticTorusFn.ofCoeffOfSummable c hs,
    fun j ↦ AnalyticTorusFn.coeff_ofCoeffOfSummable c hs j⟩

/-- Clarification of Definition 3.1 at `\sigma = 0`: `\mathcal{V}_0 = L^2(\mathbb{T}^2)` contains
functions whose Fourier modes do not decay exponentially for any `\sigma > 0`. -/
theorem exists_not_expDecay_mem_analyticTorusFn_zero :
    ∃ f : AnalyticTorusFn 0, ¬ ∃ (C σ : ℝ), 0 < σ ∧
      ∀ j : ℤ × ℤ, ‖f.coeff j‖ ≤ C * Real.exp (-σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
  let c : ℤ × ℤ → ℂ := fun j ↦
    if j.2 = 0 then (((|(j.1 : ℝ)| + 1 : ℝ)⁻¹ : ℝ) : ℂ) else 0
  have hinj : Function.Injective (fun j₁ : ℤ ↦ (j₁, (0 : ℤ))) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hc_sum : Summable fun j : ℤ × ℤ ↦
      ‖c j‖ ^ 2 * Real.exp (2 * 0 * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
    refine (hinj.summable_iff (f := fun j : ℤ × ℤ ↦
        ‖c j‖ ^ 2 * Real.exp (2 * 0 * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) ?_).mp ?_
    · intro ⟨j₁, j₂⟩ hmem
      have hj₂ : j₂ ≠ 0 := fun h0 ↦ hmem ⟨j₁, Prod.ext rfl h0.symm⟩
      simp [c, hj₂]
    · refine summable_inv_abs_add_one_sq.congr fun j₁ ↦ ?_
      simp only [Function.comp_apply, c, ↓reduceIte, Complex.norm_real, mul_zero, zero_mul,
        Real.exp_zero, mul_one]
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (|(j₁ : ℝ)| + 1)⁻¹)]
  let f : AnalyticTorusFn 0 := AnalyticTorusFn.ofCoeffOfSummable c hc_sum
  refine ⟨f, ?_⟩
  rintro ⟨C, σ, hσ, hbound⟩
  refine not_forall_inv_add_one_le_const_mul_exp_neg (C := C) hσ fun n ↦ ?_
  have hn := hbound ((n : ℤ), 0)
  have hf_n : ‖f.coeff ((n : ℤ), 0)‖ = ((n : ℝ) + 1)⁻¹ := by
    simp only [f, AnalyticTorusFn.coeff_ofCoeffOfSummable, c, ↓reduceIte,
      Complex.norm_real, Real.norm_eq_abs, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_of_nonneg (by positivity)]
  rw [hf_n, Int.cast_natCast, Int.cast_zero, abs_zero, add_zero,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
  exact hn

/-! ### Section 2: Infinite Algebraic Codimension & Non-Fredholmness (`rmk:crandall`) -/

private theorem summable_sliceHarmonicCoeff (ρ : ℝ) (m : ℕ) :
    Summable fun j : ℤ × ℤ ↦
      ‖if j.2 = (m : ℤ) then
          ((((|(j.1 : ℝ)| + 1) : ℝ)⁻¹ * Real.exp (-ρ * (|(j.1 : ℝ)| + (m : ℝ))) : ℝ) : ℂ)
        else 0‖ ^ 2 *
        Real.exp (2 * ρ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
  have hinj : Function.Injective (fun j₁ : ℤ ↦ (j₁, (m : ℤ))) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  refine (hinj.summable_iff (f := fun j : ℤ × ℤ ↦
      ‖if j.2 = (m : ℤ) then
          ((((|(j.1 : ℝ)| + 1) : ℝ)⁻¹ * Real.exp (-ρ * (|(j.1 : ℝ)| + (m : ℝ))) : ℝ) : ℂ)
        else 0‖ ^ 2 *
        Real.exp (2 * ρ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) ?_).mp ?_
  · intro ⟨j₁, j₂⟩ hmem
    have hj₂ : j₂ ≠ (m : ℤ) := fun h0 ↦ hmem ⟨j₁, Prod.ext rfl h0.symm⟩
    simp [hj₂]
  · refine summable_inv_abs_add_one_sq.congr fun j₁ ↦ ?_
    have hnn : 0 ≤ (|(j₁ : ℝ)| + 1)⁻¹ * Real.exp (-ρ * (|(j₁ : ℝ)| + (m : ℝ))) := by positivity
    simp only [Function.comp_apply, ↓reduceIte, Complex.norm_real, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), Real.norm_of_nonneg hnn]
    rw [mul_pow, mul_assoc]
    rw [show Real.exp (-ρ * (|(j₁ : ℝ)| + (m : ℝ))) ^ 2 *
        Real.exp (2 * ρ * (|(j₁ : ℝ)| + (m : ℝ))) = 1 from by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      have hz : -ρ * (|(j₁ : ℝ)| + (m : ℝ)) + -ρ * (|(j₁ : ℝ)| + (m : ℝ)) +
          2 * ρ * (|(j₁ : ℝ)| + (m : ℝ)) = 0 := by ring
      rw [hz, Real.exp_zero], mul_one]

/-- Explicit `m`-th horizontal-slice harmonic function in `\mathcal{V}_\rho` supported on
`j_2 = m` with algebraically decaying `x`-modes `(|j_1| + 1)^{-1} e^{-\rho(|j_1| + m)}`. -/
noncomputable def sliceHarmonicFn (ρ : ℝ) (m : ℕ) : AnalyticTorusFn ρ :=
  AnalyticTorusFn.ofCoeffOfSummable
    (fun j : ℤ × ℤ ↦
      if j.2 = (m : ℤ) then
        ((((|(j.1 : ℝ)| + 1) : ℝ)⁻¹ * Real.exp (-ρ * (|(j.1 : ℝ)| + (m : ℝ))) : ℝ) : ℂ)
      else 0)
    (summable_sliceHarmonicCoeff ρ m)

/-- Fourier coefficients of `sliceHarmonicFn`. -/
@[simp] theorem coeff_sliceHarmonicFn (ρ : ℝ) (m : ℕ) (j : ℤ × ℤ) :
    (sliceHarmonicFn ρ m).coeff j =
      if j.2 = (m : ℤ) then
        ((((|(j.1 : ℝ)| + 1) : ℝ)⁻¹ * Real.exp (-ρ * (|(j.1 : ℝ)| + (m : ℝ))) : ℝ) : ℂ)
      else 0 :=
  AnalyticTorusFn.coeff_ofCoeffOfSummable _ _ j

private theorem coeff_finset_sum {σ : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AnalyticTorusFn.coeff_add, ih]

/-- For `\rho < \rho'`, the quotient images of `{sliceHarmonicFn \rho m}_{m \in \mathbb{N}}`
modulo `\mathrm{range}(\mathcal{V}_{\rho'} \hookrightarrow \mathcal{V}_\rho)` are `ℂ`-linearly
independent. -/
theorem linearIndependent_mkQ_sliceHarmonicFn {ρ ρ' : ℝ} (h : ρ < ρ') :
    LinearIndependent ℂ (fun m : ℕ ↦
      Submodule.Quotient.mk
        (p := LinearMap.range (AnalyticTorusFn.restrictRadius h.le).toLinearMap)
        (sliceHarmonicFn ρ m)) := by
  classical
  let p : Submodule ℂ (AnalyticTorusFn ρ) :=
    LinearMap.range (AnalyticTorusFn.restrictRadius h.le).toLinearMap
  rw [linearIndependent_iff']
  intro s c hc m₀ hm₀
  by_contra hcm₀
  have hmem : ∑ m ∈ s, c m • sliceHarmonicFn ρ m ∈ p := by
    rw [← Submodule.ker_mkQ p, LinearMap.mem_ker]
    simp only [map_sum, map_smul, Submodule.mkQ_apply]
    exact hc
  obtain ⟨u, hu⟩ := hmem
  have hδ : 0 < ρ' - ρ := sub_pos.mpr h
  have hc_pos : 0 < ‖c m₀‖ := norm_pos_iff.mpr hcm₀
  refine not_forall_inv_add_one_le_const_mul_exp_neg
    (C := ‖u‖ / (‖c m₀‖ * Real.exp ((ρ' - ρ) * (m₀ : ℝ)))) hδ fun n ↦ ?_
  have hcoeff :
      u.coeff ((n : ℤ), (m₀ : ℤ)) =
        c m₀ * (((((n : ℝ) + 1)⁻¹ * Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ))) : ℝ) : ℂ)) := by
    have h1 := congrArg (fun g : AnalyticTorusFn ρ ↦ g.coeff ((n : ℤ), (m₀ : ℤ))) hu
    change ((AnalyticTorusFn.restrictRadius h.le) u).coeff ((n : ℤ), (m₀ : ℤ)) =
      (∑ m ∈ s, c m • sliceHarmonicFn ρ m).coeff ((n : ℤ), (m₀ : ℤ)) at h1
    rw [AnalyticTorusFn.coeff_restrictRadius, coeff_finset_sum] at h1
    rw [Finset.sum_eq_single m₀] at h1
    · simp only [AnalyticTorusFn.coeff_smul, coeff_sliceHarmonicFn, ↓reduceIte,
        Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1
      exact h1
    · intro m _ hm
      have hne : (m₀ : ℤ) ≠ (m : ℤ) := fun heq ↦ hm (Int.ofNat.inj heq).symm
      simp [hne]
    · intro hnot; exact absurd hm₀ hnot
  have hnorm_eq :
      ‖u.coeff ((n : ℤ), (m₀ : ℤ))‖ =
        ‖c m₀‖ * ((n : ℝ) + 1)⁻¹ * Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ))) := by
    have hnn : 0 ≤ ((n : ℝ) + 1)⁻¹ * Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ))) := by positivity
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    ring
  have hle_u :
      ‖u.coeff ((n : ℤ), (m₀ : ℤ))‖ ≤
        ‖u‖ * Real.exp (-ρ' * ((n : ℝ) + (m₀ : ℝ))) := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m₀)] using
      norm_coeff_le_norm_mul_exp_neg u ((n : ℤ), (m₀ : ℤ))
  rw [hnorm_eq] at hle_u
  have hexp_eq :
      Real.exp (-ρ' * ((n : ℝ) + (m₀ : ℝ))) =
        Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ))) *
          Real.exp (-(ρ' - ρ) * (n : ℝ)) * (Real.exp ((ρ' - ρ) * (m₀ : ℝ)))⁻¹ := by
    rw [← Real.exp_neg ((ρ' - ρ) * (m₀ : ℝ)), ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hmul :
      (‖c m₀‖ * ((n : ℝ) + 1)⁻¹ * Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ)))) *
          Real.exp (ρ * ((n : ℝ) + (m₀ : ℝ))) ≤
        (‖u‖ * (Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ))) * Real.exp (-(ρ' - ρ) * (n : ℝ)) *
            (Real.exp ((ρ' - ρ) * (m₀ : ℝ)))⁻¹)) *
          Real.exp (ρ * ((n : ℝ) + (m₀ : ℝ))) :=
    mul_le_mul_of_nonneg_right (hle_u.trans_eq (by rw [hexp_eq])) (Real.exp_pos _).le
  have hexp_cancel :
      Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ))) * Real.exp (ρ * ((n : ℝ) + (m₀ : ℝ))) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hL : (‖c m₀‖ * ((n : ℝ) + 1)⁻¹ * Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ)))) *
      Real.exp (ρ * ((n : ℝ) + (m₀ : ℝ))) = ‖c m₀‖ * ((n : ℝ) + 1)⁻¹ := by
    rw [mul_assoc, hexp_cancel, mul_one]
  have hR : (‖u‖ * (Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ))) * Real.exp (-(ρ' - ρ) * (n : ℝ)) *
        (Real.exp ((ρ' - ρ) * (m₀ : ℝ)))⁻¹)) *
      Real.exp (ρ * ((n : ℝ) + (m₀ : ℝ))) =
      ‖u‖ * (Real.exp (-(ρ' - ρ) * (n : ℝ)) * (Real.exp ((ρ' - ρ) * (m₀ : ℝ)))⁻¹) := by
    calc (‖u‖ * (Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ))) * Real.exp (-(ρ' - ρ) * (n : ℝ)) *
          (Real.exp ((ρ' - ρ) * (m₀ : ℝ)))⁻¹)) * Real.exp (ρ * ((n : ℝ) + (m₀ : ℝ)))
        = ‖u‖ * (Real.exp (-(ρ' - ρ) * (n : ℝ)) * (Real.exp ((ρ' - ρ) * (m₀ : ℝ)))⁻¹) *
            (Real.exp (-ρ * ((n : ℝ) + (m₀ : ℝ))) * Real.exp (ρ * ((n : ℝ) + (m₀ : ℝ)))) := by
          ring
      _ = ‖u‖ * (Real.exp (-(ρ' - ρ) * (n : ℝ)) * (Real.exp ((ρ' - ρ) * (m₀ : ℝ)))⁻¹) := by
          rw [hexp_cancel, mul_one]
  rw [hL, hR, ← le_div_iff₀' hc_pos] at hmul
  exact hmul.trans_eq (by ring)

/-- For `\rho < \rho'`, the quotient `\mathcal{V}_\rho / \mathcal{V}_{\rho'}` is not finitely
generated over `ℂ` (infinite algebraic codimension). -/
theorem not_finite_coker_restrictRadius {ρ ρ' : ℝ} (h : ρ < ρ') :
    ¬ Module.Finite ℂ
      (AnalyticTorusFn ρ ⧸ LinearMap.range (AnalyticTorusFn.restrictRadius h.le).toLinearMap) := by
  intro hfin
  let _ : Module.Finite ℂ
      (AnalyticTorusFn ρ ⧸ LinearMap.range (AnalyticTorusFn.restrictRadius h.le).toLinearMap) :=
    hfin
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ))
    (linearIndependent_mkQ_sliceHarmonicFn h).finite

private theorem linResidualUnprojPointwise_eq {σ σ₁ ρ₁ ρ₂ : ℝ} (h₁ : ρ₁ < σ₁) (h₂ : ρ₂ < σ₁)
    (k g τ b : ℝ) (η : AnalyticTorusFn σ) (qdot : AnalyticTorusFn σ₁ × ℂ × ℂ) (α : ℝ × ℝ) :
    linResidualUnprojPointwise h₁ k g τ b η qdot α =
      linResidualUnprojPointwise h₂ k g τ b η qdot α := by
  have hd1 : (dirDerivCLM h₁ k qdot.1).evalR α = (dirDerivCLM h₂ k qdot.1).evalR α := by
    rw [AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum]
    refine tsum_congr fun j ↦ ?_; rw [coeff_dirDerivCLM, coeff_dirDerivCLM]
  have hhd1 : (hilbertDirDerivCLM h₁ k qdot.1).evalR α =
      (hilbertDirDerivCLM h₂ k qdot.1).evalR α := by
    rw [AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum]
    refine tsum_congr fun j ↦ ?_; rw [coeff_hilbertDirDerivCLM, coeff_hilbertDirDerivCLM]
  have hd2 : (dirDerivSqCLM h₁ k qdot.1).evalR α = (dirDerivSqCLM h₂ k qdot.1).evalR α := by
    rw [AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum]
    refine tsum_congr fun j ↦ ?_; rw [coeff_dirDerivSqCLM, coeff_dirDerivSqCLM]
  have hhd2 : (hilbertDirDerivSqCLM h₁ k qdot.1).evalR α =
      (hilbertDirDerivSqCLM h₂ k qdot.1).evalR α := by
    rw [AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum]
    refine tsum_congr fun j ↦ ?_; rw [coeff_hilbertDirDerivSqCLM, coeff_hilbertDirDerivSqCLM]
  rw [linResidualUnprojPointwise_def, linResidualUnprojPointwise_def, hd1, hhd1, hd2, hhd2]

/-- Whenever `\rho < \rho' < \min(d.\rho_1, \sigma_1)`, `linResidualCLM` factors through the
radius-restriction embedding `\mathcal{V}_{\rho'} \hookrightarrow \mathcal{V}_\rho`. -/
theorem linResidualCLM_eq_restrictRadius_comp {σ σ₁ ρ ρ' : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt_ρ' : ρ < ρ') (hρ'_lt : ρ' < d.ρ₁)
    (hρ'_σ₁ : ρ' < σ₁) (k g τ : ℝ) :
    linResidualCLM d hρ_pos (hρ_lt_ρ'.trans hρ'_lt) (hρ_lt_ρ'.trans hρ'_σ₁) k g τ =
      (AnalyticTorusFn.restrictRadius hρ_lt_ρ'.le).comp
        (linResidualCLM d (hρ_pos.trans hρ_lt_ρ') hρ'_lt hρ'_σ₁ k g τ) := by
  refine ContinuousLinearMap.ext fun qdot ↦ AnalyticTorusFn.ext_coeff fun j ↦ ?_
  have heval_unproj (α : ℝ × ℝ) :
      (linResidualUnprojCLM d hρ_pos (hρ_lt_ρ'.trans hρ'_lt) (hρ_lt_ρ'.trans hρ'_σ₁)
          k g τ qdot).evalR α =
        (linResidualUnprojCLM d (hρ_pos.trans hρ_lt_ρ') hρ'_lt hρ'_σ₁ k g τ qdot).evalR α := by
    rw [evalR_linResidualUnprojCLM, evalR_linResidualUnprojCLM, linResidualUnprojPointwise_eq]
  have hcoeff_unproj :
      (linResidualUnprojCLM d hρ_pos (hρ_lt_ρ'.trans hρ'_lt) (hρ_lt_ρ'.trans hρ'_σ₁)
          k g τ qdot).coeff j =
        (linResidualUnprojCLM d (hρ_pos.trans hρ_lt_ρ') hρ'_lt hρ'_σ₁ k g τ qdot).coeff j := by
    rw [AnalyticTorusFn.coeff_eq_integral_evalR hρ_pos,
      AnalyticTorusFn.coeff_eq_integral_evalR (hρ_pos.trans hρ_lt_ρ')]
    simp_rw [heval_unproj]
  simp only [ContinuousLinearMap.comp_apply, AnalyticTorusFn.coeff_restrictRadius,
    linResidualCLM_apply, coeff_projCLM, hcoeff_unproj]

/-- `linResidualCLM` has infinite algebraic codimension in `AnalyticTorusFn \rho` (hence is not
Fredholm). -/
theorem not_finite_coker_linResidualCLM {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) :
    ¬ Module.Finite ℂ
      (AnalyticTorusFn ρ ⧸
        LinearMap.range (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ).toLinearMap) := by
  let ρ' : ℝ := (ρ + min d.ρ₁ σ₁) / 2
  have hmin : ρ < min d.ρ₁ σ₁ := lt_min hρ_lt hρ_σ₁
  have hρ_lt_ρ' : ρ < ρ' := by dsimp only [ρ']; linarith
  have hρ'_lt_min : ρ' < min d.ρ₁ σ₁ := by dsimp only [ρ']; linarith
  have hρ'_lt : ρ' < d.ρ₁ := hρ'_lt_min.trans_le (min_le_left _ _)
  have hρ'_σ₁ : ρ' < σ₁ := hρ'_lt_min.trans_le (min_le_right _ _)
  have hfac := linResidualCLM_eq_restrictRadius_comp d hρ_pos hρ_lt_ρ' hρ'_lt hρ'_σ₁ k g τ
  have hle : LinearMap.range (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ).toLinearMap ≤
      LinearMap.range (AnalyticTorusFn.restrictRadius hρ_lt_ρ'.le).toLinearMap := by
    rintro y ⟨qdot, rfl⟩
    have hq := congrArg (fun L : (AnalyticTorusFn σ₁ × ℂ × ℂ) →L[ℂ] AnalyticTorusFn ρ ↦ L qdot)
      hfac
    refine ⟨linResidualCLM d (hρ_pos.trans hρ_lt_ρ') hρ'_lt hρ'_σ₁ k g τ qdot, hq.symm⟩
  intro hfin
  let _ := hfin
  exact not_finite_coker_restrictRadius hρ_lt_ρ'
    (Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle))

/-- Non-Fredholmness under the hypotheses of Theorem B.1 / `thm_bdd_linResidual`: there exists a
strip radius `\rho_1 \in (0, \sigma]` such that for all `0 < \rho < \rho_1` and `\rho < \sigma_1`,
the bounded linearized operator `T = linResidualCLM` has infinite algebraic codimension in
`AnalyticTorusFn \rho`. -/
theorem thm_bdd_linResidual_not_fredholm {σ : ℝ} (hσ : 0 < σ) (k g τ b : ℝ)
    (η : AnalyticTorusFn σ) (hη_per : η ∈ periodicSubspace σ)
    (hη_real : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (hJ : ∀ α : ℝ, arclengthSq1DC η α ≠ 0) :
    ∃ d : PeriodicCoeffStrip η b, d.ρ₁ ∈ Set.Ioc 0 σ ∧
      ∀ (ρ σ₁ : ℝ) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁),
        let T := linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ
        (∀ qdot : AnalyticTorusFn σ₁ × ℂ × ℂ,
          ∃ c : ℂ, (T qdot).coeff (0, 0) = 0 ∧
            ∀ α : ℝ × ℝ,
              (T qdot).evalR α = linResidualUnprojPointwise hρ_σ₁ k g τ b η qdot α - c) ∧
        (∀ qdot : AnalyticTorusFn σ₁ × ℂ × ℂ,
          qdot.1 ∈ periodicSubspace σ₁ → T qdot ∈ periodicSubspace ρ) ∧
        (∀ α₁ α₂ : ℝ, η.evalR (α₁, α₂) = η.evalR (α₁, 0)) ∧
        ¬ Module.Finite ℂ (AnalyticTorusFn ρ ⧸ LinearMap.range T.toLinearMap) := by
  obtain ⟨d⟩ := exists_periodicCoeffStrip hσ η b hη_real hJ
  refine ⟨d, ⟨d.hρ₁_pos, d.hρ₁_lt.le⟩, fun ρ σ₁ hρ_pos hρ_lt hρ_σ₁ ↦ ?_⟩
  exact ⟨fun qdot ↦ ⟨(linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot).coeff (0, 0),
      by rw [linResidualCLM_apply, coeff_projCLM, ite_eq_left_iff.mpr fun h ↦ absurd rfl h],
      fun α ↦ evalR_linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot α⟩,
    fun qdot hper ↦ linResidualCLM_mem_periodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hper,
    fun α₁ α₂ ↦ evalR_eq_of_mem_periodicSubspace hη_per α₁ α₂,
    not_finite_coker_linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ⟩

/-- Instantiation of `thm_bdd_linResidual_not_fredholm` on the explicit non-vacuity periodic wave
profile `thm_bdd_nonvacuity_witness`. -/
theorem thm_bdd_nonvacuity_not_fredholm (k g τ b : ℝ) :
    let η : AnalyticTorusFn (1 : ℝ) := ((1 / 8 : ℝ) : ℂ) • varphiMode 1 (1, 0)
    ∃ d : PeriodicCoeffStrip η b, d.ρ₁ ∈ Set.Ioc 0 1 ∧
      ∀ (ρ σ₁ : ℝ) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁),
        ¬ Module.Finite ℂ
          (AnalyticTorusFn ρ ⧸
            LinearMap.range (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ).toLinearMap) := by
  intro η
  obtain ⟨hσ, hper, _, hreal, hJ, _⟩ := thm_bdd_nonvacuity_witness
  obtain ⟨d, hρ₁, hmain⟩ := thm_bdd_linResidual_not_fredholm hσ k g τ b η hper hreal hJ
  exact ⟨d, hρ₁, fun ρ σ₁ hρ_pos hρ_lt hρ_σ₁ ↦ (hmain ρ σ₁ hρ_pos hρ_lt hρ_σ₁).2.2.2⟩

end Papers.arxiv_2208_05954
