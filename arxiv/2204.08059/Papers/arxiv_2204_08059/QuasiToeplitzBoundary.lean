module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08059.QuasiToeplitzAsymptotics

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Boundary Convergence and Determinant Asymptotics for HQT Sequences

This module proves the boundary Schur-complement convergence and log-determinant asymptotics for
Hermitian block tridiagonal quasi-Toeplitz (HQT) matrix sequences `{Q_N}` under standard Lean
axioms:
- basic properties and Riemann–Lebesgue decay of the inverse-symbol Fourier coefficients `Φ(n)`;
- invertibility of `H` and `K`, convergence `S_N → S_∞ = diag(L, R)`, and Hermiticity of `L`
  and `R` (`lem_terzo_part1`, `lem_terzo_part2`, `lem_terzo`);
- block-diagonal positivity and Rayleigh bounds for `S_∞` (`isHermitian_hqtLimitBoundary`,
  `posDef_hqtLimitBoundary_iff`, `le_rayleighMin_hqtLimitBoundary_iff`) and Proposition 2.1
  (`prop_detQ`).

## Main declarations

- `Papers.arxiv_2204_08059.hqtInvFourier_neg`,
  `Papers.arxiv_2204_08059.isHermitian_hqtInvFourier_zero`,
  `Papers.arxiv_2204_08059.posDef_hqtInvFourier_zero`,
  `Papers.arxiv_2204_08059.tendsto_hqtInvFourier_atTop`,
  `Papers.arxiv_2204_08059.tendsto_hqtInvFourier_neg_atTop`
- `Papers.arxiv_2204_08059.lem_terzo_part1`,
  `Papers.arxiv_2204_08059.lem_terzo_part2`,
  `Papers.arxiv_2204_08059.lem_terzo`
- `Papers.arxiv_2204_08059.isHermitian_hqtLimitBoundary`,
  `Papers.arxiv_2204_08059.posDef_hqtLimitBoundary_iff`,
  `Papers.arxiv_2204_08059.le_rayleighMin_hqtLimitBoundary_iff`,
  `Papers.arxiv_2204_08059.prop_detQ`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 2.1 and Appendix E:
    `lem_terzo_part1`, `lem_terzo_part2`, `lem_terzo`, `isHermitian_hqtLimitBoundary`,
    `posDef_hqtLimitBoundary_iff`, `le_rayleighMin_hqtLimitBoundary_iff`, `prop_detQ`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Fourier Coefficient Properties of the Inverse Symbol -/

section InvFourierProps

private lemma continuous_finset_sum {X ι α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {a b : ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc_i : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hc_s : Continuous fun θ ↦ ∑ j ∈ s, f j θ :=
      continuous_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hc_i.intervalIntegrable a b) (hc_s.intervalIntegrable a b),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_inv_hqtSymbol_entry {d : ℕ} [NeZero d]
    {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E)
    (a b : Fin d) :
    Continuous fun θ : ℝ ↦ (hqtSymbol D E θ)⁻¹ a b :=
  (continuous_inv_hqtSymbol hD hf).matrix_elem a b

private lemma periodic_inv_hqtSymbol_entry {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin d) :
    Function.Periodic (fun θ : ℝ ↦ (hqtSymbol D E θ)⁻¹ a b) (2 * Real.pi) := by
  intro θ
  dsimp only
  rw [hqtSymbol_periodic D E θ]

private lemma inv_two_pi_mul_integral_exp_int' (k : ℤ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, real_smul, mul_one]
    push_cast
    field_simp [hpi]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hexp : c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]
      push_cast
      ring
    rw [integral_exp_mul_complex hc, hexp, Complex.exp_int_mul_two_pi_mul_I,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]

private lemma exp_neg_I_int_periodic (k : ℤ) :
    Function.Periodic (fun θ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))
      (2 * Real.pi) := by
  intro θ
  dsimp only
  have hsplit : -Complex.I * (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (k : ℂ) * (θ : ℂ) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have heq : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma continuous_exp_neg_I_int (m : ℤ) :
    Continuous fun θ : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma continuous_inv_hqtSymbol_mul_const_exp_entry {d : ℕ} [NeZero d]
    {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E)
    (M : Matrix (Fin d) (Fin d) ℂ) (m : ℤ) (a b : Fin d) :
    Continuous fun θ : ℝ ↦
      (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) • ((hqtSymbol D E θ)⁻¹ * M)) a b := by
  have hfun : (fun θ : ℝ ↦
      (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) • ((hqtSymbol D E θ)⁻¹ * M)) a b) =
      fun θ : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
        ∑ c : Fin d, (hqtSymbol D E θ)⁻¹ a c * M c b := by
    ext θ; simp [Matrix.mul_apply]
  rw [hfun]
  exact (continuous_exp_neg_I_int m).mul (continuous_finset_sum _ fun c _ ↦
    (continuous_inv_hqtSymbol_entry hD hf a c).mul continuous_const)

private lemma continuous_const_mul_inv_hqtSymbol_exp_entry {d : ℕ} [NeZero d]
    {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E)
    (M : Matrix (Fin d) (Fin d) ℂ) (m : ℤ) (a b : Fin d) :
    Continuous fun θ : ℝ ↦
      (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) • (M * (hqtSymbol D E θ)⁻¹)) a b := by
  have hfun : (fun θ : ℝ ↦
      (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) • (M * (hqtSymbol D E θ)⁻¹)) a b) =
      fun θ : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
        ∑ c : Fin d, M a c * (hqtSymbol D E θ)⁻¹ c b := by
    ext θ; simp [Matrix.mul_apply]
  rw [hfun]
  exact (continuous_exp_neg_I_int m).mul (continuous_finset_sum _ fun c _ ↦
    continuous_const.mul (continuous_inv_hqtSymbol_entry hD hf c b))

private lemma tendsto_periodic_fourier_coeff {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun n : ℕ ↦
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f θ * Complex.exp (-Complex.I * ((s * (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf_cont.continuousOn (s := Set.Icc 0 (3 * Real.pi)))) ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.pi / δ)
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnN₀ : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right 1 N₀) hn
  let h : ℝ := Real.pi / (n : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos hn_pos
  have hh_le_pi : h ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hn1)
  have hh_lt_δ : h < δ := by
    have h1 : Real.pi < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
    have h2 : (N₀ : ℝ) * δ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hnN₀ hδ_pos.le
    exact (div_lt_iff₀ hn_pos).mpr (by linarith)
  let k : ℤ := s * (n : ℤ)
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))
  have he_shift : ∀ θ : ℝ, e (θ + h) = -e θ := by
    intro θ
    have hsplit : -Complex.I * (k : ℂ) * ((θ + h : ℝ) : ℂ) =
        -Complex.I * (k : ℂ) * (θ : ℂ) + (-Complex.I * (k : ℂ) * (h : ℂ)) := by
      push_cast; ring
    have harg : -Complex.I * (k : ℂ) * (h : ℂ) = -(s : ℂ) * (Real.pi * Complex.I) := by
      have hn_c : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      dsimp only [k, h]; push_cast; field_simp [hn_c]
    have hexp_pi : Complex.exp (-(s : ℂ) * (Real.pi * Complex.I)) = -1 := by
      rcases hs with rfl | rfl <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    dsimp only [e]
    rw [hsplit, Complex.exp_add, harg, hexp_pi, mul_neg_one]
  have he_cont : Continuous e := continuous_exp_neg_I_int k
  have hg_cont : Continuous (fun θ ↦ f θ * e θ) := hf_cont.mul he_cont
  have hg_per : Function.Periodic (fun θ ↦ f θ * e θ) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [hf_per θ, show e (θ + 2 * Real.pi) = e θ from exp_neg_I_int_periodic k θ]
  let I : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * e θ
  let J : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + h) * e θ
  have hIJ : I = -J := by
    have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + h) * e (θ + h)) = I := by
      rw [intervalIntegral.integral_comp_add_right (fun θ ↦ f θ * e θ) h, zero_add]
      simpa [add_comm] using hg_per.intervalIntegral_add_eq h 0
    have hneg : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + h) * e (θ + h)) = -J := by
      have heq : (fun θ : ℝ ↦ f (θ + h) * e (θ + h)) = fun θ ↦ -(f (θ + h) * e θ) := by
        ext θ; rw [he_shift θ]; ring
      rw [heq, intervalIntegral.integral_neg]
    exact hshift.symm.trans hneg
  have h2I : (2 : ℂ) * I =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - f (θ + h)) * e θ := by
    have hint1 := hg_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦ f (θ + h) * e θ) volume 0 (2 * Real.pi) :=
      ((hf_cont.comp (continuous_id.add continuous_const)).mul he_cont).intervalIntegrable 0
        (2 * Real.pi)
    have heq : (fun θ : ℝ ↦ (f θ - f (θ + h)) * e θ) =
        fun θ ↦ f θ * e θ - f (θ + h) * e θ := funext fun θ ↦ by ring
    symm
    rw [heq, intervalIntegral.integral_sub hint1 hint2, show I - J = (2 : ℂ) * I by rw [hIJ]; ring]
  have hnorm_2I : ‖(2 : ℂ) * I‖ ≤ ε * (2 * Real.pi) := by
    rw [h2I]
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := ε) (f := fun θ : ℝ ↦ (f θ - f (θ + h)) * e θ) fun θ hθ ↦ ?_
    · rwa [show |2 * Real.pi - 0| = 2 * Real.pi by rw [sub_zero, abs_of_pos (by positivity)]]
        at hconst
    · rw [Set.uIoc_of_le (by positivity)] at hθ
      have hθ_mem : θ ∈ Set.Icc 0 (3 * Real.pi) := ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
      have hθh_mem : θ + h ∈ Set.Icc 0 (3 * Real.pi) :=
        ⟨by linarith [hθ.1, hh_pos], by linarith [hθ.2, hh_le_pi]⟩
      have hdist : dist θ (θ + h) < δ := by
        rw [Real.dist_eq, show θ - (θ + h) = -h by ring, abs_neg, abs_of_pos hh_pos]
        exact hh_lt_δ
      have he_norm : ‖e θ‖ = 1 := by
        dsimp only [e]
        rw [show -Complex.I * (k : ℂ) * (θ : ℂ) = -Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) by
          push_cast; ring]
        exact norm_exp_neg_I_mul_real ((k : ℝ) * θ)
      rw [norm_mul, he_norm, mul_one, ← Complex.dist_eq]
      exact (hδ θ hθ_mem (θ + h) hθh_mem hdist).le
  have hI_le : ‖I‖ ≤ ε * Real.pi := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hnorm_2I
    linarith
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  calc
    (2 * Real.pi)⁻¹ * ‖I‖ ≤ (2 * Real.pi)⁻¹ * (ε * Real.pi) :=
      mul_le_mul_of_nonneg_left hI_le (by positivity)
    _ = ε / 2 := by have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
    _ < ε := half_lt_self hε

/-- Conjugate-transpose symmetry `Φ(-n) = Φ(n)ᴴ` of the inverse-symbol Fourier coefficients. -/
theorem hqtInvFourier_neg {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) :
    ∀ n : ℤ, hqtInvFourier D E (-n) = (hqtInvFourier D E n)ᴴ := by
  intro n; ext a b
  rw [conjTranspose_apply, hqtInvFourier_apply, hqtInvFourier_apply, RCLike.star_def,
    map_mul, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
  congr 1
  have hint : IntervalIntegrable (fun θ : ℝ ↦
      (hqtSymbol D E θ)⁻¹ b a * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      volume 0 (2 * Real.pi) :=
    ((continuous_inv_hqtSymbol_entry hD hf b a).mul (continuous_exp_neg_I_int n)).intervalIntegrable
      0 (2 * Real.pi)
  have hconj_int : (starRingEnd ℂ) (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (hqtSymbol D E θ)⁻¹ b a * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ)
        ((hqtSymbol D E θ)⁻¹ b a * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := by
    simpa [Complex.conjCLE_apply] using
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
  rw [hconj_int]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj]
  have hHerm : ((hqtSymbol D E θ)⁻¹).IsHermitian :=
    (posDef_hqtSymbol_of_hqtSymbolInf_pos hD hf θ).inv.isHermitian
  have hinv : starRingEnd ℂ ((hqtSymbol D E θ)⁻¹ b a) = (hqtSymbol D E θ)⁻¹ a b := by
    simpa [conjTranspose_apply, RCLike.star_def] using congr_fun₂ hHerm.eq a b
  rw [hinv, show (starRingEnd ℂ) (-Complex.I * (n : ℂ) * (θ : ℂ)) =
    -Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) by simp]

/-- Hermiticity of the zeroth inverse-symbol Fourier coefficient `Φ(0)`. -/
theorem isHermitian_hqtInvFourier_zero {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) :
    (hqtInvFourier D E 0).IsHermitian := by
  have h := (hqtInvFourier_neg hD hf 0).symm
  rwa [neg_zero] at h

/-- Positive-definiteness of the zeroth inverse-symbol Fourier coefficient `Φ(0)`. -/
theorem posDef_hqtInvFourier_zero {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) :
    (hqtInvFourier D E 0).PosDef := by
  have hHerm := isHermitian_hqtInvFourier_zero hD hf
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  have hHerm_im : (star x ⬝ᵥ (hqtInvFourier D E 0 *ᵥ x)).im = 0 := by
    have h := hHerm.star_dotProduct_mulVec_comm x x
    rw [RCLike.star_def] at h
    exact Complex.conj_eq_iff_im.mp h
  let g : ℝ → ℂ := fun θ ↦ star x ⬝ᵥ ((hqtSymbol D E θ)⁻¹ *ᵥ x)
  have hg_cont : Continuous g := by
    have hfun : g = fun θ : ℝ ↦
        ∑ a : Fin d, star (x a) * ∑ b : Fin d, (hqtSymbol D E θ)⁻¹ a b * x b := by
      ext θ; simp [g, dotProduct, mulVec]
    rw [hfun]
    exact continuous_finset_sum _ fun a _ ↦ continuous_const.mul
      (continuous_finset_sum _ fun b _ ↦
        (continuous_inv_hqtSymbol_entry hD hf a b).mul continuous_const)
  have hre_cont : Continuous fun θ : ℝ ↦ (g θ).re := Complex.continuous_re.comp hg_cont
  obtain ⟨θ₀, _, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hre_cont.continuousOn
  have hm_pos : 0 < (g θ₀).re := (Complex.pos_iff.mp
    ((Matrix.posDef_iff_dotProduct_mulVec.mp
      (posDef_hqtSymbol_of_hqtSymbolInf_pos hD hf θ₀).inv).2 hx)).1
  have hsum_int : star x ⬝ᵥ (hqtInvFourier D E 0 *ᵥ x) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have hterm : ∀ a b : Fin d,
        Continuous fun θ : ℝ ↦ star (x a) * ((hqtSymbol D E θ)⁻¹ a b * x b) := fun a b ↦
      continuous_const.mul ((continuous_inv_hqtSymbol_entry hD hf a b).mul continuous_const)
    simp only [dotProduct, mulVec, Pi.star_apply, hqtInvFourier_apply, Int.cast_zero, mul_zero,
      zero_mul, Complex.exp_zero, mul_one, Finset.mul_sum, ← mul_assoc]
    have hswap1 : (∑ a : Fin d, ∑ b : Fin d,
        star (x a) * ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (hqtSymbol D E θ)⁻¹ a b) * x b) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∑ a : Fin d, ∑ b : Fin d,
          ∫ θ in (0 : ℝ)..(2 * Real.pi), star (x a) * ((hqtSymbol D E θ)⁻¹ a b * x b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hswap1]
    congr 1
    have hsum_in : (∑ a : Fin d, ∑ b : Fin d,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), star (x a) * ((hqtSymbol D E θ)⁻¹ a b * x b)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ a : Fin d, ∑ b : Fin d, star (x a) * ((hqtSymbol D E θ)⁻¹ a b * x b) := by
      rw [intervalIntegral_finset_sum_complex Finset.univ fun a _ ↦
        continuous_finset_sum _ fun b _ ↦ hterm a b]
      exact Finset.sum_congr rfl fun a _ ↦
        (intervalIntegral_finset_sum_complex Finset.univ fun b _ ↦ hterm a b).symm
    rw [hsum_in]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [g, dotProduct, mulVec, Finset.mul_sum]
  have hre_pos : 0 < (star x ⬝ᵥ (hqtInvFourier D E 0 *ᵥ x)).re := by
    have hre_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ).re =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ).re := by
      have hintg := hg_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
      simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hintg).symm
    rw [hsum_int, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hre_int]
    have hmono : (2 * Real.pi) * (g θ₀).re ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ).re := by
      rw [show (2 * Real.pi) * (g θ₀).re = ∫ _ in (0 : ℝ)..(2 * Real.pi), (g θ₀).re by
        simp [mul_comm]]
      exact intervalIntegral.integral_mono_on (by positivity)
        (continuous_const.intervalIntegrable 0 (2 * Real.pi))
        (hre_cont.intervalIntegrable 0 (2 * Real.pi)) fun θ hθ ↦ hθ₀_min hθ
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hle : (g θ₀).re ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ).re := by
      calc
        (g θ₀).re = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (g θ₀).re) := by field_simp [hpi.ne']
        _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ).re :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
    exact lt_of_lt_of_le hm_pos hle
  exact Complex.pos_iff.mpr ⟨hre_pos, hHerm_im.symm⟩

/-- Riemann–Lebesgue decay `Φ(n) → 0` as `n → ∞`. -/
theorem tendsto_hqtInvFourier_atTop {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) :
    Tendsto (fun n : ℕ ↦ hqtInvFourier D E (n : ℤ)) atTop (𝓝 0) :=
  tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ by
    simpa [hqtInvFourier_apply] using tendsto_periodic_fourier_coeff
      (continuous_inv_hqtSymbol_entry hD hf a b) (periodic_inv_hqtSymbol_entry D E a b)
      1 (Or.inl rfl)

/-- Riemann–Lebesgue decay `Φ(-n) → 0` as `n → ∞`. -/
theorem tendsto_hqtInvFourier_neg_atTop {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) :
    Tendsto (fun n : ℕ ↦ hqtInvFourier D E (-(n : ℤ))) atTop (𝓝 0) :=
  tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ by
    simpa [hqtInvFourier_apply] using tendsto_periodic_fourier_coeff
      (continuous_inv_hqtSymbol_entry hD hf a b) (periodic_inv_hqtSymbol_entry D E a b)
      (-1) (Or.inr rfl)

end InvFourierProps

/-! ### 2. Lemma 2.4: Invertibility of `H`, `K` and Convergence of `S_N` -/

section LemmaTerzo

private lemma const_mul_hqtInvFourier_apply_eq {d : ℕ} [NeZero d]
    {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E)
    (M : Matrix (Fin d) (Fin d) ℂ) (m : ℤ) (a b : Fin d) :
    (M * hqtInvFourier D E m) a b =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) • (M * (hqtSymbol D E θ)⁻¹)) a b := by
  have hc_prod : ∀ c : Fin d, Continuous fun θ : ℝ ↦
      M a c * ((hqtSymbol D E θ)⁻¹ c b * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) :=
    fun c ↦ continuous_const.mul
      ((continuous_inv_hqtSymbol_entry hD hf c b).mul (continuous_exp_neg_I_int m))
  rw [Matrix.mul_apply]
  simp only [hqtInvFourier_apply]
  have h1 : (∑ c : Fin d, M a c * (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (hqtSymbol D E θ)⁻¹ c b * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)))) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∑ c : Fin d, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        M a c * ((hqtSymbol D E θ)⁻¹ c b * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_left_comm (M a c), ← intervalIntegral.integral_const_mul]
  rw [h1, ← intervalIntegral_finset_sum_complex Finset.univ fun c _ ↦ hc_prod c]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma hqtInvFourier_mul_const_apply_eq {d : ℕ} [NeZero d]
    {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E)
    (M : Matrix (Fin d) (Fin d) ℂ) (m : ℤ) (a b : Fin d) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) • ((hqtSymbol D E θ)⁻¹ * M)) a b =
      (hqtInvFourier D E m * M) a b := by
  have hfun : (fun θ : ℝ ↦
      (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) • ((hqtSymbol D E θ)⁻¹ * M)) a b) =
      fun θ : ℝ ↦ ∑ c : Fin d,
        ((hqtSymbol D E θ)⁻¹ a c * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) * M c b := by
    ext θ
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hc : ∀ c : Fin d, Continuous fun θ : ℝ ↦
      ((hqtSymbol D E θ)⁻¹ a c * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) * M c b :=
    fun c ↦ ((continuous_inv_hqtSymbol_entry hD hf a c).mul
      (continuous_exp_neg_I_int m)).mul continuous_const
  rw [hfun, intervalIntegral_finset_sum_complex Finset.univ fun c _ ↦ hc c,
    Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, hqtInvFourier_apply]
  ring

private lemma fourier_symbol_mul_inv_eq {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) (k : ℤ) :
    E * hqtInvFourier D E (k + 1) + D * hqtInvFourier D E k + Eᴴ * hqtInvFourier D E (k - 1) =
      if k = 0 then 1 else 0 := by
  ext a b
  have hsplit : ∀ θ : ℝ,
      (Complex.exp (-Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) • (E * (hqtSymbol D E θ)⁻¹) +
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) • (D * (hqtSymbol D E θ)⁻¹) +
        Complex.exp (-Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) • (Eᴴ * (hqtSymbol D E θ)⁻¹))
        a b =
      (if a = b then 1 else 0) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    intro θ
    have hu := isUnit_hqtSymbol_of_hqtSymbolInf_pos hD hf θ
    have hmul : hqtSymbol D E θ * (hqtSymbol D E θ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    have hexp1 : Complex.exp (-Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (-Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmat :
        Complex.exp (-Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) • (E * (hqtSymbol D E θ)⁻¹) +
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) • (D * (hqtSymbol D E θ)⁻¹) +
          Complex.exp (-Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) • (Eᴴ * (hqtSymbol D E θ)⁻¹) =
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      calc
        _ = Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) •
              ((Complex.exp (-Complex.I * (θ : ℂ)) • E + D +
                Complex.exp (Complex.I * (θ : ℂ)) • Eᴴ) * (hqtSymbol D E θ)⁻¹) := by
            rw [hexp1, hexp2]; simp only [Matrix.add_mul, Matrix.smul_mul, smul_add, smul_smul]
        _ = Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) •
              (hqtSymbol D E θ * (hqtSymbol D E θ)⁻¹) := by rw [← hqtSymbol_def]
        _ = Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) • 1 := by rw [hmul]
    simpa [Matrix.one_apply, mul_comm] using congr_fun₂ hmat a b
  have hci : ∀ (m : ℤ) (M : Matrix (Fin d) (Fin d) ℂ), Continuous fun θ : ℝ ↦
      (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) • (M * (hqtSymbol D E θ)⁻¹)) a b :=
    fun m M ↦ continuous_const_mul_inv_hqtSymbol_exp_entry hD hf M m a b
  have hci12 : Continuous fun θ : ℝ ↦
      (Complex.exp (-Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) • (E * (hqtSymbol D E θ)⁻¹)) a b +
        (Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) • (D * (hqtSymbol D E θ)⁻¹)) a b :=
    (hci (k + 1) E).add (hci k D)
  have hlhs : (E * hqtInvFourier D E (k + 1) + D * hqtInvFourier D E k +
      Eᴴ * hqtInvFourier D E (k - 1)) a b =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) • (E * (hqtSymbol D E θ)⁻¹) +
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) • (D * (hqtSymbol D E θ)⁻¹) +
          Complex.exp (-Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) •
            (Eᴴ * (hqtSymbol D E θ)⁻¹)) a b := by
    simp only [Matrix.add_apply, const_mul_hqtInvFourier_apply_eq hD hf]
    rw [← mul_add, ← mul_add,
      ← intervalIntegral.integral_add ((hci (k + 1) E).intervalIntegrable 0 (2 * Real.pi))
        ((hci k D).intervalIntegrable 0 (2 * Real.pi)),
      ← intervalIntegral.integral_add (hci12.intervalIntegrable 0 (2 * Real.pi))
        ((hci (k - 1) Eᴴ).intervalIntegrable 0 (2 * Real.pi))]
  rw [hlhs]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ)⁻¹ : ℂ) _,
    mul_assoc]
  have hfun_e : (fun θ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ)) :=
    funext fun θ ↦ by push_cast; ring_nf
  rw [hfun_e, inv_two_pi_mul_integral_exp_int']
  by_cases hk : k = 0
  · subst hk; simp [Matrix.one_apply]
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp [hk, hnk]

private lemma mulVec_hqtBulk_invFourier_vec {d : ℕ} [NeZero d]
    {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E)
    (u : Fin d → ℂ) {N : ℕ} (hN : 3 ≤ N) :
    let z : EuclideanSpace ℂ (Fin N × Fin d) :=
      WithLp.toLp 2 fun (n, a) ↦ (hqtInvFourier D E (-(n.1 : ℤ)) *ᵥ u) a
    hqtH D E *ᵥ u = 0 →
    ∀ (n : Fin N) (a : Fin d),
      (hqtBulk D E N *ᵥ z.ofLp) (n, a) =
        if n.1 + 1 = N then -(Eᴴ *ᵥ (hqtInvFourier D E (-(N : ℤ)) *ᵥ u)) a else 0 := by
  intro z hu n a
  have hrow : (hqtBulk D E N *ᵥ z.ofLp) (n, a) =
      (if 0 < n.1 then (E *ᵥ (hqtInvFourier D E (1 - (n.1 : ℤ)) *ᵥ u)) a else 0) +
        (D *ᵥ (hqtInvFourier D E (-(n.1 : ℤ)) *ᵥ u)) a +
        (if n.1 + 1 < N then (Eᴴ *ᵥ (hqtInvFourier D E (-((n.1 + 1 : ℕ) : ℤ)) *ᵥ u)) a
          else 0) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    have hterm : ∀ m : Fin N, (∑ b : Fin d, hqtBulk D E N (n, a) (m, b) * z.ofLp (m, b)) =
        (if m.1 = n.1 then (D *ᵥ (hqtInvFourier D E (-(n.1 : ℤ)) *ᵥ u)) a else 0) +
        (if n.1 + 1 = m.1 then
          (Eᴴ *ᵥ (hqtInvFourier D E (-((n.1 + 1 : ℕ) : ℤ)) *ᵥ u)) a else 0) +
        (if m.1 + 1 = n.1 then
          (E *ᵥ (hqtInvFourier D E (1 - (n.1 : ℤ)) *ᵥ u)) a else 0) := by
      intro m
      by_cases h0 : n.1 = m.1
      · obtain rfl := Fin.ext h0; simp [z, hqtBulk_apply, mulVec, dotProduct]
      · have h0' : m.1 ≠ n.1 := fun h ↦ h0 h.symm
        by_cases h1 : n.1 + 1 = m.1
        · have h2 : m.1 + 1 ≠ n.1 := by omega
          have hm_val : -(m.1 : ℤ) = -((n.1 + 1 : ℕ) : ℤ) := by omega
          simp [z, hqtBulk_apply, h0, h0', h1, h2, hm_val, mulVec, dotProduct]
        · by_cases h2 : m.1 + 1 = n.1
          · have hm_val : -(m.1 : ℤ) = 1 - (n.1 : ℤ) := by omega
            simp [z, hqtBulk_apply, h0, h0', h1, h2, hm_val, mulVec, dotProduct]
          · simp [hqtBulk_apply, h0, h0', h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hdiag : (∑ m : Fin N, if m.1 = n.1 then
        (D *ᵥ (hqtInvFourier D E (-(n.1 : ℤ)) *ᵥ u)) a else 0) =
        (D *ᵥ (hqtInvFourier D E (-(n.1 : ℤ)) *ᵥ u)) a := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; simp [show m.1 ≠ n.1 from fun h ↦ hmn (Fin.ext h)]
      · intro h; exact False.elim (h (Finset.mem_univ n))
    have hsup : (∑ m : Fin N, if n.1 + 1 = m.1 then
        (Eᴴ *ᵥ (hqtInvFourier D E (-((n.1 + 1 : ℕ) : ℤ)) *ᵥ u)) a else 0) =
        if n.1 + 1 < N then
          (Eᴴ *ᵥ (hqtInvFourier D E (-((n.1 + 1 : ℕ) : ℤ)) *ᵥ u)) a else 0 := by
      by_cases hnN : n.1 + 1 < N
      · rw [Finset.sum_eq_single ⟨n.1 + 1, hnN⟩]
        · simp [hnN]
        · intro m _ hm; simp [show n.1 + 1 ≠ m.1 from fun h ↦ hm (Fin.ext h.symm)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        · simp [hnN]
        · intro m _; have hm := m.2; simp [show n.1 + 1 ≠ m.1 by omega]
    have hsub : (∑ m : Fin N, if m.1 + 1 = n.1 then
        (E *ᵥ (hqtInvFourier D E (1 - (n.1 : ℤ)) *ᵥ u)) a else 0) =
        if 0 < n.1 then (E *ᵥ (hqtInvFourier D E (1 - (n.1 : ℤ)) *ᵥ u)) a else 0 := by
      by_cases hn0 : 0 < n.1
      · rw [Finset.sum_eq_single ⟨n.1 - 1, by omega⟩]
        · simp [hn0, show n.1 - 1 + 1 = n.1 by omega]
        · intro m _ hm; simp [show m.1 + 1 ≠ n.1 from fun h ↦ hm (Fin.ext (by dsimp; omega))]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        · simp [hn0]
        · intro m _; simp [show m.1 + 1 ≠ n.1 by omega]
    rw [hdiag, hsup, hsub]; ring
  rw [hrow]
  have hid_u := congr_fun (congr_arg (· *ᵥ u) (fourier_symbol_mul_inv_eq hD hf (-(n.1 : ℤ)))) a
  simp only [Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec] at hid_u
  have h1 : -(n.1 : ℤ) + 1 = 1 - (n.1 : ℤ) := by ring
  have h2 : -(n.1 : ℤ) - 1 = -((n.1 + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2] at hid_u
  by_cases hn0 : n.1 = 0
  · have hn_not_pos : ¬ 0 < n.1 := by omega
    have hnN : n.1 + 1 < N := by omega
    have hnotN : ¬ n.1 + 1 = N := by omega
    have hn_zero : -(n.1 : ℤ) = 0 := by simp [hn0]
    have hsub1 : -((n.1 + 1 : ℕ) : ℤ) = -1 := by simp [hn0]
    have heq0 : 1 - (n.1 : ℤ) = 1 := by simp [hn0]
    rw [hn_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Matrix.one_mulVec] at hid_u
    rw [heq0, hsub1] at hid_u
    have hHu := congr_fun hu a
    rw [hqtH_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Pi.sub_apply, Pi.zero_apply] at hHu
    simp only [hn_not_pos, hnN, hnotN, ↓reduceIte, zero_add, hn_zero, hsub1]
    linear_combination hid_u + hHu
  · have hn_pos : 0 < n.1 := Nat.pos_of_ne_zero hn0
    have hne0 : -(n.1 : ℤ) ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), Matrix.zero_mulVec, Pi.zero_apply] at hid_u
    by_cases hnN : n.1 + 1 = N
    · have hsub : -((n.1 + 1 : ℕ) : ℤ) = -(N : ℤ) := by rw [hnN]
      simp only [hn_pos, ↓reduceIte, hnN]
      rw [hsub] at hid_u
      simp only [show ¬ N < N from lt_irrefl N, ↓reduceIte, add_zero]
      linear_combination hid_u
    · have hn_lt : n.1 + 1 < N := by omega
      simp only [hn_pos, ↓reduceIte, hn_lt, hnN]
      exact hid_u

/-- Invertibility of `H = I - E Φ(1)` and `K = I - Φ(1) E` when `D` is Hermitian and
`0 < hqtSymbolInf D E`. -/
theorem lem_terzo_part1 {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) :
    IsUnit (hqtH D E) ∧ IsUnit (hqtK D E) := by
  have hH : IsUnit (hqtH D E) := by
    by_contra hnot
    have hdet0 : (hqtH D E).det = 0 := by
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot
    obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hPhi0_unit := (posDef_hqtInvFourier_zero hD hf).isUnit
    let z0 : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (hqtInvFourier D E 0 *ᵥ u)
    have hz0_ne : z0 ≠ 0 := by
      intro hz0
      have hv : hqtInvFourier D E 0 *ᵥ u = 0 := by
        ext a; simpa [z0] using congr_arg (fun w : EuclideanSpace ℂ (Fin d) ↦ w.ofLp a) hz0
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hPhi0_unit).ne_zero
        (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, hv⟩)
    have hc_pos : 0 < hqtSymbolInf D E * ‖z0‖ ^ 2 :=
      mul_pos hf (sq_pos_of_pos (norm_pos_iff.mpr hz0_ne))
    let upper : ℕ → ℝ := fun N ↦
      ‖WithLp.toLp 2 (hqtInvFourier D E (1 - (N : ℤ)) *ᵥ u)‖ *
        ‖WithLp.toLp 2 (Eᴴ *ᵥ (hqtInvFourier D E (-(N : ℤ)) *ᵥ u))‖
    have hbound : ∀ N : ℕ, 3 ≤ N → hqtSymbolInf D E * ‖z0‖ ^ 2 ≤ upper N := by
      intro N hN
      let z : EuclideanSpace ℂ (Fin N × Fin d) :=
        WithLp.toLp 2 fun (n, a) ↦ (hqtInvFourier D E (-(n.1 : ℤ)) *ᵥ u) a
      have hz_norm : ‖z0‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        have hsum : ‖z‖ ^ 2 = ∑ n : Fin N, ‖hqtSlice z n‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, hqtSlice_ofLp]
          exact Fintype.sum_prod_type fun p : Fin N × Fin d ↦ ‖z.ofLp p‖ ^ 2
        have h0_eq : hqtSlice z ⟨0, by omega⟩ = z0 := by ext a; simp [z, z0]
        rw [hsum, ← h0_eq]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖hqtSlice z i‖)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin N))
      have hbulk_ge : hqtSymbolInf D E * ‖z0‖ ^ 2 ≤
          (inner ℂ z ((hqtBulk D E N).toEuclideanLin z)).re := by
        have h1 := mul_le_mul_of_nonneg_left hz_norm hf.le
        have h2 := mul_le_mul_of_nonneg_right
          ((lem_secondo_part2 D E (hqtSymbolInf D E)).mpr le_rfl N (by omega)) (sq_nonneg ‖z‖)
        exact le_trans h1 (le_trans h2 (rayleighMin_mul_norm_sq_le (hqtBulk D E N) z))
      have hbulk_eq : inner ℂ z ((hqtBulk D E N).toEuclideanLin z) =
          -inner ℂ (WithLp.toLp 2 (hqtInvFourier D E (1 - (N : ℤ)) *ᵥ u))
            (WithLp.toLp 2 (Eᴴ *ᵥ (hqtInvFourier D E (-(N : ℤ)) *ᵥ u))) := by
        rw [← Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
          Matrix.ofLp_toEuclideanCLM, dotProduct_comm, dotProduct, Fintype.sum_prod_type]
        simp only [Pi.star_apply]
        have hmv := mulVec_hqtBulk_invFourier_vec hD hf u hN hu_zero
        have hterm : ∀ n : Fin N,
            (∑ a : Fin d, star (z.ofLp (n, a)) * (hqtBulk D E N *ᵥ z.ofLp) (n, a)) =
              if n.1 + 1 = N then
                -inner ℂ (WithLp.toLp 2 (hqtInvFourier D E (1 - (N : ℤ)) *ᵥ u))
                  (WithLp.toLp 2 (Eᴴ *ᵥ (hqtInvFourier D E (-(N : ℤ)) *ᵥ u)))
              else 0 := by
          intro n
          by_cases hn : n.1 + 1 = N
          · have hsub : -(n.1 : ℤ) = 1 - (N : ℤ) := by omega
            simp only [hn, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
              Pi.star_apply]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hmv n a]; simp [z, hsub, hn, mul_comm]
          · simp only [hn, ↓reduceIte]
            exact Finset.sum_eq_zero fun a _ ↦ by rw [hmv n a]; simp [hn]
        simp_rw [hterm]
        rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · simp [show N - 1 + 1 = N by omega]
        · intro n _ hn; simp [show n.1 + 1 ≠ N from fun h ↦ hn (Fin.ext (by dsimp; omega))]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have hinner_le : (inner ℂ z ((hqtBulk D E N).toEuclideanLin z)).re ≤ upper N := by
        rw [hbulk_eq]
        calc
          (-inner ℂ (WithLp.toLp 2 (hqtInvFourier D E (1 - (N : ℤ)) *ᵥ u))
              (WithLp.toLp 2 (Eᴴ *ᵥ (hqtInvFourier D E (-(N : ℤ)) *ᵥ u)))).re
            ≤ ‖-inner ℂ (WithLp.toLp 2 (hqtInvFourier D E (1 - (N : ℤ)) *ᵥ u))
                (WithLp.toLp 2 (Eᴴ *ᵥ (hqtInvFourier D E (-(N : ℤ)) *ᵥ u)))‖ :=
              Complex.re_le_norm _
          _ = ‖inner ℂ (WithLp.toLp 2 (hqtInvFourier D E (1 - (N : ℤ)) *ᵥ u))
                (WithLp.toLp 2 (Eᴴ *ᵥ (hqtInvFourier D E (-(N : ℤ)) *ᵥ u)))‖ := norm_neg _
          _ ≤ upper N := norm_inner_le_norm _ _
      exact le_trans hbulk_ge hinner_le
    have hcont_vec : ∀ K : Matrix (Fin d) (Fin d) ℂ,
        Continuous fun M : Matrix (Fin d) (Fin d) ℂ ↦ ‖WithLp.toLp 2 (K *ᵥ (M *ᵥ u))‖ := fun K ↦
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℂ)).comp
        (Continuous.matrix_mulVec continuous_const
          (continuous_id.matrix_mulVec continuous_const))).norm
    have ht1 : Tendsto (fun N : ℕ ↦ ‖WithLp.toLp 2 (hqtInvFourier D E (1 - (N : ℤ)) *ᵥ u)‖)
        atTop (𝓝 0) := by
      have h0 : ‖WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          ((0 : Matrix (Fin d) (Fin d) ℂ) *ᵥ u))‖ = 0 := by simp
      have hlim : Tendsto (fun N : ℕ ↦ ‖WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          (hqtInvFourier D E (-((N - 1 : ℕ) : ℤ)) *ᵥ u))‖) atTop (𝓝 0) := by
        rw [← h0]
        exact ((hcont_vec 1).tendsto 0).comp
          ((tendsto_hqtInvFourier_neg_atTop hD hf).comp (tendsto_sub_atTop_nat 1))
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp [show (-((N - 1 : ℕ) : ℤ)) = 1 - (N : ℤ) by omega]
    have ht2 : Tendsto (fun N : ℕ ↦
        ‖WithLp.toLp 2 (Eᴴ *ᵥ (hqtInvFourier D E (-(N : ℤ)) *ᵥ u))‖) atTop (𝓝 0) := by
      have h0 : ‖WithLp.toLp 2 (Eᴴ *ᵥ ((0 : Matrix (Fin d) (Fin d) ℂ) *ᵥ u))‖ = 0 := by simp
      rw [← h0]; exact ((hcont_vec Eᴴ).tendsto 0).comp (tendsto_hqtInvFourier_neg_atTop hD hf)
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa [upper] using ht1.mul ht2)
      (eventually_atTop.mpr ⟨3, hbound⟩)
    linarith
  have hK : IsUnit (hqtK D E) := by
    by_contra hnot
    have hdet0 : (hqtK D E).det = 0 := by
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot
    obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hHE : hqtH D E * E = E * hqtK D E := by
      rw [hqtH_def, hqtK_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    have hHEu : hqtH D E *ᵥ (E *ᵥ u) = 0 := by
      rw [Matrix.mulVec_mulVec, hHE, ← Matrix.mulVec_mulVec, hu_zero, Matrix.mulVec_zero]
    have hEu_ne : E *ᵥ u ≠ 0 := fun h0 ↦ hu_ne <| by
      have hKu := hu_zero
      rwa [hqtK_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h0,
        Matrix.mulVec_zero, sub_zero] at hKu
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hH).ne_zero
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨E *ᵥ u, hEu_ne, hHEu⟩)
  exact ⟨hH, hK⟩

private def hqtBlockCol {N d : ℕ} (X : Matrix (Fin N × Fin d) (Fin d) ℂ) (k : Fin N) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦ X (k, a) b

private lemma colEmbed_conjTranspose_mul_eq {N d : ℕ} (hN : 1 ≤ N)
    (X : Matrix (Fin N × Fin d) (Fin d) ℂ) :
    (hqtColEmbed d N)ᴴ * X = hqtBlockCol X ⟨0, hN⟩ := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hN⟩]
  · rw [Finset.sum_eq_single a]
    · simp [hqtBlockCol, conjTranspose_apply]
    · intro c _ hca; simp [conjTranspose_apply, hca]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro i _ hi0; refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [conjTranspose_apply, show i.1 ≠ 0 from fun h ↦ hi0 (Fin.ext h)]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

private lemma rowEmbed_mul_eq {N d : ℕ} (hN : 1 ≤ N)
    (X : Matrix (Fin N × Fin d) (Fin d) ℂ) :
    hqtRowEmbed d N * X = hqtBlockCol X ⟨N - 1, by omega⟩ := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨N - 1, by omega⟩]
  · rw [Finset.sum_eq_single a]
    · simp [hqtBlockCol, show N - 1 + 1 = N by omega]
    · intro c _ hca; simp [hca.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro i _ hiN; refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [show i.1 + 1 ≠ N from fun h ↦ hiN (Fin.ext (by dsimp; omega))]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

private lemma blockCol_inv_hqtBulk_eq {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) {N : ℕ} (hN : 1 ≤ N)
    (X Y : Matrix (Fin N × Fin d) (Fin d) ℂ) (hXY : hqtBulk D E N * X = Y) (k : Fin N) :
    hqtBlockCol X k =
      hqtInvFourier D E (-((k.1 + 1 : ℕ) : ℤ)) * Eᴴ * hqtBlockCol X ⟨0, hN⟩ +
        (∑ m : Fin N, hqtInvFourier D E ((m.1 : ℤ) - (k.1 : ℤ)) * hqtBlockCol Y m) +
        hqtInvFourier D E ((N : ℤ) - (k.1 : ℤ)) * E * hqtBlockCol X ⟨N - 1, by omega⟩ := by
  have hY_block : ∀ m : Fin N, hqtBlockCol Y m =
      (if 0 < m.1 then E * hqtBlockCol X ⟨m.1 - 1, by omega⟩ else 0) +
        D * hqtBlockCol X m +
        (if hmN : m.1 + 1 < N then Eᴴ * hqtBlockCol X ⟨m.1 + 1, hmN⟩ else 0) := by
    intro m; ext a b
    simp only [Matrix.add_apply]
    change Y (m, a) b = _
    rw [← hXY, Matrix.mul_apply, Fintype.sum_prod_type]
    let t2 : Fin N → ℂ := fun n ↦ if n.1 + 1 = m.1 then (E * hqtBlockCol X n) a b else 0
    let t0 : Fin N → ℂ := fun n ↦ if n.1 = m.1 then (D * hqtBlockCol X m) a b else 0
    let t1 : Fin N → ℂ := fun n ↦ if m.1 + 1 = n.1 then (Eᴴ * hqtBlockCol X n) a b else 0
    have hterm : ∀ n : Fin N,
        (∑ c : Fin d, hqtBulk D E N (m, a) (n, c) * X (n, c) b) = t2 n + t0 n + t1 n := by
      intro n; dsimp only [t2, t0, t1]
      by_cases h0 : m.1 = n.1
      · obtain rfl := Fin.ext h0; simp [hqtBlockCol, hqtBulk_apply, Matrix.mul_apply]
      · have h0' : n.1 ≠ m.1 := fun h ↦ h0 h.symm
        by_cases h1 : m.1 + 1 = n.1
        · simp [hqtBlockCol, hqtBulk_apply, h0, h0', h1, show n.1 + 1 ≠ m.1 by omega,
            Matrix.mul_apply]
        · by_cases h2 : n.1 + 1 = m.1
          · simp [hqtBlockCol, hqtBulk_apply, h0, h0', h1, h2, Matrix.mul_apply]
          · simp [hqtBulk_apply, h0, h0', h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs2 : ∑ n : Fin N, t2 n =
        if 0 < m.1 then (E * hqtBlockCol X ⟨m.1 - 1, by omega⟩) a b else 0 := by
      dsimp only [t2]
      by_cases hm0 : 0 < m.1
      · rw [Finset.sum_eq_single ⟨m.1 - 1, by omega⟩]
        · simp [hm0, show m.1 - 1 + 1 = m.1 by omega]
        · intro n _ hn; simp [show n.1 + 1 ≠ m.1 from fun h ↦ hn (Fin.ext (by dsimp; omega))]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        · simp [hm0]
        · intro n _; simp [show n.1 + 1 ≠ m.1 by omega]
    have hs0 : ∑ n : Fin N, t0 n = (D * hqtBlockCol X m) a b := by
      dsimp only [t0]; rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hn; simp [show n.1 ≠ m.1 from fun h ↦ hn (Fin.ext h)]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hs1 : ∑ n : Fin N, t1 n =
        if hmN : m.1 + 1 < N then (Eᴴ * hqtBlockCol X ⟨m.1 + 1, hmN⟩) a b else 0 := by
      dsimp only [t1]
      by_cases hmN : m.1 + 1 < N
      · rw [Finset.sum_eq_single ⟨m.1 + 1, hmN⟩]
        · simp [hmN]
        · intro n _ hn; simp [show m.1 + 1 ≠ n.1 from fun h ↦ hn (Fin.ext (by dsimp; omega))]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        · simp [hmN]
        · intro n _; have hn := n.2; simp [show m.1 + 1 ≠ n.1 by omega]
    rw [hs2, hs0, hs1]
    by_cases hm0 : 0 < m.1 <;> by_cases hmN : m.1 + 1 < N <;> simp [hm0, hmN]
  let e : ℤ → ℝ → ℂ := fun m θ ↦ Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
  have he_add : ∀ m n : ℤ, ∀ θ : ℝ, e m θ * e n θ = e (m + n) θ := fun m n θ ↦ by
    dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpoly : ∀ θ : ℝ,
      hqtSymbol D E θ * (∑ m : Fin N, e (m.1 + 1 : ℕ) θ • hqtBlockCol X m) =
        Eᴴ * hqtBlockCol X ⟨0, hN⟩ +
          (∑ m : Fin N, e (m.1 + 1 : ℕ) θ • hqtBlockCol Y m) +
          e (N + 1 : ℕ) θ • (E * hqtBlockCol X ⟨N - 1, by omega⟩) := by
    intro θ
    have hexp_split : hqtSymbol D E θ = e 1 θ • E + D + e (-1) θ • Eᴴ := by
      rw [hqtSymbol_def]; dsimp only [e]; simp
    rw [hexp_split, Matrix.add_mul, Matrix.add_mul, Matrix.mul_sum, Matrix.mul_sum,
      Matrix.mul_sum]
    simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, he_add]
    have hs1 : (∑ m : Fin N, e (1 + (m.1 + 1 : ℕ)) θ • (E * hqtBlockCol X m)) =
        (∑ m : Fin N, e (m.1 + 1 : ℕ) θ •
          (if 0 < m.1 then E * hqtBlockCol X ⟨m.1 - 1, by omega⟩ else 0)) +
          e (N + 1 : ℕ) θ • (E * hqtBlockCol X ⟨N - 1, by omega⟩) := by
      obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      have h0 : e ((0 : Fin (N' + 1)).1 + 1 : ℕ) θ •
          (if 0 < (0 : Fin (N' + 1)).1 then
            E * hqtBlockCol X ⟨(0 : Fin (N' + 1)).1 - 1, by omega⟩ else 0) = 0 := by simp
      have hlast : e (1 + ((Fin.last N').1 + 1 : ℕ)) θ • (E * hqtBlockCol X (Fin.last N')) =
          e (N'.succ + 1 : ℕ) θ • (E * hqtBlockCol X ⟨N'.succ - 1, by omega⟩) := by
        rw [show (1 : ℤ) + ((Fin.last N').1 + 1 : ℕ) = (N'.succ + 1 : ℕ) by simp; omega,
          show (Fin.last N' : Fin (N' + 1)) = ⟨N'.succ - 1, by omega⟩ from Fin.ext (by simp)]
      have hmid : ∑ m : Fin N', e (1 + ((m.castSucc).1 + 1 : ℕ)) θ •
          (E * hqtBlockCol X m.castSucc) =
          ∑ m : Fin N', e ((m.succ).1 + 1 : ℕ) θ •
            (if 0 < (m.succ).1 then E * hqtBlockCol X ⟨(m.succ).1 - 1, by omega⟩ else 0) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hpos : 0 < (m.succ).1 := by simp
        rw [show (1 : ℤ) + ((m.castSucc).1 + 1 : ℕ) = ((m.succ).1 + 1 : ℕ) by simp; omega,
          ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
          show (⟨(m.succ).1 - 1, by omega⟩ : Fin (N' + 1)) = m.castSucc from Fin.ext (by simp)]
      rw [h0, zero_add, hmid, hlast]
    have hs2 : (∑ m : Fin N, e (-1 + (m.1 + 1 : ℕ)) θ • (Eᴴ * hqtBlockCol X m)) =
        Eᴴ * hqtBlockCol X ⟨0, hN⟩ +
          ∑ m : Fin N, e (m.1 + 1 : ℕ) θ •
            (if hmN : m.1 + 1 < N then Eᴴ * hqtBlockCol X ⟨m.1 + 1, hmN⟩ else 0) := by
      obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : e ((-1 : ℤ) + ((0 : Fin (N' + 1)).1 + 1 : ℕ)) θ • (Eᴴ * hqtBlockCol X 0) =
          Eᴴ * hqtBlockCol X ⟨0, hN⟩ := by
        rw [show e ((-1 : ℤ) + ((0 : Fin (N' + 1)).1 + 1 : ℕ)) θ = 1 by simp [e], one_smul]; rfl
      have hlast : e ((Fin.last N').1 + 1 : ℕ) θ •
          (if hmN : (Fin.last N').1 + 1 < N' + 1 then
            Eᴴ * hqtBlockCol X ⟨(Fin.last N').1 + 1, hmN⟩ else 0) = 0 := by
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (by simp)), smul_zero]
      have hmid : ∑ m : Fin N', e (-1 + ((m.succ).1 + 1 : ℕ)) θ •
          (Eᴴ * hqtBlockCol X m.succ) =
          ∑ m : Fin N', e ((m.castSucc).1 + 1 : ℕ) θ •
            (if hmN : (m.castSucc).1 + 1 < N'.succ then
              Eᴴ * hqtBlockCol X ⟨(m.castSucc).1 + 1, hmN⟩ else 0) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hlt : (m.castSucc).1 + 1 < N'.succ := by simp [m.2]
        rw [show (-1 : ℤ) + ((m.succ).1 + 1 : ℕ) = ((m.castSucc).1 + 1 : ℕ) by simp]
        simp only [hlt, ↓reduceDIte]
        rw [show (⟨(m.castSucc).1 + 1, hlt⟩ : Fin (N' + 1)) = m.succ from Fin.ext (by simp)]
      rw [h0, hlast, add_zero, hmid]
    rw [hs1, hs2]
    simp_rw [hY_block, smul_add, Finset.sum_add_distrib]
    abel
  ext a b
  have hint_lhs : (hqtBlockCol X k) a b = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ m : Fin N, e (m.1 + 1 : ℕ) θ • hqtBlockCol X m) a b *
          e (-((k.1 + 1 : ℕ) : ℤ)) θ := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    have hcont : ∀ m : Fin N, Continuous fun θ : ℝ ↦
        e (m.1 + 1 : ℕ) θ * hqtBlockCol X m a b * e (-((k.1 + 1 : ℕ) : ℤ)) θ := fun m ↦
      ((continuous_exp_neg_I_int _).mul continuous_const).mul (continuous_exp_neg_I_int _)
    rw [intervalIntegral_finset_sum_complex Finset.univ fun m _ ↦ hcont m, Finset.mul_sum]
    have hterm : ∀ m : Fin N, ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        e (m.1 + 1 : ℕ) θ * hqtBlockCol X m a b * e (-((k.1 + 1 : ℕ) : ℤ)) θ =
        if m = k then hqtBlockCol X k a b else 0 := fun m ↦ by
      have heq : (fun θ : ℝ ↦
          e (m.1 + 1 : ℕ) θ * hqtBlockCol X m a b * e (-((k.1 + 1 : ℕ) : ℤ)) θ) =
          fun θ : ℝ ↦ hqtBlockCol X m a b *
            Complex.exp (Complex.I * (((k.1 : ℤ) - (m.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) :=
        funext fun θ ↦ by
          dsimp only [e]
          rw [mul_right_comm _ (hqtBlockCol X m a b), ← Complex.exp_add,
            mul_comm _ (hqtBlockCol X m a b)]
          congr 2; push_cast; ring
      rw [heq, intervalIntegral.integral_const_mul, ← mul_assoc,
        mul_comm ((2 * Real.pi : ℝ)⁻¹ : ℂ) _, mul_assoc, inv_two_pi_mul_integral_exp_int']
      by_cases hmk : m = k
      · subst hmk; simp
      · have hne : (k.1 : ℤ) - (m.1 : ℤ) ≠ 0 := fun h ↦ hmk (Fin.ext (by omega))
        simp [hmk, hne]
    simp_rw [hterm]; simp
  have hid_pt : ∀ θ : ℝ,
      (∑ m : Fin N, e (m.1 + 1 : ℕ) θ • hqtBlockCol X m) a b * e (-((k.1 + 1 : ℕ) : ℤ)) θ =
      (e (-((k.1 + 1 : ℕ) : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * (Eᴴ * hqtBlockCol X ⟨0, hN⟩)) +
        (∑ m : Fin N, e ((m.1 : ℤ) - (k.1 : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * hqtBlockCol Y m)) +
        e ((N : ℤ) - (k.1 : ℤ)) θ •
          ((hqtSymbol D E θ)⁻¹ * (E * hqtBlockCol X ⟨N - 1, by omega⟩))) a b := by
    intro θ
    have hu := isUnit_hqtSymbol_of_hqtSymbolInf_pos hD hf θ
    have hinv_mul : (hqtSymbol D E θ)⁻¹ * hqtSymbol D E θ = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    have hLHS : ∑ m : Fin N, e (m.1 + 1 : ℕ) θ • hqtBlockCol X m =
        (hqtSymbol D E θ)⁻¹ *
          (hqtSymbol D E θ * ∑ m : Fin N, e (m.1 + 1 : ℕ) θ • hqtBlockCol X m) := by
      rw [← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]
    have hsm :
        e (-((k.1 + 1 : ℕ) : ℤ)) θ •
          ((hqtSymbol D E θ)⁻¹ *
            (Eᴴ * hqtBlockCol X ⟨0, hN⟩ +
              (∑ m : Fin N, e (m.1 + 1 : ℕ) θ • hqtBlockCol Y m) +
              e (N + 1 : ℕ) θ • (E * hqtBlockCol X ⟨N - 1, by omega⟩))) =
        e (-((k.1 + 1 : ℕ) : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * (Eᴴ * hqtBlockCol X ⟨0, hN⟩)) +
          (∑ m : Fin N,
            e ((m.1 : ℤ) - (k.1 : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * hqtBlockCol Y m)) +
          e ((N : ℤ) - (k.1 : ℤ)) θ •
            ((hqtSymbol D E θ)⁻¹ * (E * hqtBlockCol X ⟨N - 1, by omega⟩)) := by
      rw [Matrix.mul_add, Matrix.mul_add, smul_add, smul_add, Matrix.mul_sum, Finset.smul_sum]
      simp_rw [Matrix.mul_smul, smul_smul, he_add]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show (-((k.1 + 1 : ℕ) : ℤ)) + (m.1 + 1 : ℕ) = (m.1 : ℤ) - (k.1 : ℤ) by push_cast; ring]
      · rw [show (-((k.1 + 1 : ℕ) : ℤ)) + (N + 1 : ℕ) = (N : ℤ) - (k.1 : ℤ) by push_cast; ring]
    have hmat : e (-((k.1 + 1 : ℕ) : ℤ)) θ •
          (∑ m : Fin N, e (m.1 + 1 : ℕ) θ • hqtBlockCol X m) =
        e (-((k.1 + 1 : ℕ) : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * (Eᴴ * hqtBlockCol X ⟨0, hN⟩)) +
          (∑ m : Fin N, e ((m.1 : ℤ) - (k.1 : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * hqtBlockCol Y m)) +
          e ((N : ℤ) - (k.1 : ℤ)) θ •
            ((hqtSymbol D E θ)⁻¹ * (E * hqtBlockCol X ⟨N - 1, by omega⟩)) := by
      rw [hLHS, hpoly θ, hsm]
    have hpt := congr_fun₂ hmat a b
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm] at hpt
    exact hpt
  let f1 : ℝ → ℂ := fun θ ↦
    (e (-((k.1 + 1 : ℕ) : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * (Eᴴ * hqtBlockCol X ⟨0, hN⟩))) a b
  let f2m : Fin N → ℝ → ℂ := fun m θ ↦
    (e ((m.1 : ℤ) - (k.1 : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * hqtBlockCol Y m)) a b
  let f3 : ℝ → ℂ := fun θ ↦
    (e ((N : ℤ) - (k.1 : ℤ)) θ •
      ((hqtSymbol D E θ)⁻¹ * (E * hqtBlockCol X ⟨N - 1, by omega⟩))) a b
  have hc1 : Continuous f1 := continuous_inv_hqtSymbol_mul_const_exp_entry hD hf _ _ a b
  have hc2m : ∀ m : Fin N, Continuous (f2m m) := fun m ↦
    continuous_inv_hqtSymbol_mul_const_exp_entry hD hf _ _ a b
  have hc2 : Continuous fun θ ↦ ∑ m : Fin N, f2m m θ :=
    continuous_finset_sum _ fun m _ ↦ hc2m m
  have hc3 : Continuous f3 := continuous_inv_hqtSymbol_mul_const_exp_entry hD hf _ _ a b
  have hc12 : Continuous fun θ : ℝ ↦ f1 θ + ∑ m : Fin N, f2m m θ := hc1.add hc2
  have hsum_eq : (fun θ : ℝ ↦
      (e (-((k.1 + 1 : ℕ) : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * (Eᴴ * hqtBlockCol X ⟨0, hN⟩)) +
        (∑ m : Fin N, e ((m.1 : ℤ) - (k.1 : ℤ)) θ • ((hqtSymbol D E θ)⁻¹ * hqtBlockCol Y m)) +
        e ((N : ℤ) - (k.1 : ℤ)) θ •
          ((hqtSymbol D E θ)⁻¹ * (E * hqtBlockCol X ⟨N - 1, by omega⟩))) a b) =
      fun θ : ℝ ↦ f1 θ + (∑ m : Fin N, f2m m θ) + f3 θ := by
    ext θ; simp [f1, f2m, f3, Matrix.sum_apply]
  rw [hint_lhs]
  simp_rw [hid_pt]
  rw [hsum_eq, intervalIntegral.integral_add (hc12.intervalIntegrable 0 (2 * Real.pi))
      (hc3.intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 (2 * Real.pi))
      (hc2.intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral_finset_sum_complex Finset.univ fun m _ ↦ hc2m m,
    mul_add, mul_add, Finset.mul_sum]
  simp only [f1, f2m, f3, e, hqtInvFourier_mul_const_apply_eq hD hf, Matrix.add_apply,
    Matrix.sum_apply, Matrix.mul_assoc]

private lemma tendsto_fromBlocks {α β : Type*}
    {A₁₁ : ℕ → Matrix α α ℂ} {A₁₂ : ℕ → Matrix α β ℂ}
    {A₂₁ : ℕ → Matrix β α ℂ} {A₂₂ : ℕ → Matrix β β ℂ}
    {B₁₁ : Matrix α α ℂ} {B₁₂ : Matrix α β ℂ}
    {B₂₁ : Matrix β α ℂ} {B₂₂ : Matrix β β ℂ}
    (h₁₁ : Tendsto A₁₁ atTop (𝓝 B₁₁)) (h₁₂ : Tendsto A₁₂ atTop (𝓝 B₁₂))
    (h₂₁ : Tendsto A₂₁ atTop (𝓝 B₂₁)) (h₂₂ : Tendsto A₂₂ atTop (𝓝 B₂₂)) :
    Tendsto (fun N ↦ Matrix.fromBlocks (A₁₁ N) (A₁₂ N) (A₂₁ N) (A₂₂ N))
      atTop (𝓝 (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rcases i with a | a <;> rcases j with b | b
  · simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h₁₁ a)) b
  · simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h₁₂ a)) b
  · simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h₂₁ a)) b
  · simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h₂₂ a)) b

private lemma hqtBlockCol_colEmbed {d N : ℕ} (m : Fin N) :
    hqtBlockCol (hqtColEmbed d N) m = if m.1 = 0 then 1 else 0 := by
  ext a b; by_cases hm : m.1 = 0 <;> simp [hqtBlockCol, hm, Matrix.one_apply]

private lemma hqtBlockCol_rowEmbed_conjTranspose {d N : ℕ} (m : Fin N) :
    hqtBlockCol ((hqtRowEmbed d N)ᴴ) m = if m.1 + 1 = N then 1 else 0 := by
  ext a b
  by_cases hm : m.1 + 1 = N
  · simp [hqtBlockCol, conjTranspose_apply, hm, Matrix.one_apply, eq_comm]
  · simp [hqtBlockCol, conjTranspose_apply, hm]

/-- Boundary convergence `S_N → S_∞ = diag(L, R)`: if `A`, `D`, `B` are Hermitian and
`0 < hqtSymbolInf D E`, then `hqtBoundary A D B E` converges to `hqtLimitBoundary A D B E` with
Hermitian blocks `hqtLimitLeft A D E` and `hqtLimitRight D B E`. -/
theorem lem_terzo_part2 {d : ℕ} [NeZero d] {A D B E : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian)
    (hf : 0 < hqtSymbolInf D E) :
    Tendsto (hqtBoundary A D B E) atTop (𝓝 (hqtLimitBoundary A D B E)) ∧
      (hqtLimitLeft A D E).IsHermitian ∧ (hqtLimitRight D B E).IsHermitian := by
  obtain ⟨hH_unit, hK_unit⟩ := lem_terzo_part1 hD hf
  have hH_det : (hqtH D E).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hH_unit).ne_zero
  have hK_det : (hqtK D E).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hK_unit).ne_zero
  have hPhi0_herm := isHermitian_hqtInvFourier_zero hD hf
  have hH_herm_eq : (hqtH D E)ᴴ = 1 - hqtInvFourier D E (-1) * Eᴴ := by
    rw [hqtH_def, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      hqtInvFourier_neg hD hf 1]
  have hHherm_det : ((hqtH D E)ᴴ).det ≠ 0 := by rw [Matrix.det_conjTranspose]; simp [hH_det]
  let Φ : ℤ → Matrix (Fin d) (Fin d) ℂ := hqtInvFourier D E
  let C₁ : ℕ → Matrix (Fin d) (Fin d) ℂ :=
    fun N ↦ (hqtColEmbed d N)ᴴ * (hqtBulk D E N)⁻¹ * hqtColEmbed d N
  let R₁h : ℕ → Matrix (Fin d) (Fin d) ℂ :=
    fun N ↦ (hqtColEmbed d N)ᴴ * (hqtBulk D E N)⁻¹ * (hqtRowEmbed d N)ᴴ
  let C_N : ℕ → Matrix (Fin d) (Fin d) ℂ :=
    fun N ↦ hqtRowEmbed d N * (hqtBulk D E N)⁻¹ * hqtColEmbed d N
  let R_N : ℕ → Matrix (Fin d) (Fin d) ℂ :=
    fun N ↦ hqtRowEmbed d N * (hqtBulk D E N)⁻¹ * (hqtRowEmbed d N)ᴴ
  let Z : ℕ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ := fun N ↦
    Matrix.fromBlocks (hqtH D E)ᴴ (-(Φ (N : ℤ) * E)) (-(Φ (-(N : ℤ)) * Eᴴ)) (hqtK D E)
  let Z0 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
    Matrix.fromBlocks (hqtH D E)ᴴ 0 0 (hqtK D E)
  let M : ℕ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ := fun N ↦
    Matrix.fromBlocks (C₁ N) (R₁h N) (C_N N) (R_N N)
  let RHS : ℕ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ := fun N ↦
    Matrix.fromBlocks (Φ 0) (Φ ((N : ℤ) - 1)) (Φ (1 - (N : ℤ))) (Φ 0)
  let RHS0 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ := Matrix.fromBlocks (Φ 0) 0 0 (Φ 0)
  have hZ0_det : Z0.det ≠ 0 := by
    dsimp only [Z0]; rw [Matrix.det_fromBlocks_zero₂₁]; exact mul_ne_zero hHherm_det hK_det
  have hZ0_inv : Z0⁻¹ = Matrix.fromBlocks ((hqtH D E)ᴴ)⁻¹ 0 0 (hqtK D E)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [Z0]; rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hHherm_det),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK_det), Matrix.fromBlocks_one]
  have hZ_eq : ∀ N : ℕ, 1 ≤ N → Z N * M N = RHS N := by
    intro N hN
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin N × Fin d) := inferInstance
    have hT_pd : (hqtBulk D E N).PosDef :=
      (posDef_iff_rayleighMin_pos (isHermitian_hqtBulk hD E N)).mpr
        (lt_of_lt_of_le hf ((lem_secondo_part2 D E (hqtSymbolInf D E)).mpr le_rfl N hN))
    have hT_det : IsUnit (hqtBulk D E N).det := (Matrix.isUnit_iff_isUnit_det _).mp hT_pd.isUnit
    let X_C : Matrix (Fin N × Fin d) (Fin d) ℂ := (hqtBulk D E N)⁻¹ * hqtColEmbed d N
    let X_R : Matrix (Fin N × Fin d) (Fin d) ℂ := (hqtBulk D E N)⁻¹ * (hqtRowEmbed d N)ᴴ
    have hXC_mul : hqtBulk D E N * X_C = hqtColEmbed d N := by
      dsimp only [X_C]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT_det, Matrix.one_mul]
    have hXR_mul : hqtBulk D E N * X_R = (hqtRowEmbed d N)ᴴ := by
      dsimp only [X_R]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT_det, Matrix.one_mul]
    have hC1_blk : C₁ N = hqtBlockCol X_C ⟨0, hN⟩ := by
      dsimp only [C₁, X_C]; rw [Matrix.mul_assoc, colEmbed_conjTranspose_mul_eq hN]
    have hCN_blk : C_N N = hqtBlockCol X_C ⟨N - 1, by omega⟩ := by
      dsimp only [C_N, X_C]; rw [Matrix.mul_assoc, rowEmbed_mul_eq hN]
    have hR1h_blk : R₁h N = hqtBlockCol X_R ⟨0, hN⟩ := by
      dsimp only [R₁h, X_R]; rw [Matrix.mul_assoc, colEmbed_conjTranspose_mul_eq hN]
    have hRN_blk : R_N N = hqtBlockCol X_R ⟨N - 1, by omega⟩ := by
      dsimp only [R_N, X_R]; rw [Matrix.mul_assoc, rowEmbed_mul_eq hN]
    have hsumC : ∀ k : Fin N,
        (∑ m : Fin N, Φ ((m.1 : ℤ) - (k.1 : ℤ)) * hqtBlockCol (hqtColEmbed d N) m) =
          Φ (-(k.1 : ℤ)) := fun k ↦ by
      simp_rw [hqtBlockCol_colEmbed]
      rw [Finset.sum_eq_single ⟨0, hN⟩]
      · simp
      · intro m _ hm; simp [show m.1 ≠ 0 from fun h ↦ hm (Fin.ext h)]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hsumR : ∀ k : Fin N,
        (∑ m : Fin N, Φ ((m.1 : ℤ) - (k.1 : ℤ)) * hqtBlockCol ((hqtRowEmbed d N)ᴴ) m) =
          Φ (((N - 1 : ℕ) : ℤ) - (k.1 : ℤ)) := fun k ↦ by
      simp_rw [hqtBlockCol_rowEmbed_conjTranspose]
      rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
      · simp [show N - 1 + 1 = N by omega]
      · intro m _ hm; simp [show m.1 + 1 ≠ N from fun h ↦ hm (Fin.ext (by dsimp; omega))]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hXC0 := blockCol_inv_hqtBulk_eq hD hf hN X_C (hqtColEmbed d N) hXC_mul ⟨0, hN⟩
    have hXCN := blockCol_inv_hqtBulk_eq hD hf hN X_C (hqtColEmbed d N) hXC_mul
      ⟨N - 1, by omega⟩
    have hXR0 := blockCol_inv_hqtBulk_eq hD hf hN X_R (hqtRowEmbed d N)ᴴ hXR_mul ⟨0, hN⟩
    have hXRN := blockCol_inv_hqtBulk_eq hD hf hN X_R (hqtRowEmbed d N)ᴴ hXR_mul
      ⟨N - 1, by omega⟩
    rw [hsumC ⟨0, hN⟩, ← hC1_blk, ← hCN_blk] at hXC0
    rw [hsumC ⟨N - 1, by omega⟩, ← hC1_blk, ← hCN_blk] at hXCN
    rw [hsumR ⟨0, hN⟩, ← hR1h_blk, ← hRN_blk] at hXR0
    rw [hsumR ⟨N - 1, by omega⟩, ← hR1h_blk, ← hRN_blk] at hXRN
    have hz0 : -(((⟨0, hN⟩ : Fin N).1 + 1 : ℕ) : ℤ) = -1 := by simp
    have hz1 : -((⟨0, hN⟩ : Fin N).1 : ℤ) = 0 := by simp
    have hz2 : (N : ℤ) - ((⟨0, hN⟩ : Fin N).1 : ℤ) = (N : ℤ) := by simp
    have hz3 : -(((⟨N - 1, by omega⟩ : Fin N).1 + 1 : ℕ) : ℤ) = -(N : ℤ) := by dsimp; omega
    have hz4 : -((⟨N - 1, by omega⟩ : Fin N).1 : ℤ) = 1 - (N : ℤ) := by dsimp; omega
    have hz5 : (N : ℤ) - ((⟨N - 1, by omega⟩ : Fin N).1 : ℤ) = 1 := by dsimp; omega
    have hz6 : ((N - 1 : ℕ) : ℤ) - ((⟨0, hN⟩ : Fin N).1 : ℤ) = (N : ℤ) - 1 := by dsimp; omega
    have hz7 : ((N - 1 : ℕ) : ℤ) - ((⟨N - 1, by omega⟩ : Fin N).1 : ℤ) = 0 := by dsimp; omega
    rw [hz0, hz1, hz2] at hXC0
    rw [hz3, hz4, hz5] at hXCN
    rw [hz0, hz6, hz2] at hXR0
    rw [hz3, hz7, hz5] at hXRN
    have hH_eq : ∀ {X Y P : Matrix (Fin d) (Fin d) ℂ},
        X = Φ (-1) * Eᴴ * X + P + Φ (N : ℤ) * E * Y →
        (hqtH D E)ᴴ * X + (-(Φ (N : ℤ) * E)) * Y = P := by
      intro X Y P hEq
      rw [hH_herm_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc,
        Matrix.mul_assoc]
      calc
        X - Φ (-1) * (Eᴴ * X) + -(Φ (N : ℤ) * (E * Y))
          = (Φ (-1) * (Eᴴ * X) + P + Φ (N : ℤ) * (E * Y)) - Φ (-1) * (Eᴴ * X) +
              -(Φ (N : ℤ) * (E * Y)) := by
              conv_lhs => arg 1; arg 1; rw [hEq]
              simp only [Matrix.mul_assoc]
        _ = P := by abel
    have hK_eq : ∀ {X Y P : Matrix (Fin d) (Fin d) ℂ},
        Y = Φ (-(N : ℤ)) * Eᴴ * X + P + Φ 1 * E * Y →
        (-(Φ (-(N : ℤ)) * Eᴴ)) * X + hqtK D E * Y = P := by
      intro X Y P hEq
      rw [hqtK_def, Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc,
        Matrix.mul_assoc]
      calc
        -(Φ (-(N : ℤ)) * (Eᴴ * X)) + (Y - Φ 1 * (E * Y))
          = -(Φ (-(N : ℤ)) * (Eᴴ * X)) +
              ((Φ (-(N : ℤ)) * (Eᴴ * X) + P + Φ 1 * (E * Y)) - Φ 1 * (E * Y)) := by
              conv_lhs => arg 2; arg 1; rw [hEq]
              simp only [Matrix.mul_assoc]
        _ = P := by abel
    dsimp only [Z, M, RHS]
    rw [Matrix.fromBlocks_multiply, hH_eq hXC0, hH_eq hXR0, hK_eq hXCN, hK_eq hXRN]
  have hZ_tendsto : Tendsto Z atTop (𝓝 Z0) :=
    tendsto_fromBlocks tendsto_const_nhds
      (by simpa using ((tendsto_hqtInvFourier_atTop hD hf).mul_const E).neg)
      (by simpa using ((tendsto_hqtInvFourier_neg_atTop hD hf).mul_const Eᴴ).neg)
      tendsto_const_nhds
  have hRHS_tendsto : Tendsto RHS atTop (𝓝 RHS0) := by
    have h12 : Tendsto (fun N : ℕ ↦ Φ ((N : ℤ) - 1)) atTop (𝓝 0) := by
      refine ((tendsto_hqtInvFourier_atTop hD hf).comp (tendsto_sub_atTop_nat 1)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp [Φ, show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega]
    have h21 : Tendsto (fun N : ℕ ↦ Φ (1 - (N : ℤ))) atTop (𝓝 0) := by
      refine ((tendsto_hqtInvFourier_neg_atTop hD hf).comp (tendsto_sub_atTop_nat 1)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp [Φ, show -((N - 1 : ℕ) : ℤ) = 1 - (N : ℤ) by omega]
    exact tendsto_fromBlocks tendsto_const_nhds h12 h21 tendsto_const_nhds
  have hZ_inv_tendsto : Tendsto (fun N : ℕ ↦ (Z N)⁻¹) atTop (𝓝 Z0⁻¹) :=
    (continuousAt_id.matrix_inv hZ0_det).tendsto.comp hZ_tendsto
  have hZ_det_ne : ∀ᶠ N in atTop, (Z N).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto Z0).comp hZ_tendsto).eventually_ne hZ0_det
  have hM_tendsto : Tendsto M atTop (𝓝 (Z0⁻¹ * RHS0)) := by
    refine (hZ_inv_tendsto.mul hRHS_tendsto).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hZ_det_ne] with N hN hdet
    calc
      (Z N)⁻¹ * RHS N = (Z N)⁻¹ * (Z N * M N) := by rw [hZ_eq N hN]
      _ = ((Z N)⁻¹ * Z N) * M N := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * M N := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
      _ = M N := Matrix.one_mul _
  have hZ0_RHS0 : Z0⁻¹ * RHS0 =
      Matrix.fromBlocks (((hqtH D E)ᴴ)⁻¹ * Φ 0) 0 0 ((hqtK D E)⁻¹ * Φ 0) := by
    rw [hZ0_inv]; dsimp only [RHS0]; rw [Matrix.fromBlocks_multiply]; simp
  rw [hZ0_RHS0] at hM_tendsto
  have hC1_lim : Tendsto C₁ atTop (𝓝 (((hqtH D E)ᴴ)⁻¹ * Φ 0)) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ by
      simpa [M] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM_tendsto (Sum.inl a))) (Sum.inl b)
  have hR1h_lim : Tendsto R₁h atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ by
      simpa [M] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM_tendsto (Sum.inl a))) (Sum.inr b)
  have hCN_lim : Tendsto C_N atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ by
      simpa [M] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM_tendsto (Sum.inr a))) (Sum.inl b)
  have hRN_lim : Tendsto R_N atTop (𝓝 ((hqtK D E)⁻¹ * Φ 0)) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ by
      simpa [M] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM_tendsto (Sum.inr a))) (Sum.inr b)
  have hC1_herm : ∀ N : ℕ, (C₁ N)ᴴ = C₁ N := fun N ↦ by
    have hTinv := (isHermitian_hqtBulk hD E N).inv
    dsimp only [C₁]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hTinv.eq,
      Matrix.mul_assoc]
  have hRN_herm : ∀ N : ℕ, (R_N N)ᴴ = R_N N := fun N ↦ by
    have hTinv := (isHermitian_hqtBulk hD E N).inv
    dsimp only [R_N]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hTinv.eq,
      Matrix.mul_assoc]
  have hC1_lim_herm : (((hqtH D E)ᴴ)⁻¹ * Φ 0)ᴴ = ((hqtH D E)ᴴ)⁻¹ * Φ 0 :=
    tendsto_nhds_unique
      ((continuous_id.matrix_conjTranspose.tendsto (((hqtH D E)ᴴ)⁻¹ * Φ 0)).comp hC1_lim)
      (hC1_lim.congr fun N ↦ (hC1_herm N).symm)
  have hH_symm_eq : ((hqtH D E)ᴴ)⁻¹ * Φ 0 = Φ 0 * (hqtH D E)⁻¹ := by
    have h1 := hC1_lim_herm.symm
    rwa [Matrix.conjTranspose_mul, hPhi0_herm.eq, Matrix.conjTranspose_nonsing_inv,
      conjTranspose_conjTranspose] at h1
  have hRN_lim_herm : ((hqtK D E)⁻¹ * Φ 0).IsHermitian :=
    tendsto_nhds_unique
      ((continuous_id.matrix_conjTranspose.tendsto ((hqtK D E)⁻¹ * Φ 0)).comp hRN_lim)
      (hRN_lim.congr fun N ↦ (hRN_herm N).symm)
  have hL_herm : (hqtLimitLeft A D E).IsHermitian := by
    rw [Matrix.IsHermitian, hqtLimitLeft_def]
    have hΦH_herm : (Φ 0 * (hqtH D E)⁻¹).IsHermitian := by
      rw [Matrix.IsHermitian, ← hH_symm_eq]; exact hC1_lim_herm
    calc
      (A - Eᴴ * Φ 0 * (hqtH D E)⁻¹ * E)ᴴ
        = (A - Eᴴ * (Φ 0 * (hqtH D E)⁻¹) * E)ᴴ := by simp only [Matrix.mul_assoc]
      _ = Aᴴ - Eᴴ * (Φ 0 * (hqtH D E)⁻¹)ᴴ * (Eᴴ)ᴴ := by
          simp only [conjTranspose_sub, conjTranspose_mul, Matrix.mul_assoc]
      _ = A - Eᴴ * (Φ 0 * (hqtH D E)⁻¹) * E := by
          rw [hA.eq, hΦH_herm.eq, conjTranspose_conjTranspose]
      _ = A - Eᴴ * Φ 0 * (hqtH D E)⁻¹ * E := by simp only [Matrix.mul_assoc]
  have hR_herm : (hqtLimitRight D B E).IsHermitian := by
    rw [Matrix.IsHermitian, hqtLimitRight_def]
    calc
      (B - E * (hqtK D E)⁻¹ * Φ 0 * Eᴴ)ᴴ
        = (B - E * ((hqtK D E)⁻¹ * Φ 0) * Eᴴ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = Bᴴ - (Eᴴ)ᴴ * ((hqtK D E)⁻¹ * Φ 0)ᴴ * Eᴴ := by
          simp only [conjTranspose_sub, conjTranspose_mul, Matrix.mul_assoc]
      _ = B - E * ((hqtK D E)⁻¹ * Φ 0) * Eᴴ := by
          rw [hB.eq, hRN_lim_herm.eq, conjTranspose_conjTranspose]
      _ = B - E * (hqtK D E)⁻¹ * Φ 0 * Eᴴ := by simp only [Matrix.mul_assoc]
  have hS_lim : Tendsto (hqtBoundary A D B E) atTop (𝓝 (hqtLimitBoundary A D B E)) := by
    have hS11 : Tendsto (fun N ↦ A - Eᴴ * C₁ N * E) atTop (𝓝 (hqtLimitLeft A D E)) := by
      have hlim := (tendsto_const_nhds (x := A)).sub ((hC1_lim.const_mul Eᴴ).mul_const E)
      have hlim_eq : A - Eᴴ * (((hqtH D E)ᴴ)⁻¹ * Φ 0) * E = hqtLimitLeft A D E := by
        rw [hH_symm_eq, hqtLimitLeft_def]; simp only [Φ, Matrix.mul_assoc]
      rwa [hlim_eq] at hlim
    have hS12 : Tendsto (fun N ↦ -(Eᴴ * R₁h N * Eᴴ)) atTop (𝓝 0) := by
      simpa using ((hR1h_lim.const_mul Eᴴ).mul_const Eᴴ).neg
    have hS21 : Tendsto (fun N ↦ -(E * C_N N * E)) atTop (𝓝 0) := by
      simpa using ((hCN_lim.const_mul E).mul_const E).neg
    have hS22 : Tendsto (fun N ↦ B - E * R_N N * Eᴴ) atTop (𝓝 (hqtLimitRight D B E)) := by
      have hlim := (tendsto_const_nhds (x := B)).sub ((hRN_lim.const_mul E).mul_const Eᴴ)
      have hlim_eq : B - E * ((hqtK D E)⁻¹ * Φ 0) * Eᴴ = hqtLimitRight D B E := by
        rw [hqtLimitRight_def]; simp only [Φ, Matrix.mul_assoc]
      rwa [hlim_eq] at hlim
    have heq : hqtBoundary A D B E = fun N ↦
        Matrix.fromBlocks (A - Eᴴ * C₁ N * E) (-(Eᴴ * R₁h N * Eᴴ)) (-(E * C_N N * E))
          (B - E * R_N N * Eᴴ) := by
      ext N x y
      rcases x with a | a <;> rcases y with b | b <;>
        simp [hqtBoundary_def, C₁, R₁h, C_N, R_N, Matrix.mul_assoc]
    rw [heq, hqtLimitBoundary_def]
    exact tendsto_fromBlocks hS11 hS12 hS21 hS22
  exact ⟨hS_lim, hL_herm, hR_herm⟩

/-- Invertibility of `H` and `K`, boundary convergence `S_N → S_∞ = diag(L, R)`, and Hermiticity
of `L` and `R`. -/
theorem lem_terzo {d : ℕ} [NeZero d] {A D B E : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian)
    (hf : 0 < hqtSymbolInf D E) :
    (IsUnit (hqtH D E) ∧ IsUnit (hqtK D E)) ∧
      Tendsto (hqtBoundary A D B E) atTop (𝓝 (hqtLimitBoundary A D B E)) ∧
      (hqtLimitLeft A D E).IsHermitian ∧ (hqtLimitRight D B E).IsHermitian :=
  ⟨lem_terzo_part1 hD hf, lem_terzo_part2 hA hD hB hf⟩

/-- Hermiticity of the limit boundary matrix `S_∞ = hqtLimitBoundary A D B E` when `A`, `D`, `B`
are Hermitian and `0 < hqtSymbolInf D E`. -/
theorem isHermitian_hqtLimitBoundary {d : ℕ} [NeZero d] {A D B E : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian)
    (hf : 0 < hqtSymbolInf D E) :
    (hqtLimitBoundary A D B E).IsHermitian := by
  obtain ⟨_, hL, hR⟩ := lem_terzo_part2 hA hD hB hf
  rw [hqtLimitBoundary_def, Matrix.isHermitian_fromBlocks_iff]
  exact ⟨hL, conjTranspose_zero, conjTranspose_zero, hR⟩

/-- Positive-definiteness of the block-diagonal limit boundary matrix
`S_∞ = hqtLimitBoundary A D B E` is equivalent to `hqtLimitLeft A D E ≻ 0` and
`hqtLimitRight D B E ≻ 0`. -/
theorem posDef_hqtLimitBoundary_iff {d : ℕ} (A D B E : Matrix (Fin d) (Fin d) ℂ) :
    (hqtLimitBoundary A D B E).PosDef ↔
      (hqtLimitLeft A D E).PosDef ∧ (hqtLimitRight D B E).PosDef := by
  rw [hqtLimitBoundary_def, Matrix.posDef_iff_dotProduct_mulVec,
    Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec,
    Matrix.isHermitian_fromBlocks_iff]
  constructor
  · rintro ⟨⟨hL_herm, _, _, hR_herm⟩, hpos⟩
    refine ⟨⟨hL_herm, fun x hx ↦ ?_⟩, ⟨hR_herm, fun y hy ↦ ?_⟩⟩
    · have hne : Sum.elim x (0 : Fin d → ℂ) ≠ 0 :=
        fun h0 ↦ hx (funext fun a ↦ congr_fun h0 (Sum.inl a))
      simpa [dotProduct, Matrix.fromBlocks_mulVec] using hpos hne
    · have hne : Sum.elim (0 : Fin d → ℂ) y ≠ 0 :=
        fun h0 ↦ hy (funext fun a ↦ congr_fun h0 (Sum.inr a))
      simpa [dotProduct, Matrix.fromBlocks_mulVec] using hpos hne
  · rintro ⟨⟨hL_herm, hL_pos⟩, ⟨hR_herm, hR_pos⟩⟩
    refine ⟨⟨hL_herm, conjTranspose_zero, conjTranspose_zero, hR_herm⟩, fun z hz ↦ ?_⟩
    let x : Fin d → ℂ := fun a ↦ z (Sum.inl a)
    let y : Fin d → ℂ := fun a ↦ z (Sum.inr a)
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hz; ext i
      rcases i with a | a
      · exact congr_fun hnot.1 a
      · exact congr_fun hnot.2 a
    have hL_psd := (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hL_herm, hL_pos⟩).posSemidef
    have hR_psd := (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hR_herm, hR_pos⟩).posSemidef
    have heq : star z ⬝ᵥ (Matrix.fromBlocks (hqtLimitLeft A D E) 0 0 (hqtLimitRight D B E) *ᵥ z) =
        star x ⬝ᵥ (hqtLimitLeft A D E *ᵥ x) + star y ⬝ᵥ (hqtLimitRight D B E *ᵥ y) := by
      rw [show z = Sum.elim x y from funext fun i ↦ by rcases i with a | a <;> rfl]
      simp [dotProduct, Matrix.fromBlocks_mulVec]
    rw [heq]
    rcases hxy with hx0 | hy0
    · exact add_pos_of_pos_of_nonneg (hL_pos hx0) (hR_psd.dotProduct_mulVec_nonneg y)
    · exact add_pos_of_nonneg_of_pos (hL_psd.dotProduct_mulVec_nonneg x) (hR_pos hy0)

/-- Lower bounds on the Rayleigh infimum of `S_∞ = diag(L, R)` reduce blockwise to `L` and `R`. -/
theorem le_rayleighMin_hqtLimitBoundary_iff {d : ℕ} [NeZero d]
    (A D B E : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    t ≤ rayleighMin (hqtLimitBoundary A D B E) ↔
      t ≤ rayleighMin (hqtLimitLeft A D E) ∧ t ≤ rayleighMin (hqtLimitRight D B E) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have : Nonempty (Fin d ⊕ Fin d) := inferInstance
  rw [hqtLimitBoundary_def, le_rayleighMin_iff, le_rayleighMin_iff, le_rayleighMin_iff]
  have hinner_split : ∀ (x y : EuclideanSpace ℂ (Fin d)),
      let z : EuclideanSpace ℂ (Fin d ⊕ Fin d) := WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)
      ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
        (inner ℂ z
          ((Matrix.fromBlocks (hqtLimitLeft A D E) 0 0 (hqtLimitRight D B E)).toEuclideanLin
            z)).re =
          (inner ℂ x ((hqtLimitLeft A D E).toEuclideanLin x)).re +
            (inner ℂ y ((hqtLimitRight D B E).toEuclideanLin y)).re := by
    intro x y z
    refine ⟨?_, ?_⟩
    · simp [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    · have hmul : Matrix.fromBlocks (hqtLimitLeft A D E) 0 0 (hqtLimitRight D B E) *ᵥ
          Sum.elim x.ofLp y.ofLp =
          Sum.elim (hqtLimitLeft A D E *ᵥ x.ofLp) (hqtLimitRight D B E *ᵥ y.ofLp) := by
        ext i; rcases i with a | a <;> simp [Matrix.fromBlocks_mulVec]
      simp only [← Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
        Matrix.ofLp_toEuclideanCLM, z, hmul, dotProduct, Fintype.sum_sum_type,
        Pi.star_apply, Sum.elim_inl, Sum.elim_inr, Complex.add_re]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have h1 := h (WithLp.toLp 2 (Sum.elim x.ofLp (0 : EuclideanSpace ℂ (Fin d)).ofLp))
      obtain ⟨hn, hi⟩ := hinner_split x 0
      rw [hn, hi] at h1
      simpa using h1
    · have h2 := h (WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℂ (Fin d)).ofLp y.ofLp))
      obtain ⟨hn, hi⟩ := hinner_split 0 y
      rw [hn, hi] at h2
      simpa using h2
  · rintro ⟨hL, hR⟩ z
    let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun a ↦ z.ofLp (Sum.inl a)
    let y : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun a ↦ z.ofLp (Sum.inr a)
    have hz_eq : z = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := by
      ext i; rcases i with a | a <;> rfl
    obtain ⟨hn, hi⟩ := hinner_split x y
    rw [hz_eq, hn, hi, mul_add]
    exact add_le_add (hL x) (hR y)

/-- A sequence of Hermitian matrices converging to a positive-definite limit matrix is eventually
positive-definite. -/
theorem posDef_of_tendsto_posDef {ι : Type*} [Finite ι]
    {S : ℕ → Matrix ι ι ℂ} {S_inf : Matrix ι ι ℂ}
    (hHerm : ∀ᶠ N in atTop, (S N).IsHermitian)
    (hLim : Tendsto S atTop (𝓝 S_inf)) (hPos : S_inf.PosDef) :
    ∀ᶠ N in atTop, (S N).PosDef := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · filter_upwards [hHerm] with N hHN
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨hHN, fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩
  · have hray_pos : 0 < rayleighMin S_inf :=
      (posDef_iff_rayleighMin_pos hPos.isHermitian).mp hPos
    have hev_ray : ∀ᶠ N in atTop, 0 < rayleighMin (S N) :=
      ((continuous_rayleighMin.tendsto S_inf).comp hLim).eventually (Ioi_mem_nhds hray_pos)
    filter_upwards [hHerm, hev_ray] with N hHN hrayN
    exact (posDef_iff_rayleighMin_pos hHN).mpr hrayN

/-- Determinant asymptotics for Hermitian quasi-Toeplitz matrices: if `A`, `D`, `B` are Hermitian,
`0 < hqtSymbolInf D E`, `hqtLimitLeft A D E ≻ 0`, and `hqtLimitRight D B E ≻ 0`, then `Q_N ≻ 0` for
all sufficiently large `N` and `(1 / N) ln det Q_N → (1 / (2π)) ∫_0^{2π} ln det F(θ) dθ`. -/
theorem prop_detQ {d : ℕ} [NeZero d] {A D B E : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian)
    (hf : 0 < hqtSymbolInf D E)
    (hL : (hqtLimitLeft A D E).PosDef) (hR : (hqtLimitRight D B E).PosDef) :
    (∀ᶠ N in atTop, (hqtMatrix A D B E N).PosDef) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (hqtMatrix A D B E N).det.re) atTop
        (𝓝 ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (hqtSymbol D E θ).det.re)) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have hS_lim := (lem_terzo_part2 hA hD hB hf).1
  have hS_inf_pd : (hqtLimitBoundary A D B E).PosDef :=
    (posDef_hqtLimitBoundary_iff A D B E).mpr ⟨hL, hR⟩
  have hS_ev_pd : ∀ᶠ N in atTop, (hqtBoundary A D B E N).PosDef :=
    posDef_of_tendsto_posDef (Eventually.of_forall fun N ↦ isHermitian_hqtBoundary hA hD hB E N)
      hS_lim hS_inf_pd
  have hT_pd : ∀ N : ℕ, 1 ≤ N → (hqtBulk D E N).PosDef := fun N hN ↦ by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin N × Fin d) := inferInstance
    exact (posDef_iff_rayleighMin_pos (isHermitian_hqtBulk hD E N)).mpr
      (lt_of_lt_of_le hf ((lem_secondo_part2 D E (hqtSymbolInf D E)).mpr le_rfl N hN))
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hS_ev_pd] with N hN hSN
    exact (lem_primo_part2 hN (hT_pd N hN) hSN).1
  · have hdet_S_lim : Tendsto (fun N : ℕ ↦ (hqtBoundary A D B E N).det.re) atTop
        (𝓝 (hqtLimitBoundary A D B E).det.re) :=
      ((Complex.continuous_re.comp continuous_id.matrix_det).tendsto _).comp hS_lim
    have hdet_S_pos : 0 < (hqtLimitBoundary A D B E).det.re :=
      (Complex.pos_iff.mp hS_inf_pd.det_pos).1
    have hS_inv_log_lim :
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (hqtBoundary A D B E N).det.re) atTop
          (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
        (hdet_S_lim.log hdet_S_pos.ne')
    have hsum_lim :
        Tendsto (fun N : ℕ ↦
          (N : ℝ)⁻¹ * Real.log (hqtBulk D E N).det.re +
            (N : ℝ)⁻¹ * Real.log (hqtBoundary A D B E N).det.re) atTop
          (𝓝 ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (hqtSymbol D E θ).det.re)) := by
      simpa using (lem_secondo_part3 hD hf).add hS_inv_log_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hS_ev_pd] with N hN hSN
    rw [(lem_primo_part2 hN (hT_pd N hN) hSN).2, mul_add]

end LemmaTerzo

end Papers.arxiv_2204_08059
