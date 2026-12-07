module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur,
"A general error analysis for randomized low-rank approximation methods",
arXiv:2206.08793 (2022-06-17 source), https://arxiv.org/abs/2206.08793v2.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_08793.Defs
public import Papers.arxiv_2206_08793.ExpectationBounds
public import Papers.arxiv_2206_08793.GaussianPreparatory
public import Papers.arxiv_2206_08793.RSVD

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Formal Counterexamples & Refutations of Source Paper Errata

Formalizes machine-checked counterexamples for the statement discrepancies identified in Diouane,
Gürol, Scotto di Perrotolo, and Vasseur (`arXiv:2206.08793v2`), documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2206_08793.erratum_lemma_5_missing_square`: refutes the unsquared Frobenius
  expectation identity printed in `\label{lem:5}` (`main.tex:524, 535`).
* `Papers.arxiv_2206_08793.erratum_prop_2_pinv_not_integrable_at_rank_eq_p`: totalization-free
  refutation of the Proposition 2 proof step (`main.tex:712, 726–731`) at the boundary
  `p = r = 3`, proving `¬ Integrable (fun G ↦ ‖G†‖₂) (stdGaussianMatrix 3 3)`.
* `Papers.arxiv_2206_08793.erratum_thm_3_boundary_rank_eq_p`: refutes `\label{thm:3}`
  (`main.tex:745–753`) at the boundary `p = rank(Cov(Z))` (`n = m = 4, p = r = 3, k = 1`),
  showing `CovZ.rank = 3` (vanishing denominator `r - p = 0`) while the expected excess error
  exceeds `1 / 4 > 1 / 50`.
* `Papers.arxiv_2206_08793.erratum_rsvd_interval_reversed` and
  `Papers.arxiv_2206_08793.erratum_rsvd_optIdx_middle_branch_empty`: show that the printed
  bracketing interval `[σ_i, σ_{i+1}]` in `\label{eq:index:l}` (`main.tex:951`) is empty under
  strict singular-value decay, including a concrete `4 × 4`, `k = 2, p = 4, q = 1` RSVD instance
  falling strictly inside the middle branch where no index satisfies the printed interval.

## Source correspondence

* `main.tex`: `\label{lem:5}` (`main.tex:524, 535`),
  `\label{prop:2}` (`main.tex:679–732`), `\label{thm:3}` (`main.tex:745–753`), and
  `\label{eq:index:l}` (`main.tex:951`).

## Formalization Notes

* Companion counterexample module for `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2206_08793

/-! ### 1. Erratum 1: Missing Square in Lemma 5 (`\label{lem:5}`, `main.tex:524, 535`) -/

section ErratumLemma5

/-- **Refutation of `\label{lem:5}` (`main.tex:524, 535`)**:
With `k = 2, p = 4`, `CovM = 1`, and `N = 2 • 1`, `lemma_5_repaired` yields
`𝔼[‖M† N‖_F²] = ‖(Nᵀ CovM⁻¹ N)^{1/2}‖_F² / (4 - 2 - 1) = (2 √2)² / 1 = 8`, whereas the printed
unsquared expression `‖(Nᵀ CovM⁻¹ N)^{1/2}‖_F / (4 - 2 - 1) = 2 √2` is strictly smaller
(`2 √2 ≠ 8`). -/
theorem erratum_lemma_5_missing_square :
    let k := 2
    let p := 4
    let CovM : Matrix (Fin k) (Fin k) ℝ := 1
    let N : Matrix (Fin k) (Fin k) ℝ := (2 : ℝ) • 1
    let μ := matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ) CovM 1
    (∫ M, frobNorm (M.pinv * N) ^ 2 ∂μ) ≠
      frobNorm (CFC.sqrt (Nᵀ * CovM⁻¹ * N)) / ((p : ℝ) - k - 1) := by
  intro k p CovM N μ
  have hrep := (lemma_5_repaired (by omega : k + 1 < p) Matrix.PosSemidef.one
    (isUnit_one : IsUnit CovM) N).2.1
  have hgram : Nᵀ * CovM⁻¹ * N = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [N, CovM]
    rw [inv_one, Matrix.mul_one, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hsqrt : CFC.sqrt (Nᵀ * CovM⁻¹ * N) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgram]
    have h2_psd : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    have h4_psd : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    have hsq : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    exact (CFC.sqrt_eq_iff _ _ h4_psd.nonneg h2_psd.nonneg).mpr hsq
  have hfrob : frobNorm (CFC.sqrt (Nᵀ * CovM⁻¹ * N)) = 2 * Real.sqrt 2 := by
    rw [hsqrt, frobNorm_smul, abs_of_pos (by norm_num), frobNorm_one, Fintype.card_fin]
    norm_num
  change ∫ M, frobNorm (M.pinv * N) ^ 2 ∂μ ≠ _
  rw [hrep, hfrob]
  have hden : ((p : ℝ) - k - 1) = 1 := by dsimp [p, k]; norm_num
  rw [hden, div_one, div_one]
  intro heq
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

end ErratumLemma5

/-! ### 2. Erratum 2: Boundary `p = rank(Cov(Z))` in Proposition 2 and Theorems 3–5 -/

section ErratumBoundaryRankEqP

private lemma not_integrable_inv_abs_gaussianReal :
    ¬ Integrable (fun x : ℝ ↦ |x|⁻¹) (gaussianReal 0 1) := by
  intro hint
  have hm_inv_abs : Measurable (fun x : ℝ ↦ |x|⁻¹) := continuous_abs.measurable.inv
  have hfin : ∫⁻ x : ℝ, ENNReal.ofReal |x|⁻¹ ∂(gaussianReal 0 1) < ⊤ := by
    have h := hint.2
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ inv_nonneg.mpr (abs_nonneg _))] at h
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      hm_inv_abs.ennreal_ofReal] at hfin
  set c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
  have hc₀_pos : 0 < c₀ := by positivity
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)
  have hI_meas : ∀ k, MeasurableSet (I k) := fun _ ↦ measurableSet_Ioc
  have hI_sub : ∀ k, I k ⊆ Set.Ioc 0 1 := fun k x hx ↦
    ⟨lt_trans (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1)) hx.1,
      hx.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (by omega)).symm
    exact (Set.Ioc_disjoint_Ioc_of_le
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))).symm
  have hstep : ∀ k : ℕ, ENNReal.ofReal (c₀ / 2) ≤
      ∫⁻ x in I k, gaussianPDF 0 1 x * ENNReal.ofReal |x|⁻¹ := by
    intro k
    have hpt : ∀ x ∈ I k, ENNReal.ofReal (c₀ * 2 ^ k) ≤
        gaussianPDF 0 1 x * ENNReal.ofReal |x|⁻¹ := by
      intro x hx
      obtain ⟨hx_pos, _⟩ := hI_sub k hx
      have hx_le : x ≤ (1 / 2 : ℝ) ^ k := hx.2
      have hpdf : c₀ ≤ gaussianPDFReal 0 1 x := by
        rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : x ^ 2 ≤ 1 := by nlinarith
        linarith
      have hinv : (2 : ℝ) ^ k ≤ |x|⁻¹ := by
        rw [abs_of_pos hx_pos]
        have h1 : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
        rw [h1] at hx_le
        exact (le_inv_comm₀ (by positivity : (0 : ℝ) < 2 ^ k) hx_pos).mpr hx_le
      rw [ENNReal.ofReal_mul hc₀_pos.le, gaussianPDF_def]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpdf) (ENNReal.ofReal_le_ofReal hinv)
    have hvol : volume (I k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
      rw [Real.volume_Ioc]
      congr 1; ring
    have halg : c₀ / 2 = (c₀ * 2 ^ k) * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ, one_div, inv_pow]
      field_simp
    calc ENNReal.ofReal (c₀ / 2)
        = ENNReal.ofReal (c₀ * 2 ^ k) * volume (I k) := by
            rw [hvol, ← ENNReal.ofReal_mul (by positivity), halg]
      _ = ∫⁻ _x in I k, ENNReal.ofReal (c₀ * 2 ^ k) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in I k, gaussianPDF 0 1 x * ENNReal.ofReal |x|⁻¹ :=
            setLIntegral_mono' (hI_meas k) hpt
  let L := ∫⁻ x : ℝ, gaussianPDF 0 1 x * ENNReal.ofReal |x|⁻¹
  obtain ⟨N, hN⟩ := exists_nat_gt (L.toReal / (c₀ / 2))
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal (c₀ / 2) ≤ L := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (c₀ / 2)
        = ∑ _k ∈ Finset.range N, ENNReal.ofReal (c₀ / 2) := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ x in I k, gaussianPDF 0 1 x * ENNReal.ofReal |x|⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ∫⁻ x in ⋃ k ∈ Finset.range N, I k, gaussianPDF 0 1 x * ENNReal.ofReal |x|⁻¹ :=
            (lintegral_biUnion_finset (hI_disj.set_pairwise _)
              (fun k _ ↦ hI_meas k) _).symm
      _ ≤ L := setLIntegral_le_lintegral _ _
  have hsum_real : (N : ℝ) * (c₀ / 2) ≤ L.toReal := by
    have h1 := ENNReal.toReal_mono hfin.ne hsum
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at h1
  have := (div_lt_iff₀ (by positivity : 0 < c₀ / 2)).mp hN
  linarith

private def joinRows12 (G₁ : Matrix (Fin 1) (Fin 3) ℝ) (G₂ : Matrix (Fin 2) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 < 1 then G₁ ⟨i.1, h⟩ j else G₂ ⟨i.1 - 1, by omega⟩ j

private lemma continuous_joinRows12 :
    Continuous (fun p : Matrix (Fin 1) (Fin 3) ℝ × Matrix (Fin 2) (Fin 3) ℝ ↦
      joinRows12 p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  dsimp only [joinRows12, Matrix.of_apply]
  split_ifs with h
  · exact continuous_fst.matrix_elem (⟨i.1, h⟩ : Fin 1) j
  · exact continuous_snd.matrix_elem (⟨i.1 - 1, by omega⟩ : Fin 2) j

/-- **Totalization-free refutation of the Proposition 2 proof step at `p = r`
(`main.tex:712, 726–731`)**:
At the stated boundary `p = r = 3` (`2 < p ≤ r`) with `CovZ = I_3`, the centered Gaussian sketch
`W ~ N(0, I_3 ⊗ I_3)` satisfies `¬ Integrable (fun W ↦ ‖W†‖₂) (stdGaussianMatrix 3 3)` (so the
intermediate expectation `𝔼[‖W†‖₂] = 𝔼[‖(Y_rᵀ)†‖₂]` invoked in the proof of `\label{prop:2}` is
infinite, independent of any division-by-zero convention). -/
theorem erratum_prop_2_pinv_not_integrable_at_rank_eq_p :
    ¬ Integrable (fun G : Matrix (Fin 3) (Fin 3) ℝ ↦ Matrix.spectralNorm G.pinv)
      (stdGaussianMatrix 3 3) := by
  intro hint
  have hm_inv_abs : Measurable (fun x : ℝ ↦ |x|⁻¹) := continuous_abs.measurable.inv
  let split : Matrix (Fin 3) (Fin 3) ℝ →
      Matrix (Fin 1) (Fin 3) ℝ × Matrix (Fin 2) (Fin 3) ℝ :=
    fun G ↦ (G.submatrix (Fin.castAdd 2) id, G.submatrix (Fin.natAdd 1) id)
  have hmp : MeasurePreserving split (stdGaussianMatrix 3 3)
      ((stdGaussianMatrix 1 3).prod (stdGaussianMatrix 2 3)) :=
    measurePreserving_splitRows_stdGaussianMatrix 1 2 3
  have hmp_swap : MeasurePreserving (Prod.swap ∘ split) (stdGaussianMatrix 3 3)
      ((stdGaussianMatrix 2 3).prod (stdGaussianMatrix 1 3)) :=
    Measure.measurePreserving_swap.comp hmp
  have hleft_inv : ∀ G : Matrix (Fin 3) (Fin 3) ℝ,
      joinRows12 (split G).1 (split G).2 = G := by
    intro G; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hm_join : Measurable (fun q : Matrix (Fin 2) (Fin 3) ℝ × Matrix (Fin 1) (Fin 3) ℝ ↦
      joinRows12 q.2 q.1) :=
    continuous_joinRows12.measurable.comp measurable_swap
  have hm_norm : Measurable (fun G : Matrix (Fin 3) (Fin 3) ℝ ↦ Matrix.spectralNorm G.pinv) :=
    continuous_spectralNorm.measurable.comp Matrix.measurable_pinv
  have hint_swap : Integrable
      (fun q : Matrix (Fin 2) (Fin 3) ℝ × Matrix (Fin 1) (Fin 3) ℝ ↦
        Matrix.spectralNorm (joinRows12 q.2 q.1).pinv)
      ((stdGaussianMatrix 2 3).prod (stdGaussianMatrix 1 3)) := by
    rw [← hmp_swap.map_eq]
    exact (integrable_map_measure (hm_norm.comp hm_join).aestronglyMeasurable
      hmp_swap.measurable.aemeasurable).mpr
      (by simpa [Function.comp_def, hleft_inv] using hint)
  have hae_int : ∀ᵐ G₂ ∂(stdGaussianMatrix 2 3),
      Integrable (fun G₁ ↦ Matrix.spectralNorm (joinRows12 G₁ G₂).pinv)
        (stdGaussianMatrix 1 3) := hint_swap.prod_right_ae
  have hae_unit_3 : ∀ᵐ G ∂(stdGaussianMatrix 3 3), IsUnit G := by
    have hrk := ae_rank_matrixNormalMeasure_of_posSemidef (0 : Matrix (Fin 3) (Fin 3) ℝ)
      Matrix.PosSemidef.one (by simp [Matrix.rank_one] : 3 ≤ (1 : Matrix (Fin 3) (Fin 3) ℝ).rank)
    rw [← stdGaussianMatrix_def] at hrk
    refine hrk.mono fun G hG ↦ ?_
    have hcard : G.rank = Fintype.card (Fin 3) := by simpa using hG
    have hu : IsUnit (Gᴴ * G) := (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card G).mpr hcard
    exact isUnit_of_mul_isUnit_right hu
  have hm_det : Measurable (Matrix.det : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :=
    Continuous.measurable (Continuous.matrix_det continuous_id)
  have hm_unit : MeasurableSet
      { q : Matrix (Fin 2) (Fin 3) ℝ × Matrix (Fin 1) (Fin 3) ℝ |
        IsUnit (joinRows12 q.2 q.1) } := by
    have hset : { q : Matrix (Fin 2) (Fin 3) ℝ × Matrix (Fin 1) (Fin 3) ℝ |
        IsUnit (joinRows12 q.2 q.1) } =
        (fun q ↦ (joinRows12 q.2 q.1).det) ⁻¹' {0}ᶜ := by
      ext q
      simp [Matrix.isUnit_iff_isUnit_det]
    rw [hset]
    exact (hm_det.comp hm_join) (measurableSet_singleton 0).compl
  have hae_unit_prod : ∀ᵐ q ∂((stdGaussianMatrix 2 3).prod (stdGaussianMatrix 1 3)),
      IsUnit (joinRows12 q.2 q.1) := by
    rw [ae_iff, ← hmp_swap.map_eq]
    change (Measure.map (Prod.swap ∘ split) (stdGaussianMatrix 3 3))
      { q | IsUnit (joinRows12 q.2 q.1) }ᶜ = 0
    rw [Measure.map_apply hmp_swap.measurable hm_unit.compl]
    have hsub : (Prod.swap ∘ split) ⁻¹'
        { q | IsUnit (joinRows12 q.2 q.1) }ᶜ = { G | ¬ IsUnit G } := by
      ext G; simp [Function.comp_def, hleft_inv]
    rw [hsub]
    exact ae_iff.mp hae_unit_3
  have hae_unit_ae : ∀ᵐ G₂ ∂(stdGaussianMatrix 2 3),
      ∀ᵐ G₁ ∂(stdGaussianMatrix 1 3), IsUnit (joinRows12 G₁ G₂) :=
    (Measure.ae_prod_iff_ae_ae hm_unit).mp hae_unit_prod
  obtain ⟨G₂, hint_G₁, hunit_G₁⟩ := (hae_int.and hae_unit_ae).exists
  obtain ⟨G₁₀, hunit₀⟩ := hunit_G₁.exists
  let c : Fin 3 → ℝ :=
    ![G₂ 0 1 * G₂ 1 2 - G₂ 0 2 * G₂ 1 1,
      G₂ 0 2 * G₂ 1 0 - G₂ 0 0 * G₂ 1 2,
      G₂ 0 0 * G₂ 1 1 - G₂ 0 1 * G₂ 1 0]
  have hdet_eq : ∀ G₁ : Matrix (Fin 1) (Fin 3) ℝ,
      (joinRows12 G₁ G₂).det = ∑ j : Fin 3, G₁ 0 j * c j := by
    intro G₁
    have h0 : joinRows12 G₁ G₂ 0 = G₁ 0 := by ext j; rfl
    have h1 : joinRows12 G₁ G₂ 1 = G₂ 0 := by ext j; rfl
    have h2 : joinRows12 G₁ G₂ 2 = G₂ 1 := by ext j; rfl
    simp only [Matrix.det_fin_three, h0, h1, h2, c, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hc_norm_pos : 0 < Real.sqrt (∑ j : Fin 3, c j ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle
    push Not at hle
    have hc0 : ∀ j : Fin 3, c j = 0 := fun j ↦ by
      have hj : c j ^ 2 ≤ ∑ k : Fin 3, c k ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_nonneg (c j)]
    have hdet0 : (joinRows12 G₁₀ G₂).det = 0 := by
      rw [hdet_eq]; simp [hc0]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit₀ |>.ne_zero hdet0
  set s := Real.sqrt (∑ j : Fin 3, c j ^ 2)
  let R : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun j _ ↦ c j / s
  have hcs_sum : ∑ j : Fin 3, (c j / s) ^ 2 = 1 := by
    simp_rw [div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      div_self (ne_of_gt (Real.sqrt_pos.mp hc_norm_pos))]
  have hR_orth : Rᵀ * R = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, ← sq]
    exact hcs_sum
  have hmp_X : MeasurePreserving (fun G₁ : Matrix (Fin 1) (Fin 3) ℝ ↦ (G₁ * R) 0 0)
      (stdGaussianMatrix 1 3) (gaussianReal 0 1) := by
    have h1 := measurePreserving_mul_right_stdGaussianMatrix hR_orth (m := 1)
    have h2 := measurePreserving_entry_stdGaussianMatrix 1 1
    have h3 := MeasureTheory.measurePreserving_eval
      (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)
    simpa [Function.comp_def] using h3.comp (h2.comp h1)
  have hae_le : ∀ᵐ G₁ ∂(stdGaussianMatrix 1 3),
      |(G₁ * R) 0 0|⁻¹ ≤ Matrix.spectralNorm (joinRows12 G₁ G₂).pinv := by
    refine hunit_G₁.mono fun G₁ hunit ↦ ?_
    set M := joinRows12 G₁ G₂
    have hdet_ne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero
    have hXR : (G₁ * R) 0 0 = M.det / s := by
      simp only [R, Matrix.mul_apply, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div]
      rw [← hdet_eq G₁]
    have hXR_pos : 0 < |(G₁ * R) 0 0| := by
      rw [hXR, abs_div, abs_of_pos hc_norm_pos]
      exact div_pos (abs_pos.mpr hdet_ne) hc_norm_pos
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j ↦ c j / s)
    have hu_norm : ‖u‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [u, Real.norm_eq_abs, sq_abs]
      rw [hcs_sum, Real.sqrt_one]
    have hM0 : ∀ j, M 0 j = G₁ 0 j := fun _ ↦ rfl
    have hM1 : ∀ j, M ⟨1, by decide⟩ j = G₂ 0 j := fun _ ↦ rfl
    have hM2 : ∀ j, M ⟨2, by decide⟩ j = G₂ 1 j := fun _ ↦ rfl
    have hMu : ∀ i : Fin 3, (M.toEuclideanLin u).ofLp i =
        if i = 0 then (G₁ * R) 0 0 else 0 := by
      intro i
      change (M *ᵥ (fun j ↦ c j / s)) i = _
      fin_cases i
      · simp [hM0, R, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
      · simp only [show ((⟨1, by decide⟩ : Fin 3) = 0) = False by decide, ite_false,
          hM1, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      · simp only [show ((⟨2, by decide⟩ : Fin 3) = 0) = False by decide, ite_false,
          hM2, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
    have hMu_norm : ‖M.toEuclideanLin u‖ = |(G₁ * R) 0 0| := by
      rw [EuclideanSpace.norm_eq]
      simp only [hMu, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        Real.norm_eq_abs, zero_pow two_ne_zero, add_zero, sq_abs, Real.sqrt_sq_eq_abs]
    have hpinv_mul : M.pinv * M = 1 := by
      rw [hunit.pinv_eq_inv, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hunit)]
    have hpinv_u : M.pinv.toEuclideanLin (M.toEuclideanLin u) = u := by
      ext i
      change (M.pinv *ᵥ (M *ᵥ u.ofLp)) i = u.ofLp i
      rw [Matrix.mulVec_mulVec, hpinv_mul, Matrix.one_mulVec]
    have h1_le : 1 ≤ |(G₁ * R) 0 0| * Matrix.spectralNorm M.pinv := by
      calc (1 : ℝ) = ‖u‖ := hu_norm.symm
        _ = ‖M.pinv.toEuclideanLin (M.toEuclideanLin u)‖ := by rw [hpinv_u]
        _ ≤ Matrix.spectralNorm M.pinv * ‖M.toEuclideanLin u‖ :=
              Matrix.norm_toEuclideanLin_le_spectralNorm M.pinv _
        _ = |(G₁ * R) 0 0| * Matrix.spectralNorm M.pinv := by rw [hMu_norm, mul_comm]
    exact (inv_le_iff_one_le_mul₀' hXR_pos).mpr h1_le
  have hm_X : Measurable (fun G₁ : Matrix (Fin 1) (Fin 3) ℝ ↦ |(G₁ * R) 0 0|⁻¹) :=
    hm_inv_abs.comp hmp_X.measurable
  have hint_X : Integrable (fun G₁ : Matrix (Fin 1) (Fin 3) ℝ ↦ |(G₁ * R) 0 0|⁻¹)
      (stdGaussianMatrix 1 3) :=
    hint_G₁.mono' hm_X.aestronglyMeasurable
      (hae_le.mono fun G₁ h ↦ by rwa [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))])
  have hint_gauss : Integrable (fun x : ℝ ↦ |x|⁻¹) (gaussianReal 0 1) := by
    rw [← hmp_X.map_eq]
    exact (integrable_map_measure hm_inv_abs.aestronglyMeasurable
      hmp_X.measurable.aemeasurable).mpr hint_X
  exact not_integrable_inv_abs_gaussianReal hint_gauss

private def errS : Fin 4 → ℝ := ![1, 1 / 100, 1 / 100, 0]
private def errD : FullSVD 4 4 := ⟨1, errS, 1⟩
private def errA : Matrix (Fin 4) (Fin 4) ℝ := errD.eval
private def errCovDiag : Fin 4 → ℝ := ![1, 1 / 10000, 1 / 10000, 0]
private def errCovZ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal errCovDiag
private def errSqrtDiag : Fin 4 → ℝ := ![1, 1 / 100, 1 / 100, 0]
private def errSqrtCovZ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal errSqrtDiag
private def errZhat : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 3 ∧ j = 0 then 100
    else if i = 1 ∧ j = 1 then 100
    else if i = 2 ∧ j = 2 then 100
    else 0

private lemma err_row_perturbation_bound {g0 g1 g2 v0 va vb : ℝ}
    (hg0 : |g0| < 5) (hg1 : |g1| < 5) (hg2 : |g2| < 5)
    (hv0 : |v0| ≤ 19 / 2000) (hva : 1 / 100 < |va|) (hvb : |vb| ≤ |va|) :
    (17 : ℝ) / 20 ≤
      |(1 / 100) * g0 * v0 + ((100 + (1 / 100) * g1) * va + (1 / 100) * g2 * vb)| := by
  have htri : |100 * va| ≤
      |(1 / 100) * g0 * v0 + ((100 + (1 / 100) * g1) * va + (1 / 100) * g2 * vb)| +
      |(1 / 100) * g0 * v0 + (1 / 100) * g1 * va + (1 / 100) * g2 * vb| := by
    have hid : 100 * va =
        ((1 / 100) * g0 * v0 + ((100 + (1 / 100) * g1) * va + (1 / 100) * g2 * vb)) -
        ((1 / 100) * g0 * v0 + (1 / 100) * g1 * va + (1 / 100) * g2 * vb) := by ring
    conv_lhs => rw [hid]
    exact abs_sub _ _
  have hrem : |(1 / 100) * g0 * v0 + (1 / 100) * g1 * va + (1 / 100) * g2 * vb| ≤
      (1 / 100) * 5 * (19 / 2000) + (1 / 100) * 5 * |va| + (1 / 100) * 5 * |vb| := by
    calc _ ≤ |(1 / 100) * g0 * v0 + (1 / 100) * g1 * va| +
          |(1 / 100) * g2 * vb| := abs_add_le _ _
      _ ≤ |(1 / 100) * g0 * v0| + |(1 / 100) * g1 * va| +
          |(1 / 100) * g2 * vb| := add_le_add (abs_add_le _ _) le_rfl
      _ = (1 / 100) * |g0| * |v0| + (1 / 100) * |g1| * |va| +
          (1 / 100) * |g2| * |vb| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      _ ≤ _ := by gcongr
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at htri
  linarith

private lemma err_lower_bound_of_frob_lt {G : Matrix (Fin 4) (Fin 3) ℝ}
    (hG : frobNorm G ^ 2 < 24) :
    let Z := errZhat + errSqrtCovZ * G
    (17 : ℝ) / 20 ≤ Matrix.spectralNorm (Z.complRangeProjector *
      (Matrix.of fun (i : Fin 4) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0)) := by
  intro Z
  have hG_entry : ∀ i j, |G i j| < 5 := by
    intro i j
    have hsq : G i j ^ 2 ≤ frobNorm G ^ 2 := by
      rw [frobNorm_sq_eq_sum_sq]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    have habs : |G i j| ^ 2 < 5 ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (G i j)]
  set e0 : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  set v : Fin 3 → ℝ := fun j ↦ (Z.pinv * e0) j 0
  have hproj_eq : ∀ i : Fin 4, (Z.complRangeProjector * e0) i 0 =
      e0 i 0 - ∑ j : Fin 3, Z i j * v j := by
    intro i
    rw [Matrix.complRangeProjector_eq_one_sub, Matrix.rangeProjector_def, Matrix.sub_mul,
      Matrix.one_mul, Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
  have hentry_le_norm : ∀ i : Fin 4, |(Z.complRangeProjector * e0) i 0| ≤
      Matrix.spectralNorm (Z.complRangeProjector * e0) := by
    intro i
    let u0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hu0 : ‖u0‖ = 1 := by simp [u0]
    have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm (Z.complRangeProjector * e0) u0
    rw [hu0, mul_one] at hnorm
    have happ : ((Z.complRangeProjector * e0).toEuclideanLin u0).ofLp i =
        (Z.complRangeProjector * e0) i 0 := by
      change ((Z.complRangeProjector * e0) *ᵥ u0.ofLp) i = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
      · simp [u0]
      · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hge := PiLp.norm_apply_le ((Z.complRangeProjector * e0).toEuclideanLin u0) i
    change |((Z.complRangeProjector * e0).toEuclideanLin u0).ofLp i| ≤ _ at hge
    rw [happ] at hge
    exact hge.trans hnorm
  have hZ3 : ∀ j : Fin 3, Z 3 j = if j = 0 then 100 else 0 := fun j ↦ by
    fin_cases j <;>
      simp [Z, errZhat, errSqrtCovZ, errSqrtDiag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hZ0 : ∀ j : Fin 3, Z 0 j = G 0 j := fun j ↦ by
    fin_cases j <;>
      simp [Z, errZhat, errSqrtCovZ, errSqrtDiag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hZ1 : ∀ j : Fin 3, Z 1 j = (if j = 1 then 100 else 0) + (1 / 100) * G 1 j := fun j ↦ by
    fin_cases j <;>
      simp [Z, errZhat, errSqrtCovZ, errSqrtDiag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hZ2 : ∀ j : Fin 3, Z 2 j = (if j = 2 then 100 else 0) + (1 / 100) * G 2 j := fun j ↦ by
    fin_cases j <;>
      simp [Z, errZhat, errSqrtCovZ, errSqrtDiag, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hv0 : 19 / 2000 < |v 0|
  · refine le_trans ?_ (hentry_le_norm 3)
    rw [hproj_eq 3]
    simp only [e0, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, hZ3,
      show (3 : Fin 4) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_mul, add_zero, zero_sub, abs_neg]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    linarith
  · push Not at hv0
    by_cases hv1 : 1 / 100 < max |v 1| |v 2|
    · by_cases hv12 : |v 2| ≤ |v 1|
      · have hv1_gt : 1 / 100 < |v 1| := by rwa [max_eq_left hv12] at hv1
        refine le_trans ?_ (hentry_le_norm 1)
        rw [hproj_eq 1]
        simp only [e0, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_sub, abs_neg,
          Fin.sum_univ_three, hZ1, show (0 : Fin 3) ≠ 1 by decide,
          show (2 : Fin 3) ≠ 1 by decide, zero_add]
        rw [add_assoc]
        exact err_row_perturbation_bound (hG_entry 1 0) (hG_entry 1 1) (hG_entry 1 2)
          hv0 hv1_gt hv12
      · push Not at hv12
        have hv2_gt : 1 / 100 < |v 2| := by rwa [max_eq_right hv12.le] at hv1
        refine le_trans ?_ (hentry_le_norm 2)
        rw [hproj_eq 2]
        simp only [e0, Matrix.of_apply, Fin.isValue, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte,
          zero_sub, abs_neg, Fin.sum_univ_three, hZ2, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide, zero_add]
        rw [add_assoc]
        have h2 := err_row_perturbation_bound (hG_entry 2 0) (hG_entry 2 2) (hG_entry 2 1)
          hv0 hv2_gt hv12.le
        simpa only [add_comm ((1 / 100) * G 2 1 * v 1)] using h2
    · push Not at hv1
      have hv1_le : |v 1| ≤ 1 / 100 := (le_max_left _ _).trans hv1
      have hv2_le : |v 2| ≤ 1 / 100 := (le_max_right _ _).trans hv1
      refine le_trans ?_ (hentry_le_norm 0)
      rw [hproj_eq 0]
      simp only [e0, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.sum_univ_three, hZ0]
      have hg00 := hG_entry 0 0
      have hg01 := hG_entry 0 1
      have hg02 := hG_entry 0 2
      have hsum_le : |G 0 0 * v 0 + (G 0 1 * v 1 + G 0 2 * v 2)| ≤
          5 * (19 / 2000) + 5 * (1 / 100) + 5 * (1 / 100) := by
        calc _ ≤ |G 0 0 * v 0| + |G 0 1 * v 1 + G 0 2 * v 2| := abs_add_le _ _
          _ ≤ |G 0 0 * v 0| + (|G 0 1 * v 1| + |G 0 2 * v 2|) :=
              add_le_add le_rfl (abs_add_le _ _)
          _ = |G 0 0| * |v 0| + |G 0 1| * |v 1| + |G 0 2| * |v 2| := by
              simp only [abs_mul]; ring
          _ ≤ _ := by gcongr
      have htri0 : (1 : ℝ) ≤ |1 - (G 0 0 * v 0 + (G 0 1 * v 1 + G 0 2 * v 2))| +
          |G 0 0 * v 0 + (G 0 1 * v 1 + G 0 2 * v 2)| := by
        simpa using abs_sub_le (1 : ℝ) (G 0 0 * v 0 + (G 0 1 * v 1 + G 0 2 * v 2)) 0
      rw [add_assoc]
      linarith

/-- **Refutation of `\label{thm:3}` (`main.tex:745–753`) at the boundary `p = rank(Cov(Z))`**:
There exist `4 × 4` matrices `A` and `CovZ`, a full SVD `D` of `A`, and a nonzero mean
`Zhat : Matrix (Fin 4) (Fin 3) ℝ` satisfying all stated hypotheses of Theorem 3 with
`2 < p = 3 ≤ min(rank(A), rank(Cov(Z)))` (`A.rank = 3`, `CovZ.rank = 3`, `CovZ.PosSemidef`,
`Cov_1` invertible, `k = 1`, `k + 1 < p`) such that `CovZ.rank - p = 0` vanishes while the
expected Frobenius excess error exceeds `1 / 4 > 1 / 50 > min(√a_1, ...)`. -/
theorem erratum_thm_3_boundary_rank_eq_p :
    ∃ (A CovZ : Matrix (Fin 4) (Fin 4) ℝ) (D : FullSVD 4 4) (Zhat : Matrix (Fin 4) (Fin 3) ℝ),
      D.IsFullSVD A ∧ A.rank = 3 ∧ CovZ.PosSemidef ∧ CovZ.rank = 3 ∧ Zhat ≠ 0 ∧
      IsUnit (projCovTop D 1 (by decide) CovZ) ∧
      let μ := matrixNormalMeasure Zhat CovZ 1
      let Sig_1 := svdSigmaTop D 1 (by decide)
      let A_perp := svdResidual D 1 (by decide) (by decide)
      let a_1 := cTotF D (by decide) 3 CovZ Sig_1
      let b_1 := cTotF D (by decide) 3 CovZ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      min (Real.sqrt a_1) (Real.sqrt 1 * phi (Real.sqrt b_1 / Real.sqrt 1) *
        Matrix.spectralNorm Sig_1) < 1 / 50 ∧
      (1 / 4 : ℝ) ≤ ∫ Z, (frobNorm (Z.complRangeProjector * A) -
        frobNorm (Z.complRangeProjector * A_perp)) ∂μ := by
  have hD : errD.IsFullSVD errA := by
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, rfl⟩
    · intro i; fin_cases i <;> dsimp [errD, errS] <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | (dsimp [errD, errS]; norm_num)
  have hrkA : errA.rank = 3 := by
    have hdiagA : errA = Matrix.diagonal errS := by
      ext i j
      simp [errA, errD, FullSVD.eval_def, FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply,
        Fin.ext_iff]
    rw [hdiagA, Matrix.rank_diagonal, Fintype.card_subtype]
    have hcard : (Finset.univ.filter fun i : Fin 4 ↦ errS i ≠ 0) = {0, 1, 2} := by
      ext i; fin_cases i <;> simp [errS]
    rw [hcard]; decide
  have hCov : errCovZ.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> dsimp [errCovDiag] <;> norm_num
  have hrk : errCovZ.rank = 3 := by
    rw [errCovZ, Matrix.rank_diagonal, Fintype.card_subtype]
    have hcard : (Finset.univ.filter fun i : Fin 4 ↦ errCovDiag i ≠ 0) = {0, 1, 2} := by
      ext i; fin_cases i <;> simp [errCovDiag]
    rw [hcard]; decide
  have hZhat_ne : errZhat ≠ 0 := by
    intro h0
    have := congrArg (fun M : Matrix (Fin 4) (Fin 3) ℝ ↦ M 3 0) h0
    simp [errZhat] at this
  have htop : projCovTop errD 1 (by decide) errCovZ = Matrix.of ![![(1 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [projCovTop_def, svdLeftTop_def, errD, errCovZ, errCovDiag, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.sum_univ_four, Fin.isValue]
    norm_num
  have hunit : IsUnit (projCovTop errD 1 (by decide) errCovZ) := by
    rw [htop, Matrix.isUnit_iff_isUnit_det]
    norm_num
  refine ⟨errA, errCovZ, errD, errZhat, hD, hrkA, hCov, hrk, hZhat_ne, hunit, ?_⟩
  dsimp only
  set μ := matrixNormalMeasure errZhat errCovZ 1
  set Sig_1 := svdSigmaTop errD 1 (by decide)
  set A_perp := svdResidual errD 1 (by decide) (by decide)
  set a_1 := cTotF errD (by decide) 3 errCovZ Sig_1
  set b_1 := cTotF errD (by decide) 3 errCovZ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hcross : projCovCross errD 1 (by decide) errCovZ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [projCovCross_def, svdLeftBot_def, svdLeftTop_def, errD, errCovZ, errCovDiag,
        Matrix.mul_apply, Fin.sum_univ_four]
  have hcond : condCov errD 1 (by decide) errCovZ =
      Matrix.diagonal ![1 / 10000, 1 / 10000, 0] := by
    rw [condCov_def, hcross, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [projCovBot_def, svdLeftBot_def, errD, errCovZ, errCovDiag,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Fin.ext_iff,
        Fin.sum_univ_four]
  have ha1 : a_1 = 1 / 5000 := by
    have hinv_top : (projCovTop errD 1 (by decide) errCovZ)⁻¹ = Matrix.of ![![(1 : ℝ)]] := by
      rw [htop]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    have hsig1 : Sig_1 = Matrix.of ![![(1 : ℝ)]] := by
      ext i j; fin_cases i; fin_cases j; simp [Sig_1, svdSigmaTop_def, errD, errS]
    have hcond_psd : (condCov errD 1 (by decide) errCovZ).PosSemidef := by
      rw [hcond]
      exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hcond_symm : (CFC.sqrt (condCov errD 1 (by decide) errCovZ))ᵀ =
        CFC.sqrt (condCov errD 1 (by decide) errCovZ) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have hcond_frob : frobNorm (CFC.sqrt (condCov errD 1 (by decide) errCovZ)) ^ 2 =
        1 / 5000 := by
      rw [frobNorm_sq_eq_trace_mul_transpose, hcond_symm,
        CFC.sqrt_mul_sqrt_self _ hcond_psd.nonneg, hcond, Matrix.trace_diagonal,
        Fin.sum_univ_three]
      norm_num
    have hgram_one : Sig_1ᵀ * (projCovTop errD 1 (by decide) errCovZ)⁻¹ * Sig_1 = 1 := by
      rw [hsig1, hinv_top]
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    have hgram_frob : frobNorm (CFC.sqrt (Sig_1ᵀ * (projCovTop errD 1 (by decide) errCovZ)⁻¹ *
        Sig_1)) ^ 2 = 1 := by
      rw [hgram_one, CFC.sqrt_one, frobNorm_one, Fintype.card_fin]
      norm_num
    dsimp [a_1]
    rw [cTotF_def, cDepF_def, hcross, Matrix.zero_mul, Matrix.zero_mul, frobNorm_zero,
      zero_pow two_ne_zero, zero_add, cF_def, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (3 : ℕ) - (1 : ℕ) - 1), hcond_frob, hgram_frob]
    norm_num
  have hrhs_lt : min (Real.sqrt a_1) (Real.sqrt 1 * phi (Real.sqrt b_1 / Real.sqrt 1) *
      Matrix.spectralNorm Sig_1) < 1 / 50 := by
    refine (min_le_left _ _).trans_lt ?_
    rw [ha1]
    have hsq : Real.sqrt (1 / 5000) ^ 2 < (1 / 50 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 / 5000)]
  refine ⟨hrhs_lt, ?_⟩
  have hmap_Z : (stdGaussianMatrix 4 3).map (fun G ↦ errZhat + errSqrtCovZ * G) = μ := by
    have hfn : (fun G : Matrix (Fin 4) (Fin 3) ℝ ↦ errZhat + errSqrtCovZ * G) =
        fun G ↦ errSqrtCovZ * G * (1 : Matrix (Fin 3) (Fin 3) ℝ) + errZhat := by
      funext G; simp [add_comm]
    have hsymm_s : errSqrtCovZᵀ = errSqrtCovZ := by
      rw [errSqrtCovZ, Matrix.diagonal_transpose]
    have hsq_s : errSqrtCovZ * errSqrtCovZ = errCovZ := by
      rw [errSqrtCovZ, errCovZ, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> dsimp [errSqrtDiag, errCovDiag] <;> norm_num
    rw [stdGaussianMatrix_def, hfn,
      map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one
        errSqrtCovZ 1 errZhat]
    simp [μ, hsymm_s, hsq_s]
  have hAp_frob : frobNorm A_perp ≤ 1 / 50 := by
    set Dbot : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 100, 1 / 100, 0]
    have hSbot : svdSigmaBot errD 1 (by decide) (by decide) = Dbot := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dbot, errD, errS, Fin.ext_iff]
    have hV_orth : (svdRightBot errD 1 (by decide))ᵀ * svdRightBot errD 1 (by decide) = 1 :=
      Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdRightBot hD (by decide))
    have hU_orth : (svdLeftBot errD 1 (by decide))ᵀ * svdLeftBot errD 1 (by decide) = 1 :=
      Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdLeftBot hD (by decide))
    have hsq : frobNorm A_perp ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by
      rw [frobNorm_sq_eq_trace_mul_transpose]
      dsimp only [A_perp]
      rw [svdResidual_def, hSbot, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      have hDbot_t : Dbotᵀ = Dbot := Matrix.diagonal_transpose _
      rw [hDbot_t]
      have hmid : svdLeftBot errD 1 (by decide) * Dbot *
          (svdRightBot errD 1 (by decide))ᵀ *
          (svdRightBot errD 1 (by decide) * (Dbot * (svdLeftBot errD 1 (by decide))ᵀ)) =
          svdLeftBot errD 1 (by decide) * (Dbot * Dbot) * (svdLeftBot errD 1 (by decide))ᵀ := by
        calc _ = svdLeftBot errD 1 (by decide) * Dbot *
              ((svdRightBot errD 1 (by decide))ᵀ * svdRightBot errD 1 (by decide)) *
              Dbot * (svdLeftBot errD 1 (by decide))ᵀ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hV_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmid, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul]
      dsimp only [Dbot]
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
      norm_num
    nlinarith [frobNorm_nonneg A_perp]
  let f : Matrix (Fin 4) (Fin 3) ℝ → ℝ := fun Z ↦
    frobNorm (Z.complRangeProjector * errA) - frobNorm (Z.complRangeProjector * A_perp)
  have hf_meas : Measurable f := by
    have hm1 : Measurable fun Z : Matrix (Fin 4) (Fin 3) ℝ ↦
        frobNorm (Z.complRangeProjector * errA) := by
      simpa only [sub_zero] using
        measurable_complRangeProjector_mul_frob (0 : Matrix (Fin 4) (Fin 3) ℝ) errA
    have hm2 : Measurable fun Z : Matrix (Fin 4) (Fin 3) ℝ ↦
        frobNorm (Z.complRangeProjector * A_perp) := by
      simpa only [sub_zero] using
        measurable_complRangeProjector_mul_frob (0 : Matrix (Fin 4) (Fin 3) ℝ) A_perp
    exact hm1.sub hm2
  have hf_ge_all : ∀ Z : Matrix (Fin 4) (Fin 3) ℝ, -(1 / 50 : ℝ) ≤ f Z := by
    intro Z
    dsimp [f]
    have h1 : 0 ≤ frobNorm (Z.complRangeProjector * errA) := frobNorm_nonneg _
    have h2 : frobNorm (Z.complRangeProjector * A_perp) ≤ 1 / 50 :=
      (frobNorm_complRangeProjector_mul_le Z A_perp).trans hAp_frob
    linarith
  have hf_int : Integrable f μ := by
    have hi1 := integrable_complRangeProjector_frob μ (0 : Matrix (Fin 4) (Fin 3) ℝ) errA
    have hi2 := integrable_complRangeProjector_frob μ (0 : Matrix (Fin 4) (Fin 3) ℝ) A_perp
    simp only [sub_zero] at hi1 hi2
    exact hi1.sub hi2
  have hm_map : Measurable (fun G : Matrix (Fin 4) (Fin 3) ℝ ↦ errZhat + errSqrtCovZ * G) :=
    (continuous_const.add (continuous_const.matrix_mul continuous_id)).measurable
  have hint_G : Integrable (fun G ↦ f (errZhat + errSqrtCovZ * G)) (stdGaussianMatrix 4 3) := by
    have h1 := hf_int
    rw [← hmap_Z] at h1
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hm_map.aemeasurable).mp h1
  have hint_eq : ∫ Z, f Z ∂μ = ∫ G, f (errZhat + errSqrtCovZ * G) ∂(stdGaussianMatrix 4 3) := by
    rw [← hmap_Z, integral_map hm_map.aemeasurable hf_meas.aestronglyMeasurable]
  let E : Set (Matrix (Fin 4) (Fin 3) ℝ) := { G | frobNorm G ^ 2 < 24 }
  have hm_frob_sq : Measurable (fun G : Matrix (Fin 4) (Fin 3) ℝ ↦ frobNorm G ^ 2) :=
    (continuous_frobNorm.pow 2).measurable
  have hE_meas : MeasurableSet E := measurableSet_lt hm_frob_sq measurable_const
  have hlem4 := (lemma_4_rect (0 : Matrix (Fin 4) (Fin 3) ℝ) Matrix.PosSemidef.one
    (1 : Matrix (Fin 3) (Fin 3) ℝ)).2.2
  have hint_frob_sq : Integrable (fun G : Matrix (Fin 4) (Fin 3) ℝ ↦ frobNorm G ^ 2)
      (stdGaussianMatrix 4 3) := by
    simpa only [stdGaussianMatrix_def, Matrix.mul_one] using hlem4.1
  have hexp_frob_sq : ∫ G, frobNorm G ^ 2 ∂(stdGaussianMatrix 4 3) = 12 := by
    have h := hlem4.2
    simp only [← stdGaussianMatrix_def, Matrix.mul_one, frobNorm_zero,
      zero_pow two_ne_zero, zero_add, CFC.sqrt_one, frobNorm_one, Fintype.card_fin] at h
    push_cast at h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussianMatrix 4 3)
    (ae_of_all _ fun G ↦ sq_nonneg (frobNorm G)) hint_frob_sq (24 : ℝ)
  rw [hexp_frob_sq] at hmarkov
  have hcompl_real : (stdGaussianMatrix 4 3).real Eᶜ ≤ 1 / 2 := by
    have hEc_eq : Eᶜ = { x : Matrix (Fin 4) (Fin 3) ℝ | 24 ≤ frobNorm x ^ 2 } := by
      ext G; simp [E]
    rw [hEc_eq]
    linarith
  have hE_ge : (1 / 2 : ℝ) ≤ (stdGaussianMatrix 4 3).real E := by
    have huniv : (stdGaussianMatrix 4 3) E + (stdGaussianMatrix 4 3) Eᶜ = 1 := by
      rw [measure_add_measure_compl hE_meas, measure_univ]
    have huniv_real : (stdGaussianMatrix 4 3).real E + (stdGaussianMatrix 4 3).real Eᶜ = 1 := by
      rw [Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), huniv, ENNReal.toReal_one]
    linarith
  have hf_on_E : ∀ G ∈ E, (83 : ℝ) / 100 ≤ f (errZhat + errSqrtCovZ * G) := by
    intro G hG
    set Z := errZhat + errSqrtCovZ * G
    set e0 : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    have hAe0 : errA * e0 = e0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [errA, errD, errS, e0, FullSVD.eval_def, FullSVD.sigmaMatrix_apply,
          Matrix.mul_apply]
    have hspec_le : Matrix.spectralNorm (Z.complRangeProjector * e0) ≤
        frobNorm (Z.complRangeProjector * errA) := by
      calc Matrix.spectralNorm (Z.complRangeProjector * e0)
          = Matrix.spectralNorm ((Z.complRangeProjector * errA) * e0) := by
              rw [Matrix.mul_assoc, hAe0]
        _ ≤ Matrix.spectralNorm (Z.complRangeProjector * errA) * Matrix.spectralNorm e0 :=
              Matrix.spectralNorm_mul_le _ _
        _ ≤ frobNorm (Z.complRangeProjector * errA) * frobNorm e0 :=
              mul_le_mul (spectralNorm_le_frobNorm _) (spectralNorm_le_frobNorm _)
                (Matrix.spectralNorm_nonneg _) (frobNorm_nonneg _)
        _ = frobNorm (Z.complRangeProjector * errA) := by
              have he0_frob : frobNorm e0 = 1 := by
                have hsq : frobNorm e0 ^ 2 = 1 := by
                  rw [frobNorm_sq_eq_sum_sq]; simp [e0]
                nlinarith [frobNorm_nonneg e0]
              rw [he0_frob, mul_one]
    have h17 := err_lower_bound_of_frob_lt hG
    have hAp_Z : frobNorm (Z.complRangeProjector * A_perp) ≤ 1 / 50 :=
      (frobNorm_complRangeProjector_mul_le Z A_perp).trans hAp_frob
    dsimp [f]
    linarith
  rw [show (∫ Z, (frobNorm (Z.complRangeProjector * errA) -
    frobNorm (Z.complRangeProjector * A_perp)) ∂μ) = ∫ Z, f Z ∂μ from rfl, hint_eq,
    ← integral_add_compl hE_meas hint_G]
  have h1 : (83 / 100 : ℝ) * (stdGaussianMatrix 4 3).real E ≤
      ∫ G in E, f (errZhat + errSqrtCovZ * G) ∂(stdGaussianMatrix 4 3) := by
    calc (83 / 100 : ℝ) * (stdGaussianMatrix 4 3).real E
        = ∫ _G in E, (83 : ℝ) / 100 ∂(stdGaussianMatrix 4 3) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ G in E, f (errZhat + errSqrtCovZ * G) ∂(stdGaussianMatrix 4 3) :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_G.integrableOn hE_meas hf_on_E
  have h2 : (-(1 / 50 : ℝ)) * (stdGaussianMatrix 4 3).real Eᶜ ≤
      ∫ G in Eᶜ, f (errZhat + errSqrtCovZ * G) ∂(stdGaussianMatrix 4 3) := by
    calc (-(1 / 50 : ℝ)) * (stdGaussianMatrix 4 3).real Eᶜ
        = ∫ _G in Eᶜ, -(1 / 50 : ℝ) ∂(stdGaussianMatrix 4 3) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ G in Eᶜ, f (errZhat + errSqrtCovZ * G) ∂(stdGaussianMatrix 4 3) :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_G.integrableOn
              hE_meas.compl fun G _ ↦ hf_ge_all _
  nlinarith

end ErratumBoundaryRankEqP

/-! ### 3. Erratum 3: Reversed Bracketing Interval in `\label{eq:index:l}` (`main.tex:951`) -/

section ErratumReversedInterval

/-- **Refutation of the interval ordering `[σ_i, σ_{i+1}]` in `\label{eq:index:l}`
(`main.tex:951`)**:
Whenever `σ_{i+1} < σ_i`, the closed interval `Set.Icc σ_i σ_{i+1}` printed in `main.tex:951`
is empty, whereas the corrected interval `Set.Icc σ_{i+1} σ_i` is nonempty. -/
theorem erratum_rsvd_interval_reversed {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : ℕ)
    (hstrict : A.singularValue (i + 1) < A.singularValue i) :
    Set.Icc (A.singularValue i) (A.singularValue (i + 1)) = ∅ ∧
      (Set.Icc (A.singularValue (i + 1)) (A.singularValue i)).Nonempty :=
  ⟨Set.Icc_eq_empty_of_lt hstrict, ⟨A.singularValue (i + 1), Set.left_mem_Icc.mpr hstrict.le⟩⟩

/-- **Concrete Corollary 5-RSVD middle-branch counterexample (`\label{eq:index:l}`,
`main.tex:948–955`)**:
For `A = diag(4, 11/10, 1, 1/2)` (`n = m = 4`), `k = 2, p = 4, q = 1`, all hypotheses of
Corollary 5-RSVD hold (`2 < p ≤ A.rank`, `1 ≤ k`, `k + 1 < p`, `1 ≤ q`) and neither boundary
branch of `\label{eq:index:l}` applies (`σ_3 √(1 + 1/(2q)) < σ_1` and `σ_2 < σ_3 √(1 + 1/(2q))`),
yet **no** index `i` with `i + 1 < k` satisfies the printed condition
`σ_3 √(1 + 1/(2q)) ∈ Set.Icc (A.singularValue i) (A.singularValue (i + 1))`, whereas `i = 0`
satisfies the repaired interval `Set.Icc (A.singularValue (i + 1)) (A.singularValue i)`. -/
theorem erratum_rsvd_optIdx_middle_branch_empty :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      A.rank = 4 ∧
      let k := 2
      let q := 1
      let thresh := A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ)))
      ¬ (A.singularValue 0 ≤ thresh) ∧
      ¬ (thresh ≤ A.singularValue (k - 1)) ∧
      (¬ ∃ i, i + 1 < k ∧ thresh ∈ Set.Icc (A.singularValue i) (A.singularValue (i + 1))) ∧
      thresh ∈ Set.Icc (A.singularValue 1) (A.singularValue 0) := by
  obtain ⟨A, D, hD, hrk, hlo, hhi, -⟩ := exists_rsvd_q1_intended_witness
  refine ⟨A, hrk, not_le_of_gt hhi, not_le_of_gt hlo, ?_, ⟨hlo.le, hhi.le⟩⟩
  rintro ⟨i, hi, hmem⟩
  have hi0 : i = 0 := by omega
  subst hi0
  exact lt_irrefl _ ((hmem.1.trans hmem.2).trans_lt (hlo.trans hhi))

end ErratumReversedInterval

end Papers.arxiv_2206_08793
