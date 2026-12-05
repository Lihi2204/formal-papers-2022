module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Athanasiou, "On the boundedness of
   certain generalized Hilbert operators in $\ell^p$", arXiv:2206.05469 (v1),
   https://arxiv.org/abs/2206.05469. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05469.AtomlessBoundedness

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Classical Hilbert Matrix, Beta-Reflection Norm Evaluation, and Hilbert's Inequality

This module formalizes the classical Hilbert matrix, its Lebesgue integral representation via the
Bernstein-type kernel on $[0, 1]$, the exact evaluation of the generalized Hilbert norm integral
$\mathcal{N}_p^{\mathrm{volume}}$ via Euler's beta integral and reflection formula, both the sharp
$0$-indexed and classical $1$-indexed forms of Hilbert's double-series inequality, and the exact
$\ell^p$ boundedness characterization and operator norm of the classical Hilbert operator under
standard Lean axioms.

## Main declarations

* **Classical Hilbert matrix and Lebesgue measure representation**:
  `classicalHilbertMatrix`, `classicalHilbertMatrix_def`, `classicalHilbertMatrix_apply`,
  `classicalHilbertMatrix_pos`, `classicalHilbertMatrix_nonneg`, `classicalHilbertMatrix_symm`,
  `classicalHilbertMatrix_le_one`, `classicalHilbertMatrix_eq_integral_bernsteinKernel`,
  `generalizedHilbertMatrix_volume_eq_classicalHilbertMatrix`,
  `volume_unitInterval_singleton_zero`, `volume_unitInterval_singleton_one`,
  `diracMassZero_volume`, `diracMassOne_volume`, `endpointHilbertMatrix_volume`, and
  `interiorHilbertMatrix_volume_eq_classicalHilbertMatrix`.
* **Beta and reflection evaluation of $\mathcal{N}_p^{\mathrm{volume}}$**:
  `generalizedHilbertNormENNReal_volume_ofReal`,
  `generalizedHilbertNormENNReal_volume_lt_top_of_one_lt`,
  `generalizedHilbertNorm_volume_of_one_lt`,
  `generalizedHilbertNorm_volume_eq_of_one_lt`,
  `generalizedHilbertNormENNReal_volume_one`, and
  `generalizedHilbertNormENNReal_volume_top`.
* **Sharp $0$-indexed and classical $1$-indexed Hilbert inequalities, $\ell^p$ boundedness, and
  exact operator norm**:
  `summable_hilbert_double_zero`, `summable_hilbert_double_zero_of_holderConjugate`,
  `hilbert_inequality_zero_indexed`, `hilbert_inequality_zero_indexed_of_holderConjugate`,
  `summable_hilbert_double`, `summable_hilbert_double_of_holderConjugate`,
  `hilbert_inequality`, `hilbert_inequality_of_holderConjugate`,
  `isBoundedLpMatrixOp_classicalHilbertMatrix`,
  `isBoundedLpMatrixOp_classicalHilbertMatrix_of_one_lt`,
  `isBoundedLpMatrixOp_classicalHilbertMatrix_iff`,
  `norm_lpMatrixOp_classicalHilbertMatrix`, `norm_lpMatrixOp_classicalHilbertMatrix_two`,
  `hilbert_inequality_l2_zero_indexed`, `hilbert_inequality_l2`, `memℓp_inv_nat_add_one_two`,
  `infinite_support_inv_nat_add_one`, `hilbert_inequality_zero_indexed_harmonic`, and
  `hilbert_inequality_harmonic`.

## Source correspondence

* `main.tex`:
  - Line 35 (classical Hilbert matrix recovered from Lebesgue measure, $\ell^p$ boundedness
    characterization, and operator norm): `classicalHilbertMatrix`,
    `generalizedHilbertMatrix_volume_eq_classicalHilbertMatrix`,
    `isBoundedLpMatrixOp_classicalHilbertMatrix_iff`, `norm_lpMatrixOp_classicalHilbertMatrix`,
    `norm_lpMatrixOp_classicalHilbertMatrix_two`.
  - Lines 43–45 (classical $1$-indexed Hilbert inequality): `summable_hilbert_double`,
    `hilbert_inequality`, `hilbert_inequality_of_holderConjugate`, `hilbert_inequality_l2`.
  - Line 46, equation `\label{11}` (sharp $0$-indexed Hilbert inequality):
    `summable_hilbert_double_zero`, `hilbert_inequality_zero_indexed`,
    `hilbert_inequality_zero_indexed_of_holderConjugate`, `hilbert_inequality_l2_zero_indexed`.
  - Lines 47–59 (boundedness and exact norm of the classical Hilbert operator on $\ell^p$ for
    $1 < p < \infty$): `classicalHilbertMatrix`, `isBoundedLpMatrixOp_classicalHilbertMatrix`,
    `isBoundedLpMatrixOp_classicalHilbertMatrix_of_one_lt`,
    `isBoundedLpMatrixOp_classicalHilbertMatrix_iff`, `norm_lpMatrixOp_classicalHilbertMatrix`,
    `norm_lpMatrixOp_classicalHilbertMatrix_two`.
  - Lines 62–63 ($H_{n, k} = \int_0^1 g_{n, k}(t)\,\mathrm{d}t
    = \mathcal{C}^{\mathrm{volume}}_{n, k}$):
    `classicalHilbertMatrix_eq_integral_bernsteinKernel`,
    `generalizedHilbertMatrix_volume_eq_classicalHilbertMatrix`.
  - Line 106 (evaluation and endpoint divergence of $\mathcal{N}_p^\mu$ for Lebesgue measure):
    `generalizedHilbertNormENNReal_volume_ofReal`, `generalizedHilbertNorm_volume_of_one_lt`,
    `generalizedHilbertNorm_volume_eq_of_one_lt`,
    `generalizedHilbertNormENNReal_volume_one`, `generalizedHilbertNormENNReal_volume_top`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_05469

/-! ### Section 1: Classical Hilbert matrix and Lebesgue integral representation -/

/-- The classical Hilbert matrix with $(n, k)$ entry $H_{n, k} = \frac{1}{n + k + 1}$ for
$n, k \in \mathbb{N}$. -/
noncomputable def classicalHilbertMatrix (n k : ℕ) : ℝ :=
  1 / ((n : ℝ) + (k : ℝ) + 1)

theorem classicalHilbertMatrix_def :
    classicalHilbertMatrix = fun n k : ℕ ↦ 1 / ((n : ℝ) + (k : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem classicalHilbertMatrix_apply (n k : ℕ) :
    classicalHilbertMatrix n k = 1 / ((n : ℝ) + (k : ℝ) + 1) := by
  rfl

/-- Every entry of `classicalHilbertMatrix` is strictly positive. -/
theorem classicalHilbertMatrix_pos (n k : ℕ) :
    0 < classicalHilbertMatrix n k := by
  rw [classicalHilbertMatrix_apply]
  positivity

/-- Every entry of `classicalHilbertMatrix` is nonnegative. -/
theorem classicalHilbertMatrix_nonneg (n k : ℕ) :
    0 ≤ classicalHilbertMatrix n k :=
  (classicalHilbertMatrix_pos n k).le

/-- Symmetry of the classical Hilbert matrix: $H_{n, k} = H_{k, n}$. -/
theorem classicalHilbertMatrix_symm (n k : ℕ) :
    classicalHilbertMatrix n k = classicalHilbertMatrix k n := by
  rw [classicalHilbertMatrix_apply, classicalHilbertMatrix_apply]
  ring

/-- Every entry of `classicalHilbertMatrix` is at most $1$. -/
theorem classicalHilbertMatrix_le_one (n k : ℕ) :
    classicalHilbertMatrix n k ≤ 1 := by
  rw [classicalHilbertMatrix_apply, div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]

/-- For Lebesgue measure `volume` on `unitInterval`, `generalizedHilbertMatrix volume` coincides
with `classicalHilbertMatrix`. -/
theorem generalizedHilbertMatrix_volume_eq_classicalHilbertMatrix :
    generalizedHilbertMatrix MeasureTheory.volume = classicalHilbertMatrix := by
  ext n k
  rw [generalizedHilbertMatrix_volume, classicalHilbertMatrix_apply]

/-- Integral representation of the classical Hilbert matrix via the Bernstein kernel on $[0, 1]$:
$H_{n, k} = \int_0^1 \binom{n + k}{k} (1 - t)^n t^k\,\mathrm{d}t$. -/
theorem classicalHilbertMatrix_eq_integral_bernsteinKernel (n k : ℕ) :
    classicalHilbertMatrix n k = ∫ t : unitInterval, bernsteinKernel n k t := by
  rw [← generalizedHilbertMatrix_volume_eq_classicalHilbertMatrix,
    generalizedHilbertMatrix_eq_integral_mul]
  exact MeasureTheory.integral_congr_ae
    (Eventually.of_forall fun t ↦ (bernsteinKernel_apply n k t).symm)

/-- Lebesgue measure on `unitInterval` assigns zero mass to the left endpoint $\{0\}$. -/
theorem volume_unitInterval_singleton_zero :
    (MeasureTheory.volume : MeasureTheory.Measure unitInterval) {(0 : unitInterval)} = 0 :=
  MeasureTheory.measure_singleton (0 : unitInterval)

/-- Lebesgue measure on `unitInterval` assigns zero mass to the right endpoint $\{1\}$. -/
theorem volume_unitInterval_singleton_one :
    (MeasureTheory.volume : MeasureTheory.Measure unitInterval) {(1 : unitInterval)} = 0 :=
  MeasureTheory.measure_singleton (1 : unitInterval)

/-- The Dirac mass $c_0$ of Lebesgue measure on `unitInterval` at $0$ vanishes. -/
@[simp, grind =]
theorem diracMassZero_volume : diracMassZero MeasureTheory.volume = 0 :=
  (diracMassZero_eq_zero_iff MeasureTheory.volume).2 volume_unitInterval_singleton_zero

/-- The Dirac mass $c_1$ of Lebesgue measure on `unitInterval` at $1$ vanishes. -/
@[simp, grind =]
theorem diracMassOne_volume : diracMassOne MeasureTheory.volume = 0 :=
  (diracMassOne_eq_zero_iff MeasureTheory.volume).2 volume_unitInterval_singleton_one

/-- For Lebesgue measure on `unitInterval`, the endpoint matrix
$\hat{\mathcal{C}}^{\mathrm{volume}}$ is identically zero. -/
@[simp, grind =]
theorem endpointHilbertMatrix_volume (n k : ℕ) :
    endpointHilbertMatrix MeasureTheory.volume n k = 0 := by
  rw [endpointHilbertMatrix_apply, diracMassZero_volume, diracMassOne_volume, add_zero]
  split_ifs <;> rfl

/-- For Lebesgue measure on `unitInterval`, the interior matrix
$\tilde{\mathcal{C}}^{\mathrm{volume}}$ coincides with `classicalHilbertMatrix`. -/
theorem interiorHilbertMatrix_volume_eq_classicalHilbertMatrix :
    interiorHilbertMatrix MeasureTheory.volume = classicalHilbertMatrix := by
  ext n k
  have hdecomp := generalizedHilbertMatrix_eq_interior_add_endpoint MeasureTheory.volume n k
  rw [endpointHilbertMatrix_volume, add_zero,
    generalizedHilbertMatrix_volume_eq_classicalHilbertMatrix] at hdecomp
  exact hdecomp.symm

/-! ### Section 2: Beta and reflection evaluation of `generalizedHilbertNormENNReal volume` -/

private lemma preimage_coe_unitInterval_Ioo :
    ((↑) : unitInterval → ℝ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : unitInterval) 1 := by
  ext t
  simp only [Set.mem_preimage, Set.mem_Ioo]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1⟩⟩

private lemma setLIntegral_unitInterval_Ioo_eq (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Set.Ioo (0 : unitInterval) 1, g (t : ℝ)) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, g x := by
  let f : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioo (0 : ℝ) 1) g
  have hcomp :
      Set.indicator (Set.Ioo (0 : unitInterval) 1) (fun t : unitInterval ↦ g (t : ℝ)) =
        fun t : unitInterval ↦ f (t : ℝ) := by
    ext t
    simp only [f, Set.indicator_apply, ← Set.mem_preimage, preimage_coe_unitInterval_Ioo]
  rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo, hcomp,
    unitInterval.measurePreserving_coe.lintegral_comp_emb unitInterval.measurableEmbedding_coe f,
    MeasureTheory.lintegral_indicator measurableSet_Ioo,
    MeasureTheory.Measure.restrict_restrict_of_subset Set.Ioo_subset_Icc_self]

private lemma sin_pi_div_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.sin (Real.pi / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hp0) ?_
  exact div_lt_self Real.pi_pos hp

private lemma pi_div_sin_pi_div_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.pi / Real.sin (Real.pi / p) :=
  div_pos Real.pi_pos (sin_pi_div_pos hp)

private lemma beta_one_sub_inv_inv {p : ℝ} :
    ProbabilityTheory.beta (1 - 1 / p) (1 / p) = Real.pi / Real.sin (Real.pi / p) := by
  have hbeta :
      ProbabilityTheory.beta (1 / p) (1 - 1 / p) =
        Real.Gamma (1 / p) * Real.Gamma (1 - 1 / p) / Real.Gamma (1 / p + (1 - 1 / p)) :=
    rfl
  rw [ProbabilityTheory.beta_comm, hbeta, add_sub_cancel, Real.Gamma_one, div_one,
    Real.Gamma_mul_Gamma_one_sub, mul_one_div]

private lemma weight_eq_beta_integrand {a b x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 / ((1 - x) ^ (1 - b) * x ^ (1 - a)) = x ^ (a - 1) * (1 - x) ^ (b - 1) := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  rw [one_div, mul_inv, ← Real.rpow_neg hx1.le, ← Real.rpow_neg hx0.le,
    neg_sub, neg_sub, mul_comm]

/-- For every real $p > 1$, the Lebesgue generalized Hilbert norm integral on $[0, 1]$ evaluates to
$\mathcal{N}_p^{\mathrm{volume}} = \frac{\pi}{\sin(\pi / p)}$ via Euler's beta integral and
Euler's reflection formula. -/
theorem generalizedHilbertNormENNReal_volume_ofReal {p : ℝ} (hp : 1 < p) :
    generalizedHilbertNormENNReal MeasureTheory.volume (ENNReal.ofReal p) =
      ENNReal.ofReal (Real.pi / Real.sin (Real.pi / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : 0 < 1 / p := one_div_pos.2 hp0
  have hb1 : 1 / p < 1 := (div_lt_one hp0).2 hp
  have ha : 0 < 1 - 1 / p := sub_pos.2 hb1
  have hinv : (ENNReal.ofReal p)⁻¹.toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
  rw [generalizedHilbertNormENNReal_of_no_atoms volume_unitInterval_singleton_zero
      volume_unitInterval_singleton_one (ENNReal.ofReal p),
    hinv,
    setLIntegral_unitInterval_Ioo_eq
      (fun x ↦ ENNReal.ofReal (1 / ((1 - x) ^ (1 - 1 / p) * x ^ (1 / p))))]
  have hcongr :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (1 / ((1 - x) ^ (1 - 1 / p) * x ^ (1 / p)))) =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ ((1 - 1 / p) - 1) * (1 - x) ^ (1 / p - 1)) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have heq := weight_eq_beta_integrand (a := 1 - 1 / p) (b := 1 / p) hx
    rw [sub_sub_cancel] at heq
    rw [heq]
  have hint :
      IntegrableOn (fun x : ℝ ↦ x ^ ((1 - 1 / p) - 1) * (1 - x) ^ (1 / p - 1))
        (Set.Ioo (0 : ℝ) 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨ha, hb⟩
  have hnonneg :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x : ℝ ↦ x ^ ((1 - 1 / p) - 1) * (1 - x) ^ (1 / p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.2 hx.2).le _)
  rw [hcongr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
    beta_one_sub_inv_inv]

/-- For every extended-real exponent $1 < p < \infty$, the Lebesgue generalized Hilbert norm
integral $\mathcal{N}_p^{\mathrm{volume}}$ is finite. -/
theorem generalizedHilbertNormENNReal_volume_lt_top_of_one_lt
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    generalizedHilbertNormENNReal MeasureTheory.volume p < ⊤ := by
  have hp_real : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp1
  rw [← ENNReal.ofReal_toReal hptop, generalizedHilbertNormENNReal_volume_ofReal hp_real]
  exact ENNReal.ofReal_lt_top

/-- For every real $p > 1$, the real-valued Lebesgue generalized Hilbert norm equals
$\frac{\pi}{\sin(\pi / p)}$. -/
theorem generalizedHilbertNorm_volume_of_one_lt {p : ℝ} (hp : 1 < p) :
    generalizedHilbertNorm MeasureTheory.volume (ENNReal.ofReal p) =
      Real.pi / Real.sin (Real.pi / p) := by
  rw [generalizedHilbertNorm_def, generalizedHilbertNormENNReal_volume_ofReal hp,
    ENNReal.toReal_ofReal (pi_div_sin_pi_div_pos hp).le]

/-- `ℝ≥0∞`-indexed form of `generalizedHilbertNorm_volume_of_one_lt`: for $1 < p < \infty$,
`generalizedHilbertNorm volume p = π / sin (π / p.toReal)`. -/
theorem generalizedHilbertNorm_volume_eq_of_one_lt
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    generalizedHilbertNorm MeasureTheory.volume p =
      Real.pi / Real.sin (Real.pi / p.toReal) := by
  have hp_real : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp1
  conv_lhs => rw [← ENNReal.ofReal_toReal hptop]
  exact generalizedHilbertNorm_volume_of_one_lt hp_real

private lemma setLIntegral_Ioo_beta_eq_top_of_not_pos {a b : ℝ} (h : ¬ (0 < a ∧ 0 < b)) :
    (∫⁻ x in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1))) = ⊤ := by
  by_contra hne
  have hlt :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1))) < ⊤ :=
    lt_top_iff_ne_top.2 hne
  let f : ℝ → ℝ := fun x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)
  have hf_meas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((measurable_id.pow_const (a - 1)).mul
      ((measurable_const.sub measurable_id).pow_const (b - 1))).aestronglyMeasurable
  have hf_fin : HasFiniteIntegral f (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [hasFiniteIntegral_def]
    have hen :
        (∫⁻ x in Set.Ioo (0 : ℝ) 1, ‖f x‖ₑ) =
          ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f x) := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hf0 : 0 ≤ f x :=
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.2 hx.2).le _)
      exact Real.eNorm_eq_ofReal hf0
    rwa [hen]
  have hint : IntegrableOn f (Set.Ioo (0 : ℝ) 1) := ⟨hf_meas, hf_fin⟩
  exact h (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.1 hint)

/-- Endpoint sharpness at $p = 1$: for Lebesgue measure on $[0, 1]$,
$\mathcal{N}_1^{\mathrm{volume}} = \int_0^1 t^{-1}\,\mathrm{d}t = \infty$. -/
theorem generalizedHilbertNormENNReal_volume_one :
    generalizedHilbertNormENNReal MeasureTheory.volume 1 = ⊤ := by
  rw [generalizedHilbertNormENNReal_of_no_atoms volume_unitInterval_singleton_zero
      volume_unitInterval_singleton_one 1,
    inv_one, ENNReal.toReal_one,
    setLIntegral_unitInterval_Ioo_eq
      (fun x ↦ ENNReal.ofReal (1 / ((1 - x) ^ (1 - (1 : ℝ)) * x ^ (1 : ℝ))))]
  have hcongr :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (1 / ((1 - x) ^ (1 - (1 : ℝ)) * x ^ (1 : ℝ)))) =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ ((0 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have heq := weight_eq_beta_integrand (a := 0) (b := 1) hx
    simpa only [sub_zero] using congrArg ENNReal.ofReal heq
  rw [hcongr]
  exact setLIntegral_Ioo_beta_eq_top_of_not_pos (fun ⟨h0, _⟩ ↦ (lt_irrefl 0) h0)

/-- Endpoint sharpness at $p = \infty$: for Lebesgue measure on $[0, 1]$,
$\mathcal{N}_\infty^{\mathrm{volume}} = \int_0^1 (1 - t)^{-1}\,\mathrm{d}t = \infty$. -/
theorem generalizedHilbertNormENNReal_volume_top :
    generalizedHilbertNormENNReal MeasureTheory.volume ⊤ = ⊤ := by
  rw [generalizedHilbertNormENNReal_of_no_atoms volume_unitInterval_singleton_zero
      volume_unitInterval_singleton_one ⊤,
    ENNReal.inv_top, ENNReal.toReal_zero,
    setLIntegral_unitInterval_Ioo_eq
      (fun x ↦ ENNReal.ofReal (1 / ((1 - x) ^ (1 - (0 : ℝ)) * x ^ (0 : ℝ))))]
  have hcongr :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (1 / ((1 - x) ^ (1 - (0 : ℝ)) * x ^ (0 : ℝ)))) =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((0 : ℝ) - 1)) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have heq := weight_eq_beta_integrand (a := 1) (b := 0) hx
    simpa only [sub_self] using congrArg ENNReal.ofReal heq
  rw [hcongr]
  exact setLIntegral_Ioo_beta_eq_top_of_not_pos (fun ⟨_, h0⟩ ↦ (lt_irrefl 0) h0)

/-! ### Section 3: Sharp $0$-indexed and classical $1$-indexed Hilbert inequalities -/

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (htop : (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ⊤) :
    Summable f := by
  refine summable_of_sum_range_le hf0 (c := (∑' n : ℕ, ENNReal.ofReal (f n)).toReal) fun N ↦ ?_
  have hle :
      ENNReal.ofReal (∑ n ∈ Finset.range N, f n) ≤ ∑' n : ℕ, ENNReal.ofReal (f n) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hf0 n)]
    exact sum_le_tsum (Finset.range N)
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htop).2 hle |>.trans'
    (by rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hf0 n)])

private lemma unitInterval_ae_mem_Ioo :
    ∀ᵐ t : unitInterval ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : unitInterval) 1 := by
  rw [ae_iff]
  have hsub :
      {t : unitInterval | t ∉ Set.Ioo (0 : unitInterval) 1} ⊆
        {(0 : unitInterval)} ∪ {(1 : unitInterval)} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt] at ht
    simp only [Set.mem_union, Set.mem_singleton_iff]
    rcases ht with ht0 | ht1
    · exact Or.inl (le_antisymm ht0 t.2.1)
    · exact Or.inr (le_antisymm t.2.2 ht1)
  exact measure_mono_null hsub
    (measure_union_null volume_unitInterval_singleton_zero volume_unitInterval_singleton_one)

private lemma ofReal_classicalHilbertMatrix_mul_eq_lintegral
    (a : ℕ → ℝ) (m n : ℕ) :
    ENNReal.ofReal (classicalHilbertMatrix m n * a m) =
      ∫⁻ t : unitInterval, ENNReal.ofReal (bernsteinKernel n m t * a m) := by
  have hint : Integrable (bernsteinKernel n m) MeasureTheory.volume :=
    (continuous_bernsteinKernel n m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume] bernsteinKernel n m :=
    Eventually.of_forall (bernsteinKernel_nonneg n m)
  rw [classicalHilbertMatrix_symm m n, ENNReal.ofReal_mul (classicalHilbertMatrix_nonneg n m),
    classicalHilbertMatrix_eq_integral_bernsteinKernel n m,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← MeasureTheory.lintegral_mul_const _ (measurable_bernsteinKernel n m).ennreal_ofReal]
  exact MeasureTheory.lintegral_congr fun t ↦
    (ENNReal.ofReal_mul (bernsteinKernel_nonneg n m t)).symm

private lemma tsum_ofReal_classicalHilbertMatrix_mul_eq_setLIntegral_Ioo
    {a : ℕ → ℝ} {p : ℝ≥0∞} (ha0 : ∀ m, 0 ≤ a m) (ha : Memℓp a p) (n : ℕ) :
    (∑' m : ℕ, ENNReal.ofReal (classicalHilbertMatrix m n * a m)) =
      ∫⁻ t in Set.Ioo (0 : unitInterval) 1, ENNReal.ofReal (hilbertRowEval a n t) := by
  simp_rw [ofReal_classicalHilbertMatrix_mul_eq_lintegral a _ n]
  rw [← MeasureTheory.lintegral_tsum
    fun m ↦ ((measurable_bernsteinKernel n m).mul_const (a m)).ennreal_ofReal.aemeasurable]
  have hae :
      (fun t : unitInterval ↦ ∑' m : ℕ, ENNReal.ofReal (bernsteinKernel n m t * a m)) =ᵐ[volume]
        fun t : unitInterval ↦ ENNReal.ofReal (hilbertRowEval a n t) := by
    filter_upwards [unitInterval_ae_mem_Ioo] with t ht
    have hsum := summable_bernsteinKernel_mul_of_memℓp ha n ht.2
    rw [hilbertRowEval_apply,
      ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg (bernsteinKernel_nonneg n m t) (ha0 m)) hsum]
  rw [MeasureTheory.lintegral_congr_ae hae,
    ← MeasureTheory.setLIntegral_univ,
    MeasureTheory.setLIntegral_congr
      (Filter.eventuallyEqSet_univ.2 unitInterval_ae_mem_Ioo).symm]
  rfl

/-- Core $\ell^p$ row-norm bound in $\mathbb{R}_{\ge 0}^\infty$ for the classical Hilbert matrix on
nonnegative sequences $a \in \ell^p$ ($1 < p < \infty$), combining the Bernstein integral
representation, countable Minkowski inequality, pointwise row kernel bound, and the beta-reflection
evaluation of $\mathcal{N}_p^{\mathrm{volume}}$. -/
private lemma tsum_rpow_classicalHilbertMatrix_row_le
    {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m)
    (ha : Memℓp a (ENNReal.ofReal p)) :
    (∑' n : ℕ, (∑' m : ℕ, ENNReal.ofReal (classicalHilbertMatrix m n * a m)) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((Real.pi / Real.sin (Real.pi / p)) * (∑' m : ℕ, a m ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha_sum : Summable (fun m : ℕ ↦ a m ^ p) := by
    have h := ha.summable (by rwa [ENNReal.toReal_ofReal hp0.le])
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (ha0 _)] using h
  have hS0 : 0 ≤ ∑' m : ℕ, a m ^ p :=
    tsum_nonneg fun m ↦ Real.rpow_nonneg (ha0 m) p
  simp_rw [tsum_ofReal_classicalHilbertMatrix_mul_eq_setLIntegral_Ioo ha0 ha]
  let μIoo := (MeasureTheory.volume : Measure unitInterval).restrict (Set.Ioo (0 : unitInterval) 1)
  have hmink :=
    lintegral_tsum_rpow_le (μ := μIoo) hp.le
      (F := fun n (t : unitInterval) ↦ ENNReal.ofReal (hilbertRowEval a n t))
      (fun n ↦ (measurable_hilbertRowEval a n).ennreal_ofReal.aemeasurable)
  refine hmink.trans ?_
  have hptwise :
      ∀ t ∈ Set.Ioo (0 : unitInterval) 1,
        (∑' n : ℕ, ENNReal.ofReal (hilbertRowEval a n t) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (1 / ((1 - (t : ℝ)) ^ (1 - 1 / p) * (t : ℝ) ^ (1 / p))) *
            ENNReal.ofReal ((∑' m : ℕ, a m ^ p) ^ (1 / p)) := by
    intro t ht
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : 0 < 1 - (t : ℝ) := sub_pos.2 ht.2
    have hrow_sum : Summable (fun n : ℕ ↦ hilbertRowEval a n t ^ p) := by
      have ha_abs : Summable (fun m : ℕ ↦ |a m| ^ p) := by
        simpa only [abs_of_nonneg (ha0 _)] using ha_sum
      simpa only [abs_of_nonneg (hilbertRowEval_nonneg ha0 _ t)] using
        summable_abs_hilbertRowEval_rpow hp.le ha_abs ht.1 ht.2
    have hrpow_eq :
        (∑' n : ℕ, ENNReal.ofReal (hilbertRowEval a n t) ^ p) =
          ENNReal.ofReal (∑' n : ℕ, hilbertRowEval a n t ^ p) := by
      simp_rw [ENNReal.ofReal_rpow_of_nonneg (hilbertRowEval_nonneg ha0 _ t) hp0.le]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ Real.rpow_nonneg (hilbertRowEval_nonneg ha0 n t) p) hrow_sum).symm
    have hbound := tsum_hilbertRowEval_rpow_le_of_nonneg hp.le ha0 ha_sum ht.1 ht.2
    have h1_nonneg : 0 ≤ 1 / ((1 - (t : ℝ)) ^ (p - 1) * (t : ℝ)) := by positivity
    have hweight_pow :
        (1 / ((1 - (t : ℝ)) ^ (p - 1) * (t : ℝ))) ^ (1 / p) =
          1 / ((1 - (t : ℝ)) ^ (1 - 1 / p) * (t : ℝ) ^ (1 / p)) := by
      rw [one_div, Real.inv_rpow (by positivity),
        Real.mul_rpow (Real.rpow_nonneg ht1.le _) ht0.le,
        ← Real.rpow_mul ht1.le, one_div]
      have hexp : (p - 1) * p⁻¹ = 1 - p⁻¹ := by
        field_simp [hp0.ne']
      rw [hexp, ← one_div]
    rw [hrpow_eq,
      ENNReal.ofReal_rpow_of_nonneg
        (tsum_nonneg fun n ↦ Real.rpow_nonneg (hilbertRowEval_nonneg ha0 n t) p) (by positivity)]
    refine (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow
        (tsum_nonneg fun n ↦ Real.rpow_nonneg (hilbertRowEval_nonneg ha0 n t) p)
        hbound (by positivity))).trans_eq ?_
    rw [Real.mul_rpow h1_nonneg hS0, hweight_pow,
      ENNReal.ofReal_mul (by positivity)]
  have hint_le :
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
          (∑' n : ℕ, ENNReal.ofReal (hilbertRowEval a n t) ^ p) ^ (1 / p)) ≤
        (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
            ENNReal.ofReal (1 / ((1 - (t : ℝ)) ^ (1 - 1 / p) * (t : ℝ) ^ (1 / p)))) *
          ENNReal.ofReal ((∑' m : ℕ, a m ^ p) ^ (1 / p)) := by
    rw [← MeasureTheory.lintegral_mul_const _
      (by
        refine Measurable.ennreal_ofReal ?_
        exact measurable_const.div
          (((measurable_const.sub measurable_subtype_coe).pow_const _).mul
            (measurable_subtype_coe.pow_const _)))]
    exact MeasureTheory.setLIntegral_mono' measurableSet_Ioo hptwise
  have hnorm_eq :
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
          ENNReal.ofReal (1 / ((1 - (t : ℝ)) ^ (1 - 1 / p) * (t : ℝ) ^ (1 / p)))) =
        ENNReal.ofReal (Real.pi / Real.sin (Real.pi / p)) := by
    have hinv : (ENNReal.ofReal p)⁻¹.toReal = 1 / p := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
    rw [← hinv,
      ← generalizedHilbertNormENNReal_of_no_atoms volume_unitInterval_singleton_zero
        volume_unitInterval_singleton_one (ENNReal.ofReal p),
      generalizedHilbertNormENNReal_volume_ofReal hp]
  refine hint_le.trans_eq ?_
  rw [hnorm_eq, ← ENNReal.ofReal_mul (pi_div_sin_pi_div_pos hp).le]

/-- Core $\mathbb{R}_{\ge 0}^\infty$ double-series bound underlying both summability and the sharp
$0$-indexed Hilbert inequality. -/
private lemma tsum_tsum_ofReal_hilbert_zero_le
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {a b : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Memℓp a (ENNReal.ofReal p)) (hb : Memℓp b (ENNReal.ofReal q)) :
    (∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (a m * b n / ((m : ℝ) + (n : ℝ) + 1))) ≤
      ENNReal.ofReal
        ((Real.pi / Real.sin (Real.pi / p)) *
          (∑' m : ℕ, a m ^ p) ^ (1 / p) *
          (∑' n : ℕ, b n ^ q) ^ (1 / q)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hconj : p.HolderConjugate q :=
    { inv_add_inv_eq_inv := by simpa only [one_div, inv_one] using hpq
      left_pos := hp0
      right_pos := hq0 }
  have hb_sum : Summable (fun n : ℕ ↦ b n ^ q) := by
    have h := hb.summable (by rwa [ENNReal.toReal_ofReal hq0.le])
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hb0 _)] using h
  let R : ℕ → ℝ≥0∞ := fun n ↦ ∑' m : ℕ, ENNReal.ofReal (classicalHilbertMatrix m n * a m)
  let B : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (b n)
  have hswap :
      (∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (a m * b n / ((m : ℝ) + (n : ℝ) + 1))) =
        ∑' n : ℕ, R n * B n := by
    rw [tsum_comm]
    refine tsum_congr fun n ↦ ?_
    dsimp only [R, B]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (classicalHilbertMatrix_nonneg m n) (ha0 m))]
    congr 1
    rw [classicalHilbertMatrix_apply]
    ring
  have hholder :
      (∑' n : ℕ, R n * B n) ≤
        (∑' n : ℕ, R n ^ p) ^ (1 / p) * (∑' n : ℕ, B n ^ q) ^ (1 / q) := by
    have h :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hconj
        (measurable_of_countable R).aemeasurable
        (measurable_of_countable B).aemeasurable
    simpa only [Pi.mul_apply, MeasureTheory.lintegral_count] using h
  have hB_eq :
      (∑' n : ℕ, B n ^ q) ^ (1 / q) =
        ENNReal.ofReal ((∑' n : ℕ, b n ^ q) ^ (1 / q)) := by
    dsimp only [B]
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hb0 _) hq0.le]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (hb0 n) q) hb_sum,
      ENNReal.ofReal_rpow_of_nonneg
        (tsum_nonneg fun n ↦ Real.rpow_nonneg (hb0 n) q) (by positivity)]
  have hR_le := tsum_rpow_classicalHilbertMatrix_row_le hp ha0 ha
  have hS_a_nonneg : 0 ≤ (∑' m : ℕ, a m ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (tsum_nonneg fun m ↦ Real.rpow_nonneg (ha0 m) p) (1 / p)
  rw [hswap]
  refine hholder.trans ?_
  rw [hB_eq]
  refine (mul_le_mul_of_nonneg_right hR_le zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (pi_div_sin_pi_div_pos hp).le hS_a_nonneg)]

/-- Convergence of every inner series and the outer series in the $0$-indexed Hilbert double sum
for nonnegative sequences $a \in \ell^p$ and $b \in \ell^q$ under Hölder conjugate exponents
$p, q > 1$ with $\frac{1}{p} + \frac{1}{q} = 1$. -/
theorem summable_hilbert_double_zero
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {a b : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Memℓp a (ENNReal.ofReal p)) (hb : Memℓp b (ENNReal.ofReal q)) :
    (∀ m : ℕ, Summable (fun n : ℕ ↦ a m * b n / ((m : ℝ) + (n : ℝ) + 1))) ∧
      Summable (fun m : ℕ ↦ ∑' n : ℕ, a m * b n / ((m : ℝ) + (n : ℝ) + 1)) := by
  have hbound := tsum_tsum_ofReal_hilbert_zero_le hp hq hpq ha0 hb0 ha hb
  have htop :
      (∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (a m * b n / ((m : ℝ) + (n : ℝ) + 1))) ≠ ⊤ :=
    (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hterm0 : ∀ m n : ℕ, 0 ≤ a m * b n / ((m : ℝ) + (n : ℝ) + 1) := fun m n ↦
    div_nonneg (mul_nonneg (ha0 m) (hb0 n)) (by positivity)
  have hinner : ∀ m : ℕ, Summable (fun n : ℕ ↦ a m * b n / ((m : ℝ) + (n : ℝ) + 1)) := by
    intro m
    refine summable_of_tsum_ofReal_ne_top (hterm0 m) ?_
    have hm_le :=
      le_tsum (fun m ↦ ∑' n : ℕ, ENNReal.ofReal (a m * b n / ((m : ℝ) + (n : ℝ) + 1))) m
    exact (hm_le.trans_lt (lt_top_iff_ne_top.2 htop)).ne
  refine ⟨hinner, summable_of_tsum_ofReal_ne_top (fun m ↦ tsum_nonneg (hterm0 m)) ?_⟩
  have hinner_eq :
      (∑' m : ℕ, ENNReal.ofReal (∑' n : ℕ, a m * b n / ((m : ℝ) + (n : ℝ) + 1))) =
        ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (a m * b n / ((m : ℝ) + (n : ℝ) + 1)) := by
    refine tsum_congr fun m ↦ ?_
    exact ENNReal.ofReal_tsum_of_nonneg (hterm0 m) (hinner m)
  rwa [hinner_eq]

/-- `Real.HolderConjugate` wrapper for `summable_hilbert_double_zero`. -/
theorem summable_hilbert_double_zero_of_holderConjugate
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {a b : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Memℓp a (ENNReal.ofReal p)) (hb : Memℓp b (ENNReal.ofReal q)) :
    (∀ m : ℕ, Summable (fun n : ℕ ↦ a m * b n / ((m : ℝ) + (n : ℝ) + 1))) ∧
      Summable (fun m : ℕ ↦ ∑' n : ℕ, a m * b n / ((m : ℝ) + (n : ℝ) + 1)) :=
  summable_hilbert_double_zero hpq.lt hpq.symm.lt
    (by simpa only [one_div] using hpq.inv_add_inv_eq_one) ha0 hb0 ha hb

/-- Sharp $0$-indexed Hilbert inequality: for $p, q > 1$ with $\frac{1}{p} + \frac{1}{q} = 1$ and
nonnegative sequences $a \in \ell^p$, $b \in \ell^q$,
$\sum_{m=0}^\infty \sum_{n=0}^\infty \frac{a_m b_n}{m + n + 1}
\le \frac{\pi}{\sin(\pi / p)} \left(\sum_{m=0}^\infty a_m^p\right)^{1 / p}
\left(\sum_{n=0}^\infty b_n^q\right)^{1 / q}$. -/
theorem hilbert_inequality_zero_indexed
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {a b : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Memℓp a (ENNReal.ofReal p)) (hb : Memℓp b (ENNReal.ofReal q)) :
    (∑' m : ℕ, ∑' n : ℕ, a m * b n / ((m : ℝ) + (n : ℝ) + 1)) ≤
      (Real.pi / Real.sin (Real.pi / p)) *
        (∑' m : ℕ, a m ^ p) ^ (1 / p) *
        (∑' n : ℕ, b n ^ q) ^ (1 / q) := by
  obtain ⟨hinner, houter⟩ := summable_hilbert_double_zero hp hq hpq ha0 hb0 ha hb
  have hbound := tsum_tsum_ofReal_hilbert_zero_le hp hq hpq ha0 hb0 ha hb
  have hterm0 : ∀ m n : ℕ, 0 ≤ a m * b n / ((m : ℝ) + (n : ℝ) + 1) := fun m n ↦
    div_nonneg (mul_nonneg (ha0 m) (hb0 n)) (by positivity)
  have hlhs :
      ENNReal.ofReal (∑' m : ℕ, ∑' n : ℕ, a m * b n / ((m : ℝ) + (n : ℝ) + 1)) =
        ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (a m * b n / ((m : ℝ) + (n : ℝ) + 1)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ tsum_nonneg (hterm0 m)) houter]
    exact tsum_congr fun m ↦ ENNReal.ofReal_tsum_of_nonneg (hterm0 m) (hinner m)
  rw [← hlhs] at hbound
  have hrhs_nonneg :
      0 ≤ (Real.pi / Real.sin (Real.pi / p)) *
          (∑' m : ℕ, a m ^ p) ^ (1 / p) *
          (∑' n : ℕ, b n ^ q) ^ (1 / q) :=
    mul_nonneg
      (mul_nonneg (pi_div_sin_pi_div_pos hp).le
        (Real.rpow_nonneg (tsum_nonneg fun m ↦ Real.rpow_nonneg (ha0 m) p) _))
      (Real.rpow_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (hb0 n) q) _)
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).1 hbound

/-- `Real.HolderConjugate` wrapper for `hilbert_inequality_zero_indexed`. -/
theorem hilbert_inequality_zero_indexed_of_holderConjugate
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {a b : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Memℓp a (ENNReal.ofReal p)) (hb : Memℓp b (ENNReal.ofReal q)) :
    (∑' m : ℕ, ∑' n : ℕ, a m * b n / ((m : ℝ) + (n : ℝ) + 1)) ≤
      (Real.pi / Real.sin (Real.pi / p)) *
        (∑' m : ℕ, a m ^ p) ^ (1 / p) *
        (∑' n : ℕ, b n ^ q) ^ (1 / q) :=
  hilbert_inequality_zero_indexed hpq.lt hpq.symm.lt
    (by simpa only [one_div] using hpq.inv_add_inv_eq_one) ha0 hb0 ha hb

/-- Convergence of every inner series and the outer series in the classical $1$-indexed Hilbert
double sum $\sum_{m=1}^\infty \sum_{n=1}^\infty \frac{a_m b_n}{m + n}$. -/
theorem summable_hilbert_double
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {a b : ℕ → ℝ} (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (hb0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ b n)
    (ha : Memℓp (fun m : ℕ ↦ a (m + 1)) (ENNReal.ofReal p))
    (hb : Memℓp (fun n : ℕ ↦ b (n + 1)) (ENNReal.ofReal q)) :
    (∀ m : ℕ,
        Summable (fun n : ℕ ↦ a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)))) ∧
      Summable (fun m : ℕ ↦
        ∑' n : ℕ, a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) := by
  have ha'0 : ∀ m : ℕ, 0 ≤ a (m + 1) := fun m ↦ ha0 (m + 1) (Nat.le_add_left 1 m)
  have hb'0 : ∀ n : ℕ, 0 ≤ b (n + 1) := fun n ↦ hb0 (n + 1) (Nat.le_add_left 1 n)
  obtain ⟨hinner0, houter0⟩ := summable_hilbert_double_zero hp hq hpq ha'0 hb'0 ha hb
  have hle :
      ∀ m n : ℕ,
        a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ≤
          a (m + 1) * b (n + 1) / ((m : ℝ) + (n : ℝ) + 1) := by
    intro m n
    refine div_le_div_of_nonneg_left (mul_nonneg (ha'0 m) (hb'0 n)) (by positivity) ?_
    push_cast
    linarith
  have hterm0 :
      ∀ m n : ℕ, 0 ≤ a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) :=
    fun m n ↦ div_nonneg (mul_nonneg (ha'0 m) (hb'0 n)) (by positivity)
  have hinner :
      ∀ m : ℕ,
        Summable (fun n : ℕ ↦ a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) :=
    fun m ↦ Summable.of_nonneg_of_le (hterm0 m) (hle m) (hinner0 m)
  refine ⟨hinner, ?_⟩
  refine Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg (hterm0 m))
    (fun m ↦ Summable.tsum_le_tsum (hle m) (hinner m) (hinner0 m)) houter0

/-- `Real.HolderConjugate` wrapper for `summable_hilbert_double`. -/
theorem summable_hilbert_double_of_holderConjugate
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {a b : ℕ → ℝ} (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (hb0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ b n)
    (ha : Memℓp (fun m : ℕ ↦ a (m + 1)) (ENNReal.ofReal p))
    (hb : Memℓp (fun n : ℕ ↦ b (n + 1)) (ENNReal.ofReal q)) :
    (∀ m : ℕ,
        Summable (fun n : ℕ ↦ a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)))) ∧
      Summable (fun m : ℕ ↦
        ∑' n : ℕ, a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) :=
  summable_hilbert_double hpq.lt hpq.symm.lt
    (by simpa only [one_div] using hpq.inv_add_inv_eq_one) ha0 hb0 ha hb

/-- Classical $1$-indexed Hilbert inequality: for $p, q > 1$ with $\frac{1}{p} + \frac{1}{q} = 1$
and sequences $(a_m)_{m=1}^\infty \in \ell^p$, $(b_n)_{n=1}^\infty \in \ell^q$ of nonnegative
terms,
$\sum_{m=1}^\infty \sum_{n=1}^\infty \frac{a_m b_n}{m + n}
\le \frac{\pi}{\sin(\pi / p)} \left(\sum_{m=1}^\infty a_m^p\right)^{1 / p}
\left(\sum_{n=1}^\infty b_n^q\right)^{1 / q}$. -/
theorem hilbert_inequality
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {a b : ℕ → ℝ} (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (hb0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ b n)
    (ha : Memℓp (fun m : ℕ ↦ a (m + 1)) (ENNReal.ofReal p))
    (hb : Memℓp (fun n : ℕ ↦ b (n + 1)) (ENNReal.ofReal q)) :
    (∑' m : ℕ, ∑' n : ℕ, a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) ≤
      (Real.pi / Real.sin (Real.pi / p)) *
        (∑' m : ℕ, a (m + 1) ^ p) ^ (1 / p) *
        (∑' n : ℕ, b (n + 1) ^ q) ^ (1 / q) := by
  have ha'0 : ∀ m : ℕ, 0 ≤ a (m + 1) := fun m ↦ ha0 (m + 1) (Nat.le_add_left 1 m)
  have hb'0 : ∀ n : ℕ, 0 ≤ b (n + 1) := fun n ↦ hb0 (n + 1) (Nat.le_add_left 1 n)
  obtain ⟨hinner0, houter0⟩ := summable_hilbert_double_zero hp hq hpq ha'0 hb'0 ha hb
  obtain ⟨hinner1, houter1⟩ := summable_hilbert_double hp hq hpq ha0 hb0 ha hb
  have hle :
      ∀ m n : ℕ,
        a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ≤
          a (m + 1) * b (n + 1) / ((m : ℝ) + (n : ℝ) + 1) := by
    intro m n
    refine div_le_div_of_nonneg_left (mul_nonneg (ha'0 m) (hb'0 n)) (by positivity) ?_
    push_cast
    linarith
  have htsum_le :
      (∑' m : ℕ, ∑' n : ℕ, a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) ≤
        ∑' m : ℕ, ∑' n : ℕ, a (m + 1) * b (n + 1) / ((m : ℝ) + (n : ℝ) + 1) :=
    Summable.tsum_le_tsum
      (fun m ↦ Summable.tsum_le_tsum (hle m) (hinner1 m) (hinner0 m)) houter1 houter0
  exact htsum_le.trans (hilbert_inequality_zero_indexed hp hq hpq ha'0 hb'0 ha hb)

/-- `Real.HolderConjugate` wrapper for `hilbert_inequality`. -/
theorem hilbert_inequality_of_holderConjugate
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {a b : ℕ → ℝ} (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (hb0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ b n)
    (ha : Memℓp (fun m : ℕ ↦ a (m + 1)) (ENNReal.ofReal p))
    (hb : Memℓp (fun n : ℕ ↦ b (n + 1)) (ENNReal.ofReal q)) :
    (∑' m : ℕ, ∑' n : ℕ, a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) ≤
      (Real.pi / Real.sin (Real.pi / p)) *
        (∑' m : ℕ, a (m + 1) ^ p) ^ (1 / p) *
        (∑' n : ℕ, b (n + 1) ^ q) ^ (1 / q) :=
  hilbert_inequality hpq.lt hpq.symm.lt
    (by simpa only [one_div] using hpq.inv_add_inv_eq_one) ha0 hb0 ha hb

/-! ### Section 4: Classical Hilbert operator on $\ell^p$ and concrete $\ell^2$ instantiation -/

/-- For every $1 < p < \infty$, `classicalHilbertMatrix` induces a bounded linear operator on
$\ell^p$ with operator norm at most $\mathcal{N}_p^{\mathrm{volume}} = \frac{\pi}{\sin(\pi / p)}$.
-/
theorem isBoundedLpMatrixOp_classicalHilbertMatrix
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    ∃ h : IsBoundedLpMatrixOp classicalHilbertMatrix p,
      ‖lpMatrixOp classicalHilbertMatrix p h‖ ≤ generalizedHilbertNorm MeasureTheory.volume p := by
  have hpr1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop
  refine isBoundedLpMatrixOp_of_nonneg classicalHilbertMatrix_nonneg
    (generalizedHilbertNorm_nonneg MeasureTheory.volume p) ?_
  intro c hc0
  let cf : ℕ → ℝ := fun k ↦ c k
  have hcf_mem : Memℓp cf (ENNReal.ofReal p.toReal) := by
    rw [hp_eq]
    exact lp.memℓp c
  have hrow_bound := tsum_rpow_classicalHilbertMatrix_row_le hpr1 hc0 hcf_mem
  have hrow_top :
      (∑' n : ℕ, (∑' k : ℕ, ENNReal.ofReal (classicalHilbertMatrix k n * cf k)) ^ p.toReal) ≠ ⊤ :=
    fun htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hpr0)] at hrow_bound
      exact ENNReal.ofReal_lt_top.not_ge hrow_bound
  have hsum_row : ∀ n : ℕ, Summable (fun k : ℕ ↦ classicalHilbertMatrix n k * c k) := by
    intro n
    have hkn :
        (fun k : ℕ ↦ classicalHilbertMatrix n k * c k) =
          fun k : ℕ ↦ classicalHilbertMatrix k n * cf k := by
      ext k
      rw [classicalHilbertMatrix_symm]
    rw [hkn]
    refine summable_of_tsum_ofReal_ne_top
      (fun k ↦ mul_nonneg (classicalHilbertMatrix_nonneg k n) (hc0 k)) ?_
    intro htop
    apply hrow_top
    rw [← top_le_iff, ← ENNReal.top_rpow_of_pos hpr0, ← htop]
    exact le_tsum
      (fun n ↦ (∑' k : ℕ, ENNReal.ofReal (classicalHilbertMatrix k n * cf k)) ^ p.toReal) n
  have hd0 : ∀ n : ℕ, 0 ≤ ∑' k : ℕ, classicalHilbertMatrix n k * c k :=
    fun n ↦ tsum_nonneg fun k ↦ mul_nonneg (classicalHilbertMatrix_nonneg n k) (hc0 k)
  have htsum_eq :
      ∀ n : ℕ,
        ENNReal.ofReal (∑' k : ℕ, classicalHilbertMatrix n k * c k) =
          ∑' k : ℕ, ENNReal.ofReal (classicalHilbertMatrix k n * cf k) := by
    intro n
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (classicalHilbertMatrix_nonneg n k) (hc0 k)) (hsum_row n)]
    exact tsum_congr fun k ↦ by rw [classicalHilbertMatrix_symm]
  have hd_sum_pr :
      Summable (fun n : ℕ ↦ (∑' k : ℕ, classicalHilbertMatrix n k * c k) ^ p.toReal) := by
    refine summable_of_tsum_ofReal_ne_top (fun n ↦ Real.rpow_nonneg (hd0 n) p.toReal) ?_
    have heq :
        (∑' n : ℕ, ENNReal.ofReal ((∑' k : ℕ, classicalHilbertMatrix n k * c k) ^ p.toReal)) =
          ∑' n : ℕ,
            (∑' k : ℕ, ENNReal.ofReal (classicalHilbertMatrix k n * cf k)) ^ p.toReal := by
      refine tsum_congr fun n ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (hd0 n) hpr0.le, htsum_eq n]
    rwa [heq]
  have hd_mem : Memℓp (fun n : ℕ ↦ ∑' k : ℕ, classicalHilbertMatrix n k * c k) p := by
    refine memℓp_gen ?_
    simpa only [Real.norm_of_nonneg (hd0 _)] using hd_sum_pr
  refine ⟨hsum_row, hd_mem, ?_⟩
  let d : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun n : ℕ ↦ ∑' k : ℕ, classicalHilbertMatrix n k * c k, hd_mem⟩
  change ‖d‖ ≤ generalizedHilbertNorm MeasureTheory.volume p * ‖c‖
  rw [lp.norm_eq_tsum_rpow hpr0, lp.norm_eq_tsum_rpow hpr0,
    generalizedHilbertNorm_volume_eq_of_one_lt hp1 hptop]
  have hc_norm_eq :
      (∑' m : ℕ, ‖c m‖ ^ p.toReal) = ∑' m : ℕ, cf m ^ p.toReal :=
    tsum_congr fun m ↦ by rw [Real.norm_of_nonneg (hc0 m)]
  have hd_norm_eq :
      (∑' n : ℕ, ‖d n‖ ^ p.toReal) =
        ∑' n : ℕ, (∑' k : ℕ, classicalHilbertMatrix n k * c k) ^ p.toReal :=
    tsum_congr fun n ↦ by rw [Real.norm_of_nonneg (hd0 n)]
  rw [hc_norm_eq, hd_norm_eq]
  have hlhs_ofReal :
      ENNReal.ofReal
          ((∑' n : ℕ, (∑' k : ℕ, classicalHilbertMatrix n k * c k) ^ p.toReal) ^
            (1 / p.toReal)) =
        (∑' n : ℕ, (∑' k : ℕ, ENNReal.ofReal (classicalHilbertMatrix k n * cf k)) ^ p.toReal) ^
          (1 / p.toReal) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg
      (tsum_nonneg fun n ↦ Real.rpow_nonneg (hd0 n) p.toReal) (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (hd0 n) p.toReal) hd_sum_pr]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (hd0 n) hpr0.le, htsum_eq n]
  rw [← hlhs_ofReal] at hrow_bound
  have hrhs_nonneg :
      0 ≤ (Real.pi / Real.sin (Real.pi / p.toReal)) *
        (∑' m : ℕ, cf m ^ p.toReal) ^ (1 / p.toReal) :=
    mul_nonneg (pi_div_sin_pi_div_pos hpr1).le
      (Real.rpow_nonneg (tsum_nonneg fun m ↦ Real.rpow_nonneg (hc0 m) p.toReal) _)
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).1 hrow_bound

/-- For every $1 < p < \infty$, `classicalHilbertMatrix` induces a bounded linear operator on
$\ell^p$. -/
theorem isBoundedLpMatrixOp_classicalHilbertMatrix_of_one_lt
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    IsBoundedLpMatrixOp classicalHilbertMatrix p :=
  (isBoundedLpMatrixOp_classicalHilbertMatrix hp1 hptop).1

/-- For $1 \le p \le \infty$, `classicalHilbertMatrix` induces a bounded linear operator on $\ell^p$
if and only if $1 < p < \infty$. -/
theorem isBoundedLpMatrixOp_classicalHilbertMatrix_iff
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp classicalHilbertMatrix p ↔ 1 < p ∧ p ≠ ⊤ := by
  rw [← generalizedHilbertMatrix_volume_eq_classicalHilbertMatrix,
    isBoundedLpMatrixOp_generalizedHilbertMatrix_iff
      volume_unitInterval_singleton_zero volume_unitInterval_singleton_one p]
  refine ⟨fun hlt ↦ ⟨?_, ?_⟩, fun ⟨hp1, hptop⟩ ↦
    generalizedHilbertNormENNReal_volume_lt_top_of_one_lt hp1 hptop⟩
  · have hp_ge : 1 ≤ p := Fact.out
    rcases hp_ge.eq_or_lt with rfl | hp1
    · rw [generalizedHilbertNormENNReal_volume_one] at hlt
      exact absurd hlt (lt_irrefl ⊤)
    · exact hp1
  · rintro rfl
    rw [generalizedHilbertNormENNReal_volume_top] at hlt
    exact lt_irrefl ⊤ hlt

/-- Exact $\ell^p$ operator norm of `classicalHilbertMatrix`: for every $1 < p < \infty$, the
induced continuous linear operator on $\ell^p$ has operator norm $\frac{\pi}{\sin(\pi / p)}$. -/
theorem norm_lpMatrixOp_classicalHilbertMatrix
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    (h : IsBoundedLpMatrixOp classicalHilbertMatrix p) :
    ‖lpMatrixOp classicalHilbertMatrix p h‖ = Real.pi / Real.sin (Real.pi / p.toReal) := by
  have hnorm :
      ∀ (A : ℕ → ℕ → ℝ), generalizedHilbertMatrix MeasureTheory.volume = A →
        ∀ (hA : IsBoundedLpMatrixOp A p),
          ‖lpMatrixOp A p hA‖ = generalizedHilbertNorm MeasureTheory.volume p := by
    rintro _ rfl hA
    exact norm_lpMatrixOp_generalizedHilbertMatrix
      volume_unitInterval_singleton_zero volume_unitInterval_singleton_one p hA
  rw [hnorm classicalHilbertMatrix generalizedHilbertMatrix_volume_eq_classicalHilbertMatrix h,
    generalizedHilbertNorm_volume_eq_of_one_lt hp1 hptop]

/-- Exact $\ell^2$ operator norm of `classicalHilbertMatrix`: the classical Hilbert operator on
$\ell^2$ has operator norm $\pi$. -/
theorem norm_lpMatrixOp_classicalHilbertMatrix_two :
    ‖lpMatrixOp classicalHilbertMatrix 2
      (isBoundedLpMatrixOp_classicalHilbertMatrix_of_one_lt ENNReal.one_lt_two (by simp))‖ =
      Real.pi := by
  rw [norm_lpMatrixOp_classicalHilbertMatrix ENNReal.one_lt_two (by simp),
    ENNReal.toReal_ofNat, Real.sin_pi_div_two, div_one]

/-- Hilbert's original $p = q = 2$ sharp $0$-indexed inequality with sharp constant $\pi$. -/
theorem hilbert_inequality_l2_zero_indexed
    {a b : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Memℓp a 2) (hb : Memℓp b 2) :
    (∑' m : ℕ, ∑' n : ℕ, a m * b n / ((m : ℝ) + (n : ℝ) + 1)) ≤
      Real.pi * (∑' m : ℕ, a m ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∑' n : ℕ, b n ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have ha' : Memℓp a (ENNReal.ofReal 2) := by simpa using ha
  have hb' : Memℓp b (ENNReal.ofReal 2) := by simpa using hb
  have h := hilbert_inequality_zero_indexed one_lt_two one_lt_two (by norm_num) ha0 hb0 ha' hb'
  simpa only [Real.sin_pi_div_two, div_one] using h

/-- Hilbert's original $p = q = 2$ classical $1$-indexed inequality with constant $\pi$. -/
theorem hilbert_inequality_l2
    {a b : ℕ → ℝ} (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (hb0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ b n)
    (ha : Memℓp (fun m : ℕ ↦ a (m + 1)) 2) (hb : Memℓp (fun n : ℕ ↦ b (n + 1)) 2) :
    (∑' m : ℕ, ∑' n : ℕ, a (m + 1) * b (n + 1) / (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) ≤
      Real.pi * (∑' m : ℕ, a (m + 1) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∑' n : ℕ, b (n + 1) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have ha' : Memℓp (fun m : ℕ ↦ a (m + 1)) (ENNReal.ofReal 2) := by simpa using ha
  have hb' : Memℓp (fun n : ℕ ↦ b (n + 1)) (ENNReal.ofReal 2) := by simpa using hb
  have h := hilbert_inequality one_lt_two one_lt_two (by norm_num) ha0 hb0 ha' hb'
  simpa only [Real.sin_pi_div_two, div_one] using h

/-- Non-vacuity witness: the non-finitely-supported harmonic sequence $m \mapsto (m + 1)^{-1}$
belongs to $\ell^2$. -/
theorem memℓp_inv_nat_add_one_two :
    Memℓp (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) 2 := by
  refine memℓp_gen ?_
  have hsum : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1 (f := fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)).2
      (Real.summable_nat_pow_inv.2 one_lt_two)
  refine hsum.congr fun m ↦ ?_
  have hm : 0 < (m : ℝ) + 1 := by positivity
  simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (inv_nonneg.2 hm.le), Real.rpow_two,
    Nat.cast_add, Nat.cast_one, inv_pow]

/-- The harmonic witness $m \mapsto (m + 1)^{-1}$ has infinite support (it is nonzero at every
index). -/
theorem infinite_support_inv_nat_add_one :
    (Function.support (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹)).Infinite := by
  have hsupp : Function.support (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) = Set.univ := by
    ext m
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    positivity
  rw [hsupp]
  exact Set.infinite_univ

/-- Concrete instantiation of `hilbert_inequality_zero_indexed` at $p = q = 2$ on the
non-finitely-supported sequence $a_m = b_m = (m + 1)^{-1} \in \ell^2$, confirming joint
satisfiability of all hypotheses on an infinite-support $\ell^2$ sequence. -/
theorem hilbert_inequality_zero_indexed_harmonic :
    (∑' m : ℕ, ∑' n : ℕ,
        (((m : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹) / ((m : ℝ) + (n : ℝ) + 1)) ≤
      Real.pi * (∑' m : ℕ, (((m : ℝ) + 1)⁻¹) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∑' n : ℕ, (((n : ℝ) + 1)⁻¹) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
  hilbert_inequality_l2_zero_indexed
    (fun m ↦ by positivity) (fun n ↦ by positivity)
    memℓp_inv_nat_add_one_two memℓp_inv_nat_add_one_two

/-- Concrete instantiation of `hilbert_inequality` ($1$-indexed) at $p = q = 2$ on $a_m = b_m =
m^{-1}$ ($m \ge 1$), confirming joint satisfiability of all hypotheses on a non-finitely-supported
sequence. -/
theorem hilbert_inequality_harmonic :
    (∑' m : ℕ, ∑' n : ℕ,
        ((((m + 1 : ℕ) : ℝ))⁻¹ * (((n + 1 : ℕ) : ℝ))⁻¹) /
          (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) ≤
      Real.pi * (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ))⁻¹) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∑' n : ℕ, ((((n + 1 : ℕ) : ℝ))⁻¹) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have hmem : Memℓp (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) 2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using memℓp_inv_nat_add_one_two
  exact hilbert_inequality_l2 (a := fun m : ℕ ↦ (m : ℝ)⁻¹) (b := fun n : ℕ ↦ (n : ℝ)⁻¹)
    (fun m _ ↦ by positivity) (fun n _ ↦ by positivity) hmem hmem

end Papers.arxiv_2206_05469
