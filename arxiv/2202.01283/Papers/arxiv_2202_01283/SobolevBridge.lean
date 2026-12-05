module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import Papers.arxiv_2202_01283.Defs

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Periodic Sobolev Bridge and Weighted `L²(ω_α)` Projection Bounds

Provides the real-valued synthesis bridge between `PeriodicBox.PeriodicBoxSobolev` on `[0, 1]^d`
and the multivariate Jacobi `L²([0, 1]^d, ω_α)` framework of BenSaber, Dabo-Niang, and Karoui
(`arXiv:2202.01283v1`, `\eqref{Eq3.19}`), together with integrability, linearity, Cauchy–Schwarz,
triangle inequality, `L²`-contraction, and Christoffel supremum bounds for `jacobiProj`.

## Main declarations

* Real periodic Sobolev evaluation on `[0, 1]^d`: `unitLen`, `zeroVec`, `toUnitBox`,
  `realBoxEval`, `eval_toUnitBox_im_eq_zero`, `eval_toUnitBox_eq_realBoxEval`,
  `continuous_realBoxEval`, `realBoxEval_add`, `realBoxEval_smul`.
* Weighted `L²` integrability and projection bounds: `integrable_omegaWeight`,
  `integrable_continuousOn_mul_omegaWeight`, `integrable_complex_mul_omegaWeight`,
  `integrableOn_mul_tensorWeight`, `integral_unitCube_tensorWeight`, `jacobiWeightedNorm_le_of_sup`,
  `jacobiWeightedInner_le_mul_norm`, `jacobiWeightedNorm_add_le`, `jacobiProj_add`,
  `jacobiProj_smul`, `continuous_jacobiProj`, `jacobiWeightedNorm_sub_jacobiProj_le`,
  `abs_jacobiProj_le_of_sup`.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* `\eqref{Eq3.19}`: `unitLen`, `zeroVec`, `toUnitBox`, `realBoxEval`,
  `eval_toUnitBox_eq_realBoxEval`.

## Formalization Notes

None in this bridge module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set

namespace Papers.arxiv_2202_01283

/-! ### 1. Real-Valued Periodic Sobolev Functions on `[0, 1]^d` (`\eqref{Eq3.19}`) -/

/-- Unit side-length vector `(1, ..., 1) ∈ ℝ^d` for `[0, 1]^d`. -/
def unitLen (d : ℕ) : Fin d → ℝ := fun _ ↦ 1

theorem unitLen_def (d : ℕ) : unitLen d = fun _ ↦ 1 := by rfl

/-- Coordinate evaluation of `unitLen d`. -/
@[simp]
lemma unitLen_apply (d : ℕ) (j : Fin d) : unitLen d j = 1 := by rfl

/-- Zero lower-endpoint vector `(0, ..., 0) ∈ ℝ^d` for `[0, 1]^d`. -/
def zeroVec (d : ℕ) : Fin d → ℝ := fun _ ↦ 0

theorem zeroVec_def (d : ℕ) : zeroVec d = fun _ ↦ 0 := by rfl

/-- Coordinate evaluation of `zeroVec d`. -/
@[simp]
lemma zeroVec_apply (d : ℕ) (j : Fin d) : zeroVec d j = 0 := by rfl

private lemma unitLen_sub_zeroVec (d : ℕ) :
    (fun j : Fin d ↦ unitLen d j - zeroVec d j) = unitLen d := by
  ext j; simp

/-- Isometric side-length transport from `unitLen d` to `fun j ↦ unitLen d j - zeroVec d j`. -/
def toUnitBox {d : ℕ} {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s) :
    PeriodicBox.PeriodicBoxSobolev (fun j ↦ unitLen d j - zeroVec d j) s where
  coeff := u.coeff
  memℓp := by rw [unitLen_sub_zeroVec]; exact u.memℓp

theorem toUnitBox_def {d : ℕ} {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s) :
    (toUnitBox u).coeff = u.coeff := by rfl

/-- Fourier coefficient preservation under `toUnitBox`. -/
@[simp]
lemma toUnitBox_coeff {d : ℕ} {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s)
    (k : Fin d → ℤ) : (toUnitBox u).coeff k = u.coeff k := by rfl

/-- Sobolev norm preservation under `toUnitBox`. -/
@[simp]
lemma norm_toUnitBox {d : ℕ} {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s) :
    ‖toUnitBox u‖ = ‖u‖ := by
  have hsq : ‖toUnitBox u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PeriodicBox.norm_sq_eq_tsum, PeriodicBox.norm_sq_eq_tsum]
    simp_rw [toUnitBox_coeff]; rw [unitLen_sub_zeroVec]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Real-valued pointwise synthesis on `ℝ^d` of a periodic Sobolev element on `[0, 1]^d`. -/
def realBoxEval {d : ℕ} {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s)
    (x : Fin d → ℝ) : ℝ :=
  (PeriodicBox.eval (zeroVec d) (unitLen d) (toUnitBox u) x).re

theorem realBoxEval_def {d : ℕ} {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s)
    (x : Fin d → ℝ) :
    realBoxEval u x = (PeriodicBox.eval (zeroVec d) (unitLen d) (toUnitBox u) x).re := by rfl

/-- When `PeriodicBox.conj u = u`, the Fourier synthesis of `u` has zero imaginary part. -/
theorem eval_toUnitBox_im_eq_zero {d : ℕ} {s : ℝ}
    {u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s} (hu : PeriodicBox.conj u = u)
    (x : Fin d → ℝ) :
    (PeriodicBox.eval (zeroVec d) (unitLen d) (toUnitBox u) x).im = 0 := by
  have hconj : PeriodicBox.conj (toUnitBox u) = toUnitBox u := by
    ext k; rw [PeriodicBox.conj_coeff, toUnitBox_coeff, ← PeriodicBox.conj_coeff, hu,
      toUnitBox_coeff]
  have hev := PeriodicBox.eval_conj (zeroVec d) (unitLen d) (toUnitBox u) x
  rw [hconj] at hev
  exact Complex.conj_eq_iff_im.mp hev.symm

/-- When `PeriodicBox.conj u = u`, the complex Fourier synthesis equals `(realBoxEval u x : ℂ)`. -/
theorem eval_toUnitBox_eq_realBoxEval {d : ℕ} {s : ℝ}
    {u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s} (hu : PeriodicBox.conj u = u)
    (x : Fin d → ℝ) :
    PeriodicBox.eval (zeroVec d) (unitLen d) (toUnitBox u) x = (realBoxEval u x : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using eval_toUnitBox_im_eq_zero hu x

/-- Continuity of `realBoxEval u` above the Sobolev embedding threshold `s > d / 2`. -/
lemma continuous_realBoxEval {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s) :
    Continuous (realBoxEval u) :=
  Complex.continuous_re.comp
    (PeriodicBox.continuous_eval (zeroVec d) (unitLen d) hs (toUnitBox u))

/-- Additivity of `realBoxEval` above the Sobolev embedding threshold `s > d / 2`. -/
lemma realBoxEval_add {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev (unitLen d) s) (x : Fin d → ℝ) :
    realBoxEval (u + v) x = realBoxEval u x + realBoxEval v x := by
  have htu : toUnitBox (u + v) = toUnitBox u + toUnitBox v := by ext k; rfl
  rw [realBoxEval_def, htu, PeriodicBox.eval_add (zeroVec d) (unitLen d) hs, Complex.add_re]
  rfl

/-- Real scalar homogeneity of `realBoxEval`. -/
lemma realBoxEval_smul {d : ℕ} {s : ℝ} (c : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) s) (x : Fin d → ℝ) :
    realBoxEval ((c : ℂ) • u) x = c * realBoxEval u x := by
  have htu : toUnitBox ((c : ℂ) • u) = (c : ℂ) • toUnitBox u := by ext k; rfl
  rw [realBoxEval_def, htu, PeriodicBox.eval_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-! ### 2. Weighted `L²(ω_α)` Geometry and Projection Bounds -/

/-- Integrability of the univariate symmetric Jacobi weight `omegaWeight α` on `[0, 1]`. -/
lemma integrable_omegaWeight {α : ℝ} (hα : -1 < α) :
    Integrable (omegaWeight α) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have ha : 0 < α + 1 := by linarith
  refine (integrableOn_Icc_betaWeight_mul (f := fun _ ↦ (1 : ℝ)) ha ha
    continuousOn_const).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [omegaWeight_def, add_sub_cancel_right, mul_one]

/-- Integrability of `g * omegaWeight α` on `[0, 1]` for any `ContinuousOn` function `g`. -/
lemma integrable_continuousOn_mul_omegaWeight {α : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Integrable (fun t ↦ g t * omegaWeight α t) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have ha : 0 < α + 1 := by linarith
  refine (integrableOn_Icc_betaWeight_mul ha ha hg).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [omegaWeight_def, add_sub_cancel_right]; ring

/-- Integrability of complex-valued `g * omegaWeight α` on `[0, 1]` for `ContinuousOn` `g`. -/
lemma integrable_complex_mul_omegaWeight {α : ℝ} (hα : -1 < α) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Integrable (fun t ↦ g t * ((omegaWeight α t : ℝ) : ℂ))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hw := integrable_omegaWeight hα
  refine (hw.const_mul (max M 0)).mono'
    ((hg.aestronglyMeasurable measurableSet_Icc).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (omegaWeight_nonneg ht.1 ht.2)]
  exact mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left _ _))
    (omegaWeight_nonneg ht.1 ht.2)

/-- Integrability of `g * tensorWeight d α` on `[0, 1]^d` for `ContinuousOn` `g`. -/
lemma integrableOn_mul_tensorWeight {d : ℕ} {α : ℝ} (hα : -1 < α)
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g (unitCube d)) :
    IntegrableOn (fun x ↦ g x * tensorWeight d α x) (unitCube d) volume := by
  have hcomp : IsCompact (unitCube d) := by
    rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg
  rw [IntegrableOn, unitCube_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  have hdom : Integrable (tensorWeight d α)
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have heq : tensorWeight d α = fun x : Fin d → ℝ ↦ ∏ j : Fin d, omegaWeight α (x j) := by
      ext x; simp [tensorWeight_def]
    rw [heq]
    exact Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) ↦ omegaWeight α t)
      (μ := fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) fun _ ↦
        integrable_omegaWeight hα
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)),
      x ∈ unitCube d := by
    rw [unitCube_def, ← MeasureTheory.Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have hg_meas : AEStronglyMeasurable g
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [← MeasureTheory.Measure.restrict_pi_pi, ← MeasureTheory.volume_pi, ← unitCube_def]
    exact hg.aestronglyMeasurable (measurableSet_unitCube d)
  refine (hdom.const_mul (max M 0)).mono' (hg_meas.mul hdom.aestronglyMeasurable) ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tensorWeight_nonneg hx)]
  exact mul_le_mul_of_nonneg_right
    ((Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left M 0)) (tensorWeight_nonneg hx)

private lemma tensorJacobiBasis_zero (d : ℕ) {α : ℝ} (hα : -1 < α) (x : Fin d → ℝ) :
    tensorJacobiBasis d α 0 x = (Real.sqrt (gammaConst d α))⁻¹ := by
  have ha : 0 < α + 1 := by linarith
  have hb := (ProbabilityTheory.beta_pos ha ha).le
  have h0 : shiftedJacobiNormSq (α + 1) (α + 1) 0 = ProbabilityTheory.beta (α + 1) (α + 1) := by
    simp [shiftedJacobiNormSq_def, ProbabilityTheory.beta]
  rw [tensorJacobiBasis_def]
  simp_rw [show ∀ j : Fin d, normShiftedJacobi α ((0 : Fin d → ℕ) j) (x j) =
      (Real.sqrt (ProbabilityTheory.beta (α + 1) (α + 1)))⁻¹ from
    fun _ ↦ by simp [normShiftedJacobi_def, h0, one_div],
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, gammaConst_def]
  congr 1; exact (Real.sqrt_eq_iff_eq_sq (pow_nonneg hb d) (pow_nonneg (Real.sqrt_nonneg _) d)).mpr
    (by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hb]) |>.symm

/-- Total integral of `tensorWeight d α` over `unitCube d` equals `gammaConst d α`. -/
lemma integral_unitCube_tensorWeight (d : ℕ) {α : ℝ} (hα : -1 < α) :
    ∫ x in unitCube d, tensorWeight d α x = gammaConst d α := by
  have horth := jacobiWeightedInner_tensorJacobiBasis (d := d) hα 0 0
  simp only [↓reduceIte, jacobiWeightedInner_def, tensorJacobiBasis_zero d hα] at horth
  rw [show (∫ x in unitCube d, (Real.sqrt (gammaConst d α))⁻¹ * (Real.sqrt (gammaConst d α))⁻¹ *
      tensorWeight d α x) = (gammaConst d α)⁻¹ * ∫ x in unitCube d, tensorWeight d α x by
    rw [← integral_const_mul]; congr 1; ext
    rw [← mul_inv, Real.mul_self_sqrt (gammaConst_pos d hα).le]] at horth
  field_simp [(gammaConst_pos d hα).ne'] at horth; linarith

private lemma jacobiWeightedNormSq_le_of_sup {d : ℕ} {α B : ℝ} (hα : -1 < α) (hB : 0 ≤ B)
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g (unitCube d))
    (hbd : ∀ x ∈ unitCube d, |g x| ≤ B) :
    jacobiWeightedNormSq d α g ≤ B ^ 2 * gammaConst d α := by
  rw [jacobiWeightedNormSq_def, ← integral_unitCube_tensorWeight d hα, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_mul_tensorWeight hα (hg.pow 2))
    (integrableOn_mul_tensorWeight hα (continuousOn_const (c := B ^ 2)))
    (measurableSet_unitCube d) fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (tensorWeight_nonneg hx)
  rw [← sq_abs (g x), ← sq_abs B, abs_of_nonneg hB]
  exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2

/-- Weighted `L²(ω_α)` norm bound from a uniform bound on `[0, 1]^d`. -/
lemma jacobiWeightedNorm_le_of_sup {d : ℕ} {α B : ℝ} (hα : -1 < α) (hB : 0 ≤ B)
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g (unitCube d))
    (hbd : ∀ x ∈ unitCube d, |g x| ≤ B) :
    jacobiWeightedNorm d α g ≤ B * Real.sqrt (gammaConst d α) := by
  rw [jacobiWeightedNorm_def, ← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg B)]
  exact Real.sqrt_le_sqrt (jacobiWeightedNormSq_le_of_sup hα hB hg hbd)

/-- Cauchy–Schwarz inequality for `jacobiWeightedInner` on continuous functions on `[0, 1]^d`. -/
lemma jacobiWeightedInner_le_mul_norm {d : ℕ} {α : ℝ} (hα : -1 < α)
    {g₁ g₂ : (Fin d → ℝ) → ℝ} (hg₁ : ContinuousOn g₁ (unitCube d))
    (hg₂ : ContinuousOn g₂ (unitCube d)) :
    jacobiWeightedInner d α g₁ g₂ ≤ jacobiWeightedNorm d α g₁ * jacobiWeightedNorm d α g₂ := by
  set n₁ := jacobiWeightedNorm d α g₁
  set n₂ := jacobiWeightedNorm d α g₂
  have hn₁ : 0 ≤ n₁ := jacobiWeightedNorm_nonneg d α g₁
  have hn₂ : 0 ≤ n₂ := jacobiWeightedNorm_nonneg d α g₂
  have heps : ∀ ε : ℝ, 0 < ε → jacobiWeightedInner d α g₁ g₂ ≤ (n₁ + ε) * (n₂ + ε) := fun ε hε ↦ by
    set a := n₁ + ε; set b := n₂ + ε
    have ha : 0 < a := by linarith
    have hb : 0 < b := by linarith
    have h1 := (integrableOn_mul_tensorWeight hα
      (g := fun x ↦ g₁ x ^ 2) (hg₁.pow 2)).const_mul (b ^ 2)
    have h12 := (integrableOn_mul_tensorWeight hα
      (g := fun x ↦ g₁ x * g₂ x) (hg₁.mul hg₂)).const_mul (2 * a * b)
    have h2 := (integrableOn_mul_tensorWeight hα
      (g := fun x ↦ g₂ x ^ 2) (hg₂.pow 2)).const_mul (a ^ 2)
    have hnn : 0 ≤ ∫ x in unitCube d, (b * g₁ x - a * g₂ x) ^ 2 * tensorWeight d α x :=
      setIntegral_nonneg (measurableSet_unitCube d) fun x hx ↦
        mul_nonneg (sq_nonneg _) (tensorWeight_nonneg hx)
    have hsplit : ∫ x in unitCube d, (b * g₁ x - a * g₂ x) ^ 2 * tensorWeight d α x =
        b ^ 2 * jacobiWeightedNormSq d α g₁ - 2 * a * b * jacobiWeightedInner d α g₁ g₂ +
          a ^ 2 * jacobiWeightedNormSq d α g₂ := by
      have hexp : (fun x ↦ (b * g₁ x - a * g₂ x) ^ 2 * tensorWeight d α x) =
          fun x ↦ (b ^ 2 * (g₁ x ^ 2 * tensorWeight d α x) -
            2 * a * b * (g₁ x * g₂ x * tensorWeight d α x)) +
            a ^ 2 * (g₂ x ^ 2 * tensorWeight d α x) := by ext x; ring
      rw [hexp, integral_add (f := fun x ↦ b ^ 2 * (g₁ x ^ 2 * tensorWeight d α x) -
          2 * a * b * (g₁ x * g₂ x * tensorWeight d α x))
          (g := fun x ↦ a ^ 2 * (g₂ x ^ 2 * tensorWeight d α x)) (h1.sub h12) h2,
        integral_sub (f := fun x ↦ b ^ 2 * (g₁ x ^ 2 * tensorWeight d α x))
          (g := fun x ↦ 2 * a * b * (g₁ x * g₂ x * tensorWeight d α x)) h1 h12,
        integral_const_mul, integral_const_mul, integral_const_mul,
        ← jacobiWeightedNormSq_def, ← jacobiWeightedInner_def, ← jacobiWeightedNormSq_def]
    rw [hsplit, ← jacobiWeightedNorm_sq, ← jacobiWeightedNorm_sq] at hnn
    have hsq1 : n₁ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hn₁ (by dsimp [a]; linarith) 2
    have hsq2 : n₂ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hn₂ (by dsimp [b]; linarith) 2
    exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg a, sq_nonneg b] :
      2 * a * b * jacobiWeightedInner d α g₁ g₂ ≤ (2 * a * b) * (a * b)) (by positivity)
  by_contra! hgt
  set δ := jacobiWeightedInner d α g₁ g₂ - n₁ * n₂
  set ε := min 1 (δ / (2 * (n₁ + n₂ + 2)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hgt) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε * (2 * (n₁ + n₂ + 2)) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith [heps ε hε]

/-- Triangle inequality for `jacobiWeightedNorm` on continuous functions on `[0, 1]^d`. -/
lemma jacobiWeightedNorm_add_le {d : ℕ} {α : ℝ} (hα : -1 < α)
    {g₁ g₂ : (Fin d → ℝ) → ℝ} (hg₁ : ContinuousOn g₁ (unitCube d))
    (hg₂ : ContinuousOn g₂ (unitCube d)) :
    jacobiWeightedNorm d α (fun x ↦ g₁ x + g₂ x) ≤
      jacobiWeightedNorm d α g₁ + jacobiWeightedNorm d α g₂ := by
  have hnn : 0 ≤ jacobiWeightedNorm d α g₁ + jacobiWeightedNorm d α g₂ :=
    add_nonneg (jacobiWeightedNorm_nonneg d α g₁) (jacobiWeightedNorm_nonneg d α g₂)
  rw [← sq_le_sq₀ (jacobiWeightedNorm_nonneg _ _ _) hnn, jacobiWeightedNorm_sq]
  have hint1 := integrableOn_mul_tensorWeight hα (g := fun x ↦ g₁ x ^ 2) (hg₁.pow 2)
  have hint2 := integrableOn_mul_tensorWeight hα (g := fun x ↦ g₂ x ^ 2) (hg₂.pow 2)
  have hint12 := (integrableOn_mul_tensorWeight hα
    (g := fun x ↦ g₁ x * g₂ x) (hg₁.mul hg₂)).const_mul 2
  have hsplit : jacobiWeightedNormSq d α (fun x ↦ g₁ x + g₂ x) =
      jacobiWeightedNormSq d α g₁ + 2 * jacobiWeightedInner d α g₁ g₂ +
        jacobiWeightedNormSq d α g₂ := by
    have hexp : (fun x ↦ (g₁ x + g₂ x) ^ 2 * tensorWeight d α x) =
        fun x ↦ (g₁ x ^ 2 * tensorWeight d α x + 2 * (g₁ x * g₂ x * tensorWeight d α x)) +
          g₂ x ^ 2 * tensorWeight d α x := by ext x; ring
    rw [jacobiWeightedNormSq_def, hexp,
      integral_add (f := fun x ↦ g₁ x ^ 2 * tensorWeight d α x +
        2 * (g₁ x * g₂ x * tensorWeight d α x))
        (g := fun x ↦ g₂ x ^ 2 * tensorWeight d α x) (Integrable.add hint1 hint12) hint2,
      integral_add (f := fun x ↦ g₁ x ^ 2 * tensorWeight d α x)
        (g := fun x ↦ 2 * (g₁ x * g₂ x * tensorWeight d α x)) hint1 hint12,
      integral_const_mul, ← jacobiWeightedNormSq_def,
      ← jacobiWeightedInner_def, ← jacobiWeightedNormSq_def]
  rw [hsplit, ← jacobiWeightedNorm_sq, ← jacobiWeightedNorm_sq]
  nlinarith [jacobiWeightedInner_le_mul_norm hα hg₁ hg₂]

private lemma jacobiCoeff_add {d : ℕ} {α : ℝ} (hα : -1 < α) {g₁ g₂ : (Fin d → ℝ) → ℝ}
    (hg₁ : ContinuousOn g₁ (unitCube d)) (hg₂ : ContinuousOn g₂ (unitCube d)) (m : Fin d → ℕ) :
    jacobiCoeff d α (fun x ↦ g₁ x + g₂ x) m = jacobiCoeff d α g₁ m + jacobiCoeff d α g₂ m := by
  have hcont : ContinuousOn (tensorJacobiBasis d α m) (unitCube d) :=
    (continuous_tensorJacobiBasis d α m).continuousOn
  have h1 := integrableOn_mul_tensorWeight hα (hg₁.mul hcont)
  have h2 := integrableOn_mul_tensorWeight hα (hg₂.mul hcont)
  rw [jacobiCoeff_def, jacobiCoeff_def, jacobiCoeff_def, jacobiWeightedInner_def,
    jacobiWeightedInner_def, jacobiWeightedInner_def,
    show (fun x ↦ (g₁ x + g₂ x) * tensorJacobiBasis d α m x * tensorWeight d α x) =
      fun x ↦ (g₁ * tensorJacobiBasis d α m) x * tensorWeight d α x +
        (g₂ * tensorJacobiBasis d α m) x * tensorWeight d α x by ext; simp; ring,
    integral_add h1 h2]
  rfl

/-- Additivity of `jacobiProj d α N` on continuous functions on `[0, 1]^d`. -/
lemma jacobiProj_add {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ) {g₁ g₂ : (Fin d → ℝ) → ℝ}
    (hg₁ : ContinuousOn g₁ (unitCube d)) (hg₂ : ContinuousOn g₂ (unitCube d)) (x : Fin d → ℝ) :
    jacobiProj d α N (fun y ↦ g₁ y + g₂ y) x = jacobiProj d α N g₁ x + jacobiProj d α N g₂ x := by
  simp only [jacobiProj_def, jacobiCoeff_add hα hg₁ hg₂, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `jacobiProj d α N`. -/
lemma jacobiProj_smul {d : ℕ} (α : ℝ) (N : ℕ) (c : ℝ) (g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    jacobiProj d α N (fun y ↦ c * g y) x = c * jacobiProj d α N g x := by
  simp only [jacobiProj_def, jacobiCoeff_def, jacobiWeightedInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpull : (fun y ↦ c * g y * tensorJacobiBasis d α (fun j ↦ (m j).val) y *
      tensorWeight d α y) =
      fun y ↦ c * (g y * tensorJacobiBasis d α (fun j ↦ (m j).val) y * tensorWeight d α y) := by
    ext y; ring
  rw [hpull, integral_const_mul, mul_assoc]

/-- Continuity of the polynomial projection `jacobiProj d α N g`. -/
lemma continuous_jacobiProj {d : ℕ} (α : ℝ) (N : ℕ) (g : (Fin d → ℝ) → ℝ) :
    Continuous (jacobiProj d α N g) := by
  rw [show jacobiProj d α N g = fun x ↦ ∑ m : Fin d → Fin (N + 1),
    jacobiCoeff d α g (fun j ↦ (m j).val) * tensorJacobiBasis d α (fun j ↦ (m j).val) x from
      funext (jacobiProj_def d α N g)]
  fun_prop

private lemma jacobiWeightedNormSq_sub_jacobiProj {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g (unitCube d)) :
    jacobiWeightedNormSq d α (fun x ↦ g x - jacobiProj d α N g x) =
      jacobiWeightedNormSq d α g -
        ∑ m : Fin d → Fin (N + 1), (jacobiCoeff d α g (fun j ↦ (m j).val)) ^ 2 := by
  have hp_cont := continuous_jacobiProj α N g
  have hint_g2 := integrableOn_mul_tensorWeight hα (hg.pow 2)
  have hint_p2 := integrableOn_mul_tensorWeight hα (hp_cont.continuousOn.pow 2)
  have hint_gp := (integrableOn_mul_tensorWeight hα (hg.mul hp_cont.continuousOn)).const_mul 2
  have hcross : ∫ x in unitCube d, (g * jacobiProj d α N g) x * tensorWeight d α x =
      ∑ m : Fin d → Fin (N + 1), (jacobiCoeff d α g (fun j ↦ (m j).val)) ^ 2 := by
    have hsum : (fun x ↦ (g * jacobiProj d α N g) x * tensorWeight d α x) =
        fun x ↦ ∑ m : Fin d → Fin (N + 1), jacobiCoeff d α g (fun j ↦ (m j).val) *
          (g x * tensorJacobiBasis d α (fun j ↦ (m j).val) x * tensorWeight d α x) := by
      ext x; simp only [Pi.mul_apply]; rw [jacobiProj_def, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hint_m : ∀ m : Fin d → Fin (N + 1),
        IntegrableOn (fun x ↦ jacobiCoeff d α g (fun j ↦ (m j).val) *
          (g x * tensorJacobiBasis d α (fun j ↦ (m j).val) x * tensorWeight d α x))
          (unitCube d) volume := fun m ↦
      (integrableOn_mul_tensorWeight hα
        (hg.mul (continuous_tensorJacobiBasis d α (fun j ↦ (m j).val)).continuousOn)).const_mul _
    rw [hsum, integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, ← jacobiWeightedInner_def, ← jacobiCoeff_def, sq]
  have hexp : (fun x ↦ (g x - jacobiProj d α N g x) ^ 2 * tensorWeight d α x) =
      fun x ↦ ((g ^ 2) x * tensorWeight d α x -
        2 * ((g * jacobiProj d α N g) x * tensorWeight d α x)) +
        (jacobiProj d α N g ^ 2) x * tensorWeight d α x := by ext x; simp; ring
  rw [jacobiWeightedNormSq_def, hexp,
    integral_add (f := fun x ↦ (g ^ 2) x * tensorWeight d α x -
      2 * ((g * jacobiProj d α N g) x * tensorWeight d α x))
      (g := fun x ↦ (jacobiProj d α N g ^ 2) x * tensorWeight d α x) (hint_g2.sub hint_gp) hint_p2,
    integral_sub (f := fun x ↦ (g ^ 2) x * tensorWeight d α x)
      (g := fun x ↦ 2 * ((g * jacobiProj d α N g) x * tensorWeight d α x)) hint_g2 hint_gp,
    integral_const_mul, hcross,
    show ∫ x in unitCube d, (g ^ 2) x * tensorWeight d α x = jacobiWeightedNormSq d α g by
      simp only [Pi.pow_apply, jacobiWeightedNormSq_def],
    show ∫ x in unitCube d, (jacobiProj d α N g ^ 2) x * tensorWeight d α x =
      jacobiWeightedNormSq d α (jacobiProj d α N g) by
      simp only [Pi.pow_apply, jacobiWeightedNormSq_def],
    jacobiWeightedNormSq_jacobiProj hα N g]
  ring

/-- `L²(ω_α)` contraction `‖g - π_N g‖_α ≤ ‖g‖_α` for continuous functions on `[0, 1]^d`. -/
lemma jacobiWeightedNorm_sub_jacobiProj_le {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g (unitCube d)) :
    jacobiWeightedNorm d α (fun x ↦ g x - jacobiProj d α N g x) ≤ jacobiWeightedNorm d α g := by
  rw [jacobiWeightedNorm_def, jacobiWeightedNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [jacobiWeightedNormSq_sub_jacobiProj hα N hg]
  linarith [Finset.sum_nonneg (s := Finset.univ (α := Fin d → Fin (N + 1)))
    fun m _ ↦ sq_nonneg (jacobiCoeff d α g (fun j ↦ (m j).val))]

private lemma gammaConst_mul_sum_tensorJacobiBasis_sq_le {d : ℕ} {α : ℝ} (hα : -1 / 2 ≤ α)
    (N : ℕ) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    gammaConst d α *
        ∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 ≤
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d := by
  have ha : 0 < α + 1 := by linarith
  have hb := (ProbabilityTheory.beta_pos ha ha).le
  have h1d : ∀ j : Fin d, ProbabilityTheory.beta (α + 1) (α + 1) *
      ∑ k : Fin (N + 1), (normShiftedJacobi α k.val (x j)) ^ 2 ≤
      christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2) := fun j ↦ by
    have hchr := Polynomial.beta_mul_sum_shiftedJacobi_sq_le hα N (mem_unitCube_iff.mp hx j)
    rw [← christoffelConstant_def, ← Fin.sum_univ_eq_sum_range] at hchr
    refine le_trans (le_of_eq ?_) hchr; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [normShiftedJacobi_def, div_pow, Real.sq_sqrt (shiftedJacobiNormSq_pos ha ha k.val).le]
  rw [show gammaConst d α *
      ∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 =
      ∏ j : Fin d, (ProbabilityTheory.beta (α + 1) (α + 1) *
        ∑ k : Fin (N + 1), (normShiftedJacobi α k.val (x j)) ^ 2) by
    rw [gammaConst_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; congr 1; simp_rw [tensorJacobiBasis_def, ← Finset.prod_pow]
    exact (Fintype.prod_sum fun (j : Fin d) (k : Fin (N + 1)) ↦
      (normShiftedJacobi α k.val (x j)) ^ 2).symm]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hb (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    fun j _ ↦ h1d j).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])

/-- Pointwise bound on `|π_N g(x)|` in terms of `sup_{[0,1]^d} |g|` via the Christoffel sum. -/
lemma abs_jacobiProj_le_of_sup {d : ℕ} {α B : ℝ} (hα : -1 / 2 ≤ α) (hB : 0 ≤ B) (N : ℕ)
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g (unitCube d))
    (hbd : ∀ y ∈ unitCube d, |g y| ≤ B) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    |jacobiProj d α N g x| ≤
      Real.sqrt ((christoffelConstant α) ^ d) * ((N : ℝ) + 1) ^ ((d : ℝ) * (α + 1)) * B := by
  have hα_gt : -1 < α := by linarith
  have hgam_pos : 0 < gammaConst d α := gammaConst_pos d hα_gt
  have hcs : (jacobiProj d α N g x) ^ 2 ≤
      (∑ m : Fin d → Fin (N + 1), (jacobiCoeff d α g (fun j ↦ (m j).val)) ^ 2) *
        (∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2) := by
    rw [jacobiProj_def]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hbessel : ∑ m : Fin d → Fin (N + 1), (jacobiCoeff d α g (fun j ↦ (m j).val)) ^ 2 ≤
      B ^ 2 * gammaConst d α := by
    have hsub : 0 ≤ jacobiWeightedNormSq d α (fun y ↦ g y - jacobiProj d α N g y) :=
      jacobiWeightedNormSq_nonneg _
    rw [jacobiWeightedNormSq_sub_jacobiProj hα_gt N hg] at hsub
    linarith [jacobiWeightedNormSq_le_of_sup hα_gt hB hg hbd]
  have hchr' : ∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 ≤
      (gammaConst d α)⁻¹ * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d :=
    (le_inv_mul_iff₀ hgam_pos).mpr (gammaConst_mul_sum_tensorJacobiBasis_sq_le hα N hx)
  have hmul : (jacobiProj d α N g x) ^ 2 ≤
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d * B ^ 2 := by
    refine hcs.trans ?_
    calc _ ≤ (B ^ 2 * gammaConst d α) *
            ((gammaConst d α)⁻¹ * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d) :=
          mul_le_mul hbessel hchr' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = _ := by field_simp [hgam_pos.ne']
  have hrhs_nn : 0 ≤ Real.sqrt ((christoffelConstant α) ^ d) *
      ((N : ℝ) + 1) ^ ((d : ℝ) * (α + 1)) * B := by positivity [christoffelConstant_pos α]
  rw [← sq_le_sq₀ (abs_nonneg _) hrhs_nn, sq_abs]
  refine hmul.trans_eq ?_
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (pow_nonneg (christoffelConstant_pos α).le d),
    ← Real.rpow_natCast (((N : ℝ) + 1) ^ (2 * α + 2)) d, ← Real.rpow_mul hN1.le,
    ← Real.rpow_natCast (((N : ℝ) + 1) ^ ((d : ℝ) * (α + 1))) 2, ← Real.rpow_mul hN1.le]
  congr 2; push_cast; ring_nf

end Papers.arxiv_2202_01283
