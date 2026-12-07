module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2210_01516.CMIProjection
public import Papers.arxiv_2210_01516.Preliminaries

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Section 5 Simulation Models for Conditional Independence Testing

This module formalizes, under standard Lean axioms, the four simulation models from Section 5 of
`arXiv:2210.01516v2`, their Gaussian threshold representation, full-support positivity,
conditional-independence properties, uniform `XOR` projection, default $s = 4$ models, positivity
of `cmiFunctional`, and linear shrinkage invariance.

## Main declarations

* `stdNormCdf`, `bernWeight`: standard normal CDF $\Phi$ and Bernoulli weight on `Fin 2`.
* `modelYToXZ`, `modelXZToY`, `modelXYToZ`, `modelXOR`: parametric simulation PMFs on
  `Fin 2 × Fin 2 × (Fin s → Fin 2)`.
* `modelYToXZDefault`, `modelXZToYDefault`, `modelXYToZDefault`, `modelXORDefault`: default
  $s = 4$ models (`arXiv:2210.01516v2`, lines 450–454, 476) and shrinkage corollaries.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_01516

/-! ### 1. Standard Normal CDF, Bernoulli Weights, and Binary Cross-Product Test -/

section Helpers

/-- Standard normal cumulative distribution function $\Phi(t) = \mathrm{cdf}(N(0, 1))(t)$. -/
def stdNormCdf (t : ℝ) : ℝ := cdf (gaussianReal 0 1) t

/-- Definitional unfolding of `stdNormCdf`. -/
theorem stdNormCdf_def (t : ℝ) : stdNormCdf t = cdf (gaussianReal 0 1) t := by rfl

theorem stdNormCdf_pos (t : ℝ) : 0 < stdNormCdf t :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t
theorem stdNormCdf_lt_one (t : ℝ) : stdNormCdf t < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t
theorem stdNormCdf_neg (t : ℝ) : stdNormCdf (-t) = 1 - stdNormCdf t :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg t
@[simp] theorem stdNormCdf_zero : stdNormCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
theorem strictMono_stdNormCdf : StrictMono stdNormCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Bernoulli probability weight $q^b (1 - q)^{1 - b}$ on `b : Fin 2`. -/
def bernWeight (q : ℝ) (b : Fin 2) : ℝ := if b = 1 then q else 1 - q

/-- Definitional unfolding of `bernWeight`. -/
theorem bernWeight_def (q : ℝ) (b : Fin 2) :
    bernWeight q b = if b = 1 then q else 1 - q := by rfl

@[simp] theorem bernWeight_zero (q : ℝ) : bernWeight q 0 = 1 - q := by simp [bernWeight_def]
@[simp] theorem bernWeight_one (q : ℝ) : bernWeight q 1 = q := by simp [bernWeight_def]

theorem bernWeight_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : Fin 2) : 0 < bernWeight q b := by
  fin_cases b <;> [simpa using sub_pos.mpr hq1; simpa using hq0]
theorem bernWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Fin 2) :
    0 ≤ bernWeight q b := by
  fin_cases b <;> [simpa using sub_nonneg.mpr hq1; simpa using hq0]

theorem sum_bernWeight (q : ℝ) : ∑ b : Fin 2, bernWeight q b = 1 := by
  rw [Fin.sum_univ_two, bernWeight_zero, bernWeight_one]; ring

private lemma bernWeight_stdNormCdf_pos (t : ℝ) (b : Fin 2) : 0 < bernWeight (stdNormCdf t) b :=
  bernWeight_pos (stdNormCdf_pos t) (stdNormCdf_lt_one t) b

private lemma bernWeight_one_sub_stdNormCdf_pos (t : ℝ) (b : Fin 2) :
    0 < bernWeight (1 - stdNormCdf t) b :=
  bernWeight_pos (sub_pos.mpr (stdNormCdf_lt_one t)) (by linarith [stdNormCdf_pos t]) b

private lemma sum_prod_bernWeight {s : ℕ} (q : Fin s → ℝ) :
    ∑ z : Fin s → Fin 2, ∏ i : Fin s, bernWeight (q i) (z i) = 1 := by
  rw [← Fintype.prod_sum fun i b ↦ bernWeight (q i) b]; simp

private lemma sum_binary_cond_eq_one {s : ℕ} (f : Fin 2 → Fin 2 → (Fin s → Fin 2) → ℝ)
    (hf : ∀ x z, ∑ y : Fin 2, f x y z = 1) :
    ∑ w : Fin 2 × Fin 2 × (Fin s → Fin 2), (2⁻¹ : ℝ) ^ (s + 1) * f w.1 w.2.1 w.2.2 = 1 := by
  simp_rw [Fintype.sum_prod_type]
  have hswap (x : Fin 2) :
      ∑ y : Fin 2, ∑ z : Fin s → Fin 2, (2⁻¹ : ℝ) ^ (s + 1) * f x y z =
        ∑ _z : Fin s → Fin 2, (2⁻¹ : ℝ) ^ (s + 1) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.mul_sum, hf x z, mul_one]
  simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (2 : ℝ) * ((2 : ℝ) ^ s * (2⁻¹ : ℝ) ^ (s + 1))
    _ = (2 * 2⁻¹) * ((2 : ℝ) * 2⁻¹) ^ s := by rw [pow_succ, mul_pow]; ring
    _ = 1 := by norm_num

private lemma isCondIndepPMF_cross_prod_eq {𝒵 : Type*} (p : PMF (Fin 2 × Fin 2 × 𝒵))
    (hp : IsCondIndepPMF p) (z : 𝒵) (hz : marginalZ p z ≠ 0) :
    jointProb p 0 0 z * jointProb p 1 1 z = jointProb p 0 1 z * jointProb p 1 0 z := by
  rw [isCondIndepPMF_iff] at hp
  have hxy (x y : Fin 2) : jointProb p x y z * marginalZ p z =
      marginalXZ p x z * marginalYZ p y z := by
    simpa only [jointProb_def, marginalXZ_def, marginalYZ_def, marginalZ_def] using hp x y z
  refine mul_right_cancel₀ (mul_ne_zero hz hz) ?_
  calc (jointProb p 0 0 z * jointProb p 1 1 z) * (marginalZ p z * marginalZ p z)
    _ = (jointProb p 0 0 z * marginalZ p z) * (jointProb p 1 1 z * marginalZ p z) := by ring
    _ = (jointProb p 0 1 z * marginalZ p z) * (jointProb p 1 0 z * marginalZ p z) := by
        rw [hxy 0 0, hxy 1 1, hxy 0 1, hxy 1 0]; ring
    _ = (jointProb p 0 1 z * jointProb p 1 0 z) * (marginalZ p z * marginalZ p z) := by ring

private lemma gaussianReal_Ici_eq_Ioi (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Set.Ici x) = (gaussianReal m v).real (Set.Ioi x) := by
  have hns : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal (μ := m) hv
  rw [← sub_eq_zero, ← measureReal_sdiff Set.Ioi_subset_Ici_self measurableSet_Ioi,
    Set.Ici_sdiff_Ioi, Set.Icc_self]; simp [Measure.real]

private lemma gaussianReal_threshold_eq_stdNormCdf (m a σ : ℝ) (hσ : 0 < σ) (b : Fin 2) :
    (gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩).real
        {t : ℝ | (-1 : ℝ) ^ b.val * t ≤ (-1 : ℝ) ^ b.val * a} =
      if b = 0 then stdNormCdf ((a - m) / σ) else stdNormCdf ((m - a) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun hv0 ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg ((↑) : ℝ≥0 → ℝ) hv0))
  have hs : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · have hset : {t : ℝ | (-1 : ℝ) ^ (0 : Fin 2).val * t ≤ (-1 : ℝ) ^ (0 : Fin 2).val * a} =
        Set.Iic a := by ext t; simp
    change (gaussianReal m v).real _ = _
    rw [hset, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv, hs,
      ← stdNormCdf_def]; simp
  · have hset : {t : ℝ | (-1 : ℝ) ^ (1 : Fin 2).val * t ≤ (-1 : ℝ) ^ (1 : Fin 2).val * a} =
        Set.Ici a := by ext t; simp
    change (gaussianReal m v).real _ = _
    rw [hset, gaussianReal_Ici_eq_Ioi m hv,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hv, hs, ← stdNormCdf_def]; simp

private lemma bernWeight_stdNormCdf_eq_gaussianReal (a σ : ℝ) (hσ : 0 < σ) (y b : Fin 2) :
    bernWeight (stdNormCdf ((2 * (y.val : ℝ) - 1) * a / (2 * σ))) b =
      (gaussianReal ((y.val : ℝ) * a) ⟨σ ^ 2, sq_nonneg σ⟩).real
        {t : ℝ | (-1 : ℝ) ^ b.val * t ≤ (-1 : ℝ) ^ b.val * a / 2} := by
  rw [show {t : ℝ | (-1 : ℝ) ^ b.val * t ≤ (-1 : ℝ) ^ b.val * a / 2} =
      {t : ℝ | (-1 : ℝ) ^ b.val * t ≤ (-1 : ℝ) ^ b.val * (a / 2)} by ext t; simp; ring_nf,
    gaussianReal_threshold_eq_stdNormCdf ((y.val : ℝ) * a) (a / 2) σ hσ b]
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · rw [bernWeight_zero, ← stdNormCdf_neg]; simp only [↓reduceIte]; congr 1
    rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl
    · simp only [Fin.val_zero, Nat.cast_zero]; ring
    · simp only [Fin.val_one, Nat.cast_one]; ring
  · rw [bernWeight_one]; simp only [one_ne_zero, ↓reduceIte]; congr 1
    rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl
    · simp only [Fin.val_zero, Nat.cast_zero]; ring
    · simp only [Fin.val_one, Nat.cast_one]; ring

private lemma bernWeight_one_sub_stdNormCdf_eq_gaussianReal (μ σ : ℝ) (hσ : 0 < σ) (y : Fin 2) :
    bernWeight (1 - stdNormCdf (μ / σ)) y =
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {t : ℝ | (-1 : ℝ) ^ y.val * t ≤ (-1 : ℝ) ^ y.val * μ} := by
  rw [gaussianReal_threshold_eq_stdNormCdf 0 μ σ hσ y]
  rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;> simp [← stdNormCdf_neg, neg_div]

end Helpers

/-! ### 2. Model `'Y to XZ'` -/

section ModelYToXZ

private lemma modelYToXZ_weight_nonneg (s : ℕ) (γ σ : ℝ) (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    0 ≤ (2⁻¹ : ℝ) * bernWeight (stdNormCdf ((2 * (w.2.1.val : ℝ) - 1) / (2 * σ))) w.1 *
      ∏ i : Fin s, bernWeight
        (stdNormCdf ((2 * (w.2.1.val : ℝ) - 1) * γ ^ (i.val + 1) / (2 * σ))) (w.2.2 i) :=
  mul_nonneg (mul_nonneg (by positivity) (bernWeight_stdNormCdf_pos _ _).le)
    (Finset.prod_nonneg fun _ _ ↦ (bernWeight_stdNormCdf_pos _ _).le)

private lemma modelYToXZ_weight_rew {s : ℕ} (γ σ : ℝ) (hσ : 0 < σ)
    (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    (2⁻¹ : ℝ) * (gaussianReal (w.2.1.val : ℝ) ⟨σ ^ 2, sq_nonneg σ⟩).real
          {t : ℝ | (-1 : ℝ) ^ w.1.val * t ≤ (-1 : ℝ) ^ w.1.val / 2} *
        ∏ i : Fin s, (gaussianReal ((w.2.1.val : ℝ) * γ ^ (i.val + 1))
          ⟨σ ^ 2, sq_nonneg σ⟩).real
          {t : ℝ | (-1 : ℝ) ^ (w.2.2 i).val * t ≤
            (-1 : ℝ) ^ (w.2.2 i).val * γ ^ (i.val + 1) / 2} =
      (2⁻¹ : ℝ) * bernWeight (stdNormCdf ((2 * (w.2.1.val : ℝ) - 1) / (2 * σ))) w.1 *
        ∏ i : Fin s, bernWeight
          (stdNormCdf ((2 * (w.2.1.val : ℝ) - 1) * γ ^ (i.val + 1) / (2 * σ))) (w.2.2 i) := by
  have hx := bernWeight_stdNormCdf_eq_gaussianReal 1 σ hσ w.2.1 w.1
  simp only [mul_one] at hx
  rw [← hx]; exact congrArg _ <| Finset.prod_congr rfl fun i _ ↦
    (bernWeight_stdNormCdf_eq_gaussianReal (γ ^ (i.val + 1)) σ hσ w.2.1 (w.2.2 i)).symm

private lemma sum_modelYToXZ_weights_eq_one (s : ℕ) (γ σ : ℝ) (hσ : 0 < σ) :
    ∑ w : Fin 2 × Fin 2 × (Fin s → Fin 2), ENNReal.ofReal ((2⁻¹ : ℝ) *
      (gaussianReal (w.2.1.val : ℝ) ⟨σ ^ 2, sq_nonneg σ⟩).real
        {t : ℝ | (-1 : ℝ) ^ w.1.val * t ≤ (-1 : ℝ) ^ w.1.val / 2} *
      ∏ i : Fin s, (gaussianReal ((w.2.1.val : ℝ) * γ ^ (i.val + 1))
        ⟨σ ^ 2, sq_nonneg σ⟩).real
        {t : ℝ | (-1 : ℝ) ^ (w.2.2 i).val * t ≤
          (-1 : ℝ) ^ (w.2.2 i).val * γ ^ (i.val + 1) / 2}) = 1 := by
  simp_rw [modelYToXZ_weight_rew γ σ hσ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ modelYToXZ_weight_nonneg s γ σ w,
    ← ENNReal.ofReal_one]
  refine congrArg ENNReal.ofReal ?_
  simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_prod_bernWeight, mul_one, sum_bernWeight,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

/-- Simulation model `'Y to XZ'` (`arXiv:2210.01516v2`, Section 5): $Y \sim \mathrm{Bern}(1/2)$,
and conditionally on $Y = y$, $(\tilde{X}, \tilde{Z}_1, \dots, \tilde{Z}_s) \sim
\mathcal{N}_{s+1}(y \gamma_s, \sigma^2 I_{s+1})$ thresholded at $1/2$ and $\gamma^i/2$, giving
$X \mid Y = y \sim \mathrm{Bern}(\Phi((2y - 1)/(2\sigma)))$ and
$Z_i \mid Y = y \sim \mathrm{Bern}(\Phi((2y - 1)\gamma^i/(2\sigma)))$ for $i = 1, \dots, s$. -/
def modelYToXZ (s : ℕ) (γ σ : ℝ) (hσ : 0 < σ) : PMF (Fin 2 × Fin 2 × (Fin s → Fin 2)) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal ((2⁻¹ : ℝ) *
    (gaussianReal (w.2.1.val : ℝ) ⟨σ ^ 2, sq_nonneg σ⟩).real
      {t : ℝ | (-1 : ℝ) ^ w.1.val * t ≤ (-1 : ℝ) ^ w.1.val / 2} *
    ∏ i : Fin s, (gaussianReal ((w.2.1.val : ℝ) * γ ^ (i.val + 1)) ⟨σ ^ 2, sq_nonneg σ⟩).real
      {t : ℝ | (-1 : ℝ) ^ (w.2.2 i).val * t ≤
        (-1 : ℝ) ^ (w.2.2 i).val * γ ^ (i.val + 1) / 2}))
    (sum_modelYToXZ_weights_eq_one s γ σ hσ)

@[simp, grind =]
theorem modelYToXZ_apply (s : ℕ) (γ σ : ℝ) (hσ : 0 < σ)
    (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    modelYToXZ s γ σ hσ w = ENNReal.ofReal ((2⁻¹ : ℝ) *
      bernWeight (stdNormCdf ((2 * (w.2.1.val : ℝ) - 1) / (2 * σ))) w.1 *
      ∏ i : Fin s, bernWeight
        (stdNormCdf ((2 * (w.2.1.val : ℝ) - 1) * γ ^ (i.val + 1) / (2 * σ))) (w.2.2 i)) := by
  simp only [modelYToXZ, PMF.ofFintype_apply, modelYToXZ_weight_rew γ σ hσ w]

@[simp, grind =]
theorem jointProb_modelYToXZ (s : ℕ) (γ σ : ℝ) (hσ : 0 < σ) (x y : Fin 2) (z : Fin s → Fin 2) :
    jointProb (modelYToXZ s γ σ hσ) x y z = (2⁻¹ : ℝ) *
      bernWeight (stdNormCdf ((2 * (y.val : ℝ) - 1) / (2 * σ))) x *
      ∏ i : Fin s, bernWeight
        (stdNormCdf ((2 * (y.val : ℝ) - 1) * γ ^ (i.val + 1) / (2 * σ))) (z i) := by
  rw [jointProb_def, modelYToXZ_apply, ENNReal.toReal_ofReal (modelYToXZ_weight_nonneg s γ σ _)]

/-- Gaussian threshold representation for $X \mid Y = y$ in Model `'Y to XZ'`: for
$\tilde{X} \mid Y = y \sim \mathcal{N}(y, \sigma^2)$,
$P((-1)^x \tilde{X} \le (-1)^x / 2 \mid Y = y)$ equals
`bernWeight (stdNormCdf ((2 * y - 1) / (2 * σ))) x`. -/
theorem bernWeight_stdNormCdf_eq_gaussianReal_X (σ : ℝ) (hσ : 0 < σ) (x y : Fin 2) :
    bernWeight (stdNormCdf ((2 * (y.val : ℝ) - 1) / (2 * σ))) x =
      (gaussianReal (y.val : ℝ) ⟨σ ^ 2, sq_nonneg σ⟩).real
        {t : ℝ | (-1 : ℝ) ^ x.val * t ≤ (-1 : ℝ) ^ x.val / 2} := by
  simpa only [mul_one] using bernWeight_stdNormCdf_eq_gaussianReal 1 σ hσ y x

/-- Gaussian threshold representation for $Z_i \mid Y = y$ in Model `'Y to XZ'`: for
$\tilde{Z}_i \mid Y = y \sim \mathcal{N}(y \gamma^{i+1}, \sigma^2)$,
$P((-1)^{z_i} \tilde{Z}_i \le (-1)^{z_i} \gamma^{i+1} / 2 \mid Y = y)$ equals
`bernWeight (stdNormCdf ((2 * y - 1) * γ ^ (i.val + 1) / (2 * σ))) z_i`. -/
theorem bernWeight_stdNormCdf_eq_gaussianReal_Z {s : ℕ} (γ σ : ℝ) (hσ : 0 < σ)
    (i : Fin s) (y z_i : Fin 2) :
    bernWeight (stdNormCdf ((2 * (y.val : ℝ) - 1) * γ ^ (i.val + 1) / (2 * σ))) z_i =
      (gaussianReal ((y.val : ℝ) * γ ^ (i.val + 1)) ⟨σ ^ 2, sq_nonneg σ⟩).real
        {t : ℝ | (-1 : ℝ) ^ z_i.val * t ≤ (-1 : ℝ) ^ z_i.val * γ ^ (i.val + 1) / 2} :=
  bernWeight_stdNormCdf_eq_gaussianReal (γ ^ (i.val + 1)) σ hσ y z_i

theorem modelYToXZ_pos (s : ℕ) (γ σ : ℝ) (hσ : 0 < σ) (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    0 < modelYToXZ s γ σ hσ w := by
  rw [modelYToXZ_apply, ENNReal.ofReal_pos]
  exact mul_pos (mul_pos (by positivity) (bernWeight_stdNormCdf_pos _ _))
    (Finset.prod_pos fun _ _ ↦ bernWeight_stdNormCdf_pos _ _)

/-- In Model `'Y to XZ'`, $X$ and $Y$ are never conditionally independent given $Z$ for any
dimension `s : ℕ`, parameter `γ : ℝ`, and noise scale `0 < σ`. -/
theorem not_isCondIndepPMF_modelYToXZ (s : ℕ) (γ σ : ℝ) (hσ : 0 < σ) :
    ¬ IsCondIndepPMF (modelYToXZ s γ σ hσ) := by
  intro hci
  let z₀ : Fin s → Fin 2 := fun _ ↦ 0
  have hcp := isCondIndepPMF_cross_prod_eq _ hci z₀
    (marginalZ_pos (modelYToXZ_pos s γ σ hσ) z₀).ne'
  let q₁ : ℝ := stdNormCdf (1 / (2 * σ))
  have hq₁_gt : 1 / 2 < q₁ := by
    rw [← stdNormCdf_zero]; exact strictMono_stdNormCdf (by positivity)
  let P₀ : ℝ := ∏ i : Fin s,
    bernWeight (stdNormCdf ((2 * ((0 : Fin 2).val : ℝ) - 1) * γ ^ (i.val + 1) / (2 * σ))) 0
  let P₁ : ℝ := ∏ i : Fin s,
    bernWeight (stdNormCdf ((2 * ((1 : Fin 2).val : ℝ) - 1) * γ ^ (i.val + 1) / (2 * σ))) 0
  have hP₀ : 0 < P₀ := Finset.prod_pos fun _ _ ↦ bernWeight_stdNormCdf_pos _ _
  have hP₁ : 0 < P₁ := Finset.prod_pos fun _ _ ↦ bernWeight_stdNormCdf_pos _ _
  have hneg : (2 * ((0 : Fin 2).val : ℝ) - 1) / (2 * σ) = -(1 / (2 * σ)) := by simp; ring
  have hpos : (2 * ((1 : Fin 2).val : ℝ) - 1) / (2 * σ) = 1 / (2 * σ) := by simp; ring
  simp only [jointProb_modelYToXZ, z₀, hneg, hpos, stdNormCdf_neg, bernWeight_zero,
    bernWeight_one, sub_sub_cancel] at hcp
  change ((2⁻¹ : ℝ) * q₁ * P₀) * ((2⁻¹ : ℝ) * q₁ * P₁) =
    ((2⁻¹ : ℝ) * (1 - q₁) * P₁) * ((2⁻¹ : ℝ) * (1 - q₁) * P₀) at hcp
  have hdiff : ((2⁻¹ : ℝ) * (2⁻¹ : ℝ) * P₀ * P₁) * (q₁ ^ 2 - (1 - q₁) ^ 2) = 0 := by linarith
  exact (mul_pos (by positivity) (show 0 < q₁ ^ 2 - (1 - q₁) ^ 2 by nlinarith)).ne' hdiff

end ModelYToXZ

/-! ### 3. Model `'XZ to Y'` -/

section ModelXZToY

private lemma modelXZToY_weight_nonneg (s : ℕ) (σ : ℝ) (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    0 ≤ (2⁻¹ : ℝ) ^ (s + 1) * bernWeight (1 - stdNormCdf ((((w.1.val : ℝ) +
      ∑ i : Fin s, ((w.2.2 i).val : ℝ)) / (s + 1 : ℝ) - 1 / 2) / σ)) w.2.1 :=
  mul_nonneg (by positivity) (bernWeight_one_sub_stdNormCdf_pos _ _).le

private lemma sum_modelXZToY_weights_eq_one (s : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∑ w : Fin 2 × Fin 2 × (Fin s → Fin 2), ENNReal.ofReal ((2⁻¹ : ℝ) ^ (s + 1) *
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {t : ℝ | (-1 : ℝ) ^ w.2.1.val * t ≤ (-1 : ℝ) ^ w.2.1.val *
          (((w.1.val : ℝ) + ∑ i : Fin s, ((w.2.2 i).val : ℝ)) / (s + 1 : ℝ) - 1 / 2)}) = 1 := by
  simp_rw [← bernWeight_one_sub_stdNormCdf_eq_gaussianReal _ σ hσ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ modelXZToY_weight_nonneg s σ w,
    sum_binary_cond_eq_one
      (fun x y z ↦ bernWeight (1 - stdNormCdf ((((x.val : ℝ) +
        ∑ i : Fin s, ((z i).val : ℝ)) / (s + 1 : ℝ) - 1 / 2) / σ)) y)
      fun _ _ ↦ sum_bernWeight _,
    ENNReal.ofReal_one]

/-- Simulation model `'XZ to Y'` (`arXiv:2210.01516v2`, Section 5): $X, Z_1, \dots, Z_s$ are
independent $\mathrm{Bern}(1/2)$ and
$Y \mid X = x, Z = z \sim \mathrm{Bern}(1 - \Phi(((x + \sum_i z_i)/(s + 1) - 1/2)/\sigma))$. -/
def modelXZToY (s : ℕ) (σ : ℝ) (hσ : 0 < σ) : PMF (Fin 2 × Fin 2 × (Fin s → Fin 2)) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (s + 1) *
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
      {t : ℝ | (-1 : ℝ) ^ w.2.1.val * t ≤ (-1 : ℝ) ^ w.2.1.val *
        (((w.1.val : ℝ) + ∑ i : Fin s, ((w.2.2 i).val : ℝ)) / (s + 1 : ℝ) - 1 / 2)}))
    (sum_modelXZToY_weights_eq_one s σ hσ)

@[simp, grind =]
theorem modelXZToY_apply (s : ℕ) (σ : ℝ) (hσ : 0 < σ) (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    modelXZToY s σ hσ w = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (s + 1) *
      bernWeight (1 - stdNormCdf ((((w.1.val : ℝ) +
        ∑ i : Fin s, ((w.2.2 i).val : ℝ)) / (s + 1 : ℝ) - 1 / 2) / σ)) w.2.1) := by
  simp only [modelXZToY, PMF.ofFintype_apply,
    ← bernWeight_one_sub_stdNormCdf_eq_gaussianReal _ σ hσ]

@[simp, grind =]
theorem jointProb_modelXZToY (s : ℕ) (σ : ℝ) (hσ : 0 < σ) (x y : Fin 2) (z : Fin s → Fin 2) :
    jointProb (modelXZToY s σ hσ) x y z = (2⁻¹ : ℝ) ^ (s + 1) *
      bernWeight (1 - stdNormCdf ((((x.val : ℝ) +
        ∑ i : Fin s, ((z i).val : ℝ)) / (s + 1 : ℝ) - 1 / 2) / σ)) y := by
  rw [jointProb_def, modelXZToY_apply, ENNReal.toReal_ofReal (modelXZToY_weight_nonneg s σ _)]

theorem modelXZToY_pos (s : ℕ) (σ : ℝ) (hσ : 0 < σ) (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    0 < modelXZToY s σ hσ w := by
  rw [modelXZToY_apply, ENNReal.ofReal_pos]
  exact mul_pos (by positivity) (bernWeight_one_sub_stdNormCdf_pos _ _)

/-- In Model `'XZ to Y'`, $X$ and $Y$ are never conditionally independent given $Z$ for any
dimension `s : ℕ` and noise scale `0 < σ`. -/
theorem not_isCondIndepPMF_modelXZToY (s : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ¬ IsCondIndepPMF (modelXZToY s σ hσ) := by
  intro hci
  let z₀ : Fin s → Fin 2 := fun _ ↦ 0
  have hcp := isCondIndepPMF_cross_prod_eq _ hci z₀ (marginalZ_pos (modelXZToY_pos s σ hσ) z₀).ne'
  let u₀ : ℝ := (-2⁻¹ : ℝ) / σ
  let u₁ : ℝ := ((s + 1 : ℝ)⁻¹ - 2⁻¹) / σ
  have hΦ : stdNormCdf u₀ < stdNormCdf u₁ := strictMono_stdNormCdf <| by
    dsimp [u₀, u₁]; gcongr; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < s + 1)]
  simp only [jointProb_modelXZToY, z₀, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    Finset.sum_const_zero, add_zero, zero_div, zero_sub, one_div, bernWeight_zero, bernWeight_one,
    sub_sub_cancel] at hcp
  have hprod : ((2⁻¹ : ℝ) ^ (s + 1) * stdNormCdf u₀) *
      ((2⁻¹ : ℝ) ^ (s + 1) * (1 - stdNormCdf u₁)) =
      ((2⁻¹ : ℝ) ^ (s + 1) * (1 - stdNormCdf u₀)) * ((2⁻¹ : ℝ) ^ (s + 1) * stdNormCdf u₁) := hcp
  have hdiff : ((2⁻¹ : ℝ) ^ (s + 1) * (2⁻¹ : ℝ) ^ (s + 1)) *
      ((1 - stdNormCdf u₀) * stdNormCdf u₁ - stdNormCdf u₀ * (1 - stdNormCdf u₁)) = 0 := by
    linarith
  exact (mul_pos (by positivity) (by nlinarith)).ne' hdiff

end ModelXZToY

/-! ### 4. Model `'XY to Z'` -/

section ModelXYToZ

private lemma modelXYToZ_weight_nonneg (s : ℕ) (α : ℝ) (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    0 ≤ (2⁻¹ : ℝ) ^ 2 * ∏ i : Fin s, bernWeight
      (1 - stdNormCdf (α * (1 / 2 - ((w.1.val : ℝ) + (w.2.1.val : ℝ)) / 2))) (w.2.2 i) :=
  mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ ↦ (bernWeight_one_sub_stdNormCdf_pos _ _).le)

private lemma sum_modelXYToZ_weights_eq_one (s : ℕ) (α : ℝ) :
    ∑ w : Fin 2 × Fin 2 × (Fin s → Fin 2), ENNReal.ofReal ((2⁻¹ : ℝ) ^ 2 *
      ∏ i : Fin s, bernWeight
        (1 - stdNormCdf (α * (1 / 2 - ((w.1.val : ℝ) + (w.2.1.val : ℝ)) / 2)))
        (w.2.2 i)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ modelXYToZ_weight_nonneg s α w,
    ← ENNReal.ofReal_one]
  refine congrArg ENNReal.ofReal ?_
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, sum_prod_bernWeight, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; norm_num

/-- Simulation model `'XY to Z'` (`arXiv:2210.01516v2`, Section 5): $X, Y \sim \mathrm{Bern}(1/2)$
are independent and $Z_1, \dots, Z_s$ are conditionally independent given $(X, Y)$ with
$Z_i \mid X = x, Y = y \sim \mathrm{Bern}(1 - \Phi(\alpha (1/2 - (x + y)/2)))$. -/
def modelXYToZ (s : ℕ) (α : ℝ) : PMF (Fin 2 × Fin 2 × (Fin s → Fin 2)) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal ((2⁻¹ : ℝ) ^ 2 *
    ∏ i : Fin s, bernWeight
      (1 - stdNormCdf (α * (1 / 2 - ((w.1.val : ℝ) + (w.2.1.val : ℝ)) / 2))) (w.2.2 i)))
    (sum_modelXYToZ_weights_eq_one s α)

@[simp, grind =]
theorem modelXYToZ_apply (s : ℕ) (α : ℝ) (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    modelXYToZ s α w = ENNReal.ofReal ((2⁻¹ : ℝ) ^ 2 *
      ∏ i : Fin s, bernWeight
        (1 - stdNormCdf (α * (1 / 2 - ((w.1.val : ℝ) + (w.2.1.val : ℝ)) / 2))) (w.2.2 i)) := by
  simp [modelXYToZ]

@[simp, grind =]
theorem jointProb_modelXYToZ (s : ℕ) (α : ℝ) (x y : Fin 2) (z : Fin s → Fin 2) :
    jointProb (modelXYToZ s α) x y z = (2⁻¹ : ℝ) ^ 2 *
      ∏ i : Fin s, bernWeight
        (1 - stdNormCdf (α * (1 / 2 - ((x.val : ℝ) + (y.val : ℝ)) / 2))) (z i) := by
  rw [jointProb_def, modelXYToZ_apply, ENNReal.toReal_ofReal (modelXYToZ_weight_nonneg s α _)]

theorem modelXYToZ_pos (s : ℕ) (α : ℝ) (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    0 < modelXYToZ s α w := by
  rw [modelXYToZ_apply, ENNReal.ofReal_pos]
  exact mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ bernWeight_one_sub_stdNormCdf_pos _ _)

/-- When $\alpha = 0$ in Model `'XY to Z'`, the covariates $Z_i$ do not depend on $(X, Y)$, so $X$
and $Y$ are conditionally independent given $Z$. -/
theorem isCondIndepPMF_modelXYToZ_zero (s : ℕ) : IsCondIndepPMF (modelXYToZ s 0) := by
  rw [isCondIndepPMF_iff]; intro x y z
  have hcell (x' y' : Fin 2) : (modelXYToZ s 0 (x', y', z)).toReal = (2⁻¹ : ℝ) ^ (s + 2) := by
    rw [← jointProb_def, jointProb_modelXYToZ]
    have hbw (b : Fin 2) : bernWeight (1 - stdNormCdf 0) b = 2⁻¹ := by
      fin_cases b <;> norm_num [stdNormCdf_zero]
    simp_rw [zero_mul, hbw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  simp_rw [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]; ring

/-- When $s \ge 1$ and $\alpha > 0$ in Model `'XY to Z'`, $X$ and $Y$ are not conditionally
independent given $Z$. -/
theorem not_isCondIndepPMF_modelXYToZ (s : ℕ) (hs : 1 ≤ s) (α : ℝ) (hα : 0 < α) :
    ¬ IsCondIndepPMF (modelXYToZ s α) := by
  intro hci
  let z₀ : Fin s → Fin 2 := fun _ ↦ 0
  have hcp := isCondIndepPMF_cross_prod_eq _ hci z₀ (marginalZ_pos (modelXYToZ_pos s α) z₀).ne'
  let u : ℝ := stdNormCdf (α / 2)
  have hu_gt : 1 / 2 < u := by rw [← stdNormCdf_zero]; exact strictMono_stdNormCdf (by positivity)
  have hu_lt : u < 1 := stdNormCdf_lt_one _
  simp only [jointProb_modelXYToZ, z₀, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    add_zero, zero_div, sub_zero, show (1 + 1 : ℝ) / 2 = 1 by norm_num,
    show (0 + 1 : ℝ) / 2 = 1 / 2 by norm_num, sub_self, mul_zero, stdNormCdf_zero,
    show α * (1 / 2) = α / 2 by ring, show α * (1 / 2 - 1) = -(α / 2) by ring, stdNormCdf_neg,
    bernWeight_zero, sub_sub_cancel, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcp
  have heq : (2⁻¹ : ℝ) ^ 4 * (u * (1 - u)) ^ s = (2⁻¹ : ℝ) ^ 4 * ((1 / 2 : ℝ) * (1 / 2)) ^ s := by
    calc (2⁻¹ : ℝ) ^ 4 * (u * (1 - u)) ^ s
      _ = ((2⁻¹ : ℝ) ^ 2 * u ^ s) * ((2⁻¹ : ℝ) ^ 2 * (1 - u) ^ s) := by rw [mul_pow]; ring
      _ = ((2⁻¹ : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s) * ((2⁻¹ : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s) := hcp
      _ = (2⁻¹ : ℝ) ^ 4 * ((1 / 2 : ℝ) * (1 / 2)) ^ s := by rw [mul_pow]; ring
  have hpow_lt : (u * (1 - u)) ^ s < ((1 / 2 : ℝ) * (1 / 2)) ^ s :=
    pow_lt_pow_left₀ (by nlinarith [sq_pos_of_pos (sub_pos.mpr hu_gt)])
      (mul_nonneg (by linarith) (sub_nonneg.mpr hu_lt.le)) (by omega)
  exact (mul_lt_mul_of_pos_left hpow_lt (by positivity)).ne heq

end ModelXYToZ

/-! ### 5. Model `'XOR'` and Uniform Projection -/

section ModelXOR

private lemma modelXOR_weight_nonneg {s : ℕ} (hs : 2 ≤ s) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    0 ≤ (2⁻¹ : ℝ) ^ (s + 1) *
      (if (w.1.val + (w.2.2 ⟨0, by omega⟩).val + (w.2.2 ⟨1, by omega⟩).val + w.2.1.val) % 2 = 0
        then β else 1 - β) := by
  refine mul_nonneg (by positivity) ?_; split_ifs <;> linarith

private lemma sum_fin2_xor_y (a : ℕ) (β : ℝ) :
    ∑ y : Fin 2, (if (a + y.val) % 2 = 0 then β else 1 - β) = 1 := by
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, add_zero]
  split_ifs <;> first | ring1 | (exfalso; omega)

private lemma sum_modelXOR_weights_eq_one (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∑ w : Fin 2 × Fin 2 × (Fin s → Fin 2), ENNReal.ofReal ((2⁻¹ : ℝ) ^ (s + 1) *
      (if (w.1.val + (w.2.2 ⟨0, by omega⟩).val + (w.2.2 ⟨1, by omega⟩).val + w.2.1.val) % 2 = 0
        then β else 1 - β)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ modelXOR_weight_nonneg hs hβ0 hβ1 w,
    sum_binary_cond_eq_one
      (fun x y z ↦ if (x.val + (z ⟨0, by omega⟩).val + (z ⟨1, by omega⟩).val + y.val) % 2 = 0
        then β else 1 - β)
      fun _ _ ↦ sum_fin2_xor_y _ β,
    ENNReal.ofReal_one]

/-- Simulation model `'XOR'` (`arXiv:2210.01516v2`, Section 5): $X, Z_1, \dots, Z_s$ are
independent $\mathrm{Bern}(1/2)$, $P(Y = 1 \mid X + Z_1 + Z_2 \equiv_2 1) =
P(Y = 0 \mid X + Z_1 + Z_2 \equiv_2 0) = \beta$, and $Z_3, \dots, Z_s$ are independent of
$(X, Y, Z_1, Z_2)$. -/
def modelXOR (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    PMF (Fin 2 × Fin 2 × (Fin s → Fin 2)) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (s + 1) *
    (if (w.1.val + (w.2.2 ⟨0, by omega⟩).val + (w.2.2 ⟨1, by omega⟩).val + w.2.1.val) % 2 = 0
      then β else 1 - β)))
    (sum_modelXOR_weights_eq_one s hs β hβ0 hβ1)

@[simp, grind =]
theorem modelXOR_apply (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    modelXOR s hs β hβ0 hβ1 w = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (s + 1) *
      (if (w.1.val + (w.2.2 ⟨0, by omega⟩).val + (w.2.2 ⟨1, by omega⟩).val + w.2.1.val) % 2 = 0
        then β else 1 - β)) := by simp [modelXOR]

@[simp, grind =]
theorem jointProb_modelXOR (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (x y : Fin 2) (z : Fin s → Fin 2) :
    jointProb (modelXOR s hs β hβ0 hβ1) x y z = (2⁻¹ : ℝ) ^ (s + 1) *
      (if (x.val + (z ⟨0, by omega⟩).val + (z ⟨1, by omega⟩).val + y.val) % 2 = 0
        then β else 1 - β) := by
  rw [jointProb_def, modelXOR_apply, ENNReal.toReal_ofReal (modelXOR_weight_nonneg hs hβ0 hβ1 _)]

theorem modelXOR_pos (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) : 0 < modelXOR s hs β hβ0 hβ1 w := by
  rw [modelXOR_apply, ENNReal.ofReal_pos]
  refine mul_pos (by positivity) ?_; split_ifs <;> linarith

private lemma marginalXZ_modelXOR (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (x : Fin 2) (z : Fin s → Fin 2) :
    marginalXZ (modelXOR s hs β hβ0 hβ1) x z = (2⁻¹ : ℝ) ^ (s + 1) := by
  simp_rw [marginalXZ_def, jointProb_modelXOR, ← Finset.mul_sum, sum_fin2_xor_y, mul_one]

private lemma marginalYZ_modelXOR (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (y : Fin 2) (z : Fin s → Fin 2) :
    marginalYZ (modelXOR s hs β hβ0 hβ1) y z = (2⁻¹ : ℝ) ^ (s + 1) := by
  simp_rw [marginalYZ_def, jointProb_modelXOR, ← Finset.mul_sum, add_assoc]
  rw [show (∑ x : Fin 2, if (x.val + ((z ⟨0, by omega⟩).val +
      ((z ⟨1, by omega⟩).val + y.val))) % 2 = 0 then β else 1 - β) = 1 from by
    simpa only [add_comm] using
      sum_fin2_xor_y ((z ⟨0, by omega⟩).val + ((z ⟨1, by omega⟩).val + y.val)) β, mul_one]

private lemma marginalZ_modelXOR (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (z : Fin s → Fin 2) : marginalZ (modelXOR s hs β hβ0 hβ1) z = (2⁻¹ : ℝ) ^ s := by
  rw [← sum_marginalXZ_eq_marginalZ]; simp_rw [marginalXZ_modelXOR]; simp [pow_succ']

/-- In Model `'XOR'`, all triples $(x, y, z)$ are equally likely under the
conditional-independence projection $p_{ci}(x, y, z) = 2^{-(s + 2)}$ (`arXiv:2210.01516v2`,
line 476). -/
theorem ciProjection_modelXOR (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (w : Fin 2 × Fin 2 × (Fin s → Fin 2)) :
    jointProb (ciProjection (modelXOR s hs β hβ0 hβ1)) w.1 w.2.1 w.2.2 = (2⁻¹ : ℝ) ^ (s + 2) := by
  rw [jointProb_ciProjection, condProbXGivenZ_def, condProbYGivenZ_def,
    marginalXZ_modelXOR, marginalYZ_modelXOR, marginalZ_modelXOR]
  have hz : (2⁻¹ : ℝ) ^ s ≠ 0 := by positivity
  field_simp [hz]; ring

theorem ciProjection_modelXOR_eq_uniform (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ciProjection (modelXOR s hs β hβ0 hβ1) =
      PMF.uniformFintype (Fin 2 × Fin 2 × (Fin s → Fin 2)) := by
  ext w
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [← jointProb_def, ciProjection_modelXOR, PMF.uniformFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, show Fintype.card (Fin 2 × Fin 2 × (Fin s → Fin 2)) = 2 ^ (s + 2) by
      simp [Fintype.card_pi, Fintype.card_fin]; ring]
  push_cast; rw [inv_pow]

/-- In Model `'XOR'`, $X$ and $Y$ are not conditionally independent given $Z$ whenever
$\beta \ne 1/2$. -/
theorem not_isCondIndepPMF_modelXOR (s : ℕ) (hs : 2 ≤ s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβ : β ≠ 1 / 2) : ¬ IsCondIndepPMF (modelXOR s hs β hβ0 hβ1) := by
  intro hci
  rw [isCondIndepPMF_iff] at hci
  have h00 := hci 0 0 (fun _ ↦ 0)
  simp only [← jointProb_def, ← marginalXZ_def, ← marginalYZ_def,
    sum_marginalXZ_eq_marginalZ] at h00
  rw [jointProb_modelXOR, marginalZ_modelXOR, marginalXZ_modelXOR, marginalYZ_modelXOR] at h00
  simp only [Fin.val_zero, add_zero, Nat.zero_mod, ↓reduceIte, mul_assoc] at h00
  have h1 := mul_left_cancel₀ (by positivity : (2⁻¹ : ℝ) ^ (s + 1) ≠ 0) h00
  rw [pow_succ' (2⁻¹ : ℝ) s] at h1
  exact hβ (by linarith [mul_right_cancel₀ (by positivity : (2⁻¹ : ℝ) ^ s ≠ 0) h1])

end ModelXOR

/-! ### 6. Default Simulation Models (`s = 4`), CMI Positivity, and Shrinkage Mixtures -/

section DefaultModelsAndShrinkage

/-- Strict positivity of `cmiFunctional (jointProbVec p)` for any discrete triple PMF failing
conditional independence. -/
theorem cmiFunctional_jointProbVec_pos_of_not_isCondIndepPMF {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ¬ IsCondIndepPMF p) : 0 < cmiFunctional (jointProbVec p) := by
  classical
  let _ : MeasurableSpace 𝒳 := ⊤; let _ : MeasurableSpace 𝒴 := ⊤; let _ : MeasurableSpace 𝒵 := ⊤
  have hmsX : MeasurableSingletonClass 𝒳 := ⟨fun _ ↦ trivial⟩
  have hmsY : MeasurableSingletonClass 𝒴 := ⟨fun _ ↦ trivial⟩
  have hmsZ : MeasurableSingletonClass 𝒵 := ⟨fun _ ↦ trivial⟩
  refine lt_of_le_of_ne (cmiFunctional_jointProbVec_nonneg p) fun heq ↦ hp ?_
  have hcm0 : condMutualInfoRVReal (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.1) (fun w ↦ w.1)
      (fun w ↦ w.2.2) p.toMeasure = 0 := by
    rw [← cmiFunctional_jointProbVec_eq_condMutualInfoRVReal p, ← heq]
  have hfac := (condMutualInfoRVReal_eq_zero_iff_factorization (P := p.toMeasure)
    measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)).mp hcm0
  have hsum_eq (A : Set (𝒳 × 𝒴 × 𝒵)) :
      p.toMeasure.real A = ∑ w : 𝒳 × 𝒴 × 𝒵, if w ∈ A then (p w).toReal else 0 := by
    rw [Measure.real, p.toMeasure_apply (Set.toFinite A).measurableSet, tsum_fintype,
      ENNReal.toReal_sum fun w _ ↦ ne_top_of_le_ne_top (p.apply_ne_top w)
        (Set.indicator_le_self _ _ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; by_cases hw : w ∈ A <;> simp [hw]
  rw [isCondIndepPMF_iff]; intro x y z
  simpa [hsum_eq, Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq'] using hfac x y z

theorem cmiFunctional_shrinkagePMF_one {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    cmiFunctional (jointProbVec (shrinkagePMF p 1 zero_le_one le_rfl)) = 0 := by simp

theorem isCondIndepPMF_shrinkagePMF_one {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    IsCondIndepPMF (shrinkagePMF p 1 zero_le_one le_rfl) := by
  rw [shrinkagePMF_one]; exact ciProjection_isCondIndepPMF p

theorem not_isCondIndepPMF_shrinkagePMF {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ¬ IsCondIndepPMF p) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ¬ IsCondIndepPMF (shrinkagePMF p lam h0 h1.le) := by
  intro hci; apply hp
  have hproj := (ciProjection_eq_self_iff _).mpr ((mem_ciFamily_iff_isCondIndepPMF _).mpr hci)
  rw [ciProjection_shrinkagePMF] at hproj
  have heq : p = ciProjection p := by
    ext ⟨x, y, z⟩
    have hcell := congrArg (fun q : PMF (𝒳 × 𝒴 × 𝒵) ↦ jointProb q x y z) hproj
    rw [jointProb_shrinkagePMF] at hcell
    have hmul : (1 - lam) * (jointProb p x y z - jointProb (ciProjection p) x y z) = 0 := by
      linarith
    have hdiff := sub_eq_zero.mp <| (mul_eq_zero.mp hmul).resolve_left (sub_pos.mpr h1).ne'
    simp only [jointProb_def] at hdiff
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _)
      ((ciProjection p).apply_ne_top _)).mp hdiff
  rw [heq]; exact ciProjection_isCondIndepPMF p

theorem cmiFunctional_shrinkagePMF_pos {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ¬ IsCondIndepPMF p) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 < cmiFunctional (jointProbVec (shrinkagePMF p lam h0 h1.le)) :=
  cmiFunctional_jointProbVec_pos_of_not_isCondIndepPMF (not_isCondIndepPMF_shrinkagePMF hp h0 h1)

private lemma shrinkage_bundle {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ¬ IsCondIndepPMF p) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ciProjection (shrinkagePMF p lam h0 h1) = ciProjection p ∧
    (lam = 1 → IsCondIndepPMF (shrinkagePMF p lam h0 h1) ∧
      cmiFunctional (jointProbVec (shrinkagePMF p lam h0 h1)) = 0) ∧
    (lam < 1 → 0 < cmiFunctional (jointProbVec (shrinkagePMF p lam h0 h1))) :=
  ⟨ciProjection_shrinkagePMF p lam h0 h1, fun hl ↦ by
    subst hl; exact ⟨isCondIndepPMF_shrinkagePMF_one p, cmiFunctional_shrinkagePMF_one p⟩,
    fun hl ↦ cmiFunctional_shrinkagePMF_pos hp h0 hl⟩

/-- Default Section 5 `'Y to XZ'` model ($s = 4$, $\gamma = 0.5$, $\sigma = 0.5$). -/
def modelYToXZDefault : PMF (Fin 2 × Fin 2 × (Fin 4 → Fin 2)) :=
  modelYToXZ 4 (1 / 2) (1 / 2) (by norm_num)
/-- Default Section 5 `'XZ to Y'` model ($s = 4$, $\sigma = 0.07$). -/
def modelXZToYDefault : PMF (Fin 2 × Fin 2 × (Fin 4 → Fin 2)) :=
  modelXZToY 4 (7 / 100) (by norm_num)
/-- Default Section 5 `'XY to Z'` model ($s = 4$, $\alpha = 3$). -/
def modelXYToZDefault : PMF (Fin 2 × Fin 2 × (Fin 4 → Fin 2)) := modelXYToZ 4 3
/-- Default Section 5 `'XOR'` model ($s = 4$, $\beta = 0.8$). -/
def modelXORDefault : PMF (Fin 2 × Fin 2 × (Fin 4 → Fin 2)) :=
  modelXOR 4 (by omega) (4 / 5) (by norm_num) (by norm_num)

theorem modelYToXZDefault_def :
    modelYToXZDefault = modelYToXZ 4 (1 / 2) (1 / 2) (by norm_num) := by rfl
theorem modelXZToYDefault_def :
    modelXZToYDefault = modelXZToY 4 (7 / 100) (by norm_num) := by rfl
theorem modelXYToZDefault_def : modelXYToZDefault = modelXYToZ 4 3 := by rfl
theorem modelXORDefault_def :
    modelXORDefault = modelXOR 4 (by omega) (4 / 5) (by norm_num) (by norm_num) := by rfl

theorem modelYToXZDefault_pos (w : Fin 2 × Fin 2 × (Fin 4 → Fin 2)) : 0 < modelYToXZDefault w :=
  modelYToXZ_pos 4 (1 / 2) (1 / 2) (by norm_num) w
theorem modelXZToYDefault_pos (w : Fin 2 × Fin 2 × (Fin 4 → Fin 2)) : 0 < modelXZToYDefault w :=
  modelXZToY_pos 4 (7 / 100) (by norm_num) w
theorem modelXYToZDefault_pos (w : Fin 2 × Fin 2 × (Fin 4 → Fin 2)) : 0 < modelXYToZDefault w :=
  modelXYToZ_pos 4 3 w
theorem modelXORDefault_pos (w : Fin 2 × Fin 2 × (Fin 4 → Fin 2)) : 0 < modelXORDefault w :=
  modelXOR_pos 4 (by omega) (4 / 5) (by norm_num) (by norm_num) w

theorem not_isCondIndepPMF_modelYToXZDefault : ¬ IsCondIndepPMF modelYToXZDefault :=
  not_isCondIndepPMF_modelYToXZ 4 (1 / 2) (1 / 2) (by norm_num)
theorem not_isCondIndepPMF_modelXZToYDefault : ¬ IsCondIndepPMF modelXZToYDefault :=
  not_isCondIndepPMF_modelXZToY 4 (7 / 100) (by norm_num)
theorem not_isCondIndepPMF_modelXYToZDefault : ¬ IsCondIndepPMF modelXYToZDefault :=
  not_isCondIndepPMF_modelXYToZ 4 (by omega) 3 (by norm_num)
theorem not_isCondIndepPMF_modelXORDefault : ¬ IsCondIndepPMF modelXORDefault :=
  not_isCondIndepPMF_modelXOR 4 (by omega) (4 / 5) (by norm_num) (by norm_num) (by norm_num)

theorem cmiFunctional_modelYToXZDefault_pos :
    0 < cmiFunctional (jointProbVec modelYToXZDefault) :=
  cmiFunctional_jointProbVec_pos_of_not_isCondIndepPMF not_isCondIndepPMF_modelYToXZDefault
theorem cmiFunctional_modelXZToYDefault_pos :
    0 < cmiFunctional (jointProbVec modelXZToYDefault) :=
  cmiFunctional_jointProbVec_pos_of_not_isCondIndepPMF not_isCondIndepPMF_modelXZToYDefault
theorem cmiFunctional_modelXYToZDefault_pos :
    0 < cmiFunctional (jointProbVec modelXYToZDefault) :=
  cmiFunctional_jointProbVec_pos_of_not_isCondIndepPMF not_isCondIndepPMF_modelXYToZDefault
theorem cmiFunctional_modelXORDefault_pos :
    0 < cmiFunctional (jointProbVec modelXORDefault) :=
  cmiFunctional_jointProbVec_pos_of_not_isCondIndepPMF not_isCondIndepPMF_modelXORDefault

theorem jointProb_ciProjection_modelXORDefault (w : Fin 2 × Fin 2 × (Fin 4 → Fin 2)) :
    jointProb (ciProjection modelXORDefault) w.1 w.2.1 w.2.2 = 1 / 64 := by
  rw [modelXORDefault_def, ciProjection_modelXOR]; norm_num

theorem shrinkagePMF_modelYToXZDefault {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ciProjection (shrinkagePMF modelYToXZDefault lam h0 h1) = ciProjection modelYToXZDefault ∧
    (lam = 1 → IsCondIndepPMF (shrinkagePMF modelYToXZDefault lam h0 h1) ∧
      cmiFunctional (jointProbVec (shrinkagePMF modelYToXZDefault lam h0 h1)) = 0) ∧
    (lam < 1 → 0 < cmiFunctional (jointProbVec (shrinkagePMF modelYToXZDefault lam h0 h1))) :=
  shrinkage_bundle not_isCondIndepPMF_modelYToXZDefault h0 h1

theorem shrinkagePMF_modelXZToYDefault {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ciProjection (shrinkagePMF modelXZToYDefault lam h0 h1) = ciProjection modelXZToYDefault ∧
    (lam = 1 → IsCondIndepPMF (shrinkagePMF modelXZToYDefault lam h0 h1) ∧
      cmiFunctional (jointProbVec (shrinkagePMF modelXZToYDefault lam h0 h1)) = 0) ∧
    (lam < 1 → 0 < cmiFunctional (jointProbVec (shrinkagePMF modelXZToYDefault lam h0 h1))) :=
  shrinkage_bundle not_isCondIndepPMF_modelXZToYDefault h0 h1

theorem shrinkagePMF_modelXYToZDefault {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ciProjection (shrinkagePMF modelXYToZDefault lam h0 h1) = ciProjection modelXYToZDefault ∧
    (lam = 1 → IsCondIndepPMF (shrinkagePMF modelXYToZDefault lam h0 h1) ∧
      cmiFunctional (jointProbVec (shrinkagePMF modelXYToZDefault lam h0 h1)) = 0) ∧
    (lam < 1 → 0 < cmiFunctional (jointProbVec (shrinkagePMF modelXYToZDefault lam h0 h1))) :=
  shrinkage_bundle not_isCondIndepPMF_modelXYToZDefault h0 h1

theorem shrinkagePMF_modelXORDefault {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ciProjection (shrinkagePMF modelXORDefault lam h0 h1) = ciProjection modelXORDefault ∧
    (lam = 1 → IsCondIndepPMF (shrinkagePMF modelXORDefault lam h0 h1) ∧
      cmiFunctional (jointProbVec (shrinkagePMF modelXORDefault lam h0 h1)) = 0) ∧
    (lam < 1 → 0 < cmiFunctional (jointProbVec (shrinkagePMF modelXORDefault lam h0 h1))) :=
  shrinkage_bundle not_isCondIndepPMF_modelXORDefault h0 h1

end DefaultModelsAndShrinkage

end Papers.arxiv_2210_01516

end
