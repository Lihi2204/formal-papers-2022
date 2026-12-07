module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.HeatEquation1D

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Similarity Diagonalization and Output-Injection Regularity for the 1D Neumann Heat Equation

Constructs the shifted eigenvalue multiplier `shiftedHeatMultiplier`, rank-one feedback and output
injection operators `heatFeedback1D` and `heatOutputInjection1D`, unipotent similarity isomorphisms
`heatStateFeedbackEquiv1D` and `heatOutputInjectionEquiv1D`, stabilized scalar transfer function
`heatScalarPK1D`, and all Weiss well-posedness and regularity properties of the output-injection
stabilized system `(A + L C_Λ, B, C_Λ, 0)` on `HeatState1D = lp (fun _ : ℕ ↦ ℂ) 2` for Section 5
(`lines 785–787, 799–800`) of Paunonen and Humaloja (2022) (`arXiv:2203.09871v2`).

## Main declarations

- `shiftedHeatMultiplier`, `heatFeedback1D`, `heatOutputInjection1D`, `heatModeReal`.
- `heatStateFeedbackMode`, `heatStateFeedbackEquiv1D`, `heatOutputInjectionEquiv1D`,
  `heatScalarPK1D`.
- `heatOutputInjection_unforced_obs_l2`, `heatOutputInjection_stateInput_obs_l2`,
  `heatOutputInjectionInputMap1D`, `heatOutputInjectionInputMap_obs_weak`,
  `heatOutputInjection_obsLambda_tendsto`, `heatTransferFunPL1D_spec`,
  `heatScalarPK1D_tendsto_zero`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v2`):
- Section 5 (`lines 785–787, 799–800`): bounded state-feedback and output-injection stabilization
  and regularity of the 1D Neumann heat equation on $(a, b)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

private def scalarProj0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ :=
  EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)

private theorem norm_scalarOne : ‖scalarOne‖ = 1 := by
  rw [PiLp.norm_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; simp

private theorem integrableOn_Ioc_const {E : Type*} [NormedAddCommGroup E] (T : ℝ) (c : E) :
    IntegrableOn (fun _ : ℝ ↦ c) (Ioc 0 T) volume :=
  (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem finset_lintegral (s : Finset ℕ) {μ : Measure ℝ} {f : ℕ → ℝ → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem finset_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E] (s : Finset ℕ)
    {μ : Measure ℝ} {f : ℕ → ℝ → E} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Shifted Multipliers, Rank-One Gains, and Unipotent Similarity Isomorphisms -/

/-- Shifted multiplier $m_{K, 0} = \alpha > 0$, $m_{K, k} = (k\pi/(b-a))^2$ ($k \ge 1$). -/
def shiftedHeatMultiplier (a b : ℝ) (α : ℝ) (hα : 0 < α) (k : ℕ) : ℝ≥0 :=
  if k = 0 then ⟨α, hα.le⟩ else neumannMultiplier a b k

theorem shiftedHeatMultiplier_def (a b α : ℝ) (hα : 0 < α) (k : ℕ) :
    shiftedHeatMultiplier a b α hα k =
      if k = 0 then ⟨α, hα.le⟩ else neumannMultiplier a b k := by
  unfold shiftedHeatMultiplier; rfl

@[simp] theorem shiftedHeatMultiplier_zero (a b α : ℝ) (hα : 0 < α) :
    (shiftedHeatMultiplier a b α hα 0 : ℝ) = α := by unfold shiftedHeatMultiplier; rfl

theorem shiftedHeatMultiplier_ge_alpha {a b α : ℝ} (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (k : ℕ) :
    α ≤ (shiftedHeatMultiplier a b α hα k : ℝ) := by
  by_cases hk : k = 0
  · subst hk; exact le_rfl
  · simp only [shiftedHeatMultiplier, hk, ↓reduceIte]
    exact hα_lt.le.trans (neumannMultiplier_ge_first hk)

theorem shiftedHeatMultiplier_sq_bound {a b α : ℝ} (hα : 0 < α) (k : ℕ) :
    min α ((Real.pi / (b - a)) ^ 2) * ((k : ℝ) ^ 2) ≤
      (shiftedHeatMultiplier a b α hα k : ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp [hα.le]
  · simp only [shiftedHeatMultiplier, hk, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (neumannMultiplier_sq_bound k)

/-- Explicit rank-one distributed state feedback $K_0 \in \mathcal{L}(X, \mathbb{C}^1)$
(`line 800`). -/
def heatFeedback1D (a b ba bb α : ℝ) : HeatState1D →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
  (-((α / neumannControlWeight a b ba bb 0 : ℝ) : ℂ) • heatCoordCLM 0).smulRight scalarOne

/-- Explicit rank-one output injection $L \in \mathcal{L}(\mathbb{C}^1, X)$ (`line 787`). -/
def heatOutputInjection1D (a b ca cb α : ℝ) : EuclideanSpace ℂ (Fin 1) →L[ℂ] HeatState1D :=
  (-((α / dirichletObsWeight a b ca cb 0 : ℝ) : ℂ) • fin1CoordCLM).smulRight (heatBasis1D 0)

@[simp] theorem heatFeedback1D_apply_zero (a b ba bb α : ℝ) (x : HeatState1D) :
    heatFeedback1D a b ba bb α x 0 =
      -((α / neumannControlWeight a b ba bb 0 : ℝ) : ℂ) * x 0 := by simp [heatFeedback1D]

@[simp] theorem heatOutputInjection1D_apply (a b ca cb α : ℝ) (y : EuclideanSpace ℂ (Fin 1)) :
    heatOutputInjection1D a b ca cb α y =
      (-((α / dirichletObsWeight a b ca cb 0 : ℝ) : ℂ) * y 0) • heatBasis1D 0 := by
  simp [heatOutputInjection1D]

/-- Real Fourier mode profile $v_0^{\mathbb{R}} = 0$,
$v_k^{\mathbb{R}} = -\frac{\alpha w_k}{w_0 (m_k - \alpha)}$ ($k \ge 1$) diagonalizing the
rank-one feedback and output-injection perturbations. -/
def heatModeReal (a b wa wb α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else -((α * neumannControlWeight a b wa wb k) /
    (neumannControlWeight a b wa wb 0 * ((neumannMultiplier a b k : ℝ) - α)))

theorem heatModeReal_def (a b wa wb α : ℝ) (k : ℕ) :
    heatModeReal a b wa wb α k =
      if k = 0 then 0
      else -((α * neumannControlWeight a b wa wb k) /
        (neumannControlWeight a b wa wb 0 * ((neumannMultiplier a b k : ℝ) - α))) := by
  unfold heatModeReal; rfl

@[simp] theorem heatModeReal_zero (a b wa wb α : ℝ) :
    heatModeReal a b wa wb α 0 = 0 := by unfold heatModeReal; rfl

/-- Eigenvector profile $v \in \ell^2(\mathbb{N}; \mathbb{C})$ diagonalizing $A + B K_0$:
$v_0 = 0$ and $v_k = -\frac{\alpha \beta_k}{\beta_0 (m_k - \alpha)}$ for $k \ge 1$. -/
def heatStateFeedbackMode (a b : ℝ) (hab : a < b) (ba bb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) : HeatState1D :=
  ⟨fun k ↦ (heatModeReal a b ba bb α k : ℂ), by
    have hc0 : 0 < (Real.pi / (b - a)) ^ 2 - α := sub_pos.mpr hα_lt
    let m_sub : ℕ → ℝ≥0 := fun k ↦ ⟨if k = 0 then 1 else (neumannMultiplier a b k : ℝ) - α, by
      split_ifs with hk; · exact zero_le_one
      · exact sub_nonneg.mpr (hα_lt.le.trans (neumannMultiplier_ge_first hk))⟩
    have hm_sub : ∀ k : ℕ, k ≠ 0 →
        ((Real.pi / (b - a)) ^ 2 - α) * ((k : ℝ) ^ 2) ≤ (m_sub k : ℝ) := by
      intro k hk; change (if k = 0 then 1 else (neumannMultiplier a b k : ℝ) - α) ≥ _
      simp only [hk, ↓reduceIte]
      have h1 := neumannMultiplier_sq_bound (a := a) (b := b) k
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hmem := memℓp_inv_add_sq_bound hc0 hm_sub 0
    let w_num : ℕ → ℝ := fun k ↦ if k = 0 then 0
      else -((α * neumannControlWeight a b ba bb k) / neumannControlWeight a b ba bb 0)
    have hw_bound : ∀ k : ℕ, |w_num k| ≤
        |α| * ((|ba| + |bb|) * max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a)))) /
          |neumannControlWeight a b ba bb 0| := by
      intro k; by_cases hk : k = 0
      · simp only [w_num, hk, ↓reduceIte, abs_zero]; positivity
      · simp only [w_num, hk, ↓reduceIte, abs_neg, abs_div, abs_mul]; gcongr
        exact abs_neumannControlWeight_le hab ba bb k
    have heq : (fun k ↦ (heatModeReal a b ba bb α k : ℂ)) =
        fun k ↦ (w_num k : ℂ) * ((0 : ℂ) + (m_sub k : ℂ))⁻¹ :=
      funext fun k ↦ by
        by_cases hk : k = 0
        · simp [heatModeReal, w_num, m_sub, hk]
        · have hm_val : (m_sub k : ℝ) = (neumannMultiplier a b k : ℝ) - α := by
            simp only [m_sub, hk, ↓reduceIte]; rfl
          simp only [heatModeReal, w_num, hk, ↓reduceIte, hm_val, zero_add]
          push_cast; rw [div_eq_mul_inv, mul_inv]; ring
    exact heq ▸ mul_weight_memℓp hw_bound hmem⟩

@[simp] theorem heatStateFeedbackMode_apply (a b : ℝ) (hab : a < b) (ba bb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (k : ℕ) :
    heatStateFeedbackMode a b hab ba bb α hα hα_lt k = (heatModeReal a b ba bb α k : ℂ) := by
  unfold heatStateFeedbackMode; rfl

theorem heatStateFeedbackMode_zero (a b : ℝ) (hab : a < b) (ba bb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    heatStateFeedbackMode a b hab ba bb α hα hα_lt 0 = 0 := by simp

theorem heatStateFeedbackMode_succ (a b : ℝ) (hab : a < b) (ba bb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (k : ℕ) :
    heatStateFeedbackMode a b hab ba bb α hα hα_lt (k + 1) =
      -(((α * neumannControlWeight a b ba bb (k + 1)) /
        (neumannControlWeight a b ba bb 0 *
          ((neumannMultiplier a b (k + 1) : ℝ) - α)) : ℝ) : ℂ) := by
  simp [heatModeReal]

/-- Bounded similarity isomorphism $U_K : X \simeqL[\mathbb{C}] X$ ($U_K x = x - x_0 v$). -/
def heatStateFeedbackEquiv1D (a b : ℝ) (hab : a < b) (ba bb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) : HeatState1D ≃L[ℂ] HeatState1D :=
  rankOnePerturbEquiv (-heatBasis1D 0) (heatStateFeedbackMode a b hab ba bb α hα hα_lt) (by
    simp [inner_neg_left, inner_heatBasis1D_left])

@[simp] theorem heatStateFeedbackEquiv1D_apply (a b : ℝ) (hab : a < b) (ba bb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (x : HeatState1D) (k : ℕ) :
    heatStateFeedbackEquiv1D a b hab ba bb α hα hα_lt x k =
      x k - x 0 * heatStateFeedbackMode a b hab ba bb α hα hα_lt k := by
  simp only [heatStateFeedbackEquiv1D, rankOnePerturbEquiv_apply, inner_neg_left,
    inner_heatBasis1D_left, sub_eq_add_neg, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, neg_mul]

@[simp] theorem heatStateFeedbackEquiv1D_symm_apply (a b : ℝ) (hab : a < b) (ba bb α : ℝ)
    (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2) (y : HeatState1D) (k : ℕ) :
    (heatStateFeedbackEquiv1D a b hab ba bb α hα hα_lt).symm y k =
      y k + y 0 * heatStateFeedbackMode a b hab ba bb α hα hα_lt k := by
  simp only [heatStateFeedbackEquiv1D, rankOnePerturbEquiv_symm_apply, inner_neg_left,
    inner_heatBasis1D_left, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, neg_mul, sub_neg_eq_add]

/-- Bounded linear functional $\Phi \in X^*$ diagonalizing $A + L C_\Lambda$. -/
def heatOutputInjectionFunctional (a b : ℝ) (hab : a < b) (ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) : HeatState1D →L[ℂ] ℂ :=
  innerSL ℂ (heatStateFeedbackMode a b hab ca cb α hα hα_lt)

theorem heatOutputInjectionFunctional_def (a b : ℝ) (hab : a < b) (ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    heatOutputInjectionFunctional a b hab ca cb α hα hα_lt =
      innerSL ℂ (heatStateFeedbackMode a b hab ca cb α hα hα_lt) := by
  unfold heatOutputInjectionFunctional; rfl

/-- Bounded similarity isomorphism $S_{\mathrm{sim}} : X \simeqL[\mathbb{C}] X$
($S_{\mathrm{sim}} x = x + \Phi(x) e_0$). -/
def heatOutputInjectionEquiv1D (a b : ℝ) (hab : a < b) (ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) : HeatState1D ≃L[ℂ] HeatState1D :=
  rankOnePerturbEquiv (heatStateFeedbackMode a b hab ca cb α hα hα_lt) (heatBasis1D 0) (by
    simp [inner_heatBasis1D_right])

@[simp] theorem heatOutputInjectionEquiv1D_apply (a b : ℝ) (hab : a < b) (ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (x : HeatState1D) (k : ℕ) :
    heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt x k =
      x k + heatOutputInjectionFunctional a b hab ca cb α hα hα_lt x * heatBasis1D 0 k := by
  rw [heatOutputInjectionEquiv1D, rankOnePerturbEquiv_apply, lp.coeFn_add, lp.coeFn_smul]
  simp [heatOutputInjectionFunctional]

@[simp] theorem heatOutputInjectionEquiv1D_symm_apply (a b : ℝ) (hab : a < b) (ca cb α : ℝ)
    (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2) (y : HeatState1D) (k : ℕ) :
    (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm y k =
      y k - heatOutputInjectionFunctional a b hab ca cb α hα hα_lt y * heatBasis1D 0 k := by
  rw [heatOutputInjectionEquiv1D, rankOnePerturbEquiv_symm_apply, lp.coeFn_sub, lp.coeFn_smul]
  simp [heatOutputInjectionFunctional]

theorem mem_shiftedHeatGenerator_domain_iff (a b α : ℝ) (hα : 0 < α) (x : HeatState1D) :
    x ∈ (lpDiagGenerator (shiftedHeatMultiplier a b α hα)).domain ↔
      x ∈ (heatGenerator1D a b).domain := by
  rw [mem_lpDiagGenerator_domain_iff, heatGenerator1D_mem_domain_iff,
    memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h
    by_cases hk : k = 0
    · subst hk
      simp only [neumannMultiplier_zero, NNReal.coe_zero, ofReal_zero, neg_zero, zero_mul,
        norm_zero, ENNReal.toReal_ofNat, Real.rpow_ofNat, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
    · simp [hk, shiftedHeatMultiplier]
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_single_zero (‖-(shiftedHeatMultiplier a b α hα 0 : ℂ) * x 0‖ ^
        (2 : ℝ≥0∞).toReal)).add h)
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, shiftedHeatMultiplier]

/-- Summability of `heatStateFeedbackMode` in $\ell^1(\mathbb{N}; \mathbb{C})$. -/
theorem summable_heatStateFeedbackMode (a b : ℝ) (hab : a < b) (ba bb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    Summable fun k : ℕ ↦ heatStateFeedbackMode a b hab ba bb α hα hα_lt k := by
  have hc0 : 0 < (Real.pi / (b - a)) ^ 2 - α := sub_pos.mpr hα_lt
  let m_sub : ℕ → ℝ≥0 := fun k ↦ ⟨if k = 0 then 1 else (neumannMultiplier a b k : ℝ) - α, by
    split_ifs with hk; · exact zero_le_one
    · exact sub_nonneg.mpr (hα_lt.le.trans (neumannMultiplier_ge_first hk))⟩
  have hm_sub : ∀ k : ℕ, k ≠ 0 →
      ((Real.pi / (b - a)) ^ 2 - α) * ((k : ℝ) ^ 2) ≤ (m_sub k : ℝ) := by
    intro k hk; change (if k = 0 then 1 else (neumannMultiplier a b k : ℝ) - α) ≥ _
    simp only [hk, ↓reduceIte]
    have h1 := neumannMultiplier_sq_bound (a := a) (b := b) k
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hs := summable_weight_mul_inv_add_sq_bound hc0 hm_sub 0
    (fun k ↦ if k = 0 then 0 else -((α * neumannControlWeight a b ba bb k) /
      neumannControlWeight a b ba bb 0))
    (W := |α| * ((|ba| + |bb|) * max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a)))) /
      |neumannControlWeight a b ba bb 0|)
    (fun k ↦ by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte, abs_zero]; positivity
      · simp only [hk, ↓reduceIte, abs_neg, abs_div, abs_mul]; gcongr
        exact abs_neumannControlWeight_le hab ba bb k)
  convert hs using 1; ext k
  by_cases hk : k = 0
  · simp [heatModeReal, m_sub, hk]
  · have hm_val : (m_sub k : ℝ) = (neumannMultiplier a b k : ℝ) - α := by
      simp only [m_sub, hk, ↓reduceIte]; rfl
    simp only [heatStateFeedbackMode_apply, heatModeReal, hk, ↓reduceIte, hm_val, zero_add]
    push_cast; rw [div_eq_mul_inv, mul_inv]; ring

theorem summable_abs_heatModeReal (a b : ℝ) (hab : a < b) (wa wb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    Summable fun k : ℕ ↦ |heatModeReal a b wa wb α k| := by
  have hs := summable_norm_iff.mpr (summable_heatStateFeedbackMode a b hab wa wb α hα hα_lt)
  refine hs.congr fun k ↦ ?_
  rw [heatStateFeedbackMode_apply, Complex.norm_real, Real.norm_eq_abs]

/-- Scalar stabilized transfer function $p_K(\lambda)$ (`line 380, 795`) for the 1D Neumann
heat equation under $K_0$ (and equivalently $p_L(\lambda)$ under $L$). -/
def heatScalarPK1D (a b ba bb ca cb α : ℝ) (lambda : ℂ) : ℂ :=
  ((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ) *
      (lambda + (α : ℂ))⁻¹ +
    (lambda * (lambda + (α : ℂ))⁻¹) *
      ∑' k : ℕ, if k = 0 then 0
        else (dirichletObsWeight a b ca cb k : ℂ) *
          ((neumannControlWeight a b ba bb k : ℂ) *
            (lambda + (neumannMultiplier a b k : ℂ))⁻¹)

theorem heatScalarPK1D_def (a b ba bb ca cb α : ℝ) (lambda : ℂ) :
    heatScalarPK1D a b ba bb ca cb α lambda =
      ((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ) *
          (lambda + (α : ℂ))⁻¹ +
        (lambda * (lambda + (α : ℂ))⁻¹) *
          ∑' k : ℕ, if k = 0 then 0
            else (dirichletObsWeight a b ca cb k : ℂ) *
              ((neumannControlWeight a b ba bb k : ℂ) *
                (lambda + (neumannMultiplier a b k : ℂ))⁻¹) := by
  unfold heatScalarPK1D; rfl

/-! ### 2. Observation and Algebraic Identities for the Output-Injection Similarity -/

/-- Exact coordinate relation linking `dirichletObsWeight`, `heatModeReal`, and
`shiftedHeatMultiplier`:
$-(\alpha / \gamma_0) \gamma_k + \alpha v_{L, k}^{\mathbb{R}} = -\alpha \delta_{k, 0} +
m_{K, k} v_{L, k}^{\mathbb{R}}$ for all $k \in \mathbb{N}$. -/
theorem heatModeReal_shifted_rel {a b ca cb α : ℝ} (hab : a < b) (hca : ca + cb ≠ 0)
    (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2) (k : ℕ) :
    -(α / dirichletObsWeight a b ca cb 0) * dirichletObsWeight a b ca cb k +
        α * heatModeReal a b ca cb α k =
      (if k = 0 then -α else 0) +
        (shiftedHeatMultiplier a b α hα k : ℝ) * heatModeReal a b ca cb α k := by
  have hγ0 : dirichletObsWeight a b ca cb 0 ≠ 0 := dirichletObsWeight_zero_ne_zero hab hca
  have hw_eq (j : ℕ) : neumannControlWeight a b ca cb j = dirichletObsWeight a b ca cb j :=
    (neumannControlWeight_def a b ca cb j).trans (dirichletObsWeight_def a b ca cb j).symm
  by_cases hk : k = 0
  · subst hk
    simp only [heatModeReal_zero, mul_zero, add_zero, ↓reduceIte]
    field_simp [hγ0]
  · simp only [heatModeReal, shiftedHeatMultiplier, hk, ↓reduceIte, zero_add, hw_eq]
    have hsub : (neumannMultiplier a b k : ℝ) - α ≠ 0 :=
      (sub_pos.mpr (lt_of_lt_of_le hα_lt (neumannMultiplier_ge_first hk))).ne'
    field_simp [hγ0, hsub]
    ring

theorem heatOutputInjectionFunctional_eq_tsum (a b : ℝ) (hab : a < b) (ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (z : HeatState1D) :
    heatOutputInjectionFunctional a b hab ca cb α hα hα_lt z =
      ∑' k : ℕ, (heatModeReal a b ca cb α k : ℂ) * z k := by
  rw [heatOutputInjectionFunctional, innerSL_apply_apply, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [RCLike.inner_apply, heatStateFeedbackMode_apply, Complex.conj_ofReal, mul_comm]

theorem heatBasis1D_zero_mem_obsLambda_domain (a b : ℝ) (hab : a < b) (ca cb : ℝ) :
    heatBasis1D 0 ∈ (heatObsLambda1D a b hab ca cb).domain := by
  change Summable fun k : ℕ ↦ heatBasis1D 0 k
  exact (summable_single_zero (1 : ℂ)).congr fun k ↦ by simp [heatBasis1D_apply]

theorem heatObsLambda1D_heatBasis1D_zero (a b : ℝ) (hab : a < b) (ca cb : ℝ) :
    heatObsLambda1D a b hab ca cb
      ⟨heatBasis1D 0, heatBasis1D_zero_mem_obsLambda_domain a b hab ca cb⟩ =
      (dirichletObsWeight a b ca cb 0 : ℂ) • scalarOne := by
  refine PiLp.ext fun i ↦ ?_
  rw [Fin.eq_zero i, heatObsLambda1D_apply_zero, PiLp.smul_apply, scalarOne_apply, smul_eq_mul,
    mul_one, tsum_eq_single 0 (fun k hk ↦ by simp [heatBasis1D_apply, hk])]
  simp [heatBasis1D_apply]

/-- Observation $\Lambda$-extension formula under $e_L = S_{\mathrm{sim}}^{-1}$:
for every $z \in D(C_\Lambda)$, $e_L z \in D(C_\Lambda)$ and
$C_\Lambda(e_L z) = C_\Lambda z - (\gamma_0 \Phi(z)) \cdot 1$. -/
theorem heatObsLambda1D_eL_eq (a b : ℝ) (hab : a < b) (ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) {z : HeatState1D}
    (hz : z ∈ (heatObsLambda1D a b hab ca cb).domain) :
    ∃ hze : (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm z ∈
        (heatObsLambda1D a b hab ca cb).domain,
      heatObsLambda1D a b hab ca cb
          ⟨(heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm z, hze⟩ =
        heatObsLambda1D a b hab ca cb ⟨z, hz⟩ -
          ((dirichletObsWeight a b ca cb 0 : ℂ) *
            heatOutputInjectionFunctional a b hab ca cb α hα hα_lt z) • scalarOne := by
  let eL := (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
  let phiL := heatOutputInjectionFunctional a b hab ca cb α hα hα_lt
  have hval : eL z = z - phiL z • heatBasis1D 0 := rankOnePerturbEquiv_symm_apply _ _ _ z
  have hze : eL z ∈ (heatObsLambda1D a b hab ca cb).domain := by
    rw [hval]
    exact (heatObsLambda1D a b hab ca cb).domain.sub_mem hz
      ((heatObsLambda1D a b hab ca cb).domain.smul_mem (phiL z)
        (heatBasis1D_zero_mem_obsLambda_domain a b hab ca cb))
  refine ⟨hze, ?_⟩
  have hsub : (⟨eL z, hze⟩ : (heatObsLambda1D a b hab ca cb).domain) =
      ⟨z, hz⟩ - phiL z • ⟨heatBasis1D 0, heatBasis1D_zero_mem_obsLambda_domain a b hab ca cb⟩ :=
    Subtype.ext hval
  rw [hsub, (heatObsLambda1D a b hab ca cb).map_sub, (heatObsLambda1D a b hab ca cb).map_smul,
    heatObsLambda1D_heatBasis1D_zero, smul_smul, mul_comm]

/-- Domain inclusion $D(A_L) \subseteq D(A)$ (`Remark 2.2`). -/
theorem heatOutputInjection_domain_le_generator (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ)
    (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    ((conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
      (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm).complexGenerator
      (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) _)).domain ≤
      (heatRegularSystem1D a b hab ba bb ca cb).generator.domain := by
  intro x hx
  rw [conjSemigroup_mem_complexGenerator_domain_iff
    (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα)),
    lpDiagSemigroup_complexGenerator_eq, ContinuousLinearEquiv.symm_symm,
    mem_shiftedHeatGenerator_domain_iff] at hx
  have hx_eq : x = heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt x -
      heatOutputInjectionFunctional a b hab ca cb α hα hα_lt x • heatBasis1D 0 := by
    ext k
    simp [heatOutputInjectionEquiv1D, rankOnePerturbEquiv_apply, heatOutputInjectionFunctional]
  have hxA : x ∈ (heatGenerator1D a b).domain := by
    rw [hx_eq]
    exact (heatGenerator1D a b).domain.sub_mem hx
      ((heatGenerator1D a b).domain.smul_mem _
        (heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) 0))
  have hgen_eq : (heatRegularSystem1D a b hab ba bb ca cb).generator = heatGenerator1D a b :=
    heatSemigroup1D_complexGenerator_eq a b
  rwa [hgen_eq]

/-! ### 3. Unforced and State-Input Observation $L^2$-Regularity for $T_L(t)$ -/

private theorem memL2Loc_and_unit_bound_sub_corr (γ0 : ℝ) (phiL : HeatState1D →L[ℂ] ℂ)
    {y_diag : ℝ → EuclideanSpace ℂ (Fin 1)} {g : ℝ → HeatState1D}
    {C1 C2 Q : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hQ : 0 ≤ Q)
    (hy_diag : MemL2Loc y_diag) (hg_cont : ContinuousOn g (Ici 0))
    (hy_b : ∫ t in Ioc 0 1, ‖y_diag t‖ ^ 2 ≤ C1 ^ 2 * Q)
    (hg_b : ∀ t ∈ Ioc 0 1, ‖g t‖ ^ 2 ≤ C2 ^ 2 * Q) :
    let y := fun t ↦ y_diag t - ((γ0 : ℂ) * phiL (g t)) • scalarOne
    MemL2Loc y ∧
      ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤
        (Real.sqrt 2 * (C1 + |γ0| * ‖phiL‖ * C2)) ^ 2 * Q := by
  intro y
  let y_corr : ℝ → EuclideanSpace ℂ (Fin 1) := fun t ↦ ((γ0 : ℂ) * phiL (g t)) • scalarOne
  have hy_corr_cont : ContinuousOn y_corr (Ici 0) :=
    (continuousOn_const.mul (phiL.continuous.comp_continuousOn hg_cont)).smul continuousOn_const
  have hy_corr_l2 : MemL2Loc y_corr := MemL2Loc.of_continuousOn hy_corr_cont
  have hy_l2 : MemL2Loc y := hy_diag.sub hy_corr_l2
  refine ⟨hy_l2, ?_⟩
  let K : ℝ := |γ0| * ‖phiL‖ * C2
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hcorr_pt : ∀ t ∈ Ioc 0 1, ‖y_corr t‖ ^ 2 ≤ K ^ 2 * Q := fun t ht ↦ by
    have hn : ‖y_corr t‖ ≤ |γ0| * ‖phiL‖ * ‖g t‖ := by
      dsimp only [y_corr]
      rw [norm_smul, norm_scalarOne, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (phiL.le_opNorm (g t)) (abs_nonneg γ0)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    calc ‖y_corr t‖ ^ 2
        ≤ (|γ0| * ‖phiL‖) ^ 2 * ‖g t‖ ^ 2 := by rw [mul_pow] at hsq; exact hsq
      _ ≤ (|γ0| * ‖phiL‖) ^ 2 * (C2 ^ 2 * Q) :=
          mul_le_mul_of_nonneg_left (hg_b t ht) (sq_nonneg _)
      _ = K ^ 2 * Q := by dsimp [K]; ring
  have hcorr_int : ∫ t in Ioc 0 1, ‖y_corr t‖ ^ 2 ≤ K ^ 2 * Q := by
    calc ∫ t in Ioc 0 1, ‖y_corr t‖ ^ 2
        ≤ ∫ _ in Ioc 0 1, (K ^ 2 * Q) :=
          setIntegral_mono_on (hy_corr_l2.2 1 zero_lt_one) (integrableOn_Ioc_const 1 (K ^ 2 * Q))
            measurableSet_Ioc hcorr_pt
      _ = K ^ 2 * Q := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
  have hsum_int : ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤
      2 * (∫ t in Ioc 0 1, ‖y_diag t‖ ^ 2) + 2 * (∫ t in Ioc 0 1, ‖y_corr t‖ ^ 2) := by
    have hi1 := (hy_diag.2 1 zero_lt_one).const_mul 2
    have hi2 := (hy_corr_l2.2 1 zero_lt_one).const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_mono_ae (hy_l2.2 1 zero_lt_one) (hi1.add hi2) (Eventually.of_forall fun t ↦ ?_)
    dsimp only [y, Pi.add_apply]
    have htri := norm_sub_le (y_diag t) (y_corr t)
    nlinarith [norm_nonneg (y_diag t - y_corr t), norm_nonneg (y_diag t), norm_nonneg (y_corr t),
      sq_nonneg (‖y_diag t‖ - ‖y_corr t‖)]
  have hsq_c : (Real.sqrt 2 * (C1 + K)) ^ 2 = 2 * (C1 + K) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq_c]
  have hcross : 0 ≤ 4 * C1 * K * Q := by positivity
  linarith

theorem norm_lpDiagSemigroup_realOperator_le (m : ℕ → ℝ≥0) {t : ℝ} (ht : 0 ≤ t)
    (z : HeatState1D) :
    ‖(lpDiagSemigroup m).realOperator t z‖ ≤ ‖z‖ := by
  have hsq : ‖(lpDiagSemigroup m).realOperator t z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [heatState1D_norm_sq_eq, heatState1D_norm_sq_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (heatState1D_summable_norm_sq _) (heatState1D_summable_norm_sq z)
    rw [lpDiagSemigroup_realOperator_apply m ht z k, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    have he1 : Real.exp (-(t * (m k : ℝ))) ^ 2 ≤ 1 := by
      have h1 : Real.exp (-(t * (m k : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (m k).2))
      nlinarith [Real.exp_pos (-(t * (m k : ℝ)))]
    nlinarith [sq_nonneg ‖z k‖]
  nlinarith [norm_nonneg ((lpDiagSemigroup m).realOperator t z), norm_nonneg z]

/-- Unforced observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$ admissibility for
$T_L(t)$. -/
theorem heatOutputInjection_unforced_obs_l2 (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ)
    (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    let eL := (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
    let TL := conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα)) eL
    let sys := heatRegularSystem1D a b hab ba bb ca cb
    ∃ C_Lobs : ℝ, 0 ≤ C_Lobs ∧ ∀ x0 : HeatState1D,
      ∃ y : ℝ → EuclideanSpace ℂ (Fin 1), MemL2Loc y ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : TL.realOperator t x0 ∈ sys.obsLambda.domain,
            y t = sys.obsLambda ⟨TL.realOperator t x0, hx⟩) ∧
        ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_Lobs ^ 2 * ‖x0‖ ^ 2 := by
  intro eL TL sys
  let mK := shiftedHeatMultiplier a b α hα
  let phiL := heatOutputInjectionFunctional a b hab ca cb α hα hα_lt
  let γ0 := dirichletObsWeight a b ca cb 0
  have hc0 : 0 < min α ((Real.pi / (b - a)) ^ 2) := lt_min hα (pi_div_len_sq_pos hab)
  obtain ⟨C0, hC0_nn, hdiag⟩ := lpDiag_unforced_obs_l2 mK hc0
    (fun k _ ↦ shiftedHeatMultiplier_sq_bound hα k)
    (dirichletObsWeight a b ca cb) (by have hlen := sub_pos.mpr hab; positivity)
    (abs_dirichletObsWeight_le hab ca cb)
  let N_ei : ℝ := ‖eL.symm.toContinuousLinearMap‖
  let C1 : ℝ := C0 * N_ei
  have hC1_nn : 0 ≤ C1 := mul_nonneg hC0_nn (norm_nonneg _)
  refine ⟨Real.sqrt 2 * (C1 + |γ0| * ‖phiL‖ * N_ei), by positivity, fun x0 ↦ ?_⟩
  let z0 : HeatState1D := eL.symm x0
  have hz0_norm : ‖z0‖ ^ 2 ≤ N_ei ^ 2 * ‖x0‖ ^ 2 := by
    have h1 : ‖z0‖ ≤ N_ei * ‖x0‖ := eL.symm.toContinuousLinearMap.le_opNorm x0
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨y_diag, hy_diag_l2, hy_diag_ae, hy_diag_b⟩ := hdiag z0
  let g : ℝ → HeatState1D := fun t ↦ (lpDiagSemigroup mK).realOperator t z0
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((lpDiagSemigroup mK).continuous_realOperator_apply z0).continuousOn
  have hy_b' : ∫ t in Ioc 0 1, ‖y_diag t‖ ^ 2 ≤ C1 ^ 2 * ‖x0‖ ^ 2 :=
    hy_diag_b.trans (by
      calc C0 ^ 2 * ‖z0‖ ^ 2 ≤ C0 ^ 2 * (N_ei ^ 2 * ‖x0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hz0_norm (sq_nonneg C0)
        _ = C1 ^ 2 * ‖x0‖ ^ 2 := by dsimp [C1]; ring)
  have hg_b : ∀ t ∈ Ioc 0 1, ‖g t‖ ^ 2 ≤ N_ei ^ 2 * ‖x0‖ ^ 2 := fun t ht ↦ by
    have hn := norm_lpDiagSemigroup_realOperator_le mK ht.1.le z0
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hz0_norm
  obtain ⟨hy_l2, hy_b⟩ := memL2Loc_and_unit_bound_sub_corr γ0 phiL hC1_nn (norm_nonneg _)
    (sq_nonneg ‖x0‖) hy_diag_l2 hg_cont hy_b' hg_b
  refine ⟨_, hy_l2, ?_, hy_b⟩
  filter_upwards [hy_diag_ae] with t ⟨hgt, hy_t⟩
  obtain ⟨hTL_dom, hobs_eq⟩ := heatObsLambda1D_eL_eq a b hab ca cb α hα hα_lt hgt
  have hTL_eq : TL.realOperator t x0 = eL (g t) := conjSemigroup_realOperator _ eL t x0
  refine ⟨hTL_eq.symm ▸ hTL_dom, ?_⟩
  have hsub_eq : (⟨TL.realOperator t x0, hTL_eq.symm ▸ hTL_dom⟩ :
      (heatObsLambda1D a b hab ca cb).domain) = ⟨eL (g t), hTL_dom⟩ := Subtype.ext hTL_eq
  exact (congrArg₂ (· - ·) hy_t rfl).trans
    (hobs_eq.symm.trans (congrArg (heatObsLambda1D a b hab ca cb) hsub_eq.symm))

/-- Bounded-state-input observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$
admissibility for $\int_0^t T_L(t - s) f(s)\,ds$. -/
theorem heatOutputInjection_stateInput_obs_l2 (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ)
    (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    let eL := (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
    let TL := conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα)) eL
    let sys := heatRegularSystem1D a b hab ba bb ca cb
    ∃ C_Lsio : ℝ, 0 ≤ C_Lsio ∧ ∀ {f : ℝ → HeatState1D}, MemL2Loc f →
      ∃ yf : ℝ → EuclideanSpace ℂ (Fin 1), MemL2Loc yf ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : (∫ s in Ioc 0 t, TL.realOperator (t - s) (f s)) ∈ sys.obsLambda.domain,
            yf t = sys.obsLambda ⟨∫ s in Ioc 0 t, TL.realOperator (t - s) (f s), hx⟩) ∧
        ∫ t in Ioc 0 1, ‖yf t‖ ^ 2 ≤ C_Lsio ^ 2 * ∫ t in Ioc 0 1, ‖f t‖ ^ 2 := by
  intro eL TL sys
  let mK := shiftedHeatMultiplier a b α hα
  let phiL := heatOutputInjectionFunctional a b hab ca cb α hα hα_lt
  let γ0 := dirichletObsWeight a b ca cb 0
  have hc0 : 0 < min α ((Real.pi / (b - a)) ^ 2) := lt_min hα (pi_div_len_sq_pos hab)
  obtain ⟨Cs0, hCs0_nn, hsio⟩ := lpDiag_stateInput_obs_l2 mK hc0
    (fun k _ ↦ shiftedHeatMultiplier_sq_bound hα k)
    (dirichletObsWeight a b ca cb) (by have hlen := sub_pos.mpr hab; positivity)
    (abs_dirichletObsWeight_le hab ca cb)
  obtain ⟨Cd, hCd_nn, hduh_b⟩ := duhamelIntegral_bound_unit (lpDiagSemigroup mK)
  let N_ei : ℝ := ‖eL.symm.toContinuousLinearMap‖
  let C1 : ℝ := Cs0 * N_ei
  let C2 : ℝ := Cd * N_ei
  have hC1_nn : 0 ≤ C1 := mul_nonneg hCs0_nn (norm_nonneg _)
  have hC2_nn : 0 ≤ C2 := mul_nonneg hCd_nn (norm_nonneg _)
  refine ⟨Real.sqrt 2 * (C1 + |γ0| * ‖phiL‖ * C2), by positivity, fun {f} hf ↦ ?_⟩
  let f_diag : ℝ → HeatState1D := fun s ↦ eL.symm.toContinuousLinearMap (f s)
  have hf_diag : MemL2Loc f_diag := hf.comp_clm eL.symm.toContinuousLinearMap
  have hQ_le : ∀ {t : ℝ}, 0 ≤ t →
      (∫ s in Ioc 0 t, ‖f_diag s‖ ^ 2) ≤ N_ei ^ 2 * ∫ s in Ioc 0 t, ‖f s‖ ^ 2 :=
    fun {t} ht ↦ by
      rw [← integral_const_mul]
      refine integral_mono_ae (hf_diag.integrableOn_norm_sq ht)
        ((hf.integrableOn_norm_sq ht).const_mul (N_ei ^ 2)) (Eventually.of_forall fun s ↦ ?_)
      dsimp only [f_diag]
      have h1 := eL.symm.toContinuousLinearMap.le_opNorm (f s)
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨y_diag, hy_diag_l2, hy_diag_ae, hy_diag_b⟩ := hsio hf_diag
  let g : ℝ → HeatState1D := duhamelIntegral (lpDiagSemigroup mK) f_diag
  have hg_cont : ContinuousOn g (Ici 0) :=
    duhamelIntegral_continuousOn (lpDiagSemigroup mK) hf_diag
  let Q : ℝ := ∫ s in Ioc 0 1, ‖f s‖ ^ 2
  have hQ_nn : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hy_b' : ∫ t in Ioc 0 1, ‖y_diag t‖ ^ 2 ≤ C1 ^ 2 * Q :=
    hy_diag_b.trans (by
      calc Cs0 ^ 2 * ∫ s in Ioc 0 1, ‖f_diag s‖ ^ 2
          ≤ Cs0 ^ 2 * (N_ei ^ 2 * Q) :=
            mul_le_mul_of_nonneg_left (hQ_le zero_le_one) (sq_nonneg Cs0)
        _ = C1 ^ 2 * Q := by dsimp [C1]; ring)
  have hg_b : ∀ t ∈ Ioc 0 1, ‖g t‖ ^ 2 ≤ C2 ^ 2 * Q := fun t ht ↦ by
    have h1 := hduh_b ht.1.le ht.2 hf_diag
    have hsub : (∫ s in Ioc 0 t, ‖f s‖ ^ 2) ≤ Q :=
      setIntegral_mono_set (hf.integrableOn_norm_sq zero_le_one)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
    calc ‖g t‖ ^ 2 ≤ Cd ^ 2 * ∫ s in Ioc 0 t, ‖f_diag s‖ ^ 2 := h1
      _ ≤ Cd ^ 2 * (N_ei ^ 2 * ∫ s in Ioc 0 t, ‖f s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hQ_le ht.1.le) (sq_nonneg Cd)
      _ ≤ Cd ^ 2 * (N_ei ^ 2 * Q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (sq_nonneg N_ei)) (sq_nonneg Cd)
      _ = C2 ^ 2 * Q := by dsimp [C2]; ring
  obtain ⟨hy_l2, hy_b⟩ := memL2Loc_and_unit_bound_sub_corr γ0 phiL hC1_nn hC2_nn hQ_nn
    hy_diag_l2 hg_cont hy_b' hg_b
  refine ⟨_, hy_l2, ?_, hy_b⟩
  filter_upwards [hy_diag_ae, ae_restrict_mem measurableSet_Ioi] with t ⟨hgt, hy_t⟩ ht_mem
  have ht_pos : 0 < t := ht_mem
  obtain ⟨hTL_dom, hobs_eq⟩ := heatObsLambda1D_eL_eq a b hab ca cb α hα hα_lt hgt
  have hint_eq : (∫ s in Ioc 0 t, TL.realOperator (t - s) (f s)) = eL (g t) := by
    have hfun : (fun s ↦ TL.realOperator (t - s) (f s)) =
        fun s ↦ eL.toContinuousLinearMap ((lpDiagSemigroup mK).realOperator (t - s) (f_diag s)) :=
      funext fun s ↦ conjSemigroup_realOperator _ eL (t - s) (f s)
    rw [hfun]
    exact eL.toContinuousLinearMap.integral_comp_comm
      (integrableOn_duhamel_integrand (lpDiagSemigroup mK) hf_diag ht_pos.le)
  refine ⟨hint_eq.symm ▸ hTL_dom, ?_⟩
  have hsub_eq : (⟨∫ s in Ioc 0 t, TL.realOperator (t - s) (f s), hint_eq.symm ▸ hTL_dom⟩ :
      (heatObsLambda1D a b hab ca cb).domain) = ⟨eL (g t), hTL_dom⟩ := Subtype.ext hint_eq
  exact (congrArg₂ (· - ·) hy_t rfl).trans
    (hobs_eq.symm.trans (congrArg (heatObsLambda1D a b hab ca cb) hsub_eq.symm))

/-! ### 4. Output-Injection Boundary Input Map $\Phi_{L, t}$ and Weak PDE Identity -/

/-- Effective boundary control weights $\tilde{\beta}_k = (S_{\mathrm{sim}} B)_k$:
$\tilde{\beta}_0 = \beta_0 + \sum_{j=0}^\infty v_{L, j}^{\mathbb{R}} \beta_j$ and
$\tilde{\beta}_k = \beta_k$ for $k \ge 1$. -/
def outputInjectionControlWeight (a b ba bb ca cb α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then neumannControlWeight a b ba bb 0 +
      ∑' j : ℕ, heatModeReal a b ca cb α j * neumannControlWeight a b ba bb j
  else neumannControlWeight a b ba bb k

/-- Uniform bound on `|outputInjectionControlWeight a b ba bb ca cb α k|`. -/
def outputInjectionControlWeightBound (a b ba bb ca cb α : ℝ) : ℝ :=
  max |outputInjectionControlWeight a b ba bb ca cb α 0|
    ((|ba| + |bb|) * max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a))))

theorem abs_outputInjectionControlWeight_le {a b : ℝ} (hab : a < b) (ba bb ca cb α : ℝ) (k : ℕ) :
    |outputInjectionControlWeight a b ba bb ca cb α k| ≤
      outputInjectionControlWeightBound a b ba bb ca cb α := by
  by_cases hk : k = 0
  · subst hk; exact le_max_left _ _
  · simp only [outputInjectionControlWeight, hk, ↓reduceIte]
    exact (abs_neumannControlWeight_le hab ba bb k).trans (le_max_right _ _)

/-- Diagonalized admissible boundary channel on `lpDiagSemigroup (shiftedHeatMultiplier a b α hα)`
with control weights `outputInjectionControlWeight`. -/
def heatOutputInjectionDiagChannel1D (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ) (hα : 0 < α) :
    AdmissibleControlOperator (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
      (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα))
      (heatObsLambda1D a b hab ca cb) (EuclideanSpace ℂ (Fin 1)) :=
  lpBoundaryChannel (shiftedHeatMultiplier a b α hα)
    (lt_min hα (pi_div_len_sq_pos hab))
    (fun k _ ↦ shiftedHeatMultiplier_sq_bound hα k)
    (dirichletObsWeight a b ca cb)
    (by have hlen := sub_pos.mpr hab; positivity)
    (abs_dirichletObsWeight_le hab ca cb)
    (outputInjectionControlWeight a b ba bb ca cb α)
    (le_trans (abs_nonneg _) (le_max_left _ _))
    (abs_outputInjectionControlWeight_le hab ba bb ca cb α)

/-- Input-to-state map $\Phi_{L, t} u = e_L (\Phi_{\mathrm{diag}, t} u)$ for the output-injection
stabilized 1D Neumann heat system `(A + L C_Λ, B, C_Λ, 0)`. -/
def heatOutputInjectionInputMap1D (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (t : ℝ)
    (u : ℝ → EuclideanSpace ℂ (Fin 1)) : HeatState1D :=
  (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
    ((heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα).inputMap t u)

theorem heatOutputInjectionInputMap1D_def (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (t : ℝ)
    (u : ℝ → EuclideanSpace ℂ (Fin 1)) :
    heatOutputInjectionInputMap1D a b hab ba bb ca cb α hα hα_lt t u =
      (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
        ((heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα).inputMap t u) := by
  unfold heatOutputInjectionInputMap1D; rfl

/-- Output $L^2_{\mathrm{loc}}$ regularity, unit-interval $L^2$ admissibility, and weak PDE
integral identity against $\phi \in D(A^*)$ for `heatOutputInjectionInputMap1D`. -/
theorem heatOutputInjectionInputMap_obs_weak (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ)
    (hca : ca + cb ≠ 0) (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    let sys := heatRegularSystem1D a b hab ba bb ca cb
    let L := heatOutputInjection1D a b ca cb α
    let PhiL := heatOutputInjectionInputMap1D a b hab ba bb ca cb α hα hα_lt
    ∃ C_Lio : ℝ, 0 ≤ C_Lio ∧ ∀ {u : ℝ → EuclideanSpace ℂ (Fin 1)}, MemL2Loc u →
      ∃ yL : ℝ → EuclideanSpace ℂ (Fin 1), MemL2Loc yL ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : PhiL t u ∈ sys.obsLambda.domain,
            yL t = sys.obsLambda ⟨PhiL t u, hx⟩ + sys.feedthrough (u t)) ∧
        ∫ t in Ioc 0 1, ‖yL t‖ ^ 2 ≤ C_Lio ^ 2 * ∫ t in Ioc 0 1, ‖u t‖ ^ 2 ∧
        ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
          ⟪PhiL t u, (phi : HeatState1D)⟫_ℂ =
            ∫ s in Ioc 0 t,
              (⟪PhiL s u, sys.generator.adjoint phi⟫_ℂ +
                ⟪u s, sys.controlAdj phi⟫_ℂ +
                ⟪L (yL s), (phi : HeatState1D)⟫_ℂ) := by
  intro sys L PhiL
  let mK := shiftedHeatMultiplier a b α hα
  let eL := (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
  let phiL := heatOutputInjectionFunctional a b hab ca cb α hα hα_lt
  let chD := heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα
  let γ := dirichletObsWeight a b ca cb
  let β := neumannControlWeight a b ba bb
  let βL := outputInjectionControlWeight a b ba bb ca cb α
  let vR := heatModeReal a b ca cb α
  have hc0 : 0 < min α ((Real.pi / (b - a)) ^ 2) := lt_min hα (pi_div_len_sq_pos hab)
  have hmK : ∀ k : ℕ, k ≠ 0 → min α ((Real.pi / (b - a)) ^ 2) * ((k : ℝ) ^ 2) ≤ (mK k : ℝ) :=
    fun k _ ↦ shiftedHeatMultiplier_sq_bound hα k
  have hBL_nn : 0 ≤ outputInjectionControlWeightBound a b ba bb ca cb α :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  have hBL_le := abs_outputInjectionControlWeight_le hab ba bb ca cb α
  obtain ⟨C1, hC1_nn, htraj_io⟩ := chD.traj_obs_l2
  obtain ⟨C2, hC2_nn, hin_b⟩ := chD.inputMap_bound_unit
  refine ⟨Real.sqrt 2 * (C1 + |γ 0| * ‖phiL‖ * C2), by positivity, fun {u} hu ↦ ?_⟩
  let z : ℝ → HeatState1D := fun t ↦ chD.inputMap t u
  obtain ⟨y_diag, hy_diag_l2, hy_diag_ae, hy_diag_b⟩ := htraj_io hu
  have hz_cont : ContinuousOn z (Ici 0) := chD.inputMap_continuousOn hu
  let Q : ℝ := ∫ s in Ioc 0 1, ‖u s‖ ^ 2
  have hQ_nn : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hz_b : ∀ t ∈ Ioc 0 1, ‖z t‖ ^ 2 ≤ C2 ^ 2 * Q := fun t ht ↦ by
    have h1 := hin_b ht.1.le ht.2 hu
    have hsub : (∫ s in Ioc 0 t, ‖u s‖ ^ 2) ≤ Q :=
      setIntegral_mono_set (hu.integrableOn_norm_sq zero_le_one)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
    exact h1.trans (mul_le_mul_of_nonneg_left hsub (sq_nonneg C2))
  obtain ⟨hyL_l2, hyL_b⟩ := memL2Loc_and_unit_bound_sub_corr (γ 0) phiL hC1_nn hC2_nn hQ_nn
    hy_diag_l2 hz_cont hy_diag_b hz_b
  let yL : ℝ → EuclideanSpace ℂ (Fin 1) :=
    fun t ↦ y_diag t - ((γ 0 : ℂ) * phiL (z t)) • scalarOne
  have hyL_ae : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∃ hx : PhiL t u ∈ sys.obsLambda.domain,
        yL t = sys.obsLambda ⟨PhiL t u, hx⟩ + sys.feedthrough (u t) := by
    filter_upwards [hy_diag_ae] with t ⟨hzt, hyt⟩
    obtain ⟨hPhi_dom, hobs_eq⟩ := heatObsLambda1D_eL_eq a b hab ca cb α hα hα_lt hzt
    refine ⟨hPhi_dom, ?_⟩
    have hfeed0 : chD.feedthrough (u t) = 0 := rfl
    have hsys_feed0 : sys.feedthrough (u t) = 0 := rfl
    rw [hfeed0, add_zero] at hyt
    rw [hsys_feed0, add_zero]
    exact (congrArg₂ (· - ·) hyt rfl).trans hobs_eq.symm
  refine ⟨yL, hyL_l2, hyL_ae, hyL_b, fun t phi ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hz0 : PhiL 0 u = 0 := by
      dsimp only [PhiL, heatOutputInjectionInputMap1D]
      rw [chD.inputMap_nonpos u le_rfl, map_zero]
    rw [hz0, inner_zero_left]
    simp
  · have hgen_sys : sys.generator = heatGenerator1D a b :=
      heatSemigroup1D_complexGenerator_eq a b
    have hadj_sys : sys.generator.adjoint = (heatGenerator1D a b).adjoint :=
      congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ T.adjoint) hgen_sys
    have hadj_m : (heatGenerator1D a b).adjoint = heatGenerator1D a b :=
      lpDiagGenerator_adjoint_eq (neumannMultiplier a b)
    have hadj_mK : ((lpDiagSemigroup mK).complexGenerator
        (lpDiagSemigroup_isComplexLinear mK)).adjoint = lpDiagGenerator mK := by
      rw [lpDiagSemigroup_complexGenerator_eq, lpDiagGenerator_adjoint_eq]
    have hphi_m : (phi : HeatState1D) ∈ (heatGenerator1D a b).domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (phi : HeatState1D) ∈ T.domain)
        (hadj_sys.trans hadj_m)).mp phi.property
    have hphi_mK_dom : (phi : HeatState1D) ∈ (lpDiagGenerator mK).domain :=
      (mem_shiftedHeatGenerator_domain_iff a b α hα (phi : HeatState1D)).mpr hphi_m
    have hphi_adjK : (phi : HeatState1D) ∈
        ((lpDiagSemigroup mK).complexGenerator
          (lpDiagSemigroup_isComplexLinear mK)).adjoint.domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (phi : HeatState1D) ∈ T.domain)
        hadj_mK.symm).mp hphi_mK_dom
    let phiK : ((lpDiagSemigroup mK).complexGenerator
        (lpDiagSemigroup_isComplexLinear mK)).adjoint.domain := ⟨(phi : HeatState1D), hphi_adjK⟩
    let phiA : (heatGenerator1D a b).adjoint.domain :=
      ⟨(phi : HeatState1D), (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦
        (phi : HeatState1D) ∈ T.domain) hadj_m.symm).mp hphi_m⟩
    have hw_diag := chD.inputMap_weak hu t phiK ht_pos.le
    have hmode_weak : ∀ k : ℕ,
        starRingEnd ℂ (z t k) * (vR k : ℂ) =
          ∫ s in Ioc 0 t,
            (-((mK k : ℝ) * vR k : ℂ) * starRingEnd ℂ (z s k) +
              ((vR k * β k : ℝ) : ℂ) * starRingEnd ℂ (u s 0)) := fun k ↦ by
      have hb_dom : heatBasis1D k ∈ ((lpDiagSemigroup mK).complexGenerator
          (lpDiagSemigroup_isComplexLinear mK)).adjoint.domain :=
        (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ heatBasis1D k ∈ T.domain)
          hadj_mK.symm).mp (heatBasis1D_mem_lpDiagGenerator_domain mK k)
      let bk : ((lpDiagSemigroup mK).complexGenerator
          (lpDiagSemigroup_isComplexLinear mK)).adjoint.domain := ⟨heatBasis1D k, hb_dom⟩
      have hwk : starRingEnd ℂ (z t k) * (vR k : ℂ) =
          (∫ s in Ioc 0 t, (⟪z s, ((lpDiagSemigroup mK).complexGenerator
            (lpDiagSemigroup_isComplexLinear mK)).adjoint bk⟫_ℂ +
            ⟪u s, chD.controlAdj bk⟫_ℂ)) * (vR k : ℂ) :=
        ((congrArg (· * (vR k : ℂ)) (inner_heatBasis1D_right k (z t))).symm).trans
          (congrArg (· * (vR k : ℂ)) (chD.inputMap_weak hu t bk ht_pos.le))
      rw [← integral_mul_const] at hwk
      refine hwk.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
      have hadj_bk : ((lpDiagSemigroup mK).complexGenerator
          (lpDiagSemigroup_isComplexLinear mK)).adjoint bk = -(mK k : ℂ) • heatBasis1D k := by
        rw [linearPMap_apply_eq hadj_mK bk
          ⟨heatBasis1D k, heatBasis1D_mem_lpDiagGenerator_domain mK k⟩ rfl]
        exact lpDiagGenerator_apply_heatBasis1D mK k
      have hctrl_bk : ⟪u s, chD.controlAdj bk⟫_ℂ = (βL k : ℂ) * starRingEnd ℂ (u s 0) := by
        rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          RCLike.inner_apply]
        change (lpWeightControlAdj mK hc0 hmK βL hBL_le bk 0) * starRingEnd ℂ (u s 0) = _
        rw [lpWeightControlAdj_apply_zero, tsum_eq_single k
          (fun j hj ↦ by simp [bk, heatBasis1D_apply, hj])]
        simp [bk, heatBasis1D_apply]
      have hvR_βL : vR k * βL k = vR k * β k := by
        by_cases hk : k = 0
        · subst hk; simp [vR, heatModeReal_zero]
        · simp [βL, outputInjectionControlWeight, hk, β]
      rw [hadj_bk, inner_smul_right, inner_heatBasis1D_right, RCLike.star_def, hctrl_bk]
      have hcast2 : ((vR k * β k : ℝ) : ℂ) = (βL k : ℂ) * (vR k : ℂ) := by
        rw [← hvR_βL, Complex.ofReal_mul, mul_comm]
      rw [hcast2]
      ring
    have hvR_sum : Summable fun k : ℕ ↦ |vR k| :=
      summable_abs_heatModeReal a b hab ca cb α hα hα_lt
    let G_k : ℕ → ℝ → ℂ := fun k s ↦
      -((mK k : ℝ) * vR k : ℂ) * starRingEnd ℂ (z s k) +
        ((vR k * β k : ℝ) : ℂ) * starRingEnd ℂ (u s 0)
    have hGk_int : ∀ k : ℕ, Integrable (G_k k) (volume.restrict (Ioc 0 t)) := fun k ↦ by
      have hz_i : IntegrableOn (fun s ↦ z s k) (Ioc 0 t) volume :=
        (((continuousOn_lpInputMap_coord hc0 hmK hBL_nn hBL_le hu k).mono Icc_subset_Ici_self
          ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hu_i : IntegrableOn (fun s ↦ u s 0) (Ioc 0 t) volume :=
        scalarProj0.integrable_comp ((MemL2Ioc.of_memL2Loc hu ht_pos.le).integrableOn ht_pos.le)
      exact ((Complex.conjCLE.toContinuousLinearMap.integrable_comp hz_i).const_mul _).add
        ((Complex.conjCLE.toContinuousLinearMap.integrable_comp hu_i).const_mul _)
    have h_l1_z : Summable fun k : ℕ ↦ ∫ s in Ioc 0 t, ‖z s k‖ := by
      obtain ⟨_, hlint_sq⟩ := lpInputMap_l1_l2_bound hc0 hmK hBL_nn hBL_le hu ht_pos
      let M_KT : ℝ := t + (1 / min α ((Real.pi / (b - a)) ^ 2)) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹
      let C_u : ℝ := t + (outputInjectionControlWeightBound a b ba bb ca cb α) ^ 2 * M_KT ^ 2 *
        ∫ s in Ioc 0 t, ‖u s‖ ^ 2
      refine summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (c := C_u)
        fun F ↦ ?_
      have hi_k : ∀ k : ℕ, IntegrableOn (fun s ↦ ‖z s k‖) (Ioc 0 t) volume := fun k ↦
        (((continuousOn_lpInputMap_coord hc0 hmK hBL_nn hBL_le hu k).norm.mono Icc_subset_Ici_self
          ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have h1 : ENNReal.ofReal (∑ k ∈ F, ∫ s in Ioc 0 t, ‖z s k‖) ≤ ENNReal.ofReal C_u := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _]
        have hk_eq : ∀ k : ℕ, ENNReal.ofReal (∫ s in Ioc 0 t, ‖z s k‖) =
            ∫⁻ s in Ioc 0 t, ENNReal.ofReal ‖z s k‖ := fun k ↦
          ofReal_integral_eq_lintegral_ofReal (hi_k k) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        have hsum_eq : (∑ k ∈ F, ENNReal.ofReal (∫ s in Ioc 0 t, ‖z s k‖)) =
            ∫⁻ s in Ioc 0 t, ∑ k ∈ F, ENNReal.ofReal ‖z s k‖ := by
          refine (Finset.sum_congr rfl fun k _ ↦ hk_eq k).trans ?_
          exact (finset_lintegral F (f := fun k s ↦ ENNReal.ofReal ‖z s k‖) fun k _ ↦
            ENNReal.measurable_ofReal.comp_aemeasurable (hi_k k).1.aemeasurable).symm
        rw [hsum_eq]
        have hpt_am : ∀ s : ℝ, (∑ k ∈ F, ENNReal.ofReal ‖z s k‖) ≤
            ENNReal.ofReal 1 + (∑' k : ℕ, ENNReal.ofReal ‖z s k‖) ^ 2 := fun s ↦ by
          let S_s := ∑' k : ℕ, ENNReal.ofReal ‖z s k‖
          refine (sum_le_tsum F).trans ?_
          change S_s ≤ ENNReal.ofReal 1 + S_s ^ 2
          by_cases hle1 : S_s ≤ 1
          · rw [ENNReal.ofReal_one]; exact hle1.trans (le_add_right le_rfl)
          · have hgt1 : 1 ≤ S_s := le_of_not_ge hle1
            have hsq_ge : S_s ≤ S_s ^ 2 := by rw [sq]; exact le_mul_of_one_le_right zero_le hgt1
            exact hsq_ge.trans (le_add_left le_rfl)
        calc (∫⁻ s in Ioc 0 t, ∑ k ∈ F, ENNReal.ofReal ‖z s k‖)
            ≤ ∫⁻ s in Ioc 0 t, (ENNReal.ofReal 1 + (∑' k : ℕ, ENNReal.ofReal ‖z s k‖) ^ 2) :=
              lintegral_mono hpt_am
          _ = (∫⁻ _ in Ioc 0 t, ENNReal.ofReal 1) +
                ∫⁻ s in Ioc 0 t, (∑' k : ℕ, ENNReal.ofReal ‖z s k‖) ^ 2 :=
              lintegral_add_left measurable_const _
          _ ≤ ENNReal.ofReal t + ENNReal.ofReal
                ((outputInjectionControlWeightBound a b ba bb ca cb α) ^ 2 * M_KT ^ 2 *
                  ∫ s in Ioc 0 t, ‖u s‖ ^ 2) := by
              refine add_le_add ?_ hlint_sq
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal C_u := by
              rw [← ENNReal.ofReal_add ht_pos.le
                (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))]
      have hCu_nn : 0 ≤ C_u :=
        add_nonneg ht_pos.le (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      exact (ENNReal.ofReal_le_ofReal_iff hCu_nn).mp h1
    let Γ_b : ℝ := (|ca| + |cb|) * max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a)))
    let B_b : ℝ := (|ba| + |bb|) * max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a)))
    let M_mv : ℝ := |α / γ 0| * Γ_b + α * (∑' j : ℕ, |vR j|)
    have hM_mv_nn : 0 ≤ M_mv := by
      have hlen := sub_pos.mpr hab
      have h1 : 0 ≤ ∑' j : ℕ, |vR j| := tsum_nonneg fun _ ↦ abs_nonneg _
      dsimp [M_mv, Γ_b]; positivity
    have hmv_le : ∀ k : ℕ, |(mK k : ℝ) * vR k| ≤ M_mv := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp only [vR, heatModeReal_zero, mul_zero, abs_zero]; exact hM_mv_nn
      · have hrel := heatModeReal_shifted_rel hab hca hα hα_lt k
        simp only [hk, ↓reduceIte, zero_add] at hrel
        rw [← hrel]
        have hv_le : |vR k| ≤ ∑' j : ℕ, |vR j| := hvR_sum.le_tsum k fun _ _ ↦ abs_nonneg _
        calc |-(α / γ 0) * γ k + α * vR k|
            ≤ |-(α / γ 0) * γ k| + |α * vR k| := abs_add_le _ _
          _ = |α / γ 0| * |γ k| + α * |vR k| := by
              rw [abs_mul, abs_neg, abs_mul, abs_of_pos hα]
          _ ≤ |α / γ 0| * Γ_b + α * (∑' j : ℕ, |vR j|) :=
              add_le_add (mul_le_mul_of_nonneg_left (abs_dirichletObsWeight_le hab ca cb k)
                (abs_nonneg _)) (mul_le_mul_of_nonneg_left hv_le hα.le)
    have hGk_sum : Summable fun k : ℕ ↦ ∫ s in Ioc 0 t, ‖G_k k s‖ := by
      let U1 : ℝ := ∫ s in Ioc 0 t, ‖u s‖
      have hu_norm_int : IntegrableOn (fun s ↦ ‖u s‖) (Ioc 0 t) volume :=
        ((MemL2Ioc.of_memL2Loc hu ht_pos.le).integrableOn ht_pos.le).norm
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((h_l1_z.mul_left M_mv).add (hvR_sum.mul_left (B_b * U1)))
      have hi_zk : IntegrableOn (fun s ↦ M_mv * ‖z s k‖) (Ioc 0 t) volume :=
        ((((continuousOn_lpInputMap_coord hc0 hmK hBL_nn hBL_le hu k).norm.mono Icc_subset_Ici_self
          ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul M_mv
      have hi_uk : IntegrableOn (fun s ↦ (B_b * |vR k|) * ‖u s‖) (Ioc 0 t) volume :=
        hu_norm_int.const_mul (B_b * |vR k|)
      refine (setIntegral_mono_on (hGk_int k).norm (hi_zk.add hi_uk) measurableSet_Ioc
        fun s _ ↦ ?_).trans_eq ?_
      · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_neg, RCLike.norm_conj]
          have h1 : ‖((mK k : ℝ) * vR k : ℂ)‖ = |(mK k : ℝ) * vR k| := by
            rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [h1]
          exact mul_le_mul_of_nonneg_right (hmv_le k) (norm_nonneg _)
        · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hβ_le := abs_neumannControlWeight_le hab ba bb k
          have hlen := sub_pos.mpr hab
          have hBb_nn : 0 ≤ B_b := by dsimp [B_b]; positivity
          calc (|vR k| * |β k|) * ‖u s 0‖
              ≤ (|vR k| * B_b) * ‖u s‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hβ_le (abs_nonneg _))
                  (PiLp.norm_apply_le (u s) 0) (norm_nonneg _) (mul_nonneg (abs_nonneg _) hBb_nn)
            _ = (B_b * |vR k|) * ‖u s‖ := by ring
      · simp only [Pi.add_apply]
        rw [integral_add hi_zk hi_uk, integral_const_mul, integral_const_mul]
        dsimp only [U1]; ring
    have hphiL_weak : starRingEnd ℂ (phiL (z t)) =
        ∫ s in Ioc 0 t, ∑' k : ℕ, G_k k s := by
      have hconj_phi : starRingEnd ℂ (phiL (z t)) =
          ∑' k : ℕ, starRingEnd ℂ (z t k) * (vR k : ℂ) := by
        change starRingEnd ℂ ⟪heatStateFeedbackMode a b hab ca cb α hα hα_lt, z t⟫_ℂ = _
        rw [inner_conj_symm, lp.inner_eq_tsum]
        refine tsum_congr fun k ↦ ?_
        rw [RCLike.inner_apply, heatStateFeedbackMode_apply, mul_comm]
      rw [hconj_phi, tsum_congr hmode_weak]
      exact integral_tsum_of_summable_integral_norm hGk_int hGk_sum
    have h_lhs_split : ⟪PhiL t u, (phi : HeatState1D)⟫_ℂ =
        ⟪z t, (phi : HeatState1D)⟫_ℂ - starRingEnd ℂ (phiL (z t)) * (phi : HeatState1D) 0 := by
      have hsub : PhiL t u = z t - phiL (z t) • heatBasis1D 0 :=
        rankOnePerturbEquiv_symm_apply _ _ _ (z t)
      rw [hsub, inner_sub_left, inner_smul_left, inner_heatBasis1D_left]
    rw [h_lhs_split, hw_diag, hphiL_weak, ← integral_mul_const]
    have hi_diag : IntegrableOn
        (fun s ↦ ⟪z s, ((lpDiagSemigroup mK).complexGenerator
            (lpDiagSemigroup_isComplexLinear mK)).adjoint phiK⟫_ℂ +
          ⟪u s, chD.controlAdj phiK⟫_ℂ) (Ioc 0 t) volume := by
      have hc1 : IntegrableOn z (Ioc 0 t) volume :=
        ((hz_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      exact (integrable_inner_left hc1 _).add
        (integrable_inner_left ((MemL2Ioc.of_memL2Loc hu ht_pos.le).integrableOn ht_pos.le) _)
    have hi_corr : IntegrableOn
        (fun s ↦ (∑' k : ℕ, G_k k s) * (phi : HeatState1D) 0) (Ioc 0 t) volume := by
      have htsum_i : Integrable (fun s ↦ ∑' k : ℕ, G_k k s) (volume.restrict (Ioc 0 t)) := by
        refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
          (fun N ↦ finset_aestronglyMeasurable (Finset.range N) fun k _ ↦ (hGk_int k).1)
          ?_, ?_⟩
        · have hae_s : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), Summable fun k : ℕ ↦ ‖G_k k s‖ := by
            have hmeas_n : ∀ k, AEMeasurable (fun s ↦ ENNReal.ofReal ‖G_k k s‖)
                (volume.restrict (Ioc 0 t)) := fun k ↦
              ENNReal.measurable_ofReal.comp_aemeasurable (hGk_int k).norm.1.aemeasurable
            have hlt : (∫⁻ s in Ioc 0 t, ∑' k : ℕ, ENNReal.ofReal ‖G_k k s‖) < ⊤ := by
              rw [lintegral_tsum hmeas_n]
              have heq_l : ∀ k, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ‖G_k k s‖) =
                  ENNReal.ofReal (∫ s in Ioc 0 t, ‖G_k k s‖) := fun k ↦
                (ofReal_integral_eq_lintegral_ofReal (hGk_int k).norm
                  (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
              simp_rw [heq_l, ← ENNReal.ofReal_tsum_of_nonneg
                (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hGk_sum]
              exact ENNReal.ofReal_lt_top
            filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_n) hlt.ne] with s hs
            refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
              (c := (∑' k : ℕ, ENNReal.ofReal ‖G_k k s‖).toReal) fun F ↦ ?_
            have hFl : ENNReal.ofReal (∑ k ∈ F, ‖G_k k s‖) ≤
                ∑' k : ℕ, ENNReal.ofReal ‖G_k k s‖ := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
              exact sum_le_tsum F
            have htr := ENNReal.toReal_mono hs.ne hFl
            rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at htr
          filter_upwards [hae_s] with s hs
          exact (summable_norm_iff.mp hs).hasSum.tendsto_sum_nat
        · rw [← hasFiniteIntegral_norm_iff,
            hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ norm_nonneg _)]
          have hmeas_n : ∀ k, AEMeasurable (fun s ↦ ENNReal.ofReal ‖G_k k s‖)
              (volume.restrict (Ioc 0 t)) := fun k ↦
            ENNReal.measurable_ofReal.comp_aemeasurable (hGk_int k).norm.1.aemeasurable
          calc (∫⁻ s in Ioc 0 t, ENNReal.ofReal ‖∑' k : ℕ, G_k k s‖)
              ≤ ∫⁻ s in Ioc 0 t, ∑' k : ℕ, ENNReal.ofReal ‖G_k k s‖ := by
                refine lintegral_mono fun s ↦ ?_
                by_cases hs : Summable fun k : ℕ ↦ ‖G_k k s‖
                · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
                  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
                · have hz0_tsum : (∑' k : ℕ, G_k k s) = 0 :=
                    tsum_eq_zero_of_not_summable (mt summable_norm_iff.mpr hs)
                  rw [hz0_tsum, norm_zero, ENNReal.ofReal_zero]; exact zero_le
            _ = ∑' k : ℕ, ∫⁻ s in Ioc 0 t, ENNReal.ofReal ‖G_k k s‖ := lintegral_tsum hmeas_n
            _ = ENNReal.ofReal (∑' k : ℕ, ∫ s in Ioc 0 t, ‖G_k k s‖) := by
                have heq_l : ∀ k, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ‖G_k k s‖) =
                    ENNReal.ofReal (∫ s in Ioc 0 t, ‖G_k k s‖) := fun k ↦
                  (ofReal_integral_eq_lintegral_ofReal (hGk_int k).norm
                    (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
                simp_rw [heq_l]
                exact (ENNReal.ofReal_tsum_of_nonneg
                  (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hGk_sum).symm
            _ < ⊤ := ENNReal.ofReal_lt_top
      exact htsum_i.mul_const _
    rw [← integral_sub hi_diag hi_corr]
    refine integral_congr_ae ?_
    have hz_ae_t := (lpInputMap_l1_l2_bound hc0 hmK hBL_nn hBL_le hu ht_pos).1
    have hyL_ae_t := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t ⊆ Ioi 0) hyL_ae
    filter_upwards [hz_ae_t, hyL_ae_t] with s hz_sum ⟨hPhi_s, hyL_s⟩
    have hz_sum' : z s ∈ (heatObsLambda1D a b hab ca cb).domain := hz_sum
    have hz_sum_fn : Summable fun k : ℕ ↦ z s k := hz_sum
    have hz_conj : Summable fun k : ℕ ↦ starRingEnd ℂ (z s k) :=
      summable_norm_iff.mp
        ((summable_norm_iff.mpr hz_sum_fn).congr fun k ↦ (RCLike.norm_conj _).symm)
    have hsys_f0 : sys.feedthrough (u s) = 0 := rfl
    rw [hsys_f0, add_zero] at hyL_s
    have hadj_rel : ((lpDiagSemigroup mK).complexGenerator
        (lpDiagSemigroup_isComplexLinear mK)).adjoint phiK =
        sys.generator.adjoint phi - ((α : ℂ) * (phi : HeatState1D) 0) • heatBasis1D 0 := by
      rw [linearPMap_apply_eq hadj_mK phiK ⟨(phi : HeatState1D), hphi_mK_dom⟩ rfl,
        linearPMap_apply_eq hadj_sys phi phiA rfl,
        linearPMap_apply_eq hadj_m phiA ⟨(phi : HeatState1D), hphi_m⟩ rfl]
      ext k
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        lpDiagGenerator_apply, heatGenerator1D_apply, heatBasis1D_apply]
      by_cases hk : k = 0
      · subst hk; simp [mK, shiftedHeatMultiplier_zero, neumannMultiplier_zero]
      · simp [mK, shiftedHeatMultiplier, hk]
    have hadj_zero : (sys.generator.adjoint phi) 0 = 0 := by
      rw [linearPMap_apply_eq hadj_sys phi phiA rfl, heatGenerator1D_adjoint_apply,
        neumannMultiplier_zero, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul]
    have hPhi_adj : ⟪PhiL s u, sys.generator.adjoint phi⟫_ℂ =
        ⟪z s, sys.generator.adjoint phi⟫_ℂ := by
      have hsub : PhiL s u = z s - phiL (z s) • heatBasis1D 0 :=
        rankOnePerturbEquiv_symm_apply _ _ _ (z s)
      rw [hsub, inner_sub_left, inner_smul_left, inner_heatBasis1D_left, hadj_zero, mul_zero,
        sub_zero]
    have h1 : ⟪z s, ((lpDiagSemigroup mK).complexGenerator
        (lpDiagSemigroup_isComplexLinear mK)).adjoint phiK⟫_ℂ =
        ⟪PhiL s u, sys.generator.adjoint phi⟫_ℂ -
          (α : ℂ) * starRingEnd ℂ (z s 0) * (phi : HeatState1D) 0 := by
      rw [hadj_rel, inner_sub_right, inner_smul_right, inner_heatBasis1D_right, RCLike.star_def,
        ← hPhi_adj]
      ring
    have hsum_vβ : Summable fun k : ℕ ↦ vR k * β k := by
      rw [← summable_abs_iff]
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hvR_sum.mul_right B_b)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_neumannControlWeight_le hab ba bb k) (abs_nonneg _)
    have hphi_sum := summable_of_mem_heatGenerator1D_domain hab hphi_m
    have h2 : ⟪u s, chD.controlAdj phiK⟫_ℂ =
        ⟪u s, sys.controlAdj phi⟫_ℂ +
          ((∑' k : ℕ, vR k * β k : ℝ) : ℂ) * starRingEnd ℂ (u s 0) * (phi : HeatState1D) 0 := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.sum_singleton, RCLike.inner_apply, RCLike.inner_apply]
      have hl1 : chD.controlAdj phiK 0 =
          ∑' k : ℕ, (βL k : ℂ) * (phi : HeatState1D) k :=
        lpWeightControlAdj_apply_zero mK hc0 hmK βL hBL_le phiK
      have hr1 : sys.controlAdj phi 0 =
          ∑' k : ℕ, (β k : ℂ) * (phi : HeatState1D) k :=
        heatControlAdj1D_apply_zero a b hab ba bb phiA
      rw [hl1, hr1, (summable_bounded_real_mul hBL_le hphi_sum).tsum_eq_zero_add,
        (summable_neumannControlWeight_mul hab ba bb hphi_sum).tsum_eq_zero_add]
      have htail : (∑' k : ℕ, (βL (k + 1) : ℂ) * (phi : HeatState1D) (k + 1)) =
          ∑' k : ℕ, (β (k + 1) : ℂ) * (phi : HeatState1D) (k + 1) :=
        tsum_congr fun k ↦ by simp [βL, outputInjectionControlWeight, β]
      have h0_eq : (βL 0 : ℂ) = (β 0 : ℂ) + ((∑' k : ℕ, vR k * β k : ℝ) : ℂ) := by
        simp [βL, outputInjectionControlWeight, β, vR]
      rw [htail, h0_eq]; ring
    have hs_G1 : Summable fun k : ℕ ↦ -((mK k : ℝ) * vR k : ℂ) * starRingEnd ℂ (z s k) :=
      (summable_bounded_real_mul hmv_le hz_conj).neg.congr fun k ↦ by simp
    have hs_G2 : Summable fun k : ℕ ↦ ((vR k * β k : ℝ) : ℂ) * starRingEnd ℂ (u s 0) :=
      (summable_norm_iff.mp ((summable_norm_iff.mpr hsum_vβ).congr fun k ↦
        (Complex.norm_real _).symm)).mul_right (starRingEnd ℂ (u s 0))
    have htsum_G : (∑' k : ℕ, G_k k s) =
        -(∑' k : ℕ, ((mK k : ℝ) * vR k : ℂ) * starRingEnd ℂ (z s k)) +
          ((∑' k : ℕ, vR k * β k : ℝ) : ℂ) * starRingEnd ℂ (u s 0) := by
      rw [show (fun k ↦ G_k k s) = _ from rfl, hs_G1.tsum_add hs_G2]
      congr 1
      · rw [← tsum_neg]; exact tsum_congr fun k ↦ by simp
      · rw [tsum_mul_right, Complex.ofReal_tsum]
    obtain ⟨heL_dom, hobs_s⟩ := heatObsLambda1D_eL_eq a b hab ca cb α hα hα_lt hz_sum'
    have hyL_eq : yL s = heatObsLambda1D a b hab ca cb ⟨eL (z s), heL_dom⟩ :=
      hyL_s.trans (by
        change heatObsLambda1D a b hab ca cb ⟨PhiL s u, hPhi_s⟩ = _
        exact congrArg (heatObsLambda1D a b hab ca cb) (Subtype.ext rfl))
    have hyL_0 : yL s 0 = (∑' k : ℕ, (γ k : ℂ) * z s k) - (γ 0 : ℂ) * phiL (z s) := by
      rw [hyL_eq, hobs_s, PiLp.sub_apply, heatObsLambda1D_apply_zero, PiLp.smul_apply,
        scalarOne_apply, smul_eq_mul, mul_one]
    have hconj_yL : -((α / γ 0 : ℝ) : ℂ) * starRingEnd ℂ (yL s 0) =
        -(α : ℂ) * starRingEnd ℂ (z s 0) +
          ∑' k : ℕ, ((mK k : ℝ) * vR k : ℂ) * starRingEnd ℂ (z s k) := by
      have hs_γz := summable_bounded_real_mul (abs_dirichletObsWeight_le hab ca cb) hz_conj
      have hs_vz := summable_bounded_real_mul
        (fun k ↦ hvR_sum.le_tsum k fun _ _ ↦ abs_nonneg _) hz_conj
      have hconj1 : starRingEnd ℂ (∑' k : ℕ, (γ k : ℂ) * z s k) =
          ∑' k : ℕ, (γ k : ℂ) * starRingEnd ℂ (z s k) :=
        (Complex.conjCLE.toContinuousLinearMap.map_tsum
          (summable_dirichletObsWeight_mul hab ca cb hz_sum_fn)).trans
          (tsum_congr fun k ↦ by
            change starRingEnd ℂ ((γ k : ℂ) * z s k) = _
            rw [map_mul, Complex.conj_ofReal])
      have hconj2 : starRingEnd ℂ (phiL (z s)) =
          ∑' k : ℕ, (vR k : ℂ) * starRingEnd ℂ (z s k) := by
        change starRingEnd ℂ ⟪heatStateFeedbackMode a b hab ca cb α hα hα_lt, z s⟫_ℂ = _
        rw [inner_conj_symm, lp.inner_eq_tsum]
        refine tsum_congr fun k ↦ ?_
        rw [RCLike.inner_apply, heatStateFeedbackMode_apply]
      have hlhs : -((α / γ 0 : ℝ) : ℂ) * starRingEnd ℂ (yL s 0) =
          ∑' k : ℕ, (-((α / γ 0 : ℝ) : ℂ) * ((γ k : ℂ) * starRingEnd ℂ (z s k)) +
            (((α / γ 0 : ℝ) : ℂ) * (γ 0 : ℂ)) * ((vR k : ℂ) * starRingEnd ℂ (z s k))) := by
        rw [hyL_0, map_sub, map_mul, Complex.conj_ofReal, hconj1, hconj2]
        have hr : -((α / γ 0 : ℝ) : ℂ) *
              ((∑' k : ℕ, (γ k : ℂ) * starRingEnd ℂ (z s k)) -
                (γ 0 : ℂ) * ∑' k : ℕ, (vR k : ℂ) * starRingEnd ℂ (z s k)) =
            -((α / γ 0 : ℝ) : ℂ) * (∑' k : ℕ, (γ k : ℂ) * starRingEnd ℂ (z s k)) +
              (((α / γ 0 : ℝ) : ℂ) * (γ 0 : ℂ)) *
                (∑' k : ℕ, (vR k : ℂ) * starRingEnd ℂ (z s k)) := by ring
        rw [hr, ← tsum_mul_left, ← tsum_mul_left]
        exact ((hs_γz.mul_left _).tsum_add (hs_vz.mul_left _)).symm
      have hγ0 : γ 0 ≠ 0 := dirichletObsWeight_zero_ne_zero hab hca
      have hcomb : (-(α : ℂ) * starRingEnd ℂ (z s 0)) =
          ∑' k : ℕ, (if k = 0 then -(α : ℂ) else 0) * starRingEnd ℂ (z s k) := by
        rw [tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp
      have hs_zero : Summable fun k : ℕ ↦
          (if k = 0 then -(α : ℂ) else 0) * starRingEnd ℂ (z s k) :=
        (summable_single_zero (-(α : ℂ) * starRingEnd ℂ (z s 0))).congr fun k ↦ by
          by_cases hk : k = 0 <;> simp [hk]
      have hs_mv : Summable fun k : ℕ ↦ ((mK k : ℝ) : ℂ) * (vR k : ℂ) * starRingEnd ℂ (z s k) :=
        (summable_bounded_real_mul hmv_le hz_conj).congr fun k ↦ by push_cast; rfl
      refine (hlhs.trans ?_).trans
        ((hs_zero.tsum_add hs_mv).trans (congrArg₂ (· + ·) hcomb.symm rfl))
      refine tsum_congr fun k ↦ ?_
      have hrel := congrArg (fun r : ℝ ↦ (r : ℂ) * starRingEnd ℂ (z s k))
        (heatModeReal_shifted_rel hab hca hα hα_lt k)
      dsimp only at hrel
      have hα_γ0 : ((α / γ 0 : ℝ) : ℂ) * (γ 0 : ℂ) = (α : ℂ) := by
        push_cast; field_simp [hγ0]
      calc (-((α / γ 0 : ℝ) : ℂ) * ((γ k : ℂ) * starRingEnd ℂ (z s k)) +
              (((α / γ 0 : ℝ) : ℂ) * (γ 0 : ℂ)) * ((vR k : ℂ) * starRingEnd ℂ (z s k)))
          = (-((α / γ 0 : ℝ) : ℂ) * (γ k : ℂ) +
              (((α / γ 0 : ℝ) : ℂ) * (γ 0 : ℂ)) * (vR k : ℂ)) * starRingEnd ℂ (z s k) := by ring
        _ = ((-(α / γ 0) * γ k + α * vR k : ℝ) : ℂ) * starRingEnd ℂ (z s k) := by
            rw [hα_γ0]; push_cast; ring
        _ = ((if k = 0 then -(α : ℂ) else 0) + ((mK k : ℝ) * vR k : ℂ)) *
              starRingEnd ℂ (z s k) := by
            rw [hrel]; dsimp only [mK, vR]; by_cases hk : k = 0 <;> simp [hk]
        _ = (if k = 0 then -(α : ℂ) else 0) * starRingEnd ℂ (z s k) +
              ((mK k : ℝ) * vR k : ℂ) * starRingEnd ℂ (z s k) := add_mul _ _ _
    have hL_inner : ⟪L (yL s), (phi : HeatState1D)⟫_ℂ =
        -((α / γ 0 : ℝ) : ℂ) * starRingEnd ℂ (yL s 0) * (phi : HeatState1D) 0 := by
      dsimp only [L]
      rw [heatOutputInjection1D_apply, inner_smul_left, inner_heatBasis1D_left, map_mul, map_neg,
        Complex.conj_ofReal]
    rw [h1, h2, htsum_G, hL_inner, hconj_yL]
    ring

/-! ### 5. Real-Ray $\Lambda$-Extension Limit and Transfer Function $P_L(\lambda)$ -/

/-- Real-ray $\Lambda$-extension limit $\lim_{r \to +\infty} C_\Lambda(r R(r, A_L) x) =
C_\Lambda x$ for every $x \in D(C_\Lambda)$. -/
theorem heatOutputInjection_obsLambda_tendsto (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ)
    (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2)
    (hdom : ∀ {r : ℝ},
      (r : ℂ) ∈ LinearPMap.resolventSet
        ((conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
          (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm).complexGenerator
          (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) _)) →
      ∀ z : HeatState1D,
        LinearPMap.resolvent
          ((conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
            (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm).complexGenerator
            (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) _)) (r : ℂ) z ∈
          (heatRegularSystem1D a b hab ba bb ca cb).obsLambda.domain)
    (x : (heatRegularSystem1D a b hab ba bb ca cb).obsLambda.domain)
    {ε : ℝ} (hε : 0 < ε) :
    let eL := (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
    let AL := (conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα)) eL).complexGenerator
      (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) eL)
    let sys := heatRegularSystem1D a b hab ba bb ca cb
    ∃ R0 : ℝ, ∀ r : ℝ, R0 ≤ r → ∀ hr : (r : ℂ) ∈ LinearPMap.resolventSet AL,
      ‖sys.obsLambda ⟨(r : ℂ) • LinearPMap.resolvent AL (r : ℂ) (x : HeatState1D),
          sys.obsLambda.domain.smul_mem _ (hdom hr (x : HeatState1D))⟩ -
        sys.obsLambda x‖ < ε := by
  intro eL AL sys
  let mK := shiftedHeatMultiplier a b α hα
  let phiL := heatOutputInjectionFunctional a b hab ca cb α hα hα_lt
  let γ := dirichletObsWeight a b ca cb
  let vR := heatModeReal a b ca cb α
  let z_x : HeatState1D := eL.symm (x : HeatState1D)
  have hx_sum : Summable fun k : ℕ ↦ (x : HeatState1D) k := x.property
  have hzx_sum : Summable fun k : ℕ ↦ z_x k := by
    have heq : (fun k : ℕ ↦ z_x k) =
        fun k : ℕ ↦ (x : HeatState1D) k + phiL (x : HeatState1D) * heatBasis1D 0 k :=
      funext fun k ↦ by simp [z_x, eL, phiL]
    rw [heq]
    exact hx_sum.add
      ((heatBasis1D_zero_mem_obsLambda_domain a b hab ca cb).mul_left (phiL (x : HeatState1D)))
  have hvR_sum := summable_abs_heatModeReal a b hab ca cb α hα hα_lt
  have hlim1 := lpDiag_obsLambda_tendsto_scalar mK γ
    (by have hlen := sub_pos.mpr hab; positivity) (abs_dirichletObsWeight_le hab ca cb) hzx_sum
  have hlim2 := lpDiag_obsLambda_tendsto_scalar mK vR
    (tsum_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ hvR_sum.le_tsum k fun _ _ ↦ abs_nonneg _)
    hzx_sum
  let F : ℝ → EuclideanSpace ℂ (Fin 1) := fun r ↦
    ((∑' k : ℕ, (γ k : ℂ) * (((r : ℂ) + (mK k : ℂ))⁻¹ * ((r : ℂ) * z_x k))) -
      (γ 0 : ℂ) * (∑' k : ℕ, (vR k : ℂ) * (((r : ℂ) + (mK k : ℂ))⁻¹ * ((r : ℂ) * z_x k)))) •
      scalarOne
  have hlim_F : Tendsto F atTop (nhds (sys.obsLambda x)) := by
    have hcomb := (hlim1.sub (hlim2.const_mul (γ 0 : ℂ))).smul_const scalarOne
    have htarget : (((∑' k : ℕ, (γ k : ℂ) * z_x k) -
        (γ 0 : ℂ) * (∑' k : ℕ, (vR k : ℂ) * z_x k)) • scalarOne) = sys.obsLambda x := by
      obtain ⟨he_dom, hobs_eq⟩ := heatObsLambda1D_eL_eq a b hab ca cb α hα hα_lt hzx_sum
      have hx_e : eL z_x = (x : HeatState1D) := eL.apply_symm_apply _
      have hsub_x : (⟨eL z_x, he_dom⟩ : (heatObsLambda1D a b hab ca cb).domain) = x :=
        Subtype.ext hx_e
      change _ = heatObsLambda1D a b hab ca cb x
      rw [← hsub_x, hobs_eq]
      refine PiLp.ext fun i ↦ ?_
      rw [Fin.eq_zero i, PiLp.sub_apply, heatObsLambda1D_apply_zero, PiLp.smul_apply,
        PiLp.smul_apply, scalarOne_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        heatOutputInjectionFunctional_eq_tsum]
    rwa [htarget] at hcomb
  obtain ⟨R1, hR1⟩ := (Metric.tendsto_atTop.mp hlim_F) ε hε
  refine ⟨max 1 R1, fun r hr hr_res ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left 1 R1).trans hr
  have hrR1 : R1 ≤ r := (le_max_right 1 R1).trans hr
  let u_r : HeatState1D := eL.symm ((r : ℂ) • LinearPMap.resolvent AL (r : ℂ) (x : HeatState1D))
  have hur_coord : ∀ k : ℕ, u_r k = ((r : ℂ) + (mK k : ℂ))⁻¹ * ((r : ℂ) * z_x k) := fun k ↦ by
    dsimp only [u_r]
    rw [eL.symm.map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      conj_lpDiagSemigroup_resolvent_apply mK eL hr_res (x : HeatState1D) k]
    dsimp only [z_x]; ring
  have hur_sum : Summable fun k : ℕ ↦ u_r k := by
    rw [← summable_norm_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_norm_iff.mpr hzx_sum)
    rw [hur_coord k, ← mul_assoc, norm_mul]
    have hrm : (r : ℂ) + (mK k : ℂ) = ((r + (mK k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hmk_nn : (0 : ℝ) ≤ mK k := NNReal.coe_nonneg (mK k)
    have hle1 : ‖((r : ℂ) + (mK k : ℂ))⁻¹ * (r : ℂ)‖ ≤ 1 := by
      rw [hrm, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ r + (mK k : ℝ)),
        Real.norm_of_nonneg (by linarith : 0 ≤ r)]
      exact inv_mul_le_one_of_le₀ (by linarith) (by linarith)
    calc ‖((r : ℂ) + (mK k : ℂ))⁻¹ * (r : ℂ)‖ * ‖z_x k‖
        ≤ 1 * ‖z_x k‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ = ‖z_x k‖ := one_mul _
  obtain ⟨he_ur, hobs_ur⟩ := heatObsLambda1D_eL_eq a b hab ca cb α hα hα_lt hur_sum
  have heq_Fr : sys.obsLambda ⟨(r : ℂ) • LinearPMap.resolvent AL (r : ℂ) (x : HeatState1D),
      sys.obsLambda.domain.smul_mem _ (hdom hr_res (x : HeatState1D))⟩ = F r := by
    have he_eq : eL u_r = (r : ℂ) • LinearPMap.resolvent AL (r : ℂ) (x : HeatState1D) :=
      eL.apply_symm_apply _
    have hsub_u : (⟨(r : ℂ) • LinearPMap.resolvent AL (r : ℂ) (x : HeatState1D),
        sys.obsLambda.domain.smul_mem _ (hdom hr_res (x : HeatState1D))⟩ :
        (heatObsLambda1D a b hab ca cb).domain) = ⟨eL u_r, he_ur⟩ := Subtype.ext he_eq.symm
    refine (congrArg (heatObsLambda1D a b hab ca cb) hsub_u).trans (hobs_ur.trans ?_)
    refine PiLp.ext fun i ↦ ?_
    dsimp only [F]
    rw [Fin.eq_zero i, PiLp.sub_apply, heatObsLambda1D_apply_zero, PiLp.smul_apply,
      PiLp.smul_apply, scalarOne_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      heatOutputInjectionFunctional_eq_tsum]
    simp_rw [hur_coord]
    rfl
  rw [heq_Fr, ← dist_eq_norm]
  exact hR1 r hrR1

/-- Weak Laplace characterization of `transferFunPL` (`heatScalarPK1D`) on $\rho(A_L)$. -/
theorem heatTransferFunPL1D_spec (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ)
    (hca : ca + cb ≠ 0) (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2)
    {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet
      ((conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
        (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm).complexGenerator
        (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) _)))
    (u0 : EuclideanSpace ℂ (Fin 1)) (x_lam : HeatState1D)
    (hx : x_lam ∈ (heatRegularSystem1D a b hab ba bb ca cb).obsLambda.domain)
    (hweak : ∀ phi : (heatRegularSystem1D a b hab ba bb ca cb).generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_lam, (phi : HeatState1D)⟫_ℂ =
        ⟪x_lam, (heatRegularSystem1D a b hab ba bb ca cb).generator.adjoint phi⟫_ℂ +
          ⟪u0, (heatRegularSystem1D a b hab ba bb ca cb).controlAdj phi⟫_ℂ +
          ⟪heatOutputInjection1D a b ca cb α
            ((heatRegularSystem1D a b hab ba bb ca cb).obsLambda ⟨x_lam, hx⟩ +
              (heatRegularSystem1D a b hab ba bb ca cb).feedthrough u0),
            (phi : HeatState1D)⟫_ℂ) :
    ((heatScalarPK1D a b ba bb ca cb α lambda) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))) u0 =
      (heatRegularSystem1D a b hab ba bb ca cb).obsLambda ⟨x_lam, hx⟩ +
        (heatRegularSystem1D a b hab ba bb ca cb).feedthrough u0 := by
  let sys := heatRegularSystem1D a b hab ba bb ca cb
  let y_lam := heatObsLambda1D a b hab ca cb ⟨x_lam, hx⟩
  have hγ0 : dirichletObsWeight a b ca cb 0 ≠ 0 := dirichletObsWeight_zero_ne_zero hab hca
  have hden_all (k : ℕ) : lambda + (shiftedHeatMultiplier a b α hα k : ℂ) ≠ 0 :=
    conj_lpDiagSemigroup_resolvent_den_ne_zero (shiftedHeatMultiplier a b α hα)
      (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm hlambda k
  have hne_alpha : lambda + (α : ℂ) ≠ 0 := by simpa [shiftedHeatMultiplier_zero] using hden_all 0
  have hne_k (k : ℕ) (hk : k ≠ 0) : lambda + (neumannMultiplier a b k : ℂ) ≠ 0 := by
    simpa [shiftedHeatMultiplier, hk] using hden_all k
  have hadjA := lpDiagGenerator_adjoint_eq (neumannMultiplier a b)
  have hgenEq : sys.generator = heatGenerator1D a b := heatSemigroup1D_complexGenerator_eq a b
  have hadjEq : sys.generator.adjoint = (heatGenerator1D a b).adjoint :=
    congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ T.adjoint) hgenEq
  have hmode (k : ℕ) : (lambda + (neumannMultiplier a b k : ℂ)) * x_lam k =
      (neumannControlWeight a b ba bb k : ℂ) * u0 0 +
        (if k = 0 then -((α / dirichletObsWeight a b ca cb 0 : ℝ) : ℂ) * y_lam 0 else 0) := by
    have hmem0 : heatBasis1D k ∈ (heatGenerator1D a b).adjoint.domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ heatBasis1D k ∈ T.domain) hadjA.symm).mp
        (heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) k)
    let phi0 : (heatGenerator1D a b).adjoint.domain := ⟨heatBasis1D k, hmem0⟩
    have hmem : heatBasis1D k ∈ sys.generator.adjoint.domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ heatBasis1D k ∈ T.domain) hadjEq.symm).mp
        hmem0
    let phi : sys.generator.adjoint.domain := ⟨heatBasis1D k, hmem⟩
    have hw := hweak phi
    have hadj_phi : sys.generator.adjoint phi = -(neumannMultiplier a b k : ℂ) • heatBasis1D k := by
      rw [linearPMap_apply_eq hadjEq phi phi0 rfl]
      change (lpDiagGenerator (neumannMultiplier a b)).adjoint phi0 = _
      rw [linearPMap_apply_eq hadjA phi0
        ⟨heatBasis1D k, heatBasis1D_mem_lpDiagGenerator_domain _ k⟩ rfl]
      exact lpDiagGenerator_apply_heatBasis1D _ k
    have hB : ⟪u0, sys.controlAdj phi⟫_ℂ =
        star (u0 0) * (neumannControlWeight a b ba bb k : ℂ) := by
      rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      change ⟪u0 0, heatControlAdj1D a b hab ba bb phi0 0⟫_ℂ = _
      rw [heatControlAdj1D_apply_zero, tsum_eq_single k (fun j hj ↦ by simp [phi0, hj])]
      simp [phi0, RCLike.inner_apply, mul_comm]
    have hL : ⟪heatOutputInjection1D a b ca cb α (sys.obsLambda ⟨x_lam, hx⟩ + sys.feedthrough u0),
        (phi : HeatState1D)⟫_ℂ =
        if k = 0 then -((α / dirichletObsWeight a b ca cb 0 : ℝ) : ℂ) * star (y_lam 0)
        else 0 := by
      have hf0 : sys.feedthrough u0 = 0 := rfl
      rw [hf0, add_zero]
      change ⟪heatOutputInjection1D a b ca cb α y_lam, heatBasis1D k⟫_ℂ = _
      rw [heatOutputInjection1D_apply, inner_smul_left, inner_heatBasis1D_left]
      by_cases hk : k = 0
      · subst hk
        simp only [heatBasis1D_apply, ↓reduceIte, mul_one, RCLike.star_def, map_mul, map_neg,
          Complex.conj_ofReal]
      · simp [heatBasis1D_apply, hk, Ne.symm hk]
    rw [hadj_phi, inner_smul_right, inner_heatBasis1D_right, hB, hL] at hw
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte] at hw ⊢
      have hstar := congrArg star hw
      simp only [star_mul, star_add, star_neg, RCLike.star_def, Complex.conj_ofReal,
        Complex.conj_conj] at hstar
      linear_combination hstar
    · simp only [hk, ↓reduceIte, add_zero] at hw ⊢
      have hstar := congrArg star hw
      simp only [star_mul, star_add, star_neg, RCLike.star_def, Complex.conj_ofReal,
        Complex.conj_conj] at hstar
      linear_combination hstar
  have hx0_eq : (dirichletObsWeight a b ca cb 0 : ℂ) * (lambda * x_lam 0) =
      ((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ) * u0 0 -
        (α : ℂ) * y_lam 0 := by
    have h0 := hmode 0
    simp only [neumannMultiplier_zero, NNReal.coe_zero, Complex.ofReal_zero, add_zero,
      ↓reduceIte] at h0
    rw [h0]; push_cast; field_simp [hγ0]; ring
  have hxk_eq (k : ℕ) (hk : k ≠ 0) :
      x_lam k = (neumannControlWeight a b ba bb k : ℂ) *
        (lambda + (neumannMultiplier a b k : ℂ))⁻¹ * u0 0 := by
    have hk0 := hmode k
    simp only [hk, ↓reduceIte, add_zero] at hk0
    have h1 : x_lam k = (lambda + (neumannMultiplier a b k : ℂ))⁻¹ *
        ((lambda + (neumannMultiplier a b k : ℂ)) * x_lam k) :=
      (inv_mul_cancel_left₀ (hne_k k hk) _).symm
    rw [h1, hk0]; ring
  let S_tail : ℂ := ∑' k : ℕ, if k = 0 then 0
    else (dirichletObsWeight a b ca cb k : ℂ) *
      ((neumannControlWeight a b ba bb k : ℂ) * (lambda + (neumannMultiplier a b k : ℂ))⁻¹)
  have hsum_tail : Summable fun k : ℕ ↦ if k = 0 then (0 : ℂ)
      else (dirichletObsWeight a b ca cb k : ℂ) *
        ((neumannControlWeight a b ba bb k : ℂ) *
          (lambda + (neumannMultiplier a b k : ℂ))⁻¹) := by
    have hs := summable_ite_zero_weight_mul_neumann_inv hab lambda
      (fun k ↦ dirichletObsWeight a b ca cb k * neumannControlWeight a b ba bb k)
      (fun k ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_dirichletObsWeight_le hab ca cb k)
          (abs_neumannControlWeight_le hab ba bb k) (abs_nonneg _) (by positivity))
    convert hs using 1; ext k; by_cases hk : k = 0 <;> simp [hk, mul_assoc]
  have hy_decomp : y_lam 0 = (dirichletObsWeight a b ca cb 0 : ℂ) * x_lam 0 + S_tail * u0 0 := by
    dsimp only [y_lam]
    rw [heatObsLambda1D_apply_zero, (summable_dirichletObsWeight_mul hab ca cb hx).tsum_eq_zero_add]
    congr 1; dsimp only [S_tail]
    rw [hsum_tail.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by
      rw [hxk_eq (k + 1) (Nat.succ_ne_zero k)]
      simp only [Nat.succ_ne_zero, ↓reduceIte]; ring
  have hmul_ylam : (lambda + (α : ℂ)) * y_lam 0 =
      (((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ) +
        lambda * S_tail) * u0 0 := by
    calc (lambda + (α : ℂ)) * y_lam 0
        = lambda * ((dirichletObsWeight a b ca cb 0 : ℂ) * x_lam 0 + S_tail * u0 0) +
            (α : ℂ) * y_lam 0 := by rw [← hy_decomp]; ring
      _ = (dirichletObsWeight a b ca cb 0 : ℂ) * (lambda * x_lam 0) +
            lambda * S_tail * u0 0 + (α : ℂ) * y_lam 0 := by ring
      _ = (((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ) +
            lambda * S_tail) * u0 0 := by rw [hx0_eq]; ring
  have hylam_val : y_lam 0 = heatScalarPK1D a b ba bb ca cb α lambda * u0 0 := by
    have h1 := congrArg ((lambda + (α : ℂ))⁻¹ * ·) hmul_ylam
    rw [inv_mul_cancel_left₀ hne_alpha] at h1
    rw [h1]; dsimp only [heatScalarPK1D, S_tail]; ring
  refine PiLp.ext fun i ↦ ?_
  rw [Fin.eq_zero i]
  have hf0 : (heatRegularSystem1D a b hab ba bb ca cb).feedthrough u0 = 0 := rfl
  rw [hf0, add_zero]
  simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
    heatRegularSystem1D_obsLambda]
  exact hylam_val.symm

/-- Real-ray Weiss regularity limit $\lim_{r \to +\infty} p_K(r) = 0$. -/
theorem heatScalarPK1D_tendsto_zero (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ) (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ heatScalarPK1D a b ba bb ca cb α (r : ℂ)) atTop (nhds 0) := by
  have hinv : Tendsto (fun r : ℝ ↦ ((r : ℂ) + (α : ℂ))⁻¹) atTop (nhds 0) := by
    have hr : Tendsto (fun r : ℝ ↦ (r + α)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop α tendsto_id)
    exact (Complex.continuous_ofReal.tendsto 0).comp hr |>.congr fun r ↦ by
      simp
  have hratio : Tendsto (fun r : ℝ ↦ (r : ℂ) * ((r : ℂ) + (α : ℂ))⁻¹) atTop (nhds 1) := by
    have hr : Tendsto (fun r : ℝ ↦ (1 + α * r⁻¹)⁻¹) atTop (nhds 1) := by
      have h0 : Tendsto (fun r : ℝ ↦ 1 + α * r⁻¹) atTop (nhds (1 + α * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      rw [mul_zero, add_zero] at h0
      simpa only [inv_one] using h0.inv₀ one_ne_zero
    refine (Complex.continuous_ofReal.tendsto 1).comp hr |>.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hd_ne : (r : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast (show r + α ≠ 0 by linarith)
    have hd1_ne : (1 : ℂ) + (α : ℂ) * (r : ℂ)⁻¹ ≠ 0 := by
      exact_mod_cast (show 1 + α * r⁻¹ ≠ 0 by positivity)
    dsimp only [Function.comp_def]; push_cast; field_simp [hr_ne, hd_ne, hd1_ne]
  let γ_tail : ℕ → ℝ := fun k ↦ if k = 0 then 0 else dirichletObsWeight a b ca cb k
  have hγ_tail_le : ∀ k : ℕ, |γ_tail k| ≤
      (|ca| + |cb|) * max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a))) := fun k ↦ by
    by_cases hk : k = 0
    · simp only [γ_tail, hk, ↓reduceIte, abs_zero]
      have hlen := sub_pos.mpr hab; positivity
    · simp only [γ_tail, hk, ↓reduceIte]; exact abs_dirichletObsWeight_le hab ca cb k
  have htsum : Tendsto (fun r : ℝ ↦ ∑' k : ℕ, if k = 0 then (0 : ℂ)
      else (dirichletObsWeight a b ca cb k : ℂ) *
        ((neumannControlWeight a b ba bb k : ℂ) *
          ((r : ℂ) + (neumannMultiplier a b k : ℂ))⁻¹)) atTop (nhds 0) := by
    refine (lpDiag_transferOp_tendsto_scalar (neumannMultiplier a b) (pi_div_len_sq_pos hab)
      (fun k _ ↦ neumannMultiplier_sq_bound k) γ_tail
      (by have hlen := sub_pos.mpr hab; positivity) hγ_tail_le
      (neumannControlWeight a b ba bb) (by have hlen := sub_pos.mpr hab; positivity)
      (abs_neumannControlWeight_le hab ba bb)).congr fun r ↦ tsum_congr fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [γ_tail, hk]
  let c0_pk : ℂ := ((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ)
  have htot := ((tendsto_const_nhds (x := c0_pk)).mul hinv).add (hratio.mul htsum)
  dsimp only [heatScalarPK1D]; simpa only [c0_pk, mul_zero, one_mul, add_zero] using htot

end Papers.arxiv_2203_09871
