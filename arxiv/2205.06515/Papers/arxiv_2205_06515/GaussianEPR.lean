module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Tong, Jian Xu, Shao-Lun Huang, "An
   Information-theoretic Method for Collaborative Distributed Learning with Limited
   Communication", arXiv:2205.06515 (v1), https://arxiv.org/abs/2205.06515. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2205_06515.Preliminaries

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

/-!
# Gaussian Moments, Single-Node Baseline EPR, and Gaussian Proposition 1

This module formalizes the Gaussian-measure expectation asymptotics for Proposition 1
(`\label{lem:2}`, eq. (10) `\label{eq:ujh}`), the single-node baseline EPR (eq. (12)
`\label{eq:poi}`), and non-vacuity witnesses for Xinyi Tong, Jian Xu, and Shao-Lun Huang,
*"An Information-theoretic Method for Collaborative Distributed Learning with Limited
Communication"* (`arXiv:2205.06515v1`), building on `Papers.arxiv_2205_06515.Preliminaries`
under standard Lean axioms.

## Main declarations

- Single-node baseline EPR (`\label{eq:poi}`, eq. (12)): `half_trace_mul_inv_eq_singleNodeEPR`,
  `integral_singleNode_epr_eq_trace_div`, `integral_gaussianInfoMeasure_epr_eq_trace_div`.
- Gaussian-measure expectation asymptotics for Proposition 1 (`\label{lem:2}`, eq. (10)
  `\label{eq:ujh}`): `proposition1_gaussian_epr_tendsto`,
  `proposition1_gaussian_epr_tendsto_of_lipschitz`.
- Non-vacuity witnesses: `exists_proposition1_witness`, `exists_proposition1_lipschitz_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06515

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory Topology

/-! ### Gaussian moments, single-node baseline EPR, and Gaussian Proposition 1 -/

section GaussianEPR

variable {X : Type*} [Fintype X]

private lemma abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ (∑ i, ∑ j, |A i j|) * ‖u‖ * ‖v‖ := by
  have hexp : u ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, u i * A i j * v j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  calc
    |∑ i, ∑ j, u i * A i j * v j|
      ≤ ∑ i, ∑ j, |u i * A i j * v j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |A i j| * ‖u‖ * ‖v‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]
          have hu : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
          have hv : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
          have h1 := mul_le_mul_of_nonneg_right hu (abs_nonneg (A i j))
          have h2 := mul_le_mul h1 hv (abs_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))
          rw [mul_comm ‖u‖ |A i j|] at h2
          exact h2
    _ = (∑ i, ∑ j, |A i j|) * ‖u‖ * ‖v‖ := by simp_rw [← Finset.sum_mul]

/-- In the Gaussian local model with covariance $n_0^{-1} \mathbf{I}$,
$\frac{1}{2} \mathrm{tr}(\mathbf{H} (n_0^{-1} \mathbf{I})) =
\frac{\mathrm{tr}(\mathbf{H})}{2 n_0}$. -/
theorem half_trace_mul_inv_eq_singleNodeEPR [DecidableEq X] (H : Matrix X X ℝ) (n₀ : ℝ) :
    (1 / 2 : ℝ) * (H * ((n₀⁻¹ : ℝ) • (1 : Matrix X X ℝ))).trace = H.trace / (2 * n₀) := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]; ring

/-- Measure-theoretic expectation form of the single-node baseline EPR (eq. (12) `\label{eq:poi}`)
for any random information vector with isotropic covariance $\delta_{x_1, x_2} / n_0$. -/
theorem integral_singleNode_epr_eq_trace_div [DecidableEq X]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Matrix X X ℝ) (φStar : X → ℝ) (φHat₀ : Ω → X → ℝ) (n₀ : ℝ)
    (hint : ∀ x₁ x₂ : X,
      Integrable (fun ω ↦ (φHat₀ ω x₁ - φStar x₁) * (φHat₀ ω x₂ - φStar x₂)) μ)
    (hcov : ∀ x₁ x₂ : X,
      (∫ ω, (φHat₀ ω x₁ - φStar x₁) * (φHat₀ ω x₂ - φStar x₂) ∂μ) =
        if x₁ = x₂ then n₀⁻¹ else 0) :
    (1 / 2 : ℝ) * (∫ ω, (φHat₀ ω - φStar) ⬝ᵥ (H *ᵥ (φHat₀ ω - φStar)) ∂μ) =
      H.trace / (2 * n₀) := by
  have hexpand : ∀ ω : Ω, (φHat₀ ω - φStar) ⬝ᵥ (H *ᵥ (φHat₀ ω - φStar)) =
      ∑ x₁ : X, ∑ x₂ : X, H x₁ x₂ * ((φHat₀ ω x₁ - φStar x₁) * (φHat₀ ω x₂ - φStar x₂)) :=
    fun ω ↦ by
      simp only [dotProduct, mulVec, Pi.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun x₁ _ ↦
    integrable_finsetSum Finset.univ fun x₂ _ ↦ (hint x₁ x₂).const_mul (H x₁ x₂)]
  have hinner : ∀ x₁ : X,
      (∫ ω, ∑ x₂ : X, H x₁ x₂ * ((φHat₀ ω x₁ - φStar x₁) * (φHat₀ ω x₂ - φStar x₂)) ∂μ) =
        H x₁ x₁ * n₀⁻¹ := fun x₁ ↦ by
    rw [integral_finsetSum Finset.univ fun x₂ _ ↦ (hint x₁ x₂).const_mul (H x₁ x₂)]
    simp_rw [integral_const_mul, hcov, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp_rw [hinner, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]; ring

private lemma memLp_sub_coord_gaussianInfoMeasure (n : ℝ) (φStar : X → ℝ) (x : X) :
    MemLp (fun φ : X → ℝ ↦ φ x - φStar x) 2 (gaussianInfoMeasure n φStar) := by
  rw [gaussianInfoMeasure_def]
  exact ((memLp_id_gaussianReal 2).sub (memLp_const (φStar x))).comp_measurePreserving
    (measurePreserving_eval (fun y : X ↦ gaussianReal (φStar y) (Real.toNNReal n⁻¹)) x)

private lemma integrable_mul_sub_gaussianInfoMeasure (n : ℝ) (φStar : X → ℝ) (x₁ x₂ : X) :
    Integrable (fun φ : X → ℝ ↦ (φ x₁ - φStar x₁) * (φ x₂ - φStar x₂))
      (gaussianInfoMeasure n φStar) :=
  (memLp_sub_coord_gaussianInfoMeasure n φStar x₁).integrable_mul
    (memLp_sub_coord_gaussianInfoMeasure n φStar x₂)

private lemma integrable_norm_sq_gaussianInfoMeasure_std :
    Integrable (fun z : X → ℝ ↦ ‖z‖ ^ 2) (gaussianInfoMeasure 1 (0 : X → ℝ)) := by
  have hsum_int : Integrable (fun z : X → ℝ ↦ ∑ x : X, (z x) ^ 2)
      (gaussianInfoMeasure 1 (0 : X → ℝ)) :=
    integrable_finsetSum Finset.univ fun x _ ↦ by
      simpa [sq] using integrable_mul_sub_gaussianInfoMeasure 1 (0 : X → ℝ) x x
  refine hsum_int.mono' (continuous_norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hX : IsEmpty X
  · simp [Subsingleton.elim z 0]
  · rw [not_isEmpty_iff] at hX
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup (s := Finset.univ) Finset.univ_nonempty
      (fun x : X ↦ ‖z x‖₊)
    rw [Pi.norm_def, hx₀]
    simp only [coe_nnNorm, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun x ↦ (z x) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ x₀)

private lemma integral_mul_sub_gaussianInfoMeasure [DecidableEq X] {n₀ : ℝ} (hn₀ : 0 < n₀)
    (φStar : X → ℝ) (x₁ x₂ : X) :
    (∫ φ, (φ x₁ - φStar x₁) * (φ x₂ - φStar x₂) ∂(gaussianInfoMeasure n₀ φStar)) =
      if x₁ = x₂ then n₀⁻¹ else 0 := by
  rw [gaussianInfoMeasure_def]
  set v : NNReal := Real.toNNReal n₀⁻¹
  have hv_cast : (v : ℝ) = n₀⁻¹ := Real.coe_toNNReal n₀⁻¹ (inv_nonneg.mpr hn₀.le)
  by_cases h12 : x₁ = x₂
  · subst h12
    have hprod : ∀ φ : X → ℝ, (φ x₁ - φStar x₁) * (φ x₁ - φStar x₁) =
        ∏ x : X, if x = x₁ then (φ x - φStar x) ^ 2 else (1 : ℝ) := fun φ ↦ by
      simp [Finset.prod_ite_eq', sq]
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod (f := fun x t ↦ if x = x₁ then (t - φStar x) ^ 2 else 1)]
    have hfac : ∀ x : X,
        (∫ t, (if x = x₁ then (t - φStar x) ^ 2 else (1 : ℝ)) ∂(gaussianReal (φStar x) v)) =
          if x = x₁ then n₀⁻¹ else 1 := fun x ↦ by
      split_ifs with hx
      · subst hx
        have hvar : Var[id; gaussianReal (φStar x) v] = (v : ℝ) := variance_id_gaussianReal
        rw [variance_eq_integral measurable_id.aemeasurable] at hvar
        simpa [integral_id_gaussianReal, hv_cast] using hvar
      · simp
    simp [hfac]
  · have hprod : ∀ φ : X → ℝ, (φ x₁ - φStar x₁) * (φ x₂ - φStar x₂) =
        ∏ x : X, if x = x₁ then φ x - φStar x else if x = x₂ then φ x - φStar x else 1 := fun φ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₁)]
      simp only [ite_true]
      congr 1
      have h2 : x₂ ∈ Finset.univ.erase x₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ h2]
      have hrest : (∏ x ∈ (Finset.univ.erase x₁).erase x₂,
          if x = x₁ then φ x - φStar x else if x = x₂ then φ x - φStar x else 1) = 1 :=
        Finset.prod_eq_one fun x hx ↦ by
          have hx2 := (Finset.mem_erase.mp hx).1
          have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hx1, hx2]
      simp [Ne.symm h12, hrest]
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod
      (f := fun x t ↦ if x = x₁ then t - φStar x else if x = x₂ then t - φStar x else 1),
      ite_eq_right_iff.mpr (fun h ↦ (h12 h).elim)]
    refine Finset.prod_eq_zero (Finset.mem_univ x₁) ?_
    have hint_id : Integrable (fun t : ℝ ↦ t) (gaussianReal (φStar x₁) v) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    simp [integral_sub hint_id (integrable_const _), integral_id_gaussianReal]

/-- **Single-node baseline EPR (eq. (12) `\label{eq:poi}`)** instantiated directly on
`gaussianInfoMeasure n₀ φStar`: for $n_0 > 0$,
$\frac{1}{2} \mathbb{E}[(\boldsymbol{\phi} - \boldsymbol{\phi}^*)^{\mathrm{T}} \mathbf{H}
(\boldsymbol{\phi} - \boldsymbol{\phi}^*)] = \frac{\mathrm{tr}(\mathbf{H})}{2 n_0}$. -/
theorem integral_gaussianInfoMeasure_epr_eq_trace_div
    (H : Matrix X X ℝ) (φStar : X → ℝ) {n₀ : ℝ} (hn₀ : 0 < n₀) :
    (1 / 2 : ℝ) *
        (∫ φ, (φ - φStar) ⬝ᵥ (H *ᵥ (φ - φStar)) ∂(gaussianInfoMeasure n₀ φStar)) =
      H.trace / (2 * n₀) := by
  classical
  exact integral_singleNode_epr_eq_trace_div (gaussianInfoMeasure n₀ φStar) H φStar id n₀
    (integrable_mul_sub_gaussianInfoMeasure n₀ φStar)
    (integral_mul_sub_gaussianInfoMeasure hn₀ φStar)

private lemma gaussianInfoMeasure_eq_map_std {n : ℝ} (hn : 0 < n) (φStar : X → ℝ) :
    gaussianInfoMeasure n φStar =
      (gaussianInfoMeasure 1 (0 : X → ℝ)).map (fun z : X → ℝ ↦ φStar + (Real.sqrt n)⁻¹ • z) := by
  rw [gaussianInfoMeasure_def, gaussianInfoMeasure_def]
  simp only [Pi.zero_apply, inv_one, Real.toNNReal_one]
  have hmap := (Measure.pi_map_pi (μ := fun _ : X ↦ gaussianReal 0 1)
    (f := fun x (t : ℝ) ↦ φStar x + (Real.sqrt n)⁻¹ * t)
    (fun x ↦ ((measurable_const.mul measurable_id).const_add (φStar x)).aemeasurable)).symm
  rw [show (fun (z : X → ℝ) (x : X) ↦ φStar x + (Real.sqrt n)⁻¹ * z x) =
    (fun z : X → ℝ ↦ φStar + (Real.sqrt n)⁻¹ • z) by ext z x; simp] at hmap
  rw [← hmap]; congr 1; ext x : 1
  rw [show (fun t : ℝ ↦ φStar x + (Real.sqrt n)⁻¹ * t) =
      (fun t : ℝ ↦ φStar x + t) ∘ (fun t : ℝ ↦ (Real.sqrt n)⁻¹ * t) from rfl,
    ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mk, mul_one,
      Real.coe_toNNReal n⁻¹ (inv_nonneg.mpr hn.le), inv_pow, Real.sq_sqrt hn.le]

/-- **Proposition 1 (`\label{lem:2}`, eq. (10) `\label{eq:ujh}`) — Genuine Gaussian-Measure
Expectation Asymptotics**: under the hypotheses of `proposition1_excessPopRisk_isLittleO` together
with measurability and at-most-quadratic excess-risk growth,
$n \cdot (R_n(\hat{\boldsymbol{\theta}}) - \frac{1}{2} \mathbb{E}_{\mathtt{G}}[(\boldsymbol{\phi} -
\boldsymbol{\phi}^*)^{\mathrm{T}} \mathbf{H} (\boldsymbol{\phi} - \boldsymbol{\phi}^*)]) \to 0$
as $n \to \infty$. -/
theorem proposition1_gaussian_epr_tendsto {D : ℕ} {P : X → ℝ}
    (hP : IsPosDistribution P) (l : X → (Fin D → ℝ) → ℝ) (θStar : Fin D → ℝ)
    (hl : ∀ x, ContDiffAt ℝ 2 (l x) θStar)
    (hmin : IsLocalMin (popRisk P l) θStar)
    (hΘ : (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef)
    (θHat : (X → ℝ) → (Fin D → ℝ)) (hmeas : Measurable θHat)
    (hcont : Tendsto θHat (𝓝 (refInfoVec P)) (𝓝 θStar))
    (hfoc : ∀ᶠ φ in 𝓝 (refInfoVec P),
      ∑ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ) = 0)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ, |popRisk P l (θHat φ) - popRisk P l θStar| ≤ C * (1 + ‖φ - refInfoVec P‖ ^ 2))
    (hmeas_l : ∀ x, Measurable (l x)) :
    Tendsto
      (fun n : ℝ ↦
        n * ((∫ φ, (popRisk P l (θHat φ) - popRisk P l θStar)
            ∂(gaussianInfoMeasure n (refInfoVec P))) -
          (1 / 2 : ℝ) *
            (∫ φ, ((φ - refInfoVec P) ⬝ᵥ (lossEPRNormMatrix P l θStar *ᵥ (φ - refInfoVec P)))
              ∂(gaussianInfoMeasure n (refInfoVec P)))))
      atTop (𝓝 0) := by
  set φStar : X → ℝ := refInfoVec P
  set H : Matrix X X ℝ := lossEPRNormMatrix P l θStar
  set μ₀ : Measure (X → ℝ) := gaussianInfoMeasure 1 (0 : X → ℝ)
  set f₁ : (X → ℝ) → ℝ := fun φ ↦ popRisk P l (θHat φ) - popRisk P l θStar
  set f₂ : (X → ℝ) → ℝ := fun φ ↦ (1 / 2 : ℝ) * ((φ - φStar) ⬝ᵥ (H *ᵥ (φ - φStar)))
  have hlittle := proposition1_excessPopRisk_isLittleO hP l θStar hl hmin hΘ θHat hcont hfoc
  obtain ⟨C, hC_nonneg, hC⟩ := hgrowth
  have hf₁_meas : Measurable f₁ := by
    have hpop : Measurable (popRisk P l) := by
      rw [show popRisk P l = fun θ ↦ ∑ x : X, P x * l x θ from funext (popRisk_def P l)]
      exact Finset.measurable_sum _ fun x _ ↦ measurable_const.mul (hmeas_l x)
    exact (hpop.comp hmeas).sub measurable_const
  have hf₂_cont : Continuous f₂ := continuous_const.mul <| by
    simp only [dotProduct, mulVec]
    exact continuous_finsetSum _ fun x₁ _ ↦ ((continuous_apply x₁).sub continuous_const).mul
      (continuous_finsetSum _ fun x₂ _ ↦
        continuous_const.mul ((continuous_apply x₂).sub continuous_const))
  let F : ℝ → (X → ℝ) → ℝ := fun n z ↦
    n * (f₁ (φStar + (Real.sqrt n)⁻¹ • z) - f₂ (φStar + (Real.sqrt n)⁻¹ • z))
  have hT_cont : ∀ n : ℝ, Continuous (fun z : X → ℝ ↦ φStar + (Real.sqrt n)⁻¹ • z) := fun n ↦
    by fun_prop
  have hnorm_sc : ∀ {n : ℝ} (_ : 0 < n) (z : X → ℝ),
      ‖(φStar + (Real.sqrt n)⁻¹ • z) - φStar‖ ^ 2 = n⁻¹ * ‖z‖ ^ 2 := fun {n} hn z ↦ by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)), mul_pow, inv_pow, Real.sq_sqrt hn.le]
  set CH : ℝ := (1 / 2 : ℝ) * ∑ x₁ : X, ∑ x₂ : X, |H x₁ x₂|
  have hf₂_bound : ∀ φ : X → ℝ, |f₂ φ| ≤ CH * ‖φ - φStar‖ ^ 2 := fun φ ↦ by
    dsimp [f₂, CH]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simpa [sq, mul_assoc] using
      mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le H (φ - φStar) (φ - φStar))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have heq_int : ∀ᶠ n : ℝ in atTop,
      n * ((∫ φ, f₁ φ ∂(gaussianInfoMeasure n φStar)) -
          (1 / 2 : ℝ) *
            (∫ φ, ((φ - φStar) ⬝ᵥ (H *ᵥ (φ - φStar))) ∂(gaussianInfoMeasure n φStar))) =
        ∫ z, F n z ∂μ₀ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    have hT_m := (hT_cont n).measurable.aemeasurable (μ := μ₀)
    rw [gaussianInfoMeasure_eq_map_std hn φStar, integral_map hT_m hf₁_meas.aestronglyMeasurable,
      ← integral_const_mul (1 / 2 : ℝ), integral_map hT_m hf₂_cont.aestronglyMeasurable]
    have h1_int : Integrable (fun z ↦ f₁ (φStar + (Real.sqrt n)⁻¹ • z)) μ₀ :=
      (((integrable_const (1 : ℝ)).add
        (integrable_norm_sq_gaussianInfoMeasure_std.const_mul n⁻¹)).const_mul C).mono'
        (hf₁_meas.comp (hT_cont n).measurable).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]
          have hle := hC (φStar + (Real.sqrt n)⁻¹ • z)
          rw [hnorm_sc hn z] at hle
          exact hle)
    have h2_int : Integrable (fun z ↦ f₂ (φStar + (Real.sqrt n)⁻¹ • z)) μ₀ :=
      (integrable_norm_sq_gaussianInfoMeasure_std.const_mul (CH * n⁻¹)).mono'
        (hf₂_cont.measurable.comp (hT_cont n).measurable).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]
          have hle := hf₂_bound (φStar + (Real.sqrt n)⁻¹ • z)
          rw [hnorm_sc hn z, ← mul_assoc] at hle
          exact hle)
    rw [← integral_sub h1_int h2_int, ← integral_const_mul]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (hlittle.bound (by norm_num : (0 : ℝ) < 1))
  let M : ℝ := 1 + C * (δ ^ 2)⁻¹ + C + CH
  have hM_bound : ∀ᶠ n : ℝ in atTop, ∀ᵐ z ∂μ₀, ‖F n z‖ ≤ M * ‖z‖ ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    refine Eventually.of_forall fun z ↦ ?_
    set φ : X → ℝ := φStar + (Real.sqrt n)⁻¹ • z
    have hns := hnorm_sc hn z
    rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_mul, abs_of_pos hn]
    have hCH_nn : 0 ≤ CH := mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    by_cases hnear : dist φ φStar < δ
    · have h1 := hδ hnear
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖φ - refInfoVec P‖), one_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hn.le
      rw [hns, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h2
      have h1M : 1 ≤ M := by
        dsimp [M]; linarith [mul_nonneg hC_nonneg (inv_nonneg.mpr (sq_nonneg δ))]
      exact h2.trans (by nlinarith [sq_nonneg ‖z‖])
    · push Not at hnear
      rw [dist_eq_norm] at hnear
      have hδsq : δ ^ 2 ≤ n⁻¹ * ‖z‖ ^ 2 := by rw [← hns]; exact pow_le_pow_left₀ hδ_pos.le hnear 2
      have hn_le : n ≤ (δ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
        have h1 : n * δ ^ 2 ≤ ‖z‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hδsq hn.le
          rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this
        have hδ2 := sq_pos_of_pos hδ_pos
        calc
          n = (δ ^ 2)⁻¹ * (n * δ ^ 2) := by field_simp [hδ2.ne']
          _ ≤ (δ ^ 2)⁻¹ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ2.le)
      have hf1 : n * |f₁ φ| ≤ (C * (δ ^ 2)⁻¹ + C) * ‖z‖ ^ 2 := by
        calc
          n * |f₁ φ| ≤ n * (C * (1 + n⁻¹ * ‖z‖ ^ 2)) := by
            rw [← hns]; exact mul_le_mul_of_nonneg_left (hC φ) hn.le
          _ = C * n + C * ‖z‖ ^ 2 := by field_simp [hn.ne']
          _ ≤ (C * (δ ^ 2)⁻¹ + C) * ‖z‖ ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hn_le hC_nonneg]
      have hf2 : n * |f₂ φ| ≤ CH * ‖z‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hf₂_bound φ) hn.le
        rw [hns] at this; field_simp [hn.ne'] at this; linarith
      calc
        n * |f₁ φ - f₂ φ| ≤ n * |f₁ φ| + n * |f₂ φ| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) hn.le
        _ ≤ M * ‖z‖ ^ 2 := by dsimp [M]; nlinarith [sq_nonneg ‖z‖]
  have hpointwise : ∀ᵐ z ∂μ₀, Tendsto (fun n : ℝ ↦ F n z) atTop (𝓝 0) :=
    Eventually.of_forall fun z ↦ by
      by_cases hz : z = 0
      · subst hz
        have h0 : f₁ φStar - f₂ φStar = 0 := by
          have h1 := (hlittle.bound (by norm_num : (0 : ℝ) < 1)).self_of_nhds
          dsimp only [f₁, f₂]
          simp only [sub_self, mulVec_zero, dotProduct_zero, mul_zero, sub_zero]
          simpa using h1
        simp only [F, smul_zero, add_zero, h0, mul_zero]; exact tendsto_const_nhds
      · have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
        have harg : Tendsto (fun n : ℝ ↦ φStar + (Real.sqrt n)⁻¹ • z) atTop (𝓝 φStar) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).smul_const z)
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          harg.eventually (hlittle.bound (div_pos (half_pos hε) hz_pos))] with n hn hbn
        rw [Real.dist_eq, sub_zero]; dsimp only [F]; rw [abs_mul, abs_of_pos hn]
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖φStar + (Real.sqrt n)⁻¹ • z - refInfoVec P‖),
          hnorm_sc hn z] at hbn
        calc
          n * |f₁ (φStar + (Real.sqrt n)⁻¹ • z) - f₂ (φStar + (Real.sqrt n)⁻¹ • z)|
            ≤ n * ((ε / 2 / ‖z‖ ^ 2) * (n⁻¹ * ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left hbn hn.le
          _ = ε / 2 := by field_simp [hn.ne', hz_pos.ne']
          _ < ε := half_lt_self hε
  have hdct : Tendsto (fun n : ℝ ↦ ∫ z, F n z ∂μ₀) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (fun z : X → ℝ ↦ M * ‖z‖ ^ 2)
      (Eventually.of_forall fun n ↦
        (measurable_const.mul ((hf₁_meas.comp (hT_cont n).measurable).sub
          (hf₂_cont.measurable.comp (hT_cont n).measurable))).aestronglyMeasurable)
      hM_bound (integrable_norm_sq_gaussianInfoMeasure_std.const_mul M) hpointwise
  exact hdct.congr' (heq_int.mono fun _ h ↦ h.symm)

/-- Corollary of `proposition1_gaussian_epr_tendsto` under the Lipschitz-loss hypothesis of
Proposition 1 (`\label{lem:2}`) and affine estimator growth. -/
theorem proposition1_gaussian_epr_tendsto_of_lipschitz {D : ℕ} {P : X → ℝ}
    (hP : IsPosDistribution P) (l : X → (Fin D → ℝ) → ℝ) (θStar : Fin D → ℝ)
    (hl : ∀ x, ContDiffAt ℝ 2 (l x) θStar) (K : NNReal) (hlip : ∀ x, LipschitzWith K (l x))
    (hmin : IsLocalMin (popRisk P l) θStar)
    (hΘ : (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef)
    (θHat : (X → ℝ) → (Fin D → ℝ)) (hmeas : Measurable θHat)
    (hcont : Tendsto θHat (𝓝 (refInfoVec P)) (𝓝 θStar))
    (hfoc : ∀ᶠ φ in 𝓝 (refInfoVec P),
      ∑ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ) = 0)
    (hlin : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, ‖θHat φ - θStar‖ ≤ C * (1 + ‖φ - refInfoVec P‖)) :
    Tendsto
      (fun n : ℝ ↦
        n * ((∫ φ, (popRisk P l (θHat φ) - popRisk P l θStar)
            ∂(gaussianInfoMeasure n (refInfoVec P))) -
          (1 / 2 : ℝ) *
            (∫ φ, ((φ - refInfoVec P) ⬝ᵥ (lossEPRNormMatrix P l θStar *ᵥ (φ - refInfoVec P)))
              ∂(gaussianInfoMeasure n (refInfoVec P)))))
      atTop (𝓝 0) := by
  obtain ⟨C, hC_nonneg, hC⟩ := hlin
  refine proposition1_gaussian_epr_tendsto hP l θStar hl hmin hΘ θHat hmeas hcont hfoc
    ⟨2 * (K : ℝ) * C, by positivity, fun φ ↦ ?_⟩ (fun x ↦ (hlip x).continuous.measurable)
  have hpop : |popRisk P l (θHat φ) - popRisk P l θStar| ≤ (K : ℝ) * ‖θHat φ - θStar‖ := by
    simp only [popRisk_def, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      |∑ x, P x * (l x (θHat φ) - l x θStar)|
        ≤ ∑ x, P x * |l x (θHat φ) - l x θStar| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ by
            rw [abs_mul, abs_of_pos (hP.pos x)])
      _ ≤ ∑ x, P x * ((K : ℝ) * ‖θHat φ - θStar‖) := Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left
            (by simpa [Real.dist_eq, dist_eq_norm] using (hlip x).dist_le_mul (θHat φ) θStar)
            (hP.nonneg x)
      _ = (K : ℝ) * ‖θHat φ - θStar‖ := by rw [← Finset.sum_mul, hP.sum_eq_one, one_mul]
  have h1 : 1 + ‖φ - refInfoVec P‖ ≤ 2 * (1 + ‖φ - refInfoVec P‖ ^ 2) := by
    nlinarith [sq_nonneg (‖φ - refInfoVec P‖ - 1)]
  calc
    |popRisk P l (θHat φ) - popRisk P l θStar|
      ≤ (K : ℝ) * (C * (1 + ‖φ - refInfoVec P‖)) :=
        hpop.trans (mul_le_mul_of_nonneg_left (hC φ) (NNReal.coe_nonneg K))
    _ ≤ 2 * (K : ℝ) * C * (1 + ‖φ - refInfoVec P‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 hC_nonneg) (NNReal.coe_nonneg K)
        linarith

end GaussianEPR

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for Proposition 1 (`\label{lem:2}`) on $\mathcal{X} =
\mathrm{Fin}\, 2$ with uniform $P_X = (1/2, 1/2)$ and quadratic loss
$l(x; \theta) = \frac{1}{2} (\theta - x)^2$, jointly satisfying all hypotheses and conclusions of
`proposition1_excessPopRisk_isLittleO` and `proposition1_gaussian_epr_tendsto` with
$\mathrm{tr}(\mathbf{H}) = \frac{1}{4} > 0$. -/
theorem exists_proposition1_witness :
    ∃ (P : Fin 2 → ℝ) (l : Fin 2 → (Fin 1 → ℝ) → ℝ) (θStar : Fin 1 → ℝ)
      (θHat : (Fin 2 → ℝ) → (Fin 1 → ℝ)),
      IsPosDistribution P ∧ (∀ x, ContDiffAt ℝ 2 (l x) θStar) ∧
      IsLocalMin (popRisk P l) θStar ∧ (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef ∧
      0 < (lossEPRNormMatrix P l θStar).trace ∧
      ((fun φ ↦ popRisk P l (θHat φ) - popRisk P l θStar -
          (1 / 2 : ℝ) *
            ((φ - refInfoVec P) ⬝ᵥ (lossEPRNormMatrix P l θStar *ᵥ (φ - refInfoVec P))))
        =o[𝓝 (refInfoVec P)] fun φ ↦ ‖φ - refInfoVec P‖ ^ 2) ∧
      Tendsto
        (fun n : ℝ ↦
          n * ((∫ φ, (popRisk P l (θHat φ) - popRisk P l θStar)
              ∂(gaussianInfoMeasure n (refInfoVec P))) -
            (1 / 2 : ℝ) *
              (∫ φ, ((φ - refInfoVec P) ⬝ᵥ (lossEPRNormMatrix P l θStar *ᵥ (φ - refInfoVec P)))
                ∂(gaussianInfoMeasure n (refInfoVec P)))))
        atTop (𝓝 0) := by
  let P : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let a : Fin 2 → ℝ := ![0, 1]
  let l : Fin 2 → (Fin 1 → ℝ) → ℝ := fun x θ ↦ (1 / 2 : ℝ) * (θ 0 - a x) ^ 2
  let θStar : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let S : (Fin 2 → ℝ) → ℝ := fun φ ↦ ∑ x : Fin 2, Real.sqrt (P x) * φ x
  let θHat : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun φ _ ↦
    if (1 / 2 : ℝ) ≤ S φ then (∑ x : Fin 2, Real.sqrt (P x) * φ x * a x) / S φ else 1 / 2
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hP : IsPosDistribution P := isPosDistribution_iff.mpr ⟨fun _ ↦ by norm_num [P], by simp [P]⟩
  have hl_smooth : ∀ x, ContDiffAt ℝ 2 (l x) θStar := fun x ↦
    (contDiff_const.mul (((p₀.contDiff (n := 2)).sub contDiff_const).pow 2)).contDiffAt
  have hmin : IsLocalMin (popRisk P l) θStar := Filter.Eventually.of_forall fun θ ↦ by
    simp only [popRisk_def, l, P, a, θStar, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (θ 0 - 1 / 2)]
  have hgrad : ∀ x θ, lossGrad l x θ = fun _ ↦ θ 0 - a x := fun x θ ↦ by
    ext d; obtain rfl : d = 0 := Subsingleton.elim d 0
    have hsq : HasFDerivAt (l x) ((θ 0 - a x) • p₀) θ := by
      have h1 := ((p₀.hasFDerivAt (x := θ)).sub_const (a x)).pow 2 |>.const_mul (1 / 2 : ℝ)
      have hder : (1 / 2 : ℝ) • ((2 : ℕ) • (p₀ θ - a x) ^ (2 - 1)) • p₀ = (θ 0 - a x) • p₀ := by
        ext v; simp [p₀]; ring
      exact hder ▸ h1
    simp [lossGrad_apply, hsq.fderiv, p₀]
  have hhess : ∀ x, lossHess l x θStar = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x ↦ by
    ext d₁ d₂; obtain rfl : d₁ = 0 := Subsingleton.elim d₁ 0
    obtain rfl : d₂ = 0 := Subsingleton.elim d₂ 0
    have hfun : (fun θ' ↦ lossGrad l x θ' 0) = fun θ' ↦ p₀ θ' - a x :=
      funext fun θ' ↦ by rw [hgrad]; rfl
    rw [lossHess_apply, hfun, (p₀.hasFDerivAt.sub_const (a x)).fderiv]
    simp [p₀]
  have hΘ_eq : expectedHessian P (fun x ↦ lossHess l x θStar) = 1 := by
    simp [expectedHessian_def, hhess, ← Finset.sum_smul, hP.sum_eq_one]
  have hΘ : (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef := by
    rw [hΘ_eq]; exact Matrix.PosDef.one
  have htrace : 0 < (lossEPRNormMatrix P l θStar).trace := by
    have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by
      rw [← Matrix.mul_one (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹]
      exact Matrix.nonsing_inv_mul (1 : Matrix (Fin 1) (Fin 1) ℝ) (by simp)
    simp only [lossEPRNormMatrix_def, hΘ_eq, Matrix.trace, Matrix.diag_apply, eprNormMatrix_apply]
    rw [Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one, h1inv]
    simp only [one_mulVec, hgrad, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, P, a, θStar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)
  have hS_ref : S (refInfoVec P) = 1 := by
    simpa [S, dotProduct, refInfoVec_apply, sq] using sum_sq_refInfoVec hP
  have hS_ev : ∀ᶠ φ in 𝓝 (refInfoVec P), (1 / 2 : ℝ) < S φ :=
    hS_cont.continuousAt.eventually (by rw [hS_ref]; exact Ioi_mem_nhds (by norm_num))
  have hcont : Tendsto θHat (𝓝 (refInfoVec P)) (𝓝 θStar) := by
    rw [tendsto_pi_nhds]; intro d; obtain rfl : d = 0 := Subsingleton.elim d 0
    have hnum_cont : Continuous (fun φ : Fin 2 → ℝ ↦ ∑ x : Fin 2, Real.sqrt (P x) * φ x * a x) :=
      continuous_finsetSum _ fun x _ ↦
        (continuous_const.mul (continuous_apply x)).mul continuous_const
    have hnum_ref : (∑ x : Fin 2, Real.sqrt (P x) * refInfoVec P x * a x) = 1 / 2 := by
      simp only [P, a, refInfoVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
      exact Real.mul_self_sqrt (by norm_num)
    have hratio : Tendsto (fun φ ↦ (∑ x : Fin 2, Real.sqrt (P x) * φ x * a x) / S φ)
        (𝓝 (refInfoVec P)) (𝓝 (1 / 2)) := by
      have hdiv := (hnum_cont.continuousAt.tendsto).div hS_cont.continuousAt.tendsto
        (by rw [hS_ref]; norm_num)
      rw [hnum_ref, hS_ref, div_one] at hdiv
      exact hdiv
    refine hratio.congr' (hS_ev.mono fun φ hφ ↦ ?_)
    dsimp only [θHat]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hφ.le).elim)]
  have hfoc : ∀ᶠ φ in 𝓝 (refInfoVec P),
      ∑ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ) = 0 :=
    hS_ev.mono fun φ hφ ↦ by
      ext d; obtain rfl : d = 0 := Subsingleton.elim d 0
      have hS_ne : S φ ≠ 0 := by linarith
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hgrad, θHat]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hφ.le).elim)]
      have hcalc : (∑ x : Fin 2, Real.sqrt (P x) * φ x *
          ((∑ y : Fin 2, Real.sqrt (P y) * φ y * a y) / S φ - a x)) =
          S φ * ((∑ y : Fin 2, Real.sqrt (P y) * φ y * a y) / S φ) -
            ∑ x : Fin 2, Real.sqrt (P x) * φ x * a x := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S]
      rw [hcalc, mul_div_cancel₀ _ hS_ne, sub_self]
  have hmeas : Measurable θHat := Measurable.of_eval fun _ ↦ by
    have hnum_m : Measurable (fun φ : Fin 2 → ℝ ↦ ∑ x : Fin 2, Real.sqrt (P x) * φ x * a x) :=
      Finset.measurable_sum _ fun x _ ↦
        (measurable_const.mul (measurable_pi_apply x)).mul measurable_const
    exact Measurable.ite (measurableSet_le measurable_const hS_cont.measurable)
      (hnum_m.div hS_cont.measurable) measurable_const
  have hgrowth : ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ, |popRisk P l (θHat φ) - popRisk P l θStar| ≤ C * (1 + ‖φ - refInfoVec P‖ ^ 2) := by
    refine ⟨8, by norm_num, fun φ ↦ ?_⟩
    have hpop_eq :
        popRisk P l (θHat φ) - popRisk P l θStar = (1 / 2 : ℝ) * (θHat φ 0 - 1 / 2) ^ 2 := by
      simp only [popRisk_def, l, P, a, θStar, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hpop_eq, abs_of_nonneg (by positivity)]
    by_cases hS : (1 / 2 : ℝ) ≤ S φ
    · have hval : θHat φ 0 = (Real.sqrt (1 / 2) * φ 1) / S φ := by
        dsimp only [θHat]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hS).elim)]
        simp [P, a, Fin.sum_univ_two]
      have habs : |θHat φ 0| ≤ 2 * |φ 1| := by
        rw [hval, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_pos (by linarith : (0 : ℝ) < S φ), div_le_iff₀ (by linarith : (0 : ℝ) < S φ)]
        have hsq_le : Real.sqrt (1 / 2) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
        nlinarith [mul_le_mul_of_nonneg_right hsq_le (abs_nonneg (φ 1)), abs_nonneg (φ 1)]
      have hφ1 : |φ 1| ≤ ‖φ - refInfoVec P‖ + 1 := by
        have h1 : |φ 1 - refInfoVec P 1| ≤ ‖φ - refInfoVec P‖ :=
          norm_le_pi_norm (φ - refInfoVec P) 1
        have h2 : refInfoVec P 1 ≤ 1 := by rw [refInfoVec_apply, Real.sqrt_le_one]; norm_num [P]
        have h3 : 0 ≤ refInfoVec P 1 := by rw [refInfoVec_apply]; exact Real.sqrt_nonneg _
        have htri := abs_add_le (φ 1 - refInfoVec P 1) (refInfoVec P 1)
        rw [sub_add_cancel, abs_of_nonneg h3] at htri; linarith
      have hdiff : |θHat φ 0 - 1 / 2| ≤ 2 * ‖φ - refInfoVec P‖ + 5 / 2 := by
        have := abs_sub (θHat φ 0) (1 / 2 : ℝ)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this; linarith
      have hsq : (θHat φ 0 - 1 / 2) ^ 2 ≤ (2 * ‖φ - refInfoVec P‖ + 5 / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      nlinarith [sq_nonneg (‖φ - refInfoVec P‖ - 1)]
    · dsimp only [θHat]; rw [ite_eq_right_iff.mpr (fun h ↦ (hS h).elim)]; norm_num; positivity
  have hmeas_l : ∀ x, Measurable (l x) := fun x ↦
    measurable_const.mul (((measurable_pi_apply (0 : Fin 1)).sub measurable_const).pow_const 2)
  exact ⟨P, l, θStar, θHat, hP, hl_smooth, hmin, hΘ, htrace,
    proposition1_excessPopRisk_isLittleO hP l θStar hl_smooth hmin hΘ θHat hcont hfoc,
    proposition1_gaussian_epr_tendsto hP l θStar hl_smooth hmin hΘ θHat hmeas hcont hfoc
      hgrowth hmeas_l⟩

/-- Concrete Lipschitz-loss non-vacuity witness for Proposition 1 (`\label{lem:2}`) on
$\mathcal{X} = \mathrm{Fin}\, 2$ with
$l(x; \theta) = \sqrt{1 + \theta_0^2} - a_x \arctan(\theta_0)$, jointly satisfying
`proposition1_excessPopRisk_isLittleO` and `proposition1_gaussian_epr_tendsto_of_lipschitz` with
Lipschitz constant $K = 3 / 2$. -/
theorem exists_proposition1_lipschitz_witness :
    ∃ (P : Fin 2 → ℝ) (l : Fin 2 → (Fin 1 → ℝ) → ℝ) (θStar : Fin 1 → ℝ)
      (θHat : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (K : NNReal),
      IsPosDistribution P ∧ (∀ x, ContDiffAt ℝ 2 (l x) θStar) ∧
      (∀ x, LipschitzWith K (l x)) ∧ IsLocalMin (popRisk P l) θStar ∧
      (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef ∧
      0 < (lossEPRNormMatrix P l θStar).trace ∧ Measurable θHat ∧
      Tendsto θHat (𝓝 (refInfoVec P)) (𝓝 θStar) ∧
      (∀ᶠ φ in 𝓝 (refInfoVec P),
        ∑ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ) = 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ φ, ‖θHat φ - θStar‖ ≤ C * (1 + ‖φ - refInfoVec P‖)) ∧
      ((fun φ ↦ popRisk P l (θHat φ) - popRisk P l θStar -
          (1 / 2 : ℝ) *
            ((φ - refInfoVec P) ⬝ᵥ (lossEPRNormMatrix P l θStar *ᵥ (φ - refInfoVec P))))
        =o[𝓝 (refInfoVec P)] fun φ ↦ ‖φ - refInfoVec P‖ ^ 2) ∧
      Tendsto
        (fun n : ℝ ↦
          n * ((∫ φ, (popRisk P l (θHat φ) - popRisk P l θStar)
              ∂(gaussianInfoMeasure n (refInfoVec P))) -
            (1 / 2 : ℝ) *
              (∫ φ, ((φ - refInfoVec P) ⬝ᵥ (lossEPRNormMatrix P l θStar *ᵥ (φ - refInfoVec P)))
                ∂(gaussianInfoMeasure n (refInfoVec P)))))
        atTop (𝓝 0) := by
  let P : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let a : Fin 2 → ℝ := ![-(1 / 2), 1 / 2]
  let f : Fin 2 → ℝ → ℝ := fun x t ↦ Real.sqrt (1 + t ^ 2) - a x * Real.arctan t
  let f' : Fin 2 → ℝ → ℝ := fun x t ↦ t / Real.sqrt (1 + t ^ 2) - a x / (1 + t ^ 2)
  let l : Fin 2 → (Fin 1 → ℝ) → ℝ := fun x θ ↦ f x (θ 0)
  let θStar : Fin 1 → ℝ := 0
  let K : NNReal := ⟨3 / 2, by norm_num⟩
  let S : (Fin 2 → ℝ) → ℝ := fun φ ↦ ∑ x : Fin 2, Real.sqrt (P x) * φ x
  let m : (Fin 2 → ℝ) → ℝ := fun φ ↦
    if (1 / 2 : ℝ) ≤ S φ then (∑ x : Fin 2, Real.sqrt (P x) * φ x * a x) / S φ else 0
  let g : ℝ → ℝ := fun t ↦ t / Real.sqrt ((1 + Real.sqrt (1 + 4 * t ^ 2)) / 2)
  let θHat : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun φ _ ↦ g (m φ)
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hP : IsPosDistribution P :=
    isPosDistribution_iff.mpr ⟨fun _ ↦ by norm_num [P], by simp [P]⟩
  have hsqrt_eq : ∀ t : ℝ, Real.sqrt (1 + t ^ 2) =
      Real.exp (Real.log (1 + t ^ 2) * (1 / 2)) :=
    fun t ↦ by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
  have hsqrt_cd : ContDiff ℝ 2 (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) := by
    rw [show (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) =
        fun t : ℝ ↦ Real.exp (Real.log (1 + t ^ 2) * (1 / 2)) from funext hsqrt_eq]
    exact Real.contDiff_exp.comp
      (((contDiff_const.add (contDiff_id.pow 2)).log fun t ↦ by positivity).mul contDiff_const)
  have hl_smooth : ∀ x, ContDiffAt ℝ 2 (l x) θStar := fun x ↦
    ((hsqrt_cd.sub (contDiff_const.mul Real.contDiff_arctan)).comp
      (p₀.contDiff (n := 2))).contDiffAt
  have hsqrt_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := fun t ↦ by
    rw [show (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) =
        fun s : ℝ ↦ Real.exp (Real.log (1 + s ^ 2) * (1 / 2)) from funext hsqrt_eq]
    have hu : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2)) ((1 + t ^ 2)⁻¹ * (2 * t)) t :=
      (Real.hasDerivAt_log (by positivity)).comp t hu
    convert (hlog.mul_const (1 / 2)).exp using 1
    have hr_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← hsqrt_eq t]
    calc
      t / Real.sqrt (1 + t ^ 2)
        = (t * Real.sqrt (1 + t ^ 2)) / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by
          field_simp [hr_pos.ne']
      _ = Real.sqrt (1 + t ^ 2) * ((1 + t ^ 2)⁻¹ * (2 * t) * (1 / 2)) := by
          rw [Real.mul_self_sqrt (by positivity)]; field_simp
  have hf_deriv : ∀ x t, HasDerivAt (f x) (f' x t) t := fun x t ↦ by
    have ha := (Real.hasDerivAt_arctan t).const_mul (a x)
    rw [mul_one_div] at ha; exact (hsqrt_deriv t).sub ha
  have hlip : ∀ x, LipschitzWith K (l x) := fun x ↦ by
    have hbound : ∀ t : ℝ, ‖f' x t‖ ≤ (K : ℝ) := fun t ↦ by
      rw [Real.norm_eq_abs]
      have h1 : |t / Real.sqrt (1 + t ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
          div_le_one (Real.sqrt_pos.mpr (by positivity))]
        exact Real.abs_le_sqrt (by linarith [sq_nonneg t])
      have h2 : |a x / (1 + t ^ 2)| ≤ 1 / 2 := by
        have ha_le : |a x| ≤ 1 / 2 := by fin_cases x <;> norm_num [a]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
        exact (div_le_self (abs_nonneg _) (by linarith [sq_nonneg t])).trans ha_le
      have hK : (K : ℝ) = 3 / 2 := rfl
      linarith [abs_sub (t / Real.sqrt (1 + t ^ 2)) (a x / (1 + t ^ 2))]
    rw [lipschitzWith_iff_norm_sub_le]; intro θ₁ θ₂
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hf_deriv x t).hasDerivWithinAt) (fun t _ ↦ hbound t)
      convex_univ (Set.mem_univ (θ₂ 0)) (Set.mem_univ (θ₁ 0))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [Real.norm_eq_abs]
    have hpi : |θ₁ 0 - θ₂ 0| ≤ ‖θ₁ - θ₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) 0
    exact hmvt.trans (mul_le_mul_of_nonneg_left hpi K.coe_nonneg)
  have hmin : IsLocalMin (popRisk P l) θStar := Filter.Eventually.of_forall fun θ ↦ by
    have hpop : popRisk P l θ = Real.sqrt (1 + (θ 0) ^ 2) := by
      simp only [popRisk_def, l, f, P, a, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have hpop0 : popRisk P l θStar = 1 := by simp [popRisk_def, l, f, P, a, θStar]
    rw [hpop, hpop0]; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (θ 0)])
  have hgrad : ∀ x θ, lossGrad l x θ = fun _ ↦ f' x (θ 0) := fun x θ ↦ by
    ext d; obtain rfl : d = 0 := Subsingleton.elim d 0
    have hd : HasFDerivAt (l x) (f' x (θ 0) • p₀) θ :=
      show HasFDerivAt (f x ∘ p₀) (f' x (θ 0) • p₀) θ from
        (hf_deriv x (θ 0)).comp_hasFDerivAt θ p₀.hasFDerivAt
    rw [lossGrad_apply, hd.fderiv]; simp [p₀]
  have hhess : ∀ x, lossHess l x θStar = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x ↦ by
    ext d₁ d₂; obtain rfl : d₁ = 0 := Subsingleton.elim d₁ 0
    obtain rfl : d₂ = 0 := Subsingleton.elim d₂ 0
    have hq1 : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) 1 0 := by
      convert (hasDerivAt_id (0 : ℝ)).div (hsqrt_deriv 0) (by norm_num) using 1
      · rfl
      · norm_num
    have hq2 : HasDerivAt (fun t : ℝ ↦ a x / (1 + t ^ 2)) 0 0 := by
      convert (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).inv (by norm_num)).const_mul (a x) using 1
      · ext t; simp [div_eq_mul_inv]
      · norm_num
    have hf'_deriv : HasDerivAt (f' x) 1 0 := by convert hq1.sub hq2 using 1; norm_num
    have hfun : (fun θ' ↦ lossGrad l x θ' 0) = f' x ∘ p₀ := funext fun θ' ↦ by rw [hgrad]; rfl
    rw [lossHess_apply, hfun, (hf'_deriv.comp_hasFDerivAt θStar p₀.hasFDerivAt).fderiv]; simp [p₀]
  have hΘ_eq : expectedHessian P (fun x ↦ lossHess l x θStar) = 1 := by
    simp [expectedHessian_def, hhess, ← Finset.sum_smul, hP.sum_eq_one]
  have hΘ : (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef := by
    rw [hΘ_eq]; exact Matrix.PosDef.one
  have htrace : 0 < (lossEPRNormMatrix P l θStar).trace := by
    have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by
      rw [← Matrix.mul_one (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹]
      exact Matrix.nonsing_inv_mul (1 : Matrix (Fin 1) (Fin 1) ℝ) (by simp)
    simp only [lossEPRNormMatrix_def, hΘ_eq, Matrix.trace, Matrix.diag_apply, eprNormMatrix_apply]
    rw [Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one, h1inv]
    simp only [one_mulVec, hgrad, f', dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, P, a,
      θStar, Pi.zero_apply]
    norm_num
  have hg_id : ∀ t : ℝ, g t * Real.sqrt (1 + (g t) ^ 2) = t := fun t ↦ by
    set u : ℝ := (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2
    have hdisc : 1 ≤ Real.sqrt (1 + 4 * t ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_sq : u ^ 2 = u + t ^ 2 := by
      have hsq : Real.sqrt (1 + 4 * t ^ 2) ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
      dsimp [u]; linear_combination hsq / 4
    have h1g : 1 + (g t) ^ 2 = u := by
      dsimp [g]; rw [div_pow, Real.sq_sqrt hu_pos.le]; field_simp [hu_pos.ne']; linarith [hu_sq]
    dsimp [g]; rw [h1g, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hu_pos).ne']
  have hg_abs : ∀ t : ℝ, |g t| ≤ |t| := fun t ↦ by
    have hdisc : 1 ≤ Real.sqrt (1 + 4 * t ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
    have hden : 1 ≤ Real.sqrt ((1 + Real.sqrt (1 + 4 * t ^ 2)) / 2) :=
      Real.one_le_sqrt.mpr (by linarith)
    dsimp [g]
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt ((1 + Real.sqrt (1 + 4 * t ^ 2)) / 2))]
    exact div_le_self (abs_nonneg t) hden
  have hg_cont : Continuous g := continuous_id.div
    ((continuous_const.add
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sqrt).div_const 2).sqrt
    fun t ↦ (Real.sqrt_pos.mpr (by
      have := Real.one_le_sqrt.mpr (by linarith [sq_nonneg t] : 1 ≤ 1 + 4 * t ^ 2); linarith)).ne'
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)
  have hS_ref : S (refInfoVec P) = 1 := by
    simpa [S, dotProduct, refInfoVec_apply, sq] using sum_sq_refInfoVec hP
  have hS_ev : ∀ᶠ φ in 𝓝 (refInfoVec P), (1 / 2 : ℝ) < S φ :=
    hS_cont.continuousAt.eventually (by rw [hS_ref]; exact Ioi_mem_nhds (by norm_num))
  have hm_tendsto : Tendsto m (𝓝 (refInfoVec P)) (𝓝 0) := by
    have hnum_cont : Continuous (fun φ : Fin 2 → ℝ ↦ ∑ x : Fin 2, Real.sqrt (P x) * φ x * a x) :=
      continuous_finsetSum _ fun x _ ↦
        (continuous_const.mul (continuous_apply x)).mul continuous_const
    have hnum_ref : (∑ x : Fin 2, Real.sqrt (P x) * refInfoVec P x * a x) = 0 := by
      simp only [P, a, refInfoVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have hdiv := (hnum_cont.continuousAt.tendsto).div hS_cont.continuousAt.tendsto
      (by rw [hS_ref]; norm_num)
    rw [hnum_ref, hS_ref, zero_div] at hdiv
    refine hdiv.congr' (hS_ev.mono fun φ hφ ↦ ?_)
    dsimp only [m, Pi.div_apply]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hφ.le).elim)]
  have hcont : Tendsto θHat (𝓝 (refInfoVec P)) (𝓝 θStar) := by
    rw [tendsto_pi_nhds]; intro d; obtain rfl : d = 0 := Subsingleton.elim d 0
    have hg0 : g 0 = 0 := by simp [g]
    have hg_at : Tendsto g (𝓝 0) (𝓝 0) := by
      have h := hg_cont.continuousAt (x := 0); rwa [ContinuousAt, hg0] at h
    exact hg_at.comp hm_tendsto
  have hfoc : ∀ᶠ φ in 𝓝 (refInfoVec P),
      ∑ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ) = 0 :=
    hS_ev.mono fun φ hφ ↦ by
      ext d; obtain rfl : d = 0 := Subsingleton.elim d 0
      have hS_ne : S φ ≠ 0 := by linarith
      have hm_eq : m φ = (∑ y : Fin 2, Real.sqrt (P y) * φ y * a y) / S φ := by
        dsimp only [m]; exact ite_eq_left_iff.mpr fun h ↦ (h hφ.le).elim
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hgrad, f']
      set t : ℝ := θHat φ 0
      have ht_pos : 0 < 1 + t ^ 2 := by positivity
      have hr_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr ht_pos
      have hdiv_eq : t / Real.sqrt (1 + t ^ 2) = m φ / (1 + t ^ 2) := by
        have hid : t * Real.sqrt (1 + t ^ 2) = m φ := hg_id (m φ)
        calc
          t / Real.sqrt (1 + t ^ 2)
            = (t * Real.sqrt (1 + t ^ 2)) / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by
              field_simp [hr_pos.ne']
          _ = m φ / (1 + t ^ 2) := by rw [hid, Real.mul_self_sqrt ht_pos.le]
      have hterm : ∀ x : Fin 2,
          Real.sqrt (P x) * φ x * (t / Real.sqrt (1 + t ^ 2) - a x / (1 + t ^ 2)) =
            (Real.sqrt (P x) * φ x * m φ - Real.sqrt (P x) * φ x * a x) / (1 + t ^ 2) :=
        fun x ↦ by rw [hdiv_eq]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib]
      have hsm : (∑ x : Fin 2, Real.sqrt (P x) * φ x * m φ) = S φ * m φ :=
        (Finset.sum_mul _ _ _).symm
      rw [hsm, hm_eq, mul_div_cancel₀ _ hS_ne, sub_self, zero_div]
  have hmeas : Measurable θHat := Measurable.of_eval fun _ ↦ by
    have hnum_m : Measurable (fun φ : Fin 2 → ℝ ↦ ∑ x : Fin 2, Real.sqrt (P x) * φ x * a x) :=
      Finset.measurable_sum _ fun x _ ↦
        (measurable_const.mul (measurable_pi_apply x)).mul measurable_const
    exact hg_cont.measurable.comp (Measurable.ite (measurableSet_le measurable_const
      hS_cont.measurable) (hnum_m.div hS_cont.measurable) measurable_const)
  have hlin : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, ‖θHat φ - θStar‖ ≤ C * (1 + ‖φ - refInfoVec P‖) := by
    refine ⟨2, by norm_num, fun φ ↦ ?_⟩
    have hnorm_eq : ‖θHat φ - θStar‖ = |g (m φ)| := le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun _ ↦ by simp [θHat, θStar])
      (by simp [θHat, θStar])
    rw [hnorm_eq]; refine (hg_abs (m φ)).trans ?_
    by_cases hS : (1 / 2 : ℝ) ≤ S φ
    · have hm_eq : m φ = (∑ x : Fin 2, Real.sqrt (P x) * φ x * a x) / S φ := by
        dsimp only [m]; exact ite_eq_left_iff.mpr fun h ↦ (h hS).elim
      have hnum_le :
          |∑ x : Fin 2, Real.sqrt (P x) * φ x * a x| ≤ (1 / 2 : ℝ) * ∑ x : Fin 2, |φ x| := by
        calc
          |∑ x : Fin 2, Real.sqrt (P x) * φ x * a x|
            ≤ ∑ x : Fin 2, |Real.sqrt (P x) * φ x * a x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Fin 2, (1 / 2 : ℝ) * |φ x| := Finset.sum_le_sum fun x _ ↦ by
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              have hsq : Real.sqrt (P x) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num [P]
              have ha : |a x| ≤ 1 / 2 := by fin_cases x <;> norm_num [a]
              have hprod := mul_le_mul hsq ha (abs_nonneg _) zero_le_one
              calc
                Real.sqrt (P x) * |φ x| * |a x| = (Real.sqrt (P x) * |a x|) * |φ x| := by ring
                _ ≤ (1 * (1 / 2 : ℝ)) * |φ x| :=
                    mul_le_mul_of_nonneg_right hprod (abs_nonneg (φ x))
                _ = (1 / 2 : ℝ) * |φ x| := by ring
          _ = (1 / 2 : ℝ) * ∑ x : Fin 2, |φ x| := (Finset.mul_sum _ _ _).symm
      have hm_le : |m φ| ≤ ∑ x : Fin 2, |φ x| := by
        rw [hm_eq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < S φ),
          div_le_iff₀ (by linarith : (0 : ℝ) < S φ)]
        nlinarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦ abs_nonneg (φ x)]
      have hcoord : ∀ x : Fin 2, |φ x| ≤ ‖φ - refInfoVec P‖ + 1 := fun x ↦ by
        have h1 : |φ x - refInfoVec P x| ≤ ‖φ - refInfoVec P‖ :=
          norm_le_pi_norm (φ - refInfoVec P) x
        have h2 : refInfoVec P x ≤ 1 := by rw [refInfoVec_apply, Real.sqrt_le_one]; norm_num [P]
        have h3 : 0 ≤ refInfoVec P x := by rw [refInfoVec_apply]; exact Real.sqrt_nonneg _
        have htri := abs_add_le (φ x - refInfoVec P x) (refInfoVec P x)
        rw [sub_add_cancel, abs_of_nonneg h3] at htri; linarith
      rw [Fin.sum_univ_two] at hm_le; linarith [hcoord 0, hcoord 1]
    · have hm0 : m φ = 0 := by dsimp only [m]; exact ite_eq_right_iff.mpr fun h ↦ (hS h).elim
      rw [hm0, abs_zero]; positivity
  exact ⟨P, l, θStar, θHat, K, hP, hl_smooth, hlip, hmin, hΘ, htrace, hmeas, hcont, hfoc,
    hlin, proposition1_excessPopRisk_isLittleO hP l θStar hl_smooth hmin hΘ θHat hcont hfoc,
    proposition1_gaussian_epr_tendsto_of_lipschitz hP l θStar hl_smooth K hlip hmin hΘ θHat
      hmeas hcont hfoc hlin⟩

end Witnesses

end Papers.arxiv_2205_06515
