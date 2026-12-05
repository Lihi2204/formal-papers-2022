module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.TrajectoryMeasure

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic High-Probability Refutation of Literal Contraction Rates (`AsyncDrop`)

This module formalizes in Lean with standard Lean axioms asymptotic high-probability
counterexamples to the literal contraction-rate inequalities claimed in Theorem 4.1 / D.1
(`\label{theorm_1}`, `AsyncDrop.tex`, lines 422 and 1068) and Appendix D.5 (lines 1507 and 1515)
of arXiv:2210.16105 (v1).

Because the full-network scaling factor $\xi$ is omitted from the contraction term
$(1 - \theta \eta \lambda_0 / 4)^t$, for every additive Big-O constant $C_{\mathrm{err}} \ge 0$,
width threshold $M_0 \in \mathbb{N}$, step-size cap $\eta_0 > 0$, and failure probability
$\delta \in (0, 1)$, there exist valid parameters $(m, S, \xi, \eta)$ on a canonical normalized
unit dataset satisfying Assumptions 4.1 and 4.2 ($\lambda_0 = 1/2$, $E = 0$, $\kappa = 1$) and a
measurable initialization event $G$ of probability at least $1 - \delta$ on which both the
one-step and two-step ($t = 1$) expected squared errors strictly exceed the literal claimed upper
bounds.

## Main declarations

* `Papers.arxiv_2210_16105.literalTheorem1Err` and
  `Papers.arxiv_2210_16105.literalTheorem1Err_def`: exact seven-term additive error expression
  inside $O(\cdot)$ in Theorem 4.1 / D.1.
* `Papers.arxiv_2210_16105.erratum_literal_onestep_contraction_highProb`: asymptotic
  high-probability refutation of the literal one-step contraction inequality.
* `Papers.arxiv_2210_16105.erratum_literal_theorem4_1_highProb`: asymptotic high-probability
  refutation of the literal two-step ($t = 1$) convergence bound.
-/

public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Literal Additive Error Expression -/

/-- Exact seven-term additive error expression appearing inside the big-O remainder of the
convergence bound. -/
@[expose] def literalTheorem1Err (n m d S E : ℕ) (ξ η lam0 κ : ℝ) : ℝ :=
  let θ := activeProb ξ S
  (θ * η * lam0 ^ 3 * ξ ^ 2 * κ ^ 2 * (E : ℝ) ^ 2) / (n : ℝ) ^ 2 +
  (ξ ^ 2 * (1 - ξ) ^ 2 * θ * η * (n : ℝ) ^ 3 * κ ^ 2 * (d : ℝ)) / ((m : ℝ) * lam0) +
  (η ^ 2 * θ ^ 2 * (n : ℝ) * κ ^ 2 * lam0 * ξ ^ 4 * (E : ℝ) ^ 2) / (m : ℝ) ^ 4 +
  (ξ ^ 2 * (1 - ξ) ^ 2 * θ ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * κ ^ 2 * (d : ℝ)) /
    ((m : ℝ) ^ 3 * lam0) +
  (ξ ^ 2 * (1 - ξ) ^ 2 * θ ^ 2 * η ^ 2 * κ ^ 2 * lam0 * (E : ℝ) ^ 2) / (m : ℝ) ^ 3 +
  (ξ ^ 2 * (1 - ξ) ^ 2 * θ ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * κ ^ 2 * (d : ℝ)) /
    ((m : ℝ) ^ 2 * lam0) +
  ((n : ℝ) * κ ^ 2 * (θ - ξ ^ 2)) / (S : ℝ)

theorem literalTheorem1Err_def (n m d S E : ℕ) (ξ η lam0 κ : ℝ) :
    literalTheorem1Err n m d S E ξ η lam0 κ =
      let θ := activeProb ξ S
      (θ * η * lam0 ^ 3 * ξ ^ 2 * κ ^ 2 * (E : ℝ) ^ 2) / (n : ℝ) ^ 2 +
      (ξ ^ 2 * (1 - ξ) ^ 2 * θ * η * (n : ℝ) ^ 3 * κ ^ 2 * (d : ℝ)) / ((m : ℝ) * lam0) +
      (η ^ 2 * θ ^ 2 * (n : ℝ) * κ ^ 2 * lam0 * ξ ^ 4 * (E : ℝ) ^ 2) / (m : ℝ) ^ 4 +
      (ξ ^ 2 * (1 - ξ) ^ 2 * θ ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * κ ^ 2 * (d : ℝ)) /
        ((m : ℝ) ^ 3 * lam0) +
      (ξ ^ 2 * (1 - ξ) ^ 2 * θ ^ 2 * η ^ 2 * κ ^ 2 * lam0 * (E : ℝ) ^ 2) / (m : ℝ) ^ 3 +
      (ξ ^ 2 * (1 - ξ) ^ 2 * θ ^ 2 * η ^ 2 * (n : ℝ) ^ 2 * κ ^ 2 * (d : ℝ)) /
        ((m : ℝ) ^ 2 * lam0) +
      ((n : ℝ) * κ ^ 2 * (θ - ξ ^ 2)) / (S : ℝ) := rfl

private lemma literalTheorem1Err_unit_le {m S : ℕ} {ξ η : ℝ}
    (hm : 0 < m) (hS : 0 < S) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    literalTheorem1Err 1 m 1 S 0 ξ η (1 / 2) 1 ≤ 6 / (m : ℝ) + 1 / (S : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hθ0 : 0 ≤ activeProb ξ S := activeProb_nonneg hξ0 hξ1 S
  have hθ1 : activeProb ξ S ≤ 1 := activeProb_le_one hξ1 S
  have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith
  have h1ξ2 : (1 - ξ) ^ 2 ≤ 1 := by nlinarith
  have h1 : ξ ^ 2 * (1 - ξ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ, sq_nonneg (1 - ξ)]
  have h2 : activeProb ξ S * η ≤ 1 := by nlinarith
  have hprod1 : ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S * η ≤ 1 := by
    have : (ξ ^ 2 * (1 - ξ) ^ 2) * (activeProb ξ S * η) ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg ξ) (sq_nonneg (1 - ξ)), mul_nonneg hθ0 hη0]
    linarith
  have hprod2 : ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S ^ 2 * η ^ 2 ≤ 1 := by
    have h2sq : (activeProb ξ S * η) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hθ0 hη0]
    have : (ξ ^ 2 * (1 - ξ) ^ 2) * (activeProb ξ S * η) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg ξ) (sq_nonneg (1 - ξ)), sq_nonneg (activeProb ξ S * η)]
    linarith
  have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
  have ht2 :
      ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S * η * 1 ^ 3 * 1 ^ 2 * 1 / ((m : ℝ) * (1 / 2)) ≤
        2 / (m : ℝ) := by
    rw [show ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S * η * 1 ^ 3 * 1 ^ 2 * 1 /
        ((m : ℝ) * (1 / 2)) =
        2 * (ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S * η) / (m : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have ht4 :
      ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S ^ 2 * η ^ 2 * 1 ^ 2 * 1 ^ 2 * 1 /
        ((m : ℝ) ^ 3 * (1 / 2)) ≤ 2 / (m : ℝ) := by
    rw [show ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S ^ 2 * η ^ 2 * 1 ^ 2 * 1 ^ 2 * 1 /
        ((m : ℝ) ^ 3 * (1 / 2)) =
        2 * (ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S ^ 2 * η ^ 2) / (m : ℝ) ^ 3 by ring]
    exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) hm_pos hm3)
  have ht6 :
      ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S ^ 2 * η ^ 2 * 1 ^ 2 * 1 ^ 2 * 1 /
        ((m : ℝ) ^ 2 * (1 / 2)) ≤ 2 / (m : ℝ) := by
    rw [show ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S ^ 2 * η ^ 2 * 1 ^ 2 * 1 ^ 2 * 1 /
        ((m : ℝ) ^ 2 * (1 / 2)) =
        2 * (ξ ^ 2 * (1 - ξ) ^ 2 * activeProb ξ S ^ 2 * η ^ 2) / (m : ℝ) ^ 2 by ring]
    exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) hm_pos hm2)
  have ht7 : 1 * 1 ^ 2 * (activeProb ξ S - ξ ^ 2) / (S : ℝ) ≤ 1 / (S : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hS_pos.le
  have h6 : 2 / (m : ℝ) + 2 / (m : ℝ) + 2 / (m : ℝ) = 6 / (m : ℝ) := by ring
  rw [literalTheorem1Err_def]
  simp only [Nat.cast_one, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div,
    zero_add, add_zero]
  linarith

/-! ### Part 2: Canonical Unit Dataset and Infinite-Width NTK -/

private def unitPatchX : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)

private def unitTargetY : EuclideanSpace ℝ (Fin 1) :=
  toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))

private lemma norm_unitPatchX (i j : Fin 1) : ‖unitPatchX i j‖ = 1 := by
  simp [unitPatchX, EuclideanSpace.single, PiLp.norm_single]

private lemma patchedTrainingDataAssump_unit :
    PatchedTrainingDataAssump 2 unitPatchX unitTargetY where
  C_nonneg := by norm_num
  patch_norm_le_one i j := (norm_unitPatchX i j).le
  label_bound i := by fin_cases i; simp [unitTargetY]
  samples_injective i i' _ := Subsingleton.elim i i'

private lemma patchedTrainingDataAssump_unit_zero :
    PatchedTrainingDataAssump 0 unitPatchX 0 where
  C_nonneg := le_rfl
  patch_norm_le_one i j := (norm_unitPatchX i j).le
  label_bound i := by simp
  samples_injective i i' _ := Subsingleton.elim i i'

private lemma half_le_eigenvalues₀_infNtkMatrix_unit :
    (1 / 2 : ℝ) ≤ (infNtkMatrix_isHermitian unitPatchX).eigenvalues₀ ⟨0, by decide⟩ := by
  have hX1 : ‖unitPatchX 0 0‖ = 1 := norm_unitPatchX 0 0
  have hinf_val : infNtkMatrix unitPatchX 0 0 = 1 / 2 := by
    rw [infNtkMatrix_apply, Fin.sum_univ_one]
    have hnn : ⟪unitPatchX 0 0, unitPatchX 0 0⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hX1, one_pow]
    have hae : (fun w ↦ actInd (unitPatchX 0 0) w * actInd (unitPatchX 0 0) w) =
        fun w ↦ actInd (unitPatchX 0 0) w := by
      funext w; exact actInd_mul_self (unitPatchX 0 0) w
    have hlaw : HasLaw (fun w : EuclideanSpace ℝ (Fin 1) ↦ ⟪unitPatchX 0 0, w⟫)
        (gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
      have h1 := hasLaw_inner_filterInitMeasure 1 (unitPatchX 0 0)
      rw [filterInitMeasure_def, show (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) • w) = id from
        funext (one_smul ℝ), Measure.map_id] at h1
      have hvar : (⟨(1 : ℝ) ^ 2 * ‖unitPatchX 0 0‖ ^ 2,
          mul_nonneg (sq_nonneg (1 : ℝ)) (sq_nonneg ‖unitPatchX 0 0‖)⟩ : ℝ≥0) = 1 :=
        Subtype.ext (by simp [hX1])
      rwa [hvar] at h1
    have hact_int : ∫ w : EuclideanSpace ℝ (Fin 1), actInd (unitPatchX 0 0) w
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = 1 / 2 := by
      let ind : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else 0
      have hm : Measurable ind :=
        Measurable.ite measurableSet_Ici measurable_const measurable_const
      rw [show (fun w : EuclideanSpace ℝ (Fin 1) ↦ actInd (unitPatchX 0 0) w) =
          ind ∘ fun w ↦ ⟪unitPatchX 0 0, w⟫ from rfl,
        hlaw.integral_comp hm.aestronglyMeasurable]
      set ν : Measure ℝ := gaussianReal 0 1
      have : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
      have hint1 : Integrable ind ν :=
        Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
          dsimp [ind]; split_ifs <;> norm_num)
      have hneg : ν.map (fun t : ℝ ↦ -t) = ν := by
        simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      have hint_neg : Integrable (fun t ↦ ind (-t)) ν :=
        (integrable_map_measure hm.aestronglyMeasurable measurable_neg.aemeasurable).mp
          (by rwa [hneg])
      have hsym : ∫ t, ind (-t) ∂ν = ∫ t, ind t ∂ν := by
        rw [← integral_map measurable_neg.aemeasurable hm.aestronglyMeasurable, hneg]
      have hnull0 : ∀ᵐ t ∂ν, t ≠ 0 := by
        rw [ae_iff]; convert measure_singleton (0 : ℝ) (μ := ν) using 2; ext t; simp
      have hae_sum : (fun t : ℝ ↦ ind t + ind (-t)) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hnull0] with t ht
        dsimp [ind]
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · simp [not_le.mpr hlt, (neg_pos.mpr hlt).le]
        · exact absurd rfl ht
        · simp [hgt.le, not_le.mpr (neg_lt_zero.mpr hgt)]
      have htwo : 2 * ∫ t, ind t ∂ν = 1 := by
        calc 2 * ∫ t, ind t ∂ν = (∫ t, ind t ∂ν) + ∫ t, ind (-t) ∂ν := by rw [hsym]; ring
          _ = ∫ t, (ind t + ind (-t)) ∂ν := (integral_add hint1 hint_neg).symm
          _ = 1 := by rw [integral_congr_ae hae_sum]; simp [ν]
      linarith only [htwo]
    rw [hnn, one_mul, hae, hact_int]
    norm_num
  let hH := infNtkMatrix_isHermitian unitPatchX
  let v := hH.eigenvectorBasis 0
  have hv_sq : (v 0) ^ 2 = 1 := by
    have h := congrArg (fun r ↦ r ^ 2) (hH.eigenvectorBasis.orthonormal.1 0)
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [v, Real.norm_eq_abs, sq_abs] using h
  have hv_ne : v 0 ≠ 0 := by
    intro h0; rw [h0] at hv_sq; norm_num at hv_sq
  have heig := congrFun (hH.mulVec_eigenvectorBasis 0) 0
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, hinf_val] at heig
  have hval : hH.eigenvalues 0 = 1 / 2 := (mul_right_cancel₀ hv_ne heig).symm
  have hidx : (⟨0, by decide⟩ : Fin (Fintype.card (Fin 1))) =
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))).symm 0 := by
    apply Fin.ext
    have hlt := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))).symm 0).isLt
    simp only [Fintype.card_fin] at hlt
    simp only
    omega
  change (1 / 2 : ℝ) ≤ hH.eigenvalues₀ ⟨0, by decide⟩
  rw [hidx]
  exact le_of_eq hval.symm

private lemma inner_sq_unitPatchX (w : EuclideanSpace ℝ (Fin 1)) :
    ⟪unitPatchX 0 0, w⟫ ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [unitPatchX, EuclideanSpace.single, PiLp.inner_apply, PiLp.single_apply,
    Real.norm_eq_abs, sq_abs]

/-! ### Part 3: Finite-Support Mask Integrability and Moment Inequalities -/

private lemma integrable_of_ae_mem_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ]
    {T : Finset α} (hT : ∀ᵐ x ∂μ, x ∈ (T : Set α)) (f : α → ℝ) : Integrable f μ := by
  classical
  let g : α → ℝ := fun x ↦ ∑ q ∈ T, Set.indicator {q} (fun _ ↦ f q) x
  have hg : Integrable g μ :=
    integrable_finsetSum T fun q _ ↦ (integrable_const (f q)).indicator (measurableSet_singleton q)
  refine hg.congr ?_
  filter_upwards [hT] with x hx
  have hx' : x ∈ T := Finset.mem_coe.mp hx
  simp only [g]
  rw [Finset.sum_eq_single x]
  · simp
  · intro q _ hqx; simp [Ne.symm hqx]
  · intro h; exact absurd hx' h

private lemma ae_mem_binaryMaskFinset (S m : ℕ) (ξ : I) :
    ∀ᵐ M ∂(stepMaskMeasure S m ξ),
      M ∈ ((Finset.univ.image fun B : Fin S → Fin m → Bool ↦
        fun s r ↦ if B s r then (1 : ℝ) else 0 : Finset (Fin S → Fin m → ℝ)) :
          Set (Fin S → Fin m → ℝ)) := by
  filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun s r ↦ decide (M s r = 1), ?_⟩
  funext s r
  rcases hM s r with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma integrable_stepMaskMeasure (S m : ℕ) (ξ : I)
    (f : (Fin S → Fin m → ℝ) → ℝ) :
    Integrable f (stepMaskMeasure S m ξ) :=
  integrable_of_ae_mem_finset (ae_mem_binaryMaskFinset S m ξ) f

private lemma integrable_stepMaskMeasure_prod (S m : ℕ) (ξ : I)
    (f : (Fin S → Fin m → ℝ) × (Fin S → Fin m → ℝ) → ℝ) :
    Integrable f ((stepMaskMeasure S m ξ).prod (stepMaskMeasure S m ξ)) := by
  let T : Finset (Fin S → Fin m → ℝ) :=
    Finset.univ.image fun B : Fin S → Fin m → Bool ↦ fun s r ↦ if B s r then (1 : ℝ) else 0
  have h1 : ∀ᵐ p ∂((stepMaskMeasure S m ξ).prod (stepMaskMeasure S m ξ)),
      p.1 ∈ (T : Set _) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mem_binaryMaskFinset S m ξ)
  have h2 : ∀ᵐ p ∂((stepMaskMeasure S m ξ).prod (stepMaskMeasure S m ξ)),
      p.2 ∈ (T : Set _) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_binaryMaskFinset S m ξ)
  have hprod : ∀ᵐ p ∂((stepMaskMeasure S m ξ).prod (stepMaskMeasure S m ξ)),
      p ∈ ((T ×ˢ T : Finset _) : Set _) := by
    filter_upwards [h1, h2] with p hp1 hp2
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_coe.mp hp1, Finset.mem_coe.mp hp2⟩)
  exact integrable_of_ae_mem_finset hprod f

private lemma integrable_maskSeqMeasure (T S m : ℕ) (ξ : I)
    (f : (Fin T → Fin S → Fin m → ℝ) → ℝ) :
    Integrable f (maskSeqMeasure T S m ξ) := by
  let Sfin : Finset (Fin T → Fin S → Fin m → ℝ) :=
    Finset.univ.image fun B : Fin T → Fin S → Fin m → Bool ↦
      fun t s r ↦ if B t s r then (1 : ℝ) else 0
  have hSfin : ∀ᵐ Ms ∂(maskSeqMeasure T S m ξ), Ms ∈ (Sfin : Set _) := by
    filter_upwards [ae_isBinaryMask_maskSeqMeasure T S m ξ] with Ms hMs
    simp only [Finset.mem_coe, Sfin, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun t s r ↦ decide (Ms t s r = 1), ?_⟩
    funext t s r
    rcases hMs t s r with h0 | h1
    · simp [h0]
    · simp [h1]
  exact integrable_of_ae_mem_finset hSfin f

private lemma map_pair_stepMaskMeasure (S m : ℕ) (ξ : I) :
    ((stepMaskMeasure S m ξ).prod (stepMaskMeasure S m ξ)).map
        (fun p : (Fin S → Fin m → ℝ) × (Fin S → Fin m → ℝ) ↦ ![p.1, p.2]) =
      maskSeqMeasure 2 S m ξ := by
  rw [maskSeqMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun p : (Fin S → Fin m → ℝ) × (Fin S → Fin m → ℝ) ↦ ![p.1, p.2]) :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin S → Fin m → ℝ) × (Fin S → Fin m → ℝ) ↦ ![p.1, p.2]) ⁻¹'
      Set.univ.pi s = s 0 ×ˢ s 1 := by
    ext ⟨M₀, M₁⟩
    simp [Set.mem_pi, Fin.forall_fin_two]
  rw [hpre, Measure.prod_prod, Fin.prod_univ_two]

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have hnn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ x, (f x - c) ^ 2 = ((f x) ^ 2 - (2 * c) * f x) + c ^ 2 := fun x ↦ by ring
  simp_rw [hexp] at hnn
  have hsub : Integrable (fun x ↦ (f x) ^ 2 - (2 * c) * f x) μ := hf2.sub (hf.const_mul (2 * c))
  rw [integral_add hsub (integrable_const (c ^ 2)), integral_sub hf2 (hf.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
  change 0 ≤ (∫ x, (f x) ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hnn
  linarith

private lemma integral_sqrt_le_sqrt_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hsqrt : Integrable (fun x ↦ Real.sqrt (g x)) μ) (hg : Integrable g μ) :
    ∫ x, Real.sqrt (g x) ∂μ ≤ Real.sqrt (∫ x, g x ∂μ) := by
  have hsq_eq : (fun x ↦ (Real.sqrt (g x)) ^ 2) = g := by
    funext x; exact Real.sq_sqrt (hg0 x)
  have hg' : Integrable (fun x ↦ (Real.sqrt (g x)) ^ 2) μ := by simpa [hsq_eq] using hg
  have hsq : (∫ x, Real.sqrt (g x) ∂μ) ^ 2 ≤ ∫ x, g x ∂μ := by
    have h := sq_integral_le_integral_sq hsqrt hg'
    rwa [hsq_eq] at h
  have hnn : 0 ≤ ∫ x, Real.sqrt (g x) ∂μ := integral_nonneg fun x ↦ Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

private lemma norm_sq_integral_lower_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (u₀ y : EuclideanSpace ℝ (Fin 1))
    (U : α → EuclideanSpace ℝ (Fin 1))
    (h1 : Integrable (fun a ↦ ‖U a - u₀‖) μ)
    (h2 : Integrable (fun a ↦ ‖U a - y‖) μ)
    (h3 : Integrable (fun a ↦ ‖U a - y‖ ^ 2) μ) :
    ‖u₀ - y‖ ^ 2 - 2 * ‖u₀ - y‖ * (∫ a, ‖U a - u₀‖ ∂μ) ≤ ∫ a, ‖U a - y‖ ^ 2 ∂μ := by
  have hrev : ‖u₀ - y‖ - ∫ a, ‖U a - u₀‖ ∂μ ≤ ∫ a, ‖U a - y‖ ∂μ := by
    have hpt : ∀ a, ‖u₀ - y‖ - ‖U a - u₀‖ ≤ ‖U a - y‖ := fun a ↦ by
      have htri : ‖u₀ - y‖ ≤ ‖U a - u₀‖ + ‖U a - y‖ := by
        calc ‖u₀ - y‖ = ‖(u₀ - U a) + (U a - y)‖ := by abel_nf
          _ ≤ ‖u₀ - U a‖ + ‖U a - y‖ := norm_add_le _ _
          _ = ‖U a - u₀‖ + ‖U a - y‖ := by rw [norm_sub_rev]
      linarith
    have hsub : Integrable (fun a ↦ ‖u₀ - y‖ - ‖U a - u₀‖) μ := (integrable_const _).sub h1
    have hint := integral_mono hsub h2 hpt
    rw [integral_sub (integrable_const _) h1, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hint
    exact hint
  have hsq : ‖u₀ - y‖ ^ 2 - 2 * ‖u₀ - y‖ * (∫ a, ‖U a - u₀‖ ∂μ) ≤ (∫ a, ‖U a - y‖ ∂μ) ^ 2 := by
    have hb : 0 ≤ ∫ a, ‖U a - y‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have hx : 0 ≤ ‖u₀ - y‖ := norm_nonneg _
    by_cases hxd : 0 ≤ ‖u₀ - y‖ - ∫ a, ‖U a - u₀‖ ∂μ
    · nlinarith [sq_nonneg (∫ a, ‖U a - u₀‖ ∂μ)]
    · nlinarith
  exact hsq.trans (sq_integral_le_integral_sq h2 h3)

/-! ### Part 4: High-Probability Initialization Event -/

private lemma integrable_norm_sq_predVec_unit {m : ℕ} (hm : 0 < m) (ξ : ℝ) :
    Integrable
      (fun ω : (Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ) ↦
        ‖predVec ξ ω.2 unitPatchX ω.1‖ ^ 2)
      ((weightInitMeasure m 1 1).prod (secondLayerInitMeasure m 1)) := by
  let μW := weightInitMeasure m 1 1
  let μa := secondLayerInitMeasure m 1
  let μ := μW.prod μa
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcont : Continuous
      (fun ω : (Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ) ↦
        ‖predVec ξ ω.2 unitPatchX ω.1‖ ^ 2) := by
    have hcoord : Continuous
        (fun ω : (Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ) ↦
          (ξ * ∑ r : Fin m, ω.2 r 0 * relu ⟪unitPatchX 0 0, ω.1 r⟫) ^ 2) := by
      have hrelu : Continuous relu := continuous_id.max continuous_const
      fun_prop
    refine hcoord.congr fun ω ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [predVec_apply, scaledCnnOutput_def, cnnOutput_def, Real.norm_eq_abs, mul_pow]
  have hinner_int : ∀ r : Fin m,
      Integrable (fun W₀ : Fin m → EuclideanSpace ℝ (Fin 1) ↦
        ⟪unitPatchX 0 0, W₀ r⟫ ^ 2) μW := fun r ↦ by
    have hsingle : Integrable (fun w₀ : EuclideanSpace ℝ (Fin 1) ↦
        ⟪unitPatchX 0 0, w₀⟫ ^ 2) (filterInitMeasure 1 1) :=
      (hasLaw_inner_filterInitMeasure 1 (unitPatchX 0 0)).integrable_comp
        (f := fun t : ℝ ↦ t ^ 2) (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
    exact integrable_eval_weightInitMeasure 1 r hsingle
  have hdom : Integrable (fun ω : (Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ) ↦
      ξ ^ 2 * ∑ r : Fin m, ⟪unitPatchX 0 0, ω.1 r⟫ ^ 2) μ :=
    ((integrable_finsetSum Finset.univ fun r _ ↦ hinner_int r).const_mul (ξ ^ 2)).comp_fst μa
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  have ha_ae : ∀ᵐ ω ∂μ, IsSecondLayerWeight ω.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_isSecondLayerWeight_secondLayerInitMeasure m 1)
  filter_upwards [ha_ae] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, predVec_apply,
    scaledCnnOutput_def, cnnOutput_def, Real.norm_eq_abs, sq_abs, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ξ)
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
    (f := fun r ↦ ω.2 r 0 * relu ⟪unitPatchX 0 0, ω.1 r⟫)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  calc (∑ r : Fin m, ω.2 r 0 * relu ⟪unitPatchX 0 0, ω.1 r⟫) ^ 2
      ≤ (m : ℝ) * ∑ r : Fin m, (ω.2 r 0 * relu ⟪unitPatchX 0 0, ω.1 r⟫) ^ 2 := hcs
    _ ≤ (m : ℝ) * ∑ r : Fin m, (1 / (m : ℝ)) * ⟪unitPatchX 0 0, ω.1 r⟫ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) hm_pos.le
        rw [mul_pow, hω.sq_eq r 0]
        simp only [Nat.cast_one, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_left (relu_sq_le_sq _) (by positivity)
    _ = ∑ r : Fin m, ⟪unitPatchX 0 0, ω.1 r⟫ ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc]; field_simp [hm_pos.ne']

private lemma exists_good_init_event {m : ℕ} {ξ δ : ℝ}
    (hm : 0 < m) (hξsq : ξ ^ 2 ≤ δ / 16) (hexp : Real.exp (-(m : ℝ) / 32) ≤ δ / 2) :
    ∃ G : Set ((Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ)),
      MeasurableSet G ∧
      1 - δ ≤ ((weightInitMeasure m 1 1).prod (secondLayerInitMeasure m 1)).real G ∧
      ∀ ω ∈ G,
        ‖predVec ξ ω.2 unitPatchX ω.1‖ ≤ 1 ∧
        ∑ r : Fin m, ‖ω.1 r‖ ^ 2 ≤ 2 * (m : ℝ) ∧
        IsSecondLayerWeight ω.2 := by
  let μW := weightInitMeasure m 1 1
  let μa := secondLayerInitMeasure m 1
  let μ := μW.prod μa
  let B₁ : Set ((Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ)) :=
    {ω | 1 < ‖predVec ξ ω.2 unitPatchX ω.1‖}
  let G₂W : Set (Fin m → EuclideanSpace ℝ (Fin 1)) :=
    {W₀ | weightsFrobNorm W₀ ≤ 1 * Real.sqrt (2 * m * 1) - Real.sqrt m * 0}
  let G₃a : Set (Fin m → Fin 1 → ℝ) := {a | IsSecondLayerWeight a}
  have hB₁_meas : MeasurableSet B₁ := by
    have hcont : Continuous
        (fun ω : (Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ) ↦
          ‖predVec ξ ω.2 unitPatchX ω.1‖) := by
      have hcoord : Continuous
          (fun ω : (Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ) ↦
            |ξ * ∑ r : Fin m, ω.2 r 0 * relu ⟪unitPatchX 0 0, ω.1 r⟫|) := by
        have hrelu : Continuous relu := continuous_id.max continuous_const
        fun_prop
      refine hcoord.congr fun ω ↦ ?_
      rw [EuclideanSpace.norm_eq]
      simp [predVec_apply, scaledCnnOutput_def, cnnOutput_def, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs]
    exact measurableSet_Ioi.preimage hcont.measurable
  have hG₂W_meas : MeasurableSet G₂W :=
    measurableSet_Iic.preimage (show Continuous fun W₀ : Fin m → EuclideanSpace ℝ (Fin 1) ↦
      Real.sqrt (∑ r : Fin m, ‖W₀ r‖ ^ 2) by fun_prop).measurable
  have hG₃a_meas : MeasurableSet G₃a := by
    have heq : G₃a = ⋂ r : Fin m, ⋂ j : Fin 1,
        ({a : Fin m → Fin 1 → ℝ | a r j = 1 / ((1 : ℝ) * Real.sqrt m)} ∪
          {a | a r j = -(1 / ((1 : ℝ) * Real.sqrt m))}) := by
      ext a; simp [G₃a, isSecondLayerWeight_iff]
    rw [heq]
    exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun j ↦
      ((measurableSet_singleton _).preimage
        ((measurable_pi_apply j).comp (measurable_pi_apply r))).union
      ((measurableSet_singleton _).preimage
        ((measurable_pi_apply j).comp (measurable_pi_apply r)))
  have hB₁_le : μ.real B₁ ≤ δ / 16 := by
    have hd4 := integral_mseLoss_init_le (n := 1) (m := m) (p := 1) (d := 1)
      ξ 1 0 unitPatchX 0 patchedTrainingDataAssump_unit_zero
    have hmse_eq : (fun ω : (Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ) ↦
        mseLoss ξ ω.2 unitPatchX 0 ω.1) =
        fun ω ↦ ‖predVec ξ ω.2 unitPatchX ω.1‖ ^ 2 := by
      funext ω; simp [mseLoss_def]
    rw [hmse_eq] at hd4
    have hint_le : ∫ ω, ‖predVec ξ ω.2 unitPatchX ω.1‖ ^ 2 ∂μ ≤ δ / 16 := by
      have h1 : (ξ ^ 2 * 1 ^ 2 / (2 * (1 : ℕ)) + 0 ^ 2) * (1 : ℕ) = ξ ^ 2 / 2 := by norm_num
      change ∫ ω, ‖predVec ξ ω.2 unitPatchX ω.1‖ ^ 2 ∂μ ≤ _ at hd4
      linarith [sq_nonneg ξ]
    have hsub : B₁ ⊆ {ω | (1 : ℝ) ≤ ‖predVec ξ ω.2 unitPatchX ω.1‖ ^ 2} := by
      intro ω hω; simp only [B₁, Set.mem_ofPred_eq] at hω ⊢; nlinarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun ω ↦ sq_nonneg ‖predVec ξ ω.2 unitPatchX ω.1‖)
      (integrable_norm_sq_predVec_unit hm ξ) (1 : ℝ)
    simp only [one_mul] at hmarkov
    exact (measureReal_mono hsub).trans (hmarkov.trans hint_le)
  have hG₂_compl : μ.real ((G₂W ×ˢ Set.univ)ᶜ) ≤ δ / 2 := by
    have hd2 := prob_weightsFrobNorm_le (m := m) (d := 1) (κ := 1) (R := 0)
      zero_le_one le_rfl (by positivity)
    simp only [Nat.cast_one, mul_one, one_mul, mul_zero, sub_zero] at hd2
    have hG₂W_eq : {W₀ | weightsFrobNorm W₀ ≤ Real.sqrt (2 * (m : ℝ))} = G₂W := by
      ext W₀; simp [G₂W]
    rw [hG₂W_eq] at hd2
    have hprod_eq : μ.real (G₂W ×ˢ Set.univ) = μW.real G₂W := by
      simp [μ, Measure.real, Measure.prod_prod]
    rw [probReal_compl_eq_one_sub (hG₂W_meas.prod MeasurableSet.univ), hprod_eq]
    rw [neg_div] at hexp
    change 1 - Real.exp (-((m : ℝ) / 32)) ≤ μW.real G₂W at hd2
    linarith
  have hG₃_compl : μ.real ((Set.univ ×ˢ G₃a)ᶜ) = 0 := by
    have ha_one : μa.real G₃a = 1 := by
      have h0 : μa G₃aᶜ = 0 := ae_iff.mp (ae_isSecondLayerWeight_secondLayerInitMeasure m 1)
      have h0r : μa.real G₃aᶜ = 0 := by simp [Measure.real, h0]
      rw [probReal_compl_eq_one_sub hG₃a_meas] at h0r
      linarith
    have hprod_eq : μ.real (Set.univ ×ˢ G₃a) = μa.real G₃a := by
      simp [μ, Measure.real, Measure.prod_prod]
    rw [probReal_compl_eq_one_sub (MeasurableSet.univ.prod hG₃a_meas), hprod_eq, ha_one, sub_self]
  let G := B₁ᶜ ∩ (G₂W ×ˢ Set.univ) ∩ (Set.univ ×ˢ G₃a)
  have hG_meas : MeasurableSet G :=
    (hB₁_meas.compl.inter (hG₂W_meas.prod MeasurableSet.univ)).inter
      (MeasurableSet.univ.prod hG₃a_meas)
  have hG_prob : 1 - δ ≤ μ.real G := by
    have hcompl : Gᶜ = B₁ ∪ (G₂W ×ˢ Set.univ)ᶜ ∪ (Set.univ ×ˢ G₃a)ᶜ := by
      simp only [G, Set.compl_inter, compl_compl]
    have hbad : μ.real Gᶜ ≤ δ := by
      rw [hcompl]
      calc μ.real (B₁ ∪ (G₂W ×ˢ Set.univ)ᶜ ∪ (Set.univ ×ˢ G₃a)ᶜ)
          ≤ μ.real (B₁ ∪ (G₂W ×ˢ Set.univ)ᶜ) + μ.real ((Set.univ ×ˢ G₃a)ᶜ) :=
            measureReal_union_le _ _
        _ ≤ (μ.real B₁ + μ.real ((G₂W ×ˢ Set.univ)ᶜ)) + μ.real ((Set.univ ×ˢ G₃a)ᶜ) :=
            add_le_add_left (measureReal_union_le _ _) _
        _ ≤ δ := by linarith [sq_nonneg ξ]
    rw [probReal_compl_eq_one_sub hG_meas] at hbad
    linarith
  refine ⟨G, hG_meas, hG_prob, fun ω hω ↦ ?_⟩
  rcases hω with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨?_, ?_, h3.2⟩
  · simp only [B₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at h1; exact h1
  · have hfrob : weightsFrobNorm ω.1 ≤ Real.sqrt (2 * (m : ℝ)) := by
      have hmem := h2.1
      simp only [G₂W, Set.mem_ofPred_eq, one_mul, mul_one, mul_zero, sub_zero] at hmem
      exact hmem
    have hsq := pow_le_pow_left₀ (weightsFrobNorm_nonneg ω.1) hfrob 2
    rw [weightsFrobNorm_sq, Real.sq_sqrt (by positivity)] at hsq
    exact hsq

/-! ### Part 5: Surrogate Variance, Displacement, and Frobenius Estimates -/

private lemma norm_predVec_sub_le_unit {m : ℕ} {ξ : ℝ}
    {a : Fin m → Fin 1 → ℝ} (W W' : Fin m → EuclideanSpace ℝ (Fin 1))
    (hξ0 : 0 ≤ ξ) (ha : IsSecondLayerWeight a) :
    ‖predVec ξ a unitPatchX W' - predVec ξ a unitPatchX W‖ ≤
      (ξ / Real.sqrt m) * ∑ r : Fin m, ‖W' r - W r‖ := by
  have hnorm : ‖predVec ξ a unitPatchX W' - predVec ξ a unitPatchX W‖ =
      |ξ * ∑ r : Fin m, a r 0 *
        (relu ⟪unitPatchX 0 0, W' r⟫ - relu ⟪unitPatchX 0 0, W r⟫)| := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      predVec_apply, scaledCnnOutput_def, cnnOutput_def, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs, abs_abs]
    congr 1
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hnorm, abs_mul, abs_of_nonneg hξ0]
  calc ξ * |∑ r : Fin m, a r 0 *
          (relu ⟪unitPatchX 0 0, W' r⟫ - relu ⟪unitPatchX 0 0, W r⟫)|
      ≤ ξ * ∑ r : Fin m, |a r 0 *
          (relu ⟪unitPatchX 0 0, W' r⟫ - relu ⟪unitPatchX 0 0, W r⟫)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hξ0
    _ ≤ ξ * ∑ r : Fin m, (1 / Real.sqrt m) * ‖W' r - W r‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) hξ0
        rw [abs_mul]
        have ha_r : |a r 0| = 1 / Real.sqrt m := by
          simpa [Nat.cast_one, one_mul] using ha.abs_eq r 0
        have hrelu : |relu ⟪unitPatchX 0 0, W' r⟫ - relu ⟪unitPatchX 0 0, W r⟫| ≤
            ‖W' r - W r‖ := by
          calc |relu ⟪unitPatchX 0 0, W' r⟫ - relu ⟪unitPatchX 0 0, W r⟫|
              ≤ ‖unitPatchX 0 0‖ * ‖W' r - W r‖ := abs_relu_inner_sub_le _ _ _
            _ = ‖W' r - W r‖ := by rw [norm_unitPatchX, one_mul]
        rw [ha_r]
        exact mul_le_mul_of_nonneg_left hrelu (by positivity)
    _ = (ξ / Real.sqrt m) * ∑ r : Fin m, ‖W' r - W r‖ := by
        rw [← Finset.mul_sum]; ring

private lemma sum_integral_surrogate_var_unit_le {m S : ℕ}
    {a : Fin m → Fin 1 → ℝ} (W : Fin m → EuclideanSpace ℝ (Fin 1))
    (ξ : I) (hm : 0 < m) (ha : IsSecondLayerWeight a) :
    ∑ r : Fin m,
      ∫ M, filterActiveInd M r *
          ‖tildePredVec M a unitPatchX W r - predVec (ξ : ℝ) a unitPatchX W‖ ^ 2
        ∂(stepMaskMeasure S m ξ) ≤
      (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ∑ r : Fin m, ‖W r‖ ^ 2 := by
  let μ := stepMaskMeasure S m ξ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let c : Fin m → ℝ := fun r' ↦ a r' 0 * relu ⟪unitPatchX 0 0, W r'⟫
  have hc_sq : ∀ r' : Fin m, (c r') ^ 2 ≤ (1 / (m : ℝ)) * ‖W r'‖ ^ 2 := fun r' ↦ by
    dsimp [c]
    rw [mul_pow, ha.sq_eq r' 0]
    simp only [Nat.cast_one, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left ((relu_sq_le_sq _).trans_eq (inner_sq_unitPatchX (W r')))
      (by positivity)
  have hstep : ∀ r : Fin m,
      ∫ M, filterActiveInd M r *
          ‖tildePredVec M a unitPatchX W r - predVec (ξ : ℝ) a unitPatchX W‖ ^ 2 ∂μ ≤
        (surrogateMixVarBound (ξ : ℝ) S / (m : ℝ)) * (∑ r' : Fin m, ‖W r'‖ ^ 2) +
          ((1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S / (m : ℝ)) * ‖W r‖ ^ 2 := fun r ↦ by
    have hae_sq : (fun M : Fin S → Fin m → ℝ ↦
          filterActiveInd M r *
            ‖tildePredVec M a unitPatchX W r - predVec (ξ : ℝ) a unitPatchX W‖ ^ 2) =ᵐ[μ]
        fun M ↦ ∑ r' : Fin m, ∑ r'' : Fin m,
          (centeredMix (ξ : ℝ) r r' M * centeredMix (ξ : ℝ) r r'' M) * (c r' * c r'') := by
      filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        tildePredVec_apply, Real.norm_eq_abs, sq_abs]
      have hfac : filterActiveInd M r *
          (tildePred M a unitPatchX W r 0 - predVec (ξ : ℝ) a unitPatchX W 0) ^ 2 =
          (filterActiveInd M r *
            (tildePred M a unitPatchX W r 0 - predVec (ξ : ℝ) a unitPatchX W 0)) ^ 2 := by
        rcases filterActiveInd_eq_zero_or_one hM r with h0' | h1'
        · simp [h0']
        · simp [h1']
      have hlin : filterActiveInd M r *
          (tildePred M a unitPatchX W r 0 - predVec (ξ : ℝ) a unitPatchX W 0) =
          ∑ r' : Fin m, centeredMix (ξ : ℝ) r r' M * c r' := by
        have hsub : tildePred M a unitPatchX W r 0 - predVec (ξ : ℝ) a unitPatchX W 0 =
            ∑ r' : Fin m, (mixingCoeff M r r' - (ξ : ℝ)) * c r' := by
          rw [tildePred_eq_sum_mixingCoeff, predVec_apply, scaledCnnOutput_eq_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, c]
          ring
        rw [hsub, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r' _ ↦ by rw [centeredMix_def]; ring
      rw [hfac, hlin, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r'' _ ↦ by ring
    rw [integral_congr_ae hae_sq, integral_finsetSum Finset.univ fun r' _ ↦
      integrable_stepMaskMeasure S m ξ _]
    have hdiag : ∀ r' : Fin m,
        ∫ M, ∑ r'' : Fin m,
            (centeredMix (ξ : ℝ) r r' M * centeredMix (ξ : ℝ) r r'' M) * (c r' * c r'') ∂μ =
          (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * (c r') ^ 2 := fun r' ↦ by
      rw [integral_finsetSum Finset.univ fun r'' _ ↦ integrable_stepMaskMeasure S m ξ _]
      have hterm : ∀ r'' : Fin m,
          ∫ M, (centeredMix (ξ : ℝ) r r' M * centeredMix (ξ : ℝ) r r'' M) *
              (c r' * c r'') ∂μ =
            if r'' = r' then (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * (c r') ^ 2 else 0 := by
        intro r''
        rw [integral_mul_const]
        split_ifs with h
        · subst h; simp only [← sq]
        · rw [integral_centeredMix_mul_of_ne S m ξ r (Ne.symm h), zero_mul]
      rw [Finset.sum_congr rfl fun r'' _ ↦ hterm r'']
      rw [Finset.sum_ite_eq' Finset.univ r'
        (fun _ ↦ (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * (c r') ^ 2)]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl fun r' _ ↦ hdiag r']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      integral_sq_centeredMix_self S m ξ r]
    have hdiag_le : ((1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S) * (c r) ^ 2 ≤
        ((1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S / (m : ℝ)) * ‖W r‖ ^ 2 := by
      have hnn : 0 ≤ (1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S :=
        mul_nonneg (sq_nonneg _) (activeProb_nonneg ξ.2.1 ξ.2.2 S)
      exact (mul_le_mul_of_nonneg_left (hc_sq r) hnn).trans_eq (by ring)
    have hoff_le : ∑ r' ∈ Finset.univ.erase r,
          (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * (c r') ^ 2 ≤
        (surrogateMixVarBound (ξ : ℝ) S / (m : ℝ)) * ∑ r' : Fin m, ‖W r'‖ ^ 2 := by
      calc ∑ r' ∈ Finset.univ.erase r,
            (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * (c r') ^ 2
          ≤ ∑ r' ∈ Finset.univ.erase r,
              surrogateMixVarBound (ξ : ℝ) S * ((1 / (m : ℝ)) * ‖W r'‖ ^ 2) := by
            refine Finset.sum_le_sum fun r' hr' ↦ ?_
            have h1 := integral_sq_centeredMix_of_ne_le S m ξ (Finset.ne_of_mem_erase hr').symm
            have h2 := hc_sq r'
            have hnn1 : 0 ≤ surrogateMixVarBound (ξ : ℝ) S :=
              surrogateMixVarBound_nonneg ξ.2.1 ξ.2.2 S
            exact mul_le_mul h1 h2 (sq_nonneg _) hnn1
        _ ≤ ∑ r' : Fin m, surrogateMixVarBound (ξ : ℝ) S * ((1 / (m : ℝ)) * ‖W r'‖ ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ ?_
            exact mul_nonneg (surrogateMixVarBound_nonneg ξ.2.1 ξ.2.2 S) (by positivity)
        _ = (surrogateMixVarBound (ξ : ℝ) S / (m : ℝ)) * ∑ r' : Fin m, ‖W r'‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r' _ ↦ by ring
    linarith
  have hvar : surrogateMixVarBound (ξ : ℝ) S ≤ 2 / ((S : ℝ) + 1) :=
    (surrogateMixVarBound_le_div (ξ : ℝ) S).trans
      (div_le_div_of_nonneg_right (by linarith [ξ.2.1]) (by positivity))
  have hdiag_c : (1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S / (m : ℝ) ≤ 1 / (m : ℝ) := by
    have h1 : (1 - (ξ : ℝ)) ^ 2 ≤ 1 := by nlinarith [ξ.2.1, ξ.2.2]
    have h2 : activeProb (ξ : ℝ) S ≤ 1 := activeProb_le_one ξ.2.2 S
    have h3 : (1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S ≤ 1 := by
      nlinarith [activeProb_nonneg ξ.2.1 ξ.2.2 S, sq_nonneg (1 - (ξ : ℝ))]
    exact div_le_div_of_nonneg_right h3 hm_pos.le
  calc ∑ r : Fin m,
        ∫ M, filterActiveInd M r *
          ‖tildePredVec M a unitPatchX W r - predVec (ξ : ℝ) a unitPatchX W‖ ^ 2 ∂μ
      ≤ ∑ r : Fin m,
          ((surrogateMixVarBound (ξ : ℝ) S / (m : ℝ)) * (∑ r' : Fin m, ‖W r'‖ ^ 2) +
            ((1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S / (m : ℝ)) * ‖W r‖ ^ 2) :=
        Finset.sum_le_sum fun r _ ↦ hstep r
    _ = (surrogateMixVarBound (ξ : ℝ) S +
          (1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S / (m : ℝ)) * ∑ r : Fin m, ‖W r‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hm_pos.ne']
    _ ≤ (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ∑ r : Fin m, ‖W r‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (add_le_add hvar hdiag_c)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma integral_onestep_disp_le {m S : ℕ}
    (y : EuclideanSpace ℝ (Fin 1)) {a : Fin m → Fin 1 → ℝ}
    (W : Fin m → EuclideanSpace ℝ (Fin 1)) (ξ : I) {η : ℝ}
    (hm : 0 < m) (hη0 : 0 ≤ η) (ha : IsSecondLayerWeight a) :
    ∫ M, ‖predVec (ξ : ℝ) a unitPatchX (asyncDropStep η M a unitPatchX y W W) -
        predVec (ξ : ℝ) a unitPatchX W‖ ∂(stepMaskMeasure S m ξ) ≤
      (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖predVec (ξ : ℝ) a unitPatchX W - y‖ +
      (ξ : ℝ) * η *
        Real.sqrt ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ((∑ r : Fin m, ‖W r‖ ^ 2) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  have hx' : ∀ (i j : Fin 1), ‖unitPatchX i j‖ ≤ 1 := fun i j ↦ (norm_unitPatchX i j).le
  have hpt : ∀ M : Fin S → Fin m → ℝ,
      ‖predVec (ξ : ℝ) a unitPatchX (asyncDropStep η M a unitPatchX y W W) -
          predVec (ξ : ℝ) a unitPatchX W‖ ≤
        ((ξ : ℝ) * η / Real.sqrt m) *
          ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W r‖ := fun M ↦ by
    have h1 := norm_predVec_sub_le_unit W (asyncDropStep η M a unitPatchX y W W) hξ0 ha
    have h2 : ∑ r : Fin m, ‖asyncDropStep η M a unitPatchX y W W r - W r‖ =
        η * ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W r‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [asyncDropStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη0]
    rw [h2] at h1
    linarith [show ((ξ : ℝ) / Real.sqrt m) *
        (η * ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W r‖) =
      ((ξ : ℝ) * η / Real.sqrt m) * ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W r‖ by ring]
  let V : Fin m → ℝ := fun r ↦
    ∫ M, filterActiveInd M r *
      ‖tildePredVec M a unitPatchX W r - predVec (ξ : ℝ) a unitPatchX W‖ ^ 2
      ∂(stepMaskMeasure S m ξ)
  have hV_nn : ∀ r : Fin m, 0 ≤ V r := fun r ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    exact mul_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r) (sq_nonneg _)
  have hθ0 : 0 ≤ activeProb (ξ : ℝ) S := activeProb_nonneg hξ0 ξ.2.2 S
  have hθ1 : activeProb (ξ : ℝ) S ≤ 1 := activeProb_le_one ξ.2.2 S
  have hsum_sqrt : (∑ r : Fin m, Real.sqrt (activeProb (ξ : ℝ) S * V r)) / (m : ℝ) ≤
      Real.sqrt ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ((∑ r : Fin m, ‖W r‖ ^ 2) / (m : ℝ))) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun r ↦ Real.sqrt (activeProb (ξ : ℝ) S * V r))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq_eq : ∑ r : Fin m, (Real.sqrt (activeProb (ξ : ℝ) S * V r)) ^ 2 =
        activeProb (ξ : ℝ) S * ∑ r : Fin m, V r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt (mul_nonneg hθ0 (hV_nn r))
    rw [hsq_eq] at hcs
    have hsumV := sum_integral_surrogate_var_unit_le (S := S) W ξ hm ha
    have hdiv_sq : ((∑ r : Fin m, Real.sqrt (activeProb (ξ : ℝ) S * V r)) / (m : ℝ)) ^ 2 ≤
        (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ((∑ r : Fin m, ‖W r‖ ^ 2) / (m : ℝ)) := by
      rw [div_pow]
      calc (∑ r : Fin m, Real.sqrt (activeProb (ξ : ℝ) S * V r)) ^ 2 / (m : ℝ) ^ 2
          ≤ ((m : ℝ) * (activeProb (ξ : ℝ) S * ∑ r : Fin m, V r)) / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hcs (sq_nonneg _)
        _ = activeProb (ξ : ℝ) S * ((∑ r : Fin m, V r) / (m : ℝ)) := by field_simp [hm_pos.ne']
        _ ≤ 1 * ((∑ r : Fin m, V r) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hθ1
              (div_nonneg (Finset.sum_nonneg fun r _ ↦ hV_nn r) hm_pos.le)
        _ = (∑ r : Fin m, V r) / (m : ℝ) := one_mul _
        _ ≤ ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ∑ r : Fin m, ‖W r‖ ^ 2) / (m : ℝ) :=
            div_le_div_of_nonneg_right hsumV hm_pos.le
        _ = (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ((∑ r : Fin m, ‖W r‖ ^ 2) / (m : ℝ)) := by ring
    have hnn : 0 ≤ (∑ r : Fin m, Real.sqrt (activeProb (ξ : ℝ) S * V r)) / (m : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hm_pos.le
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hdiv_sq
  have hsqrt_mul : ((ξ : ℝ) * η / Real.sqrt m) * Real.sqrt ((1 : ℝ) / (m : ℝ)) =
      (ξ : ℝ) * η / (m : ℝ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have hne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    calc ((ξ : ℝ) * η / Real.sqrt m) * (1 / Real.sqrt m)
        = (ξ : ℝ) * η / (Real.sqrt m * Real.sqrt m) := by field_simp [hne]
      _ = (ξ : ℝ) * η / (m : ℝ) := by rw [hsq]
  calc ∫ M, ‖predVec (ξ : ℝ) a unitPatchX (asyncDropStep η M a unitPatchX y W W) -
          predVec (ξ : ℝ) a unitPatchX W‖ ∂(stepMaskMeasure S m ξ)
      ≤ ∫ M, ((ξ : ℝ) * η / Real.sqrt m) *
          ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W r‖ ∂(stepMaskMeasure S m ξ) :=
        integral_mono (integrable_stepMaskMeasure S m ξ _)
          (integrable_stepMaskMeasure S m ξ _) hpt
    _ = ((ξ : ℝ) * η / Real.sqrt m) *
          ∑ r : Fin m, ∫ M, ‖aggSurrogateGrad M a unitPatchX y W r‖ ∂(stepMaskMeasure S m ξ) := by
        rw [integral_const_mul,
          integral_finsetSum Finset.univ fun r _ ↦ integrable_stepMaskMeasure S m ξ _]
    _ ≤ ((ξ : ℝ) * η / Real.sqrt m) *
          ∑ r : Fin m, (Real.sqrt ((1 : ℝ) / (m : ℝ)) *
            (Real.sqrt (activeProb (ξ : ℝ) S * V r) +
              activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a unitPatchX W - y‖)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
        simpa only [Nat.cast_one] using
          integral_norm_aggSurrogateGrad_le_of_var (S := S) ξ ha hx' y W r (V := V r) le_rfl
    _ = (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖predVec (ξ : ℝ) a unitPatchX W - y‖ +
          (ξ : ℝ) * η * ((∑ r : Fin m, Real.sqrt (activeProb (ξ : ℝ) S * V r)) / (m : ℝ)) := by
        rw [← Finset.mul_sum, ← mul_assoc, hsqrt_mul, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
        ring
    _ ≤ (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖predVec (ξ : ℝ) a unitPatchX W - y‖ +
          (ξ : ℝ) * η *
            Real.sqrt ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) *
              ((∑ r : Fin m, ‖W r‖ ^ 2) / (m : ℝ))) := by
        linarith [mul_le_mul_of_nonneg_left hsum_sqrt (mul_nonneg hξ0 hη0)]

private lemma integral_onestep_disp_good_le {m S : ℕ}
    (y : EuclideanSpace ℝ (Fin 1)) {a : Fin m → Fin 1 → ℝ}
    (W₀ : Fin m → EuclideanSpace ℝ (Fin 1)) (ξ : I) {η : ℝ}
    (hm : 0 < m) (hη0 : 0 ≤ η) (ha : IsSecondLayerWeight a)
    (hW₀ : ∑ r : Fin m, ‖W₀ r‖ ^ 2 ≤ 2 * (m : ℝ)) :
    ∫ M, ‖predVec (ξ : ℝ) a unitPatchX (asyncDropStep η M a unitPatchX y W₀ W₀) -
        predVec (ξ : ℝ) a unitPatchX W₀‖ ∂(stepMaskMeasure S m ξ) ≤
      (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ +
      2 * (ξ : ℝ) * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) := by
  have h1 := integral_onestep_disp_le (S := S) y W₀ ξ hm hη0 ha
  have hW0_div : (∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ) ≤ 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr hW₀
  have hsqrt2 : Real.sqrt ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) *
      ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ))) ≤
      2 * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) := by
    calc Real.sqrt ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ)))
        ≤ Real.sqrt ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * 4) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * Real.sqrt 4 :=
          Real.sqrt_mul (by positivity) 4
      _ = 2 * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  linarith [mul_le_mul_of_nonneg_left hsqrt2 (mul_nonneg ξ.2.1 hη0)]

private lemma integral_onestep_frob_le {m S : ℕ}
    (y : EuclideanSpace ℝ (Fin 1)) {a : Fin m → Fin 1 → ℝ}
    (W₀ : Fin m → EuclideanSpace ℝ (Fin 1)) (ξ : I) {η : ℝ}
    (hm : 0 < m) (hS : 0 < S) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : IsSecondLayerWeight a)
    (hW₀ : ∑ r : Fin m, ‖W₀ r‖ ^ 2 ≤ 2 * (m : ℝ))
    (hu₀ : ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ ≤ 3) :
    ∫ M, (∑ r : Fin m, ‖asyncDropStep η M a unitPatchX y W₀ W₀ r‖ ^ 2) / (m : ℝ)
      ∂(stepMaskMeasure S m ξ) ≤ 64 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hx' : ∀ (i j : Fin 1), ‖unitPatchX i j‖ ≤ 1 := fun i j ↦ (norm_unitPatchX i j).le
  have hpt : ∀ M : Fin S → Fin m → ℝ,
      (∑ r : Fin m, ‖asyncDropStep η M a unitPatchX y W₀ W₀ r‖ ^ 2) / (m : ℝ) ≤
        2 * ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ)) +
        (2 * η ^ 2 / (m : ℝ)) *
          ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W₀ r‖ ^ 2 := fun M ↦ by
    have hsum : ∑ r : Fin m, ‖asyncDropStep η M a unitPatchX y W₀ W₀ r‖ ^ 2 ≤
        2 * ∑ r : Fin m, ‖W₀ r‖ ^ 2 +
        2 * η ^ 2 * ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W₀ r‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [asyncDropStep_def]
      have htri : ‖W₀ r - η • aggSurrogateGrad M a unitPatchX y W₀ r‖ ≤
          ‖W₀ r‖ + η * ‖aggSurrogateGrad M a unitPatchX y W₀ r‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hη0])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖W₀ r‖ - η * ‖aggSurrogateGrad M a unitPatchX y W₀ r‖)]
    calc (∑ r : Fin m, ‖asyncDropStep η M a unitPatchX y W₀ W₀ r‖ ^ 2) / (m : ℝ)
        ≤ (2 * ∑ r : Fin m, ‖W₀ r‖ ^ 2 +
            2 * η ^ 2 * ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W₀ r‖ ^ 2) / (m : ℝ) :=
          div_le_div_of_nonneg_right hsum hm_pos.le
      _ = 2 * ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ)) +
            (2 * η ^ 2 / (m : ℝ)) *
              ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W₀ r‖ ^ 2 := by ring
  have hsum_grad :
      ∑ r : Fin m, ∫ M, ‖aggSurrogateGrad M a unitPatchX y W₀ r‖ ^ 2 ∂(stepMaskMeasure S m ξ) ≤
        (2 / (m : ℝ)) * ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ∑ r : Fin m, ‖W₀ r‖ ^ 2) +
        2 * activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ ^ 2 := by
    have h1 : ∑ r : Fin m,
          ∫ M, ‖aggSurrogateGrad M a unitPatchX y W₀ r‖ ^ 2 ∂(stepMaskMeasure S m ξ) ≤
        ∑ r : Fin m,
          ((2 / (m : ℝ)) *
            (∫ M, filterActiveInd M r *
                ‖tildePredVec M a unitPatchX W₀ r - predVec (ξ : ℝ) a unitPatchX W₀‖ ^ 2
              ∂(stepMaskMeasure S m ξ)) +
          (2 * activeProb (ξ : ℝ) S / (m : ℝ)) *
            ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ ^ 2) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hg := integral_norm_sq_aggSurrogateGrad_le_of_var (S := S) ξ ha hx' y W₀ r
        (V := ∫ M, filterActiveInd M r *
          ‖tildePredVec M a unitPatchX W₀ r - predVec (ξ : ℝ) a unitPatchX W₀‖ ^ 2
          ∂(stepMaskMeasure S m ξ)) le_rfl
      simp only [Nat.cast_one] at hg
      exact hg.trans_eq (by ring)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (m : ℝ) * ((2 * activeProb (ξ : ℝ) S / (m : ℝ)) *
        ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ ^ 2) =
        2 * activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ ^ 2 := by
      field_simp [hm_pos.ne']
    rw [h2] at h1
    linarith [mul_le_mul_of_nonneg_left
      (sum_integral_surrogate_var_unit_le (S := S) W₀ ξ hm ha)
      (show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity)]
  have hW₀_div : (∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr hW₀
  have h1m : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hm_ge1
  have hε_le : 2 / ((S : ℝ) + 1) + 1 / (m : ℝ) ≤ 2 := by
    have h1 : 2 / ((S : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hη2 : η ^ 2 ≤ 1 := by nlinarith
  have hθ1 : activeProb (ξ : ℝ) S ≤ 1 := activeProb_le_one ξ.2.2 S
  have hu2 : ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ ^ 2 ≤ 9 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hu₀ 2; linarith
  calc ∫ M, (∑ r : Fin m, ‖asyncDropStep η M a unitPatchX y W₀ W₀ r‖ ^ 2) / (m : ℝ)
        ∂(stepMaskMeasure S m ξ)
      ≤ ∫ M, (2 * ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ)) +
          (2 * η ^ 2 / (m : ℝ)) * ∑ r : Fin m, ‖aggSurrogateGrad M a unitPatchX y W₀ r‖ ^ 2)
        ∂(stepMaskMeasure S m ξ) :=
        integral_mono (integrable_stepMaskMeasure S m ξ _)
          (integrable_stepMaskMeasure S m ξ _) hpt
    _ = 2 * ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ)) +
        (2 * η ^ 2 / (m : ℝ)) *
          ∑ r : Fin m,
            ∫ M, ‖aggSurrogateGrad M a unitPatchX y W₀ r‖ ^ 2 ∂(stepMaskMeasure S m ξ) := by
        rw [integral_add (integrable_const _) (integrable_stepMaskMeasure S m ξ _), integral_const,
          probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun r _ ↦ integrable_stepMaskMeasure S m ξ _]
    _ ≤ 2 * ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ)) +
        (2 * η ^ 2 / (m : ℝ)) *
          ((2 / (m : ℝ)) * ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ∑ r : Fin m, ‖W₀ r‖ ^ 2) +
            2 * activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hsum_grad
          (show (0 : ℝ) ≤ 2 * η ^ 2 / (m : ℝ) by positivity)]
    _ = 2 * ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ)) +
        4 * (η ^ 2 * (1 / (m : ℝ))) *
          ((2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ))) +
        4 * (η ^ 2 * (1 / (m : ℝ))) *
          (activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ ^ 2) := by ring
    _ ≤ 64 := by
        have hWnn : 0 ≤ (∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hm_pos.le
        have hεnn : 0 ≤ 2 / ((S : ℝ) + 1) + 1 / (m : ℝ) := by positivity
        have hθnn : 0 ≤ activeProb (ξ : ℝ) S := activeProb_nonneg ξ.2.1 ξ.2.2 S
        have ha1 : η ^ 2 * (1 / (m : ℝ)) ≤ 1 := by
          nlinarith [sq_nonneg η, show (0 : ℝ) ≤ 1 / m by positivity]
        have ha2 : (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) * ((∑ r : Fin m, ‖W₀ r‖ ^ 2) / (m : ℝ)) ≤
            4 := by nlinarith
        have ha3 : activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖ ^ 2 ≤ 9 := by
          nlinarith [sq_nonneg ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖]
        nlinarith [mul_nonneg hεnn hWnn,
          mul_nonneg hθnn (sq_nonneg ‖predVec (ξ : ℝ) a unitPatchX W₀ - y‖)]

/-! ### Part 6: Parameter Selection and Main Asymptotic Refutation Theorems -/

private lemma choose_counterexample_params
    (C_err : ℝ) (hC : 0 ≤ C_err) (M₀ : ℕ) (η₀ : ℝ) (hη₀ : 0 < η₀)
    (δ : ℝ) (hδ0 : 0 < δ) :
    ∃ (m S : ℕ) (ξ : I) (η : ℝ),
      M₀ ≤ m ∧ 0 < m ∧ 0 < S ∧ 0 < (ξ : ℝ) ∧ (ξ : ℝ) ≤ 1 / 64 ∧ (ξ : ℝ) ^ 2 ≤ δ / 16 ∧
      0 < η ∧ η ≤ η₀ ∧ η ≤ (1 / 2 : ℝ) / 16 ∧
      1 / 2 ≤ activeProb (ξ : ℝ) S ∧
      Real.exp (-(m : ℝ) / 32) ≤ δ / 2 ∧
      Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) < 1 / 256 ∧
      C_err * literalTheorem1Err 1 m 1 S 0 (ξ : ℝ) η (1 / 2) 1 < η / 128 := by
  let ξ_val : ℝ := min (1 / 64 : ℝ) (Real.sqrt δ / 4)
  have hξ_pos : 0 < ξ_val := lt_min (by norm_num) (by positivity)
  have hξ_le : ξ_val ≤ 1 / 64 := min_le_left _ _
  have hξ_sq : ξ_val ^ 2 ≤ δ / 16 := by
    have h2 : ξ_val ^ 2 ≤ (Real.sqrt δ / 4) ^ 2 :=
      pow_le_pow_left₀ hξ_pos.le (min_le_right _ _) 2
    rw [div_pow, Real.sq_sqrt hδ0.le] at h2
    linarith
  let ξ : I := ⟨ξ_val, ⟨hξ_pos.le, by linarith⟩⟩
  let η : ℝ := min η₀ (1 / 32 : ℝ)
  have hη_pos : 0 < η := lt_min hη₀ (by norm_num)
  have hη_le0 : η ≤ η₀ := min_le_left _ _
  have hη_le32 : η ≤ (1 / 2 : ℝ) / 16 := (min_le_right _ _).trans_eq (by norm_num)
  obtain ⟨S₀, hS₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (show 1 - ξ_val < 1 by linarith)
  let S : ℕ := max (max S₀ 262144) (Nat.ceil (256 * C_err / η) + 1)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (by norm_num) ((le_max_right S₀ 262144).trans (le_max_left _ _))
  have hS_ge_big : (262144 : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast (le_max_right S₀ 262144).trans (le_max_left _ _)
  have hθ_ge : 1 / 2 ≤ activeProb (ξ : ℝ) S := by
    rw [activeProb_def]
    have hpow : (1 - ξ_val) ^ S ≤ (1 - ξ_val) ^ S₀ :=
      pow_le_pow_of_le_one (by linarith) (by linarith)
        ((le_max_left S₀ 262144).trans (le_max_left _ _))
    change 1 / 2 ≤ 1 - (1 - ξ_val) ^ S
    linarith
  let m : ℕ := max (max (max M₀ 262144) (Nat.ceil (32 * Real.log (2 / δ))))
    (Nat.ceil (1536 * C_err / η) + 1)
  have hm_ge_M₀ : M₀ ≤ m :=
    ((le_max_left M₀ 262144).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hm_ge_big : (262144 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast ((le_max_right M₀ 262144).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hm_pos : 0 < m :=
    lt_of_lt_of_le (by norm_num)
      (((le_max_right M₀ 262144).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hexp : Real.exp (-(m : ℝ) / 32) ≤ δ / 2 := by
    have hlog : 32 * Real.log (2 / δ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _))
    have hneg : -(m : ℝ) / 32 ≤ Real.log (δ / 2) := by
      have hinv : Real.log (δ / 2) = -Real.log (2 / δ) := by rw [← Real.log_inv, inv_div]
      linarith
    exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (by positivity))
  have hsqrt_eps : Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) < 1 / 256 := by
    have h1 : 2 / ((S : ℝ) + 1) ≤ 2 / 262144 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : 1 / (m : ℝ) ≤ 1 / 262144 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_ge_big
    have hsum : 2 / ((S : ℝ) + 1) + 1 / (m : ℝ) < (1 / 256 : ℝ) ^ 2 := by
      linarith [show (2 : ℝ) / 262144 + 1 / 262144 < (1 / 256 : ℝ) ^ 2 by norm_num]
    exact (Real.sqrt_lt_sqrt (by positivity) hsum).trans_eq (Real.sqrt_sq (by norm_num))
  have herr_lt : C_err * literalTheorem1Err 1 m 1 S 0 (ξ : ℝ) η (1 / 2) 1 < η / 128 := by
    have herr_le := literalTheorem1Err_unit_le hm_pos hS_pos ξ.2.1 ξ.2.2 hη_pos.le (by linarith)
    have hS_gt : 256 * C_err / η < (S : ℝ) := by
      have h2 : (Nat.ceil (256 * C_err / η) : ℝ) + 1 ≤ (S : ℝ) := by
        exact_mod_cast (le_max_right _ _ : Nat.ceil (256 * C_err / η) + 1 ≤ S)
      linarith [Nat.le_ceil (256 * C_err / η)]
    have hm_gt : 1536 * C_err / η < (m : ℝ) := by
      have h2 : (Nat.ceil (1536 * C_err / η) : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (le_max_right _ _ : Nat.ceil (1536 * C_err / η) + 1 ≤ m)
      linarith [Nat.le_ceil (1536 * C_err / η)]
    have hS_term : C_err * (1 / (S : ℝ)) < η / 256 := by
      rw [show C_err * (1 / (S : ℝ)) = C_err / (S : ℝ) by ring,
        div_lt_div_iff₀ (Nat.cast_pos.mpr hS_pos) (by norm_num)]
      linarith [(div_lt_iff₀ hη_pos).mp hS_gt]
    have hm_term : C_err * (6 / (m : ℝ)) < η / 256 := by
      rw [show C_err * (6 / (m : ℝ)) = 6 * C_err / (m : ℝ) by ring,
        div_lt_div_iff₀ (Nat.cast_pos.mpr hm_pos) (by norm_num)]
      linarith [(div_lt_iff₀ hη_pos).mp hm_gt]
    calc C_err * literalTheorem1Err 1 m 1 S 0 (ξ : ℝ) η (1 / 2) 1
        ≤ C_err * (6 / (m : ℝ) + 1 / (S : ℝ)) := mul_le_mul_of_nonneg_left herr_le hC
      _ = C_err * (6 / (m : ℝ)) + C_err * (1 / (S : ℝ)) := by ring
      _ < η / 128 := by linarith
  exact ⟨m, S, ξ, η, hm_ge_M₀, hm_pos, hS_pos, hξ_pos, hξ_le, hξ_sq, hη_pos, hη_le0, hη_le32,
    hθ_ge, hexp, hsqrt_eps, herr_lt⟩

/-- Asymptotic high-probability refutation of the literal one-step contraction inequality: for
every additive error constant $C_{\mathrm{err}} \ge 0$, width lower bound $M_0$, step-size cap
$\eta_0 > 0$, and failure probability $\delta \in (0, 1)$, there exist valid parameters
$(m, S, \xi, \eta)$ on the canonical normalized unit dataset ($\lambda_0 = 1/2$, $E = 0$,
$\kappa = 1$) and a nonempty measurable initialization event $G$ of probability at least
$1 - \delta$ on which the expected one-step MSE strictly exceeds the literal contraction rate
$1 - \theta \eta \lambda_0 / 4$ plus $C_{\mathrm{err}}$ times `literalTheorem1Err`. -/
theorem erratum_literal_onestep_contraction_highProb
    (C_err : ℝ) (hC : 0 ≤ C_err) (M₀ : ℕ) (η₀ : ℝ) (hη₀ : 0 < η₀)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let X : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
    ∃ (m S : ℕ) (ξ : I) (η : ℝ)
        (G : Set ((Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ))),
      M₀ ≤ m ∧ 0 < m ∧ 0 < S ∧ 0 < (ξ : ℝ) ∧ (ξ : ℝ) < 1 ∧
      0 < η ∧ η ≤ η₀ ∧ η ≤ (1 / 2 : ℝ) / 16 ∧
      PatchedTrainingDataAssump 2 X y ∧
      (1 / 2 : ℝ) ≤ (infNtkMatrix_isHermitian X).eigenvalues₀ ⟨0, by decide⟩ ∧
      MeasurableSet G ∧ G.Nonempty ∧
      1 - δ ≤ ((weightInitMeasure m 1 1).prod (secondLayerInitMeasure m 1)).real G ∧
      ∀ ω ∈ G,
        (1 - activeProb (ξ : ℝ) S * η * (1 / 2) / 4) * mseLoss (ξ : ℝ) ω.2 X y ω.1 +
          C_err * literalTheorem1Err 1 m 1 S 0 (ξ : ℝ) η (1 / 2) 1 <
        ∫ M, mseLoss (ξ : ℝ) ω.2 X y (asyncDropStep η M ω.2 X y ω.1 ω.1)
          ∂(stepMaskMeasure S m ξ) := by
  dsimp only
  obtain ⟨m, S, ξ, η, hm_ge_M₀, hm_pos, hS_pos, hξ_pos, hξ_le, hξ_sq, hη_pos, hη_le0, hη_le32,
    hθ_ge, hexp, hsqrt_eps, herr_lt⟩ := choose_counterexample_params C_err hC M₀ η₀ hη₀ δ hδ0
  obtain ⟨G, hG_meas, hG_prob, hG_prop⟩ := exists_good_init_event hm_pos hξ_sq hexp
  have hG_ne : G.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hG_prob
    linarith
  refine ⟨m, S, ξ, η, G, hm_ge_M₀, hm_pos, hS_pos, hξ_pos, by linarith,
    hη_pos, hη_le0, hη_le32, patchedTrainingDataAssump_unit,
    half_le_eigenvalues₀_infNtkMatrix_unit, hG_meas, hG_ne, hG_prob, fun ω hω ↦ ?_⟩
  rcases hG_prop ω hω with ⟨hu0_le, hW0_le, ha⟩
  change (1 - activeProb (ξ : ℝ) S * η * (1 / 2) / 4) *
      mseLoss (ξ : ℝ) ω.2 unitPatchX unitTargetY ω.1 +
      C_err * literalTheorem1Err 1 m 1 S 0 (ξ : ℝ) η (1 / 2) 1 <
    ∫ M, mseLoss (ξ : ℝ) ω.2 unitPatchX unitTargetY
      (asyncDropStep η M ω.2 unitPatchX unitTargetY ω.1 ω.1) ∂(stepMaskMeasure S m ξ)
  simp only [mseLoss_def]
  let u₀ := predVec (ξ : ℝ) ω.2 unitPatchX ω.1
  let W₁ : (Fin S → Fin m → ℝ) → Fin m → EuclideanSpace ℝ (Fin 1) :=
    fun M ↦ asyncDropStep η M ω.2 unitPatchX unitTargetY ω.1 ω.1
  have hy_norm : ‖unitTargetY‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [unitTargetY]
  have hx_ge1 : 1 ≤ ‖u₀ - unitTargetY‖ := by
    have htri : ‖unitTargetY‖ ≤ ‖u₀‖ + ‖u₀ - unitTargetY‖ := by
      calc ‖unitTargetY‖ = ‖u₀ + (unitTargetY - u₀)‖ := by abel_nf
        _ ≤ ‖u₀‖ + ‖unitTargetY - u₀‖ := norm_add_le _ _
        _ = ‖u₀‖ + ‖u₀ - unitTargetY‖ := by rw [norm_sub_rev]
    linarith only [hy_norm, hu0_le, htri]
  have hx_le3 : ‖u₀ - unitTargetY‖ ≤ 3 := by
    linarith only [hy_norm, hu0_le, norm_sub_le u₀ unitTargetY]
  have hdisp := integral_onestep_disp_good_le (S := S) unitTargetY ω.1 ξ hm_pos hη_pos.le ha hW0_le
  have hlb := norm_sq_integral_lower_bound (μ := stepMaskMeasure S m ξ) u₀ unitTargetY
    (fun M ↦ predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M))
    (integrable_stepMaskMeasure S m ξ _) (integrable_stepMaskMeasure S m ξ _)
    (integrable_stepMaskMeasure S m ξ _)
  have hgap : η / 64 ≤
      (1 / 8 - 2 * (ξ : ℝ)) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 := by
    have h1 : (3 / 32 : ℝ) ≤ 1 / 8 - 2 * (ξ : ℝ) := by linarith only [hξ_le]
    have h2 : (1 : ℝ) ≤ ‖u₀ - unitTargetY‖ ^ 2 := by nlinarith only [hx_ge1]
    have h3 : (1 / 2 : ℝ) * η ≤ activeProb (ξ : ℝ) S * η :=
      mul_le_mul_of_nonneg_right hθ_ge hη_pos.le
    have h4 : (3 / 32 : ℝ) * ((1 / 2 : ℝ) * η) ≤
        (1 / 8 - 2 * (ξ : ℝ)) * (activeProb (ξ : ℝ) S * η) :=
      mul_le_mul h1 h3 (by positivity) (by linarith only [h1])
    have h5 : (3 / 32 : ℝ) * ((1 / 2 : ℝ) * η) * 1 ≤
        (1 / 8 - 2 * (ξ : ℝ)) * (activeProb (ξ : ℝ) S * η) * ‖u₀ - unitTargetY‖ ^ 2 :=
      mul_le_mul h4 h2 zero_le_one (by positivity)
    have heq : (1 / 8 - 2 * (ξ : ℝ)) * (activeProb (ξ : ℝ) S * η) * ‖u₀ - unitTargetY‖ ^ 2 =
        (1 / 8 - 2 * (ξ : ℝ)) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 := by ring
    linarith only [h5, heq, hη_pos]
  have hnoise :
      12 * (ξ : ℝ) * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) < η / 128 := by
    calc 12 * (ξ : ℝ) * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ))
        ≤ 1 * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hξ_le]) hη_pos.le)
            (Real.sqrt_nonneg _)
      _ = η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) := by ring
      _ < η * (1 / 256) := mul_lt_mul_of_pos_left hsqrt_eps hη_pos
      _ < η / 128 := by linarith only [hη_pos]
  have hdisp_mul :
      2 * ‖u₀ - unitTargetY‖ *
          (∫ M, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M) - u₀‖ ∂(stepMaskMeasure S m ξ)) ≤
        2 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 +
        12 * (ξ : ℝ) * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hdisp
      (show (0 : ℝ) ≤ 2 * ‖u₀ - unitTargetY‖ by positivity)
    have h2 : 2 * ‖u₀ - unitTargetY‖ *
        (2 * (ξ : ℝ) * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ))) ≤
        12 * (ξ : ℝ) * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) := by
      have hnn : 0 ≤ (ξ : ℝ) * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ)) :=
        mul_nonneg (mul_nonneg ξ.2.1 hη_pos.le) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right
        (show 4 * ‖u₀ - unitTargetY‖ ≤ 12 by linarith only [hx_le3]) hnn
      linarith only [this]
    have hdist : 2 * ‖u₀ - unitTargetY‖ *
        ((ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ +
          2 * (ξ : ℝ) * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ))) =
        2 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 +
        2 * ‖u₀ - unitTargetY‖ *
          (2 * (ξ : ℝ) * η * Real.sqrt (2 / ((S : ℝ) + 1) + 1 / (m : ℝ))) := by ring
    linarith only [h1, h2, hdist]
  have hrew : (1 - activeProb (ξ : ℝ) S * η * (1 / 2) / 4) * ‖u₀ - unitTargetY‖ ^ 2 =
      ‖u₀ - unitTargetY‖ ^ 2 -
      (1 / 8 - 2 * (ξ : ℝ)) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 -
      2 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 := by ring
  linarith only [hlb, hdisp_mul, hgap, hnoise, herr_lt, hrew]

/-- Asymptotic high-probability refutation of the literal two-step ($t = 1$) convergence bound:
for every additive error constant $C_{\mathrm{err}} \ge 0$, width lower bound $M_0$, step-size cap
$\eta_0 > 0$, and failure probability $\delta \in (0, 1)$, there exist valid parameters
$(m, S, \xi, \eta)$ on the canonical normalized unit dataset ($\lambda_0 = 1/2$, $E = 0$,
$\kappa = 1$) and a nonempty measurable initialization event $G$ of probability at least
$1 - \delta$ on which the expected MSE after two zero-delay `AsyncDrop` steps strictly exceeds
$(1 - \theta \eta \lambda_0 / 4)^1 \mathcal{L}(\mathbf{W}_0)$ plus $C_{\mathrm{err}}$ times
`literalTheorem1Err`. -/
theorem erratum_literal_theorem4_1_highProb
    (C_err : ℝ) (hC : 0 ≤ C_err) (M₀ : ℕ) (η₀ : ℝ) (hη₀ : 0 < η₀)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let X : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
    ∃ (m S : ℕ) (ξ : I) (η : ℝ)
        (G : Set ((Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin m → Fin 1 → ℝ))),
      M₀ ≤ m ∧ 0 < m ∧ 0 < S ∧ 0 < (ξ : ℝ) ∧ (ξ : ℝ) < 1 ∧
      0 < η ∧ η ≤ η₀ ∧ η ≤ (1 / 2 : ℝ) / 16 ∧
      PatchedTrainingDataAssump 2 X y ∧
      (1 / 2 : ℝ) ≤ (infNtkMatrix_isHermitian X).eigenvalues₀ ⟨0, by decide⟩ ∧
      MeasurableSet G ∧ G.Nonempty ∧
      1 - δ ≤ ((weightInitMeasure m 1 1).prod (secondLayerInitMeasure m 1)).real G ∧
      ∀ ω ∈ G,
        (1 - activeProb (ξ : ℝ) S * η * (1 / 2) / 4) ^ 1 * mseLoss (ξ : ℝ) ω.2 X y ω.1 +
          C_err * literalTheorem1Err 1 m 1 S 0 (ξ : ℝ) η (1 / 2) 1 <
        ∫ Ms, mseLoss (ξ : ℝ) ω.2 X y
          (asyncDropTrajectory η ω.2 X y ω.1 (extendMasks Ms) (fun _ ↦ 0) 2)
          ∂(maskSeqMeasure 2 S m ξ) := by
  dsimp only
  obtain ⟨m, S, ξ, η, hm_ge_M₀, hm_pos, hS_pos, hξ_pos, hξ_le, hξ_sq, hη_pos, hη_le0, hη_le32,
    hθ_ge, hexp, hsqrt_eps, herr_lt⟩ := choose_counterexample_params C_err hC M₀ η₀ hη₀ δ hδ0
  obtain ⟨G, hG_meas, hG_prob, hG_prop⟩ := exists_good_init_event hm_pos hξ_sq hexp
  have hG_ne : G.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hG_prob
    linarith
  refine ⟨m, S, ξ, η, G, hm_ge_M₀, hm_pos, hS_pos, hξ_pos, by linarith,
    hη_pos, hη_le0, hη_le32, patchedTrainingDataAssump_unit,
    half_le_eigenvalues₀_infNtkMatrix_unit, hG_meas, hG_ne, hG_prob, fun ω hω ↦ ?_⟩
  rcases hG_prop ω hω with ⟨hu0_le, hW0_le, ha⟩
  change (1 - activeProb (ξ : ℝ) S * η * (1 / 2) / 4) ^ 1 *
      mseLoss (ξ : ℝ) ω.2 unitPatchX unitTargetY ω.1 +
      C_err * literalTheorem1Err 1 m 1 S 0 (ξ : ℝ) η (1 / 2) 1 <
    ∫ Ms, mseLoss (ξ : ℝ) ω.2 unitPatchX unitTargetY
      (asyncDropTrajectory η ω.2 unitPatchX unitTargetY ω.1 (extendMasks Ms) (fun _ ↦ 0) 2)
      ∂(maskSeqMeasure 2 S m ξ)
  let μM := stepMaskMeasure S m ξ
  let ν := μM.prod μM
  let u₀ := predVec (ξ : ℝ) ω.2 unitPatchX ω.1
  let W₁ : (Fin S → Fin m → ℝ) → Fin m → EuclideanSpace ℝ (Fin 1) :=
    fun M₀ ↦ asyncDropStep η M₀ ω.2 unitPatchX unitTargetY ω.1 ω.1
  let W₂ : (Fin S → Fin m → ℝ) × (Fin S → Fin m → ℝ) → Fin m → EuclideanSpace ℝ (Fin 1) :=
    fun pM ↦ asyncDropStep η pM.2 ω.2 unitPatchX unitTargetY (W₁ pM.1) (W₁ pM.1)
  have hint_seq : ∫ Ms, mseLoss (ξ : ℝ) ω.2 unitPatchX unitTargetY
        (asyncDropTrajectory η ω.2 unitPatchX unitTargetY ω.1 (extendMasks Ms) (fun _ ↦ 0) 2)
        ∂(maskSeqMeasure 2 S m ξ) =
      ∫ pM, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₂ pM) - unitTargetY‖ ^ 2 ∂ν := by
    have hm_pair : Measurable
        (fun p : (Fin S → Fin m → ℝ) × (Fin S → Fin m → ℝ) ↦ ![p.1, p.2]) :=
      measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd]
    have haesm := (integrable_maskSeqMeasure 2 S m ξ
      (fun Ms ↦ mseLoss (ξ : ℝ) ω.2 unitPatchX unitTargetY
        (asyncDropTrajectory η ω.2 unitPatchX unitTargetY ω.1
          (extendMasks Ms) (fun _ ↦ 0) 2))).aestronglyMeasurable
    rw [← map_pair_stepMaskMeasure S m ξ, integral_map hm_pair.aemeasurable
      (by rwa [map_pair_stepMaskMeasure])]
    refine integral_congr_ae (ae_of_all _ fun pM ↦ ?_)
    have h1 : asyncDropTrajectory η ω.2 unitPatchX unitTargetY ω.1
        (extendMasks ![pM.1, pM.2]) (fun _ ↦ 0) 1 = W₁ pM.1 := by
      rw [asyncDropTrajectory_succ _ _ _ _ _ _ _ 0 (Nat.zero_le 0), Nat.sub_zero,
        asyncDropTrajectory_zero, extendMasks_of_lt _ (by decide : 0 < 2)]
      rfl
    have h2 : asyncDropTrajectory η ω.2 unitPatchX unitTargetY ω.1
        (extendMasks ![pM.1, pM.2]) (fun _ ↦ 0) 2 = W₂ pM := by
      rw [asyncDropTrajectory_succ _ _ _ _ _ _ _ 1 (Nat.zero_le 1), Nat.sub_zero, h1,
        extendMasks_of_lt _ (by decide : 1 < 2)]
      rfl
    dsimp only
    rw [h2, mseLoss_def]
  rw [hint_seq, mseLoss_def]
  have hy_norm : ‖unitTargetY‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [unitTargetY]
  have hx_ge1 : 1 ≤ ‖u₀ - unitTargetY‖ := by
    have htri : ‖unitTargetY‖ ≤ ‖u₀‖ + ‖u₀ - unitTargetY‖ := by
      calc ‖unitTargetY‖ = ‖u₀ + (unitTargetY - u₀)‖ := by abel_nf
        _ ≤ ‖u₀‖ + ‖unitTargetY - u₀‖ := norm_add_le _ _
        _ = ‖u₀‖ + ‖u₀ - unitTargetY‖ := by rw [norm_sub_rev]
    linarith only [hy_norm, hu0_le, htri]
  have hx_le3 : ‖u₀ - unitTargetY‖ ≤ 3 := by
    linarith only [hy_norm, hu0_le, norm_sub_le u₀ unitTargetY]
  let ε := 2 / ((S : ℝ) + 1) + 1 / (m : ℝ)
  have hθ0 : 0 ≤ activeProb (ξ : ℝ) S := activeProb_nonneg ξ.2.1 ξ.2.2 S
  have hθ1 : activeProb (ξ : ℝ) S ≤ 1 := activeProb_le_one ξ.2.2 S
  have hdisp1 := integral_onestep_disp_good_le (S := S) unitTargetY ω.1 ξ hm_pos hη_pos.le ha hW0_le
  have hdisp2 :
      ∫ pM, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₂ pM) -
          predVec (ξ : ℝ) ω.2 unitPatchX (W₁ pM.1)‖ ∂ν ≤
        2 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ +
        10 * (ξ : ℝ) * η * Real.sqrt ε := by
    rw [integral_prod _ (integrable_stepMaskMeasure_prod S m ξ _)]
    have hstep1 :
        ∫ M₀, (∫ M₁, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₂ (M₀, M₁)) -
            predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀)‖ ∂μM) ∂μM ≤
          (ξ : ℝ) * activeProb (ξ : ℝ) S * η *
            (∫ M₀, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - unitTargetY‖ ∂μM) +
          (ξ : ℝ) * η *
            (∫ M₀, Real.sqrt (ε * ((∑ r : Fin m, ‖W₁ M₀ r‖ ^ 2) / (m : ℝ))) ∂μM) := by
      calc ∫ M₀, (∫ M₁, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₂ (M₀, M₁)) -
              predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀)‖ ∂μM) ∂μM
          ≤ ∫ M₀, ((ξ : ℝ) * activeProb (ξ : ℝ) S * η *
              ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - unitTargetY‖ +
              (ξ : ℝ) * η *
                Real.sqrt (ε * ((∑ r : Fin m, ‖W₁ M₀ r‖ ^ 2) / (m : ℝ)))) ∂μM :=
            integral_mono (integrable_stepMaskMeasure S m ξ _)
              (integrable_stepMaskMeasure S m ξ _)
              fun M₀ ↦ integral_onestep_disp_le unitTargetY (W₁ M₀) ξ hm_pos hη_pos.le ha
        _ = (ξ : ℝ) * activeProb (ξ : ℝ) S * η *
              (∫ M₀, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - unitTargetY‖ ∂μM) +
            (ξ : ℝ) * η *
              (∫ M₀, Real.sqrt (ε * ((∑ r : Fin m, ‖W₁ M₀ r‖ ^ 2) / (m : ℝ))) ∂μM) := by
            rw [integral_add (integrable_stepMaskMeasure S m ξ _)
              (integrable_stepMaskMeasure S m ξ _), integral_const_mul, integral_const_mul]
    have hu1_bound :
        ∫ M₀, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - unitTargetY‖ ∂μM ≤
          ‖u₀ - unitTargetY‖ + ((ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ +
            2 * (ξ : ℝ) * η * Real.sqrt ε) := by
      have htri : ∀ M₀ : Fin S → Fin m → ℝ,
          ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - unitTargetY‖ ≤
            ‖u₀ - unitTargetY‖ + ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - u₀‖ := fun M₀ ↦ by
        calc ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - unitTargetY‖
            = ‖(u₀ - unitTargetY) + (predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - u₀)‖ := by abel_nf
          _ ≤ ‖u₀ - unitTargetY‖ + ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - u₀‖ :=
              norm_add_le _ _
      have hint := integral_mono (integrable_stepMaskMeasure S m ξ _)
        (integrable_stepMaskMeasure S m ξ _) htri
      rw [integral_add (integrable_const _) (integrable_stepMaskMeasure S m ξ _), integral_const,
        probReal_univ, smul_eq_mul, one_mul] at hint
      linarith only [hint, hdisp1]
    have hfrob_bound :
        ∫ M₀, Real.sqrt (ε * ((∑ r : Fin m, ‖W₁ M₀ r‖ ^ 2) / (m : ℝ))) ∂μM ≤
          8 * Real.sqrt ε := by
      have hf := integral_onestep_frob_le unitTargetY ω.1 ξ hm_pos hS_pos hη_pos.le
        (by linarith only [hη_le32]) ha hW0_le hx_le3
      have hj := integral_sqrt_le_sqrt_integral (μ := μM)
        (g := fun M₀ ↦ ε * ((∑ r : Fin m, ‖W₁ M₀ r‖ ^ 2) / (m : ℝ)))
        (fun M₀ ↦ mul_nonneg (by positivity)
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg m)))
        (integrable_stepMaskMeasure S m ξ _) (integrable_stepMaskMeasure S m ξ _)
      rw [integral_const_mul] at hj
      calc ∫ M₀, Real.sqrt (ε * ((∑ r : Fin m, ‖W₁ M₀ r‖ ^ 2) / (m : ℝ))) ∂μM
          ≤ Real.sqrt (ε * ∫ M₀, (∑ r : Fin m, ‖W₁ M₀ r‖ ^ 2) / (m : ℝ) ∂μM) := hj
        _ ≤ Real.sqrt (ε * 64) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf (by positivity))
        _ = Real.sqrt ε * Real.sqrt 64 := Real.sqrt_mul (by positivity) 64
        _ = 8 * Real.sqrt ε := by
            rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    have hξθη_le1 : (ξ : ℝ) * activeProb (ξ : ℝ) S * η ≤ 1 := by
      have h1 : (ξ : ℝ) * activeProb (ξ : ℝ) S ≤ 1 := by nlinarith only [ξ.2.1, ξ.2.2, hθ0, hθ1]
      have h2 : η ≤ 1 := by linarith only [hη_le32]
      nlinarith only [h1, h2, hη_pos, mul_nonneg ξ.2.1 hθ0]
    have hterm1 :
        (ξ : ℝ) * activeProb (ξ : ℝ) S * η *
            (∫ M₀, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - unitTargetY‖ ∂μM) ≤
          2 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ +
          2 * (ξ : ℝ) * η * Real.sqrt ε := by
      have hmul := mul_le_mul_of_nonneg_left hu1_bound
        (mul_nonneg (mul_nonneg ξ.2.1 hθ0) hη_pos.le)
      have ha1 : ((ξ : ℝ) * activeProb (ξ : ℝ) S * η) *
          ((ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖) ≤
          (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ :=
        (mul_le_mul_of_nonneg_right hξθη_le1
          (mul_nonneg (mul_nonneg (mul_nonneg ξ.2.1 hθ0) hη_pos.le) (norm_nonneg _))).trans_eq
            (one_mul _)
      have ha2 : ((ξ : ℝ) * activeProb (ξ : ℝ) S * η) * (2 * (ξ : ℝ) * η * Real.sqrt ε) ≤
          2 * (ξ : ℝ) * η * Real.sqrt ε :=
        (mul_le_mul_of_nonneg_right hξθη_le1
          (show (0 : ℝ) ≤ 2 * (ξ : ℝ) * η * Real.sqrt ε by
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ξ.2.1) hη_pos.le)
              (Real.sqrt_nonneg _))).trans_eq (one_mul _)
      have hdist :
          (ξ : ℝ) * activeProb (ξ : ℝ) S * η *
            (‖u₀ - unitTargetY‖ + ((ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ +
              2 * (ξ : ℝ) * η * Real.sqrt ε)) =
          (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ +
          ((ξ : ℝ) * activeProb (ξ : ℝ) S * η) *
            ((ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖) +
          ((ξ : ℝ) * activeProb (ξ : ℝ) S * η) * (2 * (ξ : ℝ) * η * Real.sqrt ε) := by ring
      linarith only [hmul, hdist, ha1, ha2]
    have hterm2 := mul_le_mul_of_nonneg_left hfrob_bound (mul_nonneg ξ.2.1 hη_pos.le)
    linarith only [hstep1, hterm1, hterm2]
  have hdisp_tot :
      ∫ pM, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₂ pM) - u₀‖ ∂ν ≤
        3 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ +
        12 * (ξ : ℝ) * η * Real.sqrt ε := by
    have hproj :
        ∫ pM, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ pM.1) - u₀‖ ∂ν =
          ∫ M₀, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - u₀‖ ∂μM := by
      rw [integral_prod _ (integrable_stepMaskMeasure_prod S m ξ _)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rfl
    calc ∫ pM, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₂ pM) - u₀‖ ∂ν
        ≤ ∫ pM, (‖predVec (ξ : ℝ) ω.2 unitPatchX (W₂ pM) -
              predVec (ξ : ℝ) ω.2 unitPatchX (W₁ pM.1)‖ +
            ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ pM.1) - u₀‖) ∂ν :=
          integral_mono (integrable_stepMaskMeasure_prod S m ξ _)
            (integrable_stepMaskMeasure_prod S m ξ _)
            fun pM ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = (∫ pM, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₂ pM) -
              predVec (ξ : ℝ) ω.2 unitPatchX (W₁ pM.1)‖ ∂ν) +
          (∫ M₀, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₁ M₀) - u₀‖ ∂μM) := by
          rw [integral_add (integrable_stepMaskMeasure_prod S m ξ _)
            (integrable_stepMaskMeasure_prod S m ξ _), hproj]
      _ ≤ 3 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ +
            12 * (ξ : ℝ) * η * Real.sqrt ε := by linarith only [hdisp1, hdisp2]
  have hlb := norm_sq_integral_lower_bound (μ := ν) u₀ unitTargetY
    (fun pM ↦ predVec (ξ : ℝ) ω.2 unitPatchX (W₂ pM))
    (integrable_stepMaskMeasure_prod S m ξ _) (integrable_stepMaskMeasure_prod S m ξ _)
    (integrable_stepMaskMeasure_prod S m ξ _)
  have hgap : η / 64 ≤
      (1 / 8 - 6 * (ξ : ℝ)) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 := by
    have h1 : (1 / 32 : ℝ) ≤ 1 / 8 - 6 * (ξ : ℝ) := by linarith only [hξ_le]
    have h2 : (1 : ℝ) ≤ ‖u₀ - unitTargetY‖ ^ 2 := by nlinarith only [hx_ge1]
    have h3 : (1 / 2 : ℝ) * η ≤ activeProb (ξ : ℝ) S * η :=
      mul_le_mul_of_nonneg_right hθ_ge hη_pos.le
    have h4 : (1 / 32 : ℝ) * ((1 / 2 : ℝ) * η) ≤
        (1 / 8 - 6 * (ξ : ℝ)) * (activeProb (ξ : ℝ) S * η) :=
      mul_le_mul h1 h3 (by positivity) (by linarith only [h1])
    have h5 : (1 / 32 : ℝ) * ((1 / 2 : ℝ) * η) * 1 ≤
        (1 / 8 - 6 * (ξ : ℝ)) * (activeProb (ξ : ℝ) S * η) * ‖u₀ - unitTargetY‖ ^ 2 :=
      mul_le_mul h4 h2 zero_le_one (by positivity)
    have heq : (1 / 8 - 6 * (ξ : ℝ)) * (activeProb (ξ : ℝ) S * η) * ‖u₀ - unitTargetY‖ ^ 2 =
        (1 / 8 - 6 * (ξ : ℝ)) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 := by ring
    linarith only [h5, heq]
  have hnoise : 72 * (ξ : ℝ) * η * Real.sqrt ε < η / 128 := by
    calc 72 * (ξ : ℝ) * η * Real.sqrt ε
        ≤ 2 * η * Real.sqrt ε := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hξ_le]) hη_pos.le)
            (Real.sqrt_nonneg _)
      _ < 2 * η * (1 / 256) := mul_lt_mul_of_pos_left hsqrt_eps (by linarith only [hη_pos])
      _ = η / 128 := by ring
  have hdisp_mul :
      2 * ‖u₀ - unitTargetY‖ *
          (∫ pM, ‖predVec (ξ : ℝ) ω.2 unitPatchX (W₂ pM) - u₀‖ ∂ν) ≤
        6 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 +
        72 * (ξ : ℝ) * η * Real.sqrt ε := by
    have h1 := mul_le_mul_of_nonneg_left hdisp_tot
      (show (0 : ℝ) ≤ 2 * ‖u₀ - unitTargetY‖ by positivity)
    have h2 : 2 * ‖u₀ - unitTargetY‖ * (12 * (ξ : ℝ) * η * Real.sqrt ε) ≤
        72 * (ξ : ℝ) * η * Real.sqrt ε := by
      have hnn : 0 ≤ (ξ : ℝ) * η * Real.sqrt ε :=
        mul_nonneg (mul_nonneg ξ.2.1 hη_pos.le) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right
        (show 24 * ‖u₀ - unitTargetY‖ ≤ 72 by linarith only [hx_le3]) hnn
      linarith only [this]
    have hdist : 2 * ‖u₀ - unitTargetY‖ *
        (3 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ +
          12 * (ξ : ℝ) * η * Real.sqrt ε) =
        6 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 +
        2 * ‖u₀ - unitTargetY‖ * (12 * (ξ : ℝ) * η * Real.sqrt ε) := by ring
    linarith only [h1, h2, hdist]
  have hrew : (1 - activeProb (ξ : ℝ) S * η * (1 / 2) / 4) ^ 1 * ‖u₀ - unitTargetY‖ ^ 2 =
      ‖u₀ - unitTargetY‖ ^ 2 -
      (1 / 8 - 6 * (ξ : ℝ)) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 -
      6 * (ξ : ℝ) * activeProb (ξ : ℝ) S * η * ‖u₀ - unitTargetY‖ ^ 2 := by ring
  linarith only [hlb, hdisp_mul, hgap, hnoise, herr_lt, hrew]

end

end Papers.arxiv_2210_16105
