module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02882.MartingaleBounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# Repaired Convergence Theorem for Asynchronous Distributed Lock-Free Parallel SGD

Formalizes the one-step Lyapunov descent inequality and the repaired Theorem 1 ergodic convergence
bound of Mohamad, Alamri, and Bouchachia (`arXiv:2210.02882v1`, Section 3.3 and Section 6,
Eqs. `\label{proof_1}`–`\label{proof_14}`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_02882.dpsgd_one_step_descent`: repaired one-step expected descent bound.
- `Papers.arxiv_2210_02882.dpsgd_weighted_grad_sum_bound`,
  `Papers.arxiv_2210_02882.dpsgd_ergodic_grad_bound`,
  `Papers.arxiv_2210_02882.dpsgd_ergodic_grad_bound_var_add`: repaired Theorem 1 weighted,
  normalized ergodic, and sharp variance-plus-mask gradient norm bounds.

## Source correspondence & errata

- `DPSGD_main.tex`, Theorem 1 (lines 324–339) and Section 6, Eqs. `\label{proof_1}`–
  `\label{proof_14}` (lines 623–682).
- Errata (`README.md#formalization-notes`): incorporates the anisotropic diagonal polarization
  `neg_inner_posDefDiag_le`, bounded-sum Cauchy–Schwarz factors, random-mask variance term
  $\sigma^2 + (1 - \alpha)V^2$, and the per-round step-size stability term $2 L M \tilde B \eta
  \rho_t$ alongside the delayed drift condition.
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped RealInnerProductSpace

section OneStepAndTheorem1

variable {d n M tildeB D D' : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {a : ℕ → ℕ} {τ : ℕ → Fin M → ℕ}
  {readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {idx : ℕ → Fin M → ℕ → Ω → Fin n} {S : Matrix (Fin d) (Fin d) ℝ} {α V σ L μRate : ℝ}

private lemma integrable_sq_of_bdd {E : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {g : Ω → E} (hg : Measurable[mΩ] g) {C : ℝ} (hb : ∀ ω : Ω, ‖g ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ :=
  ⟨((continuous_norm.pow 2).measurable.comp hg).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C ^ 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [norm_nonneg (g ω), hb ω]) (hb ω))⟩

private lemma integrable_sum_pi {ι E : Type*} (μ : Measure Ω)
    [NormedAddCommGroup E] (s : Finset ι) {g : ι → Ω → E} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (∑ i ∈ s, g i) μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma workerRead_sub_master_stale (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) {a : ℕ → ℕ} {τ : ℕ → Fin M → ℕ}
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n) (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (hab : a b ≤ b) (hτ : τ t m ≤ t) (ω : Ω) :
    dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω -
        dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω -
          dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t - τ t m) ω) +
        η • ∑ j ∈ Finset.range b,
          Matrix.toEuclideanLin (if j < a b then writeMask t m j ω else readMask t m b (j - a b) ω)
            (gradient (fComp (idx t m j ω))
              (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m j ω)) := by
  let g : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦
    gradient (fComp (idx t m j ω))
      (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m j ω)
  let M_eff : ℕ → Matrix (Fin d) (Fin d) ℝ := fun j ↦
    if j < a b then writeMask t m j ω else readMask t m b (j - a b) ω
  rw [dpsgdWorkerRead_eq fComp ρ η tildeB τ readMask writeMask idx v₀ t m hab ω,
    dpsgdWorkerWrite_eq_sub_sum,
    dpsgdWorkerWrite_zero fComp ρ η tildeB a readMask writeMask idx v₀ hτ ω]
  have hsum_split : ∑ j ∈ Finset.range b, Matrix.toEuclideanLin (M_eff j) (g j) =
      ∑ j ∈ Finset.range (a b), Matrix.toEuclideanLin (writeMask t m j ω) (g j) +
        ∑ j ∈ Finset.Ico (a b) b, Matrix.toEuclideanLin (readMask t m b (j - a b) ω) (g j) := by
    rw [← Finset.sum_range_add_sum_Ico _ hab]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j hj ↦ by simp [M_eff, Finset.mem_range.mp hj])
      (Finset.sum_congr rfl fun j hj ↦ by
        simp [M_eff, not_lt.mpr (Finset.mem_Ico.mp hj).1])
  have hsum_smul : η • ∑ j ∈ Finset.range b, Matrix.toEuclideanLin (M_eff j) (g j) =
      (∑ j ∈ Finset.range (a b), η • Matrix.toEuclideanLin (writeMask t m j ω) (g j)) +
        η • ∑ j ∈ Finset.Ico (a b) b, Matrix.toEuclideanLin (readMask t m b (j - a b) ω) (g j) := by
    rw [hsum_split, smul_add, Finset.smul_sum]
  rw [hsum_smul]; abel

private lemma master_sub_eq_sum_Ico (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n) (v₀ : EuclideanSpace ℝ (Fin d))
    {k t : ℕ} (hkt : k ≤ t) (ω : Ω) :
    dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω -
        dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ k ω =
      -(η • ∑ j ∈ Finset.Ico k t,
        ρ j • (dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ j ω +
          Matrix.toEuclideanLin S
            (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ j ω))) := by
  have htele : dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω -
      dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ k ω =
      ∑ j ∈ Finset.Ico k t,
        (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (j + 1) ω -
          dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ j ω) :=
    (Finset.sum_Ico_sub (fun j ↦ dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ j ω)
      hkt).symm
  rw [htele, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dpsgdMasterSeq_succ_sub_decomp (f := f) (S := S) ρ η v₀ j ω, neg_smul, smul_smul, mul_comm η]

private lemma dpsgd_one_step_expectation (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (hM : 0 < M) (hB : 0 < tildeB) (hρ : ∀ s, 0 ≤ ρ s)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx) (hη : 0 ≤ η) (t : ℕ) :
    ∫ ω, f (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω) ∂μ -
        ∫ ω, f (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω) ∂μ ≤
      -((M : ℝ) * tildeB * η * ρ t * α / 2) *
          ∫ ω, ‖gradient f
            (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ +
        (L * η ^ 2 * (ρ t) ^ 2 - η * ρ t / (2 * (M : ℝ) * tildeB)) *
          ∫ ω, ‖Matrix.toEuclideanLin S
            (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ +
        ((M : ℝ) * tildeB * η * ρ t / 2) *
          ∫ ω, ‖gradient f (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω) -
            ((M : ℝ) * tildeB)⁻¹ •
              dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω‖ ^ 2 ∂μ +
        L * η ^ 2 * (ρ t) ^ 2 *
          ∫ ω, ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ^ 2 ∂μ := by
  rcases assumption1Smooth_iff.mp h1 with ⟨hL0, hLsmooth⟩
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, _, hSd, _, hα0, hSα1, _⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, hV0, _, _, _, _, _⟩
  let vSeq := dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀
  let N := fun s ↦ dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ s
  let G := fun s ↦ dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ s
  let MB : ℝ := (M : ℝ) * (tildeB : ℝ)
  have hMB_pos : 0 < MB := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hB)
  have hv_int : ∀ s, Integrable (fun ω ↦ f (vSeq s ω)) μ := fun s ↦
    integrable_comp_of_measurable_of_bdd hLsmooth.continuous
      ((measurable_dpsgdMasterSeq ρ η v₀ h3 h4 h5 h6 s).mono (ℱ.le _) le_rfl)
      (exists_norm_dpsgdMasterSeq_le ρ η a τ readMask idx v₀ h3 h4 s)
  have hgrad_v_m : Measurable[ℱ (t * M * tildeB)] (fun ω ↦ gradient f (vSeq t ω)) :=
    (continuous_grad_of_a4 h4).measurable.comp (measurable_dpsgdMasterSeq ρ η v₀ h3 h4 h5 h6 t)
  have hgrad_v_mΩ : Measurable[mΩ] (fun ω ↦ gradient f (vSeq t ω)) :=
    hgrad_v_m.mono (ℱ.le _) le_rfl
  have hNt_mΩ : Measurable[mΩ] (N t) :=
    (measurable_dpsgdNoiseSum ρ η v₀ h3 h4 h5 h6 t).mono (ℱ.le _) le_rfl
  have hGt_mΩ : Measurable[mΩ] (G t) :=
    (measurable_dpsgdDriftSum ρ η v₀ h3 h4 h5 h6 t).mono (ℱ.le _) le_rfl
  have hSGt_mΩ : Measurable[mΩ] (fun ω ↦ Matrix.toEuclideanLin S (G t ω)) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin S)).measurable.comp hGt_mΩ
  have hNt_b : ∀ ω, ‖N t ω‖ ≤ MB * (2 * V) := norm_dpsgdNoiseSum_le ρ η v₀ h3 h4 t
  have hGt_b : ∀ ω, ‖G t ω‖ ≤ MB * V := norm_dpsgdDriftSum_le ρ η v₀ h4 t
  have hSGt_b : ∀ ω, ‖Matrix.toEuclideanLin S (G t ω)‖ ≤ MB * V :=
    norm_toEuclideanLin_S_dpsgdDriftSum_le ρ η v₀ h3 h4 t
  have hpw : ∀ ω : Ω, f (vSeq (t + 1) ω) - f (vSeq t ω) ≤
      -(η * ρ t) * ⟪gradient f (vSeq t ω), N t ω⟫ -
        (MB * η * ρ t * α / 2) * ‖gradient f (vSeq t ω)‖ ^ 2 -
        (η * ρ t / (2 * MB)) * ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 +
        (MB * η * ρ t / 2) * ‖gradient f (vSeq t ω) - MB⁻¹ • G t ω‖ ^ 2 +
        L * η ^ 2 * (ρ t) ^ 2 * (‖N t ω‖ ^ 2 + ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2) := fun ω ↦ by
    have hsm := hLsmooth.apply_le_add_inner_add_div_norm_sq (vSeq t ω) (vSeq (t + 1) ω)
    have hinc : vSeq (t + 1) ω - vSeq t ω =
        -(η * ρ t) • (N t ω + Matrix.toEuclideanLin S (G t ω)) :=
      dpsgdMasterSeq_succ_sub_decomp ρ η v₀ t ω
    rw [hinc, inner_smul_right, inner_add_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      at hsm
    have hpol := neg_inner_posDefDiag_le hSd (fun k ↦ (hSα1 k).1) (fun k ↦ (hSα1 k).2)
      (gradient f (vSeq t ω)) (MB⁻¹ • G t ω)
    have hSbar : Matrix.toEuclideanLin S (MB⁻¹ • G t ω) = MB⁻¹ • Matrix.toEuclideanLin S (G t ω) :=
      map_smul _ _ _
    have hquad_S : ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 ≤ diagQuadForm S (G t ω) :=
      norm_toEuclideanLin_sq_le_diagQuadForm hSd (fun k ↦ hα0.le.trans (hSα1 k).1)
        (fun k ↦ (hSα1 k).2) (G t ω)
    have hdiag_scale : diagQuadForm S (MB⁻¹ • G t ω) = (MB⁻¹) ^ 2 * diagQuadForm S (G t ω) := by
      simp only [diagQuadForm_apply, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hSbar, real_inner_smul_right] at hpol
    have hpol_scaled : -(η * ρ t) * ⟪gradient f (vSeq t ω), Matrix.toEuclideanLin S (G t ω)⟫ ≤
        -(MB * η * ρ t * α / 2) * ‖gradient f (vSeq t ω)‖ ^ 2 -
        (η * ρ t / (2 * MB)) * ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 +
        (MB * η * ρ t / 2) * ‖gradient f (vSeq t ω) - MB⁻¹ • G t ω‖ ^ 2 := by
      have hMBηρ : 0 ≤ MB * η * ρ t := mul_nonneg (mul_nonneg hMB_pos.le hη) (hρ t)
      have hmul := mul_le_mul_of_nonneg_left hpol hMBηρ
      have h1_eq : (MB * η * ρ t) *
          (-(MB⁻¹ * ⟪gradient f (vSeq t ω), Matrix.toEuclideanLin S (G t ω)⟫)) =
          -(η * ρ t) * ⟪gradient f (vSeq t ω), Matrix.toEuclideanLin S (G t ω)⟫ := by
        field_simp [hMB_pos.ne']
      have h3_le : (η * ρ t / (2 * MB)) * ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 ≤
          (MB * η * ρ t) * ((1 / 2) * diagQuadForm S (MB⁻¹ • G t ω)) := by
        rw [hdiag_scale]
        have h1 : (η * ρ t / (2 * MB)) * ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 =
            (MB * η * ρ t) *
              ((1 / 2) * ((MB⁻¹) ^ 2 * ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2)) := by
          field_simp [hMB_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad_S (sq_nonneg _))
            (by norm_num)) hMBηρ
      linarith
    have hnorm_split : ‖N t ω + Matrix.toEuclideanLin S (G t ω)‖ ^ 2 ≤
        2 * (‖N t ω‖ ^ 2 + ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2) := by
      have h1 := norm_add_sq_real (N t ω) (Matrix.toEuclideanLin S (G t ω))
      have h2 := norm_sub_sq_real (N t ω) (Matrix.toEuclideanLin S (G t ω))
      linarith [sq_nonneg ‖N t ω - Matrix.toEuclideanLin S (G t ω)‖]
    have hquad_term : (L / 2) * ((-(η * ρ t)) ^ 2 * ‖N t ω + Matrix.toEuclideanLin S (G t ω)‖ ^ 2) ≤
        L * η ^ 2 * (ρ t) ^ 2 * (‖N t ω‖ ^ 2 + ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2) := by
      rw [neg_sq]
      have hmul := mul_le_mul_of_nonneg_left hnorm_split
        (mul_nonneg (div_nonneg hL0.le zero_le_two) (sq_nonneg (η * ρ t)))
      linarith
    linarith
  have hinner_int : Integrable (fun ω ↦ ⟪gradient f (vSeq t ω), N t ω⟫) μ :=
    ⟨(continuous_inner.measurable.comp (hgrad_v_mΩ.prodMk hNt_mΩ)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := V * (MB * (2 * V))) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h4.norm_gradient_le _) (hNt_b ω)
          (norm_nonneg _) hV0))⟩
  have hgrad_int : Integrable (fun ω ↦ ‖gradient f (vSeq t ω)‖ ^ 2) μ :=
    integrable_sq_of_bdd μ hgrad_v_mΩ fun _ ↦ h4.norm_gradient_le _
  have hSG_int : Integrable (fun ω ↦ ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2) μ :=
    integrable_sq_of_bdd μ hSGt_mΩ hSGt_b
  have hdrift_int : Integrable (fun ω ↦ ‖gradient f (vSeq t ω) - MB⁻¹ • G t ω‖ ^ 2) μ :=
    integrable_sq_of_bdd μ (hgrad_v_mΩ.sub (hGt_mΩ.const_smul MB⁻¹))
      (C := V + MB⁻¹ * (MB * V)) fun ω ↦ (norm_sub_le _ _).trans <| by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hMB_pos.le)]
        exact add_le_add (h4.norm_gradient_le _)
          (mul_le_mul_of_nonneg_left (hGt_b ω) (inv_nonneg.mpr hMB_pos.le))
  have hN_int : Integrable (fun ω ↦ ‖N t ω‖ ^ 2) μ := integrable_sq_of_bdd μ hNt_mΩ hNt_b
  have hi1 : Integrable (fun ω ↦ -(η * ρ t) * ⟪gradient f (vSeq t ω), N t ω⟫) μ :=
    hinner_int.const_mul _
  have hi2 : Integrable (fun ω ↦ (MB * η * ρ t * α / 2) * ‖gradient f (vSeq t ω)‖ ^ 2) μ :=
    hgrad_int.const_mul _
  have hi3 : Integrable (fun ω ↦
      (η * ρ t / (2 * MB)) * ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2) μ := hSG_int.const_mul _
  have hi4 : Integrable (fun ω ↦
      (MB * η * ρ t / 2) * ‖gradient f (vSeq t ω) - MB⁻¹ • G t ω‖ ^ 2) μ :=
    hdrift_int.const_mul _
  have hi5 : Integrable (fun ω ↦ L * η ^ 2 * (ρ t) ^ 2 *
      (‖N t ω‖ ^ 2 + ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2)) μ := (hN_int.add hSG_int).const_mul _
  have hi12 : Integrable (fun ω ↦ -(η * ρ t) * ⟪gradient f (vSeq t ω), N t ω⟫ -
      (MB * η * ρ t * α / 2) * ‖gradient f (vSeq t ω)‖ ^ 2) μ := hi1.sub hi2
  have hi123 : Integrable (fun ω ↦
      (-(η * ρ t) * ⟪gradient f (vSeq t ω), N t ω⟫ -
        (MB * η * ρ t * α / 2) * ‖gradient f (vSeq t ω)‖ ^ 2) -
        (η * ρ t / (2 * MB)) * ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2) μ := hi12.sub hi3
  have hi1234 : Integrable (fun ω ↦
      (-(η * ρ t) * ⟪gradient f (vSeq t ω), N t ω⟫ -
        (MB * η * ρ t * α / 2) * ‖gradient f (vSeq t ω)‖ ^ 2 -
        (η * ρ t / (2 * MB)) * ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2) +
        (MB * η * ρ t / 2) * ‖gradient f (vSeq t ω) - MB⁻¹ • G t ω‖ ^ 2) μ := hi123.add hi4
  have hrhs_int : Integrable (fun ω ↦
      (-(η * ρ t) * ⟪gradient f (vSeq t ω), N t ω⟫ -
        (MB * η * ρ t * α / 2) * ‖gradient f (vSeq t ω)‖ ^ 2 -
        (η * ρ t / (2 * MB)) * ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 +
        (MB * η * ρ t / 2) * ‖gradient f (vSeq t ω) - MB⁻¹ • G t ω‖ ^ 2) +
        L * η ^ 2 * (ρ t) ^ 2 * (‖N t ω‖ ^ 2 + ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2)) μ :=
    hi1234.add hi5
  have hint_mono := integral_mono ((hv_int (t + 1)).sub (hv_int t)) hrhs_int hpw
  have hcross : ∫ ω, ⟪gradient f (vSeq t ω), N t ω⟫ ∂μ = 0 := by
    rw [show (fun ω ↦ ⟪gradient f (vSeq t ω), N t ω⟫) =
        fun ω ↦ ⟪N t ω, gradient f (vSeq t ω)⟫ from funext fun ω ↦ real_inner_comm _ _]
    exact integral_inner_eq_zero_of_condExp_zero (ℱ.le _) hNt_mΩ hgrad_v_m
      (by positivity) hNt_b (fun _ ↦ h4.norm_gradient_le _)
      (condExp_dpsgdNoiseSum_eq_zero ρ η v₀ h2 h3 h4 h5 h6 t)
  dsimp only [Pi.sub_apply] at hint_mono
  rw [integral_sub (hv_int (t + 1)) (hv_int t), integral_add hi1234 hi5,
    integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2,
    integral_const_mul, hcross, mul_zero, zero_sub, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add hN_int hSG_int]
    at hint_mono
  have hdiv_eq : η * ρ t / (2 * MB) = η * ρ t / (2 * (M : ℝ) * tildeB) := by
    dsimp only [MB]; rw [mul_assoc]
  rw [hdiv_eq] at hint_mono
  linarith

private lemma geom_sum_sub_eq (μRate : ℝ) (hμ : 1 < μRate) (k : ℕ) :
    ∑ j ∈ Finset.range k, μRate ^ (k - j) = μRate * (μRate ^ k - 1) / (μRate - 1) := by
  induction k with
  | zero => simp
  | succ k ihk =>
    rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega, pow_one]
    have hshift : ∑ j ∈ Finset.range k, μRate ^ (k + 1 - j) =
        μRate * ∑ j ∈ Finset.range k, μRate ^ (k - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk := Finset.mem_range.mp hj
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
    rw [hshift, ihk]
    have hne : μRate - 1 ≠ 0 := sub_ne_zero.mpr hμ.ne'
    field_simp [hne]; ring

private lemma dpsgd_errTerm_bound (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (hM : 0 < M) (hB : 0 < tildeB)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 ≤ η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate)
    (t : ℕ) (m : Fin M) {b : ℕ} (hbB : b < tildeB) :
    ∫ ω, ‖gradient f (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω) -
        gradient f (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)‖ ^ 2
        ∂μ ≤
      L ^ 2 * (2 * (2 * η ^ 2 * ((M : ℝ) * tildeB) * (σ ^ 2 + (1 - α) * V ^ 2) *
          ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 +
        2 * η ^ 2 * (D' : ℝ) * ∑ j ∈ Finset.Ico (t - D') t,
          (ρ j) ^ 2 * ∫ ω, ‖Matrix.toEuclideanLin S
            (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ j ω)‖ ^ 2 ∂μ) +
        2 * η ^ 2 * (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) * V ^ 2) := by
  rcases assumption1Smooth_iff.mp h1 with ⟨_, hLsmooth⟩
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, _⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, hV0, _, _, _, h4V, _⟩
  rcases assumption5BoundedDelays_iff.mp h5 with ⟨h5a, h5τ, h5bin, _⟩
  let vSeq := dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀
  let N := fun s ↦ dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ s
  let G := fun s ↦ dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ s
  let uRead := dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t
  let MB : ℝ := (M : ℝ) * (tildeB : ℝ)
  have hMB_pos : 0 < MB := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hB)
  let errTerm : Ω → ℝ := fun ω ↦ ‖gradient f (vSeq t ω) - gradient f (uRead m b ω)‖ ^ 2
  let noisePart : Ω → ℝ := fun ω ↦ ‖∑ j ∈ Finset.Ico (t - (τ t m)) t, ρ j • N j ω‖ ^ 2
  let driftPart : Ω → ℝ := fun ω ↦
    D' * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 * ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2
  let locPart : Ω → ℝ := fun ω ↦
    (b : ℝ) * ∑ j ∈ Finset.range b, ‖gradient (fComp (idx t m j ω)) (uRead m j ω)‖ ^ 2
  have herr_int : Integrable errTerm μ := by
    have hm : Measurable[mΩ] (fun ω ↦ gradient f (vSeq t ω) - gradient f (uRead m b ω)) :=
      ((continuous_grad_of_a4 h4).measurable.comp
        ((measurable_dpsgdMasterSeq ρ η v₀ h3 h4 h5 h6 t).mono (ℱ.le _) le_rfl)).sub
        ((continuous_grad_of_a4 h4).measurable.comp
          ((measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hbB.le).mono (ℱ.le _) le_rfl))
    exact integrable_sq_of_bdd μ hm (C := 2 * V) fun ω ↦ (norm_sub_le _ _).trans
      (by linarith [h4.norm_gradient_le (vSeq t ω), h4.norm_gradient_le (uRead m b ω)])
  have hnoise_int : Integrable noisePart μ := by
    have hm : Measurable[mΩ] (fun ω ↦ ∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • N j ω) :=
      Finset.measurable_sum _ fun j _ ↦
        ((measurable_dpsgdNoiseSum ρ η v₀ h3 h4 h5 h6 j).mono (ℱ.le _) le_rfl).const_smul (ρ j)
    exact integrable_sq_of_bdd μ hm
      (C := ∑ j ∈ Finset.Ico (t - τ t m) t, |ρ j| * (MB * (2 * V))) fun ω ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_dpsgdNoiseSum_le ρ η v₀ h3 h4 j ω) (abs_nonneg _))
  have hdriftj_int : ∀ j, Integrable (fun ω ↦
      (ρ j) ^ 2 * ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2) μ := fun j ↦
    (integrable_sq_of_bdd μ
      ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin S)).measurable.comp
        ((measurable_dpsgdDriftSum ρ η v₀ h3 h4 h5 h6 j).mono (ℱ.le _) le_rfl))
      (norm_toEuclideanLin_S_dpsgdDriftSum_le ρ η v₀ h3 h4 j)).const_mul _
  have hdriftP_int : Integrable driftPart μ :=
    ((integrable_sum_pi μ (Finset.Ico (t - D') t) fun j _ ↦ hdriftj_int j).const_mul
      (D' : ℝ)).congr (Eventually.of_forall fun ω ↦ by simp [driftPart])
  have hlocj_int : ∀ j ∈ Finset.range b,
      Integrable (fun ω ↦ ‖gradient (fComp (idx t m j ω)) (uRead m j ω)‖ ^ 2) μ :=
    fun j hj ↦ integrable_sq_of_bdd μ ((measurable_stochGrad_step_of_lt ρ η v₀ h3 h4 h5 h6 t m
      ((Finset.mem_range.mp hj).trans hbB)).mono (ℱ.le _) le_rfl) fun _ ↦ h4V _ _
  have hlocP_int : Integrable locPart μ :=
    ((integrable_sum_pi μ (Finset.range b) hlocj_int).const_mul (b : ℝ)).congr
      (Eventually.of_forall fun ω ↦ by simp [locPart])
  have hpw_err : ∀ ω, errTerm ω ≤ L ^ 2 * (2 * (2 * η ^ 2 * noisePart ω +
      2 * η ^ 2 * driftPart ω) + 2 * η ^ 2 * locPart ω) := fun ω ↦ by
    have hlip := hLsmooth.lipschitz (vSeq t ω) (uRead m b ω)
    have herr_le : errTerm ω ≤ L ^ 2 * ‖vSeq t ω - uRead m b ω‖ ^ 2 := by
      dsimp only [errTerm]
      exact (sq_le_sq'
        (by linarith [norm_nonneg (gradient f (vSeq t ω) - gradient f (uRead m b ω))])
        hlip).trans_eq (by ring)
    have hsplit1 := workerRead_sub_master_stale fComp ρ η tildeB readMask writeMask idx v₀
      t m b (h5a b).1 (h5τ t m).1 ω
    let locVec : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ η • ∑ j ∈ Finset.range b,
      Matrix.toEuclideanLin (if j < a b then writeMask t m j ω else readMask t m b (j - a b) ω)
        (gradient (fComp (idx t m j ω)) (uRead m j ω))
    have hsq1 : ‖vSeq t ω - uRead m b ω‖ ^ 2 ≤
        2 * ‖vSeq t ω - vSeq (t - τ t m) ω‖ ^ 2 + 2 * ‖locVec ω‖ ^ 2 := by
      rw [hsplit1]
      have ha1 := norm_add_sq_real (vSeq t ω - vSeq (t - τ t m) ω) (locVec ω)
      have ha2 := norm_sub_sq_real (vSeq t ω - vSeq (t - τ t m) ω) (locVec ω)
      linarith [sq_nonneg ‖(vSeq t ω - vSeq (t - τ t m) ω) - locVec ω‖]
    have hsplit2 := master_sub_eq_sum_Ico (f := f) (S := S) fComp ρ η tildeB a τ readMask
      writeMask idx v₀ (Nat.sub_le t (τ t m)) ω
    have hsum_split : ∑ j ∈ Finset.Ico (t - τ t m) t,
        ρ j • (N j ω + Matrix.toEuclideanLin S (G j ω)) =
        (∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • N j ω) +
          ∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • Matrix.toEuclideanLin S (G j ω) := by
      simp_rw [smul_add, Finset.sum_add_distrib]
    have hsq2 : ‖vSeq t ω - vSeq (t - τ t m) ω‖ ^ 2 ≤
        2 * η ^ 2 * noisePart ω + 2 * η ^ 2 * driftPart ω := by
      rw [hsplit2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, mul_pow, hsum_split]
      have hadd_sq : ‖(∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • N j ω) +
          ∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ≤
          2 * noisePart ω +
            2 * ‖∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • Matrix.toEuclideanLin S (G j ω)‖ ^ 2 := by
        have ha1 := norm_add_sq_real (∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • N j ω)
          (∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • Matrix.toEuclideanLin S (G j ω))
        have ha2 := norm_sub_sq_real (∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • N j ω)
          (∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • Matrix.toEuclideanLin S (G j ω))
        linarith [sq_nonneg ‖(∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • N j ω) -
          ∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • Matrix.toEuclideanLin S (G j ω)‖]
      have hdrift_le : ‖∑ j ∈ Finset.Ico (t - τ t m) t,
          ρ j • Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ≤ driftPart ω := by
        have htri : ‖∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • Matrix.toEuclideanLin S (G j ω)‖ ≤
            ∑ j ∈ Finset.Ico (t - τ t m) t, |ρ j| * ‖Matrix.toEuclideanLin S (G j ω)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs])
        have hnn := norm_nonneg
          (∑ j ∈ Finset.Ico (t - τ t m) t, ρ j • Matrix.toEuclideanLin S (G j ω))
        have hcs := (sq_le_sq' (by linarith) htri).trans
          (_root_.sq_sum_le_card_mul_sum_sq (s := Finset.Ico (t - τ t m) t)
            (f := fun j ↦ |ρ j| * ‖Matrix.toEuclideanLin S (G j ω)‖))
        have hcard : ((Finset.Ico (t - τ t m) t).card : ℝ) ≤ (D' : ℝ) := by
          exact_mod_cast (by rw [Nat.card_Ico]; have := (h5τ t m).1; have := (h5τ t m).2; omega :
            (Finset.Ico (t - τ t m) t).card ≤ D')
        have hsub : Finset.Ico (t - τ t m) t ⊆ Finset.Ico (t - D') t := by
          intro j hj; rw [Finset.mem_Ico] at hj ⊢
          exact ⟨le_trans (Nat.sub_le_sub_left (h5τ t m).2 t) hj.1, hj.2⟩
        have hsum_eq : ∑ j ∈ Finset.Ico (t - τ t m) t,
            (|ρ j| * ‖Matrix.toEuclideanLin S (G j ω)‖) ^ 2 =
            ∑ j ∈ Finset.Ico (t - τ t m) t,
              (ρ j) ^ 2 * ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_abs]
        have hsum_le : ∑ j ∈ Finset.Ico (t - τ t m) t,
            (|ρ j| * ‖Matrix.toEuclideanLin S (G j ω)‖) ^ 2 ≤
            ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 * ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 := by
          rw [hsum_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        refine hcs.trans (mul_le_mul hcard hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Nat.cast_nonneg _))
      nlinarith [sq_nonneg η]
    have hloc_le : ‖locVec ω‖ ^ 2 ≤ η ^ 2 * locPart ω := by
      dsimp only [locVec]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
      have htri : ‖∑ j ∈ Finset.range b,
          Matrix.toEuclideanLin
            (if j < a b then writeMask t m j ω else readMask t m b (j - a b) ω)
            (gradient (fComp (idx t m j ω)) (uRead m j ω))‖ ≤
          ∑ j ∈ Finset.range b, ‖gradient (fComp (idx t m j ω)) (uRead m j ω)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          split_ifs
          · exact (h3bin t m j ω).norm_toEuclideanLin_le _
          · exact (h5bin t m b (j - a b) ω).norm_toEuclideanLin_le _)
      have hnn := norm_nonneg (∑ j ∈ Finset.range b,
          Matrix.toEuclideanLin
            (if j < a b then writeMask t m j ω else readMask t m b (j - a b) ω)
            (gradient (fComp (idx t m j ω)) (uRead m j ω)))
      exact (sq_le_sq' (by linarith) htri).trans
        (_root_.sq_sum_le_card_mul_sum_sq.trans_eq (by simp [locPart]))
    have hsum2 : 2 * ‖vSeq t ω - vSeq (t - τ t m) ω‖ ^ 2 + 2 * ‖locVec ω‖ ^ 2 ≤
        2 * (2 * η ^ 2 * noisePart ω + 2 * η ^ 2 * driftPart ω) + 2 * η ^ 2 * locPart ω :=
      add_le_add (mul_le_mul_of_nonneg_left hsq2 zero_le_two)
        ((mul_le_mul_of_nonneg_left hloc_le zero_le_two).trans_eq (mul_assoc _ _ _).symm)
    exact herr_le.trans (mul_le_mul_of_nonneg_left (hsq1.trans hsum2) (sq_nonneg L))
  have hk1 : Integrable (fun ω ↦ 2 * η ^ 2 * noisePart ω) μ := hnoise_int.const_mul _
  have hk2 : Integrable (fun ω ↦ 2 * η ^ 2 * driftPart ω) μ := hdriftP_int.const_mul _
  have hk12 : Integrable (fun ω ↦ 2 * η ^ 2 * noisePart ω + 2 * η ^ 2 * driftPart ω) μ :=
    hk1.add hk2
  have hk12' : Integrable (fun ω ↦ 2 * (2 * η ^ 2 * noisePart ω + 2 * η ^ 2 * driftPart ω)) μ :=
    hk12.const_mul _
  have hk3 : Integrable (fun ω ↦ 2 * η ^ 2 * locPart ω) μ := hlocP_int.const_mul _
  have hk123 : Integrable (fun ω ↦
      2 * (2 * η ^ 2 * noisePart ω + 2 * η ^ 2 * driftPart ω) + 2 * η ^ 2 * locPart ω) μ :=
    hk12'.add hk3
  have hint_err : ∫ ω, errTerm ω ∂μ ≤ L ^ 2 * (2 * (2 * η ^ 2 * ∫ ω, noisePart ω ∂μ +
      2 * η ^ 2 * ∫ ω, driftPart ω ∂μ) + 2 * η ^ 2 * ∫ ω, locPart ω ∂μ) := by
    refine (integral_mono herr_int (hk123.const_mul _) hpw_err).trans_eq ?_
    have hn_c : ∫ ω, 2 * η ^ 2 * noisePart ω ∂μ = 2 * η ^ 2 * ∫ ω, noisePart ω ∂μ :=
      integral_const_mul _ _
    have hd_c : ∫ ω, 2 * η ^ 2 * driftPart ω ∂μ = 2 * η ^ 2 * ∫ ω, driftPart ω ∂μ :=
      integral_const_mul _ _
    have hl_c : ∫ ω, 2 * η ^ 2 * locPart ω ∂μ = 2 * η ^ 2 * ∫ ω, locPart ω ∂μ :=
      integral_const_mul _ _
    rw [integral_const_mul, integral_add hk12' hk3, integral_const_mul, integral_add hk1 hk2,
      hn_c, hd_c, hl_c]
  have hσα : 0 ≤ σ ^ 2 + (1 - α) * V ^ 2 := by
    have : 0 ≤ 1 - α := sub_nonneg.mpr hα1; positivity
  have hn1 : ∫ ω, noisePart ω ∂μ ≤ MB * (σ ^ 2 + (1 - α) * V ^ 2) *
      ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 := by
    refine (integral_staleNoiseSum_norm_sq_le ρ η v₀ h2 h3 h4 h5 h6 hα1 (t - τ t m) t).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun _ _ _ ↦ sq_nonneg _) (mul_nonneg hMB_pos.le hσα))
    intro j hj; rw [Finset.mem_Ico] at hj ⊢
    exact ⟨le_trans (Nat.sub_le_sub_left (h5τ t m).2 t) hj.1, hj.2⟩
  have hn2 : ∫ ω, driftPart ω ∂μ = (D' : ℝ) * ∑ j ∈ Finset.Ico (t - D') t,
      (ρ j) ^ 2 * ∫ ω, ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ∂μ := by
    dsimp only [driftPart]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hdriftj_int j]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hn3 : ∫ ω, locPart ω ∂μ ≤ (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) * V ^ 2 := by
    dsimp only [locPart]
    rw [integral_const_mul, integral_finsetSum _ hlocj_int]
    have hsum_j : ∑ j ∈ Finset.range b,
        ∫ ω, ‖gradient (fComp (idx t m j ω)) (uRead m j ω)‖ ^ 2 ∂μ ≤
        ∑ j ∈ Finset.range b, μRate ^ (b - j) * V ^ 2 :=
      Finset.sum_le_sum fun j hj ↦
        integral_norm_stochGrad_sq_le_pow_mul_sq ρ η v₀ h3 h4 h5 h6 hSmoothComp hη hμ hden
          hstep t m (Finset.mem_range.mp hj) hbB.le
    have hle1 : (b : ℝ) * ∑ j ∈ Finset.range b,
        ∫ ω, ‖gradient (fComp (idx t m j ω)) (uRead m j ω)‖ ^ 2 ∂μ ≤
        (b : ℝ) * ((∑ j ∈ Finset.range b, μRate ^ (b - j)) * V ^ 2) := by
      rw [Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left hsum_j (Nat.cast_nonneg _)
    rw [geom_sum_sub_eq μRate hμ b] at hle1; linarith
  have hcomb : 2 * (2 * η ^ 2 * ∫ ω, noisePart ω ∂μ + 2 * η ^ 2 * ∫ ω, driftPart ω ∂μ) +
      2 * η ^ 2 * ∫ ω, locPart ω ∂μ ≤
      2 * (2 * η ^ 2 * MB * (σ ^ 2 + (1 - α) * V ^ 2) *
          ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 +
        2 * η ^ 2 * (D' : ℝ) * ∑ j ∈ Finset.Ico (t - D') t,
          (ρ j) ^ 2 * ∫ ω, ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ∂μ) +
        2 * η ^ 2 * (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) * V ^ 2 := by
    have h2η : 0 ≤ 2 * η ^ 2 := by positivity
    nlinarith [hn1, hn2, hn3]
  exact hint_err.trans (mul_le_mul_of_nonneg_left hcomb (sq_nonneg L))

private lemma dpsgd_drift_gap_bound (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (hM : 0 < M) (hB : 0 < tildeB)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 ≤ η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate) (t : ℕ) :
    ∫ ω, ‖gradient f (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω) -
        ((M : ℝ) * tildeB)⁻¹ •
          dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω‖ ^ 2 ∂μ ≤
      (L ^ 2 / ((M : ℝ) * tildeB)) *
        (2 * ((M : ℝ) * tildeB) * 2 * η ^ 2 * ((M : ℝ) * tildeB) *
            (σ ^ 2 + (1 - α) * V ^ 2) * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 +
         2 * ((M : ℝ) * tildeB) * 2 * η ^ 2 * (D' : ℝ) * ∑ j ∈ Finset.Ico (t - D') t,
           (ρ j) ^ 2 * ∫ ω, ‖Matrix.toEuclideanLin S
             (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ j ω)‖ ^ 2 ∂μ +
         2 * (M : ℝ) * η ^ 2 * V ^ 2 *
           ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, hV0, _, _, _, _, _⟩
  let vSeq := dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀
  let G := fun s ↦ dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ s
  let MB : ℝ := (M : ℝ) * (tildeB : ℝ)
  have hMB_pos : 0 < MB := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hB)
  let uRead := dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t
  let errTerm : Fin M → ℕ → Ω → ℝ := fun m b ω ↦
    ‖gradient f (vSeq t ω) - gradient f (uRead m b ω)‖ ^ 2
  have hgrad_v_mΩ : Measurable[mΩ] (fun ω ↦ gradient f (vSeq t ω)) :=
    (continuous_grad_of_a4 h4).measurable.comp
      ((measurable_dpsgdMasterSeq ρ η v₀ h3 h4 h5 h6 t).mono (ℱ.le _) le_rfl)
  have hGt_mΩ : Measurable[mΩ] (G t) :=
    (measurable_dpsgdDriftSum ρ η v₀ h3 h4 h5 h6 t).mono (ℱ.le _) le_rfl
  have hdrift_int : Integrable (fun ω ↦ ‖gradient f (vSeq t ω) - MB⁻¹ • G t ω‖ ^ 2) μ :=
    integrable_sq_of_bdd μ (hgrad_v_mΩ.sub (hGt_mΩ.const_smul MB⁻¹))
      (C := V + MB⁻¹ * (MB * V)) fun ω ↦ (norm_sub_le _ _).trans <| by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hMB_pos.le)]
        exact add_le_add (h4.norm_gradient_le _)
          (mul_le_mul_of_nonneg_left (norm_dpsgdDriftSum_le ρ η v₀ h4 t ω)
            (inv_nonneg.mpr hMB_pos.le))
  have herr_int : ∀ m : Fin M, ∀ b < tildeB, Integrable (errTerm m b) μ := fun m b hb ↦ by
    have hm : Measurable[mΩ] (fun ω ↦ gradient f (vSeq t ω) - gradient f (uRead m b ω)) :=
      hgrad_v_mΩ.sub ((continuous_grad_of_a4 h4).measurable.comp
        ((measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hb.le).mono (ℱ.le _) le_rfl))
    exact integrable_sq_of_bdd μ hm (C := 2 * V) fun ω ↦
      (norm_sub_le _ _).trans <| by
        linarith [h4.norm_gradient_le (vSeq t ω), h4.norm_gradient_le (uRead m b ω)]
  have hcs_avg : ∀ ω, ‖gradient f (vSeq t ω) - MB⁻¹ • G t ω‖ ^ 2 ≤
      MB⁻¹ * ∑ m : Fin M, ∑ b ∈ Finset.range tildeB, errTerm m b ω := fun ω ↦ by
    have hdiff_eq : gradient f (vSeq t ω) - MB⁻¹ • G t ω =
        MB⁻¹ • ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
          (gradient f (vSeq t ω) - gradient f (uRead m b ω)) := by
      simp_rw [Finset.sum_sub_distrib]
      have hconst : ∑ _m : Fin M, ∑ _b ∈ Finset.range tildeB, gradient f (vSeq t ω) =
          MB • gradient f (vSeq t ω) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Nat.cast_mul, MB]
      rw [hconst, smul_sub, smul_smul, inv_mul_cancel₀ hMB_pos.ne', one_smul]
      dsimp only [G, uRead]; rw [dpsgdDriftSum_apply]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hMB_pos.le), mul_pow,
      ← Finset.sum_product']
    have hcard : (((Finset.univ : Finset (Fin M)) ×ˢ Finset.range tildeB).card : ℝ) = MB := by
      simp [MB]
    have hnorm_tri : ‖∑ p ∈ Finset.univ ×ˢ Finset.range tildeB,
        (gradient f (vSeq t ω) - gradient f (uRead p.1 p.2 ω))‖ ≤
        ∑ p ∈ Finset.univ ×ˢ Finset.range tildeB,
          ‖gradient f (vSeq t ω) - gradient f (uRead p.1 p.2 ω)‖ := norm_sum_le _ _
    have hsq : ‖∑ p ∈ Finset.univ ×ˢ Finset.range tildeB,
        (gradient f (vSeq t ω) - gradient f (uRead p.1 p.2 ω))‖ ^ 2 ≤
        MB * ∑ p ∈ Finset.univ ×ˢ Finset.range tildeB, errTerm p.1 p.2 ω :=
      (sq_le_sq' (by linarith [norm_nonneg (∑ p ∈ Finset.univ ×ˢ Finset.range tildeB,
        (gradient f (vSeq t ω) - gradient f (uRead p.1 p.2 ω)))]) hnorm_tri).trans
        (_root_.sq_sum_le_card_mul_sum_sq.trans_eq (by rw [hcard]))
    have hrhs : MB⁻¹ * ∑ m : Fin M, ∑ b ∈ Finset.range tildeB, errTerm m b ω =
        MB⁻¹ * ∑ p ∈ Finset.univ ×ˢ Finset.range tildeB, errTerm p.1 p.2 ω := by
      congr 1
      exact (Finset.sum_product' (Finset.univ : Finset (Fin M)) (Finset.range tildeB)
        fun m b ↦ errTerm m b ω).symm
    rw [hrhs]
    calc
      (MB⁻¹) ^ 2 * ‖∑ p ∈ Finset.univ ×ˢ Finset.range tildeB,
          (gradient f (vSeq t ω) - gradient f (uRead p.1 p.2 ω))‖ ^ 2
          ≤ (MB⁻¹) ^ 2 * (MB * ∑ p ∈ Finset.univ ×ˢ Finset.range tildeB, errTerm p.1 p.2 ω) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = MB⁻¹ * ∑ p ∈ Finset.univ ×ˢ Finset.range tildeB, errTerm p.1 p.2 ω := by
        field_simp [hMB_pos.ne']
  have hsum_m_int : ∀ m : Fin M,
      Integrable (fun ω ↦ ∑ b ∈ Finset.range tildeB, errTerm m b ω) μ := fun m ↦
    (integrable_sum_pi μ (Finset.range tildeB) fun b hb ↦
      herr_int m b (Finset.mem_range.mp hb)).congr (Eventually.of_forall fun _ ↦ by simp)
  have hsum_err_int : Integrable (fun ω ↦ MB⁻¹ *
      ∑ m : Fin M, ∑ b ∈ Finset.range tildeB, errTerm m b ω) μ :=
    ((integrable_sum_pi μ Finset.univ fun m _ ↦ hsum_m_int m).congr
      (Eventually.of_forall fun _ ↦ by simp)).const_mul MB⁻¹
  have hint_cs : ∫ ω, ‖gradient f (vSeq t ω) - MB⁻¹ • G t ω‖ ^ 2 ∂μ ≤
      MB⁻¹ * ∑ m : Fin M, ∑ b ∈ Finset.range tildeB, ∫ ω, errTerm m b ω ∂μ :=
    (integral_mono hdrift_int hsum_err_int hcs_avg).trans_eq <| by
      rw [integral_const_mul,
        integral_finsetSum (Finset.univ : Finset (Fin M)) fun m _ ↦ hsum_m_int m]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      exact integral_finsetSum (Finset.range tildeB) fun b hb ↦
        herr_int m b (Finset.mem_range.mp hb)
  let C₁ : ℝ := 2 * (2 * η ^ 2 * MB * (σ ^ 2 + (1 - α) * V ^ 2) *
      ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 +
    2 * η ^ 2 * (D' : ℝ) * ∑ j ∈ Finset.Ico (t - D') t,
      (ρ j) ^ 2 * ∫ ω, ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ∂μ)
  let SB : ℝ := ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))
  have hinner_m : ∀ m : Fin M, ∑ b ∈ Finset.range tildeB, ∫ ω, errTerm m b ω ∂μ ≤
      L ^ 2 * ((tildeB : ℝ) * C₁ + 2 * η ^ 2 * V ^ 2 * SB) := fun m ↦ by
    refine (Finset.sum_le_sum fun b hb ↦ dpsgd_errTerm_bound ρ η v₀ hM hB h1 h2 h3 h4 h5 h6
      hSmoothComp hα1 hη hμ hden hstep t m (Finset.mem_range.mp hb)).trans_eq ?_
    change ∑ b ∈ Finset.range tildeB, L ^ 2 * (C₁ +
        2 * η ^ 2 * (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) * V ^ 2) = _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    congr 1; congr 1
    dsimp only [SB]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hsum_err_le : ∑ m : Fin M, ∑ b ∈ Finset.range tildeB, ∫ ω, errTerm m b ω ∂μ ≤
      L ^ 2 * (2 * MB * 2 * η ^ 2 * MB * (σ ^ 2 + (1 - α) * V ^ 2) *
          ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 +
        2 * MB * 2 * η ^ 2 * (D' : ℝ) * ∑ j ∈ Finset.Ico (t - D') t,
          (ρ j) ^ 2 * ∫ ω, ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ∂μ +
        2 * (M : ℝ) * η ^ 2 * V ^ 2 * SB) := by
    refine (Finset.sum_le_sum fun m _ ↦ hinner_m m).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [C₁, MB, SB]; ring
  have hmul_err := mul_le_mul_of_nonneg_left hsum_err_le (inv_nonneg.mpr hMB_pos.le)
  refine hint_cs.trans (hmul_err.trans_eq ?_)
  dsimp only [MB, SB]
  ring

private lemma dpsgd_one_step_descent_of_noise (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (hM : 0 < M) (hB : 0 < tildeB) (hρ : ∀ s, 0 ≤ ρ s)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 ≤ η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate) (t : ℕ) {C_N : ℝ}
    (hN : ∫ ω, ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ^ 2 ∂μ ≤
      (M : ℝ) * (tildeB : ℝ) * C_N) :
    ∫ ω, f (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω) ∂μ -
        ∫ ω, f (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω) ∂μ ≤
      -((M : ℝ) * tildeB * η * ρ t * α / 2) *
          ∫ ω, ‖gradient f
            (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ +
        (L * η ^ 2 * (ρ t) ^ 2 - η * ρ t / (2 * (M : ℝ) * tildeB)) *
          ∫ ω, ‖Matrix.toEuclideanLin S
            (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ +
        2 * (M : ℝ) * tildeB * η ^ 3 * ρ t * L ^ 2 * (D' : ℝ) *
          ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 *
            ∫ ω, ‖Matrix.toEuclideanLin S
              (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ j ω)‖ ^ 2 ∂μ +
        (M : ℝ) * η ^ 3 * ρ t * L ^ 2 * V ^ 2 *
          ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) +
        2 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 3 * ρ t * L ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
          ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 +
        L * η ^ 2 * (ρ t) ^ 2 * (M : ℝ) * tildeB * C_N := by
  rcases assumption1Smooth_iff.mp h1 with ⟨hL0, _⟩
  let MB : ℝ := (M : ℝ) * (tildeB : ℝ)
  have hMB_pos : 0 < MB := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hB)
  have hint_pw := dpsgd_one_step_expectation ρ η v₀ hM hB hρ h1 h2 h3 h4 h5 h6 hη t
  have hdrift_bound := dpsgd_drift_gap_bound ρ η v₀ hM hB h1 h2 h3 h4 h5 h6 hSmoothComp hα1 hη
    hμ hden hstep t
  have hρt := hρ t
  have hcoef_drift : 0 ≤ MB * η * ρ t / 2 := by positivity
  have hcoef_noise : 0 ≤ L * η ^ 2 * (ρ t) ^ 2 := by positivity
  have hcomb1 := mul_le_mul_of_nonneg_left hdrift_bound hcoef_drift
  have hcomb2 := mul_le_mul_of_nonneg_left hN hcoef_noise
  set S_G := ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 *
    ∫ ω, ‖Matrix.toEuclideanLin S
      (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ j ω)‖ ^ 2 ∂μ
  set S_b := ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))
  set S_rho := ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2
  have halg1 : (MB * η * ρ t / 2) * ((L ^ 2 / MB) *
      (2 * MB * 2 * η ^ 2 * MB * (σ ^ 2 + (1 - α) * V ^ 2) * S_rho +
        2 * MB * 2 * η ^ 2 * (D' : ℝ) * S_G +
        2 * (M : ℝ) * η ^ 2 * V ^ 2 * S_b)) =
      2 * (M : ℝ) * tildeB * η ^ 3 * ρ t * L ^ 2 * (D' : ℝ) * S_G +
      (M : ℝ) * η ^ 3 * ρ t * L ^ 2 * V ^ 2 * S_b +
      2 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 3 * ρ t * L ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
        S_rho := by
    dsimp only [MB]; field_simp [hMB_pos.ne']; ring
  have hcomb1' := hcomb1.trans_eq halg1
  have hcomb2' : L * η ^ 2 * (ρ t) ^ 2 *
      ∫ ω, ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ^ 2 ∂μ ≤
      L * η ^ 2 * (ρ t) ^ 2 * (M : ℝ) * tildeB * C_N := by
    simpa only [mul_assoc] using hcomb2
  linarith

/-- **Repaired one-step Lyapunov descent inequality** (`DPSGD_main.tex`, Section 6,
Eqs. `\label{proof_1}`–`\label{proof_11}`). -/
theorem dpsgd_one_step_descent (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (hM : 0 < M) (hB : 0 < tildeB) (hρ : ∀ s, 0 ≤ ρ s)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 ≤ η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate) (t : ℕ) :
    ∫ ω, f (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω) ∂μ -
        ∫ ω, f (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω) ∂μ ≤
      -((M : ℝ) * tildeB * η * ρ t * α / 2) *
          ∫ ω, ‖gradient f
            (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ +
        (L * η ^ 2 * (ρ t) ^ 2 - η * ρ t / (2 * (M : ℝ) * tildeB)) *
          ∫ ω, ‖Matrix.toEuclideanLin S
            (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ +
        2 * (M : ℝ) * tildeB * η ^ 3 * ρ t * L ^ 2 * (D' : ℝ) *
          ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 *
            ∫ ω, ‖Matrix.toEuclideanLin S
              (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ j ω)‖ ^ 2 ∂μ +
        (M : ℝ) * η ^ 3 * ρ t * L ^ 2 * V ^ 2 *
          ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) +
        2 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 3 * ρ t * L ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
          ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 +
        L * η ^ 2 * (ρ t) ^ 2 * (M : ℝ) * tildeB * V ^ 2 :=
  dpsgd_one_step_descent_of_noise ρ η v₀ hM hB hρ h1 h2 h3 h4 h5 h6 hSmoothComp hα1 hη hμ hden
    hstep t (integral_dpsgdNoiseSum_norm_sq_le ρ η v₀ h2 h3 h4 h5 h6 t)

private lemma sum_range_mul_sum_Ico_le {f g : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) (hg : ∀ j, 0 ≤ g j)
    (T D' : ℕ) :
    ∑ t ∈ Finset.range T, f t * ∑ j ∈ Finset.Ico (t - D') t, g j ≤
      ∑ j ∈ Finset.range T, g j * ∑ k ∈ Finset.Icc 1 D', f (j + k) := by
  classical
  have hlhs : ∑ t ∈ Finset.range T, f t * ∑ j ∈ Finset.Ico (t - D') t, g j =
      ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range T,
        if t - D' ≤ j ∧ j < t then f t * g j else 0 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ h) (fun j hj ↦ ?_)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_Ico] at hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hj.2.trans (Finset.mem_range.mp ht)), hj⟩
    · exact ⟨j, Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2, rfl⟩
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hinner : ∑ t ∈ Finset.range T, (if t - D' ≤ j ∧ j < t then f t * g j else 0) =
      g j * ∑ t ∈ (Finset.range T).filter (fun t ↦ t - D' ≤ j ∧ j < t), f t := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner]
  refine mul_le_mul_of_nonneg_left ?_ (hg j)
  have hsub : (Finset.range T).filter (fun t ↦ t - D' ≤ j ∧ j < t) ⊆
      (Finset.Icc 1 D').image (fun k ↦ j + k) := by
    intro t ht; rw [Finset.mem_filter] at ht; rcases ht.2 with ⟨h1, h2⟩
    refine Finset.mem_image.mpr ⟨t - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _).trans ?_
  rw [Finset.sum_image]
  intro a _ b _ hab; dsimp only at hab; omega

private lemma dpsgd_weighted_grad_sum_bound_of_noise (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hρ : ∀ t, 0 ≤ ρ t)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 < η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate)
    (hstab : ∀ t < T,
      2 * L * (M : ℝ) * tildeB * η * ρ t +
        4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) *
          ∑ k ∈ Finset.Icc 1 D', ρ (t + k) ≤ 1)
    {C_N : ℝ}
    (hN : ∀ t : ℕ,
      ∫ ω, ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ^ 2 ∂μ ≤
        (M : ℝ) * (tildeB : ℝ) * C_N) :
    ∑ t ∈ Finset.range T, ρ t *
        ∫ ω, ‖gradient f
          (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ ≤
      2 * (f v₀ - f vStar) / ((M : ℝ) * tildeB * η * α) +
        (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α)) *
          ∑ t ∈ Finset.range T, ρ t *
            (V ^ 2 * ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) +
              2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
                ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2) +
        (2 * L * η * C_N / α) * ∑ t ∈ Finset.range T, (ρ t) ^ 2 := by
  rcases assumption1Smooth_iff.mp h1 with ⟨hL0, hLsmooth⟩
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, _, _, _, hα0, _⟩
  let vSeq := dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀
  let G := fun s ↦ dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ s
  let MB : ℝ := (M : ℝ) * (tildeB : ℝ)
  have hMB_pos : 0 < MB := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hB)
  have hvT_int : Integrable (fun ω ↦ f (vSeq T ω)) μ :=
    integrable_comp_of_measurable_of_bdd hLsmooth.continuous
      ((measurable_dpsgdMasterSeq ρ η v₀ h3 h4 h5 h6 T).mono (ℱ.le _) le_rfl)
      (exists_norm_dpsgdMasterSeq_le ρ η a τ readMask idx v₀ h3 h4 T)
  have hv0_int : ∫ ω, f (vSeq 0 ω) ∂μ = f v₀ := by
    simp only [vSeq, dpsgdMasterSeq_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hf_min : f vStar ≤ ∫ ω, f (vSeq T ω) ∂μ := by
    have hconst : ∫ _ : Ω, f vStar ∂μ = f vStar := by simp
    rw [← hconst]
    exact integral_mono (integrable_const _) hvT_int fun ω ↦ hmin (Set.mem_univ _)
  have htele : ∫ ω, f (vSeq T ω) ∂μ - f v₀ =
      ∑ t ∈ Finset.range T, (∫ ω, f (vSeq (t + 1) ω) ∂μ - ∫ ω, f (vSeq t ω) ∂μ) := by
    rw [← hv0_int, Finset.sum_range_sub (fun t ↦ ∫ ω, f (vSeq t ω) ∂μ) T]
  have hsum_step : ∑ t ∈ Finset.range T,
      (∫ ω, f (vSeq (t + 1) ω) ∂μ - ∫ ω, f (vSeq t ω) ∂μ) ≤
      -(MB * η * α / 2) * ∑ t ∈ Finset.range T, ρ t *
          ∫ ω, ‖gradient f (vSeq t ω)‖ ^ 2 ∂μ +
        ∑ t ∈ Finset.range T, (L * η ^ 2 * (ρ t) ^ 2 - η * ρ t / (2 * MB)) *
          ∫ ω, ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 ∂μ +
        2 * MB * η ^ 3 * L ^ 2 * (D' : ℝ) * ∑ t ∈ Finset.range T, ρ t *
          ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 *
            ∫ ω, ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ∂μ +
        (M : ℝ) * η ^ 3 * L ^ 2 * V ^ 2 *
          (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) *
          ∑ t ∈ Finset.range T, ρ t +
        2 * MB ^ 2 * η ^ 3 * L ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
          ∑ t ∈ Finset.range T, ρ t * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 +
        L * η ^ 2 * MB * C_N * ∑ t ∈ Finset.range T, (ρ t) ^ 2 := by
    refine (Finset.sum_le_sum fun t _ ↦ dpsgd_one_step_descent_of_noise ρ η v₀ hM hB hρ h1 h2 h3
      h4 h5 h6 hSmoothComp hα1 hη.le hμ hden hstep t (hN t)).trans_eq ?_
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [MB]; ring
            · refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [MB, G]; ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [MB]; ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [MB]; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [MB]; ring
  have hswap := sum_range_mul_sum_Ico_le (f := ρ)
    (g := fun j ↦ (ρ j) ^ 2 * ∫ ω, ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ∂μ)
    hρ (fun j ↦ mul_nonneg (sq_nonneg (ρ j))
      (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Matrix.toEuclideanLin S (G j ω)‖)) T D'
  have hdrift_cancel : ∑ t ∈ Finset.range T, (L * η ^ 2 * (ρ t) ^ 2 - η * ρ t / (2 * MB)) *
        ∫ ω, ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 ∂μ +
      2 * MB * η ^ 3 * L ^ 2 * (D' : ℝ) * ∑ t ∈ Finset.range T, ρ t *
        ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 *
          ∫ ω, ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ∂μ ≤ 0 := by
    have hmul_swap := mul_le_mul_of_nonneg_left hswap
      (by positivity : 0 ≤ 2 * MB * η ^ 3 * L ^ 2 * (D' : ℝ))
    have hcomb : ∑ t ∈ Finset.range T, (L * η ^ 2 * (ρ t) ^ 2 - η * ρ t / (2 * MB)) *
          ∫ ω, ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 ∂μ +
        2 * MB * η ^ 3 * L ^ 2 * (D' : ℝ) * ∑ j ∈ Finset.range T,
          ((ρ j) ^ 2 * ∫ ω, ‖Matrix.toEuclideanLin S (G j ω)‖ ^ 2 ∂μ) *
            ∑ k ∈ Finset.Icc 1 D', ρ (j + k) =
        ∑ t ∈ Finset.range T, (η * ρ t / (2 * MB)) *
          (2 * L * MB * η * ρ t +
            4 * MB ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) * ∑ k ∈ Finset.Icc 1 D', ρ (t + k) - 1) *
          ∫ ω, ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 ∂μ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      field_simp [hMB_pos.ne']; ring
    have hnonpos : ∑ t ∈ Finset.range T, (η * ρ t / (2 * MB)) *
        (2 * L * MB * η * ρ t +
          4 * MB ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) * ∑ k ∈ Finset.Icc 1 D', ρ (t + k) - 1) *
        ∫ ω, ‖Matrix.toEuclideanLin S (G t ω)‖ ^ 2 ∂μ ≤ 0 := by
      refine Finset.sum_nonpos fun t ht ↦ ?_
      have ht_stab : 2 * L * MB * η * ρ t + 4 * MB ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) *
          ∑ k ∈ Finset.Icc 1 D', ρ (t + k) - 1 ≤ 0 := by
        refine sub_nonpos.mpr (le_trans (le_of_eq ?_) (hstab t (Finset.mem_range.mp ht)))
        dsimp only [MB]; ring
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg hη.le (hρ t)) (by positivity))
          ht_stab)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hden_pos : 0 < MB * η * α / 2 := by positivity
  have hweighted : (MB * η * α / 2) * ∑ t ∈ Finset.range T, ρ t *
      ∫ ω, ‖gradient f (vSeq t ω)‖ ^ 2 ∂μ ≤
      (f v₀ - f vStar) +
        (M : ℝ) * η ^ 3 * L ^ 2 * V ^ 2 *
          (∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) *
          ∑ t ∈ Finset.range T, ρ t +
        2 * MB ^ 2 * η ^ 3 * L ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
          ∑ t ∈ Finset.range T, ρ t * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 +
        L * η ^ 2 * MB * C_N * ∑ t ∈ Finset.range T, (ρ t) ^ 2 := by
    linarith [htele, hsum_step, hdrift_cancel, hf_min]
  have hdiv := (le_div_iff₀' hden_pos).mpr hweighted
  refine hdiv.trans_eq ?_
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hBne : (tildeB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hsplit : (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α)) * ∑ t ∈ Finset.range T, ρ t *
        (V ^ 2 * ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) +
          2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
            ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2) =
      (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α)) *
          (V ^ 2 * ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))) *
          ∑ t ∈ Finset.range T, ρ t +
        (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α)) *
          (2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2)) *
          ∑ t ∈ Finset.range T, ρ t * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 := by
    set SB' := ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))
    set C₂ := 2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2)
    have hrew : ∑ t ∈ Finset.range T, ρ t *
          (V ^ 2 * SB' + C₂ * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2) =
        (V ^ 2 * SB') * ∑ t ∈ Finset.range T, ρ t +
          C₂ * ∑ t ∈ Finset.range T, ρ t * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 := by
      calc ∑ t ∈ Finset.range T, ρ t *
              (V ^ 2 * SB' + C₂ * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2)
          = ∑ t ∈ Finset.range T,
              ((V ^ 2 * SB') * ρ t +
                C₂ * (ρ t * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2)) :=
            Finset.sum_congr rfl fun t _ ↦ by ring
        _ = (V ^ 2 * SB') * ∑ t ∈ Finset.range T, ρ t +
              C₂ * ∑ t ∈ Finset.range T, ρ t * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrew]; ring
  rw [hsplit]
  set SB := ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))
  set Sρ := ∑ t ∈ Finset.range T, ρ t
  set Sρj := ∑ t ∈ Finset.range T, ρ t * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2
  set Sρ2 := ∑ t ∈ Finset.range T, (ρ t) ^ 2
  dsimp only [MB]
  field_simp [hMne, hBne, hη.ne', hα0.ne']
  ring

/-- **Repaired Theorem 1 (weighted sum form)** (`DPSGD_main.tex`, Section 3.3, lines 324–339, and
Section 6, Eqs. `\label{proof_12}`–`\label{proof_14}`): under Assumptions 1–6, componentwise
$L$-smoothness, $\alpha \le 1$, $\mu > 1$ satisfying Lemma 1, and the per-round stability condition
$2 L M \tilde B \eta \rho_t + 4 M^2 \tilde B^2 \eta^2 L^2 \rho_t D' \sum_{k=1}^{D'} \rho_{t+k}
\le 1$, the $\rho_t$-weighted sum of expected squared gradient norms satisfies the repaired ergodic
descent bound. -/
theorem dpsgd_weighted_grad_sum_bound (ρ : ℕ → ℝ) (η : ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hρ : ∀ t, 0 ≤ ρ t)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 < η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate)
    (hstab : ∀ t < T,
      2 * L * (M : ℝ) * tildeB * η * ρ t +
        4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) *
          ∑ k ∈ Finset.Icc 1 D', ρ (t + k) ≤ 1) :
    ∑ t ∈ Finset.range T, ρ t *
        ∫ ω, ‖gradient f
          (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ ≤
      2 * (f v₀ - f vStar) / ((M : ℝ) * tildeB * η * α) +
        (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α)) *
          ∑ t ∈ Finset.range T, ρ t *
            (V ^ 2 * ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) +
              2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
                ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2) +
        (2 * L * η * V ^ 2 / α) * ∑ t ∈ Finset.range T, (ρ t) ^ 2 :=
  dpsgd_weighted_grad_sum_bound_of_noise ρ η v₀ vStar T hM hB hρ hmin h1 h2 h3 h4 h5 h6
    hSmoothComp hα1 hη hμ hden hstep hstab fun t ↦
      integral_dpsgdNoiseSum_norm_sq_le ρ η v₀ h2 h3 h4 h5 h6 t

private lemma dpsgd_ergodic_grad_bound_of_noise (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hρ : ∀ t, 0 ≤ ρ t)
    (hρ_sum : 0 < ∑ t ∈ Finset.range T, ρ t)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 < η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate)
    (hstab : ∀ t < T,
      2 * L * (M : ℝ) * tildeB * η * ρ t +
        4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) *
          ∑ k ∈ Finset.Icc 1 D', ρ (t + k) ≤ 1)
    {C_N : ℝ}
    (hN : ∀ t : ℕ,
      ∫ ω, ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ^ 2 ∂μ ≤
        (M : ℝ) * (tildeB : ℝ) * C_N) :
    (∑ t ∈ Finset.range T, ρ t)⁻¹ * ∑ t ∈ Finset.range T, ρ t *
        ∫ ω, ‖gradient f
          (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ ≤
      2 * (f v₀ - f vStar) / ((M : ℝ) * tildeB * η * α * ∑ t ∈ Finset.range T, ρ t) +
        (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α * ∑ t ∈ Finset.range T, ρ t)) *
          ∑ t ∈ Finset.range T, ρ t *
            (V ^ 2 * ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) +
              2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
                ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2) +
        (2 * L * η * C_N / (α * ∑ t ∈ Finset.range T, ρ t)) *
          ∑ t ∈ Finset.range T, (ρ t) ^ 2 := by
  have hw := dpsgd_weighted_grad_sum_bound_of_noise ρ η v₀ vStar T hM hB hρ hmin h1 h2 h3 h4 h5 h6
    hSmoothComp hα1 hη hμ hden hstep hstab hN
  have hmul := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hρ_sum.le)
  refine hmul.trans_eq ?_
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hBne : (tildeB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hαne := (assumption3MaskCondPosDef_iff.mp h3).2.2.2.2.1.ne'
  set Sρ := ∑ t ∈ Finset.range T, ρ t
  set SB := ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1))
  set Sρρ := ∑ t ∈ Finset.range T, ρ t * (V ^ 2 * SB +
    2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
      ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2)
  set Sρ2 := ∑ t ∈ Finset.range T, (ρ t) ^ 2
  change Sρ⁻¹ * (2 * (f v₀ - f vStar) / ((M : ℝ) * tildeB * η * α) +
      (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α)) * Sρρ +
      (2 * L * η * C_N / α) * Sρ2) =
    2 * (f v₀ - f vStar) / ((M : ℝ) * tildeB * η * α * Sρ) +
      (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α * Sρ)) * Sρρ +
      (2 * L * η * C_N / (α * Sρ)) * Sρ2
  field_simp [hρ_sum.ne', hMne, hBne, hη.ne', hαne]

/-- **Repaired Theorem 1 (normalized ergodic form)** (`DPSGD_main.tex`, Section 3.3,
lines 324–339). -/
theorem dpsgd_ergodic_grad_bound (ρ : ℕ → ℝ) (η : ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hρ : ∀ t, 0 ≤ ρ t)
    (hρ_sum : 0 < ∑ t ∈ Finset.range T, ρ t)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 < η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate)
    (hstab : ∀ t < T,
      2 * L * (M : ℝ) * tildeB * η * ρ t +
        4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) *
          ∑ k ∈ Finset.Icc 1 D', ρ (t + k) ≤ 1) :
    (∑ t ∈ Finset.range T, ρ t)⁻¹ * ∑ t ∈ Finset.range T, ρ t *
        ∫ ω, ‖gradient f
          (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ ≤
      2 * (f v₀ - f vStar) / ((M : ℝ) * tildeB * η * α * ∑ t ∈ Finset.range T, ρ t) +
        (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α * ∑ t ∈ Finset.range T, ρ t)) *
          ∑ t ∈ Finset.range T, ρ t *
            (V ^ 2 * ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) +
              2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
                ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2) +
        (2 * L * η * V ^ 2 / (α * ∑ t ∈ Finset.range T, ρ t)) *
          ∑ t ∈ Finset.range T, (ρ t) ^ 2 :=
  dpsgd_ergodic_grad_bound_of_noise ρ η v₀ vStar T hM hB hρ hρ_sum hmin h1 h2 h3 h4 h5 h6
    hSmoothComp hα1 hη hμ hden hstep hstab fun t ↦
      integral_dpsgdNoiseSum_norm_sq_le ρ η v₀ h2 h3 h4 h5 h6 t

/-- **Sharp variance-plus-mask Theorem 1** replacing the uniform noise-term bound $V^2$ by
$\sigma^2 + (1 - \alpha) V^2$ using `integral_dpsgdNoiseSum_norm_sq_le_var_add`. -/
theorem dpsgd_ergodic_grad_bound_var_add (ρ : ℕ → ℝ) (η : ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hB : 0 < tildeB) (hρ : ∀ t, 0 ≤ ρ t)
    (hρ_sum : 0 < ∑ t ∈ Finset.range T, ρ t)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hη : 0 < η) (hμ : 1 < μRate)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
    (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
      (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate)
    (hstab : ∀ t < T,
      2 * L * (M : ℝ) * tildeB * η * ρ t +
        4 * (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) *
          ∑ k ∈ Finset.Icc 1 D', ρ (t + k) ≤ 1) :
    (∑ t ∈ Finset.range T, ρ t)⁻¹ * ∑ t ∈ Finset.range T, ρ t *
        ∫ ω, ‖gradient f
          (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ ≤
      2 * (f v₀ - f vStar) / ((M : ℝ) * tildeB * η * α * ∑ t ∈ Finset.range T, ρ t) +
        (2 * η ^ 2 * L ^ 2 / ((tildeB : ℝ) * α * ∑ t ∈ Finset.range T, ρ t)) *
          ∑ t ∈ Finset.range T, ρ t *
            (V ^ 2 * ∑ b ∈ Finset.range tildeB, (b : ℝ) * (μRate * (μRate ^ b - 1) / (μRate - 1)) +
              2 * (M : ℝ) * (tildeB : ℝ) ^ 2 * (σ ^ 2 + (1 - α) * V ^ 2) *
                ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2) +
        (2 * L * η * (σ ^ 2 + (1 - α) * V ^ 2) / (α * ∑ t ∈ Finset.range T, ρ t)) *
          ∑ t ∈ Finset.range T, (ρ t) ^ 2 :=
  dpsgd_ergodic_grad_bound_of_noise ρ η v₀ vStar T hM hB hρ hρ_sum hmin h1 h2 h3 h4 h5 h6
    hSmoothComp hα1 hη hμ hden hstep hstab fun t ↦
      integral_dpsgdNoiseSum_norm_sq_le_var_add ρ η v₀ h2 h3 h4 h5 h6 hα1 t

end OneStepAndTheorem1

end Papers.arxiv_2210_02882
