module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of
   Training Deep Learning Classification Systems", arXiv:2210.01000 (v1),
   https://arxiv.org/abs/2210.01000. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2210_01000.ConcentrationAndCovering
public import Papers.arxiv_2210_01000.CrossEntropyLearning
public import Papers.arxiv_2210_01000.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sample Complexity Guarantees for Mutual Information Learning

Formalization of the weight-sharing single- and two-network mutual information learning objectives
and the empirical mutual information sample complexity bound from Section 6
(`\label{Sec:MILGuarantees}`, `\label{Sec:EmpiricalEstimationGuarantees}`) and Appendix A7
(`\label{Proof:SampleComplexity4EmpiricalEst}`) of Yi, Zhang, Chen, Liu, and Shao (2022),
*Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training Deep
Learning Classification Systems* (`arXiv:2210.01000v1`), proved under standard Lean axioms.

## Main declarations

- Variational cross-entropy form and Gibbs bounds (`\label{Eq:OrgnMIEstForm}`,
  `\label{Eq:TruthMI}`): `discEntropy_le_discCrossEntropy`,
  `condDiscEntropy_le_condDiscCrossEntropy`,
  `hybridMutualInfo_eq_discCrossEntropy_sub_condDiscCrossEntropy`,
  `hybridMutualInfo_eq_sInf_discCrossEntropy_sub`.
- Weight-shared single-network marginal and objectives (`\label{Eq:Q_Y_via_pX}`,
  `\label{Eq:Q_Y_via_hatpX}`, `\label{Eq:OrgnMIEstModApproxFormSig}`,
  `\label{Eq:OrgnMIEstModEmpriFormSig}`): `weightSharedPopMarginalY`,
  `weightSharedPopMarginalYDensity`, `weightSharedPopMarginalY_jointMeasure`,
  `weightSharedEmpMarginalY`, `weightSharedEmpMarginalY_eq_learnedMarginalY`,
  `weightSharedEmpMarginalY_eq_avg`, `approxMISingle`, `approxMISingle_eq_approxMI`,
  `popCrossEnt_weightShared_eq_sum`, `popCrossEnt_weightShared_jointMeasure_eq`,
  `empiricalMISingle`, `empiricalMISingle_eq_empiricalMI`, `empCrossEnt_weightShared_eq_sum`,
  `empiricalMISingleLoss`, `empiricalMISingleLoss_eq_milEmpiricalMI`,
  `empiricalMISingle_eq_empiricalMISingleLoss_oneHot`.
- Two-network parameterized mutual information objectives: `approxMI`, `approxMI_def`,
  `approxMI_apply`, `empiricalMI`, `empiricalMI_def`, `empiricalMI_apply`.
- Lipschitz perturbation bounds: `lipschitz_crossEnt_approx`, `lipschitz_condCrossEnt_approx`.
- Repaired sample complexity theorem: `sampleComplexity_empirical_mi`.
- Intended-domain non-vacuity witness: `exists_sampleComplexity_witness`.

## Source correspondence

In `00_MIC.tex` (`arXiv:2210.01000v1`):
- Section 6.1 (`\label{Eq:OrgnMIEstForm}`, `\label{Eq:TruthMI}`, `\label{Eq:Q_Y_via_pX}`,
  `\label{Eq:Q_Y_via_hatpX}`): `discEntropy_le_discCrossEntropy`,
  `condDiscEntropy_le_condDiscCrossEntropy`, `hybridMutualInfo_eq_sInf_discCrossEntropy_sub`,
  `weightSharedPopMarginalY`, `weightSharedPopMarginalYDensity`, `weightSharedEmpMarginalY`.
- Section 6.2 (`\label{Eq:OrgnMIEstModApproxFormSig}`, `\label{Eq:OrgnMIEstModEmpriFormSig}`):
  `approxMISingle`, `empiricalMISingle`, `empiricalMISingleLoss`.
- Section 6.2 (`\label{Eq:OrgnMIEstModApproxFormTwo}` & `\label{Eq:OrgnMIEstModEmpriFormTwo}`):
  `approxMI`, `empiricalMI`.
- Section 6.3 (`\label{Thm:SampleComplexity4EmpiricalEst}`) & Appendix A7
  (`\label{Proof:SampleComplexity4EmpiricalEst}`):
  `lipschitz_crossEnt_approx`, `lipschitz_condCrossEnt_approx`, `sampleComplexity_empirical_mi`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_01000

section SampleComplexity

/-- Parameterized population mutual information objective
$I_{\Gamma, \Theta} = \inf_{\gamma \in \Gamma} \mathbb{E}_\mu[-\log Q_Y(Y; \gamma)] -
\inf_{\theta \in \Theta} \mathbb{E}_\mu[-\log Q_{Y|X}(Y \mid X; \theta)]$. -/
def approxMI {n C m' m : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin m'))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) : ℝ :=
  (⨅ γ : Γ, popCrossEnt Q_Y μ γ.1) - (⨅ θ : Θ, popCondCrossEnt Q_YX μ θ.1)

/-- Definitional unfolding of `approxMI`. -/
theorem approxMI_def {n C m' m : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    approxMI Q_Y Q_YX = fun (Γ : Set (EuclideanSpace ℝ (Fin m')))
        (Θ : Set (EuclideanSpace ℝ (Fin m))) (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) ↦
      (⨅ γ : Γ, popCrossEnt Q_Y μ γ.1) - (⨅ θ : Θ, popCondCrossEnt Q_YX μ θ.1) := rfl

/-- Pointwise evaluation of `approxMI`. -/
@[simp, grind =]
theorem approxMI_apply {n C m' m : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin m'))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) :
    approxMI Q_Y Q_YX Γ Θ μ =
      (⨅ γ : Γ, popCrossEnt Q_Y μ γ.1) - (⨅ θ : Θ, popCondCrossEnt Q_YX μ θ.1) := rfl

/-- Parameterized empirical mutual information objective $I_{\Gamma, \Theta}^{(N)}$
defined as the difference between the empirical cross-entropy infima over $\Gamma$ and $\Theta$. -/
def empiricalMI {n C m' m N : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin m'))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) : ℝ :=
  (⨅ γ : Γ, empCrossEnt Q_Y S γ.1) - (⨅ θ : Θ, empCondCrossEnt Q_YX S θ.1)

/-- Definitional unfolding of `empiricalMI`. -/
theorem empiricalMI_def {n C m' m N : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    empiricalMI (N := N) Q_Y Q_YX = fun (Γ : Set (EuclideanSpace ℝ (Fin m')))
        (Θ : Set (EuclideanSpace ℝ (Fin m))) (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) ↦
      (⨅ γ : Γ, empCrossEnt Q_Y S γ.1) - (⨅ θ : Θ, empCondCrossEnt Q_YX S θ.1) := rfl

/-- Pointwise evaluation of `empiricalMI`. -/
@[simp, grind =]
theorem empiricalMI_apply {n C m' m N : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin m'))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    empiricalMI Q_Y Q_YX Γ Θ S =
      (⨅ γ : Γ, empCrossEnt Q_Y S γ.1) - (⨅ θ : Θ, empCondCrossEnt Q_YX S θ.1) := rfl

private lemma abs_log_sub_log_le_of_mem_Ici {P_sharp u v : ℝ} (hP : 0 < P_sharp)
    (hu : P_sharp ≤ u) (hv : P_sharp ≤ v) :
    |Real.log u - Real.log v| ≤ P_sharp⁻¹ * |u - v| := by
  have hderiv : ∀ y ∈ Set.Ici P_sharp, HasDerivWithinAt Real.log y⁻¹ (Set.Ici P_sharp) y :=
    fun y hy ↦ (Real.hasDerivAt_log (hP.trans_le hy).ne').hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Ici P_sharp, ‖y⁻¹‖ ≤ P_sharp⁻¹ := fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (hP.trans_le hy).le)]
    exact inv_anti₀ hP hy
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Ici P_sharp) hv hu
  simpa only [Real.norm_eq_abs] using hmv

private lemma lipschitz_log_loss_approx_aux {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]
    {N : ℕ} (hN : 1 ≤ N) {F : α → β → ℝ} {B : Set β}
    (hF_meas : ∀ b ∈ B, Measurable (fun p ↦ F p b))
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp)
    (hF_mem : ∀ p, ∀ b ∈ B, F p b ∈ Set.Icc P_sharp 1)
    {L : ℝ} (hF_lip : ∀ p, ∀ b₁ ∈ B, ∀ b₂ ∈ B, |F p b₁ - F p b₂| ≤ L * dist b₁ b₂)
    {μ : Measure α} [IsProbabilityMeasure μ] (S : Fin N → α)
    {b b₀ : β} (hb : b ∈ B) (hb₀ : b₀ ∈ B) :
    |(1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i) b) - ∫ p, -Real.log (F p b) ∂μ| ≤
      2 * L * dist b b₀ / P_sharp +
        |(1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i) b₀) - ∫ p, -Real.log (F p b₀) ∂μ| := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h_pt : ∀ p : α, |-Real.log (F p b) - -Real.log (F p b₀)| ≤ L * dist b b₀ / P_sharp :=
    fun p ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact (abs_log_sub_log_le_of_mem_Ici hP_pos (hF_mem p b hb).1 (hF_mem p b₀ hb₀).1).trans <|
        (mul_le_mul_of_nonneg_left (hF_lip p b hb b₀ hb₀) (inv_nonneg.2 hP_pos.le)).trans_eq
          (by ring)
  have h_emp :
      |(1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i) b) -
          (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i) b₀)| ≤
        L * dist b b₀ / P_sharp := by
    calc
      |(1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i) b) -
          (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i) b₀)|
        = (1 / (N : ℝ)) * |∑ i : Fin N, (-Real.log (F (S i) b) - -Real.log (F (S i) b₀))| := by
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
      _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |-Real.log (F (S i) b) - -Real.log (F (S i) b₀)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (L * dist b b₀ / P_sharp) := by
            gcongr with i; exact h_pt (S i)
      _ = L * dist b b₀ / P_sharp := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
  have h_int : ∀ b' ∈ B, Integrable (fun p : α ↦ -Real.log (F p b')) μ := fun b' hb' ↦
    Integrable.of_bound (hF_meas b' hb').log.neg.aestronglyMeasurable (-Real.log P_sharp)
      (ae_of_all μ fun p ↦ by
        obtain ⟨h1, h2⟩ := hF_mem p b' hb'
        have hn := Real.log_nonpos (hP_pos.trans_le h1).le h2
        rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.2 hn)]
        exact neg_le_neg (Real.log_le_log hP_pos h1))
  have h_pop : |∫ p, -Real.log (F p b) ∂μ - ∫ p, -Real.log (F p b₀) ∂μ| ≤
      L * dist b b₀ / P_sharp := by
    calc
      |∫ p, -Real.log (F p b) ∂μ - ∫ p, -Real.log (F p b₀) ∂μ|
        = |∫ p, (-Real.log (F p b) - -Real.log (F p b₀)) ∂μ| := by
            rw [← integral_sub (h_int b hb) (h_int b₀ hb₀)]
      _ ≤ ∫ p, |-Real.log (F p b) - -Real.log (F p b₀)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun p ↦ -Real.log (F p b) - -Real.log (F p b₀))
      _ ≤ ∫ _p : α, (L * dist b b₀ / P_sharp) ∂μ :=
            integral_mono ((h_int b hb).sub (h_int b₀ hb₀)).norm (integrable_const _)
              (fun p ↦ by simpa only [Real.norm_eq_abs] using h_pt p)
      _ = L * dist b b₀ / P_sharp := by simp
  set E1 := (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i) b)
  set E0 := (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i) b₀)
  set P1 := ∫ p, -Real.log (F p b) ∂μ
  set P0 := ∫ p, -Real.log (F p b₀) ∂μ
  calc
    |E1 - P1| = |(E1 - E0) + (E0 - P0) + (P0 - P1)| := by ring_nf
    _ ≤ |E1 - E0| + |E0 - P0| + |P0 - P1| := by grw [abs_add_le, abs_add_le]
    _ ≤ L * dist b b₀ / P_sharp + |E0 - P0| + L * dist b b₀ / P_sharp := by
        rw [abs_sub_comm P0 P1]; gcongr
    _ = 2 * L * dist b b₀ / P_sharp + |E0 - P0| := by ring

/-- Lipschitz perturbation bound for empirical and population marginal cross-entropy losses. -/
theorem lipschitz_crossEnt_approx {n C m' N : ℕ} (hN : 1 ≤ N)
    {Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ} {Γ : Set (EuclideanSpace ℝ (Fin m'))}
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp) (hQ_mem : ∀ y, ∀ γ ∈ Γ, Q_Y y γ ∈ Set.Icc P_sharp 1)
    {L_γ : ℝ} (hQ_lip : ∀ y, ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, |Q_Y y γ₁ - Q_Y y γ₂| ≤ L_γ * ‖γ₁ - γ₂‖)
    {μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)} [IsProbabilityMeasure μ]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    {γ γ₀ : EuclideanSpace ℝ (Fin m')} (hγ : γ ∈ Γ) (hγ₀ : γ₀ ∈ Γ) :
    |empCrossEnt Q_Y S γ - popCrossEnt Q_Y μ γ| ≤
      2 * L_γ * ‖γ - γ₀‖ / P_sharp + |empCrossEnt Q_Y S γ₀ - popCrossEnt Q_Y μ γ₀| := by
  simpa only [empCrossEnt_apply, popCrossEnt_apply, dist_eq_norm] using
    lipschitz_log_loss_approx_aux hN
      (F := fun (p : EuclideanSpace ℝ (Fin n) × Fin C) (γ' : EuclideanSpace ℝ (Fin m')) ↦
        Q_Y p.2 γ')
      (fun γ' _ ↦ (measurable_of_countable fun y : Fin C ↦ Q_Y y γ').comp measurable_snd)
      hP_pos (fun p γ' hγ' ↦ hQ_mem p.2 γ' hγ')
      (fun p γ₁ hγ₁ γ₂ hγ₂ ↦ by simpa only [dist_eq_norm] using hQ_lip p.2 γ₁ hγ₁ γ₂ hγ₂)
      S hγ hγ₀

/-- Lipschitz perturbation bound for empirical and population conditional cross-entropy losses. -/
theorem lipschitz_condCrossEnt_approx {n C m N : ℕ} (hN : 1 ≤ N)
    {Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hQ_meas : ∀ y, ∀ θ ∈ Θ, Measurable (fun x ↦ Q_YX y x θ))
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp) (hQ_mem : ∀ x y, ∀ θ ∈ Θ, Q_YX y x θ ∈ Set.Icc P_sharp 1)
    {L_θ : ℝ} (hQ_lip : ∀ x y, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |Q_YX y x θ₁ - Q_YX y x θ₂| ≤ L_θ * ‖θ₁ - θ₂‖)
    {μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)} [IsProbabilityMeasure μ]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    {θ θ₀ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (hθ₀ : θ₀ ∈ Θ) :
    |empCondCrossEnt Q_YX S θ - popCondCrossEnt Q_YX μ θ| ≤
      2 * L_θ * ‖θ - θ₀‖ / P_sharp + |empCondCrossEnt Q_YX S θ₀ - popCondCrossEnt Q_YX μ θ₀| := by
  simpa only [empCondCrossEnt_apply, popCondCrossEnt_apply, dist_eq_norm] using
    lipschitz_log_loss_approx_aux hN
      (F := fun (p : EuclideanSpace ℝ (Fin n) × Fin C) (θ' : EuclideanSpace ℝ (Fin m)) ↦
        Q_YX p.2 p.1 θ')
      (fun θ' hθ' ↦ measurable_uncurry_fin fun y ↦ hQ_meas y θ' hθ')
      hP_pos (fun p θ' hθ' ↦ hQ_mem p.1 p.2 θ' hθ')
      (fun p θ₁ hθ₁ θ₂ hθ₂ ↦ by simpa only [dist_eq_norm] using hQ_lip p.1 p.2 θ₁ hθ₁ θ₂ hθ₂)
      S hθ hθ₀

private lemma two_eq_four_rpow_half : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma two_mul_four_rpow_eq (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) * (4 : ℝ) ^ (1 / 2 + 1 / (k : ℝ)) = (4 : ℝ) ^ ((1 + (k : ℝ)) / k) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  nth_rw 1 [two_eq_four_rpow_half, ← Real.rpow_add (by positivity)]
  congr 1; field_simp; ring

private lemma norm_sub_le_covering_radius {k : ℕ} (hk : 1 ≤ k)
    {A : Set (EuclideanSpace ℝ (Fin k))} {M : ℝ} (hM : 0 < M) (hA : ∀ x ∈ A, ‖x‖ ≤ M)
    {x x₀ : EuclideanSpace ℝ (Fin k)} (hx : x ∈ A) (hx₀ : x₀ ∈ A) :
    ‖x - x₀‖ ≤ (4 : ℝ) ^ (1 / 2 + 1 / (k : ℝ)) * M * Real.sqrt k := by
  have h1 : ‖x - x₀‖ ≤ 2 * M :=
    (norm_sub_le x x₀).trans ((add_le_add (hA x hx) (hA x₀ hx₀)).trans_eq (by ring))
  have h2 : 2 ≤ (4 : ℝ) ^ (1 / 2 + 1 / (k : ℝ)) := by
    nth_rw 1 [two_eq_four_rpow_half]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right (one_div_nonneg.2 (Nat.cast_nonneg k)))
  have hk_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk_ge_one
  exact (h1.trans_eq (mul_one _).symm).trans (by gcongr)

/-- Sample complexity bound for estimating parameterized mutual information `approxMI` via its
empirical counterpart `empiricalMI` from `N` IID samples, assuming positivity of the effective
margin and using the `log(4 / ε)` union-bound threshold. -/
theorem sampleComplexity_empirical_mi {n C m' m N : ℕ}
    (hm' : 1 ≤ m') (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Γ : Set (EuclideanSpace ℝ (Fin m'))} {Θ : Set (EuclideanSpace ℝ (Fin m))}
    (hΓ_ne : Γ.Nonempty) (hΘ_ne : Θ.Nonempty)
    {M_γ M_θ : ℝ} (hM_γ_pos : 0 < M_γ) (hM_θ_pos : 0 < M_θ)
    (hΓ_bdd : ∀ γ ∈ Γ, ‖γ‖ ≤ M_γ) (hΘ_bdd : ∀ θ ∈ Θ, ‖θ‖ ≤ M_θ)
    {Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ}
    {Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hQ_YX_meas : ∀ y, ∀ θ ∈ Θ, Measurable (fun x ↦ Q_YX y x θ))
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp) (hP_le_one : P_sharp ≤ 1)
    (hQ_Y_mem : ∀ y, ∀ γ ∈ Γ, Q_Y y γ ∈ Set.Icc P_sharp 1)
    (hQ_YX_mem : ∀ x y, ∀ θ ∈ Θ, Q_YX y x θ ∈ Set.Icc P_sharp 1)
    {L_γ L_θ : ℝ} (hL_γ_pos : 0 < L_γ) (hL_θ_pos : 0 < L_θ)
    (hQ_Y_lip : ∀ y, ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, |Q_Y y γ₁ - Q_Y y γ₂| ≤ L_γ * ‖γ₁ - γ₂‖)
    (hQ_YX_lip : ∀ x y, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |Q_YX y x θ₁ - Q_YX y x θ₂| ≤ L_θ * ‖θ₁ - θ₂‖)
    {μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)} [IsProbabilityMeasure μ]
    {ε δ : ℝ} (hε_pos : 0 < ε)
    (hmargin_pos : 0 < δ * P_sharp -
      (4 : ℝ) ^ ((1 + (m' : ℝ)) / m') * L_γ * M_γ * Real.sqrt m' -
      (4 : ℝ) ^ ((1 + (m : ℝ)) / m) * L_θ * M_θ * Real.sqrt m)
    (hN_bound : 2 * Real.log (4 / ε) * (P_sharp * Real.log P_sharp) ^ 2 /
      (δ * P_sharp -
        (4 : ℝ) ^ ((1 + (m' : ℝ)) / m') * L_γ * M_γ * Real.sqrt m' -
        (4 : ℝ) ^ ((1 + (m : ℝ)) / m) * L_θ * M_θ * Real.sqrt m) ^ 2 ≤ (N : ℝ)) :
    1 - ε ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {S | |empiricalMI Q_Y Q_YX Γ Θ S - approxMI Q_Y Q_YX Γ Θ μ| ≤ δ} := by
  have : NeZero N := ⟨by omega⟩
  have : Nonempty Γ := hΓ_ne.to_subtype
  have : Nonempty Θ := hΘ_ne.to_subtype
  obtain ⟨γ₀, hγ₀⟩ := hΓ_ne
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
  let margin : ℝ := δ * P_sharp -
    (4 : ℝ) ^ ((1 + (m' : ℝ)) / m') * L_γ * M_γ * Real.sqrt m' -
    (4 : ℝ) ^ ((1 + (m : ℝ)) / m) * L_θ * M_θ * Real.sqrt m
  let r_γ : ℝ := (4 : ℝ) ^ (1 / 2 + 1 / (m' : ℝ)) * M_γ * Real.sqrt m'
  let r_θ : ℝ := (4 : ℝ) ^ (1 / 2 + 1 / (m : ℝ)) * M_θ * Real.sqrt m
  let t : ℝ := margin / (2 * P_sharp)
  have ht_pos : 0 < t := div_pos hmargin_pos (mul_pos two_pos hP_pos)
  have hr_γ_eq : 2 * L_γ * r_γ =
      (4 : ℝ) ^ ((1 + (m' : ℝ)) / m') * L_γ * M_γ * Real.sqrt m' := by
    rw [show 2 * L_γ * r_γ = (2 * (4 : ℝ) ^ (1 / 2 + 1 / (m' : ℝ))) * L_γ * M_γ * Real.sqrt m'
      from by dsimp [r_γ]; ring, two_mul_four_rpow_eq m' hm']
  have hr_θ_eq : 2 * L_θ * r_θ =
      (4 : ℝ) ^ ((1 + (m : ℝ)) / m) * L_θ * M_θ * Real.sqrt m := by
    rw [show 2 * L_θ * r_θ = (2 * (4 : ℝ) ^ (1 / 2 + 1 / (m : ℝ))) * L_θ * M_θ * Real.sqrt m
      from by dsimp [r_θ]; ring, two_mul_four_rpow_eq m hm]
  have h_det : ∀ S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C,
      |empiricalMI Q_Y Q_YX Γ Θ S - approxMI Q_Y Q_YX Γ Θ μ| ≤
        2 * L_γ * r_γ / P_sharp + 2 * L_θ * r_θ / P_sharp +
        |empCrossEnt Q_Y S γ₀ - popCrossEnt Q_Y μ γ₀| +
        |empCondCrossEnt Q_YX S θ₀ - popCondCrossEnt Q_YX μ θ₀| := by
    intro S
    have h_pt_γ : ∀ γ : Γ, |empCrossEnt Q_Y S γ.1 - popCrossEnt Q_Y μ γ.1| ≤
        2 * L_γ * r_γ / P_sharp + |empCrossEnt Q_Y S γ₀ - popCrossEnt Q_Y μ γ₀| := fun γ ↦
      (lipschitz_crossEnt_approx hN hP_pos hQ_Y_mem hQ_Y_lip S γ.2 hγ₀).trans <| by
        gcongr; exact norm_sub_le_covering_radius hm' hM_γ_pos hΓ_bdd γ.2 hγ₀
    have h_pt_θ : ∀ θ : Θ, |empCondCrossEnt Q_YX S θ.1 - popCondCrossEnt Q_YX μ θ.1| ≤
        2 * L_θ * r_θ / P_sharp +
          |empCondCrossEnt Q_YX S θ₀ - popCondCrossEnt Q_YX μ θ₀| := fun θ ↦
      (lipschitz_condCrossEnt_approx hN hQ_YX_meas hP_pos hQ_YX_mem hQ_YX_lip S θ.2 hθ₀).trans <| by
        gcongr; exact norm_sub_le_covering_radius hm hM_θ_pos hΘ_bdd θ.2 hθ₀
    have h_emp_γ_lb : BddBelow (Set.range fun γ : Γ ↦ empCrossEnt Q_Y S γ.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨γ, rfl⟩
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        neg_nonneg.2 (Real.log_nonpos (hP_pos.trans_le (hQ_Y_mem _ _ γ.2).1).le
          (hQ_Y_mem _ _ γ.2).2))
    have h_pop_γ_lb : BddBelow (Set.range fun γ : Γ ↦ popCrossEnt Q_Y μ γ.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨γ, rfl⟩
      exact integral_nonneg fun p ↦
        neg_nonneg.2 (Real.log_nonpos (hP_pos.trans_le (hQ_Y_mem _ _ γ.2).1).le
          (hQ_Y_mem _ _ γ.2).2)
    have h_emp_θ_lb : BddBelow (Set.range fun θ : Θ ↦ empCondCrossEnt Q_YX S θ.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨θ, rfl⟩
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        neg_nonneg.2 (Real.log_nonpos (hP_pos.trans_le (hQ_YX_mem _ _ _ θ.2).1).le
          (hQ_YX_mem _ _ _ θ.2).2))
    have h_pop_θ_lb : BddBelow (Set.range fun θ : Θ ↦ popCondCrossEnt Q_YX μ θ.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨θ, rfl⟩
      exact integral_nonneg fun p ↦
        neg_nonneg.2 (Real.log_nonpos (hP_pos.trans_le (hQ_YX_mem _ _ _ θ.2).1).le
          (hQ_YX_mem _ _ _ θ.2).2)
    have h_γ_ub :
        BddAbove (Set.range fun γ : Γ ↦ |empCrossEnt Q_Y S γ.1 - popCrossEnt Q_Y μ γ.1|) :=
      ⟨_, by rintro _ ⟨γ, rfl⟩; exact h_pt_γ γ⟩
    have h_θ_ub : BddAbove (Set.range fun θ : Θ ↦
        |empCondCrossEnt Q_YX S θ.1 - popCondCrossEnt Q_YX μ θ.1|) :=
      ⟨_, by rintro _ ⟨θ, rfl⟩; exact h_pt_θ θ⟩
    set A : ℝ := (⨅ γ : Γ, empCrossEnt Q_Y S γ.1) - (⨅ γ : Γ, popCrossEnt Q_Y μ γ.1)
    set B : ℝ := (⨅ θ : Θ, empCondCrossEnt Q_YX S θ.1) - (⨅ θ : Θ, popCondCrossEnt Q_YX μ θ.1)
    have hA_le : |A| ≤ ⨆ γ : Γ, |empCrossEnt Q_Y S γ.1 - popCrossEnt Q_Y μ γ.1| := by
      simpa only [A] using abs_iInf_sub_iInf_le _ _ h_emp_γ_lb h_pop_γ_lb h_γ_ub
    have hB_le : |B| ≤ ⨆ θ : Θ, |empCondCrossEnt Q_YX S θ.1 - popCondCrossEnt Q_YX μ θ.1| := by
      simpa only [B] using abs_iInf_sub_iInf_le _ _ h_emp_θ_lb h_pop_θ_lb h_θ_ub
    calc
      |empiricalMI Q_Y Q_YX Γ Θ S - approxMI Q_Y Q_YX Γ Θ μ|
        = |A - B| := congrArg abs (by simp only [empiricalMI_apply, approxMI_apply, A, B]; ring)
      _ ≤ |A| + |B| := abs_sub A B
      _ ≤ (⨆ γ : Γ, |empCrossEnt Q_Y S γ.1 - popCrossEnt Q_Y μ γ.1|) +
            (⨆ θ : Θ, |empCondCrossEnt Q_YX S θ.1 - popCondCrossEnt Q_YX μ θ.1|) :=
            add_le_add hA_le hB_le
      _ ≤ (2 * L_γ * r_γ / P_sharp + |empCrossEnt Q_Y S γ₀ - popCrossEnt Q_Y μ γ₀|) +
            (2 * L_θ * r_θ / P_sharp + |empCondCrossEnt Q_YX S θ₀ - popCondCrossEnt Q_YX μ θ₀|) :=
            add_le_add (ciSup_le h_pt_γ) (ciSup_le h_pt_θ)
      _ = 2 * L_γ * r_γ / P_sharp + 2 * L_θ * r_θ / P_sharp +
            |empCrossEnt Q_Y S γ₀ - popCrossEnt Q_Y μ γ₀| +
            |empCondCrossEnt Q_YX S θ₀ - popCondCrossEnt Q_YX μ θ₀| := by ring
  let P_pi : Measure (Fin N → EuclideanSpace ℝ (Fin n) × Fin C) := Measure.pi fun _ : Fin N ↦ μ
  let E : Set (Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :=
    {S | |empiricalMI Q_Y Q_YX Γ Θ S - approxMI Q_Y Q_YX Γ Θ μ| ≤ δ}
  let F_γ : Set (Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :=
    {S | t ≤ |empCrossEnt Q_Y S γ₀ - popCrossEnt Q_Y μ γ₀|}
  let F_θ : Set (Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :=
    {S | t ≤ |empCondCrossEnt Q_YX S θ₀ - popCondCrossEnt Q_YX μ θ₀|}
  have h_compl : Set.univ ⊆ E ∪ (F_γ ∪ F_θ) := by
    intro S _
    by_cases hS : S ∈ E
    · exact Or.inl hS
    · refine Or.inr ?_; by_contra hF
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, F_γ, F_θ] at hF
      have hP_ne : P_sharp ≠ 0 := hP_pos.ne'
      have ht2 : t + t = margin / P_sharp := by dsimp [t]; ring
      have hsum : 2 * L_γ * r_γ / P_sharp + 2 * L_θ * r_θ / P_sharp + (t + t) = δ := by
        rw [ht2, ← add_div, ← add_div, hr_γ_eq, hr_θ_eq]; dsimp [margin]; field_simp; ring
      have h_le : |empiricalMI Q_Y Q_YX Γ Θ S - approxMI Q_Y Q_YX Γ Θ μ| ≤ δ := by
        linarith [h_det S, hF.1, hF.2, hsum]
      exact hS h_le
  have h_fail_le : P_pi.real F_γ + P_pi.real F_θ ≤ ε := by
    rcases eq_or_lt_of_le hP_le_one with rfl | hP_lt_one
    · have hF_γ_empty : F_γ = ∅ := by
        ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, F_γ]
        have hs : (∑ i : Fin N, -Real.log (Q_Y (S i).2 γ₀)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦
            by simp [le_antisymm (hQ_Y_mem _ _ hγ₀).2 (hQ_Y_mem _ _ hγ₀).1]
        have h1 : empCrossEnt Q_Y S γ₀ = 0 := by rw [empCrossEnt_apply, hs, mul_zero]
        have h2 : popCrossEnt Q_Y μ γ₀ = 0 := by
          rw [popCrossEnt_apply]
          simp [le_antisymm (hQ_Y_mem _ _ hγ₀).2 (hQ_Y_mem _ _ hγ₀).1]
        rw [h1, h2]
        simpa using ht_pos
      have hF_θ_empty : F_θ = ∅ := by
        ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, F_θ]
        have hs : (∑ i : Fin N, -Real.log (Q_YX (S i).2 (S i).1 θ₀)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦
            by simp [le_antisymm (hQ_YX_mem _ _ _ hθ₀).2 (hQ_YX_mem _ _ _ hθ₀).1]
        have h1 : empCondCrossEnt Q_YX S θ₀ = 0 := by rw [empCondCrossEnt_apply, hs, mul_zero]
        have h2 : popCondCrossEnt Q_YX μ θ₀ = 0 := by
          rw [popCondCrossEnt_apply]
          simp [le_antisymm (hQ_YX_mem _ _ _ hθ₀).2 (hQ_YX_mem _ _ _ hθ₀).1]
        rw [h1, h2]
        simpa using ht_pos
      simp [hF_γ_empty, hF_θ_empty, hε_pos.le]
    · have h_indep : iIndepFun
          (fun (i : Fin N) (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) ↦ S i) P_pi :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      have h_dist : ∀ i : Fin N,
          P_pi.map (fun S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C ↦ S i) = μ :=
        fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq
      have h_γ_conc : P_pi.real F_γ ≤
          2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) :=
        crossEntropy_point_concentration h_indep measurable_pi_apply h_dist
          hP_pos (fun y ↦ hQ_Y_mem y γ₀ hγ₀) ht_pos
      have h_θ_conc : P_pi.real F_θ ≤
          2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) :=
        condCrossEntropy_point_concentration h_indep measurable_pi_apply h_dist
          (fun y ↦ hQ_YX_meas y θ₀ hθ₀) hP_pos (fun x y ↦ hQ_YX_mem x y θ₀ hθ₀) ht_pos
      have h_exp_le : Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) ≤ ε / 4 := by
        have hlog_neg : Real.log P_sharp < 0 := Real.log_neg hP_pos hP_lt_one
        have h_denom_pos : 0 < 2 * (P_sharp * Real.log P_sharp) ^ 2 := by
          rw [mul_pow]
          exact mul_pos two_pos (mul_pos (sq_pos_of_pos hP_pos) (sq_pos_of_neg hlog_neg))
        have h_mul : 2 * Real.log (4 / ε) * (P_sharp * Real.log P_sharp) ^ 2 ≤
            (N : ℝ) * margin ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hN_bound (sq_nonneg margin)
          rwa [div_mul_cancel₀ _ (sq_pos_of_pos hmargin_pos).ne'] at h1
        have h_log_le : Real.log (4 / ε) ≤
            (N : ℝ) * margin ^ 2 / (2 * (P_sharp * Real.log P_sharp) ^ 2) := by
          rw [le_div_iff₀ h_denom_pos]; linarith [h_mul]
        have h_exp_eq : -2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2 =
            -((N : ℝ) * margin ^ 2 / (2 * (P_sharp * Real.log P_sharp) ^ 2)) := by
          have hlog_ne : Real.log P_sharp ≠ 0 := hlog_neg.ne
          dsimp [t]; field_simp
        have hlog_inv : Real.log (ε / 4) = -Real.log (4 / ε) := by
          rw [← Real.log_inv, inv_div]
        rw [h_exp_eq]
        exact (Real.exp_le_exp.2 (by rw [hlog_inv]; exact neg_le_neg h_log_le)).trans_eq
          (Real.exp_log (div_pos hε_pos (by norm_num)))
      linarith
  have h_univ : (1 : ℝ) ≤ P_pi.real E + (P_pi.real F_γ + P_pi.real F_θ) :=
    calc
      (1 : ℝ) = P_pi.real Set.univ := by simp [P_pi]
      _ ≤ P_pi.real (E ∪ (F_γ ∪ F_θ)) := measureReal_mono h_compl
      _ ≤ P_pi.real E + P_pi.real (F_γ ∪ F_θ) := measureReal_union_le _ _
      _ ≤ P_pi.real E + (P_pi.real F_γ + P_pi.real F_θ) :=
          add_le_add le_rfl (measureReal_union_le _ _)
  linarith

/-! ### Non-Vacuity Witness -/

private def embed1D (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma measurable_embed1D : Measurable embed1D :=
  (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (Measurable.of_eval fun _ ↦ measurable_id)

private def coinMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private def unitProdUniform : Measure (EuclideanSpace ℝ (Fin 1) × Fin 2) :=
  ((volume.restrict (Set.Icc (0 : ℝ) 1)).map embed1D).prod coinMeasure

private lemma isProbabilityMeasure_unitProdUniform : IsProbabilityMeasure unitProdUniform := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map embed1D) :=
    ⟨by rw [Measure.map_apply measurable_embed1D MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure coinMeasure :=
    ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩
  exact Measure.prod.instIsProbabilityMeasure _ _

private lemma fst_unitProdUniform_absolutelyContinuous :
    unitProdUniform.fst ≪ (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have : IsProbabilityMeasure coinMeasure :=
    ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩
  have hmp : MeasurePreserving embed1D volume (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
        (MeasurableEquiv.funUnique (Fin 1) ℝ))
  rw [unitProdUniform, Measure.fst_prod]
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.map_apply measurable_embed1D hs, Measure.restrict_apply (measurable_embed1D hs)]
  have hpre : (volume : Measure ℝ) (embed1D ⁻¹' s) = 0 := by
    rw [← Measure.map_apply measurable_embed1D hs, hmp.map_eq]; exact hvol
  exact measure_mono_null Set.inter_subset_left hpre

private lemma abs_coord_le_one_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) : |x 0| ≤ 1 := by
  calc
    |x 0| = ‖x 0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    _ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx

private def binModel (c : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (y : Fin 2) (x v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 / 2 + (if y = 0 then (1 : ℝ) else -1) * c * f x * v 0

private lemma binModel_sum_eq_one (c : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 1)) : ∑ y : Fin 2, binModel c f y x v = 1 := by
  simp [binModel, Fin.sum_univ_two]; ring

private lemma binModel_measurable (c : ℝ) {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : Measurable f) (y : Fin 2) (v : EuclideanSpace ℝ (Fin 1)) :
    Measurable (fun x ↦ binModel c f y x v) :=
  measurable_const.add ((hf.const_mul _).mul_const _)

private lemma binModel_mem_Icc {c P_sharp : ℝ} (hc : 0 ≤ c) (hlo : P_sharp ≤ 1 / 2 - c)
    (hhi : 1 / 2 + c ≤ 1) {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (y : Fin 2) (x : EuclideanSpace ℝ (Fin 1))
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    binModel c f y x v ∈ Set.Icc P_sharp 1 := by
  have hs : |(if y = 0 then (1 : ℝ) else -1)| = 1 := by fin_cases y <;> norm_num
  have h1 : |(if y = 0 then (1 : ℝ) else -1) * c * f x * v 0| ≤ c := by
    rw [abs_mul, abs_mul, abs_mul, hs, abs_of_nonneg hc]
    calc
      1 * c * |f x| * |v 0| ≤ 1 * c * 1 * 1 := by
        gcongr; exacts [hf x, abs_coord_le_one_of_mem_closedBall hv]
      _ = c := by ring
  obtain ⟨ha, hb⟩ := abs_le.1 h1
  exact ⟨by dsimp [binModel]; linarith, by dsimp [binModel]; linarith⟩

private lemma binModel_lip {c : ℝ} (hc : 0 ≤ c) {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (y : Fin 2) (x v₁ v₂ : EuclideanSpace ℝ (Fin 1)) :
    |binModel c f y x v₁ - binModel c f y x v₂| ≤ c * ‖v₁ - v₂‖ := by
  have hs : |(if y = 0 then (1 : ℝ) else -1)| = 1 := by fin_cases y <;> norm_num
  have hd : binModel c f y x v₁ - binModel c f y x v₂ =
      (if y = 0 then (1 : ℝ) else -1) * c * f x * (v₁ 0 - v₂ 0) := by
    dsimp [binModel]; ring
  rw [hd, abs_mul, abs_mul, abs_mul, hs, abs_of_nonneg hc, one_mul]
  have hcoord : |v₁ 0 - v₂ 0| ≤ ‖v₁ - v₂‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (v₁ - v₂) 0
  calc
    c * |f x| * |v₁ 0 - v₂ 0| ≤ c * 1 * |v₁ 0 - v₂ 0| := by gcongr; exact hf x
    _ ≤ c * ‖v₁ - v₂‖ := by rw [mul_one]; gcongr

/-- Non-vacuity witness demonstrating that all hypotheses of `sampleComplexity_empirical_mi`
are jointly inhabited by a genuine continuous-discrete product distribution (`1 ≤ n`, `2 ≤ C`,
`μ.fst ≪ volume`), non-degenerate probability lower bound `P_sharp < 1`, compact unit-ball
parameter spaces, and normalized Lipschitz probability models. -/
theorem exists_sampleComplexity_witness :
    ∃ (n C m' m N : ℕ) (_ : 1 ≤ n) (_ : 2 ≤ C) (_ : 1 ≤ m') (_ : 1 ≤ m) (_ : 1 ≤ N)
      (Γ : Set (EuclideanSpace ℝ (Fin m'))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
      (_ : IsCompact Γ) (_ : IsCompact Θ) (_ : Γ.Nonempty) (_ : Θ.Nonempty)
      (M_γ M_θ : ℝ) (_ : 0 < M_γ) (_ : 0 < M_θ)
      (_ : ∀ γ ∈ Γ, ‖γ‖ ≤ M_γ) (_ : ∀ θ ∈ Θ, ‖θ‖ ≤ M_θ)
      (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
      (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
      (_ : ∀ y : Fin C, ∀ θ ∈ Θ, Measurable (fun x ↦ Q_YX y x θ))
      (P_sharp : ℝ) (_ : 0 < P_sharp) (_ : P_sharp < 1)
      (_ : ∀ y : Fin C, ∀ γ ∈ Γ, Q_Y y γ ∈ Set.Icc P_sharp 1)
      (_ : ∀ x, ∀ y : Fin C, ∀ θ ∈ Θ, Q_YX y x θ ∈ Set.Icc P_sharp 1)
      (L_γ L_θ : ℝ) (_ : 0 < L_γ) (_ : 0 < L_θ)
      (_ : ∀ y : Fin C, ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, |Q_Y y γ₁ - Q_Y y γ₂| ≤ L_γ * ‖γ₁ - γ₂‖)
      (_ : ∀ x, ∀ y : Fin C, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |Q_YX y x θ₁ - Q_YX y x θ₂| ≤ L_θ * ‖θ₁ - θ₂‖)
      (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) (_ : IsProbabilityMeasure μ)
      (_ : μ.fst ≪ volume)
      (ε δ : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 < δ),
      (∀ x θ, ∑ y' : Fin C, Q_YX y' x θ = 1) ∧
      (∀ γ, ∑ y' : Fin C, Q_Y y' γ = 1) ∧
      0 < δ * P_sharp -
        (4 : ℝ) ^ ((1 + (m' : ℝ)) / m') * L_γ * M_γ * Real.sqrt m' -
        (4 : ℝ) ^ ((1 + (m : ℝ)) / m) * L_θ * M_θ * Real.sqrt m ∧
      2 * Real.log (4 / ε) * (P_sharp * Real.log P_sharp) ^ 2 /
        (δ * P_sharp -
          (4 : ℝ) ^ ((1 + (m' : ℝ)) / m') * L_γ * M_γ * Real.sqrt m' -
          (4 : ℝ) ^ ((1 + (m : ℝ)) / m) * L_θ * M_θ * Real.sqrt m) ^ 2 ≤ (N : ℝ) ∧
      1 - ε ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {S | |empiricalMI Q_Y Q_YX Γ Θ S - approxMI Q_Y Q_YX Γ Θ μ| ≤ δ} := by
  have : IsProbabilityMeasure unitProdUniform := isProbabilityMeasure_unitProdUniform
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let Q_Y : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y γ ↦ binModel (1 / 256) (fun _ ↦ 1) y 0 γ
  let Q_YX : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    binModel (1 / 256) (fun x ↦ Real.cos (x 0))
  let N : ℕ :=
    Nat.ceil (2 * Real.log (4 / (1 / 2)) * ((1 / 4) * Real.log (1 / 4)) ^ 2 / (1 / 8) ^ 2) + 1
  have hB_cpt : IsCompact B := isCompact_closedBall 0 1
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB_bdd : ∀ v ∈ B, ‖v‖ ≤ (1 : ℝ) := fun v hv ↦ by simpa [B, dist_zero_right] using hv
  have hcos_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (x 0)) :=
    Real.continuous_cos.measurable.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hQ_Y_lip : ∀ y, ∀ γ₁ ∈ B, ∀ γ₂ ∈ B, |Q_Y y γ₁ - Q_Y y γ₂| ≤ (1 / 256 : ℝ) * ‖γ₁ - γ₂‖ :=
    fun y γ₁ _ γ₂ _ ↦ binModel_lip (by norm_num) (fun _ ↦ by norm_num) y 0 γ₁ γ₂
  have hm_eq : (1 : ℝ) * (1 / 4) -
      (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 256) * 1 *
        Real.sqrt ((1 : ℕ) : ℝ) -
      (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 256) * 1 *
        Real.sqrt ((1 : ℕ) : ℝ) = 1 / 8 := by norm_num
  have hmargin : 0 < (1 : ℝ) * (1 / 4) -
      (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 256) * 1 *
        Real.sqrt ((1 : ℕ) : ℝ) -
      (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 256) * 1 *
        Real.sqrt ((1 : ℕ) : ℝ) := by
    rw [hm_eq]; norm_num
  have hN_le : 2 * Real.log (4 / (1 / 2)) * ((1 / 4) * Real.log (1 / 4)) ^ 2 /
      ((1 : ℝ) * (1 / 4) -
        (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 256) * 1 *
          Real.sqrt ((1 : ℕ) : ℝ) -
        (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 256) * 1 *
          Real.sqrt ((1 : ℕ) : ℝ)) ^ 2 ≤ (N : ℝ) := by
    rw [hm_eq]; exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
  have hQ_YX_meas : ∀ y, ∀ θ ∈ B, Measurable (fun x ↦ Q_YX y x θ) :=
    fun y θ _ ↦ binModel_measurable _ hcos_meas y θ
  have hQ_Y_mem : ∀ y, ∀ γ ∈ B, Q_Y y γ ∈ Set.Icc (1 / 4 : ℝ) 1 := fun y γ hγ ↦
    binModel_mem_Icc (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) y 0 hγ
  have hQ_YX_mem : ∀ x y, ∀ θ ∈ B, Q_YX y x θ ∈ Set.Icc (1 / 4 : ℝ) 1 := fun x y θ hθ ↦
    binModel_mem_Icc (by norm_num) (by norm_num) (by norm_num)
      (fun z ↦ Real.abs_cos_le_one (z 0)) y x hθ
  have hQ_YX_lip : ∀ x y, ∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
      |Q_YX y x θ₁ - Q_YX y x θ₂| ≤ (1 / 256 : ℝ) * ‖θ₁ - θ₂‖ := fun x y θ₁ _ θ₂ _ ↦
    binModel_lip (by norm_num) (fun z ↦ Real.abs_cos_le_one (z 0)) y x θ₁ θ₂
  refine ⟨1, 2, 1, 1, N, le_rfl, le_rfl, le_rfl, le_rfl, Nat.le_add_left 1 _, B, B, hB_cpt, hB_cpt,
    hB_ne, hB_ne, 1, 1, one_pos, one_pos, hB_bdd, hB_bdd, Q_Y, Q_YX, hQ_YX_meas,
    1 / 4, by norm_num, by norm_num, hQ_Y_mem, hQ_YX_mem,
    1 / 256, 1 / 256, by norm_num, by norm_num, hQ_Y_lip, hQ_YX_lip,
    unitProdUniform, inferInstance, fst_unitProdUniform_absolutelyContinuous,
    1 / 2, 1, by norm_num, by norm_num, one_pos,
    fun x θ ↦ binModel_sum_eq_one _ _ x θ, fun γ ↦ binModel_sum_eq_one _ _ 0 _,
    hmargin, hN_le,
    sampleComplexity_empirical_mi le_rfl le_rfl (Nat.le_add_left 1 _) hB_ne hB_ne
      one_pos one_pos hB_bdd hB_bdd hQ_YX_meas (by norm_num) (by norm_num)
      hQ_Y_mem hQ_YX_mem (by norm_num) (by norm_num) hQ_Y_lip hQ_YX_lip
      (by norm_num) hmargin hN_le⟩

end SampleComplexity

/-! ### Weight Sharing and Variational Mutual Information Objectives (Sections 6.1–6.2) -/

section WeightSharingAndVariationalForm

/-- Discrete Gibbs inequality for real-valued probability mass vectors `PY, QY : Fin C → ℝ`. -/
theorem discEntropy_le_discCrossEntropy {C : ℕ} {PY QY : Fin C → ℝ}
    (hP_nn : ∀ y : Fin C, 0 ≤ PY y) (hQ_nn : ∀ y : Fin C, 0 ≤ QY y)
    (hP_sum : ∑ y : Fin C, PY y = 1) (hQ_sum : ∑ y : Fin C, QY y = 1)
    (hsupp : ∀ y : Fin C, QY y = 0 → PY y = 0) :
    discEntropy PY ≤ discCrossEntropy PY QY := by
  have hkl := InformationTheory.discreteKLDiv_nonneg hP_nn hQ_nn hP_sum hQ_sum hsupp
  rw [InformationTheory.discreteKLDiv_eq_sum] at hkl
  have hsplit : ∑ y : Fin C, PY y * Real.log (PY y / QY y) =
      discCrossEntropy PY QY - discEntropy PY := by
    rw [discCrossEntropy_def, discEntropy_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases eq_or_lt_of_le (hP_nn y) with h0 | hPpos
    · simp [← h0]
    · have hQne : QY y ≠ 0 := fun hQ0 ↦ hPpos.ne' (hsupp y hQ0)
      rw [Real.log_div hPpos.ne' hQne, one_div, one_div, Real.log_inv, Real.log_inv]
      ring
  linarith

/-- Conditional discrete cross-entropy lower bound (`\label{Eq:OrgnMIEstForm}`):
$H(Y \mid X) \le H(P_{Y|X}, Q_{Y|X})$ for hybrid joint models. -/
theorem condDiscEntropy_le_condDiscCrossEntropy {n C : ℕ}
    {p q : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hq_nn : ∀ x y, 0 ≤ q x y)
    (hq_pos : ∀ x, 0 < marginalDensity p x → 0 < marginalDensity q x)
    (hsupp : ∀ x y, q x y = 0 → p x y = 0)
    (hp_int : Integrable (fun x ↦ marginalDensity p x * instCondDiscEntropy p x))
    (hq_int : Integrable (fun x ↦ marginalDensity p x *
      ∑ y : Fin C, condProb p y x * Real.log (1 / condProb q y x))) :
    condDiscEntropy p ≤ condDiscCrossEntropy p q := by
  rw [condDiscEntropy_def, condDiscCrossEntropy_def]
  refine integral_mono hp_int hq_int fun x ↦ ?_
  rcases eq_or_lt_of_le (marginalDensity_nonneg hp_nn x) with h0 | hx_pos
  · rw [← h0]; simp
  · refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
    rw [instCondDiscEntropy_def]
    have hP_sum := sum_condProb hx_pos
    have hQ_pos := hq_pos x hx_pos
    have hQ_sum := sum_condProb hQ_pos
    have hsupp_x : ∀ y : Fin C, condProb q y x = 0 → condProb p y x = 0 := by
      intro y hy
      rw [condProb_apply] at hy
      rcases div_eq_zero_iff.1 hy with hq0 | hmq0
      · rw [condProb_apply, hsupp x y hq0, zero_div]
      · exact absurd hmq0 hQ_pos.ne'
    simpa only [discEntropy_def, discCrossEntropy_def] using
      discEntropy_le_discCrossEntropy
        (fun y ↦ condProb_nonneg hp_nn y x) (fun y ↦ condProb_nonneg hq_nn y x)
        hP_sum hQ_sum hsupp_x

/-- Mutual information as cross-entropy difference at the true hybrid model
(`\label{Eq:TruthMI}`): $I(X; Y) = H(P_Y, P_Y) - H(P_{Y|X}, P_{Y|X})$. -/
theorem hybridMutualInfo_eq_discCrossEntropy_sub_condDiscCrossEntropy {n C : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_log : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x))) :
    hybridMutualInfo p =
      discCrossEntropy (marginalProb p) (marginalProb p) - condDiscCrossEntropy p p := by
  rw [discCrossEntropy_self, condDiscCrossEntropy_self]
  exact hybridMutualInfo_eq_sub_condDiscEntropy hp_nn hp_int hp_log hpX_log

/-- Variational cross-entropy formulation of mutual information (`\label{Eq:OrgnMIEstForm}`):
$I(X; Y) = \inf_{Q_Y} H(P_Y, Q_Y) - \inf_{Q_{Y|X}} H(P_{Y|X}, Q_{Y|X})$. -/
theorem hybridMutualInfo_eq_sInf_discCrossEntropy_sub {n C : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1)
    (hp_log : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x)))
    (hcd_int : Integrable (fun x ↦ marginalDensity p x * instCondDiscEntropy p x)) :
    hybridMutualInfo p =
      sInf { discCrossEntropy (marginalProb p) QY | (QY : Fin C → ℝ)
        (_ : ∀ y : Fin C, 0 ≤ QY y) (_ : ∑ y : Fin C, QY y = 1)
        (_ : ∀ y : Fin C, QY y = 0 → marginalProb p y = 0) } -
      sInf { condDiscCrossEntropy p q | (q : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
        (_ : ∀ x y, 0 ≤ q x y)
        (_ : ∀ x, 0 < marginalDensity p x → 0 < marginalDensity q x)
        (_ : ∀ x y, q x y = 0 → p x y = 0)
        (_ : Integrable fun x ↦ marginalDensity p x *
          ∑ y : Fin C, condProb p y x * Real.log (1 / condProb q y x)) } := by
  have hP_sum : ∑ y : Fin C, marginalProb p y = 1 := by
    simp_rw [marginalProb_apply]; exact hp_sum
  have hS1 : sInf { discCrossEntropy (marginalProb p) QY | (QY : Fin C → ℝ)
      (_ : ∀ y : Fin C, 0 ≤ QY y) (_ : ∑ y : Fin C, QY y = 1)
      (_ : ∀ y : Fin C, QY y = 0 → marginalProb p y = 0) } = discEntropy (marginalProb p) := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨discEntropy (marginalProb p), fun _ ⟨QY, hQ_nn, hQ_sum, hsupp, hx⟩ ↦
        hx ▸ discEntropy_le_discCrossEntropy (fun y ↦ marginalProb_nonneg hp_nn y)
          hQ_nn hP_sum hQ_sum hsupp⟩
        ⟨marginalProb p, fun y ↦ marginalProb_nonneg hp_nn y, hP_sum, fun _ h ↦ h,
          discCrossEntropy_self (marginalProb p)⟩
    · refine le_csInf ⟨discEntropy (marginalProb p),
        ⟨marginalProb p, fun y ↦ marginalProb_nonneg hp_nn y, hP_sum, fun _ h ↦ h,
          discCrossEntropy_self (marginalProb p)⟩⟩ ?_
      rintro _ ⟨QY, hQ_nn, hQ_sum, hsupp, rfl⟩
      exact discEntropy_le_discCrossEntropy (fun y ↦ marginalProb_nonneg hp_nn y)
        hQ_nn hP_sum hQ_sum hsupp
  have hcd_int' : Integrable (fun x ↦ marginalDensity p x *
      ∑ y : Fin C, condProb p y x * Real.log (1 / condProb p y x)) := by
    simpa only [instCondDiscEntropy_def] using hcd_int
  have hS2 : sInf { condDiscCrossEntropy p q | (q : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
      (_ : ∀ x y, 0 ≤ q x y)
      (_ : ∀ x, 0 < marginalDensity p x → 0 < marginalDensity q x)
      (_ : ∀ x y, q x y = 0 → p x y = 0)
      (_ : Integrable fun x ↦ marginalDensity p x *
        ∑ y : Fin C, condProb p y x * Real.log (1 / condProb q y x)) } = condDiscEntropy p := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨condDiscEntropy p, fun _ ⟨q, hq_nn, hq_pos, hsupp, hq_int, hx⟩ ↦
        hx ▸ condDiscEntropy_le_condDiscCrossEntropy hp_nn hq_nn hq_pos hsupp hcd_int hq_int⟩
        ⟨p, hp_nn, fun _ h ↦ h, fun _ _ h ↦ h, hcd_int', condDiscCrossEntropy_self p⟩
    · refine le_csInf ⟨condDiscEntropy p,
        ⟨p, hp_nn, fun _ h ↦ h, fun _ _ h ↦ h, hcd_int', condDiscCrossEntropy_self p⟩⟩ ?_
      rintro _ ⟨q, hq_nn, hq_pos, hsupp, hq_int, rfl⟩
      exact condDiscEntropy_le_condDiscCrossEntropy hp_nn hq_nn hq_pos hsupp hcd_int hq_int
  rw [hS1, hS2]
  exact hybridMutualInfo_eq_sub_condDiscEntropy hp_nn hp_int hp_log hpX_log

/-- Weight-shared population marginal distribution (`\label{Eq:Q_Y_via_pX}`):
$Q_Y(y \mid \theta) = \mathbb{E}_{\mu_X}[Q_{Y|X}(y \mid X; \theta)]$. -/
def weightSharedPopMarginalY {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C))
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x, Q_YX y x θ ∂μ.fst

/-- Definitional unfolding of `weightSharedPopMarginalY`. -/
theorem weightSharedPopMarginalY_def {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) :
    weightSharedPopMarginalY Q_YX μ = fun y θ ↦ ∫ x, Q_YX y x θ ∂μ.fst := rfl

/-- Pointwise evaluation of `weightSharedPopMarginalY`. -/
@[simp, grind =]
theorem weightSharedPopMarginalY_apply {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C))
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    weightSharedPopMarginalY Q_YX μ y θ = ∫ x, Q_YX y x θ ∂μ.fst := rfl

/-- Density-integral form of the weight-shared population marginal (`\label{Eq:Q_Y_via_pX}`):
$Q_Y(y \mid \theta) = \int_{\mathbb{R}^n} p_X(x) Q_{Y|X}(y \mid x; \theta)\,dx$. -/
def weightSharedPopMarginalYDensity {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pX : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x, pX x * Q_YX y x θ

/-- Definitional unfolding of `weightSharedPopMarginalYDensity`. -/
theorem weightSharedPopMarginalYDensity_def {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pX : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightSharedPopMarginalYDensity Q_YX pX = fun y θ ↦ ∫ x, pX x * Q_YX y x θ := rfl

/-- On `jointMeasure p`, `weightSharedPopMarginalY` coincides with
`weightSharedPopMarginalYDensity Q_YX (marginalDensity p)`. -/
theorem weightSharedPopMarginalY_jointMeasure {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    weightSharedPopMarginalY Q_YX (jointMeasure p) y θ =
      weightSharedPopMarginalYDensity Q_YX (marginalDensity p) y θ := by
  rw [weightSharedPopMarginalY_apply, weightSharedPopMarginalYDensity_def,
    fst_jointMeasure hp_nn hp_int,
    integral_withDensity_eq_integral_toReal_smul₀
      ((integrable_marginalDensity hp_int).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (marginalDensity_nonneg hp_nn x)]

/-- Nonnegativity of `weightSharedPopMarginalY`. -/
theorem weightSharedPopMarginalY_nonneg {n C m : ℕ}
    {Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {y : Fin C} {θ : EuclideanSpace ℝ (Fin m)}
    (hQ : ∀ x, 0 ≤ Q_YX y x θ) (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) :
    0 ≤ weightSharedPopMarginalY Q_YX μ y θ :=
  integral_nonneg hQ

/-- When `μ` is a probability measure and `Q_YX · x θ` sums to `1`,
`weightSharedPopMarginalY Q_YX μ · θ` sums to `1`. -/
theorem sum_weightSharedPopMarginalY_eq_one {n C m : ℕ}
    {Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)} [IsProbabilityMeasure μ]
    {θ : EuclideanSpace ℝ (Fin m)}
    (h_int : ∀ y : Fin C, Integrable (fun x ↦ Q_YX y x θ) μ.fst)
    (h_sum : ∀ x, ∑ y : Fin C, Q_YX y x θ = 1) :
    ∑ y : Fin C, weightSharedPopMarginalY Q_YX μ y θ = 1 := by
  simp_rw [weightSharedPopMarginalY_apply]
  rw [← integral_finsetSum Finset.univ (fun y _ ↦ h_int y)]
  simp [h_sum]

/-- Weight-shared empirical marginal distribution (`\label{Eq:Q_Y_via_hatpX}`):
$Q_Y(y \mid \theta) = \sum_{x \in \mathcal{S}_x} \hat{P}_X(x) Q_{Y|X}(y \mid x; \theta)$. -/
def weightSharedEmpMarginalY {N n C m : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  by
    classical
    exact ∑ x ∈ Finset.univ.image (fun i : Fin N ↦ (S i).1),
      (empiricalMarginalX S x).toReal * Q_YX y x θ

/-- Definitional unfolding of `weightSharedEmpMarginalY` given `[DecidableEq]`. -/
theorem weightSharedEmpMarginalY_def {N n C m : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    weightSharedEmpMarginalY Q_YX S y θ =
      ∑ x ∈ Finset.univ.image (fun i : Fin N ↦ (S i).1),
        (empiricalMarginalX S x).toReal * Q_YX y x θ := by
  unfold weightSharedEmpMarginalY
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

/-- Compatibility between `weightSharedEmpMarginalY` (Section 6.1) and `learnedMarginalY`
(Section 4) for arbitrary datasets `S`. -/
theorem weightSharedEmpMarginalY_eq_learnedMarginalY {N n C m : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    weightSharedEmpMarginalY Q_YX S y θ =
      learnedMarginalY (fun _ : Fin N ↦ (N : ℝ)⁻¹) (fun i c ↦ Q_YX c (S i).1 θ) y := by
  classical
  rw [weightSharedEmpMarginalY_def,
    ← learnedMarginalY_eq_sum_empiricalMarginalX S (fun x c ↦ Q_YX c x θ) y]

/-- Sample-average form of `weightSharedEmpMarginalY` valid for arbitrary datasets `S`:
$\frac{1}{N} \sum_{i=1}^N Q_{Y|X}(y \mid x_i; \theta)$. -/
theorem weightSharedEmpMarginalY_eq_avg {N n C m : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    weightSharedEmpMarginalY Q_YX S y θ = (N : ℝ)⁻¹ * ∑ i : Fin N, Q_YX y (S i).1 θ := by
  rw [weightSharedEmpMarginalY_eq_learnedMarginalY, learnedMarginalY_uniform]

/-- Under distinct sample inputs, `weightSharedEmpMarginalY` expands as the $\hat{P}_X$-weighted
sum over sample indices `i : Fin N`. -/
theorem weightSharedEmpMarginalY_eq_sum_distinct {N n C m : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → (S i).1 ≠ (S j).1)
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    weightSharedEmpMarginalY Q_YX S y θ =
      ∑ i : Fin N, (empiricalMarginalX S (S i).1).toReal * Q_YX y (S i).1 θ := by
  rw [weightSharedEmpMarginalY_eq_avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [empiricalMarginalX_toReal_of_distinct hDistinct i]

/-- Nonnegativity of `weightSharedEmpMarginalY`. -/
theorem weightSharedEmpMarginalY_nonneg {N n C m : ℕ} [NeZero N]
    {Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (y : Fin C) (θ : EuclideanSpace ℝ (Fin m))
    (hQ : ∀ i : Fin N, 0 ≤ Q_YX y (S i).1 θ) :
    0 ≤ weightSharedEmpMarginalY Q_YX S y θ := by
  rw [weightSharedEmpMarginalY_eq_avg]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ hQ i)

/-- Normalization of `weightSharedEmpMarginalY` to `1`. -/
theorem sum_weightSharedEmpMarginalY_eq_one {N n C m : ℕ} [NeZero N]
    {Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (θ : EuclideanSpace ℝ (Fin m))
    (h_sum : ∀ i : Fin N, ∑ y : Fin C, Q_YX y (S i).1 θ = 1) :
    ∑ y : Fin C, weightSharedEmpMarginalY Q_YX S y θ = 1 := by
  simp_rw [weightSharedEmpMarginalY_eq_avg, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp [h_sum, inv_mul_cancel₀ hN]

/-- Weight-shared single-network population mutual information objective
(`\label{Eq:OrgnMIEstModApproxFormSig}`):
$I_\Theta = \inf_{\theta \in \Theta} H(P_Y, Q_Y(Y; \theta)) -
\inf_{\theta \in \Theta} H(P_{Y|X}, Q_{Y|X}(Y \mid X; \theta))$. -/
def approxMISingle {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) : ℝ :=
  (⨅ θ : Θ, popCrossEnt (weightSharedPopMarginalY Q_YX μ) μ θ.1) -
    (⨅ θ : Θ, popCondCrossEnt Q_YX μ θ.1)

/-- Definitional unfolding of `approxMISingle`. -/
theorem approxMISingle_def {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    approxMISingle Q_YX = fun (Θ : Set (EuclideanSpace ℝ (Fin m)))
        (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) ↦
      (⨅ θ : Θ, popCrossEnt (weightSharedPopMarginalY Q_YX μ) μ θ.1) -
        (⨅ θ : Θ, popCondCrossEnt Q_YX μ θ.1) := rfl

/-- Pointwise evaluation of `approxMISingle`. -/
@[simp, grind =]
theorem approxMISingle_apply {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) :
    approxMISingle Q_YX Θ μ =
      (⨅ θ : Θ, popCrossEnt (weightSharedPopMarginalY Q_YX μ) μ θ.1) -
        (⨅ θ : Θ, popCondCrossEnt Q_YX μ θ.1) := rfl

/-- `approxMISingle Q_YX Θ μ` equals `approxMI (weightSharedPopMarginalY Q_YX μ) Q_YX Θ Θ μ`. -/
theorem approxMISingle_eq_approxMI {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) :
    approxMISingle Q_YX Θ μ = approxMI (weightSharedPopMarginalY Q_YX μ) Q_YX Θ Θ μ := rfl

/-- Label-marginal sum expansion of the weight-shared population cross-entropy term in
`\label{Eq:OrgnMIEstModApproxFormSig}`. -/
theorem popCrossEnt_weightShared_eq_sum {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) [IsProbabilityMeasure μ]
    (θ : EuclideanSpace ℝ (Fin m)) :
    popCrossEnt (weightSharedPopMarginalY Q_YX μ) μ θ =
      ∑ y : Fin C, (μ.snd {y}).toReal * (-Real.log (weightSharedPopMarginalY Q_YX μ y θ)) := by
  rw [popCrossEnt_apply]
  let g : Fin C → ℝ := fun y ↦ -Real.log (weightSharedPopMarginalY Q_YX μ y θ)
  have hcomp : ∫ p : EuclideanSpace ℝ (Fin n) × Fin C, g p.2 ∂μ = ∫ y : Fin C, g y ∂μ.snd := by
    change ∫ p, g (Prod.snd p) ∂μ = ∫ y, g y ∂(μ.map Prod.snd)
    exact (integral_map measurable_snd.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable).symm
  rw [hcomp]
  have hfun : g = fun y' ↦ ∑ y : Fin C, Set.indicator ({y} : Set (Fin C)) (fun _ ↦ g y) y' := by
    ext y'
    rw [Finset.sum_eq_single y']
    · simp
    · intro y _ hy
      simp [hy.symm]
    · intro hy
      exact absurd (Finset.mem_univ y') hy
  conv_lhs => rw [hfun]
  rw [integral_finsetSum Finset.univ fun y _ ↦
    (integrable_const (g y)).indicator (measurableSet_singleton y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_indicator (measurableSet_singleton y), setIntegral_const, smul_eq_mul,
    Measure.real_def]

/-- Joint-density expansion of the weight-shared population cross-entropy term matching
`\label{Eq:OrgnMIEstModApproxFormSig}` (line 1019). -/
theorem popCrossEnt_weightShared_jointMeasure_eq {n C m : ℕ}
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) (θ : EuclideanSpace ℝ (Fin m)) :
    popCrossEnt (weightSharedPopMarginalY Q_YX (jointMeasure p)) (jointMeasure p) θ =
      ∑ y : Fin C, marginalProb p y *
        Real.log (1 / ∫ x, marginalDensity p x * Q_YX y x θ) := by
  have : IsProbabilityMeasure (jointMeasure p) :=
    isProbabilityMeasure_jointMeasure hp_nn hp_int hp_sum
  rw [popCrossEnt_weightShared_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [snd_jointMeasure hp_nn hp_int hp_sum,
    PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), toReal_marginalProbPMF,
    weightSharedPopMarginalY_jointMeasure Q_YX hp_nn hp_int,
    weightSharedPopMarginalYDensity_def, one_div, Real.log_inv]

/-- Weight-shared single-network empirical mutual information objective
(`\label{Eq:OrgnMIEstModEmpriFormSig}`):
$I_\Theta^{(N)} = \inf_{\theta \in \Theta} H(\hat{P}_Y, Q_Y(Y; \theta)) -
\inf_{\theta \in \Theta} H(\hat{P}_{Y|X}, Q_{Y|X}(Y \mid X; \theta))$. -/
def empiricalMISingle {n C m N : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) : ℝ :=
  (⨅ θ : Θ, empCrossEnt (weightSharedEmpMarginalY Q_YX S) S θ.1) -
    (⨅ θ : Θ, empCondCrossEnt Q_YX S θ.1)

/-- Definitional unfolding of `empiricalMISingle`. -/
theorem empiricalMISingle_def {n C m N : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    empiricalMISingle (N := N) Q_YX = fun (Θ : Set (EuclideanSpace ℝ (Fin m)))
        (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) ↦
      (⨅ θ : Θ, empCrossEnt (weightSharedEmpMarginalY Q_YX S) S θ.1) -
        (⨅ θ : Θ, empCondCrossEnt Q_YX S θ.1) := rfl

/-- Pointwise evaluation of `empiricalMISingle`. -/
@[simp, grind =]
theorem empiricalMISingle_apply {n C m N : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    empiricalMISingle Q_YX Θ S =
      (⨅ θ : Θ, empCrossEnt (weightSharedEmpMarginalY Q_YX S) S θ.1) -
        (⨅ θ : Θ, empCondCrossEnt Q_YX S θ.1) := rfl

/-- `empiricalMISingle Q_YX Θ S` equals
`empiricalMI (weightSharedEmpMarginalY Q_YX S) Q_YX Θ Θ S`. -/
theorem empiricalMISingle_eq_empiricalMI {n C m N : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    empiricalMISingle Q_YX Θ S = empiricalMI (weightSharedEmpMarginalY Q_YX S) Q_YX Θ Θ S := rfl

/-- Label-marginal sum form of the weight-shared empirical cross-entropy term matching
`\label{Eq:OrgnMIEstModEmpriFormSig}` (line 1033). -/
theorem empCrossEnt_weightShared_eq_sum {N n C m : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    empCrossEnt (weightSharedEmpMarginalY Q_YX S) S θ =
      ∑ y : Fin C, (empiricalMarginalY S y).toReal *
        (-Real.log ((N : ℝ)⁻¹ * ∑ i : Fin N, Q_YX y (S i).1 θ)) := by
  rw [empCrossEnt_apply]
  let f : Fin N → ℝ := fun i ↦ -Real.log (weightSharedEmpMarginalY Q_YX S (S i).2 θ)
  have hfib : ∑ i : Fin N, f i =
      ∑ y : Fin C, ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ (S j).2 = y), f i :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun i : Fin N ↦ (S i).2) (fun _ _ ↦ Finset.mem_univ _) f).symm
  rw [show ∑ i : Fin N, -Real.log (weightSharedEmpMarginalY Q_YX S (S i).2 θ) =
      ∑ i : Fin N, f i from rfl, hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcongr : ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ (S j).2 = y), f i =
      ∑ _i ∈ Finset.univ.filter (fun j : Fin N ↦ (S j).2 = y),
        (-Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N, Q_YX y (S j).1 θ)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp only [f, (Finset.mem_filter.1 hi).2, weightSharedEmpMarginalY_eq_avg]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, empiricalMarginalY_toReal]
  ring

/-- General empirical single-network mutual information objective
(`\label{Eq:OrgnMIEstModEmpriFormSig}`, line 1034) with arbitrary empirical conditional label
targets `hatP_YX`. -/
def empiricalMISingleLoss {n C m N : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) : ℝ :=
  (⨅ θ : Θ, empiricalMarginalCrossEnt S (fun x y ↦ Q_YX y x θ.1)) -
    (⨅ θ : Θ, empiricalCelLoss S hatP_YX (fun x y ↦ Q_YX y x θ.1))

/-- Definitional unfolding of `empiricalMISingleLoss`. -/
theorem empiricalMISingleLoss_def {n C m N : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) :
    empiricalMISingleLoss Q_YX Θ S hatP_YX =
      (⨅ θ : Θ, empiricalMarginalCrossEnt S (fun x y ↦ Q_YX y x θ.1)) -
        (⨅ θ : Θ, empiricalCelLoss S hatP_YX (fun x y ↦ Q_YX y x θ.1)) := rfl

/-- Exact agreement of `empiricalMISingleLoss` with `milEmpiricalMI` (Section 4) restricted to the
parameter domain `Θ`. -/
theorem empiricalMISingleLoss_eq_milEmpiricalMI {n C m N : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) :
    empiricalMISingleLoss Q_YX Θ S hatP_YX =
      milEmpiricalMI S hatP_YX (fun (θ : Θ) x y ↦ Q_YX y x θ.1) := rfl

/-- Under one-hot conditional label encoding, `empiricalMISingle` agrees identically with
`empiricalMISingleLoss`. -/
theorem empiricalMISingle_eq_empiricalMISingleLoss_oneHot {n C m N : ℕ} [NeZero N]
    (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    empiricalMISingle Q_YX Θ S =
      empiricalMISingleLoss Q_YX Θ S (fun i c ↦ (oneHotCondPMF (S i).2 c).toReal) := by
  rw [empiricalMISingle_apply, empiricalMISingleLoss_def]
  congr 1
  · refine iInf_congr fun θ ↦ ?_
    rw [empCrossEnt_weightShared_eq_sum, empiricalMarginalCrossEnt_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [learnedMarginalY_uniform, one_div, Real.log_inv]
  · refine iInf_congr fun θ ↦ ?_
    rw [empCondCrossEnt_apply, empiricalCelLoss_oneHot]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_div, Real.log_inv]

end WeightSharingAndVariationalForm

end Papers.arxiv_2210_01000

end
