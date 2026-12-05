module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Varre, Nicolas Flammarion,
   "Accelerated SGD for Non-Strongly-Convex Least Squares", arXiv:2203.01744 (v1),
   https://arxiv.org/abs/2203.01744. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01744.Setup
public import Papers.arxiv_2203_01744.Operators
public import Papers.arxiv_2203_01744.OperatorInverses
public import Papers.arxiv_2203_01744.StochasticProcess
public import Papers.arxiv_2203_01744.MinibatchProcess
public import Papers.arxiv_2203_01744.BiasVarianceBounds
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Independence.InfinitePi

/-!
# Main Convergence Theorems and Joint Non-Vacuity Witnesses for AcSGD

This module proves the main convergence theorems and step-size corollaries from Varre and
Flammarion (`arXiv:2203.01744v1`) under standard Lean axioms, together with concrete anisotropic
non-vacuity witnesses on infinite product probability spaces (`Measure.infinitePi`).

## Main declarations

- `Papers.«arxiv-2203.01744».expected_avgIterate_excessRisk_le_succ` and
  `Papers.«arxiv-2203.01744».theorem_main`: Theorem 1 (`\label{thm:main}`), non-strongly-convex
  excess-risk convergence rate for the tail-weighted averaged iterate $\bar{x}_T$.
- `Papers.«arxiv-2203.01744».corollary_main`: Corollary 2 (`\label{cor:main}`), explicit
  step-size choice $\beta = \frac{1}{3R^2}$, $\alpha = \frac{1}{6\tilde{\kappa} R^2}$.
- `Papers.«arxiv-2203.01744».expected_minibatch_avgIterate_excessRisk_le_succ`,
  `Papers.«arxiv-2203.01744».theorem_minibatch_main`, and
  `Papers.«arxiv-2203.01744».corollary_minibatch_main`: mini-batch Theorem 1 (`acceleration.tex`,
  `asgd.tex`) under the repaired spectral step-size condition $(\alpha + 2\beta)\mathbf{H}
  \preccurlyeq I$ and without an artificial $\alpha \le \beta$ restriction.
- `Papers.«arxiv-2203.01744».expected_lastIterate_excessRisk_le_succ` and
  `Papers.«arxiv-2203.01744».theorem_lastIterate`: Theorem 3 (`\label{thm:last-iterate}`),
  last-iterate convergence rate under uniform kurtosis.
- `Papers.«arxiv-2203.01744».corollary_lastIterate` and
  `Papers.«arxiv-2203.01744».corollary_lastIterate_noiseless`: last-iterate step-size and
  noiseless corollaries (`acceleration.tex:689-692`).
- `Papers.«arxiv-2203.01744».joint_nonvacuity_single_and_minibatch`: concrete $d = 2$ anisotropic
  noisy model over `Measure.infinitePi` jointly satisfying every hypothesis of Theorem 1,
  mini-batch Theorem 1, Theorem 3, and their corollaries.

## Source correspondence

- Section 3 (`acceleration.tex:464-480`): Theorem 1 (`\label{thm:main}`), Corollary 2
  (`\label{cor:main}`), and mini-batch Theorem 1 / Corollary (`acceleration.tex:581-588`).
- Section 4 (`acceleration.tex:659-693`): Theorem 3 (`\label{thm:last-iterate}`) and its
  step-size / noiseless corollaries.
- Appendix A.4 & B.1–B.2 (`asgd.tex:305-397`): detailed assembly proofs.

- Mini-batch Theorem 1 (`theorem_minibatch_main`) includes the repaired spectral step-size
  condition $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$ required by the repaired Lemma 15 proof.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_01744

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Helper Lemmas -/

private lemma sum_range_add_one_eq (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) = (T + 1 : ℝ) * (T + 2 : ℝ) / 2 := by
  induction T with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma matIntegrable_quadForm_inv_outer_of_fourth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a₀ : Ω → Vec d} {H : Mat d}
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) :
    MatIntegrable μ (fun ω ↦ quadForm H⁻¹ (a₀ ω) • outer (a₀ ω) (a₀ ω)) := by
  intro p q
  have hEq : (fun ω ↦ (quadForm H⁻¹ (a₀ ω) • outer (a₀ ω) (a₀ ω)) p q) =
      fun ω ↦ ∑ r : Fin d, ∑ s : Fin d,
        H⁻¹ r s * (a₀ ω r * a₀ ω s * a₀ ω p * a₀ ω q) := by
    ext ω
    simp only [Matrix.smul_apply, smul_eq_mul, outer_apply, quadForm_eq_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hEq]
  exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
    (integrable_entry_mul_four_of_matIntegrable hFourth r s p q).const_mul (H⁻¹ r s)

private lemma trace_pos_of_posDef (hd : 0 < d) {H : Mat d} (hH : H.PosDef) : 0 < H.trace := by
  rw [hH.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_pos (fun i _ ↦ posDef_eigenvalues_pos hH i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩

private lemma avg_bias_var_scale_le {T : ℕ} (hT : 0 < T) {α β cσ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hcσ : 0 ≤ cσ) (normSq : ℝ) (hN : 0 ≤ normSq) :
    min (12 / (α * (T + 2 : ℝ) ^ 2)) (48 / (β * (T + 2 : ℝ))) * normSq +
        72 * cσ * (d : ℝ) * (T : ℝ) ^ 3 / ((T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2) ≤
      min (12 / (α * (T : ℝ) ^ 2)) (48 / (β * (T : ℝ))) * normSq +
        72 * cσ * (d : ℝ) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT2 : (T : ℝ) ≤ (T + 2 : ℝ) := by linarith
  have hBias : min (12 / (α * (T + 2 : ℝ) ^ 2)) (48 / (β * (T + 2 : ℝ))) ≤
      min (12 / (α * (T : ℝ) ^ 2)) (48 / (β * (T : ℝ))) :=
    min_le_min
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hα (sq_pos_of_pos hTpos))
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hT2) hα.le))
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hβ hTpos)
        (mul_le_mul_of_nonneg_left hT2 hβ.le))
  have hT4 : (T : ℝ) ^ 4 ≤ (T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2 := by nlinarith
  have hVar : 72 * cσ * (d : ℝ) * (T : ℝ) ^ 3 / ((T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2) ≤
      72 * cσ * (d : ℝ) / (T : ℝ) := by
    calc 72 * cσ * (d : ℝ) * (T : ℝ) ^ 3 / ((T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2)
        ≤ 72 * cσ * (d : ℝ) * (T : ℝ) ^ 3 / (T : ℝ) ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hTpos 4) hT4
      _ = 72 * cσ * (d : ℝ) / (T : ℝ) := by field_simp [hTpos.ne']
  exact add_le_add (mul_le_mul_of_nonneg_right hBias hN) hVar

/-! ### Averaged-Iterate Convergence (Theorem 1 & Corollary 2) -/

section SingleSampleMain
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω' → Vec d} {b : ℕ → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
  (hIndep : iIndepFun (fun k ω ↦ (a k ω, b k ω)) P)
  (hIdent : ∀ k, IdentDistrib (fun ω ↦ (a k ω, b k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
  (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ)
  (hMin : ∀ x : Vec d, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x)
include hIndep hIdent hH hCov hFourth hNoiseInt hBSq hMin

/-- Non-totalized averaged-iterate excess-risk bound valid for all $T \ge 0$. -/
theorem expected_avgIterate_excessRisk_le_succ {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) (x₀ : Vec d) (T : ℕ) :
    ∫ ω, (popRisk μ a₀ b₀ (acsgdAvg α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ T) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (12 / (α * (T + 2 : ℝ) ^ 2)) (48 / (β * (T + 2 : ℝ))) * ‖x₀ - xStar‖ ^ 2 +
        72 * σ ^ 2 * (d : ℝ) * (T : ℝ) ^ 3 / ((T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2) := by
  have hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0 :=
    expectVec_noiseEta_eq_zero_of_isMin (hIdent 0) hMin hCov hNoiseInt hBSq
  have hEq := integral_popRisk_sub_acsgdAvg_eq hIndep hIdent hCov hFourth hNoiseInt hOpt hBSq
    α β x₀ T
  have hBV := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef)
    (bias_variance_decomposition_avg hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀ T)
  rw [frobInner_smul_right, frobInner_add_right] at hBV
  have hIndA : iIndepFun a P := hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hIdA : ∀ k, IdentDistrib (a k) a₀ P μ := fun k ↦ (hIdent k).comp measurable_fst
  have hBias := frobInner_upsilonMat_biasSumTheta_le hIndA hIdA hH hCov hFourth hFourthM hStat
    hα hβ hStepR hStepK x₀ xStar T
  have hVar := frobInner_upsilonMat_varSumTheta_le hIndep hIdent hH hCov hFourth hNoiseInt hOpt
    hFourthM hNoise hStat hα hβ hStepR hStepK T
  have hW : ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) = (T + 1 : ℝ) * (T + 2 : ℝ) / 2 :=
    sum_range_add_one_eq T
  have hT1 : (T + 1 : ℝ) ≠ 0 := by positivity
  have hT2 : (T + 2 : ℝ) ≠ 0 := by positivity
  have hScale : (1 / 2 : ℝ) * ((∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)) ^ 2)⁻¹ * 2 =
      4 / ((T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2) := by
    rw [hW]; field_simp [hT1, hT2]; norm_num
  have hC0 : (0 : ℝ) ≤ 4 / ((T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2) := by positivity
  have hB1 := mul_le_mul_of_nonneg_left (hBV.trans (mul_le_mul_of_nonneg_left
    (add_le_add hBias hVar) (by norm_num : (0 : ℝ) ≤ 2))) (by positivity :
      (0 : ℝ) ≤ (1 / 2 : ℝ) * ((∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)) ^ 2)⁻¹)
  rw [← hEq, ← mul_assoc, hScale] at hB1
  refine hB1.trans_eq ?_
  rw [mul_add, ← mul_assoc, mul_min_of_nonneg _ _ hC0]
  congr 1
  · congr 1
    congr 1
    · field_simp [hα.ne', hT1, hT2]; norm_num
    · field_simp [hβ.ne', hT1, hT2]; norm_num
  · ring

/-- Averaged-iterate convergence rate: for any $T > 0$, under finite fourth-moment,
noise-covariance, and statistical condition-number bounds with step sizes satisfying
$(\alpha + 2\beta) R^2 \le 1$, $\alpha \le \frac{\beta}{2\tilde{\kappa}}$,
$$\mathbb{E}[\mathcal{R}(\bar{x}_T)] - \mathcal{R}(x_*) \le
\min\left\{\frac{12}{\alpha T^2}, \frac{48}{\beta T}\right\} \|x_0 - x_*\|^2 +
\frac{72 \sigma^2 d}{T}.$$ -/
theorem theorem_main {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) (x₀ : Vec d) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (popRisk μ a₀ b₀ (acsgdAvg α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ T) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (12 / (α * (T : ℝ) ^ 2)) (48 / (β * (T : ℝ))) * ‖x₀ - xStar‖ ^ 2 +
        72 * σ ^ 2 * (d : ℝ) / (T : ℝ) :=
  (expected_avgIterate_excessRisk_le_succ hIndep hIdent hH hCov hFourth hNoiseInt hBSq hMin
    hFourthM hNoise hStat hα hβ hStepR hStepK x₀ T).trans
    (avg_bias_var_scale_le hT hα hβ (sq_nonneg σ) (‖x₀ - xStar‖ ^ 2) (sq_nonneg _))

/-- Averaged-iterate step-size corollary: with $\beta = \frac{1}{3 R^2}$
and $\alpha = \frac{1}{6 \tilde{\kappa} R^2}$,
$$\mathbb{E}[\mathcal{R}(\bar{x}_T)] - \mathcal{R}(x_*) \le
\min\left\{\frac{72 \tilde{\kappa} R^2}{T^2}, \frac{144 R^2}{T}\right\} \|x_0 - x_*\|^2 +
\frac{72 \sigma^2 d}{T}.$$ -/
theorem corollary_main (hd : 0 < d) {R κTil σ : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil) (x₀ : Vec d) {T : ℕ} (hT : 0 < T) :
    let β := 1 / (3 * R ^ 2)
    let α := 1 / (6 * κTil * R ^ 2)
    ∫ ω, (popRisk μ a₀ b₀ (acsgdAvg α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ T) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (72 * κTil * R ^ 2 / (T : ℝ) ^ 2) (144 * R ^ 2 / (T : ℝ)) * ‖x₀ - xStar‖ ^ 2 +
        72 * σ ^ 2 * (d : ℝ) / (T : ℝ) := by
  intro β α
  have hTrPos := trace_pos_of_posDef hd hH
  have hR2Pos : 0 < R ^ 2 :=
    lt_of_lt_of_le hTrPos (trace_covMatrix_le_of_hasFourthMoment hCov hFourth hFourthM hTrPos)
  have hR : R ≠ 0 := fun h ↦ by simp [h] at hR2Pos
  have hStatInt := matIntegrable_quadForm_inv_outer_of_fourth (H := covMatrix μ a₀) hFourth
  have hKd : (d : ℝ) ≤ κTil := dim_le_statConditionNumber hd hCov hStatInt hStat hH
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK1 : 1 ≤ κTil := hd1.trans hKd
  have hKpos : 0 < κTil := by linarith
  have hαPos : 0 < α := by dsimp only [α]; positivity
  have hβPos : 0 < β := by dsimp only [β]; positivity
  have hStepR : (α + 2 * β) * R ^ 2 ≤ 1 := by
    have hEq : (α + 2 * β) * R ^ 2 = 1 / (6 * κTil) + 2 / 3 := by
      dsimp only [α, β]; field_simp [hR, hKpos.ne']
    rw [hEq]
    have hDiv : 1 / (6 * κTil) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hStepK : α ≤ β / (2 * κTil) := by
    dsimp only [α, β]; rw [show (1 / (3 * R ^ 2)) / (2 * κTil) = 1 / (6 * κTil * R ^ 2) by ring]
  have hMain := theorem_main hIndep hIdent hH hCov hFourth hNoiseInt hBSq hMin
    hFourthM hNoise hStat hαPos hβPos hStepR hStepK x₀ hT
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hEq1 : 12 / (α * (T : ℝ) ^ 2) = 72 * κTil * R ^ 2 / (T : ℝ) ^ 2 := by
    dsimp only [α]; field_simp [hR, hKpos.ne', hTpos.ne']; ring
  have hEq2 : 48 / (β * (T : ℝ)) = 144 * R ^ 2 / (T : ℝ) := by
    dsimp only [β]; field_simp [hR, hTpos.ne']; ring
  rwa [hEq1, hEq2] at hMain
end SingleSampleMain

/-! ### Mini-Batch Averaged-Iterate Convergence (Mini-Batch Theorem 1 & Corollary) -/

section MinibatchMain
variable {m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (hm : 0 < m)
  {a : ℕ → Fin m → Ω' → Vec d} {b : ℕ → Fin m → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ}
  {xStar : Vec d}
  (hIndep : iIndepFun (fun (idx : ℕ × Fin m) ω ↦ (a idx.1 idx.2 ω, b idx.1 idx.2 ω)) P)
  (hIdent : ∀ t k, IdentDistrib (fun ω ↦ (a t k ω, b t k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
  (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ)
  (hMin : ∀ x : Vec d, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x)
include hm hIndep hIdent hH hCov hFourth hNoiseInt hBSq hMin

/-- Non-totalized mini-batch averaged-iterate excess-risk bound valid for all $T \ge 0$. -/
theorem expected_minibatch_avgIterate_excessRisk_le_succ {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ (m : ℝ)) (hStepK : α ≤ β * (m : ℝ) / (2 * κTil))
    (x₀ : Vec d) (T : ℕ) :
    ∫ ω, (popRisk μ a₀ b₀
        (acsgdMinibatchAvg α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ T) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (12 / (α * (T + 2 : ℝ) ^ 2)) (48 / (β * (T + 2 : ℝ))) * ‖x₀ - xStar‖ ^ 2 +
        72 * (σ ^ 2 / (m : ℝ)) * (d : ℝ) * (T : ℝ) ^ 3 /
          ((T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2) := by
  have hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0 :=
    expectVec_noiseEta_eq_zero_of_isMin (hIdent 0 ⟨0, hm⟩) hMin hCov hNoiseInt hBSq
  have hEq := integral_popRisk_sub_acsgdMinibatchAvg_eq hm hIndep hIdent hCov hFourth hNoiseInt
    hOpt hBSq α β x₀ T
  have hBV := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef)
    (minibatch_bias_variance_decomposition_avg hm hIndep hIdent hCov hFourth hNoiseInt hOpt
      α β x₀ T)
  rw [frobInner_smul_right, frobInner_add_right] at hBV
  have hBias := frobInner_upsilonMat_biasSumThetaMinibatch_le hm hIndep hIdent hH hCov
    hFourth hNoiseInt hOpt hFourthM hStat hα hβ hL hStepR hStepK x₀ T
  have hVar := frobInner_upsilonMat_varSumThetaMinibatch_le hm hIndep hIdent hH hCov
    hFourth hNoiseInt hOpt hFourthM hNoise hStat hα hβ hL hStepR hStepK T
  have hW : ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) = (T + 1 : ℝ) * (T + 2 : ℝ) / 2 :=
    sum_range_add_one_eq T
  have hT1 : (T + 1 : ℝ) ≠ 0 := by positivity
  have hT2 : (T + 2 : ℝ) ≠ 0 := by positivity
  have hScale : (1 / 2 : ℝ) * ((∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)) ^ 2)⁻¹ * 2 =
      4 / ((T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2) := by
    rw [hW]; field_simp [hT1, hT2]; norm_num
  have hC0 : (0 : ℝ) ≤ 4 / ((T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) ^ 2) := by positivity
  have hB1 := mul_le_mul_of_nonneg_left (hBV.trans (mul_le_mul_of_nonneg_left
    (add_le_add hBias hVar) (by norm_num : (0 : ℝ) ≤ 2))) (by positivity :
      (0 : ℝ) ≤ (1 / 2 : ℝ) * ((∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)) ^ 2)⁻¹)
  rw [← hEq, ← mul_assoc, hScale] at hB1
  refine hB1.trans_eq ?_
  rw [mul_add, ← mul_assoc, mul_min_of_nonneg _ _ hC0]
  congr 1
  · congr 1
    congr 1
    · field_simp [hα.ne', hT1, hT2]; norm_num
    · field_simp [hβ.ne', hT1, hT2]; norm_num
  · ring

/-- Mini-batch averaged-iterate convergence rate under the repaired spectral step-size
condition $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$ and without requiring
$\alpha \le \beta$: for any $T > 0$,
$$\mathbb{E}[\mathcal{R}(\bar{x}_T^{mb})] - \mathcal{R}(x_*) \le
\min\left\{\frac{12}{\alpha T^2}, \frac{48}{\beta T}\right\} \|x_0 - x_*\|^2 +
\frac{72 \sigma^2 d}{m T}.$$ -/
theorem theorem_minibatch_main {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ (m : ℝ)) (hStepK : α ≤ β * (m : ℝ) / (2 * κTil))
    (x₀ : Vec d) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (popRisk μ a₀ b₀
        (acsgdMinibatchAvg α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ T) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (12 / (α * (T : ℝ) ^ 2)) (48 / (β * (T : ℝ))) * ‖x₀ - xStar‖ ^ 2 +
        72 * σ ^ 2 * (d : ℝ) / ((m : ℝ) * (T : ℝ)) := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 := (expected_minibatch_avgIterate_excessRisk_le_succ hm hIndep hIdent hH hCov
    hFourth hNoiseInt hBSq hMin hFourthM hNoise hStat hα hβ hL hStepR hStepK x₀ T).trans
    (avg_bias_var_scale_le hT hα hβ (div_nonneg (sq_nonneg σ) hmPos.le)
      (‖x₀ - xStar‖ ^ 2) (sq_nonneg _))
  rwa [show 72 * (σ ^ 2 / (m : ℝ)) * (d : ℝ) / (T : ℝ) =
      72 * σ ^ 2 * (d : ℝ) / ((m : ℝ) * (T : ℝ)) by ring] at h1

/-- Mini-batch step-size corollary: for $m \le 2\tilde{\kappa}$ and
$m L \le R^2$ with $\mathbf{H} \preccurlyeq L I$, setting $\beta = \frac{m}{3 R^2}$ and
$\alpha = \frac{m^2}{6\tilde{\kappa} R^2}$ gives
$$\mathbb{E}[\mathcal{R}(\bar{x}_T^{mb})] - \mathcal{R}(x_*) \le
\min\left\{\frac{72 \tilde{\kappa} R^2}{m^2 T^2}, \frac{144 R^2}{m T}\right\}
\|x_0 - x_*\|^2 + \frac{72 \sigma^2 d}{m T}.$$ -/
theorem corollary_minibatch_main (hd : 0 < d) {R κTil σ L : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hSmooth : LoewnerLE (covMatrix μ a₀) (L • 1))
    (hmK : (m : ℝ) ≤ 2 * κTil) (hmL : (m : ℝ) * L ≤ R ^ 2)
    (x₀ : Vec d) {T : ℕ} (hT : 0 < T) :
    let β := (m : ℝ) / (3 * R ^ 2)
    let α := (m : ℝ) ^ 2 / (6 * κTil * R ^ 2)
    ∫ ω, (popRisk μ a₀ b₀
        (acsgdMinibatchAvg α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ T) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (72 * κTil * R ^ 2 / ((m : ℝ) ^ 2 * (T : ℝ) ^ 2))
          (144 * R ^ 2 / ((m : ℝ) * (T : ℝ))) * ‖x₀ - xStar‖ ^ 2 +
        72 * σ ^ 2 * (d : ℝ) / ((m : ℝ) * (T : ℝ)) := by
  intro β α
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hTrPos := trace_pos_of_posDef hd hH
  have hR2Pos : 0 < R ^ 2 :=
    lt_of_lt_of_le hTrPos (trace_covMatrix_le_of_hasFourthMoment hCov hFourth hFourthM hTrPos)
  have hR : R ≠ 0 := fun h ↦ by simp [h] at hR2Pos
  have hStatInt := matIntegrable_quadForm_inv_outer_of_fourth (H := covMatrix μ a₀) hFourth
  have hKd : (d : ℝ) ≤ κTil := dim_le_statConditionNumber hd hCov hStatInt hStat hH
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK1 : 1 ≤ κTil := hd1.trans hKd
  have hKpos : 0 < κTil := by linarith
  have hαPos : 0 < α := by dsimp only [α]; positivity
  have hβPos : 0 < β := by dsimp only [β]; positivity
  have hStepR : (α + 2 * β) * R ^ 2 ≤ (m : ℝ) := by
    have hEq : (α + 2 * β) * R ^ 2 = (m : ℝ) * ((m : ℝ) / (6 * κTil) + 2 / 3) := by
      dsimp only [α, β]; field_simp [hR, hKpos.ne']
    rw [hEq]
    have hDiv : (m : ℝ) / (6 * κTil) ≤ 1 / 3 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * κTil)).mpr (by linarith)
    nlinarith [hmPos.le]
  have hStepK : α ≤ β * (m : ℝ) / (2 * κTil) := by
    dsimp only [α, β]
    rw [show ((m : ℝ) / (3 * R ^ 2)) * (m : ℝ) / (2 * κTil) =
      (m : ℝ) ^ 2 / (6 * κTil * R ^ 2) by ring]
  have hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1 := by
    have hL1 : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) (((α + 2 * β) * L) • 1) := by
      rw [mul_smul]
      exact hSmooth.smul_of_nonneg (by positivity)
    have hL2 : (α + 2 * β) * L ≤ 1 := by
      have hAB : α + 2 * β ≤ (m : ℝ) / R ^ 2 := (le_div_iff₀ hR2Pos).mpr hStepR
      have hLnn : 0 ≤ L := by
        have hEig := eigenvalue_le_of_loewnerLE_smul_one hH hSmooth ⟨0, hd⟩
        exact (posDef_eigenvalues_pos hH ⟨0, hd⟩).le.trans hEig
      calc (α + 2 * β) * L ≤ ((m : ℝ) / R ^ 2) * L := mul_le_mul_of_nonneg_right hAB hLnn
        _ = (m : ℝ) * L / R ^ 2 := by ring
        _ ≤ 1 := (div_le_one hR2Pos).mpr hmL
    refine hL1.trans ?_
    rw [loewnerLE_iff]; nth_rw 1 [← one_smul ℝ (1 : Mat d)]; rw [← sub_smul]
    exact PosSemidef.one.smul (by linarith)
  have hMain := theorem_minibatch_main hm hIndep hIdent hH hCov hFourth hNoiseInt hBSq
    hMin hFourthM hNoise hStat hαPos hβPos hL hStepR hStepK x₀ hT
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hEq1 : 12 / (α * (T : ℝ) ^ 2) = 72 * κTil * R ^ 2 / ((m : ℝ) ^ 2 * (T : ℝ) ^ 2) := by
    dsimp only [α]; field_simp [hR, hKpos.ne', hTpos.ne', hmPos.ne']; ring
  have hEq2 : 48 / (β * (T : ℝ)) = 144 * R ^ 2 / ((m : ℝ) * (T : ℝ)) := by
    dsimp only [β]; field_simp [hR, hTpos.ne', hmPos.ne']; ring
  rwa [hEq1, hEq2] at hMain
end MinibatchMain

/-! ### Last-Iterate Convergence (Theorem 3 & Corollaries) -/

section LastIterateMain
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω' → Vec d} {b : ℕ → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
  (hIndep : iIndepFun (fun k ω ↦ (a k ω, b k ω)) P)
  (hIdent : ∀ k, IdentDistrib (fun ω ↦ (a k ω, b k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
  (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ)
  (hMin : ∀ x : Vec d, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x)
include hIndep hIdent hH hCov hFourth hNoiseInt hBSq hMin

/-- Non-totalized last-iterate excess-risk bound valid for all $t \ge 0$. -/
theorem expected_lastIterate_excessRisk_le_succ {κ σ α β : ℝ}
    (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ) (hKurt : HasUniformKurtosis μ a₀ κ)
    (hα : 0 < α) (hβ : 0 < β) (hStepTrace : κ * (α + 2 * β) * (covMatrix μ a₀).trace ≤ 1)
    (hStepDim : α ≤ β / (2 * κ * (d : ℝ))) (x₀ : Vec d) (t : ℕ) :
    ∫ ω, (popRisk μ a₀ b₀ (acsgdX α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ t) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (3 / (α * (t + 1 : ℝ) ^ 2)) (24 / (β * (t + 1 : ℝ))) * ‖x₀ - xStar‖ ^ 2 +
        2 * ((t : ℝ) ^ 2 / (t + 1 : ℝ) ^ 2) *
          ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β) * σ ^ 2 := by
  have hd : 0 < d := by
    by_contra hd0
    have hdZ : d = 0 := Nat.eq_zero_of_not_pos hd0
    simp [hdZ] at hStepDim; linarith
  have hTrPos := trace_pos_of_posDef hd hH
  have hK1 : 1 ≤ κ := one_le_kurtosis_of_hasUniformKurtosis hCov hFourth hKurt hTrPos
  have hKpos : 0 < κ := by linarith
  have hFourthM := hasFourthMoment_of_hasUniformKurtosis μ a₀ κ hKurt hKpos.le hH.posSemidef
  have hStat := hasStatConditionNumber_of_hasUniformKurtosis μ a₀ κ hKurt hH
  have hStepR : (α + 2 * β) * (Real.sqrt (κ * (covMatrix μ a₀).trace)) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (mul_nonneg hKpos.le hTrPos.le)]; linarith
  have hStepK : α ≤ β / (2 * (κ * (d : ℝ))) := by rwa [← mul_assoc]
  have hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0 :=
    expectVec_noiseEta_eq_zero_of_isMin (hIdent 0) hMin hCov hNoiseInt hBSq
  have hEq := integral_popRisk_sub_acsgdX_eq hIndep hIdent hCov hFourth hNoiseInt hOpt hBSq
    α β x₀ t
  have hBV := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef)
    (bias_variance_decomposition_last hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀ t)
  rw [frobInner_smul_right, frobInner_add_right] at hBV
  have hIndA : iIndepFun a P := hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hIdA : ∀ k, IdentDistrib (a k) a₀ P μ := fun k ↦ (hIdent k).comp measurable_fst
  have hBias := frobInner_upsilonMat_biasTheta_le hIndA hIdA hH hCov hFourth hKurt hα hβ
    hStepTrace hStepDim x₀ xStar t
  have hVar := frobInner_upsilonMat_varTheta_le hIndep hIdent hH hCov hFourth hNoiseInt hOpt
    hFourthM hNoise hStat hα hβ hStepR hStepK t
  have hC0 : (0 : ℝ) ≤ ((t + 1 : ℝ) ^ 2)⁻¹ := by positivity
  have hT1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have hB1 := mul_le_mul_of_nonneg_left (hBV.trans (mul_le_mul_of_nonneg_left
    (add_le_add hBias hVar) (by norm_num : (0 : ℝ) ≤ 2)))
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((t + 1 : ℝ) ^ 2)⁻¹)
  rw [← hEq, ← mul_assoc, show (1 / 2 : ℝ) * ((t + 1 : ℝ) ^ 2)⁻¹ * 2 = ((t + 1 : ℝ) ^ 2)⁻¹ by
    ring] at hB1
  refine hB1.trans_eq ?_
  rw [mul_add, ← mul_assoc, mul_min_of_nonneg _ _ hC0]
  congr 1
  · congr 1
    congr 1
    · field_simp [hα.ne', hT1]
    · field_simp [hβ.ne', hT1]
  · field_simp [hβ.ne', hT1]

/-- Last-iterate convergence rate: for any $t > 0$, under noise-covariance and uniform-kurtosis
bounds with $\kappa (\alpha + 2\beta) \mathrm{Tr}(\mathbf{H}) \le 1$ and
$\alpha \le \frac{\beta}{2\kappa d}$,
$$\mathbb{E}[\mathcal{R}(x_t)] - \mathcal{R}(x_*) \le
\min\left\{\frac{3}{\alpha t^2}, \frac{24}{\beta t}\right\} \|x_0 - x_*\|^2 +
2\left((\alpha + 2\beta)\mathrm{Tr}(\mathbf{H}) + \frac{2\alpha d}{\beta}\right)\sigma^2.$$ -/
theorem theorem_lastIterate {κ σ α β : ℝ}
    (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ) (hKurt : HasUniformKurtosis μ a₀ κ)
    (hα : 0 < α) (hβ : 0 < β) (hStepTrace : κ * (α + 2 * β) * (covMatrix μ a₀).trace ≤ 1)
    (hStepDim : α ≤ β / (2 * κ * (d : ℝ))) (x₀ : Vec d) {t : ℕ} (ht : 0 < t) :
    ∫ ω, (popRisk μ a₀ b₀ (acsgdX α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ t) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (3 / (α * (t : ℝ) ^ 2)) (24 / (β * (t : ℝ))) * ‖x₀ - xStar‖ ^ 2 +
        2 * ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β) * σ ^ 2 := by
  have h1 := expected_lastIterate_excessRisk_le_succ hIndep hIdent hH hCov hFourth hNoiseInt hBSq
    hMin hNoise hKurt hα hβ hStepTrace hStepDim x₀ t
  have htPos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have htLe : (t : ℝ) ≤ (t + 1 : ℝ) := by linarith
  have hBias : min (3 / (α * (t + 1 : ℝ) ^ 2)) (24 / (β * (t + 1 : ℝ))) ≤
      min (3 / (α * (t : ℝ) ^ 2)) (24 / (β * (t : ℝ))) :=
    min_le_min
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hα (sq_pos_of_pos htPos))
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) htLe) hα.le))
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hβ htPos)
        (mul_le_mul_of_nonneg_left htLe hβ.le))
  have hRatio : (t : ℝ) ^ 2 / (t + 1 : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith)
  have hCoeff : 0 ≤ 2 * ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β) * σ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (by linarith) hH.posSemidef.trace_nonneg) (by positivity))) (sq_nonneg σ)
  have hVar : 2 * ((t : ℝ) ^ 2 / (t + 1 : ℝ) ^ 2) *
        ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β) * σ ^ 2 ≤
      2 * ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β) * σ ^ 2 := by
    rw [show 2 * ((t : ℝ) ^ 2 / (t + 1 : ℝ) ^ 2) *
          ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β) * σ ^ 2 =
        ((t : ℝ) ^ 2 / (t + 1 : ℝ) ^ 2) *
          (2 * ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β) * σ ^ 2) by ring]
    exact mul_le_of_le_one_left hCoeff hRatio
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right hBias (sq_nonneg _)) hVar)

/-- Last-iterate step-size corollary: setting
$\beta = \frac{1}{3\kappa \mathrm{Tr}(\mathbf{H})}$ and
$\alpha = \frac{1}{6 d \kappa^2 \mathrm{Tr}(\mathbf{H})}$ yields
$$\mathbb{E}[\mathcal{R}(x_t)] - \mathcal{R}(x_*) \le
\min\left\{\frac{18 \kappa^2 d \mathrm{Tr}(\mathbf{H})}{t^2},
\frac{144 \kappa \mathrm{Tr}(\mathbf{H})}{t}\right\} \|x_0 - x_*\|^2 +
\frac{4}{\kappa} \sigma^2.$$ -/
theorem corollary_lastIterate (hd : 0 < d) {κ σ : ℝ}
    (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ) (hKurt : HasUniformKurtosis μ a₀ κ)
    (x₀ : Vec d) {t : ℕ} (ht : 0 < t) :
    let trH := (covMatrix μ a₀).trace
    let β := 1 / (3 * κ * trH)
    let α := 1 / (6 * (d : ℝ) * κ ^ 2 * trH)
    ∫ ω, (popRisk μ a₀ b₀ (acsgdX α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ t) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (18 * κ ^ 2 * (d : ℝ) * trH / (t : ℝ) ^ 2) (144 * κ * trH / (t : ℝ)) *
          ‖x₀ - xStar‖ ^ 2 +
        (4 / κ) * σ ^ 2 := by
  intro trH β α
  have hTrPos : 0 < trH := trace_pos_of_posDef hd hH
  have hK1 : 1 ≤ κ := one_le_kurtosis_of_hasUniformKurtosis hCov hFourth hKurt hTrPos
  have hKpos : 0 < κ := by linarith
  have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hαPos : 0 < α := by dsimp only [α]; positivity
  have hβPos : 0 < β := by dsimp only [β]; positivity
  have hStepTrace : κ * (α + 2 * β) * trH ≤ 1 := by
    have hEq : κ * (α + 2 * β) * trH = 1 / (6 * (d : ℝ) * κ) + 2 / 3 := by
      dsimp only [α, β]; field_simp [hdPos.ne', hKpos.ne', hTrPos.ne']
    rw [hEq]
    have hDK : 1 ≤ (d : ℝ) * κ := by nlinarith
    have hDiv : 1 / (6 * (d : ℝ) * κ) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hStepDim : α ≤ β / (2 * κ * (d : ℝ)) := by
    dsimp only [α, β]
    rw [show (1 / (3 * κ * trH)) / (2 * κ * (d : ℝ)) = 1 / (6 * (d : ℝ) * κ ^ 2 * trH) by ring]
  have hThm := theorem_lastIterate hIndep hIdent hH hCov hFourth hNoiseInt hBSq hMin
    hNoise hKurt hαPos hβPos hStepTrace hStepDim x₀ ht
  have htPos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hBias1 : 3 / (α * (t : ℝ) ^ 2) = 18 * κ ^ 2 * (d : ℝ) * trH / (t : ℝ) ^ 2 := by
    dsimp only [α]; field_simp [hdPos.ne', hKpos.ne', hTrPos.ne', htPos.ne']; ring
  have hBias2 : 24 / (β * (t : ℝ)) ≤ 144 * κ * trH / (t : ℝ) := by
    rw [show 24 / (β * (t : ℝ)) = 72 * κ * trH / (t : ℝ) by
      dsimp only [β]; field_simp [hKpos.ne', hTrPos.ne', htPos.ne']; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_pos hKpos hTrPos]) htPos.le
  have hVarC : 2 * ((α + 2 * β) * trH + 2 * α * (d : ℝ) / β) ≤ 4 / κ := by
    have hEq : 2 * ((α + 2 * β) * trH + 2 * α * (d : ℝ) / β) =
        1 / (3 * (d : ℝ) * κ ^ 2) + 10 / (3 * κ) := by
      dsimp only [α, β]; field_simp [hdPos.ne', hKpos.ne', hTrPos.ne']; ring
    rw [hEq]
    have hDK : κ ≤ (d : ℝ) * κ ^ 2 := by nlinarith
    have h1 : 1 / (3 * (d : ℝ) * κ ^ 2) ≤ 1 / (3 * κ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (3 * κ) + 10 / (3 * κ) ≤ 4 / κ := by
      rw [← sub_nonneg, show 4 / κ - (1 / (3 * κ) + 10 / (3 * κ)) = 1 / (3 * κ) by ring]
      positivity
    linarith
  have hBias : min (3 / (α * (t : ℝ) ^ 2)) (24 / (β * (t : ℝ))) ≤
      min (18 * κ ^ 2 * (d : ℝ) * trH / (t : ℝ) ^ 2) (144 * κ * trH / (t : ℝ)) :=
    min_le_min hBias1.le hBias2
  exact hThm.trans (add_le_add (mul_le_mul_of_nonneg_right hBias (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hVarC (sq_nonneg σ)))
end LastIterateMain

/-- Noiseless last-iterate corollary: when $b_0 = \langle x_*, a_0 \rangle$ almost surely
($\sigma = 0$), the last iterate converges at the pure $O(\kappa d / t^2)$ bias rate without
averaging. -/
theorem corollary_lastIterate_noiseless {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℕ → Ω' → Vec d} {b : ℕ → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
    (hd : 0 < d)
    (hIndep : iIndepFun (fun k ω ↦ (a k ω, b k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (a k ω, b k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
    (hH : (covMatrix μ a₀).PosDef)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    {κ : ℝ} (hKurt : HasUniformKurtosis μ a₀ κ)
    (hNoiseless : ∀ᵐ ω ∂μ, b₀ ω = ⟪xStar, a₀ ω⟫) (x₀ : Vec d) {t : ℕ} (ht : 0 < t) :
    let trH := (covMatrix μ a₀).trace
    let β := 1 / (3 * κ * trH)
    let α := 1 / (6 * (d : ℝ) * κ ^ 2 * trH)
    ∫ ω, (popRisk μ a₀ b₀ (acsgdX α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ t) -
        popRisk μ a₀ b₀ xStar) ∂P ≤
      min (18 * κ ^ 2 * (d : ℝ) * trH / (t : ℝ) ^ 2) (144 * κ * trH / (t : ℝ)) *
        ‖x₀ - xStar‖ ^ 2 := by
  have hEtaZ : ∀ᵐ ω ∂μ, noiseEta xStar (a₀ ω) (b₀ ω) = 0 := by
    filter_upwards [hNoiseless] with ω hω
    simp [noiseEta_def, hω]
  have hNoiseInt : MatIntegrable μ
      (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) := fun i j ↦
    (integrable_zero Ω ℝ μ).congr <| by
      filter_upwards [hEtaZ] with ω hω; simp [hω]
  have hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ :=
    (integrable_inner_sq_of_matIntegrable_outer hCov xStar).congr <| by
      filter_upwards [hNoiseless] with ω hω; simp [hω]
  have hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0 := by
    ext i; simp only [expectVec_apply]
    rw [integral_eq_zero_of_ae (by filter_upwards [hEtaZ] with ω hω; simp [hω])]; simp
  have hEtaA : VecIntegrable μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) := fun i ↦
    (integrable_zero Ω ℝ μ).congr <| by
      filter_upwards [hEtaZ] with ω hω; simp [hω]
  have hEtaSq : Integrable (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2) μ :=
    (integrable_zero Ω ℝ μ).congr <| by
      filter_upwards [hEtaZ] with ω hω; simp [hω]
  have hMin : ∀ x : Vec d, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x := fun x ↦
    popRisk_le_popRisk μ a₀ b₀ x xStar hOpt hCov hEtaA hEtaSq
  have hNoise0 : HasNoiseCovariance μ a₀ b₀ xStar 0 := by
    rw [hasNoiseCovariance_iff, loewnerLE_iff]
    have hZ : expectMat μ
        (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) = 0 := by
      ext i j; simp only [expectMat_apply, Matrix.zero_apply]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hEtaZ] with ω hω; simp [hω]
    simp [hZ, PosSemidef.zero]
  simpa using corollary_lastIterate hIndep hIdent hH hCov hFourth hNoiseInt hBSq hMin
    hd hNoise0 hKurt x₀ ht

/-! ### Joint Non-Vacuity Witnesses (`d = 2`, Anisotropic Hessian, `Measure.infinitePi`) -/

section NonVacuity

private def nvMu : Measure (Fin 2 × Fin 2) := (1 / 4 : ENNReal) • Measure.count

private noncomputable def nvA0 : Fin 2 × Fin 2 → Vec 2
  | (0, _) => WithLp.toLp 2 ![1, 0]
  | (1, _) => WithLp.toLp 2 ![0, 2]

private noncomputable def nvXStar : Vec 2 := WithLp.toLp 2 ![1, 1]

private noncomputable def nvB0 (ω : Fin 2 × Fin 2) : ℝ :=
  ⟪nvXStar, nvA0 ω⟫ + if ω.2 = 0 then 1 else -1

private lemma nvMu_isProb : IsProbabilityMeasure nvMu := ⟨by
  simp only [nvMu, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_prod, Fintype.card_fin]
  norm_num [one_div]
  exact ENNReal.inv_mul_cancel (a := (4 : ENNReal)) (by norm_num) (by norm_num)⟩

private lemma integral_nvMu (f : Fin 2 × Fin 2 → ℝ) :
    ∫ ω, f ω ∂nvMu = (1 / 4 : ℝ) * ∑ ω : Fin 2 × Fin 2, f ω := by
  rw [nvMu, integral_smul_measure, integral_count]; simp [ENNReal.toReal_inv]

private lemma nvCov_eq : covMatrix nvMu nvA0 = Matrix.of ![![1 / 2, 0], ![0, 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [covMatrix_apply, integral_nvMu, Fintype.sum_prod_type, Fin.sum_univ_two, nvA0] <;>
    norm_num

private lemma nvCov_posDef : (covMatrix nvMu nvA0).PosDef := by
  rw [nvCov_eq]
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp))
    fun x hx ↦ ?_
  have hQ : star x ⬝ᵥ (Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 2]]) *ᵥ x =
      (1 / 2 : ℝ) * x 0 ^ 2 + 2 * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hQ]
  have hNe : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rcases hNe with h0 | h1
  · have := sq_pos_of_ne_zero h0
    linarith [sq_nonneg (x 1)]
  · have := sq_pos_of_ne_zero h1
    linarith [sq_nonneg (x 0)]

/-- Joint non-vacuity witness instantiating `theorem_main`, `corollary_main`,
`theorem_minibatch_main`, `corollary_minibatch_main`, `theorem_lastIterate`, and
`corollary_lastIterate` simultaneously on a concrete anisotropic $d = 2$ noisy least-squares
model ($\mathbf{H} = \mathrm{diag}(1/2, 2)$, $\sigma = 1$, $R = 2$, $\tilde{\kappa} = 2$,
$\kappa = 2$, $x_0 = 0 \neq x_* = (1, 1)^\top$) over infinite i.i.d. product spaces
(`Measure.infinitePi`). -/
theorem joint_nonvacuity_single_and_minibatch :
    ∃ (Ω Ω' Ω'' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (_ : MeasurableSpace Ω'') (μ : Measure Ω) (P : Measure Ω') (Pmb : Measure Ω'')
      (a₀ : Ω → Vec 2) (b₀ : Ω → ℝ) (a : ℕ → Ω' → Vec 2) (b : ℕ → Ω' → ℝ)
      (amb : ℕ → Fin 2 → Ω'' → Vec 2) (bmb : ℕ → Fin 2 → Ω'' → ℝ) (x₀ xStar : Vec 2),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure Pmb ∧
      iIndepFun (fun k ω ↦ (a k ω, b k ω)) P ∧
      (∀ k, IdentDistrib (fun ω ↦ (a k ω, b k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ) ∧
      iIndepFun (fun (idx : ℕ × Fin 2) ω ↦ (amb idx.1 idx.2 ω, bmb idx.1 idx.2 ω)) Pmb ∧
      (∀ t k, IdentDistrib (fun ω ↦ (amb t k ω, bmb t k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) Pmb μ) ∧
      (covMatrix μ a₀).PosDef ∧ covMatrix μ a₀ ≠ (1 / 2 : ℝ) • 1 ∧ x₀ ≠ xStar ∧
      MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)) ∧
      MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) ∧
      MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) ∧
      Integrable (fun ω ↦ (b₀ ω) ^ 2) μ ∧
      (∀ x : Vec 2, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x) ∧
      HasFourthMoment μ a₀ 2 ∧ HasNoiseCovariance μ a₀ b₀ xStar 1 ∧
      HasStatConditionNumber μ a₀ 2 ∧ HasUniformKurtosis μ a₀ 2 ∧
      LoewnerLE (covMatrix μ a₀) ((2 : ℝ) • 1) ∧
      LoewnerLE (((1 / 20 : ℝ) + 2 * (1 / 10 : ℝ)) • covMatrix μ a₀) 1 := by
  have _ : IsProbabilityMeasure nvMu := nvMu_isProb
  let P : Measure (ℕ → Fin 2 × Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ nvMu)
  let Pmb : Measure ((ℕ × Fin 2) → Fin 2 × Fin 2) := Measure.infinitePi (fun _ : ℕ × Fin 2 ↦ nvMu)
  have _ : IsProbabilityMeasure P := inferInstance
  have _ : IsProbabilityMeasure Pmb := inferInstance
  let a : ℕ → (ℕ → Fin 2 × Fin 2) → Vec 2 := fun k ω ↦ nvA0 (ω k)
  let b : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ := fun k ω ↦ nvB0 (ω k)
  let amb : ℕ → Fin 2 → ((ℕ × Fin 2) → Fin 2 × Fin 2) → Vec 2 := fun t k ω ↦ nvA0 (ω (t, k))
  let bmb : ℕ → Fin 2 → ((ℕ × Fin 2) → Fin 2 × Fin 2) → ℝ := fun t k ω ↦ nvB0 (ω (t, k))
  have hMeas0 : Measurable (fun ω ↦ (nvA0 ω, nvB0 ω)) := measurable_of_finite _
  have hIndep : iIndepFun (fun k ω ↦ (a k ω, b k ω)) P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) ω ↦ (nvA0 ω, nvB0 ω)) fun _ ↦ hMeas0
  have hIdent : ∀ k, IdentDistrib (fun ω ↦ (a k ω, b k ω)) (fun ω ↦ (nvA0 ω, nvB0 ω)) P nvMu :=
    fun k ↦
      { aemeasurable_fst := (hMeas0.comp (measurable_pi_apply k)).aemeasurable
        aemeasurable_snd := hMeas0.aemeasurable
        map_eq := by
          change P.map ((fun ω ↦ (nvA0 ω, nvB0 ω)) ∘ Function.eval k) = nvMu.map _
          rw [← Measure.map_map hMeas0 (measurable_pi_apply k),
            (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nvMu) k).map_eq] }
  have hIndepMb :
      iIndepFun (fun (idx : ℕ × Fin 2) ω ↦ (amb idx.1 idx.2 ω, bmb idx.1 idx.2 ω)) Pmb :=
    iIndepFun_infinitePi (X := fun (_ : ℕ × Fin 2) ω ↦ (nvA0 ω, nvB0 ω)) fun _ ↦ hMeas0
  have hIdentMb : ∀ t k, IdentDistrib (fun ω ↦ (amb t k ω, bmb t k ω))
      (fun ω ↦ (nvA0 ω, nvB0 ω)) Pmb nvMu := fun t k ↦
    { aemeasurable_fst := (hMeas0.comp (measurable_pi_apply (t, k))).aemeasurable
      aemeasurable_snd := hMeas0.aemeasurable
      map_eq := by
        change Pmb.map ((fun ω ↦ (nvA0 ω, nvB0 ω)) ∘ Function.eval (t, k)) = nvMu.map _
        rw [← Measure.map_map hMeas0 (measurable_pi_apply (t, k)),
          (measurePreserving_eval_infinitePi (fun _ : ℕ × Fin 2 ↦ nvMu) (t, k)).map_eq] }
  have hCov : MatIntegrable nvMu (fun ω ↦ outer (nvA0 ω) (nvA0 ω)) :=
    fun _ _ ↦ Integrable.of_finite
  have hFourth : MatIntegrable nvMu (fun ω ↦ ‖nvA0 ω‖ ^ 2 • outer (nvA0 ω) (nvA0 ω)) :=
    fun _ _ ↦ Integrable.of_finite
  have hNoiseInt : MatIntegrable nvMu
      (fun ω ↦ (noiseEta nvXStar (nvA0 ω) (nvB0 ω)) ^ 2 • outer (nvA0 ω) (nvA0 ω)) :=
    fun _ _ ↦ Integrable.of_finite
  have hBA : VecIntegrable nvMu (fun ω ↦ nvB0 ω • nvA0 ω) := fun _ ↦ Integrable.of_finite
  have hBSq : Integrable (fun ω ↦ (nvB0 ω) ^ 2) nvMu := Integrable.of_finite
  have hOpt : expectVec nvMu (fun ω ↦ noiseEta nvXStar (nvA0 ω) (nvB0 ω) • nvA0 ω) = 0 := by
    ext i; fin_cases i <;>
      simp [expectVec_apply, integral_nvMu, Fintype.sum_prod_type, Fin.sum_univ_two,
        noiseEta_def, nvA0, nvB0]
  have hMin : ∀ x : Vec 2, popRisk nvMu nvA0 nvB0 nvXStar ≤ popRisk nvMu nvA0 nvB0 x :=
    (isMin_popRisk_iff_expectVec_noiseEta_eq_zero nvXStar hCov hBA hBSq).mpr hOpt
  have hAniso : covMatrix nvMu nvA0 ≠ (1 / 2 : ℝ) • 1 := fun hEq ↦ by
    have h11 := congr_fun (congr_fun hEq 1) 1
    rw [nvCov_eq] at h11
    norm_num at h11
  have hXNe : (0 : Vec 2) ≠ nvXStar := fun hEq ↦ by
    have h0 := congr_arg (fun v : Vec 2 ↦ v 0) hEq
    simp [nvXStar] at h0
  have hFourthM : HasFourthMoment nvMu nvA0 2 := by
    rw [hasFourthMoment_iff, loewnerLE_iff, nvCov_eq]
    have hE : expectMat nvMu (fun ω ↦ ‖nvA0 ω‖ ^ 2 • outer (nvA0 ω) (nvA0 ω)) =
        Matrix.of ![![1 / 2, 0], ![0, 8]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [expectMat_apply, outer_apply, norm_sq_eq_sum, integral_nvMu,
          Fintype.sum_prod_type, Fin.sum_univ_two, nvA0] <;> norm_num
    rw [hE]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp)) fun x ↦ ?_
    have hQ : star x ⬝ᵥ (((2 : ℝ) ^ 2 • Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 2]]) -
          Matrix.of ![![1 / 2, 0], ![0, 8]]) *ᵥ x = (3 / 2 : ℝ) * x 0 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hQ]; positivity
  have hNoiseC : HasNoiseCovariance nvMu nvA0 nvB0 nvXStar 1 := by
    rw [hasNoiseCovariance_iff, loewnerLE_iff]
    have hEtaSq : ∀ ω, (noiseEta nvXStar (nvA0 ω) (nvB0 ω)) ^ 2 = 1 := fun ω ↦ by
      simp only [noiseEta_def, nvB0, add_sub_cancel_left]; split_ifs <;> norm_num
    have hE : expectMat nvMu
        (fun ω ↦ (noiseEta nvXStar (nvA0 ω) (nvB0 ω)) ^ 2 • outer (nvA0 ω) (nvA0 ω)) =
        covMatrix nvMu nvA0 := by
      simp_rw [hEtaSq, one_smul, covMatrix_def]
    rw [hE, one_pow, one_smul, sub_self]; exact PosSemidef.zero
  have hStat : HasStatConditionNumber nvMu nvA0 2 := by
    rw [hasStatConditionNumber_iff, loewnerLE_iff, nvCov_eq]
    have hInv :
        (Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 2]])⁻¹ = Matrix.of ![![2, 0], ![0, 1 / 2]] := by
      rw [Matrix.inv_eq_right_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hInv]
    have hE : expectMat nvMu (fun ω ↦
        quadForm (Matrix.of ![![(2 : ℝ), 0], ![0, 1 / 2]]) (nvA0 ω) • outer (nvA0 ω) (nvA0 ω)) =
        (2 : ℝ) • Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [expectMat_apply, outer_apply, quadForm_eq_sum, integral_nvMu,
          Fintype.sum_prod_type, Fin.sum_univ_two, nvA0] <;> norm_num
    rw [hE, sub_self]; exact PosSemidef.zero
  have hKurt : HasUniformKurtosis nvMu nvA0 2 := by
    rw [hasUniformKurtosis_iff]
    intro M hM
    rw [loewnerLE_iff, nvCov_eq]
    have hM00 : 0 ≤ M 0 0 := by simpa [dotProduct, Matrix.mulVec] using
      hM.dotProduct_mulVec_nonneg ![1, 0]
    have hM11 : 0 ≤ M 1 1 := by simpa [dotProduct, Matrix.mulVec] using
      hM.dotProduct_mulVec_nonneg ![0, 1]
    have hE : expectMat nvMu (fun ω ↦ quadForm M (nvA0 ω) • outer (nvA0 ω) (nvA0 ω)) =
        Matrix.of ![![M 0 0 / 2, 0], ![0, 8 * M 1 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [expectMat_apply, outer_apply, quadForm_eq_sum, integral_nvMu,
          Fintype.sum_prod_type, Fin.sum_univ_two, nvA0] <;> ring
    have hTrM : (M * Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 2]]).trace =
        M 0 0 / 2 + 2 * M 1 1 := by
      simp [trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hE, hTrM]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp)) fun x ↦ ?_
    have hQ : star x ⬝ᵥ (((2 * (M 0 0 / 2 + 2 * M 1 1)) •
          Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 2]]) -
          Matrix.of ![![M 0 0 / 2, 0], ![0, 8 * M 1 1]]) *ᵥ x =
        (2 * M 1 1) * x 0 ^ 2 + (2 * M 0 0) * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hQ]; positivity
  have hSmooth : LoewnerLE (covMatrix nvMu nvA0) ((2 : ℝ) • 1) := by
    rw [loewnerLE_iff, nvCov_eq]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp)) fun x ↦ ?_
    have hQ : star x ⬝ᵥ (((2 : ℝ) • (1 : Mat 2)) -
          Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 2]]) *ᵥ x = (3 / 2 : ℝ) * x 0 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hQ]; positivity
  have hStepMb : LoewnerLE (((1 / 20 : ℝ) + 2 * (1 / 10 : ℝ)) • covMatrix nvMu nvA0) 1 := by
    rw [loewnerLE_iff, nvCov_eq]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp)) fun x ↦ ?_
    have hQ : star x ⬝ᵥ ((1 : Mat 2) - (((1 / 20 : ℝ) + 2 * (1 / 10 : ℝ)) •
          Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 2]])) *ᵥ x =
        (7 / 8 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hQ]; positivity
  exact ⟨Fin 2 × Fin 2, ℕ → Fin 2 × Fin 2, (ℕ × Fin 2) → Fin 2 × Fin 2,
    inferInstance, inferInstance, inferInstance, nvMu, P, Pmb, nvA0, nvB0, a, b, amb, bmb,
    0, nvXStar, inferInstance, inferInstance, inferInstance, hIndep, hIdent, hIndepMb, hIdentMb,
    nvCov_posDef, hAniso, hXNe, hCov, hFourth, hNoiseInt, hBSq, hMin,
    hFourthM, hNoiseC, hStat, hKurt, hSmooth, hStepMb⟩

/-- Direct instantiation of `theorem_main`, `corollary_main`, `theorem_minibatch_main`,
`corollary_minibatch_main`, `theorem_lastIterate`, and `corollary_lastIterate` on the
concrete anisotropic $d = 2$ `Measure.infinitePi` model (confirming joint non-vacuity). -/
theorem joint_nonvacuity_bounds {T : ℕ} (hT : 0 < T) :
    ∃ (Ω Ω' Ω'' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (_ : MeasurableSpace Ω'') (μ : Measure Ω) (P : Measure Ω') (Pmb : Measure Ω'')
      (a₀ : Ω → Vec 2) (b₀ : Ω → ℝ) (a : ℕ → Ω' → Vec 2) (b : ℕ → Ω' → ℝ)
      (amb : ℕ → Fin 2 → Ω'' → Vec 2) (bmb : ℕ → Fin 2 → Ω'' → ℝ) (x₀ xStar : Vec 2),
      x₀ ≠ xStar ∧ (covMatrix μ a₀) ≠ (1 / 2 : ℝ) • 1 ∧
      ∫ ω, (popRisk μ a₀ b₀ (acsgdAvg (1 / 100) (1 / 25) (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ T) -
          popRisk μ a₀ b₀ xStar) ∂P ≤
        min (12 / ((1 / 100 : ℝ) * (T : ℝ) ^ 2)) (48 / ((1 / 25 : ℝ) * (T : ℝ))) *
          ‖x₀ - xStar‖ ^ 2 + 72 * (1 : ℝ) ^ 2 * 2 / (T : ℝ) ∧
      ∫ ω, (popRisk μ a₀ b₀
          (acsgdMinibatchAvg (1 / 20) (1 / 10)
            (fun t k ↦ amb t k ω) (fun t k ↦ bmb t k ω) x₀ T) -
          popRisk μ a₀ b₀ xStar) ∂Pmb ≤
        min (12 / ((1 / 20 : ℝ) * (T : ℝ) ^ 2)) (48 / ((1 / 10 : ℝ) * (T : ℝ))) *
          ‖x₀ - xStar‖ ^ 2 + 72 * (1 : ℝ) ^ 2 * 2 / ((2 : ℝ) * (T : ℝ)) ∧
      ∫ ω, (popRisk μ a₀ b₀ (acsgdX (1 / 200) (1 / 20) (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ T) -
          popRisk μ a₀ b₀ xStar) ∂P ≤
        min (3 / ((1 / 200 : ℝ) * (T : ℝ) ^ 2)) (24 / ((1 / 20 : ℝ) * (T : ℝ))) *
          ‖x₀ - xStar‖ ^ 2 +
          2 * (((1 / 200 : ℝ) + 2 * (1 / 20 : ℝ)) * (covMatrix μ a₀).trace +
            2 * (1 / 200 : ℝ) * 2 / (1 / 20 : ℝ)) * (1 : ℝ) ^ 2 := by
  obtain ⟨Ω, Ω', Ω'', _, _, _, μ, P, Pmb, a₀, b₀, a, b, amb, bmb, x₀, xStar,
    _, _, _, hIndep, hIdent, hIndepMb, hIdentMb, hH, hAniso, hXNe,
    hCov, hFourth, hNoiseInt, hBSq, hMin, hFourthM, hNoiseC, hStat, hKurt,
    _, hStepMb⟩ := joint_nonvacuity_single_and_minibatch
  have hTrLe : (covMatrix μ a₀).trace ≤ 4 := by
    have := trace_covMatrix_le_of_hasFourthMoment hCov hFourth hFourthM
      (trace_pos_of_posDef (by norm_num : 0 < 2) hH)
    linarith [this]
  refine ⟨Ω, Ω', Ω'', _, _, _, μ, P, Pmb, a₀, b₀, a, b, amb, bmb, x₀, xStar, hXNe, hAniso,
    theorem_main hIndep hIdent hH hCov hFourth hNoiseInt hBSq hMin hFourthM hNoiseC hStat
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) x₀ hT,
    theorem_minibatch_main (by norm_num : 0 < 2) hIndepMb hIdentMb hH hCov hFourth
      hNoiseInt hBSq hMin hFourthM hNoiseC hStat (by norm_num) (by norm_num) hStepMb
      (by norm_num) (by norm_num) x₀ hT,
    theorem_lastIterate hIndep hIdent hH hCov hFourth hNoiseInt hBSq hMin hNoiseC hKurt
      (by norm_num) (by norm_num) (by nlinarith) (by norm_num) x₀ hT⟩
end NonVacuity

end Papers.arxiv_2203_01744

end
