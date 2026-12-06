module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongdong Liu, Ting Hu, and Xifu Liu,
   "Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson
   Acceleration for Solving Multi-linear Systems", arXiv:2211.10857v2,
   https://arxiv.org/abs/2211.10857v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10857.Convergence
public import Papers.arxiv_2211_10857.SplittingExamples

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# End-to-End Intended-Domain Witness and Source-Errata Counterexamples

Verification of the complete formalization pipeline on an explicit intended-domain multilinear
system from Section 5 (`example4Tensor 3`), together with compiling counterexamples on genuine
strong $\mathcal{M}$-tensors and regular splittings documenting the statement discrepancies in
Section 4 of *Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson
Acceleration for Solving Multilinear Systems* (`arXiv:2211.10857`).

## Main declarations

- `example4_gs_full_pipeline_witness`: joint non-vacuity and full-pipeline theorem instantiating
  `example4Tensor 3`, the Gauss–Seidel splitting `gsTensorPart (example4Tensor 3)`, Algorithm 1
  (`IsRtsmraaTrajectory` with $m = 2$, $\kappa_\alpha = 1000$, $\theta_k = 1/2$), positivity
  preservation, and both weighted and Euclidean $\ell_2$ linear convergence.
- `euclideanClosedBall`: closed Euclidean $2$-norm ball around $\mathbf{x}^*$ used to evaluate
  the unadapted statements of Section 4 (`anderson.tex`, lines 182, 297).
- `erratum_lemmaMap_euclidean_counterexample`: counterexample to Lemma 4.4 (i)–(ii)
  (`anderson.tex`, lines 354–358) in the Euclidean $2$-norm.
- `erratum_lemain_upper_euclidean_counterexample`,
  `erratum_lemain_lower_and_taylor_counterexample`: counterexamples to Lemma 4.6
  (`anderson.tex`, lines 434–440) when quantified globally over $\mathbf{x} \in \mathbb{R}_{++}^n$.
- `erratum_thmAdd0_ball_not_subset_subsolutionCone`, `erratum_thmAdd0_y_not_in_ball`,
  `erratum_thmAdd0_e3_quantifier_order`, `erratum_thmAdd0_e3_concrete_counterexample`:
  counterexamples to Theorem 4.7 (`anderson.tex`, lines 454 and 463).

## Source correspondence

- Section 5 Example 5.3 + Sections 3–4 pipeline
  (`anderson.tex`, lines 234–580, 635–637):
  `example4_gs_full_pipeline_witness`.
- Lemma 4.4 (i)–(ii), Lemma 4.6, and Theorem 4.7
  discrepancies (`anderson.tex`, lines 182, 354–358, 434–440, 454, 463):
  `erratum_*` (see `README.md#formalization-notes` for full narrative analysis).
-/

public section

namespace Papers.arxiv_2211_10857

open scoped BigOperators Matrix
open Hypermatrix
open Matrix (weightedInfNorm weightedInfNorm_def weightedInfNorm_nonneg weightedInfNorm_le_iff
  abs_div_le_weightedInfNorm abs_le_weightedInfNorm_mul weightedInfNorm_zero weightedInfNorm_neg
  weightedInfNorm_smul weightedInfNorm_add_le weightedInfNorm_eq_zero_iff)

/-! ### 1. End-to-end intended-domain pipeline witness -/

section EndToEndWitness

/-- **Full intended-domain pipeline witness**: for the sparse $3 \times 3 \times 3$ strong
$\mathcal{M}$-tensor `example4Tensor 3` (Example 5.3), right-hand side $\mathbf{b} =
\mathbf{e}$, and Gauss–Seidel regular splitting $\mathcal{E} = \mathcal{E}_{\mathrm{GS}}$
(Table 1), the unique positive solution $\mathbf{x}^*$, the contraction ball
parameters $(\delta, c, \gamma)$ (`exists_adapted_contraction_ball`), the convergence radii
$(\hat{\delta}_0, \hat{\delta}_1)$, a subsolution initial point $\mathbf{z}_0 \in
(\mathbb{I} \setminus \{\mathbf{x}^*\}) \cap \mathbb{U}_{\hat{\delta}_0}$, and an RTSMRAA
trajectory ($m = 2$, $\kappa_\alpha = 1000$, $\theta_k = 1/2$) exist jointly and satisfy
positivity preservation (`mem_posOrthant`), residual decay (`rtsmraa_local_linear_convergence`),
weighted error decay (`rtsmraa_error_linear_convergence`), and Euclidean $\ell_2$ error decay
(`rtsmraa_error_linear_convergence_euclidean`). -/
theorem example4_gs_full_pipeline_witness :
    let A : Hypermatrix 3 (Fin 3) ℝ := example4Tensor 3
    let E : Hypermatrix 3 (Fin 3) ℝ := gsTensorPart A
    let F : Hypermatrix 3 (Fin 3) ℝ := E - A
    let b : Fin 3 → ℝ := fun _ ↦ 1
    let θ : ℕ → ℝ := fun _ ↦ 1 / 2
    IsStrongMTensor A ∧
    IsRegularSplitting A E F ∧
    ∃ (xStar : Fin 3 → ℝ) (δ c γ cBar δHat₀ δHat₁ K : ℝ)
      (z μ y : ℕ → Fin 3 → ℝ) (α : (k : ℕ) → Fin (min 2 k + 1) → ℝ),
      xStar ∈ posOrthant (Fin 3) ∧ contract A xStar = b ∧
      0 < δ ∧ δ < 1 ∧ 0 ≤ c ∧ c < 1 ∧ 0 < γ ∧
      c < cBar ∧ cBar < 1 ∧
      0 < δHat₀ ∧ δHat₀ ≤ δHat₁ ∧ δHat₁ ≤ δ ∧ 0 < K ∧
      z 0 ∈ subsolutionCone A b ∧ z 0 ≠ xStar ∧
      z 0 ∈ weightedClosedBall xStar δHat₀ ∧
      IsRtsmraaTrajectory E F b (weightedInfNorm xStar) 2 1000 θ z μ y α ∧
      (∀ k : ℕ, 1 ≤ k → z k ∈ posOrthant (Fin 3) ∧ μ k ∈ posOrthant (Fin 3)) ∧
      (∀ k : ℕ,
        weightedInfNorm xStar (tsmResidual E F b (z k)) ≤
          ((1 + c) / (1 - c)) * cBar ^ k *
            weightedInfNorm xStar (tsmResidual E F b (z 0))) ∧
      (∀ k : ℕ,
        weightedInfNorm xStar (z k - xStar) ≤
          ((1 + c) / (1 - c)) ^ 2 * cBar ^ k * weightedInfNorm xStar (z 0 - xStar)) ∧
      (∀ k : ℕ,
        ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm (z k - xStar)‖ ≤
          K * ((1 + c) / (1 - c)) ^ 2 * cBar ^ k *
            ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm (z 0 - xStar)‖) := by
  let A : Hypermatrix 3 (Fin 3) ℝ := example4Tensor 3
  let E : Hypermatrix 3 (Fin 3) ℝ := gsTensorPart A
  let F : Hypermatrix 3 (Fin 3) ℝ := E - A
  let b : Fin 3 → ℝ := fun _ ↦ 1
  let θ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hA : IsStrongMTensor A := example4_isStrongMTensor 3
  have hreg : IsRegularSplitting A E F := hA.isRegularSplitting_gs
  have hsplit : IsWeakRegularSplitting A E F := hreg.isWeakRegularSplitting
  have hb : b ∈ posOrthant (Fin 3) := fun _ ↦ zero_lt_one
  obtain ⟨xStar, ⟨hxStar, hsol⟩, -⟩ := existsUnique_pos_solution_of_isStrongMTensor hA hb
  obtain ⟨δ, c, γ, hδ_pos, hδ_lt1, hc_nn, hc_lt1, hγ_pos, _, hcontr, hLip⟩ :=
    exists_adapted_contraction_ball hsplit hb hxStar hsol
  let cBar : ℝ := (c + 1) / 2
  have hc_lt_cBar : c < cBar := by dsimp only [cBar]; linarith
  have hcBar_lt1 : cBar < 1 := by dsimp only [cBar]; linarith
  have hθ : ∀ k : ℕ, 1 ≤ k → 0 ≤ θ k ∧ θ k ≤ 1 := fun _ _ ↦ by
    dsimp only [θ]; constructor <;> norm_num
  have hθ_lt : ∀ k : ℕ, 1 ≤ k → 0 ≤ θ k ∧ θ k < 1 := fun _ _ ↦ by
    dsimp only [θ]; constructor <;> norm_num
  obtain ⟨δHat₀, δHat₁, hδ₀_pos, hδ₀_le, hδ₁_le, hconv_res⟩ :=
    rtsmraa_local_linear_convergence hsplit hb hxStar hsol hδ_pos hδ_lt1 hc_nn hc_lt1 hγ_pos
      hcontr hLip (m := 2) (κ_α := 1000) (by norm_num) hθ hc_lt_cBar hcBar_lt1
  obtain ⟨δHat₀', δHat₁', K', hδ₀'_pos, hδ₀'_le, hδ₁'_le, hK'_pos, hconv_euc'⟩ :=
    rtsmraa_error_linear_convergence_euclidean hsplit hb hxStar hsol hδ_pos hδ_lt1 hc_nn hc_lt1
      hγ_pos hcontr hLip (m := 2) (κ_α := 1000) (by norm_num) hθ hc_lt_cBar hcBar_lt1
  let δ₀ : ℝ := min δHat₀ δHat₀'
  have hδ₀_pos' : 0 < δ₀ := lt_min hδ₀_pos hδ₀'_pos
  obtain ⟨z₀, hz₀_sub, hz₀_ne, hz₀_ball⟩ :=
    exists_subsolution_in_ball_ne_sol hb hxStar hsol hδ₀_pos'
  have hz₀_ball_res : z₀ ∈ weightedClosedBall xStar δHat₀ :=
    mem_weightedClosedBall.mpr (le_trans (mem_weightedClosedBall.mp hz₀_ball) (min_le_left _ _))
  have hz₀_ball_euc : z₀ ∈ weightedClosedBall xStar δHat₀' :=
    mem_weightedClosedBall.mpr (le_trans (mem_weightedClosedBall.mp hz₀_ball) (min_le_right _ _))
  obtain ⟨z, μ, y, α, hz0_eq, htraj⟩ :=
    exists_isRtsmraaTrajectory_weightedInfNorm E F b hxStar 2 1000 θ z₀
  have hz0_res : z 0 ∈ weightedClosedBall xStar δHat₀ := by rwa [hz0_eq]
  have hz0_euc : z 0 ∈ weightedClosedBall xStar δHat₀' := by rwa [hz0_eq]
  obtain ⟨hinv, _, _, hres⟩ := hconv_res z μ y α htraj hz0_res
  have hpos_traj : ∀ k : ℕ, 1 ≤ k → z k ∈ posOrthant (Fin 3) ∧ μ k ∈ posOrthant (Fin 3) :=
    htraj.mem_posOrthant hsplit hb (hz0_eq ▸ hz₀_sub.1) hθ_lt
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hz0_ball_δ : z 0 ∈ weightedClosedBall xStar δ :=
    mem_weightedClosedBall.mpr
      (le_trans (mem_weightedClosedBall.mp hz0_res) (le_trans hδ₀_le hδ₁_le))
  have herr_w : ∀ k : ℕ,
      weightedInfNorm xStar (z k - xStar) ≤
        ((1 + c) / (1 - c)) ^ 2 * cBar ^ k * weightedInfNorm xStar (z 0 - xStar) := by
    intro k
    have hzk_ball : z k ∈ weightedClosedBall xStar δ := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · exact hz0_ball_δ
      · exact mem_weightedClosedBall.mpr
          (le_trans (mem_weightedClosedBall.mp (hinv k hk_pos).1) hδ₁_le)
    have hbk := tsmResidual_bilipschitz_bounds hsplit hb hxStar hsol hcontr hzk_ball
    have hb0 := tsmResidual_bilipschitz_bounds hsplit hb hxStar hsol hcontr hz0_ball_δ
    have hcBar_pos : 0 < cBar := lt_of_le_of_lt hc_nn hc_lt_cBar
    calc weightedInfNorm xStar (z k - xStar)
        ≤ weightedInfNorm xStar (tsmResidual E F b (z k)) / (1 - c) :=
          (le_div_iff₀' h1mc_pos).mpr hbk.1
      _ ≤ (((1 + c) / (1 - c)) * cBar ^ k *
            weightedInfNorm xStar (tsmResidual E F b (z 0))) / (1 - c) :=
          div_le_div_of_nonneg_right (hres k) h1mc_pos.le
      _ ≤ (((1 + c) / (1 - c)) * cBar ^ k *
            ((1 + c) * weightedInfNorm xStar (z 0 - xStar))) / (1 - c) := by
          refine div_le_div_of_nonneg_right ?_ h1mc_pos.le
          exact mul_le_mul_of_nonneg_left hb0.2 (by positivity)
      _ = ((1 + c) / (1 - c)) ^ 2 * cBar ^ k * weightedInfNorm xStar (z 0 - xStar) := by ring
  have herr_euc := hconv_euc' z μ y α htraj hz0_euc
  refine ⟨hA, hreg, xStar, δ, c, γ, cBar, δHat₀, δHat₁, K', z, μ, y, α,
    hxStar, hsol, hδ_pos, hδ_lt1, hc_nn, hc_lt1, hγ_pos, hc_lt_cBar, hcBar_lt1,
    hδ₀_pos, hδ₀_le, hδ₁_le, hK'_pos, hz0_eq ▸ hz₀_sub, hz0_eq ▸ hz₀_ne, hz0_res,
    htraj, hpos_traj, hres, herr_w, herr_euc⟩

end EndToEndWitness

/-! ### 2. Compiling counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Closed Euclidean $2$-norm ball
$\{\mathbf{x} \in \mathbb{R}^n \mid \|\mathbf{x} - \mathbf{x}^*\|_2 \le \delta\}$. -/
@[nolint defsWithUnderscore]
noncomputable def euclideanClosedBall {n : ℕ} (xStar : Fin n → ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  { x | ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (x - xStar)‖ ≤ δ }

/-- Definitional unfolding of `euclideanClosedBall`. -/
lemma euclideanClosedBall_def {n : ℕ} (xStar : Fin n → ℝ) (δ : ℝ) :
    euclideanClosedBall xStar δ =
      { x | ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (x - xStar)‖ ≤ δ } := by
  rfl

/-- Membership characterization for `euclideanClosedBall`. -/
@[simp, grind =]
lemma mem_euclideanClosedBall {n : ℕ} {xStar : Fin n → ℝ} {δ : ℝ} {x : Fin n → ℝ} :
    x ∈ euclideanClosedBall xStar δ ↔
      ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (x - xStar)‖ ≤ δ :=
  Iff.rfl

/-- Splitting part $\mathcal{E} = \mathcal{I}_3 \in \mathbb{R}^{[3, 2]}$ for the $2 \times 2
\times 2$ Euclidean counterexample to Lemma 4.4 (i)–(ii). -/
@[nolint defsWithUnderscore]
def exMapE : Hypermatrix 3 (Fin 2) ℝ := unitTensor 3 (Fin 2)

/-- Remainder tensor $\mathcal{F} \in \mathbb{R}^{[3, 2]}$ with single nonzero entry
$f_{0,1,1} = 15$ for the $2 \times 2 \times 2$ counterexample to Lemma 4.4 (i)–(ii). -/
@[nolint defsWithUnderscore]
def exMapF : Hypermatrix 3 (Fin 2) ℝ :=
  fun idx ↦ if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 1 then 15 else 0

/-- Strong $\mathcal{M}$-tensor $\mathcal{A} = \mathcal{E} - \mathcal{F} \in \mathbb{R}^{[3, 2]}$
for the $2 \times 2 \times 2$ Euclidean counterexample. -/
@[nolint defsWithUnderscore]
def exMapA : Hypermatrix 3 (Fin 2) ℝ := exMapE - exMapF

/-- Positive right-hand side $\mathbf{b} = (1, 1)^T$ for `exMapA`. -/
@[nolint defsWithUnderscore]
def exMapB : Fin 2 → ℝ := fun _ ↦ 1

/-- Unique positive solution $\mathbf{x}^* = (4, 1)^T$ to `contract exMapA xStar = exMapB`. -/
@[nolint defsWithUnderscore]
def exMapXStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1

private lemma exMapF_isNonneg : exMapF.IsNonneg := fun idx ↦ by
  dsimp only [exMapF]
  split_ifs <;> norm_num

private lemma exMapF_spectralRadius_lt_one : exMapF.spectralRadius < 1 := by
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 1
  have hu_pos : u ∈ posOrthant (Fin 2) := fun i ↦ by
    fin_cases i <;> simp [u]
  have hlt : ∀ i : Fin 2, contract exMapF u i < (1 : ℝ) * u i ^ 2 := by
    intro i
    rw [contract_apply_succ]
    fin_cases i
    · have hsum0 : (∑ t : Fin 2 → Fin 2,
          exMapF (Fin.cons (0 : Fin 2) t) * ∏ s : Fin 2, u (t s)) = 15 := by
        have hterm : ∀ t : Fin 2 → Fin 2,
            exMapF (Fin.cons (0 : Fin 2) t) * ∏ s : Fin 2, u (t s) =
              if t = (fun _ : Fin 2 ↦ (1 : Fin 2)) then 15 else 0 := by
          intro t
          dsimp only [exMapF]
          have h0 : (Fin.cons (0 : Fin 2) t : Fin 3 → Fin 2) 0 = 0 := rfl
          have h1 : (Fin.cons (0 : Fin 2) t : Fin 3 → Fin 2) 1 = t 0 := rfl
          have h2 : (Fin.cons (0 : Fin 2) t : Fin 3 → Fin 2) 2 = t 1 := rfl
          rw [h0, h1, h2]
          by_cases ht : t = fun _ : Fin 2 ↦ (1 : Fin 2)
          · subst ht
            simp [u]
          · have hnot : ¬ (0 = (0 : Fin 2) ∧ t 0 = 1 ∧ t 1 = 1) := by
              rintro ⟨_, ht0, ht1⟩
              apply ht
              funext s
              match s with
              | 0 => exact ht0
              | 1 => exact ht1
            rw [ite_eq_right hnot, ite_eq_right ht, zero_mul]
        simp_rw [hterm]
        simp
      change (∑ t : Fin 2 → Fin 2, exMapF (Fin.cons (0 : Fin 2) t) * ∏ s : Fin 2, u (t s)) <
        (1 : ℝ) * u 0 ^ 2
      rw [hsum0]
      dsimp only [u]
      norm_num
    · have hzero : ∀ t : Fin 2 → Fin 2,
          exMapF (Fin.cons (1 : Fin 2) t) * ∏ s : Fin 2, u (t s) = 0 := by
        intro t
        dsimp only [exMapF]
        have h0 : (Fin.cons (1 : Fin 2) t : Fin 3 → Fin 2) 0 = 1 := rfl
        rw [h0]
        simp
      change (∑ t : Fin 2 → Fin 2, exMapF (Fin.cons (1 : Fin 2) t) * ∏ s : Fin 2, u (t s)) <
        (1 : ℝ) * u 1 ^ 2
      simp_rw [hzero]
      dsimp only [u]
      norm_num
  exact spectralRadius_lt_of_contract_lt_powVec (m := 1) exMapF_isNonneg hu_pos hlt

private lemma exMapA_isStrongMTensor : IsStrongMTensor exMapA := by
  have hZ : IsZTensor exMapA := by
    intro idx ⟨j, k, hjk⟩
    change exMapE idx - exMapF idx ≤ 0
    have hnot : ¬ ∀ s : Fin (Nat.succ 2), idx s = idx ⟨0, Nat.succ_pos 2⟩ := fun hall ↦
      hjk ((hall j).trans (hall k).symm)
    have hE0 : exMapE idx = 0 := by
      dsimp only [exMapE]
      rw [unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_right hnot]
    rw [hE0, zero_sub, neg_nonpos]
    exact exMapF_isNonneg idx
  exact ⟨hZ, exMapF, 1, exMapF_isNonneg, zero_lt_one, exMapF_spectralRadius_lt_one,
    by ext idx; simp [exMapA, exMapE]⟩

private lemma exMapE_majorizationMatrix : majorizationMatrix exMapE = 1 :=
  majorizationMatrix_unitTensor (by decide)

private lemma exMapA_isRegularSplitting : IsRegularSplitting exMapA exMapE exMapF := by
  have hME := exMapE_majorizationMatrix
  have hE_eq : exMapE = mode1Mul (majorizationMatrix exMapE) (unitTensor 3 (Fin 2)) := by
    rw [hME, one_mode1Mul]; rfl
  refine ⟨⟨rfl, ⟨hE_eq, ?_⟩⟩, ?_, exMapF_isNonneg⟩
  · rw [hME]; exact isUnit_one
  · rw [hME, inv_one]
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]

private lemma exMap_tsmStep_apply (x : Fin 2 → ℝ) :
    tsmStep exMapE exMapF exMapB x = fun i ↦
      if i = 0 then Real.sqrt (15 * x 1 ^ 2 + 1) else 1 := by
  have hME := exMapE_majorizationMatrix
  have hp : ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  ext i
  rw [tsmStep_def, rpowVec_apply, hME, inv_one, one_mode1Mul, Matrix.one_mulVec, hp,
    ← Real.sqrt_eq_rpow]
  fin_cases i
  · have hsum0 : (∑ t : Fin 2 → Fin 2,
        exMapF (Fin.cons (0 : Fin 2) t) * ∏ s : Fin 2, x (t s)) = 15 * x 1 ^ 2 := by
      have hterm : ∀ t : Fin 2 → Fin 2,
          exMapF (Fin.cons (0 : Fin 2) t) * ∏ s : Fin 2, x (t s) =
            if t = (fun _ : Fin 2 ↦ (1 : Fin 2)) then 15 * x 1 ^ 2 else 0 := by
        intro t
        dsimp only [exMapF]
        have h0 : (Fin.cons (0 : Fin 2) t : Fin 3 → Fin 2) 0 = 0 := rfl
        have h1 : (Fin.cons (0 : Fin 2) t : Fin 3 → Fin 2) 1 = t 0 := rfl
        have h2 : (Fin.cons (0 : Fin 2) t : Fin 3 → Fin 2) 2 = t 1 := rfl
        rw [h0, h1, h2]
        by_cases ht : t = fun _ : Fin 2 ↦ (1 : Fin 2)
        · subst ht
          simp [sq]
        · have hnot : ¬ (0 = (0 : Fin 2) ∧ t 0 = 1 ∧ t 1 = 1) := by
            rintro ⟨_, ht0, ht1⟩
            apply ht
            funext s
            match s with
            | 0 => exact ht0
            | 1 => exact ht1
          rw [ite_eq_right hnot, ite_eq_right ht, zero_mul]
      simp_rw [hterm]
      simp
    simp only [Pi.add_apply, contract_apply_succ, exMapB]
    change √((∑ t : Fin 2 → Fin 2, exMapF (Fin.cons (0 : Fin 2) t) * ∏ s : Fin 2, x (t s)) + 1) =
      if (0 : Fin 2) = 0 then √(15 * x 1 ^ 2 + 1) else 1
    rw [hsum0, ite_eq_left rfl]
  · have hsum1 : (∑ t : Fin 2 → Fin 2,
        exMapF (Fin.cons (1 : Fin 2) t) * ∏ s : Fin 2, x (t s)) = 0 := by
      have hzero : ∀ t : Fin 2 → Fin 2,
          exMapF (Fin.cons (1 : Fin 2) t) * ∏ s : Fin 2, x (t s) = 0 := by
        intro t
        dsimp only [exMapF]
        have h0 : (Fin.cons (1 : Fin 2) t : Fin 3 → Fin 2) 0 = 1 := rfl
        rw [h0]
        simp
      simp_rw [hzero]
      simp
    simp only [Pi.add_apply, contract_apply_succ, exMapB]
    change √((∑ t : Fin 2 → Fin 2, exMapF (Fin.cons (1 : Fin 2) t) * ∏ s : Fin 2, x (t s)) + 1) =
      if (1 : Fin 2) = 0 then √(15 * x 1 ^ 2 + 1) else 1
    rw [hsum1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    norm_num

private lemma exMap_contract_xStar : contract exMapA exMapXStar = exMapB := by
  have hxStar_nn : exMapXStar ∈ nonnegOrthant (Fin 2) := fun i ↦ by
    fin_cases i <;> simp [exMapXStar]
  have hb_nn : exMapB ∈ nonnegOrthant (Fin 2) := fun _ ↦ zero_le_one
  refine (tsmStep_eq_self_iff_contract_eq
    exMapA_isRegularSplitting.isWeakRegularSplitting hb_nn hxStar_nn).mp ?_
  rw [exMap_tsmStep_apply]
  ext i
  fin_cases i
  · change (if (0 : Fin 2) = 0 then Real.sqrt (15 * exMapXStar 1 ^ 2 + 1) else 1) =
      exMapXStar 0
    simp only [exMapXStar, Fin.isValue, ↓reduceIte, one_ne_zero, one_pow, mul_one]
    rw [show (15 + 1 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · simp [exMapXStar]

/-- **Counterexample for Lemma 4.4 (i)–(ii) (`anderson.tex`, lines 182, 354–358)**:
for the strong $\mathcal{M}$-tensor `exMapA` with regular splitting `exMapA = exMapE - exMapF`,
positive right-hand side `exMapB`, and unique positive solution `exMapXStar = ![4, 1]`, for
*every* Euclidean radius $\delta > 0$, the point $\mathbf{x} = (4, 1 + \delta)^T$ lies in
`euclideanClosedBall exMapXStar δ` (`‖x - x*‖₂ = δ`), yet
`tsmStep exMapE exMapF exMapB x ∉ euclideanClosedBall exMapXStar δ` and
`‖g_E(x) - g_E(x*)‖₂ > c‖x - x*‖₂` for every $c < 1$. -/
theorem erratum_lemmaMap_euclidean_counterexample :
    IsStrongMTensor exMapA ∧
    IsRegularSplitting exMapA exMapE exMapF ∧
    exMapB ∈ posOrthant (Fin 2) ∧
    exMapXStar ∈ posOrthant (Fin 2) ∧
    contract exMapA exMapXStar = exMapB ∧
    ∀ δ : ℝ, 0 < δ →
      ∃ x ∈ euclideanClosedBall exMapXStar δ,
        tsmStep exMapE exMapF exMapB x ∉ euclideanClosedBall exMapXStar δ ∧
        ∀ c : ℝ, c < 1 →
          c * ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (x - exMapXStar)‖ <
            ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm
              (tsmStep exMapE exMapF exMapB x - tsmStep exMapE exMapF exMapB exMapXStar)‖ := by
  have hxStar_pos : exMapXStar ∈ posOrthant (Fin 2) := fun i ↦ by
    fin_cases i <;> simp [exMapXStar]
  have hb_pos : exMapB ∈ posOrthant (Fin 2) := fun _ ↦ zero_lt_one
  refine ⟨exMapA_isStrongMTensor, exMapA_isRegularSplitting, hb_pos, hxStar_pos,
    exMap_contract_xStar, ?_⟩
  intro δ hδ
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1 + δ
  have hnorm_x : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (x - exMapXStar)‖ = δ := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    change √(‖(x - exMapXStar) 0‖ ^ 2 + ‖(x - exMapXStar) 1‖ ^ 2) = δ
    have h0 : (x - exMapXStar) 0 = 0 := by simp [x, exMapXStar]
    have h1 : (x - exMapXStar) 1 = δ := by simp [x, exMapXStar]
    rw [h0, h1]
    simp [Real.sqrt_sq hδ.le]
  have hx_mem : x ∈ euclideanClosedBall exMapXStar δ := by
    rw [mem_euclideanClosedBall, hnorm_x]
  have hgt : 4 + δ < Real.sqrt (15 * (1 + δ) ^ 2 + 1) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  have hfix : tsmStep exMapE exMapF exMapB exMapXStar = exMapXStar :=
    (tsmStep_eq_self_iff_contract_eq exMapA_isRegularSplitting.isWeakRegularSplitting
      (fun _ ↦ zero_le_one) (fun i ↦ (hxStar_pos i).le)).mpr exMap_contract_xStar
  have hcomp0 : δ < |(tsmStep exMapE exMapF exMapB x - exMapXStar) 0| := by
    rw [exMap_tsmStep_apply]
    simp only [Pi.sub_apply, exMapXStar, ↓reduceIte]
    have hx1 : x 1 = 1 + δ := by simp [x]
    rw [hx1]
    have hpos_diff : 0 < Real.sqrt (15 * (1 + δ) ^ 2 + 1) - 4 := by linarith
    rw [abs_of_pos hpos_diff]
    linarith
  have hnorm_gx :
      δ < ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (tsmStep exMapE exMapF exMapB x - exMapXStar)‖ := by
    have hle := PiLp.norm_apply_le ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (tsmStep exMapE exMapF exMapB x - exMapXStar)) 0
    simpa [Real.norm_eq_abs] using hcomp0.trans_le hle
  refine ⟨x, hx_mem, fun hmem ↦ (not_le_of_gt hnorm_gx) hmem, fun c hc ↦ ?_⟩
  rw [hfix, hnorm_x]
  have h1 : c * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hc.le hδ.le
  linarith

/-- **Counterexample for Lemma 4.6 ((4.2) upper bound on $\mathbb{R}_{++}^2$)**:
on the same strong $\mathcal{M}$-tensor `exMapA`, the point $\mathbf{x} = (4, 2)^T \in
\mathbb{R}_{++}^2$ satisfies
`‖f_E(x)‖₂ > (1 + c)‖x - x*‖₂` for every $c < 1$, showing that (4.2) cannot hold on all
of $\mathbb{R}_{++}^n$. -/
theorem erratum_lemain_upper_euclidean_counterexample :
    ∃ x ∈ posOrthant (Fin 2), ∀ c : ℝ, c < 1 →
      (1 + c) * ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (x - exMapXStar)‖ <
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (tsmResidual exMapE exMapF exMapB x)‖ := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 2
  have hx_pos : x ∈ posOrthant (Fin 2) := fun i ↦ by
    fin_cases i <;> simp [x]
  have hnorm_x : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (x - exMapXStar)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    change √(‖(x - exMapXStar) 0‖ ^ 2 + ‖(x - exMapXStar) 1‖ ^ 2) = 1
    have h0 : (x - exMapXStar) 0 = 0 := by simp [x, exMapXStar]
    have h1 : (x - exMapXStar) 1 = 1 := by simp [x, exMapXStar]; norm_num
    rw [h0, h1]
    simp
  have hsqrt : (7 : ℝ) < Real.sqrt (15 * 2 ^ 2 + 1) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  have hcomp0 : (3 : ℝ) < |tsmResidual exMapE exMapF exMapB x 0| := by
    rw [tsmResidual_apply, exMap_tsmStep_apply]
    have hx0 : x 0 = 4 := by simp [x]
    have hx1 : x 1 = 2 := by simp [x]
    simp only [↓reduceIte, hx0, hx1]
    rw [abs_of_pos (by linarith)]
    linarith
  have hnorm_f : (3 : ℝ) <
      ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (tsmResidual exMapE exMapF exMapB x)‖ := by
    have hle := PiLp.norm_apply_le ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (tsmResidual exMapE exMapF exMapB x)) 0
    simpa [Real.norm_eq_abs] using hcomp0.trans_le hle
  refine ⟨x, hx_pos, fun c hc ↦ ?_⟩
  rw [hnorm_x, mul_one]
  linarith

/-- Splitting part $\mathcal{E} = 2\mathcal{I}_3 \in \mathbb{R}^{[3, 1]}$ for the $1$-dimensional
counterexample to Lemma 4.6 and Theorem 4.7. -/
@[nolint defsWithUnderscore]
noncomputable def exOneE : Hypermatrix 3 (Fin 1) ℝ :=
  (2 : ℝ) • unitTensor 3 (Fin 1)

/-- Remainder tensor $\mathcal{F} = \mathcal{I}_3 \in \mathbb{R}^{[3, 1]}$ for `exOneA`. -/
@[nolint defsWithUnderscore]
def exOneF : Hypermatrix 3 (Fin 1) ℝ := unitTensor 3 (Fin 1)

/-- $1$-dimensional strong $\mathcal{M}$-tensor $\mathcal{A} = \mathcal{I}_3 \in
\mathbb{R}^{[3, 1]}$ (`exOneE - exOneF`). -/
@[nolint defsWithUnderscore]
def exOneA : Hypermatrix 3 (Fin 1) ℝ := unitTensor 3 (Fin 1)

/-- Positive right-hand side $\mathbf{b} = (1)^T \in \mathbb{R}_{++}^1$ for `exOneA`. -/
@[nolint defsWithUnderscore]
def exOneB : Fin 1 → ℝ := fun _ ↦ 1

/-- Unique positive solution $\mathbf{x}^* = (1)^T$ to `contract exOneA xStar = exOneB`. -/
@[nolint defsWithUnderscore]
def exOneXStar : Fin 1 → ℝ := fun _ ↦ 1

private noncomputable def exOneG (x : ℝ) : ℝ := Real.sqrt ((x ^ 2 + 1) / 2)

private lemma exOneG_pos (x : ℝ) : 0 < exOneG x := by
  dsimp only [exOneG]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma exOneA_isStrongMTensor : IsStrongMTensor exOneA := by
  let B : Hypermatrix 3 (Fin 1) ℝ := unitTensor 3 (Fin 1)
  have hB_nn : B.IsNonneg := isNonneg_unitTensor 3 (Fin 1)
  have hZ : IsZTensor exOneA := by
    intro idx ⟨j, k, hjk⟩
    exact absurd (Subsingleton.elim (idx j) (idx k)) hjk
  have hB_lt : ∀ i : Fin 1, contract B (fun _ ↦ 1) i < (2 : ℝ) * (1 : ℝ) ^ 2 := by
    intro i
    have hcontract : contract B (fun _ ↦ 1) i = 1 := by
      dsimp only [B]
      rw [contract_unitTensor_apply (Nat.succ_pos _)]
      norm_num
    rw [hcontract]
    norm_num
  have hρ : B.spectralRadius < 2 :=
    spectralRadius_lt_of_contract_lt_powVec (m := 1) hB_nn (fun _ ↦ zero_lt_one) hB_lt
  have hAeq : exOneA = (2 : ℝ) • unitTensor 3 (Fin 1) - B := by
    ext idx
    simp only [exOneA, B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨hZ, B, 2, hB_nn, by norm_num, hρ, hAeq⟩

private lemma exOneE_majorizationMatrix :
    majorizationMatrix exOneE = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  rw [majorizationMatrix_succ_apply, exOneE, Pi.smul_apply, smul_eq_mul,
    unitTensor_apply_of_pos (Nat.succ_pos _),
    ite_eq_left (fun _ ↦ Subsingleton.elim _ _), mul_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

private lemma exOneA_isRegularSplitting : IsRegularSplitting exOneA exOneE exOneF := by
  have hME := exOneE_majorizationMatrix
  have hE_eq : exOneE = mode1Mul (majorizationMatrix exOneE) (unitTensor 3 (Fin 1)) := by
    rw [hME]
    ext idx
    have hconst : idx = Fin.cons (idx 0) (Fin.tail idx) := (Fin.cons_self_tail idx).symm
    rw [hconst, mode1Mul_apply_cons, Finset.sum_eq_single (idx 0)]
    · have hall : ∀ s : Fin 3, (Fin.cons (idx 0) (Fin.tail idx) : Fin 3 → Fin 1) s =
          (Fin.cons (idx 0) (Fin.tail idx) : Fin 3 → Fin 1) ⟨0, Nat.succ_pos 2⟩ :=
        fun _ ↦ Subsingleton.elim _ _
      rw [exOneE, Pi.smul_apply, smul_eq_mul, unitTensor_apply_of_pos (Nat.succ_pos _),
        ite_eq_left hall, mul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        mul_one]
    · intro j _ hj; exact absurd (Subsingleton.elim j (idx 0)) hj
    · intro hmem; exact absurd (Finset.mem_univ (idx 0)) hmem
  have hAeq : exOneA = exOneE - exOneF := by
    ext idx
    simp only [exOneA, exOneE, exOneF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinv_eq : (majorizationMatrix exOneE)⁻¹ =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hME]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  refine ⟨⟨hAeq, ⟨hE_eq, ?_⟩⟩, ?_, isNonneg_unitTensor 3 (Fin 1)⟩
  · rw [hME, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one]
    norm_num
  · rw [hinv_eq]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp

private lemma exOne_contract_xStar : contract exOneA exOneXStar = exOneB := by
  ext i
  rw [exOneA, contract_unitTensor_apply (Nat.succ_pos _)]
  simp [exOneXStar, exOneB]

private lemma exOne_tsmStep_apply (x : Fin 1 → ℝ) :
    tsmStep exOneE exOneF exOneB x 0 = exOneG (x 0) := by
  have hME := exOneE_majorizationMatrix
  have hinv : (majorizationMatrix exOneE)⁻¹ =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hME]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hmode : mode1Mul (majorizationMatrix exOneE)⁻¹ exOneF =
      (1 / 2 : ℝ) • unitTensor 3 (Fin 1) := by
    rw [hinv]
    ext idx
    rw [← Fin.cons_self_tail idx, mode1Mul_apply_cons, Finset.sum_eq_single (idx 0)]
    · have hall : ∀ s : Fin 3, (Fin.cons (idx 0) (Fin.tail idx) : Fin 3 → Fin 1) s =
          (Fin.cons (idx 0) (Fin.tail idx) : Fin 3 → Fin 1) ⟨0, Nat.succ_pos 2⟩ :=
        fun _ ↦ Subsingleton.elim _ _
      have hunit1 : unitTensor 3 (Fin 1) (Fin.cons (idx 0) (Fin.tail idx)) = (1 : ℝ) := by
        rw [unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_left hall]
      rw [exOneF, hunit1, mul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Pi.smul_apply, smul_eq_mul, hunit1, mul_one]
    · intro j _ hj; exact absurd (Subsingleton.elim j (idx 0)) hj
    · intro hmem; exact absurd (Finset.mem_univ (idx 0)) hmem
  have hcontract : contract (mode1Mul (majorizationMatrix exOneE)⁻¹ exOneF) x 0 =
      (1 / 2 : ℝ) * x 0 ^ 2 := by
    rw [hmode, contract_smul_left, Pi.smul_apply, smul_eq_mul,
      contract_unitTensor_apply (Nat.succ_pos _)]
  have hmulvec : ((majorizationMatrix exOneE)⁻¹ *ᵥ exOneB) 0 = 1 / 2 := by
    rw [hinv]
    simp [Matrix.mulVec, dotProduct, exOneB]
  have hp : ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [tsmStep_def, rpowVec_apply, Pi.add_apply, hcontract, hmulvec, hp, ← Real.sqrt_eq_rpow]
  dsimp only [exOneG]
  congr 1
  ring

private lemma exOne_weightedInfNorm_eq (v : Fin 1 → ℝ) :
    weightedInfNorm exOneXStar v = |v 0| := by
  rw [weightedInfNorm_def]
  simp [Finset.univ_unique, Fin.default_eq_zero, exOneXStar, Real.norm_eq_abs]

private lemma exOne_euclideanNorm_eq (v : Fin 1 → ℝ) :
    ‖(WithLp.equiv 2 (Fin 1 → ℝ)).symm v‖ = |v 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma exOneG_sub_abs_le {x y : ℝ} (hx : |x - 1| ≤ 1 / 10) (hy : |y - 1| ≤ 1 / 10) :
    |exOneG x - exOneG y| ≤ (3 / 5 : ℝ) * |x - y| := by
  have hx_lo : 9 / 10 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_hi : x ≤ 11 / 10 := by linarith [(abs_le.mp hx).2]
  have hy_lo : 9 / 10 ≤ y := by linarith [(abs_le.mp hy).1]
  have hy_hi : y ≤ 11 / 10 := by linarith [(abs_le.mp hy).2]
  have hdiff_eq : exOneG x - exOneG y =
      ((x + y) / (2 * (exOneG x + exOneG y))) * (x - y) := by
    have hsum_pos : 0 < exOneG x + exOneG y := add_pos (exOneG_pos x) (exOneG_pos y)
    have hsq : exOneG x ^ 2 - exOneG y ^ 2 = ((x ^ 2 + 1) / 2) - ((y ^ 2 + 1) / 2) := by
      dsimp only [exOneG]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hprod : (exOneG x - exOneG y) * (exOneG x + exOneG y) =
        ((x + y) / 2) * (x - y) := by
      nlinarith [hsq]
    have h1 : exOneG x - exOneG y = (((x + y) / 2) * (x - y)) / (exOneG x + exOneG y) :=
      eq_div_of_mul_eq hsum_pos.ne' hprod
    rw [h1]
    field_simp [hsum_pos.ne']
  have hg_lo : ∀ t : ℝ, 9 / 10 ≤ t → Real.sqrt (181 / 200) ≤ exOneG t := fun t ht ↦ by
    dsimp only [exOneG]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hgx_lo := hg_lo x hx_lo
  have hgy_lo := hg_lo y hy_lo
  have hsqrt_bound : (11 / 5 : ℝ) ≤ (6 / 5 : ℝ) * (2 * Real.sqrt (181 / 200)) := by
    have h1 : (11 / 5 : ℝ) ^ 2 ≤ ((12 / 5 : ℝ) * Real.sqrt (181 / 200)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2 : (0 : ℝ) ≤ (12 / 5 : ℝ) * Real.sqrt (181 / 200) := by positivity
    have h3 : (11 / 5 : ℝ) ≤ (12 / 5 : ℝ) * Real.sqrt (181 / 200) :=
      le_of_sq_le_sq h1 h2
    linarith
  have hcoeff_le : (x + y) / (2 * (exOneG x + exOneG y)) ≤ 3 / 5 := by
    have hden_pos : 0 < 2 * (exOneG x + exOneG y) := by
      linarith [exOneG_pos x, exOneG_pos y]
    rw [div_le_iff₀ hden_pos]
    have hnum_le : x + y ≤ 11 / 5 := by linarith
    have hden_ge : 2 * Real.sqrt (181 / 200) ≤ exOneG x + exOneG y := by linarith
    calc x + y ≤ 11 / 5 := hnum_le
      _ ≤ (6 / 5 : ℝ) * (2 * Real.sqrt (181 / 200)) := hsqrt_bound
      _ ≤ (6 / 5 : ℝ) * (exOneG x + exOneG y) :=
          mul_le_mul_of_nonneg_left hden_ge (by norm_num)
      _ = (3 / 5 : ℝ) * (2 * (exOneG x + exOneG y)) := by ring
  have hcoeff_nn : 0 ≤ (x + y) / (2 * (exOneG x + exOneG y)) := by
    have hden_pos : 0 < 2 * (exOneG x + exOneG y) := by
      linarith [exOneG_pos x, exOneG_pos y]
    exact div_nonneg (by linarith) hden_pos.le
  rw [hdiff_eq, abs_mul, abs_of_nonneg hcoeff_nn]
  exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)

private lemma exOne_deriv_lip {x y : ℝ} (hx : |x - 1| ≤ 1 / 10) (hy : |y - 1| ≤ 1 / 10) :
    |x / (2 * exOneG x) - y / (2 * exOneG y)| ≤ (1 / 3 : ℝ) * |x - y| := by
  have hx_lo : 9 / 10 ≤ x := by linarith [(abs_le.mp hx).1]
  have hy_lo : 9 / 10 ≤ y := by linarith [(abs_le.mp hy).1]
  let φ : ℝ → ℝ := fun t ↦ t / (2 * exOneG t)
  have hφ_pos : ∀ t : ℝ, 9 / 10 ≤ t → 0 < φ t := fun t ht ↦
    div_pos (by linarith) (mul_pos zero_lt_two (exOneG_pos t))
  have hφ_diff : ∀ a b : ℝ, 9 / 10 ≤ a → 9 / 10 ≤ b → a ≤ b →
      |φ b - φ a| ≤ (1 / 3 : ℝ) * |b - a| := by
    intro a b ha hb hab
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hga : 0 < exOneG a := exOneG_pos a
    have hgb : 0 < exOneG b := exOneG_pos b
    have hga_sq : 4 * exOneG a ^ 2 = 2 * a ^ 2 + 2 := by
      dsimp only [exOneG]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hgb_sq : 4 * exOneG b ^ 2 = 2 * b ^ 2 + 2 := by
      dsimp only [exOneG]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hprod_id :
        (φ b - φ a) * ((2 * exOneG b) * (2 * exOneG a)) *
            (b * (2 * exOneG a) + a * (2 * exOneG b)) =
          2 * (b - a) * (b + a) := by
      have h1 : φ b - φ a = (b * (2 * exOneG a) - a * (2 * exOneG b)) /
          ((2 * exOneG b) * (2 * exOneG a)) := by
        dsimp only [φ]
        field_simp [hga.ne', hgb.ne']
      rw [h1, div_mul_cancel₀ _ (by positivity)]
      have hsq_diff :
          (b * (2 * exOneG a)) ^ 2 - (a * (2 * exOneG b)) ^ 2 = 2 * (b ^ 2 - a ^ 2) := by
        calc (b * (2 * exOneG a)) ^ 2 - (a * (2 * exOneG b)) ^ 2
            = b ^ 2 * (4 * exOneG a ^ 2) - a ^ 2 * (4 * exOneG b ^ 2) := by ring
          _ = b ^ 2 * (2 * a ^ 2 + 2) - a ^ 2 * (2 * b ^ 2 + 2) := by rw [hga_sq, hgb_sq]
          _ = 2 * (b ^ 2 - a ^ 2) := by ring
      nlinarith [hsq_diff]
    have hnum_nn : 0 ≤ 2 * (b - a) * (b + a) := by nlinarith
    have hden_pos : 0 < ((2 * exOneG b) * (2 * exOneG a)) *
        (b * (2 * exOneG a) + a * (2 * exOneG b)) := by positivity
    have hφ_ge : 0 ≤ φ b - φ a := by
      have h2 := congrArg (· / (((2 * exOneG b) * (2 * exOneG a)) *
          (b * (2 * exOneG a) + a * (2 * exOneG b)))) hprod_id
      have h_eq : φ b - φ a = (2 * (b - a) * (b + a)) /
          (((2 * exOneG b) * (2 * exOneG a)) * (b * (2 * exOneG a) + a * (2 * exOneG b))) := by
        calc φ b - φ a
            = (φ b - φ a) * ((2 * exOneG b) * (2 * exOneG a)) *
                (b * (2 * exOneG a) + a * (2 * exOneG b)) /
                (((2 * exOneG b) * (2 * exOneG a)) *
                  (b * (2 * exOneG a) + a * (2 * exOneG b))) := by
                field_simp [hden_pos.ne']
          _ = _ := h2
      rw [h_eq]
      exact div_nonneg hnum_nn hden_pos.le
    have hga_lo : Real.sqrt (181 / 50) ≤ 2 * exOneG a := by
      have hsq : 181 / 50 ≤ (2 * exOneG a) ^ 2 := by
        calc (181 / 50 : ℝ) = 2 * (9 / 10) ^ 2 + 2 := by norm_num
          _ ≤ 2 * a ^ 2 + 2 := by nlinarith
          _ = 4 * exOneG a ^ 2 := hga_sq.symm
          _ = (2 * exOneG a) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hgb_lo : Real.sqrt (181 / 50) ≤ 2 * exOneG b := by
      have hsq : 181 / 50 ≤ (2 * exOneG b) ^ 2 := by
        calc (181 / 50 : ℝ) = 2 * (9 / 10) ^ 2 + 2 := by norm_num
          _ ≤ 2 * b ^ 2 + 2 := by nlinarith
          _ = 4 * exOneG b ^ 2 := hgb_sq.symm
          _ = (2 * exOneG b) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hcube_gt : 6 ≤ (Real.sqrt (181 / 50)) ^ 3 := by
      have hsq : (6 : ℝ) ^ 2 ≤ ((Real.sqrt (181 / 50)) ^ 3) ^ 2 := by
        have h1 : ((Real.sqrt (181 / 50)) ^ 3) ^ 2 = (Real.sqrt (181 / 50) ^ 2) ^ 3 := by ring
        rw [h1, Real.sq_sqrt (by norm_num)]
        norm_num
      exact le_of_sq_le_sq hsq (by positivity)
    have hden_ge : 6 * (b + a) ≤
        ((2 * exOneG b) * (2 * exOneG a)) * (b * (2 * exOneG a) + a * (2 * exOneG b)) := by
      have h1 : Real.sqrt (181 / 50) * (b + a) ≤ b * (2 * exOneG a) + a * (2 * exOneG b) := by
        nlinarith [hga_lo, hgb_lo]
      have h2 : (Real.sqrt (181 / 50)) ^ 2 ≤ (2 * exOneG b) * (2 * exOneG a) := by
        have hp : 0 ≤ Real.sqrt (181 / 50) := Real.sqrt_nonneg _
        calc (Real.sqrt (181 / 50)) ^ 2 = Real.sqrt (181 / 50) * Real.sqrt (181 / 50) := sq _
          _ ≤ (2 * exOneG b) * (2 * exOneG a) := mul_le_mul hgb_lo hga_lo hp (by positivity)
      calc 6 * (b + a) ≤ (Real.sqrt (181 / 50)) ^ 3 * (b + a) :=
            mul_le_mul_of_nonneg_right hcube_gt (by positivity)
        _ = (Real.sqrt (181 / 50)) ^ 2 * (Real.sqrt (181 / 50) * (b + a)) := by ring
        _ ≤ ((2 * exOneG b) * (2 * exOneG a)) * (b * (2 * exOneG a) + a * (2 * exOneG b)) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
    rw [abs_of_nonneg hφ_ge, abs_of_nonneg (sub_nonneg.mpr hab)]
    have h_eq : φ b - φ a = (2 * (b - a) * (b + a)) /
        (((2 * exOneG b) * (2 * exOneG a)) * (b * (2 * exOneG a) + a * (2 * exOneG b))) := by
      calc φ b - φ a
          = (φ b - φ a) * ((2 * exOneG b) * (2 * exOneG a)) *
              (b * (2 * exOneG a) + a * (2 * exOneG b)) /
              (((2 * exOneG b) * (2 * exOneG a)) *
                (b * (2 * exOneG a) + a * (2 * exOneG b))) := by
              field_simp [hden_pos.ne']
        _ = (2 * (b - a) * (b + a)) /
              (((2 * exOneG b) * (2 * exOneG a)) *
                (b * (2 * exOneG a) + a * (2 * exOneG b))) := by
              rw [hprod_id]
    rw [h_eq, div_le_iff₀ hden_pos]
    calc 2 * (b - a) * (b + a) = (1 / 3 : ℝ) * (b - a) * (6 * (b + a)) := by ring
      _ ≤ (1 / 3 : ℝ) * (b - a) *
            (((2 * exOneG b) * (2 * exOneG a)) * (b * (2 * exOneG a) + a * (2 * exOneG b))) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (φ x) (φ y), abs_sub_comm x y]
    exact hφ_diff x y hx_lo hy_lo hxy
  · exact hφ_diff y x hy_lo hx_lo hyx

private lemma exOne_fderiv_tsmResidual (x : Fin 1 → ℝ) (hx : 0 < x 0) (v : Fin 1 → ℝ) :
    fderiv ℝ (tsmResidual exOneE exOneF exOneB) x v 0 =
      (x 0 / (2 * exOneG (x 0)) - 1) * v 0 := by
  have hx_pos : x ∈ posOrthant (Fin 1) := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; exact hx
  have hd := (hasFDerivAt_tsmResidual exOneA_isRegularSplitting.isWeakRegularSplitting
    (b := exOneB) (fun _ ↦ by dsimp only [exOneB]; exact zero_lt_one) hx_pos).fderiv
  rw [hd]
  have hjac : tsmStepJacMat exOneE exOneF exOneB x 0 0 = x 0 / (2 * exOneG (x 0)) := by
    rw [tsmStepJacMat_def]
    have hg_pos : tsmStep exOneE exOneF exOneB x ∈ posOrthant (Fin 1) :=
      tsmStep_mem_posOrthant exOneA_isRegularSplitting.isWeakRegularSplitting
        (b := exOneB) (fun _ ↦ by dsimp only [exOneB]; exact zero_lt_one)
        (fun i ↦ (hx_pos i).le)
    rw [exOneA_isRegularSplitting.1.2.inv_contractMat_eq hg_pos]
    have hME := exOneE_majorizationMatrix
    have hinv : (majorizationMatrix exOneE)⁻¹ =
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [hME]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    have hsemi : semiSymmetrize exOneF = unitTensor 3 (Fin 1) := by
      rw [exOneF, semiSymmetrize_unitTensor]
    have hcmat : contractMat (semiSymmetrize exOneF) x =
        Matrix.diagonal (fun _ : Fin 1 ↦ x 0) := by
      rw [hsemi]
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi; subst hj
      have hall : ∀ s : Fin 3,
          (Fin.cons (0 : Fin 1) (Fin.cons 0 (fun _ : Fin 1 ↦ (0 : Fin 1))) :
            Fin 3 → Fin 1) s =
            (Fin.cons (0 : Fin 1) (Fin.cons 0 (fun _ : Fin 1 ↦ (0 : Fin 1))) :
              Fin 3 → Fin 1) ⟨0, Nat.succ_pos 2⟩ := fun _ ↦ Subsingleton.elim _ _
      rw [contractMat_apply, Matrix.diagonal_apply_eq,
        Finset.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin 1))]
      · rw [unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_left hall, one_mul, Fin.prod_univ_one]
      · intro t _ ht; exact absurd (Subsingleton.elim t _) ht
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hcmat, hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.diagonal_apply_eq, pow_one, Matrix.smul_apply, smul_eq_mul,
      exOne_tsmStep_apply]
    ring
  simp only [FunLike.coe_sub, ContinuousLinearMap.coe_id',
    LinearMap.coe_toContinuousLinearMap', Pi.sub_apply, id_eq, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, hjac]
  ring

/-- **Counterexample for Lemma 4.6 ((4.1) and (4.2) lower bound on
$\mathbb{R}_{++}^n$)**: on the $1$-dimensional strong $\mathcal{M}$-tensor `exOneA` with regular
splitting `exOneA = exOneE - exOneF`, positive right-hand side `exOneB`, and unique positive
solution `exOneXStar = ![1]`, all conclusions of Lemma 4.4 (i), (ii), and (iv) hold on
$\mathbb{U}_{1/10}$ with $\delta = 1/10$, $c = 3/5$, and $\gamma = 1/3$ (in both
`weightedInfNorm` and Euclidean $2$-norm), yet:
- at `xLow = ![1 / 10] ∈ ℝ_{++}^1`, the quadratic Taylor bound (4.1) fails;
- at `xHigh = ![10] ∈ ℝ_{++}^1`, the lower bound of (4.2) fails. -/
theorem erratum_lemain_lower_and_taylor_counterexample :
    IsStrongMTensor exOneA ∧
    IsRegularSplitting exOneA exOneE exOneF ∧
    exOneB ∈ posOrthant (Fin 1) ∧
    exOneXStar ∈ posOrthant (Fin 1) ∧
    contract exOneA exOneXStar = exOneB ∧
    (∀ x ∈ weightedClosedBall exOneXStar (1 / 10),
      tsmStep exOneE exOneF exOneB x ∈ weightedClosedBall exOneXStar (1 / 10)) ∧
    (∀ x ∈ weightedClosedBall exOneXStar (1 / 10),
      ∀ y ∈ weightedClosedBall exOneXStar (1 / 10),
      weightedInfNorm exOneXStar (tsmStep exOneE exOneF exOneB x -
        tsmStep exOneE exOneF exOneB y) ≤
        (3 / 5 : ℝ) * weightedInfNorm exOneXStar (x - y)) ∧
    (∀ x ∈ weightedClosedBall exOneXStar (1 / 10),
      ∀ y ∈ weightedClosedBall exOneXStar (1 / 10), ∀ v : Fin 1 → ℝ,
      weightedInfNorm exOneXStar
        (fderiv ℝ (tsmResidual exOneE exOneF exOneB) x v -
          fderiv ℝ (tsmResidual exOneE exOneF exOneB) y v) ≤
        (1 / 3 : ℝ) * weightedInfNorm exOneXStar (x - y) * weightedInfNorm exOneXStar v) ∧
    (∃ xLow ∈ posOrthant (Fin 1),
      ((1 / 3 : ℝ) / 2) * weightedInfNorm exOneXStar (xLow - exOneXStar) ^ 2 <
        weightedInfNorm exOneXStar
          (tsmResidual exOneE exOneF exOneB xLow -
            fderiv ℝ (tsmResidual exOneE exOneF exOneB) exOneXStar (xLow - exOneXStar))) ∧
    (∃ xHigh ∈ posOrthant (Fin 1),
      weightedInfNorm exOneXStar (tsmResidual exOneE exOneF exOneB xHigh) <
        (1 - (3 / 5 : ℝ)) * weightedInfNorm exOneXStar (xHigh - exOneXStar)) := by
  have hxStar_pos : exOneXStar ∈ posOrthant (Fin 1) := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp [exOneXStar]
  have hb_pos : exOneB ∈ posOrthant (Fin 1) := fun _ ↦ zero_lt_one
  have hmem_iff : ∀ x : Fin 1 → ℝ,
      x ∈ weightedClosedBall exOneXStar (1 / 10) ↔ |x 0 - 1| ≤ 1 / 10 := fun x ↦ by
    rw [mem_weightedClosedBall, exOne_weightedInfNorm_eq, Pi.sub_apply, exOneXStar]
  have hg1 : exOneG 1 = 1 := by
    dsimp only [exOneG]; norm_num
  have hself : ∀ x ∈ weightedClosedBall exOneXStar (1 / 10),
      tsmStep exOneE exOneF exOneB x ∈ weightedClosedBall exOneXStar (1 / 10) := by
    intro x hx
    rw [hmem_iff] at hx ⊢
    rw [exOne_tsmStep_apply, ← hg1]
    exact (exOneG_sub_abs_le hx (by norm_num)).trans (by linarith)
  have hcontr : ∀ x ∈ weightedClosedBall exOneXStar (1 / 10),
      ∀ y ∈ weightedClosedBall exOneXStar (1 / 10),
      weightedInfNorm exOneXStar (tsmStep exOneE exOneF exOneB x -
        tsmStep exOneE exOneF exOneB y) ≤
        (3 / 5 : ℝ) * weightedInfNorm exOneXStar (x - y) := by
    intro x hx y hy
    rw [hmem_iff] at hx hy
    rw [exOne_weightedInfNorm_eq, exOne_weightedInfNorm_eq, Pi.sub_apply, Pi.sub_apply,
      exOne_tsmStep_apply, exOne_tsmStep_apply]
    exact exOneG_sub_abs_le hx hy
  have hLip : ∀ x ∈ weightedClosedBall exOneXStar (1 / 10),
      ∀ y ∈ weightedClosedBall exOneXStar (1 / 10), ∀ v : Fin 1 → ℝ,
      weightedInfNorm exOneXStar
        (fderiv ℝ (tsmResidual exOneE exOneF exOneB) x v -
          fderiv ℝ (tsmResidual exOneE exOneF exOneB) y v) ≤
        (1 / 3 : ℝ) * weightedInfNorm exOneXStar (x - y) * weightedInfNorm exOneXStar v := by
    intro x hx y hy v
    rw [hmem_iff] at hx hy
    have hx_pos : 0 < x 0 := by linarith [(abs_le.mp hx).1]
    have hy_pos : 0 < y 0 := by linarith [(abs_le.mp hy).1]
    rw [exOne_weightedInfNorm_eq, exOne_weightedInfNorm_eq, exOne_weightedInfNorm_eq,
      Pi.sub_apply, Pi.sub_apply, exOne_fderiv_tsmResidual x hx_pos v,
      exOne_fderiv_tsmResidual y hy_pos v]
    have hcalc : (x 0 / (2 * exOneG (x 0)) - 1) * v 0 -
          (y 0 / (2 * exOneG (y 0)) - 1) * v 0 =
        (x 0 / (2 * exOneG (x 0)) - y 0 / (2 * exOneG (y 0))) * v 0 := by ring
    rw [hcalc, abs_mul]
    exact mul_le_mul_of_nonneg_right (exOne_deriv_lip hx hy) (abs_nonneg _)
  refine ⟨exOneA_isStrongMTensor, exOneA_isRegularSplitting, hb_pos, hxStar_pos,
    exOne_contract_xStar, hself, hcontr, hLip, ?_, ?_⟩
  · let xLow : Fin 1 → ℝ := fun _ ↦ 1 / 10
    have hxLow_pos : xLow ∈ posOrthant (Fin 1) := fun _ ↦ by norm_num [xLow]
    refine ⟨xLow, hxLow_pos, ?_⟩
    rw [exOne_weightedInfNorm_eq, exOne_weightedInfNorm_eq, Pi.sub_apply, Pi.sub_apply,
      exOne_fderiv_tsmResidual exOneXStar (by simp [exOneXStar]) (xLow - exOneXStar),
      tsmResidual_apply, exOne_tsmStep_apply]
    have hx1 : (xLow - exOneXStar) 0 = -9 / 10 := by
      simp [xLow, exOneXStar]; norm_num
    have hg1_val : exOneXStar 0 / (2 * exOneG (exOneXStar 0)) - 1 = -1 / 2 := by
      simp only [exOneXStar, hg1]; norm_num
    have hxLow0 : xLow 0 = 1 / 10 := rfl
    have hxStar0 : exOneXStar 0 = 1 := rfl
    rw [hx1, hg1_val, hxLow0, hxStar0]
    have hsqrt_gt : (0.685 : ℝ) < exOneG (1 / 10) := by
      dsimp only [exOneG]
      refine Real.lt_sqrt_of_sq_lt ?_
      norm_num
    have hdiff_pos : 0 < exOneG (1 / 10) - 1 / 10 - (-1 / 2) * (-9 / 10) := by linarith
    rw [abs_of_pos hdiff_pos, show |(1 / 10 - 1 : ℝ)| = 9 / 10 by norm_num]
    linarith
  · let xHigh : Fin 1 → ℝ := fun _ ↦ 10
    have hxHigh_pos : xHigh ∈ posOrthant (Fin 1) := fun _ ↦ by norm_num [xHigh]
    refine ⟨xHigh, hxHigh_pos, ?_⟩
    rw [exOne_weightedInfNorm_eq, exOne_weightedInfNorm_eq, Pi.sub_apply,
      tsmResidual_apply, exOne_tsmStep_apply]
    have hxHigh0 : xHigh 0 = 10 := rfl
    have hxStar0 : exOneXStar 0 = 1 := rfl
    rw [hxHigh0, hxStar0]
    have hsqrt_gt : (7.1 : ℝ) < exOneG 10 := by
      dsimp only [exOneG]; refine Real.lt_sqrt_of_sq_lt ?_; norm_num
    have hsqrt_lt : exOneG 10 < 10 := by
      dsimp only [exOneG]; refine Real.sqrt_lt' (by norm_num) |>.mpr ?_; norm_num
    rw [abs_of_neg (by linarith), show |(10 - 1 : ℝ)| = 9 by norm_num]
    linarith

/-- **Counterexample for Theorem 4.7 (`anderson.tex`, line 454,
$\mathbb{U}_{\hat{\delta}} \subseteq \mathbb{I}$)**: for *every* strong $\mathcal{M}$-tensor
$\mathcal{A}$ (`[NeZero n]`), $\mathbf{b} \in \mathbb{R}_{++}^n$, positive solution
$\mathbf{x}^* \in \mathbb{R}_{++}^n$, and *every* radius $\hat{\delta} > 0$, neither
`weightedClosedBall xStar δHat` nor `euclideanClosedBall xStar δHat` is contained in the
subsolution cone $\mathbb{I}$. -/
theorem erratum_thmAdd0_ball_not_subset_subsolutionCone {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} {b xStar : Fin n → ℝ}
    (hb : b ∈ posOrthant (Fin n)) (hxStar : xStar ∈ posOrthant (Fin n))
    (hsol : contract A xStar = b) {δHat : ℝ} (hδHat : 0 < δHat) :
    ¬ (weightedClosedBall xStar δHat ⊆ subsolutionCone A b) ∧
      ¬ (euclideanClosedBall xStar δHat ⊆ subsolutionCone A b) := by
  have hx0 : 0 < ‖(WithLp.equiv 2 (Fin n → ℝ)).symm xStar‖ + 1 := by positivity
  let t : ℝ := min (1 / 2) (δHat / (2 * (‖(WithLp.equiv 2 (Fin n → ℝ)).symm xStar‖ + 1)))
  let t_w : ℝ := min (1 / 2) (δHat / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have htw_pos : 0 < t_w := lt_min (by norm_num) (by positivity)
  have hnot_sub : ∀ s : ℝ, 0 < s → (1 + s) • xStar ∉ subsolutionCone A b := by
    intro s hs hmem
    have hhom := congrFun (contract_smul_right (Nat.succ_pos _) A (1 + s) xStar) 0
    simp only [Pi.smul_apply, smul_eq_mul, congrFun hsol 0, Nat.succ_sub_one] at hhom
    have hgt1 : 1 < (1 + s) ^ (m + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero m)
    have hle := ((mem_subsolutionCone.mp hmem).2 0).2
    rw [hhom] at hle
    have hstrict : b 0 < (1 + s) ^ (m + 1) * b 0 := lt_mul_of_one_lt_left (hb 0) hgt1
    linarith
  have hw_mem : (1 + t_w) • xStar ∈ weightedClosedBall xStar δHat := by
    rw [mem_weightedClosedBall]
    have hdiff : (1 + t_w) • xStar - xStar = t_w • xStar := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, weightedInfNorm_smul, abs_of_pos htw_pos]
    have hunit : weightedInfNorm xStar xStar = 1 := by
      refine le_antisymm
        ((weightedInfNorm_le_iff zero_le_one).mpr fun i ↦ by simp [(hxStar i).ne']) ?_
      have h0 := abs_div_le_weightedInfNorm xStar xStar 0
      simpa [(hxStar 0).ne'] using h0
    rw [hunit, mul_one]
    exact (min_le_right _ _).trans (by linarith)
  have he_mem : (1 + t) • xStar ∈ euclideanClosedBall xStar δHat := by
    rw [mem_euclideanClosedBall]
    have hdiff : (1 + t) • xStar - xStar = t • xStar := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsmul : (WithLp.equiv 2 (Fin n → ℝ)).symm (t • xStar) =
        t • (WithLp.equiv 2 (Fin n → ℝ)).symm xStar := rfl
    rw [hdiff, hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hle_t : t ≤ δHat / (2 * (‖(WithLp.equiv 2 (Fin n → ℝ)).symm xStar‖ + 1)) :=
      min_le_right _ _
    have hmul : t * (‖(WithLp.equiv 2 (Fin n → ℝ)).symm xStar‖ + 1) ≤ δHat / 2 := by
      calc t * (‖(WithLp.equiv 2 (Fin n → ℝ)).symm xStar‖ + 1)
          ≤ (δHat / (2 * (‖(WithLp.equiv 2 (Fin n → ℝ)).symm xStar‖ + 1))) *
              (‖(WithLp.equiv 2 (Fin n → ℝ)).symm xStar‖ + 1) :=
            mul_le_mul_of_nonneg_right hle_t hx0.le
        _ = δHat / 2 := by field_simp [hx0.ne']
    have hnorm_le : t * ‖(WithLp.equiv 2 (Fin n → ℝ)).symm xStar‖ ≤
        t * (‖(WithLp.equiv 2 (Fin n → ℝ)).symm xStar‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    linarith
  exact ⟨fun hsub ↦ hnot_sub t_w htw_pos (hsub hw_mem),
    fun hsub ↦ hnot_sub t ht_pos (hsub he_mem)⟩

private lemma exOneG_mono_and_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x < exOneG x ∧ exOneG x < 1 := by
  have h1 : x < exOneG x := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  have h2 : exOneG x < 1 := by
    refine (Real.sqrt_lt' zero_lt_one).mpr ?_
    nlinarith
  exact ⟨h1, h2⟩

private lemma exOne_residual_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    exOneG b - b < exOneG a - a := by
  have hb : 0 < b := ha.trans hab
  have hga := exOneG_pos a
  have hgb := exOneG_pos b
  have hga2 : a < 2 * exOneG a := by
    have hsq : a ^ 2 < (2 * exOneG a) ^ 2 := by
      have h : 4 * exOneG a ^ 2 = 2 * a ^ 2 + 2 := by
        dsimp only [exOneG]; rw [Real.sq_sqrt (by positivity)]; ring
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hgb2 : b < 2 * exOneG b := by
    have hsq : b ^ 2 < (2 * exOneG b) ^ 2 := by
      have h : 4 * exOneG b ^ 2 = 2 * b ^ 2 + 2 := by
        dsimp only [exOneG]; rw [Real.sq_sqrt (by positivity)]; ring
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hsq_diff : exOneG b ^ 2 - exOneG a ^ 2 = (b ^ 2 - a ^ 2) / 2 := by
    dsimp only [exOneG]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hdiff_eq : (exOneG b - exOneG a) * (2 * (exOneG b + exOneG a)) = (b - a) * (b + a) := by
    nlinarith [hsq_diff]
  have hlt : exOneG b - exOneG a < b - a := by
    have hden_lt : b + a < 2 * (exOneG b + exOneG a) := by linarith
    have hsum_pos : 0 < b + a := by linarith
    have hba_pos : 0 < b - a := by linarith
    have h_mul : (exOneG b - exOneG a) * (2 * (exOneG b + exOneG a)) <
        (b - a) * (2 * (exOneG b + exOneG a)) := by
      rw [hdiff_eq]
      exact mul_lt_mul_of_pos_left hden_lt hba_pos
    exact lt_of_mul_lt_mul_right h_mul (by positivity)
  linarith

private lemma exOne_residual_convex_ratio {z₀ z₁ z₂ : ℝ}
    (hz₀ : 0 < z₀) (h01 : z₀ < z₁) (h12 : z₁ < z₂)
    (hz₁_eq : z₁ = exOneG z₀) (hz₂_eq : z₂ = exOneG z₁) :
    (exOneG z₁ - z₁) ^ 2 < (exOneG z₀ - z₀) * (exOneG z₂ - z₂) := by
  let g' : ℝ → ℝ := fun t ↦ t / (2 * exOneG t)
  have hderiv : ∀ t : ℝ, HasDerivAt exOneG (g' t) t := by
    intro t
    have hinner : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) / 2) ((2 * t) / 2) t :=
      (((hasDerivAt_pow 2 t).add_const 1).div_const 2).congr_deriv (by ring)
    have hsqrt := hinner.sqrt (show (t ^ 2 + 1) / 2 ≠ 0 by positivity)
    refine hsqrt.congr_deriv ?_
    dsimp only [g', exOneG]
    ring
  have hcont : ContinuousOn exOneG (Set.Icc z₀ z₁) := fun t _ ↦
    (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨ξ₀, ⟨hξ₀_gt, hξ₀_lt⟩, hslope₀⟩ := exists_hasDerivAt_eq_slope exOneG g' h01 hcont
    (fun t _ ↦ hderiv t)
  have hcont1 : ContinuousOn exOneG (Set.Icc z₁ z₂) := fun t _ ↦
    (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, ⟨hξ₁_gt, hξ₁_lt⟩, hslope₁⟩ := exists_hasDerivAt_eq_slope exOneG g' h12 hcont1
    (fun t _ ↦ hderiv t)
  have hξ₀_pos : 0 < ξ₀ := hz₀.trans hξ₀_gt
  have hξ_lt : ξ₀ < ξ₁ := hξ₀_lt.trans hξ₁_gt
  have hξ₁_pos : 0 < ξ₁ := hξ₀_pos.trans hξ_lt
  have hg'_lt : g' ξ₀ < g' ξ₁ := by
    have hg0_pos : 0 < g' ξ₀ := div_pos hξ₀_pos (mul_pos zero_lt_two (exOneG_pos ξ₀))
    have hg1_pos : 0 < g' ξ₁ := div_pos hξ₁_pos (mul_pos zero_lt_two (exOneG_pos ξ₁))
    have hsq0 : g' ξ₀ ^ 2 = ξ₀ ^ 2 / (2 * (ξ₀ ^ 2 + 1)) := by
      have h : exOneG ξ₀ ^ 2 = (ξ₀ ^ 2 + 1) / 2 := by
        dsimp only [exOneG]; rw [Real.sq_sqrt (by positivity)]
      dsimp only [g']
      rw [div_pow, mul_pow, h]
      ring
    have hsq1 : g' ξ₁ ^ 2 = ξ₁ ^ 2 / (2 * (ξ₁ ^ 2 + 1)) := by
      have h : exOneG ξ₁ ^ 2 = (ξ₁ ^ 2 + 1) / 2 := by
        dsimp only [exOneG]; rw [Real.sq_sqrt (by positivity)]
      dsimp only [g']
      rw [div_pow, mul_pow, h]
      ring
    have hsq_lt : g' ξ₀ ^ 2 < g' ξ₁ ^ 2 := by
      rw [hsq0, hsq1, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hg1_pos.le hsq_lt
  have hf0 : 0 < exOneG z₀ - z₀ := by linarith
  have hf1 : 0 < exOneG z₁ - z₁ := by linarith
  have hnum0 : exOneG z₁ - exOneG z₀ = exOneG z₁ - z₁ := by rw [hz₁_eq]
  have hden0 : z₁ - z₀ = exOneG z₀ - z₀ := by rw [hz₁_eq]
  have hnum1 : exOneG z₂ - exOneG z₁ = exOneG z₂ - z₂ := by rw [hz₂_eq]
  have hden1 : z₂ - z₁ = exOneG z₁ - z₁ := by rw [hz₂_eq]
  rw [hnum0, hden0] at hslope₀
  rw [hnum1, hden1] at hslope₁
  have hratio : (exOneG z₁ - z₁) / (exOneG z₀ - z₀) <
      (exOneG z₂ - z₂) / (exOneG z₁ - z₁) := by
    rw [← hslope₀, ← hslope₁]
    exact hg'_lt
  calc (exOneG z₁ - z₁) ^ 2
      = ((exOneG z₁ - z₁) / (exOneG z₀ - z₀)) * ((exOneG z₀ - z₀) * (exOneG z₁ - z₁)) := by
        field_simp [hf0.ne']
    _ < ((exOneG z₂ - z₂) / (exOneG z₁ - z₁)) * ((exOneG z₀ - z₀) * (exOneG z₁ - z₁)) :=
        mul_lt_mul_of_pos_right hratio (mul_pos hf0 hf1)
    _ = (exOneG z₀ - z₀) * (exOneG z₂ - z₂) := by field_simp [hf1.ne']

/-- **Counterexample for Theorem 4.7 (`anderson.tex`, line 454, unconditional
$\mathbf{y}_k \in \mathbb{U}_{\hat{\delta}}$)**: on `exOneA` with Gauss–Seidel/Jacobi splitting
`exOneA = exOneE - exOneF`, $\mathbf{b} = (1)$, $m = 2$, $\kappa_\alpha = 1$, and
$\theta_k = 0 \in [0, 1)$, for *every* $\delta > 0$, there exists an initial point
$\mathbf{z}_0 \in (\mathbb{I} \setminus \{\mathbf{x}^*\}) \cap \mathbb{U}_\delta$ (in both
`weightedInfNorm` and Euclidean $2$-norm) such that for *every* $\hat{\delta} > 0$, there is an
RTSMRAA trajectory starting at $\mathbf{z}_0$ whose Step 8 candidate $\mathbf{y}_3$ violates
$\mathbf{y}_3 \in \mathbb{U}_{\hat{\delta}}$ (in both norms), because the Step 9 safeguard fails
at $k = 2$. -/
theorem erratum_thmAdd0_y_not_in_ball :
    ∀ δ : ℝ, 0 < δ →
      ∃ z₀ ∈ subsolutionCone exOneA exOneB,
        z₀ ≠ exOneXStar ∧
        z₀ ∈ weightedClosedBall exOneXStar δ ∧
        z₀ ∈ euclideanClosedBall exOneXStar δ ∧
        ∀ δHat : ℝ, 0 < δHat →
          ∃ (z μ y : ℕ → Fin 1 → ℝ) (α : (k : ℕ) → Fin (min 2 k + 1) → ℝ),
            z 0 = z₀ ∧
            IsRtsmraaTrajectory exOneE exOneF exOneB (weightedInfNorm exOneXStar)
              2 1 (fun _ ↦ 0) z μ y α ∧
            y 3 ∉ weightedClosedBall exOneXStar δHat ∧
            y 3 ∉ euclideanClosedBall exOneXStar δHat := by
  intro δ hδ
  let r : ℝ := min (δ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le_quarter : r ≤ 1 / 4 := min_le_right _ _
  have hr_le_δ : r ≤ δ := (min_le_left _ _).trans (by linarith)
  let z₀ : Fin 1 → ℝ := fun _ ↦ 1 - r
  have hz₀_pos : z₀ ∈ posOrthant (Fin 1) := fun _ ↦ by
    change 0 < 1 - r; linarith
  have hz₀_sub : z₀ ∈ subsolutionCone exOneA exOneB := by
    rw [mem_subsolutionCone]
    refine ⟨hz₀_pos, fun i ↦ ?_⟩
    have hcontract : contract exOneA z₀ i = (1 - r) ^ 2 := by
      rw [exOneA, contract_unitTensor_apply (Nat.succ_pos _)]
    rw [hcontract]
    refine ⟨sq_pos_of_pos (by linarith), ?_⟩
    change (1 - r) ^ 2 ≤ 1
    nlinarith
  have hz₀_ne : z₀ ≠ exOneXStar := by
    intro h
    have h0 := congrFun h 0
    simp only [z₀, exOneXStar] at h0
    linarith
  have hz₀_w : z₀ ∈ weightedClosedBall exOneXStar δ := by
    rw [mem_weightedClosedBall, exOne_weightedInfNorm_eq, Pi.sub_apply]
    simp only [z₀, exOneXStar, sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
    exact hr_le_δ
  have hz₀_e : z₀ ∈ euclideanClosedBall exOneXStar δ := by
    rw [mem_euclideanClosedBall, exOne_euclideanNorm_eq, Pi.sub_apply]
    simp only [z₀, exOneXStar, sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
    exact hr_le_δ
  refine ⟨z₀, hz₀_sub, hz₀_ne, hz₀_w, hz₀_e, fun δHat hδHat ↦ ?_⟩
  let z : ℕ → Fin 1 → ℝ := fun k ↦ (tsmStep exOneE exOneF exOneB)^[k] z₀
  let μ : ℕ → Fin 1 → ℝ := fun k ↦
    if k = 0 then z₀ else tsmStep exOneE exOneF exOneB (z (k - 1))
  have hz_succ : ∀ k : ℕ, z (k + 1) = tsmStep exOneE exOneF exOneB (z k) := fun k ↦
    Function.iterate_succ_apply' _ k z₀
  have hμ_succ : ∀ k : ℕ, μ (k + 1) = z (k + 1) := fun k ↦ by
    dsimp only [μ]
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, hz_succ k]
  have hz_step_val : ∀ k : ℕ, z (k + 1) 0 = exOneG (z k 0) := fun k ↦ by
    rw [hz_succ k, exOne_tsmStep_apply]
  have hz_in_Ioo : ∀ k : ℕ, 0 < z k 0 ∧ z k 0 < 1 := by
    intro k
    induction k with
    | zero =>
      dsimp only [z, Function.iterate_zero_apply, z₀]
      exact ⟨by linarith, by linarith⟩
    | succ k ih =>
      rw [hz_step_val k]
      exact ⟨exOneG_pos _, (exOneG_mono_and_bound ih.1 ih.2).2⟩
  let f : ℕ → ℝ := fun k ↦ (tsmResidual exOneE exOneF exOneB (z k)) 0
  have hf_eq : ∀ k : ℕ, f k = exOneG (z k 0) - z k 0 := fun k ↦ by
    simp only [f, tsmResidual_apply, exOne_tsmStep_apply]
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ by
    rw [hf_eq k]
    linarith [(exOneG_mono_and_bound (hz_in_Ioo k).1 (hz_in_Ioo k).2).1]
  have hz01 : z 0 0 < z 1 0 := by
    rw [hz_step_val 0]
    exact (exOneG_mono_and_bound (hz_in_Ioo 0).1 (hz_in_Ioo 0).2).1
  have hz12 : z 1 0 < z 2 0 := by
    rw [hz_step_val 1]
    exact (exOneG_mono_and_bound (hz_in_Ioo 1).1 (hz_in_Ioo 1).2).1
  have hf01 : f 1 < f 0 := by
    rw [hf_eq 0, hf_eq 1]
    exact exOne_residual_strictAnti (hz_in_Ioo 0).1 hz01
  have hf12 : f 2 < f 1 := by
    rw [hf_eq 1, hf_eq 2]
    exact exOne_residual_strictAnti (hz_in_Ioo 1).1 hz12
  have hf_conv : (f 1) ^ 2 < f 0 * f 2 := by
    rw [hf_eq 0, hf_eq 1, hf_eq 2]
    exact exOne_residual_convex_ratio (hz_in_Ioo 0).1 hz01 hz12 (hz_step_val 0) (hz_step_val 1)
  let D : ℝ := (f 0 * f 2 - f 1 ^ 2) / (f 1 - f 2)
  have hD_pos : 0 < D := div_pos (by linarith) (by linarith)
  let c₀ : ℝ := z 0 0 + f 0 + f 1 ^ 2 / (f 1 - f 2)
  let t : ℝ := (-(δHat + 1) - c₀) / D
  let α₁ : Fin 2 → ℝ := fun i ↦
    if i.1 = 0 then -(f 1) / (f 0 - f 1) else f 0 / (f 0 - f 1)
  let α₂ : Fin 3 → ℝ := fun i ↦
    if i.1 = 0 then t
    else if i.1 = 1 then (-t * f 0 - (1 - t) * f 2) / (f 1 - f 2)
    else ((1 - t) * f 1 + t * f 0) / (f 1 - f 2)
  let α : (k : ℕ) → Fin (min 2 k + 1) → ℝ := fun k ↦
    match k with
    | 0 => fun _ ↦ 1
    | 1 => α₁
    | 2 => α₂
    | k + 3 =>
      (exists_affineWeight_min_norm (min 2 (k + 3))
        (rtsmraaResWindow exOneE exOneF exOneB z 2 (k + 3))).choose
  let y : ℕ → Fin 1 → ℝ := fun k ↦
    match k with
    | 0 => z₀
    | 1 => z 1
    | k + 2 => affineComb (rtsmraaStepWindow exOneE exOneF exOneB z 2 (k + 1)) (α (k + 1))
  have hy3_eq : y 3 = fun _ ↦ -(δHat + 1) := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hz10 : z 1 0 = z 0 0 + f 0 := by rw [hf_eq 0, hz_step_val 0]; ring
    have hz20 : z 2 0 = z 0 0 + f 0 + f 1 := by rw [hf_eq 1, hz_step_val 1, hz10]; ring
    have hz30 : z 3 0 = z 0 0 + f 0 + f 1 + f 2 := by rw [hf_eq 2, hz_step_val 2, hz20]; ring
    have hα_val : α 2 = α₂ := rfl
    have hy3_def : y 3 = affineComb (rtsmraaStepWindow exOneE exOneF exOneB z 2 2) (α 2) := rfl
    rw [hy3_def, hα_val, affineComb_def, Finset.sum_apply]
    change (∑ c : Fin 3, (α₂ c • rtsmraaStepWindow exOneE exOneF exOneB z 2 2 c) 0) = -(δHat + 1)
    rw [Fin.sum_univ_three]
    simp only [rtsmraaStepWindow_apply, Pi.smul_apply, smul_eq_mul, α₂]
    have h0' : (2 - min 2 2 + (0 : Fin 3).1) = 0 := by norm_num
    have h1' : (2 - min 2 2 + (1 : Fin 3).1) = 1 := by norm_num
    have h2' : (2 - min 2 2 + (2 : Fin 3).1) = 2 := by norm_num
    rw [h0', h1', h2', ← hz_succ 0, ← hz_succ 1, ← hz_succ 2, hz10, hz20, hz30]
    have hα0 : (if (0 : Fin 3).1 = 0 then t
        else if (0 : Fin 3).1 = 1 then (-t * f 0 - (1 - t) * f 2) / (f 1 - f 2)
        else ((1 - t) * f 1 + t * f 0) / (f 1 - f 2)) = t := by norm_num
    have hα1 : (if (1 : Fin 3).1 = 0 then t
        else if (1 : Fin 3).1 = 1 then (-t * f 0 - (1 - t) * f 2) / (f 1 - f 2)
        else ((1 - t) * f 1 + t * f 0) / (f 1 - f 2)) =
        (-t * f 0 - (1 - t) * f 2) / (f 1 - f 2) := by norm_num
    have hα2 : (if (2 : Fin 3).1 = 0 then t
        else if (2 : Fin 3).1 = 1 then (-t * f 0 - (1 - t) * f 2) / (f 1 - f 2)
        else ((1 - t) * f 1 + t * f 0) / (f 1 - f 2)) =
        ((1 - t) * f 1 + t * f 0) / (f 1 - f 2) := by norm_num
    rw [hα0, hα1, hα2]
    have hne : f 1 - f 2 ≠ 0 := by linarith
    calc t * (z 0 0 + f 0) +
          (-t * f 0 - (1 - t) * f 2) / (f 1 - f 2) * (z 0 0 + f 0 + f 1) +
          ((1 - t) * f 1 + t * f 0) / (f 1 - f 2) * (z 0 0 + f 0 + f 1 + f 2)
        = (z 0 0 + f 0 + f 1 ^ 2 / (f 1 - f 2)) +
            t * ((f 0 * f 2 - f 1 ^ 2) / (f 1 - f 2)) := by
          field_simp [hne]; ring
      _ = c₀ + t * D := rfl
      _ = -(δHat + 1) := by dsimp only [t]; field_simp [hD_pos.ne']; ring
  have htraj : IsRtsmraaTrajectory exOneE exOneF exOneB (weightedInfNorm exOneXStar)
      2 1 (fun _ ↦ 0) z μ y α := by
    refine ⟨hz_succ 0, hμ_succ 0, rfl, fun k hk ↦ ?_⟩
    refine ⟨(hμ_succ k).trans (hz_succ k), ?_, ?_, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [isAffineWeight_iff]
        have heq : α 1 = α₁ := rfl
        rw [heq]
        change ∑ j : Fin 2, α₁ j = 1
        rw [Fin.sum_univ_two]
        have h0 : α₁ (0 : Fin 2) = -(f 1) / (f 0 - f 1) := by simp [α₁]
        have h1 : α₁ (1 : Fin 2) = f 0 / (f 0 - f 1) := by simp [α₁]
        rw [h0, h1]
        have hne : f 0 - f 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      · rcases eq_or_lt_of_le (show 2 ≤ k from hk2) with rfl | hk3
        · rw [isAffineWeight_iff]
          have heq : α 2 = α₂ := rfl
          rw [heq]
          change ∑ j : Fin 3, α₂ j = 1
          rw [Fin.sum_univ_three]
          have h0 : α₂ (0 : Fin 3) = t := by simp [α₂]
          have h1 : α₂ (1 : Fin 3) = (-t * f 0 - (1 - t) * f 2) / (f 1 - f 2) := by
            simp [α₂]
          have h2 : α₂ (2 : Fin 3) = ((1 - t) * f 1 + t * f 0) / (f 1 - f 2) := by
            simp [α₂]
          rw [h0, h1, h2]
          have hne : f 1 - f 2 ≠ 0 := by linarith
          field_simp [hne]; ring
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk3
          exact (exists_affineWeight_min_norm (min 2 (k' + 3))
            (rtsmraaResWindow exOneE exOneF exOneB z 2 (k' + 3))).choose_spec.1
    · intro α' hα'
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have h0 : affineComb (rtsmraaResWindow exOneE exOneF exOneB z 2 1) (α 1) = 0 := by
          ext j
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          have heq : α 1 = α₁ := rfl
          rw [affineComb_def, heq, Finset.sum_apply]
          change (∑ c : Fin 2, (α₁ c • rtsmraaResWindow exOneE exOneF exOneB z 2 1 c) 0) = 0
          rw [Fin.sum_univ_two]
          simp only [rtsmraaResWindow_apply, Pi.smul_apply, smul_eq_mul,
            show 1 - min 2 1 + (0 : Fin 2).1 = 0 by norm_num,
            show 1 - min 2 1 + (1 : Fin 2).1 = 1 by norm_num]
          change α₁ 0 * f 0 + α₁ 1 * f 1 = 0
          have h0' : α₁ 0 = -(f 1) / (f 0 - f 1) := by simp [α₁]
          have h1' : α₁ 1 = f 0 / (f 0 - f 1) := by simp [α₁]
          rw [h0', h1']
          have hne : f 0 - f 1 ≠ 0 := by linarith
          field_simp [hne]; ring
        rw [h0, weightedInfNorm_zero]
        exact weightedInfNorm_nonneg exOneXStar _
      · rcases eq_or_lt_of_le (show 2 ≤ k from hk2) with rfl | hk3
        · have h0 : affineComb (rtsmraaResWindow exOneE exOneF exOneB z 2 2) (α 2) = 0 := by
            ext j
            have hj : j = 0 := Subsingleton.elim j 0; subst hj
            have heq : α 2 = α₂ := rfl
            rw [affineComb_def, heq, Finset.sum_apply]
            change (∑ c : Fin 3, (α₂ c • rtsmraaResWindow exOneE exOneF exOneB z 2 2 c) 0) = 0
            rw [Fin.sum_univ_three]
            simp only [rtsmraaResWindow_apply, Pi.smul_apply, smul_eq_mul,
              show 2 - min 2 2 + (0 : Fin 3).1 = 0 by norm_num,
              show 2 - min 2 2 + (1 : Fin 3).1 = 1 by norm_num,
              show 2 - min 2 2 + (2 : Fin 3).1 = 2 by norm_num]
            change α₂ 0 * f 0 + α₂ 1 * f 1 + α₂ 2 * f 2 = 0
            have h0' : α₂ 0 = t := by simp [α₂]
            have h1' : α₂ 1 = (-t * f 0 - (1 - t) * f 2) / (f 1 - f 2) := by simp [α₂]
            have h2' : α₂ 2 = ((1 - t) * f 1 + t * f 0) / (f 1 - f 2) := by simp [α₂]
            rw [h0', h1', h2']
            have hne : f 1 - f 2 ≠ 0 := by linarith
            field_simp [hne]; ring
          rw [h0, weightedInfNorm_zero]
          exact weightedInfNorm_nonneg exOneXStar _
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk3
          have hmin := (exists_affineWeight_min_norm (min 2 (k' + 3))
            (rtsmraaResWindow exOneE exOneF exOneB z 2 (k' + 3))).choose_spec.2 α' hα'
          have hv_eq : ∀ v : Fin 1 → ℝ, ‖v‖ = |v 0| := fun v ↦ by
            have h : v = fun _ : Fin 1 ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
            conv_lhs => rw [h, pi_norm_const]
            simp [Real.norm_eq_abs]
          rw [exOne_weightedInfNorm_eq, exOne_weightedInfNorm_eq, ← hv_eq _, ← hv_eq _]
          exact hmin
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      rfl
    · intro _
      rw [hμ_succ k, zero_smul, zero_add, sub_zero, one_smul]
    · intro _
      exact (hμ_succ k).symm
  have hy3_w : y 3 ∉ weightedClosedBall exOneXStar δHat := by
    rw [mem_weightedClosedBall, exOne_weightedInfNorm_eq, hy3_eq, Pi.sub_apply, exOneXStar]
    rw [abs_of_neg (by linarith)]
    linarith
  have hy3_e : y 3 ∉ euclideanClosedBall exOneXStar δHat := by
    rw [mem_euclideanClosedBall, exOne_euclideanNorm_eq, hy3_eq, Pi.sub_apply, exOneXStar]
    rw [abs_of_neg (by linarith)]
    linarith
  exact ⟨z, μ, y, α, rfl, htraj, hy3_w, hy3_e⟩

/-- **Counterexample for Theorem 4.7 ((4.4) quantifier order at `anderson.tex`,
lines 454, 463)**: if the initial error $\|\boldsymbol{\epsilon}_0\| = \frac{3}{4}\delta$ is fixed
before choosing $\hat{\delta} \in (0, \delta]$, then for any $c \in [1/2, 1)$,
$\overline{c} \in (c, 1)$, $\gamma > 0$, $\kappa_\alpha \ge 1$, and $m \in \mathbb{N}$ with
$\tau = \frac{1 + c}{1 - c}$, the (4.4) upper bound $\le \hat{\delta}$ fails for every
$\hat{\delta} \in (0, \delta]$. -/
theorem erratum_thmAdd0_e3_quantifier_order
    {δ c cBar γ κ_α : ℝ} (hδ_pos : 0 < δ) (hc_ge : 1 / 2 ≤ c) (hc_lt1 : c < 1)
    (hc_cBar : c < cBar) (hcBar_lt1 : cBar < 1) (hγ_pos : 0 < γ) (hκα : 1 ≤ κ_α) (m : ℕ)
    {eps0Norm : ℝ} (heps : eps0Norm = 3 * δ / 4) :
    ∀ δHat : ℝ, 0 < δHat → δHat ≤ δ →
      let τ : ℝ := (1 + c) / (1 - c)
      δHat < ((κ_α * τ * (2 * c + γ * δHat) * (1 + c)) / (2 * (1 - c))) *
        cBar ^ (-(m : ℤ)) * eps0Norm := by
  intro δHat hδHat_pos hδHat_le τ
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hcBar_pos : 0 < cBar := by linarith
  have hτ_ge3 : 3 ≤ τ := by
    dsimp only [τ]
    rw [le_div_iff₀ h1mc_pos]
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ cBar ^ (-(m : ℤ)) := by
    have hz : cBar ^ (m : ℕ) ≤ 1 := pow_le_one₀ hcBar_pos.le hcBar_lt1.le
    rw [zpow_neg, zpow_natCast]
    exact (one_le_inv₀ (pow_pos hcBar_pos m)).mpr hz
  have h1pc_ge : (3 / 2 : ℝ) ≤ 1 + c := by linarith
  have h2c_ge : (1 : ℝ) ≤ 2 * c + γ * δHat := by nlinarith
  have hnum_ge : (9 / 2 : ℝ) ≤
      (κ_α * τ * (2 * c + γ * δHat) * (1 + c)) / (2 * (1 - c)) := by
    have h1 : (9 / 2 : ℝ) ≤ κ_α * τ * (2 * c + γ * δHat) * (1 + c) := by
      calc (9 / 2 : ℝ) = 1 * 3 * 1 * (3 / 2) := by norm_num
        _ ≤ κ_α * τ * (2 * c + γ * δHat) * (1 + c) := by
          refine mul_le_mul ?_ h1pc_ge (by norm_num) (by positivity)
          refine mul_le_mul ?_ h2c_ge (by norm_num) (by positivity)
          exact mul_le_mul hκα hτ_ge3 (by norm_num) (by positivity)
    have hden_le1 : 2 * (1 - c) ≤ 1 := by linarith
    have hden_pos : 0 < 2 * (1 - c) := by linarith
    exact h1.trans ((le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right (by positivity) hden_le1))
  calc δHat ≤ δ := hδHat_le
    _ < (9 / 2 : ℝ) * 1 * (3 * δ / 4) := by linarith
    _ ≤ ((κ_α * τ * (2 * c + γ * δHat) * (1 + c)) / (2 * (1 - c))) *
          cBar ^ (-(m : ℤ)) * eps0Norm := by
        rw [heps]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hnum_ge hpow_ge1 zero_le_one (by positivity)

/-- **Concrete strong $\mathcal{M}$-tensor counterexample to (4.4) quantifier order**: on
`exOneA` with `δ = 1/10`, `c = 3/5`, `γ = 1/3`, `cBar = 4/5`, `κ_α = 1`, `m = 1`, the fixed
initial point $\mathbf{z}_0 = (37/40) \in (\mathbb{I} \setminus \{\mathbf{x}^*\}) \cap
\mathbb{U}_{1/10}$ fails (4.4) for every $\hat{\delta} \in (0, 1/10]$. -/
theorem erratum_thmAdd0_e3_concrete_counterexample :
    let z₀ : Fin 1 → ℝ := fun _ ↦ 37 / 40
    z₀ ∈ subsolutionCone exOneA exOneB ∧ z₀ ≠ exOneXStar ∧
    z₀ ∈ weightedClosedBall exOneXStar (1 / 10) ∧
    ∀ δHat : ℝ, 0 < δHat → δHat ≤ 1 / 10 →
      let τ : ℝ := (1 + (3 / 5 : ℝ)) / (1 - (3 / 5 : ℝ))
      δHat < ((1 * τ * (2 * (3 / 5 : ℝ) + (1 / 3 : ℝ) * δHat) * (1 + (3 / 5 : ℝ))) /
        (2 * (1 - (3 / 5 : ℝ)))) * ((4 / 5 : ℝ) ^ (-(1 : ℤ))) *
        weightedInfNorm exOneXStar (z₀ - exOneXStar) := by
  let z₀ : Fin 1 → ℝ := fun _ ↦ 37 / 40
  have hz₀_sub : z₀ ∈ subsolutionCone exOneA exOneB := by
    rw [mem_subsolutionCone]
    refine ⟨fun _ ↦ by norm_num [z₀], fun i ↦ ?_⟩
    have hcontract : contract exOneA z₀ i = (37 / 40 : ℝ) ^ 2 := by
      rw [exOneA, contract_unitTensor_apply (Nat.succ_pos _)]
    rw [hcontract]
    refine ⟨by norm_num, ?_⟩
    change (37 / 40 : ℝ) ^ 2 ≤ 1
    norm_num
  have hz₀_ne : z₀ ≠ exOneXStar := by
    intro h
    have h0 := congrFun h 0
    simp only [z₀, exOneXStar] at h0
    norm_num at h0
  have hnorm_z0 : weightedInfNorm exOneXStar (z₀ - exOneXStar) = 3 * (1 / 10 : ℝ) / 4 := by
    rw [exOne_weightedInfNorm_eq, Pi.sub_apply]
    simp only [z₀, exOneXStar]
    norm_num
  have hz₀_ball : z₀ ∈ weightedClosedBall exOneXStar (1 / 10) := by
    rw [mem_weightedClosedBall, hnorm_z0]
    norm_num
  refine ⟨hz₀_sub, hz₀_ne, hz₀_ball, fun δHat hδHat_pos hδHat_le ↦ ?_⟩
  rw [hnorm_z0]
  exact erratum_thmAdd0_e3_quantifier_order (δ := 1 / 10) (c := 3 / 5) (cBar := 4 / 5)
    (γ := 1 / 3) (κ_α := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl 1 rfl δHat hδHat_pos hδHat_le

end ErrataCounterexamples

end Papers.arxiv_2211_10857
