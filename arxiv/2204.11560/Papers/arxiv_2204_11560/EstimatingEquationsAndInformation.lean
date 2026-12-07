module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2204_11560.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# MDPDE Estimating Equations, Information Matrices, Cramér–Rao Bound, and Smoothness

First-order estimating equations, matrix-analytic structure, Cramér–Rao BAN optimality, and
smoothness for the minimum density power divergence estimators (MDPDEs) of the multiple step-stress
accelerated life test (SSALT) cumulative exposure exponential model (`arXiv:2204.11560v1`,
Sections 2–4; see `README.md#formalization-notes`).

## Main declarations

- `zVec_eq_stageRate_mul`, `zVec_eq_cumExpPdf_mul`, `hasStrictFDerivAt_cumExpCdf_inspect`,
  `hasStrictFDerivAt_cellProb`, `hasStrictFDerivAt_cellProb_vec`, `hasFDerivAt_dpdLoss_cellProb`,
  `mdpde_estimating_equations`, `mdpde_estimating_equations_of_isMinOn`, `mle_estimating_equations`.
- `jacobianW_mulVec_eq_zero_iff`, `jacobianW_mulVec_eq_zero_of_k_eq_one`, `logScoreVec`,
  `infoJ_eq_sum_score`, `infoK_eq_sum_score`, `infoK_eq_conj_multinomialCov`, `infoJ_posDef`,
  `infoK_posDef`, `fisherInfo_posDef`, `not_infoJ_posDef_of_k_eq_one`,
  `not_infoK_posDef_of_k_eq_one`, `not_fisherInfo_posDef_of_k_eq_one`, `asympCov_posDef`,
  `asympCov_sub_inv_fisherInfo_posSemidef`, `det_inv_fisherInfo_le_det_asympCov`.
- `continuous_cellProb`, `continuous_jacobianW`, `continuousAt_infoJ`, `continuousAt_infoK`,
  `continuousAt_asympCov`, `continuousAt_quadVar`, `hasStrictFDerivAt_dpdEstimatingVec_self`,
  `hasFDerivAt_dpdEstimatingVec_self`, `hasStrictFDerivAt_dpdEstimatingVec_contaminated`.

## Source correspondence

Formalizes `arXiv:2204.11560v1` (`ssalt_exponential_paper.tex`):
- Section 3 (`sec:MDPDE`, Result 2 `thm:esitmatingequations`, eqs. `eq:zj`, `aast`, MLE
  estimating equations, information matrices `eq:JK`, and Fisher information);
- Smoothness and rank prerequisites for Sections 3–6 (`thm:asymptoticestimator`, `thm:IF`,
  `remark:4`, `sec:interval`, `sec:robusttest`).

## Formalization Notes

In `thm:esitmatingequations` (`ssalt_exponential_paper.tex`, L234–L236), the boundary notation
prints $\boldsymbol{z}_{-1} = \boldsymbol{z}_{L+1} = \boldsymbol{0}$ instead of
$\boldsymbol{z}_0 = \boldsymbol{z}_{L+1} = \boldsymbol{0}$ for 1-based cell differences, and
`aast` indexes $i = 2, \dots, k$ with empty sum $a_0^\ast = 0$; matrix invertibility requires
$k \ge 2$ (`infoJ_posDef`, `infoK_posDef`, `fisherInfo_posDef`). See
`README.md#formalization-notes`.
-/

open scoped Matrix RealInnerProductSpace Topology
open Filter Real Set

namespace Papers.arxiv_2204_11560

private lemma sum_cellGrad_apply {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) : ∑ j : Fin (L + 1), cellGrad plan θ j r = 0 := by
  simpa only [PiLp.zero_apply, Finset.sum_apply, WithLp.ofLp_sum] using
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x r) (sum_cellGrad plan θ)

private lemma isHermitian_transpose {n : Type*} {M : Matrix n n ℝ} (h : M.IsHermitian) :
    Mᵀ = M := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq

private lemma exists_stage_of_nonneg {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {t : ℝ} (ht : 0 ≤ t) : ∃ i : Fin k, plan.stressChange i.castSucc ≤ t ∧
      (i.val + 1 = k ∨ t < plan.stressChange i.succ) := by
  classical
  let s := Finset.univ.filter (fun i : Fin k ↦ plan.stressChange i.castSucc ≤ t)
  have hs : s.Nonempty := ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa [show (⟨0, hk⟩ : Fin k).castSucc = 0 by rfl, plan.stressChange_zero]⟩⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2, ?_⟩
  by_cases hlast : (s.max' hs).val + 1 = k
  · exact Or.inl hlast
  · refine Or.inr (lt_of_not_ge fun hle ↦ ?_)
    let i' : Fin k := ⟨(s.max' hs).val + 1,
      Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (s.max' hs).isLt) hlast⟩
    exact Nat.not_succ_le_self _ (Finset.le_max' s i'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [show i'.castSucc = (s.max' hs).succ from
        Fin.ext rfl]⟩))

private lemma sum_stageExposure_mul {k L : ℕ} (plan : StepStressPlan k L) {i : Fin k} {t : ℝ}
    (hlo : plan.stressChange i.castSucc ≤ t)
    (hhi : i.val + 1 = k ∨ t ≤ plan.stressChange i.succ) (f : Fin k → ℝ) :
    ∑ r : Fin k, stageExposure plan r t * f r =
      (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
        (plan.stressChange l.succ - plan.stressChange l.castSucc) * f l) +
        (t - plan.stressChange i.castSucc) * f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin k ↦ l < i)]
  congr 1
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli := (Finset.mem_filter.mp hl).2
    rw [stageExposure_eq_duration_of_ge plan
      (ne_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hli) i.isLt))
      (le_trans (plan.stressChange_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hli)) hlo)]
  · rw [Finset.sum_eq_single i]
    · rw [stageExposure_eq_sub_of_mem plan hlo hhi]
    · intro l hl hli
      have hgt := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hl).2) (Ne.symm hli)
      rw [stageExposure_eq_zero_of_le plan (le_trans
        (hhi.resolve_left (ne_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hgt) l.isLt)))
        (plan.stressChange_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt))), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mpr le_rfl⟩) h

private lemma innerSL_eq_proj_combo (v : EuclideanSpace ℝ (Fin 2)) :
    innerSL ℝ v = v 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      v 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  ext w; simp only [innerSL_apply_apply, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring

private lemma hasStrictFDerivAt_stageRate {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    HasStrictFDerivAt (fun θ' ↦ stageRate plan θ' i)
      (Real.exp (θ 1 * plan.stress i) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (stageRate plan θ i * plan.stress i) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ := by
  rw [show (fun θ' ↦ stageRate plan θ' i) = fun θ' ↦ θ' 0 * Real.exp (θ' 1 * plan.stress i) from
    funext fun θ' ↦ stageRate_def plan θ' i]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasStrictFDerivAt (x := θ)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasStrictFDerivAt (x := θ)
  refine (h0.mul ((Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt θ
    (h1.mul_const (plan.stress i)))).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, stageRate_def,
    Function.comp_apply]; ring

private lemma exists_hasStrictFDerivAt_cellGrad {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin (L + 1)) (r : Fin 2) :
    ∃ L_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun θ' ↦ cellGrad plan θ' j r) L_g θ := by
  have hz : ∀ m : Fin (L + 1), ∃ L_z : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun θ' ↦ zVec plan θ' m r) L_z θ := fun m ↦ by
    have hH := (show (fun θ' ↦ cumHazard plan θ' (plan.inspect m)) =
        fun θ' ↦ ∑ i : Fin k, stageExposure plan i (plan.inspect m) * stageRate plan θ' i from
      funext fun θ' ↦ cumHazard_def plan θ' (plan.inspect m)) ▸ HasStrictFDerivAt.fun_sum fun i _ ↦
      (hasStrictFDerivAt_stageRate plan θ i).const_mul (stageExposure plan i (plan.inspect m))
    have hLH := (Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt θ hH.neg
    fin_cases r
    · simp only [Fin.zero_eta, zVec_apply_zero]
      exact ⟨_, hLH.mul (HasStrictFDerivAt.fun_sum fun i _ ↦
        (((Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt θ
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasStrictFDerivAt (x := θ)).mul_const
            (plan.stress i))).const_mul (stageExposure plan i (plan.inspect m))))⟩
    · simp only [Fin.mk_one, zVec_apply_one]
      exact ⟨_, hLH.mul (HasStrictFDerivAt.fun_sum fun i _ ↦
        ((hasStrictFDerivAt_stageRate plan θ i).const_mul
          (stageExposure plan i (plan.inspect m))).mul_const (plan.stress i))⟩
  refine Fin.lastCases ?_ (fun m ↦ ?_) j
  · exact (show (fun θ' ↦ cellGrad plan θ' (Fin.last L) r) =
      fun θ' ↦ -(zVec plan θ' (Fin.last L) r) from funext fun θ' ↦ by
        rw [cellGrad_last, PiLp.neg_apply]) ▸ ⟨_, (hz (Fin.last L)).choose_spec.neg⟩
  · exact (show (fun θ' ↦ cellGrad plan θ' m.castSucc r) =
      fun θ' ↦ zVec plan θ' m.succ r - zVec plan θ' m.castSucc r from funext fun θ' ↦ by
        rw [cellGrad_castSucc, PiLp.sub_apply]) ▸
      ⟨_, (hz m.succ).choose_spec.sub (hz m.castSucc).choose_spec⟩

public section

/-! ### Section 1: Stagewise Gradients and MDPDE/MLE Estimating Equations -/

/-- Stagewise representation of `zVec plan θ j` on any stress stage $i$ containing $t_j$. -/
theorem zVec_eq_stageRate_mul {k L : ℕ} (plan : StepStressPlan k L)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (j : Fin (L + 1)) {i : Fin k}
    (hlo : plan.stressChange i.castSucc ≤ plan.inspect j)
    (hhi : i.val + 1 = k ∨ plan.inspect j ≤ plan.stressChange i.succ) :
    zVec plan θ j 0 = (stageRate plan θ i * Real.exp (-cumHazard plan θ (plan.inspect j))) *
        ((plan.inspect j + shift plan θ i - plan.stressChange i.castSucc) / θ 0) ∧
      zVec plan θ j 1 = (stageRate plan θ i * Real.exp (-cumHazard plan θ (plan.inspect j))) *
        ((plan.inspect j + shift plan θ i - plan.stressChange i.castSucc) * plan.stress i +
          shiftDeriv plan θ i) := by
  set t := plan.inspect j
  have hH := cumHazard_eq_stageRate_mul_shifted plan hθ hlo hhi
  refine ⟨?_, ?_⟩
  · rw [zVec_apply_zero]
    have hsum : (∑ r : Fin k, stageExposure plan r t * Real.exp (θ 1 * plan.stress r)) * θ 0 =
        cumHazard plan θ t := by
      rw [Finset.sum_mul, cumHazard_def]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [stageRate_def]; ring
    rw [eq_div_of_mul_eq hθ.ne' hsum, hH]; ring
  · rw [zVec_apply_one]
    have hsum_eq : ∑ r : Fin k, stageExposure plan r t * stageRate plan θ r * plan.stress r =
        stageRate plan θ i * ((t + shift plan θ i - plan.stressChange i.castSucc) * plan.stress i +
          shiftDeriv plan θ i) := by
      rw [show ∑ r : Fin k, stageExposure plan r t * stageRate plan θ r * plan.stress r =
          ∑ r : Fin k, stageExposure plan r t * (stageRate plan θ r * plan.stress r) from
        Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
        sum_stageExposure_mul plan hlo hhi (fun r ↦ stageRate plan θ r * plan.stress r), shift_def,
        shiftDeriv_def]
      field_simp [(stageRate_pos plan hθ i).ne']
      rw [mul_sub, mul_add, Finset.mul_sum]
      have hterm : (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
          plan.stress i * (plan.stressChange l.succ - plan.stressChange l.castSucc) *
            stageRate plan θ l) + (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
          stageRate plan θ l * (plan.stressChange l.succ - plan.stressChange l.castSucc) *
            (-plan.stress i + plan.stress l)) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
            (plan.stressChange l.succ - plan.stressChange l.castSucc) * stageRate plan θ l *
              plan.stress l := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [← mul_assoc]; rw [eq_sub_of_add_eq hterm]; ring
    rw [hsum_eq]; ring

/-- Density representation of `zVec plan θ j.succ` at positive inspection time $t_{j+1}$ in terms
of `cumExpPdf`, `shift`, and `shiftDeriv` at active stage $i = \mathrm{stageIndex}(t_{j+1})$. -/
theorem zVec_eq_cumExpPdf_mul {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (j : Fin L) :
    let i := plan.stageIndex hk (plan.inspect j.succ)
    zVec plan θ j.succ 0 = cumExpPdf plan hk θ (plan.inspect j.succ) *
        ((plan.inspect j.succ + shift plan θ i - plan.stressChange i.castSucc) / θ 0) ∧
      zVec plan θ j.succ 1 = cumExpPdf plan hk θ (plan.inspect j.succ) *
        ((plan.inspect j.succ + shift plan θ i - plan.stressChange i.castSucc) * plan.stress i +
          shiftDeriv plan θ i) := by
  dsimp only
  have ht : 0 < plan.inspect j.succ := plan.inspect_succ_pos j
  obtain ⟨i, hlo, hhi⟩ := exists_stage_of_nonneg plan hk ht.le
  have hidx : plan.stageIndex hk (plan.inspect j.succ) = i := hhi.elim
    (fun hlast ↦ plan.stageIndex_eq_last_of_ge hk hlast hlo)
    (fun hlt ↦ plan.stageIndex_eq_of_Ico hk hlo hlt)
  have hpdf : cumExpPdf plan hk θ (plan.inspect j.succ) =
      stageRate plan θ i * Real.exp (-cumHazard plan θ (plan.inspect j.succ)) := by
    rw [cumExpPdf_def, ite_eq_right (not_le.mpr ht), hidx]
  rw [hidx, hpdf]; exact zVec_eq_stageRate_mul plan hθ j.succ hlo (hhi.imp id le_of_lt)

/-- Strict Fréchet derivative of $\boldsymbol{\theta}' \mapsto G_T(t_j; \boldsymbol{\theta}')$. -/
theorem hasStrictFDerivAt_cumExpCdf_inspect {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin (L + 1)) :
    HasStrictFDerivAt (fun θ' ↦ cumExpCdf plan θ' (plan.inspect j))
      (innerSL ℝ (zVec plan θ j)) θ := by
  have hH := (show (fun θ' ↦ cumHazard plan θ' (plan.inspect j)) =
      fun θ' ↦ ∑ i : Fin k, stageExposure plan i (plan.inspect j) * stageRate plan θ' i from
    funext fun θ' ↦ cumHazard_def plan θ' (plan.inspect j)) ▸ HasStrictFDerivAt.fun_sum fun i _ ↦
    (hasStrictFDerivAt_stageRate plan θ i).const_mul (stageExposure plan i (plan.inspect j))
  have h1 : HasStrictDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x))
      (Real.exp (-cumHazard plan θ (plan.inspect j))) (cumHazard plan θ (plan.inspect j)) := by
    simpa [mul_neg_one, neg_neg] using
      ((Real.hasStrictDerivAt_exp _).comp _ (hasStrictDerivAt_id _).neg).const_sub 1
  rw [show (fun θ' ↦ cumExpCdf plan θ' (plan.inspect j)) =
      fun θ' ↦ 1 - Real.exp (-cumHazard plan θ' (plan.inspect j)) from
    funext fun θ' ↦ cumExpCdf_def plan θ' (plan.inspect j)]
  refine (h1.comp_hasStrictFDerivAt θ hH).congr_fderiv ?_
  rw [innerSL_eq_proj_combo]; ext v
  simp only [smul_apply, sum_apply, add_apply, PiLp.proj_apply, smul_eq_mul, zVec_apply_zero,
    zVec_apply_one, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fréchet derivative of $\boldsymbol{\theta}' \mapsto G_T(t_j; \boldsymbol{\theta}')$. -/
theorem hasFDerivAt_cumExpCdf_inspect {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin (L + 1)) :
    HasFDerivAt (fun θ' ↦ cumExpCdf plan θ' (plan.inspect j)) (innerSL ℝ (zVec plan θ j)) θ :=
  (hasStrictFDerivAt_cumExpCdf_inspect plan θ j).hasFDerivAt

/-- Strict Fréchet derivative of $\boldsymbol{\theta}' \mapsto \pi_j(\boldsymbol{\theta}')$. -/
theorem hasStrictFDerivAt_cellProb {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin (L + 1)) :
    HasStrictFDerivAt (fun θ' ↦ cellProb plan θ' j) (innerSL ℝ (cellGrad plan θ j)) θ := by
  refine Fin.lastCases ?_ (fun m ↦ ?_) j
  · rw [show (fun θ' ↦ cellProb plan θ' (Fin.last L)) =
        fun θ' ↦ 1 - cumExpCdf plan θ' (plan.inspect (Fin.last L)) from
      funext fun θ' ↦ cellProb_last plan θ', cellGrad_last, map_neg]
    exact (hasStrictFDerivAt_cumExpCdf_inspect plan θ (Fin.last L)).const_sub 1
  · rw [show (fun θ' ↦ cellProb plan θ' m.castSucc) = fun θ' ↦
        cumExpCdf plan θ' (plan.inspect m.succ) - cumExpCdf plan θ' (plan.inspect m.castSucc) from
      funext fun θ' ↦ cellProb_castSucc plan θ' m, cellGrad_castSucc, map_sub]
    exact (hasStrictFDerivAt_cumExpCdf_inspect plan θ m.succ).sub
      (hasStrictFDerivAt_cumExpCdf_inspect plan θ m.castSucc)

/-- Fréchet derivative of $\boldsymbol{\theta}' \mapsto \pi_j(\boldsymbol{\theta}')$. -/
theorem hasFDerivAt_cellProb {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin (L + 1)) :
    HasFDerivAt (fun θ' ↦ cellProb plan θ' j) (innerSL ℝ (cellGrad plan θ j)) θ :=
  (hasStrictFDerivAt_cellProb plan θ j).hasFDerivAt

/-- Strict Fréchet derivative of $\boldsymbol{\theta}' \mapsto
\boldsymbol{\pi}(\boldsymbol{\theta}') \in \mathbb{R}^{L+1}$ is `jacobianW plan θ`. -/
theorem hasStrictFDerivAt_cellProb_vec {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt (fun θ' ↦ WithLp.toLp 2 (cellProb plan θ'))
      (Matrix.toEuclideanLin (jacobianW plan θ)).toContinuousLinearMap θ := by
  let e : (Fin (L + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (L + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (L + 1) ↦ ℝ)).symm
  refine (e.toContinuousLinearMap.hasStrictFDerivAt.comp θ
    (hasStrictFDerivAt_pi.mpr fun j ↦ hasStrictFDerivAt_cellProb plan θ j)).congr_fderiv ?_
  ext v j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, innerSL_apply_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    jacobianW_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, e,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Fréchet derivative of $\boldsymbol{\theta}' \mapsto \boldsymbol{\pi}(\boldsymbol{\theta}')$ is
the linear map of `jacobianW plan θ`. -/
theorem hasFDerivAt_cellProb_vec {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun θ' ↦ WithLp.toLp 2 (cellProb plan θ'))
      (Matrix.toEuclideanLin (jacobianW plan θ)).toContinuousLinearMap θ :=
  (hasStrictFDerivAt_cellProb_vec plan θ).hasFDerivAt

/-- Uniform Fréchet derivative of $\boldsymbol{\theta}' \mapsto d_\beta(p,
\boldsymbol{\pi}(\boldsymbol{\theta}'))$ at any interior $\boldsymbol{\theta}$ ($\theta_0 > 0$). -/
theorem hasFDerivAt_dpdLoss_cellProb {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (β : ℝ) (p : Fin (L + 1) → ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    HasFDerivAt (fun θ' ↦ dpdLoss β p (cellProb plan θ'))
      (innerSL ℝ (-(β + 1) • dpdEstimatingVec plan β p θ)) θ := by
  by_cases hβ : β = 0
  · subst hβ
    rw [show (fun θ' ↦ dpdLoss 0 p (cellProb plan θ')) =
        fun θ' ↦ ∑ j : Fin (L + 1), p j * Real.log (p j / cellProb plan θ' j) from
      funext fun θ' ↦ by rw [dpdLoss_zero, InformationTheory.discreteKLDiv_eq_sum]]
    have hterm : ∀ j : Fin (L + 1), HasFDerivAt (fun θ' ↦ p j * Real.log (p j / cellProb plan θ' j))
        (innerSL ℝ ((-(p j * (cellProb plan θ j)⁻¹)) • cellGrad plan θ j)) θ := fun j ↦ by
      by_cases hpj : p j = 0
      · simp only [hpj, zero_mul, neg_zero, zero_smul, map_zero]; exact hasFDerivAt_const 0 θ
      · have hpos := cellProb_pos plan hk hθ j
        have heq : (fun θ' ↦ p j * Real.log (p j / cellProb plan θ' j)) =ᶠ[𝓝 θ]
            fun θ' ↦ p j * Real.log (p j) - p j * Real.log (cellProb plan θ' j) := by
          filter_upwards [(hasFDerivAt_cellProb plan θ j).continuousAt.eventually
            (isOpen_Ioi.mem_nhds hpos)] with θ' (hpos' : 0 < _)
          rw [Real.log_div hpj hpos'.ne']; ring
        refine ((((hasFDerivAt_cellProb plan θ j).log hpos.ne').const_mul
          (p j)).const_sub _).congr_of_eventuallyEq heq |>.congr_fderiv ?_
        ext v; simp only [neg_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left,
          smul_eq_mul]; ring
    refine (HasFDerivAt.fun_sum fun j _ ↦ hterm j).congr_fderiv ?_
    have hvec : ∑ j : Fin (L + 1), (-(p j * (cellProb plan θ j)⁻¹)) • cellGrad plan θ j =
        -(0 + 1 : ℝ) • dpdEstimatingVec plan 0 p θ := by
      ext r; simp only [Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul,
        dpdEstimatingVec_apply, zero_add, zero_sub, Real.rpow_neg_one]
      calc ∑ j : Fin (L + 1), -(p j * (cellProb plan θ j)⁻¹) * cellGrad plan θ j r
          = ∑ j : Fin (L + 1), (-(p j * (cellProb plan θ j)⁻¹) * cellGrad plan θ j r +
              cellGrad plan θ j r) := by rw [Finset.sum_add_distrib, sum_cellGrad_apply, add_zero]
        _ = -1 * ∑ j : Fin (L + 1),
              cellGrad plan θ j r * (cellProb plan θ j)⁻¹ * (p j - cellProb plan θ j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by field_simp [(cellProb_pos plan hk hθ j).ne']; ring
    rw [← hvec, map_sum]
  · rw [show (fun θ' ↦ dpdLoss β p (cellProb plan θ')) = fun θ' ↦ ∑ j : Fin (L + 1),
        (cellProb plan θ' j ^ (1 + β) - (1 + 1 / β) * p j * cellProb plan θ' j ^ β +
          (1 / β) * p j ^ (1 + β)) from funext fun θ' ↦ dpdLoss_of_ne_zero hβ p (cellProb plan θ')]
    have hterm : ∀ j : Fin (L + 1),
        HasFDerivAt (fun θ' ↦ cellProb plan θ' j ^ (1 + β) -
            (1 + 1 / β) * p j * cellProb plan θ' j ^ β + (1 / β) * p j ^ (1 + β))
          ((-(β + 1) * (cellProb plan θ j ^ (β - 1) * (p j - cellProb plan θ j))) •
            innerSL ℝ (cellGrad plan θ j)) θ := fun j ↦ by
      have hpos := cellProb_pos plan hk hθ j
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (1 + β)) ((1 + β) * cellProb plan θ j ^ β)
          (cellProb plan θ j) := by
        simpa [add_sub_cancel_left] using Real.hasDerivAt_rpow_const (p := 1 + β) (Or.inl hpos.ne')
      have h2 := Real.hasDerivAt_rpow_const (p := β) (Or.inl hpos.ne') (x := cellProb plan θ j)
      have hscalar : HasDerivAt (fun u : ℝ ↦ u ^ (1 + β) -
            (1 + 1 / β) * p j * u ^ β + (1 / β) * p j ^ (1 + β))
          (-(β + 1) * (cellProb plan θ j ^ (β - 1) * (p j - cellProb plan θ j)))
          (cellProb plan θ j) := by
        convert (h1.sub (h2.const_mul ((1 + 1 / β) * p j))).add_const ((1 / β) * p j ^ (1 + β))
          using 1
        rw [show cellProb plan θ j ^ β = cellProb plan θ j ^ (β - 1) * cellProb plan θ j by
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]]; field_simp [hβ]; ring
      exact hscalar.comp_hasFDerivAt θ (hasFDerivAt_cellProb plan θ j)
    refine (HasFDerivAt.fun_sum fun j _ ↦ hterm j).congr_fderiv ?_
    ext v; simp only [sum_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, dpdEstimatingVec_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **MDPDE estimating equations**: every interior local minimizer of the DPD loss ($\beta \ge 0$)
satisfies $\boldsymbol{W}^T \boldsymbol{D}_{\boldsymbol{\pi}(\boldsymbol{\theta})}^{\beta - 1}
(\widehat{\boldsymbol{p}} - \boldsymbol{\pi}(\boldsymbol{\theta})) = \boldsymbol{0}$. -/
theorem mdpde_estimating_equations {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {β : ℝ} (hβ : 0 ≤ β) (p : Fin (L + 1) → ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0)
    (hmin : IsLocalMin (fun θ' ↦ dpdLoss β p (cellProb plan θ')) θ) :
    dpdEstimatingVec plan β p θ = 0 := by
  have hzero := hmin.hasFDerivAt_eq_zero (hasFDerivAt_dpdLoss_cellProb plan hk β p hθ)
  have hv0 : (-(β + 1)) • dpdEstimatingVec plan β p θ = 0 := by
    simpa only [innerSL_apply_apply, zero_apply, inner_self_eq_zero] using
      DFunLike.congr_fun hzero ((-(β + 1)) • dpdEstimatingVec plan β p θ)
  exact (smul_eq_zero.mp hv0).resolve_left (by linarith)

/-- Global-on-$\Theta$ form of `mdpde_estimating_equations` on $\{\theta' \mid \theta'_0 > 0\}$. -/
theorem mdpde_estimating_equations_of_isMinOn {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {β : ℝ} (hβ : 0 ≤ β) (p : Fin (L + 1) → ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0)
    (hmin : IsMinOn (fun θ' ↦ dpdLoss β p (cellProb plan θ')) {θ' | 0 < θ' 0} θ) :
    dpdEstimatingVec plan β p θ = 0 :=
  mdpde_estimating_equations plan hk hβ p hθ (hmin.isLocalMin
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
      hθ))

/-- **MLE estimating equations**: specialization of `mdpde_estimating_equations` to $\beta = 0$. -/
theorem mle_estimating_equations {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (p : Fin (L + 1) → ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0)
    (hmin : IsLocalMin (fun θ' ↦ InformationTheory.discreteKLDiv p (cellProb plan θ')) θ) :
    dpdEstimatingVec plan 0 p θ = 0 :=
  mdpde_estimating_equations plan hk le_rfl p hθ (by simpa only [dpdLoss_zero] using hmin)

/-! ### Section 2: Rank, Score Identities, Positive Definiteness, and Cramér–Rao Optimality -/

/-- **Full column rank of $\boldsymbol{W}(\boldsymbol{\theta})$** for $k \ge 2$, $\theta_0 > 0$. -/
theorem jacobianW_mulVec_eq_zero_iff {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (v : Fin 2 → ℝ) :
    (jacobianW plan θ).mulVec v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hcell : ∀ j : Fin (L + 1), cellGrad plan θ j 0 * v 0 + cellGrad plan θ j 1 * v 1 = 0 :=
    fun j ↦ by simpa only [Matrix.mulVec, dotProduct, jacobianW_apply, Fin.sum_univ_two,
      Pi.zero_apply] using congrFun hv j
  have hz : ∀ j : Fin (L + 1), zVec plan θ j 0 * v 0 + zVec plan θ j 1 * v 1 = 0 := by
    suffices ∀ m (hm : m ≤ L), zVec plan θ ⟨m, Nat.lt_succ_of_le hm⟩ 0 * v 0 +
        zVec plan θ ⟨m, Nat.lt_succ_of_le hm⟩ 1 * v 1 = 0 from
      fun j ↦ this j.val (Nat.le_of_lt_succ j.isLt)
    intro m; induction m with
    | zero => intro _; change zVec plan θ 0 0 * v 0 + zVec plan θ 0 1 * v 1 = 0; simp [zVec_zero]
    | succ m ih =>
      intro hm; let j : Fin L := ⟨m, hm⟩
      have hstep := hcell j.castSucc; rw [cellGrad_castSucc] at hstep
      have hprev : zVec plan θ j.castSucc 0 * v 0 + zVec plan θ j.castSucc 1 * v 1 = 0 :=
        ih (Nat.le_of_lt hm)
      change zVec plan θ j.succ 0 * v 0 + zVec plan θ j.succ 1 * v 1 = 0
      simp only [PiLp.sub_apply] at hstep; linarith
  let c : Fin k → ℝ := fun r ↦ Real.exp (θ 1 * plan.stress r) * (v 0 + θ 0 * plan.stress r * v 1)
  have hsum_zero : ∀ j : Fin (L + 1),
      ∑ r : Fin k, stageExposure plan r (plan.inspect j) * c r = 0 := fun j ↦ by
    have hadd : Real.exp (-cumHazard plan θ (plan.inspect j)) *
        ∑ r : Fin k, stageExposure plan r (plan.inspect j) * c r =
        zVec plan θ j 0 * v 0 + zVec plan θ j 1 * v 1 := by
      simp only [zVec_apply_zero, zVec_apply_one, stageRate_def, c, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact (mul_eq_zero.mp (hadd.trans (hz j))).resolve_left (Real.exp_pos _).ne'
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  obtain ⟨j₀, hj₀⟩ := plan.stressChange_mem_inspect i₀
  obtain ⟨j₁, hj₁⟩ := plan.stressChange_mem_inspect i₁
  have hc0 : c i₀ = 0 := by
    have h0 := hsum_zero j₀.succ
    rw [hj₀, sum_stageExposure_mul plan (i := i₀) (by
          rw [show i₀.castSucc = 0 by rfl, plan.stressChange_zero]
          exact (plan.stressChange_succ_pos i₀).le) (Or.inr le_rfl),
      show Finset.univ.filter (fun l : Fin k ↦ l < i₀) = ∅ by ext l; simp [i₀, Fin.lt_def],
      Finset.sum_empty, zero_add, show i₀.castSucc = 0 by rfl, plan.stressChange_zero, sub_zero]
      at h0
    exact (mul_eq_zero.mp h0).resolve_left (plan.stressChange_succ_pos i₀).ne'
  have hc1 : c i₁ = 0 := by
    have h1 := hsum_zero j₁.succ
    rw [hj₁, sum_stageExposure_mul plan (i := i₁)
      (plan.stressChange_strictMono Fin.castSucc_lt_succ).le (Or.inr le_rfl),
      show Finset.univ.filter (fun l : Fin k ↦ l < i₁) = {i₀} by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.lt_def, Fin.ext_iff, i₀, i₁]; omega,
      Finset.sum_singleton, hc0, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left (plan.stageDuration_pos i₁).ne'
  have heq0 := (mul_eq_zero.mp hc0).resolve_left (Real.exp_pos _).ne'
  have heq1 := (mul_eq_zero.mp hc1).resolve_left (Real.exp_pos _).ne'
  have hx : plan.stress i₁ - plan.stress i₀ ≠ 0 :=
    sub_ne_zero.mpr (plan.stress_strictMono (Fin.lt_def.mpr (by simp [i₀, i₁]))).ne'
  have hv1 : v 1 = 0 := (mul_eq_zero.mp
    (by linarith : θ 0 * (plan.stress i₁ - plan.stress i₀) * v 1 = 0)).resolve_left
      (mul_ne_zero hθ.ne' hx)
  have hv0 : v 0 = 0 := by rw [hv1, mul_zero, add_zero] at heq0; exact heq0
  funext r; fin_cases r <;> assumption

/-- **Rank deficiency of $\boldsymbol{W}(\boldsymbol{\theta})$ for $k = 1$**: on every
single-stage plan, `(jacobianW plan θ).mulVec` has a nontrivial kernel vector. -/
theorem jacobianW_mulVec_eq_zero_of_k_eq_one {L : ℕ} (plan : StepStressPlan 1 L)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    let v : Fin 2 → ℝ := ![-(θ 0 * plan.stress 0), 1]
    v ≠ 0 ∧ (jacobianW plan θ).mulVec v = 0 := by
  dsimp only
  refine ⟨fun h ↦ by simpa using congrFun h 1, funext fun j ↦ ?_⟩
  have hz : ∀ m : Fin (L + 1),
      zVec plan θ m 1 = (θ 0 * plan.stress 0) * zVec plan θ m 0 := fun m ↦ by
    simp [zVec_apply_zero, zVec_apply_one, stageRate_def]; ring
  have hcg : cellGrad plan θ j 1 = (θ 0 * plan.stress 0) * cellGrad plan θ j 0 := by
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · simp [hz]
    · simp [hz]; ring
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcg]; ring

/-- Score vector $\boldsymbol{u}_j(\boldsymbol{\theta}) = \pi_j(\boldsymbol{\theta})^{-1}
\boldsymbol{w}_j(\boldsymbol{\theta})$ for cell $j$. -/
@[expose] noncomputable def logScoreVec {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin (L + 1)) : EuclideanSpace ℝ (Fin 2) :=
  (cellProb plan θ j)⁻¹ • cellGrad plan θ j

/-- Definitional unfolding of `logScoreVec`. -/
lemma logScoreVec_def {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (j : Fin (L + 1)) : logScoreVec plan θ j = (cellProb plan θ j)⁻¹ • cellGrad plan θ j := rfl

/-- Coordinatewise evaluation of `logScoreVec`. -/
@[simp]
lemma logScoreVec_apply {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (j : Fin (L + 1)) (r : Fin 2) :
    logScoreVec plan θ j r = (cellProb plan θ j)⁻¹ * cellGrad plan θ j r := rfl

/-- Fréchet derivative of $\boldsymbol{\theta}' \mapsto \log \pi_j(\boldsymbol{\theta}')$. -/
theorem hasFDerivAt_log_cellProb {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (j : Fin (L + 1)) :
    HasFDerivAt (fun θ' ↦ Real.log (cellProb plan θ' j))
      (innerSL ℝ (logScoreVec plan θ j)) θ := by
  refine ((hasFDerivAt_cellProb plan θ j).log (cellProb_pos plan hk hθ j).ne').congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, logScoreVec_def, real_inner_smul_left,
    smul_eq_mul]

/-- Score-vector outer-product representation of $\boldsymbol{J}_\beta(\boldsymbol{\theta})$. -/
theorem infoJ_eq_sum_score {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    infoJ plan β θ = ∑ j : Fin (L + 1), cellProb plan θ j ^ (β + 1) •
      Matrix.vecMulVec (logScoreVec plan θ j).ofLp (logScoreVec plan θ j).ofLp := by
  ext r s
  simp only [infoJ_def, Matrix.mul_apply, Matrix.transpose_apply, jacobianW_apply, diagProbPow_def,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, logScoreVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos := cellProb_pos plan hk hθ j
  rw [← show cellProb plan θ j ^ (β + 1) * (cellProb plan θ j)⁻¹ * (cellProb plan θ j)⁻¹ =
      cellProb plan θ j ^ (β - 1) by
    rw [Real.rpow_add hpos, Real.rpow_sub hpos, Real.rpow_one]; field_simp [hpos.ne']]; ring

/-- Score-vector representation of $\boldsymbol{K}_\beta(\boldsymbol{\theta})$. -/
theorem infoK_eq_sum_score {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    infoK plan β θ =
      (∑ j : Fin (L + 1), cellProb plan θ j ^ (2 * β + 1) •
        Matrix.vecMulVec (logScoreVec plan θ j).ofLp (logScoreVec plan θ j).ofLp) -
      Matrix.vecMulVec
        (∑ j : Fin (L + 1), cellProb plan θ j ^ (β + 1) • (logScoreVec plan θ j).ofLp)
        (∑ j : Fin (L + 1), cellProb plan θ j ^ (β + 1) • (logScoreVec plan θ j).ofLp) := by
  ext r s
  have hpow1 : ∀ j, cellProb plan θ j ^ (2 * β + 1) * (cellProb plan θ j)⁻¹ *
      (cellProb plan θ j)⁻¹ = cellProb plan θ j ^ (2 * β - 1) := fun j ↦ by
    have hpos := cellProb_pos plan hk hθ j
    rw [Real.rpow_add hpos, Real.rpow_sub hpos, Real.rpow_one]; field_simp [hpos.ne']
  have hpow2 : ∀ j, cellProb plan θ j ^ (β + 1) * (cellProb plan θ j)⁻¹ =
      cellProb plan θ j ^ β := fun j ↦ by
    have hpos := cellProb_pos plan hk hθ j
    rw [Real.rpow_add_one hpos.ne']; field_simp [hpos.ne']
  simp only [infoK_def, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, jacobianW_apply, diagProbPow_def, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
    logScoreVec_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [← hpow1 j]; ring
  · simp_rw [← mul_assoc, hpow2, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Congruence identity $\boldsymbol{K}_\beta(\boldsymbol{\theta}) =
\boldsymbol{A} \boldsymbol{\Sigma}_{\mathrm{mult}} \boldsymbol{A}^T$. -/
theorem infoK_eq_conj_multinomialCov {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (β : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    let A := (jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ
    let covMult := Matrix.diagonal (cellProb plan θ) -
      Matrix.vecMulVec (cellProb plan θ) (cellProb plan θ)
    infoK plan β θ = A * covMult * Aᵀ := by
  dsimp only
  rw [infoK_def, Matrix.transpose_mul, diagProbPow_def, diagProbPow_def, Matrix.diagonal_transpose,
    Matrix.transpose_transpose]
  have hpow : ∀ u, cellProb plan θ u ^ (β - 1) * cellProb plan θ u = cellProb plan θ u ^ β :=
    fun u ↦ by rw [← Real.rpow_add_one (cellProb_pos plan hk hθ u).ne', sub_add_cancel]
  have hmid : Matrix.diagonal (fun j ↦ cellProb plan θ j ^ (β - 1)) *
      (Matrix.diagonal (cellProb plan θ) - Matrix.vecMulVec (cellProb plan θ) (cellProb plan θ)) *
      Matrix.diagonal (fun j ↦ cellProb plan θ j ^ (β - 1)) =
      Matrix.diagonal (fun j ↦ cellProb plan θ j ^ (2 * β - 1)) -
        Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ β) (fun j ↦ cellProb plan θ j ^ β) := by
    ext i j
    simp only [Matrix.mul_sub, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    have hsq : cellProb plan θ i ^ (β - 1) * cellProb plan θ i * cellProb plan θ i ^ (β - 1) =
        cellProb plan θ i ^ (2 * β - 1) := by
      rw [hpow i, ← Real.rpow_add (cellProb_pos plan hk hθ i)]; congr 1; ring
    have hoff : cellProb plan θ i ^ (β - 1) * (cellProb plan θ i * cellProb plan θ j) *
        cellProb plan θ j ^ (β - 1) = cellProb plan θ i ^ β * cellProb plan θ j ^ β := by
      rw [← mul_assoc, hpow i, mul_assoc, mul_comm (cellProb plan θ j), hpow j]
    split_ifs with hij
    · subst hij; rw [sub_mul]; simp [hsq, hoff]
    · simp [hoff]
  rw [← hmid]; simp only [Matrix.mul_assoc]

/-- At $\beta = 0$, $\boldsymbol{J}_0(\boldsymbol{\theta})$ equals `fisherInfo plan θ`. -/
theorem infoJ_zero_eq_fisherInfo {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) : infoJ plan 0 θ = fisherInfo plan θ := by
  rw [infoJ_def plan, fisherInfo_def plan]; norm_num

/-- At $\beta = 0$, $\boldsymbol{K}_0(\boldsymbol{\theta})$ equals `fisherInfo plan θ`. -/
theorem infoK_zero_eq_fisherInfo {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) : infoK plan 0 θ = fisherInfo plan θ := by
  have hW1 : (jacobianW plan θ)ᵀ * Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ (0 : ℝ))
      (fun j ↦ cellProb plan θ j ^ (0 : ℝ)) = 0 := by
    ext r s; simp only [Matrix.mul_apply, Matrix.transpose_apply, jacobianW_apply,
      Matrix.vecMulVec_apply, Real.rpow_zero, mul_one, Matrix.zero_apply, sum_cellGrad_apply]
  rw [infoK_def, fisherInfo_def, Matrix.mul_sub, Matrix.sub_mul, hW1, Matrix.zero_mul, sub_zero]
  simp [diagProbPow_def]

/-- **Positive definiteness of `infoJ plan β θ`** for $k \ge 2$ and $\theta_0 > 0$. -/
theorem infoJ_posDef {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) : (infoJ plan β θ).PosDef := by
  have hD : (diagProbPow plan (β - 1) θ).PosDef := by
    rw [diagProbPow_def]
    exact Matrix.PosDef.diagonal fun j ↦ Real.rpow_pos_of_pos (cellProb_pos plan (by omega) hθ j) _
  have hinj : Function.Injective (jacobianW plan θ).mulVec := fun u v huv ↦ sub_eq_zero.mp <|
    (jacobianW_mulVec_eq_zero_iff plan hk hθ (u - v)).mp (by rw [Matrix.mulVec_sub, huv, sub_self])
  rw [infoJ_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hinj

private lemma dotProduct_infoK_mulVec {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (β : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (u : Fin 2 → ℝ) :
    let b := ((jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ)ᵀ.mulVec u
    let μ := ∑ j : Fin (L + 1), cellProb plan θ j * b j
    u ⬝ᵥ (infoK plan β θ).mulVec u = ∑ j : Fin (L + 1), cellProb plan θ j * (b j - μ) ^ 2 := by
  dsimp only
  set A := (jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ; set b := Aᵀ.mulVec u
  set μ := ∑ j : Fin (L + 1), cellProb plan θ j * b j
  let covMult := Matrix.diagonal (cellProb plan θ) -
    Matrix.vecMulVec (cellProb plan θ) (cellProb plan θ)
  rw [infoK_eq_conj_multinomialCov plan hk β hθ]
  change u ⬝ᵥ (A * covMult * Aᵀ).mulVec u = ∑ j : Fin (L + 1), cellProb plan θ j * (b j - μ) ^ 2
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec u A (covMult * Aᵀ), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose A u, ← Matrix.mulVec_mulVec u covMult Aᵀ]
  change b ⬝ᵥ covMult.mulVec b = _; dsimp only [covMult]; rw [Matrix.sub_mulVec, dotProduct_sub]
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Matrix.vecMulVec_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h1 : ∑ j : Fin (L + 1), b j * (cellProb plan θ j * b j) =
      ∑ j : Fin (L + 1), cellProb plan θ j * b j ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i : Fin (L + 1),
      b i * ∑ j : Fin (L + 1), cellProb plan θ i * cellProb plan θ j * b j = μ ^ 2 := by
    simp only [μ, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp : ∑ j : Fin (L + 1), cellProb plan θ j * (b j - μ) ^ 2 =
      (∑ j : Fin (L + 1), cellProb plan θ j * b j ^ 2) - 2 * μ * μ +
        μ ^ 2 * (∑ j : Fin (L + 1), cellProb plan θ j) := by
    simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, hexp, sum_cellProb plan θ]; ring

/-- **Positive definiteness of `infoK plan β θ`** for $k \ge 2$ and $\theta_0 > 0$. -/
theorem infoK_posDef {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) : (infoK plan β θ).PosDef := by
  have hk_pos : 0 < k := by omega
  have hsymm : (infoK plan β θ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, infoK_def]
    have hmid : (diagProbPow plan (2 * β - 1) θ -
        Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ β) (fun j ↦ cellProb plan θ j ^ β))ᵀ =
        diagProbPow plan (2 * β - 1) θ -
        Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ β) (fun j ↦ cellProb plan θ j ^ β) := by
      ext i j; simp only [Matrix.transpose_sub, diagProbPow_def, Matrix.diagonal_transpose,
        Matrix.transpose_vecMulVec, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.vecMulVec_apply, mul_comm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hmid,
      Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  let u := ((jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ)ᵀ.mulVec v
  let μ := ∑ j : Fin (L + 1), cellProb plan θ j * u j
  rw [star_trivial, dotProduct_infoK_mulVec plan hk_pos β hθ v]
  change 0 < ∑ j : Fin (L + 1), cellProb plan θ j * (u j - μ) ^ 2
  have hu_eq : ∀ j, u j = cellProb plan θ j ^ (β - 1) * (jacobianW plan θ).mulVec v j := fun j ↦ by
    simp only [u, Matrix.transpose_mul, Matrix.transpose_transpose, diagProbPow_def,
      Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have ⟨j₀, hj₀⟩ : ∃ j : Fin (L + 1), u j ≠ μ := by
    by_contra hall; push Not at hall
    have hWv : ∀ j : Fin (L + 1),
        (jacobianW plan θ).mulVec v j = μ * cellProb plan θ j ^ (1 - β) := fun j ↦ by
      have hpow : cellProb plan θ j ^ (1 - β) * cellProb plan θ j ^ (β - 1) = 1 := by
        rw [← Real.rpow_add (cellProb_pos plan hk_pos hθ j), show (1 - β) + (β - 1) = 0 by ring,
          Real.rpow_zero]
      calc (jacobianW plan θ).mulVec v j
          = (cellProb plan θ j ^ (1 - β) * cellProb plan θ j ^ (β - 1)) *
              (jacobianW plan θ).mulVec v j := by rw [hpow, one_mul]
        _ = μ * cellProb plan θ j ^ (1 - β) := by rw [mul_assoc, ← hu_eq j, hall j, mul_comm]
    have hsumW : ∑ j : Fin (L + 1), (jacobianW plan θ).mulVec v j = 0 := by
      simp only [Matrix.mulVec, dotProduct, jacobianW_apply, Fin.sum_univ_two,
        Finset.sum_add_distrib, ← Finset.sum_mul, sum_cellGrad_apply, zero_mul, add_zero]
    have hsum_pos : 0 < ∑ j : Fin (L + 1), cellProb plan θ j ^ (1 - β) :=
      Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (cellProb_pos plan hk_pos hθ j) _)
        Finset.univ_nonempty
    have hμ0 : μ = 0 := (mul_eq_zero.mp (by
      rw [Finset.mul_sum]; simp_rw [← hWv]; exact hsumW)).resolve_right hsum_pos.ne'
    exact hv ((jacobianW_mulVec_eq_zero_iff plan hk hθ v).mp (funext fun j ↦ by simp [hWv j, hμ0]))
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (cellProb_pos plan hk_pos hθ j).le (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀,
      mul_pos (cellProb_pos plan hk_pos hθ j₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀))⟩

/-- **Positive definiteness of `fisherInfo plan θ`** for $k \ge 2$ and $\theta_0 > 0$. -/
theorem fisherInfo_posDef {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) : (fisherInfo plan θ).PosDef :=
  infoJ_zero_eq_fisherInfo plan θ ▸ infoJ_posDef plan hk 0 hθ

/-- **Singularity of `infoJ` for $k = 1$**: on every single-stage plan, `infoJ plan β θ` is not
positive definite and has determinant $0$. -/
theorem not_infoJ_posDef_of_k_eq_one {L : ℕ} (plan : StepStressPlan 1 L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ¬ (infoJ plan β θ).PosDef ∧ (infoJ plan β θ).det = 0 := by
  obtain ⟨hv_ne, hWv⟩ := jacobianW_mulVec_eq_zero_of_k_eq_one plan θ
  have hJv : (infoJ plan β θ).mulVec ![-(θ 0 * plan.stress 0), 1] = 0 := by
    rw [infoJ_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hWv,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  refine ⟨fun hpd ↦ ?_, Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv_ne, hJv⟩⟩
  have h := hpd.dotProduct_mulVec_pos hv_ne
  rw [hJv, dotProduct_zero] at h
  exact lt_irrefl 0 h

/-- **Singularity of `infoK` for $k = 1$**: on every single-stage plan, `infoK plan β θ` is not
positive definite and has determinant $0$. -/
theorem not_infoK_posDef_of_k_eq_one {L : ℕ} (plan : StepStressPlan 1 L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ¬ (infoK plan β θ).PosDef ∧ (infoK plan β θ).det = 0 := by
  obtain ⟨hv_ne, hWv⟩ := jacobianW_mulVec_eq_zero_of_k_eq_one plan θ
  have hKv : (infoK plan β θ).mulVec ![-(θ 0 * plan.stress 0), 1] = 0 := by
    rw [infoK_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hWv,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  refine ⟨fun hpd ↦ ?_, Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv_ne, hKv⟩⟩
  have h := hpd.dotProduct_mulVec_pos hv_ne
  rw [hKv, dotProduct_zero] at h
  exact lt_irrefl 0 h

/-- **Singularity of `fisherInfo` for $k = 1$**: on every single-stage plan, `fisherInfo plan θ`
is not positive definite and has determinant $0$. -/
theorem not_fisherInfo_posDef_of_k_eq_one {L : ℕ} (plan : StepStressPlan 1 L)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ¬ (fisherInfo plan θ).PosDef ∧ (fisherInfo plan θ).det = 0 :=
  infoJ_zero_eq_fisherInfo plan θ ▸ not_infoJ_posDef_of_k_eq_one plan 0 θ

/-- At $\beta = 0$, `asympCov plan 0 θ` equals `(fisherInfo plan θ)⁻¹`. -/
theorem asympCov_zero_eq_inv_fisherInfo {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) : asympCov plan 0 θ = (fisherInfo plan θ)⁻¹ := by
  rw [asympCov_def, infoJ_zero_eq_fisherInfo, infoK_zero_eq_fisherInfo, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (fisherInfo_posDef plan hk hθ).isUnit), one_mul]

/-- **Positive definiteness of `asympCov plan β θ`** for $k \ge 2$ and $\theta_0 > 0$. -/
theorem asympCov_posDef {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) : (asympCov plan β θ).PosDef := by
  have hJinv := (infoJ_posDef plan hk β hθ).inv
  rw [asympCov_def]; simpa only [hJinv.isHermitian.eq] using
    (infoK_posDef plan hk β hθ).conjTranspose_mul_mul_same hJinv.mulVec_injective

/-- Strict positivity of `quadVar plan β θ v` for any nonzero $\boldsymbol{v} \in \mathbb{R}^2$. -/
theorem quadVar_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < quadVar plan β θ v := by
  rw [quadVar_def]; simpa only [star_trivial] using
    (asympCov_posDef plan hk β hθ).dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))

/-- **Cramér–Rao BAN optimality of the MLE**: $\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}) -
\boldsymbol{I}_F(\boldsymbol{\theta})^{-1}$ is positive semidefinite for $k \ge 2$. -/
theorem asympCov_sub_inv_fisherInfo_posSemidef {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    (asympCov plan β θ - (fisherInfo plan θ)⁻¹).PosSemidef := by
  have hk_pos : 0 < k := by omega
  have hJ := infoJ_posDef plan hk β hθ; have hIF := fisherInfo_posDef plan hk hθ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((asympCov_posDef plan hk β hθ).isHermitian.sub hIF.inv.isHermitian) fun v ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  let W := jacobianW plan θ; let A := Wᵀ * diagProbPow plan (β - 1) θ
  let u : Fin 2 → ℝ := (infoJ plan β θ)⁻¹.mulVec v; let b : Fin (L + 1) → ℝ := Aᵀ.mulVec u
  let μ := ∑ j : Fin (L + 1), cellProb plan θ j * b j; let b' := fun j ↦ b j - μ
  let w : Fin 2 → ℝ := (fisherInfo plan θ)⁻¹.mulVec v
  let b₀ := fun j ↦ (cellProb plan θ j)⁻¹ * W.mulVec w j
  have hWb : Wᵀ.mulVec b = v := by
    calc Wᵀ.mulVec b = (A * W)ᵀ.mulVec u := by
            rw [Matrix.mulVec_mulVec u Wᵀ Aᵀ, ← Matrix.transpose_mul A W]
      _ = (infoJ plan β θ * (infoJ plan β θ)⁻¹).mulVec v := by
            rw [show A * W = infoJ plan β θ from (infoJ_def plan β θ).symm,
              isHermitian_transpose hJ.isHermitian, ← Matrix.mulVec_mulVec]
      _ = v := by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ.isUnit),
                    Matrix.one_mulVec]
  have hWb' : Wᵀ.mulVec b' = v := by
    change Wᵀ.mulVec (b - fun _ ↦ μ) = v
    rw [Matrix.mulVec_sub, hWb, show Wᵀ.mulVec (fun _ ↦ μ) = 0 from funext fun r ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, jacobianW_apply, W,
        Pi.zero_apply, ← Finset.sum_mul, sum_cellGrad_apply, zero_mul], sub_zero]
  have hcov_quad : v ⬝ᵥ (asympCov plan β θ).mulVec v =
      ∑ j : Fin (L + 1), cellProb plan θ j * (b' j) ^ 2 := by
    rw [asympCov_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec v (infoJ plan β θ)⁻¹,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      isHermitian_transpose hJ.inv.isHermitian, ← Matrix.mulVec_mulVec]
    exact dotProduct_infoK_mulVec plan hk_pos β hθ u
  have hcross : ∑ j : Fin (L + 1), cellProb plan θ j * b' j * b₀ j =
      v ⬝ᵥ (fisherInfo plan θ)⁻¹.mulVec v := by
    rw [show ∑ j : Fin (L + 1), cellProb plan θ j * b' j * b₀ j = b' ⬝ᵥ W.mulVec w by
      simp only [dotProduct, b₀]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [(cellProb_pos plan hk_pos hθ j).ne'],
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWb']
  have hb0_quad : ∑ j : Fin (L + 1), cellProb plan θ j * (b₀ j) ^ 2 =
      v ⬝ᵥ (fisherInfo plan θ)⁻¹.mulVec v := by
    have h1 : ∑ j : Fin (L + 1), cellProb plan θ j * (b₀ j) ^ 2 =
        w ⬝ᵥ (fisherInfo plan θ).mulVec w := by
      rw [fisherInfo_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec w Wᵀ,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        ← Matrix.mulVec_mulVec w _ W]
      simp only [diagProbPow_def, Matrix.mulVec_diagonal, dotProduct, b₀, Real.rpow_neg_one, W]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [(cellProb_pos plan hk_pos hθ j).ne']
    have hIFw : (fisherInfo plan θ).mulVec w = v := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec v (fisherInfo plan θ) (fisherInfo plan θ)⁻¹,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hIF.isUnit),
        Matrix.one_mulVec]
    rw [h1, hIFw, dotProduct_comm]
  have hnn : 0 ≤ ∑ j : Fin (L + 1), cellProb plan θ j * (b' j - b₀ j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (cellProb_pos plan hk_pos hθ j).le (sq_nonneg _)
  have hexp : ∑ j : Fin (L + 1), cellProb plan θ j * (b' j - b₀ j) ^ 2 =
      (∑ j : Fin (L + 1), cellProb plan θ j * (b' j) ^ 2) -
        2 * (∑ j : Fin (L + 1), cellProb plan θ j * b' j * b₀ j) +
        ∑ j : Fin (L + 1), cellProb plan θ j * (b₀ j) ^ 2 := by
    simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]; congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcov_quad, ← hb0_quad]; linarith [hcross, hexp, hnn]

private lemma det_le_det_of_posDef_of_sub_posSemidef {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) : A.det ≤ B.det := by
  set E := B - A
  have hAsym : A 1 0 = A 0 1 := congrFun (congrFun (isHermitian_transpose hA.isHermitian) 0) 1
  have hEsym : E 1 0 = E 0 1 := congrFun (congrFun (isHermitian_transpose hBA.isHermitian) 0) 1
  let e₀ : Fin 2 → ℝ := ![1, 0]; let e₁ : Fin 2 → ℝ := ![0, 1]
  have ha : 0 < A 0 0 := by simpa [e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
    hA.dotProduct_mulVec_pos (x := e₀) (fun h0 ↦ by have := congrFun h0 0; norm_num [e₀] at this)
  have hd : 0 < A 1 1 := by simpa [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
    hA.dotProduct_mulVec_pos (x := e₁) (fun h0 ↦ by have := congrFun h0 1; norm_num [e₁] at this)
  have he : 0 ≤ E 0 0 := by
    simpa [e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hBA.dotProduct_mulVec_nonneg e₀
  have hf : 0 ≤ E 1 1 := by
    simpa [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hBA.dotProduct_mulVec_nonneg e₁
  have hAdet := hA.det_pos; rw [Matrix.det_fin_two, hAsym, ← sq] at hAdet
  have hEdet := hBA.det_nonneg; rw [Matrix.det_fin_two, hEsym, ← sq] at hEdet
  have hprod : A 0 1 ^ 2 * E 0 1 ^ 2 ≤ (A 0 0 * A 1 1) * (E 0 0 * E 1 1) :=
    mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by positivity)
  have hsq : (2 * A 0 1 * E 0 1) ^ 2 ≤ (A 0 0 * E 1 1 + A 1 1 * E 0 0) ^ 2 := by
    nlinarith [sq_nonneg (A 0 0 * E 1 1 - A 1 1 * E 0 0)]
  have hcg : 2 * A 0 1 * E 0 1 ≤ A 0 0 * E 1 1 + A 1 1 * E 0 0 := by
    by_cases h2 : 2 * A 0 1 * E 0 1 ≤ 0 <;> nlinarith [mul_nonneg ha.le hf, mul_nonneg hd.le he]
  rw [show B = A + E from (add_sub_cancel A B).symm, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply, hAsym, hEsym]; nlinarith

/-- **Cramér–Rao determinant inequality**: $\det(\boldsymbol{I}_F(\boldsymbol{\theta})^{-1}) \le
\det(\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}))$ for $k \ge 2$ and $\theta_0 > 0$. -/
theorem det_inv_fisherInfo_le_det_asympCov {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    ((fisherInfo plan θ)⁻¹).det ≤ (asympCov plan β θ).det :=
  det_le_det_of_posDef_of_sub_posSemidef (fisherInfo_posDef plan hk hθ).inv
    (asympCov_sub_inv_fisherInfo_posSemidef plan hk β hθ)

/-! ### Section 3: Continuity and Smoothness of Population and Contaminated Estimating Equations -/

/-- Continuity of $\boldsymbol{\theta} \mapsto \boldsymbol{\pi}(\boldsymbol{\theta})$. -/
theorem continuous_cellProb {k L : ℕ} (plan : StepStressPlan k L) :
    Continuous (fun θ ↦ cellProb plan θ) :=
  continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun θ ↦
    (hasFDerivAt_cellProb plan θ j).continuousAt

/-- Continuity of $\boldsymbol{\theta} \mapsto \boldsymbol{W}(\boldsymbol{\theta})$. -/
theorem continuous_jacobianW {k L : ℕ} (plan : StepStressPlan k L) :
    Continuous (fun θ ↦ jacobianW plan θ) :=
  continuous_pi fun j ↦ continuous_pi fun r ↦ continuous_iff_continuousAt.mpr fun θ ↦ by
    simp only [jacobianW_apply]
    exact (exists_hasStrictFDerivAt_cellGrad plan θ j r).choose_spec.hasFDerivAt.continuousAt

private lemma continuousAt_diagProbPow {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (γ : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    ContinuousAt (fun θ' ↦ diagProbPow plan γ θ') θ :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ by
    simp only [diagProbPow_def, Matrix.diagonal_apply]; split_ifs
    · exact ((continuous_apply i).comp (continuous_cellProb plan)).continuousAt.rpow_const
        (Or.inl (cellProb_pos plan hk hθ i).ne')
    · exact continuousAt_const

private lemma continuousAt_matrix_mul {α m n p : Type*} [TopologicalSpace α] [Fintype n]
    {A : α → Matrix m n ℝ} {B : α → Matrix n p ℝ} {x : α}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) : ContinuousAt (fun y ↦ A y * B y) x :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun k ↦ by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun j _ ↦
      ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hA)).mul
        ((continuous_apply k).continuousAt.comp ((continuous_apply j).continuousAt.comp hB))

private lemma continuous_jacobianW_transpose {k L : ℕ} (plan : StepStressPlan k L) :
    Continuous (fun θ ↦ (jacobianW plan θ)ᵀ) :=
  continuous_pi fun r ↦ continuous_pi fun j ↦
    (continuous_apply r).comp ((continuous_apply j).comp (continuous_jacobianW plan))

/-- Continuity of $\boldsymbol{\theta}' \mapsto \boldsymbol{J}_\beta(\boldsymbol{\theta}')$ at
interior $\boldsymbol{\theta}$ ($\theta_0 > 0$). -/
theorem continuousAt_infoJ {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    ContinuousAt (fun θ' ↦ infoJ plan β θ') θ := by
  rw [show (fun θ' ↦ infoJ plan β θ') =
      fun θ' ↦ (jacobianW plan θ')ᵀ * diagProbPow plan (β - 1) θ' * jacobianW plan θ' from
    funext (infoJ_def plan β)]
  exact continuousAt_matrix_mul
    (continuousAt_matrix_mul (continuous_jacobianW_transpose plan).continuousAt
      (continuousAt_diagProbPow plan hk (β - 1) hθ)) (continuous_jacobianW plan).continuousAt

/-- Continuity of $\boldsymbol{\theta}' \mapsto \boldsymbol{K}_\beta(\boldsymbol{\theta}')$ at
interior $\boldsymbol{\theta}$ ($\theta_0 > 0$). -/
theorem continuousAt_infoK {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    ContinuousAt (fun θ' ↦ infoK plan β θ') θ := by
  rw [show (fun θ' ↦ infoK plan β θ') = fun θ' ↦ (jacobianW plan θ')ᵀ *
      (diagProbPow plan (2 * β - 1) θ' -
        Matrix.vecMulVec (fun j ↦ cellProb plan θ' j ^ β) (fun j ↦ cellProb plan θ' j ^ β)) *
      jacobianW plan θ' from funext (infoK_def plan β)]
  have hvec : ContinuousAt (fun θ' ↦ Matrix.vecMulVec (fun j ↦ cellProb plan θ' j ^ β)
      (fun j ↦ cellProb plan θ' j ^ β)) θ :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      (((continuous_apply i).comp (continuous_cellProb plan)).continuousAt.rpow_const
        (Or.inl (cellProb_pos plan hk hθ i).ne')).mul
        (((continuous_apply j).comp (continuous_cellProb plan)).continuousAt.rpow_const
          (Or.inl (cellProb_pos plan hk hθ j).ne'))
  exact continuousAt_matrix_mul (continuousAt_matrix_mul
    (continuous_jacobianW_transpose plan).continuousAt
    ((continuousAt_diagProbPow plan hk (2 * β - 1) hθ).sub hvec))
    (continuous_jacobianW plan).continuousAt

/-- Continuity of $\boldsymbol{\theta}' \mapsto \boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}')$ at
interior $\boldsymbol{\theta}$ ($\theta_0 > 0$) when $k \ge 2$. -/
theorem continuousAt_asympCov {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    ContinuousAt (fun θ' ↦ asympCov plan β θ') θ := by
  have hJ := continuousAt_infoJ plan (by omega) β hθ
  have hJinv : ContinuousAt (fun θ' ↦ (infoJ plan β θ')⁻¹) θ := by
    rw [show (fun θ' ↦ (infoJ plan β θ')⁻¹) =
        fun θ' ↦ ((infoJ plan β θ').det)⁻¹ • (infoJ plan β θ').adjugate from by
      ext θ' r s; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact ((continuous_id.matrix_det.continuousAt.comp hJ).inv₀
      (infoJ_posDef plan hk β hθ).det_pos.ne').smul
      (continuous_id.matrix_adjugate.continuousAt.comp hJ)
  rw [show (fun θ' ↦ asympCov plan β θ') =
    fun θ' ↦ (infoJ plan β θ')⁻¹ * infoK plan β θ' * (infoJ plan β θ')⁻¹ from
    funext (asympCov_def plan β)]
  exact (hJinv.mul (continuousAt_infoK plan (by omega) β hθ)).mul hJinv

/-- Continuity of $\boldsymbol{\theta}' \mapsto \mathrm{quadVar}(\beta, \boldsymbol{\theta}',
\boldsymbol{v})$ at interior $\boldsymbol{\theta}$ ($\theta_0 > 0$) when $k \ge 2$. -/
theorem continuousAt_quadVar {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    ContinuousAt (fun θ' ↦ quadVar plan β θ' v) θ := by
  rw [show (fun θ' ↦ quadVar plan β θ' v) =
      fun θ' ↦ ∑ r : Fin 2, v r * ∑ s : Fin 2, asympCov plan β θ' r s * v s from by
    ext θ'; simp only [quadVar_def, dotProduct, Matrix.mulVec]]
  have hCov := continuousAt_asympCov plan hk β hθ
  refine tendsto_finsetSum _ fun r _ ↦ continuousAt_const.mul <| tendsto_finsetSum _ fun s _ ↦
    ((continuous_apply s).continuousAt.comp ((continuous_apply r).continuousAt.comp hCov)).mul
      continuousAt_const

private lemma exists_hasStrictFDerivAt_weight {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (j : Fin (L + 1)) (r : Fin 2) :
    ∃ L_wt : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun θ ↦ cellGrad plan θ j r * cellProb plan θ j ^ (β - 1)) L_wt θ₀ := by
  have hrpow := Real.hasStrictDerivAt_rpow_const_of_ne (cellProb_pos plan hk hθ₀ j).ne' (β - 1)
  have hpow := hrpow.comp_hasStrictFDerivAt θ₀ (hasStrictFDerivAt_cellProb plan θ₀ j)
  dsimp only [Function.comp_def] at hpow
  exact ⟨_, (exists_hasStrictFDerivAt_cellGrad plan θ₀ j r).choose_spec.mul hpow⟩

/-- Strict Fréchet derivative of the population estimating equation map at $\boldsymbol{\theta}_0$
equals $-\boldsymbol{J}_\beta(\boldsymbol{\theta}_0)$. -/
theorem hasStrictFDerivAt_dpdEstimatingVec_self {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    HasStrictFDerivAt (fun θ ↦ dpdEstimatingVec plan β (cellProb plan θ₀) θ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-(infoJ plan β θ₀))) θ₀ := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hcoord : ∀ r : Fin 2,
      HasStrictFDerivAt (fun θ ↦ dpdEstimatingVec plan β (cellProb plan θ₀) θ r)
        (∑ j : Fin (L + 1), (cellGrad plan θ₀ j r * cellProb plan θ₀ j ^ (β - 1)) •
          (-innerSL ℝ (cellGrad plan θ₀ j))) θ₀ := fun r ↦ by
    rw [show (fun θ ↦ dpdEstimatingVec plan β (cellProb plan θ₀) θ r) = fun θ ↦ ∑ j : Fin (L + 1),
        (cellGrad plan θ j r * cellProb plan θ j ^ (β - 1)) *
          (cellProb plan θ₀ j - cellProb plan θ j) from
      funext fun θ ↦ dpdEstimatingVec_apply plan β (cellProb plan θ₀) θ r]
    refine HasStrictFDerivAt.fun_sum fun j _ ↦ ?_
    obtain ⟨L_wt, hwt⟩ := exists_hasStrictFDerivAt_weight plan hk β hθ₀ j r
    exact (hwt.mul ((hasStrictFDerivAt_cellProb plan θ₀ j).const_sub
      (cellProb plan θ₀ j))).congr_fderiv (by simp [sub_self])
  refine (e.toContinuousLinearMap.hasStrictFDerivAt.comp θ₀
    (hasStrictFDerivAt_pi.mpr hcoord)).congr_fderiv ?_
  ext v r
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    neg_apply, innerSL_apply_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.neg_apply, infoJ_def,
    Matrix.mul_apply, Matrix.transpose_apply, jacobianW_apply, diagProbPow_def,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, neg_mul,
    Finset.sum_neg_distrib, e, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, Finset.sum_mul, mul_neg,
    Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fréchet derivative of the population estimating equation map at $\boldsymbol{\theta}_0$ equals
$-\boldsymbol{J}_\beta(\boldsymbol{\theta}_0)$. -/
theorem hasFDerivAt_dpdEstimatingVec_self {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    HasFDerivAt (fun θ ↦ dpdEstimatingVec plan β (cellProb plan θ₀) θ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-(infoJ plan β θ₀))) θ₀ :=
  (hasStrictFDerivAt_dpdEstimatingVec_self plan hk β hθ₀).hasFDerivAt

/-- Joint strict Fréchet derivative of the $\varepsilon$-contaminated MDPDE estimating equation map
at $(0, \boldsymbol{\theta}_0)$. -/
theorem hasStrictFDerivAt_dpdEstimatingVec_contaminated {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (β : ℝ) (δ : Fin (L + 1) → ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) :
    HasStrictFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        dpdEstimatingVec plan β ((1 - p.1) • cellProb plan θ₀ + p.1 • δ) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).smulRight
          (dpdEstimatingVec plan β δ θ₀) -
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (infoJ plan β θ₀)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))))
      (0, θ₀) := by
  let fst := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  let snd := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        dpdEstimatingVec plan β ((1 - p.1) • cellProb plan θ₀ + p.1 • δ) p.2) =
      fun p ↦ (1 - p.1) • dpdEstimatingVec plan β (cellProb plan θ₀) p.2 +
        p.1 • dpdEstimatingVec plan β δ p.2 from by
    ext p r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dpdEstimatingVec_apply,
      Pi.add_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hG1 := (hasStrictFDerivAt_dpdEstimatingVec_self plan hk β hθ₀).comp (0, θ₀)
    snd.hasStrictFDerivAt
  have hG1_zero : dpdEstimatingVec plan β (cellProb plan θ₀) θ₀ = 0 := by
    ext r; simp [dpdEstimatingVec_apply]
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hc : ∀ r : Fin 2, ∃ L_r,
      HasStrictFDerivAt (fun θ ↦ dpdEstimatingVec plan β δ θ r) L_r θ₀ := fun r ↦ by
    rw [show (fun θ ↦ dpdEstimatingVec plan β δ θ r) = fun θ ↦ ∑ j : Fin (L + 1),
        (cellGrad plan θ j r * cellProb plan θ j ^ (β - 1)) * (δ j - cellProb plan θ j) from
      funext fun θ ↦ dpdEstimatingVec_apply plan β δ θ r]
    exact ⟨_, HasStrictFDerivAt.fun_sum fun j _ ↦
      (exists_hasStrictFDerivAt_weight plan hk β hθ₀ j r).choose_spec.mul
        ((hasStrictFDerivAt_cellProb plan θ₀ j).const_sub (δ j))⟩
  have hL₂ : HasStrictFDerivAt (fun θ ↦ dpdEstimatingVec plan β δ θ)
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun r ↦ (hc r).choose)) θ₀ := by
    simpa [e] using e.toContinuousLinearMap.hasStrictFDerivAt.comp θ₀
      (hasStrictFDerivAt_pi.mpr fun r ↦ (hc r).choose_spec)
  refine (((fst.hasStrictFDerivAt.const_sub (1 : ℝ)).smul hG1).add
    ((fst.hasStrictFDerivAt (x := (0, θ₀))).smul
      (hL₂.comp (0, θ₀) snd.hasStrictFDerivAt))).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  ext r; simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, fst, snd, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', hG1_zero, smul_zero, add_zero, sub_zero, one_smul, zero_smul,
    zero_add, map_neg, neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply]
  ring

end

end Papers.arxiv_2204_11560
