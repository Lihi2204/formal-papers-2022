module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2201_13126.DressingOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# 1T Dressed Observables and Single-Pseudoenergy Partial Derivatives

Specializes the TBA dressing operator $G = (I + M\hat{y})^{-1}$ to the single-temperature profile
$y_k(z)$, establishes the dressed ball current and density representations, and computes exact
single-pseudoenergy and single-$y_m$ partial derivatives via rank-one Woodbury updates
(`arXiv:2201.13126`).

## Main declarations

- `BoxBallSystem.summable_sq_mul_y1T`, `BoxBallSystem.hasSum_velocities_inf_tba`,
  `BoxBallSystem.dressingOp_y1T_one`, `BoxBallSystem.dressingOp_y1T_kappaBare`,
  `BoxBallSystem.dressingOp_y1T_kappaInf`, `BoxBallSystem.dressingGM_y1T`,
  `BoxBallSystem.eta1T_eq_dressingMatrixEntry_tsum`: specialization to $y_k(z)$.
- `BoxBallSystem.etaDressed`, `BoxBallSystem.etaInfDressed`, `BoxBallSystem.ballCurrentDressed`,
  `BoxBallSystem.ballCurrentInfDressed`, `BoxBallSystem.ballDensityDressed`: dressed observables
  and current limits for general nonnegative profiles $y$.
- `BoxBallSystem.dressingOpUpdate`, `BoxBallSystem.hasDerivAt_dressingOp_update`,
  `BoxBallSystem.hasDerivAt_dressingOp_pseudoEnergy`,
  `BoxBallSystem.hasDerivAt_sigmaDressed_y1T_update`,
  `BoxBallSystem.hasDerivAt_holeCurrentDressed_y1T_update`,
  `BoxBallSystem.hasDerivAt_eta_pseudoEnergy`,
  `BoxBallSystem.hasDerivAt_ballDensity_pseudoEnergy`,
  `BoxBallSystem.hasDerivAt_ballCurrent_pseudoEnergy`: single-parameter derivatives.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 2.2.3 (, , , ,
  , lines 429--477): $(GM)_{ij} = 2\sigma_i v^{(j)}_i$, derivatives
  $\partial G_{jk}/\partial\bar{\epsilon}_i$, $\partial \eta^{(l)}_j/\partial\bar{\epsilon}_i$,
  $\partial \rho_b/\partial\bar{\epsilon}_i$, and $\partial j_b/\partial\bar{\epsilon}_i$.
- Sec. 2.6.1 (, , , lines 915--936): partial
  derivatives $\partial\sigma_i/\partial y_j$ and $\partial(\sigma_i v^{(l)}_i)/\partial y_j$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open Filter Finset
open scoped Topology

private lemma kernelM_nonneg (i k : ℕ) : 0 ≤ kernelM i k := by
  rw [kernelM_def]; positivity

private lemma kernelM_le_two_mul_left (i k : ℕ) :
    kernelM (i + 1) (k + 1) ≤ 2 * ((i : ℝ) + 1) := by
  rw [kernelM_def]
  have h : ((min (i + 1) (k + 1) : ℕ) : ℝ) ≤ (i : ℝ) + 1 := by
    exact_mod_cast min_le_left (i + 1) (k + 1)
  linarith

private lemma kernelM_le_two_mul_right (i k : ℕ) :
    kernelM (i + 1) (k + 1) ≤ 2 * ((k : ℝ) + 1) := by
  rw [kernelM_comm]; exact kernelM_le_two_mul_left k i

/-! ### 2. Specialization to the Single-Temperature TBA Profile `y1T z` -/

/-- Summability of $(k + 1)^2 y_{k+1}(z)$ for $0 \le z < 1$. -/
theorem summable_sq_mul_y1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1) := by
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  have hshift : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * z ^ (k + 1) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).comp_injective Nat.succ_injective).congr
      fun k ↦ by simp [Nat.cast_add, Nat.cast_one]
  refine .of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (y1T_nonneg hz0 hz1 (k + 1)))
    (fun k ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hshift
  rw [y1T_eq hz0 hz1 (Nat.succ_pos k)]
  have hz1k : z ^ (k + 1) ≤ z :=
    (pow_succ' z k).symm ▸ mul_le_of_le_one_right hz0 (pow_le_one₀ hz0 hz1.le)
  have hz3k : z ^ (k + 3) ≤ z :=
    (pow_succ' z (k + 2)).symm ▸ mul_le_of_le_one_right hz0 (pow_le_one₀ hz0 hz1.le)
  have h1mz : 0 < 1 - z := sub_pos.2 hz1
  have hden : (1 - z) ^ 2 ≤ (1 - z ^ (k + 1)) * (1 - z ^ (k + 3)) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) h1mz.le (by linarith)
  have hfrac : (1 - z) ^ 2 / ((1 - z ^ (k + 1)) * (1 - z ^ (k + 3))) ≤ 1 :=
    (div_le_one (lt_of_lt_of_le (sq_pos_of_pos h1mz) hden)).2 hden
  rw [show k.succ = k + 1 from rfl, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hfrac (pow_nonneg hz0 _)).trans_eq (mul_one _)

private lemma rho1T_le_y1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    rho1T z (k + 1) ≤ y1T z (k + 1) := by
  rw [y1T_def, le_div_iff₀ (sigma1T_pos hz0 hz1 (k + 1))]
  exact mul_le_of_le_one_right (rho1T_nonneg hz0 hz1 (k + 1)) (sigma1T_le_one hz0 hz1 (k + 1))

private lemma velInf1T_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (m : ℕ) : 0 ≤ velInf1T z m := by
  cases m with | zero => simp | succ m => exact (velInf1T_pos hz0 hz1 m.succ_pos).le

private lemma velInf1T_le_linear {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (m : ℕ) :
    velInf1T z m ≤ (1 + z) / (1 - z) * m := by
  rw [velInf1T_def]
  have h1mz : 0 < 1 - z := sub_pos.2 hz1
  have h1mzm : 0 ≤ 1 - z ^ m := sub_nonneg.2 (pow_le_one₀ hz0 hz1.le)
  have hcorr : 0 ≤ 2 * z * (1 + z) * (1 - z ^ m) / ((1 - z) ^ 2 * (1 + z ^ (m + 1))) := by
    positivity
  linarith

private lemma vel1T_le_linear (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (m : ℕ) :
    vel1T l z m ≤ ((1 + z) / (1 - z)) ^ 2 * m := by
  rw [vel1T_def]
  have h1mz : 0 < 1 - z := sub_pos.2 hz1
  have h1pzm : 0 ≤ 1 + z := by linarith
  have hzl : z ^ (l + 1) ≤ z :=
    (pow_succ' z l).symm ▸ mul_le_of_le_one_right hz0 (pow_le_one₀ hz0 hz1.le)
  have hrat : (1 + z ^ (l + 1)) / (1 - z ^ (l + 1)) ≤ (1 + z) / (1 - z) :=
    div_le_div₀ h1pzm (by linarith) h1mz (by linarith)
  have hmin : ((min m l : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left m l
  have hv := (velInf1T_le_linear hz0 hz1 (min m l)).trans
    (mul_le_mul_of_nonneg_left hmin (div_nonneg h1pzm h1mz.le))
  exact (mul_le_mul hrat hv (velInf1T_nonneg hz0 hz1 _) (div_nonneg h1pzm h1mz.le)).trans_eq
    (by ring)

private lemma vel1T_nonneg (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (m : ℕ) :
    0 ≤ vel1T l z m := by
  cases l with
  | zero => simp
  | succ l =>
    cases m with
    | zero => simp
    | succ m => exact (vel1T_pos l.succ_pos hz0 hz1 m.succ_pos).le

/-- Infinite-capacity TBA velocity equation
$\sum_{k=1}^\infty M_{i,k}(v_i - v_k)\rho_k = v_i - \kappa_i$ for $0 \le z < 1$. -/
theorem hasSum_velocities_inf_tba (i : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k ↦ kernelM i (k + 1) * (velInf1T z i - velInf1T z (k + 1)) * rho1T z (k + 1))
      (velInf1T z i - kappaInf i) := by
  let C : ℝ := 2 * ((1 + z) / (1 - z)) ^ 2 * ((i : ℝ) + 1)
  let bound : ℕ → ℝ := fun k ↦ C * (((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
  have hbound : ∀ l k, ‖kernelM i (k + 1) * (vel1T l z i - vel1T l z (k + 1)) * rho1T z (k + 1)‖ ≤
      bound k := fun l k ↦ by
    have hm : kernelM i (k + 1) ≤ 2 * ((k : ℝ) + 1) := by
      rw [kernelM_def]; have h : ((min i (k + 1) : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast min_le_right i (k + 1)
      linarith
    have hvi := vel1T_le_linear l hz0 hz1 i; have hvk := vel1T_le_linear l hz0 hz1 (k + 1)
    have hvi0 := vel1T_nonneg l hz0 hz1 i; have hvk0 := vel1T_nonneg l hz0 hz1 (k + 1)
    have hdiff : |vel1T l z i - vel1T l z (k + 1)| ≤
        ((1 + z) / (1 - z)) ^ 2 * ((i : ℝ) + ((k : ℝ) + 1)) := by
      rw [abs_le]; constructor
      · have : 0 ≤ ((1 + z) / (1 - z)) ^ 2 * (i : ℝ) := by positivity
        push_cast at hvk; linarith
      · have : 0 ≤ ((1 + z) / (1 - z)) ^ 2 * ((k : ℝ) + 1) := by positivity
        linarith
    have hik : (i : ℝ) + ((k : ℝ) + 1) ≤ ((i : ℝ) + 1) * ((k : ℝ) + 1) := by nlinarith
    have hrho := rho1T_le_y1T hz0 hz1 k; have hrho0 := rho1T_nonneg hz0 hz1 (k + 1)
    have hm0 := kernelM_nonneg i (k + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_nonneg hrho0]
    calc
      kernelM i (k + 1) * |vel1T l z i - vel1T l z (k + 1)| * rho1T z (k + 1)
          ≤ (2 * ((k : ℝ) + 1)) * (((1 + z) / (1 - z)) ^ 2 * (((i : ℝ) + 1) * ((k : ℝ) + 1))) *
              y1T z (k + 1) :=
        mul_le_mul (mul_le_mul hm (hdiff.trans (mul_le_mul_of_nonneg_left hik (by positivity)))
          (abs_nonneg _) (by positivity)) hrho hrho0 (by positivity)
      _ = bound k := by simp only [bound, C]; ring
  have hterm : ∀ k, Tendsto
      (fun l ↦ kernelM i (k + 1) * (vel1T l z i - vel1T l z (k + 1)) * rho1T z (k + 1))
      atTop (𝓝 (kernelM i (k + 1) * (velInf1T z i - velInf1T z (k + 1)) * rho1T z (k + 1))) :=
    fun k ↦ (tendsto_const_nhds.mul ((tendsto_vel1T_atTop_left hz0 hz1 i).sub
      (tendsto_vel1T_atTop_left hz0 hz1 (k + 1)))).mul tendsto_const_nhds
  have htannery := tendsto_tsum_of_dominated_convergence ((summable_sq_mul_y1T hz0 hz1).mul_left C)
    hterm (Eventually.of_forall hbound)
  rw [show (fun l ↦ ∑' k, kernelM i (k + 1) * (vel1T l z i - vel1T l z (k + 1)) *
      rho1T z (k + 1)) = fun l ↦ vel1T l z i - kappaBare l i from
    funext fun l ↦ (hasSum_velocities_tba l i hz0 hz1).tsum_eq] at htannery
  have hlim : Tendsto (fun l ↦ vel1T l z i - kappaBare l i) atTop
      (𝓝 (velInf1T z i - kappaInf i)) :=
    Filter.Tendsto.congr'
      ((eventually_ge_atTop i).mono fun l hil ↦
        show vel1T l z i - kappaInf i = vel1T l z i - kappaBare l i by
          rw [kappaBare_eq_kappaInf_of_le hil])
      ((tendsto_vel1T_atTop_left hz0 hz1 i).sub (tendsto_const_nhds (x := kappaInf i)))
  have hsumm : Summable fun k ↦
      kernelM i (k + 1) * (velInf1T z i - velInf1T z (k + 1)) * rho1T z (k + 1) :=
    .of_norm_bounded ((summable_sq_mul_y1T hz0 hz1).mul_left C) fun k ↦
      le_of_tendsto (tendsto_norm.comp (hterm k)) (Eventually.of_forall fun l ↦ hbound l k)
  exact (tendsto_nhds_unique htannery hlim) ▸ hsumm.hasSum

/-- Dressing of the unit vector $1$ under the 1T profile $y_{1T}(z)$ equals $\sigma_{i+1}(z)$. -/
theorem dressingOp_y1T_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
    (ho : ∃ C, ∀ k : ℕ, |(1 : ℝ)| ≤ C * (k + 1)) (i : ℕ) :
    dressingOp (fun k ↦ y1T z (k + 1)) hy0 hy_sum (fun _ ↦ 1) ho i = sigma1T z (i + 1) := by
  symm; refine dressingOp_left_inv (fun k ↦ y1T z (k + 1)) hy0 hy_sum (fun _ ↦ 1) ho
    (fun k ↦ sigma1T z (k + 1)) ⟨1, fun k ↦ by
      rw [abs_of_pos (sigma1T_pos hz0 hz1 (k + 1))]
      exact (sigma1T_le_one hz0 hz1 (k + 1)).trans (by linarith)⟩ (fun j ↦ ?_) i
  have hts : (∑' k, kernelM (j + 1) (k + 1) * y1T z (k + 1) * sigma1T z (k + 1)) =
      ∑' k, kernelM (j + 1) (k + 1) * rho1T z (k + 1) := tsum_congr fun k ↦ by
    rw [y1T_def, mul_assoc, div_mul_cancel₀ _ (sigma1T_pos hz0 hz1 (k + 1)).ne']
  rw [hts, sigma1T_eq_one_sub_tsum (j + 1) hz0 hz1]; ring

/-- Dressing of $\kappa^{(l)}$ under $y_{1T}(z)$ equals $\sigma_{i+1}(z) v^{(l)}_{i+1}(z)$. -/
theorem dressingOp_y1T_kappaBare (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
    (ho : ∃ C, ∀ k, |kappaBare l (k + 1)| ≤ C * (k + 1)) (i : ℕ) :
    dressingOp (fun k ↦ y1T z (k + 1)) hy0 hy_sum (fun k ↦ kappaBare l (k + 1)) ho i =
      sigma1T z (i + 1) * vel1T l z (i + 1) := by
  symm; refine dressingOp_left_inv (fun k ↦ y1T z (k + 1)) hy0 hy_sum _ ho
    (fun k ↦ sigma1T z (k + 1) * vel1T l z (k + 1)) ⟨((1 + z) / (1 - z)) ^ 2, fun k ↦ by
      rw [abs_of_nonneg (mul_nonneg (sigma1T_pos hz0 hz1 _).le (vel1T_nonneg l hz0 hz1 _))]
      exact (mul_le_mul (sigma1T_le_one hz0 hz1 _) (vel1T_le_linear l hz0 hz1 _)
        (vel1T_nonneg l hz0 hz1 _) zero_le_one).trans_eq (by push_cast; ring)⟩ (fun j ↦ ?_) i
  have hts : (∑' k, kernelM (j + 1) (k + 1) * y1T z (k + 1) *
      (sigma1T z (k + 1) * vel1T l z (k + 1))) =
      2 * ∑' k, ((min (j + 1) (k + 1) : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [kernelM_def, y1T_def, show 2 * ((min (j + 1) (k + 1) : ℕ) : ℝ) *
      (rho1T z (k + 1) / sigma1T z (k + 1)) * (sigma1T z (k + 1) * vel1T l z (k + 1)) =
      2 * (((min (j + 1) (k + 1) : ℕ) : ℝ) *
        (rho1T z (k + 1) / sigma1T z (k + 1) * sigma1T z (k + 1)) * vel1T l z (k + 1)) by ring,
      div_mul_cancel₀ _ (sigma1T_pos hz0 hz1 (k + 1)).ne']
  rw [hts, (hasSum_eta1T l (j + 1) hz0 hz1).tsum_eq, holeCurrent1T_def]; ring

/-- Dressing of $\kappa^{(\infty)}$ under $y_{1T}(z)$ equals $\sigma_{i+1}(z) v_{i+1}(z)$. -/
theorem dressingOp_y1T_kappaInf {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
    (ho : ∃ C, ∀ k, |kappaInf (k + 1)| ≤ C * (k + 1)) (i : ℕ) :
    dressingOp (fun k ↦ y1T z (k + 1)) hy0 hy_sum (fun k ↦ kappaInf (k + 1)) ho i =
      sigma1T z (i + 1) * velInf1T z (i + 1) := by
  symm; refine dressingOp_left_inv (fun k ↦ y1T z (k + 1)) hy0 hy_sum _ ho
    (fun k ↦ sigma1T z (k + 1) * velInf1T z (k + 1)) ⟨(1 + z) / (1 - z), fun k ↦ by
      rw [abs_of_nonneg (mul_nonneg (sigma1T_pos hz0 hz1 _).le (velInf1T_nonneg hz0 hz1 _))]
      exact (mul_le_mul (sigma1T_le_one hz0 hz1 _) (velInf1T_le_linear hz0 hz1 _)
        (velInf1T_nonneg hz0 hz1 _) zero_le_one).trans_eq (by push_cast; ring)⟩ (fun j ↦ ?_) i
  have hsub := ((hasSum_mul_rho1T_eq_sigma1T (j + 1) hz0 hz1).mul_left
    (velInf1T z (j + 1))).sub (hasSum_velocities_inf_tba (j + 1) hz0 hz1)
  have hts : (∑' k, kernelM (j + 1) (k + 1) * y1T z (k + 1) *
      (sigma1T z (k + 1) * velInf1T z (k + 1))) =
      ∑' k, (velInf1T z (j + 1) * (kernelM (j + 1) (k + 1) * rho1T z (k + 1)) -
        kernelM (j + 1) (k + 1) * (velInf1T z (j + 1) - velInf1T z (k + 1)) *
          rho1T z (k + 1)) := tsum_congr fun k ↦ by
    rw [y1T_def, show kernelM (j + 1) (k + 1) * (rho1T z (k + 1) / sigma1T z (k + 1)) *
      (sigma1T z (k + 1) * velInf1T z (k + 1)) = kernelM (j + 1) (k + 1) *
      (rho1T z (k + 1) / sigma1T z (k + 1) * sigma1T z (k + 1)) * velInf1T z (k + 1) by ring,
      div_mul_cancel₀ _ (sigma1T_pos hz0 hz1 (k + 1)).ne']; ring
  rw [hts, hsub.tsum_eq]; ring

/-- Matrix-row sum $\sigma_{i+1}(z) = \sum_{k=0}^\infty G_{i,k}$ for $0 \le z < 1$. -/
theorem sigma1T_eq_tsum_dressingMatrixEntry {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i : ℕ) :
    sigma1T z (i + 1) = ∑' k, dressingMatrixEntry (fun k ↦ y1T z (k + 1)) hy0 hy_sum i k := by
  have ho : ∃ C, ∀ k : ℕ, |(1 : ℝ)| ≤ C * (k + 1) := ⟨1, fun k ↦ by rw [abs_one]; linarith⟩
  rw [← dressingOp_y1T_one hz0 hz1 hy0 hy_sum ho i,
    ← tsum_dressingMatrixEntry_mul _ hy0 hy_sum _ ho]
  simp

/-- Matrix representation $\sigma_{i+1}(z) v^{(l)}_{i+1}(z) = \sum_k G_{i,k}\kappa^{(l)}_{k+1}$. -/
theorem holeCurrent1T_eq_tsum_dressingMatrixEntry (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i : ℕ) :
    sigma1T z (i + 1) * vel1T l z (i + 1) =
      ∑' k, dressingMatrixEntry (fun k ↦ y1T z (k + 1)) hy0 hy_sum i k * kappaBare l (k + 1) := by
  rw [← dressingOp_y1T_kappaBare l hz0 hz1 hy0 hy_sum (linearly_bounded_kappaBare l) i,
    ← tsum_dressingMatrixEntry_mul _ hy0 hy_sum _ (linearly_bounded_kappaBare l)]

/-- Explicit 1T evaluation $(GM)_{i,j} = 2\sigma_{i+1}(z) v^{(j+1)}_{i+1}(z)$ (`eq:GM`). -/
theorem dressingGM_y1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i j : ℕ) :
    dressingGM (fun k ↦ y1T z (k + 1)) hy0 hy_sum i j =
      2 * sigma1T z (i + 1) * vel1T (j + 1) z (i + 1) := by
  have hkm : ∀ k, kernelM (k + 1) (j + 1) = 2 * kappaBare (j + 1) (k + 1) :=
    fun k ↦ kernelM_eq_two_mul_kappaBare (k + 1) (j + 1)
  have h2k : ∃ C, ∀ k, |2 * kappaBare (j + 1) (k + 1)| ≤ C * (k + 1) := ⟨2, fun k ↦ by
    rw [abs_mul, abs_of_nonneg zero_le_two, kappaBare_def, abs_of_nonneg (Nat.cast_nonneg _)]
    have hm : ((min (k + 1) (j + 1) : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast min_le_left _ _
    linarith⟩
  rw [dressingGM_eq_dressingOp _ hy0 hy_sum i j (linearly_bounded_kernelM j),
    dressingOp_congr hy0 hy0 hy_sum hy_sum (fun _ ↦ rfl) _ h2k hkm i,
    dressingOp_const_mul _ hy0 hy_sum 2 _ (linearly_bounded_kappaBare (j + 1)) h2k i,
    dressingOp_y1T_kappaBare (j + 1) hz0 hz1 hy0 hy_sum _ i]; ring

/-- Expression $\eta^{(l)}_{j+1}(z) = -\frac{1}{2}\sum_k G_{j,k}\kappa^{(l)}_{k+1} +
\frac{1}{2}\kappa^{(l)}_{j+1}$ (`eq` 460). -/
theorem eta1T_eq_dressingMatrixEntry_tsum (l j : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) :
    eta1T l (j + 1) z = (-1 / 2) * ∑' k, dressingMatrixEntry (fun k ↦ y1T z (k + 1))
      hy0 hy_sum j k * kappaBare l (k + 1) + (1 / 2) * kappaBare l (j + 1) := by
  rw [← holeCurrent1T_eq_tsum_dressingMatrixEntry l hz0 hz1 hy0 hy_sum j,
    eta1T_eq l (j + 1) hz0 hz1, holeCurrent1T_def]; ring

private lemma etaGen_eq_tsum_min (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (j : ℕ) :
    (-1 / 2) * dressingOp y hy0 hy_sum o ho j + (1 / 2) * o j =
      ∑' k : ℕ, ((min (j + 1) (k + 1) : ℕ) : ℝ) * y k * dressingOp y hy0 hy_sum o ho k := by
  have heq := dressingOp_add_kernelM_tsum y hy0 hy_sum o ho j
  have hts : (∑' k : ℕ, kernelM (j + 1) (k + 1) * y k * dressingOp y hy0 hy_sum o ho k) =
      2 * ∑' k : ℕ, ((min (j + 1) (k + 1) : ℕ) : ℝ) * y k * dressingOp y hy0 hy_sum o ho k :=
    (tsum_congr fun k ↦ by rw [kernelM_def]; ring).trans tsum_mul_left
  linarith

private lemma tendsto_etaGen_atTop (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) :
    Tendsto (fun j ↦ (-1 / 2) * dressingOp y hy0 hy_sum o ho j + (1 / 2) * o j) atTop
      (𝓝 (∑' k : ℕ, ((k : ℝ) + 1) * y k * dressingOp y hy0 hy_sum o ho k)) := by
  rcases dressingOp_linearly_bounded y hy0 hy_sum o ho with ⟨C, hC⟩
  have hbound : ∀ j k : ℕ, ‖((min (j + 1) (k + 1) : ℕ) : ℝ) * y k *
      dressingOp y hy0 hy_sum o ho k‖ ≤ |C| * (((k + 1 : ℝ) ^ 2) * y k) := fun j k ↦ by
    have hm : ((min (j + 1) (k + 1) : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast min_le_right _ _
    have hbd : |dressingOp y hy0 hy_sum o ho k| ≤ |C| * ((k : ℝ) + 1) :=
      (hC k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have hyk := hy0 k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hyk]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hm hyk) hbd (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hterm : ∀ k : ℕ, Tendsto (fun j ↦ ((min (j + 1) (k + 1) : ℕ) : ℝ) * y k *
      dressingOp y hy0 hy_sum o ho k) atTop
      (𝓝 (((k : ℝ) + 1) * y k * dressingOp y hy0 hy_sum o ho k)) := fun k ↦
    tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun j hkj ↦ by
      dsimp only; rw [min_eq_right (Nat.succ_le_succ hkj)]; push_cast; rfl)
  exact (tendsto_tsum_of_dominated_convergence (hy_sum.mul_left |C|) hterm
    (Eventually.of_forall hbound)).congr fun j ↦ (etaGen_eq_tsum_min y hy0 hy_sum o ho j).symm

/-- Generalized TBA observable $\eta^{(l)}_{j+1}(y)$ for an arbitrary profile $y$. -/
noncomputable def etaDressed (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l j : ℕ) : ℝ :=
  (-1 / 2) * dressingOp y hy0 hy_sum (fun k ↦ kappaBare l (k + 1))
    (linearly_bounded_kappaBare l) j + (1 / 2) * kappaBare l (j + 1)

/-- Definitional equality for `BoxBallSystem.etaDressed`. -/
lemma etaDressed_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l j : ℕ) :
    etaDressed y hy0 hy_sum l j = (-1 / 2) * dressingOp y hy0 hy_sum
      (fun k ↦ kappaBare l (k + 1)) (linearly_bounded_kappaBare l) j +
      (1 / 2) * kappaBare l (j + 1) := by rfl

@[simp, grind =] lemma etaDressed_zero_left (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (j : ℕ) :
    etaDressed y hy0 hy_sum 0 j = 0 := by
  have h0 : ∃ C, ∀ k : ℕ, |(0 : ℕ → ℝ) k| ≤ C * (k + 1) := ⟨0, fun k ↦ by simp⟩
  rw [etaDressed_def, dressingOp_congr hy0 hy0 hy_sum hy_sum (fun _ ↦ rfl) _ h0
    (fun k ↦ kappaBare_zero_left (k + 1)) j, dressingOp_zero]
  simp

/-- Series identity $\eta^{(l)}_{j+1}(y) = \sum_{k=0}^\infty \min(j+1, k+1) y_k
(G\kappa^{(l)})_{k}$. -/
theorem etaDressed_eq_tsum_min (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l j : ℕ) :
    etaDressed y hy0 hy_sum l j = ∑' k : ℕ, ((min (j + 1) (k + 1) : ℕ) : ℝ) * y k *
      dressingOp y hy0 hy_sum (fun m ↦ kappaBare l (m + 1)) (linearly_bounded_kappaBare l) k :=
  etaGen_eq_tsum_min y hy0 hy_sum _ (linearly_bounded_kappaBare l) j

/-- Symmetry $\eta^{(l+1)}_{j+1}(y) = \eta^{(j+1)}_{l+1}(y)$ for an arbitrary profile $y$
(consequence of $GM = (GM)^t$ in `etadef`). -/
theorem etaDressed_comm (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l j : ℕ) :
    etaDressed y hy0 hy_sum (l + 1) j = etaDressed y hy0 hy_sum (j + 1) l := by
  have aux : ∀ a b : ℕ, etaDressed y hy0 hy_sum (a + 1) b =
      (-1 / 4) * dressingGM y hy0 hy_sum b a + (1 / 2) * kappaBare (a + 1) (b + 1) := fun a b ↦ by
    rw [etaDressed_def, dressingGM_eq_dressingOp y hy0 hy_sum b a (linearly_bounded_kernelM a)]
    have hc : ∃ C, ∀ k, |(1 / 2 : ℝ) * kernelM (k + 1) (a + 1)| ≤ C * (k + 1) :=
      ⟨1, fun k ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (kernelM_nonneg _ _), one_mul]
        linarith [kernelM_le_two_mul_left k a]⟩
    rw [dressingOp_congr hy0 hy0 hy_sum hy_sum (fun _ ↦ rfl) _ hc (fun k ↦ by
        rw [kernelM_eq_two_mul_kappaBare]; ring) b,
      dressingOp_const_mul y hy0 hy_sum (1 / 2) _ (linearly_bounded_kernelM a) hc b]; ring
  rw [aux l j, aux j l, dressingGM_comm y hy0 hy_sum j l, kappaBare_comm]

/-- Specialization of `etaDressed` to the 1T profile $y_{1T}(z)$. -/
theorem etaDressed_y1T (l j : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) :
    etaDressed (fun k ↦ y1T z (k + 1)) hy0 hy_sum l j = eta1T l (j + 1) z := by
  rw [etaDressed_def, dressingOp_y1T_kappaBare l hz0 hz1 hy0 hy_sum _ j,
    eta1T_eq l (j + 1) hz0 hz1, holeCurrent1T_def]; ring

/-- Infinite-capacity observable $\eta^{(\infty)}_{j+1}(y)$ for an arbitrary profile $y$. -/
noncomputable def etaInfDressed (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (j : ℕ) : ℝ :=
  (-1 / 2) * dressingOp y hy0 hy_sum (fun k ↦ kappaInf (k + 1))
    linearly_bounded_kappaInf j + (1 / 2) * kappaInf (j + 1)

/-- Definitional equality for `BoxBallSystem.etaInfDressed`. -/
lemma etaInfDressed_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (j : ℕ) :
    etaInfDressed y hy0 hy_sum j = (-1 / 2) * dressingOp y hy0 hy_sum
      (fun k ↦ kappaInf (k + 1)) linearly_bounded_kappaInf j + (1 / 2) * kappaInf (j + 1) := by rfl

/-- Series identity $\eta^{(\infty)}_{j+1}(y) = \sum_{k=0}^\infty \min(j+1, k+1) y_k
(G\kappa)_{k}$. -/
theorem etaInfDressed_eq_tsum_min (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (j : ℕ) :
    etaInfDressed y hy0 hy_sum j = ∑' k : ℕ, ((min (j + 1) (k + 1) : ℕ) : ℝ) * y k *
      dressingOp y hy0 hy_sum (fun m ↦ kappaInf (m + 1)) linearly_bounded_kappaInf k :=
  etaGen_eq_tsum_min y hy0 hy_sum _ linearly_bounded_kappaInf j

/-- Mean ball current $\eta^{(l)}_\infty(y) = \sum_{k=0}^\infty (k+1) y_k (G\kappa^{(l)})_k$ for
a general nonnegative profile $y$. -/
noncomputable def ballCurrentDressed (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l : ℕ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * y k *
    dressingOp y hy0 hy_sum (fun m ↦ kappaBare l (m + 1)) (linearly_bounded_kappaBare l) k

/-- Definitional equality for `BoxBallSystem.ballCurrentDressed`. -/
lemma ballCurrentDressed_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l : ℕ) :
    ballCurrentDressed y hy0 hy_sum l = ∑' k : ℕ, ((k : ℝ) + 1) * y k *
      dressingOp y hy0 hy_sum (fun m ↦ kappaBare l (m + 1))
        (linearly_bounded_kappaBare l) k := by rfl

@[simp, grind =] lemma ballCurrentDressed_zero (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    ballCurrentDressed y hy0 hy_sum 0 = 0 := by
  have h0 : ∃ C, ∀ k : ℕ, |(0 : ℕ → ℝ) k| ≤ C * (k + 1) := ⟨0, fun k ↦ by simp⟩
  rw [ballCurrentDressed_def]
  refine (tsum_congr fun k : ℕ ↦ ?_).trans tsum_zero
  rw [dressingOp_congr hy0 hy0 hy_sum hy_sum (fun _ ↦ rfl) _ h0
    (fun m ↦ kappaBare_zero_left (m + 1)) k, dressingOp_zero, mul_zero]

/-- Limit $\lim_{j \to \infty} \eta^{(l)}_{j+1}(y) = \eta^{(l)}_\infty(y)$ for any profile $y$. -/
theorem tendsto_etaDressed_atTop (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l : ℕ) :
    Tendsto (fun j ↦ etaDressed y hy0 hy_sum l j) atTop
      (𝓝 (ballCurrentDressed y hy0 hy_sum l)) :=
  tendsto_etaGen_atTop y hy0 hy_sum _ (linearly_bounded_kappaBare l)

/-- Specialization of `ballCurrentDressed` to $y_{1T}(z)$ equals $j^{(l)}(z)$. -/
theorem ballCurrentDressed_y1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) :
    ballCurrentDressed (fun k ↦ y1T z (k + 1)) hy0 hy_sum l = ballCurrent1T l z :=
  tendsto_nhds_unique (tendsto_etaDressed_atTop _ hy0 hy_sum l)
    (((tendsto_eta1T_atTop l hz0 hz1).comp (tendsto_add_atTop_nat 1)).congr fun j ↦
      (etaDressed_y1T l j hz0 hz1 hy0 hy_sum).symm)

/-- Ball density $\rho_b(y) = \eta^{(1)}_\infty(y)$ for a general nonnegative profile $y$. -/
noncomputable def ballDensityDressed (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) : ℝ :=
  ballCurrentDressed y hy0 hy_sum 1

/-- Definitional equality for `BoxBallSystem.ballDensityDressed`. -/
lemma ballDensityDressed_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    ballDensityDressed y hy0 hy_sum = ballCurrentDressed y hy0 hy_sum 1 := by rfl

/-- Specialization of `ballDensityDressed` to $y_{1T}(z)$ equals $p(z)$. -/
theorem ballDensityDressed_y1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) :
    ballDensityDressed (fun k ↦ y1T z (k + 1)) hy0 hy_sum = fugacityDensity z := by
  rw [ballDensityDressed_def, ballCurrentDressed_y1T 1 hz0 hz1 hy0 hy_sum,
    ballCurrent1T_one hz1.ne (by linarith)]

/-- Infinite-capacity ball current $\eta^{(\infty)}_\infty(y) = \sum_{k=0}^\infty (k+1) y_k
(G\kappa)_k$ for a general nonnegative profile $y$. -/
noncomputable def ballCurrentInfDressed (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * y k *
    dressingOp y hy0 hy_sum (fun m ↦ kappaInf (m + 1)) linearly_bounded_kappaInf k

/-- Definitional equality for `BoxBallSystem.ballCurrentInfDressed`. -/
lemma ballCurrentInfDressed_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    ballCurrentInfDressed y hy0 hy_sum = ∑' k : ℕ, ((k : ℝ) + 1) * y k *
      dressingOp y hy0 hy_sum (fun m ↦ kappaInf (m + 1)) linearly_bounded_kappaInf k := by rfl

/-- Limit $\lim_{j \to \infty} \eta^{(\infty)}_{j+1}(y) = \eta^{(\infty)}_\infty(y)$ for any $y$. -/
theorem tendsto_etaInfDressed_atTop (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    Tendsto (fun j ↦ etaInfDressed y hy0 hy_sum j) atTop
      (𝓝 (ballCurrentInfDressed y hy0 hy_sum)) :=
  tendsto_etaGen_atTop y hy0 hy_sum _ linearly_bounded_kappaInf

/-- Specialization of `ballCurrentInfDressed` to $y_{1T}(z)$ equals $z / (1 - z)$. -/
theorem ballCurrentInfDressed_y1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) :
    ballCurrentInfDressed (fun k ↦ y1T z (k + 1)) hy0 hy_sum = z / (1 - z) := by
  let C : ℝ := ((1 + z) / (1 - z)) ^ 2
  have hbound : ∀ l k : ℕ, ‖((k : ℝ) + 1) * rho1T z (k + 1) * vel1T l z (k + 1)‖ ≤
      C * (((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) := fun l k ↦ by
    have hr := rho1T_le_y1T hz0 hz1 k; have hv := vel1T_le_linear l hz0 hz1 (k + 1)
    have hr0 := rho1T_nonneg hz0 hz1 (k + 1); have hv0 := vel1T_nonneg l hz0 hz1 (k + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hr0) hv0)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) hv hv0
      (mul_nonneg (by positivity) (y1T_nonneg hz0 hz1 (k + 1)))).trans_eq ?_; push_cast; ring
  have hterm : ∀ k : ℕ, Tendsto (fun l ↦ ((k : ℝ) + 1) * rho1T z (k + 1) * vel1T l z (k + 1))
      atTop (𝓝 (((k : ℝ) + 1) * rho1T z (k + 1) * velInf1T z (k + 1))) :=
    fun k ↦ tendsto_const_nhds.mul (tendsto_vel1T_atTop_left hz0 hz1 (k + 1))
  have htannery := tendsto_tsum_of_dominated_convergence (hy_sum.mul_left C) hterm
    (Eventually.of_forall hbound)
  have hball := (tendsto_ballCurrent1T_atTop hz0 hz1).congr fun l ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using ballCurrent1T_eq_tsum l hz0 hz1
  rw [ballCurrentInfDressed_def, ← tendsto_nhds_unique htannery hball]
  exact tsum_congr fun k : ℕ ↦ by
    rw [dressingOp_y1T_kappaInf hz0 hz1 hy0 hy_sum linearly_bounded_kappaInf k, y1T_def,
      show ((k : ℝ) + 1) * (rho1T z (k + 1) / sigma1T z (k + 1)) *
        (sigma1T z (k + 1) * velInf1T z (k + 1)) = ((k : ℝ) + 1) *
        (rho1T z (k + 1) / sigma1T z (k + 1) * sigma1T z (k + 1)) * velInf1T z (k + 1) by ring,
      div_mul_cancel₀ _ (sigma1T_pos hz0 hz1 (k + 1)).ne']

/-- Limit $\lim_{l \to \infty} j^{(l)}(z) = \eta^{(\infty)}_\infty(y_{1T}(z))$ for $0 \le z < 1$. -/
theorem tendsto_ballCurrentDressed_y1T_atTop {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) :
    Tendsto (fun l ↦ ballCurrentDressed (fun k ↦ y1T z (k + 1)) hy0 hy_sum l) atTop
      (𝓝 (ballCurrentInfDressed (fun k ↦ y1T z (k + 1)) hy0 hy_sum)) := by
  rw [ballCurrentInfDressed_y1T hz0 hz1 hy0 hy_sum]
  exact (tendsto_ballCurrent1T_atTop hz0 hz1).congr fun l ↦
    (ballCurrentDressed_y1T l hz0 hz1 hy0 hy_sum).symm

/-! ### 3. Rank-One Perturbation and Single-Pseudoenergy Partial Derivatives -/

/-- Nonnegativity preservation under single-coordinate update `Function.update y m t`. -/
lemma yUpdate_nonneg {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ k, 0 ≤ Function.update y m t k := fun k ↦ by
  by_cases hkm : k = m
  · subst hkm; simpa using ht
  · simp [hkm, hy0 k]

/-- Summability preservation under single-coordinate update `Function.update y m t`. -/
lemma yUpdate_summable {y : ℕ → ℝ} (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) (t : ℝ) :
    Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * Function.update y m t k := by
  have hc : (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * Function.update y m t k) =
      Function.update (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) m (((m + 1 : ℝ) ^ 2) * t) := by
    ext k; by_cases hkm : k = m <;> simp [hkm]
  rw [hc]; exact hy_sum.update m _

/-- Dressing operator evaluated along the single-coordinate ray `Function.update y m t` (extended
by $0$ for $t < 0$). -/
noncomputable def dressingOpUpdate (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) (t : ℝ) (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (j : ℕ) : ℝ :=
  if ht : 0 ≤ t then
    dressingOp (Function.update y m t) (yUpdate_nonneg hy0 m ht) (yUpdate_summable hy_sum m t)
      o ho j
  else 0

/-- Definitional equality for `BoxBallSystem.dressingOpUpdate`. -/
lemma dressingOpUpdate_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) (t : ℝ) (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (j : ℕ) :
    dressingOpUpdate y hy0 hy_sum m t o ho j = if ht : 0 ≤ t then
      dressingOp (Function.update y m t) (yUpdate_nonneg hy0 m ht) (yUpdate_summable hy_sum m t)
        o ho j else 0 := by rfl

/-- Evaluation of `dressingOpUpdate` at $t \ge 0$. -/
theorem dressingOpUpdate_of_nonneg (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (j : ℕ) :
    dressingOpUpdate y hy0 hy_sum m t o ho j = dressingOp (Function.update y m t)
      (yUpdate_nonneg hy0 m ht) (yUpdate_summable hy_sum m t) o ho j :=
  by rw [dressingOpUpdate_def]; split_ifs; rfl

@[simp, grind =] lemma dressingOpUpdate_self (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (j : ℕ) :
    dressingOpUpdate y hy0 hy_sum m (y m) o ho j = dressingOp y hy0 hy_sum o ho j := by
  rw [dressingOpUpdate_of_nonneg y hy0 hy_sum m (hy0 m)]
  exact dressingOp_congr (yUpdate_nonneg hy0 m (hy0 m)) hy0 (yUpdate_summable hy_sum m (y m)) hy_sum
    (fun k ↦ by by_cases hkm : k = m <;> simp [hkm]) ho ho (fun _ ↦ rfl) j

/-- Evaluation of `dressingOpUpdate` along $t = e^{-\varepsilon}$. -/
theorem dressingOpUpdate_exp (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) (eps : ℝ) (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (j : ℕ) :
    dressingOpUpdate y hy0 hy_sum m (Real.exp (-eps)) o ho j =
      dressingOp (Function.update y m (Real.exp (-eps)))
        (yUpdate_nonneg hy0 m (Real.exp_pos _).le)
        (yUpdate_summable hy_sum m (Real.exp (-eps))) o ho j :=
  dressingOpUpdate_of_nonneg y hy0 hy_sum m (Real.exp_pos _).le o ho j

/-- Exact rank-one Woodbury perturbation identity for `dressingOp` under a single-coordinate
update $y' = \mathrm{update}(y, m, t)$ with $t \ge 0$. -/
theorem dressingOp_update_sub_eq (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (j : ℕ) :
    dressingOp (Function.update y m t) (yUpdate_nonneg hy0 m ht) (yUpdate_summable hy_sum m t)
        o ho j - dressingOp y hy0 hy_sum o ho j =
      -(t - y m) * dressingGM y hy0 hy_sum j m * dressingOp (Function.update y m t)
        (yUpdate_nonneg hy0 m ht) (yUpdate_summable hy_sum m t) o ho m := by
  let y' := Function.update y m t
  let u := dressingOp y hy0 hy_sum o ho
  let u' := dressingOp y' (yUpdate_nonneg hy0 m ht) (yUpdate_summable hy_sum m t) o ho
  let d : ℕ → ℝ := fun k ↦ u' k - u k
  rcases dressingOp_linearly_bounded y hy0 hy_sum o ho with ⟨C, hC⟩
  rcases dressingOp_linearly_bounded y' (yUpdate_nonneg hy0 m ht)
    (yUpdate_summable hy_sum m t) o ho with ⟨C', hC'⟩
  rcases linearly_bounded_kernelM m with ⟨Cm, hCm⟩
  let c : ℝ := -(t - y m) * u' m
  have hrhs_bd : ∃ Cr, ∀ k, |c * kernelM (k + 1) (m + 1)| ≤ Cr * (k + 1) :=
    ⟨|c| * Cm, fun k ↦ by
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hCm k) (abs_nonneg c)⟩
  have hd_eq := dressingOp_left_inv y hy0 hy_sum (fun k ↦ c * kernelM (k + 1) (m + 1)) hrhs_bd d
    ⟨C' + C, fun k ↦ (abs_sub _ _).trans (by linarith [hC' k, hC k])⟩ (fun i ↦ by
      have h1 := dressingOp_add_kernelM_tsum y hy0 hy_sum o ho i
      have h2 := dressingOp_add_kernelM_tsum y' (yUpdate_nonneg hy0 m ht)
        (yUpdate_summable hy_sum m t) o ho i
      have hsu := summable_kernelM_mul_linearly_bounded y hy0 hy_sum u ⟨C, hC⟩ i
      have hsu' := summable_kernelM_mul_linearly_bounded y hy0 hy_sum u' ⟨C', hC'⟩ i
      have hsp : (∑' k, kernelM (i + 1) (k + 1) * y' k * u' k) =
          (∑' k, kernelM (i + 1) (k + 1) * y k * u' k) + kernelM (i + 1) (m + 1) * (t - y m) *
            u' m := by
        rw [← (hsu'.hasSum.add (hasSum_ite_eq m _)).tsum_eq]
        exact tsum_congr fun k ↦ by
          by_cases hkm : k = m
          · subst hkm; simp [y']; ring
          · simp [y', hkm]
      have hsub : (∑' k, kernelM (i + 1) (k + 1) * y k * d k) =
          (∑' k, kernelM (i + 1) (k + 1) * y k * u' k) -
            (∑' k, kernelM (i + 1) (k + 1) * y k * u k) :=
        (tsum_congr fun k ↦ by dsimp only [d]; ring).trans (hsu'.tsum_sub hsu)
      rw [hsp] at h2; rw [hsub]; dsimp only [d, c]; linarith) j
  rw [show d j = u' j - u j from rfl] at hd_eq
  rw [hd_eq, dressingOp_const_mul y hy0 hy_sum c _ ⟨Cm, hCm⟩ hrhs_bd j,
    ← dressingGM_eq_dressingOp y hy0 hy_sum j m ⟨Cm, hCm⟩]; dsimp only [c]; ring

/-- Exact single-parameter derivative $\partial (G o)_j / \partial y_m = -(GM)_{j,m} (G o)_m$
along `Function.update y m t` at $t = y_m$ whenever $y_m > 0$. -/
theorem hasDerivAt_dressingOp_update (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) (hym : 0 < y m) (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (j : ℕ) :
    HasDerivAt (fun t ↦ dressingOpUpdate y hy0 hy_sum m t o ho j)
      (-dressingGM y hy0 hy_sum j m * dressingOp y hy0 hy_sum o ho m) (y m) := by
  let u := dressingOp y hy0 hy_sum o ho
  let Gjm := dressingGM y hy0 hy_sum j m; let Gmm := dressingGM y hy0 hy_sum m m
  let r := min (y m) (1 / (2 * (|Gmm| + 1)))
  have hr : 0 < r := lt_min hym (by positivity)
  have hsub : HasDerivAt (fun t : ℝ ↦ t - y m) 1 (y m) := (hasDerivAt_id (y m)).sub_const (y m)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + (t - y m) * Gmm) Gmm (y m) := by
    simpa using (hsub.mul_const Gmm).const_add 1
  have hdiv : HasDerivAt (fun t : ℝ ↦ u m / (1 + (t - y m) * Gmm)) (-u m * Gmm) (y m) := by
    simpa using (hasDerivAt_const (y m) (u m)).fun_div hden (by simp)
  have hf : HasDerivAt (fun t ↦ u j - (t - y m) * Gjm * (u m / (1 + (t - y m) * Gmm)))
      (-Gjm * u m) (y m) := by
    simpa [neg_mul] using (hasDerivAt_const (y m) (u j)).fun_sub ((hsub.mul_const Gjm).fun_mul hdiv)
  refine hf.congr_of_eventuallyEq (Eventually.mono (Metric.ball_mem_nhds (y m) hr) fun t ht ↦ ?_)
  rw [Real.dist_eq] at ht
  have ht_pos : 0 ≤ t := by
    linarith [(abs_lt.1 (ht.trans_le (min_le_left _ _))).1]
  have h2 : |(t - y m) * Gmm| ≤ 1 / 2 := by
    rw [abs_mul]
    have hlt := ht.trans_le (min_le_right _ _)
    have : |Gmm| ≤ |Gmm| + 1 := by linarith
    have hne : |Gmm| + 1 ≠ 0 := by positivity
    exact (mul_le_mul hlt.le this (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have hden_ne : 1 + (t - y m) * Gmm ≠ 0 := by linarith [(abs_le.1 h2).1]
  have hm_eq := dressingOp_update_sub_eq y hy0 hy_sum m ht_pos o ho m
  have hj_eq := dressingOp_update_sub_eq y hy0 hy_sum m ht_pos o ho j
  have hu_m : dressingOp (Function.update y m t) (yUpdate_nonneg hy0 m ht_pos)
      (yUpdate_summable hy_sum m t) o ho m = u m / (1 + (t - y m) * Gmm) := by
    rw [eq_div_iff hden_ne]; dsimp only [Gmm, u]; linarith
  dsimp only
  rw [dressingOpUpdate_of_nonneg y hy0 hy_sum m ht_pos]
  dsimp only [Gjm, u]; rw [hu_m] at hj_eq; linarith

/-- Exact single-pseudoenergy partial derivative (`df1` in general form):
$\partial (G o)_j / \partial \bar{\epsilon}_m = (GM)_{j,m} y_m (G o)_m$ at
$\bar{\epsilon}_m = -\ln y_m$ whenever $y_m > 0$. -/
theorem hasDerivAt_dressingOp_pseudoEnergy (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) (hym : 0 < y m) (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (j : ℕ) :
    HasDerivAt
      (fun eps ↦ dressingOp (Function.update y m (Real.exp (-eps)))
        (yUpdate_nonneg hy0 m (Real.exp_pos _).le)
        (yUpdate_summable hy_sum m (Real.exp (-eps))) o ho j)
      (dressingGM y hy0 hy_sum j m * y m * dressingOp y hy0 hy_sum o ho m)
      (-Real.log (y m)) := by
  have hexp : HasDerivAt (fun eps : ℝ ↦ Real.exp (-eps)) (-y m) (-Real.log (y m)) := by
    simpa [Real.exp_log hym] using (hasDerivAt_id (-Real.log (y m))).fun_neg.exp
  have hd := hasDerivAt_dressingOp_update y hy0 hy_sum m hym o ho j
  rw [show y m = Real.exp (-(-Real.log (y m))) by rw [neg_neg, Real.exp_log hym]] at hd
  have hcomp := (hd.comp (-Real.log (y m)) hexp).congr_of_eventuallyEq (Eventually.of_forall
    fun eps ↦ (dressingOpUpdate_exp y hy0 hy_sum m eps o ho j).symm)
  convert hcomp using 1; ring

/-- Exact single-pseudoenergy partial derivative of the dressing matrix entry $G_{j,k}$ (`df1`). -/
theorem hasDerivAt_dressingMatrixEntry_pseudoEnergy (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (m : ℕ) (hym : 0 < y m) (j k : ℕ) :
    HasDerivAt
      (fun eps ↦ dressingMatrixEntry (Function.update y m (Real.exp (-eps)))
        (yUpdate_nonneg hy0 m (Real.exp_pos _).le)
        (yUpdate_summable hy_sum m (Real.exp (-eps))) j k)
      (dressingGM y hy0 hy_sum j m * y m * dressingMatrixEntry y hy0 hy_sum m k)
      (-Real.log (y m)) := by
  have hej : ∃ C, ∀ r : ℕ, |if r = k then (1 : ℝ) else 0| ≤ C * (r + 1) :=
    ⟨1, fun r ↦ by split_ifs <;> simp; linarith⟩
  have h := hasDerivAt_dressingOp_pseudoEnergy y hy0 hy_sum m hym (fun r ↦ if r = k then 1 else 0)
    hej j
  rw [dressingMatrixEntry_def]
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun eps ↦ by
    dsimp only; rw [dressingMatrixEntry_def])

/-- Specialization of `df1` to the 1T profile $y_{1T}(z)$:
$\partial G_{j,k}/\partial \bar{\epsilon}_{i+1} = 2\rho_{i+1} v^{(j+1)}_{i+1} G_{i,k}$. -/
theorem hasDerivAt_dressingMatrixEntry_y1T_pseudoEnergy {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i j k : ℕ) :
    HasDerivAt
      (fun eps ↦ dressingMatrixEntry
        (Function.update (fun r ↦ y1T z (r + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg hy0 i (Real.exp_pos _).le)
        (yUpdate_summable hy_sum i (Real.exp (-eps))) j k)
      (2 * rho1T z (i + 1) * vel1T (j + 1) z (i + 1) *
        dressingMatrixEntry (fun r ↦ y1T z (r + 1)) hy0 hy_sum i k)
      (pseudoEnergy1T z (i + 1)) := by
  have h := hasDerivAt_dressingMatrixEntry_pseudoEnergy (fun r ↦ y1T z (r + 1)) hy0 hy_sum i
    (y1T_pos hz (Nat.succ_pos i)) j k
  rw [← pseudoEnergy1T_def, dressingGM_comm, dressingGM_y1T hz.1.le hz.2 hy0 hy_sum i j] at h
  convert h using 1; rw [y1T_def]
  have hs := (sigma1T_pos hz.1.le hz.2 (i + 1)).ne'; field_simp

/-- Normal-mode partial derivative (`elem0`):
$\partial \sigma_{i+1} / \partial y_{j+1} = -2\sigma_{j+1}^2 v^{(i+1)}_{j+1}$. -/
theorem hasDerivAt_sigmaDressed_y1T_update {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
    (ho : ∃ C, ∀ k : ℕ, |(1 : ℝ)| ≤ C * (k + 1)) (i j : ℕ) :
    HasDerivAt
      (fun t ↦ dressingOpUpdate (fun k ↦ y1T z (k + 1)) hy0 hy_sum j t (fun _ ↦ 1) ho i)
      (-2 * sigma1T z (j + 1) ^ 2 * vel1T (i + 1) z (j + 1)) (y1T z (j + 1)) := by
  have h := hasDerivAt_dressingOp_update (fun k ↦ y1T z (k + 1)) hy0 hy_sum j
    (y1T_pos hz (Nat.succ_pos j)) (fun _ ↦ 1) ho i
  rw [dressingGM_comm, dressingGM_y1T hz.1.le hz.2 hy0 hy_sum j i,
    dressingOp_y1T_one hz.1.le hz.2 hy0 hy_sum ho j] at h
  convert h using 1; ring

/-- Matrix form of `elem0`: $\partial \sigma_{i+1} / \partial y_{j+1} = -(GM)_{i,j}\sigma_{j+1}$. -/
theorem hasDerivAt_sigmaDressed_y1T_update_gm {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
    (ho : ∃ C, ∀ k : ℕ, |(1 : ℝ)| ≤ C * (k + 1)) (i j : ℕ) :
    HasDerivAt
      (fun t ↦ dressingOpUpdate (fun k ↦ y1T z (k + 1)) hy0 hy_sum j t (fun _ ↦ 1) ho i)
      (-dressingGM (fun k ↦ y1T z (k + 1)) hy0 hy_sum i j * sigma1T z (j + 1))
      (y1T z (j + 1)) := by
  have h := hasDerivAt_sigmaDressed_y1T_update hz hy0 hy_sum ho i j
  rw [dressingGM_comm, dressingGM_y1T hz.1.le hz.2 hy0 hy_sum j i]; convert h using 1; ring

/-- Flux-Jacobian normal-mode partial derivative (`elem`):
$\partial (\sigma_{i+1} v^{(l)}_{i+1}) / \partial y_{j+1} =
-2\sigma_{j+1}^2 v^{(i+1)}_{j+1} v^{(l)}_{j+1}$. -/
theorem hasDerivAt_holeCurrentDressed_y1T_update (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
    (ho : ∃ C, ∀ k, |kappaBare l (k + 1)| ≤ C * (k + 1)) (i j : ℕ) :
    HasDerivAt
      (fun t ↦ dressingOpUpdate (fun k ↦ y1T z (k + 1)) hy0 hy_sum j t
        (fun k ↦ kappaBare l (k + 1)) ho i)
      (-2 * sigma1T z (j + 1) ^ 2 * vel1T (i + 1) z (j + 1) * vel1T l z (j + 1))
      (y1T z (j + 1)) := by
  have h := hasDerivAt_dressingOp_update (fun k ↦ y1T z (k + 1)) hy0 hy_sum j
    (y1T_pos hz (Nat.succ_pos j)) (fun k ↦ kappaBare l (k + 1)) ho i
  rw [dressingGM_comm, dressingGM_y1T hz.1.le hz.2 hy0 hy_sum j i,
    dressingOp_y1T_kappaBare l hz.1.le hz.2 hy0 hy_sum ho j] at h
  convert h using 1; ring

/-- Matrix form of `elem`:
$\partial (\sigma_{i+1} v^{(l)}_{i+1}) / \partial y_{j+1} =
-(GM)_{i,j}\sigma_{j+1} v^{(l)}_{j+1}$. -/
theorem hasDerivAt_holeCurrentDressed_y1T_update_gm (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
    (ho : ∃ C, ∀ k, |kappaBare l (k + 1)| ≤ C * (k + 1)) (i j : ℕ) :
    HasDerivAt
      (fun t ↦ dressingOpUpdate (fun k ↦ y1T z (k + 1)) hy0 hy_sum j t
        (fun k ↦ kappaBare l (k + 1)) ho i)
      (-dressingGM (fun k ↦ y1T z (k + 1)) hy0 hy_sum i j *
        (sigma1T z (j + 1) * vel1T l z (j + 1))) (y1T z (j + 1)) := by
  have h := hasDerivAt_holeCurrentDressed_y1T_update l hz hy0 hy_sum ho i j
  rw [dressingGM_comm, dressingGM_y1T hz.1.le hz.2 hy0 hy_sum j i]; convert h using 1; ring

/-- Infinite-capacity `elem` derivative:
$\partial (\sigma_{i+1} v_{i+1}) / \partial y_{j+1} = -2\sigma_{j+1}^2 v^{(i+1)}_{j+1} v_{j+1}$. -/
theorem hasDerivAt_holeCurrentInfDressed_y1T_update {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
    (ho : ∃ C, ∀ k, |kappaInf (k + 1)| ≤ C * (k + 1)) (i j : ℕ) :
    HasDerivAt
      (fun t ↦ dressingOpUpdate (fun k ↦ y1T z (k + 1)) hy0 hy_sum j t
        (fun k ↦ kappaInf (k + 1)) ho i)
      (-2 * sigma1T z (j + 1) ^ 2 * vel1T (i + 1) z (j + 1) * velInf1T z (j + 1))
      (y1T z (j + 1)) := by
  have h := hasDerivAt_dressingOp_update (fun k ↦ y1T z (k + 1)) hy0 hy_sum j
    (y1T_pos hz (Nat.succ_pos j)) (fun k ↦ kappaInf (k + 1)) ho i
  rw [dressingGM_comm, dressingGM_y1T hz.1.le hz.2 hy0 hy_sum j i,
    dressingOp_y1T_kappaInf hz.1.le hz.2 hy0 hy_sum ho j] at h
  convert h using 1; ring

/-- Single-pseudoenergy derivative of $\eta^{(l)}_{j+1}$ (equation after (460)):
$\partial \eta^{(l)}_{j+1} / \partial \bar{\epsilon}_{i+1} =
-\rho_{i+1}\sigma_{i+1} v^{(j+1)}_{i+1} v^{(l)}_{i+1}$. -/
theorem hasDerivAt_eta_pseudoEnergy (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i j : ℕ) :
    HasDerivAt
      (fun eps ↦ etaDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg hy0 i (Real.exp_pos _).le)
        (yUpdate_summable hy_sum i (Real.exp (-eps))) l j)
      (-rho1T z (i + 1) * sigma1T z (i + 1) * vel1T (j + 1) z (i + 1) * vel1T l z (i + 1))
      (pseudoEnergy1T z (i + 1)) := by
  have h := hasDerivAt_dressingOp_pseudoEnergy (fun k ↦ y1T z (k + 1)) hy0 hy_sum i
    (y1T_pos hz (Nat.succ_pos i)) (fun k ↦ kappaBare l (k + 1)) (linearly_bounded_kappaBare l) j
  rw [← pseudoEnergy1T_def, dressingGM_comm, dressingGM_y1T hz.1.le hz.2 hy0 hy_sum i j,
    dressingOp_y1T_kappaBare l hz.1.le hz.2 hy0 hy_sum _ i] at h
  refine ((h.const_mul (-1 / 2 : ℝ)).add_const
    ((1 / 2 : ℝ) * kappaBare l (j + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun eps ↦ (etaDressed_def _ _ _ l j).symm) |>.congr_deriv ?_
  rw [y1T_def]; have hs := (sigma1T_pos hz.1.le hz.2 (i + 1)).ne'; field_simp

/-- Infinite-capacity derivative $\partial \eta^{(\infty)}_{j+1} / \partial \bar{\epsilon}_{i+1} =
-\rho_{i+1}\sigma_{i+1} v^{(j+1)}_{i+1} v_{i+1}$. -/
theorem hasDerivAt_etaInf_pseudoEnergy {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i j : ℕ) :
    HasDerivAt
      (fun eps ↦ etaInfDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg hy0 i (Real.exp_pos _).le)
        (yUpdate_summable hy_sum i (Real.exp (-eps))) j)
      (-rho1T z (i + 1) * sigma1T z (i + 1) * vel1T (j + 1) z (i + 1) * velInf1T z (i + 1))
      (pseudoEnergy1T z (i + 1)) := by
  have h := hasDerivAt_dressingOp_pseudoEnergy (fun k ↦ y1T z (k + 1)) hy0 hy_sum i
    (y1T_pos hz (Nat.succ_pos i)) (fun k ↦ kappaInf (k + 1)) linearly_bounded_kappaInf j
  rw [← pseudoEnergy1T_def, dressingGM_comm, dressingGM_y1T hz.1.le hz.2 hy0 hy_sum i j,
    dressingOp_y1T_kappaInf hz.1.le hz.2 hy0 hy_sum _ i] at h
  refine ((h.const_mul (-1 / 2 : ℝ)).add_const
    ((1 / 2 : ℝ) * kappaInf (j + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun eps ↦ (etaInfDressed_def _ _ _ j).symm) |>.congr_deriv ?_
  rw [y1T_def]; have hs := (sigma1T_pos hz.1.le hz.2 (i + 1)).ne'; field_simp

private lemma hasDerivAt_ballCurrent_aux {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1))
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (i : ℕ) (val ui : ℝ)
    (hval : (∑' k : ℕ, ((k : ℝ) + 1) * y1T z (k + 1) *
      dressingOp (fun r ↦ y1T z (r + 1)) hy0 hy_sum o ho k) = val)
    (hui : dressingOp (fun r ↦ y1T z (r + 1)) hy0 hy_sum o ho i = ui) :
    HasDerivAt
      (fun eps ↦ ∑' k : ℕ, ((k : ℝ) + 1) * Function.update (fun r ↦ y1T z (r + 1)) i
        (Real.exp (-eps)) k * dressingOp (Function.update (fun r ↦ y1T z (r + 1)) i
        (Real.exp (-eps))) (yUpdate_nonneg hy0 i (Real.exp_pos _).le)
        (yUpdate_summable hy_sum i (Real.exp (-eps))) o ho k)
      (-rho1T z (i + 1) * velInf1T z (i + 1) * ui) (pseudoEnergy1T z (i + 1)) := by
  let y := fun r ↦ y1T z (r + 1)
  have hupdate_eq : ∀ {t : ℝ} (ht : 0 ≤ t),
      (∑' k : ℕ, ((k : ℝ) + 1) * Function.update y i t k *
        dressingOp (Function.update y i t) (yUpdate_nonneg hy0 i ht)
          (yUpdate_summable hy_sum i t) o ho k) =
        val + (t - y i) * (sigma1T z (i + 1) * velInf1T z (i + 1)) *
          dressingOp (Function.update y i t) (yUpdate_nonneg hy0 i ht)
            (yUpdate_summable hy_sum i t) o ho i := fun {t} ht ↦ by
    let y' := Function.update y i t
    have h1 := tendsto_etaGen_atTop y' (yUpdate_nonneg hy0 i ht) (yUpdate_summable hy_sum i t) o ho
    have hlim0 := tendsto_etaGen_atTop y hy0 hy_sum o ho
    rw [hval] at hlim0
    have h2 : Tendsto (fun j ↦ ((-1 / 2) * dressingOp y hy0 hy_sum o ho j + (1 / 2) * o j) +
        (t - y i) * (sigma1T z (i + 1) * vel1T (j + 1) z (i + 1)) *
          dressingOp y' (yUpdate_nonneg hy0 i ht) (yUpdate_summable hy_sum i t) o ho i) atTop
        (𝓝 (val + (t - y i) * (sigma1T z (i + 1) * velInf1T z (i + 1)) *
          dressingOp y' (yUpdate_nonneg hy0 i ht) (yUpdate_summable hy_sum i t) o ho i)) :=
      hlim0.add ((tendsto_const_nhds.mul (tendsto_const_nhds.mul
        ((tendsto_vel1T_atTop_left hz.1.le hz.2 (i + 1)).comp
          (tendsto_add_atTop_nat 1)))).mul tendsto_const_nhds)
    exact tendsto_nhds_unique h1 (h2.congr fun j ↦ by
      have hsub := dressingOp_update_sub_eq y hy0 hy_sum i ht o ho j
      rw [dressingGM_comm, dressingGM_y1T hz.1.le hz.2 hy0 hy_sum i j] at hsub
      linarith)
  have hexp : HasDerivAt (fun eps : ℝ ↦ Real.exp (-eps)) (-y i) (pseudoEnergy1T z (i + 1)) := by
    simpa [y, exp_neg_pseudoEnergy1T hz (Nat.succ_pos i)] using
      (hasDerivAt_id (pseudoEnergy1T z (i + 1))).fun_neg.exp
  have hu : HasDerivAt (fun eps ↦ dressingOp (Function.update y i (Real.exp (-eps)))
      (yUpdate_nonneg hy0 i (Real.exp_pos _).le)
      (yUpdate_summable hy_sum i (Real.exp (-eps))) o ho i)
      (dressingGM y hy0 hy_sum i i * y i * ui) (pseudoEnergy1T z (i + 1)) := by
    have h0 := hasDerivAt_dressingOp_pseudoEnergy y hy0 hy_sum i
      (y1T_pos hz (Nat.succ_pos i)) o ho i
    rwa [← pseudoEnergy1T_def, hui] at h0
  have htot := (((hexp.sub_const (y i)).mul_const
    (sigma1T z (i + 1) * velInf1T z (i + 1))).fun_mul hu).const_add val
  have hval0 : Real.exp (-pseudoEnergy1T z (i + 1)) - y i = 0 := by
    rw [exp_neg_pseudoEnergy1T hz (Nat.succ_pos i), sub_self]
  have hval_u : dressingOp (Function.update y i (Real.exp (-pseudoEnergy1T z (i + 1))))
      (yUpdate_nonneg hy0 i (Real.exp_pos _).le)
      (yUpdate_summable hy_sum i (Real.exp (-pseudoEnergy1T z (i + 1)))) o ho i = ui := by
    rw [← hui]
    exact dressingOp_congr (yUpdate_nonneg hy0 i (Real.exp_pos _).le) hy0
      (yUpdate_summable hy_sum i _) hy_sum (fun k ↦ by
        by_cases hki : k = i
        · subst hki; rw [Function.update_self, exp_neg_pseudoEnergy1T hz (Nat.succ_pos _)]
        · simp [hki]) ho ho (fun _ ↦ rfl) i
  rw [hval0, hval_u] at htot
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun eps ↦
    hupdate_eq (Real.exp_pos (-eps)).le)).congr_deriv ?_
  dsimp only [y]; rw [y1T_def]
  have hs := (sigma1T_pos hz.1.le hz.2 (i + 1)).ne'; field_simp; ring

/-- Single-pseudoenergy partial derivative of the ball current (`eq:djbdei`):
$\partial j^{(l)} / \partial \bar{\epsilon}_{i+1} =
-\rho_{i+1} \sigma_{i+1} v^{(\infty)}_{i+1} v^{(l)}_{i+1}$. -/
theorem hasDerivAt_ballCurrent_pseudoEnergy (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i : ℕ) :
    HasDerivAt
      (fun eps ↦ ballCurrentDressed
        (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg hy0 i (Real.exp_pos _).le)
        (yUpdate_summable hy_sum i (Real.exp (-eps))) l)
      (-rho1T z (i + 1) * sigma1T z (i + 1) * velInf1T z (i + 1) * vel1T l z (i + 1))
      (pseudoEnergy1T z (i + 1)) := by
  have h := hasDerivAt_ballCurrent_aux hz hy0 hy_sum (fun k ↦ kappaBare l (k + 1))
    (linearly_bounded_kappaBare l) i (ballCurrent1T l z)
    (sigma1T z (i + 1) * vel1T l z (i + 1))
    (ballCurrentDressed_y1T l hz.1.le hz.2 hy0 hy_sum)
    (dressingOp_y1T_kappaBare l hz.1.le hz.2 hy0 hy_sum _ i)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun eps ↦
    (ballCurrentDressed_def _ _ _ l).symm)).congr_deriv (by ring)

/-- Single-pseudoenergy partial derivative of the ball density (`eq:drbdei`):
$\partial \rho_b / \partial \bar{\epsilon}_{i+1} = -\rho_{i+1} \sigma_{i+1} v^{(\infty)}_{i+1}$. -/
theorem hasDerivAt_ballDensity_pseudoEnergy {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i : ℕ) :
    HasDerivAt
      (fun eps ↦ ballDensityDressed
        (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg hy0 i (Real.exp_pos _).le)
        (yUpdate_summable hy_sum i (Real.exp (-eps))))
      (-rho1T z (i + 1) * sigma1T z (i + 1) * velInf1T z (i + 1))
      (pseudoEnergy1T z (i + 1)) := by
  have h := hasDerivAt_ballCurrent_pseudoEnergy 1 hz hy0 hy_sum i
  rwa [vel1T_one hz.2.ne (by linarith [hz.1]) (Nat.succ_pos i), mul_one] at h

/-- Infinite-capacity ball-current partial derivative (`eq:djbdei` at $l = \infty$):
$\partial j^{(\infty)} / \partial \bar{\epsilon}_{i+1} =
-\rho_{i+1} \sigma_{i+1} (v^{(\infty)}_{i+1})^2$. -/
theorem hasDerivAt_ballCurrentInf_pseudoEnergy {z : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i : ℕ) :
    HasDerivAt
      (fun eps ↦ ballCurrentInfDressed
        (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg hy0 i (Real.exp_pos _).le)
        (yUpdate_summable hy_sum i (Real.exp (-eps))))
      (-rho1T z (i + 1) * sigma1T z (i + 1) * velInf1T z (i + 1) ^ 2)
      (pseudoEnergy1T z (i + 1)) := by
  have h := hasDerivAt_ballCurrent_aux hz hy0 hy_sum (fun k ↦ kappaInf (k + 1))
    linearly_bounded_kappaInf i (z / (1 - z)) (sigma1T z (i + 1) * velInf1T z (i + 1))
    (ballCurrentInfDressed_y1T hz.1.le hz.2 hy0 hy_sum)
    (dressingOp_y1T_kappaInf hz.1.le hz.2 hy0 hy_sum _ i)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun eps ↦
    (ballCurrentInfDressed_def _ _ _).symm)).congr_deriv (by ring)

end BoxBallSystem

end Papers.arxiv_2201_13126
