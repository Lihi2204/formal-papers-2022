module

public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import Papers.arxiv_2205_15033.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Subgradient Method Upper Bounds, Huber Tightness, and Decreasing Stepsizes

Upper convergence guarantees, exact Huber tightness witnesses, and the decreasing-stepsize schedule
for the subgradient method (Algorithm 1 and Algorithm 6) on convex `L`-`QG⁺` functions, formalizing
Section 2.1 and Appendix A.1/A.3 of Baptiste Goujaud, Adrien Taylor, and Aymeric Dieuleveut,
*Optimal first-order methods for convex functions with a quadratic upper bound* (`arXiv:2205.15033`,
math.OC, 2022).

## Main declarations

* `Papers.arxiv_2205_15033.hilbertSubdiff_eq_singleton_of_hasDirectionalDerivAt`,
  `Papers.arxiv_2205_15033.hilbertSubdiff_eq_singleton_of_hasDerivAt`: singleton subdifferential
  characterization for convex functions with directional or scalar derivatives.
* `Papers.arxiv_2205_15033.subgrad_step_infDist_sq_le`,
  `Papers.arxiv_2205_15033.subgrad_sum_sub_le`,
  `Papers.arxiv_2205_15033.subgrad_average_convergence`: Theorem 2.1 (`thm:gd_average`),
  one-step distance contraction and `O(1 / (n + 1))` averaged suboptimality rate for step size
  `1 / L`.
* `Papers.arxiv_2205_15033.subgrad_inf'_iterate_le`,
  `Papers.arxiv_2205_15033.subgrad_min_iterate_le`,
  `Papers.arxiv_2205_15033.subgrad_polyakRuppertAvg_le`: Remark A.1 (`rem:gd_average`),
  best-iterate and Polyak–Ruppert averaging guarantees.
* `Papers.arxiv_2205_15033.scaledHuber`,
  `Papers.arxiv_2205_15033.subgrad_average_tight_scaledHuber`,
  `Papers.arxiv_2205_15033.subgrad_huber_variable_step_lower_bound`: Remark A.2 (`eq:huber`)
  and the variable-step Huber lower bound (`eq:LB_smooth`).
* `Papers.arxiv_2205_15033.decreasingStepU`, `Papers.arxiv_2205_15033.decreasingStepGamma`,
  `Papers.arxiv_2205_15033.decreasingStepGamma_balance`,
  `Papers.arxiv_2205_15033.tendsto_decreasingStepU_div_two_sqrt`,
  `Papers.arxiv_2205_15033.DecreasingStepGDConjecture`: Algorithm 6
  (`alg:gd_decreasing_step_sizes`), step-balancing identity, `u_n ~ 2 √n` asymptotics, and
  Conjecture A.3 (`conj:gd_sqrt`, formulated strictly as a `Prop`).

## Source correspondence

From `core.tex` and `appendix.tex` (`arXiv:2205.15033`):

* Theorem 2.1 (`thm:gd_average`, `core.tex:162-169`, `appendix.tex:14-36`):
  `subgrad_step_infDist_sq_le`, `subgrad_sum_sub_le`, `subgrad_average_convergence`.
* Remark A.1 (`rem:gd_average`, `appendix.tex:38-45`): `subgrad_inf'_iterate_le`,
  `subgrad_min_iterate_le`, `subgrad_polyakRuppertAvg_le`.
* Remark A.2 (`eq:huber`, `appendix.tex:47-63`): `scaledHuber`,
  `subgrad_average_tight_scaledHuber`.
* Equation (5) (`eq:LB_smooth`, `core.tex:207-210`, `appendix.tex:170`):
  `subgrad_huber_variable_step_lower_bound`.
* Algorithm 6 (`alg:gd_decreasing_step_sizes`, `appendix.tex:181-206`) & Conjecture A.3
  (`conj:gd_sqrt`, `appendix.tex:209-224`): `decreasingStepU`, `decreasingStepGamma`,
  `decreasingStepU_eq_one_add_two_sum`, `decreasingStepGamma_balance`,
  `tendsto_decreasingStepU_div_two_sqrt`, `DecreasingStepGDConjecture`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2205_15033

/-! ### Singleton subdifferential from directional and scalar derivatives -/

section SubdiffSingleton

/-- If `f : E → ℝ` is convex on `Set.univ` and admits directional derivative `⟪d, v⟫` along every
direction `v` at `x`, then `Optimization.hilbertSubdiff f x = {d}`. -/
theorem hilbertSubdiff_eq_singleton_of_hasDirectionalDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x d : E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hd : ∀ v : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪d, v⟫ 0) :
    Optimization.hilbertSubdiff f x = {d} := by
  ext g
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hg
    have hperp : ∀ v : E, ⟪d - g, v⟫ = 0 := fun v ↦ by
      have hmin : IsLocalMin (fun t : ℝ ↦ f (x + t • v) - ⟪g, x + t • v⟫) 0 := by
        refine IsMinOn.isLocalMin (s := Set.univ) (fun t _ ↦ ?_) Filter.univ_mem
        change f (x + (0 : ℝ) • v) - ⟪g, x + (0 : ℝ) • v⟫ ≤ f (x + t • v) - ⟪g, x + t • v⟫
        have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg (x + t • v)
        simp only [add_sub_cancel_left, zero_smul, add_zero, inner_add_right,
          real_inner_smul_right] at hsub ⊢
        linarith
      have hlin : HasDerivAt (fun t : ℝ ↦ ⟪g, x + t • v⟫) ⟪g, v⟫ 0 := by
        have hfun : (fun t : ℝ ↦ ⟪g, x + t • v⟫) = fun t : ℝ ↦ ⟪g, x⟫ + t * ⟪g, v⟫ := by
          ext t
          rw [inner_add_right, real_inner_smul_right]
        rw [hfun]
        simpa using (hasDerivAt_const (0 : ℝ) ⟪g, x⟫).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const ⟪g, v⟫)
      have hzero := hmin.hasDerivAt_eq_zero ((hd v).sub hlin)
      rw [inner_sub_left]
      exact hzero
    have hnorm : ‖d - g‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hperp (d - g)
    have hsub0 : d - g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact (sub_eq_zero.mp hsub0).symm
  · rintro rfl
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    set v : E := y - x
    have hslope :
        Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + (0 + t) • v) - f (x + (0 : ℝ) • v)))
          (𝓝[>] 0) (𝓝 ⟪g, v⟫) :=
      (hd v).tendsto_slope_zero_right
    have hle :
        ∀ᶠ t in 𝓝[>] (0 : ℝ),
          t⁻¹ • (f (x + (0 + t) • v) - f (x + (0 : ℝ) • v)) ≤ f y - f x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
      have hcomb : x + t • v = (1 - t) • x + t • y := by
        simp only [v, smul_sub, sub_smul, one_smul]
        abel
      have hconv := hf_conv.2 (mem_univ x) (mem_univ y)
        (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
      rw [← hcomb] at hconv
      simp only [smul_eq_mul] at hconv
      rw [← div_eq_inv_mul, div_le_iff₀ ht.1]
      linarith
    have hlim : ⟪g, v⟫ ≤ f y - f x := le_of_tendsto hslope hle
    linarith

/-- On `ℝ`, if `f` is convex on `Set.univ` and has derivative `d` at `x`, then
`Optimization.hilbertSubdiff f x = {d}`. -/
theorem hilbertSubdiff_eq_singleton_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hd : HasDerivAt f d x) :
    Optimization.hilbertSubdiff f x = {d} := by
  refine hilbertSubdiff_eq_singleton_of_hasDirectionalDerivAt hf_conv fun v ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ x + t * v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const v)
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t * v)) (d * v) 0 := by
    have hd' : HasDerivAt f d (x + 0 * v) := by simpa using hd
    simpa [Function.comp_def] using hd'.comp 0 hline
  simpa [smul_eq_mul, RCLike.inner_apply, mul_comm] using hcomp

end SubdiffSingleton

/-! ### Theorem 2.1 and Remark A.1: Subgradient method with step size `1 / L` -/

section SubgradAverage

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step squared-distance contraction for Algorithm 1 with step size `γ = 1 / L` on an
`L`-`QG⁺` function (`appendix.tex:19-27`). -/
theorem subgrad_step_infDist_sq_le {L : ℝ} {f : E → ℝ} {x g xStar : E} (hL : 0 < L)
    (hf : IsQuadUpperBounded L f) (hxStar : xStar ∈ minimizerSet f)
    (hg : g ∈ Optimization.hilbertSubdiff f x) :
    (Metric.infDist (x - (1 / L) • g) (minimizerSet f)) ^ 2 ≤
      (Metric.infDist x (minimizerSet f)) ^ 2 - (2 / L) * (f x - f xStar) := by
  have hfx_nn : 0 ≤ f x - f xStar := sub_nonneg.mpr (le_of_mem_minimizerSet hxStar x)
  set A : ℝ :=
    (Metric.infDist (x - (1 / L) • g) (minimizerSet f)) ^ 2 + (2 / L) * (f x - f xStar)
  have hA_nn : 0 ≤ A := add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hfx_nn)
  have hbound : ∀ z ∈ minimizerSet f, Real.sqrt A ≤ dist x z := fun z hz ↦ by
    have hfz : f z = f xStar := eq_of_mem_minimizerSet hz hxStar
    have hineq := hf.subgrad_ineq hL hz hg
    rw [hfz] at hineq
    have hsub_eq : (x - (1 / L) • g) - z = (x - z) - (1 / L) • g := by abel
    have hnorm_sq : ‖(x - (1 / L) • g) - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - (2 / L) * (f x - f xStar) := by
      rw [hsub_eq, norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow]
      have hinner : ⟪x - z, g⟫ = -⟪g, z - x⟫ := by
        rw [real_inner_comm, ← inner_neg_right, neg_sub]
      rw [hinner]
      have hLne : L ≠ 0 := hL.ne'
      have hc1 : (1 / L) ^ 2 * ‖g‖ ^ 2 = (2 / L) * ((1 / (2 * L)) * ‖g‖ ^ 2) := by
        field_simp [hLne]
      have hc2 : 2 * (1 / L * -⟪g, z - x⟫) = -(2 / L) * ⟪g, z - x⟫ := by ring
      have hmul : (2 / L) * (f x + ⟪g, z - x⟫ + (1 / (2 * L)) * ‖g‖ ^ 2) ≤ (2 / L) * f xStar :=
        mul_le_mul_of_nonneg_left hineq (by positivity)
      linarith
    have hd_next : Metric.infDist (x - (1 / L) • g) (minimizerSet f) ≤ ‖(x - (1 / L) • g) - z‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x - (1 / L) • g) hz
    have hd_next_sq :
        (Metric.infDist (x - (1 / L) • g) (minimizerSet f)) ^ 2 ≤ ‖(x - (1 / L) • g) - z‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hd_next 2
    have hA_le : A ≤ (dist x z) ^ 2 := by
      rw [dist_eq_norm]
      linarith
    calc Real.sqrt A
        ≤ Real.sqrt ((dist x z) ^ 2) := Real.sqrt_le_sqrt hA_le
      _ = dist x z := Real.sqrt_sq dist_nonneg
  have hsqrt_le : Real.sqrt A ≤ Metric.infDist x (minimizerSet f) :=
    (Metric.le_infDist ⟨xStar, hxStar⟩).mpr hbound
  have hsq : A ≤ (Metric.infDist x (minimizerSet f)) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg A) hsqrt_le 2
    rwa [Real.sq_sqrt hA_nn] at h
  linarith

/-- Summed convergence bound for Algorithm 1 with constant step size `1 / L` (`appendix.tex:31`). -/
theorem subgrad_sum_sub_le {L : ℝ} {f : E → ℝ} {x g : ℕ → E} {xStar : E} {n : ℕ} (hL : 0 < L)
    (hf : IsQuadUpperBounded L f) (hxStar : xStar ∈ minimizerSet f)
    (htraj : IsSubgradTraj f (fun _ ↦ 1 / L) x g n) :
    ∑ k ∈ Finset.range (n + 1), (f (x k) - f xStar) ≤
      (L / 2) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by
  have htele :
      ∑ k ∈ Finset.range n, (f (x k) - f xStar) ≤
        (L / 2) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 -
          (L / 2) * (Metric.infDist (x n) (minimizerSet f)) ^ 2 := by
    have hstep : ∀ k ∈ Finset.range n,
        f (x k) - f xStar ≤
          (L / 2) * (Metric.infDist (x k) (minimizerSet f)) ^ 2 -
            (L / 2) * (Metric.infDist (x (k + 1)) (minimizerSet f)) ^ 2 := fun k hk ↦ by
      have hk_lt : k < n := Finset.mem_range.mp hk
      have ⟨hsub, hupd⟩ := isSubgradTraj_iff.mp htraj
      have hdesc := subgrad_step_infDist_sq_le hL hf hxStar (hsub k hk_lt)
      rw [← hupd k hk_lt] at hdesc
      have hmul := mul_le_mul_of_nonneg_left hdesc (by positivity : 0 ≤ L / 2)
      have hcancel : (L / 2) * ((2 / L) * (f (x k) - f xStar)) = f (x k) - f xStar := by
        field_simp [hL.ne']
      linarith
    calc ∑ k ∈ Finset.range n, (f (x k) - f xStar)
        ≤ ∑ k ∈ Finset.range n,
            ((L / 2) * (Metric.infDist (x k) (minimizerSet f)) ^ 2 -
              (L / 2) * (Metric.infDist (x (k + 1)) (minimizerSet f)) ^ 2) :=
          Finset.sum_le_sum hstep
      _ = (L / 2) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 -
            (L / 2) * (Metric.infDist (x n) (minimizerSet f)) ^ 2 := by
          have h := Finset.sum_range_sub'
            (fun k ↦ (L / 2) * (Metric.infDist (x k) (minimizerSet f)) ^ 2) n
          exact h
  have hlast : f (x n) - f xStar ≤ (L / 2) * (Metric.infDist (x n) (minimizerSet f)) ^ 2 :=
    hf.sub_le_infDist_sq (x n) hxStar
  rw [Finset.sum_range_succ]
  linarith

/-- **Theorem 2.1** (`thm:gd_average`, Eq. (2)): applying Algorithm 1 with constant step size
`γ = 1 / L` to an `L`-`QG⁺` function satisfies
`(1 / (n + 1)) ∑_{k=0}^n (f (x k) - f_⋆) ≤ (L / 2) * (1 / (n + 1)) * d(x_0, 𝒳_⋆) ^ 2`. -/
theorem subgrad_average_convergence {L : ℝ} {f : E → ℝ} {x g : ℕ → E} {xStar : E} {n : ℕ}
    (hL : 0 < L) (hf : IsQuadUpperBounded L f) (hxStar : xStar ∈ minimizerSet f)
    (htraj : IsSubgradTraj f (fun _ ↦ 1 / L) x g n) :
    (1 / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1), (f (x k) - f xStar) ≤
      (L / 2) * (1 / (n + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by
  have hsum := subgrad_sum_sub_le hL hf hxStar htraj
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (n + 1 : ℝ))
  linarith

/-- **Remark A.1** (`rem:gd_average`, `Finset.inf'` form): the minimum objective value over
`0 ≤ k ≤ n` satisfies `min_{0 ≤ k ≤ n} f(x_k) - f_⋆ ≤ (L / 2) * (1 / (n + 1)) * d(x_0, 𝒳_⋆) ^ 2`. -/
theorem subgrad_inf'_iterate_le {L : ℝ} {f : E → ℝ} {x g : ℕ → E} {xStar : E} {n : ℕ} (hL : 0 < L)
    (hf : IsQuadUpperBounded L f) (hxStar : xStar ∈ minimizerSet f)
    (htraj : IsSubgradTraj f (fun _ ↦ 1 / L) x g n) :
    (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ f (x k)) - f xStar ≤
      (L / 2) * (1 / (n + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by
  set m : ℝ := (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ f (x k))
  have hle_sum :
      (n + 1 : ℝ) * (m - f xStar) ≤ ∑ k ∈ Finset.range (n + 1), (f (x k) - f xStar) := by
    have hconst : (n + 1 : ℝ) * (m - f xStar) = ∑ _k ∈ Finset.range (n + 1), (m - f xStar) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst]
    exact Finset.sum_le_sum fun k hk ↦ sub_le_sub_right (Finset.inf'_le (fun j ↦ f (x j)) hk) _
  have havg := subgrad_average_convergence hL hf hxStar htraj
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle_sum (by positivity : 0 ≤ 1 / (n + 1 : ℝ))
  have hcancel : (1 / (n + 1 : ℝ)) * ((n + 1 : ℝ) * (m - f xStar)) = m - f xStar := by
    field_simp [hn_pos.ne']
  linarith

/-- **Remark A.1** (`rem:gd_average`, existential form): there exists `k ≤ n` with
`f (x k) - f xStar ≤ (L / 2) * (1 / (n + 1)) * d(x_0, 𝒳_⋆) ^ 2`. -/
theorem subgrad_min_iterate_le {L : ℝ} {f : E → ℝ} {x g : ℕ → E} {xStar : E} {n : ℕ} (hL : 0 < L)
    (hf : IsQuadUpperBounded L f) (hxStar : xStar ∈ minimizerSet f)
    (htraj : IsSubgradTraj f (fun _ ↦ 1 / L) x g n) :
    ∃ k ≤ n, f (x k) - f xStar ≤
      (L / 2) * (1 / (n + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one (fun j ↦ f (x j))
  refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem), ?_⟩
  rw [← hk_eq]
  exact subgrad_inf'_iterate_le hL hf hxStar htraj

/-- **Remark A.1** (`rem:gd_average`, Polyak–Ruppert averaging): when `f` is convex on `Set.univ`,
the Polyak–Ruppert average `polyakRuppertAvg x n` achieves the same `O(1 / (n + 1))` guarantee. -/
theorem subgrad_polyakRuppertAvg_le {L : ℝ} {f : E → ℝ} {x g : ℕ → E} {xStar : E} {n : ℕ}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f) (hf : IsQuadUpperBounded L f)
    (hxStar : xStar ∈ minimizerSet f) (htraj : IsSubgradTraj f (fun _ ↦ 1 / L) x g n) :
    f (polyakRuppertAvg x n) - f xStar ≤
      (L / 2) * (1 / (n + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hw_sum : ∑ _k ∈ Finset.range (n + 1), (n + 1 : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hjensen := hf_conv.map_sum_le (t := Finset.range (n + 1))
    (w := fun _ ↦ (n + 1 : ℝ)⁻¹) (p := x) (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ mem_univ _)
  have havg_eq :
      ∑ k ∈ Finset.range (n + 1), ((n + 1 : ℝ)⁻¹) • x k = polyakRuppertAvg x n := by
    rw [polyakRuppertAvg_def, Finset.smul_sum]
  rw [havg_eq] at hjensen
  have hrhs_eq :
      (∑ k ∈ Finset.range (n + 1), ((n + 1 : ℝ)⁻¹) • f (x k)) - f xStar =
        (1 / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1), (f (x k) - f xStar) := by
    simp only [smul_eq_mul, one_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    field_simp [hn_pos.ne']
  have havg := subgrad_average_convergence hL hf hxStar htraj
  linarith

end SubgradAverage

/-! ### Remark A.2 and Equation (5): Scaled Huber function tightness and lower bound -/

section ScaledHuber

/-- The `L`-scaled Huber function `x ↦ L * Optimization.huber 1 x` (`eq:huber`, `appendix.tex:53`):
equals `(L / 2) * x ^ 2` for `|x| ≤ 1` and `L * |x| - L / 2` for `1 ≤ |x|`. -/
noncomputable def scaledHuber (L : ℝ) (x : ℝ) : ℝ :=
  L * Optimization.huber 1 x

/-- Definitional unfolding of `scaledHuber`. -/
theorem scaledHuber_def (L x : ℝ) : scaledHuber L x = L * Optimization.huber 1 x := by
  rfl

/-- `scaledHuber L 0 = 0`. -/
@[simp]
theorem scaledHuber_zero (L : ℝ) : scaledHuber L 0 = 0 := by
  simp [scaledHuber_def]

/-- Quadratic-regime formula for `scaledHuber L` when `|x| ≤ 1`. -/
theorem scaledHuber_of_abs_le {L x : ℝ} (hx : |x| ≤ 1) :
    scaledHuber L x = (L / 2) * x ^ 2 := by
  rw [scaledHuber_def, Optimization.huber_of_abs_le hx]
  ring

/-- Linear-regime formula for `scaledHuber L` when `1 ≤ |x|`. -/
theorem scaledHuber_of_one_le_abs {L x : ℝ} (hx : 1 ≤ |x|) :
    scaledHuber L x = L * |x| - L / 2 := by
  rcases hx.eq_or_lt with hEq | hlt
  · rw [scaledHuber_of_abs_le hEq.symm.le, ← sq_abs, ← hEq]
    ring
  · rw [scaledHuber_def, Optimization.huber_of_lt_abs hlt]
    ring

/-- Global nonnegativity of `scaledHuber L` for `0 ≤ L`. -/
theorem scaledHuber_nonneg {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : 0 ≤ scaledHuber L x :=
  mul_nonneg hL (Optimization.huber_nonneg zero_le_one x)

/-- Convexity of `scaledHuber L` for `0 ≤ L`. -/
theorem convexOn_scaledHuber {L : ℝ} (hL : 0 ≤ L) : ConvexOn ℝ Set.univ (scaledHuber L) := by
  change ConvexOn ℝ Set.univ (fun x ↦ L * Optimization.huber 1 x)
  exact (Optimization.convexOn_huber zero_le_one).smul hL

/-- Everywhere differentiability of `scaledHuber L` with derivative
`L * Optimization.huberDeriv 1 x`. -/
theorem hasDerivAt_scaledHuber (L x : ℝ) :
    HasDerivAt (scaledHuber L) (L * Optimization.huberDeriv 1 x) x := by
  change HasDerivAt (fun y ↦ L * Optimization.huber 1 y) (L * Optimization.huberDeriv 1 x) x
  exact (Optimization.hasDerivAt_huber zero_le_one x).const_mul L

/-- `L`-smoothness of `scaledHuber L` for `0 ≤ L`. -/
theorem hasLipschitzGrad_scaledHuber {L : ℝ} (hL : 0 ≤ L) :
    TauCeti.HasLipschitzGrad L (scaledHuber L) (fun x ↦ L * Optimization.huberDeriv 1 x) := by
  have h1 := Optimization.hasLipschitzGrad_huber zero_le_one
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (hasDerivAt_scaledHuber L x).hasFDerivAt.congr_fderiv ?_
    ext
    simp
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL]
    have hlip := h1.lipschitz x y
    rw [one_mul, Real.norm_eq_abs] at hlip
    exact mul_le_mul_of_nonneg_left hlip hL

/-- For `0 < L`, the unique global minimizer of `scaledHuber L` is `0`. -/
theorem minimizerSet_scaledHuber {L : ℝ} (hL : 0 < L) :
    minimizerSet (scaledHuber L) = {0} := by
  ext x
  simp only [mem_minimizerSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have h0 := hx 0
    rw [scaledHuber_zero] at h0
    by_contra hx0
    have hpos : 0 < scaledHuber L x := by
      by_cases hle : |x| ≤ 1
      · rw [scaledHuber_of_abs_le hle]
        have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        positivity
      · rw [scaledHuber_of_one_le_abs (le_of_not_ge hle)]
        have hgt : 1 < |x| := lt_of_not_ge hle
        nlinarith
    linarith
  · rintro rfl y
    rw [scaledHuber_zero]
    exact scaledHuber_nonneg hL.le y

/-- For `0 < L`, `scaledHuber L` belongs to `QG⁺(L)`. -/
theorem isQuadUpperBounded_scaledHuber {L : ℝ} (hL : 0 < L) :
    IsQuadUpperBounded L (scaledHuber L) :=
  isQuadUpperBounded_of_hasLipschitzGrad hL.le (hasLipschitzGrad_scaledHuber hL.le)
    ⟨0, by simp [minimizerSet_scaledHuber hL]⟩

/-- Subdifferential of `scaledHuber L` for `0 ≤ L` is `{L * Optimization.huberDeriv 1 x}`. -/
theorem hilbertSubdiff_scaledHuber {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    Optimization.hilbertSubdiff (scaledHuber L) x = {L * Optimization.huberDeriv 1 x} :=
  hilbertSubdiff_eq_singleton_of_hasDerivAt (convexOn_scaledHuber hL) (hasDerivAt_scaledHuber L x)

/-- On the ray `1 ≤ x`, for `0 < L`, `Optimization.hilbertSubdiff (scaledHuber L) x = {L}`. -/
theorem hilbertSubdiff_scaledHuber_of_one_le {L x : ℝ} (hL : 0 < L) (hx : 1 ≤ x) :
    Optimization.hilbertSubdiff (scaledHuber L) x = {L} := by
  rw [hilbertSubdiff_scaledHuber hL.le x, Optimization.huberDeriv_of_le zero_le_one hx, mul_one]

/-- **Remark A.2** (`appendix.tex:47-63`): starting at `x 0 = n + 1`, every subgradient trajectory
with constant step size `1 / L` on `scaledHuber L` satisfies `x k = n + 1 - k` for `k ≤ n` and
attains exact equality in Theorem 2.1 (`subgrad_sum_sub_le`). -/
theorem subgrad_average_tight_scaledHuber {L : ℝ} {n : ℕ} {x g : ℕ → ℝ} (hL : 0 < L)
    (hx0 : x 0 = (n : ℝ) + 1) (htraj : IsSubgradTraj (scaledHuber L) (fun _ ↦ 1 / L) x g n) :
    (∀ k ≤ n, x k = (n : ℝ) + 1 - (k : ℝ)) ∧
      ∑ k ∈ Finset.range (n + 1), (scaledHuber L (x k) - scaledHuber L 0) =
        (L / 2) * (Metric.infDist (x 0) (minimizerSet (scaledHuber L))) ^ 2 := by
  have hiter : ∀ k ≤ n, x k = (n : ℝ) + 1 - (k : ℝ) := fun k ↦ by
    induction k with
    | zero =>
      intro _
      simp [hx0]
    | succ k ih =>
      intro hkn
      have hk_lt : k < n := Nat.lt_of_succ_le hkn
      have hxk : x k = (n : ℝ) + 1 - (k : ℝ) := ih hk_lt.le
      have hxk_ge : 1 ≤ x k := by
        rw [hxk]
        have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_lt.le
        linarith
      have ⟨hsub, hupd⟩ := isSubgradTraj_iff.mp htraj
      have hgk : g k = L := by
        have hmem := hsub k hk_lt
        rw [hilbertSubdiff_scaledHuber_of_one_le hL hxk_ge, Set.mem_singleton_iff] at hmem
        exact hmem
      rw [hupd k hk_lt, hxk, hgk, smul_eq_mul, one_div_mul_cancel hL.ne']
      push_cast
      ring
  refine ⟨hiter, ?_⟩
  have hdist : Metric.infDist (x 0) (minimizerSet (scaledHuber L)) = (n : ℝ) + 1 := by
    rw [minimizerSet_scaledHuber hL, Metric.infDist_singleton, Real.dist_eq, sub_zero, hx0,
      abs_of_nonneg (by positivity)]
  rw [hdist]
  have hsum_terms :
      ∑ k ∈ Finset.range (n + 1), (scaledHuber L (x k) - scaledHuber L 0) =
        ∑ k ∈ Finset.range (n + 1), (L * ((n : ℝ) + 1 - (k : ℝ)) - L / 2) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hxk : x k = (n : ℝ) + 1 - (k : ℝ) := hiter k hk_le
    have hxk_ge : 1 ≤ x k := by
      rw [hxk]
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_le
      linarith
    have habs : |x k| = x k := abs_of_nonneg (by linarith)
    rw [scaledHuber_zero, sub_zero, scaledHuber_of_one_le_abs (habs.symm ▸ hxk_ge), habs, hxk]
  rw [hsum_terms]
  have hsum_id : ∑ k ∈ Finset.range (n + 1), (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have hnat := Finset.sum_range_id (n + 1)
    have hcast :
        (∑ k ∈ Finset.range (n + 1), (k : ℝ)) = ((∑ k ∈ Finset.range (n + 1), k : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hnat]
    have hdiv : ((n + 1) * n / 2 : ℕ) * 2 = (n + 1) * n :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
    have hdivR : (((n + 1) * n / 2 : ℕ) : ℝ) * 2 = ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast hdiv
    simp only [Nat.add_sub_cancel]
    push_cast at hdivR
    linarith
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), (L * ((n : ℝ) + 1 - (k : ℝ)) - L / 2) =
        ∑ k ∈ Finset.range (n + 1), (L * ((n : ℝ) + 1) - L / 2) -
          L * ∑ k ∈ Finset.range (n + 1), (k : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_id]
  push_cast
  ring

/-- **Variable-step Huber lower bound** (`eq:LB_smooth`, `core.tex:207-210`, `appendix.tex:170`):
for `0 < L` and nonnegative step sizes `γ_0, …, γ_{n-1}`, starting at
`x₀ = 1 + 2 ∑_{k=0}^{n-1} L γ_k` yields `1 ≤ d(x₀, 𝒳_⋆)` and exact equality
`f(x_n) - f_⋆ = (L / 2) * (1 / (1 + 2 ∑_{k=0}^{n-1} L γ_k)) * d(x₀, 𝒳_⋆) ^ 2`. -/
theorem subgrad_huber_variable_step_lower_bound {L : ℝ} {n : ℕ} {γ x g : ℕ → ℝ} (hL : 0 < L)
    (hγ : ∀ k < n, 0 ≤ γ k) (hx0 : x 0 = 1 + 2 * ∑ k ∈ Finset.range n, L * γ k)
    (htraj : IsSubgradTraj (scaledHuber L) γ x g n) :
    1 ≤ Metric.infDist (x 0) (minimizerSet (scaledHuber L)) ∧
      scaledHuber L (x n) - scaledHuber L 0 =
        (L / 2) * (1 / (1 + 2 * ∑ k ∈ Finset.range n, L * γ k)) *
          (Metric.infDist (x 0) (minimizerSet (scaledHuber L))) ^ 2 := by
  set S : ℝ := ∑ k ∈ Finset.range n, L * γ k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k hk ↦
    mul_nonneg hL.le (hγ k (Finset.mem_range.mp hk))
  have hiter : ∀ k ≤ n, x k = 1 + 2 * S - ∑ j ∈ Finset.range k, L * γ j := fun k ↦ by
    induction k with
    | zero =>
      intro _
      simp [hx0, S]
    | succ k ih =>
      intro hkn
      have hk_lt : k < n := Nat.lt_of_succ_le hkn
      have hxk := ih hk_lt.le
      have hpart_le : ∑ j ∈ Finset.range k, L * γ j ≤ S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_lt.le) fun j hj _ ↦
          mul_nonneg hL.le (hγ j (Finset.mem_range.mp hj))
      have hxk_ge : 1 ≤ x k := by linarith
      have ⟨hsub, hupd⟩ := isSubgradTraj_iff.mp htraj
      have hgk : g k = L := by
        have hmem := hsub k hk_lt
        rw [hilbertSubdiff_scaledHuber_of_one_le hL hxk_ge, Set.mem_singleton_iff] at hmem
        exact hmem
      rw [hupd k hk_lt, hxk, hgk, smul_eq_mul, Finset.sum_range_succ]
      ring
  have hdist : Metric.infDist (x 0) (minimizerSet (scaledHuber L)) = 1 + 2 * S := by
    rw [minimizerSet_scaledHuber hL, Metric.infDist_singleton, Real.dist_eq, sub_zero, hx0,
      abs_of_nonneg (by linarith)]
  refine ⟨by linarith, ?_⟩
  have hxn : x n = 1 + S := by
    have h := hiter n le_rfl
    linarith
  have hxn_ge : 1 ≤ x n := by linarith
  have habs_xn : |x n| = x n := abs_of_nonneg (by linarith)
  rw [hdist, scaledHuber_zero, sub_zero, scaledHuber_of_one_le_abs (habs_xn.symm ▸ hxn_ge),
    habs_xn, hxn]
  have hden : 1 + 2 * S ≠ 0 := by linarith
  field_simp [hden]
  ring

end ScaledHuber

/-! ### Algorithm 6: Decreasing step-size schedule and Conjecture A.3 -/

section DecreasingStepsize

/-- Auxiliary sequence `(u_k)_{k ≥ 0}` of Algorithm 6 (`alg:gd_decreasing_step_sizes`,
`appendix.tex:187-190`): `u_0 = 1` and `u_{k+1} = u_k / 2 + √((u_k / 2) ^ 2 + 2)`. -/
noncomputable def decreasingStepU : ℕ → ℝ
  | 0 => 1
  | k + 1 => decreasingStepU k / 2 + Real.sqrt ((decreasingStepU k / 2) ^ 2 + 2)

/-- Definitional unfolding of `decreasingStepU`. -/
theorem decreasingStepU_def (k : ℕ) :
    decreasingStepU k =
      match k with
      | 0 => 1
      | m + 1 => decreasingStepU m / 2 + Real.sqrt ((decreasingStepU m / 2) ^ 2 + 2) := by
  cases k <;> rfl

/-- Base value `decreasingStepU 0 = 1`. -/
@[simp]
theorem decreasingStepU_zero : decreasingStepU 0 = 1 := by
  rfl

/-- Recurrence relation for `decreasingStepU (k + 1)`. -/
theorem decreasingStepU_succ (k : ℕ) :
    decreasingStepU (k + 1) =
      decreasingStepU k / 2 + Real.sqrt ((decreasingStepU k / 2) ^ 2 + 2) := by
  rfl

/-- Explicit value `decreasingStepU 1 = 2`. -/
theorem decreasingStepU_one : decreasingStepU 1 = 2 := by
  rw [decreasingStepU_succ, decreasingStepU_zero]
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 2) = 3 / 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 + 2 = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Lower bound `1 ≤ decreasingStepU k` for every `k : ℕ`. -/
theorem decreasingStepU_ge_one (k : ℕ) : 1 ≤ decreasingStepU k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [decreasingStepU_succ]
    have hsqrt : 1 ≤ Real.sqrt ((decreasingStepU k / 2) ^ 2 + 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith

/-- Strict positivity `0 < decreasingStepU k` for every `k : ℕ`. -/
theorem decreasingStepU_pos (k : ℕ) : 0 < decreasingStepU k :=
  lt_of_lt_of_le one_pos (decreasingStepU_ge_one k)

/-- Fundamental step identity `u_{k+1} - u_k = 2 / u_{k+1}`. -/
theorem decreasingStepU_sub_prev (k : ℕ) :
    decreasingStepU (k + 1) - decreasingStepU k = 2 / decreasingStepU (k + 1) := by
  have hpos : 0 < decreasingStepU (k + 1) := decreasingStepU_pos (k + 1)
  have hsq :
      (decreasingStepU (k + 1) - decreasingStepU k / 2) ^ 2 = (decreasingStepU k / 2) ^ 2 + 2 := by
    rw [decreasingStepU_succ, add_sub_cancel_left]
    exact Real.sq_sqrt (by positivity)
  have hprod : decreasingStepU (k + 1) * (decreasingStepU (k + 1) - decreasingStepU k) = 2 := by
    linarith
  exact eq_div_of_mul_eq hpos.ne' (by linarith)

/-- Squared-difference identity `u_{k+1} ^ 2 - u_k ^ 2 = 4 - 4 / u_{k+1} ^ 2`. -/
theorem decreasingStepU_sq_sub_prev (k : ℕ) :
    decreasingStepU (k + 1) ^ 2 - decreasingStepU k ^ 2 = 4 - 4 / decreasingStepU (k + 1) ^ 2 := by
  have hsub := decreasingStepU_sub_prev k
  have hpos : 0 < decreasingStepU (k + 1) := decreasingStepU_pos (k + 1)
  have hu : decreasingStepU k = decreasingStepU (k + 1) - 2 / decreasingStepU (k + 1) := by
    linarith
  rw [hu]
  field_simp [hpos.ne']
  ring

/-- Upper quadratic bound `u_n ^ 2 ≤ 4 * n + 1` for every `n : ℕ`. -/
theorem decreasingStepU_sq_le (n : ℕ) : decreasingStepU n ^ 2 ≤ 4 * (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hdiff := decreasingStepU_sq_sub_prev k
    have hpos : 0 ≤ 4 / decreasingStepU (k + 1) ^ 2 := by positivity
    push_cast
    linarith

/-- Coarse lower quadratic bound `3 * n + 1 ≤ u_n ^ 2` for every `n : ℕ`. -/
theorem decreasingStepU_sq_ge_three_mul (n : ℕ) : 3 * (n : ℝ) + 1 ≤ decreasingStepU n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hdiff := decreasingStepU_sq_sub_prev k
    have hu_ge_two : 2 ≤ decreasingStepU (k + 1) := by
      have hsub := decreasingStepU_sub_prev k
      have hk_ge : 1 ≤ decreasingStepU k := decreasingStepU_ge_one k
      have hpos : 0 < decreasingStepU (k + 1) := decreasingStepU_pos (k + 1)
      have hprod : decreasingStepU (k + 1) * (decreasingStepU (k + 1) - decreasingStepU k) = 2 := by
        have := (eq_div_iff hpos.ne').mp hsub
        linarith
      nlinarith
    have hinv_le : 4 / decreasingStepU (k + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    push_cast
    linarith

/-- Sharp lower quadratic bound `4 * n + 1 - 4 * √n ≤ u_n ^ 2` for every `n : ℕ`. -/
theorem decreasingStepU_sq_ge_four_mul_sub (n : ℕ) :
    4 * (n : ℝ) + 1 - 4 * Real.sqrt n ≤ decreasingStepU n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hdiff := decreasingStepU_sq_sub_prev k
    have hcoarse : 3 * ((k + 1 : ℕ) : ℝ) + 1 ≤ decreasingStepU (k + 1) ^ 2 :=
      decreasingStepU_sq_ge_three_mul (k + 1)
    have hsqrt_le : Real.sqrt (k + 1 : ℕ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt (k + 1 : ℕ)
          ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ((k + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
    have hsqrt_mono : Real.sqrt k ≤ Real.sqrt (k + 1 : ℕ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hsum_pos : 0 < Real.sqrt (k + 1 : ℕ) + Real.sqrt k := by
      have h1 : 0 < Real.sqrt (k + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      linarith [Real.sqrt_nonneg k]
    have hsum_le : Real.sqrt (k + 1 : ℕ) + Real.sqrt k ≤ decreasingStepU (k + 1) ^ 2 := by
      linarith
    have hconj :
        (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) * (Real.sqrt (k + 1 : ℕ) + Real.sqrt k) = 1 := by
      have hsq1 : Real.sqrt (k + 1 : ℕ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      nlinarith
    have hrec_le : 1 / decreasingStepU (k + 1) ^ 2 ≤ Real.sqrt (k + 1 : ℕ) - Real.sqrt k := by
      have h1 : 1 / decreasingStepU (k + 1) ^ 2 ≤ 1 / (Real.sqrt (k + 1 : ℕ) + Real.sqrt k) :=
        one_div_le_one_div_of_le hsum_pos hsum_le
      have h2 : 1 / (Real.sqrt (k + 1 : ℕ) + Real.sqrt k) =
          Real.sqrt (k + 1 : ℕ) - Real.sqrt k :=
        (div_eq_iff hsum_pos.ne').mpr hconj.symm
      linarith
    have h4 : 4 / decreasingStepU (k + 1) ^ 2 ≤ 4 * (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) := by
      have : 4 / decreasingStepU (k + 1) ^ 2 = 4 * (1 / decreasingStepU (k + 1) ^ 2) := by ring
      linarith
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at h4 ⊢
    linarith

/-- Step-size schedule `γ_k = 1 / (L * u_{k+1})` of Algorithm 6 (`alg:gd_decreasing_step_sizes`). -/
noncomputable def decreasingStepGamma (L : ℝ) (k : ℕ) : ℝ :=
  1 / (L * decreasingStepU (k + 1))

/-- Definitional unfolding of `decreasingStepGamma`. -/
theorem decreasingStepGamma_def (L : ℝ) (k : ℕ) :
    decreasingStepGamma L k = 1 / (L * decreasingStepU (k + 1)) := by
  rfl

/-- Strict positivity of `decreasingStepGamma L k` for `0 < L`. -/
theorem decreasingStepGamma_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < decreasingStepGamma L k := by
  rw [decreasingStepGamma_def]
  have hu := decreasingStepU_pos (k + 1)
  positivity

/-- Exact identity `u_n = 1 + 2 ∑_{k=0}^{n-1} L γ_k` for Algorithm 6 (`appendix.tex:203`). -/
theorem decreasingStepU_eq_one_add_two_sum {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    decreasingStepU n = 1 + 2 * ∑ k ∈ Finset.range n, L * decreasingStepGamma L k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, decreasingStepGamma_def]
    have hu := decreasingStepU_pos (k + 1)
    have hterm : L * (1 / (L * decreasingStepU (k + 1))) = 1 / decreasingStepU (k + 1) := by
      field_simp [hL, hu.ne']
    rw [hterm]
    have hsub := decreasingStepU_sub_prev k
    have h2 : 2 * (1 / decreasingStepU (k + 1)) = 2 / decreasingStepU (k + 1) := by ring
    linarith

/-- Balancing identity of Algorithm 6 (`appendix.tex:203`): for `L ≠ 0` and `1 ≤ n`,
`1 / (1 + 2 ∑_{k=0}^{n-1} L γ_k) = L γ_{n-1}`. -/
theorem decreasingStepGamma_balance {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    1 / (1 + 2 * ∑ k ∈ Finset.range n, L * decreasingStepGamma L k) =
      L * decreasingStepGamma L (n - 1) := by
  rw [← decreasingStepU_eq_one_add_two_sum hL n, decreasingStepGamma_def, Nat.sub_add_cancel hn]
  have hu := decreasingStepU_pos n
  field_simp [hL, hu.ne']

/-- Asymptotic equivalence `u_n ~ 2 √n` (`appendix.tex:205,222`):
`decreasingStepU n / (2 * Real.sqrt n) → 1` as `n → ∞`. -/
theorem tendsto_decreasingStepU_div_two_sqrt :
    Tendsto (fun n : ℕ ↦ decreasingStepU n / (2 * Real.sqrt n)) atTop (𝓝 1) := by
  have hsq_tendsto :
      Tendsto (fun n : ℕ ↦ (decreasingStepU n / (2 * Real.sqrt n)) ^ 2) atTop (𝓝 1) := by
    have hinv_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (4 * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul (1 / 4 : ℝ)
      simp only [mul_zero] at h2
      refine h2.congr fun n ↦ ?_
      ring
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ by
          have hb : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
          calc b ≤ max b 0 := le_max_left b 0
            _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
            _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hb⟩)
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt_top
    have hlo : Tendsto (fun n : ℕ ↦ 1 + 1 / (4 * (n : ℝ)) - 1 / Real.sqrt n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.add hinv_nat).sub hinv_sqrt)
    have hhi : Tendsto (fun n : ℕ ↦ 1 + 1 / (4 * (n : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hsq_n : (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        ring
      rw [div_pow, hsq_n, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
      have hlower := decreasingStepU_sq_ge_four_mul_sub n
      have halg : (1 + 1 / (4 * (n : ℝ)) - 1 / Real.sqrt n) * (4 * (n : ℝ)) =
          4 * (n : ℝ) + 1 - 4 * Real.sqrt n := by
        have hsq' : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hn_pos.ne', hsqrt_pos.ne']
        nlinarith
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsq_n : (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        ring
      rw [div_pow, hsq_n, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
      have hupper := decreasingStepU_sq_le n
      have halg : (1 + 1 / (4 * (n : ℝ))) * (4 * (n : ℝ)) = 4 * (n : ℝ) + 1 := by
        field_simp [hn_pos.ne']
      linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq_tendsto
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ decreasingStepU n / (2 * Real.sqrt n) :=
    div_nonneg (decreasingStepU_pos n).le (by positivity)
  exact Real.sqrt_sq hnn

/-- **Conjecture A.3** (`conj:gd_sqrt`, `appendix.tex:209-224`): Algorithm 6
(`alg:gd_decreasing_step_sizes`) achieves last-iterate suboptimality
`f (x n) - f xStar ≤ (L / (2 * u_n)) * d(x_0, 𝒳_⋆) ^ 2` on every `L`-`QG⁺` convex function
`f : ℝ^d → ℝ`. Formulated strictly as a `Prop` predicate (not an axiom). -/
def DecreasingStepGDConjecture : Prop :=
  ∀ (d : ℕ) (L : ℝ), 0 < L →
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      ConvexOn ℝ Set.univ f → IsQuadUpperBounded L f →
      ∀ (x g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ),
        IsSubgradTraj f (decreasingStepGamma L) x g n →
        ∀ xStar ∈ minimizerSet f,
          f (x n) - f xStar ≤
            (L / (2 * decreasingStepU n)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2

/-- Definitional unfolding of `DecreasingStepGDConjecture`. -/
theorem decreasingStepGDConjecture_def :
    DecreasingStepGDConjecture =
      (∀ (d : ℕ) (L : ℝ), 0 < L →
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
          ConvexOn ℝ Set.univ f → IsQuadUpperBounded L f →
          ∀ (x g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ),
            IsSubgradTraj f (decreasingStepGamma L) x g n →
            ∀ xStar ∈ minimizerSet f,
              f (x n) - f xStar ≤
                (L / (2 * decreasingStepU n)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2) := by
  rfl

/-- Unfolding equivalence for `DecreasingStepGDConjecture`. -/
@[simp]
theorem decreasingStepGDConjecture_iff :
    DecreasingStepGDConjecture ↔
      ∀ (d : ℕ) (L : ℝ), 0 < L →
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
          ConvexOn ℝ Set.univ f → IsQuadUpperBounded L f →
          ∀ (x g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ),
            IsSubgradTraj f (decreasingStepGamma L) x g n →
            ∀ xStar ∈ minimizerSet f,
              f (x n) - f xStar ≤
                (L / (2 * decreasingStepU n)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by
  rfl

end DecreasingStepsize

end Papers.arxiv_2205_15033
