module

public import Papers.arxiv_2205_15033.Defs

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Optimization.NonsmoothOptimization.SubgradientLineSearch
import Mathlib.Analysis.Convex.Continuous

/-!
# Optimal Heavy-Ball Methods on `L`-`QG⁺` Convex Functions

Formalization of Section 2.3 and Appendix C of Baptiste Goujaud, Adrien Taylor, and Aymeric
Dieuleveut, *Optimal first-order methods for convex functions with a quadratic upper bound*
(`arXiv:2205.15033`, math.OC, 2022).

## Main declarations

* `Papers.arxiv_2205_15033.isHeavyBallQGTraj_iff_momentum`: equivalence between the weighted
  average update of Algorithm 2 and its heavy-ball momentum recurrence.
* `Papers.arxiv_2205_15033.lyapunovV`, `Papers.arxiv_2205_15033.lyapunovV_succ_le`:
  Lyapunov potential `V_k` and its stepwise decrease under the sufficient optimality condition.
* `Papers.arxiv_2205_15033.main_optimal_guarantee`: sufficient condition for any first-order
  method to achieve the optimal `O(1 / (n + 1))` last-iterate guarantee on `L`-`QG⁺` functions.
* `Papers.arxiv_2205_15033.exists_mem_hilbertSubdiff_inner_eq_zero_of_isExactLineSearchStep`:
  subgradient orthogonality at an exact line-search minimizer of a convex function on a
  finite-dimensional real inner product space.
* `Papers.arxiv_2205_15033.heavyBallQG_optimal_guarantee`,
  `Papers.arxiv_2205_15033.heavyBallLS_optimal_guarantee`: optimal last-iterate convergence
  guarantees for the heavy-ball method and its exact line-search variant.
* `Papers.arxiv_2205_15033.heavyBallQG_linfNormSq_witness`,
  `Papers.arxiv_2205_15033.heavyBallLS_linfNormSq_witness`: active non-vacuity witnesses on
  `linfNormSq 2` in `EuclideanSpace ℝ (Fin 2)` starting at `(1, 1)`.

## Source correspondence

From `core.tex` and `appendix.tex` (`arXiv:2205.15033`):

* Section `\label{subsec:proposed_methods}`, Equation `\label{alg:hb_ogm}` (`core.tex:267`):
  `isHeavyBallQGTraj_iff_momentum`.
* Theorem `\label{thm:main}` (`core.tex:300-312`) and Appendix `\label{apx:main_result}`
  (`appendix.tex:313-350`): `lyapunovV`, `lyapunovV_succ_le`, `main_optimal_guarantee`.
* Corollary `\label{cor:optimal}` (`core.tex:328-332`):
  `exists_mem_hilbertSubdiff_inner_eq_zero_of_isExactLineSearchStep`,
  `heavyBallQG_optimal_guarantee`, `heavyBallLS_optimal_guarantee`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2205_15033

/-! ### Momentum equivalence for the `QG⁺` heavy-ball update -/

section MomentumEquiv

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma heavyBallQG_step_iff_scaled {L : ℝ} {x g : ℕ → E} {k : ℕ} :
    x k = ((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 -
        (1 / (k + 1 : ℝ)) • ∑ i ∈ Finset.range k, (1 / L) • g i ↔
      ((k : ℝ) + 1) • x k = (k : ℝ) • x (k - 1) + x 0 -
        ∑ i ∈ Finset.range k, (1 / L) • g i := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := hk1.ne'
  constructor
  · intro h
    rw [h, smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
    have h1 : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1)) = (k : ℝ) :=
      mul_div_cancel₀ _ hk1_ne
    have h2 : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by
      field_simp [hk1_ne]
    rw [h1, h2, one_smul, one_smul]
  · intro h
    have hinv := congrArg (fun v : E ↦ (1 / ((k : ℝ) + 1)) • v) h
    simp only [smul_smul, smul_sub, smul_add] at hinv
    have h1 : (1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 1 := by field_simp [hk1_ne]
    have h2 : (1 / ((k : ℝ) + 1)) * (k : ℝ) = (k : ℝ) / ((k : ℝ) + 1) := by ring
    rw [h1, one_smul, h2] at hinv
    exact hinv

private lemma heavyBallQG_momentum_iff_scaled {L : ℝ} {x g : ℕ → E} {k : ℕ} :
    x k = x (k - 1) - (1 / (L * (k + 1 : ℝ))) • g (k - 1) +
        (((k : ℝ) - 1) / (k + 1 : ℝ)) • (x (k - 1) - x (k - 2)) ↔
      ((k : ℝ) + 1) • x k = ((k : ℝ) + 1) • x (k - 1) - (1 / L) • g (k - 1) +
        ((k : ℝ) - 1) • (x (k - 1) - x (k - 2)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := hk1.ne'
  have hmul : ((k : ℝ) + 1) * (1 / (L * ((k : ℝ) + 1))) = 1 / L := by
    by_cases hL : L = 0
    · simp [hL]
    · field_simp [hL, hk1_ne]
  have hmul2 : (1 / ((k : ℝ) + 1)) * (1 / L) = 1 / (L * ((k : ℝ) + 1)) := by
    rw [one_div_mul_one_div, mul_comm]
  constructor
  · intro h
    rw [h, smul_add, smul_sub, smul_smul, smul_smul, hmul, mul_div_cancel₀ _ hk1_ne]
  · intro h
    have hinv := congrArg (fun v : E ↦ (1 / ((k : ℝ) + 1)) • v) h
    rw [smul_smul, smul_add, smul_sub, smul_smul, smul_smul, smul_smul] at hinv
    have h1 : (1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 1 := by field_simp [hk1_ne]
    have h2 : (1 / ((k : ℝ) + 1)) * ((k : ℝ) - 1) = ((k : ℝ) - 1) / ((k : ℝ) + 1) := by ring
    rw [h1, one_smul, one_smul, hmul2, h2] at hinv
    exact hinv

/-- Momentum equivalence for the `QG⁺` heavy-ball method: the weighted-average update
`IsHeavyBallQGTraj L f x g n` holds if and only if `g_k ∈ ∂f(x_k)` for `k < n`,
`x_1 = x_0 - (1 / (2 L)) g_0` (when `n ≥ 1`), and
`x_k = x_{k-1} - (1 / (L (k + 1))) g_{k-1} + ((k - 1) / (k + 1)) (x_{k-1} - x_{k-2})`
for all `2 ≤ k ≤ n`. -/
theorem isHeavyBallQGTraj_iff_momentum {L : ℝ} {f : E → ℝ} {x g : ℕ → E} {n : ℕ} :
    IsHeavyBallQGTraj L f x g n ↔
      (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
      (1 ≤ n → x 1 = x 0 - (1 / (2 * L)) • g 0) ∧
      ∀ k, 2 ≤ k → k ≤ n →
        x k = x (k - 1) - (1 / (L * (k + 1 : ℝ))) • g (k - 1) +
          (((k : ℝ) - 1) / (k + 1 : ℝ)) • (x (k - 1) - x (k - 2)) := by
  rw [isHeavyBallQGTraj_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hstep
    refine ⟨fun hn ↦ ?_, fun k hk2 hkn ↦ ?_⟩
    · have h1 := heavyBallQG_step_iff_scaled.mp (hstep 1 le_rfl hn)
      simp only [Nat.cast_one, Nat.sub_self, Finset.range_one, Finset.sum_singleton,
        one_smul] at h1
      have h1' : (2 : ℝ) • x 1 = (2 : ℝ) • x 0 - (1 / L) • g 0 := by
        have h2 : ((1 : ℝ) + 1) = 2 := by norm_num
        rw [h2] at h1
        rw [h1, two_smul]
      have hinv := congrArg (fun v : E ↦ (1 / (2 : ℝ)) • v) h1'
      simp only [smul_sub, smul_smul] at hinv
      have htwo : (1 / (2 : ℝ)) * 2 = 1 := by norm_num
      have h2L : (1 / (2 : ℝ)) * (1 / L) = 1 / (2 * L) := by rw [one_div_mul_one_div]
      rw [htwo, one_smul, one_smul, h2L] at hinv
      exact hinv
    · have hk := heavyBallQG_step_iff_scaled.mp (hstep k (by omega) hkn)
      have hkm1 := heavyBallQG_step_iff_scaled.mp (hstep (k - 1) (by omega) (by omega))
      have hk_ge1 : 1 ≤ k := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hk_ge1
      have hsub2 : k - 1 - 1 = k - 2 := by omega
      have hrange : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_eq, Finset.range_add_one]
      have hsum :
          ∑ i ∈ Finset.range k, (1 / L) • g i =
            (∑ i ∈ Finset.range (k - 1), (1 / L) • g i) + (1 / L) • g (k - 1) := by
        rw [hrange, Finset.sum_insert Finset.notMem_range_self, add_comm]
      rw [hcast, hsub2] at hkm1
      have hkm1' :
          (k : ℝ) • x (k - 1) =
            ((k : ℝ) - 1) • x (k - 2) + x 0 -
              ∑ i ∈ Finset.range (k - 1), (1 / L) • g i := by
        have : ((k : ℝ) - 1 + 1) = (k : ℝ) := by ring
        rwa [this] at hkm1
      rw [heavyBallQG_momentum_iff_scaled]
      rw [hk, hsum]
      have hexp :
          (x 0 - ∑ i ∈ Finset.range (k - 1), (1 / L) • g i) =
            (k : ℝ) • x (k - 1) - ((k : ℝ) - 1) • x (k - 2) := by
        rw [hkm1']
        abel
      have hstep_alg :
          (k : ℝ) • x (k - 1) + x 0 -
              ((∑ i ∈ Finset.range (k - 1), (1 / L) • g i) + (1 / L) • g (k - 1)) =
            (k : ℝ) • x (k - 1) +
              (x 0 - ∑ i ∈ Finset.range (k - 1), (1 / L) • g i) - (1 / L) • g (k - 1) := by
        abel
      rw [hstep_alg, hexp, smul_sub, add_smul, sub_smul, sub_smul, one_smul, one_smul]
      abel
  · rintro ⟨hx1, hmom⟩ k hk1 hkn
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · rw [heavyBallQG_step_iff_scaled]
        have hx1' := hx1 hkn
        simp only [Nat.zero_add, Nat.cast_one, Nat.sub_self, Finset.range_one,
          Finset.sum_singleton, one_smul]
        rw [hx1', smul_sub, smul_smul]
        have h2L : ((1 : ℝ) + 1) * (1 / (2 * L)) = 1 / L := by
          by_cases hL : L = 0
          · simp [hL]
          · field_simp [hL]
            ring
        rw [h2L, add_smul, one_smul]
      · have hprev := heavyBallQG_step_iff_scaled.mp (ih hm_pos (by omega))
        have hstep := heavyBallQG_momentum_iff_scaled.mp (hmom (m + 1) (by omega) hkn)
        have hsub1 : m + 1 - 1 = m := by omega
        have hsub2 : m + 1 - 2 = m - 1 := by omega
        rw [hsub1, hsub2, Nat.cast_add, Nat.cast_one] at hstep
        rw [heavyBallQG_step_iff_scaled]
        rw [Nat.cast_add, Nat.cast_one, hsub1, Finset.sum_range_succ]
        have hprev' :
            x 0 - ∑ i ∈ Finset.range m, (1 / L) • g i =
              ((m : ℝ) + 1) • x m - (m : ℝ) • x (m - 1) := by
          rw [hprev]
          abel
        have hcomb :
            ((m : ℝ) + 1) • x m + x 0 -
                ((∑ i ∈ Finset.range m, (1 / L) • g i) + (1 / L) • g m) =
              ((m : ℝ) + 1) • x m +
                (x 0 - ∑ i ∈ Finset.range m, (1 / L) • g i) - (1 / L) • g m := by
          abel
        rw [hcomb, hprev', hstep]
        have hcast_id : ((m : ℝ) + 1 - 1) = (m : ℝ) := by ring
        rw [hcast_id, smul_sub, add_smul, add_smul, one_smul]
        abel

end MomentumEquiv

/-! ### Lyapunov analysis and sufficient condition for worst-case optimality -/

section Lyapunov

/-- Lyapunov potential `V_k` for the worst-case analysis of optimal `QG⁺` methods:
`V_0 = (L / 2) * ‖x 0 - xStar‖ ^ 2` and
`V_{k+1} = (k + 1) * (f (x k) - f xStar) + (L / 2) * ‖x 0 - xStar - ∑_{i=0}^k (1 / L) g_i‖ ^ 2`.
-/
noncomputable def lyapunovV {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (L : ℝ) (f : E → ℝ) (xStar : E) (x g : ℕ → E) : ℕ → ℝ
  | 0 => (L / 2) * ‖x 0 - xStar‖ ^ 2
  | k + 1 =>
    ((k + 1 : ℕ) : ℝ) * (f (x k) - f xStar) +
      (L / 2) * ‖x 0 - xStar - ∑ i ∈ Finset.range (k + 1), (1 / L) • g i‖ ^ 2

/-- Definitional equation for `lyapunovV` at `0`. -/
@[simp]
theorem lyapunovV_zero {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (L : ℝ) (f : E → ℝ) (xStar : E) (x g : ℕ → E) :
    lyapunovV L f xStar x g 0 = (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
  rfl

/-- Definitional equation for `lyapunovV` at `k + 1`. -/
@[simp]
theorem lyapunovV_succ {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (L : ℝ) (f : E → ℝ) (xStar : E) (x g : ℕ → E) (k : ℕ) :
    lyapunovV L f xStar x g (k + 1) =
      ((k + 1 : ℕ) : ℝ) * (f (x k) - f xStar) +
        (L / 2) * ‖x 0 - xStar - ∑ i ∈ Finset.range (k + 1), (1 / L) • g i‖ ^ 2 := by
  rfl

private lemma half_L_norm_sub_sq_diff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 < L) (u g : E) :
    (L / 2) * ‖u - (1 / L) • g‖ ^ 2 - (L / 2) * ‖u‖ ^ 2 =
      -⟪g, u⟫ + (1 / (2 * L)) * ‖g‖ ^ 2 := by
  have hLne : L ≠ 0 := hL.ne'
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm u g, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow]
  field_simp [hLne]
  ring

/-- Stepwise Lyapunov decrease `V_{k+1} ≤ V_k` for an `L`-`QG⁺` function `f` (`0 < L`) at any
minimizer `xStar ∈ minimizerSet f`, given `g k ∈ ∂f(x k)` and (when `1 ≤ k`) the sufficient
inner-product inequality. -/
theorem lyapunovV_succ_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {f : E → ℝ} (hf : IsQuadUpperBounded L f)
    {xStar : E} (hxStar : xStar ∈ minimizerSet f) {x g : ℕ → E} {k : ℕ}
    (hg : g k ∈ Optimization.hilbertSubdiff f (x k))
    (hstep : 1 ≤ k →
      ⟪g k, x k - (((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 -
        (1 / (k + 1 : ℝ)) • ∑ i ∈ Finset.range k, (1 / L) • g i)⟫ ≤ 0) :
    lyapunovV L f xStar x g (k + 1) ≤ lyapunovV L f xStar x g k := by
  have hsub_star := hf.subgrad_ineq hL hxStar hg
  cases k with
  | zero =>
    simp only [lyapunovV_succ, lyapunovV_zero, Nat.zero_add, Nat.cast_one, one_mul,
      Finset.range_one, Finset.sum_singleton]
    have hnorm := half_L_norm_sub_sq_diff hL (x 0 - xStar) (g 0)
    have hrev : ⟪g 0, xStar - x 0⟫ = -⟪g 0, x 0 - xStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  | succ m =>
    set k : ℕ := m + 1
    set u : E := x 0 - xStar - ∑ i ∈ Finset.range k, (1 / L) • g i
    have hsplit :
        x 0 - xStar - ∑ i ∈ Finset.range (k + 1), (1 / L) • g i = u - (1 / L) • g k := by
      simp only [u, Finset.sum_range_succ]
      abel
    have hnorm := half_L_norm_sub_sq_diff hL u (g k)
    have hsub_prev : f (x k) + ⟪g k, x m - x k⟫ ≤ f (x m) :=
      Optimization.mem_hilbertSubdiff_iff.mp hg (x m)
    have hsub_prev' : f (x k) - f (x m) ≤ ⟪g k, x k - x m⟫ := by
      have hrev : ⟪g k, x m - x k⟫ = -⟪g k, x k - x m⟫ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hsub_star' : f (x k) - f xStar + (1 / (2 * L)) * ‖g k‖ ^ 2 ≤ ⟪g k, x k - xStar⟫ := by
      have hrev : ⟪g k, xStar - x k⟫ = -⟪g k, x k - xStar⟫ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := hk1_pos.ne'
    have hdiff_val :
        ((k + 1 : ℕ) : ℝ) * (f (x k) - f xStar) - (k : ℝ) * (f (x m) - f xStar) =
          (f (x k) - f xStar) + (k : ℝ) * (f (x k) - f (x m)) := by
      push_cast
      ring
    have hVk :
        lyapunovV L f xStar x g k = (k : ℝ) * (f (x m) - f xStar) + (L / 2) * ‖u‖ ^ 2 := by
      change lyapunovV L f xStar x g (m + 1) = _
      rw [lyapunovV_succ]
    have hV_diff :
        lyapunovV L f xStar x g (k + 1) - lyapunovV L f xStar x g k ≤
          ⟪g k, x k - xStar⟫ + (k : ℝ) * ⟪g k, x k - x m⟫ - ⟪g k, u⟫ := by
      rw [lyapunovV_succ, hsplit, hVk]
      have hmul := mul_le_mul_of_nonneg_left hsub_prev' hk_nn
      linarith
    have hvec :
        (x k - xStar) + (k : ℝ) • (x k - x m) - u =
          ((k : ℝ) + 1) •
            (x k - (((k : ℝ) / ((k : ℝ) + 1)) • x m + (1 / ((k : ℝ) + 1)) • x 0 -
              (1 / ((k : ℝ) + 1)) • ∑ i ∈ Finset.range k, (1 / L) • g i)) := by
      simp only [u, smul_sub, smul_add, smul_smul]
      have h1 : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1)) = (k : ℝ) :=
        mul_div_cancel₀ _ hk1_ne
      have h2 : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp [hk1_ne]
      rw [h1, h2, one_smul, one_smul, add_smul, one_smul]
      abel
    have hinner_eq :
        ⟪g k, x k - xStar⟫ + (k : ℝ) * ⟪g k, x k - x m⟫ - ⟪g k, u⟫ =
          ((k : ℝ) + 1) *
            ⟪g k, x k - (((k : ℝ) / ((k : ℝ) + 1)) • x m + (1 / ((k : ℝ) + 1)) • x 0 -
              (1 / ((k : ℝ) + 1)) • ∑ i ∈ Finset.range k, (1 / L) • g i)⟫ := by
      rw [← real_inner_smul_right, ← inner_add_right, ← inner_sub_right, hvec,
        real_inner_smul_right]
    have hcond := hstep (Nat.succ_le_succ (Nat.zero_le m))
    have hkm : k - 1 = m := Nat.add_sub_cancel m 1
    rw [hkm] at hcond
    have hnonpos :
        ((k : ℝ) + 1) *
          ⟪g k, x k - (((k : ℝ) / ((k : ℝ) + 1)) • x m + (1 / ((k : ℝ) + 1)) • x 0 -
            (1 / ((k : ℝ) + 1)) • ∑ i ∈ Finset.range k, (1 / L) • g i)⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk1_pos.le hcond
    linarith

private lemma le_const_mul_infDist_sq_of_forall_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {S : Set E} (hne : S.Nonempty) {a c : ℝ} (hc : 0 ≤ c) {x : E}
    (h : ∀ z ∈ S, a ≤ c * ‖x - z‖ ^ 2) :
    a ≤ c * (Metric.infDist x S) ^ 2 := by
  by_cases ha : a ≤ 0
  · exact ha.trans (by positivity)
  · push Not at ha
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc with rfl | hpos
      · obtain ⟨z, hz⟩ := hne
        have := h z hz
        linarith
      · exact hpos
    have hsqrt_le : Real.sqrt (a / c) ≤ Metric.infDist x S := by
      refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
      rw [dist_eq_norm]
      have hdiv : a / c ≤ ‖x - z‖ ^ 2 := (div_le_iff₀ hc_pos).mpr (by linarith [h z hz])
      calc Real.sqrt (a / c)
          ≤ Real.sqrt (‖x - z‖ ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = ‖x - z‖ := Real.sqrt_sq (norm_nonneg _)
    have hsq : a / c ≤ (Metric.infDist x S) ^ 2 := by
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg (a / c)) hsqrt_le 2
      rwa [Real.sq_sqrt (div_nonneg ha.le hc_pos.le)] at hpow
    exact (div_le_iff₀ hc_pos).mp hsq |> fun h' ↦ by linarith

/-- Sufficient condition for worst-case optimality on `L`-`QG⁺` functions: any sequence `(x_k)`
with subgradients `g_k ∈ ∂f(x_k)` (`k ≤ n`) satisfying
`⟪g_k, x_k - ((k/(k+1)) x_{k-1} + (1/(k+1)) x_0 - (1/(k+1)) ∑_{i<k} (1/L) g_i)⟫ ≤ 0` for
`1 ≤ k ≤ n` achieves `f(x_n) - f_⋆ ≤ (L / 2) * (1 / (n + 1)) * d(x_0, 𝒳_⋆) ^ 2`. -/
theorem main_optimal_guarantee {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {f : E → ℝ} (hf : IsQuadUpperBounded L f)
    {xStar : E} (hxStar : xStar ∈ minimizerSet f) {x g : ℕ → E} {n : ℕ}
    (hg : ∀ k ≤ n, g k ∈ Optimization.hilbertSubdiff f (x k))
    (hstep : ∀ k, 1 ≤ k → k ≤ n →
      ⟪g k, x k - (((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 -
        (1 / (k + 1 : ℝ)) • ∑ i ∈ Finset.range k, (1 / L) • g i)⟫ ≤ 0) :
    f (x n) - f xStar ≤ (L / 2) * (1 / (n + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 :=
  by
  refine le_const_mul_infDist_sq_of_forall_norm_sq ⟨xStar, hxStar⟩ (by positivity) fun z hz ↦ ?_
  have hmono : ∀ m ≤ n + 1, lyapunovV L f z x g m ≤ lyapunovV L f z x g 0 := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ k ih =>
      have hdec := lyapunovV_succ_le hL hf hz (hg k (by omega))
        (fun hk1 ↦ hstep k hk1 (by omega))
      exact hdec.trans (ih (by omega))
  have hfinal := hmono (n + 1) le_rfl
  simp only [lyapunovV_succ, lyapunovV_zero] at hfinal
  have hnorm_nn :
      0 ≤ (L / 2) * ‖x 0 - z - ∑ i ∈ Finset.range (n + 1), (1 / L) • g i‖ ^ 2 := by
    positivity
  have hfz : f z = f xStar := eq_of_mem_minimizerSet hz hxStar
  rw [hfz] at hfinal
  have hmul : ((n + 1 : ℝ)) * (f (x n) - f xStar) ≤ (L / 2) * ‖x 0 - z‖ ^ 2 := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hfinal
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiv : f (x n) - f xStar ≤ ((L / 2) * ‖x 0 - z‖ ^ 2) / ((n : ℝ) + 1) :=
    (le_div_iff₀' hn1).mpr hmul
  have halg :
      ((L / 2) * ‖x 0 - z‖ ^ 2) / ((n : ℝ) + 1) =
        (L / 2) * (1 / ((n : ℝ) + 1)) * ‖x 0 - z‖ ^ 2 := by
    ring
  linarith

end Lyapunov

/-! ### Exact line-search subgradient orthogonality and optimality of Algorithms 2 and 3 -/

section OptimalCorollaries

/-- At an exact line-search minimizer `α` of `t ↦ f (y + t • v)` for a convex function `f` on a
finite-dimensional real inner product space, there exists a subgradient
`g ∈ ∂f(y + α • v)` orthogonal to `v`. -/
theorem exists_mem_hilbertSubdiff_inner_eq_zero_of_isExactLineSearchStep {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {y v : E} {α : ℝ}
    (hα : Optimization.IsExactLineSearchStep (fun t ↦ f (y + t • v)) α) :
    ∃ g ∈ Optimization.hilbertSubdiff f (y + α • v), ⟪g, v⟫ = 0 := by
  set x : E := y + α • v
  have hdir : ∀ w : E, (∀ t : ℝ, 0 < t → f x ≤ f (x + t • w)) →
      ∃ g ∈ Optimization.hilbertSubdiff f x, 0 ≤ ⟪g, w⟫ := by
    intro w hw
    have hderiv := Optimization.hasDerivWithinAt_rightDeriv_convexOn_subdifferential hf x w
    set s : ℝ := sSup ((fun g ↦ ⟪g, w⟫) ''
      TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x)
    have htend : Tendsto (slope (fun t : ℝ ↦ f (x + t • w)) 0) (𝓝[>] 0) (𝓝 s) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hderiv
    have hs_nn : 0 ≤ s := by
      refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      have ht_pos : 0 < t := ht
      rw [slope_def_field, zero_smul, add_zero, sub_zero]
      exact div_nonneg (sub_nonneg.mpr (hw t ht_pos)) ht_pos.le
    obtain ⟨g, hg_mem, hg_eq⟩ := Optimization.exists_mem_subdifferential_inner_eq_sSup hf x w
    exact ⟨g, hg_mem, hg_eq ▸ hs_nn⟩
  have hpos : ∀ t : ℝ, 0 < t → f x ≤ f (x + t • v) := fun t _ ↦ by
    have hpt : x + t • v = y + (α + t) • v := by simp only [x, add_smul, add_assoc]
    rw [hpt]
    exact hα.le (α + t)
  have hneg : ∀ t : ℝ, 0 < t → f x ≤ f (x + t • (-v)) := fun t _ ↦ by
    have hpt : x + t • (-v) = y + (α - t) • v := by
      simp only [x, smul_neg, sub_smul]
      abel
    rw [hpt]
    exact hα.le (α - t)
  obtain ⟨g₁, hg₁, hinner₁⟩ := hdir v hpos
  obtain ⟨g₂, hg₂, hinner₂⟩ := hdir (-v) hneg
  rw [inner_neg_right, Left.nonneg_neg_iff] at hinner₂
  rcases eq_or_lt_of_le hinner₁ with h1 | h1
  · exact ⟨g₁, hg₁, h1.symm⟩
  rcases eq_or_lt_of_le (neg_nonneg.mpr hinner₂) with h2 | h2
  · exact ⟨g₂, hg₂, by linarith⟩
  set a₁ : ℝ := ⟪g₁, v⟫
  set a₂ : ℝ := -⟪g₂, v⟫
  have hsum_pos : 0 < a₁ + a₂ := by linarith
  set θ₁ : ℝ := a₂ / (a₁ + a₂)
  set θ₂ : ℝ := a₁ / (a₁ + a₂)
  have hθ₁ : 0 ≤ θ₁ := div_nonneg h2.le hsum_pos.le
  have hθ₂ : 0 ≤ θ₂ := div_nonneg h1.le hsum_pos.le
  have hθ_sum : θ₁ + θ₂ = 1 := by
    simp only [θ₁, θ₂]
    field_simp [hsum_pos.ne']
    ring
  refine ⟨θ₁ • g₁ + θ₂ • g₂, Optimization.convex_hilbertSubdiff f x hg₁ hg₂ hθ₁ hθ₂ hθ_sum, ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hinner₂_eq : ⟪g₂, v⟫ = -a₂ := by simp [a₂]
  rw [hinner₂_eq]
  simp only [θ₁, θ₂]
  field_simp [hsum_pos.ne']
  ring

private lemma nonempty_hilbertSubdiff_of_convexOn_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (x : H) :
    (Optimization.hilbertSubdiff f x).Nonempty := by
  have hx : x ∈ interior (Set.univ : Set H) := by simp
  obtain ⟨ℓ, hℓ⟩ :=
    TauCeti.nonempty_subdifferential_ite (S := Set.univ) hf_conv hx hf_cont.continuousAt
  rw [TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ H).flip (Set.mem_univ x)] at hℓ
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  have hsub := hℓ y (Set.mem_univ y)
  simp only [LinearMap.flip_apply, topDualPairing_apply] at hsub
  rwa [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := ℓ) (x := y - x)] at hsub

/-- Optimal last-iterate convergence guarantee for the heavy-ball method (Algorithm 2) on any
continuous convex `L`-`QG⁺` function on a real Hilbert space:
`f(x_n) - f_⋆ ≤ (L / 2) * (1 / (n + 1)) * d(x_0, 𝒳_⋆) ^ 2`. -/
theorem heavyBallQG_optimal_guarantee {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} (hL : 0 < L) {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (hf_qg : IsQuadUpperBounded L f)
    {xStar : H} (hxStar : xStar ∈ minimizerSet f) {x g : ℕ → H} {n : ℕ}
    (htraj : IsHeavyBallQGTraj L f x g n) :
    f (x n) - f xStar ≤ (L / 2) * (1 / (n + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 :=
  by
  obtain ⟨htraj_g, htraj_step⟩ := isHeavyBallQGTraj_iff.mp htraj
  obtain ⟨gn, hgn⟩ := nonempty_hilbertSubdiff_of_convexOn_continuous hf_conv hf_cont (x n)
  let g' : ℕ → H := fun k ↦ if k < n then g k else gn
  have hg' : ∀ k ≤ n, g' k ∈ Optimization.hilbertSubdiff f (x k) := by
    intro k hk
    by_cases hlt : k < n
    · simp only [g', hlt, ↓reduceIte]
      exact htraj_g k hlt
    · have hkeq : k = n := by omega
      subst hkeq
      simpa [g'] using hgn
  have hstep' : ∀ k, 1 ≤ k → k ≤ n →
      ⟪g' k, x k - (((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 -
        (1 / (k + 1 : ℝ)) • ∑ i ∈ Finset.range k, (1 / L) • g' i)⟫ ≤ 0 := by
    intro k hk1 hkn
    have hsum :
        ∑ i ∈ Finset.range k, (1 / L) • g' i = ∑ i ∈ Finset.range k, (1 / L) • g i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hkn
      simp [g', hi_lt]
    rw [hsum, htraj_step k hk1 hkn, sub_self, inner_zero_right]
  exact main_optimal_guarantee hL hf_qg hxStar hg' hstep'

/-- Optimal last-iterate convergence guarantee for the parameter-free heavy-ball method with exact
line search (Algorithm 3) on any convex `L`-`QG⁺` function on a finite-dimensional real inner
product space: `f(x_n) - f_⋆ ≤ (L / 2) * (1 / (n + 1)) * d(x_0, 𝒳_⋆) ^ 2`. -/
theorem heavyBallLS_optimal_guarantee {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : ℝ} (hL : 0 < L) {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_qg : IsQuadUpperBounded L f)
    {xStar : E} (hxStar : xStar ∈ minimizerSet f) {x y g v : ℕ → E} {α : ℕ → ℝ} {n : ℕ}
    (htraj : IsHeavyBallLSTraj f x y g v α n) :
    f (x n) - f xStar ≤ (L / 2) * (1 / (n + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 :=
  by
  obtain ⟨hv0, htraj_g, htraj_step⟩ := isHeavyBallLSTraj_iff.mp htraj
  have hv_sum : ∀ k ≤ n, v k = ∑ i ∈ Finset.range k, g i := by
    intro k hk
    induction k with
    | zero => simpa using hv0
    | succ m ih =>
      have hm := (htraj_step (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hk).2.1
      simp only [Nat.add_sub_cancel] at hm
      rw [hm, ih (by omega), Finset.sum_range_succ]
  have hgn_exists : ∃ gn ∈ Optimization.hilbertSubdiff f (x n), ⟪gn, v n⟫ = 0 := by
    cases n with
    | zero =>
      obtain ⟨g0, hg0⟩ := Optimization.nonempty_subdifferential_of_convexOn hf_conv (x 0)
      exact ⟨g0, hg0, by rw [hv0, inner_zero_right]⟩
    | succ m =>
      have hstep := htraj_step (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) le_rfl
      obtain ⟨gn, hgn, horth⟩ :=
        exists_mem_hilbertSubdiff_inner_eq_zero_of_isExactLineSearchStep hf_conv hstep.2.2.1
      exact ⟨gn, hstep.2.2.2.symm ▸ hgn, horth⟩
  obtain ⟨gn, hgn_sub, hgn_orth⟩ := hgn_exists
  let g' : ℕ → E := fun k ↦ if k < n then g k else gn
  have hg'_sub : ∀ k ≤ n, g' k ∈ Optimization.hilbertSubdiff f (x k) := by
    intro k hk
    by_cases hlt : k < n
    · simp only [g', hlt, ↓reduceIte]
      exact (htraj_g k hlt).1
    · have hkeq : k = n := by omega
      subst hkeq
      simpa [g'] using hgn_sub
  have hg'_orth : ∀ k ≤ n, ⟪g' k, v k⟫ = 0 := by
    intro k hk
    by_cases hlt : k < n
    · simp only [g', hlt, ↓reduceIte]
      exact (htraj_g k hlt).2
    · have hkeq : k = n := by omega
      subst hkeq
      simpa [g'] using hgn_orth
  have hstep' : ∀ k, 1 ≤ k → k ≤ n →
      ⟪g' k, x k - (((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 -
        (1 / (k + 1 : ℝ)) • ∑ i ∈ Finset.range k, (1 / L) • g' i)⟫ ≤ 0 := by
    intro k hk1 hkn
    have hspec := htraj_step k hk1 hkn
    have hsum :
        ∑ i ∈ Finset.range k, (1 / L) • g' i = (1 / L) • v k := by
      rw [hv_sum k hkn, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hkn
      simp [g', hi_lt]
    rw [hsum, ← hspec.1, hspec.2.2.2]
    have hcol :
        y k + α k • v k - (y k - (1 / ((k : ℝ) + 1)) • (1 / L) • v k) =
          (α k + (1 / ((k : ℝ) + 1)) * (1 / L)) • v k := by
      rw [smul_smul, add_smul]
      abel
    rw [hcol, real_inner_smul_right, hg'_orth k hkn, mul_zero]
  exact main_optimal_guarantee hL hf_qg hxStar hg'_sub hstep'

end OptimalCorollaries

/-! ### Active non-vacuity witnesses on `linfNormSq 2` in `ℝ²` -/

section NonVacuityWitnesses

private lemma infDist_singleton_zero_two (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x ({0} : Set (EuclideanSpace ℝ (Fin 2))) = ‖x‖ := by
  rw [Metric.infDist_singleton, dist_zero_right]

/-- Active non-vacuity witness for Algorithm 2 on `f = linfNormSq 2` in `EuclideanSpace ℝ (Fin 2)`
starting at `x₀ = (1, 1)`: exhibits an explicit `2`-step heavy-ball trajectory satisfying
`IsHeavyBallQGTraj 2 (linfNormSq 2) x g 2` together with the active Corollary 2.5 bound at `n = 1`
(attaining equality `1 = 1`) and `n = 2` (`4 / 9 ≤ 2 / 3`). -/
theorem heavyBallQG_linfNormSq_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := linfNormSq 2
    ∃ x g : ℕ → EuclideanSpace ℝ (Fin 2),
      x 0 = WithLp.toLp 2 ![1, 1] ∧
      IsHeavyBallQGTraj 2 f x g 2 ∧
      f (x 1) - f 0 = (2 / 2) * (1 / (1 + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 ∧
      f (x 2) - f 0 ≤ (2 / 2) * (1 / (2 + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 :=
  by
  intro f
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 2 / 3]
  let g₀ : EuclideanSpace ℝ (Fin 2) := (2 * x₀ 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let g₁ : EuclideanSpace ℝ (Fin 2) := (2 * x₁ 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let x : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => x₀
    | 1 => x₁
    | _ => x₂
  let g : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => g₀
    | _ => g₁
  have hx0_linf : linfNorm x₀ = 1 := by
    refine le_antisymm ((linfNorm_le_iff zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [x₀]
    · simpa [x₀] using abs_apply_le_linfNorm x₀ 0
  have hx1_linf : linfNorm x₁ = 1 := by
    refine le_antisymm ((linfNorm_le_iff zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · simp [x₁]; norm_num
      · simp [x₁]
    · simpa [x₁] using abs_apply_le_linfNorm x₁ 1
  have hg0_mem : g₀ ∈ Optimization.hilbertSubdiff f x₀ :=
    mem_hilbertSubdiff_linfNormSq_single (by norm_num) (by rw [hx0_linf]; simp [x₀])
  have hg1_mem : g₁ ∈ Optimization.hilbertSubdiff f x₁ :=
    mem_hilbertSubdiff_linfNormSq_single (by norm_num) (by rw [hx1_linf]; simp [x₁])
  have htraj : IsHeavyBallQGTraj 2 f x g 2 := by
    rw [isHeavyBallQGTraj_iff]
    refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
    · interval_cases k
      · exact hg0_mem
      · exact hg1_mem
    · interval_cases k
      · ext i
        fin_cases i <;>
          simp [x, g, x₀, x₁, g₀, EuclideanSpace.single] <;> norm_num
      · ext i
        fin_cases i <;>
          simp [x, g, x₀, x₁, x₂, g₀, g₁, Finset.sum_range_succ,
            EuclideanSpace.single] <;> norm_num
  have hconv : ConvexOn ℝ Set.univ f := convexOn_linfNormSq (by norm_num)
  have hcont : Continuous f := by
    have hfeq : f = fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 / 2 : ℝ) * (linfNorm z) ^ 2 := by
      funext z
      exact linfNormSq_def 2 z
    rw [hfeq]
    exact continuous_const.mul ((lipschitzWith_one_linfNorm.continuous).pow 2)
  have hqg : IsQuadUpperBounded 2 f := isQuadUpperBounded_linfNormSq (by norm_num)
  have h0_min : (0 : EuclideanSpace ℝ (Fin 2)) ∈ minimizerSet f := by
    simp [f, minimizerSet_linfNormSq (by norm_num : (0 : ℝ) < 2)]
  have hguar2 := heavyBallQG_optimal_guarantee (by norm_num : (0 : ℝ) < 2) hconv hcont hqg h0_min
    htraj
  have hx0_norm_sq : ‖x₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x₀, Fin.sum_univ_two]
    norm_num
  have hdist_sq : (Metric.infDist (x 0) (minimizerSet f)) ^ 2 = 2 := by
    change (Metric.infDist x₀ (minimizerSet f)) ^ 2 = 2
    rw [minimizerSet_linfNormSq (by norm_num : (0 : ℝ) < 2), infDist_singleton_zero_two,
      hx0_norm_sq]
  have hfx1 : f (x 1) - f 0 = 1 := by
    simp [f, x, linfNormSq_def, hx1_linf]
  refine ⟨x, g, rfl, htraj, ?_, by simpa using hguar2⟩
  rw [hfx1, hdist_sq]
  norm_num

/-- Active non-vacuity witness for Algorithm 3 on `f = linfNormSq 2` in `EuclideanSpace ℝ (Fin 2)`
starting at `x₀ = (1, 1)`: exhibits an explicit `2`-step exact line-search heavy-ball trajectory
satisfying `IsHeavyBallLSTraj (linfNormSq 2) x y g v α 2` and invoking
`heavyBallLS_optimal_guarantee`. -/
theorem heavyBallLS_linfNormSq_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := linfNormSq 2
    ∃ x y g v : ℕ → EuclideanSpace ℝ (Fin 2), ∃ α : ℕ → ℝ,
      x 0 = WithLp.toLp 2 ![1, 1] ∧
      IsHeavyBallLSTraj f x y g v α 2 ∧
      f (x 2) - f 0 ≤ (2 / 2) * (1 / (2 + 1 : ℝ)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 :=
  by
  intro f
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 3), 1 / 3]
  let y₁ : EuclideanSpace ℝ (Fin 2) := x₀
  let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1]
  let g₀ : EuclideanSpace ℝ (Fin 2) := (2 * x₀ 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let g₁ : EuclideanSpace ℝ (Fin 2) := (2 * x₁ 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let v₁ : EuclideanSpace ℝ (Fin 2) := g₀
  let v₂ : EuclideanSpace ℝ (Fin 2) := g₀ + g₁
  let x : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => x₀
    | 1 => x₁
    | _ => x₂
  let y : ℕ → EuclideanSpace ℝ (Fin 2)
    | 1 => y₁
    | _ => y₂
  let g : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => g₀
    | _ => g₁
  let v : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | 1 => v₁
    | _ => v₂
  let α : ℕ → ℝ
    | 1 => -(1 / 2)
    | _ => -(1 / 3)
  have hx0_linf : linfNorm x₀ = 1 := by
    refine le_antisymm ((linfNorm_le_iff zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [x₀]
    · simpa [x₀] using abs_apply_le_linfNorm x₀ 0
  have hx1_linf : linfNorm x₁ = 1 := by
    refine le_antisymm ((linfNorm_le_iff zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [x₁]
    · simpa [x₁] using abs_apply_le_linfNorm x₁ 1
  have hls1 : Optimization.IsExactLineSearchStep (fun t ↦ f (y₁ + t • v₁)) (-(1 / 2)) := by
    rw [Optimization.isExactLineSearchStep_iff]
    intro t
    have hval1 : y₁ + (-(1 / 2 : ℝ)) • v₁ = x₁ := by
      ext i
      fin_cases i <;> simp [y₁, v₁, x₀, x₁, g₀, EuclideanSpace.single]
    rw [hval1]
    simp only [f, linfNormSq_def, hx1_linf]
    have h1_le : (1 : ℝ) ≤ linfNorm (y₁ + t • v₁) := by
      have hcoord := abs_apply_le_linfNorm (y₁ + t • v₁) 1
      simpa [y₁, v₁, x₀, g₀, EuclideanSpace.single, PiLp.single_apply] using hcoord
    have hsq : (1 : ℝ) ^ 2 ≤ (linfNorm (y₁ + t • v₁)) ^ 2 :=
      pow_le_pow_left₀ zero_le_one h1_le 2
    linarith
  have hls2 : Optimization.IsExactLineSearchStep (fun t ↦ f (y₂ + t • v₂)) (-(1 / 3)) := by
    rw [Optimization.isExactLineSearchStep_iff]
    intro t
    have hval2 : y₂ + (-(1 / 3 : ℝ)) • v₂ = x₂ := by
      ext i
      fin_cases i <;> simp [y₂, v₂, x₀, x₁, x₂, g₀, g₁, EuclideanSpace.single] <;> norm_num
    rw [hval2]
    have hx2_linf : linfNorm x₂ = 1 / 3 := by
      refine le_antisymm ((linfNorm_le_iff (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [x₂]
      · simpa [x₂] using abs_apply_le_linfNorm x₂ 1
    simp only [f, linfNormSq_def, hx2_linf]
    have h0 := abs_apply_le_linfNorm (y₂ + t • v₂) 0
    have h1 := abs_apply_le_linfNorm (y₂ + t • v₂) 1
    have hc0 : (y₂ + t • v₂) 0 = 1 / 3 + 2 * t := by
      simp [y₂, v₂, x₀, x₁, g₀, g₁, EuclideanSpace.single]
      ring
    have hc1 : (y₂ + t • v₂) 1 = 1 + 2 * t := by
      simp [y₂, v₂, x₀, x₁, g₀, g₁, EuclideanSpace.single]
      ring
    rw [hc0] at h0
    rw [hc1] at h1
    have hsum : (2 / 3 : ℝ) ≤ |1 / 3 + 2 * t| + |1 + 2 * t| := by
      have htri := abs_sub (1 + 2 * t) (1 / 3 + 2 * t)
      have hdiff : |(1 + 2 * t) - (1 / 3 + 2 * t)| = 2 / 3 := by norm_num
      linarith
    have hthird : (1 / 3 : ℝ) ≤ linfNorm (y₂ + t • v₂) := by linarith
    have hsq : (1 / 3 : ℝ) ^ 2 ≤ (linfNorm (y₂ + t • v₂)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hthird 2
    linarith
  have htraj : IsHeavyBallLSTraj f x y g v α 2 := by
    rw [isHeavyBallLSTraj_iff]
    refine ⟨rfl, fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
    · interval_cases k
      · exact ⟨mem_hilbertSubdiff_linfNormSq_single (by norm_num)
          (by change |x₀ 0| = linfNorm x₀; rw [hx0_linf]; simp [x₀]), inner_zero_right _⟩
      · refine ⟨mem_hilbertSubdiff_linfNormSq_single (by norm_num)
          (by change |x₁ 1| = linfNorm x₁; rw [hx1_linf]; simp [x₁]), ?_⟩
        simp [g, v, g₁, v₁, g₀, inner_smul_left, inner_smul_right,
          EuclideanSpace.inner_single_left, EuclideanSpace.single]
    · interval_cases k
      · refine ⟨?_, ?_, hls1, ?_⟩
        · ext i; fin_cases i <;> simp [x, y, x₀, y₁] <;> norm_num
        · simp [v, g, v₁]
        · ext i
          fin_cases i <;> simp [x, y, v, α, x₀, x₁, y₁, v₁, g₀, EuclideanSpace.single]
      · refine ⟨?_, ?_, hls2, ?_⟩
        · ext i; fin_cases i <;> simp [x, y, x₀, x₁, y₂] <;> norm_num
        · simp [v, g, v₁, v₂]
        · ext i
          fin_cases i <;>
            simp [x, y, v, α, x₀, x₁, x₂, y₂, v₂, g₀, g₁, EuclideanSpace.single] <;> norm_num
  have hconv : ConvexOn ℝ Set.univ f := convexOn_linfNormSq (by norm_num)
  have hqg : IsQuadUpperBounded 2 f := isQuadUpperBounded_linfNormSq (by norm_num)
  have h0_min : (0 : EuclideanSpace ℝ (Fin 2)) ∈ minimizerSet f := by
    simp [f, minimizerSet_linfNormSq (by norm_num : (0 : ℝ) < 2)]
  have hguar := heavyBallLS_optimal_guarantee (by norm_num : (0 : ℝ) < 2) hconv hqg h0_min htraj
  exact ⟨x, y, g, v, α, rfl, htraj, by simpa using hguar⟩

end NonVacuityWitnesses

end Papers.arxiv_2205_15033
