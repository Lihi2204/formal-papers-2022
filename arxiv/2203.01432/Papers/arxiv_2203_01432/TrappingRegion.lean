module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan, James A. Yorke,
   "Extinction of multiple populations and a team of Die-out Lyapunov functions",
   arXiv:2203.01432, https://arxiv.org/abs/2203.01432, DOI: https://doi.org/10.1137/22m1500253.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01432.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Trapping Regions and Global Forward Trajectories for Trophic Lotka-Volterra Systems

This module formalizes Section 6 and Theorem 1 of Naghmeh Akhavan and James A. Yorke,
*"Extinction of multiple populations and a team of Die-out Lyapunov functions"*
(`arXiv:2203.01432`, *SIAM J. Appl. Dyn. Syst.* 2023):

- The elementary quadratic-linear upper bound for negative quadratic terms.
- The affine Lyapunov inequality `V̇(X) ≤ A - B * V(X)` for the geometric linear Lyapunov function
  `trappingLyapunov d ε` along any trophic generalized Lotka-Volterra vector field (with `A = 0`
  when all intrinsic growth rates are strictly negative).
- The affine Grönwall differential comparison bound on compact and half-infinite intervals.
- Existence of a bounded globally attracting trapping region `trappingRegion d ε lam` for every
  trophic system (Proposition `TLF` and Theorem 1), together with global convergence to `0` when
  all intrinsic growth rates are negative.
- Global forward existence of solutions in `nonnegOrthant d` and `posOrthant d` for every initial
  condition of a trophic Lotka-Volterra system via radial-retraction Lipschitz cutoff and a
  connectedness bootstrap.
- Sharpness and necessity of condition `(T1)`, including the classic two-dimensional
  predator-prey counterexample with its conserved logarithmic-linear invariant.

## Main declarations

- `Papers.arxiv_2203_01432.quadratic_linear_upper_bound`.
- `Papers.arxiv_2203_01432.trophic_trapping_lyapunov_ineq`,
  `Papers.arxiv_2203_01432.trophic_trapping_lyapunov_ineq_of_neg_growth`.
- `Papers.arxiv_2203_01432.gronwall_affine_upper_bound_Icc`,
  `Papers.arxiv_2203_01432.gronwall_affine_upper_bound`.
- `Papers.arxiv_2203_01432.trophic_trapping_lyapunov_prop`,
  `Papers.arxiv_2203_01432.trophic_exists_globallyAttractingTrappingRegion`,
  `Papers.arxiv_2203_01432.trophic_all_neg_growth_tendsto_zero`.
- `Papers.arxiv_2203_01432.trophic_exists_global_lvTrajectory`,
  `Papers.arxiv_2203_01432.trophic_exists_global_pos_lvTrajectory`.
- `Papers.arxiv_2203_01432.single_coord_trajectory_unbounded_of_T1_failure`,
  `Papers.arxiv_2203_01432.single_coord_exp_isLVTrajectory`,
  `Papers.arxiv_2203_01432.not_trappingRegion_of_T1_failure`,
  `Papers.arxiv_2203_01432.trophic_iff_exists_trappingRegion_of_T2`,
  `Papers.arxiv_2203_01432.predatorPrey2DMatrix`,
  `Papers.arxiv_2203_01432.predatorPrey2DGrowth`,
  `Papers.arxiv_2203_01432.predatorPrey2DLyapunov`,
  `Papers.arxiv_2203_01432.predatorPrey2D_sharpness`.

## Source correspondence

`main.tex` (`arXiv:2203.01432`):
- `lem:quadratic` (lines 1666-1679): `quadratic_linear_upper_bound`.
- Proof of Proposition `TLF` (lines 1681-1735): `trophic_trapping_lyapunov_ineq`,
  `gronwall_affine_upper_bound`, `trophic_trapping_lyapunov_prop`.
- Negative-growth remark (lines 1737-1738): `trophic_trapping_lyapunov_ineq_of_neg_growth`,
  `trophic_all_neg_growth_tendsto_zero`.
- Theorem 1 `thm:trap` (lines 287-291, 1740-1744):
  `trophic_exists_globallyAttractingTrappingRegion`, `trophic_exists_global_lvTrajectory`,
  `trophic_exists_global_pos_lvTrajectory`.
- Necessity of `(T1)` (lines 275-277): `single_coord_trajectory_unbounded_of_T1_failure`,
  `single_coord_exp_isLVTrajectory`, `not_trappingRegion_of_T1_failure`,
  `trophic_iff_exists_trappingRegion_of_T2`.
- Section 6 classic 2D predator-prey example (lines 1748-1768): `predatorPrey2DMatrix`,
  `predatorPrey2DGrowth`, `predatorPrey2DLyapunov`, `predatorPrey2D_sharpness`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2203_01432

/-! ### Quadratic Upper Bound and Trophic Lyapunov Inequality -/

section TrophicLyapunov

/-- If `0 ≤ c` and `s < 0`, then `a = -(c + 1) ^ 2 / (4 * s)` is strictly positive and satisfies
`c * x + s * x ^ 2 ≤ a - x` for every real `x`. -/
theorem quadratic_linear_upper_bound {c s : ℝ} (hc : 0 ≤ c) (hs : s < 0) :
    0 < -(c + 1) ^ 2 / (4 * s) ∧
      ∀ x : ℝ, c * x + s * x ^ 2 ≤ -(c + 1) ^ 2 / (4 * s) - x := by
  refine ⟨div_pos_of_neg_of_neg (by nlinarith) (by linarith), fun x ↦ ?_⟩
  have hid :
      c * x + s * x ^ 2 + x - (-(c + 1) ^ 2 / (4 * s)) =
        (1 / s) * (s * x + (c + 1) / 2) ^ 2 := by
    field_simp [hs.ne]
    ring
  have hle : (1 / s) * (s * x + (c + 1) / 2) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (one_div_nonpos.mpr hs.le) (sq_nonneg _)
  linarith

/-- Helper constructing the geometric weight parameter `ε ∈ (0, 1)`, additive constant `A ≥ 0`,
and decay rate `B > 0` for a trophic system, with `A = 0` when all growth rates are negative. -/
private theorem trophic_trapping_lyapunov_ineq_aux {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} (hT : IsTrophic S C) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ A ≥ 0, ∃ B > 0,
      ((∀ n : Fin d, C n < 0) → A = 0) ∧
      ∀ X ∈ nonnegOrthant d,
        ODE.orbitalDeriv (trappingLyapunov d ε) (lvVectorField S C) X ≤
          A - B * trappingLyapunov d ε X := by
  classical
  let ratio : Fin d × Fin d → ℝ := fun p ↦
    if 0 < S p.1 p.2 then (-S p.2 p.1) / S p.1 p.2 else 1
  let P : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image ratio)
  have hP_ne : P.Nonempty := Finset.insert_nonempty _ _
  let ε : ℝ := P.inf' hP_ne id
  have hε_pos : 0 < ε := by
    refine (Finset.lt_inf'_iff hP_ne).mpr fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · norm_num
    · rcases Finset.mem_image.mp hy' with ⟨p, _, rfl⟩
      dsimp only [ratio, id]
      split_ifs with hpos
      · exact div_pos (neg_pos.mpr (hT.pos_implies_lt_and_symm_neg hpos).2) hpos
      · exact zero_lt_one
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (Finset.inf'_le id (Finset.mem_insert_self _ _))
    (by norm_num)
  have hε_pair : ∀ m n : Fin d, m < n →
      ε ^ ((n : ℕ) - (m : ℕ)) * S n m + S m n ≤ 0 := by
    intro m n hmn
    have hsmn : S m n ≤ 0 := hT.upper_nonpos hmn
    by_cases hpos : 0 < S n m
    · have hle_ratio : ε ≤ (-S m n) / S n m := by
        have h1 : ε ≤ ratio (n, m) := Finset.inf'_le id
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ratio (Finset.mem_univ (n, m))))
        simpa [ratio, hpos] using h1
      have hmul : ε * S n m + S m n ≤ 0 := by
        linarith [(le_div_iff₀ hpos).mp hle_ratio]
      have hpow : ε ^ ((n : ℕ) - (m : ℕ)) ≤ ε := by
        simpa [pow_one] using pow_le_pow_of_le_one hε_pos.le hε_lt_one.le (Nat.sub_pos_of_lt hmn)
      linarith [mul_le_mul_of_nonneg_right hpow hpos.le]
    · linarith [mul_nonpos_of_nonneg_of_nonpos
        (pow_nonneg hε_pos.le ((n : ℕ) - (m : ℕ))) (le_of_not_gt hpos)]
  let M : Finset (Fin d) := Finset.univ.filter (fun n ↦ 0 ≤ C n)
  let a : Fin d → ℝ := fun n ↦ -(C n + 1) ^ 2 / (4 * S n n)
  let A : ℝ := ∑ n ∈ M, ε ^ ((n : ℕ) + 1) * a n
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun n hn ↦ by
    have hc : 0 ≤ C n := (Finset.mem_filter.mp hn).2
    exact mul_nonneg (pow_nonneg hε_pos.le _)
      (quadratic_linear_upper_bound hc (hT.diag_lt_zero hc)).1.le
  have hA_zero : (∀ n : Fin d, C n < 0) → A = 0 := fun hC ↦ by
    have hM_empty : M = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun n _ ↦ not_le.mpr (hC n)
    simp [A, hM_empty]
  let b : Fin d → ℝ := fun n ↦ if 0 ≤ C n then 1 else -C n
  let Q : Finset ℝ := insert (1 : ℝ) (Finset.univ.image b)
  have hQ_ne : Q.Nonempty := Finset.insert_nonempty _ _
  let B : ℝ := Q.inf' hQ_ne id
  have hB_pos : 0 < B := by
    refine (Finset.lt_inf'_iff hQ_ne).mpr fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hy' with ⟨n, _, rfl⟩
      dsimp only [b, id]
      split_ifs with hc
      · exact zero_lt_one
      · linarith
  have hB_le : ∀ n : Fin d, B ≤ b n := fun n ↦
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ n)))
  refine ⟨ε, ⟨hε_pos, hε_lt_one⟩, A, hA_nonneg, B, hB_pos, hA_zero, fun X hX ↦ ?_⟩
  have hX' : ∀ i : Fin d, 0 ≤ X i := mem_nonnegOrthant_iff.mp hX
  let f : Fin d → Fin d → ℝ := fun n m ↦ ε ^ ((n : ℕ) + 1) * S n m * X n * X m
  have hlie :
      ODE.orbitalDeriv (trappingLyapunov d ε) (lvVectorField S C) X =
        (∑ n : Fin d, ε ^ ((n : ℕ) + 1) * (C n * X n + S n n * X n ^ 2)) +
          ∑ n : Fin d, ∑ m : Fin d, if m ≠ n then f n m else 0 := by
    rw [lieDeriv_trappingLyapunov, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [lvVectorField_apply, Matrix.mulVec, dotProduct]
    have hsplit : ∑ m : Fin d, S n m * X m =
        S n n * X n + ∑ m : Fin d, if m ≠ n then S n m * X m else 0 := by
      have hterm : ∀ m : Fin d, S n m * X m =
          (if m = n then S n m * X m else 0) + (if m ≠ n then S n m * X m else 0) :=
        fun m ↦ by by_cases hmn : m = n <;> simp [hmn]
      rw [Finset.sum_congr rfl (fun m _ ↦ hterm m), Finset.sum_add_distrib]
      simp
    rw [hsplit]
    have hmul_sum :
        ε ^ ((n : ℕ) + 1) * (X n * ∑ m : Fin d, if m ≠ n then S n m * X m else 0) =
          ∑ m : Fin d, if m ≠ n then f n m else 0 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [f]
      split_ifs <;> ring
    linarith [show ε ^ ((n : ℕ) + 1) *
        (X n * (C n + (S n n * X n + ∑ m : Fin d, if m ≠ n then S n m * X m else 0))) =
      ε ^ ((n : ℕ) + 1) * (C n * X n + S n n * X n ^ 2) +
        ε ^ ((n : ℕ) + 1) * (X n * ∑ m : Fin d, if m ≠ n then S n m * X m else 0) by ring]
  have hoff_nonpos : (∑ n : Fin d, ∑ m : Fin d, if m ≠ n then f n m else 0) ≤ 0 := by
    have hpair :
        (∑ n : Fin d, ∑ m : Fin d, if m ≠ n then f n m else 0) =
          ∑ n : Fin d, ∑ m : Fin d, if m < n then f n m + f m n else 0 := by
      have htri : (∑ n : Fin d, ∑ m : Fin d, if m ≠ n then f n m else 0) =
          (∑ n : Fin d, ∑ m : Fin d, if m < n then f n m else 0) +
            ∑ n : Fin d, ∑ m : Fin d, if n < m then f n m else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · simp [hlt, ne_of_lt hlt, not_lt.mpr hlt.le]
        · simp
        · simp [hgt, ne_of_gt hgt, not_lt.mpr hgt.le]
      rw [htri, Finset.sum_comm (f := fun n m : Fin d ↦ if n < m then f n m else 0),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    rw [hpair]
    refine Finset.sum_nonpos fun n _ ↦ Finset.sum_nonpos fun m _ ↦ ?_
    split_ifs with hmn
    · have hexp : ((m : ℕ) + 1) + ((n : ℕ) - (m : ℕ)) = (n : ℕ) + 1 := by omega
      have hfac : f n m + f m n =
          ε ^ ((m : ℕ) + 1) * (ε ^ ((n : ℕ) - (m : ℕ)) * S n m + S m n) * (X n * X m) := by
        dsimp only [f]
        rw [← hexp, pow_add]
        ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hε_pos.le _) (hε_pair m n hmn))
        (mul_nonneg (hX' n) (hX' m))
    · exact le_rfl
  have hdiag :
      (∑ n : Fin d, ε ^ ((n : ℕ) + 1) * (C n * X n + S n n * X n ^ 2)) ≤
        A - B * trappingLyapunov d ε X := by
    have hA_eq : A = ∑ n : Fin d, if 0 ≤ C n then ε ^ ((n : ℕ) + 1) * a n else 0 := by
      simp [A, M, Finset.sum_filter]
    rw [hA_eq, trappingLyapunov_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hεn : 0 ≤ ε ^ ((n : ℕ) + 1) := pow_nonneg hε_pos.le _
    by_cases hc : 0 ≤ C n
    · have hq := (quadratic_linear_upper_bound hc (hT.diag_lt_zero hc)).2 (X n)
      have hB1 : B ≤ 1 := by simpa [b, hc] using hB_le n
      have h1 := mul_le_mul_of_nonneg_left hq hεn
      have h2 := mul_le_mul_of_nonneg_right hB1 (mul_nonneg hεn (hX' n))
      simp only [hc, ↓reduceIte]
      linarith
    · have hBneg : B ≤ -C n := by simpa [b, hc] using hB_le n
      have hs := mul_nonpos_of_nonpos_of_nonneg (hT.diag_nonpos n) (sq_nonneg (X n))
      have h1 := mul_le_mul_of_nonneg_left (show C n * X n + S n n * X n ^ 2 ≤ C n * X n by
        linarith) hεn
      have h2 := mul_le_mul_of_nonneg_right hBneg (mul_nonneg hεn (hX' n))
      simp only [hc, ↓reduceIte]
      linarith
  linarith

/-- For every trophic generalized Lotka-Volterra system, there exist `ε ∈ (0, 1)`, `A ≥ 0`, and
`B > 0` such that the Lie derivative of `trappingLyapunov d ε` satisfies the affine bound
`V̇(X) ≤ A - B * V(X)` on the entire nonnegative orthant. -/
theorem trophic_trapping_lyapunov_ineq {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} (hT : IsTrophic S C) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ A ≥ 0, ∃ B > 0,
      ∀ X ∈ nonnegOrthant d,
        ODE.orbitalDeriv (trappingLyapunov d ε) (lvVectorField S C) X ≤
          A - B * trappingLyapunov d ε X := by
  obtain ⟨ε, hε, A, hA, B, hB, -, hineq⟩ := trophic_trapping_lyapunov_ineq_aux hT
  exact ⟨ε, hε, A, hA, B, hB, hineq⟩

/-- When a trophic generalized Lotka-Volterra system has all intrinsic growth rates strictly
negative, the affine Lyapunov bound holds with `A = 0`: `V̇(X) ≤ -B * V(X)` on the nonnegative
orthant. -/
theorem trophic_trapping_lyapunov_ineq_of_neg_growth {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} (hT : IsTrophic S C)
    (hC : ∀ n : Fin d, C n < 0) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ B > 0,
      ∀ X ∈ nonnegOrthant d,
        ODE.orbitalDeriv (trappingLyapunov d ε) (lvVectorField S C) X ≤
          -B * trappingLyapunov d ε X := by
  obtain ⟨ε, hε, A, -, B, hB, hA0, hineq⟩ := trophic_trapping_lyapunov_ineq_aux hT
  refine ⟨ε, hε, B, hB, fun X hX ↦ ?_⟩
  have h := hineq X hX
  rw [hA0 hC, zero_sub] at h
  linarith

end TrophicLyapunov

/-! ### Affine Differential Comparison (Grönwall Bound) -/

section DifferentialComparison

/-- Compact-interval affine Grönwall comparison: if `v` satisfies `v'(s) ≤ A - B * v(s)` with
`0 < B` on `[t₀, t₁]`, then `v(t) ≤ A / B + exp (-B * (t - t₀)) * (v(t₀) - A / B)` for all
`t ∈ [t₀, t₁]`. -/
theorem gronwall_affine_upper_bound_Icc {v v' : ℝ → ℝ} {t₀ t₁ A B : ℝ} (hB : 0 < B)
    (hd : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt v (v' s) (Icc t₀ t₁) s)
    (hle : ∀ s ∈ Icc t₀ t₁, v' s ≤ A - B * v s) :
    ∀ t ∈ Icc t₀ t₁, v t ≤ A / B + Real.exp (-B * (t - t₀)) * (v t₀ - A / B) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (B * s) * (v s - A / B)
  have hg_deriv : ∀ s ∈ Icc t₀ t₁,
      HasDerivWithinAt g
        (Real.exp (B * s) * (v' s + B * v s - A)) (Icc t₀ t₁) s := by
    intro s hs
    have hlin : HasDerivAt (fun u ↦ B * u) B s := by
      simpa using (hasDerivAt_id s).const_mul B
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (B * u))
        (Real.exp (B * s) * B) (Icc t₀ t₁) s := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp (B * s)).comp s hlin).hasDerivWithinAt
    have hprod := hexp.mul ((hd s hs).sub_const (A / B))
    have heq : Real.exp (B * s) * B * (v s - A / B) + Real.exp (B * s) * v' s =
        Real.exp (B * s) * (v' s + B * v s - A) := by
      field_simp [hB.ne']
      ring
    rwa [heq] at hprod
  have hanti : AntitoneOn g (Icc t₀ t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
      (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hle s (interior_subset hs)]))
  intro t ht
  have hmul := mul_le_mul_of_nonneg_left
    (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1) (Real.exp_pos (-B * t)).le
  have hlhs : Real.exp (-B * t) * g t = v t - A / B := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add, show -B * t + B * t = 0 by ring, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-B * t) * g t₀ = Real.exp (-B * (t - t₀)) * (v t₀ - A / B) := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hlhs, hrhs] at hmul
  linarith

/-- Half-line affine Grönwall comparison: if `v` satisfies `v'(t) ≤ A - B * v(t)` with `0 < B` for
all `t ≥ t₀`, then `v(t) ≤ A / B + exp (-B * (t - t₀)) * (v(t₀) - A / B)` for all `t ≥ t₀`. -/
theorem gronwall_affine_upper_bound {v v' : ℝ → ℝ} {t₀ A B : ℝ} (hB : 0 < B)
    (hd : ∀ t ≥ t₀, HasDerivWithinAt v (v' t) (Ici t₀) t)
    (hle : ∀ t ≥ t₀, v' t ≤ A - B * v t) :
    ∀ t ≥ t₀, v t ≤ A / B + Real.exp (-B * (t - t₀)) * (v t₀ - A / B) := fun t ht ↦
  gronwall_affine_upper_bound_Icc hB
    (fun s hs ↦ (hd s hs.1).mono Icc_subset_Ici_self)
    (fun s hs ↦ hle s hs.1) t ⟨ht, le_rfl⟩

/-- Convex-combination bound for the affine Grönwall decay profile when `0 < B` and `t₀ ≤ t`. -/
private theorem affine_decay_le_max {A B v₀ t₀ t : ℝ} (hB : 0 < B) (ht : t₀ ≤ t) :
    A / B + Real.exp (-B * (t - t₀)) * (v₀ - A / B) ≤ max (A / B) v₀ := by
  have hθ_pos : 0 ≤ Real.exp (-B * (t - t₀)) := (Real.exp_pos _).le
  have hθ_le : Real.exp (-B * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [le_max_left (A / B) v₀, le_max_right (A / B) v₀]

/-- Exponential decay `exp (-B * (t - t₀)) → 0` as `t → ∞` whenever `0 < B`. -/
private theorem tendsto_exp_neg_mul_sub {B t₀ : ℝ} (hB : 0 < B) :
    Tendsto (fun t : ℝ ↦ Real.exp (-B * (t - t₀))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <|
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hB)
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)

/-- Orbital derivative of `trappingLyapunov d ε` along a forward Lotka-Volterra trajectory. -/
private theorem hasDerivWithinAt_trappingLyapunov_traj {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} {t₀ : ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsLVTrajectory S C t₀ X) (ε : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ trappingLyapunov d ε (X s))
      (ODE.orbitalDeriv (trappingLyapunov d ε) (lvVectorField S C) (X t)) (Ici t₀) t := by
  rw [isLVTrajectory_def] at hX
  simpa [Function.comp_def] using
    (hX.mono_set (subset_univ _)).hasDerivWithinAt_comp_orbitalDeriv isOpen_univ
      (differentiable_trappingLyapunov d ε).differentiableOn ht

end DifferentialComparison

/-! ### Trapping Region Proposition, Theorem 1, and Negative-Growth Extinction -/

section MainTrappingTheorems

/-- Every trophic generalized Lotka-Volterra system admits `ε > 0` and `lam > 0` such that
`trappingLyapunov d ε` has strictly negative Lie derivative on `{X ∈ nonnegOrthant d | lam ≤ V X}`
and `trappingRegion d ε lam` is a bounded globally attracting trapping region. -/
theorem trophic_trapping_lyapunov_prop {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} (hT : IsTrophic S C) :
    ∃ ε > 0, ∃ lam > 0,
      (∀ X ∈ nonnegOrthant d, lam ≤ trappingLyapunov d ε X →
        ODE.orbitalDeriv (trappingLyapunov d ε) (lvVectorField S C) X < 0) ∧
      IsGloballyAttractingTrappingRegion S C (trappingRegion d ε lam) := by
  obtain ⟨ε, hε, A, hA, B, hB, hineq⟩ := trophic_trapping_lyapunov_ineq hT
  let lam : ℝ := A / B + 1
  have hAB_lt : A / B < lam := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := lt_of_le_of_lt (div_nonneg hA hB.le) hAB_lt
  refine ⟨ε, hε.1, lam, hlam_pos, ?_, ?_⟩
  · intro X hX hV
    have h2 := mul_le_mul_of_nonneg_left hV hB.le
    have h3 : B * lam = A + B := by dsimp only [lam]; field_simp [hB.ne']
    linarith [hineq X hX]
  · rw [isGloballyAttractingTrappingRegion_iff]
    refine ⟨isBounded_trappingRegion hε.1, fun t₀ X hX ↦ ?_⟩
    have hmem : ∀ t ≥ t₀, X t ∈ nonnegOrthant d := fun t ht ↦
      ((isLVTrajectory_iff.mp hX) t ht).1
    have hbound : ∀ t ≥ t₀,
        trappingLyapunov d ε (X t) ≤
          A / B + Real.exp (-B * (t - t₀)) * (trappingLyapunov d ε (X t₀) - A / B) :=
      gronwall_affine_upper_bound hB
        (fun t ht ↦ hasDerivWithinAt_trappingLyapunov_traj hX ε ht)
        (fun t ht ↦ hineq (X t) (hmem t ht))
    constructor
    · have hrhs_tend :
          Tendsto (fun t : ℝ ↦
            A / B + Real.exp (-B * (t - t₀)) * (trappingLyapunov d ε (X t₀) - A / B))
            atTop (𝓝 (A / B)) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_exp_neg_mul_sub (t₀ := t₀) hB).mul_const
            (trappingLyapunov d ε (X t₀) - A / B))
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hrhs_tend.eventually (Iio_mem_nhds hAB_lt))
      refine ⟨max t₀ T₁, le_max_left _ _, fun t ht ↦ ?_⟩
      have ht₀ : t₀ ≤ t := (le_max_left _ _).trans ht
      exact mem_trappingRegion_iff.mpr
        ⟨hmem t ht₀, (hbound t ht₀).trans (hT₁ t ((le_max_right _ _).trans ht)).le⟩
    · intro t₁ ht₁ hXt₁ t ht
      have hbound₁ := gronwall_affine_upper_bound hB
        (fun s hs ↦ (hasDerivWithinAt_trappingLyapunov_traj hX ε (ht₁.trans hs)).mono
          (Ici_subset_Ici.mpr ht₁))
        (fun s hs ↦ hineq (X s) (hmem s (ht₁.trans hs))) t ht
      rw [mem_trappingRegion_iff] at hXt₁ ⊢
      exact ⟨hmem t (ht₁.trans ht),
        hbound₁.trans ((affine_decay_le_max hB ht).trans (max_le hAB_lt.le hXt₁.2))⟩

/-- Every trophic generalized Lotka-Volterra system possesses a bounded globally attracting
trapping region on the nonnegative orthant. -/
theorem trophic_exists_globallyAttractingTrappingRegion {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} (hT : IsTrophic S C) :
    ∃ Γ : Set (Fin d → ℝ), IsGloballyAttractingTrappingRegion S C Γ := by
  obtain ⟨ε, _, lam, _, _, htrap⟩ := trophic_trapping_lyapunov_prop hT
  exact ⟨trappingRegion d ε lam, htrap⟩

/-- If a trophic generalized Lotka-Volterra system has all intrinsic growth rates strictly
negative, then every forward trajectory in the nonnegative orthant converges to `0` as `t → ∞`. -/
theorem trophic_all_neg_growth_tendsto_zero {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} (hT : IsTrophic S C)
    (hC : ∀ n : Fin d, C n < 0) {t₀ : ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsLVTrajectory S C t₀ X) :
    Tendsto X atTop (𝓝 0) := by
  obtain ⟨ε, hε, B, hB, hineq⟩ := trophic_trapping_lyapunov_ineq_of_neg_growth hT hC
  have hmem : ∀ t ≥ t₀, X t ∈ nonnegOrthant d := fun t ht ↦ ((isLVTrajectory_iff.mp hX) t ht).1
  have hbound : ∀ t ≥ t₀,
      trappingLyapunov d ε (X t) ≤ Real.exp (-B * (t - t₀)) * trappingLyapunov d ε (X t₀) := by
    intro t ht
    simpa using gronwall_affine_upper_bound (A := 0) hB
      (fun s hs ↦ hasDerivWithinAt_trappingLyapunov_traj hX ε hs)
      (fun s hs ↦ by linarith [hineq (X s) (hmem s hs)]) t ht
  rw [tendsto_pi_nhds]
  intro n
  have hεn_pos : 0 < ε ^ ((n : ℕ) + 1) := pow_pos hε.1 _
  have htop :
      Tendsto (fun t : ℝ ↦
        (Real.exp (-B * (t - t₀)) * trappingLyapunov d ε (X t₀)) / ε ^ ((n : ℕ) + 1))
        atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_mul_sub (t₀ := t₀) hB).mul_const
      (trappingLyapunov d ε (X t₀))).div_const (ε ^ ((n : ℕ) + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact mem_nonnegOrthant_iff.mp (hmem t ht) n
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    have hterm : ε ^ ((n : ℕ) + 1) * X t n ≤ trappingLyapunov d ε (X t) := by
      rw [trappingLyapunov_apply]
      exact Finset.single_le_sum (f := fun m : Fin d ↦ ε ^ ((m : ℕ) + 1) * X t m)
        (fun m _ ↦ mul_nonneg (pow_nonneg hε.1.le _) (mem_nonnegOrthant_iff.mp (hmem t ht) m))
        (Finset.mem_univ n)
    exact (le_div_iff₀ hεn_pos).mpr (by linarith [hterm.trans (hbound t ht)])

end MainTrappingTheorems

/-! ### Global Existence of Forward Trajectories for Trophic Systems -/

section GlobalExistence

/-- The Lotka-Volterra vector field `lvVectorField S C` is Lipschitz on every closed ball
`closedBall 0 R` (`0 ≤ R`). -/
private theorem exists_lipschitzOnWith_lvVectorField_closedBall {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (lvVectorField S C) (closedBall 0 R) := by
  let M : ℝ := ∑ i : Fin d, (|C i| + 2 * R * ∑ j : Fin d, |S i j|)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _)
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _))
  let K : ℝ≥0 := ⟨M, hM⟩
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun X hX Y hY ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖lvVectorField S C X - lvVectorField S C Y‖ ≤ M * ‖X - Y‖
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))]
  have hcoord : ∀ {Z : Fin d → ℝ}, Z ∈ closedBall 0 R → ∀ j : Fin d, |Z j| ≤ R :=
    fun {Z} hZ j ↦ by
    have h1 : |Z j| ≤ ‖Z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm Z j
    exact h1.trans (by simpa [mem_closedBall, dist_zero_right] using hZ)
  have hdiff : ∀ j : Fin d, |X j - Y j| ≤ ‖X - Y‖ := fun j ↦ by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (X - Y) j
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hdecomp : lvVectorField S C X i - lvVectorField S C Y i =
      (X i - Y i) * C i + ∑ j : Fin d, S i j * ((X i - Y i) * X j + Y i * (X j - Y j)) := by
    simp only [lvVectorField_apply, Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp]
  have hsum_bound :
      |∑ j : Fin d, S i j * ((X i - Y i) * X j + Y i * (X j - Y j))| ≤
        (2 * R * ∑ j : Fin d, |S i j|) * ‖X - Y‖ := by
    calc |∑ j : Fin d, S i j * ((X i - Y i) * X j + Y i * (X j - Y j))|
        ≤ ∑ j : Fin d, |S i j * ((X i - Y i) * X j + Y i * (X j - Y j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, |S i j| * (2 * R * ‖X - Y‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have htri := abs_add_le ((X i - Y i) * X j) (Y i * (X j - Y j))
          rw [abs_mul, abs_mul] at htri
          linarith [mul_le_mul (hdiff i) (hcoord hX j) (abs_nonneg _) (norm_nonneg _),
            mul_le_mul (hcoord hY i) (hdiff j) (abs_nonneg _) hR]
      _ = (2 * R * ∑ j : Fin d, |S i j|) * ‖X - Y‖ := by rw [← Finset.sum_mul]; ring
  have hfirst : |(X i - Y i) * C i| ≤ |C i| * ‖X - Y‖ := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hdiff i) (abs_nonneg _)
  have hsingle : |C i| + 2 * R * ∑ j : Fin d, |S i j| ≤ M :=
    Finset.single_le_sum (f := fun k : Fin d ↦ |C k| + 2 * R * ∑ j : Fin d, |S k j|)
      (fun k _ ↦ add_nonneg (abs_nonneg _)
        (mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)))
      (Finset.mem_univ i)
  calc |(X i - Y i) * C i + ∑ j : Fin d, S i j * ((X i - Y i) * X j + Y i * (X j - Y j))|
      ≤ |(X i - Y i) * C i| +
          |∑ j : Fin d, S i j * ((X i - Y i) * X j + Y i * (X j - Y j))| := abs_add_le _ _
    _ ≤ (|C i| + 2 * R * ∑ j : Fin d, |S i j|) * ‖X - Y‖ := by linarith
    _ ≤ M * ‖X - Y‖ := mul_le_mul_of_nonneg_right hsingle (norm_nonneg _)

/-- Integrating-factor representation for a scalar linear ODE `y'(s) = y(s) * r(s)` on `[0, t₁]`
with continuous rate `r : ℝ → ℝ`. -/
private theorem eq_mul_exp_integral_of_hasDerivAt_mul {y r : ℝ → ℝ} {t₁ : ℝ}
    (hr : Continuous r) (hy : ∀ s ∈ Icc 0 t₁, HasDerivAt y (y s * r s) s) :
    ∀ s ∈ Icc 0 t₁, y s = y 0 * Real.exp (∫ u in (0 : ℝ)..s, r u) := by
  let I : ℝ → ℝ := fun u ↦ ∫ x in (0 : ℝ)..u, r x
  let ψ : ℝ → ℝ := fun u ↦ y u * Real.exp (-I u)
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (r s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable 0 s)
      hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt
  have hψ_deriv : ∀ s ∈ Icc 0 t₁, HasDerivWithinAt ψ 0 (Icc 0 t₁) s := by
    intro s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (-I u)) (Real.exp (-I s) * (-r s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-I s)).comp s (hI_deriv s).neg
    have hprod := (hy s hs).mul hexp
    rw [show y s * r s * Real.exp (-I s) + y s * (Real.exp (-I s) * -r s) = 0 by ring] at hprod
    exact hprod.hasDerivWithinAt
  have hψ_cont : ContinuousOn ψ (Icc 0 t₁) := fun s hs ↦ (hψ_deriv s hs).continuousWithinAt
  have hanti : AntitoneOn ψ (Icc 0 t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁) hψ_cont
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn ψ (Icc 0 t₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁) hψ_cont
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  intro s hs
  have h0_mem : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, hs.1.trans hs.2⟩
  have hψ_eq : ψ s = y 0 := by
    have h := le_antisymm (hanti h0_mem hs hs.1) (hmono h0_mem hs hs.1)
    simpa [ψ, I] using h
  calc y s = ψ s * Real.exp (I s) := by
        dsimp only [ψ]
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = y 0 * Real.exp (I s) := by rw [hψ_eq]

/-- Unified global existence helper for trophic generalized Lotka-Volterra systems: constructs a
global forward trajectory starting at `x₀ ∈ nonnegOrthant d` whose strictly positive initial
coordinates remain strictly positive for all `t ≥ 0`. -/
private theorem trophic_exists_global_lvTrajectory_aux {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} (hT : IsTrophic S C)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ nonnegOrthant d) :
    ∃ X : ℝ → Fin d → ℝ,
      X 0 = x₀ ∧ IsLVTrajectory S C 0 X ∧
        ∀ i : Fin d, 0 < x₀ i → ∀ t ≥ 0, 0 < X t i := by
  obtain ⟨ε, hε, A, hA, B, hB, hineq⟩ := trophic_trapping_lyapunov_ineq hT
  let M : ℝ := max (A / B) (trappingLyapunov d ε x₀) + 1
  have hAB_lt_M : A / B < M := by
    dsimp only [M]; linarith [le_max_left (A / B) (trappingLyapunov d ε x₀)]
  have hVx₀_lt_M : trappingLyapunov d ε x₀ < M := by
    dsimp only [M]; linarith [le_max_right (A / B) (trappingLyapunov d ε x₀)]
  have hM_pos : 0 < M := lt_of_le_of_lt (div_nonneg hA hB.le) hAB_lt_M
  have hεd_pos : 0 < ε ^ d := pow_pos hε.1 d
  let R : ℝ := M / ε ^ d + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [div_pos hM_pos hεd_pos]
  have hball_of_V : ∀ X ∈ nonnegOrthant d, trappingLyapunov d ε X ≤ M → X ∈ ball 0 R := by
    intro X hX hV
    have hX' : ∀ i : Fin d, 0 ≤ X i := mem_nonnegOrthant_iff.mp hX
    rw [mem_ball, dist_zero_right]
    have hle : ‖X‖ ≤ M / ε ^ d := by
      rw [pi_norm_le_iff_of_nonneg (div_nonneg hM_pos.le hεd_pos.le)]
      intro n
      rw [Real.norm_eq_abs, abs_of_nonneg (hX' n)]
      have hpow : ε ^ d ≤ ε ^ ((n : ℕ) + 1) := pow_le_pow_of_le_one hε.1.le hε.2.le n.isLt
      have hterm : ε ^ ((n : ℕ) + 1) * X n ≤ trappingLyapunov d ε X := by
        rw [trappingLyapunov_apply]
        exact Finset.single_le_sum (f := fun m : Fin d ↦ ε ^ ((m : ℕ) + 1) * X m)
          (fun m _ ↦ mul_nonneg (pow_nonneg hε.1.le _) (hX' m)) (Finset.mem_univ n)
      exact (le_div_iff₀ hεd_pos).mpr
        (by linarith [(mul_le_mul_of_nonneg_right hpow (hX' n)).trans (hterm.trans hV)])
    dsimp only [R]
    linarith
  obtain ⟨K, hFlip⟩ := exists_lipschitzOnWith_lvVectorField_closedBall S C hR_pos.le
  let Fcut : (Fin d → ℝ) → Fin d → ℝ := lvVectorField S C ∘ TauCeti.radialRetraction R
  have hFcut_lip : LipschitzWith (K * 2) Fcut := hFlip.comp_radialRetraction hR_pos.le
  have hFcut_eq : ∀ {y : Fin d → ℝ}, y ∈ closedBall 0 R → Fcut y = lvVectorField S C y := by
    intro y hy
    dsimp only [Fcut, Function.comp_apply]
    rw [TauCeti.radialRetraction_of_norm_le (by simpa [mem_closedBall, dist_zero_right] using hy)]
  let γ : ℝ → Fin d → ℝ := ODE.globalSolution Fcut hFcut_lip x₀
  have hγ0 : γ 0 = x₀ := ODE.globalSolution_zero Fcut hFcut_lip x₀
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply Fcut hFcut_lip x₀
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Fcut (γ t)) t :=
    ODE.hasDerivAt_globalSolution Fcut hFcut_lip x₀
  have hcoord_rep : ∀ (t₁ : ℝ), (∀ s ∈ Icc 0 t₁, γ s ∈ closedBall 0 R) →
      ∀ i : Fin d, ∀ s ∈ Icc 0 t₁,
        γ s i = x₀ i * Real.exp (∫ u in (0 : ℝ)..s, (C i + (S *ᵥ γ u) i)) := by
    intro t₁ hball i
    let r : ℝ → ℝ := fun u ↦ C i + (S *ᵥ γ u) i
    have hr_cont : Continuous r := by
      have heq : r = fun u ↦ C i + ∑ j : Fin d, S i j * γ u j := by
        ext u; simp [r, Matrix.mulVec, dotProduct]
      have hsum_cont : ∀ s : Finset (Fin d), Continuous fun u ↦ ∑ j ∈ s, S i j * γ u j := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons j s hjs ih =>
          have hstep : (fun u ↦ ∑ x ∈ s.cons j hjs, S i x * γ u x) =
              fun u ↦ S i j * γ u j + ∑ x ∈ s, S i x * γ u x := by
            ext u; rw [Finset.sum_cons]
          rw [hstep]
          exact (continuous_const.mul ((continuous_apply j).comp hγ_cont)).add ih
      rw [heq]
      exact continuous_const.add (hsum_cont Finset.univ)
    have hy_deriv : ∀ s ∈ Icc 0 t₁, HasDerivAt (fun u ↦ γ u i) (γ s i * r s) s := by
      intro s hs
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
        (x := γ s)).comp_hasDerivAt s (hγ_deriv s)
      rw [hFcut_eq (hball s hs)] at h1
      simpa [Function.comp_def, lvVectorField_apply, r] using h1
    intro s hs
    simpa [hγ0] using eq_mul_exp_integral_of_hasDerivAt_mul hr_cont hy_deriv s hs
  have hnonneg_on : ∀ (t₁ : ℝ), (∀ s ∈ Icc 0 t₁, γ s ∈ closedBall 0 R) →
      ∀ s ∈ Icc 0 t₁, γ s ∈ nonnegOrthant d := fun t₁ hball s hs ↦
    mem_nonnegOrthant_iff.mpr fun i ↦ by
      rw [hcoord_rep t₁ hball i s hs]
      exact mul_nonneg (mem_nonnegOrthant_iff.mp hx₀ i) (Real.exp_pos _).le
  let Tset : Set ↥(Ici (0 : ℝ)) := {t | ∀ s ∈ Icc 0 t.1, γ s ∈ closedBall 0 R}
  have hTset_closed : IsClosed Tset := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro t ht
    simp only [mem_compl_iff, mem_ofPred_eq, Tset] at ht
    push Not at ht
    obtain ⟨s, hs, hsn⟩ := ht
    rcases hs.2.eq_or_lt with rfl | hst
    · obtain ⟨δ, hδ, hδ_sub⟩ :=
        Metric.isOpen_iff.mp (isClosed_closedBall.isOpen_compl.preimage hγ_cont) t.1 hsn
      refine ⟨δ, hδ, fun t' ht' ↦ ?_⟩
      simp only [mem_compl_iff, mem_ofPred_eq, Tset]
      push Not
      exact ⟨t'.1, ⟨t'.2, le_rfl⟩, hδ_sub (by simpa [Subtype.dist_eq] using ht')⟩
    · refine ⟨t.1 - s, sub_pos.mpr hst, fun t' ht' ↦ ?_⟩
      simp only [mem_compl_iff, mem_ofPred_eq, Tset]
      push Not
      have hdist : |t'.1 - t.1| < t.1 - s := by simpa [Subtype.dist_eq, Real.dist_eq] using ht'
      exact ⟨s, ⟨hs.1, by linarith [(abs_lt.mp hdist).1]⟩, hsn⟩
  have hTset_open : IsOpen Tset := by
    rw [Metric.isOpen_iff]
    intro t ht
    have hV_deriv : ∀ s ∈ Icc 0 t.1,
        HasDerivWithinAt (fun u ↦ trappingLyapunov d ε (γ u))
          (ODE.orbitalDeriv (trappingLyapunov d ε) (lvVectorField S C) (γ s)) (Icc 0 t.1) s := by
      intro s hs
      have hd : HasDerivAt γ (lvVectorField S C (γ s)) s := by
        rw [← hFcut_eq (ht s hs)]; exact hγ_deriv s
      simpa [Function.comp_def, ODE.orbitalDeriv_def] using
        ((differentiable_trappingLyapunov d ε (γ s)).hasFDerivAt.comp_hasDerivAt s
          hd).hasDerivWithinAt
    have hV_bound := gronwall_affine_upper_bound_Icc hB hV_deriv
      (fun s hs ↦ hineq (γ s) (hnonneg_on t.1 ht s hs)) t.1 ⟨t.2, le_rfl⟩
    have hV_le : trappingLyapunov d ε (γ t.1) ≤ M := by
      have h1 : trappingLyapunov d ε (γ t.1) ≤ max (A / B) (trappingLyapunov d ε x₀) := by
        simpa [hγ0] using hV_bound.trans (affine_decay_le_max hB t.2)
      exact h1.trans (by dsimp only [M]; linarith)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hγ_cont) t.1
      (hball_of_V (γ t.1) (hnonneg_on t.1 ht t.1 ⟨t.2, le_rfl⟩) hV_le)
    refine ⟨δ, hδ, fun t' ht' s hs ↦ ?_⟩
    by_cases hst : s ≤ t.1
    · exact ht s ⟨hs.1, hst⟩
    · have hdist : |t'.1 - t.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht'
      have hs_dist : dist s t.1 < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [(abs_lt.mp hdist).2, hs.2]
      exact ball_subset_closedBall (hδ_ball hs_dist)
  have h0_mem : (⟨0, le_rfl⟩ : ↥(Ici (0 : ℝ))) ∈ Tset := fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    rw [hγ0]
    exact ball_subset_closedBall (hball_of_V x₀ hx₀ hVx₀_lt_M.le)
  have hpre : PreconnectedSpace ↥(Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  have hall_ball : ∀ t ≥ 0, ∀ s ∈ Icc 0 t, γ s ∈ closedBall 0 R := fun t ht ↦
    Set.eq_univ_iff_forall.mp
      (IsClopen.eq_univ ⟨hTset_closed, hTset_open⟩ ⟨⟨0, le_rfl⟩, h0_mem⟩) ⟨t, ht⟩
  refine ⟨γ, hγ0, isLVTrajectory_iff.mpr fun t ht ↦ ?_, fun i hi t ht ↦ ?_⟩
  · refine ⟨hnonneg_on t (hall_ball t ht) t ⟨ht, le_rfl⟩, ?_⟩
    have hd := hγ_deriv t
    rw [hFcut_eq (hall_ball t ht t ⟨ht, le_rfl⟩)] at hd
    exact hd.hasDerivWithinAt
  · rw [hcoord_rep t (hall_ball t ht) i t ⟨ht, le_rfl⟩]
    exact mul_pos hi (Real.exp_pos _)

/-- Global forward existence on `nonnegOrthant d`: every initial condition in the nonnegative
orthant of a trophic generalized Lotka-Volterra system admits a global forward trajectory on
`[0, ∞)`. -/
theorem trophic_exists_global_lvTrajectory {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} (hT : IsTrophic S C)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ nonnegOrthant d) :
    ∃ X : ℝ → Fin d → ℝ, X 0 = x₀ ∧ IsLVTrajectory S C 0 X := by
  obtain ⟨X, h0, htraj, -⟩ := trophic_exists_global_lvTrajectory_aux hT hx₀
  exact ⟨X, h0, htraj⟩

/-- Global forward existence on `posOrthant d`: every initial condition in the open positive
orthant of a trophic generalized Lotka-Volterra system admits a global forward trajectory on
`[0, ∞)` that remains in `posOrthant d` for all `t ≥ 0`. -/
theorem trophic_exists_global_pos_lvTrajectory {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} (hT : IsTrophic S C)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ posOrthant d) :
    ∃ X : ℝ → Fin d → ℝ, X 0 = x₀ ∧ IsLVTrajectory S C 0 X ∧ ∀ t ≥ 0, X t ∈ posOrthant d := by
  obtain ⟨X, h0, htraj, hpos⟩ :=
    trophic_exists_global_lvTrajectory_aux hT (posOrthant_subset_nonnegOrthant d hx₀)
  exact ⟨X, h0, htraj, fun t ht ↦ mem_posOrthant_iff.mpr fun i ↦
    hpos i (mem_posOrthant_iff.mp hx₀ i) t ht⟩

end GlobalExistence

/-! ### Necessity of `(T1)` and the Classic 2D Predator-Prey Example -/

section Sharpness

/-- If `0 < C n₀` and `0 ≤ S n₀ n₀`, then any forward Lotka-Volterra trajectory supported on
coordinate `n₀` with positive initial value grows at least exponentially and tends to `+∞`. -/
theorem single_coord_trajectory_unbounded_of_T1_failure {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} {n₀ : Fin d}
    (hc : 0 < C n₀) (hs : 0 ≤ S n₀ n₀) {t₀ : ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsLVTrajectory S C t₀ X) (hx₀ : 0 < X t₀ n₀)
    (hsupp : ∀ t ≥ t₀, ∀ m : Fin d, m ≠ n₀ → X t m = 0) :
    (∀ t ≥ t₀, X t₀ n₀ * Real.exp (C n₀ * (t - t₀)) ≤ X t n₀) ∧
      Tendsto (fun t ↦ X t n₀) atTop atTop := by
  rw [isLVTrajectory_def] at hX
  let h : ℝ → ℝ := fun t ↦ Real.exp (-C n₀ * t) * X t n₀
  have h_deriv : ∀ t ≥ t₀,
      HasDerivWithinAt h
        (Real.exp (-C n₀ * t) * (S n₀ n₀ * (X t n₀) ^ 2)) (Ici t₀) t := by
    intro t ht
    have hlin : HasDerivAt (fun u ↦ -C n₀ * u) (-C n₀) t := by
      simpa using (hasDerivAt_id t).const_mul (-C n₀)
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-C n₀ * u))
        (Real.exp (-C n₀ * t) * (-C n₀)) (Ici t₀) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp (-C n₀ * t)).comp t hlin).hasDerivWithinAt
    have hcoord : HasDerivWithinAt (fun u ↦ X u n₀) (lvVectorField S C (X t) n₀) (Ici t₀) t := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) n₀).hasFDerivAt
          (x := X t)).comp_hasDerivWithinAt t (hX.hasDerivWithinAt ht)
    have hmulVec : (S *ᵥ X t) n₀ = S n₀ n₀ * X t n₀ := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_single n₀ (fun m _ hmn ↦ by rw [hsupp t ht m hmn, mul_zero])
        (fun h ↦ (h (Finset.mem_univ n₀)).elim)
    have hprod := hexp.mul hcoord
    have heq : Real.exp (-C n₀ * t) * (-C n₀) * X t n₀ +
        Real.exp (-C n₀ * t) * lvVectorField S C (X t) n₀ =
        Real.exp (-C n₀ * t) * (S n₀ n₀ * (X t n₀) ^ 2) := by
      rw [lvVectorField_apply, hmulVec]; ring
    rwa [heq] at hprod
  have hmono : MonotoneOn h (Ici t₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
      (fun t ht ↦ (h_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (h_deriv t (interior_subset ht)).mono interior_subset)
      (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg hs (sq_nonneg _)))
  have hlower : ∀ t ≥ t₀, X t₀ n₀ * Real.exp (C n₀ * (t - t₀)) ≤ X t n₀ := fun t ht ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hmono le_rfl ht ht) (Real.exp_pos (C n₀ * t)).le
    have hlhs : Real.exp (C n₀ * t) * h t₀ = X t₀ n₀ * Real.exp (C n₀ * (t - t₀)) := by
      dsimp only [h]; rw [← mul_assoc, ← Real.exp_add, mul_comm (Real.exp _)]; congr 2; ring
    have hrhs : Real.exp (C n₀ * t) * h t = X t n₀ := by
      dsimp only [h]
      rw [← mul_assoc, ← Real.exp_add, show C n₀ * t + -C n₀ * t = 0 by ring, Real.exp_zero,
        one_mul]
    rwa [hlhs, hrhs] at hmul
  refine ⟨hlower, tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop t₀] with t ht using hlower t ht) ?_⟩
  exact Tendsto.const_mul_atTop hx₀ <| Real.tendsto_exp_atTop.comp <|
    Tendsto.const_mul_atTop hc (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)

/-- When `S n₀ n₀ = 0`, the single-species exponential curve
`t ↦ Pi.single n₀ (M * exp (C n₀ * t))` (`0 ≤ M`) is a global forward Lotka-Volterra trajectory
in `nonnegOrthant d`. -/
theorem single_coord_exp_isLVTrajectory {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} {n₀ : Fin d}
    (hs : S n₀ n₀ = 0) {M : ℝ} (hM : 0 ≤ M) :
    IsLVTrajectory S C 0 (fun t ↦ Pi.single n₀ (M * Real.exp (C n₀ * t))) := by
  classical
  rw [isLVTrajectory_iff]
  intro t _
  refine ⟨mem_nonnegOrthant_iff.mpr fun i ↦ ?_, hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  · rcases eq_or_ne i n₀ with rfl | hi
    · simp [mul_nonneg hM (Real.exp_pos _).le]
    · simp [Pi.single_eq_of_ne hi]
  · rcases eq_or_ne i n₀ with rfl | hi
    · have hfun : (fun s ↦ (Pi.single i (M * Real.exp (C i * s)) : Fin d → ℝ) i) =
          fun s ↦ M * Real.exp (C i * s) := by ext s; simp
      rw [hfun]
      have hlin : HasDerivAt (fun s ↦ C i * s) (C i) t := by
        simpa using (hasDerivAt_id t).const_mul (C i)
      have hd := ((Real.hasDerivAt_exp (C i * t)).comp t hlin).const_mul M
      have hmulVec : (S *ᵥ Pi.single i (M * Real.exp (C i * t))) i = 0 := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i
          (fun j _ hjn ↦ by simp [Pi.single_eq_of_ne hjn])
          (fun h ↦ (h (Finset.mem_univ i)).elim)]
        simp [hs]
      have heq : lvVectorField S C (Pi.single i (M * Real.exp (C i * t))) i =
          M * (Real.exp (C i * t) * C i) := by
        rw [lvVectorField_apply, hmulVec]; simp only [Pi.single_eq_same, add_zero]; ring
      rw [heq]
      exact hd.hasDerivWithinAt
    · have hfun : (fun s ↦ (Pi.single n₀ (M * Real.exp (C n₀ * s)) : Fin d → ℝ) i) =
          fun _ ↦ 0 := by ext s; simp [Pi.single_eq_of_ne hi]
      rw [hfun, lvVectorField_apply, Pi.single_eq_of_ne hi, zero_mul]
      exact hasDerivWithinAt_const t _ 0

/-- Failure of `(T1)` with vanishing diagonal entry `S n₀ n₀ = 0` and `0 ≤ C n₀` rules out any
bounded globally attracting trapping region on `nonnegOrthant d`. -/
theorem not_trappingRegion_of_T1_failure {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} {n₀ : Fin d}
    (hc : 0 ≤ C n₀) (hs : S n₀ n₀ = 0) :
    ¬ ∃ Γ : Set (Fin d → ℝ), IsGloballyAttractingTrappingRegion S C Γ := by
  classical
  rintro ⟨Γ, hΓ⟩
  rw [isGloballyAttractingTrappingRegion_iff] at hΓ
  obtain ⟨R, hΓ_sub⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp hΓ.1
  let M : ℝ := max R 0 + 1
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; linarith [le_max_right R 0]
  have hR_lt_M : R < M := by dsimp only [M]; linarith [le_max_left R 0]
  let X : ℝ → Fin d → ℝ := fun t ↦ Pi.single n₀ (M * Real.exp (C n₀ * t))
  obtain ⟨⟨T, hT0, hT_mem⟩, -⟩ := hΓ.2 0 X (single_coord_exp_isLVTrajectory hs hM_nonneg)
  have hcoord : ‖X T n₀‖ ≤ R := (norm_le_pi_norm (X T) n₀).trans
    (by simpa [mem_closedBall, dist_zero_right] using hΓ_sub (hT_mem T le_rfl))
  have hexp_ge : 1 ≤ Real.exp (C n₀ * T) := Real.one_le_exp (mul_nonneg hc hT0)
  have hval : M ≤ ‖X T n₀‖ := by
    simp only [X, Pi.single_eq_same, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hM_nonneg (Real.exp_pos _).le)]
    nlinarith
  linarith

/-- Under condition `(T2)`, condition `(T1)` (equivalently `IsTrophic S C`) is both necessary and
sufficient for the existence of a bounded globally attracting trapping region. -/
theorem trophic_iff_exists_trappingRegion_of_T2 {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ}
    (hT2 : ∀ n m : Fin d, 0 < S n m → m < n ∧ S m n < 0) :
    IsTrophic S C ↔ ∃ Γ : Set (Fin d → ℝ), IsGloballyAttractingTrappingRegion S C Γ := by
  refine ⟨trophic_exists_globallyAttractingTrappingRegion, fun hex ↦ ?_⟩
  by_contra hnot
  rw [isTrophic_iff] at hnot
  have hnot1 : ¬ ∀ n : Fin d, 0 ≤ C n → S n n < 0 := fun h1 ↦ hnot ⟨h1, hT2⟩
  push Not at hnot1
  obtain ⟨n₀, hc, hs_nonneg⟩ := hnot1
  have hs_nonpos : S n₀ n₀ ≤ 0 := by
    by_contra hlt
    exact lt_irrefl n₀ (hT2 n₀ n₀ (not_le.mp hlt)).1
  exact not_trappingRegion_of_T1_failure hc (le_antisymm hs_nonpos hs_nonneg) hex

/-- Interaction matrix `[[0, s₁₂], [s₂₁, 0]]` of the classic two-dimensional Lotka-Volterra
predator-prey system. -/
def predatorPrey2DMatrix (s₁₂ s₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, s₁₂; s₂₁, 0]

/-- Definitional unfolding of `predatorPrey2DMatrix`. -/
theorem predatorPrey2DMatrix_def (s₁₂ s₂₁ : ℝ) :
    predatorPrey2DMatrix s₁₂ s₂₁ = !![0, s₁₂; s₂₁, 0] := by
  rfl

@[simp, grind =]
theorem predatorPrey2DMatrix_apply (s₁₂ s₂₁ : ℝ) (i j : Fin 2) :
    predatorPrey2DMatrix s₁₂ s₂₁ i j = ![![0, s₁₂], ![s₂₁, 0]] i j := by
  rfl

/-- Intrinsic growth-rate vector `![c₁, c₂]` of the classic two-dimensional predator-prey
system. -/
def predatorPrey2DGrowth (c₁ c₂ : ℝ) : Fin 2 → ℝ :=
  ![c₁, c₂]

/-- Definitional unfolding of `predatorPrey2DGrowth`. -/
theorem predatorPrey2DGrowth_def (c₁ c₂ : ℝ) :
    predatorPrey2DGrowth c₁ c₂ = ![c₁, c₂] := by
  rfl

@[simp, grind =]
theorem predatorPrey2DGrowth_apply (c₁ c₂ : ℝ) (i : Fin 2) :
    predatorPrey2DGrowth c₁ c₂ i = ![c₁, c₂] i := by
  rfl

/-- Standard first integral `V(x₁, x₂) = s₂₁ x₁ + c₂ log x₁ - s₁₂ x₂ - c₁ log x₂` of the classic
two-dimensional Lotka-Volterra predator-prey system on the positive quadrant. -/
noncomputable def predatorPrey2DLyapunov (c₁ c₂ s₁₂ s₂₁ : ℝ) (X : Fin 2 → ℝ) : ℝ :=
  s₂₁ * X 0 + c₂ * Real.log (X 0) - s₁₂ * X 1 - c₁ * Real.log (X 1)

/-- Definitional unfolding of `predatorPrey2DLyapunov`. -/
theorem predatorPrey2DLyapunov_def (c₁ c₂ s₁₂ s₂₁ : ℝ) :
    predatorPrey2DLyapunov c₁ c₂ s₁₂ s₂₁ =
      fun X ↦ s₂₁ * X 0 + c₂ * Real.log (X 0) - s₁₂ * X 1 - c₁ * Real.log (X 1) := by
  rfl

@[simp, grind =]
theorem predatorPrey2DLyapunov_apply (c₁ c₂ s₁₂ s₂₁ : ℝ) (X : Fin 2 → ℝ) :
    predatorPrey2DLyapunov c₁ c₂ s₁₂ s₂₁ X =
      s₂₁ * X 0 + c₂ * Real.log (X 0) - s₁₂ * X 1 - c₁ * Real.log (X 1) := by
  rfl

/-- Sharpness via the classic two-dimensional Lotka-Volterra predator-prey system
(`c₁ > 0 > c₂`, `s₂₁ > 0 > s₁₂`, `s₁₁ = s₂₂ = 0`):
1. `(T2)` holds while `(T1)` fails, so the system is not trophic;
2. `xEq = ![-c₂ / s₂₁, -c₁ / s₁₂]` is a strictly positive equilibrium;
3. `predatorPrey2DLyapunov c₁ c₂ s₁₂ s₂₁` has identically zero Lie derivative on `posOrthant 2`;
4. the exact prey-axis trajectory `t ↦ ![exp (c₁ * t), 0]` lies in `nonnegOrthant 2`, and no
   bounded globally attracting trapping region exists. -/
theorem predatorPrey2D_sharpness {c₁ c₂ s₁₂ s₂₁ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 0) (hs₂₁ : 0 < s₂₁) (hs₁₂ : s₁₂ < 0) :
    ((∀ n m : Fin 2, 0 < predatorPrey2DMatrix s₁₂ s₂₁ n m →
        m < n ∧ predatorPrey2DMatrix s₁₂ s₂₁ m n < 0) ∧
      ¬ IsTrophic (predatorPrey2DMatrix s₁₂ s₂₁) (predatorPrey2DGrowth c₁ c₂)) ∧
    ((![-c₂ / s₂₁, -c₁ / s₁₂] : Fin 2 → ℝ) ∈ posOrthant 2 ∧
      lvVectorField (predatorPrey2DMatrix s₁₂ s₂₁) (predatorPrey2DGrowth c₁ c₂)
        ![-c₂ / s₂₁, -c₁ / s₁₂] = 0) ∧
    (∀ X ∈ posOrthant 2,
      ODE.orbitalDeriv (predatorPrey2DLyapunov c₁ c₂ s₁₂ s₂₁)
        (lvVectorField (predatorPrey2DMatrix s₁₂ s₂₁) (predatorPrey2DGrowth c₁ c₂)) X = 0) ∧
    (IsLVTrajectory (predatorPrey2DMatrix s₁₂ s₂₁) (predatorPrey2DGrowth c₁ c₂) 0
        (fun t ↦ ![Real.exp (c₁ * t), 0]) ∧
      ¬ ∃ Γ : Set (Fin 2 → ℝ),
        IsGloballyAttractingTrappingRegion
          (predatorPrey2DMatrix s₁₂ s₂₁) (predatorPrey2DGrowth c₁ c₂) Γ) := by
  let S := predatorPrey2DMatrix s₁₂ s₂₁
  let C := predatorPrey2DGrowth c₁ c₂
  let V := predatorPrey2DLyapunov c₁ c₂ s₁₂ s₂₁
  have hT2 : ∀ n m : Fin 2, 0 < S n m → m < n ∧ S m n < 0 := by
    intro n m hpos
    fin_cases n <;> fin_cases m
    · simp [S] at hpos
    · simp [S] at hpos; linarith
    · exact ⟨by decide, by simpa [S] using hs₁₂⟩
    · simp [S] at hpos
  have hnotT : ¬ IsTrophic S C := fun hT ↦ by
    have h0 := hT.diag_lt_zero (n := 0) (by simpa [C] using hc₁.le)
    simp [S] at h0
  have heq_pos : (![-c₂ / s₂₁, -c₁ / s₁₂] : Fin 2 → ℝ) ∈ posOrthant 2 :=
    mem_posOrthant_iff.mpr fun i ↦ by
      fin_cases i
      · simpa using div_pos (neg_pos.mpr hc₂) hs₂₁
      · simpa using div_pos_of_neg_of_neg (neg_lt_zero.mpr hc₁) hs₁₂
  have heq_zero : lvVectorField S C ![-c₂ / s₂₁, -c₁ / s₁₂] = 0 := by
    ext i
    fin_cases i
    · simp only [lvVectorField_apply, S, C, predatorPrey2DMatrix_apply,
        predatorPrey2DGrowth_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
      simp [mul_div_cancel₀ (-c₁) hs₁₂.ne]
    · simp only [lvVectorField_apply, S, C, predatorPrey2DMatrix_apply,
        predatorPrey2DGrowth_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
      simp [mul_div_cancel₀ (-c₂) hs₂₁.ne']
  have hlie_zero : ∀ X ∈ posOrthant 2, ODE.orbitalDeriv V (lvVectorField S C) X = 0 := by
    intro X hX
    have hX0 : X 0 ≠ 0 := (mem_posOrthant_iff.mp hX 0).ne'
    have hX1 : X 1 ≠ 0 := (mem_posOrthant_iff.mp hX 1).ne'
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
    have hc0 : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Y 0) p0 X := p0.hasFDerivAt
    have hc1 : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Y 1) p1 X := p1.hasFDerivAt
    have hlog0 : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ c₂ * Real.log (Y 0))
        ((c₂ * (X 0)⁻¹) • p0) X := by
      have h : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Real.log (Y 0)) ((X 0)⁻¹ • p0) X := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hX0).comp_hasFDerivAt X hc0
      simpa [mul_smul] using h.const_mul c₂
    have hlog1 : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ c₁ * Real.log (Y 1))
        ((c₁ * (X 1)⁻¹) • p1) X := by
      have h : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Real.log (Y 1)) ((X 1)⁻¹ • p1) X := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hX1).comp_hasFDerivAt X hc1
      simpa [mul_smul] using h.const_mul c₁
    have hV_fderiv : HasFDerivAt V
        (((s₂₁ • p0) + ((c₂ * (X 0)⁻¹) • p0)) - (s₁₂ • p1) - ((c₁ * (X 1)⁻¹) • p1)) X := by
      have hV_eq : V = fun Y : Fin 2 → ℝ ↦
          s₂₁ * Y 0 + c₂ * Real.log (Y 0) - s₁₂ * Y 1 - c₁ * Real.log (Y 1) := by
        ext Y; simp [V]
      rw [hV_eq]
      exact (((hc0.const_mul s₂₁).add hlog0).sub (hc1.const_mul s₁₂)).sub hlog1
    rw [ODE.orbitalDeriv_def, hV_fderiv.fderiv]
    simp [p0, p1, lvVectorField_apply, S, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hX0, hX1]
    ring
  have haxis : IsLVTrajectory S C 0 (fun t ↦ ![Real.exp (c₁ * t), 0]) := by
    have hsingle := single_coord_exp_isLVTrajectory (S := S) (C := C) (n₀ := 0)
      (by simp [S]) zero_le_one
    have hfun : (fun t : ℝ ↦ Pi.single (0 : Fin 2) (1 * Real.exp (C 0 * t))) =
        fun t ↦ ![Real.exp (c₁ * t), 0] := by
      ext t i; fin_cases i <;> simp [C]
    rwa [hfun] at hsingle
  exact ⟨⟨hT2, hnotT⟩, ⟨heq_pos, heq_zero⟩, hlie_zero,
    ⟨haxis, not_trappingRegion_of_T1_failure (n₀ := 0) (by simpa [C] using hc₁.le) (by simp)⟩⟩

end Sharpness

end Papers.arxiv_2203_01432
