module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.SecondMomentPolytope

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Maximum Uniqueness of the Second-Moment Exponent $f(\mathbf{z})$ on $J$

This module proves that the interior critical point $\hat{\mathbf{z}}$ is the unique global
maximizer of the rate function $f(\mathbf{z})$ over the compact $9$-dimensional polytope $J$,
ruling out all interior points $\mathbf{z} \neq \hat{\mathbf{z}}$ as well as the boundary faces
$z_0 = 0$ and $z_0 = 1/2$ (Sections 2 and 3 of Delcourt–Huq–Prałat, `arXiv:2210.12103`).

## Main declarations

* `Papers.arxiv_2210_12103.exponentF_lt_of_ne_zHat`: strict global maximum uniqueness
  `exponentF z < exponentF zHat` for all `z ∈ polytopeJ` with `z ≠ zHat`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Sections 2 & 3,
critical point uniqueness and boundary face analysis).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Set Topology
open scoped BigOperators

namespace Papers.arxiv_2210_12103

/-- Expand the `12`-term entropy sum `∑ j : Fin 12, entH (groupWeights z j)`. -/
private lemma sum_entH_groupWeights (z : Fin 9 → ℝ) :
    ∑ j : Fin 12, entH (groupWeights z j) =
      entH (z 1) + entH (z 2) + entH (z 0 - z 1 - z 2) +
      entH (z 7) + entH (z 8) + entH (z 0 - z 7 - z 8) +
      entH (z 3) + entH (z 4) + entH (1 / 2 - z 0 - z 3 - z 4) +
      entH (z 5) + entH (z 6) + entH (1 / 2 - z 0 - z 5 - z 6) := by
  simp [Fin.sum_univ_succ, groupWeights_apply]
  ring

/-- Directional derivative of `exponentF` at an interior point `z` along `v : Fin 9 → ℝ`. -/
private lemma hasDerivAt_exponentF_line {z v : Fin 9 → ℝ}
    (hb1 : 0 < bLinear z) (hb2 : bLinear z < 9 / 2)
    (hw : ∀ j : Fin 12, 0 < groupWeights z j) :
    HasDerivAt (fun t : ℝ ↦ exponentF (z + t • v))
      (bLinear (v - fun _ ↦ 2) * Real.log (bLinear z / (9 / 2 - bLinear z)) -
        (v 1 + v 7 + v 3 + v 5) * Real.log 7 -
        (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
        (v 2 + v 8 + v 4 + v 6) * Real.log 2 -
        ∑ j : Fin 12, (groupWeights v j -
          (if j = 8 ∨ j = 11 then 1 / 2 else 0)) * Real.log (groupWeights z j)) 0 := by
  have hdiff_ent : ∀ (L : ℝ → ℝ) (a c : ℝ), (∀ t, L t = a + c * t) → 0 < a →
      HasDerivAt (fun t ↦ entH (L t)) (c * (Real.log a + 1)) 0 := by
    intro L a c hL ha
    have h1 : HasDerivAt L c 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add a
      convert this using 1 <;> [ext t; skip] <;> [simp [hL t]; ring]
    have h2 : HasDerivAt entH (Real.log a + 1) (L 0) := by
      rw [hL 0, mul_zero, add_zero]
      have h3 := (Real.hasDerivAt_negMulLog ha.ne').neg
      have heq : -(-Real.log a - 1) = Real.log a + 1 := by ring
      exact heq ▸ h3
    simpa [Function.comp_def, mul_comm] using h2.comp (0 : ℝ) h1
  have hb_line : ∀ t : ℝ, bLinear (z + t • v) =
      bLinear z + (bLinear (v - fun _ ↦ 2)) * t := by
    intro t
    simp only [bLinear_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hb2_line : ∀ t : ℝ, 9 / 2 - bLinear (z + t • v) =
      (9 / 2 - bLinear z) + (-(bLinear (v - fun _ ↦ 2))) * t := by
    intro t; rw [hb_line t]; ring
  have hw_line : ∀ (j : Fin 12) (t : ℝ), groupWeights (z + t • v) j =
      groupWeights z j + (groupWeights v j -
        (if j = 8 ∨ j = 11 then 1 / 2 else 0)) * t := by
    intro j t
    fin_cases j <;>
      simp [groupWeights_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      ring
  have h1 := hdiff_ent (fun t ↦ bLinear (z + t • v)) (bLinear z)
    (bLinear (v - fun _ ↦ 2)) hb_line hb1
  have h2 := hdiff_ent (fun t ↦ 9 / 2 - bLinear (z + t • v)) (9 / 2 - bLinear z)
    (-(bLinear (v - fun _ ↦ 2))) hb2_line (by linarith)
  have hsum_w : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin 12, entH (groupWeights (z + t • v) j))
      (∑ j : Fin 12, (groupWeights v j -
        (if j = 8 ∨ j = 11 then 1 / 2 else 0)) * (Real.log (groupWeights z j) + 1)) (0 : ℝ) :=
    HasDerivAt.sum (u := Finset.univ) fun j _ ↦
      hdiff_ent (fun t ↦ groupWeights (z + t • v) j) (groupWeights z j) _ (hw_line j) (hw j)
  have hlin : HasDerivAt
      (fun t : ℝ ↦ Real.log (9 * 4 * 7 * 3) - (9 / 2 : ℝ) * Real.log 9 -
        ((z + t • v) 1 + (z + t • v) 7 + (z + t • v) 3 + (z + t • v) 5) * Real.log 7 -
        ((z + t • v) 1 + (z + t • v) 7 + (z + t • v) 3 + (z + t • v) 5 +
          (z + t • v) 2 + (z + t • v) 8 + (z + t • v) 4 + (z + t • v) 6) * Real.log 3 +
        ((z + t • v) 2 + (z + t • v) 8 + (z + t • v) 4 + (z + t • v) 6) * Real.log 2)
      (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
        (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
        (v 2 + v 8 + v 4 + v 6) * Real.log 2) 0 := by
    have hid := hasDerivAt_id (0 : ℝ)
    convert (((hid.const_mul (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
        (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
        (v 2 + v 8 + v 4 + v 6) * Real.log 2)).const_add
      (Real.log (9 * 4 * 7 * 3) - (9 / 2 : ℝ) * Real.log 9 -
        (z 1 + z 7 + z 3 + z 5) * Real.log 7 -
        (z 1 + z 7 + z 3 + z 5 + z 2 + z 8 + z 4 + z 6) * Real.log 3 +
        (z 2 + z 8 + z 4 + z 6) * Real.log 2))) using 1
    · ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq]; ring
    · ring
  have htot := ((h1.add h2).add hlin).sub hsum_w
  convert htot using 1
  · ext t; simp only [exponentF_def, Pi.add_apply, Pi.sub_apply]; ring
  · have hsum_coeff : ∑ j : Fin 12,
        (groupWeights v j - (if j = 8 ∨ j = 11 then 1 / 2 else 0)) = 0 := by
      simp [Fin.sum_univ_succ, groupWeights_apply]
      ring
    have hexp_sum : ∑ j : Fin 12,
        (groupWeights v j - (if j = 8 ∨ j = 11 then 1 / 2 else 0)) *
          (Real.log (groupWeights z j) + 1) =
        ∑ j : Fin 12, (groupWeights v j - (if j = 8 ∨ j = 11 then 1 / 2 else 0)) *
          Real.log (groupWeights z j) +
        ∑ j : Fin 12, (groupWeights v j - (if j = 8 ∨ j = 11 then 1 / 2 else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hlog_div : Real.log (bLinear z / (9 / 2 - bLinear z)) =
        Real.log (bLinear z) - Real.log (9 / 2 - bLinear z) :=
      Real.log_div hb1.ne' (by linarith)
    rw [hlog_div, hexp_sum, hsum_coeff]
    ring

/-- An interior point `z ∈ polytopeJ` with strictly positive group weights remains in `polytopeJ`
under small coordinate perturbations `z + t • Pi.single i 1`. -/
private lemma mem_polytopeJ_add_single_of_pos_weights {z : Fin 9 → ℝ}
    (hw : ∀ j : Fin 12, 0 < groupWeights z j) (i : Fin 9) :
    ∃ r > 0, ∀ t : ℝ, |t| < r → z + t • Pi.single i 1 ∈ polytopeJ := by
  let m := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 12 ↦ groupWeights z j)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hw j
  have hm_le : ∀ j : Fin 12, m ≤ groupWeights z j :=
    fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  have hm_le0 := hm_le 0; have hm_le1 := hm_le 1; have hm_le2 := hm_le 2
  have hm_le3 := hm_le 3; have hm_le4 := hm_le 4; have hm_le5 := hm_le 5
  have hm_le6 := hm_le 6; have hm_le7 := hm_le 7; have hm_le8 := hm_le 8
  have hm_le9 := hm_le 9; have hm_le10 := hm_le 10; have hm_le11 := hm_le 11
  simp only [groupWeights_apply, Fin.isValue] at hm_le0 hm_le1 hm_le2 hm_le3 hm_le4 hm_le5
  simp only [groupWeights_apply, Fin.isValue] at hm_le6 hm_le7 hm_le8 hm_le9 hm_le10 hm_le11
  refine ⟨m / 2, by linarith only [hm_pos], fun t ht ↦ ?_⟩
  have ht_abs := abs_lt.mp ht
  fin_cases i <;>
    (refine ⟨fun k ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try fin_cases k) <;>
      simp [Pi.add_apply, Pi.smul_apply] <;>
      linarith only [hm_pos, ht_abs.1, ht_abs.2, hm_le0, hm_le1, hm_le2, hm_le3, hm_le4, hm_le5,
        hm_le6, hm_le7, hm_le8, hm_le9, hm_le10, hm_le11])

/-- Exponentiated stationary equations at an interior maximizer of `exponentF` on `polytopeJ`. -/
private lemma stationary_eqs_of_interior_isMaxOn {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ)
    (hw : ∀ j : Fin 12, 0 < groupWeights z j)
    (hmax : IsMaxOn exponentF polytopeJ z) :
    0 < bLinear z ∧ 0 < 9 / 2 - bLinear z ∧
      0 < z 1 ∧ 0 < z 2 ∧ 0 < z 0 - z 1 - z 2 ∧
      0 < z 7 ∧ 0 < z 8 ∧ 0 < z 0 - z 7 - z 8 ∧
      0 < z 3 ∧ 0 < z 4 ∧ 0 < 1 / 2 - z 0 - z 3 - z 4 ∧
      0 < z 5 ∧ 0 < z 6 ∧ 0 < 1 / 2 - z 0 - z 5 - z 6 ∧
      bLinear z ^ 2 * (z 0 - z 1 - z 2) = 21 * (9 / 2 - bLinear z) ^ 2 * z 1 ∧
      2 * bLinear z * (z 0 - z 1 - z 2) = 3 * (9 / 2 - bLinear z) * z 2 ∧
      bLinear z ^ 2 * (z 0 - z 7 - z 8) = 21 * (9 / 2 - bLinear z) ^ 2 * z 7 ∧
      2 * bLinear z * (z 0 - z 7 - z 8) = 3 * (9 / 2 - bLinear z) * z 8 ∧
      (9 / 2 - bLinear z) ^ 2 * (1 / 2 - z 0 - z 3 - z 4) = 21 * bLinear z ^ 2 * z 3 ∧
      2 * (9 / 2 - bLinear z) * (1 / 2 - z 0 - z 3 - z 4) = 3 * bLinear z * z 4 ∧
      (9 / 2 - bLinear z) ^ 2 * (1 / 2 - z 0 - z 5 - z 6) = 21 * bLinear z ^ 2 * z 5 ∧
      2 * (9 / 2 - bLinear z) * (1 / 2 - z 0 - z 5 - z 6) = 3 * bLinear z * z 6 ∧
      bLinear z * (1 / 2 - z 0 - z 3 - z 4) * (1 / 2 - z 0 - z 5 - z 6) =
        (9 / 2 - bLinear z) * (z 0 - z 1 - z 2) * (z 0 - z 7 - z 8) := by
  rcases hz with ⟨_, hz0_le, h12, h78, h34, h56⟩
  have hb1 : 0 < bLinear z := by
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3
    have hw4 := hw 4; have hw5 := hw 5; have hw7 := hw 7; have hw8 := hw 8
    have hw10 := hw 10; have hw11 := hw 11
    simp only [groupWeights_apply, Fin.isValue] at hw0 hw1 hw2 hw3 hw4 hw5 hw7 hw8 hw10 hw11
    rw [bLinear_def]
    linarith only [hw0, hw1, hw2, hw3, hw4, hw5, hw7, hw8, hw10, hw11]
  have hb2 : bLinear z < 9 / 2 := by
    have hw1 := hw 1; have hw2 := hw 2; have hw4 := hw 4; have hw5 := hw 5
    have hw6 := hw 6; have hw7 := hw 7; have hw9 := hw 9; have hw10 := hw 10
    simp only [groupWeights_apply, Fin.isValue] at hw1 hw2 hw4 hw5 hw6 hw7 hw9 hw10
    rw [bLinear_def]
    linarith only [hz0_le, h12, h78, hw1, hw2, hw4, hw5, hw6, hw7, hw9, hw10]
  have hderiv_zero : ∀ i : Fin 9,
      deriv (fun t : ℝ ↦ exponentF (z + t • Pi.single i 1)) 0 = 0 := by
    intro i
    obtain ⟨r, hr, hball⟩ := mem_polytopeJ_add_single_of_pos_weights hw i
    have hloc : IsLocalMax (fun t : ℝ ↦ exponentF (z + t • Pi.single i 1)) 0 := by
      rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff]
      refine ⟨Metric.ball 0 r, fun t ht ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      simpa using hmax (hball t ht)
    exact hloc.deriv_eq_zero
  have heq_i : ∀ i : Fin 9,
      bLinear (Pi.single i 1 - fun _ ↦ 2) * Real.log (bLinear z / (9 / 2 - bLinear z)) -
        ((Pi.single i 1 : Fin 9 → ℝ) 1 + (Pi.single i 1 : Fin 9 → ℝ) 7 +
          (Pi.single i 1 : Fin 9 → ℝ) 3 + (Pi.single i 1 : Fin 9 → ℝ) 5) * Real.log 7 -
        ((Pi.single i 1 : Fin 9 → ℝ) 1 + (Pi.single i 1 : Fin 9 → ℝ) 7 +
          (Pi.single i 1 : Fin 9 → ℝ) 3 + (Pi.single i 1 : Fin 9 → ℝ) 5 +
          (Pi.single i 1 : Fin 9 → ℝ) 2 + (Pi.single i 1 : Fin 9 → ℝ) 8 +
          (Pi.single i 1 : Fin 9 → ℝ) 4 + (Pi.single i 1 : Fin 9 → ℝ) 6) * Real.log 3 +
        ((Pi.single i 1 : Fin 9 → ℝ) 2 + (Pi.single i 1 : Fin 9 → ℝ) 8 +
          (Pi.single i 1 : Fin 9 → ℝ) 4 + (Pi.single i 1 : Fin 9 → ℝ) 6) * Real.log 2 -
        ∑ j : Fin 12, (groupWeights (Pi.single i 1 : Fin 9 → ℝ) j -
          (if j = 8 ∨ j = 11 then 1 / 2 else 0)) * Real.log (groupWeights z j) = 0 := by
    intro i
    rw [← (hasDerivAt_exponentF_line hb1 hb2 hw).deriv]
    exact hderiv_zero i
  have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3
  have hw4 := hw 4; have hw5 := hw 5; have hw6 := hw 6; have hw7 := hw 7
  have hw8 := hw 8; have hw9 := hw 9; have hw10 := hw 10; have hw11 := hw 11
  simp only [groupWeights_apply, Fin.isValue] at hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 hw11
  have hb_rem : 0 < 9 / 2 - bLinear z := by linarith only [hb2]
  have h1 := heq_i 1; have h2 := heq_i 2; have h3 := heq_i 3; have h4 := heq_i 4
  have h5 := heq_i 5; have h6 := heq_i 6; have h7 := heq_i 7; have h8 := heq_i 8
  have h0 := heq_i 0
  have hu12 : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  simp only [hu12, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, bLinear_def, groupWeights_apply,
    Pi.sub_apply, Pi.single_apply, Fin.isValue, ↓reduceIte] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [← bLinear_def] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hexp_sq : ∀ (a b x y : ℝ), 0 < a → 0 < b → 0 < x → 0 < y →
      2 * Real.log (a / b) - Real.log 7 - Real.log 3 - (Real.log x + -Real.log y) = 0 →
      a ^ 2 * y = 21 * b ^ 2 * x := by
    intro a b x y ha hb hx hy heq
    have hlog : Real.log ((a ^ 2 * y) / (21 * b ^ 2 * x)) = 0 := by
      rw [Real.log_div ha.ne' hb.ne'] at heq
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow,
        show (21 : ℝ) = 7 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      norm_num at heq ⊢
      linarith only [heq]
    have hq := Real.exp_log (show 0 < (a ^ 2 * y) / (21 * b ^ 2 * x) by positivity)
    rw [hlog, Real.exp_zero] at hq
    exact (div_eq_one_iff_eq (by positivity)).mp hq.symm
  have hexp_lin : ∀ (a b x y : ℝ), 0 < a → 0 < b → 0 < x → 0 < y →
      Real.log (a / b) - Real.log 3 + Real.log 2 - (Real.log x + -Real.log y) = 0 →
      2 * a * y = 3 * b * x := by
    intro a b x y ha hb hx hy heq
    have hlog : Real.log ((2 * a * y) / (3 * b * x)) = 0 := by
      rw [Real.log_div ha.ne' hb.ne'] at heq
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      linarith only [heq]
    have hq := Real.exp_log (show 0 < (2 * a * y) / (3 * b * x) by positivity)
    rw [hlog, Real.exp_zero] at hq
    exact (div_eq_one_iff_eq (by positivity)).mp hq.symm
  have hexp1 := hexp_sq (bLinear z) (9 / 2 - bLinear z) (z 1) (z 0 - z 1 - z 2)
    hb1 hb_rem hw0 hw2 h1
  have hexp2 := hexp_lin (bLinear z) (9 / 2 - bLinear z) (z 2) (z 0 - z 1 - z 2)
    hb1 hb_rem hw1 hw2 h2
  have hexp7 := hexp_sq (bLinear z) (9 / 2 - bLinear z) (z 7) (z 0 - z 7 - z 8)
    hb1 hb_rem hw3 hw5 h7
  have hexp8 := hexp_lin (bLinear z) (9 / 2 - bLinear z) (z 8) (z 0 - z 7 - z 8)
    hb1 hb_rem hw4 hw5 h8
  have h3' : 2 * Real.log ((9 / 2 - bLinear z) / bLinear z) - Real.log 7 - Real.log 3 -
      (Real.log (z 3) + -Real.log (1 / 2 - z 0 - z 3 - z 4)) = 0 := by
    rw [Real.log_div hb1.ne' hb_rem.ne'] at h3
    rw [Real.log_div hb_rem.ne' hb1.ne']
    linarith only [h3]
  have h4' : Real.log ((9 / 2 - bLinear z) / bLinear z) - Real.log 3 + Real.log 2 -
      (Real.log (z 4) + -Real.log (1 / 2 - z 0 - z 3 - z 4)) = 0 := by
    rw [Real.log_div hb1.ne' hb_rem.ne'] at h4
    rw [Real.log_div hb_rem.ne' hb1.ne']
    linarith only [h4]
  have h5' : 2 * Real.log ((9 / 2 - bLinear z) / bLinear z) - Real.log 7 - Real.log 3 -
      (Real.log (z 5) + -Real.log (1 / 2 - z 0 - z 5 - z 6)) = 0 := by
    rw [Real.log_div hb1.ne' hb_rem.ne'] at h5
    rw [Real.log_div hb_rem.ne' hb1.ne']
    linarith only [h5]
  have h6' : Real.log ((9 / 2 - bLinear z) / bLinear z) - Real.log 3 + Real.log 2 -
      (Real.log (z 6) + -Real.log (1 / 2 - z 0 - z 5 - z 6)) = 0 := by
    rw [Real.log_div hb1.ne' hb_rem.ne'] at h6
    rw [Real.log_div hb_rem.ne' hb1.ne']
    linarith only [h6]
  have hexp3 := hexp_sq (9 / 2 - bLinear z) (bLinear z) (z 3) (1 / 2 - z 0 - z 3 - z 4)
    hb_rem hb1 hw6 hw8 h3'
  have hexp4 := hexp_lin (9 / 2 - bLinear z) (bLinear z) (z 4) (1 / 2 - z 0 - z 3 - z 4)
    hb_rem hb1 hw7 hw8 h4'
  have hexp5 := hexp_sq (9 / 2 - bLinear z) (bLinear z) (z 5) (1 / 2 - z 0 - z 5 - z 6)
    hb_rem hb1 hw9 hw11 h5'
  have hexp6 := hexp_lin (9 / 2 - bLinear z) (bLinear z) (z 6) (1 / 2 - z 0 - z 5 - z 6)
    hb_rem hb1 hw10 hw11 h6'
  have hexp0 : bLinear z * (1 / 2 - z 0 - z 3 - z 4) * (1 / 2 - z 0 - z 5 - z 6) =
      (9 / 2 - bLinear z) * (z 0 - z 1 - z 2) * (z 0 - z 7 - z 8) := by
    have hlog : Real.log ((bLinear z * (1 / 2 - z 0 - z 3 - z 4) * (1 / 2 - z 0 - z 5 - z 6)) /
        ((9 / 2 - bLinear z) * (z 0 - z 1 - z 2) * (z 0 - z 7 - z 8))) = 0 := by
      rw [Real.log_div hb1.ne' hb_rem.ne'] at h0
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      linarith only [h0]
    have hq := Real.exp_log (show 0 < (bLinear z * (1 / 2 - z 0 - z 3 - z 4) *
        (1 / 2 - z 0 - z 5 - z 6)) /
        ((9 / 2 - bLinear z) * (z 0 - z 1 - z 2) * (z 0 - z 7 - z 8)) by positivity)
    rw [hlog, Real.exp_zero] at hq
    exact (div_eq_one_iff_eq (by positivity)).mp hq.symm
  exact ⟨hb1, hb_rem, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11,
    hexp1, hexp2, hexp7, hexp8, hexp3, hexp4, hexp5, hexp6, hexp0⟩

private lemma eq_zHat_of_interior_isMaxOn {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ)
    (hz0_pos : 0 < z 0) (hz0_lt : z 0 < 1 / 2)
    (hw : ∀ j : Fin 12, 0 < groupWeights z j)
    (hmax : IsMaxOn exponentF polytopeJ z) : z = zHat := by
  obtain ⟨hb1, hb_rem, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11,
    hexp1, hexp2, hexp7, hexp8, hexp3, hexp4, hexp5, hexp6, hexp0⟩ :=
    stationary_eqs_of_interior_isMaxOn hz hw hmax
  -- Symmetry `z 1 = z 7`, `z 2 = z 8`, `z 3 = z 5`, `z 4 = z 6`
  have hz2_rel : z 2 * bLinear z = 14 * (9 / 2 - bLinear z) * z 1 := by
    have hmul : (bLinear z ^ 2 * (z 0 - z 1 - z 2)) * (3 * (9 / 2 - bLinear z) * z 2) =
        (21 * (9 / 2 - bLinear z) ^ 2 * z 1) * (2 * bLinear z * (z 0 - z 1 - z 2)) := by
      rw [hexp1, hexp2]
    have hfac : (bLinear z * (9 / 2 - bLinear z) * (z 0 - z 1 - z 2)) *
        (3 * (z 2 * bLinear z - 14 * (9 / 2 - bLinear z) * z 1)) = 0 := by
      linarith only [hmul]
    rcases mul_eq_zero.mp hfac with h0' | h0'
    · exact absurd h0' (by positivity)
    · linarith only [h0']
  have hz8_rel : z 8 * bLinear z = 14 * (9 / 2 - bLinear z) * z 7 := by
    have hmul : (bLinear z ^ 2 * (z 0 - z 7 - z 8)) * (3 * (9 / 2 - bLinear z) * z 8) =
        (21 * (9 / 2 - bLinear z) ^ 2 * z 7) * (2 * bLinear z * (z 0 - z 7 - z 8)) := by
      rw [hexp7, hexp8]
    have hfac : (bLinear z * (9 / 2 - bLinear z) * (z 0 - z 7 - z 8)) *
        (3 * (z 8 * bLinear z - 14 * (9 / 2 - bLinear z) * z 7)) = 0 := by
      linarith only [hmul]
    rcases mul_eq_zero.mp hfac with h0' | h0'
    · exact absurd h0' (by positivity)
    · linarith only [h0']
  have hz1_eq_z7 : z 1 = z 7 := by
    have hres : (bLinear z ^ 2 * (z 0 - z 1 - z 2)) * z 7 =
        (bLinear z ^ 2 * (z 0 - z 7 - z 8)) * z 1 := by
      rw [hexp1, hexp7]; ring
    have hres2 : bLinear z ^ 2 * (z 0 * (z 7 - z 1) + (z 1 * z 8 - z 2 * z 7)) = 0 := by
      linarith only [hres]
    have hcross : bLinear z * (z 1 * z 8 - z 2 * z 7) = 0 := by
      calc bLinear z * (z 1 * z 8 - z 2 * z 7)
          = z 1 * (z 8 * bLinear z) - z 7 * (z 2 * bLinear z) := by ring
        _ = z 1 * (14 * (9 / 2 - bLinear z) * z 7) -
              z 7 * (14 * (9 / 2 - bLinear z) * z 1) := by rw [hz8_rel, hz2_rel]
        _ = 0 := by ring
    have hcross0 : z 1 * z 8 - z 2 * z 7 = 0 :=
      (mul_eq_zero.mp hcross).resolve_left hb1.ne'
    have hprod0 : bLinear z ^ 2 * z 0 * (z 7 - z 1) = 0 := by
      have : bLinear z ^ 2 * (z 0 * (z 7 - z 1) + 0) = 0 := hcross0 ▸ hres2
      linarith only [this]
    have hdiff0 : z 7 - z 1 = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (by positivity)
    linarith only [hdiff0]
  have hz2_eq_z8 : z 2 = z 8 := by
    have : z 2 * bLinear z = z 8 * bLinear z := by rw [hz2_rel, hz8_rel, hz1_eq_z7]
    exact mul_right_cancel₀ hb1.ne' this
  have hz4_rel : z 4 * (9 / 2 - bLinear z) = 14 * bLinear z * z 3 := by
    have hmul : ((9 / 2 - bLinear z) ^ 2 * (1 / 2 - z 0 - z 3 - z 4)) * (3 * bLinear z * z 4) =
        (21 * bLinear z ^ 2 * z 3) * (2 * (9 / 2 - bLinear z) * (1 / 2 - z 0 - z 3 - z 4)) := by
      rw [hexp3, hexp4]
    have hfac : (bLinear z * (9 / 2 - bLinear z) * (1 / 2 - z 0 - z 3 - z 4)) *
        (3 * (z 4 * (9 / 2 - bLinear z) - 14 * bLinear z * z 3)) = 0 := by
      linarith only [hmul]
    rcases mul_eq_zero.mp hfac with h0' | h0'
    · exact absurd h0' (by positivity)
    · linarith only [h0']
  have hz6_rel : z 6 * (9 / 2 - bLinear z) = 14 * bLinear z * z 5 := by
    have hmul : ((9 / 2 - bLinear z) ^ 2 * (1 / 2 - z 0 - z 5 - z 6)) * (3 * bLinear z * z 6) =
        (21 * bLinear z ^ 2 * z 5) * (2 * (9 / 2 - bLinear z) * (1 / 2 - z 0 - z 5 - z 6)) := by
      rw [hexp5, hexp6]
    have hfac : (bLinear z * (9 / 2 - bLinear z) * (1 / 2 - z 0 - z 5 - z 6)) *
        (3 * (z 6 * (9 / 2 - bLinear z) - 14 * bLinear z * z 5)) = 0 := by
      linarith only [hmul]
    rcases mul_eq_zero.mp hfac with h0' | h0'
    · exact absurd h0' (by positivity)
    · linarith only [h0']
  have hz3_eq_z5 : z 3 = z 5 := by
    have hres : ((9 / 2 - bLinear z) ^ 2 * (1 / 2 - z 0 - z 3 - z 4)) * z 5 =
        ((9 / 2 - bLinear z) ^ 2 * (1 / 2 - z 0 - z 5 - z 6)) * z 3 := by
      rw [hexp3, hexp5]; ring
    have hres2 : (9 / 2 - bLinear z) ^ 2 *
        ((1 / 2 - z 0) * (z 5 - z 3) + (z 3 * z 6 - z 4 * z 5)) = 0 := by
      linarith only [hres]
    have hcross : (9 / 2 - bLinear z) * (z 3 * z 6 - z 4 * z 5) = 0 := by
      calc (9 / 2 - bLinear z) * (z 3 * z 6 - z 4 * z 5)
          = z 3 * (z 6 * (9 / 2 - bLinear z)) - z 5 * (z 4 * (9 / 2 - bLinear z)) := by ring
        _ = z 3 * (14 * bLinear z * z 5) - z 5 * (14 * bLinear z * z 3) := by rw [hz6_rel, hz4_rel]
        _ = 0 := by ring
    have hcross0 : z 3 * z 6 - z 4 * z 5 = 0 :=
      (mul_eq_zero.mp hcross).resolve_left hb_rem.ne'
    have hprod0 : (9 / 2 - bLinear z) ^ 2 * (1 / 2 - z 0) * (z 5 - z 3) = 0 := by
      have : (9 / 2 - bLinear z) ^ 2 * ((1 / 2 - z 0) * (z 5 - z 3) + 0) = 0 := hcross0 ▸ hres2
      linarith only [this]
    have hdiff0 : z 5 - z 3 = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (by positivity)
    linarith only [hdiff0]
  have hz4_eq_z6 : z 4 = z 6 := by
    have : z 4 * (9 / 2 - bLinear z) = z 6 * (9 / 2 - bLinear z) := by
      rw [hz4_rel, hz6_rel, hz3_eq_z5]
    exact mul_right_cancel₀ hb_rem.ne' this
  -- Parameterize via `s = Real.sqrt ((9 / 2 - bLinear z) / bLinear z) > 0`
  let t : ℝ := (9 / 2 - bLinear z) / bLinear z
  have ht_pos : 0 < t := div_pos hb_rem hb1
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht_pos
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hb_sub_eq : 9 / 2 - bLinear z = s ^ 2 * bLinear z := by
    rw [hs2, div_mul_cancel₀ _ hb1.ne']
  have hc1 : z 2 = 14 * s ^ 2 * z 1 := by
    have h := hz2_rel
    rw [hb_sub_eq] at h
    exact mul_right_cancel₀ hb1.ne' (by linarith only [h])
  have hz0_eq : z 0 = (21 * s ^ 4 + 14 * s ^ 2 + 1) * z 1 := by
    have h := hexp1
    rw [hb_sub_eq, hc1] at h
    have h2 : bLinear z ^ 2 * (z 0 - (21 * s ^ 4 + 14 * s ^ 2 + 1) * z 1) = 0 := by
      calc bLinear z ^ 2 * (z 0 - (21 * s ^ 4 + 14 * s ^ 2 + 1) * z 1)
          = bLinear z ^ 2 * (z 0 - z 1 - 14 * s ^ 2 * z 1) -
              21 * (s ^ 2 * bLinear z) ^ 2 * z 1 := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by positivity))
  have hc3 : s ^ 2 * z 4 = 14 * z 3 := by
    have h := hz4_rel
    rw [hb_sub_eq] at h
    exact mul_right_cancel₀ hb1.ne' (by linarith only [h])
  have hz0_rem : 1 / 2 - z 0 = (21 / s ^ 4 + 14 / s ^ 2 + 1) * z 3 := by
    have h := hexp3
    rw [hb_sub_eq] at h
    have hz4_eq : z 4 = 14 / s ^ 2 * z 3 := by
      field_simp [hs_pos.ne']
      linarith only [hc3]
    rw [hz4_eq] at h
    have h2 : bLinear z ^ 2 * s ^ 4 * (1 / 2 - z 0 - (21 / s ^ 4 + 14 / s ^ 2 + 1) * z 3) = 0 := by
      have hdiv : s ^ 4 * ((21 / s ^ 4 + 14 / s ^ 2 + 1) * z 3) =
          (21 + 14 * s ^ 2 + s ^ 4) * z 3 := by
        field_simp [hs_pos.ne']
      calc bLinear z ^ 2 * s ^ 4 * (1 / 2 - z 0 - (21 / s ^ 4 + 14 / s ^ 2 + 1) * z 3)
          = (s ^ 2 * bLinear z) ^ 2 * (1 / 2 - z 0 - z 3 - 14 / s ^ 2 * z 3) -
              21 * bLinear z ^ 2 * z 3 := by
            have h14 : s ^ 4 * (14 / s ^ 2 * z 3) = 14 * s ^ 2 * z 3 := by
              field_simp [hs_pos.ne']
            calc bLinear z ^ 2 * s ^ 4 * (1 / 2 - z 0 - (21 / s ^ 4 + 14 / s ^ 2 + 1) * z 3)
                = bLinear z ^ 2 * (s ^ 4 * (1 / 2 - z 0) -
                    s ^ 4 * ((21 / s ^ 4 + 14 / s ^ 2 + 1) * z 3)) := by ring
              _ = bLinear z ^ 2 * (s ^ 4 * (1 / 2 - z 0) - (21 + 14 * s ^ 2 + s ^ 4) * z 3) := by
                  rw [hdiv]
              _ = (s ^ 2 * bLinear z) ^ 2 * (1 / 2 - z 0 - z 3) -
                    (s ^ 2 * bLinear z) ^ 2 * (14 / s ^ 2 * z 3) - 21 * bLinear z ^ 2 * z 3 := by
                  have : (s ^ 2 * bLinear z) ^ 2 * (14 / s ^ 2 * z 3) =
                      bLinear z ^ 2 * (s ^ 4 * (14 / s ^ 2 * z 3)) := by ring
                  rw [this, h14]
                  ring
              _ = (s ^ 2 * bLinear z) ^ 2 * (1 / 2 - z 0 - z 3 - 14 / s ^ 2 * z 3) -
                    21 * bLinear z ^ 2 * z 3 := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by positivity))
  have hc4_eq : z 3 = s ^ 9 * z 1 := by
    have h0' := hexp0
    rw [← hz1_eq_z7, ← hz2_eq_z8, ← hz3_eq_z5, ← hz4_eq_z6, hb_sub_eq] at h0'
    have hw2_eq : z 0 - z 1 - z 2 = 21 * s ^ 4 * z 1 := by
      rw [hz0_eq, hc1]; ring
    have hw8_eq : 1 / 2 - z 0 - z 3 - z 4 = 21 / s ^ 4 * z 3 := by
      have hz4_eq : z 4 = 14 / s ^ 2 * z 3 := by field_simp [hs_pos.ne']; linarith only [hc3]
      rw [hz0_rem, hz4_eq]
      field_simp [hs_pos.ne']
      ring
    rw [hw2_eq, hw8_eq] at h0'
    have hsq_eq : z 3 ^ 2 = (s ^ 9 * z 1) ^ 2 := by
      have hs8 : s ^ 8 ≠ 0 := by positivity
      have hmul : s ^ 8 * (bLinear z * (21 / s ^ 4 * z 3) * (21 / s ^ 4 * z 3)) =
          s ^ 8 * (s ^ 2 * bLinear z * (21 * s ^ 4 * z 1) * (21 * s ^ 4 * z 1)) :=
        congrArg (s ^ 8 * ·) h0'
      have hclean : (441 * bLinear z) * z 3 ^ 2 = (441 * bLinear z) * (s ^ 9 * z 1) ^ 2 := by
        have h1 : s ^ 8 * (bLinear z * (21 / s ^ 4 * z 3) * (21 / s ^ 4 * z 3)) =
            441 * bLinear z * z 3 ^ 2 := by
          field_simp [hs_pos.ne']
          ring
        rw [h1] at hmul
        linarith only [hmul]
      exact mul_left_cancel₀ (by positivity) hclean
    have hdiff : (z 3 - s ^ 9 * z 1) * (z 3 + s ^ 9 * z 1) = 0 := by linarith only [hsq_eq]
    rcases mul_eq_zero.mp hdiff with hsub | hadd
    · linarith only [hsub]
    · exact absurd hadd (by positivity)
  -- Polynomial equation in `s > 0` forcing `s = 1`
  let Q : ℝ := s ^ 9 + 14 * s ^ 7 + 21 * s ^ 5 + 21 * s ^ 4 + 14 * s ^ 2 + 1
  have hQ_pos : 0 < Q := by positivity
  have hQ_z1 : Q * z 1 = 1 / 2 := by
    have hsum : z 0 + (1 / 2 - z 0) = 1 / 2 := by ring
    rw [hz0_rem, hz0_eq, hc4_eq] at hsum
    have halg : (21 * s ^ 4 + 14 * s ^ 2 + 1) * z 1 +
        (21 / s ^ 4 + 14 / s ^ 2 + 1) * (s ^ 9 * z 1) = Q * z 1 := by
      dsimp only [Q]
      field_simp [hs_pos.ne']
      ring
    linarith only [hsum, halg]
  have hb_formula1 : bLinear z * (2 * (1 + s ^ 2)) = 9 := by
    have : bLinear z + s ^ 2 * bLinear z = 9 / 2 := by linarith only [hb_sub_eq]
    linarith only [this]
  have hb_formula2 : bLinear z =
      2 + (-4 * s ^ 9 - 28 * s ^ 7 + 21 * s ^ 4 + 42 * s ^ 2 + 5) * z 1 := by
    rw [bLinear_def, ← hz1_eq_z7, ← hz2_eq_z8, ← hz3_eq_z5, ← hz4_eq_z6, hz0_eq, hc1, hc4_eq]
    have hz4_eq : z 4 = 14 * s ^ 7 * z 1 := by
      have : s ^ 2 * z 4 = 14 * (s ^ 9 * z 1) := hc4_eq ▸ hc3
      exact mul_left_cancel₀ (by positivity : s ^ 2 ≠ 0) (by linarith only [this])
    rw [hz4_eq]
    ring
  have hpoly : (s - 1) * (19 * s ^ 6 + 19 * s ^ 5 + 5 * s ^ 4 +
      110 * s ^ 3 + 5 * s ^ 2 + 19 * s + 19) = 0 := by
    have h1_eq : (2 + (-4 * s ^ 9 - 28 * s ^ 7 + 21 * s ^ 4 + 42 * s ^ 2 + 5) * z 1) *
        (2 * (1 + s ^ 2)) * Q = 9 * Q := by
      rw [← hb_formula2, hb_formula1]
    have h2_eq : (2 + (-4 * s ^ 9 - 28 * s ^ 7 + 21 * s ^ 4 + 42 * s ^ 2 + 5) * z 1) * Q =
        2 * Q + (-4 * s ^ 9 - 28 * s ^ 7 + 21 * s ^ 4 + 42 * s ^ 2 + 5) * (Q * z 1) := by
      ring
    rw [hQ_z1] at h2_eq
    have h3_eq : (2 * Q + (-4 * s ^ 9 - 28 * s ^ 7 + 21 * s ^ 4 + 42 * s ^ 2 + 5) * (1 / 2)) *
        (2 * (1 + s ^ 2)) = 9 * Q := by
      calc (2 * Q + (-4 * s ^ 9 - 28 * s ^ 7 + 21 * s ^ 4 + 42 * s ^ 2 + 5) * (1 / 2)) *
            (2 * (1 + s ^ 2))
          = ((2 + (-4 * s ^ 9 - 28 * s ^ 7 + 21 * s ^ 4 + 42 * s ^ 2 + 5) * z 1) * Q) *
              (2 * (1 + s ^ 2)) := by rw [← h2_eq]
        _ = (2 + (-4 * s ^ 9 - 28 * s ^ 7 + 21 * s ^ 4 + 42 * s ^ 2 + 5) * z 1) *
              (2 * (1 + s ^ 2)) * Q := by ring
        _ = 9 * Q := h1_eq
    dsimp only [Q] at h3_eq
    have h4_eq : s ^ 2 * ((s - 1) * (19 * s ^ 6 + 19 * s ^ 5 + 5 * s ^ 4 +
        110 * s ^ 3 + 5 * s ^ 2 + 19 * s + 19)) = 0 := by
      calc s ^ 2 * ((s - 1) * (19 * s ^ 6 + 19 * s ^ 5 + 5 * s ^ 4 +
            110 * s ^ 3 + 5 * s ^ 2 + 19 * s + 19))
          = (2 * (s ^ 9 + 14 * s ^ 7 + 21 * s ^ 5 + 21 * s ^ 4 + 14 * s ^ 2 + 1) +
                (-4 * s ^ 9 - 28 * s ^ 7 + 21 * s ^ 4 + 42 * s ^ 2 + 5) * (1 / 2)) *
              (2 * (1 + s ^ 2)) -
            9 * (s ^ 9 + 14 * s ^ 7 + 21 * s ^ 5 + 21 * s ^ 4 + 14 * s ^ 2 + 1) := by ring
        _ = 0 := sub_eq_zero.mpr h3_eq
    exact (mul_eq_zero.mp h4_eq).resolve_left (by positivity)
  have hcofac_pos : 0 < 19 * s ^ 6 + 19 * s ^ 5 + 5 * s ^ 4 +
      110 * s ^ 3 + 5 * s ^ 2 + 19 * s + 19 := by positivity
  have hs_eq1 : s = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right hcofac_pos.ne')
  have hQ_val : Q = 72 := by dsimp only [Q]; rw [hs_eq1]; norm_num
  have hz1_val : z 1 = 1 / 144 := by
    have h72 : 72 * z 1 = 1 / 2 := hQ_val ▸ hQ_z1
    linarith only [h72]
  have hz2_val : z 2 = 7 / 72 := by rw [hc1, hs_eq1, hz1_val]; norm_num
  have hz0_val : z 0 = 1 / 4 := by rw [hz0_eq, hs_eq1, hz1_val]; norm_num
  have hz3_val : z 3 = 1 / 144 := by rw [hc4_eq, hs_eq1, hz1_val]; norm_num
  have hz4_val : z 4 = 7 / 72 := by
    have : z 4 = 14 * s ^ 7 * z 1 := by
      have : s ^ 2 * z 4 = 14 * (s ^ 9 * z 1) := hc4_eq ▸ hc3
      exact mul_left_cancel₀ (by positivity : s ^ 2 ≠ 0) (by linarith only [this])
    rw [this, hs_eq1, hz1_val]; norm_num
  ext i
  fin_cases i <;> simp [zHat_apply] <;>
    linarith only [hz0_val, hz1_val, hz2_val, hz3_val, hz4_val,
      hz1_eq_z7, hz2_eq_z8, hz3_eq_z5, hz4_eq_z6]

/-- For any positive root `u` of `105 * u ^ 2 + 14 * u - 19 = 0`,
`log(72 * (21 * u^2 + 14 * u + 1)) - (9/2) * log(2 * (1 + u)) < log(81/8)`. -/
private lemma log_quad_bound_of_root {u : ℝ} (hu_pos : 0 < u)
    (hu_quad : 105 * u ^ 2 + 14 * u - 19 = 0) :
    Real.log (72 * (21 * u ^ 2 + 14 * u + 1)) -
      (9 / 2 : ℝ) * Real.log (2 * (1 + u)) < Real.log (81 / 8) := by
  have hu_gt : 1 / 3 < u := by
    by_contra hle; push Not at hle
    have hsq : u ^ 2 ≤ (1 / 3) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self hu_pos.le hle
    linarith only [hu_quad, hsq, hle]
  have hu_lt : u < 2 / 5 := by
    by_contra hge; push Not at hge
    have hsq : (2 / 5) ^ 2 ≤ u ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (by norm_num) hge
    linarith only [hu_quad, hsq, hge]
  have hnum_lt : 72 * (21 * u ^ 2 + 14 * u + 1) < 16704 / 25 := by
    have hpoly_val : 21 * u ^ 2 + 14 * u + 1 = (24 + 56 * u) / 5 := by linarith only [hu_quad]
    rw [hpoly_val]
    linarith only [hu_lt]
  have hden_gt : (9 / 2 : ℝ) * Real.log (8 / 3) < (9 / 2 : ℝ) * Real.log (2 * (1 + u)) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by linarith only [hu_gt])) (by norm_num)
  have hlog_num : Real.log (72 * (21 * u ^ 2 + 14 * u + 1)) < Real.log (16704 / 25) :=
    Real.log_lt_log (by positivity) hnum_lt
  have h83_gt : Real.log (2048 / 27 : ℝ) < (9 / 2 : ℝ) * Real.log (8 / 3) := by
    have h4 : (9 / 2 : ℝ) * Real.log (8 / 3) =
        Real.log ((8 / 3 : ℝ) ^ (4 : ℕ)) + (1 / 2 : ℝ) * Real.log (8 / 3) := by
      rw [Real.log_pow]; norm_num; ring
    have hhalf : Real.log (3 / 2 : ℝ) < (1 / 2 : ℝ) * Real.log (8 / 3) := by
      have hsq : Real.log ((3 / 2 : ℝ) ^ (2 : ℕ)) < Real.log (8 / 3) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hsq; norm_num at hsq; linarith only [hsq]
    have hsum_eq : Real.log ((8 / 3 : ℝ) ^ (4 : ℕ)) + Real.log (3 / 2 : ℝ) =
        Real.log (2048 / 27 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    linarith only [h4, hhalf, hsum_eq]
  have hcomb : Real.log (16704 / 25 : ℝ) - Real.log (2048 / 27 : ℝ) < Real.log (81 / 8 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith only [hlog_num, hden_gt, h83_gt, hcomb]

/-- Quadratic equation `105 u^2 + 14 u - 19 = 0` satisfied by the boundary stationary ratio `u`. -/
private lemma u_quad_of_stationary {b u z3 z4 : ℝ} (hu_pos : 0 < u)
    (hb_u : b = u * (9 / 2 - b)) (hb_eq : b = 2 - 4 * z3 - 2 * z4)
    (hz4_u : z4 = 14 * u * z3) (hP_z3 : (21 * u ^ 2 + 14 * u + 1) * z3 = 1 / 2) :
    105 * u ^ 2 + 14 * u - 19 = 0 := by
  have hb1 : b * (1 + u) = 9 / 2 * u := by
    calc b * (1 + u)
        = b + u * b := by ring
      _ = u * (9 / 2 - b) + u * b := by rw [← hb_u]
      _ = 9 / 2 * u := by ring
  have hb2 : (21 * u ^ 2 + 14 * u + 1) * b = 42 * u ^ 2 + 14 * u := by
    calc (21 * u ^ 2 + 14 * u + 1) * b
        = (21 * u ^ 2 + 14 * u + 1) * (2 - 4 * z3 - 2 * z4) := by rw [hb_eq]
      _ = 2 * (21 * u ^ 2 + 14 * u + 1) -
          (4 + 28 * u) * ((21 * u ^ 2 + 14 * u + 1) * z3) := by rw [hz4_u]; ring
      _ = 2 * (21 * u ^ 2 + 14 * u + 1) - (4 + 28 * u) * (1 / 2) := by rw [hP_z3]
      _ = 42 * u ^ 2 + 14 * u := by ring
  have h1 : (42 * u ^ 2 + 14 * u) * (1 + u) = (9 / 2 * u) * (21 * u ^ 2 + 14 * u + 1) := by
    calc (42 * u ^ 2 + 14 * u) * (1 + u)
        = (21 * u ^ 2 + 14 * u + 1) * b * (1 + u) := by rw [← hb2]
      _ = (21 * u ^ 2 + 14 * u + 1) * (b * (1 + u)) := by ring
      _ = (21 * u ^ 2 + 14 * u + 1) * (9 / 2 * u) := by rw [hb1]
      _ = (9 / 2 * u) * (21 * u ^ 2 + 14 * u + 1) := by ring
  have hprod : u * (105 * u ^ 2 + 14 * u - 19) = 0 := by
    calc u * (105 * u ^ 2 + 14 * u - 19)
        = 2 * ((9 / 2 * u) * (21 * u ^ 2 + 14 * u + 1) -
            (42 * u ^ 2 + 14 * u) * (1 + u)) := by ring
      _ = 0 := by rw [h1]; ring
  exact (mul_eq_zero.mp hprod).resolve_left hu_pos.ne'

/-- Simplify `exponentF zStar` at an interior stationary point on `zStar 0 = 0`. -/
private lemma exponentF_eq_of_stationary {zStar : Fin 9 → ℝ} {u : ℝ}
    (hu_pos : 0 < u) (hb_rem_pos : 0 < 9 / 2 - bLinear zStar)
    (hw6 : 0 < zStar 3) (hw7 : 0 < zStar 4) (hw8_pos : 0 < 1 / 2 - zStar 3 - zStar 4)
    (hzS0 : zStar 0 = 0) (hzS1 : zStar 1 = 0) (hzS2 : zStar 2 = 0)
    (hzS7 : zStar 7 = 0) (hzS8 : zStar 8 = 0)
    (hb_u : bLinear zStar = u * (9 / 2 - bLinear zStar))
    (hb_eq : bLinear zStar = 2 - 2 * zStar 3 - zStar 4 - 2 * zStar 5 - zStar 6)
    (hz4_u : zStar 4 = 14 * u * zStar 3)
    (hP_z3 : (21 * u ^ 2 + 14 * u + 1) * zStar 3 = 1 / 2)
    (hz3_eq_z5 : zStar 3 = zStar 5) (hz4_eq_z6 : zStar 4 = zStar 6) :
    exponentF zStar =
      Real.log (72 * (21 * u ^ 2 + 14 * u + 1)) -
        (9 / 2 : ℝ) * Real.log (2 * (1 + u)) := by
  have hw8_u : 1 / 2 - zStar 3 - zStar 4 = 21 * u ^ 2 * zStar 3 := by
    linarith only [hP_z3, hz4_u]
  have hsum_ent :
      entH (bLinear zStar) + entH (9 / 2 - bLinear zStar) -
        (entH (zStar 3) + entH (zStar 4) + entH (1 / 2 - zStar 3 - zStar 4) +
         entH (zStar 5) + entH (zStar 6) + entH (1 / 2 - zStar 5 - zStar 6)) =
      (9 / 2 : ℝ) * Real.log (9 / 2 - bLinear zStar) + 2 * Real.log u -
        Real.log (1 / 2 - zStar 3 - zStar 4) +
        (2 * zStar 3) * Real.log 21 + (2 * zStar 4) * Real.log (3 / 2) := by
    rw [← hz3_eq_z5, ← hz4_eq_z6]
    have hz3_eq_w8 : Real.log (zStar 3) =
        Real.log (1 / 2 - zStar 3 - zStar 4) - 2 * Real.log u - Real.log 21 := by
      have : zStar 3 * (21 * u ^ 2) = 1 / 2 - zStar 3 - zStar 4 := by linarith only [hw8_u]
      rw [← this, Real.log_mul hw6.ne' (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num; ring
    have hz4_eq_w8 : Real.log (zStar 4) =
        Real.log (1 / 2 - zStar 3 - zStar 4) - Real.log u - Real.log (3 / 2) := by
      have : zStar 4 * ((3 / 2) * u) = 1 / 2 - zStar 3 - zStar 4 := by
        calc zStar 4 * ((3 / 2) * u)
            = (14 * u * zStar 3) * ((3 / 2) * u) := by rw [hz4_u]
          _ = 21 * u ^ 2 * zStar 3 := by ring
          _ = 1 / 2 - zStar 3 - zStar 4 := hw8_u.symm
      rw [← this, Real.log_mul hw7.ne' (by positivity), Real.log_mul (by norm_num) hu_pos.ne']
      ring
    have hb_log : Real.log (bLinear zStar) =
        Real.log u + Real.log (9 / 2 - bLinear zStar) := by
      conv_lhs => rw [hb_u]
      exact Real.log_mul hu_pos.ne' hb_rem_pos.ne'
    simp only [entH_def, Real.negMulLog, neg_mul, neg_neg]
    rw [hz3_eq_w8, hz4_eq_w8, hb_log]
    have hlin_b : bLinear zStar + 4 * zStar 3 + 2 * zStar 4 = 2 := by
      rw [hb_eq, ← hz3_eq_z5, ← hz4_eq_z6]; ring
    calc bLinear zStar * (Real.log u + Real.log (9 / 2 - bLinear zStar)) +
          (9 / 2 - bLinear zStar) * Real.log (9 / 2 - bLinear zStar) -
          (zStar 3 * (Real.log (1 / 2 - zStar 3 - zStar 4) - 2 * Real.log u - Real.log 21) +
           zStar 4 * (Real.log (1 / 2 - zStar 3 - zStar 4) - Real.log u - Real.log (3 / 2)) +
           (1 / 2 - zStar 3 - zStar 4) * Real.log (1 / 2 - zStar 3 - zStar 4) +
           zStar 3 * (Real.log (1 / 2 - zStar 3 - zStar 4) - 2 * Real.log u - Real.log 21) +
           zStar 4 * (Real.log (1 / 2 - zStar 3 - zStar 4) - Real.log u - Real.log (3 / 2)) +
           (1 / 2 - zStar 3 - zStar 4) * Real.log (1 / 2 - zStar 3 - zStar 4))
        = (9 / 2 : ℝ) * Real.log (9 / 2 - bLinear zStar) +
          (bLinear zStar + 4 * zStar 3 + 2 * zStar 4) * Real.log u -
          2 * (zStar 3 + zStar 4 + (1 / 2 - zStar 3 - zStar 4)) *
            Real.log (1 / 2 - zStar 3 - zStar 4) +
          (2 * zStar 3) * Real.log 21 + (2 * zStar 4) * Real.log (3 / 2) := by ring
      _ = (9 / 2 : ℝ) * Real.log (9 / 2 - bLinear zStar) + 2 * Real.log u -
          Real.log (1 / 2 - zStar 3 - zStar 4) +
          (2 * zStar 3) * Real.log 21 + (2 * zStar 4) * Real.log (3 / 2) := by
          rw [hlin_b]; ring
  have hw8_log : 2 * Real.log u - Real.log (1 / 2 - zStar 3 - zStar 4) =
      Real.log (2 * (21 * u ^ 2 + 14 * u + 1) / 21) := by
    have hw8_prod :
        (1 / 2 - zStar 3 - zStar 4) * (2 * (21 * u ^ 2 + 14 * u + 1)) = 21 * u ^ 2 := by
      calc (1 / 2 - zStar 3 - zStar 4) * (2 * (21 * u ^ 2 + 14 * u + 1))
          = (21 * u ^ 2 * zStar 3) * (2 * (21 * u ^ 2 + 14 * u + 1)) := by rw [hw8_u]
        _ = 42 * u ^ 2 * ((21 * u ^ 2 + 14 * u + 1) * zStar 3) := by ring
        _ = 42 * u ^ 2 * (1 / 2) := by rw [hP_z3]
        _ = 21 * u ^ 2 := by ring
    have hw8_div :
        u ^ 2 / (1 / 2 - zStar 3 - zStar 4) = 2 * (21 * u ^ 2 + 14 * u + 1) / 21 := by
      rw [div_eq_div_iff hw8_pos.ne' (by norm_num)]
      linarith only [hw8_prod]
    have h2log : 2 * Real.log u = Real.log (u ^ 2) := by rw [Real.log_pow]; norm_num
    rw [h2log, ← Real.log_div (by positivity) hw8_pos.ne', hw8_div]
  have hb_rem_log :
      Real.log (9 / 2 - bLinear zStar) = Real.log 9 - Real.log (2 * (1 + u)) := by
    have hpos : 0 < 2 * (1 + u) := by positivity
    have hb_rem_eq : 9 / 2 - bLinear zStar = 9 / (2 * (1 + u)) := by
      rw [eq_div_iff hpos.ne']
      calc (9 / 2 - bLinear zStar) * (2 * (1 + u))
          = 2 * ((9 / 2 - bLinear zStar) + u * (9 / 2 - bLinear zStar)) := by ring
        _ = 2 * ((9 / 2 - bLinear zStar) + bLinear zStar) := by rw [← hb_u]
        _ = 9 := by ring
    rw [hb_rem_eq, Real.log_div (by norm_num) hpos.ne']
  have hconst_log :
      Real.log (9 * 4 * 7 * 3) + Real.log (2 * (21 * u ^ 2 + 14 * u + 1) / 21) =
      Real.log (72 * (21 * u ^ 2 + 14 * u + 1)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hlog21 : Real.log 21 = Real.log 7 + Real.log 3 := by
    rw [show (21 : ℝ) = 7 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hent0 : entH 0 = 0 := by simp [entH_def]
  have hent_sum : entH (bLinear zStar) + entH (9 / 2 - bLinear zStar) =
      (entH (bLinear zStar) + entH (9 / 2 - bLinear zStar) -
        (entH (zStar 3) + entH (zStar 4) + entH (1 / 2 - zStar 3 - zStar 4) +
         entH (zStar 5) + entH (zStar 6) + entH (1 / 2 - zStar 5 - zStar 6))) +
      (entH (zStar 3) + entH (zStar 4) + entH (1 / 2 - zStar 3 - zStar 4) +
       entH (zStar 5) + entH (zStar 6) + entH (1 / 2 - zStar 5 - zStar 6)) := by ring
  rw [exponentF_def, sum_entH_groupWeights]
  simp only [hzS0, hzS1, hzS2, hzS7, hzS8, sub_zero, hent0]
  rw [hent_sum, hsum_ent, ← hz3_eq_z5, ← hz4_eq_z6, hlog21, hlog32, hb_rem_log]
  have hcomb : Real.log (9 * 4 * 7 * 3) + (2 * Real.log u - Real.log (1 / 2 - zStar 3 - zStar 4)) =
      Real.log (72 * (21 * u ^ 2 + 14 * u + 1)) := by
    rw [hw8_log, hconst_log]
  linarith only [hcomb]

/-- On the boundary face `y 0 = 0`, a face maximizer with `0 < bLinear zStar` cannot have a zero
group weight among `{ja, jb, jc}` for `(i₁, i₂) ∈ {(3, 4), (5, 6)}`. -/
private lemma faceZero_not_isMaxOn_of_zero_weight {zStar : Fin 9 → ℝ}
    (hzS : zStar ∈ polytopeJ) (hzS0 : zStar 0 = 0)
    (hzStar_max : IsMaxOn exponentF (polytopeJ ∩ {y | y 0 = 0}) zStar)
    (hb_pos : 0 < bLinear zStar)
    (i₁ i₂ : Fin 9) (ja jb jc : Fin 12)
    (hi1 : i₁ ≠ 0) (hi2 : i₂ ≠ 0) (hne : i₁ ≠ i₂)
    (hidx : (i₁ = 3 ∧ i₂ = 4) ∨ (i₁ = 5 ∧ i₂ = 6))
    (hja : ∀ y, groupWeights y ja = y i₁)
    (hjb : ∀ y, groupWeights y jb = y i₂)
    (hjc : ∀ y, groupWeights y jc = 1 / 2 - y 0 - y i₁ - y i₂)
    (hindep : ∀ j : Fin 12, j ≠ ja → j ≠ jb → j ≠ jc →
      ∀ y v : Fin 9 → ℝ, (∀ i, i ≠ i₁ → i ≠ i₂ → v i = 0) →
        groupWeights (y + v) j = groupWeights y j) :
    ¬ (groupWeights zStar ja = 0 ∨ groupWeights zStar jb = 0 ∨ groupWeights zStar jc = 0) := by
  intro htrip0
  let faceZero : Set (Fin 9 → ℝ) := polytopeJ ∩ {y | y 0 = 0}
  rcases hzS with ⟨hnn, hzS0_le, h12, h78, h34, h56⟩
  have hzS : zStar ∈ polytopeJ := ⟨hnn, hzS0_le, h12, h78, h34, h56⟩
  rw [hja, hjb, hjc] at htrip0
  simp only [hzS0, sub_zero] at htrip0
  have hsum_eq : (1 / 2 : ℝ) = 1 / 2 - zStar 0 ∧ (i₁ = 3 ∧ i₂ = 4 ∨ i₁ = 5 ∧ i₂ = 6) :=
    ⟨by linarith only [hzS0], hidx⟩
  obtain ⟨v, δ, hδ, hmem_J, hv0, hcases⟩ :=
    exists_pair_perturbation hzS hi1 hi2 hne (by norm_num) (Or.inr hsum_eq) htrip0
  have hv0_0 : v 0 = 0 := hv0 0 hi1.symm hi2.symm
  let bstep := |bLinear (zStar + 1 • v) - bLinear zStar|
  let δ' := min δ (bLinear zStar / (2 * (bstep + 1)))
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hmem_face : ∀ t ∈ Set.Icc (0 : ℝ) δ', zStar + t • v ∈ faceZero := by
    intro t ht
    refine ⟨hmem_J t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩, ?_⟩
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzS0, hv0_0]
  have hb_ray : ∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ', a ≤ bLinear (zStar + t • v) := by
    refine ⟨bLinear zStar / 2, by linarith, fun t ht ↦ ?_⟩
    have hdiff : bLinear (zStar + t • v) - bLinear zStar =
        t * (bLinear (zStar + 1 • v) - bLinear zStar) := by
      simp only [bLinear_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have habs : |t * (bLinear (zStar + 1 • v) - bLinear zStar)| ≤ bLinear zStar / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      have ht_le : t ≤ bLinear zStar / (2 * (bstep + 1)) := ht.2.trans (min_le_right _ _)
      have h1 : t * bstep ≤ (bLinear zStar / (2 * (bstep + 1))) * (bstep + 1) :=
        mul_le_mul ht_le (by linarith) (abs_nonneg _) (by positivity)
      have h2 : (bLinear zStar / (2 * (bstep + 1))) * (bstep + 1) = bLinear zStar / 2 := by
        field_simp [show bstep + 1 ≠ 0 by positivity]
      linarith
    linarith [(abs_le.mp habs).1]
  have hnn_w := (groupWeights_nonneg_and_sum hzS).1
  have hw_indep : ∀ j : Fin 12, j ≠ ja → j ≠ jb → j ≠ jc →
      (∀ t : ℝ, groupWeights (zStar + t • v) j = 0) ∨
      (∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ', a ≤ groupWeights (zStar + t • v) j) := by
    intro j h1 h2 h3
    have hconst : ∀ t : ℝ, groupWeights (zStar + t • v) j = groupWeights zStar j := by
      intro t
      exact hindep j h1 h2 h3 zStar (t • v) fun i ha hb ↦ by
        simp [Pi.smul_apply, smul_eq_mul, hv0 i ha hb]
    by_cases h0 : groupWeights zStar j = 0
    · left; intro t; rw [hconst t, h0]
    · right
      exact ⟨groupWeights zStar j,
        lt_of_le_of_ne (hnn_w j) (Ne.symm h0), fun t _ ↦ by rw [hconst t]⟩
  have hrepel_face : ∀ {j₀ : Fin 12} {r : ℝ}, 0 < r → r ≤ δ' →
      (∀ t : ℝ, groupWeights (zStar + t • v) j₀ = 1 * t) →
      (∀ j : Fin 12, j ≠ j₀ →
        (∀ t : ℝ, groupWeights (zStar + t • v) j = 0) ∨
        (∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) r, a ≤ groupWeights (zStar + t • v) j)) →
      False := by
    intro j₀ r hr hr_le hw0 hw_other
    obtain ⟨ab, hab_pos, hab_le⟩ := hb_ray
    have hw_step : ∀ (j : Fin 12) (t : ℝ),
        groupWeights (zStar + t • v) j - groupWeights zStar j =
          t * (groupWeights (zStar + 1 • v) j - groupWeights zStar j) := by
      intro j t
      fin_cases j <;> simp [groupWeights_apply] <;> ring
    have hb_step : ∀ t : ℝ,
        bLinear (zStar + t • v) - bLinear zStar =
          t * (bLinear (zStar + 1 • v) - bLinear zStar) := by
      intro t; simp only [bLinear_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hw_lip : ∀ j ∈ Finset.univ.erase j₀, ∃ M_j : ℝ, 0 ≤ M_j ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) r,
          |entH (groupWeights (zStar + t • v) j) - entH (groupWeights zStar j)| ≤ M_j * t := by
      intro j hj
      rcases hw_other j (Finset.ne_of_mem_erase hj) with h0 | ⟨aj, haj_pos, haj_le⟩
      · refine ⟨0, le_refl (0 : ℝ), fun t _ ↦ ?_⟩
        have h00 := h0 0; simp only [zero_smul, add_zero] at h00
        simp [h0, h00]
      · let Lj := |Real.log aj| + |Real.log 1| + 1
        let Dj := |groupWeights (zStar + 1 • v) j - groupWeights zStar j|
        refine ⟨Lj * Dj, by positivity, fun t ht ↦ ?_⟩
        have ht_icc : t ∈ Set.Icc (0 : ℝ) r := ⟨ht.1.le, ht.2⟩
        have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) r := ⟨le_refl (0 : ℝ), hr.le⟩
        have h_le1 : ∀ s ∈ Set.Icc (0 : ℝ) r, groupWeights (zStar + s • v) j ≤ 1 := by
          intro s hs
          have hmem_s := hmem_J s ⟨hs.1, (hs.2.trans hr_le).trans (min_le_left _ _)⟩
          have hsum := (groupWeights_nonneg_and_sum hmem_s).2
          have hnn' := (groupWeights_nonneg_and_sum hmem_s).1
          have hle_sum :
              groupWeights (zStar + s • v) j ≤ ∑ i : Fin 12, groupWeights (zStar + s • v) i :=
            Finset.single_le_sum (fun i _ ↦ hnn' i) (Finset.mem_univ j)
          linarith
        have hsub := abs_entH_sub_le_of_pos haj_pos
          ⟨haj_le t ht_icc, h_le1 t ht_icc⟩ ⟨haj_le 0 h0_icc, h_le1 0 h0_icc⟩
        simp only [zero_smul, add_zero] at hsub
        rw [hw_step j t, abs_mul, abs_of_pos ht.1] at hsub
        calc |entH (groupWeights (zStar + t • v) j) - entH (groupWeights zStar j)|
            ≤ Lj * (t * Dj) := hsub
          _ = Lj * Dj * t := by ring
    choose M_j _ hM_j using hw_lip
    let Lb := |Real.log ab| + |Real.log (9 / 2)| + 1
    let Lb' := |Real.log 1| + |Real.log (9 / 2)| + 1
    let Db := |bLinear (zStar + 1 • v) - bLinear zStar|
    let Dlin := |-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
        (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
        (v 2 + v 8 + v 4 + v 6) * Real.log 2|
    let M := (Lb + Lb') * Db + Dlin + ∑ j ∈ (Finset.univ.erase j₀).attach, M_j j.1 j.2
    let R (t : ℝ) : ℝ := exponentF (zStar + t • v) + entH (groupWeights (zStar + t • v) j₀)
    have hR_lip : ∀ t ∈ Set.Ioc (0 : ℝ) r, |R t - R 0| ≤ M * t := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) δ' := ⟨ht.1.le, ht.2.trans hr_le⟩
      have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) δ' := ⟨le_refl (0 : ℝ), hδ'.le⟩
      have hb_t := bLinear_bounds_of_mem_polytopeJ
        (hmem_J t ⟨ht.1.le, (ht.2.trans hr_le).trans (min_le_left _ _)⟩)
      have hb_0 := bLinear_bounds_of_mem_polytopeJ hzS
      have h1 := abs_entH_sub_le_of_pos hab_pos
        ⟨hab_le t ht_icc, hb_t.2⟩ ⟨hab_le 0 h0_icc, by simpa using hb_0.2⟩
      simp only [zero_smul, add_zero] at h1
      have hb_le2_face : ∀ y ∈ faceZero, bLinear y ≤ 2 := by
        intro y ⟨⟨hy_nn, _, hy12, hy78, _, _⟩, hy0⟩
        simp only [Set.mem_ofPred_eq] at hy0
        rw [bLinear_def]
        linarith only [hy0, hy_nn 1, hy_nn 2, hy_nn 3, hy_nn 4, hy_nn 5, hy_nn 6, hy_nn 7, hy_nn 8,
          hy12, hy78]
      have hb_t2 : bLinear (zStar + t • v) ≤ 2 := hb_le2_face _ (hmem_face t ht_icc)
      have hb_02 : bLinear zStar ≤ 2 := hb_le2_face _ ⟨hzS, hzS0⟩
      have h2 := abs_entH_sub_le_of_pos (a := 1) (b := 9 / 2)
        (x := 9 / 2 - bLinear (zStar + t • v)) (y := 9 / 2 - bLinear zStar)
        (zero_lt_one : (0 : ℝ) < 1)
        ⟨by linarith only [hb_t2], by linarith only [hb_t.1]⟩
        ⟨by linarith only [hb_02], by linarith only [hb_0.1]⟩
      rw [hb_step t, abs_mul, abs_of_pos ht.1] at h1
      have hb_sub : |(9 / 2 - bLinear (zStar + t • v)) - (9 / 2 - bLinear zStar)| = t * Db := by
        rw [show (9 / 2 - bLinear (zStar + t • v)) - (9 / 2 - bLinear zStar) =
          -(bLinear (zStar + t • v) - bLinear zStar) by ring, abs_neg, hb_step t, abs_mul,
          abs_of_pos ht.1]
      rw [hb_sub] at h2
      have hsum_er : (∑ j : Fin 12, entH (groupWeights (zStar + t • v) j)) -
          entH (groupWeights (zStar + t • v) j₀) =
          ∑ j ∈ Finset.univ.erase j₀, entH (groupWeights (zStar + t • v) j) :=
        (Finset.sum_erase_eq_sub (Finset.mem_univ j₀)).symm
      have hsum_er0 : (∑ j : Fin 12, entH (groupWeights zStar j)) - entH (groupWeights zStar j₀) =
          ∑ j ∈ Finset.univ.erase j₀, entH (groupWeights zStar j) :=
        (Finset.sum_erase_eq_sub (Finset.mem_univ j₀)).symm
      have hsum_sub := Finset.sum_sub_distrib (s := Finset.univ.erase j₀)
        (f := fun j ↦ entH (groupWeights (zStar + t • v) j))
        (g := fun j ↦ entH (groupWeights zStar j))
      have hR_eq : R t - R 0 =
          (entH (bLinear (zStar + t • v)) - entH (bLinear zStar)) +
          (entH (9 / 2 - bLinear (zStar + t • v)) - entH (9 / 2 - bLinear zStar)) +
          t * (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
            (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
            (v 2 + v 8 + v 4 + v 6) * Real.log 2) -
          ∑ j ∈ Finset.univ.erase j₀,
            (entH (groupWeights (zStar + t • v) j) - entH (groupWeights zStar j)) := by
        simp only [R, exponentF_def, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith only [hsum_er, hsum_er0, hsum_sub]
      rw [hR_eq]
      have htri := abs_sub ((entH (bLinear (zStar + t • v)) - entH (bLinear zStar)) +
          (entH (9 / 2 - bLinear (zStar + t • v)) - entH (9 / 2 - bLinear zStar)) +
          t * (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
            (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
            (v 2 + v 8 + v 4 + v 6) * Real.log 2))
        (∑ j ∈ Finset.univ.erase j₀,
          (entH (groupWeights (zStar + t • v) j) - entH (groupWeights zStar j)))
      have htri2 := abs_add_le ((entH (bLinear (zStar + t • v)) - entH (bLinear zStar)) +
          (entH (9 / 2 - bLinear (zStar + t • v)) - entH (9 / 2 - bLinear zStar)))
        (t * (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
          (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
          (v 2 + v 8 + v 4 + v 6) * Real.log 2))
      have htri3 := abs_add_le (entH (bLinear (zStar + t • v)) - entH (bLinear zStar))
        (entH (9 / 2 - bLinear (zStar + t • v)) - entH (9 / 2 - bLinear zStar))
      have hsum_bd : |∑ j ∈ Finset.univ.erase j₀,
          (entH (groupWeights (zStar + t • v) j) - entH (groupWeights zStar j))| ≤
          (∑ j ∈ (Finset.univ.erase j₀).attach, M_j j.1 j.2) * t := by
        calc |∑ j ∈ Finset.univ.erase j₀,
                (entH (groupWeights (zStar + t • v) j) - entH (groupWeights zStar j))|
            ≤ ∑ j ∈ Finset.univ.erase j₀,
                |entH (groupWeights (zStar + t • v) j) - entH (groupWeights zStar j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ (Finset.univ.erase j₀).attach,
                |entH (groupWeights (zStar + t • v) j.1) - entH (groupWeights zStar j.1)| :=
              (Finset.sum_attach _ _).symm
          _ ≤ ∑ j ∈ (Finset.univ.erase j₀).attach, M_j j.1 j.2 * t :=
              Finset.sum_le_sum fun j _ ↦ hM_j j.1 j.2 t ht
          _ = (∑ j ∈ (Finset.univ.erase j₀).attach, M_j j.1 j.2) * t := (Finset.sum_mul _ _ _).symm
      have hlin_abs : |t * (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
          (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
          (v 2 + v 8 + v 4 + v 6) * Real.log 2)| = Dlin * t := by
        rw [abs_mul, abs_of_pos ht.1, mul_comm]
      dsimp only [M, Lb, Lb', Db, Dlin]
      linarith only [h1, h2, htri, htri2, htri3, hsum_bd, hlin_abs]
    obtain ⟨t, ht, hlt'⟩ :=
      exists_pos_lt_of_entH_repulsion (zero_lt_one : (0 : ℝ) < 1) hr hw0 hR_lip
    have hle_max := hzStar_max (hmem_face t ⟨ht.1.le, ht.2.trans hr_le⟩)
    simp only [Set.mem_ofPred_eq] at hle_max
    dsimp only [R] at hlt'
    simp only [add_sub_cancel_right, zero_smul, add_zero] at hlt'
    exact not_lt_of_ge hle_max hlt'
  have hja_nn : 0 ≤ zStar i₁ := hnn i₁
  have hjb_nn : 0 ≤ zStar i₂ := hnn i₂
  have hjc_nn : 0 ≤ 1 / 2 - zStar i₁ - zStar i₂ := by
    rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hw_indep_r : ∀ {r : ℝ}, r ≤ δ' → ∀ j : Fin 12, j ≠ ja → j ≠ jb → j ≠ jc →
      (∀ t : ℝ, groupWeights (zStar + t • v) j = 0) ∨
      (∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) r, a ≤ groupWeights (zStar + t • v) j) := by
    intro r hr_le j h1 h2 h3
    exact (hw_indep j h1 h2 h3).imp_right fun ⟨a, ha, hle⟩ ↦
      ⟨a, ha, fun t ht ↦ hle t ⟨ht.1, ht.2.trans hr_le⟩⟩
  rcases hcases with ⟨hz1, hv1, hv2⟩ | ⟨hz2, hv2, hv1⟩ | ⟨hz3, ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩⟩
  · rcases hv2 with hv2_0 | hv2_neg
    · have hpos_c : 0 < 1 / 2 - zStar i₁ - zStar i₂ := by
        by_contra hle
        have h0 : 1 / 2 - zStar i₁ - zStar i₂ = 0 := le_antisymm (not_lt.mp hle) hjc_nn
        have h2 := (groupWeights_nonneg_and_sum (hmem_J δ' ⟨hδ'.le, min_le_left _ _⟩)).1 jc
        simp [hjc, hzS0, hv0_0, hz1, hv1, hv2_0] at h2
        linarith
      let r := min δ' ((1 / 2 - zStar i₁ - zStar i₂) / 2)
      refine hrepel_face (j₀ := ja) (r := r) (lt_min hδ' (by linarith)) (min_le_left _ _)
        (fun t ↦ by simp [hja, hz1, hv1]) fun j hj ↦ ?_
      by_cases hjb_eq : j = jb
      · rw [hjb_eq]
        by_cases hz2_0 : zStar i₂ = 0
        · left; intro t; simp [hjb, hz2_0, hv2_0]
        · right; refine ⟨zStar i₂, lt_of_le_of_ne hjb_nn (Ne.symm hz2_0), fun t _ ↦ ?_⟩
          simp [hjb, hv2_0]
      · by_cases hjc_eq : j = jc
        · rw [hjc_eq]
          right; refine ⟨(1 / 2 - zStar i₁ - zStar i₂) / 2, by linarith, fun t ht ↦ ?_⟩
          simp only [hjc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzS0, hv0_0, hz1, hv1, hv2_0]
          have htr : t ≤ (1 / 2 - zStar i₁ - zStar i₂) / 2 := ht.2.trans (min_le_right _ _)
          linarith
        · exact hw_indep_r (min_le_left _ _) j hj hjb_eq hjc_eq
    · have hpos_b : 0 < zStar i₂ := by
        by_contra hle
        have hz2_0 : zStar i₂ = 0 := le_antisymm (not_lt.mp hle) hjb_nn
        have hnn_d := (hmem_J δ' ⟨hδ'.le, min_le_left _ _⟩).1 i₂
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz2_0, hv2_neg] at hnn_d
        linarith
      let r := min δ' (zStar i₂ / 2)
      refine hrepel_face (j₀ := ja) (r := r) (lt_min hδ' (by linarith)) (min_le_left _ _)
        (fun t ↦ by simp [hja, hz1, hv1]) fun j hj ↦ ?_
      by_cases hjb_eq : j = jb
      · rw [hjb_eq]
        right; refine ⟨zStar i₂ / 2, by linarith, fun t ht ↦ ?_⟩
        simp only [hjb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv2_neg]
        have htr : t ≤ zStar i₂ / 2 := ht.2.trans (min_le_right _ _)
        linarith
      · by_cases hjc_eq : j = jc
        · rw [hjc_eq]
          by_cases hjc_0 : 1 / 2 - zStar i₁ - zStar i₂ = 0
          · left; intro t; simp [hjc, hzS0, hv0_0, hz1, hv1, hv2_neg]; linarith
          · right; refine ⟨1 / 2 - zStar i₁ - zStar i₂,
              lt_of_le_of_ne hjc_nn (Ne.symm hjc_0), fun t _ ↦ ?_⟩
            simp only [hjc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzS0, hv0_0, hz1, hv1,
              hv2_neg]
            linarith
        · exact hw_indep_r (min_le_left _ _) j hj hjb_eq hjc_eq
  · rcases hv1 with hv1_0 | hv1_neg
    · have hpos_c : 0 < 1 / 2 - zStar i₁ - zStar i₂ := by
        by_contra hle
        have h0 : 1 / 2 - zStar i₁ - zStar i₂ = 0 := le_antisymm (not_lt.mp hle) hjc_nn
        have h2 := (groupWeights_nonneg_and_sum (hmem_J δ' ⟨hδ'.le, min_le_left _ _⟩)).1 jc
        simp [hjc, hzS0, hv0_0, hz2, hv2, hv1_0] at h2
        linarith
      let r := min δ' ((1 / 2 - zStar i₁ - zStar i₂) / 2)
      refine hrepel_face (j₀ := jb) (r := r) (lt_min hδ' (by linarith)) (min_le_left _ _)
        (fun t ↦ by simp [hjb, hz2, hv2]) fun j hj ↦ ?_
      by_cases hja_eq : j = ja
      · rw [hja_eq]
        by_cases hz1_0 : zStar i₁ = 0
        · left; intro t; simp [hja, hz1_0, hv1_0]
        · right; refine ⟨zStar i₁, lt_of_le_of_ne hja_nn (Ne.symm hz1_0), fun t _ ↦ ?_⟩
          simp [hja, hv1_0]
      · by_cases hjc_eq : j = jc
        · rw [hjc_eq]
          right; refine ⟨(1 / 2 - zStar i₁ - zStar i₂) / 2, by linarith, fun t ht ↦ ?_⟩
          simp only [hjc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzS0, hv0_0, hz2, hv2, hv1_0]
          have htr : t ≤ (1 / 2 - zStar i₁ - zStar i₂) / 2 := ht.2.trans (min_le_right _ _)
          linarith
        · exact hw_indep_r (min_le_left _ _) j hja_eq hj hjc_eq
    · have hpos_a : 0 < zStar i₁ := by
        by_contra hle
        have hz1_0 : zStar i₁ = 0 := le_antisymm (not_lt.mp hle) hja_nn
        have hnn_d := (hmem_J δ' ⟨hδ'.le, min_le_left _ _⟩).1 i₁
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz1_0, hv1_neg] at hnn_d
        linarith
      let r := min δ' (zStar i₁ / 2)
      refine hrepel_face (j₀ := jb) (r := r) (lt_min hδ' (by linarith)) (min_le_left _ _)
        (fun t ↦ by simp [hjb, hz2, hv2]) fun j hj ↦ ?_
      by_cases hja_eq : j = ja
      · rw [hja_eq]
        right; refine ⟨zStar i₁ / 2, by linarith, fun t ht ↦ ?_⟩
        simp only [hja, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1_neg]
        have htr : t ≤ zStar i₁ / 2 := ht.2.trans (min_le_right _ _)
        linarith
      · by_cases hjc_eq : j = jc
        · rw [hjc_eq]
          by_cases hjc_0 : 1 / 2 - zStar i₁ - zStar i₂ = 0
          · left; intro t; simp [hjc, hzS0, hv0_0, hz2, hv2, hv1_neg]; linarith
          · right; refine ⟨1 / 2 - zStar i₁ - zStar i₂,
              lt_of_le_of_ne hjc_nn (Ne.symm hjc_0), fun t _ ↦ ?_⟩
            simp only [hjc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzS0, hv0_0, hz2, hv2,
              hv1_neg]
            linarith
        · exact hw_indep_r (min_le_left _ _) j hja_eq hj hjc_eq
  · have hpos_a : 0 < zStar i₁ := by
      by_contra hle
      have hz1_0 : zStar i₁ = 0 := le_antisymm (not_lt.mp hle) hja_nn
      have hnn_d := (hmem_J δ' ⟨hδ'.le, min_le_left _ _⟩).1 i₁
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz1_0, hv1] at hnn_d
      linarith
    let r := min δ' (zStar i₁ / 2)
    refine hrepel_face (j₀ := jc) (r := r) (lt_min hδ' (by linarith)) (min_le_left _ _)
      (fun t ↦ by simp [hjc, hzS0, hv0_0, hv1, hv2]; linarith) fun j hj ↦ ?_
    by_cases hja_eq : j = ja
    · rw [hja_eq]
      right; refine ⟨zStar i₁ / 2, by linarith, fun t ht ↦ ?_⟩
      simp only [hja, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1]
      have htr : t ≤ zStar i₁ / 2 := ht.2.trans (min_le_right _ _)
      linarith
    · by_cases hjb_eq : j = jb
      · rw [hjb_eq]
        by_cases hz2_0 : zStar i₂ = 0
        · left; intro t; simp [hjb, hz2_0, hv2]
        · right; refine ⟨zStar i₂, lt_of_le_of_ne hjb_nn (Ne.symm hz2_0), fun t _ ↦ ?_⟩
          simp [hjb, hv2]
      · exact hw_indep_r (min_le_left _ _) j hja_eq hjb_eq hj
  · have hpos_b : 0 < zStar i₂ := by
      by_contra hle
      have hz2_0 : zStar i₂ = 0 := le_antisymm (not_lt.mp hle) hjb_nn
      have hnn_d := (hmem_J δ' ⟨hδ'.le, min_le_left _ _⟩).1 i₂
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz2_0, hv2] at hnn_d
      linarith
    let r := min δ' (zStar i₂ / 2)
    refine hrepel_face (j₀ := jc) (r := r) (lt_min hδ' (by linarith)) (min_le_left _ _)
      (fun t ↦ by simp [hjc, hzS0, hv0_0, hv1, hv2]; linarith) fun j hj ↦ ?_
    by_cases hja_eq : j = ja
    · rw [hja_eq]
      by_cases hz1_0 : zStar i₁ = 0
      · left; intro t; simp [hja, hz1_0, hv1]
      · right; refine ⟨zStar i₁, lt_of_le_of_ne hja_nn (Ne.symm hz1_0), fun t _ ↦ ?_⟩
        simp [hja, hv1]
    · by_cases hjb_eq : j = jb
      · rw [hjb_eq]
        right; refine ⟨zStar i₂ / 2, by linarith, fun t ht ↦ ?_⟩
        simp only [hjb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv2]
        have htr : t ≤ zStar i₂ / 2 := ht.2.trans (min_le_right _ _)
        linarith
      · exact hw_indep_r (min_le_left _ _) j hja_eq hjb_eq hj

/-- On the boundary face `z 0 = 0`, `exponentF z < Real.log (81 / 8)`. -/
private lemma exponentF_lt_of_z0_eq_zero {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ) (hz0 : z 0 = 0) :
    exponentF z < Real.log (81 / 8) := by
  let faceZero : Set (Fin 9 → ℝ) := polytopeJ ∩ {y | y 0 = 0}
  have hcomp_face : IsCompact faceZero :=
    compact_polytopeJ.inter_right (isClosed_eq (continuous_apply 0) continuous_const)
  have hne_face : faceZero.Nonempty := ⟨fun _ ↦ 0, ⟨⟨fun _ ↦ le_refl 0, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl⟩⟩
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
    hcomp_face.exists_isMaxOn hne_face continuous_exponentF.continuousOn
  suffices hlt : exponentF zStar < Real.log (81 / 8) from
    lt_of_le_of_lt (hzStar_max ⟨hz, hz0⟩) hlt
  rcases hzStar_mem with ⟨hzS, hzS0⟩
  simp only [Set.mem_ofPred_eq] at hzS0
  rcases hzS with ⟨hnn, hzS0_le, h12, h78, h34, h56⟩
  have hzS : zStar ∈ polytopeJ := ⟨hnn, hzS0_le, h12, h78, h34, h56⟩
  have hzS1 : zStar 1 = 0 := by linarith [hnn 1, hnn 2]
  have hzS2 : zStar 2 = 0 := by linarith [hnn 1, hnn 2]
  have hzS7 : zStar 7 = 0 := by linarith [hnn 7, hnn 8]
  have hzS8 : zStar 8 = 0 := by linarith [hnn 7, hnn 8]
  have hb_eq : bLinear zStar = 2 - 2 * zStar 3 - zStar 4 - 2 * zStar 5 - zStar 6 := by
    rw [bLinear_def, hzS0, hzS1, hzS2, hzS7, hzS8]; ring
  have hb_nn : 0 ≤ bLinear zStar := by linarith [hnn 3, hnn 4, hnn 5, hnn 6]
  have hb_le2 : bLinear zStar ≤ 2 := by linarith [hnn 3, hnn 4, hnn 5, hnn 6]
  by_cases hb0 : bLinear zStar = 0
  · -- Corner `zStar 3 = 1/2, zStar 4 = 0, zStar 5 = 1/2, zStar 6 = 0`
    have hzS4 : zStar 4 = 0 := by linarith [hnn 3, hnn 4, hnn 5, hnn 6]
    have hzS6 : zStar 6 = 0 := by linarith [hnn 3, hnn 4, hnn 5, hnn 6]
    have hzS3 : zStar 3 = 1 / 2 := by linarith [hnn 3, hnn 5]
    have hzS5 : zStar 5 = 1 / 2 := by linarith [hnn 3, hnn 5]
    have hexp_val : exponentF zStar =
        Real.log 36 - (7 / 2 : ℝ) * Real.log 2 := by
      rw [exponentF_def, sum_entH_groupWeights]
      simp only [entH_def, Real.negMulLog, neg_mul, neg_neg, hb0, hzS0, hzS1, hzS2, hzS3, hzS4,
        hzS5, hzS6, hzS7, hzS8]
      norm_num
      have hlog9 : Real.log 9 = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlog756 : Real.log 756 = Real.log 36 + Real.log 7 + Real.log 3 := by
        have h1 : Real.log 756 = Real.log ((36 * 7) * 3) := by norm_num
        rw [h1, Real.log_mul (by norm_num : (36 * 7 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
          Real.log_mul (by norm_num : (36 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0)]
      rw [Real.log_div (by norm_num : (9 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_one, hlog9, hlog756]
      ring
    rw [hexp_val]
    have hlog_bound : Real.log 36 - (7 / 2 : ℝ) * Real.log 2 <
        Real.log (36 / 8 : ℝ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h36 : Real.log 36 - (3 : ℝ) * Real.log 2 = Real.log (36 / 8 : ℝ) := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
        norm_num
      linarith only [hlog2_pos, h36]
    exact lt_of_lt_of_le hlog_bound (Real.log_le_log (by norm_num) (by norm_num))
  · -- `0 < bLinear zStar ≤ 2`, so `0 < bLinear zStar` and `5 / 2 ≤ 9 / 2 - bLinear zStar`
    have hb_pos : 0 < bLinear zStar := lt_of_le_of_ne hb_nn (Ne.symm hb0)
    have hb_rem_ge : 5 / 2 ≤ 9 / 2 - bLinear zStar := by linarith
    have hno34 := faceZero_not_isMaxOn_of_zero_weight hzS hzS0 hzStar_max hb_pos
      3 4 6 7 8 (by decide) (by decide) (by decide)
      (Or.inl ⟨rfl, rfl⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun j h6 h7 h8 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h6) <;> (try exact absurd rfl h7) <;>
          (try exact absurd rfl h8) <;>
          simp [groupWeights_apply, hv 0 (by decide) (by decide),
            hv 1 (by decide) (by decide), hv 2 (by decide) (by decide),
            hv 5 (by decide) (by decide), hv 6 (by decide) (by decide),
            hv 7 (by decide) (by decide), hv 8 (by decide) (by decide)])
    have hno56 := faceZero_not_isMaxOn_of_zero_weight hzS hzS0 hzStar_max hb_pos
      5 6 9 10 11 (by decide) (by decide) (by decide)
      (Or.inr ⟨rfl, rfl⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun j h9 h10 h11 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h9) <;> (try exact absurd rfl h10) <;>
          (try exact absurd rfl h11) <;>
          simp [groupWeights_apply, hv 0 (by decide) (by decide),
            hv 1 (by decide) (by decide), hv 2 (by decide) (by decide),
            hv 3 (by decide) (by decide), hv 4 (by decide) (by decide),
            hv 7 (by decide) (by decide), hv 8 (by decide) (by decide)])
    push Not at hno34 hno56
    simp only [groupWeights_apply, Fin.isValue] at hno34 hno56
    have hzS0' : zStar 0 = 0 := hzS0
    rw [hzS0'] at hno34 hno56
    have hw6 : 0 < zStar 3 := lt_of_le_of_ne (hnn 3) (Ne.symm hno34.1)
    have hw7 : 0 < zStar 4 := lt_of_le_of_ne (hnn 4) (Ne.symm hno34.2.1)
    have hw8 : 0 < 1 / 2 - 0 - zStar 3 - zStar 4 :=
      lt_of_le_of_ne (by linarith) (Ne.symm hno34.2.2)
    have hw9 : 0 < zStar 5 := lt_of_le_of_ne (hnn 5) (Ne.symm hno56.1)
    have hw10 : 0 < zStar 6 := lt_of_le_of_ne (hnn 6) (Ne.symm hno56.2.1)
    have hw11 : 0 < 1 / 2 - 0 - zStar 5 - zStar 6 :=
      lt_of_le_of_ne (by linarith) (Ne.symm hno56.2.2)
    -- Interior stationary equations on `faceZero` for `i ∈ {3, 4, 5, 6}`
    have hstat : ∀ i : Fin 9, i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 →
        deriv (fun t : ℝ ↦ exponentF (zStar + t • Pi.single i 1)) 0 = 0 := by
      intro i hi
      let m := min (min (min (zStar 3) (zStar 4)) (1 / 2 - 0 - zStar 3 - zStar 4))
        (min (min (zStar 5) (zStar 6)) (1 / 2 - 0 - zStar 5 - zStar 6))
      have hm_pos : 0 < m := lt_min (lt_min (lt_min hw6 hw7) hw8) (lt_min (lt_min hw9 hw10) hw11)
      have hm_le6 : m ≤ zStar 3 :=
        le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hm_le7 : m ≤ zStar 4 :=
        le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      have hm_le8 : m ≤ 1 / 2 - 0 - zStar 3 - zStar 4 :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      have hm_le9 : m ≤ zStar 5 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hm_le10 : m ≤ zStar 6 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      have hm_le11 : m ≤ 1 / 2 - 0 - zStar 5 - zStar 6 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hloc : IsLocalMax (fun t : ℝ ↦ exponentF (zStar + t • Pi.single i 1)) 0 := by
        rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff]
        refine ⟨Metric.ball 0 (m / 2), fun t ht ↦ ?_,
          Metric.isOpen_ball, Metric.mem_ball_self (by linarith)⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        have ht_abs := abs_lt.mp ht
        have hmem_t : zStar + t • Pi.single i 1 ∈ faceZero := by
          rcases hi with rfl | rfl | rfl | rfl <;>
            refine ⟨⟨fun k ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
            (try fin_cases k) <;>
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hzS0, hzS1, hzS2, hzS7, hzS8] <;>
            linarith only [ht_abs.1, ht_abs.2, hm_le6, hm_le7, hm_le8, hm_le9, hm_le10, hm_le11]
        simpa using hzStar_max hmem_t
      exact hloc.deriv_eq_zero
    have hdiff_face : ∀ (i : Fin 9) (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6),
        HasDerivAt (fun t : ℝ ↦ exponentF (zStar + t • Pi.single i 1))
          (bLinear ((Pi.single i 1 : Fin 9 → ℝ) - fun _ ↦ 2) *
              Real.log (bLinear zStar / (9 / 2 - bLinear zStar)) -
            ((Pi.single i 1 : Fin 9 → ℝ) 3 + (Pi.single i 1 : Fin 9 → ℝ) 5) * Real.log 7 -
            ((Pi.single i 1 : Fin 9 → ℝ) 3 + (Pi.single i 1 : Fin 9 → ℝ) 5 +
              (Pi.single i 1 : Fin 9 → ℝ) 4 + (Pi.single i 1 : Fin 9 → ℝ) 6) * Real.log 3 +
            ((Pi.single i 1 : Fin 9 → ℝ) 4 + (Pi.single i 1 : Fin 9 → ℝ) 6) * Real.log 2 -
            ((Pi.single i 1 : Fin 9 → ℝ) 3 * Real.log (zStar 3) +
              (Pi.single i 1 : Fin 9 → ℝ) 4 * Real.log (zStar 4) +
              (-(Pi.single i 1 : Fin 9 → ℝ) 3 - (Pi.single i 1 : Fin 9 → ℝ) 4) *
                Real.log (1 / 2 - zStar 3 - zStar 4) +
              (Pi.single i 1 : Fin 9 → ℝ) 5 * Real.log (zStar 5) +
              (Pi.single i 1 : Fin 9 → ℝ) 6 * Real.log (zStar 6) +
              (-(Pi.single i 1 : Fin 9 → ℝ) 5 - (Pi.single i 1 : Fin 9 → ℝ) 6) *
                Real.log (1 / 2 - zStar 5 - zStar 6))) 0 := by
      intro i hi
      let v : Fin 9 → ℝ := Pi.single i 1
      have hv01278 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 7 = 0 ∧ v 8 = 0 := by
        rcases hi with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [v]
      have hdiff_ent : ∀ (L : ℝ → ℝ) (a c : ℝ), (∀ t, L t = a + c * t) → 0 < a →
          HasDerivAt (fun t ↦ entH (L t)) (c * (Real.log a + 1)) 0 := by
        intro L a c hL ha
        have h1 : HasDerivAt L c 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add a
          convert this using 1 <;> [ext t; skip] <;> [simp [hL t]; ring]
        have h2 : HasDerivAt entH (Real.log a + 1) (L 0) := by
          rw [hL 0, mul_zero, add_zero]
          have h3 := (Real.hasDerivAt_negMulLog ha.ne').neg
          have heq : -(-Real.log a - 1) = Real.log a + 1 := by ring
          exact heq ▸ h3
        simpa [Function.comp_def, mul_comm] using h2.comp (0 : ℝ) h1
      have hb_line : ∀ t : ℝ, bLinear (zStar + t • v) =
          bLinear zStar + (bLinear (v - fun _ ↦ 2)) * t := by
        intro t
        simp only [bLinear_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have hb2_line : ∀ t : ℝ, 9 / 2 - bLinear (zStar + t • v) =
          (9 / 2 - bLinear zStar) + (-(bLinear (v - fun _ ↦ 2))) * t := by
        intro t; rw [hb_line t]; ring
      have h1 := hdiff_ent (fun t ↦ bLinear (zStar + t • v)) (bLinear zStar)
        (bLinear (v - fun _ ↦ 2)) hb_line hb_pos
      have h2 := hdiff_ent (fun t ↦ 9 / 2 - bLinear (zStar + t • v)) (9 / 2 - bLinear zStar)
        (-(bLinear (v - fun _ ↦ 2))) hb2_line (by linarith)
      have h3 := hdiff_ent (fun t ↦ (zStar + t • v) 3) (zStar 3) (v 3)
        (fun t ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) hw6
      have h4 := hdiff_ent (fun t ↦ (zStar + t • v) 4) (zStar 4) (v 4)
        (fun t ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) hw7
      have h8' := hdiff_ent (fun t ↦ 1 / 2 - (zStar + t • v) 3 - (zStar + t • v) 4)
        (1 / 2 - zStar 3 - zStar 4) (-v 3 - v 4)
        (fun t ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) (by linarith)
      have h5 := hdiff_ent (fun t ↦ (zStar + t • v) 5) (zStar 5) (v 5)
        (fun t ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) hw9
      have h6 := hdiff_ent (fun t ↦ (zStar + t • v) 6) (zStar 6) (v 6)
        (fun t ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) hw10
      have h11' := hdiff_ent (fun t ↦ 1 / 2 - (zStar + t • v) 5 - (zStar + t • v) 6)
        (1 / 2 - zStar 5 - zStar 6) (-v 5 - v 6)
        (fun t ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) (by linarith)
      have hlin : HasDerivAt
          (fun t : ℝ ↦ Real.log (9 * 4 * 7 * 3) - (9 / 2 : ℝ) * Real.log 9 -
            ((zStar + t • v) 3 + (zStar + t • v) 5) * Real.log 7 -
            ((zStar + t • v) 3 + (zStar + t • v) 5 +
              (zStar + t • v) 4 + (zStar + t • v) 6) * Real.log 3 +
            ((zStar + t • v) 4 + (zStar + t • v) 6) * Real.log 2)
          (-(v 3 + v 5) * Real.log 7 - (v 3 + v 5 + v 4 + v 6) * Real.log 3 +
            (v 4 + v 6) * Real.log 2) 0 := by
        have hid := hasDerivAt_id (0 : ℝ)
        convert (((hid.const_mul (-(v 3 + v 5) * Real.log 7 -
            (v 3 + v 5 + v 4 + v 6) * Real.log 3 + (v 4 + v 6) * Real.log 2)).const_add
          (Real.log (9 * 4 * 7 * 3) - (9 / 2 : ℝ) * Real.log 9 -
            (zStar 3 + zStar 5) * Real.log 7 -
            (zStar 3 + zStar 5 + zStar 4 + zStar 6) * Real.log 3 +
            (zStar 4 + zStar 6) * Real.log 2))) using 1
        · ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq]; ring
        · ring
      have htot := ((h1.add h2).add hlin).sub (((((h3.add h4).add h8').add h5).add h6).add h11')
      convert htot using 1
      · ext t
        rcases hv01278 with ⟨hv0, hv1, hv2, hv7, hv8⟩
        rcases groupWeights_apply (zStar + t • Pi.single i 1) with
          ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11⟩
        dsimp only [v] at hv0 hv1 hv2 hv7 hv8 ⊢
        have hu12 : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by
          decide
        rw [exponentF_def, hu12]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
        rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11]
        simp only [entH_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hzS0, hzS1, hzS2, hzS7, hzS8, hv0, hv1, hv2, hv7, hv8]
        norm_num
        ring
      · rw [Real.log_div hb_pos.ne' (by linarith)]
        ring
    have heq3 := (hdiff_face 3 (Or.inl rfl)).deriv.symm.trans (hstat 3 (Or.inl rfl))
    have heq4 := (hdiff_face 4 (Or.inr (Or.inl rfl))).deriv.symm.trans
      (hstat 4 (Or.inr (Or.inl rfl)))
    have heq5 := (hdiff_face 5 (Or.inr (Or.inr (Or.inl rfl)))).deriv.symm.trans
      (hstat 5 (Or.inr (Or.inr (Or.inl rfl))))
    have heq6 := (hdiff_face 6 (Or.inr (Or.inr (Or.inr rfl)))).deriv.symm.trans
      (hstat 6 (Or.inr (Or.inr (Or.inr rfl))))
    simp only [bLinear_def, Pi.sub_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      at heq3 heq4 heq5 heq6
    norm_num at heq3 heq4 heq5 heq6
    have hb_fold : 2 * zStar 1 + 2 * zStar 7 + zStar 2 - zStar 4 - zStar 6 + zStar 8 + 2 +
        zStar 0 - 2 * zStar 3 - 2 * zStar 5 = bLinear zStar := by
      rw [bLinear_def]
    rw [hb_fold] at heq3 heq4 heq5 heq6
    have hw8_pos : 0 < 1 / 2 - zStar 3 - zStar 4 := by linarith only [hw8]
    have hw11_pos : 0 < 1 / 2 - zStar 5 - zStar 6 := by linarith only [hw11]
    have hb_rem_pos : 0 < 9 / 2 - bLinear zStar := by linarith only [hb_rem_ge]
    have hexp_sq : ∀ (z3 z4 : ℝ), 0 < z3 → 0 < 1 / 2 - z3 - z4 →
        -(2 * Real.log (bLinear zStar / (9 / 2 - bLinear zStar))) -
          Real.log 7 - Real.log 3 - (Real.log z3 + -Real.log (1 / 2 - z3 - z4)) = 0 →
        (9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - z4) = 21 * bLinear zStar ^ 2 * z3 := by
      intro z3 z4 hz3 hz8 heq
      have hnum : 0 < (9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - z4) := by positivity
      have hden : 0 < 21 * bLinear zStar ^ 2 * z3 := by positivity
      have hlog : Real.log (((9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - z4)) /
          (21 * bLinear zStar ^ 2 * z3)) = 0 := by
        rw [Real.log_div hb_pos.ne' hb_rem_pos.ne'] at heq
        rw [Real.log_div hnum.ne' hden.ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow,
          show (21 : ℝ) = 7 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith only [heq]
      have hq := Real.exp_log (div_pos hnum hden)
      rw [hlog, Real.exp_zero] at hq
      exact (div_eq_one_iff_eq hden.ne').mp hq.symm
    have hexp_lin : ∀ (z3 z4 : ℝ), 0 < z4 → 0 < 1 / 2 - z3 - z4 →
        -Real.log (bLinear zStar / (9 / 2 - bLinear zStar)) -
          Real.log 3 + Real.log 2 - (Real.log z4 + -Real.log (1 / 2 - z3 - z4)) = 0 →
        2 * (9 / 2 - bLinear zStar) * (1 / 2 - z3 - z4) = 3 * bLinear zStar * z4 := by
      intro z3 z4 hz4 hz8 heq
      have hnum : 0 < 2 * (9 / 2 - bLinear zStar) * (1 / 2 - z3 - z4) := by positivity
      have hden : 0 < 3 * bLinear zStar * z4 := by positivity
      have hlog : Real.log ((2 * (9 / 2 - bLinear zStar) * (1 / 2 - z3 - z4)) /
          (3 * bLinear zStar * z4)) = 0 := by
        rw [Real.log_div hb_pos.ne' hb_rem_pos.ne'] at heq
        rw [Real.log_div hnum.ne' hden.ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
        linarith only [heq]
      have hq := Real.exp_log (div_pos hnum hden)
      rw [hlog, Real.exp_zero] at hq
      exact (div_eq_one_iff_eq hden.ne').mp hq.symm
    have hexp3 := hexp_sq (zStar 3) (zStar 4) hw6 hw8_pos heq3
    have hexp4 := hexp_lin (zStar 3) (zStar 4) hw7 hw8_pos heq4
    have hexp5 := hexp_sq (zStar 5) (zStar 6) hw9 hw11_pos heq5
    have hexp6 := hexp_lin (zStar 5) (zStar 6) hw10 hw11_pos heq6
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = bLinear zStar / (9 / 2 - bLinear zStar) := ⟨_, rfl⟩
    have hu_pos : 0 < u := hu_def ▸ div_pos hb_pos hb_rem_pos
    have hb_u : bLinear zStar = u * (9 / 2 - bLinear zStar) := by
      rw [hu_def, div_mul_cancel₀ _ hb_rem_pos.ne']
    have hz_ratio : ∀ (z3 z4 : ℝ), 0 < 1 / 2 - z3 - z4 →
        (9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - z4) = 21 * bLinear zStar ^ 2 * z3 →
        2 * (9 / 2 - bLinear zStar) * (1 / 2 - z3 - z4) = 3 * bLinear zStar * z4 →
        z4 = 14 * u * z3 := by
      intro z3 z4 hz8 hsq hlin_eq
      have hmul : ((9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - z4)) * (3 * bLinear zStar * z4) =
          (21 * bLinear zStar ^ 2 * z3) *
            (2 * (9 / 2 - bLinear zStar) * (1 / 2 - z3 - z4)) := by rw [hsq, hlin_eq]
      have hfac : (bLinear zStar * (9 / 2 - bLinear zStar) * (1 / 2 - z3 - z4)) *
          (3 * (z4 * (9 / 2 - bLinear zStar) - 14 * bLinear zStar * z3)) = 0 := by
        linarith only [hmul]
      have hlin : z4 * (9 / 2 - bLinear zStar) = 14 * bLinear zStar * z3 := by
        have h0 := (mul_eq_zero.mp hfac).resolve_left (by positivity)
        linarith only [h0]
      have hlin' : z4 * (9 / 2 - bLinear zStar) = 14 * u * z3 * (9 / 2 - bLinear zStar) := by
        calc z4 * (9 / 2 - bLinear zStar)
            = 14 * bLinear zStar * z3 := hlin
          _ = 14 * (u * (9 / 2 - bLinear zStar)) * z3 := by congr 1; congr 1
          _ = 14 * u * z3 * (9 / 2 - bLinear zStar) := by ring
      exact mul_right_cancel₀ hb_rem_pos.ne' hlin'
    have hz4_u : zStar 4 = 14 * u * zStar 3 := hz_ratio (zStar 3) (zStar 4) hw8_pos hexp3 hexp4
    have hz6_u : zStar 6 = 14 * u * zStar 5 := hz_ratio (zStar 5) (zStar 6) hw11_pos hexp5 hexp6
    have hpoly_root : ∀ (z3 z4 : ℝ),
        (9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - z4) = 21 * bLinear zStar ^ 2 * z3 →
        z4 = 14 * u * z3 →
        (21 * u ^ 2 + 14 * u + 1) * z3 = 1 / 2 := by
      intro z3 z4 hexp hz4
      have h1 : (9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - 14 * u * z3) =
          (9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - z4) := by rw [← hz4]
      have h2 : 21 * (u * (9 / 2 - bLinear zStar)) ^ 2 * z3 =
          21 * bLinear zStar ^ 2 * z3 := by rw [← hb_u]
      have hfac : (9 / 2 - bLinear zStar) ^ 2 *
          (1 / 2 - (21 * u ^ 2 + 14 * u + 1) * z3) = 0 := by
        calc (9 / 2 - bLinear zStar) ^ 2 *
              (1 / 2 - (21 * u ^ 2 + 14 * u + 1) * z3)
            = (9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - 14 * u * z3) -
                21 * (u * (9 / 2 - bLinear zStar)) ^ 2 * z3 := by ring
          _ = (9 / 2 - bLinear zStar) ^ 2 * (1 / 2 - z3 - z4) -
                21 * bLinear zStar ^ 2 * z3 := by rw [h1, h2]
          _ = 0 := sub_eq_zero.mpr hexp
      have h0 := (mul_eq_zero.mp hfac).resolve_left (by positivity)
      linarith only [h0]
    have hP_z3 : (21 * u ^ 2 + 14 * u + 1) * zStar 3 = 1 / 2 :=
      hpoly_root (zStar 3) (zStar 4) hexp3 hz4_u
    have hP_z5 : (21 * u ^ 2 + 14 * u + 1) * zStar 5 = 1 / 2 :=
      hpoly_root (zStar 5) (zStar 6) hexp5 hz6_u
    have hz3_eq_z5 : zStar 3 = zStar 5 :=
      mul_left_cancel₀ (by positivity : 21 * u ^ 2 + 14 * u + 1 ≠ 0) (hP_z3.trans hP_z5.symm)
    have hz4_eq_z6 : zStar 4 = zStar 6 := by rw [hz4_u, hz6_u, hz3_eq_z5]
    have hu_quad : 105 * u ^ 2 + 14 * u - 19 = 0 := by
      have hb_eq' : bLinear zStar = 2 - 4 * zStar 3 - 2 * zStar 4 := by
        rw [hb_eq, ← hz3_eq_z5, ← hz4_eq_z6]; ring
      exact u_quad_of_stationary hu_pos hb_u hb_eq' hz4_u hP_z3
    rw [exponentF_eq_of_stationary hu_pos hb_rem_pos hw6 hw7 hw8_pos hzS0 hzS1 hzS2 hzS7 hzS8
      hb_u hb_eq hz4_u hP_z3 hz3_eq_z5 hz4_eq_z6]
    exact log_quad_bound_of_root hu_pos hu_quad

/-- Any global maximizer of `exponentF` on `polytopeJ` equals `zHat`. -/
private lemma eq_zHat_of_isMaxOn {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ)
    (hmax : IsMaxOn exponentF polytopeJ z) : z = zHat := by
  by_cases hz0_0 : z 0 = 0
  · have hlt := exponentF_lt_of_z0_eq_zero hz hz0_0
    rw [← exponentF_zHat] at hlt
    exact absurd hlt (not_lt_of_ge (hmax zHat_mem_polytopeJ))
  · by_cases hz0_half : z 0 = 1 / 2
    · have hlt := exponentF_lt_of_z0_eq_zero (reflectZ_mem_polytopeJ hz)
        (by simp [reflectZ_apply, hz0_half])
      rw [exponentF_reflectZ, ← exponentF_zHat] at hlt
      exact absurd hlt (not_lt_of_ge (hmax zHat_mem_polytopeJ))
    · have hz0_pos : 0 < z 0 := lt_of_le_of_ne (hz.1 0) (Ne.symm hz0_0)
      have hz0_lt : z 0 < 1 / 2 := lt_of_le_of_ne hz.2.1 hz0_half
      have hw_pos : ∀ j : Fin 12, 0 < groupWeights z j := by
        intro j; by_contra hle
        exact not_isMaxOn_of_interior_z0_zero_weight hz hz0_pos hz0_lt
          ⟨j, le_antisymm (not_lt.mp hle) ((groupWeights_nonneg_and_sum hz).1 j)⟩ hmax
      exact eq_zHat_of_interior_isMaxOn hz hz0_pos hz0_lt hw_pos hmax

/-- **Global maximum uniqueness on $J$**: for every $\mathbf{z} \in J$ with
$\mathbf{z} \neq \hat{\mathbf{z}}$, $f(\mathbf{z}) < f(\hat{\mathbf{z}}) = \log(81/8)$. -/
theorem exponentF_lt_of_ne_zHat {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ) (hne : z ≠ zHat) :
    exponentF z < exponentF zHat := by
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
    compact_polytopeJ.exists_isMaxOn ⟨zHat, zHat_mem_polytopeJ⟩ continuous_exponentF.continuousOn
  have hzStar_eq : zStar = zHat := eq_zHat_of_isMaxOn hzStar_mem hzStar_max
  subst hzStar_eq
  by_contra hge; push Not at hge
  exact hne (eq_zHat_of_isMaxOn hz fun y hy ↦ (hzStar_max hy).trans hge)

end Papers.arxiv_2210_12103
