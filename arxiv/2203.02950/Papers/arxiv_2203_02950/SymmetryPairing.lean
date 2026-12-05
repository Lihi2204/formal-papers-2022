module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.SynodicOrbits

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases

/-!
# Symmetry Involution Pairing, Orbit Distinctness, and Asymmetry Proofs

Formalizes the terminal velocity asymptotics and regularized energy speed identity at `tStar`,
the `scaledReflX` and `-scaledSwap` involution pairings on the four canonical root orbits in
`[0, π)`, open-cone ejection separation, pairwise trace distinctness of the four synodic $n$-EC
orbits, and asymmetry negations under standard Lean axioms.

## Main declarations

- `abs_fullEjectionRTBP_tStar_vel_sub_le`, `abs_fullEjectionHill_tStar_vel_sub_le`.
- `fullEjectionRTBP_tStar_vel_norm_sq`, `fullEjectionHill_tStar_vel_norm_sq`.
- `rtbp_root_x_symmetry_pairing`, `hill_root_x_and_y_symmetry_pairing`.
- `rtbp_root_orbits_distinct_and_symm`, `hill_root_orbits_distinct_and_symm`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Equations `\eqref{simetria}`, `\eqref{eq:simetriesHill}` (`main.tex:200–204, 331–337`),
  `\eqref{zerosTFI}` (`main.tex:853–863`), and Section 7 (`main.tex:1689–1695`): RTBP reflection
  pairing `0, 2` self-$x$-symmetric and `(1, 3)` pair-$x$-symmetric, with distinct traces.
- Section 8 (`main.tex:1729–1755, 1807–1823`): Hill problem simultaneous $x$- and $y$-symmetry
  pairing `0, 2` self-$x$ / pair-$y$ and `1, 3` pair-$x$ / self-$y$, with distinct traces.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Terminal velocity asymptotics and exact collision speed identity -/

private lemma abs_scaledRTBPField_vel_le_four_sq {μ ξ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hξ : |ξ| ≤ xiMainMax) {z : Fin 4 → ℝ}
    (hb : z 0 ^ 2 + z 1 ^ 2 ≤ 2 ∧ |z 2| ≤ 2 * (n : ℝ) ∧ |z 3| ≤ 2 * (n : ℝ)) :
    |scaledRTBPField μ n ξ z 2| ≤ 4 * (n : ℝ) ^ 2 ∧
      |scaledRTBPField μ n ξ z 3| ≤ 4 * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hξp : |ξ| ≤ pertXiMax := hξ.trans xiMainMax_le_pertXiMax
  have hξ5 : |ξ| ≤ 1 / 5 := hξp.trans pertXiMax_le_inv_five
  have hξ1 : |ξ| ≤ 1 / 1000000 := hξ.trans_eq xiMainMax_def
  have hξ3 : |ξ| ^ 3 ≤ 1 / 1000 := by
    have h := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 3
    linarith
  have hξ6 : |ξ| ^ 6 ≤ 1 / 1000000 := by
    have h := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 6
    linarith
  have hz0 : |z 0| ≤ 2 := by
    have h : |z 0| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z 1)]
    nlinarith [abs_nonneg (z 0)]
  have hz1 : |z 1| ≤ 2 := by
    have h : |z 1| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z 0)]
    nlinarith [abs_nonneg (z 1)]
  have hf1_2 : |μ * scaledF1 μ n ξ (z 0) (z 1) 2| ≤ 20000 * |ξ| ^ 6 := by
    rw [abs_mul, abs_of_pos hμ.1]
    exact (mul_le_of_le_one_left (by positivity) hμ.2.le).trans
      (abs_scaledF1_le hμ hn (hb.1.trans (by norm_num)) hξ5 2)
  have hf1_3 : |μ * scaledF1 μ n ξ (z 0) (z 1) 3| ≤ 20000 * |ξ| ^ 6 := by
    rw [abs_mul, abs_of_pos hμ.1]
    exact (mul_le_of_le_one_left (by positivity) hμ.2.le).trans
      (abs_scaledF1_le hμ hn (hb.1.trans (by norm_num)) hξ5 3)
  have hr2 : 0 ≤ z 0 ^ 2 + z 1 ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [scaledRTBPField_two_eq]
    have ht1 : |-(n : ℝ) ^ 2 * z 0| ≤ 2 * (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]
      nlinarith
    have ht2 : |8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3| ≤ (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_nonneg hr2, abs_pow]
      have h1 : 8 * (z 0 ^ 2 + z 1 ^ 2) * |z 3| ≤ 32 * (n : ℝ) := by nlinarith
      have h2 : 8 * (z 0 ^ 2 + z 1 ^ 2) * |z 3| * |ξ| ^ 3 ≤ (32 * (n : ℝ)) * (1 / 1000) :=
        mul_le_mul h1 hξ3 (by positivity) (by positivity)
      linarith
    have ht3 : |12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
        abs_pow, abs_of_nonneg hr2, abs_pow]
      have h1 : 12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * |z 0| ≤ 96 := by nlinarith [hb.1]
      have h2 := mul_le_mul h1 hξ6 (by positivity) (by positivity)
      linarith
    have h4 : |μ * scaledF1 μ n ξ (z 0) (z 1) 2| ≤ 1 / 2 := by linarith
    have htri := abs_add_le
      (-(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6)
      (μ * scaledF1 μ n ξ (z 0) (z 1) 2)
    have htri2 := abs_add_le
      (-(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3)
      (12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6)
    have htri3 := abs_add_le
      (-(n : ℝ) ^ 2 * z 0) (8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3)
    linarith
  · rw [scaledRTBPField_three_eq]
    have ht1 : |-(n : ℝ) ^ 2 * z 1| ≤ 2 * (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]
      nlinarith
    have ht2 : |8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3| ≤ (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_nonneg hr2, abs_pow]
      have h1 : 8 * (z 0 ^ 2 + z 1 ^ 2) * |z 2| ≤ 32 * (n : ℝ) := by nlinarith
      have h2 : 8 * (z 0 ^ 2 + z 1 ^ 2) * |z 2| * |ξ| ^ 3 ≤ (32 * (n : ℝ)) * (1 / 1000) :=
        mul_le_mul h1 hξ3 (by positivity) (by positivity)
      linarith
    have ht3 : |12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
        abs_pow, abs_of_nonneg hr2, abs_pow]
      have h1 : 12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * |z 1| ≤ 96 := by nlinarith [hb.1]
      have h2 := mul_le_mul h1 hξ6 (by positivity) (by positivity)
      linarith
    have h4 : |μ * scaledF1 μ n ξ (z 0) (z 1) 3| ≤ 1 / 2 := by linarith
    have hsub1 : |-(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3| ≤
        |-(n : ℝ) ^ 2 * z 1| + |8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3| := abs_sub _ _
    have htri := abs_add_le
      (-(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6)
      (μ * scaledF1 μ n ξ (z 0) (z 1) 3)
    have htri2 := abs_add_le
      (-(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3)
      (12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6)
    linarith

private lemma abs_scaledHillField_vel_le_four_sq {ξ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hξ : |ξ| ≤ xiMainMax) {z : Fin 4 → ℝ}
    (hb : z 0 ^ 2 + z 1 ^ 2 ≤ 2 ∧ |z 2| ≤ 2 * (n : ℝ) ∧ |z 3| ≤ 2 * (n : ℝ)) :
    |scaledHillField n ξ z 2| ≤ 4 * (n : ℝ) ^ 2 ∧
      |scaledHillField n ξ z 3| ≤ 4 * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hξ1 : |ξ| ≤ 1 / 1000000 := hξ.trans_eq xiMainMax_def
  have hξ3 : |ξ| ^ 3 ≤ 1 / 1000 := by
    have h := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 3; linarith
  have hξ6 : |ξ| ^ 6 ≤ 1 / 1000000 := by
    have h := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 6; linarith
  have hz0 : |z 0| ≤ 2 := by
    have h : |z 0| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z 1)]
    nlinarith [abs_nonneg (z 0)]
  have hz1 : |z 1| ≤ 2 := by
    have h : |z 1| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z 0)]
    nlinarith [abs_nonneg (z 1)]
  have hf1_2 : |leadF1 ξ (z 0) (z 1) 2| ≤ 768 * |ξ| ^ 6 :=
    abs_leadF1_le (hb.1.trans (by norm_num)) 2
  have hf1_3 : |leadF1 ξ (z 0) (z 1) 3| ≤ 768 * |ξ| ^ 6 :=
    abs_leadF1_le (hb.1.trans (by norm_num)) 3
  have hr2 : 0 ≤ z 0 ^ 2 + z 1 ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [scaledHillField_two_eq]
    have ht1 : |-(n : ℝ) ^ 2 * z 0| ≤ 2 * (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]; nlinarith
    have ht2 : |8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3| ≤ (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_nonneg hr2, abs_pow]
      have h1 : 8 * (z 0 ^ 2 + z 1 ^ 2) * |z 3| ≤ 32 * (n : ℝ) := by nlinarith
      have h2 := mul_le_mul h1 hξ3 (by positivity) (by positivity)
      linarith
    have ht3 : |12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
        abs_pow, abs_of_nonneg hr2, abs_pow]
      have h1 : 12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * |z 0| ≤ 96 := by nlinarith [hb.1]
      have h2 := mul_le_mul h1 hξ6 (by positivity) (by positivity)
      linarith
    have h4 : |leadF1 ξ (z 0) (z 1) 2| ≤ 1 / 2 := by linarith
    have htri := abs_add_le
      (-(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6) (leadF1 ξ (z 0) (z 1) 2)
    have htri2 := abs_add_le
      (-(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3)
      (12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6)
    have htri3 := abs_add_le (-(n : ℝ) ^ 2 * z 0) (8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3)
    linarith
  · rw [scaledHillField_three_eq]
    have ht1 : |-(n : ℝ) ^ 2 * z 1| ≤ 2 * (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]; nlinarith
    have ht2 : |8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3| ≤ (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_nonneg hr2, abs_pow]
      have h1 : 8 * (z 0 ^ 2 + z 1 ^ 2) * |z 2| ≤ 32 * (n : ℝ) := by nlinarith
      have h2 := mul_le_mul h1 hξ3 (by positivity) (by positivity)
      linarith
    have ht3 : |12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
        abs_pow, abs_of_nonneg hr2, abs_pow]
      have h1 : 12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * |z 1| ≤ 96 := by nlinarith [hb.1]
      have h2 := mul_le_mul h1 hξ6 (by positivity) (by positivity)
      linarith
    have h4 : |leadF1 ξ (z 0) (z 1) 3| ≤ 1 / 2 := by linarith
    have hsub1 : |-(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3| ≤
        |-(n : ℝ) ^ 2 * z 1| + |8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3| := abs_sub _ _
    have htri := abs_add_le
      (-(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6) (leadF1 ξ (z 0) (z 1) 3)
    have htri2 := abs_add_le
      (-(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3)
      (12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6)
    linarith

private lemma tStar_vel_approx_core {n : ℕ} {ξ θ₀ t : ℝ} {U : ℝ → (Fin 4 → ℝ)}
    {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hn : 1 ≤ n) (hξ : |ξ| ≤ xiMainMax)
    (ht_mem : t ∈ Icc 0 (2 * Real.pi))
    (ht_pi : |t - Real.pi| ≤ 8000000 * |ξ| ^ 6 / (n : ℝ) ^ 2)
    (hderiv : ∀ T ∈ Icc 0 (2 * Real.pi), HasDerivWithinAt U (F (U T)) (Icc 0 (2 * Real.pi)) T)
    (hF : ∀ T ∈ Icc 0 (2 * Real.pi), |F (U T) 2| ≤ 4 * (n : ℝ) ^ 2 ∧ |F (U T) 3| ≤ 4 * (n : ℝ) ^ 2)
    (hpi2 : |U Real.pi 2 - unpertEjection n ξ θ₀ Real.pi 2| ≤ pertFullPiConst * |ξ| ^ 8)
    (hpi3 : |U Real.pi 3 - unpertEjection n ξ θ₀ Real.pi 3| ≤ pertFullPiConst * |ξ| ^ 8) :
    |U t 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀| ≤ (n : ℝ) / 100 ∧
      |U t 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀| ≤ (n : ℝ) / 100 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_mem : Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hn_ne : (n : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < n).ne'
  have hξ1 : |ξ| ≤ 1 / 1000000 := hξ.trans_eq xiMainMax_def
  have hξ3 : |ξ| ^ 3 ≤ 1 / 10 ^ 18 := by
    have h := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 3; linarith
  have hξ6 : |ξ| ^ 6 ≤ 1 / 10 ^ 36 := by
    have h := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 6; linarith
  have hξ8 : |ξ| ^ 8 ≤ 1 / 10 ^ 48 := by
    have h := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 8; linarith
  have hmvt2 : |U t 2 - U Real.pi 2| ≤ 1 / 1000 := by
    have hm := (convex_Icc 0 (2 * Real.pi)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun T hT ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
        2).hasFDerivAt.comp_hasDerivWithinAt T (hderiv T hT))
      (fun T hT ↦ by
        simpa only [Real.norm_eq_abs, ContinuousLinearMap.proj_apply] using (hF T hT).1)
      hpi_mem ht_mem
    simp only [Real.norm_eq_abs, Function.comp_apply, ContinuousLinearMap.proj_apply] at hm
    have hmul : 4 * (n : ℝ) ^ 2 * |t - Real.pi| ≤ 4 * (n : ℝ) ^ 2 *
        (8000000 * |ξ| ^ 6 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left ht_pi (by positivity)
    have hsimp : 4 * (n : ℝ) ^ 2 * (8000000 * |ξ| ^ 6 / (n : ℝ) ^ 2) = 32000000 * |ξ| ^ 6 := by
      field_simp [hn_ne]; ring
    linarith
  have hmvt3 : |U t 3 - U Real.pi 3| ≤ 1 / 1000 := by
    have hm := (convex_Icc 0 (2 * Real.pi)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun T hT ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
        3).hasFDerivAt.comp_hasDerivWithinAt T (hderiv T hT))
      (fun T hT ↦ by
        simpa only [Real.norm_eq_abs, ContinuousLinearMap.proj_apply] using (hF T hT).2)
      hpi_mem ht_mem
    simp only [Real.norm_eq_abs, Function.comp_apply, ContinuousLinearMap.proj_apply] at hm
    have hmul : 4 * (n : ℝ) ^ 2 * |t - Real.pi| ≤ 4 * (n : ℝ) ^ 2 *
        (8000000 * |ξ| ^ 6 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left ht_pi (by positivity)
    have hsimp : 4 * (n : ℝ) ^ 2 * (8000000 * |ξ| ^ 6 / (n : ℝ) ^ 2) = 32000000 * |ξ| ^ 6 := by
      field_simp [hn_ne]; ring
    linarith
  have hpi2' : |U Real.pi 2 - unpertEjection n ξ θ₀ Real.pi 2| ≤ 1 / 1000 := by
    rw [pertFullPiConst_def] at hpi2; linarith
  have hpi3' : |U Real.pi 3 - unpertEjection n ξ θ₀ Real.pi 3| ≤ 1 / 1000 := by
    rw [pertFullPiConst_def] at hpi3; linarith
  have hcos_d : |Real.cos (θ₀ - Real.pi * ξ ^ 3) - Real.cos θ₀| ≤ (1 / 1000 : ℝ) := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos Real.pi_pos, abs_pow]
    have h := mul_le_mul Real.pi_lt_four.le hξ3 (by positivity) zero_le_four
    linarith
  have hsin_d : |Real.sin (θ₀ - Real.pi * ξ ^ 3) - Real.sin θ₀| ≤ (1 / 1000 : ℝ) := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos Real.pi_pos, abs_pow]
    have h := mul_le_mul Real.pi_lt_four.le hξ3 (by positivity) zero_le_four
    linarith
  have hunp2 : |unpertEjection n ξ θ₀ Real.pi 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀| ≤
      (n : ℝ) / 1000 := by
    rw [unpertEjection_pi_two, ← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_left hcos_d (Nat.cast_nonneg n)).trans_eq (by ring)
  have hunp3 : |unpertEjection n ξ θ₀ Real.pi 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀| ≤
      (n : ℝ) / 1000 := by
    rw [unpertEjection_pi_three, ← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_left hsin_d (Nat.cast_nonneg n)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · have htri := abs_add_le (U t 2 - U Real.pi 2)
      ((U Real.pi 2 - unpertEjection n ξ θ₀ Real.pi 2) +
        (unpertEjection n ξ θ₀ Real.pi 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀))
    have htri2 := abs_add_le (U Real.pi 2 - unpertEjection n ξ θ₀ Real.pi 2)
      (unpertEjection n ξ θ₀ Real.pi 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀)
    have hadd : U t 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀ =
        (U t 2 - U Real.pi 2) + ((U Real.pi 2 - unpertEjection n ξ θ₀ Real.pi 2) +
          (unpertEjection n ξ θ₀ Real.pi 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀)) := by ring
    rw [← hadd] at htri
    linarith
  · have htri := abs_add_le (U t 3 - U Real.pi 3)
      ((U Real.pi 3 - unpertEjection n ξ θ₀ Real.pi 3) +
        (unpertEjection n ξ θ₀ Real.pi 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀))
    have htri2 := abs_add_le (U Real.pi 3 - unpertEjection n ξ θ₀ Real.pi 3)
      (unpertEjection n ξ θ₀ Real.pi 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀)
    have hadd : U t 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀ =
        (U t 3 - U Real.pi 3) + ((U Real.pi 3 - unpertEjection n ξ θ₀ Real.pi 3) +
          (unpertEjection n ξ θ₀ Real.pi 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀)) := by ring
    rw [← hadd] at htri
    linarith

/-- Terminal velocity closeness at `tStarRTBP`: `U(tStar)` stays within `n / 100` of
`((-1)^n n cos θ₀, (-1)^n n sin θ₀)` for `μ ∈ (0, 1)`, `1 ≤ n`, `|ξ| ≤ xiMainMax`. -/
theorem abs_fullEjectionRTBP_tStar_vel_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) (θ₀ : ℝ) :
    |fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀) 2 -
        (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀| ≤ (n : ℝ) / 100 ∧
      |fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀) 3 -
          (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀| ≤ (n : ℝ) / 100 := by
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have hsol := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₀
  have hbd := fullEjectionRTBP_box_bounds hμ hn hξp θ₀
  have hspec := tStarRTBP_spec hμ hn hξt θ₀
  have hpi : |tStarRTBP μ n ξ θ₀ - Real.pi| ≤ 8000000 * |ξ| ^ 6 / (n : ℝ) ^ 2 :=
    hspec.2.2.2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith [hμ.2]) (by positivity)) (by positivity))
  have hpi2 := (abs_fullEjectionRTBP_pi_two_sub_le hμ hn hξp θ₀).trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hμ.2.le pertFullPiConst_pos.le).trans_eq (mul_one _))
      (by positivity))
  have hpi3 := (abs_fullEjectionRTBP_pi_three_sub_le hμ hn hξp θ₀).trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hμ.2.le pertFullPiConst_pos.le).trans_eq (mul_one _))
      (by positivity))
  exact tStar_vel_approx_core hn hξ (tStarRTBP_mem_Icc_two_pi μ n ξ θ₀) hpi hsol.2
    (fun T hT ↦ abs_scaledRTBPField_vel_le_four_sq hμ hn hξ (hbd T hT)) hpi2 hpi3

/-- Terminal velocity closeness at `tStarHill`: `U(tStar)` stays within `n / 100` of
`((-1)^n n cos θ₀, (-1)^n n sin θ₀)` for `1 ≤ n`, `|ξ| ≤ xiMainMax`. -/
theorem abs_fullEjectionHill_tStar_vel_sub_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) (θ₀ : ℝ) :
    |fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀) 2 -
        (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀| ≤ (n : ℝ) / 100 ∧
      |fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀) 3 -
          (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀| ≤ (n : ℝ) / 100 := by
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have hsol := isScaledHillSolutionOn_fullEjectionHill hn hξp θ₀
  have hbd := fullEjectionHill_box_bounds hn hξp θ₀
  have hspec := tStarHill_spec hn hξt θ₀
  exact tStar_vel_approx_core hn hξ (tStarHill_mem_Icc_two_pi n ξ θ₀) hspec.2.2.2.1 hsol
    (fun T hT ↦ abs_scaledHillField_vel_le_four_sq hn hξ (hbd T hT))
    (abs_fullEjectionHill_pi_two_sub_le hn hξp θ₀)
    (abs_fullEjectionHill_pi_three_sub_le hn hξp θ₀)

/-- Exact collision speed identity at `tStarRTBP` whenever `angMomFnRTBP μ n (1 / √L) θ₀ = 0`:
`U(tStar) 2 ^ 2 + U(tStar) 3 ^ 2 = n ^ 2`. -/
theorem fullEjectionRTBP_tStar_vel_norm_sq {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : uniformLHat ≤ L) {θ₀ : ℝ}
    (hang : angMomFnRTBP μ n (1 / √L) θ₀ = 0) :
    let t := tStarRTBP μ n (1 / √L) θ₀
    fullEjectionRTBP μ n (1 / √L) θ₀ t 2 ^ 2 + fullEjectionRTBP μ n (1 / √L) θ₀ t 3 ^ 2 =
      (n : ℝ) ^ 2 := by
  intro t
  have hspec := rtbpOrbitLC_spec_of_angMomFn_eq_zero hμ hn hL hang
  rcases hspec with ⟨hS_pos, hsolLC, hdw, _, hwS, _, _, _, _, _⟩
  rw [Dynamics.isRTBPLeviCivitaSolutionOn_def] at hsolLC
  rcases hsolLC with ⟨_, v', hdv, _, hen⟩
  have hS_mem : rtbpOrbitSMax μ n L θ₀ ∈ Icc 0 (rtbpOrbitSMax μ n L θ₀) :=
    right_mem_Icc.mpr hS_pos.le
  have hud := uniqueDiffOn_Icc hS_pos (rtbpOrbitSMax μ n L θ₀) hS_mem
  have hv_eq : v' (rtbpOrbitSMax μ n L θ₀) =
      rtbpOrbitVelLC μ n L θ₀ (rtbpOrbitSMax μ n L θ₀) :=
    ((hdv _ hS_mem).derivWithin hud).symm.trans ((hdw _ hS_mem).derivWithin hud)
  have henS := hen _ hS_mem
  rw [hv_eq, hwS, Dynamics.rtbpLeviCivitaEnergy_zero] at henS
  obtain ⟨hL_pos, _, _, _, _, _, _⟩ := xi_inv_sqrt_spec hL
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hβS : (2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) *
      rtbpOrbitSMax μ n L θ₀ = t := by
    dsimp [t]; rw [rtbpOrbitSMax_def]
    field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.rpow_pos_of_pos h1m _).ne',
      (Real.rpow_pos_of_pos hn_pos _).ne']
  rw [rtbpOrbitVelLC_def, scaleVelToLeviCivitaRTBP_def, hβS, Dynamics.norm_planarVec_sq] at henS
  have hsq : √(2 * (1 - μ)) ^ 2 = 2 * (1 - μ) := Real.sq_sqrt (by positivity)
  have hnsq : (2 * √(2 * (1 - μ)) / (n : ℝ) * fullEjectionRTBP μ n (1 / √L) θ₀ t 2) ^ 2 +
      (2 * √(2 * (1 - μ)) / (n : ℝ) * fullEjectionRTBP μ n (1 / √L) θ₀ t 3) ^ 2 =
      8 * (1 - μ) / (n : ℝ) ^ 2 *
        (fullEjectionRTBP μ n (1 / √L) θ₀ t 2 ^ 2 +
          fullEjectionRTBP μ n (1 / √L) θ₀ t 3 ^ 2) := by
    linear_combination
      (4 * (fullEjectionRTBP μ n (1 / √L) θ₀ t 2 ^ 2 +
        fullEjectionRTBP μ n (1 / √L) θ₀ t 3 ^ 2) / (n : ℝ) ^ 2) * hsq
  rw [hnsq] at henS
  field_simp [hn_pos.ne'] at henS
  exact henS

/-- Exact collision speed identity at `tStarHill` whenever `angMomFnHill n (1 / √L) θ₀ = 0`:
`U(tStar) 2 ^ 2 + U(tStar) 3 ^ 2 = n ^ 2`. -/
theorem fullEjectionHill_tStar_vel_norm_sq {L : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : uniformLHat ≤ L) {θ₀ : ℝ}
    (hang : angMomFnHill n (1 / √L) θ₀ = 0) :
    let t := tStarHill n (1 / √L) θ₀
    fullEjectionHill n (1 / √L) θ₀ t 2 ^ 2 + fullEjectionHill n (1 / √L) θ₀ t 3 ^ 2 =
      (n : ℝ) ^ 2 := by
  intro t
  have hspec := hillOrbitLC_spec_of_angMomFn_eq_zero hn hL hang
  rcases hspec with ⟨hS_pos, hsolLC, hdw, _, hwS, _, _, _, _, _⟩
  rw [Dynamics.isHillLeviCivitaSolutionOn_def] at hsolLC
  rcases hsolLC with ⟨v', hdv, _, hen⟩
  have hS_mem : hillOrbitSMax n L θ₀ ∈ Icc 0 (hillOrbitSMax n L θ₀) := right_mem_Icc.mpr hS_pos.le
  have hud := uniqueDiffOn_Icc hS_pos (hillOrbitSMax n L θ₀) hS_mem
  have hv_eq : v' (hillOrbitSMax n L θ₀) = hillOrbitVelLC n L θ₀ (hillOrbitSMax n L θ₀) :=
    ((hdv _ hS_mem).derivWithin hud).symm.trans ((hdw _ hS_mem).derivWithin hud)
  have henS := hen _ hS_mem
  rw [hv_eq, hwS, Dynamics.hillLeviCivitaEnergy_zero] at henS
  obtain ⟨hL_pos, _, _, _, _, _, _⟩ := xi_inv_sqrt_spec hL
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hβS : (2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)) * hillOrbitSMax n L θ₀ = t := by
    dsimp [t]; rw [hillOrbitSMax_def]
    field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.rpow_pos_of_pos hn_pos _).ne']
  rw [hillOrbitVelLC_def, scaleVelToLeviCivitaHill_def, hβS, Dynamics.norm_planarVec_sq] at henS
  have hnsq : (2 * √2 / (n : ℝ) * fullEjectionHill n (1 / √L) θ₀ t 2) ^ 2 +
      (2 * √2 / (n : ℝ) * fullEjectionHill n (1 / √L) θ₀ t 3) ^ 2 =
      8 / (n : ℝ) ^ 2 *
        (fullEjectionHill n (1 / √L) θ₀ t 2 ^ 2 + fullEjectionHill n (1 / √L) θ₀ t 3 ^ 2) := by
    linear_combination
      (4 * (fullEjectionHill n (1 / √L) θ₀ t 2 ^ 2 +
        fullEjectionHill n (1 / √L) θ₀ t 3 ^ 2) / (n : ℝ) ^ 2) * Real.sq_sqrt zero_le_two
  rw [hnsq] at henS
  field_simp [hn_pos.ne'] at henS
  linarith

/-! ### 2. Sign/angle normalization, modulo-`π` sine snapping, and time-reversal helpers -/

private lemma exists_sign_angle_Ico_pi {n : ℕ} (hn : 1 ≤ n) {v₂ v₃ : ℝ}
    (hv : v₂ ^ 2 + v₃ ^ 2 = (n : ℝ) ^ 2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ φ ∈ Ico 0 Real.pi,
      (n : ℝ) * Real.cos φ = σ * v₂ ∧ (n : ℝ) * Real.sin φ = σ * v₃ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hchoose : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (0 < σ * v₃ ∨ (σ * v₃ = 0 ∧ 0 < σ * v₂)) := by
    rcases lt_trichotomy v₃ 0 with hlt | heq | hgt
    · exact ⟨-1, Or.inr rfl, Or.inl (by linarith)⟩
    · rcases lt_or_gt_of_ne (fun h0 : v₂ = 0 ↦ by
        rw [h0, heq] at hv; nlinarith) with h2 | h2
      · exact ⟨-1, Or.inr rfl, Or.inr ⟨by simp [heq], by linarith⟩⟩
      · exact ⟨1, Or.inl rfl, Or.inr ⟨by simp [heq], by linarith⟩⟩
    · exact ⟨1, Or.inl rfl, Or.inl (by linarith)⟩
  obtain ⟨σ, hσ, hpos⟩ := hchoose
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have huv : (σ * v₂) ^ 2 + (σ * v₃) ^ 2 = (n : ℝ) ^ 2 := by
    rcases hσ with rfl | rfl <;> simpa using hv
  have habs2 : |σ * v₂| ≤ (n : ℝ) := by
    have hsq : |σ * v₂| ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [sq_abs]; linarith [sq_nonneg (σ * v₃)]
    nlinarith [abs_nonneg (σ * v₂)]
  have hdiv_le : σ * v₂ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (le_of_abs_le habs2)
  have hneg_lt : -1 < σ * v₂ / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]; by_contra! hle
    have h2 : σ * v₂ = -(n : ℝ) := by linarith [neg_le_of_abs_le habs2]
    have h3 : σ * v₃ = 0 := by nlinarith [sq_nonneg (σ * v₃)]
    rcases hpos with h | ⟨_, h⟩ <;> linarith
  let φ := Real.arccos (σ * v₂ / (n : ℝ))
  have hφ_mem : φ ∈ Ico 0 Real.pi := ⟨Real.arccos_nonneg _, by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hneg_lt.le, hdiv_le⟩ hneg_lt⟩
  have hcos : (n : ℝ) * Real.cos φ = σ * v₂ := by
    rw [Real.cos_arccos hneg_lt.le hdiv_le]; field_simp [hn_pos.ne']
  have hv3_nn : 0 ≤ σ * v₃ := by rcases hpos with h | ⟨h, _⟩ <;> linarith
  have hsin : (n : ℝ) * Real.sin φ = σ * v₃ := by
    have h1 : 1 - (σ * v₂ / (n : ℝ)) ^ 2 = (σ * v₃ / (n : ℝ)) ^ 2 := by
      field_simp [hn_pos.ne']; linarith
    rw [Real.sin_arccos, h1, Real.sqrt_sq (div_nonneg hv3_nn hn_pos.le)]
    field_simp [hn_pos.ne']
  exact ⟨σ, hσ, φ, hφ_mem, hcos, hsin⟩

private lemma exists_int_abs_sub_mul_pi_lt {x : ℝ} (h : |Real.sin x| ≤ 1 / 50) :
    ∃ k : ℤ, |x - (k : ℝ) * Real.pi| < Real.pi / 12 := by
  let k : ℤ := round (x / Real.pi)
  refine ⟨k, ?_⟩
  let y := x - (k : ℝ) * Real.pi
  have hy_half : |y| ≤ Real.pi / 2 := by
    have hr := abs_sub_round (x / Real.pi)
    rw [show x / Real.pi - (k : ℝ) = y / Real.pi by dsimp [y]; field_simp [Real.pi_pos.ne'],
      abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos] at hr
    linarith
  have hsin_y : |Real.sin y| ≤ 1 / 50 := by
    simpa [y, Real.sin_sub_int_mul_pi] using h
  by_contra! hge
  have hpi12_mem : Real.pi / 12 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hy_mem : |y| ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg y, Real.pi_pos], hy_half⟩
  have hmono : Real.sin (Real.pi / 12) ≤ Real.sin |y| :=
    Real.strictMonoOn_sin.monotoneOn hpi12_mem hy_mem hge
  have hsin_abs_eq : Real.sin |y| = |Real.sin y| := by
    have hy_le : |y| ≤ Real.pi := hy_half.trans (half_le_self Real.pi_pos.le)
    rcases le_total 0 y with hy0 | hy0
    · have hle : y ≤ Real.pi := by linarith [abs_of_nonneg hy0]
      rw [abs_of_nonneg hy0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 hle)]
    · have hnn : 0 ≤ Real.sin (-y) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hy0) (by linarith [abs_of_nonpos hy0])
      rw [abs_of_nonpos hy0, ← abs_neg (Real.sin y), ← Real.sin_neg, abs_of_nonneg hnn]
  have hpi12_lb : 1 / 8 < Real.sin (Real.pi / 12) := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos
      (by positivity : (0 : ℝ) < Real.pi / 12)
      Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
    have hc_le : c ≤ Real.pi / 3 := by linarith [hc.2, Real.pi_pos]
    have hcos_c : 1 / 2 ≤ Real.cos c := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hc.1.le, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hc_le
    rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff (by positivity)] at hslope
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  linarith

private lemma natCard_isLocalMax_time_rev (T₀ : ℝ) (g : ℝ → ℝ) :
    Nat.card {τ : ℝ | τ ∈ Ioo 0 T₀ ∧ IsLocalMax (fun x ↦ g (T₀ - x)) τ} =
      Nat.card {τ : ℝ | τ ∈ Ioo 0 T₀ ∧ IsLocalMax g τ} := by
  have himg : ∀ {τ : ℝ}, τ ∈ Ioo 0 T₀ → T₀ - τ ∈ Ioo 0 T₀ :=
    fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hmax : ∀ τ : ℝ, IsLocalMax (fun x ↦ g (T₀ - x)) τ ↔ IsLocalMax g (T₀ - τ) := fun τ ↦ by
    have hcont : Continuous (fun x : ℝ ↦ T₀ - x) := continuous_const.sub continuous_id
    refine ⟨fun h ↦ ?_, fun h ↦ (hcont.continuousAt (x := τ)).tendsto.eventually h⟩
    have htend : Tendsto (fun y : ℝ ↦ T₀ - y) (𝓝 (T₀ - τ)) (𝓝 τ) := by
      simpa [sub_sub_cancel] using (hcont.continuousAt (x := T₀ - τ)).tendsto
    change ∀ᶠ y in 𝓝 (T₀ - τ), g y ≤ g (T₀ - τ)
    filter_upwards [htend.eventually h] with y hy
    simpa [sub_sub_cancel] using hy
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨T₀ - x.1, himg x.2.1, (hmax x.1).mp x.2.2⟩
      invFun := fun y ↦ ⟨T₀ - y.1, himg y.2.1, by simpa [hmax, sub_sub_cancel] using y.2.2⟩
      left_inv := fun x ↦ Subtype.ext (sub_sub_cancel T₀ x.1)
      right_inv := fun y ↦ Subtype.ext (sub_sub_cancel T₀ y.1) }

private lemma isScaledRTBPSolutionOn_smul_one_or_neg_one {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledRTBPSolutionOn μ n ξ S U) :
    IsScaledRTBPSolutionOn μ n ξ S (fun T ↦ σ • U T) := by
  rcases hσ with rfl | rfl
  · simpa using hsol
  · simpa using hsol.neg

private lemma isScaledHillSolutionOn_smul_one_or_neg_one {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledHillSolutionOn n ξ S U) :
    IsScaledHillSolutionOn n ξ S (fun T ↦ σ • U T) := by
  rcases hσ with rfl | rfl
  · simpa using hsol
  · simpa using hsol.neg

/-! ### 3. Reflection and coordinate-swap involution pairings on the four root orbits -/

private lemma rtbp_x_involution_step {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : uniformLHat ≤ L) (m : Fin 4) :
    ∃ ιm : Fin 4,
      (∃ k : ℤ, |(rtbpRootAngle μ n L ιm + rtbpRootAngle μ n L m) - (k : ℝ) * Real.pi| <
        Real.pi / 12) ∧
      rtbpOrbitTime μ n L (rtbpRootAngle μ n L m) =
        rtbpOrbitTime μ n L (rtbpRootAngle μ n L ιm) ∧
      ∀ t ∈ Icc 0 (rtbpOrbitTime μ n L (rtbpRootAngle μ n L m)),
        rtbpOrbitFromAngle μ n L (rtbpRootAngle μ n L ιm)
          (rtbpOrbitTime μ n L (rtbpRootAngle μ n L m) - t) =
          Dynamics.planarReflX (rtbpOrbitFromAngle μ n L (rtbpRootAngle μ n L m) t) := by
  obtain ⟨hL_pos, _, hξ0, hξm, hξt, hξp, hξ5⟩ := xi_inv_sqrt_spec hL
  set ξ := 1 / √L
  set θ_m := rtbpRootAngle μ n L m
  set U_m := fullEjectionRTBP μ n ξ θ_m
  set t_m := tStarRTBP μ n ξ θ_m
  have hspec_roots := angMomFnRTBP_roots_Ico_zero_pi_spec hμ hn hξ0 hξm
  have hang_m : angMomFnRTBP μ n ξ θ_m = 0 := by
    dsimp only [θ_m]; rw [rtbpRootAngle_def]; exact (hspec_roots.2.1 m).2.1
  have hpkg := fullEjectionRTBP_n_ec_of_angMomFn_eq_zero hμ hn hξ0 hξm hang_m
  rcases hpkg with ⟨ht_oo, _, hsolU, _, hinit_m, hcol0, hcol1, _, _, hcard_m⟩
  have hspd := fullEjectionRTBP_tStar_vel_norm_sq hμ hn hL hang_m
  have hvel := abs_fullEjectionRTBP_tStar_vel_sub_le hμ hn hξm θ_m
  have hspd_r : (-(U_m t_m 2)) ^ 2 + (U_m t_m 3) ^ 2 = (n : ℝ) ^ 2 := by
    simpa [U_m, t_m, ξ, neg_sq] using hspd
  obtain ⟨σ, hσ, φ, hφ_mem, hcos, hsin⟩ := exists_sign_angle_Ico_pi hn hspd_r
  let W : ℝ → (Fin 4 → ℝ) := fun T ↦ σ • scaledReflX (U_m (t_m - T))
  have hsolW : IsScaledRTBPSolutionOn μ n ξ (Icc 0 t_m) W :=
    isScaledRTBPSolutionOn_smul_one_or_neg_one hσ (hsolU.scaledReflX_time_rev_Icc)
  have hW0 : W 0 = scaledEjectionInit n φ := by
    ext i; fin_cases i <;> simp [W, U_m, t_m, hcol0, hcol1, hcos, hsin]
  have heqW := eqOn_of_isScaledRTBPSolutionOn hμ hn hξ5 (by positivity : 0 < 2 * Real.pi)
    ht_oo.1 (isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp φ)
    (fullEjectionRTBP_box_bounds hμ hn hξp φ) hsolW
    (by rw [hW0, fullEjectionRTBP_zero_time, scaledEjectionInit_def])
  rw [min_eq_left ht_oo.2.le] at heqW
  have hW_col : scaledSqDist (fullEjectionRTBP μ n ξ φ t_m) = 0 := by
    rw [← heqW t_m (right_mem_Icc.mpr ht_oo.1.le), scaledSqDist_def]
    simp [W, U_m, t_m, hinit_m]
  have hcardW : Nat.card {T : ℝ | T ∈ Ioo 0 t_m ∧
      IsLocalMax (fun τ ↦ fullEjectionRTBP μ n ξ φ τ 0 ^ 2 +
        fullEjectionRTBP μ n ξ φ τ 1 ^ 2) T} = n := by
    have hset : {T : ℝ | T ∈ Ioo 0 t_m ∧
        IsLocalMax (fun τ ↦ fullEjectionRTBP μ n ξ φ τ 0 ^ 2 +
          fullEjectionRTBP μ n ξ φ τ 1 ^ 2) T} =
        {T : ℝ | T ∈ Ioo 0 t_m ∧
          IsLocalMax (fun τ ↦ U_m (t_m - τ) 0 ^ 2 + U_m (t_m - τ) 1 ^ 2) T} := by
      ext T; simp only [mem_ofPred_eq, and_congr_right_iff]; intro hT
      refine Filter.EventuallyEq.isLocalMax_iff ?_
      filter_upwards [Ioo_mem_nhds hT.1 hT.2] with τ hτ
      rw [← heqW τ (Ioo_subset_Icc_self hτ)]
      have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      simp only [W, Pi.smul_apply, smul_eq_mul, scaledReflX_apply_zero, scaledReflX_apply_one]
      linear_combination (U_m (t_m - τ) 0 ^ 2 + U_m (t_m - τ) 1 ^ 2) * hσ2
    rw [hset, natCard_isLocalMax_time_rev t_m (fun τ ↦ U_m τ 0 ^ 2 + U_m τ 1 ^ 2)]
    exact hcard_m
  have hnth := eq_nth_min_of_first_collision_rtbp hμ hn hξt φ t_m (fun _ ↦ hW_col)
    (fun τ hτ ↦ by rw [scaledSqDist_def]) hcardW
  have ht_φ : tStarRTBP μ n ξ φ = t_m := hnth.2.2.2.1.symm
  have hang_φ : angMomFnRTBP μ n ξ φ = 0 := by
    rw [angMomFnRTBP_def, angMom_def, ht_φ, ← heqW t_m (right_mem_Icc.mpr ht_oo.1.le)]
    simp [W, U_m, t_m, hinit_m]
  have hmem : φ ∈ range (perturbedSinFourRootIco (angMomFnRTBP μ n ξ)) := by
    rw [← hspec_roots.2.2]; exact ⟨hφ_mem, hang_φ⟩
  rcases hmem with ⟨ιm, hιm⟩
  have hιm' : rtbpRootAngle μ n L ιm = φ := by rw [rtbpRootAngle_def]; exact hιm
  have hsin_small : |Real.sin (φ + θ_m)| ≤ 1 / 50 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let s : ℝ := σ * (-1 : ℝ) ^ n
    have hsin_c : |Real.sin φ - s * Real.sin θ_m| ≤ 1 / 100 := by
      have h1 : |σ * (U_m t_m 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ_m)| ≤ (n : ℝ) / 100 := by
        rw [abs_mul]; rcases hσ with rfl | rfl <;> simpa using hvel.2
      rw [show σ * (U_m t_m 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ_m) =
          (n : ℝ) * (Real.sin φ - s * Real.sin θ_m) by
        dsimp [s]; rw [mul_sub, show σ * U_m t_m 3 = (n : ℝ) * Real.sin φ by linarith [hsin]]
        ring, abs_mul, abs_of_pos hn_pos] at h1
      exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hn_pos
    have hcos_c : |Real.cos φ + s * Real.cos θ_m| ≤ 1 / 100 := by
      have h1 : |σ * (U_m t_m 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ_m)| ≤ (n : ℝ) / 100 := by
        rw [abs_mul]; rcases hσ with rfl | rfl <;> simpa using hvel.1
      rw [show σ * (U_m t_m 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ_m) =
          -((n : ℝ) * (Real.cos φ + s * Real.cos θ_m)) by
        dsimp [s]; rw [mul_sub, show σ * U_m t_m 2 = -((n : ℝ) * Real.cos φ) by linarith [hcos]]
        ring, abs_neg, abs_mul, abs_of_pos hn_pos] at h1
      exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hn_pos
    have hid : Real.sin (φ + θ_m) =
        (Real.sin φ - s * Real.sin θ_m) * Real.cos θ_m +
          (Real.cos φ + s * Real.cos θ_m) * Real.sin θ_m := by
      rw [Real.sin_add]; ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hsin_c (Real.abs_cos_le_one θ_m) (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul hcos_c (Real.abs_sin_le_one θ_m) (abs_nonneg _) (by norm_num)
    linarith
  have hspec_m := rtbpOrbitLC_spec_of_angMomFn_eq_zero hμ hn hL hang_m
  set S_m := rtbpOrbitSMax μ n L θ_m
  set w_m := rtbpOrbitLC μ n L θ_m
  let w_mid : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Dynamics.planarReflX (w_m (S_m - s))
  have hrefl_push := Dynamics.rtbpLeviCivitaPushOrbit_refl_time_rev μ hspec_m.1
    hspec_m.2.1.continuousOn hspec_m.2.2.2.2.2.1 (w₂ := w_mid)
    (Or.inl fun _ _ ↦ by simp [w_mid])
  have hS_eq : rtbpOrbitSMax μ n L φ = S_m := by
    rw [rtbpOrbitSMax_def, show S_m = rtbpOrbitSMax μ n L θ_m from rfl, rtbpOrbitSMax_def, ht_φ]
  have hw_deck : (∀ s ∈ Icc 0 S_m, rtbpOrbitLC μ n L φ s = w_mid s) ∨
      (∀ s ∈ Icc 0 S_m, rtbpOrbitLC μ n L φ s = -w_mid s) := by
    have heq_scale : ∀ s ∈ Icc 0 S_m, rtbpOrbitLC μ n L φ s =
        σ • Dynamics.planarReflX (w_m (S_m - s)) := fun s hs ↦ by
      have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hβS : (2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) * S_m = t_m := by
        dsimp [S_m, t_m, ξ]; rw [rtbpOrbitSMax_def]
        field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.rpow_pos_of_pos h1m _).ne',
          (Real.rpow_pos_of_pos hn_pos _).ne']
      have hβs : (2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) * s ∈ Icc 0 t_m :=
        ⟨mul_nonneg (by positivity) hs.1,
          (mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq hβS⟩
      rw [rtbpOrbitLC_def, scaleToLeviCivitaRTBP_def]
      have hstep := heqW _ hβs
      have h0 := congrFun hstep 0; have h1 := congrFun hstep 1
      dsimp only [W, Pi.smul_apply, smul_eq_mul, scaledReflX_apply_zero, scaledReflX_apply_one]
        at h0 h1
      rw [← h0, ← h1, show Dynamics.planarVec
          ((√2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) *
            (σ * U_m (t_m - 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) * s) 0))
          ((√2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) *
            (σ * -U_m (t_m - 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) * s) 1)) =
          σ • scaleToLeviCivitaRTBP μ n L (fun T ↦ scaledReflX (U_m (t_m - T))) s from by
        rw [scaleToLeviCivitaRTBP_def, Dynamics.planarVec_smul]
        congr 1 <;> simp only [scaledReflX_apply_zero, scaledReflX_apply_one] <;> ring]
      rw [scaleToLeviCivitaRTBP_scaledReflX_time_rev hμ hn hL_pos U_m t_m s]
      dsimp only [w_m, S_m, U_m, t_m, ξ]; rw [rtbpOrbitLC_def, rtbpOrbitSMax_def]
    rcases hσ with rfl | rfl
    · exact Or.inl fun s hs ↦ by simpa [w_mid] using heq_scale s hs
    · exact Or.inr fun s hs ↦ by simpa [w_mid] using heq_scale s hs
  have hT_eq : rtbpOrbitTime μ n L φ = rtbpOrbitTime μ n L θ_m := by
    rw [rtbpOrbitTime_def, rtbpOrbitTime_def, hS_eq, ← hrefl_push.1]
    rcases hw_deck with h | h
    · let w_neg : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -w_mid s
      have h1 := (Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn μ hspec_m.1.le (w₁ := w_mid)
        (w₂ := w_neg) fun _ _ ↦ rfl).1
      have h2 := (Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn μ hspec_m.1.le (w₁ := w_neg)
        (w₂ := rtbpOrbitLC μ n L φ) fun s hs ↦ by simp [w_neg, h s hs]).1
      exact h2.trans h1
    · exact (Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn μ hspec_m.1.le h).1
  have hq_eq : ∀ t ∈ Icc 0 (rtbpOrbitTime μ n L θ_m),
      rtbpOrbitFromAngle μ n L φ t =
        Dynamics.rtbpLeviCivitaPushOrbit μ S_m w_mid t := fun t ht ↦ by
    rw [rtbpOrbitFromAngle_def, hS_eq]
    have ht_push : t ∈ Icc 0 (Dynamics.leviCivitaPushTime w_m S_m) := by
      rwa [← rtbpOrbitTime_def]
    have ht' : t ∈ Icc 0 (Dynamics.leviCivitaPushTime w_mid S_m) := by
      rwa [hrefl_push.1]
    rcases hw_deck with h | h
    · let w_neg : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -w_mid s
      have h1 := Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn μ hspec_m.1.le (w₁ := w_mid)
        (w₂ := w_neg) fun _ _ ↦ rfl
      have h2 := Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn μ hspec_m.1.le (w₁ := w_neg)
        (w₂ := rtbpOrbitLC μ n L φ) fun s hs ↦ by simp [w_neg, h s hs]
      rw [h2.2 (by rwa [h1.1]), h1.2 ht']
    · exact (Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn μ hspec_m.1.le h).2 ht'
  refine ⟨ιm, hιm' ▸ exists_int_abs_sub_mul_pi_lt hsin_small, hιm' ▸ hT_eq.symm, fun t ht ↦ ?_⟩
  have hsub_mem : rtbpOrbitTime μ n L θ_m - t ∈ Icc 0 (rtbpOrbitTime μ n L θ_m) :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hιm', hq_eq _ hsub_mem, rtbpOrbitFromAngle_def, rtbpOrbitTime_def]
  exact hrefl_push.2 t (by rwa [← rtbpOrbitTime_def])

private lemma hill_x_and_y_involution_step {L : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : uniformLHat ≤ L) (m : Fin 4) :
    (∃ ιm : Fin 4,
      (∃ k : ℤ, |(hillRootAngle n L ιm + hillRootAngle n L m) - (k : ℝ) * Real.pi| <
        Real.pi / 12) ∧
      hillOrbitTime n L (hillRootAngle n L m) = hillOrbitTime n L (hillRootAngle n L ιm) ∧
      ∀ t ∈ Icc 0 (hillOrbitTime n L (hillRootAngle n L m)),
        hillOrbitFromAngle n L (hillRootAngle n L ιm)
          (hillOrbitTime n L (hillRootAngle n L m) - t) =
          Dynamics.planarReflX (hillOrbitFromAngle n L (hillRootAngle n L m) t)) ∧
    (∃ κm : Fin 4,
      (∃ k : ℤ, |(hillRootAngle n L κm + hillRootAngle n L m - Real.pi / 2) - (k : ℝ) * Real.pi| <
        Real.pi / 12) ∧
      hillOrbitTime n L (hillRootAngle n L m) = hillOrbitTime n L (hillRootAngle n L κm) ∧
      ∀ t ∈ Icc 0 (hillOrbitTime n L (hillRootAngle n L m)),
        hillOrbitFromAngle n L (hillRootAngle n L κm)
          (hillOrbitTime n L (hillRootAngle n L m) - t) =
          Dynamics.planarReflY (hillOrbitFromAngle n L (hillRootAngle n L m) t)) := by
  obtain ⟨hL_pos, _, hξ0, hξm, hξt, hξp, hξ5⟩ := xi_inv_sqrt_spec hL
  set ξ := 1 / √L
  set θ_m := hillRootAngle n L m
  set U_m := fullEjectionHill n ξ θ_m
  set t_m := tStarHill n ξ θ_m
  have hspec_roots := angMomFnHill_roots_Ico_zero_pi_spec hn hξ0 hξm
  have hang_m : angMomFnHill n ξ θ_m = 0 := by
    dsimp only [θ_m]; rw [hillRootAngle_def]; exact (hspec_roots.2.1 m).2.1
  have hpkg := fullEjectionHill_n_ec_of_angMomFn_eq_zero hn hξ0 hξm hang_m
  rcases hpkg with ⟨ht_oo, _, hsolU, _, hinit_m, hcol0, hcol1, _, _, hcard_m⟩
  have hspd := fullEjectionHill_tStar_vel_norm_sq hn hL hang_m
  have hvel := abs_fullEjectionHill_tStar_vel_sub_le hn hξm θ_m
  have hspec_m := hillOrbitLC_spec_of_angMomFn_eq_zero hn hL hang_m
  set S_m := hillOrbitSMax n L θ_m
  set w_m := hillOrbitLC n L θ_m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hβS : (2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)) * S_m = t_m := by
    dsimp [S_m, t_m, ξ]; rw [hillOrbitSMax_def]
    field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.rpow_pos_of_pos hn_pos _).ne']
  constructor
  · have hspd_r : (-(U_m t_m 2)) ^ 2 + (U_m t_m 3) ^ 2 = (n : ℝ) ^ 2 := by
      simpa [U_m, t_m, ξ, neg_sq] using hspd
    obtain ⟨σ, hσ, φ, hφ_mem, hcos, hsin⟩ := exists_sign_angle_Ico_pi hn hspd_r
    let W : ℝ → (Fin 4 → ℝ) := fun T ↦ σ • scaledReflX (U_m (t_m - T))
    have hsolW : IsScaledHillSolutionOn n ξ (Icc 0 t_m) W :=
      isScaledHillSolutionOn_smul_one_or_neg_one hσ (hsolU.scaledReflX_time_rev_Icc)
    have hW0 : W 0 = scaledEjectionInit n φ := by
      ext i; fin_cases i <;> simp [W, U_m, t_m, hcol0, hcol1, hcos, hsin]
    have heqW := eqOn_of_isScaledHillSolutionOn hn hξ5 (by positivity : 0 < 2 * Real.pi)
      ht_oo.1 (isScaledHillSolutionOn_fullEjectionHill hn hξp φ)
      (fullEjectionHill_box_bounds hn hξp φ) hsolW
      (by rw [hW0, fullEjectionHill_zero_time, scaledEjectionInit_def])
    rw [min_eq_left ht_oo.2.le] at heqW
    have hW_col : scaledSqDist (fullEjectionHill n ξ φ t_m) = 0 := by
      rw [← heqW t_m (right_mem_Icc.mpr ht_oo.1.le), scaledSqDist_def]
      simp [W, U_m, t_m, hinit_m]
    have hcardW : Nat.card {T : ℝ | T ∈ Ioo 0 t_m ∧
        IsLocalMax (fun τ ↦ fullEjectionHill n ξ φ τ 0 ^ 2 +
          fullEjectionHill n ξ φ τ 1 ^ 2) T} = n := by
      have hset : {T : ℝ | T ∈ Ioo 0 t_m ∧
          IsLocalMax (fun τ ↦ fullEjectionHill n ξ φ τ 0 ^ 2 +
            fullEjectionHill n ξ φ τ 1 ^ 2) T} =
          {T : ℝ | T ∈ Ioo 0 t_m ∧
            IsLocalMax (fun τ ↦ U_m (t_m - τ) 0 ^ 2 + U_m (t_m - τ) 1 ^ 2) T} := by
        ext T; simp only [mem_ofPred_eq, and_congr_right_iff]; intro hT
        refine Filter.EventuallyEq.isLocalMax_iff ?_
        filter_upwards [Ioo_mem_nhds hT.1 hT.2] with τ hτ
        rw [← heqW τ (Ioo_subset_Icc_self hτ)]
        have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
        simp only [W, Pi.smul_apply, smul_eq_mul, scaledReflX_apply_zero, scaledReflX_apply_one]
        linear_combination (U_m (t_m - τ) 0 ^ 2 + U_m (t_m - τ) 1 ^ 2) * hσ2
      rw [hset, natCard_isLocalMax_time_rev t_m (fun τ ↦ U_m τ 0 ^ 2 + U_m τ 1 ^ 2)]
      exact hcard_m
    have hnth := eq_nth_min_of_first_collision_hill hn hξt φ t_m (fun _ ↦ hW_col)
      (fun τ hτ ↦ by rw [scaledSqDist_def]) hcardW
    have ht_φ : tStarHill n ξ φ = t_m := hnth.2.2.2.1.symm
    have hang_φ : angMomFnHill n ξ φ = 0 := by
      rw [angMomFnHill_def, angMom_def, ht_φ, ← heqW t_m (right_mem_Icc.mpr ht_oo.1.le)]
      simp [W, U_m, t_m, hinit_m]
    have hmem : φ ∈ range (perturbedSinFourRootIco (angMomFnHill n ξ)) := by
      rw [← hspec_roots.2.2]; exact ⟨hφ_mem, hang_φ⟩
    rcases hmem with ⟨ιm, hιm⟩
    have hιm' : hillRootAngle n L ιm = φ := by rw [hillRootAngle_def]; exact hιm
    have hsin_small : |Real.sin (φ + θ_m)| ≤ 1 / 50 := by
      let s : ℝ := σ * (-1 : ℝ) ^ n
      have hsin_c : |Real.sin φ - s * Real.sin θ_m| ≤ 1 / 100 := by
        have h1 : |σ * (U_m t_m 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ_m)| ≤ (n : ℝ) / 100 := by
          rw [abs_mul]; rcases hσ with rfl | rfl <;> simpa using hvel.2
        rw [show σ * (U_m t_m 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ_m) =
            (n : ℝ) * (Real.sin φ - s * Real.sin θ_m) by
          dsimp [s]; rw [mul_sub, show σ * U_m t_m 3 = (n : ℝ) * Real.sin φ by linarith [hsin]]
          ring, abs_mul, abs_of_pos hn_pos] at h1
        exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hn_pos
      have hcos_c : |Real.cos φ + s * Real.cos θ_m| ≤ 1 / 100 := by
        have h1 : |σ * (U_m t_m 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ_m)| ≤ (n : ℝ) / 100 := by
          rw [abs_mul]; rcases hσ with rfl | rfl <;> simpa using hvel.1
        rw [show σ * (U_m t_m 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ_m) =
            -((n : ℝ) * (Real.cos φ + s * Real.cos θ_m)) by
          dsimp [s]; rw [mul_sub, show σ * U_m t_m 2 = -((n : ℝ) * Real.cos φ) by linarith [hcos]]
          ring, abs_neg, abs_mul, abs_of_pos hn_pos] at h1
        exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hn_pos
      rw [show Real.sin (φ + θ_m) = (Real.sin φ - s * Real.sin θ_m) * Real.cos θ_m +
          (Real.cos φ + s * Real.cos θ_m) * Real.sin θ_m by rw [Real.sin_add]; ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have h1 := mul_le_mul hsin_c (Real.abs_cos_le_one θ_m) (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul hcos_c (Real.abs_sin_le_one θ_m) (abs_nonneg _) (by norm_num)
      linarith
    let w_mid : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Dynamics.planarReflX (w_m (S_m - s))
    have hrefl_push := Dynamics.hillLeviCivitaPushOrbit_refl_time_rev hspec_m.1
      hspec_m.2.1.continuousOn hspec_m.2.2.2.2.2.1 (w₂ := w_mid)
      (Or.inl fun _ _ ↦ by simp [w_mid])
    have hS_eq : hillOrbitSMax n L φ = S_m := by
      rw [hillOrbitSMax_def, show S_m = hillOrbitSMax n L θ_m from rfl, hillOrbitSMax_def, ht_φ]
    have hw_deck : (∀ s ∈ Icc 0 S_m, hillOrbitLC n L φ s = w_mid s) ∨
        (∀ s ∈ Icc 0 S_m, hillOrbitLC n L φ s = -w_mid s) := by
      have heq_scale : ∀ s ∈ Icc 0 S_m, hillOrbitLC n L φ s =
          σ • Dynamics.planarReflX (w_m (S_m - s)) := fun s hs ↦ by
        have hβs : (2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)) * s ∈ Icc 0 t_m :=
          ⟨mul_nonneg (by positivity) hs.1,
            (mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq hβS⟩
        rw [hillOrbitLC_def, scaleToLeviCivitaHill_def]
        have hstep := heqW _ hβs
        have h0 := congrFun hstep 0; have h1 := congrFun hstep 1
        dsimp only [W, Pi.smul_apply, smul_eq_mul, scaledReflX_apply_zero, scaledReflX_apply_one]
          at h0 h1
        rw [← h0, ← h1, show Dynamics.planarVec
            ((√2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) *
              (σ * U_m (t_m - 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ) * s) 0))
            ((√2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) *
              (σ * -U_m (t_m - 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ) * s) 1)) =
            σ • scaleToLeviCivitaHill n L (fun T ↦ scaledReflX (U_m (t_m - T))) s from by
          rw [scaleToLeviCivitaHill_def, Dynamics.planarVec_smul]
          congr 1 <;> simp only [scaledReflX_apply_zero, scaledReflX_apply_one] <;> ring]
        rw [scaleToLeviCivitaHill_scaledReflX_time_rev hn hL_pos U_m t_m s]
        dsimp only [w_m, S_m, U_m, t_m, ξ]; rw [hillOrbitLC_def, hillOrbitSMax_def]
      rcases hσ with rfl | rfl
      · exact Or.inl fun s hs ↦ by simpa [w_mid] using heq_scale s hs
      · exact Or.inr fun s hs ↦ by simpa [w_mid] using heq_scale s hs
    have hT_eq : hillOrbitTime n L φ = hillOrbitTime n L θ_m := by
      rw [hillOrbitTime_def, hillOrbitTime_def, hS_eq, ← hrefl_push.1]
      rcases hw_deck with h | h
      · let w_neg : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -w_mid s
        have h1 := (Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le (w₁ := w_mid)
          (w₂ := w_neg) fun _ _ ↦ rfl).1
        have h2 := (Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le (w₁ := w_neg)
          (w₂ := hillOrbitLC n L φ) fun s hs ↦ by simp [w_neg, h s hs]).1
        exact h2.trans h1
      · exact (Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le h).1
    have hq_eq : ∀ t ∈ Icc 0 (hillOrbitTime n L θ_m),
        hillOrbitFromAngle n L φ t = Dynamics.hillLeviCivitaPushOrbit S_m w_mid t := fun t ht ↦ by
      rw [hillOrbitFromAngle_def, hS_eq]
      have ht_push : t ∈ Icc 0 (Dynamics.leviCivitaPushTime w_m S_m) := by
        rwa [← hillOrbitTime_def]
      have ht' : t ∈ Icc 0 (Dynamics.leviCivitaPushTime w_mid S_m) := by rwa [hrefl_push.1]
      rcases hw_deck with h | h
      · let w_neg : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -w_mid s
        have h1 := Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le (w₁ := w_mid)
          (w₂ := w_neg) fun _ _ ↦ rfl
        have h2 := Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le (w₁ := w_neg)
          (w₂ := hillOrbitLC n L φ) fun s hs ↦ by simp [w_neg, h s hs]
        rw [h2.2 (by rwa [h1.1]), h1.2 ht']
      · exact (Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le h).2 ht'
    refine ⟨ιm, hιm' ▸ exists_int_abs_sub_mul_pi_lt hsin_small, hιm' ▸ hT_eq.symm, fun t ht ↦ ?_⟩
    have hsub_mem : hillOrbitTime n L θ_m - t ∈ Icc 0 (hillOrbitTime n L θ_m) :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hιm', hq_eq _ hsub_mem, hillOrbitFromAngle_def, hillOrbitTime_def]
    exact hrefl_push.2 t (by rwa [← hillOrbitTime_def])
  · have hspd_s : (U_m t_m 3) ^ 2 + (U_m t_m 2) ^ 2 = (n : ℝ) ^ 2 := by
      linarith [hspd]
    obtain ⟨σ, hσ, φ, hφ_mem, hcos, hsin⟩ := exists_sign_angle_Ico_pi hn hspd_s
    let W : ℝ → (Fin 4 → ℝ) := fun T ↦ σ • (-scaledSwap (U_m (t_m - T)))
    have hsolW : IsScaledHillSolutionOn n ξ (Icc 0 t_m) W :=
      isScaledHillSolutionOn_smul_one_or_neg_one hσ ((hsolU.scaledSwap_time_rev_Icc).neg)
    have hW0 : W 0 = scaledEjectionInit n φ := by
      ext i; fin_cases i <;> simp [W, U_m, t_m, hcol0, hcol1, hcos, hsin]
    have heqW := eqOn_of_isScaledHillSolutionOn hn hξ5 (by positivity : 0 < 2 * Real.pi)
      ht_oo.1 (isScaledHillSolutionOn_fullEjectionHill hn hξp φ)
      (fullEjectionHill_box_bounds hn hξp φ) hsolW
      (by rw [hW0, fullEjectionHill_zero_time, scaledEjectionInit_def])
    rw [min_eq_left ht_oo.2.le] at heqW
    have hW_col : scaledSqDist (fullEjectionHill n ξ φ t_m) = 0 := by
      rw [← heqW t_m (right_mem_Icc.mpr ht_oo.1.le), scaledSqDist_def]
      simp [W, U_m, t_m, hinit_m]
    have hcardW : Nat.card {T : ℝ | T ∈ Ioo 0 t_m ∧
        IsLocalMax (fun τ ↦ fullEjectionHill n ξ φ τ 0 ^ 2 +
          fullEjectionHill n ξ φ τ 1 ^ 2) T} = n := by
      have hset : {T : ℝ | T ∈ Ioo 0 t_m ∧
          IsLocalMax (fun τ ↦ fullEjectionHill n ξ φ τ 0 ^ 2 +
            fullEjectionHill n ξ φ τ 1 ^ 2) T} =
          {T : ℝ | T ∈ Ioo 0 t_m ∧
            IsLocalMax (fun τ ↦ U_m (t_m - τ) 0 ^ 2 + U_m (t_m - τ) 1 ^ 2) T} := by
        ext T; simp only [mem_ofPred_eq, and_congr_right_iff]; intro hT
        refine Filter.EventuallyEq.isLocalMax_iff ?_
        filter_upwards [Ioo_mem_nhds hT.1 hT.2] with τ hτ
        rw [← heqW τ (Ioo_subset_Icc_self hτ)]
        have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
        simp only [W, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, scaledSwap_apply_zero,
          scaledSwap_apply_one]
        linear_combination (U_m (t_m - τ) 0 ^ 2 + U_m (t_m - τ) 1 ^ 2) * hσ2
      rw [hset, natCard_isLocalMax_time_rev t_m (fun τ ↦ U_m τ 0 ^ 2 + U_m τ 1 ^ 2)]
      exact hcard_m
    have hnth := eq_nth_min_of_first_collision_hill hn hξt φ t_m (fun _ ↦ hW_col)
      (fun τ hτ ↦ by rw [scaledSqDist_def]) hcardW
    have ht_φ : tStarHill n ξ φ = t_m := hnth.2.2.2.1.symm
    have hang_φ : angMomFnHill n ξ φ = 0 := by
      rw [angMomFnHill_def, angMom_def, ht_φ, ← heqW t_m (right_mem_Icc.mpr ht_oo.1.le)]
      simp [W, U_m, t_m, hinit_m]
    have hmem : φ ∈ range (perturbedSinFourRootIco (angMomFnHill n ξ)) := by
      rw [← hspec_roots.2.2]; exact ⟨hφ_mem, hang_φ⟩
    rcases hmem with ⟨κm, hκm⟩
    have hκm' : hillRootAngle n L κm = φ := by rw [hillRootAngle_def]; exact hκm
    have hsin_small : |Real.sin (φ + θ_m - Real.pi / 2)| ≤ 1 / 50 := by
      let s : ℝ := σ * (-1 : ℝ) ^ n
      have hcos_c : |Real.cos φ - s * Real.sin θ_m| ≤ 1 / 100 := by
        have h1 : |σ * (U_m t_m 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ_m)| ≤ (n : ℝ) / 100 := by
          rw [abs_mul]; rcases hσ with rfl | rfl <;> simpa using hvel.2
        rw [show σ * (U_m t_m 3 - (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ_m) =
            (n : ℝ) * (Real.cos φ - s * Real.sin θ_m) by
          dsimp [s]; rw [mul_sub, show σ * U_m t_m 3 = (n : ℝ) * Real.cos φ by linarith [hcos]]
          ring, abs_mul, abs_of_pos hn_pos] at h1
        exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hn_pos
      have hsin_c : |Real.sin φ - s * Real.cos θ_m| ≤ 1 / 100 := by
        have h1 : |σ * (U_m t_m 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ_m)| ≤ (n : ℝ) / 100 := by
          rw [abs_mul]; rcases hσ with rfl | rfl <;> simpa using hvel.1
        rw [show σ * (U_m t_m 2 - (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ_m) =
            (n : ℝ) * (Real.sin φ - s * Real.cos θ_m) by
          dsimp [s]; rw [mul_sub, show σ * U_m t_m 2 = (n : ℝ) * Real.sin φ by linarith [hsin]]
          ring, abs_mul, abs_of_pos hn_pos] at h1
        exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hn_pos
      have hid : Real.sin (φ + θ_m - Real.pi / 2) = -Real.cos (φ + θ_m) := by
        rw [show φ + θ_m - Real.pi / 2 = -(Real.pi / 2 - (φ + θ_m)) by ring, Real.sin_neg,
          Real.sin_pi_div_two_sub]
      rw [hid, abs_neg, show Real.cos (φ + θ_m) =
          (Real.cos φ - s * Real.sin θ_m) * Real.cos θ_m -
            (Real.sin φ - s * Real.cos θ_m) * Real.sin θ_m by rw [Real.cos_add]; ring]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      have h1 := mul_le_mul hcos_c (Real.abs_cos_le_one θ_m) (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul hsin_c (Real.abs_sin_le_one θ_m) (abs_nonneg _) (by norm_num)
      linarith
    let w_mid : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -Dynamics.planarSwap (w_m (S_m - s))
    have hswap_push := Dynamics.hillLeviCivitaPushOrbit_swap_time_rev hspec_m.1
      hspec_m.2.1.continuousOn hspec_m.2.2.2.2.2.1 (w₂ := w_mid)
      (Or.inr fun _ _ ↦ by simp [w_mid])
    have hS_eq : hillOrbitSMax n L φ = S_m := by
      rw [hillOrbitSMax_def, show S_m = hillOrbitSMax n L θ_m from rfl, hillOrbitSMax_def, ht_φ]
    have hw_deck : (∀ s ∈ Icc 0 S_m, hillOrbitLC n L φ s = w_mid s) ∨
        (∀ s ∈ Icc 0 S_m, hillOrbitLC n L φ s = -w_mid s) := by
      have heq_scale : ∀ s ∈ Icc 0 S_m, hillOrbitLC n L φ s =
          σ • (-Dynamics.planarSwap (w_m (S_m - s))) := fun s hs ↦ by
        have hβs : (2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)) * s ∈ Icc 0 t_m :=
          ⟨mul_nonneg (by positivity) hs.1,
            (mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq hβS⟩
        rw [hillOrbitLC_def, scaleToLeviCivitaHill_def]
        have hstep := heqW _ hβs
        have h0 := congrFun hstep 0; have h1 := congrFun hstep 1
        dsimp only [W, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, scaledSwap_apply_zero,
          scaledSwap_apply_one] at h0 h1
        rw [← h0, ← h1, show Dynamics.planarVec
            ((√2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) *
              (σ * -U_m (t_m - 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ) * s) 1))
            ((√2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) *
              (σ * -U_m (t_m - 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ) * s) 0)) =
            σ • (-scaleToLeviCivitaHill n L (fun T ↦ scaledSwap (U_m (t_m - T))) s) from by
          rw [scaleToLeviCivitaHill_def, Dynamics.planarVec_neg, Dynamics.planarVec_smul]
          congr 1 <;> simp only [scaledSwap_apply_zero, scaledSwap_apply_one] <;> ring]
        rw [scaleToLeviCivitaHill_scaledSwap_time_rev hn hL_pos U_m t_m s]
        dsimp only [w_m, S_m, U_m, t_m, ξ]; rw [hillOrbitLC_def, hillOrbitSMax_def]
      rcases hσ with rfl | rfl
      · exact Or.inl fun s hs ↦ by simpa [w_mid] using heq_scale s hs
      · exact Or.inr fun s hs ↦ by simpa [w_mid] using heq_scale s hs
    have hT_eq : hillOrbitTime n L φ = hillOrbitTime n L θ_m := by
      rw [hillOrbitTime_def, hillOrbitTime_def, hS_eq, ← hswap_push.1]
      rcases hw_deck with h | h
      · let w_neg : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -w_mid s
        have h1 := (Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le (w₁ := w_mid)
          (w₂ := w_neg) fun _ _ ↦ rfl).1
        have h2 := (Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le (w₁ := w_neg)
          (w₂ := hillOrbitLC n L φ) fun s hs ↦ by simp [w_neg, h s hs]).1
        exact h2.trans h1
      · exact (Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le h).1
    have hq_eq : ∀ t ∈ Icc 0 (hillOrbitTime n L θ_m),
        hillOrbitFromAngle n L φ t = Dynamics.hillLeviCivitaPushOrbit S_m w_mid t := fun t ht ↦ by
      rw [hillOrbitFromAngle_def, hS_eq]
      have ht_push : t ∈ Icc 0 (Dynamics.leviCivitaPushTime w_m S_m) := by
        rwa [← hillOrbitTime_def]
      have ht' : t ∈ Icc 0 (Dynamics.leviCivitaPushTime w_mid S_m) := by rwa [hswap_push.1]
      rcases hw_deck with h | h
      · let w_neg : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -w_mid s
        have h1 := Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le (w₁ := w_mid)
          (w₂ := w_neg) fun _ _ ↦ rfl
        have h2 := Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le (w₁ := w_neg)
          (w₂ := hillOrbitLC n L φ) fun s hs ↦ by simp [w_neg, h s hs]
        rw [h2.2 (by rwa [h1.1]), h1.2 ht']
      · exact (Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hspec_m.1.le h).2 ht'
    refine ⟨κm, hκm' ▸ exists_int_abs_sub_mul_pi_lt hsin_small, hκm' ▸ hT_eq.symm, fun t ht ↦ ?_⟩
    have hsub_mem : hillOrbitTime n L θ_m - t ∈ Icc 0 (hillOrbitTime n L θ_m) :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hκm', hq_eq _ hsub_mem, hillOrbitFromAngle_def, hillOrbitTime_def]
    exact hswap_push.2 t (by rwa [← hillOrbitTime_def])

/-- Horizontal reflection symmetry pairing on the four canonical RTBP root orbits: indices `0, 2`
are self-symmetric (`IsSymmetricXOrbit`), and `(1, 3)` are mutual $x$-reflections
(`AreSymmetricXOrbits`). -/
theorem rtbp_root_x_symmetry_pairing {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : uniformLHat ≤ L) :
    let T := fun m ↦ rtbpOrbitTime μ n L (rtbpRootAngle μ n L m)
    let q := fun m ↦ rtbpOrbitFromAngle μ n L (rtbpRootAngle μ n L m)
    IsSymmetricXOrbit (T 0) (q 0) ∧
      IsSymmetricXOrbit (T 2) (q 2) ∧
      AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) := by
  classical
  obtain ⟨_, _, hξ0, hξm, _, _, _⟩ := xi_inv_sqrt_spec hL
  have hspec := angMomFnRTBP_roots_Ico_zero_pi_spec hμ hn hξ0 hξm
  let step := fun m ↦ rtbp_x_involution_step hμ hn hL m
  let ι : Fin 4 → Fin 4 := fun m ↦ (step m).choose
  have hcls := fin_four_x_refl_classify_mod_pi (θ := rtbpRootAngle μ n L) (ι := ι)
    (δ₁ := Real.pi / 24) (δ₂ := Real.pi / 12)
    (fun m ↦ by
      rw [rtbpRootAngle_def]; obtain ⟨k, _, hk⟩ := (hspec.2.1 m).2.2; exact ⟨k, hk.le⟩)
    (by linarith [Real.pi_pos])
    (fun m ↦ (step m).choose_spec.1)
  dsimp only [ι] at hcls
  refine ⟨?_, ?_, ?_⟩
  · have h0 := (step 0).choose_spec.2
    rw [hcls.1] at h0
    rw [isSymmetricXOrbit_def]
    exact h0.2
  · have h2 := (step 2).choose_spec.2
    rw [hcls.2.1] at h2
    rw [isSymmetricXOrbit_def]
    exact h2.2
  · have h1 := (step 1).choose_spec.2
    rw [hcls.2.2.1] at h1
    rw [areSymmetricXOrbits_def]
    exact h1

/-- Simultaneous $x$-axis and $y$-axis reflection symmetry pairings on the four canonical Hill root
orbits: indices `0, 2` are self-$x$ and pair-$y$ symmetric, while `1, 3` are pair-$x$ and self-$y$
symmetric. -/
theorem hill_root_x_and_y_symmetry_pairing {L : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : uniformLHat ≤ L) :
    let T := fun m ↦ hillOrbitTime n L (hillRootAngle n L m)
    let q := fun m ↦ hillOrbitFromAngle n L (hillRootAngle n L m)
    IsSymmetricXOrbit (T 0) (q 0) ∧
      IsSymmetricXOrbit (T 2) (q 2) ∧
      AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) ∧
      IsSymmetricYOrbit (T 1) (q 1) ∧
      IsSymmetricYOrbit (T 3) (q 3) ∧
      AreSymmetricYOrbits (T 0) (T 2) (q 0) (q 2) := by
  classical
  obtain ⟨_, _, hξ0, hξm, _, _, _⟩ := xi_inv_sqrt_spec hL
  have hspec := angMomFnHill_roots_Ico_zero_pi_spec hn hξ0 hξm
  let step := fun m ↦ hill_x_and_y_involution_step hn hL m
  let ι : Fin 4 → Fin 4 := fun m ↦ (step m).1.choose
  let κ : Fin 4 → Fin 4 := fun m ↦ (step m).2.choose
  have hθ : ∀ m : Fin 4, ∃ j : ℤ,
      |hillRootAngle n L m - ((m : ℝ) * Real.pi / 4 + (j : ℝ) * Real.pi)| ≤ Real.pi / 24 :=
    fun m ↦ by
      rw [hillRootAngle_def]; obtain ⟨k, _, hk⟩ := (hspec.2.1 m).2.2; exact ⟨k, hk.le⟩
  have hclsX := fin_four_x_refl_classify_mod_pi (θ := hillRootAngle n L) (ι := ι)
    (δ₁ := Real.pi / 24) (δ₂ := Real.pi / 12) hθ (by linarith [Real.pi_pos])
    (fun m ↦ (step m).1.choose_spec.1)
  have hclsY := fin_four_y_refl_classify_mod_pi (θ := hillRootAngle n L) (ι := κ)
    (δ₁ := Real.pi / 24) (δ₂ := Real.pi / 12) hθ (by linarith [Real.pi_pos])
    (fun m ↦ (step m).2.choose_spec.1)
  have h0x := (step 0).1.choose_spec.2
  have h2x := (step 2).1.choose_spec.2
  have h1x := (step 1).1.choose_spec.2
  have h1y := (step 1).2.choose_spec.2
  have h3y := (step 3).2.choose_spec.2
  have h0y := (step 0).2.choose_spec.2
  dsimp only [ι] at hclsX
  dsimp only [κ] at hclsY
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hclsX.1] at h0x; rw [isSymmetricXOrbit_def]; exact h0x.2
  · rw [hclsX.2.1] at h2x; rw [isSymmetricXOrbit_def]; exact h2x.2
  · rw [hclsX.2.2.1] at h1x; rw [areSymmetricXOrbits_def]; exact h1x
  · rw [hclsY.2.2.1] at h1y; rw [isSymmetricYOrbit_def]; exact h1y.2
  · rw [hclsY.2.2.2] at h3y; rw [isSymmetricYOrbit_def]; exact h3y.2
  · rw [hclsY.1] at h0y; rw [areSymmetricYOrbits_def]; exact h0y

/-! ### 4. Open-cone ejection separation, trace distinctness, and asymmetry negations -/

private def inCone (m : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  match m with
  | 0 => |p 1| < p 0
  | 1 => |p 0| < p 1
  | 2 => |p 1| < -p 0
  | 3 => |p 0| < -p 1

private lemma inCone_disjoint {i j : Fin 4} (hij : i ≠ j) {p : EuclideanSpace ℝ (Fin 2)}
    (hi : inCone i p) (hj : inCone j p) : False := by
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false, inCone, abs_lt] <;>
    linarith

private lemma inCone_smul_pos {m : Fin 4} {c : ℝ} (hc : 0 < c) {p : EuclideanSpace ℝ (Fin 2)} :
    inCone m (c • p) ↔ inCone m p := by
  fin_cases m <;>
    simp only [inCone, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, ← mul_neg,
      mul_lt_mul_iff_right₀ hc]

private lemma isOpen_inCone (m : Fin 4) : IsOpen {p : EuclideanSpace ℝ (Fin 2) | inCone m p} := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  fin_cases m <;> dsimp only [inCone]
  · exact isOpen_lt hc1.abs hc0
  · exact isOpen_lt hc0.abs hc1
  · exact isOpen_lt hc1.abs hc0.neg
  · exact isOpen_lt hc0.abs hc1.neg

private lemma inCone_planarReflX_iff (m : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    inCone m (Dynamics.planarReflX p) ↔
      match m with
      | 0 => inCone 0 p
      | 1 => inCone 3 p
      | 2 => inCone 2 p
      | 3 => inCone 1 p := by
  fin_cases m <;> simp [inCone]

private lemma root_double_angle_mem_inCone {m : Fin 4} {θ : ℝ}
    (hθ : ∃ k : ℤ, |θ - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| < Real.pi / 24) :
    inCone m (Dynamics.planarVec (Real.cos (2 * θ)) (Real.sin (2 * θ))) := by
  obtain ⟨k, hk⟩ := hθ
  set δ := 2 * (θ - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi))
  have hδ_lt : |δ| < Real.pi / 12 := by
    dsimp [δ]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hδ_le : |δ| ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have hsin_d : |Real.sin δ| < 1 / 3 := by
    have h1 : |Real.sin δ| ≤ |δ| := Real.abs_sin_le_abs
    linarith [Real.pi_lt_four]
  have hcos_d : 1 / 2 ≤ Real.cos δ := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg δ, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hδ_le
  have h2θ : 2 * θ = (m : ℝ) * (Real.pi / 2) + δ + (k : ℤ) * (2 * Real.pi) := by
    dsimp [δ]; ring
  have hc_per : ∀ x : ℝ, Real.cos (x + (k : ℤ) * (2 * Real.pi)) = Real.cos x :=
    fun x ↦ Real.cos_add_int_mul_two_pi x k
  have hs_per : ∀ x : ℝ, Real.sin (x + (k : ℤ) * (2 * Real.pi)) = Real.sin x :=
    fun x ↦ Real.sin_add_int_mul_two_pi x k
  fin_cases m <;> dsimp only at h2θ ⊢ <;>
    simp only [inCone, Dynamics.planarVec_zero_apply, Dynamics.planarVec_one_apply]
  · rw [h2θ]
    simp only [Nat.cast_zero, zero_mul, zero_add, hc_per, hs_per]
    linarith
  · rw [h2θ]
    simp only [Nat.cast_one, one_mul, hc_per, hs_per]
    rw [add_comm (Real.pi / 2) δ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg]
    linarith
  · rw [h2θ]
    simp only [Nat.cast_ofNat,
      show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, hc_per, hs_per]
    rw [add_comm Real.pi δ, Real.cos_add_pi, Real.sin_add_pi, neg_neg, abs_neg]
    linarith
  · rw [h2θ]
    simp only [Nat.cast_ofNat,
      show (3 : ℝ) * (Real.pi / 2) + δ = Real.pi / 2 + δ + Real.pi by ring, hc_per, hs_per]
    rw [Real.cos_add_pi, Real.sin_add_pi, add_comm (Real.pi / 2) δ, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, neg_neg]
    linarith

private lemma eventually_ejection_mem_inCone {m : Fin 4} {S_max R₀ θ₀ : ℝ}
    {P₀ : EuclideanSpace ℝ (Fin 2)} {w w' q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hS : 0 < S_max) (hR₀ : 0 < R₀)
    (hw_cont : ContinuousOn w (Icc 0 S_max)) (hne : ∀ s ∈ Ioo 0 S_max, w s ≠ 0)
    (hdw : HasDerivWithinAt w (w' 0) (Icc 0 S_max) 0) (hw0 : w 0 = 0)
    (hw'0 : w' 0 = Dynamics.planarVec (R₀ * Real.cos θ₀) (R₀ * Real.sin θ₀))
    (hθ : ∃ k : ℤ, |θ₀ - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| < Real.pi / 24)
    (hq : ∀ s ∈ Icc 0 S_max,
      q (Dynamics.leviCivitaPushTime w s) = P₀ + Dynamics.leviCivitaSq (w s)) :
    ∃ t_e ∈ Ioo 0 (Dynamics.leviCivitaPushTime w S_max),
      ∀ t ∈ Ioo 0 t_e, inCone m (q t - P₀) := by
  have hsq_in : inCone m (Dynamics.leviCivitaSq (w' 0)) := by
    have heq : Dynamics.leviCivitaSq (w' 0) =
        (R₀ ^ 2) • Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) := by
      rw [hw'0]; refine Dynamics.planarVec_ext ?_ ?_ <;>
        simp only [Dynamics.leviCivitaSq_zero_apply, Dynamics.leviCivitaSq_one_apply,
          Dynamics.planarVec_zero_apply, Dynamics.planarVec_one_apply, PiLp.smul_apply,
          smul_eq_mul, Real.cos_two_mul', Real.sin_two_mul] <;> ring
    rw [heq, inCone_smul_pos (sq_pos_of_pos hR₀)]
    exact root_double_angle_mem_inCone hθ
  have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • w s) (𝓝[>] 0) (𝓝 (w' 0)) := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hdw
    have hsub : 𝓝[Ioo 0 S_max] (0 : ℝ) ≤ 𝓝[Icc 0 S_max \ {0}] (0 : ℝ) :=
      nhdsWithin_mono _ fun x hx ↦ ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩
    have hle : 𝓝[>] (0 : ℝ) = 𝓝[Ioo 0 S_max] (0 : ℝ) := by
      rw [show Ioo 0 S_max = Ioi 0 ∩ Iio S_max by ext; simp,
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds hS))]
    exact (ht.mono_left (hle.le.trans hsub)).congr' <| by
      filter_upwards [Ioo_mem_nhdsGT hS] with x _
      simp [slope, hw0, sub_zero, vsub_eq_sub]
  have hcont_sq : Continuous Dynamics.leviCivitaSq := by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ Dynamics.leviCivitaSq u 0) := by
      simp only [Dynamics.leviCivitaSq_zero_apply]; fun_prop
    have h1 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ Dynamics.leviCivitaSq u 1) := by
      simp only [Dynamics.leviCivitaSq_one_apply]; fun_prop
    refine ((h0.smul (continuous_const (y := Dynamics.planarVec 1 0))).add
      (h1.smul (continuous_const (y := Dynamics.planarVec 0 1)))).congr fun u ↦ ?_
    exact Dynamics.planarVec_ext (by simp) (by simp)
  have hlim_sq : Tendsto (fun s : ℝ ↦ Dynamics.leviCivitaSq (s⁻¹ • w s)) (𝓝[>] 0)
      (𝓝 (Dynamics.leviCivitaSq (w' 0))) :=
    (hcont_sq.continuousAt.tendsto).comp hslope
  have hev : ∀ᶠ s in 𝓝[>] 0, inCone m (Dynamics.leviCivitaSq (s⁻¹ • w s)) :=
    hlim_sq.eventually ((isOpen_inCone m).mem_nhds hsq_in)
  obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  let δ_s := min (δ / 2) (S_max / 2)
  have hδs_pos : 0 < δ_s := lt_min (half_pos hδ_pos) (half_pos hS)
  have hδs_lt : δ_s < S_max := (min_le_right _ _).trans_lt (half_lt_self hS)
  let g : ℝ → ℝ := fun u ↦ 4 * ‖w u‖ ^ 2
  have hg_cont : ContinuousOn g (Icc 0 S_max) := continuousOn_const.mul (hw_cont.norm.pow 2)
  have hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s := fun s hs ↦ by
    dsimp [g]; positivity [norm_pos_iff.mpr (hne s hs)]
  have hmono_t := Dynamics.strictMonoOn_sundmanTime hS hg_cont hg_pos
  let t_e := Dynamics.leviCivitaPushTime w δ_s
  have hT_eq_s : Dynamics.leviCivitaPushTime w S_max = Dynamics.sundmanTime g S_max :=
    Dynamics.leviCivitaPushTime_def w S_max
  have ht_e_eq_s : t_e = Dynamics.sundmanTime g δ_s :=
    Dynamics.leviCivitaPushTime_def w δ_s
  have ht_e_pos : 0 < t_e := by
    rw [ht_e_eq_s, ← Dynamics.sundmanTime_zero g]
    exact hmono_t (left_mem_Icc.mpr hS.le) ⟨hδs_pos.le, hδs_lt.le⟩ hδs_pos
  have ht_e_lt : t_e < Dynamics.leviCivitaPushTime w S_max := by
    rw [ht_e_eq_s, hT_eq_s]
    exact hmono_t ⟨hδs_pos.le, hδs_lt.le⟩ (right_mem_Icc.mpr hS.le) hδs_lt
  refine ⟨t_e, ⟨ht_e_pos, ht_e_lt⟩, fun t ht ↦ ?_⟩
  have hT_pos : 0 < Dynamics.leviCivitaPushTime w S_max := ht_e_pos.trans ht_e_lt
  let s := Dynamics.sundmanInv g S_max t
  have hmono_s := Dynamics.strictMonoOn_sundmanInv hS hg_cont hg_pos
  have ht_mem_s : t ∈ Icc 0 (Dynamics.sundmanTime g S_max) :=
    ⟨ht.1.le, (ht.2.trans ht_e_lt).le.trans_eq hT_eq_s⟩
  have ht_e_mem_s : t_e ∈ Icc 0 (Dynamics.sundmanTime g S_max) :=
    ⟨ht_e_pos.le, ht_e_lt.le.trans_eq hT_eq_s⟩
  have hs_pos : 0 < s := by
    dsimp [s]
    rw [← Dynamics.sundmanInv_zero hS hg_cont hg_pos]
    exact hmono_s (left_mem_Icc.mpr (hT_pos.le.trans_eq hT_eq_s)) ht_mem_s ht.1
  have hs_lt : s < δ_s := by
    dsimp [s]
    rw [← Dynamics.sundmanInv_sundmanTime hS hg_cont hg_pos ⟨hδs_pos.le, hδs_lt.le⟩, ← ht_e_eq_s]
    exact hmono_s ht_mem_s ht_e_mem_s ht.2
  have hs_mem : s ∈ Icc 0 S_max := ⟨hs_pos.le, (hs_lt.trans hδs_lt).le⟩
  have hts : Dynamics.leviCivitaPushTime w s = t := by
    rw [Dynamics.leviCivitaPushTime_def]
    exact (Dynamics.sundmanTime_sundmanInv hS hg_cont hg_pos ht_mem_s).2
  have hq_eq : q t - P₀ = Dynamics.leviCivitaSq (w s) := by
    rw [← hts, hq s hs_mem, add_sub_cancel_left]
  have hw_sc : w s = s • (s⁻¹ • w s) := by rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  rw [hq_eq, hw_sc, Dynamics.leviCivitaSq_smul, inCone_smul_pos (sq_pos_of_pos hs_pos)]
  exact hδ ⟨hs_pos, hs_lt.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)⟩

private lemma pairwise_orbit_image_ne_of_reflX
    {P₀ : EuclideanSpace ℝ (Fin 2)} (hP₀ : Dynamics.planarReflX P₀ = P₀)
    {T : Fin 4 → ℝ} {q : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hspec : ∀ m : Fin 4, 0 < T m ∧ ContinuousOn (q m) (Icc 0 (T m)) ∧
      q m 0 = P₀ ∧ q m (T m) = P₀ ∧ ∀ t ∈ Ioo 0 (T m), q m t ≠ P₀)
    (heject : ∀ m : Fin 4, ∃ t_e ∈ Ioo 0 (T m), ∀ t ∈ Ioo 0 t_e, inCone m (q m t - P₀))
    (hx0 : IsSymmetricXOrbit (T 0) (q 0))
    (hx2 : IsSymmetricXOrbit (T 2) (q 2))
    (hx13 : AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3)) :
    Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
      ¬ IsSymmetricXOrbit (T 1) (q 1) ∧ ¬ IsSymmetricXOrbit (T 3) (q 3) := by
  have hx13' := hx13.symm
  rw [isSymmetricXOrbit_def] at hx0 hx2
  rw [areSymmetricXOrbits_def] at hx13 hx13'
  have hcoll : ∀ m : Fin 4, ∃ t_c ∈ Ioo 0 (T m),
      ∀ t ∈ Ioo (T m - t_c) (T m), inCone m (q m t - P₀) := fun m ↦ by
    have hconj : ∀ {ιm : Fin 4} {t : ℝ}, T ιm = T m →
        (∀ τ ∈ Icc 0 (T ιm), q m (T ιm - τ) = Dynamics.planarReflX (q ιm τ)) →
        inCone m (Dynamics.planarReflX (q ιm t - P₀)) →
        t ∈ Ioo 0 (T ιm) → inCone m (q m (T m - t) - P₀) := fun hT hrev hcone ht ↦ by
      rw [← hT, hrev _ (Ioo_subset_Icc_self ht), ← hP₀, ← Dynamics.planarReflX_sub]; exact hcone
    obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    · obtain ⟨t_e, ht_e, hce⟩ := heject 0
      refine ⟨t_e, ht_e, fun t ht ↦ ?_⟩
      have hτ : T 0 - t ∈ Ioo 0 t_e := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show t = T 0 - (T 0 - t) by ring]
      exact hconj rfl hx0 ((inCone_planarReflX_iff 0 _).mpr (hce _ hτ)) ⟨hτ.1, hτ.2.trans ht_e.2⟩
    · obtain ⟨t_e, ht_e, hce⟩ := heject 3
      refine ⟨t_e, (by simpa [hx13.1] using ht_e), fun t ht ↦ ?_⟩
      have hτ : T 1 - t ∈ Ioo 0 t_e := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show t = T 1 - (T 1 - t) by ring]
      exact hconj hx13.1.symm hx13'.2 ((inCone_planarReflX_iff 1 _).mpr (hce _ hτ))
        ⟨hτ.1, hτ.2.trans ht_e.2⟩
    · obtain ⟨t_e, ht_e, hce⟩ := heject 2
      refine ⟨t_e, ht_e, fun t ht ↦ ?_⟩
      have hτ : T 2 - t ∈ Ioo 0 t_e := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show t = T 2 - (T 2 - t) by ring]
      exact hconj rfl hx2 ((inCone_planarReflX_iff 2 _).mpr (hce _ hτ)) ⟨hτ.1, hτ.2.trans ht_e.2⟩
    · obtain ⟨t_e, ht_e, hce⟩ := heject 1
      refine ⟨t_e, (by simpa [← hx13.1] using ht_e), fun t ht ↦ ?_⟩
      have hτ : T 3 - t ∈ Ioo 0 t_e := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show t = T 3 - (T 3 - t) by ring]
      exact hconj hx13.1 hx13.2 ((inCone_planarReflX_iff 3 _).mpr (hce _ hτ))
        ⟨hτ.1, hτ.2.trans ht_e.2⟩
  have hcone_or_rmin : ∀ m : Fin 4, ∃ r_min > 0,
      ∀ t ∈ Ioo 0 (T m), ‖q m t - P₀‖ < r_min → inCone m (q m t - P₀) := fun m ↦ by
    obtain ⟨t_e, ht_e, hce⟩ := heject m
    obtain ⟨t_c, ht_c, hcc⟩ := hcoll m
    let a := min t_e (T m / 2)
    let b := max (T m - t_c) (T m / 2)
    have ha_pos : 0 < a := lt_min ht_e.1 (half_pos (hspec m).1)
    have hb_lt : b < T m := max_lt (by linarith [ht_c.1]) (half_lt_self (hspec m).1)
    have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
    have hsub : Icc a b ⊆ Ioo 0 (T m) := fun t ht ↦ ⟨ha_pos.trans_le ht.1, ht.2.trans_lt hb_lt⟩
    have hnorm_cont : ContinuousOn (fun t ↦ ‖q m t - P₀‖) (Icc a b) :=
      ((hspec m).2.1.mono (hsub.trans Ioo_subset_Icc_self)).sub continuousOn_const |>.norm
    obtain ⟨t_min, ht_min, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hnorm_cont
    refine ⟨‖q m t_min - P₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr ((hspec m).2.2.2.2 t_min
      (hsub ht_min))), fun t ht hlt ↦ ?_⟩
    by_cases hta : t < a
    · exact hce t ⟨ht.1, hta.trans_le (min_le_left _ _)⟩
    · by_cases htb : b < t
      · exact hcc t ⟨(le_max_left _ _).trans_lt htb, ht.2⟩
      · exact absurd hlt (not_lt.mpr (hmin ⟨not_lt.mp hta, not_lt.mp htb⟩))
  have hpair : Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) := by
    intro i j hij himg
    obtain ⟨t_e, ht_e, hce⟩ := heject i
    obtain ⟨r_min, hr_pos, hcone_j⟩ := hcone_or_rmin j
    have htend : Tendsto (fun t ↦ ‖q i t - P₀‖) (𝓝[>] 0) (𝓝 0) := by
      have hc := (((hspec i).2.1).continuousWithinAt ⟨le_rfl, (hspec i).1.le⟩).sub
        (continuousWithinAt_const (b := P₀)) |>.norm
      simp only [ContinuousWithinAt, Pi.sub_apply, (hspec i).2.2.1, sub_self, norm_zero] at hc
      have h1 : 𝓝[>] (0 : ℝ) = 𝓝[Ioo 0 (T i)] 0 := by
        rw [show Ioo 0 (T i) = Ioi 0 ∩ Iio (T i) by ext; simp,
          nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds (hspec i).1))]
      rw [h1]
      exact hc.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (htend.eventually (Iio_mem_nhds hr_pos))
    let t₀ := min (t_e / 2) (δ / 2)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos ht_e.1) (half_pos hδ_pos)
    have ht₀_te : t₀ < t_e := (min_le_left _ _).trans_lt (half_lt_self ht_e.1)
    have ht₀_mem : t₀ ∈ Ioo 0 (T i) := ⟨ht₀_pos, ht₀_te.trans ht_e.2⟩
    have hmem_j : q i t₀ ∈ q j '' Icc 0 (T j) := by
      rw [← himg]; exact ⟨t₀, Ioo_subset_Icc_self ht₀_mem, rfl⟩
    rcases hmem_j with ⟨τ, hτ, hτ_eq⟩
    have hne_P₀ : q i t₀ ≠ P₀ := (hspec i).2.2.2.2 t₀ ht₀_mem
    have hτ_oo : τ ∈ Ioo 0 (T j) := by
      refine ⟨lt_of_le_of_ne hτ.1 (fun h0 ↦ hne_P₀ ?_),
        lt_of_le_of_ne hτ.2 (fun hT ↦ hne_P₀ ?_)⟩
      · rw [← hτ_eq, ← h0, (hspec j).2.2.1]
      · rw [← hτ_eq, hT, (hspec j).2.2.2.1]
    have hlt_r : ‖q j τ - P₀‖ < r_min := by
      rw [hτ_eq]; exact hδ ⟨ht₀_pos, (min_le_right _ _).trans_lt (half_lt_self hδ_pos)⟩
    exact inCone_disjoint hij (hce t₀ ⟨ht₀_pos, ht₀_te⟩) (hτ_eq ▸ hcone_j τ hτ_oo hlt_r)
  have hx13_orig : AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) := by
    rw [areSymmetricXOrbits_def]; exact hx13
  refine ⟨hpair, fun h1 ↦ hpair (by decide : (1 : Fin 4) ≠ 3) ?_,
    fun h3 ↦ hpair (by decide : (1 : Fin 4) ≠ 3) ?_⟩
  · exact (hx13_orig.image_eq_reflX.trans h1.image_reflX_eq).symm
  · exact (hx13_orig.symm.image_eq_reflX.trans h3.image_reflX_eq)

/-- Complete trajectory distinctness, symmetry pairing, and asymmetry characterization for the four
canonical RTBP $n$-EC root orbits. -/
theorem rtbp_root_orbits_distinct_and_symm {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : uniformLHat ≤ L) :
    let T := fun m ↦ rtbpOrbitTime μ n L (rtbpRootAngle μ n L m)
    let q := fun m ↦ rtbpOrbitFromAngle μ n L (rtbpRootAngle μ n L m)
    let C := 3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)
    (∀ m : Fin 4, IsRTBP_nEC_Orbit μ n C (T m) (q m)) ∧
      Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
      IsSymmetricXOrbit (T 0) (q 0) ∧
      IsSymmetricXOrbit (T 2) (q 2) ∧
      AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) ∧
      ¬ IsSymmetricXOrbit (T 1) (q 1) ∧
      ¬ IsSymmetricXOrbit (T 3) (q 3) := by
  obtain ⟨_, _, hξ0, hξm, _, _, _⟩ := xi_inv_sqrt_spec hL
  have hroots := angMomFnRTBP_roots_Ico_zero_pi_spec hμ hn hξ0 hξm
  have hang_m : ∀ m : Fin 4, angMomFnRTBP μ n (1 / √L) (rtbpRootAngle μ n L m) = 0 := fun m ↦ by
    rw [rtbpRootAngle_def]; exact (hroots.2.1 m).2.1
  have hfwd := fun m ↦ rtbpOrbitLC_spec_of_angMomFn_eq_zero hμ hn hL (hang_m m)
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hsym := rtbp_root_x_symmetry_pairing hμ hn hL
  have hdist := pairwise_orbit_image_ne_of_reflX (Dynamics.planarReflX_rtbpPrimary1 μ)
    (fun m ↦ by
      have horb := (hfwd m).2.2.2.2.2.2.2.2.1
      rw [isRTBP_nEC_Orbit_def] at horb
      exact ⟨horb.1, horb.2.1, horb.2.2.1, horb.2.2.2.1,
        fun t ht ↦ (horb.2.2.2.2.1 t ht).1⟩)
    (fun m ↦ by
      let h := hfwd m
      have hk : ∃ k : ℤ,
          |rtbpRootAngle μ n L m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| <
            Real.pi / 24 := by
        rw [rtbpRootAngle_def]; obtain ⟨k, _, hk⟩ := (hroots.2.1 m).2.2; exact ⟨k, hk⟩
      simpa only [← rtbpOrbitTime_def] using eventually_ejection_mem_inCone (m := m) h.1
        (by positivity) h.2.1.continuousOn h.2.2.2.2.2.1 (h.2.2.1 0 (left_mem_Icc.mpr h.1.le))
        h.2.2.2.1 h.2.2.2.2.2.2.1 hk (fun s hs ↦ (h.2.2.2.2.2.2.2.2.2 s hs).1))
    hsym.1 hsym.2.1 hsym.2.2
  exact ⟨fun m ↦ (hfwd m).2.2.2.2.2.2.2.2.1, hdist.1, hsym.1, hsym.2.1, hsym.2.2,
    hdist.2.1, hdist.2.2⟩

/-- Complete trajectory distinctness, double reflection symmetry pairing, and asymmetry negations
for the four canonical Hill $n$-EC root orbits. -/
theorem hill_root_orbits_distinct_and_symm {L : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : uniformLHat ≤ L) :
    let T := fun m ↦ hillOrbitTime n L (hillRootAngle n L m)
    let q := fun m ↦ hillOrbitFromAngle n L (hillRootAngle n L m)
    let K := L * (n : ℝ) ^ (2 / 3 : ℝ)
    (∀ m : Fin 4, IsHill_nEC_Orbit n K (T m) (q m)) ∧
      Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
      IsSymmetricXOrbit (T 0) (q 0) ∧
      IsSymmetricXOrbit (T 2) (q 2) ∧
      AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) ∧
      ¬ IsSymmetricXOrbit (T 1) (q 1) ∧
      ¬ IsSymmetricXOrbit (T 3) (q 3) ∧
      IsSymmetricYOrbit (T 1) (q 1) ∧
      IsSymmetricYOrbit (T 3) (q 3) ∧
      AreSymmetricYOrbits (T 0) (T 2) (q 0) (q 2) ∧
      ¬ IsSymmetricYOrbit (T 0) (q 0) ∧
      ¬ IsSymmetricYOrbit (T 2) (q 2) := by
  obtain ⟨_, _, hξ0, hξm, _, _, _⟩ := xi_inv_sqrt_spec hL
  have hroots := angMomFnHill_roots_Ico_zero_pi_spec hn hξ0 hξm
  have hang_m : ∀ m : Fin 4, angMomFnHill n (1 / √L) (hillRootAngle n L m) = 0 := fun m ↦ by
    rw [hillRootAngle_def]; exact (hroots.2.1 m).2.1
  have hfwd := fun m ↦ hillOrbitLC_spec_of_angMomFn_eq_zero hn hL (hang_m m)
  have hsym := hill_root_x_and_y_symmetry_pairing hn hL
  have hdist := pairwise_orbit_image_ne_of_reflX Dynamics.planarReflX_zero
    (fun m ↦ by
      have horb := (hfwd m).2.2.2.2.2.2.2.2.1
      rw [isHill_nEC_Orbit_def] at horb
      exact ⟨horb.1, horb.2.1, horb.2.2.1, horb.2.2.2.1, horb.2.2.2.2.1⟩)
    (fun m ↦ by
      let h := hfwd m
      have hk : ∃ k : ℤ,
          |hillRootAngle n L m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| <
            Real.pi / 24 := by
        rw [hillRootAngle_def]; obtain ⟨k, _, hk⟩ := (hroots.2.1 m).2.2; exact ⟨k, hk⟩
      have hq' : ∀ s ∈ Icc 0 (hillOrbitSMax n L (hillRootAngle n L m)),
          hillOrbitFromAngle n L (hillRootAngle n L m)
            (Dynamics.leviCivitaPushTime (hillOrbitLC n L (hillRootAngle n L m)) s) =
            0 + Dynamics.leviCivitaSq (hillOrbitLC n L (hillRootAngle n L m) s) := fun s hs ↦ by
        rw [zero_add]; exact (h.2.2.2.2.2.2.2.2.2 s hs).1
      simpa only [← hillOrbitTime_def] using eventually_ejection_mem_inCone (m := m) h.1
        (by positivity) h.2.1.continuousOn h.2.2.2.2.2.1 (h.2.2.1 0 (left_mem_Icc.mpr h.1.le))
        h.2.2.2.1 h.2.2.2.2.2.2.1 hk hq')
    hsym.1 hsym.2.1 hsym.2.2.1
  have hnotY0 : ¬ IsSymmetricYOrbit (hillOrbitTime n L (hillRootAngle n L 0))
      (hillOrbitFromAngle n L (hillRootAngle n L 0)) := fun h0 ↦
    hdist.1 (by decide : (0 : Fin 4) ≠ 2)
      ((hsym.2.2.2.2.2.image_eq_reflY.trans h0.image_reflY_eq).symm)
  have hnotY2 : ¬ IsSymmetricYOrbit (hillOrbitTime n L (hillRootAngle n L 2))
      (hillOrbitFromAngle n L (hillRootAngle n L 2)) := fun h2 ↦
    hdist.1 (by decide : (0 : Fin 4) ≠ 2)
      (hsym.2.2.2.2.2.symm.image_eq_reflY.trans h2.image_reflY_eq)
  exact ⟨fun m ↦ (hfwd m).2.2.2.2.2.2.2.2.1, hdist.1, hsym.1, hsym.2.1, hsym.2.2.1,
    hdist.2.1, hdist.2.2, hsym.2.2.2.1, hsym.2.2.2.2.1, hsym.2.2.2.2.2, hnotY0, hnotY2⟩

end

end Papers.arxiv_2203_02950
