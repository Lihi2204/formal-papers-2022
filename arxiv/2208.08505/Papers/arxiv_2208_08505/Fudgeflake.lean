module

/- Source paper attribution (adapted work):
Kiko Kawamura and Tobey Mathis, "Delta-revolving sequences and self-similar sets in the plane",
arXiv:2208.08505v1 (https://arxiv.org/abs/2208.08505), Copyright (c) 2022 Kiko Kawamura and
Tobey Mathis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode; see Section 5 disclaimer of
warranties / provided without warranties). This Lean 4 formalization is an AI-generated
adaptation; the authors have not reviewed or endorsed this work (non-endorsement). -/
public import Papers.arxiv_2208_08505.KawamuraAllen

/-!
# Example 3.4: Fudgeflake, Figure 3 Companions, and Terdragon

This module formalizes Figure 3 and Example 3.4 from
Section 3 of Kawamura and Mathis (`arXiv:2208.08505v1`):

1. **Fudgeflake (`Fudgeflake`)**:
   - `Papers.arxiv_2208_08505.fudgeflakeAlpha` ($\alpha = \frac{1}{2} - \frac{\sqrt{3}}{6} i$),
     `fudgeflakeAngles` ($S = \{0, \pi/3, -2\pi/3\}$),
     `fudgeflakeConsts` ($c = (0, \alpha, \bar{\alpha})$),
     `norm_fudgeflakeAlpha_sq`, `norm_fudgeflakeAlpha_lt_one`,
     `isRevolvingAngle_neg_two_pi_div_three`, `revolvingOrder_neg_two_pi_div_three`,
     `isGeneratorSet_fudgeflakeAngles`, and
     `ncard_revolvingGroup_fudgeflakeAngles` ($|\Delta| = 6$).
   - `fudgeflakeIFS_zero`, `fudgeflakeIFS_one`, `fudgeflakeIFS_two`, and
     `Papers.arxiv_2208_08505.fudgeflake_revolving_theorem`.
   - Six-copy irredundancy: `one_mem_fudgeflakeAttractor`, `fudgeflakeAttractor_subset_closedBall`,
     `not_pow_mem_fudgeflakeAttractor`, `fudgeflake_irredundant_six_copies`, and
     `not_fudgeflake_union_of_three_copies`.
2. **Figure 3 companions and Terdragon (`Figure3AndTerdragon`)**:
   - Bottom-left Figure 3 (`figure3BottomLeftAngles`, `isGeneratorSet_figure3BottomLeftAngles`,
     `ncard_revolvingGroup_figure3BottomLeftAngles` with $|\Delta| = 4$,
     `figure3BottomLeft_revolving_theorem`).
   - Bottom-right Figure 3 (`figure3BottomRightAngles`, `isGeneratorSet_figure3BottomRightAngles`,
     `ncard_revolvingGroup_figure3BottomRightAngles` with $|\Delta| = 6$,
     `figure3BottomRight_revolving_theorem`).
   - Terdragon (`terdragonAngles`, `terdragonIFS_zero`, `terdragonIFS_one`, `terdragonIFS_two`,
     `isHyperbolicIFS_terdragonIFS`, `terdragonAttractor`, `terdragonAttractor_def`,
     `iUnion_image_terdragonAttractor`, `not_isGeneratorSet_terdragonAngles`).

## Source correspondence

- `8-16-2022-delta-revolving.tex` (`arXiv:2208.08505v1`):
  Section 3, Figure 3 (`\label{figure3}`, lines 379–395) and Example 3.4 (`\label{eq:IFS3}`, lines
  397–413).

## Formalization notes

- **Figure 3 caption discrepancy**: The Figure 3 caption (line 389) describes $(\theta_1, \theta_2)
  = (\pi / 3, -2\pi / 3)$ as "a union of 3 fudgeflake", whereas $|\Delta| = \mathrm{lcm}(6, 3) = 6$
  and all six rotated copies are irredundant (`fudgeflake_irredundant_six_copies`,
  `not_fudgeflake_union_of_three_copies`).
-/

public section

namespace Papers.arxiv_2208_08505

open Dynamics

private lemma isGeneratorSet_three {θ : Fin 3 → ℝ} (h0 : θ 0 = 0)
    (h1 : IsRevolvingAngle (θ 1)) (h2 : IsRevolvingAngle (θ 2)) (h12 : θ 1 ≠ θ 2) :
    IsGeneratorSet θ := by
  have hm1 := ((isRevolvingAngle_iff (θ 1)).mp h1).1
  have hn1 := ((isRevolvingAngle_iff (θ 1)).mp h1).2.1
  have hm2 := ((isRevolvingAngle_iff (θ 2)).mp h2).1
  have hn2 := ((isRevolvingAngle_iff (θ 2)).mp h2).2.1
  refine isGeneratorSet_of_mem_Ioc h0 (fun i j hij ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · fin_cases j
    · exact h0 ▸ ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_nonneg⟩
    · exact hm1
    · exact hm2
  · fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2

private lemma ncard_revolvingGroup_three {θ : Fin 3 → ℝ} (hgen : IsGeneratorSet θ)
    {p₁ p₂ : ℕ} (h1 : revolvingOrder (θ 1) = p₁) (h2 : revolvingOrder (θ 2) = p₂) :
    (revolvingGroup θ).ncard = Nat.lcm p₁ p₂ := by
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  rw [revolvingGroup_ncard_eq_lcm_orders hgen, herase]
  simp only [Finset.lcm_insert, Finset.lcm_singleton, normalize_eq, Fin.isValue, h1, h2]
  rfl

section Fudgeflake

/-- The Fudgeflake contraction parameter $\alpha = \frac{1}{2} - \frac{\sqrt{3}}{6} i$. -/
noncomputable def fudgeflakeAlpha : ℂ :=
  (1 / 2 : ℂ) - (Real.sqrt 3 / 6 : ℂ) * Complex.I

/-- Definitional unfolding of `Papers.arxiv_2208_08505.fudgeflakeAlpha`. -/
lemma fudgeflakeAlpha_def :
    fudgeflakeAlpha = (1 / 2 : ℂ) - (Real.sqrt 3 / 6 : ℂ) * Complex.I := by
  exact fudgeflakeAlpha.eq_1

/-- The squared complex norm of `Papers.arxiv_2208_08505.fudgeflakeAlpha` equals `1 / 3`. -/
theorem norm_fudgeflakeAlpha_sq : ‖fudgeflakeAlpha‖ ^ 2 = 1 / 3 := by
  rw [Complex.sq_norm, fudgeflakeAlpha_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_self, sub_zero, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
    Complex.mul_im, add_zero, zero_sub]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- `Papers.arxiv_2208_08505.fudgeflakeAlpha` has complex norm strictly less than `1`. -/
theorem norm_fudgeflakeAlpha_lt_one : ‖fudgeflakeAlpha‖ < 1 := by
  nlinarith [norm_nonneg fudgeflakeAlpha, norm_fudgeflakeAlpha_sq]

/-- The Fudgeflake generator angle tuple `![0, π / 3, -2 * π / 3]`. -/
noncomputable def fudgeflakeAngles : Fin 3 → ℝ :=
  ![0, Real.pi / 3, -2 * Real.pi / 3]

/-- Definitional unfolding of `Papers.arxiv_2208_08505.fudgeflakeAngles`. -/
lemma fudgeflakeAngles_def : fudgeflakeAngles = ![0, Real.pi / 3, -2 * Real.pi / 3] := by
  exact fudgeflakeAngles.eq_1

/-- The Fudgeflake translation tuple `![0, α, starRingEnd ℂ α]`. -/
noncomputable def fudgeflakeConsts : Fin 3 → ℂ :=
  ![0, fudgeflakeAlpha, starRingEnd ℂ fudgeflakeAlpha]

/-- Definitional unfolding of `Papers.arxiv_2208_08505.fudgeflakeConsts`. -/
lemma fudgeflakeConsts_def :
    fudgeflakeConsts = ![0, fudgeflakeAlpha, starRingEnd ℂ fudgeflakeAlpha] := by
  exact fudgeflakeConsts.eq_1

/-- `-2 * π / 3` is a revolving angle. -/
theorem isRevolvingAngle_neg_two_pi_div_three : IsRevolvingAngle (-2 * Real.pi / 3) := by
  rw [isRevolvingAngle_iff]
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by linarith [Real.pi_pos],
    1, 3, by decide, by decide, by decide, ?_⟩
  rw [abs_of_neg (by linarith [Real.pi_pos])]; push_cast; ring

/-- `-2 * π / 3` has `revolvingOrder` equal to `3`. -/
theorem revolvingOrder_neg_two_pi_div_three : revolvingOrder (-2 * Real.pi / 3) = 3 := by
  refine revolvingOrder_eq_of_coprime (q := -1) (p := 3) (by decide) (by decide) ?_
  push_cast; ring

/-- `Papers.arxiv_2208_08505.fudgeflakeAngles` is a generator set. -/
theorem isGeneratorSet_fudgeflakeAngles : IsGeneratorSet fudgeflakeAngles := by
  rw [fudgeflakeAngles_def]
  exact isGeneratorSet_three rfl isRevolvingAngle_pi_div_three
    isRevolvingAngle_neg_two_pi_div_three (by dsimp; linarith [Real.pi_pos])

/-- The revolving group generated by `Papers.arxiv_2208_08505.fudgeflakeAngles` has
`6 = lcm(6, 3)` elements. -/
theorem ncard_revolvingGroup_fudgeflakeAngles : (revolvingGroup fudgeflakeAngles).ncard = 6 := by
  have h1 : revolvingOrder (fudgeflakeAngles 1) = 6 := by
    rw [fudgeflakeAngles_def]; exact revolvingOrder_pi_div_three
  have h2 : revolvingOrder (fudgeflakeAngles 2) = 3 := by
    rw [fudgeflakeAngles_def]; exact revolvingOrder_neg_two_pi_div_three
  exact ncard_revolvingGroup_three isGeneratorSet_fudgeflakeAngles h1 h2

/-- Zeroth branch of the Fudgeflake IFS: $\psi_1(z) = \alpha z$. -/
theorem fudgeflakeIFS_zero (z : ℂ) :
    revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts 0 z =
      fudgeflakeAlpha * z := by
  rw [revolvingBranchIFS_zero fudgeflakeAlpha (by rw [fudgeflakeAngles_def]; rfl)]
  simp [fudgeflakeConsts_def]

/-- First branch of the Fudgeflake IFS: $\psi_2(z) = (\alpha e^{i \pi / 3}) z + \alpha$. -/
theorem fudgeflakeIFS_one (z : ℂ) :
    revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts 1 z =
      fudgeflakeAlpha * Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) * z + fudgeflakeAlpha := by
  rw [revolvingBranchIFS_apply, fudgeflakeAngles_def, fudgeflakeConsts_def]; simp

/-- Second branch of the Fudgeflake IFS:
$\psi_3(z) = (\alpha e^{-2 i \pi / 3}) z + \bar{\alpha}$. -/
theorem fudgeflakeIFS_two (z : ℂ) :
    revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts 2 z =
      fudgeflakeAlpha * Complex.exp ((-2 * Real.pi / 3 : ℂ) * Complex.I) * z +
        starRingEnd ℂ fudgeflakeAlpha := by
  rw [revolvingBranchIFS_apply, fudgeflakeAngles_def, fudgeflakeConsts_def]; simp

/-- The Fudgeflake $\Delta$-revolving power series set is the union of the six rotated copies of
the Fudgeflake attractor indexed by `revolvingGroup fudgeflakeAngles`. -/
theorem fudgeflake_revolving_theorem :
    revolvingPowerSeriesSet fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts =
      ⋃ γ ∈ revolvingGroup fudgeflakeAngles,
        (fun z ↦ γ * z) ''
          (revolvingAttractor norm_fudgeflakeAlpha_lt_one fudgeflakeAngles fudgeflakeConsts :
            Set ℂ) :=
  revolvingPowerSeriesSet_eq_iUnion_revolvingAttractor isGeneratorSet_fudgeflakeAngles
    norm_fudgeflakeAlpha_lt_one fudgeflakeConsts

private lemma exp_pi_div_three_mul_I :
    Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) =
      (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hcast : ((Real.pi / 3 : ℝ) : ℂ) = (Real.pi / 3 : ℂ) := by push_cast; rfl
  rw [← hcast, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma exp_neg_two_pi_div_three_mul_I :
    Complex.exp ((-2 * Real.pi / 3 : ℂ) * Complex.I) =
      -((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) := by
  have hsplit : (-2 * Real.pi / 3 : ℂ) * Complex.I =
      (Real.pi / 3 : ℂ) * Complex.I + -(Real.pi * Complex.I) := by ring
  rw [hsplit, Complex.exp_add, exp_pi_div_three_mul_I, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

private lemma fudgeflakeAlpha_mul_exp_pi_div_three :
    fudgeflakeAlpha * Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) = 1 - fudgeflakeAlpha := by
  rw [fudgeflakeAlpha_def, exp_pi_div_three_mul_I]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, sub_zero, Complex.sub_im, Complex.add_im, Complex.div_ofNat_im,
      Complex.one_im, zero_div, Complex.mul_im, add_zero, zero_sub]
    have hr : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [Complex.mul_im, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, sub_zero, Complex.sub_im, Complex.add_im, Complex.div_ofNat_im,
      Complex.one_im, zero_div, Complex.mul_re, add_zero, zero_sub]
    ring

private lemma starRingEnd_fudgeflakeAlpha :
    starRingEnd ℂ fudgeflakeAlpha = 1 - fudgeflakeAlpha := by
  rw [fudgeflakeAlpha_def, map_sub, map_div₀, map_one, map_ofNat, map_mul, map_div₀,
    Complex.conj_ofReal, map_ofNat, Complex.conj_I]
  ring

private lemma fudgeflakeAlpha_ne_zero : fudgeflakeAlpha ≠ 0 := by
  intro h0
  have hsq := norm_fudgeflakeAlpha_sq
  rw [h0, norm_zero] at hsq
  norm_num at hsq

private lemma norm_fudgeflakeAlpha_eq : ‖fudgeflakeAlpha‖ = 1 / Real.sqrt 3 := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  have hsq : ‖fudgeflakeAlpha‖ ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
    rw [norm_fudgeflakeAlpha_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [norm_nonneg fudgeflakeAlpha, hpos]

/-- `1 : ℂ` belongs to the Fudgeflake attractor (as the fixed point of branch `1`). -/
theorem one_mem_fudgeflakeAttractor :
    (1 : ℂ) ∈
      (revolvingAttractor norm_fudgeflakeAlpha_lt_one fudgeflakeAngles fudgeflakeConsts :
        Set ℂ) := by
  rw [revolvingAttractor_eq_series_set]
  refine ⟨fun _ ↦ 1, ?_⟩
  have hterm : ∀ n : ℕ,
      fudgeflakeAlpha ^ n * fudgeflakeConsts 1 *
          Complex.exp (∑ j ∈ Finset.range n, (fudgeflakeAngles 1 : ℂ) * Complex.I) =
        fudgeflakeAlpha *
          (fudgeflakeAlpha * Complex.exp ((Real.pi / 3 : ℂ) * Complex.I)) ^ n := by
    intro n
    have hconst1 : fudgeflakeConsts 1 = fudgeflakeAlpha := by rw [fudgeflakeConsts_def]; rfl
    have hang1 : (fudgeflakeAngles 1 : ℂ) = (Real.pi / 3 : ℂ) := by
      rw [fudgeflakeAngles_def]; simp
    rw [hconst1, hang1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.exp_nat_mul,
      mul_pow]
    ring
  have hnorm : ‖fudgeflakeAlpha * Complex.exp ((Real.pi / 3 : ℂ) * Complex.I)‖ < 1 := by
    have hcast : ((Real.pi / 3 : ℝ) : ℂ) = (Real.pi / 3 : ℂ) := by push_cast; rfl
    rw [norm_mul, ← hcast, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact norm_fudgeflakeAlpha_lt_one
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm,
    fudgeflakeAlpha_mul_exp_pi_div_three, sub_sub_cancel]
  exact (mul_inv_cancel₀ fudgeflakeAlpha_ne_zero).symm

/-- The Fudgeflake attractor is contained in the closed ball centered at `1 / 2` of radius
`(Real.sqrt 3 + 1) / 4`. -/
theorem fudgeflakeAttractor_subset_closedBall :
    (revolvingAttractor norm_fudgeflakeAlpha_lt_one fudgeflakeAngles fudgeflakeConsts : Set ℂ) ⊆
      Metric.closedBall (1 / 2 : ℂ) ((Real.sqrt 3 + 1) / 4) := by
  set R : ℝ := (Real.sqrt 3 + 1) / 4
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hR_nonneg : 0 ≤ R := by positivity
  rw [revolvingAttractor_def, complexAffineAttractor_def]
  refine attractor_subset_of_mapsTo
    (isHyperbolicIFS_complexAffineIFS
      (norm_revolvingBranchCoeff_lt_one norm_fudgeflakeAlpha_lt_one fudgeflakeAngles)
      fudgeflakeConsts)
    Metric.isClosed_closedBall ⟨(1 / 2 : ℂ), Metric.mem_closedBall_self hR_nonneg⟩ fun k z hz ↦ ?_
  rw [← revolvingBranchIFS_def]
  have hcenter_norm :
      ‖revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts k (1 / 2 : ℂ) -
        (1 / 2 : ℂ)‖ = 1 / (2 * Real.sqrt 3) := by
    have hnorm_half : ‖fudgeflakeAlpha / 2‖ = 1 / (2 * Real.sqrt 3) := by
      rw [norm_div, norm_fudgeflakeAlpha_eq, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]; ring
    have hnorm_one_sub : ‖(1 - fudgeflakeAlpha) / 2‖ = 1 / (2 * Real.sqrt 3) := by
      rw [← starRingEnd_fudgeflakeAlpha, norm_div, Complex.norm_conj, ← norm_div, hnorm_half]
    fin_cases k
    · dsimp; rw [fudgeflakeIFS_zero]
      have heq : fudgeflakeAlpha * (1 / 2 : ℂ) - (1 / 2 : ℂ) =
          -((1 - fudgeflakeAlpha) / 2) := by ring
      rw [heq, norm_neg, hnorm_one_sub]
    · dsimp; rw [fudgeflakeIFS_one, fudgeflakeAlpha_mul_exp_pi_div_three]
      have heq : (1 - fudgeflakeAlpha) * (1 / 2 : ℂ) + fudgeflakeAlpha - (1 / 2 : ℂ) =
          fudgeflakeAlpha / 2 := by ring
      rw [heq, hnorm_half]
    · dsimp
      rw [fudgeflakeIFS_two, exp_neg_two_pi_div_three_mul_I, ← exp_pi_div_three_mul_I,
        mul_neg, fudgeflakeAlpha_mul_exp_pi_div_three, starRingEnd_fudgeflakeAlpha]
      have heq : -(1 - fudgeflakeAlpha) * (1 / 2 : ℂ) + (1 - fudgeflakeAlpha) - (1 / 2 : ℂ) =
          -(fudgeflakeAlpha / 2) := by ring
      rw [heq, norm_neg, hnorm_half]
  have hdiff :
      revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts k z -
          revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts k (1 / 2 : ℂ) =
        revolvingBranchCoeff fudgeflakeAlpha fudgeflakeAngles k * (z - (1 / 2 : ℂ)) := by
    rw [revolvingBranchIFS_apply, revolvingBranchIFS_apply, revolvingBranchCoeff_apply]; ring
  have hstep :
      ‖revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts k z -
          revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts k (1 / 2 : ℂ)‖ ≤
        (1 / Real.sqrt 3) * R := by
    rw [hdiff, norm_mul, norm_revolvingBranchCoeff_eq, norm_fudgeflakeAlpha_eq]
    have hdist : ‖z - (1 / 2 : ℂ)‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact mul_le_mul_of_nonneg_left hdist (by positivity)
  have hrad_eq : (1 / Real.sqrt 3) * R + 1 / (2 * Real.sqrt 3) = R := by
    have hne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    dsimp only [R]; field_simp [hne]; nlinarith
  rw [Metric.mem_closedBall, dist_eq_norm,
    show revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts k z - (1 / 2 : ℂ) =
      (revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts k z -
          revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts k (1 / 2 : ℂ)) +
        (revolvingBranchIFS fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts k (1 / 2 : ℂ) -
          (1 / 2 : ℂ)) by ring]
  exact (norm_add_le _ _).trans (by linarith [hstep, hcenter_norm, hrad_eq])

/-- None of the five nontrivial sixth roots of unity `(exp (iπ/3)) ^ j` (`1 ≤ j < 6`) belong to
the Fudgeflake attractor. -/
theorem not_pow_mem_fudgeflakeAttractor {j : ℕ} (hj : j ∈ Finset.Ico 1 6) :
    (Complex.exp ((Real.pi / 3 : ℂ) * Complex.I)) ^ j ∉
      (revolvingAttractor norm_fudgeflakeAlpha_lt_one fudgeflakeAngles fudgeflakeConsts :
        Set ℂ) := by
  intro hmem
  have hball := fudgeflakeAttractor_subset_closedBall hmem
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  set ω : ℂ := Complex.exp ((Real.pi / 3 : ℂ) * Complex.I)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := by nlinarith
  have hR_sq_lt : ((Real.sqrt 3 + 1) / 4) ^ 2 < 1 / 2 := by nlinarith
  have hnorm_sq_le : ‖ω ^ j - (1 / 2 : ℂ)‖ ^ 2 ≤ ((Real.sqrt 3 + 1) / 4) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hball 2
  have hω_norm : ‖ω‖ = 1 := by
    have hcast : ((Real.pi / 3 : ℝ) : ℂ) = (Real.pi / 3 : ℂ) := by push_cast; rfl
    rw [show ω = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) by rw [hcast]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω_re : ω.re = 1 / 2 := by
    rw [show ω = (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I from exp_pi_div_three_mul_I]
    simp
  have hω_cube : ω ^ 3 = -1 := by
    rw [show ω ^ 3 = Complex.exp (Real.pi * Complex.I) by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring, Complex.exp_pi_mul_I]
  have hω_sq : ω ^ 2 = ω - 1 := by
    have hfac : (ω + 1) * (ω ^ 2 - ω + 1) = 0 := by
      calc (ω + 1) * (ω ^ 2 - ω + 1) = ω ^ 3 + 1 := by ring
        _ = 0 := by rw [hω_cube]; ring
    have hne : ω + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp [hω_re] at hre
      norm_num at hre
    have hquad : ω ^ 2 - ω + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
    linear_combination hquad
  have hre_le : (ω ^ j).re ≤ 1 / 2 := by
    rw [Finset.mem_Ico] at hj
    obtain ⟨hj1, hj6⟩ := hj
    interval_cases j
    · simp [hω_re]
    · rw [hω_sq]; simp [hω_re]
    · rw [hω_cube]; norm_num
    · rw [show ω ^ 4 = -ω by calc ω ^ 4 = ω ^ 3 * ω := by ring
        _ = -ω := by rw [hω_cube]; ring]
      simp [hω_re]
    · rw [show ω ^ 5 = 1 - ω by calc ω ^ 5 = ω ^ 3 * ω ^ 2 := by ring
        _ = 1 - ω := by rw [hω_cube, hω_sq]; ring,
        Complex.sub_re, Complex.one_re, hω_re]
      norm_num
  have hdist_sq : ‖ω ^ j - (1 / 2 : ℂ)‖ ^ 2 = 5 / 4 - (ω ^ j).re := by
    have hunit : (ω ^ j).re * (ω ^ j).re + (ω ^ j).im * (ω ^ j).im = 1 := by
      have h1 : ‖ω ^ j‖ ^ 2 = 1 := by rw [norm_pow, hω_norm, one_pow, one_pow]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      exact h1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.sub_im,
      Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero]
    nlinarith
  linarith

private lemma revolvingGroup_fudgeflakeAngles_eq :
    revolvingGroup fudgeflakeAngles =
      { z : ℂ | ∃ l ∈ Finset.range 6, z = (Complex.exp ((Real.pi / 3 : ℂ) * Complex.I)) ^ l } := by
  have h0 : fudgeflakeAngles 0 = 0 := by rw [fudgeflakeAngles_def]; rfl
  have h1 : fudgeflakeAngles 1 = Real.pi / 3 := by rw [fudgeflakeAngles_def]; rfl
  have h2 : fudgeflakeAngles 2 = -2 * Real.pi / 3 := by rw [fudgeflakeAngles_def]; rfl
  have hsub_eq :
      revolvingSubgroup fudgeflakeAngles = revolvingSubgroup (twoAngleSet (Real.pi / 3)) := by
    apply le_antisymm <;> rw [revolvingSubgroup_def, Subgroup.closure_le] <;>
      rintro _ ⟨j, rfl⟩ <;> fin_cases j <;> dsimp
    · rw [h0, angleUnit_zero]; exact (revolvingSubgroup _).one_mem
    · rw [h1, revolvingSubgroup_def]; exact Subgroup.subset_closure ⟨1, by simp⟩
    · have hpow : angleUnit (-2 * Real.pi / 3) = angleUnit (Real.pi / 3) ^ (-2 : ℤ) := by
        rw [angleUnit_zpow]; congr 1; push_cast; ring
      rw [h2, hpow]
      exact (revolvingSubgroup _).zpow_mem
        (revolvingSubgroup_def _ ▸ Subgroup.subset_closure ⟨1, by simp⟩) _
    · rw [twoAngleSet_zero, angleUnit_zero]; exact (revolvingSubgroup _).one_mem
    · rw [twoAngleSet_one, revolvingSubgroup_def]
      exact Subgroup.subset_closure ⟨1, by dsimp; rw [h1]⟩
  have hcast : ((Real.pi / 3 : ℝ) : ℂ) = (Real.pi / 3 : ℂ) := by push_cast; rfl
  rw [revolvingGroup_def, hsub_eq, ← revolvingGroup_def,
    revolvingGroup_twoAngleSet_eq isRevolvingAngle_pi_div_three, revolvingOrder_pi_div_three,
    hcast]

/-- All six rotated copies of the Fudgeflake attractor in
`Papers.arxiv_2208_08505.fudgeflake_revolving_theorem` are irredundant: any subset
`U ⊆ revolvingGroup fudgeflakeAngles` whose rotated copies cover
`revolvingPowerSeriesSet fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts` must equal the entire
6-element revolving group. -/
theorem fudgeflake_irredundant_six_copies {U : Set ℂ} (hU : U ⊆ revolvingGroup fudgeflakeAngles)
    (hcover :
      (⋃ γ ∈ U, (fun z ↦ γ * z) ''
          (revolvingAttractor norm_fudgeflakeAlpha_lt_one fudgeflakeAngles fudgeflakeConsts :
            Set ℂ)) =
        revolvingPowerSeriesSet fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts) :
    U = revolvingGroup fudgeflakeAngles := by
  refine Set.Subset.antisymm hU fun γ₀ hγ₀ ↦ ?_
  have hγ₀_mem :
      γ₀ ∈ revolvingPowerSeriesSet fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts := by
    rw [fudgeflake_revolving_theorem]
    exact Set.mem_iUnion₂.mpr ⟨γ₀, hγ₀, 1, one_mem_fudgeflakeAttractor, mul_one γ₀⟩
  rw [← hcover] at hγ₀_mem
  obtain ⟨γ, hγU, z, hzT, hmul⟩ := Set.mem_iUnion₂.mp hγ₀_mem
  have hγ_grp : γ ∈ revolvingGroup fudgeflakeAngles := hU hγU
  have hγ_ne : γ ≠ 0 := fun h0 ↦ zero_notMem_revolvingGroup fudgeflakeAngles (h0 ▸ hγ_grp)
  have hz_eq : z = γ⁻¹ * γ₀ := by rw [← hmul, inv_mul_cancel_left₀ hγ_ne]
  have hz_grp : z ∈ revolvingGroup fudgeflakeAngles := by
    rw [hz_eq]; exact mul_mem_revolvingGroup (inv_mem_revolvingGroup hγ_grp) hγ₀
  rw [revolvingGroup_fudgeflakeAngles_eq] at hz_grp
  obtain ⟨l, hl, rfl⟩ := hz_grp
  rw [Finset.mem_range] at hl
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · simp only [pow_zero, mul_one] at hmul; exact hmul ▸ hγU
  · exact absurd hzT (not_pow_mem_fudgeflakeAttractor (Finset.mem_Ico.mpr ⟨hlpos, hl⟩))

/-- No subset of at most `3` rotations from `revolvingGroup fudgeflakeAngles` covers
`revolvingPowerSeriesSet fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts`. -/
theorem not_fudgeflake_union_of_three_copies :
    ¬ ∃ U ⊆ revolvingGroup fudgeflakeAngles, U.ncard ≤ 3 ∧
        (⋃ γ ∈ U, (fun z ↦ γ * z) ''
            (revolvingAttractor norm_fudgeflakeAlpha_lt_one fudgeflakeAngles fudgeflakeConsts :
              Set ℂ)) =
          revolvingPowerSeriesSet fudgeflakeAlpha fudgeflakeAngles fudgeflakeConsts := by
  rintro ⟨U, hUsub, hUcard, hUeq⟩
  rw [fudgeflake_irredundant_six_copies hUsub hUeq, ncard_revolvingGroup_fudgeflakeAngles] at hUcard
  omega

end Fudgeflake

section Figure3AndTerdragon

private lemma isRevolvingAngle_neg_of_lt {θ : ℝ} (hθ : IsRevolvingAngle θ) (hlt : θ < Real.pi) :
    IsRevolvingAngle (-θ) := by
  obtain ⟨hmem, hne, q, p, hq, hp, hcop, habs⟩ := (isRevolvingAngle_iff θ).mp hθ
  exact (isRevolvingAngle_iff (-θ)).mpr
    ⟨⟨neg_lt_neg hlt, by linarith [hmem.1]⟩, neg_ne_zero.mpr hne, q, p, hq, hp, hcop,
      by rwa [abs_neg]⟩

private lemma revolvingOrder_neg (θ : ℝ) : revolvingOrder (-θ) = revolvingOrder θ := by
  have hinv : (angleUnit θ)⁻¹ = angleUnit (-θ) :=
    inv_eq_of_mul_eq_one_right (by rw [← angleUnit_add, add_neg_cancel, angleUnit_zero])
  rw [revolvingOrder_def, revolvingOrder_def, ← hinv, orderOf_inv]

private lemma isRevolvingAngle_pi_div_two : IsRevolvingAngle (Real.pi / 2) := by
  rw [isRevolvingAngle_iff]
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by positivity,
    1, 4, by decide, by decide, by decide, ?_⟩
  rw [abs_of_pos (by positivity)]; push_cast; ring

private lemma revolvingOrder_pi_div_two : revolvingOrder (Real.pi / 2) = 4 := by
  refine revolvingOrder_eq_of_coprime (q := 1) (p := 4) (by decide) (by decide) ?_
  push_cast; ring

private lemma isRevolvingAngle_neg_pi_div_two : IsRevolvingAngle (-Real.pi / 2) := by
  rw [neg_div]
  exact isRevolvingAngle_neg_of_lt isRevolvingAngle_pi_div_two (by linarith [Real.pi_pos])

private lemma revolvingOrder_neg_pi_div_two : revolvingOrder (-Real.pi / 2) = 4 := by
  rw [neg_div, revolvingOrder_neg, revolvingOrder_pi_div_two]

private lemma isRevolvingAngle_neg_pi_div_three : IsRevolvingAngle (-Real.pi / 3) := by
  rw [neg_div]
  exact isRevolvingAngle_neg_of_lt isRevolvingAngle_pi_div_three (by linarith [Real.pi_pos])

private lemma revolvingOrder_neg_pi_div_three : revolvingOrder (-Real.pi / 3) = 6 := by
  rw [neg_div, revolvingOrder_neg, revolvingOrder_pi_div_three]

/-- Companion Figure 3 (bottom-left) generator angle tuple `![0, π / 2, -π / 2]`. -/
noncomputable def figure3BottomLeftAngles : Fin 3 → ℝ :=
  ![0, Real.pi / 2, -Real.pi / 2]

/-- Definitional unfolding of `Papers.arxiv_2208_08505.figure3BottomLeftAngles`. -/
lemma figure3BottomLeftAngles_def :
    figure3BottomLeftAngles = ![0, Real.pi / 2, -Real.pi / 2] := by
  exact figure3BottomLeftAngles.eq_1

/-- `Papers.arxiv_2208_08505.figure3BottomLeftAngles` is a generator set. -/
theorem isGeneratorSet_figure3BottomLeftAngles : IsGeneratorSet figure3BottomLeftAngles := by
  rw [figure3BottomLeftAngles_def]
  exact isGeneratorSet_three rfl isRevolvingAngle_pi_div_two
    isRevolvingAngle_neg_pi_div_two (by dsimp; linarith [Real.pi_pos])

/-- The revolving group generated by `Papers.arxiv_2208_08505.figure3BottomLeftAngles` has
`4 = lcm(4, 4)` elements. -/
theorem ncard_revolvingGroup_figure3BottomLeftAngles :
    (revolvingGroup figure3BottomLeftAngles).ncard = 4 :=
  ncard_revolvingGroup_three isGeneratorSet_figure3BottomLeftAngles (p₁ := 4) (p₂ := 4)
    (by rw [figure3BottomLeftAngles_def]; exact revolvingOrder_pi_div_two)
    (by rw [figure3BottomLeftAngles_def]; exact revolvingOrder_neg_pi_div_two)

/-- The Figure 3 (bottom-left) $\Delta$-revolving power series set is the union of four rotated
copies of its self-similar attractor. -/
theorem figure3BottomLeft_revolving_theorem :
    revolvingPowerSeriesSet fudgeflakeAlpha figure3BottomLeftAngles fudgeflakeConsts =
      ⋃ γ ∈ revolvingGroup figure3BottomLeftAngles, (fun z ↦ γ * z) ''
        (revolvingAttractor norm_fudgeflakeAlpha_lt_one figure3BottomLeftAngles fudgeflakeConsts :
          Set ℂ) :=
  revolvingPowerSeriesSet_eq_iUnion_revolvingAttractor
    isGeneratorSet_figure3BottomLeftAngles norm_fudgeflakeAlpha_lt_one fudgeflakeConsts

/-- Companion Figure 3 (bottom-right) generator angle tuple `![0, π / 3, -π / 3]`. -/
noncomputable def figure3BottomRightAngles : Fin 3 → ℝ :=
  ![0, Real.pi / 3, -Real.pi / 3]

/-- Definitional unfolding of `Papers.arxiv_2208_08505.figure3BottomRightAngles`. -/
lemma figure3BottomRightAngles_def :
    figure3BottomRightAngles = ![0, Real.pi / 3, -Real.pi / 3] := by
  exact figure3BottomRightAngles.eq_1

/-- `Papers.arxiv_2208_08505.figure3BottomRightAngles` is a generator set. -/
theorem isGeneratorSet_figure3BottomRightAngles : IsGeneratorSet figure3BottomRightAngles := by
  rw [figure3BottomRightAngles_def]
  exact isGeneratorSet_three rfl isRevolvingAngle_pi_div_three
    isRevolvingAngle_neg_pi_div_three (by dsimp; linarith [Real.pi_pos])

/-- The revolving group generated by `Papers.arxiv_2208_08505.figure3BottomRightAngles` has
`6 = lcm(6, 6)` elements. -/
theorem ncard_revolvingGroup_figure3BottomRightAngles :
    (revolvingGroup figure3BottomRightAngles).ncard = 6 :=
  ncard_revolvingGroup_three isGeneratorSet_figure3BottomRightAngles (p₁ := 6) (p₂ := 6)
    (by rw [figure3BottomRightAngles_def]; exact revolvingOrder_pi_div_three)
    (by rw [figure3BottomRightAngles_def]; exact revolvingOrder_neg_pi_div_three)

/-- The Figure 3 (bottom-right) $\Delta$-revolving power series set is the union of six rotated
copies of its self-similar attractor. -/
theorem figure3BottomRight_revolving_theorem :
    revolvingPowerSeriesSet fudgeflakeAlpha figure3BottomRightAngles fudgeflakeConsts =
      ⋃ γ ∈ revolvingGroup figure3BottomRightAngles, (fun z ↦ γ * z) ''
        (revolvingAttractor norm_fudgeflakeAlpha_lt_one figure3BottomRightAngles fudgeflakeConsts :
          Set ℂ) :=
  revolvingPowerSeriesSet_eq_iUnion_revolvingAttractor
    isGeneratorSet_figure3BottomRightAngles norm_fudgeflakeAlpha_lt_one fudgeflakeConsts

/-- The Terdragon angle tuple `![0, 2 * π / 3, 0]`. -/
noncomputable def terdragonAngles : Fin 3 → ℝ :=
  ![0, 2 * Real.pi / 3, 0]

/-- Definitional unfolding of `Papers.arxiv_2208_08505.terdragonAngles`. -/
lemma terdragonAngles_def : terdragonAngles = ![0, 2 * Real.pi / 3, 0] := by
  exact terdragonAngles.eq_1

/-- Zeroth branch of the Terdragon IFS: $\psi_1(z) = \alpha z$. -/
theorem terdragonIFS_zero (z : ℂ) :
    revolvingBranchIFS fudgeflakeAlpha terdragonAngles fudgeflakeConsts 0 z =
      fudgeflakeAlpha * z := by
  rw [revolvingBranchIFS_zero fudgeflakeAlpha (by rw [terdragonAngles_def]; rfl)]
  simp [fudgeflakeConsts_def]

/-- First branch of the Terdragon IFS: $\psi_2(z) = (\alpha e^{2 i \pi / 3}) z + \alpha$. -/
theorem terdragonIFS_one (z : ℂ) :
    revolvingBranchIFS fudgeflakeAlpha terdragonAngles fudgeflakeConsts 1 z =
      fudgeflakeAlpha * Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I) * z +
        fudgeflakeAlpha := by
  rw [revolvingBranchIFS_apply, terdragonAngles_def, fudgeflakeConsts_def]; simp

/-- Second branch of the Terdragon IFS: $\psi_3(z) = \alpha z + \bar{\alpha}$. -/
theorem terdragonIFS_two (z : ℂ) :
    revolvingBranchIFS fudgeflakeAlpha terdragonAngles fudgeflakeConsts 2 z =
      fudgeflakeAlpha * z + starRingEnd ℂ fudgeflakeAlpha := by
  rw [revolvingBranchIFS_apply, terdragonAngles_def, fudgeflakeConsts_def]; simp

/-- The Terdragon IFS is a hyperbolic iterated function system on $\mathbb{C}$. -/
theorem isHyperbolicIFS_terdragonIFS :
    IsHyperbolicIFS (revolvingBranchIFS fudgeflakeAlpha terdragonAngles fudgeflakeConsts) :=
  isHyperbolicIFS_revolvingBranchIFS norm_fudgeflakeAlpha_lt_one terdragonAngles fudgeflakeConsts

/-- The Terdragon self-similar attractor in $\mathbb{C}$. -/
noncomputable def terdragonAttractor : TopologicalSpace.NonemptyCompacts ℂ :=
  revolvingAttractor norm_fudgeflakeAlpha_lt_one terdragonAngles fudgeflakeConsts

/-- Definitional unfolding of `Papers.arxiv_2208_08505.terdragonAttractor`. -/
lemma terdragonAttractor_def :
    terdragonAttractor =
      revolvingAttractor norm_fudgeflakeAlpha_lt_one terdragonAngles fudgeflakeConsts :=
  terdragonAttractor.eq_1

/-- The Terdragon attractor equals the union of its images under the three branches of the
Terdragon IFS. -/
theorem iUnion_image_terdragonAttractor :
    (⋃ k : Fin 3,
      revolvingBranchIFS fudgeflakeAlpha terdragonAngles fudgeflakeConsts k ''
        (terdragonAttractor : Set ℂ)) =
      (terdragonAttractor : Set ℂ) := by
  rw [terdragonAttractor_def]
  exact iUnion_image_revolvingAttractor
    norm_fudgeflakeAlpha_lt_one terdragonAngles fudgeflakeConsts

/-- `Papers.arxiv_2208_08505.terdragonAngles` is not a generator set because $\theta_2 = 0 =
\theta_0$, so Theorem 3.3 does not apply directly to it. -/
theorem not_isGeneratorSet_terdragonAngles : ¬ IsGeneratorSet terdragonAngles := by
  rw [terdragonAngles_def]
  exact not_isGeneratorSet_terdragon

end Figure3AndTerdragon

end Papers.arxiv_2208_08505
