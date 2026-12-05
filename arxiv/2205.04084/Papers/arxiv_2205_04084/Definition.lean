module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.FractionalEvolution.HalfLaplacian
public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian

import TauCeti.Analysis.SpecialFunctions.Gamma.FractionalMoment
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Laplacian Definition, Normalization, Principal Value, and 1D Bridges

Formalization of Section 2 and the second-difference characterization in Section 3 of
Debajyoti Choudhuri, *A quick sneak-peek at the $s$-fractional Laplacian operator*
(`arXiv:2205.04084`), together with exact constant reconciliations and discrepancy witnesses
against the canonical operators `TauCeti.RealFracSobolev.fracLaplacianPointwise` and
`FractionalEvolution.fracLaplacian1D`.

## Main declarations

* `Papers.arxiv_2205_04084.fracLaplacianPaperConst`,
  `Papers.arxiv_2205_04084.fracLaplacianPaperConst_def`,
  `Papers.arxiv_2205_04084.fracLaplacianPaperConst_pos`,
  `Papers.arxiv_2205_04084.fractionalKernelConst_two_mul_eq_s_mul_paperConst`,
  `Papers.arxiv_2205_04084.fractionalKernelConst_one_one`,
  `Papers.arxiv_2205_04084.fracLaplacianPaperConst_one_half`,
  `Papers.arxiv_2205_04084.fractionalKernelConst_one_one_ne_paperConst`,
  `Papers.arxiv_2205_04084.fracLaplacianConst1D_eq_fractionalKernelConst`: paper constant, exact
  factor-of-`s` relation `c_{N, 2s} = s * C_{N, s}^{\mathrm{paper}}`, half-order comparison at
  `N = 1, s = 1 / 2`, and 1D Gamma reflection equivalence.
* `Papers.arxiv_2205_04084.fracLaplacianRawPV`, `Papers.arxiv_2205_04084.fracLaplacianPV`,
  `Papers.arxiv_2205_04084.integrableOn_sub_div_norm_compl_ball`,
  `Papers.arxiv_2205_04084.integral_sub_div_norm_compl_ball_eq`,
  `Papers.arxiv_2205_04084.integrable_second_diff_div_norm_rpow`,
  `Papers.arxiv_2205_04084.tendsto_fracLaplacianPV_eq_fracLaplacianPointwise`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_eq_fracLaplacianPointwise`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_eq_fracLaplacianPointwise_of_contDiff`: principal-value
  fractional Laplacian on finite-dimensional inner product spaces, antipodal symmetrization,
  second-difference integrability, and exact `ε → 0⁺` convergence to `fracLaplacianPointwise`.
* `Papers.arxiv_2205_04084.fracLaplacian1D_eq_fracLaplacianPointwise`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_eq_fracLaplacian1D`,
  `Papers.arxiv_2205_04084.fracLaplacianPaperSecondDiff`,
  `Papers.arxiv_2205_04084.fracLaplacianPaperSecondDiff_eq_neg_two_div_mul_fracLaplacian1D`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_inv_one_add_sq_zero`,
  `Papers.arxiv_2205_04084.fracLaplacianPaperSecondDiff_inv_one_add_sq_zero`,
  `pos_fracLaplacian1D_and_neg_fracLaplacianPaperSecondDiff_inv_one_add_sq`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_inv_one_add_sq_zero`: 1D compatibility bridges and
  explicit sign-and-scale discrepancy witness on `(1 + y ^ 2)⁻¹` at `x = 0`, `s = 1 / 2`.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Section 2, `\label{frac_lap}` (lines 92–96) and line 103:
    `Papers.arxiv_2205_04084.fracLaplacianPaperConst`,
    `Papers.arxiv_2205_04084.fractionalKernelConst_two_mul_eq_s_mul_paperConst`,
    `Papers.arxiv_2205_04084.fracLaplacianConst1D_eq_fractionalKernelConst`.
  - Section 2, `\label{frac_lap_PV_sense}` (lines 98–102):
    `Papers.arxiv_2205_04084.fracLaplacianRawPV`, `Papers.arxiv_2205_04084.fracLaplacianPV`,
    `Papers.arxiv_2205_04084.integrableOn_sub_div_norm_compl_ball`,
    `Papers.arxiv_2205_04084.integral_sub_div_norm_compl_ball_eq`,
    `Papers.arxiv_2205_04084.integrable_second_diff_div_norm_rpow`,
    `Papers.arxiv_2205_04084.tendsto_fracLaplacianPV_eq_fracLaplacianPointwise`,
    `Papers.arxiv_2205_04084.fracLaplacianPV_eq_fracLaplacianPointwise`,
    `Papers.arxiv_2205_04084.fracLaplacianPV_eq_fracLaplacianPointwise_of_contDiff`,
    `Papers.arxiv_2205_04084.fracLaplacian1D_eq_fracLaplacianPointwise`,
    `Papers.arxiv_2205_04084.fracLaplacianPV_eq_fracLaplacian1D`.
  - Section 3, `\label{frac_lap_2}` (lines 158–162):
    `Papers.arxiv_2205_04084.fracLaplacianPaperSecondDiff`,
    `Papers.arxiv_2205_04084.fracLaplacianPaperSecondDiff_eq_neg_two_div_mul_fracLaplacian1D`,
    `Papers.arxiv_2205_04084.fracLaplacian1D_inv_one_add_sq_zero`,
    `Papers.arxiv_2205_04084.fracLaplacianPaperSecondDiff_inv_one_add_sq_zero`,
    `pos_fracLaplacian1D_and_neg_fracLaplacianPaperSecondDiff_inv_one_add_sq`.

## Formalization Notes

* Line 103 states `C_{N,s} = 4^s Γ(N/2 + s) / (π^{N/2} Γ(1 - s))`; because `Γ(1 - s) = -s Γ(-s)`
  for `0 < s < 1`, the standard fractional Laplacian normalization is
  `s * C_{N,s} = 4^s Γ(N/2 + s) / (π^{N/2} |Γ(-s)|)`. At `N = 1, s = 1 / 2`, the true constant is
  `π⁻¹` while the paper formula gives `2 / π`.
* Display `\eqref{frac_lap_PV_sense}` (line 100) omits the normalizing factor `C_{N,s}` outside the
  `ε → 0⁺` limit (`fracLaplacianRawPV` models the unnormalized limit and `fracLaplacianPV`
  restores the canonical factor `c_{N, 2s}`).
* Display `\eqref{frac_lap_2}` (line 160) writes `C_{N,s} ∫ (u(x+y) + u(x-y) - 2u(x)) / |y|^{1+2s}`
  without the factor `-1/2` (and with `C_{N,s}` rather than `c_{1, 2s}`), flipping the sign and
  scaling by `-2 / s`: on `(1 + y ^ 2)⁻¹` at `x = 0, s = 1 / 2`, the true value is `1 > 0` while
  the displayed formula evaluates to `-4 < 0`.
-/

@[expose] public section

noncomputable section


namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

section NormalizationConstants

/-- Paper normalization constant `4^s * Γ(N/2 + s) / (π^{N/2} * Γ(1 - s))` on `ℝ^N`. -/
def fracLaplacianPaperConst (N : ℕ) (s : ℝ) : ℝ :=
  4 ^ s * Real.Gamma ((N : ℝ) / 2 + s) / (Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (1 - s))

/-- Definitional formula for `fracLaplacianPaperConst`. -/
theorem fracLaplacianPaperConst_def (N : ℕ) (s : ℝ) :
    fracLaplacianPaperConst N s =
      4 ^ s * Real.Gamma ((N : ℝ) / 2 + s) / (Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (1 - s)) :=
  rfl

/-- Strict positivity of `fracLaplacianPaperConst N s` for `0 < s < 1`. -/
theorem fracLaplacianPaperConst_pos (N : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < fracLaplacianPaperConst N s := by
  rw [fracLaplacianPaperConst_def]
  have hγ₁ : 0 < Real.Gamma ((N : ℝ) / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
  have hγ₂ : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  have hπ : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

/-- Exact factor-of-`s` discrepancy between the standard normalization constant
`MeasureTheory.fractionalKernelConst N (2 * s)` and `fracLaplacianPaperConst N s` for
`0 < s < 1`. -/
theorem fractionalKernelConst_two_mul_eq_s_mul_paperConst (N : ℕ) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    MeasureTheory.fractionalKernelConst N (2 * s) = s * fracLaplacianPaperConst N s := by
  rw [TauCeti.RealFracSobolev.fractionalKernelConst_two_mul_eq_paper_const N hs₀ hs₁,
    fracLaplacianPaperConst_def]
  have hrec : Real.Gamma (1 - s) = -s * Real.Gamma (-s) := by
    simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (neg_ne_zero.mpr hs₀.ne')
  have hg_pos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  have hg_neg : Real.Gamma (-s) < 0 := by nlinarith
  have hγ_abs : s * |Real.Gamma (-s)| = Real.Gamma (1 - s) := by
    rw [abs_of_neg hg_neg, hrec]
    ring
  rw [← hγ_abs]
  have hπ : Real.pi ^ ((N : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have habs_ne : |Real.Gamma (-s)| ≠ 0 := abs_ne_zero.mpr hg_neg.ne
  field_simp [hs₀.ne', hπ, habs_ne]

/-- Exact value `MeasureTheory.fractionalKernelConst 1 (2 * (1 / 2)) = π⁻¹`. -/
theorem fractionalKernelConst_one_one :
    MeasureTheory.fractionalKernelConst 1 (2 * (1 / 2 : ℝ)) = Real.pi⁻¹ := by
  rw [MeasureTheory.fractionalKernelConst_def]
  have hnorm : ((1 : ℕ) : ℝ) = 1 := by norm_num
  have h1 : (2 * (1 / 2 : ℝ) : ℝ) = 1 := by norm_num
  have h2 : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hnorm, h1, h2, h3, sub_self, Real.rpow_zero, mul_one, one_mul, Real.Gamma_one,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt Real.pi_pos.le, one_div]

/-- Exact value `fracLaplacianPaperConst 1 (1 / 2) = 2 / π`. -/
theorem fracLaplacianPaperConst_one_half :
    fracLaplacianPaperConst 1 (1 / 2 : ℝ) = 2 / Real.pi := by
  rw [fracLaplacianPaperConst_def]
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h1 : ((1 : ℕ) : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h3 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [h4, h1, h2, h3, Real.Gamma_one, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    Real.mul_self_sqrt Real.pi_pos.le, mul_one]

/-- Separation witness at `N = 1, s = 1 / 2`: the canonical normalization `π⁻¹` differs from
`fracLaplacianPaperConst 1 (1 / 2) = 2 / π`. -/
theorem fractionalKernelConst_one_one_ne_paperConst :
    MeasureTheory.fractionalKernelConst 1 (2 * (1 / 2 : ℝ)) ≠
      fracLaplacianPaperConst 1 (1 / 2 : ℝ) := by
  rw [fractionalKernelConst_one_one, fracLaplacianPaperConst_one_half]
  intro h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at h
  linarith

end NormalizationConstants



/-- Exact equivalence between `FractionalEvolution.fracLaplacianConst1D s` and the 1D
normalization `MeasureTheory.fractionalKernelConst 1 (2 * s)` for `0 < s < 1`. -/
theorem fracLaplacianConst1D_eq_fractionalKernelConst {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    FractionalEvolution.fracLaplacianConst1D s = MeasureTheory.fractionalKernelConst 1 (2 * s) := by
  rw [FractionalEvolution.fracLaplacianConst1D_def, MeasureTheory.fractionalKernelConst_def]
  have h2s_pos : 0 < 2 * s := by linarith
  have hmom := Real.Gamma_mul_sin_pi_div_two (q := 2 * s) h2s_pos
  have hrec := Real.Gamma_add_one h2s_pos.ne'
  have hpi_pow : Real.pi ^ (((1 : ℕ) : ℝ) / 2) = √Real.pi := by
    rw [Nat.cast_one, ← Real.sqrt_eq_rpow]
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hγ_ne : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)).ne'
  have harg₂ : 1 - 2 * s / 2 = 1 - s := by ring
  rw [show Real.pi * (2 * s) / 2 = Real.pi * s by ring, harg₂] at hmom
  rw [hpi_pow, harg₂, hrec, show ((1 : ℕ) : ℝ) + 2 * s = 2 * s + 1 by norm_num; ring]
  field_simp [Real.pi_ne_zero, hsqrt_ne, hγ_ne] at hmom ⊢
  exact hmom



section ContDiffSecondDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local quadratic second-difference bound on a `C²` neighborhood of `x`. -/
private lemma exists_second_diff_bound_of_contDiffAt {u : E → ℝ} {x : E}
    (hu_diff : ContDiffAt ℝ 2 u x) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ ≤ δ →
      |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨f', ⟨u₁, hu₁_nhds, hf'⟩, hu_f'⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hu_diff
  obtain ⟨f'', u₂, hu₂_nhds, hf''_cont, hf''⟩ := contDiffAt_one_iff.mp hu_f'
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu₁_nhds hu₂_nhds)
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall x δ ⊆ u₁ ∩ u₂ :=
    (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith)).trans hr_sub
  obtain ⟨K, hK⟩ := (isCompact_closedBall x δ).exists_bound_of_continuousOn
    (hf''_cont.mono (hcb_sub.trans inter_subset_right))
  have hK_nn : 0 ≤ K := (norm_nonneg (f'' x)).trans
    (hK x (Metric.mem_closedBall_self hδ_pos.le))
  refine ⟨2 * K, δ, hδ_pos, fun h hh ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ u (x + t • h) + u (x - t • h) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ (f' (x + t • h) - f' (x - t • h)) h
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hmem1 : x + t • h ∈ Metric.closedBall x δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh
    have hmem2 : x - t • h ∈ Metric.closedBall x δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hu1 : HasDerivAt (fun s : ℝ ↦ u (x + s • h)) (f' (x + t • h) h) t :=
      (hf' _ (hcb_sub hmem1).1).comp_hasDerivAt t h1
    have hu2 : HasDerivAt (fun s : ℝ ↦ u (x - s • h)) (-(f' (x - t • h) h)) t := by
      simpa [Function.comp_def] using (hf' _ (hcb_sub hmem2).1).comp_hasDerivAt t h2
    exact ((hu1.add hu2).sub_const (2 * u x)).congr_deriv (by simp [g', sub_eq_add_neg])
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * K * ‖h‖ ^ 2 := fun t ht ↦ by
    have hmem1 : x + t • h ∈ Metric.closedBall x δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh
    have hmem2 : x - t • h ∈ Metric.closedBall x δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh
    have hmv : ‖f' (x + t • h) - f' (x - t • h)‖ ≤ K * ‖(x + t • h) - (x - t • h)‖ :=
      (convex_closedBall x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y hy ↦ (hf'' y (hcb_sub hy).2).hasFDerivWithinAt)
        (fun y hy ↦ by simpa [Real.norm_eq_abs] using hK y hy) hmem2 hmem1
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      have heq : (x + t • h) - (x - t • h) = (2 * t) • h := by
        calc (x + t • h) - (x - t • h) = t • h + t • h := by abel
          _ = (2 * t) • h := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖f' (x + t • h) - f' (x - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (K * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (K * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = 2 * K * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) (fun t ht ↦ hbd t ht)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = u (x + h) + u (x - h) - 2 * u x := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt
  simpa using hmvt

end ContDiffSecondDiff

section PrincipalValue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unnormalized principal-value fractional Laplacian limit
`lim_{ε → 0⁺} ∫_{y ∉ B_ε(x)} (u(x) - u(y)) / ‖x - y‖^{dim E + 2s}`. -/
def fracLaplacianRawPV (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
    ∫ y in (Metric.ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)

/-- Definitional formula for `fracLaplacianRawPV`. -/
theorem fracLaplacianRawPV_def (s : ℝ) (u : E → ℝ) (x : E) :
    fracLaplacianRawPV s u x = Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
      ∫ y in (Metric.ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
  rfl

/-- `fracLaplacianRawPV` vanishes on every constant function. -/
@[simp]
theorem fracLaplacianRawPV_const (s c : ℝ) (x : E) :
    fracLaplacianRawPV s (fun _ ↦ c) x = 0 := by
  rw [fracLaplacianRawPV_def]
  have hzero : (fun ε : ℝ ↦ ∫ y in (Metric.ball x ε)ᶜ,
      (c - c) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) = fun _ ↦ (0 : ℝ) := by
    ext ε
    simp
  rw [hzero]
  exact tendsto_const_nhds.limUnder_eq

/-- `fracLaplacianRawPV` vanishes on the zero function. -/
@[simp]
theorem fracLaplacianRawPV_zero (s : ℝ) (x : E) :
    fracLaplacianRawPV s (0 : E → ℝ) x = 0 :=
  fracLaplacianRawPV_const s 0 x

/-- Adding a constant leaves `fracLaplacianRawPV` invariant. -/
@[simp]
theorem fracLaplacianRawPV_add_const (s : ℝ) (u : E → ℝ) (c : ℝ) (x : E) :
    fracLaplacianRawPV s (fun y ↦ u y + c) x = fracLaplacianRawPV s u x := by
  rw [fracLaplacianRawPV_def, fracLaplacianRawPV_def]
  congr 1
  ext ε
  refine setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun y _ ↦ ?_
  ring

/-- Negation linearity of `fracLaplacianRawPV` when the principal-value limit exists. -/
theorem fracLaplacianRawPV_neg {s : ℝ} {u : E → ℝ} {x : E}
    (hlim : ∃ L : ℝ, Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball x ε)ᶜ,
      (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) (𝓝[>] 0) (𝓝 L)) :
    fracLaplacianRawPV s (fun y ↦ -u y) x = -fracLaplacianRawPV s u x := by
  obtain ⟨L, hL⟩ := hlim
  rw [fracLaplacianRawPV_def]
  have hneg_fn : (fun ε : ℝ ↦ ∫ y in (Metric.ball x ε)ᶜ,
      (-u x - -u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      fun ε : ℝ ↦ -(∫ y in (Metric.ball x ε)ᶜ,
        (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    ext ε
    rw [← integral_neg]
    refine setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun y _ ↦ ?_
    ring
  rw [hneg_fn, hL.neg.limUnder_eq, fracLaplacianRawPV_def, hL.limUnder_eq]

/-- Scalar homogeneity of `fracLaplacianRawPV` when the principal-value limit exists. -/
theorem fracLaplacianRawPV_smul (a : ℝ) {s : ℝ} {u : E → ℝ} {x : E}
    (hlim : ∃ L : ℝ, Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball x ε)ᶜ,
      (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) (𝓝[>] 0) (𝓝 L)) :
    fracLaplacianRawPV s (fun y ↦ a * u y) x = a * fracLaplacianRawPV s u x := by
  obtain ⟨L, hL⟩ := hlim
  rw [fracLaplacianRawPV_def]
  have hsmul_fn : (fun ε : ℝ ↦ ∫ y in (Metric.ball x ε)ᶜ,
      (a * u x - a * u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      fun ε : ℝ ↦ a * (∫ y in (Metric.ball x ε)ᶜ,
        (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    ext ε
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun y _ ↦ ?_
    ring
  rw [hsmul_fn, (hL.const_mul a).limUnder_eq, fracLaplacianRawPV_def, hL.limUnder_eq]

/-- Normalized principal-value fractional Laplacian
`(-Δ)^s u(x) = c_{dim E, 2s} * lim_{ε → 0⁺} ∫_{y ∉ B_ε(x)} (u(x) - u(y)) / ‖x - y‖^{dim E + 2s}`.
-/
def fracLaplacianPV (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) * fracLaplacianRawPV s u x

/-- Definitional formula for `fracLaplacianPV`. -/
theorem fracLaplacianPV_def (s : ℝ) (u : E → ℝ) (x : E) :
    fracLaplacianPV s u x =
      MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        fracLaplacianRawPV s u x :=
  rfl

/-- `fracLaplacianPV` vanishes on every constant function. -/
@[simp]
theorem fracLaplacianPV_const (s c : ℝ) (x : E) :
    fracLaplacianPV s (fun _ ↦ c) x = 0 := by
  simp [fracLaplacianPV_def]

/-- `fracLaplacianPV` vanishes on the zero function. -/
@[simp]
theorem fracLaplacianPV_zero (s : ℝ) (x : E) :
    fracLaplacianPV s (0 : E → ℝ) x = 0 := by
  simp [fracLaplacianPV_def]

/-- Adding a constant leaves `fracLaplacianPV` invariant. -/
@[simp]
theorem fracLaplacianPV_add_const (s : ℝ) (u : E → ℝ) (c : ℝ) (x : E) :
    fracLaplacianPV s (fun y ↦ u y + c) x = fracLaplacianPV s u x := by
  simp [fracLaplacianPV_def]

/-- Exterior integrability of the first-difference fractional Laplacian kernel outside any
open ball `B_ε(x)` (`ε > 0`) for `0 < s` and any bounded a.e. strongly measurable function `u`. -/
theorem integrableOn_sub_div_norm_compl_ball [Nontrivial E] {s M : ℝ} (hs₀ : 0 < s)
    {u : E → ℝ} (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M)
    (x : E) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : E ↦
      (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) (Metric.ball x ε)ᶜ volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by positivity
  have htail_origin :
      IntegrableOn (fun z : E ↦ ‖z‖ ^ (-α)) (Metric.closedBall (0 : E) (ε / 2))ᶜ volume := by
    refine (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
      (s := -α) (R := ε / 2) (by positivity)).mpr ?_
    dsimp only [α]
    linarith
  have htail_x :
      IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-α)) (Metric.closedBall x (ε / 2))ᶜ volume := by
    have hpre : (fun z : E ↦ x + z) ⁻¹' (Metric.closedBall x (ε / 2))ᶜ =
        (Metric.closedBall (0 : E) (ε / 2))ᶜ := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm]
    have hmp := (measurePreserving_add_left (volume : Measure E) x).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft x : E ≃ᵐ E).measurableEmbedding
      (s := (Metric.closedBall x (ε / 2))ᶜ) (f := fun y : E ↦ ‖x - y‖ ^ (-α))
    rw [hpre] at hmp
    refine hmp.mp (htail_origin.congr_fun (fun z _ ↦ ?_)
      isClosed_closedBall.isOpen_compl.measurableSet)
    simp [Function.comp_apply, norm_neg]
  have hsub : (Metric.ball x ε)ᶜ ⊆ (Metric.closedBall x (ε / 2))ᶜ := by
    intro y hy
    simp only [Set.mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall, not_lt, not_le] at hy ⊢
    linarith
  have htail_ball : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-α)) (Metric.ball x ε)ᶜ volume :=
    htail_x.mono_set hsub
  have hm_num : AEStronglyMeasurable (fun y : E ↦ u x - u y) volume :=
    aestronglyMeasurable_const.sub hu_meas
  have hm_den : Measurable (fun y : E ↦ (‖x - y‖ ^ α)⁻¹) :=
    ((continuous_const.sub continuous_id).measurable.norm.pow_const α).inv
  have hm : AEStronglyMeasurable
      (fun y : E ↦ (u x - u y) / ‖x - y‖ ^ α) (volume.restrict (Metric.ball x ε)ᶜ) :=
    ((hm_num.mul hm_den.aestronglyMeasurable).congr
      (.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)).restrict
  refine (htail_ball.const_mul (2 * M)).mono' hm
    ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun y _ ↦ ?_))
  have hdiff_bdd : |u x - u y| ≤ 2 * M :=
    (abs_sub (u x) (u y)).trans (by linarith [hu_bdd x, hu_bdd y])
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right hdiff_bdd (Real.rpow_nonneg (norm_nonneg _) _)

/-- Antipodal symmetrization of the exterior cutoff integral outside `B_ε(x)`:
`∫_{y ∉ B_ε(x)} (u x - u y) / ‖x - y‖^{dim E + 2s} =
  -(1 / 2) * ∫_{h ∉ B_ε(0)} (u (x + h) + u (x - h) - 2 * u x) / ‖h‖^{dim E + 2s}`. -/
theorem integral_sub_div_norm_compl_ball_eq [Nontrivial E] {s M : ℝ} (hs₀ : 0 < s)
    {u : E → ℝ} (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M)
    (x : E) {ε : ℝ} (hε : 0 < ε) :
    (∫ y in (Metric.ball x ε)ᶜ,
      (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      -(1 / 2 : ℝ) * ∫ h in (Metric.ball (0 : E) ε)ᶜ,
        (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hint_y := integrableOn_sub_div_norm_compl_ball hs₀ hu_meas hu_bdd x hε
  have hpre_add : (fun h : E ↦ x + h) ⁻¹' (Metric.ball x ε)ᶜ = (Metric.ball (0 : E) ε)ᶜ := by
    ext h
    simp [Metric.mem_ball, dist_eq_norm]
  have hint_pos : IntegrableOn (fun h : E ↦ (u x - u (x + h)) / ‖h‖ ^ α)
      (Metric.ball (0 : E) ε)ᶜ volume := by
    have hmp := (measurePreserving_add_left (volume : Measure E) x).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft x : E ≃ᵐ E).measurableEmbedding
      (s := (Metric.ball x ε)ᶜ) (f := fun y : E ↦ (u x - u y) / ‖x - y‖ ^ α)
    rw [hpre_add] at hmp
    exact (hmp.mpr hint_y).congr_fun
      (fun h _ ↦ by simp [Function.comp_apply, norm_neg]) isOpen_ball.isClosed_compl.measurableSet
  have heq_pos :
      (∫ y in (Metric.ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α) =
        ∫ h in (Metric.ball (0 : E) ε)ᶜ, (u x - u (x + h)) / ‖h‖ ^ α := by
    have hmp := (measurePreserving_add_left (volume : Measure E) x).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft x : E ≃ᵐ E).measurableEmbedding
      (fun y : E ↦ (u x - u y) / ‖x - y‖ ^ α) (Metric.ball x ε)ᶜ
    rw [hpre_add] at hmp
    rw [← hmp]
    exact setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun h _ ↦ by
      simp [norm_neg]
  have hpre_neg : Neg.neg ⁻¹' (Metric.ball (0 : E) ε)ᶜ = (Metric.ball (0 : E) ε)ᶜ := by
    ext h
    simp [Metric.mem_ball, dist_eq_norm]
  have hint_neg : IntegrableOn (fun h : E ↦ (u x - u (x - h)) / ‖h‖ ^ α)
      (Metric.ball (0 : E) ε)ᶜ volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure E)).integrableOn_comp_preimage
      (Homeomorph.neg E).measurableEmbedding
      (s := (Metric.ball (0 : E) ε)ᶜ) (f := fun h : E ↦ (u x - u (x + h)) / ‖h‖ ^ α)
    rw [hpre_neg] at hmp
    exact (hmp.mpr hint_pos).congr_fun
      (fun h _ ↦ by simp [Function.comp_apply, sub_eq_add_neg, norm_neg])
      isOpen_ball.isClosed_compl.measurableSet
  have heq_neg :
      (∫ h in (Metric.ball (0 : E) ε)ᶜ, (u x - u (x + h)) / ‖h‖ ^ α) =
        ∫ h in (Metric.ball (0 : E) ε)ᶜ, (u x - u (x - h)) / ‖h‖ ^ α := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure E)).setIntegral_preimage_emb
      (Homeomorph.neg E).measurableEmbedding
      (fun h : E ↦ (u x - u (x + h)) / ‖h‖ ^ α) (Metric.ball (0 : E) ε)ᶜ
    rw [hpre_neg] at hmp
    rw [← hmp]
    exact setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun h _ ↦ by
      simp [sub_eq_add_neg, norm_neg]
  have hsum :
      2 * (∫ y in (Metric.ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α) =
        -(∫ h in (Metric.ball (0 : E) ε)ᶜ,
          (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α) := by
    calc 2 * (∫ y in (Metric.ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α)
        = (∫ h in (Metric.ball (0 : E) ε)ᶜ, (u x - u (x + h)) / ‖h‖ ^ α) +
            ∫ h in (Metric.ball (0 : E) ε)ᶜ, (u x - u (x - h)) / ‖h‖ ^ α := by
            rw [heq_pos, ← heq_neg]; ring
      _ = ∫ h in (Metric.ball (0 : E) ε)ᶜ,
            ((u x - u (x + h)) / ‖h‖ ^ α + (u x - u (x - h)) / ‖h‖ ^ α) :=
            (integral_add hint_pos hint_neg).symm
      _ = ∫ h in (Metric.ball (0 : E) ε)ᶜ,
            -((u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α) :=
            setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun h _ ↦ by ring
      _ = -(∫ h in (Metric.ball (0 : E) ε)ᶜ,
            (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α) := integral_neg _
  linarith

/-- Global integrability of the symmetric second-difference kernel
`h ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ (dim E + 2s)` for `0 < s < 1` and any bounded
a.e. strongly measurable `u` obeying a local quadratic bound at `x`. -/
theorem integrable_second_diff_div_norm_rpow [Nontrivial E] {s M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {u : E → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∀ y, |u y| ≤ M) {x : E}
    (hu_quad : ∃ C δ, 0 < δ ∧ ∀ h : E, ‖h‖ ≤ δ →
      |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2) :
    Integrable (fun h : E ↦
      (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  obtain ⟨C, δ, hδ, hquad⟩ := hu_quad
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by positivity
  let g : E → ℝ := fun h ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α
  have hm_num : AEStronglyMeasurable (fun h : E ↦ u (x + h) + u (x - h) - 2 * u x) volume :=
    ((hu_meas.comp_measurePreserving (measurePreserving_add_left volume x)).add
      (hu_meas.comp_measurePreserving (volume.measurePreserving_sub_left x))).sub
      aestronglyMeasurable_const
  have hm_den : Measurable (fun h : E ↦ (‖h‖ ^ α)⁻¹) := (measurable_norm.pow_const α).inv
  have hm_g : AEStronglyMeasurable g volume :=
    (hm_num.mul hm_den.aestronglyMeasurable).congr (.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  have hnear_dom : IntegrableOn (fun h : E ↦ ‖h‖ ^ (2 - α)) (Metric.ball (0 : E) δ) volume :=
    TauCeti.integrableOn_norm_rpow_ball (mu := volume) (by dsimp only [α]; linarith)
  have hnear : IntegrableOn g (Metric.ball (0 : E) δ) volume := by
    refine (hnear_dom.const_mul |C|).mono' hm_g.restrict
      ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun h hh ↦ ?_))
    have hle : ‖h‖ ≤ δ := by
      rw [Metric.mem_ball, dist_zero_right] at hh
      exact hh.le
    by_cases h0 : h = 0
    · subst h0
      simp only [g, norm_zero, Real.zero_rpow hα_pos.ne', div_zero]
      exact mul_nonneg (abs_nonneg C) (Real.rpow_nonneg le_rfl _)
    · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hnp.le _)]
      calc |u (x + h) + u (x - h) - 2 * u x| / ‖h‖ ^ α
          ≤ (C * ‖h‖ ^ 2) / ‖h‖ ^ α :=
            div_le_div_of_nonneg_right (hquad h hle) (Real.rpow_nonneg hnp.le _)
        _ ≤ (|C| * ‖h‖ ^ (2 : ℝ)) / ‖h‖ ^ α := by
            rw [Real.rpow_two]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
              (Real.rpow_nonneg hnp.le _)
        _ = |C| * ‖h‖ ^ (2 - α) := by
            rw [mul_div_assoc, ← Real.rpow_sub hnp]
  have hfar_dom : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (Metric.ball (0 : E) δ)ᶜ volume := by
    have hdom_cb :
        IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (Metric.closedBall (0 : E) (δ / 2))ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (s := -α) (R := δ / 2) (by positivity)).mpr (by dsimp only [α]; linarith)
    refine hdom_cb.mono_set fun h hh ↦ ?_
    simp only [Set.mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
      not_lt, not_le] at hh ⊢
    linarith
  have hfar : IntegrableOn g (Metric.ball (0 : E) δ)ᶜ volume := by
    refine (hfar_dom.const_mul (4 * M)).mono' hm_g.restrict
      ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun h _ ↦ ?_))
    have hbdd_num : |u (x + h) + u (x - h) - 2 * u x| ≤ 4 * M := by
      have h1 := abs_sub (u (x + h) + u (x - h)) (2 * u x)
      have h2 := abs_add_le (u (x + h)) (u (x - h))
      have h3 : |2 * u x| = 2 * |u x| := by rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      linarith [hu_bdd (x + h), hu_bdd (x - h), hu_bdd x]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _),
      div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg h)]
    exact mul_le_mul_of_nonneg_right hbdd_num (Real.rpow_nonneg (norm_nonneg h) _)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : E) δ)]
  exact hnear.union hfar

/-- Convergence of the truncated principal-value fractional Laplacian to
`TauCeti.RealFracSobolev.fracLaplacianPointwise s u x` as `ε → 0⁺`. -/
theorem tendsto_fracLaplacianPV_eq_fracLaplacianPointwise [Nontrivial E] {s M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {u : E → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∀ y, |u y| ≤ M) {x : E}
    (hu_quad : ∃ C δ, 0 < δ ∧ ∀ h : E, ‖h‖ ≤ δ →
      |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2) :
    Tendsto (fun ε : ℝ ↦ MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
      ∫ y in (Metric.ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (𝓝[>] 0) (𝓝 (TauCeti.RealFracSobolev.fracLaplacianPointwise s u x)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set c : ℝ := MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s)
  let F : E → ℝ := fun h ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α
  have hF_int : Integrable F volume :=
    integrable_second_diff_div_norm_rpow hs₀ hs₁ hu_meas hu_bdd hu_quad
  have htend_symm :
      Tendsto (fun ε : ℝ ↦ ∫ h in (Metric.ball (0 : E) ε)ᶜ, F h) (𝓝[>] 0) (𝓝 (∫ h : E, F h)) := by
    have heq_ind : (fun ε : ℝ ↦ ∫ h in (Metric.ball (0 : E) ε)ᶜ, F h) =
        fun ε : ℝ ↦ ∫ h : E, ((Metric.ball (0 : E) ε)ᶜ).indicator F h := by
      ext ε
      exact (integral_indicator isOpen_ball.isClosed_compl.measurableSet).symm
    rw [heq_ind]
    refine tendsto_integral_filter_of_dominated_convergence (fun h ↦ ‖F h‖)
      (Eventually.of_forall fun ε ↦
        hF_int.aestronglyMeasurable.indicator isOpen_ball.isClosed_compl.measurableSet)
      (Eventually.of_forall fun ε ↦ .of_forall fun h ↦ norm_indicator_le_norm_self F h)
      hF_int.norm ?_
    have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hzero_ae] with h hh
    have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hnp)]
      with ε _ (hε_lt : ε < ‖h‖)
    have hnot : h ∉ Metric.ball (0 : E) ε := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      exact hε_lt.le
    exact (Set.indicator_of_mem hnot F).symm
  have htend_scaled :
      Tendsto (fun ε : ℝ ↦ -(c / 2) * ∫ h in (Metric.ball (0 : E) ε)ᶜ, F h)
        (𝓝[>] 0) (𝓝 (-(c / 2) * ∫ h : E, F h)) :=
    htend_symm.const_mul (-(c / 2))
  rw [← TauCeti.RealFracSobolev.fracLaplacianPointwise_def s u x] at htend_scaled
  refine htend_scaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_sub_div_norm_compl_ball_eq hs₀ hu_meas hu_bdd x hε]
  ring

/-- Exact equality between the principal-value fractional Laplacian `fracLaplacianPV s u x` and
`TauCeti.RealFracSobolev.fracLaplacianPointwise s u x` for `0 < s < 1` and bounded measurable `u`
obeying a local quadratic second-difference bound at `x`. -/
theorem fracLaplacianPV_eq_fracLaplacianPointwise [Nontrivial E] {s M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {u : E → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∀ y, |u y| ≤ M) {x : E}
    (hu_quad : ∃ C δ, 0 < δ ∧ ∀ h : E, ‖h‖ ≤ δ →
      |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2) :
    fracLaplacianPV s u x = TauCeti.RealFracSobolev.fracLaplacianPointwise s u x := by
  set c : ℝ := MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s)
  have hc_pos : 0 < c :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  have htend := tendsto_fracLaplacianPV_eq_fracLaplacianPointwise hs₀ hs₁ hu_meas hu_bdd hu_quad
  have hraw :
      Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball x ε)ᶜ,
        (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
        (𝓝[>] 0) (𝓝 (c⁻¹ * TauCeti.RealFracSobolev.fracLaplacianPointwise s u x)) := by
    have hmul := htend.const_mul c⁻¹
    refine hmul.congr fun ε ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  rw [fracLaplacianPV_def, fracLaplacianRawPV_def, hraw.limUnder_eq,
    ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Exact equality between `fracLaplacianPV s u x` and
`TauCeti.RealFracSobolev.fracLaplacianPointwise s u x` when `u` is bounded, a.e. strongly
measurable, and `C²` at `x` (`0 < s < 1`). -/
theorem fracLaplacianPV_eq_fracLaplacianPointwise_of_contDiff [Nontrivial E] {s M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {u : E → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∀ y, |u y| ≤ M) {x : E} (hu_diff : ContDiffAt ℝ 2 u x) :
    fracLaplacianPV s u x = TauCeti.RealFracSobolev.fracLaplacianPointwise s u x :=
  fracLaplacianPV_eq_fracLaplacianPointwise hs₀ hs₁ hu_meas hu_bdd
    (exists_second_diff_bound_of_contDiffAt hu_diff)

end PrincipalValue



/-- Exact compatibility between `FractionalEvolution.fracLaplacian1D` and
`TauCeti.RealFracSobolev.fracLaplacianPointwise (E := ℝ)` for every `0 < s < 1`, `u : ℝ → ℝ`,
and `x : ℝ`. -/
theorem fracLaplacian1D_eq_fracLaplacianPointwise {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : ℝ → ℝ) (x : ℝ) :
    FractionalEvolution.fracLaplacian1D s u x =
      TauCeti.RealFracSobolev.fracLaplacianPointwise (E := ℝ) s u x := by
  rw [FractionalEvolution.fracLaplacian1D_def,
    TauCeti.RealFracSobolev.fracLaplacianPointwise_def,
    fracLaplacianConst1D_eq_fractionalKernelConst hs₀ hs₁]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin, Nat.cast_one]
  have hint :
      (∫ h : ℝ, (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * s)) =
        -(∫ h : ℝ, (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ ((1 : ℝ) + 2 * s)) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs]
    ring
  rw [hint]
  ring

/-- Exact compatibility between `fracLaplacianPV (E := ℝ)` and
`FractionalEvolution.fracLaplacian1D` for `0 < s < 1` and bounded measurable `u : ℝ → ℝ` obeying
a local quadratic second-difference bound at `x`. -/
theorem fracLaplacianPV_eq_fracLaplacian1D {s M : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∀ y, |u y| ≤ M) {x : ℝ}
    (hu_quad : ∃ C δ, 0 < δ ∧ ∀ h, |h| ≤ δ → |2 * u x - u (x + h) - u (x - h)| ≤ C * h ^ 2) :
    fracLaplacianPV s u x = FractionalEvolution.fracLaplacian1D s u x := by
  obtain ⟨C, δ, hδ, hquad⟩ := hu_quad
  have hu_quad' : ∃ C δ, 0 < δ ∧ ∀ h : ℝ, ‖h‖ ≤ δ →
      |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2 := by
    refine ⟨C, δ, hδ, fun h hh ↦ ?_⟩
    rw [Real.norm_eq_abs] at hh ⊢
    rw [show u (x + h) + u (x - h) - 2 * u x = -(2 * u x - u (x + h) - u (x - h)) by ring,
      abs_neg, sq_abs]
    exact hquad h hh
  rw [fracLaplacianPV_eq_fracLaplacianPointwise hs₀ hs₁ hu_meas hu_bdd hu_quad',
    fracLaplacian1D_eq_fracLaplacianPointwise hs₀ hs₁ u x]

/-- Exact evaluation of `FractionalEvolution.fracLaplacian1D (1 / 2)` on the Lorentzian profile
`y ↦ (1 + y ^ 2)⁻¹` at `x = 0`: `fracLaplacian1D (1 / 2) (fun y ↦ (1 + y ^ 2)⁻¹) 0 = 1`. -/
theorem fracLaplacian1D_inv_one_add_sq_zero :
    FractionalEvolution.fracLaplacian1D (1 / 2) (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 0 = 1 := by
  have hint_pos : IntegrableOn (secondDiffKernel1D (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 0) (Ioi 0) :=
    integrableOn_secondDiffKernel1D_inv_one_add_sq 0
  have hint : Integrable (secondDiffKernel1D (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 0) :=
    (integrable_secondDiffKernel1D_iff_integrableOn_Ioi _ 0).mpr hint_pos
  have hbridge := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hint
  rw [halfLaplacian1D_inv_one_add_sq 0] at hbridge
  norm_num at hbridge
  exact hbridge



section SecondDiffErratum

/-- The unnormalized and wrongly-signed 1D second-difference fractional Laplacian formula:
`fracLaplacianPaperConst 1 s * ∫ y, (u (x + y) + u (x - y) - 2 * u x) / |y| ^ (1 + 2 * s)`. -/
def fracLaplacianPaperSecondDiff (s : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  fracLaplacianPaperConst 1 s *
    ∫ y : ℝ, (u (x + y) + u (x - y) - 2 * u x) / |y| ^ (1 + 2 * s)

/-- Definitional formula for `fracLaplacianPaperSecondDiff`. -/
theorem fracLaplacianPaperSecondDiff_def (s : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fracLaplacianPaperSecondDiff s u x =
      fracLaplacianPaperConst 1 s *
        ∫ y : ℝ, (u (x + y) + u (x - y) - 2 * u x) / |y| ^ (1 + 2 * s) :=
  rfl

/-- `fracLaplacianPaperSecondDiff` vanishes on every constant function. -/
@[simp]
theorem fracLaplacianPaperSecondDiff_const (s c x : ℝ) :
    fracLaplacianPaperSecondDiff s (fun _ ↦ c) x = 0 := by
  have hzero : (fun y : ℝ ↦ (c + c - 2 * c) / |y| ^ (1 + 2 * s)) = 0 := by
    ext y
    simp only [Pi.zero_apply]
    ring
  simp [fracLaplacianPaperSecondDiff_def, hzero]

/-- `fracLaplacianPaperSecondDiff` vanishes on the zero function. -/
@[simp]
theorem fracLaplacianPaperSecondDiff_zero (s x : ℝ) :
    fracLaplacianPaperSecondDiff s 0 x = 0 :=
  fracLaplacianPaperSecondDiff_const s 0 x

/-- Adding a constant leaves `fracLaplacianPaperSecondDiff` invariant. -/
@[simp]
theorem fracLaplacianPaperSecondDiff_add_const (s : ℝ) (u : ℝ → ℝ) (c x : ℝ) :
    fracLaplacianPaperSecondDiff s (fun y ↦ u y + c) x = fracLaplacianPaperSecondDiff s u x := by
  rw [fracLaplacianPaperSecondDiff_def, fracLaplacianPaperSecondDiff_def]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Exact sign-and-scale relationship between `fracLaplacianPaperSecondDiff` and
`FractionalEvolution.fracLaplacian1D` for `0 < s < 1`:
`fracLaplacianPaperSecondDiff s u x = -(2 / s) * FractionalEvolution.fracLaplacian1D s u x`. -/
theorem fracLaplacianPaperSecondDiff_eq_neg_two_div_mul_fracLaplacian1D {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : ℝ → ℝ) (x : ℝ) :
    fracLaplacianPaperSecondDiff s u x = -(2 / s) * FractionalEvolution.fracLaplacian1D s u x := by
  rw [fracLaplacianPaperSecondDiff_def, FractionalEvolution.fracLaplacian1D_def,
    fracLaplacianConst1D_eq_fractionalKernelConst hs₀ hs₁,
    fractionalKernelConst_two_mul_eq_s_mul_paperConst 1 hs₀ hs₁]
  have hint :
      (∫ y : ℝ, (u (x + y) + u (x - y) - 2 * u x) / |y| ^ (1 + 2 * s)) =
        -(∫ y : ℝ, (2 * u x - u (x + y) - u (x - y)) / |y| ^ (1 + 2 * s)) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    ring
  rw [hint]
  field_simp [hs₀.ne']

/-- Exact evaluation of `fracLaplacianPaperSecondDiff (1 / 2)` on `y ↦ (1 + y ^ 2)⁻¹` at `x = 0`,
yielding `-4` in contrast with the true half-Laplacian value `1`. -/
theorem fracLaplacianPaperSecondDiff_inv_one_add_sq_zero :
    fracLaplacianPaperSecondDiff (1 / 2) (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 0 = -4 := by
  rw [fracLaplacianPaperSecondDiff_eq_neg_two_div_mul_fracLaplacian1D
      (by norm_num) (by norm_num),
    fracLaplacian1D_inv_one_add_sq_zero]
  norm_num

/-- Opposite-sign refutation on the Lorentzian `u(y) = (1 + y ^ 2)⁻¹` at `x = 0, s = 1 / 2`:
`0 < FractionalEvolution.fracLaplacian1D (1 / 2) u 0` whereas
`fracLaplacianPaperSecondDiff (1 / 2) u 0 < 0`. -/
theorem pos_fracLaplacian1D_and_neg_fracLaplacianPaperSecondDiff_inv_one_add_sq :
    0 < FractionalEvolution.fracLaplacian1D (1 / 2) (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 0 ∧
      fracLaplacianPaperSecondDiff (1 / 2) (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 0 < 0 := by
  rw [fracLaplacian1D_inv_one_add_sq_zero,
    fracLaplacianPaperSecondDiff_inv_one_add_sq_zero]
  norm_num

/-- Consistency check on the Lorentzian `u(y) = (1 + y ^ 2)⁻¹`: `fracLaplacianPV (1 / 2) u 0`
equals `1`, agreeing with `FractionalEvolution.fracLaplacian1D`. -/
theorem fracLaplacianPV_inv_one_add_sq_zero :
    fracLaplacianPV (1 / 2) (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 0 = 1 := by
  have hu_cont : ContDiff ℝ 2 (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) :=
    ContDiff.inv (by fun_prop) fun y ↦ by positivity
  have hu_meas : AEStronglyMeasurable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) volume :=
    hu_cont.continuous.aestronglyMeasurable
  have hu_bdd : ∀ y : ℝ, |(1 + y ^ 2)⁻¹| ≤ (1 : ℝ) := fun y ↦ by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
  rw [fracLaplacianPV_eq_fracLaplacianPointwise_of_contDiff (by norm_num) (by norm_num)
      hu_meas hu_bdd hu_cont.contDiffAt,
    ← fracLaplacian1D_eq_fracLaplacianPointwise (by norm_num) (by norm_num),
    fracLaplacian1D_inv_one_add_sq_zero]

end SecondDiffErratum

end Papers.arxiv_2205_04084
