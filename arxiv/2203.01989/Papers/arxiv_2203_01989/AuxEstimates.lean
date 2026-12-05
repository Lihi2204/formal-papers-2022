module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Auxiliary Estimates for Double Delayed Arithmetic Means

Unconditional $L^p(\mathbb{T}^2)$ shift-difference bounds extending `MemGeneralizedHolder` from
nonzero shift pairs `(t₁ ≠ 0, t₂ ≠ 0)` to all `(t₁, t₂) ∈ ℝ²`, modulus-ratio monotonicity helpers,
explicit-constant bounds for the second-order symmetric difference $\varphi_{x, y}(t_1, t_2)$ and
its shifted difference $H_{x, z_1, y, z_2}(t_1, t_2)$ (Lemma 2), and trigonometric and kernel
estimates for the second-type and even-type double delayed kernels.

## Main declarations

* `memLp_shift2D`, `memLp_shiftDiff2D`, `memLp_phiDiff`, `memLp_HShiftDiff`: $L^p(\mathbb{T}^2)$
  membership preservation under torus translations and difference operators.
* `lpNorm2D_shiftDiff2D_le_of_mem_all`: $L^p(\mathbb{T}^2)$ shift-difference bound for all
  `(t₁, t₂) : ℝ × ℝ` including `t₁ = 0` or `t₂ = 0`.
* `modulus_ratio_le_of_le`, `modulus_ratio_two_mul_le`, `modulus_ratio_pi_add_le`,
  `modulus_key_pair_bound`, `modulus_key_step_bound`: monotonicity and paired minimum bounds for
  modulus ratios `ω t / v t`.
* `le2_i`, `le2_ii_t`, `le2_ii_z`, `le2_iii`, `le2_iv_sub_fst`, `le2_iv_sub_snd`,
  `le2_iv_sub_fst_add`, `le2_iv_sub_snd_add`, `le2_iv_mixed`: explicit-constant versions of
  Lemma 2.
* `sin_ge_two_div_pi_mul`, `abs_inv_four_sin_sq_sub_inv_sq_le`, `sin_half_step_shift_even`,
  `abs_evenDelayedKernel_le`, `abs_evenKernelNum_le_small`: trigonometric and delayed-kernel
  estimates used in the main approximation bounds.

## Source correspondence

Corresponds to Section 3 (, lines 384–617) and the trigonometric and kernel estimates
in Section 4 (lines 701–750, 839–864, and 1370–1398) of `arXiv:2203.01989`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. $L^p$ Stability and Full-Plane Shift Bounds -/

/-- Translation `shift2D t₁ t₂ f` preserves `MemLp _ p haarT2`. -/
theorem memLp_shift2D (t₁ t₂ : ℝ) {f : T2 → ℝ} {p : ℝ≥0∞} (hf : MemLp f p haarT2) :
    MemLp (shift2D t₁ t₂ f) p haarT2 := by
  rw [shift2D_def]
  exact hf.comp_measurePreserving (measurePreserving_add_right haarT2 (mkT2 t₁ t₂))

/-- Translation difference `shiftDiff2D t₁ t₂ f` preserves `MemLp _ p haarT2`. -/
theorem memLp_shiftDiff2D (t₁ t₂ : ℝ) {f : T2 → ℝ} {p : ℝ≥0∞} (hf : MemLp f p haarT2) :
    MemLp (shiftDiff2D t₁ t₂ f) p haarT2 := by
  have heq : shiftDiff2D t₁ t₂ f = shift2D t₁ t₂ f - f := by
    ext z
    simp [shiftDiff2D_apply, shift2D_apply]
  rw [heq]
  exact (memLp_shift2D t₁ t₂ hf).sub hf

/-- Symmetric second-order centered difference `z ↦ phiDiff f z t₁ t₂` lies in `L^p(T2)`. -/
theorem memLp_phiDiff {f : T2 → ℝ} {p : ℝ≥0∞} (hf : MemLp f p haarT2) (t₁ t₂ : ℝ) :
    MemLp (fun z ↦ phiDiff f z t₁ t₂) p haarT2 := by
  have heq : (fun z ↦ phiDiff f z t₁ t₂) =
      (1 / 4 : ℝ) • ((shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) +
        (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f)) := by
    ext z
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, phiDiff_def, hSymm_def,
      shiftDiff2D_apply]
    ring
  rw [heq]
  exact (((memLp_shiftDiff2D t₁ t₂ hf).add (memLp_shiftDiff2D (-t₁) t₂ hf)).add
    ((memLp_shiftDiff2D t₁ (-t₂) hf).add (memLp_shiftDiff2D (-t₁) (-t₂) hf))).const_smul _

/-- Shifted difference `z ↦ HShiftDiff f z z₁ z₂ t₁ t₂` lies in `L^p(T2)`. -/
theorem memLp_HShiftDiff {f : T2 → ℝ} {p : ℝ≥0∞} (hf : MemLp f p haarT2)
    (z₁ z₂ t₁ t₂ : ℝ) :
    MemLp (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂) p haarT2 := by
  have heq : (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂) =
      shift2D z₁ z₂ (fun z ↦ phiDiff f z t₁ t₂) - (fun z ↦ phiDiff f z t₁ t₂) := by
    ext z
    simp [HShiftDiff_def, shift2D_apply]
  rw [heq]
  exact (memLp_shift2D z₁ z₂ (memLp_phiDiff hf t₁ t₂)).sub (memLp_phiDiff hf t₁ t₂)

private lemma memLp_of_memGeneralizedHolder {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ : ModulusOfContinuity} (hf : MemGeneralizedHolder f p ω₁ ω₂) :
    MemLp f p haarT2 :=
  (memGeneralizedHolder_def f p ω₁ ω₂).mp hf |>.1

private lemma shiftDiff2D_eq_sub_shift2D_fst (t₁ δ : ℝ) (f : T2 → ℝ) :
    shiftDiff2D t₁ 0 f = shiftDiff2D t₁ (2 * δ) f - shift2D t₁ 0 (shiftDiff2D 0 (2 * δ) f) := by
  ext z
  simp only [shiftDiff2D_apply, shift2D_apply, Pi.sub_apply]
  have hmk : mkT2 t₁ 0 + mkT2 0 (2 * δ) = mkT2 t₁ (2 * δ) := by
    rw [← mkT2_add, add_zero, zero_add]
  rw [add_assoc, hmk]
  ring

private lemma shiftDiff2D_two_mul_snd_eq (δ : ℝ) (f : T2 → ℝ) :
    shiftDiff2D 0 (2 * δ) f = shift2D (-δ) δ (shiftDiff2D δ δ f) + shiftDiff2D (-δ) δ f := by
  ext z
  simp only [shiftDiff2D_apply, shift2D_apply, Pi.add_apply]
  have hmk : mkT2 (-δ) δ + mkT2 δ δ = mkT2 0 (2 * δ) := by
    rw [← mkT2_add, neg_add_cancel, ← two_mul]
  rw [add_assoc, hmk]
  ring

private lemma lpNorm2D_shiftDiff2D_zero_right_le {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ : ModulusOfContinuity} (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂)
    {t₁ : ℝ} (ht₁ : t₁ ≠ 0) :
    lpNorm2D (shiftDiff2D t₁ 0 f) p ≤ holderModulusSeminorm f p ω₁ ω₂ * ω₁ |t₁| := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  set A := holderModulusSeminorm f p ω₁ ω₂
  have hbound : ∀ δ : ℝ, 0 < δ →
      lpNorm2D (shiftDiff2D t₁ 0 f) p ≤ A * (ω₁ |t₁| + ω₂ (2 * δ)) + 2 * A * (ω₁ δ + ω₂ δ) := by
    intro δ hδ
    have h2δ : 2 * δ ≠ 0 := by linarith
    have habsδ : |δ| = δ := abs_of_pos hδ
    have habs2δ : |2 * δ| = 2 * δ := abs_of_pos (by linarith)
    have h_step2 : lpNorm2D (shiftDiff2D 0 (2 * δ) f) p ≤ 2 * A * (ω₁ δ + ω₂ δ) := by
      rw [shiftDiff2D_two_mul_snd_eq δ f]
      have h1 : lpNorm2D (shiftDiff2D δ δ f) p ≤ A * (ω₁ δ + ω₂ δ) := by
        simpa [habsδ] using lpNorm2D_shiftDiff2D_le_of_mem hf hδ.ne' hδ.ne'
      have h2 : lpNorm2D (shift2D (-δ) δ (shiftDiff2D δ δ f)) p ≤ A * (ω₁ δ + ω₂ δ) := by
        rw [lpNorm2D_shift2D _ _ (memLp_shiftDiff2D δ δ hfLp).aestronglyMeasurable]
        exact h1
      have h3 : lpNorm2D (shiftDiff2D (-δ) δ f) p ≤ A * (ω₁ δ + ω₂ δ) := by
        simpa [habsδ, abs_neg] using
          lpNorm2D_shiftDiff2D_le_of_mem hf (neg_ne_zero.mpr hδ.ne') hδ.ne'
      calc
        lpNorm2D (shift2D (-δ) δ (shiftDiff2D δ δ f) + shiftDiff2D (-δ) δ f) p ≤
            lpNorm2D (shift2D (-δ) δ (shiftDiff2D δ δ f)) p +
              lpNorm2D (shiftDiff2D (-δ) δ f) p :=
          lpNorm2D_add_le hp (memLp_shift2D (-δ) δ (memLp_shiftDiff2D δ δ hfLp))
            (memLp_shiftDiff2D (-δ) δ hfLp)
        _ ≤ A * (ω₁ δ + ω₂ δ) + A * (ω₁ δ + ω₂ δ) := add_le_add h2 h3
        _ = 2 * A * (ω₁ δ + ω₂ δ) := by ring
    rw [shiftDiff2D_eq_sub_shift2D_fst t₁ δ f]
    have h3 : lpNorm2D (shiftDiff2D t₁ (2 * δ) f) p ≤ A * (ω₁ |t₁| + ω₂ (2 * δ)) := by
      simpa [habs2δ] using lpNorm2D_shiftDiff2D_le_of_mem hf ht₁ h2δ
    have h4 : lpNorm2D (shift2D t₁ 0 (shiftDiff2D 0 (2 * δ) f)) p ≤ 2 * A * (ω₁ δ + ω₂ δ) := by
      rw [lpNorm2D_shift2D _ _ (memLp_shiftDiff2D 0 (2 * δ) hfLp).aestronglyMeasurable]
      exact h_step2
    calc
      lpNorm2D (shiftDiff2D t₁ (2 * δ) f - shift2D t₁ 0 (shiftDiff2D 0 (2 * δ) f)) p ≤
          lpNorm2D (shiftDiff2D t₁ (2 * δ) f) p +
            lpNorm2D (shift2D t₁ 0 (shiftDiff2D 0 (2 * δ) f)) p :=
        lpNorm2D_sub_le hp (memLp_shiftDiff2D t₁ (2 * δ) hfLp)
          (memLp_shift2D t₁ 0 (memLp_shiftDiff2D 0 (2 * δ) hfLp))
      _ ≤ A * (ω₁ |t₁| + ω₂ (2 * δ)) + 2 * A * (ω₁ δ + ω₂ δ) := add_le_add h3 h4
  have h_tendsto_ω₁ : Tendsto (fun δ : ℝ ↦ ω₁ δ) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (ω₁.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto
    rw [ω₁.map_zero'] at hcont
    exact hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h_tendsto_ω₂ : Tendsto (fun δ : ℝ ↦ ω₂ δ) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (ω₂.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto
    rw [ω₂.map_zero'] at hcont
    exact hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h_tendsto_ω₂_2 : Tendsto (fun δ : ℝ ↦ ω₂ (2 * δ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun δ : ℝ ↦ (2 : ℝ) * δ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hm : Tendsto (fun δ : ℝ ↦ (2 : ℝ) * δ) (𝓝 (0 : ℝ)) (𝓝 ((2 : ℝ) * 0)) :=
          tendsto_id.const_mul (2 : ℝ)
        rw [mul_zero] at hm
        exact hm.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact mul_pos two_pos hδ
    exact h_tendsto_ω₂.comp h2
  have h_rhs : Tendsto
      (fun δ : ℝ ↦ A * (ω₁ |t₁| + ω₂ (2 * δ)) + 2 * A * (ω₁ δ + ω₂ δ))
      (𝓝[>] 0) (𝓝 (A * ω₁ |t₁|)) := by
    have hlim : A * (ω₁ |t₁| + 0) + 2 * A * (0 + 0) = A * ω₁ |t₁| := by ring
    rw [← hlim]
    exact ((tendsto_const_nhds.add h_tendsto_ω₂_2).const_mul A).add
      ((h_tendsto_ω₁.add h_tendsto_ω₂).const_mul (2 * A))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h_rhs (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hbound δ hδ)

private lemma shiftDiff2D_eq_sub_shift2D_snd (δ t₂ : ℝ) (f : T2 → ℝ) :
    shiftDiff2D 0 t₂ f = shiftDiff2D (2 * δ) t₂ f - shift2D 0 t₂ (shiftDiff2D (2 * δ) 0 f) := by
  ext z
  simp only [shiftDiff2D_apply, shift2D_apply, Pi.sub_apply]
  have hmk : mkT2 0 t₂ + mkT2 (2 * δ) 0 = mkT2 (2 * δ) t₂ := by
    rw [← mkT2_add, zero_add, add_zero]
  rw [add_assoc, hmk]
  ring

private lemma shiftDiff2D_two_mul_fst_eq (δ : ℝ) (f : T2 → ℝ) :
    shiftDiff2D (2 * δ) 0 f = shift2D δ (-δ) (shiftDiff2D δ δ f) + shiftDiff2D δ (-δ) f := by
  ext z
  simp only [shiftDiff2D_apply, shift2D_apply, Pi.add_apply]
  have hmk : mkT2 δ (-δ) + mkT2 δ δ = mkT2 (2 * δ) 0 := by
    rw [← mkT2_add, ← two_mul, neg_add_cancel]
  rw [add_assoc, hmk]
  ring

private lemma lpNorm2D_shiftDiff2D_zero_left_le {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ : ModulusOfContinuity} (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂)
    {t₂ : ℝ} (ht₂ : t₂ ≠ 0) :
    lpNorm2D (shiftDiff2D 0 t₂ f) p ≤ holderModulusSeminorm f p ω₁ ω₂ * ω₂ |t₂| := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  set A := holderModulusSeminorm f p ω₁ ω₂
  have hbound : ∀ δ : ℝ, 0 < δ →
      lpNorm2D (shiftDiff2D 0 t₂ f) p ≤ A * (ω₁ (2 * δ) + ω₂ |t₂|) + 2 * A * (ω₁ δ + ω₂ δ) := by
    intro δ hδ
    have h2δ : 2 * δ ≠ 0 := by linarith
    have habsδ : |δ| = δ := abs_of_pos hδ
    have habs2δ : |2 * δ| = 2 * δ := abs_of_pos (by linarith)
    have h_step2 : lpNorm2D (shiftDiff2D (2 * δ) 0 f) p ≤ 2 * A * (ω₁ δ + ω₂ δ) := by
      rw [shiftDiff2D_two_mul_fst_eq δ f]
      have h1 : lpNorm2D (shiftDiff2D δ δ f) p ≤ A * (ω₁ δ + ω₂ δ) := by
        simpa [habsδ] using lpNorm2D_shiftDiff2D_le_of_mem hf hδ.ne' hδ.ne'
      have h2 : lpNorm2D (shift2D δ (-δ) (shiftDiff2D δ δ f)) p ≤ A * (ω₁ δ + ω₂ δ) := by
        rw [lpNorm2D_shift2D _ _ (memLp_shiftDiff2D δ δ hfLp).aestronglyMeasurable]
        exact h1
      have h3 : lpNorm2D (shiftDiff2D δ (-δ) f) p ≤ A * (ω₁ δ + ω₂ δ) := by
        simpa [habsδ, abs_neg] using
          lpNorm2D_shiftDiff2D_le_of_mem hf hδ.ne' (neg_ne_zero.mpr hδ.ne')
      calc
        lpNorm2D (shift2D δ (-δ) (shiftDiff2D δ δ f) + shiftDiff2D δ (-δ) f) p ≤
            lpNorm2D (shift2D δ (-δ) (shiftDiff2D δ δ f)) p +
              lpNorm2D (shiftDiff2D δ (-δ) f) p :=
          lpNorm2D_add_le hp (memLp_shift2D δ (-δ) (memLp_shiftDiff2D δ δ hfLp))
            (memLp_shiftDiff2D δ (-δ) hfLp)
        _ ≤ A * (ω₁ δ + ω₂ δ) + A * (ω₁ δ + ω₂ δ) := add_le_add h2 h3
        _ = 2 * A * (ω₁ δ + ω₂ δ) := by ring
    rw [shiftDiff2D_eq_sub_shift2D_snd δ t₂ f]
    have h3 : lpNorm2D (shiftDiff2D (2 * δ) t₂ f) p ≤ A * (ω₁ (2 * δ) + ω₂ |t₂|) := by
      simpa [habs2δ] using lpNorm2D_shiftDiff2D_le_of_mem hf h2δ ht₂
    have h4 : lpNorm2D (shift2D 0 t₂ (shiftDiff2D (2 * δ) 0 f)) p ≤ 2 * A * (ω₁ δ + ω₂ δ) := by
      rw [lpNorm2D_shift2D _ _ (memLp_shiftDiff2D (2 * δ) 0 hfLp).aestronglyMeasurable]
      exact h_step2
    calc
      lpNorm2D (shiftDiff2D (2 * δ) t₂ f - shift2D 0 t₂ (shiftDiff2D (2 * δ) 0 f)) p ≤
          lpNorm2D (shiftDiff2D (2 * δ) t₂ f) p +
            lpNorm2D (shift2D 0 t₂ (shiftDiff2D (2 * δ) 0 f)) p :=
        lpNorm2D_sub_le hp (memLp_shiftDiff2D (2 * δ) t₂ hfLp)
          (memLp_shift2D 0 t₂ (memLp_shiftDiff2D (2 * δ) 0 hfLp))
      _ ≤ A * (ω₁ (2 * δ) + ω₂ |t₂|) + 2 * A * (ω₁ δ + ω₂ δ) := add_le_add h3 h4
  have h_tendsto_ω₁ : Tendsto (fun δ : ℝ ↦ ω₁ δ) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (ω₁.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto
    rw [ω₁.map_zero'] at hcont
    exact hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h_tendsto_ω₂ : Tendsto (fun δ : ℝ ↦ ω₂ δ) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (ω₂.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto
    rw [ω₂.map_zero'] at hcont
    exact hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h_tendsto_ω₁_2 : Tendsto (fun δ : ℝ ↦ ω₁ (2 * δ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun δ : ℝ ↦ (2 : ℝ) * δ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hm : Tendsto (fun δ : ℝ ↦ (2 : ℝ) * δ) (𝓝 (0 : ℝ)) (𝓝 ((2 : ℝ) * 0)) :=
          tendsto_id.const_mul (2 : ℝ)
        rw [mul_zero] at hm
        exact hm.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact mul_pos two_pos hδ
    exact h_tendsto_ω₁.comp h2
  have h_rhs : Tendsto
      (fun δ : ℝ ↦ A * (ω₁ (2 * δ) + ω₂ |t₂|) + 2 * A * (ω₁ δ + ω₂ δ))
      (𝓝[>] 0) (𝓝 (A * ω₂ |t₂|)) := by
    have hlim : A * (0 + ω₂ |t₂|) + 2 * A * (0 + 0) = A * ω₂ |t₂| := by ring
    rw [← hlim]
    exact ((h_tendsto_ω₁_2.add tendsto_const_nhds).const_mul A).add
      ((h_tendsto_ω₁.add h_tendsto_ω₂).const_mul (2 * A))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h_rhs (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hbound δ hδ)

private lemma lpNorm2D_shiftDiff2D_le_of_mem_all_sharp {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ : ModulusOfContinuity} (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂)
    (t₁ t₂ : ℝ) :
    lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤
      holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |t₁| + ω₂ |t₂|) := by
  rcases eq_or_ne t₁ 0 with rfl | ht₁ <;> rcases eq_or_ne t₂ 0 with rfl | ht₂
  · have h0 : shiftDiff2D 0 0 f = 0 := by ext z; simp [shiftDiff2D_apply]
    simp [h0]
  · simpa using lpNorm2D_shiftDiff2D_zero_left_le hp hf ht₂
  · simpa using lpNorm2D_shiftDiff2D_zero_right_le hp hf ht₁
  · exact lpNorm2D_shiftDiff2D_le_of_mem hf ht₁ ht₂

/-- Unconditional shift-difference bound extending `lpNorm2D_shiftDiff2D_le_of_mem` to all
`(t₁, t₂) : ℝ × ℝ`, including axis shifts `t₁ = 0` or `t₂ = 0`. -/
theorem lpNorm2D_shiftDiff2D_le_of_mem_all {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ : ModulusOfContinuity} (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂)
    (t₁ t₂ : ℝ) :
    lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤
      holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |t₁| + ω₂ |t₂|) :=
  lpNorm2D_shiftDiff2D_le_of_mem_all_sharp hp hf t₁ t₂

/-! ### 2. Modulus Quotient Ratio Helpers -/

/-- Monotonicity of the modulus ratio `ω t / v t` on `(0, 2π]`. -/
theorem modulus_ratio_le_of_le {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    ω a / v a ≤ ω b / v b :=
  hmono ⟨ha, hab.trans hb⟩ ⟨ha.trans_le hab, hb⟩ hab

/-- Doubling bound `ω (2 * t) / v (2 * t) ≤ 2 * (ω t / v t)` for `0 < t`. -/
theorem modulus_ratio_two_mul_le (ω v : ModulusOfContinuity) {t : ℝ} (ht : 0 < t) :
    ω (2 * t) / v (2 * t) ≤ 2 * (ω t / v t) := by
  have hω : ω (2 * t) ≤ 2 * ω t := ω.two_mul_le ht.le
  have hv_pos : 0 < v t := v.pos_of_pos ht
  have hv_le : v t ≤ v (2 * t) := v.le_of_le ht.le (by linarith)
  calc
    ω (2 * t) / v (2 * t) ≤ (2 * ω t) / v (2 * t) :=
      div_le_div_of_nonneg_right hω (v.nonneg (by linarith))
    _ ≤ (2 * ω t) / v t :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two (ω.nonneg ht.le)) hv_pos hv_le
    _ = 2 * (ω t / v t) := by ring

/-- Boundary ratio bound `ω (π + t) / v (π + t) ≤ 2 * (ω π / v π)` for `0 < t ≤ π`. -/
theorem modulus_ratio_pi_add_le (ω v : ModulusOfContinuity) {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    ω (Real.pi + t) / v (Real.pi + t) ≤ 2 * (ω Real.pi / v Real.pi) := by
  have hω_le : ω (Real.pi + t) ≤ 2 * ω Real.pi := by
    calc
      ω (Real.pi + t) ≤ ω Real.pi + ω t := ω.add_le Real.pi_pos.le ht0.le
      _ ≤ ω Real.pi + ω Real.pi := by gcongr; exact ω.le_of_le ht0.le htpi
      _ = 2 * ω Real.pi := by ring
  have hv_pos : 0 < v Real.pi := v.pos_of_pos Real.pi_pos
  have hv_le : v Real.pi ≤ v (Real.pi + t) := v.le_of_le Real.pi_pos.le (by linarith)
  calc
    ω (Real.pi + t) / v (Real.pi + t) ≤ (2 * ω Real.pi) / v (Real.pi + t) :=
      div_le_div_of_nonneg_right hω_le (v.nonneg (by linarith))
    _ ≤ (2 * ω Real.pi) / v Real.pi :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two (ω.nonneg Real.pi_pos.le)) hv_pos hv_le
    _ = 2 * (ω Real.pi / v Real.pi) := by ring

/-- Four-case modulus-ratio comparison (`main.tex:491-550`) bounding
`min (ω t₁ + ω t₂) (ω a₁ + ω a₂)` by `(v a₁ + v a₂) * (ω t₁ / v t₁ + ω t₂ / v t₂)` for
`t₁, t₂ ∈ (0, 2π]` and `a₁, a₂ ∈ [0, 2π]`. -/
theorem modulus_key_pair_bound {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    {t₁ t₂ a₁ a₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁ : t₁ ≤ 2 * Real.pi)
    (ht₂0 : 0 < t₂) (ht₂ : t₂ ≤ 2 * Real.pi)
    (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ 2 * Real.pi)
    (ha₂0 : 0 ≤ a₂) (ha₂ : a₂ ≤ 2 * Real.pi) :
    min (ω t₁ + ω t₂) (ω a₁ + ω a₂) ≤ (v a₁ + v a₂) * (ω t₁ / v t₁ + ω t₂ / v t₂) := by
  have hr₁_nn : 0 ≤ ω t₁ / v t₁ := div_nonneg (ω.nonneg ht₁0.le) (v.nonneg ht₁0.le)
  have hr₂_nn : 0 ≤ ω t₂ / v t₂ := div_nonneg (ω.nonneg ht₂0.le) (v.nonneg ht₂0.le)
  have hva₁_nn : 0 ≤ v a₁ := v.nonneg ha₁0
  have hva₂_nn : 0 ≤ v a₂ := v.nonneg ha₂0
  have hwt₁_eq : ω t₁ = v t₁ * (ω t₁ / v t₁) :=
    (mul_div_cancel₀ _ (v.pos_of_pos ht₁0).ne').symm
  have hwt₂_eq : ω t₂ = v t₂ * (ω t₂ / v t₂) :=
    (mul_div_cancel₀ _ (v.pos_of_pos ht₂0).ne').symm
  have hwa₁_bound : a₁ ≤ t₁ → ω a₁ ≤ v a₁ * (ω t₁ / v t₁) := by
    intro ha₁_le
    rcases ha₁0.eq_or_lt with rfl | ha₁_pos
    · simp
    · calc
        ω a₁ = v a₁ * (ω a₁ / v a₁) := (mul_div_cancel₀ _ (v.pos_of_pos ha₁_pos).ne').symm
        _ ≤ v a₁ * (ω t₁ / v t₁) :=
          mul_le_mul_of_nonneg_left (modulus_ratio_le_of_le hmono ha₁_pos ha₁_le ht₁) hva₁_nn
  have hwa₂_bound : a₂ ≤ t₂ → ω a₂ ≤ v a₂ * (ω t₂ / v t₂) := by
    intro ha₂_le
    rcases ha₂0.eq_or_lt with rfl | ha₂_pos
    · simp
    · calc
        ω a₂ = v a₂ * (ω a₂ / v a₂) := (mul_div_cancel₀ _ (v.pos_of_pos ha₂_pos).ne').symm
        _ ≤ v a₂ * (ω t₂ / v t₂) :=
          mul_le_mul_of_nonneg_left (modulus_ratio_le_of_le hmono ha₂_pos ha₂_le ht₂) hva₂_nn
  rcases le_total a₁ t₁ with h1 | h1 <;> rcases le_total a₂ t₂ with h2 | h2
  · refine (min_le_right _ _).trans ?_
    have h1' : ω a₁ ≤ v a₁ * (ω t₁ / v t₁) := hwa₁_bound h1
    have h2' : ω a₂ ≤ v a₂ * (ω t₂ / v t₂) := hwa₂_bound h2
    calc
      ω a₁ + ω a₂ ≤ v a₁ * (ω t₁ / v t₁) + v a₂ * (ω t₂ / v t₂) := add_le_add h1' h2'
      _ ≤ (v a₁ + v a₂) * (ω t₁ / v t₁ + ω t₂ / v t₂) := by nlinarith
  · rcases le_total a₂ t₁ with h21 | h21
    · refine (min_le_right _ _).trans ?_
      have h1' : ω a₁ ≤ v a₁ * (ω t₁ / v t₁) := hwa₁_bound h1
      have h2' : ω a₂ ≤ v a₂ * (ω t₁ / v t₁) := by
        rcases ha₂0.eq_or_lt with rfl | ha₂_pos
        · simp
        · calc
            ω a₂ = v a₂ * (ω a₂ / v a₂) := (mul_div_cancel₀ _ (v.pos_of_pos ha₂_pos).ne').symm
            _ ≤ v a₂ * (ω t₁ / v t₁) :=
              mul_le_mul_of_nonneg_left (modulus_ratio_le_of_le hmono ha₂_pos h21 ht₁) hva₂_nn
      calc
        ω a₁ + ω a₂ ≤ v a₁ * (ω t₁ / v t₁) + v a₂ * (ω t₁ / v t₁) := add_le_add h1' h2'
        _ ≤ (v a₁ + v a₂) * (ω t₁ / v t₁ + ω t₂ / v t₂) := by nlinarith
    · refine (min_le_left _ _).trans ?_
      have hv1 : v t₁ ≤ v a₂ := v.le_of_le ht₁0.le h21
      have hv2 : v t₂ ≤ v a₂ := v.le_of_le ht₂0.le h2
      calc
        ω t₁ + ω t₂ = v t₁ * (ω t₁ / v t₁) + v t₂ * (ω t₂ / v t₂) := by
          conv_lhs => rw [hwt₁_eq, hwt₂_eq]
        _ ≤ v a₂ * (ω t₁ / v t₁) + v a₂ * (ω t₂ / v t₂) := by gcongr
        _ ≤ (v a₁ + v a₂) * (ω t₁ / v t₁ + ω t₂ / v t₂) := by nlinarith
  · rcases le_total a₁ t₂ with h12 | h12
    · refine (min_le_right _ _).trans ?_
      have h1' : ω a₁ ≤ v a₁ * (ω t₂ / v t₂) := by
        rcases ha₁0.eq_or_lt with rfl | ha₁_pos
        · simp
        · calc
            ω a₁ = v a₁ * (ω a₁ / v a₁) := (mul_div_cancel₀ _ (v.pos_of_pos ha₁_pos).ne').symm
            _ ≤ v a₁ * (ω t₂ / v t₂) :=
              mul_le_mul_of_nonneg_left (modulus_ratio_le_of_le hmono ha₁_pos h12 ht₂) hva₁_nn
      have h2' : ω a₂ ≤ v a₂ * (ω t₂ / v t₂) := hwa₂_bound h2
      calc
        ω a₁ + ω a₂ ≤ v a₁ * (ω t₂ / v t₂) + v a₂ * (ω t₂ / v t₂) := add_le_add h1' h2'
        _ ≤ (v a₁ + v a₂) * (ω t₁ / v t₁ + ω t₂ / v t₂) := by nlinarith
    · refine (min_le_left _ _).trans ?_
      have hv1 : v t₁ ≤ v a₁ := v.le_of_le ht₁0.le h1
      have hv2 : v t₂ ≤ v a₁ := v.le_of_le ht₂0.le h12
      calc
        ω t₁ + ω t₂ = v t₁ * (ω t₁ / v t₁) + v t₂ * (ω t₂ / v t₂) := by
          conv_lhs => rw [hwt₁_eq, hwt₂_eq]
        _ ≤ v a₁ * (ω t₁ / v t₁) + v a₁ * (ω t₂ / v t₂) := by gcongr
        _ ≤ (v a₁ + v a₂) * (ω t₁ / v t₁ + ω t₂ / v t₂) := by nlinarith
  · refine (min_le_left _ _).trans ?_
    have hv1 : v t₁ ≤ v a₁ := v.le_of_le ht₁0.le h1
    have hv2 : v t₂ ≤ v a₂ := v.le_of_le ht₂0.le h2
    calc
      ω t₁ + ω t₂ = v t₁ * (ω t₁ / v t₁) + v t₂ * (ω t₂ / v t₂) := by
        conv_lhs => rw [hwt₁_eq, hwt₂_eq]
      _ ≤ v a₁ * (ω t₁ / v t₁) + v a₂ * (ω t₂ / v t₂) := by gcongr
      _ ≤ (v a₁ + v a₂) * (ω t₁ / v t₁ + ω t₂ / v t₂) := by nlinarith

/-- Specialization of `modulus_key_pair_bound` to step sizes `(h₁, h₂) ∈ (0, π] × (0, π]`. -/
theorem modulus_key_step_bound {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    {h₁ h₂ a₁ a₂ : ℝ} (hh₁0 : 0 < h₁) (hh₁ : h₁ ≤ Real.pi)
    (hh₂0 : 0 < h₂) (hh₂ : h₂ ≤ Real.pi)
    (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ Real.pi)
    (ha₂0 : 0 ≤ a₂) (ha₂ : a₂ ≤ Real.pi) :
    min (ω h₁ + ω h₂) (ω a₁ + ω a₂) ≤ (v a₁ + v a₂) * (ω h₁ / v h₁ + ω h₂ / v h₂) :=
  modulus_key_pair_bound hmono hh₁0 (by linarith [Real.pi_pos]) hh₂0 (by linarith [Real.pi_pos])
    ha₁0 (by linarith [Real.pi_pos]) ha₂0 (by linarith [Real.pi_pos])

/-! ### 3. Auxiliary Bounds for `φ` and `H` (Lemma 2) -/

/-- Lemma 2 (i): `‖φ_{x, y}(t₁, t₂)‖_p ≤ 2 A(f; ω₁, ω₂) (ω₁ |t₁| + ω₂ |t₂|)`. -/
theorem le2_i {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂) (t₁ t₂ : ℝ) :
    lpNorm2D (fun z ↦ phiDiff f z t₁ t₂) p ≤
      2 * holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |t₁| + ω₂ |t₂|) := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  set A := holderModulusSeminorm f p ω₁ ω₂
  have hfun : (fun z ↦ phiDiff f z t₁ t₂) =
      (1 / 4 : ℝ) • ((shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) +
        (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f)) := by
    ext z
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, phiDiff_def, hSymm_def,
      shiftDiff2D_apply]
    ring
  have hsd (s₁ s₂ : ℝ) : lpNorm2D (shiftDiff2D s₁ s₂ f) p ≤ A * (ω₁ |s₁| + ω₂ |s₂|) :=
    lpNorm2D_shiftDiff2D_le_of_mem_all_sharp hp hf s₁ s₂
  have h1 : lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤ A * (ω₁ |t₁| + ω₂ |t₂|) := hsd t₁ t₂
  have h2 : lpNorm2D (shiftDiff2D (-t₁) t₂ f) p ≤ A * (ω₁ |t₁| + ω₂ |t₂|) := by
    simpa [abs_neg] using hsd (-t₁) t₂
  have h3 : lpNorm2D (shiftDiff2D t₁ (-t₂) f) p ≤ A * (ω₁ |t₁| + ω₂ |t₂|) := by
    simpa [abs_neg] using hsd t₁ (-t₂)
  have h4 : lpNorm2D (shiftDiff2D (-t₁) (-t₂) f) p ≤ A * (ω₁ |t₁| + ω₂ |t₂|) := by
    simpa [abs_neg] using hsd (-t₁) (-t₂)
  have h12 : lpNorm2D (shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) p ≤
      2 * A * (ω₁ |t₁| + ω₂ |t₂|) := by
    calc
      lpNorm2D (shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) p ≤
          lpNorm2D (shiftDiff2D t₁ t₂ f) p + lpNorm2D (shiftDiff2D (-t₁) t₂ f) p :=
        lpNorm2D_add_le hp (memLp_shiftDiff2D t₁ t₂ hfLp) (memLp_shiftDiff2D (-t₁) t₂ hfLp)
      _ ≤ A * (ω₁ |t₁| + ω₂ |t₂|) + A * (ω₁ |t₁| + ω₂ |t₂|) := add_le_add h1 h2
      _ = 2 * A * (ω₁ |t₁| + ω₂ |t₂|) := by ring
  have h34 : lpNorm2D (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f) p ≤
      2 * A * (ω₁ |t₁| + ω₂ |t₂|) := by
    calc
      lpNorm2D (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f) p ≤
          lpNorm2D (shiftDiff2D t₁ (-t₂) f) p + lpNorm2D (shiftDiff2D (-t₁) (-t₂) f) p :=
        lpNorm2D_add_le hp (memLp_shiftDiff2D t₁ (-t₂) hfLp) (memLp_shiftDiff2D (-t₁) (-t₂) hfLp)
      _ ≤ A * (ω₁ |t₁| + ω₂ |t₂|) + A * (ω₁ |t₁| + ω₂ |t₂|) := add_le_add h3 h4
      _ = 2 * A * (ω₁ |t₁| + ω₂ |t₂|) := by ring
  have hsum : lpNorm2D ((shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) +
      (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f)) p ≤
      4 * A * (ω₁ |t₁| + ω₂ |t₂|) := by
    calc
      lpNorm2D ((shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) +
          (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f)) p ≤
          lpNorm2D (shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) p +
            lpNorm2D (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f) p :=
        lpNorm2D_add_le hp
          ((memLp_shiftDiff2D t₁ t₂ hfLp).add (memLp_shiftDiff2D (-t₁) t₂ hfLp))
          ((memLp_shiftDiff2D t₁ (-t₂) hfLp).add (memLp_shiftDiff2D (-t₁) (-t₂) hfLp))
      _ ≤ 2 * A * (ω₁ |t₁| + ω₂ |t₂|) + 2 * A * (ω₁ |t₁| + ω₂ |t₂|) := add_le_add h12 h34
      _ = 4 * A * (ω₁ |t₁| + ω₂ |t₂|) := by ring
  rw [hfun]
  have hsmul : lpNorm2D ((1 / 4 : ℝ) • ((shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) +
      (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f))) p =
      (1 / 4 : ℝ) * lpNorm2D ((shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) +
        (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f)) p := by
    have h14 : |(1 / 4 : ℝ)| = (1 / 4 : ℝ) := abs_of_pos (by norm_num)
    have hcm := lpNorm2D_const_mul (1 / 4 : ℝ)
      ((shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) +
        (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f)) p
    have hsmul_eq : (1 / 4 : ℝ) •
        ((shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) +
          (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f)) =
        fun z ↦ (1 / 4 : ℝ) *
          (((shiftDiff2D t₁ t₂ f + shiftDiff2D (-t₁) t₂ f) +
            (shiftDiff2D t₁ (-t₂) f + shiftDiff2D (-t₁) (-t₂) f)) z) := rfl
    rw [hsmul_eq, hcm, h14]
  rw [hsmul]
  have hnonneg : 0 ≤ A * (ω₁ |t₁| + ω₂ |t₂|) :=
    mul_nonneg (holderModulusSeminorm_nonneg f p ω₁ ω₂)
      (add_nonneg (ω₁.nonneg (abs_nonneg t₁)) (ω₂.nonneg (abs_nonneg t₂)))
  linarith

/-- Lemma 2 (ii), first bound:
`‖H_{x, z₁, y, z₂}(t₁, t₂)‖_p ≤ 4 A(f; ω₁, ω₂) (ω₁ |t₁| + ω₂ |t₂|)`. -/
theorem le2_ii_t {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂) (z₁ z₂ t₁ t₂ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂) p ≤
      4 * holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |t₁| + ω₂ |t₂|) := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  have heq : (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂) =
      shift2D z₁ z₂ (fun z ↦ phiDiff f z t₁ t₂) - (fun z ↦ phiDiff f z t₁ t₂) := by
    ext z
    simp [HShiftDiff_def, shift2D_apply]
  have hphi := le2_i hp hf t₁ t₂
  rw [heq]
  calc
    lpNorm2D (shift2D z₁ z₂ (fun z ↦ phiDiff f z t₁ t₂) - (fun z ↦ phiDiff f z t₁ t₂)) p ≤
        lpNorm2D (shift2D z₁ z₂ (fun z ↦ phiDiff f z t₁ t₂)) p +
          lpNorm2D (fun z ↦ phiDiff f z t₁ t₂) p :=
      lpNorm2D_sub_le hp (memLp_shift2D z₁ z₂ (memLp_phiDiff hfLp t₁ t₂)) (memLp_phiDiff hfLp t₁ t₂)
    _ = lpNorm2D (fun z ↦ phiDiff f z t₁ t₂) p + lpNorm2D (fun z ↦ phiDiff f z t₁ t₂) p := by
      rw [lpNorm2D_shift2D z₁ z₂ (memLp_phiDiff hfLp t₁ t₂).aestronglyMeasurable]
    _ ≤ 2 * holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |t₁| + ω₂ |t₂|) +
          2 * holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |t₁| + ω₂ |t₂|) := add_le_add hphi hphi
    _ = 4 * holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |t₁| + ω₂ |t₂|) := by ring

/-- Lemma 2 (ii), second bound:
`‖H_{x, z₁, y, z₂}(t₁, t₂)‖_p ≤ 4 A(f; ω₁, ω₂) (ω₁ |z₁| + ω₂ |z₂|)`. -/
theorem le2_ii_z {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂) (z₁ z₂ t₁ t₂ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂) p ≤
      4 * holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |z₁| + ω₂ |z₂|) := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  set A := holderModulusSeminorm f p ω₁ ω₂
  have heq : (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂) =
      (1 / 4 : ℝ) • ((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
        (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
          shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f))) - shiftDiff2D z₁ z₂ f := by
    ext z
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, HShiftDiff_def,
      phiDiff_def, hSymm_def, shift2D_apply, shiftDiff2D_apply]
    have h1 : z + mkT2 z₁ z₂ + mkT2 t₁ t₂ = z + mkT2 t₁ t₂ + mkT2 z₁ z₂ := add_right_comm _ _ _
    have h2 : z + mkT2 z₁ z₂ + mkT2 (-t₁) t₂ = z + mkT2 (-t₁) t₂ + mkT2 z₁ z₂ :=
      add_right_comm _ _ _
    have h3 : z + mkT2 z₁ z₂ + mkT2 t₁ (-t₂) = z + mkT2 t₁ (-t₂) + mkT2 z₁ z₂ :=
      add_right_comm _ _ _
    have h4 : z + mkT2 z₁ z₂ + mkT2 (-t₁) (-t₂) = z + mkT2 (-t₁) (-t₂) + mkT2 z₁ z₂ :=
      add_right_comm _ _ _
    rw [h1, h2, h3, h4]
    ring
  have hbase : lpNorm2D (shiftDiff2D z₁ z₂ f) p ≤ A * (ω₁ |z₁| + ω₂ |z₂|) :=
    lpNorm2D_shiftDiff2D_le_of_mem_all_sharp hp hf z₁ z₂
  have hshift (s₁ s₂ : ℝ) :
      lpNorm2D (shift2D s₁ s₂ (shiftDiff2D z₁ z₂ f)) p ≤ A * (ω₁ |z₁| + ω₂ |z₂|) := by
    rw [lpNorm2D_shift2D s₁ s₂ (memLp_shiftDiff2D z₁ z₂ hfLp).aestronglyMeasurable]
    exact hbase
  have h12 : lpNorm2D (shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
      shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) p ≤ 2 * A * (ω₁ |z₁| + ω₂ |z₂|) := by
    calc
      lpNorm2D (shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) p ≤
          lpNorm2D (shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f)) p +
            lpNorm2D (shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) p :=
        lpNorm2D_add_le hp (memLp_shift2D t₁ t₂ (memLp_shiftDiff2D z₁ z₂ hfLp))
          (memLp_shift2D (-t₁) t₂ (memLp_shiftDiff2D z₁ z₂ hfLp))
      _ ≤ A * (ω₁ |z₁| + ω₂ |z₂|) + A * (ω₁ |z₁| + ω₂ |z₂|) :=
        add_le_add (hshift t₁ t₂) (hshift (-t₁) t₂)
      _ = 2 * A * (ω₁ |z₁| + ω₂ |z₂|) := by ring
  have h34 : lpNorm2D (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
      shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f)) p ≤ 2 * A * (ω₁ |z₁| + ω₂ |z₂|) := by
    calc
      lpNorm2D (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
          shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f)) p ≤
          lpNorm2D (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f)) p +
            lpNorm2D (shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f)) p :=
        lpNorm2D_add_le hp (memLp_shift2D t₁ (-t₂) (memLp_shiftDiff2D z₁ z₂ hfLp))
          (memLp_shift2D (-t₁) (-t₂) (memLp_shiftDiff2D z₁ z₂ hfLp))
      _ ≤ A * (ω₁ |z₁| + ω₂ |z₂|) + A * (ω₁ |z₁| + ω₂ |z₂|) :=
        add_le_add (hshift t₁ (-t₂)) (hshift (-t₁) (-t₂))
      _ = 2 * A * (ω₁ |z₁| + ω₂ |z₂|) := by ring
  have hsum : lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
      shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
      (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
      shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f))) p ≤
      4 * A * (ω₁ |z₁| + ω₂ |z₂|) := by
    calc
      lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
          (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
          shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f))) p ≤
          lpNorm2D (shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
            shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) p +
            lpNorm2D (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
            shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f)) p :=
        lpNorm2D_add_le hp
          ((memLp_shift2D t₁ t₂ (memLp_shiftDiff2D z₁ z₂ hfLp)).add
            (memLp_shift2D (-t₁) t₂ (memLp_shiftDiff2D z₁ z₂ hfLp)))
          ((memLp_shift2D t₁ (-t₂) (memLp_shiftDiff2D z₁ z₂ hfLp)).add
            (memLp_shift2D (-t₁) (-t₂) (memLp_shiftDiff2D z₁ z₂ hfLp)))
      _ ≤ 2 * A * (ω₁ |z₁| + ω₂ |z₂|) + 2 * A * (ω₁ |z₁| + ω₂ |z₂|) := add_le_add h12 h34
      _ = 4 * A * (ω₁ |z₁| + ω₂ |z₂|) := by ring
  have hsmul : lpNorm2D ((1 / 4 : ℝ) • ((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
      shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
      (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
      shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f)))) p ≤
      A * (ω₁ |z₁| + ω₂ |z₂|) := by
    have h14 : |(1 / 4 : ℝ)| = (1 / 4 : ℝ) := abs_of_pos (by norm_num)
    have hcm := lpNorm2D_const_mul (1 / 4 : ℝ)
      ((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) + shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
        (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) + shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f))) p
    change lpNorm2D ((1 / 4 : ℝ) • _) p ≤ _
    rw [show (1 / 4 : ℝ) •
        ((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) + shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
          (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) + shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f))) =
        fun z ↦ (1 / 4 : ℝ) *
          (((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) + shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
            (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
              shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f))) z) from rfl, hcm, h14]
    linarith
  have hmem_lhs : MemLp ((1 / 4 : ℝ) • ((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
      shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
      (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
      shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f)))) p haarT2 :=
    (((memLp_shift2D t₁ t₂ (memLp_shiftDiff2D z₁ z₂ hfLp)).add
      (memLp_shift2D (-t₁) t₂ (memLp_shiftDiff2D z₁ z₂ hfLp))).add
      ((memLp_shift2D t₁ (-t₂) (memLp_shiftDiff2D z₁ z₂ hfLp)).add
        (memLp_shift2D (-t₁) (-t₂) (memLp_shiftDiff2D z₁ z₂ hfLp)))).const_smul _
  rw [heq]
  calc
    lpNorm2D ((1 / 4 : ℝ) • ((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
        shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
        (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
        shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f))) - shiftDiff2D z₁ z₂ f) p ≤
        lpNorm2D ((1 / 4 : ℝ) • ((shift2D t₁ t₂ (shiftDiff2D z₁ z₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D z₁ z₂ f)) +
          (shift2D t₁ (-t₂) (shiftDiff2D z₁ z₂ f) +
          shift2D (-t₁) (-t₂) (shiftDiff2D z₁ z₂ f)))) p +
          lpNorm2D (shiftDiff2D z₁ z₂ f) p :=
      lpNorm2D_sub_le hp hmem_lhs (memLp_shiftDiff2D z₁ z₂ hfLp)
    _ ≤ A * (ω₁ |z₁| + ω₂ |z₂|) + A * (ω₁ |z₁| + ω₂ |z₂|) := add_le_add hsmul hbase
    _ ≤ 4 * A * (ω₁ |z₁| + ω₂ |z₂|) := by
      have hA : 0 ≤ A := holderModulusSeminorm_nonneg f p ω₁ ω₂
      have hω : 0 ≤ ω₁ |z₁| + ω₂ |z₂| :=
        add_nonneg (ω₁.nonneg (abs_nonneg z₁)) (ω₂.nonneg (abs_nonneg z₂))
      nlinarith

private lemma exists_period_rep (z : ℝ) :
    ∃ u : ℝ, (u : AddCircle (2 * Real.pi)) = (z : AddCircle (2 * Real.pi)) ∧
      |u| ≤ Real.pi ∧ |u| ≤ |z| := by
  let y := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (z : AddCircle (2 * Real.pi))
  have hy_coe : ((y : ℝ) : AddCircle (2 * Real.pi)) = (z : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIoc
  have hy_pi : |(y : ℝ)| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
  refine ⟨y, hy_coe, hy_pi, ?_⟩
  by_cases hz : |z| ≤ Real.pi
  · rw [abs_le] at hz
    rcases hz.1.eq_or_lt with hneg_pi | hgt
    · rw [← hneg_pi, abs_neg, abs_of_pos Real.pi_pos]
      exact hy_pi
    · have hz_mem : z ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := ⟨hgt, by linarith⟩
      have hy_eq : (y : ℝ) = z := by
        have : y = ⟨z, hz_mem⟩ := AddCircle.equivIoc_coe_eq hz_mem
        exact congrArg Subtype.val this
      rw [hy_eq]
  · push Not at hz
    exact hy_pi.trans hz.le

/-- Lemma 2 (iii): ratio bound for `HShiftDiff` for `0 < t₁, t₂ ≤ 2π` and all `z₁, z₂ : ℝ`. -/
theorem le2_iii {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁ : t₁ ≤ 2 * Real.pi)
    (ht₂0 : 0 < t₂) (ht₂ : t₂ ≤ 2 * Real.pi) (z₁ z₂ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂) p ≤
      4 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
        (ω t₁ / v t₁ + ω t₂ / v t₂) := by
  obtain ⟨u₁, hu₁_coe, hu₁_pi, hu₁_le⟩ := exists_period_rep z₁
  obtain ⟨u₂, hu₂_coe, hu₂_pi, hu₂_le⟩ := exists_period_rep z₂
  have hmk : mkT2 z₁ z₂ = mkT2 u₁ u₂ := by
    ext <;> simp [mkT2_def, hu₁_coe, hu₂_coe]
  have hH_eq : (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂) =
      (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂) := by
    ext z
    simp [HShiftDiff_def, hmk]
  rw [hH_eq]
  have ht_bound : lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂) p ≤
      4 * holderModulusSeminorm f p ω ω * (ω t₁ + ω t₂) := by
    simpa [abs_of_pos ht₁0, abs_of_pos ht₂0] using le2_ii_t hp hf u₁ u₂ t₁ t₂
  have hz_bound : lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂) p ≤
      4 * holderModulusSeminorm f p ω ω * (ω |u₁| + ω |u₂|) :=
    le2_ii_z hp hf u₁ u₂ t₁ t₂
  have hA : 0 ≤ holderModulusSeminorm f p ω ω := holderModulusSeminorm_nonneg f p ω ω
  have hmin : lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂) p ≤
      4 * holderModulusSeminorm f p ω ω * min (ω t₁ + ω t₂) (ω |u₁| + ω |u₂|) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min ht_bound hz_bound
  have hkey := modulus_key_pair_bound hmono ht₁0 ht₁ ht₂0 ht₂
    (abs_nonneg u₁) (by linarith [Real.pi_pos])
    (abs_nonneg u₂) (by linarith [Real.pi_pos])
  have hv_le : v |u₁| + v |u₂| ≤ v |z₁| + v |z₂| :=
    add_le_add (v.le_of_le (abs_nonneg u₁) hu₁_le) (v.le_of_le (abs_nonneg u₂) hu₂_le)
  have hr_nn : 0 ≤ ω t₁ / v t₁ + ω t₂ / v t₂ :=
    add_nonneg (div_nonneg (ω.nonneg ht₁0.le) (v.nonneg ht₁0.le))
      (div_nonneg (ω.nonneg ht₂0.le) (v.nonneg ht₂0.le))
  calc
    lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂) p ≤
        4 * holderModulusSeminorm f p ω ω * min (ω t₁ + ω t₂) (ω |u₁| + ω |u₂|) := hmin
    _ ≤ 4 * holderModulusSeminorm f p ω ω *
          ((v |u₁| + v |u₂|) * (ω t₁ / v t₁ + ω t₂ / v t₂)) := by
      gcongr
    _ ≤ 4 * holderModulusSeminorm f p ω ω *
          ((v |z₁| + v |z₂|) * (ω t₁ / v t₁ + ω t₂ / v t₂)) := by
      gcongr
    _ = 4 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
          (ω t₁ / v t₁ + ω t₂ / v t₂) := by ring

private lemma phiDiff_sub_fst_bound {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂) (t₁ t₂ h₁ : ℝ) :
    lpNorm2D (fun z ↦ phiDiff f z (t₁ + h₁) t₂ - phiDiff f z t₁ t₂) p ≤
      holderModulusSeminorm f p ω₁ ω₂ * ω₁ |h₁| := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  set A := holderModulusSeminorm f p ω₁ ω₂
  have heq : (fun z ↦ phiDiff f z (t₁ + h₁) t₂ - phiDiff f z t₁ t₂) =
      (1 / 4 : ℝ) • ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
          shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
        (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
          shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) := by
    ext z
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, phiDiff_def, hSymm_def,
      shift2D_apply, shiftDiff2D_apply]
    have hmk1 : mkT2 t₁ t₂ + mkT2 h₁ 0 = mkT2 (t₁ + h₁) t₂ := by
      rw [← mkT2_add, add_zero]
    have hmk2 : mkT2 t₁ (-t₂) + mkT2 h₁ 0 = mkT2 (t₁ + h₁) (-t₂) := by
      rw [← mkT2_add, add_zero]
    have hmk3 : mkT2 (-t₁ - h₁) t₂ + mkT2 h₁ 0 = mkT2 (-t₁) t₂ := by
      rw [← mkT2_add, add_zero, sub_add_cancel]
    have hmk4 : mkT2 (-t₁ - h₁) (-t₂) + mkT2 h₁ 0 = mkT2 (-t₁) (-t₂) := by
      rw [← mkT2_add, add_zero, sub_add_cancel]
    have hmk5 : mkT2 (-(t₁ + h₁)) t₂ = mkT2 (-t₁ - h₁) t₂ := by
      rw [show -(t₁ + h₁) = -t₁ - h₁ by ring]
    have hmk6 : mkT2 (-(t₁ + h₁)) (-t₂) = mkT2 (-t₁ - h₁) (-t₂) := by
      rw [show -(t₁ + h₁) = -t₁ - h₁ by ring]
    simp_rw [add_assoc]
    rw [hmk1, hmk2, hmk3, hmk4, hmk5, hmk6]
    ring
  have hbase : lpNorm2D (shiftDiff2D h₁ 0 f) p ≤ A * ω₁ |h₁| := by
    simpa using lpNorm2D_shiftDiff2D_le_of_mem_all_sharp hp hf h₁ 0
  have hshift (s₁ s₂ : ℝ) : lpNorm2D (shift2D s₁ s₂ (shiftDiff2D h₁ 0 f)) p ≤ A * ω₁ |h₁| := by
    rw [lpNorm2D_shift2D s₁ s₂ (memLp_shiftDiff2D h₁ 0 hfLp).aestronglyMeasurable]
    exact hbase
  have h12 : lpNorm2D (shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
      shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) p ≤ 2 * A * ω₁ |h₁| := by
    calc
      lpNorm2D (shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
          shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) p ≤
          lpNorm2D (shiftDiff2D h₁ 0 f) p +
            lpNorm2D (shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) p := by
        rw [← lpNorm2D_shift2D t₁ t₂ (memLp_shiftDiff2D h₁ 0 hfLp).aestronglyMeasurable]
        exact lpNorm2D_add_le hp (memLp_shift2D t₁ t₂ (memLp_shiftDiff2D h₁ 0 hfLp))
          (memLp_shift2D t₁ (-t₂) (memLp_shiftDiff2D h₁ 0 hfLp))
      _ ≤ A * ω₁ |h₁| + A * ω₁ |h₁| := add_le_add hbase (hshift t₁ (-t₂))
      _ = 2 * A * ω₁ |h₁| := by ring
  have h34 : lpNorm2D (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
      shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f)) p ≤ 2 * A * ω₁ |h₁| := by
    calc
      lpNorm2D (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
          shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f)) p ≤
          lpNorm2D (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f)) p +
            lpNorm2D (shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f)) p :=
        lpNorm2D_add_le hp (memLp_shift2D (-t₁ - h₁) t₂ (memLp_shiftDiff2D h₁ 0 hfLp))
          (memLp_shift2D (-t₁ - h₁) (-t₂) (memLp_shiftDiff2D h₁ 0 hfLp))
      _ ≤ A * ω₁ |h₁| + A * ω₁ |h₁| :=
        add_le_add (hshift (-t₁ - h₁) t₂) (hshift (-t₁ - h₁) (-t₂))
      _ = 2 * A * ω₁ |h₁| := by ring
  have hsum : lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
      shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
      (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
      shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) p ≤ 4 * A * ω₁ |h₁| := by
    calc
      lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
          shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
          (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
          shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) p ≤
          lpNorm2D (shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
            shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) p +
            lpNorm2D (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
            shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f)) p :=
        lpNorm2D_sub_le hp
          ((memLp_shift2D t₁ t₂ (memLp_shiftDiff2D h₁ 0 hfLp)).add
            (memLp_shift2D t₁ (-t₂) (memLp_shiftDiff2D h₁ 0 hfLp)))
          ((memLp_shift2D (-t₁ - h₁) t₂ (memLp_shiftDiff2D h₁ 0 hfLp)).add
            (memLp_shift2D (-t₁ - h₁) (-t₂) (memLp_shiftDiff2D h₁ 0 hfLp)))
      _ ≤ 2 * A * ω₁ |h₁| + 2 * A * ω₁ |h₁| := add_le_add h12 h34
      _ = 4 * A * ω₁ |h₁| := by ring
  rw [heq]
  have h14 : |(1 / 4 : ℝ)| = (1 / 4 : ℝ) := abs_of_pos (by norm_num)
  have hcm := lpNorm2D_const_mul (1 / 4 : ℝ)
    ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) + shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
      (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
        shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) p
  rw [show (1 / 4 : ℝ) •
      ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) + shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
        (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
          shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) =
      fun z ↦ (1 / 4 : ℝ) *
        (((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) + shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
          (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
            shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) z) from rfl, hcm, h14]
  linarith

private lemma phiDiff_sub_snd_bound {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂) (t₁ t₂ h₂ : ℝ) :
    lpNorm2D (fun z ↦ phiDiff f z t₁ (t₂ + h₂) - phiDiff f z t₁ t₂) p ≤
      holderModulusSeminorm f p ω₁ ω₂ * ω₂ |h₂| := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  set A := holderModulusSeminorm f p ω₁ ω₂
  have heq : (fun z ↦ phiDiff f z t₁ (t₂ + h₂) - phiDiff f z t₁ t₂) =
      (1 / 4 : ℝ) • ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
        (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) := by
    ext z
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, phiDiff_def, hSymm_def,
      shift2D_apply, shiftDiff2D_apply]
    have hmk1 : mkT2 t₁ t₂ + mkT2 0 h₂ = mkT2 t₁ (t₂ + h₂) := by
      rw [← mkT2_add, add_zero]
    have hmk2 : mkT2 (-t₁) t₂ + mkT2 0 h₂ = mkT2 (-t₁) (t₂ + h₂) := by
      rw [← mkT2_add, add_zero]
    have hmk3 : mkT2 t₁ (-t₂ - h₂) + mkT2 0 h₂ = mkT2 t₁ (-t₂) := by
      rw [← mkT2_add, add_zero, sub_add_cancel]
    have hmk4 : mkT2 (-t₁) (-t₂ - h₂) + mkT2 0 h₂ = mkT2 (-t₁) (-t₂) := by
      rw [← mkT2_add, add_zero, sub_add_cancel]
    have hmk5 : mkT2 t₁ (-(t₂ + h₂)) = mkT2 t₁ (-t₂ - h₂) := by
      rw [show -(t₂ + h₂) = -t₂ - h₂ by ring]
    have hmk6 : mkT2 (-t₁) (-(t₂ + h₂)) = mkT2 (-t₁) (-t₂ - h₂) := by
      rw [show -(t₂ + h₂) = -t₂ - h₂ by ring]
    simp_rw [add_assoc]
    rw [hmk1, hmk2, hmk3, hmk4, hmk5, hmk6]
    ring
  have hbase : lpNorm2D (shiftDiff2D 0 h₂ f) p ≤ A * ω₂ |h₂| := by
    simpa using lpNorm2D_shiftDiff2D_le_of_mem_all_sharp hp hf 0 h₂
  have hshift (s₁ s₂ : ℝ) : lpNorm2D (shift2D s₁ s₂ (shiftDiff2D 0 h₂ f)) p ≤ A * ω₂ |h₂| := by
    rw [lpNorm2D_shift2D s₁ s₂ (memLp_shiftDiff2D 0 h₂ hfLp).aestronglyMeasurable]
    exact hbase
  have h12 : lpNorm2D (shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
      shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) p ≤ 2 * A * ω₂ |h₂| := by
    calc
      lpNorm2D (shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) p ≤
          lpNorm2D (shift2D t₁ t₂ (shiftDiff2D 0 h₂ f)) p +
            lpNorm2D (shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) p :=
        lpNorm2D_add_le hp (memLp_shift2D t₁ t₂ (memLp_shiftDiff2D 0 h₂ hfLp))
          (memLp_shift2D (-t₁) t₂ (memLp_shiftDiff2D 0 h₂ hfLp))
      _ ≤ A * ω₂ |h₂| + A * ω₂ |h₂| := add_le_add (hshift t₁ t₂) (hshift (-t₁) t₂)
      _ = 2 * A * ω₂ |h₂| := by ring
  have h34 : lpNorm2D (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
      shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p ≤ 2 * A * ω₂ |h₂| := by
    calc
      lpNorm2D (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p ≤
          lpNorm2D (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p +
            lpNorm2D (shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p :=
        lpNorm2D_add_le hp (memLp_shift2D t₁ (-t₂ - h₂) (memLp_shiftDiff2D 0 h₂ hfLp))
          (memLp_shift2D (-t₁) (-t₂ - h₂) (memLp_shiftDiff2D 0 h₂ hfLp))
      _ ≤ A * ω₂ |h₂| + A * ω₂ |h₂| :=
        add_le_add (hshift t₁ (-t₂ - h₂)) (hshift (-t₁) (-t₂ - h₂))
      _ = 2 * A * ω₂ |h₂| := by ring
  have hsum : lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
      shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
      (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
      shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) p ≤ 4 * A * ω₂ |h₂| := by
    calc
      lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
          (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) p ≤
          lpNorm2D (shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
            shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) p +
            lpNorm2D (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
            shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p :=
        lpNorm2D_sub_le hp
          ((memLp_shift2D t₁ t₂ (memLp_shiftDiff2D 0 h₂ hfLp)).add
            (memLp_shift2D (-t₁) t₂ (memLp_shiftDiff2D 0 h₂ hfLp)))
          ((memLp_shift2D t₁ (-t₂ - h₂) (memLp_shiftDiff2D 0 h₂ hfLp)).add
            (memLp_shift2D (-t₁) (-t₂ - h₂) (memLp_shiftDiff2D 0 h₂ hfLp)))
      _ ≤ 2 * A * ω₂ |h₂| + 2 * A * ω₂ |h₂| := add_le_add h12 h34
      _ = 4 * A * ω₂ |h₂| := by ring
  rw [heq]
  have h14 : |(1 / 4 : ℝ)| = (1 / 4 : ℝ) := abs_of_pos (by norm_num)
  have hcm := lpNorm2D_const_mul (1 / 4 : ℝ)
    ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) + shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
      (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
        shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) p
  rw [show (1 / 4 : ℝ) •
      ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) + shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
        (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) =
      fun z ↦ (1 / 4 : ℝ) *
        (((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) + shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
          (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
            shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) z) from rfl, hcm, h14]
  linarith

private lemma HShiftDiff_sub_fst_step_bound {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂) (z₁ z₂ t₁ t₂ h₁ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂) p ≤
      2 * holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |h₁| + ω₂ |h₁|) := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  have _ := ω₂
  set A := holderModulusSeminorm f p ω₁ ω₂
  let d : T2 → ℝ := fun z ↦ phiDiff f z (t₁ + h₁) t₂ - phiDiff f z t₁ t₂
  have hd_mem : MemLp d p haarT2 :=
    (memLp_phiDiff hfLp (t₁ + h₁) t₂).sub (memLp_phiDiff hfLp t₁ t₂)
  have heq : (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂) =
      -(shift2D z₁ z₂ d - d) := by
    ext z
    simp only [d, Pi.neg_apply, Pi.sub_apply, HShiftDiff_def, shift2D_apply]
    ring
  rw [heq, lpNorm2D_neg]
  have hd_le : lpNorm2D d p ≤ A * ω₁ |h₁| := phiDiff_sub_fst_bound hp hf t₁ t₂ h₁
  have hω₂_nn : 0 ≤ A * ω₂ |h₁| :=
    mul_nonneg (holderModulusSeminorm_nonneg f p ω₁ ω₂) (ω₂.nonneg (abs_nonneg h₁))
  calc
    lpNorm2D (shift2D z₁ z₂ d - d) p ≤ lpNorm2D (shift2D z₁ z₂ d) p + lpNorm2D d p :=
      lpNorm2D_sub_le hp (memLp_shift2D z₁ z₂ hd_mem) hd_mem
    _ = lpNorm2D d p + lpNorm2D d p := by
      rw [lpNorm2D_shift2D z₁ z₂ hd_mem.aestronglyMeasurable]
    _ ≤ A * ω₁ |h₁| + A * ω₁ |h₁| := add_le_add hd_le hd_le
    _ ≤ 2 * A * (ω₁ |h₁| + ω₂ |h₁|) := by nlinarith

private lemma HShiftDiff_sub_snd_step_bound {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂) (z₁ z₂ t₁ t₂ h₂ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂)) p ≤
      2 * holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |h₂| + ω₂ |h₂|) := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  have _ := ω₁
  set A := holderModulusSeminorm f p ω₁ ω₂
  let d : T2 → ℝ := fun z ↦ phiDiff f z t₁ (t₂ + h₂) - phiDiff f z t₁ t₂
  have hd_mem : MemLp d p haarT2 :=
    (memLp_phiDiff hfLp t₁ (t₂ + h₂)).sub (memLp_phiDiff hfLp t₁ t₂)
  have heq : (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂)) =
      -(shift2D z₁ z₂ d - d) := by
    ext z
    simp only [d, Pi.neg_apply, Pi.sub_apply, HShiftDiff_def, shift2D_apply]
    ring
  rw [heq, lpNorm2D_neg]
  have hd_le : lpNorm2D d p ≤ A * ω₂ |h₂| := phiDiff_sub_snd_bound hp hf t₁ t₂ h₂
  have hω₁_nn : 0 ≤ A * ω₁ |h₂| :=
    mul_nonneg (holderModulusSeminorm_nonneg f p ω₁ ω₂) (ω₁.nonneg (abs_nonneg h₂))
  calc
    lpNorm2D (shift2D z₁ z₂ d - d) p ≤ lpNorm2D (shift2D z₁ z₂ d) p + lpNorm2D d p :=
      lpNorm2D_sub_le hp (memLp_shift2D z₁ z₂ hd_mem) hd_mem
    _ = lpNorm2D d p + lpNorm2D d p := by
      rw [lpNorm2D_shift2D z₁ z₂ hd_mem.aestronglyMeasurable]
    _ ≤ A * ω₂ |h₂| + A * ω₂ |h₂| := add_le_add hd_le hd_le
    _ ≤ 2 * A * (ω₁ |h₂| + ω₂ |h₂|) := by nlinarith

/-- Lemma 2 (iv), first difference:
`‖H_{x, z₁, y, z₂}(t₁, t₂) - H_{x, z₁, y, z₂}(t₁ + h₁, t₂)‖_p`. -/
theorem le2_iv_sub_fst {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {h₁ h₂ : ℝ} (hh₁0 : 0 < h₁) (hh₁ : h₁ ≤ Real.pi)
    (hh₂0 : 0 < h₂) (hh₂ : h₂ ≤ Real.pi) (t₁ t₂ z₁ z₂ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂) p ≤
      8 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
        (ω h₁ / v h₁ + ω h₂ / v h₂) := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  obtain ⟨u₁, hu₁_coe, hu₁_pi, hu₁_le⟩ := exists_period_rep z₁
  obtain ⟨u₂, hu₂_coe, hu₂_pi, hu₂_le⟩ := exists_period_rep z₂
  have hmk : mkT2 z₁ z₂ = mkT2 u₁ u₂ := by
    ext <;> simp [mkT2_def, hu₁_coe, hu₂_coe]
  have heq : (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂) =
      (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ (t₁ + h₁) t₂) := by
    ext z
    simp [HShiftDiff_def, hmk]
  rw [heq]
  set A := holderModulusSeminorm f p ω ω
  have hA : 0 ≤ A := holderModulusSeminorm_nonneg f p ω ω
  have hstep : lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ (t₁ + h₁) t₂) p ≤
      8 * A * (ω h₁ + ω h₂) := by
    have h1 := HShiftDiff_sub_fst_step_bound hp hf u₁ u₂ t₁ t₂ h₁
    have hω₁_nn : 0 ≤ A * ω h₁ := mul_nonneg hA (ω.nonneg hh₁0.le)
    have hω₂_nn : 0 ≤ A * ω h₂ := mul_nonneg hA (ω.nonneg hh₂0.le)
    rw [abs_of_pos hh₁0] at h1
    nlinarith
  have hz : lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ (t₁ + h₁) t₂) p ≤
      8 * A * (ω |u₁| + ω |u₂|) := by
    have hz1 := le2_ii_z hp hf u₁ u₂ t₁ t₂
    have hz2 := le2_ii_z hp hf u₁ u₂ (t₁ + h₁) t₂
    calc
      lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ (t₁ + h₁) t₂) p ≤
          lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂) p +
            lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ (t₁ + h₁) t₂) p :=
        lpNorm2D_sub_le hp (memLp_HShiftDiff hfLp u₁ u₂ t₁ t₂)
          (memLp_HShiftDiff hfLp u₁ u₂ (t₁ + h₁) t₂)
      _ ≤ 4 * A * (ω |u₁| + ω |u₂|) + 4 * A * (ω |u₁| + ω |u₂|) := add_le_add hz1 hz2
      _ = 8 * A * (ω |u₁| + ω |u₂|) := by ring
  have hmin : lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ (t₁ + h₁) t₂) p ≤
      8 * A * min (ω h₁ + ω h₂) (ω |u₁| + ω |u₂|) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min hstep hz
  have hkey := modulus_key_step_bound hmono hh₁0 hh₁ hh₂0 hh₂
    (abs_nonneg u₁) hu₁_pi (abs_nonneg u₂) hu₂_pi
  have hv_le : v |u₁| + v |u₂| ≤ v |z₁| + v |z₂| :=
    add_le_add (v.le_of_le (abs_nonneg u₁) hu₁_le) (v.le_of_le (abs_nonneg u₂) hu₂_le)
  have hr_nn : 0 ≤ ω h₁ / v h₁ + ω h₂ / v h₂ :=
    add_nonneg (div_nonneg (ω.nonneg hh₁0.le) (v.nonneg hh₁0.le))
      (div_nonneg (ω.nonneg hh₂0.le) (v.nonneg hh₂0.le))
  calc
    lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ (t₁ + h₁) t₂) p ≤
        8 * A * min (ω h₁ + ω h₂) (ω |u₁| + ω |u₂|) := hmin
    _ ≤ 8 * A * ((v |u₁| + v |u₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂)) := by gcongr
    _ ≤ 8 * A * ((v |z₁| + v |z₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂)) := by gcongr
    _ = 8 * A * (v |z₁| + v |z₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂) := by ring

/-- Lemma 2 (iv), second difference:
`‖H_{x, z₁, y, z₂}(t₁, t₂) - H_{x, z₁, y, z₂}(t₁, t₂ + h₂)‖_p`. -/
theorem le2_iv_sub_snd {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {h₁ h₂ : ℝ} (hh₁0 : 0 < h₁) (hh₁ : h₁ ≤ Real.pi)
    (hh₂0 : 0 < h₂) (hh₂ : h₂ ≤ Real.pi) (t₁ t₂ z₁ z₂ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂)) p ≤
      8 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
        (ω h₁ / v h₁ + ω h₂ / v h₂) := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  obtain ⟨u₁, hu₁_coe, hu₁_pi, hu₁_le⟩ := exists_period_rep z₁
  obtain ⟨u₂, hu₂_coe, hu₂_pi, hu₂_le⟩ := exists_period_rep z₂
  have hmk : mkT2 z₁ z₂ = mkT2 u₁ u₂ := by
    ext <;> simp [mkT2_def, hu₁_coe, hu₂_coe]
  have heq : (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂)) =
      (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ t₁ (t₂ + h₂)) := by
    ext z
    simp [HShiftDiff_def, hmk]
  rw [heq]
  set A := holderModulusSeminorm f p ω ω
  have hA : 0 ≤ A := holderModulusSeminorm_nonneg f p ω ω
  have hstep : lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ t₁ (t₂ + h₂)) p ≤
      8 * A * (ω h₁ + ω h₂) := by
    have h1 := HShiftDiff_sub_snd_step_bound hp hf u₁ u₂ t₁ t₂ h₂
    have hω₁_nn : 0 ≤ A * ω h₁ := mul_nonneg hA (ω.nonneg hh₁0.le)
    have hω₂_nn : 0 ≤ A * ω h₂ := mul_nonneg hA (ω.nonneg hh₂0.le)
    rw [abs_of_pos hh₂0] at h1
    nlinarith
  have hz : lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ t₁ (t₂ + h₂)) p ≤
      8 * A * (ω |u₁| + ω |u₂|) := by
    have hz1 := le2_ii_z hp hf u₁ u₂ t₁ t₂
    have hz2 := le2_ii_z hp hf u₁ u₂ t₁ (t₂ + h₂)
    calc
      lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ t₁ (t₂ + h₂)) p ≤
          lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂) p +
            lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ (t₂ + h₂)) p :=
        lpNorm2D_sub_le hp (memLp_HShiftDiff hfLp u₁ u₂ t₁ t₂)
          (memLp_HShiftDiff hfLp u₁ u₂ t₁ (t₂ + h₂))
      _ ≤ 4 * A * (ω |u₁| + ω |u₂|) + 4 * A * (ω |u₁| + ω |u₂|) := add_le_add hz1 hz2
      _ = 8 * A * (ω |u₁| + ω |u₂|) := by ring
  have hmin : lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ t₁ (t₂ + h₂)) p ≤
      8 * A * min (ω h₁ + ω h₂) (ω |u₁| + ω |u₂|) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min hstep hz
  have hkey := modulus_key_step_bound hmono hh₁0 hh₁ hh₂0 hh₂
    (abs_nonneg u₁) hu₁_pi (abs_nonneg u₂) hu₂_pi
  have hv_le : v |u₁| + v |u₂| ≤ v |z₁| + v |z₂| :=
    add_le_add (v.le_of_le (abs_nonneg u₁) hu₁_le) (v.le_of_le (abs_nonneg u₂) hu₂_le)
  have hr_nn : 0 ≤ ω h₁ / v h₁ + ω h₂ / v h₂ :=
    add_nonneg (div_nonneg (ω.nonneg hh₁0.le) (v.nonneg hh₁0.le))
      (div_nonneg (ω.nonneg hh₂0.le) (v.nonneg hh₂0.le))
  calc
    lpNorm2D (fun z ↦ HShiftDiff f z u₁ u₂ t₁ t₂ - HShiftDiff f z u₁ u₂ t₁ (t₂ + h₂)) p ≤
        8 * A * min (ω h₁ + ω h₂) (ω |u₁| + ω |u₂|) := hmin
    _ ≤ 8 * A * ((v |u₁| + v |u₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂)) := by gcongr
    _ ≤ 8 * A * ((v |z₁| + v |z₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂)) := by gcongr
    _ = 8 * A * (v |z₁| + v |z₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂) := by ring

/-- Lemma 2 (iv), third difference:
`‖H_{x, z₁, y, z₂}(t₁, t₂ + h₂) - H_{x, z₁, y, z₂}(t₁ + h₁, t₂ + h₂)‖_p`. -/
theorem le2_iv_sub_fst_add {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {h₁ h₂ : ℝ} (hh₁0 : 0 < h₁) (hh₁ : h₁ ≤ Real.pi)
    (hh₂0 : 0 < h₂) (hh₂ : h₂ ≤ Real.pi) (t₁ t₂ z₁ z₂ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂) -
        HShiftDiff f z z₁ z₂ (t₁ + h₁) (t₂ + h₂)) p ≤
      8 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
        (ω h₁ / v h₁ + ω h₂ / v h₂) :=
  le2_iv_sub_fst hmono hp hf hh₁0 hh₁ hh₂0 hh₂ t₁ (t₂ + h₂) z₁ z₂

/-- Lemma 2 (iv), fourth difference:
`‖H_{x, z₁, y, z₂}(t₁ + h₁, t₂) - H_{x, z₁, y, z₂}(t₁ + h₁, t₂ + h₂)‖_p`. -/
theorem le2_iv_sub_snd_add {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {h₁ h₂ : ℝ} (hh₁0 : 0 < h₁) (hh₁ : h₁ ≤ Real.pi)
    (hh₂0 : 0 < h₂) (hh₂ : h₂ ≤ Real.pi) (t₁ t₂ z₁ z₂ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂ -
        HShiftDiff f z z₁ z₂ (t₁ + h₁) (t₂ + h₂)) p ≤
      8 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
        (ω h₁ / v h₁ + ω h₂ / v h₂) :=
  le2_iv_sub_snd hmono hp hf hh₁0 hh₁ hh₂0 hh₂ (t₁ + h₁) t₂ z₁ z₂

/-- Lemma 2 (iv), mixed second difference:
`‖H(t₁, t₂) - H(t₁ + h₁, t₂) - H(t₁, t₂ + h₂) + H(t₁ + h₁, t₂ + h₂)‖_p`. -/
theorem le2_iv_mixed {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {h₁ h₂ : ℝ} (hh₁0 : 0 < h₁) (hh₁ : h₁ ≤ Real.pi)
    (hh₂0 : 0 < h₂) (hh₂ : h₂ ≤ Real.pi) (t₁ t₂ z₁ z₂ : ℝ) :
    lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂ -
        HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂) + HShiftDiff f z z₁ z₂ (t₁ + h₁) (t₂ + h₂)) p ≤
      16 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
        (ω h₁ / v h₁ + ω h₂ / v h₂) := by
  have hfLp := memLp_of_memGeneralizedHolder hf
  have heq : (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂ -
      HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂) + HShiftDiff f z z₁ z₂ (t₁ + h₁) (t₂ + h₂)) =
      (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂) -
      (fun z ↦ HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂) - HShiftDiff f z z₁ z₂ (t₁ + h₁) (t₂ + h₂)) := by
    ext z
    simp only [Pi.sub_apply]
    ring
  have h1 := le2_iv_sub_fst hmono hp hf hh₁0 hh₁ hh₂0 hh₂ t₁ t₂ z₁ z₂
  have h2 := le2_iv_sub_fst_add hmono hp hf hh₁0 hh₁ hh₂0 hh₂ t₁ t₂ z₁ z₂
  rw [heq]
  calc
    lpNorm2D ((fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂) -
        (fun z ↦ HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂) -
          HShiftDiff f z z₁ z₂ (t₁ + h₁) (t₂ + h₂))) p ≤
        lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂) p +
          lpNorm2D (fun z ↦ HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂) -
            HShiftDiff f z z₁ z₂ (t₁ + h₁) (t₂ + h₂)) p :=
      lpNorm2D_sub_le hp
        ((memLp_HShiftDiff hfLp z₁ z₂ t₁ t₂).sub (memLp_HShiftDiff hfLp z₁ z₂ (t₁ + h₁) t₂))
        ((memLp_HShiftDiff hfLp z₁ z₂ t₁ (t₂ + h₂)).sub
          (memLp_HShiftDiff hfLp z₁ z₂ (t₁ + h₁) (t₂ + h₂)))
    _ ≤ 8 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
          (ω h₁ / v h₁ + ω h₂ / v h₂) +
        8 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
          (ω h₁ / v h₁ + ω h₂ / v h₂) := add_le_add h1 h2
    _ = 16 * holderModulusSeminorm f p ω ω * (v |z₁| + v |z₂|) *
          (ω h₁ / v h₁ + ω h₂ / v h₂) := by ring

/-! ### 4. Trigonometric and Delayed-Kernel Bounds -/

/-- Jordan's inequality `(2 / π) * t ≤ sin t` for `0 ≤ t ≤ π / 2`. -/
theorem sin_ge_two_div_pi_mul {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / 2) :
    (2 / Real.pi) * t ≤ Real.sin t :=
  Real.mul_le_sin ht0 htpi

/-- Uniform bound `|1 / (2 sin (t / 2))² - 1 / t²| ≤ π² / 48` for `0 < t ≤ π`. -/
theorem abs_inv_four_sin_sq_sub_inv_sq_le {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    |1 / (2 * Real.sin (t / 2)) ^ 2 - 1 / t ^ 2| ≤ Real.pi ^ 2 / 48 := by
  set u := t / 2
  have hu0 : 0 < u := half_pos ht0
  have hupi : u ≤ Real.pi / 2 := by dsimp [u]; linarith
  have hsin_lower : (2 / Real.pi) * u ≤ Real.sin u := sin_ge_two_div_pi_mul hu0.le hupi
  have hsin_pos : 0 < Real.sin u := lt_of_lt_of_le (by positivity) hsin_lower
  have hsin_le_u : Real.sin u ≤ u := Real.sin_le hu0.le
  have hdiff_nn : 0 ≤ u ^ 2 - Real.sin u ^ 2 := by nlinarith
  have hdiff_eq : 1 / (2 * Real.sin u) ^ 2 - 1 / (2 * u) ^ 2 =
      (u ^ 2 - Real.sin u ^ 2) / (4 * u ^ 2 * Real.sin u ^ 2) := by
    field_simp
    ring
  have ht_eq : 1 / (2 * Real.sin (t / 2)) ^ 2 - 1 / t ^ 2 =
      1 / (2 * Real.sin u) ^ 2 - 1 / (2 * u) ^ 2 := by
    have : 2 * u = t := mul_div_cancel₀ t two_ne_zero
    rw [this]
  rw [ht_eq, hdiff_eq, abs_of_nonneg (div_nonneg hdiff_nn (by positivity))]
  have hsub_cube : u - Real.sin u ≤ u ^ 3 / 6 := by
    have habs := Real.abs_sub_sin_le u
    rw [abs_of_nonneg (sub_nonneg.mpr hsin_le_u), abs_of_pos hu0] at habs
    exact habs
  have hnum_le : u ^ 2 - Real.sin u ^ 2 ≤ u ^ 4 / 3 := by
    have hsum : u + Real.sin u ≤ 2 * u := by linarith
    have hfac : u ^ 2 - Real.sin u ^ 2 = (u - Real.sin u) * (u + Real.sin u) := by ring
    rw [hfac]
    calc
      (u - Real.sin u) * (u + Real.sin u) ≤ (u ^ 3 / 6) * (2 * u) :=
        mul_le_mul hsub_cube hsum (by positivity) (by positivity)
      _ = u ^ 4 / 3 := by ring
  have hden_ge : (16 / Real.pi ^ 2) * u ^ 4 ≤ 4 * u ^ 2 * Real.sin u ^ 2 := by
    have hsq : ((2 / Real.pi) * u) ^ 2 ≤ Real.sin u ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_lower 2
    calc
      (16 / Real.pi ^ 2) * u ^ 4 = 4 * u ^ 2 * ((2 / Real.pi) * u) ^ 2 := by ring
      _ ≤ 4 * u ^ 2 * Real.sin u ^ 2 := by gcongr
  have hden_pos : 0 < (16 / Real.pi ^ 2) * u ^ 4 := by positivity
  calc
    (u ^ 2 - Real.sin u ^ 2) / (4 * u ^ 2 * Real.sin u ^ 2) ≤
        (u ^ 4 / 3) / (4 * u ^ 2 * Real.sin u ^ 2) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ (u ^ 4 / 3) / ((16 / Real.pi ^ 2) * u ^ 4) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = Real.pi ^ 2 / 48 := by
      have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu0.ne'
      have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      field_simp
      norm_num

/-- Half-step sign flip of the even-index numerator product under `t₁ ↦ t₁ + π / m`
when `r = 2 * a`. -/
theorem sin_half_step_shift_even (m a : ℕ) (hm : 0 < m) (t₁ : ℝ) :
    Real.sin ((((2 * a) + 2 : ℕ) : ℝ) * m * (t₁ + Real.pi / m) / 2) *
      Real.sin (((2 * a : ℕ) : ℝ) * m * (t₁ + Real.pi / m) / 2) =
    -(Real.sin ((((2 * a) + 2 : ℕ) : ℝ) * m * t₁ / 2) *
      Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg1 : (((2 * a) + 2 : ℕ) : ℝ) * m * (t₁ + Real.pi / m) / 2 =
      (((2 * a) + 2 : ℕ) : ℝ) * m * t₁ / 2 + ((a + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp
  have harg2 : ((2 * a : ℕ) : ℝ) * m * (t₁ + Real.pi / m) / 2 =
      ((2 * a : ℕ) : ℝ) * m * t₁ / 2 + (a : ℝ) * Real.pi := by
    push_cast
    field_simp
  rw [harg1, harg2, Real.sin_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  have hpow : (-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ a = -1 := by
    rw [pow_succ]
    have hsq : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-1 : ℝ) * hsq
  calc
    (-1 : ℝ) ^ (a + 1) * Real.sin ((((2 * a) + 2 : ℕ) : ℝ) * m * t₁ / 2) *
        ((-1 : ℝ) ^ a * Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2)) =
      ((-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ a) *
        (Real.sin ((((2 * a) + 2 : ℕ) : ℝ) * m * t₁ / 2) *
          Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2)) := by ring
    _ = -(Real.sin ((((2 * a) + 2 : ℕ) : ℝ) * m * t₁ / 2) *
          Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2)) := by rw [hpow]; ring

/-- Small-argument quadratic bound on the even-index sine numerator product. -/
theorem abs_evenKernelNum_le_small (m a : ℕ) (t₁ : ℝ) :
    |Real.sin (((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2) *
      Real.sin ((2 * a : ℝ) * m * t₁ / 2)| ≤
      ((a : ℝ) + 1) * (a : ℝ) * ((m : ℝ) * t₁) ^ 2 := by
  have h1 : |Real.sin (((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2)| ≤
      |((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2| := Real.abs_sin_le_abs
  have h2 : |Real.sin ((2 * a : ℝ) * m * t₁ / 2)| ≤
      |(2 * a : ℝ) * m * t₁ / 2| := Real.abs_sin_le_abs
  have ha1 : |((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2| = ((a : ℝ) + 1) * ((m : ℝ) * |t₁|) := by
    have heq : ((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2 = (((a : ℝ) + 1) * (m : ℝ)) * t₁ := by
      push_cast; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  have ha2 : |(2 * a : ℝ) * m * t₁ / 2| = (a : ℝ) * ((m : ℝ) * |t₁|) := by
    have heq : (2 * a : ℝ) * m * t₁ / 2 = ((a : ℝ) * (m : ℝ)) * t₁ := by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  rw [abs_mul]
  calc
    |Real.sin (((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2)| *
        |Real.sin ((2 * a : ℝ) * m * t₁ / 2)| ≤
      |((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2| * |(2 * a : ℝ) * m * t₁ / 2| :=
      mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
    _ = (((a : ℝ) + 1) * ((m : ℝ) * |t₁|)) * ((a : ℝ) * ((m : ℝ) * |t₁|)) := by rw [ha1, ha2]
    _ = ((a : ℝ) + 1) * (a : ℝ) * ((m : ℝ) * t₁) ^ 2 := by
      have hsq : ((m : ℝ) * |t₁|) ^ 2 = ((m : ℝ) * t₁) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
      linear_combination (((a : ℝ) + 1) * (a : ℝ)) * hsq

/-- Global kernel bound `|L_{m, 2am; n, 2bn}(t₁, t₂)| ≤ ((a + 1)(b + 1) π⁴ / 16) (m n)²`
for `0 < t₁, t₂ ≤ π`. -/
theorem abs_evenDelayedKernel_le (m a n b : ℕ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₁pi : t₁ ≤ Real.pi) (ht₂0 : 0 < t₂) (ht₂pi : t₂ ≤ Real.pi) :
    |evenDelayedKernel m (2 * a) n (2 * b) t₁ t₂| ≤
      (((a : ℝ) + 1) * ((b : ℝ) + 1) * Real.pi ^ 4 / 16) * ((m : ℝ) * n) ^ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h0 : evenDelayedKernel m (2 * 0) n (2 * b) t₁ t₂ = 0 := by
      simp [evenDelayedKernel_def]
    rw [h0, abs_zero]
    positivity
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h0 : evenDelayedKernel m (2 * a) n (2 * 0) t₁ t₂ = 0 := by
      simp [evenDelayedKernel_def]
    rw [h0, abs_zero]
    positivity
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hnum1 : |Real.sin (((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2) *
      Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2)| ≤
      ((a : ℝ) + 1) * (a : ℝ) * ((m : ℝ) * t₁) ^ 2 := by
    simpa using abs_evenKernelNum_le_small m a t₁
  have hnum2 : |Real.sin (((2 * b + 2 : ℕ) : ℝ) * n * t₂ / 2) *
      Real.sin (((2 * b : ℕ) : ℝ) * n * t₂ / 2)| ≤
      ((b : ℝ) + 1) * (b : ℝ) * ((n : ℝ) * t₂) ^ 2 := by
    simpa using abs_evenKernelNum_le_small n b t₂
  have hs1_lower : (2 / Real.pi) * (t₁ / 2) ≤ Real.sin (t₁ / 2) :=
    sin_ge_two_div_pi_mul (half_pos ht₁0).le (by linarith)
  have hs2_lower : (2 / Real.pi) * (t₂ / 2) ≤ Real.sin (t₂ / 2) :=
    sin_ge_two_div_pi_mul (half_pos ht₂0).le (by linarith)
  have hs1_pos : 0 < Real.sin (t₁ / 2) := lt_of_lt_of_le (by positivity) hs1_lower
  have hs2_pos : 0 < Real.sin (t₂ / 2) := lt_of_lt_of_le (by positivity) hs2_lower
  have hden_ge : ((4 / Real.pi ^ 2) * (t₁ * t₂)) ^ 2 ≤
      (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2 := by
    have h1 : t₁ / Real.pi ≤ Real.sin (t₁ / 2) := by
      have hdiv : (2 / Real.pi) * (t₁ / 2) = t₁ / Real.pi := by ring
      linarith
    have h2 : t₂ / Real.pi ≤ Real.sin (t₂ / 2) := by
      have hdiv : (2 / Real.pi) * (t₂ / 2) = t₂ / Real.pi := by ring
      linarith
    have hprod : (4 / Real.pi ^ 2) * (t₁ * t₂) ≤ 4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2) := by
      calc
        (4 / Real.pi ^ 2) * (t₁ * t₂) = 4 * ((t₁ / Real.pi) * (t₂ / Real.pi)) := by ring
        _ ≤ 4 * (Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) := by
          gcongr
        _ = 4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2) := by ring
    exact pow_le_pow_left₀ (by positivity) hprod 2
  have hden_pos : 0 < ((4 / Real.pi ^ 2) * (t₁ * t₂)) ^ 2 := by positivity
  have hnum_total : |(4 / (((2 * a : ℕ) : ℝ) * ((2 * b : ℕ) : ℝ))) *
      (Real.sin (((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2) *
       Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2) *
       Real.sin (((2 * b + 2 : ℕ) : ℝ) * n * t₂ / 2) *
       Real.sin (((2 * b : ℕ) : ℝ) * n * t₂ / 2))| ≤
      ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((m : ℝ) * n) ^ 2 * (t₁ * t₂) ^ 2 := by
    have h4ab : 0 ≤ (4 / (((2 * a : ℕ) : ℝ) * ((2 * b : ℕ) : ℝ))) := by positivity
    rw [abs_mul, abs_of_nonneg h4ab,
      show Real.sin (((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2) *
        Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2) *
        Real.sin (((2 * b + 2 : ℕ) : ℝ) * n * t₂ / 2) *
        Real.sin (((2 * b : ℕ) : ℝ) * n * t₂ / 2) =
        (Real.sin (((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2) *
          Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2)) *
        (Real.sin (((2 * b + 2 : ℕ) : ℝ) * n * t₂ / 2) *
          Real.sin (((2 * b : ℕ) : ℝ) * n * t₂ / 2)) by ring, abs_mul]
    calc
      (4 / (((2 * a : ℕ) : ℝ) * ((2 * b : ℕ) : ℝ))) *
          (|Real.sin (((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2) *
            Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2)| *
           |Real.sin (((2 * b + 2 : ℕ) : ℝ) * n * t₂ / 2) *
            Real.sin (((2 * b : ℕ) : ℝ) * n * t₂ / 2)|) ≤
        (4 / (((2 * a : ℕ) : ℝ) * ((2 * b : ℕ) : ℝ))) *
          ((((a : ℝ) + 1) * (a : ℝ) * ((m : ℝ) * t₁) ^ 2) *
           (((b : ℝ) + 1) * (b : ℝ) * ((n : ℝ) * t₂) ^ 2)) := by
        gcongr
      _ = ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((m : ℝ) * n) ^ 2 * (t₁ * t₂) ^ 2 := by
        push_cast
        field_simp
        ring
  rw [evenDelayedKernel_def, abs_div,
    abs_of_nonneg (sq_nonneg (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)))]
  calc
    |(4 / (((2 * a : ℕ) : ℝ) * ((2 * b : ℕ) : ℝ))) *
        (Real.sin (((2 * a + 2 : ℕ) : ℝ) * m * t₁ / 2) *
         Real.sin (((2 * a : ℕ) : ℝ) * m * t₁ / 2) *
         Real.sin (((2 * b + 2 : ℕ) : ℝ) * n * t₂ / 2) *
         Real.sin (((2 * b : ℕ) : ℝ) * n * t₂ / 2))| /
      (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2 ≤
      (((a : ℝ) + 1) * ((b : ℝ) + 1) * ((m : ℝ) * n) ^ 2 * (t₁ * t₂) ^ 2) /
      (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2 :=
      div_le_div_of_nonneg_right hnum_total (sq_nonneg _)
    _ ≤ (((a : ℝ) + 1) * ((b : ℝ) + 1) * ((m : ℝ) * n) ^ 2 * (t₁ * t₂) ^ 2) /
      ((4 / Real.pi ^ 2) * (t₁ * t₂)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = (((a : ℝ) + 1) * ((b : ℝ) + 1) * Real.pi ^ 4 / 16) * ((m : ℝ) * n) ^ 2 := by
      have ht12 : t₁ * t₂ ≠ 0 := mul_ne_zero ht₁0.ne' ht₂0.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      norm_num

end Papers.arxiv_2203_01989
