module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Welch Bounds and
   p-adic Zauner Conjecture", arXiv:2209.06763, https://arxiv.org/abs/2209.06763, DOI:
   https://doi.org/10.1134/S207004662403004X. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2209_06763.BukhCoxBound
public import Papers.arxiv_2209_06763.LevensteinBound
public import Papers.arxiv_2209_06763.OrthoplexBound

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Exponential Bound and Classical Companion Bounds to Welch Bounds

Formalization of the exponential coherence bound (Theorem 3.6(iv)) and the unified companion
bounds theorem (Theorem 3.6(i)–(iv)) of K. Mahesh Krishna, *"p-adic Welch Bounds and p-adic Zauner
Conjecture"* (`arXiv:2209.06763`), over `ℝ` or `ℂ`:

- Exponential bound `1 - 2 * n^(-1 / (d - 1))` for `1 < d` and `1 < n` (`exponential_bound`).
- Combined companion bounds (`classical_companion_bounds`), uniting Bukh–Cox, Orthoplex / Rankin,
  Levenstein, and Exponential bounds.

## Main declarations

- `Papers.«arxiv-2209.06763».exponential_bound`: exponential bound for `1 < d` and `1 < n`.
- `Papers.«arxiv-2209.06763».classical_companion_bounds`: combined classical companion bounds.

## Source correspondence

- `P-ADIC_WELCH.tex`:
  - Theorem 3.6(i)–(iv) (`\label{LEVENSTEINBOUND}`):
    `Papers.«arxiv-2209.06763».classical_companion_bounds`,
    `Papers.«arxiv-2209.06763».bukh_cox_bound`, `Papers.«arxiv-2209.06763».orthoplex_bound`,
    `Papers.«arxiv-2209.06763».levenstein_bound`, and
    `Papers.«arxiv-2209.06763».exponential_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2209_06763

section ExponentialBound

private noncomputable def unitVectorSplitEquiv {d : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖ = 1) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ]
      WithLp 2 (ℂ × EuclideanSpace ℂ (Fin (Module.finrank ℂ ↥((ℂ ∙ u)ᗮ)))) :=
  let W := ↥((ℂ ∙ u)ᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
  let b := stdOrthonormalBasis ℂ W
  { toFun := fun z ↦
      WithLp.toLp 2 (inner ℂ u z, b.repr ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto z))
    invFun := fun p ↦ p.ofLp.1 • u + ((b.repr.symm p.ofLp.2 : W) : EuclideanSpace ℂ (Fin d))
    left_inv := fun z ↦ by
      change inner ℂ u z • u +
          ((b.repr.symm (b.repr ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto z)) : W) :
            EuclideanSpace ℂ (Fin d)) = z
      rw [b.repr.symm_apply_apply]
      change inner ℂ u z • u + (ℂ ∙ u)ᗮ.starProjection z = z
      rw [← Submodule.starProjection_unit_singleton (𝕜 := ℂ) hu z,
        Submodule.starProjection_add_starProjection_orthogonal]
    right_inv := fun p ↦ by
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · change inner ℂ u (p.ofLp.1 • u + (b.repr.symm p.ofLp.2 : EuclideanSpace ℂ (Fin d))) =
          p.ofLp.1
        have hortho : inner ℂ u (b.repr.symm p.ofLp.2 : EuclideanSpace ℂ (Fin d)) = 0 := by
          rw [← inner_conj_symm u (b.repr.symm p.ofLp.2 : EuclideanSpace ℂ (Fin d)),
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp
              (Submodule.coe_mem (b.repr.symm p.ofLp.2)), map_zero _]
        rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, hortho]
        simp
      · change b.repr ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto
            (p.ofLp.1 • u + (b.repr.symm p.ofLp.2 : EuclideanSpace ℂ (Fin d)))) = p.ofLp.2
        have hproj1 : (ℂ ∙ u)ᗮ.orthogonalProjectionOnto (p.ofLp.1 • u) = 0 := by
          rw [Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
        have hproj2 : (ℂ ∙ u)ᗮ.orthogonalProjectionOnto
            ((b.repr.symm p.ofLp.2 : W) : EuclideanSpace ℂ (Fin d)) = b.repr.symm p.ofLp.2 := by
          ext1
          change (ℂ ∙ u)ᗮ.starProjection (b.repr.symm p.ofLp.2 : EuclideanSpace ℂ (Fin d)) = _
          exact Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)
        rw [map_add, hproj1, zero_add, hproj2, b.repr.apply_symm_apply]
    map_add' := fun x y ↦ by
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_ <;> simp [inner_add_right, map_add]
    map_smul' := fun r x ↦ by
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · simp only [WithLp.ofLp_smul, Prod.smul_fst, RingHom.id_apply]
        rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul]
      · simp only [WithLp.ofLp_smul, Prod.smul_snd, RingHom.id_apply]
        change b.repr ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto (r • x)) =
          r • b.repr ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto x)
        rw [← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul]
    norm_map' := fun z ↦ by
      have hsq : ‖WithLp.toLp 2 (inner ℂ u z,
            b.repr ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto z))‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        dsimp
        rw [b.repr.norm_map]
        have h1 : ‖(ℂ ∙ u).starProjection z‖ = ‖inner ℂ u z‖ := by
          rw [Submodule.starProjection_unit_singleton (𝕜 := ℂ) hu z, norm_smul, hu, mul_one]
        rw [← h1]
        exact (Submodule.norm_sq_eq_add_norm_sq_projection z (ℂ ∙ u)).symm
      change ‖WithLp.toLp 2 (inner ℂ u z,
        b.repr ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto z))‖ = ‖z‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (inner ℂ u z,
        b.repr ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto z))), norm_nonneg z] }

private lemma finrank_complex_orthogonal_unit {d : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖ = 1) :
    Module.finrank ℂ ↥((ℂ ∙ u)ᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin d))) = d - 1 := by
  have hunz : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hspan : Module.finrank ℂ (ℂ ∙ u) = 1 := finrank_span_singleton hunz
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ u)
  rw [hspan, finrank_euclideanSpace_fin] at hsum
  omega

private lemma volume_cap_eq {d : ℕ} (hd : 1 < d) (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖ = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    MeasureTheory.volume
        {z : EuclideanSpace ℂ (Fin d) | ‖z‖ < 1 ∧ r * ‖z‖ < ‖inner ℂ u z‖} =
      ENNReal.ofReal (Real.pi ^ d / (d.factorial : ℝ) * (1 - r ^ 2) ^ (d - 1)) := by
  let W := ↥((ℂ ∙ u)ᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
  let k : ℕ := Module.finrank ℂ W
  have hk_eq : k = d - 1 := finrank_complex_orthogonal_unit u hu
  have hk_pos : 0 < k := by omega
  let E_perp := EuclideanSpace ℂ (Fin k)
  let Φ := unitVectorSplitEquiv u hu
  let S : Set (ℂ × E_perp) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1 ∧
      r ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < ‖p.1‖ ^ 2}
  have hpre : (fun z ↦ (Φ z).ofLp) ⁻¹' S =
      {z : EuclideanSpace ℂ (Fin d) | ‖z‖ < 1 ∧ r * ‖z‖ < ‖inner ℂ u z‖} := by
    ext z
    change (‖(Φ z).ofLp.1‖ ^ 2 + ‖(Φ z).ofLp.2‖ ^ 2 < 1 ∧
        r ^ 2 * (‖(Φ z).ofLp.1‖ ^ 2 + ‖(Φ z).ofLp.2‖ ^ 2) < ‖(Φ z).ofLp.1‖ ^ 2) ↔
      (‖z‖ < 1 ∧ r * ‖z‖ < ‖inner ℂ u z‖)
    have hnorm : ‖(Φ z).ofLp.1‖ ^ 2 + ‖(Φ z).ofLp.2‖ ^ 2 = ‖z‖ ^ 2 := by
      have hn := Φ.norm_map z
      have hp := WithLp.prod_norm_sq_eq_of_L2 (Φ z)
      simpa [hn] using hp.symm
    have hfst : (Φ z).ofLp.1 = inner ℂ u z := rfl
    rw [hnorm, hfst]
    constructor
    · rintro ⟨h1, h2⟩
      have hn1 : ‖z‖ < 1 := by nlinarith [norm_nonneg z]
      have hn2 : r * ‖z‖ < ‖inner ℂ u z‖ := by
        nlinarith [norm_nonneg z, norm_nonneg (inner ℂ u z),
          show (r * ‖z‖) ^ 2 = r ^ 2 * ‖z‖ ^ 2 by ring]
      exact ⟨hn1, hn2⟩
    · rintro ⟨h1, h2⟩
      have hr_nn : 0 ≤ r * ‖z‖ := mul_nonneg hr0.le (norm_nonneg z)
      have hsq2 : (r * ‖z‖) ^ 2 < ‖inner ℂ u z‖ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (inner ℂ u z)]) h2
      exact ⟨by nlinarith [norm_nonneg z],
        by linarith [show (r * ‖z‖) ^ 2 = r ^ 2 * ‖z‖ ^ 2 by ring]⟩
  have hS_open : IsOpen S := by
    change IsOpen ({p : ℂ × E_perp | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1} ∩
      {p : ℂ × E_perp | r ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < ‖p.1‖ ^ 2})
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt
        (((continuous_norm.comp continuous_fst).pow 2).add
          ((continuous_norm.comp continuous_snd).pow 2))
        continuous_const
    · exact isOpen_lt
        (continuous_const.mul (((continuous_norm.comp continuous_fst).pow 2).add
          ((continuous_norm.comp continuous_snd).pow 2)))
        ((continuous_norm.comp continuous_fst).pow 2)
  have hmp : MeasureTheory.MeasurePreserving (fun z ↦ (Φ z).ofLp)
      MeasureTheory.volume MeasureTheory.volume :=
    (WithLp.volume_preserving_ofLp ℂ E_perp).comp Φ.measurePreserving
  have hvol_S : MeasureTheory.volume
      {z : EuclideanSpace ℂ (Fin d) | ‖z‖ < 1 ∧ r * ‖z‖ < ‖inner ℂ u z‖} =
      MeasureTheory.volume S := by
    rw [← hpre]
    exact hmp.measure_preimage hS_open.measurableSet.nullMeasurableSet
  rw [hvol_S, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply hS_open.measurableSet]
  let R : ℝ → ℝ := fun s ↦ min (Real.sqrt ((1 - r ^ 2) / r ^ 2) * s) (Real.sqrt (1 - s ^ 2))
  have hslice : ∀ w : ℂ, Prod.mk w ⁻¹' S = Metric.ball (0 : E_perp) (R ‖w‖) := fun w ↦ by
    ext y
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    dsimp only [S]
    change (‖w‖ ^ 2 + ‖y‖ ^ 2 < 1 ∧ r ^ 2 * (‖w‖ ^ 2 + ‖y‖ ^ 2) < ‖w‖ ^ 2) ↔ ‖y‖ < R ‖w‖
    have hcoeff_nn : 0 ≤ (1 - r ^ 2) / r ^ 2 := by
      have : 0 ≤ 1 - r ^ 2 := by nlinarith
      positivity
    constructor
    · rintro ⟨h1, h2⟩
      have hw1 : ‖w‖ ^ 2 < 1 := by linarith [sq_nonneg ‖y‖]
      have hy1 : ‖y‖ ^ 2 < 1 - ‖w‖ ^ 2 := by linarith
      have hy2 : ‖y‖ ^ 2 < (1 - r ^ 2) / r ^ 2 * ‖w‖ ^ 2 := by
        have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
        rw [div_mul_eq_mul_div, lt_div_iff₀ hr2_pos]
        linarith
      refine lt_min ?_ ?_
      · rw [← Real.sqrt_sq (norm_nonneg y)]
        have hsq_eq : (Real.sqrt ((1 - r ^ 2) / r ^ 2) * ‖w‖) ^ 2 =
            (1 - r ^ 2) / r ^ 2 * ‖w‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hcoeff_nn]
        rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w)), hsq_eq]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hy2
      · rw [← Real.sqrt_sq (norm_nonneg y)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hy1
    · intro hy
      obtain ⟨hA, hB⟩ := lt_min_iff.mp hy
      have hB_pos : 0 < Real.sqrt (1 - ‖w‖ ^ 2) := lt_of_le_of_lt (norm_nonneg y) hB
      have hw1 : ‖w‖ ^ 2 < 1 := by
        have := Real.sqrt_pos.mp hB_pos
        linarith
      have hA_pos : 0 < Real.sqrt ((1 - r ^ 2) / r ^ 2) * ‖w‖ :=
        lt_of_le_of_lt (norm_nonneg y) hA
      have hy1 : ‖y‖ ^ 2 < 1 - ‖w‖ ^ 2 := by
        have hsq := sq_lt_sq' (by linarith [norm_nonneg y]) hB
        rwa [Real.sq_sqrt (by linarith)] at hsq
      have hy2 : ‖y‖ ^ 2 < (1 - r ^ 2) / r ^ 2 * ‖w‖ ^ 2 := by
        have hsq := sq_lt_sq' (by linarith [norm_nonneg y]) hA
        rw [mul_pow, Real.sq_sqrt hcoeff_nn] at hsq
        exact hsq
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
      rw [div_mul_eq_mul_div, lt_div_iff₀ hr2_pos] at hy2
      exact ⟨by linarith, by linarith⟩
  have hfinrank_Eperp : Module.finrank ℝ E_perp = 2 * k := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E_perp, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin, mul_comm]
  have hNontriv : Nontrivial E_perp :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfinrank_Eperp]; omega)
  have hball : ∀ w : ℂ, MeasureTheory.volume (Prod.mk w ⁻¹' S) =
      ENNReal.ofReal (R ‖w‖) ^ (2 * k) * ENNReal.ofReal (Real.pi ^ k / (k.factorial : ℝ)) :=
    fun w ↦ by
      rw [hslice w, InnerProductSpace.volume_ball_of_dim_even hfinrank_Eperp (0 : E_perp) (R ‖w‖),
        hfinrank_Eperp]
  simp_rw [hball, MeasureTheory.lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hpolar : (∫⁻ w : ℂ, ENNReal.ofReal (R ‖w‖) ^ (2 * k)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * R s ^ (2 * k)) := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    have hnorm_pc : ∀ p : ℝ × ℝ, ‖(Complex.polarCoord.symm p : ℂ)‖ = |p.1| :=
      Complex.norm_polarCoord_symm
    simp_rw [hnorm_pc]
    rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from
      Complex.polarCoord_target]
    have hcongr : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • ENNReal.ofReal (R |p.1|) ^ (2 * k) =
        ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (p.1 * R p.1 ^ (2 * k)) := by
      refine MeasureTheory.setLIntegral_congr_fun
        (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hp1 : 0 < p.1 := hp.1
      rw [abs_of_pos hp1, smul_eq_mul, ← ENNReal.ofReal_pow (by
        exact le_min (mul_nonneg (Real.sqrt_nonneg _) hp1.le) (Real.sqrt_nonneg _)),
        ← ENNReal.ofReal_mul hp1.le]
    rw [hcongr]
    rw [MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.setLIntegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * R p.1 ^ (2 * k)))
        (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable]
    simp_rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm _ (ENNReal.ofReal (2 * Real.pi))]
    have hm_s : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s * R s ^ (2 * k))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [MeasureTheory.lintegral_const_mul _ hm_s]
  rw [hpolar]
  have hind : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * R s ^ (2 * k)) =
      ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s * R s ^ (2 * k)) := by
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi,
      ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
    congr 1
    funext s
    by_cases hs0 : 0 < s <;> by_cases hs1 : s < 1
    · simp [hs0, hs1]
    · have h1s : 1 ≤ s := not_lt.mp hs1
      have hsq1 : 1 - s ^ 2 ≤ 0 := by nlinarith
      have hRs : R s = 0 := by
        dsimp [R]
        rw [Real.sqrt_eq_zero_of_nonpos hsq1]
        exact min_eq_right (mul_nonneg (Real.sqrt_nonneg _) hs0.le)
      simp [hs0, hs1, hRs, zero_pow (by omega : 2 * k ≠ 0)]
    · simp [hs0, hs1]
    · simp [hs0, hs1]
  have hint_eq : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s * R s ^ (2 * k)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..1, s * R s ^ (2 * k)) := by
    let f : ℝ → ℝ := fun s ↦ s * R s ^ (2 * k)
    have hf_cont : Continuous f := by fun_prop
    have hf_int : MeasureTheory.IntegrableOn f (Set.Ioo 0 1) :=
      (hf_cont.intervalIntegrable 0 1).1.mono_set Set.Ioo_subset_Ioc_self
    have hf_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] f := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg hs.1.le (pow_nonneg (le_min
        (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _)) _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
    congr 1
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hI_val : ∫ s in (0 : ℝ)..1, s * R s ^ (2 * k) =
      (1 - r ^ 2) ^ (d - 1) / (2 * (d : ℝ)) := by
    let f : ℝ → ℝ := fun s ↦ s * R s ^ (2 * k)
    have hf_cont : Continuous f := by fun_prop
    have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 r)
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) r 1)
    have hleft : ∫ s in (0 : ℝ)..r, f s =
        (1 - r ^ 2) ^ k * r ^ 2 / (2 * (d : ℝ)) := by
      have hcongr : ∫ s in (0 : ℝ)..r, f s =
          ∫ s in (0 : ℝ)..r, ((1 - r ^ 2) / r ^ 2) ^ k * s ^ (2 * k + 1) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hr0.le] at hs
        have hRs : R s = Real.sqrt ((1 - r ^ 2) / r ^ 2) * s := by
          apply min_eq_left
          have hcoeff_nn : 0 ≤ (1 - r ^ 2) / r ^ 2 := by
            have : 0 ≤ 1 - r ^ 2 := by nlinarith
            positivity
          have hsq : (Real.sqrt ((1 - r ^ 2) / r ^ 2) * s) ^ 2 ≤ 1 - s ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hcoeff_nn]
            have hs2 : s ^ 2 ≤ r ^ 2 := by nlinarith [hs.1, hs.2]
            have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
            calc (1 - r ^ 2) / r ^ 2 * s ^ 2
                ≤ (1 - r ^ 2) / r ^ 2 * r ^ 2 := by gcongr
              _ = 1 - r ^ 2 := div_mul_cancel₀ _ hr2_pos.ne'
              _ ≤ 1 - s ^ 2 := by linarith
          calc Real.sqrt ((1 - r ^ 2) / r ^ 2) * s
              ≤ Real.sqrt ((Real.sqrt ((1 - r ^ 2) / r ^ 2) * s) ^ 2) :=
                le_of_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hs.1)).symm
            _ ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_le_sqrt hsq
        dsimp [f]
        rw [hRs, mul_pow, pow_mul,
          Real.sq_sqrt (show 0 ≤ (1 - r ^ 2) / r ^ 2 from
            div_nonneg (by nlinarith) (sq_nonneg r))]
        rw [pow_succ']
        ring
      rw [hcongr]
      let F : ℝ → ℝ := fun s ↦ ((1 - r ^ 2) / r ^ 2) ^ k * s ^ (2 * k + 2) / (2 * (d : ℝ))
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hk2_eq : 2 * k + 2 = 2 * d := by omega
      have hderiv : ∀ x ∈ Set.uIcc 0 r,
          HasDerivAt F (((1 - r ^ 2) / r ^ 2) ^ k * x ^ (2 * k + 1)) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (2 * k + 2))
            (((2 * k + 2 : ℕ) : ℝ) * x ^ (2 * k + 1)) x := hasDerivAt_pow (2 * k + 2) x
        have h2 := (h1.const_mul (((1 - r ^ 2) / r ^ 2) ^ k)).div_const (2 * (d : ℝ))
        refine h2.congr_deriv ?_
        have hcast : ((2 * k + 2 : ℕ) : ℝ) = 2 * (d : ℝ) := by
          exact_mod_cast hk2_eq
        rw [hcast]
        field_simp [hd_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      dsimp [F]
      rw [zero_pow (by omega : 2 * k + 2 ≠ 0), mul_zero, zero_div, sub_zero, hk2_eq]
      have hpow : r ^ (2 * d) = (r ^ 2) ^ k * r ^ 2 := by
        rw [← hk2_eq, pow_add, pow_mul]
      rw [div_pow, hpow]
      field_simp [pow_ne_zero k (pow_ne_zero 2 hr0.ne'), hd_ne]
    have hright : ∫ s in r..1, f s = (1 - r ^ 2) ^ d / (2 * (d : ℝ)) := by
      have hcongr : ∫ s in r..1, f s = ∫ s in r..1, s * (1 - s ^ 2) ^ k := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hr1.le] at hs
        have hRs : R s = Real.sqrt (1 - s ^ 2) := by
          apply min_eq_right
          have hcoeff_nn : 0 ≤ (1 - r ^ 2) / r ^ 2 := by
            have : 0 ≤ 1 - r ^ 2 := by nlinarith
            positivity
          have hsq : 1 - s ^ 2 ≤ (Real.sqrt ((1 - r ^ 2) / r ^ 2) * s) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hcoeff_nn]
            have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
            have hs2 : r ^ 2 ≤ s ^ 2 := by nlinarith [hs.1, hr0]
            calc 1 - s ^ 2 ≤ 1 - r ^ 2 := by linarith
              _ = (1 - r ^ 2) / r ^ 2 * r ^ 2 := (div_mul_cancel₀ _ hr2_pos.ne').symm
              _ ≤ (1 - r ^ 2) / r ^ 2 * s ^ 2 := by gcongr
          calc Real.sqrt (1 - s ^ 2)
              ≤ Real.sqrt ((Real.sqrt ((1 - r ^ 2) / r ^ 2) * s) ^ 2) :=
                Real.sqrt_le_sqrt hsq
            _ = Real.sqrt ((1 - r ^ 2) / r ^ 2) * s :=
                Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hs.1]))
        dsimp [f]
        rw [hRs, pow_mul, Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by nlinarith [hs.1, hs.2, hr0])]
      rw [hcongr]
      let F : ℝ → ℝ := fun s ↦ -(1 - s ^ 2) ^ d / (2 * (d : ℝ))
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hderiv : ∀ x ∈ Set.uIcc r 1,
          HasDerivAt F (x * (1 - x ^ 2) ^ k) x := fun x _ ↦ by
        have hg : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * x)) x :=
          ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
        have hp : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ d)
            ((d : ℝ) * (1 - x ^ 2) ^ (d - 1) * (-(2 * x))) x :=
          hg.fun_pow d
        have hF : HasDerivAt F
            (-((d : ℝ) * (1 - x ^ 2) ^ (d - 1) * (-(2 * x))) / (2 * (d : ℝ))) x :=
          HasDerivAt.div_const (HasDerivAt.fun_neg hp) (2 * (d : ℝ))
        refine hF.congr_deriv ?_
        rw [hk_eq]
        field_simp [hd_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      dsimp [F]
      norm_num
      rw [zero_pow (by omega : d ≠ 0)]
      ring
    rw [← hsplit_int, hleft, hright, hk_eq]
    rw [show (1 - r ^ 2) ^ d = (1 - r ^ 2) ^ (d - 1) * (1 - r ^ 2) by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]]
    ring
  have h1r_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
  rw [hind, hint_eq, hI_val, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi_pow : Real.pi ^ d = Real.pi * Real.pi ^ (d - 1) := by
    conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
  have hfact : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    exact_mod_cast (by omega : d - 1 + 1 = d)
  rw [hk_eq, hpi_pow, hfact]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hk_fact_ne : ((d - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - 1)
  field_simp [hd_ne, hk_fact_ne]

private lemma cap_disjoint {d : ℕ} {τ₁ τ₂ : EuclideanSpace ℂ (Fin d)}
    (h1 : ‖τ₁‖ = 1) (h2 : ‖τ₂‖ = 1) {c : ℝ} (hc_lt : c < 1)
    (hc_ge : ‖inner ℂ τ₁ τ₂‖ ≤ c) (hc_nn : 0 ≤ c) :
    Disjoint
      {z : EuclideanSpace ℂ (Fin d) | ‖z‖ < 1 ∧ Real.sqrt ((1 + c) / 2) * ‖z‖ < ‖inner ℂ τ₁ z‖}
      {z : EuclideanSpace ℂ (Fin d) |
        ‖z‖ < 1 ∧ Real.sqrt ((1 + c) / 2) * ‖z‖ < ‖inner ℂ τ₂ z‖} := by
  rw [Set.disjoint_left]
  rintro z ⟨_, hz1⟩ ⟨_, hz2⟩
  let r : ℝ := Real.sqrt ((1 + c) / 2)
  have hr2 : r ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have hz_pos : 0 < ‖z‖ := by
    by_contra hle
    have h0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg z)
    rw [h0, norm_eq_zero.mp h0, inner_zero_right, norm_zero, mul_zero] at hz1
    exact lt_irrefl 0 hz1
  let w : EuclideanSpace ℂ (Fin d) := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
      inv_mul_cancel₀ hz_pos.ne']
  have hr_w1 : r < ‖inner ℂ w τ₁‖ := by
    have heq : ‖inner ℂ w τ₁‖ = ‖inner ℂ τ₁ z‖ / ‖z‖ := by
      rw [← inner_conj_symm w τ₁, Complex.norm_conj]
      have hinner_w : inner ℂ τ₁ w = ((‖z‖⁻¹ : ℝ) : ℂ) * inner ℂ τ₁ z :=
        inner_smul_right τ₁ z ((‖z‖⁻¹ : ℝ) : ℂ)
      rw [hinner_w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hz_pos), div_eq_mul_inv, mul_comm]
    rw [heq, lt_div_iff₀ hz_pos]
    exact hz1
  have hr_w2 : r < ‖inner ℂ w τ₂‖ := by
    have heq : ‖inner ℂ w τ₂‖ = ‖inner ℂ τ₂ z‖ / ‖z‖ := by
      rw [← inner_conj_symm w τ₂, Complex.norm_conj]
      have hinner_w : inner ℂ τ₂ w = ((‖z‖⁻¹ : ℝ) : ℂ) * inner ℂ τ₂ z :=
        inner_smul_right τ₂ z ((‖z‖⁻¹ : ℝ) : ℂ)
      rw [hinner_w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hz_pos), div_eq_mul_inv, mul_comm]
    rw [heq, lt_div_iff₀ hz_pos]
    exact hz2
  let α : ℂ := inner ℂ w τ₁
  let β : ℂ := inner ℂ w τ₂
  let u₁ : EuclideanSpace ℂ (Fin d) := τ₁ - α • w
  let u₂ : EuclideanSpace ℂ (Fin d) := τ₂ - β • w
  have hww : inner ℂ w w = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hw_norm]
    simp
  have hu1_ortho : inner ℂ w u₁ = 0 := by
    dsimp [u₁, α]
    rw [inner_sub_right, inner_smul_right, hww, mul_one, sub_self]
  have hu2_ortho : inner ℂ w u₂ = 0 := by
    dsimp [u₂, β]
    rw [inner_sub_right, inner_smul_right, hww, mul_one, sub_self]
  have hu1_norm : ‖u₁‖ ^ 2 = 1 - ‖α‖ ^ 2 := by
    have hpyth : ‖τ₁‖ ^ 2 = ‖α • w‖ ^ 2 + ‖u₁‖ ^ 2 := by
      have : τ₁ = α • w + u₁ := by dsimp [u₁]; abel
      conv_lhs => rw [this]
      simp_rw [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
        rw [inner_smul_left, hu1_ortho, mul_zero])
    rw [h1, one_pow, norm_smul, hw_norm, mul_one] at hpyth
    linarith
  have hu2_norm : ‖u₂‖ ^ 2 = 1 - ‖β‖ ^ 2 := by
    have hpyth : ‖τ₂‖ ^ 2 = ‖β • w‖ ^ 2 + ‖u₂‖ ^ 2 := by
      have : τ₂ = β • w + u₂ := by dsimp [u₂]; abel
      conv_lhs => rw [this]
      simp_rw [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
        rw [inner_smul_left, hu2_ortho, mul_zero])
    rw [h2, one_pow, norm_smul, hw_norm, mul_one] at hpyth
    linarith
  have hinner_decomp : inner ℂ τ₁ τ₂ = star α * β + inner ℂ u₁ u₂ := by
    have h1eq : τ₁ = α • w + u₁ := by dsimp [u₁]; abel
    have h2eq : τ₂ = β • w + u₂ := by dsimp [u₂]; abel
    have ht1 : inner ℂ (α • w) (β • w) = star α * β := by
      rw [inner_smul_left, inner_smul_right, hww, mul_one]
      rfl
    have ht2 : inner ℂ (α • w) u₂ = 0 := by
      rw [inner_smul_left, hu2_ortho, mul_zero]
    have ht3 : inner ℂ u₁ (β • w) = 0 := by
      rw [inner_smul_right, inner_eq_zero_symm.mp hu1_ortho, mul_zero]
    conv_lhs => rw [h1eq, h2eq]
    rw [inner_add_left, inner_add_right, inner_add_right, ht1, ht2, ht3]
    ring
  have hrev_tri : ‖star α * β‖ - ‖inner ℂ u₁ u₂‖ ≤ ‖inner ℂ τ₁ τ₂‖ := by
    rw [hinner_decomp]
    have := norm_sub_le (star α * β + inner ℂ u₁ u₂) (inner ℂ u₁ u₂)
    rw [add_sub_cancel_right] at this
    linarith
  have hu1_lt : ‖u₁‖ ^ 2 < 1 - r ^ 2 := by
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hsq : r ^ 2 < ‖α‖ ^ 2 := by nlinarith [hr_w1]
    linarith
  have hu2_lt : ‖u₂‖ ^ 2 < 1 - r ^ 2 := by
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hsq : r ^ 2 < ‖β‖ ^ 2 := by nlinarith [hr_w2]
    linarith
  have hcs_u : ‖inner ℂ u₁ u₂‖ < 1 - r ^ 2 := by
    have h1u : ‖u₁‖ < Real.sqrt (1 - r ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg u₁)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hu1_lt
    have h2u : ‖u₂‖ < Real.sqrt (1 - r ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg u₂)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hu2_lt
    calc ‖inner ℂ u₁ u₂‖
        ≤ ‖u₁‖ * ‖u₂‖ := norm_inner_le_norm u₁ u₂
      _ < Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) :=
          mul_lt_mul' h1u.le h2u (norm_nonneg u₂) (Real.sqrt_pos.mpr (by linarith))
      _ = 1 - r ^ 2 := Real.mul_self_sqrt (by linarith)
  have hprod_gt : r ^ 2 < ‖star α * β‖ := by
    have hr_a : r < ‖α‖ := hr_w1
    have hr_b : r < ‖β‖ := hr_w2
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    rw [norm_mul, norm_star]
    nlinarith
  linarith

private lemma exponential_complex {n d : ℕ} (hd : 1 < d) (hn : 1 < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    1 - 2 * (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) ≤
      maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖) := by
  let c : ℝ := maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖)
  have hc_nn : 0 ≤ c := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact (norm_nonneg _).trans (le_maxOffDiag (fun a b ↦ ‖inner ℂ (τ a) (τ b)‖) h01)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases le_or_gt 1 c with hc_ge | hc_lt
  · have hrpow_nn : 0 ≤ 2 * (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) := by positivity
    linarith
  · let r : ℝ := Real.sqrt ((1 + c) / 2)
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr1 : r < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    let U : Fin n → Set (EuclideanSpace ℂ (Fin d)) := fun j ↦
      {z : EuclideanSpace ℂ (Fin d) | ‖z‖ < 1 ∧ r * ‖z‖ < ‖inner ℂ (τ j) z‖}
    have hU_open : ∀ j : Fin n, IsOpen (U j) := fun j ↦
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_const.mul continuous_norm)
          ((continuous_const.inner continuous_id).norm))
    have hU_sub : (⋃ j ∈ (Finset.univ : Finset (Fin n)), U j) ⊆
        Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
      rintro z hz
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hz
      obtain ⟨j, hj⟩ := hz
      change ‖z‖ < 1 ∧ r * ‖z‖ < ‖inner ℂ (τ j) z‖ at hj
      simpa [Metric.mem_ball, dist_zero_right] using hj.1
    have hU_disj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint U := by
      intro j _ k _ hjk
      exact cap_disjoint (hτ j) (hτ k) hc_lt
        (le_maxOffDiag (fun a b ↦ ‖inner ℂ (τ a) (τ b)‖) hjk) hc_nn
    have hvol_union : (∑ j : Fin n, MeasureTheory.volume (U j)) ≤
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) := by
      rw [← MeasureTheory.measure_biUnion_finset hU_disj fun j _ ↦ (hU_open j).measurableSet]
      exact MeasureTheory.measure_mono hU_sub
    have hU_vol : ∀ j : Fin n, MeasureTheory.volume (U j) =
        ENNReal.ofReal (Real.pi ^ d / (d.factorial : ℝ) * ((1 - c) / 2) ^ (d - 1)) :=
      fun j ↦ by
        have hvol := volume_cap_eq hd (τ j) (hτ j) hr0 hr1
        have hr2 : 1 - r ^ 2 = (1 - c) / 2 := by
          dsimp [r]; rw [Real.sq_sqrt (by linarith)]; ring
        rwa [hr2] at hvol
    have hball_vol : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) =
        ENNReal.ofReal (Real.pi ^ d / (d.factorial : ℝ)) := by
      have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
        rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d)),
          Complex.finrank_real_complex, finrank_euclideanSpace_fin, mul_comm]
      have hN : Nontrivial (EuclideanSpace ℂ (Fin d)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfin]; omega)
      rw [InnerProductSpace.volume_ball_of_dim_even hfin (0 : EuclideanSpace ℂ (Fin d)) 1]
      simp
    simp_rw [hU_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hball_vol] at hvol_union
    have hcoeff_pos : 0 < Real.pi ^ d / (d.factorial : ℝ) := by positivity
    have hpow_nn : 0 ≤ ((1 - c) / 2) ^ (d - 1) := pow_nonneg (by linarith) _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_le_ofReal_iff hcoeff_pos.le] at hvol_union
    have hmul_le : (n : ℝ) * ((1 - c) / 2) ^ (d - 1) ≤ 1 := by
      nlinarith [hvol_union]
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (1 : ℝ) < d := by exact_mod_cast hd
      linarith
    have hbase_le : ((1 - c) / 2) ^ (d - 1) ≤ (n : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀' hn_pos]
      exact hmul_le
    have hbase_rpow : (1 - c) / 2 ≤ ((n : ℝ)⁻¹) ^ (1 / ((d : ℝ) - 1)) := by
      have hrp := Real.rpow_le_rpow (pow_nonneg (by linarith) _) hbase_le
        (div_nonneg zero_le_one hd1_pos.le)
      have hlhs : (((1 - c) / 2) ^ (d - 1)) ^ (1 / ((d : ℝ) - 1)) = (1 - c) / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Nat.cast_sub (by omega),
          Nat.cast_one, mul_one_div_cancel hd1_pos.ne', Real.rpow_one]
      rwa [hlhs] at hrp
    have hexp_eq : ((n : ℝ)⁻¹) ^ (1 / ((d : ℝ) - 1)) = (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) := by
      rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, neg_div]
    rw [hexp_eq] at hbase_rpow
    linarith

/-- **Exponential bound**: for `1 < d`, `1 < n`, and unit vectors `τ₁, …, τₙ ∈ 𝕜^d`
(`𝕜 = ℝ` or `ℂ`), `max_{j ≠ k} ‖⟪τ_j, τ_k⟫‖ ≥ 1 - 2 * n^(-1 / (d - 1))`. -/
theorem exponential_bound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : 1 < d) (hn : 1 < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    1 - 2 * (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) ≤
      maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · obtain ⟨τ₀, hτ₀, hinner₀⟩ := exists_real_isometric_family h0 τ
    let τ' : Fin n → EuclideanSpace ℂ (Fin d) :=
      fun j ↦ WithLp.toLp 2 fun a : Fin d ↦ ((τ₀ j a : ℝ) : ℂ)
    have hτ' : ∀ j, ‖τ' j‖ = 1 := fun j ↦ by
      have hsq : ‖τ' j‖ ^ 2 = 1 := by
        simp only [EuclideanSpace.norm_sq_eq, τ', Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simpa [EuclideanSpace.norm_sq_eq, hτ₀ j, hτ j] using (by rw [← EuclideanSpace.norm_sq_eq,
          hτ₀ j, hτ j, one_pow] : ∑ a : Fin d, ‖τ₀ j a‖ ^ 2 = 1)
      nlinarith [norm_nonneg (τ' j)]
    have hinner' : ∀ j k, ‖inner ℂ (τ' j) (τ' k)‖ = ‖inner 𝕜 (τ j) (τ k)‖ := fun j k ↦ by
      rw [← hinner₀ j k]
      have hin : inner ℂ (τ' j) (τ' k) = ((inner ℝ (τ₀ j) (τ₀ k) : ℝ) : ℂ) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, τ', Complex.conj_ofReal,
          Complex.ofReal_sum, Complex.ofReal_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hin, Complex.norm_real]
    have h := exponential_complex hd hn hτ'
    exact h.trans_eq (congrArg maxOffDiag (funext fun j ↦ funext fun k ↦ hinner' j k))
  · have hne : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by simp [h] at h1
    obtain ⟨τ', hτ', hinner⟩ := exists_complex_isometric_family hne τ
    have h := exponential_complex hd hn (fun j ↦ (hτ' j).trans (hτ j))
    exact h.trans_eq (congrArg maxOffDiag (funext fun j ↦ funext fun k ↦ hinner j k))

end ExponentialBound

section CombinedTheorem

/-- **Classical companion bounds to Welch bounds**: unified statement of the Bukh–Cox,
Orthoplex/Rankin, Levenstein, and Exponential bounds for unit vectors `τ₁, …, τₙ ∈ 𝕜^d`
(`𝕜 = ℝ` or `ℂ`). -/
theorem classical_companion_bounds {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    let Znd : ℝ := (gerzonBound (n - d) 𝕜 : ℝ)
    let m : ℝ := gerzonMultiplier 𝕜
    (d < n →
        Znd / ((n : ℝ) * (1 + m * ((n : ℝ) - (d : ℝ) - 1) *
            Real.sqrt (m⁻¹ + (n : ℝ) - (d : ℝ))) - Znd) ≤
          maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖)) ∧
      (gerzonBound d 𝕜 < n →
        1 / Real.sqrt d ≤ maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖)) ∧
      (gerzonBound d 𝕜 < n →
        Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
            (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
          maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖)) ∧
      (1 < d → 1 < n →
        1 - 2 * (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) ≤
          maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖)) :=
  ⟨fun hdn ↦ bukh_cox_bound hdn hτ,
   fun hdn ↦ orthoplex_bound hdn hτ,
   fun hdn ↦ levenstein_bound hdn hτ,
   fun hd hn ↦ exponential_bound hd hn hτ⟩

end CombinedTheorem

end Papers.arxiv_2209_06763
