module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.TravellingWave.Velocity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary Dipole Transport and Translating QGSW Lamb Dipole Regular Solution

Weak stationary QGSW transport equation `(1.5)` (`\label{1.6}`) and `Lᵖ`-regular weak solution
verification (`Definition 1.1` / `\label{def:1.3}`) for the translating QGSW Lamb dipole from
Shanfa Lai, Guolin Qin, and Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations* (`main.tex`,
`arXiv:2206.02174v1`), proved under standard Lean axioms:

1. **Weak stationary transport `(1.5)` (`\label{1.6}`)** (`stationary_transport_lambDipole`): for
   every `χ ∈ C_c^∞(ℝ²)`,
   `∫_{ℝ²} oddExtendSecond (lambVorticity lam W) x * Dχ(x)(v_L(x) - W e₁) dx = 0`, proved via the
   exact `C¹` primitive `G(s) = (lam / 2) * max s 0 ^ 2`, Clairaut symmetry of `D²χ`, rectangle
   integration on `[-R, R] × [0, R]` with vanishing `x₂ = 0` boundary values, and odd reflection.
2. **Translating Lamb dipole `Lᵖ`-regular solution (`Definition 1.1` / `\label{def:1.3}`)**
   (`translatingLambDipole`, `isLpRegularSolution_translating_lambDipole`): full verification of
   distributional QGSW transport `(1.1)` (`\label{1.1}`) and all energy, impulse, `Lˢ`-norm,
   positivity, and odd-symmetry conservation laws.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`):
  - Section 1.2, equation `(1.5)` (`\label{1.6}`): `stationary_transport_lambDipole`.
  - Section 1.1 (`(1.1)` / `\label{1.1}`) and Section 1.3 (Definition `1.1` / `\label{def:1.3}`):
    `translatingLambDipole`, `isLpRegularSolution_translating_lambDipole`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric PDE Set
open scoped ENNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Weak stationary transport `(1.5)` (`\label{1.6}`) for the QGSW Lamb dipole -/

private def prodToPlaneEquiv : ℝ × ℝ ≃ᵐ E2 :=
  (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodToPlaneEquiv_apply (p : ℝ × ℝ) :
    prodToPlaneEquiv p = !₂[p.1, p.2] := rfl

private lemma measurePreserving_prodToPlaneEquiv :
    MeasurePreserving prodToPlaneEquiv (volume.prod volume) volume := by
  have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _).symm
      (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).symm
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp h2

private lemma hasDerivAt_half_mul_max_sq (lam s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (lam / 2) * max τ 0 ^ 2) (lam * max s 0) s := by
  rcases lt_trichotomy 0 s with hpos | rfl | hneg
  · have hev : (fun τ : ℝ ↦ (lam / 2) * max τ 0 ^ 2) =ᶠ[𝓝 s] fun τ ↦ (lam / 2) * τ ^ 2 := by
      filter_upwards [eventually_gt_nhds hpos] with τ hτ
      rw [max_eq_left hτ.le]
    have hd : HasDerivAt (fun τ : ℝ ↦ (lam / 2) * τ ^ 2) (lam * max s 0) s := by
      refine (((hasDerivAt_id' s).pow 2).const_mul (lam / 2)).congr_deriv ?_
      rw [max_eq_left hpos.le]; ring
    exact hd.congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    let b : ℝ → ℝ := fun t ↦ |lam / 2| * |t|
    have hb : Tendsto b (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous b := continuous_const.mul continuous_abs
      simpa [b] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    dsimp only [b]
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hm : |max t 0| ≤ |t| := by
      rcases le_or_gt t 0 with hle | hgt
      · simp [max_eq_right hle]
      · simp [max_eq_left hgt.le]
    have hsq : |max t 0 ^ 2| ≤ |t| ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    calc |t|⁻¹ * (|lam / 2| * |max t 0 ^ 2|)
        ≤ |t|⁻¹ * (|lam / 2| * |t| ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) (by positivity)
      _ = |lam / 2| * |t| := by
          have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht
          field_simp [ht0]
  · have hev : (fun τ : ℝ ↦ (lam / 2) * max τ 0 ^ 2) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds hneg] with τ hτ
      simp [max_eq_right hτ.le]
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (lam * max s 0) s := by
      rw [max_eq_right hneg.le, mul_zero]; exact hasDerivAt_const s 0
    exact hd.congr_of_eventuallyEq hev

private lemma setIntegral_upperHalfPlane_stationary_lambDipole {lam W : ℝ} (hlam : 1 < lam)
    (hW : 0 < W) {χ : E2 → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ) :
    ∫ x in upperHalfPlane, lambVorticity lam W x *
      fderiv ℝ χ x (lambVelocity lam W x) = 0 := by
  let Φ : E2 → ℝ := fun x ↦ lambStreamFun lam W x - W * x 1
  have hΦ_cd : ContDiff ℝ 2 Φ :=
    (contDiff_lambStreamFun hlam).sub
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
  have hΦ_diff : Differentiable ℝ Φ := hΦ_cd.differentiable (by norm_num)
  have hχ_cd2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_cast)
  have hdχ_diff : Differentiable ℝ (fderiv ℝ χ) :=
    (hχ_cd2.fderiv_right (by norm_num)).differentiable one_ne_zero
  let G : ℝ → ℝ := fun s ↦ (lam / 2) * max s 0 ^ 2
  have hG_cont : Continuous G :=
    continuous_const.mul ((continuous_id.max continuous_const).pow 2)
  let e₀ : E2 := !₂[1, 0]
  let e₁ : E2 := !₂[0, 1]
  let P : ℝ → ℝ → ℝ := fun a b ↦ G (Φ !₂[a, b]) * (fderiv ℝ χ !₂[a, b] e₁)
  let Q : ℝ → ℝ → ℝ := fun a b ↦ G (Φ !₂[a, b]) * (fderiv ℝ χ !₂[a, b] e₀)
  let dP : ℝ → ℝ → ℝ := fun a b ↦
    (lam * max (Φ !₂[a, b]) 0 * (fderiv ℝ Φ !₂[a, b] e₀)) * (fderiv ℝ χ !₂[a, b] e₁) +
      G (Φ !₂[a, b]) * (fderiv ℝ (fderiv ℝ χ) !₂[a, b] e₀ e₁)
  let dQ : ℝ → ℝ → ℝ := fun a b ↦
    (lam * max (Φ !₂[a, b]) 0 * (fderiv ℝ Φ !₂[a, b] e₁)) * (fderiv ℝ χ !₂[a, b] e₀) +
      G (Φ !₂[a, b]) * (fderiv ℝ (fderiv ℝ χ) !₂[a, b] e₁ e₀)
  have hinj0 : ∀ b s : ℝ, HasDerivAt (fun τ : ℝ ↦ (!₂[τ, b] : E2)) e₀ s := fun b s ↦ by
    have heq : (fun τ : ℝ ↦ (!₂[τ, b] : E2)) = fun τ ↦ !₂[0, b] + τ • e₀ := by
      ext τ i; fin_cases i <;> simp [e₀]
    rw [heq]
    simpa using ((hasDerivAt_id' s).smul_const e₀).const_add !₂[0, b]
  have hinj1 : ∀ a s : ℝ, HasDerivAt (fun τ : ℝ ↦ (!₂[a, τ] : E2)) e₁ s := fun a s ↦ by
    have heq : (fun τ : ℝ ↦ (!₂[a, τ] : E2)) = fun τ ↦ !₂[a, 0] + τ • e₁ := by
      ext τ i; fin_cases i <;> simp [e₁]
    rw [heq]
    simpa using ((hasDerivAt_id' s).smul_const e₁).const_add !₂[a, 0]
  have hdP_at : ∀ a b : ℝ, HasDerivAt (fun τ ↦ P τ b) (dP a b) a := fun a b ↦ by
    have hΦ_line : HasDerivAt (fun τ ↦ Φ !₂[τ, b]) (fderiv ℝ Φ !₂[a, b] e₀) a := by
      have hc := (hΦ_diff !₂[a, b]).hasFDerivAt.comp_hasDerivAt a (hinj0 b a)
      rwa [Function.comp_def] at hc
    have h1 : HasDerivAt (fun τ ↦ G (Φ !₂[τ, b]))
        (lam * max (Φ !₂[a, b]) 0 * (fderiv ℝ Φ !₂[a, b] e₀)) a := by
      have hc := (hasDerivAt_half_mul_max_sq lam (Φ !₂[a, b])).comp a hΦ_line
      rwa [Function.comp_def] at hc
    have h2 : HasDerivAt (fun τ ↦ fderiv ℝ χ !₂[τ, b] e₁)
        (fderiv ℝ (fderiv ℝ χ) !₂[a, b] e₀ e₁) a := by
      have hc1 := ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt (x := fderiv ℝ χ !₂[a, b])).comp
        !₂[a, b] (hdχ_diff !₂[a, b]).hasFDerivAt
      have hc2 := hc1.comp_hasDerivAt a (hinj0 b a)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using hc2
    exact (h1.mul h2).congr_deriv rfl
  have hdQ_at : ∀ a b : ℝ, HasDerivAt (fun τ ↦ Q a τ) (dQ a b) b := fun a b ↦ by
    have hΦ_line : HasDerivAt (fun τ ↦ Φ !₂[a, τ]) (fderiv ℝ Φ !₂[a, b] e₁) b := by
      have hc := (hΦ_diff !₂[a, b]).hasFDerivAt.comp_hasDerivAt b (hinj1 a b)
      rwa [Function.comp_def] at hc
    have h1 : HasDerivAt (fun τ ↦ G (Φ !₂[a, τ]))
        (lam * max (Φ !₂[a, b]) 0 * (fderiv ℝ Φ !₂[a, b] e₁)) b := by
      have hc := (hasDerivAt_half_mul_max_sq lam (Φ !₂[a, b])).comp b hΦ_line
      rwa [Function.comp_def] at hc
    have h2 : HasDerivAt (fun τ ↦ fderiv ℝ χ !₂[a, τ] e₀)
        (fderiv ℝ (fderiv ℝ χ) !₂[a, b] e₁ e₀) b := by
      have hc1 := ((ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt (x := fderiv ℝ χ !₂[a, b])).comp
        !₂[a, b] (hdχ_diff !₂[a, b]).hasFDerivAt
      have hc2 := hc1.comp_hasDerivAt b (hinj1 a b)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using hc2
    exact (h1.mul h2).congr_deriv rfl
  have hcur_eq : ∀ a b : ℝ, dP a b - dQ a b =
      -(lambVorticity lam W !₂[a, b] * fderiv ℝ χ !₂[a, b] (lambVelocity lam W !₂[a, b])) := by
    intro a b
    set z : E2 := !₂[a, b]
    have hsymm : fderiv ℝ (fderiv ℝ χ) z e₀ e₁ = fderiv ℝ (fderiv ℝ χ) z e₁ e₀ :=
      (hχ_cd2.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₀ e₁
    have hvel : lambVelocity lam W z = (fderiv ℝ Φ z e₁) • e₀ - (fderiv ℝ Φ z e₀) • e₁ := by
      have hdΦ : fderiv ℝ Φ z =
          fderiv ℝ (lambStreamFun lam W) z - W • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
        have h1 :=
          ((contDiff_lambStreamFun (W := W) hlam).differentiable (by norm_num) z).hasFDerivAt
        have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)).const_mul W
        exact (h1.sub h2).fderiv
      rw [lambVelocity_apply, qgswVelocity_oddExtendSecond_lambVorticity hlam hW z, hdΦ]
      ext i; fin_cases i <;> simp [e₀, e₁, horizUnit_apply_zero, horizUnit_apply_one]
    rw [hvel, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [dP, dQ]
    rw [hsymm, lambVorticity_def]
    dsimp only [Φ]
    ring
  obtain ⟨R₀, hR₀⟩ := hχ_supp.isCompact.isBounded.subset_ball (0 : E2)
  set R : ℝ := max R₀ (lambRadius lam) + 1
  have hR_pos : 0 < R := by have := lambRadius_pos hlam; positivity
  have hfderiv_χ_zero : ∀ z : E2, R ≤ ‖z‖ → fderiv ℝ χ z = 0 := fun z hz ↦ by
    have hnot : z ∉ tsupport χ := fun hm ↦ by
      have hlt : ‖z‖ < R₀ := by simpa [mem_ball_zero_iff] using hR₀ hm
      linarith [le_max_left R₀ (lambRadius lam)]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_fderiv_subset ℝ hm)
  have hc_pair : Continuous (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : E2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)
  have hdP_cont : Continuous (Function.uncurry dP) := by
    have hc_Φ : Continuous Φ := hΦ_cd.continuous
    have hc_dΦ : Continuous (fderiv ℝ Φ) := hΦ_cd.continuous_fderiv (by norm_num)
    have hc_dχ : Continuous (fderiv ℝ χ) := hχ_cd2.continuous_fderiv (by norm_num)
    have hc_ddχ : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
      (hχ_cd2.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
    dsimp only [Function.uncurry_def, dP]
    refine ((continuous_const.mul ((hc_Φ.comp hc_pair).max continuous_const)).mul
      ((continuous_eval_const e₀).comp (hc_dΦ.comp hc_pair)) |>.mul
      ((continuous_eval_const e₁).comp (hc_dχ.comp hc_pair))).add ?_
    exact (hG_cont.comp (hc_Φ.comp hc_pair)).mul
      ((continuous_eval_const e₁).comp
        ((continuous_eval_const e₀).comp (hc_ddχ.comp hc_pair)))
  have hdQ_cont : Continuous (Function.uncurry dQ) := by
    have hc_Φ : Continuous Φ := hΦ_cd.continuous
    have hc_dΦ : Continuous (fderiv ℝ Φ) := hΦ_cd.continuous_fderiv (by norm_num)
    have hc_dχ : Continuous (fderiv ℝ χ) := hχ_cd2.continuous_fderiv (by norm_num)
    have hc_ddχ : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
      (hχ_cd2.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
    dsimp only [Function.uncurry_def, dQ]
    refine ((continuous_const.mul ((hc_Φ.comp hc_pair).max continuous_const)).mul
      ((continuous_eval_const e₁).comp (hc_dΦ.comp hc_pair)) |>.mul
      ((continuous_eval_const e₀).comp (hc_dχ.comp hc_pair))).add ?_
    exact (hG_cont.comp (hc_Φ.comp hc_pair)).mul
      ((continuous_eval_const e₀).comp
        ((continuous_eval_const e₁).comp (hc_ddχ.comp hc_pair)))
  let μR : Measure (ℝ × ℝ) := (volume.restrict (Icc (-R) R)).prod (volume.restrict (Ioc 0 R))
  have hdP_int : Integrable (Function.uncurry dP) μR := by
    dsimp only [μR]
    rw [Measure.prod_restrict]
    exact hdP_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set (prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hdQ_int : Integrable (Function.uncurry dQ) μR := by
    dsimp only [μR]
    rw [Measure.prod_restrict]
    exact hdQ_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set (prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hP_int : ∫ p : ℝ × ℝ, Function.uncurry dP p ∂μR = 0 := by
    rw [MeasureTheory.integral_prod _ hdP_int]
    have hswap := MeasureTheory.integral_integral_swap hdP_int
    change (∫ x in Icc (-R) R, ∫ y in Ioc 0 R, dP x y) = 0
    rw [hswap]
    refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) fun b _ ↦ ?_).trans
      (by simp)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a ↦ P a b)
      (fun a _ ↦ hdP_at a b)
      ((hdP_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R)
    have hR1 : R ≤ ‖(!₂[R, b] : E2)‖ := by
      have hsq : R ^ 2 ≤ ‖(!₂[R, b] : E2)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; nlinarith [sq_nonneg b]
      nlinarith [norm_nonneg (!₂[R, b] : E2)]
    have hR2 : R ≤ ‖(!₂[-R, b] : E2)‖ := by
      have hsq : R ^ 2 ≤ ‖(!₂[-R, b] : E2)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; nlinarith [sq_nonneg b]
      nlinarith [norm_nonneg (!₂[-R, b] : E2)]
    rw [hftc]
    dsimp only [P]
    rw [hfderiv_χ_zero _ hR1, hfderiv_χ_zero _ hR2]
    simp
  have hQ_int : ∫ p : ℝ × ℝ, Function.uncurry dQ p ∂μR = 0 := by
    rw [MeasureTheory.integral_prod _ hdQ_int]
    refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ)) fun a _ ↦ ?_).trans
      (by simp)
    dsimp only [Function.uncurry_apply_pair]
    rw [← intervalIntegral.integral_of_le hR_pos.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun b ↦ Q a b)
      (fun b _ ↦ hdQ_at a b)
      ((hdQ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 R)
    have hR1 : R ≤ ‖(!₂[a, R] : E2)‖ := by
      have hsq : R ^ 2 ≤ ‖(!₂[a, R] : E2)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; nlinarith [sq_nonneg a]
      nlinarith [norm_nonneg (!₂[a, R] : E2)]
    have hQ0 : Q a 0 = 0 := by
      dsimp only [Q, G, Φ]
      rw [lambStreamFun_boundary_eq_zero lam W (by simp : (!₂[a, 0] : E2) 1 = 0)]
      simp
    rw [hftc, hQ0]
    dsimp only [Q]
    rw [hfderiv_χ_zero _ hR1]
    simp
  let F : E2 → ℝ := fun x ↦ lambVorticity lam W x * fderiv ℝ χ x (lambVelocity lam W x)
  have hrect_zero : ∫ p : ℝ × ℝ, F (prodToPlaneEquiv p) ∂μR = 0 := by
    have hneg : ∫ p : ℝ × ℝ, -(F (prodToPlaneEquiv p)) ∂μR = 0 := by
      have hcongr : (fun p : ℝ × ℝ ↦ -(F (prodToPlaneEquiv p))) =
          fun p ↦ Function.uncurry dP p - Function.uncurry dQ p := by
        ext ⟨a, b⟩; exact (hcur_eq a b).symm
      rw [hcongr, integral_sub hdP_int hdQ_int, hP_int, hQ_int, sub_zero]
    rw [integral_neg, neg_eq_zero] at hneg
    exact hneg
  have hF_supp : ∀ p : ℝ × ℝ, 0 < p.2 → p ∉ Icc (-R) R ×ˢ Ioc 0 R →
      F (prodToPlaneEquiv p) = 0 := fun p hp2 hp_not ↦ by
    have hgt : lambRadius lam ≤ ‖prodToPlaneEquiv p‖ := by
      by_contra! hlt
      apply hp_not
      have hrR : ‖prodToPlaneEquiv p‖ ≤ R := by linarith [le_max_right R₀ (lambRadius lam)]
      have h0 : |p.1| ≤ ‖prodToPlaneEquiv p‖ := by
        simpa [prodToPlaneEquiv_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (prodToPlaneEquiv p) 0
      have h1 : |p.2| ≤ ‖prodToPlaneEquiv p‖ := by
        simpa [prodToPlaneEquiv_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (prodToPlaneEquiv p) 1
      refine ⟨⟨?_, ?_⟩, ⟨hp2, ?_⟩⟩ <;> linarith [abs_le.mp (h0.trans hrR), abs_of_pos hp2]
    dsimp only [F]
    rw [lambVorticity_eq_zero_of_le hlam hW hp2.le hgt, zero_mul]
  rw [← measurePreserving_prodToPlaneEquiv.setIntegral_preimage_emb
    prodToPlaneEquiv.measurableEmbedding F upperHalfPlane]
  have hpre : prodToPlaneEquiv ⁻¹' upperHalfPlane = univ ×ˢ Ioi (0 : ℝ) := by
    ext ⟨a, b⟩; simp [prodToPlaneEquiv_apply, mem_upperHalfPlane_iff]
  rw [hpre]
  have hsub_set : Icc (-R) R ×ˢ Ioc 0 R ⊆ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) :=
    fun p hp ↦ ⟨trivial, hp.2.1⟩
  have hvanish : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), p ∉ Icc (-R) R ×ˢ Ioc 0 R →
      F (prodToPlaneEquiv p) = 0 := fun p hp hnot ↦ hF_supp p hp.2 hnot
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet hsub_set
    (Eventually.of_forall fun p hp ↦ hvanish p hp.1 hp.2),
    ← Measure.prod_restrict]
  exact hrect_zero

/-- **Weak stationary QGSW transport identity** for the Lamb dipole: for every `χ ∈ C_c^∞(ℝ²)`,
`∫_{ℝ²} oddExtendSecond (lambVorticity lam W) x * Dχ(x)(v_L(x) - W e₁) dx = 0`. -/
theorem stationary_transport_lambDipole {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    {χ : E2 → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ) :
    ∫ x : E2, oddExtendSecond (lambVorticity lam W) x *
      fderiv ℝ χ x (qgswVelocity (oddExtendSecond (lambVorticity lam W)) x - W • horizUnit) =
      0 := by
  let G : E2 → ℝ := fun x ↦ oddExtendSecond (lambVorticity lam W) x *
    fderiv ℝ χ x (lambVelocity lam W x)
  have hG_cont : Continuous G := by
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_cast)
    exact (continuous_oddExtendSecond_lambVorticity hlam).mul
      ((hχ1.continuous_fderiv one_ne_zero).clm_apply (continuous_lambVelocity hlam hW))
  have hG_supp : HasCompactSupport G :=
    (hasCompactSupport_oddExtendSecond_lambVorticity hlam hW).mul_right
  have hintG : Integrable G volume := hG_cont.integrable_of_hasCompactSupport hG_supp
  simp_rw [← lambVelocity_apply]
  change ∫ x : E2, G x = 0
  rw [integral_eq_add_upperHalfPlane hintG]
  have hU : (∫ x in upperHalfPlane, G x) =
      ∫ x in upperHalfPlane, lambVorticity lam W x * fderiv ℝ χ x (lambVelocity lam W x) :=
    setIntegral_congr_fun measurableSet_upperHalfPlane fun x hx ↦ by
      dsimp only [G]
      rw [oddExtendSecond_of_pos _ (mem_upperHalfPlane_iff.mp hx)]
  let χR : E2 → ℝ := χ ∘ reflectSecond
  have hχR_cd : ContDiff ℝ (⊤ : ℕ∞) χR := hχ.comp reflectSecond.contDiff
  have hχR_supp : HasCompactSupport χR :=
    hχ_supp.comp_homeomorph reflectSecond.toHomeomorph
  have hvel_ref : ∀ x : E2,
      lambVelocity lam W (reflectSecond x) = reflectSecond (lambVelocity lam W x) := fun x ↦ by
    have hcomp : lambStreamFun lam W ∘ reflectSecond = -(lambStreamFun lam W) := by
      ext y; dsimp only [Function.comp_apply, Pi.neg_apply]
      rw [reflectSecond_def]; exact lambStreamFun_reflect lam W y
    have hpsi_x := ((contDiff_lambStreamFun (W := W) hlam).differentiable (by norm_num)
      (reflectSecond x)).hasFDerivAt
    have hd_comp : fderiv ℝ (lambStreamFun lam W ∘ reflectSecond) x =
        (fderiv ℝ (lambStreamFun lam W) (reflectSecond x)).comp
          reflectSecond.toContinuousLinearMap :=
      (hpsi_x.comp x reflectSecond.hasFDerivAt).fderiv
    have hd_neg : fderiv ℝ (lambStreamFun lam W ∘ reflectSecond) x =
        -fderiv ℝ (lambStreamFun lam W) x := by
      rw [hcomp, fderiv_neg (𝕜 := ℝ)]
    have he0 : reflectSecond (!₂[1, 0] : E2) = !₂[1, 0] := by
      ext i; fin_cases i <;> simp
    have he1 : reflectSecond (!₂[0, 1] : E2) = -(!₂[0, 1] : E2) := by
      ext i; fin_cases i <;> simp
    have hd0 : fderiv ℝ (lambStreamFun lam W) (reflectSecond x) !₂[1, 0] =
        -(fderiv ℝ (lambStreamFun lam W) x !₂[1, 0]) := by
      have h := congr_arg (fun L : E2 →L[ℝ] ℝ ↦ L !₂[1, 0]) (hd_comp.symm.trans hd_neg)
      change fderiv ℝ (lambStreamFun lam W) (reflectSecond x) (reflectSecond !₂[1, 0]) =
        -(fderiv ℝ (lambStreamFun lam W) x !₂[1, 0]) at h
      rwa [he0] at h
    have hd1 : fderiv ℝ (lambStreamFun lam W) (reflectSecond x) !₂[0, 1] =
        fderiv ℝ (lambStreamFun lam W) x !₂[0, 1] := by
      have h := congr_arg (fun L : E2 →L[ℝ] ℝ ↦ L !₂[0, 1]) (hd_comp.symm.trans hd_neg)
      change fderiv ℝ (lambStreamFun lam W) (reflectSecond x) (reflectSecond !₂[0, 1]) =
        -(fderiv ℝ (lambStreamFun lam W) x !₂[0, 1]) at h
      rw [he1, map_neg] at h
      linarith
    rw [lambVelocity_apply, lambVelocity_apply,
      qgswVelocity_oddExtendSecond_lambVorticity hlam hW (reflectSecond x),
      qgswVelocity_oddExtendSecond_lambVorticity hlam hW x, hd0, hd1]
    ext i; fin_cases i <;> simp [horizUnit_apply_zero, horizUnit_apply_one]
  have hL : (∫ x in upperHalfPlane, G (reflectSecond x)) =
      -(∫ x in upperHalfPlane, lambVorticity lam W x * fderiv ℝ χR x (lambVelocity lam W x)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_upperHalfPlane fun x hx ↦ ?_
    dsimp only [G]
    rw [oddExtendSecond_reflectSecond, oddExtendSecond_of_pos _ (mem_upperHalfPlane_iff.mp hx),
      hvel_ref x]
    have hχ_diff : DifferentiableAt ℝ χ (reflectSecond x) :=
      (hχ.of_le (by norm_cast)).differentiable one_ne_zero _
    have hdχR : fderiv ℝ χR x (lambVelocity lam W x) =
        fderiv ℝ χ (reflectSecond x) (reflectSecond (lambVelocity lam W x)) := by
      have hc := (hχ_diff.hasFDerivAt.comp x reflectSecond.hasFDerivAt).fderiv
      exact congr_arg (fun L : E2 →L[ℝ] ℝ ↦ L (lambVelocity lam W x)) hc
    rw [hdχR]
    ring
  rw [hU, hL, setIntegral_upperHalfPlane_stationary_lambDipole hlam hW hχ hχ_supp,
    setIntegral_upperHalfPlane_stationary_lambDipole hlam hW hχR_cd hχR_supp]
  simp

/-! ### 2. Translating Lamb dipole as an `Lᵖ`-regular solution (`Definition 1.1`) -/

/-- Translating QGSW Lamb dipole `q(t, x) = oddExtendSecond (lambVorticity lam W) (x - W t e₁)`
travelling horizontally at constant speed `W`. -/
def translatingLambDipole (lam W : ℝ) (t : ℝ) (x : E2) : ℝ :=
  oddExtendSecond (lambVorticity lam W) (x - (W * t) • horizUnit)

/-- Unapplied formula for `translatingLambDipole`. -/
theorem translatingLambDipole_def (lam W : ℝ) :
    translatingLambDipole lam W =
      fun t x ↦ oddExtendSecond (lambVorticity lam W) (x - (W * t) • horizUnit) := by rfl

@[simp, grind =]
theorem translatingLambDipole_apply (lam W : ℝ) (t : ℝ) (x : E2) :
    translatingLambDipole lam W t x =
      oddExtendSecond (lambVorticity lam W) (x - (W * t) • horizUnit) := by rfl

/-- For `1 < lam`, `0 < W`, and `1 ≤ p`, `translatingLambDipole lam W` satisfies
`IsLpRegularSolution p (oddExtendSecond (lambVorticity lam W))`. -/
theorem isLpRegularSolution_translating_lambDipole {lam W p : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    (hp : 1 ≤ p) :
    IsLpRegularSolution p (oddExtendSecond (lambVorticity lam W))
      (translatingLambDipole lam W) := by
  set q₀ := oddExtendSecond (lambVorticity lam W)
  have hq_cont : Continuous q₀ := continuous_oddExtendSecond_lambVorticity hlam
  have hq_supp : HasCompactSupport q₀ := hasCompactSupport_oddExtendSecond_lambVorticity hlam hW
  have hq_int : Integrable q₀ volume := hq_cont.integrable_of_hasCompactSupport hq_supp
  obtain ⟨Mq, hMq⟩ := hq_supp.exists_bound_of_continuous hq_cont
  have hq_lp : ∀ r : ℝ≥0∞, MemLp q₀ r volume := fun r ↦
    hq_supp.memLp_of_bound hq_cont.aestronglyMeasurable Mq (Eventually.of_forall hMq)
  have hshift_mp : ∀ t : ℝ, MeasurePreserving (fun x : E2 ↦ x - (W * t) • horizUnit)
      volume volume := fun t ↦ measurePreserving_sub_right volume ((W * t) • horizUnit)
  have heLp_eq : ∀ (r : ℝ≥0∞) (t : ℝ),
      eLpNorm (translatingLambDipole lam W t) r volume = eLpNorm q₀ r volume := fun r t ↦ by
    rw [translatingLambDipole_def]
    exact eLpNorm_comp_measurePreserving hq_cont.aestronglyMeasurable (hshift_mp t)
  have hvel_shift : ∀ (t : ℝ) (x : E2),
      qgswVelocity (translatingLambDipole lam W t) x =
        qgswVelocity q₀ (x - (W * t) • horizUnit) := fun t x ↦ by
    rw [qgswVelocity_apply, qgswVelocity_apply]
    have hsub := integral_sub_right_eq_self (μ := volume)
      (fun z : E2 ↦ q₀ z • qgswVelocityKernel (x - (W * t) • horizUnit - z))
      ((W * t) • horizUnit)
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [translatingLambDipole_apply]
    congr 2
    abel
  have hstream_shift : ∀ (t : ℝ) (x : E2),
      besselStreamWhole (translatingLambDipole lam W t) x =
        besselStreamWhole q₀ (x - (W * t) • horizUnit) := fun t x ↦ by
    rw [besselStreamWhole_apply, besselStreamWhole_apply]
    have hsub := integral_sub_right_eq_self (μ := volume)
      (fun z : E2 ↦ besselFundamental2D (x - (W * t) • horizUnit - z) * q₀ z)
      ((W * t) • horizUnit)
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [translatingLambDipole_apply]
    congr 2
    abel
  rw [isLpRegularSolution_iff]
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcont_unc : Continuous (Function.uncurry (translatingLambDipole lam W)) := by
      have heq : Function.uncurry (translatingLambDipole lam W) =
          fun z : ℝ × E2 ↦ q₀ (z.2 - (W * z.1) • horizUnit) := by
        ext ⟨t, x⟩; rfl
      rw [heq]
      exact hq_cont.comp (continuous_snd.sub
        ((continuous_const.mul continuous_fst).smul continuous_const))
    exact hcont_unc.aestronglyMeasurable
  · exact Eventually.of_forall fun x ↦ by simp [q₀]
  · intro t _
    exact ⟨(hq_lp 1).comp_measurePreserving (hshift_mp t),
      (hq_lp (ENNReal.ofReal p)).comp_measurePreserving (hshift_mp t)⟩
  · intro T _
    refine ⟨max (eLpNorm q₀ 1 volume) (eLpNorm q₀ (ENNReal.ofReal p) volume), ?_, fun t _ ↦ ?_⟩
    · exact max_lt (hq_lp 1).eLpNorm_lt_top (hq_lp (ENNReal.ofReal p)).eLpNorm_lt_top |>.ne
    · rw [heLp_eq 1 t, heLp_eq (ENNReal.ofReal p) t]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
  · intro φ hφ hφ_supp
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_cast)
    have hφ_diff : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
    let ψ : ℝ → E2 → ℝ := fun t y ↦ φ (t, y + (W * t) • horizUnit)
    let dψ : ℝ → E2 → ℝ := fun t y ↦
      fderiv ℝ φ (t, y + (W * t) • horizUnit) (1, W • horizUnit)
    have hdψ_at : ∀ (t : ℝ) (y : E2), HasDerivAt (fun s ↦ ψ s y) (dψ t y) t := fun t y ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ (s, y + (W * s) • horizUnit)) (1, W • horizUnit) t := by
        refine (hasDerivAt_id' t).prodMk ?_
        have h1 : HasDerivAt (fun s : ℝ ↦ W * s) W t := by
          simpa using (hasDerivAt_id' t).const_mul W
        simpa using (h1.smul_const horizUnit).const_add y
      exact (hφ_diff (t, y + (W * t) • horizUnit)).hasFDerivAt.comp_hasDerivAt t hpath
    have hslice_eq : ∀ t : ℝ,
        (∫ x : E2, translatingLambDipole lam W t x *
          (deriv (fun s : ℝ ↦ φ (s, x)) t +
            fderiv ℝ (fun y : E2 ↦ φ (t, y)) x
              (qgswVelocity (translatingLambDipole lam W t) x))) =
        ∫ y : E2, q₀ y * dψ t y := fun t ↦ by
      have hsub := integral_add_right_eq_self (μ := volume)
        (fun y : E2 ↦ translatingLambDipole lam W t y *
          (deriv (fun s : ℝ ↦ φ (s, y)) t +
            fderiv ℝ (fun z : E2 ↦ φ (t, z)) y (qgswVelocity (translatingLambDipole lam W t) y)))
        ((W * t) • horizUnit)
      rw [← hsub]
      let χt : E2 → ℝ := fun y ↦ φ (t, y + (W * t) • horizUnit)
      have hχt_cd : ContDiff ℝ (⊤ : ℕ∞) χt :=
        hφ.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const))
      have hχt_supp : HasCompactSupport χt := by
        obtain ⟨Rφ, hRφ⟩ := hφ_supp.isCompact.isBounded.subset_ball (0 : ℝ × E2)
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : E2) (Rφ + |W * t|)) fun y hy ↦ ?_
        rw [Function.mem_support] at hy
        rw [mem_closedBall, dist_zero_right]
        by_contra! hgt
        apply hy
        have hnot : (t, y + (W * t) • horizUnit) ∉ tsupport φ := fun hm ↦ by
          have hb : ‖(t, y + (W * t) • horizUnit)‖ < Rφ := by
            simpa [mem_ball_zero_iff] using hRφ hm
          have hy_le : ‖y‖ - |W * t| ≤ ‖y + (W * t) • horizUnit‖ := by
            have htri := norm_sub_le (y + (W * t) • horizUnit) ((W * t) • horizUnit)
            rw [add_sub_cancel_right, norm_smul, norm_horizUnit, mul_one, Real.norm_eq_abs] at htri
            linarith
          have hp_le : ‖y + (W * t) • horizUnit‖ ≤ ‖(t, y + (W * t) • horizUnit)‖ :=
            le_max_right _ _
          linarith
        dsimp only [χt]
        exact image_eq_zero_of_notMem_tsupport hnot
      have hstat := stationary_transport_lambDipole hlam hW hχt_cd hχt_supp
      have hpoint : ∀ y : E2,
          translatingLambDipole lam W t (y + (W * t) • horizUnit) *
            (deriv (fun s : ℝ ↦ φ (s, y + (W * t) • horizUnit)) t +
              fderiv ℝ (fun z : E2 ↦ φ (t, z)) (y + (W * t) • horizUnit)
                (qgswVelocity (translatingLambDipole lam W t) (y + (W * t) • horizUnit))) =
          q₀ y * dψ t y + q₀ y * fderiv ℝ χt y (qgswVelocity q₀ y - W • horizUnit) := fun y ↦ by
        set x : E2 := y + (W * t) • horizUnit
        have hx_sub : x - (W * t) • horizUnit = y := add_sub_cancel_right y _
        rw [translatingLambDipole_apply, hvel_shift t x, hx_sub]
        have hdt : deriv (fun s : ℝ ↦ φ (s, x)) t = fderiv ℝ φ (t, x) (1, 0) :=
          ((hφ_diff (t, x)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv
        have hdx : ∀ v : E2, fderiv ℝ (fun z : E2 ↦ φ (t, z)) x v = fderiv ℝ φ (t, x) (0, v) := by
          intro v
          have hc' : HasFDerivAt (fun z : E2 ↦ (t, z))
              ((0 : E2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E2)) x :=
            (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
          exact congr_arg (fun L : E2 →L[ℝ] ℝ ↦ L v)
            ((hφ_diff (t, x)).hasFDerivAt.comp x hc').fderiv
        have hdχt : ∀ v : E2, fderiv ℝ χt y v = fderiv ℝ φ (t, x) (0, v) := fun v ↦ by
          have hsh : HasFDerivAt (fun z : E2 ↦ (t, z + (W * t) • horizUnit))
              ((0 : E2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E2)) y :=
            (hasFDerivAt_const t y).prodMk ((hasFDerivAt_id y).add_const _)
          exact congr_arg (fun L : E2 →L[ℝ] ℝ ↦ L v)
            ((hφ_diff (t, x)).hasFDerivAt.comp y hsh).fderiv
        rw [hdt, hdx, hdχt]
        dsimp only [dψ]
        have hdecomp : ((1 : ℝ), W • horizUnit) = (1, (0 : E2)) + (0, W • horizUnit) := by simp
        have hvdecomp : ((0 : ℝ), qgswVelocity q₀ y) =
            (0, W • horizUnit) + (0, qgswVelocity q₀ y - W • horizUnit) := by simp
        rw [hdecomp, hvdecomp, map_add, map_add]
        ring
      simp_rw [hpoint]
      have hint1 : Integrable (fun y : E2 ↦ q₀ y * dψ t y) volume := by
        have hc : Continuous (fun y : E2 ↦ dψ t y) :=
          (continuous_eval_const (1, W • horizUnit)).comp
            ((hφ1.continuous_fderiv one_ne_zero).comp
              (continuous_const.prodMk (continuous_id.add continuous_const)))
        exact (hq_cont.mul hc).integrable_of_hasCompactSupport hq_supp.mul_right
      have hint2 : Integrable
          (fun y : E2 ↦ q₀ y * fderiv ℝ χt y (qgswVelocity q₀ y - W • horizUnit)) volume := by
        have hc_v : Continuous (fun y : E2 ↦ qgswVelocity q₀ y - W • horizUnit) := by
          rw [← lambVelocity_def]; exact continuous_lambVelocity hlam hW
        have hc : Continuous
            (fun y : E2 ↦ q₀ y * fderiv ℝ χt y (qgswVelocity q₀ y - W • horizUnit)) :=
          hq_cont.mul (((hχt_cd.of_le (by norm_cast)).continuous_fderiv
            one_ne_zero).clm_apply hc_v)
        exact hc.integrable_of_hasCompactSupport (hq_supp.mul_right)
      rw [integral_add hint1 hint2, hstat, add_zero]
    obtain ⟨Rφ, hRφ⟩ := hφ_supp.isCompact.isBounded.subset_ball (0 : ℝ × E2)
    set T : ℝ := max Rφ 0 + 1
    have hT_pos : 0 < T := by positivity
    have hdψ_zero_ge : ∀ t ≥ T, ∀ y : E2, dψ t y = 0 ∧ ψ t y = 0 := fun t ht y ↦ by
      have hnot : (t, y + (W * t) • horizUnit) ∉ tsupport φ := fun hm ↦ by
        have hb : ‖(t, y + (W * t) • horizUnit)‖ < Rφ := by
          simpa [mem_ball_zero_iff] using hRφ hm
        have ht_le : |t| ≤ ‖(t, y + (W * t) • horizUnit)‖ := by
          simp [Real.norm_eq_abs]
        linarith [le_max_left Rφ 0, le_abs_self t]
      refine ⟨?_, ?_⟩
      · have hf0 : fderiv ℝ φ (t, y + (W * t) • horizUnit) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_fderiv_subset ℝ hm)
        simp [dψ, hf0]
      · dsimp only [ψ]
        exact image_eq_zero_of_notMem_tsupport hnot
    have hIci_eq : (∫ t in Ici (0 : ℝ), ∫ x : E2, translatingLambDipole lam W t x *
          (deriv (fun s : ℝ ↦ φ (s, x)) t +
            fderiv ℝ (fun y : E2 ↦ φ (t, y)) x
              (qgswVelocity (translatingLambDipole lam W t) x))) =
        ∫ t in Icc 0 T, ∫ y : E2, q₀ y * dψ t y := by
      rw [setIntegral_congr_fun measurableSet_Ici fun t _ ↦ hslice_eq t]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        measurableSet_Ici.nullMeasurableSet Icc_subset_Ici_self ?_
      refine Eventually.of_forall fun t ht ↦ ?_
      have htT : T < t := by
        by_contra! hle; exact ht.2 ⟨ht.1, hle⟩
      simp_rw [(hdψ_zero_ge t htT.le _).1, mul_zero, integral_zero]
    rw [hIci_eq]
    have hdψ_cont : Continuous (Function.uncurry dψ) :=
      (continuous_eval_const (1, W • horizUnit)).comp
        ((hφ1.continuous_fderiv one_ne_zero).comp
          (continuous_fst.prodMk
            (continuous_snd.add ((continuous_const.mul continuous_fst).smul continuous_const))))
    obtain ⟨Md, hMd⟩ := (HasCompactSupport.fderiv ℝ hφ_supp).exists_bound_of_continuous
      (hφ1.continuous_fderiv one_ne_zero)
    have hprod_int : Integrable (Function.uncurry (fun t y ↦ q₀ y * dψ t y))
        ((volume.restrict (Icc 0 T)).prod volume) := by
      have hm : AEStronglyMeasurable (Function.uncurry (fun t y ↦ q₀ y * dψ t y))
          ((volume.restrict (Icc 0 T)).prod volume) :=
        ((hq_cont.comp continuous_snd).mul hdψ_cont).aestronglyMeasurable
      have hdom : Integrable (fun z : ℝ × E2 ↦ (Md * ‖((1 : ℝ), W • horizUnit)‖) * ‖q₀ z.2‖)
          ((volume.restrict (Icc 0 T)).prod volume) := by
        have h1 : IntegrableOn (fun _ : ℝ ↦ Md * ‖((1 : ℝ), W • horizUnit)‖) (Icc 0 T) volume :=
          integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
        exact h1.mul_prod hq_int.norm
      refine hdom.mono' hm (Eventually.of_forall fun ⟨t₀, y₀⟩ ↦ ?_)
      rw [Function.uncurry_apply_pair, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖dψ t₀ y₀‖
          ≤ ‖fderiv ℝ φ (t₀, y₀ + (W * t₀) • horizUnit)‖ * ‖((1 : ℝ), W • horizUnit)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Md * ‖((1 : ℝ), W • horizUnit)‖ :=
            mul_le_mul_of_nonneg_right (hMd _) (norm_nonneg _)
    have hswap := MeasureTheory.integral_integral_swap hprod_int
    change (∫ t in Icc 0 T, ∫ y : E2, q₀ y * dψ t y) + _ = 0
    rw [hswap]
    have hftc_y : ∀ y : E2, (∫ t in Icc 0 T, q₀ y * dψ t y) = -(q₀ y * φ (0, y)) := fun y ↦ by
      rw [integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT_pos.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ ψ t y)
        (fun t _ ↦ hdψ_at t y)
        ((hdψ_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T)
      rw [hftc, (hdψ_zero_ge T le_rfl y).2]
      dsimp only [ψ]
      simp
    simp_rw [hftc_y, integral_neg]
    ring
  · intro t _
    rw [kineticEnergyWhole_def, kineticEnergyWhole_def]
    congr 1
    have hsub := integral_sub_right_eq_self (μ := volume)
      (fun z : E2 ↦ q₀ z * besselStreamWhole q₀ z) ((W * t) • horizUnit)
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [translatingLambDipole_apply, hstream_shift t x]
  · intro hint_imp t _
    have heq_imp : (fun x : E2 ↦ x 1 * translatingLambDipole lam W t x) =
        (fun y : E2 ↦ y 1 * q₀ y) ∘ (fun x : E2 ↦ x - (W * t) • horizUnit) := by
      ext x; simp [translatingLambDipole_apply, q₀]
    refine ⟨?_, ?_⟩
    · rw [heq_imp]; exact (hshift_mp t).integrable_comp_of_integrable hint_imp
    · rw [impulseWhole_def, impulseWhole_def, heq_imp]
      exact integral_sub_right_eq_self (μ := volume)
        (fun y : E2 ↦ y 1 * q₀ y) ((W * t) • horizUnit)
  · intro s _ t _
    exact heLp_eq (ENNReal.ofReal s) t
  · rintro ⟨hnn, hodd⟩ t _
    refine ⟨?_, ?_⟩
    · have hmpU := measurePreserving_add_horizUnit_upperHalfPlane (-(W * t))
      have hae := hmpU.quasiMeasurePreserving.ae hnn
      exact hae.mono fun x hx ↦ by simpa [translatingLambDipole_apply, neg_smul, sub_eq_add_neg]
        using hx
    · have hae := (hshift_mp t).quasiMeasurePreserving.ae hodd
      refine hae.mono fun x hx ↦ ?_
      have href : reflectSecond x - (W * t) • horizUnit =
          reflectSecond (x - (W * t) • horizUnit) := by
        ext i; fin_cases i <;> simp
      rw [translatingLambDipole_apply, translatingLambDipole_apply, href]
      exact hx

end Papers.arxiv_2206_02174

end
