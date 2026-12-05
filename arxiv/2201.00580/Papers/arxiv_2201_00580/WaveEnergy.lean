module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, G. El Guermai, L. Maniar, W.
   Zouhair, "Identification of source terms in wave equation with dynamic boundary conditions",
   arXiv:2201.00580, https://arxiv.org/abs/2201.00580, DOI: https://doi.org/10.1002/mma.8556.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00580.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wave Energy Identities and Symplectic Green's Formula for Mild Solutions

Establishes the rigorous mild-solution versions of the wave semi-energy identity (`\eqref{equ3.14}`
and conservation for the homogeneous adjoint group `\eqref{equ3.23}`) and the symplectic Green's
pairing between forward inhomogeneous mild solutions and backward homogeneous adjoint trajectories
(`\eqref{eq3.10}`–`\eqref{eq3.12}`, `\eqref{eq4.2}`–`\eqref{eq4.6}`), proved first for classical
`C¹` forcing and `D(𝒜)` initial data via `PazyClassical` and extended to all `W ∈ 𝕃²_T` and
`Y₀, Φ₀ ∈ ℋ_{en}` by `smoothTensorSubmodule` and `aDomain` density.

## Main declarations

* `Papers.arxiv_2201_00580.waveSemiEnergy`: half-energy
  `½ (‖u_x‖²_{L²(0, l)} + ‖v‖²_{𝕃²})`.
* `Papers.arxiv_2201_00580.waveSemiEnergy_waveMildState`: exact energy balance for mild
  solutions with arbitrary forcing `W ∈ 𝕃²_T`.
* `Papers.arxiv_2201_00580.waveSemiEnergy_waveGroup`: energy conservation along
  `(e^{t𝒜})_{t ∈ ℝ}`.
* `Papers.arxiv_2201_00580.symplecticPairing`: symplectic pairing
  `⟪v₁, ι u₂⟫_{𝕃²} - ⟪ι u₁, v₂⟫_{𝕃²}`.
* `Papers.arxiv_2201_00580.symplecticPairing_waveMildState`: Green's duality identity for
  arbitrary mild trajectories and adjoint waves.

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec3`–`sec4`, L220–L286,
  L370–L386, L488–L531): energy identities `\eqref{equ3.14}`, `\eqref{equ3.26}` and IBP duality
  identities in Lemmas `2prop2.6`, `lemma3.2`, `2lem2.8`, and `monlem`.

## Formalization Notes

* The paper writes formal second-order integrations by parts directly on mild solutions; here those
  identities are rigorously proved for `C¹` forcing + `D(𝒜)` data and extended by density.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_00580

open TauCeti TauCeti.Semigroups SemigroupTheory

/-- `waveMildState` agrees pointwise with the Duhamel formula
`(waveGroup hl).toSemigroup.duhamel`. -/
theorem waveMildState_eq_duhamel {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (f : ℝ → HEn hl)
    (t : ℝ) : waveMildState hl Y₀ f t = (waveGroup hl).toSemigroup.duhamel f Y₀ t := by
  rw [waveMildState_eq_bivpMildSolution, BoundaryControlOperator.bivpMildSolution_apply,
    StronglyContinuousSemigroup.duhamel_apply]
  simp [waveBCO_S, waveBCO_D₀, waveBCO_opD₀]

/-! ### 1. Wave semi-energy and basic bounds -/

/-- Wave half-energy `ℒ²(U) = ½ (‖u_x‖²_{L²(0, l)} + ‖v‖²_{𝕃²}) = ½ (‖U‖²_{ℋ_{en}} - ‖ι u‖²_{𝕃²})`
for `U = (u, v) ∈ ℋ_{en}`. -/
def waveSemiEnergy {l : ℝ} {hl : 0 < l} (U : HEn hl) : ℝ :=
  (1 / 2 : ℝ) * (‖U‖ ^ 2 - ‖h1ToL2L hl (hEnFst U)‖ ^ 2)

theorem waveSemiEnergy_def {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    waveSemiEnergy U = (1 / 2 : ℝ) * (‖U‖ ^ 2 - ‖h1ToL2L hl (hEnFst U)‖ ^ 2) := by
  rw [waveSemiEnergy]

/-- Exact gradient-plus-velocity expansion `waveSemiEnergy (u, v) = ½ (‖u_x‖² + ‖v‖²)`. -/
theorem waveSemiEnergy_eq {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    waveSemiEnergy U =
      (1 / 2 : ℝ) * (‖W1p.gradient (h1ToW1pL hl (hEnFst U))‖ ^ 2 + ‖hEnSnd U‖ ^ 2) := by
  rw [waveSemiEnergy_def, hEn_norm_sq_eq, h1Space_norm_sq_eq hl (hEnFst U),
    l2Space_norm_sq_eq (h1ToL2L hl (hEnFst U)), l2Bulk_h1ToL2L, l2Left_h1ToL2L, l2Right_h1ToL2L]
  ring

theorem waveSemiEnergy_nonneg {l : ℝ} {hl : 0 < l} (U : HEn hl) : 0 ≤ waveSemiEnergy U := by
  rw [waveSemiEnergy_eq]
  positivity

theorem norm_gradient_hEnFst_sq_le_two_mul_waveSemiEnergy {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    ‖W1p.gradient (h1ToW1pL hl (hEnFst U))‖ ^ 2 ≤ 2 * waveSemiEnergy U := by
  rw [waveSemiEnergy_eq]
  linarith [sq_nonneg ‖hEnSnd U‖]

theorem norm_hEnSnd_sq_le_two_mul_waveSemiEnergy {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    ‖hEnSnd U‖ ^ 2 ≤ 2 * waveSemiEnergy U := by
  rw [waveSemiEnergy_eq]
  linarith [sq_nonneg ‖W1p.gradient (h1ToW1pL hl (hEnFst U))‖]

theorem norm_l2Bulk_hEnSnd_sq_le {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    ‖l2Bulk (hEnSnd U)‖ ^ 2 ≤ 2 * waveSemiEnergy U := by
  have h := norm_hEnSnd_sq_le_two_mul_waveSemiEnergy U
  rw [l2Space_norm_sq_eq] at h
  linarith [sq_nonneg (l2Left (hEnSnd U)), sq_nonneg (l2Right (hEnSnd U))]

theorem l2Left_hEnSnd_sq_le {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    (l2Left (hEnSnd U)) ^ 2 ≤ 2 * waveSemiEnergy U := by
  have h := norm_hEnSnd_sq_le_two_mul_waveSemiEnergy U
  rw [l2Space_norm_sq_eq] at h
  linarith [sq_nonneg ‖l2Bulk (hEnSnd U)‖, sq_nonneg (l2Right (hEnSnd U))]

theorem l2Right_hEnSnd_sq_le {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    (l2Right (hEnSnd U)) ^ 2 ≤ 2 * waveSemiEnergy U := by
  have h := norm_hEnSnd_sq_le_two_mul_waveSemiEnergy U
  rw [l2Space_norm_sq_eq] at h
  linarith [sq_nonneg ‖l2Bulk (hEnSnd U)‖, sq_nonneg (l2Left (hEnSnd U))]

theorem continuous_waveSemiEnergy {l : ℝ} (hl : 0 < l) :
    Continuous (waveSemiEnergy (hl := hl)) := by
  refine continuous_const.mul ?_
  have h1 : Continuous fun U : HEn hl ↦ ‖U‖ ^ 2 :=
    by simpa only [Function.comp_def] using (continuous_pow 2).comp continuous_norm
  have h2 : Continuous fun U : HEn hl ↦ ‖h1ToL2L hl (hEnFst U)‖ ^ 2 := by
    have hL : Continuous fun U : HEn hl ↦ ((h1ToL2L hl).comp (hEnFstL hl)) U :=
      ((h1ToL2L hl).comp (hEnFstL hl)).continuous
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, hEnFstL_apply] using
      (continuous_pow 2).comp hL.norm
  simpa only [Function.comp_def] using continuous_sub.comp (h1.prodMk h2)

/-! ### 2. Symplectic pairing on `ℋ_{en}` -/

/-- Symplectic pairing `ω((u₁, v₁), (u₂, v₂)) = ⟪v₁, ι u₂⟫_{𝕃²} - ⟪ι u₁, v₂⟫_{𝕃²}` on `ℋ_{en}`. -/
def symplecticPairing {l : ℝ} {hl : 0 < l} (Φ Z : HEn hl) : ℝ :=
  ⟪hEnSnd Φ, h1ToL2L hl (hEnFst Z)⟫_ℝ - ⟪h1ToL2L hl (hEnFst Φ), hEnSnd Z⟫_ℝ

theorem symplecticPairing_def {l : ℝ} {hl : 0 < l} (Φ Z : HEn hl) :
    symplecticPairing Φ Z =
      ⟪hEnSnd Φ, h1ToL2L hl (hEnFst Z)⟫_ℝ - ⟪h1ToL2L hl (hEnFst Φ), hEnSnd Z⟫_ℝ := by
  rw [symplecticPairing]

theorem continuous_symplecticPairing {l : ℝ} (hl : 0 < l) :
    Continuous fun p : HEn hl × HEn hl ↦ symplecticPairing p.1 p.2 := by
  have h1 : Continuous fun p : HEn hl × HEn hl ↦
      ⟪hEnSndL hl p.1, h1ToL2L hl (hEnFstL hl p.2)⟫_ℝ :=
    ((hEnSndL hl).continuous.comp continuous_fst).inner
      ((h1ToL2L hl).continuous.comp ((hEnFstL hl).continuous.comp continuous_snd))
  have h2 : Continuous fun p : HEn hl × HEn hl ↦
      ⟪h1ToL2L hl (hEnFstL hl p.1), hEnSndL hl p.2⟫_ℝ :=
    ((h1ToL2L hl).continuous.comp ((hEnFstL hl).continuous.comp continuous_fst)).inner
      ((hEnSndL hl).continuous.comp continuous_snd)
  simpa only [Function.comp_def, symplecticPairing, hEnSndL_apply, hEnFstL_apply] using
    continuous_sub.comp (h1.prodMk h2)

private lemma tendsto_symplecticPairing {l : ℝ} (hl : 0 < l)
    {Φₙ : ℕ → HEn hl} {Φ : HEn hl} (hΦ : Tendsto Φₙ atTop (𝓝 Φ))
    {Yₙ : ℕ → HEn hl} {Y : HEn hl} (hY : Tendsto Yₙ atTop (𝓝 Y)) :
    Tendsto (fun n ↦ symplecticPairing (Φₙ n) (Yₙ n)) atTop
      (𝓝 (symplecticPairing Φ Y)) := by
  have h1 : Tendsto (fun n ↦ hEnSndL hl (Φₙ n)) atTop (𝓝 (hEnSndL hl Φ)) :=
    ((hEnSndL hl).continuous.tendsto Φ).comp hΦ
  have h2 : Tendsto (fun n ↦ ((h1ToL2L hl).comp (hEnFstL hl)) (Yₙ n)) atTop
      (𝓝 (((h1ToL2L hl).comp (hEnFstL hl)) Y)) :=
    (((h1ToL2L hl).comp (hEnFstL hl)).continuous.tendsto Y).comp hY
  have h3 : Tendsto (fun n ↦ ((h1ToL2L hl).comp (hEnFstL hl)) (Φₙ n)) atTop
      (𝓝 (((h1ToL2L hl).comp (hEnFstL hl)) Φ)) :=
    (((h1ToL2L hl).comp (hEnFstL hl)).continuous.tendsto Φ).comp hΦ
  have h4 : Tendsto (fun n ↦ hEnSndL hl (Yₙ n)) atTop (𝓝 (hEnSndL hl Y)) :=
    ((hEnSndL hl).continuous.tendsto Y).comp hY
  simpa only [symplecticPairing_def, hEnSndL_apply, ContinuousLinearMap.comp_apply,
    hEnFstL_apply] using (h1.inner h2).sub (h3.inner h4)

/-! ### 3. Density and approximation helpers -/

private lemma exists_seq_tendsto_of_dense {E : Type*} [NormedAddCommGroup E]
    {s : Set E} (hs : Dense s) (x : E) :
    ∃ u : ℕ → E, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 x) := by
  choose u hu using fun n : ℕ ↦ Metric.dense_iff.mp hs x (1 / (n + 1 : ℝ)) (by positivity)
  refine ⟨u, fun n ↦ (hu n).2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hu n).1.trans ?_⟩
  calc 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    _ < ε := hN

private lemma integrableOn_inner_forceL2_of_continuousOn {T l : ℝ} (_ : 0 ≤ T)
    (W : L2TSpace T l) {g : ℝ → L2Space l} (hg : ContinuousOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun τ ↦ ⟪forceL2 W τ, g τ⟫_ℝ) (Ioc 0 t) volume := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hf : IntegrableOn (forceL2 W) (Ioc 0 t) volume :=
    (integrableOn_Ioc_forceL2 W).mono_set (Ioc_subset_Ioc_right ht.2)
  have hg_cont_t : ContinuousOn g (Ioc 0 t) :=
    hg.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)) :=
    hg_cont_t.aestronglyMeasurable measurableSet_Ioc
  refine (hf.norm.const_mul (max B 0)).mono' (hf.aestronglyMeasurable.inner hg_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
  rw [Real.norm_eq_abs, mul_comm (max B 0) _]
  exact (abs_real_inner_le_norm (forceL2 W τ) (g τ)).trans
    (mul_le_mul_of_nonneg_left ((hB τ hτT).trans (le_max_left _ _)) (norm_nonneg _))

private lemma tendsto_integral_inner_forceL2 {T l : ℝ} (hT : 0 ≤ T)
    {Wₙ : ℕ → L2TSpace T l} {W : L2TSpace T l} (hW : Tendsto Wₙ atTop (𝓝 W))
    {gₙ : ℕ → ℝ → L2Space l} {g : ℝ → L2Space l}
    (hgₙ : ∀ n, ContinuousOn (gₙ n) (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ τ ∈ Icc 0 T, ‖gₙ n τ - g τ‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n ↦ ∫ τ in Ioc 0 t, ⟪forceL2 (Wₙ n) τ, gₙ n τ⟫_ℝ) atTop
      (𝓝 (∫ τ in Ioc 0 t, ⟪forceL2 W τ, g τ⟫_ℝ)) := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨N₁, hN₁⟩ := hunif 1 zero_lt_one
  let C : ℝ := max (max B₀ 0 + 1)
    (Finset.sup' (Finset.range (N₁ + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩ fun k ↦
      max (sSup ((fun τ ↦ ‖gₙ k τ‖) '' Icc 0 T)) 0)
  have hC0 : 0 ≤ C := (le_max_left _ _).trans' (by positivity)
  have hgₙ_bd : ∀ n, ∀ τ ∈ Icc 0 T, ‖gₙ n τ‖ ≤ C := fun n τ hτ ↦ by
    by_cases hn : n < N₁
    · obtain ⟨Bk, hBk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgₙ n)
      have hτ_le : ‖gₙ n τ‖ ≤ sSup ((fun s ↦ ‖gₙ n s‖) '' Icc 0 T) :=
        le_csSup ⟨Bk, by rintro _ ⟨s, hs, rfl⟩; exact hBk s hs⟩ ⟨τ, hτ, rfl⟩
      have hmem : n ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (by omega)
      exact hτ_le.trans ((le_max_left _ _).trans
        ((Finset.le_sup' (fun k ↦ max (sSup ((fun s ↦ ‖gₙ k s‖) '' Icc 0 T)) 0) hmem).trans
          (le_max_right _ _)))
    · have h1 := hN₁ n (Nat.le_of_not_lt hn) τ hτ
      have h0 := hB₀ τ hτ
      have htr : ‖gₙ n τ‖ ≤ ‖g τ‖ + ‖gₙ n τ - g τ‖ := by
        simpa only [add_sub_cancel] using norm_add_le (g τ) (gₙ n τ - g τ)
      linarith [le_max_left B₀ 0, le_max_left (max B₀ 0 + 1)
        (Finset.sup' (Finset.range (N₁ + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩ fun k ↦
          max (sSup ((fun τ ↦ ‖gₙ k τ‖) '' Icc 0 T)) 0)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (C + 1) * Real.sqrt T + Real.sqrt T * ‖W‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hW (ε / (3 * M)) (by positivity)
  obtain ⟨N₃, hN₃⟩ := hunif (ε / (3 * M)) (by positivity)
  refine ⟨max N₂ N₃, fun n hn ↦ ?_⟩
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans hn
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans hn
  have hi_n := integrableOn_inner_forceL2_of_continuousOn hT (Wₙ n) (hgₙ n) ht
  have hi_0 := integrableOn_inner_forceL2_of_continuousOn hT W hg ht
  have hi_diff := integrableOn_inner_forceL2_of_continuousOn hT (Wₙ n - W) (hgₙ n) ht
  have hi_gdiff : IntegrableOn (fun τ ↦ ⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ) (Ioc 0 t) volume :=
    integrableOn_inner_forceL2_of_continuousOn hT W ((hgₙ n).sub hg) ht
  have hae_sub : (fun τ ↦ ⟪forceL2 (Wₙ n) τ, gₙ n τ⟫_ℝ - ⟪forceL2 W τ, g τ⟫_ℝ) =ᵐ[
      volume.restrict (Ioc 0 t)]
      fun τ ↦ ⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ + ⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ := by
    have hsub_oo := forceL2_sub_ae (Wₙ n) W
    have hsub_oc : forceL2 (Wₙ n - W) =ᵐ[volume.restrict (Ioc 0 T)]
        fun τ ↦ forceL2 (Wₙ n) τ - forceL2 W τ := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hsub_t : forceL2 (Wₙ n - W) =ᵐ[volume.restrict (Ioc 0 t)]
        fun τ ↦ forceL2 (Wₙ n) τ - forceL2 W τ :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hsub_oc
    filter_upwards [hsub_t] with τ hτ
    rw [hτ, inner_sub_left, inner_sub_right]
    ring
  have h1_le : ∫ τ in Ioc 0 t, |⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ| ≤
      C * Real.sqrt T * ‖Wₙ n - W‖ := by
    have hmono : ∫ τ in Ioc 0 t, |⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ| ≤
        ∫ τ in Ioc 0 t, C * ‖forceL2 (Wₙ n - W) τ‖ := by
      refine setIntegral_mono_on hi_diff.norm
        (((integrableOn_Ioc_forceL2 (Wₙ n - W)).mono_set
          (Ioc_subset_Ioc_right ht.2)).norm.const_mul C)
        measurableSet_Ioc fun τ hτ ↦ ?_
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hgₙ_bd n τ ⟨hτ.1.le, hτ.2.trans ht.2⟩) (norm_nonneg _))
    have hmul : ∫ τ in Ioc 0 t, C * ‖forceL2 (Wₙ n - W) τ‖ =
        C * ∫ τ in Ioc 0 t, ‖forceL2 (Wₙ n - W) τ‖ := integral_const_mul _ _
    have hset : ∫ τ in Ioc 0 t, ‖forceL2 (Wₙ n - W) τ‖ ≤
        ∫ τ in Ioc 0 T, ‖forceL2 (Wₙ n - W) τ‖ :=
      setIntegral_mono_set (integrableOn_Ioc_forceL2 (Wₙ n - W)).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun τ hτ ↦ Ioc_subset_Ioc_right ht.2 hτ)
    have hfl := integral_norm_forceL2_le hT (Wₙ n - W)
    calc ∫ τ in Ioc 0 t, |⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ|
        ≤ C * ∫ τ in Ioc 0 t, ‖forceL2 (Wₙ n - W) τ‖ := hmono.trans_eq hmul
      _ ≤ C * ∫ τ in Ioc 0 T, ‖forceL2 (Wₙ n - W) τ‖ := mul_le_mul_of_nonneg_left hset hC0
      _ ≤ C * (Real.sqrt T * ‖Wₙ n - W‖) := mul_le_mul_of_nonneg_left hfl hC0
      _ = C * Real.sqrt T * ‖Wₙ n - W‖ := by ring
  have h2_le : ∫ τ in Ioc 0 t, |⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ| ≤
      Real.sqrt T * ‖W‖ * (ε / (3 * M)) := by
    let δ : ℝ := ε / (3 * M)
    have hδ : 0 ≤ δ := by positivity
    have hmono : ∫ τ in Ioc 0 t, |⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ| ≤
        ∫ τ in Ioc 0 t, δ * ‖forceL2 W τ‖ := by
      refine setIntegral_mono_on hi_gdiff.norm
        (((integrableOn_Ioc_forceL2 W).mono_set (Ioc_subset_Ioc_right ht.2)).norm.const_mul δ)
        measurableSet_Ioc fun τ hτ ↦ ?_
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hN₃ n hn₃ τ ⟨hτ.1.le, hτ.2.trans ht.2⟩) (norm_nonneg _))
    have hmul : ∫ τ in Ioc 0 t, δ * ‖forceL2 W τ‖ = δ * ∫ τ in Ioc 0 t, ‖forceL2 W τ‖ :=
      integral_const_mul _ _
    have hset : ∫ τ in Ioc 0 t, ‖forceL2 W τ‖ ≤ ∫ τ in Ioc 0 T, ‖forceL2 W τ‖ :=
      setIntegral_mono_set (integrableOn_Ioc_forceL2 W).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun τ hτ ↦ Ioc_subset_Ioc_right ht.2 hτ)
    have hfl := integral_norm_forceL2_le hT W
    calc ∫ τ in Ioc 0 t, |⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ|
        ≤ δ * ∫ τ in Ioc 0 t, ‖forceL2 W τ‖ := hmono.trans_eq hmul
      _ ≤ δ * ∫ τ in Ioc 0 T, ‖forceL2 W τ‖ := mul_le_mul_of_nonneg_left hset hδ
      _ ≤ δ * (Real.sqrt T * ‖W‖) := mul_le_mul_of_nonneg_left hfl hδ
      _ = Real.sqrt T * ‖W‖ * δ := by ring
  have hdist_W : ‖Wₙ n - W‖ < ε / (3 * M) := by
    rw [← dist_eq_norm]
    exact hN₂ n hn₂
  have hsum_le : dist (∫ τ in Ioc 0 t, ⟪forceL2 (Wₙ n) τ, gₙ n τ⟫_ℝ)
      (∫ τ in Ioc 0 t, ⟪forceL2 W τ, g τ⟫_ℝ) ≤
      C * Real.sqrt T * ‖Wₙ n - W‖ + Real.sqrt T * ‖W‖ * (ε / (3 * M)) := by
    rw [Real.dist_eq, ← integral_sub hi_n hi_0, integral_congr_ae hae_sub,
      integral_add hi_diff hi_gdiff]
    calc |(∫ τ in Ioc 0 t, ⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ) +
          (∫ τ in Ioc 0 t, ⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ)|
        ≤ |∫ τ in Ioc 0 t, ⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ| +
            |∫ τ in Ioc 0 t, ⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ| := abs_add_le _ _
      _ ≤ (∫ τ in Ioc 0 t, |⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ|) +
            (∫ τ in Ioc 0 t, |⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ|) := by
          have hn1 : |∫ τ in Ioc 0 t, ⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ| ≤
              ∫ τ in Ioc 0 t, |⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ| := by
            simpa only [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (fun τ ↦ ⟪forceL2 (Wₙ n - W) τ, gₙ n τ⟫_ℝ)
          have hn2 : |∫ τ in Ioc 0 t, ⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ| ≤
              ∫ τ in Ioc 0 t, |⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ| := by
            simpa only [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (fun τ ↦ ⟪forceL2 W τ, gₙ n τ - g τ⟫_ℝ)
          exact add_le_add hn1 hn2
      _ ≤ C * Real.sqrt T * ‖Wₙ n - W‖ + Real.sqrt T * ‖W‖ * (ε / (3 * M)) :=
          add_le_add h1_le h2_le
  have hfin : C * Real.sqrt T * ‖Wₙ n - W‖ + Real.sqrt T * ‖W‖ * (ε / (3 * M)) ≤
      (C * Real.sqrt T + Real.sqrt T * ‖W‖) * (ε / (3 * M)) := by
    have hle1 : C * Real.sqrt T * ‖Wₙ n - W‖ ≤ C * Real.sqrt T * (ε / (3 * M)) :=
      mul_le_mul_of_nonneg_left hdist_W.le (by positivity)
    linarith
  have hltM : (C * Real.sqrt T + Real.sqrt T * ‖W‖) * (ε / (3 * M)) < ε := by
    have hcoeff : C * Real.sqrt T + Real.sqrt T * ‖W‖ ≤ M := by
      dsimp only [M]
      nlinarith [Real.sqrt_nonneg T]
    calc (C * Real.sqrt T + Real.sqrt T * ‖W‖) * (ε / (3 * M))
        ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = ε / 3 := by field_simp [hM.ne']
      _ < ε := by linarith
  exact (hsum_le.trans hfin).trans_lt hltM

theorem norm_waveMildState_sub_le {T l : ℝ} (hl : 0 < l)
    (Y₀₁ Y₀₂ : HEn hl) (W₁ W₂ : L2TSpace T l) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖waveMildState hl Y₀₁ (forceHEn hl W₁) t - waveMildState hl Y₀₂ (forceHEn hl W₂) t‖ ≤
      Real.exp T * ‖Y₀₁ - Y₀₂‖ + Real.exp T * Real.sqrt T * ‖W₁ - W₂‖ := by
  have hi1 := integrableOn_Ioc_forceHEn hl W₁
  have hi2 := integrableOn_Ioc_forceHEn hl W₂
  rw [← waveMildState_sub hl hi1 hi2 ht]
  have hae : forceHEn hl W₁ - forceHEn hl W₂ =ᵐ[volume.restrict (Ioo 0 T)]
      forceHEn hl (W₁ - W₂) := (forceHEn_sub_ae hl W₁ W₂).symm
  rw [waveMildState_congr_ae hl (Y₀₁ - Y₀₂) hae ht]
  have hle := norm_waveMildState_le hl (Y₀₁ - Y₀₂) (W₁ - W₂) ht
  have hexp : Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr ht.2
  calc ‖waveMildState hl (Y₀₁ - Y₀₂) (forceHEn hl (W₁ - W₂)) t‖
      ≤ Real.exp t * ‖Y₀₁ - Y₀₂‖ + Real.exp t * Real.sqrt T * ‖W₁ - W₂‖ := hle
    _ ≤ Real.exp T * ‖Y₀₁ - Y₀₂‖ + Real.exp T * Real.sqrt T * ‖W₁ - W₂‖ := by
        gcongr

private lemma tendsto_waveMildState_of_tendsto {T l : ℝ} (hl : 0 < l)
    {Y₀ₙ : ℕ → HEn hl} {Y₀ : HEn hl} (hY₀ₙ : Tendsto Y₀ₙ atTop (𝓝 Y₀))
    {Wₙ : ℕ → L2TSpace T l} {W : L2TSpace T l} (hWₙ : Tendsto Wₙ atTop (𝓝 W))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n ↦ waveMildState hl (Y₀ₙ n) (forceHEn hl (Wₙ n)) t) atTop
      (𝓝 (waveMildState hl Y₀ (forceHEn hl W) t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := Real.exp T + Real.exp T * Real.sqrt T + 1
  have hK : 0 < K := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hY₀ₙ (ε / (2 * K)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hWₙ (ε / (2 * K)) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := norm_waveMildState_sub_le hl (Y₀ₙ n) Y₀ (Wₙ n) W ht
  have hd1 : ‖Y₀ₙ n - Y₀‖ < ε / (2 * K) := by
    rw [← dist_eq_norm]; exact hN₁ n ((le_max_left _ _).trans hn)
  have hd2 : ‖Wₙ n - W‖ < ε / (2 * K) := by
    rw [← dist_eq_norm]; exact hN₂ n ((le_max_right _ _).trans hn)
  rw [dist_eq_norm]
  calc ‖waveMildState hl (Y₀ₙ n) (forceHEn hl (Wₙ n)) t -
        waveMildState hl Y₀ (forceHEn hl W) t‖
      ≤ Real.exp T * ‖Y₀ₙ n - Y₀‖ + Real.exp T * Real.sqrt T * ‖Wₙ n - W‖ := h1
    _ ≤ Real.exp T * (ε / (2 * K)) + Real.exp T * Real.sqrt T * (ε / (2 * K)) := by gcongr
    _ < K * (ε / (2 * K)) := by
        have hlt : Real.exp T + Real.exp T * Real.sqrt T < K := by dsimp only [K]; linarith
        simpa [add_mul] using mul_lt_mul_of_pos_right hlt (by positivity)
    _ = ε / 2 := by field_simp [hK.ne']
    _ < ε := half_lt_self hε

/-! ### 4. Energy balance for mild solutions and group conservation -/

private lemma waveSemiEnergy_duhamel_of_c1 {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    {Y₀ : HEn hl} (hY₀ : Y₀ ∈ aDomain hl) {f₂ f₂' : ℝ → L2Space l}
    (hf₂' : ContinuousOn f₂' (Icc 0 T))
    (hf₂ : ∀ t ∈ Icc 0 T, HasDerivWithinAt f₂ (f₂' t) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    waveSemiEnergy (waveMildState hl Y₀ (fun s ↦ sndHEnL hl (f₂ s)) t) -
        waveSemiEnergy Y₀ =
      ∫ τ in Ioc 0 t,
        ⟪f₂ τ, hEnSnd (waveMildState hl Y₀ (fun s ↦ sndHEnL hl (f₂ s)) τ)⟫_ℝ := by
  let g : ℝ → HEn hl := fun s ↦ sndHEnL hl (f₂ s)
  let g' : ℝ → HEn hl := fun s ↦ sndHEnL hl (f₂' s)
  have hg'_cont : ContinuousOn g' (Icc 0 T) := (sndHEnL hl).continuous.comp_continuousOn hf₂'
  have hg_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt g (g' τ) (Icc 0 T) τ := fun τ hτ ↦
    (sndHEnL hl).hasFDerivAt.comp_hasDerivWithinAt τ (hf₂ τ hτ)
  have hY₀_dom : Y₀ ∈ (waveGroup hl).toSemigroup.domain := by
    rw [← (waveGroup hl).toSemigroup.generator_domain, ← StronglyContinuousGroup.generator_def,
      waveGroup_generator hl, aOp_domain hl]
    exact hY₀
  have hcl := duhamel_isInhomogeneousClassicalSolutionOn_of_c1
    ((waveGroup hl).toSemigroup) hT hg'_cont hg_deriv hY₀_dom
  rw [isInhomogeneousClassicalSolutionOn_iff] at hcl
  obtain ⟨hY0, Y', _, hY_d⟩ := hcl
  let Y : ℝ → HEn hl := (waveGroup hl).toSemigroup.duhamel g Y₀
  let L : HEn hl →L[ℝ] L2Space l := (h1ToL2L hl).comp (hEnFstL hl)
  have hE_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ waveSemiEnergy (Y s))
      ⟪f₂ τ, hEnSnd (Y τ)⟫_ℝ (Icc 0 T) τ := fun τ hτ ↦ by
    obtain ⟨hYτ_dom, hYτ_d, hY'τ⟩ := hY_d τ hτ
    have hgen : (waveGroup hl).toSemigroup.generator = aOp hl := by
      rw [← StronglyContinuousGroup.generator_def, waveGroup_generator hl]
    have hYτ_a : Y τ ∈ aDomain hl := by
      rw [← aOp_domain hl, ← hgen]
      exact hYτ_dom
    obtain ⟨u, v, hUv⟩ := (mem_aDomain_iff (Y τ)).1 hYτ_a
    have hAp : (waveGroup hl).toSemigroup.generator ⟨Y τ, hYτ_dom⟩ = mkHEn v (bOp hl u) :=
      (linearPMap_congr_apply hgen hYτ_dom
        ((aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl u v) hUv).trans
        (aOp_apply_mk hl u v _)
    have hY'τ_mk : Y' τ = mkHEn v (bOp hl u + f₂ τ) := by
      rw [hY'τ, hAp]
      apply hEn_ext <;> simp [g]
    have hnorm1 : HasDerivWithinAt (fun s ↦ ‖Y s‖ ^ 2) (2 * ⟪Y' τ, Y τ⟫_ℝ) (Icc 0 T) τ := by
      have hd := (hYτ_d.inner ℝ hYτ_d).congr (fun s _ ↦ (real_inner_self_eq_norm_sq (Y s)).symm)
        (real_inner_self_eq_norm_sq (Y τ)).symm
      exact hd.congr_deriv (by rw [real_inner_comm (Y τ) (Y' τ), two_mul])
    have hL_d : HasDerivWithinAt (fun s ↦ L (Y s)) (L (Y' τ)) (Icc 0 T) τ :=
      L.hasFDerivAt.comp_hasDerivWithinAt τ hYτ_d
    have hnorm2 : HasDerivWithinAt (fun s ↦ ‖h1ToL2L hl (hEnFst (Y s))‖ ^ 2)
        (2 * ⟪L (Y' τ), L (Y τ)⟫_ℝ) (Icc 0 T) τ := by
      have hd : HasDerivWithinAt (fun s ↦ ‖h1ToL2L hl (hEnFst (Y s))‖ ^ 2)
          (⟪L (Y τ), L (Y' τ)⟫_ℝ + ⟪L (Y' τ), L (Y τ)⟫_ℝ) (Icc 0 T) τ :=
        (hL_d.inner ℝ hL_d).congr
          (fun s _ ↦ by
            dsimp only [L]
            rw [real_inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply, hEnFstL_apply])
          (by
            dsimp only [L]
            rw [real_inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply, hEnFstL_apply])
      exact hd.congr_deriv (by rw [real_inner_comm (L (Y τ)) (L (Y' τ)), two_mul])
    have hd_all := (hnorm1.sub hnorm2).const_mul (1 / 2 : ℝ)
    refine hd_all.congr_deriv ?_
    dsimp only [L]
    rw [hY'τ_mk, hUv, mkHEn_inner_mkHEn, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hEnFstL_apply, hEnFstL_apply, hEnFst_mkHEn, hEnFst_mkHEn,
      inner_add_left, hEnSnd_mkHEn]
    have hb0 : ⟪bOp hl u, h1ToL2L hl v⟫_ℝ =
        -⟪h2ToH1L hl u, v⟫_ℝ + ⟪h1ToL2L hl v, h1ToL2L hl (h2ToH1L hl u)⟫_ℝ := by
      have hi := inner_b0Op_h1ToL2L hl u v
      rw [b0Op_apply, inner_sub_left] at hi
      linarith [hi, real_inner_comm (h1ToL2L hl (h2ToH1L hl u)) (h1ToL2L hl v)]
    rw [hb0, real_inner_comm v (h2ToH1L hl u)]
    ring
  have hE_cont : ContinuousOn (fun s ↦ waveSemiEnergy (Y s)) (Icc 0 t) := fun τ hτ ↦
    (hE_deriv τ (Icc_subset_Icc_right ht.2 hτ)).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)
  have hE_open : ∀ τ ∈ Ioo 0 t, HasDerivAt (fun s ↦ waveSemiEnergy (Y s))
      ⟪f₂ τ, hEnSnd (Y τ)⟫_ℝ τ := fun τ hτ ↦
    (hE_deriv τ (Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht.2 hτ))).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
  have hf₂_cont : ContinuousOn f₂ (Icc 0 T) := fun τ hτ ↦ (hf₂ τ hτ).continuousWithinAt
  have hY_cont : ContinuousOn Y (Icc 0 T) := fun τ hτ ↦ (hY_d τ hτ).2.1.continuousWithinAt
  have hSnd_cont : ContinuousOn (fun τ ↦ hEnSnd (Y τ)) (Icc 0 T) :=
    ((hEnSndL hl).continuous.comp_continuousOn hY_cont).congr fun τ _ ↦
      (hEnSndL_apply hl (Y τ)).symm
  have hint : IntervalIntegrable (fun τ ↦ ⟪f₂ τ, hEnSnd (Y τ)⟫_ℝ) volume 0 t :=
    ((hf₂_cont.inner hSnd_cont).mono
      (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hE_cont hE_open hint
  rw [intervalIntegral.integral_of_le ht.1] at hftc
  have hY_eq : ∀ s, Y s = waveMildState hl Y₀ (fun r ↦ sndHEnL hl (f₂ r)) s := fun s ↦
    (waveMildState_eq_duhamel hl Y₀ _ s).symm
  have hY0' : Y 0 = Y₀ := hY0
  rw [hY0'] at hftc
  have hI : ∫ τ in Ioc 0 t, ⟪f₂ τ, hEnSnd (Y τ)⟫_ℝ =
      ∫ τ in Ioc 0 t, ⟪f₂ τ, hEnSnd (waveMildState hl Y₀ (fun s ↦ sndHEnL hl (f₂ s)) τ)⟫_ℝ :=
    setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by rw [hY_eq τ]
  rw [hY_eq t, hI] at hftc
  exact hftc.symm

/-- **Wave semi-energy balance (`\eqref{equ3.14}`)** for arbitrary initial state `Y₀ ∈ ℋ_{en}`
and forcing `W ∈ 𝕃²_T`. -/
theorem waveSemiEnergy_waveMildState {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (Y₀ : HEn hl) (W : L2TSpace T l) {t : ℝ} (ht : t ∈ Icc 0 T) :
    waveSemiEnergy (waveMildState hl Y₀ (forceHEn hl W) t) - waveSemiEnergy Y₀ =
      ∫ τ in Ioc 0 t, ⟪forceL2 W τ, hEnSnd (waveMildState hl Y₀ (forceHEn hl W) τ)⟫_ℝ := by
  obtain ⟨Y₀ₙ, hY₀ₙ_dom, hY₀ₙ_lim⟩ := exists_seq_tendsto_of_dense (dense_aDomain hl) Y₀
  obtain ⟨Wₙ, hWₙ_mem, hWₙ_lim⟩ :=
    exists_seq_tendsto_of_dense (dense_smoothTensorSubmodule T l) W
  choose fₙ hfₙ_c1 hfₙ_ae using
    fun n ↦ exists_c1_forceL2_of_mem_smoothTensorSubmodule (hWₙ_mem n)
  let Yₙ : ℕ → ℝ → HEn hl := fun n τ ↦ waveMildState hl (Y₀ₙ n) (forceHEn hl (Wₙ n)) τ
  let Y : ℝ → HEn hl := waveMildState hl Y₀ (forceHEn hl W)
  have hae_HEn : ∀ n, (fun s ↦ sndHEnL hl (fₙ n s)) =ᵐ[volume.restrict (Ioo 0 T)]
      forceHEn hl (Wₙ n) := fun n ↦ by
    filter_upwards [hfₙ_ae n] with s hs
    apply hEn_ext <;> simp [hs]
  have hid : ∀ n, waveSemiEnergy (Yₙ n t) - waveSemiEnergy (Y₀ₙ n) =
      ∫ τ in Ioc 0 t, ⟪forceL2 (Wₙ n) τ, hEnSnd (Yₙ n τ)⟫_ℝ := fun n ↦ by
    have hcont_d : ContinuousOn (deriv (fₙ n)) (Icc 0 T) :=
      ((hfₙ_c1 n).continuous_deriv le_rfl).continuousOn
    have hderiv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fₙ n) (deriv (fₙ n) τ) (Icc 0 T) τ :=
      fun τ _ ↦ ((hfₙ_c1 n).differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt
    have hc1 := waveSemiEnergy_duhamel_of_c1 hT hl (hY₀ₙ_dom n) hcont_d hderiv ht
    have hstate_eq : ∀ τ ∈ Icc 0 T,
        waveMildState hl (Y₀ₙ n) (fun s ↦ sndHEnL hl (fₙ n s)) τ = Yₙ n τ := fun τ hτ ↦
      waveMildState_congr_ae hl (Y₀ₙ n) (hae_HEn n) hτ
    rw [hstate_eq t ht] at hc1
    rw [hc1]
    have hae_oc : fₙ n =ᵐ[volume.restrict (Ioc 0 T)] forceL2 (Wₙ n) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hfₙ_ae n
    have hae_t : fₙ n =ᵐ[volume.restrict (Ioc 0 t)] forceL2 (Wₙ n) :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hae_oc
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_t] with τ hτ hτf
    rw [hτf, hstate_eq τ ⟨hτ.1.le, hτ.2.trans ht.2⟩]
  have hY_cont : ContinuousOn Y (Icc 0 T) :=
    continuousOn_waveMildState hl Y₀ (integrableOn_Ioc_forceHEn hl W)
  have hYₙ_cont : ∀ n, ContinuousOn (Yₙ n) (Icc 0 T) := fun n ↦
    continuousOn_waveMildState hl (Y₀ₙ n) (integrableOn_Ioc_forceHEn hl (Wₙ n))
  have hYt_lim : Tendsto (fun n ↦ Yₙ n t) atTop (𝓝 (Y t)) :=
    tendsto_waveMildState_of_tendsto hl hY₀ₙ_lim hWₙ_lim ht
  have hlhs : Tendsto (fun n ↦ waveSemiEnergy (Yₙ n t) - waveSemiEnergy (Y₀ₙ n)) atTop
      (𝓝 (waveSemiEnergy (Y t) - waveSemiEnergy Y₀)) :=
    ((continuous_waveSemiEnergy hl).continuousAt.tendsto.comp hYt_lim).sub
      ((continuous_waveSemiEnergy hl).continuousAt.tendsto.comp hY₀ₙ_lim)
  have hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ τ ∈ Icc 0 T,
      ‖hEnSnd (Yₙ n τ) - hEnSnd (Y τ)‖ ≤ ε := fun ε hε ↦ by
    let K : ℝ := Real.exp T + Real.exp T * Real.sqrt T + 1
    have hK : 0 < K := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hY₀ₙ_lim (ε / (2 * K)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hWₙ_lim (ε / (2 * K)) (by positivity)
    refine ⟨max N₁ N₂, fun n hn τ hτ ↦ ?_⟩
    have hdiff : hEnSnd (Yₙ n τ) - hEnSnd (Y τ) = hEnSnd (Yₙ n τ - Y τ) := by simp
    have hsnd : ‖hEnSnd (Yₙ n τ - Y τ)‖ ≤ ‖Yₙ n τ - Y τ‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hEn_norm_sq_eq]
      linarith [sq_nonneg ‖hEnFst (Yₙ n τ - Y τ)‖]
    have h1 := norm_waveMildState_sub_le hl (Y₀ₙ n) Y₀ (Wₙ n) W hτ
    have hd1 : ‖Y₀ₙ n - Y₀‖ < ε / (2 * K) := by
      rw [← dist_eq_norm]; exact hN₁ n ((le_max_left _ _).trans hn)
    have hd2 : ‖Wₙ n - W‖ < ε / (2 * K) := by
      rw [← dist_eq_norm]; exact hN₂ n ((le_max_right _ _).trans hn)
    calc ‖hEnSnd (Yₙ n τ) - hEnSnd (Y τ)‖
        ≤ ‖Yₙ n τ - Y τ‖ := hdiff ▸ hsnd
      _ ≤ Real.exp T * ‖Y₀ₙ n - Y₀‖ + Real.exp T * Real.sqrt T * ‖Wₙ n - W‖ := h1
      _ ≤ (Real.exp T + Real.exp T * Real.sqrt T) * (ε / (2 * K)) := by
          have : Real.exp T * ‖Y₀ₙ n - Y₀‖ + Real.exp T * Real.sqrt T * ‖Wₙ n - W‖ ≤
              Real.exp T * (ε / (2 * K)) + Real.exp T * Real.sqrt T * (ε / (2 * K)) := by gcongr
          linarith
      _ ≤ K * (ε / (2 * K)) := by gcongr; linarith
      _ = ε / 2 := by field_simp [hK.ne']
      _ ≤ ε := half_le_self hε.le
  have hrhs := tendsto_integral_inner_forceL2 hT hWₙ_lim
    (fun n ↦ ((hEnSndL hl).continuous.comp_continuousOn (hYₙ_cont n)).congr
      fun τ _ ↦ (hEnSndL_apply hl (Yₙ n τ)).symm)
    (((hEnSndL hl).continuous.comp_continuousOn hY_cont).congr
      fun τ _ ↦ (hEnSndL_apply hl (Y τ)).symm)
    hunif ht
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hid n).symm)

/-- Energy conservation along the dynamic wave group `(e^{t𝒜})_{t ∈ ℝ}` (`\eqref{equ3.23}`). -/
theorem waveSemiEnergy_waveGroup {l : ℝ} (hl : 0 < l) (t : ℝ) (Y₀ : HEn hl) :
    waveSemiEnergy (waveGroup hl t Y₀) = waveSemiEnergy Y₀ := by
  have hnonneg : ∀ (s : ℝ) (hs : 0 ≤ s) (Z₀ : HEn hl),
      waveSemiEnergy (waveGroup hl s Z₀) = waveSemiEnergy Z₀ := fun s hs Z₀ ↦ by
    have he := waveSemiEnergy_waveMildState hs hl Z₀ (0 : L2TSpace s l) (right_mem_Icc.mpr hs)
    have hst : waveMildState hl Z₀ (forceHEn hl (0 : L2TSpace s l)) s = waveGroup hl s Z₀ := by
      rw [waveMildState_congr_ae hl Z₀ (forceHEn_zero_ae (T := s) hl) (right_mem_Icc.mpr hs),
        waveMildState_eq_duhamel, StronglyContinuousSemigroup.duhamel_apply]
      simp [(waveGroup hl).toSemigroup_realOperator_of_nonneg hs]
    have hint : ∫ τ in Ioc 0 s, ⟪forceL2 (0 : L2TSpace s l) τ,
        hEnSnd (waveMildState hl Z₀ (forceHEn hl (0 : L2TSpace s l)) τ)⟫_ℝ = 0 := by
      have hae : (fun τ ↦ ⟪forceL2 (0 : L2TSpace s l) τ,
          hEnSnd (waveMildState hl Z₀ (forceHEn hl (0 : L2TSpace s l)) τ)⟫_ℝ) =ᵐ[
          volume.restrict (Ioc 0 s)] 0 := by
        have h0_oc : forceL2 (0 : L2TSpace s l) =ᵐ[volume.restrict (Ioc 0 s)] 0 := by
          have := forceL2_zero_ae (T := s) (l := l)
          rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [h0_oc] with τ hτ
        simp [hτ]
      rw [integral_congr_ae hae]
      simp only [Pi.zero_apply, MeasureTheory.integral_zero]
    rw [hst, hint, sub_eq_zero] at he
    exact he
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht Y₀
  · have h := hnonneg (-t) (neg_nonneg.mpr ht) (waveGroup hl t Y₀)
    rwa [(waveGroup hl).map_neg_apply_map_apply t Y₀, eq_comm] at h

/-! ### 5. Symplectic Green's identity for mild solutions -/

private lemma symplecticPairing_duhamel_of_c1 {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (s₀ : ℝ) {Φ₀ Y₀ : HEn hl} (hΦ₀ : Φ₀ ∈ aDomain hl) (hY₀ : Y₀ ∈ aDomain hl)
    {f₂ f₂' : ℝ → L2Space l} (hf₂' : ContinuousOn f₂' (Icc 0 T))
    (hf₂ : ∀ t ∈ Icc 0 T, HasDerivWithinAt f₂ (f₂' t) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    symplecticPairing (waveGroup hl (t - s₀) Φ₀)
          (waveMildState hl Y₀ (fun s ↦ sndHEnL hl (f₂ s)) t) -
        symplecticPairing (waveGroup hl (-s₀) Φ₀) Y₀ =
      -∫ τ in Ioc 0 t,
        ⟪h1ToL2L hl (hEnFst (waveGroup hl (τ - s₀) Φ₀)), f₂ τ⟫_ℝ := by
  let g : ℝ → HEn hl := fun s ↦ sndHEnL hl (f₂ s)
  let g' : ℝ → HEn hl := fun s ↦ sndHEnL hl (f₂' s)
  have hg'_cont : ContinuousOn g' (Icc 0 T) := (sndHEnL hl).continuous.comp_continuousOn hf₂'
  have hg_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt g (g' τ) (Icc 0 T) τ := fun τ hτ ↦
    (sndHEnL hl).hasFDerivAt.comp_hasDerivWithinAt τ (hf₂ τ hτ)
  have hY₀_dom : Y₀ ∈ (waveGroup hl).toSemigroup.domain := by
    rw [← (waveGroup hl).toSemigroup.generator_domain, ← StronglyContinuousGroup.generator_def,
      waveGroup_generator hl, aOp_domain hl]
    exact hY₀
  have hΦ₀_dom : Φ₀ ∈ (waveGroup hl).domain := (waveGroup_domain hl).symm ▸ hΦ₀
  have hcl := duhamel_isInhomogeneousClassicalSolutionOn_of_c1
    ((waveGroup hl).toSemigroup) hT hg'_cont hg_deriv hY₀_dom
  rw [isInhomogeneousClassicalSolutionOn_iff] at hcl
  obtain ⟨hY0, Y', _, hY_d⟩ := hcl
  let Y : ℝ → HEn hl := (waveGroup hl).toSemigroup.duhamel g Y₀
  let Φ : ℝ → HEn hl := fun τ ↦ waveGroup hl (τ - s₀) Φ₀
  let L : HEn hl →L[ℝ] L2Space l := (h1ToL2L hl).comp (hEnFstL hl)
  have hgen : (waveGroup hl).toSemigroup.generator = aOp hl := by
    rw [← StronglyContinuousGroup.generator_def, waveGroup_generator hl]
  have hΦ_deriv : ∀ τ, ∃ hΦτ_dom : Φ τ ∈ (aOp hl).domain,
      HasDerivAt Φ (aOp hl ⟨Φ τ, hΦτ_dom⟩) τ := fun τ ↦ by
    let x₀ : (waveGroup hl).domain := ⟨Φ₀, hΦ₀_dom⟩
    have hd_raw := ((waveGroup hl).hasDerivAt x₀ (τ - s₀)).scomp τ
      ((hasDerivAt_id' τ).sub_const s₀)
    have hmap := (waveGroup hl).generator_map x₀ (τ - s₀)
    have hΦτ_gdom : Φ τ ∈ (waveGroup hl).generator.domain := by
      rw [(waveGroup hl).generator_domain]
      exact (waveGroup hl).map_mem_domain x₀ (τ - s₀)
    have hΦτ_dom : Φ τ ∈ (aOp hl).domain := by
      rwa [← waveGroup_generator hl]
    have hAp_eq : (waveGroup hl).generator ⟨Φ τ, hΦτ_gdom⟩ = aOp hl ⟨Φ τ, hΦτ_dom⟩ :=
      linearPMap_congr_apply (waveGroup_generator hl) hΦτ_gdom hΦτ_dom rfl
    have hd_simp : HasDerivAt Φ (aOp hl ⟨Φ τ, hΦτ_dom⟩) τ := by
      have hd1 : HasDerivAt Φ ((waveGroup hl).generator ⟨Φ τ, hΦτ_gdom⟩) τ :=
        hd_raw.congr_deriv ((one_smul ℝ _).trans hmap.symm)
      exact hd1.congr_deriv hAp_eq
    exact ⟨hΦτ_dom, hd_simp⟩
  have hP_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ symplecticPairing (Φ s) (Y s))
      (-⟪h1ToL2L hl (hEnFst (Φ τ)), f₂ τ⟫_ℝ) (Icc 0 T) τ := fun τ hτ ↦ by
    obtain ⟨hΦτ_dom, hΦτ_d⟩ := hΦ_deriv τ
    obtain ⟨hYτ_dom, hYτ_d, hY'τ⟩ := hY_d τ hτ
    have hΦτ_a : Φ τ ∈ aDomain hl := (aOp_domain hl) ▸ hΦτ_dom
    have hYτ_a : Y τ ∈ aDomain hl := by
      rw [← aOp_domain hl, ← hgen]; exact hYτ_dom
    obtain ⟨u₁, v₁, hΦu⟩ := (mem_aDomain_iff (Φ τ)).1 hΦτ_a
    obtain ⟨u₂, v₂, hYu⟩ := (mem_aDomain_iff (Y τ)).1 hYτ_a
    have hΦ'τ_mk : aOp hl ⟨Φ τ, hΦτ_dom⟩ = mkHEn v₁ (bOp hl u₁) :=
      (linearPMap_congr_apply rfl hΦτ_dom
        ((aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl u₁ v₁) hΦu).trans
        (aOp_apply_mk hl u₁ v₁ _)
    have hApY : (waveGroup hl).toSemigroup.generator ⟨Y τ, hYτ_dom⟩ = mkHEn v₂ (bOp hl u₂) :=
      (linearPMap_congr_apply hgen hYτ_dom
        ((aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl u₂ v₂) hYu).trans
        (aOp_apply_mk hl u₂ v₂ _)
    have hY'τ_mk : Y' τ = mkHEn v₂ (bOp hl u₂ + f₂ τ) := by
      rw [hY'τ, hApY]
      apply hEn_ext <;> simp [g]
    have hΦ_snd : HasDerivWithinAt (fun s ↦ hEnSnd (Φ s)) (hEnSnd (aOp hl ⟨Φ τ, hΦτ_dom⟩))
        (Icc 0 T) τ :=
      (((hEnSndL hl).hasFDerivAt.comp_hasDerivWithinAt τ hΦτ_d.hasDerivWithinAt).congr_deriv
        (hEnSndL_apply hl _)).congr (fun s _ ↦ (hEnSndL_apply hl (Φ s)).symm)
        (hEnSndL_apply hl (Φ τ)).symm
    have hY_L : HasDerivWithinAt (fun s ↦ L (Y s)) (L (Y' τ)) (Icc 0 T) τ :=
      L.hasFDerivAt.comp_hasDerivWithinAt τ hYτ_d
    have hΦ_L : HasDerivWithinAt (fun s ↦ L (Φ s)) (L (aOp hl ⟨Φ τ, hΦτ_dom⟩)) (Icc 0 T) τ :=
      L.hasFDerivAt.comp_hasDerivWithinAt τ hΦτ_d.hasDerivWithinAt
    have hY_snd : HasDerivWithinAt (fun s ↦ hEnSnd (Y s)) (hEnSnd (Y' τ)) (Icc 0 T) τ :=
      (((hEnSndL hl).hasFDerivAt.comp_hasDerivWithinAt τ hYτ_d).congr_deriv
        (hEnSndL_apply hl _)).congr (fun s _ ↦ (hEnSndL_apply hl (Y s)).symm)
        (hEnSndL_apply hl (Y τ)).symm
    have hd_all := (hΦ_snd.inner ℝ hY_L).sub (hΦ_L.inner ℝ hY_snd)
    have hd_congr : HasDerivWithinAt (fun s ↦ symplecticPairing (Φ s) (Y s))
        ((⟪hEnSnd (Φ τ), L (Y' τ)⟫_ℝ + ⟪hEnSnd (aOp hl ⟨Φ τ, hΦτ_dom⟩), L (Y τ)⟫_ℝ) -
          (⟪L (Φ τ), hEnSnd (Y' τ)⟫_ℝ + ⟪L (aOp hl ⟨Φ τ, hΦτ_dom⟩), hEnSnd (Y τ)⟫_ℝ))
        (Icc 0 T) τ := by
      refine hd_all.congr (fun s _ ↦ ?_) ?_
      · simp [symplecticPairing, L]
      · simp [symplecticPairing, L]
    refine hd_congr.congr_deriv ?_
    dsimp only [L]
    rw [hΦ'τ_mk, hY'τ_mk, hΦu, hYu, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hEnFstL_apply, hEnFstL_apply, hEnFstL_apply, hEnFstL_apply,
      hEnFst_mkHEn, hEnFst_mkHEn, hEnFst_mkHEn, hEnFst_mkHEn, hEnSnd_mkHEn, hEnSnd_mkHEn,
      hEnSnd_mkHEn, hEnSnd_mkHEn, inner_add_right, inner_bOp_symm hl u₁ u₂]
    ring
  have hP_cont : ContinuousOn (fun s ↦ symplecticPairing (Φ s) (Y s)) (Icc 0 t) := fun τ hτ ↦
    (hP_deriv τ (Icc_subset_Icc_right ht.2 hτ)).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)
  have hP_open : ∀ τ ∈ Ioo 0 t, HasDerivAt (fun s ↦ symplecticPairing (Φ s) (Y s))
      (-⟪h1ToL2L hl (hEnFst (Φ τ)), f₂ τ⟫_ℝ) τ := fun τ hτ ↦
    (hP_deriv τ (Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht.2 hτ))).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
  have hf₂_cont : ContinuousOn f₂ (Icc 0 T) := fun τ hτ ↦ (hf₂ τ hτ).continuousWithinAt
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    (((waveGroup hl).continuous_orbit Φ₀).comp (continuous_id.sub continuous_const)).continuousOn
  have hΦfst_cont : ContinuousOn (fun τ ↦ h1ToL2L hl (hEnFst (Φ τ))) (Icc 0 T) :=
    ((h1ToL2L hl).continuous.comp_continuousOn
      ((hEnFstL hl).continuous.comp_continuousOn hΦ_cont)).congr fun τ _ ↦ by simp
  have hint : IntervalIntegrable (fun τ ↦ -⟪h1ToL2L hl (hEnFst (Φ τ)), f₂ τ⟫_ℝ) volume 0 t :=
    (((hΦfst_cont.inner hf₂_cont).neg).mono
      (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hP_cont hP_open hint
  rw [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_neg] at hftc
  have hΦ0 : Φ 0 = waveGroup hl (-s₀) Φ₀ := by simp [Φ]
  have hY0' : Y 0 = Y₀ := hY0
  have hY_eq : ∀ s, Y s = waveMildState hl Y₀ (fun r ↦ sndHEnL hl (f₂ r)) s := fun s ↦
    (waveMildState_eq_duhamel hl Y₀ _ s).symm
  rw [hΦ0, hY0'] at hftc
  have hI : ∫ τ in Ioc 0 t, ⟪h1ToL2L hl (hEnFst (Φ τ)), f₂ τ⟫_ℝ =
      ∫ τ in Ioc 0 t, ⟪h1ToL2L hl (hEnFst (waveGroup hl (τ - s₀) Φ₀)), f₂ τ⟫_ℝ := rfl
  rw [hY_eq t, hI] at hftc
  exact hftc.symm

private lemma symplecticPairing_c1_step {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (s₀ : ℝ) {Φ₀ Y₀ : HEn hl} (hΦ₀ : Φ₀ ∈ aDomain hl) (hY₀ : Y₀ ∈ aDomain hl)
    {W : L2TSpace T l} {f : ℝ → L2Space l} (hf_c1 : ContDiff ℝ 1 f)
    (hf_ae : f =ᵐ[volume.restrict (Ioo 0 T)] forceL2 W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    symplecticPairing (waveGroup hl (t - s₀) Φ₀) (waveMildState hl Y₀ (forceHEn hl W) t) -
        symplecticPairing (waveGroup hl (-s₀) Φ₀) Y₀ =
      -∫ τ in Ioc 0 t,
        ⟪forceL2 W τ, h1ToL2L hl (hEnFst (waveGroup hl (τ - s₀) Φ₀))⟫_ℝ := by
  have hae_HEn : (fun s ↦ sndHEnL hl (f s)) =ᵐ[volume.restrict (Ioo 0 T)] forceHEn hl W := by
    filter_upwards [hf_ae] with s hs
    apply hEn_ext <;> simp [hs]
  have hcont_d : ContinuousOn (deriv f) (Icc 0 T) :=
    (hf_c1.continuous_deriv le_rfl).continuousOn
  have hderiv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt f (deriv f τ) (Icc 0 T) τ := fun τ _ ↦
    (hf_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hc1 := symplecticPairing_duhamel_of_c1 hT hl s₀ hΦ₀ hY₀ hcont_d hderiv ht
  have hstate_eq : ∀ τ ∈ Icc 0 T,
      waveMildState hl Y₀ (fun s ↦ sndHEnL hl (f s)) τ =
        waveMildState hl Y₀ (forceHEn hl W) τ := fun τ hτ ↦
    waveMildState_congr_ae hl Y₀ hae_HEn hτ
  rw [hstate_eq t ht] at hc1
  rw [hc1]
  congr 1
  have hae_oc : f =ᵐ[volume.restrict (Ioc 0 T)] forceL2 W := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hf_ae
  have hae_t : f =ᵐ[volume.restrict (Ioc 0 t)] forceL2 W :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hae_oc
  refine integral_congr_ae ?_
  filter_upwards [hae_t] with τ hτf
  rw [hτf, real_inner_comm]

private lemma unif_fst_waveGroup {T l : ℝ} (hl : 0 < l) (s₀ : ℝ)
    {Φ₀ₙ : ℕ → HEn hl} {Φ₀ : HEn hl} (hΦ₀ₙ : Tendsto Φ₀ₙ atTop (𝓝 Φ₀)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ τ ∈ Icc 0 T,
      ‖((h1ToL2L hl).comp (hEnFstL hl)) (waveGroup hl (τ - s₀) (Φ₀ₙ n)) -
        ((h1ToL2L hl).comp (hEnFstL hl)) (waveGroup hl (τ - s₀) Φ₀)‖ ≤ ε := fun ε hε ↦ by
  let L : HEn hl →L[ℝ] L2Space l := (h1ToL2L hl).comp (hEnFstL hl)
  let B : ℝ := Real.exp (max |-s₀| |T - s₀|)
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hΦ₀ₙ (ε / (B * (‖L‖ + 1))) (by positivity)
  refine ⟨N, fun n hn τ hτ ↦ ?_⟩
  have htau_abs : |τ - s₀| ≤ max |-s₀| |T - s₀| := by
    rw [abs_le]
    rcases abs_le.mp (le_max_left |-s₀| |T - s₀|) with ⟨h1, h2⟩
    rcases abs_le.mp (le_max_right |-s₀| |T - s₀|) with ⟨h3, h4⟩
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hgroup_bd :
      ‖waveGroup hl (τ - s₀) (Φ₀ₙ n) - waveGroup hl (τ - s₀) Φ₀‖ ≤ B * ‖Φ₀ₙ n - Φ₀‖ := by
    rw [← map_sub]
    refine ((waveGroup hl (τ - s₀)).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((norm_waveGroup_le hl (τ - s₀)).trans (Real.exp_le_exp.mpr htau_abs)) (norm_nonneg _)
  have hd : ‖Φ₀ₙ n - Φ₀‖ < ε / (B * (‖L‖ + 1)) := by
    rw [← dist_eq_norm]; exact hN n hn
  have hLnorm :
      ‖L (waveGroup hl (τ - s₀) (Φ₀ₙ n)) - L (waveGroup hl (τ - s₀) Φ₀)‖ ≤
        ‖L‖ * ‖waveGroup hl (τ - s₀) (Φ₀ₙ n) - waveGroup hl (τ - s₀) Φ₀‖ := by
    rw [← map_sub]; exact L.le_opNorm _
  calc ‖L (waveGroup hl (τ - s₀) (Φ₀ₙ n)) - L (waveGroup hl (τ - s₀) Φ₀)‖
      ≤ ‖L‖ * (B * ‖Φ₀ₙ n - Φ₀‖) :=
        hLnorm.trans (mul_le_mul_of_nonneg_left hgroup_bd (norm_nonneg _))
    _ ≤ (‖L‖ + 1) * (B * (ε / (B * (‖L‖ + 1)))) := by gcongr; linarith
    _ = ε := by
        have hL1 : (‖L‖ + 1) ≠ 0 := by positivity
        field_simp [hB.ne', hL1]

/-- **Symplectic Green's formula** for arbitrary mild trajectories `Y` with forcing `W ∈ 𝕃²_T`
and adjoint wave `τ ↦ e^{(τ - s₀)𝒜} Φ₀` (`Φ₀, Y₀ ∈ ℋ_{en}`). -/
theorem symplecticPairing_waveMildState {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (s₀ : ℝ) (Φ₀ Y₀ : HEn hl) (W : L2TSpace T l) {t : ℝ} (ht : t ∈ Icc 0 T) :
    symplecticPairing (waveGroup hl (t - s₀) Φ₀)
          (waveMildState hl Y₀ (forceHEn hl W) t) -
        symplecticPairing (waveGroup hl (-s₀) Φ₀) Y₀ =
      -∫ τ in Ioc 0 t,
        ⟪h1ToL2L hl (hEnFst (waveGroup hl (τ - s₀) Φ₀)), forceL2 W τ⟫_ℝ := by
  obtain ⟨Φ₀ₙ, hΦ₀ₙ_dom, hΦ₀ₙ_lim⟩ := exists_seq_tendsto_of_dense (dense_aDomain hl) Φ₀
  obtain ⟨Y₀ₙ, hY₀ₙ_dom, hY₀ₙ_lim⟩ := exists_seq_tendsto_of_dense (dense_aDomain hl) Y₀
  obtain ⟨Wₙ, hWₙ_mem, hWₙ_lim⟩ :=
    exists_seq_tendsto_of_dense (dense_smoothTensorSubmodule T l) W
  choose fₙ hfₙ_c1 hfₙ_ae using
    fun n ↦ exists_c1_forceL2_of_mem_smoothTensorSubmodule (hWₙ_mem n)
  have hid : ∀ n, symplecticPairing (waveGroup hl (t - s₀) (Φ₀ₙ n))
        (waveMildState hl (Y₀ₙ n) (forceHEn hl (Wₙ n)) t) -
      symplecticPairing (waveGroup hl (-s₀) (Φ₀ₙ n)) (Y₀ₙ n) =
      -∫ τ in Ioc 0 t,
        ⟪forceL2 (Wₙ n) τ,
          ((h1ToL2L hl).comp (hEnFstL hl)) (waveGroup hl (τ - s₀) (Φ₀ₙ n))⟫_ℝ := fun n ↦ by
    have hstep := symplecticPairing_c1_step hT hl s₀ (hΦ₀ₙ_dom n) (hY₀ₙ_dom n)
      (hfₙ_c1 n) (hfₙ_ae n) ht
    refine hstep.trans ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hEnFstL_apply]
  have hYt_lim := tendsto_waveMildState_of_tendsto hl hY₀ₙ_lim hWₙ_lim ht
  have hΦt_lim : Tendsto (fun n ↦ waveGroup hl (t - s₀) (Φ₀ₙ n)) atTop
      (𝓝 (waveGroup hl (t - s₀) Φ₀)) :=
    (waveGroup hl (t - s₀)).continuous.continuousAt.tendsto.comp hΦ₀ₙ_lim
  have hΦ0_lim : Tendsto (fun n ↦ waveGroup hl (-s₀) (Φ₀ₙ n)) atTop
      (𝓝 (waveGroup hl (-s₀) Φ₀)) :=
    (waveGroup hl (-s₀)).continuous.continuousAt.tendsto.comp hΦ₀ₙ_lim
  have hlhs1 : Tendsto (fun n ↦ symplecticPairing (waveGroup hl (t - s₀) (Φ₀ₙ n))
        (waveMildState hl (Y₀ₙ n) (forceHEn hl (Wₙ n)) t)) atTop
      (𝓝 (symplecticPairing (waveGroup hl (t - s₀) Φ₀)
        (waveMildState hl Y₀ (forceHEn hl W) t))) :=
    tendsto_symplecticPairing hl hΦt_lim hYt_lim
  have hlhs2 : Tendsto (fun n ↦ symplecticPairing (waveGroup hl (-s₀) (Φ₀ₙ n)) (Y₀ₙ n)) atTop
      (𝓝 (symplecticPairing (waveGroup hl (-s₀) Φ₀) Y₀)) :=
    tendsto_symplecticPairing hl hΦ0_lim hY₀ₙ_lim
  have hlhs := hlhs1.sub hlhs2
  have hΦ_cont : ContinuousOn
      (fun τ ↦ ((h1ToL2L hl).comp (hEnFstL hl)) (waveGroup hl (τ - s₀) Φ₀)) (Icc 0 T) := by
    have hc : Continuous
        (fun τ ↦ ((h1ToL2L hl).comp (hEnFstL hl)) (waveGroup hl (τ - s₀) Φ₀)) :=
      ((h1ToL2L hl).comp (hEnFstL hl)).continuous.comp
        (((waveGroup hl).continuous_orbit Φ₀).comp (continuous_id.sub continuous_const))
    exact hc.continuousOn
  have hΦₙ_cont : ∀ n, ContinuousOn
      (fun τ ↦ ((h1ToL2L hl).comp (hEnFstL hl)) (waveGroup hl (τ - s₀) (Φ₀ₙ n))) (Icc 0 T) :=
    fun n ↦ by
      have hc : Continuous
          (fun τ ↦ ((h1ToL2L hl).comp (hEnFstL hl)) (waveGroup hl (τ - s₀) (Φ₀ₙ n))) :=
        ((h1ToL2L hl).comp (hEnFstL hl)).continuous.comp
          (((waveGroup hl).continuous_orbit (Φ₀ₙ n)).comp (continuous_id.sub continuous_const))
      exact hc.continuousOn
  have hrhs_int := tendsto_integral_inner_forceL2 hT hWₙ_lim hΦₙ_cont hΦ_cont
    (unif_fst_waveGroup hl s₀ hΦ₀ₙ_lim) ht
  have hlim_eq : (-∫ τ in Ioc 0 t,
      ⟪forceL2 W τ, ((h1ToL2L hl).comp (hEnFstL hl)) (waveGroup hl (τ - s₀) Φ₀)⟫_ℝ) =
      -∫ τ in Ioc 0 t,
        ⟪h1ToL2L hl (hEnFst (waveGroup hl (τ - s₀) Φ₀)), forceL2 W τ⟫_ℝ := by
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hEnFstL_apply, real_inner_comm]
  have hrhs : Tendsto (fun n ↦ -∫ τ in Ioc 0 t,
      ⟪forceL2 (Wₙ n) τ, ((h1ToL2L hl).comp (hEnFstL hl)) (waveGroup hl (τ - s₀) (Φ₀ₙ n))⟫_ℝ)
      atTop
      (𝓝 (-∫ τ in Ioc 0 t,
        ⟪h1ToL2L hl (hEnFst (waveGroup hl (τ - s₀) Φ₀)), forceL2 W τ⟫_ℝ)) := by
    rw [← hlim_eq]
    exact hrhs_int.neg
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hid n).symm)

end Papers.arxiv_2201_00580

end
