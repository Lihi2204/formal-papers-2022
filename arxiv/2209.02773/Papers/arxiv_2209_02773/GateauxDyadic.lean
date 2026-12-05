module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daher Mohammad, "Caracterisation d'une
   norme Frechet differentiable pour les Banach duaux complexes", arXiv:2209.02773 (v1),
   https://arxiv.org/abs/2209.02773v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Metrizable.Basic

/-!
# Dyadic Power Criteria for Gâteaux Smoothness and Separable Dual Reduction

This module formalizes the directional Gâteaux differentiability criteria, uniform dyadic
difference-quotient bounds, and separable-subspace dual smoothness reductions in Lean with
standard axioms for Daher Mohammad's characterization of smooth norms on duals of Bochner spaces
(`arXiv:2209.02773v1`).

Given a real seminormed or normed space, we define global Gâteaux differentiability of the norm on
nonzero vectors (`IsGateauxDifferentiableNorm`), relate it to `HasDerivAt`, symmetric right-hand
second-difference limits, linear isometric equivalences, and `NormedSpace.IsSmoothNorm`, and prove
the equivalence between Gâteaux smoothness and vanishing of symmetric dyadic-power difference
quotients `(‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t` both on the
unit sphere and on all nonzero vectors. We then establish uniform bounds on `[-1, 1] \ {0}` for
the one-sided, literal doubled, and symmetric dyadic difference quotients with explicit `Nonempty`
and `BddAbove` guards for `sSup`, prove the Hahn--Banach linear-isometric pullback and separable
closed subspace reduction for `IsGateauxDifferentiableNorm (StrongDual 𝕜 Z)`, and instantiate
infinite-dimensional Hilbert-dual and finite-dimensional `ℓ^∞₂` sharpness witnesses.

## Main declarations

* `Papers.arxiv_2209_02773.IsGateauxDifferentiableNorm`: Gâteaux differentiability of the norm at
  every nonzero point along every direction.
* `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_hasDerivAt`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_tendsto_symm_nhdsGT`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_isSmoothNorm`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_of_linearIsometryEquiv`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_of_rclike_linearIsometryEquiv`:
  derivative, symmetric right-limit, smoothness, and isometric invariance characterizations.
* `Papers.arxiv_2209_02773.gateaux_dyadic_sphere_tfae`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_forall_dyadic_sphere`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_exists_dyadic_sphere`,
  `Papers.arxiv_2209_02773.gateaux_dyadic_ne_zero_tfae`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_forall_dyadic_ne_zero`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_iff_exists_dyadic_ne_zero`:
  unit-sphere and nonzero-vector dyadic-power characterizations of Gâteaux smoothness.
* `Papers.arxiv_2209_02773.nonempty_Icc_neg_one_one_diff_zero`,
  `Papers.arxiv_2209_02773.bddAbove_image_abs_norm_pow_two_pow_sub_div`,
  `Papers.arxiv_2209_02773.bddAbove_image_abs_dyadic_add_div`,
  `Papers.arxiv_2209_02773.bddAbove_image_abs_dyadic_symm_div`,
  `Papers.arxiv_2209_02773.exists_const_sup_abs_norm_pow_two_pow_sub_div_le`,
  `Papers.arxiv_2209_02773.exists_const_sup_abs_dyadic_add_div_le`,
  `Papers.arxiv_2209_02773.exists_const_sup_abs_dyadic_symm_div_le`,
  `Papers.arxiv_2209_02773.exists_const_abs_dyadic_symm_div_le`:
  uniform `sSup` and pointwise `C_n (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n))` domination on `[-1, 1] \ {0}`.
* `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_strongDual_of_linearIsometry`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_strongDual_of_forall_separable_subspace`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_strongDual_iff_forall_separable_subspace`:
  isometric pullback and separable closed subspace reduction for dual Gâteaux smoothness.
* `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_strongDual_of_innerProductSpace`,
  `Papers.arxiv_2209_02773.isGateauxDifferentiableNorm_strongDual_lp_complex_two`,
  `Papers.arxiv_2209_02773.not_isGateauxDifferentiableNorm_pi_fin_two`:
  infinite-dimensional complex Hilbert-dual witness and `ℓ^∞₂` sharpness witness.

## Source correspondence

* `\label{mmm}`: `IsGateauxDifferentiableNorm`, `isGateauxDifferentiableNorm_def`,
  `isGateauxDifferentiableNorm_iff_hasDerivAt`, `isGateauxDifferentiableNorm_iff_isSmoothNorm`,
  `isGateauxDifferentiableNorm_iff_tendsto_symm_nhdsGT`.
* `\label{vvv}`, `\label{C}`: `gateaux_dyadic_sphere_tfae`,
  `isGateauxDifferentiableNorm_iff_forall_dyadic_sphere`,
  `isGateauxDifferentiableNorm_iff_exists_dyadic_sphere`, `gateaux_dyadic_ne_zero_tfae`,
  `isGateauxDifferentiableNorm_iff_forall_dyadic_ne_zero`,
  `isGateauxDifferentiableNorm_iff_exists_dyadic_ne_zero`.
* `\label{UN}`: `nonempty_Icc_neg_one_one_diff_zero`, `bddAbove_image_abs_norm_pow_two_pow_sub_div`,
  `bddAbove_image_abs_dyadic_add_div`, `bddAbove_image_abs_dyadic_symm_div`,
  `exists_const_sup_abs_norm_pow_two_pow_sub_div_le`, `exists_const_sup_abs_dyadic_add_div_le`,
  `exists_const_sup_abs_dyadic_symm_div_le`, `exists_const_abs_dyadic_symm_div_le`.
* Separable subspace reduction cited in `\label{ts}` (`[Da, Lemma 4.4]`):
  `isGateauxDifferentiableNorm_strongDual_of_linearIsometry`,
  `isGateauxDifferentiableNorm_strongDual_of_forall_separable_subspace`,
  `isGateauxDifferentiableNorm_strongDual_iff_forall_separable_subspace`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2209_02773

/-! ### Directional Gâteaux differentiability of the norm -/

section GateauxNorm

/-- A real seminormed space `Y` has a **Gâteaux differentiable norm** if at every nonzero point
`a : Y` and along every direction `h : Y`, the two-sided directional difference quotient
`(‖a + t • h‖ - ‖a‖) / t` converges in `ℝ` as `t → 0` (`t ≠ 0`). -/
def IsGateauxDifferentiableNorm (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ a : Y, a ≠ 0 → ∀ h : Y,
    ∃ L : ℝ, Filter.Tendsto (fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t) (nhdsWithin 0 {0}ᶜ) (nhds L)

/-- Defining unfolding equivalence for `IsGateauxDifferentiableNorm`. -/
theorem isGateauxDifferentiableNorm_def (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsGateauxDifferentiableNorm Y ↔
      ∀ a : Y, a ≠ 0 → ∀ h : Y, ∃ L : ℝ,
        Filter.Tendsto (fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t) (nhdsWithin 0 {0}ᶜ) (nhds L) :=
  Iff.rfl

private lemma hasDerivAt_norm_add_smul_zero_iff_tendsto {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (a h : Y) (L : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ‖a + t • h‖) L 0 ↔
      Filter.Tendsto (fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  have hsl : slope (fun t : ℝ ↦ ‖a + t • h‖) 0 = fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t := by
    ext t; simp [slope_def_field]
  rw [hasDerivAt_iff_tendsto_slope, hsl]

private lemma exists_tendsto_norm_sub_div_iff_normTangent_eq {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (a h : Y) :
    (∃ L : ℝ, Filter.Tendsto (fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t) (nhdsWithin 0 {0}ᶜ) (nhds L)) ↔
      NormedSpace.normTangentNeg a h = NormedSpace.normTangentPos a h := by
  constructor
  · rintro ⟨L, hL⟩
    have hlt : Filter.Tendsto (fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t) (𝓝[<] 0) (𝓝 L) :=
      hL.mono_left (nhdsWithin_mono 0 fun t (ht : t < 0) ↦ ht.ne)
    have hgt : Filter.Tendsto (fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t) (𝓝[>] 0) (𝓝 L) :=
      hL.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
    exact (tendsto_nhds_unique (NormedSpace.tendsto_norm_sub_div_nhdsLT_zero a h) hlt).trans
      (tendsto_nhds_unique hgt (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero a h))
  · intro heq
    refine ⟨NormedSpace.normTangentPos a h, ?_⟩
    rw [← hasDerivAt_norm_add_smul_zero_iff_tendsto, hasDerivAt_iff_tendsto_slope_left_right]
    have hsl : slope (fun t : ℝ ↦ ‖a + t • h‖) 0 = fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t := by
      ext t; simp [slope_def_field]
    rw [hsl]
    exact ⟨heq ▸ NormedSpace.tendsto_norm_sub_div_nhdsLT_zero a h,
      NormedSpace.tendsto_norm_sub_div_nhdsGT_zero a h⟩

private lemma tendsto_symm_norm_div_nhdsGT_zero {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (a h : Y) :
    Filter.Tendsto (fun t : ℝ ↦ (‖a + t • h‖ + ‖a - t • h‖ - 2 * ‖a‖) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (NormedSpace.normTangentPos a h - NormedSpace.normTangentNeg a h)) :=
  ((NormedSpace.tendsto_norm_sub_div_nhdsGT_zero a h).sub
    (NormedSpace.tendsto_norm_sub_norm_sub_div_nhdsGT_zero a h)).congr fun _ ↦ by ring

private lemma symm_norm_div_ge_tangent_diff {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (a h : Y) {t : ℝ} (ht : 0 < t) :
    NormedSpace.normTangentPos a h - NormedSpace.normTangentNeg a h ≤
      (‖a + t • h‖ + ‖a - t • h‖ - 2 * ‖a‖) / t := by
  have hpos := NormedSpace.normTangentPos_le_div a h ht
  have hneg := NormedSpace.div_le_normTangentNeg a h ht
  have hring : (‖a + t • h‖ - ‖a‖) / t - (‖a‖ - ‖a - t • h‖) / t =
      (‖a + t • h‖ + ‖a - t • h‖ - 2 * ‖a‖) / t := by ring
  linarith

/-- `IsGateauxDifferentiableNorm Y` holds if and only if for every nonzero `a : Y` and direction
`h : Y`, the map `t ↦ ‖a + t • h‖` has a real derivative at `0`. -/
theorem isGateauxDifferentiableNorm_iff_hasDerivAt {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] :
    IsGateauxDifferentiableNorm Y ↔
      ∀ a : Y, a ≠ 0 → ∀ h : Y, ∃ L : ℝ, HasDerivAt (fun t : ℝ ↦ ‖a + t • h‖) L 0 := by
  rw [isGateauxDifferentiableNorm_def]
  exact forall₃_congr fun a _ h ↦ exists_congr fun L ↦
    (hasDerivAt_norm_add_smul_zero_iff_tendsto a h L).symm

/-- Symmetric right-limit criterion: `IsGateauxDifferentiableNorm Y` holds if and only if at every
nonzero `a : Y` and along every direction `h : Y`, the symmetric difference quotient
`(‖a + t • h‖ + ‖a - t • h‖ - 2 * ‖a‖) / t` tends to `0` as `t → 0⁺`. -/
theorem isGateauxDifferentiableNorm_iff_tendsto_symm_nhdsGT {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsGateauxDifferentiableNorm Y ↔
      ∀ a : Y, a ≠ 0 → ∀ h : Y,
        Filter.Tendsto (fun t : ℝ ↦ (‖a + t • h‖ + ‖a - t • h‖ - 2 * ‖a‖) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [isGateauxDifferentiableNorm_def]
  refine forall₃_congr fun a _ h ↦ ?_
  rw [exists_tendsto_norm_sub_div_iff_normTangent_eq]
  refine ⟨fun heq ↦ ?_, fun hzero ↦ ?_⟩
  · have hlim := tendsto_symm_norm_div_nhdsGT_zero a h; rwa [heq, sub_self] at hlim
  · linarith [tendsto_nhds_unique (tendsto_symm_norm_div_nhdsGT_zero a h) hzero]

/-- On any real normed space `Y`, `IsGateauxDifferentiableNorm Y` coincides with
`NormedSpace.IsSmoothNorm Y`. -/
@[simp]
theorem isGateauxDifferentiableNorm_iff_isSmoothNorm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] :
    IsGateauxDifferentiableNorm Y ↔ NormedSpace.IsSmoothNorm Y := by
  rw [isGateauxDifferentiableNorm_def, NormedSpace.isSmoothNorm_iff]
  constructor
  · intro hG a
    rcases eq_or_ne a 0 with rfl | ha
    · rw [TauCeti.dualitySet_zero]; exact Set.subsingleton_singleton
    · rw [NormedSpace.dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos
        (norm_pos_iff.mpr ha)]
      exact fun h ↦ (exists_tendsto_norm_sub_div_iff_normTangent_eq a h).mp (hG a ha h)
  · intro hS a ha h
    rw [exists_tendsto_norm_sub_div_iff_normTangent_eq]
    exact (NormedSpace.dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos
      (norm_pos_iff.mpr ha)).mp (hS a) h

private lemma isGateauxDifferentiableNorm_of_linearIsometryEquiv {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (hF : IsGateauxDifferentiableNorm F) :
    IsGateauxDifferentiableNorm E := by
  intro a ha h
  have hea : e a ≠ 0 := fun h0 ↦ ha (e.injective (by simpa using h0))
  obtain ⟨L, hL⟩ := hF (e a) hea (e h)
  refine ⟨L, hL.congr fun t ↦ ?_⟩
  rw [← map_smul e t h, ← map_add e a (t • h), e.norm_map, e.norm_map]

/-- Real linear isometric equivalences preserve and reflect `IsGateauxDifferentiableNorm`. -/
theorem isGateauxDifferentiableNorm_iff_of_linearIsometryEquiv {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    IsGateauxDifferentiableNorm E ↔ IsGateauxDifferentiableNorm F :=
  ⟨isGateauxDifferentiableNorm_of_linearIsometryEquiv e.symm,
    isGateauxDifferentiableNorm_of_linearIsometryEquiv e⟩

/-- Linear isometric equivalences over `RCLike 𝕜` preserve and reflect
`IsGateauxDifferentiableNorm` on the underlying real seminormed spaces. -/
theorem isGateauxDifferentiableNorm_iff_of_rclike_linearIsometryEquiv {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) :
    IsGateauxDifferentiableNorm E ↔ IsGateauxDifferentiableNorm F := by
  let eℝ : E ≃ₗᵢ[ℝ] F := { e.toLinearEquiv.restrictScalars ℝ with norm_map' := e.norm_map }
  exact isGateauxDifferentiableNorm_iff_of_linearIsometryEquiv eℝ

end GateauxNorm

/-! ### Dyadic power characterizations of Gâteaux smoothness -/

section DyadicCriteria

private lemma two_mul_norm_pow_two_pow_le_add {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℕ) (x h : X) (t : ℝ) :
    2 * ‖x‖ ^ (2 ^ n) ≤ ‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, pow_one]
    have hcomb : (2 : ℝ) • x = (x + t • h) + (x - t • h) := by rw [two_smul]; abel
    calc
      2 * ‖x‖ = ‖(2 : ℝ) • x‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      _ = ‖(x + t • h) + (x - t • h)‖ := by rw [hcomb]
      _ ≤ ‖x + t • h‖ + ‖x - t • h‖ := norm_add_le _ _
  | succ k ih =>
    let u : ℝ := ‖x + t • h‖ ^ (2 ^ k)
    let v : ℝ := ‖x - t • h‖ ^ (2 ^ k)
    let w : ℝ := ‖x‖ ^ (2 ^ k)
    have hw : 0 ≤ 2 * w := by positivity
    have hsq1 : (2 * w) ^ 2 ≤ (u + v) ^ 2 := by nlinarith [ih]
    have hsq2 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
    have hexp : ∀ a : ℝ, (a ^ (2 ^ k)) ^ 2 = a ^ (2 ^ (k + 1)) := fun a ↦ by
      rw [← pow_mul, ← pow_succ]
    have hstep : 2 * w ^ 2 ≤ u ^ 2 + v ^ 2 := by linarith
    simpa [u, v, w, hexp] using hstep

private lemma exists_tendsto_norm_pow_two_pow_sub_div_of_gateaux {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (hX : IsGateauxDifferentiableNorm X)
    (n : ℕ) {x : X} (hx : x ≠ 0) (h : X) :
    ∃ L : ℝ, Filter.Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) - ‖x‖ ^ (2 ^ n)) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  induction n with
  | zero => simpa [pow_zero, pow_one] using hX x hx h
  | succ k ih =>
    obtain ⟨L, hL⟩ := ih
    have hcont : Continuous (fun t : ℝ ↦ ‖x + t • h‖ ^ (2 ^ k) + ‖x‖ ^ (2 ^ k)) := by fun_prop
    have hsum : Filter.Tendsto (fun t : ℝ ↦ ‖x + t • h‖ ^ (2 ^ k) + ‖x‖ ^ (2 ^ k))
        (nhdsWithin 0 {0}ᶜ) (nhds (2 * ‖x‖ ^ (2 ^ k))) := by
      simpa [two_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ⟨L * (2 * ‖x‖ ^ (2 ^ k)), (hL.mul hsum).congr fun t ↦ ?_⟩
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [hpow, pow_add, pow_add]; ring

private lemma tendsto_dyadic_symm_of_gateaux {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : IsGateauxDifferentiableNorm X) (n : ℕ) {x : X} (hx : x ≠ 0) (h : X) :
    Filter.Tendsto
      (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  obtain ⟨L, hL⟩ := exists_tendsto_norm_pow_two_pow_sub_div_of_gateaux hX n hx h
  have hneg_zero : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hneg_map : Filter.Tendsto (fun t : ℝ ↦ -t) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hneg_zero.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ neg_ne_zero.mpr ht⟩
  have hadd := hL.add (hL.comp hneg_map).neg
  rw [add_neg_cancel] at hadd
  refine hadd.congr fun t ↦ ?_
  dsimp; rw [neg_smul, ← sub_eq_add_neg x (t • h)]; ring

private lemma tendsto_dyadic_symm_pred_of_succ {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {x : X} (hx : x ≠ 0) {h : X}
    (hsucc : Filter.Tendsto
      (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ (n + 1)) + ‖x - t • h‖ ^ (2 ^ (n + 1)) -
        2 * ‖x‖ ^ (2 ^ (n + 1))) / t) (nhdsWithin 0 {0}ᶜ) (nhds 0)) :
    Filter.Tendsto
      (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  let c : ℝ := ‖x‖ ^ (2 ^ n)
  have hc_pos : 0 < c := pow_pos (norm_pos_iff.mpr hx) _
  have hnorm_succ : Filter.Tendsto (fun t : ℝ ↦ (2 * c)⁻¹ * ‖(‖x + t • h‖ ^ (2 ^ (n + 1)) +
      ‖x - t • h‖ ^ (2 ^ (n + 1)) - 2 * ‖x‖ ^ (2 ^ (n + 1))) / t‖)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by simpa using hsucc.norm.const_mul (2 * c)⁻¹
  refine squeeze_zero_norm' ?_ hnorm_succ
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  let A : ℝ := ‖x + t • h‖ ^ (2 ^ n)
  let B : ℝ := ‖x - t • h‖ ^ (2 ^ n)
  have hnonneg : 0 ≤ A + B - 2 * c := sub_nonneg.mpr (two_mul_norm_pow_two_pow_le_add n x h t)
  have hnonneg_sq : 0 ≤ ‖x + t • h‖ ^ (2 ^ (n + 1)) + ‖x - t • h‖ ^ (2 ^ (n + 1)) -
      2 * ‖x‖ ^ (2 ^ (n + 1)) :=
    sub_nonneg.mpr (two_mul_norm_pow_two_pow_le_add (n + 1) x h t)
  have hexp : ∀ u : ℝ, u ^ (2 ^ (n + 1)) = (u ^ (2 ^ n)) ^ 2 := fun u ↦ by rw [pow_succ, pow_mul]
  have hquad1 : 4 * c * (A + B - 2 * c) ≤ (A + B + 2 * c) * (A + B - 2 * c) :=
    mul_le_mul_of_nonneg_right (by linarith) hnonneg
  have hquad2 : (A + B + 2 * c) * (A + B - 2 * c) ≤ 2 * (A ^ 2 + B ^ 2 - 2 * c ^ 2) := by
    nlinarith [sq_nonneg (A - B)]
  have hbound : A + B - 2 * c ≤ (2 * c)⁻¹ * (A ^ 2 + B ^ 2 - 2 * c ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have ht_abs : 0 < |t| := abs_pos.mpr ht
  change ‖(A + B - 2 * c) / t‖ ≤ (2 * c)⁻¹ * ‖(‖x + t • h‖ ^ (2 ^ (n + 1)) +
    ‖x - t • h‖ ^ (2 ^ (n + 1)) - 2 * ‖x‖ ^ (2 ^ (n + 1))) / t‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_nonneg hnonneg,
    abs_of_nonneg hnonneg_sq, hexp ‖x + t • h‖, hexp ‖x - t • h‖, hexp ‖x‖]
  change (A + B - 2 * c) / |t| ≤ (2 * c)⁻¹ * ((A ^ 2 + B ^ 2 - 2 * c ^ 2) / |t|)
  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hbound ht_abs.le

private lemma tendsto_dyadic_zero_of_n {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) {x : X} (hx : x ≠ 0) {h : X}
    (hn : Filter.Tendsto
      (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds 0)) :
    Filter.Tendsto (fun t : ℝ ↦ (‖x + t • h‖ + ‖x - t • h‖ - 2 * ‖x‖) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  induction n with
  | zero => simpa [pow_zero, pow_one] using hn
  | succ k ih => exact ih (tendsto_dyadic_symm_pred_of_succ hx hn)

private lemma dyadic_sphere_iff_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) :
    (∀ x : X, x ∈ Metric.sphere (0 : X) 1 → ∀ h : X,
      Filter.Tendsto
        (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds 0)) ↔
      (∀ x : X, x ≠ 0 → ∀ h : X,
        Filter.Tendsto
          (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
          (nhdsWithin 0 {0}ᶜ) (nhds 0)) := by
  constructor
  · intro hsph a ha h
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let x : X := ‖a‖⁻¹ • a
    let h' : X := ‖a‖⁻¹ • h
    have hx_mem : x ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm]
      simp [x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
        inv_mul_cancel₀ ha_pos.ne']
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_mem
    have hlim := (hsph x hx_mem h').const_mul (‖a‖ ^ (2 ^ n))
    rw [mul_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    have hadd : a + t • h = ‖a‖ • (x + t • h') := by
      dsimp [x, h']
      rw [smul_add, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul, smul_comm ‖a‖ t,
        smul_smul ‖a‖ ‖a‖⁻¹ h, mul_inv_cancel₀ ha_pos.ne', one_smul]
    have hsub : a - t • h = ‖a‖ • (x - t • h') := by
      dsimp [x, h']
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul, smul_comm ‖a‖ t,
        smul_smul ‖a‖ ‖a‖⁻¹ h, mul_inv_cancel₀ ha_pos.ne', one_smul]
    have hnorm_pos : ‖a + t • h‖ = ‖a‖ * ‖x + t • h'‖ := by
      rw [hadd, norm_smul, Real.norm_of_nonneg ha_pos.le]
    have hnorm_neg : ‖a - t • h‖ = ‖a‖ * ‖x - t • h'‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ha_pos.le]
    rw [hnorm_pos, hnorm_neg, hx1, mul_pow, mul_pow, one_pow]
    ring
  · intro hne x hx h
    refine hne x (fun h0 ↦ ?_) h
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx
    exact zero_ne_one hx

/-- **Dyadic unit-sphere characterization of Gâteaux smoothness**: for a real normed space `X`,
Gâteaux differentiability of the norm is equivalent to the vanishing of the symmetric `2 ^ n`-power
difference quotient `(‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t` as
`t → 0` (`t ≠ 0`) for all `n : ℕ` and unit vectors `x`, and to the same condition for a single
`n : ℕ`. -/
theorem gateaux_dyadic_sphere_tfae (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    List.TFAE
      [IsGateauxDifferentiableNorm X,
       ∀ (n : ℕ) (x : X), x ∈ Metric.sphere (0 : X) 1 → ∀ h : X, Filter.Tendsto
         (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
         (nhdsWithin 0 {0}ᶜ) (nhds 0),
       ∃ n : ℕ, ∀ x : X, x ∈ Metric.sphere (0 : X) 1 → ∀ h : X, Filter.Tendsto
         (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
         (nhdsWithin 0 {0}ᶜ) (nhds 0)] := by
  tfae_have 1 → 2 := fun hX n x hx h ↦
    (dyadic_sphere_iff_ne_zero n).mpr (fun y hy k ↦ tendsto_dyadic_symm_of_gateaux hX n hy k) x hx h
  tfae_have 2 → 3 := fun hall ↦ ⟨0, hall 0⟩
  tfae_have 3 → 1 := by
    rintro ⟨n, hn⟩
    have hne := (dyadic_sphere_iff_ne_zero n).mp hn
    rw [isGateauxDifferentiableNorm_iff_tendsto_symm_nhdsGT]
    exact fun a ha h ↦ (tendsto_dyadic_zero_of_n n ha (hne a ha h)).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
  tfae_finish

/-- `IsGateauxDifferentiableNorm X` holds if and only if for every `n : ℕ`, unit vector `x`, and
direction `h`, `(‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t → 0` as
`t → 0` (`t ≠ 0`). -/
theorem isGateauxDifferentiableNorm_iff_forall_dyadic_sphere {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    IsGateauxDifferentiableNorm X ↔
      ∀ (n : ℕ) (x : X), x ∈ Metric.sphere (0 : X) 1 → ∀ h : X, Filter.Tendsto
        (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
  (gateaux_dyadic_sphere_tfae X).out 1 2

/-- `IsGateauxDifferentiableNorm X` holds if and only if there exists `n : ℕ` such that for every
unit vector `x` and direction `h`,
`(‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t → 0` as `t → 0`
(`t ≠ 0`). -/
theorem isGateauxDifferentiableNorm_iff_exists_dyadic_sphere {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    IsGateauxDifferentiableNorm X ↔
      ∃ n : ℕ, ∀ x : X, x ∈ Metric.sphere (0 : X) 1 → ∀ h : X, Filter.Tendsto
        (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
  (gateaux_dyadic_sphere_tfae X).out 1 3

/-- **Nonzero-vector dyadic characterization of Gâteaux smoothness**: replacing the unit sphere
`Metric.sphere 0 1` by all nonzero vectors `x ≠ 0` yields the same three-way equivalence. -/
theorem gateaux_dyadic_ne_zero_tfae (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    List.TFAE
      [IsGateauxDifferentiableNorm X,
       ∀ (n : ℕ) (x : X), x ≠ 0 → ∀ h : X, Filter.Tendsto
         (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
         (nhdsWithin 0 {0}ᶜ) (nhds 0),
       ∃ n : ℕ, ∀ x : X, x ≠ 0 → ∀ h : X, Filter.Tendsto
         (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
         (nhdsWithin 0 {0}ᶜ) (nhds 0)] := by
  tfae_have 1 → 2 := fun hX n x hx h ↦ tendsto_dyadic_symm_of_gateaux hX n hx h
  tfae_have 2 → 3 := fun hall ↦ ⟨0, hall 0⟩
  tfae_have 3 → 1 := fun ⟨n, hn⟩ ↦ isGateauxDifferentiableNorm_iff_exists_dyadic_sphere.mpr
    ⟨n, (dyadic_sphere_iff_ne_zero n).mpr hn⟩
  tfae_finish

/-- `IsGateauxDifferentiableNorm X` holds if and only if for every `n : ℕ`, nonzero `x : X`, and
direction `h : X`, `(‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t → 0`
as `t → 0` (`t ≠ 0`). -/
theorem isGateauxDifferentiableNorm_iff_forall_dyadic_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    IsGateauxDifferentiableNorm X ↔
      ∀ (n : ℕ) (x : X), x ≠ 0 → ∀ h : X, Filter.Tendsto
        (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
  (gateaux_dyadic_ne_zero_tfae X).out 1 2

/-- `IsGateauxDifferentiableNorm X` holds if and only if there exists `n : ℕ` such that for every
nonzero `x : X` and direction `h : X`,
`(‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t → 0` as `t → 0`
(`t ≠ 0`). -/
theorem isGateauxDifferentiableNorm_iff_exists_dyadic_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    IsGateauxDifferentiableNorm X ↔
      ∃ n : ℕ, ∀ x : X, x ≠ 0 → ∀ h : X, Filter.Tendsto
        (fun t : ℝ ↦ (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
  (gateaux_dyadic_ne_zero_tfae X).out 1 3

end DyadicCriteria

/-! ### Uniform dyadic difference-quotient bounds on `[-1, 1] \ {0}` -/

section UniformDyadicBound

/-- The punctured interval `[-1, 1] \ {0}` is nonempty (`1 ∈ [-1, 1] \ {0}`), guarding real
`sSup` evaluations over difference-quotient images. -/
theorem nonempty_Icc_neg_one_one_diff_zero : (Set.Icc (-1 : ℝ) 1 \ {0}).Nonempty :=
  ⟨1, ⟨by norm_num, by norm_num⟩, one_ne_zero⟩

private lemma add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  rcases le_total a b with hab | hba
  · calc
      (a + b) ^ m ≤ (2 * b) ^ m := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) m
      _ = (2 : ℝ) ^ m * b ^ m := mul_pow 2 b m
      _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha m)) (by positivity)
  · calc
      (a + b) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) m
      _ = (2 : ℝ) ^ m * a ^ m := mul_pow 2 a m
      _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb m)) (by positivity)

private def dyadicQuotientConst : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 * dyadicQuotientConst k * ((2 : ℝ) ^ (2 ^ k) + 1)

private lemma dyadicQuotientConst_pos (n : ℕ) : 0 < dyadicQuotientConst n := by
  induction n with
  | zero => change 0 < (1 : ℝ); norm_num
  | succ k ih => change 0 < 2 * dyadicQuotientConst k * ((2 : ℝ) ^ (2 ^ k) + 1); positivity

private lemma abs_norm_pow_two_pow_sub_div_le {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℕ) (h x : X) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1 \ {0}) :
    |((‖x + t • h‖ ^ (2 ^ n) - ‖x‖ ^ (2 ^ n)) / t)| ≤
      dyadicQuotientConst n * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)) := by
  have ht_abs_le : |t| ≤ 1 := abs_le.mpr ht.1
  have ht_abs_pos : 0 < |t| := abs_pos.mpr ht.2
  induction n with
  | zero =>
    simp only [pow_zero, pow_one, dyadicQuotientConst, one_mul, abs_div]
    rw [div_le_iff₀ ht_abs_pos]
    have hdiff : |‖x + t • h‖ - ‖x‖| ≤ |t| * ‖h‖ := (abs_norm_sub_norm_le _ _).trans_eq
      (by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs])
    exact hdiff.trans (by nlinarith [norm_nonneg x])
  | succ k ih =>
    let m : ℕ := 2 ^ k
    have hpow : 2 ^ (k + 1) = m + m := by dsimp [m]; rw [pow_succ]; ring
    have hfac : (‖x + t • h‖ ^ (2 ^ (k + 1)) - ‖x‖ ^ (2 ^ (k + 1))) / t =
        ((‖x + t • h‖ ^ m - ‖x‖ ^ m) / t) * (‖x + t • h‖ ^ m + ‖x‖ ^ m) := by
      rw [hpow, pow_add, pow_add]; ring
    have hnorm_le : ‖x + t • h‖ ≤ ‖x‖ + ‖h‖ := by
      calc
        ‖x + t • h‖ ≤ ‖x‖ + ‖t • h‖ := norm_add_le x (t • h)
        _ = ‖x‖ + |t| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖x‖ + 1 * ‖h‖ := by gcongr
        _ = ‖x‖ + ‖h‖ := by ring
    have hsum_m : ‖x + t • h‖ ^ m + ‖x‖ ^ m ≤ ((2 : ℝ) ^ m + 1) * (‖x‖ ^ m + ‖h‖ ^ m) := by
      have hp1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le m
      have hp2 := add_pow_le_two_pow_mul_add_pow (norm_nonneg x) (norm_nonneg h) m
      linarith [pow_nonneg (norm_nonneg h) m]
    have hsum_nonneg : 0 ≤ ‖x + t • h‖ ^ m + ‖x‖ ^ m := by positivity
    have hsq : (‖x‖ ^ m + ‖h‖ ^ m) * (‖x‖ ^ m + ‖h‖ ^ m) ≤
        2 * (‖x‖ ^ (2 ^ (k + 1)) + ‖h‖ ^ (2 ^ (k + 1))) := by
      have hexp : ∀ u : ℝ, u ^ (2 ^ (k + 1)) = (u ^ m) ^ 2 := fun u ↦ by
        dsimp [m]; rw [pow_succ, pow_mul]
      rw [hexp ‖x‖, hexp ‖h‖]; nlinarith [sq_nonneg (‖x‖ ^ m - ‖h‖ ^ m)]
    have hC_pos : 0 < dyadicQuotientConst k := dyadicQuotientConst_pos k
    rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
    calc
      |((‖x + t • h‖ ^ m - ‖x‖ ^ m) / t)| * (‖x + t • h‖ ^ m + ‖x‖ ^ m)
        ≤ (dyadicQuotientConst k * (‖x‖ ^ m + ‖h‖ ^ m)) *
            (((2 : ℝ) ^ m + 1) * (‖x‖ ^ m + ‖h‖ ^ m)) :=
          mul_le_mul ih hsum_m hsum_nonneg (by positivity)
      _ = dyadicQuotientConst k * ((2 : ℝ) ^ m + 1) *
            ((‖x‖ ^ m + ‖h‖ ^ m) * (‖x‖ ^ m + ‖h‖ ^ m)) := by ring
      _ ≤ dyadicQuotientConst k * ((2 : ℝ) ^ m + 1) *
            (2 * (‖x‖ ^ (2 ^ (k + 1)) + ‖h‖ ^ (2 ^ (k + 1)))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = dyadicQuotientConst (k + 1) * (‖x‖ ^ (2 ^ (k + 1)) + ‖h‖ ^ (2 ^ (k + 1))) := by
          dsimp [dyadicQuotientConst, m]; ring

private lemma abs_dyadic_add_div_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (h x : X) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1 \ {0}) :
    |((‖x + t • h‖ ^ (2 ^ n) + ‖x + t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)| ≤
      2 * dyadicQuotientConst n * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)) := by
  have h2 : (‖x + t • h‖ ^ (2 ^ n) + ‖x + t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t =
      2 * ((‖x + t • h‖ ^ (2 ^ n) - ‖x‖ ^ (2 ^ n)) / t) := by ring
  rw [h2, abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_norm_pow_two_pow_sub_div_le n h x ht) zero_le_two

private lemma abs_dyadic_symm_div_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (h x : X) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1 \ {0}) :
    |((‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)| ≤
      2 * dyadicQuotientConst n * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)) := by
  have hsplit : (‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t =
      (‖x + t • h‖ ^ (2 ^ n) - ‖x‖ ^ (2 ^ n)) / t +
        (‖x + t • (-h)‖ ^ (2 ^ n) - ‖x‖ ^ (2 ^ n)) / t := by rw [smul_neg, ← sub_eq_add_neg]; ring
  have hpos := abs_norm_pow_two_pow_sub_div_le n h x ht
  have hneg := abs_norm_pow_two_pow_sub_div_le n (-h) x ht
  rw [norm_neg] at hneg; rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- The one-sided dyadic difference quotient `|((‖x + t • h‖ ^ (2 ^ n) - ‖x‖ ^ (2 ^ n)) / t)|` is
bounded above on `[-1, 1] \ {0}`. -/
theorem bddAbove_image_abs_norm_pow_two_pow_sub_div {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℕ) (h x : X) :
    BddAbove ((fun t : ℝ ↦ |((‖x + t • h‖ ^ (2 ^ n) - ‖x‖ ^ (2 ^ n)) / t)|) ''
      (Set.Icc (-1) 1 \ {0})) :=
  ⟨dyadicQuotientConst n * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)), by
    rintro _ ⟨t, ht, rfl⟩; exact abs_norm_pow_two_pow_sub_div_le n h x ht⟩

/-- The literal doubled dyadic difference quotient
`|((‖x + t • h‖ ^ (2 ^ n) + ‖x + t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)|` is bounded above on
`[-1, 1] \ {0}`. -/
theorem bddAbove_image_abs_dyadic_add_div {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℕ) (h x : X) :
    BddAbove ((fun t : ℝ ↦
      |((‖x + t • h‖ ^ (2 ^ n) + ‖x + t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)|) ''
      (Set.Icc (-1) 1 \ {0})) :=
  ⟨2 * dyadicQuotientConst n * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)), by
    rintro _ ⟨t, ht, rfl⟩; exact abs_dyadic_add_div_le n h x ht⟩

/-- The symmetric dyadic second-difference quotient
`|((‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)|` is bounded above on
`[-1, 1] \ {0}`. -/
theorem bddAbove_image_abs_dyadic_symm_div {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℕ) (h x : X) :
    BddAbove ((fun t : ℝ ↦
      |((‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)|) ''
      (Set.Icc (-1) 1 \ {0})) :=
  ⟨2 * dyadicQuotientConst n * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)), by
    rintro _ ⟨t, ht, rfl⟩; exact abs_dyadic_symm_div_le n h x ht⟩

/-- **Uniform one-sided dyadic difference-quotient bound**: for every `n : ℕ`, there exists a
positive constant `C > 0` independent of `h, x : X` bounding the supremum of
`|((‖x + t • h‖ ^ (2 ^ n) - ‖x‖ ^ (2 ^ n)) / t)|` over `t ∈ [-1, 1] \ {0}` by
`C * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n))`. -/
theorem exists_const_sup_abs_norm_pow_two_pow_sub_div_le (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h x : X,
      sSup ((fun t : ℝ ↦ |((‖x + t • h‖ ^ (2 ^ n) - ‖x‖ ^ (2 ^ n)) / t)|) ''
        (Set.Icc (-1) 1 \ {0})) ≤ C * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)) := by
  refine ⟨dyadicQuotientConst n, dyadicQuotientConst_pos n,
    fun h x ↦ csSup_le (nonempty_Icc_neg_one_one_diff_zero.image _) ?_⟩
  rintro _ ⟨t, ht, rfl⟩; exact abs_norm_pow_two_pow_sub_div_le n h x ht

/-- **Uniform doubled dyadic difference-quotient bound**: for every `n : ℕ`, there exists a
positive constant `C > 0` independent of `h, x : X` bounding the supremum of
`|((‖x + t • h‖ ^ (2 ^ n) + ‖x + t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)|` over
`t ∈ [-1, 1] \ {0}` by `C * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n))`. -/
theorem exists_const_sup_abs_dyadic_add_div_le (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h x : X,
      sSup ((fun t : ℝ ↦
        |((‖x + t • h‖ ^ (2 ^ n) + ‖x + t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)|) ''
        (Set.Icc (-1) 1 \ {0})) ≤ C * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)) := by
  refine ⟨2 * dyadicQuotientConst n, mul_pos zero_lt_two (dyadicQuotientConst_pos n),
    fun h x ↦ csSup_le (nonempty_Icc_neg_one_one_diff_zero.image _) ?_⟩
  rintro _ ⟨t, ht, rfl⟩; exact abs_dyadic_add_div_le n h x ht

/-- **Pointwise symmetric dyadic difference-quotient bound**: for every `n : ℕ`, there exists a
positive constant `C > 0` independent of `h, x : X` such that for all `t ∈ [-1, 1] \ {0}`,
`|((‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)|` is bounded by
`C * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n))`. -/
theorem exists_const_abs_dyadic_symm_div_le (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h x : X) {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 \ {0} →
      |((‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)| ≤
        C * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)) :=
  ⟨2 * dyadicQuotientConst n, mul_pos zero_lt_two (dyadicQuotientConst_pos n),
    fun h x _ ht ↦ abs_dyadic_symm_div_le n h x ht⟩

/-- **Uniform symmetric dyadic difference-quotient bound**: for every `n : ℕ`, there exists a
positive constant `C > 0` independent of `h, x : X` bounding the supremum of
`|((‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)|` over
`t ∈ [-1, 1] \ {0}` by `C * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n))`. -/
theorem exists_const_sup_abs_dyadic_symm_div_le (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h x : X,
      sSup ((fun t : ℝ ↦
        |((‖x + t • h‖ ^ (2 ^ n) + ‖x - t • h‖ ^ (2 ^ n) - 2 * ‖x‖ ^ (2 ^ n)) / t)|) ''
        (Set.Icc (-1) 1 \ {0})) ≤ C * (‖x‖ ^ (2 ^ n) + ‖h‖ ^ (2 ^ n)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_abs_dyadic_symm_div_le X n
  refine ⟨C, hC_pos, fun h x ↦ csSup_le (nonempty_Icc_neg_one_one_diff_zero.image _) ?_⟩
  rintro _ ⟨t, ht, rfl⟩; exact hC h x ht

end UniformDyadicBound

/-! ### Separable subspace reduction for dual Gâteaux smoothness -/

section DualSeparableReduction

private lemma exists_strongDual_comp_linearIsometry_norm_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (i : E →ₗᵢ[𝕜] F) (φ : StrongDual 𝕜 E) :
    ∃ Φ : StrongDual 𝕜 F, Φ.comp i.toContinuousLinearMap = φ ∧ ‖Φ‖ = ‖φ‖ := by
  let p : Submodule 𝕜 F := LinearMap.range i.toLinearMap
  have hwd : ∀ {x₁ x₂ : E}, i x₁ = i x₂ → φ x₁ = φ x₂ := by
    intro x₁ x₂ hix
    have hnorm0 : ‖x₁ - x₂‖ = 0 := by
      rw [← i.norm_map (x₁ - x₂), map_sub, hix, sub_self, norm_zero]
    have hle0 : ‖φ x₁ - φ x₂‖ ≤ 0 := by
      rw [← map_sub]; simpa [hnorm0] using φ.le_opNorm (x₁ - x₂)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  have hex : ∀ y : p, ∃ x : E, i x = (y : F) := fun y ↦ y.2
  choose pre hpre using hex
  let ψ_lin : p →ₗ[𝕜] 𝕜 :=
    { toFun := fun y ↦ φ (pre y)
      map_add' := fun y₁ y₂ ↦ by
        have hsum : i (pre (y₁ + y₂)) = i (pre y₁ + pre y₂) := by
          rw [hpre, map_add, hpre, hpre]; rfl
        rw [hwd hsum, map_add]
      map_smul' := fun c y ↦ by
        have hsm : i (pre (c • y)) = i (c • pre y) := by rw [hpre, map_smul, hpre]; rfl
        simp [hwd hsm] }
  have hψ_bound : ∀ y : p, ‖ψ_lin y‖ ≤ ‖φ‖ * ‖y‖ := fun y ↦ by
    change ‖φ (pre y)‖ ≤ ‖φ‖ * ‖(y : F)‖; rw [← hpre y, i.norm_map]; exact φ.le_opNorm (pre y)
  let ψ : StrongDual 𝕜 p := ψ_lin.mkContinuous ‖φ‖ hψ_bound
  have hψ_apply : ∀ x : E, ψ ⟨i x, ⟨x, rfl⟩⟩ = φ x := fun x ↦ hwd (hpre ⟨i x, ⟨x, rfl⟩⟩)
  have hψ_norm : ‖ψ‖ = ‖φ‖ :=
    le_antisymm (ψ_lin.mkContinuous_norm_le (norm_nonneg φ) hψ_bound)
      (φ.opNorm_le_bound (norm_nonneg ψ) fun x ↦ by
        simpa [hψ_apply x, i.norm_map] using ψ.le_opNorm ⟨i x, ⟨x, rfl⟩⟩)
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq p ψ
  refine ⟨Φ, ?_, hΦ_norm.trans hψ_norm⟩
  ext x; change Φ (i x) = φ x; exact (hΦ_ext ⟨i x, ⟨x, rfl⟩⟩).trans (hψ_apply x)

private lemma norm_comp_linearIsometry_le {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (i : E →ₗᵢ[𝕜] F) (Φ : StrongDual 𝕜 F) :
    ‖Φ.comp i.toContinuousLinearMap‖ ≤ ‖Φ‖ :=
  (Φ.comp i.toContinuousLinearMap).opNorm_le_bound (norm_nonneg Φ) fun x ↦ by
    simpa [i.norm_map] using Φ.le_opNorm (i x)

/-- **Linear isometric pullback of dual Gâteaux smoothness**: if `i : E →ₗᵢ[𝕜] F` is a linear
isometry over `RCLike 𝕜` and `StrongDual 𝕜 F` has a Gâteaux differentiable norm, then
`StrongDual 𝕜 E` also has a Gâteaux differentiable norm. -/
theorem isGateauxDifferentiableNorm_strongDual_of_linearIsometry {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (i : E →ₗᵢ[𝕜] F) (hF : IsGateauxDifferentiableNorm (StrongDual 𝕜 F)) :
    IsGateauxDifferentiableNorm (StrongDual 𝕜 E) := by
  rw [isGateauxDifferentiableNorm_iff_tendsto_symm_nhdsGT] at hF ⊢
  intro f₁ hf₁ g₁
  obtain ⟨f, hf_comp, hf_norm⟩ := exists_strongDual_comp_linearIsometry_norm_eq i f₁
  obtain ⟨g, hg_comp, -⟩ := exists_strongDual_comp_linearIsometry_norm_eq i g₁
  have hf_ne : f ≠ 0 := fun h0 ↦ hf₁ (by rw [h0] at hf_comp; simpa using hf_comp.symm)
  refine squeeze_zero' ?_ ?_ (hF f hf_ne g)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hnonneg : 0 ≤ ‖f₁ + t • g₁‖ + ‖f₁ - t • g₁‖ - 2 * ‖f₁‖ :=
      sub_nonneg.mpr (by simpa [pow_zero, pow_one] using two_mul_norm_pow_two_pow_le_add 0 f₁ g₁ t)
    exact div_nonneg hnonneg ht.le
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hadd_comp : (f + t • g).comp i.toContinuousLinearMap = f₁ + t • g₁ := by
      ext x; simp [DFunLike.congr_fun hf_comp x, DFunLike.congr_fun hg_comp x]
    have hsub_comp : (f - t • g).comp i.toContinuousLinearMap = f₁ - t • g₁ := by
      ext x; simp [DFunLike.congr_fun hf_comp x, DFunLike.congr_fun hg_comp x]
    have hpos_le : ‖f₁ + t • g₁‖ ≤ ‖f + t • g‖ :=
      hadd_comp ▸ norm_comp_linearIsometry_le i (f + t • g)
    have hneg_le : ‖f₁ - t • g₁‖ ≤ ‖f - t • g‖ :=
      hsub_comp ▸ norm_comp_linearIsometry_le i (f - t • g)
    exact div_le_div_of_nonneg_right (by linarith [hf_norm]) ht.le

private lemma sub_lt_norm_comp_subtypeL {𝕜 Z : Type*} [RCLike 𝕜] [SeminormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {Y : Submodule 𝕜 Z} {φ : StrongDual 𝕜 Z} {z : Z} (hzY : z ∈ Y)
    (hzn : ‖z‖ < 1) {δ : ℝ} (hval : ‖φ‖ - δ < ‖φ z‖) :
    ‖φ‖ - δ < ‖φ.comp Y.subtypeL‖ := by
  calc
    ‖φ‖ - δ < ‖φ z‖ := hval
    _ = ‖(φ.comp Y.subtypeL) ⟨z, hzY⟩‖ := rfl
    _ ≤ ‖φ.comp Y.subtypeL‖ * ‖(⟨z, hzY⟩ : Y)‖ := (φ.comp Y.subtypeL).le_opNorm ⟨z, hzY⟩
    _ ≤ ‖φ.comp Y.subtypeL‖ * 1 :=
      mul_le_mul_of_nonneg_left hzn.le (norm_nonneg (φ.comp Y.subtypeL))
    _ = ‖φ.comp Y.subtypeL‖ := mul_one _

/-- **Separable closed subspace reduction for dual Gâteaux smoothness**: for a normed space `Z`
over `RCLike 𝕜`, if `StrongDual 𝕜 Y` has a Gâteaux differentiable norm for every closed separable
`𝕜`-subspace `Y` of `Z`, then `StrongDual 𝕜 Z` has a Gâteaux differentiable norm. -/
theorem isGateauxDifferentiableNorm_strongDual_of_forall_separable_subspace {𝕜 Z : Type*}
    [RCLike 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (hsep : ∀ Y : Submodule 𝕜 Z, IsClosed (Y : Set Z) → TopologicalSpace.SeparableSpace Y →
      IsGateauxDifferentiableNorm (StrongDual 𝕜 Y)) :
    IsGateauxDifferentiableNorm (StrongDual 𝕜 Z) := by
  by_contra hnot
  rw [isGateauxDifferentiableNorm_iff_tendsto_symm_nhdsGT] at hnot
  push Not at hnot
  obtain ⟨f, hf_ne, g, hnot_lim⟩ := hnot
  let c : ℝ := NormedSpace.normTangentPos f g - NormedSpace.normTangentNeg f g
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hlim := tendsto_symm_norm_div_nhdsGT_zero f g
    rw [show NormedSpace.normTangentPos f g - NormedSpace.normTangentNeg f g = 0 from hc0] at hlim
    exact hnot_lim hlim
  have hc_pos : 0 < c :=
    lt_of_le_of_ne (sub_nonneg.mpr (NormedSpace.normTangentNeg_le_normTangentPos f g))
      (Ne.symm hc_ne)
  let step : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let tol : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  have hstep_pos : ∀ k : ℕ, 0 < step k := fun k ↦ by dsimp [step]; positivity
  have htol_pos : ∀ k : ℕ, 0 < tol k := fun k ↦ by dsimp [tol]; positivity
  choose z₀ hz₀_norm hz₀_val using fun k ↦
    f.exists_lt_apply_of_lt_opNorm (sub_lt_self ‖f‖ (htol_pos k))
  choose z₁ hz₁_norm hz₁_val using fun k ↦
    (f + step k • g).exists_lt_apply_of_lt_opNorm (sub_lt_self ‖f + step k • g‖ (htol_pos k))
  choose z₂ hz₂_norm hz₂_val using fun k ↦
    (f - step k • g).exists_lt_apply_of_lt_opNorm (sub_lt_self ‖f - step k • g‖ (htol_pos k))
  let S : Set Z := (Set.range z₀ ∪ Set.range z₁) ∪ Set.range z₂
  have hS_count : S.Countable :=
    ((Set.countable_range z₀).union (Set.countable_range z₁)).union (Set.countable_range z₂)
  let Y : Submodule 𝕜 Z := (Submodule.span 𝕜 S).topologicalClosure
  have hY_closed : IsClosed (Y : Set Z) := Submodule.isClosed_topologicalClosure _
  have hS_sub_Y : S ⊆ (Y : Set Z) :=
    Set.Subset.trans Submodule.subset_span (Submodule.le_topologicalClosure _)
  have hY_sep : TopologicalSpace.SeparableSpace Y := by
    have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
    have hY_isSep : TopologicalSpace.IsSeparable (Y : Set Z) := by
      change TopologicalSpace.IsSeparable (closure (Submodule.span 𝕜 S : Set Z))
      exact hS_count.isSeparable.span.closure
    exact hY_isSep.separableSpace
  have hz₀Y : ∀ k : ℕ, z₀ k ∈ Y := fun k ↦ hS_sub_Y (Or.inl (Or.inl ⟨k, rfl⟩))
  have hz₁Y : ∀ k : ℕ, z₁ k ∈ Y := fun k ↦ hS_sub_Y (Or.inl (Or.inr ⟨k, rfl⟩))
  have hz₂Y : ∀ k : ℕ, z₂ k ∈ Y := fun k ↦ hS_sub_Y (Or.inr ⟨k, rfl⟩)
  let fY : StrongDual 𝕜 Y := f.comp Y.subtypeL
  let gY : StrongDual 𝕜 Y := g.comp Y.subtypeL
  have hf_le_fY : ‖f‖ ≤ ‖fY‖ := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have htol_le_step : tol k ≤ step k := by
      dsimp [tol, step]
      have hge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hval : ‖f‖ - tol k < ‖fY‖ := sub_lt_norm_comp_subtypeL (hz₀Y k) (hz₀_norm k) (hz₀_val k)
    dsimp [step] at htol_le_step; linarith
  have hfY_norm : ‖fY‖ = ‖f‖ := le_antisymm (norm_comp_linearIsometry_le Y.subtypeₗᵢ f) hf_le_fY
  have hfY_ne : fY ≠ 0 := fun h0 ↦ hf_ne (norm_eq_zero.mp (by simpa [h0] using hfY_norm.symm))
  have hY_gateaux :=
    (isGateauxDifferentiableNorm_iff_tendsto_symm_nhdsGT.mp (hsep Y hY_closed hY_sep)) fY hfY_ne gY
  have hstep_tendsto : Filter.Tendsto step Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall hstep_pos⟩
  have hseq_zero := hY_gateaux.comp hstep_tendsto
  have hseq_lower_lim : Filter.Tendsto (fun k : ℕ ↦ c - 2 * step k) Filter.atTop (nhds c) := by
    simpa [step] using (tendsto_const_nhds (x := c)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
  have hseq_le :
      ∀ k : ℕ, c - 2 * step k ≤ (‖fY + step k • gY‖ + ‖fY - step k • gY‖ - 2 * ‖fY‖) / step k := by
    intro k
    have hadd_eq : (f + step k • g).comp Y.subtypeL = fY + step k • gY := by ext y; simp [fY, gY]
    have hsub_eq : (f - step k • g).comp Y.subtypeL = fY - step k • gY := by ext y; simp [fY, gY]
    have hpos_k : ‖f + step k • g‖ - tol k ≤ ‖fY + step k • gY‖ :=
      hadd_eq ▸ (sub_lt_norm_comp_subtypeL (hz₁Y k) (hz₁_norm k) (hz₁_val k)).le
    have hneg_k : ‖f - step k • g‖ - tol k ≤ ‖fY - step k • gY‖ :=
      hsub_eq ▸ (sub_lt_norm_comp_subtypeL (hz₂Y k) (hz₂_norm k) (hz₂_val k)).le
    have hc_le_k := symm_norm_div_ge_tangent_diff f g (hstep_pos k)
    have htol_div : 2 * tol k / step k = 2 * step k := by
      dsimp [tol, step]; have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    have hnum_le : (‖f + step k • g‖ + ‖f - step k • g‖ - 2 * ‖f‖) - 2 * tol k ≤
        ‖fY + step k • gY‖ + ‖fY - step k • gY‖ - 2 * ‖fY‖ := by linarith [hfY_norm]
    have hdiv_le := div_le_div_of_nonneg_right hnum_le (hstep_pos k).le
    rw [sub_div, htol_div] at hdiv_le; linarith
  have hc_le_zero : c ≤ 0 :=
    le_of_tendsto_of_tendsto hseq_lower_lim hseq_zero (Filter.Eventually.of_forall hseq_le)
  linarith

/-- **Separable subspace characterization of dual Gâteaux smoothness**: for a normed space `Z`
over `RCLike 𝕜`, `StrongDual 𝕜 Z` has a Gâteaux differentiable norm if and only if `StrongDual 𝕜 Y`
has a Gâteaux differentiable norm for every closed separable `𝕜`-subspace `Y` of `Z`. -/
theorem isGateauxDifferentiableNorm_strongDual_iff_forall_separable_subspace {𝕜 Z : Type*}
    [RCLike 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    IsGateauxDifferentiableNorm (StrongDual 𝕜 Z) ↔
      ∀ Y : Submodule 𝕜 Z, IsClosed (Y : Set Z) → TopologicalSpace.SeparableSpace Y →
        IsGateauxDifferentiableNorm (StrongDual 𝕜 Y) :=
  ⟨fun hZ Y _ _ ↦ isGateauxDifferentiableNorm_strongDual_of_linearIsometry Y.subtypeₗᵢ hZ,
    isGateauxDifferentiableNorm_strongDual_of_forall_separable_subspace⟩

end DualSeparableReduction

/-! ### Canonical Hilbert-dual and `ℓ^∞₂` benchmark witnesses -/

section Benchmarks

/-- Every complete inner product space `H` over `RCLike 𝕜` has a Gâteaux differentiable dual norm
`IsGateauxDifferentiableNorm (StrongDual 𝕜 H)` via the Fréchet--Riesz isometric equivalence. -/
theorem isGateauxDifferentiableNorm_strongDual_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    IsGateauxDifferentiableNorm (StrongDual 𝕜 H) := by
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
  have : IsScalarTower ℝ 𝕜 H := IsScalarTower.restrictScalars ℝ 𝕜 H
  let eDual : H ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 H := InnerProductSpace.toDual 𝕜 H
  let eℝ : H ≃ₗᵢ[ℝ] StrongDual 𝕜 H :=
    { toFun := eDual, invFun := eDual.symm, left_inv := eDual.left_inv,
      right_inv := eDual.right_inv, map_add' := eDual.map_add, norm_map' := eDual.norm_map,
      map_smul' := fun c x ↦ by
        change eDual ((algebraMap ℝ 𝕜 c) • x) = c • eDual x; rw [eDual.map_smulₛₗ]; simp }
  exact (isGateauxDifferentiableNorm_iff_of_linearIsometryEquiv eℝ).mp
    (isGateauxDifferentiableNorm_iff_isSmoothNorm.mpr
      (NormedSpace.isSmoothNorm_of_innerProductSpace 𝕜))

/-- Non-vacuous infinite-dimensional complex dual benchmark: the strong dual of the complex
sequence space `ℓ²(ℕ, ℂ)` has a Gâteaux differentiable norm. -/
theorem isGateauxDifferentiableNorm_strongDual_lp_complex_two :
    IsGateauxDifferentiableNorm (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  isGateauxDifferentiableNorm_strongDual_of_innerProductSpace

/-- Hypothesis-sharpness witness: `Fin 2 → ℝ` with the supremum norm does not satisfy
`IsGateauxDifferentiableNorm`, and hence fails the dyadic unit-sphere limit at every exponent
`2 ^ n`. -/
theorem not_isGateauxDifferentiableNorm_pi_fin_two : ¬ IsGateauxDifferentiableNorm (Fin 2 → ℝ) := by
  rw [isGateauxDifferentiableNorm_iff_isSmoothNorm]; exact NormedSpace.not_isSmoothNorm_pi_fin_two

end Benchmarks

end Papers.arxiv_2209_02773
