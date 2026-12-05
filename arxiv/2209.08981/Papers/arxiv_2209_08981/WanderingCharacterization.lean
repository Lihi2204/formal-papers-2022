/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunhua Sun, Anjian Xu, "Characterizations
   of functions in wandering subspaces of the Bergman Shift via the Hardy space of the Bidisc",
   arXiv:2209.08981 (arXiv:2209.08981v1), https://arxiv.org/abs/2209.08981v1, DOI:
   https://doi.org/10.1007/s11425-022-2011-6. Original paper copyright (c) 2022 Shunhua Sun,
   Anjian Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08981.BidiskModel

import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Characterizations of Functions in Wandering Subspaces of the Bergman Shift

Formalizes the boundary orbit-series characterization of wandering vectors and wandering subspaces
of the Bergman shift (Equation (1), Theorems 2.2 and 2.3, Corollary 2.4, Remark 2.5, and Corollary
2.11) of Shunhua Sun and Anjian Xu, *Characterizations of functions in wandering subspaces of the
Bergman Shift via the Hardy space of the Bidisc* (`arXiv:2209.08981v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2209_08981`:

* `sliceOrbit`, `hasSum_norm_sq_sliceOrbit`,
  `ae_summable_sliceOrbit_norm_sq`, `ae_summable_sliceOrbit_mul_star`:
  boundary backward-shift orbit slices $T_w^{* j} q(0, \cdot) \in H^2(\mathbb{T})$, norm-square
  Parseval identity, and almost-everywhere absolute summability on $\mathbb{T}$.
* `orbitCrossTermLp`, `boundaryOrbitCrossLp`,
  `hasSum_boundaryOrbitCrossLp`, `coeFn_boundaryOrbitCrossLp_ae`,
  `fourierCoeff_boundaryOrbitCrossLp_neg_nat`,
  `fourierCoeff_boundaryOrbitCrossLp_nat`:
  norm-convergent $L^1(\mathbb{T})$ cross-series $\sum_{j=0}^\infty T_w^{* j} q_1(0, \cdot)
  \overline{T_w^{* j} q_2(0, \cdot)}$, almost-everywhere pointwise representation, sesquilinearity,
  and Fourier-coefficient master formulas against powers of
  `Papers.arxiv_2209_08981.bergmanCompression`.
* `HasConstBoundaryOrbitSq`,
  `hasConstBoundaryOrbitSq_iff_boundaryOrbitCrossLp_eq_const`,
  `hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero`,
  `hasConstBoundaryOrbitSq_of_mem_wanderingSubspace`,
  `ae_tsum_sliceOrbit_norm_sq_eq_of_mem_wanderingSubspace`:
  Equation (1) and Theorem 2.2 characterizing wandering vectors by almost-everywhere constant
  boundary orbit square sums.
* `forall_mem_span_pair_hasConstBoundaryOrbitSq_iff`,
  `exists_minimal_invariant_wanderingSubspace_eq`,
  `exists_invariant_wanderingSubspace_eq_iff`,
  `exists_invariant_wanderingSubspace_eq_iff_mem_range_boundaryLp_one`:
  Remark 2.5 polarization, Theorem 2.3 minimal invariant subspace realization, Corollary 2.4
  wandering subspace characterization, and Corollary 2.11 $H^1(\mathbb{D})$ cross-series criterion.

## Source correspondence

In `main.tex`:
* Equation (1) & Theorem 2.2 (`lines 124–138`): `HasConstBoundaryOrbitSq`,
  `hasConstBoundaryOrbitSq_of_mem_wanderingSubspace`,
  `ae_tsum_sliceOrbit_norm_sq_eq_of_mem_wanderingSubspace`.
* Theorem 2.3 (`lines 141–157`): `exists_minimal_invariant_wanderingSubspace_eq`.
* Corollary 2.4 (`lines 160–163`): `exists_invariant_wanderingSubspace_eq_iff`.
* Remark 2.5 (`lines 164–167`): `forall_mem_span_pair_hasConstBoundaryOrbitSq_iff`,
  `ae_tsum_sliceOrbit_mul_star_eq_inner_of_forall_hasConstBoundaryOrbitSq`.
* Corollary 2.11 (`lines 241–255`):
  `exists_invariant_wanderingSubspace_eq_iff_mem_range_boundaryLp_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory UnitAddTorus Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2209_08981

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

/-! ### Section 1: Boundary Backward-Shift Orbit Series -/

section BoundaryOrbitSeries

/-- The `j`-th backward-shift boundary Hardy slice $T_w^{* j} q(0, \cdot) \in H^2(\mathbb{T})$ of
`q : SymmetricBidiskSpace`. -/
def sliceOrbit (q : SymmetricBidiskSpace) (j : ℕ) : TauCeti.HardySpace :=
  (TauCeti.hardyBackwardShift ^ j) (bidiskSliceZero (q : PolydiskHardySpace (Fin 2)))

/-- Definitional expansion of `sliceOrbit`. -/
theorem sliceOrbit_def (q : SymmetricBidiskSpace) (j : ℕ) :
    sliceOrbit q j =
      (TauCeti.hardyBackwardShift ^ j) (bidiskSliceZero (q : PolydiskHardySpace (Fin 2))) := by
  rfl

@[simp]
theorem sliceOrbit_zero (q : SymmetricBidiskSpace) :
    sliceOrbit q 0 = bidiskSliceZero (q : PolydiskHardySpace (Fin 2)) := by
  simp [sliceOrbit_def]

/-- Recurrence relation `sliceOrbit q (j + 1) = hardyBackwardShift (sliceOrbit q j)`. -/
theorem sliceOrbit_succ (q : SymmetricBidiskSpace) (j : ℕ) :
    sliceOrbit q (j + 1) = TauCeti.hardyBackwardShift (sliceOrbit q j) := by
  rw [sliceOrbit_def, sliceOrbit_def, pow_succ', mul_apply_eq_comp]

/-- `sliceOrbit` is additive in `q`. -/
@[simp]
theorem sliceOrbit_add (q₁ q₂ : SymmetricBidiskSpace) (j : ℕ) :
    sliceOrbit (q₁ + q₂) j = sliceOrbit q₁ j + sliceOrbit q₂ j := by
  simp [sliceOrbit_def, map_add]

/-- `sliceOrbit` commutes with complex scalar multiplication. -/
@[simp]
theorem sliceOrbit_smul (c : ℂ) (q : SymmetricBidiskSpace) (j : ℕ) :
    sliceOrbit (c • q) j = c • sliceOrbit q j := by
  simp [sliceOrbit_def, map_smul]

/-- For `q : SymmetricBidiskSpace`, `sliceOrbit q j` coincides with the `j`-th `bidiskToLpHardy`
fiber of `q`. -/
theorem sliceOrbit_eq_bidiskToLpHardy (q : SymmetricBidiskSpace) (j : ℕ) :
    sliceOrbit q j = bidiskToLpHardy (q : PolydiskHardySpace (Fin 2)) j :=
  (bidiskToLpHardy_coe_symmetricBidiskSpace q j).symm

/-- Inner-product Parseval identity along `sliceOrbit`. -/
theorem hasSum_inner_sliceOrbit (q₁ q₂ : SymmetricBidiskSpace) :
    HasSum (fun j : ℕ ↦ ⟪sliceOrbit q₁ j, sliceOrbit q₂ j⟫_ℂ) ⟪q₁, q₂⟫_ℂ := by
  simpa only [sliceOrbit_def] using
    SymmetricBidiskSpace.hasSum_inner_backwardShift_sliceZero q₁ q₂

/-- Norm-square Parseval identity: $\sum_{j=0}^\infty \|T_w^{* j} q(0, \cdot)\|_{H^2(\mathbb{T})}^2
= \|q\|_{\mathcal{H}}^2$. -/
theorem hasSum_norm_sq_sliceOrbit (q : SymmetricBidiskSpace) :
    HasSum (fun j : ℕ ↦ ‖sliceOrbit q j‖ ^ 2) (‖q‖ ^ 2) := by
  have hre := Complex.reCLM.hasSum (hasSum_inner_sliceOrbit q q)
  have hrhs : Complex.reCLM ⟪q, q⟫_ℂ = ‖q‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [hrhs] at hre
  refine hre.congr_fun fun j ↦ ?_
  rw [Complex.reCLM_apply, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma integrable_lp_norm_sq (f : Lp ℂ 2 μT) :
    Integrable (fun w : UnitAddCircle ↦ ‖(f : UnitAddCircle → ℂ) w‖ ^ 2) μT :=
  (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) f f)).congr
    (Eventually.of_forall fun w ↦ by
      dsimp only [Function.comp_apply]
      rw [Complex.reCLM_apply, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)])

/-- Almost everywhere on `UnitAddCircle`, the squared moduli of the backward-shift orbit slices
`sliceOrbit q j` are summable. -/
theorem ae_summable_sliceOrbit_norm_sq (q : SymmetricBidiskSpace) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      Summable (fun j : ℕ ↦
        ‖((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          UnitAddCircle → ℂ) w‖ ^ 2) := by
  let u : ℕ → UnitAddCircle → ℝ := fun j w ↦
    ‖((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w‖ ^ 2
  have hu_meas : ∀ j : ℕ, AEMeasurable (fun w ↦ ENNReal.ofReal (u j w)) μT := fun j ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (integrable_lp_norm_sq (sliceOrbit q j : Lp ℂ 2 μT)).aestronglyMeasurable.aemeasurable
  have hu_lint : ∀ j : ℕ, ∫⁻ w, ENNReal.ofReal (u j w) ∂μT =
      ENNReal.ofReal (‖sliceOrbit q j‖ ^ 2) := fun j ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_lp_norm_sq _)
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
      Lp.integral_norm_sq_eq_norm_sq (sliceOrbit q j : Lp ℂ 2 μT), Submodule.norm_coe]
  have htsum_ne_top : (∫⁻ w, ∑' j : ℕ, ENNReal.ofReal (u j w) ∂μT) ≠ ∞ := by
    rw [lintegral_tsum hu_meas]
    simp_rw [hu_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (hasSum_norm_sq_sliceOrbit q).summable]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hu_meas) htsum_ne_top] with w hw
  exact (ENNReal.summable_toReal hw.ne).congr fun j ↦ ENNReal.toReal_ofReal (sq_nonneg _)

/-- Almost everywhere on `UnitAddCircle`, the pairwise boundary orbit cross-series
`j ↦ (sliceOrbit q₁ j w) * star (sliceOrbit q₂ j w)` is norm-summable. -/
theorem ae_summable_norm_sliceOrbit_mul_star (q₁ q₂ : SymmetricBidiskSpace) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      Summable (fun j : ℕ ↦
        ‖((sliceOrbit q₁ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w *
          star (((sliceOrbit q₂ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w)‖) := by
  filter_upwards [ae_summable_sliceOrbit_norm_sq q₁,
    ae_summable_sliceOrbit_norm_sq q₂] with w h₁ h₂
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (h₁.add h₂)
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖((sliceOrbit q₁ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w‖ -
    ‖((sliceOrbit q₂ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w‖)]

/-- Almost everywhere on `UnitAddCircle`, the pairwise boundary orbit cross-series
`j ↦ (sliceOrbit q₁ j w) * star (sliceOrbit q₂ j w)` is summable. -/
theorem ae_summable_sliceOrbit_mul_star (q₁ q₂ : SymmetricBidiskSpace) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      Summable (fun j : ℕ ↦
        ((sliceOrbit q₁ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          UnitAddCircle → ℂ) w *
          star (((sliceOrbit q₂ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w)) :=
  (ae_summable_norm_sliceOrbit_mul_star q₁ q₂).mono fun _ hw ↦ hw.of_norm

private lemma integrable_mul_star_lp (f g : Lp ℂ 2 μT) :
    Integrable (fun w : UnitAddCircle ↦
      (f : UnitAddCircle → ℂ) w * star ((g : UnitAddCircle → ℂ) w)) μT :=
  (L2.integrable_inner (𝕜 := ℂ) g f).congr (Eventually.of_forall fun w ↦ by
    dsimp only; rw [RCLike.inner_apply, Complex.star_def, mul_comm])

private lemma memLp_orbitCrossTerm (q₁ q₂ : SymmetricBidiskSpace) (j : ℕ) :
    MemLp (fun w : UnitAddCircle ↦
      ((sliceOrbit q₁ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w *
        star (((sliceOrbit q₂ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w))
      (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure := by
  rw [ENNReal.ofReal_one, PolydiscHardyCore.unitCircleMeasure_def, memLp_one_iff_integrable]
  exact integrable_mul_star_lp (sliceOrbit q₁ j : Lp ℂ 2 μT) (sliceOrbit q₂ j : Lp ℂ 2 μT)

/-- The `j`-th $L^1(\mathbb{T})$ cross-term
$w \mapsto T_w^{* j} q_1(0, w)\,\overline{T_w^{* j} q_2(0, w)}$ in
`Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure`. -/
def orbitCrossTermLp (q₁ q₂ : SymmetricBidiskSpace) (j : ℕ) :
    Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure :=
  (memLp_orbitCrossTerm q₁ q₂ j).toLp _

private lemma coeFn_orbitCrossTermLp_haar (q₁ q₂ : SymmetricBidiskSpace) (j : ℕ) :
    (orbitCrossTermLp q₁ q₂ j : UnitAddCircle → ℂ) =ᵐ[μT]
      fun w ↦ ((sliceOrbit q₁ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w *
        star (((sliceOrbit q₂ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w) :=
  (memLp_orbitCrossTerm q₁ q₂ j).coeFn_toLp

private lemma integrable_haar_of_lp_one
    (u : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure) :
    Integrable (u : UnitAddCircle → ℂ) μT := by
  let uf : UnitAddCircle → ℂ := (u : UnitAddCircle → ℂ)
  have hm : MemLp uf (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure := Lp.memLp u
  rwa [ENNReal.ofReal_one, PolydiscHardyCore.unitCircleMeasure_def, memLp_one_iff_integrable] at hm

private lemma integral_norm_eq_norm_of_lp_one
    (u : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure) :
    ∫ w, ‖(u : UnitAddCircle → ℂ) w‖ ∂μT = ‖u‖ := by
  let uf : UnitAddCircle → ℂ := (u : UnitAddCircle → ℂ)
  have hint := integrable_haar_of_lp_one u
  have heLp : eLpNorm uf (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure =
      eLpNorm uf 1 μT := by
    rw [ENNReal.ofReal_one, PolydiscHardyCore.unitCircleMeasure_def]
  change ∫ w, ‖uf w‖ ∂μT = ‖u‖
  rw [Lp.norm_def, heLp, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

private lemma norm_orbitCrossTermLp_le (q₁ q₂ : SymmetricBidiskSpace) (j : ℕ) :
    ‖orbitCrossTermLp q₁ q₂ j‖ ≤ ‖sliceOrbit q₁ j‖ * ‖sliceOrbit q₂ j‖ := by
  let f : Lp ℂ 2 μT := (sliceOrbit q₁ j : Lp ℂ 2 μT)
  let g : Lp ℂ 2 μT := (sliceOrbit q₂ j : Lp ℂ 2 μT)
  let u₁ : Lp ℝ 2 μT := (Lp.memLp f).norm.toLp (fun w ↦ ‖f w‖)
  let u₂ : Lp ℝ 2 μT := (Lp.memLp g).norm.toLp (fun w ↦ ‖g w‖)
  have hu₁_norm : ‖u₁‖ = ‖sliceOrbit q₁ j‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def, Submodule.norm_coe]
  have hu₂_norm : ‖u₂‖ = ‖sliceOrbit q₂ j‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def, Submodule.norm_coe]
  have hint_eq : ‖orbitCrossTermLp q₁ q₂ j‖ = ⟪u₁, u₂⟫_ℝ := by
    rw [← integral_norm_eq_norm_of_lp_one, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_orbitCrossTermLp_haar q₁ q₂ j,
      (Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with w hw h₁ h₂
    rw [hw, norm_mul, norm_star, RCLike.inner_apply, conj_trivial, h₁, h₂, mul_comm]
  rw [hint_eq, ← hu₁_norm, ← hu₂_norm]
  exact real_inner_le_norm u₁ u₂

private lemma summable_norm_orbitCrossTermLp (q₁ q₂ : SymmetricBidiskSpace) :
    Summable (fun j : ℕ ↦ ‖orbitCrossTermLp q₁ q₂ j‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((hasSum_norm_sq_sliceOrbit q₁).summable.add (hasSum_norm_sq_sliceOrbit q₂).summable)
  refine (norm_orbitCrossTermLp_le q₁ q₂ j).trans ?_
  nlinarith [sq_nonneg (‖sliceOrbit q₁ j‖ - ‖sliceOrbit q₂ j‖)]

private lemma summable_orbitCrossTermLp (q₁ q₂ : SymmetricBidiskSpace) :
    Summable (fun j : ℕ ↦ orbitCrossTermLp q₁ q₂ j) :=
  (summable_norm_orbitCrossTermLp q₁ q₂).of_norm

/-- The norm-convergent $L^1(\mathbb{T})$ boundary cross-series
$\sum_{j=0}^\infty T_w^{* j} q_1(0, \cdot)\,\overline{T_w^{* j} q_2(0, \cdot)}$ in
`Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure`. -/
def boundaryOrbitCrossLp (q₁ q₂ : SymmetricBidiskSpace) :
    Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure :=
  ∑' j : ℕ, orbitCrossTermLp q₁ q₂ j

/-- Definitional expansion of `boundaryOrbitCrossLp`. -/
theorem boundaryOrbitCrossLp_def (q₁ q₂ : SymmetricBidiskSpace) :
    boundaryOrbitCrossLp q₁ q₂ = ∑' j : ℕ, orbitCrossTermLp q₁ q₂ j := by
  rfl

/-- `boundaryOrbitCrossLp q₁ q₂` is the unconditional norm-convergent sum of
`orbitCrossTermLp q₁ q₂ j` in $L^1(\mathbb{T})$. -/
theorem hasSum_boundaryOrbitCrossLp (q₁ q₂ : SymmetricBidiskSpace) :
    HasSum (fun j : ℕ ↦ orbitCrossTermLp q₁ q₂ j) (boundaryOrbitCrossLp q₁ q₂) :=
  (summable_orbitCrossTermLp q₁ q₂).hasSum

private def fourierCoeffLpOneCLM (n : ℤ) :
    Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ fourierCoeff (u : UnitAddCircle → ℂ) n
      map_add' := fun u v ↦ by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_add u v)) n, fourierCoeff, fourierCoeff,
          fourierCoeff, ← integral_add ((integrable_haar_of_lp_one u).fourier_smul (-n))
            ((integrable_haar_of_lp_one v).fourier_smul (-n))]
        exact congrArg (integral μT) (funext fun _ ↦ smul_add _ _ _)
      map_smul' := fun c u ↦ by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c u)) n, RingHom.id_apply,
          fourierCoeff, fourierCoeff, ← integral_smul]
        exact congrArg (integral μT) (funext fun w ↦ by
          dsimp only [Pi.smul_apply]
          rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm]) }
    1 fun u ↦ by
      change ‖fourierCoeff (u : UnitAddCircle → ℂ) n‖ ≤ 1 * ‖u‖
      rw [one_mul, fourierCoeff, ← integral_norm_eq_norm_of_lp_one u]
      refine (norm_integral_le_integral_norm _).trans_eq (congrArg (integral _) (funext fun _ ↦ ?_))
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]

private lemma hasSum_fourierCoeff_boundaryOrbitCrossLp (q₁ q₂ : SymmetricBidiskSpace) (n : ℤ) :
    HasSum (fun j : ℕ ↦ fourierCoeff (orbitCrossTermLp q₁ q₂ j : UnitAddCircle → ℂ) n)
      (fourierCoeff (boundaryOrbitCrossLp q₁ q₂ : UnitAddCircle → ℂ) n) :=
  (fourierCoeffLpOneCLM n).hasSum (hasSum_boundaryOrbitCrossLp q₁ q₂)

/-- Almost everywhere on `UnitAddCircle`, `boundaryOrbitCrossLp q₁ q₂` equals the pointwise sum
$\sum_{j=0}^\infty T_w^{* j} q_1(0, w)\,\overline{T_w^{* j} q_2(0, w)}$. -/
theorem coeFn_boundaryOrbitCrossLp_ae (q₁ q₂ : SymmetricBidiskSpace) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      (boundaryOrbitCrossLp q₁ q₂ : UnitAddCircle → ℂ) w =
        ∑' j : ℕ,
          ((sliceOrbit q₁ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w *
            star (((sliceOrbit q₂ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
              UnitAddCircle → ℂ) w) := by
  let term : ℕ → UnitAddCircle → ℂ := fun j w ↦
    ((sliceOrbit q₁ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w *
      star (((sliceOrbit q₂ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w)
  let pwSum : UnitAddCircle → ℂ := fun w ↦ ∑' j : ℕ, term j w
  have hterm_int : ∀ j : ℕ, Integrable (term j) μT := fun j ↦
    integrable_mul_star_lp (sliceOrbit q₁ j : Lp ℂ 2 μT) (sliceOrbit q₂ j : Lp ℂ 2 μT)
  have hsum_int_norm : Summable fun j : ℕ ↦ ∫ w, ‖term j w‖ ∂μT := by
    refine (summable_norm_orbitCrossTermLp q₁ q₂).congr fun j ↦ ?_
    rw [← integral_norm_eq_norm_of_lp_one]
    exact integral_congr_ae ((coeFn_orbitCrossTermLp_haar q₁ q₂ j).mono fun w hw ↦
      congrArg norm hw)
  have hsum_enorm : (∑' j : ℕ, ∫⁻ w, ‖term j w‖ₑ ∂μT) ≠ ∞ := by
    have hpt : ∀ j : ℕ, ∫⁻ w, ‖term j w‖ₑ ∂μT = ENNReal.ofReal (∫ w, ‖term j w‖ ∂μT) := fun j ↦
      (ofReal_integral_norm_eq_lintegral_eNorm (hterm_int j)).symm
    simp_rw [hpt]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_int_norm]
    exact ENNReal.ofReal_ne_top
  have hpw_int : Integrable pwSum μT := by
    refine ⟨aestronglyMeasurable_iff_aemeasurable.mpr
      (AEMeasurable.tsum fun j ↦ (hterm_int j).aestronglyMeasurable.aemeasurable), ?_⟩
    calc (∫⁻ w, ‖pwSum w‖ₑ ∂μT)
        ≤ ∫⁻ w, ∑' j : ℕ, ‖term j w‖ₑ ∂μT :=
          lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' j : ℕ, ∫⁻ w, ‖term j w‖ₑ ∂μT :=
          lintegral_tsum fun j ↦ (hterm_int j).aestronglyMeasurable.eNorm
      _ < ∞ := hsum_enorm.lt_top
  refine (integrable_haar_of_lp_one (boundaryOrbitCrossLp q₁ q₂)).ae_eq_of_forall_fourierCoeff_eq
    hpw_int fun n ↦ ?_
  have hpw_fc : HasSum (fun j : ℕ ↦ fourierCoeff (term j) n) (fourierCoeff pwSum n) := by
    have hmul_int : ∀ j : ℕ, Integrable (fun w ↦ fourier (T := 1) (-n) w • term j w) μT :=
      fun j ↦ (hterm_int j).fourier_smul (-n)
    have hmul_sum : Summable fun j : ℕ ↦ ∫ w, ‖fourier (T := 1) (-n) w • term j w‖ ∂μT := by
      refine hsum_int_norm.congr fun j ↦ congrArg (integral μT) (funext fun w ↦ ?_)
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    have hdom := hasSum_integral_of_summable_integral_norm hmul_int hmul_sum
    have hrhs : ∫ w, (∑' j : ℕ, fourier (T := 1) (-n) w • term j w) ∂μT =
        fourierCoeff pwSum n := by
      rw [fourierCoeff]
      refine integral_congr_ae ((ae_summable_sliceOrbit_mul_star q₁ q₂).mono fun w _ ↦ ?_)
      dsimp only [pwSum]
      rw [smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ (smul_eq_mul _ _).symm
    rwa [hrhs] at hdom
  refine (hasSum_fourierCoeff_boundaryOrbitCrossLp q₁ q₂ n).unique (hpw_fc.congr_fun fun j ↦ ?_)
  exact congrFun (fourierCoeff_congr_ae (coeFn_orbitCrossTermLp_haar q₁ q₂ j)) n

/-- Left additivity of `boundaryOrbitCrossLp`. -/
@[simp]
theorem boundaryOrbitCrossLp_add_left (q₁ q₁' q₂ : SymmetricBidiskSpace) :
    boundaryOrbitCrossLp (q₁ + q₁') q₂ =
      boundaryOrbitCrossLp q₁ q₂ + boundaryOrbitCrossLp q₁' q₂ := by
  have hterm : ∀ j : ℕ, orbitCrossTermLp (q₁ + q₁') q₂ j =
      orbitCrossTermLp q₁ q₂ j + orbitCrossTermLp q₁' q₂ j := fun j ↦ by
    apply Lp.ext
    have hcoe_add : (((sliceOrbit (q₁ + q₁') j : TauCeti.HardySpace) : Lp ℂ 2 μT) :
        UnitAddCircle → ℂ) =ᵐ[μT]
        fun w ↦ ((sliceOrbit q₁ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w +
          ((sliceOrbit q₁' j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w := by
      rw [sliceOrbit_add, Submodule.coe_add]; exact Lp.coeFn_add _ _
    filter_upwards [coeFn_orbitCrossTermLp_haar (q₁ + q₁') q₂ j,
      Lp.coeFn_add (orbitCrossTermLp q₁ q₂ j) (orbitCrossTermLp q₁' q₂ j),
      coeFn_orbitCrossTermLp_haar q₁ q₂ j, coeFn_orbitCrossTermLp_haar q₁' q₂ j,
      hcoe_add] with w h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, add_mul, h₂, Pi.add_apply, h₃, h₄]
  exact (hasSum_boundaryOrbitCrossLp (q₁ + q₁') q₂).unique <|
    ((hasSum_boundaryOrbitCrossLp q₁ q₂).add (hasSum_boundaryOrbitCrossLp q₁' q₂)).congr_fun hterm

/-- Left complex homogeneity of `boundaryOrbitCrossLp`. -/
@[simp]
theorem boundaryOrbitCrossLp_smul_left (c : ℂ) (q₁ q₂ : SymmetricBidiskSpace) :
    boundaryOrbitCrossLp (c • q₁) q₂ = c • boundaryOrbitCrossLp q₁ q₂ := by
  have hterm : ∀ j : ℕ, orbitCrossTermLp (c • q₁) q₂ j =
      c • orbitCrossTermLp q₁ q₂ j := fun j ↦ by
    apply Lp.ext
    have hcoe_smul : (((sliceOrbit (c • q₁) j : TauCeti.HardySpace) : Lp ℂ 2 μT) :
        UnitAddCircle → ℂ) =ᵐ[μT]
        fun w ↦ c • ((sliceOrbit q₁ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w := by
      rw [sliceOrbit_smul, Submodule.coe_smul_of_tower]; exact Lp.coeFn_smul c _
    filter_upwards [coeFn_orbitCrossTermLp_haar (c • q₁) q₂ j,
      Lp.coeFn_smul c (orbitCrossTermLp q₁ q₂ j),
      coeFn_orbitCrossTermLp_haar q₁ q₂ j, hcoe_smul] with w h₁ h₂ h₃ h₄
    rw [h₁, h₄, smul_eq_mul, mul_assoc, h₂, Pi.smul_apply, smul_eq_mul, h₃]
  exact (hasSum_boundaryOrbitCrossLp (c • q₁) q₂).unique <|
    ((hasSum_boundaryOrbitCrossLp q₁ q₂).const_smul c).congr_fun hterm

/-- Swapping `q₁` and `q₂` conjugates `boundaryOrbitCrossLp`. -/
theorem boundaryOrbitCrossLp_swap_star (q₁ q₂ : SymmetricBidiskSpace) :
    boundaryOrbitCrossLp q₂ q₁ = star (boundaryOrbitCrossLp q₁ q₂) := by
  apply Lp.ext
  filter_upwards [coeFn_boundaryOrbitCrossLp_ae q₂ q₁,
    Lp.coeFn_star (boundaryOrbitCrossLp q₁ q₂),
    coeFn_boundaryOrbitCrossLp_ae q₁ q₂] with w h₂₁ hst h₁₂
  rw [h₂₁, hst, Pi.star_apply, h₁₂, Complex.star_def, Complex.conj_tsum]
  simp only [map_mul, Complex.conj_conj, mul_comm]

/-- Right additivity of `boundaryOrbitCrossLp`. -/
@[simp]
theorem boundaryOrbitCrossLp_add_right (q₁ q₂ q₂' : SymmetricBidiskSpace) :
    boundaryOrbitCrossLp q₁ (q₂ + q₂') =
      boundaryOrbitCrossLp q₁ q₂ + boundaryOrbitCrossLp q₁ q₂' := by
  rw [boundaryOrbitCrossLp_swap_star (q₂ + q₂') q₁, boundaryOrbitCrossLp_add_left, star_add,
    ← boundaryOrbitCrossLp_swap_star q₂ q₁, ← boundaryOrbitCrossLp_swap_star q₂' q₁]

/-- Right conjugate-linearity of `boundaryOrbitCrossLp`. -/
@[simp]
theorem boundaryOrbitCrossLp_smul_right (c : ℂ) (q₁ q₂ : SymmetricBidiskSpace) :
    boundaryOrbitCrossLp q₁ (c • q₂) = star c • boundaryOrbitCrossLp q₁ q₂ := by
  rw [boundaryOrbitCrossLp_swap_star (c • q₂) q₁, boundaryOrbitCrossLp_smul_left, star_smul,
    ← boundaryOrbitCrossLp_swap_star q₂ q₁]

/-- Diagonal boundary cross-series `boundaryOrbitCrossLp q q` is almost everywhere real-valued. -/
theorem ae_im_boundaryOrbitCrossLp_self_eq_zero (q : SymmetricBidiskSpace) :
    ∀ᵐ w ∂PolydiscHardyCore.unitCircleMeasure,
      ((boundaryOrbitCrossLp q q : UnitAddCircle → ℂ) w).im = 0 := by
  filter_upwards [coeFn_boundaryOrbitCrossLp_ae q q,
    ae_summable_sliceOrbit_norm_sq q] with w hw _
  have hreal : ∑' j : ℕ,
      ((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w *
        star (((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w) =
      ((∑' j : ℕ, ‖((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun _ ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hw, hreal, Complex.ofReal_im]

private lemma fourierCoeff_orbitCrossTermLp_neg_nat (q₁ q₂ : SymmetricBidiskSpace) (j k : ℕ) :
    fourierCoeff (orbitCrossTermLp q₁ q₂ j : UnitAddCircle → ℂ) (-(k : ℤ)) =
      ⟪sliceOrbit q₂ j, (TauCeti.hardyShift ^ k) (sliceOrbit q₁ j)⟫_ℂ := by
  rw [congrFun (fourierCoeff_congr_ae (coeFn_orbitCrossTermLp_haar q₁ q₂ j)) (-(k : ℤ)),
    fourierCoeff, neg_neg]
  change _ = ⟪(sliceOrbit q₂ j : Lp ℂ 2 μT),
    (((TauCeti.hardyShift ^ k) (sliceOrbit q₁ j) : TauCeti.HardySpace) : Lp ℂ 2 μT)⟫_ℂ
  rw [L2.inner_def, TauCeti.hardyShift_pow, TauCeti.coe_toeplitz_fourierLp_natCast_apply]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_fourierLp_smul (k : ℤ) (sliceOrbit q₁ j : Lp ℂ 2 μT)] with w hw
  rw [RCLike.inner_apply, hw, smul_eq_mul, Complex.star_def]; ring

/-- **Negative Fourier-coefficient master formula**: for all `q₁, q₂ : SymmetricBidiskSpace` and
`k : ℕ`, the `(-k)`-th Fourier coefficient of `boundaryOrbitCrossLp q₁ q₂` equals
`⟪q₂, (bergmanCompression ^ k) q₁⟫_ℂ`. -/
theorem fourierCoeff_boundaryOrbitCrossLp_neg_nat (q₁ q₂ : SymmetricBidiskSpace) (k : ℕ) :
    fourierCoeff (boundaryOrbitCrossLp q₁ q₂ : UnitAddCircle → ℂ) (-(k : ℤ)) =
      ⟪q₂, (bergmanCompression ^ k) q₁⟫_ℂ := by
  have hfc := hasSum_fourierCoeff_boundaryOrbitCrossLp q₁ q₂ (-(k : ℤ))
  simp_rw [fourierCoeff_orbitCrossTermLp_neg_nat] at hfc
  have hslice : HasSum
      (fun j : ℕ ↦ ⟪sliceOrbit q₂ j, (TauCeti.hardyShift ^ k) (sliceOrbit q₁ j)⟫_ℂ)
      ⟪(q₂ : PolydiskHardySpace (Fin 2)),
        (coordShift (Fin 2) 1 ^ k) (q₁ : PolydiskHardySpace (Fin 2))⟫_ℂ := by
    refine (hasSum_inner_bidiskToLpHardy (q₂ : PolydiskHardySpace (Fin 2))
      ((coordShift (Fin 2) 1 ^ k) (q₁ : PolydiskHardySpace (Fin 2)))).congr_fun fun j ↦ ?_
    rw [bidiskToLpHardy_coordShift_one_pow, ← sliceOrbit_eq_bidiskToLpHardy,
      ← sliceOrbit_eq_bidiskToLpHardy]
  rw [hfc.unique hslice, ← inner_conj_symm, ← inner_bergmanCompression_pow_left_one,
    inner_conj_symm]

/-- **Nonnegative Fourier-coefficient master formula**: for all `q₁, q₂ : SymmetricBidiskSpace`
and `k : ℕ`, the `k`-th Fourier coefficient of `boundaryOrbitCrossLp q₁ q₂` equals
`⟪(bergmanCompression ^ k) q₂, q₁⟫_ℂ`. -/
theorem fourierCoeff_boundaryOrbitCrossLp_nat (q₁ q₂ : SymmetricBidiskSpace) (k : ℕ) :
    fourierCoeff (boundaryOrbitCrossLp q₁ q₂ : UnitAddCircle → ℂ) (k : ℤ) =
      ⟪(bergmanCompression ^ k) q₂, q₁⟫_ℂ := by
  have hswap : (boundaryOrbitCrossLp q₁ q₂ : UnitAddCircle → ℂ) =ᵐ[μT]
      fun w ↦ star ((boundaryOrbitCrossLp q₂ q₁ : UnitAddCircle → ℂ) w) := by
    rw [boundaryOrbitCrossLp_swap_star q₂ q₁]; exact Lp.coeFn_star _
  rw [congrFun (fourierCoeff_congr_ae hswap) (k : ℤ)]
  have hconj : fourierCoeff (fun w ↦ star ((boundaryOrbitCrossLp q₂ q₁ : UnitAddCircle → ℂ) w))
      (k : ℤ) =
      starRingEnd ℂ (fourierCoeff (boundaryOrbitCrossLp q₂ q₁ : UnitAddCircle → ℂ) (-(k : ℤ))) := by
    rw [fourierCoeff, fourierCoeff, ← integral_conj]
    exact congrArg (integral μT) (funext fun _ ↦ by
      rw [neg_neg, smul_eq_mul, smul_eq_mul, map_mul, fourier_neg, RCLike.star_def])
  rw [hconj, fourierCoeff_boundaryOrbitCrossLp_neg_nat, inner_conj_symm]

/-- Zeroth Fourier coefficient of `boundaryOrbitCrossLp q₁ q₂`:
`fourierCoeff (boundaryOrbitCrossLp q₁ q₂) 0 = ⟪q₂, q₁⟫_ℂ`. -/
@[simp]
theorem fourierCoeff_boundaryOrbitCrossLp_zero (q₁ q₂ : SymmetricBidiskSpace) :
    fourierCoeff (boundaryOrbitCrossLp q₁ q₂ : UnitAddCircle → ℂ) 0 = ⟪q₂, q₁⟫_ℂ := by
  simpa using fourierCoeff_boundaryOrbitCrossLp_nat q₁ q₂ 0

end BoundaryOrbitSeries

/-! ### Section 2: Wandering Subspace Characterizations -/

section WanderingCharacterizations

/-- Boundary orbit square-sum constancy condition: there exists a real constant `c`
such that almost everywhere on `UnitAddCircle`, $\sum_{j=0}^\infty |T_w^{* j} q(0, w)|^2$ is
summable and equals `c`. -/
def HasConstBoundaryOrbitSq (q : SymmetricBidiskSpace) : Prop :=
  ∃ c : ℝ, ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
    Summable (fun j : ℕ ↦
      ‖((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        UnitAddCircle → ℂ) w‖ ^ 2) ∧
    (∑' j : ℕ,
      ‖((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        UnitAddCircle → ℂ) w‖ ^ 2) = c

/-- Unfolding equivalence for `HasConstBoundaryOrbitSq`. -/
theorem hasConstBoundaryOrbitSq_iff (q : SymmetricBidiskSpace) :
    HasConstBoundaryOrbitSq q ↔
      ∃ c : ℝ, ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
        Summable (fun j : ℕ ↦
          ‖((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w‖ ^ 2) ∧
        (∑' j : ℕ,
          ‖((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w‖ ^ 2) = c :=
  Iff.rfl

private lemma ae_tsum_norm_sq_eq_of_crossLp_eq_const {q : SymmetricBidiskSpace}
    (heq : boundaryOrbitCrossLp q q =
      Lp.const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure ((‖q‖ ^ 2 : ℝ) : ℂ)) :
    ∀ᵐ w ∂μT,
      Summable (fun j : ℕ ↦ ‖((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w‖ ^ 2) ∧
      (∑' j : ℕ, ‖((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w‖ ^ 2) = ‖q‖ ^ 2 := by
  have hae_eq : (boundaryOrbitCrossLp q q : UnitAddCircle → ℂ) =ᵐ[μT]
      fun _ : UnitAddCircle ↦ ((‖q‖ ^ 2 : ℝ) : ℂ) := by
    rw [heq]; exact Lp.coeFn_const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure _
  filter_upwards [ae_summable_sliceOrbit_norm_sq q,
    coeFn_boundaryOrbitCrossLp_ae q q, hae_eq] with w hsum hw hconst
  refine ⟨hsum, Complex.ofReal_inj.mp ?_⟩
  rw [Complex.ofReal_tsum]
  have hreal : ∑' j : ℕ,
      ((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w *
        star (((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w) =
      ∑' j : ℕ, ((‖((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w‖ ^ 2 : ℝ) : ℂ) :=
    tsum_congr fun _ ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact hreal.symm.trans (hw.symm.trans hconst)

/-- `HasConstBoundaryOrbitSq q` holds if and only if `boundaryOrbitCrossLp q q` equals the constant
$L^1(\mathbb{T})$ class `(‖q‖ ^ 2 : ℂ)`. -/
theorem hasConstBoundaryOrbitSq_iff_boundaryOrbitCrossLp_eq_const (q : SymmetricBidiskSpace) :
    HasConstBoundaryOrbitSq q ↔
      boundaryOrbitCrossLp q q =
        Lp.const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure (‖q‖ ^ 2 : ℂ) := by
  constructor
  · rintro ⟨c, hc⟩
    have hae_c : (boundaryOrbitCrossLp q q : UnitAddCircle → ℂ) =ᵐ[μT]
        fun _ : UnitAddCircle ↦ (c : ℂ) := by
      filter_upwards [coeFn_boundaryOrbitCrossLp_ae q q, hc] with w hw ⟨_, hsum⟩
      have hreal : ∑' j : ℕ,
          ((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w *
            star (((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w) =
          ((∑' j : ℕ, ‖((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        exact tsum_congr fun _ ↦ by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hw, hreal, hsum]
    have hc_eq : (c : ℂ) = (‖q‖ ^ 2 : ℂ) := by
      have hfc0 := congrFun (fourierCoeff_congr_ae hae_c) 0
      rw [fourierCoeff_boundaryOrbitCrossLp_zero, fourierCoeff_const, Pi.single_eq_same,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hfc0
      exact hfc0.symm
    apply Lp.ext
    filter_upwards [hae_c,
      Lp.coeFn_const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure (‖q‖ ^ 2 : ℂ)]
      with _ h₁ h₂
    exact h₁.trans (hc_eq.trans h₂.symm)
  · intro heq; refine ⟨‖q‖ ^ 2, ae_tsum_norm_sq_eq_of_crossLp_eq_const ?_⟩; simpa using heq

/-- Whenever `HasConstBoundaryOrbitSq q` holds, the almost-everywhere constant value of the
boundary orbit square sum equals `‖q‖ ^ 2`. -/
theorem ae_tsum_sliceOrbit_norm_sq_eq_norm_sq_of_hasConstBoundaryOrbitSq
    {q : SymmetricBidiskSpace} (hq : HasConstBoundaryOrbitSq q) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      Summable (fun j : ℕ ↦
        ‖((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          UnitAddCircle → ℂ) w‖ ^ 2) ∧
      (∑' j : ℕ,
        ‖((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          UnitAddCircle → ℂ) w‖ ^ 2) = ‖q‖ ^ 2 := by
  refine ae_tsum_norm_sq_eq_of_crossLp_eq_const ?_
  simpa using (hasConstBoundaryOrbitSq_iff_boundaryOrbitCrossLp_eq_const q).mp hq

/-- **Operator orthogonality equivalence**: `HasConstBoundaryOrbitSq q` holds if and only if `q` is
orthogonal to `(bergmanCompression ^ k) q` for every `k ≥ 1`. -/
theorem hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero
    (q : SymmetricBidiskSpace) :
    HasConstBoundaryOrbitSq q ↔ ∀ k : ℕ, 1 ≤ k → ⟪(bergmanCompression ^ k) q, q⟫_ℂ = 0 := by
  rw [hasConstBoundaryOrbitSq_iff_boundaryOrbitCrossLp_eq_const]
  set gc := Lp.const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure (‖q‖ ^ 2 : ℂ)
  have hgc_ae : (gc : UnitAddCircle → ℂ) =ᵐ[μT] fun _ : UnitAddCircle ↦ (‖q‖ ^ 2 : ℂ) :=
    Lp.coeFn_const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure (‖q‖ ^ 2 : ℂ)
  constructor
  · intro heq k hk
    rw [← fourierCoeff_boundaryOrbitCrossLp_nat q q k, heq,
      congrFun (fourierCoeff_congr_ae hgc_ae) (k : ℤ),
      fourierCoeff_const, Pi.single_eq_of_ne (by omega)]
  · intro hortho
    apply Lp.ext
    refine (integrable_haar_of_lp_one (boundaryOrbitCrossLp q q)).ae_eq_of_forall_fourierCoeff_eq
      (integrable_haar_of_lp_one gc) fun n ↦ ?_
    rw [congrFun (fourierCoeff_congr_ae hgc_ae) n, fourierCoeff_const]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hk : 1 ≤ n.natAbs := by omega
      have hneg : n = -(n.natAbs : ℤ) := by omega
      rw [hneg, fourierCoeff_boundaryOrbitCrossLp_neg_nat, ← inner_conj_symm,
        hortho n.natAbs hk, map_zero, Pi.single_eq_of_ne (by omega)]
    · rw [fourierCoeff_boundaryOrbitCrossLp_zero, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        Pi.single_eq_same]; rfl
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
      have hk : 1 ≤ k := by omega
      rw [fourierCoeff_boundaryOrbitCrossLp_nat, hortho k hk, Pi.single_eq_of_ne (by omega)]

/-- **Boundary orbit characterization of wandering vectors**: if `M` is a
`bergmanCompression`-invariant subspace of `SymmetricBidiskSpace` and
`q ∈ bergmanCompression.wanderingSubmodule M`, then `HasConstBoundaryOrbitSq q`. -/
theorem hasConstBoundaryOrbitSq_of_mem_wanderingSubspace
    {M : Submodule ℂ SymmetricBidiskSpace}
    (hinv : M.map bergmanCompression.toLinearMap ≤ M)
    {q : SymmetricBidiskSpace} (hq : q ∈ bergmanCompression.wanderingSubmodule M) :
    HasConstBoundaryOrbitSq q := by
  rw [hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero]
  intro k hk
  have hpow_mem : ∀ m : ℕ, (bergmanCompression ^ m) q ∈ M := fun m ↦ by
    induction m with
    | zero => simpa using hq.1
    | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hinv ⟨_, ih, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [pow_succ', mul_apply_eq_comp]
  exact ((ContinuousLinearMap.mem_wanderingSubmodule_iff bergmanCompression M).mp hq).2
    ((bergmanCompression ^ m) q) (hpow_mem m)

/-- Explicit norm-square version of `hasConstBoundaryOrbitSq_of_mem_wanderingSubspace`: for every
wandering vector `q ∈ bergmanCompression.wanderingSubmodule M` of a `bergmanCompression`-invariant
subspace `M`, the boundary orbit square sum equals `‖q‖ ^ 2` almost everywhere on
`UnitAddCircle`. -/
theorem ae_tsum_sliceOrbit_norm_sq_eq_of_mem_wanderingSubspace
    {M : Submodule ℂ SymmetricBidiskSpace}
    (hinv : M.map bergmanCompression.toLinearMap ≤ M)
    {q : SymmetricBidiskSpace} (hq : q ∈ bergmanCompression.wanderingSubmodule M) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      Summable (fun j : ℕ ↦
        ‖((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          UnitAddCircle → ℂ) w‖ ^ 2) ∧
      (∑' j : ℕ,
        ‖((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          UnitAddCircle → ℂ) w‖ ^ 2) = ‖q‖ ^ 2 :=
  ae_tsum_sliceOrbit_norm_sq_eq_norm_sq_of_hasConstBoundaryOrbitSq
    (hasConstBoundaryOrbitSq_of_mem_wanderingSubspace hinv hq)

/-- Concrete non-vacuity check: the constant generating vector `rudinBasis 0` satisfies
`HasConstBoundaryOrbitSq`. -/
theorem hasConstBoundaryOrbitSq_rudinBasis_zero :
    HasConstBoundaryOrbitSq (rudinBasis 0) := by
  refine hasConstBoundaryOrbitSq_of_mem_wanderingSubspace (M := ⊤) (fun _ _ ↦ Submodule.mem_top) ?_
  rw [ContinuousLinearMap.mem_wanderingSubmodule_iff]
  refine ⟨Submodule.mem_top, fun y _ ↦ ?_⟩
  have h1 := inner_bergmanCompression_pow_left_zero 1 y (rudinBasis 0)
  rw [pow_one, pow_one] at h1
  rw [h1, coe_rudinBasis, Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, inv_one,
    one_smul, rudinPoly_def, Finset.sum_range_one, Nat.sub_zero,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_coordShift_hardyBasis]
  simp

private lemma inner_pow_eq_zero_of_span_pair {q₁ q₂ : SymmetricBidiskSpace}
    (hspan : ∀ q ∈ Submodule.span ℂ ({q₁, q₂} : Set SymmetricBidiskSpace),
      HasConstBoundaryOrbitSq q)
    (k : ℕ) (hk : 1 ≤ k) :
    ⟪(bergmanCompression ^ k) q₁, q₂⟫_ℂ = 0 ∧
      ⟪(bergmanCompression ^ k) q₂, q₁⟫_ℂ = 0 := by
  let T := bergmanCompression ^ k
  have hmem₁ : q₁ ∈ Submodule.span ℂ ({q₁, q₂} : Set SymmetricBidiskSpace) :=
    Submodule.subset_span (by simp)
  have hmem₂ : q₂ ∈ Submodule.span ℂ ({q₁, q₂} : Set SymmetricBidiskSpace) :=
    Submodule.subset_span (by simp)
  have h₁ : ⟪T q₁, q₁⟫_ℂ = 0 :=
    (hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero q₁).mp
      (hspan q₁ hmem₁) k hk
  have h₂ : ⟪T q₂, q₂⟫_ℂ = 0 :=
    (hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero q₂).mp
      (hspan q₂ hmem₂) k hk
  have hplus := (hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero _).mp
    (hspan _ (Submodule.add_mem _ hmem₁ hmem₂)) k hk
  have hi := (hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero _).mp
    (hspan _ (Submodule.add_mem _ hmem₁ (Submodule.smul_mem _ Complex.I hmem₂))) k hk
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h₁, h₂, zero_add,
    add_zero] at hplus
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, h₁, h₂, Complex.conj_I] at hi
  simp only [mul_zero, add_zero, zero_add] at hi
  have hsub : ⟪T q₁, q₂⟫_ℂ - ⟪T q₂, q₁⟫_ℂ = 0 := by
    have hmul := congrArg (fun z : ℂ ↦ Complex.I * z) hi
    simp only [mul_zero] at hmul
    have hsimp : Complex.I * (Complex.I * ⟪T q₁, q₂⟫_ℂ + -Complex.I * ⟪T q₂, q₁⟫_ℂ) =
        -(⟪T q₁, q₂⟫_ℂ - ⟪T q₂, q₁⟫_ℂ) := by
      calc Complex.I * (Complex.I * ⟪T q₁, q₂⟫_ℂ + -Complex.I * ⟪T q₂, q₁⟫_ℂ)
          = (Complex.I * Complex.I) * (⟪T q₁, q₂⟫_ℂ - ⟪T q₂, q₁⟫_ℂ) := by ring
        _ = -(⟪T q₁, q₂⟫_ℂ - ⟪T q₂, q₁⟫_ℂ) := by rw [Complex.I_mul_I, neg_one_mul]
    rwa [hsimp, neg_eq_zero] at hmul
  have h12 : ⟪T q₁, q₂⟫_ℂ = 0 := by
    have htwo : (2 : ℂ) * ⟪T q₁, q₂⟫_ℂ = 0 := by
      calc (2 : ℂ) * ⟪T q₁, q₂⟫_ℂ
          = (⟪T q₁, q₂⟫_ℂ + ⟪T q₂, q₁⟫_ℂ) + (⟪T q₁, q₂⟫_ℂ - ⟪T q₂, q₁⟫_ℂ) := by ring
        _ = 0 := by rw [hplus, hsub, add_zero]
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  rw [h12, zero_add] at hplus; exact ⟨h12, hplus⟩

private lemma boundaryOrbitCrossLp_eq_const_of_inner_pow_eq_zero
    {q₁ q₂ : SymmetricBidiskSpace}
    (h12 : ∀ k : ℕ, 1 ≤ k → ⟪(bergmanCompression ^ k) q₁, q₂⟫_ℂ = 0)
    (h21 : ∀ k : ℕ, 1 ≤ k → ⟪(bergmanCompression ^ k) q₂, q₁⟫_ℂ = 0) :
    boundaryOrbitCrossLp q₁ q₂ =
      Lp.const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure ⟪q₂, q₁⟫_ℂ := by
  set gc := Lp.const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure ⟪q₂, q₁⟫_ℂ
  have hgc_ae : (gc : UnitAddCircle → ℂ) =ᵐ[μT] fun _ : UnitAddCircle ↦ ⟪q₂, q₁⟫_ℂ :=
    Lp.coeFn_const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure ⟪q₂, q₁⟫_ℂ
  apply Lp.ext
  refine (integrable_haar_of_lp_one (boundaryOrbitCrossLp q₁ q₂)).ae_eq_of_forall_fourierCoeff_eq
    (integrable_haar_of_lp_one gc) fun n ↦ ?_
  rw [congrFun (fourierCoeff_congr_ae hgc_ae) n, fourierCoeff_const]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hk : 1 ≤ n.natAbs := by omega
    have hneg : n = -(n.natAbs : ℤ) := by omega
    rw [hneg, fourierCoeff_boundaryOrbitCrossLp_neg_nat, ← inner_conj_symm,
      h12 n.natAbs hk, map_zero, Pi.single_eq_of_ne (by omega)]
  · rw [fourierCoeff_boundaryOrbitCrossLp_zero, Pi.single_eq_same]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    have hk : 1 ≤ k := by omega
    rw [fourierCoeff_boundaryOrbitCrossLp_nat, h21 k hk, Pi.single_eq_of_ne (by omega)]

/-- **Pairwise polarization criterion**: if `q₁` and `q₂` satisfy `HasConstBoundaryOrbitSq`, then
every vector in `Submodule.span ℂ {q₁, q₂}` satisfies `HasConstBoundaryOrbitSq` if and only if
the cross-series $\sum_{j=0}^\infty T_w^{* j} q_1(0, w)\,\overline{T_w^{* j} q_2(0, w)}$ is
almost everywhere constant on `UnitAddCircle`. -/
theorem forall_mem_span_pair_hasConstBoundaryOrbitSq_iff
    {q₁ q₂ : SymmetricBidiskSpace}
    (hq₁ : HasConstBoundaryOrbitSq q₁) (hq₂ : HasConstBoundaryOrbitSq q₂) :
    (∀ q ∈ Submodule.span ℂ ({q₁, q₂} : Set SymmetricBidiskSpace), HasConstBoundaryOrbitSq q) ↔
      ∃ c : ℂ, ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
        Summable (fun j : ℕ ↦
          ((sliceOrbit q₁ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w *
            star (((sliceOrbit q₂ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
              UnitAddCircle → ℂ) w)) ∧
        (∑' j : ℕ,
          ((sliceOrbit q₁ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w *
            star (((sliceOrbit q₂ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
              UnitAddCircle → ℂ) w)) = c := by
  constructor
  · intro hspan
    have hconst := boundaryOrbitCrossLp_eq_const_of_inner_pow_eq_zero
      (fun k hk ↦ (inner_pow_eq_zero_of_span_pair hspan k hk).1)
      (fun k hk ↦ (inner_pow_eq_zero_of_span_pair hspan k hk).2)
    have hae_eq : (boundaryOrbitCrossLp q₁ q₂ : UnitAddCircle → ℂ) =ᵐ[μT]
        fun _ : UnitAddCircle ↦ ⟪q₂, q₁⟫_ℂ := by
      rw [hconst]
      exact Lp.coeFn_const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure ⟪q₂, q₁⟫_ℂ
    refine ⟨⟪q₂, q₁⟫_ℂ, ?_⟩
    filter_upwards [ae_summable_sliceOrbit_mul_star q₁ q₂,
      coeFn_boundaryOrbitCrossLp_ae q₁ q₂, hae_eq] with w hsum hw hc
    exact ⟨hsum, hw.symm.trans hc⟩
  · rintro ⟨c, hc⟩ q hq
    have hae_c : (boundaryOrbitCrossLp q₁ q₂ : UnitAddCircle → ℂ) =ᵐ[μT]
        fun _ : UnitAddCircle ↦ c := by
      filter_upwards [coeFn_boundaryOrbitCrossLp_ae q₁ q₂, hc] with w hw ⟨_, hsum⟩
      exact hw.trans hsum
    have h21 : ∀ k : ℕ, 1 ≤ k → ⟪(bergmanCompression ^ k) q₂, q₁⟫_ℂ = 0 := fun k hk ↦ by
      rw [← fourierCoeff_boundaryOrbitCrossLp_nat, congrFun (fourierCoeff_congr_ae hae_c) (k : ℤ),
        fourierCoeff_const, Pi.single_eq_of_ne (by omega)]
    have h12 : ∀ k : ℕ, 1 ≤ k → ⟪(bergmanCompression ^ k) q₁, q₂⟫_ℂ = 0 := fun k hk ↦ by
      have hconj := fourierCoeff_boundaryOrbitCrossLp_neg_nat q₁ q₂ k
      rw [congrFun (fourierCoeff_congr_ae hae_c) (-(k : ℤ)),
        fourierCoeff_const, Pi.single_eq_of_ne (by omega)] at hconj
      exact inner_eq_zero_symm.mp hconj.symm
    have h11 := (hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero q₁).mp hq₁
    have h22 := (hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero q₂).mp hq₂
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hq
    rw [hasConstBoundaryOrbitSq_iff_forall_inner_bergmanCompression_pow_eq_zero]
    intro k hk
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, h11 k hk, h12 k hk, h21 k hk, h22 k hk]
    simp

/-- Subspace polarization: if every vector in a subspace `W` satisfies `HasConstBoundaryOrbitSq`,
then `⟪(bergmanCompression ^ k) q₁, q₂⟫_ℂ = 0` for all `q₁, q₂ ∈ W` and `k ≥ 1`. -/
theorem inner_bergmanCompression_pow_eq_zero_of_forall_hasConstBoundaryOrbitSq
    {W : Submodule ℂ SymmetricBidiskSpace} (hconst : ∀ q ∈ W, HasConstBoundaryOrbitSq q)
    {q₁ q₂ : SymmetricBidiskSpace} (hq₁ : q₁ ∈ W) (hq₂ : q₂ ∈ W) {k : ℕ} (hk : 1 ≤ k) :
    ⟪(bergmanCompression ^ k) q₁, q₂⟫_ℂ = 0 := by
  have hspan : Submodule.span ℂ ({q₁, q₂} : Set SymmetricBidiskSpace) ≤ W := by
    rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
  exact (inner_pow_eq_zero_of_span_pair (fun q hq ↦ hconst q (hspan hq)) k hk).1

/-- Subspace cross-series constancy in $L^1(\mathbb{T})$: if every vector in `W` satisfies
`HasConstBoundaryOrbitSq`, then `boundaryOrbitCrossLp q₁ q₂` is the constant class `⟪q₂, q₁⟫_ℂ`
for all `q₁, q₂ ∈ W`. -/
theorem boundaryOrbitCrossLp_eq_const_of_forall_hasConstBoundaryOrbitSq
    {W : Submodule ℂ SymmetricBidiskSpace} (hconst : ∀ q ∈ W, HasConstBoundaryOrbitSq q)
    {q₁ q₂ : SymmetricBidiskSpace} (hq₁ : q₁ ∈ W) (hq₂ : q₂ ∈ W) :
    boundaryOrbitCrossLp q₁ q₂ =
      Lp.const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure ⟪q₂, q₁⟫_ℂ :=
  boundaryOrbitCrossLp_eq_const_of_inner_pow_eq_zero
    (fun _ hk ↦ inner_bergmanCompression_pow_eq_zero_of_forall_hasConstBoundaryOrbitSq
      hconst hq₁ hq₂ hk)
    (fun _ hk ↦ inner_bergmanCompression_pow_eq_zero_of_forall_hasConstBoundaryOrbitSq
      hconst hq₂ hq₁ hk)

/-- Pointwise almost-everywhere cross-series constancy: if every vector in `W` satisfies
`HasConstBoundaryOrbitSq`, then for all `q₁, q₂ ∈ W` and almost every `w : UnitAddCircle`,
the cross-series sums to `⟪q₂, q₁⟫_ℂ`. -/
theorem ae_tsum_sliceOrbit_mul_star_eq_inner_of_forall_hasConstBoundaryOrbitSq
    {W : Submodule ℂ SymmetricBidiskSpace} (hconst : ∀ q ∈ W, HasConstBoundaryOrbitSq q)
    {q₁ q₂ : SymmetricBidiskSpace} (hq₁ : q₁ ∈ W) (hq₂ : q₂ ∈ W) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      Summable (fun j : ℕ ↦
        ((sliceOrbit q₁ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          UnitAddCircle → ℂ) w *
          star (((sliceOrbit q₂ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w)) ∧
      (∑' j : ℕ,
        ((sliceOrbit q₁ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          UnitAddCircle → ℂ) w *
          star (((sliceOrbit q₂ j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w)) = ⟪q₂, q₁⟫_ℂ := by
  have hlp := boundaryOrbitCrossLp_eq_const_of_forall_hasConstBoundaryOrbitSq hconst hq₁ hq₂
  have hae_eq : (boundaryOrbitCrossLp q₁ q₂ : UnitAddCircle → ℂ) =ᵐ[μT]
      fun _ : UnitAddCircle ↦ ⟪q₂, q₁⟫_ℂ := by
    rw [hlp]; exact Lp.coeFn_const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure ⟪q₂, q₁⟫_ℂ
  filter_upwards [ae_summable_sliceOrbit_mul_star q₁ q₂,
    coeFn_boundaryOrbitCrossLp_ae q₁ q₂, hae_eq] with w hsum hw hc
  exact ⟨hsum, hw.symm.trans hc⟩

/-- **Minimal invariant subspace realization**: if `W` is a closed subspace of
`SymmetricBidiskSpace` whose elements satisfy `HasConstBoundaryOrbitSq`, then there exists a
smallest closed `bergmanCompression`-invariant subspace `M` whose wandering subspace equals `W`
(namely `bergmanCompression.generatedInvariantSubspace W`). -/
theorem exists_minimal_invariant_wanderingSubspace_eq
    {W : Submodule ℂ SymmetricBidiskSpace} (hW : IsClosed (W : Set SymmetricBidiskSpace))
    (hconst : ∀ q ∈ W, HasConstBoundaryOrbitSq q) :
    ∃ M : Submodule ℂ SymmetricBidiskSpace,
      IsClosed (M : Set SymmetricBidiskSpace) ∧
        M.map bergmanCompression.toLinearMap ≤ M ∧
        bergmanCompression.wanderingSubmodule M = W ∧
        ∀ M' : Submodule ℂ SymmetricBidiskSpace,
          IsClosed (M' : Set SymmetricBidiskSpace) →
            M'.map bergmanCompression.toLinearMap ≤ M' →
            bergmanCompression.wanderingSubmodule M' = W →
            M ≤ M' := by
  refine ⟨bergmanCompression.generatedInvariantSubspace W,
    bergmanCompression.isClosed_generatedInvariantSubspace W,
    bergmanCompression.map_generatedInvariantSubspace_le W,
    bergmanCompression.wanderingSubmodule_generatedInvariantSubspace_eq
      (c := (Real.sqrt 2)⁻¹) (by positivity) one_div_sqrt_two_mul_norm_le_norm_bergmanCompression
      hW (fun w₁ hw₁ w₂ hw₂ k hk ↦
        inner_bergmanCompression_pow_eq_zero_of_forall_hasConstBoundaryOrbitSq
          hconst hw₁ hw₂ hk),
    fun M' hM'_closed hM'_inv hM'_wand ↦ ?_⟩
  refine bergmanCompression.generatedInvariantSubspace_le_of_invariant hM'_closed hM'_inv ?_
  rw [← hM'_wand]; exact bergmanCompression.wanderingSubmodule_le M'

/-- **Necessary and sufficient characterization of wandering subspaces**: a closed subspace `W` of
`SymmetricBidiskSpace` is the wandering subspace of a closed `bergmanCompression`-invariant
subspace if and only if every `q ∈ W` satisfies `HasConstBoundaryOrbitSq q`. -/
theorem exists_invariant_wanderingSubspace_eq_iff
    {W : Submodule ℂ SymmetricBidiskSpace} (hW : IsClosed (W : Set SymmetricBidiskSpace)) :
    (∃ M : Submodule ℂ SymmetricBidiskSpace,
      IsClosed (M : Set SymmetricBidiskSpace) ∧
        M.map bergmanCompression.toLinearMap ≤ M ∧
        bergmanCompression.wanderingSubmodule M = W) ↔
      ∀ q ∈ W, HasConstBoundaryOrbitSq q := by
  constructor
  · rintro ⟨M, _, hinv, rfl⟩ q hq; exact hasConstBoundaryOrbitSq_of_mem_wanderingSubspace hinv hq
  · intro hconst
    obtain ⟨M, hMc, hMi, hMw, -⟩ := exists_minimal_invariant_wanderingSubspace_eq hW hconst
    exact ⟨M, hMc, hMi, hMw⟩

/-- **$H^1(\mathbb{D})$ boundary cross-series characterization of wandering subspaces**: a closed
subspace `W` of `SymmetricBidiskSpace` is the wandering subspace of a closed
`bergmanCompression`-invariant subspace if and only if `boundaryOrbitCrossLp q₁ q₂` belongs to
`Set.range (Complex.DiskHardySpace.boundaryLp 1)` for all `q₁, q₂ ∈ W`. -/
theorem exists_invariant_wanderingSubspace_eq_iff_mem_range_boundaryLp_one
    {W : Submodule ℂ SymmetricBidiskSpace} (hW : IsClosed (W : Set SymmetricBidiskSpace)) :
    (∃ M : Submodule ℂ SymmetricBidiskSpace,
      IsClosed (M : Set SymmetricBidiskSpace) ∧
        M.map bergmanCompression.toLinearMap ≤ M ∧
        bergmanCompression.wanderingSubmodule M = W) ↔
      ∀ q₁ ∈ W, ∀ q₂ ∈ W,
        boundaryOrbitCrossLp q₁ q₂ ∈ Set.range (Complex.DiskHardySpace.boundaryLp 1) := by
  rw [exists_invariant_wanderingSubspace_eq_iff hW]
  constructor
  · intro hconst q₁ hq₁ q₂ hq₂
    rw [Complex.DiskHardySpace.mem_range_boundaryLp_one_iff]
    intro n hn
    have hk : 1 ≤ n.natAbs := by omega
    have hneg : n = -(n.natAbs : ℤ) := by omega
    rw [hneg, fourierCoeff_boundaryOrbitCrossLp_neg_nat, ← inner_conj_symm,
      inner_bergmanCompression_pow_eq_zero_of_forall_hasConstBoundaryOrbitSq hconst hq₁ hq₂ hk,
      map_zero]
  · intro hrange q hq
    have hmem := hrange q hq q hq
    have hconst := Complex.DiskHardySpace.eq_const_of_ae_im_eq_zero_of_mem_range_boundaryLp_one
      hmem (ae_im_boundaryOrbitCrossLp_self_eq_zero q)
    rw [fourierCoeff_boundaryOrbitCrossLp_zero, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hconst
    exact (hasConstBoundaryOrbitSq_iff_boundaryOrbitCrossLp_eq_const q).mpr hconst

end WanderingCharacterizations

end Papers.arxiv_2209_08981
