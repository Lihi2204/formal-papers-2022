module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import PaperLib.Geometry.Manifold.PoincareHopf.Theorem
public import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2209_04279.SurfaceNormalMap
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence

/-!
# Section 4A: `S²` Distance-Squared Function `D²_p` and Morse Index Sum

Formalizes the global `S²` distance-squared Morse argument from Section 4 of *The normal map as
a vector field* (`arXiv:2209.04279`, lines 156–164):

* `surfaceDistSqSphere r p x = ‖r x - p‖ ^ 2` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
* `criticalPoint_surfaceDistSqSphere_iff_normal`: for an immersion `r : S² → ℝ³` with unit normal
  `n₀`, `mfderiv (𝓡 2) 𝓘(ℝ) (surfaceDistSqSphere r p) x = 0 ↔ ∃ ρ, r x + ρ • n₀ - p = 0`.
* `morse_surfaceDistSqSphere_index_sum`: when `surfaceDistSqSphere r p` is Morse on `S²`, its
  critical counts satisfy `n⁺_p + n⁻_p - n⁰_p = 2`, `1 ≤ n⁺_p`, `1 ≤ n⁻_p`, and there is a
  smooth adapted pseudo-gradient `X` whose reversed field `-X` has Poincaré index `(-1)^λ`
  (`+1` at extrema, `-1` at saddles) summing to `2`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 4, lines 156–164).
-/

public section

noncomputable section

open Bundle Filter Metric Module PaperLib Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff EuclideanSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2209_04279

section SphereDistSqMorse

local instance instFactFinrankSphereTwo :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

local instance instNonemptySphereTwo :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]⟩⟩

/-- Squared distance `D²_p(x) = ‖r x - p‖²` from `p : ℝ³` to a surface `r : S² → ℝ³`. -/
@[expose]
def surfaceDistSqSphere
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  ‖r x - p‖ ^ 2

theorem surfaceDistSqSphere_def
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    surfaceDistSqSphere r p x = ‖r x - p‖ ^ 2 := rfl

/-- If `r : S² → ℝ³` is `C^m`, then `surfaceDistSqSphere r p : S² → ℝ` is `C^m`. -/
theorem surfaceDistSqSphere_contMDiff {m : ℕ∞ω}
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) m r)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓡 2) 𝓘(ℝ) m (surfaceDistSqSphere r p) := by
  have hsq : ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - p‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact hsq.contMDiff.comp hr

/-- Manifold differential of `surfaceDistSqSphere r p` at `x`:
`d(D²_p)_x(v) = 2 * ⟪r x - p, dr_x(v)⟫`. -/
theorem mfderiv_surfaceDistSqSphere
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x)
    (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) 𝓘(ℝ) (surfaceDistSqSphere r p) x v =
      2 * inner ℝ (r x - p) (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v) := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - p‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (r x - p)) (r x) := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - p)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (r x) :=
      (hasFDerivAt_id (r x)).sub_const p
    have hsq := (hasStrictFDerivAt_norm_sq (r x - p)).hasFDerivAt
    refine (hsq.comp (r x) hsub).congr_fderiv ?_
    ext y
    simp [two_smul]
  have hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - p‖ ^ 2) (r x) :=
    hnorm.differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (I'' := 𝓘(ℝ))
    x hg hr
  have hfn : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - p‖ ^ 2) ∘ r = surfaceDistSqSphere r p := rfl
  rw [← hfn, hcomp, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hnorm.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  rfl

/-- A point `x : S²` where `r` is an immersion with unit normal `n₀` orthogonal to
`range (dr_x)` is a stationary point of `surfaceDistSqSphere r p` if and only if the normal line
at `r x` passes through `p` (`∃ ρ, r x + ρ • n₀ - p = 0`). -/
theorem criticalPoint_surfaceDistSqSphere_iff_normal
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x)
    (hinj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x))
    {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ v : TangentSpace (𝓡 2) x,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v) n₀ = 0) :
    mfderiv (𝓡 2) 𝓘(ℝ) (surfaceDistSqSphere r p) x = 0 ↔ ∃ ρ : ℝ, r x + ρ • n₀ - p = 0 := by
  constructor
  · intro hcrit
    let L : TangentSpace (𝓡 2) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x).toLinearMap
    have hmem : r x - p ∈ (LinearMap.range L)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro w ⟨v, rfl⟩
      have hv := congrArg (fun f ↦ f v) hcrit
      rw [mfderiv_surfaceDistSqSphere hr v, zero_apply] at hv
      have hv' : 2 * inner ℝ (r x - p) (L v) = 0 := hv
      have h0 : inner ℝ (r x - p) (L v) = 0 := by linarith
      rwa [real_inner_comm]
    have hn_mem : n₀ ∈ (LinearMap.range L)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro w ⟨v, rfl⟩
      exact horth v
    have hinjL : Function.Injective L := hinj
    have hrank_L : Module.finrank ℝ (LinearMap.range L) = 2 := by
      rw [LinearMap.finrank_range_of_inj hinjL, finrank_tangentSpace,
        finrank_euclideanSpace_fin]
    have hrank_orth : Module.finrank ℝ (LinearMap.range L)ᗮ = 1 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L)
      rw [hrank_L, finrank_euclideanSpace_fin] at hadd
      omega
    have hspan : Submodule.span ℝ {n₀} = (LinearMap.range L)ᗮ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rwa [Submodule.span_singleton_le_iff_mem]
      · have hn_ne : n₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hn₀]; exact one_ne_zero)
        rw [hrank_orth, finrank_span_singleton hn_ne]
    rw [← hspan, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    calc
      r x + (-c) • n₀ - p = (r x - p) - c • n₀ := by rw [neg_smul]; abel
      _ = 0 := sub_eq_zero.2 hc.symm
  · rintro ⟨ρ, hρ⟩
    ext v
    have hsub : r x - p = (-ρ) • n₀ := by
      calc
        r x - p = (r x + ρ • n₀ - p) - ρ • n₀ := by abel
        _ = 0 - ρ • n₀ := by rw [hρ]
        _ = (-ρ) • n₀ := by simp
    let w : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v
    have horth' : inner ℝ w n₀ = 0 := horth v
    have hw : inner ℝ (r x - p) w = 0 := by
      rw [hsub, real_inner_smul_left, real_inner_comm]
      exact mul_eq_zero_of_right (-ρ) horth'
    have hzero : 2 * inner ℝ (r x - p) w =
        mfderiv (𝓡 2) 𝓘(ℝ) (surfaceDistSqSphere r p) x v :=
      (mfderiv_surfaceDistSqSphere (p := p) hr v).symm
    rw [hw, mul_zero] at hzero
    rw [zero_apply]
    exact hzero.symm

/-- When `surfaceDistSqSphere r p` is a Morse function on `S²`, its critical points partition
into `n⁻_p` local minima (index `0`), `n⁰_p` saddles (index `1`), and `n⁺_p` local maxima
(index `2`) satisfying:
* `n⁺_p + n⁻_p - n⁰_p = 2` (Euler characteristic `χ(S²) = 2`),
* `1 ≤ n⁺_p` and `1 ≤ n⁻_p`,
* there exists a smooth adapted pseudo-gradient `X` on `S²` whose gradient-like field `-X` has
  Poincaré index `(-1)^λ` (`+1` at minima/maxima, `-1` at saddles) summing to `2`. -/
theorem morse_surfaceDistSqSphere_index_sum
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hmorse : TauCeti.IsMorse (𝓡 2) (surfaceDistSqSphere r p)) :
    let f := surfaceDistSqSphere r p
    let nNeg := (TauCeti.criticalCount (𝓡 2) f 0).toNat
    let nZero := (TauCeti.criticalCount (𝓡 2) f 1).toNat
    let nPos := (TauCeti.criticalCount (𝓡 2) f 2).toNat
    (nPos : ℤ) + (nNeg : ℤ) - (nZero : ℤ) = 2 ∧
    1 ≤ nPos ∧ 1 ≤ nNeg ∧
    ∃ (X : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) x)
      (hX : TauCeti.IsAdaptedPseudoGradient f X),
      (∀ z ∈ TauCeti.criticalPoints (𝓡 2) f,
        PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
          (by simp [finrank_euclideanSpace]) (v := fun x ↦ -X x)
          ((ContMDiff.neg_section hX.contMDiff).continuous) z =
          (-1 : ℤ) ^ TauCeti.manifoldMorseIndex (𝓡 2) f z) ∧
      ∀ hZ : {x | (-X) x = 0}.Finite,
        ∑ z ∈ hZ.toFinset,
          PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
            (by simp [finrank_euclideanSpace]) (v := fun x ↦ -X x)
            ((ContMDiff.neg_section hX.contMDiff).continuous) z = 2 := by
  intro f nNeg nZero nPos
  have hsum := hmorse.sum_range_neg_one_pow_mul_toNat_criticalCount_sphere
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, one_mul, pow_one, neg_one_mul, pow_two] at hsum
  have heq2 : (nPos : ℤ) + (nNeg : ℤ) - (nZero : ℤ) = 2 := by
    norm_num at hsum
    linarith
  have hmin_ge : 1 ≤ nNeg := by
    have hne0 : TauCeti.criticalCount (𝓡 2) f 0 ≠ 0 :=
      TauCeti.criticalCount_zero_ne_zero (hmorse.contMDiff.of_le (by simp))
    have hnt : TauCeti.criticalCount (𝓡 2) f 0 ≠ ⊤ := hmorse.criticalCount_ne_top 0
    exact ENat.toNat_pos hne0 hnt
  have hmax_ge : 1 ≤ nPos := by
    have hne0 : TauCeti.criticalCount (𝓡 2) f (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
      hmorse.criticalCount_finrank_ne_zero
    rw [finrank_euclideanSpace_fin] at hne0
    have hnt : TauCeti.criticalCount (𝓡 2) f 2 ≠ ⊤ := hmorse.criticalCount_ne_top 2
    exact ENat.toNat_pos hne0 hnt
  obtain ⟨X, hX⟩ := hmorse.exists_isAdaptedPseudoGradient
  refine ⟨heq2, hmax_ge, hmin_ge, X, hX, ?_, ?_⟩
  · intro z hz
    rw [TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero] at hz
    exact PoincareHopf.vectorFieldIndex_neg_isAdaptedPseudoGradient
      (E := EuclideanSpace ℝ (Fin 2)) (n := 1) (by simp [finrank_euclideanSpace]) hX hz
  · intro hZ
    exact sum_vectorFieldIndex_sphereTwo_eq_two
      ((ContMDiff.neg_section hX.contMDiff).continuous) hZ

end SphereDistSqMorse

end Papers.arxiv_2209_04279
