module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SmoothBody
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2201_10100.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Topology.JordanCurve.Length

/-!
# Planar Boundary Regularity and Periodic Arc-Length Parameterizations

Boundary regularity predicates (`IsCkRegularPlanarSet`, `IsC11RegularPlanarSet`), arc-length and
periodic arc-length parameterizations (`IsArcLengthParam`, `IsPeriodicArcLengthParam`), existence on
every admissible planar convex body, global variation and local injectivity of periodic arc-length
parameterizations, closed-disk perimeter/area/smoothness formulas, and non-regularity of the unit
square (`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `IsCkRegularPlanarSet`, `IsC11RegularPlanarSet`, `IsArcLengthParam`, `IsPeriodicArcLengthParam`,
  `exists_isPeriodicArcLengthParam_of_mem_planarAdmissibleSet`
- `perimeter_closedBall_eq`, `area_closedBall_eq`, `perimeterAreaRatio_closedBall`,
  `isC11RegularPlanarSet_closedBall`, `isCkRegularPlanarSet_closedBall`
- `isSmooth_toPlanarConvexBody_of_isCkRegularPlanarSet_one`,
  `not_isCkRegularPlanarSet_one_unitSquare`, `not_isC11RegularPlanarSet_unitSquare`
- `IsPeriodicArcLengthParam.eVariationOn_Icc`, `IsPeriodicArcLengthParam.lipschitzWith_one`,
  `IsPeriodicArcLengthParam.injOn_Ico`, `IsPeriodicArcLengthParam.comp_add_right`

## Source correspondence

- Section 1 ($C^k$ and $C^{1,1}$ boundary regularity convention, lines 315–317)
- Section 2 (closed-disk perimeter and area in `\eqref{inf E}`, lines 390–395)
- Section 4 (arc-length parameterizations in Lemmas  and , lines 981–1081)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

section
variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

private lemma euclideanHausdorffMeasure_two_eq_volume (s : Set (EuclideanSpace ℝ (Fin 2))) :
    μHE[2] s = volume s := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-! ### 5. Boundary Regularity & Arc-Length Parameterization Predicates -/

/-- A planar set `Ω` is $C^k$-regular (`k : WithTop ℕ∞`) if its boundary `frontier Ω` admits a
periodic, globally $C^k$, regular (`deriv γ t ≠ 0`) simple closed parameterization on `[0, L)` for
some period `L > 0`. -/
def IsCkRegularPlanarSet (k : WithTop ℕ∞) (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    0 < L ∧ Function.Periodic γ L ∧ ContDiff ℝ k γ ∧ (∀ t, deriv γ t ≠ 0) ∧
      Set.InjOn γ (Set.Ico 0 L) ∧ Set.range γ = frontier Ω

/-- Definitional unfolding of `IsCkRegularPlanarSet`. -/
theorem isCkRegularPlanarSet_def (k : WithTop ℕ∞) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCkRegularPlanarSet k Ω ↔
      ∃ (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
        0 < L ∧ Function.Periodic γ L ∧ ContDiff ℝ k γ ∧ (∀ t, deriv γ t ≠ 0) ∧
          Set.InjOn γ (Set.Ico 0 L) ∧ Set.range γ = frontier Ω := Iff.rfl

@[simp, grind =]
theorem isCkRegularPlanarSet_iff {k : WithTop ℕ∞} :
    IsCkRegularPlanarSet k Ω ↔
      ∃ (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
        0 < L ∧ Function.Periodic γ L ∧ ContDiff ℝ k γ ∧ (∀ t, deriv γ t ≠ 0) ∧
          Set.InjOn γ (Set.Ico 0 L) ∧ Set.range γ = frontier Ω := Iff.rfl

/-- Monotonicity of `IsCkRegularPlanarSet` in the smoothness order `k`. -/
theorem IsCkRegularPlanarSet.of_le {k₁ k₂ : WithTop ℕ∞} (hk : k₁ ≤ k₂)
    (h : IsCkRegularPlanarSet k₂ Ω) : IsCkRegularPlanarSet k₁ Ω := by
  obtain ⟨L, γ, hL, hper, hcd, hreg, hinj, hrng⟩ := h
  exact ⟨L, γ, hL, hper, hcd.of_le hk, hreg, hinj, hrng⟩

/-- A planar set `Ω` is $C^{1,1}$-regular if its boundary `frontier Ω` admits a periodic $C^1$
regular simple closed parameterization whose derivative is globally Lipschitz. -/
def IsC11RegularPlanarSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (L : ℝ) (K : ℝ≥0) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    0 < L ∧ Function.Periodic γ L ∧ ContDiff ℝ 1 γ ∧ LipschitzWith K (deriv γ) ∧
      (∀ t, deriv γ t ≠ 0) ∧ Set.InjOn γ (Set.Ico 0 L) ∧ Set.range γ = frontier Ω

/-- Definitional unfolding of `IsC11RegularPlanarSet`. -/
theorem isC11RegularPlanarSet_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsC11RegularPlanarSet Ω ↔
      ∃ (L : ℝ) (K : ℝ≥0) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
        0 < L ∧ Function.Periodic γ L ∧ ContDiff ℝ 1 γ ∧ LipschitzWith K (deriv γ) ∧
          (∀ t, deriv γ t ≠ 0) ∧ Set.InjOn γ (Set.Ico 0 L) ∧ Set.range γ = frontier Ω := Iff.rfl

@[simp, grind =]
theorem isC11RegularPlanarSet_iff :
    IsC11RegularPlanarSet Ω ↔
      ∃ (L : ℝ) (K : ℝ≥0) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
        0 < L ∧ Function.Periodic γ L ∧ ContDiff ℝ 1 γ ∧ LipschitzWith K (deriv γ) ∧
          (∀ t, deriv γ t ≠ 0) ∧ Set.InjOn γ (Set.Ico 0 L) ∧ Set.range γ = frontier Ω := Iff.rfl

/-- Every $C^{1,1}$-regular planar set is $C^1$-regular. -/
theorem IsC11RegularPlanarSet.isCkRegularPlanarSet_one (h : IsC11RegularPlanarSet Ω) :
    IsCkRegularPlanarSet 1 Ω := by
  obtain ⟨L, _, γ, hL, hper, hcd, _, hreg, hinj, hrng⟩ := h
  exact ⟨L, γ, hL, hper, hcd, hreg, hinj, hrng⟩

/-- A curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` is an arc-length parameterization of `frontier Ω` on
`[0, L]` (where `L = (μHE[1] (frontier Ω)).toReal`) if `0 < L`, `γ` is continuous on `[0, L]`,
closed (`γ 0 = γ L`), injective on `[0, L)`, has trace `frontier Ω`, and has metric variation
`ENNReal.ofReal (t - s)` on every subinterval `[s, t] ⊆ [0, L]`. -/
def IsArcLengthParam (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  let L := (μHE[1] (frontier Ω)).toReal
  0 < L ∧ ContinuousOn γ (Set.Icc 0 L) ∧ γ 0 = γ L ∧ Set.InjOn γ (Set.Ico 0 L) ∧
    γ '' Set.Icc 0 L = frontier Ω ∧
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ L →
      eVariationOn γ (Set.Icc s t) = ENNReal.ofReal (t - s)

/-- Definitional unfolding of `IsArcLengthParam`. -/
theorem isArcLengthParam_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsArcLengthParam Ω γ ↔
      let L := (μHE[1] (frontier Ω)).toReal
      0 < L ∧ ContinuousOn γ (Set.Icc 0 L) ∧ γ 0 = γ L ∧ Set.InjOn γ (Set.Ico 0 L) ∧
        γ '' Set.Icc 0 L = frontier Ω ∧
        ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ L →
          eVariationOn γ (Set.Icc s t) = ENNReal.ofReal (t - s) := Iff.rfl

@[simp, grind =]
theorem isArcLengthParam_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsArcLengthParam Ω γ ↔
      0 < (μHE[1] (frontier Ω)).toReal ∧
        ContinuousOn γ (Set.Icc 0 (μHE[1] (frontier Ω)).toReal) ∧
        γ 0 = γ (μHE[1] (frontier Ω)).toReal ∧
        Set.InjOn γ (Set.Ico 0 (μHE[1] (frontier Ω)).toReal) ∧
        γ '' Set.Icc 0 (μHE[1] (frontier Ω)).toReal = frontier Ω ∧
        ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ (μHE[1] (frontier Ω)).toReal →
          eVariationOn γ (Set.Icc s t) = ENNReal.ofReal (t - s) := Iff.rfl

/-- An arc-length parameterization is `1`-Lipschitz on `[0, L]`. -/
theorem IsArcLengthParam.lipschitzOnWith_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsArcLengthParam Ω γ) :
    LipschitzOnWith 1 γ (Set.Icc 0 (μHE[1] (frontier Ω)).toReal) := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · simpa only [edist_comm] using this hy hx (le_of_not_ge hxy)
  have hdist := eVariationOn.edist_le γ (s := Icc x y) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
  rw [hγ.2.2.2.2.2 hx.1 hxy hy.2] at hdist
  simpa only [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
    ENNReal.coe_one, one_mul] using hdist

/-- A periodic arc-length parameterization of `frontier Ω` is an `IsArcLengthParam Ω γ` that is
periodic of period `(μHE[1] (frontier Ω)).toReal` on all of `ℝ`. -/
def IsPeriodicArcLengthParam (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.Periodic γ ((μHE[1] (frontier Ω)).toReal) ∧ IsArcLengthParam Ω γ

/-- Definitional unfolding of `IsPeriodicArcLengthParam`. -/
theorem isPeriodicArcLengthParam_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsPeriodicArcLengthParam Ω γ ↔
      Function.Periodic γ ((μHE[1] (frontier Ω)).toReal) ∧ IsArcLengthParam Ω γ := Iff.rfl

@[simp, grind =]
theorem isPeriodicArcLengthParam_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsPeriodicArcLengthParam Ω γ ↔
      Function.Periodic γ ((μHE[1] (frontier Ω)).toReal) ∧ IsArcLengthParam Ω γ := Iff.rfl

/-- Periodicity projection of `IsPeriodicArcLengthParam`. -/
theorem IsPeriodicArcLengthParam.periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPeriodicArcLengthParam Ω γ) :
    Function.Periodic γ ((μHE[1] (frontier Ω)).toReal) := hγ.1

/-- Arc-length projection of `IsPeriodicArcLengthParam`. -/
theorem IsPeriodicArcLengthParam.isArcLengthParam {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPeriodicArcLengthParam Ω γ) : IsArcLengthParam Ω γ := hγ.2

/-- Every periodic arc-length parameterization is globally continuous on `ℝ`. -/
theorem IsPeriodicArcLengthParam.continuous {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPeriodicArcLengthParam Ω γ) : Continuous γ := by
  set L := (μHE[1] (frontier Ω)).toReal
  have hL : 0 < L := hγ.2.1
  have : Fact (0 < L) := ⟨hL⟩
  have hcont_lift : Continuous (AddCircle.liftIco L 0 γ) :=
    AddCircle.liftIco_continuous (by simpa using hγ.2.2.2.1) (by simpa using hγ.2.2.1)
  have heq : γ = AddCircle.liftIco L 0 γ ∘ (↑) := by
    funext t
    let k : ℤ := ⌊t / L⌋
    have hu_mem : t + (-k) • L ∈ Ico 0 L := by
      have hle : (k : ℝ) * L ≤ t := (le_div_iff₀ hL).mp (Int.floor_le (t / L))
      have hlt : t < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t / L))
      rw [zsmul_eq_mul, Int.cast_neg]; exact ⟨by linarith, by linarith⟩
    have hper_z : ∀ (m : ℤ) (s : ℝ), γ (s + m • L) = γ s := fun m ↦ Int.induction_on m
      (fun s ↦ by simp)
      (fun i hi s ↦ by rw [add_smul, one_smul, ← add_assoc, hγ.1, hi])
      (fun i hi s ↦ by
        calc γ (s + (-(i : ℤ) - 1) • L) = γ (s - L + (-(i : ℤ)) • L) := by
              congr 1; rw [sub_smul, one_smul]; ring
          _ = γ (s - L) := hi (s - L)
          _ = γ (s - L + L) := (hγ.1 (s - L)).symm
          _ = γ s := by rw [sub_add_cancel])
    have hcoe_z : ((t + (-k) • L : ℝ) : AddCircle L) = (t : AddCircle L) := by simp
    rw [Function.comp_apply, ← hper_z (-k) t, ← hcoe_z,
      AddCircle.liftIco_coe_apply (by simpa using hu_mem)]
  rw [heq]; exact hcont_lift.comp (AddCircle.continuous_mk' L)

/-- The global range of any periodic arc-length parameterization of `Ω` is `frontier Ω`. -/
theorem IsPeriodicArcLengthParam.range_eq_frontier {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPeriodicArcLengthParam Ω γ) : Set.range γ = frontier Ω := by
  rw [← hγ.1.image_Icc hγ.2.1 0, zero_add]; exact hγ.2.2.2.2.2.1

/-- **Existence of periodic arc-length parameterizations on `planarAdmissibleSet`.** Every
admissible planar convex set `Ω ∈ planarAdmissibleSet` admits a periodic arc-length
parameterization of its boundary `frontier Ω`. -/
theorem exists_isPeriodicArcLengthParam_of_mem_planarAdmissibleSet
    (hΩ : Ω ∈ planarAdmissibleSet) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), IsPeriodicArcLengthParam Ω γ := by
  set L := (μHE[1] (frontier Ω)).toReal
  have hL : 0 < L := perimeter_pos_of_mem_planarAdmissibleSet hΩ
  have hJ := isJordanCurve_frontier_of_mem_planarAdmissibleSet hΩ
  have hfin : μH[1] (frontier Ω) < ⊤ := by
    rw [← Measure.euclideanHausdorffMeasure_one]
    exact perimeter_lt_top_of_mem_planarAdmissibleSet hΩ
  obtain ⟨γ₀, hγ₀_cont, hγ₀_closed, hγ₀_inj, hγ₀_bv, hγ₀_img⟩ :=
    (TauCeti.isJordanCurve_and_hausdorffMeasure_lt_top_iff (a := (0 : ℝ)) (b := 1) zero_lt_one).mp
      ⟨hJ, hfin⟩
  have hvar_eq : (eVariationOn γ₀ (Icc 0 1)).toReal = L := by
    rw [hγ₀_cont.eVariationOn_eq_euclideanHausdorffMeasure_image
      (hγ₀_inj.mono Ioo_subset_Ico_self), hγ₀_img]
  obtain ⟨g, hg_lip, hg_eq, hg_var⟩ :=
    hγ₀_bv.exists_arclength_factorization hγ₀_cont zero_le_one
  rw [hvar_eq] at hg_lip hg_var
  set s := variationOnFromTo γ₀ (Icc 0 1) 0
  have hs_img : s '' Icc 0 1 = Icc 0 L := by
    simpa [s, hvar_eq] using hγ₀_bv.image_variationOnFromTo_Icc hγ₀_cont zero_le_one
  have hs0 : s 0 = 0 := variationOnFromTo.self γ₀ (Icc 0 1) 0
  have hs1 : s 1 = L := by
    simpa [s, hvar_eq, inter_self] using
      variationOnFromTo.eq_of_le γ₀ (Icc 0 1) (zero_le_one : (0 : ℝ) ≤ 1)
  have hg_closed : g 0 = g L := by
    have h0 : g (s 0) = γ₀ 0 := hg_eq (left_mem_Icc.mpr zero_le_one)
    have h1 : g (s 1) = γ₀ 1 := hg_eq (right_mem_Icc.mpr zero_le_one)
    rw [hs0] at h0; rw [hs1] at h1; exact h0.trans (hγ₀_closed.trans h1.symm)
  have hg_img : g '' Icc 0 L = frontier Ω := by
    rw [← hs_img, ← image_comp, image_congr hg_eq, hγ₀_img]
  have hg_inj : InjOn g (Ico 0 L) := by
    intro u hu v hv huv
    obtain ⟨t₁, ht₁, rfl⟩ := hs_img ▸ Ico_subset_Icc_self hu
    obtain ⟨t₂, ht₂, rfl⟩ := hs_img ▸ Ico_subset_Icc_self hv
    have ht₁_lt : t₁ < 1 := lt_of_le_of_ne ht₁.2 fun h1 ↦ hu.2.ne (h1 ▸ hs1)
    have ht₂_lt : t₂ < 1 := lt_of_le_of_ne ht₂.2 fun h1 ↦ hv.2.ne (h1 ▸ hs1)
    rw [hγ₀_inj ⟨ht₁.1, ht₁_lt⟩ ⟨ht₂.1, ht₂_lt⟩ ((hg_eq ht₁).symm.trans (huv.trans (hg_eq ht₂)))]
  have : Fact (0 < L) := ⟨hL⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ AddCircle.liftIco L 0 g (t : AddCircle L)
  have hper : Function.Periodic γ L := fun t ↦ by simp [γ]
  have hγ_eqOn : EqOn γ g (Icc 0 L) := by
    intro t ht
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact AddCircle.liftIco_coe_apply (by simpa using ⟨ht.1, hlt⟩)
    · calc γ L = γ (0 + L) := by rw [zero_add]
        _ = γ 0 := hper 0
        _ = g 0 := AddCircle.liftIco_coe_apply (by simpa using hL)
        _ = g L := hg_closed
  refine ⟨γ, hper, hL, hg_lip.continuousOn.congr hγ_eqOn,
    (hγ_eqOn (left_mem_Icc.mpr hL.le)).trans (hg_closed.trans
      (hγ_eqOn (right_mem_Icc.mpr hL.le)).symm),
    hg_inj.congr (hγ_eqOn.mono Ico_subset_Icc_self).symm,
    (image_congr hγ_eqOn).trans hg_img, fun u v hu huv hv ↦ ?_⟩
  rw [eVariationOn.eq_of_eqOn (hγ_eqOn.mono (Icc_subset_Icc hu hv))]
  exact hg_var u ⟨hu, huv.trans hv⟩ v ⟨hu.trans huv, hv⟩ huv

/-- The boundary perimeter `(μHE[1] (frontier (Metric.closedBall c r))).toReal` of a planar closed
disk of radius `r > 0` equals `2 * Real.pi * r`. -/
theorem perimeter_closedBall_eq (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (μHE[1] (frontier (Metric.closedBall c r))).toReal = 2 * Real.pi * r := by
  have h01 : μHE[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
      finrank_euclideanSpace_fin, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
    norm_num
  have hsph : Metric.sphere c r =
      (c + ·) '' (r • Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    ext x; simp only [mem_image, mem_smul_set, Metric.mem_sphere, dist_zero_right]
    refine ⟨fun hx ↦ ⟨r • (r⁻¹ • (x - c)), ⟨r⁻¹ • (x - c), ?_, rfl⟩, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm, hx,
        inv_mul_cancel₀ hr.ne']
    · rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
  rw [frontier_closedBall c hr.ne', hsph, (isometry_add_left c).euclideanHausdorffMeasure_image,
    Measure.euclideanHausdorffMeasure_smul₀ (d := 1) hr.ne', pow_one, h01, ENNReal.toReal_smul,
    NNReal.smul_def, coe_nnNorm, Real.norm_of_nonneg hr.le,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-- The planar area `(μHE[2] (Metric.closedBall c r)).toReal` of a closed disk of radius `r ≥ 0`
equals `Real.pi * r ^ 2`. -/
theorem area_closedBall_eq (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (μHE[2] (Metric.closedBall c r)).toReal = Real.pi * r ^ 2 := by
  rw [euclideanHausdorffMeasure_two_eq_volume, Measure.addHaar_closedBall _ _ hr,
    finrank_euclideanSpace_fin, InnerProductSpace.volume_ball_of_dim_even (k := 1)
      (by rw [finrank_euclideanSpace_fin])]
  simp [ENNReal.toReal_ofReal (pow_nonneg hr 2), ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- The perimeter-to-area ratio of a planar closed disk of radius `r > 0` equals `2 / r`. -/
theorem perimeterAreaRatio_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    perimeterAreaRatio (Metric.closedBall c r) = 2 / r := by
  rw [perimeterAreaRatio_def, perimeter_closedBall_eq c hr, area_closedBall_eq c hr.le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hr0 : r ≠ 0 := hr.ne'
  field_simp

private noncomputable def circleArcParam (c : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  c + (r * Real.cos (t / r)) • EuclideanSpace.single 0 1 +
    (r * Real.sin (t / r)) • EuclideanSpace.single 1 1

private lemma norm_linComb_single_two (a b : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = √(a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma hasDerivAt_circleArcParam (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (t : ℝ) : HasDerivAt (circleArcParam c r) ((-Real.sin (t / r)) • EuclideanSpace.single 0 1 +
      Real.cos (t / r) • EuclideanSpace.single 1 1) t := by
  unfold circleArcParam; have hr0 : r ≠ 0 := hr.ne'
  have ht : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) t := by
    simpa [one_div] using (hasDerivAt_id t).div_const r
  have hcos : HasDerivAt (fun u : ℝ ↦ r * Real.cos (u / r)) (-Real.sin (t / r)) t := by
    have h := ((Real.hasDerivAt_cos (t / r)).comp t ht).const_mul r
    exact h.congr_deriv (by field_simp)
  have hsin : HasDerivAt (fun u : ℝ ↦ r * Real.sin (u / r)) (Real.cos (t / r)) t := by
    have h := ((Real.hasDerivAt_sin (t / r)).comp t ht).const_mul r
    exact h.congr_deriv (by field_simp)
  simpa only [zero_add] using ((hasDerivAt_const t c).fun_add
    (hcos.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).fun_add
    (hsin.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

private lemma norm_deriv_circleArcParam (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (t : ℝ) : ‖deriv (circleArcParam c r) t‖ = 1 := by
  rw [(hasDerivAt_circleArcParam c hr t).deriv, norm_linComb_single_two, neg_sq,
    Real.sin_sq_add_cos_sq, Real.sqrt_one]

private lemma periodic_circleArcParam (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    Function.Periodic (circleArcParam c r) (2 * Real.pi * r) := fun t ↦ by
  have hdiv : (t + 2 * Real.pi * r) / r = t / r + 2 * Real.pi := by
    have hr0 : r ≠ 0 := hr.ne'; field_simp
  simp [circleArcParam, hdiv, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma injOn_circleArcParam (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    Set.InjOn (circleArcParam c r) (Set.Ico 0 (2 * Real.pi * r)) := by
  intro s hs t ht hst; have hr0 : r ≠ 0 := hr.ne'
  have hcos : Real.cos (s / r) = Real.cos (t / r) := mul_left_cancel₀ hr0
    (by simpa [circleArcParam] using congrFun (congrArg (⇑) hst) 0)
  have hsin : Real.sin (s / r) = Real.sin (t / r) := mul_left_cancel₀ hr0
    (by simpa [circleArcParam] using congrFun (congrArg (⇑) hst) 1)
  have hexp : Complex.exp ((s / r : ℝ) * Complex.I) = Complex.exp ((t / r : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : s / r = t / r + n * (2 * Real.pi) := by
    simpa [mul_assoc, mul_comm] using congrArg Complex.im hn
  have hs_div : s / r ∈ Ico 0 (2 * Real.pi) := ⟨div_nonneg hs.1 hr.le, (div_lt_iff₀ hr).mpr hs.2⟩
  have ht_div : t / r ∈ Ico 0 (2 * Real.pi) := ⟨div_nonneg ht.1 hr.le, (div_lt_iff₀ hr).mpr ht.2⟩
  have hn_zero : n = 0 := by
    have hlt' : (n : ℝ) < 1 := (mul_lt_mul_iff_left₀ (show 0 < 2 * Real.pi by positivity)).mp
      (by linarith [hs_div.2, ht_div.1])
    have hgt' : (-1 : ℝ) < (n : ℝ) := (mul_lt_mul_iff_left₀ (show 0 < 2 * Real.pi by positivity)).mp
      (by linarith [hs_div.1, ht_div.2])
    have : n < 1 := by exact_mod_cast hlt'
    have : -1 < n := by exact_mod_cast hgt'
    omega
  rw [hn_zero, Int.cast_zero, zero_mul, add_zero] at him; exact (div_left_inj₀ hr0).mp him

private lemma range_circleArcParam (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    Set.range (circleArcParam c r) = frontier (Metric.closedBall c r) := by
  have hr0 : r ≠ 0 := hr.ne'
  rw [← (periodic_circleArcParam c hr).image_Icc (by positivity) 0, zero_add,
    frontier_closedBall c hr0]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, -, rfl⟩; rw [Metric.mem_sphere, dist_eq_norm]
    have hsub : circleArcParam c r t - c = (r * Real.cos (t / r)) • EuclideanSpace.single 0 1 +
        (r * Real.sin (t / r)) • EuclideanSpace.single 1 1 := by dsimp [circleArcParam]; abel
    rw [hsub, norm_linComb_single_two]
    have hsq : (r * Real.cos (t / r)) ^ 2 + (r * Real.sin (t / r)) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (t / r)
    rw [hsq, Real.sqrt_sq hr.le]
  · intro x hx; rw [Metric.mem_sphere, dist_eq_norm] at hx
    let w : ℂ := (((x - c) 0 / r : ℝ) : ℂ) + (((x - c) 1 / r : ℝ) : ℂ) * Complex.I
    have hw_norm : ‖w‖ = 1 := by
      have hnorm_sq : ‖x - c‖ ^ 2 = (x - c) 0 ^ 2 + (x - c) 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
      rw [hx] at hnorm_sq
      have hsq : ((x - c) 0 / r) ^ 2 + ((x - c) 1 / r) ^ 2 = 1 := by field_simp; linarith
      rw [Complex.norm_def, Complex.normSq_apply]
      have hnsq : ((x - c) 0 / r) * ((x - c) 0 / r) + ((x - c) 1 / r) * ((x - c) 1 / r) = 1 :=
        by simpa [sq] using hsq
      simpa [w, hnsq]
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
    let θ : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi
    have hθ_mem : θ ∈ Icc 0 (2 * Real.pi) := by
      dsimp [θ]; split_ifs with harg
      · exact ⟨harg, w.arg_le_pi.trans (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [not_le.mp harg]⟩
    have hcosθ : Real.cos θ = (x - c) 0 / r := by
      have hc : Real.cos θ = Real.cos w.arg := by
        dsimp [θ]; split_ifs with harg <;> [rfl; exact Real.cos_add_two_pi w.arg]
      rw [hc, Complex.cos_arg hw_ne, hw_norm, div_one]; simp [w]
    have hsinθ : Real.sin θ = (x - c) 1 / r := by
      have hs : Real.sin θ = Real.sin w.arg := by
        dsimp [θ]; split_ifs with harg <;> [rfl; exact Real.sin_add_two_pi w.arg]
      rw [hs, Complex.sin_arg, hw_norm, div_one]; simp [w]
    refine ⟨θ * r, ⟨mul_nonneg hθ_mem.1 hr.le, mul_le_mul_of_nonneg_right hθ_mem.2 hr.le⟩, ?_⟩
    have hdiv : θ * r / r = θ := mul_div_cancel_right₀ θ hr0
    ext i; fin_cases i
    · simp [circleArcParam, hdiv, hcosθ, mul_div_cancel₀ _ hr0]
    · simp [circleArcParam, hdiv, hsinθ, mul_div_cancel₀ _ hr0]

private lemma contDiff_circleArcParam (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ContDiff ℝ ⊤ (circleArcParam c r) := by unfold circleArcParam; fun_prop

/-- Positive witness: every closed ball of positive radius in `EuclideanSpace ℝ (Fin 2)` is
$C^{1,1}$-regular. -/
theorem isC11RegularPlanarSet_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    IsC11RegularPlanarSet (Metric.closedBall c r) := by
  let K : ℝ≥0 := ⟨r⁻¹, inv_nonneg.mpr hr.le⟩
  refine ⟨2 * Real.pi * r, K, circleArcParam c r, by positivity,
    periodic_circleArcParam c hr, (contDiff_circleArcParam c r).of_le le_top, ?_,
    fun t h0 ↦ by have h := norm_deriv_circleArcParam c hr t; simp [h0] at h,
    injOn_circleArcParam c hr, range_circleArcParam c hr⟩
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv (circleArcParam c r))
      ((-(r⁻¹ * Real.cos (t / r))) • EuclideanSpace.single 0 1 +
        (-(r⁻¹ * Real.sin (t / r))) • EuclideanSpace.single 1 1) t := by
    intro t
    have ht : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) t := by
      simpa [one_div] using (hasDerivAt_id t).div_const r
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.sin (u / r)) (-(r⁻¹ * Real.cos (t / r))) t := by
      have h := ((Real.hasDerivAt_sin (t / r)).comp t ht).neg; exact h.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.cos (u / r)) (-(r⁻¹ * Real.sin (t / r))) t := by
      have h := (Real.hasDerivAt_cos (t / r)).comp t ht; exact h.congr_deriv (by ring)
    rw [funext fun u ↦ (hasDerivAt_circleArcParam c hr u).deriv]
    exact (h1.smul_const _).fun_add (h2.smul_const _)
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hd2 t).differentiableAt) fun t ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hd2 t).deriv, norm_linComb_single_two]
  have hsq : (-(r⁻¹ * Real.cos (t / r))) ^ 2 + (-(r⁻¹ * Real.sin (t / r))) ^ 2 = r⁻¹ ^ 2 := by
    linear_combination r⁻¹ ^ 2 * Real.cos_sq_add_sin_sq (t / r)
  rw [hsq, Real.sqrt_sq (inv_nonneg.mpr hr.le)]; exact le_rfl

/-- Positive witness: every closed ball of positive radius in `EuclideanSpace ℝ (Fin 2)` is
$C^k$-regular for every `k : WithTop ℕ∞` (in particular $C^\infty$). -/
theorem isCkRegularPlanarSet_closedBall (k : WithTop ℕ∞) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) : IsCkRegularPlanarSet k (Metric.closedBall c r) :=
  IsCkRegularPlanarSet.of_le le_top ⟨2 * Real.pi * r, circleArcParam c r, by positivity,
    periodic_circleArcParam c hr, contDiff_circleArcParam c r,
    fun t h0 ↦ by have h := norm_deriv_circleArcParam c hr t; simp [h0] at h,
    injOn_circleArcParam c hr, range_circleArcParam c hr⟩

/-- Positive witness: every closed ball of positive radius in `EuclideanSpace ℝ (Fin 2)` admits a
periodic arc-length parameterization. -/
theorem exists_isPeriodicArcLengthParam_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), IsPeriodicArcLengthParam (Metric.closedBall c r) γ :=
  exists_isPeriodicArcLengthParam_of_mem_planarAdmissibleSet
    (closedBall_mem_planarAdmissibleSet c hr)

/-- Negative witness: no constant curve is an arc-length parameterization of any set `Ω`. -/
theorem not_isArcLengthParam_const (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ¬ IsArcLengthParam Ω (fun _ ↦ x₀) := by
  intro h; have hL : 0 < (μHE[1] (frontier Ω)).toReal := h.1
  have := h.2.2.2.1 ⟨le_rfl, hL⟩ ⟨by positivity, half_lt_self hL⟩ rfl; linarith

/-- Negative witness: no constant curve is a periodic arc-length parameterization of any set `Ω`. -/
theorem not_isPeriodicArcLengthParam_const (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ¬ IsPeriodicArcLengthParam Ω (fun _ ↦ x₀) :=
  fun h ↦ not_isArcLengthParam_const Ω x₀ h.2

/-- **Every $C^1$-regular admissible planar convex set is a smooth convex body.** At every boundary
point `x = γ t₀`, supporting hyperplane maximality along `γ` forces every outer unit normal `u` to
be orthogonal to the nonzero tangent `deriv γ t₀`, and nonempty interior rules out `-u`. -/
theorem isSmooth_toPlanarConvexBody_of_isCkRegularPlanarSet_one (hΩ : Ω ∈ planarAdmissibleSet)
    (hreg : IsCkRegularPlanarSet 1 Ω) : (toPlanarConvexBody hΩ).IsSmooth := by
  set K := toPlanarConvexBody hΩ
  have hInt : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    rw [coe_toPlanarConvexBody hΩ]
    exact nonempty_interior_of_mem_planarAdmissibleSet hΩ
  obtain ⟨_, γ, -, -, hγ_cd, hγ_ne, -, hγ_rng⟩ := hreg
  have hγ_mem_K : ∀ t : ℝ, γ t ∈ K := fun t ↦ by
    rw [mem_toPlanarConvexBody hΩ]
    exact (isClosed_of_mem_planarAdmissibleSet hΩ).frontier_subset (hγ_rng ▸ mem_range_self t)
  rw [ConvexBody.isSmooth_iff]; refine ⟨hInt, fun x hx ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := K.exists_isOuterNormal hInt hx
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  have hx_fr : x ∈ frontier Ω := by simpa [K] using hx
  obtain ⟨t₀, rfl⟩ := hγ_rng.symm ▸ hx_fr
  set v := deriv γ t₀
  have horth : ∀ w : EuclideanSpace ℝ (Fin 2), K.IsOuterNormal (γ t₀) w → ⟪w, v⟫ = 0 := by
    intro w hw
    have hmax : IsLocalMax (fun t : ℝ ↦ ⟪w, γ t⟫) t₀ :=
      Filter.Eventually.of_forall fun t ↦ hw.inner_le (hγ_mem_K t)
    exact hmax.hasDerivAt_eq_zero (((HasDerivAt.inner ℝ (hasDerivAt_const t₀ w)
      (hγ_cd.contDiffAt.differentiableAt one_ne_zero).hasDerivAt)).congr_deriv (by simp [v]))
  have hdet : u 0 * u₀ 1 - u 1 * u₀ 0 = 0 := by
    have h1 : u 0 * v 0 + u 1 * v 1 = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using horth u hu
    have h2 : u₀ 0 * v 0 + u₀ 1 * v 1 = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using horth u₀ hu₀
    have hv0 : (u 0 * u₀ 1 - u 1 * u₀ 0) * v 0 = 0 := by linear_combination u₀ 1 * h1 - u 1 * h2
    have hv1 : (u 0 * u₀ 1 - u 1 * u₀ 0) * v 1 = 0 := by linear_combination -u₀ 0 * h1 + u 0 * h2
    by_contra hne; apply hγ_ne t₀; ext i; fin_cases i
    · exact (mul_eq_zero.mp hv0).resolve_left hne
    · exact (mul_eq_zero.mp hv1).resolve_left hne
  have hnorm_u : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu.norm_eq_one, one_pow]
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hsq
  have hnorm_u₀ : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by rw [hu₀.norm_eq_one, one_pow]
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hsq
  have hinner_sq : ⟪u, u₀⟫ ^ 2 = 1 := by
    have hdot : ⟪u, u₀⟫ = u 0 * u₀ 0 + u 1 * u₀ 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [hdot]
    linear_combination (u₀ 0 ^ 2 + u₀ 1 ^ 2) * hnorm_u + hnorm_u₀ -
      (u 0 * u₀ 1 - u 1 * u₀ 0) * hdet
  rcases sq_eq_one_iff.mp hinner_sq with hpos | hneg
  · have hdiff_sq : ‖u - u₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu.norm_eq_one, hu₀.norm_eq_one, hpos]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  · exfalso
    have hsum_sq : ‖u + u₀‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hu.norm_eq_one, hu₀.norm_eq_one, hneg]; ring
    have hu_eq_neg : u = -u₀ :=
      eq_neg_iff_add_eq_zero.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq))
    obtain ⟨y₀, hy₀⟩ := hInt
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
    have hy₁_mem : y₀ + (r / 2) • u₀ ∈ K := interior_subset (hr_ball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu₀.norm_eq_one, mul_one]; linarith))
    have hle1 : ⟪u₀, y₀ + (r / 2) • u₀⟫ ≤ ⟪u₀, γ t₀⟫ := hu₀.inner_le hy₁_mem
    have hle2 : ⟪-u₀, y₀⟫ ≤ ⟪-u₀, γ t₀⟫ := hu_eq_neg ▸ hu.inner_le (interior_subset hy₀)
    rw [inner_neg_left, inner_neg_left] at hle2
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu₀.norm_eq_one] at hle1
    linarith

/-- Negative witness: the unit square `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)` is not
$C^1$-regular, because its corner `(1, 1)` admits two distinct outer unit normals. -/
theorem not_isCkRegularPlanarSet_one_unitSquare :
    ¬ IsCkRegularPlanarSet 1
        (ConvexBody.unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hreg
  have hsmooth :=
    isSmooth_toPlanarConvexBody_of_isCkRegularPlanarSet_one unitSquare_mem_planarAdmissibleSet hreg
  have hbody : toPlanarConvexBody unitSquare_mem_planarAdmissibleSet =
      ConvexBody.unitSquareEuclideanFinTwo :=
    ConvexBody.ext (coe_toPlanarConvexBody unitSquare_mem_planarAdmissibleSet)
  rw [hbody] at hsmooth; exact ConvexBody.not_isSmooth_unitSquareEuclideanFinTwo hsmooth

/-- Negative witness: the unit square `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)` is not
$C^{1,1}$-regular. -/
theorem not_isC11RegularPlanarSet_unitSquare :
    ¬ IsC11RegularPlanarSet
        (ConvexBody.unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun h ↦ not_isCkRegularPlanarSet_one_unitSquare h.isCkRegularPlanarSet_one


/-! ### 6. Periodic Arc-Length Parameterization Variation, Lipschitz, and Local Injectivity -/

section PeriodicArcLength

private lemma periodic_add_int_mul {α : Type*} {f : ℝ → α} {P : ℝ} (hf : Function.Periodic f P)
    (k : ℤ) : ∀ x : ℝ, f (x + (k : ℝ) * P) = f x :=
  Int.induction_on k (fun x ↦ by simp)
    (fun i hi x ↦ by
      have h : x + (((i : ℤ) + 1 : ℤ) : ℝ) * P = (x + ((i : ℤ) : ℝ) * P) + P := by
        rw [Int.cast_add, Int.cast_one]; ring
      rw [h, hf, hi])
    (fun i hi x ↦ by
      let m : ℤ := -(i : ℤ)
      have h : x + ((m - 1 : ℤ) : ℝ) * P = (x - P) + (m : ℝ) * P := by
        rw [Int.cast_sub, Int.cast_one]; ring
      rw [h, hi (x - P), ← hf (x - P), sub_add_cancel])

private lemma eVariationOn_Icc_add_const {E : Type*} [PseudoEMetricSpace E] (f : ℝ → E)
    (a b c : ℝ) :
    eVariationOn (fun t ↦ f (t + c)) (Icc a b) = eVariationOn f (Icc (a + c) (b + c)) := by
  let φ : ℝ → ℝ := fun t ↦ t + c
  have himg : φ '' Icc a b = Icc (a + c) (b + c) := by
    ext y; refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨y - c, ⟨by linarith, by linarith⟩, sub_add_cancel y c⟩⟩
    rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨by dsimp only [φ]; linarith, by dsimp only [φ]; linarith⟩
  simpa only [Function.comp_def, φ, himg] using
    eVariationOn.comp_eq_of_monotoneOn f φ ((monotone_id.add_const c).monotoneOn (Icc a b))

private lemma eVariationOn_Icc_add_eq {E : Type*} [PseudoEMetricSpace E] (f : ℝ → E)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc f hab hbc (mem_univ b)

/-- Every periodic arc-length parameterization `γ` of `frontier Ω` has total variation
`ENNReal.ofReal (b - a)` on every compact interval `[a, b] ⊆ ℝ` (`a ≤ b`). -/
theorem IsPeriodicArcLengthParam.eVariationOn_Icc {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) {a b : ℝ}
    (hab : a ≤ b) :
    eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a) := by
  obtain ⟨hper, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨hP, -, -, -, -, hvar0⟩ := isArcLengthParam_iff.mp harc
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  have hshift : ∀ (u v : ℝ) (k : ℤ),
      eVariationOn γ (Icc (u + (k : ℝ) * P) (v + (k : ℝ) * P)) = eVariationOn γ (Icc u v) :=
    fun u v k ↦ by rw [← eVariationOn_Icc_add_const, funext (periodic_add_int_mul hper k)]
  have hind : ∀ (n : ℕ) {u v : ℝ}, 0 ≤ u → u < P → u ≤ v → v ≤ ((n : ℝ) + 1) * P →
      eVariationOn γ (Icc u v) = ENNReal.ofReal (v - u) := by
    intro n; induction n with
    | zero => intro u v hu _ huv hv; exact hvar0 hu huv (by simpa using hv)
    | succ n ih =>
      intro u v hu huP huv hv
      set m : ℝ := ((n : ℝ) + 1) * P
      rcases le_or_gt v m with hle | hgt
      · exact ih hu huP huv hle
      · have hum : u ≤ m := huP.le.trans
          (le_mul_of_one_le_left hP.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        rw [← eVariationOn_Icc_add_eq γ hum hgt.le, ih hu huP hum le_rfl]
        have htail : eVariationOn γ (Icc m v) = ENNReal.ofReal (v - m) := by
          have hm : m = 0 + (((n : ℤ) + 1 : ℤ) : ℝ) * P := by push_cast; ring
          have hv' : v = (v - m) + (((n : ℤ) + 1 : ℤ) : ℝ) * P := by
            dsimp only [m]; push_cast; ring
          calc eVariationOn γ (Icc m v)
              = eVariationOn γ (Icc 0 (v - m)) := by
                conv_lhs => rw [hm, hv']
                exact hshift 0 (v - m) ((n : ℤ) + 1)
            _ = ENNReal.ofReal (v - m) := by
                have hvm : v - m ≤ P := by dsimp only [m] at *; push_cast at hv; linarith
                simpa using hvar0 le_rfl (by linarith) hvm
        rw [htail, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  let k : ℤ := ⌊a / P⌋
  set a' : ℝ := a - (k : ℝ) * P
  set b' : ℝ := b - (k : ℝ) * P
  have ha'0 : 0 ≤ a' := by
    have := (le_div_iff₀ hP).mp (Int.floor_le (a / P)); dsimp only [a']; linarith
  have ha'P : a' < P := by
    have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (a / P)); dsimp only [a']; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (b' / P)
  have hb' : b' ≤ ((n : ℝ) + 1) * P := by
    have := (div_le_iff₀ hP).mp hn; linarith [hP]
  rw [show a = a' + (k : ℝ) * P by dsimp only [a']; ring,
    show b = b' + (k : ℝ) * P by dsimp only [b']; ring, hshift,
    hind n ha'0 ha'P (by dsimp only [a', b']; linarith) hb']
  congr 1; ring

/-- Every periodic arc-length parameterization `γ` is globally `1`-Lipschitz on `ℝ`. -/
theorem IsPeriodicArcLengthParam.lipschitzWith_one {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) :
    LipschitzWith 1 γ := by
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · simpa only [edist_comm] using this y x (le_of_not_ge hxy)
  have hdist := eVariationOn.edist_le γ (s := Icc x y) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
  rw [hγ.eVariationOn_Icc hxy] at hdist
  simpa only [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
    ENNReal.coe_one, one_mul] using hdist

/-- Every periodic arc-length parameterization `γ` of `frontier Ω` is injective on every half-open
period interval `[a, a + P)` where `P = (μHE[1] (frontier Ω)).toReal`. -/
theorem IsPeriodicArcLengthParam.injOn_Ico {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) (a : ℝ) :
    Set.InjOn γ (Set.Ico a (a + (μHE[1] (frontier Ω)).toReal)) := by
  obtain ⟨hper, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨hP, -, -, hinj0, -, -⟩ := isArcLengthParam_iff.mp harc
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  intro s₁ hs₁ s₂ hs₂ heq
  let k₁ : ℤ := ⌊s₁ / P⌋
  let k₂ : ℤ := ⌊s₂ / P⌋
  set u₁ : ℝ := s₁ - (k₁ : ℝ) * P
  set u₂ : ℝ := s₂ - (k₂ : ℝ) * P
  have hu₁ : u₁ ∈ Ico 0 P := ⟨by
    have := (le_div_iff₀ hP).mp (Int.floor_le (s₁ / P)); dsimp only [u₁]; linarith, by
    have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (s₁ / P)); dsimp only [u₁]; linarith⟩
  have hu₂ : u₂ ∈ Ico 0 P := ⟨by
    have := (le_div_iff₀ hP).mp (Int.floor_le (s₂ / P)); dsimp only [u₂]; linarith, by
    have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (s₂ / P)); dsimp only [u₂]; linarith⟩
  have hγ_u₁ : γ u₁ = γ s₁ := by
    calc γ u₁ = γ (s₁ + ((-k₁ : ℤ) : ℝ) * P) := by congr 1; dsimp only [u₁]; push_cast; ring
      _ = γ s₁ := periodic_add_int_mul hper (-k₁) s₁
  have hγ_u₂ : γ u₂ = γ s₂ := by
    calc γ u₂ = γ (s₂ + ((-k₂ : ℤ) : ℝ) * P) := by congr 1; dsimp only [u₂]; push_cast; ring
      _ = γ s₂ := periodic_add_int_mul hper (-k₂) s₂
  have hu_eq : u₁ = u₂ := hinj0 hu₁ hu₂ (hγ_u₁.trans (heq.trans hγ_u₂.symm))
  have hdiff : ((k₁ - k₂ : ℤ) : ℝ) * P = s₁ - s₂ := by
    push_cast; dsimp only [u₁, u₂] at hu_eq; linarith
  have hlt1 : ((k₁ - k₂ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    refine (mul_lt_mul_iff_left₀ hP).mp ?_; rw [hdiff]; push_cast; linarith [hs₁.2, hs₂.1]
  have hgt1 : ((-1 : ℤ) : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by
    refine (mul_lt_mul_iff_left₀ hP).mp ?_; rw [hdiff]; push_cast; linarith [hs₁.1, hs₂.2]
  have hk0 : k₁ - k₂ = 0 := by
    have := Int.cast_lt.mp hlt1; have := Int.cast_lt.mp hgt1; omega
  rw [hk0, Int.cast_zero, zero_mul] at hdiff; linarith

/-- Local injectivity on open intervals of length at most the perimeter: if
`2 * δ ≤ (μHE[1] (frontier Ω)).toReal` and `s₁, s₂ ∈ Ioo (t₀ - δ) (t₀ + δ)` satisfy `γ s₁ = γ s₂`,
then `s₁ = s₂`. -/
theorem IsPeriodicArcLengthParam.eq_of_mem_Ioo_of_two_mul_le
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPeriodicArcLengthParam Ω γ) {t₀ δ s₁ s₂ : ℝ}
    (hδ : 2 * δ ≤ (μHE[1] (frontier Ω)).toReal)
    (hs₁ : s₁ ∈ Set.Ioo (t₀ - δ) (t₀ + δ))
    (hs₂ : s₂ ∈ Set.Ioo (t₀ - δ) (t₀ + δ))
    (heq : γ s₁ = γ s₂) : s₁ = s₂ :=
  hγ.injOn_Ico (t₀ - δ) ⟨hs₁.1.le, by linarith [hs₁.2]⟩ ⟨hs₂.1.le, by linarith [hs₂.2]⟩ heq

/-- Any periodic arc-length parameterization `γ` is injective on `Ioo (t₀ - δ) (t₀ + δ)` whenever
`2 * δ ≤ (μHE[1] (frontier Ω)).toReal`. -/
theorem IsPeriodicArcLengthParam.injOn_Ioo_of_two_mul_le
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPeriodicArcLengthParam Ω γ) {t₀ δ : ℝ}
    (hδ : 2 * δ ≤ (μHE[1] (frontier Ω)).toReal) :
    Set.InjOn γ (Set.Ioo (t₀ - δ) (t₀ + δ)) :=
  fun _ hs₁ _ hs₂ heq ↦ hγ.eq_of_mem_Ioo_of_two_mul_le hδ hs₁ hs₂ heq

/-- Shifting the parameter of a periodic arc-length parameterization by any real constant `c`
produces another periodic arc-length parameterization of `frontier Ω`. -/
theorem IsPeriodicArcLengthParam.comp_add_right {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) (c : ℝ) :
    IsPeriodicArcLengthParam Ω (fun t ↦ γ (t + c)) := by
  obtain ⟨hper, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨hP, -, -, -, -, -⟩ := isArcLengthParam_iff.mp harc
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  rw [isPeriodicArcLengthParam_iff, isArcLengthParam_iff]
  refine ⟨fun t ↦ by dsimp only; rw [show t + P + c = t + c + P by ring]; exact hper (t + c), hP,
    (hγ.continuous.comp (continuous_id.add continuous_const)).continuousOn,
    by rw [zero_add, add_comm P c]; exact (hper c).symm, ?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have h := hγ.injOn_Ico c ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩ heq
    linarith
  · have hsub : (fun t ↦ γ (t + c)) '' Icc 0 P = γ '' Icc c (c + P) := by
      ext y; refine ⟨?_, ?_⟩
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨t + c, ⟨by linarith, by linarith⟩, rfl⟩
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
        exact ⟨u - c, ⟨by linarith, by linarith⟩, by dsimp only; rw [sub_add_cancel]⟩
    rw [hsub, hper.image_Icc hP c, hγ.range_eq_frontier]
  · intro s t _ hst _
    rw [eVariationOn_Icc_add_const, hγ.eVariationOn_Icc (by linarith : s + c ≤ t + c)]
    congr 1; ring

end PeriodicArcLength

end

end Papers.arxiv_2201_10100
