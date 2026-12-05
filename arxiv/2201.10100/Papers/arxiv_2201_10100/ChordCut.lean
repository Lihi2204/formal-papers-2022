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

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Geometry.Convex.HausdorffSymmDiff
import PaperLib.Geometry.Convex.SmoothBody
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Planar Perpendicular Unit Normal and Boundary Chord-Cut Connected Components

Counterclockwise unit normal `perpUnit` in `EuclideanSpace ℝ (Fin 2)`, flat-edge counterexample on
the closed unit square `[0, 1]²` showing `S \ segment ℝ w₁ w₂` remains connected and non-convex
whenever `segment ℝ w₁ w₂ ⊆ frontier S`, and sharp characterization of
`¬ segment ℝ w₁ w₂ ⊆ frontier S`
decomposing `S \ segment ℝ w₁ w₂` into its two nonempty, disjoint, connected, convex open-half-plane
components (`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `perpUnit`, `perpUnit_def`, `norm_perpUnit`, `eq_inner_smul_add_inner_perpUnit_smul`,
  `perpUnit_basis_zero`, `inner_sub_perpUnit_eq_zero_of_mem_segment`
- `not_segment_subset_frontier_iff`, `dimH_eq_two_of_not_segment_subset_frontier`,
  `isConnected_sdiff_segment_of_subset_frontier`, `exists_boundary_chord_cut_counterexample`
- `not_isPreconnected_sdiff_segment_iff`, `chord_cut_components_convex`,
  `not_segment_subset_frontier_of_strictConvex`, `closedBall_unit_chord_cut_witness`

## Source correspondence

- Section 4 (, Lemma , lines 956–967)

## Formalization Notes

- Lemma 4.1 (, lines 956–967) omits the non-flat-chord condition
  `¬ segment ℝ w₁ w₂ ⊆ frontier S`; refuted on `[0, 1]²` by
  `exists_boundary_chord_cut_counterexample` and repaired sharply in `chord_cut_components_convex`
  (see `README.md#formalization-notes`, Item 3).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2201_10100

open Convex

/-! ### 1. Perpendicular Unit Vector in `EuclideanSpace ℝ (Fin 2)` -/

section PerpUnit

private lemma norm_sq_eq_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Counterclockwise unit normal to a planar vector `v : EuclideanSpace ℝ (Fin 2)`, defined by
rotating `v` by `+π / 2` and scaling by `‖v‖⁻¹` (evaluating to `0` at `v = 0`). -/
noncomputable def perpUnit (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖v‖⁻¹ • WithLp.toLp 2 ![-v 1, v 0]

/-- Definitional unfolding of `perpUnit`. -/
theorem perpUnit_def (v : EuclideanSpace ℝ (Fin 2)) :
    perpUnit v = ‖v‖⁻¹ • WithLp.toLp 2 ![-v 1, v 0] := by rfl

/-- Zeroth coordinate `-‖v‖⁻¹ * v 1` of `perpUnit v`. -/
@[simp, grind =]
theorem perpUnit_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : perpUnit v 0 = -‖v‖⁻¹ * v 1 := by
  simp only [perpUnit_def, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]; ring

/-- First coordinate `‖v‖⁻¹ * v 0` of `perpUnit v`. -/
@[simp, grind =]
theorem perpUnit_apply_one (v : EuclideanSpace ℝ (Fin 2)) : perpUnit v 1 = ‖v‖⁻¹ * v 0 := by
  simp only [perpUnit_def, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]

/-- `perpUnit` maps `0` to `0`. -/
@[simp, grind =]
theorem perpUnit_zero : perpUnit 0 = 0 := by ext i; fin_cases i <;> simp

/-- `perpUnit` commutes with negation: `perpUnit (-v) = -perpUnit v`. -/
@[simp, grind =]
theorem perpUnit_neg (v : EuclideanSpace ℝ (Fin 2)) : perpUnit (-v) = -perpUnit v := by
  ext i; fin_cases i <;> simp

/-- Every planar vector `v` is orthogonal to `perpUnit v`. -/
@[simp, grind =]
theorem inner_self_perpUnit (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, perpUnit v⟫ = 0 := by
  rw [inner_eq_two, perpUnit_apply_zero, perpUnit_apply_one]; ring

/-- `perpUnit v` is orthogonal to `v`. -/
@[simp, grind =]
theorem inner_perpUnit_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪perpUnit v, v⟫ = 0 := by
  rw [real_inner_comm, inner_self_perpUnit]

/-- For any nonzero vector `v : EuclideanSpace ℝ (Fin 2)`, `perpUnit v` has unit Euclidean norm. -/
theorem norm_perpUnit {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : ‖perpUnit v‖ = 1 := by
  have hne : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_eq_two, perpUnit_apply_zero, perpUnit_apply_one]
  calc (-‖v‖⁻¹ * v 1) ^ 2 + (‖v‖⁻¹ * v 0) ^ 2 = ‖v‖⁻¹ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
    _ = (‖v‖⁻¹ * ‖v‖) ^ 2 := by rw [← norm_sq_eq_two]; ring
    _ = 1 ^ 2 := by rw [inv_mul_cancel₀ hne]

/-- For any nonzero vector `v : EuclideanSpace ℝ (Fin 2)`, `perpUnit v` is nonzero. -/
theorem perpUnit_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : perpUnit v ≠ 0 :=
  fun h0 ↦ (zero_ne_one' ℝ) (by simpa [h0] using norm_perpUnit hv)

/-- Orthonormal basis expansion in `EuclideanSpace ℝ (Fin 2)` along `‖v‖⁻¹ • v` and `perpUnit v`
for any `v ≠ 0`. -/
theorem eq_inner_smul_add_inner_perpUnit_smul {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x = ⟪x, ‖v‖⁻¹ • v⟫ • (‖v‖⁻¹ • v) + ⟪x, perpUnit v⟫ • perpUnit v := by
  have hunit : ‖v‖⁻¹ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) = 1 := by
    rw [← norm_sq_eq_two, ← mul_pow, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne', one_pow]
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_eq_two, perpUnit_apply_zero, perpUnit_apply_one]
    linear_combination -x 0 * hunit
  · simp only [Fin.isValue, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_eq_two, perpUnit_apply_zero, perpUnit_apply_one]
    linear_combination -x 1 * hunit

/-- Concrete evaluation witness: rotating `(1, 0)` by `+π / 2` yields `(0, 1)`. -/
theorem perpUnit_basis_zero :
    perpUnit (WithLp.toLp 2 ![(1 : ℝ), 0]) = WithLp.toLp 2 ![0, 1] := by
  have hnorm : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_eq_two]; simp)
  ext i; fin_cases i <;> simp [hnorm]

end PerpUnit

/-! ### 2. Boundary Chord Cut Dichotomy, Counterexample, and Repaired Connected Components -/

section ChordCut

private lemma mem_of_mem_frontier_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ frontier S) :
    w ∈ S :=
  hS_comp.isClosed.closure_eq ▸ frontier_subset_closure hw

private lemma midpoint_mem_openSegment {E : Type*} [AddCommGroup E] [Module ℝ E] {x y : E} :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ openSegment ℝ x y :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Every point on the segment `[w₁, w₂]` is orthogonal to `perpUnit (w₂ - w₁)` relative to `w₁`. -/
theorem inner_sub_perpUnit_eq_zero_of_mem_segment (w₁ w₂ : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ w₁ w₂) :
    ⟪x - w₁, perpUnit (w₂ - w₁)⟫ = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx
  have hsub : a • w₁ + b • w₂ - w₁ = b • (w₂ - w₁) := by
    calc a • w₁ + b • w₂ - w₁ = a • w₁ + b • w₂ - (a + b) • w₁ := by rw [hab, one_smul]
      _ = b • (w₂ - w₁) := by module
  rw [hsub, real_inner_smul_left, inner_self_perpUnit, mul_zero]

private lemma combo_interior_of_lt {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_conv : Convex ℝ S)
    {w w' : EuclideanSpace ℝ (Fin 2)} (hwS : w ∈ S) {a b u v : ℝ} (hb_pos : 0 < b)
    (hab : a + b = 1) (hp_int : a • w + b • w' ∈ interior S) (hv_pos : 0 < v) (hvb : v < b)
    (huv : u + v = 1) : u • w + v • w' ∈ interior S := by
  set θ : ℝ := v / b
  have hθ_pos : 0 < θ := div_pos hv_pos hb_pos
  have hθ_lt : θ < 1 := (div_lt_one hb_pos).mpr hvb
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hu_eq : u = 1 - v := by linarith
  have ha_eq : a = 1 - b := by linarith
  have hcoef : 1 - v = 1 - v / b + v / b * (1 - b) := by field_simp; ring
  have hcomb : u • w + v • w' = (1 - θ) • w + θ • (a • w + b • w') := by
    rw [hu_eq, ha_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hb_ne, ← add_assoc,
      ← add_smul]
    exact congrArg₂ (· + ·) (congrArg (· • w) hcoef) rfl
  rw [hcomb]
  exact hS_conv.combo_self_interior_mem_interior hwS hp_int (sub_nonneg.mpr hθ_lt.le) hθ_pos
    (sub_add_cancel 1 θ)

/-- For boundary points `w₁, w₂ ∈ frontier S` of a compact convex planar set `S`, the segment
`segment ℝ w₁ w₂` is not contained in `frontier S` if and only if `openSegment ℝ w₁ w₂` lies
entirely inside `interior S`. -/
theorem not_segment_subset_frontier_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) :
    (¬ segment ℝ w₁ w₂ ⊆ frontier S) ↔ openSegment ℝ w₁ w₂ ⊆ interior S := by
  have hw₁S : w₁ ∈ S := mem_of_mem_frontier_of_isCompact hS_comp hw₁
  have hw₂S : w₂ ∈ S := mem_of_mem_frontier_of_isCompact hS_comp hw₂
  constructor
  · intro hnot z hz
    have hsegS : segment ℝ w₁ w₂ ⊆ S := hS_conv.segment_subset hw₁S hw₂S
    obtain ⟨p, hp_seg, hp_nfr⟩ := not_subset.mp hnot
    have hp_int : p ∈ interior S := by
      by_contra hp_nint; exact hp_nfr ⟨subset_closure (hsegS hp_seg), hp_nint⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp_seg
    have ha_pos : 0 < a := (eq_or_lt_of_le ha).resolve_left fun ha0 ↦ by
      subst ha0; rw [zero_add] at hab; subst hab
      simp only [zero_smul, zero_add, one_smul] at hp_int; exact hw₂.2 hp_int
    have hb_pos : 0 < b := (eq_or_lt_of_le hb).resolve_left fun hb0 ↦ by
      subst hb0; rw [add_zero] at hab; subst hab
      simp only [one_smul, zero_smul, add_zero] at hp_int; exact hw₁.2 hp_int
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
    rcases lt_trichotomy v b with hvb | rfl | hbv
    · exact combo_interior_of_lt hS_conv hw₁S hb_pos hab hp_int hv hvb huv
    · obtain rfl : u = a := by linarith
      exact hp_int
    · rw [add_comm (u • w₁)]
      exact combo_interior_of_lt hS_conv hw₂S ha_pos (add_comm a b ▸ hab)
        (add_comm (a • w₁) (b • w₂) ▸ hp_int) hu (by linarith) (add_comm u v ▸ huv)
  · intro hopen hsub
    exact (hsub (openSegment_subset_segment ℝ w₁ w₂ midpoint_mem_openSegment)).2
      (hopen midpoint_mem_openSegment)

/-- Whenever a boundary chord `segment ℝ w₁ w₂` of a compact convex planar set `S` is not contained
in `frontier S`, `S` automatically has nonempty interior and Hausdorff dimension `2`. -/
theorem dimH_eq_two_of_not_segment_subset_frontier {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    (interior S).Nonempty ∧ dimH S = 2 := by
  have hopen := (not_segment_subset_frontier_iff hS_comp hS_conv hw₁ hw₂).mp hcut
  have hint : (interior S).Nonempty :=
    ⟨(1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂, hopen midpoint_mem_openSegment⟩
  have hdim : dimH S = 2 := by
    simpa [finrank_euclideanSpace_fin] using
      (nonempty_interior_iff_dimH_eq_finrank hS_conv).mp hint
  exact ⟨hint, hdim⟩

/-- If `S` is a compact convex planar set with `dimH S = 2` and `segment ℝ w₁ w₂ ⊆ frontier S`,
then `S \ segment ℝ w₁ w₂` remains connected (having a single connected component rather than
two). -/
theorem isConnected_sdiff_segment_of_subset_frontier {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_dim : dimH S = 2)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ w₁ w₂ ⊆ frontier S) :
    IsConnected (S \ segment ℝ w₁ w₂) := by
  have hint : (interior S).Nonempty :=
    (nonempty_interior_iff_dimH_eq_finrank hS_conv).mpr
      (by simpa [finrank_euclideanSpace_fin] using hS_dim)
  have hsub₁ : interior S ⊆ S \ segment ℝ w₁ w₂ :=
    fun x hx ↦ ⟨interior_subset hx, fun hx_seg ↦ (hseg hx_seg).2 hx⟩
  have hsub₂ : S \ segment ℝ w₁ w₂ ⊆ closure (interior S) := by
    rw [hS_conv.closure_interior_eq_closure_of_nonempty_interior hint, hS_comp.isClosed.closure_eq]
    exact sdiff_subset
  exact ⟨hint.mono hsub₁, hS_conv.interior.isPreconnected.subset_closure hsub₁ hsub₂⟩

/-- **Flat-edge counterexample**: there exist a compact convex set `S ⊆ ℝ²` with `dimH S = 2` and
distinct boundary points `w₁, w₂ ∈ frontier S` (namely the unit square `[0, 1] × [0, 1]` with
`w₁ = (1 / 4, 0)` and `w₂ = (3 / 4, 0)`) such that `S \ segment ℝ w₁ w₂` is connected (only one
connected component) and not convex, so every connected component of `S \ segment ℝ w₁ w₂` fails to
be convex. -/
theorem exists_boundary_chord_cut_counterexample :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (w₁ w₂ : EuclideanSpace ℝ (Fin 2)),
      IsCompact S ∧ Convex ℝ S ∧ dimH S = 2 ∧
      w₁ ∈ frontier S ∧ w₂ ∈ frontier S ∧ w₁ ≠ w₂ ∧
      IsConnected (S \ segment ℝ w₁ w₂) ∧
      ¬ Convex ℝ (S \ segment ℝ w₁ w₂) ∧
      ∀ x ∈ S \ segment ℝ w₁ w₂,
        connectedComponentIn (S \ segment ℝ w₁ w₂) x = S \ segment ℝ w₁ w₂ ∧
        ¬ Convex ℝ (connectedComponentIn (S \ segment ℝ w₁ w₂) x) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1}
  let w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
  have hS_eq : S = e ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := by
    ext x
    have he : e x = x.ofLp := rfl
    simp only [S, he, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    simpa [e.image_symm_eq_preimage] using
      (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc).image e.symm.continuous
  have hS_conv : Convex ℝ S := by
    rw [hS_eq]
    exact (convex_pi fun _ _ ↦ convex_Icc 0 1).linear_preimage e.toLinearMap
  have hS_int : (interior S).Nonempty := by
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    refine ⟨c, mem_interior.mpr ⟨ball c (1 / 4), fun x hx ↦ ?_, isOpen_ball,
      mem_ball_self (by norm_num)⟩⟩
    rw [mem_ball, dist_eq_norm] at hx
    have hsq : (x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 < (1 / 4) ^ 2 := by
      have hn : ‖x - c‖ ^ 2 < (1 / 4) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (by norm_num)])
      have heq := norm_sq_eq_two (x - c)
      simp only [c, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      linarith
    have h14 : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
    have h0 : |x 0 - 1 / 2| < |1 / 4| :=
      sq_lt_sq.mp (by nlinarith [sq_nonneg (x 1 - 1 / 2)])
    have h1 : |x 1 - 1 / 2| < |1 / 4| :=
      sq_lt_sq.mp (by nlinarith [sq_nonneg (x 0 - 1 / 2)])
    rw [h14, abs_lt] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hS_dim : dimH S = 2 := by
    simpa [finrank_euclideanSpace_fin] using
      (nonempty_interior_iff_dimH_eq_finrank hS_conv).mp hS_int
  have h_fr_of_y0 : ∀ {z : EuclideanSpace ℝ (Fin 2)}, z ∈ S → z 1 = 0 → z ∈ frontier S := by
    intro z hz hz1
    refine ⟨subset_closure hz, fun hz_int ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
    let δ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, r / 2]
    have hδ_norm : ‖δ‖ = r / 2 := by
      have hsq : ‖δ‖ ^ 2 = (r / 2) ^ 2 := by
        rw [norm_sq_eq_two]
        simp [δ]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hz'_mem : z - δ ∈ S := by
      refine interior_subset (hr_ball ?_)
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hδ_norm]
      linarith
    have hz'_y : (z - δ) 1 = -(r / 2) := by simp [δ, hz1]
    linarith [hz'_mem.2.1]
  have hw₁S : w₁ ∈ S := ⟨⟨by norm_num [w₁], by norm_num [w₁]⟩, ⟨by norm_num [w₁], by norm_num [w₁]⟩⟩
  have hw₂S : w₂ ∈ S := ⟨⟨by norm_num [w₂], by norm_num [w₂]⟩, ⟨by norm_num [w₂], by norm_num [w₂]⟩⟩
  have hw₁_fr : w₁ ∈ frontier S := h_fr_of_y0 hw₁S rfl
  have hw₂_fr : w₂ ∈ frontier S := h_fr_of_y0 hw₂S rfl
  have hw_ne : w₁ ≠ w₂ := by
    intro heq
    have h0 : w₁ 0 = w₂ 0 := congrArg (fun v ↦ v 0) heq
    norm_num [w₁, w₂] at h0
  have hseg_fr : segment ℝ w₁ w₂ ⊆ frontier S := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine h_fr_of_y0 (hS_conv hw₁S hw₂S ha hb hab) ?_
    simp [w₁, w₂]
  have hconn : IsConnected (S \ segment ℝ w₁ w₂) :=
    isConnected_sdiff_segment_of_subset_frontier hS_comp hS_conv hS_dim hseg_fr
  have hnot_conv : ¬ Convex ℝ (S \ segment ℝ w₁ w₂) := by
    intro hconv
    have hnot_seg : ∀ z : EuclideanSpace ℝ (Fin 2),
        (z 0 < 1 / 4 ∨ 3 / 4 < z 0) → z ∉ segment ℝ w₁ w₂ := by
      rintro z hlt ⟨a, b, ha, hb, hab, hcomb⟩
      have h0 : (a • w₁ + b • w₂) 0 = z 0 := congrArg (fun v ↦ v 0) hcomb
      simp only [w₁, w₂, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h0
      rcases hlt with hz | hz <;> linarith
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hp₀ : p₀ ∈ S \ segment ℝ w₁ w₂ :=
      ⟨⟨⟨by norm_num [p₀], by norm_num [p₀]⟩, ⟨by norm_num [p₀], by norm_num [p₀]⟩⟩,
        hnot_seg p₀ (Or.inl (by norm_num [p₀]))⟩
    have hp₁ : p₁ ∈ S \ segment ℝ w₁ w₂ :=
      ⟨⟨⟨by norm_num [p₁], by norm_num [p₁]⟩, ⟨by norm_num [p₁], by norm_num [p₁]⟩⟩,
        hnot_seg p₁ (Or.inr (by norm_num [p₁]))⟩
    have hmid_mem := hconv hp₀ hp₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    refine hmid_mem.2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> norm_num [w₁, w₂, p₀, p₁]
  refine ⟨S, w₁, w₂, hS_comp, hS_conv, hS_dim, hw₁_fr, hw₂_fr, hw_ne, hconn, hnot_conv, ?_⟩
  intro x hx
  have hcomp_eq : connectedComponentIn (S \ segment ℝ w₁ w₂) x = S \ segment ℝ w₁ w₂ :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (hconn.isPreconnected.subset_connectedComponentIn hx Subset.rfl)
  exact ⟨hcomp_eq, by rwa [hcomp_eq]⟩

private lemma ray_nonneg_of_mem_frontier {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_conv : Convex ℝ S)
    {w v : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ frontier S)
    (hm_int : w + (1 / 2 : ℝ) • v ∈ interior S) {t : ℝ} (hxS : w + t • v ∈ S) : 0 ≤ t := by
  by_contra hlt
  push Not at hlt
  set θ : ℝ := (-2 * t) / (1 - 2 * t)
  have hden_pos : 0 < 1 - 2 * t := by linarith
  have hθ_pos : 0 < θ := div_pos (by linarith) hden_pos
  have hθ_lt : θ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hden_ne : 1 - 2 * t ≠ 0 := hden_pos.ne'
  have hc : (1 - (-2 * t) / (1 - 2 * t)) * t + ((-2 * t) / (1 - 2 * t)) * (1 / 2) = 0 := by
    field_simp; ring
  have hcomb : (1 - θ) • (w + t • v) + θ • (w + (1 / 2 : ℝ) • v) = w := by
    dsimp only [θ]
    calc (1 - (-2 * t) / (1 - 2 * t)) • (w + t • v) +
          ((-2 * t) / (1 - 2 * t)) • (w + (1 / 2 : ℝ) • v)
        = w + ((1 - (-2 * t) / (1 - 2 * t)) * t +
            ((-2 * t) / (1 - 2 * t)) * (1 / 2)) • v := by module
      _ = w := by rw [hc, zero_smul, add_zero]
  exact hw.2 (hcomb ▸ hS_conv.combo_self_interior_mem_interior hxS hm_int
    (sub_nonneg.mpr hθ_lt.le) hθ_pos (sub_add_cancel 1 θ))

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the chord line `{x | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ = 0}`
intersects the compact convex set `S` in the exact closed segment `segment ℝ w₁ w₂`. -/
theorem inter_inner_perpUnit_eq_zero_eq_segment {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    S ∩ {x | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ = 0} = segment ℝ w₁ w₂ := by
  have hw₁S : w₁ ∈ S := mem_of_mem_frontier_of_isCompact hS_comp hw₁
  have hw₂S : w₂ ∈ S := mem_of_mem_frontier_of_isCompact hS_comp hw₂
  have hm_int : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ ∈ interior S :=
    (not_segment_subset_frontier_iff hS_comp hS_conv hw₁ hw₂).mp hcut midpoint_mem_openSegment
  refine Subset.antisymm (fun x ⟨hxS, hx0⟩ ↦ ?_) (fun x hx ↦
    ⟨hS_conv.segment_subset hw₁S hw₂S hx, inner_sub_perpUnit_eq_zero_of_mem_segment w₁ w₂ hx⟩)
  set v : EuclideanSpace ℝ (Fin 2) := w₂ - w₁
  have hv : v ≠ 0 := sub_ne_zero.mpr hw.symm
  set t : ℝ := ⟪x - w₁, ‖v‖⁻¹ • v⟫ * ‖v‖⁻¹
  have hx_v : x = w₁ + t • v := eq_add_of_sub_eq' <| by
    have hexp := eq_inner_smul_add_inner_perpUnit_smul hv (x - w₁)
    change ⟪x - w₁, perpUnit v⟫ = 0 at hx0
    rwa [hx0, zero_smul, add_zero, smul_smul] at hexp
  have ht_nonneg : 0 ≤ t := ray_nonneg_of_mem_frontier hS_conv hw₁
    (by convert hm_int using 1; dsimp only [v]; module) (hx_v ▸ hxS)
  have ht_le : t ≤ 1 := sub_nonneg.mp <| ray_nonneg_of_mem_frontier hS_conv hw₂
    (v := w₁ - w₂) (by convert hm_int using 1; module)
    (by convert hxS using 1; rw [hx_v]; dsimp only [v]; module)
  refine ⟨1 - t, t, sub_nonneg.mpr ht_le, ht_nonneg, sub_add_cancel 1 t, ?_⟩
  rw [hx_v]; dsimp only [v]; module

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, removing `segment ℝ w₁ w₂` decomposes `S` into the two
open-half-plane pieces `{x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` and
`{x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0}`. -/
theorem sdiff_segment_eq_union_chordSides {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    S \ segment ℝ w₁ w₂ =
      {x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫} ∪
        {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0} := by
  rw [← inter_inner_perpUnit_eq_zero_eq_segment hS_comp hS_conv hw₁ hw₂ hw hcut]
  ext x; simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_union]
  refine ⟨fun ⟨hxS, hnot⟩ ↦ (lt_or_gt_of_ne fun h0 ↦ hnot ⟨hxS, h0⟩).elim
    (fun hlt ↦ Or.inr ⟨hxS, hlt⟩) (fun hgt ↦ Or.inl ⟨hxS, hgt⟩), ?_⟩
  rintro (⟨hxS, hgt⟩ | ⟨hxS, hlt⟩)
  · exact ⟨hxS, fun ⟨_, h0⟩ ↦ hgt.ne' h0⟩
  · exact ⟨hxS, fun ⟨_, h0⟩ ↦ hlt.ne h0⟩

/-- The positive and negative open-half-plane chord sides of `S` are disjoint. -/
theorem disjoint_chordSides (S : Set (EuclideanSpace ℝ (Fin 2)))
    (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    Disjoint {x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}
      {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0} :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ lt_asymm hx₁.2 hx₂.2

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the interior of `S` meets both open half-planes
determined by the chord `[w₁, w₂]`. -/
theorem exists_mem_interior_pos_and_neg {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    (∃ x₁ ∈ interior S, 0 < ⟪x₁ - w₁, perpUnit (w₂ - w₁)⟫) ∧
      ∃ x₂ ∈ interior S, ⟪x₂ - w₁, perpUnit (w₂ - w₁)⟫ < 0 := by
  have hopen := (not_segment_subset_frontier_iff hS_comp hS_conv hw₁ hw₂).mp hcut
  set m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior m (hopen midpoint_mem_openSegment)
  set n : EuclideanSpace ℝ (Fin 2) := perpUnit (w₂ - w₁)
  have hn_norm : ‖n‖ = 1 := norm_perpUnit (sub_ne_zero.mpr hw.symm)
  have hm_zero : ⟪m - w₁, n⟫ = 0 :=
    inner_sub_perpUnit_eq_zero_of_mem_segment w₁ w₂
      (openSegment_subset_segment ℝ w₁ w₂ midpoint_mem_openSegment)
  constructor
  · refine ⟨m + (r / 2) • n, hr_ball ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hn_norm, mul_one]; linarith
    · rw [add_sub_right_comm, inner_add_left, hm_zero, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn_norm]; linarith
  · refine ⟨m - (r / 2) • n, hr_ball ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), hn_norm, mul_one]; linarith
    · rw [sub_right_comm, inner_sub_left, hm_zero, zero_sub, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn_norm]; linarith

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the positive open-half-plane side of `S` is nonempty. -/
theorem nonempty_posChordSide {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    {x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}.Nonempty := by
  obtain ⟨⟨x₁, hx₁_int, hx₁_pos⟩, -⟩ :=
    exists_mem_interior_pos_and_neg hS_comp hS_conv hw₁ hw₂ hw hcut
  exact ⟨x₁, interior_subset hx₁_int, hx₁_pos⟩

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the negative open-half-plane side of `S` is nonempty. -/
theorem nonempty_negChordSide {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0}.Nonempty := by
  obtain ⟨-, ⟨x₂, hx₂_int, hx₂_neg⟩⟩ :=
    exists_mem_interior_pos_and_neg hS_comp hS_conv hw₁ hw₂ hw hcut
  exact ⟨x₂, interior_subset hx₂_int, hx₂_neg⟩

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the two open-half-plane sides of `S` are distinct. -/
theorem ne_chordSides {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    {x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫} ≠
      {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0} := by
  intro heq
  obtain ⟨x, hx⟩ := nonempty_posChordSide hS_comp hS_conv hw₁ hw₂ hw hcut
  exact (disjoint_chordSides S w₁ w₂).le_bot ⟨hx, heq ▸ hx⟩

private lemma convex_inter_pos_inner {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_conv : Convex ℝ S)
    (w₁ u : EuclideanSpace ℝ (Fin 2)) : Convex ℝ {x ∈ S | 0 < ⟪x - w₁, u⟫} := by
  rintro x ⟨hxS, hx_pos⟩ y ⟨hyS, hy_pos⟩ a b ha hb hab
  refine ⟨hS_conv hxS hyS ha hb hab, ?_⟩
  have hsub : a • x + b • y - w₁ = a • (x - w₁) + b • (y - w₁) := by
    calc a • x + b • y - w₁ = a • x + b • y - (a + b) • w₁ := by rw [hab, one_smul]
      _ = a • (x - w₁) + b • (y - w₁) := by module
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; linarith
  · nlinarith

/-- For any convex set `S ⊆ ℝ²`, the positive open-half-plane slice
`{x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` is convex. -/
theorem convex_posChordSide {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_conv : Convex ℝ S)
    (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫} :=
  convex_inter_pos_inner hS_conv w₁ (perpUnit (w₂ - w₁))

/-- For any convex set `S ⊆ ℝ²`, the negative open-half-plane slice
`{x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0}` is convex. -/
theorem convex_negChordSide {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_conv : Convex ℝ S)
    (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0} := by
  have heq : {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0} =
      {x ∈ S | 0 < ⟪x - w₁, -perpUnit (w₂ - w₁)⟫} := by
    ext x; simp only [mem_ofPred_eq, inner_neg_right, neg_pos]
  rw [heq]
  exact convex_inter_pos_inner hS_conv w₁ (-perpUnit (w₂ - w₁))

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the positive open-half-plane side of `S` is
connected. -/
theorem isConnected_posChordSide {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    IsConnected {x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫} :=
  (convex_posChordSide hS_conv w₁ w₂).isConnected
    (nonempty_posChordSide hS_comp hS_conv hw₁ hw₂ hw hcut)

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the negative open-half-plane side of `S` is
connected. -/
theorem isConnected_negChordSide {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    IsConnected {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0} :=
  (convex_negChordSide hS_conv w₁ w₂).isConnected
    (nonempty_negChordSide hS_comp hS_conv hw₁ hw₂ hw hcut)

private lemma connectedComponentIn_eq_of_isOpen_sep {X : Type*} [TopologicalSpace X]
    {A S₁ S₂ U₁ U₂ : Set X} (hA : A = S₁ ∪ S₂) (hU₁ : S₁ ⊆ U₁) (hU₂ : S₂ ⊆ U₂)
    (hU₁o : IsOpen U₁) (hU₂o : IsOpen U₂) (hdisj : Disjoint U₁ U₂)
    (hS₁c : IsPreconnected S₁) {x : X} (hx : x ∈ S₁) :
    connectedComponentIn A x = S₁ := by
  have hxA : x ∈ A := hA ▸ Or.inl hx
  refine Subset.antisymm (fun y hy ↦ ?_)
    (hS₁c.subset_connectedComponentIn hx (hA ▸ subset_union_left))
  have hyA : y ∈ A := connectedComponentIn_subset A x hy
  have hsub : connectedComponentIn A x ⊆ U₁ ∪ U₂ :=
    (connectedComponentIn_subset A x).trans (hA ▸ union_subset_union hU₁ hU₂)
  rcases isPreconnected_connectedComponentIn.subset_or_subset hU₁o hU₂o hdisj hsub with hC₁ | hC₂
  · exact (hA ▸ hyA).elim id fun hy₂ ↦ (hdisj.le_bot ⟨hC₁ hy, hU₂ hy₂⟩).elim
  · exact (hdisj.le_bot ⟨hU₁ hx, hC₂ (mem_connectedComponentIn hxA)⟩).elim

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the connected component of any `x` in the positive side
`S₁` within `S \ segment ℝ w₁ w₂` equals `S₁`. -/
theorem connectedComponentIn_sdiff_segment_pos {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ {z ∈ S | 0 < ⟪z - w₁, perpUnit (w₂ - w₁)⟫}) :
    connectedComponentIn (S \ segment ℝ w₁ w₂) x =
      {z ∈ S | 0 < ⟪z - w₁, perpUnit (w₂ - w₁)⟫} := by
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < ⟪z - w₁, perpUnit (w₂ - w₁)⟫}
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | ⟪z - w₁, perpUnit (w₂ - w₁)⟫ < 0}
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z - w₁, perpUnit (w₂ - w₁)⟫ :=
    (continuous_id.sub continuous_const).inner continuous_const
  exact connectedComponentIn_eq_of_isOpen_sep
    (sdiff_segment_eq_union_chordSides hS_comp hS_conv hw₁ hw₂ hw hcut)
    (fun _ hz ↦ hz.2) (fun _ hz ↦ hz.2) (isOpen_lt continuous_const hcont)
    (isOpen_lt hcont continuous_const) (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁ h₂)
    (convex_posChordSide hS_conv w₁ w₂).isPreconnected hx

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the connected component of any `x` in the negative side
`S₂` within `S \ segment ℝ w₁ w₂` equals `S₂`. -/
theorem connectedComponentIn_sdiff_segment_neg {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ {z ∈ S | ⟪z - w₁, perpUnit (w₂ - w₁)⟫ < 0}) :
    connectedComponentIn (S \ segment ℝ w₁ w₂) x =
      {z ∈ S | ⟪z - w₁, perpUnit (w₂ - w₁)⟫ < 0} := by
  have hside : ∀ z : EuclideanSpace ℝ (Fin 2),
      ⟪z - w₁, perpUnit (w₂ - w₁)⟫ < 0 ↔ 0 < ⟪z - w₂, perpUnit (w₁ - w₂)⟫ := by
    intro z
    have hsub : z - w₂ = (z - w₁) - (w₂ - w₁) := by module
    have hneg : w₁ - w₂ = -(w₂ - w₁) := by module
    rw [hsub, hneg, perpUnit_neg, inner_neg_right, inner_sub_left (z - w₁), inner_self_perpUnit,
      sub_zero, neg_pos]
  have hset : {z ∈ S | ⟪z - w₁, perpUnit (w₂ - w₁)⟫ < 0} =
      {z ∈ S | 0 < ⟪z - w₂, perpUnit (w₁ - w₂)⟫} := by
    ext z; exact and_congr_right fun _ ↦ hside z
  rw [segment_symm ℝ w₁ w₂, hset]
  exact connectedComponentIn_sdiff_segment_pos hS_comp hS_conv hw₂ hw₁ hw.symm
    (segment_symm ℝ w₁ w₂ ▸ hcut) (hset ▸ hx)

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the set of connected components of
`S \ segment ℝ w₁ w₂` is the two-element pair `{S₁, S₂}`. -/
theorem connectedComponents_sdiff_segment_eq_pair {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    {C | ∃ x ∈ S \ segment ℝ w₁ w₂, C = connectedComponentIn (S \ segment ℝ w₁ w₂) x} =
      {{x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫},
        {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0}} := by
  have hunion := sdiff_segment_eq_union_chordSides hS_comp hS_conv hw₁ hw₂ hw hcut
  ext C
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hunion ▸ hx with hx₁ | hx₂
    · exact Or.inl (connectedComponentIn_sdiff_segment_pos hS_comp hS_conv hw₁ hw₂ hw hcut hx₁)
    · exact Or.inr (connectedComponentIn_sdiff_segment_neg hS_comp hS_conv hw₁ hw₂ hw hcut hx₂)
  · rintro (rfl | rfl)
    · obtain ⟨x₁, hx₁⟩ := nonempty_posChordSide hS_comp hS_conv hw₁ hw₂ hw hcut
      exact ⟨x₁, hunion ▸ Or.inl hx₁,
        (connectedComponentIn_sdiff_segment_pos hS_comp hS_conv hw₁ hw₂ hw hcut hx₁).symm⟩
    · obtain ⟨x₂, hx₂⟩ := nonempty_negChordSide hS_comp hS_conv hw₁ hw₂ hw hcut
      exact ⟨x₂, hunion ▸ Or.inr hx₂,
        (connectedComponentIn_sdiff_segment_neg hS_comp hS_conv hw₁ hw₂ hw hcut hx₂).symm⟩

/-- For a compact convex planar set `S` with `dimH S = 2` and distinct boundary points
`w₁, w₂ ∈ frontier S`, removing the chord `segment ℝ w₁ w₂` disconnects `S \ segment ℝ w₁ w₂` if
and only if `¬ segment ℝ w₁ w₂ ⊆ frontier S`. -/
theorem not_isPreconnected_sdiff_segment_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_dim : dimH S = 2)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S)
    (hw : w₁ ≠ w₂) :
    ¬ IsPreconnected (S \ segment ℝ w₁ w₂) ↔ ¬ segment ℝ w₁ w₂ ⊆ frontier S := by
  constructor
  · intro hnot hseg
    exact hnot (isConnected_sdiff_segment_of_subset_frontier hS_comp hS_conv hS_dim hseg).2
  · intro hcut hpre
    let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < ⟪z - w₁, perpUnit (w₂ - w₁)⟫}
    let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | ⟪z - w₁, perpUnit (w₂ - w₁)⟫ < 0}
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z - w₁, perpUnit (w₂ - w₁)⟫ :=
      (continuous_id.sub continuous_const).inner continuous_const
    have hunion := sdiff_segment_eq_union_chordSides hS_comp hS_conv hw₁ hw₂ hw hcut
    have hsub : S \ segment ℝ w₁ w₂ ⊆ U₁ ∪ U₂ :=
      hunion ▸ union_subset_union (fun _ hz ↦ hz.2) (fun _ hz ↦ hz.2)
    obtain ⟨x₁, hx₁⟩ := nonempty_posChordSide hS_comp hS_conv hw₁ hw₂ hw hcut
    obtain ⟨x₂, hx₂⟩ := nonempty_negChordSide hS_comp hS_conv hw₁ hw₂ hw hcut
    rcases hpre.subset_or_subset (isOpen_lt continuous_const hcont)
      (isOpen_lt hcont continuous_const) (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁ h₂)
      hsub with h₁ | h₂
    · exact lt_asymm (h₁ (hunion ▸ Or.inr hx₂)) hx₂.2
    · exact lt_asymm hx₁.2 (h₂ (hunion ▸ Or.inl hx₁))

/-- **Repaired planar chord-cut decomposition**: for any compact convex set `S ⊆ ℝ²` and distinct
boundary points `w₁, w₂ ∈ frontier S` whose chord is not contained in `frontier S`, the two open
half-plane slices `S₁ = {x ∈ S | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` and
`S₂ = {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0}` are nonempty, disjoint, distinct, convex, and
connected, and form the exact two connected components of `S \ segment ℝ w₁ w₂`. -/
theorem chord_cut_components_convex {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    let n := perpUnit (w₂ - w₁)
    let S₁ := {x ∈ S | 0 < ⟪x - w₁, n⟫}
    let S₂ := {x ∈ S | ⟪x - w₁, n⟫ < 0}
    S ∩ {x | ⟪x - w₁, n⟫ = 0} = segment ℝ w₁ w₂ ∧
      S \ segment ℝ w₁ w₂ = S₁ ∪ S₂ ∧
      Disjoint S₁ S₂ ∧ S₁.Nonempty ∧ S₂.Nonempty ∧ S₁ ≠ S₂ ∧
      Convex ℝ S₁ ∧ Convex ℝ S₂ ∧ IsConnected S₁ ∧ IsConnected S₂ ∧
      (∀ x ∈ S₁, connectedComponentIn (S \ segment ℝ w₁ w₂) x = S₁) ∧
      (∀ x ∈ S₂, connectedComponentIn (S \ segment ℝ w₁ w₂) x = S₂) ∧
      {C | ∃ x ∈ S \ segment ℝ w₁ w₂, C = connectedComponentIn (S \ segment ℝ w₁ w₂) x} =
        {S₁, S₂} :=
  ⟨inter_inner_perpUnit_eq_zero_eq_segment hS_comp hS_conv hw₁ hw₂ hw hcut,
    sdiff_segment_eq_union_chordSides hS_comp hS_conv hw₁ hw₂ hw hcut,
    disjoint_chordSides S w₁ w₂, nonempty_posChordSide hS_comp hS_conv hw₁ hw₂ hw hcut,
    nonempty_negChordSide hS_comp hS_conv hw₁ hw₂ hw hcut,
    ne_chordSides hS_comp hS_conv hw₁ hw₂ hw hcut,
    convex_posChordSide hS_conv w₁ w₂, convex_negChordSide hS_conv w₁ w₂,
    isConnected_posChordSide hS_comp hS_conv hw₁ hw₂ hw hcut,
    isConnected_negChordSide hS_comp hS_conv hw₁ hw₂ hw hcut,
    fun _ hx ↦ connectedComponentIn_sdiff_segment_pos hS_comp hS_conv hw₁ hw₂ hw hcut hx,
    fun _ hx ↦ connectedComponentIn_sdiff_segment_neg hS_comp hS_conv hw₁ hw₂ hw hcut hx,
    connectedComponents_sdiff_segment_eq_pair hS_comp hS_conv hw₁ hw₂ hw hcut⟩

/-- On any strictly convex compact planar set `S`, every chord between distinct boundary points
`w₁, w₂ ∈ frontier S` automatically satisfies `¬ segment ℝ w₁ w₂ ⊆ frontier S`. -/
theorem not_segment_subset_frontier_of_strictConvex {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_strict : StrictConvex ℝ S)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S)
    (hw : w₁ ≠ w₂) : ¬ segment ℝ w₁ w₂ ⊆ frontier S := fun hseg ↦ by
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨S, hS_conv, hS_comp, ⟨w₁, mem_of_mem_frontier_of_isCompact hS_comp hw₁⟩⟩
  exact hw ((K.strictConvex_iff_no_segment_frontier).mp hS_strict w₁ hw₁ w₂ hw₂
    ((openSegment_subset_segment ℝ w₁ w₂).trans hseg))

/-- **Active positive witness** on the closed unit disk `closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)` with antipodal boundary points `w₁ = (-1, 0)` and `w₂ = (1, 0)`,
satisfying all hypotheses of the repaired chord-cut and half-plane decomposition theorems. -/
theorem closedBall_unit_chord_cut_witness :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsCompact S ∧ Convex ℝ S ∧ dimH S = 2 ∧
      w₁ ∈ frontier S ∧ w₂ ∈ frontier S ∧ w₁ ≠ w₂ ∧
      ¬ segment ℝ w₁ w₂ ⊆ frontier S := by
  intro S w₁ w₂
  have hcomp : IsCompact S := isCompact_closedBall 0 1
  have hconv : Convex ℝ S := convex_closedBall 0 1
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior S :=
    mem_interior.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self zero_lt_one⟩
  have hdim : dimH S = 2 := by
    simpa [finrank_euclideanSpace_fin] using
      (nonempty_interior_iff_dimH_eq_finrank hconv).mp ⟨0, h0_int⟩
  have hfr_unit : ∀ a : ℝ, a ^ 2 = 1 →
      (WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2)) ∈ frontier S := fun a ha ↦ by
    rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_eq_two]; simpa using ha)
  have hw₁_fr : w₁ ∈ frontier S := hfr_unit (-1) (by norm_num)
  have hw₂_fr : w₂ ∈ frontier S := hfr_unit 1 (by norm_num)
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ by
    have h0 : w₁ 0 = w₂ 0 := congrArg (fun v ↦ v 0) heq; norm_num [w₁, w₂] at h0
  have hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S := fun hsub ↦
    (hsub ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by ext i; fin_cases i <;> norm_num [w₁, w₂]⟩).2 h0_int
  exact ⟨hcomp, hconv, hdim, hw₁_fr, hw₂_fr, hw_ne, hcut⟩

end ChordCut

end Papers.arxiv_2201_10100
