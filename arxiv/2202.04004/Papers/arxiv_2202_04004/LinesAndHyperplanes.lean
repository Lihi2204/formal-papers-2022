module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Bianchi, Richard J. Gardner, Paolo
   Gronchi, "Full rotational symmetry from reflections or rotational symmetries in finitely many
   subspaces", arXiv:2202.04004, https://arxiv.org/abs/2202.04004, DOI:
   https://doi.org/10.1512/iumj.2022.71.9818. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04004.Defs
public import Papers.arxiv_2202_04004.RotationalSymmetry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Full Rotational Symmetry from Reflections in Lines and Hyperplanes (`arXiv:2202.04004`)

Topological symmetry lemma for closed subsets of the unit sphere invariant under a line stabilizer
and a line-moving orthogonal transformation, irrational-angle line rotations via Kronecker
approximation, the pairwise reflection-product sphere theorem, and the line and hyperplane
reflection theorems for Gabriele Bianchi, Richard J. Gardner, and Paolo Gronchi, *Full rotational
symmetry from reflections or rotational symmetries in finitely many subspaces* (`arXiv:2202.04004`).
All results are proved under standard Lean axioms.

## Main declarations

- **Line-stabilizer sphere lemma**: `lemma_MS`.
- **Irrational angle between lines and 2D density**: `IrrationalAngleLines`,
  `irrationalAngleLines_def`, `irrationalAngleLines_symm`, `irrationalAngleLines_iff_of_unit`,
  `sphere_inter_sup_add_subset_of_irrationalAngleLines`.
- **Line and hyperplane reflection theorems**: `eq_sphere_of_pairwise_reflection_invariant`,
  `teo_sphericalsym_lines`, `burchard_chambers_dranovski_prop42`, `remoct16_osymmetric_iff`.

## Source correspondence

- Section 3 (`Reflections9.tex`, lines 158–173, Fig. 1): Lemma 3.1 (`lemma_MS`).
- Section 3 (`Reflections9.tex`, lines 184–216): Theorem 3.2 (`teo_sphericalsym_lines`), proved via
  the unified pairwise-product theorem `eq_sphere_of_pairwise_reflection_invariant`.
- Section 3 (`Reflections9.tex`, lines 218–220): Burchard–Chambers–Dranovski Proposition 4.2
  (`burchard_chambers_dranovski_prop42`).
- Section 3 (`Reflections9.tex`, lines 221–227): Remark 3.3 (`remoct16_osymmetric_iff`).
-/

public section

namespace Papers.arxiv_2202_04004

open scoped Pointwise RealInnerProductSpace
open Convex Metric Module Submodule

/-! ### Topological sphere lemma for a line stabilizer -/

section LemmaMSHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_unit_span_eq_of_finrank_eq_one {H : Submodule ℝ E}
    (hH : Module.finrank ℝ H = 1) :
    ∃ e : E, e ∈ H ∧ ‖e‖ = 1 ∧ H = ℝ ∙ e := by
  have hpos : 0 < Module.finrank ℝ H := by omega
  have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvn : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hv (Subtype.ext h)
  let e : E := ‖(v : E)‖⁻¹ • (v : E)
  have heH : e ∈ H := H.smul_mem _ v.2
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hvn]
  exact ⟨e, heH, he_norm,
    eq_span_singleton_of_mem_of_finrank_eq_one hH heH (fun h ↦ by simp [h] at he_norm)⟩

private theorem norm_add_smul_eq_one_of_orth {e w : E} {t : ℝ}
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (horth : ⟪e, w⟫ = 0) (ht : t ^ 2 ≤ 1) :
    ‖t • e + Real.sqrt (1 - t ^ 2) • w‖ = 1 := by
  have hinner : ⟪t • e, Real.sqrt (1 - t ^ 2) • w⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hsq : ‖t • e + Real.sqrt (1 - t ^ 2) • w‖ ^ 2 = 1 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner, ← sq, ← sq,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he, hw, mul_one, mul_one,
      sq_abs, sq_abs, Real.sq_sqrt (by linarith)]
    ring
  nlinarith [norm_nonneg (t • e + Real.sqrt (1 - t ^ 2) • w)]

private theorem inner_add_smul_orth {H : Submodule ℝ E} {e : E} (heH : e ∈ H) (he : ‖e‖ = 1)
    {t s : ℝ} {w : Hᗮ} :
    ⟪t • e + s • (w : E), e⟫ = t := by
  have horth : ⟪(w : E), e⟫ = 0 := Submodule.inner_left_of_mem_orthogonal heH w.2
  simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he, horth]
  simp

private theorem exists_orth_unit_of_inner_lt_one {H : Submodule ℝ E} {e : E}
    (heH : e ∈ H) (he_norm : ‖e‖ = 1) (hspan : H = ℝ ∙ e) {u : E} (hu : ‖u‖ = 1)
    {t : ℝ} (hfu : ⟪u, e⟫ = t) (ht : t ^ 2 < 1) :
    ∃ w : sphere (0 : Hᗮ) 1, t • e + Real.sqrt (1 - t ^ 2) • ((w : Hᗮ) : E) = u := by
  let z : E := u - t • e
  have hz_orth : z ∈ Hᗮ := by
    rw [hspan, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [z, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
    rw [real_inner_comm u e, hfu]
    ring
  have hsq : t ^ 2 + ‖z‖ ^ 2 = 1 := by
    have h1 : ⟪t • e, z⟫ = 0 := Submodule.inner_right_of_mem_orthogonal (H.smul_mem t heH) hz_orth
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
    have hadd : t • e + z = u := add_sub_cancel _ _
    rw [hadd, ← sq, ← sq, ← sq, hu, one_pow, norm_smul, Real.norm_eq_abs, he_norm,
      mul_one, sq_abs] at h2
    exact h2.symm
  have hz_norm : ‖z‖ = Real.sqrt (1 - t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    congr 1
    linarith
  have hr_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by linarith)
  let w : sphere (0 : Hᗮ) 1 := ⟨⟨(Real.sqrt (1 - t ^ 2))⁻¹ • z, Hᗮ.smul_mem _ hz_orth⟩, by
    rw [mem_sphere_zero_iff_norm]
    change ‖(Real.sqrt (1 - t ^ 2))⁻¹ • z‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr_pos.le, hz_norm, inv_mul_cancel₀ hr_pos.ne']⟩
  refine ⟨w, ?_⟩
  change t • e + Real.sqrt (1 - t ^ 2) • ((Real.sqrt (1 - t ^ 2))⁻¹ • z) = u
  rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]

private theorem inner_eq_iff_mem_orthogonal_add {H : Submodule ℝ E} {e : E}
    (heH : e ∈ H) (hspan : H = ℝ ∙ e) (x y : E) :
    ⟪y, e⟫ = ⟪x, e⟫ ↔ y ∈ (Hᗮ : Set E) + {x} := by
  constructor
  · intro h
    refine ⟨y - x, ?_, x, rfl, sub_add_cancel y x⟩
    rw [SetLike.mem_coe, hspan, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, real_inner_comm y e, real_inner_comm x e, h, sub_self]
  · rintro ⟨w, hw, x', hx', hadd⟩
    rw [Set.mem_singleton_iff] at hx'
    rw [hx'] at hadd
    change w + x = y at hadd
    have hwe : ⟪w, e⟫ = 0 := Submodule.inner_left_of_mem_orthogonal heH hw
    rw [← hadd, inner_add_left, hwe, zero_add]

private theorem mem_line_iff_abs_inner_eq_one {H : Submodule ℝ E} {e : E}
    (heH : e ∈ H) (he_norm : ‖e‖ = 1) (hspan : H = ℝ ∙ e) {x : E} (hx : ‖x‖ = 1) :
    x ∈ H ↔ |⟪x, e⟫| = 1 := by
  have horth : ⟪⟪x, e⟫ • e, x - ⟪x, e⟫ • e⟫ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
    simp [real_inner_comm]
  have hpyth : ⟪x, e⟫ ^ 2 + ‖x - ⟪x, e⟫ • e‖ ^ 2 = 1 := by
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [add_sub_cancel, ← sq, ← sq, ← sq, hx, one_pow, norm_smul, Real.norm_eq_abs, he_norm,
      mul_one, sq_abs] at h1
    exact h1.symm
  constructor
  · intro hxH
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hxH)
    have hc : |c| = 1 := by simpa [norm_smul, Real.norm_eq_abs, he_norm] using hx
    rw [inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
    simpa using hc
  · intro habs
    have hsq : ⟪x, e⟫ ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
    have hz : ‖x - ⟪x, e⟫ • e‖ = 0 := by nlinarith [norm_nonneg (x - ⟪x, e⟫ • e)]
    rw [sub_eq_zero.mp (norm_eq_zero.mp hz)]
    exact H.smul_mem _ heH

private theorem abs_inner_le_one_of_norm_eq_one {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    |⟪x, e⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm x e
  rwa [hx, he, mul_one] at h

private theorem frontier_image_toHomeomorphSphere {S : Set E} {ψ : E ≃ₗᵢ[ℝ] E} (hψ : ψ '' S = S) :
    toHomeomorphSphere ψ '' frontier (Subtype.val ⁻¹' S : Set (sphere (0 : E) 1)) =
      frontier (Subtype.val ⁻¹' S : Set (sphere (0 : E) 1)) := by
  have hpre : toHomeomorphSphere ψ '' (Subtype.val ⁻¹' S : Set (sphere (0 : E) 1)) =
      (Subtype.val ⁻¹' S : Set (sphere (0 : E) 1)) := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      change ψ (w : E) ∈ S
      rw [← hψ]
      exact ⟨w, hw, rfl⟩
    · intro hu
      refine ⟨toHomeomorphSphere ψ.symm u, ?_, ?_⟩
      · change ψ.symm (u : E) ∈ S
        have hmem : ψ (ψ.symm (u : E)) ∈ S := by rwa [ψ.apply_symm_apply]
        rw [← hψ] at hmem
        obtain ⟨z, hz, hz_eq⟩ := hmem
        rwa [ψ.injective hz_eq] at hz
      · apply Subtype.ext
        simp
  rw [Homeomorph.image_frontier, hpre]

private theorem interior_frontier_eq_empty_of_isClosed {X : Type*} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) : interior (frontier F) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  exact (interior_subset hx).2 (interior_mono hF.frontier_subset hx)

end LemmaMSHelpers

section LemmaMS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `H` is a 1-dimensional subspace of an inner product space `E` of dimension at least `3` and
`φ ∈ O(E)` does not preserve `H`, then every nonempty closed subset `S` of the unit sphere invariant
under `φ` and under the pointwise stabilizer `orthogonalStabilizer H` coincides with the entire unit
sphere. -/
theorem lemma_MS {H : Submodule ℝ E} (hE : 3 ≤ Module.finrank ℝ E)
    (hH : Module.finrank ℝ H = 1) {φ : E ≃ₗᵢ[ℝ] E} (hφ : H.map φ.toLinearMap ≠ H)
    {S : Set E} (hS_sub : S ⊆ sphere (0 : E) 1) (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_φ : φ '' S = S) (hS_stab : IsGroupInvariantSet (orthogonalStabilizer H) S) :
    S = sphere (0 : E) 1 := by
  by_contra hne
  obtain ⟨eH, heH_mem, heH_norm, hH_span⟩ := exists_unit_span_eq_of_finrank_eq_one hH
  have hperp_dim : 2 ≤ Module.finrank ℝ Hᗮ := by
    have hsum := H.finrank_add_finrank_orthogonal
    omega
  have hperp_rank : 1 < Module.rank ℝ Hᗮ := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ Hᗮ)
  have hsp_conn : IsConnected (sphere (0 : Hᗮ) 1) :=
    isConnected_sphere hperp_rank (0 : Hᗮ) zero_le_one
  have : PreconnectedSpace (sphere (0 : Hᗮ) 1) :=
    Subtype.preconnectedSpace hsp_conn.isPreconnected
  let U := sphere (0 : E) 1
  let S' : Set U := Subtype.val ⁻¹' S
  have hS'_cl : IsClosed S' := hS_cl.preimage continuous_subtype_val
  let f : U → ℝ := fun u ↦ ⟪(u : E), eH⟫
  have hf_cont : Continuous f := Continuous.inner continuous_subtype_val continuous_const
  let W : Set U := {u : U | (u : E) ∉ H}
  have hW_eq : W = f ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext u
    have hu_norm : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hle : |f u| ≤ 1 := abs_inner_le_one_of_norm_eq_one heH_norm hu_norm
    simp only [W, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
    rw [mem_line_iff_abs_inner_eq_one heH_mem heH_norm hH_span hu_norm]
    exact ⟨fun h ↦ abs_lt.mp (lt_of_le_of_ne hle h), fun h heq ↦ by linarith [abs_lt.mpr h]⟩
  have hslice_map : ∀ t : ℝ, t ^ 2 ≤ 1 →
      ∀ w : sphere (0 : Hᗮ) 1,
        t • eH + Real.sqrt (1 - t ^ 2) • ((w : Hᗮ) : E) ∈ sphere (0 : E) 1 := fun t ht w ↦
    mem_sphere_zero_iff_norm.mpr <| norm_add_smul_eq_one_of_orth heH_norm
      (mem_sphere_zero_iff_norm.mp w.2) (Submodule.inner_right_of_mem_orthogonal heH_mem w.1.2) ht
  have hW_conn : IsPreconnected W := by
    have : PreconnectedSpace (Set.Ioo (-1 : ℝ) 1) :=
      Subtype.preconnectedSpace (isConnected_Ioo (by norm_num : (-1 : ℝ) < 1)).isPreconnected
    let Φ : Set.Ioo (-1 : ℝ) 1 × sphere (0 : Hᗮ) 1 → U := fun p ↦
      ⟨p.1.1 • eH + Real.sqrt (1 - p.1.1 ^ 2) • ((p.2 : Hᗮ) : E),
        hslice_map p.1.1 (by nlinarith [p.1.2.1, p.1.2.2]) p.2⟩
    have hΦ_cont : Continuous Φ := by
      refine Continuous.subtype_mk ?_ _
      refine ((continuous_subtype_val.comp continuous_fst).smul continuous_const).add ?_
      refine (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_subtype_val.comp continuous_fst).pow 2))).smul ?_
      exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hΦ_range : Φ '' Set.univ = W := by
      ext u
      rw [hW_eq]
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨⟨t, ht⟩, w⟩, rfl⟩
        have hfu : f (Φ (⟨t, ht⟩, w)) = t := inner_add_smul_orth heH_mem heH_norm
        rwa [hfu]
      · intro hfu
        obtain ⟨w, hw⟩ := exists_orth_unit_of_inner_lt_one heH_mem heH_norm hH_span
          (mem_sphere_zero_iff_norm.mp u.2) rfl (by nlinarith [hfu.1, hfu.2])
        exact ⟨(⟨f u, hfu⟩, w), Subtype.ext hw⟩
    rw [← hΦ_range]
    exact isPreconnected_univ.image Φ hΦ_cont.continuousOn
  have hS'_inter_W : (W ∩ S').Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨x₀, hx₀S⟩ := hS_ne
    have hx₀_sp : x₀ ∈ sphere (0 : E) 1 := hS_sub hx₀S
    have hx₀H : x₀ ∈ H := by
      by_contra hx₀nH
      have hmem : (⟨x₀, hx₀_sp⟩ : U) ∈ W ∩ S' := ⟨hx₀nH, hx₀S⟩
      rw [hempty] at hmem
      exact hmem
    have hx₀0 : x₀ ≠ 0 := fun h0 ↦ by simpa [h0] using mem_sphere_zero_iff_norm.mp hx₀_sp
    have hH_x0 : H = ℝ ∙ x₀ := eq_span_singleton_of_mem_of_finrank_eq_one hH hx₀H hx₀0
    have hφx₀S : φ x₀ ∈ S := hS_φ ▸ ⟨x₀, hx₀S, rfl⟩
    have hφx₀H : φ x₀ ∈ H := by
      by_contra hnot
      have hmem : (⟨φ x₀, hS_sub hφx₀S⟩ : U) ∈ W ∩ S' := ⟨hnot, hφx₀S⟩
      rw [hempty] at hmem
      exact hmem
    have hle : H.map φ.toLinearMap ≤ H := calc
      H.map φ.toLinearMap = (ℝ ∙ x₀).map φ.toLinearMap := by rw [hH_x0]
      _ ≤ H := by
        rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
        exact hφx₀H
    exact hφ (Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq φ.toLinearEquiv H))
  have hSc_inter_W : (W ∩ S'ᶜ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hW_sub : W ⊆ S' := fun u hu ↦ by
      by_contra hnot
      have hmem : u ∈ W ∩ S'ᶜ := ⟨hu, hnot⟩
      rw [hempty] at hmem
      exact hmem
    apply hne
    refine Set.Subset.antisymm hS_sub fun x hx ↦ ?_
    by_cases hxH : x ∈ H
    · obtain ⟨w₀, hw₀⟩ := hsp_conn.nonempty
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hH_span ▸ hxH)
      have hc_abs : |c| = 1 := by
        simpa [norm_smul, Real.norm_eq_abs, heH_norm] using mem_sphere_zero_iff_norm.mp hx
      have hc_sq : c ^ 2 = 1 := by rw [← sq_abs, hc_abs, one_pow]
      let α : ℕ → ℝ := fun k ↦ c * (1 - 1 / ((k : ℝ) + 2))
      let seq : ℕ → E := fun k ↦ α k • eH + Real.sqrt (1 - α k ^ 2) • ((w₀ : Hᗮ) : E)
      have hseq_mem : ∀ k : ℕ, seq k ∈ S := fun k ↦ by
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hlt1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [div_pos zero_lt_one hk]
        have hpos1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
          have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
            gcongr
            linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith
        have ht_abs : |α k| < 1 := by
          dsimp [α]
          rwa [abs_mul, hc_abs, one_mul, abs_of_pos hpos1]
        have ht_sq : α k ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (α k)]
        have hsp : seq k ∈ sphere (0 : E) 1 := hslice_map (α k) ht_sq ⟨w₀, hw₀⟩
        have hW_mem : (⟨seq k, hsp⟩ : U) ∈ W := by
          rw [hW_eq, Set.mem_preimage, Set.mem_Ioo]
          have hval : f ⟨seq k, hsp⟩ = α k := inner_add_smul_orth heH_mem heH_norm
          rw [hval]
          exact abs_lt.mp ht_abs
        exact hW_sub hW_mem
      have htend : Filter.Tendsto seq Filter.atTop (nhds (c • eH)) := by
        have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
          simp only [Function.comp_def]
          push_cast
          ring_nf
        have h2 : Filter.Tendsto α Filter.atTop (nhds c) := by
          have hsub : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2))
              Filter.atTop (nhds (1 - 0)) := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
          simpa [α] using (tendsto_const_nhds (x := c)).mul hsub
        have h3 : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (1 - α k ^ 2))
            Filter.atTop (nhds 0) := by
          have hsq' : Filter.Tendsto (fun k : ℕ ↦ 1 - α k ^ 2) Filter.atTop (nhds (1 - c ^ 2)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).sub (h2.pow 2)
          rw [hc_sq, sub_self] at hsq'
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq'
        have hsum := (h2.smul (tendsto_const_nhds (x := eH))).add
          (h3.smul (tendsto_const_nhds (x := ((w₀ : Hᗮ) : E))))
        simpa [seq] using hsum
      exact hS_cl.mem_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)
    · exact hW_sub (show (⟨x, hx⟩ : U) ∈ W from hxH)
  obtain ⟨v, hv_W, hv_fr⟩ : (W ∩ frontier S').Nonempty := by
    classical
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub_int : W ∩ S' ⊆ interior S' := fun u ⟨huW, huS'⟩ ↦ by
      by_contra hnot
      have hmem : u ∈ W ∩ frontier S' := ⟨huW, subset_closure huS', hnot⟩
      rw [hempty] at hmem
      exact hmem
    have hcover : W ⊆ interior S' ∪ S'ᶜ := fun u huW ↦
      if huS' : u ∈ S' then Or.inl (hsub_int ⟨huW, huS'⟩) else Or.inr huS'
    have hne1 : (W ∩ interior S').Nonempty := by
      obtain ⟨u, huW, huS'⟩ := hS'_inter_W
      exact ⟨u, huW, hsub_int ⟨huW, huS'⟩⟩
    obtain ⟨u, _, hu_int, hu_compl⟩ :=
      hW_conn (interior S') S'ᶜ isOpen_interior hS'_cl.isOpen_compl hcover hne1 hSc_inter_W
    exact hu_compl (interior_subset hu_int)
  have hv_Ioo : f v ∈ Set.Ioo (-1 : ℝ) 1 := by rwa [hW_eq] at hv_W
  let t : ℝ := f v
  have ht_lt : t ^ 2 < 1 := by nlinarith [hv_Ioo.1, hv_Ioo.2]
  let r : ℝ := Real.sqrt (1 - t ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have horbit_mem : ∀ x y : U, x ∈ frontier S' → f y = f x → y ∈ frontier S' := by
    intro x y hx_fr hfyx
    have hy_add : (y : E) ∈ (Hᗮ : Set E) + {(x : E)} :=
      (inner_eq_iff_mem_orthogonal_add heH_mem hH_span x y).mp hfyx
    have horb := orbit_orthogonalStabilizer Hᗮ x.2
    rw [H.orthogonal_orthogonal] at horb
    obtain ⟨g, hg, hgx⟩ : (y : E) ∈ (fun g : E ≃ₗᵢ[ℝ] E ↦ g (x : E)) ''
        (orthogonalStabilizer H : Set (E ≃ₗᵢ[ℝ] E)) := horb ▸ ⟨y.2, hy_add⟩
    have hgy : toHomeomorphSphere g x = y := Subtype.ext (by simpa using hgx)
    rw [← hgy, ← frontier_image_toHomeomorphSphere (hS_stab.image_eq hg)]
    exact ⟨x, hx_fr, rfl⟩
  let C : Set U := {u : U | f u = t}
  have hC_sub : C ⊆ frontier S' := fun u hu ↦ horbit_mem v u hv_fr hu
  have hC_conn : IsPreconnected C := by
    let ψ : sphere (0 : Hᗮ) 1 → U := fun w ↦
      ⟨t • eH + r • ((w : Hᗮ) : E), hslice_map t ht_lt.le w⟩
    have hψ_cont : Continuous ψ := Continuous.subtype_mk (continuous_const.add
      (continuous_const.smul (continuous_subtype_val.comp continuous_subtype_val))) _
    have hψ_range : ψ '' Set.univ = C := by
      ext u
      simp only [Set.mem_image, Set.mem_univ, true_and, C, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, rfl⟩
        exact inner_add_smul_orth heH_mem heH_norm
      · intro hfu
        obtain ⟨w, hw⟩ := exists_orth_unit_of_inner_lt_one heH_mem heH_norm hH_span
          (mem_sphere_zero_iff_norm.mp u.2) hfu ht_lt
        exact ⟨w, Subtype.ext hw⟩
    rw [← hψ_range]
    exact isPreconnected_univ.image ψ hψ_cont.continuousOn
  let I : Set ℝ := f '' (toHomeomorphSphere φ '' C)
  have hI_conn : IsPreconnected I :=
    (hC_conn.image _ (toHomeomorphSphere φ).continuous.continuousOn).image f hf_cont.continuousOn
  have hφC_sub : toHomeomorphSphere φ '' C ⊆ frontier S' := by
    rw [← frontier_image_toHomeomorphSphere hS_φ]
    exact Set.image_mono hC_sub
  have hφsymm_nH : φ.symm eH ∉ H := by
    intro hmem
    have he_map : eH ∈ H.map φ.toLinearMap := ⟨φ.symm eH, hmem, φ.apply_symm_apply eH⟩
    have hle : H ≤ H.map φ.toLinearMap := calc
      H = ℝ ∙ eH := hH_span
      _ ≤ H.map φ.toLinearMap := (Submodule.span_singleton_le_iff_mem eH _).mpr he_map
    exact hφ (Submodule.eq_of_le_of_finrank_eq hle
      (LinearEquiv.finrank_map_eq φ.toLinearEquiv H).symm).symm
  let u₀ : E := Hᗮ.starProjection (φ.symm eH)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦
    hφsymm_nH (H.orthogonal_orthogonal ▸ Hᗮ.starProjection_apply_eq_zero_iff.mp h0)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let w₀ : sphere (0 : Hᗮ) 1 := ⟨⟨‖u₀‖⁻¹ • u₀, Hᗮ.smul_mem _ (Hᗮ.starProjection_apply_mem _)⟩, by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖u₀‖⁻¹ • u₀‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hu₀_pos.le, inv_mul_cancel₀ hu₀_pos.ne']⟩
  let x₁ : U := ⟨t • eH + r • ((w₀ : Hᗮ) : E), hslice_map t ht_lt.le w₀⟩
  let x₂ : U := ⟨t • eH + r • (((-w₀ : sphere (0 : Hᗮ) 1) : Hᗮ) : E),
    hslice_map t ht_lt.le (-w₀)⟩
  have hx₁C : x₁ ∈ C := inner_add_smul_orth heH_mem heH_norm
  have hx₂C : x₂ ∈ C := inner_add_smul_orth heH_mem heH_norm
  let a : ℝ := f (toHomeomorphSphere φ x₂)
  let b : ℝ := f (toHomeomorphSphere φ x₁)
  have haI : a ∈ I := ⟨toHomeomorphSphere φ x₂, ⟨x₂, hx₂C, rfl⟩, rfl⟩
  have hbI : b ∈ I := ⟨toHomeomorphSphere φ x₁, ⟨x₁, hx₁C, rfl⟩, rfl⟩
  have hab : a < b := by
    have hdiff : b - a = 2 * r * ‖u₀‖ := by
      have hsub : (x₁ : E) - (x₂ : E) = (2 * r) • ((w₀ : Hᗮ) : E) := by
        change (t • eH + r • ((w₀ : Hᗮ) : E)) - (t • eH + r • (-((w₀ : Hᗮ) : E))) = _
        rw [smul_neg]
        module
      have hinner_w0 : ⟪((w₀ : Hᗮ) : E), φ.symm eH⟫ = ‖u₀‖ := by
        have hdecomp := (H.starProjection_add_starProjection_orthogonal (φ.symm eH)).symm
        have h0 : ⟪((w₀ : Hᗮ) : E), H.starProjection (φ.symm eH)⟫ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (H.starProjection_apply_mem _) w₀.1.2
        rw [hdecomp, inner_add_right, h0, zero_add]
        change ⟪‖u₀‖⁻¹ • u₀, u₀⟫ = ‖u₀‖
        rw [inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial, sq]
        field_simp [hu₀_pos.ne']
      calc b - a = ⟪φ (x₁ : E), eH⟫ - ⟪φ (x₂ : E), eH⟫ := by
            simp only [b, a, f, toHomeomorphSphere_apply]
        _ = ⟪φ ((x₁ : E) - (x₂ : E)), eH⟫ := by rw [map_sub, inner_sub_left]
        _ = ⟪(x₁ : E) - (x₂ : E), φ.symm eH⟫ := by
            rw [← φ.inner_map_map ((x₁ : E) - (x₂ : E)) (φ.symm eH), φ.apply_symm_apply]
        _ = ⟪(2 * r) • ((w₀ : Hᗮ) : E), φ.symm eH⟫ := by rw [hsub]
        _ = 2 * r * ‖u₀‖ := by rw [inner_smul_left, conj_trivial, hinner_w0]
    have hpos : 0 < 2 * r * ‖u₀‖ := by positivity
    linarith
  have hIoo_sub : Set.Ioo a b ⊆ I :=
    Set.Ioo_subset_Icc_self.trans (hI_conn.ordConnected.out haI hbI)
  have ha_ge : -1 ≤ a := (abs_le.mp (abs_inner_le_one_of_norm_eq_one heH_norm
    (mem_sphere_zero_iff_norm.mp (toHomeomorphSphere φ x₂).2))).1
  have hb_le : b ≤ 1 := (abs_le.mp (abs_inner_le_one_of_norm_eq_one heH_norm
    (mem_sphere_zero_iff_norm.mp (toHomeomorphSphere φ x₁).2))).2
  let c : ℝ := (a + b) / 2
  have hc_Ioo : c ∈ Set.Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc_Ioo.1, hc_Ioo.2, ha_ge, hb_le]
  let U₀ : Set U := f ⁻¹' Set.Ioo a b
  have hU₀_sub : U₀ ⊆ frontier S' := fun u hu ↦ by
    obtain ⟨x, hx_φC, hfx⟩ := hIoo_sub hu
    exact horbit_mem x u (hφC_sub hx_φC) hfx.symm
  let u_c : U := ⟨c • eH + Real.sqrt (1 - c ^ 2) • ((w₀ : Hᗮ) : E), hslice_map c hc_sq w₀⟩
  have huc_mem : u_c ∈ U₀ := by
    have hval : f u_c = c := inner_add_smul_orth heH_mem heH_norm
    simpa [U₀, hval] using hc_Ioo
  have huc_int : u_c ∈ interior (frontier S') :=
    mem_interior.mpr ⟨U₀, hU₀_sub, isOpen_Ioo.preimage hf_cont, huc_mem⟩
  rw [interior_frontier_eq_empty_of_isClosed hS'_cl] at huc_int
  exact huc_int

end LemmaMS

/-! ### Irrational angle between lines and 2D reflection-product density -/

section IrrationalAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two subspaces `H₁` and `H₂` (typically lines) form an angle that is an irrational multiple of
`π` if there exist unit vectors `u₁ ∈ H₁` and `u₂ ∈ H₂` with `arccos ⟪u₁, u₂⟫ / π` irrational. -/
def IrrationalAngleLines (H₁ H₂ : Submodule ℝ E) : Prop :=
  ∃ u₁ ∈ H₁, ∃ u₂ ∈ H₂, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
    Irrational (Real.arccos ⟪u₁, u₂⟫ / Real.pi)

/-- Definitional unfolding of `IrrationalAngleLines`. -/
theorem irrationalAngleLines_def (H₁ H₂ : Submodule ℝ E) :
    IrrationalAngleLines H₁ H₂ ↔
      ∃ u₁ ∈ H₁, ∃ u₂ ∈ H₂, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
        Irrational (Real.arccos ⟪u₁, u₂⟫ / Real.pi) := by
  rfl

/-- `IrrationalAngleLines` is symmetric in its two arguments. -/
theorem irrationalAngleLines_symm {H₁ H₂ : Submodule ℝ E} (h : IrrationalAngleLines H₁ H₂) :
    IrrationalAngleLines H₂ H₁ := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hn₁, hn₂, hirr⟩ := h
  exact ⟨u₂, hu₂, u₁, hu₁, hn₂, hn₁, by rwa [real_inner_comm]⟩

private theorem irrational_arccos_neg_div_pi_iff {x : ℝ} :
    Irrational (Real.arccos (-x) / Real.pi) ↔ Irrational (Real.arccos x / Real.pi) := by
  have heq : Real.arccos (-x) / Real.pi = 1 - Real.arccos x / Real.pi := by
    rw [Real.arccos_neg, sub_div, div_self Real.pi_ne_zero]
  rw [heq]
  exact ⟨fun h ↦ by simpa using h.ratCast_sub (1 : ℚ), fun h ↦ by simpa using h.ratCast_sub (1 : ℚ)⟩

/-- For 1-dimensional subspaces `H₁, H₂` spanned by unit vectors `u₁ ∈ H₁` and `u₂ ∈ H₂`,
`IrrationalAngleLines H₁ H₂` holds if and only if `arccos ⟪u₁, u₂⟫ / π` is irrational. -/
theorem irrationalAngleLines_iff_of_unit {H₁ H₂ : Submodule ℝ E}
    (hH₁ : Module.finrank ℝ H₁ = 1) (hH₂ : Module.finrank ℝ H₂ = 1)
    {u₁ u₂ : E} (hu₁ : u₁ ∈ H₁) (hu₂ : u₂ ∈ H₂) (hn₁ : ‖u₁‖ = 1) (hn₂ : ‖u₂‖ = 1) :
    IrrationalAngleLines H₁ H₂ ↔ Irrational (Real.arccos ⟪u₁, u₂⟫ / Real.pi) := by
  constructor
  · rintro ⟨v₁, hv₁, v₂, hv₂, hvn₁, hvn₂, hirr⟩
    have hspan₁ : H₁ = ℝ ∙ u₁ :=
      eq_span_singleton_of_mem_of_finrank_eq_one hH₁ hu₁ (fun h ↦ by simp [h] at hn₁)
    have hspan₂ : H₂ = ℝ ∙ u₂ :=
      eq_span_singleton_of_mem_of_finrank_eq_one hH₂ hu₂ (fun h ↦ by simp [h] at hn₂)
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp (hspan₁ ▸ hv₁)
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp (hspan₂ ▸ hv₂)
    have hc₁ : |c₁| = 1 := by simpa [norm_smul, Real.norm_eq_abs, hn₁] using hvn₁
    have hc₂ : |c₂| = 1 := by simpa [norm_smul, Real.norm_eq_abs, hn₂] using hvn₂
    have hinner : ⟪c₁ • u₁, c₂ • u₂⟫ = (c₁ * c₂) * ⟪u₁, u₂⟫ := by
      rw [inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hinner] at hirr
    rcases abs_eq zero_le_one |>.mp (by rw [abs_mul, hc₁, hc₂, mul_one] : |c₁ * c₂| = 1)
      with h1 | h1
    · rwa [h1, one_mul] at hirr
    · rw [h1, neg_one_mul] at hirr
      exact irrational_arccos_neg_div_pi_iff.mp hirr
  · intro hirr
    exact ⟨u₁, hu₁, u₂, hu₂, hn₁, hn₂, hirr⟩

private theorem not_irrationalAngleLines_self {H : Submodule ℝ E}
    (hH : Module.finrank ℝ H = 1) : ¬ IrrationalAngleLines H H := by
  intro hirr
  obtain ⟨u, huH, hun, _⟩ := exists_unit_span_eq_of_finrank_eq_one hH
  have h1 := (irrationalAngleLines_iff_of_unit hH hH huH huH hun hun).mp hirr
  rw [real_inner_self_eq_norm_sq, hun, one_pow, Real.arccos_one, zero_div] at h1
  exact h1 ⟨0, by simp⟩

private theorem reflection_span_unit_apply {H : Submodule ℝ E} [H.HasOrthogonalProjection]
    {u : E} (hu : ‖u‖ = 1) (hspan : H = ℝ ∙ u) (x : E) :
    H.reflection x = (2 * ⟪x, u⟫) • u - x := by
  have hproj : H.starProjection x = ⟪x, u⟫ • u := by
    have hmem : ⟪x, u⟫ • u ∈ H :=
      hspan ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    have horth : x - ⟪x, u⟫ • u ∈ Hᗮ := by
      rw [hspan, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        inner_smul_right, real_inner_self_eq_norm_sq, hu, real_inner_comm x u]
      ring
    exact H.eq_starProjection_of_mem_orthogonal' hmem horth
      (add_sub_cancel (⟪x, u⟫ • u) x).symm
  rw [Submodule.reflection_apply, hproj, two_nsmul]
  module

private theorem exists_angle_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]
  · refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith,
      Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hb), neg_neg]

private theorem kronecker_approx_of_irrational {γ : ℝ} (hγ : Irrational γ) (θ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ k : ℤ, |γ * (m : ℝ) - (k : ℝ) - θ| ≤ δ := by
  have hlin : ∀ x : ℤ × (Unit → ℤ),
      (x.1 : ℝ) + ∑ i : Unit, (x.2 i : ℝ) * (fun _ : Unit ↦ γ) i = 0 → x = 0 := by
    rintro ⟨a, b⟩ h
    simp only [Fintype.sum_unique] at h
    by_cases hb : b () = 0
    · have ha : a = 0 := by
        rw [hb, Int.cast_zero, zero_mul, add_zero] at h
        exact_mod_cast h
      exact Prod.ext ha (funext fun () ↦ hb)
    · exfalso
      apply hγ
      refine ⟨-(a : ℚ) / (b () : ℚ), ?_⟩
      push_cast
      have hbR : (b () : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      field_simp [hbR]
      linarith
  obtain ⟨m, x, hx⟩ :=
    (TauCeti.kronecker_approximation_nat (ι := Unit) hlin (fun _ ↦ θ) hδ).nonempty
  exact ⟨m, x (), hx ()⟩

/-- If `H₁` and `H₂` are 1-dimensional subspaces forming an irrational multiple of `π`, and
`S ⊆ sphere 0 1` is closed and invariant under `H₂.reflection * H₁.reflection`, then for every
`v ∈ S`, the entire circle `sphere 0 1 ∩ ((H₁ ⊔ H₂) + {v})` is contained in `S`. -/
theorem sphere_inter_sup_add_subset_of_irrationalAngleLines [FiniteDimensional ℝ E]
    {H₁ H₂ : Submodule ℝ E} (hH₁ : Module.finrank ℝ H₁ = 1) (hH₂ : Module.finrank ℝ H₂ = 1)
    (hirr : IrrationalAngleLines H₁ H₂) {S : Set E} (hS_sub : S ⊆ sphere (0 : E) 1)
    (hS_cl : IsClosed S) (hS_rot : (H₂.reflection * H₁.reflection) '' S = S) :
    ∀ v ∈ S, sphere (0 : E) 1 ∩ (((H₁ ⊔ H₂ : Submodule ℝ E) : Set E) + {v}) ⊆ S := by
  obtain ⟨u₁, hu₁H, u₂, hu₂H, hu₁n, hu₂n, hα_irr⟩ := hirr
  let α : ℝ := Real.arccos ⟪u₁, u₂⟫
  have hinner_le : |⟪u₁, u₂⟫| ≤ 1 := abs_inner_le_one_of_norm_eq_one hu₂n hu₁n
  have hcos_α : Real.cos α = ⟪u₁, u₂⟫ :=
    Real.cos_arccos (abs_le.mp hinner_le).1 (abs_le.mp hinner_le).2
  have hα_pos : 0 < α := lt_of_le_of_ne (Real.arccos_nonneg _) fun h0 ↦
    hα_irr ⟨0, by change ((0 : ℚ) : ℝ) = α / Real.pi; rw [← h0, Rat.cast_zero, zero_div]⟩
  have hα_lt : α < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun hpi ↦
    hα_irr ⟨1, by
      change ((1 : ℚ) : ℝ) = α / Real.pi
      rw [hpi, Rat.cast_one, div_self Real.pi_ne_zero]⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  obtain ⟨e₁, e₂, he₁_norm, he₂_norm, he₁e₂, hu₁_eq, hu₂_eq, he₁_mem, he₂_mem⟩ :
      ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ u₁ = e₁ ∧
        u₂ = Real.cos α • e₁ + Real.sin α • e₂ ∧ e₁ ∈ H₁ ⊔ H₂ ∧ e₂ ∈ H₁ ⊔ H₂ := by
    refine ⟨u₁, (Real.sin α)⁻¹ • (u₂ - Real.cos α • u₁), hu₁n, ?_, ?_, rfl, ?_,
      Submodule.mem_sup_left hu₁H, ?_⟩
    · have hsub_sq : ‖u₂ - Real.cos α • u₁‖ ^ 2 = Real.sin α ^ 2 := by
        rw [norm_sub_sq_real, hu₂n, norm_smul, Real.norm_eq_abs, hu₁n, mul_one, sq_abs,
          inner_smul_right, real_inner_comm u₁ u₂, ← hcos_α]
        nlinarith [Real.sin_sq_add_cos_sq α]
      have hsub_norm : ‖u₂ - Real.cos α • u₁‖ = Real.sin α := by
        nlinarith [norm_nonneg (u₂ - Real.cos α • u₁)]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hsin_pos.le, hsub_norm,
        inv_mul_cancel₀ hsin_pos.ne']
    · simp only [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu₁n, hcos_α]
      ring
    · simp only [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, add_sub_cancel]
    · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_right hu₂H)
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left hu₁H)))
  have hH₁_span : H₁ = ℝ ∙ e₁ :=
    eq_span_singleton_of_mem_of_finrank_eq_one hH₁ (hu₁_eq ▸ hu₁H) (fun h ↦ by simp [h] at he₁_norm)
  have hH₂_span : H₂ = ℝ ∙ u₂ :=
    eq_span_singleton_of_mem_of_finrank_eq_one hH₂ hu₂H (fun h ↦ by simp [h] at hu₂n)
  have hsup_eq : H₁ ⊔ H₂ = Submodule.span ℝ ({e₁, e₂} : Set E) := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · rw [hH₁_span, Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span (by simp)
      · rw [hH₂_span, Submodule.span_singleton_le_iff_mem, hu₂_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact he₁_mem
      · exact he₂_mem
  let R : E ≃ₗᵢ[ℝ] E := H₂.reflection * H₁.reflection
  have hR_e₁ : R e₁ = Real.cos (2 * α) • e₁ + Real.sin (2 * α) • e₂ := by
    change H₂.reflection (H₁.reflection e₁) = _
    rw [H₁.reflection_mem_subspace_eq_self (hu₁_eq ▸ hu₁H),
      reflection_span_unit_apply hu₂n hH₂_span e₁, hu₂_eq]
    have hinner : ⟪e₁, Real.cos α • e₁ + Real.sin α • e₂⟫ = Real.cos α := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        he₁_norm, he₁e₂]
      ring
    rw [hinner, Real.cos_two_mul, Real.sin_two_mul]
    module
  have hR_e₂ : R e₂ = (-Real.sin (2 * α)) • e₁ + Real.cos (2 * α) • e₂ := by
    change H₂.reflection (H₁.reflection e₂) = _
    have he₂_orth : e₂ ∈ H₁ᗮ := by
      rw [hH₁_span, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact he₁e₂
    rw [H₁.reflection_mem_subspace_orthogonalComplement_eq_neg he₂_orth, map_neg,
      reflection_span_unit_apply hu₂n hH₂_span e₂, hu₂_eq]
    have hinner : ⟪e₂, Real.cos α • e₁ + Real.sin α • e₂⟫ = Real.sin α := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm e₁ e₂, he₁e₂,
        real_inner_self_eq_norm_sq, he₂_norm]
      ring
    have hcos2 : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
      rw [Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq α]
    rw [hinner, hcos2, Real.sin_two_mul]
    module
  have hR_orth : ∀ w ∈ (H₁ ⊔ H₂)ᗮ, R w = w := fun w hw ↦ by
    change H₂.reflection (H₁.reflection w) = w
    have hw1 : w ∈ H₁ᗮ := fun x hx ↦ hw x (Submodule.mem_sup_left hx)
    have hw2 : w ∈ H₂ᗮ := fun x hx ↦ hw x (Submodule.mem_sup_right hx)
    rw [H₁.reflection_mem_subspace_orthogonalComplement_eq_neg hw1, map_neg,
      H₂.reflection_mem_subspace_orthogonalComplement_eq_neg hw2, neg_neg]
  have hR_pow : ∀ (m : ℕ) (ρ θ : ℝ) (w : E), w ∈ (H₁ ⊔ H₂)ᗮ →
      (R ^ m) (ρ • (Real.cos θ • e₁ + Real.sin θ • e₂) + w) =
        ρ • (Real.cos (θ + 2 * (m : ℝ) * α) • e₁ + Real.sin (θ + 2 * (m : ℝ) * α) • e₂) + w := by
    intro m ρ θ w hw
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      change R ((R ^ m) _) = _
      rw [ih, map_add, map_smul, map_add, map_smul, map_smul, hR_e₁, hR_e₂, hR_orth w hw]
      have hcos : Real.cos (θ + 2 * ((m + 1 : ℕ) : ℝ) * α) =
          Real.cos (θ + 2 * (m : ℝ) * α) * Real.cos (2 * α) -
            Real.sin (θ + 2 * (m : ℝ) * α) * Real.sin (2 * α) := by
        rw [← Real.cos_add]; congr 1; push_cast; ring
      have hsin : Real.sin (θ + 2 * ((m + 1 : ℕ) : ℝ) * α) =
          Real.sin (θ + 2 * (m : ℝ) * α) * Real.cos (2 * α) +
            Real.cos (θ + 2 * (m : ℝ) * α) * Real.sin (2 * α) := by
        rw [← Real.sin_add]; congr 1; push_cast; ring
      rw [hcos, hsin]
      module
  have hR_pow_mem : ∀ (m : ℕ) {v : E}, v ∈ S → (R ^ m) v ∈ S := fun m v hv ↦ by
    induction m with
    | zero => simpa using hv
    | succ m ih =>
      rw [pow_succ']
      change R ((R ^ m) v) ∈ S
      rw [← hS_rot]
      exact ⟨(R ^ m) v, ih, rfl⟩
  intro v hvS y hy
  rcases hy with ⟨hy_sp, z, hz_sup, v', hv', hy_eq⟩
  rw [Set.mem_singleton_iff] at hv'
  rw [hv'] at hy_eq
  change z + v = y at hy_eq
  let a := ⟪v, e₁⟫
  let b := ⟪v, e₂⟫
  let w := v - a • e₁ - b • e₂
  have hw_orth : w ∈ (H₁ ⊔ H₂)ᗮ := by
    rw [hsup_eq, Submodule.mem_orthogonal]
    intro x hx
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hx
    have h1 : ⟪e₁, w⟫ = 0 := by
      simp only [w, a, b, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm,
        he₁e₂, real_inner_comm e₁ v]
      ring
    have h2 : ⟪e₂, w⟫ = 0 := by
      simp only [w, a, b, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₂_norm]
      rw [real_inner_comm e₁ e₂, he₁e₂, real_inner_comm v e₂]
      ring
    rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]
    ring
  have hv_decomp : v = a • e₁ + b • e₂ + w := by simp only [w]; abel
  obtain ⟨dz₁, dz₂, hdz⟩ := Submodule.mem_span_pair.mp (hsup_eq ▸ hz_sup)
  let a' := a + dz₁
  let b' := b + dz₂
  have hy_decomp : y = a' • e₁ + b' • e₂ + w := by
    rw [← hy_eq, ← hdz, hv_decomp]
    simp only [a', b']
    module
  have hnorm_decomp : ∀ (p q : ℝ), ‖p • e₁ + q • e₂ + w‖ ^ 2 = p ^ 2 + q ^ 2 + ‖w‖ ^ 2 := by
    intro p q
    have h1 : ⟪p • e₁ + q • e₂, w⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.add_mem _ (Submodule.smul_mem _ _ he₁_mem) (Submodule.smul_mem _ _ he₂_mem))
        hw_orth
    have h2 : ⟪p • e₁, q • e₂⟫ = 0 := by
      rw [inner_smul_left, inner_smul_right, he₁e₂, mul_zero, mul_zero]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h2, ← sq, ← sq, ← sq,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₁_norm, he₂_norm,
      mul_one, mul_one, sq_abs, sq_abs]
  have hab_eq : a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2 := by
    have hv1 : ‖v‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp (hS_sub hvS)]
    have hy1 : ‖y‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp hy_sp]
    rw [hv_decomp, hnorm_decomp] at hv1
    rw [hy_decomp, hnorm_decomp] at hy1
    linarith
  let ρ := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hρ : ρ = 0
  · have hsq0 : a ^ 2 + b ^ 2 = 0 := by
      have h1 : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      rw [hρ] at h1
      linarith
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    have ha'0 : a' = 0 := by nlinarith
    have hb'0 : b' = 0 := by nlinarith
    have hy_eq_v : y = v := by rw [hy_decomp, hv_decomp, ha0, hb0, ha'0, hb'0]
    rwa [hy_eq_v]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ)
    have hρ_sq : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨θ, hcosθ, hsinθ⟩ := exists_angle_of_sq_add_sq_eq_one
      (by field_simp [hρ_pos.ne']; linarith : (a / ρ) ^ 2 + (b / ρ) ^ 2 = 1)
    obtain ⟨θ', hcosθ', hsinθ'⟩ := exists_angle_of_sq_add_sq_eq_one
      (by field_simp [hρ_pos.ne']; linarith : (a' / ρ) ^ 2 + (b' / ρ) ^ 2 = 1)
    have hv_pol : v = ρ • (Real.cos θ • e₁ + Real.sin θ • e₂) + w := by
      rw [hv_decomp, hcosθ, hsinθ, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ hρ_pos.ne', mul_div_cancel₀ _ hρ_pos.ne']
    have hy_pol : y = ρ • (Real.cos θ' • e₁ + Real.sin θ' • e₂) + w := by
      rw [hy_decomp, hcosθ', hsinθ', smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ hρ_pos.ne', mul_div_cancel₀ _ hρ_pos.ne']
    rw [← hS_cl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / (8 * Real.pi * ρ)
    have hδ : 0 < δ := by positivity
    obtain ⟨m, k, hmk⟩ := kronecker_approx_of_irrational hα_irr ((θ' - θ) / (2 * Real.pi)) hδ
    refine ⟨(R ^ m) v, hR_pow_mem m hvS, ?_⟩
    rw [dist_comm, dist_eq_norm, hv_pol, hR_pow m ρ θ w hw_orth, hy_pol]
    let φ : ℝ := θ + 2 * (m : ℝ) * α - (k : ℝ) * (2 * Real.pi)
    have hcos_eq : Real.cos (θ + 2 * (m : ℝ) * α) = Real.cos φ :=
      (Real.cos_sub_int_mul_two_pi (θ + 2 * (m : ℝ) * α) k).symm
    have hsin_eq : Real.sin (θ + 2 * (m : ℝ) * α) = Real.sin φ :=
      (Real.sin_sub_int_mul_two_pi (θ + 2 * (m : ℝ) * α) k).symm
    have hφ_diff : |φ - θ'| ≤ 2 * Real.pi * δ := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hident : φ - θ' =
          (2 * Real.pi) * (α / Real.pi * (m : ℝ) - (k : ℝ) - (θ' - θ) / (2 * Real.pi)) := by
        dsimp [φ]
        field_simp [Real.pi_ne_zero]
        ring
      rw [hident, abs_mul, abs_of_pos h2pi]
      exact mul_le_mul_of_nonneg_left hmk h2pi.le
    have hdiff_eq :
        ρ • (Real.cos (θ + 2 * (m : ℝ) * α) • e₁ + Real.sin (θ + 2 * (m : ℝ) * α) • e₂) + w -
          (ρ • (Real.cos θ' • e₁ + Real.sin θ' • e₂) + w) =
          ρ • ((Real.cos φ - Real.cos θ') • e₁ + (Real.sin φ - Real.sin θ') • e₂) := by
      rw [hcos_eq, hsin_eq]
      module
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    have htri : ‖(Real.cos φ - Real.cos θ') • e₁ + (Real.sin φ - Real.sin θ') • e₂‖ ≤
        |Real.cos φ - Real.cos θ'| + |Real.sin φ - Real.sin θ'| := by
      calc ‖(Real.cos φ - Real.cos θ') • e₁ + (Real.sin φ - Real.sin θ') • e₂‖
          ≤ ‖(Real.cos φ - Real.cos θ') • e₁‖ + ‖(Real.sin φ - Real.sin θ') • e₂‖ :=
            norm_add_le _ _
        _ = |Real.cos φ - Real.cos θ'| + |Real.sin φ - Real.sin θ'| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₁_norm, he₂_norm,
              mul_one, mul_one]
    have hbound : ρ * ‖(Real.cos φ - Real.cos θ') • e₁ + (Real.sin φ - Real.sin θ') • e₂‖ ≤
        4 * Real.pi * ρ * δ := by
      have h1 : ‖(Real.cos φ - Real.cos θ') • e₁ + (Real.sin φ - Real.sin θ') • e₂‖ ≤
          4 * Real.pi * δ := by
        linarith [Real.abs_cos_sub_cos_le φ θ', Real.abs_sin_sub_sin_le φ θ']
      calc ρ * ‖(Real.cos φ - Real.cos θ') • e₁ + (Real.sin φ - Real.sin θ') • e₂‖
          ≤ ρ * (4 * Real.pi * δ) := mul_le_mul_of_nonneg_left h1 hρ_pos.le
        _ = 4 * Real.pi * ρ * δ := by ring
    have hlt : 4 * Real.pi * ρ * δ < ε := by
      dsimp [δ]
      have hden : 8 * Real.pi * ρ ≠ 0 := by positivity
      have hval : 4 * Real.pi * ρ * (ε / (8 * Real.pi * ρ)) = ε / 2 := by
        field_simp [hden]
        ring
      linarith
    exact lt_of_le_of_lt hbound hlt

end IrrationalAngle

/-! ### Pairwise reflection-product theorem, line theorem, and hyperplane theorem -/

section LinesAndHyperplanes

private theorem biSup_insert_submodule {α : Type*} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [DecidableEq α] (H : α → Submodule ℝ E) (a : α) (s : Finset α) :
    (⨆ j ∈ insert a s, H j : Submodule ℝ E) = H a ⊔ (⨆ j ∈ s, H j : Submodule ℝ E) := by
  simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]

private theorem finrank_biSup_le_card {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (H : Fin n → Submodule ℝ E)
    (hdim : ∀ j, Module.finrank ℝ (H j) = 1) (I : Finset (Fin n)) :
    Module.finrank ℝ (⨆ j ∈ I, H j : Submodule ℝ E) ≤ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [biSup_insert_submodule, Finset.card_insert_of_notMem has]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (H a) (⨆ j ∈ s, H j : Submodule ℝ E)
    have ha := hdim a
    omega

private theorem finrank_biSup_eq_card {n : ℕ}
    (H : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : ∀ j, Module.finrank ℝ (H j) = 1) (hspan : ⨆ j : Fin n, H j = ⊤)
    (I : Finset (Fin n)) :
    Module.finrank ℝ (⨆ j ∈ I, H j : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = I.card := by
  have hle1 := finrank_biSup_le_card H hdim I
  have hle2 := finrank_biSup_le_card H hdim Iᶜ
  have htop : (⨆ j ∈ I, H j : Submodule ℝ _) ⊔ (⨆ j ∈ Iᶜ, H j : Submodule ℝ _) = ⊤ := by
    rw [← hspan]
    refine le_antisymm (sup_le (iSup₂_le fun j _ ↦ le_iSup H j) (iSup₂_le fun j _ ↦ le_iSup H j))
      (iSup_le fun j ↦ ?_)
    by_cases hj : j ∈ I
    · exact le_trans (le_biSup H hj) le_sup_left
    · exact le_trans (le_biSup H (Finset.mem_compl.mpr hj)) le_sup_right
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (⨆ j ∈ I, H j : Submodule ℝ _) (⨆ j ∈ Iᶜ, H j : Submodule ℝ _)
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hsum
  have hcard : I.card + Iᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

private noncomputable def restrictReflectionProduct {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P H₁ H₂ : Submodule ℝ E}
    (h1 : H₁ ≤ P) (h2 : H₂ ≤ P) : P ≃ₗᵢ[ℝ] P :=
  let φ : E ≃ₗᵢ[ℝ] E := H₁.reflection * H₂.reflection
  have hmap : ∀ {A : Submodule ℝ E}, A ≤ P → ∀ x ∈ P, A.reflection x ∈ P := fun {A} hA x hx ↦ by
    rw [Submodule.reflection_apply, two_nsmul]
    exact P.sub_mem (P.add_mem (hA (A.starProjection_apply_mem x))
      (hA (A.starProjection_apply_mem x))) hx
  { toFun := fun x ↦ ⟨φ (x : E), hmap h1 _ (hmap h2 _ x.2)⟩
    invFun := fun x ↦ ⟨φ.symm (x : E), hmap h2 _ (hmap h1 _ x.2)⟩
    map_add' := fun x y ↦ Subtype.ext (map_add φ _ _)
    map_smul' := fun r x ↦ Subtype.ext (map_smul φ r _)
    left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply _)
    right_inv := fun x ↦ Subtype.ext (φ.apply_symm_apply _)
    norm_map' := fun x ↦ φ.norm_map (x : E) }

/-- Unified pairwise reflection-product theorem on the unit sphere in `ℝⁿ`: if `n ≥ 2` lines
`H j` span `ℝⁿ`, cannot be partitioned into two mutually orthogonal nonempty subfamilies, and
contain a pair forming an irrational multiple of `π`, then any nonempty closed subset `S` of the
unit sphere invariant under all pairwise products `R_{H a} ∘ R_{H b}` equals the entire unit
sphere. -/
theorem eq_sphere_of_pairwise_reflection_invariant {n : ℕ} (hn : 2 ≤ n)
    (H : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : ∀ j, Module.finrank ℝ (H j) = 1)
    (hirr : ∃ a b : Fin n, IrrationalAngleLines (H a) (H b))
    (hspan : ⨆ j : Fin n, H j = ⊤)
    (hpart : ¬ HasOrthogonalPartition H)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ sphere 0 1)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_inv : ∀ a b : Fin n, ((H a).reflection * (H b).reflection) '' S = S) :
    S = sphere 0 1 := by
  classical
  obtain ⟨a₀, b₀, hab_irr⟩ := hirr
  have hab_ne : a₀ ≠ b₀ := by
    rintro rfl
    exact not_irrationalAngleLines_self (hdim a₀) hab_irr
  have hind : ∀ k : ℕ, k ≤ n - 2 →
      ∃ I : Finset (Fin n), a₀ ∈ I ∧ b₀ ∈ I ∧ I.card = k + 2 ∧
        ∀ v ∈ S, sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
          (((⨆ j ∈ I, H j : Submodule ℝ _) : Set _) + {v}) ⊆ S := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{a₀, b₀}, by simp, by simp, Finset.card_pair hab_ne, ?_⟩
      have hsup : (⨆ j ∈ ({a₀, b₀} : Finset (Fin n)), H j : Submodule ℝ _) = H a₀ ⊔ H b₀ := by
        rw [biSup_insert_submodule]
        simp
      rw [hsup]
      exact sphere_inter_sup_add_subset_of_irrationalAngleLines (hdim a₀) (hdim b₀) hab_irr
        hS_sub hS_cl (hS_inv b₀ a₀)
    | succ k ih =>
      intro hk
      obtain ⟨I, ha₀I, hb₀I, hIcard, hI_slice⟩ := ih (by omega)
      have hI_ne : I.Nonempty := ⟨a₀, ha₀I⟩
      have hIc_ne : Iᶜ.Nonempty := by
        rw [← Finset.card_pos]
        have hcard : I.card + Iᶜ.card = n := by
          rw [Finset.card_add_card_compl, Fintype.card_fin]
        omega
      have hnot_orth : ¬ (∀ j ∈ I, ∀ l ∈ Iᶜ, ∀ u ∈ H j, ∀ v ∈ H l, ⟪u, v⟫ = 0) :=
        fun h ↦ hpart (hasOrthogonalPartition_def H |>.mpr ⟨I, hI_ne, hIc_ne, h⟩)
      push Not at hnot_orth
      obtain ⟨i₁, hi₁I, j₀, hj₀Ic, u₁, hu₁, v₁, hv₁, huv_ne⟩ := hnot_orth
      have hj₀nI : j₀ ∉ I := Finset.mem_compl.mp hj₀Ic
      let I' : Finset (Fin n) := insert j₀ I
      have hI'card : I'.card = k + 1 + 2 := by
        rw [Finset.card_insert_of_notMem hj₀nI, hIcard]
      refine ⟨I', Finset.mem_insert_of_mem ha₀I, Finset.mem_insert_of_mem hb₀I, hI'card, ?_⟩
      let P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨆ j ∈ I, H j
      let P' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨆ j ∈ I', H j
      have hP'_eq : P' = H j₀ ⊔ P := biSup_insert_submodule H j₀ I
      have hP_le : P ≤ P' := hP'_eq ▸ le_sup_right
      have hHj₀_le : H j₀ ≤ P' := hP'_eq ▸ le_sup_left
      have hHa₀_le : H a₀ ≤ P' := le_trans (le_biSup H ha₀I) hP_le
      have hP_dim : Module.finrank ℝ P = k + 2 :=
        (finrank_biSup_eq_card H hdim hspan I).trans hIcard
      have hP'_dim : Module.finrank ℝ P' = k + 3 := by
        simpa [Nat.add_assoc] using (finrank_biSup_eq_card H hdim hspan I').trans hI'card
      let Pin : Submodule ℝ P' := P.comap P'.subtype
      have hPin_dim : Module.finrank ℝ Pin = k + 2 := by
        let e : Pin ≃ₗ[ℝ] P :=
          { toFun := fun x ↦ ⟨(x.1 : EuclideanSpace ℝ (Fin n)), x.2⟩
            invFun := fun y ↦ ⟨⟨(y : EuclideanSpace ℝ (Fin n)), hP_le y.2⟩, y.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [e.finrank_eq, hP_dim]
      let L : Submodule ℝ P' := Pinᗮ
      have hL_dim : Module.finrank ℝ L = 1 := by
        have hsum := Pin.finrank_add_finrank_orthogonal
        change Module.finrank ℝ Pin + Module.finrank ℝ L = Module.finrank ℝ P' at hsum
        omega
      let φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
        (H a₀).reflection * (H j₀).reflection
      let φ' : P' ≃ₗᵢ[ℝ] P' := restrictReflectionProduct hHa₀_le hHj₀_le
      have hφ'_coe : ∀ x : P', (φ' x : EuclideanSpace ℝ (Fin n)) = φ (x : _) := fun _ ↦ rfl
      have hφ_orth : ∀ w ∈ P'ᗮ, φ w = w := fun w hw ↦ by
        have hw1 : w ∈ (H a₀)ᗮ := fun x hx ↦ hw x (hHa₀_le hx)
        have hw2 : w ∈ (H j₀)ᗮ := fun x hx ↦ hw x (hHj₀_le hx)
        change (H a₀).reflection ((H j₀).reflection w) = w
        rw [(H j₀).reflection_mem_subspace_orthogonalComplement_eq_neg hw2, map_neg,
          (H a₀).reflection_mem_subspace_orthogonalComplement_eq_neg hw1, neg_neg]
      have hL_ne : L.map φ'.toLinearMap ≠ L := by
        intro hfix
        obtain ⟨z, hzL, hzn, hLspan⟩ := exists_unit_span_eq_of_finrank_eq_one hL_dim
        have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzn
        have hφz_mem : φ' z ∈ L := hfix ▸ ⟨z, hzL, rfl⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hLspan ▸ hφz_mem)
        have hc_abs : |c| = 1 := by
          have h1 : ‖c • z‖ = ‖z‖ := by rw [hc]; exact φ'.norm_map z
          simpa [norm_smul, Real.norm_eq_abs, hzn] using h1
        have hzP_orth : (z : EuclideanSpace ℝ (Fin n)) ∈ Pᗮ := fun y hy ↦ hzL ⟨y, hP_le hy⟩ hy
        have hzHa₀_orth : (z : EuclideanSpace ℝ (Fin n)) ∈ (H a₀)ᗮ :=
          fun y hy ↦ hzP_orth y (le_biSup H ha₀I hy)
        have hrefl_j₀ : (H j₀).reflection (z : EuclideanSpace ℝ (Fin n)) = (-c) • (z : _) := by
          have h1 : (H a₀).reflection ((H a₀).reflection ((H j₀).reflection (z : _))) =
              (H j₀).reflection (z : _) := Submodule.reflection_reflection (H a₀) _
          have h2 : (H a₀).reflection ((H j₀).reflection (z : _)) = c • (z : _) := by
            have hval := congrArg Subtype.val hc.symm
            rw [hφ'_coe] at hval
            exact hval
          rw [h2, map_smul,
            (H a₀).reflection_mem_subspace_orthogonalComplement_eq_neg hzHa₀_orth,
            smul_neg, ← neg_smul] at h1
          exact h1.symm
        rcases abs_eq zero_le_one |>.mp hc_abs with rfl | rfl
        · have hproj : (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n)) = 0 := by
            rw [Submodule.reflection_apply, two_nsmul] at hrefl_j₀
            have h3 : (2 : ℝ) • (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n)) = 0 := by
              have h4 : (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n)) +
                  (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n)) - (z : _) = -(z : _) := by
                simpa using hrefl_j₀
              calc (2 : ℝ) • (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n))
                  = ((H j₀).starProjection (z : _) + (H j₀).starProjection (z : _) - (z : _)) +
                      (z : _) := by module
                _ = -(z : _) + (z : _) := by rw [h4]
                _ = 0 := neg_add_cancel _
            exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
          have hzj₀_orth : (z : EuclideanSpace ℝ (Fin n)) ∈ (H j₀)ᗮ :=
            (H j₀).starProjection_apply_eq_zero_iff.mp hproj
          have hzP'_orth : (z : EuclideanSpace ℝ (Fin n)) ∈ (H j₀ ⊔ P)ᗮ := by
            intro w hw
            obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
            rw [inner_add_left, hzj₀_orth w₁ hw₁, hzP_orth w₂ hw₂, add_zero]
          exact hz0 (Subtype.ext (inner_self_eq_zero.mp (hzP'_orth (z : _) (hP'_eq ▸ z.2))))
        · have hproj : (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n)) = (z : _) := by
            rw [Submodule.reflection_apply, two_nsmul] at hrefl_j₀
            have h3 : (2 : ℝ) • (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n)) =
                (2 : ℝ) • (z : _) := by
              have h4 : (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n)) +
                  (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n)) - (z : _) = (z : _) := by
                simpa using hrefl_j₀
              calc (2 : ℝ) • (H j₀).starProjection (z : EuclideanSpace ℝ (Fin n))
                  = ((H j₀).starProjection (z : _) + (H j₀).starProjection (z : _) - (z : _)) +
                      (z : _) := by module
                _ = (z : _) + (z : _) := by rw [h4]
                _ = (2 : ℝ) • (z : _) := by module
            exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h3
          have hzj₀ : (z : EuclideanSpace ℝ (Fin n)) ∈ H j₀ :=
            (H j₀).starProjection_eq_self_iff.mp hproj
          have hHj₀_span : H j₀ = ℝ ∙ (z : EuclideanSpace ℝ (Fin n)) :=
            eq_span_singleton_of_mem_of_finrank_eq_one (hdim j₀) hzj₀ (fun h ↦ hz0 (Subtype.ext h))
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hHj₀_span ▸ hv₁)
          exact huv_ne (Submodule.inner_right_of_mem_orthogonal (le_biSup H hi₁I hu₁)
            (Pᗮ.smul_mem t hzP_orth))
      intro v hvS y hy
      rcases hy with ⟨hy_sp, p, hpP', v', hv', hy_eq⟩
      rw [Set.mem_singleton_iff] at hv'
      rw [hv'] at hy_eq
      change p + v = y at hy_eq
      let vp : P' := P'.orthogonalProjectionOnto v
      let vo : EuclideanSpace ℝ (Fin n) := P'ᗮ.starProjection v
      have hv_decomp : (vp : EuclideanSpace ℝ (Fin n)) + vo = v :=
        P'.starProjection_add_starProjection_orthogonal v
      have hvp_vo : ⟪(vp : EuclideanSpace ℝ (Fin n)), vo⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal vp.2 (P'ᗮ.starProjection_apply_mem v)
      have hv_sq : ‖vp‖ ^ 2 + ‖vo‖ ^ 2 = 1 := by
        have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hvp_vo
        rw [hv_decomp, ← sq, ← sq, ← sq, mem_sphere_zero_iff_norm.mp (hS_sub hvS), one_pow] at h1
        exact h1.symm
      let r := ‖vp‖
      by_cases hr0 : r = 0
      · have hvp0 : (vp : EuclideanSpace ℝ (Fin n)) = 0 := norm_eq_zero.mp hr0
        have hvo_eq : vo = v := by simpa [hvp0] using hv_decomp
        have hp_vo : ⟪p, vo⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal hpP' (P'ᗮ.starProjection_apply_mem v)
        have hp0 : p = 0 := by
          have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hp_vo
          rw [hvo_eq, hy_eq, ← sq, ← sq, ← sq, mem_sphere_zero_iff_norm.mp hy_sp,
            mem_sphere_zero_iff_norm.mp (hS_sub hvS), one_pow] at h1
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg p])
        rw [← hy_eq, hp0, zero_add]
        exact hvS
      · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
        let S_sl : Set P' := {u : P' | u ∈ sphere (0 : P') 1 ∧ r • (u : _) + vo ∈ S}
        have hSsl_sub : S_sl ⊆ sphere (0 : P') 1 := fun _ hu ↦ hu.1
        have hSsl_ne : S_sl.Nonempty := by
          refine ⟨r⁻¹ • vp, ?_, ?_⟩
          · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr_pos.le]
            exact inv_mul_cancel₀ hr_pos.ne'
          · change r • (r⁻¹ • (vp : EuclideanSpace ℝ (Fin n))) + vo ∈ S
            rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, hv_decomp]
            exact hvS
        have hSsl_cl : IsClosed S_sl := by
          have hcont : Continuous (fun u : P' ↦ r • (u : EuclideanSpace ℝ (Fin n)) + vo) := by
            fun_prop
          change IsClosed (sphere (0 : P') 1 ∩
            (fun u : P' ↦ r • (u : EuclideanSpace ℝ (Fin n)) + vo) ⁻¹' S)
          exact isClosed_sphere.inter (hS_cl.preimage hcont)
        have hSsl_φ : φ' '' S_sl = S_sl := by
          have hφ_vo : φ vo = vo := hφ_orth vo (P'ᗮ.starProjection_apply_mem v)
          ext u
          constructor
          · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
            refine ⟨by simpa using hw1, ?_⟩
            change r • (φ (w : _)) + vo ∈ S
            rw [← hφ_vo, ← map_smul, ← map_add, ← hS_inv a₀ j₀]
            exact ⟨r • (w : _) + vo, hw2, rfl⟩
          · rintro ⟨hu1, hu2⟩
            refine ⟨φ'.symm u, ⟨by simpa using hu1, ?_⟩, φ'.apply_symm_apply u⟩
            have hmem : φ (r • ((φ'.symm u : P') : EuclideanSpace ℝ (Fin n)) + vo) ∈ S := by
              rw [map_add, map_smul, hφ_vo, ← hφ'_coe, φ'.apply_symm_apply]
              exact hu2
            rw [← hS_inv a₀ j₀] at hmem
            obtain ⟨z, hz, hz_eq⟩ := hmem
            rwa [φ.injective hz_eq] at hz
        have hSsl_stab : IsGroupInvariantSet (orthogonalStabilizer L) S_sl := by
          rw [isGroupInvariantSet_iff_mapsTo]
          intro g hg u ⟨hu1, hu2⟩
          refine ⟨by simpa using hu1, ?_⟩
          let w := r • (u : EuclideanSpace ℝ (Fin n)) + vo
          let w' := r • ((g u : P') : EuclideanSpace ℝ (Fin n)) + vo
          have hgu_sub : g u - u ∈ Pin := by
            have hmem : g u - u ∈ Lᗮ := fun z hz ↦ by
              have hgz : g z = z := mem_orthogonalStabilizer_iff.mp hg z hz
              calc ⟪z, g u - u⟫ = ⟪z, g u⟫ - ⟪z, u⟫ := inner_sub_right _ _ _
                _ = ⟪g z, g u⟫ - ⟪z, u⟫ := by rw [hgz]
                _ = ⟪z, u⟫ - ⟪z, u⟫ := by rw [g.inner_map_map]
                _ = 0 := sub_self _
            rwa [Pin.orthogonal_orthogonal] at hmem
          have hw'_sp : w' ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            rw [mem_sphere_zero_iff_norm]
            have h1 : ⟪r • ((g u : P') : EuclideanSpace ℝ (Fin n)), vo⟫ = 0 :=
              Submodule.inner_right_of_mem_orthogonal (P'.smul_mem r (g u).2)
                (P'ᗮ.starProjection_apply_mem v)
            have hsq : ‖w'‖ ^ 2 = 1 := by
              rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1, ← sq, ← sq,
                norm_smul, Real.norm_of_nonneg hr_pos.le]
              have hgun : ‖((g u : P') : EuclideanSpace ℝ (Fin n))‖ = 1 := by
                change ‖g u‖ = 1
                rw [g.norm_map, mem_sphere_zero_iff_norm.mp hu1]
              rw [hgun, mul_one]
              exact hv_sq
            nlinarith [norm_nonneg w']
          have hw'_add : w' ∈ (P : Set (EuclideanSpace ℝ (Fin n))) + {w} := by
            refine ⟨w' - w, ?_, w, rfl, sub_add_cancel w' w⟩
            have hdiff : w' - w = r • ((g u - u : P') : EuclideanSpace ℝ (Fin n)) := by
              simp only [w', w, AddSubgroupClass.coe_sub]
              module
            rw [hdiff]
            exact P.smul_mem r hgu_sub
          exact hI_slice w hu2 ⟨hw'_sp, hw'_add⟩
        have hSsl_eq : S_sl = sphere (0 : P') 1 :=
          lemma_MS (by omega) hL_dim hL_ne hSsl_sub hSsl_ne hSsl_cl hSsl_φ hSsl_stab
        let yp : P' := ⟨p + (vp : EuclideanSpace ℝ (Fin n)), P'.add_mem hpP' vp.2⟩
        have hy_decomp' : (yp : EuclideanSpace ℝ (Fin n)) + vo = y := by
          change p + (vp : EuclideanSpace ℝ (Fin n)) + vo = y
          rw [add_assoc, hv_decomp, hy_eq]
        have hyp_norm : ‖yp‖ = r := by
          have h1 : ⟪(yp : EuclideanSpace ℝ (Fin n)), vo⟫ = 0 :=
            Submodule.inner_right_of_mem_orthogonal yp.2 (P'ᗮ.starProjection_apply_mem v)
          have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
          rw [hy_decomp', ← sq, ← sq, ← sq, mem_sphere_zero_iff_norm.mp hy_sp, one_pow] at hsq
          change 1 = ‖yp‖ ^ 2 + ‖vo‖ ^ 2 at hsq
          change r ^ 2 + ‖vo‖ ^ 2 = 1 at hv_sq
          nlinarith [norm_nonneg yp, hr_pos]
        let uy : P' := r⁻¹ • yp
        have huy_sp : uy ∈ sphere (0 : P') 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr_pos.le,
            hyp_norm, inv_mul_cancel₀ hr_pos.ne']
        rw [← hSsl_eq] at huy_sp
        have hy_in : r • (uy : EuclideanSpace ℝ (Fin n)) + vo ∈ S := huy_sp.2
        have huy_eq : r • (uy : EuclideanSpace ℝ (Fin n)) + vo = y := by
          change r • (r⁻¹ • (yp : EuclideanSpace ℝ (Fin n))) + vo = y
          rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, hy_decomp']
        rwa [huy_eq] at hy_in
  obtain ⟨I, _, _, hIcard, hI_slice⟩ := hind (n - 2) le_rfl
  have hI_univ : I = Finset.univ :=
    Finset.eq_univ_of_card I (by rw [hIcard, Fintype.card_fin]; omega)
  have hsup_top : (⨆ j ∈ I, H j : Submodule ℝ _) = ⊤ := by
    rw [hI_univ]
    simpa using hspan
  obtain ⟨v₀, hv₀⟩ := hS_ne
  refine Set.Subset.antisymm hS_sub fun y hy ↦ hI_slice v₀ hv₀ ⟨hy, ?_⟩
  rw [hsup_top]
  exact ⟨y - v₀, trivial, v₀, rfl, sub_add_cancel y v₀⟩

/-- If `n ≥ 2` lines `H j` in `ℝⁿ` contain a pair forming an irrational multiple of `π`, span `ℝⁿ`,
and cannot be partitioned into two mutually orthogonal nonempty subfamilies, then any nonempty
closed subset `S` of the unit sphere symmetric under reflection in each `H j` equals the entire
unit sphere. -/
theorem teo_sphericalsym_lines {n : ℕ} (hn : 2 ≤ n)
    (H : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : ∀ j, Module.finrank ℝ (H j) = 1)
    (hirr : ∃ a b : Fin n, IrrationalAngleLines (H a) (H b))
    (hspan : ⨆ j : Fin n, H j = ⊤)
    (hpart : ¬ HasOrthogonalPartition H)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ sphere 0 1)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_inv : ∀ j : Fin n, (H j).reflection '' S = S) :
    S = sphere 0 1 := by
  refine eq_sphere_of_pairwise_reflection_invariant hn H hdim hirr hspan hpart hS_sub hS_ne hS_cl
    fun a b ↦ ?_
  change ((H a).reflection ∘ (H b).reflection) '' S = S
  rw [Set.image_comp, hS_inv b, hS_inv a]

/-- Hyperplane reflection theorem (Burchard–Chambers–Dranovski): if `n ≥ 2` hyperplanes `H j` in
`ℝⁿ` satisfy the conditions of `teo_sphericalsym_lines` on their normal lines `(H j)ᗮ`, then any
nonempty closed subset `S` of the unit sphere symmetric under reflection in each `H j` equals the
entire unit sphere. -/
theorem burchard_chambers_dranovski_prop42 {n : ℕ} (hn : 2 ≤ n)
    (H : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : ∀ j, Module.finrank ℝ (H j) = n - 1)
    (hirr : ∃ a b : Fin n, IrrationalAngleLines (H a)ᗮ (H b)ᗮ)
    (hspan : ⨆ j : Fin n, (H j)ᗮ = ⊤)
    (hpart : ¬ HasOrthogonalPartition (fun j ↦ (H j)ᗮ))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ sphere 0 1)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_inv : ∀ j : Fin n, (H j).reflection '' S = S) :
    S = sphere 0 1 := by
  have hdim_orth : ∀ j, Module.finrank ℝ (H j)ᗮ = 1 := by
    intro j
    have hsum := (H j).finrank_add_finrank_orthogonal
    rw [hdim j, finrank_euclideanSpace_fin] at hsum
    omega
  refine eq_sphere_of_pairwise_reflection_invariant hn (fun j ↦ (H j)ᗮ) hdim_orth hirr hspan hpart
    hS_sub hS_ne hS_cl fun a b ↦ ?_
  rw [reflection_orthogonal_mul_reflection_orthogonal (H b) (H a)]
  change ((H a).reflection ∘ (H b).reflection) '' S = S
  rw [Set.image_comp, hS_inv b, hS_inv a]

/-- For an origin-symmetric set `S` (`-S = S`), reflection invariance with respect to a subspace
`H` is equivalent to reflection invariance with respect to its orthogonal complement `Hᗮ`. -/
theorem remoct16_osymmetric_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : Submodule ℝ E) [H.HasOrthogonalProjection] {S : Set E} (hS : -S = S) :
    H.reflection '' S = S ↔ Hᗮ.reflection '' S = S := by
  have heq : Hᗮ.reflection '' S = H.reflection '' S := by
    rw [reflection_orthogonal_eq_mul_neg H]
    change (H.reflection ∘ LinearIsometryEquiv.neg ℝ) '' S = H.reflection '' S
    rw [Set.image_comp]
    have hneg : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) '' S = S := by
      simpa [Set.image_neg_eq_neg] using hS
    rw [hneg]
  rw [heq]

end LinesAndHyperplanes

end Papers.arxiv_2202_04004
