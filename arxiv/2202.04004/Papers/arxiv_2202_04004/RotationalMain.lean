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
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card

import Papers.arxiv_2202_04004.SymmetryExtension
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Powerset

/-!
# Full Rotational Symmetry via Rotational Symmetries in Finitely Many Subspaces (`arXiv:2202.04004`)

Proofs of the main rotational symmetry equivalence, the minimal subspace count corollary, the
line-pair and higher-dimension dichotomy corollary, and the Section 5 regular tetrahedron example
for Gabriele Bianchi, Richard J. Gardner, and Paolo Gronchi, *Full rotational symmetry from
reflections or rotational symmetries in finitely many subspaces* (`arXiv:2202.04004`). All results
are proved under standard Lean axioms.

## Main declarations

- `thm_rotational_symmetry`: four-way equivalence characterizing when rotational symmetries in
  finitely many subspaces `H_1, ..., H_k` (`1 ≤ dim H_j ≤ n - 2`) imply full rotational symmetry.
- `cor22June`: existence of `⌈n / (n - i)⌉` subspaces of dimension `i` (`1 ≤ i ≤ n - 2`)
  satisfying all four conditions of `thm_rotational_symmetry`.
- `corSep26_lines`: any two distinct lines in `ℝⁿ` (`n ≥ 3`) satisfy all four conditions of
  `thm_rotational_symmetry`.
- `corSep26_no_finite_k`: for `n ≥ 4`, any `k`, and any dimensions `2 ≤ d_j ≤ n - 2`, there exist
  `k` distinct subspaces of dimensions `d_j` for which all four conditions fail.
- `regular_tetrahedron_edge_midpoint_reflections` and
  `regular_tetrahedron_three_opposite_edge_axes`: the regular tetrahedron example in `S²` and the
  cardinality count of opposite-edge axis pairs.

## Source correspondence

- Section 4 (`Reflections9.tex`, lines 460–486): Theorem 4.1 (,
  `thm_rotational_symmetry`).
- Section 4 (`Reflections9.tex`, lines 488–497): Corollary 4.2 (, `cor22June`).
- Section 4 (`Reflections9.tex`, lines 501–513): Corollary 4.3 (,
  `corSep26_lines`, `corSep26_no_finite_k`).
- Section 5 (`Reflections9.tex`, line 528): regular tetrahedron example
  (`regular_tetrahedron_edge_midpoint_reflections`,
  `regular_tetrahedron_three_opposite_edge_axes`).
-/

public section

namespace Papers.arxiv_2202_04004

open scoped Pointwise RealInnerProductSpace
open Convex Metric Module Submodule

/-! ### Auxiliary lemmas for orthogonal cylinders and subspace induction -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma orthogonal_top_eq_bot : (⊤ : Submodule ℝ E)ᗮ = ⊥ := by
  ext x
  simp only [Submodule.mem_orthogonal, Submodule.mem_top, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ inner_self_eq_zero.mp (h x), fun h u ↦ by rw [h, inner_zero_right]⟩

omit [FiniteDimensional ℝ E] in
private lemma orthogonalStabilizer_bot_eq_top :
    orthogonalStabilizer (⊥ : Submodule ℝ E) = ⊤ := by
  ext g
  simp

private lemma norm_starProjection_le (W : Submodule ℝ E) (x : E) :
    ‖W.starProjection x‖ ≤ ‖x‖ := by
  have hinner : ⟪W.starProjection x, Wᗮ.starProjection x⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem x)
      (Wᗮ.starProjection_apply_mem x)
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
  rw [W.starProjection_add_starProjection_orthogonal x] at hsq
  have hle : ‖W.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [hsq, sq_nonneg ‖Wᗮ.starProjection x‖]
  nlinarith [norm_nonneg (W.starProjection x), norm_nonneg x]

/-- The orthogonal product cylinder `(B(E) ∩ S₁) × (B(E) ∩ S₁ᗮ)`. -/
private def orthoCylinderSet (S₁ : Submodule ℝ E) : Set E :=
  {x : E | ‖S₁.starProjection x‖ ≤ 1 ∧ ‖S₁ᗮ.starProjection x‖ ≤ 1}

private lemma orthoCylinderSet_orthogonal (S₁ : Submodule ℝ E) :
    orthoCylinderSet S₁ᗮ = orthoCylinderSet S₁ := by
  ext x
  simp only [orthoCylinderSet, Set.mem_ofPred_eq, S₁.orthogonal_orthogonal, and_comm]

private lemma orthoCylinderSet_convexBody (S₁ : Submodule ℝ E) :
    Convex ℝ (orthoCylinderSet S₁) ∧ IsCompact (orthoCylinderSet S₁) ∧
      (orthoCylinderSet S₁).Nonempty := by
  have hproj_conv : ∀ (W : Submodule ℝ E) {x y : E} {a b : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 →
      ‖W.starProjection x‖ ≤ 1 → ‖W.starProjection y‖ ≤ 1 →
      ‖W.starProjection (a • x + b • y)‖ ≤ 1 := by
    intro W x y a b ha hb hab hx hy
    calc ‖W.starProjection (a • x + b • y)‖
        = ‖a • W.starProjection x + b • W.starProjection y‖ := by
            rw [map_add, map_smul, map_smul]
      _ ≤ ‖a • W.starProjection x‖ + ‖b • W.starProjection y‖ := norm_add_le _ _
      _ = a * ‖W.starProjection x‖ + b * ‖W.starProjection y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  have hconv : Convex ℝ (orthoCylinderSet S₁) := fun _ hx _ hy _ _ ha hb hab ↦
    ⟨hproj_conv S₁ ha hb hab hx.1 hy.1, hproj_conv S₁ᗮ ha hb hab hx.2 hy.2⟩
  have hcl : IsClosed (orthoCylinderSet S₁) :=
    (isClosed_le (continuous_norm.comp S₁.starProjection.continuous) continuous_const).inter
      (isClosed_le (continuous_norm.comp S₁ᗮ.starProjection.continuous) continuous_const)
  have hsub : orthoCylinderSet S₁ ⊆ closedBall (0 : E) 2 := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = ‖S₁.starProjection x + S₁ᗮ.starProjection x‖ := by
            rw [S₁.starProjection_add_starProjection_orthogonal x]
      _ ≤ ‖S₁.starProjection x‖ + ‖S₁ᗮ.starProjection x‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hx.1 hx.2
      _ = 2 := by norm_num
  exact ⟨hconv, (isCompact_closedBall (0 : E) 2).of_isClosed_subset hcl hsub,
    ⟨0, by simp [orthoCylinderSet]⟩⟩

private lemma interior_orthoCylinderSet_nonempty (S₁ : Submodule ℝ E) :
    (interior (orthoCylinderSet S₁)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨ball (0 : E) 1, fun x hx ↦ ?_, isOpen_ball, by simp⟩⟩
  rw [mem_ball_zero_iff] at hx
  exact ⟨(norm_starProjection_le S₁ x).trans hx.le,
    (norm_starProjection_le S₁ᗮ x).trans hx.le⟩

private lemma not_isOriginBall_orthoCylinderSet {S₁ : Submodule ℝ E}
    (hbot : S₁ ≠ ⊥) (htop : S₁ ≠ ⊤) :
    ¬ IsOriginBall (orthoCylinderSet S₁) := by
  rw [isOriginBall_def]
  rintro ⟨r, hr_pos, heq⟩
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have horth_ne : S₁ᗮ ≠ ⊥ := fun h0 ↦ htop <| by
    have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := S₁)
    rwa [h0, sup_bot_eq] at hsup
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let u : E := ‖u₀‖⁻¹ • u₀
  let v : E := ‖v₀‖⁻¹ • v₀
  have hu_mem : u ∈ S₁ := S₁.smul_mem _ hu₀_mem
  have hv_mem : v ∈ S₁ᗮ := S₁ᗮ.smul_mem _ hv₀_mem
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have huv_mem : u + v ∈ orthoCylinderSet S₁ := by
    refine ⟨?_, ?_⟩
    · rw [map_add, S₁.starProjection_eq_self_iff.mpr hu_mem,
        S₁.starProjection_apply_eq_zero_iff.mpr hv_mem, add_zero, hu_norm]
    · have hu_orth : u ∈ S₁ᗮᗮ := by rwa [S₁.orthogonal_orthogonal]
      rw [map_add, S₁ᗮ.starProjection_apply_eq_zero_iff.mpr hu_orth,
        S₁ᗮ.starProjection_eq_self_iff.mpr hv_mem, zero_add, hv_norm]
  rw [heq, mem_closedBall_zero_iff] at huv_mem
  have huv_sq : ‖u + v‖ ^ 2 = 2 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (Submodule.inner_right_of_mem_orthogonal hu_mem hv_mem)
    simp only [← sq, hu_norm, hv_norm] at hpyth
    linarith
  have hr_ge : 2 ≤ r ^ 2 := huv_sq ▸ pow_le_pow_left₀ (norm_nonneg _) huv_mem 2
  have hru_ball : r • u ∈ closedBall (0 : E) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]
  rw [← heq] at hru_ball
  have hr_le : r ≤ 1 := by
    have h1 := hru_ball.1
    rw [S₁.starProjection_eq_self_iff.mpr (S₁.smul_mem r hu_mem), norm_smul,
      Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one] at h1
    exact h1
  nlinarith

private lemma isRotationallySymmetric_orthoCylinderSet_of_orthogonal_le
    {L S₁ : Submodule ℝ E} (hLS : Lᗮ ≤ S₁) :
    IsRotationallySymmetric L (orthoCylinderSet S₁) := by
  rw [isRotationallySymmetric_iff_isGroupInvariantSet_orthogonalStabilizer,
    isGroupInvariantSet_iff_mapsTo]
  intro g hg x hx
  have hS1_orth_le : S₁ᗮ ≤ L := fun v hv ↦ by
    have hvL : v ∈ Lᗮᗮ := fun u hu ↦ hv u (hLS hu)
    rwa [L.orthogonal_orthogonal] at hvL
  have hg_S1 : ∀ u ∈ S₁, g u ∈ S₁ := fun u hu ↦ by
    have hu_orth : g u ∈ S₁ᗮᗮ := fun v hv ↦ by
      rw [← mem_orthogonalStabilizer_iff.mp hg v (hS1_orth_le hv), g.inner_map_map]
      exact Submodule.inner_left_of_mem_orthogonal hu hv
    rwa [S₁.orthogonal_orthogonal] at hu_orth
  have hg_S1_orth : ∀ v ∈ S₁ᗮ, g v ∈ S₁ᗮ := fun v hv ↦ by
    rwa [mem_orthogonalStabilizer_iff.mp hg v (hS1_orth_le hv)]
  have hdecomp : g x = g (S₁.starProjection x) + g (S₁ᗮ.starProjection x) := by
    rw [← map_add, S₁.starProjection_add_starProjection_orthogonal x]
  have hp1 : S₁.starProjection (g x) = g (S₁.starProjection x) :=
    S₁.eq_starProjection_of_mem_orthogonal'
      (hg_S1 _ (S₁.starProjection_apply_mem x))
      (hg_S1_orth _ (S₁ᗮ.starProjection_apply_mem x)) hdecomp
  have hp2 : S₁ᗮ.starProjection (g x) = g (S₁ᗮ.starProjection x) := by
    refine S₁ᗮ.eq_starProjection_of_mem_orthogonal'
      (hg_S1_orth _ (S₁ᗮ.starProjection_apply_mem x)) ?_ (hdecomp.trans (add_comm _ _))
    rw [S₁.orthogonal_orthogonal]
    exact hg_S1 _ (S₁.starProjection_apply_mem x)
  exact ⟨by rw [hp1, g.norm_map]; exact hx.1, by rw [hp2, g.norm_map]; exact hx.2⟩

private lemma isRotationallySymmetric_orthoCylinderSet_of_le_or_le_orthogonal
    {L S₁ : Submodule ℝ E} (h : Lᗮ ≤ S₁ ∨ Lᗮ ≤ S₁ᗮ) :
    IsRotationallySymmetric L (orthoCylinderSet S₁) := by
  rcases h with h1 | h2
  · exact isRotationallySymmetric_orthoCylinderSet_of_orthogonal_le h1
  · rw [← orthoCylinderSet_orthogonal S₁]
    exact isRotationallySymmetric_orthoCylinderSet_of_orthogonal_le h2

omit [FiniteDimensional ℝ E] in
private lemma reflection_orthogonal_singleton_mem_slice {V : Submodule ℝ E} {w x : E}
    (hw : w ∈ V) (hx : x ∈ sphere (0 : E) 1) :
    (ℝ ∙ w)ᗮ.reflection x ∈ sphere (0 : E) 1 ∩ ((V : Set E) + {x}) := by
  refine ⟨by simpa using hx, (-2 : ℝ) • (ℝ ∙ w).starProjection x, ?_, x, rfl, ?_⟩
  · have hle : ℝ ∙ w ≤ V := (Submodule.span_singleton_le_iff_mem _ _).mpr hw
    exact V.smul_mem (-2 : ℝ) (hle ((ℝ ∙ w).starProjection_apply_mem x))
  · rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply]
    module

private lemma reflection_image_eq_of_mapsTo {K : Submodule ℝ E} {S : Set E}
    (hmaps : ∀ x ∈ S, K.reflection x ∈ S) :
    K.reflection '' S = S := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hmaps x hx,
    fun hy ↦ ⟨K.reflection y, hmaps y hy, Submodule.reflection_reflection K y⟩⟩

private lemma extend_stabilizer_by_nonorthogonal_subspace {J V : Submodule ℝ E}
    (hJ_dim : 2 ≤ Module.finrank ℝ J) (hnot : ¬ V ≤ Jᗮ)
    {S : Set E} (hS_sub : S ⊆ sphere (0 : E) 1) (hS_cl : IsClosed S)
    (hS_J : IsGroupInvariantSet (orthogonalStabilizer Jᗮ) S)
    (hS_V : ∀ x ∈ S, sphere (0 : E) 1 ∩ ((V : Set E) + {x}) ⊆ S) :
    IsGroupInvariantSet (orthogonalStabilizer (J ⊔ V)ᗮ) S := by
  have hex : ∃ u₀ ∈ V, u₀ ∉ Jᗮ := by
    by_contra h
    push Not at h
    exact hnot h
  obtain ⟨u₀, hu₀V, hu₀J⟩ := hex
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu₀J (h0 ▸ Jᗮ.zero_mem)
  let v₀ : E := ‖u₀‖⁻¹ • u₀
  have hv₀V : v₀ ∈ V := V.smul_mem _ hu₀V
  have hv₀_norm : ‖v₀‖ = 1 := by
    simp [v₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hv₀J : v₀ ∉ Jᗮ := fun hmem ↦ hu₀J <| by
    have hu₀_eq : u₀ = ‖u₀‖ • v₀ := by
      simp [v₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
    exact hu₀_eq ▸ Jᗮ.smul_mem _ hmem
  let L₀ : Submodule ℝ V := ℝ ∙ (⟨v₀, hv₀V⟩ : V)
  let d : ℕ := Module.finrank ℝ (L₀ᗮ : Submodule ℝ V)
  let b' : OrthonormalBasis (Fin d) ℝ (L₀ᗮ : Submodule ℝ V) :=
    stdOrthonormalBasis ℝ (L₀ᗮ : Submodule ℝ V)
  let v : Fin (d + 1) → E := Fin.cases v₀ (fun r ↦ ((b' r : V) : E))
  have hv_mem : ∀ r : Fin (d + 1), v r ∈ V :=
    Fin.cases hv₀V (fun r ↦ (b' r : V).2)
  have hv_inner : ∀ r s : Fin (d + 1), ⟪v r, v s⟫ = if r = s then 1 else 0 := by
    refine Fin.cases ?_ ?_
    · refine Fin.cases ?_ ?_
      · simp [v, hv₀_norm]
      · intro s
        have hne : (0 : Fin (d + 1)) ≠ s.succ := (Fin.succ_ne_zero s).symm
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
        have hinnerV : ⟪(⟨v₀, hv₀V⟩ : V), (b' s : V)⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) (b' s).2
        simpa [v] using hinnerV
    · intro r
      refine Fin.cases ?_ ?_
      · have hne : r.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero r
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
        have hinnerV : ⟪(b' r : V), (⟨v₀, hv₀V⟩ : V)⟫ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self _) (b' r).2
        simpa [v] using hinnerV
      · intro s
        have h := orthonormal_iff_ite.mp b'.orthonormal r s
        simpa [v] using h
  have hv_span : Submodule.span ℝ (Set.range v) = V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact hv_mem r
    · intro x hx
      let xV : V := ⟨x, hx⟩
      have h1 : (L₀.starProjection xV : E) ∈ Submodule.span ℝ (Set.range v) := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (L₀.starProjection_apply_mem xV)
        have hcoe : (L₀.starProjection xV : E) = c • v 0 := by
          simpa [v] using congrArg Subtype.val hc.symm
        rw [hcoe]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
      have h2 : (L₀ᗮ.starProjection xV : E) ∈ Submodule.span ℝ (Set.range v) := by
        let y : L₀ᗮ := L₀ᗮ.orthogonalProjectionOnto xV
        let ι : L₀ᗮ →ₗ[ℝ] E := V.subtype.comp L₀ᗮ.subtype
        have hy_eq : (L₀ᗮ.starProjection xV : E) = ∑ r : Fin d, b'.repr y r • v r.succ := by
          have hsum := congrArg ι (b'.sum_repr y)
          rw [map_sum] at hsum
          have hcoe1 : ι y = (L₀ᗮ.starProjection xV : E) :=
            congrArg Subtype.val (L₀ᗮ.starProjection_apply xV).symm
          rw [← hcoe1, ← hsum]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul]; rfl
        rw [hy_eq]
        exact Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨r.succ, rfl⟩)
      have hx_eq : x = (L₀.starProjection xV : E) + (L₀ᗮ.starProjection xV : E) :=
        congrArg Subtype.val (L₀.starProjection_add_starProjection_orthogonal xV).symm
      rw [hx_eq]
      exact Submodule.add_mem _ h1 h2
  let w : Fin (d + 1) → E := fun p ↦ ∑ r : Fin (d + 1) with r.1 ≤ p.1, v r
  have hw_mem : ∀ p : Fin (d + 1), w p ∈ V := fun p ↦ V.sum_mem fun r _ ↦ hv_mem r
  have hw0 : w 0 = v₀ := by
    have hfilt : (Finset.univ.filter fun r : Fin (d + 1) ↦ r.1 ≤ (0 : Fin (d + 1)).1) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      exact Nat.le_zero
    change (∑ r ∈ Finset.univ.filter (fun r : Fin (d + 1) ↦ r.1 ≤ (0 : Fin (d + 1)).1), v r) = v₀
    rw [hfilt, Finset.sum_singleton]
    rfl
  let F : ℕ → Submodule ℝ E := fun m ↦
    Submodule.span ℝ {x : E | ∃ p : Fin (d + 1), p.1 < m ∧ x = w p}
  have hF0 : F 0 = ⊥ := by simp [F]
  have hF_succ : ∀ p : Fin (d + 1), F (p.1 + 1) = (ℝ ∙ w p) ⊔ F p.1 := by
    intro p
    dsimp only [F]
    rw [← Submodule.span_union]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | heq
      · exact Or.inr ⟨q, hlt, rfl⟩
      · exact Or.inl (congrArg w (Fin.ext heq))
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨p, Nat.lt_succ_self _, rfl⟩
      · exact ⟨q, Nat.lt_succ_of_lt hq, rfl⟩
  have hF_top : F (d + 1) = V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, _, rfl⟩
      exact hw_mem p
    · rw [← hv_span, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        have h0 : v r = w 0 := by rw [hr_eq, hw0]; rfl
        rw [h0]
        exact Submodule.subset_span ⟨0, Nat.zero_lt_succ d, rfl⟩
      · let r' : Fin (d + 1) := ⟨r.1 - 1, by omega⟩
        have hdiff : w r - w r' = v r := by
          dsimp only [w]
          have hsub : (Finset.univ.filter fun s : Fin (d + 1) ↦ s.1 ≤ r'.1) ⊆
              (Finset.univ.filter fun s : Fin (d + 1) ↦ s.1 ≤ r.1) := fun s hs ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, r'] at hs ⊢
            omega
          have hsdiff : (Finset.univ.filter fun s : Fin (d + 1) ↦ s.1 ≤ r.1) \
              (Finset.univ.filter fun s : Fin (d + 1) ↦ s.1 ≤ r'.1) = {r} := by
            ext s
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff, r']
            omega
          rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton]
          abel
        rw [← hdiff]
        exact Submodule.sub_mem _
          (Submodule.subset_span ⟨r, r.2, rfl⟩) (Submodule.subset_span ⟨r', r'.2, rfl⟩)
  have hstep : ∀ q : ℕ, q ≤ d + 1 →
      IsGroupInvariantSet (orthogonalStabilizer (J ⊔ F q)ᗮ) S := by
    intro q
    induction q with
    | zero => intro _; simpa [hF0] using hS_J
    | succ q ih =>
      intro hq
      have hprev := ih (by omega)
      let p : Fin (d + 1) := ⟨q, by omega⟩
      have hwp_not_orth : w p ∉ (J ⊔ F q)ᗮ := by
        by_cases hq0 : q = 0
        · subst hq0
          change w 0 ∉ (J ⊔ F 0)ᗮ
          rwa [hw0, hF0, sup_bot_eq]
        · intro horth
          have hw0_mem : w 0 ∈ J ⊔ F q :=
            Submodule.mem_sup_right (Submodule.subset_span ⟨0, Nat.pos_of_ne_zero hq0, rfl⟩)
          have hzero : ⟪w 0, w p⟫ = 0 := horth (w 0) hw0_mem
          have hcalc : ⟪w 0, w p⟫ = 1 := by
            rw [hw0]
            dsimp only [w]
            rw [inner_sum, Finset.sum_eq_single (0 : Fin (d + 1))]
            · simpa [v] using hv_inner 0 0
            · intro r _ hr0
              simpa [v, hr0.symm] using hv_inner 0 r
            · intro hnotmem
              exact (hnotmem (by simp)).elim
          linarith
      have hwp_ne : w p ≠ 0 := fun h0 ↦ hwp_not_orth (h0 ▸ (J ⊔ F q)ᗮ.zero_mem)
      have hdisj : (ℝ ∙ w p) ⊓ (J ⊔ F q)ᗮ = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hx_span, hx_orth⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
        by_cases hc : c = 0
        · simp [hc]
        · exfalso
          have hmem : w p ∈ (J ⊔ F q)ᗮ := by
            have h1 : c⁻¹ • (c • w p) ∈ (J ⊔ F q)ᗮ := (J ⊔ F q)ᗮ.smul_mem c⁻¹ hx_orth
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
          exact hwp_not_orth hmem
      have hdim_lt : Module.finrank ℝ (ℝ ∙ w p) < Module.finrank ℝ (J ⊔ F q : Submodule ℝ E) := by
        rw [finrank_span_singleton hwp_ne]
        have hle : Module.finrank ℝ J ≤ Module.finrank ℝ (J ⊔ F q : Submodule ℝ E) :=
          Submodule.finrank_mono le_sup_left
        omega
      have hrefl_S : (ℝ ∙ w p)ᗮ.reflection '' S = S :=
        reflection_image_eq_of_mapsTo fun x hx ↦
          hS_V x hx (reflection_orthogonal_singleton_mem_slice (hw_mem p) (hS_sub hx))
      have hext := extension_lemma_orthogonal hdisj hdim_lt hS_sub hS_cl hrefl_S hprev
      have hsup_eq : (ℝ ∙ w p) ⊔ (J ⊔ F q) = J ⊔ F (q + 1) := by
        have hFs := hF_succ p
        change F (q + 1) = (ℝ ∙ w p) ⊔ F q at hFs
        rw [hFs, sup_left_comm]
      rwa [hsup_eq] at hext
  simpa [hF_top] using hstep (d + 1) le_rfl

end Helpers

/-! ### Main Theorem (Section 4) -/

section MainTheorem

/-- Four-way equivalence characterizing when rotational symmetries in finitely many subspaces
`H_1, ..., H_k` (`1 ≤ dim H_j ≤ n - 2`) imply full rotational symmetry. -/
theorem thm_rotational_symmetry {n k : ℕ} (hn : 2 ≤ n)
    (H : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : ∀ j, 1 ≤ Module.finrank ℝ (H j) ∧ Module.finrank ℝ (H j) ≤ n - 2) :
    List.TFAE
      [ (⨆ j : Fin k, (H j)ᗮ) = ⊤ ∧ ¬ HasOrthogonalPartition (fun j ↦ (H j)ᗮ),
        ∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ sphere 0 1 → S.Nonempty → IsClosed S →
          (∀ j : Fin k, ∀ x ∈ S, sphere 0 1 ∩ (((H j)ᗮ : Set _) + {x}) ⊆ S) →
          S = sphere 0 1,
        ∀ F : Set (EuclideanSpace ℝ (Fin n)), IsClosed F →
          (∀ j : Fin k, IsGroupInvariantSet (specialOrthogonalStabilizer (H j)) F) →
          IsUnionOfOriginSpheres F,
        ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
          (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
          (∀ j : Fin k, IsRotationallySymmetric (H j) (K : Set (EuclideanSpace ℝ (Fin n)))) →
          IsOriginBall (K : Set (EuclideanSpace ℝ (Fin n))) ] := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hperp_dim : ∀ j : Fin k, 2 ≤ Module.finrank ℝ (H j)ᗮ := fun j ↦ by
    have hsum := (H j).finrank_add_finrank_orthogonal
    rw [hdimE] at hsum
    have hj := hdim j
    omega
  tfae_have 1 → 2 := by
    rintro ⟨hsup_top, hno_part⟩ S hS_sub hS_ne hS_cl hS_slice
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      have hbot : (⨆ j : Fin 0, (H j)ᗮ) = ⊥ := by simp
      rw [hbot] at hsup_top
      have hfin := congrArg (fun M : Submodule ℝ E ↦ Module.finrank ℝ M) hsup_top
      rw [finrank_bot, finrank_top, hdimE] at hfin
      omega
    have hind : ∀ m : ℕ, 1 ≤ m → m ≤ k →
        ∃ I : Finset (Fin k), I.card = m ∧
          IsGroupInvariantSet (orthogonalStabilizer (⨆ j ∈ I, (H j)ᗮ)ᗮ) S := by
      intro m
      induction m with
      | zero => intro hm; omega
      | succ m ih =>
        intro _ hmk
        by_cases hm0 : m = 0
        · subst hm0
          let j₀ : Fin k := ⟨0, hk_pos⟩
          refine ⟨{j₀}, Finset.card_singleton j₀, ?_⟩
          have hsup_eq : (⨆ j ∈ ({j₀} : Finset (Fin k)), (H j)ᗮ) = (H j₀)ᗮ := by simp
          rw [hsup_eq]
          exact (forall_sphere_inter_add_subset_iff_isGroupInvariantSet (H j₀)ᗮ hS_sub).mp
            (hS_slice j₀)
        · obtain ⟨I, hI_card, hI_inv⟩ := ih (by omega) (by omega)
          let J : Submodule ℝ E := ⨆ j ∈ I, (H j)ᗮ
          have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
          have hIc_ne : Iᶜ.Nonempty := by
            rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
            omega
          have hJ_dim : 2 ≤ Module.finrank ℝ J := by
            obtain ⟨j₀, hj₀⟩ := hI_ne
            exact (hperp_dim j₀).trans (Submodule.finrank_mono (le_biSup (fun j ↦ (H j)ᗮ) hj₀))
          have hex_j1 : ∃ j₁ ∈ Iᶜ, ¬ ((H j₁)ᗮ ≤ Jᗮ) := by
            by_contra h
            push Not at h
            apply hno_part
            rw [hasOrthogonalPartition_iff_le_orthogonal]
            refine ⟨I, hI_ne, hIc_ne, fun j hj l hl u hu ↦ ?_⟩
            rw [Submodule.mem_orthogonal]
            intro v hv
            exact (real_inner_comm u v).trans
              (h l hl hv u (le_biSup (fun j ↦ (H j)ᗮ) hj hu))
          obtain ⟨j₁, hj₁c, hj₁_not⟩ := hex_j1
          have hext := extend_stabilizer_by_nonorthogonal_subspace hJ_dim hj₁_not hS_sub hS_cl
            hI_inv (hS_slice j₁)
          refine ⟨insert j₁ I, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj₁c),
            hI_card], ?_⟩
          have hsup_ins : (⨆ j ∈ insert j₁ I, (H j)ᗮ) = J ⊔ (H j₁)ᗮ := by
            rw [Finset.iSup_insert, sup_comm]
          rwa [hsup_ins]
    obtain ⟨I, hI_card, hI_inv⟩ := hind k hk_pos le_rfl
    have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by simp [hI_card])
    have hJ_top : (⨆ j ∈ I, (H j)ᗮ) = ⊤ := by simpa [hI_univ] using hsup_top
    rw [hJ_top, orthogonal_top_eq_bot, orthogonalStabilizer_bot_eq_top] at hI_inv
    have hsp := (isUnionOfOriginSpheres_iff_isGroupInvariantSet_top S).mpr hI_inv
    refine Set.Subset.antisymm hS_sub fun y hy ↦ ?_
    obtain ⟨x₀, hx₀⟩ := hS_ne
    exact (isUnionOfOriginSpheres_def S).mp hsp x₀ hx₀ y
      (by rw [mem_sphere_zero_iff_norm.mp hy, mem_sphere_zero_iff_norm.mp (hS_sub hx₀)])
  tfae_have 2 → 3 := by
    intro h2 F hF_cl hF_so
    have hF_orth : ∀ j : Fin k, IsGroupInvariantSet (orthogonalStabilizer (H j)) F := fun j ↦ by
      have hdim_j : Module.finrank ℝ (H j) + 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [hdimE]; have := hdim j; omega
      exact (isRotationallySymmetric_iff_isGroupInvariantSet_orthogonalStabilizer (H j) F).mp <|
        (isRotationallySymmetric_iff_isGroupInvariantSet_specialOrthogonalStabilizer hdim_j F).mpr
          (hF_so j)
    refine isUnionOfOriginSpheres_of_radialSlice_eq fun r _ hr_ne ↦ ?_
    have hsub_sp : radialSlice F r ⊆ sphere (0 : E) 1 := fun _ hu ↦ (mem_radialSlice_iff.mp hu).1
    refine h2 (radialSlice F r) hsub_sp hr_ne (isClosed_radialSlice hF_cl r) fun j ↦ ?_
    rw [forall_sphere_inter_add_subset_iff_isGroupInvariantSet (H j)ᗮ hsub_sp,
      (H j).orthogonal_orthogonal, isGroupInvariantSet_iff]
    exact fun g hg ↦ radialSlice_image_of_image_eq ((hF_orth j).image_eq hg) r
  tfae_have 3 → 4 := by
    intro h3 K hK_int hK_rot
    have hK_so : ∀ j : Fin k,
        IsGroupInvariantSet (specialOrthogonalStabilizer (H j)) (K : Set E) := fun j ↦ by
      have hdim_j : Module.finrank ℝ (H j) + 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [hdimE]; have := hdim j; omega
      exact (isRotationallySymmetric_iff_isGroupInvariantSet_specialOrthogonalStabilizer
        hdim_j (K : Set E)).mp (hK_rot j)
    exact isOriginBall_of_convexBody_of_isUnionOfOriginSpheres (by rw [hdimE]; omega) K hK_int
      (h3 (K : Set E) K.isCompact.isClosed hK_so)
  tfae_have 4 → 1 := by
    intro h4
    by_contra hnot
    have hex_sub : ∃ S₁ : Submodule ℝ E, S₁ ≠ ⊥ ∧ S₁ ≠ ⊤ ∧
        ∀ j : Fin k, (H j)ᗮ ≤ S₁ ∨ (H j)ᗮ ≤ S₁ᗮ := by
      by_cases htop : (⨆ j : Fin k, (H j)ᗮ) = ⊤
      · have hpart : HasOrthogonalPartition (fun j ↦ (H j)ᗮ) := by
          by_contra hno
          exact hnot ⟨htop, hno⟩
        rw [hasOrthogonalPartition_iff_le_orthogonal] at hpart
        obtain ⟨I₁, hI₁_ne, hI₁c_ne, horth⟩ := hpart
        let S₁ : Submodule ℝ E := ⨆ j ∈ I₁, (H j)ᗮ
        let S₂ : Submodule ℝ E := ⨆ l ∈ I₁ᶜ, (H l)ᗮ
        have hS₁_ne : S₁ ≠ ⊥ := fun hbot ↦ by
          obtain ⟨j, hj⟩ := hI₁_ne
          have hfin := Submodule.finrank_mono (show (H j)ᗮ ≤ S₁ from le_biSup (fun j ↦ (H j)ᗮ) hj)
          rw [hbot, finrank_bot] at hfin
          have := hperp_dim j
          omega
        have hS₂_ne : S₂ ≠ ⊥ := fun hbot ↦ by
          obtain ⟨l, hl⟩ := hI₁c_ne
          have hfin := Submodule.finrank_mono (show (H l)ᗮ ≤ S₂ from le_biSup (fun l ↦ (H l)ᗮ) hl)
          rw [hbot, finrank_bot] at hfin
          have := hperp_dim l
          omega
        have hS₂_le : S₂ ≤ S₁ᗮ := iSup₂_le fun l hl v hv ↦ by
          have hle : S₁ ≤ (ℝ ∙ v)ᗮ := iSup₂_le fun j hj w hw ↦
            Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
              ((Submodule.mem_orthogonal _ _).mp (horth j hj l hl hw) v hv)
          exact fun u hu ↦
            (real_inner_comm v u).trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
              (hle hu))
        have hS₁_ntop : S₁ ≠ ⊤ := fun hS₁_top ↦ by
          rw [hS₁_top, orthogonal_top_eq_bot, le_bot_iff] at hS₂_le
          exact hS₂_ne hS₂_le
        refine ⟨S₁, hS₁_ne, hS₁_ntop, fun j ↦ ?_⟩
        by_cases hj : j ∈ I₁
        · exact Or.inl (le_biSup (fun j ↦ (H j)ᗮ) hj)
        · exact Or.inr ((le_biSup (fun l ↦ (H l)ᗮ) (Finset.mem_compl.mpr hj)).trans hS₂_le)
      · let S : Submodule ℝ E := ⨆ j : Fin k, (H j)ᗮ
        by_cases hbot : S = ⊥
        · let e₀ : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
          let S₁ : Submodule ℝ E := ℝ ∙ e₀
          have he₀ : e₀ ≠ 0 := fun h0 ↦ by
            have h := congrArg (fun x : E ↦ x ⟨0, by omega⟩) h0
            simp [e₀] at h
          have hS₁_ne : S₁ ≠ ⊥ := fun h0 ↦
            he₀ ((Submodule.mem_bot ℝ).mp (h0 ▸ Submodule.mem_span_singleton_self e₀))
          have hS₁_ntop : S₁ ≠ ⊤ := fun h1 ↦ by
            have hfin : Module.finrank ℝ S₁ = Module.finrank ℝ E := by rw [h1, finrank_top]
            rw [finrank_span_singleton he₀, hdimE] at hfin
            omega
          refine ⟨S₁, hS₁_ne, hS₁_ntop, fun j ↦ Or.inl ?_⟩
          have hle : (H j)ᗮ ≤ S := le_iSup (fun j ↦ (H j)ᗮ) j
          exact (hbot ▸ hle).trans bot_le
        · exact ⟨S, hbot, htop, fun j ↦ Or.inl (le_iSup (fun j ↦ (H j)ᗮ) j)⟩
    obtain ⟨S₁, hS₁_bot, hS₁_top, hS₁_cov⟩ := hex_sub
    obtain ⟨hconv, hcomp, hne⟩ := orthoCylinderSet_convexBody S₁
    let K : ConvexBody E := ⟨orthoCylinderSet S₁, hconv, hcomp, hne⟩
    exact not_isOriginBall_orthoCylinderSet hS₁_bot hS₁_top <|
      h4 K (interior_orthoCylinderSet_nonempty S₁) fun j ↦
        isRotationallySymmetric_orthoCylinderSet_of_le_or_le_orthogonal (hS₁_cov j)
  tfae_finish

end MainTheorem

/-! ### Corollaries (Section 4) -/

section Corollaries

private lemma euclideanSpace_single_one_apply {n : ℕ} (r s : Fin n) :
    (EuclideanSpace.single r (1 : ℝ)) s = if s = r then 1 else 0 := by
  simp

private lemma euclideanSpace_inner_single_one {n : ℕ} (r s : Fin n) :
    ⟪EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single s (1 : ℝ)⟫ =
      if r = s then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)) r s

private lemma euclideanSpace_sum_smul_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin n)) (s : Fin n) :
    (∑ i : ι, c i • v i) s = ∑ i : ι, c i * v i s := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- For `1 ≤ i ≤ n - 2` and `k = ⌈n / (n - i)⌉`, there exist `k` subspaces of dimension `i` in
`ℝⁿ` satisfying all four equivalent conditions of `thm_rotational_symmetry`. -/
theorem cor22June {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 2 ≤ n) :
    let k := Nat.ceil ((n : ℝ) / ((n - i : ℕ) : ℝ))
    ∃ H : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ j, Module.finrank ℝ (H j) = i) ∧
      (⨆ j : Fin k, (H j)ᗮ) = ⊤ ∧
      ¬ HasOrthogonalPartition (fun j ↦ (H j)ᗮ) ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ sphere 0 1 → S.Nonempty → IsClosed S →
        (∀ j : Fin k, ∀ x ∈ S, sphere 0 1 ∩ (((H j)ᗮ : Set _) + {x}) ⊆ S) →
        S = sphere 0 1) ∧
      (∀ F : Set (EuclideanSpace ℝ (Fin n)), IsClosed F →
        (∀ j : Fin k, IsGroupInvariantSet (specialOrthogonalStabilizer (H j)) F) →
        IsUnionOfOriginSpheres F) ∧
      (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
        (∀ j : Fin k, IsRotationallySymmetric (H j) (K : Set (EuclideanSpace ℝ (Fin n)))) →
        IsOriginBall (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  let d : ℕ := n - i
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let k : ℕ := Nat.ceil ((n : ℝ) / (d : ℝ))
  have hn_le_kd : n ≤ k * d := by
    have h2 : (n : ℝ) ≤ (k : ℝ) * (d : ℝ) := (div_le_iff₀ hd_pos).mp (Nat.le_ceil _)
    exact_mod_cast h2
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have : k * d ≤ d := by nlinarith
    omega
  have hk_sub_lt : (k - 1) * d < n := by
    have hlt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) / (d : ℝ) :=
      Nat.lt_ceil.mp (show k - 1 < k by omega)
    exact_mod_cast (lt_div_iff₀ hd_pos).mp hlt
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun r ↦ EuclideanSpace.single r (1 : ℝ)
  have he_span : Submodule.span ℝ (Set.range e) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsum : x = ∑ r : Fin n, x r • e r := by
      ext s
      rw [euclideanSpace_sum_smul_apply]
      simp [e]
    rw [hsum]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ (x r) (Submodule.subset_span ⟨r, rfl⟩)
  let a : Fin k → ℕ := fun m ↦ m.1 * d
  have ha_lt : ∀ m : Fin k, a m < n := fun m ↦
    lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega : m.1 ≤ k - 1)) hk_sub_lt
  let s : Fin k → ℕ := fun m ↦ min ((m.1 + 1) * d) n - a m
  have hs_le : ∀ m : Fin k, s m ≤ d := fun m ↦ by
    dsimp only [s, a]
    have : (m.1 + 1) * d = m.1 * d + d := by ring
    omega
  let vec : Fin k → Fin d → EuclideanSpace ℝ (Fin n) := fun m t ↦
    if hm : m.1 = 0 then
      e ⟨t.1, by omega⟩
    else if hsd : s m < d then
      if ht : t.1 < d - s m then
        e ⟨t.1, by omega⟩
      else
        e ⟨a m + (t.1 - (d - s m)), by have := ha_lt m; dsimp only [s, a] at hsd ht ⊢; omega⟩
    else
      if ht0 : t.1 = 0 then
        e ⟨0, by omega⟩ + e ⟨a m, ha_lt m⟩
      else
        e ⟨a m + t.1, by have := hs_le m; dsimp only [s, a] at hsd ⊢; omega⟩
  let W : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ Submodule.span ℝ (Set.range (vec m))
  have hvec_li : ∀ m : Fin k, LinearIndependent ℝ (vec m) := by
    intro m
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    by_cases hm : m.1 = 0
    · have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨t.1, by omega⟩) hc
      rw [euclideanSpace_sum_smul_apply] at hcoord
      have hterm : ∀ t' : Fin d, vec m t' ⟨t.1, by omega⟩ = if t' = t then 1 else 0 := fun t' ↦ by
        simp [vec, hm, e, Fin.ext_iff, eq_comm]
      simpa [hterm] using hcoord
    · have ha_ge : d ≤ a m := by
        simpa [a] using Nat.mul_le_mul_right d (by omega : 1 ≤ m.1)
      by_cases hsd : s m < d
      · let idx : Fin d → Fin n := fun t' ↦
          if ht' : t'.1 < d - s m then ⟨t'.1, by omega⟩
          else ⟨a m + (t'.1 - (d - s m)), by have := ha_lt m; dsimp only [s, a] at hsd ht' ⊢; omega⟩
        have hidx_inj : Function.Injective idx := fun t₁ t₂ heq ↦ by
          have hval := congrArg Fin.val heq
          dsimp only [idx] at hval
          have ht1 := t₁.2
          have ht2 := t₂.2
          split_ifs at hval with h1 h2 h2 <;> simp only at hval
          · exact Fin.ext hval
          · omega
          · omega
          · exact Fin.ext (by omega)
        have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x (idx t)) hc
        rw [euclideanSpace_sum_smul_apply] at hcoord
        have hterm : ∀ t' : Fin d, vec m t' (idx t) = if t' = t then 1 else 0 := fun t' ↦ by
          have hvec_eq : vec m t' = e (idx t') := by
            simp only [vec, idx, hm, hsd, ↓reduceDIte]
            split_ifs <;> rfl
          rw [hvec_eq]
          simp only [e, euclideanSpace_single_one_apply, hidx_inj.eq_iff, eq_comm]
        simpa [hterm] using hcoord
      · have hsm_eq : s m = d := by have := hs_le m; omega
        have hidx_lt : a m + t.1 < n := by
          have ht := t.2
          have hdef : min ((m.1 + 1) * d) n - a m = d := hsm_eq
          omega
        have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨a m + t.1, hidx_lt⟩) hc
        rw [euclideanSpace_sum_smul_apply] at hcoord
        have hterm : ∀ t' : Fin d, vec m t' ⟨a m + t.1, hidx_lt⟩ = if t' = t then 1 else 0 := by
          intro t'
          by_cases htt : t' = t
          · subst htt
            simp only [↓reduceIte, vec, hm, hsd, ↓reduceDIte]
            split_ifs with ht0
            · have heq_a : a m + t'.1 = a m := by omega
              simp [e, heq_a]
              omega
            · simp [e]
          · simp only [htt, ↓reduceIte, vec, hm, hsd, ↓reduceDIte]
            split_ifs with ht'0
            · have ht_ne : t.1 ≠ 0 := fun h ↦ htt (Fin.ext (by omega))
              simp [e, ht_ne]
            · have ht_ne : t'.1 ≠ t.1 := fun h ↦ htt (Fin.ext h)
              simp [e, ht_ne.symm]
        simpa [hterm] using hcoord
  have hW_dim : ∀ m : Fin k, Module.finrank ℝ (W m) = d := fun m ↦ by
    rw [finrank_span_eq_card (hvec_li m), Fintype.card_fin]
  have hW_sup : (⨆ m : Fin k, W m) = ⊤ := by
    rw [eq_top_iff, ← he_span, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    change e r ∈ ⨆ m : Fin k, W m
    by_cases hrd : r.1 < d
    · have h0 : e r = vec ⟨0, by omega⟩ ⟨r.1, hrd⟩ := by simp [vec]
      exact h0 ▸ le_iSup W ⟨0, by omega⟩ (Submodule.subset_span ⟨⟨r.1, hrd⟩, rfl⟩)
    · let q : ℕ := r.1 / d
      let rem : ℕ := r.1 % d
      have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
      have hq_lt : q < k :=
        lt_of_mul_lt_mul_right
          (lt_of_le_of_lt (Nat.div_mul_le_self r.1 d) (lt_of_lt_of_le r.2 hn_le_kd)) (Nat.zero_le d)
      let m : Fin k := ⟨q, hq_lt⟩
      have ham_def : a m = q * d := rfl
      have hr_eq : r.1 = q * d + rem := by
        dsimp only [q, rem]; rw [mul_comm]; exact (Nat.div_add_mod r.1 d).symm
      have hrem_lt_d : rem < d := Nat.mod_lt r.1 (by omega)
      have hrem_lt_s : rem < s m := by
        have hs_def : s m = min ((q + 1) * d) n - q * d := rfl
        have : (q + 1) * d = q * d + d := by ring
        have := r.2
        omega
      have hq_ne : m.1 ≠ 0 := by change q ≠ 0; omega
      by_cases hsd : s m < d
      · let t : Fin d := ⟨(d - s m) + rem, by omega⟩
        have ht_not : ¬ t.1 < d - s m := by change ¬ ((d - s m) + rem < d - s m); omega
        have hvec_t : vec m t = e r := by
          simp only [vec, hq_ne, hsd, ht_not, ↓reduceDIte]
          exact congrArg e (Fin.ext (by dsimp [t]; omega))
        exact hvec_t ▸ le_iSup W m (Submodule.subset_span ⟨t, rfl⟩)
      · by_cases hrem0 : rem = 0
        · have he0_mem : e ⟨0, by omega⟩ ∈ ⨆ m : Fin k, W m := by
            have h0 : e ⟨0, by omega⟩ = vec ⟨0, by omega⟩ ⟨0, by omega⟩ := by simp [vec]
            exact h0 ▸ le_iSup W ⟨0, by omega⟩ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
          have hsum_mem : e ⟨0, by omega⟩ + e r ∈ ⨆ m : Fin k, W m := by
            have hvec0 : vec m ⟨0, by omega⟩ = e ⟨0, by omega⟩ + e r := by
              simp only [vec, hq_ne, hsd, ↓reduceDIte]
              congr 2; exact Fin.ext (by dsimp; omega)
            exact hvec0 ▸ le_iSup W m (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
          have heq : e r = (e ⟨0, by omega⟩ + e r) - e ⟨0, by omega⟩ := by abel
          exact heq ▸ Submodule.sub_mem _ hsum_mem he0_mem
        · let t : Fin d := ⟨rem, hrem_lt_d⟩
          have ht_ne : t.1 ≠ 0 := hrem0
          have hvec_t : vec m t = e r := by
            simp only [vec, hq_ne, hsd, ht_ne, ↓reduceDIte]
            exact congrArg e (Fin.ext (by dsimp [t]; omega))
          exact hvec_t ▸ le_iSup W m (Submodule.subset_span ⟨t, rfl⟩)
  have hW_nopart : ¬ HasOrthogonalPartition W := by
    have hinner0 : ∀ m : Fin k, ⟪e ⟨0, by omega⟩, vec m ⟨0, by omega⟩⟫ = 1 := fun m ↦ by
      by_cases hm : m.1 = 0
      · simp [vec, hm, e]
      · by_cases hsd : s m < d
        · have hpos : (0 : ℕ) < d - s m := by omega
          simp [vec, hm, hsd, hpos, e]
        · have ha_ge : d ≤ a m := by
            simpa [a] using Nat.mul_le_mul_right d (by omega : 1 ≤ m.1)
          have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨a m, ha_lt m⟩ := fun h ↦ by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          simp [vec, hm, hsd, e, inner_add_right, euclideanSpace_inner_single_one, hne0]
    have he0_W0 : e ⟨0, by omega⟩ ∈ W ⟨0, by omega⟩ := by
      have h0 : e ⟨0, by omega⟩ = vec ⟨0, by omega⟩ ⟨0, by omega⟩ := by simp [vec]
      exact h0 ▸ Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
    rw [hasOrthogonalPartition_def]
    rintro ⟨S, hS_ne, hSc_ne, horth⟩
    by_cases h0S : (⟨0, by omega⟩ : Fin k) ∈ S
    · obtain ⟨l, hl⟩ := hSc_ne
      have h0 := horth ⟨0, by omega⟩ h0S l hl _ he0_W0
        (vec l ⟨0, by omega⟩) (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
      linarith [hinner0 l]
    · obtain ⟨j, hj⟩ := hS_ne
      have h0 := horth j hj ⟨0, by omega⟩ (Finset.mem_compl.mpr h0S)
        (vec j ⟨0, by omega⟩) (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩) _ he0_W0
      rw [real_inner_comm] at h0
      linarith [hinner0 j]
  let H : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun m ↦ (W m)ᗮ
  have hH_orth : ∀ m : Fin k, (H m)ᗮ = W m := fun m ↦ (W m).orthogonal_orthogonal
  have hH_dim : ∀ m : Fin k, Module.finrank ℝ (H m) = i := fun m ↦ by
    have hsum := (W m).finrank_add_finrank_orthogonal
    rw [hW_dim m, finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (W m)ᗮ = i
    omega
  have h1 : (⨆ j : Fin k, (H j)ᗮ) = ⊤ ∧ ¬ HasOrthogonalPartition (fun j ↦ (H j)ᗮ) := by
    simpa [hH_orth] using And.intro hW_sup hW_nopart
  have htfae := thm_rotational_symmetry (by omega : 2 ≤ n) H
    (fun j ↦ by rw [hH_dim j]; exact ⟨hi1, by omega⟩)
  exact ⟨H, hH_dim, h1.1, h1.2,
    (htfae.out 1 2).mp h1, (htfae.out 1 3).mp h1, (htfae.out 1 4).mp h1⟩

/-- For `n ≥ 3`, any two distinct lines `H₁ ≠ H₂` in `ℝⁿ` satisfy all four equivalent conditions
of `thm_rotational_symmetry`. -/
theorem corSep26_lines {n : ℕ} (hn : 3 ≤ n)
    {H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h1 : Module.finrank ℝ H₁ = 1) (h2 : Module.finrank ℝ H₂ = 1) (hne : H₁ ≠ H₂) :
    (H₁ᗮ ⊔ H₂ᗮ = ⊤) ∧
    ¬ HasOrthogonalPartition ![H₁ᗮ, H₂ᗮ] ∧
    (∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ sphere 0 1 → S.Nonempty → IsClosed S →
      (∀ j : Fin 2, ∀ x ∈ S, sphere 0 1 ∩ (((![H₁, H₂] j)ᗮ : Set _) + {x}) ⊆ S) →
      S = sphere 0 1) ∧
    (∀ F : Set (EuclideanSpace ℝ (Fin n)), IsClosed F →
      (∀ j : Fin 2, IsGroupInvariantSet (specialOrthogonalStabilizer (![H₁, H₂] j)) F) →
      IsUnionOfOriginSpheres F) ∧
    (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
      (∀ j : Fin 2, IsRotationallySymmetric (![H₁, H₂] j) (K : Set (EuclideanSpace ℝ (Fin n)))) →
      IsOriginBall (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h1p : Module.finrank ℝ H₁ᗮ = n - 1 := by
    have := H₁.finrank_add_finrank_orthogonal; rw [hdimE] at this; omega
  have h2p : Module.finrank ℝ H₂ᗮ = n - 1 := by
    have := H₂.finrank_add_finrank_orthogonal; rw [hdimE] at this; omega
  have hsup_top : H₁ᗮ ⊔ H₂ᗮ = ⊤ := by
    have hne_p : H₁ᗮ ≠ H₂ᗮ := fun heq ↦ hne <| by
      rw [← H₁.orthogonal_orthogonal, ← H₂.orthogonal_orthogonal, heq]
    have hnotle : ¬ H₂ᗮ ≤ H₁ᗮ := fun hle ↦
      hne_p (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
    have hlt : H₁ᗮ < H₁ᗮ ⊔ H₂ᗮ :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hnotle (heq ▸ le_sup_right)
    have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle : Module.finrank ℝ (H₁ᗮ ⊔ H₂ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤ n := by
      simpa [hdimE] using Submodule.finrank_le (H₁ᗮ ⊔ H₂ᗮ)
    exact Submodule.eq_top_of_finrank_eq (by rw [hdimE]; omega)
  have hnopart : ¬ HasOrthogonalPartition ![H₁ᗮ, H₂ᗮ] := by
    rw [hasOrthogonalPartition_iff_le_orthogonal]
    rintro ⟨S, hS_ne, hSc_ne, horth⟩
    by_cases h0S : (0 : Fin 2) ∈ S
    · have h1Sc : (1 : Fin 2) ∈ Sᶜ := by
        obtain ⟨l, hl⟩ := hSc_ne
        fin_cases l
        · exact (Finset.mem_compl.mp hl h0S).elim
        · exact hl
      have hle := horth 0 h0S 1 h1Sc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, H₂.orthogonal_orthogonal] at hle
      have := Submodule.finrank_mono hle
      omega
    · have h1S : (1 : Fin 2) ∈ S := by
        obtain ⟨j, hj⟩ := hS_ne
        fin_cases j
        · exact (h0S hj).elim
        · exact hj
      have hle := horth 1 h1S 0 (Finset.mem_compl.mpr h0S)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, H₁.orthogonal_orthogonal] at hle
      have := Submodule.finrank_mono hle
      omega
  let H : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ![H₁, H₂]
  have hH_orth : (fun j ↦ (H j)ᗮ) = ![H₁ᗮ, H₂ᗮ] := by ext j; fin_cases j <;> rfl
  have hsup_iSup : (⨆ j : Fin 2, (H j)ᗮ) = H₁ᗮ ⊔ H₂ᗮ := by
    apply le_antisymm
    · refine iSup_le fun j ↦ ?_
      fin_cases j
      · exact le_sup_left
      · exact le_sup_right
    · exact sup_le (le_iSup (fun j ↦ (H j)ᗮ) 0) (le_iSup (fun j ↦ (H j)ᗮ) 1)
  have h1_cond : (⨆ j : Fin 2, (H j)ᗮ) = ⊤ ∧ ¬ HasOrthogonalPartition (fun j ↦ (H j)ᗮ) := by
    rw [hsup_iSup, hH_orth]
    exact ⟨hsup_top, hnopart⟩
  have hdim_H : ∀ j : Fin 2, 1 ≤ Module.finrank ℝ (H j) ∧ Module.finrank ℝ (H j) ≤ n - 2 := by
    intro j
    fin_cases j
    · change 1 ≤ Module.finrank ℝ H₁ ∧ Module.finrank ℝ H₁ ≤ n - 2; omega
    · change 1 ≤ Module.finrank ℝ H₂ ∧ Module.finrank ℝ H₂ ≤ n - 2; omega
  have htfae := thm_rotational_symmetry (by omega : 2 ≤ n) H hdim_H
  exact ⟨hsup_top, hnopart,
    (htfae.out 1 2).mp h1_cond, (htfae.out 1 3).mp h1_cond, (htfae.out 1 4).mp h1_cond⟩

/-- For `n ≥ 4`, any `k : ℕ`, and any dimensions `2 ≤ d_j ≤ n - 2`, there exist `k` distinct
subspaces `H_j` of dimension `d_j` in `ℝⁿ` for which all four conditions of
`thm_rotational_symmetry` fail. -/
theorem corSep26_no_finite_k {n k : ℕ} (hn : 4 ≤ n) (d : Fin k → ℕ)
    (hd : ∀ j, 2 ≤ d j ∧ d j ≤ n - 2) :
    ∃ H : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Function.Injective H ∧
      (∀ j, Module.finrank ℝ (H j) = d j) ∧
      ¬ ((⨆ j : Fin k, (H j)ᗮ) = ⊤ ∧ ¬ HasOrthogonalPartition (fun j ↦ (H j)ᗮ)) ∧
      ¬ (∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ sphere 0 1 → S.Nonempty → IsClosed S →
        (∀ j : Fin k, ∀ x ∈ S, sphere 0 1 ∩ (((H j)ᗮ : Set _) + {x}) ⊆ S) →
        S = sphere 0 1) ∧
      ¬ (∀ F : Set (EuclideanSpace ℝ (Fin n)), IsClosed F →
        (∀ j : Fin k, IsGroupInvariantSet (specialOrthogonalStabilizer (H j)) F) →
        IsUnionOfOriginSpheres F) ∧
      ¬ (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
        (∀ j : Fin k, IsRotationallySymmetric (H j) (K : Set (EuclideanSpace ℝ (Fin n)))) →
        IsOriginBall (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun r ↦ EuclideanSpace.single r (1 : ℝ)
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ e ⟨0, by omega⟩)ᗮ
  let r : Fin k → ℕ := fun j ↦ n - d j
  have hr_bounds : ∀ j : Fin k, 2 ≤ r j ∧ r j + 1 < n := fun j ↦ by
    have := hd j; dsimp only [r]; omega
  let v : ∀ j : Fin k, Fin (r j) → EuclideanSpace ℝ (Fin n) := fun j t ↦
    if ht : t.1 < r j - 1 then
      e ⟨t.1 + 1, by have := hr_bounds j; omega⟩
    else
      e ⟨r j, by have := hr_bounds j; omega⟩ +
        ((j.1 : ℝ) + 1) • e ⟨r j + 1, (hr_bounds j).2⟩
  let W : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ Submodule.span ℝ (Set.range (v j))
  have hv_le_P : ∀ j : Fin k, W j ≤ P := fun j ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    dsimp only [P]
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [v]
    split_ifs with ht
    · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨t.1 + 1, by have := hr_bounds j; omega⟩ := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp at hval; omega
      simp [e, euclideanSpace_inner_single_one, hne]
    · have h1 := (hr_bounds j).1
      have hne1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨r j, by have := hr_bounds j; omega⟩ := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp at hval; omega
      have hne2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨r j + 1, (hr_bounds j).2⟩ := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp at hval; omega
      simp [e, inner_add_right, real_inner_smul_right, euclideanSpace_inner_single_one, hne1, hne2]
  have hv_coord : ∀ (j : Fin k) (t t' : Fin (r j)),
      v j t' ⟨t.1 + 1, by have := hr_bounds j; omega⟩ = if t' = t then 1 else 0 := fun j t t' ↦ by
    have hrb := hr_bounds j
    by_cases htt : t' = t
    · subst htt
      simp only [↓reduceIte, v]
      split_ifs with ht
      · simp [e]
      · have heq : t'.1 + 1 = r j := by omega
        simp [e, heq]
    · simp only [htt, ↓reduceIte, v]
      split_ifs with ht'
      · have hne : t.1 ≠ t'.1 := fun h ↦ htt (Fin.ext h.symm)
        simp [e, hne]
      · have hne1 : t.1 + 1 ≠ r j := fun h ↦ htt (Fin.ext (by omega))
        have hne2 : t.1 ≠ r j := by omega
        simp [e, hne1, hne2]
  have hv_li : ∀ j : Fin k, LinearIndependent ℝ (v j) := fun j ↦ by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have hcoord := congrArg
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨t.1 + 1, by have := hr_bounds j; omega⟩) hc
    rw [euclideanSpace_sum_smul_apply] at hcoord
    simpa [hv_coord j t] using hcoord
  have hW_dim : ∀ j : Fin k, Module.finrank ℝ (W j) = r j := fun j ↦ by
    rw [finrank_span_eq_card (hv_li j), Fintype.card_fin]
  have hW_inj : Function.Injective W := by
    intro j₁ j₂ hWeq
    have hr_eq : r j₁ = r j₂ := by
      have h1 := congrArg (fun M : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦ Module.finrank ℝ M) hWeq
      rwa [hW_dim j₁, hW_dim j₂] at h1
    have hrb1 := hr_bounds j₁
    have hrb2 := hr_bounds j₂
    let last₁ : Fin (r j₁) := ⟨r j₁ - 1, by omega⟩
    let last₂ : Fin (r j₂) := ⟨r j₂ - 1, by omega⟩
    have hw_mem : v j₁ last₁ ∈ W j₂ := hWeq ▸ Submodule.subset_span ⟨last₁, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_mem
    have hcoord_r := congrArg
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨last₂.1 + 1, by omega⟩) hc
    rw [euclideanSpace_sum_smul_apply] at hcoord_r
    have hrhs_r : (∑ i : Fin (r j₂), c i * v j₂ i ⟨last₂.1 + 1, by omega⟩) = c last₂ := by
      simp [hv_coord j₂ last₂]
    have hlhs_r : v j₁ last₁ ⟨last₂.1 + 1, by omega⟩ = 1 := by
      have hsub : (⟨last₂.1 + 1, by omega⟩ : Fin n) = ⟨last₁.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [last₁, last₂]; omega)
      rw [hsub, hv_coord j₁ last₁ last₁]
      simp
    have hc_last : c last₂ = 1 := by linarith
    have hcoord_r1 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨r j₂ + 1, hrb2.2⟩) hc
    rw [euclideanSpace_sum_smul_apply] at hcoord_r1
    have hterm_r1 : ∀ t' : Fin (r j₂),
        v j₂ t' ⟨r j₂ + 1, hrb2.2⟩ = if t' = last₂ then (j₂.1 : ℝ) + 1 else 0 := fun t' ↦ by
      by_cases ht' : t' = last₂
      · subst ht'
        have hnot : ¬ last₂.1 < r j₂ - 1 := by dsimp [last₂]; omega
        simp [v, hnot, e]
      · have hlt : t'.1 < r j₂ - 1 := by
          have ht2 := t'.2
          have hne_val : t'.1 ≠ r j₂ - 1 := fun h ↦ ht' (Fin.ext h)
          omega
        simp [v, hlt, ht', e]
        omega
    have hrhs_r1 : (∑ i : Fin (r j₂), c i * v j₂ i ⟨r j₂ + 1, hrb2.2⟩) = (j₂.1 : ℝ) + 1 := by
      simp [hterm_r1, hc_last]
    have hlhs_r1 : v j₁ last₁ ⟨r j₂ + 1, hrb2.2⟩ = (j₁.1 : ℝ) + 1 := by
      have hnot : ¬ last₁.1 < r j₁ - 1 := by dsimp [last₁]; omega
      have heq_idx : r j₂ + 1 = r j₁ + 1 := by omega
      simp [v, hnot, e, heq_idx]
    have hj_nat : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast hj_nat)
  let H : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun j ↦ (W j)ᗮ
  have hH_orth : ∀ j : Fin k, (H j)ᗮ = W j := fun j ↦ (W j).orthogonal_orthogonal
  have hH_inj : Function.Injective H := fun j₁ j₂ heq ↦
    hW_inj (by rw [← hH_orth j₁, ← hH_orth j₂, heq])
  have hH_dim : ∀ j : Fin k, Module.finrank ℝ (H j) = d j := fun j ↦ by
    have hsum := (W j).finrank_add_finrank_orthogonal
    rw [hW_dim j, finrank_euclideanSpace_fin] at hsum
    have := hd j; change Module.finrank ℝ (W j)ᗮ = d j; dsimp only [r] at hsum; omega
  have hnot1 : ¬ ((⨆ j : Fin k, (H j)ᗮ) = ⊤ ∧ ¬ HasOrthogonalPartition (fun j ↦ (H j)ᗮ)) := by
    rintro ⟨htop, _⟩
    have hle : (⨆ j : Fin k, (H j)ᗮ) ≤ P := iSup_le fun j ↦ (hH_orth j).symm ▸ hv_le_P j
    rw [htop] at hle
    have hzero : ⟪e ⟨0, by omega⟩, e ⟨0, by omega⟩⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle Submodule.mem_top)
    simp [e] at hzero
  have htfae := thm_rotational_symmetry (by omega : 2 ≤ n) H
    (fun j ↦ by rw [hH_dim j]; have hj := hd j; exact ⟨by omega, hj.2⟩)
  exact ⟨H, hH_inj, hH_dim, hnot1,
    fun h2 ↦ hnot1 ((htfae.out 2 1).mp h2),
    fun h3 ↦ hnot1 ((htfae.out 3 1).mp h3),
    fun h4 ↦ hnot1 ((htfae.out 4 1).mp h4)⟩

end Corollaries

/-! ### Regular Tetrahedron Example (Section 5) -/

section RegularTetrahedron

private noncomputable def tetVec (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![a, b, c]

private lemma norm_sq_tetVec (a b c : ℝ) :
    ‖tetVec a b c‖ ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) / 3 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [tetVec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private lemma tetVec_mem_sphere {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 3) :
    tetVec a b c ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_tetVec, h]
  norm_num

private lemma dist_tetVec_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 = 8) :
    dist (tetVec a₁ b₁ c₁) (tetVec a₂ b₂ c₂) = 2 * Real.sqrt (2 / 3) := by
  have hsub : tetVec a₁ b₁ c₁ - tetVec a₂ b₂ c₂ = tetVec (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
    ext i; fin_cases i <;> simp [tetVec] <;> ring
  rw [dist_eq_norm, hsub]
  have hsq : ‖tetVec (a₁ - a₂) (b₁ - b₂) (c₁ - c₂)‖ ^ 2 = (2 * Real.sqrt (2 / 3)) ^ 2 := by
    rw [norm_sq_tetVec, h, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma reflection_single_apply (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (ℝ ∙ EuclideanSpace.single j (1 : ℝ)).reflection x =
      (2 * x j) • EuclideanSpace.single j (1 : ℝ) - x := by
  let ej : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j (1 : ℝ)
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have hproj : (ℝ ∙ ej).starProjection x = x j • ej := by
    refine (ℝ ∙ ej).eq_starProjection_of_mem_orthogonal'
      (v := x j • ej) (z := x - x j • ej)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ej)) ?_ (by abel)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hej_norm, one_pow, mul_one]
    simp [ej, EuclideanSpace.inner_single_left]
  rw [Submodule.reflection_apply, hproj]
  module

/-- Vertices of a regular tetrahedron inscribed in `S²` are invariant under reflection in each of
the three lines through midpoints of opposite pairs of edges, but not under reflection in any of
their orthogonal complement planes. -/
theorem regular_tetrahedron_edge_midpoint_reflections :
    ∃ (E : Set (EuclideanSpace ℝ (Fin 3)))
      (H : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      Function.Injective H ∧
      E ⊆ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      E.ncard = 4 ∧
      (∀ u ∈ E, ∀ v ∈ E, u ≠ v → dist u v = 2 * Real.sqrt (2 / 3)) ∧
      (∀ j : Fin 3, Module.finrank ℝ (H j) = 1) ∧
      (∀ j : Fin 3, ∃ a b c d : EuclideanSpace ℝ (Fin 3),
        E = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        (2 : ℝ)⁻¹ • (a + b) ∈ H j ∧ (2 : ℝ)⁻¹ • (c + d) ∈ H j) ∧
      (∀ j : Fin 3, (H j).reflection '' E = E) ∧
      (∀ j : Fin 3, (H j)ᗮ.reflection '' E ≠ E) := by
  let v₀ := tetVec 1 1 1
  let v₁ := tetVec 1 (-1) (-1)
  let v₂ := tetVec (-1) 1 (-1)
  let v₃ := tetVec (-1) (-1) 1
  let E : Set (EuclideanSpace ℝ (Fin 3)) := {v₀, v₁, v₂, v₃}
  let H : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun j ↦ ℝ ∙ EuclideanSpace.single j (1 : ℝ)
  have hsqrt_pos : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hne01 : v₀ ≠ v₁ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h; simp [v₀, v₁, tetVec] at this
    nlinarith
  have hne02 : v₀ ≠ v₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; simp [v₀, v₂, tetVec] at this
    nlinarith
  have hne03 : v₀ ≠ v₃ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; simp [v₀, v₃, tetVec] at this
    nlinarith
  have hne12 : v₁ ≠ v₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; simp [v₁, v₂, tetVec] at this
    nlinarith
  have hne13 : v₁ ≠ v₃ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; simp [v₁, v₃, tetVec] at this
    nlinarith
  have hne23 : v₂ ≠ v₃ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h; simp [v₂, v₃, tetVec] at this
    nlinarith
  have hE_sp : E ⊆ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl <;> exact tetVec_mem_sphere (by norm_num)
  have hE_card : E.ncard = 4 := by
    dsimp only [E]
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02, hne03]),
      Set.ncard_insert_of_notMem (by simp [hne12, hne13]),
      Set.ncard_insert_of_notMem (by simp [hne23]), Set.ncard_singleton]
  have hE_dist : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → dist u v = 2 * Real.sqrt (2 / 3) := by
    intro u hu v hv huv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first | exact (huv rfl).elim | exact dist_tetVec_eq (by norm_num)
  have hH_dim : ∀ j : Fin 3, Module.finrank ℝ (H j) = 1 := fun j ↦
    finrank_span_singleton (by simp)
  have hmid : ∀ j : Fin 3, ∃ a b c d : EuclideanSpace ℝ (Fin 3),
      E = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (2 : ℝ)⁻¹ • (a + b) ∈ H j ∧ (2 : ℝ)⁻¹ • (c + d) ∈ H j := by
    intro j
    fin_cases j
    · refine ⟨v₀, v₁, v₂, v₃, rfl, hne01, hne02, hne03, hne12, hne13, hne23,
        Submodule.mem_span_singleton.mpr ⟨(Real.sqrt 3)⁻¹,
          by ext i; fin_cases i <;> simp [v₀, v₁, tetVec]; ring⟩,
        Submodule.mem_span_singleton.mpr ⟨-(Real.sqrt 3)⁻¹,
          by ext i; fin_cases i <;> simp [v₂, v₃, tetVec]; ring⟩⟩
    · refine ⟨v₀, v₂, v₁, v₃, by ext x; simp [E]; tauto, hne02, hne01, hne03, hne12.symm, hne23,
        hne13,
        Submodule.mem_span_singleton.mpr ⟨(Real.sqrt 3)⁻¹,
          by ext i; fin_cases i <;> simp [v₀, v₂, tetVec]; ring⟩,
        Submodule.mem_span_singleton.mpr ⟨-(Real.sqrt 3)⁻¹,
          by ext i; fin_cases i <;> simp [v₁, v₃, tetVec]; ring⟩⟩
    · refine ⟨v₀, v₃, v₁, v₂, by ext x; simp [E]; tauto, hne03, hne01, hne02, hne13.symm,
        hne23.symm, hne12,
        Submodule.mem_span_singleton.mpr ⟨(Real.sqrt 3)⁻¹,
          by ext i; fin_cases i <;> simp [v₀, v₃, tetVec]; ring⟩,
        Submodule.mem_span_singleton.mpr ⟨-(Real.sqrt 3)⁻¹,
          by ext i; fin_cases i <;> simp [v₁, v₂, tetVec]; ring⟩⟩
  have href_eq : ∀ (j : Fin 3) (a b c : ℝ),
      (H j).reflection (tetVec a b c) =
        match j with
        | 0 => tetVec a (-b) (-c)
        | 1 => tetVec (-a) b (-c)
        | 2 => tetVec (-a) (-b) c := by
    intro j a b c
    dsimp only [H]
    rw [reflection_single_apply]
    fin_cases j <;> (ext i; fin_cases i <;> simp [tetVec]; ring)
  have hH_refl : ∀ j : Fin 3, (H j).reflection '' E = E := fun j ↦
    reflection_image_eq_of_mapsTo fun x hx ↦ by
      fin_cases j <;> rcases hx with rfl | rfl | rfl | rfl <;>
        simp only [E, v₀, v₁, v₂, v₃, href_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          neg_neg] <;> tauto
  have hH_orth_refl : ∀ j : Fin 3, (H j)ᗮ.reflection '' E ≠ E := by
    intro j heq
    have hv0_img : -v₀ ∈ (H j)ᗮ.reflection '' E := by
      refine ⟨(H j).reflection v₀, (hH_refl j) ▸ ⟨v₀, by simp [E], rfl⟩, ?_⟩
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_reflection]
    rw [heq] at hv0_img
    simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff] at hv0_img
    rcases hv0_img with h | h | h | h
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; simp [v₀, tetVec] at this
      nlinarith
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; simp [v₀, v₁, tetVec] at this
      nlinarith
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h; simp [v₀, v₂, tetVec] at this
      nlinarith
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; simp [v₀, v₃, tetVec] at this
      nlinarith
  have hH_inj : Function.Injective H := by
    intro i j hij
    by_contra hne
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ H j :=
      hij ▸ Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) hc
    simp [hne] at hcoord
  exact ⟨E, H, hH_inj, hE_sp, hE_card, hE_dist, hH_dim, hmid, hH_refl, hH_orth_refl⟩

/-- Any four-element vertex set has exactly three unordered partitions into pairs of disjoint
opposite edges. -/
theorem regular_tetrahedron_three_opposite_edge_axes {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : S.card = 4) :
    (((S.powersetCard 2).powersetCard 2).filter fun P ↦
      P.biUnion id = S ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B).card = 3 := by
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
  let f : Fin 4 ↪ α := ⟨fun i ↦ (e i : α), fun i j hij ↦ e.injective (Subtype.ext hij)⟩
  have hmapS : Finset.univ.map f = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, ?_⟩⟩
    change (e (e.symm ⟨x, hx⟩) : α) = x
    rw [e.apply_symm_apply]
  let g : Finset (Fin 4) ↪ Finset α := (Finset.mapEmbedding f).toEmbedding
  let T₄ : Finset (Finset (Finset (Fin 4))) :=
    ((Finset.univ.powersetCard 2).powersetCard 2).filter fun P ↦
      P.biUnion id = Finset.univ ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  have hT₄_card : T₄.card = 3 := by decide
  rw [← hT₄_card]
  symm
  refine Finset.card_bij (fun P _ ↦ P.map g) ?_ ?_ ?_
  · intro P hP
    simp only [T₄, Finset.mem_filter, Finset.mem_powersetCard] at hP ⊢
    rcases hP with ⟨⟨hP_sub, hP_card⟩, hP_union, hP_disj⟩
    refine ⟨⟨?_, by rw [Finset.card_map, hP_card]⟩, ?_, ?_⟩
    · intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      have hA' := Finset.mem_powersetCard.mp (hP_sub hA)
      rw [Finset.mem_powersetCard]
      exact ⟨hmapS ▸ Finset.map_subset_map.mpr hA'.1, by simpa [g] using hA'.2⟩
    · rw [← hmapS, ← hP_union]
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_map, g, RelEmbedding.coe_toEmbedding,
        Finset.mapEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hx⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact ⟨i, ⟨A, hA, hi⟩, rfl⟩
      · rintro ⟨i, ⟨A, hA, hi⟩, rfl⟩
        exact ⟨A.map f, ⟨A, hA, rfl⟩, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
    · intro B₁ hB₁ B₂ hB₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_map.mp hB₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_map.mp hB₂
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨i₂, hi₂, h12⟩ := Finset.mem_map.mp hx2
      exact Finset.disjoint_left.mp (hP_disj A₁ hA₁ A₂ hA₂ fun heq ↦ hne (heq ▸ rfl))
        hi₁ (f.injective h12 ▸ hi₂)
  · intro P₁ _ P₂ _ heq
    exact (Finset.mapEmbedding g).injective heq
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hQ
    rcases hQ with ⟨⟨hQ_sub, hQ_card⟩, hQ_union, hQ_disj⟩
    let pre : Finset α → Finset (Fin 4) := fun B ↦ Finset.univ.filter fun i ↦ f i ∈ B
    have hpre_map : ∀ B ∈ Q, g (pre B) = B := fun B hB ↦ by
      have hB_sub : B ⊆ S := (Finset.mem_powersetCard.mp (hQ_sub hB)).1
      ext x
      simp only [g, pre, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hmapS.symm ▸ hB_sub hx)
        exact ⟨i, hx, rfl⟩
    let P : Finset (Finset (Fin 4)) := Q.image pre
    have hP_map : P.map g = Q := by
      ext B
      simp only [P, Finset.mem_map, Finset.mem_image]
      exact ⟨by rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩; rwa [hpre_map B' hB'],
        fun hB ↦ ⟨pre B, ⟨B, hB, rfl⟩, hpre_map B hB⟩⟩
    refine ⟨P, ?_, hP_map⟩
    simp only [T₄, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun A hA ↦ ?_, ?_⟩, ?_, ?_⟩
    · have hAg : g A ∈ Q := hP_map ▸ Finset.mem_map.mpr ⟨A, hA, rfl⟩
      have hAg' := Finset.mem_powersetCard.mp (hQ_sub hAg)
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ A, by simpa [g] using hAg'.2⟩
    · have hcard := congrArg Finset.card hP_map
      rwa [Finset.card_map, hQ_card] at hcard
    · ext i
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      have hfi : f i ∈ S := hmapS ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      obtain ⟨B, hBQ, hfiB⟩ := Finset.mem_biUnion.mp (hQ_union.symm ▸ hfi)
      obtain ⟨A, hAP, rfl⟩ := Finset.mem_map.mp (hP_map.symm ▸ hBQ)
      obtain ⟨j, hjA, hji⟩ := Finset.mem_map.mp hfiB
      exact ⟨A, hAP, f.injective hji ▸ hjA⟩
    · intro A₁ hA₁ A₂ hA₂ hne
      have h1 : g A₁ ∈ Q := hP_map ▸ Finset.mem_map.mpr ⟨A₁, hA₁, rfl⟩
      have h2 : g A₂ ∈ Q := hP_map ▸ Finset.mem_map.mpr ⟨A₂, hA₂, rfl⟩
      refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
      exact Finset.disjoint_left.mp (hQ_disj _ h1 _ h2 fun heq ↦ hne (g.injective heq))
        (Finset.mem_map.mpr ⟨i, hi1, rfl⟩) (Finset.mem_map.mpr ⟨i, hi2, rfl⟩)

end RegularTetrahedron

end Papers.arxiv_2202_04004
