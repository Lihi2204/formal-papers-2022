module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.Defs
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.LocallyConvex.Separation

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Proper Hyperplane Separation for Convex Sets

Rockafellar's proper hyperplane separation theorems for nonempty convex sets in finite-dimensional
real normed spaces, formalized in `Papers.arxiv_2206_00618`:

- `exists_hyperplaneProperlySeparates_iff_disjoint_intrinsicInterior`: characterization of proper
  separation by disjointness of relative (intrinsic) interiors.
- `affineSpan_eq_top_iff_nonempty_interior`: equivalence between full affine span and nonempty
  topological interior for nonempty convex sets in finite dimensions.
- `exists_hyperplaneProperlySeparates_iff_disjoint_interior` and
  `exists_hyperplaneProperlySeparates_iff_disjoint_interior_of_affineSpan_eq_top`: full-dimensional
  characterizations of proper separation via disjointness of topological interiors.
- `exists_properSeparation_intrinsicInterior_witness` and
  `exists_properSeparation_interior_witness`: non-degenerate concrete witnesses in `Fin 3 → ℝ`.

## Source correspondence

`BednarczukBruccola.tex` (`arXiv:2206.00618v1`), Section 2:
- `\label{convexsept}` (Theorem 4):
  `exists_hyperplaneProperlySeparates_iff_disjoint_intrinsicInterior`.
- `\label{convexsepth}` (Theorem 5): `exists_hyperplaneProperlySeparates_iff_disjoint_interior`,
  `exists_hyperplaneProperlySeparates_iff_disjoint_interior_of_affineSpan_eq_top`.
-/

public section

namespace Papers.arxiv_2206_00618

noncomputable section

open Filter Set Topology
open scoped Pointwise

section SeparationFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- If `z ∈ intrinsicInterior ℝ C`, then for every `x ∈ C` there exists `ε > 0` such that
`z - ε • (x - z) ∈ C`. -/
private lemma exists_pos_sub_smul_mem_of_mem_intrinsicInterior {C : Set E} {z x : E}
    (hz : z ∈ intrinsicInterior ℝ C) (hx : x ∈ C) :
    ∃ ε : ℝ, 0 < ε ∧ z - ε • (x - z) ∈ C := by
  obtain ⟨⟨z', hz'_span⟩, hz'_int, rfl⟩ := mem_intrinsicInterior.mp hz
  have hx_span : x ∈ affineSpan ℝ C := subset_affineSpan ℝ C hx
  let v : (affineSpan ℝ C).direction :=
    ⟨x -ᵥ z', AffineSubspace.vsub_mem_direction hx_span hz'_span⟩
  let f : ℝ → affineSpan ℝ C := fun t ↦
    ⟨z' - t • (x - z'), by
      have hmem : (-t) • (v : E) +ᵥ z' ∈ affineSpan ℝ C :=
        AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ v.2) hz'_span
      simpa [v, vsub_eq_sub, vadd_eq_add, neg_smul, sub_eq_add_neg, add_comm] using hmem⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have hf0 : f 0 = ⟨z', hz'_span⟩ := by ext; simp [f]
  have hmem0 : (0 : ℝ) ∈ f ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := by
    simpa [hf0] using hz'_int
  have hopen : IsOpen (f ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C))) :=
    isOpen_interior.preimage hf_cont
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  refine ⟨ε / 2, half_pos hε_pos, ?_⟩
  have hsub : f (ε / 2) ∈ interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) :=
    hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
      linarith)
  have hmem_pre : f (ε / 2) ∈ ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := interior_subset hsub
  exact hmem_pre

/-- **Proper convex separation theorem via relative interiors**: for nonempty convex sets
`C₁, C₂` in a finite-dimensional real normed space `E`, there exists a hyperplane properly
separating `C₁` and `C₂` if and only if `intrinsicInterior ℝ C₁` and `intrinsicInterior ℝ C₂` are
disjoint. -/
theorem exists_hyperplaneProperlySeparates_iff_disjoint_intrinsicInterior
    {C₁ C₂ : Set E} (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) :
    (∃ (ℓ : E →ₗ[ℝ] ℝ) (α : ℝ), HyperplaneProperlySeparates C₁ C₂ ℓ α) ↔
      Disjoint (intrinsicInterior ℝ C₁) (intrinsicInterior ℝ C₂) := by
  constructor
  · rintro ⟨ℓ, α, ⟨_, h₁, h₂⟩, hprop⟩
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hz_eq : ℓ z = α :=
      le_antisymm (h₁ z (intrinsicInterior_subset hz₁)) (h₂ z (intrinsicInterior_subset hz₂))
    apply hprop
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨ε, hε, hmem⟩ := exists_pos_sub_smul_mem_of_mem_intrinsicInterior hz₁ hx
      have hle₁ : ℓ x ≤ α := h₁ x hx
      have hle₂ : ℓ (z - ε • (x - z)) ≤ α := h₁ _ hmem
      simp only [map_sub, map_smul, smul_eq_mul, hz_eq] at hle₂
      nlinarith
    · obtain ⟨ε, hε, hmem⟩ := exists_pos_sub_smul_mem_of_mem_intrinsicInterior hz₂ hy
      have hge₁ : α ≤ ℓ y := h₂ y hy
      have hge₂ : α ≤ ℓ (z - ε • (y - z)) := h₂ _ hmem
      simp only [map_sub, map_smul, smul_eq_mul, hz_eq] at hge₂
      nlinarith
  · intro hdisj
    let K : Set E := C₁ - C₂
    have hK_conv : Convex ℝ K := hC₁.sub hC₂
    have hK_ne : K.Nonempty := hne₁.sub hne₂
    have h0_not_ri : (0 : E) ∉ intrinsicInterior ℝ K := by
      intro h0
      obtain ⟨a, ha⟩ := hne₁.intrinsicInterior hC₁
      obtain ⟨b, hb⟩ := hne₂.intrinsicInterior hC₂
      have hab_mem : a - b ∈ K :=
        Set.sub_mem_sub (intrinsicInterior_subset ha) (intrinsicInterior_subset hb)
      obtain ⟨ε, hε, hmem⟩ := exists_pos_sub_smul_mem_of_mem_intrinsicInterior h0 hab_mem
      simp only [zero_sub, sub_zero] at hmem
      rcases Set.mem_sub.mp hmem with ⟨c₁, hc₁, c₂, hc₂, hc_eq⟩
      let t : ℝ := ε / (1 + ε)
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < 1 := by
        dsimp [t]; rw [div_lt_one (by positivity)]; linarith
      have h1sub : 1 - t = 1 / (1 + ε) := by
        dsimp [t]; field_simp [show (1 : ℝ) + ε ≠ 0 by positivity]; ring
      let w : E := t • a + (1 - t) • c₁
      have hw_eq : w = t • b + (1 - t) • c₂ := by
        have hdiff : w - (t • b + (1 - t) • c₂) = 0 := by
          calc w - (t • b + (1 - t) • c₂)
              = (1 - t) • (c₁ - c₂) + t • (a - b) := by
                  simp only [w, smul_sub]; abel
            _ = (1 / (1 + ε)) • (-(ε • (a - b))) + (ε / (1 + ε)) • (a - b) := by
                  rw [h1sub, hc_eq]
            _ = (-(ε / (1 + ε)) + ε / (1 + ε)) • (a - b) := by
                  rw [smul_neg, ← neg_smul, smul_smul, ← add_smul]; ring_nf
            _ = 0 := by simp
        exact sub_eq_zero.mp hdiff
      have hw₁ : w ∈ intrinsicInterior ℝ C₁ := by
        have hseg : w ∈ openSegment ℝ a c₁ := ⟨t, 1 - t, ht_pos, by linarith, by ring, rfl⟩
        exact hC₁.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          ha (subset_intrinsicClosure hc₁) hseg
      have hw₂ : w ∈ intrinsicInterior ℝ C₂ := by
        have hseg : w ∈ openSegment ℝ b c₂ := ⟨t, 1 - t, ht_pos, by linarith, by ring, hw_eq.symm⟩
        exact hC₂.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hb (subset_intrinsicClosure hc₂) hseg
      exact Set.disjoint_left.mp hdisj hw₁ hw₂
    by_cases h0_span : (0 : E) ∈ affineSpan ℝ K
    · let W : Submodule ℝ E := (affineSpan ℝ K).direction
      have hW_iff : ∀ x : E, x ∈ W ↔ x ∈ affineSpan ℝ K := fun x ↦ by
        constructor
        · intro hx
          have := AffineSubspace.vadd_mem_of_mem_direction hx h0_span
          simpa [vadd_eq_add] using this
        · intro hx
          have := AffineSubspace.vsub_mem_direction hx h0_span
          simpa [vsub_eq_sub] using this
      let S : Set W := ((↑) : W → E) ⁻¹' K
      have hS_conv : Convex ℝ S := hK_conv.linear_preimage W.subtype
      let e : affineSpan ℝ K ≃ₜ W :=
        { toFun := fun p ↦ ⟨p.1, (hW_iff p.1).mpr p.2⟩
          invFun := fun p ↦ ⟨p.1, (hW_iff p.1).mp p.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := continuous_subtype_val.subtype_mk _
          continuous_invFun := continuous_subtype_val.subtype_mk _ }
      have hS_int_ne : (interior S).Nonempty := by
        obtain ⟨x, hx⟩ := hK_ne.intrinsicInterior hK_conv
        obtain ⟨⟨y, hy_span⟩, hy_int, _⟩ := mem_intrinsicInterior.mp hx
        refine ⟨e ⟨y, hy_span⟩, ?_⟩
        have hpre : e ⁻¹' S = ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := rfl
        have hmem : ⟨y, hy_span⟩ ∈ e ⁻¹' interior S := by
          rw [e.preimage_interior, hpre]; exact hy_int
        exact hmem
      have h0_not_int : (0 : W) ∉ interior S := by
        intro h0_int
        apply h0_not_ri
        refine mem_intrinsicInterior.mpr ⟨e.symm 0, ?_, rfl⟩
        have hpre : e.symm ⁻¹' ((↑) ⁻¹' K : Set (affineSpan ℝ K)) = S := rfl
        have hmem : (0 : W) ∈ e.symm ⁻¹' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := by
          rw [e.symm.preimage_interior, hpre]; exact h0_int
        exact hmem
      obtain ⟨fW, hfW_ne, hfW_le⟩ :=
        geometric_hahn_banach_of_nonempty_interior_point hS_conv h0_not_int hS_int_ne
      obtain ⟨ℓ, hℓ_ext⟩ := fW.toLinearMap.exists_extend
      have hℓ_W : ∀ w : W, ℓ (w : E) = fW w := fun w ↦ by
        have := LinearMap.congr_fun hℓ_ext w
        simpa using this
      have hℓ_K : ∀ z ∈ K, ℓ z ≤ 0 := fun z hz ↦ by
        have hzW : z ∈ W := (hW_iff z).mpr (subset_affineSpan ℝ K hz)
        have := hfW_le ⟨z, hzW⟩ hz
        simpa [hℓ_W ⟨z, hzW⟩] using this
      have hℓ_le : ∀ x ∈ C₁, ∀ y ∈ C₂, ℓ x ≤ ℓ y := fun x hx y hy ↦ by
        have := hℓ_K (x - y) (Set.sub_mem_sub hx hy)
        rw [map_sub] at this
        linarith
      let α : ℝ := sSup (ℓ '' C₁)
      have hbdd : BddAbove (ℓ '' C₁) := by
        obtain ⟨y₀, hy₀⟩ := hne₂
        exact ⟨ℓ y₀, forall_mem_image.mpr fun x hx ↦ hℓ_le x hx y₀ hy₀⟩
      have hℓ_ne : ℓ ≠ 0 := by
        intro h0
        apply hfW_ne
        ext w
        have := hℓ_W w
        simp [h0] at this
        exact this.symm
      refine ⟨ℓ, α, ⟨hℓ_ne, fun x hx ↦ le_csSup hbdd (mem_image_of_mem _ hx),
        fun y hy ↦ csSup_le (Set.Nonempty.image ℓ hne₁)
          (forall_mem_image.mpr fun x hx ↦ hℓ_le x hx y hy)⟩, ?_⟩
      rintro ⟨h1, h2⟩
      have hK_zero : ∀ z ∈ K, ℓ z = 0 := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [map_sub, h1 x hx, h2 y hy, sub_self]
      have hW_zero : ∀ w : W, fW w = 0 := fun w ↦ by
        have hw_span : (w : E) ∈ affineSpan ℝ K := (hW_iff w.1).mp w.2
        have hker : K ⊆ (LinearMap.ker ℓ : Set E) := fun z hz ↦ hK_zero z hz
        have hspan_le : affineSpan ℝ K ≤ (LinearMap.ker ℓ).toAffineSubspace :=
          affineSpan_le.mpr hker
        have : (w : E) ∈ LinearMap.ker ℓ := hspan_le hw_span
        rw [← hℓ_W w]
        exact this
      apply hfW_ne
      ext w
      exact hW_zero w
    · have hclosed : IsClosed (affineSpan ℝ K : Set E) :=
        (affineSpan ℝ K).isClosed_of_finiteDimensional
      obtain ⟨f, u, hf_lt, hf_gt⟩ :=
        geometric_hahn_banach_point_closed (affineSpan ℝ K).convex hclosed h0_span
      have h0_lt : ∀ z ∈ K, 0 < f z := fun z hz ↦ by
        have h0 : f 0 < u := hf_lt
        have hz' : u < f z := hf_gt z (subset_affineSpan ℝ K hz)
        simp only [map_zero] at h0
        linarith
      let ℓ : E →ₗ[ℝ] ℝ := (-f).toLinearMap
      have hℓ_lt : ∀ x ∈ C₁, ∀ y ∈ C₂, ℓ x < ℓ y := fun x hx y hy ↦ by
        have := h0_lt (x - y) (Set.sub_mem_sub hx hy)
        change -f x < -f y
        rw [map_sub] at this
        linarith
      let α : ℝ := sSup (ℓ '' C₁)
      have hbdd : BddAbove (ℓ '' C₁) := by
        obtain ⟨y₀, hy₀⟩ := hne₂
        exact ⟨ℓ y₀, forall_mem_image.mpr fun x hx ↦ le_of_lt (hℓ_lt x hx y₀ hy₀)⟩
      obtain ⟨x₀, hx₀⟩ := hne₁
      obtain ⟨y₀, hy₀⟩ := hne₂
      have hℓ_ne : ℓ ≠ 0 := by
        intro h0
        have := hℓ_lt x₀ hx₀ y₀ hy₀
        simp [h0] at this
      refine ⟨ℓ, α, ⟨hℓ_ne, fun x hx ↦ le_csSup hbdd (mem_image_of_mem _ hx),
        fun y hy ↦ csSup_le ⟨ℓ x₀, mem_image_of_mem ℓ hx₀⟩
          (forall_mem_image.mpr fun x hx ↦ le_of_lt (hℓ_lt x hx y hy))⟩, ?_⟩
      rintro ⟨h1, h2⟩
      have := hℓ_lt x₀ hx₀ y₀ hy₀
      linarith [h1 x₀ hx₀, h2 y₀ hy₀]

omit [FiniteDimensional ℝ E] in
/-- A set with nonempty interior has full affine span `⊤`. -/
private lemma affineSpan_eq_top_of_nonempty_interior {C : Set E}
    (hint : (interior C).Nonempty) :
    affineSpan ℝ C = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  rw [eq_top_iff]
  intro y _
  by_cases hy : y = x₀
  · exact hy ▸ subset_affineSpan ℝ C (interior_subset hx₀)
  · have hnorm : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    let t : ℝ := (ε / 2) / ‖y - x₀‖
    have ht_pos : 0 < t := by positivity
    let z : E := x₀ + t • (y - x₀)
    have hz_mem : z ∈ C := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z - x₀ = t • (y - x₀) := by simp [z]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      dsimp [t]
      rw [div_mul_cancel₀ _ (ne_of_gt hnorm)]
      linarith))
    have hz_span : z ∈ affineSpan ℝ C := subset_affineSpan ℝ C hz_mem
    have hx₀_span : x₀ ∈ affineSpan ℝ C := subset_affineSpan ℝ C (interior_subset hx₀)
    have hdir : z -ᵥ x₀ ∈ (affineSpan ℝ C).direction :=
      AffineSubspace.vsub_mem_direction hz_span hx₀_span
    have hy_dir : y -ᵥ x₀ ∈ (affineSpan ℝ C).direction := by
      have h1 : t⁻¹ • (z -ᵥ x₀) = y -ᵥ x₀ := by
        simp only [vsub_eq_sub, z, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
      rw [← h1]
      exact Submodule.smul_mem _ _ hdir
    have := AffineSubspace.vadd_mem_of_mem_direction hy_dir hx₀_span
    simpa [vsub_eq_sub, vadd_eq_add] using this

omit [FiniteDimensional ℝ E] in
/-- When `affineSpan ℝ C = ⊤`, the intrinsic interior of `C` equals its topological interior. -/
private lemma intrinsicInterior_eq_interior_of_affineSpan_eq_top {C : Set E}
    (hspan : affineSpan ℝ C = ⊤) :
    intrinsicInterior ℝ C = interior C := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨⟨y, hy_span⟩, hy_int, rfl⟩ := mem_intrinsicInterior.mp hx
    let e : E ≃ₜ affineSpan ℝ C :=
      { toFun := fun p ↦ ⟨p, hspan.symm ▸ trivial⟩
        invFun := fun p ↦ p.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
    have hpre : e ⁻¹' ((↑) ⁻¹' C : Set (affineSpan ℝ C)) = C := rfl
    have hmem : y ∈ e ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := hy_int
    rw [e.preimage_interior, hpre] at hmem
    exact hmem
  · exact interior_subset_intrinsicInterior

omit [FiniteDimensional ℝ E] in
/-- For a set with nonempty interior, its intrinsic interior coincides with its topological
interior. -/
private lemma intrinsicInterior_eq_interior_of_nonempty {C : Set E}
    (hint : (interior C).Nonempty) :
    intrinsicInterior ℝ C = interior C :=
  intrinsicInterior_eq_interior_of_affineSpan_eq_top
    (affineSpan_eq_top_of_nonempty_interior hint)

/-- In a finite-dimensional real normed space, a nonempty convex set has full affine span `⊤` if
and only if its topological interior is nonempty. -/
theorem affineSpan_eq_top_iff_nonempty_interior
    {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) :
    affineSpan ℝ C = ⊤ ↔ (interior C).Nonempty := by
  constructor
  · intro hspan
    obtain ⟨x, hx⟩ := hne.intrinsicInterior hC
    rw [intrinsicInterior_eq_interior_of_affineSpan_eq_top hspan] at hx
    exact ⟨x, hx⟩
  · exact affineSpan_eq_top_of_nonempty_interior

/-- **Proper convex separation theorem for full-dimensional convex sets**:
for nonempty convex sets `C₁, C₂` in a finite-dimensional real normed space `E` with nonempty
topological interiors, there exists a hyperplane properly separating `C₁` and `C₂` if and only if
`interior C₁` and `interior C₂` are disjoint. -/
theorem exists_hyperplaneProperlySeparates_iff_disjoint_interior
    {C₁ C₂ : Set E} (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    (hint₁ : (interior C₁).Nonempty) (hint₂ : (interior C₂).Nonempty) :
    (∃ (ℓ : E →ₗ[ℝ] ℝ) (α : ℝ), HyperplaneProperlySeparates C₁ C₂ ℓ α) ↔
      Disjoint (interior C₁) (interior C₂) := by
  have hne₁ : C₁.Nonempty := hint₁.mono interior_subset
  have hne₂ : C₂.Nonempty := hint₂.mono interior_subset
  rw [← intrinsicInterior_eq_interior_of_nonempty hint₁,
    ← intrinsicInterior_eq_interior_of_nonempty hint₂]
  exact exists_hyperplaneProperlySeparates_iff_disjoint_intrinsicInterior hC₁ hC₂ hne₁ hne₂

/-- **Proper convex separation theorem via full affine span**:
for nonempty convex sets `C₁, C₂` in a finite-dimensional real normed space `E` whose affine spans
are both `⊤`, there exists a hyperplane properly separating `C₁` and `C₂` if and only if
`interior C₁` and `interior C₂` are disjoint. -/
theorem exists_hyperplaneProperlySeparates_iff_disjoint_interior_of_affineSpan_eq_top
    {C₁ C₂ : Set E} (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty)
    (hspan₁ : affineSpan ℝ C₁ = ⊤) (hspan₂ : affineSpan ℝ C₂ = ⊤) :
    (∃ (ℓ : E →ₗ[ℝ] ℝ) (α : ℝ), HyperplaneProperlySeparates C₁ C₂ ℓ α) ↔
      Disjoint (interior C₁) (interior C₂) := by
  rw [← intrinsicInterior_eq_interior_of_affineSpan_eq_top hspan₁,
    ← intrinsicInterior_eq_interior_of_affineSpan_eq_top hspan₂]
  exact exists_hyperplaneProperlySeparates_iff_disjoint_intrinsicInterior hC₁ hC₂ hne₁ hne₂

end SeparationFiniteDim

section Witnesses

/-- Non-degenerate witness for proper convex separation via relative interiors in `Fin 3 → ℝ`:
two parallel non-singleton line segments with disjoint intrinsic interiors admit a properly
separating hyperplane. -/
theorem exists_properSeparation_intrinsicInterior_witness :
    ∃ (C₁ C₂ : Set (Fin 3 → ℝ)),
      Convex ℝ C₁ ∧ Convex ℝ C₂ ∧ C₁.Nontrivial ∧ C₂.Nontrivial ∧
      Disjoint (intrinsicInterior ℝ C₁) (intrinsicInterior ℝ C₂) ∧
      ∃ (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (α : ℝ), HyperplaneProperlySeparates C₁ C₂ ℓ α := by
  let p₁ : Fin 3 → ℝ := ![0, 0, 0]
  let q₁ : Fin 3 → ℝ := ![0, 1, 0]
  let p₂ : Fin 3 → ℝ := ![1, 0, 0]
  let q₂ : Fin 3 → ℝ := ![1, 1, 0]
  let C₁ : Set (Fin 3 → ℝ) := segment ℝ p₁ q₁
  let C₂ : Set (Fin 3 → ℝ) := segment ℝ p₂ q₂
  have hC₁ : Convex ℝ C₁ := convex_segment p₁ q₁
  have hC₂ : Convex ℝ C₂ := convex_segment p₂ q₂
  have hnt₁ : C₁.Nontrivial :=
    ⟨p₁, left_mem_segment ℝ p₁ q₁, q₁, right_mem_segment ℝ p₁ q₁, fun h ↦ by
      have h1 := congr_fun h 1
      simp [p₁, q₁] at h1⟩
  have hnt₂ : C₂.Nontrivial :=
    ⟨p₂, left_mem_segment ℝ p₂ q₂, q₂, right_mem_segment ℝ p₂ q₂, fun h ↦ by
      have h1 := congr_fun h 1
      simp [p₂, q₂] at h1⟩
  have hdisj_sets : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨a₁, b₁, _, _, _, rfl⟩ ⟨a₂, b₂, _, _, hab₂, heq⟩
    have h0 := congr_fun heq 0
    simp [p₁, q₁, p₂, q₂] at h0
    linarith
  have hdisj : Disjoint (intrinsicInterior ℝ C₁) (intrinsicInterior ℝ C₂) :=
    hdisj_sets.mono intrinsicInterior_subset intrinsicInterior_subset
  refine ⟨C₁, C₂, hC₁, hC₂, hnt₁, hnt₂, hdisj, ?_⟩
  exact (exists_hyperplaneProperlySeparates_iff_disjoint_intrinsicInterior
    hC₁ hC₂ hnt₁.nonempty hnt₂.nonempty).mpr hdisj

/-- Non-degenerate witness for proper convex separation via topological interiors in `Fin 3 → ℝ`:
the two disjoint open unit balls centered at `![-2, 0, 0]` and `![2, 0, 0]` have nonempty interiors
and admit a properly separating hyperplane. -/
theorem exists_properSeparation_interior_witness :
    let C₁ : Set (Fin 3 → ℝ) := Metric.ball (![-2, 0, 0] : Fin 3 → ℝ) 1
    let C₂ : Set (Fin 3 → ℝ) := Metric.ball (![2, 0, 0] : Fin 3 → ℝ) 1
    (interior C₁).Nonempty ∧ (interior C₂).Nonempty ∧
      ∃ (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (α : ℝ), HyperplaneProperlySeparates C₁ C₂ ℓ α := by
  intro C₁ C₂
  have hC₁ : Convex ℝ C₁ := convex_ball _ _
  have hC₂ : Convex ℝ C₂ := convex_ball _ _
  have hint₁ : (interior C₁).Nonempty := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.nonempty_ball.mpr zero_lt_one
  have hint₂ : (interior C₂).Nonempty := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.nonempty_ball.mpr zero_lt_one
  have hdisj : Disjoint (interior C₁) (interior C₂) := by
    rw [Metric.isOpen_ball.interior_eq, Metric.isOpen_ball.interior_eq, Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_ball] at hx₁ hx₂
    have htri : dist (![-2, 0, 0] : Fin 3 → ℝ) (![2, 0, 0] : Fin 3 → ℝ) < 2 := by
      calc dist (![-2, 0, 0] : Fin 3 → ℝ) (![2, 0, 0] : Fin 3 → ℝ)
          ≤ dist x (![-2, 0, 0] : Fin 3 → ℝ) + dist x (![2, 0, 0] : Fin 3 → ℝ) :=
            dist_triangle_left _ _ _
        _ < 1 + 1 := add_lt_add hx₁ hx₂
        _ = 2 := by norm_num
    have hcoord : (4 : ℝ) ≤ dist (![-2, 0, 0] : Fin 3 → ℝ) (![2, 0, 0] : Fin 3 → ℝ) := by
      have h0 := norm_le_pi_norm ((![-2, 0, 0] : Fin 3 → ℝ) - (![2, 0, 0] : Fin 3 → ℝ)) 0
      rw [dist_eq_norm]
      have hval : ‖((![-2, 0, 0] : Fin 3 → ℝ) - (![2, 0, 0] : Fin 3 → ℝ)) 0‖ = 4 := by
        simp [Matrix.cons_val_zero]
        norm_num
      linarith
    linarith
  refine ⟨hint₁, hint₂, ?_⟩
  exact (exists_hyperplaneProperlySeparates_iff_disjoint_interior
    hC₁ hC₂ hint₁ hint₂).mpr hdisj

end Witnesses

end

end Papers.arxiv_2206_00618
