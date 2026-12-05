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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Symmetry Extension Lemma (`arXiv:2202.04004`)

Proof of the Symmetry Extension Lemma (Lemma 3.7) for Gabriele Bianchi, Richard J. Gardner, and
Paolo Gronchi, *Full rotational symmetry from reflections or rotational symmetries in finitely many
subspaces* (`arXiv:2202.04004`). All results are proved under standard Lean axioms.

## Main declarations

- `extension_lemma`: if `H ⊓ Lᗮ = ⊥` and `dim H < dim L`, then any closed subset
  `S ⊆ sphere 0 1` invariant under `H.reflection` and `orthogonalStabilizer Lᗮ` is invariant under
  `orthogonalStabilizer (H ⊔ L)ᗮ`.
- `extension_lemma_orthogonal`: the companion form replacing `H.reflection` with `Hᗮ.reflection`.

## Source correspondence

- Section 3 (`Reflections9.tex`, lines 351–409): Lemma 3.7 (,
  `\eqref{dimcond0}`, `\eqref{dimcond}`, `\eqref{find_p}`).
-/

public section

namespace Papers.arxiv_2202_04004

open scoped Pointwise RealInnerProductSpace Topology
open Convex Filter Metric Module Submodule

section SymmetryExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Step 1: Subspace identities -/

omit [FiniteDimensional ℝ E] in
private lemma orthogonal_sup_eq_inf_orthogonal (A B : Submodule ℝ E) :
    (A ⊔ B)ᗮ = Aᗮ ⊓ Bᗮ := by
  ext x
  simp only [Submodule.mem_orthogonal, Submodule.mem_inf, Submodule.mem_sup]
  constructor
  · intro hx
    exact ⟨fun a ha ↦ hx a ⟨a, ha, 0, B.zero_mem, add_zero a⟩,
      fun b hb ↦ hx b ⟨0, A.zero_mem, b, hb, zero_add b⟩⟩
  · rintro ⟨hA, hB⟩ _ ⟨a, ha, b, hb, rfl⟩
    rw [inner_add_left, hA a ha, hB b hb, add_zero]

omit [FiniteDimensional ℝ E] in
private lemma orthogonal_bot_eq_top : (⊥ : Submodule ℝ E)ᗮ = ⊤ := by
  ext x
  simp

omit [FiniteDimensional ℝ E] in
private lemma orthogonal_top_eq_bot : (⊤ : Submodule ℝ E)ᗮ = ⊥ := by
  ext x
  simp only [Submodule.mem_orthogonal, Submodule.mem_top, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ inner_self_eq_zero.mp (h x), fun h u ↦ by rw [h, inner_zero_right]⟩

private lemma map_reflection_orthogonal (H L : Submodule ℝ E) :
    L.map Hᗮ.reflection.toLinearMap = L.map H.reflection.toLinearMap := by
  ext y
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-x, L.neg_mem hx, ?_⟩
    change H.reflection (-x) = Hᗮ.reflection x
    rw [map_neg, Submodule.reflection_orthogonal_apply]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-x, L.neg_mem hx, ?_⟩
    change Hᗮ.reflection (-x) = H.reflection x
    rw [Submodule.reflection_orthogonal_apply, map_neg, neg_neg]

private lemma sup_orthogonal_eq_top_of_inf_orthogonal_eq_bot {H L : Submodule ℝ E}
    (hdisj : H ⊓ Lᗮ = ⊥) : Hᗮ ⊔ L = ⊤ := by
  have horth : (Hᗮ ⊔ L)ᗮ = ⊥ := by
    rw [orthogonal_sup_eq_inf_orthogonal, H.orthogonal_orthogonal, hdisj]
  rw [← (Hᗮ ⊔ L).orthogonal_orthogonal, horth, orthogonal_bot_eq_top]

private lemma sup_map_reflection_eq_sup {H L : Submodule ℝ E} (hdisj : H ⊓ Lᗮ = ⊥) :
    L ⊔ L.map H.reflection.toLinearMap = H ⊔ L := by
  apply le_antisymm
  · refine sup_le le_sup_right ?_
    rintro _ ⟨x, hx, rfl⟩
    change H.reflection x ∈ H ⊔ L
    rw [Submodule.reflection_apply]
    exact sub_mem (nsmul_mem (Submodule.mem_sup_left (H.starProjection_apply_mem x)) 2)
      (Submodule.mem_sup_right hx)
  · refine sup_le ?_ le_sup_left
    intro h hh
    have htop : Hᗮ ⊔ L = ⊤ := sup_orthogonal_eq_top_of_inf_orthogonal_eq_bot hdisj
    have hmem : h ∈ Hᗮ ⊔ L := htop.symm ▸ Submodule.mem_top
    obtain ⟨a, ha, x, hx, hax⟩ := Submodule.mem_sup.mp hmem
    have hproj : H.starProjection x = h := by
      have hx_eq : x = h - a := eq_sub_of_add_eq' hax
      rw [hx_eq, map_sub, H.starProjection_eq_self_iff.mpr hh,
        H.starProjection_apply_eq_zero_iff.mpr ha, sub_zero]
    have hdecomp : h = (1 / 2 : ℝ) • x + H.reflection ((1 / 2 : ℝ) • x) := by
      rw [Submodule.reflection_apply, map_smul, hproj]
      module
    rw [hdecomp]
    exact Submodule.add_mem_sup (L.smul_mem _ hx)
      ⟨(1 / 2 : ℝ) • x, L.smul_mem _ hx, rfl⟩

/-! ### Step 2: Stabilizer conjugation and orbit slices -/

omit [FiniteDimensional ℝ E] in
private lemma orthogonal_map_linearIsometryEquiv (L : Submodule ℝ E) (r : E ≃ₗᵢ[ℝ] E) :
    (L.map r.toLinearMap)ᗮ = Lᗮ.map r.toLinearMap := by
  ext y
  simp only [Submodule.mem_orthogonal, Submodule.mem_map]
  constructor
  · intro hy
    refine ⟨r.symm y, ?_, r.apply_symm_apply y⟩
    intro u hu
    have h := hy (r u) ⟨u, hu, rfl⟩
    rw [← r.inner_map_map u (r.symm y), r.apply_symm_apply]
    exact h
  · rintro ⟨z, hz, rfl⟩ _ ⟨u, hu, rfl⟩
    change ⟪r u, r z⟫ = 0
    rw [r.inner_map_map]
    exact hz u hu

omit [FiniteDimensional ℝ E] in
private lemma isGroupInvariantSet_orthogonalStabilizer_map {L : Submodule ℝ E}
    {r : E ≃ₗᵢ[ℝ] E} {S : Set E} (hr : r '' S = S)
    (hS : IsGroupInvariantSet (orthogonalStabilizer Lᗮ) S) :
    IsGroupInvariantSet (orthogonalStabilizer (L.map r.toLinearMap)ᗮ) S := by
  rw [orthogonal_map_linearIsometryEquiv, isGroupInvariantSet_iff]
  intro h hh
  have hg : r⁻¹ * h * r ∈ orthogonalStabilizer Lᗮ := by
    rw [← mem_orthogonalStabilizer_map_iff (K := Lᗮ) r]
    simpa [mul_assoc] using hh
  have hrinv : r.symm '' S = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hr] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      rwa [← hzy, r.symm_apply_apply]
    · intro hx
      exact ⟨r x, hr ▸ Set.mem_image_of_mem r hx, r.symm_apply_apply x⟩
  have heq : h = r * (r⁻¹ * h * r) * r⁻¹ := by group
  rw [heq]
  have hstep : ∀ (a b : E ≃ₗᵢ[ℝ] E) (T : Set E), (a * b) '' T = a '' (b '' T) := by
    intro a b T
    ext x
    simp [Set.mem_image]
  rw [hstep, hstep]
  change r '' ((r⁻¹ * h * r) '' (r.symm '' S)) = S
  rw [hrinv, hS.image_eq hg, hr]

private lemma orthogonal_starProjection_eq_of_mem_slice {M : Submodule ℝ E} {x y : E}
    (hy : y ∈ sphere (0 : E) 1 ∩ ((M : Set E) + {x})) :
    Mᗮ.starProjection y = Mᗮ.starProjection x := by
  obtain ⟨_, m, hm, x', hx', hmx⟩ := hy
  rw [Set.mem_singleton_iff] at hx'
  rw [hx'] at hmx
  have hsub : y - x ∈ M := by
    rw [← hmx]
    simpa using hm
  have hzero : Mᗮ.starProjection (y - x) = 0 := by
    rw [Mᗮ.starProjection_apply_eq_zero_iff, M.orthogonal_orthogonal]
    exact hsub
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

private lemma norm_starProjection_eq_of_mem_slice {M : Submodule ℝ E} {x y : E}
    (hx : x ∈ sphere (0 : E) 1) (hy : y ∈ sphere (0 : E) 1 ∩ ((M : Set E) + {x})) :
    ‖M.starProjection y‖ = ‖M.starProjection x‖ := by
  have hperp : Mᗮ.starProjection y = Mᗮ.starProjection x :=
    orthogonal_starProjection_eq_of_mem_slice hy
  have hx_inner : ⟪M.starProjection x, Mᗮ.starProjection x⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (M.starProjection_apply_mem x)
      (Mᗮ.starProjection_apply_mem x)
  have hy_inner : ⟪M.starProjection y, Mᗮ.starProjection y⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (M.starProjection_apply_mem y)
      (Mᗮ.starProjection_apply_mem y)
  have hx_sq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hx_inner
  have hy_sq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hy_inner
  rw [M.starProjection_add_starProjection_orthogonal x, mem_sphere_zero_iff_norm.mp hx] at hx_sq
  rw [M.starProjection_add_starProjection_orthogonal y, mem_sphere_zero_iff_norm.mp hy.1,
    hperp] at hy_sq
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq]
  linarith

private lemma isConnected_sphere_inter_add {M : Submodule ℝ E}
    (hM : 2 ≤ Module.finrank ℝ M) {x : E} (hx : x ∈ sphere (0 : E) 1) :
    IsConnected (sphere (0 : E) 1 ∩ ((M : Set E) + {x})) := by
  let r₀ : ℝ := ‖M.starProjection x‖
  let φ : M → E := fun u ↦ Mᗮ.starProjection x + (u : E)
  have himg : φ '' sphere (0 : M) r₀ = sphere (0 : E) 1 ∩ ((M : Set E) + {x}) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu_norm : ‖(u : E)‖ = r₀ := by
        simpa [mem_sphere_zero_iff_norm] using hu
      have hinner : ⟪Mᗮ.starProjection x, (u : E)⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal u.2 (Mᗮ.starProjection_apply_mem x)
      have hx_inner : ⟪Mᗮ.starProjection x, M.starProjection x⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (M.starProjection_apply_mem x)
          (Mᗮ.starProjection_apply_mem x)
      have hnorm_sq : ‖φ u‖ ^ 2 = 1 := by
        have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
        have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hx_inner
        rw [add_comm (Mᗮ.starProjection x), M.starProjection_add_starProjection_orthogonal x,
          mem_sphere_zero_iff_norm.mp hx] at h2
        simp only [← sq] at h1 h2
        rw [hu_norm] at h1
        dsimp [φ, r₀] at h1 ⊢
        linarith
      have hsp : φ u ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
        exact hnorm_sq
      refine ⟨hsp, (u : E) - M.starProjection x, M.sub_mem u.2 (M.starProjection_apply_mem x),
        x, rfl, ?_⟩
      change (u : E) - M.starProjection x + x = Mᗮ.starProjection x + (u : E)
      calc (u : E) - M.starProjection x + x
          = (u : E) - M.starProjection x + (M.starProjection x + Mᗮ.starProjection x) := by
              rw [M.starProjection_add_starProjection_orthogonal x]
        _ = Mᗮ.starProjection x + (u : E) := by abel
    · intro hy
      refine ⟨M.orthogonalProjectionOnto y, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm]
        change ‖(M.orthogonalProjectionOnto y : E)‖ = r₀
        rw [← M.starProjection_apply]
        exact norm_starProjection_eq_of_mem_slice hx hy
      · dsimp [φ]
        rw [← orthogonal_starProjection_eq_of_mem_slice hy, add_comm,
          M.starProjection_add_starProjection_orthogonal y]
  have hrank : 1 < Module.rank ℝ M := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ M)
  have hconn : IsConnected (sphere (0 : M) r₀) := isConnected_sphere hrank 0 (norm_nonneg _)
  rw [← himg]
  exact hconn.image φ (continuous_const.add continuous_subtype_val).continuousOn

/-! ### Step 3: Dimension counting and choosing a generic point `p` -/

private lemma orthogonal_inf_eq_sup_orthogonal (A B : Submodule ℝ E) :
    (A ⊓ B)ᗮ = Aᗮ ⊔ Bᗮ := by
  have h : (Aᗮ ⊔ Bᗮ)ᗮ = A ⊓ B := by
    rw [orthogonal_sup_eq_inf_orthogonal, A.orthogonal_orthogonal, B.orthogonal_orthogonal]
  rw [← (Aᗮ ⊔ Bᗮ).orthogonal_orthogonal, h]

private lemma inf_map_reflection_ne_bot {H L : Submodule ℝ E}
    (hdisj : H ⊓ Lᗮ = ⊥) (hdim : Module.finrank ℝ H < Module.finrank ℝ L) :
    L ⊓ L.map H.reflection.toLinearMap ≠ ⊥ := by
  have htop : Hᗮ ⊔ L = ⊤ := sup_orthogonal_eq_top_of_inf_orthogonal_eq_bot hdisj
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Hᗮ L
  rw [htop, finrank_top] at hsum
  have horth := H.finrank_add_finrank_orthogonal
  have hpos : 0 < Module.finrank ℝ (Hᗮ ⊓ L : Submodule ℝ E) := by omega
  have hne : Hᗮ ⊓ L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  intro hbot
  have hw_map : w ∈ L.map H.reflection.toLinearMap := by
    refine ⟨-w, L.neg_mem hw.2, ?_⟩
    change H.reflection (-w) = w
    rw [map_neg, H.reflection_mem_subspace_orthogonalComplement_eq_neg hw.1, neg_neg]
  have hmem : w ∈ L ⊓ L.map H.reflection.toLinearMap := ⟨hw.2, hw_map⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hw0 hmem

private lemma finrank_le_finrank_inf_orthogonal_singleton_add_one (W : Submodule ℝ E)
    {p : E} (hp : p ≠ 0) :
    Module.finrank ℝ W ≤ Module.finrank ℝ (W ⊓ (ℝ ∙ p)ᗮ : Submodule ℝ E) + 1 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ p)ᗮ
  have horth := (ℝ ∙ p).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hp] at horth
  have hle : Module.finrank ℝ (W ⊔ (ℝ ∙ p)ᗮ : Submodule ℝ E) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le _
  omega

private lemma finrank_inf_orthogonal_singleton_add_one (W : Submodule ℝ E)
    {p : E} (hp : p ∉ Wᗮ) :
    Module.finrank ℝ (W ⊓ (ℝ ∙ p)ᗮ : Submodule ℝ E) + 1 = Module.finrank ℝ W := by
  have hp0 : p ≠ 0 := fun h ↦ hp (h ▸ Wᗮ.zero_mem)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ p)ᗮ
  have horth := (ℝ ∙ p).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hp0] at horth
  have hnotle : ¬ W ≤ (ℝ ∙ p)ᗮ := by
    intro hle
    apply hp
    intro w hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hw)
  have hlt : (ℝ ∙ p)ᗮ < W ⊔ (ℝ ∙ p)ᗮ :=
    lt_of_le_of_ne le_sup_right fun heq ↦ hnotle (heq ▸ le_sup_left)
  have hfin_lt :
      Module.finrank ℝ (ℝ ∙ p)ᗮ < Module.finrank ℝ (W ⊔ (ℝ ∙ p)ᗮ : Submodule ℝ E) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank ℝ (W ⊔ (ℝ ∙ p)ᗮ : Submodule ℝ E) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le _
  omega

private lemma sup_inf_orthogonal_singleton_eq {L L' : Submodule ℝ E}
    {p : E} (hp : p ∉ Lᗮ ⊔ L'ᗮ) :
    (L ⊓ (ℝ ∙ p)ᗮ) ⊔ (L' ⊓ (ℝ ∙ p)ᗮ) = (L ⊔ L') ⊓ (ℝ ∙ p)ᗮ := by
  have hp0 : p ≠ 0 := fun h ↦ hp (h ▸ (Lᗮ ⊔ L'ᗮ).zero_mem)
  have hp_inf : p ∉ (L ⊓ L')ᗮ := by
    rwa [orthogonal_inf_eq_sup_orthogonal]
  have hp_sup : p ∉ (L ⊔ L')ᗮ := by
    rw [orthogonal_sup_eq_inf_orthogonal]
    exact fun h ↦ hp (Submodule.mem_sup_left h.1)
  have hL := finrank_le_finrank_inf_orthogonal_singleton_add_one L hp0
  have hL' := finrank_le_finrank_inf_orthogonal_singleton_add_one L' hp0
  have hinf := finrank_inf_orthogonal_singleton_add_one (L ⊓ L') hp_inf
  have hsup := finrank_inf_orthogonal_singleton_add_one (L ⊔ L') hp_sup
  have hM := Submodule.finrank_sup_add_finrank_inf_eq L L'
  have hLHS := Submodule.finrank_sup_add_finrank_inf_eq (L ⊓ (ℝ ∙ p)ᗮ) (L' ⊓ (ℝ ∙ p)ᗮ)
  have hinf_eq : (L ⊓ (ℝ ∙ p)ᗮ) ⊓ (L' ⊓ (ℝ ∙ p)ᗮ) = (L ⊓ L') ⊓ (ℝ ∙ p)ᗮ := by
    ac_rfl
  rw [hinf_eq] at hLHS
  have hle : (L ⊓ (ℝ ∙ p)ᗮ) ⊔ (L' ⊓ (ℝ ∙ p)ᗮ) ≤ (L ⊔ L') ⊓ (ℝ ∙ p)ᗮ :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

private lemma exists_orthogonalStabilizer_apply_not_mem {W U : Submodule ℝ E}
    (hU : U ≠ ⊤) (hWU : Wᗮ ≤ U) {q : E} (hq : q ∈ sphere (0 : E) 1) (hqW : q ∉ Wᗮ) :
    ∃ g ∈ orthogonalStabilizer Wᗮ, g q ∉ U := by
  by_contra h
  push Not at h
  have hsub : sphere (0 : E) 1 ∩ ((W : Set E) + {q}) ⊆ (U : Set E) := by
    rw [← orbit_orthogonalStabilizer W hq]
    rintro _ ⟨g, hg, rfl⟩
    exact h g hg
  have hproj_ne : W.starProjection q ≠ 0 := by
    intro h0
    exact hqW (W.starProjection_apply_eq_zero_iff.mp h0)
  have hr_pos : 0 < ‖W.starProjection q‖ := norm_pos_iff.mpr hproj_ne
  have hW_le : W ≤ U := by
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0]
      exact U.zero_mem
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let r := ‖W.starProjection q‖
      let u := (r / ‖v‖) • v
      have hu_mem : u ∈ W := W.smul_mem _ hv
      have hu_norm : ‖u‖ = r := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hv_pos.le),
          div_mul_cancel₀ _ hv_pos.ne']
      have hmem_slice : ∀ (w : E), w ∈ W → ‖w‖ = r →
          Wᗮ.starProjection q + w ∈ sphere (0 : E) 1 ∩ ((W : Set E) + {q}) := by
        intro w hw hwnorm
        have hinner : ⟪Wᗮ.starProjection q, w⟫ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hw (Wᗮ.starProjection_apply_mem q)
        have hq_inner : ⟪Wᗮ.starProjection q, W.starProjection q⟫ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (W.starProjection_apply_mem q)
            (Wᗮ.starProjection_apply_mem q)
        have hsq1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
        have hsq2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hq_inner
        rw [add_comm (Wᗮ.starProjection q), W.starProjection_add_starProjection_orthogonal q,
          mem_sphere_zero_iff_norm.mp hq] at hsq2
        have hnorm1 : ‖Wᗮ.starProjection q + w‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, one_pow]
          rw [hwnorm] at hsq1
          dsimp [r] at hsq1
          linarith
        refine ⟨mem_sphere_zero_iff_norm.mpr hnorm1, w - W.starProjection q,
          W.sub_mem hw (W.starProjection_apply_mem q), q, rfl, ?_⟩
        change w - W.starProjection q + q = Wᗮ.starProjection q + w
        calc w - W.starProjection q + q
            = w - W.starProjection q + (W.starProjection q + Wᗮ.starProjection q) := by
                rw [W.starProjection_add_starProjection_orthogonal q]
          _ = Wᗮ.starProjection q + w := by abel
      have hy1 : Wᗮ.starProjection q + u ∈ U := hsub (hmem_slice u hu_mem hu_norm)
      have hy2 : Wᗮ.starProjection q + (-u) ∈ U :=
        hsub (hmem_slice (-u) (W.neg_mem hu_mem) (by rw [norm_neg, hu_norm]))
      have hdiff : (2 : ℝ) • u ∈ U := by
        have heq :
            (2 : ℝ) • u = (Wᗮ.starProjection q + u) - (Wᗮ.starProjection q + (-u)) := by
          module
        rw [heq]
        exact U.sub_mem hy1 hy2
      have hcoeff : (2 * (r / ‖v‖)) ≠ 0 := by positivity
      have hv_smul : (2 * (r / ‖v‖)) • v ∈ U := by
        simpa [u, smul_smul] using hdiff
      have hv_eq : v = (2 * (r / ‖v‖))⁻¹ • ((2 * (r / ‖v‖)) • v) := by
        rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
      rw [hv_eq]
      exact U.smul_mem _ hv_smul
  have htop : ⊤ ≤ U := by
    rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)]
    exact sup_le hW_le hWU
  exact hU (top_le_iff.mp htop)

/-! ### Step 4: Skew-symmetric operators and exponential flow -/

private def skewSubspace (W : Submodule ℝ E) : Submodule ℝ (E →L[ℝ] E) where
  carrier := {A | (∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫) ∧ ∀ z ∈ Wᗮ, A z = 0}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  add_mem' {A B} hA hB := by
    refine ⟨fun u v ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [add_apply, inner_add_left, inner_add_right, hA.1, hB.1]
      ring
    · simp [hA.2 z hz, hB.2 z hz]
  smul_mem' c {A} hA := by
    refine ⟨fun u v ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [smul_apply, real_inner_smul_left, real_inner_smul_right, hA.1]
      ring
    · simp [hA.2 z hz]

private lemma exp_inner_eq_of_skew {A : E →L[ℝ] E} (hskew : ∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫)
    (u v : E) :
    ⟪NormedSpace.exp A u, NormedSpace.exp A v⟫ = ⟪u, v⟫ := by
  let f : ℝ → ℝ := fun t ↦ ⟪NormedSpace.exp (t • A) u, NormedSpace.exp (t • A) v⟫
  have hderiv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) u)
        (A (NormedSpace.exp (t • A) u)) t := by
      have hexp := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
      have h := (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt t hexp
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
        mul_apply_eq_comp] using h
    have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) v)
        (A (NormedSpace.exp (t • A) v)) t := by
      have hexp := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
      have h := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t hexp
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
        mul_apply_eq_comp] using h
    have hinner := h1.inner ℝ h2
    have hzero : ⟪NormedSpace.exp (t • A) u, A (NormedSpace.exp (t • A) v)⟫ +
        ⟪A (NormedSpace.exp (t • A) u), NormedSpace.exp (t • A) v⟫ = 0 := by
      rw [hskew]
      ring
    simpa [f, hzero] using hinner
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) 1 0
  simpa [f, NormedSpace.exp_zero] using hconst

private lemma exp_fix_of_apply_eq_zero {A : E →L[ℝ] E} {z : E} (hz : A z = 0) :
    NormedSpace.exp A z = z := by
  let g : ℝ → E := fun t ↦ NormedSpace.exp (t • A) z
  have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hexp := hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
    have h := (ContinuousLinearMap.apply ℝ E z).hasFDerivAt.comp_hasDerivAt t hexp
    simpa only [g, Function.comp_def, ContinuousLinearMap.apply_apply,
      mul_apply_eq_comp, hz, map_zero] using h
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) 1 0
  simpa [g, NormedSpace.exp_zero] using hconst

private lemma exp_neg_mul_exp (A : E →L[ℝ] E) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  let h : ℝ → (E →L[ℝ] E) := fun t ↦ NormedSpace.exp (t • (-A)) * NormedSpace.exp (t • A)
  have hderiv : ∀ t : ℝ, HasDerivAt h 0 t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
    have hmul := h1.mul h2
    convert hmul using 1
    rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) 1 0
  simpa [h, NormedSpace.exp_zero] using hconst

private noncomputable def expLinearIsometryEquiv {W : Submodule ℝ E}
    (A : skewSubspace W) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv :=
    { toFun := fun x ↦ NormedSpace.exp (A : E →L[ℝ] E) x
      invFun := fun x ↦ NormedSpace.exp (-(A : E →L[ℝ] E)) x
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x ↦
        congrArg (fun f : E →L[ℝ] E ↦ f x) (exp_neg_mul_exp (A : E →L[ℝ] E))
      right_inv := fun x ↦ by
        have h := exp_neg_mul_exp (-(A : E →L[ℝ] E))
        rw [neg_neg] at h
        exact congrArg (fun f : E →L[ℝ] E ↦ f x) h }
  norm_map' := fun x ↦ by
    change ‖NormedSpace.exp (A : E →L[ℝ] E) x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    exact exp_inner_eq_of_skew A.2.1 x x

private lemma expLinearIsometryEquiv_mem_orthogonalStabilizer {W : Submodule ℝ E}
    (A : skewSubspace W) :
    expLinearIsometryEquiv A ∈ orthogonalStabilizer Wᗮ := by
  rw [mem_orthogonalStabilizer_iff]
  intro z hz
  change NormedSpace.exp (A : E →L[ℝ] E) z = z
  exact exp_fix_of_apply_eq_zero (A.2.2 z hz)

private lemma exists_skewSubspace_apply_eq {W : Submodule ℝ E} {p w : E}
    (hp : p ∉ Wᗮ) (hw : w ∈ W ⊓ (ℝ ∙ p)ᗮ) :
    ∃ A : skewSubspace W, (A : E →L[ℝ] E) p = w := by
  let u := W.starProjection p
  have hu_ne : u ≠ 0 := fun h0 ↦ hp (W.starProjection_apply_eq_zero_iff.mp h0)
  have hu_sq_ne : (‖u‖ ^ 2) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
  let A : E →L[ℝ] E := (‖u‖ ^ 2)⁻¹ • ((innerSL ℝ u).smulRight w - (innerSL ℝ w).smulRight u)
  have hA_skew : ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫ := by
    intro x y
    simp only [A, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right]
    rw [real_inner_comm x w, real_inner_comm x u]
    ring
  have hA_orth : ∀ z ∈ Wᗮ, A z = 0 := by
    intro z hz
    have huz : ⟪u, z⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem p) hz
    have hwz : ⟪w, z⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hw.1 hz
    simp [A, huz, hwz]
  refine ⟨⟨A, hA_skew, hA_orth⟩, ?_⟩
  have hwp : ⟪w, p⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw.2
  have hup : ⟪u, p⟫ = ‖u‖ ^ 2 := by
    have hdecomp : p = u + Wᗮ.starProjection p :=
      (W.starProjection_add_starProjection_orthogonal p).symm
    have horth : ⟪u, Wᗮ.starProjection p⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem p)
        (Wᗮ.starProjection_apply_mem p)
    conv_lhs => rw [hdecomp]
    rw [inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]
  simp only [A, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    hup, hwp, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hu_sq_ne, one_smul]

/-! ### Step 5: Hemisphere injectivity and openness of the orbit -/

private lemma eq_of_proj_tangent_eq_of_inner_pos {M : Submodule ℝ E} {x p y₁ y₂ : E}
    (hx : x ∈ sphere (0 : E) 1) (hxM : x ∉ Mᗮ)
    (hp : p ∈ sphere (0 : E) 1 ∩ ((M : Set E) + {x}))
    (hy₁ : y₁ ∈ sphere (0 : E) 1 ∩ ((M : Set E) + {x}))
    (hy₂ : y₂ ∈ sphere (0 : E) 1 ∩ ((M : Set E) + {x}))
    (hproj : (M ⊓ (ℝ ∙ p)ᗮ).orthogonalProjectionOnto y₁ =
      (M ⊓ (ℝ ∙ p)ᗮ).orthogonalProjectionOnto y₂)
    (hpos₁ : 0 < ⟪M.starProjection y₁, M.starProjection p⟫)
    (hpos₂ : 0 < ⟪M.starProjection y₂, M.starProjection p⟫) :
    y₁ = y₂ := by
  let T : Submodule ℝ E := M ⊓ (ℝ ∙ p)ᗮ
  let r₀ : ℝ := ‖M.starProjection x‖
  have hr₀_pos : 0 < r₀ :=
    norm_pos_iff.mpr fun h0 ↦ hxM (M.starProjection_apply_eq_zero_iff.mp h0)
  have hp_norm : ‖M.starProjection p‖ = r₀ := norm_starProjection_eq_of_mem_slice hx hp
  have hy₁_norm : ‖M.starProjection y₁‖ = r₀ := norm_starProjection_eq_of_mem_slice hx hy₁
  have hy₂_norm : ‖M.starProjection y₂‖ = r₀ := norm_starProjection_eq_of_mem_slice hx hy₂
  let e_p : E := r₀⁻¹ • M.starProjection p
  have he_p_mem : e_p ∈ M := M.smul_mem _ (M.starProjection_apply_mem p)
  have he_p_norm : ‖e_p‖ = 1 := by
    dsimp [e_p]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le), hp_norm,
      inv_mul_cancel₀ hr₀_pos.ne']
  have he_p_orth : ∀ z ∈ T, ⟪e_p, z⟫ = 0 := by
    intro z hz
    have hdecomp : p = M.starProjection p + Mᗮ.starProjection p :=
      (M.starProjection_add_starProjection_orthogonal p).symm
    have hpz : ⟪p, z⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz.2
    have hperpz : ⟪Mᗮ.starProjection p, z⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hz.1 (Mᗮ.starProjection_apply_mem p)
    have hMpz : ⟪M.starProjection p, z⟫ = 0 := by
      rw [hdecomp, inner_add_left, hperpz, add_zero] at hpz
      exact hpz
    dsimp [e_p]
    rw [real_inner_smul_left, hMpz, mul_zero]
  have hdecomp_y : ∀ y : E,
      T.starProjection y = M.starProjection y - ⟪M.starProjection y, e_p⟫ • e_p := by
    intro y
    let t := ⟪M.starProjection y, e_p⟫
    let w := M.starProjection y - t • e_p
    have hw_M : w ∈ M := M.sub_mem (M.starProjection_apply_mem y) (M.smul_mem _ he_p_mem)
    have hw_p : w ∈ (ℝ ∙ p)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hdecomp : p = M.starProjection p + Mᗮ.starProjection p :=
        (M.starProjection_add_starProjection_orthogonal p).symm
      have hperp : ⟪Mᗮ.starProjection p, w⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal hw_M (Mᗮ.starProjection_apply_mem p)
      rw [hdecomp, inner_add_left, hperp, add_zero]
      have hp_eq : M.starProjection p = r₀ • e_p := by
        dsimp [e_p]
        rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
      rw [hp_eq, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he_p_norm, one_pow, mul_one, real_inner_comm]
      dsimp [t]
      ring
    have hw_T : w ∈ T := ⟨hw_M, hw_p⟩
    have hyw_orth : y - w ∈ Tᗮ := by
      have heq : y - w = Mᗮ.starProjection y + t • e_p := by
        calc y - w
            = M.starProjection y + Mᗮ.starProjection y - (M.starProjection y - t • e_p) := by
                rw [M.starProjection_add_starProjection_orthogonal y]
          _ = Mᗮ.starProjection y + t • e_p := by abel
      rw [heq]
      intro z hz
      rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal hz.1
        (Mᗮ.starProjection_apply_mem y), real_inner_smul_right, real_inner_comm e_p z,
        he_p_orth z hz, mul_zero, add_zero]
    exact T.eq_starProjection_of_mem_orthogonal' hw_T hyw_orth (add_sub_cancel w y).symm
  have hw_eq : M.starProjection y₁ - ⟪M.starProjection y₁, e_p⟫ • e_p =
      M.starProjection y₂ - ⟪M.starProjection y₂, e_p⟫ • e_p := by
    rw [← hdecomp_y y₁, ← hdecomp_y y₂, T.starProjection_apply, T.starProjection_apply]
    exact congrArg Subtype.val hproj
  have ht_sq : ∀ y : E, ‖M.starProjection y‖ = r₀ →
      ⟪M.starProjection y, e_p⟫ ^ 2 +
        ‖M.starProjection y - ⟪M.starProjection y, e_p⟫ • e_p‖ ^ 2 = r₀ ^ 2 := by
    intro y hynorm
    let t := ⟪M.starProjection y, e_p⟫
    let w := M.starProjection y - t • e_p
    have hinner : ⟪t • e_p, w⟫ = 0 := by
      dsimp [w]
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he_p_norm, one_pow, mul_one, real_inner_comm]
      dsimp [t]
      ring
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
    have hadd : t • e_p + w = M.starProjection y := by dsimp [w]; abel
    rw [hadd, hynorm, norm_smul, Real.norm_eq_abs, he_p_norm, mul_one] at hpyth
    simp only [← sq] at hpyth
    rw [sq_abs] at hpyth
    exact hpyth.symm
  have ht₁_pos : 0 < ⟪M.starProjection y₁, e_p⟫ := by
    dsimp [e_p]
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hr₀_pos) hpos₁
  have ht₂_pos : 0 < ⟪M.starProjection y₂, e_p⟫ := by
    dsimp [e_p]
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hr₀_pos) hpos₂
  have ht_eq : ⟪M.starProjection y₁, e_p⟫ = ⟪M.starProjection y₂, e_p⟫ := by
    have h1 := ht_sq y₁ hy₁_norm
    have h2 := ht_sq y₂ hy₂_norm
    rw [hw_eq] at h1
    have hsq : ⟪M.starProjection y₁, e_p⟫ ^ 2 = ⟪M.starProjection y₂, e_p⟫ ^ 2 := by linarith
    exact (sq_eq_sq₀ ht₁_pos.le ht₂_pos.le).mp hsq
  have hM_eq : M.starProjection y₁ = M.starProjection y₂ := by
    have h := congrArg (· + ⟪M.starProjection y₁, e_p⟫ • e_p) hw_eq
    simpa [ht_eq] using h
  have hperp_eq : Mᗮ.starProjection y₁ = Mᗮ.starProjection y₂ :=
    (orthogonal_starProjection_eq_of_mem_slice hy₁).trans
      (orthogonal_starProjection_eq_of_mem_slice hy₂).symm
  rw [← M.starProjection_add_starProjection_orthogonal y₁,
    ← M.starProjection_add_starProjection_orthogonal y₂, hM_eq, hperp_eq]

private lemma orbit_nhds_at_generic_point {L L' : Submodule ℝ E}
    {K : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hLK : orthogonalStabilizer Lᗮ ≤ K) (hL'K : orthogonalStabilizer L'ᗮ ≤ K)
    (hKM : K ≤ orthogonalStabilizer (L ⊔ L')ᗮ)
    {x p : E} (hx : x ∈ sphere (0 : E) 1) (hxM : x ∉ (L ⊔ L')ᗮ)
    (hp_orb : p ∈ (fun g : E ≃ₗᵢ[ℝ] E ↦ g x) '' (K : Set (E ≃ₗᵢ[ℝ] E)))
    (hp_gen : p ∉ Lᗮ ⊔ L'ᗮ) :
    ∃ V ∈ 𝓝 p, V ∩ (sphere (0 : E) 1 ∩ (((L ⊔ L' : Submodule ℝ E) : Set E) + {x})) ⊆
      (fun g : E ≃ₗᵢ[ℝ] E ↦ g x) '' (K : Set (E ≃ₗᵢ[ℝ] E)) := by
  let M : Submodule ℝ E := L ⊔ L'
  let T : Submodule ℝ E := M ⊓ (ℝ ∙ p)ᗮ
  let S_x : Set E := sphere (0 : E) 1 ∩ ((M : Set E) + {x})
  let orb : Set E := (fun g : E ≃ₗᵢ[ℝ] E ↦ g x) '' (K : Set (E ≃ₗᵢ[ℝ] E))
  have horb_sub : orb ⊆ S_x := by
    dsimp only [orb, S_x]
    rw [← orbit_orthogonalStabilizer M hx]
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hKM hg, rfl⟩
  have hp_Sx : p ∈ S_x := horb_sub hp_orb
  let Ψ : skewSubspace L × skewSubspace L' → E :=
    fun P ↦ NormedSpace.exp (P.1 : E →L[ℝ] E) (NormedSpace.exp (P.2 : E →L[ℝ] E) p)
  let Φ : skewSubspace L × skewSubspace L' → T :=
    fun P ↦ T.orthogonalProjectionOnto (Ψ P)
  let ι₁ : skewSubspace L × skewSubspace L' →L[ℝ] (E →L[ℝ] E) :=
    (skewSubspace L).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let ι₂ : skewSubspace L × skewSubspace L' →L[ℝ] (E →L[ℝ] E) :=
    (skewSubspace L').subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  have hexp₁ : HasStrictFDerivAt (fun P : skewSubspace L × skewSubspace L' ↦
      NormedSpace.exp (P.1 : E →L[ℝ] E)) ι₁ (0, 0) := by
    have h0 :=
      (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E →L[ℝ] E)).comp (0, 0) ι₁.hasStrictFDerivAt
    exact h0.congr_fderiv (ContinuousLinearMap.id_comp ι₁)
  have hexp₂ : HasStrictFDerivAt (fun P : skewSubspace L × skewSubspace L' ↦
      NormedSpace.exp (P.2 : E →L[ℝ] E)) ι₂ (0, 0) := by
    have h0 :=
      (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E →L[ℝ] E)).comp (0, 0) ι₂.hasStrictFDerivAt
    exact h0.congr_fderiv (ContinuousLinearMap.id_comp ι₂)
  have hprod : HasStrictFDerivAt (fun P : skewSubspace L × skewSubspace L' ↦
      NormedSpace.exp (P.1 : E →L[ℝ] E) * NormedSpace.exp (P.2 : E →L[ℝ] E))
      (ι₁ + ι₂) (0, 0) := by
    have hmul' :=
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).isBoundedBilinearMap.hasStrictFDerivAt
        (NormedSpace.exp (0 : E →L[ℝ] E), NormedSpace.exp (0 : E →L[ℝ] E))).comp (0, 0)
        (hexp₁.prodMk hexp₂)
    refine hmul'.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro P
    ext x
    simp [NormedSpace.exp_zero, add_comm]
  have hΨ : HasStrictFDerivAt Ψ
      ((ContinuousLinearMap.apply ℝ E p).comp (ι₁ + ι₂)) (0, 0) :=
    (ContinuousLinearMap.apply ℝ E p).hasStrictFDerivAt.comp (0, 0) hprod
  let D : skewSubspace L × skewSubspace L' →L[ℝ] T :=
    T.orthogonalProjectionOnto.comp ((ContinuousLinearMap.apply ℝ E p).comp (ι₁ + ι₂))
  have hΦ : HasStrictFDerivAt Φ D (0, 0) :=
    T.orthogonalProjectionOnto.hasStrictFDerivAt.comp (0, 0) hΨ
  have hD_surj : (D : skewSubspace L × skewSubspace L' →ₗ[ℝ] T).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    have hv_mem : (v : E) ∈ (L ⊓ (ℝ ∙ p)ᗮ) ⊔ (L' ⊓ (ℝ ∙ p)ᗮ) := by
      rw [sup_inf_orthogonal_singleton_eq hp_gen]
      exact v.2
    obtain ⟨v₁, hv₁, v₂, hv₂, hv_add⟩ := Submodule.mem_sup.mp hv_mem
    obtain ⟨A, hAp⟩ := exists_skewSubspace_apply_eq (fun h ↦ hp_gen (Submodule.mem_sup_left h)) hv₁
    obtain ⟨B, hBp⟩ := exists_skewSubspace_apply_eq (fun h ↦ hp_gen (Submodule.mem_sup_right h)) hv₂
    refine ⟨(A, B), ?_⟩
    apply Subtype.ext
    change (T.orthogonalProjectionOnto ((A : E →L[ℝ] E) p + (B : E →L[ℝ] E) p) : E) = (v : E)
    rw [hAp, hBp, hv_add, ← T.starProjection_apply, T.starProjection_eq_self_iff.mpr v.2]
  have hmap_nhds : Filter.map Φ (𝓝 (0, 0)) = 𝓝 (Φ (0, 0)) :=
    hΦ.map_nhds_eq_of_surj hD_surj
  have hΦ0 : Φ (0, 0) = T.orthogonalProjectionOnto p := by
    simp [Φ, Ψ, NormedSpace.exp_zero]
  have hp_M_pos : 0 < ⟪M.starProjection p, M.starProjection p⟫ := by
    rw [real_inner_self_eq_norm_sq]
    have hnorm : ‖M.starProjection p‖ = ‖M.starProjection x‖ :=
      norm_starProjection_eq_of_mem_slice hx hp_Sx
    rw [hnorm]
    exact pow_pos (norm_pos_iff.mpr fun h0 ↦ hxM (M.starProjection_apply_eq_zero_iff.mp h0)) 2
  let U : Set (skewSubspace L × skewSubspace L') :=
    {P | 0 < ⟪M.starProjection (Ψ P), M.starProjection p⟫}
  have hU_nhds : U ∈ 𝓝 (0, 0) := by
    have hcont : ContinuousAt (fun P ↦ ⟪M.starProjection (Ψ P), M.starProjection p⟫) (0, 0) :=
      (M.starProjection.continuous.continuousAt.comp hΨ.continuousAt).inner continuousAt_const
    have hval : 0 < ⟪M.starProjection (Ψ (0, 0)), M.starProjection p⟫ := by
      simpa [Ψ, NormedSpace.exp_zero] using hp_M_pos
    exact hcont.eventually (Ioi_mem_nhds hval)
  have himg_nhds : Φ '' U ∈ 𝓝 (T.orthogonalProjectionOnto p) := by
    rw [← hΦ0, ← hmap_nhds]
    exact Filter.image_mem_map hU_nhds
  let V : Set E :=
    T.orthogonalProjectionOnto ⁻¹' (Φ '' U) ∩
      {y : E | 0 < ⟪M.starProjection y, M.starProjection p⟫}
  have hV_nhds : V ∈ 𝓝 p := by
    refine Filter.inter_mem ?_ ?_
    · exact T.orthogonalProjectionOnto.continuous.continuousAt.preimage_mem_nhds himg_nhds
    · have hcont : Continuous (fun y : E ↦ ⟪M.starProjection y, M.starProjection p⟫) :=
        M.starProjection.continuous.inner continuous_const
      exact hcont.continuousAt.eventually (Ioi_mem_nhds hp_M_pos)
  refine ⟨V, hV_nhds, ?_⟩
  rintro y ⟨⟨hVy_proj, hVy_pos⟩, hy_Sx⟩
  obtain ⟨⟨A, B⟩, hAB_U, hAB_eq⟩ := hVy_proj
  have hΨ_orb : Ψ (A, B) ∈ orb := by
    obtain ⟨k, hk, rfl⟩ := hp_orb
    refine ⟨expLinearIsometryEquiv A * expLinearIsometryEquiv B * k, ?_, ?_⟩
    · exact K.mul_mem (K.mul_mem (hLK (expLinearIsometryEquiv_mem_orthogonalStabilizer A))
        (hL'K (expLinearIsometryEquiv_mem_orthogonalStabilizer B))) hk
    · dsimp only [Ψ]
      rfl
  have hΨ_Sx : Ψ (A, B) ∈ S_x := horb_sub hΨ_orb
  have hy_eq : Ψ (A, B) = y :=
    eq_of_proj_tangent_eq_of_inner_pos hx hxM hp_Sx hΨ_Sx hy_Sx hAB_eq hAB_U hVy_pos
  rwa [← hy_eq]

/-! ### Step 6: Unified extension lemma and both paper versions -/

private lemma extension_lemma_of_reflection {H L : Submodule ℝ E}
    (hdisj : H ⊓ Lᗮ = ⊥) (hdim : Module.finrank ℝ H < Module.finrank ℝ L)
    {r : E ≃ₗᵢ[ℝ] E} (hr_map : L.map r.toLinearMap = L.map H.reflection.toLinearMap)
    {S : Set E} (hS_sub : S ⊆ sphere (0 : E) 1) (hS_cl : IsClosed S)
    (hS_refl : r '' S = S)
    (hS_stab : IsGroupInvariantSet (orthogonalStabilizer Lᗮ) S) :
    IsGroupInvariantSet (orthogonalStabilizer (H ⊔ L)ᗮ) S := by
  by_cases hH0 : Module.finrank ℝ H = 0
  · have hHbot : H = ⊥ := Submodule.finrank_eq_zero.mp hH0
    rwa [hHbot, bot_sup_eq]
  · let L' : Submodule ℝ E := L.map r.toLinearMap
    let M : Submodule ℝ E := L ⊔ L'
    have hM_eq : M = H ⊔ L := by
      dsimp [M, L']
      rw [hr_map]
      exact sup_map_reflection_eq_sup hdisj
    rw [← hM_eq]
    have hS_stab' : IsGroupInvariantSet (orthogonalStabilizer L'ᗮ) S :=
      isGroupInvariantSet_orthogonalStabilizer_map hS_refl hS_stab
    let gen : Set (E ≃ₗᵢ[ℝ] E) :=
      (orthogonalStabilizer Lᗮ : Set (E ≃ₗᵢ[ℝ] E)) ∪
        (orthogonalStabilizer L'ᗮ : Set (E ≃ₗᵢ[ℝ] E))
    let K : Subgroup (E ≃ₗᵢ[ℝ] E) := (Subgroup.closure gen).topologicalClosure
    have hLK : orthogonalStabilizer Lᗮ ≤ K :=
      le_trans (fun g hg ↦ Subgroup.subset_closure (Or.inl hg))
        (Subgroup.le_topologicalClosure _)
    have hL'K : orthogonalStabilizer L'ᗮ ≤ K :=
      le_trans (fun g hg ↦ Subgroup.subset_closure (Or.inr hg))
        (Subgroup.le_topologicalClosure _)
    have hKM : K ≤ orthogonalStabilizer Mᗮ := by
      refine Subgroup.topologicalClosure_minimal (Subgroup.closure gen) ?_
        (isClosedOrthogonalSubgroup_iff.mp (isClosedOrthogonalSubgroup_orthogonalStabilizer Mᗮ))
      rw [Subgroup.closure_le]
      rintro g (hg | hg)
      · rw [SetLike.mem_coe, mem_orthogonalStabilizer_iff]
        intro z hz
        rw [orthogonal_sup_eq_inf_orthogonal] at hz
        exact mem_orthogonalStabilizer_iff.mp (SetLike.mem_coe.mp hg) z hz.1
      · rw [SetLike.mem_coe, mem_orthogonalStabilizer_iff]
        intro z hz
        rw [orthogonal_sup_eq_inf_orthogonal] at hz
        exact mem_orthogonalStabilizer_iff.mp (SetLike.mem_coe.mp hg) z hz.2
    have hKS : IsGroupInvariantSet K S := by
      refine IsGroupInvariantSet.topologicalClosure_of_isClosed ?_ hS_cl
      rw [isGroupInvariantSet_closure_iff]
      rintro g (hg | hg)
      · exact hS_stab.image_eq hg
      · exact hS_stab'.image_eq hg
    rw [← forall_sphere_inter_add_subset_iff_isGroupInvariantSet M hS_sub]
    intro x hx
    let S_x : Set E := sphere (0 : E) 1 ∩ ((M : Set E) + {x})
    let orb : Set E := (fun g : E ≃ₗᵢ[ℝ] E ↦ g x) '' (K : Set (E ≃ₗᵢ[ℝ] E))
    have horb_sub_S : orb ⊆ S := by
      rintro _ ⟨g, hg, rfl⟩
      exact hKS.apply_mem hg hx
    suffices hSx_sub : S_x ⊆ orb from hSx_sub.trans horb_sub_S
    by_cases hxM : x ∈ Mᗮ
    · intro y hy
      have hnorm_y : ‖M.starProjection y‖ = 0 := by
        rw [norm_starProjection_eq_of_mem_slice (hS_sub hx) hy,
          M.starProjection_apply_eq_zero_iff.mpr hxM, norm_zero]
      have hyM : M.starProjection y = 0 := norm_eq_zero.mp hnorm_y
      have hy_eq : y = x := by
        rw [← M.starProjection_add_starProjection_orthogonal y, hyM, zero_add,
          orthogonal_starProjection_eq_of_mem_slice hy,
          Mᗮ.starProjection_eq_self_iff.mpr hxM]
      rw [hy_eq]
      exact ⟨1, K.one_mem, rfl⟩
    · have hM_dim : 2 ≤ Module.finrank ℝ M := by
        have hLM : Module.finrank ℝ L ≤ Module.finrank ℝ M :=
          Submodule.finrank_mono le_sup_left
        omega
      have hconn : IsConnected S_x := isConnected_sphere_inter_add hM_dim (hS_sub hx)
      have horb_closed : IsClosed orb := by
        have hK_comp : IsCompact (K : Set (E ≃ₗᵢ[ℝ] E)) :=
          (isClosedOrthogonalSubgroup_iff.mp
            (isClosedOrthogonalSubgroup_topologicalClosure _)).isCompact
        have hcont : Continuous (fun g : E ≃ₗᵢ[ℝ] E ↦ g x) :=
          continuous_linearIsometryEquiv_apply_prod.comp (continuous_id.prodMk continuous_const)
        exact (hK_comp.image hcont).isClosed
      have hU_ne_top : Lᗮ ⊔ L'ᗮ ≠ ⊤ := by
        rw [← orthogonal_inf_eq_sup_orthogonal]
        intro htop
        have hbot : L ⊓ L' = ⊥ := by
          rw [← (L ⊓ L').orthogonal_orthogonal, htop, orthogonal_top_eq_bot]
        exact inf_map_reflection_ne_bot hdisj hdim (by rwa [← hr_map])
      have horb_open : ∀ q ∈ orb, ∃ V ∈ 𝓝 q, V ∩ S_x ⊆ orb := by
        intro q hq
        have hq_Sx : q ∈ S_x := by
          dsimp only [S_x]
          rw [← orbit_orthogonalStabilizer M (hS_sub hx)]
          obtain ⟨g, hg, rfl⟩ := hq
          exact ⟨g, hKM hg, rfl⟩
        have hqM : q ∉ Mᗮ := by
          intro hq_orth
          have hnorm : ‖M.starProjection x‖ = 0 := by
            rw [← norm_starProjection_eq_of_mem_slice (hS_sub hx) hq_Sx,
              M.starProjection_apply_eq_zero_iff.mpr hq_orth, norm_zero]
          exact hxM (M.starProjection_apply_eq_zero_iff.mp (norm_eq_zero.mp hnorm))
        have hex_k0 : ∃ k₀ ∈ K, k₀ q ∉ Lᗮ ⊔ L'ᗮ := by
          by_cases hqL : q ∈ Lᗮ
          · have hqL' : q ∉ L'ᗮ := fun hqL' ↦
              hqM (by rw [orthogonal_sup_eq_inf_orthogonal]; exact ⟨hqL, hqL'⟩)
            obtain ⟨g, hg, hgp⟩ := exists_orthogonalStabilizer_apply_not_mem hU_ne_top
              le_sup_right hq_Sx.1 hqL'
            exact ⟨g, hL'K hg, hgp⟩
          · obtain ⟨g, hg, hgp⟩ := exists_orthogonalStabilizer_apply_not_mem hU_ne_top
              le_sup_left hq_Sx.1 hqL
            exact ⟨g, hLK hg, hgp⟩
        obtain ⟨k₀, hk₀, hp_gen⟩ := hex_k0
        have hp_orb : k₀ q ∈ orb := by
          obtain ⟨g, hg, rfl⟩ := hq
          exact ⟨k₀ * g, K.mul_mem hk₀ hg, rfl⟩
        obtain ⟨V_p, hVp_nhds, hVp_sub⟩ :=
          orbit_nhds_at_generic_point hLK hL'K hKM (hS_sub hx) hxM hp_orb hp_gen
        refine ⟨k₀ ⁻¹' V_p, k₀.continuous.continuousAt.preimage_mem_nhds hVp_nhds, ?_⟩
        rintro z ⟨hzV, hz_Sx⟩
        have hk₀z_Sx : k₀ z ∈ S_x := by
          dsimp only [S_x] at hz_Sx ⊢
          rw [← orbit_orthogonalStabilizer M (hS_sub hx)] at hz_Sx ⊢
          obtain ⟨g, hg, rfl⟩ := hz_Sx
          exact ⟨k₀ * g, (orthogonalStabilizer Mᗮ).mul_mem (hKM hk₀) hg, rfl⟩
        have hk₀z_orb : k₀ z ∈ orb := hVp_sub ⟨hzV, hk₀z_Sx⟩
        obtain ⟨g, hg, hgx⟩ := hk₀z_orb
        refine ⟨k₀⁻¹ * g, K.mul_mem (K.inv_mem hk₀) hg, ?_⟩
        dsimp only at hgx
        change k₀.symm (g x) = z
        rw [hgx, k₀.symm_apply_apply]
      have : ConnectedSpace S_x := isConnected_iff_connectedSpace.mp hconn
      let A : Set S_x := ((↑) : S_x → E) ⁻¹' orb
      have hA_cl : IsClosed A := horb_closed.preimage continuous_subtype_val
      have hA_op : IsOpen A := by
        rw [isOpen_iff_mem_nhds]
        rintro ⟨q, hq_Sx⟩ hqA
        obtain ⟨V, hV_nhds, hV_sub⟩ := horb_open q hqA
        refine Filter.mem_of_superset
          (continuous_subtype_val.continuousAt.preimage_mem_nhds hV_nhds) ?_
        rintro ⟨z, hz_Sx⟩ hzV
        exact hV_sub ⟨hzV, hz_Sx⟩
      have hx_Sx : x ∈ S_x := ⟨hS_sub hx, 0, M.zero_mem, x, rfl, by simp⟩
      have hA_ne : A.Nonempty := ⟨⟨x, hx_Sx⟩, ⟨1, K.one_mem, rfl⟩⟩
      have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_cl, hA_op⟩ hA_ne
      intro y hy
      have hyA : (⟨y, hy⟩ : S_x) ∈ A := by
        rw [hA_univ]
        trivial
      exact hyA

/-- Symmetry extension lemma: if `H ⊓ Lᗮ = ⊥` and `dim H < dim L`, then any closed subset
`S ⊆ sphere 0 1` invariant under `H.reflection` and `orthogonalStabilizer Lᗮ` is invariant under
`orthogonalStabilizer (H ⊔ L)ᗮ`. -/
theorem extension_lemma {H L : Submodule ℝ E} (hdisj : H ⊓ Lᗮ = ⊥)
    (hdim : Module.finrank ℝ H < Module.finrank ℝ L)
    {S : Set E} (hS_sub : S ⊆ sphere (0 : E) 1) (hS_cl : IsClosed S)
    (hS_refl : H.reflection '' S = S)
    (hS_stab : IsGroupInvariantSet (orthogonalStabilizer Lᗮ) S) :
    IsGroupInvariantSet (orthogonalStabilizer (H ⊔ L)ᗮ) S :=
  extension_lemma_of_reflection hdisj hdim rfl hS_sub hS_cl hS_refl hS_stab

/-- Orthogonal-reflection form of the symmetry extension lemma: if `H ⊓ Lᗮ = ⊥` and
`dim H < dim L`, then any closed subset `S ⊆ sphere 0 1` invariant under `Hᗮ.reflection` and
`orthogonalStabilizer Lᗮ` is invariant under `orthogonalStabilizer (H ⊔ L)ᗮ`. -/
theorem extension_lemma_orthogonal {H L : Submodule ℝ E} (hdisj : H ⊓ Lᗮ = ⊥)
    (hdim : Module.finrank ℝ H < Module.finrank ℝ L)
    {S : Set E} (hS_sub : S ⊆ sphere (0 : E) 1) (hS_cl : IsClosed S)
    (hS_refl : Hᗮ.reflection '' S = S)
    (hS_stab : IsGroupInvariantSet (orthogonalStabilizer Lᗮ) S) :
    IsGroupInvariantSet (orthogonalStabilizer (H ⊔ L)ᗮ) S :=
  extension_lemma_of_reflection hdisj hdim (map_reflection_orthogonal H L) hS_sub hS_cl hS_refl
    hS_stab

end SymmetryExtension

end Papers.arxiv_2202_04004
