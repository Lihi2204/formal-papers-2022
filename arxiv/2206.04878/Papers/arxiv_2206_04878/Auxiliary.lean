/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projecting onto rectangular hyperbolic paraboloids in Hilbert space",
   arXiv:2206.04878, https://arxiv.org/abs/2206.04878, DOI:
   https://doi.org/10.23952/asvao.5.2023.2.04. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04878.Defs
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Optimization.VariationalAnalysis.ProxRegularProjection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Auxiliary Results on Rectangular Hyperbolic Paraboloids

This module formalizes Section 2 (Propositions 2.1–2.3) of Bauschke, Lal, and Wang (*Projecting
onto rectangular hyperbolic paraboloids in Hilbert space*, `arXiv:2206.04878`):

- **Proposition 2.1 (`submitted.tex:749-760`)**: norm closedness of $C_\alpha$ and
  $\widetilde{C}_\alpha$, weak density in infinite dimensions and failure of weak closedness,
  embedded $C^2$ submanifold structure and prox-regularity for $\alpha \neq 0$, and local
  single-valued Lipschitz metric projections.
- **Proposition 2.2 (`submitted.tex:826-835`)**: adjoint and unitary identities for $A$,
  $A(\widetilde{C}_\alpha) = C_\alpha$, and $P_{C_\alpha} = A P_{\widetilde{C}_\alpha} A^\intercal$.
- **Proposition 2.3 (`submitted.tex:861-879`)**: conical dependence and projection existence on
  $\widetilde{C}_\alpha$ (and existence on $C_\alpha$), the reduced scalar minimization API, a
  joint non-vacuity witness, and a supplementary example showing that conical dependence does not
  hold in general for $C_\alpha$.

## Source correspondence

- `submitted.tex:749-760`: Proposition 2.1.
- `submitted.tex:826-835`: Proposition 2.2.
- `submitted.tex:861-879`: Proposition 2.3.
-/

public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2206_04878

/-! ### Private Coordinate and Inner-Product Helpers -/

section Helpers

private noncomputable def projX (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : BetaSpace X hβ →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun z ↦ by
    change ‖z.x‖ ≤ 1 * ‖z‖
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), BetaSpace.norm_sq_eq]
    linarith [sq_nonneg ‖z.y‖, mul_nonneg (sq_nonneg β) (sq_nonneg |z.γ|)]

private noncomputable def projY (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : BetaSpace X hβ →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun z ↦ by
    change ‖z.y‖ ≤ 1 * ‖z‖
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), BetaSpace.norm_sq_eq]
    linarith [sq_nonneg ‖z.x‖, mul_nonneg (sq_nonneg β) (sq_nonneg |z.γ|)]

private noncomputable def projGamma (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : BetaSpace X hβ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.γ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    β⁻¹ fun z ↦ by
    change ‖z.γ‖ ≤ β⁻¹ * ‖z‖
    have hle : β * |z.γ| ≤ ‖z‖ := by
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, BetaSpace.norm_sq_eq]
      linarith [sq_nonneg ‖z.x‖, sq_nonneg ‖z.y‖]
    rw [Real.norm_eq_abs, show |z.γ| = β⁻¹ * (β * |z.γ|) by field_simp [hβ.ne']]
    exact mul_le_mul_of_nonneg_left hle (by positivity)

private noncomputable def injX (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : X →L[ℝ] BetaSpace X hβ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x, 0, 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp } 1 fun x ↦ by
    change ‖(⟨x, 0, 0⟩ : BetaSpace X hβ)‖ ≤ 1 * ‖x‖
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), BetaSpace.norm_sq_eq]; simp

private noncomputable def injY (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : X →L[ℝ] BetaSpace X hβ :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨0, y, 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp } 1 fun y ↦ by
    change ‖(⟨0, y, 0⟩ : BetaSpace X hβ)‖ ≤ 1 * ‖y‖
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), BetaSpace.norm_sq_eq]; simp

private lemma inner_eq_norm_mul_norm_iff_conicallyDependent {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u u₀ : X} :
    ⟪u, u₀⟫ = ‖u‖ * ‖u₀‖ ↔ ConicallyDependent u u₀ := by
  rw [conicallyDependent_iff]
  constructor
  · intro h
    by_cases hu₀ : u₀ = 0
    · subst hu₀; exact conicallyDependent_iff.mp (conicallyDependent_zero_right u)
    · have hnorm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
      have hsq : ‖‖u₀‖ • u - ‖u‖ • u₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
          Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, h]; ring
      have heq : ‖u₀‖ • u = ‖u‖ • u₀ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      refine ⟨‖u‖ / ‖u₀‖, div_nonneg (norm_nonneg _) (norm_nonneg _), Or.inl ?_⟩
      calc u = (‖u₀‖)⁻¹ • (‖u₀‖ • u) := by
            rw [smul_smul, inv_mul_cancel₀ hnorm_pos.ne', one_smul]
        _ = (‖u‖ / ‖u₀‖) • u₀ := by rw [heq, smul_smul, div_eq_inv_mul]
  · rintro ⟨s, hs, rfl | rfl⟩
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hs]; ring
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hs]
      ring

private lemma conicallyDependent_of_norm_sq_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u u₀ : X}
    (hmin : ∀ u' : X, ‖u'‖ = ‖u‖ → ‖u - u₀‖ ^ 2 ≤ ‖u' - u₀‖ ^ 2) :
    ConicallyDependent u u₀ := by
  by_cases hu₀ : u₀ = 0
  · rw [hu₀]; exact conicallyDependent_zero_right u
  · have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
    let u' : X := (‖u‖ / ‖u₀‖) • u₀
    have hu'_norm : ‖u'‖ = ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ hu₀_pos.ne']
    have hsub := hmin u' hu'_norm
    rw [norm_sub_sq_real, norm_sub_sq_real, hu'_norm] at hsub
    have hu'_inner : ⟪u', u₀⟫ = ‖u‖ * ‖u₀‖ := by
      dsimp [u']; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, sq,
        ← mul_assoc, mul_div_cancel_right₀ _ hu₀_pos.ne']
    exact inner_eq_norm_mul_norm_iff_conicallyDependent.mp
      (le_antisymm (real_inner_le_norm u u₀) (by linarith))

private lemma exists_ne_zero_mem_iInter_ker {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X)
    (F : Finset (StrongDual ℝ X)) :
    ∃ v : X, v ≠ 0 ∧ ∀ f ∈ F, f v = 0 := by
  by_contra h
  push Not at h
  let T : X →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun x f ↦ f.1 x
      map_add' := fun x y ↦ by ext f; exact f.1.map_add x y
      map_smul' := fun c x ↦ by ext f; exact f.1.map_smul c x }
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨f, hf, hfx⟩ := h x hx0
    exact hfx (congrFun hx ⟨f, hf⟩)
  exact hinf (Module.Finite.of_injective T hT)

end Helpers

/-! ### Proposition 2.1: Topology, Prox-Regularity, and Local Projection -/

section Proposition2_1

/-- The rectangular hyperbolic paraboloid $C_\alpha$ is norm-closed. -/
theorem isClosed_hyperParaboloid (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (α : ℝ) : IsClosed (hyperParaboloid X hβ α) := by
  have hcont : Continuous fun z : BetaSpace X hβ ↦
      ⟪projX X hβ z, projY X hβ z⟫ - α * projGamma X hβ z :=
    ((projX X hβ).continuous.inner (projY X hβ).continuous).sub
      (continuous_const.mul (projGamma X hβ).continuous)
  rw [show hyperParaboloid X hβ α =
      (fun z : BetaSpace X hβ ↦
        ⟪projX X hβ z, projY X hβ z⟫ - α * projGamma X hβ z) ⁻¹' {0} by
    ext z; simp [mem_hyperParaboloid_iff, sub_eq_zero, projX, projY, projGamma]]
  exact isClosed_singleton.preimage hcont

/-- The standard rectangular hyperbolic paraboloid $\widetilde{C}_\alpha$ is norm-closed. -/
theorem isClosed_stdHyperParaboloid (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (α : ℝ) : IsClosed (stdHyperParaboloid X hβ α) := by
  have hcont : Continuous fun z : BetaSpace X hβ ↦
      ‖projX X hβ z‖ ^ 2 - ‖projY X hβ z‖ ^ 2 - 2 * α * projGamma X hβ z :=
    (((projX X hβ).continuous.norm.pow 2).sub ((projY X hβ).continuous.norm.pow 2)).sub
      (continuous_const.mul (projGamma X hβ).continuous)
  rw [show stdHyperParaboloid X hβ α =
      (fun z : BetaSpace X hβ ↦
        ‖projX X hβ z‖ ^ 2 - ‖projY X hβ z‖ ^ 2 - 2 * α * projGamma X hβ z) ⁻¹' {0} by
    ext z; simp [mem_stdHyperParaboloid_iff, sub_eq_zero, projX, projY, projGamma]]
  exact isClosed_singleton.preimage hcont

/-- In an infinite-dimensional inner product space, $C_\alpha$ is weakly dense in
`BetaSpace X hβ`. -/
theorem closure_toWeakSpace_hyperParaboloid_eq_univ {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    closure (toWeakSpace ℝ (BetaSpace X hβ) '' hyperParaboloid X hβ α) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro w; rw [mem_closure_iff_nhds]; intro U hU
  let z₀ : BetaSpace X hβ := (toWeakSpace ℝ (BetaSpace X hβ)).symm w
  rw [show w = toWeakSpace ℝ (BetaSpace X hβ) z₀ from
    ((toWeakSpace ℝ (BetaSpace X hβ)).apply_symm_apply w).symm] at hU
  let p : SeminormFamily ℝ (WeakSpace ℝ (BetaSpace X hβ)) (StrongDual ℝ (BetaSpace X hβ)) :=
    (topDualPairing ℝ (BetaSpace X hβ)).flip.toSeminormFamily
  have hp : WithSeminorms p :=
    LinearMap.weakBilin_withSeminorms (topDualPairing ℝ (BetaSpace X hβ)).flip
  have hcont_add : Continuous fun u : WeakSpace ℝ (BetaSpace X hβ) ↦
      u + toWeakSpace ℝ (BetaSpace X hβ) z₀ :=
    (WeakBilin.instContinuousAdd (topDualPairing ℝ (BetaSpace X hβ)).flip).continuous_add.comp
      (continuous_id.prodMk continuous_const)
  have hU_zero : (fun u : WeakSpace ℝ (BetaSpace X hβ) ↦
      u + toWeakSpace ℝ (BetaSpace X hβ) z₀) ⁻¹' U ∈ 𝓝 (0 : WeakSpace ℝ (BetaSpace X hβ)) :=
    hcont_add.continuousAt.preimage_mem_nhds (by simpa only [zero_add] using hU)
  obtain ⟨V, hV_mem, hV_sub⟩ := hp.hasBasis.mem_iff.mp hU_zero
  obtain ⟨F, ε, hε_pos, hV_eq⟩ := p.basisSets_iff.mp hV_mem
  classical
  let G : Finset (StrongDual ℝ X) :=
    F.image (fun f ↦ f.comp (injX X hβ)) ∪ F.image (fun f ↦ f.comp (injY X hβ)) ∪
      {innerSL ℝ z₀.x, innerSL ℝ z₀.y}
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_mem_iInter_ker hinf G
  let e : X := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_pos_iff.mpr hv_ne).ne']
  have he_ker : ∀ g ∈ G, g e = 0 := fun g hg ↦ by
    change g (‖v‖⁻¹ • v) = 0; rw [map_smul, smul_eq_mul, hv_ker g hg, mul_zero]
  have hzx : ⟪z₀.x, e⟫ = 0 := he_ker (innerSL ℝ z₀.x) (by simp [G])
  have hzy : ⟪z₀.y, e⟫ = 0 := he_ker (innerSL ℝ z₀.y) (by simp [G])
  let c : ℝ := α * z₀.γ - ⟪z₀.x, z₀.y⟫
  let z : BetaSpace X hβ := ⟨z₀.x + e, z₀.y + c • e, z₀.γ⟩
  have hz_mem : z ∈ hyperParaboloid X hβ α := by
    rw [mem_hyperParaboloid_iff]; change ⟪z₀.x + e, z₀.y + c • e⟫ = α * z₀.γ
    have h1 : ⟪z₀.x, c • e⟫ = 0 := by rw [real_inner_smul_right, hzx, mul_zero]
    have h2 : ⟪e, z₀.y⟫ = 0 := by rw [real_inner_comm, hzy]
    have h3 : ⟪e, c • e⟫ = c := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
    rw [inner_add_left, inner_add_right, inner_add_right, h1, h2, h3, add_zero, zero_add]
    dsimp [c]; ring
  have hz_diff : z - z₀ = injX X hβ e + c • injY X hβ e := by ext <;> simp [z, injX, injY]
  have hdiff_V : (toWeakSpace ℝ (BetaSpace X hβ) z - toWeakSpace ℝ _ z₀) ∈ V := by
    rw [hV_eq, Seminorm.ball_finset_sup_eq_iInter _ _ _ hε_pos]
    simp only [Set.mem_iInter, Seminorm.mem_ball_zero]
    intro f hf
    have hfx : f (injX X hβ e) = 0 := he_ker (f.comp (injX X hβ))
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)))
    have hfy : f (injY X hβ e) = 0 := he_ker (f.comp (injY X hβ))
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
    have hval : p f (toWeakSpace ℝ (BetaSpace X hβ) z - toWeakSpace ℝ _ z₀) = ‖f (z - z₀)‖ := by
      rw [← map_sub]; rfl
    have hf_diff : f (z - z₀) = 0 := by
      rw [hz_diff, map_add, f.map_smul c, smul_eq_mul, hfx, hfy, mul_zero, add_zero]
    rw [hval, hf_diff, norm_zero]; exact hε_pos
  exact ⟨toWeakSpace ℝ (BetaSpace X hβ) z,
    by simpa only [Set.mem_preimage, sub_add_cancel] using hV_sub hdiff_V,
    Set.mem_image_of_mem _ hz_mem⟩

/-- In an infinite-dimensional inner product space, $C_\alpha$ is not weakly closed. -/
theorem not_isClosed_toWeakSpace_hyperParaboloid {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    ¬ IsClosed (toWeakSpace ℝ (BetaSpace X hβ) '' hyperParaboloid X hβ α) := by
  intro hcl
  have huniv : toWeakSpace ℝ (BetaSpace X hβ) '' hyperParaboloid X hβ α = Set.univ := by
    rw [← hcl.closure_eq, closure_toWeakSpace_hyperParaboloid_eq_univ hinf hβ α]
  have hmem : ∀ z : BetaSpace X hβ, z ∈ hyperParaboloid X hβ α := fun z ↦ by
    rcases (huniv ▸ Set.mem_univ (toWeakSpace ℝ (BetaSpace X hβ) z)) with ⟨z', hz', heq⟩
    rwa [(toWeakSpace ℝ (BetaSpace X hβ)).injective heq] at hz'
  by_cases hα : α = 0
  · subst hα
    obtain ⟨e, he, _⟩ := exists_ne_zero_mem_iInter_ker hinf ∅
    have hcontra := mem_hyperParaboloid_iff.mp (hmem ⟨e, e, 0⟩)
    change ⟪e, e⟫ = 0 * 0 at hcontra
    rw [mul_zero, real_inner_self_eq_norm_sq] at hcontra
    exact he (norm_eq_zero.mp (sq_eq_zero_iff.mp hcontra))
  · have hcontra := mem_hyperParaboloid_iff.mp (hmem ⟨0, 0, 1⟩)
    change ⟪(0 : X), (0 : X)⟫ = α * 1 at hcontra
    rw [inner_zero_left, mul_one] at hcontra; exact hα hcontra.symm

/-- For $\alpha \neq 0$, $C_\alpha$ is an embedded $C^2$ submanifold around every point. -/
theorem hyperParaboloid_isSubmanifoldAround {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0)
    {z : BetaSpace X hβ} (hz : z ∈ hyperParaboloid X hβ α) :
    VariationalAnalysis.IsSubmanifoldAround 2 (hyperParaboloid X hβ α) z := by
  let ι1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  let φ : BetaSpace X hβ → ℝ := fun u ↦ ⟪projX X hβ u, projY X hβ u⟫ - α * projGamma X hβ u
  let Ψ : BetaSpace X hβ → EuclideanSpace ℝ (Fin 1) := fun u ↦ ι1 (φ u)
  have hι1_zero : ∀ r : ℝ, ι1 r = 0 ↔ r = 0 := fun r ↦ by
    rw [show ι1 r = r • PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl, smul_eq_zero,
      PiLp.single_eq_zero_iff]; simp
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((projX X hβ).contDiff.inner ℝ (projY X hβ).contDiff).sub
      (contDiff_const.mul (projGamma X hβ).contDiff)
  have hMV : hyperParaboloid X hβ α ∩ Set.univ = {u ∈ Set.univ | Ψ u = 0} := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq, true_and, Ψ,
      hι1_zero, φ, mem_hyperParaboloid_iff, sub_eq_zero]; rfl
  refine ⟨hz, 1, Set.univ, Ψ, isOpen_univ, Set.mem_univ z,
    (ι1.contDiff.comp hφ_cd).contDiffOn, hMV, fun u _ y ↦ ?_⟩
  let Dφ : BetaSpace X hβ →L[ℝ] ℝ :=
    fderivInnerCLM ℝ (projX X hβ u, projY X hβ u) ∘L (projX X hβ).prod (projY X hβ) -
      α • projGamma X hβ
  have hfd_φ : HasFDerivAt φ Dφ u :=
    (((projX X hβ).hasFDerivAt (x := u)).inner ℝ ((projY X hβ).hasFDerivAt (x := u))).sub
      (((projGamma X hβ).hasFDerivAt (x := u)).const_smul α)
  have hfd_Ψ : HasFDerivAt Ψ (ι1.comp Dφ) u := ι1.hasFDerivAt.comp u hfd_φ
  rw [hfd_Ψ.fderiv]
  let w : BetaSpace X hβ := ⟨0, 0, -(y 0 / α)⟩
  refine ⟨w, ?_⟩
  have hval : Dφ w = y 0 := by
    have hprod : ((projX X hβ).prod (projY X hβ)) w = 0 := rfl
    have hpg : projGamma X hβ w = -(y 0 / α) := rfl
    simp only [Dφ, sub_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      hprod, map_zero, hpg, zero_sub]
    field_simp [hα]
  rw [ContinuousLinearMap.comp_apply, hval]
  ext i; fin_cases i
  simp only [ι1, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  rw [Fin.zero_eta, WithLp.ofLp_smul, Pi.smul_apply,
    show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = PiLp.single 2 0 1 from rfl,
    PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]

/-- When $X$ is complete and $\alpha \neq 0$, $C_\alpha$ is prox-regular at every point. -/
theorem hyperParaboloid_isProxRegularSetAt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0)
    {z : BetaSpace X hβ} (hz : z ∈ hyperParaboloid X hβ α) :
    VariationalAnalysis.IsProxRegularSetAt (hyperParaboloid X hβ α) z :=
  (hyperParaboloid_isSubmanifoldAround hα hz).isProxRegularSetAt

/-- Local Lipschitz metric projection and proximal-normal characterization around every point of
$C_\alpha$ in a Hilbert space when $\alpha \neq 0$. -/
theorem hyperParaboloid_exists_proxNormal_nhds {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0)
    {z : BetaSpace X hβ} (hz : z ∈ hyperParaboloid X hβ α) :
    ∃ (V : Set (BetaSpace X hβ)) (L : ℝ≥0) (P : BetaSpace X hβ → BetaSpace X hβ),
      IsOpen V ∧ z ∈ V ∧
        (∀ u ∈ V, VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) u = {P u}) ∧
        LipschitzOnWith L P V ∧
        (∀ u ∈ V, P u ∈ hyperParaboloid X hβ α ∩ V) ∧
        (∀ x ∈ hyperParaboloid X hβ α ∩ V, ∀ v ∈ V,
          v - x ∈ VariationalAnalysis.innerLimitingNormalCone (hyperParaboloid X hβ α) x ↔
            x = P v) :=
  (hyperParaboloid_isProxRegularSetAt hα hz).exists_proxNormal_nhds_of_complete

/-- Every point of $C_\alpha$ admits an open neighborhood on which the metric projection onto
$C_\alpha$ is single-valued. -/
theorem hyperParaboloid_exists_unique_nearestPts_nhds {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0)
    {z : BetaSpace X hβ} (hz : z ∈ hyperParaboloid X hβ α) :
    ∃ V : Set (BetaSpace X hβ), IsOpen V ∧ z ∈ V ∧
      ∀ u ∈ V, ∃! p, p ∈ VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) u :=
  (hyperParaboloid_isProxRegularSetAt hα hz).exists_isOpen_existsUnique_mem_nearestPts

end Proposition2_1

/-! ### Proposition 2.2: Unitary Rotation Transformation -/

section Proposition2_2

/-- The adjoint of the $\pi/4$ rotation operator $A$ equals its inverse $A^{-1}$. -/
theorem rotOp_adjoint (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {β : ℝ} (hβ : 0 < β) :
    (rotOp X hβ).toLinearIsometry.toContinuousLinearMap.adjoint =
      (rotOp X hβ).symm.toLinearIsometry.toContinuousLinearMap := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro a b
  change ⟪(rotOp X hβ).symm a, b⟫ = ⟪a, rotOp X hβ b⟫
  rw [← (rotOp X hβ).inner_map_map ((rotOp X hβ).symm a) b, LinearIsometryEquiv.apply_symm_apply]

/-- $A \circ A^\intercal = \mathrm{id}$. -/
theorem rotOp_comp_adjoint (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {β : ℝ} (hβ : 0 < β) :
    (rotOp X hβ).toLinearIsometry.toContinuousLinearMap.comp
        (rotOp X hβ).toLinearIsometry.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ (BetaSpace X hβ) := by
  rw [rotOp_adjoint]; ext1 z; exact (rotOp X hβ).apply_symm_apply z

/-- $A^\intercal \circ A = \mathrm{id}$. -/
theorem adjoint_comp_rotOp (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {β : ℝ} (hβ : 0 < β) :
    (rotOp X hβ).toLinearIsometry.toContinuousLinearMap.adjoint.comp
        (rotOp X hβ).toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (BetaSpace X hβ) := by
  rw [rotOp_adjoint]; ext1 z; exact (rotOp X hβ).symm_apply_apply z

private lemma rotOp_mem_hyperParaboloid_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} {α : ℝ} {z : BetaSpace X hβ} :
    rotOp X hβ z ∈ hyperParaboloid X hβ α ↔ z ∈ stdHyperParaboloid X hβ α := by
  rw [mem_hyperParaboloid_iff, mem_stdHyperParaboloid_iff, rotOp_apply]; dsimp only
  have hcomm : ⟪z.y, z.x⟫ = ⟪z.x, z.y⟫ := real_inner_comm _ _
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hcomm,
    show ∀ a b c d : ℝ, a * (a * (b + c - (c + d))) = (a * a) * (b - d) from fun _ _ _ _ ↦ by
      ring, h2]
  constructor <;> intro h <;> linarith

/-- $A(\widetilde{C}_\alpha) = C_\alpha$. -/
theorem rotOp_image_stdHyperParaboloid (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    rotOp X hβ '' stdHyperParaboloid X hβ α = hyperParaboloid X hβ α := by
  ext w; rw [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact rotOp_mem_hyperParaboloid_iff.mpr hz
  · intro hw
    refine ⟨(rotOp X hβ).symm w, rotOp_mem_hyperParaboloid_iff.mp ?_,
      (rotOp X hβ).apply_symm_apply w⟩
    rwa [(rotOp X hβ).apply_symm_apply w]

/-- $A^{-1}(C_\alpha) = \widetilde{C}_\alpha$. -/
theorem rotOp_symm_image_hyperParaboloid (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    (rotOp X hβ).symm '' hyperParaboloid X hβ α = stdHyperParaboloid X hβ α := by
  rw [← rotOp_image_stdHyperParaboloid X hβ α]; ext z; rw [Set.mem_image]
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; rwa [(rotOp X hβ).symm_apply_apply u]
  · intro hz; exact ⟨rotOp X hβ z, ⟨z, hz, rfl⟩, (rotOp X hβ).symm_apply_apply z⟩

/-- Projection transformation formula $P_{C_\alpha}(z_0) = A(P_{\widetilde{C}_\alpha}(A^{-1} z_0))$.
-/
theorem nearestPts_hyperParaboloid_eq_rotOp_image {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} (α : ℝ) (z₀ : BetaSpace X hβ) :
    VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀ =
      rotOp X hβ ''
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ((rotOp X hβ).symm z₀) := by
  let A := rotOp X hβ
  ext y; rw [Set.mem_image]
  constructor
  · intro hy; rw [VariationalAnalysis.mem_nearestPts_iff] at hy
    refine ⟨A.symm y, VariationalAnalysis.mem_nearestPts_iff.mpr ⟨?_, fun w hw ↦ ?_⟩,
      A.apply_symm_apply y⟩
    · refine rotOp_mem_hyperParaboloid_iff.mp ?_
      change A (A.symm y) ∈ hyperParaboloid X hβ α; rw [A.apply_symm_apply]; exact hy.1
    · calc dist (A.symm z₀) (A.symm y) = dist z₀ y := A.symm.dist_map z₀ y
        _ ≤ dist z₀ (A w) := hy.2 (A w) (rotOp_mem_hyperParaboloid_iff.mpr hw)
        _ = dist (A.symm z₀) w := by rw [← A.dist_map (A.symm z₀) w, A.apply_symm_apply]
  · rintro ⟨u, hu, rfl⟩; rw [VariationalAnalysis.mem_nearestPts_iff] at hu ⊢
    refine ⟨rotOp_mem_hyperParaboloid_iff.mpr hu.1, fun w hw ↦ ?_⟩
    have hsw : A.symm w ∈ stdHyperParaboloid X hβ α := by
      refine rotOp_mem_hyperParaboloid_iff.mp ?_
      change A (A.symm w) ∈ hyperParaboloid X hβ α; rw [A.apply_symm_apply]; exact hw
    calc dist z₀ (A u) = dist (A.symm z₀) u := by
          rw [← A.dist_map (A.symm z₀) u, A.apply_symm_apply]
      _ ≤ dist (A.symm z₀) (A.symm w) := hu.2 (A.symm w) hsw
      _ = dist z₀ w := A.symm.dist_map z₀ w

end Proposition2_2

/-! ### Proposition 2.3: Conical Dependence, Existence, and Scalar Reduction -/

section Proposition2_3

/-- Supplementary example on `EuclideanSpace ℝ (Fin 2)` at $z_0 = ((1, 0), (0, 1), 1)$ with
$\alpha = \beta = 1$ showing that conical dependence does not hold in general for $P_{C_\alpha}$
(in contrast to $P_{\widetilde{C}_\alpha}$ in Proposition 2.3). -/
theorem prop2_3_hyperParaboloid_conical_counterexample :
    let hβ : (0 : ℝ) < 1 := by norm_num
    let z₀ : BetaSpace (EuclideanSpace ℝ (Fin 2)) hβ :=
      ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, 1⟩
    (VariationalAnalysis.nearestPts
        (hyperParaboloid (EuclideanSpace ℝ (Fin 2)) hβ 1) z₀).Nonempty ∧
      ∀ z ∈ VariationalAnalysis.nearestPts
        (hyperParaboloid (EuclideanSpace ℝ (Fin 2)) hβ 1) z₀,
        ¬ (ConicallyDependent z.x z₀.x ∧ ConicallyDependent z.y z₀.y) := by
  intro hβ z₀
  let E2 := EuclideanSpace ℝ (Fin 2)
  let w : BetaSpace E2 hβ := ⟨WithLp.toLp 2 ![1, 1 / 2], WithLp.toLp 2 ![1 / 2, 1], 1⟩
  have hw_mem : w ∈ hyperParaboloid E2 hβ 1 := by
    rw [mem_hyperParaboloid_iff]; change ⟪w.x, w.y⟫ = 1 * 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w]; norm_num
  have hw_dist_sq : ‖w - z₀‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [BetaSpace.norm_sq_eq]; simp only [BetaSpace.sub_x, BetaSpace.sub_y, BetaSpace.sub_γ]
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖w.x 0 - z₀.x 0‖ ^ 2 + ‖w.x 1 - z₀.x 1‖ ^ 2 +
        (‖w.y 0 - z₀.y 0‖ ^ 2 + ‖w.y 1 - z₀.y 1‖ ^ 2) + 1 ^ 2 * |w.γ - z₀.γ| ^ 2 = 1 / 2
    simp [w, z₀]; norm_num
  refine ⟨VariationalAnalysis.nonempty_nearestPts_of_isClosed ⟨w, hw_mem⟩
      (isClosed_hyperParaboloid E2 hβ 1) z₀, fun z hz ⟨hcx, hcy⟩ ↦ ?_⟩
  rw [VariationalAnalysis.mem_nearestPts_iff] at hz; rw [conicallyDependent_iff] at hcx hcy
  have hzx1 : z.x 1 = 0 := by
    rcases hcx with ⟨s, _, heq | heq⟩
    · simpa [z₀] using congrArg (fun u : E2 ↦ u 1) heq
    · have h0 := congrArg (fun u : E2 ↦ u 0) heq; have h1 := congrArg (fun u : E2 ↦ u 1) heq
      simp only [z₀, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
        at h0 h1
      exact (mul_eq_zero.mp h1.symm).resolve_left fun hs0 ↦ by simp [hs0] at h0
  have hzy0 : z.y 0 = 0 := by
    rcases hcy with ⟨s, _, heq | heq⟩
    · simpa [z₀] using congrArg (fun u : E2 ↦ u 0) heq
    · have h0 := congrArg (fun u : E2 ↦ u 0) heq; have h1 := congrArg (fun u : E2 ↦ u 1) heq
      simp only [z₀, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
        at h0 h1
      exact (mul_eq_zero.mp h0.symm).resolve_left fun hs0 ↦ by simp [hs0] at h1
  have hz_gamma : z.γ = 0 := by
    have hmem := hz.1; rw [mem_hyperParaboloid_iff, one_mul, PiLp.inner_apply, Fin.sum_univ_two]
      at hmem
    simp only [RCLike.inner_apply, conj_trivial, hzx1, hzy0, mul_zero, zero_mul, add_zero] at hmem
    exact hmem.symm
  have hz_dist_sq : 1 ≤ ‖z - z₀‖ ^ 2 := by
    rw [BetaSpace.norm_sq_eq]
    simp only [BetaSpace.sub_x, BetaSpace.sub_y, BetaSpace.sub_γ, hz_gamma]
    norm_num [z₀]; linarith [sq_nonneg ‖z.x - z₀.x‖, sq_nonneg ‖z.y - z₀.y‖]
  have hdist : dist z₀ z ≤ dist z₀ w := hz.2 w hw_mem
  rw [dist_comm z₀ z, dist_comm z₀ w, dist_eq_norm, dist_eq_norm] at hdist
  linarith [pow_le_pow_left₀ (norm_nonneg (z - z₀)) hdist 2]

/-- Joint non-vacuity witness showing all standing assumptions hold simultaneously on
`lp (fun _ : ℕ ↦ ℝ) 2` with $\alpha = \beta = 1$. -/
theorem prop2_3_standing_hypotheses_nonempty :
    Nonempty (NormedAddCommGroup (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      Nonempty (InnerProductSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧ Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧ (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < (1 : ℝ) := by
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, ?_,
    VariationalAnalysis.not_finiteDimensional_lp_two_nat, one_ne_zero, zero_lt_one⟩
  refine ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h; simp at h0

/-- Any nearest point in $\widetilde{C}_\alpha$ to $(u_0, v_0, \gamma_0)$ has components conically
dependent on $u_0$ and $v_0$. -/
theorem conicallyDependent_of_mem_nearestPts_stdHyperParaboloid {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} {α : ℝ} {z₀ z : BetaSpace X hβ}
    (hz : z ∈ VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀) :
    ConicallyDependent z.x z₀.x ∧ ConicallyDependent z.y z₀.y := by
  rw [VariationalAnalysis.mem_nearestPts_iff] at hz
  refine ⟨conicallyDependent_of_norm_sq_le fun u' hu' ↦ ?_,
      conicallyDependent_of_norm_sq_le fun v' hv' ↦ ?_⟩
  · have hmem : (⟨u', z.y, z.γ⟩ : BetaSpace X hβ) ∈ stdHyperParaboloid X hβ α := by
      rw [mem_stdHyperParaboloid_iff]; change ‖u'‖ ^ 2 - ‖z.y‖ ^ 2 = 2 * α * z.γ
      rw [hu']; exact mem_stdHyperParaboloid_iff.mp hz.1
    have hdist := hz.2 _ hmem
    rw [dist_comm z₀ z, dist_comm z₀ _, dist_eq_norm, dist_eq_norm] at hdist
    have hsq := pow_le_pow_left₀ (norm_nonneg (z - z₀)) hdist 2
    rw [BetaSpace.norm_sq_eq, BetaSpace.norm_sq_eq] at hsq
    simp only [BetaSpace.sub_x, BetaSpace.sub_y, BetaSpace.sub_γ] at hsq; linarith
  · have hmem : (⟨z.x, v', z.γ⟩ : BetaSpace X hβ) ∈ stdHyperParaboloid X hβ α := by
      rw [mem_stdHyperParaboloid_iff]; change ‖z.x‖ ^ 2 - ‖v'‖ ^ 2 = 2 * α * z.γ
      rw [hv']; exact mem_stdHyperParaboloid_iff.mp hz.1
    have hdist := hz.2 _ hmem
    rw [dist_comm z₀ z, dist_comm z₀ _, dist_eq_norm, dist_eq_norm] at hdist
    have hsq := pow_le_pow_left₀ (norm_nonneg (z - z₀)) hdist 2
    rw [BetaSpace.norm_sq_eq, BetaSpace.norm_sq_eq] at hsq
    simp only [BetaSpace.sub_x, BetaSpace.sub_y, BetaSpace.sub_γ] at hsq; linarith

/-- Lower bound relating the two-variable scalar objective to `stdProjObj` on
$\widetilde{C}_\alpha$. -/
theorem scalarObj_le_stdProjObj_of_mem {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0) (z₀ : BetaSpace X hβ) {z : BetaSpace X hβ}
    (hz : z ∈ stdHyperParaboloid X hβ α) :
    scalarObj α β ‖z₀.x‖ ‖z₀.y‖ z₀.γ ‖z.x‖ ‖z.y‖ ≤ stdProjObj hβ z₀ z := by
  rw [scalarObj_def, stdProjObj_apply]
  have hγ : (‖z.x‖ ^ 2 - ‖z.y‖ ^ 2) / (2 * α) = z.γ := by
    rw [mem_stdHyperParaboloid_iff.mp hz]; field_simp [hα]
  rw [hγ, sq_abs, norm_sub_sq_real, norm_sub_sq_real]
  linarith [real_inner_le_norm z.x z₀.x, real_inner_le_norm z.y z₀.y]

/-- Equality between the scalar objective and `stdProjObj` on $\widetilde{C}_\alpha$ holds if
and only if the components are conically dependent. -/
theorem scalarObj_eq_stdProjObj_iff_of_mem {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0) (z₀ : BetaSpace X hβ)
    {z : BetaSpace X hβ} (hz : z ∈ stdHyperParaboloid X hβ α) :
    scalarObj α β ‖z₀.x‖ ‖z₀.y‖ z₀.γ ‖z.x‖ ‖z.y‖ = stdProjObj hβ z₀ z ↔
      ConicallyDependent z.x z₀.x ∧ ConicallyDependent z.y z₀.y := by
  rw [scalarObj_def, stdProjObj_apply]
  have hγ : (‖z.x‖ ^ 2 - ‖z.y‖ ^ 2) / (2 * α) = z.γ := by
    rw [mem_stdHyperParaboloid_iff.mp hz]; field_simp [hα]
  rw [hγ, sq_abs, norm_sub_sq_real, norm_sub_sq_real]
  have hx_le := real_inner_le_norm z.x z₀.x; have hy_le := real_inner_le_norm z.y z₀.y
  constructor
  · intro heq
    exact ⟨inner_eq_norm_mul_norm_iff_conicallyDependent.mp (by linarith),
      inner_eq_norm_mul_norm_iff_conicallyDependent.mp (by linarith)⟩
  · rintro ⟨hcx, hcy⟩
    rw [inner_eq_norm_mul_norm_iff_conicallyDependent.mpr hcx,
      inner_eq_norm_mul_norm_iff_conicallyDependent.mpr hcy]; ring

private lemma exists_norm_eq_of_nontrivial {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] (v₀ : X) {r : ℝ} (hr : 0 ≤ r) :
    ∃ v : X, ‖v‖ = r ∧ ConicallyDependent v v₀ := by
  by_cases hv₀ : v₀ = 0
  · subst hv₀; obtain ⟨w, hw⟩ := exists_ne (0 : X)
    refine ⟨(r / ‖w‖) • w, ?_, conicallyDependent_zero_right _⟩
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_pos_iff.mpr hw).ne']
  · refine ⟨(r / ‖v₀‖) • v₀, ?_, conicallyDependent_iff.mpr
      ⟨r / ‖v₀‖, div_nonneg hr (norm_nonneg _), Or.inl rfl⟩⟩
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_pos_iff.mpr hv₀).ne']

/-- Realization of arbitrary nonnegative norms `(a, b)` by a point in $\widetilde{C}_\alpha$
conically dependent on `z₀`. -/
theorem exists_stdHyperParaboloid_of_norms {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0)
    (z₀ : BetaSpace X hβ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z ∈ stdHyperParaboloid X hβ α,
      ‖z.x‖ = a ∧ ‖z.y‖ = b ∧ ConicallyDependent z.x z₀.x ∧ ConicallyDependent z.y z₀.y ∧
        stdProjObj hβ z₀ z = scalarObj α β ‖z₀.x‖ ‖z₀.y‖ z₀.γ a b := by
  obtain ⟨u, hu_norm, hu_con⟩ := exists_norm_eq_of_nontrivial z₀.x ha
  obtain ⟨v, hv_norm, hv_con⟩ := exists_norm_eq_of_nontrivial z₀.y hb
  let z : BetaSpace X hβ := ⟨u, v, (a ^ 2 - b ^ 2) / (2 * α)⟩
  have hz_mem : z ∈ stdHyperParaboloid X hβ α := by
    rw [mem_stdHyperParaboloid_iff]; change ‖u‖ ^ 2 - ‖v‖ ^ 2 = 2 * α * ((a ^ 2 - b ^ 2) / (2 * α))
    rw [hu_norm, hv_norm]; field_simp [hα]
  have hobj : stdProjObj hβ z₀ z = scalarObj α β ‖z₀.x‖ ‖z₀.y‖ z₀.γ a b := by
    rw [← hu_norm, ← hv_norm]
    exact ((scalarObj_eq_stdProjObj_iff_of_mem hα z₀ hz_mem).mpr ⟨hu_con, hv_con⟩).symm
  exact ⟨z, hz_mem, hu_norm, hv_norm, hu_con, hv_con, hobj⟩

private lemma exists_isMinOn_scalarObj {α β a₀ b₀ γ₀ : ℝ} :
    ∃ p ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
      IsMinOn (fun q : ℝ × ℝ ↦ scalarObj α β a₀ b₀ γ₀ q.1 q.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) p := by
  let F : ℝ × ℝ → ℝ := fun q ↦ scalarObj α β a₀ b₀ γ₀ q.1 q.2
  let M : ℝ := F (0, 0)
  have hM_nonneg : 0 ≤ M := by
    dsimp [F, M]; rw [scalarObj_def]; positivity
  let R : ℝ := max (max a₀ b₀) 0 + √M + 1
  have hR_pos : 0 ≤ R := by linarith [le_max_right (max a₀ b₀) 0, Real.sqrt_nonneg M]
  let K : Set (ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc 0 R
  have hF_cont : Continuous F := by dsimp [F]; simp only [scalarObj_def]; fun_prop
  obtain ⟨p, hpK, hpmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(0, 0), ⟨le_rfl, hR_pos⟩, ⟨le_rfl, hR_pos⟩⟩ hF_cont.continuousOn
  refine ⟨p, ⟨hpK.1.1, hpK.2.1⟩, isMinOn_iff.mpr fun q hq ↦ ?_⟩
  by_cases hqK : q ∈ K
  · exact hpmin hqK
  · have hq_gt : R < q.1 ∨ R < q.2 := by
      by_contra hle; push Not at hle; exact hqK ⟨⟨hq.1, hle.1⟩, ⟨hq.2, hle.2⟩⟩
    have hM_lt : M < (q.1 - a₀) ^ 2 + (q.2 - b₀) ^ 2 := by
      rcases hq_gt with h1 | h2
      · have hdiff : √M < q.1 - a₀ := by linarith [(le_max_left a₀ b₀).trans (le_max_left _ 0)]
        nlinarith [Real.sqrt_nonneg M, Real.sq_sqrt hM_nonneg, sq_nonneg (q.2 - b₀)]
      · have hdiff : √M < q.2 - b₀ := by linarith [(le_max_right a₀ b₀).trans (le_max_left _ 0)]
        nlinarith [Real.sqrt_nonneg M, Real.sq_sqrt hM_nonneg, sq_nonneg (q.1 - a₀)]
    have hMq : M < F q := by
      dsimp [F]; rw [scalarObj_def]
      linarith [show 0 ≤ β ^ 2 * ((q.1 ^ 2 - q.2 ^ 2) / (2 * α) - γ₀) ^ 2 by positivity]
    exact (hpmin ⟨⟨le_rfl, hR_pos⟩, ⟨le_rfl, hR_pos⟩⟩).trans hMq.le

/-- Every point of `BetaSpace X hβ` has a nearest point in $\widetilde{C}_\alpha$ when
$\alpha \neq 0$. -/
theorem nearestPts_stdHyperParaboloid_nonempty {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0) (z₀ : BetaSpace X hβ) :
    (VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀).Nonempty := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · refine ⟨0, VariationalAnalysis.mem_nearestPts_iff.mpr ⟨by simp [mem_stdHyperParaboloid_iff],
        fun w hw ↦ ?_⟩⟩
    have hwx : w.x = 0 := Subsingleton.elim _ _; have hwy : w.y = 0 := Subsingleton.elim _ _
    rw [mem_stdHyperParaboloid_iff, hwx, hwy, norm_zero, sq, mul_zero, sub_self] at hw
    have hwγ : w.γ = 0 := (mul_eq_zero.mp hw.symm).resolve_left (mul_ne_zero two_ne_zero hα)
    rw [show w = 0 from BetaSpace.ext hwx hwy hwγ]
  · obtain ⟨p, hp_mem, hp_min⟩ :=
      exists_isMinOn_scalarObj (α := α) (β := β) (a₀ := ‖z₀.x‖) (b₀ := ‖z₀.y‖) (γ₀ := z₀.γ)
    obtain ⟨z, hz_mem, _, _, _, _, hz_obj⟩ :=
      exists_stdHyperParaboloid_of_norms hα z₀ hp_mem.1 hp_mem.2
    refine ⟨z, VariationalAnalysis.mem_nearestPts_iff.mpr ⟨hz_mem, fun w hw ↦ ?_⟩⟩
    have hsc := isMinOn_iff.mp hp_min (‖w.x‖, ‖w.y‖) ⟨norm_nonneg _, norm_nonneg _⟩
    have hobj : stdProjObj hβ z₀ z ≤ stdProjObj hβ z₀ w :=
      hz_obj.le.trans (hsc.trans (scalarObj_le_stdProjObj_of_mem hα z₀ hw))
    rw [stdProjObj_def, stdProjObj_def] at hobj
    rw [dist_comm z₀ z, dist_comm z₀ w, dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hobj

/-- Every point of `BetaSpace X hβ` has a nearest point in $C_\alpha$ when $\alpha \neq 0$. -/
theorem nearestPts_hyperParaboloid_nonempty {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0) (z₀ : BetaSpace X hβ) :
    (VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀).Nonempty := by
  rw [nearestPts_hyperParaboloid_eq_rotOp_image]
  exact (nearestPts_stdHyperParaboloid_nonempty hα ((rotOp X hβ).symm z₀)).image _

/-- Complete characterization of nearest points onto $\widetilde{C}_\alpha$ via conical
dependence and the reduced two-variable scalar objective. -/
theorem mem_nearestPts_stdHyperParaboloid_iff_of_nontrivial {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {β : ℝ} {hβ : 0 < β} {α : ℝ} (hα : α ≠ 0)
    {z₀ z : BetaSpace X hβ} :
    z ∈ VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ ↔
      z ∈ stdHyperParaboloid X hβ α ∧
        ConicallyDependent z.x z₀.x ∧ ConicallyDependent z.y z₀.y ∧
        IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β ‖z₀.x‖ ‖z₀.y‖ z₀.γ p.1 p.2)
          (Set.Ici 0 ×ˢ Set.Ici 0) (‖z.x‖, ‖z.y‖) := by
  constructor
  · intro hz
    have hz_mem : z ∈ stdHyperParaboloid X hβ α := (VariationalAnalysis.mem_nearestPts_iff.mp hz).1
    obtain ⟨hcx, hcy⟩ := conicallyDependent_of_mem_nearestPts_stdHyperParaboloid hz
    refine ⟨hz_mem, hcx, hcy, isMinOn_iff.mpr fun p hp ↦ ?_⟩
    obtain ⟨w, hw_mem, _, _, _, _, hw_obj⟩ := exists_stdHyperParaboloid_of_norms hα z₀ hp.1 hp.2
    have hdist : dist z₀ z ≤ dist z₀ w := (VariationalAnalysis.mem_nearestPts_iff.mp hz).2 w hw_mem
    rw [dist_comm z₀ z, dist_comm z₀ w, dist_eq_norm, dist_eq_norm] at hdist
    have hsq : stdProjObj hβ z₀ z ≤ stdProjObj hβ z₀ w := by
      rw [stdProjObj_def, stdProjObj_def]; exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    linarith [(scalarObj_eq_stdProjObj_iff_of_mem hα z₀ hz_mem).mpr ⟨hcx, hcy⟩]
  · rintro ⟨hz_mem, hcx, hcy, hmin⟩
    rw [VariationalAnalysis.mem_nearestPts_iff]
    refine ⟨hz_mem, fun w hw ↦ ?_⟩
    have hz_obj := (scalarObj_eq_stdProjObj_iff_of_mem hα z₀ hz_mem).mpr ⟨hcx, hcy⟩
    have hle_sc := isMinOn_iff.mp hmin (‖w.x‖, ‖w.y‖) ⟨norm_nonneg _, norm_nonneg _⟩
    have hsq : stdProjObj hβ z₀ z ≤ stdProjObj hβ z₀ w :=
      hz_obj.symm.le.trans (hle_sc.trans (scalarObj_le_stdProjObj_of_mem hα z₀ hw))
    rw [stdProjObj_def, stdProjObj_def] at hsq
    rw [dist_comm z₀ z, dist_comm z₀ w, dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end Proposition2_3

end Papers.arxiv_2206_04878
