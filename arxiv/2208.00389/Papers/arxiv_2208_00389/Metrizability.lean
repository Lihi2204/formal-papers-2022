module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akshay Kumar and Varun Jindal, "The finest locally convex topology of an extended locally convex
space", arXiv:2208.00389 (v1), https://arxiv.org/abs/2208.00389. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2208_00389.Boundedness

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Metrizability of the Finest Locally Convex Topology $\tau_F$

This module formalizes the metrizability results from Section 5 of Kumar and Jindal:
existence of discontinuous linear functionals on infinite-dimensional metrizable locally convex
spaces (Proposition 5.9), the metrizability characterization for countable extended locally convex
spaces (Theorem 5.10), the specialization to extended normed linear spaces (Corollary 5.11), and
Examples 5.12 ($c_0$) and 5.13 (discrete extended norm on an infinite-dimensional space).

## Main declarations

- `ExtendedLocallyConvex.metrizableSpace_iff_isCountablyGenerated_nhds_zero`: a Hausdorff
  topological additive group is metrizable iff $\mathcal{N}(0)$ is countably generated.
- `ExtendedLocallyConvex.exists_not_continuous_linearMap_of_infiniteDimensional`: Proposition 5.9.
- `ExtendedLocallyConvex.metrizableSpace_flc_iff`: Theorem 5.10.
- `ExtendedLocallyConvex.metrizableSpace_flc_iff_of_extendedNorm`: Corollary 5.11.
- `ExtendedLocallyConvex.example512Norm`, `ExtendedLocallyConvex.example512_flc_eq_supNorm`:
  Example 5.12 on $c_0$.
- `ExtendedLocallyConvex.example513_not_metrizableSpace_flc`: Example 5.13.

## Source correspondence

`reference_file.tex` (`arXiv:2208.00389v1`):
- Section 5, Proposition 5.9:
  `exists_not_continuous_linearMap_of_infiniteDimensional`.
- Section 5, Theorem 5.10: `metrizableSpace_flc_iff`.
- Section 5, Corollary 5.11:
  `metrizableSpace_flc_iff_of_extendedNorm`.
- Section 5, Examples 5.12 & 5.13:
  `example512_flc_eq_supNorm`, `example513_not_metrizableSpace_flc`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder ENNReal Pointwise ZeroAtInfty

namespace Papers.arxiv_2208_00389

namespace ExtendedLocallyConvex

section MetrizableGroup

variable {X : Type*} [AddCommGroup X]

/-- A Hausdorff topological additive group is metrizable iff `𝓝 0` is countably generated. -/
theorem metrizableSpace_iff_isCountablyGenerated_nhds_zero [TopologicalSpace X]
    [IsTopologicalAddGroup X] [T2Space X] :
    TopologicalSpace.MetrizableSpace X ↔ (𝓝 (0 : X)).IsCountablyGenerated := by
  constructor
  · intro _
    exact FirstCountableTopology.nhds_generated_countable (0 : X)
  · intro _
    let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
    have _ : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
    have _ : (uniformity X).IsCountablyGenerated :=
      IsUniformAddGroup.uniformity_countably_generated
    have _ : TopologicalSpace.PseudoMetrizableSpace X := UniformSpace.pseudoMetrizableSpace
    exact TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace

end MetrizableGroup

section Metrizability

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- Every infinite-dimensional first-countable vector space with continuous scalar multiplication
over `𝕜` admits a discontinuous linear functional. -/
theorem exists_not_continuous_linearMap_of_infiniteDimensional [TopologicalSpace X]
    [ContinuousSMul 𝕜 X] [FirstCountableTopology X] (hinf : ¬ FiniteDimensional 𝕜 X) :
    ∃ f : X →ₗ[𝕜] 𝕜, ¬ Continuous f := by
  classical
  have _ : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  have _ : (𝓝 (0 : X)).IsCountablyGenerated :=
    FirstCountableTopology.nhds_generated_countable (0 : X)
  obtain ⟨B, hB⟩ := (𝓝 (0 : X)).exists_antitone_basis
  let bH := Module.Basis.ofVectorSpace 𝕜 X
  have hinf_idx : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 X) := by
    by_contra hnot
    have _ : Finite (Module.Basis.ofVectorSpaceIndex 𝕜 X) := not_infinite_iff_finite.mp hnot
    exact hinf (Module.Finite.of_basis bH)
  let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex 𝕜 X := Infinite.natEmbedding _
  let v : ℕ → X := fun n ↦ bH (emb n)
  have hscale : ∀ n : ℕ, ∃ c : ℝ, c ≠ 0 ∧ c • v n ∈ B n := fun n ↦ by
    have hBn_abs : Absorbent ℝ (B n) := absorbent_nhds_zero (hB.mem n)
    obtain ⟨r, hr_pos, hr⟩ := (hBn_abs (v n)).exists_pos
    refine ⟨r⁻¹, inv_ne_zero hr_pos.ne', ?_⟩
    obtain ⟨b, hb, hbeq⟩ := hr r (by rw [Real.norm_of_nonneg hr_pos.le]) (mem_singleton (v n))
    have heq : r⁻¹ • v n = b := by
      have h1 := congrArg (r⁻¹ • ·) hbeq
      simpa [smul_smul, inv_mul_cancel₀ hr_pos.ne'] using h1.symm
    exact heq ▸ hb
  choose c hc_ne hc_mem using hscale
  let e : ℕ → X := fun n ↦ ((c n : ℝ) : 𝕜) • v n
  have he_mem : ∀ n : ℕ, e n ∈ B n := fun n ↦ by
    simpa [e, RCLike.real_smul_eq_coe_smul] using hc_mem n
  have he_tendsto : Tendsto e atTop (𝓝 (0 : X)) := by
    rw [hB.toHasBasis.tendsto_right_iff]
    intro n _
    exact eventually_atTop.mpr ⟨n, fun m hm ↦ hB.antitone hm (he_mem m)⟩
  let f : X →ₗ[𝕜] 𝕜 := bH.constr 𝕜 fun i ↦
    if h : ∃ n : ℕ, emb n = i then (((c h.choose : ℝ) : 𝕜))⁻¹ else 0
  have hf_e : ∀ n : ℕ, f (e n) = 1 := fun n ↦ by
    have hex : ∃ m : ℕ, emb m = emb n := ⟨n, rfl⟩
    have hch : hex.choose = n := emb.injective hex.choose_spec
    have hcn_ne : ((c n : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hc_ne n
    change f (((c n : ℝ) : 𝕜) • bH (emb n)) = 1
    rw [map_smul, Module.Basis.constr_basis]
    simp only [hex, ↓reduceDIte, hch, smul_eq_mul, mul_inv_cancel₀ hcn_ne]
  refine ⟨f, fun hf_cont ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ f (e n)) atTop (𝓝 (0 : 𝕜)) := by
    have h0 : Tendsto (fun n ↦ f (e n)) atTop (𝓝 (f 0)) := (hf_cont.tendsto 0).comp he_tendsto
    simpa [map_zero] using h0
  have h2 : Tendsto (fun n ↦ f (e n)) atTop (𝓝 (1 : 𝕜)) := by
    simp_rw [hf_e]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h2 h1)

/-- For a Hausdorff elcs `(X, τ)` with countably generated `𝓝 0`, `(X, τ_F)` is metrizable if
and only if `X / X_{fin}^ρ` is finite-dimensional for every continuous extended seminorm `ρ` on
`(X, τ)`. -/
theorem metrizableSpace_flc_iff [t : TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X)
    [T2Space X] [(𝓝 (0 : X)).IsCountablyGenerated] :
    @TopologicalSpace.MetrizableSpace X (@flcTopology 𝕜 X _ _ _ t) ↔
      ∀ ρ : ExtendedSeminorm 𝕜 X, Continuous ρ → FiniteDimensional 𝕜 (X ⧸ ρ.finiteSubmodule) := by
  have hadd : IsTopologicalAddGroup X := he.1
  have hlcF := @flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t
  have ht2F : @T2Space X (@flcTopology 𝕜 X _ _ _ t) := (t2Space_iff_flc he).mp inferInstance
  constructor
  · intro hmet ρ hρ_cont
    by_contra hinf
    obtain ⟨M, hM_compl⟩ := Submodule.exists_isCompl ρ.finiteSubmodule
    have hM_inf : ¬ FiniteDimensional 𝕜 M := by
      intro hM_fin
      let q : M →ₗ[𝕜] X ⧸ ρ.finiteSubmodule := ρ.finiteSubmodule.mkQ.comp M.subtype
      have hq_surj : Function.Surjective q := by
        intro z
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective ρ.finiteSubmodule z
        let e := Submodule.prodEquivOfIsCompl ρ.finiteSubmodule M hM_compl
        refine ⟨(e.symm x).2, ?_⟩
        have hx : x = (e.symm x).1.1 + (e.symm x).2.1 := by
          simpa [e] using (e.apply_symm_apply x).symm
        change ρ.finiteSubmodule.mkQ (e.symm x).2.1 = ρ.finiteSubmodule.mkQ x
        have hmk0 : ρ.finiteSubmodule.mkQ (e.symm x).1.1 = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (e.symm x).1.2
        calc ρ.finiteSubmodule.mkQ (e.symm x).2.1
            = ρ.finiteSubmodule.mkQ (e.symm x).1.1 + ρ.finiteSubmodule.mkQ (e.symm x).2.1 := by
              rw [hmk0, zero_add]
          _ = ρ.finiteSubmodule.mkQ ((e.symm x).1.1 + (e.symm x).2.1) := (map_add _ _ _).symm
          _ = ρ.finiteSubmodule.mkQ x := by rw [← hx]
      exact hinf (Module.Finite.of_surjective q hq_surj)
    have hex_disc : ∃ φ : M →ₗ[𝕜] 𝕜,
        ¬ @Continuous M 𝕜
            (@instTopologicalSpaceSubtype X (· ∈ M) (@flcTopology 𝕜 X _ _ _ t)) _ φ := by
      let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
      have _ : ContinuousSMul 𝕜 X := hlcF.2.1
      have _ : TopologicalSpace.MetrizableSpace X := hmet
      have _ : TopologicalSpace.MetrizableSpace M :=
        TopologicalSpace.MetrizableSpace.subtype (M : Set X)
      have _ : FirstCountableTopology M :=
        TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology
      exact exists_not_continuous_linearMap_of_infiniteDimensional hM_inf
    rcases hex_disc with ⟨φ, hφ_not_cont⟩
    let e := Submodule.prodEquivOfIsCompl ρ.finiteSubmodule M hM_compl
    let ψ : X →ₗ[𝕜] 𝕜 := φ.comp (LinearMap.snd 𝕜 ρ.finiteSubmodule M ∘ₗ e.symm.toLinearMap)
    have hψ_cont_t : Continuous ψ := by
      rw [continuous_linearMap_iff_continuous_norm_seminorm hadd]
      have hopen : IsOpen (ρ.finiteSubmodule : Set X) :=
        ((ρ.continuous_iff_le_topology hadd).mp hρ_cont) _ ρ.isOpen_finiteSubmodule
      have hnhds : (ρ.finiteSubmodule : Set X) ∈ 𝓝 (0 : X) :=
        hopen.mem_nhds ρ.finiteSubmodule.zero_mem
      have hzero_on : ∀ x ∈ ρ.finiteSubmodule, ψ x = 0 := fun x hx ↦ by
        have he_eq : e.symm x = (⟨x, hx⟩, 0) := by
          apply e.injective
          rw [e.apply_symm_apply]
          change x = x + 0
          rw [add_zero]
        change φ (e.symm x).2 = 0
        rw [he_eq]
        exact map_zero φ
      refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hnhds_x₀ : (fun x ↦ x - x₀) ⁻¹' (ρ.finiteSubmodule : Set X) ∈ 𝓝 x₀ :=
        (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (by simpa using hnhds)
      filter_upwards [hnhds_x₀] with x hx
      have hdiff0 : ψ (x - x₀) = 0 := hzero_on (x - x₀) hx
      have heq : ψ x = ψ x₀ := sub_eq_zero.mp (by simpa [map_sub] using hdiff0)
      simpa [heq] using hε
    have hψ_cont_F : @Continuous X 𝕜 (@flcTopology 𝕜 X _ _ _ t) _ ψ :=
      (continuous_linearMap_iff_flc he ψ).mp hψ_cont_t
    have hφ_eq : (φ : M → 𝕜) = (ψ : X → 𝕜) ∘ Subtype.val := by
      ext y
      have he_eq : e.symm y.1 = (0, y) := by
        apply e.injective
        rw [e.apply_symm_apply]
        change y.1 = 0 + y.1
        rw [zero_add]
      change φ y = φ (e.symm y.1).2
      rw [he_eq]
    have hφ_cont : @Continuous M 𝕜
        (@instTopologicalSpaceSubtype X (· ∈ M) (@flcTopology 𝕜 X _ _ _ t)) _ φ := by
      rw [hφ_eq]
      exact @Continuous.comp M X 𝕜
        (@instTopologicalSpaceSubtype X (· ∈ M) (@flcTopology 𝕜 X _ _ _ t))
        (@flcTopology 𝕜 X _ _ _ t) _ Subtype.val ψ hψ_cont_F
        (@continuous_subtype_val X (@flcTopology 𝕜 X _ _ _ t) (· ∈ M))
    exact hφ_not_cont hφ_cont
  · intro hfin
    obtain ⟨B, hB⟩ := (𝓝 (0 : X)).exists_antitone_basis
    have hU_exists : ∀ n : ℕ, ∃ U : Set X,
        U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U ∧ Convex ℝ U ∧ U ⊆ B n := fun n ↦ by
      obtain ⟨U, ⟨h1, h2, h3⟩, h4⟩ := he.hasBasis_absConvex.mem_iff.mp (hB.mem n)
      exact ⟨U, h1, h2, h3, h4⟩
    choose U hU_nhds hU_bal hU_conv hUB using hU_exists
    have hU_basis : (𝓝 (0 : X)).HasBasis (fun _ : ℕ ↦ True) U := by
      refine ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨n, _, hUW⟩ ↦ Filter.mem_of_superset (hU_nhds n) hUW⟩⟩
      obtain ⟨n, _, hn⟩ := hB.toHasBasis.mem_iff.mp hW
      exact ⟨n, trivial, (hUB n).trans hn⟩
    let ρU : ℕ → ExtendedSeminorm 𝕜 X := fun n ↦
      minkowskiExtendedSeminorm (mem_of_mem_nhds (hU_nhds n)) (hU_bal n) (hU_conv n)
    have hρU_cont : ∀ n : ℕ, Continuous (ρU n) := fun n ↦
      (continuous_minkowskiExtendedSeminorm_iff (mem_of_mem_nhds (hU_nhds n))
        (hU_bal n) (hU_conv n)).mpr (hU_nhds n)
    have hM_exists : ∀ n : ℕ, ∃ M : Submodule 𝕜 X, IsCompl (ρU n).finiteSubmodule M := fun n ↦
      Submodule.exists_isCompl (ρU n).finiteSubmodule
    choose M hM_compl using hM_exists
    have hM_fd : ∀ n : ℕ, FiniteDimensional 𝕜 (M n) := fun n ↦ by
      have _ : FiniteDimensional 𝕜 (X ⧸ (ρU n).finiteSubmodule) := hfin (ρU n) (hρU_cont n)
      let e := Submodule.prodEquivOfIsCompl (ρU n).finiteSubmodule (M n) (hM_compl n)
      let f : (X ⧸ (ρU n).finiteSubmodule) →ₗ[𝕜] M n :=
        Submodule.liftQ (ρU n).finiteSubmodule
          (LinearMap.snd 𝕜 (ρU n).finiteSubmodule (M n) ∘ₗ e.symm.toLinearMap) (by
            intro x hx
            rw [LinearMap.mem_ker]
            have he_eq : e.symm x = (⟨x, hx⟩, 0) := by
              apply e.injective
              rw [e.apply_symm_apply]
              change x = x + 0
              rw [add_zero]
            change (e.symm x).2 = 0
            rw [he_eq])
      have hf_surj : Function.Surjective f := fun y ↦ by
        refine ⟨(ρU n).finiteSubmodule.mkQ y.1, ?_⟩
        have he_eq : e.symm y.1 = (0, y) := by
          apply e.injective
          rw [e.apply_symm_apply]
          change y.1 = 0 + y.1
          rw [zero_add]
        change (e.symm y.1).2 = y
        rw [he_eq]
      exact Module.Finite.of_surjective f hf_surj
    let eN : ∀ n : ℕ, ((ρU n).finiteSubmodule × M n) ≃ₗ[𝕜] X := fun n ↦
      Submodule.prodEquivOfIsCompl (ρU n).finiteSubmodule (M n) (hM_compl n)
    let bM : ∀ n : ℕ, Module.Basis (Fin (Module.finrank 𝕜 (M n))) 𝕜 (M n) := fun n ↦
      have _ : FiniteDimensional 𝕜 (M n) := hM_fd n
      Module.finBasis 𝕜 (M n)
    let μM : ∀ n : ℕ, Seminorm 𝕜 (M n) := fun n ↦
      { toFun := fun y ↦ ∑ j : Fin (Module.finrank 𝕜 (M n)), ‖(bM n).repr y j‖
        map_zero' := by simp
        add_le' := fun y z ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ ↦ by
            simpa using norm_add_le ((bM n).repr y j) ((bM n).repr z j)
        neg' := fun y ↦ by simp
        smul' := fun a y ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [norm_mul] }
    let ρ' : SeminormFamily 𝕜 X ℕ := fun n ↦
      (ρU n).toSeminormOnFinite.comp
        (LinearMap.fst 𝕜 (ρU n).finiteSubmodule (M n) ∘ₗ (eN n).symm.toLinearMap) +
      (μM n).comp (LinearMap.snd 𝕜 (ρU n).finiteSubmodule (M n) ∘ₗ (eN n).symm.toLinearMap)
    have hρ'_cont_F : ∀ n : ℕ, @Continuous X ℝ (@flcTopology 𝕜 X _ _ _ t) _ (ρ' n) := fun n ↦
      (continuous_seminorm_iff_flc he (ρ' n)).mp
        (continuous_directSum_seminorm (hρU_cont n) (hM_compl n) (μM n)).1
    let σ : TopologicalSpace X := ρ'.moduleFilterBasis.topology
    have hws_σ : @WithSeminorms 𝕜 X _ _ _ _ ρ' σ := ⟨rfl⟩
    have hF_le_σ : @flcTopology 𝕜 X _ _ _ t ≤ σ := by
      refine topologicalSpace_le_of_nhds_zero hlcF.1 hws_σ.isTopologicalAddGroup fun A hA ↦ ?_
      obtain ⟨⟨s, r⟩, hr, hsr⟩ := hws_σ.hasBasis_zero_ball.mem_iff.mp hA
      refine Filter.mem_of_superset ?_ hsr
      let ps : Seminorm 𝕜 X := s.sup ρ'
      have hopen : @IsOpen X (@flcTopology 𝕜 X _ _ _ t) (ps.ball 0 r) := by
        have hcont_sup : @Continuous X ℝ (@flcTopology 𝕜 X _ _ _ t) _ ps :=
          @continuous_finset_sup_seminorm 𝕜 X _ _ _ _ (@flcTopology 𝕜 X _ _ _ t) s ρ'
            fun n _ ↦ hρ'_cont_F n
        have heq : ps.ball 0 r = ps ⁻¹' Iio r := by ext x; simp
        rw [heq]
        exact @Continuous.isOpen_preimage X ℝ (@flcTopology 𝕜 X _ _ _ t) _ _ hcont_sup (Iio r)
          isOpen_Iio
      have h0_mem : (0 : X) ∈ ps.ball 0 r := by simp [hr]
      exact @IsOpen.mem_nhds X (@flcTopology 𝕜 X _ _ _ t) 0 _ hopen h0_mem
    have hσ_le_F : σ ≤ @flcTopology 𝕜 X _ _ _ t := by
      have hwsF : @WithSeminorms 𝕜 X _ _ _ _ (@continuousSeminormFamily 𝕜 X _ _ _ t)
          (@flcTopology 𝕜 X _ _ _ t) := @withSeminorms_flcTopology 𝕜 X _ _ _ t
      have hp_cont_σ : ∀ p : Seminorm 𝕜 X, @Continuous X ℝ t _ p → @Continuous X ℝ σ _ p := by
        intro p hp_cont
        have hball_nhds : p.ball 0 1 ∈ @nhds X t 0 := by
          have hopen : @IsOpen X t (p.ball 0 1) := by
            have heq : p.ball 0 1 = p ⁻¹' Iio 1 := by ext x; simp
            rw [heq]
            exact @Continuous.isOpen_preimage X ℝ t _ p hp_cont (Iio 1) isOpen_Iio
          exact @IsOpen.mem_nhds X t 0 _ hopen (by simp)
        obtain ⟨n₀, _, hUn₀⟩ := hU_basis.mem_iff.mp hball_nhds
        have hp_le_ρU : ∀ x : X, ENNReal.ofReal (p x) ≤ ρU n₀ x := fun x ↦ by
          change ENNReal.ofReal (p x) ≤ extendedGauge (U n₀) x
          rw [extendedGauge_def]
          refine le_iInf fun r ↦ le_iInf fun hr_pos ↦ le_iInf fun hrx ↦ ?_
          rcases hrx with ⟨u, huU, hru⟩
          have hpu : p u < 1 := by simpa [Seminorm.mem_ball_zero] using hUn₀ huU
          have hx_eq : x = r • u := hru.symm
          rw [hx_eq, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
            abs_of_pos hr_pos]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
        let C : NNReal := ⟨1 + ∑ j : Fin (Module.finrank 𝕜 (M n₀)), p ((bM n₀ j : M n₀) : X), by
          have hsum_nonneg : 0 ≤ ∑ j : Fin (Module.finrank 𝕜 (M n₀)), p ((bM n₀ j : M n₀) : X) :=
            Finset.sum_nonneg fun j _ ↦ apply_nonneg p _
          linarith⟩
        have hp_le_C : p ≤ C • ρ' n₀ := by
          intro x
          let xf := (eN n₀).symm x |>.1
          let xM := (eN n₀).symm x |>.2
          have hx_sum : x = xf.1 + xM.1 := by
            simpa [eN, xf, xM] using ((eN n₀).apply_symm_apply x).symm
          have hpf : p xf.1 ≤ (ρU n₀ xf.1).toReal := by
            have h1 := hp_le_ρU xf.1
            have h2 : ENNReal.ofReal (p xf.1) ≤ ENNReal.ofReal (ρU n₀ xf.1).toReal := by
              rwa [ENNReal.ofReal_toReal xf.2.ne]
            exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h2
          have hxM_exp : xM.1 = ∑ j : Fin (Module.finrank 𝕜 (M n₀)),
              ((bM n₀).repr xM j) • ((bM n₀ j : M n₀) : X) := by
            have h1 := ((bM n₀).sum_repr xM).symm
            have hval := congrArg (M n₀).subtype h1
            rw [map_sum] at hval
            simpa only [map_smul, Submodule.coe_subtype] using hval
          have hpM : p xM.1 ≤ (C : ℝ) * μM n₀ xM := by
            have hsum_le : ∀ (s : Finset (Fin (Module.finrank 𝕜 (M n₀))))
                (g : Fin (Module.finrank 𝕜 (M n₀)) → X), p (∑ j ∈ s, g j) ≤ ∑ j ∈ s, p (g j) := by
              intro s g
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                exact (map_add_le_add p _ _).trans (add_le_add_right ih _)
            rw [hxM_exp]
            refine (hsum_le _ _).trans ?_
            change ∑ j, p (((bM n₀).repr xM j) • ((bM n₀ j : M n₀) : X)) ≤
              (C : ℝ) * ∑ j, ‖(bM n₀).repr xM j‖
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [map_smul_eq_mul, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hle_sum : p ((bM n₀ j : M n₀) : X) ≤
                ∑ k : Fin (Module.finrank 𝕜 (M n₀)), p ((bM n₀ k : M n₀) : X) :=
              Finset.single_le_sum (f := fun k : Fin (Module.finrank 𝕜 (M n₀)) ↦
                p ((bM n₀ k : M n₀) : X)) (fun k _ ↦ apply_nonneg p _) (Finset.mem_univ j)
            change p ((bM n₀ j : M n₀) : X) ≤ 1 + ∑ k, p ((bM n₀ k : M n₀) : X)
            linarith
          have hC_ge1 : (1 : ℝ) ≤ C := by
            change 1 ≤ 1 + ∑ j, p ((bM n₀ j : M n₀) : X)
            have hsum_nonneg : 0 ≤ ∑ j : Fin (Module.finrank 𝕜 (M n₀)), p ((bM n₀ j : M n₀) : X) :=
              Finset.sum_nonneg fun j _ ↦ apply_nonneg p _
            linarith
          have hpf' : p xf.1 ≤ (C : ℝ) * (ρU n₀ xf.1).toReal :=
            hpf.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg hC_ge1)
          calc p x = p (xf.1 + xM.1) := by rw [hx_sum]
            _ ≤ p xf.1 + p xM.1 := map_add_le_add p _ _
            _ ≤ (C : ℝ) * (ρU n₀ xf.1).toReal + (C : ℝ) * μM n₀ xM := add_le_add hpf' hpM
            _ = (C : ℝ) * ((ρU n₀ xf.1).toReal + μM n₀ xM) := by ring
            _ = (C • ρ' n₀) x := rfl
        let _ : TopologicalSpace X := σ
        have _ : IsTopologicalAddGroup X := hws_σ.isTopologicalAddGroup
        have _ : ContinuousSMul 𝕜 X := hws_σ.continuousSMul
        have hcont_C : Continuous (C • ρ' n₀) :=
          continuous_const.mul (hws_σ.continuous_seminorm n₀)
        exact Seminorm.continuous_of_le hcont_C hp_le_C
      refine topologicalSpace_le_of_nhds_zero hws_σ.isTopologicalAddGroup hlcF.1 fun A hA ↦ ?_
      have hbasF : (@nhds X (@flcTopology 𝕜 X _ _ _ t) 0).HasBasis
          (fun i : Finset (@continuousSeminormSet 𝕜 X _ _ _ t) × ℝ ↦ 0 < i.2)
          (fun i ↦ (i.1.sup (@continuousSeminormFamily 𝕜 X _ _ _ t)).ball 0 i.2) := by
        let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
        exact hwsF.hasBasis_zero_ball
      obtain ⟨⟨s, r⟩, hr, hsr⟩ := hbasF.mem_iff.mp hA
      refine Filter.mem_of_superset ?_ hsr
      let ps : Seminorm 𝕜 X := s.sup (@continuousSeminormFamily 𝕜 X _ _ _ t)
      have hopen : @IsOpen X σ (ps.ball 0 r) := by
        have hcont_sup : @Continuous X ℝ σ _ ps :=
          @continuous_finset_sup_seminorm 𝕜 X _ _ _ _ σ s
            (@continuousSeminormFamily 𝕜 X _ _ _ t) fun a _ ↦ hp_cont_σ a.1 a.2
        have heq : ps.ball 0 r = ps ⁻¹' Iio r := by ext x; simp
        rw [heq]
        exact @Continuous.isOpen_preimage X ℝ σ _ _ hcont_sup (Iio r) isOpen_Iio
      have h0_mem : (0 : X) ∈ ps.ball 0 r := by simp [hr]
      exact @IsOpen.mem_nhds X σ 0 _ hopen h0_mem
    have hσ_eq_F : σ = @flcTopology 𝕜 X _ _ _ t := le_antisymm hσ_le_F hF_le_σ
    have hmet_σ : @TopologicalSpace.MetrizableSpace X σ := by
      have ht2σ : @T2Space X σ := by rwa [hσ_eq_F]
      let _ : TopologicalSpace X := σ
      have _ : IsTopologicalAddGroup X := hws_σ.isTopologicalAddGroup
      have _ : T2Space X := ht2σ
      have _ : FirstCountableTopology X := hws_σ.firstCountableTopology
      exact metrizableSpace_iff_isCountablyGenerated_nhds_zero.mpr
        (FirstCountableTopology.nhds_generated_countable (0 : X))
    rwa [← hσ_eq_F]

/-- For an extended normed linear space `(X, N)`, the finest locally convex space `(X, τ_F)` is
metrizable if and only if `X / X_{fin}` is finite-dimensional. -/
theorem metrizableSpace_flc_iff_of_extendedNorm (N : ExtendedNorm 𝕜 X) :
    @TopologicalSpace.MetrizableSpace X (@flcTopology 𝕜 X _ _ _ N.topology) ↔
      FiniteDimensional 𝕜 (X ⧸ N.toExtendedSeminorm.finiteSubmodule) := by
  let _ : TopologicalSpace X := N.topology
  have he : IsExtendedLocallyConvex 𝕜 X := N.isExtendedLocallyConvex
  have _ : T2Space X := N.t2Space
  have hcg : (𝓝 (0 : X)).IsCountablyGenerated := by
    have hbas : (𝓝 (0 : X)).HasBasis (fun _ : ℕ ↦ True)
        (fun n ↦ N.toExtendedSeminorm.ball 0 (ENNReal.ofReal ((n + 1 : ℝ)⁻¹))) := by
      refine N.toExtendedSeminorm.hasBasis_nhds_zero.to_hasBasis ?_ ?_
      · intro r hr
        by_cases hrt : r = ⊤
        · refine ⟨0, trivial, fun x hx ↦ ?_⟩
          rw [ExtendedSeminorm.mem_ball_zero] at hx ⊢
          rw [hrt]
          exact hx.trans ENNReal.ofReal_lt_top
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hr.ne' hrt)
          refine ⟨n, trivial, fun x hx ↦ ?_⟩
          rw [ExtendedSeminorm.mem_ball_zero] at hx ⊢
          have hlt : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) < r := by
            rw [← ENNReal.ofReal_toReal hrt]
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hr.ne' hrt)).mpr
              (by simpa [one_div] using hn)
          exact hx.trans hlt
      · intro n _
        exact ⟨ENNReal.ofReal ((n + 1 : ℝ)⁻¹), ENNReal.ofReal_pos.mpr (by positivity), Subset.rfl⟩
    exact hbas.isCountablyGenerated
  rw [metrizableSpace_flc_iff he]
  constructor
  · intro h
    exact h N.toExtendedSeminorm N.toExtendedSeminorm.continuous_self
  · intro hfd ρ hρ_cont
    have hfin_le : N.toExtendedSeminorm.finiteSubmodule ≤ ρ.finiteSubmodule := by
      intro x hx
      rw [← N.finiteSubspace_eq] at hx
      exact (mem_finiteSubspace_iff_forall_continuous_extendedSeminorm he).mp hx ρ hρ_cont
    let q : (X ⧸ N.toExtendedSeminorm.finiteSubmodule) →ₗ[𝕜] (X ⧸ ρ.finiteSubmodule) :=
      Submodule.factor hfin_le
    exact Module.Finite.of_surjective q (Submodule.factor_surjective hfin_le)

end Metrizability

section Examples512And513

/-- The extended norm `ρ_n` on `c₀ = C₀(ℕ, ℝ)` given by `ρ_n(x) = ∞` if `x i ≠ 0` for some
`i ≤ n`, and `‖x‖` otherwise. -/
noncomputable def example512Norm (n : ℕ) : ExtendedNorm ℝ C₀(ℕ, ℝ) where
  toFun x :=
    let _ := Classical.dec (∃ i ≤ n, x i ≠ 0)
    if ∃ i ≤ n, x i ≠ 0 then ⊤ else ‖x‖ₑ
  map_smul' a x := by
    classical
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hx : ∃ i ≤ n, x i ≠ 0
      · have hax : ∃ i ≤ n, (a • x) i ≠ 0 := by
          rcases hx with ⟨i, hi, hxi⟩
          exact ⟨i, hi, by simp [mul_ne_zero ha hxi]⟩
        simp only [hx, hax, ↓reduceIte]
        rw [ENNReal.mul_top (by simpa [eNorm_eq_zero] using ha)]
      · have hax : ¬ ∃ i ≤ n, (a • x) i ≠ 0 := by
          rintro ⟨i, hi, haxi⟩
          apply hx
          refine ⟨i, hi, fun h0 ↦ haxi ?_⟩
          simp [h0]
        simp only [hx, hax, ↓reduceIte]
        rw [eNorm_smul]
  map_add_le' x y := by
    classical
    by_cases hx : ∃ i ≤ n, x i ≠ 0
    · simp [hx]
    · by_cases hy : ∃ i ≤ n, y i ≠ 0
      · simp [hy]
      · have hxy : ¬ ∃ i ≤ n, (x + y) i ≠ 0 := by
          rintro ⟨i, hi, hxyi⟩
          have hxi : x i = 0 := by
            by_contra hne; exact hx ⟨i, hi, hne⟩
          have hyi : y i = 0 := by
            by_contra hne; exact hy ⟨i, hi, hne⟩
          apply hxyi
          simp [hxi, hyi]
        simp only [hx, hy, hxy, ↓reduceIte]
        exact eNorm_add_le x y
  eq_zero_of_map_eq_zero' x hx := by
    classical
    by_cases h : ∃ i ≤ n, x i ≠ 0
    · simp [h] at hx
    · simp only [h, ↓reduceIte] at hx
      exact eNorm_eq_zero.mp hx

theorem example512Norm_apply (n : ℕ) (x : C₀(ℕ, ℝ)) :
    let _ := Classical.dec (∃ i ≤ n, x i ≠ 0)
    example512Norm n x = if ∃ i ≤ n, x i ≠ 0 then ⊤ else ‖x‖ₑ := by
  classical
  rfl

/-- The elcs topology on `c₀ = C₀(ℕ, ℝ)` generated by `{example512Norm n | n : ℕ}`. -/
@[instance_reducible]
noncomputable def example512Topology : TopologicalSpace C₀(ℕ, ℝ) :=
  ⨅ n : ℕ, (example512Norm n).topology

theorem example512Topology_def :
    example512Topology = ⨅ n : ℕ, (example512Norm n).topology :=
  rfl

/-- On `c₀ = C₀(ℕ, ℝ)` with the topology `τ = ⨅ n, (example512Norm n).topology`, `(X, τ)` is a
Hausdorff elcs with `X_{fin} = {0}`, yet its finest locally convex topology `τ_F` coincides with
the sup-norm topology (hence is normable and metrizable). -/
theorem example512_flc_eq_supNorm :
    @IsExtendedLocallyConvex ℝ C₀(ℕ, ℝ) _ _ _ _ _ example512Topology ∧
      @T2Space C₀(ℕ, ℝ) example512Topology ∧
      @ExtendedLocallyConvex.finiteSubspace ℝ C₀(ℕ, ℝ) _ _ _ example512Topology = ⊥ ∧
      @flcTopology ℝ C₀(ℕ, ℝ) _ _ _ example512Topology =
        (inferInstance : TopologicalSpace C₀(ℕ, ℝ)) := by
  classical
  have hτ_eq : example512Topology =
      ⨅ p ∈ range (fun n ↦ (example512Norm n).toExtendedSeminorm), p.topology := by
    rw [example512Topology_def, iInf_range]
    rfl
  have hadd : @IsTopologicalAddGroup C₀(ℕ, ℝ) example512Topology _ :=
    hτ_eq.symm ▸ isTopologicalAddGroup_iInf_extendedSeminorm _
  have he : @IsExtendedLocallyConvex ℝ C₀(ℕ, ℝ) _ _ _ _ _ example512Topology := by
    let _ : TopologicalSpace C₀(ℕ, ℝ) := example512Topology
    exact (isExtendedLocallyConvex_iff_isExtendedSeminormedSpace (𝕜 := ℝ) (X := C₀(ℕ, ℝ))).mpr
      ⟨range (fun n ↦ (example512Norm n).toExtendedSeminorm), hτ_eq⟩
  have hτ_le_sup : example512Topology ≤ (inferInstance : TopologicalSpace C₀(ℕ, ℝ)) := by
    refine (iInf_le _ 0).trans ?_
    have hle_ext : (ExtendedNorm.ofNormedSpace ℝ C₀(ℕ, ℝ)).toExtendedSeminorm ≤
        (example512Norm 0).toExtendedSeminorm := fun x ↦ by
      change ExtendedNorm.ofNormedSpace ℝ C₀(ℕ, ℝ) x ≤ example512Norm 0 x
      rw [ExtendedNorm.ofNormedSpace_apply, example512Norm_apply]
      split_ifs <;> simp
    have htop_eq : (ExtendedNorm.ofNormedSpace ℝ C₀(ℕ, ℝ)).topology =
        (inferInstance : TopologicalSpace C₀(ℕ, ℝ)) := by
      rw [ExtendedNorm.topology_def]
      refine le_antisymm
        (topologicalSpace_le_of_nhds_zero
          (ExtendedNorm.ofNormedSpace ℝ C₀(ℕ, ℝ)).toExtendedSeminorm.isTopologicalAddGroup
          inferInstance fun U hU ↦ ?_)
        (topologicalSpace_le_of_nhds_zero
          inferInstance
          (ExtendedNorm.ofNormedSpace ℝ C₀(ℕ, ℝ)).toExtendedSeminorm.isTopologicalAddGroup
          fun U hU ↦ ?_)
      · obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
        refine Filter.mem_of_superset
          ((ExtendedNorm.ofNormedSpace ℝ C₀(ℕ, ℝ)).toExtendedSeminorm.hasBasis_nhds_zero.mem_of_mem
            (ENNReal.ofReal_pos.mpr hr_pos)) fun x hx ↦ hrU ?_
        rw [ExtendedSeminorm.mem_ball_zero] at hx
        change ENNReal.ofReal ‖x‖ < ENNReal.ofReal r at hx
        rw [Metric.mem_ball, dist_zero_right]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hx
      · obtain ⟨r, hr_pos, hrU⟩ := (ExtendedNorm.ofNormedSpace ℝ C₀(ℕ, ℝ)).toExtendedSeminorm
            |>.hasBasis_nhds_zero.mem_iff.mp hU
        let r' : ℝ := (min r 1).toReal
        have hr'_pos : 0 < r' :=
          ENNReal.toReal_pos (lt_min hr_pos zero_lt_one).ne'
            ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne
        refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : C₀(ℕ, ℝ)) hr'_pos)
          fun x hx ↦ hrU ?_
        rw [Metric.mem_ball, dist_zero_right] at hx
        rw [ExtendedSeminorm.mem_ball_zero]
        change ENNReal.ofReal ‖x‖ < r
        have hlt : ENNReal.ofReal ‖x‖ < min r 1 := by
          rw [← ENNReal.ofReal_toReal ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hx
        exact hlt.trans_le (min_le_left r 1)
    exact (ExtendedSeminorm.topology_anti hle_ext).trans htop_eq.le
  have ht2 : @T2Space C₀(ℕ, ℝ) example512Topology :=
    t2Space_antitone hτ_le_sup (inferInstance : T2Space C₀(ℕ, ℝ))
  have hfin_bot :
      @ExtendedLocallyConvex.finiteSubspace ℝ C₀(ℕ, ℝ) _ _ _ example512Topology = ⊥ := by
    let _ : TopologicalSpace C₀(ℕ, ℝ) := example512Topology
    rw [finiteSubspace_eq_iInf_of_eq_iInf hτ_eq, Submodule.eq_bot_iff]
    intro x hx
    ext k
    have hxk : x ∈ (example512Norm k).toExtendedSeminorm.finiteSubmodule := by
      have h1 : ∀ p ∈ range (fun n ↦ (example512Norm n).toExtendedSeminorm),
          x ∈ p.finiteSubmodule := by
        simpa [Submodule.mem_iInf] using hx
      exact h1 (example512Norm k).toExtendedSeminorm ⟨k, rfl⟩
    change example512Norm k x < ⊤ at hxk
    by_contra hne
    have hne' : x k ≠ 0 := hne
    have htop : example512Norm k x = ⊤ := by
      rw [example512Norm_apply]
      have hex : ∃ i ≤ k, x i ≠ 0 := ⟨k, le_rfl, hne'⟩
      simp only [hex, ↓reduceIte]
    exact hxk.ne htop
  have hflc_eq :
      @flcTopology ℝ C₀(ℕ, ℝ) _ _ _ example512Topology =
        (inferInstance : TopologicalSpace C₀(ℕ, ℝ)) := by
    have hlc_sup : IsLocallyConvexTopology ℝ C₀(ℕ, ℝ)
        (inferInstance : TopologicalSpace C₀(ℕ, ℝ)) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    refine le_antisymm
      (@flcTopology_le_of_le ℝ C₀(ℕ, ℝ) _ _ _ _ _ example512Topology _ hlc_sup hτ_le_sup) ?_
    have hwsF : @WithSeminorms ℝ C₀(ℕ, ℝ) _ _ _ _
        (@continuousSeminormFamily ℝ C₀(ℕ, ℝ) _ _ _ example512Topology)
        (@flcTopology ℝ C₀(ℕ, ℝ) _ _ _ example512Topology) :=
      @withSeminorms_flcTopology ℝ C₀(ℕ, ℝ) _ _ _ example512Topology
    have hlcF := @flcTopology_isLocallyConvex ℝ C₀(ℕ, ℝ) _ _ _ _ _ example512Topology
    have hp_cont_sup : ∀ p : Seminorm ℝ C₀(ℕ, ℝ),
        @Continuous C₀(ℕ, ℝ) ℝ example512Topology _ p → Continuous p := by
      intro p hp_cont
      have hball_nhds : p.ball 0 1 ∈ @nhds C₀(ℕ, ℝ) example512Topology 0 := by
        have hopen : @IsOpen C₀(ℕ, ℝ) example512Topology (p.ball 0 1) := by
          have heq : p.ball 0 1 = p ⁻¹' Iio 1 := by ext x; simp
          rw [heq]
          exact @Continuous.isOpen_preimage C₀(ℕ, ℝ) ℝ example512Topology _ p hp_cont
            (Iio 1) isOpen_Iio
        exact @IsOpen.mem_nhds C₀(ℕ, ℝ) example512Topology 0 _ hopen (by simp)
      have hball_nhds' :
          p.ball 0 1 ∈ @nhds C₀(ℕ, ℝ) (⨅ n : ℕ, (example512Norm n).topology) 0 := hball_nhds
      rw [nhds_iInf, Filter.mem_iInf] at hball_nhds'
      rcases hball_nhds' with ⟨I, hIfin, V, hV, hVp⟩
      have hrad : ∀ i : I, ∃ r : ℝ≥0∞,
          0 < r ∧ (example512Norm i.1).toExtendedSeminorm.ball 0 r ⊆ V i :=
        fun i ↦ (example512Norm i.1).toExtendedSeminorm.hasBasis_nhds_zero.mem_iff.mp (hV i)
      choose r hr_pos hr_sub using hrad
      let s : Finset ℕ := hIfin.toFinset
      let N : ℕ := s.sup id + 1
      let rmin : ℝ≥0∞ := min 1 (s.inf fun n ↦ if hn : n ∈ I then r ⟨n, hn⟩ else 1)
      have hrmin_pos : 0 < rmin := by
        rw [lt_min_iff]
        refine ⟨zero_lt_one, (Finset.lt_inf_iff ENNReal.zero_lt_top).mpr fun n hn ↦ ?_⟩
        have hnI : n ∈ I := hIfin.mem_toFinset.mp hn
        simp only [hnI, ↓reduceDIte]
        exact hr_pos ⟨n, hnI⟩
      have hrmin_ne_top : rmin ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
      have hrmin_real_pos : 0 < rmin.toReal := ENNReal.toReal_pos hrmin_pos.ne' hrmin_ne_top
      have hp_tail_ball : ∀ x : C₀(ℕ, ℝ), (∀ i < N, x i = 0) → ‖x‖ < rmin.toReal → p x < 1 := by
        intro x hx_zero hx_norm
        have hx_in : x ∈ p.ball 0 1 := by
          rw [hVp]
          refine mem_iInter.mpr fun i ↦ hr_sub i ?_
          rw [ExtendedSeminorm.mem_ball_zero]
          have hn_le : i.1 ≤ s.sup id := Finset.le_sup (f := id) (hIfin.mem_toFinset.mpr i.2)
          have hno : ¬ ∃ k ≤ i.1, x k ≠ 0 := by
            rintro ⟨k, hk, hxk⟩
            exact hxk (hx_zero k (Nat.lt_succ_of_le (hk.trans hn_le)))
          have hval : (example512Norm i.1).toExtendedSeminorm x = ‖x‖ₑ := by
            calc (example512Norm i.1).toExtendedSeminorm x = example512Norm i.1 x := rfl
              _ = ‖x‖ₑ := by rw [example512Norm_apply]; simp only [hno, ↓reduceIte]
          rw [hval]
          have hlt_rmin : ‖x‖ₑ < rmin := by
            rw [← ofReal_norm, ← ENNReal.ofReal_toReal hrmin_ne_top]
            exact (ENNReal.ofReal_lt_ofReal_iff hrmin_real_pos).mpr hx_norm
          have hrmin_le : rmin ≤ r i := by
            refine (min_le_right _ _).trans ?_
            have hle := Finset.inf_le
              (f := fun k ↦ if hk : k ∈ I then r ⟨k, hk⟩ else 1) (hIfin.mem_toFinset.mpr i.2)
            simpa [i.2] using hle
          exact hlt_rmin.trans_le hrmin_le
        simpa [Seminorm.mem_ball_zero] using hx_in
      have hp_tail : ∀ x : C₀(ℕ, ℝ), (∀ i < N, x i = 0) → p x ≤ (2 / rmin.toReal) * ‖x‖ := by
        intro x hx_zero
        by_cases hx0 : ‖x‖ = 0
        · have hx_eq0 : x = 0 := norm_eq_zero.mp hx0
          simp [hx_eq0]
        · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
          let α : ℝ := rmin.toReal / (2 * ‖x‖)
          have hα_pos : 0 < α := div_pos hrmin_real_pos (by positivity)
          have hαx_norm : ‖α • x‖ < rmin.toReal := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
            dsimp [α]
            have heq : rmin.toReal / (2 * ‖x‖) * ‖x‖ = rmin.toReal / 2 := by
              field_simp [hx_pos.ne']
            rw [heq]
            linarith
          have hαx_zero : ∀ i < N, (α • x) i = 0 := fun i hi ↦ by
            simp [hx_zero i hi]
          have hp_lt : p (α • x) < 1 := hp_tail_ball (α • x) hαx_zero hαx_norm
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hα_pos] at hp_lt
          have hinv : p x ≤ α⁻¹ := by
            rw [← mul_le_mul_iff_right₀ hα_pos, mul_inv_cancel₀ hα_pos.ne']
            linarith
          have hα_inv : α⁻¹ = (2 / rmin.toReal) * ‖x‖ := by
            dsimp [α]
            field_simp [hrmin_real_pos.ne', hx_pos.ne']
          rwa [hα_inv] at hinv
      let basisFn : ℕ → C₀(ℕ, ℝ) := fun k ↦
        { toFun := fun i ↦ if i = k then (1 : ℝ) else 0
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
            intro ε hε
            rw [Filter.eventually_iff, mem_cocompact]
            refine ⟨{k}, isCompact_singleton, fun i hi ↦ ?_⟩
            have hik : i ≠ k := fun h ↦ hi (mem_singleton_iff.mpr h)
            simpa [hik] using hε }
      let C : ℝ := (∑ i ∈ Finset.range N, p (basisFn i)) + 2 / rmin.toReal
      have hC_nonneg : 0 ≤ C := by
        have h1 : 0 ≤ ∑ i ∈ Finset.range N, p (basisFn i) :=
          Finset.sum_nonneg fun i _ ↦ apply_nonneg p _
        have h2 : 0 ≤ 2 / rmin.toReal := by positivity
        linarith
      have hp_le_C : ∀ x : C₀(ℕ, ℝ), p x ≤ C * ‖x‖ := fun x ↦ by
        let head : C₀(ℕ, ℝ) := ∑ i ∈ Finset.range N, (x i) • basisFn i
        let tail : C₀(ℕ, ℝ) := x - head
        have hhead_apply : ∀ j : ℕ, head j = if j < N then x j else 0 := fun j ↦ by
          change (∑ i ∈ Finset.range N, (x i) • basisFn i) j = _
          have hsum_apply : ∀ (t' : Finset ℕ) (g : ℕ → C₀(ℕ, ℝ)),
              (∑ i ∈ t', g i) j = ∑ i ∈ t', g i j := by
            intro t' g
            induction t' using Finset.induction_on with
            | empty => rfl
            | insert a t' ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change g a j + (∑ i ∈ t', g i) j = g a j + ∑ i ∈ t', g i j
              rw [ih]
          rw [hsum_apply]
          by_cases hj : j < N
          · rw [ite_eq_left hj, Finset.sum_eq_single j]
            · change x j * (if j = j then 1 else 0) = x j
              simp
            · intro b _ hbj
              change x b * (if j = b then 1 else 0) = 0
              simp [Ne.symm hbj]
            · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
          · rw [ite_eq_right hj, Finset.sum_eq_zero]
            intro b hb
            have hbj : j ≠ b := fun h ↦ hj (h ▸ Finset.mem_range.mp hb)
            change x b * (if j = b then 1 else 0) = 0
            simp [hbj]
        have htail_zero : ∀ i < N, tail i = 0 := fun i hi ↦ by
          change x i - head i = 0
          rw [hhead_apply i, ite_eq_left hi, sub_self]
        have htail_norm : ‖tail‖ ≤ ‖x‖ := by
          change ‖tail.toBCF‖ ≤ ‖x‖
          rw [BoundedContinuousFunction.norm_le (norm_nonneg x)]
          intro j
          change ‖x j - head j‖ ≤ ‖x‖
          rw [hhead_apply j]
          split_ifs
          · simp [norm_nonneg]
          · simpa using BoundedContinuousFunction.norm_coe_le_norm x.toBCF j
        have hsum_le : ∀ (t' : Finset ℕ) (g : ℕ → C₀(ℕ, ℝ)),
            p (∑ i ∈ t', g i) ≤ ∑ i ∈ t', p (g i) := by
          intro t' g
          induction t' using Finset.induction_on with
          | empty => simp
          | insert a t' ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (map_add_le_add p _ _).trans (add_le_add_right ih _)
        have hp_head : p head ≤ (∑ i ∈ Finset.range N, p (basisFn i)) * ‖x‖ := by
          refine (hsum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm x.toBCF i)
            (apply_nonneg p _)
        have hp_tail_x : p tail ≤ (2 / rmin.toReal) * ‖x‖ :=
          (hp_tail tail htail_zero).trans
            (mul_le_mul_of_nonneg_left htail_norm (by positivity))
        have hx_split : x = head + tail := by dsimp [tail]; abel
        calc p x = p (head + tail) := by rw [hx_split]
          _ ≤ p head + p tail := map_add_le_add p _ _
          _ ≤ (∑ i ∈ Finset.range N, p (basisFn i)) * ‖x‖ + (2 / rmin.toReal) * ‖x‖ :=
              add_le_add hp_head hp_tail_x
          _ = C * ‖x‖ := by dsimp [C]; ring
      let Cnn : NNReal := ⟨C, hC_nonneg⟩
      have hcont_C : Continuous (Cnn • normSeminorm ℝ C₀(ℕ, ℝ)) :=
        continuous_const.mul continuous_norm
      exact Seminorm.continuous_of_le hcont_C hp_le_C
    refine topologicalSpace_le_of_nhds_zero inferInstance hlcF.1 fun A hA ↦ ?_
    have hbasF : (@nhds C₀(ℕ, ℝ) (@flcTopology ℝ C₀(ℕ, ℝ) _ _ _ example512Topology) 0).HasBasis
        (fun i : Finset (@continuousSeminormSet ℝ C₀(ℕ, ℝ) _ _ _ example512Topology) × ℝ ↦
          0 < i.2)
        (fun i ↦ (i.1.sup (@continuousSeminormFamily ℝ C₀(ℕ, ℝ) _ _ _ example512Topology)).ball
          0 i.2) := by
      let _ : TopologicalSpace C₀(ℕ, ℝ) := @flcTopology ℝ C₀(ℕ, ℝ) _ _ _ example512Topology
      exact hwsF.hasBasis_zero_ball
    obtain ⟨⟨s, r⟩, hr, hsr⟩ := hbasF.mem_iff.mp hA
    refine Filter.mem_of_superset ?_ hsr
    let ps : Seminorm ℝ C₀(ℕ, ℝ) :=
      s.sup (@continuousSeminormFamily ℝ C₀(ℕ, ℝ) _ _ _ example512Topology)
    have hcont_sup : Continuous ps :=
      continuous_finset_sup_seminorm s
        (@continuousSeminormFamily ℝ C₀(ℕ, ℝ) _ _ _ example512Topology)
        fun a _ ↦ hp_cont_sup a.1 a.2
    have hopen : IsOpen (ps.ball 0 r) := by
      have heq : ps.ball 0 r = ps ⁻¹' Iio r := by ext x; simp
      rw [heq]
      exact hcont_sup.isOpen_preimage (Iio r) isOpen_Iio
    exact hopen.mem_nhds (by simp [hr])
  exact ⟨he, ht2, hfin_bot, hflc_eq⟩

/-- For any infinite-dimensional vector space `X` over `𝕜` equipped with the discrete extended
norm `‖·‖_{0,∞}`, `(X, ‖·‖_{0,∞})` is metrizable while its finest locally convex topology `τ_F` is
not metrizable. -/
theorem example513_not_metrizableSpace_flc {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X) :
    let N : ExtendedNorm 𝕜 X := discreteExtendedNorm 𝕜 X
    @TopologicalSpace.MetrizableSpace X N.topology ∧
      ¬ @TopologicalSpace.MetrizableSpace X (@flcTopology 𝕜 X _ _ _ N.topology) := by
  intro N
  have hmetN : @TopologicalSpace.MetrizableSpace X N.topology := by
    let _ : TopologicalSpace X := N.topology
    have _ : T2Space X := N.t2Space
    have _ : IsTopologicalAddGroup X := N.toExtendedSeminorm.isTopologicalAddGroup
    refine metrizableSpace_iff_isCountablyGenerated_nhds_zero.mpr ?_
    have hbas : (𝓝 (0 : X)).HasBasis (fun _ : ℕ ↦ True) (fun _ ↦ ({0} : Set X)) := by
      refine N.toExtendedSeminorm.hasBasis_nhds_zero.to_hasBasis ?_ ?_
      · intro r hr
        exact ⟨0, trivial, fun x hx ↦ by
          rw [mem_singleton_iff.mp hx, ExtendedSeminorm.mem_ball_zero, ExtendedSeminorm.map_zero]
          exact hr⟩
      · intro _ _
        refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
        rw [ExtendedSeminorm.mem_ball_zero] at hx
        by_contra hne
        have hne' : x ≠ 0 := hne
        have htop : N x = ⊤ := by simp [N, discreteExtendedNorm_apply, hne']
        change N x < 1 at hx
        rw [htop] at hx
        exact not_top_lt hx
    exact hbas.isCountablyGenerated
  refine ⟨hmetN, ?_⟩
  rw [metrizableSpace_flc_iff_of_extendedNorm N]
  have hfin_bot : N.toExtendedSeminorm.finiteSubmodule = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    change N x < ⊤ at hx
    by_contra hne
    have htop : N x = ⊤ := by simp [N, discreteExtendedNorm_apply, hne]
    exact hx.ne htop
  rw [hfin_bot]
  intro hfd
  exact hinf (Module.Finite.equiv (Submodule.quotEquivOfEqBot ⊥ rfl))

end Examples512And513

end ExtendedLocallyConvex

end Papers.arxiv_2208_00389
