module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.Defs
import Papers.arxiv_2211_04510.SectorInvariance

/-!
# Lattice Majorana Spectrum Doubling (Section 2.1)

Formalizes the lattice `GappedProjector` Majorana doubling construction $P_{\mathrm{Maj}}$ on
`SingleParticleHilbert (σ ⊕ σ)` and proves the spectrum-doubling identities
$\nu(P_{\mathrm{Maj}}) = 2\nu(P)$ and $c_- = \nu(P_{\mathrm{Maj}})/2 = \nu(P)$
(Section 2.1, line 351; Eqs. 2.5, 2.7).

## Main declarations

- `majoranaDoubleProjector`: doubled lattice Majorana spectral projector
  $P_{\mathrm{Maj}} = W \mathrm{diag}(P, I - P^{\mathsf{T}}) W^*$ on
  `SingleParticleHilbert (σ ⊕ σ)`.
- `majoranaDoubleProjector_chern`: $\nu(P_{\mathrm{Maj}}) = 2\nu(P)$.
- `majoranaDoubleProjector_centralCharge`: $c_-(\nu(P_{\mathrm{Maj}})) = \nu(P)$.

## Source correspondence

`main.tex`, Section 2.1:
- Section 2.1, line 351 & Eqs. 2.5, 2.7: `majoranaDoubleProjector`,
  `majoranaDoubleProjector_chern`, `majoranaDoubleProjector_centralCharge`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped BigOperators Matrix ComplexConjugate ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Lattice Majorana spectrum doubling (Section 2.1, line 351; Eqs. 2.5, 2.7) -/

section MajoranaDoubling

private lemma siteHilbertBasis_repr_siteBasis {σ : Type*} [DecidableEq σ]
    (j k : LatticeSite σ) :
    ((siteHilbertBasis σ).repr (siteBasis j)) k = if k = j then 1 else 0 := by
  rw [(siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply, inner_siteBasis]

private lemma ext_inner_siteBasis_left {σ : Type*} {x y : SingleParticleHilbert σ}
    (h : ∀ j : LatticeSite σ, ⟪siteBasis j, x⟫_ℂ = ⟪siteBasis j, y⟫_ℂ) : x = y := by
  apply (siteHilbertBasis σ).repr.injective
  ext j
  simpa only [(siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply] using h j

private lemma clm_ext_siteBasis {σ : Type*}
    {S T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (h : ∀ j : LatticeSite σ, S (siteBasis j) = T (siteBasis j)) : S = T := by
  ext1 ψ
  have hrep := (siteHilbertBasis σ).hasSum_repr ψ
  have h1 : HasSum (fun j ↦ ((siteHilbertBasis σ).repr ψ j) • S (siteBasis j)) (S ψ) := by
    simpa only [map_smul, siteHilbertBasis_apply] using S.hasSum hrep
  have h2 : HasSum (fun j ↦ ((siteHilbertBasis σ).repr ψ j) • T (siteBasis j)) (T ψ) := by
    simpa only [map_smul, siteHilbertBasis_apply] using T.hasSum hrep
  exact h1.unique (by simpa only [h] using h2)

private lemma memℓp_conj {σ : Type*} (ψ : SingleParticleHilbert σ) :
    Memℓp (fun j : LatticeSite σ ↦ star (((siteHilbertBasis σ).repr ψ) j)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [norm_star] using ((siteHilbertBasis σ).repr ψ).2.summable (by norm_num)

private def conjHilbert {σ : Type*} (ψ : SingleParticleHilbert σ) : SingleParticleHilbert σ :=
  (siteHilbertBasis σ).repr.symm
    ⟨fun j ↦ star (((siteHilbertBasis σ).repr ψ) j), memℓp_conj ψ⟩

private lemma repr_conjHilbert {σ : Type*} (ψ : SingleParticleHilbert σ) (j : LatticeSite σ) :
    ((siteHilbertBasis σ).repr (conjHilbert ψ)) j = star (((siteHilbertBasis σ).repr ψ) j) := by
  rw [conjHilbert, LinearIsometryEquiv.apply_symm_apply]

private lemma conjHilbert_conj {σ : Type*} (ψ : SingleParticleHilbert σ) :
    conjHilbert (conjHilbert ψ) = ψ := by
  apply (siteHilbertBasis σ).repr.injective; ext j; simp [repr_conjHilbert]

private lemma conjHilbert_add {σ : Type*} (ψ φ : SingleParticleHilbert σ) :
    conjHilbert (ψ + φ) = conjHilbert ψ + conjHilbert φ := by
  apply (siteHilbertBasis σ).repr.injective; ext j; simp [repr_conjHilbert]

private lemma conjHilbert_smul {σ : Type*} (c : ℂ) (ψ : SingleParticleHilbert σ) :
    conjHilbert (c • ψ) = star c • conjHilbert ψ := by
  apply (siteHilbertBasis σ).repr.injective; ext j; simp [repr_conjHilbert]

private lemma norm_conjHilbert {σ : Type*} (ψ : SingleParticleHilbert σ) :
    ‖conjHilbert ψ‖ = ‖ψ‖ := by
  rw [← (siteHilbertBasis σ).repr.norm_map (conjHilbert ψ),
    ← (siteHilbertBasis σ).repr.norm_map ψ]
  simp only [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
    repr_conjHilbert, norm_star]

private lemma inner_conjHilbert {σ : Type*} (ψ φ : SingleParticleHilbert σ) :
    ⟪conjHilbert ψ, conjHilbert φ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [← (siteHilbertBasis σ).repr.inner_map_map (conjHilbert ψ) (conjHilbert φ),
    ← (siteHilbertBasis σ).repr.inner_map_map φ ψ, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  simp only [repr_conjHilbert, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]

private lemma inner_conjHilbert_left {σ : Type*} (ψ φ : SingleParticleHilbert σ) :
    ⟪conjHilbert ψ, φ⟫_ℂ = ⟪conjHilbert φ, ψ⟫_ℂ := by
  rw [← conjHilbert_conj φ, inner_conjHilbert, conjHilbert_conj]

private lemma inner_conjHilbert_right {σ : Type*} (ψ φ : SingleParticleHilbert σ) :
    ⟪ψ, conjHilbert φ⟫_ℂ = ⟪φ, conjHilbert ψ⟫_ℂ := by
  rw [← conjHilbert_conj ψ, inner_conjHilbert, conjHilbert_conj]

private lemma conjHilbert_siteBasis {σ : Type*} (j : LatticeSite σ) :
    conjHilbert (siteBasis j) = siteBasis j := by
  classical
  apply (siteHilbertBasis σ).repr.injective; ext k
  rw [repr_conjHilbert, siteHilbertBasis_repr_siteBasis]
  split_ifs <;> simp

private def opTranspose {σ : Type*}
    (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ conjHilbert ((ContinuousLinearMap.adjoint T) (conjHilbert ψ))
      map_add' := fun ψ φ ↦ by rw [conjHilbert_add, map_add, conjHilbert_add]
      map_smul' := fun c ψ ↦ by
        rw [conjHilbert_smul, map_smul, conjHilbert_smul, star_star]; rfl }
    ‖ContinuousLinearMap.adjoint T‖
    fun ψ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_conjHilbert]
      refine ((ContinuousLinearMap.adjoint T).le_opNorm _).trans_eq ?_
      rw [norm_conjHilbert]

private lemma opTranspose_apply {σ : Type*}
    (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (ψ : SingleParticleHilbert σ) :
    opTranspose T ψ = conjHilbert ((ContinuousLinearMap.adjoint T) (conjHilbert ψ)) := rfl

private lemma opTranspose_mul {σ : Type*}
    (S T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    opTranspose (S * T) = opTranspose T * opTranspose S := by
  ext1 ψ
  simp only [opTranspose_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, conjHilbert_conj]

private lemma opTranspose_isSelfAdjoint {σ : Type*}
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (opTranspose T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  change ⟪opTranspose T ψ, φ⟫_ℂ = ⟪ψ, opTranspose T φ⟫_ℂ
  rw [opTranspose_apply, opTranspose_apply, inner_conjHilbert_left, inner_conjHilbert_right,
    ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]

private lemma inner_siteBasis_opTranspose {σ : Type*}
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} (hT : IsSelfAdjoint T)
    (j k : LatticeSite σ) :
    ⟪siteBasis j, opTranspose T (siteBasis k)⟫_ℂ = ⟪siteBasis k, T (siteBasis j)⟫_ℂ := by
  rw [opTranspose_apply, inner_conjHilbert_right, conjHilbert_siteBasis, conjHilbert_siteBasis,
    hT.adjoint_eq]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT (siteBasis k) (siteBasis j)

private lemma opTranspose_opTranspose {σ : Type*}
    (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    opTranspose (opTranspose T) = T := by
  ext1 ψ
  have hadj : opTranspose (ContinuousLinearMap.adjoint T) =
      ContinuousLinearMap.adjoint (opTranspose T) := by
    rw [ContinuousLinearMap.eq_adjoint_iff]; intro φ χ
    change ⟪opTranspose (ContinuousLinearMap.adjoint T) φ, χ⟫_ℂ = ⟪φ, opTranspose T χ⟫_ℂ
    rw [opTranspose_apply, opTranspose_apply, ContinuousLinearMap.adjoint_adjoint,
      inner_conjHilbert_left, inner_conjHilbert_right,
      ← ContinuousLinearMap.adjoint_inner_left]
  simp only [opTranspose_apply, ← hadj, ContinuousLinearMap.adjoint_adjoint, conjHilbert_conj]

private def siteInl {σ : Type*} (j : LatticeSite σ) : LatticeSite (σ ⊕ σ) := (j.1, Sum.inl j.2)
private def siteInr {σ : Type*} (j : LatticeSite σ) : LatticeSite (σ ⊕ σ) := (j.1, Sum.inr j.2)

private lemma siteInl_injective {σ : Type*} : Function.Injective (@siteInl σ) := by
  intro a b h; cases a; cases b; simp_all [siteInl]

private lemma siteInr_injective {σ : Type*} : Function.Injective (@siteInr σ) := by
  intro a b h; cases a; cases b; simp_all [siteInr]

private lemma memℓp_splitL {σ : Type*} (ψ : SingleParticleHilbert (σ ⊕ σ)) :
    Memℓp (fun j : LatticeSite σ ↦ (siteHilbertBasis (σ ⊕ σ)).repr ψ (siteInl j)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact (((siteHilbertBasis (σ ⊕ σ)).repr ψ).2.summable (by norm_num)).comp_injective
    siteInl_injective

private lemma memℓp_splitR {σ : Type*} (ψ : SingleParticleHilbert (σ ⊕ σ)) :
    Memℓp (fun j : LatticeSite σ ↦ (siteHilbertBasis (σ ⊕ σ)).repr ψ (siteInr j)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact (((siteHilbertBasis (σ ⊕ σ)).repr ψ).2.summable (by norm_num)).comp_injective
    siteInr_injective

private lemma memℓp_embedL {σ : Type*} (φ : SingleParticleHilbert σ) :
    Memℓp (fun j : LatticeSite (σ ⊕ σ) ↦ match j.2 with
      | Sum.inl a => (siteHilbertBasis σ).repr φ (j.1, a) | Sum.inr _ => 0) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  let f : LatticeSite σ → ℝ := fun k ↦ ‖(siteHilbertBasis σ).repr φ k‖ ^ (2 : ℝ≥0∞).toReal
  have heq : (fun j : LatticeSite (σ ⊕ σ) ↦ ‖match j.2 with
      | Sum.inl a => (siteHilbertBasis σ).repr φ (j.1, a) | Sum.inr _ => (0 : ℂ)‖ ^
        (2 : ℝ≥0∞).toReal) = Function.extend (@siteInl σ) f 0 := by
    ext ⟨p, s⟩
    rcases s with a | a
    · change f (p, a) = Function.extend (@siteInl σ) f 0 (siteInl (p, a))
      rw [siteInl_injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, hk⟩; simp [siteInl] at hk)]; simp
  rw [heq]
  exact (summable_extend_zero siteInl_injective).mpr
    (((siteHilbertBasis σ).repr φ).2.summable (by norm_num))

private lemma memℓp_embedR {σ : Type*} (φ : SingleParticleHilbert σ) :
    Memℓp (fun j : LatticeSite (σ ⊕ σ) ↦ match j.2 with
      | Sum.inl _ => 0 | Sum.inr a => (siteHilbertBasis σ).repr φ (j.1, a)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  let f : LatticeSite σ → ℝ := fun k ↦ ‖(siteHilbertBasis σ).repr φ k‖ ^ (2 : ℝ≥0∞).toReal
  have heq : (fun j : LatticeSite (σ ⊕ σ) ↦ ‖match j.2 with
      | Sum.inl _ => (0 : ℂ) | Sum.inr a => (siteHilbertBasis σ).repr φ (j.1, a)‖ ^
        (2 : ℝ≥0∞).toReal) = Function.extend (@siteInr σ) f 0 := by
    ext ⟨p, s⟩
    rcases s with a | a
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, hk⟩; simp [siteInr] at hk)]; simp
    · change f (p, a) = Function.extend (@siteInr σ) f 0 (siteInr (p, a))
      rw [siteInr_injective.extend_apply]
  rw [heq]
  exact (summable_extend_zero siteInr_injective).mpr
    (((siteHilbertBasis σ).repr φ).2.summable (by norm_num))

private def splitL {σ : Type*} :
    SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert σ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (siteHilbertBasis σ).repr.symm
        ⟨fun j ↦ (siteHilbertBasis (σ ⊕ σ)).repr ψ (siteInl j), memℓp_splitL ψ⟩
      map_add' := fun ψ φ ↦ by
        apply (siteHilbertBasis σ).repr.injective; ext j
        simp; rfl
      map_smul' := fun c ψ ↦ by
        apply (siteHilbertBasis σ).repr.injective; ext j
        simp [lp.coeFn_smul, Pi.smul_apply] }
    1 fun ψ ↦ by
      rw [one_mul, ← (siteHilbertBasis σ).repr.norm_map,
        ← (siteHilbertBasis (σ ⊕ σ)).repr.norm_map, LinearMap.coe_mk, AddHom.coe_mk,
        LinearIsometryEquiv.apply_symm_apply, lp.norm_eq_tsum_rpow (by norm_num),
        lp.norm_eq_tsum_rpow (by norm_num)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by norm_num)
      exact tsum_comp_le_tsum_of_inj
        (((siteHilbertBasis (σ ⊕ σ)).repr ψ).2.summable (by norm_num))
        (fun _ ↦ by positivity) siteInl_injective

private def splitR {σ : Type*} :
    SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert σ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (siteHilbertBasis σ).repr.symm
        ⟨fun j ↦ (siteHilbertBasis (σ ⊕ σ)).repr ψ (siteInr j), memℓp_splitR ψ⟩
      map_add' := fun ψ φ ↦ by
        apply (siteHilbertBasis σ).repr.injective; ext j
        simp; rfl
      map_smul' := fun c ψ ↦ by
        apply (siteHilbertBasis σ).repr.injective; ext j
        simp [lp.coeFn_smul, Pi.smul_apply] }
    1 fun ψ ↦ by
      rw [one_mul, ← (siteHilbertBasis σ).repr.norm_map,
        ← (siteHilbertBasis (σ ⊕ σ)).repr.norm_map, LinearMap.coe_mk, AddHom.coe_mk,
        LinearIsometryEquiv.apply_symm_apply, lp.norm_eq_tsum_rpow (by norm_num),
        lp.norm_eq_tsum_rpow (by norm_num)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by norm_num)
      exact tsum_comp_le_tsum_of_inj
        (((siteHilbertBasis (σ ⊕ σ)).repr ψ).2.summable (by norm_num))
        (fun _ ↦ by positivity) siteInr_injective

private def embedL {σ : Type*} :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert (σ ⊕ σ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (siteHilbertBasis (σ ⊕ σ)).repr.symm ⟨fun j ↦ match j.2 with
        | Sum.inl a => (siteHilbertBasis σ).repr φ (j.1, a) | Sum.inr _ => 0, memℓp_embedL φ⟩
      map_add' := fun _ _ ↦ by
        apply (siteHilbertBasis (σ ⊕ σ)).repr.injective; ext ⟨p, s⟩
        rcases s with a | a
        · simp only [map_add, AddSubgroup.coe_add, PreLp.add_apply,
            LinearIsometryEquiv.apply_symm_apply]; rfl
        · simp only [map_add, AddSubgroup.coe_add, PreLp.add_apply,
            LinearIsometryEquiv.apply_symm_apply]; exact (add_zero (0 : ℂ)).symm
      map_smul' := fun _ _ ↦ by
        apply (siteHilbertBasis (σ ⊕ σ)).repr.injective; ext ⟨p, s⟩
        cases s <;> simp [lp.coeFn_smul, Pi.smul_apply] }
    1 fun φ ↦ by
      rw [one_mul, ← (siteHilbertBasis (σ ⊕ σ)).repr.norm_map,
        ← (siteHilbertBasis σ).repr.norm_map, LinearMap.coe_mk, AddHom.coe_mk,
        LinearIsometryEquiv.apply_symm_apply, lp.norm_eq_tsum_rpow (by norm_num),
        lp.norm_eq_tsum_rpow (by norm_num)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) (le_of_eq ?_) (by norm_num)
      let emb : lp (fun _ : LatticeSite (σ ⊕ σ) ↦ ℂ) 2 := ⟨fun k ↦ match k.2 with
        | Sum.inl a => (siteHilbertBasis σ).repr φ (k.1, a) | Sum.inr _ => 0, memℓp_embedL φ⟩
      have hcongr : (∑' j : LatticeSite σ, ‖(siteHilbertBasis σ).repr φ j‖ ^
          (2 : ℝ≥0∞).toReal) = ∑' j : LatticeSite σ, ‖emb (siteInl j)‖ ^ (2 : ℝ≥0∞).toReal :=
        tsum_congr fun ⟨p, a⟩ ↦ by simp [emb, siteInl]
      rw [hcongr]
      refine (Function.Injective.tsum_eq
        (f := fun k : LatticeSite (σ ⊕ σ) ↦ ‖emb k‖ ^ (2 : ℝ≥0∞).toReal)
        siteInl_injective ?_).symm
      rintro ⟨p, a | a⟩ hk
      · exact ⟨(p, a), rfl⟩
      · exact False.elim (hk (by simp [emb]))

private def embedR {σ : Type*} :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert (σ ⊕ σ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (siteHilbertBasis (σ ⊕ σ)).repr.symm ⟨fun j ↦ match j.2 with
        | Sum.inl _ => 0 | Sum.inr a => (siteHilbertBasis σ).repr φ (j.1, a), memℓp_embedR φ⟩
      map_add' := fun _ _ ↦ by
        apply (siteHilbertBasis (σ ⊕ σ)).repr.injective; ext ⟨p, s⟩
        rcases s with a | a
        · simp only [map_add, AddSubgroup.coe_add, PreLp.add_apply,
            LinearIsometryEquiv.apply_symm_apply]; exact (add_zero (0 : ℂ)).symm
        · simp only [map_add, AddSubgroup.coe_add, PreLp.add_apply,
            LinearIsometryEquiv.apply_symm_apply]; rfl
      map_smul' := fun _ _ ↦ by
        apply (siteHilbertBasis (σ ⊕ σ)).repr.injective; ext ⟨p, s⟩
        cases s <;> simp [lp.coeFn_smul, Pi.smul_apply] }
    1 fun φ ↦ by
      rw [one_mul, ← (siteHilbertBasis (σ ⊕ σ)).repr.norm_map,
        ← (siteHilbertBasis σ).repr.norm_map, LinearMap.coe_mk, AddHom.coe_mk,
        LinearIsometryEquiv.apply_symm_apply, lp.norm_eq_tsum_rpow (by norm_num),
        lp.norm_eq_tsum_rpow (by norm_num)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) (le_of_eq ?_) (by norm_num)
      let emb : lp (fun _ : LatticeSite (σ ⊕ σ) ↦ ℂ) 2 := ⟨fun k ↦ match k.2 with
        | Sum.inl _ => 0 | Sum.inr a => (siteHilbertBasis σ).repr φ (k.1, a), memℓp_embedR φ⟩
      have hcongr : (∑' j : LatticeSite σ, ‖(siteHilbertBasis σ).repr φ j‖ ^
          (2 : ℝ≥0∞).toReal) = ∑' j : LatticeSite σ, ‖emb (siteInr j)‖ ^ (2 : ℝ≥0∞).toReal :=
        tsum_congr fun ⟨p, a⟩ ↦ by simp [emb, siteInr]
      rw [hcongr]
      refine (Function.Injective.tsum_eq
        (f := fun k : LatticeSite (σ ⊕ σ) ↦ ‖emb k‖ ^ (2 : ℝ≥0∞).toReal)
        siteInr_injective ?_).symm
      rintro ⟨p, a | a⟩ hk
      · exact False.elim (hk (by simp [emb]))
      · exact ⟨(p, a), rfl⟩

private lemma repr_splitL {σ : Type*} (ψ : SingleParticleHilbert (σ ⊕ σ)) (j : LatticeSite σ) :
    (siteHilbertBasis σ).repr (splitL ψ) j = (siteHilbertBasis (σ ⊕ σ)).repr ψ (siteInl j) := by
  simp [splitL]

private lemma repr_splitR {σ : Type*} (ψ : SingleParticleHilbert (σ ⊕ σ)) (j : LatticeSite σ) :
    (siteHilbertBasis σ).repr (splitR ψ) j = (siteHilbertBasis (σ ⊕ σ)).repr ψ (siteInr j) := by
  simp [splitR]

private lemma repr_embedL {σ : Type*} (φ : SingleParticleHilbert σ) (j : LatticeSite (σ ⊕ σ)) :
    (siteHilbertBasis (σ ⊕ σ)).repr (embedL φ) j = match j.2 with
      | Sum.inl a => (siteHilbertBasis σ).repr φ (j.1, a) | Sum.inr _ => 0 := by simp [embedL]

private lemma repr_embedR {σ : Type*} (φ : SingleParticleHilbert σ) (j : LatticeSite (σ ⊕ σ)) :
    (siteHilbertBasis (σ ⊕ σ)).repr (embedR φ) j = match j.2 with
      | Sum.inl _ => 0 | Sum.inr a => (siteHilbertBasis σ).repr φ (j.1, a) := by simp [embedR]

private lemma split_embed_rel {σ : Type*} :
    (splitL (σ := σ)).comp embedL = ContinuousLinearMap.id ℂ _ ∧
    (splitL (σ := σ)).comp embedR = 0 ∧
    (splitR (σ := σ)).comp embedL = 0 ∧
    (splitR (σ := σ)).comp embedR = ContinuousLinearMap.id ℂ _ ∧
    (embedL (σ := σ)).comp splitL + (embedR (σ := σ)).comp splitR =
      ContinuousLinearMap.id ℂ _ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext1 φ; apply (siteHilbertBasis σ).repr.injective; ext j
    simp [repr_splitL, repr_embedL, siteInl]
  · ext1 φ; apply (siteHilbertBasis σ).repr.injective; ext j
    simp [repr_splitL, repr_embedR, siteInl]
  · ext1 φ; apply (siteHilbertBasis σ).repr.injective; ext j
    simp [repr_splitR, repr_embedL, siteInr]
  · ext1 φ; apply (siteHilbertBasis σ).repr.injective; ext j
    simp [repr_splitR, repr_embedR, siteInr]
  · ext1 ψ; apply (siteHilbertBasis (σ ⊕ σ)).repr.injective; ext ⟨p, s⟩
    cases s <;> simp [repr_splitL, repr_splitR, repr_embedL, repr_embedR, siteInl, siteInr]

private lemma adjoint_embed_split {σ : Type*} :
    ContinuousLinearMap.adjoint (embedL (σ := σ)) = splitL ∧
    ContinuousLinearMap.adjoint (embedR (σ := σ)) = splitR ∧
    ContinuousLinearMap.adjoint (splitL (σ := σ)) = embedL ∧
    ContinuousLinearMap.adjoint (splitR (σ := σ)) = embedR := by
  have hL : ∀ (φ : SingleParticleHilbert σ) (ψ : SingleParticleHilbert (σ ⊕ σ)),
      ⟪embedL φ, ψ⟫_ℂ = ⟪φ, splitL ψ⟫_ℂ := fun φ ψ ↦ by
    rw [← (siteHilbertBasis (σ ⊕ σ)).repr.inner_map_map (embedL φ) ψ,
      ← (siteHilbertBasis σ).repr.inner_map_map φ (splitL ψ),
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hcongr : (∑' j : LatticeSite σ, ⟪(siteHilbertBasis σ).repr φ j,
        (siteHilbertBasis σ).repr (splitL ψ) j⟫_ℂ) = ∑' j : LatticeSite σ,
        ⟪(siteHilbertBasis (σ ⊕ σ)).repr (embedL φ) (siteInl j),
          (siteHilbertBasis (σ ⊕ σ)).repr ψ (siteInl j)⟫_ℂ :=
      tsum_congr fun ⟨p, a⟩ ↦ by simp [repr_splitL, repr_embedL, siteInl]
    rw [hcongr]
    refine (Function.Injective.tsum_eq
      (f := fun k : LatticeSite (σ ⊕ σ) ↦
        ⟪(siteHilbertBasis (σ ⊕ σ)).repr (embedL φ) k, (siteHilbertBasis (σ ⊕ σ)).repr ψ k⟫_ℂ)
      siteInl_injective ?_).symm
    rintro ⟨p, a | a⟩ hk
    · exact ⟨(p, a), rfl⟩
    · exact False.elim (hk (by simp [repr_embedL]))
  have hR : ∀ (φ : SingleParticleHilbert σ) (ψ : SingleParticleHilbert (σ ⊕ σ)),
      ⟪embedR φ, ψ⟫_ℂ = ⟪φ, splitR ψ⟫_ℂ := fun φ ψ ↦ by
    rw [← (siteHilbertBasis (σ ⊕ σ)).repr.inner_map_map (embedR φ) ψ,
      ← (siteHilbertBasis σ).repr.inner_map_map φ (splitR ψ),
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hcongr : (∑' j : LatticeSite σ, ⟪(siteHilbertBasis σ).repr φ j,
        (siteHilbertBasis σ).repr (splitR ψ) j⟫_ℂ) = ∑' j : LatticeSite σ,
        ⟪(siteHilbertBasis (σ ⊕ σ)).repr (embedR φ) (siteInr j),
          (siteHilbertBasis (σ ⊕ σ)).repr ψ (siteInr j)⟫_ℂ :=
      tsum_congr fun ⟨p, a⟩ ↦ by simp [repr_splitR, repr_embedR, siteInr]
    rw [hcongr]
    refine (Function.Injective.tsum_eq
      (f := fun k : LatticeSite (σ ⊕ σ) ↦
        ⟪(siteHilbertBasis (σ ⊕ σ)).repr (embedR φ) k, (siteHilbertBasis (σ ⊕ σ)).repr ψ k⟫_ℂ)
      siteInr_injective ?_).symm
    rintro ⟨p, a | a⟩ hk
    · exact False.elim (hk (by simp [repr_embedR]))
    · exact ⟨(p, a), rfl⟩
  have e1 : ContinuousLinearMap.adjoint (embedL (σ := σ)) = splitL := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]
    intro ψ φ; rw [← inner_conj_symm, ← hL, inner_conj_symm]
  have e2 : ContinuousLinearMap.adjoint (embedR (σ := σ)) = splitR := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]
    intro ψ φ; rw [← inner_conj_symm, ← hR, inner_conj_symm]
  exact ⟨e1, e2, e1 ▸ ContinuousLinearMap.adjoint_adjoint _,
    e2 ▸ ContinuousLinearMap.adjoint_adjoint _⟩

private lemma embedL_siteBasis {σ : Type*} (x : LatticeSite σ) :
    embedL (siteBasis x) = siteBasis (siteInl x) := by
  classical
  apply (siteHilbertBasis (σ ⊕ σ)).repr.injective; ext ⟨q, s⟩
  rw [repr_embedL, siteHilbertBasis_repr_siteBasis]
  rcases s with b | b
  · dsimp only; rw [siteHilbertBasis_repr_siteBasis]; simp [siteInl, Prod.ext_iff]
  · simp [siteInl]

private lemma embedR_siteBasis {σ : Type*} (x : LatticeSite σ) :
    embedR (siteBasis x) = siteBasis (siteInr x) := by
  classical
  apply (siteHilbertBasis (σ ⊕ σ)).repr.injective; ext ⟨q, s⟩
  rw [repr_embedR, siteHilbertBasis_repr_siteBasis]
  rcases s with b | b
  · simp [siteInr]
  · dsimp only; rw [siteHilbertBasis_repr_siteBasis]; simp [siteInr, Prod.ext_iff]

private lemma splitL_siteBasis_inl {σ : Type*} (x : LatticeSite σ) :
    splitL (siteBasis (siteInl x)) = siteBasis x := by
  rw [← embedL_siteBasis]; exact DFunLike.congr_fun (split_embed_rel (σ := σ)).1 (siteBasis x)

private lemma splitL_siteBasis_inr {σ : Type*} (x : LatticeSite σ) :
    splitL (siteBasis (siteInr x)) = 0 := by
  rw [← embedR_siteBasis]; exact DFunLike.congr_fun (split_embed_rel (σ := σ)).2.1 (siteBasis x)

private lemma splitR_siteBasis_inl {σ : Type*} (x : LatticeSite σ) :
    splitR (siteBasis (siteInl x)) = 0 := by
  rw [← embedL_siteBasis]; exact DFunLike.congr_fun (split_embed_rel (σ := σ)).2.2.1 (siteBasis x)

private lemma splitR_siteBasis_inr {σ : Type*} (x : LatticeSite σ) :
    splitR (siteBasis (siteInr x)) = siteBasis x := by
  rw [← embedR_siteBasis]; exact DFunLike.congr_fun (split_embed_rel (σ := σ)).2.2.2.1 (siteBasis x)

private def blockOp {σ : Type*}
    (A B C D : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert (σ ⊕ σ) :=
  (embedL.comp A).comp splitL + (embedL.comp B).comp splitR +
    (embedR.comp C).comp splitL + (embedR.comp D).comp splitR

private lemma blockOp_mul {σ : Type*}
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    blockOp A₁ B₁ C₁ D₁ * blockOp A₂ B₂ C₂ D₂ =
      blockOp (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  have ⟨h1, h2, h3, h4, _⟩ := split_embed_rel (σ := σ)
  ext1 ψ
  simp only [blockOp, ContinuousLinearMap.mul_def, add_apply, ContinuousLinearMap.comp_apply,
    map_add]
  have s1 : ∀ φ, splitL (embedL φ) = φ := fun φ ↦ by simpa using DFunLike.congr_fun h1 φ
  have s2 : ∀ φ, splitL (embedR φ) = 0 := fun φ ↦ by simpa using DFunLike.congr_fun h2 φ
  have s3 : ∀ φ, splitR (embedL φ) = 0 := fun φ ↦ by simpa using DFunLike.congr_fun h3 φ
  have s4 : ∀ φ, splitR (embedR φ) = φ := fun φ ↦ by simpa using DFunLike.congr_fun h4 φ
  simp only [s1, s2, s3, s4, map_zero, add_zero, zero_add]
  abel

private lemma blockOp_one {σ : Type*} :
    blockOp (1 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) 0 0 1 = 1 := by
  have ⟨_, _, _, _, h5⟩ := split_embed_rel (σ := σ)
  ext1 ψ; simpa [blockOp] using DFunLike.congr_fun h5 ψ

private lemma blockOp_adjoint {σ : Type*}
    (A B C D : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    ContinuousLinearMap.adjoint (blockOp A B C D) =
      blockOp (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint C)
        (ContinuousLinearMap.adjoint B) (ContinuousLinearMap.adjoint D) := by
  have ⟨e1, e2, e3, e4⟩ := adjoint_embed_split (σ := σ)
  simp only [blockOp, map_add, ContinuousLinearMap.adjoint_comp, e1, e2, e3, e4,
    ContinuousLinearMap.comp_assoc]
  abel

private lemma spatialProj_eq_blockOp {σ : Type*} (U : Set (ℤ × ℤ)) :
    (spatialProj U : SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert (σ ⊕ σ)) =
      blockOp (spatialProj U) 0 0 (spatialProj U) := by
  classical
  refine clm_ext_siteBasis fun ⟨p, s⟩ ↦ ?_
  rw [spatialProj_siteBasis]
  rcases s with a | a
  · change _ = blockOp (spatialProj U) 0 0 (spatialProj U) (siteBasis (siteInl (p, a)))
    simp only [blockOp, add_apply, ContinuousLinearMap.comp_apply, zero_apply,
      splitL_siteBasis_inl, splitR_siteBasis_inl, map_zero, add_zero]
    rw [spatialProj_siteBasis]; split_ifs with hp
    · exact (embedL_siteBasis (p, a)).symm
    · simp
  · change _ = blockOp (spatialProj U) 0 0 (spatialProj U) (siteBasis (siteInr (p, a)))
    simp only [blockOp, add_apply, ContinuousLinearMap.comp_apply, zero_apply,
      splitL_siteBasis_inr, splitR_siteBasis_inr, map_zero, add_zero, zero_add]
    rw [spatialProj_siteBasis]; split_ifs with hp
    · exact (embedR_siteBasis (p, a)).symm
    · simp

private lemma blockOp_siteBasis {σ : Type*}
    (A B C D : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (j k : LatticeSite (σ ⊕ σ)) :
    ⟪siteBasis j, blockOp A B C D (siteBasis k)⟫_ℂ =
      match j.2, k.2 with
      | Sum.inl a, Sum.inl b => ⟪siteBasis (j.1, a), A (siteBasis (k.1, b))⟫_ℂ
      | Sum.inl a, Sum.inr b => ⟪siteBasis (j.1, a), B (siteBasis (k.1, b))⟫_ℂ
      | Sum.inr a, Sum.inl b => ⟪siteBasis (j.1, a), C (siteBasis (k.1, b))⟫_ℂ
      | Sum.inr a, Sum.inr b => ⟪siteBasis (j.1, a), D (siteBasis (k.1, b))⟫_ℂ := by
  have ⟨e1, e2, _, _⟩ := adjoint_embed_split (σ := σ)
  have hadjL : ∀ (k : LatticeSite (σ ⊕ σ)) φ,
      ⟪siteBasis k, embedL φ⟫_ℂ = ⟪splitL (siteBasis k), φ⟫_ℂ := fun k φ ↦ by
    rw [← e1, ContinuousLinearMap.adjoint_inner_left]
  have hadjR : ∀ (k : LatticeSite (σ ⊕ σ)) φ,
      ⟪siteBasis k, embedR φ⟫_ℂ = ⟪splitR (siteBasis k), φ⟫_ℂ := fun k φ ↦ by
    rw [← e2, ContinuousLinearMap.adjoint_inner_left]
  rcases j with ⟨p, a | a⟩ <;> rcases k with ⟨q, b | b⟩
  · change ⟪siteBasis (siteInl (p, a)), blockOp A B C D (siteBasis (siteInl (q, b)))⟫_ℂ = _
    simp only [blockOp, add_apply, ContinuousLinearMap.comp_apply, splitL_siteBasis_inl,
      splitR_siteBasis_inl, map_zero, inner_add_right, hadjL, hadjR, inner_zero_left, add_zero]
  · change ⟪siteBasis (siteInl (p, a)), blockOp A B C D (siteBasis (siteInr (q, b)))⟫_ℂ = _
    simp only [blockOp, add_apply, ContinuousLinearMap.comp_apply, splitL_siteBasis_inl,
      splitL_siteBasis_inr, splitR_siteBasis_inl, splitR_siteBasis_inr, map_zero,
      inner_add_right, hadjL, hadjR, inner_zero_left, add_zero, zero_add]
  · change ⟪siteBasis (siteInr (p, a)), blockOp A B C D (siteBasis (siteInl (q, b)))⟫_ℂ = _
    simp only [blockOp, add_apply, ContinuousLinearMap.comp_apply, splitL_siteBasis_inl,
      splitL_siteBasis_inr, splitR_siteBasis_inl, splitR_siteBasis_inr, map_zero,
      inner_add_right, hadjL, hadjR, inner_zero_left, add_zero, zero_add]
  · change ⟪siteBasis (siteInr (p, a)), blockOp A B C D (siteBasis (siteInr (q, b)))⟫_ℂ = _
    simp only [blockOp, add_apply, ContinuousLinearMap.comp_apply, splitL_siteBasis_inr,
      splitR_siteBasis_inr, map_zero, inner_add_right, hadjL, hadjR, inner_zero_left,
      inner_zero_right, zero_add]

private def transposeProjector {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    GappedProjector σ where
  op := opTranspose P.op
  isIdempotent := by rw [← opTranspose_mul, P.isIdempotent]
  isSelfAdjoint := opTranspose_isSelfAdjoint P.isSelfAdjoint
  decayConst := P.decayConst
  corrLength := P.corrLength
  decayConst_pos := P.decayConst_pos
  corrLength_pos := P.corrLength_pos
  decay := fun j k ↦ by
    rw [inner_siteBasis_opTranspose P.isSelfAdjoint, latDist_comm]
    exact P.decay k j

private def compTransposeProjector {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    GappedProjector σ where
  op := 1 - opTranspose P.op
  isIdempotent := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, ← opTranspose_mul, P.isIdempotent]; abel
  isSelfAdjoint :=
    IsSelfAdjoint.sub (by simp [IsSelfAdjoint]) (opTranspose_isSelfAdjoint P.isSelfAdjoint)
  decayConst := P.decayConst + 1
  corrLength := P.corrLength
  decayConst_pos := by linarith [P.decayConst_pos]
  corrLength_pos := P.corrLength_pos
  decay := fun j k ↦ by
    classical
    change ‖⟪siteBasis j, siteBasis k - opTranspose P.op (siteBasis k)⟫_ℂ‖ ≤ _
    rw [inner_sub_right, inner_siteBasis, inner_siteBasis_opTranspose P.isSelfAdjoint,
      latDist_comm j.1 k.1]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true, latDist_self, neg_zero, zero_div, Real.exp_zero, mul_one]
      refine (norm_sub_le _ _).trans ?_
      have hP := P.decay j j
      simp only [latDist_self, neg_zero, zero_div, Real.exp_zero, mul_one] at hP
      rw [norm_one]; linarith
    · simp only [hjk, ite_false, zero_sub, norm_neg]
      refine (P.decay k j).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

/-- Doubled lattice Majorana spectral projector
$P_{\mathrm{Maj}} = W \mathrm{diag}(P, I - P^{\mathsf{T}}) W^*$ on
`SingleParticleHilbert (σ ⊕ σ)` (Section 2.1, line 351). -/
def majoranaDoubleProjector {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    GappedProjector (σ ⊕ σ) where
  op := blockOp
    (((1 : ℂ) / 2) • (P.op + (1 - opTranspose P.op)))
    ((Complex.I / 2) • (P.op - (1 - opTranspose P.op)))
    ((-Complex.I / 2) • (P.op - (1 - opTranspose P.op)))
    (((1 : ℂ) / 2) • (P.op + (1 - opTranspose P.op)))
  isIdempotent := by
    set Qop := 1 - opTranspose P.op
    have hP2 : P.op * P.op = P.op := P.isIdempotent
    have hQ2 : Qop * Qop = Qop := (compTransposeProjector P).isIdempotent
    have hXX_YY : (P.op + Qop) * (P.op + Qop) + (P.op - Qop) * (P.op - Qop) =
        (2 : ℂ) • (P.op + Qop) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, hP2, hQ2]; module
    have hXY_YX : (P.op + Qop) * (P.op - Qop) + (P.op - Qop) * (P.op + Qop) =
        (2 : ℂ) • (P.op - Qop) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, hP2, hQ2]; module
    have h1 : ((1 : ℂ) / 2) * ((1 : ℂ) / 2) = 1 / 4 := by norm_num
    have h2 : (Complex.I / 2) * (-Complex.I / 2) = 1 / 4 := by
      calc (Complex.I / 2) * (-Complex.I / 2) = -(Complex.I * Complex.I) / 4 := by ring
        _ = 1 / 4 := by rw [Complex.I_mul_I]; norm_num
    have h2' : (-Complex.I / 2) * (Complex.I / 2) = 1 / 4 := mul_comm _ (Complex.I / 2) ▸ h2
    have h3 : (1 / 2 : ℂ) * (Complex.I / 2) = Complex.I / 4 := by ring
    have h4 : (Complex.I / 2) * (1 / 2 : ℂ) = Complex.I / 4 := by ring
    have h5 : (-Complex.I / 2) * (1 / 2 : ℂ) = -Complex.I / 4 := by ring
    have h6 : (1 / 2 : ℂ) * (-Complex.I / 2) = -Complex.I / 4 := by ring
    rw [blockOp_mul]; congr 1
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        h1, h2, ← smul_add, hXX_YY, smul_smul]; congr 1; ring
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        h3, h4, ← smul_add, hXY_YX, smul_smul]; congr 1; ring
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        h5, h6, ← smul_add, add_comm ((P.op - Qop) * (P.op + Qop)), hXY_YX, smul_smul]; congr 1
      ring
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        h2', h1, ← smul_add, add_comm ((P.op - Qop) * (P.op - Qop)), hXX_YY, smul_smul]; congr 1
      ring
  isSelfAdjoint := by
    change ContinuousLinearMap.adjoint _ = _
    rw [blockOp_adjoint]
    have hPa : ContinuousLinearMap.adjoint P.op = P.op := P.isSelfAdjoint.adjoint_eq
    have hQa : ContinuousLinearMap.adjoint (1 - opTranspose P.op) = 1 - opTranspose P.op :=
      (compTransposeProjector P).isSelfAdjoint.adjoint_eq
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
    congr 1 <;> simp [map_smulₛₗ, hPa, hQa, h2]
  decayConst := P.decayConst + 1
  corrLength := P.corrLength
  decayConst_pos := by linarith [P.decayConst_pos]
  corrLength_pos := P.corrLength_pos
  decay := fun j k ↦ by
    let Q := compTransposeProjector P
    have hQop : 1 - opTranspose P.op = Q.op := rfl
    rw [blockOp_siteBasis]
    have hnorm1 : ‖(1 : ℂ) / 2‖ = 1 / 2 := by norm_num
    have hnormI : ‖Complex.I / 2‖ = 1 / 2 := by simp
    have hnormNI : ‖-Complex.I / 2‖ = 1 / 2 := by simp
    rcases j with ⟨p, a | a⟩ <;> rcases k with ⟨q, b | b⟩ <;>
    · simp only [hQop, smul_apply, add_apply, sub_apply, inner_smul_right, inner_add_right,
        inner_sub_right, norm_mul, hnorm1, hnormI, hnormNI]
      refine (mul_le_mul_of_nonneg_left
        (le_trans (by first | exact norm_add_le _ _ | exact norm_sub_le _ _)
          (add_le_add (P.decay (p, a) (q, b)) (Q.decay (p, a) (q, b))))
        (by norm_num)).trans ?_
      change (1 / 2 : ℝ) * (P.decayConst * Real.exp (-latDist p q / P.corrLength) +
          (P.decayConst + 1) * Real.exp (-latDist p q / P.corrLength)) ≤
        (P.decayConst + 1) * Real.exp (-latDist p q / P.corrLength)
      have hre : (1 / 2 : ℝ) * (P.decayConst * Real.exp (-latDist p q / P.corrLength) +
          (P.decayConst + 1) * Real.exp (-latDist p q / P.corrLength)) =
          (P.decayConst + 1 / 2) * Real.exp (-latDist p q / P.corrLength) := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

private lemma realSpaceChern_comp {σ : Type*} [Fintype σ] (P Q : GappedProjector σ)
    (hQ : Q.op = 1 - P.op) (S : SectorPartition) :
    realSpaceChern Q S = -realSpaceChern P S := by
  let A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.A
  let B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.B
  let C : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.C
  have hAB : A * B = 0 := by
    rw [show A * B = spatialProj (S.A ∩ S.B) from spatialProj_mul_spatialProj S.A S.B,
      S.disjoint_AB.inter_eq, spatialProj_empty]
  have hBC : B * C = 0 := by
    rw [show B * C = spatialProj (S.B ∩ S.C) from spatialProj_mul_spatialProj S.B S.C,
      S.disjoint_BC.inter_eq, spatialProj_empty]
  have hCA : C * A = 0 := by
    rw [show C * A = spatialProj (S.C ∩ S.A) from spatialProj_mul_spatialProj S.C S.A,
      S.disjoint_CA.inter_eq, spatialProj_empty]
  have hBA : B * A = 0 := by
    rw [show B * A = spatialProj (S.B ∩ S.A) from spatialProj_mul_spatialProj S.B S.A,
      S.disjoint_AB.symm.inter_eq, spatialProj_empty]
  have hCB : C * B = 0 := by
    rw [show C * B = spatialProj (S.C ∩ S.B) from spatialProj_mul_spatialProj S.C S.B,
      S.disjoint_BC.symm.inter_eq, spatialProj_empty]
  have hAC : A * C = 0 := by
    rw [show A * C = spatialProj (S.A ∩ S.C) from spatialProj_mul_spatialProj S.A S.C,
      S.disjoint_CA.symm.inter_eq, spatialProj_empty]
  have hid_aux : ∀ X Y Z : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      X * Y = 0 → Y * Z = 0 →
      (1 - P.op) * X * (1 - P.op) * Y * (1 - P.op) * Z =
        X * P.op * Y * P.op * Z - P.op * X * P.op * Y * P.op * Z := fun X Y Z hXY hYZ ↦ by
    have h1 : (1 - P.op) * X * (1 - P.op) * Y = -((1 - P.op) * X * P.op * Y) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; rw [hXY]; simp
    calc (1 - P.op) * X * (1 - P.op) * Y * (1 - P.op) * Z
        = -((1 - P.op) * X * P.op * Y) * (1 - P.op) * Z := by rw [h1]
      _ = (1 - P.op) * (X * P.op * Y * P.op * Z) := by
          simp only [neg_mul, sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
          rw [hYZ]; simp
      _ = X * P.op * Y * P.op * Z - P.op * X * P.op * Y * P.op * Z := by
          simp only [sub_mul, one_mul, mul_assoc]
  have hid1 : Q.op * A * Q.op * B * Q.op * C =
      A * P.op * B * P.op * C - P.op * A * P.op * B * P.op * C := hQ ▸ hid_aux A B C hAB hBC
  have hid2 : Q.op * C * Q.op * B * Q.op * A =
      C * P.op * B * P.op * A - P.op * C * P.op * B * P.op * A := hQ ▸ hid_aux C B A hCB hBA
  have htc1 := isTraceClassOp_spatialProj_triple P S
  have htc2 : IsTraceClassOp (C * P.op * B * P.op * A) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_spatialProj_triple P S.reflect
  have htr1 : (A * P.op * B * P.op * C).operatorTrace = 0 := by
    rw [← show (A * P.op * B * P.op * C) * C = A * P.op * B * P.op * C by
        rw [mul_assoc _ C, spatialProj_idem S.C],
      ← operatorTrace_mul_comm htc1 C,
      show C * (A * P.op * B * P.op * C) = 0 by simp only [← mul_assoc, hCA, zero_mul],
      ContinuousLinearMap.operatorTrace_zero]
  have htr2 : (C * P.op * B * P.op * A).operatorTrace = 0 := by
    rw [← show (C * P.op * B * P.op * A) * A = C * P.op * B * P.op * A by
        rw [mul_assoc _ A, spatialProj_idem S.A],
      ← operatorTrace_mul_comm htc2 A,
      show A * (C * P.op * B * P.op * A) = 0 by simp only [← mul_assoc, hAC, zero_mul],
      ContinuousLinearMap.operatorTrace_zero]
  have hP1 := isTraceClassOp_triple_sector P S
  have hP2 : IsTraceClassOp (P.op * C * P.op * B * P.op * A) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_triple_sector P S.reflect
  rw [realSpaceChern_def Q S, realSpaceChern_def P S]
  change (12 * Real.pi * Complex.I) *
      (Q.op * A * Q.op * B * Q.op * C - Q.op * C * Q.op * B * Q.op * A).operatorTrace = _
  rw [hid1, hid2, operatorTrace_sub (htc1.sub hP1) (htc2.sub hP2),
    operatorTrace_sub htc1 hP1, operatorTrace_sub htc2 hP2, htr1, htr2,
    operatorTrace_sub hP1 hP2]
  ring

private lemma realSpaceChern_transpose {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) :
    realSpaceChern (transposeProjector P) S = -realSpaceChern P S := by
  let PT := transposeProjector P
  let A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.A
  let B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.B
  let C : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.C
  have hspatialT : ∀ U : Set (ℤ × ℤ),
      opTranspose (spatialProj U : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
        spatialProj U := fun U ↦ by
    classical
    refine clm_ext_siteBasis fun k ↦ ext_inner_siteBasis_left fun j ↦ ?_
    rw [inner_siteBasis_opTranspose (spatialProj_isSelfAdjoint U) j k,
      spatialProj_siteBasis U j, spatialProj_siteBasis U k]
    by_cases hj : j.1 ∈ U <;> by_cases hk : k.1 ∈ U
    · simp [hj, hk, inner_siteBasis, eq_comm]
    · have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [hj, hk, inner_siteBasis, hjk]
    · have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
      simp [hj, hk, inner_siteBasis, hjk]
    · simp [hj, hk]
  have hT_eq1 : opTranspose (PT.op * A * PT.op * B * PT.op * C) =
      C * P.op * B * P.op * A * P.op := by
    dsimp only [PT, A, B, C, transposeProjector]
    simp only [opTranspose_mul, hspatialT, opTranspose_opTranspose, mul_assoc]
  have hT_eq2 : opTranspose (PT.op * C * PT.op * B * PT.op * A) =
      A * P.op * B * P.op * C * P.op := by
    dsimp only [PT, A, B, C, transposeProjector]
    simp only [opTranspose_mul, hspatialT, opTranspose_opTranspose, mul_assoc]
  have htr_T : ∀ T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      IsTraceClassOp T → IsTraceClassOp (opTranspose T) →
      (opTranspose T).operatorTrace = T.operatorTrace := fun T hT hTT ↦ by
    rw [operatorTrace_eq_tsum_siteBasis hT, operatorTrace_eq_tsum_siteBasis hTT]
    refine tsum_congr fun j ↦ ?_
    rw [opTranspose_apply, inner_conjHilbert_right, conjHilbert_siteBasis,
      ContinuousLinearMap.adjoint_inner_left]
  have h1 := isTraceClassOp_triple_sector PT S
  have h2 : IsTraceClassOp (PT.op * C * PT.op * B * PT.op * A) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_triple_sector PT S.reflect
  have hP1_mid : IsTraceClassOp (C * P.op * B * P.op * A) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_spatialProj_triple P S.reflect
  have hP2_mid := isTraceClassOp_spatialProj_triple P S
  have hP1 := isTraceClassOp_triple_sector P S
  have hP2 : IsTraceClassOp (P.op * C * P.op * B * P.op * A) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_triple_sector P S.reflect
  have htr1 : (PT.op * A * PT.op * B * PT.op * C).operatorTrace =
      (P.op * C * P.op * B * P.op * A).operatorTrace := by
    have hTT : IsTraceClassOp (opTranspose (PT.op * A * PT.op * B * PT.op * C)) :=
      hT_eq1 ▸ hP1_mid.mul_right P.op
    rw [← htr_T _ h1 hTT, hT_eq1, ← operatorTrace_mul_comm hP1_mid P.op]
    simp only [mul_assoc]
  have htr2 : (PT.op * C * PT.op * B * PT.op * A).operatorTrace =
      (P.op * A * P.op * B * P.op * C).operatorTrace := by
    have hTT : IsTraceClassOp (opTranspose (PT.op * C * PT.op * B * PT.op * A)) :=
      hT_eq2 ▸ hP2_mid.mul_right P.op
    rw [← htr_T _ h2 hTT, hT_eq2, ← operatorTrace_mul_comm hP2_mid P.op]
    dsimp only [A, B, C]; simp only [mul_assoc]
  rw [realSpaceChern_def PT S, realSpaceChern_def P S]
  change (12 * Real.pi * Complex.I) *
      (PT.op * A * PT.op * B * PT.op * C - PT.op * C * PT.op * B * PT.op * A).operatorTrace = _
  rw [operatorTrace_sub h1 h2, htr1, htr2, ← operatorTrace_sub hP2 hP1,
    show (P.op * C * P.op * B * P.op * A - P.op * A * P.op * B * P.op * C) =
      -(P.op * A * P.op * B * P.op * C - P.op * C * P.op * B * P.op * A) by abel,
    operatorTrace_neg (hP1.sub hP2)]
  ring

/-- Majorana spectrum doubling for Kitaev's real-space Chern number (Section 2.1, line 351;
Eqs. 2.5, 2.7): $\nu(P_{\mathrm{Maj}}) = 2\nu(P)$. -/
theorem majoranaDoubleProjector_chern {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition := standardKitaevPartition) :
    realSpaceChern (majoranaDoubleProjector P) S = 2 * realSpaceChern P S := by
  let PMaj := majoranaDoubleProjector P
  let Q := compTransposeProjector P
  let c0 : ℂ := 1 / (Real.sqrt 2 : ℂ)
  let c1 : ℂ := -Complex.I / (Real.sqrt 2 : ℂ)
  let c2 : ℂ := Complex.I / (Real.sqrt 2 : ℂ)
  let W : SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert (σ ⊕ σ) :=
    blockOp (c0 • 1) (c0 • 1) (c1 • 1) (c2 • 1)
  let Ws : SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert (σ ⊕ σ) :=
    blockOp (c0 • 1) (c2 • 1) (c0 • 1) (c1 • 1)
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hhalf : c0 * c0 = 1 / 2 := by dsimp [c0]; rw [div_mul_div_comm, one_mul, hsqrt2]
  have hc02 : c0 * c2 = Complex.I / 2 := by dsimp [c0, c2]; rw [div_mul_div_comm, one_mul, hsqrt2]
  have hc01 : c0 * c1 = -Complex.I / 2 := by dsimp [c0, c1]; rw [div_mul_div_comm, one_mul, hsqrt2]
  have hc12 : c1 * c2 = 1 / 2 := by
    dsimp [c1, c2]; rw [div_mul_div_comm, hsqrt2, neg_mul, Complex.I_mul_I, neg_neg]
  have hc11 : c1 * c1 = -(1 / 2 : ℂ) := by
    dsimp [c1]; rw [div_mul_div_comm, hsqrt2, neg_mul_neg, Complex.I_mul_I]; ring
  have hc22 : c2 * c2 = -(1 / 2 : ℂ) := by
    dsimp [c2]; rw [div_mul_div_comm, hsqrt2, Complex.I_mul_I]; ring
  have hc10 : c1 * c0 = -Complex.I / 2 := mul_comm c1 c0 ▸ hc01
  have hc20 : c2 * c0 = Complex.I / 2 := mul_comm c2 c0 ▸ hc02
  have hc21 : c2 * c1 = 1 / 2 := mul_comm c2 c1 ▸ hc12
  have hWWs : W * Ws = 1 := by
    dsimp only [W, Ws]; rw [blockOp_mul, ← blockOp_one]
    simp only [mul_smul_comm, smul_smul, mul_one,
      hhalf, hc02, hc01, hc12, hc10, hc20, hc21]
    congr 1 <;> module
  have hWsW : Ws * W = 1 := by
    dsimp only [W, Ws]; rw [blockOp_mul, ← blockOp_one]
    simp only [mul_smul_comm, smul_smul, mul_one,
      hhalf, hc11, hc22, hc12, hc21]
    congr 1 <;> module
  have hPMaj_fac : PMaj.op = W * blockOp P.op 0 0 Q.op * Ws := by
    dsimp only [PMaj, W, Ws, Q, majoranaDoubleProjector, compTransposeProjector]
    rw [blockOp_mul, blockOp_mul]
    simp only [mul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_smul, hhalf, hc02, hc01, hc12, hc10, hc20, hc21]
    congr 1 <;> module
  have hW_comm_spatial : ∀ U : Set (ℤ × ℤ),
      W * (spatialProj U : SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert (σ ⊕ σ)) =
        spatialProj U * W ∧
      Ws * (spatialProj U : SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert (σ ⊕ σ)) =
        spatialProj U * Ws := fun U ↦ by
    rw [spatialProj_eq_blockOp]
    constructor
    · dsimp only [W]; rw [blockOp_mul, blockOp_mul]
      simp only [mul_zero, smul_zero, add_zero, zero_add, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one]
    · dsimp only [Ws]; rw [blockOp_mul, blockOp_mul]
      simp only [mul_zero, smul_zero, add_zero, zero_add, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one]
  let A₀ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.A
  let B₀ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.B
  let C₀ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.C
  have htriple_eq : ∀ U V R : Set (ℤ × ℤ),
      PMaj.op * spatialProj U * PMaj.op * spatialProj V * PMaj.op * spatialProj R =
        W * blockOp (P.op * spatialProj U * P.op * spatialProj V * P.op * spatialProj R) 0 0
          (Q.op * spatialProj U * Q.op * spatialProj V * Q.op * spatialProj R) * Ws :=
    fun U V R ↦ by
      have hU := hW_comm_spatial U; have hV := hW_comm_spatial V; have hR := hW_comm_spatial R
      have e1 : Ws * spatialProj U * W = spatialProj U := by rw [hU.2, mul_assoc, hWsW, mul_one]
      have e2 : Ws * spatialProj V * W = spatialProj V := by rw [hV.2, mul_assoc, hWsW, mul_one]
      have hblock_sp : ∀ (X Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (Z : Set (ℤ × ℤ)),
          blockOp X 0 0 Y * (spatialProj Z :
            SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert (σ ⊕ σ)) =
            blockOp (X * spatialProj Z) 0 0 (Y * spatialProj Z) := fun X Y Z ↦ by
        rw [spatialProj_eq_blockOp, blockOp_mul]; simp
      calc PMaj.op * spatialProj U * PMaj.op * spatialProj V * PMaj.op * spatialProj R
          = W * blockOp P.op 0 0 Q.op * (Ws * spatialProj U * W) * blockOp P.op 0 0 Q.op *
              (Ws * spatialProj V * W) * blockOp P.op 0 0 Q.op * (Ws * spatialProj R) := by
            rw [hPMaj_fac]; simp only [mul_assoc]
        _ = W * (blockOp P.op 0 0 Q.op * spatialProj U * blockOp P.op 0 0 Q.op *
              spatialProj V * blockOp P.op 0 0 Q.op * spatialProj R) * Ws := by
            rw [e1, e2, hR.2]; simp only [mul_assoc]
        _ = W * blockOp (P.op * spatialProj U * P.op * spatialProj V * P.op * spatialProj R) 0 0
              (Q.op * spatialProj U * Q.op * spatialProj V * Q.op * spatialProj R) * Ws := by
            simp only [hblock_sp, blockOp_mul, zero_mul, mul_zero, add_zero, zero_add]
  have htr_block : ∀ X Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      IsTraceClassOp X → IsTraceClassOp Y → IsTraceClassOp (blockOp X 0 0 Y) →
      (blockOp X 0 0 Y).operatorTrace = X.operatorTrace + Y.operatorTrace := by
    intro X Y hX hY hXY
    let PL := blockOp (1 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) 0 0 0
    let PR := blockOp 0 0 0 (1 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    have hsplit : blockOp X 0 0 Y = blockOp X 0 0 0 + blockOp 0 0 0 Y := by
      ext1 ψ; simp only [blockOp, add_apply, ContinuousLinearMap.comp_apply, zero_apply,
        map_zero, add_zero, zero_add]
    have hL_eq : blockOp X 0 0 Y * PL = blockOp X 0 0 0 := by dsimp [PL]; rw [blockOp_mul]; simp
    have hR_eq : blockOp X 0 0 Y * PR = blockOp 0 0 0 Y := by dsimp [PR]; rw [blockOp_mul]; simp
    have hL_tc : IsTraceClassOp (blockOp X 0 0 0) := hL_eq ▸ hXY.mul_right PL
    have hR_tc : IsTraceClassOp (blockOp 0 0 0 Y) := hR_eq ▸ hXY.mul_right PR
    have hL_tr : (blockOp X 0 0 0).operatorTrace = X.operatorTrace := by
      rw [operatorTrace_eq_tsum_siteBasis hL_tc, operatorTrace_eq_tsum_siteBasis hX]
      have hcongr : (∑' j : LatticeSite σ, ⟪siteBasis j, X (siteBasis j)⟫_ℂ) =
          ∑' j : LatticeSite σ,
            ⟪siteBasis (siteInl j), blockOp X 0 0 0 (siteBasis (siteInl j))⟫_ℂ :=
        tsum_congr fun ⟨p, a⟩ ↦ by rw [blockOp_siteBasis]; rfl
      rw [hcongr]
      refine (Function.Injective.tsum_eq
        (f := fun j : LatticeSite (σ ⊕ σ) ↦ ⟪siteBasis j, blockOp X 0 0 0 (siteBasis j)⟫_ℂ)
        siteInl_injective ?_).symm
      rintro ⟨p, a | a⟩ hk
      · exact ⟨(p, a), rfl⟩
      · exact False.elim (hk (by dsimp only; rw [blockOp_siteBasis]; simp))
    have hR_tr : (blockOp 0 0 0 Y).operatorTrace = Y.operatorTrace := by
      rw [operatorTrace_eq_tsum_siteBasis hR_tc, operatorTrace_eq_tsum_siteBasis hY]
      have hcongr : (∑' j : LatticeSite σ, ⟪siteBasis j, Y (siteBasis j)⟫_ℂ) =
          ∑' j : LatticeSite σ,
            ⟪siteBasis (siteInr j), blockOp 0 0 0 Y (siteBasis (siteInr j))⟫_ℂ :=
        tsum_congr fun ⟨p, a⟩ ↦ by rw [blockOp_siteBasis]; rfl
      rw [hcongr]
      refine (Function.Injective.tsum_eq
        (f := fun j : LatticeSite (σ ⊕ σ) ↦ ⟪siteBasis j, blockOp 0 0 0 Y (siteBasis j)⟫_ℂ)
        siteInr_injective ?_).symm
      rintro ⟨p, a | a⟩ hk
      · exact False.elim (hk (by dsimp only; rw [blockOp_siteBasis]; simp))
      · exact ⟨(p, a), rfl⟩
    rw [hsplit, operatorTrace_add hL_tc hR_tc, hL_tr, hR_tr]
  have h1 := isTraceClassOp_triple_sector PMaj S
  have h2 : IsTraceClassOp
      (PMaj.op * spatialProj S.C * PMaj.op * spatialProj S.B * PMaj.op * spatialProj S.A) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_triple_sector PMaj S.reflect
  let X₁ := P.op * A₀ * P.op * B₀ * P.op * C₀
  let Y₁ := Q.op * A₀ * Q.op * B₀ * Q.op * C₀
  let X₂ := P.op * C₀ * P.op * B₀ * P.op * A₀
  let Y₂ := Q.op * C₀ * Q.op * B₀ * Q.op * A₀
  have he1 : PMaj.op * spatialProj S.A * PMaj.op * spatialProj S.B * PMaj.op * spatialProj S.C =
      W * blockOp X₁ 0 0 Y₁ * Ws := htriple_eq S.A S.B S.C
  have he2 : PMaj.op * spatialProj S.C * PMaj.op * spatialProj S.B * PMaj.op * spatialProj S.A =
      W * blockOp X₂ 0 0 Y₂ * Ws := htriple_eq S.C S.B S.A
  have hB1_tc : IsTraceClassOp (blockOp X₁ 0 0 Y₁) := by
    have h := (h1.mul_left Ws).mul_right W
    rwa [he1, ← mul_assoc, ← mul_assoc, hWsW, one_mul, mul_assoc, hWsW, mul_one] at h
  have hB2_tc : IsTraceClassOp (blockOp X₂ 0 0 Y₂) := by
    have h := (h2.mul_left Ws).mul_right W
    rwa [he2, ← mul_assoc, ← mul_assoc, hWsW, one_mul, mul_assoc, hWsW, mul_one] at h
  have htr_conj : ∀ B : SingleParticleHilbert (σ ⊕ σ) →L[ℂ] SingleParticleHilbert (σ ⊕ σ),
      IsTraceClassOp B → (W * B * Ws).operatorTrace = B.operatorTrace := fun B hB ↦ by
    rw [← operatorTrace_mul_comm (hB.mul_left W) Ws, ← mul_assoc, hWsW, one_mul]
  have hX1 := isTraceClassOp_triple_sector P S
  have hY1 := isTraceClassOp_triple_sector Q S
  have hX2 : IsTraceClassOp X₂ := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_triple_sector P S.reflect
  have hY2 : IsTraceClassOp Y₂ := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_triple_sector Q S.reflect
  have hmaj_chern : realSpaceChern PMaj S = realSpaceChern P S + realSpaceChern Q S := by
    rw [realSpaceChern_def PMaj S, realSpaceChern_def P S, realSpaceChern_def Q S]
    rw [operatorTrace_sub h1 h2, he1, he2, htr_conj _ hB1_tc, htr_conj _ hB2_tc,
      htr_block X₁ Y₁ hX1 hY1 hB1_tc, htr_block X₂ Y₂ hX2 hY2 hB2_tc,
      operatorTrace_sub hX1 hX2, operatorTrace_sub hY1 hY2]
    ring
  rw [hmaj_chern, realSpaceChern_comp (transposeProjector P) Q rfl S,
    realSpaceChern_transpose P S]
  ring

/-- Chiral central charge of the Majorana doubled projector (Section 2.1, line 351; Eq. 2.7):
$c_-(\nu(P_{\mathrm{Maj}})) = \nu(P)$. -/
theorem majoranaDoubleProjector_centralCharge {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition := standardKitaevPartition) :
    chiralCentralChargeMajorana (realSpaceChern (majoranaDoubleProjector P) S) =
      realSpaceChern P S := by
  rw [majoranaDoubleProjector_chern P S, chiralCentralChargeMajorana_def]; ring

end MajoranaDoubling

end Papers.arxiv_2211_04510
