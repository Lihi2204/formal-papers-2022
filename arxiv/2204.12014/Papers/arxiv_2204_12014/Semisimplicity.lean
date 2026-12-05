module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.Defs
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Instances.Matrix

import PaperLib.MeasureTheory.Group.CompactSemidirectHaar
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Semisimplicity and Matrix Polarizing Subgroups

Formalization of Sections 2.2 and 2.3 of Chase Bender and Debraj Chakrabarti,
*Polarization identities* (`arXiv:2204.12014`):

* **Proposition 2.4 (`\ref{prop-structure1}`)**: `exists_invariant_inner_product`
  (`\ref{eq-iprb}`, `\ref{eq-ipra}`), `exists_starAlgHom_injective_matrix` (`\ref{eq-rho}`),
  `isPolarizable_of_generatesStarAlgebra`, `IsPolarizing.isPolarizable`,
  `isPolarizable_iff_exists_compact_generates`.
* **Finite products**: `piUnitaryContinuousMulEquiv`, `piUnitarySubgroup`, `isPolarizable_pi_iff`,
  `haarIntegral_pi_eval`, and `isPolarizing_pi`.
* **Proposition 2.6 (`\ref{prop-polargroupsMnA}`, `\ref{eq-semidirect}`)**: `diagUnitarySubgroup`,
  `permMatrixSubgroup`, `diagPermSubgroup`, and `isPolarizing_diagPermSubgroup`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2204_12014

/-! ### 1. Weyl averaging and structure of algebras with a compact generating unitary group -/

section StructureProposition

private lemma continuous_basisDot {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (b : Module.Basis (Fin (Module.finrank ℝ A)) ℝ A) (G : Subgroup (unitary A)) (α β : A) :
    Continuous (fun g : G ↦
      ∑ i, b.equivFun ((g.1 : A) * α) i * b.equivFun ((g.1 : A) * β) i) := by
  have _ := t2Space_of_isModuleTopology A; have _ := isTopologicalRing_of_isModuleTopology A
  have _ := IsModuleTopology.isTopologicalAddGroup ℝ A
  have hc : ∀ γ i, Continuous (fun g : G ↦ b.equivFun ((g.1 : A) * γ) i) := fun γ i ↦
    (continuous_apply i).comp ((LinearMap.continuous_of_finiteDimensional
      b.equivFun.toLinearMap).comp
        ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const))
  exact continuous_finsetSum Finset.univ fun i _ ↦ (hc α i).mul (hc β i)

/-- **Proposition 2.4 (`\ref{prop-structure1}`), part (1) (`\ref{eq-iprb}`)**: if `(A, *)` is a
finite-dimensional real `$*$-algebra` and `G ≤ unitary A` is a compact subgroup generating `A`,
then `A` admits a symmetric positive-definite `ℝ`-bilinear form `B` invariant under left unitary
multiplication (`\ref{eq-ipra}`) and satisfying `B (η * α) β = B α (star η * β)`. -/
theorem exists_invariant_inner_product {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (G : Subgroup (unitary A)) [CompactSpace G] (hG : GeneratesStarAlgebra G) :
    ∃ B : LinearMap.BilinForm ℝ A, B.IsSymm ∧ (∀ a : A, a ≠ 0 → 0 < B a a) ∧
      ∀ η α β : A, B (η * α) β = B α (star η * β) := by
  have _ := isTopologicalGroup_unitary A; let b := Module.finBasis ℝ A
  let B₀ : LinearMap.BilinForm ℝ A := LinearMap.mk₂ ℝ
    (fun x y : A ↦ ∑ i, b.equivFun x i * b.equivFun y i)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_left_comm])
  let B : LinearMap.BilinForm ℝ A := LinearMap.mk₂ ℝ
    (fun α β : A ↦ haarIntegral G (fun g : G ↦ B₀ ((g.1 : A) * α) ((g.1 : A) * β)))
    (fun α₁ α₂ β ↦ by
      simp only [mul_add, map_add, LinearMap.add_apply]
      exact haarIntegral_add (continuous_basisDot b G α₁ β) (continuous_basisDot b G α₂ β))
    (fun r α β ↦ by
      simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact haarIntegral_smul G r _)
    (fun α β₁ β₂ ↦ by
      simp only [mul_add, map_add]
      exact haarIntegral_add (continuous_basisDot b G α β₁) (continuous_basisDot b G α β₂))
    (fun r α β ↦ by
      simp only [mul_smul_comm, map_smul, smul_eq_mul]; exact haarIntegral_smul G r _)
  refine ⟨B, ⟨fun α β ↦ ?_⟩, fun a ha ↦ ?_, ?_⟩
  · change haarIntegral G (fun g : G ↦ ∑ i, b.equivFun ((g.1 : A) * α) i *
        b.equivFun ((g.1 : A) * β) i) = haarIntegral G (fun g : G ↦
        ∑ i, b.equivFun ((g.1 : A) * β) i * b.equivFun ((g.1 : A) * α) i)
    exact congrArg (haarIntegral G) (funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  · have hpos : ∀ g : G, 0 < B₀ ((g.1 : A) * a) ((g.1 : A) * a) := fun g ↦ by
      have hga : (g.1 : A) * a ≠ 0 :=
        fun hz ↦ ha (by simpa [← mul_assoc] using congrArg (star (g.1 : A) * ·) hz)
      have hc : b.equivFun ((g.1 : A) * a) ≠ 0 :=
        fun hz ↦ hga (b.equivFun.injective (by simpa using hz))
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
      change 0 < ∑ i, b.equivFun ((g.1 : A) * a) i * b.equivFun ((g.1 : A) * a) i
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hf := continuous_basisDot b G a a
    obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn
      (⟨(1 : G), Set.mem_univ _⟩ : (Set.univ : Set G).Nonempty) hf.continuousOn
    let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
    have hle : (∫ _ : G, B₀ ((g₀.1 : A) * a) ((g₀.1 : A) * a) ∂TauCeti.haarProb G) ≤
        ∫ g : G, B₀ ((g.1 : A) * a) ((g.1 : A) * a) ∂TauCeti.haarProb G :=
      MeasureTheory.integral_mono (integrable_const _)
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun g ↦ hg₀ (Set.mem_univ g)
    rw [integral_const, probReal_univ, one_smul] at hle
    change 0 < haarIntegral G (fun g : G ↦ B₀ ((g.1 : A) * a) ((g.1 : A) * a))
    rw [haarIntegral_real_eq]; exact lt_of_lt_of_le (hpos g₀) hle
  · have hG_adj : ∀ (h : G) (α β : A), B ((h.1 : A) * α) β = B α (star (h.1 : A) * β) := by
      intro h α β
      calc B ((h.1 : A) * α) β
          = B ((h.1 : A) * α) ((h.1 : A) * (star (h.1 : A) * β)) := by
              rw [← mul_assoc, mem_unitary_iff_mul_star_eq_one.mp h.1.2, one_mul]
        _ = B α (star (h.1 : A) * β) := by
              change haarIntegral G _ = haarIntegral G _
              convert haarIntegral_mul_right G h
                (fun g : G ↦ B₀ ((g.1 : A) * α) ((g.1 : A) * (star (h.1 : A) * β))) using 2
              simp only [Subgroup.coe_mul, Submonoid.coe_mul, mul_assoc]
    intro η α β
    have hη : η ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))) :=
      (generatesStarAlgebra_iff_span_eq_top G).mp hG ▸ trivial
    induction hη using Submodule.span_induction generalizing α β with
    | mem _ hu => rcases hu with ⟨g, hg, rfl⟩; exact hG_adj ⟨g, hg⟩ α β
    | zero => simp
    | add _ _ _ _ hx hy => simp only [add_mul, star_add, map_add, LinearMap.add_apply, hx, hy]
    | smul _ _ _ hx => simp only [smul_mul_assoc, star_smul, star_trivial, map_smul,
        LinearMap.smul_apply, smul_eq_mul, hx]

/-- **Proposition 2.4 (`\ref{prop-structure1}`), part (2) (`\ref{eq-rho}`)**: under the same
hypotheses, `(A, *)` admits an injective `$*$-algebra` homomorphism into
`Matrix (Fin n) (Fin n) ℝ` with transpose `star M = Mᵀ`, where `n = Module.finrank ℝ A`. -/
theorem exists_starAlgHom_injective_matrix {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (G : Subgroup (unitary A)) [CompactSpace G] (hG : GeneratesStarAlgebra G) :
    ∃ ρ : A →⋆ₐ[ℝ] Matrix (Fin (Module.finrank ℝ A)) (Fin (Module.finrank ℝ A)) ℝ,
      Function.Injective ρ := by
  classical
  obtain ⟨B, hB_symm, hB_pos, hB_adj⟩ := exists_invariant_inner_product G hG
  let n := Module.finrank ℝ A; let b := Module.finBasis ℝ A
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.BilinForm.toMatrix b B
  have hM_posdef : M.PosDef := (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b B
    hB_symm).mp (fun a ha ↦ by simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hB_pos a ha)
  have hM_herm := hM_posdef.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := hM_herm.eigenvectorUnitary
  have heig_pos : ∀ i : Fin n, 0 < hM_herm.eigenvalues i := fun i ↦ by
    have hv : (⇑(hM_herm.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := fun hz ↦ by
      have h0 : hM_herm.eigenvectorBasis i = 0 := by ext k; exact congrFun hz k
      simpa [h0] using hM_herm.eigenvectorBasis.orthonormal.1 i
    rw [hM_herm.eigenvalues_eq i]
    simpa [RCLike.re_to_real] using hM_posdef.dotProduct_mulVec_pos hv
  let d : Fin n → ℝ := fun i ↦ (Real.sqrt (hM_herm.eigenvalues i))⁻¹
  let D := Matrix.diagonal d
  let DInv := Matrix.diagonal fun i ↦ Real.sqrt (hM_herm.eigenvalues i)
  let C := U * D; let CInv := DInv * Uᵀ
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
  have hUU' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
  have hDDInv : D * DInv = 1 := by
    simp [D, DInv, d, fun i ↦ (Real.sqrt_pos.mpr (heig_pos i)).ne']
  have hDInvD : DInv * D = 1 := by
    simp [D, DInv, d, fun i ↦ (Real.sqrt_pos.mpr (heig_pos i)).ne']
  have hCCInv : C * CInv = 1 := by
    rw [show C * CInv = U * (D * DInv) * Uᵀ from by simp only [C, CInv, mul_assoc],
      hDDInv, mul_one, hUU]
  have hCInvC : CInv * C = 1 := by
    rw [show CInv * C = DInv * (Uᵀ * U) * D from by simp only [C, CInv, mul_assoc],
      hUU', mul_one, hDInvD]
  let e : Module.Basis (Fin n) ℝ A := b.map (Matrix.toLinOfInv b b hCCInv hCInvC)
  have he_ortho : ∀ i j : Fin n, B (e i) (e j) = if i = j then 1 else 0 := by
    have hspec : M = U * Matrix.diagonal hM_herm.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id]
        using hM_herm.spectral_theorem
    have hCMC : Cᵀ * M * C = 1 := by
      rw [hspec]
      calc (U * D)ᵀ * (U * Matrix.diagonal hM_herm.eigenvalues * Uᵀ) * (U * D)
          = D * (Uᵀ * U) * Matrix.diagonal hM_herm.eigenvalues * (Uᵀ * U) * D := by
              simp only [D, Matrix.transpose_mul, Matrix.diagonal_transpose, mul_assoc]
        _ = Matrix.diagonal (fun i ↦ d i * hM_herm.eigenvalues i * d i) := by
              simp only [D, hUU', mul_one, Matrix.diagonal_mul_diagonal]
        _ = 1 := by
              rw [← Matrix.diagonal_one]; congr 1; ext i; dsimp [d]
              rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (heig_pos i).le,
                inv_mul_cancel₀ (heig_pos i).ne']
    intro i j
    simp only [e, Module.Basis.map_apply, Matrix.toLinOfInv_apply, Matrix.toLin_self b b C,
      map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcalc : (∑ x, C x j * ∑ k, C k i * B (b k) (b x)) = (Cᵀ * M * C) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, LinearMap.BilinForm.toMatrix_apply,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcalc, hCMC, Matrix.one_apply]
  let ρAlg : A →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (LinearMap.toMatrixAlgEquiv e).toAlgHom.comp (Algebra.lmul ℝ A)
  have hρ_entry : ∀ (α : A) (i j : Fin n), ρAlg α i j = B (α * e j) (e i) := fun α i j ↦ by
    have hmul : α * e j = ∑ k, ρAlg α k j • e k := by
      simp [ρAlg, LinearMap.toMatrixAlgEquiv_apply]
    rw [hmul, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, he_ortho]; simp
  refine ⟨⟨ρAlg, fun α ↦ ?_⟩,
    (LinearMap.toMatrixAlgEquiv e).injective.comp Algebra.lmul_injective⟩
  ext i j; calc (ρAlg (star α)) i j = B (star α * e j) (e i) := hρ_entry (star α) i j
    _ = B (e j) (star (star α) * e i) := hB_adj (star α) (e j) (e i)
    _ = B (α * e i) (e j) := by rw [star_star, hB_symm.eq]
    _ = (star (ρAlg α)) i j := by simp [← hρ_entry α j i]

/-- **Proposition 2.4 (`\ref{prop-structure1}`), part (3)**: if `(A, *)` is a finite-dimensional
real `$*$-algebra` admitting a compact generating subgroup `G ≤ unitary A`, then `(A, *)` is
polarizable. -/
theorem isPolarizable_of_generatesStarAlgebra {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (G : Subgroup (unitary A)) [CompactSpace G] (hG : GeneratesStarAlgebra G) :
    IsPolarizable A := by
  obtain ⟨ρ, hρ_inj⟩ := exists_starAlgHom_injective_matrix G hG
  let n := Module.finrank ℝ A; let ρL : A →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := ρ.toAlgHom.toLinearMap
  have _ := t2Space_of_isModuleTopology A; have _ := IsModuleTopology.isTopologicalAddGroup ℝ A
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective ρL (LinearMap.ker_eq_bot.mpr hρ_inj)
  have hclosedEmb : Topology.IsClosedEmbedding ρ :=
    Function.LeftInverse.isClosedEmbedding (fun x ↦ congrArg (fun f ↦ f x) hψ)
      (LinearMap.continuous_of_finiteDimensional ψ) (LinearMap.continuous_of_finiteDimensional ρL)
  have hpre : (unitary A : Set A) =
      ρ ⁻¹' (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    ext u; simp only [SetLike.mem_coe, Set.mem_preimage, mem_unitary_iff_mul_star_eq_one,
      Matrix.mem_orthogonalGroup_iff]
    have hstar : (ρ u)ᵀ = ρ (star u) := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (map_star ρ u).symm
    exact ⟨fun hu ↦ by rw [hstar, ← map_mul, hu, map_one],
      fun hu ↦ hρ_inj (by rwa [hstar, ← map_mul, ← map_one ρ] at hu)⟩
  have hcompO : IsCompact (Matrix.orthogonalGroup (Fin n) ℝ :
      Set (Matrix (Fin n) (Fin n) ℝ)) := by
    rw [show (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
        (Matrix.unitaryGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) by
      ext; simp [Matrix.mem_orthogonalGroup_iff]]
    exact TauCeti.Matrix.isCompact_unitaryGroup
  rw [isPolarizable_def]
  refine ⟨isCompact_iff_compactSpace.mp (hpre ▸ hclosedEmb.isCompact_preimage hcompO), ?_⟩
  rw [generatesStarAlgebra_iff_span_eq_top] at hG ⊢
  have hsub : Subtype.val '' (G : Set (unitary A)) ⊆
      Subtype.val '' ((⊤ : Subgroup (unitary A)) : Set (unitary A)) :=
    fun _ ⟨g, _, h⟩ ↦ ⟨g, trivial, h⟩
  exact eq_top_iff.mpr fun _ _ ↦ Submodule.span_mono hsub (by rw [hG]; trivial)

/-- Every algebra admitting a polarizing subgroup is polarizable (Section 1.2, Fact (c)). -/
theorem IsPolarizing.isPolarizable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Subgroup (unitary A)} (hG : IsPolarizing G) : IsPolarizable A := by
  rw [isPolarizing_iff] at hG; rcases hG with ⟨hcomp, hspan, _⟩
  have _ : CompactSpace G := hcomp
  exact isPolarizable_of_generatesStarAlgebra G
    ((generatesStarAlgebra_iff_span_eq_top G).mpr hspan)

/-- A finite-dimensional real `$*$-algebra` is polarizable if and only if its unitary group
contains a compact subgroup generating `A`. -/
theorem isPolarizable_iff_exists_compact_generates {A : Type*} [Ring A] [StarRing A]
    [Algebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] :
    IsPolarizable A ↔ ∃ G : Subgroup (unitary A), CompactSpace G ∧ GeneratesStarAlgebra G :=
  ⟨fun hA ↦ by
    rw [isPolarizable_def] at hA; have _ : CompactSpace (unitary A) := hA.1
    exact ⟨⊤, (Homeomorph.Set.univ (unitary A)).symm.compactSpace, hA.2⟩,
   fun ⟨G, hcomp, hgen⟩ ↦ by
    have _ : CompactSpace G := hcomp; exact isPolarizable_of_generatesStarAlgebra G hgen⟩

end StructureProposition

/-! ### 2. Direct sums / finite products of polarizable and polarizing structures -/

section ProductPolarizability

/-- Canonical topological group isomorphism between a finite product of unitary groups and the
unitary group of the product `$*$-algebra`. -/
def piUnitaryContinuousMulEquiv {N : ℕ} (A : Fin N → Type*) [∀ j, Ring (A j)]
    [∀ j, StarRing (A j)] [∀ j, TopologicalSpace (A j)] :
    (∀ j, unitary (A j)) ≃ₜ* unitary (∀ j, A j) where
  toFun u := ⟨fun j ↦ (u j : A j), Unitary.mem_iff.mpr
    ⟨funext fun j ↦ Unitary.coe_star_mul_self (u j),
     funext fun j ↦ Unitary.coe_mul_star_self (u j)⟩⟩
  invFun v j := ⟨(v : ∀ k, A k) j, Unitary.mem_iff.mpr
    ⟨congrFun (Unitary.coe_star_mul_self v) j, congrFun (Unitary.coe_mul_star_self v) j⟩⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  continuous_toFun :=
    (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)).subtype_mk _
  continuous_invFun :=
    continuous_pi fun j ↦ ((continuous_apply j).comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_piUnitaryContinuousMulEquiv_apply {N : ℕ} (A : Fin N → Type*) [∀ j, Ring (A j)]
    [∀ j, StarRing (A j)] [∀ j, TopologicalSpace (A j)] (u : ∀ j, unitary (A j)) (j : Fin N) :
    ((piUnitaryContinuousMulEquiv A u : unitary (∀ k, A k)) : ∀ k, A k) j = (u j : A j) := (rfl)

/-- The product subgroup `∏ j, G j` embedded inside `unitary (∀ j, A j)`. -/
def piUnitarySubgroup {N : ℕ} {A : Fin N → Type*} [∀ j, Ring (A j)] [∀ j, StarRing (A j)]
    [∀ j, TopologicalSpace (A j)] (G : ∀ j, Subgroup (unitary (A j))) :
    Subgroup (unitary (∀ j, A j)) :=
  (Subgroup.pi Set.univ G).map (piUnitaryContinuousMulEquiv A).toMulEquiv.toMonoidHom

theorem piUnitarySubgroup_def {N : ℕ} {A : Fin N → Type*} [∀ j, Ring (A j)] [∀ j, StarRing (A j)]
    [∀ j, TopologicalSpace (A j)] (G : ∀ j, Subgroup (unitary (A j))) :
    piUnitarySubgroup G =
      (Subgroup.pi Set.univ G).map (piUnitaryContinuousMulEquiv A).toMulEquiv.toMonoidHom := (rfl)

@[simp]
theorem mem_piUnitarySubgroup_iff {N : ℕ} {A : Fin N → Type*} [∀ j, Ring (A j)]
    [∀ j, StarRing (A j)] [∀ j, TopologicalSpace (A j)] (G : ∀ j, Subgroup (unitary (A j)))
    (u : unitary (∀ j, A j)) :
    u ∈ piUnitarySubgroup G ↔ ∀ j, ((piUnitaryContinuousMulEquiv A).symm u j) ∈ G j := by
  rw [piUnitarySubgroup_def, Subgroup.mem_map]
  refine ⟨fun ⟨w, hw, h⟩ j ↦ h ▸ hw j (Set.mem_univ j), fun h ↦
    ⟨(piUnitaryContinuousMulEquiv A).symm u, fun j _ ↦ h j,
      (piUnitaryContinuousMulEquiv A).apply_symm_apply u⟩⟩

private lemma update_one_mem_unitary {N : ℕ} {A : Fin N → Type*} [∀ j, Ring (A j)]
    [∀ j, StarRing (A j)] (j : Fin N) {x : A j} (hx : x ∈ unitary (A j)) :
    Function.update (1 : ∀ k, A k) j x ∈ unitary (∀ k, A k) := by
  rw [Unitary.mem_iff] at hx ⊢
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩ <;> by_cases hk : k = j <;>
    [ (subst hk; simp [hx.1]); simp [hk]; (subst hk; simp [hx.2]); simp [hk] ]

private lemma neg_mem_unitary {A : Type*} [Ring A] [StarRing A] {u : A} (hu : u ∈ unitary A) :
    -u ∈ unitary A := by rw [Unitary.mem_iff] at hu ⊢; simp [hu.1, hu.2]

/-- A finite product `∀ j, A j` of real `$*$-algebras` is polarizable if and only if each
factor `A j` is polarizable. -/
theorem isPolarizable_pi_iff {N : ℕ} (A : Fin N → Type*) [∀ j, Ring (A j)]
    [∀ j, StarRing (A j)] [∀ j, Algebra ℝ (A j)] [∀ j, StarModule ℝ (A j)]
    [∀ j, TopologicalSpace (A j)] :
    (∀ j, IsPolarizable (A j)) ↔ IsPolarizable (∀ j, A j) := by
  constructor
  · intro hA
    have _ : ∀ j, CompactSpace (unitary (A j)) := fun j ↦ ((isPolarizable_def (A j)).mp (hA j)).1
    have _ : CompactSpace (∀ j, unitary (A j)) := Pi.compactSpace
    rw [isPolarizable_def]; refine ⟨(piUnitaryContinuousMulEquiv A).toHomeomorph.compactSpace, ?_⟩
    rw [generatesStarAlgebra_iff_span_eq_top]; refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [show x = ∑ j : Fin N, Pi.single j (x j) by ext k; simp [Finset.sum_apply]]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hxj : x j ∈ Submodule.span ℝ
        (Subtype.val '' ((⊤ : Subgroup (unitary (A j))) : Set (unitary (A j)))) :=
      (generatesStarAlgebra_iff_span_eq_top (⊤ : Subgroup (unitary (A j)))).mp
        ((isPolarizable_def (A j)).mp (hA j)).2 ▸ trivial
    have hL := Submodule.mem_map_of_mem hxj (f := LinearMap.single ℝ A j)
    rw [Submodule.map_span] at hL; refine Submodule.span_le.mpr ?_ hL
    rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
    let uP : unitary (∀ k, A k) := ⟨Function.update 1 j (u : A j), update_one_mem_unitary j u.2⟩
    let uM : unitary (∀ k, A k) :=
      ⟨Function.update 1 j (-(u : A j)), update_one_mem_unitary j (neg_mem_unitary u.2)⟩
    have heq : LinearMap.single ℝ A j (u : A j) = (2 : ℝ)⁻¹ • ((uP : ∀ k, A k) - uM) := by
      ext k; by_cases hk : k = j
      · subst hk; simp [uP, uM, ← two_smul ℝ (u : A k), smul_smul]
      · simp [LinearMap.single_apply, hk, uP, uM]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨uP, trivial, rfl⟩) (Submodule.subset_span ⟨uM, trivial, rfl⟩))
  · intro hprod j; rw [isPolarizable_def] at hprod ⊢; rcases hprod with ⟨hcomp, hgen⟩
    have _ : CompactSpace (unitary (∀ k, A k)) := hcomp
    have hsurj : Function.Surjective (fun u : unitary (∀ k, A k) ↦
        (piUnitaryContinuousMulEquiv A).symm u j) :=
      fun v ↦ ⟨piUnitaryContinuousMulEquiv A (Function.update 1 j v), by simp⟩
    refine ⟨?_, ?_⟩
    · rw [← isCompact_univ_iff, ← hsurj.range_eq, ← Set.image_univ]
      exact isCompact_univ.image
        ((continuous_apply j).comp (piUnitaryContinuousMulEquiv A).symm.continuous)
    · rw [generatesStarAlgebra_iff_span_eq_top] at hgen ⊢; refine eq_top_iff.mpr fun y _ ↦ ?_
      have hx : Pi.single j y ∈ Submodule.span ℝ (Subtype.val ''
          ((⊤ : Subgroup (unitary (∀ k, A k))) : Set (unitary (∀ k, A k)))) := by
        rw [hgen]; trivial
      have hL := Submodule.mem_map_of_mem hx (f := LinearMap.proj (R := ℝ) j)
      rw [Submodule.map_span] at hL
      rw [show y = LinearMap.proj (R := ℝ) j (Pi.single j y) by simp]
      refine Submodule.span_le.mpr ?_ hL; rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨(piUnitaryContinuousMulEquiv A).symm u j, trivial, rfl⟩

private lemma haarIntegral_pi_eval_dep {ι : Type*} {G : ι → Type*}
    [∀ j, Group (G j)] [∀ j, TopologicalSpace (G j)] [∀ j, IsTopologicalGroup (G j)]
    [∀ j, CompactSpace (G j)] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] (k : ι)
    {f : G k → V} (hf : Continuous f) :
    haarIntegral (∀ j, G j) (fun d ↦ f (d k)) = haarIntegral (G k) f := by
  have _ : CompactSpace (∀ j, G j) := Pi.compactSpace; classical
  let _ : MeasurableSpace (∀ j, G j) := borel _; have _ : BorelSpace (∀ j, G j) := ⟨rfl⟩
  let _ : MeasurableSpace (G k) := borel _; have _ : BorelSpace (G k) := ⟨rfl⟩
  have hmap_eq :
      (TauCeti.haarProb (∀ j, G j)).map (fun d : ∀ j, G j ↦ d k) = TauCeti.haarProb (G k) := by
    let μ' : Measure (G k) := (TauCeti.haarProb (∀ j, G j)).map (fun d : ∀ j, G j ↦ d k)
    have hinv : μ'.IsMulLeftInvariant := ⟨fun g ↦ by
      rw [Measure.map_map (continuous_const_mul g).measurable (continuous_apply k).measurable]
      have hcomp : (fun x : G k ↦ g * x) ∘ (fun d : ∀ j, G j ↦ d k) = (fun d : ∀ j, G j ↦ d k) ∘
          (fun d : ∀ j, G j ↦ Function.update (1 : ∀ j, G j) k g * d) := by ext d; simp
      rw [hcomp, ← Measure.map_map (continuous_apply k).measurable
          (continuous_const_mul (Function.update (1 : ∀ j, G j) k g)).measurable,
        MeasureTheory.map_mul_left_eq_self]⟩
    refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ' (TauCeti.haarProb (G k)) ?_
    rw [Measure.map_apply (continuous_apply k).measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ, measure_univ]
  symm; rw [eq_haarIntegral_iff (f := fun d : ∀ j, G j ↦ f (d k)) (hf.comp (continuous_apply k))]
  intro φ
  rw [haarIntegral_apply_dual hf φ, haarIntegral_real_eq, haarIntegral_real_eq, ← hmap_eq]
  have _ := IsModuleTopology.toContinuousAdd ℝ V
  exact integral_map (f := fun y : G k ↦ φ (f y)) (continuous_apply k).measurable.aemeasurable
    ((IsModuleTopology.continuous_of_linearMap φ).comp hf).aestronglyMeasurable

/-- Coordinate evaluation pushforward of `haarIntegral` on a product `ι → G` of a compact
group. -/
theorem haarIntegral_pi_eval {ι : Type*} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V]
    (k : ι) {f : G → V} (hf : Continuous f) :
    haarIntegral (ι → G) (fun d ↦ f (d k)) = haarIntegral G f :=
  haarIntegral_pi_eval_dep (G := fun _ ↦ G) k hf

/-- A finite product of polarizing subgroups `∏ j, G j` is polarizing in `∀ j, A j`. -/
theorem isPolarizing_pi {N : ℕ} {A : Fin N → Type*} [∀ j, Ring (A j)] [∀ j, StarRing (A j)]
    [∀ j, Algebra ℝ (A j)] [∀ j, StarModule ℝ (A j)] [∀ j, FiniteDimensional ℝ (A j)]
    [∀ j, TopologicalSpace (A j)] [∀ j, IsModuleTopology ℝ (A j)]
    (G : ∀ j, Subgroup (unitary (A j))) (hG : ∀ j, IsPolarizing (G j)) :
    IsPolarizing (piUnitarySubgroup G) := by
  have _ : ∀ j, IsTopologicalGroup (unitary (A j)) := fun j ↦ isTopologicalGroup_unitary (A j)
  have _ : ∀ j, T2Space (A j) := fun j ↦ t2Space_of_isModuleTopology (A j)
  have _ := isTopologicalGroup_unitary (∀ j, A j)
  have hcompG : ∀ j, CompactSpace (G j) := fun j ↦ ((isPolarizing_iff (G j)).mp (hG j)).1
  have hspanG : ∀ j, Submodule.span ℝ (Subtype.val '' (G j : Set (unitary (A j)))) = ⊤ :=
    fun j ↦ ((isPolarizing_iff (G j)).mp (hG j)).2.1
  have hintG : ∀ j, @haarIntegral (G j) _ _ inferInstance (hcompG j) (A j) _ _ _
      (fun u : G j ↦ (u.1 : A j)) = 0 := fun j ↦ ((isPolarizing_iff (G j)).mp (hG j)).2.2
  have hcontG : ∀ k : Fin N, Continuous (fun u : G k ↦ (u.1 : A k)) :=
    fun _ ↦ continuous_subtype_val.comp continuous_subtype_val
  let eK : (∀ j, G j) ≃ₜ* piUnitarySubgroup G :=
    { toFun := fun g ↦ ⟨piUnitaryContinuousMulEquiv A fun j ↦ (g j).1,
        (mem_piUnitarySubgroup_iff G _).mpr fun j ↦ (g j).2⟩
      invFun := fun u j ↦ ⟨(piUnitaryContinuousMulEquiv A).symm u.1 j,
        (mem_piUnitarySubgroup_iff G u.1).mp u.2 j⟩
      left_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
      right_inv := fun u ↦ Subtype.ext ((piUnitaryContinuousMulEquiv A).apply_symm_apply u.1)
      continuous_toFun := ((piUnitaryContinuousMulEquiv A).continuous.comp
        (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j))).subtype_mk _
      continuous_invFun := continuous_pi fun j ↦ ((continuous_apply j).comp
        ((piUnitaryContinuousMulEquiv A).symm.continuous.comp
          continuous_subtype_val)).subtype_mk _ }
  have _ : CompactSpace (∀ j, G j) := Pi.compactSpace
  have hcomp_pi : CompactSpace (piUnitarySubgroup G) := eK.toHomeomorph.compactSpace
  rw [isPolarizing_iff]; refine ⟨hcomp_pi, eq_top_iff.mpr fun x _ ↦ ?_, ?_⟩
  · rw [show x = ∑ j : Fin N, Pi.single j (x j) by ext k; simp [Finset.sum_apply]]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hxj : x j ∈ Submodule.span ℝ (Subtype.val '' (G j : Set (unitary (A j)))) := by
      rw [hspanG j]; trivial
    have hL := Submodule.mem_map_of_mem hxj (f := LinearMap.single ℝ A j)
    rw [Submodule.map_span] at hL; refine Submodule.span_le.mpr ?_ hL
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    let Φ : (∀ k, G k) → (∀ k, A k) :=
      fun h ↦ Function.update (fun k ↦ ((h k).1 : A k)) j (u : A j)
    have hΦ_cont : Continuous Φ := continuous_pi fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Φ] using continuous_const
      · simp only [Φ, Function.update_of_ne hk]; exact (hcontG k).comp (continuous_apply k)
    have hΦ_range : Set.range Φ ⊆
        Subtype.val '' (piUnitarySubgroup G : Set (unitary (∀ k, A k))) := by
      rintro _ ⟨h, rfl⟩
      let g := piUnitaryContinuousMulEquiv A (Function.update (fun k ↦ (h k).1) j u)
      refine ⟨g, (mem_piUnitarySubgroup_iff G g).mpr fun k ↦ ?_, ?_⟩
      · by_cases hk : k = j <;> [ (subst hk; simpa [g] using hu); simp [g, hk, (h k).2] ]
      · ext k; by_cases hk : k = j <;> [ (subst hk; simp [g, Φ]); simp [g, Φ, hk] ]
    have heq : haarIntegral (∀ k, G k) Φ = LinearMap.single ℝ A j (u : A j) := by
      ext k
      have hproj := map_haarIntegral (LinearMap.proj k : (∀ m, A m) →ₗ[ℝ] A k) hΦ_cont
      simp only [LinearMap.proj_apply] at hproj; rw [hproj]
      by_cases hk : k = j
      · subst hk
        rw [show (fun h : ∀ m, G m ↦ Φ h k) = fun _ ↦ (u : A k) by ext h; simp [Φ],
          haarIntegral_const]; simp
      · have heval : (fun h : ∀ m, G m ↦ Φ h k) = fun h : ∀ m, G m ↦ ((h k).1 : A k) := by
          ext h; simp [Φ, hk]
        rw [heval, haarIntegral_pi_eval_dep (G := fun m ↦ G m) (V := A k) k (hcontG k),
          hintG k]; simp [hk]
    rw [← heq]; exact Submodule.span_mono hΦ_range (haarIntegral_mem_span hΦ_cont)
  · have hcont : Continuous (fun g : piUnitarySubgroup G ↦ (g.1 : ∀ j, A j)) :=
      continuous_subtype_val.comp continuous_subtype_val
    rw [← haarIntegral_continuousMulEquiv eK (fun g : piUnitarySubgroup G ↦ (g.1 : ∀ j, A j))]
    ext k
    have hproj := map_haarIntegral (LinearMap.proj k : (∀ j, A j) →ₗ[ℝ] A k)
      (show Continuous (fun d : ∀ j, G j ↦ ((eK d).1 : ∀ j, A j)) from hcont.comp eK.continuous)
    simp only [LinearMap.proj_apply] at hproj; rw [hproj, Pi.zero_apply]
    exact (haarIntegral_pi_eval_dep (G := fun m ↦ G m) (V := A k) k (hcontG k)).trans (hintG k)

end ProductPolarizability

/-! ### 3. Matrix polarizing groups (Proposition 2.6, `\ref{prop-polargroupsMnA}`) -/

section MatrixPolarizingGroups

/-- Scoped `IsModuleTopology ℝ (Matrix m n A)` instance inside `Papers.arxiv_2204_12014`. -/
scoped instance instIsModuleTopologyMatrix {m n A : Type*} [Finite m] [Finite n]
    [AddCommMonoid A] [Module ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] :
    IsModuleTopology ℝ (Matrix m n A) :=
  IsModuleTopology.iso { (Matrix.ofLinearEquiv ℝ : (m → n → A) ≃ₗ[ℝ] Matrix m n A) with
    continuous_toFun := continuous_id, continuous_invFun := continuous_id }

/-- The diagonal unitary subgroup `\Delta_G` of `unitary (Matrix (Fin n) (Fin n) A)` with
diagonal entries in `G`. -/
def diagUnitarySubgroup {A : Type*} [Ring A] [StarRing A] (G : Subgroup (unitary A)) (n : ℕ) :
    Subgroup (unitary (Matrix (Fin n) (Fin n) A)) where
  carrier := {u | ∃ d : Fin n → G, (u : Matrix (Fin n) (Fin n) A) =
    Matrix.diagonal fun i ↦ ((d i : unitary A) : A)}
  one_mem' := ⟨fun _ ↦ 1, by simp⟩
  mul_mem' := by
    rintro u v ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩; refine ⟨fun i ↦ d₁ i * d₂ i, ?_⟩
    rw [Submonoid.coe_mul, hd₁, hd₂, Matrix.diagonal_mul_diagonal]; rfl
  inv_mem' := by
    rintro u ⟨d, hd⟩; refine ⟨fun i ↦ (d i)⁻¹, ?_⟩
    rw [← Unitary.star_eq_inv, Unitary.coe_star, hd, star_matrix_eq_transpose_map]; ext i j
    by_cases hij : i = j
    · subst hij; simp [← Unitary.coe_star, Unitary.star_eq_inv]
    · simp [hij, Ne.symm hij]

theorem diagUnitarySubgroup_def {A : Type*} [Ring A] [StarRing A] (G : Subgroup (unitary A))
    (n : ℕ) :
    (diagUnitarySubgroup G n : Set (unitary (Matrix (Fin n) (Fin n) A))) =
      {u : unitary (Matrix (Fin n) (Fin n) A) | ∃ d : Fin n → G,
        (u : Matrix (Fin n) (Fin n) A) = Matrix.diagonal fun i ↦ ((d i : unitary A) : A)} := (rfl)

@[simp]
theorem mem_diagUnitarySubgroup_iff {A : Type*} [Ring A] [StarRing A] (G : Subgroup (unitary A))
    {n : ℕ} (u : unitary (Matrix (Fin n) (Fin n) A)) :
    u ∈ diagUnitarySubgroup G n ↔ ∃ d : Fin n → G,
      (u : Matrix (Fin n) (Fin n) A) = Matrix.diagonal fun i ↦ ((d i : unitary A) : A) := Iff.rfl

private lemma diagEntry_mem_unitary {A : Type*} [Ring A] [StarRing A] {G : Subgroup (unitary A)}
    {n : ℕ} {u : unitary (Matrix (Fin n) (Fin n) A)} (hu : u ∈ diagUnitarySubgroup G n)
    (i : Fin n) : (u : Matrix (Fin n) (Fin n) A) i i ∈ unitary A := by
  rcases hu with ⟨d, hd⟩; rw [hd, Matrix.diagonal_apply_eq]; exact (d i).1.2

private lemma diagEntry_mem_subgroup {A : Type*} [Ring A] [StarRing A] {G : Subgroup (unitary A)}
    {n : ℕ} {u : unitary (Matrix (Fin n) (Fin n) A)} (hu : u ∈ diagUnitarySubgroup G n)
    (i : Fin n) :
    (⟨(u : Matrix (Fin n) (Fin n) A) i i, diagEntry_mem_unitary hu i⟩ : unitary A) ∈ G := by
  have hu' := hu; rcases hu' with ⟨d, hd⟩
  have hsub : (⟨(u : Matrix (Fin n) (Fin n) A) i i, diagEntry_mem_unitary hu i⟩ : unitary A) =
      (d i : unitary A) :=
    Subtype.ext ((congrFun (congrFun hd i) i).trans (Matrix.diagonal_apply_eq _ _))
  rw [hsub]; exact (d i).2

/-- Canonical topological group isomorphism `(Fin n → G) ≃ₜ* diagUnitarySubgroup G n`. -/
def diagUnitarySubgroupContinuousMulEquiv {A : Type*} [Ring A] [StarRing A] [TopologicalSpace A]
    (G : Subgroup (unitary A)) (n : ℕ) :
    (Fin n → G) ≃ₜ* diagUnitarySubgroup G n where
  toFun d :=
    ⟨⟨Matrix.diagonal fun i ↦ ((d i : unitary A) : A), Unitary.mem_iff.mpr
      ⟨by ext i j; by_cases hij : i = j <;> simp [star_matrix_eq_transpose_map, hij,
          Matrix.one_apply],
       by ext i j; by_cases hij : i = j <;> simp [star_matrix_eq_transpose_map, hij,
          Matrix.one_apply]⟩⟩, ⟨d, rfl⟩⟩
  invFun u i := ⟨⟨(u.1 : Matrix (Fin n) (Fin n) A) i i, diagEntry_mem_unitary u.2 i⟩,
    diagEntry_mem_subgroup u.2 i⟩
  left_inv _ := by ext i; simp
  right_inv u := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    rcases u.2 with ⟨d, hd⟩; by_cases hij : i = j <;> simp [hd, hij]
  map_mul' _ _ := by
    apply Subtype.ext; apply Subtype.ext; ext i j; by_cases hij : i = j <;> simp [hij]
  continuous_toFun := by
    refine ((continuous_matrix fun i j ↦ ?_).subtype_mk _).subtype_mk _
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      exact continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply i))
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  continuous_invFun := continuous_pi fun i ↦ ((Continuous.matrix_elem
    (continuous_subtype_val.comp continuous_subtype_val) i i).subtype_mk _).subtype_mk _

/-- The permutation matrix `P_σ` with `(P_σ)_{i, j} = δ_{i, σ j}`. -/
def permMatrix (A : Type*) [Zero A] [One A] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦ if i = σ j then 1 else 0

@[simp]
theorem permMatrix_apply (A : Type*) [Zero A] [One A] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin n) : permMatrix A σ i j = if i = σ j then 1 else 0 := (rfl)

@[simp]
theorem permMatrix_one (A : Type*) [Zero A] [One A] (n : ℕ) :
    permMatrix A (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [permMatrix_apply, Matrix.one_apply, hij]

theorem permMatrix_mul (A : Type*) [NonAssocSemiring A] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMatrix A σ * permMatrix A τ = permMatrix A (σ * τ) := by
  ext i k; simp only [Matrix.mul_apply, permMatrix_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ k)]
  · by_cases h1 : i = σ (τ k) <;> simp [h1]
  · intro j _ hj; simp [hj]
  · simp

theorem star_permMatrix (A : Type*) [Ring A] [StarRing A] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    star (permMatrix A σ) = permMatrix A σ⁻¹ := by
  ext i j; simp only [star_matrix_eq_transpose_map, Matrix.transpose_apply, Matrix.map_apply,
    permMatrix_apply]
  by_cases h1 : j = σ i <;> by_cases h2 : i = σ⁻¹ j
  · simp only [eq_true h1, eq_true h2, ↓reduceIte, star_one]
  · exact absurd (by simp [h1] : i = σ⁻¹ j) h2
  · exact absurd (by simp [h2] : j = σ i) h1
  · simp only [eq_false h1, eq_false h2, ↓reduceIte, star_zero]

theorem permMatrix_mem_unitary (A : Type*) [Ring A] [StarRing A] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : permMatrix A σ ∈ unitary (Matrix (Fin n) (Fin n) A) := by
  rw [Unitary.mem_iff, star_permMatrix, permMatrix_mul, permMatrix_mul, inv_mul_cancel,
    mul_inv_cancel, permMatrix_one]; exact ⟨rfl, rfl⟩

/-- Group homomorphism `σ ↦ P_σ` from `Equiv.Perm (Fin n)` into
`unitary (Matrix (Fin n) (Fin n) A)`. -/
def permMatrixUnitaryHom (A : Type*) [Ring A] [StarRing A] (n : ℕ) :
    Equiv.Perm (Fin n) →* unitary (Matrix (Fin n) (Fin n) A) where
  toFun σ := ⟨permMatrix A σ, permMatrix_mem_unitary A σ⟩
  map_one' := Subtype.ext (permMatrix_one A n)
  map_mul' σ τ := Subtype.ext (permMatrix_mul A σ τ).symm

@[simp]
theorem coe_permMatrixUnitaryHom_apply (A : Type*) [Ring A] [StarRing A] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ((permMatrixUnitaryHom A n σ : unitary (Matrix (Fin n) (Fin n) A)) :
      Matrix (Fin n) (Fin n) A) = permMatrix A σ := (rfl)

/-- Subgroup of permutation matrices associated with `H ≤ Equiv.Perm (Fin n)`. -/
def permMatrixSubgroup (A : Type*) [Ring A] [StarRing A] {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) : Subgroup (unitary (Matrix (Fin n) (Fin n) A)) :=
  H.map (permMatrixUnitaryHom A n)

theorem permMatrixSubgroup_def (A : Type*) [Ring A] [StarRing A] {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) :
    permMatrixSubgroup A H = H.map (permMatrixUnitaryHom A n) := (rfl)

@[simp]
theorem mem_permMatrixSubgroup_iff (A : Type*) [Ring A] [StarRing A] {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) (u : unitary (Matrix (Fin n) (Fin n) A)) :
    u ∈ permMatrixSubgroup A H ↔ ∃ σ ∈ H, (u : Matrix (Fin n) (Fin n) A) = permMatrix A σ := by
  rw [permMatrixSubgroup_def, Subgroup.mem_map]
  exact ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨σ, hσ, h ▸ rfl⟩, fun ⟨σ, hσ, h⟩ ↦ ⟨σ, hσ, Subtype.ext h.symm⟩⟩

private lemma finite_permMatrixSubgroup (A : Type*) [Ring A] [StarRing A] {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) : Finite (permMatrixSubgroup A H) :=
  Finite.of_surjective (fun σ : H ↦ (⟨permMatrixUnitaryHom A n σ.1,
    Subgroup.mem_map_of_mem _ σ.2⟩ : permMatrixSubgroup A H)) fun ⟨u, hu⟩ ↦ by
    rcases (mem_permMatrixSubgroup_iff A H u).mp hu with ⟨σ, hσ, huσ⟩
    exact ⟨⟨σ, hσ⟩, Subtype.ext (Subtype.ext huσ.symm)⟩

private lemma mul_permMatrix_apply {A : Type*} [NonAssocSemiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (M * permMatrix A σ) i j = M i (σ j) := by
  simp only [Matrix.mul_apply, permMatrix_apply]; rw [Finset.sum_eq_single (σ j)] <;> simp_all

private lemma permMatrix_mul_diagonal_apply {A : Type*} [NonAssocSemiring A] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (d : Fin n → A) (i j : Fin n) :
    (permMatrix A σ * Matrix.diagonal d) i j = if i = σ j then d j else 0 := by
  simp only [Matrix.mul_apply, permMatrix_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j] <;> simp_all

/-- **Equation `\ref{eq-semidirect}`**: conjugation of a diagonal matrix by a permutation matrix
permutes the diagonal entries. -/
theorem permMatrix_inv_mul_diagonal_mul_permMatrix (A : Type*) [Ring A] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (d : Fin n → A) :
    permMatrix A σ⁻¹ * Matrix.diagonal d * permMatrix A σ = Matrix.diagonal (d ∘ σ) := by
  ext i j; rw [mul_permMatrix_apply, permMatrix_mul_diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j <;> [ (subst hij; simp); simp [hij] ]

/-- The semidirect subgroup `\Delta_G H = \Delta_G \sqcup P_H` inside
`unitary (Matrix (Fin n) (Fin n) A)`. -/
def diagPermSubgroup {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (G : Subgroup (unitary A)) (H : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (unitary (Matrix (Fin n) (Fin n) A)) :=
  diagUnitarySubgroup G n ⊔ permMatrixSubgroup A H

theorem diagPermSubgroup_def {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (G : Subgroup (unitary A)) (H : Subgroup (Equiv.Perm (Fin n))) :
    diagPermSubgroup G H = diagUnitarySubgroup G n ⊔ permMatrixSubgroup A H := (rfl)

theorem diagUnitarySubgroup_le_diagPermSubgroup {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (G : Subgroup (unitary A)) (H : Subgroup (Equiv.Perm (Fin n))) :
    diagUnitarySubgroup G n ≤ diagPermSubgroup G H := le_sup_left

theorem permMatrixSubgroup_le_diagPermSubgroup {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (G : Subgroup (unitary A)) (H : Subgroup (Equiv.Perm (Fin n))) :
    permMatrixSubgroup A H ≤ diagPermSubgroup G H := le_sup_right

theorem conj_permMatrix_mem_diagUnitarySubgroup {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (G : Subgroup (unitary A)) (H : Subgroup (Equiv.Perm (Fin n)))
    {d p : unitary (Matrix (Fin n) (Fin n) A)} (hd : d ∈ diagUnitarySubgroup G n)
    (hp : p ∈ permMatrixSubgroup A H) :
    p * d * p⁻¹ ∈ diagUnitarySubgroup G n := by
  rcases hd with ⟨g, hg⟩; rcases (mem_permMatrixSubgroup_iff A H p).mp hp with ⟨σ, _, hpσ⟩
  refine ⟨fun i ↦ g (σ⁻¹ i), ?_⟩
  have hpinv : ((p⁻¹ : unitary (Matrix (Fin n) (Fin n) A)) : Matrix (Fin n) (Fin n) A) =
      permMatrix A σ⁻¹ := by rw [← Unitary.star_eq_inv, Unitary.coe_star, hpσ, star_permMatrix]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hpσ, hg, hpinv]
  simpa only [inv_inv, Function.comp_def] using
    permMatrix_inv_mul_diagonal_mul_permMatrix A σ⁻¹ (fun i ↦ ((g i : unitary A) : A))

theorem diagUnitarySubgroup_inf_permMatrixSubgroup_eq_bot {A : Type*} [Ring A] [StarRing A]
    {n : ℕ} (G : Subgroup (unitary A)) (H : Subgroup (Equiv.Perm (Fin n))) :
    diagUnitarySubgroup G n ⊓ permMatrixSubgroup A H = ⊥ := by
  rw [eq_bot_iff]; rintro u ⟨⟨d, hd⟩, hp⟩
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subtype.ext (Subsingleton.elim _ _)
  · rcases (mem_permMatrixSubgroup_iff A H u).mp hp with ⟨σ, _, hσ⟩
    refine Subtype.ext (by
      rw [hσ, show σ = 1 from Equiv.ext fun i ↦ by
        change σ i = i; by_contra hne
        have h1 : (u : Matrix (Fin n) (Fin n) A) (σ i) i = 1 := by simp [hσ]
        exact one_ne_zero (h1.symm.trans (by simp [hd, hne]))]
      simp)

theorem mem_diagPermSubgroup_iff {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (G : Subgroup (unitary A)) (H : Subgroup (Equiv.Perm (Fin n)))
    (u : unitary (Matrix (Fin n) (Fin n) A)) :
    u ∈ diagPermSubgroup G H ↔
      ∃ d ∈ diagUnitarySubgroup G n, ∃ p ∈ permMatrixSubgroup A H, u = d * p := by
  let S : Subgroup (unitary (Matrix (Fin n) (Fin n) A)) :=
    { carrier := {x | ∃ d ∈ diagUnitarySubgroup G n, ∃ p ∈ permMatrixSubgroup A H, x = d * p}
      one_mem' := ⟨1, (diagUnitarySubgroup G n).one_mem, 1, (permMatrixSubgroup A H).one_mem,
        (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨d₁, hd₁, p₁, hp₁, rfl⟩ ⟨d₂, hd₂, p₂, hp₂, rfl⟩
        exact ⟨d₁ * (p₁ * d₂ * p₁⁻¹), (diagUnitarySubgroup G n).mul_mem hd₁
          (conj_permMatrix_mem_diagUnitarySubgroup G H hd₂ hp₁), p₁ * p₂,
          (permMatrixSubgroup A H).mul_mem hp₁ hp₂, by group⟩
      inv_mem' := by
        rintro _ ⟨d, hd, p, hp, rfl⟩
        refine ⟨p⁻¹ * d⁻¹ * p, ?_, p⁻¹, (permMatrixSubgroup A H).inv_mem hp, by group⟩
        simpa using conj_permMatrix_mem_diagUnitarySubgroup G H
          ((diagUnitarySubgroup G n).inv_mem hd) ((permMatrixSubgroup A H).inv_mem hp) }
  have hle : diagPermSubgroup G H ≤ S := sup_le
    (fun d hd ↦ ⟨d, hd, 1, (permMatrixSubgroup A H).one_mem, (mul_one d).symm⟩)
    (fun p hp ↦ ⟨1, (diagUnitarySubgroup G n).one_mem, p, hp, (one_mul p).symm⟩)
  exact ⟨fun hu ↦ hle hu, fun ⟨d, hd, p, hp, h⟩ ↦ h ▸ (diagPermSubgroup G H).mul_mem
    (diagUnitarySubgroup_le_diagPermSubgroup G H hd)
    (permMatrixSubgroup_le_diagPermSubgroup G H hp)⟩

private def matrixSingleLM (A : Type*) [Ring A] [Algebra ℝ A] (n : ℕ) (i j : Fin n) :
    A →ₗ[ℝ] Matrix (Fin n) (Fin n) A where
  toFun := Matrix.single i j; map_add' := Matrix.single_add i j
  map_smul' r a := (Matrix.smul_single r i j a).symm

private lemma permMatrix_mul_single (A : Type*) [NonAssocSemiring A] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permMatrix A σ * Matrix.single j j (1 : A) = Matrix.single (σ j) j (1 : A) := by
  ext a b; simp only [Matrix.mul_apply, permMatrix_apply]; rw [Finset.sum_eq_single j]
  · by_cases hb : b = j
    · subst hb; by_cases ha : a = σ b <;> [ (subst ha; simp); simp [ha, Ne.symm ha] ]
    · simp [Ne.symm hb]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

private lemma haarIntegral_diagPermSubgroup_eq_zero {A : Type*} [Ring A] [StarRing A]
    [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    {n : ℕ} (G : Subgroup (unitary A)) (H : Subgroup (Equiv.Perm (Fin n)))
    [IsTopologicalGroup (unitary A)] [IsTopologicalGroup (unitary (Matrix (Fin n) (Fin n) A))]
    [CompactSpace G] (hint_G : haarIntegral G (fun g : G ↦ (g.1 : A)) = 0)
    [CompactSpace (diagPermSubgroup G H)] :
    haarIntegral (diagPermSubgroup G H)
      (fun k : diagPermSubgroup G H ↦ (k.1 : Matrix (Fin n) (Fin n) A)) = 0 := by
  have _ := t2Space_of_isModuleTopology A; let K := diagPermSubgroup G H
  let N' : Subgroup K := (diagUnitarySubgroup G n).subgroupOf K
  let P' : Subgroup K := (permMatrixSubgroup A H).subgroupOf K
  have hN'_normal : N'.Normal := ⟨by
    rintro ⟨d, _⟩ hd ⟨k, hkK⟩
    rcases (mem_diagPermSubgroup_iff G H k).mp hkK with ⟨d₀, hd₀, p₀, hp₀, rfl⟩
    have h2 := (diagUnitarySubgroup G n).mul_mem
      ((diagUnitarySubgroup G n).mul_mem hd₀ (conj_permMatrix_mem_diagUnitarySubgroup G H hd hp₀))
      ((diagUnitarySubgroup G n).inv_mem hd₀)
    have heq : (d₀ * p₀) * d * (d₀ * p₀)⁻¹ = d₀ * (p₀ * d * p₀⁻¹) * d₀⁻¹ := by group
    change (d₀ * p₀) * d * (d₀ * p₀)⁻¹ ∈ diagUnitarySubgroup G n; rwa [heq]⟩
  have hinf : N' ⊓ P' = ⊥ := eq_bot_iff.mpr fun ⟨u, _⟩ ⟨huN, huP⟩ ↦ Subtype.ext (by
    have hu : u ∈ diagUnitarySubgroup G n ⊓ permMatrixSubgroup A H := ⟨huN, huP⟩
    rwa [diagUnitarySubgroup_inf_permMatrixSubgroup_eq_bot] at hu)
  have hsup : N' ⊔ P' = ⊤ := eq_top_iff.mpr fun ⟨u, huK⟩ _ ↦ by
    rcases (mem_diagPermSubgroup_iff G H u).mp huK with ⟨d, hd, p, hp, rfl⟩
    exact (N' ⊔ P').mul_mem
      (Subgroup.mem_sup_left (show (⟨d, diagUnitarySubgroup_le_diagPermSubgroup G H hd⟩ : K)
        ∈ N' from hd))
      (Subgroup.mem_sup_right (show (⟨p, permMatrixSubgroup_le_diagPermSubgroup G H hp⟩ : K)
        ∈ P' from hp))
  let eN : (Fin n → G) ≃ₜ* N' := (diagUnitarySubgroupContinuousMulEquiv G n).trans
    { toFun := fun y ↦ ⟨⟨y.1, diagUnitarySubgroup_le_diagPermSubgroup G H y.2⟩, y.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have _ : CompactSpace (Fin n → G) := Pi.compactSpace
  have _ : CompactSpace N' := eN.toHomeomorph.compactSpace
  have _ : Finite (permMatrixSubgroup A H) := finite_permMatrixSubgroup A H
  have _ : Finite P' := Finite.of_injective
    (fun x : P' ↦ (⟨x.1.1, x.2⟩ : permMatrixSubgroup A H)) fun _ _ h ↦ Subtype.ext (Subtype.ext
      (congrArg (fun z : permMatrixSubgroup A H ↦ (z : unitary (Matrix (Fin n) (Fin n) A))) h))
  have _ : CompactSpace P' := Finite.compactSpace
  have _ := secondCountableTopology_of_isModuleTopology A
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) A) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → A))
  have _ : SecondCountableTopology (unitary (Matrix (Fin n) (Fin n) A)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology P' := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ : MeasurableSpace K := borel K; have _ : BorelSpace K := ⟨rfl⟩
  have hcont_K : Continuous (fun k : K ↦ (k.1 : Matrix (Fin n) (Fin n) A)) :=
    continuous_subtype_val.comp continuous_subtype_val
  symm; rw [eq_haarIntegral_iff hcont_K]; intro φ; rw [map_zero, haarIntegral_real_eq]; symm
  have hφ_cont : Continuous (fun k : K ↦ φ (k.1 : Matrix (Fin n) (Fin n) A)) :=
    (IsModuleTopology.continuous_of_linearMap φ).comp hcont_K
  rw [MeasureTheory.integral_haarProb_internalSemidirect N' P' hinf hsup
    (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  let ψ : Matrix (Fin n) (Fin n) A →ₗ[ℝ] ℝ := φ.comp (LinearMap.mulRight ℝ
    ((p.1.1 : unitary (Matrix (Fin n) (Fin n) A)) : Matrix (Fin n) (Fin n) A))
  have hsub_eq : (∫ d : N', φ (((d : K) * (p : K) : K).1 : Matrix (Fin n) (Fin n) A)
      ∂TauCeti.haarProb N') =
      haarIntegral N' (fun d : N' ↦ ψ (d.1.1.1 : Matrix (Fin n) (Fin n) A)) := by
    rw [haarIntegral_real_eq]; rfl
  rw [hsub_eq, ← haarIntegral_continuousMulEquiv eN
    (fun d : N' ↦ ψ (d.1.1.1 : Matrix (Fin n) (Fin n) A))]
  have hfun : (fun d : Fin n → G ↦ ψ (((eN d).1.1.1 : Matrix (Fin n) (Fin n) A))) =
      fun d : Fin n → G ↦ ∑ i : Fin n, ψ (matrixSingleLM A n i i ((d i).1 : A)) := by
    ext d; rw [← map_sum]; exact congrArg ψ
      (Matrix.sum_single_eq_diagonal fun i ↦ ((d i : unitary A) : A)).symm
  have hψs : ∀ i : Fin n, Continuous (fun g : G ↦ ψ (matrixSingleLM A n i i (g.1 : A))) :=
    fun i ↦ (IsModuleTopology.continuous_of_linearMap (ψ.comp (matrixSingleLM A n i i))).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hcont_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Continuous (fun d : Fin n → G ↦ ψ (matrixSingleLM A n i i ((d i).1 : A))) :=
    fun i _ ↦ (hψs i).comp (continuous_apply i)
  rw [hfun, haarIntegral_finset_sum _ _ hcont_i]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [haarIntegral_pi_eval i (hψs i)]
  change haarIntegral G (fun g : G ↦ (ψ.comp (matrixSingleLM A n i i)) (g.1 : A)) = 0
  rw [← map_haarIntegral (ψ.comp (matrixSingleLM A n i i))
    (show Continuous (fun g : G ↦ (g.1 : A)) from
      continuous_subtype_val.comp continuous_subtype_val), hint_G, map_zero]

/-- **Proposition 2.6 (`\ref{prop-polargroupsMnA}`)**: if `G ≤ unitary A` is polarizing in
`(A, *)` and `H ≤ Equiv.Perm (Fin n)` acts transitively on `Fin n`, then `diagPermSubgroup G H` is
a polarizing subgroup of `unitary (Matrix (Fin n) (Fin n) A)`. -/
theorem isPolarizing_diagPermSubgroup {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    {n : ℕ} (G : Subgroup (unitary A)) (H : Subgroup (Equiv.Perm (Fin n)))
    (hG : IsPolarizing G) [MulAction.IsPretransitive H (Fin n)] :
    IsPolarizing (diagPermSubgroup G H) := by
  have _ := t2Space_of_isModuleTopology A; have _ := isTopologicalGroup_unitary A
  have _ : ContinuousAdd (Matrix (Fin n) (Fin n) A) := IsModuleTopology.toContinuousAdd ℝ _
  have _ := isTopologicalGroup_unitary (Matrix (Fin n) (Fin n) A)
  rcases (isPolarizing_iff G).mp hG with ⟨hcompG, hspanG, hint_G⟩
  have _ : CompactSpace G := hcompG; have _ : CompactSpace (Fin n → G) := Pi.compactSpace
  have _ : CompactSpace (diagUnitarySubgroup G n) :=
    (diagUnitarySubgroupContinuousMulEquiv G n).toHomeomorph.compactSpace
  have _ : Finite (permMatrixSubgroup A H) := finite_permMatrixSubgroup A H
  have _ : CompactSpace (permMatrixSubgroup A H) := Finite.compactSpace
  let K := diagPermSubgroup G H
  have hcomp_K : CompactSpace K := by
    have heq : (K : Set (unitary (Matrix (Fin n) (Fin n) A))) =
        Set.range (fun p : diagUnitarySubgroup G n × permMatrixSubgroup A H ↦
          (p.1 : unitary (Matrix (Fin n) (Fin n) A)) * p.2) := by
      ext u; simp only [K, SetLike.mem_coe, mem_diagPermSubgroup_iff, Set.mem_range, Prod.exists]
      exact ⟨fun ⟨d, hd, p, hp, h⟩ ↦ ⟨⟨d, hd⟩, ⟨p, hp⟩, h.symm⟩,
        fun ⟨⟨d, hd⟩, ⟨p, hp⟩, h⟩ ↦ ⟨d, hd, p, hp, h.symm⟩⟩
    exact isCompact_iff_compactSpace.mp (heq ▸ isCompact_range
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)))
  have hsub_adj : Subtype.val '' (K : Set (unitary (Matrix (Fin n) (Fin n) A))) ⊆
      ((Algebra.adjoin ℝ
        (Subtype.val '' (K : Set (unitary (Matrix (Fin n) (Fin n) A))))).toSubmodule :
        Set (Matrix (Fin n) (Fin n) A)) := Algebra.subset_adjoin
  have hcontG : Continuous (fun g : G ↦ (g.1 : A)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hsingle_diag : ∀ j : Fin n, Matrix.single j j (1 : A) ∈
      Algebra.adjoin ℝ (Subtype.val '' (K : Set (unitary (Matrix (Fin n) (Fin n) A)))) := by
    intro j
    let Dj : G → Matrix (Fin n) (Fin n) A :=
      fun g ↦ Matrix.diagonal (Function.update (fun _ ↦ (g.1 : A)) j 1)
    have hDj_cont : Continuous Dj := continuous_matrix fun r s ↦ by
      by_cases hrs : r = s
      · subst hrs; by_cases hrj : r = j
        · subst hrj; simpa [Dj] using continuous_const
        · simpa [Dj, hrj] using hcontG
      · simpa [Dj, hrs] using continuous_const
    have hDj_range : Set.range Dj ⊆
        Subtype.val '' (K : Set (unitary (Matrix (Fin n) (Fin n) A))) := by
      rintro _ ⟨g, rfl⟩
      let u := diagUnitarySubgroupContinuousMulEquiv G n (Function.update (fun _ ↦ g) j 1)
      refine ⟨u.1, diagUnitarySubgroup_le_diagPermSubgroup G H u.2, ?_⟩
      ext r s; by_cases hrs : r = s
      · subst hrs; by_cases hrj : r = j <;>
          simp [u, diagUnitarySubgroupContinuousMulEquiv, Dj, hrj]
      · simp [u, diagUnitarySubgroupContinuousMulEquiv, Dj, hrs]
    have hint_Dj : haarIntegral G Dj = Matrix.single j j (1 : A) := by
      have hdecomp : Dj = fun g : G ↦ Matrix.single j j (1 : A) +
          ∑ k ∈ Finset.univ.erase j, Matrix.single k k (g.1 : A) := by
        funext g; dsimp [Dj]
        rw [← Matrix.sum_single_eq_diagonal, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          Function.update_self]
        exact congrArg (Matrix.single j j 1 + ·)
          (Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk])
      have hcont_k : ∀ k ∈ Finset.univ.erase j,
          Continuous (fun g : G ↦ Matrix.single k k (g.1 : A)) := fun k _ ↦
        (IsModuleTopology.continuous_of_linearMap (matrixSingleLM A n k k)).comp hcontG
      rw [hdecomp, haarIntegral_add continuous_const (continuous_finsetSum _ hcont_k),
        haarIntegral_const, haarIntegral_finset_sum _ _ hcont_k, Finset.sum_eq_zero fun k _ ↦ by
          change haarIntegral G (fun g : G ↦ matrixSingleLM A n k k (g.1 : A)) = 0
          rw [← map_haarIntegral (matrixSingleLM A n k k) hcontG, hint_G, map_zero], add_zero]
    rw [← hint_Dj]; exact Submodule.span_le.mpr hsub_adj
      (Submodule.span_mono hDj_range (haarIntegral_mem_span hDj_cont))
  have hsingle_all : ∀ i j : Fin n, Matrix.single i j (1 : A) ∈
      Algebra.adjoin ℝ (Subtype.val '' (K : Set (unitary (Matrix (Fin n) (Fin n) A)))) := by
    intro i j; obtain ⟨⟨σ, hσ⟩, hσij⟩ := MulAction.exists_smul_eq (↥H) j i
    have hP : permMatrix A σ ∈
        Algebra.adjoin ℝ (Subtype.val '' (K : Set (unitary (Matrix (Fin n) (Fin n) A)))) :=
      Algebra.subset_adjoin ⟨permMatrixUnitaryHom A n σ,
        permMatrixSubgroup_le_diagPermSubgroup G H (Subgroup.mem_map_of_mem _ hσ), rfl⟩
    have hmul := Subalgebra.mul_mem _ hP (hsingle_diag j)
    rwa [permMatrix_mul_single, show σ j = i from hσij] at hmul
  have hscalar_diag : ∀ α : A, α • (1 : Matrix (Fin n) (Fin n) A) ∈
      Algebra.adjoin ℝ (Subtype.val '' (K : Set (unitary (Matrix (Fin n) (Fin n) A)))) := by
    intro α
    let smulOne : A →ₗ[ℝ] Matrix (Fin n) (Fin n) A :=
      { toFun := fun a ↦ a • (1 : Matrix (Fin n) (Fin n) A)
        map_add' := fun a₁ a₂ ↦ add_smul a₁ a₂ 1, map_smul' := fun r a ↦ smul_assoc r a 1 }
    have hα : α ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))) := hspanG ▸ trivial
    have hmap := Submodule.mem_map_of_mem hα (f := smulOne)
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr hsub_adj (Submodule.span_le.mpr ?_ hmap)
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    let u := diagUnitarySubgroupContinuousMulEquiv G n (fun _ ↦ ⟨g, hg⟩)
    refine Submodule.subset_span ⟨u.1, diagUnitarySubgroup_le_diagPermSubgroup G H u.2, ?_⟩
    ext r s; by_cases hrs : r = s <;>
      [ (subst hrs; simp [smulOne, u, diagUnitarySubgroupContinuousMulEquiv]);
        simp [smulOne, u, diagUnitarySubgroupContinuousMulEquiv, hrs] ]
  rw [isPolarizing_iff]
  refine ⟨hcomp_K, (generatesStarAlgebra_iff_span_eq_top K).mp
    ((generatesStarAlgebra_iff_adjoin_eq_top K).mpr (eq_top_iff.mpr fun M _ ↦ ?_)),
    haarIntegral_diagPermSubgroup_eq_zero G H hint_G⟩
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦ ?_
  rw [show Matrix.single i j (M i j) =
      (M i j • (1 : Matrix (Fin n) (Fin n) A)) * Matrix.single i j (1 : A) by
    rw [smul_mul_assoc, one_mul, Matrix.smul_single, smul_eq_mul, mul_one]]
  exact Subalgebra.mul_mem _ (hscalar_diag (M i j)) (hsingle_all i j)

end MatrixPolarizingGroups

end Papers.arxiv_2204_12014
