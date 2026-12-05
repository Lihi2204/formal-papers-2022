module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurens T. Ligthart, David Gross, "The
   inflation hierarchy and the polarization hierarchy are complete for the quantum bilocal
   scenario", arXiv:2212.11299 (v2), https://arxiv.org/abs/2212.11299, DOI:
   https://doi.org/10.1063/5.0143792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2212_11299.EntanglementSwapping
public import Papers.arxiv_2212_11299.ModelEquivalences
public import Papers.arxiv_2212_11299.TsirelsonFinite

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

/-!
# Finite-Dimensional Bilocal Equivalences (Corollary 9 and GNS Weakening Remark)

This module completes the finite-dimensional equivalence theorem (Corollary 9 / `cor:finite`) of
`arXiv:2212.11299v2` across all 11 finite-dimensional and local-Alice/Charlie finite-dimensional
bilocal correlation models, formalizes the finite-dimensional GNS weakening remark
(`bilocal_arxiv_v2` Sec. III.E), and instantiates Corollary 9 on the two-qubit
entanglement-swapping correlation `twoQubitSwappingDist` under standard Lean axioms.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. III.D–E (lines 548–568, 840–881):
  - Full 11-predicate Corollary 9 equivalence (`cor:finite`): `corollary_9_tfae` and pairwise
    `iff` characterizations across `IsFiniteDimBilocal*Correlation` (`Tensor`, `Commuting`,
    `CommutingNorm`, `Reduced`, `Mixed`, `RenouXu`) and `HasFiniteDimACBilocal*` (`Tensor`,
    `Commuting`, `Reduced`, `Mixed`, `RenouXu`).
  - Finite-dimensional GNS weakening remark (lines 879–880):
    `finiteDimensional_left_right_of_hilbertTensor`,
    `finiteDimensional_gns_left_right_of_hilbertTensor`,
    `finiteDimensional_gns_left_right_of_finiteDimensional_gnsAC`,
    `finiteDimBilocalMixed_of_reduced_of_finiteDimensional_hilbertTensor_gns`,
    `finiteDimBilocalMixed_of_reduced_of_finiteDimensional_gnsAC`,
    `finiteDimBilocalMixed_of_commuting_of_finiteDimensional_gnsAC`, and full 11-model theorems.
  - Two-qubit entanglement-swapping instantiation:
    `isFiniteDimBilocalCommutingCorrelation_twoQubitSwappingDist`,
    `isFiniteDimBilocalCommutingNormCorrelation_twoQubitSwappingDist`,
    `isFiniteDimBilocalReducedCorrelation_twoQubitSwappingDist`,
    `isFiniteDimBilocalMixedCorrelation_twoQubitSwappingDist`,
    `isFiniteDimBilocalRenouXuCorrelation_twoQubitSwappingDist`, and
    `hasFiniteDimACBilocalReduced_twoQubitSwappingDist`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set Filter WeakDual TopologicalSpace CStarAlgebra InnerProductSpace
open scoped ComplexOrder ENNReal InnerProductSpace

/-! ### 1. Finite-Dimensional Subalgebra, POVM Pushforward, and Realization Helpers -/

section Helpers

private lemma finiteDimensional_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : FiniteDimensional ℂ (E →L[ℂ] E) :=
  LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := E))

private lemma finiteDimensional_starSubalgebra {D : Type*} [CStarAlgebra D]
    [FiniteDimensional ℂ D] (S : StarSubalgebra ℂ D) : FiniteDimensional ℂ S :=
  FiniteDimensional.of_injective S.toSubalgebra.toSubmodule.subtype Subtype.val_injective

private lemma povmCStarSubalgebra_le {D ι κ : Type*} [CStarAlgebra D] {S : StarSubalgebra ℂ D}
    (hS : IsClosed (S : Set D)) {E : ι → κ → D} (hE : ∀ i k, E i k ∈ S) :
    povmCStarSubalgebra E ≤ S := by
  rw [povmCStarSubalgebra_def]
  refine StarSubalgebra.topologicalClosure_minimal ?_ hS
  rw [StarAlgebra.adjoin_le_iff]
  rintro _ ⟨i, k, rfl⟩
  exact hE i k

private lemma povmCStarSubalgebra_map_finiteDimensional {D₁ D₂ ι κ : Type*} [CStarAlgebra D₁]
    [CStarAlgebra D₂] (φ : D₁ →⋆ₐ[ℂ] D₂) (E : ι → κ → D₁)
    (hfd : FiniteDimensional ℂ (povmCStarSubalgebra E)) :
    FiniteDimensional ℂ (povmCStarSubalgebra (fun i k ↦ φ (E i k))) := by
  let S₁ := povmCStarSubalgebra E
  let S₂ := S₁.map φ
  have hS₂_fd : FiniteDimensional ℂ S₂.toSubalgebra.toSubmodule :=
    FiniteDimensional.of_surjective
      ((φ.toAlgHom.toLinearMap.comp S₁.toSubalgebra.toSubmodule.subtype).codRestrict
        S₂.toSubalgebra.toSubmodule fun x ↦ ⟨x.1, x.2, rfl⟩)
      (by rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have hS₂_closed : IsClosed (S₂ : Set D₂) :=
    Submodule.isClosed_of_finiteDimensional S₂.toSubalgebra.toSubmodule
  have hle : povmCStarSubalgebra (fun i k ↦ φ (E i k)) ≤ S₂ :=
    povmCStarSubalgebra_le hS₂_closed fun i k ↦ ⟨E i k, mem_povmCStarSubalgebra E i k, rfl⟩
  have _ : FiniteDimensional ℂ S₂ := hS₂_fd
  exact FiniteDimensional.of_injective (StarSubalgebra.inclusion hle).toAlgHom.toLinearMap
    (StarSubalgebra.inclusion_injective hle)

private lemma commute_povmCStarSubalgebra_right {D ι κ : Type*} [CStarAlgebra D]
    {E : ι → κ → D} {Q : D} (hQ : IsSelfAdjoint Q) (hcomm : ∀ i k, Commute (E i k) Q) :
    ∀ u ∈ povmCStarSubalgebra E, Commute u Q := by
  have hle : StarAlgebra.adjoin ℂ {w : D | ∃ i k, w = E i k} ≤
      StarSubalgebra.centralizer ℂ ({Q} : Set D) := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨i, k, rfl⟩ w (hw | hw)
    · rw [Set.mem_singleton_iff.mp hw]; exact (hcomm i k).symm.eq
    · rw [← star_star w, Set.mem_singleton_iff.mp hw, hQ.star_eq]; exact (hcomm i k).symm.eq
  intro u hu
  rw [povmCStarSubalgebra_def] at hu
  exact (StarSubalgebra.topologicalClosure_minimal hle (Set.isClosed_centralizer _) hu Q
    (Or.inl rfl)).symm

private lemma commute_povmCStarSubalgebra_of_gens {D ι₁ κ₁ ι₂ κ₂ : Type*} [CStarAlgebra D]
    {E₁ : ι₁ → κ₁ → D} {E₂ : ι₂ → κ₂ → D}
    (hE₁_sa : ∀ i k, IsSelfAdjoint (E₁ i k))
    (hcomm : ∀ i₁ k₁ i₂ k₂, Commute (E₁ i₁ k₁) (E₂ i₂ k₂)) :
    ∀ u ∈ povmCStarSubalgebra E₁, ∀ v ∈ povmCStarSubalgebra E₂, Commute u v := by
  have h1 (i₁ : ι₁) (k₁ : κ₁) : ∀ v ∈ povmCStarSubalgebra E₂, Commute (E₁ i₁ k₁) v :=
    fun v hv ↦ (commute_povmCStarSubalgebra_right (hE₁_sa i₁ k₁)
      (fun i₂ k₂ ↦ (hcomm i₁ k₁ i₂ k₂).symm) v hv).symm
  intro u hu v hv
  have hle : StarAlgebra.adjoin ℂ {w : D | ∃ i k, w = E₁ i k} ≤
      StarSubalgebra.centralizer ℂ ({v} : Set D) := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨i₁, k₁, rfl⟩ w (hw | hw)
    · rw [Set.mem_singleton_iff.mp hw]; exact (h1 i₁ k₁ v hv).symm.eq
    · rw [← star_star w, Set.mem_singleton_iff.mp hw]
      exact (h1 i₁ k₁ (star v) (star_mem hv)).symm.eq
  rw [povmCStarSubalgebra_def] at hu
  exact (StarSubalgebra.topologicalClosure_minimal hle (Set.isClosed_centralizer _) hu v
    (Or.inl rfl)).symm

private lemma isPOVM_mapL_one_right {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {α : Type*} [Fintype α] {E : α → H₁ →L[ℂ] H₁} (hE : IsPOVM E) :
    IsPOVM (fun a ↦ HilbertTensor.mapL (E a) (1 : H₂ →L[ℂ] H₂)) := by
  have h := hE.map_starAlgHom (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)
  simpa only [HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def] using h

private lemma isPOVM_mapL_one_left {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {α : Type*} [Fintype α] {E : α → H₂ →L[ℂ] H₂} (hE : IsPOVM E) :
    IsPOVM (fun a ↦ HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) (E a)) := by
  have h := hE.map_starAlgHom (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)
  simpa only [HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def] using h

private lemma threePartyTensorOp_left {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] (a : H_A →L[ℂ] H_A) :
    threePartyTensorOp a (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
      (1 : H_C →L[ℂ] H_C) = HilbertTensor.mapL (HilbertTensor.mapL a 1) 1 := by
  rw [← HilbertTensor.mapL_one_one (𝕜 := ℂ) (E := H_BA) (F := H_BC), threePartyTensorOp_mapL,
    HilbertTensor.mapL_one_one]

private lemma threePartyTensorOp_right {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] (c : H_C →L[ℂ] H_C) :
    threePartyTensorOp (1 : H_A →L[ℂ] H_A)
      (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) c =
      HilbertTensor.mapL 1 (HilbertTensor.mapL 1 c) := by
  rw [← HilbertTensor.mapL_one_one (𝕜 := ℂ) (E := H_BA) (F := H_BC), threePartyTensorOp_mapL,
    HilbertTensor.mapL_one_one]

private lemma threePartyTensorOp_factor {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (a : H_A →L[ℂ] H_A) (b : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
    (c : H_C →L[ℂ] H_C) :
    threePartyTensorOp a 1 1 * threePartyTensorOp 1 b 1 * threePartyTensorOp 1 1 c =
      threePartyTensorOp a b c := by
  rw [← threePartyTensorOp_mul, ← threePartyTensorOp_mul, mul_one, mul_one, one_mul, mul_one,
    one_mul, one_mul]

private lemma commute_threePartyTensorOp_left_mid {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (a : H_A →L[ℂ] H_A) (b : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) :
    Commute
      (threePartyTensorOp a (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
        (1 : H_C →L[ℂ] H_C))
      (threePartyTensorOp (1 : H_A →L[ℂ] H_A) b (1 : H_C →L[ℂ] H_C)) := by
  rw [Commute, SemiconjBy, ← threePartyTensorOp_mul, ← threePartyTensorOp_mul,
    mul_one, one_mul, one_mul, mul_one, one_mul]

private lemma commute_threePartyTensorOp_mid_right {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (b : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) (c : H_C →L[ℂ] H_C) :
    Commute (threePartyTensorOp (1 : H_A →L[ℂ] H_A) b (1 : H_C →L[ℂ] H_C))
      (threePartyTensorOp (1 : H_A →L[ℂ] H_A)
        (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) c) := by
  rw [Commute, SemiconjBy, ← threePartyTensorOp_mul, ← threePartyTensorOp_mul,
    one_mul, mul_one, one_mul, one_mul, mul_one]

private lemma commute_threePartyTensorOp_left_right {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (a : H_A →L[ℂ] H_A) (c : H_C →L[ℂ] H_C) :
    Commute
      (threePartyTensorOp a (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
        (1 : H_C →L[ℂ] H_C))
      (threePartyTensorOp (1 : H_A →L[ℂ] H_A)
        (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) c) := by
  rw [Commute, SemiconjBy, ← threePartyTensorOp_mul, ← threePartyTensorOp_mul,
    mul_one, one_mul, one_mul, one_mul, mul_one]

private lemma isPOVM_threePartyTensorOp_mid {H_A H_BA H_BC H_C B : Type*} [Fintype B]
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {E : B → HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC} (hE : IsPOVM E) :
    IsPOVM (fun b ↦ threePartyTensorOp (1 : H_A →L[ℂ] H_A) (E b) (1 : H_C →L[ℂ] H_C)) := by
  refine (isPOVM_iff _).mpr ⟨fun b ↦
    threePartyTensorOp_nonneg zero_le_one (hE.nonneg b) zero_le_one, ?_⟩
  have hlin : ∀ s : Finset B, ∑ b ∈ s, threePartyTensorOp (1 : H_A →L[ℂ] H_A) (E b)
      (1 : H_C →L[ℂ] H_C) = threePartyTensorOp 1 (∑ b ∈ s, E b) 1 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      ext v; simp [threePartyTensorOp_def, HilbertTensor.mapL_zero_left,
        HilbertTensor.mapL_zero_right]
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, ih, Finset.sum_insert hb]
      ext v; simp [threePartyTensorOp_def, HilbertTensor.mapL_add_left,
        HilbertTensor.mapL_add_right]
  rw [hlin Finset.univ, hE.sum_eq_one, threePartyTensorOp_one]

private lemma povmCStarSubalgebra_le_includeLeft {H₁ H₂ X A : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (EA : X → A → HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (hEA : ∀ x a, ∃ a₀ : H₁ →L[ℂ] H₁, EA x a = HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ a₀) :
    povmCStarSubalgebra EA ≤
      (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂).range.topologicalClosure := by
  refine povmCStarSubalgebra_le (StarSubalgebra.isClosed_topologicalClosure _) fun x a ↦ ?_
  obtain ⟨a₀, ha₀⟩ := hEA x a
  exact StarSubalgebra.le_topologicalClosure _ ⟨a₀, ha₀.symm⟩

private lemma povmCStarSubalgebra_le_includeRight {H₁ H₂ Z C : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (EC : Z → C → HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (hEC : ∀ z c, ∃ c₀ : H₂ →L[ℂ] H₂, EC z c = HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c₀) :
    povmCStarSubalgebra EC ≤
      (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂).range.topologicalClosure := by
  refine povmCStarSubalgebra_le (StarSubalgebra.isClosed_topologicalClosure _) fun z c ↦ ?_
  obtain ⟨c₀, hc₀⟩ := hEC z c
  exact StarSubalgebra.le_topologicalClosure _ ⟨c₀, hc₀.symm⟩

private lemma tensor_densityState_factorizes {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {σ₁ : H₁ →L[ℂ] H₁} {σ₂ : H₂ →L[ℂ] H₂} (hσ₁ : IsDensityOperator σ₁)
    (hσ₂ : IsDensityOperator σ₂)
    (S₁ S₂ : StarSubalgebra ℂ (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂))
    (hS₁ : S₁ ≤ (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂).range.topologicalClosure)
    (hS₂ : S₂ ≤ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂).range.topologicalClosure)
    {u v : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂} (hu : u ∈ S₁) (hv : v ∈ S₂) :
    densityState (HilbertTensor.mapL σ₁ σ₂) (isDensityOperator_mapL hσ₁ hσ₂) (u * v) =
      densityState (HilbertTensor.mapL σ₁ σ₂) (isDensityOperator_mapL hσ₁ hσ₂) u *
        densityState (HilbertTensor.mapL σ₁ σ₂) (isDensityOperator_mapL hσ₁ hσ₂) v := by
  let ρ := densityState (HilbertTensor.mapL σ₁ σ₂) (isDensityOperator_mapL hσ₁ hσ₂)
  have hρ_cont : Continuous ρ := (WeakDual.toStrongDual ρ).continuous
  have hbase (a : H₁ →L[ℂ] H₁) (c : H₂ →L[ℂ] H₂) :
      ρ (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ a *
          HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) =
        ρ (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ a) *
          ρ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) := by
    have hL : HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ a = HilbertTensor.mapL a 1 := by
      simp [HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]
    have hR : HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c = HilbertTensor.mapL 1 c := by
      simp [HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]
    rw [hL, hR, ← HilbertTensor.mapL_mul, mul_one, one_mul]
    simp only [ρ, densityState_apply, operatorTrace_mapL_mul_mapL hσ₁ hσ₂, mul_one,
      hσ₁.operatorTrace_eq_one, hσ₂.operatorTrace_eq_one, one_mul]
  have hstep1 (c : H₂ →L[ℂ] H₂) :
      ρ (u * HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) =
        ρ u * ρ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) := by
    have hcl : IsClosed {w | ρ (w * HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) =
        ρ w * ρ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c)} :=
      isClosed_eq (hρ_cont.comp (continuous_id.mul continuous_const))
        (hρ_cont.mul continuous_const)
    have hsub : ((HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂).range : Set _) ⊆
        {w | ρ (w * HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c) =
          ρ w * ρ (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ c)} := by
      rintro _ ⟨a, rfl⟩; exact hbase a c
    exact closure_minimal hsub hcl (hS₁ hu)
  have hcl2 : IsClosed {w | ρ (u * w) = ρ u * ρ w} :=
    isClosed_eq (hρ_cont.comp (continuous_const.mul continuous_id)) (continuous_const.mul hρ_cont)
  have hsub2 : ((HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂).range : Set _) ⊆
      {w | ρ (u * w) = ρ u * ρ w} := by
    rintro _ ⟨c, rfl⟩; exact hstep1 c
  exact closure_minimal hsub2 hcl2 (hS₂ hv)

private lemma commute_incL_spatialVNAlgTensor {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {calA calBA : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)} (calBC : StarSubalgebra ℂ (H₂ →L[ℂ] H₂))
    (hABA : ∀ a ∈ calA, ∀ bA ∈ calBA, Commute a bA)
    {a : H₁ →L[ℂ] H₁} (ha : a ∈ calA)
    {b : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hb : b ∈ spatialVNAlgTensor calBA calBC) :
    Commute (HilbertTensor.mapL a 1) b := by
  have hmem : HilbertTensor.mapL a (1 : H₂ →L[ℂ] H₂) ∈
      (spatialVNAlgTensor calBA calBC).commutant := by
    rw [spatialVNAlgTensor_def, VonNeumannAlgebra.mem_commutant_tensor_iff_factors]
    refine ⟨fun bA hbA ↦ ?_, fun bC _ ↦ by
      simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, mul_one, one_mul]⟩
    have ha_comm : a ∈ (VonNeumannAlgebra.adjoin (calBA : Set _)).commutant := by
      rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
        Set.union_eq_left.mpr (StarMemClass.star_coe_eq _).subset, Set.mem_centralizer_iff]
      exact fun bA' hbA' ↦ (hABA a ha bA' hbA').symm.eq
    have hac := VonNeumannAlgebra.mem_commutant_iff.mp ha_comm bA hbA
    simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, hac.symm, mul_one]
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hmem b hb).symm

private lemma commute_spatialVNAlgTensor_incR {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (calBA : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) {calBC calC : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (hBCC : ∀ bC ∈ calBC, ∀ c ∈ calC, Commute bC c)
    {b : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hb : b ∈ spatialVNAlgTensor calBA calBC) {c : H₂ →L[ℂ] H₂} (hc : c ∈ calC) :
    Commute b (HilbertTensor.mapL 1 c) := by
  have hmem : HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) c ∈
      (spatialVNAlgTensor calBA calBC).commutant := by
    rw [spatialVNAlgTensor_def, VonNeumannAlgebra.mem_commutant_tensor_iff_factors]
    refine ⟨fun bA _ ↦ by
      simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, mul_one, one_mul], fun bC hbC ↦ ?_⟩
    have hc_comm : c ∈ (VonNeumannAlgebra.adjoin (calBC : Set _)).commutant := by
      rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
        Set.union_eq_left.mpr (StarMemClass.star_coe_eq _).subset, Set.mem_centralizer_iff]
      exact fun bC' hbC' ↦ (hBCC bC' hbC' c hc).eq
    have hcc := VonNeumannAlgebra.mem_commutant_iff.mp hc_comm bC hbC
    simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, hcc.symm, mul_one]
  exact VonNeumannAlgebra.mem_commutant_iff.mp hmem b hb

private lemma commute_topologicalClosure_incL_incR {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (S₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) (S₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) :
    ∀ u ∈ (S₁.map (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)).topologicalClosure,
      ∀ v ∈ (S₂.map (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)).topologicalClosure,
        Commute u v := fun u hu v hv ↦ by
  let incL := HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂
  let incR := HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂
  have h1 (y : H₂ →L[ℂ] H₂) : Commute u (incR y) :=
    closure_minimal (by
      rintro _ ⟨x, _, rfl⟩
      change Commute (incL x) (incR y)
      simp only [incL, incR, Commute, SemiconjBy, HilbertTensor.includeLeftStarAlgHom_apply,
        HilbertTensor.includeRightStarAlgHom_apply, ← ContinuousLinearMap.one_def,
        ← HilbertTensor.mapL_mul, mul_one, one_mul])
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hu
  exact closure_minimal (by rintro _ ⟨y, _, rfl⟩; exact h1 y)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hv

universe uX uY uZ uA uB uC w

variable {X : Type uX} {Y : Type uY} {Z : Type uZ}
  {A : Type uA} {B : Type uB} {C : Type uC}
  [Fintype A] [Fintype B] [Fintype C]

private lemma renouXuRealization_to_reducedRealization {p : X → Y → Z → A → B → C → ℝ}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q : H →L[ℂ] H} {EA : X → A → H →L[ℂ] H} {EB : Y → B → H →L[ℂ] H}
    {EC : Z → C → H →L[ℂ] H} (hreal : IsBilocalRenouXuRealization p P Q EA EB EC) :
    ∃ ρ : WeakDual ℂ (H →L[ℂ] H),
      IsBilocalReducedRealization p (povmCStarSubalgebra EA) (povmCStarSubalgebra EB)
        (povmCStarSubalgebra EC) EA EB EC ρ := by
  obtain ⟨hP, hQ, hPQ_comm, ⟨ψ, hψ_norm, hPQ⟩, hEA, hEB, hEC, hAB, hBC, hAC, hAQ, hPC, hp_eq⟩ :=
    (isBilocalRenouXuRealization_iff p P Q EA EB EC).mp hreal
  let ρ := densityState (InnerProductSpace.rankOne ℂ ψ ψ) (isDensityOperator_rankOne hψ_norm)
  have haQ : ∀ a ∈ povmCStarSubalgebra EA, Commute a Q :=
    commute_povmCStarSubalgebra_right hQ.isSelfAdjoint hAQ
  have hPc : ∀ c ∈ povmCStarSubalgebra EC, Commute P c := fun c hc ↦
    (commute_povmCStarSubalgebra_right hP.isSelfAdjoint (fun z c' ↦ (hPC z c').symm) c hc).symm
  refine ⟨ρ, (isBilocalReducedRealization_iff _ _ _ _ _ _ _ _).mpr
    ⟨commute_povmCStarSubalgebra_of_gens (fun x a ↦ IsSelfAdjoint.of_nonneg ((hEA x).nonneg a))
        hAB,
      commute_povmCStarSubalgebra_of_gens (fun y b ↦ IsSelfAdjoint.of_nonneg ((hEB y).nonneg b))
        hBC,
      commute_povmCStarSubalgebra_of_gens (fun x a ↦ IsSelfAdjoint.of_nonneg ((hEA x).nonneg a))
        hAC,
      fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEA x, mem_povmCStarSubalgebra EA x⟩,
      fun y ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEB y, mem_povmCStarSubalgebra EB y⟩,
      fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEC z, mem_povmCStarSubalgebra EC z⟩,
      densityState_mem_stateSpace _ _, ?_, fun x y z a b c ↦ by
        rw [densityState_apply, ← hPQ, hp_eq x y z a b c]⟩⟩
  intro a ha c hc
  have hQP : Q * P = InnerProductSpace.rankOne ℂ ψ ψ := by rw [← hPQ_comm.eq, hPQ]
  have hP_psi : P ψ = ψ := by
    have h := congrArg (fun T : H →L[ℂ] H ↦ T ψ) (show P * (P * Q) = P * Q by
      rw [← mul_assoc, hP.isIdempotentElem.eq])
    change P ((P * Q) ψ) = (P * Q) ψ at h
    simp only [hPQ, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hψ_norm] at h
    simpa using h
  have hQ_psi : Q ψ = ψ := by
    calc Q ψ = (Q * P) ψ := by rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          hP_psi]
      _ = ψ := by
        rw [hQP, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hψ_norm]; simp
  simp only [ρ, densityState_apply, operatorTrace_rankOne_mul]
  have h1 : Q (P (c ψ)) = ⟪ψ, c ψ⟫_ℂ • ψ := by
    change (Q * P) (c ψ) = _; rw [hQP, InnerProductSpace.rankOne_apply]
  have hadjQ : Q ((ContinuousLinearMap.adjoint a) ψ) = (ContinuousLinearMap.adjoint a) ψ := by
    have haQ_adj : Commute (ContinuousLinearMap.adjoint a) Q := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact haQ (star a) (star_mem ha)
    calc Q ((ContinuousLinearMap.adjoint a) ψ)
      _ = (Q * ContinuousLinearMap.adjoint a) ψ := rfl
      _ = (ContinuousLinearMap.adjoint a * Q) ψ := by rw [haQ_adj.symm.eq]
      _ = ContinuousLinearMap.adjoint a (Q ψ) := rfl
      _ = ContinuousLinearMap.adjoint a ψ := by rw [hQ_psi]
  have hP_c : P (c ψ) = c ψ := by
    calc P (c ψ) = (P * c) ψ := rfl
      _ = (c * P) ψ := by rw [(hPc c hc).eq]
      _ = c (P ψ) := rfl
      _ = c ψ := by rw [hP_psi]
  calc ⟪ψ, (a * c) ψ⟫_ℂ
    _ = ⟪ContinuousLinearMap.adjoint a ψ, c ψ⟫_ℂ := by
      change ⟪ψ, a (c ψ)⟫_ℂ = _; rw [← ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪Q (ContinuousLinearMap.adjoint a ψ), P (c ψ)⟫_ℂ := by rw [hadjQ, hP_c]
    _ = ⟪ContinuousLinearMap.adjoint a ψ, Q (P (c ψ))⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hQ.isSelfAdjoint.adjoint_eq]
    _ = ⟪ContinuousLinearMap.adjoint a ψ, ⟪ψ, c ψ⟫_ℂ • ψ⟫_ℂ := by rw [h1]
    _ = ⟪ψ, c ψ⟫_ℂ * ⟪ContinuousLinearMap.adjoint a ψ, ψ⟫_ℂ := by rw [inner_smul_right]
    _ = ⟪ψ, a ψ⟫_ℂ * ⟪ψ, c ψ⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, mul_comm]

private lemma reducedRealization_to_finiteDimMixed {p : X → Y → Z → A → B → C → ℝ}
    {D : Type w} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calB calC : StarSubalgebra ℂ D} (hclA : IsClosed (calA : Set D))
    (hclB : IsClosed (calB : Set D)) (hclC : IsClosed (calC : Set D))
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D} {ρ : WeakDual ℂ D}
    (hfdA : FiniteDimensional ℂ (povmCStarSubalgebra EA))
    (hfdC : FiniteDimensional ℂ (povmCStarSubalgebra EC))
    (hreal : IsBilocalReducedRealization p calA calB calC EA EB EC ρ) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  let calA₀ := povmCStarSubalgebra EA
  let calC₀ := povmCStarSubalgebra EC
  obtain ⟨hAB, hBC, hAC, hEA, hEB, hEC, hρ, hfact, hp_eq⟩ :=
    (isBilocalReducedRealization_iff p calA calB calC EA EB EC ρ).mp hreal
  have hA_le : calA₀ ≤ calA := povmCStarSubalgebra_le hclA fun x a ↦ (hEA x).mem a
  have hC_le : calC₀ ≤ calC := povmCStarSubalgebra_le hclC fun z c ↦ (hEC z).mem c
  have hreal₀ : IsBilocalReducedRealization p calA₀ calB calC₀ EA EB EC ρ :=
    (isBilocalReducedRealization_iff p calA₀ calB calC₀ EA EB EC ρ).mpr
      ⟨fun a ha b hb ↦ hAB a (hA_le ha) b hb,
       fun b hb c hc ↦ hBC b hb c (hC_le hc),
       fun a ha c hc ↦ hAC a (hA_le ha) c (hC_le hc),
       fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨(hEA x).isPOVM, mem_povmCStarSubalgebra EA x⟩,
       hEB,
       fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨(hEC z).isPOVM, mem_povmCStarSubalgebra EC z⟩,
       hρ, fun a ha c hc ↦ hfact a (hA_le ha) c (hC_le hc), hp_eq⟩
  obtain ⟨H_ABA, H_BCC, _, _, _, _, _, _, calA_m, calBA_m, calBC_m, calC_m,
    hclA_m, hclBA_m, hclBC_m, hclC_m, EA_m, EB_m, EC_m, ΩA, ΩC, _, _, hGNS_A, hGNS_C, hmix⟩ :=
    reduced_to_gnsMixed_witness (isClosed_povmCStarSubalgebra EA) hclB
      (isClosed_povmCStarSubalgebra EC) hρ hreal₀
  have _ : FiniteDimensional ℂ H_ABA := hGNS_A hfdA
  have _ : FiniteDimensional ℂ H_BCC := hGNS_C hfdC
  exact (isFiniteDimBilocalMixedCorrelation_iff p).mpr
    ⟨H_ABA, H_BCC, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      calA_m, calBA_m, calBC_m, calC_m, hclA_m, hclBA_m, hclBC_m, hclC_m,
      EA_m, EB_m, EC_m, InnerProductSpace.rankOne ℂ ΩA ΩA, InnerProductSpace.rankOne ℂ ΩC ΩC,
      hmix⟩

private lemma finiteDimensional_gns_of_eq {S : Type*} [CStarAlgebra S] [PartialOrder S]
    [StarOrderedRing S] {ρ₁ ρ₂ : WeakDual ℂ S} (h : ρ₁ = ρ₂)
    (h₁ : ρ₁ ∈ TauCeti.stateSpace S) (h₂ : ρ₂ ∈ TauCeti.stateSpace S)
    (hfd : FiniteDimensional ℂ (stateToPositiveLinearMap ρ₁ h₁).GNS) :
    FiniteDimensional ℂ (stateToPositiveLinearMap ρ₂ h₂).GNS := by
  subst h; exact hfd

/-- GNS Hilbert space associated with the restriction of a state `ρ` on `D` to a closed
$C^*$-subalgebra `S ≤ D`. -/
abbrev subalgebraGNS {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (S : StarSubalgebra ℂ D) (hS : IsClosed (S : Set D))
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D) : Type _ :=
  let _ := hS
  (stateToPositiveLinearMap (TauCeti.pullbackFunctional S S.subtype ρ)
    (TauCeti.mapsTo_pullbackFunctional_stateSpace S.subtype hρ)).GNS

private lemma reduced_to_finiteDimMixed_of_gns {p : X → Y → Z → A → B → C → ℝ}
    {D : Type w} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calB calC : StarSubalgebra ℂ D}
    (hclA : IsClosed (calA : Set D)) (hclB : IsClosed (calB : Set D))
    (hclC : IsClosed (calC : Set D))
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hreal : IsBilocalReducedRealization p calA calB calC EA EB EC ρ)
    (hfdA : FiniteDimensional ℂ (subalgebraGNS calA hclA hρ))
    (hfdC : FiniteDimensional ℂ (subalgebraGNS calC hclC hρ)) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  have _ := hclA; have _ := hclB; have _ := hclC
  obtain ⟨hAB, hBC, hAC, hEA, hEB, hEC, _, hfact, hp_eq⟩ :=
    (isBilocalReducedRealization_iff p calA calB calC EA EB EC ρ).mp hreal
  obtain ⟨calA_m, calBA_m, calBC_m, calC_m, hclA_m, hclBA_m, hclBC_m, hclC_m,
    EA_m, EB_m, EC_m, hmix⟩ :=
    reduced_to_gnsMixed_of_algebras calA.subtype calB.subtype calC.subtype hρ
      (fun a b ↦ hAB a.1 a.2 b.1 b.2) (fun b c ↦ hBC b.1 b.2 c.1 c.2)
      (fun a c ↦ hAC a.1 a.2 c.1 c.2)
      (fun x ↦ isPOVM_subtype_of_isSubalgebraPOVM calA (hEA x))
      (fun y ↦ isPOVM_subtype_of_isSubalgebraPOVM calB (hEB y))
      (fun z ↦ isPOVM_subtype_of_isSubalgebraPOVM calC (hEC z))
      (fun a c ↦ hfact a.1 a.2 c.1 c.2) (fun x y z a b c ↦ hp_eq x y z a b c)
  refine (isFiniteDimBilocalMixedCorrelation_iff p).mpr
    ⟨_, _, inferInstance, inferInstance, inferInstance, ?_,
      inferInstance, inferInstance, inferInstance, ?_,
      calA_m, calBA_m, calBC_m, calC_m, hclA_m, hclBA_m, hclBC_m, hclC_m,
      EA_m, EB_m, EC_m, _, _, hmix⟩
  · exact hfdA
  · exact hfdC

end Helpers

/-! ### 2. Remaining Finite-Dimensional and Local-AC Model Implications -/

section FiniteDimImplications

universe uX uY uZ uA uB uC w

variable {X : Type uX} {Y : Type uY} {Z : Type uZ}
  {A : Type uA} {B : Type uB} {C : Type uC}
  [Fintype A] [Fintype B] [Fintype C]

/-- Every full finite-dimensional reduced bilocal correlation admits a finite-dimensional mixed
bilocal realization. -/
theorem IsFiniteDimBilocalReducedCorrelation.to_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, _, calA, calB, calC, hclA, hclB, hclC, EA, EB, EC, ρ, hreal⟩ :=
    (isFiniteDimBilocalReducedCorrelation_iff p).mp hp
  exact reducedRealization_to_finiteDimMixed hclA hclB hclC
    (finiteDimensional_starSubalgebra _) (finiteDimensional_starSubalgebra _) hreal

/-- Every full finite-dimensional Renou–Xu bilocal correlation admits a finite-dimensional reduced
bilocal realization. -/
theorem IsFiniteDimBilocalRenouXuCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H, _, _, _, _, P, Q, EA, EB, EC, hreal⟩ :=
    (isFiniteDimBilocalRenouXuCorrelation_iff p).mp hp
  obtain ⟨ρ, hred⟩ := renouXuRealization_to_reducedRealization hreal
  exact (isFiniteDimBilocalReducedCorrelation_iff p).mpr
    ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance, finiteDimensional_clm,
      povmCStarSubalgebra EA, povmCStarSubalgebra EB, povmCStarSubalgebra EC,
      isClosed_povmCStarSubalgebra EA, isClosed_povmCStarSubalgebra EB,
      isClosed_povmCStarSubalgebra EC, EA, EB, EC, ρ, hred⟩

/-- Every full finite-dimensional norm-closed commuting bilocal correlation admits a
finite-dimensional GNS-WOT commuting bilocal realization. -/
theorem IsFiniteDimBilocalCommutingNormCorrelation.to_commuting {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (isFiniteDimBilocalCommutingCorrelation_iff_norm p).mpr hp

/-- Every full finite-dimensional mixed bilocal correlation admits a finite-dimensional reduced
bilocal realization. -/
theorem IsFiniteDimBilocalMixedCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_commuting.to_reduced

/-- Every full finite-dimensional tensor-product bilocal correlation admits a finite-dimensional
norm-closed commuting bilocal realization. -/
theorem IsFiniteDimBilocalTensorCorrelation.to_commutingNorm {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_commutingNorm

/-- Every full finite-dimensional tensor-product bilocal correlation admits a finite-dimensional
GNS-WOT commuting bilocal realization. -/
theorem IsFiniteDimBilocalTensorCorrelation.to_commuting {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_commuting

/-- Every full finite-dimensional tensor-product bilocal correlation admits a finite-dimensional
Renou–Xu commuting-projections realization. -/
theorem IsFiniteDimBilocalTensorCorrelation.to_renouXu {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_renouXu

/-- Every full finite-dimensional GNS-WOT commuting bilocal correlation admits a finite-dimensional
norm-closed commuting bilocal realization. -/
theorem IsFiniteDimBilocalCommutingCorrelation.to_commutingNorm {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (isFiniteDimBilocalCommutingCorrelation_iff_norm p).mp hp

/-- Every full finite-dimensional GNS-WOT commuting bilocal correlation admits a finite-dimensional
mixed bilocal realization. -/
theorem IsFiniteDimBilocalCommutingCorrelation.to_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_mixed

/-- Every full finite-dimensional GNS-WOT commuting bilocal correlation admits a finite-dimensional
bilocal tensor-product realization. -/
theorem IsFiniteDimBilocalCommutingCorrelation.to_tensor {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_tensor

/-- Every full finite-dimensional GNS-WOT commuting bilocal correlation admits a finite-dimensional
Renou–Xu commuting-projections realization. -/
theorem IsFiniteDimBilocalCommutingCorrelation.to_renouXu {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_renouXu

/-- Every full finite-dimensional norm-closed commuting bilocal correlation admits a
finite-dimensional reduced bilocal realization. -/
theorem IsFiniteDimBilocalCommutingNormCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_commuting.to_reduced

/-- Every full finite-dimensional norm-closed commuting bilocal correlation admits a
finite-dimensional mixed bilocal realization. -/
theorem IsFiniteDimBilocalCommutingNormCorrelation.to_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_commuting.to_mixed

/-- Every full finite-dimensional norm-closed commuting bilocal correlation admits a
finite-dimensional bilocal tensor-product realization. -/
theorem IsFiniteDimBilocalCommutingNormCorrelation.to_tensor {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_commuting.to_tensor

/-- Every full finite-dimensional norm-closed commuting bilocal correlation admits a
finite-dimensional Renou–Xu commuting-projections realization. -/
theorem IsFiniteDimBilocalCommutingNormCorrelation.to_renouXu {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_commuting.to_renouXu

/-- Every full finite-dimensional reduced bilocal correlation admits a finite-dimensional bilocal
tensor-product realization. -/
theorem IsFiniteDimBilocalReducedCorrelation.to_tensor {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_tensor

/-- Every full finite-dimensional reduced bilocal correlation admits a finite-dimensional
norm-closed commuting bilocal realization. -/
theorem IsFiniteDimBilocalReducedCorrelation.to_commutingNorm {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_commutingNorm

/-- Every full finite-dimensional reduced bilocal correlation admits a finite-dimensional GNS-WOT
commuting bilocal realization. -/
theorem IsFiniteDimBilocalReducedCorrelation.to_commuting {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_commuting

/-- Every full finite-dimensional reduced bilocal correlation admits a finite-dimensional Renou–Xu
commuting-projections realization. -/
theorem IsFiniteDimBilocalReducedCorrelation.to_renouXu {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_renouXu

/-- Every full finite-dimensional Renou–Xu bilocal correlation admits a finite-dimensional mixed
bilocal realization. -/
theorem IsFiniteDimBilocalRenouXuCorrelation.to_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_mixed

/-- Every full finite-dimensional Renou–Xu bilocal correlation admits a finite-dimensional bilocal
tensor-product realization. -/
theorem IsFiniteDimBilocalRenouXuCorrelation.to_tensor {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_tensor

/-- Every full finite-dimensional Renou–Xu bilocal correlation admits a finite-dimensional
norm-closed commuting bilocal realization. -/
theorem IsFiniteDimBilocalRenouXuCorrelation.to_commutingNorm {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_commutingNorm

/-- Every full finite-dimensional Renou–Xu bilocal correlation admits a finite-dimensional GNS-WOT
commuting bilocal realization. -/
theorem IsFiniteDimBilocalRenouXuCorrelation.to_commuting {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_reduced.to_commuting

/-- A bilocal tensor-product correlation with finite-dimensional Alice and Charlie POVM algebras
admits a reduced bilocal realization with finite-dimensional Alice and Charlie POVM algebras. -/
theorem HasFiniteDimACBilocalTensor.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : HasFiniteDimACBilocalTensor.{uX, uY, uZ, uA, uB, uC, w} p) :
    HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H_A, H_BA, H_BC, H_C, _, _, _, _, _, _, _, _, _, _, _, _,
    EA, EB, EC, σ_ABA, σ_BCC, hfdA, hfdC, hreal⟩ := (hasFiniteDimACBilocalTensor_iff p).mp hp
  obtain ⟨hEA, hEB, hEC, hσA, hσC, hp_eq⟩ :=
    (isBilocalTensorRealization_iff p EA EB EC σ_ABA σ_BCC).mp hreal
  let H1 := HilbertTensor ℂ H_A H_BA
  let H2 := HilbertTensor ℂ H_BC H_C
  let H := HilbertTensor ℂ H1 H2
  let φA := (HilbertTensor.includeLeftStarAlgHom ℂ H1 H2).comp
    (HilbertTensor.includeLeftStarAlgHom ℂ H_A H_BA)
  let φC := (HilbertTensor.includeRightStarAlgHom ℂ H1 H2).comp
    (HilbertTensor.includeRightStarAlgHom ℂ H_BC H_C)
  let EA' : X → A → H →L[ℂ] H := fun x a ↦ threePartyTensorOp (EA x a) 1 1
  let EB' : Y → B → H →L[ℂ] H := fun y b ↦ threePartyTensorOp 1 (EB y b) 1
  let EC' : Z → C → H →L[ℂ] H := fun z c ↦ threePartyTensorOp 1 1 (EC z c)
  have hEA'_eq (x : X) (a : A) : EA' x a = φA (EA x a) := by
    dsimp only [EA', φA, H1, H2]
    rw [threePartyTensorOp_left]
    simp only [StarAlgHom.comp_apply, HilbertTensor.includeLeftStarAlgHom_apply,
      ContinuousLinearMap.one_def]
  have hEC'_eq (z : Z) (c : C) : EC' z c = φC (EC z c) := by
    dsimp only [EC', φC, H1, H2]
    rw [threePartyTensorOp_right]
    simp only [StarAlgHom.comp_apply, HilbertTensor.includeRightStarAlgHom_apply,
      ContinuousLinearMap.one_def]
  have hEA'_eq_fun : EA' = fun x a ↦ φA (EA x a) := funext fun x ↦ funext (hEA'_eq x)
  have hEC'_eq_fun : EC' = fun z c ↦ φC (EC z c) := funext fun z ↦ funext (hEC'_eq z)
  have hfdA' : FiniteDimensional ℂ (povmCStarSubalgebra EA') := by
    rw [hEA'_eq_fun]; exact povmCStarSubalgebra_map_finiteDimensional φA EA hfdA
  have hfdC' : FiniteDimensional ℂ (povmCStarSubalgebra EC') := by
    rw [hEC'_eq_fun]; exact povmCStarSubalgebra_map_finiteDimensional φC EC hfdC
  have hEA'_povm (x : X) : IsPOVM (EA' x) := by
    have hfun : EA' x = fun a ↦ φA (EA x a) := funext (hEA'_eq x)
    rw [hfun]; exact (hEA x).map_starAlgHom φA
  have hEC'_povm (z : Z) : IsPOVM (EC' z) := by
    have hfun : EC' z = fun c ↦ φC (EC z c) := funext (hEC'_eq z)
    rw [hfun]; exact (hEC z).map_starAlgHom φC
  have hEB'_povm (y : Y) : IsPOVM (EB' y) := isPOVM_threePartyTensorOp_mid (hEB y).isPOVM
  let ρ := densityState (HilbertTensor.mapL σ_ABA σ_BCC) (isDensityOperator_mapL hσA hσC)
  have hleL : povmCStarSubalgebra EA' ≤
      (HilbertTensor.includeLeftStarAlgHom ℂ H1 H2).range.topologicalClosure :=
    povmCStarSubalgebra_le_includeLeft EA' fun x a ↦ ⟨_, hEA'_eq x a⟩
  have hleR : povmCStarSubalgebra EC' ≤
      (HilbertTensor.includeRightStarAlgHom ℂ H1 H2).range.topologicalClosure :=
    povmCStarSubalgebra_le_includeRight EC' fun z c ↦ ⟨_, hEC'_eq z c⟩
  refine (hasFiniteDimACBilocalReduced_iff p).mpr
    ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance,
      povmCStarSubalgebra EA', povmCStarSubalgebra EB', povmCStarSubalgebra EC',
      isClosed_povmCStarSubalgebra EA', isClosed_povmCStarSubalgebra EB',
      isClosed_povmCStarSubalgebra EC', EA', EB', EC', ρ, hfdA', hfdC',
      (isBilocalReducedRealization_iff _ _ _ _ _ _ _ _).mpr
      ⟨commute_povmCStarSubalgebra_of_gens
          (fun x a ↦ IsSelfAdjoint.of_nonneg ((hEA'_povm x).nonneg a))
          (fun x a y b ↦ commute_threePartyTensorOp_left_mid (EA x a) (EB y b)),
        commute_povmCStarSubalgebra_of_gens
          (fun y b ↦ IsSelfAdjoint.of_nonneg ((hEB'_povm y).nonneg b))
          (fun y b z c ↦ commute_threePartyTensorOp_mid_right (EB y b) (EC z c)),
        commute_povmCStarSubalgebra_of_gens
          (fun x a ↦ IsSelfAdjoint.of_nonneg ((hEA'_povm x).nonneg a))
          (fun x a z c ↦ commute_threePartyTensorOp_left_right (EA x a) (EC z c)),
        fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEA'_povm x, mem_povmCStarSubalgebra EA' x⟩,
        fun y ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEB'_povm y, mem_povmCStarSubalgebra EB' y⟩,
        fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨hEC'_povm z, mem_povmCStarSubalgebra EC' z⟩,
        densityState_mem_stateSpace _ _,
        fun a ha c hc ↦ tensor_densityState_factorizes hσA hσC _ _ hleL hleR ha hc,
        fun x y z a b c ↦ by
          rw [densityState_apply, hp_eq x y z a b c]
          congr 2
          change threePartyTensorOp (EA x a) (EB y b) (EC z c) =
            threePartyTensorOp (EA x a) 1 1 * threePartyTensorOp 1 (EB y b) 1 *
              threePartyTensorOp 1 1 (EC z c)
          exact (threePartyTensorOp_factor (EA x a) (EB y b) (EC z c)).symm⟩⟩

/-- A commuting-observables bilocal correlation with finite-dimensional Alice and Charlie POVM
algebras admits a reduced bilocal realization with finite-dimensional Alice and Charlie POVM
algebras. -/
theorem HasFiniteDimACBilocalCommuting.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : HasFiniteDimACBilocalCommuting.{uX, uY, uZ, uA, uB, uC, w} p) :
    HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, calA, calBA, calBC, calB, calC, _, _, _, _, _,
    EA, EB, EC, ρ, hρ, hfdA, hfdC, hreal⟩ := (hasFiniteDimACBilocalCommuting_iff p).mp hp
  obtain ⟨_, _, hAB, hBC, _, _, hAC, _, _, _, _, hEA, hEB, hEC, hcov, hp_eq⟩ :=
    (isBilocalCommutingRealization_iff p calA calBA calBC calB calC EA EB EC ρ hρ).mp hreal
  exact (hasFiniteDimACBilocalReduced_iff p).mpr
    ⟨D, inferInstance, inferInstance, inferInstance, calA, calB, calC,
      inferInstance, inferInstance, inferInstance, EA, EB, EC, ρ, hfdA, hfdC,
      (isBilocalReducedRealization_iff _ _ _ _ _ _ _ _).mpr
      ⟨hAB, hBC, hAC, hEA, hEB, hEC, hρ, fun a ha c hc ↦ by
        simpa [mul_one, one_mul] using hcov a ha 1 (one_mem calBA) 1 (one_mem calBC) c hc,
      hp_eq⟩⟩

/-- A mixed bilocal correlation with finite-dimensional Alice and Charlie POVM algebras admits a
reduced bilocal realization with finite-dimensional Alice and Charlie POVM algebras. -/
theorem HasFiniteDimACBilocalMixed.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : HasFiniteDimACBilocalMixed.{uX, uY, uZ, uA, uB, uC, w} p) :
    HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H_ABA, H_BCC, _, _, _, _, _, _, calA, calBA, calBC, calC, _, _, _, _,
    EA, EB, EC, σ_ABA, σ_BCC, hfdA, hfdC, hreal⟩ := (hasFiniteDimACBilocalMixed_iff p).mp hp
  obtain ⟨hABA, hBCC, hEA, hEB, hEC, hσA, hσC, hp_eq⟩ :=
    (isBilocalMixedRealization_iff p calA calBA calBC calC EA EB EC σ_ABA σ_BCC).mp hreal
  let incL := HilbertTensor.includeLeftStarAlgHom ℂ H_ABA H_BCC
  let incR := HilbertTensor.includeRightStarAlgHom ℂ H_ABA H_BCC
  let H := HilbertTensor ℂ H_ABA H_BCC
  let calA' : StarSubalgebra ℂ (H →L[ℂ] H) := (calA.map incL).topologicalClosure
  let calB' : StarSubalgebra ℂ (H →L[ℂ] H) := (spatialVNAlgTensor calBA calBC).toStarSubalgebra
  let calC' : StarSubalgebra ℂ (H →L[ℂ] H) := (calC.map incR).topologicalClosure
  let EA' : X → A → H →L[ℂ] H := fun x a ↦ HilbertTensor.mapL (EA x a) 1
  let EC' : Z → C → H →L[ℂ] H := fun z c ↦ HilbertTensor.mapL 1 (EC z c)
  have hEA'_eq : EA' = fun x a ↦ incL (EA x a) := funext fun x ↦ funext fun a ↦ by
    simp [EA', incL, HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]
  have hEC'_eq : EC' = fun z c ↦ incR (EC z c) := funext fun z ↦ funext fun c ↦ by
    simp [EC', incR, HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]
  have hfdA' : FiniteDimensional ℂ (povmCStarSubalgebra EA') := by
    rw [hEA'_eq]; exact povmCStarSubalgebra_map_finiteDimensional incL EA hfdA
  have hfdC' : FiniteDimensional ℂ (povmCStarSubalgebra EC') := by
    rw [hEC'_eq]; exact povmCStarSubalgebra_map_finiteDimensional incR EC hfdC
  let ρ := densityState (HilbertTensor.mapL σ_ABA σ_BCC) (isDensityOperator_mapL hσA hσC)
  have hcomm_AB : ∀ u ∈ calA', ∀ b ∈ calB', Commute u b := fun u hu b hb ↦
    closure_minimal (by
      rintro _ ⟨a, ha, rfl⟩
      change Commute (incL a) b
      rw [show incL a = HilbertTensor.mapL a 1 by
        simp only [incL, HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]]
      exact commute_incL_spatialVNAlgTensor calBC hABA ha hb)
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hu
  have hcomm_BC : ∀ b ∈ calB', ∀ v ∈ calC', Commute b v := fun b hb v hv ↦
    closure_minimal (by
      rintro _ ⟨c, hc, rfl⟩
      change Commute b (incR c)
      rw [show incR c = HilbertTensor.mapL 1 c by
        simp only [incR, HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]]
      exact commute_spatialVNAlgTensor_incR calBA hBCC hb hc)
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hv
  refine (hasFiniteDimACBilocalReduced_iff p).mpr
    ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance, calA', calB', calC',
      StarSubalgebra.isClosed_topologicalClosure _,
      VonNeumannAlgebra.isClosed (spatialVNAlgTensor calBA calBC),
      StarSubalgebra.isClosed_topologicalClosure _,
      EA', EB, EC', ρ, hfdA', hfdC',
      (isBilocalReducedRealization_iff _ _ _ _ _ _ _ _).mpr
      ⟨hcomm_AB, hcomm_BC, commute_topologicalClosure_incL_incR calA calC,
        fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_right (hEA x).isPOVM, fun a ↦
          StarSubalgebra.le_topologicalClosure _ ⟨EA x a, (hEA x).mem a, by
            simp [incL, EA', HilbertTensor.includeLeftStarAlgHom_apply,
              ContinuousLinearMap.one_def]⟩⟩,
        hEB,
        fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_left (hEC z).isPOVM, fun c ↦
          StarSubalgebra.le_topologicalClosure _ ⟨EC z c, (hEC z).mem c, by
            simp [incR, EC', HilbertTensor.includeRightStarAlgHom_apply,
              ContinuousLinearMap.one_def]⟩⟩,
        densityState_mem_stateSpace _ _,
        fun u hu v hv ↦ tensor_densityState_factorizes hσA hσC calA' calC'
          (StarSubalgebra.topologicalClosure_mono (by rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩))
          (StarSubalgebra.topologicalClosure_mono (by rintro _ ⟨c, _, rfl⟩; exact ⟨c, rfl⟩))
          hu hv,
        fun x y z a b c ↦ by rw [densityState_apply, hp_eq x y z a b c]⟩⟩

/-- A Renou–Xu bilocal correlation with finite-dimensional Alice and Charlie POVM algebras admits
a reduced bilocal realization with finite-dimensional Alice and Charlie POVM algebras. -/
theorem HasFiniteDimACBilocalRenouXu.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : HasFiniteDimACBilocalRenouXu.{uX, uY, uZ, uA, uB, uC, w} p) :
    HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H, _, _, _, P, Q, EA, EB, EC, hfdA, hfdC, hreal⟩ :=
    (hasFiniteDimACBilocalRenouXu_iff p).mp hp
  obtain ⟨ρ, hred⟩ := renouXuRealization_to_reducedRealization hreal
  exact (hasFiniteDimACBilocalReduced_iff p).mpr
    ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance,
      povmCStarSubalgebra EA, povmCStarSubalgebra EB, povmCStarSubalgebra EC,
      isClosed_povmCStarSubalgebra EA, isClosed_povmCStarSubalgebra EB,
      isClosed_povmCStarSubalgebra EC, EA, EB, EC, ρ, hfdA, hfdC, hred⟩

/-- A reduced bilocal correlation with finite-dimensional Alice and Charlie POVM algebras admits a
full finite-dimensional mixed bilocal realization. -/
theorem HasFiniteDimACBilocalReduced.to_finiteDimMixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, calA, calB, calC, hclA, hclB, hclC, EA, EB, EC, ρ, hfdA, hfdC, hreal⟩ :=
    (hasFiniteDimACBilocalReduced_iff p).mp hp
  exact reducedRealization_to_finiteDimMixed hclA hclB hclC hfdA hfdC hreal

end FiniteDimImplications

/-! ### 3. Corollary 9 (`cor:finite`) -/

section CorollaryNine

universe uX uY uZ uA uB uC w

variable {X : Type uX} {Y : Type uY} {Z : Type uZ}
  {A : Type uA} {B : Type uB} {C : Type uC}
  [Fintype A] [Fintype B] [Fintype C]

/-- **Corollary 9 (`cor:finite`)**: all six full finite-dimensional bilocal correlation models and
all five bilocal correlation models with finite-dimensional Alice and Charlie POVM $C^*$-algebras
are pairwise equivalent. -/
theorem corollary_9_tfae (p : X → Y → Z → A → B → C → ℝ) :
    List.TFAE
      [IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p,
       IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p,
       IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p,
       IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p,
       IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p,
       IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p,
       HasFiniteDimACBilocalTensor.{uX, uY, uZ, uA, uB, uC, w} p,
       HasFiniteDimACBilocalCommuting.{uX, uY, uZ, uA, uB, uC, w} p,
       HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p,
       HasFiniteDimACBilocalMixed.{uX, uY, uZ, uA, uB, uC, w} p,
       HasFiniteDimACBilocalRenouXu.{uX, uY, uZ, uA, uB, uC, w} p] := by
  tfae_have 1 → 5 := IsFiniteDimBilocalTensorCorrelation.to_mixed
  tfae_have 5 → 1 := IsFiniteDimBilocalMixedCorrelation.to_tensor
  tfae_have 5 → 3 := IsFiniteDimBilocalMixedCorrelation.to_commutingNorm
  tfae_have 3 → 2 := IsFiniteDimBilocalCommutingNormCorrelation.to_commuting
  tfae_have 2 → 4 := IsFiniteDimBilocalCommutingCorrelation.to_reduced
  tfae_have 4 → 5 := IsFiniteDimBilocalReducedCorrelation.to_mixed
  tfae_have 5 → 6 := IsFiniteDimBilocalMixedCorrelation.to_renouXu
  tfae_have 6 → 4 := IsFiniteDimBilocalRenouXuCorrelation.to_reduced
  tfae_have 1 → 7 := IsFiniteDimBilocalTensorCorrelation.to_hasFiniteDimAC
  tfae_have 2 → 8 := IsFiniteDimBilocalCommutingCorrelation.to_hasFiniteDimAC
  tfae_have 4 → 9 := IsFiniteDimBilocalReducedCorrelation.to_hasFiniteDimAC
  tfae_have 5 → 10 := IsFiniteDimBilocalMixedCorrelation.to_hasFiniteDimAC
  tfae_have 6 → 11 := IsFiniteDimBilocalRenouXuCorrelation.to_hasFiniteDimAC
  tfae_have 7 → 9 := HasFiniteDimACBilocalTensor.to_reduced
  tfae_have 8 → 9 := HasFiniteDimACBilocalCommuting.to_reduced
  tfae_have 10 → 9 := HasFiniteDimACBilocalMixed.to_reduced
  tfae_have 11 → 9 := HasFiniteDimACBilocalRenouXu.to_reduced
  tfae_have 9 → 5 := HasFiniteDimACBilocalReduced.to_finiteDimMixed
  tfae_finish

/-- Equivalence between the finite-dimensional tensor-product model and the finite-dimensional
GNS-WOT commuting-observables model (Corollary 9). -/
theorem isFiniteDimBilocalTensorCorrelation_iff_commuting (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 1 2

/-- Equivalence between the finite-dimensional tensor-product model and the finite-dimensional
norm-closed commuting-observables model (Corollary 9). -/
theorem isFiniteDimBilocalTensorCorrelation_iff_commutingNorm (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 1 3

/-- Equivalence between the finite-dimensional tensor-product model and the finite-dimensional
reduced model (Corollary 9). -/
theorem isFiniteDimBilocalTensorCorrelation_iff_reduced (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 1 4

/-- Equivalence between the finite-dimensional tensor-product model and the finite-dimensional
mixed model (Corollary 9). -/
theorem isFiniteDimBilocalTensorCorrelation_iff_mixed (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 1 5

/-- Equivalence between the finite-dimensional tensor-product model and the finite-dimensional
Renou–Xu commuting-projections model (Corollary 9). -/
theorem isFiniteDimBilocalTensorCorrelation_iff_renouXu (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 1 6

/-- Equivalence between the finite-dimensional commuting-observables model and the
finite-dimensional reduced model (Corollary 9). -/
theorem isFiniteDimBilocalCommutingCorrelation_iff_reduced (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 2 4

/-- Equivalence between the finite-dimensional commuting-observables model and the
finite-dimensional mixed model (Corollary 9). -/
theorem isFiniteDimBilocalCommutingCorrelation_iff_mixed (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 2 5

/-- Equivalence between the finite-dimensional commuting-observables model and the
finite-dimensional Renou–Xu model (Corollary 9). -/
theorem isFiniteDimBilocalCommutingCorrelation_iff_renouXu (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 2 6

/-- Equivalence between the finite-dimensional reduced model and the finite-dimensional mixed
model (Corollary 9). -/
theorem isFiniteDimBilocalReducedCorrelation_iff_mixed (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 4 5

/-- Equivalence between the finite-dimensional reduced model and the finite-dimensional Renou–Xu
model (Corollary 9). -/
theorem isFiniteDimBilocalReducedCorrelation_iff_renouXu (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 4 6

/-- Equivalence between the finite-dimensional mixed model and the finite-dimensional Renou–Xu
model (Corollary 9). -/
theorem isFiniteDimBilocalMixedCorrelation_iff_renouXu (p : X → Y → Z → A → B → C → ℝ) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 5 6

/-- Equivalence between local-AC finite-dimensionality and full finite-dimensionality for the
tensor-product bilocal model (Corollary 9). -/
theorem hasFiniteDimACBilocalTensor_iff_finiteDimTensor (p : X → Y → Z → A → B → C → ℝ) :
    HasFiniteDimACBilocalTensor.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 7 1

/-- Equivalence between local-AC finite-dimensionality and full finite-dimensionality for the
commuting-observables bilocal model (Corollary 9). -/
theorem hasFiniteDimACBilocalCommuting_iff_finiteDimCommuting (p : X → Y → Z → A → B → C → ℝ) :
    HasFiniteDimACBilocalCommuting.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 8 2

/-- Equivalence between local-AC finite-dimensionality and full finite-dimensionality for the
reduced bilocal model (Corollary 9). -/
theorem hasFiniteDimACBilocalReduced_iff_finiteDimReduced (p : X → Y → Z → A → B → C → ℝ) :
    HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 9 4

/-- Equivalence between local-AC finite-dimensionality and full finite-dimensionality for the
mixed bilocal model (Corollary 9). -/
theorem hasFiniteDimACBilocalMixed_iff_finiteDimMixed (p : X → Y → Z → A → B → C → ℝ) :
    HasFiniteDimACBilocalMixed.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 10 5

/-- Equivalence between local-AC finite-dimensionality and full finite-dimensionality for the
Renou–Xu bilocal model (Corollary 9). -/
theorem hasFiniteDimACBilocalRenouXu_iff_finiteDimRenouXu (p : X → Y → Z → A → B → C → ℝ) :
    HasFiniteDimACBilocalRenouXu.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 11 6

/-- Equivalence between local-AC finite-dimensional commuting-observables bilocal correlations and
full finite-dimensional tensor-product bilocal correlations (Corollary 9). -/
theorem hasFiniteDimACBilocalCommuting_iff_finiteDimTensor (p : X → Y → Z → A → B → C → ℝ) :
    HasFiniteDimACBilocalCommuting.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (corollary_9_tfae p).out 8 1

end CorollaryNine

/-! ### 4. Finite-Dimensional GNS Weakening Remark -/

section GNSWeakeningRemark

universe uX uY uZ uA uB uC w

variable {X : Type uX} {Y : Type uY} {Z : Type uZ}
  {A : Type uA} {B : Type uB} {C : Type uC}
  [Fintype A] [Fintype B] [Fintype C]

private lemma finiteDimensional_left_right_of_hilbertTensor_isometry {H₁ H₂ HD : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup HD] [InnerProductSpace ℂ HD]
    (V : HilbertTensor ℂ H₁ H₂ →ₗᵢ[ℂ] HD)
    (Ω₁ : H₁) (Ω₂ : H₂) (hΩ₁ : ‖Ω₁‖ = 1) (hΩ₂ : ‖Ω₂‖ = 1)
    (hfd : FiniteDimensional ℂ HD) :
    FiniteDimensional ℂ H₁ ∧ FiniteDimensional ℂ H₂ := by
  have _ : FiniteDimensional ℂ HD := hfd
  have hinj₁ : Function.Injective (HilbertTensor.tmulLeft ℂ Ω₂ : H₁ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      have hnorm : ‖x‖ * ‖Ω₂‖ = 0 := by
        simpa [HilbertTensor.tmulLeft_apply, HilbertTensor.norm_tmul] using congrArg norm hx
      rw [hΩ₂, mul_one, norm_eq_zero] at hnorm
      exact hnorm
  have hinj₂ :
      Function.Injective (HilbertTensor.tmulRight ℂ Ω₁ : H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
    (injective_iff_map_eq_zero _).mpr fun y hy ↦ by
      have hnorm : ‖Ω₁‖ * ‖y‖ = 0 := by
        simpa [HilbertTensor.tmulRight_apply, HilbertTensor.norm_tmul] using congrArg norm hy
      rw [hΩ₁, one_mul, norm_eq_zero] at hnorm
      exact hnorm
  exact ⟨FiniteDimensional.of_injective
      (V.toLinearMap.comp (HilbertTensor.tmulLeft ℂ Ω₂).toLinearMap) (V.injective.comp hinj₁),
    FiniteDimensional.of_injective
      (V.toLinearMap.comp (HilbertTensor.tmulRight ℂ Ω₁).toLinearMap) (V.injective.comp hinj₂)⟩

/-- Finite-dimensionality of a completed Hilbert tensor product `HilbertTensor ℂ H₁ H₂` with unit
vectors `Ω₁ : H₁`, `Ω₂ : H₂` implies finite-dimensionality of both factors `H₁` and `H₂`. -/
theorem finiteDimensional_left_right_of_hilbertTensor {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Ω₁ : H₁) (Ω₂ : H₂) (hΩ₁ : ‖Ω₁‖ = 1) (hΩ₂ : ‖Ω₂‖ = 1)
    (hfd : FiniteDimensional ℂ (HilbertTensor ℂ H₁ H₂)) :
    FiniteDimensional ℂ H₁ ∧ FiniteDimensional ℂ H₂ :=
  finiteDimensional_left_right_of_hilbertTensor_isometry LinearIsometry.id Ω₁ Ω₂ hΩ₁ hΩ₂ hfd

/-- If the Hilbert tensor product `ωA.GNS ⊗ ωC.GNS` of two GNS Hilbert spaces of states is
finite-dimensional, then both `ωA.GNS` and `ωC.GNS` are finite-dimensional. -/
theorem finiteDimensional_gns_left_right_of_hilbertTensor {CA CC : Type*}
    [CStarAlgebra CA] [PartialOrder CA] [StarOrderedRing CA]
    [CStarAlgebra CC] [PartialOrder CC] [StarOrderedRing CC]
    {ρA : WeakDual ℂ CA} {ρC : WeakDual ℂ CC}
    (hρA : ρA ∈ TauCeti.stateSpace CA) (hρC : ρC ∈ TauCeti.stateSpace CC)
    (hfd : FiniteDimensional ℂ
      (HilbertTensor ℂ (stateToPositiveLinearMap ρA hρA).GNS
        (stateToPositiveLinearMap ρC hρC).GNS)) :
    FiniteDimensional ℂ (stateToPositiveLinearMap ρA hρA).GNS ∧
      FiniteDimensional ℂ (stateToPositiveLinearMap ρC hρC).GNS :=
  finiteDimensional_left_right_of_hilbertTensor
    (stateToPositiveLinearMap ρA hρA).gnsVector
    (stateToPositiveLinearMap ρC hρC).gnsVector
    (norm_gnsVector_stateToPositiveLinearMap ρA hρA)
    (norm_gnsVector_stateToPositiveLinearMap ρC hρC) hfd

private lemma finiteDimensional_gns_left_right_of_subalgebra_le {D : Type*}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (calA calC calAC : StarSubalgebra ℂ D) (hclA : IsClosed (calA : Set D))
    (hclC : IsClosed (calC : Set D)) (hclAC : IsClosed (calAC : Set D))
    (hA_le : calA ≤ calAC) (hC_le : calC ≤ calAC)
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hAC : ∀ a ∈ calA, ∀ c ∈ calC, Commute a c)
    (hfact : ∀ a ∈ calA, ∀ c ∈ calC, ρ (a * c) = ρ a * ρ c)
    (hfdAC : FiniteDimensional ℂ (subalgebraGNS calAC hclAC hρ)) :
    FiniteDimensional ℂ (subalgebraGNS calA hclA hρ) ∧
      FiniteDimensional ℂ (subalgebraGNS calC hclC hρ) := by
  have _ := hclA; have _ := hclC; have _ := hclAC
  let ρAC := TauCeti.pullbackFunctional calAC calAC.subtype ρ
  have hρAC := TauCeti.mapsTo_pullbackFunctional_stateSpace calAC.subtype hρ
  let ιA : calA →⋆ₐ[ℂ] calAC := StarSubalgebra.inclusion hA_le
  let ιC : calC →⋆ₐ[ℂ] calAC := StarSubalgebra.inclusion hC_le
  have hAC' : ∀ (a : calA) (c : calC), Commute (ιA a) (ιC c) :=
    fun a c ↦ Subtype.ext (hAC a.1 a.2 c.1 c.2)
  have hfact' : ∀ (a : calA) (c : calC), ρAC (ιA a * ιC c) = ρAC (ιA a) * ρAC (ιC c) :=
    fun a c ↦ by
      simp only [ρAC, TauCeti.pullbackFunctional_apply]
      exact hfact a.1 a.2 c.1 c.2
  have V := factorizationGNSIsometry hρAC ιA ιC hAC' hfact'
  obtain ⟨hfdA', hfdC'⟩ := finiteDimensional_left_right_of_hilbertTensor_isometry V
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional calA ιA ρAC)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρAC)).gnsVector
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional calC ιC ρAC)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρAC)).gnsVector
    (norm_gnsVector_stateToPositiveLinearMap _ _)
    (norm_gnsVector_stateToPositiveLinearMap _ _) hfdAC
  have hEqA : TauCeti.pullbackFunctional calA ιA ρAC =
      TauCeti.pullbackFunctional calA calA.subtype ρ :=
    DFunLike.ext _ _ fun a ↦ by simp only [ρAC, TauCeti.pullbackFunctional_apply]; rfl
  have hEqC : TauCeti.pullbackFunctional calC ιC ρAC =
      TauCeti.pullbackFunctional calC calC.subtype ρ :=
    DFunLike.ext _ _ fun c ↦ by simp only [ρAC, TauCeti.pullbackFunctional_apply]; rfl
  exact ⟨finiteDimensional_gns_of_eq hEqA _ _ hfdA', finiteDimensional_gns_of_eq hEqC _ _ hfdC'⟩

/-- If `ρ` factors across commuting closed $C^*$-subalgebras `calA` and `calC` and the GNS space
of the restriction of `ρ` to `calAC = (StarAlgebra.adjoin ℂ (calA ∪ calC)).topologicalClosure` is
finite-dimensional, then both local GNS spaces `ωA.GNS` and `ωC.GNS` are finite-dimensional. -/
theorem finiteDimensional_gns_left_right_of_finiteDimensional_gnsAC {D : Type*}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (calA calC : StarSubalgebra ℂ D)
    (hclA : IsClosed (calA : Set D)) (hclC : IsClosed (calC : Set D))
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hAC : ∀ a ∈ calA, ∀ c ∈ calC, Commute a c)
    (hfact : ∀ a ∈ calA, ∀ c ∈ calC, ρ (a * c) = ρ a * ρ c)
    (hfdAC : FiniteDimensional ℂ
      (subalgebraGNS (StarAlgebra.adjoin ℂ ((calA : Set D) ∪ calC)).topologicalClosure
        (StarSubalgebra.isClosed_topologicalClosure _) hρ)) :
    FiniteDimensional ℂ (subalgebraGNS calA hclA hρ) ∧
      FiniteDimensional ℂ (subalgebraGNS calC hclC hρ) := by
  let calAC : StarSubalgebra ℂ D :=
    (StarAlgebra.adjoin ℂ ((calA : Set D) ∪ calC)).topologicalClosure
  have hclAC : IsClosed (calAC : Set D) := StarSubalgebra.isClosed_topologicalClosure _
  have hA_le : calA ≤ calAC := fun a ha ↦
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inl ha))
  have hC_le : calC ≤ calAC := fun c hc ↦
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inr hc))
  exact finiteDimensional_gns_left_right_of_subalgebra_le calA calC calAC hclA hclC hclAC
    hA_le hC_le hρ hAC hfact hfdAC

/-- Weakened finite-dimensionality criterion (Remark after Corollary 9): if a reduced bilocal
realization has finite-dimensional tensor GNS space `ωA.GNS ⊗ ωC.GNS`, then the correlation admits
a finite-dimensional mixed bilocal realization (and hence all Corollary 9 models). -/
theorem finiteDimBilocalMixed_of_reduced_of_finiteDimensional_hilbertTensor_gns
    {p : X → Y → Z → A → B → C → ℝ} {D : Type w}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calB calC : StarSubalgebra ℂ D}
    (hclA : IsClosed (calA : Set D)) (hclB : IsClosed (calB : Set D))
    (hclC : IsClosed (calC : Set D))
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hreal : IsBilocalReducedRealization p calA calB calC EA EB EC ρ)
    (hfd : FiniteDimensional ℂ
      (HilbertTensor ℂ (subalgebraGNS calA hclA hρ) (subalgebraGNS calC hclC hρ))) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  have _ := hclA; have _ := hclC
  obtain ⟨hfdA, hfdC⟩ := finiteDimensional_left_right_of_hilbertTensor
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional calA calA.subtype ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace calA.subtype hρ)).gnsVector
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional calC calC.subtype ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace calC.subtype hρ)).gnsVector
    (norm_gnsVector_stateToPositiveLinearMap _ _)
    (norm_gnsVector_stateToPositiveLinearMap _ _) hfd
  exact reduced_to_finiteDimMixed_of_gns hclA hclB hclC hρ hreal hfdA hfdC

/-- Literal GNS-weakening remark (`bilocal_arxiv_v2.tex` lines 879–880) for a reduced bilocal
realization: if the GNS Hilbert space `ωAC.GNS` associated with the restriction of `ρ` to
`calAC = (StarAlgebra.adjoin ℂ (calA ∪ calC)).topologicalClosure` is finite-dimensional, then the
correlation admits a finite-dimensional mixed bilocal realization (and all Corollary 9 models). -/
theorem finiteDimBilocalMixed_of_reduced_of_finiteDimensional_gnsAC
    {p : X → Y → Z → A → B → C → ℝ} {D : Type w}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calB calC : StarSubalgebra ℂ D}
    (hclA : IsClosed (calA : Set D)) (hclB : IsClosed (calB : Set D))
    (hclC : IsClosed (calC : Set D))
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hreal : IsBilocalReducedRealization p calA calB calC EA EB EC ρ)
    (hfdAC : FiniteDimensional ℂ
      (subalgebraGNS (StarAlgebra.adjoin ℂ ((calA : Set D) ∪ calC)).topologicalClosure
        (StarSubalgebra.isClosed_topologicalClosure _) hρ)) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨_, _, hAC, _, _, _, _, hfact, _⟩ :=
    (isBilocalReducedRealization_iff p calA calB calC EA EB EC ρ).mp hreal
  obtain ⟨hfdA, hfdC⟩ := finiteDimensional_gns_left_right_of_finiteDimensional_gnsAC
    calA calC hclA hclC hρ hAC hfact hfdAC
  exact reduced_to_finiteDimMixed_of_gns hclA hclB hclC hρ hreal hfdA hfdC

private lemma commutingRealization_to_reduced {p : X → Y → Z → A → B → C → ℝ} {D : Type w}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calBA calBC calB calC : StarSubalgebra ℂ D}
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D}
    {ρ : WeakDual ℂ D} {hρ : ρ ∈ TauCeti.stateSpace D}
    (hreal : IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ) :
    IsBilocalReducedRealization p calA calB calC EA EB EC ρ := by
  obtain ⟨_, _, hAB, hBC, _, _, hAC, _, _, _, _, hEA, hEB, hEC, hcov, hp_eq⟩ :=
    (isBilocalCommutingRealization_iff p calA calBA calBC calB calC EA EB EC ρ hρ).mp hreal
  exact (isBilocalReducedRealization_iff p calA calB calC EA EB EC ρ).mpr
    ⟨hAB, hBC, hAC, hEA, hEB, hEC, hρ, fun a ha c hc ↦ by
      simpa [mul_one, one_mul] using hcov a ha 1 (one_mem calBA) 1 (one_mem calBC) c hc, hp_eq⟩

/-- Literal GNS-weakening remark (`bilocal_arxiv_v2.tex` lines 879–880) for a commuting-observables
bilocal realization: if `ωAC.GNS` is finite-dimensional, then the correlation admits a
finite-dimensional mixed bilocal realization (and hence all 11 Corollary 9 models). -/
theorem finiteDimBilocalMixed_of_commuting_of_finiteDimensional_gnsAC
    {p : X → Y → Z → A → B → C → ℝ} {D : Type w}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calBA calBC calB calC : StarSubalgebra ℂ D}
    (hclA : IsClosed (calA : Set D)) (hclB : IsClosed (calB : Set D))
    (hclC : IsClosed (calC : Set D))
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hreal : IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ)
    (hfdAC : FiniteDimensional ℂ
      (subalgebraGNS (StarAlgebra.adjoin ℂ ((calA : Set D) ∪ calC)).topologicalClosure
        (StarSubalgebra.isClosed_topologicalClosure _) hρ)) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  finiteDimBilocalMixed_of_reduced_of_finiteDimensional_gnsAC hclA hclB hclC hρ
    (commutingRealization_to_reduced hreal) hfdAC

/-- Conjunction of all eleven finite-dimensional and local-AC finite-dimensional bilocal
correlation predicates appearing in Corollary 9 (`cor:finite`). -/
def AllFiniteDimBilocalModels (p : X → Y → Z → A → B → C → ℝ) : Prop :=
  IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
    IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
    IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
    IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
    IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
    HasFiniteDimACBilocalTensor.{uX, uY, uZ, uA, uB, uC, w} p ∧
    HasFiniteDimACBilocalCommuting.{uX, uY, uZ, uA, uB, uC, w} p ∧
    HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p ∧
    HasFiniteDimACBilocalMixed.{uX, uY, uZ, uA, uB, uC, w} p ∧
    HasFiniteDimACBilocalRenouXu.{uX, uY, uZ, uA, uB, uC, w} p

/-- Equivalence characterization of `AllFiniteDimBilocalModels`. -/
theorem allFiniteDimBilocalModels_iff (p : X → Y → Z → A → B → C → ℝ) :
    AllFiniteDimBilocalModels.{uX, uY, uZ, uA, uB, uC, w} p ↔
      IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
      IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
      IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
      IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
      IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
      IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ∧
      HasFiniteDimACBilocalTensor.{uX, uY, uZ, uA, uB, uC, w} p ∧
      HasFiniteDimACBilocalCommuting.{uX, uY, uZ, uA, uB, uC, w} p ∧
      HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p ∧
      HasFiniteDimACBilocalMixed.{uX, uY, uZ, uA, uB, uC, w} p ∧
      HasFiniteDimACBilocalRenouXu.{uX, uY, uZ, uA, uB, uC, w} p :=
  Iff.rfl

/-- Any finite-dimensional mixed bilocal correlation belongs to all eleven Corollary 9 models. -/
theorem allFiniteDimBilocalModels_of_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    AllFiniteDimBilocalModels.{uX, uY, uZ, uA, uB, uC, w} p :=
  (allFiniteDimBilocalModels_iff p).mpr
    ⟨hp.to_tensor, hp.to_commuting, hp.to_commutingNorm, hp.to_reduced, hp, hp.to_renouXu,
      ((corollary_9_tfae p).out 5 7).mp hp,
      ((corollary_9_tfae p).out 5 8).mp hp,
      ((corollary_9_tfae p).out 5 9).mp hp,
      hp.to_hasFiniteDimAC,
      ((corollary_9_tfae p).out 5 11).mp hp⟩

/-- Full GNS-weakening conclusion for a reduced realization with finite-dimensional `ωA.GNS ⊗
ωC.GNS`: both `ωA.GNS` and `ωC.GNS` are finite-dimensional, and `p` belongs to all 11
Corollary 9 bilocal correlation models. -/
theorem finiteDimBilocalModels_of_reduced_of_finiteDimensional_hilbertTensor_gns
    {p : X → Y → Z → A → B → C → ℝ} {D : Type w}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calB calC : StarSubalgebra ℂ D}
    (hclA : IsClosed (calA : Set D)) (hclB : IsClosed (calB : Set D))
    (hclC : IsClosed (calC : Set D))
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hreal : IsBilocalReducedRealization p calA calB calC EA EB EC ρ)
    (hfd : FiniteDimensional ℂ
      (HilbertTensor ℂ (subalgebraGNS calA hclA hρ) (subalgebraGNS calC hclC hρ))) :
    (FiniteDimensional ℂ (subalgebraGNS calA hclA hρ) ∧
        FiniteDimensional ℂ (subalgebraGNS calC hclC hρ)) ∧
      AllFiniteDimBilocalModels.{uX, uY, uZ, uA, uB, uC, w} p := by
  have _ := hclA; have _ := hclC
  exact ⟨finiteDimensional_left_right_of_hilbertTensor
      (stateToPositiveLinearMap (TauCeti.pullbackFunctional calA calA.subtype ρ)
        (TauCeti.mapsTo_pullbackFunctional_stateSpace calA.subtype hρ)).gnsVector
      (stateToPositiveLinearMap (TauCeti.pullbackFunctional calC calC.subtype ρ)
        (TauCeti.mapsTo_pullbackFunctional_stateSpace calC.subtype hρ)).gnsVector
      (norm_gnsVector_stateToPositiveLinearMap _ _)
      (norm_gnsVector_stateToPositiveLinearMap _ _) hfd,
    allFiniteDimBilocalModels_of_mixed
      (finiteDimBilocalMixed_of_reduced_of_finiteDimensional_hilbertTensor_gns
        hclA hclB hclC hρ hreal hfd)⟩

/-- Full GNS-weakening conclusion for a reduced realization with finite-dimensional `ωAC.GNS`: both
`ωA.GNS` and `ωC.GNS` are finite-dimensional, and `p` belongs to all 11 Corollary 9 models. -/
theorem finiteDimBilocalModels_of_reduced_of_finiteDimensional_gnsAC
    {p : X → Y → Z → A → B → C → ℝ} {D : Type w}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calB calC : StarSubalgebra ℂ D}
    (hclA : IsClosed (calA : Set D)) (hclB : IsClosed (calB : Set D))
    (hclC : IsClosed (calC : Set D))
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hreal : IsBilocalReducedRealization p calA calB calC EA EB EC ρ)
    (hfdAC : FiniteDimensional ℂ
      (subalgebraGNS (StarAlgebra.adjoin ℂ ((calA : Set D) ∪ calC)).topologicalClosure
        (StarSubalgebra.isClosed_topologicalClosure _) hρ)) :
    (FiniteDimensional ℂ (subalgebraGNS calA hclA hρ) ∧
        FiniteDimensional ℂ (subalgebraGNS calC hclC hρ)) ∧
      AllFiniteDimBilocalModels.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨_, _, hAC, _, _, _, _, hfact, _⟩ :=
    (isBilocalReducedRealization_iff p calA calB calC EA EB EC ρ).mp hreal
  exact ⟨finiteDimensional_gns_left_right_of_finiteDimensional_gnsAC
      calA calC hclA hclC hρ hAC hfact hfdAC,
    allFiniteDimBilocalModels_of_mixed
      (finiteDimBilocalMixed_of_reduced_of_finiteDimensional_gnsAC hclA hclB hclC hρ hreal hfdAC)⟩

/-- Full GNS-weakening conclusion for a commuting-observables realization with finite-dimensional
`ωAC.GNS`: both `ωA.GNS` and `ωC.GNS` are finite-dimensional, and `p` belongs to all 11
Corollary 9 models. -/
theorem finiteDimBilocalModels_of_commuting_of_finiteDimensional_gnsAC
    {p : X → Y → Z → A → B → C → ℝ} {D : Type w}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {calA calBA calBC calB calC : StarSubalgebra ℂ D}
    (hclA : IsClosed (calA : Set D)) (hclB : IsClosed (calB : Set D))
    (hclC : IsClosed (calC : Set D))
    {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D}
    {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)
    (hreal : IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ)
    (hfdAC : FiniteDimensional ℂ
      (subalgebraGNS (StarAlgebra.adjoin ℂ ((calA : Set D) ∪ calC)).topologicalClosure
        (StarSubalgebra.isClosed_topologicalClosure _) hρ)) :
    (FiniteDimensional ℂ (subalgebraGNS calA hclA hρ) ∧
        FiniteDimensional ℂ (subalgebraGNS calC hclC hρ)) ∧
      AllFiniteDimBilocalModels.{uX, uY, uZ, uA, uB, uC, w} p :=
  finiteDimBilocalModels_of_reduced_of_finiteDimensional_gnsAC hclA hclB hclC hρ
    (commutingRealization_to_reduced hreal) hfdAC

end GNSWeakeningRemark

/-! ### 5. Instantiation on `twoQubitSwappingDist` -/

section TwoQubitSwappingCorollaryNine

/-- `twoQubitSwappingDist` belongs to the finite-dimensional commuting-observables bilocal model
at every universe level. -/
theorem isFiniteDimBilocalCommutingCorrelation_twoQubitSwappingDist.{w} :
    IsFiniteDimBilocalCommutingCorrelation.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist :=
  ((corollary_9_tfae.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist).out 1 2).mp
    isFiniteDimBilocalTensorCorrelation_twoQubitSwappingDist.{w}

/-- `twoQubitSwappingDist` belongs to the finite-dimensional norm-closed commuting-observables
bilocal model at every universe level. -/
theorem isFiniteDimBilocalCommutingNormCorrelation_twoQubitSwappingDist.{w} :
    IsFiniteDimBilocalCommutingNormCorrelation.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist :=
  ((corollary_9_tfae.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist).out 1 3).mp
    isFiniteDimBilocalTensorCorrelation_twoQubitSwappingDist.{w}

/-- `twoQubitSwappingDist` belongs to the finite-dimensional reduced bilocal model at every
universe level. -/
theorem isFiniteDimBilocalReducedCorrelation_twoQubitSwappingDist.{w} :
    IsFiniteDimBilocalReducedCorrelation.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist :=
  ((corollary_9_tfae.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist).out 1 4).mp
    isFiniteDimBilocalTensorCorrelation_twoQubitSwappingDist.{w}

/-- `twoQubitSwappingDist` belongs to the finite-dimensional mixed bilocal model at every
universe level. -/
theorem isFiniteDimBilocalMixedCorrelation_twoQubitSwappingDist.{w} :
    IsFiniteDimBilocalMixedCorrelation.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist :=
  ((corollary_9_tfae.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist).out 1 5).mp
    isFiniteDimBilocalTensorCorrelation_twoQubitSwappingDist.{w}

/-- `twoQubitSwappingDist` belongs to the finite-dimensional Renou–Xu commuting-projections model
at every universe level. -/
theorem isFiniteDimBilocalRenouXuCorrelation_twoQubitSwappingDist.{w} :
    IsFiniteDimBilocalRenouXuCorrelation.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist :=
  ((corollary_9_tfae.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist).out 1 6).mp
    isFiniteDimBilocalTensorCorrelation_twoQubitSwappingDist.{w}

/-- `twoQubitSwappingDist` belongs to the local-AC finite-dimensional reduced bilocal model at every
universe level. -/
theorem hasFiniteDimACBilocalReduced_twoQubitSwappingDist.{w} :
    HasFiniteDimACBilocalReduced.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist :=
  ((corollary_9_tfae.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist).out 1 9).mp
    isFiniteDimBilocalTensorCorrelation_twoQubitSwappingDist.{w}

end TwoQubitSwappingCorollaryNine

end Papers.arxiv_2212_11299
