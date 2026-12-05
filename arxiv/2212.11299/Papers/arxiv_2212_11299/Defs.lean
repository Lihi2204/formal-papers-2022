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

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.VonNeumannAlgebra.TensorProduct.Basic
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Bipartite and Bilocal Quantum Correlation Models and Operator Trace Bridges

This module formalizes the operator-algebraic, spatial, mixed, and finite-dimensional models of
bipartite and bilocal quantum correlations, together with POVM, state-to-GNS, infinite-dimensional
density operator, Hilbert tensor trace, and finite-dimensional `LinearMap.trace` bridges under
standard Lean axioms.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. II.B & Sec. III.A–III.D
  (lines 190–568):
  - Sec. II.B (lines 190–235): `IsPOVM`, `IsSubalgebraPOVM`, `stateToPositiveLinearMap`,
    `IsDensityOperator`, `densityState`, `isDensityOperator_mapL`, `operatorTrace_mapL_mul_mapL`,
    `spatialVNAlgTensor`.
  - Sec. III.A (Definitions 1–3 & GNS equivalence, lines 247–326):
    `IsBipartiteTensorCorrelation`, `IsBipartiteCommutingSpatialCorrelation`,
    `IsBipartiteCommutingAlgebraicCorrelation`,
    `isBipartiteCommutingSpatialCorrelation_iff_algebraic`.
  - Sec. III.B–III.D (Definitions 4–5 & Corollaries 6–9, lines 343–568):
    `threePartyTensorOp`, `IsBilocalTensorCorrelation`, `IsBilocalCommutingNormCorrelation`,
    `IsBilocalCommutingCorrelation`, `IsBilocalReducedCorrelation`, `IsBilocalMixedCorrelation`,
    `IsBilocalRenouXuCorrelation`, finite-dimensional model predicates, and local Alice/Charlie
    finite-dimensional generated-$C^*$-subalgebra predicates.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set Filter WeakDual TopologicalSpace CStarAlgebra InnerProductSpace
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace Topology

/-! ### 1. POVMs, Subalgebra POVMs, and State-to-GNS Bridges -/

section POVMs

/-- A finite-outcome POVM in a unital $C^*$-algebra `D`: `0 ≤ E a` and `∑ a, E a = 1`. -/
def IsPOVM {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*} [Fintype α] (E : α → D) :
  Prop := (∀ a : α, 0 ≤ E a) ∧ ∑ a : α, E a = 1

/-- Definitional characterization of `IsPOVM`. -/
theorem isPOVM_def {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*} [Fintype α] (E : α →
  D) : IsPOVM E = ((∀ a : α, 0 ≤ E a) ∧ ∑ a : α, E a = 1) := by unfold IsPOVM; rfl

/-- Pointwise characterization of `IsPOVM`. -/
@[simp] theorem isPOVM_iff {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*} [Fintype α]
  (E : α → D) : IsPOVM E ↔ (∀ a : α, 0 ≤ E a) ∧ ∑ a : α, E a = 1 := (isPOVM_def E).to_iff

/-- Every element of a POVM is positive (`0 ≤ E a`). -/
theorem IsPOVM.nonneg {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*} [Fintype α] {E : α
  → D} (hE : IsPOVM E) (a : α) : 0 ≤ E a := ((isPOVM_iff E).mp hE).1 a

/-- A POVM sums to the unit `1`. -/
theorem IsPOVM.sum_eq_one {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*} [Fintype α] {E
  : α → D} (hE : IsPOVM E) : ∑ a : α, E a = 1 := ((isPOVM_iff E).mp hE).2

section OrderProps

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  {α : Type*} [Fintype α]

/-- Every element of a POVM satisfies `E a ≤ 1`. -/
theorem IsPOVM.le_one {E : α → D} (hE : IsPOVM E) (a : α) : E a ≤ 1 := by
  classical
  rw [← hE.sum_eq_one]; exact Finset.single_le_sum (fun b _ ↦ hE.nonneg b) (Finset.mem_univ a)

/-- Every element of a POVM has norm at most `1`. -/
theorem IsPOVM.norm_le_one {E : α → D} (hE : IsPOVM E) (a : α) : ‖E a‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg (E a) (hE.nonneg a)).mpr (hE.le_one a)

/-- Every element of a POVM is self-adjoint. -/
theorem IsPOVM.isSelfAdjoint {E : α → D} (hE : IsPOVM E) (a : α) : IsSelfAdjoint (E a) :=
  IsSelfAdjoint.of_nonneg (hE.nonneg a)

/-- Pushing a POVM forward along a unital $*$-homomorphism yields a POVM. -/
theorem IsPOVM.map_starAlgHom {E' : Type*} [CStarAlgebra E'] [PartialOrder E']
    [StarOrderedRing E'] (f : D →⋆ₐ[ℂ] E') {P : α → D} (hP : IsPOVM P) :
    IsPOVM (fun a ↦ f (P a)) := (isPOVM_iff _).mpr
  ⟨fun a ↦ map_nonneg f (hP.nonneg a), by rw [← map_sum, hP.sum_eq_one, map_one]⟩

end OrderProps

/-- Pushing a POVM forward along a unital positive linear map yields a POVM. -/
theorem IsPOVM.map_positive {D F E' : Type*} [CStarAlgebra D] [PartialOrder D] [CStarAlgebra E']
    [PartialOrder E'] [FunLike F D E'] [AddMonoidHomClass F D E'] [OrderHomClass F D E']
    {α : Type*} [Fintype α] (f : F) (hf1 : f 1 = 1) {P : α → D} (hP : IsPOVM P) :
    IsPOVM (fun a ↦ f (P a)) :=
  (isPOVM_iff _).mpr ⟨fun a ↦ map_nonneg f (hP.nonneg a), by rw [← map_sum, hP.sum_eq_one, hf1]⟩

/-- A POVM `E : α → D` supported in a subset `S : Set D` (such as a $C^*$-subalgebra). -/
def IsSubalgebraPOVM {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*} [Fintype α] (S :
  Set D) (E : α → D) : Prop := IsPOVM E ∧ ∀ a : α, E a ∈ S

/-- Definitional characterization of `IsSubalgebraPOVM`. -/
theorem isSubalgebraPOVM_def {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*} [Fintype α]
  (S : Set D) (E : α → D) : IsSubalgebraPOVM S E = (IsPOVM E ∧ ∀ a : α, E a ∈ S) := by
  unfold IsSubalgebraPOVM; rfl

/-- Pointwise characterization of `IsSubalgebraPOVM`. -/
@[simp] theorem isSubalgebraPOVM_iff {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*}
  [Fintype α] (S : Set D) (E : α → D) : IsSubalgebraPOVM S E ↔ IsPOVM E ∧ ∀ a : α, E a ∈ S :=
  (isSubalgebraPOVM_def S E).to_iff

/-- Extract the underlying `IsPOVM` from `IsSubalgebraPOVM`. -/
theorem IsSubalgebraPOVM.isPOVM {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*} [Fintype
  α] {S : Set D} {E : α → D} (hE : IsSubalgebraPOVM S E) : IsPOVM E := ((isSubalgebraPOVM_iff S
  E).mp hE).1

/-- Extract the subalgebra membership property from `IsSubalgebraPOVM`. -/
theorem IsSubalgebraPOVM.mem {D : Type*} [CStarAlgebra D] [PartialOrder D] {α : Type*} [Fintype α]
  {S : Set D} {E : α → D} (hE : IsSubalgebraPOVM S E) (a : α) : E a ∈ S := ((isSubalgebraPOVM_iff
  S E).mp hE).2 a

/-- Restricting a subalgebra POVM into the closed $C^*$-subalgebra `S : StarSubalgebra ℂ D`. -/
theorem isPOVM_subtype_of_isSubalgebraPOVM {D : Type*} [CStarAlgebra D] [PartialOrder D]
  [StarOrderedRing D] {α : Type*} [Fintype α] (S : StarSubalgebra ℂ D) [IsClosed (S : Set D)] {E :
  α → D} (hE : IsSubalgebraPOVM (S : Set D) E) [PartialOrder S] [StarOrderedRing S] : IsPOVM (fun
  a ↦ (⟨E a, hE.mem a⟩ : S)) := by
  rw [isPOVM_iff]; refine ⟨fun a ↦ ?_, Subtype.ext <| by simpa using hE.isPOVM.sum_eq_one⟩
  rw [← NonUnitalStarAlgHom.map_le_map_iff S.subtype Subtype.coe_injective]
  simpa using hE.isPOVM.nonneg a

/-- The norm-closed unital $*$-subalgebra generated by a family of POVMs `E : ι → κ → D`. -/
def povmCStarSubalgebra {D ι κ : Type*} [CStarAlgebra D] (E : ι → κ → D) : StarSubalgebra ℂ D :=
  (StarAlgebra.adjoin ℂ {u : D | ∃ x a, u = E x a}).topologicalClosure

/-- Definitional characterization of `povmCStarSubalgebra`. -/
theorem povmCStarSubalgebra_def {D ι κ : Type*} [CStarAlgebra D] (E : ι → κ → D) :
    povmCStarSubalgebra E =
      (StarAlgebra.adjoin ℂ {u : D | ∃ x a, u = E x a}).topologicalClosure := by
  unfold povmCStarSubalgebra; rfl

/-- Topological closedness of `povmCStarSubalgebra E`. -/
theorem isClosed_povmCStarSubalgebra {D ι κ : Type*} [CStarAlgebra D] (E : ι → κ → D) : IsClosed
  (povmCStarSubalgebra E : Set D) := StarSubalgebra.isClosed_topologicalClosure _

/-- Every POVM element `E x a` lies in `povmCStarSubalgebra E`. -/
@[simp] theorem mem_povmCStarSubalgebra {D ι κ : Type*} [CStarAlgebra D] (E : ι → κ → D) (x : ι)
  (a : κ) : E x a ∈ povmCStarSubalgebra E := StarSubalgebra.le_topologicalClosure _
  (StarAlgebra.subset_adjoin ℂ _ ⟨x, a, rfl⟩)

private lemma starAlgHom_continuous {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂]
    (π : D₁ →⋆ₐ[ℂ] D₂) : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun a ↦ by
  simpa [one_mul] using NonUnitalStarAlgHom.norm_apply_le π a

private lemma mem_vnAdjoin_of_mem_topologicalClosure {D : Type*} [CStarAlgebra D] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : D →⋆ₐ[ℂ] (H →L[ℂ] H))
    (s : Set D) {x : D} (hx : x ∈ (StarAlgebra.adjoin ℂ s).topologicalClosure) :
    π x ∈ VonNeumannAlgebra.adjoin (π '' s) := by
  let M : StarSubalgebra ℂ D := (VonNeumannAlgebra.adjoin (π '' s)).toStarSubalgebra.comap π
  have hM : IsClosed (M : Set D) := (VonNeumannAlgebra.isClosed _).preimage
    (starAlgHom_continuous π)
  have hle : StarAlgebra.adjoin ℂ s ≤ M := StarAlgebra.adjoin_le_iff.mpr fun _ hw ↦
    VonNeumannAlgebra.subset_adjoin _ (Set.mem_image_of_mem π hw)
  exact StarSubalgebra.topologicalClosure_minimal hle hM hx

private lemma commute_topologicalClosure_left {D : Type*} [CStarAlgebra D] {s : Set D} {u : D} (hu
  : ∀ w ∈ s, Commute u w ∧ Commute (star u) w) : ∀ b ∈ (StarAlgebra.adjoin ℂ
  s).topologicalClosure, Commute u b := by
  have hle : StarAlgebra.adjoin ℂ s ≤ StarSubalgebra.centralizer ℂ ({u} : Set D) := by
    rw [StarAlgebra.adjoin_le_iff]; rintro w hw v (hv | hv)
    · rw [Set.mem_singleton_iff.mp hv]; exact (hu w hw).1.eq
    · rw [← star_star v, Set.mem_singleton_iff.mp hv]; exact (hu w hw).2.eq
  exact fun b hb ↦ StarSubalgebra.topologicalClosure_minimal hle (Set.isClosed_centralizer _)
    hb u (Or.inl rfl)

end POVMs

section StateGNS

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

/-- Canonical positive linear map `D →ₚ[ℂ] ℂ` associated to a state `ρ ∈ TauCeti.stateSpace D`. -/
def stateToPositiveLinearMap (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D) : D →ₚ[ℂ] ℂ :=
  TauCeti.stateToPositiveLinearMap ρ hρ

/-- Definitional characterization of `stateToPositiveLinearMap`. -/
theorem stateToPositiveLinearMap_def (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D) :
    stateToPositiveLinearMap ρ hρ = TauCeti.stateToPositiveLinearMap ρ hρ := by
  unfold stateToPositiveLinearMap; rfl

/-- Evaluating `stateToPositiveLinearMap ρ hρ` at `x : D` equals `ρ x`. -/
@[simp] theorem stateToPositiveLinearMap_apply (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D)
  (x : D) : stateToPositiveLinearMap ρ hρ x = ρ x := by
  rw [stateToPositiveLinearMap_def, TauCeti.stateToPositiveLinearMap_apply]

/-- The GNS cyclic vector `gnsVector` of a state `ρ ∈ TauCeti.stateSpace D` has norm `1`. -/
@[simp] theorem norm_gnsVector_stateToPositiveLinearMap (ρ : WeakDual ℂ D) (hρ : ρ ∈
  TauCeti.stateSpace D) : ‖(stateToPositiveLinearMap ρ hρ).gnsVector‖ = 1 :=
  (stateToPositiveLinearMap ρ hρ).norm_gnsVector (TauCeti.map_one_of_mem_stateSpace hρ)

/-- Vector-state expectation formula in the GNS representation: `⟪Ω, π_ρ(x) Ω⟫_ℂ = ρ x`. -/
theorem inner_gnsVector_gnsStarAlgHom (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D)
  (x : D) : ⟪(stateToPositiveLinearMap ρ hρ).gnsVector, (stateToPositiveLinearMap ρ
  hρ).gnsStarAlgHom x (stateToPositiveLinearMap ρ hρ).gnsVector⟫_ℂ = ρ x := by
  let ω := stateToPositiveLinearMap ρ hρ; calc ⟪ω.gnsVector, ω.gnsStarAlgHom x ω.gnsVector⟫_ℂ
    _ = ⟪ω.gnsVector, (ω.toPreGNS x : ω.GNS)⟫_ℂ := by simp [ω]
    _ = ω x := ω.inner_gnsVector_coe x
    _ = ρ x := stateToPositiveLinearMap_apply ρ hρ x

end StateGNS

/-! ### 2. Density Operators, Traces on Hilbert Tensor Products, and Three-Party Action -/

section DensityOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A density operator `ρ : H →L[ℂ] H`: `0 ≤ ρ`, `ρ.nuclearENorm < ∞`, trace `1`. -/
def IsDensityOperator (ρ : H →L[ℂ] H) : Prop := 0 ≤ ρ ∧ ρ.nuclearENorm < ∞ ∧ ρ.operatorTrace = 1

/-- Definitional characterization of `IsDensityOperator`. -/
theorem isDensityOperator_def (ρ : H →L[ℂ] H) :
    IsDensityOperator ρ = (0 ≤ ρ ∧ ρ.nuclearENorm < ∞ ∧ ρ.operatorTrace = 1) := by
  unfold IsDensityOperator; rfl

/-- Equivalence characterization of `IsDensityOperator`. -/
@[simp] theorem isDensityOperator_iff (ρ : H →L[ℂ] H) :
  IsDensityOperator ρ ↔ 0 ≤ ρ ∧ ρ.nuclearENorm < ∞ ∧ ρ.operatorTrace = 1 :=
  (isDensityOperator_def ρ).to_iff

/-- Positivity of a density operator. -/
theorem IsDensityOperator.nonneg {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) : 0 ≤ ρ :=
  ((isDensityOperator_iff ρ).mp hρ).1

/-- Finiteness of the nuclear/trace-class gauge of a density operator. -/
theorem IsDensityOperator.nuclearENorm_lt_top {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
  ρ.nuclearENorm < ∞ := ((isDensityOperator_iff ρ).mp hρ).2.1

/-- Trace normalization of a density operator. -/
theorem IsDensityOperator.operatorTrace_eq_one {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
  ρ.operatorTrace = 1 := ((isDensityOperator_iff ρ).mp hρ).2.2

/-- Self-adjointness of a density operator. -/
theorem IsDensityOperator.isSelfAdjoint {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) : IsSelfAdjoint
  ρ := IsSelfAdjoint.of_nonneg hρ.nonneg

private lemma mem_traceClass_of_nuclearENorm_lt_top {T : H →L[ℂ] H} (hT : T.nuclearENorm < ∞) : T
  ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

/-- Trace-class ideal membership of a density operator. -/
theorem IsDensityOperator.mem_traceClass {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) : ρ ∈
  ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  mem_traceClass_of_nuclearENorm_lt_top hρ.nuclearENorm_lt_top

/-- A rank-one projector `|ψ⟩⟨ψ|` for a unit vector `ψ : H` is a density operator. -/
theorem isDensityOperator_rankOne {ψ : H} (hψ : ‖ψ‖ = 1) : IsDensityOperator
  (InnerProductSpace.rankOne ℂ ψ ψ) := by
  refine (isDensityOperator_iff _).mpr ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (InnerProductSpace.isPositive_rankOne_self ψ), ?_, ?_⟩
  · rw [ContinuousLinearMap.nuclearENorm_rankOne, ← ofReal_norm, hψ, ENNReal.ofReal_one, mul_one]
    exact ENNReal.one_lt_top
  · rw [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hψ]; simp

/-- Trace evaluation `Tr((|ψ⟩⟨ψ|) * T) = ⟪ψ, T ψ⟫_ℂ`. -/
@[simp] theorem operatorTrace_rankOne_mul {ψ : H} (T : H →L[ℂ] H) : ((InnerProductSpace.rankOne ℂ
  ψ ψ) * T).operatorTrace = ⟪ψ, T ψ⟫_ℂ := by
  change ((InnerProductSpace.rankOne ℂ ψ ψ) ∘L T).operatorTrace = ⟪ψ, T ψ⟫_ℂ
  rw [InnerProductSpace.rankOne_comp, ContinuousLinearMap.operatorTrace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace H] in
private lemma nonneg_inner_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) : 0 ≤ ⟪x, T x⟫_ℂ := by
  have hp := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT) x
  have hconj : ⟪x, T x⟫_ℂ = star ⟪T x, x⟫_ℂ := (inner_conj_symm _ _).symm
  rw [hconj, ← hp.1, Complex.star_def, Complex.conj_ofReal, Complex.nonneg_iff]
  exact ⟨by simpa using hp.2, (Complex.ofReal_im _).symm⟩

private lemma isHilbertSchmidt_sqrt_of_nonneg_of_nuclearENorm_lt_top {ρ : H →L[ℂ] H} (hρ0 : 0 ≤ ρ)
  (hρfin : ρ.nuclearENorm < ∞) : (CFC.sqrt ρ).IsHilbertSchmidt := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  refine (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass
    (mem_traceClass_of_nuclearENorm_lt_top hρfin) b).congr fun i ↦ ?_
  have hadj := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ)).adjoint_eq
  calc ‖⟪b i, ρ (b i)⟫_ℂ‖
    _ = (⟪b i, ρ (b i)⟫_ℂ).re :=
      congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (nonneg_inner_of_nonneg hρ0 (b i))).symm
    _ = (⟪b i, (CFC.sqrt ρ * CFC.sqrt ρ) (b i)⟫_ℂ).re := by rw [CFC.sqrt_mul_sqrt_self ρ hρ0]
    _ = (⟪ContinuousLinearMap.adjoint (CFC.sqrt ρ) (b i), CFC.sqrt ρ (b i)⟫_ℂ).re := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    _ = ‖CFC.sqrt ρ (b i)‖ ^ 2 := by rw [hadj, inner_self_eq_norm_sq_to_K]; norm_cast

/-- The positive continuous linear functional `T ↦ Tr(ρ T)` on `H →L[ℂ] H`. -/
def densityState (ρ : H →L[ℂ] H) (hρ : IsDensityOperator ρ) : WeakDual ℂ (H →L[ℂ] H) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous {
    toFun T := (ρ * T).operatorTrace
    map_add' S T := by
      rw [mul_add]; exact ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
          hρ.nuclearENorm_lt_top S)
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
          hρ.nuclearENorm_lt_top T)
    map_smul' c T := by simp [ContinuousLinearMap.mul_def] }
    ρ.nuclearENorm.toReal fun T ↦ by
      have htr := ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
          hρ.nuclearENorm_lt_top T)
      have hnuc : (ρ ∘L T).nuclearENorm ≤ ρ.nuclearENorm * ‖T‖ₑ := by
        have h := ContinuousLinearMap.nuclearENorm_comp_comp_le (1 : H →L[ℂ] H) ρ T
        have h1 : ‖(1 : H →L[ℂ] H)‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ContinuousLinearMap.one_def]
          exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
        rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h
        exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left bot_le h1) bot_le)
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hρ.nuclearENorm_lt_top.ne eNorm_ne_top) hnuc
      rw [ENNReal.toReal_mul, ← ofReal_norm T, ENNReal.toReal_ofReal (norm_nonneg T)] at h1
      exact htr.trans h1

/-- Definitional characterization of `densityState`. -/
theorem densityState_def (ρ : H →L[ℂ] H) (hρ : IsDensityOperator ρ) :
    (densityState ρ hρ : (H →L[ℂ] H) → ℂ) = fun T ↦ (ρ * T).operatorTrace := by
  unfold densityState; rfl

/-- Evaluation of `densityState ρ hρ` at `T : H →L[ℂ] H` is `(ρ * T).operatorTrace`. -/
@[simp] theorem densityState_apply (ρ : H →L[ℂ] H) (hρ : IsDensityOperator ρ) (T : H →L[ℂ] H) :
  densityState ρ hρ T = (ρ * T).operatorTrace := congrFun (densityState_def ρ hρ) T

/-- Every density operator `ρ` induces a state in `TauCeti.stateSpace (H →L[ℂ] H)`. -/
theorem densityState_mem_stateSpace (ρ : H →L[ℂ] H) (hρ : IsDensityOperator ρ) : densityState ρ hρ
  ∈ TauCeti.stateSpace (H →L[ℂ] H) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun T hT ↦ ?_, by simp [hρ.operatorTrace_eq_one]⟩
  rw [densityState_apply]; let s : H →L[ℂ] H := CFC.sqrt ρ
  have hs := isHilbertSchmidt_sqrt_of_nonneg_of_nuclearENorm_lt_top
    hρ.nonneg hρ.nuclearENorm_lt_top
  have hsT_comm : (ρ * T).operatorTrace = (s * T * s).operatorTrace := by
    rw [← CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, mul_assoc]
    exact hs.operatorTrace_comp_comm (hs.comp_right T)
  have hsts_nonneg : 0 ≤ s * T * s :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ)).conjugate_nonneg hT
  have hsts_mem : s * T * s ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    hs.comp_mem_traceClass (hs.comp_left T)
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [hsT_comm,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hsts_mem b]
  have hterm (i : ι) : 0 ≤ ⟪b i, (s * T * s) (b i)⟫_ℂ := nonneg_inner_of_nonneg hsts_nonneg (b i)
  have hsumm : Summable fun i ↦ ⟪b i, (s * T * s) (b i)⟫_ℂ :=
    .of_norm (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hsts_mem b)
  have hre : (∑' i, ⟪b i, (s * T * s) (b i)⟫_ℂ) =
      ((∑' i, (⟪b i, (s * T * s) (b i)⟫_ℂ).re : ℝ) : ℂ) := by
    change _ = Complex.ofRealCLM (∑' i, Complex.reCLM ⟪b i, (s * T * s) (b i)⟫_ℂ)
    rw [Complex.ofRealCLM.map_tsum (Complex.reCLM.summable hsumm)]
    exact tsum_congr fun i ↦ Complex.ext rfl (Complex.nonneg_iff.mp (hterm i)).2.symm
  rw [hre, Complex.nonneg_iff]
  exact ⟨tsum_nonneg fun i ↦ (Complex.nonneg_iff.mp (hterm i)).1, by simp⟩

end DensityOperators

section TensorDensityAndTrace

private lemma clm_apply_eq_zero_of_hilbertBasis {ι E F : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (b : HilbertBasis ι ℂ E) (f : E
  →L[ℂ] F) (hf : ∀ i, f (b i) = 0) (x : E) : f x = 0 := by
  have hker : Submodule.span ℂ (Set.range b) ≤ LinearMap.ker (f : E →ₗ[ℂ] F) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact LinearMap.mem_ker.mpr (hf i)
  have hcl := Submodule.topologicalClosure_minimal _ hker f.isClosed_ker
  rw [b.dense_span] at hcl; exact LinearMap.mem_ker.mp (hcl (Submodule.mem_top (x := x)))

private noncomputable def tensorHilbertBasis {ι₁ ι₂ H₁ H₂ : Type*} [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (b₁ : HilbertBasis ι₁
  ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) : HilbertBasis (ι₁ × ι₂) ℂ (HilbertTensor ℂ H₁ H₂) := by
  classical
  refine HilbertBasis.mkOfOrthogonalEqBot
    (v := fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul ℂ (b₁ p.1) (b₂ p.2)) ?_ ?_
  · rw [orthonormal_iff_ite]; intro p q
    rw [HilbertTensor.inner_tmul, orthonormal_iff_ite.mp b₁.orthonormal p.1 q.1,
      orthonormal_iff_ite.mp b₂.orthonormal p.2 q.2]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]
  · refine le_antisymm ?_ bot_le; intro u hu; rw [Submodule.mem_bot]
    have hbasis (i : ι₁) (j : ι₂) : ⟪u, HilbertTensor.tmul ℂ (b₁ i) (b₂ j)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    have h1 (i : ι₁) (y : H₂) : ⟪u, HilbertTensor.tmul ℂ (b₁ i) y⟫_ℂ = 0 := by
      simpa using clm_apply_eq_zero_of_hilbertBasis b₂
        ((innerSL ℂ u).comp (HilbertTensor.tmulRight ℂ (b₁ i)))
        (fun j ↦ by simpa using hbasis i j) y
    refine HilbertTensor.ext_inner_tmul_right fun x y ↦ ?_; rw [inner_zero_left]
    simpa using clm_apply_eq_zero_of_hilbertBasis b₁
      ((innerSL ℂ u).comp (HilbertTensor.tmulLeft ℂ y)) (fun i ↦ by simpa using h1 i y) x

private lemma tensorHilbertBasis_apply {ι₁ ι₂ H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (p : ι₁ × ι₂) :
    tensorHilbertBasis b₁ b₂ p = HilbertTensor.tmul ℂ (b₁ p.1) (b₂ p.2) := by
  simp [tensorHilbertBasis]

private lemma isHilbertSchmidt_mapL {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ
  H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {S₁ :
  H₁ →L[ℂ] H₁} {S₂ : H₂ →L[ℂ] H₂} (hS₁ : S₁.IsHilbertSchmidt) (hS₂ : S₂.IsHilbertSchmidt) :
  (HilbertTensor.mapL S₁ S₂).IsHilbertSchmidt := by
  obtain ⟨ι₁, b₁, _⟩ := exists_hilbertBasis ℂ H₁; obtain ⟨ι₂, b₂, _⟩ := exists_hilbertBasis ℂ H₂
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _
      (tensorHilbertBasis b₁ b₂), ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  refine ((hS₁.summable_norm_sq_apply b₁).mul_of_nonneg (hS₂.summable_norm_sq_apply b₂)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)).congr fun p ↦ ?_
  rw [tensorHilbertBasis_apply, HilbertTensor.mapL_tmul, HilbertTensor.norm_tmul, mul_pow]

/-- Positivity of `HilbertTensor.mapL A B` whenever `0 ≤ A` and `0 ≤ B`. -/
theorem mapL_nonneg {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {A : H₁
  →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ HilbertTensor.mapL A B := by
  have hsq₁ : star (CFC.sqrt A) * CFC.sqrt A = A := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq, CFC.sqrt_mul_sqrt_self A hA]
  have hsq₂ : star (CFC.sqrt B) * CFC.sqrt B = B := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)).star_eq, CFC.sqrt_mul_sqrt_self B hB]
  rw [← hsq₁, ← hsq₂, HilbertTensor.mapL_mul, ← HilbertTensor.star_mapL]
  exact star_mul_self_nonneg _

/-- The completed tensor product `HilbertTensor.mapL σ₁ σ₂` of two density operators is a density
operator on `HilbertTensor ℂ H₁ H₂`. -/
theorem isDensityOperator_mapL {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {σ₁ : H₁
  →L[ℂ] H₁} {σ₂ : H₂ →L[ℂ] H₂} (hσ₁ : IsDensityOperator σ₁) (hσ₂ : IsDensityOperator σ₂) :
  IsDensityOperator (HilbertTensor.mapL σ₁ σ₂) := by
  have hs := isHilbertSchmidt_mapL
    (isHilbertSchmidt_sqrt_of_nonneg_of_nuclearENorm_lt_top hσ₁.nonneg hσ₁.nuclearENorm_lt_top)
    (isHilbertSchmidt_sqrt_of_nonneg_of_nuclearENorm_lt_top hσ₂.nonneg hσ₂.nuclearENorm_lt_top)
  have hmul : HilbertTensor.mapL (CFC.sqrt σ₁) (CFC.sqrt σ₂) ∘L
      HilbertTensor.mapL (CFC.sqrt σ₁) (CFC.sqrt σ₂) = HilbertTensor.mapL σ₁ σ₂ := by
    rw [← HilbertTensor.mapL_comp, ← ContinuousLinearMap.mul_def,
      CFC.sqrt_mul_sqrt_self σ₁ hσ₁.nonneg, ← ContinuousLinearMap.mul_def,
      CFC.sqrt_mul_sqrt_self σ₂ hσ₂.nonneg]
  have hfin : (HilbertTensor.mapL σ₁ σ₂).nuclearENorm < ∞ := by
    rw [← hmul]; exact hs.nuclearENorm_comp_lt_top hs
  refine (isDensityOperator_iff _).mpr ⟨mapL_nonneg hσ₁.nonneg hσ₂.nonneg, hfin, ?_⟩
  obtain ⟨ι₁, b₁, _⟩ := exists_hilbertBasis ℂ H₁; obtain ⟨ι₂, b₂, _⟩ := exists_hilbertBasis ℂ H₂
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (mem_traceClass_of_nuclearENorm_lt_top hfin) (tensorHilbertBasis b₁ b₂)]
  have htsum := tsum_mul_tsum_of_summable_norm
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hσ₁.mem_traceClass b₁)
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hσ₂.mem_traceClass b₂)
  rw [ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      hσ₁.mem_traceClass b₁,
    ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      hσ₂.mem_traceClass b₂,
    hσ₁.operatorTrace_eq_one, hσ₂.operatorTrace_eq_one, mul_one] at htsum
  rw [htsum]; exact tsum_congr fun p ↦ by
    rw [tensorHilbertBasis_apply, HilbertTensor.mapL_tmul, HilbertTensor.inner_tmul]

/-- Trace factorization `Tr((σ₁ ⊗ σ₂) * (A ⊗ B)) = Tr(σ₁ * A) * Tr(σ₂ * B)`. -/
theorem operatorTrace_mapL_mul_mapL {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ
  H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {σ₁ :
  H₁ →L[ℂ] H₁} {σ₂ : H₂ →L[ℂ] H₂} (hσ₁ : IsDensityOperator σ₁) (hσ₂ : IsDensityOperator σ₂) (A :
  H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) : ((HilbertTensor.mapL σ₁ σ₂) * HilbertTensor.mapL A
  B).operatorTrace = (σ₁ * A).operatorTrace * (σ₂ * B).operatorTrace := by
  have hmem := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
    (isDensityOperator_mapL hσ₁ hσ₂).nuclearENorm_lt_top (HilbertTensor.mapL A B)
  have hmem₁ := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
    hσ₁.nuclearENorm_lt_top A
  have hmem₂ := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
    hσ₂.nuclearENorm_lt_top B
  rw [← ContinuousLinearMap.mul_def] at hmem hmem₁ hmem₂
  obtain ⟨ι₁, b₁, _⟩ := exists_hilbertBasis ℂ H₁; obtain ⟨ι₂, b₂, _⟩ := exists_hilbertBasis ℂ H₂
  have htsum := tsum_mul_tsum_of_summable_norm
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hmem₁ b₁)
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hmem₂ b₂)
  rw [ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem₁ b₁,
    ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem₂ b₂] at htsum
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      hmem (tensorHilbertBasis b₁ b₂), htsum]; refine tsum_congr fun p ↦ ?_
  rw [tensorHilbertBasis_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, HilbertTensor.inner_tmul]; rfl

/-- Concrete spatial von Neumann tensor product of two $C^*$-subalgebras. -/
def spatialVNAlgTensor {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (A₁ :
  StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) (A₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) : VonNeumannAlgebra
  (HilbertTensor ℂ H₁ H₂) := (VonNeumannAlgebra.adjoin (A₁ : Set (H₁ →L[ℂ] H₁))).tensor
  (VonNeumannAlgebra.adjoin (A₂ : Set (H₂ →L[ℂ] H₂)))

/-- Definitional characterization of `spatialVNAlgTensor`. -/
theorem spatialVNAlgTensor_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (A₁ :
  StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) (A₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) : spatialVNAlgTensor A₁ A₂
  = (VonNeumannAlgebra.adjoin (A₁ : Set (H₁ →L[ℂ] H₁))).tensor (VonNeumannAlgebra.adjoin (A₂ : Set
  (H₂ →L[ℂ] H₂))) := by unfold spatialVNAlgTensor; rfl

/-- `spatialVNAlgTensor A₁ A₂` equals the von Neumann algebra generated by `mapL a b`. -/
theorem spatialVNAlgTensor_eq_adjoin_mapL {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
  [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] (A₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) (A₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) :
  spatialVNAlgTensor A₁ A₂ = VonNeumannAlgebra.adjoin {T | ∃ a ∈ A₁, ∃ b ∈ A₂, HilbertTensor.mapL
  a b = T} := by
  rw [spatialVNAlgTensor_def]
  exact (VonNeumannAlgebra.adjoin_mapL_eq_tensor_adjoin (one_mem A₁) (one_mem A₂)
    (StarMemClass.star_coe_eq A₁).subset (StarMemClass.star_coe_eq A₂).subset).symm

end TensorDensityAndTrace

section ThreePartyAction

variable {H_A H_BA H_BC H_C : Type*}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
  [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
  [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
  [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]

/-- Canonical isometric reassociator
`(H_A ⊗ H_BA) ⊗ (H_BC ⊗ H_C) ≃ₗᵢ[ℂ] H_A ⊗ ((H_BA ⊗ H_BC) ⊗ H_C)`. -/
def threePartyReassoc : HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ H_BC H_C)
  ≃ₗᵢ[ℂ] HilbertTensor ℂ H_A (HilbertTensor ℂ (HilbertTensor ℂ H_BA H_BC) H_C) :=
  (HilbertTensor.assocIsometry ℂ H_A H_BA (HilbertTensor ℂ H_BC H_C)).trans
  (HilbertTensor.congrIsometry (.refl ℂ H_A) (HilbertTensor.assocIsometry ℂ H_BA H_BC H_C).symm)

/-- Definitional characterization of `threePartyReassoc`. -/
theorem threePartyReassoc_def : (threePartyReassoc : HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA)
  (HilbertTensor ℂ H_BC H_C) ≃ₗᵢ[ℂ] HilbertTensor ℂ H_A (HilbertTensor ℂ (HilbertTensor ℂ H_BA
  H_BC) H_C)) = (HilbertTensor.assocIsometry ℂ H_A H_BA (HilbertTensor ℂ H_BC H_C)).trans
  (HilbertTensor.congrIsometry (.refl ℂ H_A) (HilbertTensor.assocIsometry ℂ H_BA H_BC H_C).symm)
  := by unfold threePartyReassoc; rfl

/-- Evaluation of `threePartyReassoc` on pure tensors. -/
@[simp] theorem threePartyReassoc_tmul (xA : H_A) (xBA : H_BA) (xBC : H_BC) (xC : H_C) :
  threePartyReassoc (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ xA xBA) (HilbertTensor.tmul ℂ xBC
  xC)) = HilbertTensor.tmul ℂ xA (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ xBA xBC) xC) := by
  rw [threePartyReassoc_def, LinearIsometryEquiv.trans_apply, HilbertTensor.assocIsometry_tmul,
    HilbertTensor.congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq,
    HilbertTensor.assocIsometry_symm_tmul]

/-- Evaluation of `(threePartyReassoc).symm` on pure tensors. -/
@[simp] theorem threePartyReassoc_symm_tmul (xA : H_A) (xBA : H_BA) (xBC : H_BC) (xC : H_C) :
  (threePartyReassoc (H_A := H_A) (H_BA := H_BA) (H_BC := H_BC) (H_C := H_C)).symm
  (HilbertTensor.tmul ℂ xA (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ xBA xBC) xC)) =
  HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ xA xBA) (HilbertTensor.tmul ℂ xBC xC) := by
  rw [LinearIsometryEquiv.symm_apply_eq]; exact (threePartyReassoc_tmul xA xBA xBC xC).symm

private def conjIsoCLM {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (M : F →L[ℂ] F) : E →L[ℂ] E :=
  e.symm.toLinearIsometry.toContinuousLinearMap ∘L M ∘L e.toLinearIsometry.toContinuousLinearMap

private lemma conjIsoCLM_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (M : F →L[ℂ] F) (x : E) :
    conjIsoCLM e M x = e.symm (M (e x)) := rfl

private lemma conjIsoCLM_mul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (M₁ M₂ : F →L[ℂ] F) : conjIsoCLM
  e (M₁ * M₂) = conjIsoCLM e M₁ * conjIsoCLM e M₂ := by
  ext x; change e.symm ((M₁ * M₂) (e x)) = e.symm (M₁ (e (e.symm (M₂ (e x)))))
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

private lemma conjIsoCLM_star {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (e : E ≃ₗᵢ[ℂ]
  F) (M : F →L[ℂ] F) : star (conjIsoCLM e M) = conjIsoCLM e (star M) := by
  rw [conjIsoCLM, conjIsoCLM, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y; change ⟪e.symm (ContinuousLinearMap.adjoint M (e x)), y⟫_ℂ = ⟪x, e.symm (M (e y))⟫_ℂ
  rw [← e.inner_map_eq_flip x (M (e y))]
  have h1 : ⟪e.symm (ContinuousLinearMap.adjoint M (e x)), y⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint M (e x), e y⟫_ℂ := by
    simpa using LinearIsometryEquiv.inner_map_eq_flip
      e.symm (ContinuousLinearMap.adjoint M (e x)) y
  rw [h1, ContinuousLinearMap.adjoint_inner_left]

/-- Natural three-party operator action of `a ∈ B(H_A)`, `b ∈ B(H_BA ⊗ H_BC)`, `c ∈ B(H_C)` on
`HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ H_BC H_C)`. -/
def threePartyTensorOp (a : H_A →L[ℂ] H_A) (b : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ
  H_BA H_BC) (c : H_C →L[ℂ] H_C) : HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ
  H_BC H_C) →L[ℂ] HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ H_BC H_C) :=
  conjIsoCLM (threePartyReassoc (H_A := H_A) (H_BA := H_BA) (H_BC := H_BC) (H_C := H_C))
  (HilbertTensor.mapL a (HilbertTensor.mapL b c))

/-- Definitional characterization of `threePartyTensorOp`. -/
theorem threePartyTensorOp_def (a : H_A →L[ℂ] H_A) (b : HilbertTensor ℂ H_BA H_BC →L[ℂ]
  HilbertTensor ℂ H_BA H_BC) (c : H_C →L[ℂ] H_C) : threePartyTensorOp a b c = (threePartyReassoc
  (H_A := H_A) (H_BA := H_BA) (H_BC := H_BC) (H_C :=
  H_C)).symm.toLinearIsometry.toContinuousLinearMap ∘L HilbertTensor.mapL a (HilbertTensor.mapL b
  c) ∘L (threePartyReassoc (H_A := H_A) (H_BA := H_BA) (H_BC := H_BC) (H_C :=
  H_C)).toLinearIsometry.toContinuousLinearMap := by unfold threePartyTensorOp conjIsoCLM; rfl

private lemma hom_ext_two_pairs {f g : HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ
  H_BC H_C) →L[ℂ] HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ H_BC H_C)} (h : ∀ xA
  xBA xBC xC, f (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ xA xBA) (HilbertTensor.tmul ℂ xBC xC))
  = g (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ xA xBA) (HilbertTensor.tmul ℂ xBC xC))) : f = g
  := by
  refine HilbertTensor.hom_ext fun u v ↦ ?_
  have h1 (xBC : H_BC) (xC : H_C) :
      f.comp (HilbertTensor.tmulLeft ℂ (HilbertTensor.tmul ℂ xBC xC)) =
        g.comp (HilbertTensor.tmulLeft ℂ (HilbertTensor.tmul ℂ xBC xC)) :=
    HilbertTensor.hom_ext fun xA xBA ↦ by
      simpa [HilbertTensor.tmulLeft_apply] using h xA xBA xBC xC
  have h2 : f.comp (HilbertTensor.tmulRight ℂ u) = g.comp (HilbertTensor.tmulRight ℂ u) :=
    HilbertTensor.hom_ext fun xBC xC ↦ by
      simpa [HilbertTensor.tmulRight_apply, HilbertTensor.tmulLeft_apply] using
        DFunLike.congr_fun (h1 xBC xC) u
  simpa [HilbertTensor.tmulRight_apply] using DFunLike.congr_fun h2 v

private lemma threePartyTensorOp_tmul (a : H_A →L[ℂ] H_A) (b : HilbertTensor ℂ H_BA H_BC →L[ℂ]
  HilbertTensor ℂ H_BA H_BC) (c : H_C →L[ℂ] H_C) (xA : H_A) (xBA : H_BA) (xBC : H_BC) (xC : H_C) :
  threePartyTensorOp a b c (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ xA xBA) (HilbertTensor.tmul
  ℂ xBC xC)) = (threePartyReassoc (H_A := H_A) (H_BA := H_BA) (H_BC := H_BC) (H_C := H_C)).symm
  (HilbertTensor.tmul ℂ (a xA) (HilbertTensor.tmul ℂ (b (HilbertTensor.tmul ℂ xBA xBC)) (c xC)))
  := by
  rw [threePartyTensorOp, conjIsoCLM_apply, threePartyReassoc_tmul,
    HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul]

/-- Identity law for `threePartyTensorOp`. -/
@[simp] theorem threePartyTensorOp_one : threePartyTensorOp (1 : H_A →L[ℂ] H_A) (1 : HilbertTensor
  ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) (1 : H_C →L[ℂ] H_C) = 1 := by
  unfold threePartyTensorOp conjIsoCLM
  rw [HilbertTensor.mapL_one_one, HilbertTensor.mapL_one_one]; ext x; simp

/-- Multiplicativity of `threePartyTensorOp`. -/
@[simp] theorem threePartyTensorOp_mul (a₁ a₂ : H_A →L[ℂ] H_A) (b₁ b₂ : HilbertTensor ℂ H_BA H_BC
  →L[ℂ] HilbertTensor ℂ H_BA H_BC) (c₁ c₂ : H_C →L[ℂ] H_C) : threePartyTensorOp (a₁ * a₂) (b₁ *
  b₂) (c₁ * c₂) = threePartyTensorOp a₁ b₁ c₁ * threePartyTensorOp a₂ b₂ c₂ := by
  unfold threePartyTensorOp; rw [HilbertTensor.mapL_mul, HilbertTensor.mapL_mul, conjIsoCLM_mul]

/-- Action of `threePartyTensorOp` on a factorized middle operator `HilbertTensor.mapL b₁ b₂`. -/
@[simp] theorem threePartyTensorOp_mapL (a : H_A →L[ℂ] H_A) (b₁ : H_BA →L[ℂ] H_BA) (b₂ : H_BC
  →L[ℂ] H_BC) (c : H_C →L[ℂ] H_C) : threePartyTensorOp a (HilbertTensor.mapL b₁ b₂) c =
  HilbertTensor.mapL (HilbertTensor.mapL a b₁) (HilbertTensor.mapL b₂ c) := by
  refine hom_ext_two_pairs fun xA xBA xBC xC ↦ ?_
  rw [threePartyTensorOp_tmul, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul,
    HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, threePartyReassoc_symm_tmul]

/-- Adjoint / `star` compatibility for `threePartyTensorOp` on complete Hilbert spaces. -/
@[simp] theorem threePartyTensorOp_star [CompleteSpace H_A] [CompleteSpace H_C]
  (a : H_A →L[ℂ] H_A) (b : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
  (c : H_C →L[ℂ] H_C) : star (threePartyTensorOp a b c) = threePartyTensorOp (star a) (star b)
  (star c) := by
  unfold threePartyTensorOp
  rw [conjIsoCLM_star, HilbertTensor.star_mapL, HilbertTensor.star_mapL]

/-- Positivity preservation for `threePartyTensorOp` on complete Hilbert spaces. -/
theorem threePartyTensorOp_nonneg [CompleteSpace H_A] [CompleteSpace H_C] {a : H_A →L[ℂ] H_A} {b :
  HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC} {c : H_C →L[ℂ] H_C} (ha : 0 ≤ a) (hb
  : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ threePartyTensorOp a b c := by
  have hstar : star (threePartyTensorOp (CFC.sqrt a) (CFC.sqrt b) (CFC.sqrt c)) *
      threePartyTensorOp (CFC.sqrt a) (CFC.sqrt b) (CFC.sqrt c) = threePartyTensorOp a b c := by
    rw [threePartyTensorOp_star, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)).star_eq,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b)).star_eq,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg c)).star_eq, ← threePartyTensorOp_mul,
      CFC.sqrt_mul_sqrt_self a ha, CFC.sqrt_mul_sqrt_self b hb, CFC.sqrt_mul_sqrt_self c hc]
  rw [← hstar]; exact star_mul_self_nonneg _

end ThreePartyAction

section FiniteDimTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every bounded operator on a finite-dimensional Hilbert space has finite nuclear gauge. -/
theorem nuclearENorm_lt_top_of_finiteDimensional [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
  T.nuclearENorm < ∞ := by
  have hcomp : T ∘L (1 : H →L[ℂ] H) = T := by
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  simpa [hcomp] using
    (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional T).nuclearENorm_comp_lt_top
      (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional (1 : H →L[ℂ] H))

/-- On a finite-dimensional Hilbert space, `T.operatorTrace = LinearMap.trace ℂ H T`. -/
@[simp] theorem operatorTrace_eq_linearMap_trace [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
  T.operatorTrace = LinearMap.trace ℂ H (T : H →ₗ[ℂ] H) := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  have : Finite ι := b.orthonormal.linearIndependent.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmem := mem_traceClass_of_nuclearENorm_lt_top (nuclearENorm_lt_top_of_finiteDimensional T)
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b,
    tsum_fintype, LinearMap.trace_eq_sum_inner (T : H →ₗ[ℂ] H) b.toOrthonormalBasis]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [HilbertBasis.coe_toOrthonormalBasis]

/-- On a finite-dimensional Hilbert space, `IsDensityOperator ρ` iff `0 ≤ ρ ∧ trace ρ = 1`. -/
theorem isDensityOperator_iff_finiteDimensional [FiniteDimensional ℂ H] (ρ : H →L[ℂ] H) :
  IsDensityOperator ρ ↔ 0 ≤ ρ ∧ LinearMap.trace ℂ H (ρ : H →ₗ[ℂ] H) = 1 := by
  rw [isDensityOperator_iff, operatorTrace_eq_linearMap_trace]
  exact ⟨fun ⟨h0, _, h1⟩ ↦ ⟨h0, h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨h0, nuclearENorm_lt_top_of_finiteDimensional ρ, h1⟩⟩

end FiniteDimTrace

/-! ### 3. Two-Party Quantum Correlation Models (Definitions 1–3) -/

section BipartiteModels

universe uX uY uA uB w

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]

/-- Realization predicate for a bipartite tensor-product correlation. -/
def IsBipartiteTensorRealization (p : X → Y → A → B → ℝ) {H_A H_B : Type*} [NormedAddCommGroup
  H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A] [NormedAddCommGroup H_B] [InnerProductSpace ℂ
  H_B] [CompleteSpace H_B] (EA : X → A → H_A →L[ℂ] H_A) (EB : Y → B → H_B →L[ℂ] H_B) (ρ :
  HilbertTensor ℂ H_A H_B →L[ℂ] HilbertTensor ℂ H_A H_B) : Prop := (∀ x, IsPOVM (EA x)) ∧ (∀ y,
  IsPOVM (EB y)) ∧ IsDensityOperator ρ ∧ ∀ x y a b, (p x y a b : ℂ) = (ρ * HilbertTensor.mapL (EA
  x a) (EB y b)).operatorTrace

/-- Pointwise characterization of `IsBipartiteTensorRealization`. -/
@[simp] theorem isBipartiteTensorRealization_iff (p : X → Y → A → B → ℝ) {H_A H_B : Type*}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A] [NormedAddCommGroup H_B]
  [InnerProductSpace ℂ H_B] [CompleteSpace H_B] (EA : X → A → H_A →L[ℂ] H_A) (EB : Y → B → H_B
  →L[ℂ] H_B) (ρ : HilbertTensor ℂ H_A H_B →L[ℂ] HilbertTensor ℂ H_A H_B) :
  IsBipartiteTensorRealization p EA EB ρ ↔ (∀ x, IsPOVM (EA x)) ∧ (∀ y, IsPOVM (EB y)) ∧
  IsDensityOperator ρ ∧ ∀ x y a b, (p x y a b : ℂ) = (ρ * HilbertTensor.mapL (EA x a) (EB y
  b)).operatorTrace := Iff.rfl

/-- Definition 1 (`def:bipartite tp`): bipartite tensor-product quantum correlation. -/
def IsBipartiteTensorCorrelation (p : X → Y → A → B → ℝ) : Prop := ∃ (H_A H_B : Type w) (_ :
  NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A) (_ :
  NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : CompleteSpace H_B) (EA : X → A → H_A
  →L[ℂ] H_A) (EB : Y → B → H_B →L[ℂ] H_B) (ρ : HilbertTensor ℂ H_A H_B →L[ℂ] HilbertTensor ℂ H_A
  H_B), IsBipartiteTensorRealization p EA EB ρ

/-- Pointwise characterization of `IsBipartiteTensorCorrelation`. -/
@[simp] theorem isBipartiteTensorCorrelation_iff (p : X → Y → A → B → ℝ) :
  IsBipartiteTensorCorrelation.{uX, uY, uA, uB, w} p ↔ ∃ (H_A H_B : Type w) (_ :
  NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A) (_ :
  NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : CompleteSpace H_B) (EA : X → A → H_A
  →L[ℂ] H_A) (EB : Y → B → H_B →L[ℂ] H_B) (ρ : HilbertTensor ℂ H_A H_B →L[ℂ] HilbertTensor ℂ H_A
  H_B), (∀ x, IsPOVM (EA x)) ∧ (∀ y, IsPOVM (EB y)) ∧ IsDensityOperator ρ ∧ ∀ x y a b, (p x y a b
  : ℂ) = (ρ * HilbertTensor.mapL (EA x a) (EB y b)).operatorTrace := Iff.rfl

/-- Definition 2 (`def:bipartite commuting`): spatial commuting-observables correlation. -/
def IsBipartiteCommutingSpatialCorrelation (p : X → Y → A → B → ℝ) : Prop := ∃ (H : Type w) (_ :
  NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (EA : X → A → H →L[ℂ] H)
  (EB : Y → B → H →L[ℂ] H) (ρ : H →L[ℂ] H), (∀ x, IsPOVM (EA x)) ∧ (∀ y, IsPOVM (EB y)) ∧ (∀ x a y
  b, Commute (EA x a) (EB y b)) ∧ IsDensityOperator ρ ∧ ∀ x y a b, (p x y a b : ℂ) = (ρ * (EA x a
  * EB y b)).operatorTrace

/-- Pointwise characterization of `IsBipartiteCommutingSpatialCorrelation`. -/
@[simp] theorem isBipartiteCommutingSpatialCorrelation_iff (p : X → Y → A → B → ℝ) :
  IsBipartiteCommutingSpatialCorrelation.{uX, uY, uA, uB, w} p ↔ ∃ (H : Type w) (_ :
  NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (EA : X → A → H →L[ℂ] H)
  (EB : Y → B → H →L[ℂ] H) (ρ : H →L[ℂ] H), (∀ x, IsPOVM (EA x)) ∧ (∀ y, IsPOVM (EB y)) ∧ (∀ x a y
  b, Commute (EA x a) (EB y b)) ∧ IsDensityOperator ρ ∧ ∀ x y a b, (p x y a b : ℂ) = (ρ * (EA x a
  * EB y b)).operatorTrace := Iff.rfl

/-- Definition 3 (`def:bipartite commuting algebraic`): algebraic commuting correlation. -/
def IsBipartiteCommutingAlgebraicCorrelation (p : X → Y → A → B → ℝ) : Prop := ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calB : StarSubalgebra ℂ D) (_
  : IsClosed (calA : Set D)) (_ : IsClosed (calB : Set D)) (EA : X → A → D) (EB : Y → B → D) (ρ :
  WeakDual ℂ D), (∀ u ∈ calA, ∀ v ∈ calB, Commute u v) ∧ (∀ x, IsSubalgebraPOVM (calA : Set D) (EA
  x)) ∧ (∀ y, IsSubalgebraPOVM (calB : Set D) (EB y)) ∧ ρ ∈ TauCeti.stateSpace D ∧ ∀ x y a b, (p x
  y a b : ℂ) = ρ (EA x a * EB y b)

/-- Pointwise characterization of `IsBipartiteCommutingAlgebraicCorrelation`. -/
@[simp] theorem isBipartiteCommutingAlgebraicCorrelation_iff (p : X → Y → A → B → ℝ) :
  IsBipartiteCommutingAlgebraicCorrelation.{uX, uY, uA, uB, w} p ↔ ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calB : StarSubalgebra ℂ D) (_
  : IsClosed (calA : Set D)) (_ : IsClosed (calB : Set D)) (EA : X → A → D) (EB : Y → B → D) (ρ :
  WeakDual ℂ D), (∀ u ∈ calA, ∀ v ∈ calB, Commute u v) ∧ (∀ x, IsSubalgebraPOVM (calA : Set D) (EA
  x)) ∧ (∀ y, IsSubalgebraPOVM (calB : Set D) (EB y)) ∧ ρ ∈ TauCeti.stateSpace D ∧ ∀ x y a b, (p x
  y a b : ℂ) = ρ (EA x a * EB y b) := Iff.rfl

/-- Every bipartite tensor-product correlation lies in the spatial commuting-observables model. -/
theorem IsBipartiteTensorCorrelation.to_commutingSpatial {p : X → Y → A → B → ℝ} (hp :
  IsBipartiteTensorCorrelation.{uX, uY, uA, uB, w} p) :
  IsBipartiteCommutingSpatialCorrelation.{uX, uY, uA, uB, w} p := by
  obtain ⟨H_A, H_B, _, _, _, _, _, _, EA, EB, ρ, hEA, hEB, hρ, hp_eq⟩ :=
    (isBipartiteTensorCorrelation_iff p).mp hp
  refine (isBipartiteCommutingSpatialCorrelation_iff p).mpr
    ⟨HilbertTensor ℂ H_A H_B, inferInstance, inferInstance, inferInstance,
      fun x a ↦ HilbertTensor.mapL (EA x a) 1, fun y b ↦ HilbertTensor.mapL 1 (EB y b), ρ,
      fun x ↦ ?_, fun y ↦ ?_, fun x a y b ↦ ?_, hρ, fun x y a b ↦ ?_⟩
  · simpa [HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def] using
      (hEA x).map_starAlgHom (HilbertTensor.includeLeftStarAlgHom ℂ H_A H_B)
  · simpa [HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def] using
      (hEB y).map_starAlgHom (HilbertTensor.includeRightStarAlgHom ℂ H_A H_B)
  · rw [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
      mul_one, one_mul, one_mul, mul_one]
  · rw [← HilbertTensor.mapL_mul, mul_one, one_mul, hp_eq]

/-- Equivalence between the spatial (Definition 2) and algebraic (Definition 3) bipartite
commuting-observable models via `densityState` and the GNS representation. -/
theorem isBipartiteCommutingSpatialCorrelation_iff_algebraic (p : X → Y → A → B → ℝ) :
  IsBipartiteCommutingSpatialCorrelation.{uX, uY, uA, uB, w} p ↔
  IsBipartiteCommutingAlgebraicCorrelation.{uX, uY, uA, uB, w} p := by
  rw [isBipartiteCommutingSpatialCorrelation_iff, isBipartiteCommutingAlgebraicCorrelation_iff]
  constructor
  · rintro ⟨H, _, _, _, EA, EB, ρ, hEA, hEB, hcomm, hρ, hp_eq⟩
    let calA := povmCStarSubalgebra EA; let calB := povmCStarSubalgebra EB
    have hcomm1 : ∀ u ∈ ({u : H →L[ℂ] H | ∃ x a, u = EA x a} : Set (H →L[ℂ] H)),
        ∀ v ∈ calB, Commute u v := by
      rintro _ ⟨x, a, rfl⟩ v hv; refine commute_topologicalClosure_left (by
        rintro _ ⟨y, b, rfl⟩
        exact ⟨hcomm x a y b, by rw [(hEA x).isSelfAdjoint a]; exact hcomm x a y b⟩) v hv
    have hcomm_sub : ∀ u ∈ calA, ∀ v ∈ calB, Commute u v := fun u hu v hv ↦
      (commute_topologicalClosure_left (by
        rintro _ ⟨x, a, rfl⟩
        exact ⟨(hcomm1 _ ⟨x, a, rfl⟩ v hv).symm,
          (hcomm1 _ ⟨x, a, rfl⟩ (star v) (star_mem hv)).symm⟩) u hu).symm
    exact ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance, calA, calB,
      isClosed_povmCStarSubalgebra EA, isClosed_povmCStarSubalgebra EB,
      EA, EB, densityState ρ hρ, hcomm_sub,
      fun x ↦ ⟨hEA x, fun a ↦ mem_povmCStarSubalgebra EA x a⟩,
      fun y ↦ ⟨hEB y, fun b ↦ mem_povmCStarSubalgebra EB y b⟩,
      densityState_mem_stateSpace ρ hρ, fun x y a b ↦ by rw [densityState_apply, hp_eq]⟩
  · rintro ⟨D, _, _, _, calA, calB, _, _, EA, EB, ρ, hcomm, hEA, hEB, hρ, hp_eq⟩
    let ω := stateToPositiveLinearMap ρ hρ; let π := ω.gnsStarAlgHom; let Ω := ω.gnsVector
    refine ⟨ω.GNS, inferInstance, inferInstance, inferInstance,
      fun x a ↦ π (EA x a), fun y b ↦ π (EB y b), InnerProductSpace.rankOne ℂ Ω Ω,
      fun x ↦ (hEA x).isPOVM.map_starAlgHom π, fun y ↦ (hEB y).isPOVM.map_starAlgHom π,
      fun x a y b ↦ ?_, isDensityOperator_rankOne (norm_gnsVector_stateToPositiveLinearMap ρ hρ),
      fun x y a b ↦ ?_⟩
    · rw [Commute, SemiconjBy, ← map_mul, ← map_mul,
        (hcomm _ ((hEA x).mem a) _ ((hEB y).mem b)).eq]
    · rw [operatorTrace_rankOne_mul, ← map_mul, inner_gnsVector_gnsStarAlgHom, hp_eq]

end BipartiteModels

/-! ### 4. Bilocal Quantum Correlation Models (Definitions 4–5 and Corollaries 6–9) -/

section BilocalModels

universe uX uY uZ uA uB uC w

variable {X : Type uX} {Y : Type uY} {Z : Type uZ}
  {A : Type uA} {B : Type uB} {C : Type uC} [Fintype A] [Fintype B] [Fintype C]

/-- Core realization conditions for the tensor-product bilocal model (Definition 4). -/
def IsBilocalTensorRealization (p : X → Y → Z → A → B → C → ℝ) {H_A H_BA H_BC H_C : Type*}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A] [NormedAddCommGroup H_BA]
  [InnerProductSpace ℂ H_BA] [CompleteSpace H_BA] [NormedAddCommGroup H_BC] [InnerProductSpace ℂ
  H_BC] [CompleteSpace H_BC] [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace
  H_C] (EA : X → A → H_A →L[ℂ] H_A) (EB : Y → B → HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ
  H_BA H_BC) (EC : Z → C → H_C →L[ℂ] H_C) (σ_ABA : HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ
  H_A H_BA) (σ_BCC : HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C) : Prop := (∀ x,
  IsPOVM (EA x)) ∧ (∀ y, IsSubalgebraPOVM (((⊤ : VonNeumannAlgebra H_BA).tensor (⊤ :
  VonNeumannAlgebra H_BC) : VonNeumannAlgebra (HilbertTensor ℂ H_BA H_BC)) : Set (HilbertTensor ℂ
  H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)) (EB y)) ∧ (∀ z, IsPOVM (EC z)) ∧ IsDensityOperator
  σ_ABA ∧ IsDensityOperator σ_BCC ∧ ∀ x y z a b c, (p x y z a b c : ℂ) = ((HilbertTensor.mapL
  σ_ABA σ_BCC) * threePartyTensorOp (EA x a) (EB y b) (EC z c)).operatorTrace

/-- Equivalence characterization of `IsBilocalTensorRealization`. -/
@[simp] theorem isBilocalTensorRealization_iff (p : X → Y → Z → A → B → C → ℝ) {H_A H_BA H_BC H_C
  : Type*} [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA] [CompleteSpace H_BA] [NormedAddCommGroup
  H_BC] [InnerProductSpace ℂ H_BC] [CompleteSpace H_BC] [NormedAddCommGroup H_C]
  [InnerProductSpace ℂ H_C] [CompleteSpace H_C] (EA : X → A → H_A →L[ℂ] H_A) (EB : Y → B →
  HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) (EC : Z → C → H_C →L[ℂ] H_C) (σ_ABA :
  HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA) (σ_BCC : HilbertTensor ℂ H_BC H_C →L[ℂ]
  HilbertTensor ℂ H_BC H_C) : IsBilocalTensorRealization p EA EB EC σ_ABA σ_BCC ↔ (∀ x, IsPOVM (EA
  x)) ∧ (∀ y, IsSubalgebraPOVM (((⊤ : VonNeumannAlgebra H_BA).tensor (⊤ : VonNeumannAlgebra H_BC)
  : VonNeumannAlgebra (HilbertTensor ℂ H_BA H_BC)) : Set (HilbertTensor ℂ H_BA H_BC →L[ℂ]
  HilbertTensor ℂ H_BA H_BC)) (EB y)) ∧ (∀ z, IsPOVM (EC z)) ∧ IsDensityOperator σ_ABA ∧
  IsDensityOperator σ_BCC ∧ ∀ x y z a b c, (p x y z a b c : ℂ) = ((HilbertTensor.mapL σ_ABA σ_BCC)
  * threePartyTensorOp (EA x a) (EB y b) (EC z c)).operatorTrace := Iff.rfl

/-- Core realization conditions for the literal norm-closed commuting bilocal model. -/
def IsBilocalCommutingNormRealization (p : X → Y → Z → A → B → C → ℝ) {D : Type*} [CStarAlgebra D]
  [PartialOrder D] (calA calBA calBC calC : StarSubalgebra ℂ D) (EA : X → A → D) (EB : Y → B → D)
  (EC : Z → C → D) (ρ : WeakDual ℂ D) : Prop := (∀ a ∈ calA, ∀ bA ∈ calBA, Commute a bA) ∧ (∀ a
  ∈ calA, ∀ bC ∈ calBC, Commute a bC) ∧ (∀ a ∈ calA, ∀ c ∈ calC, Commute a c) ∧ (∀ bA ∈ calBA, ∀
  bC ∈ calBC, Commute bA bC) ∧ (∀ bA ∈ calBA, ∀ c ∈ calC, Commute bA c) ∧ (∀ bC ∈ calBC, ∀ c ∈
  calC, Commute bC c) ∧ (∀ x, IsSubalgebraPOVM (calA : Set D) (EA x)) ∧ (∀ y, IsSubalgebraPOVM
  ((StarAlgebra.adjoin ℂ ((calBA : Set D) ∪ calBC)).topologicalClosure : Set D) (EB y)) ∧ (∀ z,
  IsSubalgebraPOVM (calC : Set D) (EC z)) ∧ ρ ∈ TauCeti.stateSpace D ∧ (∀ a ∈ calA, ∀ bA ∈ calBA,
  ∀ bC ∈ calBC, ∀ c ∈ calC, ρ (a * bA * bC * c) = ρ (a * bA) * ρ (bC * c)) ∧ ∀ x y z a b c, (p x
  y z a b c : ℂ) = ρ (EA x a * EB y b * EC z c)

/-- Equivalence characterization of `IsBilocalCommutingNormRealization`. -/
@[simp] theorem isBilocalCommutingNormRealization_iff (p : X → Y → Z → A → B → C → ℝ) {D : Type*}
  [CStarAlgebra D] [PartialOrder D] (calA calBA calBC calC : StarSubalgebra ℂ D) (EA : X → A → D)
  (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D) : IsBilocalCommutingNormRealization p
  calA calBA calBC calC EA EB EC ρ ↔ (∀ a ∈ calA, ∀ bA ∈ calBA, Commute a bA) ∧ (∀ a ∈ calA, ∀ bC
  ∈ calBC, Commute a bC) ∧ (∀ a ∈ calA, ∀ c ∈ calC, Commute a c) ∧ (∀ bA ∈ calBA, ∀ bC ∈ calBC,
  Commute bA bC) ∧ (∀ bA ∈ calBA, ∀ c ∈ calC, Commute bA c) ∧ (∀ bC ∈ calBC, ∀ c ∈ calC, Commute
  bC c) ∧ (∀ x, IsSubalgebraPOVM (calA : Set D) (EA x)) ∧ (∀ y, IsSubalgebraPOVM
  ((StarAlgebra.adjoin ℂ ((calBA : Set D) ∪ calBC)).topologicalClosure : Set D) (EB y)) ∧ (∀ z,
  IsSubalgebraPOVM (calC : Set D) (EC z)) ∧ ρ ∈ TauCeti.stateSpace D ∧ (∀ a ∈ calA, ∀ bA ∈ calBA,
  ∀ bC ∈ calBC, ∀ c ∈ calC, ρ (a * bA * bC * c) = ρ (a * bA) * ρ (bC * c)) ∧ ∀ x y z a b c, (p x
  y z a b c : ℂ) = ρ (EA x a * EB y b * EC z c) := Iff.rfl

/-- Core realization conditions for the sharp GNS-WOT commuting bilocal model (Definition 5). -/
def IsBilocalCommutingRealization (p : X → Y → Z → A → B → C → ℝ) {D : Type*} [CStarAlgebra D]
  [PartialOrder D] [StarOrderedRing D] (calA calBA calBC calB calC : StarSubalgebra ℂ D) (EA : X →
  A → D) (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D) :
  Prop := calBA ≤ calB ∧ calBC ≤ calB ∧ (∀ a ∈ calA, ∀ b ∈ calB, Commute a b) ∧ (∀ b ∈ calB, ∀ c ∈
  calC, Commute b c) ∧ (∀ a ∈ calA, ∀ bA ∈ calBA, Commute a bA) ∧ (∀ a ∈ calA, ∀ bC ∈ calBC,
  Commute a bC) ∧ (∀ a ∈ calA, ∀ c ∈ calC, Commute a c) ∧ (∀ bA ∈ calBA, ∀ bC ∈ calBC, Commute bA
  bC) ∧ (∀ bA ∈ calBA, ∀ c ∈ calC, Commute bA c) ∧ (∀ bC ∈ calBC, ∀ c ∈ calC, Commute bC c) ∧ (∀ b
  ∈ calB, (stateToPositiveLinearMap ρ hρ).gnsStarAlgHom b ∈ VonNeumannAlgebra.adjoin
  ((stateToPositiveLinearMap ρ hρ).gnsStarAlgHom '' ((calBA : Set D) ∪ calBC))) ∧ (∀ x,
  IsSubalgebraPOVM (calA : Set D) (EA x)) ∧ (∀ y, IsSubalgebraPOVM (calB : Set D) (EB y)) ∧ (∀ z,
  IsSubalgebraPOVM (calC : Set D) (EC z)) ∧ (∀ a ∈ calA, ∀ bA ∈ calBA, ∀ bC ∈ calBC, ∀ c ∈ calC, ρ
  (a * bA * bC * c) = ρ (a * bA) * ρ (bC * c)) ∧ ∀ x y z a b c, (p x y z a b c : ℂ) = ρ (EA x a *
  EB y b * EC z c)

/-- Equivalence characterization of `IsBilocalCommutingRealization`. -/
@[simp] theorem isBilocalCommutingRealization_iff (p : X → Y → Z → A → B → C → ℝ) {D : Type*}
  [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (calA calBA calBC calB calC :
  StarSubalgebra ℂ D) (EA : X → A → D) (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D) (hρ :
  ρ ∈ TauCeti.stateSpace D) : IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC
  ρ hρ ↔ calBA ≤ calB ∧ calBC ≤ calB ∧ (∀ a ∈ calA, ∀ b ∈ calB, Commute a b) ∧ (∀ b ∈ calB, ∀ c ∈
  calC, Commute b c) ∧ (∀ a ∈ calA, ∀ bA ∈ calBA, Commute a bA) ∧ (∀ a ∈ calA, ∀ bC ∈ calBC,
  Commute a bC) ∧ (∀ a ∈ calA, ∀ c ∈ calC, Commute a c) ∧ (∀ bA ∈ calBA, ∀ bC ∈ calBC, Commute bA
  bC) ∧ (∀ bA ∈ calBA, ∀ c ∈ calC, Commute bA c) ∧ (∀ bC ∈ calBC, ∀ c ∈ calC, Commute bC c) ∧ (∀ b
  ∈ calB, (stateToPositiveLinearMap ρ hρ).gnsStarAlgHom b ∈ VonNeumannAlgebra.adjoin
  ((stateToPositiveLinearMap ρ hρ).gnsStarAlgHom '' ((calBA : Set D) ∪ calBC))) ∧ (∀ x,
  IsSubalgebraPOVM (calA : Set D) (EA x)) ∧ (∀ y, IsSubalgebraPOVM (calB : Set D) (EB y)) ∧ (∀ z,
  IsSubalgebraPOVM (calC : Set D) (EC z)) ∧ (∀ a ∈ calA, ∀ bA ∈ calBA, ∀ bC ∈ calBC, ∀ c ∈ calC, ρ
  (a * bA * bC * c) = ρ (a * bA) * ρ (bC * c)) ∧ ∀ x y z a b c, (p x y z a b c : ℂ) = ρ (EA x a *
  EB y b * EC z c) := Iff.rfl

/-- Core realization conditions for the reduced bilocal model (Corollary 6). -/
def IsBilocalReducedRealization (p : X → Y → Z → A → B → C → ℝ) {D : Type*} [CStarAlgebra D]
  [PartialOrder D] (calA calB calC : StarSubalgebra ℂ D) (EA : X → A → D) (EB : Y → B → D) (EC :
  Z → C → D) (ρ : WeakDual ℂ D) : Prop := (∀ a ∈ calA, ∀ b ∈ calB, Commute a b) ∧ (∀ b ∈ calB, ∀
  c ∈ calC, Commute b c) ∧ (∀ a ∈ calA, ∀ c ∈ calC, Commute a c) ∧ (∀ x, IsSubalgebraPOVM (calA :
  Set D) (EA x)) ∧ (∀ y, IsSubalgebraPOVM (calB : Set D) (EB y)) ∧ (∀ z, IsSubalgebraPOVM (calC :
  Set D) (EC z)) ∧ ρ ∈ TauCeti.stateSpace D ∧ (∀ a ∈ calA, ∀ c ∈ calC, ρ (a * c) = ρ a * ρ c) ∧
  ∀ x y z a b c, (p x y z a b c : ℂ) = ρ (EA x a * EB y b * EC z c)

/-- Equivalence characterization of `IsBilocalReducedRealization`. -/
@[simp] theorem isBilocalReducedRealization_iff (p : X → Y → Z → A → B → C → ℝ) {D : Type*}
  [CStarAlgebra D] [PartialOrder D] (calA calB calC : StarSubalgebra ℂ D) (EA : X → A → D) (EB :
  Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D) : IsBilocalReducedRealization p calA calB calC EA
  EB EC ρ ↔ (∀ a ∈ calA, ∀ b ∈ calB, Commute a b) ∧ (∀ b ∈ calB, ∀ c ∈ calC, Commute b c) ∧ (∀ a
  ∈ calA, ∀ c ∈ calC, Commute a c) ∧ (∀ x, IsSubalgebraPOVM (calA : Set D) (EA x)) ∧ (∀ y,
  IsSubalgebraPOVM (calB : Set D) (EB y)) ∧ (∀ z, IsSubalgebraPOVM (calC : Set D) (EC z)) ∧ ρ ∈
  TauCeti.stateSpace D ∧ (∀ a ∈ calA, ∀ c ∈ calC, ρ (a * c) = ρ a * ρ c) ∧ ∀ x y z a b c, (p x y
  z a b c : ℂ) = ρ (EA x a * EB y b * EC z c) := Iff.rfl

/-- Core realization conditions for the mixed bilocal model (Corollary 7). -/
def IsBilocalMixedRealization (p : X → Y → Z → A → B → C → ℝ) {H_ABA H_BCC : Type*}
  [NormedAddCommGroup H_ABA] [InnerProductSpace ℂ H_ABA] [CompleteSpace H_ABA] [NormedAddCommGroup
  H_BCC] [InnerProductSpace ℂ H_BCC] [CompleteSpace H_BCC] (calA calBA : StarSubalgebra ℂ (H_ABA
  →L[ℂ] H_ABA)) (calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)) (EA : X → A → H_ABA →L[ℂ]
  H_ABA) (EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC) (EC : Z → C
  → H_BCC →L[ℂ] H_BCC) (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ] H_BCC) : Prop := (∀ a ∈
  calA, ∀ bA ∈ calBA, Commute a bA) ∧ (∀ bC ∈ calBC, ∀ c ∈ calC, Commute bC c) ∧ (∀ x,
  IsSubalgebraPOVM (calA : Set (H_ABA →L[ℂ] H_ABA)) (EA x)) ∧ (∀ y, IsSubalgebraPOVM
  (spatialVNAlgTensor calBA calBC : Set (HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA
  H_BCC)) (EB y)) ∧ (∀ z, IsSubalgebraPOVM (calC : Set (H_BCC →L[ℂ] H_BCC)) (EC z)) ∧
  IsDensityOperator σ_ABA ∧ IsDensityOperator σ_BCC ∧ ∀ x y z a b c, (p x y z a b c : ℂ) =
  ((HilbertTensor.mapL σ_ABA σ_BCC) * (HilbertTensor.mapL (EA x a) 1 * EB y b * HilbertTensor.mapL
  1 (EC z c))).operatorTrace

/-- Equivalence characterization of `IsBilocalMixedRealization`. -/
@[simp] theorem isBilocalMixedRealization_iff (p : X → Y → Z → A → B → C → ℝ) {H_ABA H_BCC :
  Type*} [NormedAddCommGroup H_ABA] [InnerProductSpace ℂ H_ABA] [CompleteSpace H_ABA]
  [NormedAddCommGroup H_BCC] [InnerProductSpace ℂ H_BCC] [CompleteSpace H_BCC] (calA calBA :
  StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)) (calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)) (EA :
  X → A → H_ABA →L[ℂ] H_ABA) (EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA
  H_BCC) (EC : Z → C → H_BCC →L[ℂ] H_BCC) (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ] H_BCC)
  : IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC ↔ (∀ a ∈ calA, ∀ bA ∈
  calBA, Commute a bA) ∧ (∀ bC ∈ calBC, ∀ c ∈ calC, Commute bC c) ∧ (∀ x, IsSubalgebraPOVM (calA :
  Set (H_ABA →L[ℂ] H_ABA)) (EA x)) ∧ (∀ y, IsSubalgebraPOVM (spatialVNAlgTensor calBA calBC : Set
  (HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC)) (EB y)) ∧ (∀ z,
  IsSubalgebraPOVM (calC : Set (H_BCC →L[ℂ] H_BCC)) (EC z)) ∧ IsDensityOperator σ_ABA ∧
  IsDensityOperator σ_BCC ∧ ∀ x y z a b c, (p x y z a b c : ℂ) = ((HilbertTensor.mapL σ_ABA σ_BCC)
  * (HilbertTensor.mapL (EA x a) 1 * EB y b * HilbertTensor.mapL 1 (EC z c))).operatorTrace :=
  Iff.rfl

/-- Core realization conditions for the Renou–Xu bilocal model (Corollary 8). -/
def IsBilocalRenouXuRealization (p : X → Y → Z → A → B → C → ℝ) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (P Q : H →L[ℂ] H) (EA : X → A → H →L[ℂ] H) (EB : Y → B
  → H →L[ℂ] H) (EC : Z → C → H →L[ℂ] H) : Prop := IsStarProjection P ∧ IsStarProjection Q ∧
  Commute P Q ∧ (∃ ψ : H, ‖ψ‖ = 1 ∧ P * Q = InnerProductSpace.rankOne ℂ ψ ψ) ∧ (∀ x, IsPOVM (EA
  x)) ∧ (∀ y, IsPOVM (EB y)) ∧ (∀ z, IsPOVM (EC z)) ∧ (∀ x a y b, Commute (EA x a) (EB y b)) ∧ (∀
  y b z c, Commute (EB y b) (EC z c)) ∧ (∀ x a z c, Commute (EA x a) (EC z c)) ∧ (∀ x a, Commute
  (EA x a) Q) ∧ (∀ z c, Commute P (EC z c)) ∧ ∀ x y z a b c, (p x y z a b c : ℂ) = ((P * Q) * (EA
  x a * EB y b * EC z c)).operatorTrace

/-- Equivalence characterization of `IsBilocalRenouXuRealization`. -/
@[simp] theorem isBilocalRenouXuRealization_iff (p : X → Y → Z → A → B → C → ℝ) {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P Q : H →L[ℂ] H) (EA : X → A →
  H →L[ℂ] H) (EB : Y → B → H →L[ℂ] H) (EC : Z → C → H →L[ℂ] H) : IsBilocalRenouXuRealization p P Q
  EA EB EC ↔ IsStarProjection P ∧ IsStarProjection Q ∧ Commute P Q ∧ (∃ ψ : H, ‖ψ‖ = 1 ∧ P * Q =
  InnerProductSpace.rankOne ℂ ψ ψ) ∧ (∀ x, IsPOVM (EA x)) ∧ (∀ y, IsPOVM (EB y)) ∧ (∀ z, IsPOVM
  (EC z)) ∧ (∀ x a y b, Commute (EA x a) (EB y b)) ∧ (∀ y b z c, Commute (EB y b) (EC z c)) ∧ (∀ x
  a z c, Commute (EA x a) (EC z c)) ∧ (∀ x a, Commute (EA x a) Q) ∧ (∀ z c, Commute P (EC z c)) ∧
  ∀ x y z a b c, (p x y z a b c : ℂ) = ((P * Q) * (EA x a * EB y b * EC z c)).operatorTrace :=
  Iff.rfl

/-- Definition 4 (`def:tensor`): bilocal quantum correlation in the tensor product model. -/
def IsBilocalTensorCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (H_A H_BA H_BC H_C :
  Type w) (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A) (_ :
  NormedAddCommGroup H_BA) (_ : InnerProductSpace ℂ H_BA) (_ : CompleteSpace H_BA) (_ :
  NormedAddCommGroup H_BC) (_ : InnerProductSpace ℂ H_BC) (_ : CompleteSpace H_BC) (_ :
  NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : CompleteSpace H_C) (EA : X → A → H_A
  →L[ℂ] H_A) (EB : Y → B → HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) (EC : Z → C
  → H_C →L[ℂ] H_C) (σ_ABA : HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA) (σ_BCC :
  HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C), IsBilocalTensorRealization p EA EB EC
  σ_ABA σ_BCC

/-- Pointwise equivalence characterization of `IsBilocalTensorCorrelation`. -/
@[simp] theorem isBilocalTensorCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (H_A H_BA H_BC H_C : Type w) (_ :
  NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A) (_ :
  NormedAddCommGroup H_BA) (_ : InnerProductSpace ℂ H_BA) (_ : CompleteSpace H_BA) (_ :
  NormedAddCommGroup H_BC) (_ : InnerProductSpace ℂ H_BC) (_ : CompleteSpace H_BC) (_ :
  NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : CompleteSpace H_C) (EA : X → A → H_A
  →L[ℂ] H_A) (EB : Y → B → HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) (EC : Z → C
  → H_C →L[ℂ] H_C) (σ_ABA : HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA) (σ_BCC :
  HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C), IsBilocalTensorRealization p EA EB EC
  σ_ABA σ_BCC := Iff.rfl

/-- Literal norm-closed version of Definition 5 (`def:commuting`). -/
def IsBilocalCommutingNormCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (D : Type w) (_
  : CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calBA calBC calC :
  StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calBA : Set D)) (_ : IsClosed
  (calBC : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D) (EB : Y → B → D) (EC : Z → C →
  D) (ρ : WeakDual ℂ D), IsBilocalCommutingNormRealization p calA calBA calBC calC EA EB EC ρ

/-- Pointwise equivalence characterization of `IsBilocalCommutingNormCorrelation`. -/
@[simp] theorem isBilocalCommutingNormCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calBA calBC calC :
  StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calBA : Set D)) (_ : IsClosed
  (calBC : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D) (EB : Y → B → D) (EC : Z → C →
  D) (ρ : WeakDual ℂ D), IsBilocalCommutingNormRealization p calA calBA calBC calC EA EB EC ρ :=
  Iff.rfl

/-- Sharp GNS-WOT-closure formulation of Definition 5 (`def:commuting`). -/
def IsBilocalCommutingCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calBA calBC calB calC :
  StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calBA : Set D)) (_ : IsClosed
  (calBC : Set D)) (_ : IsClosed (calB : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D)
  (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D),
  IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ

/-- Pointwise equivalence characterization of `IsBilocalCommutingCorrelation`. -/
@[simp] theorem isBilocalCommutingCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (D : Type w) (_ : CStarAlgebra
  D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calBA calBC calB calC : StarSubalgebra ℂ
  D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calBA : Set D)) (_ : IsClosed (calBC : Set D))
  (_ : IsClosed (calB : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D) (EB : Y → B → D)
  (EC : Z → C → D) (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D),
  IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ := Iff.rfl

private lemma bilocalCommutingRealization_of_norm {p : X → Y → Z → A → B → C → ℝ} {D : Type*}
  [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] {calA calBA calBC calC : StarSubalgebra ℂ
  D} {EA : X → A → D} {EB : Y → B → D} {EC : Z → C → D} {ρ : WeakDual ℂ D} (hreal :
  IsBilocalCommutingNormRealization p calA calBA calBC calC EA EB EC ρ) : ∃ (calB : StarSubalgebra
  ℂ D) (_ : IsClosed (calB : Set D)) (hρ : ρ ∈ TauCeti.stateSpace D),
  IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ := by
  obtain ⟨hABA, hABC, hAC, hBABC, hBAC, hBCC, hEA, hEB, hEC, hρ, hcov, hp_eq⟩ := hreal
  let calB : StarSubalgebra ℂ D :=
    (StarAlgebra.adjoin ℂ ((calBA : Set D) ∪ calBC)).topologicalClosure
  let π := (stateToPositiveLinearMap ρ hρ).gnsStarAlgHom
  have hcomm_AB : ∀ a ∈ calA, ∀ b ∈ calB, Commute a b := fun a ha ↦
    commute_topologicalClosure_left (fun w hw ↦ ⟨hw.elim (hABA a ha w) (hABC a ha w),
      hw.elim (hABA (star a) (star_mem ha) w) (hABC (star a) (star_mem ha) w)⟩)
  have hcomm_BC : ∀ b ∈ calB, ∀ c ∈ calC, Commute b c := fun b hb c hc ↦
    (commute_topologicalClosure_left (fun w (hw : w ∈ (calBA : Set D) ∪ calBC) ↦
      ⟨hw.elim (fun h ↦ (hBAC w h c hc).symm) (fun h ↦ (hBCC w h c hc).symm),
       hw.elim (fun h ↦ (hBAC w h (star c) (star_mem hc)).symm)
         (fun h ↦ (hBCC w h (star c) (star_mem hc)).symm)⟩) b hb).symm
  exact ⟨calB, StarSubalgebra.isClosed_topologicalClosure _, hρ,
    fun _ hx ↦ StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inl hx)),
    fun _ hx ↦ StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inr hx)),
    hcomm_AB, hcomm_BC, hABA, hABC, hAC, hBABC, hBAC, hBCC,
    fun b hb ↦ mem_vnAdjoin_of_mem_topologicalClosure π _ hb, hEA, hEB, hEC, hcov, hp_eq⟩

/-- Every correlation in `IsBilocalCommutingNormCorrelation` lies in
`IsBilocalCommutingCorrelation`. -/
theorem IsBilocalCommutingNormCorrelation.to_isBilocalCommutingCorrelation {p : X → Y → Z → A → B
  → C → ℝ} (hp : IsBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
  IsBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, calA, calBA, calBC, calC, _, _, _, _, EA, EB, EC, ρ, hreal⟩ :=
    (isBilocalCommutingNormCorrelation_iff p).mp hp
  obtain ⟨calB, hclB, hρ, hrealB⟩ := bilocalCommutingRealization_of_norm hreal
  exact (isBilocalCommutingCorrelation_iff p).mpr
    ⟨D, inferInstance, inferInstance, inferInstance, calA, calBA, calBC, calB, calC,
      inferInstance, inferInstance, inferInstance, hclB, inferInstance, EA, EB, EC, ρ, hρ, hrealB⟩

/-- In finite dimensions, GNS-WOT closure of `s` equals the image of `topologicalClosure`. -/
theorem mem_gnsAdjoin_iff_mem_topologicalClosure_adjoin_of_finiteDimensional {D : Type*}
  [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [FiniteDimensional ℂ D] (s : Set D) (ρ :
  WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D) (b : D) : ((stateToPositiveLinearMap ρ
  hρ).gnsStarAlgHom b ∈ VonNeumannAlgebra.adjoin ((stateToPositiveLinearMap ρ hρ).gnsStarAlgHom ''
  s)) ↔ (stateToPositiveLinearMap ρ hρ).gnsStarAlgHom b ∈ ((StarAlgebra.adjoin ℂ
  s).topologicalClosure.map (stateToPositiveLinearMap ρ hρ).gnsStarAlgHom : Set
  ((stateToPositiveLinearMap ρ hρ).GNS →L[ℂ] (stateToPositiveLinearMap ρ hρ).GNS)) := by
  let ω := stateToPositiveLinearMap ρ hρ; let π := ω.gnsStarAlgHom
  let calB : StarSubalgebra ℂ D := (StarAlgebra.adjoin ℂ s).topologicalClosure
  let S : StarSubalgebra ℂ (ω.GNS →L[ℂ] ω.GNS) := calB.map π
  have hfd_S : FiniteDimensional ℂ S := FiniteDimensional.of_surjective
    ((π.toAlgHom.toLinearMap.comp calB.toSubalgebra.toSubmodule.subtype).codRestrict
      S.toSubalgebra.toSubmodule (fun x ↦ ⟨x.1, x.2, rfl⟩))
    (by rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  let M : VonNeumannAlgebra ω.GNS := S.toVonNeumannAlgebraOfFiniteDimensional
  constructor
  · intro hmem
    have hle : VonNeumannAlgebra.adjoin (π '' s) ≤ M := VonNeumannAlgebra.adjoin_le_iff.mpr <| by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ s hx), rfl⟩
    exact hle hmem
  · rintro ⟨x, hx, hEq⟩
    change π b ∈ VonNeumannAlgebra.adjoin (π '' s); rw [← hEq]
    exact mem_vnAdjoin_of_mem_topologicalClosure π s hx

/-- Corollary 6 (`cor:reduced`): reduced bilocal correlation model. -/
def IsBilocalReducedCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calB calC : StarSubalgebra ℂ
  D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calB : Set D)) (_ : IsClosed (calC : Set D)) (EA
  : X → A → D) (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D), IsBilocalReducedRealization p
  calA calB calC EA EB EC ρ

/-- Pointwise equivalence characterization of `IsBilocalReducedCorrelation`. -/
@[simp] theorem isBilocalReducedCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (D : Type w) (_ : CStarAlgebra D)
  (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calB calC : StarSubalgebra ℂ D) (_ : IsClosed
  (calA : Set D)) (_ : IsClosed (calB : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D) (EB
  : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D), IsBilocalReducedRealization p calA calB calC
  EA EB EC ρ := Iff.rfl

/-- Corollary 7 (`cor:mixed`): mixed bilocal correlation model. -/
def IsBilocalMixedCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (H_ABA H_BCC : Type w)
  (_ : NormedAddCommGroup H_ABA) (_ : InnerProductSpace ℂ H_ABA) (_ : CompleteSpace H_ABA) (_ :
  NormedAddCommGroup H_BCC) (_ : InnerProductSpace ℂ H_BCC) (_ : CompleteSpace H_BCC) (calA calBA
  : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)) (calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)) (_ :
  IsClosed (calA : Set (H_ABA →L[ℂ] H_ABA))) (_ : IsClosed (calBA : Set (H_ABA →L[ℂ] H_ABA))) (_ :
  IsClosed (calBC : Set (H_BCC →L[ℂ] H_BCC))) (_ : IsClosed (calC : Set (H_BCC →L[ℂ] H_BCC))) (EA
  : X → A → H_ABA →L[ℂ] H_ABA) (EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ
  H_ABA H_BCC) (EC : Z → C → H_BCC →L[ℂ] H_BCC) (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ]
  H_BCC), IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC

/-- Pointwise equivalence characterization of `IsBilocalMixedCorrelation`. -/
@[simp] theorem isBilocalMixedCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (H_ABA H_BCC : Type w) (_ :
  NormedAddCommGroup H_ABA) (_ : InnerProductSpace ℂ H_ABA) (_ : CompleteSpace H_ABA) (_ :
  NormedAddCommGroup H_BCC) (_ : InnerProductSpace ℂ H_BCC) (_ : CompleteSpace H_BCC) (calA calBA
  : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)) (calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)) (_ :
  IsClosed (calA : Set (H_ABA →L[ℂ] H_ABA))) (_ : IsClosed (calBA : Set (H_ABA →L[ℂ] H_ABA))) (_ :
  IsClosed (calBC : Set (H_BCC →L[ℂ] H_BCC))) (_ : IsClosed (calC : Set (H_BCC →L[ℂ] H_BCC))) (EA
  : X → A → H_ABA →L[ℂ] H_ABA) (EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ
  H_ABA H_BCC) (EC : Z → C → H_BCC →L[ℂ] H_BCC) (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ]
  H_BCC), IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC := Iff.rfl

/-- Corollary 8 (`cor:renou-xu`): Renou–Xu commuting-projections bilocal model. -/
def IsBilocalRenouXuCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (H : Type w) (_ :
  NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (P Q : H →L[ℂ] H) (EA :
  X → A → H →L[ℂ] H) (EB : Y → B → H →L[ℂ] H) (EC : Z → C → H →L[ℂ] H),
  IsBilocalRenouXuRealization p P Q EA EB EC

/-- Pointwise equivalence characterization of `IsBilocalRenouXuCorrelation`. -/
@[simp] theorem isBilocalRenouXuCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (H : Type w) (_ :
  NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (P Q : H →L[ℂ] H) (EA :
  X → A → H →L[ℂ] H) (EB : Y → B → H →L[ℂ] H) (EC : Z → C → H →L[ℂ] H),
  IsBilocalRenouXuRealization p P Q EA EB EC := Iff.rfl

/-! #### Full Finite-Dimensional Model Predicates (Corollary 9) -/

/-- Full finite-dimensional bilocal tensor-product model. -/
def IsFiniteDimBilocalTensorCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (H_A H_BA H_BC
  H_C : Type w) (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A)
  (_ : FiniteDimensional ℂ H_A) (_ : NormedAddCommGroup H_BA) (_ : InnerProductSpace ℂ H_BA) (_ :
  CompleteSpace H_BA) (_ : FiniteDimensional ℂ H_BA) (_ : NormedAddCommGroup H_BC) (_ :
  InnerProductSpace ℂ H_BC) (_ : CompleteSpace H_BC) (_ : FiniteDimensional ℂ H_BC) (_ :
  NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : CompleteSpace H_C) (_ :
  FiniteDimensional ℂ H_C) (EA : X → A → H_A →L[ℂ] H_A) (EB : Y → B → HilbertTensor ℂ H_BA H_BC
  →L[ℂ] HilbertTensor ℂ H_BA H_BC) (EC : Z → C → H_C →L[ℂ] H_C) (σ_ABA : HilbertTensor ℂ H_A H_BA
  →L[ℂ] HilbertTensor ℂ H_A H_BA) (σ_BCC : HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC
  H_C), IsBilocalTensorRealization p EA EB EC σ_ABA σ_BCC

/-- Equivalence characterization of `IsFiniteDimBilocalTensorCorrelation`. -/
@[simp] theorem isFiniteDimBilocalTensorCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (H_A H_BA H_BC H_C : Type
  w) (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A) (_ :
  FiniteDimensional ℂ H_A) (_ : NormedAddCommGroup H_BA) (_ : InnerProductSpace ℂ H_BA) (_ :
  CompleteSpace H_BA) (_ : FiniteDimensional ℂ H_BA) (_ : NormedAddCommGroup H_BC) (_ :
  InnerProductSpace ℂ H_BC) (_ : CompleteSpace H_BC) (_ : FiniteDimensional ℂ H_BC) (_ :
  NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : CompleteSpace H_C) (_ :
  FiniteDimensional ℂ H_C) (EA : X → A → H_A →L[ℂ] H_A) (EB : Y → B → HilbertTensor ℂ H_BA H_BC
  →L[ℂ] HilbertTensor ℂ H_BA H_BC) (EC : Z → C → H_C →L[ℂ] H_C) (σ_ABA : HilbertTensor ℂ H_A H_BA
  →L[ℂ] HilbertTensor ℂ H_A H_BA) (σ_BCC : HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC
  H_C), IsBilocalTensorRealization p EA EB EC σ_ABA σ_BCC := Iff.rfl

/-- Full finite-dimensional norm-closed commuting bilocal model. -/
def IsFiniteDimBilocalCommutingNormCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (D :
  Type w) (_ : CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (_ : FiniteDimensional
  ℂ D) (calA calBA calBC calC : StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed
  (calBA : Set D)) (_ : IsClosed (calBC : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D)
  (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D), IsBilocalCommutingNormRealization p calA
  calBA calBC calC EA EB EC ρ

/-- Equivalence characterization of `IsFiniteDimBilocalCommutingNormCorrelation`. -/
@[simp] theorem isFiniteDimBilocalCommutingNormCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (_ : FiniteDimensional ℂ D) (calA
  calBA calBC calC : StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calBA : Set
  D)) (_ : IsClosed (calBC : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D) (EB : Y → B →
  D) (EC : Z → C → D) (ρ : WeakDual ℂ D), IsBilocalCommutingNormRealization p calA calBA calBC
  calC EA EB EC ρ := Iff.rfl

/-- Full finite-dimensional GNS-WOT commuting bilocal model. -/
def IsFiniteDimBilocalCommutingCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (D : Type
  w) (_ : CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (_ : FiniteDimensional ℂ D)
  (calA calBA calBC calB calC : StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed
  (calBA : Set D)) (_ : IsClosed (calBC : Set D)) (_ : IsClosed (calB : Set D)) (_ : IsClosed
  (calC : Set D)) (EA : X → A → D) (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D) (hρ : ρ ∈
  TauCeti.stateSpace D), IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ

/-- Equivalence characterization of `IsFiniteDimBilocalCommutingCorrelation`. -/
@[simp] theorem isFiniteDimBilocalCommutingCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (_ : FiniteDimensional ℂ D) (calA
  calBA calBC calB calC : StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calBA :
  Set D)) (_ : IsClosed (calBC : Set D)) (_ : IsClosed (calB : Set D)) (_ : IsClosed (calC : Set
  D)) (EA : X → A → D) (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D) (hρ : ρ ∈
  TauCeti.stateSpace D), IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ
  := Iff.rfl

/-- In finite dimensions (`FiniteDimensional ℂ D`), the GNS-WOT commuting bilocal model
coincides with the literal norm-closed commuting bilocal model. -/
theorem isFiniteDimBilocalCommutingCorrelation_iff_norm (p : X → Y → Z → A → B → C → ℝ) :
  IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔
  IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  constructor
  · rintro ⟨D, _, _, _, _, calA, calBA, calBC, calB, calC, _, _, _, _, _,
      EA, EB, EC, ρ, hρ, _, _, _, _, hABA, hABC, hAC, hBABC, hBAC, hBCC,
      hGNS, hEA, hEB, hEC, hcov, hp_eq⟩
    let ω := stateToPositiveLinearMap ρ hρ; let π := ω.gnsStarAlgHom; let Ω := ω.gnsVector
    have hfd_GNS : FiniteDimensional ℂ ω.GNS := by
      have _ := LinearMap.finiteDimensional_range ω.toGNS.toLinearMap
      have htop : LinearMap.range ω.toGNS.toLinearMap = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦
        (Submodule.isClosed_of_finiteDimensional _).closure_subset (by
          change v ∈ closure (Set.range ω.toGNS); rw [ω.denseRange_toGNS.closure_range]; trivial)
      exact (LinearEquiv.ofTop _ htop).finiteDimensional
    let σ_op := InnerProductSpace.rankOne ℂ Ω Ω
    have hσ_op := isDensityOperator_rankOne (norm_gnsVector_stateToPositiveLinearMap ρ hρ)
    let ρ' := densityState σ_op hσ_op
    have hρ'_eq (d : D) : ρ' (π d) = ρ d := by
      rw [densityState_apply, operatorTrace_rankOne_mul, inner_gnsVector_gnsStarAlgHom]
    have hclosed_map (S : StarSubalgebra ℂ D) :
        IsClosed ((S.map π : StarSubalgebra ℂ _) : Set (ω.GNS →L[ℂ] ω.GNS)) := by
      have : FiniteDimensional ℂ (S.map π).toSubalgebra.toSubmodule :=
        FiniteDimensional.of_surjective
          ((π.toAlgHom.toLinearMap.comp S.toSubalgebra.toSubmodule.subtype).codRestrict
            (S.map π).toSubalgebra.toSubmodule (fun x ↦ ⟨x.1, x.2, rfl⟩))
          (by rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
      exact Submodule.isClosed_of_finiteDimensional (S.map π).toSubalgebra.toSubmodule
    have hcomm_map {S₁ S₂ : StarSubalgebra ℂ D} (h : ∀ u ∈ S₁, ∀ v ∈ S₂, Commute u v) :
        ∀ u ∈ S₁.map π, ∀ v ∈ S₂.map π, Commute u v := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, (h u hu v hv).eq]
    have hEB' : ∀ y, IsSubalgebraPOVM ((StarAlgebra.adjoin ℂ
        (((calBA.map π : StarSubalgebra ℂ _) : Set (ω.GNS →L[ℂ] ω.GNS)) ∪
          (calBC.map π : StarSubalgebra ℂ _))).topologicalClosure :
        Set (ω.GNS →L[ℂ] ω.GNS)) (fun b ↦ π (EB y b)) := fun y ↦ by
      refine ⟨(hEB y).isPOVM.map_starAlgHom π, fun b ↦ ?_⟩
      obtain ⟨x, hx, hEq⟩ := (mem_gnsAdjoin_iff_mem_topologicalClosure_adjoin_of_finiteDimensional
        ((calBA : Set D) ∪ calBC) ρ hρ (EB y b)).mp (hGNS (EB y b) ((hEB y).mem b))
      let T : StarSubalgebra ℂ (ω.GNS →L[ℂ] ω.GNS) := (StarAlgebra.adjoin ℂ
        (((calBA.map π : StarSubalgebra ℂ _) : Set (ω.GNS →L[ℂ] ω.GNS)) ∪
          (calBC.map π : StarSubalgebra ℂ _))).topologicalClosure
      change π (EB y b) ∈ T; change π x = π (EB y b) at hEq; rw [← hEq]
      exact (StarSubalgebra.topologicalClosure_minimal
        (StarAlgebra.adjoin_le_iff.mpr fun w (hw : w ∈ (calBA : Set D) ∪ calBC) ↦
          StarSubalgebra.le_topologicalClosure _ <| StarAlgebra.subset_adjoin ℂ _ <|
            hw.elim (fun h ↦ Or.inl ⟨w, h, rfl⟩) (fun h ↦ Or.inr ⟨w, h, rfl⟩))
        ((StarSubalgebra.isClosed_topologicalClosure _).preimage (starAlgHom_continuous π)) :
        _ ≤ T.comap π) hx
    refine ⟨ω.GNS →L[ℂ] ω.GNS, inferInstance, inferInstance, inferInstance,
      (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := ω.GNS) (F' := ω.GNS)).finiteDimensional,
      calA.map π, calBA.map π, calBC.map π, calC.map π, hclosed_map calA, hclosed_map calBA,
      hclosed_map calBC, hclosed_map calC, fun x a ↦ π (EA x a), fun y b ↦ π (EB y b),
      fun z c ↦ π (EC z c), ρ', hcomm_map hABA, hcomm_map hABC, hcomm_map hAC, hcomm_map hBABC,
      hcomm_map hBAC, hcomm_map hBCC,
      fun x ↦ ⟨(hEA x).isPOVM.map_starAlgHom π, fun a ↦ ⟨EA x a, (hEA x).mem a, rfl⟩⟩, hEB',
      fun z ↦ ⟨(hEC z).isPOVM.map_starAlgHom π, fun c ↦ ⟨EC z c, (hEC z).mem c, rfl⟩⟩,
      densityState_mem_stateSpace σ_op hσ_op, ?_, fun x y z a b c ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨bA, hbA, rfl⟩ _ ⟨bC, hbC, rfl⟩ _ ⟨c, hc, rfl⟩
      change ρ' (π a * π bA * π bC * π c) = ρ' (π a * π bA) * ρ' (π bC * π c)
      simp only [← map_mul, hρ'_eq]; exact hcov a ha bA hbA bC hbC c hc
    · dsimp only; rw [hp_eq, ← hρ'_eq, ← map_mul, ← map_mul]
  · rintro ⟨D, _, _, _, hfd, calA, calBA, calBC, calC, _, _, _, _, EA, EB, EC, ρ, hreal⟩
    obtain ⟨calB, hclB, hρ, hrealB⟩ := bilocalCommutingRealization_of_norm hreal
    exact ⟨D, inferInstance, inferInstance, inferInstance, hfd, calA, calBA, calBC, calB, calC,
      inferInstance, inferInstance, inferInstance, hclB, inferInstance, EA, EB, EC, ρ, hρ, hrealB⟩

/-- Full finite-dimensional reduced bilocal model. -/
def IsFiniteDimBilocalReducedCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (D : Type w)
  (_ : CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (_ : FiniteDimensional ℂ D)
  (calA calB calC : StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calB : Set
  D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D) (EB : Y → B → D) (EC : Z → C → D) (ρ :
  WeakDual ℂ D), IsBilocalReducedRealization p calA calB calC EA EB EC ρ

/-- Equivalence characterization of `IsFiniteDimBilocalReducedCorrelation`. -/
@[simp] theorem isFiniteDimBilocalReducedCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (_ : FiniteDimensional ℂ D) (calA
  calB calC : StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calB : Set D)) (_ :
  IsClosed (calC : Set D)) (EA : X → A → D) (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D),
  IsBilocalReducedRealization p calA calB calC EA EB EC ρ := Iff.rfl

/-- Full finite-dimensional mixed bilocal model. -/
def IsFiniteDimBilocalMixedCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (H_ABA H_BCC :
  Type w) (_ : NormedAddCommGroup H_ABA) (_ : InnerProductSpace ℂ H_ABA) (_ : CompleteSpace H_ABA)
  (_ : FiniteDimensional ℂ H_ABA) (_ : NormedAddCommGroup H_BCC) (_ : InnerProductSpace ℂ H_BCC)
  (_ : CompleteSpace H_BCC) (_ : FiniteDimensional ℂ H_BCC) (calA calBA : StarSubalgebra ℂ (H_ABA
  →L[ℂ] H_ABA)) (calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)) (_ : IsClosed (calA : Set
  (H_ABA →L[ℂ] H_ABA))) (_ : IsClosed (calBA : Set (H_ABA →L[ℂ] H_ABA))) (_ : IsClosed (calBC :
  Set (H_BCC →L[ℂ] H_BCC))) (_ : IsClosed (calC : Set (H_BCC →L[ℂ] H_BCC))) (EA : X → A → H_ABA
  →L[ℂ] H_ABA) (EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC) (EC :
  Z → C → H_BCC →L[ℂ] H_BCC) (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ] H_BCC),
  IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC

/-- Equivalence characterization of `IsFiniteDimBilocalMixedCorrelation`. -/
@[simp] theorem isFiniteDimBilocalMixedCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (H_ABA H_BCC : Type w) (_ :
  NormedAddCommGroup H_ABA) (_ : InnerProductSpace ℂ H_ABA) (_ : CompleteSpace H_ABA) (_ :
  FiniteDimensional ℂ H_ABA) (_ : NormedAddCommGroup H_BCC) (_ : InnerProductSpace ℂ H_BCC) (_ :
  CompleteSpace H_BCC) (_ : FiniteDimensional ℂ H_BCC) (calA calBA : StarSubalgebra ℂ (H_ABA →L[ℂ]
  H_ABA)) (calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)) (_ : IsClosed (calA : Set (H_ABA
  →L[ℂ] H_ABA))) (_ : IsClosed (calBA : Set (H_ABA →L[ℂ] H_ABA))) (_ : IsClosed (calBC : Set
  (H_BCC →L[ℂ] H_BCC))) (_ : IsClosed (calC : Set (H_BCC →L[ℂ] H_BCC))) (EA : X → A → H_ABA →L[ℂ]
  H_ABA) (EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC) (EC : Z → C
  → H_BCC →L[ℂ] H_BCC) (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ] H_BCC),
  IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC := Iff.rfl

/-- Full finite-dimensional Renou–Xu bilocal model. -/
def IsFiniteDimBilocalRenouXuCorrelation (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (H : Type w)
  (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (_ :
  FiniteDimensional ℂ H) (P Q : H →L[ℂ] H) (EA : X → A → H →L[ℂ] H) (EB : Y → B → H →L[ℂ] H) (EC :
  Z → C → H →L[ℂ] H), IsBilocalRenouXuRealization p P Q EA EB EC

/-- Equivalence characterization of `IsFiniteDimBilocalRenouXuCorrelation`. -/
@[simp] theorem isFiniteDimBilocalRenouXuCorrelation_iff (p : X → Y → Z → A → B → C → ℝ) :
  IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (H : Type w) (_ :
  NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (_ : FiniteDimensional ℂ
  H) (P Q : H →L[ℂ] H) (EA : X → A → H →L[ℂ] H) (EB : Y → B → H →L[ℂ] H) (EC : Z → C → H →L[ℂ] H),
  IsBilocalRenouXuRealization p P Q EA EB EC := Iff.rfl

/-! #### Local Alice/Charlie Finite-Dimensional Generated-Algebra Predicates (Corollary 9) -/

/-- Bilocal tensor-product model with finite-dimensional Alice and Charlie generated algebras. -/
def HasFiniteDimACBilocalTensor (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (H_A H_BA H_BC H_C :
  Type w) (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A) (_ :
  NormedAddCommGroup H_BA) (_ : InnerProductSpace ℂ H_BA) (_ : CompleteSpace H_BA) (_ :
  NormedAddCommGroup H_BC) (_ : InnerProductSpace ℂ H_BC) (_ : CompleteSpace H_BC) (_ :
  NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : CompleteSpace H_C) (EA : X → A → H_A
  →L[ℂ] H_A) (EB : Y → B → HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) (EC : Z → C
  → H_C →L[ℂ] H_C) (σ_ABA : HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA) (σ_BCC :
  HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C), FiniteDimensional ℂ
  (povmCStarSubalgebra EA) ∧ FiniteDimensional ℂ (povmCStarSubalgebra EC) ∧
  IsBilocalTensorRealization p EA EB EC σ_ABA σ_BCC

/-- Equivalence characterization of `HasFiniteDimACBilocalTensor`. -/
@[simp] theorem hasFiniteDimACBilocalTensor_iff (p : X → Y → Z → A → B → C → ℝ) :
  HasFiniteDimACBilocalTensor.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (H_A H_BA H_BC H_C : Type w) (_ :
  NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A) (_ :
  NormedAddCommGroup H_BA) (_ : InnerProductSpace ℂ H_BA) (_ : CompleteSpace H_BA) (_ :
  NormedAddCommGroup H_BC) (_ : InnerProductSpace ℂ H_BC) (_ : CompleteSpace H_BC) (_ :
  NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : CompleteSpace H_C) (EA : X → A → H_A
  →L[ℂ] H_A) (EB : Y → B → HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) (EC : Z → C
  → H_C →L[ℂ] H_C) (σ_ABA : HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA) (σ_BCC :
  HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C), FiniteDimensional ℂ
  (povmCStarSubalgebra EA) ∧ FiniteDimensional ℂ (povmCStarSubalgebra EC) ∧
  IsBilocalTensorRealization p EA EB EC σ_ABA σ_BCC := Iff.rfl

/-- Commuting-observables bilocal model with finite-dimensional Alice and Charlie algebras. -/
def HasFiniteDimACBilocalCommuting (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calBA calBC calB calC :
  StarSubalgebra ℂ D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calBA : Set D)) (_ : IsClosed
  (calBC : Set D)) (_ : IsClosed (calB : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D)
  (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D),
  FiniteDimensional ℂ (povmCStarSubalgebra EA) ∧ FiniteDimensional ℂ (povmCStarSubalgebra EC) ∧
  IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ

/-- Equivalence characterization of `HasFiniteDimACBilocalCommuting`. -/
@[simp] theorem hasFiniteDimACBilocalCommuting_iff (p : X → Y → Z → A → B → C → ℝ) :
  HasFiniteDimACBilocalCommuting.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (D : Type w) (_ : CStarAlgebra
  D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calBA calBC calB calC : StarSubalgebra ℂ
  D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calBA : Set D)) (_ : IsClosed (calBC : Set D))
  (_ : IsClosed (calB : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D) (EB : Y → B → D)
  (EC : Z → C → D) (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D), FiniteDimensional ℂ
  (povmCStarSubalgebra EA) ∧ FiniteDimensional ℂ (povmCStarSubalgebra EC) ∧
  IsBilocalCommutingRealization p calA calBA calBC calB calC EA EB EC ρ hρ := Iff.rfl

/-- Reduced bilocal model with finite-dimensional Alice and Charlie generated algebras. -/
def HasFiniteDimACBilocalReduced (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (D : Type w) (_ :
  CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calB calC : StarSubalgebra ℂ
  D) (_ : IsClosed (calA : Set D)) (_ : IsClosed (calB : Set D)) (_ : IsClosed (calC : Set D)) (EA
  : X → A → D) (EB : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D), FiniteDimensional ℂ
  (povmCStarSubalgebra EA) ∧ FiniteDimensional ℂ (povmCStarSubalgebra EC) ∧
  IsBilocalReducedRealization p calA calB calC EA EB EC ρ

/-- Equivalence characterization of `HasFiniteDimACBilocalReduced`. -/
@[simp] theorem hasFiniteDimACBilocalReduced_iff (p : X → Y → Z → A → B → C → ℝ) :
  HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (D : Type w) (_ : CStarAlgebra D)
  (_ : PartialOrder D) (_ : StarOrderedRing D) (calA calB calC : StarSubalgebra ℂ D) (_ : IsClosed
  (calA : Set D)) (_ : IsClosed (calB : Set D)) (_ : IsClosed (calC : Set D)) (EA : X → A → D) (EB
  : Y → B → D) (EC : Z → C → D) (ρ : WeakDual ℂ D), FiniteDimensional ℂ (povmCStarSubalgebra EA) ∧
  FiniteDimensional ℂ (povmCStarSubalgebra EC) ∧ IsBilocalReducedRealization p calA calB calC EA
  EB EC ρ := Iff.rfl

/-- Mixed bilocal model with finite-dimensional Alice and Charlie generated algebras. -/
def HasFiniteDimACBilocalMixed (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (H_ABA H_BCC : Type w)
  (_ : NormedAddCommGroup H_ABA) (_ : InnerProductSpace ℂ H_ABA) (_ : CompleteSpace H_ABA) (_ :
  NormedAddCommGroup H_BCC) (_ : InnerProductSpace ℂ H_BCC) (_ : CompleteSpace H_BCC) (calA calBA
  : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)) (calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)) (_ :
  IsClosed (calA : Set (H_ABA →L[ℂ] H_ABA))) (_ : IsClosed (calBA : Set (H_ABA →L[ℂ] H_ABA))) (_ :
  IsClosed (calBC : Set (H_BCC →L[ℂ] H_BCC))) (_ : IsClosed (calC : Set (H_BCC →L[ℂ] H_BCC))) (EA
  : X → A → H_ABA →L[ℂ] H_ABA) (EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ
  H_ABA H_BCC) (EC : Z → C → H_BCC →L[ℂ] H_BCC) (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ]
  H_BCC), FiniteDimensional ℂ (povmCStarSubalgebra EA) ∧ FiniteDimensional ℂ (povmCStarSubalgebra
  EC) ∧ IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC

/-- Equivalence characterization of `HasFiniteDimACBilocalMixed`. -/
@[simp] theorem hasFiniteDimACBilocalMixed_iff (p : X → Y → Z → A → B → C → ℝ) :
  HasFiniteDimACBilocalMixed.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (H_ABA H_BCC : Type w) (_ :
  NormedAddCommGroup H_ABA) (_ : InnerProductSpace ℂ H_ABA) (_ : CompleteSpace H_ABA) (_ :
  NormedAddCommGroup H_BCC) (_ : InnerProductSpace ℂ H_BCC) (_ : CompleteSpace H_BCC) (calA calBA
  : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)) (calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)) (_ :
  IsClosed (calA : Set (H_ABA →L[ℂ] H_ABA))) (_ : IsClosed (calBA : Set (H_ABA →L[ℂ] H_ABA))) (_ :
  IsClosed (calBC : Set (H_BCC →L[ℂ] H_BCC))) (_ : IsClosed (calC : Set (H_BCC →L[ℂ] H_BCC))) (EA
  : X → A → H_ABA →L[ℂ] H_ABA) (EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ
  H_ABA H_BCC) (EC : Z → C → H_BCC →L[ℂ] H_BCC) (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ]
  H_BCC), FiniteDimensional ℂ (povmCStarSubalgebra EA) ∧ FiniteDimensional ℂ (povmCStarSubalgebra
  EC) ∧ IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC := Iff.rfl

/-- Renou–Xu bilocal model with finite-dimensional Alice and Charlie generated algebras. -/
def HasFiniteDimACBilocalRenouXu (p : X → Y → Z → A → B → C → ℝ) : Prop := ∃ (H : Type w) (_ :
  NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (P Q : H →L[ℂ] H) (EA :
  X → A → H →L[ℂ] H) (EB : Y → B → H →L[ℂ] H) (EC : Z → C → H →L[ℂ] H), FiniteDimensional ℂ
  (povmCStarSubalgebra EA) ∧ FiniteDimensional ℂ (povmCStarSubalgebra EC) ∧
  IsBilocalRenouXuRealization p P Q EA EB EC

/-- Equivalence characterization of `HasFiniteDimACBilocalRenouXu`. -/
@[simp] theorem hasFiniteDimACBilocalRenouXu_iff (p : X → Y → Z → A → B → C → ℝ) :
  HasFiniteDimACBilocalRenouXu.{uX, uY, uZ, uA, uB, uC, w} p ↔ ∃ (H : Type w) (_ :
  NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (P Q : H →L[ℂ] H) (EA :
  X → A → H →L[ℂ] H) (EB : Y → B → H →L[ℂ] H) (EC : Z → C → H →L[ℂ] H), FiniteDimensional ℂ
  (povmCStarSubalgebra EA) ∧ FiniteDimensional ℂ (povmCStarSubalgebra EC) ∧
  IsBilocalRenouXuRealization p P Q EA EB EC := Iff.rfl

/-! #### Conditional Probability Sanity Lemmas -/

/-- Every entry `p x y z a b c` of a reduced bilocal correlation is nonnegative. -/
theorem nonneg_of_isBilocalReducedCorrelation {p : X → Y → Z → A → B → C → ℝ} (hp :
  IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) (x : X) (y : Y) (z : Z) (a : A) (b :
  B) (c : C) : 0 ≤ p x y z a b c := by
  obtain ⟨D, _, _, _, calA, calB, calC, _, _, _, EA, EB, EC, ρ,
    hAB, hBC, hAC, hEA, hEB, hEC, hρ, _, hp_eq⟩ := (isBilocalReducedCorrelation_iff p).mp hp
  have h1 := (hAB _ ((hEA x).mem a) _ ((hEB y).mem b)).mul_nonneg
    ((hEA x).isPOVM.nonneg a) ((hEB y).isPOVM.nonneg b)
  have h2 : Commute (EA x a * EB y b) (EC z c) :=
    (hAC _ ((hEA x).mem a) _ ((hEC z).mem c)).mul_left (hBC _ ((hEB y).mem b) _ ((hEC z).mem c))
  have hc : (0 : ℂ) ≤ (p x y z a b c : ℂ) := by
    rw [hp_eq]
    exact TauCeti.map_nonneg_of_mem_stateSpace hρ (h2.mul_nonneg h1 ((hEC z).isPOVM.nonneg c))
  exact (Complex.nonneg_iff.mp hc).1

/-- For every triple `(x, y, z)`, the entries of a reduced bilocal correlation sum to `1`. -/
theorem sum_eq_one_of_isBilocalReducedCorrelation {p : X → Y → Z → A → B → C → ℝ} (hp :
  IsBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) (x : X) (y : Y) (z : Z) : ∑ a : A, ∑
  b : B, ∑ c : C, p x y z a b c = 1 := by
  obtain ⟨D, _, _, _, calA, calB, calC, _, _, _, EA, EB, EC, ρ,
    _, _, _, hEA, hEB, hEC, hρ, _, hp_eq⟩ := (isBilocalReducedCorrelation_iff p).mp hp
  apply Complex.ofReal_injective; push_cast
  simp_rw [hp_eq, ← map_sum, ← Finset.mul_sum, (hEC z).isPOVM.sum_eq_one, mul_one,
    ← Finset.mul_sum, (hEB y).isPOVM.sum_eq_one, mul_one, (hEA x).isPOVM.sum_eq_one,
    TauCeti.map_one_of_mem_stateSpace hρ]

end BilocalModels

end Papers.arxiv_2212_11299
