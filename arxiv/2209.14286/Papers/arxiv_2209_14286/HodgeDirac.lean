module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schmidhuber, Seth Lloyd,
   "Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis",
   arXiv:2209.14286, https://arxiv.org/abs/2209.14286, DOI:
   https://doi.org/10.1103/PRXQuantum.4.040349. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2209_14286.SimplicialHomology
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian

/-!
# Combinatorial Hodge Laplacian, Discrete Hodge Theorem, and Dirac Operator

Formalization of Section 2.B–2.C (eqs. (246)–(292)) of Schmidhuber and Lloyd,
*Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis*
(`arXiv:2209.14286`): the simplicial chain Hilbert spaces `ℋ_k(S)`, the combinatorial Hodge
Laplacian `Δ_k = ∂_k* ∂_k + ∂_{k+1} ∂_{k+1}*`, the discrete Hodge theorem
`H_k ≅ ker Δ_k` (`β_k = dim ker Δ_k`), the self-adjoint Dirac operator `B = ∂ + ∂†` with
`B* B = B² = Δ` and `ker B = ker Δ`, and the `n`-sparsity of `∂_k` and `B`.

## Main definitions

* `Papers.arxiv_2209_14286.ChainHilbert`: the `k`-simplex Hilbert space `ℋ_k(S)`.
* `Papers.arxiv_2209_14286.boundaryCLM`: the simplicial boundary operator `∂_{k+1}` on
  `ℋ_{k+1}(S)`.
* `Papers.arxiv_2209_14286.hodgeLaplacian`: the combinatorial Hodge Laplacian `Δ_k` via
  `ContinuousLinearMap.hodgeLaplacian`.
* `Papers.arxiv_2209_14286.TotalChainHilbert`, `Papers.arxiv_2209_14286.totalBoundaryCLM`,
  `Papers.arxiv_2209_14286.totalCoboundaryCLM`, `Papers.arxiv_2209_14286.diracOperator`,
  `Papers.arxiv_2209_14286.totalHodgeLaplacian`.

## Main results

* `Papers.arxiv_2209_14286.finrank_ker_hodgeLaplacian_eq_bettiNumber`: eqs. (248) & (264),
  `dim ker Δ_k = β_k(K)`.
* `Papers.arxiv_2209_14286.isSelfAdjoint_diracOperator`,
  `Papers.arxiv_2209_14286.diracOperator_sq_eq_totalHodgeLaplacian`,
  `Papers.arxiv_2209_14286.ker_diracOperator_eq_ker_totalHodgeLaplacian`: eqs. (284)–(292),
  `B† = B`, `B* B = B² = Δ`, and `ker B = ker Δ`.
* `Papers.arxiv_2209_14286.boundary_col_sparsity`,
  `Papers.arxiv_2209_14286.boundary_row_sparsity`, and
  `Papers.arxiv_2209_14286.dirac_sparsity`: `n`-sparsity bounds of `∂_k` and `B`.
-/

public section

namespace Papers.arxiv_2209_14286

open scoped InnerProductSpace

section HodgeAndDirac

variable {V : Type*} [Fintype V] [LinearOrder V] (K : AbstractSimplicialComplex V)

/-- Finite-type instance on `k`-cells of a simplicial complex on a finite vertex set. -/
noncomputable local instance instFintypeRealizationCell (k : ℕ) :
    Fintype (AbstractSimplicialComplex.RealizationCell K k) :=
  Fintype.ofEquiv _ (realizationCellEquivKSimplices K k).symm

/-- The Hilbert space `ℋ_k(K)` spanned by orthonormal computational basis states indexed by the
`k`-simplices of `K`. -/
abbrev ChainHilbert (k : ℕ) :=
  EuclideanSpace ℂ (AbstractSimplicialComplex.RealizationCell K k)

/-- Linear equivalence between `ChainHilbert K k` and `TauCeti.OrderedSimplicialChain K ℂ k`. -/
noncomputable def chainHilbertEquivOrderedChain (k : ℕ) :
    ChainHilbert K k ≃ₗ[ℂ] TauCeti.OrderedSimplicialChain K ℂ k :=
  (WithLp.linearEquiv 2 ℂ _).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm

/-- The continuous linear simplicial boundary map `∂_{k+1} : ℋ_{k+1}(K) →L[ℂ] ℋ_k(K)`. -/
noncomputable def boundaryCLM (k : ℕ) : ChainHilbert K (k + 1) →L[ℂ] ChainHilbert K k :=
  ((chainHilbertEquivOrderedChain K k).symm.toLinearMap.comp
    ((TauCeti.OrderedSimplicialChain.boundary (K := K) ℂ k).comp
      (chainHilbertEquivOrderedChain K (k + 1)).toLinearMap)).toContinuousLinearMap

/-- Boundary of a boundary vanishes: `∂_{k+1} ∘ ∂_{k+2} = 0`. -/
theorem boundaryCLM_comp_boundaryCLM (k : ℕ) :
    (boundaryCLM K k).comp (boundaryCLM K (k + 1)) = 0 := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, zero_apply, boundaryCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  have h0 :
      (TauCeti.OrderedSimplicialChain.boundary (K := K) ℂ k)
        ((TauCeti.OrderedSimplicialChain.boundary (K := K) ℂ (k + 1))
          (chainHilbertEquivOrderedChain K (k + 2) v)) = 0 := by
    have hb := TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) ℂ k
    exact LinearMap.congr_fun hb (chainHilbertEquivOrderedChain K (k + 2) v)
  rw [h0, map_zero]

/-- The combinatorial Hodge Laplacian `Δ_k = ∂_k* ∂_k + ∂_{k+1} ∂_{k+1}*` on `ℋ_k(K)`
(with `∂_0 = 0`), constructed via `ContinuousLinearMap.hodgeLaplacian`. -/
noncomputable def hodgeLaplacian : (k : ℕ) → ChainHilbert K k →L[ℂ] ChainHilbert K k
  | 0 => (boundaryCLM K 0).hodgeLaplacian (0 : ChainHilbert K 0 →L[ℂ] ChainHilbert K 0)
  | m + 1 => (boundaryCLM K (m + 1)).hodgeLaplacian (boundaryCLM K m)

/-- The Hodge Laplacian `Δ_k` is a positive Hermitian operator. -/
theorem isPositive_hodgeLaplacian (k : ℕ) : (hodgeLaplacian K k).IsPositive := by
  cases k with
  | zero => exact ContinuousLinearMap.isPositive_hodgeLaplacian _ _
  | succ m => exact ContinuousLinearMap.isPositive_hodgeLaplacian _ _

/-- The Hodge Laplacian `Δ_k` is self-adjoint. -/
theorem isSelfAdjoint_hodgeLaplacian (k : ℕ) : IsSelfAdjoint (hodgeLaplacian K k) :=
  (isPositive_hodgeLaplacian K k).isSelfAdjoint

/-- Helper for finite-dimensional Hilbert complexes: `dim ker (A A† + B† B) = dim ker B - dim im A`
whenever `B ∘ A = 0`. -/
private theorem finrank_ker_hodgeLaplacian_eq {U W₁ W₂ : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [CompleteSpace W₁] [FiniteDimensional ℂ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂] [CompleteSpace W₂]
    (A : U →L[ℂ] W₁) (B : W₁ →L[ℂ] W₂) (hBA : B.comp A = 0) :
    Module.finrank ℂ (LinearMap.ker (A.hodgeLaplacian B).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker B.toLinearMap) -
        Module.finrank ℂ (LinearMap.range A.toLinearMap) := by
  have hker : LinearMap.ker (A.hodgeLaplacian B).toLinearMap =
      (LinearMap.range A.toLinearMap)ᗮ ⊓ LinearMap.ker B.toLinearMap := by
    rw [A.ker_hodgeLaplacian B, ← ContinuousLinearMap.orthogonal_range]
  have hsub : LinearMap.range A.toLinearMap ≤ LinearMap.ker B.toLinearMap := by
    rintro _ ⟨u, rfl⟩
    exact DFunLike.congr_fun hBA u
  have hsup : ((LinearMap.range A.toLinearMap)ᗮ ⊓ LinearMap.ker B.toLinearMap) ⊔
      LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap := by
    apply le_antisymm
    · exact sup_le inf_le_right hsub
    · intro v hv
      have hp : (LinearMap.range A.toLinearMap).starProjection v ∈
          LinearMap.range A.toLinearMap :=
        (LinearMap.range A.toLinearMap).starProjection_apply_mem v
      have hBp : B ((LinearMap.range A.toLinearMap).starProjection v) = 0 := hsub hp
      have hq : v - (LinearMap.range A.toLinearMap).starProjection v ∈
          (LinearMap.range A.toLinearMap)ᗮ ⊓ LinearMap.ker B.toLinearMap :=
        ⟨(LinearMap.range A.toLinearMap).sub_starProjection_mem_orthogonal v,
          LinearMap.mem_ker.mpr (by simpa [hBp] using hv)⟩
      have hv_eq :
          v = (v - (LinearMap.range A.toLinearMap).starProjection v) +
            (LinearMap.range A.toLinearMap).starProjection v := by abel
      rw [hv_eq]
      exact Submodule.add_mem_sup hq hp
  have hinf : ((LinearMap.range A.toLinearMap)ᗮ ⊓ LinearMap.ker B.toLinearMap) ⊓
      LinearMap.range A.toLinearMap = ⊥ := by
    rw [inf_right_comm, inf_comm (LinearMap.range A.toLinearMap)ᗮ,
      Submodule.inf_orthogonal_eq_bot, bot_inf_eq]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    ((LinearMap.range A.toLinearMap)ᗮ ⊓ LinearMap.ker B.toLinearMap)
    (LinearMap.range A.toLinearMap)
  rw [hsup, hinf, finrank_bot, add_zero] at hdim
  rw [hker]
  omega

/-- **Discrete Hodge Theorem** (`main.tex:248`, `main.tex:264`):
the kernel dimension of the combinatorial Hodge Laplacian `Δ_k` equals the `k`-th Betti number
`β_k(K) = dim H_k(K; ℂ)`. -/
theorem finrank_ker_hodgeLaplacian_eq_bettiNumber (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (hodgeLaplacian K k).toLinearMap) =
      simplicialBettiNumber K ℂ k := by
  have hrange_eq : ∀ m : ℕ,
      Module.finrank ℂ (LinearMap.range (boundaryCLM K m).toLinearMap) =
        Module.finrank ℂ
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℂ m)) := by
    intro m
    let e₁ := chainHilbertEquivOrderedChain K (m + 1)
    let e₀ := chainHilbertEquivOrderedChain K m
    have hcomp :
        LinearMap.range (boundaryCLM K m).toLinearMap =
          Submodule.map e₀.symm.toLinearMap
            (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℂ m)) := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, boundaryCLM, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, ⟨e₁ x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨e₁.symm z, by simp [e₁, e₀]⟩
    rw [hcomp]
    exact LinearEquiv.finrank_map_eq e₀.symm _
  cases k with
  | zero =>
    rw [hodgeLaplacian, finrank_ker_hodgeLaplacian_eq _ _ (by simp),
      simplicialBettiNumber_zero_eq, hrange_eq 0]
    have hker0 : Module.finrank ℂ
        (LinearMap.ker (0 : ChainHilbert K 0 →L[ℂ] ChainHilbert K 0).toLinearMap) =
        simplexCount K.toPreAbstractSimplicialComplex 0 := by
      change Module.finrank ℂ (LinearMap.ker (0 : ChainHilbert K 0 →ₗ[ℂ] ChainHilbert K 0)) = _
      rw [LinearMap.ker_zero, finrank_top,
        LinearEquiv.finrank_eq (chainHilbertEquivOrderedChain K 0),
        Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
        card_realizationCell_eq_simplexCount]
    rw [hker0]
  | succ m =>
    rw [hodgeLaplacian, finrank_ker_hodgeLaplacian_eq _ _ (boundaryCLM_comp_boundaryCLM K m),
      simplicialBettiNumber_succ_eq, hrange_eq (m + 1)]
    let e₁ := chainHilbertEquivOrderedChain K (m + 1)
    let e₀ := chainHilbertEquivOrderedChain K m
    have hker_eq :
        LinearMap.ker (boundaryCLM K m).toLinearMap =
          Submodule.comap e₁.toLinearMap
            (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) ℂ m)) := by
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_comap, boundaryCLM, LinearEquiv.coe_coe]
      exact e₀.symm.map_eq_zero_iff
    have hker_dim :
        Module.finrank ℂ (LinearMap.ker (boundaryCLM K m).toLinearMap) =
          Module.finrank ℂ
            (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) ℂ m)) := by
      rw [hker_eq]
      exact (LinearEquiv.finrank_eq
        (e₁.ofSubmodule'
          (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) ℂ m))).symm).symm
    rw [hker_dim]

/-- The direct-sum Hilbert space `⨁_{k=0}^{n-1} ℋ_k(K)` of all simplices of `K`. -/
abbrev TotalChainHilbert :=
  PiLp 2 (fun k : Fin (Fintype.card V) => ChainHilbert K k.1)

/-- The total boundary operator `∂ : ⨁_k ℋ_k(K) →L[ℂ] ⨁_k ℋ_k(K)` acting by `∂_{k+1}` from
component `k + 1` into component `k`. -/
noncomputable def totalBoundaryCLM : TotalChainHilbert K →L[ℂ] TotalChainHilbert K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun k : Fin (Fintype.card V) =>
        if h : k.1 + 1 < Fintype.card V then boundaryCLM K k.1 (v ⟨k.1 + 1, h⟩) else 0
      map_add' := fun v w => by
        ext k c
        by_cases h : k.1 + 1 < Fintype.card V <;> simp [h]
      map_smul' := fun a v => by
        ext k c
        by_cases h : k.1 + 1 < Fintype.card V <;> simp [h] }

/-- Evaluation of `totalBoundaryCLM` on component `k`. -/
theorem totalBoundaryCLM_apply (v : TotalChainHilbert K) (k : Fin (Fintype.card V)) :
    (totalBoundaryCLM K v) k =
      if h : k.1 + 1 < Fintype.card V then boundaryCLM K k.1 (v ⟨k.1 + 1, h⟩) else 0 := by
  rfl

/-- The total coboundary operator `∂† : ⨁_k ℋ_k(K) →L[ℂ] ⨁_k ℋ_k(K)` acting by `∂_{m+1}†` from
component `m` into component `m + 1`. -/
noncomputable def totalCoboundaryCLM : TotalChainHilbert K →L[ℂ] TotalChainHilbert K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun ⟨j, hj⟩ =>
        match j, hj with
        | 0, _ => 0
        | m + 1, hm => ContinuousLinearMap.adjoint (boundaryCLM K m) (v ⟨m, by omega⟩)
      map_add' := fun v w => by
        ext ⟨j, hj⟩ c
        cases j <;> simp
      map_smul' := fun a v => by
        ext ⟨j, hj⟩ c
        cases j <;> simp }

/-- Evaluation of `totalCoboundaryCLM` at degree `0`. -/
theorem totalCoboundaryCLM_apply_zero (v : TotalChainHilbert K) (h0 : 0 < Fintype.card V) :
    (totalCoboundaryCLM K v) ⟨0, h0⟩ = 0 := by
  rfl

/-- Evaluation of `totalCoboundaryCLM` at degree `m + 1`. -/
theorem totalCoboundaryCLM_apply_succ (v : TotalChainHilbert K) {m : ℕ}
    (hm : m + 1 < Fintype.card V) :
    (totalCoboundaryCLM K v) ⟨m + 1, hm⟩ =
      ContinuousLinearMap.adjoint (boundaryCLM K m) (v ⟨m, by omega⟩) := by
  rfl

/-- The total boundary operator squares to zero: `∂² = 0`. -/
theorem totalBoundaryCLM_sq : (totalBoundaryCLM K).comp (totalBoundaryCLM K) = 0 := by
  ext v k c
  simp only [ContinuousLinearMap.comp_apply, zero_apply, totalBoundaryCLM_apply, PiLp.zero_apply]
  split_ifs with h₁ h₂
  · have hb := DFunLike.congr_fun (boundaryCLM_comp_boundaryCLM K k.1) (v ⟨k.1 + 2, h₂⟩)
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at hb
    simp [hb]
  · simp
  · simp

/-- The adjoint of `totalBoundaryCLM` is `totalCoboundaryCLM`. -/
theorem adjoint_totalBoundaryCLM :
    ContinuousLinearMap.adjoint (totalBoundaryCLM K) = totalCoboundaryCLM K := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  have hL :
      ∑ j : Fin (Fintype.card V), ⟪v j, (totalBoundaryCLM K w) j⟫_ℂ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) => j.1 + 1 < Fintype.card V),
          ⟪v j, (totalBoundaryCLM K w) j⟫_ℂ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    have hnot : ¬ (j.1 + 1 < Fintype.card V) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
    simp only [totalBoundaryCLM_apply, hnot, ↓reduceDIte, inner_zero_right]
  have hR :
      ∑ j : Fin (Fintype.card V), ⟪(totalCoboundaryCLM K v) j, w j⟫_ℂ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) => 0 < j.1),
          ⟪(totalCoboundaryCLM K v) j, w j⟫_ℂ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    have hz : j.1 = 0 := by
      have hnot : ¬ (0 < j.1) := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
      omega
    have hjeq : j = ⟨0, by omega⟩ := Fin.ext hz
    rw [hjeq, totalCoboundaryCLM_apply_zero, inner_zero_left]
  rw [hL, hR]
  refine Finset.sum_bij
    (fun j hj => ⟨j.1 + 1, (Finset.mem_filter.mp hj).2⟩)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos j.1⟩)
    (fun j₁ _ j₂ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun j hj => by
      have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only; omega
      · exact Fin.ext (by dsimp only; omega))
    (fun j hj => ?_)
  have hlt : j.1 + 1 < Fintype.card V := (Finset.mem_filter.mp hj).2
  simp only [totalBoundaryCLM_apply, hlt, ↓reduceDIte, totalCoboundaryCLM_apply_succ]
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- The block-tridiagonal combinatorial **Dirac operator** `B = ∂ + ∂†` (`main.tex:284-292`). -/
noncomputable def diracOperator : TotalChainHilbert K →L[ℂ] TotalChainHilbert K :=
  totalBoundaryCLM K + ContinuousLinearMap.adjoint (totalBoundaryCLM K)

/-- The block-diagonal total Hodge Laplacian `Δ = ⨁_{k=0}^{n-1} Δ_k` (`main.tex:257-262`). -/
noncomputable def totalHodgeLaplacian : TotalChainHilbert K →L[ℂ] TotalChainHilbert K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun k : Fin (Fintype.card V) => hodgeLaplacian K k.1 (v k)
      map_add' := fun v w => by ext k c; simp
      map_smul' := fun a v => by ext k c; simp }

/-- The Dirac operator `B` is self-adjoint (`B† = B`). -/
theorem isSelfAdjoint_diracOperator : IsSelfAdjoint (diracOperator K) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, diracOperator, map_add,
    ContinuousLinearMap.adjoint_adjoint, add_comm]

/-- The square of the Dirac operator equals the total Hodge Laplacian: `B² = Δ`
(`main.tex:292`). -/
theorem diracOperator_sq_eq_totalHodgeLaplacian :
    (diracOperator K).comp (diracOperator K) = totalHodgeLaplacian K := by
  have hD2 : (totalBoundaryCLM K).comp (totalBoundaryCLM K) = 0 := totalBoundaryCLM_sq K
  have hDadj2 :
      (ContinuousLinearMap.adjoint (totalBoundaryCLM K)).comp
        (ContinuousLinearMap.adjoint (totalBoundaryCLM K)) = 0 := by
    rw [← ContinuousLinearMap.adjoint_comp, hD2, map_zero]
  have hB2 :
      (diracOperator K).comp (diracOperator K) =
        (totalBoundaryCLM K).comp (ContinuousLinearMap.adjoint (totalBoundaryCLM K)) +
          (ContinuousLinearMap.adjoint (totalBoundaryCLM K)).comp (totalBoundaryCLM K) := by
    rw [diracOperator, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_add, hD2, hDadj2, zero_add, add_zero]
  rw [hB2, adjoint_totalBoundaryCLM]
  ext v k c
  simp only [add_apply, ContinuousLinearMap.comp_apply, totalHodgeLaplacian,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply]
  have htop_zero : ∀ {m : ℕ} (hm : m + 1 = Fintype.card V), boundaryCLM K m = 0 := by
    intro m hm
    ext x d
    have hcard : Fintype.card (AbstractSimplicialComplex.RealizationCell K (m + 1)) = 0 := by
      rw [← Nat.card_eq_fintype_card, card_realizationCell_eq_simplexCount,
        simplexCount_eq_zero_of_card_le _ (by omega)]
    have hzero : x = 0 := by
      ext e
      exact (Fintype.card_eq_zero_iff.mp hcard).elim e
    simp [hzero]
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [totalBoundaryCLM_apply, totalCoboundaryCLM_apply_zero]
    simp only [hodgeLaplacian, ContinuousLinearMap.hodgeLaplacian_apply, zero_apply,
      map_zero, add_zero, PiLp.zero_apply]
    split_ifs with h1
    · rw [totalCoboundaryCLM_apply_succ]
    · have hb0 : boundaryCLM K 0 = 0 := htop_zero (by omega)
      simp [hb0]
  | succ m =>
    rw [totalBoundaryCLM_apply, totalCoboundaryCLM_apply_succ]
    simp only [hodgeLaplacian, ContinuousLinearMap.hodgeLaplacian_apply, PiLp.add_apply]
    rw [totalBoundaryCLM_apply]
    have h2 : m + 1 < Fintype.card V := hk
    simp only [h2, ↓reduceDIte]
    split_ifs with h3
    · rw [totalCoboundaryCLM_apply_succ]
    · have hb : boundaryCLM K (m + 1) = 0 := htop_zero (by omega)
      simp [hb]

/-- `B* B = Δ` (`main.tex:292`). -/
theorem adjoint_diracOperator_comp_self :
    (ContinuousLinearMap.adjoint (diracOperator K)).comp (diracOperator K) =
      totalHodgeLaplacian K := by
  have hself := isSelfAdjoint_diracOperator K
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at hself
  rw [hself, diracOperator_sq_eq_totalHodgeLaplacian]

/-- The kernels of the Dirac operator and the total Hodge Laplacian coincide: `ker B = ker Δ`
(`main.tex:292`). -/
theorem ker_diracOperator_eq_ker_totalHodgeLaplacian :
    LinearMap.ker (diracOperator K).toLinearMap =
      LinearMap.ker (totalHodgeLaplacian K).toLinearMap := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv
    rw [← diracOperator_sq_eq_totalHodgeLaplacian, ContinuousLinearMap.comp_apply, hv, map_zero]
  · intro hv
    have h0 : ⟪(totalHodgeLaplacian K) v, v⟫_ℂ = 0 := by rw [hv, inner_zero_left]
    rw [← adjoint_diracOperator_comp_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K] at h0
    have hnorm : ‖diracOperator K v‖ = 0 :=
      RCLike.ofReal_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact norm_eq_zero.mp hnorm

omit [Fintype V] in
/-- Column sparsity of `∂_{k+1}`: the boundary of any `(k + 1)`-simplex has exactly `k + 2`
nonzero entries (`main.tex:292`). -/
theorem boundary_col_sparsity (k : ℕ)
    (c : AbstractSimplicialComplex.RealizationCell K (k + 1)) :
    (TauCeti.OrderedSimplicialChain.boundaryCell (K := K) ℂ c).support.card = k + 2 := by
  rw [TauCeti.OrderedSimplicialChain.support_boundaryCell,
    Finset.card_image_of_injective _ c.face_injective, Finset.card_univ, Fintype.card_fin]

/-- Row sparsity of `∂_{k+1}`: any `k`-simplex appears with nonzero coefficient in the boundary
of at most `|V| - (k + 1)` `(k + 1)`-simplices (`main.tex:292`). -/
theorem boundary_row_sparsity (k : ℕ)
    (d : AbstractSimplicialComplex.RealizationCell K k) :
    (Finset.univ.filter fun c : AbstractSimplicialComplex.RealizationCell K (k + 1) =>
      TauCeti.OrderedSimplicialChain.boundaryCell (K := K) ℂ c d ≠ 0).card ≤
      Fintype.card V - (k + 1) := by
  classical
  let S := Finset.univ.filter fun c : AbstractSimplicialComplex.RealizationCell K (k + 1) =>
    TauCeti.OrderedSimplicialChain.boundaryCell (K := K) ℂ c d ≠ 0
  have hmem : ∀ c ∈ S, d.1.1 ⊆ c.1.1 := fun c hc => by
    have hne := (Finset.mem_filter.mp hc).2
    exact (TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff ℂ c d).mp hne
  have hex : ∀ c ∈ S, ∃ v ∈ Finset.univ \ d.1.1, c.1.1 = insert v d.1.1 := by
    intro c hc
    have hsub := hmem c hc
    have hcard : (c.1.1 \ d.1.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, c.2, d.2]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    have hv_mem : v ∈ c.1.1 \ d.1.1 := by rw [hv]; exact Finset.mem_singleton_self v
    refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv_mem).2⟩, ?_⟩
    have hunion : (c.1.1 \ d.1.1) ∪ d.1.1 = c.1.1 := Finset.sdiff_union_of_subset hsub
    rw [hv, Finset.singleton_union] at hunion
    exact hunion.symm
  have hle : S.card ≤ (Finset.univ \ d.1.1).card := by
    refine Finset.card_le_card_of_injOn
      (fun c => (c.1.1 \ d.1.1).toList.headD (d.vertexEmbedding 0)) ?_ ?_
    · intro c hc
      obtain ⟨v, hv, hceq⟩ := hex c hc
      have hsdiff : c.1.1 \ d.1.1 = {v} := by
        rw [hceq, Finset.insert_sdiff_of_notMem _ (Finset.mem_sdiff.mp hv).2, Finset.sdiff_self]
        rfl
      dsimp only
      rw [hsdiff]
      simpa using hv
    · intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨v₁, hv₁, hceq₁⟩ := hex c₁ hc₁
      obtain ⟨v₂, hv₂, hceq₂⟩ := hex c₂ hc₂
      have hs₁ : c₁.1.1 \ d.1.1 = {v₁} := by
        rw [hceq₁, Finset.insert_sdiff_of_notMem _ (Finset.mem_sdiff.mp hv₁).2, Finset.sdiff_self]
        rfl
      have hs₂ : c₂.1.1 \ d.1.1 = {v₂} := by
        rw [hceq₂, Finset.insert_sdiff_of_notMem _ (Finset.mem_sdiff.mp hv₂).2, Finset.sdiff_self]
        rfl
      dsimp only at heq
      rw [hs₁, hs₂] at heq
      have hv_eq : v₁ = v₂ := by simpa using heq
      exact AbstractSimplicialComplex.RealizationCell.ext (by rw [hceq₁, hceq₂, hv_eq])
  calc S.card ≤ (Finset.univ \ d.1.1).card := hle
    _ = Fintype.card V - (k + 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, d.2]

/-- Total `n`-sparsity of the Dirac operator `B` (`main.tex:292`): for any `k`-simplex `d`,
the sum of its downward boundary entries (`∂_k`) and upward coboundary entries (`∂_{k+1}†`) is
at most `n = |V|`. -/
theorem dirac_sparsity (k : ℕ) (d : AbstractSimplicialComplex.RealizationCell K k) :
    (match k, d with
      | 0, _ => 0
      | _ + 1, c => (TauCeti.OrderedSimplicialChain.boundaryCell (K := K) ℂ c).support.card) +
    (Finset.univ.filter fun c : AbstractSimplicialComplex.RealizationCell K (k + 1) =>
      TauCeti.OrderedSimplicialChain.boundaryCell (K := K) ℂ c d ≠ 0).card ≤
      Fintype.card V := by
  have hrow := boundary_row_sparsity K k d
  have hle : k + 1 ≤ Fintype.card V := by
    rw [← d.2]
    exact Finset.card_le_univ d.1.1
  cases k with
  | zero =>
    dsimp only
    omega
  | succ m =>
    dsimp only
    have hcol := boundary_col_sparsity K m d
    omega

end HodgeAndDirac

end Papers.arxiv_2209_14286
