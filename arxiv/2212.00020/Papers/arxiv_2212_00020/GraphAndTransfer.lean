module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "Abstract Model of Continuous-Time
   Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer", arXiv:2212.00020
   (v1), https://arxiv.org/abs/2212.00020. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00020.QuantumWalk
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hypercube Graph Interpretation and Perfect State Transfer

This module formalizes the `(L + 1)`-regular hypercube graph `(\Gamma_L, \sim)`, the unitary
equivalence `\mathsf{F} : C(\Gamma_L) \to \mathfrak{h}_L` intertwining the graph Laplacian
`\widetilde{\Delta}_L` with `\Delta_L`, the characterization of perfect state transfer (PST) at
time `t = \pi / 2`, and non-degenerate intended-domain witnesses from Subsections 3.3 and 3.4 of
Ce Wang's *Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and Perfect
State Transfer* (`arXiv:2212.00020v1`).

## Main declarations

- `cubeGraph`, `instDecidableRelCubeGraphAdj`, `cubeGraph_adj_iff`,
  `cubeGraph_adj_iff_existsUnique`, `cubeGraph_neighborFinset`, `cubeGraph_degree`,
  `cubeGraph_isRegularOfDegree`: the `(L + 1)`-regular hypercube graph structure on `\Gamma_L`.
- `GraphFunSpace`, `graphBasisVec`, `graphBasisVec_apply`, `fourierIso`,
  `fourierIso_graphBasisVec`, `fourierIso_symm_zVecL`: the Hilbert space `C(\Gamma_L)` and the
  unitary isomorphism `\mathsf{F} : C(\Gamma_L) \to \mathfrak{h}_L`.
- `graphLaplacian`, `graphLaplacian_apply`, `graphLaplacian_apply_eq_sub_sum`, `conj_shiftOpL`,
  `conj_laplacianL_eq_graphLaplacian`, `isSelfAdjoint_graphLaplacian`,
  `conj_ctqwUnitary_eq_exp_graphLaplacian`: the graph Laplacian `\widetilde{\Delta}_L` and its
  unitary equivalence with `\Delta_L` and `U_L(t)`.
- `HasPerfectStateTransfer`, `hasPerfectStateTransfer_def`, `hasPerfectStateTransfer_iff_ctqwProb`,
  `ctqwUnitary_half_pi_zVecL`, `perfectStateTransfer_tfae`,
  `hasPerfectStateTransfer_half_pi_of_unitary`, `hasPerfectStateTransfer_half_pi_of_symmDiff`,
  `hasPerfectStateTransfer_half_pi_of_eq_sdiff`, `hasPerfectStateTransfer_half_pi_compl`: PST
  criterion and universal PST at `t = \pi / 2` between complementary nodes
  `\sigma` and `\mathbb{N}_L \setminus \sigma`.
- `biasedBernoulliSeq`, `biasedBernoulliSeq_mem_Ioo`, `intendedDomainWitness_L2`: joint
  non-vacuity witness on `L = 2` with non-constant parameter sequence `\theta_n = 1 / (n + 2)`.

## Source correspondence

- `arXiv:2212.00020v1`, Subsection 3.3, Proposition 3.12 (`prop-3-12`, `eq-3-22`):
  `cubeGraph`, `cubeGraph_adj_iff`, `cubeGraph_adj_iff_existsUnique`.
- `arXiv:2212.00020v1`, Subsection 3.3, unnumbered Proposition (`eq-3-23`):
  `cubeGraph_neighborFinset`, `cubeGraph_degree`, `cubeGraph_isRegularOfDegree`.
- `arXiv:2212.00020v1`, Subsection 3.3, Definition 3.2 (`def-graph-Laplacian`,
  `eq-graph-Laplacian`, `eq-graph-Laplacian-2`), Theorem 3.14 (`thr-3-14`, `eq-3-26`),
  Theorem 3.15 (`thr-interpret-Laplace`), and Remark 3.1 (`rem-3-1`):
  `GraphFunSpace`, `graphBasisVec`, `fourierIso`, `graphLaplacian`,
  `graphLaplacian_apply`, `graphLaplacian_apply_eq_sub_sum`, `conj_shiftOpL`,
  `conj_laplacianL_eq_graphLaplacian`, `isSelfAdjoint_graphLaplacian`,
  `conj_ctqwUnitary_eq_exp_graphLaplacian`.
- `arXiv:2212.00020v1`, Subsection 3.4, Equation `(3.28)` (`eq-PST`), Theorem 3.16 (`thr-3-16`),
  and Corollary 3.17 (`coro-3-17`):
  `HasPerfectStateTransfer`, `hasPerfectStateTransfer_iff_ctqwProb`,
  `ctqwUnitary_half_pi_zVecL`, `perfectStateTransfer_tfae`,
  `hasPerfectStateTransfer_half_pi_of_symmDiff`, `hasPerfectStateTransfer_half_pi_of_eq_sdiff`,
  `hasPerfectStateTransfer_half_pi_compl`.

## Formalization Notes

None in Subsections 3.3 and 3.4.
-/

@[expose] public section

namespace Papers.arxiv_2212_00020

open scoped symmDiff

/-! ### Hypercube Graph `(\Gamma_L, \sim)` -/

/-- The hypercube graph on `\Gamma_L`, where two nodes `\sigma, \tau \in \Gamma_L` are adjacent
when `\#(\sigma \triangle \tau) = 1`. -/
def cubeGraph (L : ℕ) : SimpleGraph ↥(GammaL L) where
  Adj (σ τ : ↥(GammaL L)) := (symmDiff σ.1 τ.1).card = 1
  symm := ⟨fun σ τ h ↦ symmDiff_comm σ.1 τ.1 ▸ h⟩
  loopless := ⟨fun σ h ↦ by simp at h⟩

theorem cubeGraph_adj_iff (L : ℕ) (σ τ : ↥(GammaL L)) :
    (cubeGraph L).Adj σ τ ↔ (symmDiff σ.1 τ.1).card = 1 :=
  Iff.rfl

/-- Decidable adjacency relation for `cubeGraph L`. -/
instance instDecidableRelCubeGraphAdj (L : ℕ) : DecidableRel (cubeGraph L).Adj :=
  fun σ τ ↦ decidable_of_iff ((symmDiff σ.1 τ.1).card = 1) (cubeGraph_adj_iff L σ τ).symm

private lemma symmDiff_singleton_eq_ite_mem (k : ℕ) (σ : Gamma) :
    symmDiff σ {k} = if k ∈ σ then σ \ {k} else insert k σ := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases hx : x = k <;> split_ifs <;> simp_all

/-- Two vertices `\sigma, \tau \in \Gamma_L` are adjacent in the hypercube graph if and only if
there exists a unique `k \in \mathbb{N}_L` such that `\tau = \sigma \setminus \{k\}` when
`k \in \sigma` and `\tau = \sigma \cup \{k\}` when `k \notin \sigma`. -/
theorem cubeGraph_adj_iff_existsUnique (L : ℕ) (σ τ : ↥(GammaL L)) :
    (cubeGraph L).Adj σ τ ↔
      ∃! k ∈ natPrefix L, τ.1 = if k ∈ σ.1 then σ.1 \ {k} else insert k σ.1 := by
  rw [cubeGraph_adj_iff]
  constructor
  · intro hcard
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard
    have hk_mem : k ∈ symmDiff σ.1 τ.1 := by
      rw [hk_eq]
      exact Finset.mem_singleton_self k
    have hkL : k ∈ natPrefix L :=
      (mem_GammaL_iff L (symmDiff σ.1 τ.1)).mp (symmDiff_mem_GammaL σ.2 τ.2) hk_mem
    have hτ : τ.1 = if k ∈ σ.1 then σ.1 \ {k} else insert k σ.1 := by
      rw [← symmDiff_singleton_eq_ite_mem, ← hk_eq, symmDiff_symmDiff_cancel_left]
    refine ⟨k, ⟨hkL, hτ⟩, ?_⟩
    rintro k' ⟨_, hτ'⟩
    have hsd : symmDiff σ.1 τ.1 = {k'} := by
      rw [hτ', ← symmDiff_singleton_eq_ite_mem, symmDiff_symmDiff_cancel_left]
    have hk'_mem : k' ∈ symmDiff σ.1 τ.1 := by
      rw [hsd]
      exact Finset.mem_singleton_self k'
    rw [hk_eq, Finset.mem_singleton] at hk'_mem
    exact hk'_mem
  · rintro ⟨k, ⟨_, hτ⟩, _⟩
    have hsd : symmDiff σ.1 τ.1 = {k} := by
      rw [hτ, ← symmDiff_singleton_eq_ite_mem, symmDiff_symmDiff_cancel_left]
    rw [hsd, Finset.card_singleton]

/-- Explicit description of the neighbor finset `\mathcal{N}(\sigma)` in `\Gamma_L` as the union
of single-element deletions `\{\sigma \setminus \{k\} \mid k \in \sigma\}` and single-element
insertions `\{\sigma \cup \{k\} \mid k \in \mathbb{N}_L \setminus \sigma\}`. -/
theorem cubeGraph_neighborFinset (L : ℕ) (σ : ↥(GammaL L)) :
    (cubeGraph L).neighborFinset σ =
      (σ.1.attach.image fun k ↦ ⟨σ.1 \ {k.1}, sdiff_mem_GammaL σ.2⟩) ∪
        ((natPrefix L \ σ.1).attach.image fun k ↦
          ⟨insert k.1 σ.1,
            insert_mem_GammaL ((mem_natPrefix_iff L k.1).mp (Finset.mem_sdiff.mp k.2).1) σ.2⟩) := by
  ext τ
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · intro hadj
    obtain ⟨k, ⟨hkL, hτ⟩, _⟩ := (cubeGraph_adj_iff_existsUnique L σ τ).mp hadj
    by_cases hkσ : k ∈ σ.1
    · left
      refine ⟨⟨k, hkσ⟩, Finset.mem_attach _ _, ?_⟩
      ext1
      exact (hτ.trans (ite_eq_left hkσ)).symm
    · right
      have hksdiff : k ∈ natPrefix L \ σ.1 := Finset.mem_sdiff.mpr ⟨hkL, hkσ⟩
      refine ⟨⟨k, hksdiff⟩, Finset.mem_attach _ _, ?_⟩
      ext1
      exact (hτ.trans (ite_eq_right hkσ)).symm
  · rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩)
    · rw [cubeGraph_adj_iff]
      have hsub : σ.1 \ {k.1} = symmDiff σ.1 {k.1} :=
        ((symmDiff_singleton_eq_ite_mem k.1 σ.1).trans (ite_eq_left k.2)).symm
      dsimp only
      rw [hsub, symmDiff_symmDiff_cancel_left, Finset.card_singleton]
    · rw [cubeGraph_adj_iff]
      have hkσ : k.1 ∉ σ.1 := (Finset.mem_sdiff.mp k.2).2
      have hsub : insert k.1 σ.1 = symmDiff σ.1 {k.1} :=
        ((symmDiff_singleton_eq_ite_mem k.1 σ.1).trans (ite_eq_right hkσ)).symm
      dsimp only
      rw [hsub, symmDiff_symmDiff_cancel_left, Finset.card_singleton]

private lemma disjoint_cubeGraph_neighbor_halves (L : ℕ) (σ : ↥(GammaL L)) :
    Disjoint
      (σ.1.attach.image fun k ↦ (⟨σ.1 \ {k.1}, sdiff_mem_GammaL σ.2⟩ : ↥(GammaL L)))
      ((natPrefix L \ σ.1).attach.image fun k ↦
        (⟨insert k.1 σ.1,
          insert_mem_GammaL ((mem_natPrefix_iff L k.1).mp (Finset.mem_sdiff.mp k.2).1) σ.2⟩ :
          ↥(GammaL L))) := by
  rw [Finset.disjoint_left]
  rintro τ h1 h2
  rw [Finset.mem_image] at h1 h2
  rcases h1 with ⟨k₁, _, rfl⟩
  rcases h2 with ⟨k₂, _, hEq⟩
  have hval : insert k₂.1 σ.1 = σ.1 \ {k₁.1} := congrArg Subtype.val hEq
  have hk₁ : k₁.1 ∈ σ.1 \ {k₁.1} := by
    rw [← hval]
    exact Finset.mem_insert_of_mem k₁.2
  exact (Finset.mem_sdiff.mp hk₁).2 (Finset.mem_singleton_self k₁.1)

private lemma injOn_sdiff_attach (L : ℕ) (σ : ↥(GammaL L)) :
    Set.InjOn
      (fun k : ↥σ.1 ↦ (⟨σ.1 \ {k.1}, sdiff_mem_GammaL σ.2⟩ : ↥(GammaL L)))
      (σ.1.attach : Set ↥σ.1) := by
  intro k₁ _ k₂ _ hEq
  have hval : σ.1 \ {k₁.1} = σ.1 \ {k₂.1} := congrArg Subtype.val hEq
  by_contra hne
  have hk₁ : k₁.1 ∈ σ.1 \ {k₂.1} :=
    Finset.mem_sdiff.mpr ⟨k₁.2, fun h ↦ hne (Subtype.ext (Finset.mem_singleton.mp h))⟩
  rw [← hval] at hk₁
  exact (Finset.mem_sdiff.mp hk₁).2 (Finset.mem_singleton_self k₁.1)

private lemma injOn_insert_attach (L : ℕ) (σ : ↥(GammaL L)) :
    Set.InjOn
      (fun k : ↥(natPrefix L \ σ.1) ↦
        (⟨insert k.1 σ.1,
          insert_mem_GammaL ((mem_natPrefix_iff L k.1).mp (Finset.mem_sdiff.mp k.2).1) σ.2⟩ :
          ↥(GammaL L)))
      ((natPrefix L \ σ.1).attach : Set ↥(natPrefix L \ σ.1)) := by
  intro k₁ _ k₂ _ hEq
  have hval : insert k₁.1 σ.1 = insert k₂.1 σ.1 := congrArg Subtype.val hEq
  have hk₁ : k₁.1 ∈ insert k₂.1 σ.1 := by
    rw [← hval]
    exact Finset.mem_insert_self k₁.1 σ.1
  rcases Finset.mem_insert.mp hk₁ with h | h
  · exact Subtype.ext h
  · exact False.elim ((Finset.mem_sdiff.mp k₁.2).2 h)

/-- Every vertex `\sigma \in \Gamma_L` of the hypercube graph has degree `L + 1`. -/
theorem cubeGraph_degree (L : ℕ) (σ : ↥(GammaL L)) : (cubeGraph L).degree σ = L + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cubeGraph_neighborFinset L σ,
    Finset.card_union_of_disjoint (disjoint_cubeGraph_neighbor_halves L σ),
    Finset.card_image_of_injOn (injOn_sdiff_attach L σ),
    Finset.card_image_of_injOn (injOn_insert_attach L σ),
    Finset.card_attach, Finset.card_attach,
    Finset.card_sdiff_of_subset ((mem_GammaL_iff L σ.1).mp σ.2), card_natPrefix]
  have hle : σ.1.card ≤ L + 1 := by
    rw [← card_natPrefix L]
    exact Finset.card_le_card ((mem_GammaL_iff L σ.1).mp σ.2)
  omega

/-- The hypercube graph `\Gamma_L` is `(L + 1)`-regular. -/
theorem cubeGraph_isRegularOfDegree (L : ℕ) : (cubeGraph L).IsRegularOfDegree (L + 1) :=
  fun σ ↦ cubeGraph_degree L σ

/-! ### Function Space `C(\Gamma_L)`, Unitary Isomorphism `\mathsf{F}`, and Graph Laplacian -/

/-- The complex Hilbert space `C(\Gamma_L)` of complex-valued functions on `\Gamma_L`. -/
abbrev GraphFunSpace (L : ℕ) : Type := EuclideanSpace ℂ ↥(GammaL L)

/-- The canonical basis vector `e_\sigma \in C(\Gamma_L)` associated with `\sigma \in \Gamma_L`. -/
noncomputable def graphBasisVec (L : ℕ) (σ : ↥(GammaL L)) : GraphFunSpace L :=
  EuclideanSpace.basisFun ↥(GammaL L) ℂ σ

theorem graphBasisVec_apply (L : ℕ) (σ γ : ↥(GammaL L)) :
    graphBasisVec L σ γ = if γ = σ then 1 else 0 := by
  rw [graphBasisVec, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- The canonical unitary isomorphism `\mathsf{F} : C(\Gamma_L) \to \mathfrak{h}_L` mapping
`e_\sigma \mapsto Z_\sigma`. -/
noncomputable def fourierIso (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    GraphFunSpace L ≃ₗᵢ[ℂ] ↥(bernoulliSubspace θ hθ L) :=
  (EuclideanSpace.basisFun ↥(GammaL L) ℂ).repr.trans (canonicalBasisL θ hθ L).repr.symm

@[simp]
theorem fourierIso_graphBasisVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ : ↥(GammaL L)) :
    fourierIso θ hθ L (graphBasisVec L σ) = zVecL θ hθ L σ.1 := by
  rw [fourierIso, graphBasisVec, LinearIsometryEquiv.trans_apply,
    (EuclideanSpace.basisFun ↥(GammaL L) ℂ).repr_self,
    (canonicalBasisL θ hθ L).repr_symm_single, canonicalBasisL_apply]

@[simp]
theorem fourierIso_symm_zVecL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ : ↥(GammaL L)) :
    (fourierIso θ hθ L).symm (zVecL θ hθ L σ.1) = graphBasisVec L σ := by
  rw [← fourierIso_graphBasisVec θ hθ L σ, LinearIsometryEquiv.symm_apply_apply]

/-- The graph Laplacian `\widetilde{\Delta}_L` on `C(\Gamma_L)`, defined by
`[\widetilde{\Delta}_L f](\sigma) = \sum_{\tau \in \mathcal{N}(\sigma)} [f(\sigma) - f(\tau)]`. -/
noncomputable def graphLaplacian (L : ℕ) : GraphFunSpace L →L[ℂ] GraphFunSpace L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦
        WithLp.toLp 2 (fun σ ↦ ∑ τ ∈ (cubeGraph L).neighborFinset σ, (f σ - f τ))
      map_add' := fun f g ↦ by
        ext σ
        simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        ring
      map_smul' := fun c f ↦ by
        ext σ
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        ring }

theorem graphLaplacian_apply (L : ℕ) (f : GraphFunSpace L) (σ : ↥(GammaL L)) :
    graphLaplacian L f σ = ∑ τ ∈ (cubeGraph L).neighborFinset σ, (f σ - f τ) :=
  rfl

private def flipNode (L : ℕ) (σ : ↥(GammaL L)) (k : ℕ) : ↥(GammaL L) :=
  if hk : k ∈ natPrefix L then
    if k ∈ σ.1 then ⟨σ.1 \ {k}, sdiff_mem_GammaL σ.2⟩
    else ⟨insert k σ.1, insert_mem_GammaL ((mem_natPrefix_iff L k).mp hk) σ.2⟩
  else σ

private lemma flipNode_of_mem {L : ℕ} {σ : ↥(GammaL L)} {k : ℕ}
    (hk : k ∈ natPrefix L) (hkσ : k ∈ σ.1) :
    flipNode L σ k = ⟨σ.1 \ {k}, sdiff_mem_GammaL σ.2⟩ := by
  rw [flipNode, dite_eq_left hk, ite_eq_left hkσ]

private lemma flipNode_of_notMem {L : ℕ} {σ : ↥(GammaL L)} {k : ℕ}
    (hk : k ∈ natPrefix L) (hkσ : k ∉ σ.1) :
    flipNode L σ k = ⟨insert k σ.1, insert_mem_GammaL ((mem_natPrefix_iff L k).mp hk) σ.2⟩ := by
  rw [flipNode, dite_eq_left hk, ite_eq_right hkσ]

/-- Expanded formula for the graph Laplacian `\widetilde{\Delta}_L` on `C(\Gamma_L)`:
`[\widetilde{\Delta}_L f](\sigma) = (L + 1) f(\sigma) -`
`\sum_{k=0}^L [\mathbf{1}_\sigma(k) f(\sigma \setminus \{k\}) +`
`(1 - \mathbf{1}_\sigma(k)) f(\sigma \cup \{k\})]`. -/
theorem graphLaplacian_apply_eq_sub_sum (L : ℕ) (f : GraphFunSpace L) (σ : ↥(GammaL L)) :
    graphLaplacian L f σ =
      ((L + 1 : ℕ) : ℂ) * f σ -
        ∑ k ∈ (natPrefix L).attach,
          (if k.1 ∈ σ.1 then f ⟨σ.1 \ {k.1}, sdiff_mem_GammaL σ.2⟩
           else f ⟨insert k.1 σ.1,
             insert_mem_GammaL ((mem_natPrefix_iff L k.1).mp k.2) σ.2⟩) := by
  rw [graphLaplacian_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree, cubeGraph_degree L σ]
  congr 1
  have hσsub : σ.1 ⊆ natPrefix L := (mem_GammaL_iff L σ.1).mp σ.2
  have h1 :
      (∑ τ ∈ σ.1.attach.image fun k ↦ (⟨σ.1 \ {k.1}, sdiff_mem_GammaL σ.2⟩ : ↥(GammaL L)),
        f τ) = ∑ k ∈ σ.1, f (flipNode L σ k) := by
    rw [Finset.sum_image (injOn_sdiff_attach L σ)]
    have hcongr :
        (∑ k ∈ σ.1.attach, f ⟨σ.1 \ {k.1}, sdiff_mem_GammaL σ.2⟩) =
          ∑ k ∈ σ.1.attach, f (flipNode L σ k.1) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [flipNode_of_mem (hσsub k.2) k.2]
    rw [hcongr, Finset.sum_attach σ.1 (fun k ↦ f (flipNode L σ k))]
  have h2 :
      (∑ τ ∈ (natPrefix L \ σ.1).attach.image fun k ↦
        (⟨insert k.1 σ.1,
          insert_mem_GammaL ((mem_natPrefix_iff L k.1).mp (Finset.mem_sdiff.mp k.2).1) σ.2⟩ :
          ↥(GammaL L)), f τ) =
        ∑ k ∈ natPrefix L \ σ.1, f (flipNode L σ k) := by
    rw [Finset.sum_image (injOn_insert_attach L σ)]
    have hcongr :
        (∑ k ∈ (natPrefix L \ σ.1).attach,
          f ⟨insert k.1 σ.1,
            insert_mem_GammaL ((mem_natPrefix_iff L k.1).mp (Finset.mem_sdiff.mp k.2).1) σ.2⟩) =
          ∑ k ∈ (natPrefix L \ σ.1).attach, f (flipNode L σ k.1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rcases Finset.mem_sdiff.mp k.2 with ⟨hkL, hkσ⟩
        rw [flipNode_of_notMem hkL hkσ]
    rw [hcongr, Finset.sum_attach (natPrefix L \ σ.1) (fun k ↦ f (flipNode L σ k))]
  have h3 :
      (∑ k ∈ (natPrefix L).attach,
        if k.1 ∈ σ.1 then f ⟨σ.1 \ {k.1}, sdiff_mem_GammaL σ.2⟩
        else f ⟨insert k.1 σ.1, insert_mem_GammaL ((mem_natPrefix_iff L k.1).mp k.2) σ.2⟩) =
        ∑ k ∈ natPrefix L, f (flipNode L σ k) := by
    have hcongr :
        (∑ k ∈ (natPrefix L).attach,
          if k.1 ∈ σ.1 then f ⟨σ.1 \ {k.1}, sdiff_mem_GammaL σ.2⟩
          else f ⟨insert k.1 σ.1, insert_mem_GammaL ((mem_natPrefix_iff L k.1).mp k.2) σ.2⟩) =
          ∑ k ∈ (natPrefix L).attach, f (flipNode L σ k.1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkσ : k.1 ∈ σ.1
      · rw [ite_eq_left hkσ, flipNode_of_mem k.2 hkσ]
      · rw [ite_eq_right hkσ, flipNode_of_notMem k.2 hkσ]
    rw [hcongr, Finset.sum_attach (natPrefix L) (fun k ↦ f (flipNode L σ k))]
  rw [cubeGraph_neighborFinset L σ,
    Finset.sum_union (disjoint_cubeGraph_neighbor_halves L σ), h1, h2, h3,
    add_comm, Finset.sum_sdiff hσsub]

/-- Conjugation of the restricted shift operator `\Xi_k` (`k \in \mathbb{N}_L`) by `\mathsf{F}`:
`[\mathsf{F}^{-1} \Xi_k \mathsf{F} f](\sigma) =`
`\mathbf{1}_\sigma(k) f(\sigma \setminus \{k\}) +`
`(1 - \mathbf{1}_\sigma(k)) f(\sigma \cup \{k\})`. -/
theorem conj_shiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) (f : GraphFunSpace L) (σ : ↥(GammaL L)) :
    ((fourierIso θ hθ L).symm.toLinearIsometry.toContinuousLinearMap ∘L
        shiftOpL θ hθ L k hk ∘L
        (fourierIso θ hθ L).toLinearIsometry.toContinuousLinearMap) f σ =
      if k ∈ σ.1 then f ⟨σ.1 \ {k}, sdiff_mem_GammaL σ.2⟩
      else f ⟨insert k σ.1, insert_mem_GammaL ((mem_natPrefix_iff L k).mp hk) σ.2⟩ := by
  let T : GraphFunSpace L →L[ℂ] GraphFunSpace L :=
    (fourierIso θ hθ L).symm.toLinearIsometry.toContinuousLinearMap ∘L
      shiftOpL θ hθ L k hk ∘L
      (fourierIso θ hθ L).toLinearIsometry.toContinuousLinearMap
  have hkL : ({k} : Gamma) ∈ GammaL L :=
    (mem_GammaL_iff L {k}).mpr (Finset.singleton_subset_iff.mpr hk)
  let σ' : ↥(GammaL L) := ⟨symmDiff σ.1 {k}, symmDiff_mem_GammaL σ.2 hkL⟩
  have hbasis : ∀ τ : ↥(GammaL L), T (graphBasisVec L τ) σ = graphBasisVec L τ σ' := by
    intro τ
    let τ' : ↥(GammaL L) := ⟨symmDiff τ.1 {k}, symmDiff_mem_GammaL τ.2 hkL⟩
    have hT : T (graphBasisVec L τ) = graphBasisVec L τ' := by
      change (fourierIso θ hθ L).symm
        (shiftOpL θ hθ L k hk (fourierIso θ hθ L (graphBasisVec L τ))) = graphBasisVec L τ'
      rw [fourierIso_graphBasisVec, shiftOpL_zVecL θ hθ L k hk τ.2]
      exact fourierIso_symm_zVecL θ hθ L τ'
    rw [hT, graphBasisVec_apply, graphBasisVec_apply]
    have hiff : σ = τ' ↔ σ' = τ := by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      change σ.1 = symmDiff τ.1 {k} ↔ symmDiff σ.1 {k} = τ.1
      constructor
      · intro h
        rw [h, symmDiff_symmDiff_cancel_right]
      · intro h
        rw [← h, symmDiff_symmDiff_cancel_right]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · rfl
  have hf_sum : (∑ τ : ↥(GammaL L), f τ • graphBasisVec L τ) = f := by
    simpa only [EuclideanSpace.basisFun_repr, graphBasisVec] using
      (EuclideanSpace.basisFun ↥(GammaL L) ℂ).sum_repr f
  have hTf : T f σ = f σ' := by
    let eval : ↥(GammaL L) → GraphFunSpace L →ₗ[ℂ] ℂ := fun τ ↦
      { toFun := fun g ↦ g τ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hL : T f = ∑ τ : ↥(GammaL L), f τ • T (graphBasisVec L τ) := by
      conv_lhs => rw [← hf_sum]
      simp only [map_sum, map_smul]
    change eval σ (T f) = eval σ' f
    rw [hL, map_sum]
    have hcongr :
        (∑ τ : ↥(GammaL L), eval σ (f τ • T (graphBasisVec L τ))) =
          ∑ τ : ↥(GammaL L), eval σ' (f τ • graphBasisVec L τ) := by
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_smul, map_smul]
      exact congrArg (fun z ↦ f τ • z) (hbasis τ)
    rw [hcongr, ← map_sum, hf_sum]
  change T f σ = _
  rw [hTf]
  by_cases hkσ : k ∈ σ.1
  · rw [ite_eq_left hkσ]
    have hsub : σ' = ⟨σ.1 \ {k}, sdiff_mem_GammaL σ.2⟩ :=
      Subtype.ext ((symmDiff_singleton_eq_ite_mem k σ.1).trans (ite_eq_left hkσ))
    rw [hsub]
  · rw [ite_eq_right hkσ]
    have hsub :
        σ' = ⟨insert k σ.1, insert_mem_GammaL ((mem_natPrefix_iff L k).mp hk) σ.2⟩ :=
      Subtype.ext ((symmDiff_singleton_eq_ite_mem k σ.1).trans (ite_eq_right hkσ))
    rw [hsub]

/-- Unitary equivalence between the abstract Bernoulli Laplacian `\Delta_L` on `\mathfrak{h}_L`
and the graph Laplacian `\widetilde{\Delta}_L` on `C(\Gamma_L)`:
`\mathsf{F}^{-1} \Delta_L \mathsf{F} = \widetilde{\Delta}_L`. -/
theorem conj_laplacianL_eq_graphLaplacian (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    ((fourierIso θ hθ L).symm.toLinearIsometry.toContinuousLinearMap ∘L
        laplacianL θ hθ L ∘L
        (fourierIso θ hθ L).toLinearIsometry.toContinuousLinearMap) =
      graphLaplacian L := by
  let F : GraphFunSpace L →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
    (fourierIso θ hθ L).toLinearIsometry.toContinuousLinearMap
  let Finv : ↥(bernoulliSubspace θ hθ L) →L[ℂ] GraphFunSpace L :=
    (fourierIso θ hθ L).symm.toLinearIsometry.toContinuousLinearMap
  have hFinvF : ∀ g : GraphFunSpace L, Finv (F g) = g :=
    fun g ↦ (fourierIso θ hθ L).symm_apply_apply g
  refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun σ ↦ ?_
  let evalσ : GraphFunSpace L →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ g σ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change evalσ (Finv (laplacianL θ hθ L (F f))) = graphLaplacian L f σ
  have hterm : ∀ k ∈ (natPrefix L).attach,
      evalσ (Finv ((1 - shiftOpL θ hθ L k.1 k.2) (F f))) =
        f σ - (Finv ∘L shiftOpL θ hθ L k.1 k.2 ∘L F) f σ := by
    intro k _
    rw [sub_apply, one_apply_eq_self, map_sub, hFinvF]
    rfl
  rw [laplacianL_def, sum_apply, map_sum Finv, map_sum evalσ,
    Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_attach, card_natPrefix, nsmul_eq_mul,
    graphLaplacian_apply_eq_sub_sum L f σ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact conj_shiftOpL θ hθ L k.1 k.2 f σ

/-- The graph Laplacian `\widetilde{\Delta}_L` is self-adjoint on `C(\Gamma_L)`. -/
theorem isSelfAdjoint_graphLaplacian (L : ℕ) : IsSelfAdjoint (graphLaplacian L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  let θ₀ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hθ₀ : ∀ n, 0 < θ₀ n ∧ θ₀ n < 1 := fun _ ↦ by norm_num
  let U := fourierIso θ₀ hθ₀ L
  have hconj := conj_laplacianL_eq_graphLaplacian θ₀ hθ₀ L
  have hfg : graphLaplacian L f = U.symm (laplacianL θ₀ hθ₀ L (U f)) :=
    (DFunLike.congr_fun hconj f).symm
  have hgg : graphLaplacian L g = U.symm (laplacianL θ₀ hθ₀ L (U g)) :=
    (DFunLike.congr_fun hconj g).symm
  change inner ℂ (graphLaplacian L f) g = inner ℂ f (graphLaplacian L g)
  rw [hfg, hgg]
  calc
    inner ℂ (U.symm (laplacianL θ₀ hθ₀ L (U f))) g
      = inner ℂ (U.symm (laplacianL θ₀ hθ₀ L (U f))) (U.symm (U g)) := by
          rw [LinearIsometryEquiv.symm_apply_apply]
    _ = inner ℂ (laplacianL θ₀ hθ₀ L (U f)) (U g) :=
          U.symm.inner_map_map _ _
    _ = inner ℂ (U f) (laplacianL θ₀ hθ₀ L (U g)) :=
          isSymmetric_laplacianL θ₀ hθ₀ L (U f) (U g)
    _ = inner ℂ (U.symm (U f)) (U.symm (laplacianL θ₀ hθ₀ L (U g))) :=
          (U.symm.inner_map_map _ _).symm
    _ = inner ℂ f (U.symm (laplacianL θ₀ hθ₀ L (U g))) := by
          rw [LinearIsometryEquiv.symm_apply_apply]

/-- Unitary equivalence of the CTQW evolution groups on `\mathfrak{h}_L` and `C(\Gamma_L)`:
`\mathsf{F}^{-1} \mathrm{e}^{\mathrm{i} t \Delta_L} \mathsf{F} =`
`\mathrm{e}^{\mathrm{i} t \widetilde{\Delta}_L}`. -/
theorem conj_ctqwUnitary_eq_exp_graphLaplacian (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (t : ℝ) :
    ((fourierIso θ hθ L).symm.toLinearIsometry.toContinuousLinearMap ∘L
        ctqwUnitary θ hθ L t ∘L
        (fourierIso θ hθ L).toLinearIsometry.toContinuousLinearMap) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • graphLaplacian L) := by
  let F : GraphFunSpace L →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
    (fourierIso θ hθ L).toLinearIsometry.toContinuousLinearMap
  let Finv : ↥(bernoulliSubspace θ hθ L) →L[ℂ] GraphFunSpace L :=
    (fourierIso θ hθ L).symm.toLinearIsometry.toContinuousLinearMap
  let Φ :
      (↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L)) →+*
        (GraphFunSpace L →L[ℂ] GraphFunSpace L) :=
    { toFun := fun T ↦ Finv ∘L T ∘L F
      map_one' := by
        refine ContinuousLinearMap.ext fun f ↦ ?_
        exact (fourierIso θ hθ L).symm_apply_apply f
      map_mul' := fun A B ↦ by
        refine ContinuousLinearMap.ext fun f ↦ ?_
        change Finv (A (B (F f))) = Finv (A (F (Finv (B (F f)))))
        exact congrArg (fun z ↦ Finv (A z)) ((fourierIso θ hθ L).apply_symm_apply (B (F f))).symm
      map_zero' := by
        refine ContinuousLinearMap.ext fun f ↦ ?_
        simp
      map_add' := fun A B ↦ by
        refine ContinuousLinearMap.ext fun f ↦ ?_
        simp }
  have hcont : Continuous Φ := by
    let ΦL :
        (↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L)) →ₗ[ℂ]
          (GraphFunSpace L →L[ℂ] GraphFunSpace L) :=
      { toFun := Φ
        map_add' := Φ.map_add
        map_smul' := fun c T ↦ by
          refine ContinuousLinearMap.ext fun f ↦ ?_
          simp [Φ] }
    exact ΦL.continuous_of_finiteDimensional
  let +nondep :
      NormedAlgebra ℚ (↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L)) :=
    .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (GraphFunSpace L →L[ℂ] GraphFunSpace L) :=
    .restrictScalars ℚ ℂ _
  rw [ctqwUnitary_def]
  change Φ (NormedSpace.exp ((Complex.I * (t : ℂ)) • laplacianL θ hθ L)) =
    NormedSpace.exp ((Complex.I * (t : ℂ)) • graphLaplacian L)
  rw [NormedSpace.map_exp Φ hcont]
  congr 1
  refine ContinuousLinearMap.ext fun f ↦ ?_
  change Finv (((Complex.I * (t : ℂ)) • laplacianL θ hθ L) (F f)) =
    ((Complex.I * (t : ℂ)) • graphLaplacian L) f
  simp only [smul_apply, map_smul]
  congr 1
  exact DFunLike.congr_fun (conj_laplacianL_eq_graphLaplacian θ hθ L) f

/-! ### Perfect State Transfer -/

/-- The CTQW governed by `\Delta_L` has perfect state transfer (PST) from node `\sigma` to
node `\tau` at time `t_0 \in \mathbb{R}` if
`|\langle \mathrm{e}^{\mathrm{i} t_0 \Delta_L} Z_\sigma, Z_\tau \rangle| = 1`. -/
def HasPerfectStateTransfer (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ τ : Gamma) (t₀ : ℝ) : Prop :=
  ‖inner ℂ (ctqwUnitary θ hθ L t₀ (zVecL θ hθ L σ)) (zVecL θ hθ L τ)‖ = 1

theorem hasPerfectStateTransfer_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ τ : Gamma) (t₀ : ℝ) :
    HasPerfectStateTransfer θ hθ L σ τ t₀ ↔
      ‖inner ℂ (ctqwUnitary θ hθ L t₀ (zVecL θ hθ L σ)) (zVecL θ hθ L τ)‖ = 1 :=
  Iff.rfl

/-- Perfect state transfer from `\sigma` to `\tau` at time `t_0` holds if and only if the node
probability `P_{t_0}(\tau)` starting from `Z_\sigma` equals `1`. -/
theorem hasPerfectStateTransfer_iff_ctqwProb (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ τ : Gamma) (t₀ : ℝ) :
    HasPerfectStateTransfer θ hθ L σ τ t₀ ↔
      ctqwProb θ hθ L (zVecL θ hθ L σ) t₀ τ = 1 := by
  rw [hasPerfectStateTransfer_def, ctqwProb_def, ctqwState_def, ← inner_conj_symm,
    Complex.norm_conj]
  simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg _) zero_le_one).symm

private lemma card_natPrefix_sdiff_sdiff_eq {L : ℕ} {σ γ : Gamma}
    (hσ : σ ∈ GammaL L) (hγ : γ ∈ GammaL L) :
    ((natPrefix L \ σ) \ γ).card = L + 1 - ((σ \ γ).card + γ.card) := by
  have hunion_sub : σ ∪ γ ⊆ natPrefix L :=
    Finset.union_subset ((mem_GammaL_iff L σ).mp hσ) ((mem_GammaL_iff L γ).mp hγ)
  have hunion_card : (σ ∪ γ).card = (σ \ γ).card + γ.card := by
    rw [← Finset.sdiff_union_self_eq_union,
      Finset.card_union_of_disjoint disjoint_sdiff_self_left]
  have hsdiff : (natPrefix L \ σ) \ γ = natPrefix L \ (σ ∪ γ) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hsdiff, Finset.card_sdiff_of_subset hunion_sub, card_natPrefix, hunion_card]

/-- At time `t = \pi / 2`, the CTQW evolution operator maps every canonical basis state
`Z_\sigma` (`\sigma \in \Gamma_L`) to the complementary basis state
`Z_{\mathbb{N}_L \setminus \sigma}`. -/
theorem ctqwUnitary_half_pi_zVecL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) :
    ctqwUnitary θ hθ L (Real.pi / 2) (zVecL θ hθ L σ) = zVecL θ hθ L (natPrefix L \ σ) := by
  have hσc : natPrefix L \ σ ∈ GammaL L := sdiff_mem_GammaL (natPrefix_mem_GammaL L)
  have hexp_lhs :
      ctqwUnitary θ hθ L (Real.pi / 2) (zVecL θ hθ L σ) =
        ∑ γ : GammaL L,
          ((((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) *
            (-1 : ℂ) ^ ((natPrefix L \ σ) \ γ.1).card) • hatWalshVec θ hθ L γ.1 := by
    rw [ctqwUnitary_eq_sum_dirac, sum_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
    change (Complex.exp
        (2 * Complex.I * ((L + 1 - γ.1.card : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
        inner ℂ (hatWalshVec θ hθ L γ.1) (zVecL θ hθ L σ)) • hatWalshVec θ hθ L γ.1 = _
    rw [inner_hatWalshVec_zVecL θ hθ L hσ γ.1]
    congr 1
    have hexp :
        2 * Complex.I * ((L + 1 - γ.1.card : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
          ((L + 1 - γ.1.card : ℕ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hcard_eq := card_natPrefix_sdiff_sdiff_eq hσ γ.2
    have hle : (σ \ γ.1).card + γ.1.card ≤ L + 1 := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_self_eq_union, ← card_natPrefix L]
      exact Finset.card_le_card
        (Finset.union_subset ((mem_GammaL_iff L σ).mp hσ) ((mem_GammaL_iff L γ.1).mp γ.2))
    have hsum_nat :
        (L + 1 - γ.1.card) + (σ \ γ.1).card =
          ((natPrefix L \ σ) \ γ.1).card + 2 * (σ \ γ.1).card := by
      omega
    calc
      (-1 : ℂ) ^ (L + 1 - γ.1.card) *
          ((((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) * (-1 : ℂ) ^ (σ \ γ.1).card)
        = (((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) *
            ((-1 : ℂ) ^ ((L + 1 - γ.1.card) + (σ \ γ.1).card)) := by
          rw [mul_left_comm, ← pow_add]
      _ = (((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) *
            ((-1 : ℂ) ^ (((natPrefix L \ σ) \ γ.1).card + 2 * (σ \ γ.1).card)) := by
          rw [hsum_nat]
      _ = (((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) *
            (-1 : ℂ) ^ ((natPrefix L \ σ) \ γ.1).card := by
          rw [pow_add (-1 : ℂ), pow_mul (-1 : ℂ)]
          norm_num
  have hexp_rhs :
      zVecL θ hθ L (natPrefix L \ σ) =
        ∑ γ : GammaL L,
          ((((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) *
            (-1 : ℂ) ^ ((natPrefix L \ σ) \ γ.1).card) • hatWalshVec θ hθ L γ.1 := by
    have hrepr := ((hatWalshBasis θ hθ L).sum_repr (zVecL θ hθ L (natPrefix L \ σ))).symm
    refine hrepr.trans (Finset.sum_congr rfl fun γ _ ↦ ?_)
    have hcoeff :
        ((hatWalshBasis θ hθ L).repr (zVecL θ hθ L (natPrefix L \ σ))) γ =
          inner ℂ (hatWalshVec θ hθ L γ.1) (zVecL θ hθ L (natPrefix L \ σ)) := by
      rw [(hatWalshBasis θ hθ L).repr_apply_apply, hatWalshBasis_apply]
    change ((hatWalshBasis θ hθ L).repr (zVecL θ hθ L (natPrefix L \ σ))) γ •
        (hatWalshBasis θ hθ L) γ = _
    rw [hcoeff, hatWalshBasis_apply, inner_hatWalshVec_zVecL θ hθ L hσc γ.1]
  exact hexp_lhs.trans hexp_rhs.symm

/-- Equivalence of PST criteria at time `t = \pi / 2` for nodes `\sigma, \tau \in \Gamma_L`:
`\mathrm{e}^{\mathrm{i} (\pi / 2) \Delta_L} Z_\sigma = Z_\tau`,
`\#(\sigma \triangle \tau) = L + 1`, and `\tau = \mathbb{N}_L \setminus \sigma` are mutually
equivalent. -/
theorem perfectStateTransfer_tfae (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ τ : Gamma} (hσ : σ ∈ GammaL L) (hτ : τ ∈ GammaL L) :
    List.TFAE
      [ctqwUnitary θ hθ L (Real.pi / 2) (zVecL θ hθ L σ) = zVecL θ hθ L τ,
       (symmDiff σ τ).card = L + 1,
       τ = natPrefix L \ σ] := by
  have hσc : natPrefix L \ σ ∈ GammaL L := sdiff_mem_GammaL (natPrefix_mem_GammaL L)
  tfae_have 1 ↔ 3 := by
    rw [ctqwUnitary_half_pi_zVecL θ hθ L hσ]
    constructor
    · intro hEq
      have hbasis :
          canonicalBasisL θ hθ L ⟨natPrefix L \ σ, hσc⟩ = canonicalBasisL θ hθ L ⟨τ, hτ⟩ := by
        simpa only [canonicalBasisL_apply] using hEq
      exact (congrArg Subtype.val
        ((canonicalBasisL θ hθ L).orthonormal.linearIndependent.injective hbasis)).symm
    · rintro rfl
      rfl
  tfae_have 2 ↔ 3 := by
    have hσsub : σ ⊆ natPrefix L := (mem_GammaL_iff L σ).mp hσ
    constructor
    · intro hcard
      have hsd_sub : symmDiff σ τ ⊆ natPrefix L :=
        (mem_GammaL_iff L (symmDiff σ τ)).mp (symmDiff_mem_GammaL hσ hτ)
      have hsd_eq : symmDiff σ τ = natPrefix L :=
        Finset.eq_of_subset_of_card_le hsd_sub (by rw [card_natPrefix, hcard])
      calc
        τ = symmDiff σ (symmDiff σ τ) := (symmDiff_symmDiff_cancel_left σ τ).symm
        _ = symmDiff σ (natPrefix L) := by rw [hsd_eq]
        _ = natPrefix L \ σ := by
          rw [symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hσsub, Finset.empty_union]
    · rintro rfl
      have hsd_eq : symmDiff σ (natPrefix L \ σ) = natPrefix L := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        constructor
        · rintro (⟨hxσ, _⟩ | ⟨⟨hxL, _⟩, _⟩)
          · exact hσsub hxσ
          · exact hxL
        · intro hxL
          by_cases hxσ : x ∈ σ
          · exact Or.inl ⟨hxσ, fun h ↦ h.2 hxσ⟩
          · exact Or.inr ⟨⟨hxL, hxσ⟩, hxσ⟩
      rw [hsd_eq, card_natPrefix]
  tfae_finish

/-- If `\mathrm{e}^{\mathrm{i} (\pi / 2) \Delta_L} Z_\sigma = Z_\tau` for
`\sigma, \tau \in \Gamma_L`, then the walk has PST from `\sigma` to `\tau` at `t = \pi / 2`. -/
theorem hasPerfectStateTransfer_half_pi_of_unitary (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) {σ τ : Gamma} (hτ : τ ∈ GammaL L)
    (hU : ctqwUnitary θ hθ L (Real.pi / 2) (zVecL θ hθ L σ) = zVecL θ hθ L τ) :
    HasPerfectStateTransfer θ hθ L σ τ (Real.pi / 2) := by
  rw [hasPerfectStateTransfer_def, hU, inner_zVecL θ hθ hτ hτ, ite_eq_left rfl, norm_one]

/-- If `\#(\sigma \triangle \tau) = L + 1` for `\sigma, \tau \in \Gamma_L`, then the walk has PST
from `\sigma` to `\tau` at `t = \pi / 2`. -/
theorem hasPerfectStateTransfer_half_pi_of_symmDiff (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) {σ τ : Gamma} (hσ : σ ∈ GammaL L) (hτ : τ ∈ GammaL L)
    (hcard : (symmDiff σ τ).card = L + 1) :
    HasPerfectStateTransfer θ hθ L σ τ (Real.pi / 2) := by
  have hU : ctqwUnitary θ hθ L (Real.pi / 2) (zVecL θ hθ L σ) = zVecL θ hθ L τ :=
    ((perfectStateTransfer_tfae θ hθ L hσ hτ).out 2 1).mp hcard
  exact hasPerfectStateTransfer_half_pi_of_unitary θ hθ L hτ hU

/-- If `\tau = \mathbb{N}_L \setminus \sigma` for `\sigma \in \Gamma_L`, then the walk has PST
from `\sigma` to `\tau` at `t = \pi / 2`. -/
theorem hasPerfectStateTransfer_half_pi_of_eq_sdiff (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) {σ τ : Gamma} (hσ : σ ∈ GammaL L) (hτ : τ = natPrefix L \ σ) :
    HasPerfectStateTransfer θ hθ L σ τ (Real.pi / 2) := by
  have hτL : τ ∈ GammaL L := by
    rw [hτ]
    exact sdiff_mem_GammaL (natPrefix_mem_GammaL L)
  have hU : ctqwUnitary θ hθ L (Real.pi / 2) (zVecL θ hθ L σ) = zVecL θ hθ L τ :=
    ((perfectStateTransfer_tfae θ hθ L hσ hτL).out 3 1).mp hτ
  exact hasPerfectStateTransfer_half_pi_of_unitary θ hθ L hτL hU

/-- Every node `\sigma \in \Gamma_L` exhibits perfect state transfer to its complementary node
`\mathbb{N}_L \setminus \sigma` at time `t = \pi / 2`. -/
theorem hasPerfectStateTransfer_half_pi_compl (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) {σ : Gamma} (hσ : σ ∈ GammaL L) :
    HasPerfectStateTransfer θ hθ L σ (natPrefix L \ σ) (Real.pi / 2) :=
  hasPerfectStateTransfer_half_pi_of_eq_sdiff θ hθ L hσ rfl

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Non-constant parameter sequence `\theta_n = 1 / (n + 2)` in `(0, 1)`. -/
noncomputable def biasedBernoulliSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem biasedBernoulliSeq_mem_Ioo (n : ℕ) :
    0 < biasedBernoulliSeq n ∧ biasedBernoulliSeq n < 1 := by
  rw [biasedBernoulliSeq]
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Joint non-vacuity witness at `L = 2` with the non-constant Bernoulli parameter sequence
`\theta_n = 1 / (n + 2)`: `8`-dimensional state space, `3`-regular hypercube graph, unitary
equivalence between `\Delta_2` and `\widetilde{\Delta}_2`, perfect state transfer at
`t = \pi / 2` from `\{0\}` to `\{1, 2\}`, and vacuum time-average return probability `5 / 16`. -/
theorem intendedDomainWitness_L2 :
    Module.finrank ℂ ↥(bernoulliSubspace biasedBernoulliSeq biasedBernoulliSeq_mem_Ioo 2) = 8 ∧
      biasedBernoulliSeq 0 ≠ biasedBernoulliSeq 1 ∧
      (cubeGraph 2).IsRegularOfDegree 3 ∧
      ((fourierIso biasedBernoulliSeq biasedBernoulliSeq_mem_Ioo
          2).symm.toLinearIsometry.toContinuousLinearMap ∘L
        laplacianL biasedBernoulliSeq biasedBernoulliSeq_mem_Ioo 2 ∘L
        (fourierIso biasedBernoulliSeq biasedBernoulliSeq_mem_Ioo
          2).toLinearIsometry.toContinuousLinearMap) = graphLaplacian 2 ∧
      HasPerfectStateTransfer biasedBernoulliSeq biasedBernoulliSeq_mem_Ioo 2
        ({0} : Gamma) ({1, 2} : Gamma) (Real.pi / 2) ∧
      timeAvgProb biasedBernoulliSeq biasedBernoulliSeq_mem_Ioo 2
        (zVecL biasedBernoulliSeq biasedBernoulliSeq_mem_Ioo 2 ∅) ∅ = 5 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_bernoulliSubspace]
    norm_num
  · norm_num [biasedBernoulliSeq]
  · exact cubeGraph_isRegularOfDegree 2
  · exact conj_laplacianL_eq_graphLaplacian biasedBernoulliSeq biasedBernoulliSeq_mem_Ioo 2
  · have h0 : ({0} : Gamma) ∈ GammaL 2 := by
      rw [mem_GammaL_iff_forall_le]
      intro k hk
      rw [Finset.mem_singleton] at hk
      omega
    have hcomp : ({1, 2} : Gamma) = natPrefix 2 \ ({0} : Gamma) := by
      rw [natPrefix_def]
      decide
    exact hasPerfectStateTransfer_half_pi_of_eq_sdiff
      biasedBernoulliSeq biasedBernoulliSeq_mem_Ioo 2 h0 hcomp
  · rw [timeAvgProb_vacuum_empty]
    norm_num [Nat.doubleFactorial]

end Papers.arxiv_2212_00020
