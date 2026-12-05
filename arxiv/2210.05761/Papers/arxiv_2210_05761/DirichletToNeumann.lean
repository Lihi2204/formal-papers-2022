module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05761.FiniteNetwork
public import Papers.arxiv_2210_05761.GeneralizedBanachiewiczHodge
public import Papers.arxiv_2210_05761.RelaxedZProblem

/-!
# Discrete Dirichlet Problem and the Dirichlet-to-Neumann Map

Subsection VI.B of Beard, Stefan, Viator Jr., and Welters (2023), *"Effective operators and their
variational principles for discrete electrical network problems"* (`arXiv:2210.05761`),
formalized under standard Lean axioms on canonical `Graph α β`, `Graph.Orientation`, and
`EuclideanSpace 𝕜 T` carriers:

* **Restriction and zero extension**: `IsNodePartition`, `nodeRestrict`, `nodeZeroExt`,
  `kerNodeRestrict`, `isometry_nodeZeroExt`, `adjoint_nodeZeroExt`, `adjoint_nodeRestrict`,
  `range_nodeZeroExt_left`, `range_nodeZeroExt_right`, `nodeZeroExt_comp_nodeRestrict_left`,
  `nodeZeroExt_comp_nodeRestrict_right`, `pinv_nodeZeroExt`, `isOrtho_kerNodeRestrict`,
  `sup_kerNodeRestrict_eq_top`.
* **Discrete Dirichlet problem and generalized Schur-complement DtN map**:
  `IsDiscreteDirichletSol`, `boundaryCurrent`, `IsDtNMap`, `kirchhoffBlock00`--`kirchhoffBlock11`,
  `kirchhoffBlockOp`, `nodeZeroExtToKer`, `dtnMap`, `exists_discreteDirichletSol`,
  `isDtNMap_dtnMap`, `existsUnique_dtnMap`, `dtnMap_eq_schurComp`, `isSelfAdjoint_dtnMap`,
  `dtnMap_nonneg`, `dtnMap_euclidConstOne`, `euclidConstOne_mem_ker_dtnMap`, `responseMatrix`,
  `responseMatrix_eq_toMatrix`, `isUnit_kirchhoffBlock11`, `existsUnique_discreteDirichletSol`.
* **Dirichlet Hodge decomposition, `Z`-problem, lift, and $\Lambda_\sigma = \Pi^* \sigma_* \Pi$**:
  `dirichletU`, `dirichletE`, `dirichletJ`, `isOrthogonalTriple_dirichlet`,
  `range_netGrad_eq_dirichletU_sup_dirichletE`, `dirichletEffectiveOp`,
  `exists_dirichletZSolution`, `isDirichletZSolution_iff`, `existsUnique_dirichletEffectiveOp`,
  `existsUnique_discreteDirichletSol_one`, `liftOp`, `liftOp_spec`,
  `dtnMap_eq_liftOp_comp_dirichletEffectiveOp`, and witness `threeNodePath_dtnMap_nonvacuous`.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
`\label{AssDtNMapGraphBddIntNodes}`, Remark (`aipsamp.tex:2030-2034`), Lemma
(`aipsamp.tex:2116-2121`), `\label{DtNZprob}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_05761

open ContinuousLinearMap Graph Submodule
open scoped ComplexOrder ContinuousLinearMap ENNReal Graph InnerProduct InnerProductSpace Matrix

universe u v

/-! ### Section 1: Boundary/Interior Node Partitions, Restriction, and Zero Extension -/

section NodePartitionAndRestriction
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}

/-- A pair `(B, I)` of finite vertex subsets partitions `V(G)` into nonempty boundary and
interior node sets. -/
def IsNodePartition (B I : Finset V(G)) : Prop :=
  (B : Set V(G)) ∪ (I : Set V(G)) = Set.univ ∧ Disjoint B I ∧ B.Nonempty ∧ I.Nonempty

theorem isNodePartition_def (B I : Finset V(G)) :
    IsNodePartition B I =
      ((B : Set V(G)) ∪ (I : Set V(G)) = Set.univ ∧ Disjoint B I ∧ B.Nonempty ∧ I.Nonempty) := by
  rw [IsNodePartition]

@[simp, grind =]
theorem isNodePartition_iff {B I : Finset V(G)} :
    IsNodePartition B I ↔
      (B : Set V(G)) ∪ (I : Set V(G)) = Set.univ ∧ Disjoint B I ∧ B.Nonempty ∧ I.Nonempty := by
  rw [IsNodePartition]

theorem IsNodePartition.symm {B I : Finset V(G)} (hBI : IsNodePartition B I) :
    IsNodePartition I B := by
  rw [isNodePartition_iff] at hBI ⊢
  exact ⟨by rw [Set.union_comm]; exact hBI.1, hBI.2.1.symm, hBI.2.2.2, hBI.2.2.1⟩

private lemma IsNodePartition.mem_or_mem {B I : Finset V(G)} (hBI : IsNodePartition B I)
    (p : V(G)) : p ∈ B ∨ p ∈ I := by
  have hp : p ∈ (B : Set V(G)) ∪ (I : Set V(G)) := by rw [hBI.1]; trivial
  exact hp

variable [Fintype V(G)]

/-- Bounded linear restriction map $|_S : \mathcal{F}(P_G, \mathbb{K}) \to
\mathcal{F}(S, \mathbb{K})$ defined by $(u|_S)(p) = u(p)$. -/
def nodeRestrict (S : Finset V(G)) : EuclideanSpace 𝕜 V(G) →L[𝕜] EuclideanSpace 𝕜 ↥S :=
  LinearMap.toContinuousLinearMap
    { toFun u := WithLp.toLp 2 fun p : ↥S ↦ u p.1
      map_add' _ _ := by ext p; simp
      map_smul' _ _ := by ext p; simp }

theorem nodeRestrict_def (S : Finset V(G)) :
    nodeRestrict (𝕜 := 𝕜) S =
      LinearMap.toContinuousLinearMap
        { toFun u := WithLp.toLp 2 fun p : ↥S ↦ u p.1
          map_add' _ _ := by ext p; simp
          map_smul' _ _ := by ext p; simp } := by rw [nodeRestrict]

@[simp, grind =] theorem nodeRestrict_apply (S : Finset V(G)) (u : EuclideanSpace 𝕜 V(G)) (p : ↥S) :
    nodeRestrict S u p = u p.1 := by rw [nodeRestrict_def]; rfl

@[simp, grind =] theorem nodeRestrict_euclidConstOne (S : Finset V(G)) :
    nodeRestrict S (euclidConstOne 𝕜 V(G)) = euclidConstOne 𝕜 ↥S := by ext p; simp

/-- Bounded linear zero-extension map $\iota_S : \mathcal{F}(S, \mathbb{K}) \to
\mathcal{F}(P_G, \mathbb{K})$ extending $f$ by $0$ outside $S$ without `DecidableEq`. -/
def nodeZeroExt (S : Finset V(G)) : EuclideanSpace 𝕜 ↥S →L[𝕜] EuclideanSpace 𝕜 V(G) :=
  let _ := Classical.decPred (· ∈ S)
  LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 fun p : V(G) ↦ if hp : p ∈ S then f ⟨p, hp⟩ else 0
      map_add' _ _ := by ext p; by_cases hp : p ∈ S <;> simp [hp]
      map_smul' _ _ := by ext p; by_cases hp : p ∈ S <;> simp [hp] }

theorem nodeZeroExt_def (S : Finset V(G)) :
    nodeZeroExt (𝕜 := 𝕜) S =
      let _ := Classical.decPred (· ∈ S)
      LinearMap.toContinuousLinearMap
        { toFun (f : EuclideanSpace 𝕜 ↥S) :=
            WithLp.toLp 2 fun p : V(G) ↦ if hp : p ∈ S then (f ⟨p, hp⟩ : 𝕜) else 0
          map_add' _ _ := by ext p; by_cases hp : p ∈ S <;> simp [hp]
          map_smul' _ _ := by ext p; by_cases hp : p ∈ S <;> simp [hp] } := by rw [nodeZeroExt]

@[simp, grind =] theorem nodeZeroExt_apply_of_mem {S : Finset V(G)} (f : EuclideanSpace 𝕜 ↥S)
    {p : V(G)} (hp : p ∈ S) : nodeZeroExt S f p = f ⟨p, hp⟩ := by rw [nodeZeroExt_def]; simp [hp]

@[simp, grind =] theorem nodeZeroExt_apply_of_notMem {S : Finset V(G)} (f : EuclideanSpace 𝕜 ↥S)
    {p : V(G)} (hp : p ∉ S) : nodeZeroExt S f p = 0 := by rw [nodeZeroExt_def]; simp [hp]

/-- Kernel subspace $\ker(|_S) \le \mathcal{F}(P_G, \mathbb{K})$. -/
def kerNodeRestrict (S : Finset V(G)) : Submodule 𝕜 (EuclideanSpace 𝕜 V(G)) :=
  LinearMap.ker (nodeRestrict (𝕜 := 𝕜) S).toLinearMap

theorem kerNodeRestrict_def (S : Finset V(G)) :
    kerNodeRestrict (𝕜 := 𝕜) S = LinearMap.ker (nodeRestrict (𝕜 := 𝕜) S).toLinearMap := by
  rw [kerNodeRestrict]

@[simp, grind =] theorem mem_kerNodeRestrict_iff {S : Finset V(G)} {u : EuclideanSpace 𝕜 V(G)} :
    u ∈ kerNodeRestrict S ↔ nodeRestrict S u = 0 := by
  rw [kerNodeRestrict_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

instance instCompleteSpaceKerNodeRestrict (S : Finset V(G)) :
    CompleteSpace ↥(kerNodeRestrict (𝕜 := 𝕜) S) :=
  (show IsClosed (kerNodeRestrict (𝕜 := 𝕜) S : Set (EuclideanSpace 𝕜 V(G))) by
    rw [kerNodeRestrict_def]; exact (nodeRestrict S).isClosed_ker).completeSpace_coe

@[simp, grind =] theorem nodeRestrict_comp_nodeZeroExt (S : Finset V(G)) :
    nodeRestrict (𝕜 := 𝕜) S ∘L nodeZeroExt S = 1 := by ext f ⟨p, hp⟩; simp [hp]

@[simp, grind =] theorem nodeRestrict_nodeZeroExt_self (S : Finset V(G))
    (f : EuclideanSpace 𝕜 ↥S) : nodeRestrict S (nodeZeroExt S f) = f :=
  DFunLike.congr_fun (nodeRestrict_comp_nodeZeroExt S) f

theorem nodeRestrict_nodeZeroExt_of_disjoint {S T : Finset V(G)} (hST : Disjoint S T)
    (f : EuclideanSpace 𝕜 ↥S) : nodeRestrict T (nodeZeroExt S f) = 0 := by
  ext ⟨p, hp⟩; simp [Finset.disjoint_right.mp hST hp]

theorem inner_nodeRestrict_left (S : Finset V(G)) (u : EuclideanSpace 𝕜 V(G))
    (f : EuclideanSpace 𝕜 ↥S) : ⟪nodeRestrict S u, f⟫_𝕜 = ⟪u, nodeZeroExt S f⟫_𝕜 := by
  classical
  rw [euclid_inner_eq_sum_star_mul, euclid_inner_eq_sum_star_mul, Finset.univ_eq_attach]
  have hsplit : (∑ p : V(G), starRingEnd 𝕜 (u p) * nodeZeroExt S f p) =
      ∑ p ∈ S, starRingEnd 𝕜 (u p) * nodeZeroExt S f p :=
    (Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by simp [hp]).symm
  rw [hsplit, ← Finset.sum_attach S]
  exact (Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ by simp [hp]).symm

@[simp, grind =] theorem inner_nodeZeroExt (S : Finset V(G)) (f₁ f₂ : EuclideanSpace 𝕜 ↥S) :
    ⟪nodeZeroExt S f₁, nodeZeroExt S f₂⟫_𝕜 = ⟪f₁, f₂⟫_𝕜 := by
  rw [← inner_nodeRestrict_left, nodeRestrict_nodeZeroExt_self]

@[simp] theorem norm_nodeZeroExt (S : Finset V(G)) (f : EuclideanSpace 𝕜 ↥S) :
    ‖nodeZeroExt S f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← RCLike.ofReal_inj (K := 𝕜)]
  simp only [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, inner_nodeZeroExt]

/-- Every zero-extension map `nodeZeroExt S` is an isometry. -/
theorem isometry_nodeZeroExt (S : Finset V(G)) : Isometry (nodeZeroExt (𝕜 := 𝕜) S) :=
  AddMonoidHomClass.isometry_of_norm (nodeZeroExt S) (norm_nodeZeroExt S)

@[simp, grind =] theorem adjoint_nodeZeroExt (S : Finset V(G)) :
    (nodeZeroExt (𝕜 := 𝕜) S)† = nodeRestrict S :=
  ContinuousLinearMap.ext fun u ↦ ext_inner_right 𝕜 fun f ↦ by
    rw [adjoint_inner_left, inner_nodeRestrict_left]

@[simp, grind =] theorem adjoint_nodeRestrict (S : Finset V(G)) :
    (nodeRestrict (𝕜 := 𝕜) S)† = nodeZeroExt S := by
  rw [← adjoint_nodeZeroExt, adjoint_adjoint]

/-- Moore–Penrose pseudoinverse relation $\iota_S^+ = |_S$, proved from the four Penrose
equations. -/
@[simp, grind =] theorem pinv_nodeZeroExt (S : Finset V(G)) :
    pinv (𝕜 := 𝕜) (nodeZeroExt S) = nodeRestrict S := by
  symm; rw [← eq_pinv_iff_isMoorePenroseInverse]
  have hYX : nodeRestrict (𝕜 := 𝕜) S ∘L nodeZeroExt S = 1 := nodeRestrict_comp_nodeZeroExt S
  have hXY_sa : IsSelfAdjoint (nodeZeroExt (𝕜 := 𝕜) S ∘L nodeRestrict S) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_nodeRestrict, adjoint_nodeZeroExt]
  have hYX_sa : IsSelfAdjoint (nodeRestrict (𝕜 := 𝕜) S ∘L nodeZeroExt S) :=
    hYX ▸ IsSelfAdjoint.one _
  have h1 : nodeZeroExt (𝕜 := 𝕜) S ∘L nodeRestrict S ∘L nodeZeroExt S = nodeZeroExt S := by
    ext f p; simp
  have h2 : nodeRestrict (𝕜 := 𝕜) S ∘L nodeZeroExt S ∘L nodeRestrict S = nodeRestrict S := by
    ext f p; simp
  exact ⟨congrArg toLinearMap h1, congrArg toLinearMap h2, hXY_sa.isSymmetric, hYX_sa.isSymmetric⟩

theorem add_nodeZeroExt_nodeRestrict {B I : Finset V(G)} (hBI : IsNodePartition B I)
    (u : EuclideanSpace 𝕜 V(G)) :
    nodeZeroExt B (nodeRestrict B u) + nodeZeroExt I (nodeRestrict I u) = u := by
  ext p; rw [WithLp.ofLp_add, Pi.add_apply]
  rcases hBI.mem_or_mem p with hpB | hpI
  · simp [hpB, Finset.disjoint_left.mp hBI.2.1 hpB]
  · simp [hpI, Finset.disjoint_right.mp hBI.2.1 hpI]

theorem range_nodeZeroExt_left {B I : Finset V(G)} (hBI : IsNodePartition B I) :
    LinearMap.range (nodeZeroExt (𝕜 := 𝕜) B).toLinearMap = kerNodeRestrict I := by
  ext u; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mem_kerNodeRestrict_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ nodeRestrict_nodeZeroExt_of_disjoint hBI.2.1 f,
    fun hu ↦ ⟨nodeRestrict B u, by simpa [hu] using add_nodeZeroExt_nodeRestrict hBI u⟩⟩

theorem range_nodeZeroExt_right {B I : Finset V(G)} (hBI : IsNodePartition B I) :
    LinearMap.range (nodeZeroExt (𝕜 := 𝕜) I).toLinearMap = kerNodeRestrict B :=
  range_nodeZeroExt_left hBI.symm

private lemma starProjection_eq_of_eq {M N : Submodule 𝕜 (EuclideanSpace 𝕜 V(G))} (h : M = N) :
    M.starProjection = N.starProjection := by subst h; rfl

theorem nodeZeroExt_comp_nodeRestrict_left {B I : Finset V(G)} (hBI : IsNodePartition B I) :
    nodeZeroExt (𝕜 := 𝕜) B ∘L nodeRestrict B = (kerNodeRestrict I).starProjection := by
  rw [← pinv_nodeZeroExt B, comp_pinv_eq_starProjection_range]
  exact starProjection_eq_of_eq (range_nodeZeroExt_left hBI)

theorem nodeZeroExt_comp_nodeRestrict_right {B I : Finset V(G)} (hBI : IsNodePartition B I) :
    nodeZeroExt (𝕜 := 𝕜) I ∘L nodeRestrict I = (kerNodeRestrict B).starProjection :=
  nodeZeroExt_comp_nodeRestrict_left hBI.symm

theorem isOrtho_kerNodeRestrict {B I : Finset V(G)} (hBI : IsNodePartition B I) :
    (kerNodeRestrict (𝕜 := 𝕜) I).IsOrtho (kerNodeRestrict B) := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
  obtain ⟨f, rfl⟩ := (SetLike.ext_iff.mp (range_nodeZeroExt_left (𝕜 := 𝕜) hBI) u).mpr hu
  change ⟪nodeZeroExt B f, v⟫_𝕜 = 0
  rw [← inner_conj_symm, ← inner_nodeRestrict_left, mem_kerNodeRestrict_iff.mp hv,
    inner_zero_left, map_zero]

theorem sup_kerNodeRestrict_eq_top {B I : Finset V(G)} (hBI : IsNodePartition B I) :
    kerNodeRestrict (𝕜 := 𝕜) I ⊔ kerNodeRestrict B = ⊤ := by
  rw [eq_top_iff]; intro u _
  rw [← add_nodeZeroExt_nodeRestrict hBI u, ← range_nodeZeroExt_left hBI,
    ← range_nodeZeroExt_right hBI]
  exact Submodule.add_mem_sup ⟨nodeRestrict B u, rfl⟩ ⟨nodeRestrict I u, rfl⟩

/-- Zero-extension map $\iota_0 : \mathcal{F}(P_{\partial G}, \mathbb{K}) \to H_0$ typed into
$H_0 = \ker(|_{P_{G^\circ}})$. -/
def nodeZeroExtToKer (B I : Finset V(G)) :
    EuclideanSpace 𝕜 ↥B →L[𝕜] ↥(kerNodeRestrict (𝕜 := 𝕜) I) :=
  (kerNodeRestrict I).subtypeL† ∘L nodeZeroExt B

theorem nodeZeroExtToKer_def (B I : Finset V(G)) :
    nodeZeroExtToKer (𝕜 := 𝕜) B I = (kerNodeRestrict I).subtypeL† ∘L nodeZeroExt B := by
  rw [nodeZeroExtToKer]

@[simp, grind =] theorem coe_nodeZeroExtToKer_of_disjoint {B I : Finset V(G)} (hBI : Disjoint B I)
    (f : EuclideanSpace 𝕜 ↥B) :
    (nodeZeroExtToKer B I f : EuclideanSpace 𝕜 V(G)) = nodeZeroExt B f := by
  rw [nodeZeroExtToKer_def, comp_apply, Submodule.adjoint_subtypeL,
    coe_orthogonalProjectionOnto_apply]
  exact starProjection_eq_self_iff.mpr
    (mem_kerNodeRestrict_iff.mpr (nodeRestrict_nodeZeroExt_of_disjoint hBI f))

@[simp, grind =] theorem adjoint_nodeZeroExtToKer (B I : Finset V(G)) :
    (nodeZeroExtToKer (𝕜 := 𝕜) B I)† = nodeRestrict B ∘L (kerNodeRestrict I).subtypeL := by
  rw [nodeZeroExtToKer_def, adjoint_comp, adjoint_adjoint, adjoint_nodeZeroExt]

end NodePartitionAndRestriction

/-! ### Section 2: Discrete Dirichlet Problem and DtN Map Generalized Schur Complement -/

section DirichletToNeumann
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}
  [Fintype V(G)] [Fintype E(G)]

/-- Discrete Dirichlet problem predicate: $(K_\sigma u)|_{P_{G^\circ}} = 0$ and
$u|_{P_{\partial G}} = f$. -/
def IsDiscreteDirichletSol (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) (f : EuclideanSpace 𝕜 ↥B) (u : EuclideanSpace 𝕜 V(G)) : Prop :=
  nodeRestrict I (kirchhoffOp o σ u) = 0 ∧ nodeRestrict B u = f

theorem isDiscreteDirichletSol_def (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) (f : EuclideanSpace 𝕜 ↥B) (u : EuclideanSpace 𝕜 V(G)) :
    IsDiscreteDirichletSol o σ B I f u =
      (nodeRestrict I (kirchhoffOp o σ u) = 0 ∧ nodeRestrict B u = f) := by
  rw [IsDiscreteDirichletSol]

@[simp, grind =] theorem isDiscreteDirichletSol_iff (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) (f : EuclideanSpace 𝕜 ↥B) (u : EuclideanSpace 𝕜 V(G)) :
    IsDiscreteDirichletSol o σ B I f u ↔
      nodeRestrict I (kirchhoffOp o σ u) = 0 ∧ nodeRestrict B u = f := by
  rw [IsDiscreteDirichletSol]

/-- Boundary source current $\phi = (K_\sigma u)|_{P_{\partial G}}$. -/
def boundaryCurrent (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B : Finset V(G)) (u : EuclideanSpace 𝕜 V(G)) : EuclideanSpace 𝕜 ↥B :=
  nodeRestrict B (kirchhoffOp o σ u)

theorem boundaryCurrent_def (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B : Finset V(G)) (u : EuclideanSpace 𝕜 V(G)) :
    boundaryCurrent o σ B u = nodeRestrict B (kirchhoffOp o σ u) := by rw [boundaryCurrent]

@[simp, grind =] theorem boundaryCurrent_apply (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B : Finset V(G)) (u : EuclideanSpace 𝕜 V(G)) (p : ↥B) :
    boundaryCurrent o σ B u p = kirchhoffOp o σ u p.1 := by
  rw [boundaryCurrent_def, nodeRestrict_apply]

/-- Dirichlet-to-Neumann (DtN) operator specification: $\Lambda(u|_{P_{\partial G}}) =
(K_\sigma u)|_{P_{\partial G}}$ whenever $(K_\sigma u)|_{P_{G^\circ}} = 0$. -/
def IsDtNMap (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) (Λ : EuclideanSpace 𝕜 ↥B →L[𝕜] EuclideanSpace 𝕜 ↥B) : Prop :=
  ∀ u : EuclideanSpace 𝕜 V(G),
    nodeRestrict I (kirchhoffOp o σ u) = 0 → Λ (nodeRestrict B u) = boundaryCurrent o σ B u

theorem isDtNMap_def (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) (Λ : EuclideanSpace 𝕜 ↥B →L[𝕜] EuclideanSpace 𝕜 ↥B) :
    IsDtNMap o σ B I Λ = (∀ u : EuclideanSpace 𝕜 V(G),
      nodeRestrict I (kirchhoffOp o σ u) = 0 → Λ (nodeRestrict B u) = boundaryCurrent o σ B u) :=
  by rw [IsDtNMap]

@[simp, grind =] theorem isDtNMap_iff (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) (Λ : EuclideanSpace 𝕜 ↥B →L[𝕜] EuclideanSpace 𝕜 ↥B) :
    IsDtNMap o σ B I Λ ↔ ∀ u : EuclideanSpace 𝕜 V(G),
      nodeRestrict I (kirchhoffOp o σ u) = 0 → Λ (nodeRestrict B u) = boundaryCurrent o σ B u :=
  by rw [IsDtNMap]

/-- `(0, 0)` block $(K_\sigma)_{00} : H_0 \to H_0$ of $K_\sigma$. -/
def kirchhoffBlock00 (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (I : Finset V(G)) : ↥(kerNodeRestrict (𝕜 := 𝕜) I) →L[𝕜] ↥(kerNodeRestrict (𝕜 := 𝕜) I) :=
  (kerNodeRestrict I).subtypeL† ∘L kirchhoffOp o σ ∘L (kerNodeRestrict I).subtypeL

/-- `(0, 1)` block $(K_\sigma)_{01} : H_1 \to H_0$ of $K_\sigma$. -/
def kirchhoffBlock01 (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) : ↥(kerNodeRestrict (𝕜 := 𝕜) B) →L[𝕜] ↥(kerNodeRestrict (𝕜 := 𝕜) I) :=
  (kerNodeRestrict I).subtypeL† ∘L kirchhoffOp o σ ∘L (kerNodeRestrict B).subtypeL

/-- `(1, 0)` block $(K_\sigma)_{10} : H_0 \to H_1$ of $K_\sigma$. -/
def kirchhoffBlock10 (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) : ↥(kerNodeRestrict (𝕜 := 𝕜) I) →L[𝕜] ↥(kerNodeRestrict (𝕜 := 𝕜) B) :=
  (kerNodeRestrict B).subtypeL† ∘L kirchhoffOp o σ ∘L (kerNodeRestrict I).subtypeL

/-- `(1, 1)` block $(K_\sigma)_{11} : H_1 \to H_1$ of $K_\sigma$. -/
def kirchhoffBlock11 (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B : Finset V(G)) : ↥(kerNodeRestrict (𝕜 := 𝕜) B) →L[𝕜] ↥(kerNodeRestrict (𝕜 := 𝕜) B) :=
  (kerNodeRestrict B).subtypeL† ∘L kirchhoffOp o σ ∘L (kerNodeRestrict B).subtypeL

theorem kirchhoffBlock00_def (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (I : Finset V(G)) :
    kirchhoffBlock00 o σ I =
      (kerNodeRestrict I).subtypeL† ∘L kirchhoffOp o σ ∘L (kerNodeRestrict I).subtypeL := by
  rw [kirchhoffBlock00]

theorem kirchhoffBlock01_def (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (B I : Finset V(G)) :
    kirchhoffBlock01 o σ B I =
      (kerNodeRestrict I).subtypeL† ∘L kirchhoffOp o σ ∘L (kerNodeRestrict B).subtypeL := by
  rw [kirchhoffBlock01]

theorem kirchhoffBlock10_def (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (B I : Finset V(G)) :
    kirchhoffBlock10 o σ B I =
      (kerNodeRestrict B).subtypeL† ∘L kirchhoffOp o σ ∘L (kerNodeRestrict I).subtypeL := by
  rw [kirchhoffBlock10]

theorem kirchhoffBlock11_def (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (B : Finset V(G)) :
    kirchhoffBlock11 o σ B =
      (kerNodeRestrict B).subtypeL† ∘L kirchhoffOp o σ ∘L (kerNodeRestrict B).subtypeL := by
  rw [kirchhoffBlock11]

/-- `2 × 2` block representation of $K_\sigma$ on $H_0 \oplus_2 H_1$. -/
def kirchhoffBlockOp (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) :
    WithLp 2 (↥(kerNodeRestrict (𝕜 := 𝕜) I) × ↥(kerNodeRestrict (𝕜 := 𝕜) B)) →L[𝕜]
      WithLp 2 (↥(kerNodeRestrict (𝕜 := 𝕜) I) × ↥(kerNodeRestrict (𝕜 := 𝕜) B)) :=
  blockOp (kirchhoffBlock00 o σ I) (kirchhoffBlock01 o σ B I)
    (kirchhoffBlock10 o σ B I) (kirchhoffBlock11 o σ B)

theorem kirchhoffBlockOp_def (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (B I : Finset V(G)) :
    kirchhoffBlockOp o σ B I = blockOp (kirchhoffBlock00 o σ I) (kirchhoffBlock01 o σ B I)
      (kirchhoffBlock10 o σ B I) (kirchhoffBlock11 o σ B) := by rw [kirchhoffBlockOp]

/-- Dirichlet-to-Neumann (DtN) operator $\Lambda_\sigma = \iota_0^* (K_\sigma / (K_\sigma)_{11})
\iota_0 \in \mathcal{L}(\mathcal{F}(P_{\partial G}, \mathbb{K}))$. -/
def dtnMap (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) : EuclideanSpace 𝕜 ↥B →L[𝕜] EuclideanSpace 𝕜 ↥B :=
  (nodeZeroExtToKer B I)† ∘L genSchurComp11 (kirchhoffBlockOp o σ B I) ∘L nodeZeroExtToKer B I

theorem dtnMap_def (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) :
    dtnMap o σ B I = (nodeZeroExtToKer B I)† ∘L genSchurComp11 (kirchhoffBlockOp o σ B I) ∘L
      nodeZeroExtToKer B I := by rw [dtnMap]

/-- Generalized Schur-complement formula $\Lambda_\sigma = \iota_0^* ((K_\sigma)_{00} -
(K_\sigma)_{01} (K_\sigma)_{11}^+ (K_\sigma)_{10}) \iota_0$. -/
theorem dtnMap_eq_schurComp (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (B I : Finset V(G)) :
    dtnMap o σ B I = (nodeZeroExtToKer B I)† ∘L
      (kirchhoffBlock00 o σ I - kirchhoffBlock01 o σ B I ∘L
        pinv (𝕜 := 𝕜) (kirchhoffBlock11 o σ B) ∘L kirchhoffBlock10 o σ B I) ∘L
      nodeZeroExtToKer B I := by
  rw [dtnMap_def, kirchhoffBlockOp_def, genSchurComp11_blockOp]

omit [Fintype E(G)] in
private lemma isOrthogonalTriple_kerNodeRestrict {B I : Finset V(G)} (hBI : IsNodePartition B I) :
    IsOrthogonalTriple (kerNodeRestrict (𝕜 := 𝕜) I) (kerNodeRestrict B) ⊥ :=
  ⟨Submodule.isClosed_of_finiteDimensional _, Submodule.isClosed_of_finiteDimensional _,
    Submodule.isClosed_of_finiteDimensional _, isOrtho_kerNodeRestrict hBI,
    Submodule.isOrtho_iff_inner_eq.mpr <| by simp, Submodule.isOrtho_iff_inner_eq.mpr <| by simp,
    by rw [sup_bot_eq, sup_kerNodeRestrict_eq_top hBI]⟩

private lemma kirchhoffBlockOp_eq_zBlockUpperLeft {B I : Finset V(G)} (hBI : IsNodePartition B I)
    (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) :
    kirchhoffBlockOp o σ B I =
      zBlockUpperLeft (isOrthogonalTriple_kerNodeRestrict hBI) (kirchhoffOp o σ) := by
  rw [kirchhoffBlockOp_def, zBlockUpperLeft_def, kirchhoffBlock00_def, kirchhoffBlock01_def,
    kirchhoffBlock10_def, kirchhoffBlock11_def, zBlock00_def, zBlock01_def, zBlock10_def,
    zBlock11_def, IsOrthogonalTriple.orthoTo₀_def, IsOrthogonalTriple.orthoTo₁_def,
    Submodule.adjoint_subtypeL, Submodule.adjoint_subtypeL]

/-- Solvability of the discrete Dirichlet problem for every $f$ under $0 \le \sigma$. -/
theorem exists_discreteDirichletSol (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ)
    (f : EuclideanSpace 𝕜 ↥B) :
    ∃ u : EuclideanSpace 𝕜 V(G), IsDiscreteDirichletSol o σ B I f u := by
  have hP := isOrthogonalTriple_kerNodeRestrict (𝕜 := 𝕜) hBI
  have hUL := zBlockUpperLeft_nonneg hP (kirchhoffOp_nonneg o hσ)
  obtain ⟨⟨w₀, x₁, z⟩, hsol⟩ := exists_zSolution_of_ker_le_ker hP
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL) (nodeZeroExtToKer B I f)
  have hK : kirchhoffOp o σ ((nodeZeroExtToKer B I f : _) + (x₁ : _)) = w₀ := by
    have hz : (z : EuclideanSpace 𝕜 V(G)) = 0 := (Submodule.mem_bot (R := 𝕜)).mp z.2
    simpa [hz] using ((isZSolution_iff hP (kirchhoffOp o σ) _ (w₀, x₁, z)).mp hsol).symm
  refine ⟨(nodeZeroExtToKer B I f : _) + (x₁ : _),
    by rw [hK]; exact mem_kerNodeRestrict_iff.mp w₀.2,
    by rw [map_add, coe_nodeZeroExtToKer_of_disjoint hBI.2.1, nodeRestrict_nodeZeroExt_self,
        mem_kerNodeRestrict_iff.mp x₁.2, add_zero]⟩

/-- Under $0 \le \sigma$ and `IsNodePartition B I`, `dtnMap o σ B I` satisfies `IsDtNMap`. -/
theorem isDtNMap_dtnMap (o : G.Orientation) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    IsDtNMap o σ B I (dtnMap o σ B I) := by
  rw [isDtNMap_iff]; intro u huI
  have hP := isOrthogonalTriple_kerNodeRestrict (𝕜 := 𝕜) hBI
  have hUL := zBlockUpperLeft_nonneg hP (kirchhoffOp_nonneg o hσ)
  set x₀ : ↥(kerNodeRestrict (𝕜 := 𝕜) I) := nodeZeroExtToKer B I (nodeRestrict B u)
  set x₁ : ↥(kerNodeRestrict (𝕜 := 𝕜) B) := nodeZeroExtToKer I B (nodeRestrict I u)
  set w₀ : ↥(kerNodeRestrict (𝕜 := 𝕜) I) := ⟨kirchhoffOp o σ u, mem_kerNodeRestrict_iff.mpr huI⟩
  have hu_eq : (x₀ : EuclideanSpace 𝕜 V(G)) + (x₁ : _) = u := by
    rw [coe_nodeZeroExtToKer_of_disjoint hBI.2.1, coe_nodeZeroExtToKer_of_disjoint hBI.2.1.symm]
    exact add_nodeZeroExt_nodeRestrict hBI u
  have hsol : IsZSolution hP (kirchhoffOp o σ) x₀ (w₀, x₁, 0) := by
    rw [isZSolution_iff, Submodule.coe_zero, add_zero, hu_eq]
  have hw₀ : w₀ = genSchurComp11 (kirchhoffBlockOp o σ B I) x₀ := by
    rw [kirchhoffBlockOp_eq_zBlockUpperLeft hBI o σ, ← relaxedEffectiveOp_def]
    exact isEffectiveOp_relaxedEffectiveOp hP (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
      (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL) x₀ w₀ x₁ 0 hsol
  rw [dtnMap_def, comp_apply, comp_apply, ← hw₀, adjoint_nodeZeroExtToKer, comp_apply,
    Submodule.subtypeL_apply, boundaryCurrent_def]

/-- Existence and uniqueness of the Dirichlet-to-Neumann map under `0 ≤ σ`. -/
theorem existsUnique_dtnMap (o : G.Orientation) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    ∃! Λ : EuclideanSpace 𝕜 ↥B →L[𝕜] EuclideanSpace 𝕜 ↥B, IsDtNMap o σ B I Λ := by
  refine ⟨dtnMap o σ B I, isDtNMap_dtnMap o hBI hσ, fun Λ hΛ ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨u, huI, huB⟩ := exists_discreteDirichletSol o hBI hσ f
  have h1 := hΛ u huI; have h2 := isDtNMap_dtnMap o hBI hσ u huI
  rw [huB] at h1 h2; exact h1.trans h2.symm

theorem dtnMap_nonneg (o : G.Orientation) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    0 ≤ dtnMap o σ B I := by
  have hP := isOrthogonalTriple_kerNodeRestrict (𝕜 := 𝕜) hBI
  have hS0 : 0 ≤ genSchurComp11 (kirchhoffBlockOp o σ B I) := by
    rw [kirchhoffBlockOp_eq_zBlockUpperLeft hBI o σ, ← relaxedEffectiveOp_def]
    exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg hP (kirchhoffOp_nonneg o hσ)).2.2.2.1
  rw [dtnMap_def, nonneg_iff_isPositive]
  exact (nonneg_iff_isPositive.mp hS0).adjoint_conj (nodeZeroExtToKer B I)

theorem isSelfAdjoint_dtnMap (o : G.Orientation) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    IsSelfAdjoint (dtnMap o σ B I) :=
  (nonneg_iff_isPositive.mp (dtnMap_nonneg o hBI hσ)).isSelfAdjoint

@[grind =] theorem dtnMap_euclidConstOne (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    dtnMap o σ B I (euclidConstOne 𝕜 ↥B) = 0 := by
  have h := isDtNMap_dtnMap o hBI hσ (euclidConstOne 𝕜 V(G))
    (by rw [kirchhoffOp_euclidConstOne, map_zero])
  rwa [nodeRestrict_euclidConstOne, boundaryCurrent_def, kirchhoffOp_euclidConstOne, map_zero] at h

theorem euclidConstOne_mem_ker_dtnMap (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    euclidConstOne 𝕜 ↥B ∈ LinearMap.ker (dtnMap o σ B I).toLinearMap :=
  dtnMap_euclidConstOne o hBI hσ

/-- Response matrix $[\Lambda_\sigma]_{\alpha_{P_{\partial G}}}^{\alpha_{P_{\partial G}}}$ of the
electrical network $(P_G, E_G, \sigma)$ in the standard orthonormal basis on $P_{\partial G}$. -/
def responseMatrix (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (B I : Finset V(G)) : Matrix ↥B ↥B 𝕜 :=
  Matrix.of fun p q ↦ dtnMap o σ B I (euclidDeltaVec 𝕜 q) p

theorem responseMatrix_def (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (B I : Finset V(G)) :
    responseMatrix o σ B I = Matrix.of fun p q ↦ dtnMap o σ B I (euclidDeltaVec 𝕜 q) p := by
  rw [responseMatrix]

@[simp, grind =] theorem responseMatrix_apply (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (B I : Finset V(G)) (p q : ↥B) :
    responseMatrix o σ B I p q = dtnMap o σ B I (euclidDeltaVec 𝕜 q) p := by
  rw [responseMatrix_def]; rfl

theorem responseMatrix_eq_toMatrix [DecidableEq V(G)] (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (B I : Finset V(G)) :
    responseMatrix o σ B I = (dtnMap o σ B I).toLinearMap.toMatrix
      (EuclideanSpace.basisFun ↥B 𝕜).toBasis (EuclideanSpace.basisFun ↥B 𝕜).toBasis := by
  ext p q; simp only [responseMatrix_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, euclidBasisFun_eq_euclidDeltaVec]

/-- On a connected network with $0 \le \sigma$ and `IsUnit σ`, $(K_\sigma)_{11}$ is invertible. -/
theorem isUnit_kirchhoffBlock11 (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) (hG : G.Connected)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) (hunit : IsUnit σ) :
    IsUnit (kirchhoffBlock11 o σ B) := by
  obtain ⟨p₀, hp₀⟩ := hBI.2.2.1; have _ : Nonempty V(G) := ⟨p₀⟩
  have hP := isOrthogonalTriple_kerNodeRestrict (𝕜 := 𝕜) hBI
  have hinj : Function.Injective (kirchhoffBlock11 o σ B) := by
    change Function.Injective (kirchhoffBlock11 o σ B).toLinearMap
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    have hx11 : x ∈ LinearMap.ker (zBlock11 hP (kirchhoffOp o σ)).toLinearMap := by
      rwa [zBlock11_def, IsOrthogonalTriple.orthoTo₁_def, ← Submodule.adjoint_subtypeL,
        ← kirchhoffBlock11_def]
    have hx01 := ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg hP
      (zBlockUpperLeft_nonneg hP (kirchhoffOp_nonneg o hσ)) hx11
    have hPB : (kerNodeRestrict B).starProjection (kirchhoffOp o σ x) = 0 := by
      simpa [kirchhoffBlock11_def, Submodule.adjoint_subtypeL] using congrArg Subtype.val hx
    have hPI : (kerNodeRestrict I).starProjection (kirchhoffOp o σ x) = 0 := by
      simpa [zBlock01_def, IsOrthogonalTriple.orthoTo₀_def] using congrArg Subtype.val hx01
    have hKu : kirchhoffOp o σ (x : EuclideanSpace 𝕜 V(G)) = 0 := by
      have hL := DFunLike.congr_fun (nodeZeroExt_comp_nodeRestrict_left hBI) (kirchhoffOp o σ x)
      have hR := DFunLike.congr_fun (nodeZeroExt_comp_nodeRestrict_right hBI) (kirchhoffOp o σ x)
      rw [comp_apply] at hL hR
      rw [← add_nodeZeroExt_nodeRestrict hBI (kirchhoffOp o σ x), hL, hR, hPI, hPB, add_zero]
    have hx_grad : (x : EuclideanSpace 𝕜 V(G)) ∈ LinearMap.ker (netGrad o 𝕜).toLinearMap := by
      rwa [← ker_kirchhoffOp_eq_ker_netGrad o hunit hσ]
    rw [(connected_iff_ker_netGrad_eq_span_euclidConstOne o).mp hG,
      Submodule.mem_span_singleton] at hx_grad
    obtain ⟨c, hc⟩ := hx_grad
    have hxp₀ : (x : EuclideanSpace 𝕜 V(G)) p₀ = 0 := by
      simpa using congr_fun (congrArg WithLp.ofLp (mem_kerNodeRestrict_iff.mp x.2)) ⟨p₀, hp₀⟩
    rw [← hc, WithLp.ofLp_smul, Pi.smul_apply, euclidConstOne_apply, smul_eq_mul, mul_one] at hxp₀
    subst hxp₀; exact Subtype.ext (by rw [← hc, zero_smul]; rfl)
  exact isUnit_iff_bijective.mpr ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Unique solvability of the discrete Dirichlet problem on a connected network with `IsUnit σ`. -/
theorem existsUnique_discreteDirichletSol (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) (hG : G.Connected)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) (hunit : IsUnit σ)
    (f : EuclideanSpace 𝕜 ↥B) :
    ∃! u : EuclideanSpace 𝕜 V(G), IsDiscreteDirichletSol o σ B I f u := by
  obtain ⟨u, hu⟩ := exists_discreteDirichletSol o hBI hσ f
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  set w : ↥(kerNodeRestrict (𝕜 := 𝕜) B) :=
    ⟨v - u, by rw [mem_kerNodeRestrict_iff, map_sub, hv.2, hu.2, sub_self]⟩
  have hw11 : kirchhoffBlock11 o σ B w = 0 := Subtype.ext <| by
    rw [kirchhoffBlock11_def, comp_apply, comp_apply, Submodule.adjoint_subtypeL,
      coe_orthogonalProjectionOnto_apply, Submodule.coe_zero, Submodule.subtypeL_apply,
      ← DFunLike.congr_fun (nodeZeroExt_comp_nodeRestrict_right hBI) (kirchhoffOp o σ w),
      comp_apply, map_sub, map_sub, hv.1, hu.1, sub_self, map_zero]
  have hw_inj := (isUnit_iff_bijective.mp (isUnit_kirchhoffBlock11 o hBI hG hσ hunit)).1
  exact sub_eq_zero.mp (congrArg Subtype.val (hw_inj (hw11.trans (map_zero _).symm)))

end DirichletToNeumann

/-! ### Section 3: Dirichlet Hodge Decomposition, `Z`-Problem, Lift, and $\Pi^* \sigma_* \Pi$ -/

section DirichletHodgeAndZProblem
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}
  [Fintype V(G)] [Fintype E(G)]

/-- Discrete harmonic-gradient subspace $\mathcal{U} = \{Du : (D^\bullet D u)|_{P_{G^\circ}} = 0\}$.
-/
def dirichletU (o : G.Orientation) (I : Finset V(G)) : Submodule 𝕜 (EuclideanSpace 𝕜 E(G)) where
  carrier := {V | ∃ u : EuclideanSpace 𝕜 V(G),
    nodeRestrict I (netDiv o 𝕜 (netGrad o 𝕜 u)) = 0 ∧ netGrad o 𝕜 u = V}
  add_mem' := fun ⟨u, huI, hu⟩ ⟨v, hvI, hv⟩ ↦
    ⟨u + v, by simp [map_add, huI, hvI], by rw [map_add, hu, hv]⟩
  zero_mem' := ⟨0, by simp, map_zero _⟩
  smul_mem' := fun c _ ⟨u, huI, hu⟩ ↦ ⟨c • u, by simp [map_smul, huI], by rw [map_smul, hu]⟩

/-- Zero-boundary-potential gradient subspace $\mathcal{E} = \{Du : u|_{P_{\partial G}} = 0\}$. -/
def dirichletE (o : G.Orientation) (B : Finset V(G)) : Submodule 𝕜 (EuclideanSpace 𝕜 E(G)) where
  carrier := {V | ∃ u : EuclideanSpace 𝕜 V(G), nodeRestrict B u = 0 ∧ netGrad o 𝕜 u = V}
  add_mem' := fun ⟨u, huB, hu⟩ ⟨v, hvB, hv⟩ ↦
    ⟨u + v, by simp [map_add, huB, hvB], by rw [map_add, hu, hv]⟩
  zero_mem' := ⟨0, map_zero _, map_zero _⟩
  smul_mem' := fun c _ ⟨u, huB, hu⟩ ↦ ⟨c • u, by simp [map_smul, huB], by rw [map_smul, hu]⟩

/-- Divergence-free cycle subspace $\mathcal{J} = \ker D^\bullet$. -/
def dirichletJ (o : G.Orientation) : Submodule 𝕜 (EuclideanSpace 𝕜 E(G)) :=
  LinearMap.ker (netDiv o 𝕜).toLinearMap

theorem dirichletU_def (o : G.Orientation) (I : Finset V(G)) :
    (dirichletU (𝕜 := 𝕜) o I : Set (EuclideanSpace 𝕜 E(G))) =
      {V | ∃ u : EuclideanSpace 𝕜 V(G),
        nodeRestrict I (netDiv o 𝕜 (netGrad o 𝕜 u)) = 0 ∧ netGrad o 𝕜 u = V} := by
  rw [dirichletU]; rfl

theorem dirichletE_def (o : G.Orientation) (B : Finset V(G)) :
    (dirichletE (𝕜 := 𝕜) o B : Set (EuclideanSpace 𝕜 E(G))) =
      {V | ∃ u : EuclideanSpace 𝕜 V(G), nodeRestrict B u = 0 ∧ netGrad o 𝕜 u = V} := by
  rw [dirichletE]; rfl

theorem dirichletJ_def (o : G.Orientation) :
    dirichletJ (𝕜 := 𝕜) o = LinearMap.ker (netDiv o 𝕜).toLinearMap := by rw [dirichletJ]

@[simp, grind =] theorem mem_dirichletU_iff {o : G.Orientation} {I : Finset V(G)}
    {V : EuclideanSpace 𝕜 E(G)} : V ∈ dirichletU o I ↔
      ∃ u : EuclideanSpace 𝕜 V(G),
        nodeRestrict I (netDiv o 𝕜 (netGrad o 𝕜 u)) = 0 ∧ netGrad o 𝕜 u = V := by
  rw [← SetLike.mem_coe, dirichletU_def]; rfl

@[simp, grind =] theorem mem_dirichletE_iff {o : G.Orientation} {B : Finset V(G)}
    {V : EuclideanSpace 𝕜 E(G)} : V ∈ dirichletE o B ↔
      ∃ u : EuclideanSpace 𝕜 V(G), nodeRestrict B u = 0 ∧ netGrad o 𝕜 u = V := by
  rw [← SetLike.mem_coe, dirichletE_def]; rfl

@[simp, grind =] theorem mem_dirichletJ_iff {o : G.Orientation} {V : EuclideanSpace 𝕜 E(G)} :
    V ∈ dirichletJ o ↔ netDiv o 𝕜 V = 0 := by
  rw [dirichletJ_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

instance instCompleteSpaceDirichletU (o : G.Orientation) (I : Finset V(G)) :
    CompleteSpace ↥(dirichletU (𝕜 := 𝕜) o I) :=
  (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe

instance instCompleteSpaceDirichletE (o : G.Orientation) (B : Finset V(G)) :
    CompleteSpace ↥(dirichletE (𝕜 := 𝕜) o B) :=
  (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe

instance instCompleteSpaceDirichletJ (o : G.Orientation) :
    CompleteSpace ↥(dirichletJ (𝕜 := 𝕜) o) :=
  (show IsClosed (dirichletJ (𝕜 := 𝕜) o : Set (EuclideanSpace 𝕜 E(G))) by
    rw [dirichletJ_def]; exact (netDiv o 𝕜).isClosed_ker).completeSpace_coe

private def dirichletProjJ (o : G.Orientation) :
    EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G) :=
  (dirichletJ (𝕜 := 𝕜) o).subtypeL ∘L (dirichletJ (𝕜 := 𝕜) o).subtypeL†

private def dirichletGradI (o : G.Orientation) (I : Finset V(G)) :
    EuclideanSpace 𝕜 V(G) →L[𝕜] EuclideanSpace 𝕜 E(G) :=
  netGrad o 𝕜 ∘L (nodeZeroExt (𝕜 := 𝕜) I ∘L nodeRestrict I)

private lemma dirichletHodge_identities (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) :
    dirichletProjJ (𝕜 := 𝕜) o ∘L dirichletGradI o I = 0 ∧
      LinearMap.range ((dirichletProjJ (𝕜 := 𝕜) o)†).toLinearMap = dirichletJ o ∧
      LinearMap.ker (dirichletProjJ (𝕜 := 𝕜) o).toLinearMap =
        LinearMap.range (netGrad o 𝕜).toLinearMap ∧
      LinearMap.range (dirichletGradI (𝕜 := 𝕜) o I).toLinearMap = dirichletE o B ∧
      LinearMap.ker ((dirichletProjJ (𝕜 := 𝕜) o)† ∘L dirichletProjJ o +
          dirichletGradI o I ∘L (dirichletGradI o I)†).toLinearMap = dirichletU o I := by
  let Q : EuclideanSpace 𝕜 E(G) →L[𝕜] ↥(dirichletJ (𝕜 := 𝕜) o) := (dirichletJ (𝕜 := 𝕜) o).subtypeL†
  have hJ_orth : (dirichletJ (𝕜 := 𝕜) o)ᗮ = LinearMap.range (netGrad o 𝕜).toLinearMap := by
    rw [dirichletJ_def, ← orthogonal_range_netGrad o, Submodule.orthogonal_orthogonal]
  have hkerT : LinearMap.ker (dirichletProjJ (𝕜 := 𝕜) o).toLinearMap =
      LinearMap.range (netGrad o 𝕜).toLinearMap := by
    rw [← hJ_orth]; ext V
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal, dirichletProjJ,
      comp_apply]
    refine ⟨fun h0 W hW ↦ ?_, fun hW ↦ ?_⟩
    · have h0' : Q V = 0 := Subtype.ext (by simpa using h0)
      have h1 := adjoint_inner_right (dirichletJ (𝕜 := 𝕜) o).subtypeL ⟨W, hW⟩ V
      change ⟪⟨W, hW⟩, Q V⟫_𝕜 = ⟪W, V⟫_𝕜 at h1
      rw [h0', inner_zero_right] at h1; exact h1.symm
    · have h0' : Q V = 0 := ext_inner_left 𝕜 fun ⟨W, hW_mem⟩ ↦ by
        dsimp only [Q]; rw [inner_zero_right, adjoint_inner_right]; exact hW W hW_mem
      change (dirichletJ (𝕜 := 𝕜) o).subtypeL (Q V) = 0; rw [h0', map_zero]
  have hTU : dirichletProjJ (𝕜 := 𝕜) o ∘L dirichletGradI o I = 0 :=
    ContinuousLinearMap.ext fun a ↦ by
      rw [comp_apply, zero_apply]
      have hmem : dirichletGradI (𝕜 := 𝕜) o I a ∈ LinearMap.range (netGrad o 𝕜).toLinearMap :=
        ⟨_, rfl⟩
      rwa [← hkerT] at hmem
  have hranT : LinearMap.range ((dirichletProjJ (𝕜 := 𝕜) o)†).toLinearMap = dirichletJ o := by
    have hTsa : (dirichletProjJ (𝕜 := 𝕜) o)† = dirichletProjJ o := by
      rw [dirichletProjJ, adjoint_comp, adjoint_adjoint]
    rw [hTsa]
    refine le_antisymm (by rintro _ ⟨V, rfl⟩; exact (Q V).2) fun V hV ↦ ⟨V, ?_⟩
    have hid : Q V = ⟨V, hV⟩ := ext_inner_left 𝕜 fun ⟨W, hW⟩ ↦ by
      dsimp only [Q]; rw [adjoint_inner_right]; rfl
    rw [ContinuousLinearMap.coe_coe, dirichletProjJ, comp_apply]; exact congrArg Subtype.val hid
  have hranU : LinearMap.range (dirichletGradI (𝕜 := 𝕜) o I).toLinearMap = dirichletE o B := by
    ext V; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, dirichletGradI, comp_apply,
      mem_dirichletE_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨nodeZeroExt I (nodeRestrict I a),
      nodeRestrict_nodeZeroExt_of_disjoint hBI.2.1.symm _, ha⟩, fun ⟨u, huB, hu⟩ ↦ ⟨u, ?_⟩⟩
    have huI : nodeZeroExt I (nodeRestrict I u) = u := by
      simpa [huB] using add_nodeZeroExt_nodeRestrict hBI u
    rw [huI, hu]
  have hadj : (dirichletGradI (𝕜 := 𝕜) o I)† =
      -((nodeZeroExt (𝕜 := 𝕜) I ∘L nodeRestrict I) ∘L netDiv o 𝕜) := by
    rw [dirichletGradI, adjoint_comp, adjoint_comp, adjoint_netGrad, adjoint_nodeRestrict,
      adjoint_nodeZeroExt, comp_neg]
  have hkerUadj : ∀ V, V ∈ LinearMap.ker ((dirichletGradI (𝕜 := 𝕜) o I)†).toLinearMap ↔
      nodeRestrict I (netDiv o 𝕜 V) = 0 := fun V ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hadj, neg_apply, neg_eq_zero, comp_apply,
      comp_apply]
    exact ⟨fun h ↦ by simpa using congrArg (nodeRestrict I) h, fun h ↦ by rw [h, map_zero]⟩
  have hkerL : LinearMap.ker ((dirichletProjJ (𝕜 := 𝕜) o)† ∘L dirichletProjJ o +
      dirichletGradI o I ∘L (dirichletGradI o I)†).toLinearMap = dirichletU o I := by
    rw [ker_hodgeLaplacian, hkerT]; ext V
    simp only [Submodule.mem_inf, LinearMap.mem_range, ContinuousLinearMap.coe_coe, hkerUadj,
      mem_dirichletU_iff]
    exact ⟨fun ⟨⟨u, hu⟩, hI⟩ ↦ ⟨u, hu ▸ hI, hu⟩, fun ⟨u, huI, hu⟩ ↦ ⟨⟨u, hu⟩, hu ▸ huI⟩⟩
  exact ⟨hTU, hranT, hkerT, hranU, hkerL⟩

/-- Discrete Dirichlet Hodge triple decomposition:
$\mathcal{F}(E_G, \mathbb{K}) = \mathcal{U} \oplus^\perp \mathcal{E} \oplus^\perp \mathcal{J}$. -/
theorem isOrthogonalTriple_dirichlet (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) :
    IsOrthogonalTriple (dirichletU (𝕜 := 𝕜) o I) (dirichletE o B) (dirichletJ o) := by
  obtain ⟨hTU, hranT, _, hranU, hkerL⟩ := dirichletHodge_identities (𝕜 := 𝕜) o hBI
  obtain ⟨h1, h2, h3, htop⟩ := hodge_decomposition _ _ hTU
  rw [hranT, hkerL] at h1; rw [hranT, hranU] at h2; rw [hkerL, hranU] at h3
  rw [hranT, hkerL, hranU] at htop
  exact IsOrthogonalTriple.rotateLeft
    ⟨Submodule.isClosed_of_finiteDimensional _, Submodule.isClosed_of_finiteDimensional _,
      Submodule.isClosed_of_finiteDimensional _, h1, h2, h3, htop⟩

/-- Gradient-range decomposition $\mathrm{ran}\, D = \mathcal{U} \oplus^\perp \mathcal{E}$. -/
theorem range_netGrad_eq_dirichletU_sup_dirichletE (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) :
    LinearMap.range (netGrad o 𝕜).toLinearMap = dirichletU o I ⊔ dirichletE o B := by
  obtain ⟨hTU, _, hkerT, hranU, hkerL⟩ := dirichletHodge_identities (𝕜 := 𝕜) o hBI
  have hsup := (ker_eq_ker_hodgeLaplacian_sup_range _ _ hTU).2
  rwa [hkerT, hkerL, hranU] at hsup

/-- Effective operator $\sigma_* \in \mathcal{L}(\mathcal{U})$ of the discrete Dirichlet
`Z`-problem $(\mathcal{F}(E_G, \mathbb{K}), \mathcal{U}, \mathcal{E}, \mathcal{J}, \sigma)$. -/
def dirichletEffectiveOp (o : G.Orientation) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) :
    ↥(dirichletU (𝕜 := 𝕜) o I) →L[𝕜] ↥(dirichletU (𝕜 := 𝕜) o I) :=
  relaxedEffectiveOp (isOrthogonalTriple_dirichlet o hBI) σ

theorem dirichletEffectiveOp_def (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) :
    dirichletEffectiveOp o hBI σ = relaxedEffectiveOp (isOrthogonalTriple_dirichlet o hBI) σ := by
  rw [dirichletEffectiveOp]

theorem dirichletEffectiveOp_eq_sub (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) :
    dirichletEffectiveOp o hBI σ = zBlock00 (isOrthogonalTriple_dirichlet o hBI) σ -
      zBlock01 (isOrthogonalTriple_dirichlet o hBI) σ ∘L
        pinv (𝕜 := 𝕜) (zBlock11 (isOrthogonalTriple_dirichlet o hBI) σ) ∘L
        zBlock10 (isOrthogonalTriple_dirichlet o hBI) σ := by
  rw [dirichletEffectiveOp_def, relaxedEffectiveOp_eq_sub]

@[simp, grind =] theorem dirichletEffectiveOp_apply (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (V₀ : ↥(dirichletU (𝕜 := 𝕜) o I)) :
    dirichletEffectiveOp o hBI σ V₀ = zBlock00 (isOrthogonalTriple_dirichlet o hBI) σ V₀ -
      zBlock01 (isOrthogonalTriple_dirichlet o hBI) σ
        (pinv (𝕜 := 𝕜) (zBlock11 (isOrthogonalTriple_dirichlet o hBI) σ)
          (zBlock10 (isOrthogonalTriple_dirichlet o hBI) σ V₀)) := by
  rw [dirichletEffectiveOp_def, relaxedEffectiveOp_apply]

theorem exists_dirichletZSolution (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ)
    (V₀ : ↥(dirichletU (𝕜 := 𝕜) o I)) :
    ∃ sol : ↥(dirichletU (𝕜 := 𝕜) o I) × ↥(dirichletE (𝕜 := 𝕜) o B) × ↥(dirichletJ (𝕜 := 𝕜) o),
      IsZSolution (isOrthogonalTriple_dirichlet o hBI) σ V₀ sol := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_dirichlet o hBI) hσ
  exact exists_zSolution_of_ker_le_ker (isOrthogonalTriple_dirichlet o hBI)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL) V₀

/-- Explicit affine solution formulas for the Dirichlet `Z`-problem under $0 \le \sigma$. -/
theorem isDirichletZSolution_iff (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ)
    (V₀ I₀ : ↥(dirichletU (𝕜 := 𝕜) o I)) (V : ↥(dirichletE (𝕜 := 𝕜) o B))
    (I' : ↥(dirichletJ (𝕜 := 𝕜) o)) :
    IsZSolution (isOrthogonalTriple_dirichlet o hBI) σ V₀ (I₀, V, I') ↔
      I₀ = dirichletEffectiveOp o hBI σ V₀ ∧
      (∃ K ∈ LinearMap.ker (zBlock11 (isOrthogonalTriple_dirichlet o hBI) σ).toLinearMap,
        V = -pinv (𝕜 := 𝕜) (zBlock11 (isOrthogonalTriple_dirichlet o hBI) σ)
          (zBlock10 (isOrthogonalTriple_dirichlet o hBI) σ V₀) + K) ∧
      I' = zBlock20 (isOrthogonalTriple_dirichlet o hBI) σ V₀ +
        zBlock21 (isOrthogonalTriple_dirichlet o hBI) σ V := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_dirichlet o hBI) hσ
  rw [dirichletEffectiveOp_def]
  exact isZSolution_iff_relaxed (isOrthogonalTriple_dirichlet o hBI)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL) V₀ I₀ V I'

theorem isEffectiveOp_dirichletEffectiveOp (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    IsEffectiveOp (isOrthogonalTriple_dirichlet o hBI) σ (dirichletEffectiveOp o hBI σ) := by
  rw [dirichletEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg (isOrthogonalTriple_dirichlet o hBI) hσ).1

theorem existsUnique_dirichletEffectiveOp (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    ∃! σ_star : ↥(dirichletU (𝕜 := 𝕜) o I) →L[𝕜] ↥(dirichletU (𝕜 := 𝕜) o I),
      IsEffectiveOp (isOrthogonalTriple_dirichlet o hBI) σ σ_star := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_dirichlet o hBI) hσ
  exact existsUnique_effectiveOp_relaxed (isOrthogonalTriple_dirichlet o hBI)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL)

theorem isSelfAdjoint_dirichletEffectiveOp (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    IsSelfAdjoint (dirichletEffectiveOp o hBI σ) := by
  rw [dirichletEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg (isOrthogonalTriple_dirichlet o hBI) hσ).2.1

theorem dirichletEffectiveOp_nonneg (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    0 ≤ dirichletEffectiveOp o hBI σ := by
  rw [dirichletEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg (isOrthogonalTriple_dirichlet o hBI) hσ).2.2.2.1

theorem dirichletEffectiveOp_le_zBlock00 (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    dirichletEffectiveOp o hBI σ ≤ zBlock00 (isOrthogonalTriple_dirichlet o hBI) σ := by
  rw [dirichletEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg (isOrthogonalTriple_dirichlet o hBI) hσ).2.2.2.2

/-- Unique solvability of the discrete Dirichlet problem at $\sigma = 1$ on connected $G$. -/
theorem existsUnique_discreteDirichletSol_one (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) (hG : G.Connected) (f : EuclideanSpace 𝕜 ↥B) :
    ∃! u : EuclideanSpace 𝕜 V(G),
      IsDiscreteDirichletSol o (1 : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) B I f u :=
  existsUnique_discreteDirichletSol o hBI hG
    (nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one) isUnit_one f

private lemma netGrad_mem_dirichletU_of_sol_one {o : G.Orientation} {B I : Finset V(G)}
    {f : EuclideanSpace 𝕜 ↥B} {u : EuclideanSpace 𝕜 V(G)}
    (hu : IsDiscreteDirichletSol o
      (1 : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) B I f u) :
    netGrad o 𝕜 u ∈ dirichletU o I :=
  mem_dirichletU_iff.mpr ⟨u, by
    have huI := hu.1; rwa [kirchhoffOp_one, comp_apply, neg_apply, map_neg, neg_eq_zero] at huI,
    rfl⟩

private def liftLinearMap (o : G.Orientation) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    (hG : G.Connected) : EuclideanSpace 𝕜 ↥B →ₗ[𝕜] ↥(dirichletU (𝕜 := 𝕜) o I) where
  toFun f := ⟨netGrad o 𝕜
      (Classical.choose (existsUnique_discreteDirichletSol_one o hBI hG f).exists),
    netGrad_mem_dirichletU_of_sol_one
      (Classical.choose_spec (existsUnique_discreteDirichletSol_one o hBI hG f).exists)⟩
  map_add' f g := by
    let uf := Classical.choose (existsUnique_discreteDirichletSol_one o hBI hG f).exists
    let ug := Classical.choose (existsUnique_discreteDirichletSol_one o hBI hG g).exists
    have huf := (isDiscreteDirichletSol_iff o 1 B I f uf).mp
      (Classical.choose_spec (existsUnique_discreteDirichletSol_one o hBI hG f).exists)
    have hug := (isDiscreteDirichletSol_iff o 1 B I g ug).mp
      (Classical.choose_spec (existsUnique_discreteDirichletSol_one o hBI hG g).exists)
    have hsum := (isDiscreteDirichletSol_iff o 1 B I (f + g) (uf + ug)).mpr
      ⟨by rw [map_add, map_add, huf.1, hug.1, add_zero], by rw [map_add, huf.2, hug.2]⟩
    have heq := (existsUnique_discreteDirichletSol_one o hBI hG (f + g)).unique
      (Classical.choose_spec (existsUnique_discreteDirichletSol_one o hBI hG (f + g)).exists) hsum
    exact Subtype.ext (by change netGrad o 𝕜 _ = netGrad o 𝕜 uf + netGrad o 𝕜 ug; rw [heq, map_add])
  map_smul' c f := by
    let uf := Classical.choose (existsUnique_discreteDirichletSol_one o hBI hG f).exists
    have huf := (isDiscreteDirichletSol_iff o 1 B I f uf).mp
      (Classical.choose_spec (existsUnique_discreteDirichletSol_one o hBI hG f).exists)
    have hsmul := (isDiscreteDirichletSol_iff o 1 B I (c • f) (c • uf)).mpr
      ⟨by rw [map_smul, map_smul, huf.1, smul_zero], by rw [map_smul, huf.2]⟩
    have heq := (existsUnique_discreteDirichletSol_one o hBI hG (c • f)).unique
      (Classical.choose_spec (existsUnique_discreteDirichletSol_one o hBI hG (c • f)).exists) hsmul
    exact Subtype.ext (by change netGrad o 𝕜 _ = c • netGrad o 𝕜 uf; rw [heq, map_smul])

/-- Harmonic lift operator $\Pi \in \mathcal{L}(\mathcal{F}(P_{\partial G}, \mathbb{K}),
\mathcal{U})$ on connected $G$, mapping $f$ to $Du$ for the unique $\sigma = 1$ solution $u$. -/
def liftOp (o : G.Orientation) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    (hG : G.Connected) : EuclideanSpace 𝕜 ↥B →L[𝕜] ↥(dirichletU (𝕜 := 𝕜) o I) :=
  LinearMap.toContinuousLinearMap (liftLinearMap o hBI hG)

theorem coe_liftOp_eq_of_isDiscreteDirichletSol_one (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) (hG : G.Connected) {f : EuclideanSpace 𝕜 ↥B}
    {u : EuclideanSpace 𝕜 V(G)}
    (hu : IsDiscreteDirichletSol o
      (1 : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) B I f u) :
    (liftOp o hBI hG f : EuclideanSpace 𝕜 E(G)) = netGrad o 𝕜 u := by
  have heq := (existsUnique_discreteDirichletSol_one o hBI hG f).unique
    (Classical.choose_spec (existsUnique_discreteDirichletSol_one o hBI hG f).exists) hu
  rw [liftOp]; exact congrArg (netGrad o 𝕜) heq

theorem liftOp_spec (o : G.Orientation) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    (hG : G.Connected) (f : EuclideanSpace 𝕜 ↥B) :
    ∃! u : EuclideanSpace 𝕜 V(G),
      IsDiscreteDirichletSol o (1 : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) B I f u ∧
        (liftOp o hBI hG f : EuclideanSpace 𝕜 E(G)) = netGrad o 𝕜 u := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_discreteDirichletSol_one o hBI hG f
  exact ⟨u, ⟨hu, coe_liftOp_eq_of_isDiscreteDirichletSol_one o hBI hG hu⟩,
    fun v ⟨hv, _⟩ ↦ huniq v hv⟩

/-- Effective-operator representation of the DtN map on connected $G$:
$\Lambda_\sigma = \Pi^* \sigma_* \Pi$. -/
theorem dtnMap_eq_liftOp_comp_dirichletEffectiveOp (o : G.Orientation) {B I : Finset V(G)}
    (hBI : IsNodePartition B I) (hG : G.Connected)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    dtnMap o σ B I =
      (liftOp o hBI hG)† ∘L dirichletEffectiveOp o hBI σ ∘L liftOp o hBI hG := by
  have hRhsSa := (isSelfAdjoint_dirichletEffectiveOp o hBI hσ).adjoint_conj (liftOp o hBI hG)
  refine eq_of_isSelfAdjoint_of_forall_inner_eq (isSelfAdjoint_dtnMap o hBI hσ) hRhsSa fun f ↦ ?_
  obtain ⟨uf, ⟨huf_sol, hLiftF⟩, _⟩ := liftOp_spec o hBI hG f
  set V₀ : ↥(dirichletU (𝕜 := 𝕜) o I) := liftOp o hBI hG f
  have hH := isOrthogonalTriple_dirichlet (𝕜 := 𝕜) o hBI
  obtain ⟨⟨I₀, V, I'⟩, hZsol⟩ := exists_dirichletZSolution o hBI hσ V₀
  have hI₀_eq : I₀ = dirichletEffectiveOp o hBI σ V₀ :=
    isEffectiveOp_dirichletEffectiveOp o hBI hσ V₀ I₀ V I' hZsol
  have hZeq := (isZSolution_iff hH σ V₀ (I₀, V, I')).mp hZsol
  obtain ⟨v, hvB, hvGrad⟩ := mem_dirichletE_iff.mp V.2
  set u : EuclideanSpace 𝕜 V(G) := uf + v
  have huB : nodeRestrict B u = f := by rw [map_add, huf_sol.2, hvB, add_zero]
  have hDu : netGrad o 𝕜 u = (V₀ : EuclideanSpace 𝕜 E(G)) + (V : _) := by
    rw [map_add, ← hLiftF, hvGrad]
  have hI₀_div : nodeRestrict I (netDiv o 𝕜 (I₀ : EuclideanSpace 𝕜 E(G))) = 0 := by
    obtain ⟨w, hwI, hwGrad⟩ := mem_dirichletU_iff.mp I₀.2; rwa [← hwGrad]
  have huI : nodeRestrict I (kirchhoffOp o σ u) = 0 := by
    rw [kirchhoffOp_apply, hDu, ← hZeq, map_add, mem_dirichletJ_iff.mp I'.2, add_zero, map_neg,
      hI₀_div, neg_zero]
  have hΛf : dtnMap o σ B I f = nodeRestrict B (kirchhoffOp o σ u) := by
    rw [← huB, isDtNMap_dtnMap o hBI hσ u huI, boundaryCurrent_def]
  have horth : ⟪(V₀ : EuclideanSpace 𝕜 E(G)), (I₀ : _)⟫_𝕜 =
      ⟪(V₀ : EuclideanSpace 𝕜 E(G)) + (V : _), σ ((V₀ : _) + (V : _))⟫_𝕜 := by
    rw [← hZeq, inner_add_left, inner_add_right, inner_add_right,
      hH.isOrtho₀₂.inner_eq V₀.2 I'.2, hH.isOrtho₀₁.symm.inner_eq V.2 I₀.2,
      hH.isOrtho₁₂.inner_eq V.2 I'.2, add_zero, add_zero, add_zero]
  have hquad : ⟪u, kirchhoffOp o σ u⟫_𝕜 = ⟪f, dtnMap o σ B I f⟫_𝕜 := by
    calc ⟪u, kirchhoffOp o σ u⟫_𝕜
        = ⟪nodeZeroExt B (nodeRestrict B u) + nodeZeroExt I (nodeRestrict I u),
            kirchhoffOp o σ u⟫_𝕜 := by rw [add_nodeZeroExt_nodeRestrict hBI u]
      _ = ⟪nodeRestrict B u, nodeRestrict B (kirchhoffOp o σ u)⟫_𝕜 +
            ⟪nodeRestrict I u, nodeRestrict I (kirchhoffOp o σ u)⟫_𝕜 := by
          rw [inner_add_left]; congr 1 <;> rw [← adjoint_inner_right, adjoint_nodeZeroExt]
      _ = ⟪f, dtnMap o σ B I f⟫_𝕜 := by rw [huI, inner_zero_right, add_zero, huB, hΛf]
  calc ⟪f, dtnMap o σ B I f⟫_𝕜
      = ⟪u, kirchhoffOp o σ u⟫_𝕜 := hquad.symm
    _ = ⟪netGrad o 𝕜 u, σ (netGrad o 𝕜 u)⟫_𝕜 := inner_kirchhoffOp_self o σ u
    _ = ⟪(V₀ : EuclideanSpace 𝕜 E(G)) + (V : _), σ ((V₀ : _) + (V : _))⟫_𝕜 := by rw [hDu]
    _ = ⟪(V₀ : EuclideanSpace 𝕜 E(G)), (I₀ : _)⟫_𝕜 := horth.symm
    _ = ⟪V₀, dirichletEffectiveOp o hBI σ V₀⟫_𝕜 := by rw [← hI₀_eq, Submodule.coe_inner]
    _ = ⟪f, ((liftOp o hBI hG)† ∘L dirichletEffectiveOp o hBI σ ∘L liftOp o hBI hG) f⟫_𝕜 := by
        rw [comp_apply, comp_apply, adjoint_inner_right]

end DirichletHodgeAndZProblem

/-! ### Section 4: Concrete Three-Node Path Network Non-Vacuity Witness -/

section ThreeNodePathWitness

/-- Concrete three-vertex, two-edge loopless path graph `0 — 1 — 2` on `Fin 3` and `Fin 2`. -/
def threeNodePathGraph : Graph (Fin 3) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    if e = 0 then (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) else (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  isLink_symm e _ := ⟨fun x y h ↦ by fin_cases e <;> simp_all [or_comm, and_comm]⟩
  eq_or_eq_of_isLink_of_isLink e x y z w h1 h2 := by
    fin_cases e <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by fin_cases e; exacts [⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩, ⟨1, 2, Or.inl ⟨rfl, rfl⟩⟩],
      fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp] private lemma vertexSet_threeNodePathGraph : V(threeNodePathGraph) = Set.univ := by
  rw [threeNodePathGraph]

@[simp] private lemma edgeSet_threeNodePathGraph : E(threeNodePathGraph) = Set.univ := by
  rw [threeNodePathGraph]

private lemma mem_vertexSet_threeNodePathGraph (x : Fin 3) : x ∈ V(threeNodePathGraph) := by simp
private lemma mem_edgeSet_threeNodePathGraph (e : Fin 2) : e ∈ E(threeNodePathGraph) := by simp

private lemma isLink_threeNodePathGraph (e : Fin 2) (x y : Fin 3) :
    threeNodePathGraph.IsLink e x y ↔
      if e = 0 then (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) else (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  conv_lhs => rw [threeNodePathGraph]

instance instFintypeVertexThreeNodePathGraph : Fintype V(threeNodePathGraph) :=
  Fintype.ofFinite V(threeNodePathGraph)

instance instFintypeEdgeThreeNodePathGraph : Fintype E(threeNodePathGraph) :=
  Fintype.ofFinite E(threeNodePathGraph)

instance instNonemptyVertexThreeNodePathGraph : Nonempty V(threeNodePathGraph) :=
  ⟨⟨0, mem_vertexSet_threeNodePathGraph 0⟩⟩

instance instLooplessThreeNodePathGraph : threeNodePathGraph.Loopless where
  not_isLoopAt e x := by
    rw [IsLoopAt, isLink_threeNodePathGraph]; fin_cases e <;> fin_cases x <;> decide

/-- Canonical path orientation `0 → 1 → 2` on `threeNodePathGraph`. -/
def threeNodePathOrientation : threeNodePathGraph.Orientation where
  tail e := if e.1 = 0 then ⟨0, mem_vertexSet_threeNodePathGraph 0⟩
    else ⟨1, mem_vertexSet_threeNodePathGraph 1⟩
  head e := if e.1 = 0 then ⟨1, mem_vertexSet_threeNodePathGraph 1⟩
    else ⟨2, mem_vertexSet_threeNodePathGraph 2⟩
  isLink := fun ⟨e, _⟩ ↦ by rw [isLink_threeNodePathGraph]; fin_cases e <;> exact Or.inl ⟨rfl, rfl⟩

@[simp] private lemma threeNodePathOrientation_tail (e : E(threeNodePathGraph)) :
    threeNodePathOrientation.tail e = if e.1 = 0 then ⟨0, mem_vertexSet_threeNodePathGraph 0⟩
      else ⟨1, mem_vertexSet_threeNodePathGraph 1⟩ := by rw [threeNodePathOrientation]

@[simp] private lemma threeNodePathOrientation_head (e : E(threeNodePathGraph)) :
    threeNodePathOrientation.head e = if e.1 = 0 then ⟨1, mem_vertexSet_threeNodePathGraph 1⟩
      else ⟨2, mem_vertexSet_threeNodePathGraph 2⟩ := by rw [threeNodePathOrientation]

theorem connected_threeNodePathGraph : threeNodePathGraph.Connected := by
  rw [connected_iff_ker_netGrad_eq_span_euclidConstOne (𝕜 := ℝ) threeNodePathOrientation]
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (euclidConstOne_mem_ker_netGrad threeNodePathOrientation)))
  intro f hf; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have he0 := congr_fun (congrArg WithLp.ofLp hf) ⟨0, mem_edgeSet_threeNodePathGraph 0⟩
  have he1 := congr_fun (congrArg WithLp.ofLp hf) ⟨1, mem_edgeSet_threeNodePathGraph 1⟩
  simp only [netGrad_apply, threeNodePathOrientation_head, threeNodePathOrientation_tail,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, WithLp.ofLp_zero, Pi.zero_apply,
    sub_eq_zero] at he0 he1
  refine Submodule.mem_span_singleton.mpr ⟨f ⟨0, mem_vertexSet_threeNodePathGraph 0⟩, ?_⟩
  ext ⟨p, _⟩; rw [WithLp.ofLp_smul, Pi.smul_apply, euclidConstOne_apply, smul_eq_mul, mul_one]
  fin_cases p
  · rfl
  · exact he0.symm
  · exact he0.symm.trans he1.symm

/-- Boundary node set `{0, 2}` of `threeNodePathGraph`. -/
def threeNodeBoundary : Finset V(threeNodePathGraph) :=
  {⟨0, mem_vertexSet_threeNodePathGraph 0⟩, ⟨2, mem_vertexSet_threeNodePathGraph 2⟩}

/-- Interior node set `{1}` of `threeNodePathGraph`. -/
def threeNodeInterior : Finset V(threeNodePathGraph) :=
  {⟨1, mem_vertexSet_threeNodePathGraph 1⟩}

theorem isNodePartition_threeNodePath :
    IsNodePartition threeNodeBoundary threeNodeInterior := by
  rw [isNodePartition_iff, threeNodeBoundary, threeNodeInterior]
  refine ⟨by ext ⟨x, _⟩; fin_cases x <;> simp, ?_,
    ⟨⟨0, mem_vertexSet_threeNodePathGraph 0⟩, by simp⟩,
    ⟨⟨1, mem_vertexSet_threeNodePathGraph 1⟩, by simp⟩⟩
  rw [Finset.disjoint_left]; rintro ⟨x, _⟩ hxB hxI; fin_cases x <;> simp_all [Subtype.ext_iff]

/-- Intended-domain non-vacuity witness on `threeNodePathGraph` (`0 → 1 → 2`) with boundary
`{0, 2}`, interior `{1}`, and unit conductivity $\sigma = 1$. -/
theorem threeNodePath_dtnMap_nonvacuous (𝕜 : Type*) [RCLike 𝕜] :
    threeNodePathGraph.Connected ∧
      IsNodePartition threeNodeBoundary threeNodeInterior ∧
      Nontrivial ↥threeNodeBoundary ∧
      Nonempty ↥threeNodeInterior ∧
      Nontrivial ↥(dirichletU (𝕜 := 𝕜) threeNodePathOrientation threeNodeInterior) ∧
      Nontrivial ↥(dirichletE (𝕜 := 𝕜) threeNodePathOrientation threeNodeBoundary) ∧
      dtnMap threeNodePathOrientation
          (1 : EuclideanSpace 𝕜 E(threeNodePathGraph) →L[𝕜]
            EuclideanSpace 𝕜 E(threeNodePathGraph))
          threeNodeBoundary threeNodeInterior ≠ 0 ∧
      dirichletEffectiveOp threeNodePathOrientation isNodePartition_threeNodePath
          (1 : EuclideanSpace 𝕜 E(threeNodePathGraph) →L[𝕜]
            EuclideanSpace 𝕜 E(threeNodePathGraph)) ≠ 0 := by
  have hBI := isNodePartition_threeNodePath; have hG := connected_threeNodePathGraph
  let oneOp : EuclideanSpace 𝕜 E(threeNodePathGraph) →L[𝕜]
      EuclideanSpace 𝕜 E(threeNodePathGraph) := 1
  have hpos : 0 ≤ oneOp := nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  let b0 : ↥threeNodeBoundary := ⟨⟨0, mem_vertexSet_threeNodePathGraph 0⟩,
    by rw [threeNodeBoundary]; simp⟩
  let b2 : ↥threeNodeBoundary := ⟨⟨2, mem_vertexSet_threeNodePathGraph 2⟩,
    by rw [threeNodeBoundary]; simp⟩
  let u : EuclideanSpace 𝕜 V(threeNodePathGraph) := WithLp.toLp 2 fun p ↦ (p.1.val : 𝕜)
  have hDu : ∀ e : E(threeNodePathGraph), netGrad threeNodePathOrientation 𝕜 u e = 1 := by
    rintro ⟨e, _⟩; fin_cases e <;> simp [netGrad_apply, u]; norm_num
  have hsum_edge (f : E(threeNodePathGraph) → 𝕜) : (∑ e : E(threeNodePathGraph), f e) =
      f ⟨0, mem_edgeSet_threeNodePathGraph 0⟩ + f ⟨1, mem_edgeSet_threeNodePathGraph 1⟩ := by
    have huniv : (Finset.univ : Finset E(threeNodePathGraph)) =
        {⟨0, mem_edgeSet_threeNodePathGraph 0⟩, ⟨1, mem_edgeSet_threeNodePathGraph 1⟩} := by
      ext ⟨e, _⟩; fin_cases e <;> simp
    rw [huniv, Finset.sum_pair (by decide)]
  have huI_div : nodeRestrict threeNodeInterior
      (netDiv threeNodePathOrientation 𝕜 (netGrad threeNodePathOrientation 𝕜 u)) = 0 := by
    ext ⟨⟨p, _⟩, hp⟩; rw [threeNodeInterior, Finset.mem_singleton, Subtype.ext_iff] at hp; subst hp
    rw [nodeRestrict_apply, WithLp.ofLp_zero, Pi.zero_apply, netDiv_apply, Finset.sum_filter,
      Finset.sum_filter, hsum_edge, hsum_edge]; simp [hDu, Subtype.ext_iff]
  let uU : ↥(dirichletU (𝕜 := 𝕜) threeNodePathOrientation threeNodeInterior) :=
    ⟨netGrad threeNodePathOrientation 𝕜 u, mem_dirichletU_iff.mpr ⟨u, huI_div, rfl⟩⟩
  have hDu_ne : uU ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have he := congr_fun (congrArg WithLp.ofLp (congrArg Subtype.val h0))
      ⟨0, mem_edgeSet_threeNodePathGraph 0⟩
    rwa [show (uU : EuclideanSpace 𝕜 E(threeNodePathGraph)) _ = _ from hDu _] at he
  let v : EuclideanSpace 𝕜 V(threeNodePathGraph) :=
    WithLp.toLp 2 fun p ↦ if p.1 = 1 then (1 : 𝕜) else 0
  have hvB : nodeRestrict threeNodeBoundary v = 0 := by
    ext ⟨⟨p, _⟩, hp⟩; rw [threeNodeBoundary, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · have hp0 : p = 0 := congrArg Subtype.val hp; subst hp0; simp [v]
    · have hp2 : p = 2 := congrArg Subtype.val hp; subst hp2; simp [v]
  let vE : ↥(dirichletE (𝕜 := 𝕜) threeNodePathOrientation threeNodeBoundary) :=
    ⟨netGrad threeNodePathOrientation 𝕜 v, mem_dirichletE_iff.mpr ⟨v, hvB, rfl⟩⟩
  have hDv_ne : vE ≠ 0 := fun h0 ↦ by
    have he := congr_fun (congrArg WithLp.ofLp (congrArg Subtype.val h0))
      ⟨0, mem_edgeSet_threeNodePathGraph 0⟩
    change netGrad threeNodePathOrientation 𝕜 v ⟨0, _⟩ = 0 at he; simp [netGrad_apply, v] at he
  have huI_K : nodeRestrict threeNodeInterior
      (kirchhoffOp threeNodePathOrientation oneOp u) = 0 := by
    rw [kirchhoffOp_one, comp_apply, neg_apply, map_neg, huI_div, neg_zero]
  have hΛ_ne : dtnMap threeNodePathOrientation oneOp threeNodeBoundary threeNodeInterior ≠ 0 := by
    intro h0; have hcur := isDtNMap_dtnMap threeNodePathOrientation hBI hpos u huI_K
    rw [h0, zero_apply] at hcur; have he := congr_fun (congrArg WithLp.ofLp hcur.symm) b0
    rw [boundaryCurrent_apply, WithLp.ofLp_zero, Pi.zero_apply, kirchhoffOp_one, comp_apply,
      neg_apply, WithLp.ofLp_neg, Pi.neg_apply, netDiv_apply, Finset.sum_filter,
      Finset.sum_filter, hsum_edge, hsum_edge] at he; simp [b0, hDu, Subtype.ext_iff] at he
  have hσ_ne : dirichletEffectiveOp threeNodePathOrientation hBI oneOp ≠ 0 := fun h0 ↦ hΛ_ne <| by
    rw [dtnMap_eq_liftOp_comp_dirichletEffectiveOp threeNodePathOrientation hBI hG hpos]; simp [h0]
  exact ⟨hG, hBI, ⟨b0, b2, by decide⟩,
    ⟨⟨⟨1, mem_vertexSet_threeNodePathGraph 1⟩, by rw [threeNodeInterior]; simp⟩⟩,
    ⟨0, uU, hDu_ne.symm⟩, ⟨0, vE, hDv_ne.symm⟩, hΛ_ne, hσ_ne⟩

end ThreeNodePathWitness

end Papers.arxiv_2210_05761
