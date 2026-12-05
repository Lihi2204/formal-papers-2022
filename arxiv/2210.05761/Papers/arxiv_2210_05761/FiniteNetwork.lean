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

public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Finite Electrical Networks, Discrete Gradient and Divergence, and Kirchhoff Operators

This module formalizes Section VI (function spaces and finite-dimensional Hilbert structure) and
Section VI.A (operator framework for electrical conductivity in finite networks) of Beard, Stefan,
Viator Jr., and Welters (2023), *"Effective operators and their variational principles for discrete
electrical network problems"* (`arXiv:2210.05761`), formalized under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` multigraph and Euclidean Hilbert carriers
(`Graph α β`, `Graph.Orientation`, `Graph.ConnectedComponent`, `Graph.Orientation.incidenceMatrix`,
and `EuclideanSpace 𝕜 T`).

## Main declarations

* `euclidConstOne`, `euclidDeltaVec`, `euclidMulDiag`, `euclid_inner_eq_sum_star_mul`:
  constant-one vector $1_{\mathcal{T}}$, Kronecker delta vectors $\delta_t$, diagonal
  multiplication operators, inner product formula, and standard orthonormal basis relations on
  $\mathcal{F}(\mathcal{T}, \mathbb{K}) = \mathrm{EuclideanSpace}\; \mathbb{K}\; \mathcal{T}$.
* `netGrad`, `netDiv`: discrete gradient
  $D : \mathcal{F}(P_G, \mathbb{K}) \to \mathcal{F}(E_G, \mathbb{K})$ and discrete divergence
  $D^\bullet : \mathcal{F}(E_G, \mathbb{K}) \to \mathcal{F}(P_G, \mathbb{K})$ without `DecidableEq`.
* `tail_ne_head`, `incidenceMatrix_apply_loopless`, `toMatrix_netGrad`, `toMatrix_netDiv`: loopless
  three-case incidence matrix formula and sharp matrix representations $[D] = -A_a^T$ and
  $[D^\bullet] = A_a$, plus disproofs of the sign-flipped equations on nonempty-edge loopless
  networks.
* `adjoint_netGrad`, `adjoint_netDiv`, `orthogonal_range_netGrad`, `orthogonal_range_netDiv`:
  Hilbert-space adjoint identities $D^* = -D^\bullet$ and $(D^\bullet)^* = -D$, and orthogonal
  Hodge complements.
* `compIndicator`, `normCompIndicator`, `kerNetGradBasis`, `kerNetGradOrthonormalBasis`,
  `finrank_ker_netGrad`, `connected_iff_ker_netGrad_eq_span_euclidConstOne`: component indicator
  vectors $\chi_{P_{G_i}}$, pairwise orthogonality and squared norm $|P_{G_i}|$, orthogonal basis
  and normalized $|P_{G_i}|^{-1/2}$ orthonormal basis of $\ker D$, dimension $\dim \ker D = k$, and
  connectedness criterion $\ker D = \mathrm{span}\{1_{P_G}\}$.
* `twoNodeGraph`, `twoNodeOrientation`, `not_orthonormal_compIndicator_of_nonempty_edgeSet`,
  `not_orthonormal_compIndicator_twoNodeGraph`: concrete two-node, one-edge connected loopless
  network and disproofs of unnormalized orthonormality and sign-flipped matrix formulas.
* `kirchhoffOp`, `kirchhoffOp_eq_adjoint_netGrad_comp`, `kirchhoffOp_nonneg`,
  `inner_kirchhoffOp_self`, `ker_kirchhoffOp_eq_ker_netGrad`, `toMatrix_kirchhoffOp`,
  `sub_mem_ker_netDiv_iff_kirchhoffOp_eq`, `exists_sourceCurrent_of_potential`: Kirchhoff operator
  $K_\sigma = -D^\bullet \sigma D = D^* \sigma D$, positivity, quadratic form, kernel identity,
  matrix congruence $[K_\sigma] = A_a [\sigma] A_a^T$, and node current-source characterization.

## Source correspondence

Source file: `aipsamp.tex` (`arXiv:2210.05761`, Section
`\label{sec:DiscreteNetworkExamples}` and Subsection `\label{SubSectOpView}`):

* `\label{DefGenFunSpace}`: `euclidConstOne`, `euclidConstOne_def`, `euclidConstOne_apply`,
  `ofLp_euclidConstOne`.
* `\label{PropHilbertSpace}`: `euclid_inner_eq_sum_star_mul`, `euclidDeltaVec`,
  `euclidDeltaVec_def`, `euclidDeltaVec_apply_self`, `euclidDeltaVec_apply_of_ne`,
  `euclidDeltaVec_apply`, `euclidBasisFun_eq_euclidDeltaVec`, `euclidBasisFun_apply_ite`,
  `orthonormal_euclidDeltaVec`.
* `\label{DefAnalGradDiv}`: `netGrad`, `netGrad_def`,
  `netGrad_apply`, `netDiv`, `netDiv_def`, `netDiv_apply`.
* `\label{Defnode-edgeincidencematrix}`, `\label{RefDBulMat}`: `tail_ne_head`,
  `incidenceMatrix_apply_loopless`, `toMatrix_netGrad`, `toMatrix_netDiv`,
  `toMatrix_netGrad_ne_transpose_incidenceMatrix`, `toMatrix_netDiv_ne_neg_incidenceMatrix`.
* `\label{LemAdjFin}`: `inner_netGrad_left`, `adjoint_netGrad`, `adjoint_netDiv`,
  `orthogonal_range_netGrad`, `orthogonal_range_netDiv`.
* `\label{LemConKer}`: `compIndicator`, `compIndicator_def`, `compIndicator_apply_of_mem`,
  `compIndicator_apply_of_notMem`, `pairwise_orthogonal_compIndicator`, `norm_sq_compIndicator`,
  `ker_netGrad_eq_span_compIndicator`, `linearIndependent_compIndicator`, `kerNetGradBasis`,
  `normCompIndicator`, `orthonormal_normCompIndicator`, `kerNetGradOrthonormalBasis`,
  `finrank_ker_netGrad`, `euclidConstOne_mem_ker_netGrad`,
  `connected_iff_ker_netGrad_eq_span_euclidConstOne`,
  `not_orthonormal_compIndicator_of_nonempty_edgeSet`,
  `not_orthonormal_compIndicator_twoNodeGraph`.
* `\label{DefCondElecNet}`:
  `kirchhoffOp`, `kirchhoffOp_def`, `kirchhoffOp_apply`, `kirchhoffOp_one`,
  `kirchhoffOp_eq_adjoint_netGrad_comp`, `kirchhoffOp_nonneg`, `isSelfAdjoint_kirchhoffOp`,
  `kirchhoffOp_euclidConstOne`, `inner_kirchhoffOp_self`,
  `kirchhoffOp_eq_zero_iff_apply_netGrad_eq_zero`, `ker_kirchhoffOp_eq_ker_netGrad`,
  `toMatrix_kirchhoffOp`, `euclidMulDiag`, `toMatrix_euclidMulDiag`, `euclidMulDiag_nonneg`,
  `sub_mem_ker_netDiv_iff_kirchhoffOp_eq`, `kirchhoffOp_mem_range_netDiv`,
  `exists_sourceCurrent_of_potential`.

## Formalization Notes

Two statement discrepancies in Section VI.A of `arXiv:2210.05761` are documented with
counterexamples and sharp repaired theorems below:

1. **`aipsamp.tex:1828`**: The source states that
   $\{\chi_{P_{G_1}}, \ldots, \chi_{P_{G_k}}\}$ is an *orthonormal* basis for $\ker D$. Since
   $\|\chi_{P_{G_i}}\|^2 = |P_{G_i}|$, every component with $|P_{G_i}| \ge 2$ (hence every loopless
   graph with at least one edge) has $\|\chi_{P_{G_i}}\| > 1$. We disprove `Orthonormal` on
   `twoNodeGraph` and on every loopless graph with `[Nonempty E(G)]`, prove $\{\chi_{P_{G_i}}\}$ is
   an orthogonal basis (`kerNetGradBasis`), and prove $\{|P_{G_i}|^{-1/2} \chi_{P_{G_i}}\}$ forms
   an `OrthonormalBasis` (`kerNetGradOrthonormalBasis`).
2. **`aipsamp.tex:1733, 1782`**: With
   $(Df)(e) = f(e_+) - f(e_-)$, $(D^\bullet f)(p) = \sum_{e_- = p} f(e) - \sum_{e_+ = p} f(e)$,
   and $a_{ij} = +1$ for $(e_j)_- = p_i$ and $-1$ for $(e_j)_+ = p_i$, evaluating on $\delta_{p_i}$
   and $\delta_{e_j}$ yields $[D]_{\alpha_{P_G}}^{\alpha_{E_G}} = -A_a^T$ and
   $[D^\bullet]_{\alpha_{E_G}}^{\alpha_{P_G}} = A_a$ rather than $+A_a^T$ and $-A_a$ (the two sign
   flips cancel in $D^* = -D^\bullet$ and $[K_\sigma] = A_a [\sigma] A_a^T$). We prove both sharp
   matrix identities and disprove the sign-flipped equations on every loopless network with
   `[Nonempty E(G)]` and on `twoNodeGraph`.
-/

public section

namespace Papers.arxiv_2210_05761

open Graph
open scoped InnerProductSpace Graph Matrix

universe u v

/-! ### Function Spaces and Finite-Dimensional Hilbert Structure -/

section ConstOne

/-- Constant-one vector $1_{\mathcal{T}}(t) = 1$ in $\mathrm{EuclideanSpace}\; \mathbb{K}\;
\mathcal{T}$. -/
def euclidConstOne (𝕜 T : Type*) [One 𝕜] : EuclideanSpace 𝕜 T :=
  WithLp.toLp 2 fun _ : T ↦ (1 : 𝕜)

/-- Definitional unfolding of `euclidConstOne`. -/
theorem euclidConstOne_def (𝕜 T : Type*) [One 𝕜] :
    euclidConstOne 𝕜 T = WithLp.toLp 2 fun _ : T ↦ (1 : 𝕜) := by rw [euclidConstOne]

@[simp, grind =]
theorem euclidConstOne_apply (𝕜 : Type*) {T : Type*} [One 𝕜] (t : T) :
    euclidConstOne 𝕜 T t = 1 := by
  rw [euclidConstOne_def]

@[simp]
theorem ofLp_euclidConstOne (𝕜 T : Type*) [One 𝕜] :
    WithLp.ofLp (euclidConstOne 𝕜 T) = fun _ : T ↦ (1 : 𝕜) := by rw [euclidConstOne_def]

end ConstOne

section DeltaVec

variable {𝕜 T : Type*} [RCLike 𝕜]

variable (𝕜 T) in
/-- On any nonempty index type $\mathcal{T}$, $1_{\mathcal{T}}$ is nonzero. -/
theorem euclidConstOne_ne_zero [Nonempty T] : euclidConstOne 𝕜 T ≠ 0 := by
  obtain ⟨t⟩ := ‹Nonempty T›
  intro h
  have ht : euclidConstOne 𝕜 T t = 0 := congr_fun (congrArg WithLp.ofLp h) t
  exact one_ne_zero (by rwa [euclidConstOne_apply] at ht)

variable (𝕜) in
/-- Kronecker delta vector $\delta_t \in \mathrm{EuclideanSpace}\; \mathbb{K}\; \mathcal{T}$ taking
value $1$ at $t$ and $0$ elsewhere, defined without a `DecidableEq` assumption. -/
noncomputable def euclidDeltaVec (t : T) : EuclideanSpace 𝕜 T := by
  classical exact EuclideanSpace.single t (1 : 𝕜)

variable (𝕜) in
/-- Unfolding characterization of `euclidDeltaVec`. -/
theorem euclidDeltaVec_def (t : T) :
    euclidDeltaVec 𝕜 t = @EuclideanSpace.single T 𝕜 _ (Classical.typeDecidableEq T) t 1 := by
  rw [euclidDeltaVec]; rfl

/-- Under `[DecidableEq T]`, `euclidDeltaVec 𝕜 t` equals `EuclideanSpace.single t 1`. -/
theorem euclidDeltaVec_eq_single [DecidableEq T] (t : T) :
    euclidDeltaVec 𝕜 t = EuclideanSpace.single t (1 : 𝕜) := by
  ext s; rw [euclidDeltaVec_def]; simp only [PiLp.single_apply]; congr 1

variable (𝕜) in
@[simp, grind =]
theorem euclidDeltaVec_apply_self (t : T) : euclidDeltaVec 𝕜 t t = 1 := by
  classical rw [euclidDeltaVec_eq_single, PiLp.single_eq_same]

variable (𝕜) in
@[simp, grind =]
theorem euclidDeltaVec_apply_of_ne {t s : T} (h : s ≠ t) : euclidDeltaVec 𝕜 t s = 0 := by
  classical rw [euclidDeltaVec_eq_single, PiLp.single_eq_of_ne 2 h]

/-- Kronecker delta evaluation $\delta_t(s) = 1$ if $t = s$ and $0$ otherwise. -/
theorem euclidDeltaVec_apply [DecidableEq T] (t s : T) :
    euclidDeltaVec 𝕜 t s = if t = s then 1 else 0 := by
  by_cases h : t = s
  · subst h; simp
  · simp [h, Ne.symm h]

end DeltaVec

section FiniteHilbert

variable {𝕜 T : Type*} [RCLike 𝕜] [Fintype T]

/-- Euclidean inner product formula $(f, g)_{\mathcal{T}} = \sum_{t \in \mathcal{T}}
\overline{f(t)}\, g(t)$ on $\mathrm{EuclideanSpace}\; \mathbb{K}\; \mathcal{T}$. -/
theorem euclid_inner_eq_sum_star_mul (f g : EuclideanSpace 𝕜 T) :
    ⟪f, g⟫_𝕜 = ∑ t : T, starRingEnd 𝕜 (f t) * g t := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [RCLike.inner_apply, mul_comm]

@[simp]
theorem inner_euclidConstOne_left (g : EuclideanSpace 𝕜 T) :
    ⟪euclidConstOne 𝕜 T, g⟫_𝕜 = ∑ t : T, g t := by
  simp [euclid_inner_eq_sum_star_mul]

@[simp]
theorem inner_euclidConstOne_right (f : EuclideanSpace 𝕜 T) :
    ⟪f, euclidConstOne 𝕜 T⟫_𝕜 = ∑ t : T, starRingEnd 𝕜 (f t) := by
  simp [euclid_inner_eq_sum_star_mul]

variable (𝕜 T) in
/-- The squared norm of $1_{\mathcal{T}}$ equals $|\mathcal{T}|$. -/
theorem norm_sq_euclidConstOne : ‖euclidConstOne 𝕜 T‖ ^ 2 = Fintype.card T := by
  simp [EuclideanSpace.norm_sq_eq]

/-- Each vector of `EuclideanSpace.basisFun T 𝕜` coincides with `euclidDeltaVec 𝕜 t`. -/
theorem euclidBasisFun_eq_euclidDeltaVec (t : T) :
    EuclideanSpace.basisFun T 𝕜 t = euclidDeltaVec 𝕜 t := by
  classical rw [EuclideanSpace.basisFun_apply, euclidDeltaVec_eq_single]

/-- Coordinatewise Kronecker delta formula $(\alpha_{\mathcal{T}})_i(j) = \delta_{ij}$ for
`EuclideanSpace.basisFun T 𝕜`. -/
theorem euclidBasisFun_apply_ite [DecidableEq T] (i j : T) :
    EuclideanSpace.basisFun T 𝕜 i j = if i = j then 1 else 0 := by
  rw [euclidBasisFun_eq_euclidDeltaVec, euclidDeltaVec_apply]

@[simp, grind =]
theorem inner_euclidDeltaVec_left (t : T) (f : EuclideanSpace 𝕜 T) :
    ⟪euclidDeltaVec 𝕜 t, f⟫_𝕜 = f t := by
  rw [← euclidBasisFun_eq_euclidDeltaVec, EuclideanSpace.basisFun_inner]

@[simp, grind =]
theorem inner_euclidDeltaVec_right (f : EuclideanSpace 𝕜 T) (t : T) :
    ⟪f, euclidDeltaVec 𝕜 t⟫_𝕜 = starRingEnd 𝕜 (f t) := by
  rw [← inner_conj_symm, inner_euclidDeltaVec_left]

@[simp]
theorem norm_euclidDeltaVec (t : T) : ‖euclidDeltaVec 𝕜 t‖ = 1 := by
  rw [← euclidBasisFun_eq_euclidDeltaVec, OrthonormalBasis.norm_eq_one]

/-- The Kronecker delta family `euclidDeltaVec 𝕜` is orthonormal on any finite `T`. -/
theorem orthonormal_euclidDeltaVec : Orthonormal 𝕜 (euclidDeltaVec 𝕜 (T := T)) := by
  have hfun : (euclidDeltaVec 𝕜 : T → EuclideanSpace 𝕜 T) = ⇑(EuclideanSpace.basisFun T 𝕜) :=
    funext fun t ↦ (euclidBasisFun_eq_euclidDeltaVec t).symm
  exact hfun ▸ (EuclideanSpace.basisFun T 𝕜).orthonormal

/-- Summing all Kronecker delta vectors over a finite index type `T` yields `euclidConstOne 𝕜 T`. -/
theorem sum_euclidDeltaVec : ∑ t : T, euclidDeltaVec 𝕜 t = euclidConstOne 𝕜 T := by
  classical ext s; simp [euclidDeltaVec_apply]

/-- Diagonal coordinatewise multiplication operator $(M_w f)(t) = w(t) f(t)$ on
$\mathrm{EuclideanSpace}\; \mathbb{K}\; \mathcal{T}$. -/
noncomputable def euclidMulDiag (w : T → 𝕜) : EuclideanSpace 𝕜 T →L[𝕜] EuclideanSpace 𝕜 T :=
  LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 fun t ↦ w t * f t
      map_add' f g := by ext t; simp [mul_add]
      map_smul' c f := by ext t; simp [mul_left_comm] }

/-- Definitional unfolding of `euclidMulDiag`. -/
theorem euclidMulDiag_def (w : T → 𝕜) :
    euclidMulDiag w =
      LinearMap.toContinuousLinearMap
        { toFun f := WithLp.toLp 2 fun t ↦ w t * f t
          map_add' f g := by ext t; simp [mul_add]
          map_smul' c f := by ext t; simp [mul_left_comm] } := by rw [euclidMulDiag]

@[simp, grind =]
theorem euclidMulDiag_apply (w : T → 𝕜) (f : EuclideanSpace 𝕜 T) (t : T) :
    euclidMulDiag w f t = w t * f t := by rw [euclidMulDiag_def]; rfl

/-- The matrix representation of `euclidMulDiag w` in `EuclideanSpace.basisFun T 𝕜` is
`Matrix.diagonal w`. -/
theorem toMatrix_euclidMulDiag [DecidableEq T] (w : T → 𝕜) :
    (euclidMulDiag w).toLinearMap.toMatrix (EuclideanSpace.basisFun T 𝕜).toBasis
        (EuclideanSpace.basisFun T 𝕜).toBasis =
      Matrix.diagonal w := by
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, euclidMulDiag_apply, euclidBasisFun_apply_ite,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- A diagonal multiplication operator with nonnegative real weights $w(t) \ge 0$ is positive
semi-definite. -/
theorem euclidMulDiag_nonneg {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) :
    0 ≤ euclidMulDiag (fun t ↦ (w t : 𝕜)) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun f ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, euclid_inner_eq_sum_star_mul, euclidMulDiag_apply,
      map_mul, RCLike.conj_ofReal]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, euclid_inner_eq_sum_star_mul, map_sum]
    refine Finset.sum_nonneg fun t _ ↦ ?_
    have hterm : starRingEnd 𝕜 (euclidMulDiag (fun s ↦ (w s : 𝕜)) f t) * f t =
        ((w t * ‖f t‖ ^ 2 : ℝ) : 𝕜) := by
      rw [euclidMulDiag_apply, map_mul, RCLike.conj_ofReal, mul_assoc, RCLike.conj_mul,
        RCLike.ofReal_mul, RCLike.ofReal_pow]
    rw [hterm, RCLike.ofReal_re]
    exact mul_nonneg (hw t) (sq_nonneg _)

end FiniteHilbert

/-! ### Discrete Gradient, Divergence, Incidence Matrices, and Adjoint Relations -/

/-- Scoped `Fintype` instance on connected components of a finite-vertex multigraph. -/
noncomputable scoped instance instFintypeConnectedComponent {α : Type u} {β : Type v}
    {G : Graph α β} [Fintype V(G)] : Fintype G.ConnectedComponent :=
  Fintype.ofFinite G.ConnectedComponent

section LooplessIncidence

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- On a loopless multigraph, the chosen tail and head of every edge are distinct. -/
@[scoped simp]
theorem tail_ne_head [G.Loopless] (o : G.Orientation) (e : E(G)) : o.tail e ≠ o.head e :=
  fun h ↦ G.not_isLoopAt e.1 (o.tail e).1 ((o.tail_eq_head_iff_isLoopAt e).mp h)

/-- On a loopless multigraph, the chosen head and tail of every edge are distinct. -/
@[scoped simp]
theorem head_ne_tail [G.Loopless] (o : G.Orientation) (e : E(G)) : o.head e ≠ o.tail e :=
  (tail_ne_head o e).symm

/-- Three-case node--edge incidence matrix formula on a loopless multigraph: entry $(p, e)$ of
`o.incidenceMatrix 𝕜` equals $1$ if $e_- = p$, $-1$ if $e_+ = p$, and $0$ otherwise. -/
theorem incidenceMatrix_apply_loopless (𝕜 : Type*) [Ring 𝕜] [G.Loopless] [DecidableEq V(G)]
    (o : G.Orientation) (p : V(G)) (e : E(G)) :
    o.incidenceMatrix 𝕜 p e =
      if o.tail e = p then 1 else if o.head e = p then -1 else 0 := by
  by_cases ht : o.tail e = p
  · subst ht; simp
  · by_cases hh : o.head e = p
    · subst hh; simp [ht]
    · simp [ht, hh, o.incidenceMatrix_apply_of_ne ht hh]

end LooplessIncidence

section GradDiv

variable {α : Type u} {β : Type v} {G : Graph α β} [Fintype V(G)] [Fintype E(G)]

/-- Discrete gradient operator $D : \mathcal{F}(P_G, \mathbb{K}) \to \mathcal{F}(E_G, \mathbb{K})$
given by $(Df)(e) = f(e_+) - f(e_-)$. -/
noncomputable def netGrad (o : G.Orientation) (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 V(G) →L[𝕜] EuclideanSpace 𝕜 E(G) :=
  LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 fun e ↦ f (o.head e) - f (o.tail e)
      map_add' f g := by ext e; simp [add_sub_add_comm]
      map_smul' c f := by ext e; simp [mul_sub] }

/-- Definitional unfolding of `netGrad`. -/
theorem netGrad_def (o : G.Orientation) (𝕜 : Type*) [RCLike 𝕜] :
    netGrad o 𝕜 =
      LinearMap.toContinuousLinearMap
        { toFun f := WithLp.toLp 2 fun e ↦ f (o.head e) - f (o.tail e)
          map_add' f g := by ext e; simp [add_sub_add_comm]
          map_smul' c f := by ext e; simp [mul_sub] } := by rw [netGrad]

/-- Discrete divergence operator $D^\bullet : \mathcal{F}(E_G, \mathbb{K}) \to
\mathcal{F}(P_G, \mathbb{K})$ given by $(D^\bullet f)(p) = \sum_{e_- = p} f(e) -
\sum_{e_+ = p} f(e)$ without leaking `DecidableEq`. -/
noncomputable def netDiv (o : G.Orientation) (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 V(G) := by
  classical
  exact LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 fun p ↦
        (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ o.tail e = p), f e) -
          ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ o.head e = p), f e
      map_add' f g := by ext p; simp [Finset.sum_add_distrib, add_sub_add_comm]
      map_smul' c f := by ext p; simp [Finset.mul_sum, mul_sub] }

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp, grind =]
theorem netGrad_apply (o : G.Orientation) (f : EuclideanSpace 𝕜 V(G)) (e : E(G)) :
    netGrad o 𝕜 f e = f (o.head e) - f (o.tail e) := by rw [netGrad_def]; rfl

@[simp, grind =]
theorem netGrad_euclidConstOne (o : G.Orientation) :
    netGrad o 𝕜 (euclidConstOne 𝕜 V(G)) = 0 := by ext e; simp

/-- Explicit `ContinuousLinearMap` characterization of `netDiv` under `[DecidableEq V(G)]`. -/
theorem netDiv_def [DecidableEq V(G)] (o : G.Orientation) :
    netDiv o 𝕜 =
      LinearMap.toContinuousLinearMap
        { toFun f := WithLp.toLp 2 fun p ↦
            (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ o.tail e = p), f e) -
              ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ o.head e = p), f e
          map_add' f g := by ext p; simp [Finset.sum_add_distrib, add_sub_add_comm]
          map_smul' c f := by ext p; simp [Finset.mul_sum, mul_sub] } := by
  ext f p
  rw [netDiv]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp]
  congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;> ext e <;> simp

@[simp, grind =]
theorem netDiv_apply [DecidableEq V(G)] (o : G.Orientation) (f : EuclideanSpace 𝕜 E(G))
    (p : V(G)) :
    netDiv o 𝕜 f p =
      (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ o.tail e = p), f e) -
        ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ o.head e = p), f e := by
  rw [netDiv_def o]; rfl

/-- Evaluation of `netDiv o 𝕜` via `o.incidenceMatrix 𝕜 *ᵥ f.ofLp`, without `DecidableEq`. -/
theorem netDiv_apply_eq_mulVec (o : G.Orientation) (f : EuclideanSpace 𝕜 E(G)) (p : V(G)) :
    netDiv o 𝕜 f p = (o.incidenceMatrix 𝕜 *ᵥ f.ofLp) p := by
  classical rw [netDiv_apply, o.incidenceMatrix_mulVec_apply]

/-- Sharp matrix representation of the discrete gradient $D$: with respect to $\alpha_{P_G}$ and
$\alpha_{E_G}$, $[D]_{\alpha_{P_G}}^{\alpha_{E_G}} = -A_a^T$. -/
theorem toMatrix_netGrad [DecidableEq V(G)] (o : G.Orientation) :
    (netGrad o 𝕜).toLinearMap.toMatrix (EuclideanSpace.basisFun V(G) 𝕜).toBasis
        (EuclideanSpace.basisFun E(G) 𝕜).toBasis =
      -(o.incidenceMatrix 𝕜).transpose := by
  classical
  ext e p
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, netGrad_apply, euclidBasisFun_apply_ite,
    Matrix.neg_apply, Matrix.transpose_apply, o.incidenceMatrix_apply, neg_sub]
  congr 1 <;> split_ifs with h1 h2 <;> simp_all

/-- Sharp matrix representation of the discrete divergence $D^\bullet$: with respect to
$\alpha_{E_G}$ and $\alpha_{P_G}$, $[D^\bullet]_{\alpha_{E_G}}^{\alpha_{P_G}} = A_a$. -/
theorem toMatrix_netDiv [DecidableEq E(G)] (o : G.Orientation) :
    (netDiv o 𝕜).toLinearMap.toMatrix (EuclideanSpace.basisFun E(G) 𝕜).toBasis
        (EuclideanSpace.basisFun V(G) 𝕜).toBasis =
      o.incidenceMatrix 𝕜 := by
  classical
  ext p e
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, netDiv_apply_eq_mulVec, Matrix.mulVec, dotProduct,
    euclidBasisFun_apply_ite, mul_ite, mul_one, mul_zero]
  simp

/-- Disproof of the sign-flipped gradient matrix equation $[D] = A_a^T$ on every loopless finite
network with at least one edge. -/
theorem toMatrix_netGrad_ne_transpose_incidenceMatrix [G.Loopless] [Nonempty E(G)]
    [DecidableEq V(G)] (o : G.Orientation) :
    (netGrad o 𝕜).toLinearMap.toMatrix (EuclideanSpace.basisFun V(G) 𝕜).toBasis
        (EuclideanSpace.basisFun E(G) 𝕜).toBasis ≠
      (o.incidenceMatrix 𝕜).transpose := by
  obtain ⟨e⟩ := ‹Nonempty E(G)›
  rw [toMatrix_netGrad o]
  intro h
  have hentry := congr_fun (congr_fun h e) (o.tail e)
  simp only [Matrix.neg_apply, Matrix.transpose_apply, o.incidenceMatrix_apply_tail] at hentry
  exact two_ne_zero (by linear_combination -hentry : (2 : 𝕜) = 0)

/-- Disproof of the sign-flipped divergence matrix equation $[D^\bullet] = -A_a$ on every loopless
finite network with at least one edge. -/
theorem toMatrix_netDiv_ne_neg_incidenceMatrix [G.Loopless] [Nonempty E(G)]
    [DecidableEq E(G)] (o : G.Orientation) :
    (netDiv o 𝕜).toLinearMap.toMatrix (EuclideanSpace.basisFun E(G) 𝕜).toBasis
        (EuclideanSpace.basisFun V(G) 𝕜).toBasis ≠
      -(o.incidenceMatrix 𝕜) := by
  obtain ⟨e⟩ := ‹Nonempty E(G)›
  rw [toMatrix_netDiv o]
  intro h
  have hentry := congr_fun (congr_fun h (o.tail e)) e
  simp only [Matrix.neg_apply, o.incidenceMatrix_apply_tail] at hentry
  exact two_ne_zero (by linear_combination hentry : (2 : 𝕜) = 0)

/-- Discrete integration-by-parts identity $\langle D u, g \rangle_{E_G} =
-\langle u, D^\bullet g \rangle_{P_G}$ on any finite oriented multigraph. -/
theorem inner_netGrad_left (o : G.Orientation) (u : EuclideanSpace 𝕜 V(G))
    (g : EuclideanSpace 𝕜 E(G)) :
    ⟪netGrad o 𝕜 u, g⟫_𝕜 = -⟪u, netDiv o 𝕜 g⟫_𝕜 := by
  classical
  simp only [euclid_inner_eq_sum_star_mul, netGrad_apply, netDiv_apply, map_sub, sub_mul,
    Finset.sum_sub_distrib, mul_sub]
  have hhead : ∑ e : E(G), starRingEnd 𝕜 (u (o.head e)) * g e =
      ∑ p : V(G), starRingEnd 𝕜 (u p) *
        ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ o.head e = p), g e := by
    rw [← Finset.sum_fiberwise Finset.univ o.head
      (fun e : E(G) ↦ starRingEnd 𝕜 (u (o.head e)) * g e)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  have htail : ∑ e : E(G), starRingEnd 𝕜 (u (o.tail e)) * g e =
      ∑ p : V(G), starRingEnd 𝕜 (u p) *
        ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ o.tail e = p), g e := by
    rw [← Finset.sum_fiberwise Finset.univ o.tail
      (fun e : E(G) ↦ starRingEnd 𝕜 (u (o.tail e)) * g e)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  rw [hhead, htail, neg_sub]

/-- Hilbert-space adjoint relation $D^* = -D^\bullet$ on a finite oriented multigraph. -/
@[simp]
theorem adjoint_netGrad (o : G.Orientation) : (netGrad o 𝕜).adjoint = -netDiv o 𝕜 := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left 𝕜 fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right, inner_netGrad_left o]

/-- Hilbert-space adjoint relation $(D^\bullet)^* = -D$ on a finite oriented multigraph. -/
@[simp]
theorem adjoint_netDiv (o : G.Orientation) : (netDiv o 𝕜).adjoint = -netGrad o 𝕜 := by
  have h := congrArg ContinuousLinearMap.adjoint (adjoint_netGrad (𝕜 := 𝕜) o)
  rw [ContinuousLinearMap.adjoint_adjoint, map_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- Kirchhoff Hodge orthogonality $(\mathrm{ran}\, D)^\perp = \ker D^\bullet$. -/
theorem orthogonal_range_netGrad (o : G.Orientation) :
    (LinearMap.range (netGrad o 𝕜).toLinearMap)ᗮ = LinearMap.ker (netDiv o 𝕜).toLinearMap := by
  ext g
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, ContinuousLinearMap.coe_coe, LinearMap.mem_ker]
  exact ⟨fun hg ↦ ext_inner_left 𝕜 fun u ↦ by
    rw [inner_zero_right, ← neg_eq_zero, ← inner_netGrad_left o, hg u],
    fun hg u ↦ by rw [inner_netGrad_left o, hg, inner_zero_right, neg_zero]⟩

/-- Dual Hodge orthogonality $(\mathrm{ran}\, D^\bullet)^\perp = \ker D$. -/
theorem orthogonal_range_netDiv (o : G.Orientation) :
    (LinearMap.range (netDiv o 𝕜).toLinearMap)ᗮ = LinearMap.ker (netGrad o 𝕜).toLinearMap := by
  ext u
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, ContinuousLinearMap.coe_coe, LinearMap.mem_ker]
  refine ⟨fun hu ↦ ext_inner_right 𝕜 fun g ↦ ?_, fun hu g ↦ ?_⟩
  · rw [inner_zero_left, inner_netGrad_left o, ← inner_conj_symm, hu g, map_zero, neg_zero]
  · have h0 : ⟪netGrad o 𝕜 u, g⟫_𝕜 = 0 := by rw [hu, inner_zero_left]
    have hadj := inner_netGrad_left o u g
    rw [h0] at hadj
    rw [← inner_conj_symm, neg_eq_zero.mp hadj.symm, map_zero]

end GradDiv

/-! ### Connected Components and the Kernel of the Discrete Gradient -/

section ConnectedComponentCard

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Every connected component of a finite-vertex multigraph has strictly positive vertex count. -/
theorem natCard_connectedComponent_pos [Finite V(G)] (C : G.ConnectedComponent) :
    0 < Nat.card V(C.1) := by
  let emb : V(C.1) → V(G) := fun x ↦ ⟨x.1, C.property.le.vertexSet_mono x.2⟩
  let _ : Finite V(C.1) := Finite.of_injective emb fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  obtain ⟨x, hx⟩ := C.property.nonempty
  have _ : Nonempty V(C.1) := ⟨⟨x, hx⟩⟩
  exact Nat.card_pos

end ConnectedComponentCard

section CompIndicator

variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}

variable (𝕜) in
/-- Characteristic indicator vector $\chi_{P_{G_i}} \in \mathcal{F}(P_G, \mathbb{K})$ of the vertex
set of a connected component $C$ of $G$. -/
noncomputable def compIndicator (C : G.ConnectedComponent) : EuclideanSpace 𝕜 V(G) :=
  WithLp.toLp 2 fun p : V(G) ↦ @ite 𝕜 ((p : α) ∈ V(C.1)) (Classical.propDecidable _) 1 0

variable (𝕜) in
/-- Definitional unfolding of `compIndicator`. -/
theorem compIndicator_def (C : G.ConnectedComponent) :
    compIndicator 𝕜 C =
      WithLp.toLp 2 fun p : V(G) ↦
        @ite 𝕜 ((p : α) ∈ V(C.1)) (Classical.propDecidable _) 1 0 := by rw [compIndicator]

@[simp, grind =]
theorem compIndicator_apply_of_mem {C : G.ConnectedComponent} {p : V(G)} (hp : (p : α) ∈ V(C.1)) :
    compIndicator 𝕜 C p = 1 := by simp [compIndicator_def, hp]

@[simp, grind =]
theorem compIndicator_apply_of_notMem {C : G.ConnectedComponent} {p : V(G)}
    (hp : (p : α) ∉ V(C.1)) : compIndicator 𝕜 C p = 0 := by simp [compIndicator_def, hp]

/-- Explicit `if`-`then`-`else` coordinate evaluation of `compIndicator`. -/
theorem compIndicator_apply (C : G.ConnectedComponent) [DecidablePred fun x : α ↦ x ∈ V(C.1)]
    (p : V(G)) : compIndicator 𝕜 C p = if (p : α) ∈ V(C.1) then 1 else 0 := by
  by_cases hp : (p : α) ∈ V(C.1) <;> simp [hp]

/-- Every connected-component indicator vector $\chi_{P_{G_i}}$ is nonzero. -/
theorem compIndicator_ne_zero (C : G.ConnectedComponent) : compIndicator 𝕜 C ≠ 0 := by
  obtain ⟨x, hx⟩ := C.property.nonempty
  let p : V(G) := ⟨x, C.property.le.vertexSet_mono hx⟩
  intro h
  have hp : compIndicator 𝕜 C p = 0 := congr_fun (congrArg WithLp.ofLp h) p
  exact one_ne_zero (by rwa [compIndicator_apply_of_mem hx] at hp)

/-- The connected-component indicator vectors $\{\chi_{P_{G_i}}\}$ are linearly independent. -/
theorem linearIndependent_compIndicator : LinearIndependent 𝕜 (compIndicator 𝕜 (G := G)) := by
  rw [linearIndependent_iff']
  intro s c hc C₀ hC₀
  obtain ⟨x, hx⟩ := C₀.property.nonempty
  let p : V(G) := ⟨x, C₀.property.le.vertexSet_mono hx⟩
  have hp := congr_fun (congrArg WithLp.ofLp hc) p
  simp only [WithLp.ofLp_sum, WithLp.ofLp_zero, Finset.sum_apply, Pi.zero_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hp
  rw [Finset.sum_eq_single C₀] at hp
  · have hp_one : compIndicator 𝕜 C₀ p = 1 := compIndicator_apply_of_mem hx
    rwa [hp_one, mul_one] at hp
  · intro C _ hCne
    have hnot : (p : α) ∉ V(C.1) := fun hpC ↦ hCne (ConnectedComponent.eq_of_mem_of_mem hpC hx)
    rw [compIndicator_apply_of_notMem hnot, mul_zero]
  · exact fun hnotMem ↦ (hnotMem hC₀).elim

variable (𝕜) in
/-- Normalized connected-component indicator vector $|P_{G_i}|^{-1/2} \chi_{P_{G_i}}$. -/
noncomputable def normCompIndicator (C : G.ConnectedComponent) : EuclideanSpace 𝕜 V(G) :=
  (((Nat.card V(C.1) : ℝ)⁻¹.sqrt : ℝ) : 𝕜) • compIndicator 𝕜 C

variable (𝕜) in
/-- Definitional unfolding of `normCompIndicator`. -/
theorem normCompIndicator_def (C : G.ConnectedComponent) :
    normCompIndicator 𝕜 C =
      (((Nat.card V(C.1) : ℝ)⁻¹.sqrt : ℝ) : 𝕜) • compIndicator 𝕜 C := by rw [normCompIndicator]

end CompIndicator

section FiniteCompIndicator

variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β} [Fintype V(G)]

/-- Distinct connected-component indicator vectors have zero inner product. -/
@[simp]
theorem inner_compIndicator_of_ne {C₁ C₂ : G.ConnectedComponent} (h : C₁ ≠ C₂) :
    ⟪compIndicator 𝕜 C₁, compIndicator 𝕜 C₂⟫_𝕜 = 0 := by
  rw [euclid_inner_eq_sum_star_mul]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp₁ : (p : α) ∈ V(C₁.1)
  · have hp₂ : (p : α) ∉ V(C₂.1) := fun hp₂ ↦ h (ConnectedComponent.eq_of_mem_of_mem hp₁ hp₂)
    simp [hp₁, hp₂]
  · simp [hp₁]

/-- The connected-component indicator vectors $\{\chi_{P_{G_i}}\}$ are pairwise orthogonal. -/
theorem pairwise_orthogonal_compIndicator :
    Pairwise fun C₁ C₂ : G.ConnectedComponent ↦ ⟪compIndicator 𝕜 C₁, compIndicator 𝕜 C₂⟫_𝕜 = 0 :=
  fun _ _ h ↦ inner_compIndicator_of_ne h

/-- The squared Euclidean norm of $\chi_{P_{G_i}}$ equals $|P_{G_i}|$. -/
theorem norm_sq_compIndicator (C : G.ConnectedComponent) :
    ‖compIndicator 𝕜 C‖ ^ 2 = (Nat.card V(C.1) : ℝ) := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : (∑ p : V(G), ‖compIndicator 𝕜 C p‖ ^ 2) =
      ∑ p : V(G), if (p : α) ∈ V(C.1) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun p _ ↦ by by_cases hp : (p : α) ∈ V(C.1) <;> simp [hp]
  rw [hsum, Finset.sum_boole]
  norm_cast
  let e : V(C.1) ≃ {p : V(G) // (p : α) ∈ V(C.1)} :=
    { toFun x := ⟨⟨x.1, C.property.le.vertexSet_mono x.2⟩, x.2⟩
      invFun y := ⟨y.1.1, y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr e).symm

/-- Summing all component indicator vectors yields `euclidConstOne 𝕜 V(G)`. -/
theorem sum_compIndicator :
    ∑ C : G.ConnectedComponent, compIndicator 𝕜 C = euclidConstOne 𝕜 V(G) := by
  ext p
  rw [WithLp.ofLp_sum, Finset.sum_apply, euclidConstOne_apply]
  let C₀ : G.ConnectedComponent := G.connectedComponentOf p.1 p.2
  rw [Finset.sum_eq_single C₀]
  · exact compIndicator_apply_of_mem (G.mem_vertexSet_connectedComponentOf_self p.2)
  · intro C _ hC
    exact compIndicator_apply_of_notMem fun hpC ↦
      hC (ConnectedComponent.eq_of_mem_of_mem hpC (G.mem_vertexSet_connectedComponentOf_self p.2))
  · exact fun hmem ↦ (hmem (Finset.mem_univ C₀)).elim

/-- The normalized component indicator vectors $\{|P_{G_i}|^{-1/2} \chi_{P_{G_i}}\}$ form an
orthonormal family in $\mathcal{F}(P_G, \mathbb{K})$. -/
theorem orthonormal_normCompIndicator : Orthonormal 𝕜 (normCompIndicator 𝕜 (G := G)) := by
  refine ⟨fun C ↦ ?_, fun {C₁ C₂} hne ↦ ?_⟩
  · have hpos : (0 : ℝ) < Nat.card V(C.1) := Nat.cast_pos.mpr (natCard_connectedComponent_pos C)
    have hnorm : ‖compIndicator 𝕜 C‖ = (Nat.card V(C.1) : ℝ).sqrt := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_compIndicator]
    rw [normCompIndicator_def, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.sqrt_nonneg _), hnorm, ← Real.sqrt_mul (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne', Real.sqrt_one]
  · change ⟪normCompIndicator 𝕜 C₁, normCompIndicator 𝕜 C₂⟫_𝕜 = 0
    rw [normCompIndicator_def, normCompIndicator_def, inner_smul_left, inner_smul_right,
      inner_compIndicator_of_ne hne, mul_zero, mul_zero]

end FiniteCompIndicator

section KerNetGrad

variable {α : Type u} {β : Type v} {G : Graph α β} [Fintype V(G)] [Fintype E(G)]

private lemma netGrad_eq_zero_apply_eq_of_reachable {𝕜 : Type*} [RCLike 𝕜] (o : G.Orientation)
    {f : EuclideanSpace 𝕜 V(G)} (hf : netGrad o 𝕜 f = 0) {x y : α}
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hr : G.Reachable x y) :
    f ⟨x, hx⟩ = f ⟨y, hy⟩ := by
  obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp hr
  induction w with
  | nil => rfl
  | @cons a b c e he w' ih =>
    have hb : b ∈ V(G) := he.right_mem
    have he_step : f ⟨a, hx⟩ = f ⟨b, hb⟩ := by
      let e' : E(G) := ⟨e, he.edge_mem⟩
      have hht : f (o.head e') = f (o.tail e') := sub_eq_zero.mp <| by
        simpa [netGrad_apply] using congr_fun (congrArg WithLp.ofLp hf) e'
      rcases he.eq_and_eq_or_eq_and_eq (o.isLink e') with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
      · rw [show (⟨a, hx⟩ : V(G)) = o.tail e' from Subtype.ext ha,
          show (⟨b, hb⟩ : V(G)) = o.head e' from Subtype.ext hb', hht]
      · rw [show (⟨a, hx⟩ : V(G)) = o.head e' from Subtype.ext ha,
          show (⟨b, hb⟩ : V(G)) = o.tail e' from Subtype.ext hb', hht]
    exact he_step.trans (ih hb hy (w'.reachable hb))

@[simp, grind =]
theorem netGrad_compIndicator {𝕜 : Type*} [RCLike 𝕜] (o : G.Orientation)
    (C : G.ConnectedComponent) :
    netGrad o 𝕜 (compIndicator 𝕜 C) = 0 := by
  ext e
  rw [netGrad_apply, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero]
  have hreach : G.Reachable (o.tail e).1 (o.head e).1 := (o.isLink e).reachable
  have hiff : (o.head e : α) ∈ V(C.1) ↔ (o.tail e : α) ∈ V(C.1) :=
    ⟨fun hh ↦ C.property.isClosedSubgraph.mem_vertexSet_of_reachable hh hreach.symm,
      fun ht ↦ C.property.isClosedSubgraph.mem_vertexSet_of_reachable ht hreach⟩
  by_cases ht : (o.tail e : α) ∈ V(C.1)
  · rw [compIndicator_apply_of_mem (hiff.mpr ht), compIndicator_apply_of_mem ht]
  · rw [compIndicator_apply_of_notMem (mt hiff.mp ht), compIndicator_apply_of_notMem ht]

/-- Every connected-component indicator vector belongs to $\ker D$. -/
theorem compIndicator_mem_ker_netGrad {𝕜 : Type*} [RCLike 𝕜] (o : G.Orientation)
    (C : G.ConnectedComponent) :
    compIndicator 𝕜 C ∈ LinearMap.ker (netGrad o 𝕜).toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, netGrad_compIndicator o]

/-- Every normalized connected-component indicator vector belongs to $\ker D$. -/
theorem normCompIndicator_mem_ker_netGrad {𝕜 : Type*} [RCLike 𝕜] (o : G.Orientation)
    (C : G.ConnectedComponent) :
    normCompIndicator 𝕜 C ∈ LinearMap.ker (netGrad o 𝕜).toLinearMap := by
  rw [normCompIndicator_def]
  exact Submodule.smul_mem _ _ (compIndicator_mem_ker_netGrad o C)

/-- The constant-one vector $1_{P_G}$ belongs to $\ker D$. -/
theorem euclidConstOne_mem_ker_netGrad {𝕜 : Type*} [RCLike 𝕜] (o : G.Orientation) :
    euclidConstOne 𝕜 V(G) ∈ LinearMap.ker (netGrad o 𝕜).toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, netGrad_euclidConstOne o]

/-- The kernel of $D$ equals the span of the connected-component indicator vectors. -/
theorem ker_netGrad_eq_span_compIndicator {𝕜 : Type*} [RCLike 𝕜] (o : G.Orientation) :
    LinearMap.ker (netGrad o 𝕜).toLinearMap =
      Submodule.span 𝕜 (Set.range (compIndicator 𝕜 (G := G))) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
    let rep : G.ConnectedComponent → V(G) := fun C ↦
      ⟨Classical.choose C.property.nonempty,
        C.property.le.vertexSet_mono (Classical.choose_spec C.property.nonempty)⟩
    have hf_eq : f = ∑ C : G.ConnectedComponent, f (rep C) • compIndicator 𝕜 C := by
      ext p
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      let C₀ : G.ConnectedComponent := G.connectedComponentOf p.1 p.2
      rw [Finset.sum_eq_single C₀]
      · have hpC₀ : (p : α) ∈ V(C₀.1) := G.mem_vertexSet_connectedComponentOf_self p.2
        have hrepC₀ : (rep C₀ : α) ∈ V(C₀.1) := Classical.choose_spec C₀.property.nonempty
        have hr : G.Reachable p.1 (rep C₀).1 :=
          (G.mem_vertexSet_connectedComponentOf_iff p.2).mp hrepC₀
        rw [WithLp.ofLp_smul, Pi.smul_apply, compIndicator_apply_of_mem hpC₀, smul_eq_mul, mul_one]
        exact netGrad_eq_zero_apply_eq_of_reachable o hf p.2 (rep C₀).2 hr
      · intro C _ hCne
        have hpnot : (p : α) ∉ V(C.1) := fun hpC ↦
          hCne (ConnectedComponent.eq_of_mem_of_mem hpC
            (G.mem_vertexSet_connectedComponentOf_self p.2))
        simp [compIndicator_apply_of_notMem hpnot]
      · exact fun hnotMem ↦ (hnotMem (Finset.mem_univ C₀)).elim
    rw [hf_eq]
    exact Submodule.sum_mem _ fun C _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  · rintro _ ⟨C, rfl⟩; exact compIndicator_mem_ker_netGrad o C

/-- Bundled $\mathbb{K}$-basis of $\ker D$ formed by the orthogonal component indicators
$\{\chi_{P_{G_i}}\}$. -/
noncomputable def kerNetGradBasis (o : G.Orientation) (𝕜 : Type*) [RCLike 𝕜] :
    Module.Basis G.ConnectedComponent 𝕜 ↥(LinearMap.ker (netGrad o 𝕜).toLinearMap) :=
  (Module.Basis.span (linearIndependent_compIndicator (𝕜 := 𝕜) (G := G))).map
    (LinearEquiv.ofEq _ _ (ker_netGrad_eq_span_compIndicator (𝕜 := 𝕜) o).symm)

/-- Definitional unfolding of `kerNetGradBasis`. -/
theorem kerNetGradBasis_def (o : G.Orientation) (𝕜 : Type*) [RCLike 𝕜] :
    kerNetGradBasis o 𝕜 =
      (Module.Basis.span (linearIndependent_compIndicator (𝕜 := 𝕜) (G := G))).map
        (LinearEquiv.ofEq _ _ (ker_netGrad_eq_span_compIndicator (𝕜 := 𝕜) o).symm) := by
  rw [kerNetGradBasis]

@[simp, grind =]
theorem coe_kerNetGradBasis_apply {𝕜 : Type*} [RCLike 𝕜] (o : G.Orientation)
    (C : G.ConnectedComponent) :
    ((kerNetGradBasis o 𝕜 C : ↥(LinearMap.ker (netGrad o 𝕜).toLinearMap)) :
      EuclideanSpace 𝕜 V(G)) = compIndicator 𝕜 C := by simp [kerNetGradBasis_def]

/-- Sharp repaired orthonormal basis of $\ker D$: normalizing each component indicator vector by
$|P_{G_i}|^{-1/2}$ produces an `OrthonormalBasis` of $\ker D$. -/
noncomputable def kerNetGradOrthonormalBasis (o : G.Orientation) (𝕜 : Type*) [RCLike 𝕜] :
    OrthonormalBasis G.ConnectedComponent 𝕜 ↥(LinearMap.ker (netGrad o 𝕜).toLinearMap) := by
  let v : G.ConnectedComponent → ↥(LinearMap.ker (netGrad o 𝕜).toLinearMap) :=
    fun C ↦ ⟨normCompIndicator 𝕜 C, normCompIndicator_mem_ker_netGrad o C⟩
  have hon := orthonormal_normCompIndicator (𝕜 := 𝕜) (G := G)
  have hv_orth : Orthonormal 𝕜 v := ⟨fun C ↦ hon.1 C, fun {C₁ C₂} hne ↦ hon.2 hne⟩
  have hv_span : ⊤ ≤ Submodule.span 𝕜 (Set.range v) := by
    rintro ⟨f, hf⟩ -
    let b := kerNetGradBasis o 𝕜
    rw [← b.sum_repr ⟨f, hf⟩]
    refine Submodule.sum_mem _ fun C _ ↦ Submodule.smul_mem _ _ ?_
    have hpos : (0 : ℝ) < Nat.card V(C.1) :=
      Nat.cast_pos.mpr (natCard_connectedComponent_pos C)
    have hsqrt_ne : (((Nat.card V(C.1) : ℝ)⁻¹.sqrt : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (inv_pos.mpr hpos)).ne'
    have hbC : b C = (((Nat.card V(C.1) : ℝ)⁻¹.sqrt : ℝ) : 𝕜)⁻¹ • v C := Subtype.ext <| by
      rw [coe_kerNetGradBasis_apply]
      change compIndicator 𝕜 C =
        (((Nat.card V(C.1) : ℝ)⁻¹.sqrt : ℝ) : 𝕜)⁻¹ • normCompIndicator 𝕜 C
      rw [normCompIndicator_def, inv_smul_smul₀ hsqrt_ne]
    rw [hbC]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  exact OrthonormalBasis.mk hv_orth hv_span

@[simp, grind =]
theorem coe_kerNetGradOrthonormalBasis_apply {𝕜 : Type*} [RCLike 𝕜] (o : G.Orientation)
    (C : G.ConnectedComponent) :
    ((kerNetGradOrthonormalBasis o 𝕜 C : ↥(LinearMap.ker (netGrad o 𝕜).toLinearMap)) :
      EuclideanSpace 𝕜 V(G)) =
      (((Nat.card V(C.1) : ℝ)⁻¹.sqrt : ℝ) : 𝕜) • compIndicator 𝕜 C := by
  simp only [kerNetGradOrthonormalBasis, OrthonormalBasis.coe_mk, normCompIndicator_def]

/-- The dimension of $\ker D$ equals `G.componentCount`. -/
theorem finrank_ker_netGrad {𝕜 : Type*} [RCLike 𝕜] (o : G.Orientation) :
    Module.finrank 𝕜 ↥(LinearMap.ker (netGrad o 𝕜).toLinearMap) = G.componentCount := by
  rw [Module.finrank_eq_nat_card_basis (kerNetGradBasis o 𝕜), G.componentCount_def]

/-- On a finite nonempty multigraph, $G$ is connected if and only if $\ker D$ is spanned by
$1_{P_G}$. -/
theorem connected_iff_ker_netGrad_eq_span_euclidConstOne {𝕜 : Type*} [RCLike 𝕜] [Nonempty V(G)]
    (o : G.Orientation) :
    G.Connected ↔
      LinearMap.ker (netGrad o 𝕜).toLinearMap = 𝕜 ∙ euclidConstOne 𝕜 V(G) := by
  constructor
  · intro hG
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (euclidConstOne_mem_ker_netGrad o)))
    intro f hf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
    obtain ⟨p₀⟩ := ‹Nonempty V(G)›
    rw [Submodule.mem_span_singleton]
    refine ⟨f p₀, ?_⟩
    ext p
    rw [WithLp.ofLp_smul, Pi.smul_apply, euclidConstOne_apply, smul_eq_mul, mul_one]
    exact netGrad_eq_zero_apply_eq_of_reachable o hf p₀.2 p.2 (hG.reachable p₀.2 p.2)
  · intro hker
    rw [← G.componentCount_eq_one_iff, ← finrank_ker_netGrad (𝕜 := 𝕜) o, hker]
    exact finrank_span_singleton (euclidConstOne_ne_zero 𝕜 V(G))

end KerNetGrad

/-! ### Statement Discrepancy Disproofs and Concrete Two-Node Connected Loopless Network -/

section ErrataCounterexample

/-- On every loopless finite multigraph with at least one edge, the unnormalized component
indicator family `compIndicator 𝕜` fails to be orthonormal. -/
theorem not_orthonormal_compIndicator_of_nonempty_edgeSet {α : Type u} {β : Type v}
    (𝕜 : Type*) [RCLike 𝕜] {G : Graph α β} [Fintype V(G)] [G.Loopless] [Nonempty E(G)] :
    ¬ Orthonormal 𝕜 (compIndicator 𝕜 (G := G)) := by
  rintro ⟨hnorm, -⟩
  obtain ⟨e⟩ := ‹Nonempty E(G)›
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
  let C : G.ConnectedComponent := G.connectedComponentOf x hxy.left_mem
  have hxC : x ∈ V(C.1) := G.mem_vertexSet_connectedComponentOf_self hxy.left_mem
  have hyC : y ∈ V(C.1) :=
    (G.mem_vertexSet_connectedComponentOf_iff hxy.left_mem).mpr hxy.reachable
  let emb : V(C.1) → V(G) := fun z ↦ ⟨z.1, C.property.le.vertexSet_mono z.2⟩
  let _ : Finite V(C.1) := Finite.of_injective emb fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  let _ : Fintype V(C.1) := Fintype.ofFinite V(C.1)
  have _ : Nontrivial V(C.1) := ⟨⟨x, hxC⟩, ⟨y, hyC⟩, fun h ↦ hxy.ne (congrArg Subtype.val h)⟩
  have hgt : 1 < Nat.card V(C.1) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hsq := norm_sq_compIndicator (𝕜 := 𝕜) C
  rw [hnorm C, one_pow] at hsq
  have hlt : (1 : ℝ) < (Nat.card V(C.1) : ℝ) := by exact_mod_cast hgt
  linarith

/-- Concrete two-vertex, one-edge connected loopless finite graph on `Bool` and `Unit`. -/
def twoNodeGraph : Graph Bool Unit := Graph.banana false true Set.univ

/-- Definitional unfolding of `twoNodeGraph`. -/
theorem twoNodeGraph_def : twoNodeGraph = Graph.banana false true Set.univ := by
  rw [twoNodeGraph]

noncomputable instance instFintypeVertexTwoNodeGraph : Fintype V(twoNodeGraph) :=
  Fintype.ofFinite V(twoNodeGraph)

noncomputable instance instFintypeEdgeTwoNodeGraph : Fintype E(twoNodeGraph) :=
  Fintype.ofFinite E(twoNodeGraph)

/-- The `false` vertex of `twoNodeGraph`. -/
def twoNodeFalse : V(twoNodeGraph) := ⟨false, by simp [twoNodeGraph_def]⟩

@[simp]
theorem coe_twoNodeFalse : (twoNodeFalse : Bool) = false := by rw [twoNodeFalse]

/-- The `true` vertex of `twoNodeGraph`. -/
def twoNodeTrue : V(twoNodeGraph) := ⟨true, by simp [twoNodeGraph_def]⟩

@[simp]
theorem coe_twoNodeTrue : (twoNodeTrue : Bool) = true := by rw [twoNodeTrue]

instance instNonemptyVertexTwoNodeGraph : Nonempty V(twoNodeGraph) := ⟨twoNodeFalse⟩

instance instNonemptyEdgeTwoNodeGraph : Nonempty E(twoNodeGraph) :=
  ⟨⟨(), by simp [twoNodeGraph_def]⟩⟩

instance instLooplessTwoNodeGraph : twoNodeGraph.Loopless where
  not_isLoopAt e x := by simp [twoNodeGraph_def]

/-- `twoNodeGraph` is connected. -/
theorem connected_twoNodeGraph : twoNodeGraph.Connected := by
  rw [twoNodeGraph_def]
  exact componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)

/-- Canonical orientation of `twoNodeGraph` from `twoNodeFalse` (`tail`) to `twoNodeTrue`
(`head`). -/
noncomputable def twoNodeOrientation : twoNodeGraph.Orientation :=
  Orientation.ofHead (fun _ ↦ twoNodeTrue) fun e ↦ by cases e; simp [twoNodeGraph_def, twoNodeTrue]

/-- Definitional unfolding of `twoNodeOrientation`. -/
theorem twoNodeOrientation_def :
    twoNodeOrientation = Orientation.ofHead (fun _ ↦ twoNodeTrue) fun e ↦ by
      cases e; simp [twoNodeGraph_def, twoNodeTrue] := by rw [twoNodeOrientation]

@[simp]
theorem twoNodeOrientation_head (e : E(twoNodeGraph)) :
    twoNodeOrientation.head e = twoNodeTrue := by
  rw [twoNodeOrientation_def, Orientation.ofHead_head]

@[simp]
theorem twoNodeOrientation_tail (e : E(twoNodeGraph)) :
    twoNodeOrientation.tail e = twoNodeFalse := by
  have hlink := twoNodeOrientation.isLink e
  rw [twoNodeOrientation_head] at hlink
  simp only [twoNodeGraph_def, twoNodeTrue, banana_isLink, Set.mem_univ, true_and] at hlink
  rcases hlink with ⟨h, -⟩ | ⟨-, h⟩
  · exact Subtype.ext h
  · cases h

/-- Concrete disproof of unnormalized `Orthonormal` on `twoNodeGraph`. -/
theorem not_orthonormal_compIndicator_twoNodeGraph (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Orthonormal 𝕜 (compIndicator 𝕜 (G := twoNodeGraph)) :=
  not_orthonormal_compIndicator_of_nonempty_edgeSet 𝕜

/-- Concrete disproof of the sign-flipped gradient matrix equation on `twoNodeOrientation`. -/
theorem toMatrix_netGrad_twoNodeOrientation_ne (𝕜 : Type*) [RCLike 𝕜] :
    (netGrad twoNodeOrientation 𝕜).toLinearMap.toMatrix
        (EuclideanSpace.basisFun V(twoNodeGraph) 𝕜).toBasis
        (EuclideanSpace.basisFun E(twoNodeGraph) 𝕜).toBasis ≠
      (twoNodeOrientation.incidenceMatrix 𝕜).transpose :=
  toMatrix_netGrad_ne_transpose_incidenceMatrix twoNodeOrientation

/-- Concrete disproof of the sign-flipped divergence matrix equation on `twoNodeOrientation`. -/
theorem toMatrix_netDiv_twoNodeOrientation_ne (𝕜 : Type*) [RCLike 𝕜] :
    (netDiv twoNodeOrientation 𝕜).toLinearMap.toMatrix
        (EuclideanSpace.basisFun E(twoNodeGraph) 𝕜).toBasis
        (EuclideanSpace.basisFun V(twoNodeGraph) 𝕜).toBasis ≠
      -(twoNodeOrientation.incidenceMatrix 𝕜) :=
  toMatrix_netDiv_ne_neg_incidenceMatrix twoNodeOrientation

end ErrataCounterexample

/-! ### Electrical Network Conductivity and the Kirchhoff Operator -/

section KirchhoffOp

variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}
  [Fintype V(G)] [Fintype E(G)]

/-- Kirchhoff operator $K_\sigma = -D^\bullet \sigma D \in
\mathcal{L}(\mathcal{F}(P_G, \mathbb{K}))$ associated with an edge conductivity operator
$\sigma$. -/
noncomputable def kirchhoffOp (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) :
    EuclideanSpace 𝕜 V(G) →L[𝕜] EuclideanSpace 𝕜 V(G) :=
  (-netDiv o 𝕜) ∘L σ ∘L netGrad o 𝕜

/-- Definitional unfolding of `kirchhoffOp`. -/
theorem kirchhoffOp_def (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) :
    kirchhoffOp o σ = (-netDiv o 𝕜) ∘L σ ∘L netGrad o 𝕜 := by rw [kirchhoffOp]

@[simp, grind =]
theorem kirchhoffOp_apply (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (u : EuclideanSpace 𝕜 V(G)) :
    kirchhoffOp o σ u = -(netDiv o 𝕜 (σ (netGrad o 𝕜 u))) := by rw [kirchhoffOp_def]; rfl

/-- Normalized Kirchhoff operator $K_I = -D^\bullet D$ for unit edge conductivity $\sigma = 1$. -/
theorem kirchhoffOp_one (o : G.Orientation) :
    kirchhoffOp o (1 : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) =
      (-netDiv o 𝕜) ∘L netGrad o 𝕜 := by ext u p; simp

@[simp]
theorem kirchhoffOp_zero (o : G.Orientation) :
    kirchhoffOp o (0 : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) = 0 := by ext u p; simp

/-- Adjoint factorization $K_\sigma = D^* \sigma D$ of the Kirchhoff operator. -/
theorem kirchhoffOp_eq_adjoint_netGrad_comp (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) :
    kirchhoffOp o σ = (netGrad o 𝕜).adjoint ∘L σ ∘L netGrad o 𝕜 := by
  rw [kirchhoffOp_def, adjoint_netGrad o]

/-- Bilinear Dirichlet energy identity $\langle u, K_\sigma v \rangle_{P_G} =
\langle D u, \sigma (D v) \rangle_{E_G}$. -/
theorem inner_kirchhoffOp_right (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (u v : EuclideanSpace 𝕜 V(G)) :
    ⟪u, kirchhoffOp o σ v⟫_𝕜 = ⟪netGrad o 𝕜 u, σ (netGrad o 𝕜 v)⟫_𝕜 := by
  rw [kirchhoffOp_eq_adjoint_netGrad_comp o, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic form identity $\langle u, K_\sigma u \rangle_{P_G} =
\langle D u, \sigma (D u) \rangle_{E_G}$. -/
theorem inner_kirchhoffOp_self (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (u : EuclideanSpace 𝕜 V(G)) :
    ⟪u, kirchhoffOp o σ u⟫_𝕜 = ⟪netGrad o 𝕜 u, σ (netGrad o 𝕜 u)⟫_𝕜 :=
  inner_kirchhoffOp_right o σ u u

/-- When $0 \le \sigma$, the Kirchhoff operator satisfies $0 \le K_\sigma$. -/
theorem kirchhoffOp_nonneg (o : G.Orientation)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    0 ≤ kirchhoffOp o σ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hσ ⊢
  rw [kirchhoffOp_eq_adjoint_netGrad_comp o]
  exact hσ.adjoint_conj (netGrad o 𝕜)

/-- When $0 \le \sigma$, the Kirchhoff operator $K_\sigma$ is self-adjoint. -/
theorem isSelfAdjoint_kirchhoffOp (o : G.Orientation)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ) :
    IsSelfAdjoint (kirchhoffOp o σ) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (kirchhoffOp_nonneg o hσ)).isSelfAdjoint

@[grind =]
theorem kirchhoffOp_euclidConstOne (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) :
    kirchhoffOp o σ (euclidConstOne 𝕜 V(G)) = 0 := by simp

@[grind =]
theorem kirchhoffOp_compIndicator (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (C : G.ConnectedComponent) :
    kirchhoffOp o σ (compIndicator 𝕜 C) = 0 := by simp

private lemma apply_eq_zero_of_inner_eq_zero_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {T : E →L[𝕜] E} (hT : 0 ≤ T) {v : E}
    (hv : ⟪v, T v⟫_𝕜 = 0) : T v = 0 := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_eq_sum_rankOne] at hT
  obtain ⟨m, w, rfl⟩ := hT
  have hre : ∑ i : Fin m, ‖⟪w i, v⟫_𝕜‖ ^ 2 = 0 := by
    have hsum : ⟪v, (∑ i : Fin m, InnerProductSpace.rankOne 𝕜 (w i) (w i)) v⟫_𝕜 =
        ∑ i : Fin m, ((‖⟪w i, v⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply, inner_sum,
        inner_smul_right]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← inner_conj_symm v (w i), mul_comm, RCLike.conj_mul, RCLike.ofReal_pow]
    rw [hsum] at hv
    simpa using congrArg RCLike.re hv
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin m)), ‖⟪w i, v⟫_𝕜‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre
  simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 : ⟪w i, v⟫_𝕜 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i hi))
  simp [hi0]

/-- For $0 \le \sigma$, $K_\sigma u = 0$ if and only if $\sigma (D u) = 0$. -/
theorem kirchhoffOp_eq_zero_iff_apply_netGrad_eq_zero (o : G.Orientation)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ)
    (u : EuclideanSpace 𝕜 V(G)) :
    kirchhoffOp o σ u = 0 ↔ σ (netGrad o 𝕜 u) = 0 := by
  refine ⟨fun hu ↦ apply_eq_zero_of_inner_eq_zero_of_nonneg hσ ?_, fun hgrad ↦ by simp [hgrad]⟩
  rw [← inner_kirchhoffOp_self o, hu, inner_zero_right]

/-- If $\sigma$ is invertible (`IsUnit σ`) and $0 \le \sigma$, then $\ker K_\sigma = \ker D$. -/
theorem ker_kirchhoffOp_eq_ker_netGrad (o : G.Orientation)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hunit : IsUnit σ) (hσ : 0 ≤ σ) :
    LinearMap.ker (kirchhoffOp o σ).toLinearMap = LinearMap.ker (netGrad o 𝕜).toLinearMap := by
  have hinj : Function.Injective σ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    kirchhoffOp_eq_zero_iff_apply_netGrad_eq_zero o hσ]
  exact ⟨fun h ↦ hinj (by simpa using h), fun h ↦ by simp [h]⟩

/-- Matrix congruence identity $[K_\sigma]_{\alpha_{P_G}}^{\alpha_{P_G}} =
A_a\, [\sigma]_{\alpha_{E_G}}^{\alpha_{E_G}}\, A_a^T$ in the standard orthonormal bases. -/
theorem toMatrix_kirchhoffOp [DecidableEq V(G)] [DecidableEq E(G)] (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) :
    (kirchhoffOp o σ).toLinearMap.toMatrix (EuclideanSpace.basisFun V(G) 𝕜).toBasis
        (EuclideanSpace.basisFun V(G) 𝕜).toBasis =
      o.incidenceMatrix 𝕜 *
        σ.toLinearMap.toMatrix (EuclideanSpace.basisFun E(G) 𝕜).toBasis
          (EuclideanSpace.basisFun E(G) 𝕜).toBasis *
        (o.incidenceMatrix 𝕜).transpose := by
  rw [kirchhoffOp_def, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_neg,
    LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun E(G) 𝕜).toBasis,
    LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun E(G) 𝕜).toBasis, map_neg, toMatrix_netDiv o,
    toMatrix_netGrad o, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- Kirchhoff current and voltage law balance equivalence: for potential $u$ and edge source
current $I_g$, $\sigma(Du) - I_g \in \ker D^\bullet$ if and only if
$K_\sigma u = -D^\bullet I_g$. -/
theorem sub_mem_ker_netDiv_iff_kirchhoffOp_eq (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (u : EuclideanSpace 𝕜 V(G)) (Ig : EuclideanSpace 𝕜 E(G)) :
    σ (netGrad o 𝕜 u) - Ig ∈ LinearMap.ker (netDiv o 𝕜).toLinearMap ↔
      kirchhoffOp o σ u = -(netDiv o 𝕜 Ig) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero, kirchhoffOp_apply,
    neg_inj]

/-- Every output $K_\sigma u$ of the Kirchhoff operator lies in $\mathrm{ran}\, D^\bullet$. -/
theorem kirchhoffOp_mem_range_netDiv (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (u : EuclideanSpace 𝕜 V(G)) :
    kirchhoffOp o σ u ∈ LinearMap.range (netDiv o 𝕜).toLinearMap :=
  ⟨-(σ (netGrad o 𝕜 u)), by simp⟩

/-- Converse source-current realization: for every potential $u \in \mathcal{F}(P_G, \mathbb{K})$,
there exists an edge current source $I_g$ with $K_\sigma u = -D^\bullet I_g$ and
$\sigma(Du) - I_g \in \ker D^\bullet$. -/
theorem exists_sourceCurrent_of_potential (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (u : EuclideanSpace 𝕜 V(G)) :
    ∃ Ig : EuclideanSpace 𝕜 E(G),
      kirchhoffOp o σ u = -(netDiv o 𝕜 Ig) ∧
        σ (netGrad o 𝕜 u) - Ig ∈ LinearMap.ker (netDiv o 𝕜).toLinearMap :=
  ⟨σ (netGrad o 𝕜 u), rfl, by simp⟩

end KirchhoffOp

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on `twoNodeGraph` (`twoNodeOrientation`) with unit
conductivity $\sigma = 1$: the graph is finite, nonempty, loopless, and connected, $\sigma$ is
invertible and positive, $K_1 \ne 0$, and $\ker K_1 = \mathrm{span}\{1_{P_G}\}$. -/
theorem twoNodeOrientation_kirchhoffOp_one_nonvacuous (𝕜 : Type*) [RCLike 𝕜] :
    twoNodeGraph.Connected ∧
      IsUnit (1 : EuclideanSpace 𝕜 E(twoNodeGraph) →L[𝕜] EuclideanSpace 𝕜 E(twoNodeGraph)) ∧
      (0 : EuclideanSpace 𝕜 E(twoNodeGraph) →L[𝕜] EuclideanSpace 𝕜 E(twoNodeGraph)) ≤ 1 ∧
      kirchhoffOp twoNodeOrientation
          (1 : EuclideanSpace 𝕜 E(twoNodeGraph) →L[𝕜] EuclideanSpace 𝕜 E(twoNodeGraph)) ≠ 0 ∧
      LinearMap.ker
          (kirchhoffOp twoNodeOrientation
            (1 : EuclideanSpace 𝕜 E(twoNodeGraph) →L[𝕜]
              EuclideanSpace 𝕜 E(twoNodeGraph))).toLinearMap =
        𝕜 ∙ euclidConstOne 𝕜 V(twoNodeGraph) := by
  let oneOp : EuclideanSpace 𝕜 E(twoNodeGraph) →L[𝕜] EuclideanSpace 𝕜 E(twoNodeGraph) := 1
  have hconn : twoNodeGraph.Connected := connected_twoNodeGraph
  have hunit : IsUnit oneOp := isUnit_one
  have hpos : 0 ≤ oneOp :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hker : LinearMap.ker (kirchhoffOp twoNodeOrientation oneOp).toLinearMap =
      𝕜 ∙ euclidConstOne 𝕜 V(twoNodeGraph) := by
    rw [ker_kirchhoffOp_eq_ker_netGrad twoNodeOrientation hunit hpos]
    exact (connected_iff_ker_netGrad_eq_span_euclidConstOne twoNodeOrientation).mp hconn
  refine ⟨hconn, hunit, hpos, ?_, hker⟩
  intro hzero
  let e₀ : E(twoNodeGraph) := ⟨(), by simp [twoNodeGraph_def]⟩
  have hmem : euclidDeltaVec 𝕜 twoNodeTrue ∈
      LinearMap.ker (kirchhoffOp twoNodeOrientation oneOp).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact DFunLike.congr_fun hzero _
  rw [ker_kirchhoffOp_eq_ker_netGrad twoNodeOrientation hunit hpos, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hmem
  have heval := congr_fun (congrArg WithLp.ofLp hmem) e₀
  have hne : twoNodeFalse ≠ twoNodeTrue := fun h ↦ Bool.false_ne_true (congrArg Subtype.val h)
  rw [netGrad_apply, twoNodeOrientation_head, twoNodeOrientation_tail,
    euclidDeltaVec_apply_self, euclidDeltaVec_apply_of_ne 𝕜 hne, sub_zero,
    WithLp.ofLp_zero, Pi.zero_apply] at heval
  exact one_ne_zero heval

end NonVacuityWitness

end Papers.arxiv_2210_05761
