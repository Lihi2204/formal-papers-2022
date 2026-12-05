module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Cantarella, Tetsuo Deguchi, Clayton
   Shonkwiler, Erica Uehara, "Random graph embeddings with general edge potentials",
   arXiv:2205.09049 (v1), https://arxiv.org/abs/2205.09049. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Papers.arxiv_2205_09049.LinearAlgebra

/-!
# Chain Spaces, Boundary and Coboundary Maps, Loop Space, and Graph Laplacians

Formalizes the chain, position, displacement, loop-space, and Laplacian definitions and structural
theorems of Cantarella, Deguchi, Shonkwiler, and Uehara, *Random graph embeddings with general
edge potentials* (`arXiv:2205.09049v1`), on finite directed multigraphs `DirectedMultigraph V E`
under standard Lean axioms:

- Scalar vertex and edge chain spaces `VC V` and `EC E`, all-ones vector `onesVec V`, and all-ones
  matrix `onesMatrix V W`.
- Directed boundary operator `bdy G : EC E →ₗ[ℝ] VC V` (`bdyMatrix G`), loop space
  `loopSpace G = ker (bdy G)`, signed walk chains `walkChain G p`, spanning of `loopSpace G` by
  closed loop chains `IsClosedLoopChain G`, and dimension formula
  `finrank (loopSpace G) = G.toGraph.cyclomaticNumber = |E| + 1 - |V|` on connected multigraphs.
- Vertex-position and edge-displacement spaces `VP V d` and `ED E d` with canonical `Hom`
  identifications `vpEquivHom` and `edEquivHom`, displacement map `disp G d`, induced coboundary
  map `bdyStar G d`, equality `disp G d = bdyStar G d = (1 ⊗ₖ (bdyMatrix G)ᵀ).toEuclideanLin`,
  telescoping net displacement along path chains, and characterizations/dimensions of
  `ker (bdyStar G d)` and `range (bdyStar G d)`.
- Graph Laplacian `laplacian G = bdy G ∘ₗ (bdy G).adjoint` (`laplacianMatrix G`), explicit
  degree/multiplicity matrix entries (accounting for self-loops), symmetry, positive
  semidefiniteness, and kernel/image characterizations.
- Augmented graph Laplacian `augLaplacian G = laplacian G + (1 / |V|) • onesMatrix V V`,
  positive definiteness, invertibility, and invariance of `range (onesMatrix V V)` and
  `range (bdy G)`.

## Source correspondence

- `\label{def:chainspaces}`: `VC`, `EC`, `onesVec`, `onesMatrix`.
- `\label{def:boundary}`: `bdyMatrix`, `bdy`, `bdy_single`, `bdy_apply`, `bdy_adjoint_apply`.
- `\label{def:loop space}`, `\label{prop:loop space}`: `loopSpace`, `stepChain`, `walkChain`,
  `bdy_walkChain`, `IsClosedLoopChain`, `span_isClosedLoopChain_eq_loopSpace`,
  `finrank_loopSpace_eq_cyclomaticNumber`, `finrank_loopSpace_of_connected`,
  `finrank_loopSpace_cast_int_of_connected`.
- `\label{def:VP}`,
  `\label{prop:ker and im of bdystar}`: `VP`, `ED`, `vpEquivHom`, `edEquivHom`, `vertexPos`,
  `edgeDisp`, `disp`, `bdyStar`, `disp_eq_bdyStar`, `bdyStar_eq_kronecker`, `bdyStar_path_eq_sub`,
  `edEquivHom_bdyStar_path`, `constPos`, `ker_bdyStar_eq`, `ker_bdyStar_eq_range_constPos`,
  `range_bdyStar_eq`, `finrank_ker_bdyStar`, `finrank_range_bdyStar`.
- `\label{def:L}`,
  `\label{prop:im of subspaces under Ltilde}`: `laplacianMatrix`, `laplacian`,
  `laplacianMatrix_apply`, `laplacianMatrix_posSemidef`, `range_laplacian_eq`, `ker_laplacian_eq`,
  `augLaplacianMatrix`, `augLaplacian`, `posDef_augLaplacianMatrix`, `ker_augLaplacian_eq_bot`,
  `range_augLaplacian_eq_top`, `isUnit_augLaplacianMatrix`, `map_range_onesMatrix_augLaplacian`,
  `map_range_bdy_augLaplacian`.
-/

public section

namespace Papers.arxiv_2205_09049

open Matrix InnerProductSpace
open scoped BigOperators Kronecker RealInnerProductSpace Graph

/-! ### Scalar Vertex and Edge Chain Spaces and All-Ones Operators -/

section ChainSpaces

/-- Space of scalar vertex chains `VC V = EuclideanSpace ℝ V`. -/
abbrev VC (V : Type*) : Type _ := EuclideanSpace ℝ V

/-- Space of scalar edge chains `EC E = EuclideanSpace ℝ E`. -/
abbrev EC (E : Type*) : Type _ := EuclideanSpace ℝ E

/-- Constant vertex chain `1_{V × 1} ∈ VC V` assigning weight `1` to every vertex. -/
noncomputable def onesVec (V : Type*) : VC V :=
  WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (V : Type*) :
    onesVec V = WithLp.toLp 2 fun _ : V ↦ (1 : ℝ) := by rfl

/-- Coordinate of `onesVec V` at any vertex `v` equals `1`. -/
@[simp]
theorem onesVec_apply (V : Type*) (v : V) :
    onesVec V v = 1 := by rfl

/-- Inner product with `onesVec V` on the left sums all coordinates. -/
@[simp]
theorem inner_onesVec_left {V : Type*} [Fintype V] (x : VC V) :
    ⟪onesVec V, x⟫_ℝ = ∑ v : V, x v := by
  simp [onesVec_def, PiLp.inner_apply]

/-- Inner product with `onesVec V` on the right sums all coordinates. -/
@[simp]
theorem inner_onesVec_right {V : Type*} [Fintype V] (x : VC V) :
    ⟪x, onesVec V⟫_ℝ = ∑ v : V, x v := by
  simp [onesVec_def, PiLp.inner_apply]

/-- Squared Euclidean norm of `onesVec V` equals `Fintype.card V`. -/
theorem norm_sq_onesVec (V : Type*) [Fintype V] :
    ‖onesVec V‖ ^ 2 = (Fintype.card V : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_onesVec_left]
  simp

/-- On a nonempty finite vertex set, `onesVec V` is nonzero. -/
theorem onesVec_ne_zero (V : Type*) [Nonempty V] :
    onesVec V ≠ 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro h0
  have hv : onesVec V v₀ = (0 : VC V) v₀ := congrArg (fun x : VC V ↦ x v₀) h0
  simp at hv

/-- All-ones `V × W` matrix `1_{V × W}` with every entry equal to `1`. -/
def onesMatrix (V W : Type*) : Matrix V W ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `onesMatrix`. -/
theorem onesMatrix_def (V W : Type*) :
    onesMatrix V W = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Every entry of `onesMatrix V W` equals `1`. -/
@[simp]
theorem onesMatrix_apply (V W : Type*) (v : V) (w : W) :
    onesMatrix V W v w = 1 := by rfl

/-- Transpose of `onesMatrix V W` is `onesMatrix W V`. -/
@[simp]
theorem transpose_onesMatrix (V W : Type*) :
    (onesMatrix V W)ᵀ = onesMatrix W V := by
  ext w v; simp

/-- `onesMatrix V V` is symmetric (`IsHermitian`). -/
theorem isHermitian_onesMatrix (V : Type*) :
    (onesMatrix V V).IsHermitian := by
  ext i j; simp

/-- Product of two all-ones matrices scales by `Fintype.card W`. -/
theorem onesMatrix_mul_onesMatrix (V W U : Type*) [Fintype W] :
    onesMatrix V W * onesMatrix W U = (Fintype.card W : ℝ) • onesMatrix V U := by
  ext v u
  simp [Matrix.mul_apply]

/-- Euclidean action of `onesMatrix V W` sends `x` to `(∑ w, x w) • onesVec V`. -/
theorem toEuclideanLin_onesMatrix_apply {V W : Type*} [Fintype W] [DecidableEq W]
    (x : EuclideanSpace ℝ W) :
    (onesMatrix V W).toEuclideanLin x = (∑ w : W, x w) • onesVec V := by
  ext v
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- `onesMatrix V V` scales `onesVec V` by `Fintype.card V`. -/
@[simp]
theorem toEuclideanLin_onesMatrix_onesVec (V : Type*) [Fintype V] [DecidableEq V] :
    (onesMatrix V V).toEuclideanLin (onesVec V) = (Fintype.card V : ℝ) • onesVec V := by
  rw [toEuclideanLin_onesMatrix_apply]
  simp

/-- Range of `(onesMatrix V V).toEuclideanLin` is spanned by `onesVec V`. -/
theorem range_onesMatrix (V : Type*) [Fintype V] [DecidableEq V] :
    LinearMap.range (onesMatrix V V).toEuclideanLin = Submodule.span ℝ {onesVec V} := by
  ext y
  simp only [LinearMap.mem_range, toEuclideanLin_onesMatrix_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨∑ w : V, x w, rfl⟩
  · rintro ⟨c, rfl⟩
    by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      refine ⟨c • EuclideanSpace.single v₀ 1, ?_⟩
      congr 1
      simp [EuclideanSpace.single, PiLp.single_apply]
    · rw [not_nonempty_iff] at hV
      exact ⟨0, Subsingleton.elim _ _⟩

/-- Kernel of `(onesMatrix V V).toEuclideanLin` is `(span {onesVec V})ᗮ` (zero-sum chains). -/
theorem ker_onesMatrix (V : Type*) [Fintype V] [DecidableEq V] :
    LinearMap.ker (onesMatrix V V).toEuclideanLin = (Submodule.span ℝ {onesVec V})ᗮ := by
  ext x
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_onesVec_left,
    LinearMap.mem_ker, toEuclideanLin_onesMatrix_apply]
  by_cases hV : Nonempty V
  · exact smul_eq_zero_iff_left (onesVec_ne_zero V)
  · rw [not_nonempty_iff] at hV
    simp [Subsingleton.elim x 0]

end ChainSpaces

/-! ### Boundary Operator and Loop Space -/

section BoundaryAndLoops

/-- Matrix of the boundary map `∂ : EC E → VC V` in the standard vertex and edge bases, with
`(v, e)`-entry `(if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0)`. -/
def bdyMatrix {V E : Type*} [DecidableEq V] (G : DirectedMultigraph V E) : Matrix V E ℝ :=
  Matrix.of fun v e ↦ (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0)

/-- Definitional expansion of `bdyMatrix`. -/
theorem bdyMatrix_def {V E : Type*} [DecidableEq V] (G : DirectedMultigraph V E) :
    bdyMatrix G =
      Matrix.of fun v e ↦ (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `bdyMatrix G v e`. -/
@[simp]
theorem bdyMatrix_apply {V E : Type*} [DecidableEq V] (G : DirectedMultigraph V E)
    (v : V) (e : E) :
    bdyMatrix G v e = (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0) := by rfl

/-- Boundary linear map `∂ : EC E →ₗ[ℝ] VC V` sending each edge `e` to `G.tgt e - G.src e`. -/
noncomputable def bdy {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) : EC E →ₗ[ℝ] VC V :=
  (bdyMatrix G).toEuclideanLin

/-- Definitional expansion of `bdy`. -/
theorem bdy_def {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    bdy G = (bdyMatrix G).toEuclideanLin := by rfl

/-- Boundary of a basis edge `single e 1` is `single (G.tgt e) 1 - single (G.src e) 1`. -/
@[simp]
theorem bdy_single {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (e : E) :
    bdy G (EuclideanSpace.single e 1) =
      EuclideanSpace.single (G.tgt e) 1 - EuclideanSpace.single (G.src e) 1 := by
  ext v
  simp [bdy_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.single, PiLp.single_apply, eq_comm]

/-- Coordinate evaluation of `bdy G w` at vertex `v` as incoming minus outgoing edge weights. -/
@[simp]
theorem bdy_apply {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (w : EC E) (v : V) :
    bdy G w v = (∑ e ∈ G.inEdges v, w e) - (∑ e ∈ G.outEdges v, w e) := by
  rw [bdy_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, bdyMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [G.inEdges_def, G.outEdges_def, Finset.sum_filter, Finset.sum_filter]

/-- Adjoint `(bdy G).adjoint : VC V →ₗ[ℝ] EC E` (incidence transpose `∂ᵀ`) evaluates at `e` as
`x (G.tgt e) - x (G.src e)`. -/
@[simp]
theorem bdy_adjoint_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (x : VC V) (e : E) :
    (bdy G).adjoint x e = x (G.tgt e) - x (G.src e) := by
  have hAdj : (bdy G).adjoint = (bdyMatrix G)ᵀ.toEuclideanLin := by
    rw [bdy_def, ← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin]
  rw [hAdj]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sub_mul,
    ite_mul, eq_comm]

/-- Every boundary chain has zero total vertex sum (`1_{1 × V} ∂ = 0`). -/
theorem sum_bdy_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (w : EC E) :
    ∑ v : V, bdy G w v = 0 := by
  rw [← inner_onesVec_left, ← LinearMap.adjoint_inner_left]
  have h0 : (bdy G).adjoint (onesVec V) = 0 := by ext e; simp
  simp [h0]

/-- Product `onesMatrix U V * bdyMatrix G` vanishes identically. -/
@[simp]
theorem onesMatrix_mul_bdyMatrix {U V E : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    onesMatrix U V * bdyMatrix G = 0 := by
  ext u e
  simp [Matrix.mul_apply, eq_comm]

/-- Product `(bdyMatrix G)ᵀ * onesMatrix V U` vanishes identically. -/
@[simp]
theorem transpose_bdyMatrix_mul_onesMatrix {U V E : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    (bdyMatrix G)ᵀ * onesMatrix V U = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_onesMatrix, Matrix.transpose_zero]
  exact onesMatrix_mul_bdyMatrix G

/-- Loop space `ker (bdy G) ⊆ EC E` of a directed multigraph `G`. -/
noncomputable def loopSpace {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) : Submodule ℝ (EC E) :=
  LinearMap.ker (bdy G)

/-- Definitional expansion of `loopSpace`. -/
theorem loopSpace_def {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    loopSpace G = LinearMap.ker (bdy G) := by rfl

/-- Membership in `loopSpace G` is equivalent to `bdy G w = 0`. -/
@[simp]
theorem mem_loopSpace {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (w : EC E) :
    w ∈ loopSpace G ↔ bdy G w = 0 := Iff.rfl

/-- Signed elementary edge chain traversing `e` from `x` to `y`: `+single e 1` when `e` is oriented
from `x` to `y` (including loops `x = y`), and `-single e 1` when traversed against orientation. -/
noncomputable def stepChain {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e : E) (x y : V) : EC E :=
  if G.src e = x ∧ G.tgt e = y then
    EuclideanSpace.single e 1
  else
    -EuclideanSpace.single e 1

/-- Definitional expansion of `stepChain`. -/
theorem stepChain_def {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e : E) (x y : V) :
    stepChain G e x y =
      if G.src e = x ∧ G.tgt e = y then EuclideanSpace.single e 1
      else -EuclideanSpace.single e 1 := by rfl

/-- Boundary of `stepChain G e x y` along a valid undirected link `G.toGraph.IsLink e x y` equals
`single y 1 - single x 1`. -/
theorem bdy_stepChain {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {e : E} {x y : V} (h : G.toGraph.IsLink e x y) :
    bdy G (stepChain G e x y) = EuclideanSpace.single y 1 - EuclideanSpace.single x 1 := by
  rw [stepChain_def]
  split_ifs with hdir
  · rcases hdir with ⟨rfl, rfl⟩
    exact bdy_single G e
  · have hrev : G.src e = y ∧ G.tgt e = x :=
      (G.toGraph_isLink e x y).mp h |>.resolve_left hdir
    rcases hrev with ⟨rfl, rfl⟩
    rw [map_neg, bdy_single, neg_sub]

/-- Signed edge chain associated to an undirected walk `p : G.toGraph.Walk u v`. -/
noncomputable def walkChain {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) : {u v : V} → G.toGraph.Walk u v → EC E
  | _, _, .nil => 0
  | u, _, @Graph.Walk.cons _ _ _ _ w _ e _ p => stepChain G e u w + walkChain G p

/-- Signed edge chain of the empty walk is `0`. -/
@[simp]
theorem walkChain_nil {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (u : V) :
    walkChain G (.nil : G.toGraph.Walk u u) = 0 := by rfl

/-- Signed edge chain of `Walk.cons e h p` splits as `stepChain + walkChain`. -/
@[simp]
theorem walkChain_cons {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) {u w v : V} (e : E) (h : G.toGraph.IsLink e u w)
    (p : G.toGraph.Walk w v) :
    walkChain G (.cons e h p) = stepChain G e u w + walkChain G p := by rfl

/-- Telescoping boundary formula for `walkChain G p`:
`∂(walkChain G p) = single v 1 - single u 1`. -/
@[simp]
theorem bdy_walkChain {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {u v : V} (p : G.toGraph.Walk u v) :
    bdy G (walkChain G p) = EuclideanSpace.single v 1 - EuclideanSpace.single u 1 := by
  induction p with
  | nil => simp
  | cons e h p ih =>
    rw [walkChain_cons, map_add, bdy_stepChain G h, ih]
    abel

/-- Every closed walk `p : G.toGraph.Walk v v` defines a chain in `loopSpace G`. -/
theorem walkChain_closed_mem_loopSpace {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {v : V} (p : G.toGraph.Walk v v) :
    walkChain G p ∈ loopSpace G := by
  simp

private theorem walkChain_apply_eq_zero_of_notMem_edges {V E : Type*}
    [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) {u v : V} (p : G.toGraph.Walk u v) {e₀ : E}
    (he₀ : e₀ ∉ p.edges) :
    walkChain G p e₀ = 0 := by
  induction p with
  | nil => simp
  | @cons a b c e h p ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons, not_or] at he₀
    have hstep : stepChain G e a b e₀ = 0 := by
      rw [stepChain_def]
      split_ifs <;> simp [EuclideanSpace.single, he₀.1]
    simp [walkChain_cons, hstep, ih he₀.2]

/-- Predicate characterizing chains in `EC E` arising as the signed sum along a closed walk in
`G`. -/
def IsClosedLoopChain {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (c : EC E) : Prop :=
  ∃ (v : V) (p : G.toGraph.Walk v v), walkChain G p = c

/-- Definitional expansion of `IsClosedLoopChain`. -/
theorem isClosedLoopChain_def {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (c : EC E) :
    IsClosedLoopChain G c ↔ ∃ (v : V) (p : G.toGraph.Walk v v), walkChain G p = c := Iff.rfl

/-- Simp characterization of `IsClosedLoopChain`. -/
@[simp]
theorem isClosedLoopChain_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (c : EC E) :
    IsClosedLoopChain G c ↔ ∃ (v : V) (p : G.toGraph.Walk v v), walkChain G p = c := Iff.rfl

private theorem apply_eq_of_mem_ker_bdy_adjoint {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {x : VC V} (hx : x ∈ LinearMap.ker (bdy G).adjoint)
    {u v : V} (hreach : G.toGraph.Reachable u v) :
    x u = x v := by
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  induction p with
  | nil => rfl
  | @cons a b c e h p ih =>
    have he : x (G.tgt e) - x (G.src e) = 0 := by
      have h0 : (bdy G).adjoint x e = 0 := by
        rw [LinearMap.mem_ker.mp hx]; rfl
      rwa [bdy_adjoint_apply] at h0
    have hab : x a = x b := by
      rcases (G.toGraph_isLink e a b).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    exact hab.trans (ih (Graph.Walk.reachable p trivial))

private noncomputable def kerBdyAdjointEquiv {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    (G.toGraph.toSimpleGraph.ConnectedComponent → ℝ) ≃ₗ[ℝ] LinearMap.ker (bdy G).adjoint where
  toFun f :=
    ⟨WithLp.toLp 2 fun v : V ↦ f (G.toGraph.toSimpleGraph.connectedComponentMk ⟨v, trivial⟩), by
      rw [LinearMap.mem_ker]
      ext e
      rw [bdy_adjoint_apply]
      have hreach : G.toGraph.Reachable (G.src e) (G.tgt e) :=
        Graph.IsLink.reachable (e := e) (by simp)
      have hcc : G.toGraph.toSimpleGraph.connectedComponentMk ⟨G.src e, trivial⟩ =
          G.toGraph.toSimpleGraph.connectedComponentMk ⟨G.tgt e, trivial⟩ :=
        (Graph.toSimpleGraph_connectedComponentMk_eq_iff).mpr hreach
      change f (G.toGraph.toSimpleGraph.connectedComponentMk ⟨G.tgt e, trivial⟩) -
        f (G.toGraph.toSimpleGraph.connectedComponentMk ⟨G.src e, trivial⟩) = 0
      rw [hcc, sub_self]⟩
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl
  invFun x :=
    Quot.lift (fun z : V(G.toGraph) ↦ x.1 z.1) fun z w hzw ↦
      apply_eq_of_mem_ker_bdy_adjoint x.2 <|
        (Graph.toSimpleGraph_connectedComponentMk_eq_iff).mp (Quot.sound hzw)
  left_inv f := by
    funext C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h z => rfl
  right_inv x := by
    ext v
    rfl

private theorem finrank_ker_bdy_adjoint {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    Module.finrank ℝ (LinearMap.ker (bdy G).adjoint) = G.toGraph.componentCount := by
  classical
  rw [← LinearEquiv.finrank_eq (kerBdyAdjointEquiv G), Module.finrank_pi,
    Graph.componentCount_eq_natCard_toSimpleGraph, Nat.card_eq_fintype_card]

/-- Dimension of `LinearMap.range (bdy G)` equals `|V| - componentCount`. -/
theorem finrank_range_bdy_add_componentCount {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    Module.finrank ℝ (LinearMap.range (bdy G)) + G.toGraph.componentCount = Fintype.card V := by
  have hcomp := Submodule.finrank_add_eq_of_isCompl (isCompl_range_ker_adjoint (bdy G))
  rw [finrank_ker_bdy_adjoint, finrank_euclideanSpace] at hcomp
  exact hcomp

/-- Dimension of `loopSpace G` equals the cyclomatic number `G.toGraph.cyclomaticNumber`. -/
theorem finrank_loopSpace_eq_cyclomaticNumber {V E : Type*}
    [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    Module.finrank ℝ (loopSpace G) = G.toGraph.cyclomaticNumber := by
  have _ : Fintype V := Fintype.ofFinite V
  have hFV : Finite V(G.toGraph) := by rw [G.toGraph_vertexSet]; infer_instance
  have hFE : Finite E(G.toGraph) := by rw [G.toGraph_edgeSet]; infer_instance
  have hcyc := @Graph.ncard_vertexSet_add_cyclomaticNumber _ _ G.toGraph hFV hFE
  rw [G.toGraph_vertexSet, G.toGraph_edgeSet, Set.ncard_univ, Set.ncard_univ,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcyc
  have hrn := LinearMap.finrank_range_add_finrank_ker (bdy G)
  rw [finrank_euclideanSpace, ← loopSpace_def] at hrn
  have hrange := finrank_range_bdy_add_componentCount G
  omega

/-- Every element of `loopSpace G` is a linear combination of closed loop chains:
`Submodule.span ℝ {c | IsClosedLoopChain G c} = loopSpace G`. -/
theorem span_isClosedLoopChain_eq_loopSpace {V E : Type*}
    [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    Submodule.span ℝ {c : EC E | IsClosedLoopChain G c} = loopSpace G := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hle : Submodule.span ℝ {c : EC E | IsClosedLoopChain G c} ≤ loopSpace G := by
    rw [Submodule.span_le]
    rintro c ⟨v, p, rfl⟩
    exact walkChain_closed_mem_loopSpace G p
  refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
  obtain ⟨F, hF⟩ := G.toGraph.exists_isSpanningForest
  have hFV : Finite V(G.toGraph) := by rw [G.toGraph_vertexSet]; infer_instance
  have hFE : Finite E(G.toGraph) := by rw [G.toGraph_edgeSet]; infer_instance
  have hsdiff := @Graph.IsSpanningForest.ncard_sdiff_edgeSet_eq_cyclomaticNumber _ _
    G.toGraph F hFV hFE hF
  have hcard_sub : Fintype.card {e : E // e ∉ E(F)} = G.toGraph.cyclomaticNumber := by
    rw [← hsdiff, G.toGraph_edgeSet, ← Nat.card_coe_set_eq]
    have heq : (Set.univ \ E(F) : Set E) = {e : E | e ∉ E(F)} := by ext e; simp
    rw [heq, Nat.card_eq_fintype_card]
    rfl
  have hfund : ∀ e : {e : E // e ∉ E(F)},
      ∃ c : Submodule.span ℝ {c : EC E | IsClosedLoopChain G c},
        ∀ e' : {e : E // e ∉ E(F)}, (c : EC E) e'.1 = if e' = e then 1 else 0 := by
    intro e
    have hlink : G.toGraph.IsLink e.1 (G.src e.1) (G.tgt e.1) := by simp
    have hreachF : F.Reachable (G.tgt e.1) (G.src e.1) :=
      (hF.reachable_iff.mpr hlink.reachable).symm
    obtain ⟨-, ⟨q⟩⟩ := Graph.reachable_def.mp hreachF
    let cyc : G.toGraph.Walk (G.src e.1) (G.src e.1) :=
      .cons e.1 hlink (q.mapLe hF.le)
    refine ⟨⟨walkChain G cyc, Submodule.subset_span ⟨G.src e.1, cyc, rfl⟩⟩, fun e' ↦ ?_⟩
    have hnot : e'.1 ∉ (q.mapLe hF.le).edges := by
      rw [Graph.Walk.edges_mapLe_eq_edges]
      exact fun hmem ↦ e'.2 (q.edges_subset_edgeSet hmem)
    have htail := walkChain_apply_eq_zero_of_notMem_edges G (q.mapLe hF.le) hnot
    have hstep : stepChain G e.1 (G.src e.1) (G.tgt e.1) = EuclideanSpace.single e.1 1 := by
      simp [stepChain_def]
    simp only [cyc, walkChain_cons, PiLp.add_apply, htail, add_zero, hstep,
      EuclideanSpace.single, PiLp.single_apply, Subtype.ext_iff]
  choose φ hφ using hfund
  have hlin : LinearIndependent ℝ φ := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have heval := congrArg (fun x : EC E ↦ x.ofLp i.1) (congrArg Subtype.val hg)
    rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply] at heval
    simp only [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul, hφ, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte, Submodule.coe_zero, WithLp.ofLp_zero,
      Pi.zero_apply] at heval
    exact heval
  rw [finrank_loopSpace_eq_cyclomaticNumber, ← hcard_sub]
  exact hlin.fintype_card_le_finrank

/-- On a connected multigraph `G`, `finrank (loopSpace G) + |V| = |E| + 1`. -/
theorem finrank_loopSpace_add_card_eq_of_connected {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    Module.finrank ℝ (loopSpace G) + Fintype.card V = Fintype.card E + 1 := by
  have hFV : Finite V(G.toGraph) := by rw [G.toGraph_vertexSet]; infer_instance
  have hFE : Finite E(G.toGraph) := by rw [G.toGraph_edgeSet]; infer_instance
  have hcyc := @Graph.ncard_vertexSet_add_cyclomaticNumber _ _ G.toGraph hFV hFE
  rw [G.toGraph_vertexSet, G.toGraph_edgeSet, Set.ncard_univ, Set.ncard_univ,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Graph.componentCount_eq_one_iff.mpr hconn, ← finrank_loopSpace_eq_cyclomaticNumber] at hcyc
  omega

/-- On a connected multigraph `G`, `Module.finrank ℝ (loopSpace G) = |E| + 1 - |V|`. -/
theorem finrank_loopSpace_of_connected {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    Module.finrank ℝ (loopSpace G) = Fintype.card E + 1 - Fintype.card V := by
  have h := finrank_loopSpace_add_card_eq_of_connected hconn
  omega

/-- Integer cycle-rank identity `(finrank (loopSpace G) : ℤ) = |E| - |V| + 1` on a connected
multigraph `G`. -/
theorem finrank_loopSpace_cast_int_of_connected {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    (Module.finrank ℝ (loopSpace G) : ℤ) = (Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1 := by
  have h := finrank_loopSpace_add_card_eq_of_connected hconn
  omega

/-- On a connected multigraph `G`, `Module.finrank ℝ (LinearMap.range (bdy G)) = |V| - 1`. -/
theorem finrank_range_bdy_of_connected {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    Module.finrank ℝ (LinearMap.range (bdy G)) = Fintype.card V - 1 := by
  have h := finrank_range_bdy_add_componentCount G
  rw [Graph.componentCount_eq_one_iff.mpr hconn] at h
  omega

end BoundaryAndLoops

/-! ### Vertex Positions, Edge Displacements, and the Coboundary Map -/

section PositionsAndDisplacements

/-- Vertex positions space `VP V d = EuclideanSpace ℝ (Fin d × V)` (`≅ Hom(VC V, ℝ^d)`). -/
abbrev VP (V : Type*) (d : ℕ) : Type _ := EuclideanSpace ℝ (Fin d × V)

/-- Edge displacements space `ED E d = EuclideanSpace ℝ (Fin d × E)` (`≅ Hom(EC E, ℝ^d)`). -/
abbrev ED (E : Type*) (d : ℕ) : Type _ := EuclideanSpace ℝ (Fin d × E)

/-- Canonical linear equivalence `VP V d ≃ₗ[ℝ] (VC V →ₗ[ℝ] EuclideanSpace ℝ (Fin d))`. -/
noncomputable def vpEquivHom (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    VP V d ≃ₗ[ℝ] (VC V →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  homEuclideanEquiv V (Fin d)

/-- Definitional expansion of `vpEquivHom`. -/
theorem vpEquivHom_def (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    vpEquivHom V d = homEuclideanEquiv V (Fin d) := by rfl

/-- Coordinate evaluation of `vpEquivHom V d X x` at `k : Fin d`. -/
@[simp]
theorem vpEquivHom_apply {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (X : VP V d) (x : VC V) (k : Fin d) :
    vpEquivHom V d X x k = ∑ v : V, X (k, v) * x v := by
  simp [vpEquivHom_def]

/-- Canonical linear equivalence `ED E d ≃ₗ[ℝ] (EC E →ₗ[ℝ] EuclideanSpace ℝ (Fin d))`. -/
noncomputable def edEquivHom (E : Type*) [Fintype E] [DecidableEq E] (d : ℕ) :
    ED E d ≃ₗ[ℝ] (EC E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  homEuclideanEquiv E (Fin d)

/-- Definitional expansion of `edEquivHom`. -/
theorem edEquivHom_def (E : Type*) [Fintype E] [DecidableEq E] (d : ℕ) :
    edEquivHom E d = homEuclideanEquiv E (Fin d) := by rfl

/-- Coordinate evaluation of `edEquivHom E d W w` at `k : Fin d`. -/
@[simp]
theorem edEquivHom_apply {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    (W : ED E d) (w : EC E) (k : Fin d) :
    edEquivHom E d W w k = ∑ e : E, W (k, e) * w e := by
  simp [edEquivHom_def]

/-- Position vector `X(v) ∈ ℝ^d` of vertex `v` in configuration `X : VP V d`. -/
noncomputable def vertexPos {V : Type*} {d : ℕ} (X : VP V d) (v : V) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ X (k, v)

/-- Definitional expansion of `vertexPos`. -/
theorem vertexPos_def {V : Type*} {d : ℕ} (X : VP V d) (v : V) :
    vertexPos X v = WithLp.toLp 2 fun k ↦ X (k, v) := by rfl

/-- Coordinate evaluation of `vertexPos X v` at `k : Fin d`. -/
@[simp]
theorem vertexPos_apply {V : Type*} {d : ℕ} (X : VP V d) (v : V) (k : Fin d) :
    vertexPos X v k = X (k, v) := by rfl

/-- Evaluating `vpEquivHom V d X` on `single v 1` extracts `vertexPos X v`. -/
@[simp]
theorem vpEquivHom_single {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (X : VP V d) (v : V) :
    vpEquivHom V d X (EuclideanSpace.single v 1) = vertexPos X v := by
  ext k
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Displacement vector `W(e) ∈ ℝ^d` of edge `e` in configuration `W : ED E d`. -/
noncomputable def edgeDisp {E : Type*} {d : ℕ} (W : ED E d) (e : E) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ W (k, e)

/-- Definitional expansion of `edgeDisp`. -/
theorem edgeDisp_def {E : Type*} {d : ℕ} (W : ED E d) (e : E) :
    edgeDisp W e = WithLp.toLp 2 fun k ↦ W (k, e) := by rfl

/-- Coordinate evaluation of `edgeDisp W e` at `k : Fin d`. -/
@[simp]
theorem edgeDisp_apply {E : Type*} {d : ℕ} (W : ED E d) (e : E) (k : Fin d) :
    edgeDisp W e k = W (k, e) := by rfl

/-- Evaluating `edEquivHom E d W` on `single e 1` extracts `edgeDisp W e`. -/
@[simp]
theorem edEquivHom_single {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    (W : ED E d) (e : E) :
    edEquivHom E d W (EuclideanSpace.single e 1) = edgeDisp W e := by
  ext k
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Displacement linear map `disp : VP V d →ₗ[ℝ] ED E d` sending `X` to
`(k, e) ↦ X (k, G.tgt e) - X (k, G.src e)`. -/
noncomputable def disp {V E : Type*} (G : DirectedMultigraph V E) (d : ℕ) :
    VP V d →ₗ[ℝ] ED E d where
  toFun X := WithLp.toLp 2 fun ke ↦ X (ke.1, G.tgt ke.2) - X (ke.1, G.src ke.2)
  map_add' X Y := by ext ke; simp; ring
  map_smul' c X := by ext ke; simp; ring

/-- Coordinate evaluation of `disp G d X` at `(k, e)`. -/
@[simp]
theorem disp_apply {V E : Type*} (G : DirectedMultigraph V E) (d : ℕ)
    (X : VP V d) (ke : Fin d × E) :
    disp G d X ke = X (ke.1, G.tgt ke.2) - X (ke.1, G.src ke.2) := by rfl

/-- Definitional characterization of `disp G d` as a function on `VP V d`. -/
theorem disp_def {V E : Type*} (G : DirectedMultigraph V E) (d : ℕ) (X : VP V d) :
    disp G d X = WithLp.toLp 2 fun ke ↦ X (ke.1, G.tgt ke.2) - X (ke.1, G.src ke.2) := by rfl

/-- Edge vector of `disp G d X` at edge `e` equals
`vertexPos X (G.tgt e) - vertexPos X (G.src e)`. -/
@[simp]
theorem edgeDisp_disp {V E : Type*} (G : DirectedMultigraph V E) (d : ℕ)
    (X : VP V d) (e : E) :
    edgeDisp (disp G d X) e = vertexPos X (G.tgt e) - vertexPos X (G.src e) := by
  ext k; simp

/-- Coboundary operator `∂^* : VP V d →ₗ[ℝ] ED E d` induced by `bdy G : EC E →ₗ[ℝ] VC V` via
`homPullbackEuclidean (Fin d)`. -/
noncomputable def bdyStar {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : VP V d →ₗ[ℝ] ED E d :=
  homPullbackEuclidean (Fin d) (bdy G)

/-- Definitional expansion of `bdyStar`. -/
theorem bdyStar_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    bdyStar G d = homPullbackEuclidean (Fin d) (bdy G) := by rfl

/-- Compatibility of `bdyStar G d` with `edEquivHom`, `vpEquivHom`, and `homPullback (bdy G)`. -/
@[simp]
theorem edEquivHom_bdyStar {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (X : VP V d) :
    edEquivHom E d (bdyStar G d X) = homPullback (bdy G) (vpEquivHom V d X) := by
  simp [bdyStar_def, edEquivHom_def, vpEquivHom_def]

/-- The geometric displacement map coincides with the algebraic coboundary map (`disp = ∂^*`). -/
theorem disp_eq_bdyStar {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    disp G d = bdyStar G d := by
  ext X ⟨k, e⟩
  have h : edgeDisp (bdyStar G d X) e = vertexPos X (G.tgt e) - vertexPos X (G.src e) := by
    rw [← edEquivHom_single, edEquivHom_bdyStar, homPullback_apply_apply, bdy_single, map_sub,
      vpEquivHom_single, vpEquivHom_single]
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) h).symm

/-- Coordinate evaluation of `bdyStar G d X` at `(k, e)`. -/
@[simp]
theorem bdyStar_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (X : VP V d) (ke : Fin d × E) :
    bdyStar G d X ke = X (ke.1, G.tgt ke.2) - X (ke.1, G.src ke.2) := by
  rw [← disp_eq_bdyStar, disp_apply]

/-- Kronecker matrix representation `bdyStar G d = (1_{d × d} ⊗ₖ (bdyMatrix G)ᵀ).toEuclideanLin`. -/
theorem bdyStar_eq_kronecker {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    bdyStar G d = ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (bdyMatrix G)ᵀ).toEuclideanLin := by
  rw [bdyStar_def, bdy_def, homPullbackEuclidean_toEuclideanLin]

/-- Kronecker matrix representation `disp G d = (1_{d × d} ⊗ₖ (bdyMatrix G)ᵀ).toEuclideanLin`. -/
theorem disp_eq_kronecker {V E : Type*} [Fintype V] [DecidableEq V] [Finite E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    disp G d = ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (bdyMatrix G)ᵀ).toEuclideanLin := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  rw [disp_eq_bdyStar, bdyStar_eq_kronecker]

/-- Net displacement along any chain `P : EC E` with `bdy G P = single j 1 - single i 1` equals
`vertexPos X j - vertexPos X i`. -/
theorem edEquivHom_bdyStar_path {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {P : EC E} {i j : V}
    (hP : bdy G P = EuclideanSpace.single j 1 - EuclideanSpace.single i 1) (X : VP V d) :
    edEquivHom E d (bdyStar G d X) P = vertexPos X j - vertexPos X i := by
  rw [edEquivHom_bdyStar, homPullback_apply_apply, hP, map_sub,
    vpEquivHom_single, vpEquivHom_single]

/-- Coordinatewise net displacement along a path chain `P` with `bdy G P = single j 1 - single i 1`:
`∑ e, bdyStar G d X (k, e) * P e = X (k, j) - X (k, i)`. -/
theorem bdyStar_path_eq_sub {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {P : EC E} {i j : V}
    (hP : bdy G P = EuclideanSpace.single j 1 - EuclideanSpace.single i 1)
    (X : VP V d) (k : Fin d) :
    (∑ e : E, bdyStar G d X (k, e) * P e) = X (k, j) - X (k, i) := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) (edEquivHom_bdyStar_path hP X)
  rwa [edEquivHom_apply, PiLp.sub_apply, vertexPos_apply, vertexPos_apply] at h

/-- Translation embedding `Z ↦ Z ⊗ 1_{V × 1} : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] VP V d` placing
every vertex at position `Z`. -/
noncomputable def constPos (V : Type*) (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] VP V d where
  toFun Z := WithLp.toLp 2 fun kv ↦ Z kv.1
  map_add' _ _ := by ext kv; simp
  map_smul' _ _ := by ext kv; simp

/-- Coordinate evaluation of `constPos V d Z` at `(k, v)`. -/
@[simp]
theorem constPos_apply (V : Type*) (d : ℕ) (Z : EuclideanSpace ℝ (Fin d)) (kv : Fin d × V) :
    constPos V d Z kv = Z kv.1 := by rfl

/-- Definitional characterization of `constPos V d`. -/
theorem constPos_def (V : Type*) (d : ℕ) (Z : EuclideanSpace ℝ (Fin d)) :
    constPos V d Z = WithLp.toLp 2 fun kv ↦ Z kv.1 := by rfl

/-- Vertex position of `constPos V d Z` at every vertex `v` equals `Z`. -/
@[simp]
theorem vertexPos_constPos (V : Type*) (d : ℕ) (Z : EuclideanSpace ℝ (Fin d)) (v : V) :
    vertexPos (constPos V d Z) v = Z := by
  ext k; rfl

/-- Characterization of `LinearMap.range (bdyStar G d)` as edge displacements with zero total
displacement around every loop in `loopSpace G`. -/
theorem range_bdyStar_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    (LinearMap.range (bdyStar G d) : Set (ED E d)) =
      {W : ED E d | ∀ u ∈ loopSpace G, edEquivHom E d W u = 0} := by
  ext W
  simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, rfl⟩ u hu
    rw [edEquivHom_bdyStar, homPullback_apply_apply, (mem_loopSpace G u).mp hu, map_zero]
  · intro hW
    have hmem : edEquivHom E d W ∈
        annihilator (W := EuclideanSpace ℝ (Fin d)) (LinearMap.ker (bdy G)) := by
      rw [mem_annihilator_iff_forall]
      exact hW
    rw [← range_homPullback_eq_annihilator_ker] at hmem
    obtain ⟨A, hA⟩ := hmem
    refine ⟨(vpEquivHom V d).symm A, ?_⟩
    apply (edEquivHom E d).injective
    rw [edEquivHom_bdyStar, LinearEquiv.apply_symm_apply, hA]

/-- On a connected multigraph `G`, `ker (bdyStar G d)` consists of configurations where all
vertices share the same position in `ℝ^d`. -/
theorem ker_bdyStar_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    (LinearMap.ker (bdyStar G d) : Set (VP V d)) =
      {X : VP V d | ∀ i j : V, vertexPos X i = vertexPos X j} := by
  ext X
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq]
  constructor
  · intro hX i j
    ext k
    have hk : WithLp.toLp 2 (fun v : V ↦ X (k, v)) ∈ LinearMap.ker (bdy G).adjoint := by
      rw [LinearMap.mem_ker]
      ext e
      have he : bdyStar G d X (k, e) = 0 := by rw [hX]; rfl
      rw [bdyStar_apply] at he
      simpa [bdy_adjoint_apply] using he
    exact apply_eq_of_mem_ker_bdy_adjoint hk (hconn.reachable trivial trivial)
  · intro hconst
    ext ⟨k, e⟩
    have he := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) (hconst (G.tgt e) (G.src e))
    simp only [vertexPos_apply] at he
    simp [bdyStar_apply, he]

/-- On a connected multigraph `G`, `ker (bdyStar G d)` equals the range of `constPos V d`
(`{Z ⊗ 1_{V × 1} | Z ∈ ℝ^d}`). -/
theorem ker_bdyStar_eq_range_constPos {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    LinearMap.ker (bdyStar G d) = LinearMap.range (constPos V d) := by
  obtain ⟨v₀, -⟩ := hconn.nonempty
  ext X
  rw [← SetLike.mem_coe, ker_bdyStar_eq hconn d, Set.mem_ofPred_eq, LinearMap.mem_range]
  constructor
  · intro hX
    refine ⟨vertexPos X v₀, ?_⟩
    ext ⟨k, v⟩
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) (hX v₀ v)
    simpa using hv
  · rintro ⟨Z, rfl⟩ i j
    simp

/-- On a connected multigraph `G`, `Module.finrank ℝ (LinearMap.ker (bdyStar G d)) = d`. -/
theorem finrank_ker_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    Module.finrank ℝ (LinearMap.ker (bdyStar G d)) = d := by
  obtain ⟨v₀, -⟩ := hconn.nonempty
  have hinj : Function.Injective (constPos V d) := fun Z₁ Z₂ hZ ↦ by
    ext k
    exact congrArg (fun X : VP V d ↦ X (k, v₀)) hZ
  rw [ker_bdyStar_eq_range_constPos hconn d, LinearMap.finrank_range_of_inj hinj,
    finrank_euclideanSpace, Fintype.card_fin]

/-- On a connected multigraph `G`,
`Module.finrank ℝ (LinearMap.range (bdyStar G d)) = d * (|V| - 1)`. -/
theorem finrank_range_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    Module.finrank ℝ (LinearMap.range (bdyStar G d)) = d * (Fintype.card V - 1) := by
  obtain ⟨v₀, -⟩ := hconn.nonempty
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (bdyStar G d)
  rw [finrank_ker_bdyStar hconn d, finrank_euclideanSpace, Fintype.card_prod,
    Fintype.card_fin] at hrn
  have hsub : d * (Fintype.card V - 1) + d = d * Fintype.card V := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right d hVpos)]
  omega

end PositionsAndDisplacements

/-! ### Graph Laplacian and Augmented Graph Laplacian -/

section GraphLaplacian

/-- Graph Laplacian matrix `L = bdyMatrix G * (bdyMatrix G)ᵀ : Matrix V V ℝ`. -/
def laplacianMatrix {V E : Type*} [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) : Matrix V V ℝ :=
  bdyMatrix G * (bdyMatrix G)ᵀ

/-- Definitional expansion of `laplacianMatrix`. -/
theorem laplacianMatrix_def {V E : Type*} [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) :
    laplacianMatrix G = bdyMatrix G * (bdyMatrix G)ᵀ := by rfl

/-- Graph Laplacian operator `L = ∂ ∘ₗ ∂† : VC V →ₗ[ℝ] VC V`. -/
noncomputable def laplacian {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) : VC V →ₗ[ℝ] VC V :=
  bdy G ∘ₗ (bdy G).adjoint

/-- Definitional expansion of `laplacian`. -/
theorem laplacian_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    laplacian G = bdy G ∘ₗ (bdy G).adjoint := by rfl

/-- `laplacian G` is represented in the standard vertex basis by `laplacianMatrix G`. -/
theorem laplacian_eq_toEuclideanLin {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    laplacian G = (laplacianMatrix G).toEuclideanLin := by
  have hAdj : (bdy G).adjoint = (bdyMatrix G)ᵀ.toEuclideanLin := by
    rw [bdy_def, ← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin]
  rw [laplacian_def, hAdj, bdy_def, ← Matrix.toLpLin_mul_same, ← laplacianMatrix_def]

/-- Quadratic form of `laplacian G`: `⟪x, laplacian G x⟫_ℝ = ‖(bdy G).adjoint x‖ ^ 2`. -/
theorem inner_laplacian_self {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (x : VC V) :
    ⟪x, laplacian G x⟫_ℝ = ‖(bdy G).adjoint x‖ ^ 2 := by
  rw [laplacian_def, LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

/-- Explicit matrix entry formula for `laplacianMatrix G`: on the diagonal, valency minus twice
the number of loop edges (`G.toGraph.degree i - 2 * #{loop edges at i}`); off the diagonal, minus
the number of edges between `i` and `j` in either orientation. -/
theorem laplacianMatrix_apply {V E : Type*} [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (i j : V) :
    laplacianMatrix G i j =
      if i = j then
        (G.toGraph.degree i : ℝ) -
          2 * ((Finset.univ.filter fun e : E ↦ G.src e = i ∧ G.tgt e = i).card : ℝ)
      else
        -(((Finset.univ.filter fun e : E ↦ G.src e = j ∧ G.tgt e = i).card : ℝ) +
          ((Finset.univ.filter fun e : E ↦ G.src e = i ∧ G.tgt e = j).card : ℝ)) := by
  rw [laplacianMatrix_def, Matrix.mul_apply]
  split_ifs with hij
  · subst hij
    have hFE : Finite E(G.toGraph) := by rw [G.toGraph_edgeSet]; infer_instance
    have hdeg := @Graph.degree_eq_ncard_add_ncard_of_finite _ _ G.toGraph hFE i
    have hinc : (G.toGraph.incidenceSet i).ncard =
        (Finset.univ.filter fun e : E ↦ G.src e = i ∨ G.tgt e = i).card := by
      have heq : G.toGraph.incidenceSet i = {e : E | G.src e = i ∨ G.tgt e = i} := by
        ext e
        rw [Graph.mem_incidenceSet, Graph.Inc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hlink⟩
          rcases (G.toGraph_isLink e i y).mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨G.tgt e, (G.toGraph_isLink e (G.src e) (G.tgt e)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨G.src e, (G.toGraph_isLink e (G.tgt e) (G.src e)).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      rw [heq, ← Finset.coe_filter_univ, Set.ncard_coe_finset]
    have hloop : (G.toGraph.loopSet i).ncard =
        (Finset.univ.filter fun e : E ↦ G.src e = i ∧ G.tgt e = i).card := by
      have heq : G.toGraph.loopSet i = {e : E | G.src e = i ∧ G.tgt e = i} := by
        ext e
        rw [Graph.mem_loopSet, Graph.IsLoopAt, G.toGraph_isLink, Set.mem_ofPred_eq, or_self]
      rw [heq, ← Finset.coe_filter_univ, Set.ncard_coe_finset]
    rw [hdeg, hinc, hloop, Nat.cast_add]
    have hcard_sum : ∀ (p : E → Prop) [DecidablePred p],
        ((Finset.univ.filter p).card : ℝ) = ∑ e : E, if p e then (1 : ℝ) else 0 := fun p _ ↦ by
      simp [Finset.sum_boole]
    rw [hcard_sum, hcard_sum]
    have hrhs : (∑ e : E, if G.src e = i ∨ G.tgt e = i then (1 : ℝ) else 0) +
          (∑ e : E, if G.src e = i ∧ G.tgt e = i then (1 : ℝ) else 0) -
          2 * (∑ e : E, if G.src e = i ∧ G.tgt e = i then (1 : ℝ) else 0) =
        ∑ e : E, ((if G.src e = i ∨ G.tgt e = i then (1 : ℝ) else 0) -
          (if G.src e = i ∧ G.tgt e = i then (1 : ℝ) else 0)) := by
      symm
      rw [Finset.sum_sub_distrib]
      ring
    rw [hrhs]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Matrix.transpose_apply, bdyMatrix_apply]
    by_cases hs : G.src e = i <;> by_cases ht : G.tgt e = i <;> simp [hs, ht]
  · have hji : j ≠ i := Ne.symm hij
    have hcard_sum : ∀ (p : E → Prop) [DecidablePred p],
        ((Finset.univ.filter p).card : ℝ) = ∑ e : E, if p e then (1 : ℝ) else 0 := fun p _ ↦ by
      simp [Finset.sum_boole]
    rw [hcard_sum, hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Matrix.transpose_apply, bdyMatrix_apply]
    by_cases hti : G.tgt e = i
    · subst hti
      by_cases hsi : G.src e = G.tgt e
      · rw [hsi]; simp [hij]
      · by_cases hsj : G.src e = j
        · subst hsj; simp [hij, hji]
        · simp [hsi, hsj, hij]
    · by_cases hsi : G.src e = i
      · subst hsi
        by_cases htj : G.tgt e = j
        · subst htj; simp [hij, hji]
        · simp [hti, htj, hij]
      · simp [hti, hsi]

/-- `laplacianMatrix G` is symmetric (`IsHermitian`). -/
theorem isHermitian_laplacianMatrix {V E : Type*} [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) :
    (laplacianMatrix G).IsHermitian := by
  rw [laplacianMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_mul_conjTranspose_self _

/-- Transpose of `laplacianMatrix G` equals `laplacianMatrix G`. -/
@[simp]
theorem transpose_laplacianMatrix {V E : Type*} [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) :
    (laplacianMatrix G)ᵀ = laplacianMatrix G := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isHermitian_laplacianMatrix G).eq

/-- `laplacianMatrix G` is positive semidefinite. -/
theorem laplacianMatrix_posSemidef {V E : Type*} [Finite V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) :
    (laplacianMatrix G).PosSemidef := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [laplacianMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Kernel of `laplacian G` equals `ker (bdy G).adjoint` unconditionally. -/
theorem ker_laplacian_eq_ker_bdy_adjoint {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    LinearMap.ker (laplacian G) = LinearMap.ker (bdy G).adjoint :=
  ker_comp_adjoint_self (bdy G)

/-- Range of `laplacian G` equals `range (bdy G)` unconditionally. -/
theorem range_laplacian_eq_range_bdy {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    LinearMap.range (laplacian G) = LinearMap.range (bdy G) :=
  range_comp_adjoint_self (bdy G)

/-- On a connected multigraph `G`,
`ker (laplacian G) = ker (bdy G).adjoint = range (onesMatrix V V)`. -/
theorem ker_laplacian_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    LinearMap.ker (laplacian G) = LinearMap.ker (bdy G).adjoint ∧
      LinearMap.ker (bdy G).adjoint = LinearMap.range (onesMatrix V V).toEuclideanLin := by
  refine ⟨ker_laplacian_eq_ker_bdy_adjoint G, ?_⟩
  rw [range_onesMatrix]
  obtain ⟨v₀, -⟩ := hconn.nonempty
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨x v₀, ?_⟩
    ext v
    have hv := apply_eq_of_mem_ker_bdy_adjoint (u := v) (v := v₀) (LinearMap.mem_ker.mpr hx)
      (hconn.reachable (x := v) (y := v₀) trivial trivial)
    simpa using hv.symm
  · rintro ⟨c, rfl⟩
    ext e
    simp

/-- On a connected multigraph `G`,
`range (laplacian G) = range (bdy G) = ker (onesMatrix V V)`. -/
theorem range_laplacian_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    LinearMap.range (laplacian G) = LinearMap.range (bdy G) ∧
      LinearMap.range (bdy G) = LinearMap.ker (onesMatrix V V).toEuclideanLin := by
  refine ⟨range_laplacian_eq_range_bdy G, ?_⟩
  rw [ker_onesMatrix, ← range_onesMatrix, ← (ker_laplacian_eq hconn).2,
    ← orthogonal_range_eq_ker_adjoint, Submodule.orthogonal_orthogonal]

/-- Augmented graph Laplacian matrix `L̃ = L + (1 / |V|) • 1_{V × V}`. -/
noncomputable def augLaplacianMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) : Matrix V V ℝ :=
  laplacianMatrix G + (1 / (Fintype.card V : ℝ)) • onesMatrix V V

/-- Definitional expansion of `augLaplacianMatrix`. -/
theorem augLaplacianMatrix_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) :
    augLaplacianMatrix G = laplacianMatrix G + (1 / (Fintype.card V : ℝ)) • onesMatrix V V := by
  rfl

/-- Augmented graph Laplacian operator `L̃ : VC V →ₗ[ℝ] VC V`. -/
noncomputable def augLaplacian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) : VC V →ₗ[ℝ] VC V :=
  laplacian G + ((1 / (Fintype.card V : ℝ)) • onesMatrix V V).toEuclideanLin

/-- Definitional expansion of `augLaplacian`. -/
theorem augLaplacian_def {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    augLaplacian G =
      laplacian G + ((1 / (Fintype.card V : ℝ)) • onesMatrix V V).toEuclideanLin := by rfl

/-- `augLaplacian G` is represented in the standard vertex basis by `augLaplacianMatrix G`. -/
theorem augLaplacian_eq_toEuclideanLin {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) :
    augLaplacian G = (augLaplacianMatrix G).toEuclideanLin := by
  rw [augLaplacian_def, augLaplacianMatrix_def, map_add, laplacian_eq_toEuclideanLin]

/-- `augLaplacianMatrix G` is symmetric (`IsHermitian`). -/
theorem isHermitian_augLaplacianMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) :
    (augLaplacianMatrix G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [augLaplacianMatrix_def, Matrix.transpose_add, Matrix.transpose_smul]

/-- On a nonempty vertex set, `augLaplacian G` fixes `onesVec V`. -/
@[simp]
theorem augLaplacian_onesVec {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
    (G : DirectedMultigraph V E) :
    augLaplacian G (onesVec V) = onesVec V := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL : laplacian G (onesVec V) = 0 := by
    rw [laplacian_def, LinearMap.comp_apply]
    have h0 : (bdy G).adjoint (onesVec V) = 0 := by ext e; simp
    simp [h0]
  rw [augLaplacian_def, LinearMap.add_apply, hL, zero_add, map_smul, LinearMap.smul_apply,
    toEuclideanLin_onesMatrix_onesVec, smul_smul, one_div_mul_cancel hcard, one_smul]

/-- On `LinearMap.range (bdy G)`, `augLaplacian G` agrees with `laplacian G`. -/
theorem augLaplacian_apply_of_mem_range_bdy {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {x : VC V} (hx : x ∈ LinearMap.range (bdy G)) :
    augLaplacian G x = laplacian G x := by
  obtain ⟨w, rfl⟩ := hx
  rw [augLaplacian_def, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_onesMatrix_apply, sum_bdy_apply, zero_smul, smul_zero, add_zero]

/-- Quadratic form of `augLaplacian G`:
`⟪x, augLaplacian G x⟫_ℝ = ‖(bdy G).adjoint x‖ ^ 2 + (1 / |V|) * (∑ v, x v) ^ 2`. -/
theorem inner_augLaplacian_self {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (x : VC V) :
    ⟪x, augLaplacian G x⟫_ℝ =
      ‖(bdy G).adjoint x‖ ^ 2 + (1 / (Fintype.card V : ℝ)) * (∑ v : V, x v) ^ 2 := by
  rw [augLaplacian_def, LinearMap.add_apply, inner_add_right, inner_laplacian_self, map_smul,
    LinearMap.smul_apply, toEuclideanLin_onesMatrix_apply, inner_smul_right, inner_smul_right,
    inner_onesVec_right]
  ring

/-- On a connected multigraph `G`, `augLaplacianMatrix G` is positive-definite. -/
theorem posDef_augLaplacianMatrix {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    (augLaplacianMatrix G).PosDef := by
  classical
  obtain ⟨v₀, -⟩ := hconn.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_augLaplacianMatrix G, fun v hv ↦ ?_⟩
  let x : VC V := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h0 ↦ hv (by simpa [x] using congrArg (WithLp.ofLp (p := 2)) h0)
  have hquad : star v ⬝ᵥ (augLaplacianMatrix G *ᵥ v) = ⟪x, augLaplacian G x⟫_ℝ := by
    rw [augLaplacian_eq_toEuclideanLin, ← weightedInner_def, weightedInner_eq_dotProduct_mulVec]
  rw [hquad, inner_augLaplacian_self]
  have hnonneg :
      0 ≤ ‖(bdy G).adjoint x‖ ^ 2 + (1 / (Fintype.card V : ℝ)) * (∑ u : V, x u) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  have hzero' := hzero.symm
  have h1 : ‖(bdy G).adjoint x‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(bdy G).adjoint x‖,
      mul_nonneg (le_of_lt (one_div_pos.mpr hcard_pos)) (sq_nonneg (∑ u : V, x u))]
  have h2 : (1 / (Fintype.card V : ℝ)) * (∑ u : V, x u) ^ 2 = 0 := by linarith
  have hker_bdy : x ∈ LinearMap.ker (bdy G).adjoint :=
    LinearMap.mem_ker.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
  have hsum_zero : ∑ u : V, x u = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (ne_of_gt (one_div_pos.mpr hcard_pos)))
  have horth : x ∈ (Submodule.span ℝ {onesVec V})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_onesVec_left]
    exact hsum_zero
  have hspan : x ∈ Submodule.span ℝ {onesVec V} := by
    rw [← range_onesMatrix, ← (ker_laplacian_eq hconn).2]
    exact hker_bdy
  exact (Submodule.mem_bot ℝ).mp ((Submodule.inf_orthogonal_eq_bot _).le ⟨hspan, horth⟩)

/-- On a connected multigraph `G`, `ker (augLaplacian G) = ⊥`. -/
theorem ker_augLaplacian_eq_bot {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    LinearMap.ker (augLaplacian G) = ⊥ := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hne
  have hne' : x.ofLp ≠ 0 := fun h0 ↦ hne ((WithLp.ofLp_eq_zero 2).mp h0)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_augLaplacianMatrix hconn)).2 hne'
  rw [← weightedInner_eq_dotProduct_mulVec, weightedInner_def, ← augLaplacian_eq_toEuclideanLin,
    hx, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- On a connected multigraph `G`, `range (augLaplacian G) = ⊤`. -/
theorem range_augLaplacian_eq_top {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    LinearMap.range (augLaplacian G) = ⊤ := by
  rw [LinearMap.range_eq_top]
  exact LinearMap.injective_iff_surjective.mp
    (LinearMap.ker_eq_bot.mp (ker_augLaplacian_eq_bot hconn))

/-- On a connected multigraph `G`, `augLaplacianMatrix G` is invertible (`IsUnit`). -/
theorem isUnit_augLaplacianMatrix {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    IsUnit (augLaplacianMatrix G) :=
  (posDef_augLaplacianMatrix hconn).isUnit

/-- On a connected multigraph `G`, `augLaplacian G` maps `range (onesMatrix V V)` onto itself. -/
theorem map_range_onesMatrix_augLaplacian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    Submodule.map (augLaplacian G) (LinearMap.range (onesMatrix V V).toEuclideanLin) =
      LinearMap.range (onesMatrix V V).toEuclideanLin := by
  have : Nonempty V := by obtain ⟨v₀, -⟩ := hconn.nonempty; exact ⟨v₀⟩
  rw [range_onesMatrix, Submodule.map_span, Set.image_singleton, augLaplacian_onesVec]

/-- On a connected multigraph `G`, `augLaplacian G` maps `range (bdy G)` onto itself. -/
theorem map_range_bdy_augLaplacian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    Submodule.map (augLaplacian G) (LinearMap.range (bdy G)) = LinearMap.range (bdy G) := by
  have hle : Submodule.map (augLaplacian G) (LinearMap.range (bdy G)) ≤
      LinearMap.range (bdy G) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [augLaplacian_apply_of_mem_range_bdy G hx, ← range_laplacian_eq_range_bdy]
    exact ⟨x, rfl⟩
  have hinj : Function.Injective (augLaplacian G) :=
    LinearMap.ker_eq_bot.mp (ker_augLaplacian_eq_bot hconn)
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((LinearMap.range (bdy G)).equivMapOfInjective (augLaplacian G) hinj).finrank_eq.symm

end GraphLaplacian

end Papers.arxiv_2205_09049
