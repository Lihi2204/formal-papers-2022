module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "All eigenvalues of the power hypergraph and signed subgraphs of a graph",
   arXiv:2209.03709 (v2), https://arxiv.org/abs/2209.03709, DOI:
   https://doi.org/10.1016/j.laa.2023.07.012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.Simple
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Signed Subgraphs and Matrix Eigenpairs

This module builds on the canonical signed simple graph carrier `SimpleGraph.SignedGraph`
(`PaperLib.Combinatorics.SignedGraph.Simple`) to provide subgraph restriction (`signedSubgraph`),
global edge-sign extension (`exists_extend_sign`), matrix-free `finsum` eigenpairs
(`IsMatrixEigenvector`, `IsMatrixEigenvalue`) with bridges to `Matrix.mulVec`, `spectrum`,
`Module.End.HasEigenvalue`, `Matrix.charpoly`, and `SimpleGraph.SignedGraph.spectrumMultiset`,
reality of complex eigenvalues of signed adjacency matrices, and sign-negation symmetries.

## Main declarations

- **Signed subgraphs and edge-sign extension**:
  `Papers.arxiv_2209_03709.signedSubgraph`,
  `Papers.arxiv_2209_03709.signedSubgraph_def`,
  `Papers.arxiv_2209_03709.ground_signedSubgraph`,
  `Papers.arxiv_2209_03709.sign_signedSubgraph`,
  `Papers.arxiv_2209_03709.edgeSign_signedSubgraph`,
  `Papers.arxiv_2209_03709.signedSubgraph_toAllPos`,
  `Papers.arxiv_2209_03709.signedSubgraph_neg`,
  `Papers.arxiv_2209_03709.exists_extend_sign`.
- **Matrix eigenpairs and spectral reality**:
  `Papers.arxiv_2209_03709.IsMatrixEigenvector`,
  `Papers.arxiv_2209_03709.isMatrixEigenvector_def`,
  `Papers.arxiv_2209_03709.isMatrixEigenvector_iff`,
  `Papers.arxiv_2209_03709.IsMatrixEigenvector.toComplex`,
  `Papers.arxiv_2209_03709.isMatrixEigenvector_iff_mulVec`,
  `Papers.arxiv_2209_03709.isMatrixEigenvector_neg_iff`,
  `Papers.arxiv_2209_03709.isMatrixEigenvector_neg_signedGraph_iff`,
  `Papers.arxiv_2209_03709.IsMatrixEigenvalue`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_def`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_iff`,
  `Papers.arxiv_2209_03709.IsMatrixEigenvalue.toComplex`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_iff_mem_spectrum`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_iff_isRoot_charpoly`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_iff_hasEigenvalue`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_neg_iff`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_neg_signedGraph_iff`,
  `Papers.arxiv_2209_03709.isReal_of_isMatrixEigenvalue_complex`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_complex_coe_iff_real`,
  `Papers.arxiv_2209_03709.isReal_of_isMatrixEigenvalue_signedGraph`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_signedGraph_complex_coe_iff_real`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_signedGraph_real_iff_mem_spectrumMultiset`,
  `Papers.arxiv_2209_03709.eq_zero_of_isMatrixEigenvalue_of_subsingleton`,
  `Papers.arxiv_2209_03709.eq_zero_of_isMatrixEigenvalue_signedGraph_of_subsingleton`.

## Source correspondence

Corresponds to Section 1 (lines 137–150, 159) and Section 3.1 (line 219) of
`powergraphsignedR.tex` (`arXiv:2209.03709v2`):
- **Signed graph `(G, π)`, adjacency matrix `A(G_π)`, and subgraphs (lines 137–145, 147–150)**:
  `SimpleGraph.SignedGraph`, `SimpleGraph.SignedGraph.adjMatrix`,
  `Papers.arxiv_2209_03709.signedSubgraph`,
  `Papers.arxiv_2209_03709.exists_extend_sign`.
- **Eigenvalues of `A(G_π)` (line 146)**:
  `Papers.arxiv_2209_03709.IsMatrixEigenvector`,
  `Papers.arxiv_2209_03709.IsMatrixEigenvalue`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_iff_hasEigenvalue`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_iff_mem_spectrum`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_signedGraph_real_iff_mem_spectrumMultiset`.
- **Sign-negation eigenpair and subgraph symmetries (lines 159, 219)**:
  `Papers.arxiv_2209_03709.signedSubgraph_neg`,
  `Papers.arxiv_2209_03709.isMatrixEigenvector_neg_iff`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_neg_iff`,
  `Papers.arxiv_2209_03709.isMatrixEigenvector_neg_signedGraph_iff`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_neg_signedGraph_iff`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2209_03709

open SimpleGraph

section SignedSubgraph

variable {V : Type*}

/-- Restriction of a signed simple graph `S` on `V` to an arbitrary (not necessarily induced)
subgraph `H : S.ground.Subgraph`. -/
@[expose] def signedSubgraph (S : SimpleGraph.SignedGraph V) (H : S.ground.Subgraph) :
    SimpleGraph.SignedGraph H.verts where
  ground := H.coe
  sign e := S.sign ⟨Sym2.map Subtype.val e.1, H.edgeSet_subset (Subgraph.edgeSet_coe.subset e.2)⟩

/-- Definitional expansion of `signedSubgraph`. -/
theorem signedSubgraph_def (S : SimpleGraph.SignedGraph V) (H : S.ground.Subgraph) :
    signedSubgraph S H =
      { ground := H.coe
        sign := fun e ↦
          S.sign ⟨Sym2.map Subtype.val e.1, H.edgeSet_subset (Subgraph.edgeSet_coe.subset e.2)⟩ } :=
  rfl

/-- Underlying graph of `signedSubgraph S H`. -/
@[simp]
theorem ground_signedSubgraph (S : SimpleGraph.SignedGraph V) (H : S.ground.Subgraph) :
    (signedSubgraph S H).ground = H.coe :=
  rfl

/-- Edge-sign assignment of `signedSubgraph S H`. -/
@[simp, grind =]
theorem sign_signedSubgraph (S : SimpleGraph.SignedGraph V) (H : S.ground.Subgraph)
    (e : H.coe.edgeSet) :
    (signedSubgraph S H).sign e =
      S.sign ⟨Sym2.map Subtype.val e.1, H.edgeSet_subset (Subgraph.edgeSet_coe.subset e.2)⟩ :=
  rfl

/-- Adjacent-pair sign of `signedSubgraph S H`. -/
@[simp, grind =]
theorem edgeSign_signedSubgraph (S : SimpleGraph.SignedGraph V) (H : S.ground.Subgraph)
    {u v : H.verts} (h : H.coe.Adj u v) :
    (signedSubgraph S H).edgeSign h = S.edgeSign (H.adj_sub h) :=
  rfl

/-- Restricting the all-positive signed graph `G.toAllPos` to `H` yields `H.coe.toAllPos`. -/
@[simp]
theorem signedSubgraph_toAllPos {G : SimpleGraph V} (H : G.Subgraph) :
    signedSubgraph G.toAllPos H = H.coe.toAllPos := by
  refine SimpleGraph.SignedGraph.ext_edgeSign rfl fun _ _ _ _ ↦ rfl

/-- Negating a signed simple graph `S` commutes with restricting to a subgraph
`H : S.ground.Subgraph`. -/
@[simp]
theorem signedSubgraph_neg (S : SimpleGraph.SignedGraph V) (H : S.ground.Subgraph) :
    signedSubgraph (-S) H = -(signedSubgraph S H) :=
  SimpleGraph.SignedGraph.ext_edgeSign rfl fun _ _ _ _ ↦ rfl

/-- Any edge signature `π` on a subgraph `H : G.Subgraph` extends to a global edge signature
`πG : G.edgeSet → ℤˣ` whose restriction `signedSubgraph ⟨G, πG⟩ H` equals `⟨H.coe, π⟩`. -/
theorem exists_extend_sign {G : SimpleGraph V} (H : G.Subgraph) (π : H.coe.edgeSet → ℤˣ) :
    ∃ πG : G.edgeSet → ℤˣ,
      signedSubgraph ({ ground := G, sign := πG } : SimpleGraph.SignedGraph V) H =
        { ground := H.coe, sign := π } := by
  classical
  refine ⟨fun e ↦
    if h : ∃ e' : H.coe.edgeSet, Sym2.map Subtype.val e'.1 = e.1 then π h.choose else 1, ?_⟩
  refine SimpleGraph.SignedGraph.ext_edgeSign rfl fun u v h₁ h₂ ↦ ?_
  have hex : ∃ e' : H.coe.edgeSet, Sym2.map Subtype.val e'.1 = s(u.1, v.1) :=
    ⟨⟨s(u, v), H.coe.mem_edgeSet.mpr h₁⟩, by simp [Sym2.map_mk]⟩
  have hch : hex.choose = ⟨s(u, v), H.coe.mem_edgeSet.mpr h₁⟩ :=
    Subtype.ext (Sym2.map.injective Subtype.val_injective
      (by simpa [Sym2.map_mk] using hex.choose_spec))
  change (if h : ∃ e' : H.coe.edgeSet, Sym2.map Subtype.val e'.1 = s(u.1, v.1) then
      π h.choose else 1) = π ⟨s(u, v), H.coe.mem_edgeSet.mpr h₂⟩
  rw [dite_eq_left hex, hch]

end SignedSubgraph

section MatrixEigenpairs

variable {V : Type*}

/-- A vector `y : V → R` is an eigenvector of a matrix `A : Matrix V V R` with eigenvalue `β : R`
if `y ≠ 0` and `∑ᶠ j, A i j * y j = β * y i` for every `i : V`. -/
def IsMatrixEigenvector {R : Type*} [CommRing R]
    (A : Matrix V V R) (β : R) (y : V → R) : Prop :=
  y ≠ 0 ∧ ∀ i : V, ∑ᶠ j : V, A i j * y j = β * y i

/-- Definitional expansion of `IsMatrixEigenvector`. -/
theorem isMatrixEigenvector_def {R : Type*} [CommRing R]
    (A : Matrix V V R) (β : R) (y : V → R) :
    IsMatrixEigenvector A β y = (y ≠ 0 ∧ ∀ i : V, ∑ᶠ j : V, A i j * y j = β * y i) := by
  rfl

/-- Characterization of `IsMatrixEigenvector`. -/
@[simp, grind =]
theorem isMatrixEigenvector_iff {R : Type*} [CommRing R]
    (A : Matrix V V R) (β : R) (y : V → R) :
    IsMatrixEigenvector A β y ↔ y ≠ 0 ∧ ∀ i : V, ∑ᶠ j : V, A i j * y j = β * y i := by
  rfl

/-- Over `[Fintype V]`, `IsMatrixEigenvector A β y` coincides with `y ≠ 0 ∧ A *ᵥ y = β • y`. -/
theorem isMatrixEigenvector_iff_mulVec [Fintype V] {R : Type*} [CommRing R]
    (A : Matrix V V R) (β : R) (y : V → R) :
    IsMatrixEigenvector A β y ↔ y ≠ 0 ∧ A *ᵥ y = β • y := by
  rw [isMatrixEigenvector_iff, and_congr_right_iff]
  intro _
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [finsum_eq_sum_of_fintype]
  rfl

/-- Negating both a matrix `A` and scalar `β` preserves the eigenvector relation
`IsMatrixEigenvector`. -/
theorem isMatrixEigenvector_neg_iff {R : Type*} [CommRing R]
    (A : Matrix V V R) (β : R) (y : V → R) :
    IsMatrixEigenvector (-A) (-β) y ↔ IsMatrixEigenvector A β y := by
  rw [isMatrixEigenvector_iff, isMatrixEigenvector_iff, and_congr_right_iff]
  intro _
  refine forall_congr' fun i ↦ ?_
  have hsum : (∑ᶠ j : V, (-A) i j * y j) = -∑ᶠ j : V, A i j * y j := by
    have hfun : (fun j : V ↦ (-A) i j * y j) = fun j : V ↦ -(A i j * y j) := by
      funext j
      rw [Matrix.neg_apply, neg_mul]
    rw [hfun, finsum_neg_distrib]
  rw [hsum, neg_mul, neg_inj]

/-- `y` is an eigenvector of `(-S).adjMatrix R` for `-β` iff `y` is an eigenvector of
`S.adjMatrix R` for `β`. -/
theorem isMatrixEigenvector_neg_signedGraph_iff {R : Type*} [CommRing R]
    (S : SimpleGraph.SignedGraph V) (β : R) (y : V → R) :
    IsMatrixEigenvector ((-S).adjMatrix R) (-β) y ↔ IsMatrixEigenvector (S.adjMatrix R) β y := by
  rw [S.adjMatrix_neg R]
  exact isMatrixEigenvector_neg_iff (S.adjMatrix R) β y

/-- Lifting a real eigenvector `y` of `A : Matrix V V ℝ` to `ℂ` yields a complex eigenvector of
`A.map Complex.ofReal`. -/
theorem IsMatrixEigenvector.toComplex [Finite V] {A : Matrix V V ℝ} {β : ℝ} {y : V → ℝ}
    (hy : IsMatrixEigenvector A β y) :
    IsMatrixEigenvector (A.map Complex.ofReal) (β : ℂ) (fun i ↦ (y i : ℂ)) := by
  cases nonempty_fintype V
  rw [isMatrixEigenvector_iff] at hy ⊢
  refine ⟨?_, fun i ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy.1
    exact Function.ne_iff.mpr ⟨i₀, Complex.ofReal_ne_zero.mpr hi₀⟩
  · have hrow := congrArg Complex.ofReal (hy.2 i)
    simp only [finsum_eq_sum_of_fintype, Complex.ofReal_sum, Complex.ofReal_mul,
      Matrix.map_apply] at hrow ⊢
    exact hrow

/-- A scalar `β : R` is an eigenvalue of `A : Matrix V V R` if `A` admits an `R`-valued
eigenvector for `β`. -/
def IsMatrixEigenvalue {R : Type*} [CommRing R]
    (A : Matrix V V R) (β : R) : Prop :=
  ∃ y : V → R, IsMatrixEigenvector A β y

/-- Definitional expansion of `IsMatrixEigenvalue`. -/
theorem isMatrixEigenvalue_def {R : Type*} [CommRing R]
    (A : Matrix V V R) (β : R) :
    IsMatrixEigenvalue A β = ∃ y : V → R, IsMatrixEigenvector A β y := by
  rfl

/-- Characterization of `IsMatrixEigenvalue`. -/
@[grind =]
theorem isMatrixEigenvalue_iff {R : Type*} [CommRing R]
    (A : Matrix V V R) (β : R) :
    IsMatrixEigenvalue A β ↔ ∃ y : V → R, IsMatrixEigenvector A β y := by
  rfl

/-- Lifting a real eigenvalue `β` of `A : Matrix V V ℝ` to `ℂ` yields a complex eigenvalue of
`A.map Complex.ofReal`. -/
theorem IsMatrixEigenvalue.toComplex [Finite V] {A : Matrix V V ℝ} {β : ℝ}
    (h : IsMatrixEigenvalue A β) :
    IsMatrixEigenvalue (A.map Complex.ofReal) (β : ℂ) :=
  let ⟨_, hy⟩ := h
  ⟨_, hy.toComplex⟩

/-- Over a field `K`, `IsMatrixEigenvalue A β` holds iff `β ∈ spectrum K A`. -/
theorem isMatrixEigenvalue_iff_mem_spectrum [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] (A : Matrix V V K) (β : K) :
    IsMatrixEigenvalue A β ↔ β ∈ spectrum K A := by
  simp_rw [isMatrixEigenvalue_def, isMatrixEigenvector_iff_mulVec,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]

/-- Over a field `K`, `IsMatrixEigenvalue A β` holds iff `β` is a root of `A.charpoly`. -/
theorem isMatrixEigenvalue_iff_isRoot_charpoly [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] (A : Matrix V V K) (β : K) :
    IsMatrixEigenvalue A β ↔ Polynomial.IsRoot A.charpoly β := by
  rw [isMatrixEigenvalue_iff_mem_spectrum, Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- Over a field `K`, `IsMatrixEigenvalue A β` coincides with
`Module.End.HasEigenvalue A.toLin' β`. -/
theorem isMatrixEigenvalue_iff_hasEigenvalue [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] (A : Matrix V V K) (β : K) :
    IsMatrixEigenvalue A β ↔ Module.End.HasEigenvalue A.toLin' β := by
  rw [isMatrixEigenvalue_iff_mem_spectrum, ← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]

/-- Negating both a matrix `A` and scalar `β` preserves the eigenvalue relation
`IsMatrixEigenvalue`. -/
theorem isMatrixEigenvalue_neg_iff {R : Type*} [CommRing R] (A : Matrix V V R) (β : R) :
    IsMatrixEigenvalue (-A) (-β) ↔ IsMatrixEigenvalue A β := by
  rw [isMatrixEigenvalue_iff, isMatrixEigenvalue_iff]
  exact exists_congr fun y ↦ isMatrixEigenvector_neg_iff A β y

/-- `-β` is an eigenvalue of `(-S).adjMatrix R` iff `β` is an eigenvalue of `S.adjMatrix R`. -/
theorem isMatrixEigenvalue_neg_signedGraph_iff {R : Type*} [CommRing R]
    (S : SimpleGraph.SignedGraph V) (β : R) :
    IsMatrixEigenvalue ((-S).adjMatrix R) (-β) ↔ IsMatrixEigenvalue (S.adjMatrix R) β := by
  rw [S.adjMatrix_neg R]
  exact isMatrixEigenvalue_neg_iff (S.adjMatrix R) β

/-- Every complex eigenvalue of the complexification of a real symmetric matrix is real
(`β.im = 0`). -/
theorem isReal_of_isMatrixEigenvalue_complex [Finite V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    {β : ℂ} (h : IsMatrixEigenvalue (A.map Complex.ofReal) β) :
    β.im = 0 := by
  cases nonempty_fintype V
  obtain ⟨y, hy⟩ := h
  rw [isMatrixEigenvector_iff_mulVec] at hy
  obtain ⟨hy_ne, hy_eq⟩ := hy
  have hHerm : (A.map Complex.ofReal).IsHermitian := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hA.eq i) j)
    simpa [Matrix.IsSymm, Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij
  have him : Complex.im (star y ⬝ᵥ (A.map Complex.ofReal) *ᵥ y) = 0 :=
    hHerm.im_star_dotProduct_mulVec_self y
  have hnorm : (∑ i : V, Complex.normSq (y i)) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
    exact ne_of_gt (Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (y i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩)
  have hdot : star y ⬝ᵥ y = ((∑ i : V, Complex.normSq (y i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj]
  rw [hy_eq, dotProduct_smul, smul_eq_mul, hdot, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add, mul_eq_zero] at him
  exact him.resolve_right hnorm

/-- A real number `β : ℝ` is a complex eigenvalue of `A.map Complex.ofReal` iff it is a real
eigenvalue of `A`. -/
theorem isMatrixEigenvalue_complex_coe_iff_real [Finite V] (A : Matrix V V ℝ) (β : ℝ) :
    IsMatrixEigenvalue (A.map Complex.ofReal) (β : ℂ) ↔ IsMatrixEigenvalue A β := by
  cases nonempty_fintype V
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h.toComplex⟩
  have hmap : A.map Complex.ofRealHom = A.map Complex.ofReal := rfl
  rw [isMatrixEigenvalue_iff_isRoot_charpoly, ← hmap, Matrix.charpoly_map] at h
  rw [isMatrixEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot]
  have hev : Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom β) A.charpoly =
      Complex.ofRealHom (Polynomial.eval β A.charpoly) := by
    have h1 := (Polynomial.hom_eval₂ A.charpoly (RingHom.id ℝ) Complex.ofRealHom β).symm
    simpa only [RingHom.comp_id, Polynomial.eval₂_id] using h1
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← Complex.ofRealHom_eq_coe, hev,
    Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at h
  exact h

/-- Every complex eigenvalue of `S.adjMatrix ℂ` for `S : SimpleGraph.SignedGraph V` is real
(`β.im = 0`). -/
theorem isReal_of_isMatrixEigenvalue_signedGraph [Finite V] (S : SimpleGraph.SignedGraph V)
    {β : ℂ} (h : IsMatrixEigenvalue (S.adjMatrix ℂ) β) :
    β.im = 0 := by
  have hmap : (S.adjMatrix ℝ).map Complex.ofReal = S.adjMatrix ℂ :=
    S.map_adjMatrix Complex.ofRealHom
  rw [← hmap] at h
  exact isReal_of_isMatrixEigenvalue_complex (S.isSymm_adjMatrix ℝ) h

/-- A real number `β : ℝ` is a complex eigenvalue of `S.adjMatrix ℂ` iff it is a real eigenvalue of
`S.adjMatrix ℝ`. -/
theorem isMatrixEigenvalue_signedGraph_complex_coe_iff_real [Finite V]
    (S : SimpleGraph.SignedGraph V) (β : ℝ) :
    IsMatrixEigenvalue (S.adjMatrix ℂ) (β : ℂ) ↔ IsMatrixEigenvalue (S.adjMatrix ℝ) β := by
  have hmap : (S.adjMatrix ℝ).map Complex.ofReal = S.adjMatrix ℂ :=
    S.map_adjMatrix Complex.ofRealHom
  rw [← hmap]
  exact isMatrixEigenvalue_complex_coe_iff_real (S.adjMatrix ℝ) β

/-- A real number `β : ℝ` is a real eigenvalue of `S.adjMatrix ℝ` iff `β ∈ S.spectrumMultiset`. -/
theorem isMatrixEigenvalue_signedGraph_real_iff_mem_spectrumMultiset [Fintype V]
    (S : SimpleGraph.SignedGraph V) (β : ℝ) :
    IsMatrixEigenvalue (S.adjMatrix ℝ) β ↔ β ∈ S.spectrumMultiset := by
  classical
  rw [isMatrixEigenvalue_iff_isRoot_charpoly, S.spectrumMultiset_def, S.charpoly_eq_charpoly,
    Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]

/-- On a subsingleton vertex type, the only possible eigenvalue of a zero-diagonal matrix over a
commutative ring with no zero divisors is `0`. -/
theorem eq_zero_of_isMatrixEigenvalue_of_subsingleton [Subsingleton V]
    {R : Type*} [CommRing R] [NoZeroDivisors R] {A : Matrix V V R}
    (hdiag : ∀ i : V, A i i = 0) {β : R} (h : IsMatrixEigenvalue A β) :
    β = 0 := by
  obtain ⟨y, hy⟩ := h
  rw [isMatrixEigenvector_iff] at hy
  obtain ⟨hy_ne, hy_eq⟩ := hy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
  have hrow := hy_eq i₀
  have hzero : ∑ᶠ j : V, A i₀ j * y j = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
    rw [Subsingleton.elim j i₀, hdiag i₀, zero_mul]
  rw [hzero] at hrow
  exact (mul_eq_zero.mp hrow.symm).resolve_right hi₀

/-- On a subsingleton vertex type, the only possible eigenvalue of `S.adjMatrix R` over a
commutative ring with no zero divisors is `0`. -/
theorem eq_zero_of_isMatrixEigenvalue_signedGraph_of_subsingleton [Subsingleton V]
    (S : SimpleGraph.SignedGraph V) {R : Type*} [CommRing R] [NoZeroDivisors R] {β : R}
    (h : IsMatrixEigenvalue (S.adjMatrix R) β) :
    β = 0 :=
  eq_zero_of_isMatrixEigenvalue_of_subsingleton (S.adjMatrix_apply_self R) h

end MatrixEigenpairs

end Papers.arxiv_2209_03709
