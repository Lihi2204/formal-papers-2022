module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A. V., "On the distance
   spectrum and distance-based topological indices of central vertex-edge join of three graphs",
   arXiv:2210.01497v1, https://arxiv.org/abs/2210.01497v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2210_01497.CentralJoin

import PaperLib.LinearAlgebra.Matrix.EquitablePartition
import Papers.arxiv_2210_01497.LineGraphSpectrum

/-!
# Distance Spectrum of the Central Vertex-Edge Join (`arXiv:2210.01497v1`)

This module formalizes the distance-spectral definitions of Section 1, the explicit `12`-vertex
example graph of Figure 1.1, and the distance spectrum formula of Section 2 (Theorem 2.2) from
Haritha T and Chithra A. V., *On the distance spectrum and distance-based topological indices of
central vertex-edge join of three graphs* (`arXiv:2210.01497v1`).

## Main declarations

- **Section 1 distance eigenvalues, distance energy, cospectrality, and equienergeticity**:
  `Papers.arxiv_2210_01497.distanceEigenvalues`, `Papers.arxiv_2210_01497.distanceEigenvalues_def`,
  `Papers.arxiv_2210_01497.distanceEigenvalues_antitone`,
  `Papers.arxiv_2210_01497.roots_charpoly_distanceMatrix_real`,
  `Papers.arxiv_2210_01497.charpoly_distanceMatrix_real_eq_prod`,
  `Papers.arxiv_2210_01497.Iso.charpoly_distanceMatrix_eq`,
  `Papers.arxiv_2210_01497.Iso.distanceEigenvalues_eq`,
  `Papers.arxiv_2210_01497.distanceEnergy`, `Papers.arxiv_2210_01497.distanceEnergy_def`,
  `Papers.arxiv_2210_01497.distanceEnergy_nonneg`,
  `Papers.arxiv_2210_01497.distanceEnergy_eq_isHermitian_energy`,
  `Papers.arxiv_2210_01497.distanceEnergy_eq_charpolyEnergy`,
  `Papers.arxiv_2210_01497.Iso.distanceEnergy_eq`,
  `Papers.arxiv_2210_01497.IsDistCospectral`, `Papers.arxiv_2210_01497.isDistCospectral_def`,
  `Papers.arxiv_2210_01497.isDistCospectral_iff`, `Papers.arxiv_2210_01497.IsDistCospectral.symm`,
  `Papers.arxiv_2210_01497.IsDistEquienergetic`,
  `Papers.arxiv_2210_01497.isDistEquienergetic_def`,
  `Papers.arxiv_2210_01497.isDistEquienergetic_iff`,
  `Papers.arxiv_2210_01497.IsDistEquienergetic.symm`,
  `Papers.arxiv_2210_01497.IsDistCospectral.isDistEquienergetic`.
- **Figure 1.1 (`C₄^C ▷ (K₂^V ∪ K₂^E)`)**:
  `Papers.arxiv_2210_01497.fig11Edges`, `Papers.arxiv_2210_01497.fig11Edges_def`,
  `Papers.arxiv_2210_01497.fig11Graph`, `Papers.arxiv_2210_01497.fig11Graph_def`,
  `Papers.arxiv_2210_01497.instDecidableRelFig11GraphAdj`,
  `Papers.arxiv_2210_01497.card_edgeFinset_fig11Graph`,
  `Papers.arxiv_2210_01497.fig11IsoCentralVertexEdgeJoin`.
- **Equitable quotient matrix and quadratic factor for the CVE-join**:
  `Papers.arxiv_2210_01497.cveQuotientMatrix`, `Papers.arxiv_2210_01497.cveQuotientMatrix_def`,
  `Papers.arxiv_2210_01497.cveQuotientMatrix_apply`,
  `Papers.arxiv_2210_01497.cveQuadraticFactor`,
  `Papers.arxiv_2210_01497.cveQuadraticFactor_def`, `Papers.arxiv_2210_01497.cveQuadPlusRoot`,
  `Papers.arxiv_2210_01497.cveQuadPlusRoot_def`, `Papers.arxiv_2210_01497.cveQuadMinusRoot`,
  `Papers.arxiv_2210_01497.cveQuadMinusRoot_def`,
  `Papers.arxiv_2210_01497.cveQuadraticFactor_discriminant_nonneg`,
  `Papers.arxiv_2210_01497.cveQuadraticFactor_eq_mul`,
  `Papers.arxiv_2210_01497.roots_cveQuadraticFactor`.
- **Distance characteristic polynomial and spectrum of the CVE-join (Theorem 2.2)**:
  `Papers.arxiv_2210_01497.splits_charpoly_cveQuotientMatrix`,
  `Papers.arxiv_2210_01497.charpoly_distanceMatrix_centralVertexEdgeJoin_mul_X_add_two_pow`,
  `Papers.arxiv_2210_01497.charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le`,
  `Papers.arxiv_2210_01497.roots_charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le`.
- **Boundary case `k₁ = 1` (`K₂`)**:
  `Papers.arxiv_2210_01497.charpoly_distanceMatrix_centralVertexEdgeJoin_top_fin_two`,
  `Papers.arxiv_2210_01497.count_neg_two_roots_distanceMatrix_centralVertexEdgeJoin_top_fin_two`,
  `Papers.arxiv_2210_01497.counterexample_centralVertexEdgeJoin_top_fin_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.01497v1`, 2022-10-04):
- Section 1 (lines 103, 147): `Papers.arxiv_2210_01497.distanceEigenvalues`,
  `Papers.arxiv_2210_01497.distanceEnergy`, `Papers.arxiv_2210_01497.IsDistCospectral`,
  `Papers.arxiv_2210_01497.IsDistEquienergetic`.
- Section 1, Figure 1.1 (lines 109–144): `Papers.arxiv_2210_01497.fig11Graph`,
  `Papers.arxiv_2210_01497.card_edgeFinset_fig11Graph`,
  `Papers.arxiv_2210_01497.fig11IsoCentralVertexEdgeJoin`.
- Section 2, Theorem 2.2 (lines 205–260): `Papers.arxiv_2210_01497.cveQuotientMatrix`,
  `Papers.arxiv_2210_01497.cveQuadraticFactor`, `Papers.arxiv_2210_01497.cveQuadPlusRoot`,
  `Papers.arxiv_2210_01497.cveQuadMinusRoot`,
  `Papers.arxiv_2210_01497.splits_charpoly_cveQuotientMatrix`,
  `Papers.arxiv_2210_01497.charpoly_distanceMatrix_centralVertexEdgeJoin_mul_X_add_two_pow`,
  `Papers.arxiv_2210_01497.charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le`,
  `Papers.arxiv_2210_01497.roots_charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le`.
-/

@[expose] public section

open Finset
open scoped Matrix Polynomial

namespace Papers.arxiv_2210_01497

open SimpleGraph

/-! ### 1. Distance Eigenvalues, Distance Energy, Cospectrality, and Equienergeticity -/

section DistanceSpectralConcepts

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The real distance eigenvalues of a finite simple graph `G`, indexed in nonincreasing order by
`Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def distanceEigenvalues (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀

/-- Definitional expansion of `distanceEigenvalues`. -/
theorem distanceEigenvalues_def (G : SimpleGraph V) :
    distanceEigenvalues G = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ := rfl

/-- The real distance eigenvalue tuple `distanceEigenvalues G` is antitone (nonincreasing). -/
theorem distanceEigenvalues_antitone (G : SimpleGraph V) : Antitone (distanceEigenvalues G) :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀_antitone

/-- The multiset of real roots of `(G.distanceMatrix ℝ).charpoly` coincides with the multiset of
entries of `distanceEigenvalues G`. -/
theorem roots_charpoly_distanceMatrix_real (G : SimpleGraph V) :
    (G.distanceMatrix ℝ).charpoly.roots =
      Multiset.map (distanceEigenvalues G) Finset.univ.val := by
  simpa [distanceEigenvalues_def] using
    (G.isHermitian_distanceMatrix ℝ).roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `(G.distanceMatrix ℝ).charpoly` over `ℝ` into its real distance
eigenvalues. -/
theorem charpoly_distanceMatrix_real_eq_prod (G : SimpleGraph V) :
    (G.distanceMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (distanceEigenvalues G i)) := by
  rw [(G.isHermitian_distanceMatrix ℝ).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- Isomorphic finite simple graphs have equal monic distance characteristic polynomials over every
commutative ring `R`. -/
theorem Iso.charpoly_distanceMatrix_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).charpoly = (H.distanceMatrix R).charpoly := by
  rw [← e.reindex_distanceMatrix R, Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal ordered real distance eigenvalue tuples up to
`finCongr` along the cardinality equivalence. -/
theorem Iso.distanceEigenvalues_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    distanceEigenvalues G =
      distanceEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn (distanceEigenvalues G) = List.ofFn (distanceEigenvalues H) := by
    rw [distanceEigenvalues_def, distanceEigenvalues_def,
      ← (G.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      Iso.charpoly_distanceMatrix_eq e ℝ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (distanceEigenvalues H) (Fin.ext rfl))

/-- The **distance energy** `E_D(G) = ∑ i, |μᵢ(G)|` of a finite simple graph `G`, defined as the
sum of the absolute values of its real distance eigenvalues. -/
noncomputable def distanceEnergy (G : SimpleGraph V) : ℝ :=
  ∑ i : Fin (Fintype.card V), |distanceEigenvalues G i|

/-- Definitional expansion of `distanceEnergy`. -/
theorem distanceEnergy_def (G : SimpleGraph V) :
    distanceEnergy G = ∑ i : Fin (Fintype.card V), |distanceEigenvalues G i| := rfl

/-- The distance energy of any finite simple graph is nonnegative. -/
theorem distanceEnergy_nonneg (G : SimpleGraph V) : 0 ≤ distanceEnergy G :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The distance energy `distanceEnergy G` equals the Hermitian matrix energy of
`G.distanceMatrix ℝ`. -/
theorem distanceEnergy_eq_isHermitian_energy (G : SimpleGraph V) :
    distanceEnergy G = (G.isHermitian_distanceMatrix ℝ).energy := by
  rw [distanceEnergy_def, distanceEigenvalues_def,
    (G.isHermitian_distanceMatrix ℝ).energy_eq_sum_eigenvalues₀]

/-- The distance energy `distanceEnergy G` equals the characteristic-polynomial energy of
`G.distanceMatrix ℝ`. -/
theorem distanceEnergy_eq_charpolyEnergy (G : SimpleGraph V) :
    distanceEnergy G = (G.distanceMatrix ℝ).charpolyEnergy := by
  rw [distanceEnergy_eq_isHermitian_energy G,
    (G.isHermitian_distanceMatrix ℝ).energy_eq_charpolyEnergy]

/-- Isomorphic finite simple graphs have equal distance energy. -/
theorem Iso.distanceEnergy_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    distanceEnergy G = distanceEnergy H := by
  rw [distanceEnergy_eq_charpolyEnergy, distanceEnergy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_of_charpoly_eq (Iso.charpoly_distanceMatrix_eq e ℝ)]

/-- Two finite simple graphs `G` and `H` are **distance-cospectral** (`D`-cospectral) if they have
the same order, are non-isomorphic, and have equal real distance characteristic polynomials. -/
def IsDistCospectral (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧
    (G.distanceMatrix ℝ).charpoly = (H.distanceMatrix ℝ).charpoly

/-- Definitional expansion of `IsDistCospectral`. -/
theorem isDistCospectral_def (G : SimpleGraph V) (H : SimpleGraph W) :
    IsDistCospectral G H ↔
      Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧
        (G.distanceMatrix ℝ).charpoly = (H.distanceMatrix ℝ).charpoly := Iff.rfl

@[simp, grind =]
theorem isDistCospectral_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    IsDistCospectral G H ↔
      Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧
        (G.distanceMatrix ℝ).charpoly = (H.distanceMatrix ℝ).charpoly := Iff.rfl

/-- Symmetry of `IsDistCospectral`. -/
theorem IsDistCospectral.symm {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsDistCospectral G H) : IsDistCospectral H G :=
  ⟨h.1.symm, ⟨fun e ↦ h.2.1.false e.symm⟩, h.2.2.symm⟩

/-- Two finite simple graphs `G` and `H` are **distance-equienergetic** (`D`-equienergetic) if they
have the same order and equal distance energy. -/
def IsDistEquienergetic (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Fintype.card V = Fintype.card W ∧ distanceEnergy G = distanceEnergy H

/-- Definitional expansion of `IsDistEquienergetic`. -/
theorem isDistEquienergetic_def (G : SimpleGraph V) (H : SimpleGraph W) :
    IsDistEquienergetic G H ↔
      Fintype.card V = Fintype.card W ∧ distanceEnergy G = distanceEnergy H := Iff.rfl

@[simp, grind =]
theorem isDistEquienergetic_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    IsDistEquienergetic G H ↔
      Fintype.card V = Fintype.card W ∧ distanceEnergy G = distanceEnergy H := Iff.rfl

/-- Symmetry of `IsDistEquienergetic`. -/
theorem IsDistEquienergetic.symm {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsDistEquienergetic G H) : IsDistEquienergetic H G :=
  ⟨h.1.symm, h.2.symm⟩

/-- Every pair of distance-cospectral finite simple graphs is distance-equienergetic. -/
theorem IsDistCospectral.isDistEquienergetic {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsDistCospectral G H) : IsDistEquienergetic G H := by
  refine ⟨h.1, ?_⟩
  rw [distanceEnergy_eq_charpolyEnergy, distanceEnergy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_of_charpoly_eq h.2.2]

end DistanceSpectralConcepts

/-! ### 2. Concrete Example Graph (`C₄^C ▷ (K₂^V ∪ K₂^E)`) -/

section Figure11

/-- The explicit `28`-element unordered-pair finset on `Fin 12` encoding the `28` drawn edges of
`C₄^C ▷ (K₂^V ∪ K₂^E)`, where vertex `i : Fin 12` represents node `i.val + 1`. -/
def fig11Edges : Finset (Sym2 (Fin 12)) :=
  { s(9, 0), s(0, 4), s(4, 2), s(2, 5), s(5, 3), s(3, 6), s(6, 1), s(1, 7), s(7, 0),
    s(0, 8), s(8, 9), s(9, 1), s(1, 8), s(0, 3), s(2, 1), s(4, 11),
    s(2, 8), s(8, 3), s(9, 2), s(3, 9),
    s(6, 10), s(10, 11), s(11, 5), s(5, 10), s(10, 7), s(7, 11), s(10, 4), s(11, 6) }

/-- Definitional expansion of `SimpleGraph.fig11Edges`. -/
theorem fig11Edges_def :
    fig11Edges =
      { s(9, 0), s(0, 4), s(4, 2), s(2, 5), s(5, 3), s(3, 6), s(6, 1), s(1, 7), s(7, 0),
        s(0, 8), s(8, 9), s(9, 1), s(1, 8), s(0, 3), s(2, 1), s(4, 11),
        s(2, 8), s(8, 3), s(9, 2), s(3, 9),
        s(6, 10), s(10, 11), s(11, 5), s(5, 10), s(10, 7), s(7, 11), s(10, 4), s(11, 6) } := rfl

/-- The `12`-vertex, `28`-edge simple graph on `Fin 12` with edge set `SimpleGraph.fig11Edges`,
where vertex `i : Fin 12` corresponds to node `i.val + 1`. -/
def fig11Graph : SimpleGraph (Fin 12) where
  Adj u v := s(u, v) ∈ fig11Edges
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Defining adjacency characterization of `SimpleGraph.fig11Graph`. -/
theorem fig11Graph_def (u v : Fin 12) : fig11Graph.Adj u v ↔ s(u, v) ∈ fig11Edges := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.fig11Graph`. -/
instance instDecidableRelFig11GraphAdj : DecidableRel fig11Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ fig11Edges))

/-- The graph `SimpleGraph.fig11Graph` has exactly `28` edges. -/
theorem card_edgeFinset_fig11Graph : #fig11Graph.edgeFinset = 28 := by decide

/-- Explicit graph isomorphism identifying `SimpleGraph.fig11Graph` with
`centralVertexEdgeJoin (cycleGraph 4) (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))`. -/
def fig11IsoCentralVertexEdgeJoin :
    fig11Graph ≃g
      centralVertexEdgeJoin (cycleGraph 4) (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) where
  toFun
    | ⟨0, _⟩ => .inl (.inl 0)
    | ⟨1, _⟩ => .inl (.inl 3)
    | ⟨2, _⟩ => .inl (.inl 1)
    | ⟨3, _⟩ => .inl (.inl 2)
    | ⟨4, _⟩ => .inl (.inr ⟨s(0, 1), by decide⟩)
    | ⟨5, _⟩ => .inl (.inr ⟨s(1, 2), by decide⟩)
    | ⟨6, _⟩ => .inl (.inr ⟨s(2, 3), by decide⟩)
    | ⟨7, _⟩ => .inl (.inr ⟨s(3, 0), by decide⟩)
    | ⟨8, _⟩ => .inr (.inl 0)
    | ⟨9, _⟩ => .inr (.inl 1)
    | ⟨10, _⟩ => .inr (.inr 0)
    | ⟨11, _⟩ => .inr (.inr 1)
  invFun
    | .inl (.inl ⟨0, _⟩) => 0
    | .inl (.inl ⟨1, _⟩) => 2
    | .inl (.inl ⟨2, _⟩) => 3
    | .inl (.inl ⟨3, _⟩) => 1
    | .inl (.inr e) =>
      if (0 : Fin 4) ∈ (e : Sym2 (Fin 4)) then
        if (1 : Fin 4) ∈ (e : Sym2 (Fin 4)) then 4 else 7
      else
        if (1 : Fin 4) ∈ (e : Sym2 (Fin 4)) then 5 else 6
    | .inr (.inl ⟨0, _⟩) => 8
    | .inr (.inl ⟨1, _⟩) => 9
    | .inr (.inr ⟨0, _⟩) => 10
    | .inr (.inr ⟨1, _⟩) => 11
  left_inv i := by revert i; decide
  right_inv := by
    rintro ((u | ⟨e, he⟩) | (v | w))
    · revert u; decide
    · induction e using Sym2.ind with
      | _ a b =>
        have hab : a - b = 1 ∨ b - a = 1 := (cycleGraph_adj (n := 2)).mp he
        dsimp only
        revert hab
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Sym2.mem_iff,
            Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
            Subtype.mk.injEq] <;>
          decide
    · revert v; decide
    · revert w; decide
  map_rel_iff' := by intro a b; revert a b; decide

end Figure11

/-! ### 3. Equitable Quotient Matrix and Quadratic Factor for the CVE-Join -/

section QuotientAndQuadratic

/-- The `4 × 4` equitable quotient matrix `M` of the distance matrix of
`centralVertexEdgeJoin G₁ G₂ G₃` on the four vertex blocks `(V₁, I₁, V₂, V₃)`. -/
def cveQuotientMatrix (n₁ m₁ k₁ n₂ k₂ n₃ k₃ : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (n₁ : ℝ) - 1 + (k₁ : ℝ)
    | ⟨0, _⟩, ⟨1, _⟩ => 2 * (m₁ : ℝ) - (k₁ : ℝ)
    | ⟨0, _⟩, ⟨2, _⟩ => (n₂ : ℝ)
    | ⟨0, _⟩, ⟨3, _⟩ => 2 * (n₃ : ℝ)
    | ⟨1, _⟩, ⟨0, _⟩ => 2 * (n₁ : ℝ) - 2
    | ⟨1, _⟩, ⟨1, _⟩ => 2 * (m₁ : ℝ) - 2
    | ⟨1, _⟩, ⟨2, _⟩ => 2 * (n₂ : ℝ)
    | ⟨1, _⟩, ⟨3, _⟩ => (n₃ : ℝ)
    | ⟨2, _⟩, ⟨0, _⟩ => (n₁ : ℝ)
    | ⟨2, _⟩, ⟨1, _⟩ => 2 * (m₁ : ℝ)
    | ⟨2, _⟩, ⟨2, _⟩ => 2 * (n₂ : ℝ) - (k₂ : ℝ) - 2
    | ⟨2, _⟩, ⟨3, _⟩ => 3 * (n₃ : ℝ)
    | ⟨3, _⟩, ⟨0, _⟩ => 2 * (n₁ : ℝ)
    | ⟨3, _⟩, ⟨1, _⟩ => (m₁ : ℝ)
    | ⟨3, _⟩, ⟨2, _⟩ => 3 * (n₂ : ℝ)
    | ⟨3, _⟩, ⟨3, _⟩ => 2 * (n₃ : ℝ) - (k₃ : ℝ) - 2

/-- Definitional expansion of `SimpleGraph.cveQuotientMatrix`. -/
theorem cveQuotientMatrix_def (n₁ m₁ k₁ n₂ k₂ n₃ k₃ : ℕ) :
    cveQuotientMatrix n₁ m₁ k₁ n₂ k₂ n₃ k₃ =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (n₁ : ℝ) - 1 + (k₁ : ℝ)
        | ⟨0, _⟩, ⟨1, _⟩ => 2 * (m₁ : ℝ) - (k₁ : ℝ)
        | ⟨0, _⟩, ⟨2, _⟩ => (n₂ : ℝ)
        | ⟨0, _⟩, ⟨3, _⟩ => 2 * (n₃ : ℝ)
        | ⟨1, _⟩, ⟨0, _⟩ => 2 * (n₁ : ℝ) - 2
        | ⟨1, _⟩, ⟨1, _⟩ => 2 * (m₁ : ℝ) - 2
        | ⟨1, _⟩, ⟨2, _⟩ => 2 * (n₂ : ℝ)
        | ⟨1, _⟩, ⟨3, _⟩ => (n₃ : ℝ)
        | ⟨2, _⟩, ⟨0, _⟩ => (n₁ : ℝ)
        | ⟨2, _⟩, ⟨1, _⟩ => 2 * (m₁ : ℝ)
        | ⟨2, _⟩, ⟨2, _⟩ => 2 * (n₂ : ℝ) - (k₂ : ℝ) - 2
        | ⟨2, _⟩, ⟨3, _⟩ => 3 * (n₃ : ℝ)
        | ⟨3, _⟩, ⟨0, _⟩ => 2 * (n₁ : ℝ)
        | ⟨3, _⟩, ⟨1, _⟩ => (m₁ : ℝ)
        | ⟨3, _⟩, ⟨2, _⟩ => 3 * (n₂ : ℝ)
        | ⟨3, _⟩, ⟨3, _⟩ => 2 * (n₃ : ℝ) - (k₃ : ℝ) - 2 := rfl

@[simp, grind =]
theorem cveQuotientMatrix_apply (n₁ m₁ k₁ n₂ k₂ n₃ k₃ : ℕ) (i j : Fin 4) :
    cveQuotientMatrix n₁ m₁ k₁ n₂ k₂ n₃ k₃ i j =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (n₁ : ℝ) - 1 + (k₁ : ℝ)
      | ⟨0, _⟩, ⟨1, _⟩ => 2 * (m₁ : ℝ) - (k₁ : ℝ)
      | ⟨0, _⟩, ⟨2, _⟩ => (n₂ : ℝ)
      | ⟨0, _⟩, ⟨3, _⟩ => 2 * (n₃ : ℝ)
      | ⟨1, _⟩, ⟨0, _⟩ => 2 * (n₁ : ℝ) - 2
      | ⟨1, _⟩, ⟨1, _⟩ => 2 * (m₁ : ℝ) - 2
      | ⟨1, _⟩, ⟨2, _⟩ => 2 * (n₂ : ℝ)
      | ⟨1, _⟩, ⟨3, _⟩ => (n₃ : ℝ)
      | ⟨2, _⟩, ⟨0, _⟩ => (n₁ : ℝ)
      | ⟨2, _⟩, ⟨1, _⟩ => 2 * (m₁ : ℝ)
      | ⟨2, _⟩, ⟨2, _⟩ => 2 * (n₂ : ℝ) - (k₂ : ℝ) - 2
      | ⟨2, _⟩, ⟨3, _⟩ => 3 * (n₃ : ℝ)
      | ⟨3, _⟩, ⟨0, _⟩ => 2 * (n₁ : ℝ)
      | ⟨3, _⟩, ⟨1, _⟩ => (m₁ : ℝ)
      | ⟨3, _⟩, ⟨2, _⟩ => 3 * (n₂ : ℝ)
      | ⟨3, _⟩, ⟨3, _⟩ => 2 * (n₃ : ℝ) - (k₃ : ℝ) - 2 := rfl

/-- The monic quadratic polynomial `X² + (3 - θ) X + (2 - 3θ - k₁)` contributing a pair of real
distance eigenvalues of `centralVertexEdgeJoin G₁ G₂ G₃` for each non-leading adjacency eigenvalue
`θ` of `G₁`. -/
noncomputable def cveQuadraticFactor (k₁ θ : ℝ) : ℝ[X] :=
  Polynomial.X ^ 2 + Polynomial.C (3 - θ) * Polynomial.X + Polynomial.C (2 - 3 * θ - k₁)

/-- Definitional expansion of `SimpleGraph.cveQuadraticFactor`. -/
theorem cveQuadraticFactor_def (k₁ θ : ℝ) :
    cveQuadraticFactor k₁ θ =
      Polynomial.X ^ 2 + Polynomial.C (3 - θ) * Polynomial.X + Polynomial.C (2 - 3 * θ - k₁) := rfl

/-- The upper quadratic root `(-3 + θ + √((θ + 1)² + 4(θ + k₁))) / 2` of
`SimpleGraph.cveQuadraticFactor k₁ θ`. -/
noncomputable def cveQuadPlusRoot (k₁ θ : ℝ) : ℝ :=
  (-3 + θ + Real.sqrt ((θ + 1) ^ 2 + 4 * (θ + k₁))) / 2

/-- Definitional expansion of `SimpleGraph.cveQuadPlusRoot`. -/
theorem cveQuadPlusRoot_def (k₁ θ : ℝ) :
    cveQuadPlusRoot k₁ θ = (-3 + θ + Real.sqrt ((θ + 1) ^ 2 + 4 * (θ + k₁))) / 2 := rfl

/-- The lower quadratic root `(-3 + θ - √((θ + 1)² + 4(θ + k₁))) / 2` of
`SimpleGraph.cveQuadraticFactor k₁ θ`. -/
noncomputable def cveQuadMinusRoot (k₁ θ : ℝ) : ℝ :=
  (-3 + θ - Real.sqrt ((θ + 1) ^ 2 + 4 * (θ + k₁))) / 2

/-- Definitional expansion of `SimpleGraph.cveQuadMinusRoot`. -/
theorem cveQuadMinusRoot_def (k₁ θ : ℝ) :
    cveQuadMinusRoot k₁ θ = (-3 + θ - Real.sqrt ((θ + 1) ^ 2 + 4 * (θ + k₁))) / 2 := rfl

/-- Whenever `-k₁ ≤ θ`, the discriminant `(θ + 1)² + 4(θ + k₁)` of `cveQuadraticFactor k₁ θ` is
nonnegative. -/
theorem cveQuadraticFactor_discriminant_nonneg {k₁ θ : ℝ} (hθ : -k₁ ≤ θ) :
    0 ≤ (θ + 1) ^ 2 + 4 * (θ + k₁) := by
  nlinarith [sq_nonneg (θ + 1)]

/-- Whenever `-k₁ ≤ θ`, `cveQuadraticFactor k₁ θ` factors over `ℝ` into linear factors at
`cveQuadPlusRoot k₁ θ` and `cveQuadMinusRoot k₁ θ`. -/
theorem cveQuadraticFactor_eq_mul {k₁ θ : ℝ} (hθ : -k₁ ≤ θ) :
    cveQuadraticFactor k₁ θ =
      (Polynomial.X - Polynomial.C (cveQuadPlusRoot k₁ θ)) *
        (Polynomial.X - Polynomial.C (cveQuadMinusRoot k₁ θ)) := by
  rw [cveQuadraticFactor_def]
  have hsum : cveQuadPlusRoot k₁ θ + cveQuadMinusRoot k₁ θ = -(3 - θ) := by
    rw [cveQuadPlusRoot_def, cveQuadMinusRoot_def]; ring
  have hprod : cveQuadPlusRoot k₁ θ * cveQuadMinusRoot k₁ θ = 2 - 3 * θ - k₁ := by
    rw [cveQuadPlusRoot_def, cveQuadMinusRoot_def]
    have hsq := Real.sq_sqrt (cveQuadraticFactor_discriminant_nonneg hθ)
    nlinarith
  have hpoly :
      (Polynomial.X - Polynomial.C (cveQuadPlusRoot k₁ θ)) *
          (Polynomial.X - Polynomial.C (cveQuadMinusRoot k₁ θ)) =
        Polynomial.X ^ 2 -
          Polynomial.C (cveQuadPlusRoot k₁ θ + cveQuadMinusRoot k₁ θ) * Polynomial.X +
          Polynomial.C (cveQuadPlusRoot k₁ θ * cveQuadMinusRoot k₁ θ) := by
    simp only [map_add, map_mul]; ring
  rw [hpoly, hsum, hprod, map_neg]
  ring

/-- Whenever `-k₁ ≤ θ`, the multiset of real roots of `cveQuadraticFactor k₁ θ` is
`{cveQuadPlusRoot k₁ θ, cveQuadMinusRoot k₁ θ}`. -/
theorem roots_cveQuadraticFactor {k₁ θ : ℝ} (hθ : -k₁ ≤ θ) :
    (cveQuadraticFactor k₁ θ).roots = {cveQuadPlusRoot k₁ θ, cveQuadMinusRoot k₁ θ} := by
  rw [cveQuadraticFactor_eq_mul hθ,
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

end QuotientAndQuadratic

/-! ### 4. Distance Characteristic Polynomial and Spectrum of the CVE-Join -/

section DistanceSpectrumCVE

private lemma forall_incidenceSet_nonempty_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    ∀ u : V, (G.incidenceSet u).Nonempty := fun u ↦ by
  have hcard : 0 < #(G.neighborFinset u) := by
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]; exact hk
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  exact ⟨s(u, v), G.mk'_mem_incidenceSet_left_iff.mpr ((G.mem_neighborFinset u v).mp hv)⟩

private lemma nonempty_edgeSet_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) : Nonempty G.edgeSet := by
  obtain ⟨e, he⟩ := edgeSet_nonempty_of_forall_incidenceSet_nonempty
    (forall_incidenceSet_nonempty_of_isRegularOfDegree hreg hk)
  exact ⟨⟨e, he⟩⟩

private def cveBlock {V₁ V₂ V₃ : Type*} (G₁ : SimpleGraph V₁) :
    (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃) → Fin 4
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

private lemma cveBlock_surjective {V₁ V₂ V₃ : Type*} [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} (hE₁ : Nonempty G₁.edgeSet) :
    Function.Surjective (cveBlock (V₂ := V₂) (V₃ := V₃) G₁) := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  obtain ⟨e₀⟩ := hE₁
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  obtain ⟨w₀⟩ := ‹Nonempty V₃›
  intro b
  fin_cases b
  · exact ⟨.inl (.inl u₀), rfl⟩
  · exact ⟨.inl (.inr e₀), rfl⟩
  · exact ⟨.inr (.inl v₀), rfl⟩
  · exact ⟨.inr (.inr w₀), rfl⟩

private lemma sum_filter_cveBlock {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (G₁ : SimpleGraph V₁) [Fintype G₁.edgeSet]
    (f : ((V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) → ℝ) (b : Fin 4) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ cveBlock G₁ y = b), f y =
      match b with
      | ⟨0, _⟩ => ∑ u : V₁, f (.inl (.inl u))
      | ⟨1, _⟩ => ∑ e : G₁.edgeSet, f (.inl (.inr e))
      | ⟨2, _⟩ => ∑ v : V₂, f (.inr (.inl v))
      | ⟨3, _⟩ => ∑ w : V₃, f (.inr (.inr w)) := by
  match b with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [cveBlock]

private def cveJCoeff : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 2 | ⟨0, _⟩, ⟨2, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 2
    | ⟨1, _⟩, ⟨0, _⟩ => 2 | ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨2, _⟩ => 2 | ⟨1, _⟩, ⟨3, _⟩ => 1
    | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 2 | ⟨2, _⟩, ⟨2, _⟩ => 2 | ⟨2, _⟩, ⟨3, _⟩ => 3
    | ⟨3, _⟩, ⟨0, _⟩ => 2 | ⟨3, _⟩, ⟨1, _⟩ => 1 | ⟨3, _⟩, ⟨2, _⟩ => 3 | ⟨3, _⟩, ⟨3, _⟩ => 2

private def cveCoreLeft {V₁ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] :
    Matrix (V₁ ⊕ G₁.edgeSet) (V₁ ⊕ G₁.edgeSet) ℝ :=
  Matrix.fromBlocks (-1 + G₁.adjMatrix ℝ) (-edgeIncMatrix G₁ ℝ)
    (-(edgeIncMatrix G₁ ℝ)ᵀ) ((-2 : ℝ) • 1)

private def cveCoreRight {V₂ V₃ : Type*} [DecidableEq V₂] [DecidableEq V₃]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (G₃ : SimpleGraph V₃) [DecidableRel G₃.Adj] :
    Matrix (V₂ ⊕ V₃) (V₂ ⊕ V₃) ℝ :=
  Matrix.fromBlocks ((-2 : ℝ) • 1 - G₂.adjMatrix ℝ) 0 0 ((-2 : ℝ) • 1 - G₃.adjMatrix ℝ)

private def cveCoreMatrix {V₁ V₂ V₃ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (G₃ : SimpleGraph V₃) [DecidableRel G₃.Adj] :
    Matrix ((V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) ((V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) ℝ :=
  Matrix.fromBlocks (cveCoreLeft G₁) 0 0 (cveCoreRight G₂ G₃)

private lemma isSymm_cveCoreMatrix {V₁ V₂ V₃ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (G₃ : SimpleGraph V₃) [DecidableRel G₃.Adj] :
    (cveCoreMatrix G₁ G₂ G₃).IsSymm := by
  have h1 : (cveCoreLeft G₁).IsSymm := by
    rw [Matrix.IsSymm, cveCoreLeft, Matrix.fromBlocks_transpose]
    simp [G₁.transpose_adjMatrix]
  have h2 : (cveCoreRight G₂ G₃).IsSymm := by
    rw [Matrix.IsSymm, cveCoreRight, Matrix.fromBlocks_transpose]
    simp [G₂.transpose_adjMatrix, G₃.transpose_adjMatrix]
  rw [Matrix.IsSymm, cveCoreMatrix, Matrix.fromBlocks_transpose, h1.eq, h2.eq]
  simp

private def cveCoreQuotient (k₁ k₂ k₃ : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (k₁ : ℝ) - 1 | ⟨0, _⟩, ⟨1, _⟩ => -(k₁ : ℝ)
    | ⟨0, _⟩, ⟨2, _⟩ => 0 | ⟨0, _⟩, ⟨3, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => -2 | ⟨1, _⟩, ⟨1, _⟩ => -2
    | ⟨1, _⟩, ⟨2, _⟩ => 0 | ⟨1, _⟩, ⟨3, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨2, _⟩ => -(k₂ : ℝ) - 2 | ⟨2, _⟩, ⟨3, _⟩ => 0
    | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 0
    | ⟨3, _⟩, ⟨2, _⟩ => 0 | ⟨3, _⟩, ⟨3, _⟩ => -(k₃ : ℝ) - 2

private lemma distanceMatrix_centralVertexEdgeJoin_eq {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [Nonempty V₁] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (G₃ : SimpleGraph V₃) [DecidableRel G₃.Adj]
    {k₁ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁) (hk₁ : 1 ≤ k₁) (hcf : G₁.CliqueFree 3)
    (x y : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) :
    (centralVertexEdgeJoin G₁ G₂ G₃).distanceMatrix ℝ x y =
      cveJCoeff (cveBlock G₁ x) (cveBlock G₁ y) + cveCoreMatrix G₁ G₂ G₃ x y := by
  have hinc := forall_incidenceSet_nonempty_of_isRegularOfDegree hreg₁ hk₁
  rw [distanceMatrix_apply]
  rcases x with (u | e) | (v | w) <;> rcases y with (u' | e') | (v' | w')
  · rw [dist_centralVertexEdgeJoin_inl_inl_inl_inl]
    by_cases hu : u = u'
    · subst hu; simp [cveBlock, cveJCoeff, cveCoreMatrix, cveCoreLeft]
    · by_cases hadj : G₁.Adj u u' <;>
        simp [hu, hadj, cveBlock, cveJCoeff, cveCoreMatrix, cveCoreLeft, adjMatrix_apply]; norm_num
  · rw [dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_cliqueFree G₁ G₂ G₃ hcf]
    by_cases hm : u ∈ (e' : Sym2 V₁) <;>
      simp [hm, cveBlock, cveJCoeff, cveCoreMatrix, cveCoreLeft, edgeIncMatrix_apply]; norm_num
  · rw [dist_centralVertexEdgeJoin_inl_inl_inr_inl]
    simp [cveBlock, cveJCoeff, cveCoreMatrix]
  · rw [dist_centralVertexEdgeJoin_inl_inl_inr_inr G₁ G₂ G₃ hinc]
    simp [cveBlock, cveJCoeff, cveCoreMatrix]
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_cliqueFree G₁ G₂ G₃ hcf]
    by_cases hm : u' ∈ (e : Sym2 V₁) <;>
      simp [hm, cveBlock, cveJCoeff, cveCoreMatrix, cveCoreLeft, edgeIncMatrix_apply]; norm_num
  · rw [dist_centralVertexEdgeJoin_inl_inr_inl_inr]
    by_cases he : e = e'
    · subst he; simp [cveBlock, cveJCoeff, cveCoreMatrix, cveCoreLeft]
    · simp [he, cveBlock, cveJCoeff, cveCoreMatrix, cveCoreLeft]
  · rw [dist_centralVertexEdgeJoin_inl_inr_inr_inl]; simp [cveBlock, cveJCoeff, cveCoreMatrix]
  · rw [dist_centralVertexEdgeJoin_inl_inr_inr_inr]; simp [cveBlock, cveJCoeff, cveCoreMatrix]
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inr_inl]
    simp [cveBlock, cveJCoeff, cveCoreMatrix]
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inr_inr_inl]
    simp [cveBlock, cveJCoeff, cveCoreMatrix]
  · rw [dist_centralVertexEdgeJoin_inr_inl_inr_inl]
    by_cases hv : v = v'
    · subst hv; simp [cveBlock, cveJCoeff, cveCoreMatrix, cveCoreRight]
    · by_cases hadj : G₂.Adj v v' <;>
        simp [hv, hadj, cveBlock, cveJCoeff, cveCoreMatrix, cveCoreRight, adjMatrix_apply]; norm_num
  · rw [dist_centralVertexEdgeJoin_inr_inl_inr_inr G₁ G₂ G₃ hinc]
    simp [cveBlock, cveJCoeff, cveCoreMatrix, cveCoreRight]
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inr_inr G₁ G₂ G₃ hinc]
    simp [cveBlock, cveJCoeff, cveCoreMatrix]
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inr_inr_inr]
    simp [cveBlock, cveJCoeff, cveCoreMatrix]
  · rw [dist_comm, dist_centralVertexEdgeJoin_inr_inl_inr_inr G₁ G₂ G₃ hinc]
    simp [cveBlock, cveJCoeff, cveCoreMatrix, cveCoreRight]
  · rw [dist_centralVertexEdgeJoin_inr_inr_inr_inr G₁ G₂ G₃ hinc]
    by_cases hw : w = w'
    · subst hw; simp [cveBlock, cveJCoeff, cveCoreMatrix, cveCoreRight]
    · by_cases hadj : G₃.Adj w w' <;>
        simp [hw, hadj, cveBlock, cveJCoeff, cveCoreMatrix, cveCoreRight, adjMatrix_apply]; norm_num

private lemma sum_adjMatrix_row_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (u : V) :
    ∑ v : V, G.adjMatrix ℝ u v = (k : ℝ) := by
  classical
  simpa [Matrix.mulVec, dotProduct, Function.const_apply] using
    G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) hreg (a := 1) (v := u)

private lemma isEquitablePartition_cveCoreMatrix {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {G₃ : SimpleGraph V₃} [DecidableRel G₃.Adj]
    {k₁ k₂ k₃ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁)
    (hreg₂ : G₂.IsRegularOfDegree k₂) (hreg₃ : G₃.IsRegularOfDegree k₃) :
    Matrix.IsEquitablePartition (cveBlock G₁) (cveCoreQuotient k₁ k₂ k₃)
      (cveCoreMatrix G₁ G₂ G₃) := by
  rw [Matrix.isEquitablePartition_iff]
  intro x b
  rw [sum_filter_cveBlock (V₂ := V₂) (V₃ := V₃) G₁ (fun y ↦ cveCoreMatrix G₁ G₂ G₃ x y) b]
  fin_cases b
  · dsimp only
    rcases x with (u | e) | (v | w)
    · simp only [cveBlock, cveCoreQuotient, Matrix.of_apply, cveCoreMatrix, cveCoreLeft,
        Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, sum_adjMatrix_row_of_isRegularOfDegree hreg₁]
      ring
    · simp only [cveBlock, cveCoreQuotient, Matrix.of_apply, cveCoreMatrix, cveCoreLeft,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
        Matrix.transpose_apply, Finset.sum_neg_distrib, sum_edgeIncMatrix_col G₁ ℝ e]
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix]
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix]
  · dsimp only
    rcases x with (u | e) | (v | w)
    · simp only [cveBlock, cveCoreQuotient, Matrix.of_apply, cveCoreMatrix, cveCoreLeft,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
        Finset.sum_neg_distrib, sum_edgeIncMatrix_row G₁ ℝ u, hreg₁.degree_eq]
    · simp only [cveBlock, cveCoreQuotient, Matrix.of_apply, cveCoreMatrix, cveCoreLeft,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix]
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix]
  · dsimp only
    rcases x with (u | e) | (v | w)
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix]
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix]
    · simp only [cveBlock, cveCoreQuotient, Matrix.of_apply, cveCoreMatrix, cveCoreRight,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        sum_adjMatrix_row_of_isRegularOfDegree hreg₂]
      ring
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix, cveCoreRight]
  · dsimp only
    rcases x with (u | e) | (v | w)
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix]
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix]
    · simp [cveBlock, cveCoreQuotient, cveCoreMatrix, cveCoreRight]
    · simp only [cveBlock, cveCoreQuotient, Matrix.of_apply, cveCoreMatrix, cveCoreRight,
        Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sum_adjMatrix_row_of_isRegularOfDegree hreg₃]
      ring

private lemma isEquitablePartition_distanceMatrix_centralVertexEdgeJoin {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [Nonempty V₁] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {G₃ : SimpleGraph V₃} [DecidableRel G₃.Adj]
    {k₁ k₂ k₃ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁)
    (hreg₂ : G₂.IsRegularOfDegree k₂) (hreg₃ : G₃.IsRegularOfDegree k₃)
    (hk₁ : 1 ≤ k₁) (hcf : G₁.CliqueFree 3) :
    Matrix.IsEquitablePartition (cveBlock G₁)
      (cveQuotientMatrix (Fintype.card V₁) (Fintype.card G₁.edgeSet) k₁
        (Fintype.card V₂) k₂ (Fintype.card V₃) k₃)
      ((centralVertexEdgeJoin G₁ G₂ G₃).distanceMatrix ℝ) := by
  classical
  have hcore := isEquitablePartition_cveCoreMatrix hreg₁ hreg₂ hreg₃
  rw [Matrix.isEquitablePartition_iff] at hcore ⊢
  intro x b
  have hsplit :
      ∑ y ∈ Finset.univ.filter (fun y : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃) ↦ cveBlock G₁ y = b),
          (centralVertexEdgeJoin G₁ G₂ G₃).distanceMatrix ℝ x y =
        (∑ y ∈ Finset.univ.filter (fun y : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃) ↦ cveBlock G₁ y = b),
            cveJCoeff (cveBlock G₁ x) (cveBlock G₁ y)) +
          cveCoreQuotient k₁ k₂ k₃ (cveBlock G₁ x) b := by
    rw [← hcore x b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦
      distanceMatrix_centralVertexEdgeJoin_eq G₂ G₃ hreg₁ hk₁ hcf x y
  rw [hsplit,
    sum_filter_cveBlock (V₂ := V₂) (V₃ := V₃) G₁
      (fun y ↦ cveJCoeff (cveBlock G₁ x) (cveBlock G₁ y)) b]
  fin_cases b <;>
    rcases x with (u | e) | (v | w) <;>
    simp only [cveBlock, cveJCoeff, cveCoreQuotient, Matrix.of_apply, cveQuotientMatrix_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] <;> ring

/-- Under the regular triangle-free hypotheses with nonempty factors and `1 ≤ k₁`, the
characteristic polynomial of `SimpleGraph.cveQuotientMatrix` splits completely over `ℝ`. -/
theorem splits_charpoly_cveQuotientMatrix {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {G₃ : SimpleGraph V₃} [DecidableRel G₃.Adj]
    {k₁ k₂ k₃ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁)
    (hreg₂ : G₂.IsRegularOfDegree k₂) (hreg₃ : G₃.IsRegularOfDegree k₃)
    (hk₁ : 1 ≤ k₁) (hcf : G₁.CliqueFree 3) :
    (cveQuotientMatrix (Fintype.card V₁) (Fintype.card G₁.edgeSet) k₁
      (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpoly.Splits := by
  have hE₁ := nonempty_edgeSet_of_isRegularOfDegree hreg₁ hk₁
  exact (isEquitablePartition_distanceMatrix_centralVertexEdgeJoin hreg₁ hreg₂ hreg₃ hk₁ hcf
    ).splits_charpoly (cveBlock_surjective hE₁)
      ((centralVertexEdgeJoin G₁ G₂ G₃).isHermitian_distanceMatrix ℝ)

section EquitableZeroSplit

private def partConstLift {X : Type*} (π : X → Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun c := c ∘ π
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def partConstSubspace {X : Type*} (π : X → Fin 4) : Submodule ℝ (X → ℝ) :=
  LinearMap.range (partConstLift π)

private def partZeroSubspace {X : Type*} [Fintype X] (π : X → Fin 4) : Submodule ℝ (X → ℝ) where
  carrier := {x | ∀ b : Fin 4, ∑ y ∈ Finset.univ.filter (fun y ↦ π y = b), x y = 0}
  add_mem' hx hy b := by simp [Finset.sum_add_distrib, hx b, hy b]
  zero_mem' _ := by simp
  smul_mem' r x hx b := by simp [← Finset.mul_sum, hx b]

private lemma dotProduct_partConstLift {X : Type*} [Fintype X] (π : X → Fin 4)
    (c : Fin 4 → ℝ) (x : X → ℝ) :
    partConstLift π c ⬝ᵥ x =
      ∑ b : Fin 4, c b * ∑ y ∈ Finset.univ.filter (fun y ↦ π y = b), x y := by
  simp only [dotProduct, partConstLift, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 4)))
    (fun y _ ↦ Finset.mem_univ (π y))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]

private lemma mem_partZeroSubspace_iff_forall_dotProduct {X : Type*} [Fintype X]
    (π : X → Fin 4) (x : X → ℝ) :
    x ∈ partZeroSubspace π ↔ ∀ c : Fin 4 → ℝ, partConstLift π c ⬝ᵥ x = 0 := by
  refine ⟨fun hx c ↦ ?_, fun h b ↦ ?_⟩
  · rw [dotProduct_partConstLift]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hx b, mul_zero]
  · have hb := h (Pi.single b 1)
    rw [dotProduct_partConstLift, Finset.sum_eq_single b] at hb
    · simpa using hb
    · intro b' _ hb'; simp [Pi.single_eq_of_ne hb']
    · intro hmem; exact absurd (Finset.mem_univ b) hmem

private lemma isCompl_partConst_partZero {X : Type*} [Fintype X] {π : X → Fin 4}
    (hπ : Function.Surjective π) :
    IsCompl (partConstSubspace π) (partZeroSubspace π) := by
  have hcard_pos : ∀ b : Fin 4, 0 < ((Finset.univ.filter (fun y : X ↦ π y = b)).card : ℝ) :=
    fun b ↦ let ⟨y, hy⟩ := hπ b
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩)
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · rintro x ⟨c, rfl⟩ hx0
    have hc0 : ∀ b : Fin 4, c b = 0 := fun b ↦ by
      have hb := hx0 b
      simp only [partConstLift, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply] at hb
      rw [Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2],
        Finset.sum_const, nsmul_eq_mul] at hb
      exact (mul_eq_zero.mp hb).resolve_left (hcard_pos b).ne'
    exact funext fun y ↦ hc0 (π y)
  · let c : Fin 4 → ℝ := fun b ↦
      (∑ y ∈ Finset.univ.filter (fun y : X ↦ π y = b), x y) /
        ((Finset.univ.filter (fun y : X ↦ π y = b)).card : ℝ)
    have hz_mem : x - partConstLift π c ∈ partZeroSubspace π := fun b ↦ by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, partConstLift, LinearMap.coe_mk,
        AddHom.coe_mk, Function.comp_apply]
      have hconst :
          ∑ y ∈ Finset.univ.filter (fun y : X ↦ π y = b), c (π y) =
            ∑ y ∈ Finset.univ.filter (fun y : X ↦ π y = b), x y := by
        rw [Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2],
          Finset.sum_const, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (hcard_pos b).ne'
      rw [hconst, sub_self]
    rw [show x = partConstLift π c + (x - partConstLift π c) by abel]
    exact Submodule.add_mem_sup ⟨c, rfl⟩ hz_mem

private lemma partZeroSubspace_invariant {X : Type*} [Fintype X] {π : X → Fin 4}
    {M : Matrix (Fin 4) (Fin 4) ℝ} {A : Matrix X X ℝ}
    (hEq : Matrix.IsEquitablePartition π M A) (hSymm : A.IsSymm)
    {x : X → ℝ} (hx : x ∈ partZeroSubspace π) :
    A.mulVecLin x ∈ partZeroSubspace π := by
  rw [mem_partZeroSubspace_iff_forall_dotProduct] at hx ⊢
  intro c
  calc
    partConstLift π c ⬝ᵥ (A *ᵥ x)
        = (partConstLift π c ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec (partConstLift π c) A x
    _ = (Aᵀ *ᵥ partConstLift π c) ⬝ᵥ x := by
          rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    _ = (A *ᵥ partConstLift π c) ⬝ᵥ x := by rw [hSymm.eq]
    _ = partConstLift π (M *ᵥ c) ⬝ᵥ x := congrArg (· ⬝ᵥ x) (hEq.mulVec_comp c)
    _ = 0 := hx (M *ᵥ c)

private lemma charpoly_eq_quotient_mul_partZero {X : Type*} [Fintype X] [DecidableEq X]
    {π : X → Fin 4} (hπ : Function.Surjective π)
    {M : Matrix (Fin 4) (Fin 4) ℝ} {A : Matrix X X ℝ}
    (hEq : Matrix.IsEquitablePartition π M A) (hSymm : A.IsSymm) :
    A.charpoly =
      M.charpoly *
        (A.mulVecLin.restrict (fun _ hx ↦ partZeroSubspace_invariant hEq hSymm hx)).charpoly := by
  have hConst : ∀ x ∈ partConstSubspace π, A.mulVecLin x ∈ partConstSubspace π := by
    rintro x ⟨c, rfl⟩; exact ⟨M *ᵥ c, (hEq.mulVec_comp c).symm⟩
  have hinj : Function.Injective (partConstLift π) := fun c₁ c₂ hc ↦
    funext fun b ↦ let ⟨y, hy⟩ := hπ b; hy ▸ congrFun hc y
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] partConstSubspace π := LinearEquiv.ofInjective (partConstLift π) hinj
  have hconj : e.conj M.mulVecLin = A.mulVecLin.restrict hConst := by
    apply LinearMap.ext; rintro ⟨_, c, rfl⟩; apply Subtype.ext
    have hsymm : e.symm ⟨partConstLift π c, ⟨c, rfl⟩⟩ = c := e.symm_apply_apply c
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply, Matrix.mulVecLin_apply, hsymm]
    exact (hEq.mulVec_comp c).symm
  rw [← Matrix.charpoly_mulVecLin A,
    LinearMap.charpoly_eq_mul_of_isCompl_invariant A.mulVecLin (isCompl_partConst_partZero hπ)
      hConst (fun _ hx ↦ partZeroSubspace_invariant hEq hSymm hx),
    ← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]

end EquitableZeroSplit

private lemma charpoly_cveCoreQuotient (k₁ k₂ k₃ : ℕ) :
    (cveCoreQuotient k₁ k₂ k₃).charpoly =
      cveQuadraticFactor k₁ k₁ *
        (Polynomial.X + Polynomial.C ((k₂ : ℝ) + 2)) *
        (Polynomial.X + Polynomial.C ((k₃ : ℝ) + 2)) := by
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (k₁ : ℝ) - 1 | ⟨0, _⟩, ⟨1, _⟩ => -(k₁ : ℝ)
      | ⟨1, _⟩, ⟨0, _⟩ => -2 | ⟨1, _⟩, ⟨1, _⟩ => -2
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => -(k₂ : ℝ) - 2 | ⟨1, _⟩ => -(k₃ : ℝ) - 2
  have hre :
      Matrix.fromBlocks Q₁ 0 0 Q₂ =
        Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (cveCoreQuotient k₁ k₂ k₃) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> rfl
  have hQ₁ : Q₁.charpoly = cveQuadraticFactor k₁ k₁ := by
    rw [Matrix.charpoly, Matrix.det_fin_two, cveQuadraticFactor_def]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Q₁, Matrix.of_apply,
      map_sub, map_mul, map_one, map_neg, map_ofNat]
    ring
  have hQ₂ :
      Q₂.charpoly =
        (Polynomial.X + Polynomial.C ((k₂ : ℝ) + 2)) *
          (Polynomial.X + Polynomial.C ((k₃ : ℝ) + 2)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [map_sub, map_neg, map_add, map_ofNat]
    ring
  have hcp := congrArg Matrix.charpoly hre
  rw [Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_reindex, hQ₁, hQ₂, ← mul_assoc] at hcp
  exact hcp.symm

private lemma det_poly_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℝ[X]) :
    (p • (1 : Matrix V V ℝ[X]) - q • (G.adjMatrix ℝ).map Polynomial.C).det =
      ∏ i : Fin (Fintype.card V), (p - q * Polynomial.C (G.adjEigenvalues i)) := by
  let hH := G.isHermitian_adjMatrix_real
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  let Ustar : Matrix V V ℝ := star U
  have hUU : Ustar * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : Ustar * G.adjMatrix ℝ * U = Matrix.diagonal hH.eigenvalues := by
    have h1 : G.adjMatrix ℝ = U * Matrix.diagonal hH.eigenvalues * Ustar := by
      simpa only [U, Ustar, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
        Function.id_comp] using hH.spectral_theorem
    calc
      Ustar * G.adjMatrix ℝ * U
          = Ustar * (U * Matrix.diagonal hH.eigenvalues * Ustar) * U :=
            congrArg (fun M ↦ Ustar * M * U) h1
      _ = (Ustar * U) * Matrix.diagonal hH.eigenvalues * (Ustar * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := by
            rw [hUU, Matrix.one_mul, Matrix.mul_one]
  let φ : Matrix V V ℝ →+* Matrix V V ℝ[X] := Polynomial.C.mapMatrix
  have hφUU : φ Ustar * φ U = 1 := by rw [← map_mul, hUU, map_one]
  have hφA : φ Ustar * (G.adjMatrix ℝ).map Polynomial.C * φ U =
      Matrix.diagonal (fun v ↦ Polynomial.C (hH.eigenvalues v)) := by
    have hm := congrArg φ hspec
    rw [map_mul, map_mul] at hm
    refine hm.trans (Matrix.ext fun u v ↦ ?_)
    by_cases huv : u = v <;> simp [φ, huv]
  let M : Matrix V V ℝ[X] := p • 1 - q • (G.adjMatrix ℝ).map Polynomial.C
  have hconj : φ Ustar * M * φ U =
      Matrix.diagonal (fun v ↦ p - q * Polynomial.C (hH.eigenvalues v)) := by
    dsimp only [M]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hφUU,
      Matrix.mul_smul, Matrix.smul_mul, hφA]
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v <;> simp [huv]
  have hdet_lhs : (φ Ustar * M * φ U).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hφUU, Matrix.det_one,
      one_mul]
  rw [← hdet_lhs, hconj, Matrix.det_diagonal]
  refine Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun v ↦ ?_
  rw [adjEigenvalues_def]
  rfl

private lemma charpoly_neg_two_sub_adjMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    ((-2 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).charpoly =
      (Polynomial.X + Polynomial.C ((k : ℝ) + 2)) *
        ∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          (Polynomial.X + Polynomial.C (G.adjEigenvalues i + 2)) := by
  have hcm :
      ((-2 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).charmatrix =
        (Polynomial.X + Polynomial.C (2 : ℝ)) • (1 : Matrix V V ℝ[X]) -
          (-1 : ℝ[X]) • (G.adjMatrix ℝ).map Polynomial.C := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v <;>
      simp [huv, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  rw [Matrix.charpoly, hcm, det_poly_adjMatrix]
  have hprod :
      (∏ i : Fin (Fintype.card V),
          (Polynomial.X + Polynomial.C (2 : ℝ) - (-1 : ℝ[X]) * Polynomial.C (G.adjEigenvalues i))) =
        ∏ i : Fin (Fintype.card V), (Polynomial.X + Polynomial.C (G.adjEigenvalues i + 2)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_add]; ring
  rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, Fintype.card_pos⟩),
    adjEigenvalues_zero_eq_of_isRegularOfDegree G hreg]

private lemma charpoly_cveCoreLeft_mul_X_add_two_pow {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Nonempty V₁] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {k₁ : ℕ}
    (hreg₁ : G₁.IsRegularOfDegree k₁) :
    (Polynomial.X + Polynomial.C (2 : ℝ)) ^ Fintype.card V₁ * (cveCoreLeft G₁).charpoly =
      (Polynomial.X + Polynomial.C (2 : ℝ)) ^ Fintype.card G₁.edgeSet *
        cveQuadraticFactor k₁ k₁ *
        ∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          cveQuadraticFactor k₁ (G₁.adjEigenvalues i) := by
  let X1 : ℝ[X] := Polynomial.X + Polynomial.C (1 : ℝ)
  let X2 : ℝ[X] := Polynomial.X + Polynomial.C (2 : ℝ)
  let Qp : Matrix V₁ G₁.edgeSet ℝ[X] := (edgeIncMatrix G₁ ℝ).map Polynomial.C
  let Ap : Matrix V₁ V₁ ℝ[X] := (G₁.adjMatrix ℝ).map Polynomial.C
  have hcharmat :
      (cveCoreLeft G₁).charmatrix =
        Matrix.fromBlocks (X1 • (1 : Matrix V₁ V₁ ℝ[X]) - Ap) Qp
          Qpᵀ (X2 • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ[X])) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with u | e <;> rcases j with u' | e'
    · by_cases hu : u = u' <;>
        simp [cveCoreLeft, X1, Ap, hu, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
    · simp [cveCoreLeft, Qp, Matrix.charmatrix_apply_ne]
    · simp [cveCoreLeft, Qp, Matrix.charmatrix_apply_ne]
    · by_cases he : e = e' <;>
        simp [cveCoreLeft, X2, he, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  let Rmat : Matrix (V₁ ⊕ G₁.edgeSet) (V₁ ⊕ G₁.edgeSet) ℝ[X] :=
    Matrix.fromBlocks (X2 • (1 : Matrix V₁ V₁ ℝ[X])) 0 (-Qpᵀ) 1
  have hQQt : Qp * Qpᵀ = Polynomial.C (k₁ : ℝ) • (1 : Matrix V₁ V₁ ℝ[X]) + Ap := by
    have h := congrArg (fun M ↦ M.map Polynomial.C)
      (edgeIncMatrix_mul_transpose_of_isRegularOfDegree G₁ ℝ hreg₁)
    rw [Matrix.map_mul, Matrix.map_add _ (map_add _)] at h
    have hqp : Qp * Qpᵀ =
        (edgeIncMatrix G₁ ℝ).map Polynomial.C * (edgeIncMatrix G₁ ℝ)ᵀ.map Polynomial.C := rfl
    rw [hqp, h]
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v <;> simp [Ap, huv]
  let p : ℝ[X] :=
    Polynomial.X ^ 2 + Polynomial.C (3 : ℝ) * Polynomial.X + Polynomial.C (2 - (k₁ : ℝ))
  let q : ℝ[X] := Polynomial.X + Polynomial.C (3 : ℝ)
  have h11 :
      (X1 • (1 : Matrix V₁ V₁ ℝ[X]) - Ap) * (X2 • (1 : Matrix V₁ V₁ ℝ[X])) + Qp * (-Qpᵀ) =
        p • (1 : Matrix V₁ V₁ ℝ[X]) - q • Ap := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, hQQt]
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v <;> simp [huv, X1, X2, p, q, map_sub, map_one, map_ofNat] <;> ring
  have h21 :
      Qpᵀ * (X2 • (1 : Matrix V₁ V₁ ℝ[X])) +
          (X2 • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ[X])) * (-Qpᵀ) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, Matrix.smul_mul, Matrix.one_mul,
      add_neg_cancel]
  have hmul :
      (cveCoreLeft G₁).charmatrix * Rmat =
        Matrix.fromBlocks (p • (1 : Matrix V₁ V₁ ℝ[X]) - q • Ap) Qp 0
          (X2 • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ[X])) := by
    rw [hcharmat]; dsimp only [Rmat]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, h11, h21]
  have hdet_mul := congrArg Matrix.det hmul
  have hdet_R : Rmat.det = X2 ^ Fintype.card V₁ := by
    dsimp only [Rmat]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, Matrix.det_one, mul_one,
      mul_one]
  rw [Matrix.det_mul, ← Matrix.charpoly, hdet_R, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
    Matrix.det_one, mul_one, det_poly_adjMatrix G₁ p q] at hdet_mul
  have hfac :
      (∏ i : Fin (Fintype.card V₁), (p - q * Polynomial.C (G₁.adjEigenvalues i))) =
        cveQuadraticFactor k₁ k₁ *
          ∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
            cveQuadraticFactor k₁ (G₁.adjEigenvalues i) := by
    have heq :
        (∏ i : Fin (Fintype.card V₁), (p - q * Polynomial.C (G₁.adjEigenvalues i))) =
          ∏ i : Fin (Fintype.card V₁), cveQuadraticFactor k₁ (G₁.adjEigenvalues i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [cveQuadraticFactor_def]
      simp only [p, q, map_sub, map_mul, map_ofNat]
      ring
    rw [heq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, Fintype.card_pos⟩),
      adjEigenvalues_zero_eq_of_isRegularOfDegree G₁ hreg₁]
  rw [hfac] at hdet_mul
  dsimp only [X2] at hdet_mul
  linear_combination hdet_mul

/-- Universal polynomial identity for the real distance characteristic polynomial of
`centralVertexEdgeJoin G₁ G₂ G₃` for all `1 ≤ k₁`, where `G₁` is triangle-free and `Gᵢ` is
`kᵢ`-regular on a nonempty finite vertex set (`i = 1, 2, 3`). -/
theorem charpoly_distanceMatrix_centralVertexEdgeJoin_mul_X_add_two_pow {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃]
    [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {G₃ : SimpleGraph V₃} [DecidableRel G₃.Adj]
    {k₁ k₂ k₃ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁)
    (hreg₂ : G₂.IsRegularOfDegree k₂) (hreg₃ : G₃.IsRegularOfDegree k₃)
    (hk₁ : 1 ≤ k₁) (hcf : G₁.CliqueFree 3) :
    (Polynomial.X + Polynomial.C 2) ^ (Fintype.card V₁ - 1) *
        ((centralVertexEdgeJoin G₁ G₂ G₃).distanceMatrix ℝ).charpoly =
      (cveQuotientMatrix (Fintype.card V₁) (Fintype.card G₁.edgeSet) k₁
          (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpoly *
        (Polynomial.X + Polynomial.C 2) ^ (Fintype.card G₁.edgeSet - 1) *
        (∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          cveQuadraticFactor k₁ (G₁.adjEigenvalues i)) *
        (∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          (Polynomial.X + Polynomial.C (G₂.adjEigenvalues i + 2))) *
        (∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          (Polynomial.X + Polynomial.C (G₃.adjEigenvalues i + 2))) := by
  have hE₁ : Nonempty G₁.edgeSet := nonempty_edgeSet_of_isRegularOfDegree hreg₁ hk₁
  have hπ := cveBlock_surjective (V₂ := V₂) (V₃ := V₃) hE₁
  let D := (centralVertexEdgeJoin G₁ G₂ G₃).distanceMatrix ℝ
  let B := cveCoreMatrix G₁ G₂ G₃
  have hEqD := isEquitablePartition_distanceMatrix_centralVertexEdgeJoin hreg₁ hreg₂ hreg₃ hk₁ hcf
  have hEqB := isEquitablePartition_cveCoreMatrix hreg₁ hreg₂ hreg₃
  have hSymmD := (centralVertexEdgeJoin G₁ G₂ G₃).isSymm_distanceMatrix ℝ
  have hSymmB := isSymm_cveCoreMatrix G₁ G₂ G₃
  have hDB_zero :
      D.mulVecLin.restrict (fun _ hx ↦ partZeroSubspace_invariant hEqD hSymmD hx) =
        B.mulVecLin.restrict (fun _ hx ↦ partZeroSubspace_invariant hEqB hSymmB hx) := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext; ext y
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    have hdiff : ∑ z : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃), (D y z - B y z) * x z = 0 := by
      have hJ : ∀ z, D y z - B y z = cveJCoeff (cveBlock G₁ y) (cveBlock G₁ z) := fun z ↦ by
        have h := distanceMatrix_centralVertexEdgeJoin_eq G₂ G₃ hreg₁ hk₁ hcf y z; linarith
      simp_rw [hJ]
      have h0 := (mem_partZeroSubspace_iff_forall_dotProduct (cveBlock G₁) x).mp hx
        (fun b ↦ cveJCoeff (cveBlock G₁ y) b)
      simpa only [dotProduct, partConstLift, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply] using h0
    have hsub : (∑ z, D y z * x z) - (∑ z, B y z * x z) = ∑ z, (D y z - B y z) * x z := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ ↦ by ring
    linarith
  let Rzero :=
    (B.mulVecLin.restrict (fun _ hx ↦ partZeroSubspace_invariant hEqB hSymmB hx)).charpoly
  have hcharD :
      D.charpoly =
        (cveQuotientMatrix (Fintype.card V₁) (Fintype.card G₁.edgeSet) k₁
            (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpoly * Rzero := by
    rw [charpoly_eq_quotient_mul_partZero hπ hEqD hSymmD, hDB_zero]
  have hcharB_split : B.charpoly = (cveCoreQuotient k₁ k₂ k₃).charpoly * Rzero :=
    charpoly_eq_quotient_mul_partZero hπ hEqB hSymmB
  have hcharB_blocks :
      B.charpoly =
        (cveCoreLeft G₁).charpoly *
          ((-2 : ℝ) • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ).charpoly *
          ((-2 : ℝ) • (1 : Matrix V₃ V₃ ℝ) - G₃.adjMatrix ℝ).charpoly := by
    dsimp only [B, cveCoreMatrix, cveCoreRight]
    rw [Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂, mul_assoc]
  let P₁ := ∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
    cveQuadraticFactor k₁ (G₁.adjEigenvalues i)
  let P₂ := ∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
    (Polynomial.X + Polynomial.C (G₂.adjEigenvalues i + 2))
  let P₃ := ∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
    (Polynomial.X + Polynomial.C (G₃.adjEigenvalues i + 2))
  have h2C : Polynomial.C (2 : ℝ) = Polynomial.C 2 := by norm_num
  have hB_pow :
      (cveCoreQuotient k₁ k₂ k₃).charpoly *
          ((Polynomial.X + Polynomial.C 2) ^ Fintype.card V₁ * Rzero) =
        (cveCoreQuotient k₁ k₂ k₃).charpoly *
          ((Polynomial.X + Polynomial.C 2) ^ Fintype.card G₁.edgeSet * P₁ * P₂ * P₃) := by
    calc
      (cveCoreQuotient k₁ k₂ k₃).charpoly *
          ((Polynomial.X + Polynomial.C 2) ^ Fintype.card V₁ * Rzero)
          = (Polynomial.X + Polynomial.C 2) ^ Fintype.card V₁ * B.charpoly := by
              rw [hcharB_split]; ring
      _ = ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ Fintype.card V₁ * (cveCoreLeft G₁).charpoly) *
            ((-2 : ℝ) • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ).charpoly *
            ((-2 : ℝ) • (1 : Matrix V₃ V₃ ℝ) - G₃.adjMatrix ℝ).charpoly := by
              rw [hcharB_blocks, h2C]; ring
      _ = (cveCoreQuotient k₁ k₂ k₃).charpoly *
            ((Polynomial.X + Polynomial.C 2) ^ Fintype.card G₁.edgeSet * P₁ * P₂ * P₃) := by
              rw [charpoly_cveCoreLeft_mul_X_add_two_pow hreg₁, h2C,
                charpoly_neg_two_sub_adjMatrix hreg₂, charpoly_neg_two_sub_adjMatrix hreg₃,
                charpoly_cveCoreQuotient]
              dsimp only [P₁, P₂, P₃]; ring
  have hRzero_full :
      (Polynomial.X + Polynomial.C 2) ^ Fintype.card V₁ * Rzero =
        (Polynomial.X + Polynomial.C 2) ^ Fintype.card G₁.edgeSet * P₁ * P₂ * P₃ :=
    mul_left_cancel₀ (Matrix.charpoly_monic (cveCoreQuotient k₁ k₂ k₃)).ne_zero hB_pow
  have hn₁ : 1 ≤ Fintype.card V₁ := Fintype.card_pos
  have hm₁ : 1 ≤ Fintype.card G₁.edgeSet := Fintype.card_pos
  have hpow_n₁ :
      (Polynomial.X + Polynomial.C (2 : ℝ)) ^ Fintype.card V₁ =
        (Polynomial.X + Polynomial.C (2 : ℝ)) *
          (Polynomial.X + Polynomial.C (2 : ℝ)) ^ (Fintype.card V₁ - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hn₁, pow_add, pow_one]
  have hpow_m₁ :
      (Polynomial.X + Polynomial.C (2 : ℝ)) ^ Fintype.card G₁.edgeSet =
        (Polynomial.X + Polynomial.C (2 : ℝ)) *
          (Polynomial.X + Polynomial.C (2 : ℝ)) ^ (Fintype.card G₁.edgeSet - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hm₁, pow_add, pow_one]
  rw [h2C] at hpow_n₁ hpow_m₁
  have hRzero :
      (Polynomial.X + Polynomial.C 2) ^ (Fintype.card V₁ - 1) * Rzero =
        (Polynomial.X + Polynomial.C 2) ^ (Fintype.card G₁.edgeSet - 1) * P₁ * P₂ * P₃ := by
    apply mul_left_cancel₀ (h2C ▸ Polynomial.X_add_C_ne_zero (2 : ℝ))
    calc
      (Polynomial.X + Polynomial.C 2) *
          ((Polynomial.X + Polynomial.C 2) ^ (Fintype.card V₁ - 1) * Rzero)
          = (Polynomial.X + Polynomial.C 2) ^ Fintype.card V₁ * Rzero := by
              rw [hpow_n₁, mul_assoc]
      _ = (Polynomial.X + Polynomial.C 2) ^ Fintype.card G₁.edgeSet * P₁ * P₂ * P₃ := hRzero_full
      _ = (Polynomial.X + Polynomial.C 2) *
            ((Polynomial.X + Polynomial.C 2) ^ (Fintype.card G₁.edgeSet - 1) * P₁ * P₂ * P₃) := by
              rw [hpow_m₁]; ring
  calc
    (Polynomial.X + Polynomial.C 2) ^ (Fintype.card V₁ - 1) * D.charpoly
        = (cveQuotientMatrix (Fintype.card V₁) (Fintype.card G₁.edgeSet) k₁
            (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpoly *
            ((Polynomial.X + Polynomial.C 2) ^ (Fintype.card V₁ - 1) * Rzero) := by
            rw [hcharD]; ring
    _ = (cveQuotientMatrix (Fintype.card V₁) (Fintype.card G₁.edgeSet) k₁
          (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpoly *
          (Polynomial.X + Polynomial.C 2) ^ (Fintype.card G₁.edgeSet - 1) * P₁ * P₂ * P₃ := by
            rw [hRzero]; ring

/-- Exact factorization of the real distance characteristic polynomial of
`centralVertexEdgeJoin G₁ G₂ G₃` when `2 ≤ k₁`, `G₁` is triangle-free, and `Gᵢ` is `kᵢ`-regular on
a nonempty finite vertex set (`i = 1, 2, 3`). -/
theorem charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃]
    [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {G₃ : SimpleGraph V₃} [DecidableRel G₃.Adj]
    {k₁ k₂ k₃ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁)
    (hreg₂ : G₂.IsRegularOfDegree k₂) (hreg₃ : G₃.IsRegularOfDegree k₃)
    (hk₁ : 2 ≤ k₁) (hcf : G₁.CliqueFree 3) :
    ((centralVertexEdgeJoin G₁ G₂ G₃).distanceMatrix ℝ).charpoly =
      (cveQuotientMatrix (Fintype.card V₁) (Fintype.card G₁.edgeSet) k₁
          (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpoly *
        (Polynomial.X + Polynomial.C 2) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        (∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          cveQuadraticFactor k₁ (G₁.adjEigenvalues i)) *
        (∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          (Polynomial.X + Polynomial.C (G₂.adjEigenvalues i + 2))) *
        (∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          (Polynomial.X + Polynomial.C (G₃.adjEigenvalues i + 2))) := by
  have hid := charpoly_distanceMatrix_centralVertexEdgeJoin_mul_X_add_two_pow
    hreg₁ hreg₂ hreg₃ (by omega : 1 ≤ k₁) hcf
  have hle : Fintype.card V₁ ≤ Fintype.card G₁.edgeSet :=
    card_verts_le_card_edgeSet_of_isRegularOfDegree G₁ hreg₁ hk₁
  have hn₁ : 1 ≤ Fintype.card V₁ := Fintype.card_pos
  have hexp :
      (Fintype.card V₁ - 1) + (Fintype.card G₁.edgeSet - Fintype.card V₁) =
        Fintype.card G₁.edgeSet - 1 := by omega
  have h2C : Polynomial.C (2 : ℝ) = Polynomial.C 2 := by norm_num
  have hpow :
      (Polynomial.X + Polynomial.C 2 : ℝ[X]) ^ (Fintype.card G₁.edgeSet - 1) =
        (Polynomial.X + Polynomial.C 2) ^ (Fintype.card V₁ - 1) *
          (Polynomial.X + Polynomial.C 2) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) := by
    rw [← pow_add, hexp]
  rw [hpow] at hid
  have hreg : (Polynomial.X + Polynomial.C 2 : ℝ[X]) ^ (Fintype.card V₁ - 1) ≠ 0 :=
    pow_ne_zero _ (h2C ▸ Polynomial.X_add_C_ne_zero (2 : ℝ))
  exact mul_left_cancel₀ hreg (hid.trans (by ring))

private lemma roots_prod_X_add_C_shift {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (f i + 2))).roots =
      Multiset.map (fun i ↦ -(f i) - 2) s.val := by
  have hrew :
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (f i + 2))) =
        ∏ i ∈ s, (Polynomial.X - Polynomial.C (-(f i) - 2)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_sub, map_neg, map_add]; ring
  have hne : (∏ i ∈ s, (Polynomial.X - Polynomial.C (-(f i) - 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [hrew, Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- Exact multiset of real distance eigenvalues of `centralVertexEdgeJoin G₁ G₂ G₃` when `2 ≤ k₁`,
`G₁` is triangle-free, and `Gᵢ` is `kᵢ`-regular on a nonempty finite vertex set (`i = 1, 2, 3`). -/
theorem roots_charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃]
    [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {G₃ : SimpleGraph V₃} [DecidableRel G₃.Adj]
    {k₁ k₂ k₃ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁)
    (hreg₂ : G₂.IsRegularOfDegree k₂) (hreg₃ : G₃.IsRegularOfDegree k₃)
    (hk₁ : 2 ≤ k₁) (hcf : G₁.CliqueFree 3) :
    ((centralVertexEdgeJoin G₁ G₂ G₃).distanceMatrix ℝ).charpoly.roots =
      Multiset.map (fun i ↦ cveQuadPlusRoot k₁ (G₁.adjEigenvalues i))
          (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val +
        Multiset.map (fun i ↦ cveQuadMinusRoot k₁ (G₁.adjEigenvalues i))
          (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val +
        Multiset.replicate (Fintype.card G₁.edgeSet - Fintype.card V₁) (-2) +
        Multiset.map (fun i ↦ -(G₂.adjEigenvalues i) - 2)
          (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val +
        Multiset.map (fun i ↦ -(G₃.adjEigenvalues i) - 2)
          (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val +
        (cveQuotientMatrix (Fintype.card V₁) (Fintype.card G₁.edgeSet) k₁
          (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpoly.roots := by
  rw [charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le hreg₁ hreg₂ hreg₃ hk₁ hcf]
  let s₁ : Finset (Fin (Fintype.card V₁)) := Finset.univ.erase ⟨0, Fintype.card_pos⟩
  let s₂ : Finset (Fin (Fintype.card V₂)) := Finset.univ.erase ⟨0, Fintype.card_pos⟩
  let s₃ : Finset (Fin (Fintype.card V₃)) := Finset.univ.erase ⟨0, Fintype.card_pos⟩
  have h2C : Polynomial.C (2 : ℝ) = Polynomial.C 2 := by norm_num
  rw [← h2C]
  have hQ :
      (cveQuotientMatrix (Fintype.card V₁) (Fintype.card G₁.edgeSet) k₁
        (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hP0 : (Polynomial.X + Polynomial.C (2 : ℝ)) ^
      (Fintype.card G₁.edgeSet - Fintype.card V₁) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_add_C_ne_zero (2 : ℝ))
  have hfac₁ :
      (∏ i ∈ s₁, cveQuadraticFactor k₁ (G₁.adjEigenvalues i)) =
        (∏ i ∈ s₁, (Polynomial.X - Polynomial.C (cveQuadPlusRoot k₁ (G₁.adjEigenvalues i)))) *
          (∏ i ∈ s₁,
            (Polynomial.X - Polynomial.C (cveQuadMinusRoot k₁ (G₁.adjEigenvalues i)))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      cveQuadraticFactor_eq_mul (neg_le_adjEigenvalues_of_isRegularOfDegree G₁ hreg₁ i)
  have hP1a :
      (∏ i ∈ s₁, (Polynomial.X - Polynomial.C (cveQuadPlusRoot k₁ (G₁.adjEigenvalues i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hP1b :
      (∏ i ∈ s₁, (Polynomial.X - Polynomial.C (cveQuadMinusRoot k₁ (G₁.adjEigenvalues i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hP1 : (∏ i ∈ s₁, cveQuadraticFactor k₁ (G₁.adjEigenvalues i)) ≠ 0 :=
    hfac₁ ▸ mul_ne_zero hP1a hP1b
  have hP2 : (∏ i ∈ s₂, (Polynomial.X + Polynomial.C (G₂.adjEigenvalues i + 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_add_C_ne_zero _
  have hP3 : (∏ i ∈ s₃, (Polynomial.X + Polynomial.C (G₃.adjEigenvalues i + 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_add_C_ne_zero _
  have h12 := mul_ne_zero hQ hP0
  have h123 := mul_ne_zero h12 hP1
  have h1234 := mul_ne_zero h123 hP2
  rw [Polynomial.roots_mul (mul_ne_zero h1234 hP3), Polynomial.roots_mul h1234,
    Polynomial.roots_mul h123, Polynomial.roots_mul h12, Polynomial.roots_pow,
    Polynomial.roots_X_add_C, Multiset.nsmul_singleton, hfac₁,
    Polynomial.roots_mul (mul_ne_zero hP1a hP1b), Polynomial.roots_prod _ _ hP1a,
    Polynomial.roots_prod _ _ hP1b, roots_prod_X_add_C_shift s₂, roots_prod_X_add_C_shift s₃]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  abel

end DistanceSpectrumCVE

/-! ### 5. Boundary Counterexample at `k₁ = 1` (`K₂`) -/

section BoundaryCounterexample

private lemma isRegularOfDegree_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 :=
  fun v ↦ by revert v; decide

private def topFinTwoIdxOne : Fin (Fintype.card (Fin 2)) :=
  ⟨1, by rw [Fintype.card_fin]; exact Nat.one_lt_two⟩

private lemma erase_zero_fin_card_fin_two :
    (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))).erase ⟨0, Fintype.card_pos⟩ =
      {topFinTwoIdxOne} := by
  ext i
  rcases i with ⟨val, hlt⟩
  have hlt2 : val < 2 := by simpa using hlt
  interval_cases val <;> simp [topFinTwoIdxOne]

private lemma adjEigenvalues_one_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).adjEigenvalues topFinTwoIdxOne = -1 := by
  have htail := sum_adjEigenvalues_tail_eq_neg_of_isRegularOfDegree (⊤ : SimpleGraph (Fin 2))
    isRegularOfDegree_top_fin_two
  rw [erase_zero_fin_card_fin_two, Finset.sum_singleton] at htail
  simpa using htail

private lemma eval_neg_two_charpoly_cveQuotientMatrix_top_fin_two :
    (cveQuotientMatrix 2 1 1 2 1 2 1).charpoly.eval (-2) = -90 := by
  rw [Matrix.eval_charpoly]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.scalar (Fin 4) (-2 : ℝ) - cveQuotientMatrix 2 1 1 2 1 2 1
  change M.det = -90
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [M, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    cveQuotientMatrix_apply, Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove]
  norm_num

/-- For `G₁ = G₂ = G₃ = K₂ = (⊤ : SimpleGraph (Fin 2))`, the real distance characteristic
polynomial of `K₂^C ▷ (K₂^V ∪ K₂^E)` equals
`(cveQuotientMatrix 2 1 1 2 1 2 1).charpoly * (X + C 2) * (X + C 1) ^ 2`. -/
theorem charpoly_distanceMatrix_centralVertexEdgeJoin_top_fin_two :
    ((centralVertexEdgeJoin
        (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
        (⊤ : SimpleGraph (Fin 2))).distanceMatrix ℝ).charpoly =
      (cveQuotientMatrix 2 1 1 2 1 2 1).charpoly *
        (Polynomial.X + Polynomial.C 2) *
        (Polynomial.X + Polynomial.C 1) ^ 2 := by
  let K₂ := (⊤ : SimpleGraph (Fin 2))
  have hreg : K₂.IsRegularOfDegree 1 := isRegularOfDegree_top_fin_two
  have hcf : K₂.CliqueFree 3 := cliqueFree_of_card_lt (by decide)
  have hid := charpoly_distanceMatrix_centralVertexEdgeJoin_mul_X_add_two_pow
    hreg hreg hreg (le_refl 1) hcf
  have hcardV : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hcardE : Fintype.card K₂.edgeSet = 1 := by
    rw [card_edgeSet, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  rw [erase_zero_fin_card_fin_two, Finset.prod_singleton, Finset.prod_singleton,
    adjEigenvalues_one_top_fin_two, hcardV, hcardE] at hid
  have hquad : cveQuadraticFactor ((1 : ℕ) : ℝ) (-1) = (Polynomial.X + Polynomial.C 2) ^ 2 := by
    rw [cveQuadraticFactor_def]
    norm_num
    simp only [map_ofNat]
    ring
  have hlin : Polynomial.X + Polynomial.C ((-1 : ℝ) + 2) = Polynomial.X + Polynomial.C 1 := by
    congr 1; norm_num
  have h2C : Polynomial.C (2 : ℝ) = Polynomial.C 2 := by norm_num
  rw [Nat.sub_self, pow_zero, mul_one, show 2 - 1 = 1 by rfl, pow_one, hquad, hlin] at hid
  exact mul_left_cancel₀ (h2C ▸ Polynomial.X_add_C_ne_zero (2 : ℝ)) (hid.trans (by ring))

/-- In `centralVertexEdgeJoin K₂ K₂ K₂` (`K₂ = (⊤ : SimpleGraph (Fin 2))`), the eigenvalue `-2`
has algebraic multiplicity `1` in the real distance characteristic polynomial. -/
theorem count_neg_two_roots_distanceMatrix_centralVertexEdgeJoin_top_fin_two :
    Multiset.count (-2 : ℝ)
        ((centralVertexEdgeJoin
          (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
          (⊤ : SimpleGraph (Fin 2))).distanceMatrix ℝ).charpoly.roots = 1 := by
  rw [charpoly_distanceMatrix_centralVertexEdgeJoin_top_fin_two]
  have h2C : Polynomial.C (2 : ℝ) = Polynomial.C 2 := by norm_num
  have h1C : Polynomial.C (1 : ℝ) = Polynomial.C 1 := by norm_num
  rw [← h2C, ← h1C]
  have hQ : (cveQuotientMatrix 2 1 1 2 1 2 1).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hX2 : Polynomial.X + Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_add_C_ne_zero (2 : ℝ)
  have hX1 : (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_add_C_ne_zero (1 : ℝ))
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hQ hX2) hX1),
    Polynomial.roots_mul (mul_ne_zero hQ hX2),
    Polynomial.roots_X_add_C, Polynomial.roots_pow, Polynomial.roots_X_add_C,
    Multiset.count_add, Multiset.count_add]
  have hnotMemQ : (-2 : ℝ) ∉ (cveQuotientMatrix 2 1 1 2 1 2 1).charpoly.roots := fun hmem ↦ by
    have heval := (Polynomial.mem_roots hQ).mp hmem
    rw [Polynomial.IsRoot.def, eval_neg_two_charpoly_cveQuotientMatrix_top_fin_two] at heval
    norm_num at heval
  have hcountQ : Multiset.count (-2 : ℝ) (cveQuotientMatrix 2 1 1 2 1 2 1).charpoly.roots = 0 :=
    Multiset.count_eq_zero.mpr hnotMemQ
  have hcount2 : Multiset.count (-2 : ℝ) ({-2} : Multiset ℝ) = 1 := by simp
  have hcount1 : Multiset.count (-2 : ℝ) (2 • ({-1} : Multiset ℝ)) = 0 := by
    rw [Multiset.count_nsmul, Multiset.count_singleton]; norm_num
  omega

/-- Complete `k₁ = 1` (`K₂`) sharpness witness: `(⊤ : SimpleGraph (Fin 2))` is connected,
`1`-regular, and triangle-free, yet `|E(K₂)| = 1 < 2 = |V(K₂)|`, both quadratic roots at the
non-leading eigenvalue `θ₁₂ = -1` equal `-2` (producing `-2` twice), while `-2` has multiplicity
only `1` in the real distance characteristic polynomial of `K₂^C ▷ (K₂^V ∪ K₂^E)`. -/
theorem counterexample_centralVertexEdgeJoin_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 ∧
      (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 ∧
      Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet < Fintype.card (Fin 2) ∧
      cveQuadPlusRoot 1
          ((⊤ : SimpleGraph (Fin 2)).adjEigenvalues
            ⟨1, by rw [Fintype.card_fin]; exact Nat.one_lt_two⟩) = -2 ∧
      cveQuadMinusRoot 1
          ((⊤ : SimpleGraph (Fin 2)).adjEigenvalues
            ⟨1, by rw [Fintype.card_fin]; exact Nat.one_lt_two⟩) = -2 ∧
      Multiset.count (-2 : ℝ)
          ((centralVertexEdgeJoin
            (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
            (⊤ : SimpleGraph (Fin 2))).distanceMatrix ℝ).charpoly.roots = 1 := by
  refine ⟨connected_top, isRegularOfDegree_top_fin_two, cliqueFree_of_card_lt (by decide),
    card_edgeSet_top_fin_two_lt_card_verts, ?_, ?_,
    count_neg_two_roots_distanceMatrix_centralVertexEdgeJoin_top_fin_two⟩
  · change cveQuadPlusRoot 1 ((⊤ : SimpleGraph (Fin 2)).adjEigenvalues topFinTwoIdxOne) = -2
    rw [adjEigenvalues_one_top_fin_two, cveQuadPlusRoot_def]; norm_num
  · change cveQuadMinusRoot 1 ((⊤ : SimpleGraph (Fin 2)).adjEigenvalues topFinTwoIdxOne) = -2
    rw [adjEigenvalues_one_top_fin_two, cveQuadMinusRoot_def]; norm_num

end BoundaryCounterexample

end Papers.arxiv_2210_01497
