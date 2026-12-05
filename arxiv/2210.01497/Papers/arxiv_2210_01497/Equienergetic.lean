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

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2210_01497.DistanceSpectrum

import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import Papers.arxiv_2210_01497.LineGraphSpectrum
import Papers.arxiv_2210_01497.TopologicalIndices

/-!
# Distance-Equienergetic Families of Central Vertex-Edge Joins (`arXiv:2210.01497v1`)

This module formalizes Section 2, Theorem 2.3 and the accompanying non-`D`-cospectral
`D`-equienergetic diameter-`3` constructions from Haritha T and Chithra A. V., *On the distance
spectrum and distance-based topological indices of central vertex-edge join of three graphs*
(`arXiv:2210.01497v1`).

For any integer partition `P : List ℕ` into cycle lengths at least `3`, we construct the disjoint
union of cycles `Papers.arxiv_2210_01497.cycleUnion P` on
`Papers.arxiv_2210_01497.CycleUnionVerts P`, prove its vertex count `P.sum`, `2`-regularity,
adjacency characteristic polynomial factorization, and spectral bounds in `[-2, 2]`, establish
Theorem 2.3 showing that `H₁^C ▷ ((cycleUnion P)^V ∪ H₂^E)` has identical order, diameter `3`,
and distance energy across all partitions `P` of `a`, and exhibit the explicit `16`-vertex pair
`C₄^C ▷ (C₆^V ∪ K₂^E)` vs `C₄^C ▷ ((C₃ ⊔ C₃)^V ∪ K₂^E)` that is `D`-equienergetic of diameter
`3` yet non-`D`-cospectral and non-isomorphic.

## Main declarations

- **Disjoint unions of cycles (`C_P`)**: `Papers.arxiv_2210_01497.CycleUnionVerts`,
  `Papers.arxiv_2210_01497.card_cycleUnionVerts`,
  `Papers.arxiv_2210_01497.nonempty_cycleUnionVerts`, `Papers.arxiv_2210_01497.cycleUnion`,
  `Papers.arxiv_2210_01497.isRegularOfDegree_cycleUnion`,
  `Papers.arxiv_2210_01497.charpoly_adjMatrix_cycleUnion`,
  `Papers.arxiv_2210_01497.neg_two_le_adjEigenvalues_cycleUnion`,
  `Papers.arxiv_2210_01497.cycleUnionSingletonIso`.
- **Distance energy invariance and Theorem 2.3**:
  `Papers.arxiv_2210_01497.distanceEnergy_centralVertexEdgeJoin_eq_of_two_le_adjEigenvalues`,
  `Papers.arxiv_2210_01497.isDistEquienergetic_centralVertexEdgeJoin_cycleUnion`,
  `Papers.arxiv_2210_01497.diam_centralVertexEdgeJoin_eq_three`.
- **Explicit non-`D`-cospectral `D`-equienergetic witness (`a = 6`)**:
  `Papers.arxiv_2210_01497.equienergeticWitnessC6`,
  `Papers.arxiv_2210_01497.equienergeticWitnessC3C3`,
  `Papers.arxiv_2210_01497.not_isDistCospectral_equienergeticWitnesses`,
  `Papers.arxiv_2210_01497.equienergeticWitnesses_nonCospectral`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.01497v1`, 2022-10-04):
- Section 1 (line 147): diameter-`3` `D`-equienergetic graphs
  (`diam_centralVertexEdgeJoin_eq_three`, `equienergeticWitnesses_nonCospectral`).
- Section 2, partition-of-cycles setup and Theorem 2.3 (lines 264–284):
  `CycleUnionVerts`, `cycleUnion`, `isRegularOfDegree_cycleUnion`,
  `distanceEnergy_centralVertexEdgeJoin_eq_of_two_le_adjEigenvalues`,
  `isDistEquienergetic_centralVertexEdgeJoin_cycleUnion`,
  `equienergeticWitnesses_nonCospectral`.
-/

@[expose] public section

open Finset
open scoped Matrix Polynomial

namespace Papers.arxiv_2210_01497

open SimpleGraph

/-! ### 1. Disjoint Unions of Cycles (`C_P`) -/

section CycleUnion

/-- The vertex type of the disjoint union of cycle graphs indexed by a list `P : List ℕ` of cycle
lengths. -/
def CycleUnionVerts : List ℕ → Type
  | [] => Empty
  | p :: ps => Fin p ⊕ CycleUnionVerts ps

/-- Definitional recursion for `SimpleGraph.CycleUnionVerts` on `[]`. -/
theorem cycleUnionVerts_nil : CycleUnionVerts [] = Empty := rfl

/-- Definitional recursion for `SimpleGraph.CycleUnionVerts` on `p :: ps`. -/
theorem cycleUnionVerts_cons (p : ℕ) (ps : List ℕ) :
    CycleUnionVerts (p :: ps) = (Fin p ⊕ CycleUnionVerts ps) := rfl

/-- Decidable equality on `SimpleGraph.CycleUnionVerts P`. -/
instance instDecidableEqCycleUnionVerts : (P : List ℕ) → DecidableEq (CycleUnionVerts P)
  | [] => inferInstanceAs (DecidableEq Empty)
  | p :: ps =>
    let _ := instDecidableEqCycleUnionVerts ps
    inferInstanceAs (DecidableEq (Fin p ⊕ CycleUnionVerts ps))

/-- Finite enumeration of `SimpleGraph.CycleUnionVerts P`. -/
instance instFintypeCycleUnionVerts : (P : List ℕ) → Fintype (CycleUnionVerts P)
  | [] => inferInstanceAs (Fintype Empty)
  | p :: ps =>
    let _ := instFintypeCycleUnionVerts ps
    inferInstanceAs (Fintype (Fin p ⊕ CycleUnionVerts ps))

/-- The cardinality of `SimpleGraph.CycleUnionVerts P` equals `P.sum`. -/
@[simp]
theorem card_cycleUnionVerts : (P : List ℕ) → Fintype.card (CycleUnionVerts P) = P.sum
  | [] => Fintype.card_empty
  | p :: ps => by
    change Fintype.card (Fin p ⊕ CycleUnionVerts ps) = (p :: ps).sum
    rw [Fintype.card_sum, Fintype.card_fin, card_cycleUnionVerts ps, List.sum_cons]

/-- Whenever `P ≠ []` and every part of `P` is positive (in particular `≥ 3`), `CycleUnionVerts P`
is nonempty. -/
theorem nonempty_cycleUnionVerts {P : List ℕ} (hne : P ≠ []) (hP : ∀ p ∈ P, 3 ≤ p) :
    Nonempty (CycleUnionVerts P) := by
  cases P with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp : 0 < p := by have := hP p List.mem_cons_self; omega
    exact ⟨Sum.inl ⟨0, hp⟩⟩

/-- The disjoint union `C_P` of cycle graphs `cycleGraph p` over `p ∈ P`. -/
def cycleUnion : (P : List ℕ) → SimpleGraph (CycleUnionVerts P)
  | [] => ⊥
  | p :: ps => cycleGraph p ⊕g cycleUnion ps

/-- Definitional expansion of `SimpleGraph.cycleUnion` on `[]`. -/
theorem cycleUnion_nil : cycleUnion [] = (⊥ : SimpleGraph Empty) := rfl

/-- Definitional expansion of `SimpleGraph.cycleUnion` on `p :: ps`. -/
theorem cycleUnion_cons (p : ℕ) (ps : List ℕ) :
    cycleUnion (p :: ps) = (cycleGraph p ⊕g cycleUnion ps) := rfl

/-- Decidable adjacency on `SimpleGraph.cycleUnion P`. -/
instance instDecidableRelCycleUnionAdj : (P : List ℕ) → DecidableRel (cycleUnion P).Adj
  | [] => inferInstanceAs (DecidableRel (⊥ : SimpleGraph Empty).Adj)
  | p :: ps =>
    let _ := instDecidableRelCycleUnionAdj ps
    TauCeti.instDecidableRelSumAdj (cycleGraph p) (cycleUnion ps)

private lemma degree_sum_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u : V)
    [Fintype (G.neighborSet u)] [Fintype ((G ⊕g H).neighborSet (.inl u))] :
    (G ⊕g H).degree (.inl u) = G.degree u := by
  let eqv : (G ⊕g H).neighborSet (.inl u) ≃ G.neighborSet u :=
    { toFun := fun ⟨y, hy⟩ ↦
        match y, hy with
        | .inl x, hy => ⟨x, (sum_adj_inl (G := G) (H := H)).mp hy⟩
        | .inr w, hy => (not_adj_sum_inl_inr (G := G) (H := H) u w hy).elim
      invFun := fun ⟨x, hx⟩ ↦ ⟨.inl x, (sum_adj_inl (G := G) (H := H)).mpr hx⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        rcases y with x | w
        · rfl
        · exact (not_adj_sum_inl_inr (G := G) (H := H) u w hy).elim
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr eqv

private lemma degree_sum_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W)
    [Fintype (H.neighborSet w)] [Fintype ((G ⊕g H).neighborSet (.inr w))] :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  let eqv : (G ⊕g H).neighborSet (.inr w) ≃ H.neighborSet w :=
    { toFun := fun ⟨z, hz⟩ ↦
        match z, hz with
        | .inl u, hz => (not_adj_sum_inl_inr (G := G) (H := H) u w ((G ⊕g H).adj_symm hz)).elim
        | .inr y, hz => ⟨y, (sum_adj_inr (G := G) (H := H)).mp hz⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨.inr y, (sum_adj_inr (G := G) (H := H)).mpr hy⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with u | y
        · exact (not_adj_sum_inl_inr (G := G) (H := H) u w ((G ⊕g H).adj_symm hz)).elim
        · rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr eqv

/-- If every part of `P` is at least `3`, then `cycleUnion P` is `2`-regular. -/
theorem isRegularOfDegree_cycleUnion :
    {P : List ℕ} → (∀ p ∈ P, 3 ≤ p) → (cycleUnion P).IsRegularOfDegree 2
  | [], _ => fun x ↦ Empty.elim x
  | p :: ps, hP => by
    have hp : 3 ≤ p := hP p List.mem_cons_self
    have hps : ∀ q ∈ ps, 3 ≤ q := fun q hq ↦ hP q (List.mem_cons_of_mem p hq)
    have hreg_p := isRegularOfDegree_cycleGraph hp
    have hreg_ps := isRegularOfDegree_cycleUnion hps
    rintro (u | w)
    · exact (@degree_sum_inl (Fin p) (CycleUnionVerts ps) (cycleGraph p) (cycleUnion ps) u _
        ((inferInstance : LocallyFinite (cycleUnion (p :: ps))) (.inl u))).trans (hreg_p u)
    · exact (@degree_sum_inr (Fin p) (CycleUnionVerts ps) (cycleGraph p) (cycleUnion ps) w _
        ((inferInstance : LocallyFinite (cycleUnion (p :: ps))) (.inr w))).trans (hreg_ps w)

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `cycleUnion P`
is the product of the characteristic polynomials of `cycleGraph p` over `p ∈ P`. -/
theorem charpoly_adjMatrix_cycleUnion (R : Type*) [CommRing R] :
    (P : List ℕ) →
      ((cycleUnion P).adjMatrix R).charpoly =
        (P.map fun p ↦ ((cycleGraph p).adjMatrix R).charpoly).prod
  | [] => by
    rw [List.map_nil, List.prod_nil]
    exact charpoly_adjMatrix_of_isEmpty (⊥ : SimpleGraph Empty) R
  | p :: ps => by
    rw [List.map_cons, List.prod_cons, ← charpoly_adjMatrix_cycleUnion R ps]
    exact charpoly_adjMatrix_sum (cycleGraph p) (cycleUnion ps) R

/-- Every real adjacency eigenvalue of `cycleUnion P` (with parts `≥ 3`) is at least `-2`. -/
theorem neg_two_le_adjEigenvalues_cycleUnion {P : List ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    (i : Fin (Fintype.card (CycleUnionVerts P))) :
    (-2 : ℝ) ≤ (cycleUnion P).adjEigenvalues i := by
  simpa using neg_le_adjEigenvalues_of_isRegularOfDegree (cycleUnion P)
    (isRegularOfDegree_cycleUnion hP) i

/-- For a single-part list `[p]`, `cycleUnion [p]` is canonically isomorphic to `cycleGraph p`. -/
def cycleUnionSingletonIso (p : ℕ) : cycleUnion [p] ≃g cycleGraph p where
  toFun
    | .inl u => u
    | .inr e => Empty.elim e
  invFun u := .inl u
  left_inv
    | .inl _ => rfl
    | .inr e => Empty.elim e
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    rcases x with u | e <;> rcases y with v | f
    · exact (sum_adj_inl (G := cycleGraph p) (H := cycleUnion [])).symm
    · exact Empty.elim f
    · exact Empty.elim e
    · exact Empty.elim e

end CycleUnion

/-! ### 2. Distance Energy Formula and Theorem 2.3 -/

section DistanceEnergyTheorem23

private lemma sum_abs_roots_tail_shift_two {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k)
    (hle : ∀ i : Fin (Fintype.card V), (-2 : ℝ) ≤ G.adjEigenvalues i) :
    ((∏ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))).erase ⟨0, Fintype.card_pos⟩,
        (Polynomial.X + Polynomial.C (G.adjEigenvalues i + 2))).roots.map abs).sum =
      2 * ((Fintype.card V : ℝ) - 1) - (k : ℝ) := by
  let s : Finset (Fin (Fintype.card V)) := Finset.univ.erase ⟨0, Fintype.card_pos⟩
  have hpow :
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (G.adjEigenvalues i + 2))) =
        ∏ i ∈ s, (Polynomial.X + Polynomial.C (G.adjEigenvalues i + 2)) ^ (1 : ℕ) := by
    simp
  rw [hpow, Matrix.sum_abs_roots_prod_X_add_C_pow]
  have habs : ∀ i ∈ s, ((1 : ℕ) : ℝ) * |G.adjEigenvalues i + 2| = G.adjEigenvalues i + 2 :=
    fun i _ ↦ by
      rw [Nat.cast_one, one_mul, abs_of_nonneg (by linarith [hle i])]
  rw [Finset.sum_congr rfl habs, Finset.sum_add_distrib,
    sum_adjEigenvalues_tail_eq_neg_of_isRegularOfDegree G hreg, Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hpos, Nat.cast_one]
  rw [hcard]
  ring

/-- Exact distance energy formula for `centralVertexEdgeJoin H₁ G₂ H₂` whenever `H₁` is `k₁`-regular
(`1 ≤ k₁`) and triangle-free, and `G₂`, `H₂` are `k₂`-, `k₃`-regular with all adjacency eigenvalues
at least `-2`: the distance energy depends on `G₂` and `H₂` solely through their orders and
degrees `(Fintype.card V₂, k₂)` and `(Fintype.card V₃, k₃)`. -/
theorem distanceEnergy_centralVertexEdgeJoin_eq_of_two_le_adjEigenvalues
    {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃]
    [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    {H₁ : SimpleGraph V₁} [DecidableRel H₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {H₂ : SimpleGraph V₃} [DecidableRel H₂.Adj]
    {k₁ k₂ k₃ : ℕ}
    (hreg₁ : H₁.IsRegularOfDegree k₁) (hreg₂ : G₂.IsRegularOfDegree k₂)
    (hreg₃ : H₂.IsRegularOfDegree k₃) (hk₁ : 1 ≤ k₁) (hcf : H₁.CliqueFree 3)
    (hle₂ : ∀ i, (-2 : ℝ) ≤ G₂.adjEigenvalues i)
    (hle₃ : ∀ i, (-2 : ℝ) ≤ H₂.adjEigenvalues i) :
    distanceEnergy (centralVertexEdgeJoin H₁ G₂ H₂) =
      (cveQuotientMatrix (Fintype.card V₁) (Fintype.card H₁.edgeSet) k₁
          (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpolyEnergy +
        ((∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
            cveQuadraticFactor k₁ (H₁.adjEigenvalues i)).roots.map abs).sum +
        2 * ((Fintype.card H₁.edgeSet - 1 : ℕ) : ℝ) -
        2 * ((Fintype.card V₁ - 1 : ℕ) : ℝ) +
        (2 * ((Fintype.card V₂ : ℝ) - 1) - (k₂ : ℝ)) +
        (2 * ((Fintype.card V₃ : ℝ) - 1) - (k₃ : ℝ)) := by
  have hid := charpoly_distanceMatrix_centralVertexEdgeJoin_mul_X_add_two_pow
    hreg₁ hreg₂ hreg₃ hk₁ hcf
  have h2C : Polynomial.C (2 : ℝ) = Polynomial.C 2 := by norm_num
  rw [← h2C] at hid
  let Q := (cveQuotientMatrix (Fintype.card V₁) (Fintype.card H₁.edgeSet) k₁
    (Fintype.card V₂) k₂ (Fintype.card V₃) k₃).charpoly
  let P₀ := (Polynomial.X + Polynomial.C (2 : ℝ)) ^ (Fintype.card H₁.edgeSet - 1)
  let P₁ := ∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
    cveQuadraticFactor k₁ (H₁.adjEigenvalues i)
  let P₂ := ∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
    (Polynomial.X + Polynomial.C (G₂.adjEigenvalues i + 2))
  let P₃ := ∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
    (Polynomial.X + Polynomial.C (H₂.adjEigenvalues i + 2))
  let L₀ := (Polynomial.X + Polynomial.C (2 : ℝ)) ^ (Fintype.card V₁ - 1)
  let D := (centralVertexEdgeJoin H₁ G₂ H₂).distanceMatrix ℝ
  have hL₀ : L₀ ≠ 0 := pow_ne_zero _ (Polynomial.X_add_C_ne_zero (2 : ℝ))
  have hD : D.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hQ : Q ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hP₀ : P₀ ≠ 0 := pow_ne_zero _ (Polynomial.X_add_C_ne_zero (2 : ℝ))
  have hP₁ : P₁ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [cveQuadraticFactor_eq_mul (neg_le_adjEigenvalues_of_isRegularOfDegree H₁ hreg₁ i)]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hP₂ : P₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_add_C_ne_zero _
  have hP₃ : P₃ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_add_C_ne_zero _
  have hlhs := Matrix.sum_abs_roots_mul hL₀ hD
  rw [hid] at hlhs
  rw [Matrix.sum_abs_roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hQ hP₀) hP₁) hP₂) hP₃,
    Matrix.sum_abs_roots_mul (mul_ne_zero (mul_ne_zero hQ hP₀) hP₁) hP₂,
    Matrix.sum_abs_roots_mul (mul_ne_zero hQ hP₀) hP₁,
    Matrix.sum_abs_roots_mul hQ hP₀] at hlhs
  have hsumL₀ : (L₀.roots.map abs).sum = 2 * ((Fintype.card V₁ - 1 : ℕ) : ℝ) := by
    dsimp only [L₀]
    rw [Matrix.sum_map_abs_roots_X_add_C_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hsumP₀ : (P₀.roots.map abs).sum = 2 * ((Fintype.card H₁.edgeSet - 1 : ℕ) : ℝ) := by
    dsimp only [P₀]
    rw [Matrix.sum_map_abs_roots_X_add_C_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hsumP₂ := sum_abs_roots_tail_shift_two hreg₂ hle₂
  have hsumP₃ := sum_abs_roots_tail_shift_two hreg₃ hle₃
  rw [distanceEnergy_eq_charpolyEnergy (centralVertexEdgeJoin H₁ G₂ H₂), Matrix.charpolyEnergy_def]
  rw [← Matrix.charpolyEnergy_def (cveQuotientMatrix _ _ _ _ _ _ _)] at hlhs
  dsimp only [P₁, P₂, P₃, D] at hlhs
  rw [hsumL₀, hsumP₀, hsumP₂, hsumP₃] at hlhs
  linarith

/-- Let `H₁` be a `k₁`-regular (`1 ≤ k₁`) triangle-free graph on a nonempty finite vertex set `V₁`,
and let `H₂` be a `k₂`-regular graph on a nonempty finite vertex set `V₂` whose adjacency
eigenvalues are all at least `-2`. Then for any two nonempty lists `P₁, P₂ : List ℕ` with equal
sum `P₁.sum = P₂.sum` and parts at least `3`, the central vertex-edge joins
`H₁^C ▷ ((cycleUnion P₁)^V ∪ H₂^E)` and `H₁^C ▷ ((cycleUnion P₂)^V ∪ H₂^E)` are
`D`-equienergetic. -/
theorem isDistEquienergetic_centralVertexEdgeJoin_cycleUnion
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {H₁ : SimpleGraph V₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph V₂} [DecidableRel H₂.Adj]
    {k₁ k₂ : ℕ} (hreg₁ : H₁.IsRegularOfDegree k₁) (hk₁ : 1 ≤ k₁) (hcf : H₁.CliqueFree 3)
    (hreg₂ : H₂.IsRegularOfDegree k₂) (hle₂ : ∀ i, (-2 : ℝ) ≤ H₂.adjEigenvalues i)
    {P₁ P₂ : List ℕ} (hne₁ : P₁ ≠ []) (hne₂ : P₂ ≠ [])
    (hP₁ : ∀ p ∈ P₁, 3 ≤ p) (hP₂ : ∀ p ∈ P₂, 3 ≤ p)
    (hsum : P₁.sum = P₂.sum) :
    IsDistEquienergetic (centralVertexEdgeJoin H₁ (cycleUnion P₁) H₂)
      (centralVertexEdgeJoin H₁ (cycleUnion P₂) H₂) := by
  have : Nonempty (CycleUnionVerts P₁) := nonempty_cycleUnionVerts hne₁ hP₁
  have : Nonempty (CycleUnionVerts P₂) := nonempty_cycleUnionVerts hne₂ hP₂
  refine ⟨?_, ?_⟩
  · rw [card_verts_centralVertexEdgeJoin, card_verts_centralVertexEdgeJoin,
      card_cycleUnionVerts, card_cycleUnionVerts, hsum]
  · rw [distanceEnergy_centralVertexEdgeJoin_eq_of_two_le_adjEigenvalues
        hreg₁ (isRegularOfDegree_cycleUnion hP₁) hreg₂ hk₁ hcf
        (neg_two_le_adjEigenvalues_cycleUnion hP₁) hle₂,
      distanceEnergy_centralVertexEdgeJoin_eq_of_two_le_adjEigenvalues
        hreg₁ (isRegularOfDegree_cycleUnion hP₂) hreg₂ hk₁ hcf
        (neg_two_le_adjEigenvalues_cycleUnion hP₂) hle₂,
      card_cycleUnionVerts, card_cycleUnionVerts, hsum]

/-- Whenever `V₁, V₂, V₃` are nonempty finite types and every vertex of `G₁` has a nonempty
incidence set, `centralVertexEdgeJoin G₁ G₂ G₃` has diameter `3`. -/
theorem diam_centralVertexEdgeJoin_eq_three
    {V₁ V₂ V₃ : Type*} [Finite V₁] [Finite V₂] [Finite V₃]
    [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) :
    (centralVertexEdgeJoin G₁ G₂ G₃).diam = 3 := by
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  have hconn := connected_centralVertexEdgeJoin (G₂ := G₂) (G₃ := G₃) h₁
  have hediam : (centralVertexEdgeJoin G₁ G₂ G₃).ediam = 3 := by
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · have hlt : (centralVertexEdgeJoin G₁ G₂ G₃).eccent x ≠ ⊤ := by
        obtain ⟨y, hy⟩ := (centralVertexEdgeJoin G₁ G₂ G₃).exists_edist_eq_eccent_of_finite x
        exact hy ▸ edist_ne_top_iff_reachable.mpr (hconn x y)
      rw [← ENat.natCast_toNat hlt]
      have hle : ((centralVertexEdgeJoin G₁ G₂ G₃).eccent x).toNat ≤ 3 := by
        classical
        rcases x with (u | e) | (v | w)
        · rw [toNat_eccent_centralVertexEdgeJoin_inl_inl G₂ G₃ h₁ u]; split_ifs <;> omega
        · rw [toNat_eccent_centralVertexEdgeJoin_inl_inr G₂ G₃ h₁ e]; split_ifs <;> omega
        · rw [toNat_eccent_centralVertexEdgeJoin_inr_inl G₂ G₃ h₁ v]
        · rw [toNat_eccent_centralVertexEdgeJoin_inr_inr G₂ G₃ h₁ w]
      exact_mod_cast hle
    · have hv₀ : ((centralVertexEdgeJoin G₁ G₂ G₃).eccent (.inr (.inl v₀))).toNat = 3 :=
        toNat_eccent_centralVertexEdgeJoin_inr_inl G₂ G₃ h₁ v₀
      have hlt : (centralVertexEdgeJoin G₁ G₂ G₃).eccent (.inr (.inl v₀)) ≠ ⊤ := by
        obtain ⟨y, hy⟩ :=
          (centralVertexEdgeJoin G₁ G₂ G₃).exists_edist_eq_eccent_of_finite (.inr (.inl v₀))
        exact hy ▸ edist_ne_top_iff_reachable.mpr (hconn (.inr (.inl v₀)) y)
      have hev : (centralVertexEdgeJoin G₁ G₂ G₃).eccent (.inr (.inl v₀)) = 3 := by
        rw [← ENat.natCast_toNat hlt, hv₀]; rfl
      exact hev ▸ eccent_le_ediam
  exact Nat.cast_injective (R := ℕ∞)
    ((natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn)).trans hediam)

end DistanceEnergyTheorem23

/-! ### 3. Explicit Non-`D`-Cospectral `D`-Equienergetic Witness (`a = 6`) -/

section NonCospectralWitness

/-- First `16`-vertex member `C₄^C ▷ (C₆^V ∪ K₂^E)` of the `a = 6` cycle-partition family, using
partition `[6]`. -/
abbrev equienergeticWitnessC6 :
    SimpleGraph
      (((Fin 4 ⊕ (cycleGraph 4).edgeSet) ⊕ (CycleUnionVerts [6] ⊕ Fin 2))) :=
  centralVertexEdgeJoin (cycleGraph 4) (cycleUnion [6]) (⊤ : SimpleGraph (Fin 2))

/-- Second `16`-vertex member `C₄^C ▷ ((C₃ ⊔ C₃)^V ∪ K₂^E)` of the `a = 6` cycle-partition family,
using partition `[3, 3]`. -/
abbrev equienergeticWitnessC3C3 :
    SimpleGraph
      (((Fin 4 ⊕ (cycleGraph 4).edgeSet) ⊕ (CycleUnionVerts [3, 3] ⊕ Fin 2))) :=
  centralVertexEdgeJoin (cycleGraph 4) (cycleUnion [3, 3]) (⊤ : SimpleGraph (Fin 2))

private lemma cliqueFree_three_cycleGraph_four : (cycleGraph 4).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp ht
  rw [cycleGraph_adj (n := 2)] at hab hac hbc
  clear t ht
  revert a b c hab hac hbc; decide

private lemma card_edgeSet_cycleGraph_four : Fintype.card (cycleGraph 4).edgeSet = 4 := by
  rw [card_edgeSet]
  decide

private lemma isRegularOfDegree_top_fin_two' : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 :=
  fun v ↦ by revert v; decide

private lemma neg_two_le_adjEigenvalues_top_fin_two
    (i : Fin (Fintype.card (Fin 2))) :
    (-2 : ℝ) ≤ (⊤ : SimpleGraph (Fin 2)).adjEigenvalues i := by
  have h := neg_le_adjEigenvalues_of_isRegularOfDegree (⊤ : SimpleGraph (Fin 2))
    isRegularOfDegree_top_fin_two' i
  norm_num at h
  linarith

private lemma eval_neg_four_cveQuotientMatrix_witness :
    (cveQuotientMatrix 4 4 2 6 2 2 1).charpoly.eval (-4) = -3600 := by
  rw [Matrix.eval_charpoly]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.scalar (Fin 4) (-4 : ℝ) - cveQuotientMatrix 4 4 2 6 2 2 1
  change M.det = -3600
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [M, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    cveQuotientMatrix_apply, Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove]
  norm_num

private lemma eval_neg_four_cveQuadraticFactor_two_ne_zero {θ : ℝ} (hθ : -2 ≤ θ) :
    (cveQuadraticFactor 2 θ).eval (-4) ≠ 0 := by
  rw [cveQuadraticFactor_def]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  intro h0
  linarith

private lemma two_count_roots_cycleUnion_three_three :
    2 ≤ Multiset.count (2 : ℝ) ((cycleUnion [3, 3]).adjMatrix ℝ).charpoly.roots := by
  rw [charpoly_adjMatrix_cycleUnion ℝ [3, 3]]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hmon : (((cycleGraph 3).adjMatrix ℝ).charpoly).Monic := Matrix.charpoly_monic _
  rw [Polynomial.roots_mul (mul_ne_zero hmon.ne_zero hmon.ne_zero), Multiset.count_add]
  have hmem : (2 : ℝ) ∈ ((cycleGraph 3).adjMatrix ℝ).charpoly.roots := by
    rw [mem_roots_charpoly_cycleGraph_iff (by omega : 3 ≤ 3)]
    exact ⟨0, by omega, by simp⟩
  have hpos : 1 ≤ Multiset.count (2 : ℝ) ((cycleGraph 3).adjMatrix ℝ).charpoly.roots :=
    Multiset.count_pos.mpr hmem
  omega

private lemma eigenvalueMultiplicity_cycleGraph_two {n : ℕ} (hn : 3 ≤ n) :
    Multiset.count (2 : ℝ) ((cycleGraph n).adjMatrix ℝ).charpoly.roots = 1 := by
  have h1 := finrank_adjEuclideanEigenspace_cycleGraph_two hn
  have h2 := (cycleGraph n).finrank_eigenspace_eq_eigenvalueMultiplicity 2
  let e : (cycleGraph n).eigenspace 2 ≃ₗ[ℝ] (cycleGraph n).adjEuclideanEigenspace 2 :=
    { toFun := fun u ↦ ⟨WithLp.toLp 2 u.1,
        ((cycleGraph n).mem_adjEuclideanEigenspace_iff 2 _).mpr
          ((mem_eigenspace_iff _ _ _).mp u.2)⟩
      invFun := fun w ↦ ⟨⇑w.1,
        (mem_eigenspace_iff _ _ _).mpr
          (((cycleGraph n).mem_adjEuclideanEigenspace_iff 2 _).mp w.2)⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [← e.finrank_eq, h2, eigenvalueMultiplicity_def, spectrumMultiset_def] at h1
  exact h1

private lemma two_count_roots_cycleUnion_six :
    Multiset.count (2 : ℝ) ((cycleUnion [6]).adjMatrix ℝ).charpoly.roots = 1 := by
  rw [(cycleUnionSingletonIso 6).charpoly_adjMatrix_eq ℝ]
  exact eigenvalueMultiplicity_cycleGraph_two (by omega)

private lemma count_map_univ_eq {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (i₀ : α)
    (v : ℝ) :
    Multiset.count v (Multiset.map f Finset.univ.val) =
      (if f i₀ = v then 1 else 0) +
        Multiset.count v (Multiset.map f (Finset.univ.erase i₀).val) := by
  have hins : (Finset.univ : Finset α) = insert i₀ (Finset.univ.erase i₀) :=
    (Finset.insert_erase (Finset.mem_univ i₀)).symm
  conv_lhs => rw [hins, Finset.insert_val_of_notMem (Finset.notMem_erase i₀ _),
    Multiset.map_cons, Multiset.count_cons]
  split_ifs with h1 h2 h2
  · omega
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · omega

private lemma exists_tail_adjEigenvalue_eq_two_cycleUnion_three_three :
    let hpos : 0 < Fintype.card (CycleUnionVerts [3, 3]) := by
      rw [card_cycleUnionVerts]; decide
    ∃ i ∈ (Finset.univ : Finset (Fin (Fintype.card (CycleUnionVerts [3, 3])))).erase ⟨0, hpos⟩,
      (cycleUnion [3, 3]).adjEigenvalues i = 2 := by
  intro hpos
  have hcnt := two_count_roots_cycleUnion_three_three
  rw [(cycleUnion [3, 3]).roots_charpoly_adjMatrix_real,
    count_map_univ_eq _ ⟨0, hpos⟩] at hcnt
  have hpos_cnt : 0 < Multiset.count (2 : ℝ)
      (Multiset.map (cycleUnion [3, 3]).adjEigenvalues
        (Finset.univ.erase ⟨0, hpos⟩).val) := by
    split_ifs at hcnt <;> omega
  obtain ⟨r, hr, heq⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos_cnt)
  exact ⟨r, Finset.mem_def.mpr hr, heq⟩

private lemma forall_tail_adjEigenvalue_ne_two_of_count_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 2)
    (hcnt : Multiset.count (2 : ℝ) (G.adjMatrix ℝ).charpoly.roots = 1) :
    ∀ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))).erase ⟨0, Fintype.card_pos⟩,
      G.adjEigenvalues i ≠ 2 := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have h0 : G.adjEigenvalues i₀ = 2 := by
    simpa [i₀] using adjEigenvalues_zero_eq_of_isRegularOfDegree G hreg
  rw [G.roots_charpoly_adjMatrix_real, count_map_univ_eq _ i₀] at hcnt
  simp only [h0, ↓reduceIte] at hcnt
  have hzero : Multiset.count (2 : ℝ)
      (Multiset.map G.adjEigenvalues (Finset.univ.erase i₀).val) = 0 := by omega
  intro i hi heq
  exact (Multiset.count_eq_zero.mp hzero) (Multiset.mem_map.mpr ⟨i, Finset.mem_def.mp hi, heq⟩)

private lemma charpoly_equienergeticWitnessC3C3_eval_neg_four :
    (equienergeticWitnessC3C3.distanceMatrix ℝ).charpoly.eval (-4) = 0 := by
  have : Nonempty (CycleUnionVerts [3, 3]) := nonempty_cycleUnionVerts (by simp) (by simp)
  rw [charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le
    (isRegularOfDegree_cycleGraph (by omega))
    (isRegularOfDegree_cycleUnion (P := [3, 3]) (by simp))
    isRegularOfDegree_top_fin_two' (le_refl 2) cliqueFree_three_cycleGraph_four]
  obtain ⟨i₁, hi₁, heig⟩ := exists_tail_adjEigenvalue_eq_two_cycleUnion_three_three
  let s₂ : Finset (Fin (Fintype.card (CycleUnionVerts [3, 3]))) :=
    Finset.univ.erase ⟨0, Fintype.card_pos⟩
  have hi₁' : i₁ ∈ s₂ := hi₁
  have hprod_eval :
      (∏ i ∈ s₂,
          (Polynomial.X + Polynomial.C ((cycleUnion [3, 3]).adjEigenvalues i + 2))).eval
        (-4 : ℝ) = 0 := by
    rw [← Finset.mul_prod_erase s₂ _ hi₁', Polynomial.eval_mul, heig]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    norm_num
  simp only [Polynomial.eval_mul]
  change _ * _ * _ *
      (∏ i ∈ s₂,
          (Polynomial.X + Polynomial.C ((cycleUnion [3, 3]).adjEigenvalues i + 2))).eval
        (-4 : ℝ) * _ = 0
  rw [hprod_eval, mul_zero, zero_mul]

private lemma charpoly_equienergeticWitnessC6_eval_neg_four_ne_zero :
    (equienergeticWitnessC6.distanceMatrix ℝ).charpoly.eval (-4) ≠ 0 := by
  have : Nonempty (CycleUnionVerts [6]) := nonempty_cycleUnionVerts (by simp) (by simp)
  rw [charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le
    (isRegularOfDegree_cycleGraph (by omega))
    (isRegularOfDegree_cycleUnion (P := [6]) (by simp))
    isRegularOfDegree_top_fin_two' (le_refl 2) cliqueFree_three_cycleGraph_four]
  have hQ_eq :
      cveQuotientMatrix (Fintype.card (Fin 4)) (Fintype.card (cycleGraph 4).edgeSet) 2
          (Fintype.card (CycleUnionVerts [6])) 2 (Fintype.card (Fin 2)) 1 =
        cveQuotientMatrix 4 4 2 6 2 2 1 := by
    rw [Fintype.card_fin 4, card_edgeSet_cycleGraph_four, card_cycleUnionVerts [6],
      Fintype.card_fin 2]
    rfl
  have hexp : Fintype.card (cycleGraph 4).edgeSet - Fintype.card (Fin 4) = 0 := by
    rw [card_edgeSet_cycleGraph_four, Fintype.card_fin 4]
  rw [hQ_eq, hexp, pow_zero, mul_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_prod]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · rw [eval_neg_four_cveQuotientMatrix_witness]; norm_num
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hle : (-2 : ℝ) ≤ (cycleGraph 4).adjEigenvalues i := by
      have h := neg_le_adjEigenvalues_of_isRegularOfDegree (cycleGraph 4)
        (isRegularOfDegree_cycleGraph (by omega)) i
      norm_num at h
      exact h
    exact eval_neg_four_cveQuadraticFactor_two_ne_zero hle
  · refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hne := forall_tail_adjEigenvalue_ne_two_of_count_one
      (isRegularOfDegree_cycleUnion (P := [6]) (by simp)) two_count_roots_cycleUnion_six i hi
    have hle : (cycleUnion [6]).adjEigenvalues i ≤ 2 := by
      simpa using adjEigenvalues_le_of_isRegularOfDegree (cycleUnion [6])
        (isRegularOfDegree_cycleUnion (P := [6]) (by simp)) i
    linarith [lt_of_le_of_ne hle hne]
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hle : (⊤ : SimpleGraph (Fin 2)).adjEigenvalues i ≤ 1 := by
      simpa using adjEigenvalues_le_of_isRegularOfDegree (⊤ : SimpleGraph (Fin 2))
        isRegularOfDegree_top_fin_two' i
    linarith

/-- The `16`-vertex graphs `equienergeticWitnessC6` and `equienergeticWitnessC3C3` have distinct
real distance characteristic polynomials (`-4` is a distance eigenvalue of the latter but not the
former), hence are neither isomorphic nor `D`-cospectral. -/
theorem not_isDistCospectral_equienergeticWitnesses :
    ¬IsDistCospectral equienergeticWitnessC6 equienergeticWitnessC3C3 := by
  intro hco
  have heq := congrArg (fun p : ℝ[X] ↦ p.eval (-4)) hco.2.2
  rw [charpoly_equienergeticWitnessC3C3_eval_neg_four] at heq
  exact charpoly_equienergeticWitnessC6_eval_neg_four_ne_zero heq

/-- Complete verification of the `a = 6` non-`D`-cospectral `D`-equienergetic construction:
`C₄^C ▷ (C₆^V ∪ K₂^E)` and `C₄^C ▷ ((C₃ ⊔ C₃)^V ∪ K₂^E)` are connected `16`-vertex graphs of
diameter `3` that are `D`-equienergetic, non-isomorphic, and have distinct distance characteristic
polynomials (hence are non-`D`-cospectral). -/
theorem equienergeticWitnesses_nonCospectral :
    equienergeticWitnessC6.Connected ∧
      equienergeticWitnessC3C3.Connected ∧
      equienergeticWitnessC6.diam = 3 ∧
      equienergeticWitnessC3C3.diam = 3 ∧
      IsDistEquienergetic equienergeticWitnessC6 equienergeticWitnessC3C3 ∧
      IsEmpty (equienergeticWitnessC6 ≃g equienergeticWitnessC3C3) ∧
      (equienergeticWitnessC6.distanceMatrix ℝ).charpoly ≠
        (equienergeticWitnessC3C3.distanceMatrix ℝ).charpoly ∧
      ¬IsDistCospectral equienergeticWitnessC6 equienergeticWitnessC3C3 := by
  have : Nonempty (CycleUnionVerts [6]) := nonempty_cycleUnionVerts (by simp) (by simp)
  have : Nonempty (CycleUnionVerts [3, 3]) := nonempty_cycleUnionVerts (by simp) (by simp)
  have hinc : ∀ u : Fin 4, ((cycleGraph 4).incidenceSet u).Nonempty := fun u ↦ by
    have hdeg : 0 < ((cycleGraph 4).neighborFinset u).card := by
      rw [(cycleGraph 4).card_neighborFinset_eq_degree,
        isRegularOfDegree_cycleGraph (n := 4) (by omega) u]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg
    exact ⟨s(u, v), (cycleGraph 4).mk'_mem_incidenceSet_left_iff.mpr
      (((cycleGraph 4).mem_neighborFinset u v).mp hv)⟩
  have hchar_ne :
      (equienergeticWitnessC6.distanceMatrix ℝ).charpoly ≠
        (equienergeticWitnessC3C3.distanceMatrix ℝ).charpoly := fun h ↦
    charpoly_equienergeticWitnessC6_eval_neg_four_ne_zero <|
      (congrArg (fun p : ℝ[X] ↦ p.eval (-4)) h).trans
        charpoly_equienergeticWitnessC3C3_eval_neg_four
  have hiso_empty : IsEmpty (equienergeticWitnessC6 ≃g equienergeticWitnessC3C3) :=
    ⟨fun e ↦ hchar_ne (Iso.charpoly_distanceMatrix_eq e ℝ)⟩
  refine ⟨connected_centralVertexEdgeJoin hinc,
    connected_centralVertexEdgeJoin hinc,
    diam_centralVertexEdgeJoin_eq_three _ _ hinc,
    diam_centralVertexEdgeJoin_eq_three _ _ hinc,
    isDistEquienergetic_centralVertexEdgeJoin_cycleUnion
      (isRegularOfDegree_cycleGraph (by omega)) (by omega : 1 ≤ 2)
      cliqueFree_three_cycleGraph_four isRegularOfDegree_top_fin_two'
      neg_two_le_adjEigenvalues_top_fin_two (by simp) (by simp) (by simp) (by simp) rfl,
    hiso_empty, hchar_ne, not_isDistCospectral_equienergeticWitnesses⟩

end NonCospectralWitness

end Papers.arxiv_2210_01497
