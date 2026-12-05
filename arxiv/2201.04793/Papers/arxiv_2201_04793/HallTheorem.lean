module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, "Ryser's Theorem for
   $\rho$-latin Rectangles", arXiv:2201.04793, https://arxiv.org/abs/2201.04793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphFactor.OreEquivalences
public import Papers.arxiv_2201_04793.MissingCounts

import PaperLib.Combinatorics.SimpleGraph.MultigraphDetachment.Basic

/-!
# Hall's Theorem for $\rho$-Latin Rectangles

Formalization of Hall's theorem for completing $r \times n$ $\rho$-latin rectangles to
$n \times n$ $\rho$-latin squares (Theorems 1.1 and 3.1 of Amin Bahmanian, "Ryser's Theorem for
$\rho$-latin Rectangles", `arXiv:2201.04793`, 2022-01-13), proved under standard Lean axioms via
one-vertex multigraph detachment (`Graph.exists_oneVertex_detachment`) and Ore's bipartite
$f$-factor theorem (`Graph.IsBipartition.tfae_hasFFactor_ore`).

## Main declarations

- `Papers.arxiv_2201_04793.HallCond1`, `HallCond2`, `HallCond3`, `HallCond4`, `HallCond5`,
  `HallCond6` (with `_def` and `_iff` API lemmas): the six equivalent Hall-type completion
  conditions for $r \times n$ $\rho$-latin rectangles.
- `Papers.arxiv_2201_04793.hallAuxAdj`, `hallAuxGraph`, `hallCap`,
  `sum_hallCap_left_eq_right`: the auxiliary simple bipartite graph $\Gamma[Y, [k]]$, capacity
  function $f$, and balance identity $\sum_{j \in [n]} (n - r) = \sum_{\ell \in [k]} (\rho_\ell -
  e_\ell)$.
- `Papers.arxiv_2201_04793.canCompleteRhoLatinFin_iff_hasFFactor_hallAuxGraph`: equivalence
  between completing $L$ and the conjunction of $\rho_\ell - e_\ell \le n - r$ with an
  $f$-factor in $\Gamma[Y, [k]]$.
- `Papers.arxiv_2201_04793.tfae_canCompleteRhoLatinFin_fullCols` and
  `canCompleteRhoLatinFin_fullCols_iff_hallCond1` .. `6`: Theorem 3.1 (all six equivalent
  conditions).
- `Papers.arxiv_2201_04793.goldwasser_hilton_hoffman_ozkan`: Theorem 1.1 (equivalence of
  completion with the first and third conditions).
- `Papers.arxiv_2201_04793.witness_hallTheorem_pos_finTwo`,
  `Papers.arxiv_2201_04793.witness_hallTheorem_neg_finThree`: concrete positive and negative
  non-vacuity witnesses for $r < n$.

## Source correspondence

`Ryser_s_Theorem_and_Latinized_Rectangles.tex` (`arXiv:2201.04793`):
- Section 1, Theorem  (lines 94–100):
  `goldwasser_hilton_hoffman_ozkan`.
- Section 3, Theorem  (lines 218–301):
  `HallCond1`–`HallCond6`, `hallAuxAdj`, `hallAuxGraph`, `hallCap`,
  `canCompleteRhoLatinFin_iff_hasFFactor_hallAuxGraph`,
  `tfae_canCompleteRhoLatinFin_fullCols`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_04793

open LatinSquare Graph
open scoped Graph

/-! ### The six Hall conditions -/

section HallConditions

/-- First Hall condition (left `min` form): for every column subset `J`,
`J.card * (n - r) ≤ ∑ ℓ, min (ρ ℓ - symbolOcc L ℓ) (missingColsForSym L J ℓ)`. -/
def HallCond1 (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) : Prop :=
  ∀ J : Finset (Fin n),
    J.card * (n - r) ≤ ∑ ℓ : Fin k, min (ρ ℓ - symbolOcc L ℓ) (missingColsForSym L J ℓ)

/-- Definitional unfolding of `HallCond1`. -/
lemma hallCond1_def (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) :
    HallCond1 r n ρ L =
      (∀ J : Finset (Fin n),
        J.card * (n - r) ≤ ∑ ℓ : Fin k, min (ρ ℓ - symbolOcc L ℓ) (missingColsForSym L J ℓ)) :=
  (rfl)

/-- Logical characterization of `HallCond1`. -/
@[simp, grind =]
lemma hallCond1_iff {r n k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k} :
    HallCond1 r n ρ L ↔
      ∀ J : Finset (Fin n),
        J.card * (n - r) ≤ ∑ ℓ : Fin k, min (ρ ℓ - symbolOcc L ℓ) (missingColsForSym L J ℓ) :=
  Iff.rfl

/-- Second Hall condition (right `min` form): for every symbol subset `K`,
`∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) ≤ ∑ j, min (n - r) (missingSymsInCol L K j)`. -/
def HallCond2 (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) : Prop :=
  ∀ K : Finset (Fin k),
    ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) ≤ ∑ j : Fin n, min (n - r) (missingSymsInCol L K j)

/-- Definitional unfolding of `HallCond2`. -/
lemma hallCond2_def (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) :
    HallCond2 r n ρ L =
      (∀ K : Finset (Fin k),
        ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) ≤ ∑ j : Fin n, min (n - r) (missingSymsInCol L K j)) :=
  (rfl)

/-- Logical characterization of `HallCond2`. -/
@[simp, grind =]
lemma hallCond2_iff {r n k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k} :
    HallCond2 r n ρ L ↔
      ∀ K : Finset (Fin k),
        ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) ≤ ∑ j : Fin n, min (n - r) (missingSymsInCol L K j) :=
  Iff.rfl

/-- Third Hall condition (left truncated-difference form): for every column subset `J`,
`∑ ℓ, ((ρ ℓ - symbolOcc L ℓ) - missingColsForSym L Jᶜ ℓ) ≤ J.card * (n - r)`. -/
def HallCond3 (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) : Prop :=
  ∀ J : Finset (Fin n),
    ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ) - missingColsForSym L Jᶜ ℓ) ≤ J.card * (n - r)

/-- Definitional unfolding of `HallCond3`. -/
lemma hallCond3_def (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) :
    HallCond3 r n ρ L =
      (∀ J : Finset (Fin n),
        ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ) - missingColsForSym L Jᶜ ℓ) ≤ J.card * (n - r)) :=
  (rfl)

/-- Logical characterization of `HallCond3`. -/
@[simp, grind =]
lemma hallCond3_iff {r n k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k} :
    HallCond3 r n ρ L ↔
      ∀ J : Finset (Fin n),
        ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ) - missingColsForSym L Jᶜ ℓ) ≤ J.card * (n - r) :=
  Iff.rfl

/-- Fourth Hall condition (right truncated-difference form): for every symbol subset `K`,
`∑ j, ((n - r) - missingSymsInCol L Kᶜ j) ≤ ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)`. -/
def HallCond4 (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) : Prop :=
  ∀ K : Finset (Fin k),
    ∑ j : Fin n, ((n - r) - missingSymsInCol L Kᶜ j) ≤ ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)

/-- Definitional unfolding of `HallCond4`. -/
lemma hallCond4_def (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) :
    HallCond4 r n ρ L =
      (∀ K : Finset (Fin k),
        ∑ j : Fin n, ((n - r) - missingSymsInCol L Kᶜ j) ≤ ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)) :=
  (rfl)

/-- Logical characterization of `HallCond4`. -/
@[simp, grind =]
lemma hallCond4_iff {r n k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k} :
    HallCond4 r n ρ L ↔
      ∀ K : Finset (Fin k),
        ∑ j : Fin n, ((n - r) - missingSymsInCol L Kᶜ j) ≤ ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) :=
  Iff.rfl

/-- Fifth Hall condition (left cut form): for all subsets `J` of columns and `K` of symbols,
`J.card * (n - r) ≤ (∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)) + missingColsSyms L J Kᶜ`. -/
def HallCond5 (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) : Prop :=
  ∀ (J : Finset (Fin n)) (K : Finset (Fin k)),
    J.card * (n - r) ≤ (∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)) + missingColsSyms L J Kᶜ

/-- Definitional unfolding of `HallCond5`. -/
lemma hallCond5_def (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) :
    HallCond5 r n ρ L =
      (∀ (J : Finset (Fin n)) (K : Finset (Fin k)),
        J.card * (n - r) ≤ (∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)) + missingColsSyms L J Kᶜ) :=
  (rfl)

/-- Logical characterization of `HallCond5`. -/
@[simp, grind =]
lemma hallCond5_iff {r n k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k} :
    HallCond5 r n ρ L ↔
      ∀ (J : Finset (Fin n)) (K : Finset (Fin k)),
        J.card * (n - r) ≤ (∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)) + missingColsSyms L J Kᶜ :=
  Iff.rfl

/-- Sixth Hall condition (right cut form): for all subsets `J` of columns and `K` of symbols,
`∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) ≤ J.card * (n - r) + missingSymsCols L Jᶜ K`. -/
def HallCond6 (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) : Prop :=
  ∀ (J : Finset (Fin n)) (K : Finset (Fin k)),
    ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) ≤ J.card * (n - r) + missingSymsCols L Jᶜ K

/-- Definitional unfolding of `HallCond6`. -/
lemma hallCond6_def (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) :
    HallCond6 r n ρ L =
      (∀ (J : Finset (Fin n)) (K : Finset (Fin k)),
        ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) ≤ J.card * (n - r) + missingSymsCols L Jᶜ K) :=
  (rfl)

/-- Logical characterization of `HallCond6`. -/
@[simp, grind =]
lemma hallCond6_iff {r n k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k} :
    HallCond6 r n ρ L ↔
      ∀ (J : Finset (Fin n)) (K : Finset (Fin k)),
        ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) ≤ J.card * (n - r) + missingSymsCols L Jᶜ K :=
  Iff.rfl

end HallConditions

/-! ### Auxiliary bipartite graph $\Gamma[Y, [k]]$ and capacities -/

section AuxGraph

/-- Biadjacency matrix of the simple bipartite graph $\Gamma[Y, [k]]$: entry `(j, ℓ)` is `1` when
symbol `ℓ` does not appear in column `j` of `L`, and `0` otherwise. -/
def hallAuxAdj {r n k : ℕ} (L : Fin r → Fin n → Fin k) : Matrix (Fin n) (Fin k) ℕ :=
  Matrix.of fun j ℓ ↦ if ∀ i : Fin r, L i j ≠ ℓ then 1 else 0

/-- Definitional unfolding of `hallAuxAdj`. -/
lemma hallAuxAdj_def {r n k : ℕ} (L : Fin r → Fin n → Fin k) :
    hallAuxAdj L = Matrix.of fun j ℓ ↦ if ∀ i : Fin r, L i j ≠ ℓ then 1 else 0 := (rfl)

/-- Pointwise evaluation of `hallAuxAdj`. -/
@[simp, grind =]
lemma hallAuxAdj_apply {r n k : ℕ} (L : Fin r → Fin n → Fin k) (j : Fin n) (ℓ : Fin k) :
    hallAuxAdj L j ℓ = if ∀ i : Fin r, L i j ≠ ℓ then 1 else 0 := (rfl)

/-- The auxiliary simple bipartite graph $\Gamma[Y, [k]]$ associated with an $r \times n$ array
`L`, placing an edge between column `j` and symbol `ℓ` iff `ℓ` is missing from column `j`. -/
def hallAuxGraph {r n k : ℕ} (L : Fin r → Fin n → Fin k) :
    Graph (Fin n ⊕ Fin k) (Fin n × Fin k × ℕ) :=
  Graph.ofBiadjMatrix (hallAuxAdj L)

/-- Definitional unfolding of `hallAuxGraph`. -/
lemma hallAuxGraph_def {r n k : ℕ} (L : Fin r → Fin n → Fin k) :
    hallAuxGraph L = Graph.ofBiadjMatrix (hallAuxAdj L) := (rfl)

/-- Capacity function on $\Gamma[Y, [k]]$: `n - r` on each column vertex `Sum.inl j` and
`ρ ℓ - symbolOcc L ℓ` on each symbol vertex `Sum.inr ℓ`. -/
def hallCap (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) :
    Fin n ⊕ Fin k → ℕ :=
  Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ)

/-- Definitional unfolding of `hallCap`. -/
lemma hallCap_def (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) :
    hallCap r n ρ L = Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ) := (rfl)

/-- Left-vertex evaluation of `hallCap`. -/
@[simp, grind =]
lemma hallCap_inl (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) (j : Fin n) :
    hallCap r n ρ L (.inl j) = n - r := (rfl)

/-- Right-vertex evaluation of `hallCap`. -/
@[simp, grind =]
lemma hallCap_inr (r n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k) (ℓ : Fin k) :
    hallCap r n ρ L (.inr ℓ) = ρ ℓ - symbolOcc L ℓ := (rfl)

/-- Balance identity for `hallCap`: for any $r \times n$ $\rho$-latin rectangle `L` with `r ≤ n`
and valid multiplicity vector `ρ`, the total left capacity equals the total right capacity. -/
theorem sum_hallCap_left_eq_right {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    ∑ _j : Fin n, (n - r) = ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ) := by
  have hsum_occ : ∑ ℓ : Fin k, symbolOcc L ℓ = r * n := by
    simpa [Fintype.card_fin] using sum_symbolOcc_eq_mul L
  have hsum_add : ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ) + ∑ ℓ : Fin k, symbolOcc L ℓ =
      ∑ ℓ : Fin k, ρ ℓ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Nat.sub_add_cancel (hL.symbolOcc_le_rho ℓ)
  have hsum_rho : ∑ ℓ : Fin k, ρ ℓ = n * n := by rw [hρ.sum_eq, sq]
  have hleft : ∑ _j : Fin n, (n - r) = n * (n - r) := by simp
  have hmul : n * (n - r) + r * n = n * n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm r n]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left n hr)
  omega

end AuxGraph

/-! ### Biadjacency matrix helpers and completion-to-$f$-factor equivalence -/

section DetachmentBridge

open PaperLib.Graph

private theorem hasFFactor_ofBiadjMatrix_iff_exists_matrix {X Y : Type*} [Fintype X]
    [Fintype Y] (A : Matrix X Y ℕ) (f : X ⊕ Y → ℕ) :
    (ofBiadjMatrix A).HasFFactor (fun v ↦ f v.1) ↔
      ∃ B : Matrix X Y ℕ,
        (∀ x y, B x y ≤ A x y) ∧
        (∀ x : X, ∑ y : Y, B x y = f (.inl x)) ∧
        (∀ y : Y, ∑ x : X, B x y = f (.inr y)) := by
  classical
  have hfinG : Finite E(ofBiadjMatrix A) := (finite_edgeSet_ofBiadjMatrix A).to_subtype
  have hdegL : ∀ (H : Graph (X ⊕ Y) (X × Y × ℕ)), H ≤s ofBiadjMatrix A → ∀ x : X,
      H.degree (.inl x) = ∑ y : Y, H.edgeMultiplicity (.inl x) (.inr y) := by
    intro H hH x
    have hfinH : Finite E(H) :=
      ((finite_edgeSet_ofBiadjMatrix A).subset hH.le.edgeSet_mono).to_subtype
    let x' : V(ofBiadjMatrix A) := ⟨.inl x, by simp⟩
    have hx' : x' ∈ ofBiadjMatrixLeftFinset A := (mem_ofBiadjMatrixLeftFinset_iff A x').mpr ⟨x, rfl⟩
    rw [(isBipartition_ofBiadjMatrix A).degree_of_le_left_eq_betweenEdgeCount hH.le hx',
      show x'.1 = .inl x from rfl]
    have hR : Subtype.val '' (ofBiadjMatrixRightFinset A : Set V(ofBiadjMatrix A)) =
        Subtype.val '' ((Finset.univ.image fun y : Y ↦
          (⟨.inr y, hH.vertexSet_eq.symm ▸ (vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩ :
            V(H))) : Set V(H)) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, mem_ofBiadjMatrixRightFinset_iff, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨y, hy⟩, hv⟩ ↦ ⟨_, ⟨y, rfl⟩, hv ▸ hy.symm⟩,
        fun ⟨_, ⟨y, rfl⟩, hv⟩ ↦ ⟨⟨.inr y, by simp⟩, ⟨y, rfl⟩, hv⟩⟩
    rw [hR, H.betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h))]
    · intro b hb; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb; exact Sum.inl_ne_inr
  have hdegR : ∀ (H : Graph (X ⊕ Y) (X × Y × ℕ)), H ≤s ofBiadjMatrix A → ∀ y : Y,
      H.degree (.inr y) = ∑ x : X, H.edgeMultiplicity (.inl x) (.inr y) := by
    intro H hH y
    have hfinH : Finite E(H) :=
      ((finite_edgeSet_ofBiadjMatrix A).subset hH.le.edgeSet_mono).to_subtype
    let y' : V(ofBiadjMatrix A) := ⟨.inr y, by simp⟩
    have hy' : y' ∈ ofBiadjMatrixRightFinset A :=
      (mem_ofBiadjMatrixRightFinset_iff A y').mpr ⟨y, rfl⟩
    rw [(isBipartition_ofBiadjMatrix A).degree_of_le_right_eq_betweenEdgeCount hH.le hy',
      show y'.1 = .inr y from rfl]
    have hL : Subtype.val '' (ofBiadjMatrixLeftFinset A : Set V(ofBiadjMatrix A)) =
        Subtype.val '' ((Finset.univ.image fun x : X ↦
          (⟨.inl x, hH.vertexSet_eq.symm ▸ (vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩ :
            V(H))) : Set V(H)) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, mem_ofBiadjMatrixLeftFinset_iff, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨x, hx⟩, hv⟩ ↦ ⟨_, ⟨x, rfl⟩, hv ▸ hx.symm⟩,
        fun ⟨_, ⟨x, rfl⟩, hv⟩ ↦ ⟨⟨.inl x, by simp⟩, ⟨x, rfl⟩, hv⟩⟩
    rw [hL, H.betweenEdgeCount_singleton_right_eq_sum_edgeMultiplicity]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h))]
    · intro a ha; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact Sum.inl_ne_inr
  rw [hasFFactor_iff]
  constructor
  · rintro ⟨H, hH⟩
    obtain ⟨hHsub, hdeg⟩ := isFFactor_iff_degree.mp hH
    refine ⟨Matrix.of fun x y ↦ H.edgeMultiplicity (.inl x) (.inr y), fun x y ↦ ?_, fun x ↦ ?_,
      fun y ↦ ?_⟩
    · rw [Matrix.of_apply, ← edgeMultiplicity_ofBiadjMatrix_inl_inr A x y]
      exact edgeMultiplicity_mono hHsub.le (finite_edgeSet_ofBiadjMatrix A) (.inl x) (.inr y)
    · simp only [Matrix.of_apply]
      rw [← hdegL H hHsub x]
      exact hdeg ⟨.inl x, by simp⟩
    · simp only [Matrix.of_apply]
      rw [← hdegR H hHsub y]
      exact hdeg ⟨.inr y, by simp⟩
  · rintro ⟨B, hBle, hBrow, hBcol⟩
    let E₀ : Set (X × Y × ℕ) := {e | e.2.2 < B e.1 e.2.1}
    let H := (ofBiadjMatrix A).restrict E₀
    have hHsub : H ≤s ofBiadjMatrix A := ⟨Graph.restrict_le, rfl⟩
    have hmult : ∀ x y, H.edgeMultiplicity (.inl x) (.inr y) = B x y := fun x y ↦ by
      rw [edgeMultiplicity_def]
      have hlink : H.linkEdgeSet (.inl x) (.inr y) =
          (fun m : ℕ ↦ (x, y, m)) '' ((Finset.range (B x y) : Finset ℕ) : Set ℕ) := by
        ext ⟨x', y', m⟩
        simp only [H, mem_linkEdgeSet_iff, restrict_isLink, E₀, Set.mem_ofPred_eq,
          isLink_ofBiadjMatrix_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
          or_false, Set.mem_image, Finset.mem_coe, Finset.mem_range, Prod.mk.injEq]
        constructor
        · rintro ⟨hmB, _, rfl, rfl⟩; exact ⟨m, hmB, rfl, rfl, rfl⟩
        · rintro ⟨m', hm', rfl, rfl, rfl⟩; exact ⟨hm', lt_of_lt_of_le hm' (hBle x y), rfl, rfl⟩
      rw [hlink, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
        Set.ncard_coe_finset, Finset.card_range]
    refine ⟨H, isFFactor_iff_degree.mpr ⟨hHsub, fun v ↦ ?_⟩⟩
    rcases v with ⟨x | y, _⟩
    · rw [hdegL H hHsub x]; simp_rw [hmult]; exact hBrow x
    · rw [hdegR H hHsub y]; simp_rw [hmult]; exact hBcol y

private theorem isApproxDiv_self_iff {x p : ℕ} (hp : 0 < p) :
    PaperLib.Nat.IsApproxDiv x p p ↔ x = 1 := by
  rw [PaperLib.Nat.isApproxDiv_iff, Nat.div_self hp]
  have hceil : (p + p - 1) / p = 1 := by
    have hlt : (p + p - 1) / p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have hge : 1 ≤ (p + p - 1) / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    omega
  rw [hceil]
  omega

private lemma symbolOcc_split_rows {r n k : ℕ} (hr : r ≤ n) (L' : Fin n → Fin n → Fin k)
    (ℓ : Fin k) :
    symbolOcc L' ℓ =
      symbolOcc (fun (i : Fin r) (j : Fin n) ↦ L' (Fin.castLE hr i) j) ℓ +
      symbolOcc (fun (i : Fin (n - r)) (j : Fin n) ↦ L' ⟨r + i.1, by omega⟩ j) ℓ := by
  rw [symbolOcc_def, symbolOcc_def, symbolOcc_def, subrectSymbolCount_def, subrectSymbolCount_def,
    subrectSymbolCount_def]
  let topSet := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1.1 < r ∧ L' p.1 p.2 = ℓ
  let botSet := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ ¬ p.1.1 < r ∧ L' p.1 p.2 = ℓ
  have hdisj : Disjoint topSet botSet := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp1).2.1
  have hunion : ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ L' p.1 p.2 = ℓ) = topSet ∪ botSet := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, topSet, botSet, Finset.mem_product,
      Finset.mem_univ, true_and]
    tauto
  have htop : topSet.card =
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin n)).filter
        fun p ↦ L' (Fin.castLE hr p.1) p.2 = ℓ).card := by
    refine Finset.card_bij (fun p hp ↦ (⟨p.1.1, (Finset.mem_filter.mp hp).2.1⟩, p.2))
      (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun q hq ↦ ?_)
    · obtain ⟨_, _, hval⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩
    · simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) h.2
    · obtain ⟨_, hval⟩ := Finset.mem_filter.mp hq
      exact ⟨(Fin.castLE hr q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2, hval⟩, rfl⟩
  have hbot : botSet.card =
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin (n - r) × Fin n)).filter
        fun p ↦ L' ⟨r + p.1.1, by omega⟩ p.2 = ℓ).card := by
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1.1 - r, by have := p.1.2; have := (Finset.mem_filter.mp hp).2.1; omega⟩,
        p.2))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
    · obtain ⟨_, hge, hval⟩ := Finset.mem_filter.mp hp
      have hfin : (⟨r + (p.1.1 - r), by omega⟩ : Fin n) = p.1 := Fin.ext (by dsimp; omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin.symm ▸ hval⟩
    · obtain ⟨_, hge1, _⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, hge2, _⟩ := Finset.mem_filter.mp hp₂
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext (by omega)) h.2
    · obtain ⟨_, hval⟩ := Finset.mem_filter.mp hq
      refine ⟨(⟨r + q.1.1, by omega⟩, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp; omega, hval⟩, ?_⟩
      ext <;> simp
  rw [hunion, Finset.card_union_of_disjoint hdisj, htop, hbot]

private lemma ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b))
    (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (f a) (⋃ x ∈ s, f x) := by
      rw [Set.disjoint_iUnion_right]
      intro x
      rw [Set.disjoint_iUnion_right]
      intro hx
      exact hdisj a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx)
        (fun h ↦ ha (h ▸ hx))
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ x ∈ s, f x).Finite :=
      s.finite_toSet.biUnion fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (fun x hx y hy hxy ↦ hdisj x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy) hxy) (fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx))]

private theorem backward_complete_of_matrix {r n k : ℕ} (hlt : r < n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L)
    (hryser : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r)
    {B : Matrix (Fin n) (Fin k) ℕ}
    (hBle : ∀ j ℓ, B j ℓ ≤ hallAuxAdj L j ℓ)
    (hBrow : ∀ j : Fin n, ∑ ℓ : Fin k, B j ℓ = n - r)
    (hBcol : ∀ ℓ : Fin k, ∑ j : Fin n, B j ℓ = ρ ℓ - symbolOcc L ℓ) :
    CanCompleteRhoLatinFin hlt.le le_rfl ρ L := by
  classical
  have hp : 0 < n - r := Nat.sub_pos_of_lt hlt
  have hB01 : ∀ j ℓ, B j ℓ = 0 ∨ B j ℓ = 1 := by
    intro j ℓ
    have h := hBle j ℓ
    rw [hallAuxAdj_apply] at h
    split_ifs at h <;> omega
  let S : Fin n → Finset (Fin k) := fun j ↦ Finset.univ.filter fun ℓ ↦ B j ℓ = 1
  have hScard : ∀ j : Fin n, (S j).card = n - r := by
    intro j
    rw [← hBrow j, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rcases hB01 j ℓ with h | h <;> simp [h]
  let eCol : ∀ j : Fin n, Fin (n - r) ≃ S j := fun j ↦
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hScard j)).symm
  let M : Matrix Unit (Fin n) ℕ := Matrix.of fun _ _ ↦ n - r
  let G : Graph (Unit ⊕ Fin n) (Unit × Fin n × ℕ) := ofBiadjMatrix M
  have hGloop : G.Loopless := ofBiadjMatrix_loopless M
  have hGfinE : E(G).Finite := finite_edgeSet_ofBiadjMatrix M
  have : Finite E(G) := hGfinE.to_subtype
  let c : E(G) → Fin k := fun e ↦
    (eCol e.1.2.1 ⟨e.1.2.2, (mem_edgeSet_ofBiadjMatrix_iff M e.1).mp e.2⟩).1
  let a : V(G) := ⟨.inl (), by simp [G]⟩
  let uCol : Fin n → {v : V(G) // v ≠ a} := fun j ↦
    ⟨⟨.inr j, by simp [G]⟩, fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h)⟩
  have hG_col_link : ∀ (j : Fin n) (ℓ : Fin k),
      ((colorSubgraph G c ℓ).linkEdgeSet (.inl ()) (.inr j)).ncard = B j ℓ := by
    intro j ℓ
    by_cases hmem : ℓ ∈ S j
    · have hB1 : B j ℓ = 1 := (Finset.mem_filter.mp hmem).2
      let m₀ : Fin (n - r) := (eCol j).symm ⟨ℓ, hmem⟩
      have hset : (colorSubgraph G c ℓ).linkEdgeSet (.inl ()) (.inr j) = {((), j, m₀.1)} := by
        ext ⟨u, j', m⟩
        simp only [mem_linkEdgeSet_iff, colorSubgraph_isLink_iff, G, isLink_ofBiadjMatrix_iff,
          M, Matrix.of_apply, Sum.inr.injEq, reduceCtorEq, and_false, or_false,
          Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hm, _, rfl⟩, hc⟩
          have hcm : (eCol j ⟨m, hm⟩ : S j) = ⟨ℓ, hmem⟩ := Subtype.ext hc
          have hfin : (⟨m, hm⟩ : Fin (n - r)) = m₀ := by
            simpa [m₀] using congrArg (eCol j).symm hcm
          exact ⟨trivial, rfl, congrArg Fin.val hfin⟩
        · rintro ⟨_, hj', rfl⟩
          subst j'
          refine ⟨⟨m₀.2, trivial, rfl⟩, ?_⟩
          exact congrArg Subtype.val ((eCol j).apply_symm_apply ⟨ℓ, hmem⟩)
      rw [hset, Set.ncard_singleton, hB1]
    · have hB0 : B j ℓ = 0 := by
        rcases hB01 j ℓ with h0 | h1
        · exact h0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h1⟩) hmem
      have hset : (colorSubgraph G c ℓ).linkEdgeSet (.inl ()) (.inr j) = ∅ := by
        ext ⟨u, j', m⟩
        simp only [mem_linkEdgeSet_iff, colorSubgraph_isLink_iff, G, isLink_ofBiadjMatrix_iff,
          M, Matrix.of_apply, Sum.inr.injEq, reduceCtorEq, and_false, or_false,
          Set.mem_empty_iff_false, iff_false, not_exists]
        rintro ⟨hm, _, rfl⟩ hc
        exact hmem (hc ▸ (eCol j ⟨m, hm⟩).2)
      rw [hset, Set.ncard_empty, hB0]
  have hG_deg_a : ∀ ℓ : Fin k, (colorSubgraph G c ℓ).degree (.inl ()) = ρ ℓ - symbolOcc L ℓ := by
    intro ℓ
    have hloop := colorSubgraph_loopless G c ℓ
    have hinc : (colorSubgraph G c ℓ).incidenceSet (.inl ()) =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)),
          (colorSubgraph G c ℓ).linkEdgeSet (.inl ()) (.inr j) := by
      ext e
      simp only [mem_incidenceSet, Inc, colorSubgraph_isLink_iff, Set.mem_iUnion, Finset.mem_univ,
        exists_prop, true_and, mem_linkEdgeSet_iff]
      constructor
      · rintro ⟨w, hlink, hc⟩
        obtain ⟨_, ⟨_, rfl⟩ | ⟨habs, _⟩⟩ := (isLink_ofBiadjMatrix_iff M _ _ _).mp hlink
        · exact ⟨e.2.1, hlink, hc⟩
        · exact absurd habs Sum.inl_ne_inr
      · rintro ⟨j, hlink, hc⟩
        exact ⟨.inr j, hlink, hc⟩
    rw [(colorSubgraph G c ℓ).degree_eq_incidenceCount, incidenceCount_def, hinc,
      ncard_biUnion_finset]
    · simp_rw [hG_col_link, hBcol]
    · intro j₁ _ j₂ _ hne
      exact (colorSubgraph G c ℓ).disjoint_linkEdgeSet_of_ne_right (.inl ())
        (fun h ↦ hne (Sum.inr_injective h))
    · intro j _
      exact (finite_edgeSet_colorSubgraph G c ℓ).subset
        ((colorSubgraph G c ℓ).linkEdgeSet_subset_edgeSet _ _)
  have hG_deg_col : ∀ (j : Fin n) (ℓ : Fin k),
      (colorSubgraph G c ℓ).degree (.inr j) = B j ℓ := by
    intro j ℓ
    have hloop := colorSubgraph_loopless G c ℓ
    have hinc : (colorSubgraph G c ℓ).incidenceSet (.inr j) =
        (colorSubgraph G c ℓ).linkEdgeSet (.inl ()) (.inr j) := by
      ext e
      simp only [mem_incidenceSet, Inc, colorSubgraph_isLink_iff, mem_linkEdgeSet_iff]
      constructor
      · rintro ⟨w, hlink, hc⟩
        obtain ⟨_, ⟨habs, _⟩ | ⟨_, rfl⟩⟩ := (isLink_ofBiadjMatrix_iff M _ _ _).mp hlink
        · exact absurd habs Sum.inr_ne_inl
        · exact ⟨hlink.symm, hc⟩
      · rintro ⟨hlink, hc⟩
        exact ⟨.inl (), hlink.symm, hc⟩
    rw [(colorSubgraph G c ℓ).degree_eq_incidenceCount, incidenceCount_def, hinc, hG_col_link]
  have hG_edges_col : ∀ ℓ : Fin k, E(colorSubgraph G c ℓ).ncard = ρ ℓ - symbolOcc L ℓ := by
    intro ℓ
    have hE : E(colorSubgraph G c ℓ) = (colorSubgraph G c ℓ).incidenceSet (.inl ()) := by
      ext e
      simp only [mem_edgeSet_colorSubgraph_iff, mem_incidenceSet, Inc, colorSubgraph_isLink_iff]
      constructor
      · rintro ⟨he, hc⟩
        have hlink : G.IsLink e (.inl ()) (.inr e.2.1) :=
          (isLink_ofBiadjMatrix_iff M _ _ _).mpr
            ⟨(mem_edgeSet_ofBiadjMatrix_iff M _).mp he, Or.inl ⟨by simp, rfl⟩⟩
        exact ⟨.inr e.2.1, hlink, hc⟩
      · rintro ⟨_, hlink, hc⟩
        exact ⟨hlink.edge_mem, hc⟩
    have hloop := colorSubgraph_loopless G c ℓ
    rw [hE, ← incidenceCount_def, ← (colorSubgraph G c ℓ).degree_eq_incidenceCount, hG_deg_a]
  have hG_edges_total : E(G).ncard = (n - r) * n := by
    rw [← hGfinE.coe_toFinset, Set.ncard_coe_finset]
    have hbij : hGfinE.toFinset.card = (Finset.univ : Finset (Fin (n - r) × Fin n)).card := by
      refine Finset.card_bij
        (fun e he ↦ (⟨e.2.2, (mem_edgeSet_ofBiadjMatrix_iff M e).mp
          (hGfinE.mem_toFinset.mp he)⟩, e.2.1))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · rintro ⟨u₁, j₁, m₁⟩ h₁ ⟨u₂, j₂, m₂⟩ h₂ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Subsingleton.elim _ _) (Prod.ext heq.2 (congrArg Fin.val heq.1))
      · rintro ⟨m, j⟩ _
        exact ⟨((), j, m.1), hGfinE.mem_toFinset.mpr
          ((mem_edgeSet_ofBiadjMatrix_iff M _).mpr m.2), rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨F, c', hF_loop, _, hF_E, _, _, hF_deg_split, hF_mult_split, _, hF_deg_other, hF_edges⟩ :=
    exists_oneVertex_detachment G c a hp
  have hF_finE : E(F).Finite := hF_E ▸ hGfinE
  have hF_mult1 : ∀ (i : Fin (n - r)) (j : Fin n),
      F.edgeMultiplicity (.inr i) (.inl (uCol j)) = 1 := by
    intro i j
    have h := hF_mult_split i (uCol j)
    have hGmult : G.edgeMultiplicity a.1 (uCol j).1.1 = n - r := by
      simp [G, M, a, uCol]
    rw [hGmult] at h
    exact (isApproxDiv_self_iff hp).mp h
  have hF_link_ne : ∀ (i : Fin (n - r)) (j : Fin n),
      (F.linkEdgeSet (.inr i) (.inl (uCol j))).Nonempty := fun i j ↦
    Set.nonempty_of_ncard_ne_zero (by rw [← edgeMultiplicity_def, hF_mult1 i j]; exact one_ne_zero)
  let edgeOf : Fin (n - r) → Fin n → Unit × Fin n × ℕ := fun i j ↦ (hF_link_ne i j).choose
  have hedgeOf_link : ∀ i j, F.IsLink (edgeOf i j) (.inr i) (.inl (uCol j)) :=
    fun i j ↦ (mem_linkEdgeSet_iff F _ _ _).mp (hF_link_ne i j).choose_spec
  let bot : Fin (n - r) → Fin n → Fin k :=
    fun i j ↦ c' ⟨edgeOf i j, (hedgeOf_link i j).edge_mem⟩
  have hbot_row_inj : ∀ i : Fin (n - r), Function.Injective (bot i) := by
    intro i j₁ j₂ hbot
    set ℓ := bot i j₁
    have hdeg1 : (colorSubgraph F c' ℓ).degree (.inr i) ≤ 1 := by
      have h := hF_deg_split i ℓ
      rw [show (colorSubgraph G c ℓ).degree a.1 = ρ ℓ - symbolOcc L ℓ from hG_deg_a ℓ] at h
      exact PaperLib.Nat.isApproxDiv_le_one_of_le hp (hryser ℓ) h
    have hloop := colorSubgraph_loopless F c' ℓ
    have hfin := (hF_finE.subset (colorSubgraph_isSpanningSubgraph F c' ℓ).le.edgeSet_mono).subset
      ((colorSubgraph F c' ℓ).incidenceSet_subset_edgeSet (.inr i))
    rw [(colorSubgraph F c' ℓ).degree_eq_incidenceCount, incidenceCount_def,
      Set.ncard_le_one_iff_eq hfin] at hdeg1
    have hm1 : edgeOf i j₁ ∈ (colorSubgraph F c' ℓ).incidenceSet (.inr i) :=
      ⟨.inl (uCol j₁), (colorSubgraph_isLink_iff F c' ℓ _ _ _).mpr ⟨hedgeOf_link i j₁, rfl⟩⟩
    have hm2 : edgeOf i j₂ ∈ (colorSubgraph F c' ℓ).incidenceSet (.inr i) :=
      ⟨.inl (uCol j₂), (colorSubgraph_isLink_iff F c' ℓ _ _ _).mpr
        ⟨hedgeOf_link i j₂, hbot.symm⟩⟩
    have heq : edgeOf i j₁ = edgeOf i j₂ := by
      rcases hdeg1 with hemp | ⟨e₀, hs⟩
      · exact absurd (hemp ▸ hm1) (Set.notMem_empty _)
      · rw [hs] at hm1 hm2
        exact hm1.trans hm2.symm
    have hlink2 : F.IsLink (edgeOf i j₁) (.inr i) (.inl (uCol j₂)) := heq ▸ hedgeOf_link i j₂
    have hu := (hedgeOf_link i j₁).right_unique hlink2
    exact Sum.inr_injective (congrArg (fun v : {v : V(G) // v ≠ a} ↦ v.1.1) (Sum.inl_injective hu))
  have hbot_col_inj : ∀ j : Fin n, Function.Injective (fun i ↦ bot i j) := by
    intro j i₁ i₂ hbot
    set ℓ := bot i₁ j
    have hdeg1 : (colorSubgraph F c' ℓ).degree (.inl (uCol j)) ≤ 1 := by
      rw [hF_deg_other (uCol j) ℓ]
      have h := hG_deg_col j ℓ
      change (colorSubgraph G c ℓ).degree (.inr j) ≤ 1
      rw [h]
      rcases hB01 j ℓ with h0 | h1 <;> omega
    have hloop := colorSubgraph_loopless F c' ℓ
    have hfin := (hF_finE.subset (colorSubgraph_isSpanningSubgraph F c' ℓ).le.edgeSet_mono).subset
      ((colorSubgraph F c' ℓ).incidenceSet_subset_edgeSet (.inl (uCol j)))
    rw [(colorSubgraph F c' ℓ).degree_eq_incidenceCount, incidenceCount_def,
      Set.ncard_le_one_iff_eq hfin] at hdeg1
    have hm1 : edgeOf i₁ j ∈ (colorSubgraph F c' ℓ).incidenceSet (.inl (uCol j)) :=
      ⟨.inr i₁, (colorSubgraph_isLink_iff F c' ℓ _ _ _).mpr ⟨(hedgeOf_link i₁ j).symm, rfl⟩⟩
    have hm2 : edgeOf i₂ j ∈ (colorSubgraph F c' ℓ).incidenceSet (.inl (uCol j)) :=
      ⟨.inr i₂, (colorSubgraph_isLink_iff F c' ℓ _ _ _).mpr
        ⟨(hedgeOf_link i₂ j).symm, hbot.symm⟩⟩
    have heq : edgeOf i₁ j = edgeOf i₂ j := by
      rcases hdeg1 with hemp | ⟨e₀, hs⟩
      · exact absurd (hemp ▸ hm1) (Set.notMem_empty _)
      · rw [hs] at hm1 hm2
        exact hm1.trans hm2.symm
    have hlink2 : F.IsLink (edgeOf i₁ j) (.inr i₂) (.inl (uCol j)) := heq ▸ hedgeOf_link i₂ j
    exact Sum.inr_injective ((hedgeOf_link i₁ j).left_unique hlink2)
  have hbot_disj : ∀ (i₀ : Fin r) (i : Fin (n - r)) (j : Fin n), L i₀ j ≠ bot i j := by
    intro i₀ i j
    set ℓ := bot i j
    have hm : edgeOf i j ∈ (colorSubgraph F c' ℓ).incidenceSet (.inl (uCol j)) :=
      ⟨.inr i, (colorSubgraph_isLink_iff F c' ℓ _ _ _).mpr ⟨(hedgeOf_link i j).symm, rfl⟩⟩
    have hloop := colorSubgraph_loopless F c' ℓ
    have hfin := (hF_finE.subset (colorSubgraph_isSpanningSubgraph F c' ℓ).le.edgeSet_mono).subset
      ((colorSubgraph F c' ℓ).incidenceSet_subset_edgeSet (.inl (uCol j)))
    have hpos : 0 < (colorSubgraph F c' ℓ).degree (.inl (uCol j)) := by
      rw [(colorSubgraph F c' ℓ).degree_eq_incidenceCount, incidenceCount_def]
      exact (Set.ncard_pos hfin).mpr ⟨edgeOf i j, hm⟩
    rw [hF_deg_other (uCol j) ℓ] at hpos
    have hBpos : 0 < B j ℓ := by
      change 0 < (colorSubgraph G c ℓ).degree (.inr j) at hpos
      rwa [hG_deg_col j ℓ] at hpos
    have hadj := lt_of_lt_of_le hBpos (hBle j ℓ)
    rw [hallAuxAdj_apply] at hadj
    split_ifs at hadj with hall
    · exact hall i₀
    · omega
  have hedgeOf_inj : Function.Injective (fun p : Fin (n - r) × Fin n ↦ edgeOf p.1 p.2) := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    dsimp only at heq
    have h1 := hedgeOf_link i₁ j₁
    have h2 : F.IsLink (edgeOf i₁ j₁) (.inr i₂) (.inl (uCol j₂)) := heq ▸ hedgeOf_link i₂ j₂
    rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨hi, hj⟩ | ⟨habs, _⟩
    · exact Prod.ext (Sum.inr_injective hi)
        (Sum.inr_injective (congrArg (fun v : {v : V(G) // v ≠ a} ↦ v.1.1) (Sum.inl_injective hj)))
    · exact absurd habs Sum.inr_ne_inl
  have hedgeOf_surj : ∀ e ∈ E(F), ∃ p : Fin (n - r) × Fin n, edgeOf p.1 p.2 = e := by
    have himg_sub : (Finset.univ.image fun p : Fin (n - r) × Fin n ↦ edgeOf p.1 p.2) ⊆
        hF_finE.toFinset := by
      intro e he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      exact hF_finE.mem_toFinset.mpr (hedgeOf_link p.1 p.2).edge_mem
    have hcard_eq : (Finset.univ.image fun p : Fin (n - r) × Fin n ↦ edgeOf p.1 p.2).card =
        hF_finE.toFinset.card := by
      rw [Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, ← Set.ncard_coe_finset, hF_finE.coe_toFinset, hF_E,
        hG_edges_total]
    have heq := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    intro e he
    have he' : e ∈ Finset.univ.image (fun p : Fin (n - r) × Fin n ↦ edgeOf p.1 p.2) :=
      heq ▸ hF_finE.mem_toFinset.mpr he
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp he'
    exact ⟨p, hp⟩
  have hbot_occ : ∀ ℓ : Fin k, symbolOcc bot ℓ = ρ ℓ - symbolOcc L ℓ := by
    intro ℓ
    have hfinC : E(colorSubgraph F c' ℓ).Finite :=
      hF_finE.subset (colorSubgraph_isSpanningSubgraph F c' ℓ).le.edgeSet_mono
    rw [symbolOcc_def, subrectSymbolCount_def, ← hG_edges_col ℓ, ← hF_edges ℓ,
      ← hfinC.coe_toFinset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun p _ ↦ edgeOf p.1 p.2) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ hedgeOf_inj h) (fun e he ↦ ?_)
    · rw [Finset.mem_filter] at hp
      exact hfinC.mem_toFinset.mpr ((mem_edgeSet_colorSubgraph_iff F c' ℓ _).mpr
        ⟨(hedgeOf_link p.1 p.2).edge_mem, hp.2⟩)
    · obtain ⟨heF, hc'⟩ := (mem_edgeSet_colorSubgraph_iff F c' ℓ e).mp (hfinC.mem_toFinset.mp he)
      obtain ⟨p, rfl⟩ := hedgeOf_surj e heF
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, rfl⟩
  let L' : Fin n → Fin n → Fin k := fun i j ↦
    if h : i.1 < r then L ⟨i.1, h⟩ j else bot ⟨i.1 - r, by omega⟩ j
  refine ⟨L', ?_, fun i j ↦ by simp [L', i.2]⟩
  rw [isRhoLatinSquare_iff]
  refine ⟨⟨fun i j₁ j₂ hij ↦ ?_, fun j i₁ i₂ hij ↦ ?_⟩, fun ℓ ↦ ?_⟩
  · dsimp only [L'] at hij
    split_ifs at hij with h
    · exact hL.isLatinRectangle.row_injective ⟨i.1, h⟩ hij
    · exact hbot_row_inj ⟨i.1 - r, by omega⟩ hij
  · dsimp only [L'] at hij
    by_cases h1 : i₁.1 < r <;> by_cases h2 : i₂.1 < r
    · simp only [h1, h2, ↓reduceDIte] at hij
      exact Fin.ext (congrArg (Fin.val (n := r)) (hL.isLatinRectangle.col_injective j hij))
    · simp only [h1, h2, ↓reduceDIte] at hij
      exact absurd hij (hbot_disj ⟨i₁.1, h1⟩ ⟨i₂.1 - r, by omega⟩ j)
    · simp only [h1, h2, ↓reduceDIte] at hij
      exact absurd hij.symm (hbot_disj ⟨i₂.1, h2⟩ ⟨i₁.1 - r, by omega⟩ j)
    · simp only [h1, h2, ↓reduceDIte] at hij
      have hsub := congrArg Fin.val (hbot_col_inj j hij)
      dsimp only at hsub
      exact Fin.ext (by omega)
  · have htop_eq : (fun (i : Fin r) (j : Fin n) ↦ L' (Fin.castLE hlt.le i) j) = L := by
      funext i j; simp [L', i.2]
    have hbot_eq : (fun (i : Fin (n - r)) (j : Fin n) ↦ L' ⟨r + i.1, by omega⟩ j) = bot := by
      funext i j
      have hnot : ¬ r + i.1 < r := by omega
      simp [L', hnot]
    rw [symbolOcc_split_rows hlt.le L' ℓ, htop_eq, hbot_eq, hbot_occ ℓ,
      Nat.add_sub_of_le (hL.symbolOcc_le_rho ℓ)]

/-- Detachment-to-$f$-factor equivalence: an $r \times n$ $\rho$-latin rectangle `L` completes to
an $n \times n$ $\rho$-latin square iff `ρ ℓ - symbolOcc L ℓ ≤ n - r` for every `ℓ` and the
auxiliary bipartite graph `hallAuxGraph L` admits a `hallCap r n ρ L`-factor. -/
theorem canCompleteRhoLatinFin_iff_hasFFactor_hallAuxGraph {r n k : ℕ} (hr : r ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    CanCompleteRhoLatinFin hr le_rfl ρ L ↔
      (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧
        (hallAuxGraph L).HasFFactor (fun v ↦ hallCap r n ρ L v.1) := by
  classical
  rw [hallAuxGraph_def, hasFFactor_ofBiadjMatrix_iff_exists_matrix]
  constructor
  · intro hcan
    have hryser : ∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r := fun ℓ ↦ by
      have h := hcan.ryser_ineq ℓ
      omega
    refine ⟨hryser, ?_⟩
    obtain ⟨L', hL', hExt⟩ := hcan
    have hExt' : ∀ (i : Fin r) (j : Fin n), L' (Fin.castLE hr i) j = L i j := fun i j ↦ by
      simpa using hExt i j
    let B : Matrix (Fin n) (Fin k) ℕ := Matrix.of fun j ℓ ↦
      if ∃ i : Fin (n - r), L' ⟨r + i.1, by omega⟩ j = ℓ then 1 else 0
    refine ⟨B, fun j ℓ ↦ ?_, fun j ↦ ?_, fun ℓ ↦ ?_⟩
    · simp only [B, Matrix.of_apply, hallAuxAdj_apply]
      split_ifs with hex hall
      · exact le_rfl
      · exfalso
        push Not at hall
        obtain ⟨i, hi⟩ := hex
        obtain ⟨i₀, hi₀⟩ := hall
        have heq : L' (Fin.castLE hr i₀) j = L' ⟨r + i.1, by omega⟩ j := by
          rw [hExt' i₀ j, hi₀, hi]
        have hidx := congrArg Fin.val (hL'.isLatinRectangle.col_injective j heq)
        simp only [Fin.val_castLE] at hidx
        omega
      · exact Nat.zero_le _
      · exact le_rfl
    · simp only [B, Matrix.of_apply, hallCap_inl]
      rw [← Finset.card_filter]
      have hfilt : (Finset.univ.filter fun ℓ : Fin k ↦
            ∃ i : Fin (n - r), L' ⟨r + i.1, by omega⟩ j = ℓ) =
          Finset.univ.image (fun i : Fin (n - r) ↦ L' ⟨r + i.1, by omega⟩ j) := by
        ext ℓ; simp
      have hinj : Function.Injective (fun i : Fin (n - r) ↦ L' ⟨r + i.1, by omega⟩ j) := by
        intro i₁ i₂ h
        have hidx := congrArg Fin.val (hL'.isLatinRectangle.col_injective j h)
        simp only at hidx
        exact Fin.ext (by omega)
      rw [hfilt, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · simp only [B, Matrix.of_apply, hallCap_inr]
      rw [← Finset.card_filter]
      have htot := hL'.symbolOcc_eq ℓ
      rw [symbolOcc_split_rows hr L' ℓ,
        show (fun (i : Fin r) (j : Fin n) ↦ L' (Fin.castLE hr i) j) = L from
          funext fun i ↦ funext fun j ↦ hExt' i j] at htot
      have hbot_card : symbolOcc (fun (i : Fin (n - r)) (j : Fin n) ↦ L' ⟨r + i.1, by omega⟩ j) ℓ =
          (Finset.univ.filter fun j : Fin n ↦
            ∃ i : Fin (n - r), L' ⟨r + i.1, by omega⟩ j = ℓ).card := by
        rw [symbolOcc_def, subrectSymbolCount_def]
        refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hj ↦ ?_)
          (fun j hj ↦ ?_)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, (Finset.mem_filter.mp hp).2⟩
        · have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have hcol : L' ⟨r + p₁.1.1, by omega⟩ p₁.2 = L' ⟨r + p₂.1.1, by omega⟩ p₁.2 := by
            rw [h1, ← h2, hj]
          have hidx := congrArg Fin.val (hL'.isLatinRectangle.col_injective p₁.2 hcol)
          simp only at hidx
          exact Prod.ext (Fin.ext (by omega)) hj
        · obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp hj
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      omega
  · rintro ⟨hryser, B, hBle, hBrow, hBcol⟩
    rcases hr.eq_or_lt with rfl | hlt
    · refine ⟨L, ?_, fun i j ↦ rfl⟩
      rw [isRhoLatinSquare_iff]
      refine ⟨hL.isLatinRectangle, fun ℓ ↦ ?_⟩
      have h1 := hryser ℓ
      have h2 := hL.symbolOcc_le_rho ℓ
      omega
    · exact backward_complete_of_matrix hlt hL hryser hBle
        (fun j ↦ by simpa using hBrow j) (fun ℓ ↦ by simpa using hBcol ℓ)

end DetachmentBridge

/-! ### Translation of Ore's conditions on `hallAuxGraph L` to `HallCond1`–`HallCond6` -/

section OreTranslation

private def embLeft {r n k : ℕ} (L : Fin r → Fin n → Fin k) :
    Fin n ↪ V(ofBiadjMatrix (hallAuxAdj L)) :=
  ⟨fun j ↦ ⟨.inl j, by simp⟩, fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h)⟩

private def embRight {r n k : ℕ} (L : Fin r → Fin n → Fin k) :
    Fin k ↪ V(ofBiadjMatrix (hallAuxAdj L)) :=
  ⟨fun ℓ ↦ ⟨.inr ℓ, by simp⟩, fun _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h)⟩

private lemma embLeft_val {r n k : ℕ} (L : Fin r → Fin n → Fin k) (j : Fin n) :
    (embLeft L j).1 = .inl j := rfl

private lemma embRight_val {r n k : ℕ} (L : Fin r → Fin n → Fin k) (ℓ : Fin k) :
    (embRight L ℓ).1 = .inr ℓ := rfl

private def mapLeft {r n k : ℕ} (L : Fin r → Fin n → Fin k) (J : Finset (Fin n)) :
    Finset V(ofBiadjMatrix (hallAuxAdj L)) :=
  J.map (embLeft L)

private def mapRight {r n k : ℕ} (L : Fin r → Fin n → Fin k) (K : Finset (Fin k)) :
    Finset V(ofBiadjMatrix (hallAuxAdj L)) :=
  K.map (embRight L)

private lemma mapLeft_subset {r n k : ℕ} (L : Fin r → Fin n → Fin k) (J : Finset (Fin n)) :
    mapLeft L J ⊆ ofBiadjMatrixLeftFinset (hallAuxAdj L) := by
  intro v hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
  exact (mem_ofBiadjMatrixLeftFinset_iff (hallAuxAdj L) _).mpr ⟨j, embLeft_val L j⟩

private lemma mapRight_subset {r n k : ℕ} (L : Fin r → Fin n → Fin k) (K : Finset (Fin k)) :
    mapRight L K ⊆ ofBiadjMatrixRightFinset (hallAuxAdj L) := by
  intro v hv
  obtain ⟨ℓ, _, rfl⟩ := Finset.mem_map.mp hv
  exact (mem_ofBiadjMatrixRightFinset_iff (hallAuxAdj L) _).mpr ⟨ℓ, embRight_val L ℓ⟩

private lemma exists_mapLeft_eq {r n k : ℕ} (L : Fin r → Fin n → Fin k)
    {A : Finset V(ofBiadjMatrix (hallAuxAdj L))}
    (hA : A ⊆ ofBiadjMatrixLeftFinset (hallAuxAdj L)) :
    ∃ J : Finset (Fin n), mapLeft L J = A := by
  classical
  refine ⟨Finset.univ.filter fun j ↦ embLeft L j ∈ A, ?_⟩
  ext v
  simp only [mapLeft, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hv
    obtain ⟨j, hj⟩ := (mem_ofBiadjMatrixLeftFinset_iff (hallAuxAdj L) v).mp (hA hv)
    have hv' : embLeft L j = v := Subtype.ext ((embLeft_val L j).trans hj.symm)
    exact ⟨j, hv'.symm ▸ hv, hv'⟩

private lemma exists_mapRight_eq {r n k : ℕ} (L : Fin r → Fin n → Fin k)
    {B : Finset V(ofBiadjMatrix (hallAuxAdj L))}
    (hB : B ⊆ ofBiadjMatrixRightFinset (hallAuxAdj L)) :
    ∃ K : Finset (Fin k), mapRight L K = B := by
  classical
  refine ⟨Finset.univ.filter fun ℓ ↦ embRight L ℓ ∈ B, ?_⟩
  ext v
  simp only [mapRight, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩; exact hℓ
  · intro hv
    obtain ⟨ℓ, hℓ⟩ := (mem_ofBiadjMatrixRightFinset_iff (hallAuxAdj L) v).mp (hB hv)
    have hv' : embRight L ℓ = v := Subtype.ext ((embRight_val L ℓ).trans hℓ.symm)
    exact ⟨ℓ, hv'.symm ▸ hv, hv'⟩

private lemma sdiff_mapLeft {r n k : ℕ} (L : Fin r → Fin n → Fin k) (J : Finset (Fin n)) :
    ofBiadjMatrixLeftFinset (hallAuxAdj L) \ mapLeft L J = mapLeft L Jᶜ := by
  ext v
  simp only [Finset.mem_sdiff, mem_ofBiadjMatrixLeftFinset_iff, mapLeft, Finset.mem_map,
    Finset.mem_compl]
  constructor
  · rintro ⟨⟨j, hj⟩, hnot⟩
    have hv' : embLeft L j = v := Subtype.ext ((embLeft_val L j).trans hj.symm)
    exact ⟨j, fun hjJ ↦ hnot ⟨j, hjJ, hv'⟩, hv'⟩
  · rintro ⟨j, hjnot, rfl⟩
    refine ⟨⟨j, embLeft_val L j⟩, ?_⟩
    rintro ⟨j', hj', heq⟩
    exact hjnot ((embLeft L).injective heq ▸ hj')

private lemma sdiff_mapRight {r n k : ℕ} (L : Fin r → Fin n → Fin k) (K : Finset (Fin k)) :
    ofBiadjMatrixRightFinset (hallAuxAdj L) \ mapRight L K = mapRight L Kᶜ := by
  ext v
  simp only [Finset.mem_sdiff, mem_ofBiadjMatrixRightFinset_iff, mapRight, Finset.mem_map,
    Finset.mem_compl]
  constructor
  · rintro ⟨⟨ℓ, hℓ⟩, hnot⟩
    have hv' : embRight L ℓ = v := Subtype.ext ((embRight_val L ℓ).trans hℓ.symm)
    exact ⟨ℓ, fun hℓK ↦ hnot ⟨ℓ, hℓK, hv'⟩, hv'⟩
  · rintro ⟨ℓ, hℓnot, rfl⟩
    refine ⟨⟨ℓ, embRight_val L ℓ⟩, ?_⟩
    rintro ⟨ℓ', hℓ', heq⟩
    exact hℓnot ((embRight L).injective heq ▸ hℓ')

private lemma sum_hallCap_mapLeft {r n k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k)
    (J : Finset (Fin n)) :
    ∑ x ∈ mapLeft L J, hallCap r n ρ L x.1 = J.card * (n - r) := by
  rw [mapLeft, Finset.sum_map]
  simp [embLeft_val]

private lemma sum_hallCap_mapRight {r n k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin n → Fin k)
    (K : Finset (Fin k)) :
    ∑ y ∈ mapRight L K, hallCap r n ρ L y.1 = ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) := by
  rw [mapRight, Finset.sum_map]
  simp [embRight_val]

private lemma betweenEdgeCount_mapLeft {r n k : ℕ} (L : Fin r → Fin n → Fin k)
    (J : Finset (Fin n)) (ℓ : Fin k) :
    (ofBiadjMatrix (hallAuxAdj L)).betweenEdgeCount {.inr ℓ}
      (Subtype.val '' (mapLeft L J : Set V(ofBiadjMatrix (hallAuxAdj L)))) =
        missingColsForSym L J ℓ := by
  have : Finite E(ofBiadjMatrix (hallAuxAdj L)) :=
    (finite_edgeSet_ofBiadjMatrix (hallAuxAdj L)).to_subtype
  have hdisj : ∀ a ∈ mapLeft L J, (Sum.inr ℓ : Fin n ⊕ Fin k) ≠ a.1 := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
    exact Sum.inr_ne_inl
  rw [betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity hdisj, mapLeft, Finset.sum_map,
    missingColsForSym_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [embLeft_val, edgeMultiplicity_ofBiadjMatrix_inr_inl, hallAuxAdj_apply]
  split_ifs <;> rfl

private lemma betweenEdgeCount_mapRight {r n k : ℕ} (L : Fin r → Fin n → Fin k)
    (K : Finset (Fin k)) (j : Fin n) :
    (ofBiadjMatrix (hallAuxAdj L)).betweenEdgeCount {.inl j}
      (Subtype.val '' (mapRight L K : Set V(ofBiadjMatrix (hallAuxAdj L)))) =
        missingSymsInCol L K j := by
  have : Finite E(ofBiadjMatrix (hallAuxAdj L)) :=
    (finite_edgeSet_ofBiadjMatrix (hallAuxAdj L)).to_subtype
  have hdisj : ∀ b ∈ mapRight L K, (Sum.inl j : Fin n ⊕ Fin k) ≠ b.1 := by
    intro b hb
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_map.mp hb
    exact Sum.inl_ne_inr
  rw [betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity hdisj, mapRight, Finset.sum_map,
    missingSymsInCol_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [embRight_val, edgeMultiplicity_ofBiadjMatrix_inl_inr, hallAuxAdj_apply]
  split_ifs <;> rfl

private lemma betweenEdgeCount_mapLeft_mapRight {r n k : ℕ} (L : Fin r → Fin n → Fin k)
    (J : Finset (Fin n)) (K : Finset (Fin k)) :
    (ofBiadjMatrix (hallAuxAdj L)).betweenEdgeCount
      (Subtype.val '' (mapLeft L J : Set V(ofBiadjMatrix (hallAuxAdj L))))
      (Subtype.val '' (mapRight L K : Set V(ofBiadjMatrix (hallAuxAdj L)))) =
        missingColsSyms L J K := by
  have : Finite E(ofBiadjMatrix (hallAuxAdj L)) :=
    (finite_edgeSet_ofBiadjMatrix (hallAuxAdj L)).to_subtype
  have hdisj : Disjoint (mapLeft L J) (mapRight L K) := by
    rw [Finset.disjoint_left]
    intro v ha hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨ℓ, _, h⟩ := Finset.mem_map.mp hb
    exact Sum.inl_ne_inr (congrArg Subtype.val h).symm
  rw [betweenEdgeCount_eq_sum_sum_edgeMultiplicity hdisj, mapLeft, Finset.sum_map,
    missingColsSyms_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mapRight, Finset.sum_map, missingSymsInCol_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [embLeft_val, embRight_val, edgeMultiplicity_ofBiadjMatrix_inl_inr, hallAuxAdj_apply]
  split_ifs <;> rfl

private lemma sum_ofBiadjLeft {r n k : ℕ} (L : Fin r → Fin n → Fin k)
    (g : V(ofBiadjMatrix (hallAuxAdj L)) → ℕ) :
    ∑ x ∈ ofBiadjMatrixLeftFinset (hallAuxAdj L), g x = ∑ j : Fin n, g ⟨.inl j, by simp⟩ := by
  symm
  refine Finset.sum_bij (fun j _ ↦ ⟨.inl j, by simp⟩) (fun j _ ↦ ?_)
    (fun _ _ _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h)) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  · exact (mem_ofBiadjMatrixLeftFinset_iff (hallAuxAdj L) _).mpr ⟨j, rfl⟩
  · obtain ⟨j, hj⟩ := (mem_ofBiadjMatrixLeftFinset_iff (hallAuxAdj L) v).mp hv
    exact ⟨j, Finset.mem_univ _, Subtype.ext hj.symm⟩

private lemma sum_ofBiadjRight {r n k : ℕ} (L : Fin r → Fin n → Fin k)
    (g : V(ofBiadjMatrix (hallAuxAdj L)) → ℕ) :
    ∑ y ∈ ofBiadjMatrixRightFinset (hallAuxAdj L), g y = ∑ ℓ : Fin k, g ⟨.inr ℓ, by simp⟩ := by
  symm
  refine Finset.sum_bij (fun ℓ _ ↦ ⟨.inr ℓ, by simp⟩) (fun ℓ _ ↦ ?_)
    (fun _ _ _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h)) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  · exact (mem_ofBiadjMatrixRightFinset_iff (hallAuxAdj L) _).mpr ⟨ℓ, rfl⟩
  · obtain ⟨ℓ, hℓ⟩ := (mem_ofBiadjMatrixRightFinset_iff (hallAuxAdj L) v).mp hv
    exact ⟨ℓ, Finset.mem_univ _, Subtype.ext hℓ.symm⟩

private lemma hallAux_balance {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    ∑ x ∈ ofBiadjMatrixLeftFinset (hallAuxAdj L), hallCap r n ρ L x.1 =
      ∑ y ∈ ofBiadjMatrixRightFinset (hallAuxAdj L), hallCap r n ρ L y.1 := by
  simpa [sum_ofBiadjLeft, sum_ofBiadjRight] using sum_hallCap_left_eq_right hr hρ hL

private lemma hasFFactor_hallAuxGraph_iff_hallCond1 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    (hallAuxGraph L).HasFFactor (fun v ↦ hallCap r n ρ L v.1) ↔ HallCond1 r n ρ L := by
  rw [hallAuxGraph_def]
  have : Finite E(ofBiadjMatrix (hallAuxAdj L)) :=
    (finite_edgeSet_ofBiadjMatrix (hallAuxAdj L)).to_subtype
  rw [(isBipartition_ofBiadjMatrix (hallAuxAdj L)).hasFFactor_iff_ore
      (fun v ↦ hallCap r n ρ L v.1),
    and_iff_right (hallAux_balance hr hρ hL), hallCond1_iff]
  constructor
  · intro h J
    have hJ := h (mapLeft L J) (mapLeft_subset L J)
    rw [sum_hallCap_mapLeft, sum_ofBiadjRight] at hJ
    simpa [betweenEdgeCount_mapLeft] using hJ
  · intro h A hA
    obtain ⟨J, rfl⟩ := exists_mapLeft_eq L hA
    rw [sum_hallCap_mapLeft, sum_ofBiadjRight]
    simpa [betweenEdgeCount_mapLeft] using h J

private lemma hasFFactor_hallAuxGraph_iff_hallCond2 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    (hallAuxGraph L).HasFFactor (fun v ↦ hallCap r n ρ L v.1) ↔ HallCond2 r n ρ L := by
  rw [hallAuxGraph_def]
  have : Finite E(ofBiadjMatrix (hallAuxAdj L)) :=
    (finite_edgeSet_ofBiadjMatrix (hallAuxAdj L)).to_subtype
  rw [(isBipartition_ofBiadjMatrix (hallAuxAdj L)).hasFFactor_iff_ore_min_right
      (fun v ↦ hallCap r n ρ L v.1),
    and_iff_right (hallAux_balance hr hρ hL), hallCond2_iff]
  constructor
  · intro h K
    have hK := h (mapRight L K) (mapRight_subset L K)
    rw [sum_hallCap_mapRight, sum_ofBiadjLeft] at hK
    simpa [betweenEdgeCount_mapRight] using hK
  · intro h B hB
    obtain ⟨K, rfl⟩ := exists_mapRight_eq L hB
    rw [sum_hallCap_mapRight, sum_ofBiadjLeft]
    simpa [betweenEdgeCount_mapRight] using h K

private lemma hasFFactor_hallAuxGraph_iff_hallCond3 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    (hallAuxGraph L).HasFFactor (fun v ↦ hallCap r n ρ L v.1) ↔ HallCond3 r n ρ L := by
  rw [hallAuxGraph_def]
  have : Finite E(ofBiadjMatrix (hallAuxAdj L)) :=
    (finite_edgeSet_ofBiadjMatrix (hallAuxAdj L)).to_subtype
  rw [(isBipartition_ofBiadjMatrix (hallAuxAdj L)).hasFFactor_iff_ore_sub_left
      (fun v ↦ hallCap r n ρ L v.1),
    and_iff_right (hallAux_balance hr hρ hL), hallCond3_iff]
  constructor
  · intro h J
    have hJ := h (mapLeft L J) (mapLeft_subset L J)
    rw [sum_hallCap_mapLeft, sdiff_mapLeft, sum_ofBiadjRight] at hJ
    simpa [betweenEdgeCount_mapLeft] using hJ
  · intro h A hA
    obtain ⟨J, rfl⟩ := exists_mapLeft_eq L hA
    rw [sum_hallCap_mapLeft, sdiff_mapLeft, sum_ofBiadjRight]
    simpa [betweenEdgeCount_mapLeft] using h J

private lemma hasFFactor_hallAuxGraph_iff_hallCond4 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    (hallAuxGraph L).HasFFactor (fun v ↦ hallCap r n ρ L v.1) ↔ HallCond4 r n ρ L := by
  rw [hallAuxGraph_def]
  have : Finite E(ofBiadjMatrix (hallAuxAdj L)) :=
    (finite_edgeSet_ofBiadjMatrix (hallAuxAdj L)).to_subtype
  rw [(isBipartition_ofBiadjMatrix (hallAuxAdj L)).hasFFactor_iff_ore_sub_right
      (fun v ↦ hallCap r n ρ L v.1),
    and_iff_right (hallAux_balance hr hρ hL), hallCond4_iff]
  constructor
  · intro h K
    have hK := h (mapRight L K) (mapRight_subset L K)
    rw [sum_hallCap_mapRight, sdiff_mapRight, sum_ofBiadjLeft] at hK
    simpa [betweenEdgeCount_mapRight] using hK
  · intro h B hB
    obtain ⟨K, rfl⟩ := exists_mapRight_eq L hB
    rw [sum_hallCap_mapRight, sdiff_mapRight, sum_ofBiadjLeft]
    simpa [betweenEdgeCount_mapRight] using h K

private lemma hasFFactor_hallAuxGraph_iff_hallCond5 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    (hallAuxGraph L).HasFFactor (fun v ↦ hallCap r n ρ L v.1) ↔ HallCond5 r n ρ L := by
  rw [hallAuxGraph_def]
  have : Finite E(ofBiadjMatrix (hallAuxAdj L)) :=
    (finite_edgeSet_ofBiadjMatrix (hallAuxAdj L)).to_subtype
  rw [(isBipartition_ofBiadjMatrix (hallAuxAdj L)).hasFFactor_iff_ore_cut_left
      (fun v ↦ hallCap r n ρ L v.1),
    and_iff_right (hallAux_balance hr hρ hL), hallCond5_iff]
  constructor
  · intro h J K
    have hJK := h (mapLeft L J) (mapLeft_subset L J) (mapRight L K) (mapRight_subset L K)
    rw [sum_hallCap_mapLeft, sum_hallCap_mapRight, sdiff_mapRight] at hJK
    simpa [betweenEdgeCount_mapLeft_mapRight] using hJK
  · intro h A hA B hB
    obtain ⟨J, rfl⟩ := exists_mapLeft_eq L hA
    obtain ⟨K, rfl⟩ := exists_mapRight_eq L hB
    rw [sum_hallCap_mapLeft, sum_hallCap_mapRight, sdiff_mapRight]
    simpa [betweenEdgeCount_mapLeft_mapRight] using h J K

private lemma hasFFactor_hallAuxGraph_iff_hallCond6 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    (hallAuxGraph L).HasFFactor (fun v ↦ hallCap r n ρ L v.1) ↔ HallCond6 r n ρ L := by
  rw [hallAuxGraph_def]
  have : Finite E(ofBiadjMatrix (hallAuxAdj L)) :=
    (finite_edgeSet_ofBiadjMatrix (hallAuxAdj L)).to_subtype
  rw [(isBipartition_ofBiadjMatrix (hallAuxAdj L)).hasFFactor_iff_ore_cut_right
      (fun v ↦ hallCap r n ρ L v.1),
    and_iff_right (hallAux_balance hr hρ hL), hallCond6_iff]
  constructor
  · intro h J K
    have hKJ := h (mapRight L K) (mapRight_subset L K) (mapLeft L J) (mapLeft_subset L J)
    rw [sum_hallCap_mapLeft, sum_hallCap_mapRight, sdiff_mapLeft] at hKJ
    simpa [betweenEdgeCount_mapLeft_mapRight, missingColsSyms_eq_missingSymsCols] using hKJ
  · intro h B hB A hA
    obtain ⟨K, rfl⟩ := exists_mapRight_eq L hB
    obtain ⟨J, rfl⟩ := exists_mapLeft_eq L hA
    rw [sum_hallCap_mapLeft, sum_hallCap_mapRight, sdiff_mapLeft]
    simpa [betweenEdgeCount_mapLeft_mapRight, missingColsSyms_eq_missingSymsCols] using h J K

end OreTranslation

/-! ### Main Theorems (Theorems 3.1 and 1.1) -/

section MainTheorems

/-- **Hall's Theorem for $\rho$-latin Rectangles (TFAE)**: an $r \times n$ $\rho$-latin rectangle
`L` (with `r ≤ n` and valid multiplicity vector `ρ`) can be completed to an $n \times n$
$\rho$-latin square if and only if `ρ ℓ - symbolOcc L ℓ ≤ n - r` for all `ℓ` and any one of the
six conditions `HallCond1`–`HallCond6` holds. -/
theorem tfae_canCompleteRhoLatinFin_fullCols {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    List.TFAE
      [CanCompleteRhoLatinFin hr le_rfl ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond1 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond2 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond3 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond4 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond5 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond6 r n ρ L] := by
  have hbase := canCompleteRhoLatinFin_iff_hasFFactor_hallAuxGraph hr hL
  tfae_have 1 ↔ 2 :=
    hbase.trans (and_congr_right fun _ ↦ hasFFactor_hallAuxGraph_iff_hallCond1 hr hρ hL)
  tfae_have 1 ↔ 3 :=
    hbase.trans (and_congr_right fun _ ↦ hasFFactor_hallAuxGraph_iff_hallCond2 hr hρ hL)
  tfae_have 1 ↔ 4 :=
    hbase.trans (and_congr_right fun _ ↦ hasFFactor_hallAuxGraph_iff_hallCond3 hr hρ hL)
  tfae_have 1 ↔ 5 :=
    hbase.trans (and_congr_right fun _ ↦ hasFFactor_hallAuxGraph_iff_hallCond4 hr hρ hL)
  tfae_have 1 ↔ 6 :=
    hbase.trans (and_congr_right fun _ ↦ hasFFactor_hallAuxGraph_iff_hallCond5 hr hρ hL)
  tfae_have 1 ↔ 7 :=
    hbase.trans (and_congr_right fun _ ↦ hasFFactor_hallAuxGraph_iff_hallCond6 hr hρ hL)
  tfae_finish

/-- Completion of an $r \times n$ $\rho$-latin rectangle in terms of `HallCond1`. -/
theorem canCompleteRhoLatinFin_fullCols_iff_hallCond1 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    CanCompleteRhoLatinFin hr le_rfl ρ L ↔
      (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond1 r n ρ L :=
  (tfae_canCompleteRhoLatinFin_fullCols hr hρ hL).out 1 2

/-- Completion of an $r \times n$ $\rho$-latin rectangle in terms of `HallCond2`. -/
theorem canCompleteRhoLatinFin_fullCols_iff_hallCond2 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    CanCompleteRhoLatinFin hr le_rfl ρ L ↔
      (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond2 r n ρ L :=
  (tfae_canCompleteRhoLatinFin_fullCols hr hρ hL).out 1 3

/-- Completion of an $r \times n$ $\rho$-latin rectangle in terms of `HallCond3`. -/
theorem canCompleteRhoLatinFin_fullCols_iff_hallCond3 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    CanCompleteRhoLatinFin hr le_rfl ρ L ↔
      (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond3 r n ρ L :=
  (tfae_canCompleteRhoLatinFin_fullCols hr hρ hL).out 1 4

/-- Completion of an $r \times n$ $\rho$-latin rectangle in terms of `HallCond4`. -/
theorem canCompleteRhoLatinFin_fullCols_iff_hallCond4 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    CanCompleteRhoLatinFin hr le_rfl ρ L ↔
      (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond4 r n ρ L :=
  (tfae_canCompleteRhoLatinFin_fullCols hr hρ hL).out 1 5

/-- Completion of an $r \times n$ $\rho$-latin rectangle in terms of `HallCond5`. -/
theorem canCompleteRhoLatinFin_fullCols_iff_hallCond5 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    CanCompleteRhoLatinFin hr le_rfl ρ L ↔
      (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond5 r n ρ L :=
  (tfae_canCompleteRhoLatinFin_fullCols hr hρ hL).out 1 6

/-- Completion of an $r \times n$ $\rho$-latin rectangle in terms of `HallCond6`. -/
theorem canCompleteRhoLatinFin_fullCols_iff_hallCond6 {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    CanCompleteRhoLatinFin hr le_rfl ρ L ↔
      (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond6 r n ρ L :=
  (tfae_canCompleteRhoLatinFin_fullCols hr hρ hL).out 1 7

/-- **Goldwasser–Hilton–Hoffman–Özkan Theorem**: an $r \times n$ $\rho$-latin rectangle `L` can
be completed to an $n \times n$ $\rho$-latin square iff `ρ ℓ - symbolOcc L ℓ ≤ n - r` for all `ℓ`
and either `HallCond1 r n ρ L` or `HallCond3 r n ρ L` holds. -/
theorem goldwasser_hilton_hoffman_ozkan {r n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsRhoMultiplicity n ρ) {L : Fin r → Fin n → Fin k} (hL : IsRhoLatinRect ρ L) :
    List.TFAE
      [CanCompleteRhoLatinFin hr le_rfl ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond1 r n ρ L,
       (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ ≤ n - r) ∧ HallCond3 r n ρ L] := by
  tfae_have 1 ↔ 2 := canCompleteRhoLatinFin_fullCols_iff_hallCond1 hr hρ hL
  tfae_have 1 ↔ 3 := canCompleteRhoLatinFin_fullCols_iff_hallCond3 hr hρ hL
  tfae_finish

end MainTheorems

/-! ### Concrete positive and negative non-vacuity witnesses -/

section NonVacuity

/-- Positive non-vacuity witness with `r < n`: the `1 × 2` rectangle `![![0, 1]]` with
multiplicity `![2, 1, 1]` on `Fin 3` satisfies all six Hall conditions and completes to a
`2 × 2` `![2, 1, 1]`-latin square. -/
theorem witness_hallTheorem_pos_finTwo :
    let ρ : Fin 3 → ℕ := ![2, 1, 1]
    let L : Fin 1 → Fin 2 → Fin 3 := fun _ j ↦ if j = 0 then 0 else 1
    IsRhoMultiplicity 2 ρ ∧ IsRhoLatinRect ρ L ∧
      (∀ ℓ : Fin 3, ρ ℓ - symbolOcc L ℓ ≤ 2 - 1) ∧
      HallCond1 1 2 ρ L ∧ HallCond3 1 2 ρ L ∧
      CanCompleteRhoLatinFin (by decide : 1 ≤ 2) le_rfl ρ L := by
  intro ρ L
  have hρ : IsRhoMultiplicity 2 ρ := by rw [isRhoMultiplicity_iff]; decide
  have hL : IsRhoLatinRect ρ L := by
    rw [isRhoLatinRect_iff]
    exact ⟨⟨by decide, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩, by decide⟩
  have hcan : CanCompleteRhoLatinFin (by decide : 1 ≤ 2) le_rfl ρ L := by
    refine ⟨fun i j ↦ (![![0, 1], ![2, 0]] : Fin 2 → Fin 2 → Fin 3) i j, ?_,
      fun i j ↦ by revert i j; decide⟩
    rw [isRhoLatinSquare_iff]
    exact ⟨⟨by decide, by decide⟩, by decide⟩
  have h1 := (canCompleteRhoLatinFin_fullCols_iff_hallCond1 (by decide : 1 ≤ 2) hρ hL).mp hcan
  have h3 := (canCompleteRhoLatinFin_fullCols_iff_hallCond3 (by decide : 1 ≤ 2) hρ hL).mp hcan
  exact ⟨hρ, hL, h1.1, h1.2, h3.2, hcan⟩

/-- Negative non-vacuity witness with `r < n`: the `2 × 3` rectangle `![![0, 1, 2], ![1, 0, 3]]`
with multiplicity `![3, 3, 2, 1]` on `Fin 4` satisfies `ρ ℓ - symbolOcc L ℓ ≤ 3 - 2` for every
symbol `ℓ`, yet fails `HallCond1` (on `J = {0, 1}`) and hence cannot complete to order `3`. -/
theorem witness_hallTheorem_neg_finThree :
    let ρ : Fin 4 → ℕ := ![3, 3, 2, 1]
    let L : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![1, 0, 3]]
    IsRhoMultiplicity 3 ρ ∧ IsRhoLatinRect ρ L ∧
      (∀ ℓ : Fin 4, ρ ℓ - symbolOcc L ℓ ≤ 3 - 2) ∧
      ¬ HallCond1 2 3 ρ L ∧
      ¬ CanCompleteRhoLatinFin (by decide : 2 ≤ 3) le_rfl ρ L := by
  intro ρ L
  have hρ : IsRhoMultiplicity 3 ρ := by rw [isRhoMultiplicity_iff]; decide
  have hL : IsRhoLatinRect ρ L := by
    rw [isRhoLatinRect_iff]
    exact ⟨⟨by decide, by decide⟩, by decide⟩
  have hryser : ∀ ℓ : Fin 4, ρ ℓ - symbolOcc L ℓ ≤ 3 - 2 := by decide
  have hnot1 : ¬ HallCond1 2 3 ρ L := by
    intro h1
    have hJ := h1 ({0, 1} : Finset (Fin 3))
    have hfail : ¬ (({0, 1} : Finset (Fin 3)).card * (3 - 2) ≤
        ∑ ℓ : Fin 4, min (ρ ℓ - symbolOcc L ℓ) (missingColsForSym L {0, 1} ℓ)) := by decide
    exact hfail hJ
  have hnotcan : ¬ CanCompleteRhoLatinFin (by decide : 2 ≤ 3) le_rfl ρ L := fun hcan ↦
    hnot1 ((canCompleteRhoLatinFin_fullCols_iff_hallCond1 (by decide : 2 ≤ 3) hρ hL).mp hcan).2
  exact ⟨hρ, hL, hryser, hnot1, hnotcan⟩

end NonVacuity

end Papers.arxiv_2201_04793
