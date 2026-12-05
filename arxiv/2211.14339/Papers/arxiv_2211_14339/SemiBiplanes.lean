module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import PaperLib.Combinatorics.SpectralGraph.BipartiteMixing
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import Papers.arxiv_2211_14339.GeneralBounds

import PaperLib.Combinatorics.SpectralGraph.RamanujanGraph
import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Semi-Biplanes, Divisible Semi-Biplanes, and Spectral Edge-Domination Bounds

Formalization of Section 6.3 (introduction and Section 6.3.1) of
*Incidence-free sets and edge domination in incidence graphs*
(`main.tex`, lines 937–1060): semi-biplanes, collinearity
graphs, divisible semi-biplanes, Haemers' bipartite expander mixing lemma for symmetric incidence
structures, the spectral edge-domination lower bound, the exact adjacency spectrum of divisible
semi-biplanes, and its resulting edge-domination bound.

## Main declarations

- **Semi-biplanes and collinearity graphs**:
  `Papers.arxiv_2211_14339.IsSemiBiplane`, `Papers.arxiv_2211_14339.isSemiBiplane_iff`,
  `Papers.arxiv_2211_14339.collinearityGraph`, `Papers.arxiv_2211_14339.collinearityGraph_def`,
  `Papers.arxiv_2211_14339.collinearityGraph_adj_iff`,
  `Papers.arxiv_2211_14339.collinearityGraph_isRegularOfDegree`,
  `Papers.arxiv_2211_14339.biadjMatrix_mul_transpose_eq_of_isSemiBiplane`.
- **Divisible semi-biplanes**:
  `Papers.arxiv_2211_14339.nonCollinearRel`, `Papers.arxiv_2211_14339.nonCollinearRel_def`,
  `Papers.arxiv_2211_14339.nonCollinearRel_iff`,
  `Papers.arxiv_2211_14339.IsDivisibleSemiBiplane`,
  `Papers.arxiv_2211_14339.isDivisibleSemiBiplane_iff`,
  `Papers.arxiv_2211_14339.equivalence_nonCollinearRel_iff_isCompleteMultipartite`,
  `Papers.arxiv_2211_14339.natCard_nonCollinearClass_eq`,
  `Papers.arxiv_2211_14339.one_le_sub_choose_two_of_isSemiBiplane`,
  `Papers.arxiv_2211_14339.choose_two_add_sub_eq_of_isSemiBiplane`,
  `Papers.arxiv_2211_14339.sub_choose_two_dvd_of_isDivisibleSemiBiplane`,
  `Papers.arxiv_2211_14339.two_le_div_sub_choose_two_of_isDivisibleSemiBiplane`,
  `Papers.arxiv_2211_14339.nonempty_collinearityGraph_iso_completeEquipartiteGraph`.
- **Expander mixing and spectral edge-domination bound**:
  `Papers.arxiv_2211_14339.leviGraph_card_gt_one`,
  `Papers.arxiv_2211_14339.bipartite_expander_mixing_recall`,
  `Papers.arxiv_2211_14339.leviGraph_expander_mixing`,
  `Papers.arxiv_2211_14339.secondEigenvalue_leviGraph_nonneg`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_of_sis_secondEigenvalue`,
  `Papers.arxiv_2211_14339.sis_trace_le_secondEigenvalue_sq`,
  `Papers.arxiv_2211_14339.sis_trace_le_secondEigenvalue_linear_false_fano`.
- **Spectrum of divisible semi-biplanes**:
  `Papers.arxiv_2211_14339.two_mul_le_of_isDivisibleSemiBiplane`,
  `Papers.arxiv_2211_14339.two_mul_card_le_sq_of_isDivisibleSemiBiplane`,
  `Papers.arxiv_2211_14339.roots_charpoly_adjMatrix_leviGraph_of_isDivisibleSemiBiplane`,
  `Papers.arxiv_2211_14339.secondEigenvalue_leviGraph_le_sqrt_of_isDivisibleSemiBiplane`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_of_isDivisibleSemiBiplane`.
- **Concrete `[Nontrivial]` witnesses**:
  `Papers.arxiv_2211_14339.ComplSingletonBlock`,
  `Papers.arxiv_2211_14339.instIsDivisibleSemiBiplaneComplSingletonFour`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_complSingletonFour`,
  `Papers.arxiv_2211_14339.not_isSemiBiplane_fanoCyclic`,
  `Papers.arxiv_2211_14339.DisjointUnionPoint`,
  `Papers.arxiv_2211_14339.DisjointUnionBlock`,
  `Papers.arxiv_2211_14339.instIsSymmetricIncidenceTypeDisjointUnionFanoCyclic`,
  `Papers.arxiv_2211_14339.secondEigenvalue_leviGraph_disjointUnion_fanoCyclic`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.14339v1`), Section 6.3
(lines 937–1060):
- Definition of semi-biplane and collinearity graph (`lines 944–962`):
  `IsSemiBiplane`, `isSemiBiplane_iff`, `collinearityGraph`, `collinearityGraph_def`,
  `collinearityGraph_adj_iff`, `collinearityGraph_isRegularOfDegree`,
  `biadjMatrix_mul_transpose_eq_of_isSemiBiplane`.
- Divisible semi-biplanes (`lines 964–973`):
  `nonCollinearRel`, `IsDivisibleSemiBiplane`, `isDivisibleSemiBiplane_iff`,
  `equivalence_nonCollinearRel_iff_isCompleteMultipartite`, `natCard_nonCollinearClass_eq`,
  `one_le_sub_choose_two_of_isSemiBiplane`, `choose_two_add_sub_eq_of_isSemiBiplane`,
  `sub_choose_two_dvd_of_isDivisibleSemiBiplane`,
  `two_le_div_sub_choose_two_of_isDivisibleSemiBiplane`,
  `nonempty_collinearityGraph_iso_completeEquipartiteGraph`.
- `\label{LmExpanderMixing}` (`lines 984–994`): `bipartite_expander_mixing_recall`,
  `leviGraph_expander_mixing`.
- `\label{PropEML}` (`lines 996–1019`): `secondEigenvalue_leviGraph_nonneg`,
  `edgeDominationNumber_ge_of_sis_secondEigenvalue`.
- Remark on second eigenvalue trace bound and disjoint union (`lines 1021–1023`):
  `sis_trace_le_secondEigenvalue_sq`, `sis_trace_le_secondEigenvalue_linear_false_fano`,
  `secondEigenvalue_leviGraph_disjointUnion_fanoCyclic`.
- `\label{LmSpectrumSbp}` (`lines 1026–1043`):
  `roots_charpoly_adjMatrix_leviGraph_of_isDivisibleSemiBiplane`.
- Remark on `d ≤ k / 2` and `v ≤ k^2 / 2` (`lines 1045–1048`):
  `two_mul_le_of_isDivisibleSemiBiplane`, `two_mul_card_le_sq_of_isDivisibleSemiBiplane`.
- `\label{CrlDivisibleSBP}` (`lines 1050–1059`):
  `secondEigenvalue_leviGraph_le_sqrt_of_isDivisibleSemiBiplane`,
  `edgeDominationNumber_ge_of_isDivisibleSemiBiplane`.

## Formalization Notes

- In the remark following Proposition `\label{PropEML}` (`main.tex:1022`, `arXiv:2211.14339v1`),
  the paper writes `vk = \mathrm{Tr}(NN^t) \leq k^2 + (v-1)\lambda_2`, omitting the exponent `2` on
  `\lambda_2`. `Papers.arxiv_2211_14339.sis_trace_le_secondEigenvalue_linear_false_fano`
  refutes the printed linear inequality on the cyclic Fano plane `(ZMod 7, FanoCyclicLine)`
  (`21 > 9 + 6√2`), and `Papers.arxiv_2211_14339.sis_trace_le_secondEigenvalue_sq` proves the
  intended inequality `v * k ≤ k ^ 2 + (v - 1) * λ₂ ^ 2` matching `\lambda_2 = \Omega(\sqrt{k})`.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph
open scoped Matrix Polynomial

/-! ### Section 6.3: Semi-Biplanes and Collinearity Graphs -/

section SemiBiplaneDefs

/-- A **semi-biplane** of order `(v, k)` is a symmetric incidence structure of type `(v, k, 2)`
whose pair-line multiplicities and block-intersection cardinalities all belong to `{0, 2}` and
whose Levi incidence graph `Configuration.leviGraph P L` is connected. -/
class IsSemiBiplane (P L : Type*) [Membership P L] (v k : ℕ) : Prop extends
    Configuration.IsSymmetricIncidenceType P L v k 2 where
  /-- Distinct points lie on either `0` or `2` common blocks. -/
  pairLineCount_zero_or_two :
    ∀ {p₁ p₂ : P}, p₁ ≠ p₂ →
      Configuration.pairLineCount L p₁ p₂ = 0 ∨ Configuration.pairLineCount L p₁ p₂ = 2
  /-- Distinct blocks intersect in either `0` or `2` points. -/
  blockInterCount_zero_or_two :
    ∀ {l₁ l₂ : L}, l₁ ≠ l₂ →
      Configuration.blockInterCount P l₁ l₂ = 0 ∨ Configuration.blockInterCount P l₁ l₂ = 2
  /-- The Levi incidence graph of `(P, L)` is connected. -/
  connected_leviGraph : (Configuration.leviGraph P L).Connected

variable {P L : Type*} [Membership P L] {v k : ℕ}

/-- Explicit characterization of `Papers.arxiv_2211_14339.IsSemiBiplane`. -/
lemma isSemiBiplane_iff :
    IsSemiBiplane P L v k ↔
      Configuration.IsSymmetricIncidenceType P L v k 2 ∧
        (∀ {p₁ p₂ : P}, p₁ ≠ p₂ →
          Configuration.pairLineCount L p₁ p₂ = 0 ∨ Configuration.pairLineCount L p₁ p₂ = 2) ∧
        (∀ {l₁ l₂ : L}, l₁ ≠ l₂ →
          Configuration.blockInterCount P l₁ l₂ = 0 ∨ Configuration.blockInterCount P l₁ l₂ = 2) ∧
        (Configuration.leviGraph P L).Connected :=
  ⟨fun h ↦ ⟨h.toIsSymmetricIncidenceType, h.pairLineCount_zero_or_two,
      h.blockInterCount_zero_or_two, h.connected_leviGraph⟩,
    fun ⟨hs, hp, hb, hc⟩ ↦
      { hs with
        pairLineCount_zero_or_two := hp
        blockInterCount_zero_or_two := hb
        connected_leviGraph := hc }⟩

end SemiBiplaneDefs

section CollinearityGraphDefs

/-- The **collinearity graph** of an incidence structure `(P, L)`: distinct points `p ≠ q` are
adjacent iff some block `l : L` is incident to both `p` and `q`. -/
def collinearityGraph (P L : Type*) [Membership P L] : SimpleGraph P where
  Adj p q := p ≠ q ∧ ∃ l : L, p ∈ l ∧ q ∈ l
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨l, hp, hq⟩ := h.2; ⟨l, hq, hp⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `Papers.arxiv_2211_14339.collinearityGraph`. -/
lemma collinearityGraph_def (P L : Type*) [Membership P L] :
    (collinearityGraph P L).Adj = fun p q ↦ p ≠ q ∧ ∃ l : L, p ∈ l ∧ q ∈ l := rfl

section CollinearityGraphAPI

variable {P L : Type*} [Membership P L]

/-- Two points `p, q` are adjacent in `collinearityGraph P L` iff `p ≠ q` and some line `l : L`
contains both `p` and `q`. -/
@[simp, grind =]
lemma collinearityGraph_adj_iff {p q : P} :
    (collinearityGraph P L).Adj p q ↔ p ≠ q ∧ ∃ l : L, p ∈ l ∧ q ∈ l := Iff.rfl

/-- Decidable adjacency on `collinearityGraph P L` when `P` has decidable equality, `L` is finite,
and point-line incidence is decidable. -/
instance instDecidableRelCollinearityGraphAdj [DecidableEq P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] :
    DecidableRel (collinearityGraph P L).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p ≠ q ∧ ∃ l : L, p ∈ l ∧ q ∈ l))

end CollinearityGraphAPI

end CollinearityGraphDefs

/-! ### Collinearity Graph Degree and Gram Identity -/

section SemiBiplaneCollinearity

private lemma sis_fintypeCard_points {P L : Type*} [Membership P L] [Fintype P] {v k lam : ℕ}
    [IsSymmetricIncidenceType P L v k lam] : Fintype.card P = v := by
  rw [← Nat.card_eq_fintype_card]
  exact IsIncidenceType.card_points (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
    (lam := lam)

private lemma sis_fintypeCard_lines {P L : Type*} [Membership P L] [Fintype L] {v k lam : ℕ}
    [IsSymmetricIncidenceType P L v k lam] : Fintype.card L = v := by
  rw [← Nat.card_eq_fintype_card]
  exact IsIncidenceType.card_lines (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
    (lam := lam)

private lemma sis_card_points_lines_nontrivial {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam] :
    Fintype.card P = v ∧ Fintype.card L = v ∧ Nontrivial P :=
  ⟨sis_fintypeCard_points (P := P) (L := L) (v := v) (k := k) (lam := lam),
    sis_fintypeCard_lines (P := P) (L := L) (v := v) (k := k) (lam := lam),
    IsIncidenceType.nontrivial_points (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
      (lam := lam)⟩

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, mul_comm 2, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]

private lemma card_punctured_line_eq {P L : Type*} [Membership P L]
    {v k : ℕ} [IsSymmetricIncidenceType P L v k 2] (p₀ : P) {l : L} (hl : p₀ ∈ l) :
    Nat.card {q : P // q ∈ l ∧ q ≠ p₀} = k - 1 := by
  classical
  have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := 2)
  have hfin_l : Finite {q : P // q ∈ l} := ht.finite_pointsOn l
  let _ : Fintype {q : P // q ∈ l} := Fintype.ofFinite _
  have he : {q : P // q ∈ l ∧ q ≠ p₀} ≃ {q : {q : P // q ∈ l} // q.1 ≠ p₀} :=
    ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr he, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl fun x : {q : P // q ∈ l} ↦ x.1 = p₀]
  have h1 : Fintype.card {x : {q : P // q ∈ l} // x.1 = p₀} = 1 := by
    convert Fintype.card_subtype_eq (⟨p₀, hl⟩ : {q : P // q ∈ l}) using 2
    simp [Subtype.ext_iff]
  have hpc : Fintype.card {q : P // q ∈ l} = k := by
    rw [← Nat.card_eq_fintype_card, ← pointCount]
    exact ht.pointCount_eq l
  rw [h1, hpc]

private lemma pairLineCount_eq_two_of_collinearAdj {P L : Type*} [Membership P L]
    {v k : ℕ} [IsSemiBiplane P L v k] {p q : P} (hadj : (collinearityGraph P L).Adj p q) :
    pairLineCount L p q = 2 := by
  have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := 2)
  obtain ⟨hne, l₀, hpl, hql⟩ := collinearityGraph_adj_iff.mp hadj
  have hfin_p : Finite {l : L // p ∈ l} := ht.finite_linesThrough p
  have hfin_pq : Finite {l : L // p ∈ l ∧ q ∈ l} :=
    Finite.of_injective (fun l : {l : L // p ∈ l ∧ q ∈ l} ↦ (⟨l.1, l.2.1⟩ : {l : L // p ∈ l}))
      fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _ = _)
  have hpos : 0 < pairLineCount L p q := by
    rw [pairLineCount_def]
    exact @Nat.card_pos _ ⟨⟨l₀, hpl, hql⟩⟩ hfin_pq
  rcases IsSemiBiplane.pairLineCount_zero_or_two (L := L) (v := v) (k := k) hne with h0 | h2
  · omega
  · exact h2

variable {P L : Type*} [Membership P L] {v k : ℕ}

/-- In a finite semi-biplane of order `(v, k)`, every point `p` is collinear with `k.choose 2`
distinct points, so `Papers.arxiv_2211_14339.collinearityGraph P L` is `k.choose 2`-regular. -/
theorem collinearityGraph_isRegularOfDegree [Finite P] [Finite L] [IsSemiBiplane P L v k]
    [(collinearityGraph P L).LocallyFinite] :
    (collinearityGraph P L).IsRegularOfDegree (k.choose 2) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := 2)
  intro p₀
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let N := (collinearityGraph P L).neighborFinset p₀
  have hleft : 2 * N.card = ∑ q ∈ N, pairLineCount L p₀ q := by
    have hfib : ∀ q ∈ N, pairLineCount L p₀ q = 2 := fun q hq ↦
      pairLineCount_eq_two_of_collinearAdj (v := v) (k := k)
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hq)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have he :
      (Σ q : N, {l : L // p₀ ∈ l ∧ q.1 ∈ l}) ≃
        (Σ l : {l : L // p₀ ∈ l}, {q : P // q ∈ l.1 ∧ q ≠ p₀}) :=
    { toFun := fun x ↦ ⟨⟨x.2.1, x.2.2.1⟩,
        ⟨x.1.1, x.2.2.2, ((SimpleGraph.mem_neighborFinset _ _ _).mp x.1.2).1.symm⟩⟩
      invFun := fun y ↦ ⟨⟨y.2.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (collinearityGraph_adj_iff.mpr ⟨y.2.2.2.symm, y.1.1, y.1.2, y.2.2.1⟩)⟩,
        ⟨y.1.1, y.1.2, y.2.2.1⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcongr := Fintype.card_congr he
  rw [Fintype.card_sigma, Fintype.card_sigma] at hcongr
  have hsumL : ∑ q : N, Fintype.card {l : L // p₀ ∈ l ∧ q.1 ∈ l} =
      ∑ q ∈ N, pairLineCount L p₀ q := by
    rw [← Finset.sum_attach (s := N) (f := fun q ↦ pairLineCount L p₀ q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pairLineCount_def, Nat.card_eq_fintype_card]
  have hsumR : ∑ l : {l : L // p₀ ∈ l}, Fintype.card {q : P // q ∈ l.1 ∧ q ≠ p₀} = k * (k - 1) := by
    have hfib : ∀ l : {l : L // p₀ ∈ l}, Fintype.card {q : P // q ∈ l.1 ∧ q ≠ p₀} = k - 1 :=
      fun l ↦ (Nat.card_eq_fintype_card (α := {q : P // q ∈ l.1 ∧ q ≠ p₀})).symm.trans
        (card_punctured_line_eq (v := v) (k := k) p₀ l.2)
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ← lineCount, ht.lineCount_eq p₀]
  have h2 : 2 * N.card = 2 * k.choose 2 := by
    calc 2 * N.card = ∑ q ∈ N, pairLineCount L p₀ q := hleft
      _ = ∑ q : N, Fintype.card {l : L // p₀ ∈ l ∧ q.1 ∈ l} := hsumL.symm
      _ = ∑ l : {l : L // p₀ ∈ l}, Fintype.card {q : P // q ∈ l.1 ∧ q ≠ p₀} := hcongr
      _ = k * (k - 1) := hsumR
      _ = 2 * k.choose 2 := (two_mul_choose_two_nat k).symm
  have hdiv : N.card = k.choose 2 := by omega
  simpa [N] using hdiv

/-- Incidence-matrix Gram identity for a finite semi-biplane of order `(v, k)`: letting
`N = (Configuration.leviGraph P L).biadjMatrix` denote the real `P × L` point-block incidence
matrix and `A = (collinearityGraph P L).adjMatrix ℝ` the adjacency matrix of its collinearity
graph, `N * Nᵀ = k • 1 + 2 • A`. -/
theorem biadjMatrix_mul_transpose_eq_of_isSemiBiplane [DecidableEq P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [IsSemiBiplane P L v k] :
    (Configuration.leviGraph P L).biadjMatrix * (Configuration.leviGraph P L).biadjMatrixᵀ =
      (k : ℝ) • (1 : Matrix P P ℝ) + (2 : ℝ) • (collinearityGraph P L).adjMatrix ℝ := by
  have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := 2)
  ext p₁ p₂
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    SimpleGraph.adjMatrix_apply, smul_eq_mul, smul_eq_mul]
  have hsum :
      ∑ l : L, (leviGraph P L).biadjMatrix p₁ l * (leviGraph P L).biadjMatrixᵀ l p₂ =
        (pairLineCount L p₁ p₂ : ℝ) := by
    have hterm : ∀ l : L,
        (leviGraph P L).biadjMatrix p₁ l * (leviGraph P L).biadjMatrixᵀ l p₂ =
          if p₁ ∈ l ∧ p₂ ∈ l then (1 : ℝ) else 0 := fun l ↦ by
      rw [Matrix.transpose_apply, SimpleGraph.biadjMatrix_apply, SimpleGraph.biadjMatrix_apply]
      by_cases h₁ : p₁ ∈ l <;> by_cases h₂ : p₂ ∈ l <;> simp [h₁, h₂]
    simp_rw [hterm]
    rw [Finset.sum_boole, pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum]
  rcases eq_or_ne p₁ p₂ with rfl | hne
  · simp [pairLineCount_self, ht.lineCount_eq p₁]
  · simp only [Matrix.one_apply_ne hne, mul_zero, zero_add]
    by_cases hadj : (collinearityGraph P L).Adj p₁ p₂
    · simp only [hadj, ↓reduceIte,
        pairLineCount_eq_two_of_collinearAdj (v := v) (k := k) hadj]
      norm_num
    · have h0 : pairLineCount L p₁ p₂ = 0 := by
        rcases IsSemiBiplane.pairLineCount_zero_or_two (L := L) (v := v) (k := k) hne with
            h0 | h2
        · exact h0
        · exfalso
          apply hadj
          have hpos : 0 < pairLineCount L p₁ p₂ := by omega
          rw [pairLineCount_def, Nat.card_pos_iff] at hpos
          obtain ⟨⟨l, hp₁, hp₂⟩⟩ := hpos.1
          exact collinearityGraph_adj_iff.mpr ⟨hne, l, hp₁, hp₂⟩
      simp only [hadj, ↓reduceIte, h0]
      norm_num

end SemiBiplaneCollinearity

/-! ### Section 6.3.1: Divisible Semi-Biplanes -/

section DivisibleSemiBiplanes

/-- Non-collinearity relation on points of `(P, L)`: `p` and `q` are related iff `p = q` or they
are non-adjacent in `Papers.arxiv_2211_14339.collinearityGraph P L`. -/
def nonCollinearRel (P L : Type*) [Membership P L] (p q : P) : Prop :=
  p = q ∨ ¬ (collinearityGraph P L).Adj p q

/-- Definitional unfolding of `Papers.arxiv_2211_14339.nonCollinearRel`. -/
lemma nonCollinearRel_def (P L : Type*) [Membership P L] (p q : P) :
    nonCollinearRel P L p q = (p = q ∨ ¬ (collinearityGraph P L).Adj p q) := rfl

/-- Explicit characterization of `Papers.arxiv_2211_14339.nonCollinearRel`: `p` and `q` are
  related iff
they are non-adjacent in `Papers.arxiv_2211_14339.collinearityGraph P L`. -/
@[simp, grind =]
lemma nonCollinearRel_iff {P L : Type*} [Membership P L] {p q : P} :
    nonCollinearRel P L p q ↔ ¬ (collinearityGraph P L).Adj p q :=
  ⟨fun h hadj ↦ h.elim (fun heq ↦ (collinearityGraph P L).ne_of_adj hadj heq) (· hadj),
    Or.inr⟩

/-- A **divisible semi-biplane** of order `(v, k)` is a semi-biplane of order `(v, k)` whose
non-collinearity relation `Papers.arxiv_2211_14339.nonCollinearRel P L` is an equivalence relation
(equivalently, whose collinearity graph is complete multipartite). -/
class IsDivisibleSemiBiplane (P L : Type*) [Membership P L] (v k : ℕ) : Prop extends
    IsSemiBiplane P L v k where
  /-- Non-collinearity (together with equality) is an equivalence relation on `P`. -/
  equivalence_nonCollinearRel : Equivalence (nonCollinearRel P L)

variable {P L : Type*} [Membership P L] {v k : ℕ}

/-- Explicit characterization of `Papers.arxiv_2211_14339.IsDivisibleSemiBiplane`. -/
lemma isDivisibleSemiBiplane_iff :
    IsDivisibleSemiBiplane P L v k ↔
      IsSemiBiplane P L v k ∧ Equivalence (nonCollinearRel P L) :=
  ⟨fun h ↦ ⟨h.toIsSemiBiplane, h.equivalence_nonCollinearRel⟩,
    fun ⟨hs, he⟩ ↦ { hs with equivalence_nonCollinearRel := he }⟩

/-- `Papers.arxiv_2211_14339.nonCollinearRel P L` is an equivalence relation if and only if
`Papers.arxiv_2211_14339.collinearityGraph P L` is complete multipartite. -/
theorem equivalence_nonCollinearRel_iff_isCompleteMultipartite :
    Equivalence (nonCollinearRel P L) ↔ (collinearityGraph P L).IsCompleteMultipartite := by
  rw [SimpleGraph.isCompleteMultipartite_iff_forall]
  constructor
  · intro heqv u v w huv hvw
    exact nonCollinearRel_iff.mp
      (heqv.trans (nonCollinearRel_iff.mpr huv) (nonCollinearRel_iff.mpr hvw))
  · intro htrans
    refine ⟨fun _ ↦ nonCollinearRel_iff.mpr (SimpleGraph.irrefl _),
      fun {u v} huv ↦ nonCollinearRel_iff.mpr fun hvu ↦
        (nonCollinearRel_iff.mp huv) ((collinearityGraph P L).adj_symm hvu),
      fun {u v w} huv hvw ↦ nonCollinearRel_iff.mpr
        (htrans (nonCollinearRel_iff.mp huv) (nonCollinearRel_iff.mp hvw))⟩

/-- In any finite semi-biplane of order `(v, k)`, every point is non-collinear with `v - k.choose 2`
points (including itself), and in particular `1 ≤ v - k.choose 2`. -/
theorem one_le_sub_choose_two_of_isSemiBiplane [Finite P] [Finite L] [IsSemiBiplane P L v k] :
    1 ≤ v - k.choose 2 := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hP : Fintype.card P = v := sis_fintypeCard_points (P := P) (L := L) (v := v) (k := k)
    (lam := 2)
  have hreg : (collinearityGraph P L).IsRegularOfDegree (k.choose 2) :=
    collinearityGraph_isRegularOfDegree (v := v) (k := k)
  obtain ⟨p₀⟩ := (IsIncidenceType.nontrivial_points (P := P) (L := L)
    (v := v) (b := v) (k := k) (r := k) (lam := 2)).to_nonempty
  have hlt : (collinearityGraph P L).degree p₀ < Fintype.card P :=
    (collinearityGraph P L).degree_lt_card_verts p₀
  rw [hreg p₀, hP] at hlt
  omega

/-- In any finite semi-biplane of order `(v, k)`, `k.choose 2 + (v - k.choose 2) = v`. -/
theorem choose_two_add_sub_eq_of_isSemiBiplane [Finite P] [Finite L] [IsSemiBiplane P L v k] :
    k.choose 2 + (v - k.choose 2) = v := by
  have h1 := one_le_sub_choose_two_of_isSemiBiplane (P := P) (L := L) (v := v) (k := k)
  omega

/-- In a finite divisible semi-biplane of order `(v, k)`, every equivalence class of
`Papers.arxiv_2211_14339.nonCollinearRel P L` has exact cardinality `v - k.choose 2`. -/
theorem natCard_nonCollinearClass_eq [Finite P] [Finite L] [IsDivisibleSemiBiplane P L v k]
    (p : P) :
    Nat.card {q : P // nonCollinearRel P L p q} = v - k.choose 2 := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hP : Fintype.card P = v := sis_fintypeCard_points (P := P) (L := L) (v := v) (k := k)
    (lam := 2)
  have hreg : (collinearityGraph P L).IsRegularOfDegree (k.choose 2) :=
    collinearityGraph_isRegularOfDegree (v := v) (k := k)
  have he : {q : P // ¬ nonCollinearRel P L p q} ≃ (collinearityGraph P L).neighborSet p :=
    ⟨fun q ↦ ⟨q.1, not_not.mp (mt nonCollinearRel_iff.mpr q.2)⟩,
      fun q ↦ ⟨q.1, mt nonCollinearRel_iff.mp (not_not.mpr q.2)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcompl : Fintype.card {q : P // nonCollinearRel P L p q} +
      Fintype.card {q : P // ¬ nonCollinearRel P L p q} = Fintype.card P := by
    rw [Fintype.card_subtype_compl (fun q : P ↦ nonCollinearRel P L p q)]
    have hle : Fintype.card {q : P // nonCollinearRel P L p q} ≤ Fintype.card P :=
      Fintype.card_subtype_le _
    omega
  have hdeg : Fintype.card {q : P // ¬ nonCollinearRel P L p q} = k.choose 2 := by
    rw [Fintype.card_congr he, SimpleGraph.card_neighborSet_eq_degree, hreg p]
  rw [Nat.card_eq_fintype_card]
  omega

/-- In a finite divisible semi-biplane of order `(v, k)`, the class size `d = v - k.choose 2`
divides `v`. -/
theorem sub_choose_two_dvd_of_isDivisibleSemiBiplane [Finite P] [Finite L]
    [IsDivisibleSemiBiplane P L v k] :
    (v - k.choose 2) ∣ v := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  let s : Setoid P :=
    ⟨nonCollinearRel P L, IsDivisibleSemiBiplane.equivalence_nonCollinearRel (v := v) (k := k)⟩
  let Q := Quotient s
  have hcard : Fintype.card P =
      ∑ c : Q, Fintype.card {q : P // s.r c.out q} := by
    have he : P ≃ Σ c : Q, {q : P // s.r c.out q} :=
      ⟨fun x ↦ ⟨⟦x⟧, ⟨x, Quotient.mk_out x⟩⟩,
        fun y ↦ y.2.1,
        fun _ ↦ rfl,
        fun ⟨c, x, hx⟩ ↦ Sigma.subtype_ext (Quotient.mk_eq_iff_out.2 (s.symm hx)) rfl⟩
    rw [Fintype.card_congr he, Fintype.card_sigma]
  have hfib : ∀ c : Q, Fintype.card {q : P // s.r c.out q} = v - k.choose 2 := fun c ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_nonCollinearClass_eq (v := v) (k := k) c.out
  have hP : Fintype.card P = v := sis_fintypeCard_points (P := P) (L := L) (v := v) (k := k)
    (lam := 2)
  rw [hP, Finset.sum_congr rfl fun c _ ↦ hfib c, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hcard
  exact ⟨Fintype.card Q, hcard.trans (mul_comm _ _)⟩

/-- In a finite divisible semi-biplane of order `(v, k)`, there are at least `2` non-collinearity
classes, i.e., `2 ≤ v / (v - k.choose 2)`. -/
theorem two_le_div_sub_choose_two_of_isDivisibleSemiBiplane [Finite P] [Finite L]
    [IsDivisibleSemiBiplane P L v k] :
    2 ≤ v / (v - k.choose 2) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hd : 1 ≤ v - k.choose 2 :=
    one_le_sub_choose_two_of_isSemiBiplane (P := P) (L := L) (v := v) (k := k)
  have hdvd : (v - k.choose 2) ∣ v :=
    sub_choose_two_dvd_of_isDivisibleSemiBiplane (P := P) (L := L) (v := v) (k := k)
  have hmul : v / (v - k.choose 2) * (v - k.choose 2) = v := Nat.div_mul_cancel hdvd
  have hk_ge2 : 2 ≤ k := by
    obtain ⟨p₁, p₂, hne, heq⟩ := IsIncidenceType.exists_pairLineCount_eq
      (P := P) (L := L) (v := v) (b := v) (k := k) (r := k) (lam := 2)
    have hpos : 0 < pairLineCount L p₁ p₂ := by omega
    rw [pairLineCount_def, Nat.card_pos_iff] at hpos
    obtain ⟨⟨l, hp₁, hp₂⟩⟩ := hpos.1
    have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := 2)
    have hpc := ht.pointCount_eq l
    rw [pointCount, Nat.card_eq_fintype_card] at hpc
    have h2 : 2 ≤ Fintype.card {p : P // p ∈ l} :=
      Fintype.one_lt_card_iff.mpr ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, Subtype.coe_ne_coe.mp hne⟩
    omega
  have hch_pos : 1 ≤ k.choose 2 := by
    have h2 := two_mul_choose_two_nat k
    have hmul_pos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hlt : v - k.choose 2 < v := by omega
  by_contra hnot
  have hle1 : v / (v - k.choose 2) ≤ 1 := by omega
  have : v ≤ v - k.choose 2 := by
    calc v = v / (v - k.choose 2) * (v - k.choose 2) := hmul.symm
      _ ≤ 1 * (v - k.choose 2) := Nat.mul_le_mul_right _ hle1
      _ = v - k.choose 2 := one_mul _
  omega

/-- The collinearity graph of any finite divisible semi-biplane of order `(v, k)` is isomorphic to
the complete equipartite graph `SimpleGraph.completeEquipartiteGraph (v / (v - k.choose 2))
(v - k.choose 2)`. -/
theorem nonempty_collinearityGraph_iso_completeEquipartiteGraph [Finite P] [Finite L]
    [IsDivisibleSemiBiplane P L v k] :
    Nonempty
      (collinearityGraph P L ≃g
        SimpleGraph.completeEquipartiteGraph (v / (v - k.choose 2)) (v - k.choose 2)) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  let d := v - k.choose 2
  let m := v / d
  let hcm : (collinearityGraph P L).IsCompleteMultipartite :=
    equivalence_nonCollinearRel_iff_isCompleteMultipartite.mp
      (IsDivisibleSemiBiplane.equivalence_nonCollinearRel (v := v) (k := k))
  let Q := Quotient hcm.setoid
  have hfib : ∀ c : Q, Fintype.card {x : P // hcm.setoid.r c.out x} = d := fun c ↦ by
    have he : {x : P // hcm.setoid.r c.out x} ≃ {x : P // nonCollinearRel P L c.out x} :=
      ⟨fun x ↦ ⟨x.1, nonCollinearRel_iff.mpr x.2⟩,
        fun x ↦ ⟨x.1, nonCollinearRel_iff.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr he, ← Nat.card_eq_fintype_card]
    exact natCard_nonCollinearClass_eq (v := v) (k := k) c.out
  have hP : Fintype.card P = v := sis_fintypeCard_points (P := P) (L := L) (v := v) (k := k)
    (lam := 2)
  have hd_pos : 0 < d := one_le_sub_choose_two_of_isSemiBiplane (P := P) (L := L) (v := v) (k := k)
  have hcardP_eq : Fintype.card P = Fintype.card Q * d := by
    have he : P ≃ Σ c : Q, {x : P // hcm.setoid.r c.out x} :=
      ⟨fun x ↦ ⟨⟦x⟧, ⟨x, Quotient.mk_out x⟩⟩, fun y ↦ y.2.1, fun _ ↦ rfl,
        fun ⟨c, x, hx⟩ ↦ Sigma.subtype_ext (Quotient.mk_eq_iff_out.2 (hcm.setoid.symm hx)) rfl⟩
    rw [Fintype.card_congr he, Fintype.card_sigma,
      Finset.sum_congr rfl fun c _ ↦ hfib c, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcardQ : Fintype.card Q = m := by
    have hmul : Fintype.card Q * d = m * d := by
      rw [← hcardP_eq, hP, Nat.div_mul_cancel
        (sub_choose_two_dvd_of_isDivisibleSemiBiplane (P := P) (L := L) (v := v) (k := k))]
    exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
  let eQ : Q ≃ Fin m := Fintype.equivFinOfCardEq hcardQ
  let ePart : ∀ c : Q, {x : P // hcm.setoid.r c.out x} ≃ Fin d := fun c ↦
    Fintype.equivFinOfCardEq (hfib c)
  let e1 : (Σ c : Q, {x : P // hcm.setoid.r c.out x}) ≃ (Σ _ : Q, Fin d) :=
    Equiv.sigmaCongrRight ePart
  let e2 : (Σ _ : Q, Fin d) ≃ (Σ _ : Fin m, Fin d) :=
    ⟨fun x ↦ ⟨eQ x.1, x.2⟩, fun y ↦ ⟨eQ.symm y.1, y.2⟩,
      fun ⟨c, x⟩ ↦ Sigma.ext (eQ.symm_apply_apply c) (heq_of_eq rfl),
      fun ⟨i, j⟩ ↦ Sigma.ext (eQ.apply_symm_apply i) (heq_of_eq rfl)⟩
  let eEquiv : (Σ c : Q, {x : P // hcm.setoid.r c.out x}) ≃ Fin m × Fin d :=
    (e1.trans e2).trans (Equiv.sigmaEquivProd (Fin m) (Fin d))
  let eIso : completeMultipartiteGraph (fun c : Q ↦ {x : P // hcm.setoid.r c.out x}) ≃g
      SimpleGraph.completeEquipartiteGraph m d :=
    { eEquiv with
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaEquivProd_apply,
          completeEquipartiteGraph_adj, Equiv.coe_fn_mk, eEquiv, e2, e1]
        exact eQ.injective.ne_iff }
  exact ⟨hcm.iso.trans eIso⟩

end DivisibleSemiBiplanes

/-! ### Expander Mixing Lemma and Spectral Edge-Domination Bound -/

section ExpanderMixingAndPropEML

private lemma leviGraph_isRegularOfDegree {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam] :
    (Configuration.leviGraph P L).IsRegularOfDegree k := by
  have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := lam)
  have hsym : IsSymmetricConfig P L k := { ht with }
  exact (Configuration.isRegularOfDegree_leviGraph_iff (P := P) (L := L)).mpr hsym

/-- The Levi incidence graph of any finite symmetric incidence structure has strictly more than
`1` vertex. -/
lemma leviGraph_card_gt_one {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam] :
    1 < Fintype.card (P ⊕ L) := by
  have : Nontrivial P := IsIncidenceType.nontrivial_points (P := P) (L := L)
    (v := v) (b := v) (k := k) (r := k) (lam := lam)
  have hP : 2 ≤ Fintype.card P := Fintype.one_lt_card_iff_nontrivial.mpr this
  rw [Fintype.card_sum]
  omega

/-- **Haemers' Bipartite Expander Mixing Lemma** (Lemma 6.12 / `\label{LmExpanderMixing}`):
for a `k`-regular finite simple graph `G` with nonempty bipartition `(L, R)` and second largest
adjacency eigenvalue `λ₂`, every pair of subsets `S ⊆ L` and `T ⊆ R` satisfies
`(e(S, T) - (k / |R|) * |S| * |T|) ^ 2 ≤ λ₂ ^ 2 * |S| * |T| * (1 - |S| / |L|) * (1 - |T| / |R|)`.
-/
theorem bipartite_expander_mixing_recall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L R S T : Finset V} {k : ℕ}
    (hdisj : Disjoint L R) (hunion : L ∪ R = Finset.univ)
    (hL : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hR : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v)
    (hLne : L.Nonempty) (hRne : R.Nonempty)
    (hreg : G.IsRegularOfDegree k)
    (hS : S ⊆ L) (hT : T ⊆ R) :
    ((G.bipartiteEdgeCount S T : ℝ) -
        (k : ℝ) / (R.card : ℝ) * (S.card : ℝ) * (T.card : ℝ)) ^ 2 ≤
      (G.adjEigenvalues ⟨1,
        (Finset.card_union_of_disjoint hdisj).symm.trans (hunion ▸ Finset.card_univ) ▸
          Nat.add_lt_add_of_le_of_lt hLne.card_pos hRne.card_pos⟩) ^ 2 *
        (S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (L.card : ℝ)) * (1 - (T.card : ℝ) / (R.card : ℝ)) :=
  G.bipartite_expander_mixing hdisj hunion hL hR hLne hRne hreg hS hT

/-- **Haemers' Bipartite Expander Mixing Lemma specialized to `Configuration.leviGraph P L`**:
for any finite symmetric incidence structure `(P, L)` of type `(v, k, lam)`, point subset
`S : Finset P`, and line subset `T : Finset L`,
`(e(S, T) - (k / v) * |S| * |T|) ^ 2 ≤ λ₂ ^ 2 * |S| * |T| * (1 - |S| / v) * (1 - |T| / v)`
where `λ₂` is the second largest adjacency eigenvalue of `Configuration.leviGraph P L`. -/
theorem leviGraph_expander_mixing {P L : Type*} [Membership P L]
    [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam]
    (S : Finset P) (T : Finset L) :
    let G := Configuration.leviGraph P L
    ((((S ×ˢ T).filter fun x ↦ x.1 ∈ x.2).card : ℝ) -
        (k : ℝ) / (v : ℝ) * (S.card : ℝ) * (T.card : ℝ)) ^ 2 ≤
      (G.adjEigenvalues ⟨1, leviGraph_card_gt_one (P := P) (L := L) (v := v) (k := k)
        (lam := lam)⟩) ^ 2 *
        (S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (v : ℝ)) * (1 - (T.card : ℝ) / (v : ℝ)) := by
  obtain ⟨hP, hL, hNontrivP⟩ := sis_card_points_lines_nontrivial (P := P) (L := L) (v := v) (k := k)
    (lam := lam)
  have hNonemptyP : Nonempty P := hNontrivP.to_nonempty
  have hNonemptyL : Nonempty L := Fintype.card_pos_iff.mp (by rw [hL, ← hP]; exact Fintype.card_pos)
  have hmix := SimpleGraph.bipartite_expander_mixing_sum (G := Configuration.leviGraph P L)
    (fun _ _ ↦ Configuration.not_leviGraph_adj_inl_inl)
    (fun _ _ ↦ Configuration.not_leviGraph_adj_inr_inr)
    (leviGraph_isRegularOfDegree (v := v) (k := k) (lam := lam)) S T
  simpa only [Configuration.leviGraph_adj_inl_inr, hP, hL] using hmix

/-- For any finite symmetric incidence structure of type `(v, k, lam)`, the second largest
adjacency eigenvalue `λ₂` of `Configuration.leviGraph P L` is nonnegative. -/
theorem secondEigenvalue_leviGraph_nonneg {P L : Type*} [Membership P L]
    [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam] :
    0 ≤ (Configuration.leviGraph P L).adjEigenvalues
      ⟨1, leviGraph_card_gt_one (P := P) (L := L) (v := v) (k := k) (lam := lam)⟩ := by
  let G := Configuration.leviGraph P L
  obtain ⟨hP, hL, hNontrivP⟩ := sis_card_points_lines_nontrivial (P := P) (L := L) (v := v) (k := k)
    (lam := lam)
  have h2P : 2 ≤ Fintype.card P := Fintype.one_lt_card_iff_nontrivial.mpr hNontrivP
  have h4 : 4 ≤ Fintype.card (P ⊕ L) := by rw [Fintype.card_sum, hP, hL]; omega
  let i₁ : Fin (Fintype.card (P ⊕ L)) := ⟨1, by omega⟩
  have hrev : i₁ ≤ Fin.rev i₁ := by
    change 1 ≤ Fintype.card (P ⊕ L) - (1 + 1)
    omega
  have hanti : G.adjEigenvalues (Fin.rev i₁) ≤ G.adjEigenvalues i₁ := G.adjEigenvalues_antitone hrev
  have hsym := (Configuration.isBipartite_leviGraph P L).adjEigenvalues_rev i₁
  linarith

/-- **Spectral edge-domination lower bound**: for any finite symmetric incidence structure `(P, L)`
of type `(v, k, lam)`, if `λ₂` is the second largest adjacency eigenvalue of
`Configuration.leviGraph P L`, then `k / (λ₂ + k) * v ≤ edgeDominationNumber P L`. -/
theorem edgeDominationNumber_ge_of_sis_secondEigenvalue {P L : Type*} [Membership P L]
    [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam] :
    let lam2 := (Configuration.leviGraph P L).adjEigenvalues
      ⟨1, leviGraph_card_gt_one (P := P) (L := L) (v := v) (k := k) (lam := lam)⟩
    (k : ℝ) / (lam2 + (k : ℝ)) * (v : ℝ) ≤ (edgeDominationNumber P L : ℝ) := by
  intro lam2
  obtain ⟨hP, hL, hNontrivP⟩ := sis_card_points_lines_nontrivial (P := P) (L := L) (v := v) (k := k)
    (lam := lam)
  have hlam_pos : 1 ≤ lam := IsIncidenceType.lam_pos (P := P) (L := L)
    (v := v) (b := v) (k := k) (r := k)
  obtain ⟨p₁, p₂, _, heq⟩ := IsIncidenceType.exists_pairLineCount_eq
    (P := P) (L := L) (v := v) (b := v) (k := k) (r := k) (lam := lam)
  have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := lam)
  have hk_pos_nat : 0 < k := by
    have hpos : 0 < Nat.card {l : L // p₁ ∈ l ∧ p₂ ∈ l} := by rw [← pairLineCount_def, heq]; omega
    obtain ⟨⟨l, hp₁, -⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hlpos : 0 < Nat.card {l : L // p₁ ∈ l} :=
      @Nat.card_pos _ ⟨⟨l, hp₁⟩⟩ inferInstance
    rw [← lineCount, ht.lineCount_eq p₁] at hlpos
    exact hlpos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have h2 : 2 ≤ Fintype.card P := Fintype.one_lt_card_iff_nontrivial.mpr hNontrivP
    exact_mod_cast (by omega : 0 < v)
  have hlam2_nn : 0 ≤ lam2 :=
    secondEigenvalue_leviGraph_nonneg (P := P) (L := L) (v := v) (k := k) (lam := lam)
  have hden_pos : 0 < lam2 + (k : ℝ) := by linarith
  obtain ⟨X, Y, hXY, hXcard, hYcard⟩ := exists_isIncidenceFree_card_eq_sub (P := P) (L := L)
  have hγ_le_v : edgeDominationNumber P L ≤ v := by
    simpa only [hP] using edgeDominationNumber_le_card_points (P := P) (L := L)
  have hX_eq : X.card = v - edgeDominationNumber P L := by rwa [hP] at hXcard
  have hY_eq : Y.card = v - edgeDominationNumber P L := by rwa [hL] at hYcard
  have hX_real : (X.card : ℝ) = (v : ℝ) - (edgeDominationNumber P L : ℝ) := by
    rw [hX_eq, Nat.cast_sub hγ_le_v]
  have hY_real : (Y.card : ℝ) = (v : ℝ) - (edgeDominationNumber P L : ℝ) := by
    rw [hY_eq, Nat.cast_sub hγ_le_v]
  have hmix := leviGraph_expander_mixing (v := v) (k := k) (lam := lam) X Y
  dsimp only at hmix
  have hfilt_empty : (X ×ˢ Y).filter (fun x : P × L ↦ x.1 ∈ x.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    rw [Finset.mem_product] at hx
    exact hXY x.1 hx.1 x.2 hx.2
  rw [hfilt_empty, Finset.card_empty, Nat.cast_zero, zero_sub, neg_sq, hX_real, hY_real] at hmix
  set γ : ℝ := (edgeDominationNumber P L : ℝ)
  have hγ_nn : 0 ≤ γ := Nat.cast_nonneg _
  have hγ_le : γ ≤ (v : ℝ) := by dsimp [γ]; exact_mod_cast hγ_le_v
  have h1_sub : 1 - ((v : ℝ) - γ) / (v : ℝ) = γ / (v : ℝ) := by
    field_simp [hv_pos.ne']
    ring
  rw [h1_sub] at hmix
  have hlhs_sq :
      ((k : ℝ) / (v : ℝ) * ((v : ℝ) - γ) * ((v : ℝ) - γ)) ^ 2 =
        ((k : ℝ) * ((v : ℝ) - γ) ^ 2 / (v : ℝ)) ^ 2 := by ring
  have hrhs_sq :
      lam2 ^ 2 * ((v : ℝ) - γ) * ((v : ℝ) - γ) * (γ / (v : ℝ)) * (γ / (v : ℝ)) =
        (lam2 * ((v : ℝ) - γ) * γ / (v : ℝ)) ^ 2 := by ring
  rw [hlhs_sq, hrhs_sq] at hmix
  have hsqrt : (k : ℝ) * ((v : ℝ) - γ) ^ 2 / (v : ℝ) ≤ lam2 * ((v : ℝ) - γ) * γ / (v : ℝ) := by
    have ha_nn : 0 ≤ (k : ℝ) * ((v : ℝ) - γ) ^ 2 / (v : ℝ) := by positivity
    have hb_nn : 0 ≤ lam2 * ((v : ℝ) - γ) * γ / (v : ℝ) := by
      have : 0 ≤ (v : ℝ) - γ := by linarith
      positivity
    nlinarith [sq_nonneg ((k : ℝ) * ((v : ℝ) - γ) ^ 2 / (v : ℝ) -
      lam2 * ((v : ℝ) - γ) * γ / (v : ℝ))]
  have hcleared : (k : ℝ) * ((v : ℝ) - γ) ^ 2 ≤ lam2 * ((v : ℝ) - γ) * γ := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt hv_pos.le
    rwa [div_mul_cancel₀ _ hv_pos.ne', div_mul_cancel₀ _ hv_pos.ne'] at hmul
  rcases eq_or_lt_of_le hγ_le with hγ_eq | hγ_lt
  · rw [hγ_eq]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith
  · have hvγ_pos : 0 < (v : ℝ) - γ := by linarith
    have hlin : (k : ℝ) * ((v : ℝ) - γ) ≤ lam2 * γ := by
      have hfactor : (k : ℝ) * ((v : ℝ) - γ) ^ 2 = ((k : ℝ) * ((v : ℝ) - γ)) * ((v : ℝ) - γ) := by
        ring
      have hfactor2 : lam2 * ((v : ℝ) - γ) * γ = (lam2 * γ) * ((v : ℝ) - γ) := by ring
      rw [hfactor, hfactor2] at hcleared
      exact le_of_mul_le_mul_right hcleared hvγ_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith

/-- **Second-eigenvalue trace lower bound**: in any finite symmetric incidence structure of type
`(v, k, lam)`, if `λ₂` is the second largest adjacency eigenvalue of `Configuration.leviGraph P L`,
then `v * k ≤ k ^ 2 + (v - 1) * λ₂ ^ 2`. -/
theorem sis_trace_le_secondEigenvalue_sq {P L : Type*} [Membership P L]
    [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {v k lam : ℕ} [IsSymmetricIncidenceType P L v k lam] :
    let lam2 := (Configuration.leviGraph P L).adjEigenvalues
      ⟨1, leviGraph_card_gt_one (P := P) (L := L) (v := v) (k := k) (lam := lam)⟩
    (v : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 + ((v : ℝ) - 1) * lam2 ^ 2 := by
  intro lam2
  let G := Configuration.leviGraph P L
  obtain ⟨hP, hL, hNontrivP⟩ := sis_card_points_lines_nontrivial (P := P) (L := L) (v := v) (k := k)
    (lam := lam)
  have h2P : 2 ≤ Fintype.card P := Fintype.one_lt_card_iff_nontrivial.mpr hNontrivP
  have hNonemptyPL : Nonempty (P ⊕ L) := ⟨Sum.inl hNontrivP.to_nonempty.some⟩
  have hreg : G.IsRegularOfDegree k :=
    leviGraph_isRegularOfDegree (P := P) (L := L) (v := v) (k := k) (lam := lam)
  have hlam0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
    have hnn : ∀ i j : P ⊕ L, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
      simp only [SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
    have hmul1 : G.adjMatrix ℝ *ᵥ (1 : P ⊕ L → ℝ) = (k : ℝ) • (1 : P ⊕ L → ℝ) := by
      ext u
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul,
        SimpleGraph.adjMatrix_apply]
      have hfilt : Finset.univ.filter (G.Adj u) = G.neighborFinset u := by ext w; simp
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj u)]
      have h0 : ∑ w ∈ Finset.univ.filter (fun w ↦ ¬ G.Adj u w),
          (if G.Adj u w then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
      rw [h0, add_zero, hfilt]
      have h1 : ∑ w ∈ G.neighborFinset u, (if G.Adj u w then (1 : ℝ) else 0) =
          (G.degree u : ℝ) := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
        exact Finset.sum_congr rfl fun w hw ↦ by simp [(G.mem_neighborFinset u w).mp hw]
      rw [h1, hreg u]
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, SimpleGraph.adjSpectralRadius_def]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hmul1
  have htr_sq : (G.adjMatrix ℝ ^ 2).trace = 2 * (v : ℝ) * (k : ℝ) := by
    rw [sq, Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply]
    have hsum : ∑ u : P ⊕ L, ∑ w : P ⊕ L, G.adjMatrix ℝ u w * G.adjMatrix ℝ w u =
        ∑ u : P ⊕ L, (G.degree u : ℝ) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj u)]
      have h0 : ∑ w ∈ Finset.univ.filter (fun w ↦ ¬ G.Adj u w),
          G.adjMatrix ℝ u w * G.adjMatrix ℝ w u = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
      rw [h0, add_zero]
      have hfilt : Finset.univ.filter (G.Adj u) = G.neighborFinset u := by ext w; simp
      rw [hfilt]
      exact Finset.sum_congr rfl fun w hw ↦ by
        have hadj := (G.mem_neighborFinset u w).mp hw
        simp [hadj, hadj.symm]
    change ∑ u : P ⊕ L, ∑ w : P ⊕ L, G.adjMatrix ℝ u w * G.adjMatrix ℝ w u = 2 * (v : ℝ) * (k : ℝ)
    rw [hsum]
    simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_sum, hP, hL,
      nsmul_eq_mul]
    push_cast
    ring
  have hspec_tr :
      (G.adjMatrix ℝ ^ 2).trace = ∑ i : Fin (Fintype.card (P ⊕ L)), (G.adjEigenvalues i) ^ 2 := by
    have hpow := G.isHermitian_adjMatrix_real.trace_pow_eq_sum_eigenvalues_pow 2
    rw [hpow]
    simp only [RCLike.ofReal_real_eq_id, id_eq, SimpleGraph.adjEigenvalues_def,
      Matrix.IsHermitian.eigenvalues]
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (P ⊕ L)))).symm
      _ _ fun _ ↦ rfl
  have hcardPL : Fintype.card (P ⊕ L) = 2 * v := by rw [Fintype.card_sum, hP, hL]; ring
  let i₀ : Fin (Fintype.card (P ⊕ L)) := ⟨0, Fintype.card_pos⟩
  let ilast : Fin (Fintype.card (P ⊕ L)) := Fin.rev i₀
  have hi₀_ne_ilast : ilast ≠ i₀ := by
    intro heq
    have hval : (Fin.rev i₀).1 = i₀.1 := congrArg Fin.val heq
    simp only [i₀, Fin.val_rev] at hval
    omega
  have hbip : G.IsBipartite := Configuration.isBipartite_leviGraph P L
  have hilast_val : G.adjEigenvalues ilast = -(k : ℝ) := by
    simpa [ilast, i₀] using (hbip.adjEigenvalues_rev i₀).trans (congrArg Neg.neg hlam0)
  have hmid_le : ∀ i ∈ (Finset.univ.erase i₀).erase ilast, (G.adjEigenvalues i) ^ 2 ≤ lam2 ^ 2 := by
    intro i hi
    have hi_ne_last : i ≠ ilast := (Finset.mem_erase.mp hi).1
    have hi_ne_zero : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi1 : (⟨1, leviGraph_card_gt_one (P := P) (L := L) (v := v) (k := k) (lam := lam)⟩ :
        Fin (Fintype.card (P ⊕ L))) ≤ i :=
      Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi_ne_zero)
    have hrev_ne : Fin.rev i ≠ i₀ := fun h ↦
      hi_ne_last (by simpa [ilast] using congrArg Fin.rev h)
    have hrev1 : (⟨1, leviGraph_card_gt_one (P := P) (L := L) (v := v) (k := k) (lam := lam)⟩ :
        Fin (Fintype.card (P ⊕ L))) ≤ Fin.rev i :=
      Nat.pos_of_ne_zero (Fin.val_ne_of_ne hrev_ne)
    have hupper : G.adjEigenvalues i ≤ lam2 := G.adjEigenvalues_antitone hi1
    have hlower : -lam2 ≤ G.adjEigenvalues i := by
      have hle : G.adjEigenvalues (Fin.rev i) ≤ lam2 := G.adjEigenvalues_antitone hrev1
      rw [hbip.adjEigenvalues_rev i] at hle
      linarith
    have habs : |G.adjEigenvalues i| ≤ lam2 := abs_le.mpr ⟨hlower, hupper⟩
    nlinarith [sq_abs (G.adjEigenvalues i), abs_nonneg (G.adjEigenvalues i)]
  have hsum_split :
      ∑ i : Fin (Fintype.card (P ⊕ L)), (G.adjEigenvalues i) ^ 2 =
        (G.adjEigenvalues i₀) ^ 2 + (G.adjEigenvalues ilast) ^ 2 +
          ∑ i ∈ (Finset.univ.erase i₀).erase ilast, (G.adjEigenvalues i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀_ne_ilast, Finset.mem_univ ilast⟩)]
    ring
  have hcard_mid : ((Finset.univ.erase i₀).erase ilast).card = 2 * v - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀_ne_ilast, Finset.mem_univ ilast⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcardPL]
    simp only [Fintype.card_fin]
    omega
  have hsum_le :
      ∑ i ∈ (Finset.univ.erase i₀).erase ilast, (G.adjEigenvalues i) ^ 2 ≤
        ((2 * v - 2 : ℕ) : ℝ) * lam2 ^ 2 := by
    calc ∑ i ∈ (Finset.univ.erase i₀).erase ilast, (G.adjEigenvalues i) ^ 2
        ≤ ∑ _i ∈ (Finset.univ.erase i₀).erase ilast, lam2 ^ 2 := Finset.sum_le_sum hmid_le
      _ = ((Finset.univ.erase i₀).erase ilast).card * lam2 ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 * v - 2 : ℕ) : ℝ) * lam2 ^ 2 := by rw [hcard_mid]
  have h2v_cast : ((2 * v - 2 : ℕ) : ℝ) = 2 * ((v : ℝ) - 1) := by
    have hv1 : 1 ≤ v := by omega
    rw [show 2 * v - 2 = 2 * (v - 1) by omega, Nat.cast_mul, Nat.cast_sub hv1]
    norm_num
  rw [htr_sq, hsum_split, hlam0, hilast_val] at hspec_tr
  rw [h2v_cast] at hsum_le
  linarith

/-- On the cyclic Fano plane `(ZMod 7, FanoCyclicLine)` (`IsSymmetricIncidenceType` of type
`(7, 3, 1)`), the second largest adjacency eigenvalue `λ₂` of
`Configuration.leviGraph (ZMod 7) FanoCyclicLine` satisfies `λ₂ ≤ √2`, so the linear inequality
`v * k ≤ k ^ 2 + (v - 1) * λ₂` fails (`21 > 9 + 6 * √2`). -/
theorem sis_trace_le_secondEigenvalue_linear_false_fano :
    let lam2 := (Configuration.leviGraph (ZMod 7) FanoCyclicLine).adjEigenvalues
      ⟨1, leviGraph_card_gt_one (P := ZMod 7) (L := FanoCyclicLine) (v := 7) (k := 3) (lam := 1)⟩
    ¬ ((7 : ℝ) * (3 : ℝ) ≤ (3 : ℝ) ^ 2 + ((7 : ℝ) - 1) * lam2) := by
  intro lam2
  let G := Configuration.leviGraph (ZMod 7) FanoCyclicLine
  let K : SimpleGraph (ZMod 7) := ⊤
  have hgram : G.biadjMatrix * G.biadjMatrixᵀ =
      (3 : ℝ) • (1 : Matrix (ZMod 7) (ZMod 7) ℝ) + (1 : ℝ) • K.adjMatrix ℝ := by
    ext p₁ p₂
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      SimpleGraph.adjMatrix_apply, smul_eq_mul, smul_eq_mul]
    have hsum :
        ∑ l : FanoCyclicLine, G.biadjMatrix p₁ l * G.biadjMatrixᵀ l p₂ =
          (pairLineCount FanoCyclicLine p₁ p₂ : ℝ) := by
      have hterm : ∀ l : FanoCyclicLine,
          G.biadjMatrix p₁ l * G.biadjMatrixᵀ l p₂ =
            if p₁ ∈ l ∧ p₂ ∈ l then (1 : ℝ) else 0 := fun l ↦ by
        rw [Matrix.transpose_apply, SimpleGraph.biadjMatrix_apply, SimpleGraph.biadjMatrix_apply]
        by_cases h₁ : p₁ ∈ l <;> by_cases h₂ : p₂ ∈ l <;> simp [G, h₁, h₂]
      simp_rw [hterm]
      rw [Finset.sum_boole, pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hsum]
    rcases eq_or_ne p₁ p₂ with rfl | hne
    · have hdeg := (IsIncidenceType.isTactical (P := ZMod 7) (L := FanoCyclicLine)
        (v := 7) (b := 7) (k := 3) (r := 3) (lam := 1)).lineCount_eq p₁
      simp [K, pairLineCount_self, hdeg]
    · have hpair : pairLineCount FanoCyclicLine p₁ p₂ = 1 :=
        IsPairwiseBalanced.pairLineCount_eq (P := ZMod 7) (L := FanoCyclicLine) (m := 1) hne
      simp [K, Matrix.one_apply_ne hne, hne, hpair]
  let e7 : ZMod 7 ≃ Fin 7 := Fintype.equivFinOfCardEq (ZMod.card 7)
  let eqv : ZMod 7 ≃ Fin 7 × Fin 1 :=
    ⟨fun x ↦ (e7 x, 0), fun y ↦ e7.symm y.1,
      fun x ↦ by simp, fun ⟨i, j⟩ ↦ Prod.ext (by simp) (Subsingleton.elim 0 j)⟩
  let eTop : K ≃g SimpleGraph.completeEquipartiteGraph 7 1 :=
    { eqv with
      map_rel_iff' := fun {x y} ↦ by simp [K, eqv, e7.injective.ne_iff] }
  have hcharK : (K.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 6) * (Polynomial.X + Polynomial.C 1) ^ 6 := by
    rw [eTop.charpoly_adjMatrix_eq ℝ]
    simpa using SimpleGraph.charpoly_adjMatrix_completeEquipartiteGraph (r := 7) (n := 1)
      (by decide) (by decide)
  have hrootsK : (K.adjMatrix ℝ).charpoly.roots = {6} + Multiset.replicate 6 (-1) := by
    rw [hcharK]
    have hp1 : (Polynomial.X - Polynomial.C (6 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hp2 : (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 6 ≠ 0 :=
      ((Polynomial.monic_X_add_C _).pow 6).ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero hp1 hp2), Polynomial.roots_X_sub_C,
      show Polynomial.X + Polynomial.C (1 : ℝ) = Polynomial.X - Polynomial.C (-1 : ℝ) by
        rw [map_neg, sub_neg_eq_add],
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  have hrootsNN : (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots =
      {(9 : ℝ)} + Multiset.replicate 6 (2 : ℝ) := by
    rw [hgram, Matrix.roots_charpoly_smul_one_add_smul K.isHermitian_adjMatrix_real 3 1, hrootsK,
      Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate]
    norm_num
  have hbip := SimpleGraph.roots_charpoly_adjMatrix_eq_biadjMatrix_of_card_eq G
    (fun _ _ ↦ Configuration.not_leviGraph_adj_inl_inl)
    (fun _ _ ↦ Configuration.not_leviGraph_adj_inr_inr) (by simp)
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcons : (G.adjMatrix ℝ).charpoly.roots =
      (3 : ℝ) ::ₘ ({-(3 : ℝ)} + Multiset.replicate 6 (Real.sqrt 2) +
        Multiset.replicate 6 (-Real.sqrt 2)) := by
    rw [hbip, hrootsNN]
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate, hsqrt9,
      ← Multiset.singleton_add]
    abel
  have hlam2_le : lam2 ≤ Real.sqrt 2 := by
    refine G.adjEigenvalues_one_le_of_roots_charpoly_eq_cons
      (leviGraph_card_gt_one (P := ZMod 7) (L := FanoCyclicLine) (v := 7) (k := 3) (lam := 1))
      hcons fun x hx ↦ ?_
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hx
    rcases hx with ((rfl | ⟨-, rfl⟩) | ⟨-, rfl⟩)
    · linarith
    · exact le_rfl
    · linarith
  have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  intro hle
  linarith

end ExpanderMixingAndPropEML

/-! ### Spectrum of Divisible Semi-Biplanes (`\label{LmSpectrumSbp}` & `\label{CrlDivisibleSBP}`) -/

section DivisibleSemiBiplaneSpectrum

variable {P L : Type*} [Membership P L] {v k : ℕ}

private lemma biadjMatrix_charpoly_roots_of_isDivisibleSemiBiplane [Fintype P] [DecidableEq P]
    [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [IsDivisibleSemiBiplane P L v k] :
    let G := Configuration.leviGraph P L
    let d := v - k.choose 2
    let m := v / d
    (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots =
      {(k : ℝ) ^ 2} + Multiset.replicate (m * (d - 1)) (k : ℝ) +
        Multiset.replicate (m - 1) ((k : ℝ) - 2 * (d : ℝ)) := by
  intro G d m
  have hgram := biadjMatrix_mul_transpose_eq_of_isSemiBiplane (P := P) (L := L) (v := v) (k := k)
  obtain ⟨e⟩ := nonempty_collinearityGraph_iso_completeEquipartiteGraph
    (P := P) (L := L) (v := v) (k := k)
  let A : Matrix P P ℝ := (collinearityGraph P L).adjMatrix ℝ
  have hA_herm : A.IsHermitian := (collinearityGraph P L).isHermitian_adjMatrix_real
  have hroots_eq : (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots =
      A.charpoly.roots.map (fun x ↦ (k : ℝ) + (2 : ℝ) * x) := by
    rw [hgram]
    exact Matrix.roots_charpoly_smul_one_add_smul hA_herm (k : ℝ) (2 : ℝ)
  have hm2 : 2 ≤ m :=
    two_le_div_sub_choose_two_of_isDivisibleSemiBiplane (P := P) (L := L) (v := v) (k := k)
  have hd1 : 1 ≤ d :=
    one_le_sub_choose_two_of_isSemiBiplane (P := P) (L := L) (v := v) (k := k)
  have hdvd : d ∣ v :=
    sub_choose_two_dvd_of_isDivisibleSemiBiplane (P := P) (L := L) (v := v) (k := k)
  have hmd_eq : m * d = v := Nat.div_mul_cancel hdvd
  have hcharA : A.charpoly =
      (Polynomial.X - Polynomial.C (((m - 1 : ℕ) : ℝ) * (d : ℝ))) *
        (Polynomial.X + Polynomial.C (d : ℝ)) ^ (m - 1) *
        Polynomial.X ^ (m * d - m) := by
    rw [e.charpoly_adjMatrix_eq ℝ]
    exact SimpleGraph.charpoly_adjMatrix_completeEquipartiteGraph (r := m) (n := d) (by omega) hd1
  have hmul_sub : m * d - m = m * (d - 1) := by
    rw [← Nat.mul_sub_one m d]
  have hrootsA : A.charpoly.roots =
      {((m - 1 : ℕ) : ℝ) * (d : ℝ)} + Multiset.replicate (m - 1) (-(d : ℝ)) +
        Multiset.replicate (m * (d - 1)) 0 := by
    rw [hcharA]
    have hp1 : Polynomial.X - Polynomial.C (((m - 1 : ℕ) : ℝ) * (d : ℝ)) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have hp2 : (Polynomial.X + Polynomial.C (d : ℝ)) ^ (m - 1) ≠ 0 :=
      ((Polynomial.monic_X_add_C _).pow (m - 1)).ne_zero
    have hp3 : (Polynomial.X : ℝ[X]) ^ (m * d - m) ≠ 0 := (Polynomial.monic_X_pow _).ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp1 hp2) hp3),
      Polynomial.roots_mul (mul_ne_zero hp1 hp2), Polynomial.roots_X_sub_C,
      show Polynomial.X + Polynomial.C (d : ℝ) = Polynomial.X - Polynomial.C (-(d : ℝ)) by
        rw [map_neg, sub_neg_eq_add],
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Polynomial.roots_X_pow, Multiset.nsmul_singleton, hmul_sub]
  have htop_val : (k : ℝ) + 2 * (((m - 1 : ℕ) : ℝ) * (d : ℝ)) = (k : ℝ) ^ 2 := by
    have hch : k.choose 2 + d = v :=
      choose_two_add_sub_eq_of_isSemiBiplane (P := P) (L := L) (v := v) (k := k)
    have hmd_nat : (m - 1) * d = k.choose 2 := by
      have : (m - 1) * d + d = m * d := by rw [Nat.sub_mul, one_mul]; omega
      omega
    have h2 : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two_nat k
    have hk1 : 1 ≤ k := by
      have : 0 < k.choose 2 := by
        have hch_ne : k.choose 2 ≠ 0 := by
          intro h0
          rw [h0, zero_add] at hch
          have hm1 : 2 * d ≤ m * d := Nat.mul_le_mul_right d hm2
          omega
        omega
      by_contra hk0
      have hk_le : k = 0 := by omega
      subst hk_le
      simp at this
    have h2' : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hcast : ((2 * k.choose 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast [Nat.cast_sub hk1] at hcast
      exact hcast
    have hmd_real : ((m - 1 : ℕ) : ℝ) * (d : ℝ) = (k.choose 2 : ℝ) := by exact_mod_cast hmd_nat
    rw [hmd_real, h2']
    ring
  rw [hroots_eq, hrootsA, Multiset.map_add, Multiset.map_add, Multiset.map_singleton,
    Multiset.map_replicate, Multiset.map_replicate, htop_val]
  have hmid : (k : ℝ) + 2 * (0 : ℝ) = (k : ℝ) := by ring
  have hbot : (k : ℝ) + 2 * (-(d : ℝ)) = (k : ℝ) - 2 * (d : ℝ) := by ring
  rw [hmid, hbot, add_assoc, add_comm (Multiset.replicate (m - 1) ((k : ℝ) - 2 * (d : ℝ))),
    ← add_assoc]

/-- **Divisibility class size bound**: in any finite divisible semi-biplane of order `(v, k)`,
the class size `d = v - k.choose 2` satisfies `2 * d ≤ k`. -/
theorem two_mul_le_of_isDivisibleSemiBiplane [Finite P] [Finite L]
    [IsDivisibleSemiBiplane P L v k] :
    2 * (v - k.choose 2) ≤ k := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  let G := Configuration.leviGraph P L
  let d := v - k.choose 2
  let m := v / d
  have hm2 : 2 ≤ m :=
    two_le_div_sub_choose_two_of_isDivisibleSemiBiplane (P := P) (L := L) (v := v) (k := k)
  have hroots := biadjMatrix_charpoly_roots_of_isDivisibleSemiBiplane
    (P := P) (L := L) (v := v) (k := k)
  have hm_sub : m - 1 ≠ 0 := by omega
  have hmem : (k : ℝ) - 2 * (d : ℝ) ∈ (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots := by
    rw [hroots]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hm_sub, rfl⟩))
  let hNN := Matrix.isHermitian_mul_transpose_self G.biadjMatrix
  have hspec := hNN.roots_charpoly_eq_eigenvalues
  rw [hspec, Multiset.mem_map] at hmem
  obtain ⟨p, -, hp⟩ := hmem
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hp
  have hnn : 0 ≤ hNN.eigenvalues p := Matrix.eigenvalues_mul_transpose_self_nonneg G.biadjMatrix p
  have hreal : (2 : ℝ) * (d : ℝ) ≤ (k : ℝ) := by linarith
  exact_mod_cast hreal

/-- **Point-count upper bound for divisible semi-biplanes**: in any finite divisible semi-biplane
of order `(v, k)`, `2 * v ≤ k ^ 2`. -/
theorem two_mul_card_le_sq_of_isDivisibleSemiBiplane [Finite P] [Finite L]
    [IsDivisibleSemiBiplane P L v k] :
    2 * v ≤ k ^ 2 := by
  have hch : k.choose 2 + (v - k.choose 2) = v :=
    choose_two_add_sub_eq_of_isSemiBiplane (P := P) (L := L) (v := v) (k := k)
  have hd : 2 * (v - k.choose 2) ≤ k :=
    two_mul_le_of_isDivisibleSemiBiplane (P := P) (L := L) (v := v) (k := k)
  have h2c : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two_nat k
  have hk_sq : k * (k - 1) + k = k ^ 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc k * (k - 1) + k = k * (k - 1 + 1) := by ring
        _ = k * k := by rw [Nat.sub_add_cancel hk]
        _ = k ^ 2 := by ring
  omega

/-- **Spectrum of divisible semi-biplanes**: for a finite divisible semi-biplane of order `(v, k)`
with `d = v - k.choose 2` and `m = v / d`, the root multiset of
`((Configuration.leviGraph P L).adjMatrix ℝ).charpoly` is
`{k, -k}` plus `m * (d - 1)` copies each of `±√k` plus `m - 1` copies each of `±√(k - 2 * d)`. -/
theorem roots_charpoly_adjMatrix_leviGraph_of_isDivisibleSemiBiplane
    [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [IsDivisibleSemiBiplane P L v k] :
    let d := v - k.choose 2
    let m := v / d
    ((Configuration.leviGraph P L).adjMatrix ℝ).charpoly.roots =
      {(k : ℝ), -(k : ℝ)} +
        Multiset.replicate (m * (d - 1)) (Real.sqrt (k : ℝ)) +
        Multiset.replicate (m * (d - 1)) (-Real.sqrt (k : ℝ)) +
        Multiset.replicate (m - 1) (Real.sqrt ((k : ℝ) - 2 * (d : ℝ))) +
        Multiset.replicate (m - 1) (-Real.sqrt ((k : ℝ) - 2 * (d : ℝ))) := by
  intro d m
  obtain ⟨hP, hL, -⟩ := sis_card_points_lines_nontrivial (P := P) (L := L) (v := v) (k := k)
    (lam := 2)
  have hbip := SimpleGraph.roots_charpoly_adjMatrix_eq_biadjMatrix_of_card_eq
    (Configuration.leviGraph P L)
    (fun _ _ ↦ Configuration.not_leviGraph_adj_inl_inl)
    (fun _ _ ↦ Configuration.not_leviGraph_adj_inr_inr)
    (hP.trans hL.symm)
  have hgram := biadjMatrix_charpoly_roots_of_isDivisibleSemiBiplane
    (P := P) (L := L) (v := v) (k := k)
  rw [hbip, hgram]
  have hsqrt_sq : Real.sqrt ((k : ℝ) ^ 2) = (k : ℝ) := Real.sqrt_sq (Nat.cast_nonneg k)
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate, hsqrt_sq]
  have hpair : ({(k : ℝ), -(k : ℝ)} : Multiset ℝ) = {(k : ℝ)} + {-(k : ℝ)} := by
    ext x
    simp [Multiset.count_cons]
  rw [hpair]
  abel

/-- In a finite divisible semi-biplane of order `(v, k)`, the second largest adjacency eigenvalue
`λ₂` of `Configuration.leviGraph P L` satisfies `λ₂ ≤ √k`. -/
theorem secondEigenvalue_leviGraph_le_sqrt_of_isDivisibleSemiBiplane
    [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [IsDivisibleSemiBiplane P L v k] :
    (Configuration.leviGraph P L).adjEigenvalues
      ⟨1, leviGraph_card_gt_one (P := P) (L := L) (v := v) (k := k) (lam := 2)⟩ ≤
        Real.sqrt (k : ℝ) := by
  let G := Configuration.leviGraph P L
  let d := v - k.choose 2
  let m := v / d
  have hroots := roots_charpoly_adjMatrix_leviGraph_of_isDivisibleSemiBiplane
    (P := P) (L := L) (v := v) (k := k)
  dsimp only at hroots
  have hcons : (G.adjMatrix ℝ).charpoly.roots =
      (k : ℝ) ::ₘ ({-(k : ℝ)} +
        Multiset.replicate (m * (d - 1)) (Real.sqrt (k : ℝ)) +
        Multiset.replicate (m * (d - 1)) (-Real.sqrt (k : ℝ)) +
        Multiset.replicate (m - 1) (Real.sqrt ((k : ℝ) - 2 * (d : ℝ))) +
        Multiset.replicate (m - 1) (-Real.sqrt ((k : ℝ) - 2 * (d : ℝ)))) := by
    change (G.adjMatrix ℝ).charpoly.roots = _ at hroots
    rw [hroots]
    have hpair : ({(k : ℝ), -(k : ℝ)} : Multiset ℝ) = {(k : ℝ)} + {-(k : ℝ)} := by
      ext x
      simp [Multiset.count_cons]
    rw [hpair]
    simp only [Multiset.singleton_add, Multiset.cons_add]
    rfl
  refine G.adjEigenvalues_one_le_of_roots_charpoly_eq_cons
    (leviGraph_card_gt_one (P := P) (L := L) (v := v) (k := k) (lam := 2)) hcons ?_
  intro x hx
  have hsqrt_k_nn : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hsqrt_kd_nn : 0 ≤ Real.sqrt ((k : ℝ) - 2 * (d : ℝ)) := Real.sqrt_nonneg _
  simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hx
  rcases hx with (((rfl | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · linarith [Nat.cast_nonneg (α := ℝ) k]
  · exact le_rfl
  · linarith
  · exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d])
  · linarith

/-- **Edge-domination lower bound for divisible semi-biplanes**:
in any finite divisible semi-biplane of order `(v, k)`,
`v - v / (√k + 1) ≤ edgeDominationNumber P L`. -/
theorem edgeDominationNumber_ge_of_isDivisibleSemiBiplane [Finite P] [Finite L]
    [IsDivisibleSemiBiplane P L v k] :
    (v : ℝ) - (v : ℝ) / (Real.sqrt (k : ℝ) + 1) ≤ (edgeDominationNumber P L : ℝ) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hprop := edgeDominationNumber_ge_of_sis_secondEigenvalue
    (P := P) (L := L) (v := v) (k := k) (lam := 2)
  dsimp only at hprop
  have hle := secondEigenvalue_leviGraph_le_sqrt_of_isDivisibleSemiBiplane
    (P := P) (L := L) (v := v) (k := k)
  set lam2 := (Configuration.leviGraph P L).adjEigenvalues
    ⟨1, leviGraph_card_gt_one (P := P) (L := L) (v := v) (k := k) (lam := 2)⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have h2 : 2 ≤ 2 * (v - k.choose 2) := by
      have h1 := one_le_sub_choose_two_of_isSemiBiplane (P := P) (L := L) (v := v) (k := k)
      omega
    have h2k : 2 * (v - k.choose 2) ≤ k :=
      two_mul_le_of_isDivisibleSemiBiplane (P := P) (L := L) (v := v) (k := k)
    exact_mod_cast (by omega : 0 < k)
  have hlam2_nn : 0 ≤ lam2 :=
    secondEigenvalue_leviGraph_nonneg (P := P) (L := L) (v := v) (k := k) (lam := 2)
  have hden1_pos : 0 < lam2 + (k : ℝ) := by linarith
  have hden2_pos : 0 < Real.sqrt (k : ℝ) + (k : ℝ) := by
    have := Real.sqrt_nonneg (k : ℝ)
    linarith
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg _
  have hstep1 : (k : ℝ) / (Real.sqrt (k : ℝ) + (k : ℝ)) * (v : ℝ) ≤
      (k : ℝ) / (lam2 + (k : ℝ)) * (v : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hv_nn
    exact div_le_div_of_nonneg_left hk_pos.le hden1_pos (by linarith)
  have hid : (k : ℝ) / (Real.sqrt (k : ℝ) + (k : ℝ)) * (v : ℝ) =
      (v : ℝ) - (v : ℝ) / (Real.sqrt (k : ℝ) + 1) := by
    have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hfact : Real.sqrt (k : ℝ) + (k : ℝ) = Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) + 1) := by
      nlinarith
    have hden3 : Real.sqrt (k : ℝ) + 1 ≠ 0 := by linarith
    rw [hfact]
    field_simp [hsqrt_pos.ne', hden3]
    nlinarith
  exact hid ▸ (hstep1.trans hprop)

end DivisibleSemiBiplaneSpectrum

/-! ### Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Blocks of the `(4, 3, 2)`-design (equivalently, the divisible semi-biplane `sbp(4, 3)` with
`d = 1` and `m = 4`): complements of singletons in `Fin 4`. -/
structure ComplSingletonBlock (n : ℕ) where
  /-- The omitted point in `Fin n`. -/
  omitted : Fin n
  deriving DecidableEq

/-- `Fintype` instance for `Papers.arxiv_2211_14339.ComplSingletonBlock n`. -/
instance instFintypeComplSingletonBlock (n : ℕ) : Fintype (ComplSingletonBlock n) :=
  Fintype.ofEquiv (Fin n) ⟨ComplSingletonBlock.mk, ComplSingletonBlock.omitted,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Incidence on `(Fin n, ComplSingletonBlock n)`: `p ∈ b` iff `p ≠ b.omitted`. -/
instance instMembershipComplSingletonBlock (n : ℕ) :
    Membership (Fin n) (ComplSingletonBlock n) :=
  ⟨fun b p ↦ p ≠ b.omitted⟩

/-- Decidable incidence for `Papers.arxiv_2211_14339.ComplSingletonBlock n`. -/
instance instDecidableMemComplSingletonBlock (n : ℕ) (p : Fin n) (b : ComplSingletonBlock n) :
    Decidable (p ∈ b) :=
  inferInstanceAs (Decidable (p ≠ b.omitted))

/-- `(Fin 4, ComplSingletonBlock 4)` is a divisible semi-biplane of order `(4, 3)` (`d = 1, m = 4`),
whose collinearity graph is `K₄`. -/
instance instIsDivisibleSemiBiplaneComplSingletonFour :
    IsDivisibleSemiBiplane (Fin 4) (ComplSingletonBlock 4) 4 3 where
  card_points := by simp
  card_lines := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr
      (⟨ComplSingletonBlock.omitted, ComplSingletonBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        ComplSingletonBlock 4 ≃ Fin 4), Fintype.card_fin]
  isTactical :=
    { lineCount_eq := fun p ↦ by
        rw [lineCount, Nat.card_eq_fintype_card]
        change Fintype.card {b : ComplSingletonBlock 4 // p ≠ b.omitted} = 3
        let e : {b : ComplSingletonBlock 4 // p ≠ b.omitted} ≃ {q : Fin 4 // q ≠ p} :=
          ⟨fun b ↦ ⟨b.1.omitted, b.2.symm⟩, fun q ↦ ⟨⟨q.1⟩, q.2.symm⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Fintype.card_congr e, Fintype.card_subtype_compl (fun q : Fin 4 ↦ q = p),
          Fintype.card_subtype_eq p, Fintype.card_fin]
      pointCount_eq := fun b ↦ by
        rw [pointCount, Nat.card_eq_fintype_card]
        change Fintype.card {p : Fin 4 // p ≠ b.omitted} = 3
        rw [Fintype.card_subtype_compl (fun p : Fin 4 ↦ p = b.omitted),
          Fintype.card_subtype_eq b.omitted, Fintype.card_fin] }
  lam_pos := by decide
  pairLineCount_le {p₁ p₂} hne := by
    rw [pairLineCount_def, Nat.card_eq_fintype_card]
    change Fintype.card {b : ComplSingletonBlock 4 // p₁ ≠ b.omitted ∧ p₂ ≠ b.omitted} ≤ 2
    exact (by decide : ∀ x y : Fin 4, x ≠ y →
      Fintype.card {b : ComplSingletonBlock 4 // x ≠ b.omitted ∧ y ≠ b.omitted} ≤ 2) p₁ p₂ hne
  exists_pairLineCount_eq := ⟨0, 1, by decide, by
    rw [pairLineCount_def, Nat.card_eq_fintype_card]
    change Fintype.card {b : ComplSingletonBlock 4 // (0 : Fin 4) ≠ b.omitted ∧
      (1 : Fin 4) ≠ b.omitted} = 2
    decide⟩
  blockInterCount_le {l₁ l₂} hne := by
    rw [blockInterCount_def, Nat.card_eq_fintype_card]
    change Fintype.card {p : Fin 4 // p ≠ l₁.omitted ∧ p ≠ l₂.omitted} ≤ 2
    have hne' : l₁.omitted ≠ l₂.omitted := fun h ↦ hne (by cases l₁; cases l₂; congr)
    exact (by decide : ∀ a b : Fin 4, a ≠ b →
      Fintype.card {p : Fin 4 // p ≠ a ∧ p ≠ b} ≤ 2) l₁.omitted l₂.omitted hne'
  exists_blockInterCount_eq := ⟨⟨0⟩, ⟨1⟩, by decide, by
    rw [blockInterCount_def, Nat.card_eq_fintype_card]
    change Fintype.card {p : Fin 4 // p ≠ (0 : Fin 4) ∧ p ≠ (1 : Fin 4)} = 2
    decide⟩
  pairLineCount_zero_or_two {p₁ p₂} hne := by
    rw [pairLineCount_def, Nat.card_eq_fintype_card]
    change Fintype.card {b : ComplSingletonBlock 4 // p₁ ≠ b.omitted ∧ p₂ ≠ b.omitted} = 0 ∨
      Fintype.card {b : ComplSingletonBlock 4 // p₁ ≠ b.omitted ∧ p₂ ≠ b.omitted} = 2
    exact (by decide : ∀ x y : Fin 4, x ≠ y →
      Fintype.card {b : ComplSingletonBlock 4 // x ≠ b.omitted ∧ y ≠ b.omitted} = 0 ∨
      Fintype.card {b : ComplSingletonBlock 4 // x ≠ b.omitted ∧ y ≠ b.omitted} = 2) p₁ p₂ hne
  blockInterCount_zero_or_two {l₁ l₂} hne := by
    rw [blockInterCount_def, Nat.card_eq_fintype_card]
    change Fintype.card {p : Fin 4 // p ≠ l₁.omitted ∧ p ≠ l₂.omitted} = 0 ∨
      Fintype.card {p : Fin 4 // p ≠ l₁.omitted ∧ p ≠ l₂.omitted} = 2
    have hne' : l₁.omitted ≠ l₂.omitted := fun h ↦ hne (by cases l₁; cases l₂; congr)
    exact (by decide : ∀ a b : Fin 4, a ≠ b →
      Fintype.card {p : Fin 4 // p ≠ a ∧ p ≠ b} = 0 ∨
      Fintype.card {p : Fin 4 // p ≠ a ∧ p ≠ b} = 2) l₁.omitted l₂.omitted hne'
  connected_leviGraph := by
    refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
    have hreach0 : ∀ w : Fin 4 ⊕ ComplSingletonBlock 4,
        (Configuration.leviGraph (Fin 4) (ComplSingletonBlock 4)).Reachable
          (Sum.inl 0) w := by
      rintro (p | b)
      · rcases eq_or_ne p 0 with rfl | hp0
        · exact SimpleGraph.Reachable.refl _
        · have hex : ∃ b₀ : ComplSingletonBlock 4, (0 : Fin 4) ≠ b₀.omitted ∧ p ≠ b₀.omitted :=
            (by decide : ∀ x : Fin 4, x ≠ 0 →
              ∃ b₀ : ComplSingletonBlock 4, (0 : Fin 4) ≠ b₀.omitted ∧ x ≠ b₀.omitted) p hp0
          obtain ⟨b₀, h0, hp⟩ := hex
          exact (SimpleGraph.Adj.reachable (Configuration.leviGraph_adj_inl_inr.mpr h0)).trans
            (SimpleGraph.Adj.reachable (Configuration.leviGraph_adj_inr_inl.mpr hp))
      · by_cases hb0 : (0 : Fin 4) ≠ b.omitted
        · exact SimpleGraph.Adj.reachable (Configuration.leviGraph_adj_inl_inr.mpr hb0)
        · have hb_eq : b.omitted = 0 := by
            by_contra hne
            exact hb0 (Ne.symm hne)
          have h01 : (0 : Fin 4) ≠ (1 : Fin 4) := by decide
          have h21 : (2 : Fin 4) ≠ (1 : Fin 4) := by decide
          have h2b : (2 : Fin 4) ≠ b.omitted := by rw [hb_eq]; decide
          exact ((SimpleGraph.Adj.reachable (Configuration.leviGraph_adj_inl_inr.mpr h01 :
              (Configuration.leviGraph (Fin 4) (ComplSingletonBlock 4)).Adj
                (Sum.inl 0) (Sum.inr ⟨1⟩))).trans
            (SimpleGraph.Adj.reachable (Configuration.leviGraph_adj_inr_inl.mpr h21 :
              (Configuration.leviGraph (Fin 4) (ComplSingletonBlock 4)).Adj
                (Sum.inr ⟨1⟩) (Sum.inl 2)))).trans
            (SimpleGraph.Adj.reachable (Configuration.leviGraph_adj_inl_inr.mpr h2b))
    exact (hreach0 u).symm.trans (hreach0 v)
  equivalence_nonCollinearRel := by
    have heq : ∀ p q : Fin 4, nonCollinearRel (Fin 4) (ComplSingletonBlock 4) p q ↔ p = q := by
      intro p q
      rw [nonCollinearRel_iff, collinearityGraph_adj_iff]
      constructor
      · intro h
        by_contra hne
        apply h
        refine ⟨hne, ?_⟩
        exact (by decide : ∀ x y : Fin 4, x ≠ y →
          ∃ b : ComplSingletonBlock 4, x ≠ b.omitted ∧ y ≠ b.omitted) p q hne
      · rintro rfl ⟨hne, -⟩
        exact hne rfl
    refine ⟨fun _ ↦ (heq _ _).mpr rfl, fun h ↦ (heq _ _).mpr ((heq _ _).mp h).symm,
      fun h1 h2 ↦ (heq _ _).mpr (((heq _ _).mp h1).trans ((heq _ _).mp h2))⟩

/-- Concrete `[Nontrivial]` positive witness: applying
`edgeDominationNumber_ge_of_isDivisibleSemiBiplane` to `(Fin 4, ComplSingletonBlock 4)` yields
`4 - 4 / (√3 + 1) ≤ edgeDominationNumber`. -/
theorem edgeDominationNumber_ge_complSingletonFour :
    (4 : ℝ) - (4 : ℝ) / (Real.sqrt (3 : ℝ) + 1) ≤
      (edgeDominationNumber (Fin 4) (ComplSingletonBlock 4) : ℝ) := by
  exact_mod_cast edgeDominationNumber_ge_of_isDivisibleSemiBiplane
    (P := Fin 4) (L := ComplSingletonBlock 4) (v := 4) (k := 3)

/-- Concrete `[Nontrivial]` negative witness: the cyclic Fano plane `(ZMod 7, FanoCyclicLine)`
is not a semi-biplane of order `(7, 3)` (its pair-line multiplicity is `1 ∉ {0, 2}`). -/
theorem not_isSemiBiplane_fanoCyclic :
    ¬ IsSemiBiplane (ZMod 7) FanoCyclicLine 7 3 := by
  intro h
  exact Configuration.not_isSymmetricIncidenceType_fanoCyclic_of_ne_one (by decide)
    h.toIsSymmetricIncidenceType

/-- Point type of the disjoint union of two copies of `P` (Remark 6.14, `main.tex:1022`). -/
structure DisjointUnionPoint (P : Type*) where
  /-- Copy index (`Bool`) and underlying point in `P`. -/
  val : Bool × P
  deriving DecidableEq
/-- Block type of the disjoint union of two copies of `L` (Remark 6.14, `main.tex:1022`). -/
structure DisjointUnionBlock (L : Type*) where
  /-- Copy index (`Bool`) and underlying block in `L`. -/
  val : Bool × L
  deriving DecidableEq
instance instFintypeDisjointUnionPoint (P : Type*) [Fintype P] : Fintype (DisjointUnionPoint P) :=
  Fintype.ofEquiv (Bool × P) ⟨DisjointUnionPoint.mk, DisjointUnionPoint.val, fun _ ↦ rfl,
    fun _ ↦ rfl⟩
instance instFintypeDisjointUnionBlock (L : Type*) [Fintype L] : Fintype (DisjointUnionBlock L) :=
  Fintype.ofEquiv (Bool × L) ⟨DisjointUnionBlock.mk, DisjointUnionBlock.val, fun _ ↦ rfl,
    fun _ ↦ rfl⟩
instance instMembershipDisjointUnion (P L : Type*) [Membership P L] :
    Membership (DisjointUnionPoint P) (DisjointUnionBlock L) :=
  ⟨fun b p ↦ p.val.1 = b.val.1 ∧ p.val.2 ∈ b.val.2⟩
instance instDecidableMemDisjointUnion (P L : Type*) [Membership P L]
    [∀ p : P, ∀ b : L, Decidable (p ∈ b)]
    (p : DisjointUnionPoint P) (b : DisjointUnionBlock L) : Decidable (p ∈ b) :=
  inferInstanceAs (Decidable (p.val.1 = b.val.1 ∧ p.val.2 ∈ b.val.2))

/-- The disjoint union of two cyclic Fano planes `(ZMod 7, FanoCyclicLine)` is a symmetric
incidence structure of type `(14, 3, 1)` (`main.tex:1022`). -/
instance instIsSymmetricIncidenceTypeDisjointUnionFanoCyclic :
    IsSymmetricIncidenceType (DisjointUnionPoint (ZMod 7))
      (DisjointUnionBlock FanoCyclicLine) 14 3 1 where
  card_points := by rw [Nat.card_eq_fintype_card]; decide
  card_lines := by rw [Nat.card_eq_fintype_card]; decide
  isTactical :=
    { lineCount_eq := fun p ↦ by rw [lineCount, Nat.card_eq_fintype_card]; revert p; decide
      pointCount_eq := fun b ↦ by rw [pointCount, Nat.card_eq_fintype_card]; revert b; decide }
  lam_pos := by decide
  pairLineCount_le {p₁ p₂} hne := by
    rw [pairLineCount_def, Nat.card_eq_fintype_card]; revert p₁ p₂ hne; decide
  exists_pairLineCount_eq := ⟨⟨(true, 0)⟩, ⟨(true, 1)⟩, by decide, by
    rw [pairLineCount_def, Nat.card_eq_fintype_card]; decide⟩
  blockInterCount_le {l₁ l₂} hne := by
    rw [blockInterCount_def, Nat.card_eq_fintype_card]; revert l₁ l₂ hne; decide
  exists_blockInterCount_eq := ⟨⟨(true, ⟨0⟩)⟩, ⟨(true, ⟨1⟩)⟩, by decide, by
    rw [blockInterCount_def, Nat.card_eq_fintype_card]; decide⟩

/-- Remark 6.14 (`main.tex:1022`): the Levi graph of the disjoint union of two cyclic Fano
planes `(ZMod 7, FanoCyclicLine)` has `v = 14, k = 3, lam = 1` and second largest adjacency
eigenvalue `λ₂ = 3 = k` (matching the spectral lower bound `v / 2` in Proposition 6.13). -/
theorem secondEigenvalue_leviGraph_disjointUnion_fanoCyclic :
    (Configuration.leviGraph (DisjointUnionPoint (ZMod 7))
      (DisjointUnionBlock FanoCyclicLine)).adjEigenvalues
        ⟨1, leviGraph_card_gt_one (P := DisjointUnionPoint (ZMod 7))
          (L := DisjointUnionBlock FanoCyclicLine) (v := 14) (k := 3) (lam := 1)⟩ = 3 := by
  let G := Configuration.leviGraph (DisjointUnionPoint (ZMod 7))
    (DisjointUnionBlock FanoCyclicLine)
  have hreg : G.IsRegularOfDegree 3 := leviGraph_isRegularOfDegree (v := 14) (k := 3) (lam := 1)
  have hV := leviGraph_card_gt_one (P := DisjointUnionPoint (ZMod 7))
    (L := DisjointUnionBlock FanoCyclicLine) (v := 14) (k := 3) (lam := 1)
  let side : DisjointUnionPoint (ZMod 7) ⊕ DisjointUnionBlock FanoCyclicLine → Bool
    | Sum.inl p => p.val.1 | Sum.inr b => b.val.1
  let w : DisjointUnionPoint (ZMod 7) ⊕ DisjointUnionBlock FanoCyclicLine → ℝ :=
    fun x ↦ if side x then 1 else -1
  have hw_ne : w ≠ 0 := by
    intro h0; have h1 : w (Sum.inl ⟨(true, 0)⟩) = 1 := rfl; rw [h0] at h1; norm_num at h1
  have hw_sum : ∑ x, w x = 0 := by
    rw [Fintype.sum_sum_type]; dsimp only [w, side]
    rw [Fintype.sum_equiv ⟨DisjointUnionPoint.val, DisjointUnionPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
        (fun p ↦ if p.val.1 then (1 : ℝ) else -1) (fun x : Bool × ZMod 7 ↦ if x.1 then 1 else -1)
        (fun _ ↦ rfl),
      Fintype.sum_equiv ⟨DisjointUnionBlock.val, DisjointUnionBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
        (fun b ↦ if b.val.1 then (1 : ℝ) else -1)
        (fun x : Bool × FanoCyclicLine ↦ if x.1 then 1 else -1) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fintype.sum_prod_type]; simp
  have hmul : G.adjMatrix ℝ *ᵥ w = (3 : ℝ) • w := by
    ext x; rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsame : ∀ y ∈ G.neighborFinset x, w y = w x := fun y hy ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hy
      rcases x with p | b <;> rcases y with p' | b'
      · exact absurd hy Configuration.not_leviGraph_adj_inl_inl
      · simp only [w, side, (Configuration.leviGraph_adj_inl_inr.mp hy).1]
      · simp only [w, side, (Configuration.leviGraph_adj_inr_inl.mp hy).1]
      · exact absurd hy Configuration.not_leviGraph_adj_inr_inr
    rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree, hreg x, Nat.cast_ofNat]
  have : Nonempty (DisjointUnionPoint (ZMod 7) ⊕ DisjointUnionBlock FanoCyclicLine) :=
    ⟨Sum.inl ⟨(true, 0)⟩⟩
  refine le_antisymm ?_ (hreg.le_adjEigenvalues_one_of_sum_eq_zero hV hw_ne hw_sum
    (by rw [hmul, dotProduct_smul, smul_eq_mul]))
  calc G.adjEigenvalues ⟨1, hV⟩
      ≤ G.adjEigenvalues ⟨0, by omega⟩ := G.adjEigenvalues_antitone (Fin.zero_le _)
    _ = G.adjSpectralRadius := G.adjSpectralRadius_eq_adjEigenvalues_zero.symm
    _ ≤ (G.maxDegree : ℝ) := G.adjSpectralRadius_le_maxDegree
    _ = 3 := by rw [hreg.maxDegree_eq]; norm_num
end ConcreteWitnesses
end Papers.arxiv_2211_14339
end
