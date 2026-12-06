module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs
public import Papers.arxiv_2208_06689.BaireFull
public import Papers.arxiv_2208_06689.ToastColoring
public import Papers.arxiv_2208_06689.BaireToastColoring
public import Papers.arxiv_2208_06689.CompToast
public import Papers.arxiv_2208_06689.CompToastColoring
public import Papers.arxiv_2208_06689.HCCounterexample
public import Papers.arxiv_2208_06689.HCConstructionState
public import Papers.arxiv_2208_06689.HCConstructionStep
public import Papers.arxiv_2208_06689.HCConstructionInv
public import Papers.arxiv_2208_06689.HCConstruction
public import Papers.arxiv_2208_06689.GreedyAlg
public import Papers.arxiv_2208_06689.Separation
public import Papers.arxiv_2208_06689.GreedyConstructionState
public import Papers.arxiv_2208_06689.GreedyConstructionInv
public import Papers.arxiv_2208_06689.GreedyConstruction

/-!
# Computable vs Descriptive Combinatorics of Local Problems on Trees

Top-level export module for the Lean 4 formalization of:
Felix Weilacher, *Computable vs Descriptive Combinatorics of Local Problems on Trees*,
`arXiv:2208.06689`, J. Symbolic Logic 89 (2024), 1835–1849 (`10.1017/jsl.2023.47`).

## Main Results Exported

- `Papers.arxiv_2208_06689.inHCOMP_iff_isFull` (Theorem 7, `main.tex:140-142`): an LCL on
  `Δ`-regular graphs (`Δ ≥ 2`) belongs to `HCOMP` if and only if it is full.
- `Papers.arxiv_2208_06689.inBAIRE_iff_isFull`: an LCL on `Δ`-regular graphs (`Δ ≥ 2`) belongs
  to `BAIRE` if and only if it is full (Bernshteyn's characterization, proved in full here).
- `Papers.arxiv_2208_06689.inBAIRE_iff_inHCOMP` and
  `Papers.arxiv_2208_06689.main_theorem_baire_eq_hcomp` (Theorem 4, `main.tex:111-113`):
  `BAIRE = HCOMP`.
- `Papers.arxiv_2208_06689.ComputableRegGraph.exists_isComputableToast` (Theorem 9,
  `main.tex:156-158`): every highly computable `Δ`-regular graph admits a computable `l`-toast for
  every `l`.
- `Papers.arxiv_2208_06689.inCOMPUTABLE_iff_isGreedy` (Theorem 14, `main.tex:281-283`): an LCL on
  `Δ`-regular graphs (`Δ ≥ 2`) belongs to `COMPUTABLE` if and only if it is greedy.
- `Papers.arxiv_2208_06689.main_theorem_computable` (Theorem 5, `main.tex:117-119`):
  `COMPUTABLE ⊊ CONTINUOUS`, and every LCL in `COMPUTABLE` admits continuous solutions on all
  continuous `Δ`-regular graphs and computable solutions on all computable `Δ`-regular graphs.
- `Papers.arxiv_2208_06689.not_prop_hcconstruction_connected_tree` and
  `Papers.arxiv_2208_06689.not_prop_greedy_construction_connected_tree`: counterexamples showing
  that the diagonalizing constructions for Claims 11 and 18 (`main.tex:243-245`, `354-356`) must
  produce acyclic forests rather than connected trees (refuting the literal connected-tree wording
  in `main.tex:309-311` and the staged preprint `main.tex:173-175`; see `README.md`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06689

/-- Theorem 7 (`main.tex:140-142`): for every `Δ ≥ 2`, an LCL `P` on `Δ`-regular graphs lies in
`HCOMP` if and only if `P` is full. -/
theorem inHCOMP_iff_isFull {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ] (P : LCL Δ Λ) :
    InHCOMP P ↔ IsFull hΔ P :=
  ⟨isFull_of_inHCOMP hΔ, inHCOMP_of_isFull hΔ⟩

/-- Bernshteyn's characterization of `BAIRE` on `Δ`-regular trees (`Δ ≥ 2`): an LCL `P` lies in
`BAIRE` if and only if `P` is full. -/
theorem inBAIRE_iff_isFull {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ] (P : LCL Δ Λ) :
    InBAIRE P ↔ IsFull hΔ P :=
  ⟨isFull_of_inBAIRE hΔ, inBAIRE_of_isFull hΔ⟩

/-- Theorem 4 (`BAIRE = HCOMP`, pointwise form, `main.tex:111-113`): for every `Δ ≥ 2` and every
LCL `P` on `Δ`-regular graphs over a finite label type `Λ`, `P ∈ BAIRE` if and only if
`P ∈ HCOMP`. -/
theorem inBAIRE_iff_inHCOMP {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ] (P : LCL Δ Λ) :
    InBAIRE P ↔ InHCOMP P :=
  (inBAIRE_iff_isFull hΔ P).trans (inHCOMP_iff_isFull hΔ P).symm

/-- Theorem 4 (`BAIRE = HCOMP`, quantified form, `main.tex:111-113`): for every `Δ ≥ 2`, the
classes `BAIRE` and `HCOMP` of LCLs on `Δ`-regular graphs coincide. -/
theorem main_theorem_baire_eq_hcomp {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∀ {Λ : Type} [Finite Λ] (P : LCL Δ Λ), InBAIRE P ↔ InHCOMP P :=
  fun P ↦ inBAIRE_iff_inHCOMP hΔ P

/-- Counterexample to the literal connected-tree phrasing in the staged preprint Proposition 10
(`main.tex:173-175`; Claim 11 at `main.tex:243-245` and later revisions state "forest"): proper
2-coloring (`homLCL Δ K_2`) is not full, yet every computable connected acyclic `Δ`-regular graph
admits a computable proper 2-coloring. The forest theorem is proved in
`exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull`. -/
theorem not_prop_hcconstruction_connected_tree {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ (∀ (Λ : Type) [Fintype Λ] (P : LCL Δ Λ), ¬ IsFull hΔ P →
      ∃ G : ComputableRegGraph Δ, G.graph.IsTrulyRegular ∧
        G.graph.IsConnected ∧ G.graph.IsAcyclic ∧
        ¬ ∃ c : G.graph.HalfEdge → Λ, IsComputableColoring G c ∧ P.IsColoring G.graph c) := by
  intro h
  obtain ⟨G, _, hconn, hacyc, hno⟩ :=
    h (Fin 2) (homLCL Δ (⊤ : SimpleGraph (Fin 2))) (not_isFull_homLCL_K2 hΔ)
  exact hno (exists_computable_coloring_homLCL_K2_of_connected hΔ G hconn hacyc)

/-- Counterexample to the literal connected-tree phrasing of Proposition 17 (`main.tex:309-311`;
Claim 18 at `main.tex:354-356` states "forest"): proper 2-coloring (`homLCL Δ K_2`) is not
greedy, yet every computable connected acyclic `Δ`-regular graph admits a computable proper
2-coloring. The forest theorem is proved in
`exists_computable_acyclic_no_coloring_of_not_isGreedy`. -/
theorem not_prop_greedy_construction_connected_tree {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ (∀ (Λ : Type) [Fintype Λ] (P : LCL Δ Λ), ¬ IsGreedy hΔ P →
      ∃ G : ComputableRegGraph Δ, G.graph.IsConnected ∧ G.graph.IsAcyclic ∧
        ¬ ∃ c : G.graph.HalfEdge → Λ, IsComputableColoring G c ∧ P.IsColoring G.graph c) := by
  intro h
  obtain ⟨G, hconn, hacyc, hno⟩ :=
    h (Fin 2) (homLCL Δ (⊤ : SimpleGraph (Fin 2))) (not_isGreedy_homLCL_K2 hΔ)
  exact hno (exists_computable_coloring_homLCL_K2_of_connected hΔ G hconn hacyc)

end Papers.arxiv_2208_06689
