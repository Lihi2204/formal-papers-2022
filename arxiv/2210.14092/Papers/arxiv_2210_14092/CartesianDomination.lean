module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavya. R. Nair, M. S. Sunitha, "Operations
   on Fuzzy Incidence Graphs and Strong Incidence Domination", arXiv:2210.14092v1,
   https://arxiv.org/abs/2210.14092v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14092.Domination
public import Papers.arxiv_2210_14092.Cartesian
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Strong Incidence Domination in Cartesian Products of Fuzzy Incidence Graphs

Formalization of strong incidence neighbors (`SIN`), strong incidence dominating sets (`SIDS`),
minimum `SIDS` cardinality, and the strong incidence domination number (`sidn`) in Cartesian
products of complete and strong fuzzy incidence graphs, together with the concrete $K_2 \square K_3$
benchmark and boundary/hypothesis-necessity witnesses, verified under standard Lean axioms.

## Main declarations

- **Domination in Cartesian products**:
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_isSIN_of_isCompleteFIG_row_col`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_minCard_and_sidn_of_isCompleteFIG`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_isSIDS_left`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_isSIDS_right`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_isSIDS_and_sidn_le`.
- **Complete-product constructor, benchmark, and boundary witnesses**:
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.completeFIGOfEps`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.benchmark_boxProd_K2_K3`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_one_vertex_isCompleteFIG`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_one_vertex_sidn_eq_zero`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_eps_zero_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Section 4:
- `\label{18}` (Remark): `FuzzyIncidenceGraph.boxProd_isSIN_of_isCompleteFIG_row_col`,
  `FuzzyIncidenceGraph.boxProd_eps_zero_counterexample`.
- `\label{20}` (Remark, boundary witness): `FuzzyIncidenceGraph.boxProd_one_vertex_isCompleteFIG`.
- `\label{27}` (Proposition): `FuzzyIncidenceGraph.boxProd_minCard_and_sidn_of_isCompleteFIG`,
  `FuzzyIncidenceGraph.boxProd_one_vertex_sidn_eq_zero`,
  `FuzzyIncidenceGraph.boxProd_eps_zero_counterexample`.
- `\label{28}` (Theorem): `FuzzyIncidenceGraph.boxProd_isSIDS_left`,
  `FuzzyIncidenceGraph.boxProd_isSIDS_right`,
  `FuzzyIncidenceGraph.boxProd_isSIDS_and_sidn_le`,
  `FuzzyIncidenceGraph.boxProd_eps_zero_counterexample`.

## Formalization Notes

In Remark `\label{18}`, Proposition `\label{27}`, and Theorem `\label{28}`, positive vertex
memberships (`∀ a, 0 < X₁.eps a` and `∀ b, 0 < X₂.eps b`) are required
(`boxProd_eps_zero_counterexample` witnesses simultaneous failure on non-trivial `CFIG`s on
`Fin 2 × Fin 3` when `X₂.eps 2 = 0`). Moreover, Remark `\label{20}` requires
`[Nontrivial V₁] [Nontrivial V₂]` (`boxProd_one_vertex_isCompleteFIG`), and Proposition `\label{27}`
requires at least two vertices in total (`1 < m ∨ 1 < n`; when $m = n = 1$,
$\gamma_{IS} = 0 \neq 1 \cdot w$, witnessed by `boxProd_one_vertex_sidn_eq_zero`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

namespace FuzzyIncidenceGraph

/-! ### 1. Strong Incidence Domination in Cartesian Products -/

section Domination

variable {V₁ V₂ : Type*}

/-- In the Cartesian product of two complete fuzzy incidence graphs (`CFIG`) with positive vertex
memberships, every vertex is a strong incidence neighbor (`SIN`) of every distinct vertex in the
same row or column. -/
theorem boxProd_isSIN_of_isCompleteFIG_row_col
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsCompleteFIG) (hX₂ : X₂.IsCompleteFIG)
    (hpos₁ : ∀ a, 0 < X₁.eps a) (hpos₂ : ∀ b, 0 < X₂.eps b) :
    (∀ a b b', b ≠ b' → (X₁.boxProd X₂).IsSIN (a, b) (a, b')) ∧
      (∀ a a' b, a ≠ a' → (X₁.boxProd X₂).IsSIN (a, b) (a', b)) := by
  have hSFIG : (X₁.boxProd X₂).IsSFIG := hX₁.isSFIG.boxProd hX₂.isSFIG
  refine ⟨fun a b b' hbb' ↦ ?_, fun a a' b haa' ↦ ?_⟩
  · have hb : X₂.graph.Adj b b' := hX₂.adj hbb'
    have h1 : (⟨(b, b'), hb⟩ : X₂.graph.Dart) ∈ X₂.etaStar := by
      rw [X₂.mem_etaStar, hX₂.eta_eq_min, Dart.edge, hX₂.rho_eq_min b b' hbb']
      exact lt_min (hpos₂ b) (lt_min (hpos₂ b) (hpos₂ b'))
    have h2 : (⟨(b', b), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.etaStar := by
      rw [X₂.mem_etaStar, hX₂.eta_eq_min, Dart.edge, hX₂.rho_eq_min b' b hbb'.symm]
      exact lt_min (hpos₂ b') (lt_min (hpos₂ b') (hpos₂ b))
    have h1p : (⟨((a, b), (a, b')), boxProd_adj_right.mpr hb⟩ :
        (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).etaStar :=
      (X₁.boxProd_etaStar_snd_iff X₂ a hb).mpr ⟨h1, X₂.etaStar_subset_pairMem h2, hpos₁ a⟩
    have h2p : (⟨((a, b'), (a, b)), boxProd_adj_right.mpr hb.symm⟩ :
        (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).etaStar :=
      (X₁.boxProd_etaStar_snd_iff X₂ a hb.symm).mpr
        ⟨h2, X₂.etaStar_subset_pairMem h1, hpos₁ a⟩
    exact ⟨boxProd_adj_right.mpr hb, h1p, h2p, hSFIG _ h1p, hSFIG _ h2p⟩
  · have ha : X₁.graph.Adj a a' := hX₁.adj haa'
    have h1 : (⟨(a, a'), ha⟩ : X₁.graph.Dart) ∈ X₁.etaStar := by
      rw [X₁.mem_etaStar, hX₁.eta_eq_min, Dart.edge, hX₁.rho_eq_min a a' haa']
      exact lt_min (hpos₁ a) (lt_min (hpos₁ a) (hpos₁ a'))
    have h2 : (⟨(a', a), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.etaStar := by
      rw [X₁.mem_etaStar, hX₁.eta_eq_min, Dart.edge, hX₁.rho_eq_min a' a haa'.symm]
      exact lt_min (hpos₁ a') (lt_min (hpos₁ a') (hpos₁ a))
    have h1p : (⟨((a, b), (a', b)), boxProd_adj_left.mpr ha⟩ :
        (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).etaStar :=
      (X₁.boxProd_etaStar_fst_iff X₂ ha b).mpr ⟨h1, X₁.etaStar_subset_pairMem h2, hpos₂ b⟩
    have h2p : (⟨((a', b), (a, b)), boxProd_adj_left.mpr ha.symm⟩ :
        (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).etaStar :=
      (X₁.boxProd_etaStar_fst_iff X₂ ha.symm b).mpr
        ⟨h2, X₁.etaStar_subset_pairMem h1, hpos₂ b⟩
    exact ⟨boxProd_adj_left.mpr ha, h1p, h2p, hSFIG _ h1p, hSFIG _ h2p⟩

private lemma boxProd_vertexStrongWeight_eq_min_sInf
    [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hnt : 1 < Fintype.card V₁ ∨ 1 < Fintype.card V₂)
    (hX₁ : X₁.IsCompleteFIG) (hX₂ : X₂.IsCompleteFIG)
    (hpos₁ : ∀ a, 0 < X₁.eps a) (hpos₂ : ∀ b, 0 < X₂.eps b)
    (p : V₁ × V₂) :
    (X₁.boxProd X₂).vertexStrongWeight p =
      min (sInf (Set.range X₁.eps)) (sInf (Set.range X₂.eps)) := by
  let w₁ : ℝ := sInf (Set.range X₁.eps)
  let w₂ : ℝ := sInf (Set.range X₂.eps)
  have hw₁_mem : ∃ a : V₁, X₁.eps a = w₁ := by
    obtain ⟨a, ha⟩ := (Set.range_nonempty X₁.eps).csInf_mem (Set.finite_range X₁.eps)
    exact ⟨a, ha⟩
  have hw₂_mem : ∃ b : V₂, X₂.eps b = w₂ := by
    obtain ⟨b, hb⟩ := (Set.range_nonempty X₂.eps).csInf_mem (Set.finite_range X₂.eps)
    exact ⟨b, hb⟩
  have hw₁_le : ∀ a : V₁, w₁ ≤ X₁.eps a := fun a ↦
    csInf_le (Set.finite_range X₁.eps).bddBelow ⟨a, rfl⟩
  have hw₂_le : ∀ b : V₂, w₂ ≤ X₂.eps b := fun b ↦
    csInf_le (Set.finite_range X₂.eps).bddBelow ⟨b, rfl⟩
  have hsin := boxProd_isSIN_of_isCompleteFIG_row_col hX₁ hX₂ hpos₁ hpos₂
  have hne : ((X₁.boxProd X₂).strongNeighborSet p).Nonempty := by
    rcases hnt with h1 | h2
    · obtain ⟨a', ha'⟩ := Fintype.exists_ne_of_one_lt_card h1 p.1
      exact ⟨(a', p.2), ((X₁.boxProd X₂).mem_strongNeighborSet p (a', p.2)).mpr
        (hsin.2 p.1 a' p.2 ha'.symm)⟩
    · obtain ⟨b', hb'⟩ := Fintype.exists_ne_of_one_lt_card h2 p.2
      exact ⟨(p.1, b'), ((X₁.boxProd X₂).mem_strongNeighborSet p (p.1, b')).mpr
        (hsin.1 p.1 p.2 b' hb'.symm)⟩
  refine le_antisymm ?_ ?_
  · change (X₁.boxProd X₂).vertexStrongWeight p ≤ min w₁ w₂
    rcases le_total w₁ w₂ with hw12 | hw21
    · rw [min_eq_left hw12]
      obtain ⟨a₀, ha₀⟩ := hw₁_mem
      rw [← ha₀]
      by_cases hpa : p.1 = a₀
      · rcases hnt with h1 | h2
        · obtain ⟨a', ha'⟩ := Fintype.exists_ne_of_one_lt_card h1 p.1
          have hadj : (X₁.boxProd X₂).graph.Adj (p.1, p.2) (a', p.2) :=
            boxProd_adj_left.mpr (hX₁.adj ha'.symm)
          have hle := (X₁.boxProd X₂).vertexStrongWeight_le_eta_of_isSIN
            (hsin.2 p.1 a' p.2 ha'.symm) hadj
          have heta :
              (X₁.boxProd X₂).eta ⟨((p.1, p.2), (a', p.2)), hadj⟩ = X₁.eps a₀ := by
            have hd₁ : (⟨(p.1, a'), hX₁.adj ha'.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem := by
              rw [hX₁.2.1]; trivial
            have hd₂ :
                (⟨(a', p.1), (hX₁.adj ha'.symm).symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem := by
              rw [hX₁.2.1]; trivial
            rw [X₁.boxProd_eta_fst X₂ (hX₁.adj ha'.symm) p.2 hd₁ hd₂,
              hX₁.eta_eq_min, Dart.edge, hX₁.rho_eq_min p.1 a' ha'.symm]
            change min (min (X₁.eps p.1) (min (X₁.eps p.1) (X₁.eps a'))) (X₂.eps p.2) =
              X₁.eps a₀
            rw [hpa]
            have hle' : X₁.eps a₀ ≤ X₁.eps a' := ha₀ ▸ hw₁_le a'
            have hle'' : X₁.eps a₀ ≤ X₂.eps p.2 := (ha₀ ▸ hw12).trans (hw₂_le p.2)
            simp only [min_eq_left hle', min_self, min_eq_left hle'']
          exact hle.trans_eq heta
        · obtain ⟨b', hb'⟩ := Fintype.exists_ne_of_one_lt_card h2 p.2
          have hadj : (X₁.boxProd X₂).graph.Adj (p.1, p.2) (p.1, b') :=
            boxProd_adj_right.mpr (hX₂.adj hb'.symm)
          have hle := (X₁.boxProd X₂).vertexStrongWeight_le_eta_of_isSIN
            (hsin.1 p.1 p.2 b' hb'.symm) hadj
          have heta :
              (X₁.boxProd X₂).eta ⟨((p.1, p.2), (p.1, b')), hadj⟩ = X₁.eps a₀ := by
            have hd₁ : (⟨(p.2, b'), hX₂.adj hb'.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
              rw [hX₂.2.1]; trivial
            have hd₂ :
                (⟨(b', p.2), (hX₂.adj hb'.symm).symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
              rw [hX₂.2.1]; trivial
            rw [X₁.boxProd_eta_snd X₂ p.1 (hX₂.adj hb'.symm) hd₁ hd₂,
              hX₂.eta_eq_min, Dart.edge, hX₂.rho_eq_min p.2 b' hb'.symm]
            change min (X₁.eps p.1) (min (X₂.eps p.2) (min (X₂.eps p.2) (X₂.eps b'))) =
              X₁.eps a₀
            rw [hpa]
            have hle₁ : X₁.eps a₀ ≤ X₂.eps p.2 := (ha₀ ▸ hw12).trans (hw₂_le p.2)
            have hle₂ : X₁.eps a₀ ≤ X₂.eps b' := (ha₀ ▸ hw12).trans (hw₂_le b')
            exact min_eq_left (le_min hle₁ (le_min hle₁ hle₂))
          exact hle.trans_eq heta
      · have hadj : (X₁.boxProd X₂).graph.Adj (p.1, p.2) (a₀, p.2) :=
          boxProd_adj_left.mpr (hX₁.adj hpa)
        have hle := (X₁.boxProd X₂).vertexStrongWeight_le_eta_of_isSIN
          (hsin.2 p.1 a₀ p.2 hpa) hadj
        have heta :
            (X₁.boxProd X₂).eta ⟨((p.1, p.2), (a₀, p.2)), hadj⟩ = X₁.eps a₀ := by
          have hd₁ : (⟨(p.1, a₀), hX₁.adj hpa⟩ : X₁.graph.Dart) ∈ X₁.pairMem := by
            rw [hX₁.2.1]; trivial
          have hd₂ : (⟨(a₀, p.1), (hX₁.adj hpa).symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem := by
            rw [hX₁.2.1]; trivial
          rw [X₁.boxProd_eta_fst X₂ (hX₁.adj hpa) p.2 hd₁ hd₂,
            hX₁.eta_eq_min, Dart.edge, hX₁.rho_eq_min p.1 a₀ hpa]
          change min (min (X₁.eps p.1) (min (X₁.eps p.1) (X₁.eps a₀))) (X₂.eps p.2) =
            X₁.eps a₀
          have hle₁ : X₁.eps a₀ ≤ X₁.eps p.1 := ha₀ ▸ hw₁_le p.1
          have hle₂ : X₁.eps a₀ ≤ X₂.eps p.2 := (ha₀ ▸ hw12).trans (hw₂_le p.2)
          simp only [min_eq_right hle₁, min_eq_left hle₂]
        exact hle.trans_eq heta
    · rw [min_eq_right hw21]
      obtain ⟨b₀, hb₀⟩ := hw₂_mem
      rw [← hb₀]
      by_cases hpb : p.2 = b₀
      · rcases hnt with h1 | h2
        · obtain ⟨a', ha'⟩ := Fintype.exists_ne_of_one_lt_card h1 p.1
          have hadj : (X₁.boxProd X₂).graph.Adj (p.1, p.2) (a', p.2) :=
            boxProd_adj_left.mpr (hX₁.adj ha'.symm)
          have hle := (X₁.boxProd X₂).vertexStrongWeight_le_eta_of_isSIN
            (hsin.2 p.1 a' p.2 ha'.symm) hadj
          have heta :
              (X₁.boxProd X₂).eta ⟨((p.1, p.2), (a', p.2)), hadj⟩ = X₂.eps b₀ := by
            have hd₁ : (⟨(p.1, a'), hX₁.adj ha'.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem := by
              rw [hX₁.2.1]; trivial
            have hd₂ :
                (⟨(a', p.1), (hX₁.adj ha'.symm).symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem := by
              rw [hX₁.2.1]; trivial
            rw [X₁.boxProd_eta_fst X₂ (hX₁.adj ha'.symm) p.2 hd₁ hd₂,
              hX₁.eta_eq_min, Dart.edge, hX₁.rho_eq_min p.1 a' ha'.symm]
            change min (min (X₁.eps p.1) (min (X₁.eps p.1) (X₁.eps a'))) (X₂.eps p.2) =
              X₂.eps b₀
            rw [hpb]
            have hle₁ : X₂.eps b₀ ≤ X₁.eps p.1 := (hb₀ ▸ hw21).trans (hw₁_le p.1)
            have hle₂ : X₂.eps b₀ ≤ X₁.eps a' := (hb₀ ▸ hw21).trans (hw₁_le a')
            exact min_eq_right (le_min hle₁ (le_min hle₁ hle₂))
          exact hle.trans_eq heta
        · obtain ⟨b', hb'⟩ := Fintype.exists_ne_of_one_lt_card h2 p.2
          have hadj : (X₁.boxProd X₂).graph.Adj (p.1, p.2) (p.1, b') :=
            boxProd_adj_right.mpr (hX₂.adj hb'.symm)
          have hle := (X₁.boxProd X₂).vertexStrongWeight_le_eta_of_isSIN
            (hsin.1 p.1 p.2 b' hb'.symm) hadj
          have heta :
              (X₁.boxProd X₂).eta ⟨((p.1, p.2), (p.1, b')), hadj⟩ = X₂.eps b₀ := by
            have hd₁ : (⟨(p.2, b'), hX₂.adj hb'.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
              rw [hX₂.2.1]; trivial
            have hd₂ :
                (⟨(b', p.2), (hX₂.adj hb'.symm).symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
              rw [hX₂.2.1]; trivial
            rw [X₁.boxProd_eta_snd X₂ p.1 (hX₂.adj hb'.symm) hd₁ hd₂,
              hX₂.eta_eq_min, Dart.edge, hX₂.rho_eq_min p.2 b' hb'.symm]
            change min (X₁.eps p.1) (min (X₂.eps p.2) (min (X₂.eps p.2) (X₂.eps b'))) =
              X₂.eps b₀
            rw [hpb]
            have hle' : X₂.eps b₀ ≤ X₂.eps b' := hb₀ ▸ hw₂_le b'
            have hle'' : X₂.eps b₀ ≤ X₁.eps p.1 := (hb₀ ▸ hw21).trans (hw₁_le p.1)
            simp only [min_eq_left hle', min_self, min_eq_right hle'']
          exact hle.trans_eq heta
      · have hadj : (X₁.boxProd X₂).graph.Adj (p.1, p.2) (p.1, b₀) :=
          boxProd_adj_right.mpr (hX₂.adj hpb)
        have hle := (X₁.boxProd X₂).vertexStrongWeight_le_eta_of_isSIN
          (hsin.1 p.1 p.2 b₀ hpb) hadj
        have heta :
            (X₁.boxProd X₂).eta ⟨((p.1, p.2), (p.1, b₀)), hadj⟩ = X₂.eps b₀ := by
          have hd₁ : (⟨(p.2, b₀), hX₂.adj hpb⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
            rw [hX₂.2.1]; trivial
          have hd₂ : (⟨(b₀, p.2), (hX₂.adj hpb).symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
            rw [hX₂.2.1]; trivial
          rw [X₁.boxProd_eta_snd X₂ p.1 (hX₂.adj hpb) hd₁ hd₂,
            hX₂.eta_eq_min, Dart.edge, hX₂.rho_eq_min p.2 b₀ hpb]
          change min (X₁.eps p.1) (min (X₂.eps p.2) (min (X₂.eps p.2) (X₂.eps b₀))) =
            X₂.eps b₀
          have hle₁ : X₂.eps b₀ ≤ X₂.eps p.2 := hb₀ ▸ hw₂_le p.2
          have hle₂ : X₂.eps b₀ ≤ X₁.eps p.1 := (hb₀ ▸ hw21).trans (hw₁_le p.1)
          simp only [min_eq_right hle₁, min_eq_right hle₂]
        exact hle.trans_eq heta
  · rw [(X₁.boxProd X₂).le_vertexStrongWeight_iff hne]
    intro y hy hpy
    obtain ⟨_, hpy_eta, _, _, _⟩ := ((X₁.boxProd X₂).mem_strongNeighborSet p y).mp hy
    have hmem : (⟨(p, y), hpy⟩ : (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).pairMem :=
      (X₁.boxProd X₂).etaStar_subset_pairMem hpy_eta
    rw [boxProd_graph] at hpy
    rcases boxProd_adj.mp hpy with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [X₁.boxProd_eta_of_mem_fst X₂ hmem ha, hX₁.eta_eq_min, Dart.edge,
        hX₁.rho_eq_min p.1 y.1 ha.ne]
      exact le_min (le_min ((min_le_left _ _).trans (hw₁_le p.1))
        (le_min ((min_le_left _ _).trans (hw₁_le p.1))
          ((min_le_left _ _).trans (hw₁_le y.1))))
        ((min_le_right _ _).trans (hw₂_le p.2))
    · rw [X₁.boxProd_eta_of_mem_snd X₂ hmem ha hb, hX₂.eta_eq_min, Dart.edge,
        hX₂.rho_eq_min p.2 y.2 hb.ne]
      exact le_min ((min_le_left _ _).trans (hw₁_le p.1))
        (le_min ((min_le_right _ _).trans (hw₂_le p.2))
          (le_min ((min_le_right _ _).trans (hw₂_le p.2))
            ((min_le_right _ _).trans (hw₂_le y.2))))

private lemma boxProd_min_le_card_of_isSIDS
    [Fintype V₁] [Fintype V₂]
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂)
    {D : Finset (V₁ × V₂)} (hD : (X₁.boxProd X₂).IsSIDS (D : Set (V₁ × V₂))) :
    min (Fintype.card V₁) (Fintype.card V₂) ≤ D.card := by
  classical
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  have hcard₁ : (D.image Prod.fst).card < (Finset.univ : Finset V₁).card :=
    (Finset.card_image_le.trans_lt hlt.1).trans_eq Finset.card_univ.symm
  have hcard₂ : (D.image Prod.snd).card < (Finset.univ : Finset V₂).card :=
    (Finset.card_image_le.trans_lt hlt.2).trans_eq Finset.card_univ.symm
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard₁
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard₂
  have hab_not : (a, b) ∉ (D : Set (V₁ × V₂)) := fun hmem ↦
    ha (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
  obtain ⟨q, hqD, hsin⟩ := ((X₁.boxProd X₂).isSIDS_iff _).mp hD (a, b) hab_not
  have hadj : (X₁.graph □ X₂.graph).Adj (a, b) q := hsin.1
  rcases boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h1⟩
  · exact hb (Finset.mem_image.mpr ⟨q, hqD, h2.symm⟩)
  · exact ha (Finset.mem_image.mpr ⟨q, hqD, h1.symm⟩)

private lemma exists_boxProd_isSIDS_card_eq_min
    [Fintype V₁] [Fintype V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsCompleteFIG) (hX₂ : X₂.IsCompleteFIG)
    (hpos₁ : ∀ a, 0 < X₁.eps a) (hpos₂ : ∀ b, 0 < X₂.eps b) :
    ∃ D : Finset (V₁ × V₂),
      (X₁.boxProd X₂).IsSIDS (D : Set (V₁ × V₂)) ∧
        D.card = min (Fintype.card V₁) (Fintype.card V₂) := by
  classical
  let k : ℕ := min (Fintype.card V₁) (Fintype.card V₂)
  let e₁ : V₁ ≃ Fin (Fintype.card V₁) := Fintype.equivFin V₁
  let e₂ : V₂ ≃ Fin (Fintype.card V₂) := Fintype.equivFin V₂
  let f₁ : Fin k ↪ V₁ := (Fin.castLEEmb (min_le_left _ _)).trans e₁.symm.toEmbedding
  let f₂ : Fin k ↪ V₂ := (Fin.castLEEmb (min_le_right _ _)).trans e₂.symm.toEmbedding
  let f : Fin k ↪ V₁ × V₂ :=
    ⟨fun i ↦ (f₁ i, f₂ i), fun i j hij ↦ f₁.injective (congrArg Prod.fst hij)⟩
  refine ⟨Finset.univ.map f, ?_, by simp [k]⟩
  have hsin := boxProd_isSIN_of_isCompleteFIG_row_col hX₁ hX₂ hpos₁ hpos₂
  rw [(X₁.boxProd X₂).isSIDS_iff]
  rintro ⟨u, v⟩ huv
  rcases le_total (Fintype.card V₁) (Fintype.card V₂) with h12 | h21
  · have hk : k = Fintype.card V₁ := min_eq_left h12
    let i : Fin k := (e₁ u).cast hk.symm
    have hfi : f₁ i = u := by
      change e₁.symm (Fin.castLE (min_le_left _ _) i) = u
      rw [show Fin.castLE (min_le_left _ _) i = e₁ u from Fin.ext rfl, e₁.symm_apply_apply]
    refine ⟨f i, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩), ?_⟩
    have hne : v ≠ f₂ i := by
      intro heq
      apply huv
      refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      exact Prod.ext hfi heq.symm
    change (X₁.boxProd X₂).IsSIN (u, v) (f₁ i, f₂ i)
    rw [hfi]
    exact hsin.1 u v (f₂ i) hne
  · have hk : k = Fintype.card V₂ := min_eq_right h21
    let i : Fin k := (e₂ v).cast hk.symm
    have hfi : f₂ i = v := by
      change e₂.symm (Fin.castLE (min_le_right _ _) i) = v
      rw [show Fin.castLE (min_le_right _ _) i = e₂ v from Fin.ext rfl, e₂.symm_apply_apply]
    refine ⟨f i, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩), ?_⟩
    have hne : u ≠ f₁ i := by
      intro heq
      apply huv
      refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      exact Prod.ext heq.symm hfi
    change (X₁.boxProd X₂).IsSIN (u, v) (f₁ i, f₂ i)
    rw [hfi]
    exact hsin.2 u (f₁ i) v hne

/-- For the Cartesian product of two finite complete fuzzy incidence graphs (`CFIG`) with positive
vertex memberships and at least two vertices in total, the minimum cardinality of an `SIDS` is
`min (card V₁) (card V₂)`, the `SIDN` equals `min (card V₁) (card V₂) * w` where `w` is the least
vertex membership in `V₁` or `V₂`, and every minimum-weight `SIDS` has cardinality
`min (card V₁) (card V₂)`. -/
theorem boxProd_minCard_and_sidn_of_isCompleteFIG
    [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hnt : 1 < Fintype.card V₁ ∨ 1 < Fintype.card V₂)
    (hX₁ : X₁.IsCompleteFIG) (hX₂ : X₂.IsCompleteFIG)
    (hpos₁ : ∀ a, 0 < X₁.eps a) (hpos₂ : ∀ b, 0 < X₂.eps b) :
    (X₁.boxProd X₂).minSIDSCard = min (Fintype.card V₁) (Fintype.card V₂) ∧
      (X₁.boxProd X₂).sidn =
        (min (Fintype.card V₁) (Fintype.card V₂) : ℝ) *
          min (sInf (Set.range X₁.eps)) (sInf (Set.range X₂.eps)) ∧
      ∀ D : Finset (V₁ × V₂), (X₁.boxProd X₂).IsMinWeightSIDS D →
        D.card = min (Fintype.card V₁) (Fintype.card V₂) := by
  let w : ℝ := min (sInf (Set.range X₁.eps)) (sInf (Set.range X₂.eps))
  have hw_pos : 0 < w := by
    obtain ⟨a, ha⟩ := (Set.range_nonempty X₁.eps).csInf_mem (Set.finite_range X₁.eps)
    obtain ⟨b, hb⟩ := (Set.range_nonempty X₂.eps).csInf_mem (Set.finite_range X₂.eps)
    exact lt_min (ha ▸ hpos₁ a) (hb ▸ hpos₂ b)
  have hwt : ∀ D : Finset (V₁ × V₂), (X₁.boxProd X₂).sidsWeight D = (D.card : ℝ) * w := by
    intro D
    rw [sidsWeight_def]
    calc
      ∑ p ∈ D, (X₁.boxProd X₂).vertexStrongWeight p = ∑ _ ∈ D, w :=
        Finset.sum_congr rfl fun p _ ↦
          boxProd_vertexStrongWeight_eq_min_sInf hnt hX₁ hX₂ hpos₁ hpos₂ p
      _ = (D.card : ℝ) * w := by rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨D₀, hD₀_sids, hD₀_card⟩ :=
    exists_boxProd_isSIDS_card_eq_min hX₁ hX₂ hpos₁ hpos₂
  have hminCard : (X₁.boxProd X₂).minSIDSCard = min (Fintype.card V₁) (Fintype.card V₂) := by
    refine le_antisymm ?_ ?_
    · exact ((X₁.boxProd X₂).minSIDSCard_le_card_of_isSIDS hD₀_sids).trans_eq hD₀_card
    · obtain ⟨D, hD, hcard⟩ := (X₁.boxProd X₂).exists_isSIDS_card_eq_minSIDSCard
      exact hcard ▸ boxProd_min_le_card_of_isSIDS X₁ X₂ hD
  have hsidn : (X₁.boxProd X₂).sidn =
      (min (Fintype.card V₁) (Fintype.card V₂) : ℝ) * w := by
    refine le_antisymm ?_ ?_
    · exact ((X₁.boxProd X₂).sidn_le_sidsWeight hD₀_sids).trans_eq
        (by rw [hwt D₀, hD₀_card, Nat.cast_min])
    · obtain ⟨D, hD, hD_eq⟩ := (X₁.boxProd X₂).exists_isSIDS_sidsWeight_eq_sidn
      rw [← hD_eq, hwt D]
      refine mul_le_mul_of_nonneg_right ?_ hw_pos.le
      rw [← Nat.cast_min]
      exact_mod_cast boxProd_min_le_card_of_isSIDS X₁ X₂ hD
  refine ⟨hminCard, hsidn, fun D hD ↦ ?_⟩
  rw [(X₁.boxProd X₂).isMinWeightSIDS_iff] at hD
  have heq : (D.card : ℝ) * w = (min (Fintype.card V₁) (Fintype.card V₂) : ℝ) * w := by
    rw [← hwt D, hD.2, hsidn]
  rw [← Nat.cast_min] at heq
  exact Nat.cast_injective (mul_right_cancel₀ hw_pos.ne' heq)

/-- If `D₁` is a strong incidence dominating set of an `SFIG` `X₁` and `X₂` is an `SFIG` with
positive vertex memberships, then `D₁ ×ˢ Set.univ` is an `SIDS` of `X₁.boxProd X₂`. -/
theorem boxProd_isSIDS_left
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG) (hpos₂ : ∀ b, 0 < X₂.eps b)
    {D₁ : Set V₁} (hD₁ : X₁.IsSIDS D₁) :
    (X₁.boxProd X₂).IsSIDS (D₁ ×ˢ Set.univ) := by
  have hSFIG : (X₁.boxProd X₂).IsSFIG := hX₁.boxProd hX₂
  rw [(X₁.boxProd X₂).isSIDS_iff]
  rintro ⟨u, v⟩ huv
  have hu : u ∉ D₁ := fun h ↦ huv ⟨h, Set.mem_univ v⟩
  obtain ⟨u', hu', ha, h1, h2, _, _⟩ := (X₁.isSIDS_iff D₁).mp hD₁ u hu
  have h1p : (⟨((u, v), (u', v)), boxProd_adj_left.mpr ha⟩ :
      (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).etaStar :=
    (X₁.boxProd_etaStar_fst_iff X₂ ha v).mpr ⟨h1, X₁.etaStar_subset_pairMem h2, hpos₂ v⟩
  have h2p : (⟨((u', v), (u, v)), boxProd_adj_left.mpr ha.symm⟩ :
      (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).etaStar :=
    (X₁.boxProd_etaStar_fst_iff X₂ ha.symm v).mpr
      ⟨h2, X₁.etaStar_subset_pairMem h1, hpos₂ v⟩
  exact ⟨(u', v), ⟨hu', Set.mem_univ v⟩, boxProd_adj_left.mpr ha, h1p, h2p,
    hSFIG _ h1p, hSFIG _ h2p⟩

/-- If `D₂` is a strong incidence dominating set of an `SFIG` `X₂` and `X₁` is an `SFIG` with
positive vertex memberships, then `Set.univ ×ˢ D₂` is an `SIDS` of `X₁.boxProd X₂`. -/
theorem boxProd_isSIDS_right
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG) (hpos₁ : ∀ a, 0 < X₁.eps a)
    {D₂ : Set V₂} (hD₂ : X₂.IsSIDS D₂) :
    (X₁.boxProd X₂).IsSIDS (Set.univ ×ˢ D₂) := by
  have hSFIG : (X₁.boxProd X₂).IsSFIG := hX₁.boxProd hX₂
  rw [(X₁.boxProd X₂).isSIDS_iff]
  rintro ⟨u, v⟩ huv
  have hv : v ∉ D₂ := fun h ↦ huv ⟨Set.mem_univ u, h⟩
  obtain ⟨v', hv', hb, h1, h2, _, _⟩ := (X₂.isSIDS_iff D₂).mp hD₂ v hv
  have h1p : (⟨((u, v), (u, v')), boxProd_adj_right.mpr hb⟩ :
      (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).etaStar :=
    (X₁.boxProd_etaStar_snd_iff X₂ u hb).mpr ⟨h1, X₂.etaStar_subset_pairMem h2, hpos₁ u⟩
  have h2p : (⟨((u, v'), (u, v)), boxProd_adj_right.mpr hb.symm⟩ :
      (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).etaStar :=
    (X₁.boxProd_etaStar_snd_iff X₂ u hb.symm).mpr
      ⟨h2, X₂.etaStar_subset_pairMem h1, hpos₁ u⟩
  exact ⟨(u, v'), ⟨Set.mem_univ u, hv'⟩, boxProd_adj_right.mpr hb, h1p, h2p,
    hSFIG _ h1p, hSFIG _ h2p⟩

/-- If `D₁` and `D₂` are strong incidence dominating sets of strong fuzzy incidence graphs `X₁`
and `X₂` with positive vertex memberships, then both `D₁ ×ˢ Finset.univ` and
`Finset.univ ×ˢ D₂` are `SIDS` of `X₁.boxProd X₂`, yielding an upper bound on `sidn`. -/
theorem boxProd_isSIDS_and_sidn_le
    [Fintype V₁] [Fintype V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG)
    (hpos₁ : ∀ a, 0 < X₁.eps a) (hpos₂ : ∀ b, 0 < X₂.eps b)
    {D₁ : Finset V₁} {D₂ : Finset V₂}
    (hD₁ : X₁.IsSIDS (D₁ : Set V₁)) (hD₂ : X₂.IsSIDS (D₂ : Set V₂)) :
    (X₁.boxProd X₂).IsSIDS ((D₁ ×ˢ Finset.univ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) ∧
      (X₁.boxProd X₂).IsSIDS ((Finset.univ ×ˢ D₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) ∧
      (X₁.boxProd X₂).sidn ≤
        min ((X₁.boxProd X₂).sidsWeight (D₁ ×ˢ Finset.univ))
          ((X₁.boxProd X₂).sidsWeight (Finset.univ ×ˢ D₂)) := by
  have hS₁ :
      (X₁.boxProd X₂).IsSIDS ((D₁ ×ˢ Finset.univ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    rw [Finset.coe_product, Finset.coe_univ]
    exact boxProd_isSIDS_left hX₁ hX₂ hpos₂ hD₁
  have hS₂ :
      (X₁.boxProd X₂).IsSIDS ((Finset.univ ×ˢ D₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    rw [Finset.coe_product, Finset.coe_univ]
    exact boxProd_isSIDS_right hX₁ hX₂ hpos₁ hD₂
  exact ⟨hS₁, hS₂, le_min ((X₁.boxProd X₂).sidn_le_sidsWeight hS₁)
    ((X₁.boxProd X₂).sidn_le_sidsWeight hS₂)⟩

end Domination

/-! ### 2. Concrete Complete-Product Benchmark (`K₂ □ K₃`) and Boundary Witness -/

section Benchmark

/-- Edge-weight helper for `completeFIGOfEps`. -/
noncomputable def completeFIGOfEpsRhoFn {V : Type*} (eps : V → ℝ) (u v : V) : ℝ := by
  classical
  exact if u = v then 0 else min (eps u) (eps v)

lemma completeFIGOfEpsRhoFn_symm {V : Type*} (eps : V → ℝ) (u v : V) :
    completeFIGOfEpsRhoFn eps u v = completeFIGOfEpsRhoFn eps v u := by
  classical
  dsimp [completeFIGOfEpsRhoFn]
  by_cases h : u = v
  · simp only [h, ↓reduceIte]
  · have h' : v ≠ u := Ne.symm h
    rw [ite_eq_right_iff.mpr fun hu ↦ False.elim (h hu),
      ite_eq_right_iff.mpr fun hv ↦ False.elim (h' hv), min_comm]

/-- Construct a complete fuzzy incidence graph from a `[0, 1]`-valued vertex weight function. -/
noncomputable def completeFIGOfEps {V : Type*} (eps : V → ℝ)
    (h0 : ∀ v, 0 ≤ eps v) (h1 : ∀ v, eps v ≤ 1) : FuzzyIncidenceGraph V where
  graph := ⊤
  pairMem := Set.univ
  eps := eps
  rho := Sym2.lift ⟨completeFIGOfEpsRhoFn eps, completeFIGOfEpsRhoFn_symm eps⟩
  eta d := min (eps d.fst) (min (eps d.fst) (eps d.snd))
  eps_nonneg := h0
  eps_le_one := h1
  rho_nonneg e := by
    classical
    induction e with | h u v =>
    change 0 ≤ completeFIGOfEpsRhoFn eps u v
    dsimp [completeFIGOfEpsRhoFn]
    split_ifs
    · exact le_rfl
    · exact le_min (h0 u) (h0 v)
  rho_eq_zero_of_notMem e he := by
    classical
    induction e with | h u v =>
    have huv : u = v := not_ne_iff.mp fun hne ↦ he hne
    change completeFIGOfEpsRhoFn eps u v = 0
    dsimp [completeFIGOfEpsRhoFn]
    simp only [huv, ↓reduceIte]
  rho_le u v := by
    classical
    change completeFIGOfEpsRhoFn eps u v ≤ min (eps u) (eps v)
    dsimp [completeFIGOfEpsRhoFn]
    split_ifs
    · exact le_min (h0 u) (h0 v)
    · exact le_rfl
  eta_nonneg d := le_min (h0 d.fst) (le_min (h0 d.fst) (h0 d.snd))
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    classical
    refine le_min (min_le_left _ _) ?_
    change _ ≤ completeFIGOfEpsRhoFn eps d.fst d.snd
    dsimp [completeFIGOfEpsRhoFn]
    have hne : d.fst ≠ d.snd := d.fst_ne_snd
    simp only [hne, ↓reduceIte]
    exact min_le_right _ _

@[simp]
lemma completeFIGOfEps_eps {V : Type*} (eps : V → ℝ)
    (h0 : ∀ v, 0 ≤ eps v) (h1 : ∀ v, eps v ≤ 1) (v : V) :
    (completeFIGOfEps eps h0 h1).eps v = eps v := rfl

lemma completeFIGOfEps_isCompleteFIG {V : Type*} (eps : V → ℝ)
    (h0 : ∀ v, 0 ≤ eps v) (h1 : ∀ v, eps v ≤ 1) :
    (completeFIGOfEps eps h0 h1).IsCompleteFIG := by
  classical
  refine ⟨rfl, rfl, fun u v huv ↦ ?_, fun d ↦ ?_⟩
  · change completeFIGOfEpsRhoFn eps u v = min (eps u) (eps v)
    dsimp [completeFIGOfEpsRhoFn]
    simp only [huv, ↓reduceIte]
  · change min (eps d.fst) (min (eps d.fst) (eps d.snd)) =
      min (eps d.fst) (completeFIGOfEpsRhoFn eps d.fst d.snd)
    dsimp [completeFIGOfEpsRhoFn]
    have hne : d.fst ≠ d.snd := d.fst_ne_snd
    simp only [hne, ↓reduceIte]

/-- Vertex weights on `Fin 2` for the $K_2 \square K_3$ benchmark. -/
def benchmarkEps2 : Fin 2 → ℝ := ![0.4, 0.7]

/-- Vertex weights on `Fin 3` for the $K_2 \square K_3$ benchmark. -/
def benchmarkEps3 : Fin 3 → ℝ := ![0.3, 0.5, 0.8]

lemma benchmarkEps2_pos (i : Fin 2) : 0 < benchmarkEps2 i := by
  fin_cases i <;> simp [benchmarkEps2] <;> norm_num

lemma benchmarkEps2_le_one (i : Fin 2) : benchmarkEps2 i ≤ 1 := by
  fin_cases i <;> simp [benchmarkEps2] <;> norm_num

lemma benchmarkEps3_pos (j : Fin 3) : 0 < benchmarkEps3 j := by
  fin_cases j <;> simp [benchmarkEps3] <;> norm_num

lemma benchmarkEps3_le_one (j : Fin 3) : benchmarkEps3 j ≤ 1 := by
  fin_cases j <;> simp [benchmarkEps3] <;> norm_num

/-- Non-degenerate benchmark on $K_2 \square K_3$ with vertex weights `![0.4, 0.7]` and
`![0.3, 0.5, 0.8]`: the Cartesian product is a strong fuzzy incidence graph with effective pairs
that is not complete, has minimum `SIDS` cardinality `2`, and has `SIDN` equal to `0.6`. -/
theorem benchmark_boxProd_K2_K3 :
    let X₁ := completeFIGOfEps benchmarkEps2 (fun i ↦ (benchmarkEps2_pos i).le)
      benchmarkEps2_le_one
    let X₂ := completeFIGOfEps benchmarkEps3 (fun j ↦ (benchmarkEps3_pos j).le)
      benchmarkEps3_le_one
    (X₁.boxProd X₂).IsSFIG ∧ (X₁.boxProd X₂).HasEffectivePairs ∧
      ¬ (X₁.boxProd X₂).IsCompleteFIG ∧ (X₁.boxProd X₂).minSIDSCard = 2 ∧
      (X₁.boxProd X₂).sidn = 0.6 := by
  intro X₁ X₂
  have hC₁ : X₁.IsCompleteFIG :=
    completeFIGOfEps_isCompleteFIG benchmarkEps2 _ _
  have hC₂ : X₂.IsCompleteFIG :=
    completeFIGOfEps_isCompleteFIG benchmarkEps3 _ _
  have hprop := boxProd_minCard_and_sidn_of_isCompleteFIG (X₁ := X₁) (X₂ := X₂)
    (Or.inl (by norm_num)) hC₁ hC₂ benchmarkEps2_pos benchmarkEps3_pos
  have hsInf₁ : sInf (Set.range benchmarkEps2) = 0.4 := by
    refine le_antisymm (csInf_le (Set.finite_range _).bddBelow ⟨0, by simp [benchmarkEps2]⟩) ?_
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp [benchmarkEps2]
    · simp [benchmarkEps2]; norm_num
  have hsInf₂ : sInf (Set.range benchmarkEps3) = 0.3 := by
    refine le_antisymm (csInf_le (Set.finite_range _).bddBelow ⟨0, by simp [benchmarkEps3]⟩) ?_
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · simp [benchmarkEps3]
    · simp [benchmarkEps3]; norm_num
    · simp [benchmarkEps3]; norm_num
  have hminCard : (X₁.boxProd X₂).minSIDSCard = 2 := by
    simpa using hprop.1
  have hsidn : (X₁.boxProd X₂).sidn = 0.6 := by
    have hs := hprop.2.1
    change _ = (min 2 3 : ℝ) *
      min (sInf (Set.range benchmarkEps2)) (sInf (Set.range benchmarkEps3)) at hs
    rw [hsInf₁, hsInf₂] at hs
    norm_num at hs ⊢
    exact hs
  exact ⟨hC₁.isSFIG.boxProd hC₂.isSFIG,
    hC₁.hasEffectivePairs.boxProd hC₂.hasEffectivePairs,
    not_isCompleteFIG_boxProd X₁ X₂, hminCard, hsidn⟩

/-- Concrete single-vertex boundary witness on `Fin 1 × Fin 1`: for complete fuzzy incidence
graphs on `Fin 1` with positive vertex weights (`0.4` and `0.6`), the non-degeneracy hypothesis
`1 < card (Fin 1) ∨ 1 < card (Fin 1)` fails, the sole vertex `(0, 0)` is `SIN`-isolated, and
`(X₁.boxProd X₂).sidn = 0`, which differs from `1 * min 0.4 0.6 = 0.4`. -/
theorem boxProd_one_vertex_sidn_eq_zero :
    let X₁ : FuzzyIncidenceGraph (Fin 1) :=
      completeFIGOfEps (fun _ ↦ 0.4) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    let X₂ : FuzzyIncidenceGraph (Fin 1) :=
      completeFIGOfEps (fun _ ↦ 0.6) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    X₁.IsCompleteFIG ∧ X₂.IsCompleteFIG ∧
      (∀ a, 0 < X₁.eps a) ∧ (∀ b, 0 < X₂.eps b) ∧
      ¬ (1 < Fintype.card (Fin 1) ∨ 1 < Fintype.card (Fin 1)) ∧
      (X₁.boxProd X₂).IsIsolatedSIN (0, 0) ∧
      (X₁.boxProd X₂).sidn = 0 ∧
      (X₁.boxProd X₂).sidn ≠
        (min (Fintype.card (Fin 1)) (Fintype.card (Fin 1)) : ℝ) *
          min (sInf (Set.range X₁.eps)) (sInf (Set.range X₂.eps)) := by
  intro X₁ X₂
  have hiso : ∀ p : Fin 1 × Fin 1, (X₁.boxProd X₂).IsIsolatedSIN p := fun p q hsin ↦
    hsin.ne (Subsingleton.elim p q)
  have hsidn : (X₁.boxProd X₂).sidn = 0 := by
    obtain ⟨D, _, hD⟩ := (X₁.boxProd X₂).exists_isSIDS_sidsWeight_eq_sidn
    rw [← hD, sidsWeight_def]
    exact Finset.sum_eq_zero fun p _ ↦
      (X₁.boxProd X₂).vertexStrongWeight_eq_zero_of_isIsolated (hiso p)
  have hrng₁ : Set.range X₁.eps = {0.4} := by
    ext x; simp [X₁, eq_comm]
  have hrng₂ : Set.range X₂.eps = {0.6} := by
    ext x; simp [X₂, eq_comm]
  refine ⟨completeFIGOfEps_isCompleteFIG _ _ _, completeFIGOfEps_isCompleteFIG _ _ _,
    fun _ ↦ by simp [X₁]; norm_num, fun _ ↦ by simp [X₂]; norm_num,
    by simp, hiso (0, 0), hsidn, ?_⟩
  rw [hsidn, hrng₁, hrng₂, csInf_singleton, csInf_singleton]
  simp only [Fintype.card_fin, min_self, Nat.cast_one, one_mul]
  norm_num

/-- Boundary witness on `Fin 1 × Fin 3` showing that `[Nontrivial V₁] [Nontrivial V₂]` is
necessary in `not_isCompleteFIG_boxProd`: when `X₁` has a single vertex and `X₂` is a non-trivial
complete fuzzy incidence graph on `Fin 3`, `X₁.boxProd X₂` is a complete fuzzy incidence graph. -/
theorem boxProd_one_vertex_isCompleteFIG :
    let X₁ : FuzzyIncidenceGraph (Fin 1) :=
      completeFIGOfEps (fun _ ↦ 0.5) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    let X₂ : FuzzyIncidenceGraph (Fin 3) :=
      completeFIGOfEps benchmarkEps3 (fun j ↦ (benchmarkEps3_pos j).le) benchmarkEps3_le_one
    X₁.IsCompleteFIG ∧ X₂.IsCompleteFIG ∧ ¬ X₂.IsTrivialFIG ∧ (X₁.boxProd X₂).IsCompleteFIG := by
  intro X₁ X₂
  have hC₁ : X₁.IsCompleteFIG := completeFIGOfEps_isCompleteFIG _ _ _
  have hC₂ : X₂.IsCompleteFIG := completeFIGOfEps_isCompleteFIG _ _ _
  have hnt₂ : ¬ X₂.IsTrivialFIG := by
    rw [X₂.isTrivialFIG_iff, Set.ncard_eq_one]
    rintro ⟨a, ha⟩
    have h0 : (0 : Fin 3) ∈ X₂.epsStar := (X₂.mem_epsStar 0).mpr (benchmarkEps3_pos 0)
    have h1 : (1 : Fin 3) ∈ X₂.epsStar := (X₂.mem_epsStar 1).mpr (benchmarkEps3_pos 1)
    rw [ha, Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hgraph : (X₁.boxProd X₂).graph = ⊤ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [boxProd_graph, top_adj]
    have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
    subst ha
    refine ⟨fun h ↦ h.ne, fun hne ↦ boxProd_adj_right.mpr ?_⟩
    rw [hC₂.1, top_adj]
    exact fun hb ↦ hne (Prod.ext rfl hb)
  have hpair : (X₁.boxProd X₂).pairMem = Set.univ := by
    ext d
    simp only [Set.mem_univ, iff_true]
    have ha : d.fst.1 = d.snd.1 := Subsingleton.elim _ _
    have hb : X₂.graph.Adj d.fst.2 d.snd.2 := by
      rcases boxProd_adj.mp d.adj with ⟨h, _⟩ | ⟨h, _⟩
      · exact (X₁.graph.loopless.irrefl _ (ha ▸ h)).elim
      · exact h
    exact (X₁.boxProd_pairMem_iff X₂ d).mpr
      (Or.inr ⟨hb, ha, hC₂.2.1 ▸ Set.mem_univ _, hC₂.2.1 ▸ Set.mem_univ _⟩)
  refine ⟨hC₁, hC₂, hnt₂, hgraph, hpair, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne ↦ ?_, fun d ↦ ?_⟩
  · have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
    subst ha
    have hb : b₁ ≠ b₂ := fun hb ↦ hne (Prod.ext rfl hb)
    rw [X₁.boxProd_rho_snd X₂ a₁ b₁ b₂, hC₂.rho_eq_min b₁ b₂ hb, boxProd_eps, boxProd_eps]
    simp only [min_assoc, min_left_comm]
    rw [← min_assoc (X₁.eps a₁) (X₁.eps a₁), min_self]
  · exact (hC₁.hasEffectivePairs.boxProd hC₂.hasEffectivePairs d (hpair ▸ Set.mem_univ d)).2

/-- Non-trivial counterexample on `Fin 2 × Fin 3` showing that positive vertex memberships are
necessary in `boxProd_isSIN_of_isCompleteFIG_row_col`, `boxProd_minCard_and_sidn_of_isCompleteFIG`,
and `boxProd_isSIDS_and_sidn_le`: both factors are non-trivial complete fuzzy incidence graphs
(`¬ IsTrivialFIG`, `1 < card V₁`, `1 < card V₂`), yet when `X₂.eps 2 = 0`, row vertices `(0, 0)`
and `(0, 2)` are not `SIN`, `minSIDSCard ≠ min 2 3`, and `{0} ×ˢ univ` is not an `SIDS` of
`X₁.boxProd X₂` even though `{0}` is an `SIDS` of `X₁`. -/
theorem boxProd_eps_zero_counterexample :
    let eps₂ : Fin 3 → ℝ := ![0.5, 0.5, 0]
    let X₁ : FuzzyIncidenceGraph (Fin 2) :=
      completeFIGOfEps benchmarkEps2 (fun i ↦ (benchmarkEps2_pos i).le) benchmarkEps2_le_one
    let X₂ : FuzzyIncidenceGraph (Fin 3) :=
      completeFIGOfEps eps₂ (fun j ↦ by fin_cases j <;> simp [eps₂] <;> norm_num)
        (fun j ↦ by fin_cases j <;> simp [eps₂] <;> norm_num)
    X₁.IsCompleteFIG ∧ X₂.IsCompleteFIG ∧ ¬ X₁.IsTrivialFIG ∧ ¬ X₂.IsTrivialFIG ∧
      (1 < Fintype.card (Fin 2) ∧ 1 < Fintype.card (Fin 3)) ∧
      (∀ a, 0 < X₁.eps a) ∧ X₂.eps 2 = 0 ∧
      X₁.IsSIDS (({0} : Finset (Fin 2)) : Set (Fin 2)) ∧
      ¬ (X₁.boxProd X₂).IsSIN (0, 0) (0, 2) ∧
      ¬ (X₁.boxProd X₂).IsSIDS
        ((({0} : Finset (Fin 2)) ×ˢ Finset.univ : Finset (Fin 2 × Fin 3)) : Set (Fin 2 × Fin 3)) ∧
      (X₁.boxProd X₂).minSIDSCard ≠ min (Fintype.card (Fin 2)) (Fintype.card (Fin 3)) := by
  intro eps₂ X₁ X₂
  have hC₁ : X₁.IsCompleteFIG := completeFIGOfEps_isCompleteFIG _ _ _
  have hC₂ : X₂.IsCompleteFIG := completeFIGOfEps_isCompleteFIG _ _ _
  have hnt₁ : ¬ X₁.IsTrivialFIG := by
    rw [X₁.isTrivialFIG_iff, Set.ncard_eq_one]
    rintro ⟨a, ha⟩
    have h0 : (0 : Fin 2) ∈ X₁.epsStar := (X₁.mem_epsStar 0).mpr (benchmarkEps2_pos 0)
    have h1 : (1 : Fin 2) ∈ X₁.epsStar := (X₁.mem_epsStar 1).mpr (benchmarkEps2_pos 1)
    rw [ha, Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hnt₂ : ¬ X₂.IsTrivialFIG := by
    rw [X₂.isTrivialFIG_iff, Set.ncard_eq_one]
    rintro ⟨a, ha⟩
    have h0 : (0 : Fin 3) ∈ X₂.epsStar := by
      rw [X₂.mem_epsStar]; simp [X₂, eps₂]; norm_num
    have h1 : (1 : Fin 3) ∈ X₂.epsStar := by
      rw [X₂.mem_epsStar]; simp [X₂, eps₂]; norm_num
    rw [ha, Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hSIDS₁ : X₁.IsSIDS (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
    rw [X₁.isSIDS_iff]
    intro u hu
    fin_cases u
    · simp at hu
    · have hadj : X₁.graph.Adj 1 0 := hC₁.adj (by decide)
      have h1 : (⟨(1, 0), hadj⟩ : X₁.graph.Dart) ∈ X₁.etaStar := by
        rw [X₁.mem_etaStar, hC₁.eta_eq_min, Dart.edge, hC₁.rho_eq_min 1 0 (by decide)]
        exact lt_min (benchmarkEps2_pos 1) (lt_min (benchmarkEps2_pos 1) (benchmarkEps2_pos 0))
      have h2 : (⟨(0, 1), hadj.symm⟩ : X₁.graph.Dart) ∈ X₁.etaStar := by
        rw [X₁.mem_etaStar, hC₁.eta_eq_min, Dart.edge, hC₁.rho_eq_min 0 1 (by decide)]
        exact lt_min (benchmarkEps2_pos 0) (lt_min (benchmarkEps2_pos 0) (benchmarkEps2_pos 1))
      exact ⟨0, by simp, hadj, h1, h2, hC₁.isSFIG _ h1, hC₁.isSFIG _ h2⟩
  have hiso_col2 : ∀ i : Fin 2, (X₁.boxProd X₂).IsIsolatedSIN (i, 2) := by
    intro i q ⟨_, hstar, _, _, _⟩
    have hpos := (X₁.boxProd X₂).eps_pos_of_eta_pos (((X₁.boxProd X₂).mem_etaStar _).mp hstar)
    rw [boxProd_eps] at hpos
    have h0 : X₂.eps 2 = 0 := by simp [X₂, eps₂]
    exact lt_irrefl (0 : ℝ) (hpos.trans_le ((min_le_right _ _).trans_eq h0))
  have hnotSIN : ¬ (X₁.boxProd X₂).IsSIN (0, 0) (0, 2) :=
    fun h ↦ hiso_col2 0 (0, 0) h.symm
  have hnotSIDS : ¬ (X₁.boxProd X₂).IsSIDS
      ((({0} : Finset (Fin 2)) ×ˢ Finset.univ : Finset (Fin 2 × Fin 3)) : Set (Fin 2 × Fin 3)) :=
    fun hD ↦ (by decide : ((1, 2) : Fin 2 × Fin 3) ∉ ({0} : Finset (Fin 2)) ×ˢ Finset.univ)
      (mem_of_isSIDS_of_isIsolatedSIN hD (hiso_col2 1))
  have hcard_ne :
      (X₁.boxProd X₂).minSIDSCard ≠ min (Fintype.card (Fin 2)) (Fintype.card (Fin 3)) := by
    obtain ⟨D, hD, hDcard⟩ := (X₁.boxProd X₂).exists_isSIDS_card_eq_minSIDSCard
    have h02 : ((0, 2) : Fin 2 × Fin 3) ∈ D := mem_of_isSIDS_of_isIsolatedSIN hD (hiso_col2 0)
    have h12 : ((1, 2) : Fin 2 × Fin 3) ∈ D := mem_of_isSIDS_of_isIsolatedSIN hD (hiso_col2 1)
    have hge3 : 3 ≤ D.card := by
      by_contra hlt
      have hsub : ({(0, 2), (1, 2)} : Finset (Fin 2 × Fin 3)) ⊆ D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpair_card : ({(0, 2), (1, 2)} : Finset (Fin 2 × Fin 3)).card = 2 := by decide
      have heqD : D = {(0, 2), (1, 2)} :=
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      rw [heqD] at hD
      obtain ⟨w, hw, hsin⟩ := ((X₁.boxProd X₂).isSIDS_iff _).mp hD (0, 0) (by decide)
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hiso_col2 0 (0, 0) hsin.symm
      · exact hiso_col2 1 (0, 0) hsin.symm
    have hm : min (Fintype.card (Fin 2)) (Fintype.card (Fin 3)) = 2 := by decide
    omega
  exact ⟨hC₁, hC₂, hnt₁, hnt₂, ⟨by decide, by decide⟩, benchmarkEps2_pos, by simp [X₂, eps₂],
    hSIDS₁, hnotSIN, hnotSIDS, hcard_ne⟩

end Benchmark

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
