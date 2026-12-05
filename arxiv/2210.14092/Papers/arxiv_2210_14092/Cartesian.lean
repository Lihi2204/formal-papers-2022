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

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2210_14092.Cycles

/-!
# Cartesian Product of Fuzzy Incidence Graphs, Strong Pairs, and Effective Pairs

Formalization of the Cartesian product of fuzzy incidence graphs (`FIG`), its membership and
active-graph characterization API, preservation of strong fuzzy incidence graphs (`SFIG`) and
effective-pair graphs under Cartesian products, non-completeness on nontrivial factor vertex types,
and sufficient conditions for effective and strong pairs in the Cartesian product, verified under
standard Lean axioms.

## Main declarations

- **Cartesian product construction and API**:
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProdRhoFn`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProdPairMem`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_graph`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_eps`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_pairMem_iff`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_rho_fst`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_rho_snd`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_eta_fst`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_eta_snd`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_etaStar_iff`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_activeGraph_adj_iff`.
- **Structural and pair-strength properties**:
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsSFIG.boxProd`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.not_isCompleteFIG_boxProd`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.HasEffectivePairs.boxProd`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_isEffectivePair_of_eps_le`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_isStrongPair_of_eps_le`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_isEffectivePair_of_isEffectivePair`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.boxProd_isStrongPair_of_isEffectivePair`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Section 4:
- `\label{17}` (Definition): `FuzzyIncidenceGraph.boxProd`.
- `\label{19}` (Theorem): `FuzzyIncidenceGraph.IsSFIG.boxProd`.
- `\label{20}` (Remark): `FuzzyIncidenceGraph.not_isCompleteFIG_boxProd`.
- `\label{21}` (Proposition): `FuzzyIncidenceGraph.HasEffectivePairs.boxProd`.
- `\label{23}` (Proposition): `FuzzyIncidenceGraph.boxProd_isEffectivePair_of_eps_le`.
- `\label{24}` (Corollary): `FuzzyIncidenceGraph.boxProd_isStrongPair_of_eps_le`.
- `\label{25}` (Proposition): `FuzzyIncidenceGraph.boxProd_isEffectivePair_of_isEffectivePair`.
- `\label{26}` (Corollary): `FuzzyIncidenceGraph.boxProd_isStrongPair_of_isEffectivePair`.

## Formalization Notes

Remark `\label{20}` asserts unconditionally that a pair of non-adjacent vertices always exists in
the Cartesian product of two FIGs, which requires `[Nontrivial V₁] [Nontrivial V₂]` (if one factor
has a single vertex and the other is a complete FIG, the product is isomorphic to that complete
FIG). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

namespace FuzzyIncidenceGraph

/-! ### 1. Cartesian Product of Fuzzy Incidence Graphs -/

section BoxProdDef

variable {V₁ V₂ : Type*}

/-- Edge weight helper for the Cartesian product of two fuzzy incidence graphs. -/
noncomputable def boxProdRhoFn
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) (p q : V₁ × V₂) : ℝ := by
  classical
  exact if p.1 = q.1 then min (X₁.eps p.1) (X₂.rho s(p.2, q.2))
    else if p.2 = q.2 then min (X₁.rho s(p.1, q.1)) (X₂.eps p.2)
    else 0

lemma boxProdRhoFn_symm
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) (p q : V₁ × V₂) :
    boxProdRhoFn X₁ X₂ p q = boxProdRhoFn X₁ X₂ q p := by
  classical
  dsimp [boxProdRhoFn]
  by_cases h1 : p.1 = q.1
  · simp only [h1, ↓reduceIte]
    rw [Sym2.eq_swap]
  · have h1' : q.1 ≠ p.1 := Ne.symm h1
    by_cases h2 : p.2 = q.2
    · simp only [h1, h1', h2, ↓reduceIte]
      rw [Sym2.eq_swap]
    · have h2' : q.2 ≠ p.2 := Ne.symm h2
      simp only [h1, h1', h2, h2', ↓reduceIte]

/-- Directed incidence pair set for the Cartesian product of two fuzzy incidence graphs. -/
def boxProdPairMem
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) :
    Set (X₁.graph □ X₂.graph).Dart :=
  {d |
    (∃ ha : X₁.graph.Adj d.fst.1 d.snd.1, d.fst.2 = d.snd.2 ∧
      (⟨(d.fst.1, d.snd.1), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
      (⟨(d.snd.1, d.fst.1), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem) ∨
    (∃ hb : X₂.graph.Adj d.fst.2 d.snd.2, d.fst.1 = d.snd.1 ∧
      (⟨(d.fst.2, d.snd.2), hb⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
      (⟨(d.snd.2, d.fst.2), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem)}

/-- The Cartesian product $X_1 \square X_2$ of two fuzzy incidence graphs `X₁` and `X₂`. Its
underlying simple graph is the box product `X₁.graph □ X₂.graph`, vertex memberships are
$\min(\varepsilon_1(a), \varepsilon_2(b))$, edge memberships are
$\min(\varepsilon_1(a), \rho_2(b_1 b_2))$ on horizontal fibers and
$\min(\rho_1(a_1 a_2), \varepsilon_2(b))$ on vertical fibers, and directed incidence pair
memberships take the corresponding minima whenever both orientations of the factor edge lie in
`pairMem`. -/
noncomputable def boxProd
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) :
    FuzzyIncidenceGraph (V₁ × V₂) where
  graph := X₁.graph □ X₂.graph
  pairMem := boxProdPairMem X₁ X₂
  eps p := min (X₁.eps p.1) (X₂.eps p.2)
  rho := Sym2.lift ⟨boxProdRhoFn X₁ X₂, boxProdRhoFn_symm X₁ X₂⟩
  eta d := by
    classical
    exact if d ∈ boxProdPairMem X₁ X₂ then
      if h1 : d.fst.1 = d.snd.1 then
        min (X₁.eps d.fst.1)
          (X₂.eta ⟨(d.fst.2, d.snd.2),
            ((boxProd_adj.mp d.adj).resolve_left fun ⟨ha, _⟩ ↦
              X₁.graph.loopless.irrefl _ (h1 ▸ ha)).1⟩)
      else
        min (X₁.eta ⟨(d.fst.1, d.snd.1),
          ((boxProd_adj.mp d.adj).resolve_right fun ⟨_, h⟩ ↦ h1 h).1⟩)
          (X₂.eps d.fst.2)
    else 0
  eps_nonneg p := le_min (X₁.eps_nonneg p.1) (X₂.eps_nonneg p.2)
  eps_le_one p := (min_le_left _ _).trans (X₁.eps_le_one p.1)
  rho_nonneg e := by
    classical
    induction e with | h p q =>
    dsimp [boxProdRhoFn]
    split_ifs
    · exact le_min (X₁.eps_nonneg p.1) (X₂.rho_nonneg _)
    · exact le_min (X₁.rho_nonneg _) (X₂.eps_nonneg p.2)
    · exact le_rfl
  rho_eq_zero_of_notMem e he := by
    classical
    induction e with | h p q =>
    dsimp [boxProdRhoFn]
    split_ifs with h1 h2
    · have hnot : s(p.2, q.2) ∉ X₂.graph.edgeSet := fun hmem ↦
        he (boxProd_adj.mpr (Or.inr ⟨hmem, h1⟩))
      rw [X₂.rho_eq_zero_of_notMem _ hnot, min_eq_right (X₁.eps_nonneg p.1)]
    · have hnot : s(p.1, q.1) ∉ X₁.graph.edgeSet := fun hmem ↦
        he (boxProd_adj.mpr (Or.inl ⟨hmem, h2⟩))
      rw [X₁.rho_eq_zero_of_notMem _ hnot, min_eq_left (X₂.eps_nonneg p.2)]
    · rfl
  rho_le p q := by
    classical
    dsimp [boxProdRhoFn]
    split_ifs with h1 h2
    · refine le_min (le_min (min_le_left _ _) ?_) (le_min ?_ ?_)
      · exact (min_le_right _ _).trans (X₂.rho_le_eps_left p.2 q.2)
      · rw [← h1]; exact min_le_left _ _
      · exact (min_le_right _ _).trans (X₂.rho_le_eps_right p.2 q.2)
    · refine le_min (le_min ?_ (min_le_right _ _)) (le_min ?_ ?_)
      · exact (min_le_left _ _).trans (X₁.rho_le_eps_left p.1 q.1)
      · exact (min_le_left _ _).trans (X₁.rho_le_eps_right p.1 q.1)
      · rw [← h2]; exact min_le_right _ _
    · exact le_min (le_min (X₁.eps_nonneg _) (X₂.eps_nonneg _))
        (le_min (X₁.eps_nonneg _) (X₂.eps_nonneg _))
  eta_nonneg d := by
    classical
    split_ifs
    · exact le_min (X₁.eps_nonneg _) (X₂.eta_nonneg _)
    · exact le_min (X₁.eta_nonneg _) (X₂.eps_nonneg _)
    · exact le_rfl
  eta_eq_zero_of_notMem d hd := by
    classical
    simp only [hd, ↓reduceIte]
  eta_le d := by
    classical
    split_ifs with hd h1
    · refine le_min (le_min (min_le_left _ _) ?_) ?_
      · exact (min_le_right _ _).trans (X₂.eta_le_eps_fst _)
      · change _ ≤ boxProdRhoFn X₁ X₂ d.fst d.snd
        dsimp [boxProdRhoFn]
        simp only [h1, ↓reduceIte]
        exact min_le_min_left _ (X₂.eta_le_rho _)
    · have h2 : d.fst.2 = d.snd.2 :=
        ((boxProd_adj.mp d.adj).resolve_right fun ⟨_, h⟩ ↦ h1 h).2
      refine le_min (le_min ?_ (min_le_right _ _)) ?_
      · exact (min_le_left _ _).trans (X₁.eta_le_eps_fst _)
      · change _ ≤ boxProdRhoFn X₁ X₂ d.fst d.snd
        dsimp [boxProdRhoFn]
        simp only [h1, h2, ↓reduceIte]
        exact min_le_min_right _ (X₁.eta_le_rho _)
    · refine le_min (le_min (X₁.eps_nonneg _) (X₂.eps_nonneg _)) ?_
      change 0 ≤ boxProdRhoFn X₁ X₂ d.fst d.snd
      dsimp [boxProdRhoFn]
      split_ifs
      · exact le_min (X₁.eps_nonneg _) (X₂.rho_nonneg _)
      · exact le_min (X₁.rho_nonneg _) (X₂.eps_nonneg _)
      · exact le_rfl

variable (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂)

@[simp]
lemma boxProd_graph : (X₁.boxProd X₂).graph = X₁.graph □ X₂.graph := rfl

@[simp, grind =]
lemma boxProd_eps (p : V₁ × V₂) :
    (X₁.boxProd X₂).eps p = min (X₁.eps p.1) (X₂.eps p.2) := rfl

lemma boxProd_pairMem_iff (d : (X₁.boxProd X₂).graph.Dart) :
    d ∈ (X₁.boxProd X₂).pairMem ↔
      (∃ ha : X₁.graph.Adj d.fst.1 d.snd.1, d.fst.2 = d.snd.2 ∧
        (⟨(d.fst.1, d.snd.1), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
        (⟨(d.snd.1, d.fst.1), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem) ∨
      (∃ hb : X₂.graph.Adj d.fst.2 d.snd.2, d.fst.1 = d.snd.1 ∧
        (⟨(d.fst.2, d.snd.2), hb⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
        (⟨(d.snd.2, d.fst.2), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem) :=
  Iff.rfl

lemma boxProd_pairMem_fst_iff {a₁ a₂ : V₁} (ha : X₁.graph.Adj a₁ a₂) (b : V₂) :
    (⟨((a₁, b), (a₂, b)), boxProd_adj_left.mpr ha⟩ : (X₁.boxProd X₂).graph.Dart) ∈
        (X₁.boxProd X₂).pairMem ↔
      (⟨(a₁, a₂), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
        (⟨(a₂, a₁), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem := by
  rw [boxProd_pairMem_iff]
  constructor
  · rintro (⟨_, _, h1, h2⟩ | ⟨hb, _⟩)
    · exact ⟨h1, h2⟩
    · exact (X₂.graph.loopless.irrefl b hb).elim
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨ha, rfl, h1, h2⟩

lemma boxProd_pairMem_snd_iff (a : V₁) {b₁ b₂ : V₂} (hb : X₂.graph.Adj b₁ b₂) :
    (⟨((a, b₁), (a, b₂)), boxProd_adj_right.mpr hb⟩ : (X₁.boxProd X₂).graph.Dart) ∈
        (X₁.boxProd X₂).pairMem ↔
      (⟨(b₁, b₂), hb⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
        (⟨(b₂, b₁), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
  rw [boxProd_pairMem_iff]
  constructor
  · rintro (⟨ha, _⟩ | ⟨_, _, h1, h2⟩)
    · exact (X₁.graph.loopless.irrefl a ha).elim
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨hb, rfl, h1, h2⟩

@[simp]
lemma boxProd_rho_fst (a₁ a₂ : V₁) (b : V₂) :
    (X₁.boxProd X₂).rho s((a₁, b), (a₂, b)) = min (X₁.rho s(a₁, a₂)) (X₂.eps b) := by
  classical
  change boxProdRhoFn X₁ X₂ (a₁, b) (a₂, b) = _
  dsimp [boxProdRhoFn]
  by_cases ha : a₁ = a₂
  · subst ha
    have hnot₁ : s(a₁, a₁) ∉ X₁.graph.edgeSet := by simp
    have hnot₂ : s(b, b) ∉ X₂.graph.edgeSet := by simp
    simp only [↓reduceIte, X₁.rho_eq_zero_of_notMem _ hnot₁, X₂.rho_eq_zero_of_notMem _ hnot₂,
      min_eq_right (X₁.eps_nonneg a₁), min_eq_left (X₂.eps_nonneg b)]
  · simp only [ha, ↓reduceIte]

@[simp]
lemma boxProd_rho_snd (a : V₁) (b₁ b₂ : V₂) :
    (X₁.boxProd X₂).rho s((a, b₁), (a, b₂)) = min (X₁.eps a) (X₂.rho s(b₁, b₂)) := by
  classical
  change boxProdRhoFn X₁ X₂ (a, b₁) (a, b₂) = _
  dsimp [boxProdRhoFn]
  simp only [↓reduceIte]

lemma boxProd_rho_of_ne {a₁ a₂ : V₁} {b₁ b₂ : V₂} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (X₁.boxProd X₂).rho s((a₁, b₁), (a₂, b₂)) = 0 := by
  classical
  change boxProdRhoFn X₁ X₂ (a₁, b₁) (a₂, b₂) = 0
  dsimp [boxProdRhoFn]
  simp only [ha, hb, ↓reduceIte]

lemma boxProd_eta_of_mem_fst {d : (X₁.boxProd X₂).graph.Dart}
    (hd : d ∈ (X₁.boxProd X₂).pairMem) (ha : X₁.graph.Adj d.fst.1 d.snd.1) :
    (X₁.boxProd X₂).eta d = min (X₁.eta ⟨(d.fst.1, d.snd.1), ha⟩) (X₂.eps d.fst.2) := by
  classical
  have hne : d.fst.1 ≠ d.snd.1 := ha.ne
  change (if d ∈ boxProdPairMem X₁ X₂ then _ else 0) = _
  simp only [show d ∈ boxProdPairMem X₁ X₂ from hd, hne, ↓reduceIte, ↓reduceDIte]

lemma boxProd_eta_of_mem_snd {d : (X₁.boxProd X₂).graph.Dart}
    (hd : d ∈ (X₁.boxProd X₂).pairMem) (ha : d.fst.1 = d.snd.1)
    (hb : X₂.graph.Adj d.fst.2 d.snd.2) :
    (X₁.boxProd X₂).eta d = min (X₁.eps d.fst.1) (X₂.eta ⟨(d.fst.2, d.snd.2), hb⟩) := by
  classical
  change (if d ∈ boxProdPairMem X₁ X₂ then _ else 0) = _
  simp only [show d ∈ boxProdPairMem X₁ X₂ from hd, ha, ↓reduceIte, ↓reduceDIte]

lemma boxProd_eta_fst {a₁ a₂ : V₁} (ha : X₁.graph.Adj a₁ a₂) (b : V₂)
    (h1 : (⟨(a₁, a₂), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem)
    (h2 : (⟨(a₂, a₁), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem) :
    (X₁.boxProd X₂).eta ⟨((a₁, b), (a₂, b)), boxProd_adj_left.mpr ha⟩ =
      min (X₁.eta ⟨(a₁, a₂), ha⟩) (X₂.eps b) :=
  X₁.boxProd_eta_of_mem_fst X₂ ((X₁.boxProd_pairMem_fst_iff X₂ ha b).mpr ⟨h1, h2⟩) ha

lemma boxProd_eta_snd (a : V₁) {b₁ b₂ : V₂} (hb : X₂.graph.Adj b₁ b₂)
    (h1 : (⟨(b₁, b₂), hb⟩ : X₂.graph.Dart) ∈ X₂.pairMem)
    (h2 : (⟨(b₂, b₁), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem) :
    (X₁.boxProd X₂).eta ⟨((a, b₁), (a, b₂)), boxProd_adj_right.mpr hb⟩ =
      min (X₁.eps a) (X₂.eta ⟨(b₁, b₂), hb⟩) :=
  X₁.boxProd_eta_of_mem_snd X₂ ((X₁.boxProd_pairMem_snd_iff X₂ a hb).mpr ⟨h1, h2⟩) rfl hb

lemma boxProd_eta_le_fst {d : (X₁.boxProd X₂).graph.Dart}
    (ha : X₁.graph.Adj d.fst.1 d.snd.1) :
    (X₁.boxProd X₂).eta d ≤ min (X₁.eta ⟨(d.fst.1, d.snd.1), ha⟩) (X₂.eps d.fst.2) := by
  by_cases hd : d ∈ (X₁.boxProd X₂).pairMem
  · rw [X₁.boxProd_eta_of_mem_fst X₂ hd ha]
  · rw [(X₁.boxProd X₂).eta_eq_zero_of_notMem d hd]
    exact le_min (X₁.eta_nonneg _) (X₂.eps_nonneg _)

lemma boxProd_eta_le_snd {d : (X₁.boxProd X₂).graph.Dart}
    (ha : d.fst.1 = d.snd.1) (hb : X₂.graph.Adj d.fst.2 d.snd.2) :
    (X₁.boxProd X₂).eta d ≤ min (X₁.eps d.fst.1) (X₂.eta ⟨(d.fst.2, d.snd.2), hb⟩) := by
  by_cases hd : d ∈ (X₁.boxProd X₂).pairMem
  · rw [X₁.boxProd_eta_of_mem_snd X₂ hd ha hb]
  · rw [(X₁.boxProd X₂).eta_eq_zero_of_notMem d hd]
    exact le_min (X₁.eps_nonneg _) (X₂.eta_nonneg _)

lemma boxProd_etaStar_iff (d : (X₁.boxProd X₂).graph.Dart) :
    d ∈ (X₁.boxProd X₂).etaStar ↔
      (∃ ha : X₁.graph.Adj d.fst.1 d.snd.1, d.fst.2 = d.snd.2 ∧
        (⟨(d.fst.1, d.snd.1), ha⟩ : X₁.graph.Dart) ∈ X₁.etaStar ∧
        (⟨(d.snd.1, d.fst.1), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
        0 < X₂.eps d.fst.2) ∨
      (∃ hb : X₂.graph.Adj d.fst.2 d.snd.2, d.fst.1 = d.snd.1 ∧
        (⟨(d.fst.2, d.snd.2), hb⟩ : X₂.graph.Dart) ∈ X₂.etaStar ∧
        (⟨(d.snd.2, d.fst.2), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
        0 < X₁.eps d.fst.1) := by
  rw [mem_etaStar]
  constructor
  · intro hpos
    have hd : d ∈ (X₁.boxProd X₂).pairMem := (X₁.boxProd X₂).mem_pairMem_of_eta_pos hpos
    rcases (X₁.boxProd_pairMem_iff X₂ d).mp hd with ⟨ha, hb, _, h2⟩ | ⟨hb, ha, _, h2⟩
    · rw [X₁.boxProd_eta_of_mem_fst X₂ hd ha, lt_min_iff] at hpos
      exact Or.inl ⟨ha, hb, (X₁.mem_etaStar _).mpr hpos.1, h2, hpos.2⟩
    · rw [X₁.boxProd_eta_of_mem_snd X₂ hd ha hb, lt_min_iff] at hpos
      exact Or.inr ⟨hb, ha, (X₂.mem_etaStar _).mpr hpos.2, h2, hpos.1⟩
  · rintro (⟨ha, hb, h1, h2, heps⟩ | ⟨hb, ha, h1, h2, heps⟩)
    · have h1m : (⟨(d.fst.1, d.snd.1), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem :=
        X₁.etaStar_subset_pairMem h1
      have hd : d ∈ (X₁.boxProd X₂).pairMem :=
        (X₁.boxProd_pairMem_iff X₂ d).mpr (Or.inl ⟨ha, hb, h1m, h2⟩)
      rw [X₁.boxProd_eta_of_mem_fst X₂ hd ha, lt_min_iff]
      exact ⟨(X₁.mem_etaStar _).mp h1, heps⟩
    · have h1m : (⟨(d.fst.2, d.snd.2), hb⟩ : X₂.graph.Dart) ∈ X₂.pairMem :=
        X₂.etaStar_subset_pairMem h1
      have hd : d ∈ (X₁.boxProd X₂).pairMem :=
        (X₁.boxProd_pairMem_iff X₂ d).mpr (Or.inr ⟨hb, ha, h1m, h2⟩)
      rw [X₁.boxProd_eta_of_mem_snd X₂ hd ha hb, lt_min_iff]
      exact ⟨heps, (X₂.mem_etaStar _).mp h1⟩

lemma boxProd_etaStar_fst_iff {a₁ a₂ : V₁} (ha : X₁.graph.Adj a₁ a₂) (b : V₂) :
    (⟨((a₁, b), (a₂, b)), boxProd_adj_left.mpr ha⟩ : (X₁.boxProd X₂).graph.Dart) ∈
        (X₁.boxProd X₂).etaStar ↔
      (⟨(a₁, a₂), ha⟩ : X₁.graph.Dart) ∈ X₁.etaStar ∧
        (⟨(a₂, a₁), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧ 0 < X₂.eps b := by
  rw [boxProd_etaStar_iff]
  constructor
  · rintro (⟨_, _, h1, h2, he⟩ | ⟨hb, _⟩)
    · exact ⟨h1, h2, he⟩
    · exact (X₂.graph.loopless.irrefl b hb).elim
  · rintro ⟨h1, h2, he⟩
    exact Or.inl ⟨ha, rfl, h1, h2, he⟩

lemma boxProd_etaStar_snd_iff (a : V₁) {b₁ b₂ : V₂} (hb : X₂.graph.Adj b₁ b₂) :
    (⟨((a, b₁), (a, b₂)), boxProd_adj_right.mpr hb⟩ : (X₁.boxProd X₂).graph.Dart) ∈
        (X₁.boxProd X₂).etaStar ↔
      (⟨(b₁, b₂), hb⟩ : X₂.graph.Dart) ∈ X₂.etaStar ∧
        (⟨(b₂, b₁), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧ 0 < X₁.eps a := by
  rw [boxProd_etaStar_iff]
  constructor
  · rintro (⟨ha, _⟩ | ⟨_, _, h1, h2, he⟩)
    · exact (X₁.graph.loopless.irrefl a ha).elim
    · exact ⟨h1, h2, he⟩
  · rintro ⟨h1, h2, he⟩
    exact Or.inr ⟨hb, rfl, h1, h2, he⟩

lemma boxProd_activeGraph_adj_iff (x y : V₁ × V₂) :
    (X₁.boxProd X₂).activeGraph.Adj x y ↔
      (X₁.activeGraph.Adj x.1 y.1 ∧ x.2 = y.2 ∧ 0 < X₂.eps x.2) ∨
      (X₂.activeGraph.Adj x.2 y.2 ∧ x.1 = y.1 ∧ 0 < X₁.eps x.1) := by
  rw [activeGraph_adj_def]
  constructor
  · rintro ⟨hadj, h1, h2⟩
    rcases (X₁.boxProd_etaStar_iff X₂ _).mp h1 with
      ⟨ha, hb, h1a, _, he⟩ | ⟨hb, ha, h1b, _, he⟩
    · have h2a : (⟨(y.1, x.1), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.etaStar := by
        rcases (X₁.boxProd_etaStar_iff X₂ _).mp h2 with
          ⟨_, _, h2a', _, _⟩ | ⟨hb', _⟩
        · exact h2a'
        · exact (X₂.graph.loopless.irrefl _ (hb ▸ hb')).elim
      exact Or.inl ⟨(X₁.activeGraph_adj_def x.1 y.1).mpr ⟨ha, h1a, h2a⟩, hb, he⟩
    · have h2b : (⟨(y.2, x.2), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.etaStar := by
        rcases (X₁.boxProd_etaStar_iff X₂ _).mp h2 with
          ⟨ha', _⟩ | ⟨_, _, h2b', _, _⟩
        · exact (X₁.graph.loopless.irrefl _ (ha ▸ ha')).elim
        · exact h2b'
      exact Or.inr ⟨(X₂.activeGraph_adj_def x.2 y.2).mpr ⟨hb, h1b, h2b⟩, ha, he⟩
  · rintro (⟨hact, hb, he⟩ | ⟨hact, ha, he⟩)
    · obtain ⟨ha, h1a, h2a⟩ := (X₁.activeGraph_adj_def x.1 y.1).mp hact
      refine ⟨boxProd_adj.mpr (Or.inl ⟨ha, hb⟩), ?_, ?_⟩
      · exact (X₁.boxProd_etaStar_iff X₂ _).mpr
          (Or.inl ⟨ha, hb, h1a, X₁.etaStar_subset_pairMem h2a, he⟩)
      · exact (X₁.boxProd_etaStar_iff X₂ _).mpr
          (Or.inl ⟨ha.symm, hb.symm, h2a, X₁.etaStar_subset_pairMem h1a, hb ▸ he⟩)
    · obtain ⟨hb, h1b, h2b⟩ := (X₂.activeGraph_adj_def x.2 y.2).mp hact
      refine ⟨boxProd_adj.mpr (Or.inr ⟨hb, ha⟩), ?_, ?_⟩
      · exact (X₁.boxProd_etaStar_iff X₂ _).mpr
          (Or.inr ⟨hb, ha, h1b, X₂.etaStar_subset_pairMem h2b, he⟩)
      · exact (X₁.boxProd_etaStar_iff X₂ _).mpr
          (Or.inr ⟨hb.symm, ha.symm, h2b, X₂.etaStar_subset_pairMem h1b, ha ▸ he⟩)

end BoxProdDef

/-! ### 2. Strong Fuzzy Incidence Graphs and Effective Pairs in Cartesian Products -/

section SFIGAndEffective

variable {V₁ V₂ : Type*}

private lemma walkMinEta_eq_rec {V : Type*} (X : FuzzyIncidenceGraph V)
    {G : SimpleGraph V} (hle : G ≤ X.graph) {u v u' : V} (hu : u = u')
    (w : G.Walk u' v) :
    X.walkMinEta ((hu ▸ w).map (SimpleGraph.Hom.ofLE hle)) =
      X.walkMinEta (w.map (SimpleGraph.Hom.ofLE hle)) := by
  subst hu
  rfl

private noncomputable def projSndWalk
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {e₀ : Sym2 (V₁ × V₂)} {e₂ : Sym2 V₂} :
    ∀ {x y : V₁ × V₂}
      (q : ((X₁.boxProd X₂).activeGraph.deleteEdges {e₀}).Walk x y),
      (∀ e ∈ q.edges, Sym2.map Prod.snd e ≠ e₂) →
      (X₂.activeGraph.deleteEdges {e₂}).Walk x.2 y.2
  | _, _, .nil, _ => .nil
  | x, _, .cons h rest, hq => by
    classical
    have hrest : ∀ e ∈ rest.edges, Sym2.map Prod.snd e ≠ e₂ :=
      fun e he ↦ hq e (List.mem_cons_of_mem _ he)
    exact if h2 : x.2 = _ then
      h2 ▸ projSndWalk rest hrest
    else
      have hact : (X₁.boxProd X₂).activeGraph.Adj x _ := (deleteEdges_adj.mp h).1
      have hadj₂ : X₂.activeGraph.Adj x.2 _ := by
        rcases (X₁.boxProd_activeGraph_adj_iff X₂ x _).mp hact with
          ⟨_, heq, _⟩ | ⟨hadj₂, _, _⟩
        · exact (h2 heq).elim
        · exact hadj₂
      have hne₂ : s(x.2, _) ≠ e₂ := hq s(x, _) (List.mem_cons_self ..)
      .cons (deleteEdges_adj.mpr ⟨hadj₂, hne₂⟩) (projSndWalk rest hrest)

private lemma walkMinEta_le_projSndWalk
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {e₀ : Sym2 (V₁ × V₂)} {e₂ : Sym2 V₂} :
    ∀ {x y : V₁ × V₂}
      (q : ((X₁.boxProd X₂).activeGraph.deleteEdges {e₀}).Walk x y)
      (hq : ∀ e ∈ q.edges, Sym2.map Prod.snd e ≠ e₂),
      (X₁.boxProd X₂).walkMinEta
        (q.map (SimpleGraph.Hom.ofLE
          ((SimpleGraph.deleteEdges_le _).trans (X₁.boxProd X₂).activeGraph_le))) ≤
        X₂.walkMinEta
          ((projSndWalk q hq).map (SimpleGraph.Hom.ofLE
            ((SimpleGraph.deleteEdges_le _).trans X₂.activeGraph_le)))
  | _, _, .nil, _ => by
    rw [projSndWalk, Walk.map_nil, Walk.map_nil, walkMinEta_nil, walkMinEta_nil]
  | x, y, .cons h rest, hq => by
    classical
    rename_i v
    have hrest : ∀ e ∈ rest.edges, Sym2.map Prod.snd e ≠ e₂ :=
      fun e he ↦ hq e (List.mem_cons_of_mem _ he)
    have ih := walkMinEta_le_projSndWalk rest hrest
    rw [Walk.map_cons, walkMinEta_cons]
    by_cases h2 : x.2 = v.2
    · have hproj : projSndWalk (.cons h rest) hq = h2 ▸ projSndWalk rest hrest := by
        dsimp [projSndWalk]; simp only [h2, ↓reduceDIte]
      rw [hproj, walkMinEta_eq_rec (hu := h2)]
      exact (min_le_right _ _).trans ih
    · have hact : (X₁.boxProd X₂).activeGraph.Adj x v := (deleteEdges_adj.mp h).1
      have hx1 : x.1 = v.1 := by
        rcases (X₁.boxProd_activeGraph_adj_iff X₂ x v).mp hact with
          ⟨_, heq, _⟩ | ⟨_, heq, _⟩
        · exact (h2 heq).elim
        · exact heq
      have hadj₂ : X₂.activeGraph.Adj x.2 v.2 := by
        rcases (X₁.boxProd_activeGraph_adj_iff X₂ x v).mp hact with
          ⟨_, heq, _⟩ | ⟨hadj₂, _, _⟩
        · exact (h2 heq).elim
        · exact hadj₂
      have hne₂ : s(x.2, v.2) ≠ e₂ := hq s(x, v) (List.mem_cons_self ..)
      have hproj : projSndWalk (.cons h rest) hq =
          .cons (deleteEdges_adj.mpr ⟨hadj₂, hne₂⟩) (projSndWalk rest hrest) := by
        dsimp [projSndWalk]; simp only [h2, ↓reduceDIte]
      rw [hproj, Walk.map_cons, walkMinEta_cons]
      refine min_le_min ?_ ih
      rw [stepMinEta_def, stepMinEta_def]
      refine min_le_min ?_ ?_
      · exact (X₁.boxProd_eta_le_snd X₂ hx1 _).trans (min_le_right _ _)
      · exact (X₁.boxProd_eta_le_snd X₂ hx1.symm _).trans (min_le_right _ _)

private noncomputable def projFstWalk
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {e₀ : Sym2 (V₁ × V₂)} {e₁ : Sym2 V₁} :
    ∀ {x y : V₁ × V₂}
      (q : ((X₁.boxProd X₂).activeGraph.deleteEdges {e₀}).Walk x y),
      (∀ e ∈ q.edges, Sym2.map Prod.fst e ≠ e₁) →
      (X₁.activeGraph.deleteEdges {e₁}).Walk x.1 y.1
  | _, _, .nil, _ => .nil
  | x, _, .cons h rest, hq => by
    classical
    have hrest : ∀ e ∈ rest.edges, Sym2.map Prod.fst e ≠ e₁ :=
      fun e he ↦ hq e (List.mem_cons_of_mem _ he)
    exact if h1 : x.1 = _ then
      h1 ▸ projFstWalk rest hrest
    else
      have hact : (X₁.boxProd X₂).activeGraph.Adj x _ := (deleteEdges_adj.mp h).1
      have hadj₁ : X₁.activeGraph.Adj x.1 _ := by
        rcases (X₁.boxProd_activeGraph_adj_iff X₂ x _).mp hact with
          ⟨hadj₁, _, _⟩ | ⟨_, heq, _⟩
        · exact hadj₁
        · exact (h1 heq).elim
      have hne₁ : s(x.1, _) ≠ e₁ := hq s(x, _) (List.mem_cons_self ..)
      .cons (deleteEdges_adj.mpr ⟨hadj₁, hne₁⟩) (projFstWalk rest hrest)

private lemma walkMinEta_le_projFstWalk
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {e₀ : Sym2 (V₁ × V₂)} {e₁ : Sym2 V₁} :
    ∀ {x y : V₁ × V₂}
      (q : ((X₁.boxProd X₂).activeGraph.deleteEdges {e₀}).Walk x y)
      (hq : ∀ e ∈ q.edges, Sym2.map Prod.fst e ≠ e₁),
      (X₁.boxProd X₂).walkMinEta
        (q.map (SimpleGraph.Hom.ofLE
          ((SimpleGraph.deleteEdges_le _).trans (X₁.boxProd X₂).activeGraph_le))) ≤
        X₁.walkMinEta
          ((projFstWalk q hq).map (SimpleGraph.Hom.ofLE
            ((SimpleGraph.deleteEdges_le _).trans X₁.activeGraph_le)))
  | _, _, .nil, _ => by
    rw [projFstWalk, Walk.map_nil, Walk.map_nil, walkMinEta_nil, walkMinEta_nil]
  | x, y, .cons h rest, hq => by
    classical
    rename_i v
    have hrest : ∀ e ∈ rest.edges, Sym2.map Prod.fst e ≠ e₁ :=
      fun e he ↦ hq e (List.mem_cons_of_mem _ he)
    have ih := walkMinEta_le_projFstWalk rest hrest
    rw [Walk.map_cons, walkMinEta_cons]
    by_cases h1 : x.1 = v.1
    · have hproj : projFstWalk (.cons h rest) hq = h1 ▸ projFstWalk rest hrest := by
        dsimp [projFstWalk]; simp only [h1, ↓reduceDIte]
      rw [hproj, walkMinEta_eq_rec (hu := h1)]
      exact (min_le_right _ _).trans ih
    · have hact : (X₁.boxProd X₂).activeGraph.Adj x v := (deleteEdges_adj.mp h).1
      have hadj₁ : X₁.activeGraph.Adj x.1 v.1 := by
        rcases (X₁.boxProd_activeGraph_adj_iff X₂ x v).mp hact with
          ⟨hadj₁, _, _⟩ | ⟨_, heq, _⟩
        · exact hadj₁
        · exact (h1 heq).elim
      have hne₁ : s(x.1, v.1) ≠ e₁ := hq s(x, v) (List.mem_cons_self ..)
      have hproj : projFstWalk (.cons h rest) hq =
          .cons (deleteEdges_adj.mpr ⟨hadj₁, hne₁⟩) (projFstWalk rest hrest) := by
        dsimp [projFstWalk]; simp only [h1, ↓reduceDIte]
      rw [hproj, Walk.map_cons, walkMinEta_cons]
      refine min_le_min ?_ ih
      rw [stepMinEta_def, stepMinEta_def]
      refine min_le_min ?_ ?_
      · exact (X₁.boxProd_eta_le_fst X₂ _).trans (min_le_left _ _)
      · exact (X₁.boxProd_eta_le_fst X₂ _).trans (min_le_left _ _)

private lemma walkIncStrength_le_fst_of_isSFIG
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG)
    {d : (X₁.boxProd X₂).graph.Dart} (ha : X₁.graph.Adj d.fst.1 d.snd.1)
    (h1m : (⟨(d.fst.1, d.snd.1), ha⟩ : X₁.graph.Dart) ∈ X₁.etaStar)
    (p : ((X₁.boxProd X₂).activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    (X₁.boxProd X₂).walkIncStrength d p ≤ X₁.eta ⟨(d.fst.1, d.snd.1), ha⟩ := by
  classical
  let d₁ : X₁.graph.Dart := ⟨(d.fst.1, d.snd.1), ha⟩
  by_cases hhit : ∀ e ∈ p.edges, Sym2.map Prod.fst e ≠ d₁.edge
  · have hstrong : X₁.etaPrimeInfty d₁ ≤ X₁.eta d₁ :=
      (X₁.isStrongPair_iff_etaPrimeInfty_le d₁).mp (hX₁ d₁ h1m)
    have hwalk : (X₁.boxProd X₂).walkIncStrength d p ≤
        X₁.walkIncStrength d₁ (projFstWalk p hhit) := by
      rw [walkIncStrength_def, walkIncStrength_def]
      refine min_le_min (walkMinEta_le_projFstWalk p hhit) ?_
      exact (X₁.boxProd_eta_le_fst X₂ ha.symm).trans (min_le_left _ _)
    exact hwalk.trans ((X₁.walkIncStrength_walk_le_etaPrimeInfty _).trans hstrong)
  · push Not at hhit
    obtain ⟨e, he_mem, he_eq⟩ := hhit
    obtain ⟨q₀, hq₀, hq₀_edge⟩ := List.mem_map.mp he_mem
    let f := SimpleGraph.Hom.ofLE
      ((SimpleGraph.deleteEdges_le {d.edge}).trans (X₁.boxProd X₂).activeGraph_le)
    have hq_mem : f.mapDart q₀ ∈ (p.map f).darts := by
      rw [Walk.darts_map, List.mem_map]
      exact ⟨q₀, hq₀, rfl⟩
    have hq_fst :
        s((f.mapDart q₀).fst.1, (f.mapDart q₀).snd.1) = s(d.fst.1, d.snd.1) := by
      rw [← Sym2.map_mk (f := Prod.fst)]
      change Sym2.map Prod.fst q₀.edge = d₁.edge
      rw [Dart.edge] at hq₀_edge ⊢
      exact hq₀_edge ▸ he_eq
    rw [Sym2.eq_iff] at hq_fst
    rcases hq_fst with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · have ha' : X₁.graph.Adj (f.mapDart q₀).fst.1 (f.mapDart q₀).snd.1 := by
        rw [hfst, hsnd]; exact ha
      have hle : (X₁.boxProd X₂).eta (f.mapDart q₀) ≤ X₁.eta d₁ := by
        refine (X₁.boxProd_eta_le_fst X₂ ha').trans ((min_le_left _ _).trans ?_)
        simp only [d₁, hfst, hsnd, le_rfl]
      exact ((X₁.boxProd X₂).walkIncStrength_le_walkMinEta d p).trans
        (((X₁.boxProd X₂).walkMinEta_le_of_mem_darts hq_mem).trans hle)
    · have ha' : X₁.graph.Adj (f.mapDart q₀).snd.1 (f.mapDart q₀).fst.1 := by
        rw [hfst, hsnd]; exact ha
      have hle : (X₁.boxProd X₂).eta (f.mapDart q₀).symm ≤ X₁.eta d₁ := by
        refine (X₁.boxProd_eta_le_fst X₂ ha').trans ((min_le_left _ _).trans ?_)
        change X₁.eta ⟨((f.mapDart q₀).snd.1, (f.mapDart q₀).fst.1), ha'⟩ ≤ X₁.eta d₁
        simp only [d₁, hfst, hsnd, le_rfl]
      exact ((X₁.boxProd X₂).walkIncStrength_le_walkMinEta d p).trans
        (((X₁.boxProd X₂).walkMinEta_le_symm_of_mem_darts hq_mem).trans hle)

private lemma walkIncStrength_le_snd_of_isSFIG
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₂ : X₂.IsSFIG)
    {d : (X₁.boxProd X₂).graph.Dart} (ha : d.fst.1 = d.snd.1)
    (hb : X₂.graph.Adj d.fst.2 d.snd.2)
    (h1m : (⟨(d.fst.2, d.snd.2), hb⟩ : X₂.graph.Dart) ∈ X₂.etaStar)
    (p : ((X₁.boxProd X₂).activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    (X₁.boxProd X₂).walkIncStrength d p ≤ X₂.eta ⟨(d.fst.2, d.snd.2), hb⟩ := by
  classical
  let d₂ : X₂.graph.Dart := ⟨(d.fst.2, d.snd.2), hb⟩
  by_cases hhit : ∀ e ∈ p.edges, Sym2.map Prod.snd e ≠ d₂.edge
  · have hstrong : X₂.etaPrimeInfty d₂ ≤ X₂.eta d₂ :=
      (X₂.isStrongPair_iff_etaPrimeInfty_le d₂).mp (hX₂ d₂ h1m)
    have hwalk : (X₁.boxProd X₂).walkIncStrength d p ≤
        X₂.walkIncStrength d₂ (projSndWalk p hhit) := by
      rw [walkIncStrength_def, walkIncStrength_def]
      refine min_le_min (walkMinEta_le_projSndWalk p hhit) ?_
      exact (X₁.boxProd_eta_le_snd X₂ ha.symm hb.symm).trans (min_le_right _ _)
    exact hwalk.trans ((X₂.walkIncStrength_walk_le_etaPrimeInfty _).trans hstrong)
  · push Not at hhit
    obtain ⟨e, he_mem, he_eq⟩ := hhit
    obtain ⟨q₀, hq₀, hq₀_edge⟩ := List.mem_map.mp he_mem
    let f := SimpleGraph.Hom.ofLE
      ((SimpleGraph.deleteEdges_le {d.edge}).trans (X₁.boxProd X₂).activeGraph_le)
    have hq_mem : f.mapDart q₀ ∈ (p.map f).darts := by
      rw [Walk.darts_map, List.mem_map]
      exact ⟨q₀, hq₀, rfl⟩
    have hq_snd :
        s((f.mapDart q₀).fst.2, (f.mapDart q₀).snd.2) = s(d.fst.2, d.snd.2) := by
      rw [← Sym2.map_mk (f := Prod.snd)]
      change Sym2.map Prod.snd q₀.edge = d₂.edge
      rw [Dart.edge] at hq₀_edge ⊢
      exact hq₀_edge ▸ he_eq
    have hq_adj : (X₁.boxProd X₂).activeGraph.Adj q₀.fst q₀.snd :=
      (deleteEdges_adj.mp q₀.adj).1
    have hq_fst_eq : (f.mapDart q₀).fst.1 = (f.mapDart q₀).snd.1 := by
      rcases (X₁.boxProd_activeGraph_adj_iff X₂ q₀.fst q₀.snd).mp hq_adj with
        ⟨_, h2, _⟩ | ⟨_, h1, _⟩
      · exfalso
        have hs : s(q₀.fst.2, q₀.fst.2) = s(d.fst.2, d.snd.2) := by
          have hq_snd' : s(q₀.fst.2, q₀.snd.2) = s(d.fst.2, d.snd.2) := hq_snd
          simpa [h2] using hq_snd'
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact hb.ne (h1.symm.trans h2')
        · exact hb.ne (h2'.symm.trans h1)
      · exact h1
    rw [Sym2.eq_iff] at hq_snd
    rcases hq_snd with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · have hb' : X₂.graph.Adj (f.mapDart q₀).fst.2 (f.mapDart q₀).snd.2 := by
        rw [hfst, hsnd]; exact hb
      have hle : (X₁.boxProd X₂).eta (f.mapDart q₀) ≤ X₂.eta d₂ := by
        refine (X₁.boxProd_eta_le_snd X₂ hq_fst_eq hb').trans
          ((min_le_right _ _).trans ?_)
        simp only [d₂, hfst, hsnd, le_rfl]
      exact ((X₁.boxProd X₂).walkIncStrength_le_walkMinEta d p).trans
        (((X₁.boxProd X₂).walkMinEta_le_of_mem_darts hq_mem).trans hle)
    · have hb' : X₂.graph.Adj (f.mapDart q₀).snd.2 (f.mapDart q₀).fst.2 := by
        rw [hfst, hsnd]; exact hb
      have hle : (X₁.boxProd X₂).eta (f.mapDart q₀).symm ≤ X₂.eta d₂ := by
        refine (X₁.boxProd_eta_le_snd X₂ hq_fst_eq.symm hb').trans
          ((min_le_right _ _).trans ?_)
        change X₂.eta ⟨((f.mapDart q₀).snd.2, (f.mapDart q₀).fst.2), hb'⟩ ≤ X₂.eta d₂
        simp only [d₂, hfst, hsnd, le_rfl]
      exact ((X₁.boxProd X₂).walkIncStrength_le_walkMinEta d p).trans
        (((X₁.boxProd X₂).walkMinEta_le_symm_of_mem_darts hq_mem).trans hle)

/-- The Cartesian product of two strong fuzzy incidence graphs (`SFIG`) is a strong fuzzy
incidence graph. -/
theorem IsSFIG.boxProd {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG) : (X₁.boxProd X₂).IsSFIG := by
  intro d hd
  rw [(X₁.boxProd X₂).isStrongPair_iff_etaPrimeInfty_le,
    (X₁.boxProd X₂).etaPrimeInfty_le_iff ((X₁.boxProd X₂).eta_nonneg d)]
  intro p _ _
  have hmem : d ∈ (X₁.boxProd X₂).pairMem := (X₁.boxProd X₂).etaStar_subset_pairMem hd
  rcases (X₁.boxProd_etaStar_iff X₂ d).mp hd with
    ⟨ha, hb, h1m, _, _⟩ | ⟨hb, ha, h1m, _, _⟩
  · rw [X₁.boxProd_eta_of_mem_fst X₂ hmem ha]
    refine le_min (walkIncStrength_le_fst_of_isSFIG hX₁ ha h1m p) ?_
    calc
      (X₁.boxProd X₂).walkIncStrength d p ≤ (X₁.boxProd X₂).eta d.symm :=
        (X₁.boxProd X₂).walkIncStrength_le_eta_symm d p
      _ ≤ (X₁.boxProd X₂).eps d.symm.fst := (X₁.boxProd X₂).eta_le_eps_fst d.symm
      _ ≤ X₂.eps d.fst.2 := by
        rw [Dart.fst_symm, boxProd_eps, ← hb]
        exact min_le_right _ _
  · rw [X₁.boxProd_eta_of_mem_snd X₂ hmem ha hb]
    refine le_min ?_ (walkIncStrength_le_snd_of_isSFIG hX₂ ha hb h1m p)
    calc
      (X₁.boxProd X₂).walkIncStrength d p ≤ (X₁.boxProd X₂).eta d.symm :=
        (X₁.boxProd X₂).walkIncStrength_le_eta_symm d p
      _ ≤ (X₁.boxProd X₂).eps d.symm.fst := (X₁.boxProd X₂).eta_le_eps_fst d.symm
      _ ≤ X₁.eps d.fst.1 := by
        rw [Dart.fst_symm, boxProd_eps, ← ha]
        exact min_le_left _ _

/-- The Cartesian product of two fuzzy incidence graphs on nontrivial vertex types is never a
complete fuzzy incidence graph (`CFIG`), because diagonal pairs `(a₁, b₁)` and `(a₂, b₂)` with
`a₁ ≠ a₂` and `b₁ ≠ b₂` are never adjacent in `X₁.graph □ X₂.graph`. -/
theorem not_isCompleteFIG_boxProd [Nontrivial V₁] [Nontrivial V₂]
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) :
    ¬ (X₁.boxProd X₂).IsCompleteFIG := by
  intro hC
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne V₁
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne V₂
  have hne : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ ha (congrArg Prod.fst h)
  have hadj : (X₁.boxProd X₂).graph.Adj (a₁, b₁) (a₂, b₂) :=
    ((X₁.boxProd X₂).isCompleteFIG_iff.mp hC).1 ▸ hne
  rw [boxProd_graph, boxProd_adj] at hadj
  rcases hadj with ⟨_, h⟩ | ⟨_, h⟩
  · exact hb h
  · exact ha h

/-- If both factor fuzzy incidence graphs have effective pairs, then their Cartesian product also
has effective pairs. -/
theorem HasEffectivePairs.boxProd {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.HasEffectivePairs) (hX₂ : X₂.HasEffectivePairs) :
    (X₁.boxProd X₂).HasEffectivePairs := by
  intro d hd
  refine ⟨hd, ?_⟩
  rcases (X₁.boxProd_pairMem_iff X₂ d).mp hd with
    ⟨ha, hb, h1, _⟩ | ⟨hb, ha, h1, _⟩
  · have heff : X₁.eta ⟨(d.fst.1, d.snd.1), ha⟩ =
        min (X₁.eps d.fst.1) (X₁.rho s(d.fst.1, d.snd.1)) := (hX₁ _ h1).2
    have hrho : (X₁.boxProd X₂).rho d.edge =
        min (X₁.rho s(d.fst.1, d.snd.1)) (X₂.eps d.fst.2) := by
      rw [Dart.edge]
      conv_lhs => rhs; rw [show d.snd = (d.snd.1, d.fst.2) from Prod.ext rfl hb.symm]
      exact X₁.boxProd_rho_fst X₂ d.fst.1 d.snd.1 d.fst.2
    rw [X₁.boxProd_eta_of_mem_fst X₂ hd ha, heff, boxProd_eps, hrho]
    simp only [min_assoc]
    rw [min_left_comm (X₂.eps d.fst.2) _ (X₂.eps d.fst.2), min_self]
  · have heff : X₂.eta ⟨(d.fst.2, d.snd.2), hb⟩ =
        min (X₂.eps d.fst.2) (X₂.rho s(d.fst.2, d.snd.2)) := (hX₂ _ h1).2
    have hrho : (X₁.boxProd X₂).rho d.edge =
        min (X₁.eps d.fst.1) (X₂.rho s(d.fst.2, d.snd.2)) := by
      rw [Dart.edge]
      conv_lhs => rhs; rw [show d.snd = (d.fst.1, d.snd.2) from Prod.ext ha.symm rfl]
      exact X₁.boxProd_rho_snd X₂ d.fst.1 d.fst.2 d.snd.2
    rw [X₁.boxProd_eta_of_mem_snd X₂ hd ha hb, heff, boxProd_eps, hrho]
    simp only [min_assoc, min_left_comm]
    rw [← min_assoc (X₁.eps d.fst.1) (X₁.eps d.fst.1), min_self]

/-- If both directed pairs on an edge `a₁a₂` of `X₁` lie in `pairMem` and have weight at least
`X₂.eps v`, then the corresponding horizontal pairs `(a₁, v)-(a₂, v)` in `X₁.boxProd X₂` are
effective. -/
theorem boxProd_isEffectivePair_of_eps_le
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂)
    {a₁ a₂ : V₁} (h : X₁.graph.Adj a₁ a₂) (v : V₂)
    (hm₁ : (⟨(a₁, a₂), h⟩ : X₁.graph.Dart) ∈ X₁.pairMem)
    (hm₂ : (⟨(a₂, a₁), h.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem)
    (hle₁ : X₂.eps v ≤ X₁.eta ⟨(a₁, a₂), h⟩)
    (hle₂ : X₂.eps v ≤ X₁.eta ⟨(a₂, a₁), h.symm⟩) :
    (X₁.boxProd X₂).IsEffectivePair
        ⟨((a₁, v), (a₂, v)), boxProd_adj_left.mpr h⟩ ∧
      (X₁.boxProd X₂).IsEffectivePair
        ⟨((a₂, v), (a₁, v)), boxProd_adj_left.mpr h.symm⟩ := by
  have hmem₁ : (⟨((a₁, v), (a₂, v)), boxProd_adj_left.mpr h⟩ :
      (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).pairMem :=
    (X₁.boxProd_pairMem_fst_iff X₂ h v).mpr ⟨hm₁, hm₂⟩
  have hmem₂ : (⟨((a₂, v), (a₁, v)), boxProd_adj_left.mpr h.symm⟩ :
      (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).pairMem :=
    (X₁.boxProd_pairMem_fst_iff X₂ h.symm v).mpr ⟨hm₂, hm₁⟩
  have hle_rho : X₂.eps v ≤ X₁.rho s(a₁, a₂) :=
    hle₁.trans (X₁.eta_le_rho ⟨(a₁, a₂), h⟩)
  have hle_eps₁ : X₂.eps v ≤ X₁.eps a₁ :=
    hle₁.trans (X₁.eta_le_eps_fst ⟨(a₁, a₂), h⟩)
  have hle_eps₂ : X₂.eps v ≤ X₁.eps a₂ :=
    hle₂.trans (X₁.eta_le_eps_fst ⟨(a₂, a₁), h.symm⟩)
  refine ⟨⟨hmem₁, ?_⟩, ⟨hmem₂, ?_⟩⟩
  · rw [X₁.boxProd_eta_fst X₂ h v hm₁ hm₂, min_eq_right hle₁, boxProd_eps, Dart.edge,
      X₁.boxProd_rho_fst X₂ a₁ a₂ v, min_eq_right hle_eps₁, min_eq_right hle_rho, min_self]
  · rw [X₁.boxProd_eta_fst X₂ h.symm v hm₂ hm₁, min_eq_right hle₂, boxProd_eps, Dart.edge,
      X₁.boxProd_rho_fst X₂ a₂ a₁ v, Sym2.eq_swap, min_eq_right hle_eps₂,
      min_eq_right hle_rho, min_self]

/-- Under the hypotheses of `boxProd_isEffectivePair_of_eps_le`, both horizontal pairs
`(a₁, v)-(a₂, v)` in `X₁.boxProd X₂` are strong pairs. -/
theorem boxProd_isStrongPair_of_eps_le
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂)
    {a₁ a₂ : V₁} (h : X₁.graph.Adj a₁ a₂) (v : V₂)
    (hm₁ : (⟨(a₁, a₂), h⟩ : X₁.graph.Dart) ∈ X₁.pairMem)
    (hm₂ : (⟨(a₂, a₁), h.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem)
    (hle₁ : X₂.eps v ≤ X₁.eta ⟨(a₁, a₂), h⟩)
    (hle₂ : X₂.eps v ≤ X₁.eta ⟨(a₂, a₁), h.symm⟩) :
    (X₁.boxProd X₂).IsStrongPair
        ⟨((a₁, v), (a₂, v)), boxProd_adj_left.mpr h⟩ ∧
      (X₁.boxProd X₂).IsStrongPair
        ⟨((a₂, v), (a₁, v)), boxProd_adj_left.mpr h.symm⟩ :=
  let hEff := X₁.boxProd_isEffectivePair_of_eps_le X₂ h v hm₁ hm₂ hle₁ hle₂
  ⟨hEff.1.isStrongPair, hEff.2.isStrongPair⟩

/-- If both directed pairs on an edge `a₁a₂` of `X₁` are effective in `X₁`, then for every
`v : V₂`, the corresponding horizontal pairs `(a₁, v)-(a₂, v)` in `X₁.boxProd X₂` are effective.
-/
theorem boxProd_isEffectivePair_of_isEffectivePair
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂)
    {a₁ a₂ : V₁} (h : X₁.graph.Adj a₁ a₂) (v : V₂)
    (he₁ : X₁.IsEffectivePair ⟨(a₁, a₂), h⟩)
    (he₂ : X₁.IsEffectivePair ⟨(a₂, a₁), h.symm⟩) :
    (X₁.boxProd X₂).IsEffectivePair
        ⟨((a₁, v), (a₂, v)), boxProd_adj_left.mpr h⟩ ∧
      (X₁.boxProd X₂).IsEffectivePair
        ⟨((a₂, v), (a₁, v)), boxProd_adj_left.mpr h.symm⟩ := by
  have hmem₁ : (⟨((a₁, v), (a₂, v)), boxProd_adj_left.mpr h⟩ :
      (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).pairMem :=
    (X₁.boxProd_pairMem_fst_iff X₂ h v).mpr ⟨he₁.1, he₂.1⟩
  have hmem₂ : (⟨((a₂, v), (a₁, v)), boxProd_adj_left.mpr h.symm⟩ :
      (X₁.boxProd X₂).graph.Dart) ∈ (X₁.boxProd X₂).pairMem :=
    (X₁.boxProd_pairMem_fst_iff X₂ h.symm v).mpr ⟨he₂.1, he₁.1⟩
  refine ⟨⟨hmem₁, ?_⟩, ⟨hmem₂, ?_⟩⟩
  · rw [X₁.boxProd_eta_fst X₂ h v he₁.1 he₂.1, he₁.2, boxProd_eps, Dart.edge]
    change _ = min (min (X₁.eps a₁) (X₂.eps v)) ((X₁.boxProd X₂).rho s((a₁, v), (a₂, v)))
    rw [X₁.boxProd_rho_fst X₂ a₁ a₂ v]
    change min (min (X₁.eps a₁) (X₁.rho s(a₁, a₂))) (X₂.eps v) =
      min (min (X₁.eps a₁) (X₂.eps v)) (min (X₁.rho s(a₁, a₂)) (X₂.eps v))
    simp only [min_assoc]
    rw [min_left_comm (X₂.eps v), min_self]
  · rw [X₁.boxProd_eta_fst X₂ h.symm v he₂.1 he₁.1, he₂.2, boxProd_eps, Dart.edge]
    change _ = min (min (X₁.eps a₂) (X₂.eps v)) ((X₁.boxProd X₂).rho s((a₂, v), (a₁, v)))
    rw [X₁.boxProd_rho_fst X₂ a₂ a₁ v]
    change min (min (X₁.eps a₂) (X₁.rho s(a₂, a₁))) (X₂.eps v) =
      min (min (X₁.eps a₂) (X₂.eps v)) (min (X₁.rho s(a₂, a₁)) (X₂.eps v))
    simp only [min_assoc]
    rw [min_left_comm (X₂.eps v), min_self]

/-- If both directed pairs on an edge `a₁a₂` of `X₁` are effective in `X₁`, then for every
`v : V₂`, the corresponding horizontal pairs `(a₁, v)-(a₂, v)` in `X₁.boxProd X₂` are strong. -/
theorem boxProd_isStrongPair_of_isEffectivePair
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂)
    {a₁ a₂ : V₁} (h : X₁.graph.Adj a₁ a₂) (v : V₂)
    (he₁ : X₁.IsEffectivePair ⟨(a₁, a₂), h⟩)
    (he₂ : X₁.IsEffectivePair ⟨(a₂, a₁), h.symm⟩) :
    (X₁.boxProd X₂).IsStrongPair
        ⟨((a₁, v), (a₂, v)), boxProd_adj_left.mpr h⟩ ∧
      (X₁.boxProd X₂).IsStrongPair
        ⟨((a₂, v), (a₁, v)), boxProd_adj_left.mpr h.symm⟩ :=
  let hEff := X₁.boxProd_isEffectivePair_of_isEffectivePair X₂ h v he₁ he₂
  ⟨hEff.1.isStrongPair, hEff.2.isStrongPair⟩

end SFIGAndEffective

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
