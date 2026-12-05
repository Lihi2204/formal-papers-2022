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

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2210_14092.Domination
public import Papers.arxiv_2210_14092.Cycles
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Composition of Fuzzy Incidence Graphs and Strong Incidence Domination

Formalization of the composition (lexicographic product)
$\tilde{\mathscr{X}}_1[\tilde{\mathscr{X}}_2]$ of fuzzy incidence graphs (`FIG`), its membership
and active-graph API, the $K_2[P_3]$ counterexample showing that the composition of two strong
fuzzy incidence graphs (`SFIG`) need not be strong, the sufficient pair-weight separation theorem
for `SFIG` preservation, strong incidence dominating sets (`SIDS`) and upper bounds on `sidn` in
compositions, and preservation of complete fuzzy incidence graphs (`CFIG`), verified under standard
Lean axioms.

## Main declarations

- **Composition construction and API**: `FuzzyIncidenceGraph.lexProdRhoFn`,
  `FuzzyIncidenceGraph.lexProdPairMem`, `FuzzyIncidenceGraph.lexProd`,
  `FuzzyIncidenceGraph.lexProd_graph`, `FuzzyIncidenceGraph.lexProd_eps`,
  `FuzzyIncidenceGraph.lexProd_pairMem_iff`, `FuzzyIncidenceGraph.lexProd_rho_same_fst`,
  `FuzzyIncidenceGraph.lexProd_rho_of_ne_fst_same_snd`,
  `FuzzyIncidenceGraph.lexProd_rho_of_ne_fst_ne_snd`, `FuzzyIncidenceGraph.lexProd_eta_same_fst`,
  `FuzzyIncidenceGraph.lexProd_eta_of_ne_fst_same_snd`,
  `FuzzyIncidenceGraph.lexProd_eta_of_ne_fst_ne_snd`, `FuzzyIncidenceGraph.lexProd_etaStar_iff`,
  `FuzzyIncidenceGraph.lexProd_activeGraph_adj_iff`.
- **Counterexample, `SFIG` criterion, `SIDS` bounds, and `CFIG` preservation**:
  `FuzzyIncidenceGraph.exam37Left`, `FuzzyIncidenceGraph.exam37Right`,
  `FuzzyIncidenceGraph.exam37Cycle`, `FuzzyIncidenceGraph.lexProd_not_isSFIG_counterexample`,
  `FuzzyIncidenceGraph.IsSFIG.lexProd_of_eta_le`, `FuzzyIncidenceGraph.lexProd_isSIDS_prod`,
  `FuzzyIncidenceGraph.lexProd_isSIDS_and_sidn_le`,
  `FuzzyIncidenceGraph.lexProd_isSIDS_and_sidn_le_of_eta_le`,
  `FuzzyIncidenceGraph.lexProd_eps_zero_not_isSIDS_prod`,
  `FuzzyIncidenceGraph.HasEffectivePairs.lexProd`, `FuzzyIncidenceGraph.IsCompleteFIG.lexProd`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Section 6:
- `\label{35}` (Definition): `FuzzyIncidenceGraph.lexProd`.
- `\label{36}` (Remark) and `\label{37}` (Example, Fig. 5): `FuzzyIncidenceGraph.exam37Left`,
  `FuzzyIncidenceGraph.exam37Right`, `FuzzyIncidenceGraph.exam37Cycle`,
  `FuzzyIncidenceGraph.lexProd_not_isSFIG_counterexample`.
- `\label{38}` (Theorem): `FuzzyIncidenceGraph.IsSFIG.lexProd_of_eta_le`.
- `\label{39}` (Theorem): `FuzzyIncidenceGraph.lexProd_isSIDS_prod`,
  `FuzzyIncidenceGraph.lexProd_isSIDS_and_sidn_le`.
- `\label{40}` (Corollary): `FuzzyIncidenceGraph.lexProd_isSIDS_and_sidn_le_of_eta_le`.
- `\label{41}` (Proposition): `FuzzyIncidenceGraph.IsCompleteFIG.lexProd`.

## Formalization Notes

In Theorem `\label{39}` and Corollary `\label{40}`, showing that $D_1 \times D_2$ is an `SIDS` of
$\tilde{\mathscr{X}}_1[\tilde{\mathscr{X}}_2]$ requires positive vertex memberships in both factors
(`∀ a, 0 < X₁.eps a` and `∀ b, 0 < X₂.eps b`), witnessed by `lexProd_eps_zero_not_isSIDS_prod`. In
Case 3 of Theorem `\label{39}` ($u \notin D_1$, $v \notin D_2$), the proof writes $(u', v)$ instead
of choosing $v' \in D_2$ dominating $v$ and using $(u', v') \in D_1 \times D_2$. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

namespace FuzzyIncidenceGraph

/-! ### 1. Composition (Lexicographic Product) of Fuzzy Incidence Graphs -/

section LexProdDef

variable {V₁ V₂ : Type*}

/-- Edge weight helper for the composition (lexicographic product) of two fuzzy incidence graphs. -/
noncomputable def lexProdRhoFn
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) (p q : V₁ × V₂) : ℝ := by
  classical
  exact if p.1 = q.1 then min (X₁.eps p.1) (X₂.rho s(p.2, q.2))
    else min (X₁.rho s(p.1, q.1)) (min (X₂.eps p.2) (X₂.eps q.2))

lemma lexProdRhoFn_symm
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) (p q : V₁ × V₂) :
    lexProdRhoFn X₁ X₂ p q = lexProdRhoFn X₁ X₂ q p := by
  classical
  dsimp [lexProdRhoFn]; by_cases h1 : p.1 = q.1
  · simp only [h1, ↓reduceIte]; rw [Sym2.eq_swap]
  · simp only [h1, Ne.symm h1, ↓reduceIte]; rw [Sym2.eq_swap, min_comm (X₂.eps p.2) (X₂.eps q.2)]

/-- Directed incidence pair set for the composition of two fuzzy incidence graphs. -/
def lexProdPairMem (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) :
    Set (X₁.graph.lexProd X₂.graph).Dart :=
  {d |
    (∃ ha : X₁.graph.Adj d.fst.1 d.snd.1,
      (⟨(d.fst.1, d.snd.1), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
      (⟨(d.snd.1, d.fst.1), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem) ∨
    (∃ hb : X₂.graph.Adj d.fst.2 d.snd.2, d.fst.1 = d.snd.1 ∧
      (⟨(d.fst.2, d.snd.2), hb⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
      (⟨(d.snd.2, d.fst.2), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem)}

/-- The composition (lexicographic product) $\tilde{\mathscr{X}}_1[\tilde{\mathscr{X}}_2]$ of two
fuzzy incidence graphs `X₁` and `X₂`, built over `X₁.graph.lexProd X₂.graph`. -/
noncomputable def lexProd (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) :
    FuzzyIncidenceGraph (V₁ × V₂) where
  graph := X₁.graph.lexProd X₂.graph
  pairMem := lexProdPairMem X₁ X₂
  eps p := min (X₁.eps p.1) (X₂.eps p.2)
  rho := Sym2.lift ⟨lexProdRhoFn X₁ X₂, lexProdRhoFn_symm X₁ X₂⟩
  eta d := by
    classical
    exact if d ∈ lexProdPairMem X₁ X₂ then
      if h1 : d.fst.1 = d.snd.1 then
        min (X₁.eps d.fst.1) (X₂.eta ⟨(d.fst.2, d.snd.2),
          ((lexProd_adj.mp d.adj).resolve_left fun ha ↦ X₁.graph.loopless.irrefl _ (h1 ▸ ha)).2⟩)
      else
        min (X₁.eta ⟨(d.fst.1, d.snd.1),
          (lexProd_adj.mp d.adj).resolve_right fun ⟨h, _⟩ ↦ h1 h⟩)
          (min (X₂.eps d.fst.2) (X₂.eps d.snd.2))
    else 0
  eps_nonneg p := le_min (X₁.eps_nonneg p.1) (X₂.eps_nonneg p.2)
  eps_le_one p := (min_le_left _ _).trans (X₁.eps_le_one p.1)
  rho_nonneg e := by
    classical
    induction e with | h p q =>
    change 0 ≤ lexProdRhoFn X₁ X₂ p q; dsimp [lexProdRhoFn]; split_ifs
    · exact le_min (X₁.eps_nonneg p.1) (X₂.rho_nonneg _)
    · exact le_min (X₁.rho_nonneg _) (le_min (X₂.eps_nonneg _) (X₂.eps_nonneg _))
  rho_eq_zero_of_notMem e he := by
    classical
    induction e with | h p q =>
    change lexProdRhoFn X₁ X₂ p q = 0; dsimp [lexProdRhoFn]; split_ifs with h1
    · rw [X₂.rho_eq_zero_of_notMem _ (fun hm ↦ he (lexProd_adj.mpr (Or.inr ⟨h1, hm⟩))),
        min_eq_right (X₁.eps_nonneg p.1)]
    · rw [X₁.rho_eq_zero_of_notMem _ (fun hm ↦ he (lexProd_adj.mpr (Or.inl hm))),
        min_eq_left (le_min (X₂.eps_nonneg _) (X₂.eps_nonneg _))]
  rho_le p q := by
    classical
    change lexProdRhoFn X₁ X₂ p q ≤ _; dsimp [lexProdRhoFn]; split_ifs with h1
    · exact le_min (le_min (min_le_left _ _) ((min_le_right _ _).trans (X₂.rho_le_eps_left _ _)))
        (le_min (h1 ▸ min_le_left _ _) ((min_le_right _ _).trans (X₂.rho_le_eps_right _ _)))
    · exact le_min (min_le_min (X₁.rho_le_eps_left _ _) (min_le_left _ _))
        (min_le_min (X₁.rho_le_eps_right _ _) (min_le_right _ _))
  eta_nonneg _ := by
    classical split_ifs
    · exact le_min (X₁.eps_nonneg _) (X₂.eta_nonneg _)
    · exact le_min (X₁.eta_nonneg _) (le_min (X₂.eps_nonneg _) (X₂.eps_nonneg _))
    · exact le_rfl
  eta_eq_zero_of_notMem _ hd := by classical simp only [hd, ↓reduceIte]
  eta_le d := by
    classical split_ifs with hd h1
    · refine le_min (min_le_min le_rfl (X₂.eta_le_eps_fst _)) ?_
      change _ ≤ lexProdRhoFn X₁ X₂ d.fst d.snd; dsimp [lexProdRhoFn]; simp only [h1, ↓reduceIte]
      exact min_le_min_left _ (X₂.eta_le_rho _)
    · refine le_min (min_le_min (X₁.eta_le_eps_fst _) (min_le_left _ _)) ?_
      change _ ≤ lexProdRhoFn X₁ X₂ d.fst d.snd; dsimp [lexProdRhoFn]; simp only [h1, ↓reduceIte]
      exact min_le_min_right _ (X₁.eta_le_rho _)
    · refine le_min (le_min (X₁.eps_nonneg _) (X₂.eps_nonneg _)) ?_
      change 0 ≤ lexProdRhoFn X₁ X₂ d.fst d.snd; dsimp [lexProdRhoFn]; split_ifs
      · exact le_min (X₁.eps_nonneg _) (X₂.rho_nonneg _)
      · exact le_min (X₁.rho_nonneg _) (le_min (X₂.eps_nonneg _) (X₂.eps_nonneg _))

variable (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂)

@[simp] lemma lexProd_graph : (X₁.lexProd X₂).graph = X₁.graph.lexProd X₂.graph := rfl

@[simp, grind =]
lemma lexProd_eps (p : V₁ × V₂) : (X₁.lexProd X₂).eps p = min (X₁.eps p.1) (X₂.eps p.2) := rfl

lemma lexProd_pairMem_iff (d : (X₁.lexProd X₂).graph.Dart) :
    d ∈ (X₁.lexProd X₂).pairMem ↔
      (∃ ha : X₁.graph.Adj d.fst.1 d.snd.1,
        (⟨(d.fst.1, d.snd.1), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
        (⟨(d.snd.1, d.fst.1), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem) ∨
      (∃ hb : X₂.graph.Adj d.fst.2 d.snd.2, d.fst.1 = d.snd.1 ∧
        (⟨(d.fst.2, d.snd.2), hb⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
        (⟨(d.snd.2, d.fst.2), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem) := Iff.rfl

lemma lexProd_pairMem_same_fst_iff (a : V₁) {b₁ b₂ : V₂} (hb : X₂.graph.Adj b₁ b₂) :
    (⟨((a, b₁), (a, b₂)), lexProd_adj_same_fst.mpr hb⟩ : (X₁.lexProd X₂).graph.Dart) ∈
        (X₁.lexProd X₂).pairMem ↔
      (⟨(b₁, b₂), hb⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
        (⟨(b₂, b₁), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
  rw [lexProd_pairMem_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨ha, _⟩ ↦ (X₁.graph.loopless.irrefl a ha).elim)
    fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ Or.inr ⟨hb, rfl, h1, h2⟩⟩

lemma lexProd_pairMem_of_ne_fst_iff {a₁ a₂ : V₁} (ha : X₁.graph.Adj a₁ a₂) (b₁ b₂ : V₂) :
    (⟨((a₁, b₁), (a₂, b₂)), (lexProd_adj_of_ne_fst ha.ne).mpr ha⟩ :
        (X₁.lexProd X₂).graph.Dart) ∈ (X₁.lexProd X₂).pairMem ↔
      (⟨(a₁, a₂), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
        (⟨(a₂, a₁), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem := by
  rw [lexProd_pairMem_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩) fun ⟨_, heq, _⟩ ↦ (ha.ne heq).elim,
    fun ⟨h1, h2⟩ ↦ Or.inl ⟨ha, h1, h2⟩⟩

@[simp]
lemma lexProd_rho_same_fst (a : V₁) (b₁ b₂ : V₂) :
    (X₁.lexProd X₂).rho s((a, b₁), (a, b₂)) = min (X₁.eps a) (X₂.rho s(b₁, b₂)) := by
  classical
  change lexProdRhoFn X₁ X₂ (a, b₁) (a, b₂) = _; dsimp [lexProdRhoFn]; simp only [↓reduceIte]

lemma lexProd_rho_of_ne_fst_ne_snd {a₁ a₂ : V₁} (ha : a₁ ≠ a₂) (b₁ b₂ : V₂) :
    (X₁.lexProd X₂).rho s((a₁, b₁), (a₂, b₂)) =
      min (X₁.rho s(a₁, a₂)) (min (X₂.eps b₁) (X₂.eps b₂)) := by
  classical
  change lexProdRhoFn X₁ X₂ (a₁, b₁) (a₂, b₂) = _; dsimp [lexProdRhoFn]; simp only [ha, ↓reduceIte]

@[simp]
lemma lexProd_rho_of_ne_fst_same_snd {a₁ a₂ : V₁} (ha : a₁ ≠ a₂) (b : V₂) :
    (X₁.lexProd X₂).rho s((a₁, b), (a₂, b)) = min (X₁.rho s(a₁, a₂)) (X₂.eps b) := by
  rw [X₁.lexProd_rho_of_ne_fst_ne_snd X₂ ha b b, min_self]

lemma lexProd_eta_of_mem_fst {d : (X₁.lexProd X₂).graph.Dart}
    (hd : d ∈ (X₁.lexProd X₂).pairMem) (ha : X₁.graph.Adj d.fst.1 d.snd.1) :
    (X₁.lexProd X₂).eta d =
      min (X₁.eta ⟨(d.fst.1, d.snd.1), ha⟩) (min (X₂.eps d.fst.2) (X₂.eps d.snd.2)) := by
  classical
  change (if d ∈ lexProdPairMem X₁ X₂ then _ else 0) = _
  simp only [show d ∈ lexProdPairMem X₁ X₂ from hd, ha.ne, ↓reduceIte, ↓reduceDIte]

lemma lexProd_eta_of_mem_snd {d : (X₁.lexProd X₂).graph.Dart}
    (hd : d ∈ (X₁.lexProd X₂).pairMem) (ha : d.fst.1 = d.snd.1)
    (hb : X₂.graph.Adj d.fst.2 d.snd.2) :
    (X₁.lexProd X₂).eta d = min (X₁.eps d.fst.1) (X₂.eta ⟨(d.fst.2, d.snd.2), hb⟩) := by
  classical
  change (if d ∈ lexProdPairMem X₁ X₂ then _ else 0) = _
  simp only [show d ∈ lexProdPairMem X₁ X₂ from hd, ha, ↓reduceIte, ↓reduceDIte]

lemma lexProd_eta_same_fst (a : V₁) {b₁ b₂ : V₂} (hb : X₂.graph.Adj b₁ b₂)
    (h1 : (⟨(b₁, b₂), hb⟩ : X₂.graph.Dart) ∈ X₂.pairMem)
    (h2 : (⟨(b₂, b₁), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem) :
    (X₁.lexProd X₂).eta ⟨((a, b₁), (a, b₂)), lexProd_adj_same_fst.mpr hb⟩ =
      min (X₁.eps a) (X₂.eta ⟨(b₁, b₂), hb⟩) :=
  X₁.lexProd_eta_of_mem_snd X₂ ((X₁.lexProd_pairMem_same_fst_iff X₂ a hb).mpr ⟨h1, h2⟩) rfl hb

lemma lexProd_eta_of_ne_fst_ne_snd {a₁ a₂ : V₁} (ha : X₁.graph.Adj a₁ a₂) (b₁ b₂ : V₂)
    (h1 : (⟨(a₁, a₂), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem)
    (h2 : (⟨(a₂, a₁), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem) :
    (X₁.lexProd X₂).eta ⟨((a₁, b₁), (a₂, b₂)), (lexProd_adj_of_ne_fst ha.ne).mpr ha⟩ =
      min (X₁.eta ⟨(a₁, a₂), ha⟩) (min (X₂.eps b₁) (X₂.eps b₂)) :=
  X₁.lexProd_eta_of_mem_fst X₂ ((X₁.lexProd_pairMem_of_ne_fst_iff X₂ ha b₁ b₂).mpr ⟨h1, h2⟩) ha

lemma lexProd_eta_of_ne_fst_same_snd {a₁ a₂ : V₁} (ha : X₁.graph.Adj a₁ a₂) (b : V₂)
    (h1 : (⟨(a₁, a₂), ha⟩ : X₁.graph.Dart) ∈ X₁.pairMem)
    (h2 : (⟨(a₂, a₁), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem) :
    (X₁.lexProd X₂).eta ⟨((a₁, b), (a₂, b)), (lexProd_adj_of_ne_fst ha.ne).mpr ha⟩ =
      min (X₁.eta ⟨(a₁, a₂), ha⟩) (X₂.eps b) := by
  rw [X₁.lexProd_eta_of_ne_fst_ne_snd X₂ ha b b h1 h2, min_self]

lemma lexProd_eta_le_fst {d : (X₁.lexProd X₂).graph.Dart} (ha : X₁.graph.Adj d.fst.1 d.snd.1) :
    (X₁.lexProd X₂).eta d ≤
      min (X₁.eta ⟨(d.fst.1, d.snd.1), ha⟩) (min (X₂.eps d.fst.2) (X₂.eps d.snd.2)) := by
  by_cases hd : d ∈ (X₁.lexProd X₂).pairMem
  · rw [X₁.lexProd_eta_of_mem_fst X₂ hd ha]
  · rw [(X₁.lexProd X₂).eta_eq_zero_of_notMem d hd]
    exact le_min (X₁.eta_nonneg _) (le_min (X₂.eps_nonneg _) (X₂.eps_nonneg _))

lemma lexProd_eta_le_snd {d : (X₁.lexProd X₂).graph.Dart}
    (ha : d.fst.1 = d.snd.1) (hb : X₂.graph.Adj d.fst.2 d.snd.2) :
    (X₁.lexProd X₂).eta d ≤ min (X₁.eps d.fst.1) (X₂.eta ⟨(d.fst.2, d.snd.2), hb⟩) := by
  by_cases hd : d ∈ (X₁.lexProd X₂).pairMem
  · rw [X₁.lexProd_eta_of_mem_snd X₂ hd ha hb]
  · rw [(X₁.lexProd X₂).eta_eq_zero_of_notMem d hd]
    exact le_min (X₁.eps_nonneg _) (X₂.eta_nonneg _)

lemma lexProd_etaStar_iff (d : (X₁.lexProd X₂).graph.Dart) :
    d ∈ (X₁.lexProd X₂).etaStar ↔
      (∃ ha : X₁.graph.Adj d.fst.1 d.snd.1,
        (⟨(d.fst.1, d.snd.1), ha⟩ : X₁.graph.Dart) ∈ X₁.etaStar ∧
        (⟨(d.snd.1, d.fst.1), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
        0 < X₂.eps d.fst.2 ∧ 0 < X₂.eps d.snd.2) ∨
      (∃ hb : X₂.graph.Adj d.fst.2 d.snd.2, d.fst.1 = d.snd.1 ∧
        (⟨(d.fst.2, d.snd.2), hb⟩ : X₂.graph.Dart) ∈ X₂.etaStar ∧
        (⟨(d.snd.2, d.fst.2), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
        0 < X₁.eps d.fst.1) := by
  rw [mem_etaStar]
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · have hd : d ∈ (X₁.lexProd X₂).pairMem := (X₁.lexProd X₂).mem_pairMem_of_eta_pos hpos
    rcases (X₁.lexProd_pairMem_iff X₂ d).mp hd with ⟨ha, _, h2⟩ | ⟨hb, ha, _, h2⟩
    · rw [X₁.lexProd_eta_of_mem_fst X₂ hd ha, lt_min_iff, lt_min_iff] at hpos
      exact Or.inl ⟨ha, (X₁.mem_etaStar _).mpr hpos.1, h2, hpos.2.1, hpos.2.2⟩
    · rw [X₁.lexProd_eta_of_mem_snd X₂ hd ha hb, lt_min_iff] at hpos
      exact Or.inr ⟨hb, ha, (X₂.mem_etaStar _).mpr hpos.2, h2, hpos.1⟩
  · rintro (⟨ha, h1, h2, he1, he2⟩ | ⟨hb, ha, h1, h2, he⟩)
    · have hd : d ∈ (X₁.lexProd X₂).pairMem :=
        (X₁.lexProd_pairMem_iff X₂ d).mpr (Or.inl ⟨ha, X₁.etaStar_subset_pairMem h1, h2⟩)
      rw [X₁.lexProd_eta_of_mem_fst X₂ hd ha, lt_min_iff, lt_min_iff]
      exact ⟨(X₁.mem_etaStar _).mp h1, he1, he2⟩
    · have hd : d ∈ (X₁.lexProd X₂).pairMem :=
        (X₁.lexProd_pairMem_iff X₂ d).mpr (Or.inr ⟨hb, ha, X₂.etaStar_subset_pairMem h1, h2⟩)
      rw [X₁.lexProd_eta_of_mem_snd X₂ hd ha hb, lt_min_iff]
      exact ⟨he, (X₂.mem_etaStar _).mp h1⟩

lemma lexProd_activeGraph_adj_iff (x y : V₁ × V₂) :
    (X₁.lexProd X₂).activeGraph.Adj x y ↔
      (X₁.activeGraph.Adj x.1 y.1 ∧ 0 < X₂.eps x.2 ∧ 0 < X₂.eps y.2) ∨
      (x.1 = y.1 ∧ X₂.activeGraph.Adj x.2 y.2 ∧ 0 < X₁.eps x.1) := by
  rw [activeGraph_adj_def]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, ?_⟩
  · rcases (X₁.lexProd_etaStar_iff X₂ _).mp h1 with
      ⟨ha, h1a, _, he1, he2⟩ | ⟨hb, ha, h1b, _, he⟩
    · have h2a : (⟨(y.1, x.1), ha.symm⟩ : X₁.graph.Dart) ∈ X₁.etaStar :=
        ((X₁.lexProd_etaStar_iff X₂ _).mp h2).elim (fun ⟨_, h2a', _, _, _⟩ ↦ h2a')
          fun ⟨_, ha', _, _, _⟩ ↦ (ha.ne ha'.symm).elim
      exact Or.inl ⟨(X₁.activeGraph_adj_def x.1 y.1).mpr ⟨ha, h1a, h2a⟩, he1, he2⟩
    · have h2b : (⟨(y.2, x.2), hb.symm⟩ : X₂.graph.Dart) ∈ X₂.etaStar :=
        ((X₁.lexProd_etaStar_iff X₂ _).mp h2).elim
          (fun ⟨ha', _⟩ ↦ (X₁.graph.loopless.irrefl _ (ha ▸ ha')).elim)
          fun ⟨_, _, h2b', _, _⟩ ↦ h2b'
      exact Or.inr ⟨ha, (X₂.activeGraph_adj_def x.2 y.2).mpr ⟨hb, h1b, h2b⟩, he⟩
  · rintro (⟨hact, he1, he2⟩ | ⟨ha, hact, he⟩)
    · obtain ⟨ha, h1a, h2a⟩ := (X₁.activeGraph_adj_def x.1 y.1).mp hact
      exact ⟨lexProd_adj.mpr (Or.inl ha),
        (X₁.lexProd_etaStar_iff X₂ _).mpr
          (Or.inl ⟨ha, h1a, X₁.etaStar_subset_pairMem h2a, he1, he2⟩),
        (X₁.lexProd_etaStar_iff X₂ _).mpr
          (Or.inl ⟨ha.symm, h2a, X₁.etaStar_subset_pairMem h1a, he2, he1⟩)⟩
    · obtain ⟨hb, h1b, h2b⟩ := (X₂.activeGraph_adj_def x.2 y.2).mp hact
      exact ⟨lexProd_adj.mpr (Or.inr ⟨ha, hb⟩),
        (X₁.lexProd_etaStar_iff X₂ _).mpr
          (Or.inr ⟨hb, ha, h1b, X₂.etaStar_subset_pairMem h2b, he⟩),
        (X₁.lexProd_etaStar_iff X₂ _).mpr
          (Or.inr ⟨hb.symm, ha.symm, h2b, X₂.etaStar_subset_pairMem h1b, ha ▸ he⟩)⟩

end LexProdDef

/-! ### 2. Counterexample to Unconditional `SFIG` Preservation ($K_2[P_3]$) -/

section Counterexample

private lemma isSFIG_of_isAcyclic {V : Type*} {X : FuzzyIncidenceGraph V}
    (hacyc : X.graph.IsAcyclic) : X.IsSFIG :=
  (X.fuzzyIncidenceGraph_isSFIG_iff_forall_isWFIC).mpr fun _ hc ↦
    (hacyc _ (hc.map (f := SimpleGraph.Hom.ofLE X.activeGraph_le) Function.injective_id)).elim

private lemma pathGraph2_adj_iff (a b : Fin 2) : (pathGraph 2).Adj a b ↔ s(a, b) = s(0, 1) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Left factor $K_2$ (`pathGraph 2`) on `Fin 2` with vertex memberships `![0.3, 0.4]`, edge
membership `0.3`, and incidence pair memberships `0.3`. -/
def exam37Left : FuzzyIncidenceGraph (Fin 2) where
  graph := pathGraph 2
  pairMem := Set.univ
  eps := ![0.3, 0.4]
  rho e := if e = s(0, 1) then 0.3 else 0
  eta _ := 0.3
  eps_nonneg i := by fin_cases i <;> simp <;> norm_num
  eps_le_one i := by fin_cases i <;> simp <;> norm_num
  rho_nonneg _ := by split_ifs <;> norm_num
  rho_eq_zero_of_notMem e he := by
    induction e with | h a b =>
    simp [show s(a, b) ≠ s(0, 1) from fun h ↦ he ((pathGraph2_adj_iff a b).mpr h)]
  rho_le u v := by fin_cases u <;> fin_cases v <;> simp <;> norm_num
  eta_nonneg _ := by norm_num
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    rcases d with ⟨⟨a, b⟩, hab⟩; revert hab
    fin_cases a <;> fin_cases b <;> simp [Dart.edge, pathGraph_adj]; norm_num

private lemma pathGraph3_adj_iff (a b : Fin 3) :
    (pathGraph 3).Adj a b ↔ s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Right factor $P_3$ (`pathGraph 3`) on `Fin 3` with vertex memberships `![0.2, 0.4, 0.3]`, edge
memberships `0.2` on `0-1` and `0.3` on `1-2`, and directed pair memberships `0.05` on `(2, 1)` and
`0.1` on the remaining three darts. -/
def exam37Right : FuzzyIncidenceGraph (Fin 3) where
  graph := pathGraph 3
  pairMem := Set.univ
  eps := ![0.2, 0.4, 0.3]
  rho e := if e = s(0, 1) then 0.2 else if e = s(1, 2) then 0.3 else 0
  eta d := if d.fst = 2 ∧ d.snd = 1 then 0.05 else 0.1
  eps_nonneg i := by fin_cases i <;> simp <;> norm_num
  eps_le_one i := by fin_cases i <;> simp <;> norm_num
  rho_nonneg _ := by split_ifs <;> norm_num
  rho_eq_zero_of_notMem e he := by
    induction e with | h a b =>
    have h := (pathGraph3_adj_iff a b).not.mp he; simp only [not_or] at h; simp [h.1, h.2]
  rho_le u v := by fin_cases u <;> fin_cases v <;> simp <;> norm_num
  eta_nonneg _ := by split_ifs <;> norm_num
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    rcases d with ⟨⟨a, b⟩, hab⟩; revert hab
    fin_cases a <;> fin_cases b <;> simp [Dart.edge, pathGraph_adj] <;> norm_num

lemma exam37Left_activeGraph_adj_01 : exam37Left.activeGraph.Adj 0 1 := by
  refine (exam37Left.activeGraph_adj 0 1).mpr ⟨pathGraph_adj.mpr (Or.inl rfl), ?_, ?_⟩ <;>
    change (0 : ℝ) < 0.3 <;> norm_num

lemma exam37Right_activeGraph_adj_12 : exam37Right.activeGraph.Adj 1 2 := by
  refine (exam37Right.activeGraph_adj 1 2).mpr ⟨pathGraph_adj.mpr (Or.inl rfl), ?_, ?_⟩
  · change (0 : ℝ) < if ((1 : Fin 3) = 2 ∧ (2 : Fin 3) = 1) then 0.05 else 0.1; simp; norm_num
  · change (0 : ℝ) < if ((2 : Fin 3) = 2 ∧ (1 : Fin 3) = 1) then 0.05 else 0.1; simp; norm_num

lemma exam37_adj_01_11 : (exam37Left.lexProd exam37Right).activeGraph.Adj (0, 1) (1, 1) :=
  (exam37Left.lexProd_activeGraph_adj_iff exam37Right (0, 1) (1, 1)).mpr
    (Or.inl ⟨exam37Left_activeGraph_adj_01, by simp [exam37Right]; norm_num,
      by simp [exam37Right]; norm_num⟩)

lemma exam37_adj_11_02 : (exam37Left.lexProd exam37Right).activeGraph.Adj (1, 1) (0, 2) :=
  (exam37Left.lexProd_activeGraph_adj_iff exam37Right (1, 1) (0, 2)).mpr
    (Or.inl ⟨exam37Left_activeGraph_adj_01.symm, by simp [exam37Right]; norm_num,
      by simp [exam37Right]; norm_num⟩)

lemma exam37_adj_02_01 : (exam37Left.lexProd exam37Right).activeGraph.Adj (0, 2) (0, 1) :=
  (exam37Left.lexProd_activeGraph_adj_iff exam37Right (0, 2) (0, 1)).mpr
    (Or.inr ⟨rfl, exam37Right_activeGraph_adj_12.symm, by simp [exam37Left]; norm_num⟩)

/-- The active 3-cycle `(0, 1) - (1, 1) - (0, 2) - (0, 1)` in `exam37Left.lexProd exam37Right`,
whose directed pair `((0, 2), (0, 1))` has unique weakest weight `0.05`. -/
def exam37Cycle : (exam37Left.lexProd exam37Right).activeGraph.Walk (0, 1) (0, 1) :=
  Walk.cons exam37_adj_01_11 (Walk.cons exam37_adj_11_02 (Walk.cons exam37_adj_02_01 Walk.nil))

/-- Both `exam37Left` and `exam37Right` are strong fuzzy incidence graphs, yet their composition
`exam37Left.lexProd exam37Right` is not an `SFIG`: the directed pair `((0, 2), (0, 1))` is a
$\delta$-pair, and `exam37Cycle` is an active cycle that is not a weak fuzzy incidence cycle. -/
theorem lexProd_not_isSFIG_counterexample :
    let d : (exam37Left.lexProd exam37Right).graph.Dart :=
      ⟨((0, 2), (0, 1)), lexProd_adj_same_fst.mpr (pathGraph_adj.mpr (Or.inr rfl))⟩
    exam37Left.IsSFIG ∧ exam37Right.IsSFIG ∧ ¬ (exam37Left.lexProd exam37Right).IsSFIG ∧
      (exam37Left.lexProd exam37Right).IsDeltaPair d ∧
      exam37Cycle.IsCycle ∧ ¬ (exam37Left.lexProd exam37Right).IsWFIC exam37Cycle := by
  intro d
  have hL : exam37Left.IsSFIG := isSFIG_of_isAcyclic (isAcyclic_pathGraph 2)
  have hR : exam37Right.IsSFIG := isSFIG_of_isAcyclic (isAcyclic_pathGraph 3)
  let X := exam37Left.lexProd exam37Right
  have hd_eta : X.eta d = 0.05 := by
    rw [exam37Left.lexProd_eta_same_fst exam37Right 0 (pathGraph_adj.mpr (Or.inr rfl))
      (Set.mem_univ _) (Set.mem_univ _)]
    simp [exam37Left, exam37Right]; norm_num
  have hd_symm_eta : X.eta d.symm = 0.1 := by
    change X.eta ⟨((0, 1), (0, 2)), lexProd_adj_same_fst.mpr (pathGraph_adj.mpr (Or.inl rfl))⟩ = 0.1
    rw [exam37Left.lexProd_eta_same_fst exam37Right 0 (pathGraph_adj.mpr (Or.inl rfl))
      (Set.mem_univ _) (Set.mem_univ _)]
    simp [exam37Left, exam37Right]; norm_num
  have heta_cross : ∀ {u v : Fin 2 × Fin 3} (h : X.graph.Adj u v),
      u.1 ≠ v.1 → u.2 ≠ 0 → v.2 ≠ 0 → X.eta ⟨(u, v), h⟩ = 0.3 := by
    intro u v h hu1 hu2 hv2
    have ha : exam37Left.graph.Adj u.1 v.1 := by
      rcases u with ⟨a₁, _⟩; rcases v with ⟨a₂, _⟩
      fin_cases a₁ <;> fin_cases a₂ <;> simp_all [exam37Left, pathGraph_adj]
    rw [exam37Left.lexProd_eta_of_mem_fst exam37Right
      ((exam37Left.lexProd_pairMem_iff exam37Right _).mpr
        (Or.inl ⟨ha, Set.mem_univ _, Set.mem_univ _⟩)) ha]
    rcases u with ⟨_, b₁⟩; rcases v with ⟨_, b₂⟩
    fin_cases b₁ <;> fin_cases b₂ <;> simp_all [exam37Left, exam37Right] <;> norm_num
  let p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd :=
    Walk.cons (deleteEdges_adj.mpr ⟨exam37_adj_11_02.symm, by decide⟩)
      (Walk.cons (deleteEdges_adj.mpr ⟨exam37_adj_01_11.symm, by decide⟩) Walk.nil)
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def]; simp only [p, Walk.support_cons, Walk.support_nil]; decide
  have hstr : X.walkIncStrength d p = 0.1 := by
    rw [walkIncStrength_def, hd_symm_eta]
    simp only [p, Walk.map_cons, Walk.map_nil, walkMinEta_cons, walkMinEta_nil, stepMinEta_def,
      Hom.coe_ofLE, id_eq]
    rw [heta_cross _ (by decide) (by decide) (by decide),
      heta_cross _ (by decide) (by decide) (by decide),
      heta_cross _ (by decide) (by decide) (by decide),
      heta_cross _ (by decide) (by decide) (by decide)]
    norm_num
  have hdelta : X.IsDeltaPair d := by
    rw [isDeltaPair_iff, hd_eta]
    linarith [X.walkIncStrength_le_etaPrimeInfty hp_path (by rw [hd_symm_eta]; norm_num), hstr]
  have hnotSFIG : ¬ X.IsSFIG := fun hS ↦
    (X.isStrongPair_iff_not_isDeltaPair d).mp
      (hS d ((X.mem_etaStar d).mpr (by rw [hd_eta]; norm_num))) hdelta
  have hcyc : exam37Cycle.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp [exam37Cycle], ?_⟩
    · simp only [exam37Cycle, Walk.edges_cons, Walk.edges_nil]; decide
    · simp only [exam37Cycle, Walk.support_cons, Walk.support_nil, List.tail_cons]; decide
  have hnotWFIC : ¬ X.IsWFIC exam37Cycle := by
    intro ⟨_, hwf⟩
    have hd_in : d ∈ X.cycleDartSet exam37Cycle := by
      refine (X.mem_cycleDartSet exam37Cycle d).mpr ⟨d, ?_, Or.inl rfl⟩
      simp only [exam37Cycle, Walk.map_cons, Walk.map_nil, Walk.darts_cons, Walk.darts_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr (Or.inr (Dart.ext _ _ rfl))
    obtain ⟨d₁, hd₁, hne, hle⟩ := hwf d hd_in
    obtain ⟨q, hq, hqeq⟩ := (X.mem_cycleDartSet exam37Cycle d₁).mp hd₁
    simp only [exam37Cycle, Walk.map_cons, Walk.map_nil, Walk.darts_cons, Walk.darts_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hd_eta] at hle
    rcases hq with rfl | rfl | rfl <;> rcases hqeq with rfl | rfl
    · rw [heta_cross _ (by decide) (by decide) (by decide)] at hle; norm_num at hle
    · rw [heta_cross _ (by decide) (by decide) (by decide)] at hle; norm_num at hle
    · rw [heta_cross _ (by decide) (by decide) (by decide)] at hle; norm_num at hle
    · rw [heta_cross _ (by decide) (by decide) (by decide)] at hle; norm_num at hle
    · exact hne (Dart.ext _ _ rfl)
    · have hle' : X.eta d.symm ≤ 0.05 := (congrArg X.eta (Dart.ext _ _ rfl)).trans_le hle
      linarith [hd_symm_eta]
  exact ⟨hL, hR, hnotSFIG, hdelta, hcyc, hnotWFIC⟩

end Counterexample

/-! ### 3. Sufficient Condition for Composition of SFIGs to be SFIG -/

section SFIGComposition

variable {V₁ V₂ : Type*}

private lemma walkIncStrength_le_eps_fst {V : Type*} (X : FuzzyIncidenceGraph V)
    (d : X.graph.Dart) (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    X.walkIncStrength d p ≤ X.eps d.fst := by
  obtain ⟨w, hadj, rest, rfl⟩ := p.exists_eq_cons_of_ne d.fst_ne_snd
  have hadj_g : X.graph.Adj d.fst w := X.activeGraph_le (deleteEdges_adj.mp hadj).1
  refine (X.walkIncStrength_le_walkMinEta d _).trans
    (le_trans ?_ (X.eta_le_eps_fst ⟨(d.fst, w), hadj_g⟩))
  rw [Walk.map_cons, walkMinEta_cons]
  exact (min_le_left _ _).trans (X.stepMinEta_le_left _)

private lemma walkIncStrength_le_eps_snd {V : Type*} (X : FuzzyIncidenceGraph V)
    (d : X.graph.Dart) (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    X.walkIncStrength d p ≤ X.eps d.snd :=
  (X.walkIncStrength_le_eta_symm d p).trans (X.eta_le_eps_fst d.symm)

private lemma walkMinEta_eq_rec {V : Type*} (X : FuzzyIncidenceGraph V)
    {G : SimpleGraph V} (hle : G ≤ X.graph) {u v u' : V} (hu : u = u') (w : G.Walk u' v) :
    X.walkMinEta ((hu ▸ w).map (SimpleGraph.Hom.ofLE hle)) =
      X.walkMinEta (w.map (SimpleGraph.Hom.ofLE hle)) := by subst hu; rfl

private noncomputable def projLexFstWalk {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {e₀ : Sym2 (V₁ × V₂)} {e₁ : Sym2 V₁} :
    ∀ {x y : V₁ × V₂} (q : ((X₁.lexProd X₂).activeGraph.deleteEdges {e₀}).Walk x y),
      (∀ e ∈ q.edges, Sym2.map Prod.fst e ≠ e₁) → (X₁.activeGraph.deleteEdges {e₁}).Walk x.1 y.1
  | _, _, .nil, _ => .nil
  | x, _, .cons h rest, hq => by
    classical
    have hrest : ∀ e ∈ rest.edges, Sym2.map Prod.fst e ≠ e₁ :=
      fun e he ↦ hq e (List.mem_cons_of_mem _ he)
    exact if h1 : x.1 = _ then h1 ▸ projLexFstWalk rest hrest
    else .cons (deleteEdges_adj.mpr ⟨((X₁.lexProd_activeGraph_adj_iff X₂ x _).mp
        (deleteEdges_adj.mp h).1).elim (fun ⟨h₁, _, _⟩ ↦ h₁) fun ⟨heq, _, _⟩ ↦ (h1 heq).elim,
      hq s(x, _) (List.mem_cons_self ..)⟩) (projLexFstWalk rest hrest)

private lemma walkMinEta_le_projLexFstWalk
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {e₀ : Sym2 (V₁ × V₂)} {e₁ : Sym2 V₁} :
    ∀ {x y : V₁ × V₂} (q : ((X₁.lexProd X₂).activeGraph.deleteEdges {e₀}).Walk x y)
      (hq : ∀ e ∈ q.edges, Sym2.map Prod.fst e ≠ e₁),
      (X₁.lexProd X₂).walkMinEta (q.map (SimpleGraph.Hom.ofLE
        ((SimpleGraph.deleteEdges_le _).trans (X₁.lexProd X₂).activeGraph_le))) ≤
        X₁.walkMinEta ((projLexFstWalk q hq).map (SimpleGraph.Hom.ofLE
          ((SimpleGraph.deleteEdges_le _).trans X₁.activeGraph_le)))
  | _, _, .nil, _ => by
    rw [projLexFstWalk, Walk.map_nil, Walk.map_nil, walkMinEta_nil, walkMinEta_nil]
  | x, _, .cons h rest, hq => by
    classical
    rename_i v
    have hrest : ∀ e ∈ rest.edges, Sym2.map Prod.fst e ≠ e₁ :=
      fun e he ↦ hq e (List.mem_cons_of_mem _ he)
    rw [Walk.map_cons, walkMinEta_cons]
    by_cases h1 : x.1 = v.1
    · have hproj : projLexFstWalk (.cons h rest) hq = h1 ▸ projLexFstWalk rest hrest := by
        dsimp [projLexFstWalk]; simp only [h1, ↓reduceDIte]
      rw [hproj, walkMinEta_eq_rec (hu := h1)]
      exact (min_le_right _ _).trans (walkMinEta_le_projLexFstWalk rest hrest)
    · have hadj₁ : X₁.activeGraph.Adj x.1 v.1 :=
        ((X₁.lexProd_activeGraph_adj_iff X₂ x v).mp (deleteEdges_adj.mp h).1).elim
          (fun ⟨hadj₁, _, _⟩ ↦ hadj₁) fun ⟨heq, _, _⟩ ↦ (h1 heq).elim
      have hproj : projLexFstWalk (.cons h rest) hq =
          .cons (deleteEdges_adj.mpr ⟨hadj₁, hq s(x, v) (List.mem_cons_self ..)⟩)
            (projLexFstWalk rest hrest) := by dsimp [projLexFstWalk]; simp only [h1, ↓reduceDIte]
      rw [hproj, Walk.map_cons, walkMinEta_cons]
      refine min_le_min ?_ (walkMinEta_le_projLexFstWalk rest hrest)
      rw [stepMinEta_def, stepMinEta_def]
      exact min_le_min ((X₁.lexProd_eta_le_fst X₂ _).trans (min_le_left _ _))
        ((X₁.lexProd_eta_le_fst X₂ _).trans (min_le_left _ _))

private lemma walkIncStrength_le_lexFst_of_isSFIG
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂} (hX₁ : X₁.IsSFIG)
    {d : (X₁.lexProd X₂).graph.Dart} (ha : X₁.graph.Adj d.fst.1 d.snd.1)
    (h1m : (⟨(d.fst.1, d.snd.1), ha⟩ : X₁.graph.Dart) ∈ X₁.etaStar)
    (p : ((X₁.lexProd X₂).activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    (X₁.lexProd X₂).walkIncStrength d p ≤ X₁.eta ⟨(d.fst.1, d.snd.1), ha⟩ := by
  classical
  let d₁ : X₁.graph.Dart := ⟨(d.fst.1, d.snd.1), ha⟩
  by_cases hhit : ∀ e ∈ p.edges, Sym2.map Prod.fst e ≠ d₁.edge
  · have hwalk : (X₁.lexProd X₂).walkIncStrength d p ≤
        X₁.walkIncStrength d₁ (projLexFstWalk p hhit) := by
      rw [walkIncStrength_def, walkIncStrength_def]
      exact min_le_min (walkMinEta_le_projLexFstWalk p hhit)
        ((X₁.lexProd_eta_le_fst X₂ ha.symm).trans (min_le_left _ _))
    exact hwalk.trans ((X₁.walkIncStrength_walk_le_etaPrimeInfty _).trans
      ((X₁.isStrongPair_iff_etaPrimeInfty_le d₁).mp (hX₁ d₁ h1m)))
  · push Not at hhit
    obtain ⟨_, he_mem, he_eq⟩ := hhit
    obtain ⟨q₀, hq₀, hq₀_edge⟩ := List.mem_map.mp he_mem
    let f := SimpleGraph.Hom.ofLE
      ((SimpleGraph.deleteEdges_le {d.edge}).trans (X₁.lexProd X₂).activeGraph_le)
    have hq_mem : f.mapDart q₀ ∈ (p.map f).darts := by
      rw [Walk.darts_map]; exact List.mem_map.mpr ⟨q₀, hq₀, rfl⟩
    have hq_fst : s((f.mapDart q₀).fst.1, (f.mapDart q₀).snd.1) = s(d.fst.1, d.snd.1) := by
      rw [← Sym2.map_mk (f := Prod.fst)]; change Sym2.map Prod.fst q₀.edge = d₁.edge
      rw [Dart.edge] at hq₀_edge ⊢; exact hq₀_edge ▸ he_eq
    rcases Sym2.eq_iff.mp hq_fst with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · have ha' : X₁.graph.Adj (f.mapDart q₀).fst.1 (f.mapDart q₀).snd.1 := by
        rw [hfst, hsnd]; exact ha
      exact ((X₁.lexProd X₂).walkIncStrength_le_walkMinEta d p).trans <|
        ((X₁.lexProd X₂).walkMinEta_le_of_mem_darts hq_mem).trans <|
          (X₁.lexProd_eta_le_fst X₂ ha').trans <| (min_le_left _ _).trans
            (le_of_eq (congrArg X₁.eta (Dart.ext _ _ (Prod.ext hfst hsnd))))
    · have ha' : X₁.graph.Adj (f.mapDart q₀).snd.1 (f.mapDart q₀).fst.1 := by
        rw [hfst, hsnd]; exact ha
      exact ((X₁.lexProd X₂).walkIncStrength_le_walkMinEta d p).trans <|
        ((X₁.lexProd X₂).walkMinEta_le_symm_of_mem_darts hq_mem).trans <|
          (X₁.lexProd_eta_le_fst X₂ ha').trans <| (min_le_left _ _).trans
            (le_of_eq (congrArg X₁.eta (Dart.ext _ _ (Prod.ext hsnd hfst))))

private def projLexFiberWalk {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {a : V₁} {e₀ : Sym2 (V₁ × V₂)} {e₂ : Sym2 V₂}
    (hmap : ∀ u v : V₂, s(u, v) = e₂ → s((a, u), (a, v)) = e₀) :
    ∀ {x y : V₁ × V₂} (q : ((X₁.lexProd X₂).activeGraph.deleteEdges {e₀}).Walk x y),
      (∀ z ∈ q.support, z.1 = a) → (X₂.activeGraph.deleteEdges {e₂}).Walk x.2 y.2
  | _, _, .nil, _ => .nil
  | x, _, @Walk.cons _ _ _ v _ h rest, hsup =>
    have hx : x.1 = a := hsup x (Walk.start_mem_support _)
    have hv : v.1 = a := hsup v (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    have hdel := deleteEdges_adj.mp h
    have hadj₂ : X₂.activeGraph.Adj x.2 v.2 :=
      ((X₁.lexProd_activeGraph_adj_iff X₂ x v).mp hdel.1).elim
        (fun ⟨h₁, _, _⟩ ↦ (X₁.activeGraph.loopless.irrefl _ ((hx.trans hv.symm) ▸ h₁)).elim)
        fun ⟨_, h₂, _⟩ ↦ h₂
    have hne₂ : s(x.2, v.2) ≠ e₂ := fun heq ↦ hdel.2 <| Set.mem_singleton_iff.mpr <| by
      rw [show x = (a, x.2) from Prod.ext hx rfl, show v = (a, v.2) from Prod.ext hv rfl]
      exact hmap x.2 v.2 heq
    .cons (deleteEdges_adj.mpr ⟨hadj₂, hne₂⟩)
      (projLexFiberWalk hmap rest fun z hz ↦ hsup z (List.mem_cons_of_mem _ hz))

private lemma walkMinEta_le_projLexFiberWalk
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {a : V₁} {e₀ : Sym2 (V₁ × V₂)} {e₂ : Sym2 V₂}
    (hmap : ∀ u v : V₂, s(u, v) = e₂ → s((a, u), (a, v)) = e₀) :
    ∀ {x y : V₁ × V₂} (q : ((X₁.lexProd X₂).activeGraph.deleteEdges {e₀}).Walk x y)
      (hsup : ∀ z ∈ q.support, z.1 = a),
      (X₁.lexProd X₂).walkMinEta (q.map (SimpleGraph.Hom.ofLE
        ((SimpleGraph.deleteEdges_le _).trans (X₁.lexProd X₂).activeGraph_le))) ≤
        X₂.walkMinEta ((projLexFiberWalk hmap q hsup).map (SimpleGraph.Hom.ofLE
          ((SimpleGraph.deleteEdges_le _).trans X₂.activeGraph_le)))
  | _, _, .nil, _ => by
    rw [projLexFiberWalk, Walk.map_nil, Walk.map_nil, walkMinEta_nil, walkMinEta_nil]
  | x, _, .cons h rest, hsup => by
    rename_i v
    have hxv : x.1 = v.1 := (hsup x (Walk.start_mem_support _)).trans
      (hsup v (List.mem_cons_of_mem _ (Walk.start_mem_support _))).symm
    rw [projLexFiberWalk, Walk.map_cons, Walk.map_cons, walkMinEta_cons, walkMinEta_cons]
    refine min_le_min ?_
      (walkMinEta_le_projLexFiberWalk hmap rest fun z hz ↦ hsup z (List.mem_cons_of_mem _ hz))
    rw [stepMinEta_def, stepMinEta_def]
    exact min_le_min ((X₁.lexProd_eta_le_snd X₂ hxv _).trans (min_le_right _ _))
      ((X₁.lexProd_eta_le_snd X₂ hxv.symm _).trans (min_le_right _ _))

private lemma forall_fst_eq_or_exists_dart_fst_ne {G : SimpleGraph (V₁ × V₂)} :
    ∀ {x y : V₁ × V₂} (q : G.Walk x y),
      (∀ z ∈ q.support, z.1 = x.1) ∨ ∃ q₀ ∈ q.darts, q₀.fst.1 ≠ q₀.snd.1
  | _, _, .nil => Or.inl fun z hz ↦ by
    simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]
  | x, _, .cons h rest => by
    rename_i v
    by_cases hxv : x.1 = v.1
    · rcases forall_fst_eq_or_exists_dart_fst_ne rest with hall | ⟨q₀, hq₀, hne⟩
      · refine Or.inl fun z hz ↦ ?_
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ h ▸ rfl) fun hz ↦ (hall z hz).trans hxv.symm
      · exact Or.inr ⟨q₀, List.mem_cons_of_mem _ hq₀, hne⟩
    · exact Or.inr ⟨⟨(x, v), h⟩, List.mem_cons_self .., hxv⟩

/-- If `X₁` and `X₂` are strong fuzzy incidence graphs such that every pair weight in `X₁.etaStar`
is at most every pair weight in `X₂.etaStar`, then their composition `X₁.lexProd X₂` is a strong
fuzzy incidence graph. -/
theorem IsSFIG.lexProd_of_eta_le {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG)
    (hle : ∀ d₁ ∈ X₁.etaStar, ∀ d₂ ∈ X₂.etaStar, X₁.eta d₁ ≤ X₂.eta d₂) :
    (X₁.lexProd X₂).IsSFIG := by
  let X := X₁.lexProd X₂
  intro d hd
  rw [X.isStrongPair_iff_etaPrimeInfty_le, X.etaPrimeInfty_le_iff (X.eta_nonneg d)]
  intro p _ _
  have hmem : d ∈ X.pairMem := X.etaStar_subset_pairMem hd
  rcases (X₁.lexProd_etaStar_iff X₂ d).mp hd with ⟨ha, h1m, _, _, _⟩ | ⟨hb, ha, h1m, _, _⟩
  · rw [X₁.lexProd_eta_of_mem_fst X₂ hmem ha]
    exact le_min (walkIncStrength_le_lexFst_of_isSFIG hX₁ ha h1m p)
      (le_min ((walkIncStrength_le_eps_fst X d p).trans (min_le_right _ _))
        ((walkIncStrength_le_eps_snd X d p).trans (min_le_right _ _)))
  · rw [X₁.lexProd_eta_of_mem_snd X₂ hmem ha hb]
    refine le_min ((walkIncStrength_le_eps_fst X d p).trans (min_le_left _ _)) ?_
    let d₂ : X₂.graph.Dart := ⟨(d.fst.2, d.snd.2), hb⟩
    rcases forall_fst_eq_or_exists_dart_fst_ne p with hsup | ⟨q₀, hq₀, hne₁⟩
    · have hmap : ∀ u v : V₂, s(u, v) = d₂.edge → s((d.fst.1, u), (d.fst.1, v)) = d.edge := by
        intro u v huv; rw [Dart.edge, Sym2.eq_iff] at huv ⊢
        exact huv.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1 ▸ rfl, Prod.ext ha h2⟩)
          fun ⟨h1, h2⟩ ↦ Or.inr ⟨Prod.ext ha h1, h2 ▸ rfl⟩
      have hstrong : X₂.etaPrimeInfty d₂ ≤ X₂.eta d₂ :=
        (X₂.isStrongPair_iff_etaPrimeInfty_le d₂).mp (hX₂ d₂ h1m)
      have hwalk : X.walkIncStrength d p ≤
          X₂.walkIncStrength d₂ (projLexFiberWalk hmap p hsup) := by
        rw [walkIncStrength_def, walkIncStrength_def]
        exact min_le_min (walkMinEta_le_projLexFiberWalk hmap p hsup)
          ((X₁.lexProd_eta_le_snd X₂ ha.symm hb.symm).trans (min_le_right _ _))
      exact hwalk.trans ((X₂.walkIncStrength_walk_le_etaPrimeInfty _).trans hstrong)
    · have hadj₁ : X₁.activeGraph.Adj q₀.fst.1 q₀.snd.1 :=
        ((X₁.lexProd_activeGraph_adj_iff X₂ q₀.fst q₀.snd).mp (deleteEdges_adj.mp q₀.adj).1).elim
          (fun ⟨hadj₁, _, _⟩ ↦ hadj₁) fun ⟨heq, _, _⟩ ↦ (hne₁ heq).elim
      obtain ⟨ha', hd₁_mem, _⟩ := (X₁.activeGraph_adj_def q₀.fst.1 q₀.snd.1).mp hadj₁
      let f := SimpleGraph.Hom.ofLE ((SimpleGraph.deleteEdges_le {d.edge}).trans X.activeGraph_le)
      have hq_mem : f.mapDart q₀ ∈ (p.map f).darts := by
        rw [Walk.darts_map]; exact List.mem_map.mpr ⟨q₀, hq₀, rfl⟩
      exact (X.walkIncStrength_le_walkMinEta d p).trans <|
        (X.walkMinEta_le_of_mem_darts hq_mem).trans <|
          ((X₁.lexProd_eta_le_fst X₂ ha').trans (min_le_left _ _)).trans (hle _ hd₁_mem d₂ h1m)

end SFIGComposition

/-! ### 4. Strong Incidence Domination and Complete FIGs in Compositions -/

section DominationAndComplete

variable {V₁ V₂ : Type*}

/-- If `X₁.lexProd X₂` is a strong fuzzy incidence graph, both factors have positive vertex
memberships, and `D₁`, `D₂` are strong incidence dominating sets of `X₁`, `X₂`, then `D₁ ×ˢ D₂` is
a strong incidence dominating set of `X₁.lexProd X₂`. -/
theorem lexProd_isSIDS_prod {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.lexProd X₂).IsSFIG) (hpos₁ : ∀ a, 0 < X₁.eps a) (hpos₂ : ∀ b, 0 < X₂.eps b)
    {D₁ : Set V₁} {D₂ : Set V₂} (hD₁ : X₁.IsSIDS D₁) (hD₂ : X₂.IsSIDS D₂) :
    (X₁.lexProd X₂).IsSIDS (D₁ ×ˢ D₂) := by
  refine (X₁.lexProd X₂).isSIDS_of_isDominatingSet_activeGraph hS
    ((SimpleGraph.isDominatingSet_iff _ _).mpr ?_)
  rintro ⟨u, v⟩ huv
  by_cases hv : v ∈ D₂
  · obtain ⟨u', hu', ha⟩ :=
      (SimpleGraph.isDominatingSet_iff _ _).mp hD₁.isDominatingSet_activeGraph u fun hu ↦
        huv ⟨hu, hv⟩
    exact ⟨(u', v), ⟨hu', hv⟩,
      (X₁.lexProd_activeGraph_adj_iff X₂ _ _).mpr (Or.inl ⟨ha, hpos₂ v, hpos₂ v⟩)⟩
  · obtain ⟨v', hv', hb⟩ :=
      (SimpleGraph.isDominatingSet_iff _ _).mp hD₂.isDominatingSet_activeGraph v hv
    by_cases hu : u ∈ D₁
    · exact ⟨(u, v'), ⟨hu, hv'⟩,
        (X₁.lexProd_activeGraph_adj_iff X₂ _ _).mpr (Or.inr ⟨rfl, hb, hpos₁ u⟩)⟩
    · obtain ⟨u', hu', ha⟩ :=
        (SimpleGraph.isDominatingSet_iff _ _).mp hD₁.isDominatingSet_activeGraph u hu
      exact ⟨(u', v'), ⟨hu', hv'⟩,
        (X₁.lexProd_activeGraph_adj_iff X₂ _ _).mpr (Or.inl ⟨ha, hpos₂ v, hpos₂ v'⟩)⟩

/-- If `X₁.lexProd X₂` is an `SFIG`, both factors have positive vertex memberships, and `D₁`, `D₂`
are finite `SIDS` of `X₁`, `X₂`, then `D₁ ×ˢ D₂` is an `SIDS` of `X₁.lexProd X₂` and
`(X₁.lexProd X₂).sidn ≤ (X₁.lexProd X₂).sidsWeight (D₁ ×ˢ D₂)`. -/
theorem lexProd_isSIDS_and_sidn_le {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.lexProd X₂).IsSFIG) (hpos₁ : ∀ a, 0 < X₁.eps a) (hpos₂ : ∀ b, 0 < X₂.eps b)
    {D₁ : Finset V₁} {D₂ : Finset V₂}
    (hD₁ : X₁.IsSIDS (D₁ : Set V₁)) (hD₂ : X₂.IsSIDS (D₂ : Set V₂)) :
    (X₁.lexProd X₂).IsSIDS ((D₁ ×ˢ D₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) ∧
      (X₁.lexProd X₂).sidn ≤ (X₁.lexProd X₂).sidsWeight (D₁ ×ˢ D₂) := by
  have hprod : (X₁.lexProd X₂).IsSIDS ((D₁ ×ˢ D₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    rw [Finset.coe_product]; exact lexProd_isSIDS_prod hS hpos₁ hpos₂ hD₁ hD₂
  exact ⟨hprod, (X₁.lexProd X₂).sidn_le_sidsWeight hprod⟩

/-- If `X₁` and `X₂` are strong fuzzy incidence graphs with positive vertex memberships such that
every pair weight in `X₁.etaStar` is at most every pair weight in `X₂.etaStar`, then for any finite
`SIDS` `D₁` of `X₁` and `D₂` of `X₂`, `D₁ ×ˢ D₂` is an `SIDS` of `X₁.lexProd X₂` and bounds
`(X₁.lexProd X₂).sidn`. -/
theorem lexProd_isSIDS_and_sidn_le_of_eta_le
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG)
    (hpos₁ : ∀ a, 0 < X₁.eps a) (hpos₂ : ∀ b, 0 < X₂.eps b)
    (hle : ∀ d₁ ∈ X₁.etaStar, ∀ d₂ ∈ X₂.etaStar, X₁.eta d₁ ≤ X₂.eta d₂)
    {D₁ : Finset V₁} {D₂ : Finset V₂}
    (hD₁ : X₁.IsSIDS (D₁ : Set V₁)) (hD₂ : X₂.IsSIDS (D₂ : Set V₂)) :
    (X₁.lexProd X₂).IsSIDS ((D₁ ×ˢ D₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) ∧
      (X₁.lexProd X₂).sidn ≤ (X₁.lexProd X₂).sidsWeight (D₁ ×ˢ D₂) :=
  lexProd_isSIDS_and_sidn_le (hX₁.lexProd_of_eta_le hX₂ hle) hpos₁ hpos₂ hD₁ hD₂

private def lexZeroVertexPath3 : FuzzyIncidenceGraph (Fin 3) where
  graph := pathGraph 3
  pairMem := Set.univ
  eps := ![0.5, 0.5, 0]
  rho e := if e = s(0, 1) then 0.5 else 0
  eta d := if d.edge = s(0, 1) then 0.5 else 0
  eps_nonneg i := by fin_cases i <;> simp <;> norm_num
  eps_le_one i := by fin_cases i <;> simp <;> norm_num
  rho_nonneg _ := by split_ifs <;> norm_num
  rho_eq_zero_of_notMem e he := by
    induction e with | h a b =>
    have h := (pathGraph3_adj_iff a b).not.mp he; simp only [not_or] at h; simp [h.1]
  rho_le u v := by fin_cases u <;> fin_cases v <;> simp <;> norm_num
  eta_nonneg _ := by split_ifs <;> norm_num
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    rcases d with ⟨⟨a, b⟩, hab⟩; revert hab
    fin_cases a <;> fin_cases b <;> simp [Dart.edge, pathGraph_adj]
    norm_num

/-- Non-trivial counterexample showing that positive vertex memberships in both factors are
necessary for `D₁ ×ˢ D₂` to be a strong incidence dominating set of `X₁.lexProd X₂`: on `Fin 2`
and `Fin 3` with non-trivial active-edge `SFIG`s (`¬ IsTrivialFIG`), when `X₂.eps 2 = 0`,
`D₁ ×ˢ D₂` fails to dominate `(1, 2)` in the strong composition `X₁.lexProd X₂` (and `D₂ ×ˢ D₁`
fails to dominate `(2, 1)` in `X₂.lexProd X₁`). -/
theorem lexProd_eps_zero_not_isSIDS_prod :
    ∃ (X₁ : FuzzyIncidenceGraph (Fin 2)) (X₂ : FuzzyIncidenceGraph (Fin 3))
      (D₁ : Finset (Fin 2)) (D₂ : Finset (Fin 3)),
      ¬ X₁.IsTrivialFIG ∧ ¬ X₂.IsTrivialFIG ∧
      X₁.etaStar.Nonempty ∧ X₂.etaStar.Nonempty ∧
      X₁.IsSFIG ∧ X₂.IsSFIG ∧ (X₁.lexProd X₂).IsSFIG ∧
      (∀ a, 0 < X₁.eps a) ∧ X₂.eps 2 = 0 ∧ 0 < X₂.eps 0 ∧ 0 < X₂.eps 1 ∧
      (∀ d₁ ∈ X₁.etaStar, ∀ d₂ ∈ X₂.etaStar, X₁.eta d₁ ≤ X₂.eta d₂) ∧
      X₁.IsSIDS (D₁ : Set (Fin 2)) ∧ X₂.IsSIDS (D₂ : Set (Fin 3)) ∧
      ¬ (X₁.lexProd X₂).IsSIDS ((D₁ ×ˢ D₂ : Finset (Fin 2 × Fin 3)) : Set (Fin 2 × Fin 3)) ∧
      ¬ (X₂.lexProd X₁).IsSIDS ((D₂ ×ˢ D₁ : Finset (Fin 3 × Fin 2)) : Set (Fin 3 × Fin 2)) := by
  have hS₁ : exam37Left.IsSFIG := isSFIG_of_isAcyclic (isAcyclic_pathGraph 2)
  have hS₂ : lexZeroVertexPath3.IsSFIG := isSFIG_of_isAcyclic (isAcyclic_pathGraph 3)
  have hle : ∀ d₁ ∈ exam37Left.etaStar, ∀ d₂ ∈ lexZeroVertexPath3.etaStar,
      exam37Left.eta d₁ ≤ lexZeroVertexPath3.eta d₂ := by
    intro d₁ _ d₂ hd₂
    rw [lexZeroVertexPath3.mem_etaStar] at hd₂
    change (0 : ℝ) < (if d₂.edge = s(0, 1) then 0.5 else 0) at hd₂
    have he₂ : d₂.edge = s(0, 1) := by by_contra h; simp [h] at hd₂
    change (0.3 : ℝ) ≤ if d₂.edge = s(0, 1) then 0.5 else 0
    simp [he₂]; norm_num
  have hnt₁ : ¬ exam37Left.IsTrivialFIG := by
    rw [exam37Left.isTrivialFIG_iff, Set.ncard_eq_one]
    rintro ⟨a, ha⟩
    have h0 : (0 : Fin 2) ∈ exam37Left.epsStar := by
      rw [exam37Left.mem_epsStar]; simp [exam37Left]; norm_num
    have h1 : (1 : Fin 2) ∈ exam37Left.epsStar := by
      rw [exam37Left.mem_epsStar]; simp [exam37Left]; norm_num
    rw [ha, Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hnt₂ : ¬ lexZeroVertexPath3.IsTrivialFIG := by
    rw [lexZeroVertexPath3.isTrivialFIG_iff, Set.ncard_eq_one]
    rintro ⟨a, ha⟩
    have h0 : (0 : Fin 3) ∈ lexZeroVertexPath3.epsStar := by
      rw [lexZeroVertexPath3.mem_epsStar]; simp [lexZeroVertexPath3]; norm_num
    have h1 : (1 : Fin 3) ∈ lexZeroVertexPath3.epsStar := by
      rw [lexZeroVertexPath3.mem_epsStar]; simp [lexZeroVertexPath3]; norm_num
    rw [ha, Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hne₁ : exam37Left.etaStar.Nonempty :=
    ⟨⟨(0, 1), pathGraph_adj.mpr (Or.inl rfl)⟩,
      (exam37Left.mem_etaStar _).mpr (by change (0 : ℝ) < 0.3; norm_num)⟩
  have hne₂ : lexZeroVertexPath3.etaStar.Nonempty :=
    ⟨⟨(0, 1), pathGraph_adj.mpr (Or.inl rfl)⟩, (lexZeroVertexPath3.mem_etaStar _).mpr
      (by change (0 : ℝ) < 0.5; norm_num)⟩
  refine ⟨exam37Left, lexZeroVertexPath3, {0}, {0, 2}, hnt₁, hnt₂, hne₁, hne₂,
    hS₁, hS₂, hS₁.lexProd_of_eta_le hS₂ hle, ?_, rfl,
    by simp [lexZeroVertexPath3]; norm_num, by simp [lexZeroVertexPath3]; norm_num,
    hle, ?_, ?_, ?_, ?_⟩
  · intro a; fin_cases a <;> simp [exam37Left] <;> norm_num
  · refine exam37Left.isSIDS_of_isDominatingSet_activeGraph hS₁
      ((SimpleGraph.isDominatingSet_iff _ _).mpr ?_)
    intro u hu; fin_cases u
    · exact (hu (Finset.mem_coe.mpr (Finset.mem_singleton_self 0))).elim
    · exact ⟨0, Finset.mem_coe.mpr (Finset.mem_singleton_self 0),
        exam37Left_activeGraph_adj_01.symm⟩
  · refine lexZeroVertexPath3.isSIDS_of_isDominatingSet_activeGraph hS₂
      ((SimpleGraph.isDominatingSet_iff _ _).mpr ?_)
    intro u hu; fin_cases u
    · exact (hu (by decide)).elim
    · refine ⟨0, by decide, (lexZeroVertexPath3.activeGraph_adj 1 0).mpr
        ⟨pathGraph_adj.mpr (Or.inr rfl), ?_, ?_⟩⟩ <;>
        (change (0 : ℝ) < 0.5; norm_num)
    · exact (hu (by decide)).elim
  · intro hSIDS
    obtain ⟨_, _, _, h1, _, _, _⟩ :=
      ((exam37Left.lexProd lexZeroVertexPath3).isSIDS_iff _).mp hSIDS (1, 2) (by decide)
    have hpos := (exam37Left.lexProd lexZeroVertexPath3).eps_pos_of_eta_pos
      (((exam37Left.lexProd lexZeroVertexPath3).mem_etaStar _).mp h1)
    rw [lexProd_eps] at hpos
    exact lt_irrefl (0 : ℝ) (hpos.trans_le ((min_le_right _ _).trans_eq rfl))
  · intro hSIDS
    obtain ⟨_, _, _, h1, _, _, _⟩ :=
      ((lexZeroVertexPath3.lexProd exam37Left).isSIDS_iff _).mp hSIDS (2, 1) (by decide)
    have hpos := (lexZeroVertexPath3.lexProd exam37Left).eps_pos_of_eta_pos
      (((lexZeroVertexPath3.lexProd exam37Left).mem_etaStar _).mp h1)
    rw [lexProd_eps] at hpos
    exact lt_irrefl (0 : ℝ) (hpos.trans_le ((min_le_left _ _).trans_eq rfl))

private lemma min_distrib_left (a b c : ℝ) : min a (min b c) = min (min a b) (min a c) :=
  le_antisymm
    (le_min (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
      (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))))
    (le_min ((min_le_left _ _).trans (min_le_left _ _))
      (le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))))

/-- If both factor fuzzy incidence graphs have effective pairs, then their composition also has
effective pairs. -/
theorem HasEffectivePairs.lexProd {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.HasEffectivePairs) (hX₂ : X₂.HasEffectivePairs) :
    (X₁.lexProd X₂).HasEffectivePairs := by
  intro d hd
  refine ⟨hd, ?_⟩
  rcases (X₁.lexProd_pairMem_iff X₂ d).mp hd with ⟨ha, h1, _⟩ | ⟨hb, ha, h1, _⟩
  · have hrho : (X₁.lexProd X₂).rho d.edge =
        min (X₁.rho s(d.fst.1, d.snd.1)) (min (X₂.eps d.fst.2) (X₂.eps d.snd.2)) := by
      rw [Dart.edge]; exact X₁.lexProd_rho_of_ne_fst_ne_snd X₂ ha.ne d.fst.2 d.snd.2
    rw [X₁.lexProd_eta_of_mem_fst X₂ hd ha, (hX₁ _ h1).2, Dart.edge, lexProd_eps, hrho]
    exact le_antisymm
      (le_min (le_min ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_left _ _)))
        (min_le_min (min_le_right _ _) le_rfl))
      (le_min (min_le_min (min_le_left _ _) (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _)))
  · have hrho : (X₁.lexProd X₂).rho d.edge =
        min (X₁.eps d.fst.1) (X₂.rho s(d.fst.2, d.snd.2)) := by
      rw [Dart.edge, show d.snd = (d.fst.1, d.snd.2) from Prod.ext ha.symm rfl]
      exact X₁.lexProd_rho_same_fst X₂ d.fst.1 d.fst.2 d.snd.2
    rw [X₁.lexProd_eta_of_mem_snd X₂ hd ha hb, (hX₂ _ h1).2, lexProd_eps, hrho]
    exact min_distrib_left _ _ _

/-- The composition of two complete fuzzy incidence graphs (`CFIG`) is a complete fuzzy incidence
graph. -/
theorem IsCompleteFIG.lexProd {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsCompleteFIG) (hX₂ : X₂.IsCompleteFIG) :
    (X₁.lexProd X₂).IsCompleteFIG := by
  have hpair : (X₁.lexProd X₂).pairMem = Set.univ := by
    ext d; simp only [Set.mem_univ, iff_true, lexProd_pairMem_iff]
    rcases lexProd_adj.mp d.adj with ha | ⟨ha, hb⟩
    · refine Or.inl ⟨ha, ?_, ?_⟩ <;> rw [hX₁.2.1] <;> trivial
    · refine Or.inr ⟨hb, ha, ?_, ?_⟩ <;> rw [hX₂.2.1] <;> trivial
  refine ⟨by rw [lexProd_graph, hX₁.1, hX₂.1, SimpleGraph.top_lexProd_top], hpair,
    fun p q hpq ↦ ?_, fun d ↦ ?_⟩
  · by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      have hsq : s(p, q) = s((p.1, p.2), (p.1, q.2)) := by
        rw [show q = (p.1, q.2) from Prod.ext h1.symm rfl]
      rw [hsq, X₁.lexProd_rho_same_fst X₂ p.1 p.2 q.2, hX₂.rho_eq_min p.2 q.2 h2,
        lexProd_eps, lexProd_eps, ← h1]
      exact min_distrib_left _ _ _
    · rw [show s(p, q) = s((p.1, p.2), (q.1, q.2)) from rfl,
        X₁.lexProd_rho_of_ne_fst_ne_snd X₂ h1 p.2 q.2, hX₁.rho_eq_min p.1 q.1 h1,
        lexProd_eps, lexProd_eps]
      simp only [min_assoc]; congr 1
      rw [← min_assoc (X₁.eps q.1) (X₂.eps p.2) (X₂.eps q.2),
        min_comm (X₁.eps q.1) (X₂.eps p.2), min_assoc]
  · exact (hX₁.hasEffectivePairs.lexProd hX₂.hasEffectivePairs d (hpair ▸ Set.mem_univ d)).2

end DominationAndComplete

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
