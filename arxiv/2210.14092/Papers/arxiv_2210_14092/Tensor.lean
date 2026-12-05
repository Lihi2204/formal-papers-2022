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

public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Papers.arxiv_2210_14092.Domination
public import Papers.arxiv_2210_14092.Cycles
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Strong Incidence Domination in Tensor Products of Fuzzy Incidence Graphs

Formalization of the tensor product $X_1 \diamond X_2$ of fuzzy incidence graphs, preservation of
effective pairs, the complete-graph counterexample showing that the tensor product of two `CFIG`s
need not be a `CFIG`, preservation of strong pairs and strong fuzzy incidence graphs (`SFIG`), and
strong incidence dominating sets (`SIDS`) with strong incidence domination number (`SIDN`) bounds
in tensor products, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.tensorProdPairMem`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.tensorProd`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.HasEffectivePairs.tensorProd`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.exam32Left`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.exam32Right`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.tensorProd_not_isCompleteFIG_counterexample`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsStrongPair.tensorProd`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsSFIG.tensorProd`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.tensorProd_isSIDS_left`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.tensorProd_isSIDS_right`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.tensorProd_isSIDS_and_sidn_le`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.tensorProd_vertexStrongWeight_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Section 5:
- `\label{29}` (Definition): `FuzzyIncidenceGraph.tensorProd`.
- `\label{30}` (Theorem): `FuzzyIncidenceGraph.HasEffectivePairs.tensorProd`.
- `\label{31}` (Remark) and `\label{32}` (Example, Fig. 4): `FuzzyIncidenceGraph.exam32Left`,
  `FuzzyIncidenceGraph.exam32Right`,
  `FuzzyIncidenceGraph.tensorProd_not_isCompleteFIG_counterexample`.
- `\label{33}` (Theorem): `FuzzyIncidenceGraph.IsSFIG.tensorProd`.
- `\label{34}` (Theorem): `FuzzyIncidenceGraph.tensorProd_isSIDS_left`,
  `FuzzyIncidenceGraph.tensorProd_isSIDS_right`,
  `FuzzyIncidenceGraph.tensorProd_isSIDS_and_sidn_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

namespace FuzzyIncidenceGraph

/-! ### 1. Tensor Product of Fuzzy Incidence Graphs -/

section TensorProdDef

variable {V₁ V₂ : Type*}

/-- Edge weight helper for the tensor product of two fuzzy incidence graphs. -/
def tensorProdRhoFn
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) (p q : V₁ × V₂) : ℝ :=
  min (X₁.rho s(p.1, q.1)) (X₂.rho s(p.2, q.2))

lemma tensorProdRhoFn_symm
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) (p q : V₁ × V₂) :
    tensorProdRhoFn X₁ X₂ p q = tensorProdRhoFn X₁ X₂ q p := by
  simp only [tensorProdRhoFn, Sym2.eq_swap]

/-- Directed incidence pair set for the tensor product $X_1 \diamond X_2$ of two fuzzy incidence
graphs: a dart belongs to `tensorProdPairMem X₁ X₂` iff both orientations of its first-coordinate
and second-coordinate factor edges belong to `X₁.pairMem` and `X₂.pairMem` respectively. -/
def tensorProdPairMem
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) :
    Set (X₁.graph.tensorProd X₂.graph).Dart :=
  {d |
    (⟨(d.fst.1, d.snd.1), d.adj.1⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
    (⟨(d.snd.1, d.fst.1), d.adj.1.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
    (⟨(d.fst.2, d.snd.2), d.adj.2⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
    (⟨(d.snd.2, d.fst.2), d.adj.2.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem}

/-- The tensor product $X_1 \diamond X_2$ of two fuzzy incidence graphs `X₁` and `X₂`. Its
underlying simple graph is `X₁.graph.tensorProd X₂.graph`, vertex memberships are
$\min(\varepsilon_1(a), \varepsilon_2(b))$, edge memberships are
$\min(\rho_1(a_1 a_2), \rho_2(b_1 b_2))$, and directed incidence pair memberships take
$\min(\eta_1(a_1, a_1 a_2), \eta_2(b_1, b_1 b_2))$ on `tensorProdPairMem X₁ X₂` (and `0`
otherwise). -/
noncomputable def tensorProd
    (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂) :
    FuzzyIncidenceGraph (V₁ × V₂) where
  graph := X₁.graph.tensorProd X₂.graph
  pairMem := tensorProdPairMem X₁ X₂
  eps p := min (X₁.eps p.1) (X₂.eps p.2)
  rho := Sym2.lift ⟨tensorProdRhoFn X₁ X₂, tensorProdRhoFn_symm X₁ X₂⟩
  eta d := by
    classical
    exact if d ∈ tensorProdPairMem X₁ X₂ then
      min (X₁.eta ⟨(d.fst.1, d.snd.1), d.adj.1⟩) (X₂.eta ⟨(d.fst.2, d.snd.2), d.adj.2⟩)
    else 0
  eps_nonneg p := le_min (X₁.eps_nonneg p.1) (X₂.eps_nonneg p.2)
  eps_le_one p := (min_le_left _ _).trans (X₁.eps_le_one p.1)
  rho_nonneg e := by
    induction e with | h p q =>
    exact le_min (X₁.rho_nonneg _) (X₂.rho_nonneg _)
  rho_eq_zero_of_notMem e he := by
    induction e with | h p q =>
    change min (X₁.rho s(p.1, q.1)) (X₂.rho s(p.2, q.2)) = 0
    have hnot : ¬ (X₁.graph.Adj p.1 q.1 ∧ X₂.graph.Adj p.2 q.2) := fun h ↦
      he (SimpleGraph.tensorProd_adj.mpr h)
    by_cases h1 : X₁.graph.Adj p.1 q.1
    · have h2 : s(p.2, q.2) ∉ X₂.graph.edgeSet := fun hm ↦ hnot ⟨h1, hm⟩
      rw [X₂.rho_eq_zero_of_notMem _ h2, min_eq_right (X₁.rho_nonneg _)]
    · have h1' : s(p.1, q.1) ∉ X₁.graph.edgeSet := h1
      rw [X₁.rho_eq_zero_of_notMem _ h1', min_eq_left (X₂.rho_nonneg _)]
  rho_le p q := by
    change min (X₁.rho s(p.1, q.1)) (X₂.rho s(p.2, q.2)) ≤
      min (min (X₁.eps p.1) (X₂.eps p.2)) (min (X₁.eps q.1) (X₂.eps q.2))
    refine le_min
      (le_min ((min_le_left _ _).trans (X₁.rho_le_eps_left p.1 q.1))
        ((min_le_right _ _).trans (X₂.rho_le_eps_left p.2 q.2)))
      (le_min ((min_le_left _ _).trans (X₁.rho_le_eps_right p.1 q.1))
        ((min_le_right _ _).trans (X₂.rho_le_eps_right p.2 q.2)))
  eta_nonneg d := by
    classical
    split_ifs
    · exact le_min (X₁.eta_nonneg _) (X₂.eta_nonneg _)
    · exact le_rfl
  eta_eq_zero_of_notMem d hd := by
    classical
    exact ite_eq_right_iff.mpr fun hm ↦ False.elim (hd hm)
  eta_le d := by
    classical
    split_ifs
    · refine le_min
        (le_min ((min_le_left _ _).trans (X₁.eta_le_eps_fst _))
          ((min_le_right _ _).trans (X₂.eta_le_eps_fst _))) ?_
      change _ ≤ min (X₁.rho s(d.fst.1, d.snd.1)) (X₂.rho s(d.fst.2, d.snd.2))
      exact min_le_min (X₁.eta_le_rho _) (X₂.eta_le_rho _)
    · refine le_min (le_min (X₁.eps_nonneg _) (X₂.eps_nonneg _)) ?_
      change 0 ≤ min (X₁.rho s(d.fst.1, d.snd.1)) (X₂.rho s(d.fst.2, d.snd.2))
      exact le_min (X₁.rho_nonneg _) (X₂.rho_nonneg _)

variable (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂)

@[simp]
theorem tensorProd_graph : (X₁.tensorProd X₂).graph = X₁.graph.tensorProd X₂.graph := rfl

@[simp, grind =]
theorem tensorProd_eps (p : V₁ × V₂) :
    (X₁.tensorProd X₂).eps p = min (X₁.eps p.1) (X₂.eps p.2) := rfl

theorem tensorProd_pairMem_iff (d : (X₁.tensorProd X₂).graph.Dart) :
    d ∈ (X₁.tensorProd X₂).pairMem ↔
      (⟨(d.fst.1, d.snd.1), d.adj.1⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
      (⟨(d.snd.1, d.fst.1), d.adj.1.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
      (⟨(d.fst.2, d.snd.2), d.adj.2⟩ : X₂.graph.Dart) ∈ X₂.pairMem ∧
      (⟨(d.snd.2, d.fst.2), d.adj.2.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem :=
  Iff.rfl

theorem symm_mem_tensorProd_pairMem_iff (d : (X₁.tensorProd X₂).graph.Dart) :
    d.symm ∈ (X₁.tensorProd X₂).pairMem ↔ d ∈ (X₁.tensorProd X₂).pairMem := by
  simp only [tensorProd_pairMem_iff]
  tauto

@[simp, grind =]
theorem tensorProd_rho (p q : V₁ × V₂) :
    (X₁.tensorProd X₂).rho s(p, q) = min (X₁.rho s(p.1, q.1)) (X₂.rho s(p.2, q.2)) := rfl

theorem tensorProd_rho_edge (d : (X₁.tensorProd X₂).graph.Dart) :
    (X₁.tensorProd X₂).rho d.edge =
      min (X₁.rho s(d.fst.1, d.snd.1)) (X₂.rho s(d.fst.2, d.snd.2)) := rfl

theorem tensorProd_eta (d : (X₁.tensorProd X₂).graph.Dart) :
    (X₁.tensorProd X₂).eta d =
      let _ := Classical.propDecidable (d ∈ (X₁.tensorProd X₂).pairMem)
      if d ∈ (X₁.tensorProd X₂).pairMem then
        min (X₁.eta ⟨(d.fst.1, d.snd.1), d.adj.1⟩) (X₂.eta ⟨(d.fst.2, d.snd.2), d.adj.2⟩)
      else 0 := rfl

theorem tensorProd_eta_of_mem {d : (X₁.tensorProd X₂).graph.Dart}
    (hd : d ∈ (X₁.tensorProd X₂).pairMem) :
    (X₁.tensorProd X₂).eta d =
      min (X₁.eta ⟨(d.fst.1, d.snd.1), d.adj.1⟩) (X₂.eta ⟨(d.fst.2, d.snd.2), d.adj.2⟩) := by
  classical
  change (if d ∈ tensorProdPairMem X₁ X₂ then _ else 0) = _
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hd)

theorem tensorProd_eta_le_left (d : (X₁.tensorProd X₂).graph.Dart) :
    (X₁.tensorProd X₂).eta d ≤ X₁.eta ⟨(d.fst.1, d.snd.1), d.adj.1⟩ := by
  by_cases hd : d ∈ (X₁.tensorProd X₂).pairMem
  · rw [X₁.tensorProd_eta_of_mem X₂ hd]
    exact min_le_left _ _
  · rw [(X₁.tensorProd X₂).eta_eq_zero_of_notMem d hd]
    exact X₁.eta_nonneg _

theorem tensorProd_eta_le_right (d : (X₁.tensorProd X₂).graph.Dart) :
    (X₁.tensorProd X₂).eta d ≤ X₂.eta ⟨(d.fst.2, d.snd.2), d.adj.2⟩ := by
  by_cases hd : d ∈ (X₁.tensorProd X₂).pairMem
  · rw [X₁.tensorProd_eta_of_mem X₂ hd]
    exact min_le_right _ _
  · rw [(X₁.tensorProd X₂).eta_eq_zero_of_notMem d hd]
    exact X₂.eta_nonneg _

theorem tensorProd_etaStar_iff (d : (X₁.tensorProd X₂).graph.Dart) :
    d ∈ (X₁.tensorProd X₂).etaStar ↔
      (⟨(d.fst.1, d.snd.1), d.adj.1⟩ : X₁.graph.Dart) ∈ X₁.etaStar ∧
      (⟨(d.snd.1, d.fst.1), d.adj.1.symm⟩ : X₁.graph.Dart) ∈ X₁.pairMem ∧
      (⟨(d.fst.2, d.snd.2), d.adj.2⟩ : X₂.graph.Dart) ∈ X₂.etaStar ∧
      (⟨(d.snd.2, d.fst.2), d.adj.2.symm⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
  rw [(X₁.tensorProd X₂).mem_etaStar, X₁.mem_etaStar, X₂.mem_etaStar]
  constructor
  · intro hpos
    have hmem := (X₁.tensorProd X₂).mem_pairMem_of_eta_pos hpos
    rw [X₁.tensorProd_eta_of_mem X₂ hmem, lt_min_iff] at hpos
    have ⟨_, h1s, _, h2s⟩ := (X₁.tensorProd_pairMem_iff X₂ d).mp hmem
    exact ⟨hpos.1, h1s, hpos.2, h2s⟩
  · rintro ⟨h1, h1s, h2, h2s⟩
    have hmem : d ∈ (X₁.tensorProd X₂).pairMem :=
      (X₁.tensorProd_pairMem_iff X₂ d).mpr
        ⟨X₁.mem_pairMem_of_eta_pos h1, h1s, X₂.mem_pairMem_of_eta_pos h2, h2s⟩
    rw [X₁.tensorProd_eta_of_mem X₂ hmem, lt_min_iff]
    exact ⟨h1, h2⟩

theorem tensorProd_activeGraph_adj_iff (p q : V₁ × V₂) :
    (X₁.tensorProd X₂).activeGraph.Adj p q ↔
      X₁.activeGraph.Adj p.1 q.1 ∧ X₂.activeGraph.Adj p.2 q.2 := by
  rw [(X₁.tensorProd X₂).activeGraph_adj_def, X₁.activeGraph_adj_def, X₂.activeGraph_adj_def]
  constructor
  · rintro ⟨h, h1, h2⟩
    obtain ⟨h1a, _, h2a, _⟩ := (X₁.tensorProd_etaStar_iff X₂ ⟨(p, q), h⟩).mp h1
    obtain ⟨h1b, _, h2b, _⟩ := (X₁.tensorProd_etaStar_iff X₂ ⟨(q, p), h.symm⟩).mp h2
    exact ⟨⟨h.1, h1a, h1b⟩, ⟨h.2, h2a, h2b⟩⟩
  · rintro ⟨⟨h1, h1a, h1b⟩, ⟨h2, h2a, h2b⟩⟩
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩
    · exact (X₁.tensorProd_etaStar_iff X₂ ⟨(p, q), ⟨h1, h2⟩⟩).mpr
        ⟨h1a, X₁.etaStar_subset_pairMem h1b, h2a, X₂.etaStar_subset_pairMem h2b⟩
    · exact (X₁.tensorProd_etaStar_iff X₂ ⟨(q, p), ⟨h1.symm, h2.symm⟩⟩).mpr
        ⟨h1b, X₁.etaStar_subset_pairMem h1a, h2b, X₂.etaStar_subset_pairMem h2a⟩

@[simp]
theorem tensorProd_activeGraph :
    (X₁.tensorProd X₂).activeGraph = X₁.activeGraph.tensorProd X₂.activeGraph := by
  ext p q
  exact X₁.tensorProd_activeGraph_adj_iff X₂ p q

end TensorProdDef

/-! ### 2. Effective Pairs and Complete-Graph Counterexample -/

section EffectiveAndCounterexample

variable {V₁ V₂ : Type*}

/-- If `X₁` and `X₂` have effective pairs, then their tensor product `X₁.tensorProd X₂` also has
effective pairs. -/
theorem HasEffectivePairs.tensorProd
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.HasEffectivePairs) (hX₂ : X₂.HasEffectivePairs) :
    (X₁.tensorProd X₂).HasEffectivePairs := by
  intro d hd
  refine ⟨hd, ?_⟩
  have ⟨hd1, _, hd2, _⟩ := (X₁.tensorProd_pairMem_iff X₂ d).mp hd
  have he1 := (hX₁ _ hd1).2
  have he2 := (hX₂ _ hd2).2
  rw [X₁.tensorProd_eta_of_mem X₂ hd, he1, he2, X₁.tensorProd_eps X₂ d.fst,
    X₁.tensorProd_rho_edge X₂ d]
  change min (min (X₁.eps d.fst.1) (X₁.rho s(d.fst.1, d.snd.1)))
      (min (X₂.eps d.fst.2) (X₂.rho s(d.fst.2, d.snd.2))) =
    min (min (X₁.eps d.fst.1) (X₂.eps d.fst.2))
      (min (X₁.rho s(d.fst.1, d.snd.1)) (X₂.rho s(d.fst.2, d.snd.2)))
  exact min_min_min_comm _ _ _ _

/-- Vertex memberships `![0.1, 0.3, 0.2]` for the left factor `exam32Left` on $K_3$. -/
def exam32LeftEps : Fin 3 → ℝ := ![0.1, 0.3, 0.2]

lemma exam32LeftEps_nonneg (i : Fin 3) : 0 ≤ exam32LeftEps i := by
  fin_cases i <;> simp [exam32LeftEps] <;> norm_num

/-- Edge membership helper for `exam32Left`. -/
def exam32LeftRhoFn (u v : Fin 3) : ℝ :=
  if u = v then 0 else min (exam32LeftEps u) (exam32LeftEps v)

lemma exam32LeftRhoFn_symm (u v : Fin 3) :
    exam32LeftRhoFn u v = exam32LeftRhoFn v u := by
  dsimp [exam32LeftRhoFn]
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := Ne.symm h
    simp only [h, h', ↓reduceIte, min_comm]

/-- Left factor `CFIG` on $K_3$ (`Fin 3`, vertices $a = 0, b = 1, c = 2$ with vertex memberships
`0.1, 0.3, 0.2`) showing that the tensor product of two `CFIG`s need not be complete. -/
def exam32Left : FuzzyIncidenceGraph (Fin 3) where
  graph := ⊤
  pairMem := Set.univ
  eps := exam32LeftEps
  rho := Sym2.lift ⟨exam32LeftRhoFn, exam32LeftRhoFn_symm⟩
  eta d := min (exam32LeftEps d.fst) (min (exam32LeftEps d.fst) (exam32LeftEps d.snd))
  eps_nonneg := exam32LeftEps_nonneg
  eps_le_one i := by fin_cases i <;> simp [exam32LeftEps] <;> norm_num
  rho_nonneg e := by
    induction e with | h u v =>
    change 0 ≤ exam32LeftRhoFn u v
    dsimp [exam32LeftRhoFn]
    split_ifs
    · exact le_rfl
    · exact le_min (exam32LeftEps_nonneg u) (exam32LeftEps_nonneg v)
  rho_eq_zero_of_notMem e he := by
    induction e with | h u v =>
    have huv : u = v := not_ne_iff.mp he
    change exam32LeftRhoFn u v = 0
    simp [exam32LeftRhoFn, huv]
  rho_le u v := by
    change exam32LeftRhoFn u v ≤ min (exam32LeftEps u) (exam32LeftEps v)
    dsimp [exam32LeftRhoFn]
    split_ifs
    · exact le_min (exam32LeftEps_nonneg u) (exam32LeftEps_nonneg v)
    · exact le_rfl
  eta_nonneg d :=
    le_min (exam32LeftEps_nonneg d.fst)
      (le_min (exam32LeftEps_nonneg d.fst) (exam32LeftEps_nonneg d.snd))
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    refine le_min (min_le_left _ _) ?_
    change _ ≤ exam32LeftRhoFn d.fst d.snd
    simp [exam32LeftRhoFn, d.fst_ne_snd]

/-- Vertex memberships `![0.4, 0.2]` for the right factor `exam32Right` on $K_2$. -/
def exam32RightEps : Fin 2 → ℝ := ![0.4, 0.2]

lemma exam32RightEps_nonneg (i : Fin 2) : 0 ≤ exam32RightEps i := by
  fin_cases i <;> simp [exam32RightEps] <;> norm_num

/-- Edge membership helper for `exam32Right`. -/
def exam32RightRhoFn (u v : Fin 2) : ℝ :=
  if u = v then 0 else min (exam32RightEps u) (exam32RightEps v)

lemma exam32RightRhoFn_symm (u v : Fin 2) :
    exam32RightRhoFn u v = exam32RightRhoFn v u := by
  dsimp [exam32RightRhoFn]
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := Ne.symm h
    simp only [h, h', ↓reduceIte, min_comm]

/-- Right factor `CFIG` on $K_2$ (`Fin 2`, vertices $u = 0, v = 1$ with vertex memberships
`0.4, 0.2`) showing that the tensor product of two `CFIG`s need not be complete. -/
def exam32Right : FuzzyIncidenceGraph (Fin 2) where
  graph := ⊤
  pairMem := Set.univ
  eps := exam32RightEps
  rho := Sym2.lift ⟨exam32RightRhoFn, exam32RightRhoFn_symm⟩
  eta d := min (exam32RightEps d.fst) (min (exam32RightEps d.fst) (exam32RightEps d.snd))
  eps_nonneg := exam32RightEps_nonneg
  eps_le_one i := by fin_cases i <;> simp [exam32RightEps] <;> norm_num
  rho_nonneg e := by
    induction e with | h u v =>
    change 0 ≤ exam32RightRhoFn u v
    dsimp [exam32RightRhoFn]
    split_ifs
    · exact le_rfl
    · exact le_min (exam32RightEps_nonneg u) (exam32RightEps_nonneg v)
  rho_eq_zero_of_notMem e he := by
    induction e with | h u v =>
    have huv : u = v := not_ne_iff.mp he
    change exam32RightRhoFn u v = 0
    simp [exam32RightRhoFn, huv]
  rho_le u v := by
    change exam32RightRhoFn u v ≤ min (exam32RightEps u) (exam32RightEps v)
    dsimp [exam32RightRhoFn]
    split_ifs
    · exact le_min (exam32RightEps_nonneg u) (exam32RightEps_nonneg v)
    · exact le_rfl
  eta_nonneg d :=
    le_min (exam32RightEps_nonneg d.fst)
      (le_min (exam32RightEps_nonneg d.fst) (exam32RightEps_nonneg d.snd))
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    refine le_min (min_le_left _ _) ?_
    change _ ≤ exam32RightRhoFn d.fst d.snd
    simp [exam32RightRhoFn, d.fst_ne_snd]

/-- Both `exam32Left` ($K_3$) and `exam32Right` ($K_2$) are complete fuzzy incidence graphs, while
their tensor product `exam32Left.tensorProd exam32Right` is not a complete fuzzy incidence graph
(although it still has effective pairs and is an `SFIG`). -/
theorem tensorProd_not_isCompleteFIG_counterexample :
    exam32Left.IsCompleteFIG ∧ exam32Right.IsCompleteFIG ∧
      ¬ (exam32Left.tensorProd exam32Right).IsCompleteFIG ∧
      (exam32Left.tensorProd exam32Right).HasEffectivePairs := by
  have hL : exam32Left.IsCompleteFIG := by
    refine ⟨rfl, rfl, fun u v huv ↦ ?_, fun d ↦ ?_⟩
    · change exam32LeftRhoFn u v = min (exam32LeftEps u) (exam32LeftEps v)
      simp [exam32LeftRhoFn, huv]
    · change min (exam32LeftEps d.fst) (min (exam32LeftEps d.fst) (exam32LeftEps d.snd)) =
        min (exam32LeftEps d.fst) (exam32LeftRhoFn d.fst d.snd)
      simp [exam32LeftRhoFn, d.fst_ne_snd]
  have hR : exam32Right.IsCompleteFIG := by
    refine ⟨rfl, rfl, fun u v huv ↦ ?_, fun d ↦ ?_⟩
    · change exam32RightRhoFn u v = min (exam32RightEps u) (exam32RightEps v)
      simp [exam32RightRhoFn, huv]
    · change min (exam32RightEps d.fst) (min (exam32RightEps d.fst) (exam32RightEps d.snd)) =
        min (exam32RightEps d.fst) (exam32RightRhoFn d.fst d.snd)
      simp [exam32RightRhoFn, d.fst_ne_snd]
  have hnotC : ¬ (exam32Left.tensorProd exam32Right).IsCompleteFIG := by
    intro hc
    have hadj : (exam32Left.tensorProd exam32Right).graph.Adj (0, 0) (0, 1) :=
      hc.adj (by decide)
    rw [exam32Left.tensorProd_graph exam32Right, SimpleGraph.tensorProd_adj] at hadj
    exact exam32Left.graph.loopless.irrefl 0 hadj.1
  exact ⟨hL, hR, hnotC, hL.hasEffectivePairs.tensorProd hR.hasEffectivePairs⟩

end EffectiveAndCounterexample

/-! ### 3. Strong Pairs and SFIG Preservation -/

section SFIGPreservation

private lemma walkMinEta_le_of_proj {V W : Type*}
    {X : FuzzyIncidenceGraph V} {Y : FuzzyIncidenceGraph W}
    (π : V → W)
    (hadj_map : ∀ {u v}, X.graph.Adj u v → Y.graph.Adj (π u) (π v))
    (hact_map : ∀ {u v}, X.activeGraph.Adj u v → Y.activeGraph.Adj (π u) (π v))
    (heta_le : ∀ r : X.graph.Dart, X.eta r ≤ Y.eta ⟨(π r.fst, π r.snd), hadj_map r.adj⟩)
    (d : X.graph.Dart) (d' : Y.graph.Dart)
    {u v : V} (w : (X.activeGraph.deleteEdges {d.edge}).Walk u v)
    (hne : ∀ q ∈ (w.map (SimpleGraph.Hom.ofLE
        ((SimpleGraph.deleteEdges_le {d.edge}).trans X.activeGraph_le))).darts,
      s(π q.fst, π q.snd) ≠ d'.edge) :
    ∃ w' : (Y.activeGraph.deleteEdges {d'.edge}).Walk (π u) (π v),
      X.walkMinEta (w.map (SimpleGraph.Hom.ofLE
          ((SimpleGraph.deleteEdges_le {d.edge}).trans X.activeGraph_le))) ≤
        Y.walkMinEta (w'.map (SimpleGraph.Hom.ofLE
          ((SimpleGraph.deleteEdges_le {d'.edge}).trans Y.activeGraph_le))) := by
  induction w with
  | nil =>
    exact ⟨.nil, le_rfl⟩
  | @cons a b c hadj rest ih =>
    have hhead_ne : s(π a, π b) ≠ d'.edge :=
      hne ⟨(a, b), X.activeGraph_le (deleteEdges_adj.mp hadj).1⟩
        (by rw [Walk.map_cons, Walk.darts_cons]; exact List.mem_cons_self ..)
    have hadj' : (Y.activeGraph.deleteEdges {d'.edge}).Adj (π a) (π b) :=
      deleteEdges_adj.mpr ⟨hact_map (deleteEdges_adj.mp hadj).1, hhead_ne⟩
    have hrest_ne : ∀ q ∈ (rest.map (SimpleGraph.Hom.ofLE
        ((SimpleGraph.deleteEdges_le {d.edge}).trans X.activeGraph_le))).darts,
        s(π q.fst, π q.snd) ≠ d'.edge :=
      fun q hq ↦ hne q (by rw [Walk.map_cons, Walk.darts_cons]; exact List.mem_cons_of_mem _ hq)
    obtain ⟨rest', hrest_le⟩ := ih hrest_ne
    refine ⟨.cons hadj' rest', ?_⟩
    simp only [Walk.map_cons, walkMinEta_cons]
    refine min_le_min ?_ hrest_le
    rw [stepMinEta_def, stepMinEta_def]
    exact min_le_min
      (heta_le ⟨(a, b), X.activeGraph_le (deleteEdges_adj.mp hadj).1⟩)
      (heta_le ⟨(b, a), (X.activeGraph_le (deleteEdges_adj.mp hadj).1).symm⟩)

private lemma walkIncStrength_le_of_proj_isStrongPair {V W : Type*}
    {X : FuzzyIncidenceGraph V} {Y : FuzzyIncidenceGraph W}
    (π : V → W)
    (hadj_map : ∀ {u v}, X.graph.Adj u v → Y.graph.Adj (π u) (π v))
    (hact_map : ∀ {u v}, X.activeGraph.Adj u v → Y.activeGraph.Adj (π u) (π v))
    (heta_le : ∀ r : X.graph.Dart, X.eta r ≤ Y.eta ⟨(π r.fst, π r.snd), hadj_map r.adj⟩)
    (d : X.graph.Dart)
    (hd' : Y.IsStrongPair ⟨(π d.fst, π d.snd), hadj_map d.adj⟩)
    (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    X.walkIncStrength d p ≤ Y.eta ⟨(π d.fst, π d.snd), hadj_map d.adj⟩ := by
  classical
  let d' : Y.graph.Dart := ⟨(π d.fst, π d.snd), hadj_map d.adj⟩
  let fdel := SimpleGraph.Hom.ofLE ((SimpleGraph.deleteEdges_le {d.edge}).trans X.activeGraph_le)
  by_cases hhit : ∃ q ∈ (p.map fdel).darts, s(π q.fst, π q.snd) = d'.edge
  · obtain ⟨q, hq, hq_eq⟩ := hhit
    rw [Dart.edge, Sym2.eq_iff] at hq_eq
    rcases hq_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hq_d' : (⟨(π q.fst, π q.snd), hadj_map q.adj⟩ : Y.graph.Dart) = d' :=
        Dart.ext _ _ (Prod.ext h1 h2)
      calc
        X.walkIncStrength d p ≤ X.walkMinEta (p.map fdel) := X.walkIncStrength_le_walkMinEta d p
        _ ≤ X.eta q := X.walkMinEta_le_of_mem_darts hq
        _ ≤ Y.eta ⟨(π q.fst, π q.snd), hadj_map q.adj⟩ := heta_le q
        _ = Y.eta d' := congrArg Y.eta hq_d'
    · have hq_d' : (⟨(π q.symm.fst, π q.symm.snd), hadj_map q.symm.adj⟩ : Y.graph.Dart) = d' :=
        Dart.ext _ _ (Prod.ext h2 h1)
      calc
        X.walkIncStrength d p ≤ X.walkMinEta (p.map fdel) := X.walkIncStrength_le_walkMinEta d p
        _ ≤ X.eta q.symm := X.walkMinEta_le_symm_of_mem_darts hq
        _ ≤ Y.eta ⟨(π q.symm.fst, π q.symm.snd), hadj_map q.symm.adj⟩ := heta_le q.symm
        _ = Y.eta d' := congrArg Y.eta hq_d'
  · push Not at hhit
    obtain ⟨p', hp'_le⟩ := walkMinEta_le_of_proj π hadj_map hact_map heta_le d d' p hhit
    have hsymm_le : X.eta d.symm ≤ Y.eta d'.symm := heta_le d.symm
    have hstr_le : X.walkIncStrength d p ≤ Y.walkIncStrength d' p' :=
      min_le_min hp'_le hsymm_le
    exact hstr_le.trans
      ((Y.walkIncStrength_walk_le_etaPrimeInfty p').trans
        ((Y.isStrongPair_iff_etaPrimeInfty_le d').mp hd'))

variable {V₁ V₂ : Type*}

/-- If both factor projections of a dart `d ∈ (X₁.tensorProd X₂).pairMem` are strong pairs in `X₁`
and `X₂`, then `d` is a strong pair in `X₁.tensorProd X₂`. -/
theorem IsStrongPair.tensorProd
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {d : (X₁.tensorProd X₂).graph.Dart}
    (hd : d ∈ (X₁.tensorProd X₂).pairMem)
    (hd₁ : X₁.IsStrongPair ⟨(d.fst.1, d.snd.1), d.adj.1⟩)
    (hd₂ : X₂.IsStrongPair ⟨(d.fst.2, d.snd.2), d.adj.2⟩) :
    (X₁.tensorProd X₂).IsStrongPair d := by
  rw [(X₁.tensorProd X₂).isStrongPair_iff_etaPrimeInfty_le,
    (X₁.tensorProd X₂).etaPrimeInfty_le_iff ((X₁.tensorProd X₂).eta_nonneg d),
    X₁.tensorProd_eta_of_mem X₂ hd]
  intro p _ _
  refine le_min ?_ ?_
  · exact walkIncStrength_le_of_proj_isStrongPair
      (X := X₁.tensorProd X₂) (Y := X₁) Prod.fst
      (fun h ↦ h.1)
      (fun h ↦ ((X₁.tensorProd_activeGraph_adj_iff X₂ _ _).mp h).1)
      (X₁.tensorProd_eta_le_left X₂) d hd₁ p
  · exact walkIncStrength_le_of_proj_isStrongPair
      (X := X₁.tensorProd X₂) (Y := X₂) Prod.snd
      (fun h ↦ h.2)
      (fun h ↦ ((X₁.tensorProd_activeGraph_adj_iff X₂ _ _).mp h).2)
      (X₁.tensorProd_eta_le_right X₂) d hd₂ p

/-- The tensor product of two strong fuzzy incidence graphs (`SFIG`s) is a strong fuzzy incidence
graph. -/
theorem IsSFIG.tensorProd
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG) :
    (X₁.tensorProd X₂).IsSFIG := by
  intro d hd
  have hmem := (X₁.tensorProd X₂).etaStar_subset_pairMem hd
  obtain ⟨h1, _, h2, _⟩ := (X₁.tensorProd_etaStar_iff X₂ d).mp hd
  exact IsStrongPair.tensorProd hmem (hX₁ _ h1) (hX₂ _ h2)

end SFIGPreservation

/-! ### 4. Strong Incidence Domination in Tensor Products -/

section Domination

variable {V₁ V₂ : Type*}

/-- Strong incidence neighbors are preserved coordinatewise under the tensor product. -/
theorem IsSIN.tensorProd
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    {u u' : V₁} {v v' : V₂}
    (hu : X₁.IsSIN u u') (hv : X₂.IsSIN v v') :
    (X₁.tensorProd X₂).IsSIN (u, v) (u', v') := by
  obtain ⟨ha, ha1, ha2, sa1, sa2⟩ := hu
  obtain ⟨hb, hb1, hb2, sb1, sb2⟩ := hv
  have h1 : (⟨((u, v), (u', v')), ⟨ha, hb⟩⟩ : (X₁.tensorProd X₂).graph.Dart) ∈
      (X₁.tensorProd X₂).etaStar :=
    (X₁.tensorProd_etaStar_iff X₂ _).mpr
      ⟨ha1, X₁.etaStar_subset_pairMem ha2, hb1, X₂.etaStar_subset_pairMem hb2⟩
  have h2 : (⟨((u', v'), (u, v)), ⟨ha.symm, hb.symm⟩⟩ : (X₁.tensorProd X₂).graph.Dart) ∈
      (X₁.tensorProd X₂).etaStar :=
    (X₁.tensorProd_etaStar_iff X₂ _).mpr
      ⟨ha2, X₁.etaStar_subset_pairMem ha1, hb2, X₂.etaStar_subset_pairMem hb1⟩
  exact ⟨⟨ha, hb⟩, h1, h2,
    IsStrongPair.tensorProd ((X₁.tensorProd X₂).etaStar_subset_pairMem h1) sa1 sb1,
    IsStrongPair.tensorProd ((X₁.tensorProd X₂).etaStar_subset_pairMem h2) sa2 sb2⟩

/-- In the tensor product of two `SFIG`s, two pairs are strong incidence neighbors iff they are
strong incidence neighbors in both factor graphs. -/
theorem tensorProd_isSIN_iff_of_isSFIG
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG) (p q : V₁ × V₂) :
    (X₁.tensorProd X₂).IsSIN p q ↔ X₁.IsSIN p.1 q.1 ∧ X₂.IsSIN p.2 q.2 := by
  have hX : (X₁.tensorProd X₂).IsSFIG := hX₁.tensorProd hX₂
  rw [← (X₁.tensorProd X₂).strongNeighborGraph_adj, ← X₁.strongNeighborGraph_adj,
    ← X₂.strongNeighborGraph_adj, hX.strongNeighborGraph_eq_activeGraph,
    hX₁.strongNeighborGraph_eq_activeGraph, hX₂.strongNeighborGraph_eq_activeGraph]
  exact X₁.tensorProd_activeGraph_adj_iff X₂ p q

/-- If `X₁` and `X₂` are `SFIG`s, `X₂` has no `SIN`-isolated vertices, and `D₁` is an `SIDS` of
`X₁`, then `D₁ ×ˢ Set.univ` is an `SIDS` of `X₁.tensorProd X₂`. -/
theorem tensorProd_isSIDS_left
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG) (hiso₂ : ∀ v, ¬ X₂.IsIsolatedSIN v)
    {D₁ : Set V₁} (hD₁ : X₁.IsSIDS D₁) :
    (X₁.tensorProd X₂).IsSIDS (D₁ ×ˢ Set.univ) := by
  rw [(X₁.tensorProd X₂).isSIDS_iff]
  rintro ⟨u, v⟩ huv
  have hu : u ∉ D₁ := fun h ↦ huv ⟨h, Set.mem_univ v⟩
  obtain ⟨u', hu', hu_sin⟩ := (X₁.isSIDS_iff D₁).mp hD₁ u hu
  have hv_ex : ∃ v', X₂.IsSIN v v' := by
    have hnot := hiso₂ v
    rw [X₂.isIsolatedSIN_iff] at hnot
    push Not at hnot
    exact hnot
  obtain ⟨v', hv_sin⟩ := hv_ex
  exact ⟨(u', v'), ⟨hu', Set.mem_univ v'⟩,
    (tensorProd_isSIN_iff_of_isSFIG hX₁ hX₂ (u, v) (u', v')).mpr ⟨hu_sin, hv_sin⟩⟩

/-- If `X₁` and `X₂` are `SFIG`s, `X₁` has no `SIN`-isolated vertices, and `D₂` is an `SIDS` of
`X₂`, then `Set.univ ×ˢ D₂` is an `SIDS` of `X₁.tensorProd X₂`. -/
theorem tensorProd_isSIDS_right
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG) (hiso₁ : ∀ u, ¬ X₁.IsIsolatedSIN u)
    {D₂ : Set V₂} (hD₂ : X₂.IsSIDS D₂) :
    (X₁.tensorProd X₂).IsSIDS (Set.univ ×ˢ D₂) := by
  rw [(X₁.tensorProd X₂).isSIDS_iff]
  rintro ⟨u, v⟩ huv
  have hv : v ∉ D₂ := fun h ↦ huv ⟨Set.mem_univ u, h⟩
  obtain ⟨v', hv', hv_sin⟩ := (X₂.isSIDS_iff D₂).mp hD₂ v hv
  have hu_ex : ∃ u', X₁.IsSIN u u' := by
    have hnot := hiso₁ u
    rw [X₁.isIsolatedSIN_iff] at hnot
    push Not at hnot
    exact hnot
  obtain ⟨u', hu_sin⟩ := hu_ex
  exact ⟨(u', v'), ⟨Set.mem_univ u', hv'⟩,
    (tensorProd_isSIN_iff_of_isSFIG hX₁ hX₂ (u, v) (u', v')).mpr ⟨hu_sin, hv_sin⟩⟩

/-- If `X₁` and `X₂` are finite `SFIG`s without `SIN`-isolated vertices and `D₁`, `D₂` are finite
`SIDS` of `X₁` and `X₂` respectively, then `D₁ ×ˢ Finset.univ` and `Finset.univ ×ˢ D₂` are `SIDS`
of `X₁.tensorProd X₂`, and `(X₁.tensorProd X₂).sidn` is bounded above by the minimum of their
weights. -/
theorem tensorProd_isSIDS_and_sidn_le
    [Fintype V₁] [Fintype V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG)
    (hiso₁ : ∀ u, ¬ X₁.IsIsolatedSIN u) (hiso₂ : ∀ v, ¬ X₂.IsIsolatedSIN v)
    {D₁ : Finset V₁} {D₂ : Finset V₂}
    (hD₁ : X₁.IsSIDS (D₁ : Set V₁)) (hD₂ : X₂.IsSIDS (D₂ : Set V₂)) :
    (X₁.tensorProd X₂).IsSIDS ((D₁ ×ˢ Finset.univ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) ∧
      (X₁.tensorProd X₂).IsSIDS ((Finset.univ ×ˢ D₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) ∧
      (X₁.tensorProd X₂).sidn ≤
        min ((X₁.tensorProd X₂).sidsWeight (D₁ ×ˢ Finset.univ))
          ((X₁.tensorProd X₂).sidsWeight (Finset.univ ×ˢ D₂)) := by
  have hS₁ : (X₁.tensorProd X₂).IsSIDS
      ((D₁ ×ˢ Finset.univ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    rw [Finset.coe_product, Finset.coe_univ]
    exact tensorProd_isSIDS_left hX₁ hX₂ hiso₂ hD₁
  have hS₂ : (X₁.tensorProd X₂).IsSIDS
      ((Finset.univ ×ˢ D₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    rw [Finset.coe_product, Finset.coe_univ]
    exact tensorProd_isSIDS_right hX₁ hX₂ hiso₁ hD₂
  exact ⟨hS₁, hS₂,
    le_min ((X₁.tensorProd X₂).sidn_le_sidsWeight hS₁)
      ((X₁.tensorProd X₂).sidn_le_sidsWeight hS₂)⟩

/-- In the tensor product of two finite `SFIG`s, the strong vertex weight of any pair `(u, v)` of
non-isolated vertices equals the minimum of the factor strong vertex weights. -/
theorem tensorProd_vertexStrongWeight_eq
    [Finite V₁] [Finite V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hX₁ : X₁.IsSFIG) (hX₂ : X₂.IsSFIG)
    {u : V₁} {v : V₂}
    (hu : ¬ X₁.IsIsolatedSIN u) (hv : ¬ X₂.IsIsolatedSIN v) :
    (X₁.tensorProd X₂).vertexStrongWeight (u, v) =
      min (X₁.vertexStrongWeight u) (X₂.vertexStrongWeight v) := by
  have hu_ne : (X₁.strongNeighborSet u).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact mt (X₁.isIsolatedSIN_iff_strongNeighborSet_eq_empty u).mpr hu
  have hv_ne : (X₂.strongNeighborSet v).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact mt (X₂.isIsolatedSIN_iff_strongNeighborSet_eq_empty v).mpr hv
  obtain ⟨u₀, hu₀_mem, hu₀_adj, hu₀_eq⟩ := X₁.exists_isSIN_vertexStrongWeight_eq hu_ne
  obtain ⟨v₀, hv₀_mem, hv₀_adj, hv₀_eq⟩ := X₂.exists_isSIN_vertexStrongWeight_eq hv_ne
  have huv_sin : (X₁.tensorProd X₂).IsSIN (u, v) (u₀, v₀) :=
    ((X₁.mem_strongNeighborSet u u₀).mp hu₀_mem).tensorProd
      ((X₂.mem_strongNeighborSet v v₀).mp hv₀_mem)
  have hne : ((X₁.tensorProd X₂).strongNeighborSet (u, v)).Nonempty :=
    ⟨(u₀, v₀), ((X₁.tensorProd X₂).mem_strongNeighborSet (u, v) (u₀, v₀)).mpr huv_sin⟩
  refine le_antisymm ?_ ?_
  · have hmem : (⟨((u, v), (u₀, v₀)), ⟨hu₀_adj, hv₀_adj⟩⟩ :
        (X₁.tensorProd X₂).graph.Dart) ∈ (X₁.tensorProd X₂).pairMem :=
      (X₁.tensorProd X₂).etaStar_subset_pairMem huv_sin.2.1
    calc
      (X₁.tensorProd X₂).vertexStrongWeight (u, v)
          ≤ (X₁.tensorProd X₂).eta ⟨((u, v), (u₀, v₀)), ⟨hu₀_adj, hv₀_adj⟩⟩ :=
        (X₁.tensorProd X₂).vertexStrongWeight_le_eta_of_isSIN huv_sin ⟨hu₀_adj, hv₀_adj⟩
      _ = min (X₁.eta ⟨(u, u₀), hu₀_adj⟩) (X₂.eta ⟨(v, v₀), hv₀_adj⟩) :=
        X₁.tensorProd_eta_of_mem X₂ hmem
      _ = min (X₁.vertexStrongWeight u) (X₂.vertexStrongWeight v) := by
        rw [← hu₀_eq, ← hv₀_eq]
  · rw [(X₁.tensorProd X₂).le_vertexStrongWeight_iff hne]
    rintro ⟨u', v'⟩ huv' hadj'
    have hsin' : X₁.IsSIN u u' ∧ X₂.IsSIN v v' :=
      (tensorProd_isSIN_iff_of_isSFIG hX₁ hX₂ (u, v) (u', v')).mp
        (((X₁.tensorProd X₂).mem_strongNeighborSet (u, v) (u', v')).mp huv')
    have hmem' : (⟨((u, v), (u', v')), hadj'⟩ : (X₁.tensorProd X₂).graph.Dart) ∈
        (X₁.tensorProd X₂).pairMem :=
      (X₁.tensorProd X₂).etaStar_subset_pairMem
        ((((X₁.tensorProd X₂).mem_strongNeighborSet (u, v) (u', v')).mp huv').2.1)
    rw [X₁.tensorProd_eta_of_mem X₂ hmem']
    exact min_le_min
      (X₁.vertexStrongWeight_le_eta_of_isSIN hsin'.1 hadj'.1)
      (X₂.vertexStrongWeight_le_eta_of_isSIN hsin'.2 hadj'.2)

end Domination

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
