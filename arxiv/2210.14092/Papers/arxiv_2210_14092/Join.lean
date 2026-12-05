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

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2210_14092.Cycles
import Mathlib.Tactic.FinCases

/-!
# Join of Fuzzy Incidence Graphs and Strongness Criteria

Formalization of the join operation $X_1 \oplus X_2$ on fuzzy incidence graphs (`FIG`), minimum
incident pair weights, necessary and sufficient conditions for a join to be a strong fuzzy
incidence graph (`SFIG`), and finite counterexamples showing that neither the join of two `SFIG`s
nor the converse of the equal-incident-weight sufficient condition holds in general, proved under
standard Lean axioms.

## Main declarations

- `FuzzyIncidenceGraph.incidentMinEta`, `FuzzyIncidenceGraph.join`, `FuzzyIncidenceGraph.join_graph`
- `FuzzyIncidenceGraph.isSFIG_fst_of_join`, `FuzzyIncidenceGraph.isSFIG_snd_of_join`,
  `FuzzyIncidenceGraph.isSFIG_fst_and_snd_of_join`,
  `FuzzyIncidenceGraph.isSFIG_join_of_forall_incident_eta_eq`
- `FuzzyIncidenceGraph.exam7Left`, `FuzzyIncidenceGraph.exam7Right`,
  `FuzzyIncidenceGraph.exam7Cycle`, `FuzzyIncidenceGraph.join_not_isSFIG_counterexample`
- `FuzzyIncidenceGraph.exam12Left`, `FuzzyIncidenceGraph.exam12Right`,
  `FuzzyIncidenceGraph.join_isSFIG_not_converse_thm10`

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Section 3:
`\label{5}` (`incidentMinEta`, `join`), `\label{6}`–`\label{7}` (`join_not_isSFIG_counterexample`),
`\label{8}` (`isSFIG_fst_and_snd_of_join`), `\label{10}` (`isSFIG_join_of_forall_incident_eta_eq`),
`\label{11}`–`\label{12}` (`join_isSFIG_not_converse_thm10`). Source discrepancies: none in this
module.
-/

@[expose] public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

namespace FuzzyIncidenceGraph

/-! ### 1. Minimum Incident Weight and Join of Fuzzy Incidence Graphs -/

section IncidentMinEta

variable {V : Type*} (X : FuzzyIncidenceGraph V)

/-- Minimum incidence weight of positive-support directed pairs originating at vertex `a`,
defaulting to `X.eps a` when no pair in `X.etaStar` originates at `a`. -/
noncomputable def incidentMinEta (a : V) : ℝ := by
  classical
  exact if ∃ d ∈ X.etaStar, d.fst = a then
    sInf {r | ∃ d ∈ X.etaStar, d.fst = a ∧ r = X.eta d} else X.eps a

lemma incidentMinEta_eq_sInf_of_exists {a : V} (h : ∃ d ∈ X.etaStar, d.fst = a) :
    X.incidentMinEta a = sInf {r | ∃ d ∈ X.etaStar, d.fst = a ∧ r = X.eta d} := by
  classical dsimp [incidentMinEta]; exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)
lemma incidentMinEta_eq_eps_of_not_exists {a : V} (h : ¬ ∃ d ∈ X.etaStar, d.fst = a) :
    X.incidentMinEta a = X.eps a := by
  classical dsimp [incidentMinEta]; exact ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)
private lemma incidentMinEtaSet_bddBelow (a : V) :
    BddBelow {r | ∃ d ∈ X.etaStar, d.fst = a ∧ r = X.eta d} :=
  ⟨0, fun _ ⟨d, _, _, hr⟩ ↦ hr ▸ X.eta_nonneg d⟩

lemma incidentMinEta_nonneg (a : V) : 0 ≤ X.incidentMinEta a := by
  by_cases h : ∃ d ∈ X.etaStar, d.fst = a
  · obtain ⟨d, hd, hfst⟩ := h; rw [X.incidentMinEta_eq_sInf_of_exists ⟨d, hd, hfst⟩]
    exact le_csInf ⟨X.eta d, d, hd, hfst, rfl⟩ fun _ ⟨d', _, _, hr⟩ ↦ hr ▸ X.eta_nonneg d'
  · rw [X.incidentMinEta_eq_eps_of_not_exists h]; exact X.eps_nonneg a

lemma incidentMinEta_le_eps (a : V) : X.incidentMinEta a ≤ X.eps a := by
  by_cases h : ∃ d ∈ X.etaStar, d.fst = a
  · obtain ⟨d, hd, hfst⟩ := h; rw [X.incidentMinEta_eq_sInf_of_exists ⟨d, hd, hfst⟩]
    exact (csInf_le (X.incidentMinEtaSet_bddBelow a) ⟨d, hd, hfst, rfl⟩).trans
      (by simpa [hfst] using X.eta_le_eps_fst d)
  · rw [X.incidentMinEta_eq_eps_of_not_exists h]

lemma incidentMinEta_le_one (a : V) : X.incidentMinEta a ≤ 1 :=
  (X.incidentMinEta_le_eps a).trans (X.eps_le_one a)
lemma incidentMinEta_le_eta {d : X.graph.Dart} (hd : d ∈ X.etaStar) :
    X.incidentMinEta d.fst ≤ X.eta d := by
  rw [X.incidentMinEta_eq_sInf_of_exists ⟨d, hd, rfl⟩]
  exact csInf_le (X.incidentMinEtaSet_bddBelow d.fst) ⟨d, hd, rfl, rfl⟩

lemma le_incidentMinEta_iff {a : V} (h : ∃ d ∈ X.etaStar, d.fst = a) (r : ℝ) :
    r ≤ X.incidentMinEta a ↔ ∀ d ∈ X.etaStar, d.fst = a → r ≤ X.eta d := by
  obtain ⟨d₀, hd₀, hfst₀⟩ := h
  rw [X.incidentMinEta_eq_sInf_of_exists ⟨d₀, hd₀, hfst₀⟩,
    le_csInf_iff (X.incidentMinEtaSet_bddBelow a) ⟨X.eta d₀, d₀, hd₀, hfst₀, rfl⟩]
  exact ⟨fun hle d hd hfst ↦ hle _ ⟨d, hd, hfst, rfl⟩,
    fun hle _ ⟨d, hd, hfst, hr⟩ ↦ hr ▸ hle d hd hfst⟩

lemma exists_etaStar_incidentMinEta_eq [Finite V] {a : V} (h : ∃ d ∈ X.etaStar, d.fst = a) :
    ∃ d ∈ X.etaStar, d.fst = a ∧ X.incidentMinEta a = X.eta d := by
  obtain ⟨d₀, hd₀, hfst₀⟩ := h
  have hdart : Finite X.graph.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfin : {r | ∃ d ∈ X.etaStar, d.fst = a ∧ r = X.eta d}.Finite :=
    (@Set.finite_range _ _ X.eta hdart).subset fun r ⟨d, _, _, hr⟩ ↦ ⟨d, hr.symm⟩
  have hne : {r | ∃ d ∈ X.etaStar, d.fst = a ∧ r = X.eta d}.Nonempty :=
    ⟨X.eta d₀, d₀, hd₀, hfst₀, rfl⟩
  obtain ⟨d, hd, hfst, hr⟩ := hne.csInf_mem hfin
  exact ⟨d, hd, hfst, (X.incidentMinEta_eq_sInf_of_exists ⟨d₀, hd₀, hfst₀⟩).trans hr⟩

lemma incidentMinEta_pos_of_exists [Finite V] {a : V} (h : ∃ d ∈ X.etaStar, d.fst = a) :
    0 < X.incidentMinEta a := by
  obtain ⟨d, hd, _, heq⟩ := X.exists_etaStar_incidentMinEta_eq h
  exact heq ▸ (X.mem_etaStar d).mp hd
lemma incidentMinEta_pos_of_eps_pos [Finite V] {a : V} (ha : 0 < X.eps a) :
    0 < X.incidentMinEta a := by
  by_cases h : ∃ d ∈ X.etaStar, d.fst = a
  · exact X.incidentMinEta_pos_of_exists h
  · rwa [X.incidentMinEta_eq_eps_of_not_exists h]

lemma incidentMinEta_eq_eta_of_forall_eq {a : V} {d : X.graph.Dart} (hd : d ∈ X.etaStar)
    (hfst : d.fst = a) (heq : ∀ d₁ d₂ : X.graph.Dart,
      d₁ ∈ X.etaStar → d₂ ∈ X.etaStar → d₁.fst = a → d₂.fst = a → X.eta d₁ = X.eta d₂) :
    X.incidentMinEta a = X.eta d := by
  refine le_antisymm (hfst ▸ X.incidentMinEta_le_eta hd) ?_
  rw [X.le_incidentMinEta_iff ⟨d, hd, hfst⟩]
  exact fun d' hd' hfst' ↦ (heq d' d hd' hd hfst' hfst).ge

end IncidentMinEta

section JoinDef

variable {V₁ V₂ : Type*} (X₁ : FuzzyIncidenceGraph V₁) (X₂ : FuzzyIncidenceGraph V₂)

lemma joinRhoFun_aux {x y : V₁ ⊕ V₂} :
    (match x, y with
      | .inl u, .inl v => X₁.rho s(u, v) | .inr u, .inr v => X₂.rho s(u, v)
      | .inl a, .inr b | .inr b, .inl a => min (X₁.eps a) (X₂.eps b)) =
    (match y, x with
      | .inl u, .inl v => X₁.rho s(u, v) | .inr u, .inr v => X₂.rho s(u, v)
      | .inl a, .inr b | .inr b, .inl a => min (X₁.eps a) (X₂.eps b)) := by
  cases x <;> cases y <;> simp [Sym2.eq_swap]

/-- The **join** $X_1 \oplus X_2$ of two fuzzy incidence graphs on `V₁ ⊕ V₂`, with underlying
graph `X₁.graph.join X₂.graph`, cross edge weight $\min(\varepsilon_1(a), \varepsilon_2(b))$, and
cross incidence pair weight $\min(\varepsilon_1(a), \varepsilon_2(b), \mathrm{incidentMinEta}(a))$
(resp. at $b$ in $X_2$). -/
noncomputable def join : FuzzyIncidenceGraph (V₁ ⊕ V₂) where
  graph := X₁.graph.join X₂.graph
  pairMem :=
    {d | (∃ d₁ ∈ X₁.pairMem,
        (Embedding.joinInl (G := X₁.graph) (H := X₂.graph)).toHom.mapDart d₁ = d)
      ∨ (∃ d₂ ∈ X₂.pairMem,
          (Embedding.joinInr (G := X₁.graph) (H := X₂.graph)).toHom.mapDart d₂ = d)
      ∨ (∃ a b, d.fst = .inl a ∧ d.snd = .inr b) ∨ (∃ b a, d.fst = .inr b ∧ d.snd = .inl a)}
  eps := Sum.elim X₁.eps X₂.eps
  rho := Sym2.lift
    ⟨fun x y ↦ match x, y with
      | .inl u, .inl v => X₁.rho s(u, v) | .inr u, .inr v => X₂.rho s(u, v)
      | .inl a, .inr b | .inr b, .inl a => min (X₁.eps a) (X₂.eps b),
    fun _ _ ↦ joinRhoFun_aux X₁ X₂⟩
  eta
    | ⟨(.inl u, .inl v), h⟩ => X₁.eta ⟨(u, v), join_adj_inl.mp h⟩
    | ⟨(.inr u, .inr v), h⟩ => X₂.eta ⟨(u, v), join_adj_inr.mp h⟩
    | ⟨(.inl a, .inr b), _⟩ => min (X₁.eps a) (min (X₂.eps b) (X₁.incidentMinEta a))
    | ⟨(.inr b, .inl a), _⟩ => min (X₁.eps a) (min (X₂.eps b) (X₂.incidentMinEta b))
  eps_nonneg | .inl u => X₁.eps_nonneg u | .inr v => X₂.eps_nonneg v
  eps_le_one | .inl u => X₁.eps_le_one u | .inr v => X₂.eps_le_one v
  rho_nonneg := Sym2.ind fun x y ↦ by
    cases x <;> cases y <;>
      first | exact X₁.rho_nonneg _ | exact X₂.rho_nonneg _
            | exact le_min (X₁.eps_nonneg _) (X₂.eps_nonneg _)
  rho_eq_zero_of_notMem := Sym2.ind fun x y he ↦ by
    cases x <;> cases y
    · exact X₁.rho_eq_zero_of_notMem s(_, _) (by simpa [mem_edgeSet] using he)
    · simp [mem_edgeSet] at he
    · simp [mem_edgeSet] at he
    · exact X₂.rho_eq_zero_of_notMem s(_, _) (by simpa [mem_edgeSet] using he)
  rho_le
    | .inl _, .inl _ => X₁.rho_le _ _ | .inl _, .inr _ => le_rfl
    | .inr _, .inl _ => (min_comm _ _).le | .inr _, .inr _ => X₂.rho_le _ _
  eta_nonneg
    | ⟨(.inl _, .inl _), _⟩ => X₁.eta_nonneg _ | ⟨(.inr _, .inr _), _⟩ => X₂.eta_nonneg _
    | ⟨(.inl _, .inr _), _⟩ =>
      le_min (X₁.eps_nonneg _) (le_min (X₂.eps_nonneg _) (X₁.incidentMinEta_nonneg _))
    | ⟨(.inr _, .inl _), _⟩ =>
      le_min (X₁.eps_nonneg _) (le_min (X₂.eps_nonneg _) (X₂.incidentMinEta_nonneg _))
  eta_eq_zero_of_notMem
    | ⟨(.inl u, .inl v), h⟩, hd =>
      X₁.eta_eq_zero_of_notMem _ fun hm ↦
        hd (Or.inl ⟨⟨(u, v), join_adj_inl.mp h⟩, hm, Dart.ext _ _ rfl⟩)
    | ⟨(.inl u, .inr b), _⟩, hd => absurd (Or.inr (Or.inr (Or.inl ⟨u, b, rfl, rfl⟩))) hd
    | ⟨(.inr a, .inl v), _⟩, hd => absurd (Or.inr (Or.inr (Or.inr ⟨a, v, rfl, rfl⟩))) hd
    | ⟨(.inr a, .inr b), h⟩, hd =>
      X₂.eta_eq_zero_of_notMem _ fun hm ↦
        hd (Or.inr (Or.inl ⟨⟨(a, b), join_adj_inr.mp h⟩, hm, Dart.ext _ _ rfl⟩))
  eta_le
    | ⟨(.inl u, .inl v), h⟩ => X₁.eta_le ⟨(u, v), join_adj_inl.mp h⟩
    | ⟨(.inl _, .inr _), _⟩ => le_min (min_le_left _ _)
        (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
    | ⟨(.inr _, .inl _), _⟩ => le_min ((min_le_right _ _).trans (min_le_left _ _))
        (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
    | ⟨(.inr a, .inr b), h⟩ => X₂.eta_le ⟨(a, b), join_adj_inr.mp h⟩

lemma join_graph : (X₁.join X₂).graph = X₁.graph.join X₂.graph := rfl
@[simp] lemma join_eps_inl (a : V₁) : (X₁.join X₂).eps (Sum.inl a) = X₁.eps a := rfl
@[simp] lemma join_eps_inr (b : V₂) : (X₁.join X₂).eps (Sum.inr b) = X₂.eps b := rfl
@[simp] lemma join_rho_inl_inl (u v : V₁) :
    (X₁.join X₂).rho s(Sum.inl u, Sum.inl v) = X₁.rho s(u, v) := rfl
@[simp] lemma join_rho_inr_inr (u v : V₂) :
    (X₁.join X₂).rho s(Sum.inr u, Sum.inr v) = X₂.rho s(u, v) := rfl
@[simp] lemma join_rho_inl_inr (a : V₁) (b : V₂) :
    (X₁.join X₂).rho s(Sum.inl a, Sum.inr b) = min (X₁.eps a) (X₂.eps b) := rfl
@[simp] lemma join_rho_inr_inl (b : V₂) (a : V₁) :
    (X₁.join X₂).rho s(Sum.inr b, Sum.inl a) = min (X₁.eps a) (X₂.eps b) := rfl
@[simp] lemma join_eta_inl_inl {u v : V₁} (h : (X₁.join X₂).graph.Adj (Sum.inl u) (Sum.inl v)) :
    (X₁.join X₂).eta ⟨(Sum.inl u, Sum.inl v), h⟩ = X₁.eta ⟨(u, v), join_adj_inl.mp h⟩ := rfl
@[simp] lemma join_eta_inr_inr {u v : V₂} (h : (X₁.join X₂).graph.Adj (Sum.inr u) (Sum.inr v)) :
    (X₁.join X₂).eta ⟨(Sum.inr u, Sum.inr v), h⟩ = X₂.eta ⟨(u, v), join_adj_inr.mp h⟩ := rfl
@[simp] lemma join_eta_inl_inr {a : V₁} {b : V₂}
    (h : (X₁.join X₂).graph.Adj (Sum.inl a) (Sum.inr b)) :
    (X₁.join X₂).eta ⟨(Sum.inl a, Sum.inr b), h⟩ =
      min (X₁.eps a) (min (X₂.eps b) (X₁.incidentMinEta a)) := rfl
@[simp] lemma join_eta_inr_inl {b : V₂} {a : V₁}
    (h : (X₁.join X₂).graph.Adj (Sum.inr b) (Sum.inl a)) :
    (X₁.join X₂).eta ⟨(Sum.inr b, Sum.inl a), h⟩ =
      min (X₁.eps a) (min (X₂.eps b) (X₂.incidentMinEta b)) := rfl
lemma join_eta_inl_inr_eq_min {a : V₁} {b : V₂}
    (h : (X₁.join X₂).graph.Adj (Sum.inl a) (Sum.inr b)) :
    (X₁.join X₂).eta ⟨(Sum.inl a, Sum.inr b), h⟩ = min (X₂.eps b) (X₁.incidentMinEta a) := by
  rw [join_eta_inl_inr, min_eq_right ((min_le_right _ _).trans (X₁.incidentMinEta_le_eps a))]
lemma join_eta_inr_inl_eq_min {b : V₂} {a : V₁}
    (h : (X₁.join X₂).graph.Adj (Sum.inr b) (Sum.inl a)) :
    (X₁.join X₂).eta ⟨(Sum.inr b, Sum.inl a), h⟩ = min (X₁.eps a) (X₂.incidentMinEta b) := by
  rw [join_eta_inr_inl, min_left_comm,
    min_eq_right ((min_le_right _ _).trans (X₂.incidentMinEta_le_eps b))]
lemma join_eta_mapDart_inl (d₁ : X₁.graph.Dart) :
    (X₁.join X₂).eta ((Embedding.joinInl (G := X₁.graph) (H := X₂.graph)).toHom.mapDart d₁) =
      X₁.eta d₁ := by rcases d₁ with ⟨⟨_, _⟩, _⟩; rfl
lemma join_eta_mapDart_inr (d₂ : X₂.graph.Dart) :
    (X₁.join X₂).eta ((Embedding.joinInr (G := X₁.graph) (H := X₂.graph)).toHom.mapDart d₂) =
      X₂.eta d₂ := by rcases d₂ with ⟨⟨_, _⟩, _⟩; rfl

@[simp] lemma join_pairMem_inl_inl_iff {u v : V₁}
    (h : (X₁.join X₂).graph.Adj (Sum.inl u) (Sum.inl v)) :
    (⟨(Sum.inl u, Sum.inl v), h⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).pairMem ↔
      (⟨(u, v), join_adj_inl.mp h⟩ : X₁.graph.Dart) ∈ X₁.pairMem := by
  change (∃ d₁ ∈ X₁.pairMem, _) ∨ _ ↔ _
  refine ⟨?_, fun hm ↦ Or.inl ⟨⟨(u, v), join_adj_inl.mp h⟩, hm, Dart.ext _ _ rfl⟩⟩
  rintro (⟨d₁, hd₁, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, _, hsnd⟩ | ⟨_, _, hfst, _⟩)
  · exact (Dart.ext _ _ (Prod.ext (Sum.inl.inj (congrArg (fun d ↦ d.toProd.1) heq))
      (Sum.inl.inj (congrArg (fun d ↦ d.toProd.2) heq))) : d₁ = ⟨(u, v), join_adj_inl.mp h⟩) ▸ hd₁
  · have hp := congrArg (fun d ↦ d.toProd.1) heq; simp at hp
  · simp at hsnd
  · simp at hfst

@[simp] lemma join_pairMem_inr_inr_iff {u v : V₂}
    (h : (X₁.join X₂).graph.Adj (Sum.inr u) (Sum.inr v)) :
    (⟨(Sum.inr u, Sum.inr v), h⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).pairMem ↔
      (⟨(u, v), join_adj_inr.mp h⟩ : X₂.graph.Dart) ∈ X₂.pairMem := by
  change (∃ d₁ ∈ X₁.pairMem, _) ∨ _ ↔ _
  refine ⟨?_, fun hm ↦ Or.inr (Or.inl ⟨⟨(u, v), join_adj_inr.mp h⟩, hm, Dart.ext _ _ rfl⟩)⟩
  rintro (⟨_, _, heq⟩ | ⟨d₂, hd₂, heq⟩ | ⟨_, _, hfst, _⟩ | ⟨_, _, _, hsnd⟩)
  · have hp := congrArg (fun d ↦ d.toProd.1) heq; simp at hp
  · exact (Dart.ext _ _ (Prod.ext (Sum.inr.inj (congrArg (fun d ↦ d.toProd.1) heq))
      (Sum.inr.inj (congrArg (fun d ↦ d.toProd.2) heq))) : d₂ = ⟨(u, v), join_adj_inr.mp h⟩) ▸ hd₂
  · simp at hfst
  · simp at hsnd

@[simp] lemma join_pairMem_inl_inr (a : V₁) (b : V₂)
    (h : (X₁.join X₂).graph.Adj (Sum.inl a) (Sum.inr b)) :
    (⟨(Sum.inl a, Sum.inr b), h⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).pairMem :=
  Or.inr (Or.inr (Or.inl ⟨a, b, rfl, rfl⟩))
@[simp] lemma join_pairMem_inr_inl (b : V₂) (a : V₁)
    (h : (X₁.join X₂).graph.Adj (Sum.inr b) (Sum.inl a)) :
    (⟨(Sum.inr b, Sum.inl a), h⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).pairMem :=
  Or.inr (Or.inr (Or.inr ⟨b, a, rfl, rfl⟩))
lemma join_etaStar_inl_inl_iff {u v : V₁}
    (h : (X₁.join X₂).graph.Adj (Sum.inl u) (Sum.inl v)) :
    (⟨(Sum.inl u, Sum.inl v), h⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).etaStar ↔
      (⟨(u, v), join_adj_inl.mp h⟩ : X₁.graph.Dart) ∈ X₁.etaStar := by simp
lemma join_etaStar_inr_inr_iff {u v : V₂}
    (h : (X₁.join X₂).graph.Adj (Sum.inr u) (Sum.inr v)) :
    (⟨(Sum.inr u, Sum.inr v), h⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).etaStar ↔
      (⟨(u, v), join_adj_inr.mp h⟩ : X₂.graph.Dart) ∈ X₂.etaStar := by simp
lemma join_etaStar_inl_inr_iff {a : V₁} {b : V₂}
    (h : (X₁.join X₂).graph.Adj (Sum.inl a) (Sum.inr b)) :
    (⟨(Sum.inl a, Sum.inr b), h⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).etaStar ↔
      0 < X₂.eps b ∧ 0 < X₁.incidentMinEta a := by
  rw [mem_etaStar, join_eta_inl_inr_eq_min, lt_min_iff]
lemma join_etaStar_inr_inl_iff {b : V₂} {a : V₁}
    (h : (X₁.join X₂).graph.Adj (Sum.inr b) (Sum.inl a)) :
    (⟨(Sum.inr b, Sum.inl a), h⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).etaStar ↔
      0 < X₁.eps a ∧ 0 < X₂.incidentMinEta b := by
  rw [mem_etaStar, join_eta_inr_inl_eq_min, lt_min_iff]
lemma join_activeGraph_adj_inl_iff (u v : V₁) :
    (X₁.join X₂).activeGraph.Adj (Sum.inl u) (Sum.inl v) ↔ X₁.activeGraph.Adj u v := by
  rw [activeGraph_adj, activeGraph_adj]
  exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨join_adj_inl.mp h, h1, h2⟩,
    fun ⟨h, h1, h2⟩ ↦ ⟨join_adj_inl.mpr h, h1, h2⟩⟩
lemma join_activeGraph_adj_inr_iff (u v : V₂) :
    (X₁.join X₂).activeGraph.Adj (Sum.inr u) (Sum.inr v) ↔ X₂.activeGraph.Adj u v := by
  rw [activeGraph_adj, activeGraph_adj]
  exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨join_adj_inr.mp h, h1, h2⟩,
    fun ⟨h, h1, h2⟩ ↦ ⟨join_adj_inr.mpr h, h1, h2⟩⟩

lemma join_activeGraph_adj_inl_inr_iff (a : V₁) (b : V₂) :
    (X₁.join X₂).activeGraph.Adj (Sum.inl a) (Sum.inr b) ↔
      0 < X₁.incidentMinEta a ∧ 0 < X₂.incidentMinEta b := by
  rw [activeGraph_adj]
  refine ⟨fun ⟨h, h1, h2⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have h1' : 0 < (X₁.join X₂).eta ⟨(Sum.inl a, Sum.inr b), h⟩ := h1
    have h2' : 0 < (X₁.join X₂).eta ⟨(Sum.inr b, Sum.inl a), h.symm⟩ := h2
    rw [join_eta_inl_inr_eq_min, lt_min_iff] at h1'
    rw [join_eta_inr_inl_eq_min, lt_min_iff] at h2'; exact ⟨h1'.2, h2'.2⟩
  · have h : (X₁.join X₂).graph.Adj (Sum.inl a) (Sum.inr b) := join_adj_inl_inr a b
    exact ⟨h, (join_eta_inl_inr_eq_min X₁ X₂ h).symm ▸ lt_min
      (hb.trans_le (X₂.incidentMinEta_le_eps b)) ha,
      (join_eta_inr_inl_eq_min X₁ X₂ h.symm).symm ▸ lt_min
        (ha.trans_le (X₁.incidentMinEta_le_eps a)) hb⟩

end JoinDef

/-! ### 2. Strongness of Joins: Necessary and Sufficient Conditions -/

section StrongJoin

variable {V V₁ V₂ W : Type*}

private lemma isStrongPair_of_embedding {X : FuzzyIncidenceGraph V} {Y : FuzzyIncidenceGraph W}
    (f : X.graph ↪g Y.graph) (hη : ∀ d : X.graph.Dart, Y.eta (f.toHom.mapDart d) = X.eta d)
    {d : X.graph.Dart} (hd : Y.IsStrongPair (f.toHom.mapDart d)) : X.IsStrongPair d := by
  rw [isStrongPair_iff_etaPrimeInfty_le, etaPrimeInfty_le_iff _ (X.eta_nonneg d)]
  intro p _ _
  let d' : Y.graph.Dart := f.toHom.mapDart d
  have hstrong : Y.etaPrimeInfty d' ≤ Y.eta d' := (Y.isStrongPair_iff_etaPrimeInfty_le d').mp hd
  let fdel : X.activeGraph.deleteEdges {d.edge} →g Y.activeGraph.deleteEdges {d'.edge} :=
    { toFun := f
      map_rel' := by
        intro u v huv; rw [deleteEdges_adj] at huv ⊢
        obtain ⟨hadj, hne⟩ := huv
        obtain ⟨hadj_g, h1, h2⟩ := (X.activeGraph_adj u v).mp hadj
        have hadj_g' : Y.graph.Adj (f u) (f v) := f.toHom.map_adj hadj_g
        have h1' : 0 < Y.eta ⟨(f u, f v), hadj_g'⟩ := by
          simpa [Hom.mapDart_apply] using (hη ⟨(u, v), hadj_g⟩) ▸ h1
        have h2' : 0 < Y.eta ⟨(f v, f u), hadj_g'.symm⟩ := by
          simpa [Hom.mapDart_apply] using (hη ⟨(v, u), hadj_g.symm⟩) ▸ h2
        refine ⟨(Y.activeGraph_adj (f u) (f v)).mpr ⟨hadj_g', h1', h2'⟩, fun heq ↦ hne ?_⟩
        have hd'_edge : d'.edge = Sym2.map f d.edge := rfl
        rw [hd'_edge] at heq; exact Sym2.map.injective f.injective heq }
  have hwalk_eq :
      ∀ {u v : V} (q : (X.activeGraph.deleteEdges {d.edge}).Walk u v),
        Y.walkMinEta ((q.map fdel).map
          (SimpleGraph.Hom.ofLE ((SimpleGraph.deleteEdges_le {d'.edge}).trans Y.activeGraph_le))) =
        X.walkMinEta (q.map (SimpleGraph.Hom.ofLE
          ((SimpleGraph.deleteEdges_le {d.edge}).trans X.activeGraph_le))) := by
    intro u v q; induction q with
    | nil => simp
    | @cons a b c hadj rest ih =>
      simp only [Walk.map_cons, walkMinEta_cons, ih]; congr 1; simp only [stepMinEta_def]
      have hadj_g : X.graph.Adj a b := X.activeGraph_le (deleteEdges_adj.mp hadj).1
      have h1 := hη ⟨(a, b), hadj_g⟩; have h2 := hη ⟨(b, a), hadj_g.symm⟩
      simp only [Hom.mapDart_apply, Prod.map_apply, Embedding.coe_toHom] at h1 h2
      have hf : ∀ x, fdel x = f x := fun _ ↦ rfl
      simp only [SimpleGraph.Hom.ofLE_apply, hf, h1, h2]
  have hsymm : Y.eta d'.symm = X.eta d.symm := by
    have h := hη d.symm; rwa [show f.toHom.mapDart d.symm = d'.symm from Dart.ext _ _ rfl] at h
  have hwalk_sym : Y.walkIncStrength d' (p.map fdel) =
      min (Y.walkMinEta ((p.map fdel).map (SimpleGraph.Hom.ofLE
        ((SimpleGraph.deleteEdges_le {d'.edge}).trans Y.activeGraph_le)))) (Y.eta d'.symm) := rfl
  have hstr : X.walkIncStrength d p = Y.walkIncStrength d' (p.map fdel) := by
    rw [walkIncStrength_def, hwalk_sym, hwalk_eq, hsymm]
  exact hstr.trans_le ((Y.walkIncStrength_walk_le_etaPrimeInfty _).trans (hstrong.trans_eq (hη d)))

private lemma isSFIG_of_embedding {X : FuzzyIncidenceGraph V} {Y : FuzzyIncidenceGraph W}
    (f : X.graph ↪g Y.graph) (hη : ∀ d : X.graph.Dart, Y.eta (f.toHom.mapDart d) = X.eta d)
    (hY : Y.IsSFIG) : X.IsSFIG := fun d hd ↦
  isStrongPair_of_embedding f hη
    (hY _ ((Y.mem_etaStar _).mpr ((hη d).symm ▸ (X.mem_etaStar d).mp hd)))

/-- If the join `X₁.join X₂` is a strong fuzzy incidence graph, then `X₁` is strong. -/
theorem isSFIG_fst_of_join {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (h : (X₁.join X₂).IsSFIG) : X₁.IsSFIG :=
  isSFIG_of_embedding (Embedding.joinInl (G := X₁.graph) (H := X₂.graph))
    (X₁.join_eta_mapDart_inl X₂) h

/-- If the join `X₁.join X₂` is a strong fuzzy incidence graph, then `X₂` is strong. -/
theorem isSFIG_snd_of_join {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (h : (X₁.join X₂).IsSFIG) : X₂.IsSFIG :=
  isSFIG_of_embedding (Embedding.joinInr (G := X₁.graph) (H := X₂.graph))
    (X₁.join_eta_mapDart_inr X₂) h

/-- If the join `X₁.join X₂` is a strong fuzzy incidence graph, then both `X₁` and `X₂` are strong
fuzzy incidence graphs. -/
theorem isSFIG_fst_and_snd_of_join {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (h : (X₁.join X₂).IsSFIG) : X₁.IsSFIG ∧ X₂.IsSFIG :=
  ⟨isSFIG_fst_of_join h, isSFIG_snd_of_join h⟩

/-- If at every vertex of `X₁` and at every vertex of `X₂`, all incident pairs in `etaStar`
originating at that vertex have equal weight, then `X₁.join X₂` is a strong fuzzy incidence graph.
-/
theorem isSFIG_join_of_forall_incident_eta_eq
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (h₁ : ∀ x (d₁ d₂ : X₁.graph.Dart),
      d₁ ∈ X₁.etaStar → d₂ ∈ X₁.etaStar → d₁.fst = x → d₂.fst = x → X₁.eta d₁ = X₁.eta d₂)
    (h₂ : ∀ y (d₁ d₂ : X₂.graph.Dart),
      d₁ ∈ X₂.etaStar → d₂ ∈ X₂.etaStar → d₁.fst = y → d₂.fst = y → X₂.eta d₁ = X₂.eta d₂) :
    (X₁.join X₂).IsSFIG := by
  intro d hd
  rw [isStrongPair_iff_etaPrimeInfty_le, etaPrimeInfty_le_iff _ ((X₁.join X₂).eta_nonneg d)]
  intro p _ _
  obtain ⟨w, hadj, rest, hpeq⟩ := p.exists_eq_cons_of_ne d.fst_ne_snd
  obtain ⟨hadj_g, hw_eta, _⟩ :=
    ((X₁.join X₂).activeGraph_adj_def d.fst w).mp (deleteEdges_adj.mp hadj).1
  have hwalk_le : (X₁.join X₂).walkIncStrength d p ≤ (X₁.join X₂).eta ⟨(d.fst, w), hadj_g⟩ := by
    rw [hpeq]; refine ((X₁.join X₂).walkIncStrength_le_walkMinEta d _).trans ?_
    rw [Walk.map_cons, walkMinEta_cons]
    exact (min_le_left _ _).trans ((X₁.join X₂).stepMinEta_le_left _)
  have h_le_inl : ∀ (a : V₁) {b' : V₁ ⊕ V₂} (hq_g : (X₁.join X₂).graph.Adj (Sum.inl a) b')
      (_ : (⟨(Sum.inl a, b'), hq_g⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).etaStar),
      (X₁.join X₂).eta ⟨(Sum.inl a, b'), hq_g⟩ ≤ X₁.incidentMinEta a := by
    intro a b' hq_g hq_star; cases b' with
    | inl _ =>
      rw [join_eta_inl_inl, X₁.incidentMinEta_eq_eta_of_forall_eq
        ((X₁.join_etaStar_inl_inl_iff X₂ hq_g).mp hq_star) rfl (h₁ a)]
    | inr _ => rw [join_eta_inl_inr_eq_min]; exact min_le_right _ _
  have h_le_inr : ∀ (b : V₂) {a' : V₁ ⊕ V₂} (hq_g : (X₁.join X₂).graph.Adj (Sum.inr b) a')
      (_ : (⟨(Sum.inr b, a'), hq_g⟩ : (X₁.join X₂).graph.Dart) ∈ (X₁.join X₂).etaStar),
      (X₁.join X₂).eta ⟨(Sum.inr b, a'), hq_g⟩ ≤ X₂.incidentMinEta b := by
    intro b a' hq_g hq_star; cases a' with
    | inl _ => rw [join_eta_inr_inl_eq_min]; exact min_le_right _ _
    | inr _ =>
      rw [join_eta_inr_inr, X₂.incidentMinEta_eq_eta_of_forall_eq
        ((X₁.join_etaStar_inr_inr_iff X₂ hq_g).mp hq_star) rfl (h₂ b)]
  rcases d with ⟨⟨x, y⟩, hd_g⟩
  cases x with
  | inl a =>
    cases y with
    | inl _ =>
      refine hwalk_le.trans ((h_le_inl a hadj_g hw_eta).trans ?_)
      rw [X₁.incidentMinEta_eq_eta_of_forall_eq
        ((X₁.join_etaStar_inl_inl_iff X₂ hd_g).mp hd) rfl (h₁ a), join_eta_inl_inl]
    | inr b =>
      change (X₁.join X₂).walkIncStrength ⟨(Sum.inl a, Sum.inr b), hd_g⟩ p ≤
        (X₁.join X₂).eta ⟨(Sum.inl a, Sum.inr b), hd_g⟩
      rw [join_eta_inl_inr_eq_min]
      rcases min_choice (X₂.eps b) (X₁.incidentMinEta a) with h_min | h_min <;> rw [h_min]
      · exact ((X₁.join X₂).walkIncStrength_le_eta_symm _ _).trans ((X₁.join X₂).eta_le_eps_fst _)
      · exact hwalk_le.trans (h_le_inl a hadj_g hw_eta)
  | inr b =>
    cases y with
    | inl a =>
      change (X₁.join X₂).walkIncStrength ⟨(Sum.inr b, Sum.inl a), hd_g⟩ p ≤
        (X₁.join X₂).eta ⟨(Sum.inr b, Sum.inl a), hd_g⟩
      rw [join_eta_inr_inl_eq_min]
      rcases min_choice (X₁.eps a) (X₂.incidentMinEta b) with h_min | h_min <;> rw [h_min]
      · exact ((X₁.join X₂).walkIncStrength_le_eta_symm _ _).trans ((X₁.join X₂).eta_le_eps_fst _)
      · exact hwalk_le.trans (h_le_inr b hadj_g hw_eta)
    | inr _ =>
      refine hwalk_le.trans ((h_le_inr b hadj_g hw_eta).trans ?_)
      rw [X₂.incidentMinEta_eq_eta_of_forall_eq
        ((X₁.join_etaStar_inr_inr_iff X₂ hd_g).mp hd) rfl (h₂ b), join_eta_inr_inr]

end StrongJoin

/-! ### 3. Finite Counterexamples for Strong Joins -/

section JoinCounterexamples

lemma pathGraph_three_adj_iff (a b : Fin 3) :
    (pathGraph 3).Adj a b ↔ s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma p3_adj_01 : (pathGraph 3).Adj 0 1 := by decide
private lemma p3_adj_10 : (pathGraph 3).Adj 1 0 := by decide
private lemma p3_adj_12 : (pathGraph 3).Adj 1 2 := by decide
private lemma p3_adj_21 : (pathGraph 3).Adj 2 1 := by decide

private lemma pathGraph_three_deleteEdges_s01_inv {u v : Fin 3}
    (h : ((pathGraph 3).deleteEdges {s(0, 1)}).Adj u v) : (u = 0 ↔ v = 0) := by
  revert h; fin_cases u <;> fin_cases v <;> decide
private lemma pathGraph_three_deleteEdges_s12_inv {u v : Fin 3}
    (h : ((pathGraph 3).deleteEdges {s(1, 2)}).Adj u v) : (u = 2 ↔ v = 2) := by
  revert h; fin_cases u <;> fin_cases v <;> decide

private lemma pathGraph_three_no_alt_walk {X : FuzzyIncidenceGraph (Fin 3)}
    (hG : X.graph = pathGraph 3) (d : X.graph.Dart)
    (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) : False := by
  have hle : X.activeGraph.deleteEdges {d.edge} ≤ (pathGraph 3).deleteEdges {d.edge} := by
    intro u v huv; rw [deleteEdges_adj] at huv ⊢; exact ⟨hG ▸ X.activeGraph_le huv.1, huv.2⟩
  let q := p.map (SimpleGraph.Hom.ofLE hle)
  rcases (pathGraph_three_adj_iff d.fst d.snd).mp (hG ▸ d.adj) with h01 | h12
  · have hq : ∀ {x y : Fin 3}, ((pathGraph 3).deleteEdges {d.edge}).Walk x y → (x = 0 ↔ y = 0) := by
      intro x y w; induction w with
      | nil => rfl
      | @cons _ _ _ hs _ ih =>
        exact (pathGraph_three_deleteEdges_s01_inv (by simpa [Dart.edge, h01] using hs)).trans ih
    have hiff := hq q
    rcases Sym2.eq_iff.mp h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hiff
  · have hq : ∀ {x y : Fin 3}, ((pathGraph 3).deleteEdges {d.edge}).Walk x y → (x = 2 ↔ y = 2) := by
      intro x y w; induction w with
      | nil => rfl
      | @cons _ _ _ hs _ ih =>
        exact (pathGraph_three_deleteEdges_s12_inv (by simpa [Dart.edge, h12] using hs)).trans ih
    have hiff := hq q
    rcases Sym2.eq_iff.mp h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hiff

lemma isSFIG_of_graph_eq_pathGraph_three {X : FuzzyIncidenceGraph (Fin 3)}
    (hG : X.graph = pathGraph 3) : X.IsSFIG := fun d _ ↦ by
  rw [X.isStrongPair_iff_etaPrimeInfty_le, X.etaPrimeInfty_le_iff (X.eta_nonneg d)]
  exact fun p _ _ ↦ False.elim (pathGraph_three_no_alt_walk hG d p)

/-- Constructs a fuzzy incidence graph on `pathGraph 3` with full pair set `Set.univ`. -/
def mkPath3FIG (eps : Fin 3 → ℝ) (rho : Sym2 (Fin 3) → ℝ) (eta : (pathGraph 3).Dart → ℝ)
    (he0 : ∀ v, 0 ≤ eps v) (he1 : ∀ v, eps v ≤ 1) (hr0 : ∀ e, 0 ≤ rho e)
    (hrn : ∀ a b, ¬ (pathGraph 3).Adj a b → rho s(a, b) = 0)
    (hrl : ∀ u v, rho s(u, v) ≤ min (eps u) (eps v))
    (hη0 : ∀ d, 0 ≤ eta d) (hηl : ∀ d, eta d ≤ min (eps d.fst) (rho d.edge)) :
    FuzzyIncidenceGraph (Fin 3) :=
  ⟨pathGraph 3, Set.univ, eps, rho, eta, he0, he1, hr0, Sym2.ind hrn, hrl, hη0,
    fun d hd ↦ (hd (Set.mem_univ d)).elim, hηl⟩

/-- Edge membership function for `exam7Left`. -/
def exam7LeftRho (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 0.1 else if e = s(1, 2) then 0.1 else 0
/-- Directed incidence pair membership function for `exam7Left`. -/
def exam7LeftEta (d : (pathGraph 3).Dart) : ℝ :=
  if d.fst = 1 ∧ d.snd = 2 then 0.05 else 0.1

/-- First `pathGraph 3` strong fuzzy incidence graph in the join-of-SFIGs counterexample,
with vertex memberships `(0.1, 0.3, 0.1)`, edge weights `0.1`, and directed pair weights
`(0, 1) ↦ 0.1`, `(1, 0) ↦ 0.1`, `(1, 2) ↦ 0.05`, `(2, 1) ↦ 0.1`. -/
def exam7Left : FuzzyIncidenceGraph (Fin 3) :=
  mkPath3FIG (fun | 0 => 0.1 | 1 => 0.3 | 2 => 0.1) exam7LeftRho exam7LeftEta
    (fun v ↦ by fin_cases v <;> norm_num) (fun v ↦ by fin_cases v <;> norm_num)
    (fun _ ↦ by dsimp [exam7LeftRho]; split_ifs <;> norm_num)
    (fun a b he ↦ by
      rcases not_or.mp ((pathGraph_three_adj_iff a b).not.mp he) with ⟨h1, h2⟩
      simp [exam7LeftRho, h1, h2])
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> dsimp [exam7LeftRho] <;> simp <;> norm_num)
    (fun _ ↦ by dsimp [exam7LeftEta]; split_ifs <;> norm_num)
    (fun ⟨⟨u, v⟩, h⟩ ↦ by
      fin_cases u <;> fin_cases v <;>
        first | exact absurd h (by decide)
              | (dsimp [exam7LeftEta, exam7LeftRho, Dart.edge]; norm_num))

/-- Edge membership function for `exam7Right`. -/
def exam7RightRho (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 0.1 else if e = s(1, 2) then 0.2 else 0
/-- Directed incidence pair membership function for `exam7Right`. -/
def exam7RightEta (d : (pathGraph 3).Dart) : ℝ :=
  if d.fst = 1 ∧ d.snd = 0 then 0.05 else if d.edge = s(0, 1) then 0.1 else 0.2

/-- Second `pathGraph 3` strong fuzzy incidence graph in the join-of-SFIGs counterexample,
with vertex memberships `(0.1, 0.4, 0.2)`, edge weights `s(0, 1) ↦ 0.1, s(1, 2) ↦ 0.2`, and
directed pair weights `(0, 1) ↦ 0.1`, `(1, 0) ↦ 0.05`, `(1, 2) ↦ 0.2`, `(2, 1) ↦ 0.2`. -/
def exam7Right : FuzzyIncidenceGraph (Fin 3) :=
  mkPath3FIG (fun | 0 => 0.1 | 1 => 0.4 | 2 => 0.2) exam7RightRho exam7RightEta
    (fun v ↦ by fin_cases v <;> norm_num) (fun v ↦ by fin_cases v <;> norm_num)
    (fun _ ↦ by dsimp [exam7RightRho]; split_ifs <;> norm_num)
    (fun a b he ↦ by
      rcases not_or.mp ((pathGraph_three_adj_iff a b).not.mp he) with ⟨h1, h2⟩
      simp [exam7RightRho, h1, h2])
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> dsimp [exam7RightRho] <;> simp <;> norm_num)
    (fun _ ↦ by dsimp [exam7RightEta]; split_ifs <;> norm_num)
    (fun ⟨⟨u, v⟩, h⟩ ↦ by
      fin_cases u <;> fin_cases v <;>
        first | exact absurd h (by decide)
              | (dsimp [exam7RightEta, exam7RightRho, Dart.edge]; norm_num))

private lemma exam7Left_eta_eq {u v : Fin 3} (h : (pathGraph 3).Adj u v) :
    exam7Left.eta ⟨(u, v), h⟩ = exam7LeftEta ⟨(u, v), h⟩ := rfl
private lemma exam7Right_eta_eq {u v : Fin 3} (h : (pathGraph 3).Adj u v) :
    exam7Right.eta ⟨(u, v), h⟩ = exam7RightEta ⟨(u, v), h⟩ := rfl

private lemma exam7Left_incidentMinEta_zero : exam7Left.incidentMinEta 0 = 0.1 := by
  have h01_s : (⟨(0, 1), p3_adj_01⟩ : exam7Left.graph.Dart) ∈ exam7Left.etaStar := by
    rw [exam7Left.mem_etaStar, exam7Left_eta_eq]; simp [exam7LeftEta]; norm_num
  refine (exam7Left.incidentMinEta_eq_eta_of_forall_eq h01_s rfl fun d₁ d₂ _ _ h₁ h₂ ↦ ?_).trans
    (by rw [exam7Left_eta_eq]; simp [exam7LeftEta])
  rcases d₁ with ⟨⟨_, _⟩, g₁⟩; rcases d₂ with ⟨⟨_, _⟩, g₂⟩; dsimp at h₁ h₂; subst h₁; subst h₂
  rw [exam7Left_eta_eq g₁, exam7Left_eta_eq g₂]; simp [exam7LeftEta]

private lemma exam7Right_incidentMinEta_zero : exam7Right.incidentMinEta 0 = 0.1 := by
  have h01_s : (⟨(0, 1), p3_adj_01⟩ : exam7Right.graph.Dart) ∈ exam7Right.etaStar := by
    rw [exam7Right.mem_etaStar, exam7Right_eta_eq]; simp [exam7RightEta, Dart.edge]; norm_num
  refine (exam7Right.incidentMinEta_eq_eta_of_forall_eq h01_s rfl fun d₁ d₂ _ _ h₁ h₂ ↦ ?_).trans
    (by rw [exam7Right_eta_eq]; simp [exam7RightEta, Dart.edge])
  have hd : ∀ d : (pathGraph 3).Dart, d.fst = 0 → d = ⟨(0, 1), p3_adj_01⟩ := by
    rintro ⟨⟨u, v⟩, h⟩ rfl
    have hv : v = 1 := by fin_cases v <;> first | rfl | exact absurd h (by decide)
    subst hv; rfl
  rw [hd d₁ h₁, hd d₂ h₂]

private lemma exam7Right_incidentMinEta_two : exam7Right.incidentMinEta 2 = 0.2 := by
  have h21_s : (⟨(2, 1), p3_adj_21⟩ : exam7Right.graph.Dart) ∈ exam7Right.etaStar := by
    rw [exam7Right.mem_etaStar, exam7Right_eta_eq]; simp [exam7RightEta, Dart.edge]; norm_num
  refine (exam7Right.incidentMinEta_eq_eta_of_forall_eq h21_s rfl fun d₁ d₂ _ _ h₁ h₂ ↦ ?_).trans
    (by rw [exam7Right_eta_eq]; simp [exam7RightEta, Dart.edge])
  have hd : ∀ d : (pathGraph 3).Dart, d.fst = 2 → d = ⟨(2, 1), p3_adj_21⟩ := by
    rintro ⟨⟨u, v⟩, h⟩ rfl
    have hv : v = 1 := by fin_cases v <;> first | rfl | exact absurd h (by decide)
    subst hv; rfl
  rw [hd d₁ h₁, hd d₂ h₂]

lemma exam7_act_inr0_inr1 :
    (exam7Left.join exam7Right).activeGraph.Adj (Sum.inr 0) (Sum.inr 1) := by
  rw [join_activeGraph_adj_inr_iff, activeGraph_adj]
  refine ⟨p3_adj_01, ?_, ?_⟩ <;> dsimp [exam7Right, mkPath3FIG, exam7RightEta, Dart.edge] <;>
    norm_num
lemma exam7_act_inr1_inr2 :
    (exam7Left.join exam7Right).activeGraph.Adj (Sum.inr 1) (Sum.inr 2) := by
  rw [join_activeGraph_adj_inr_iff, activeGraph_adj]
  refine ⟨p3_adj_12, ?_, ?_⟩ <;> dsimp [exam7Right, mkPath3FIG, exam7RightEta, Dart.edge] <;>
    norm_num
lemma exam7_act_inr2_inl0 :
    (exam7Left.join exam7Right).activeGraph.Adj (Sum.inr 2) (Sum.inl 0) := by
  rw [SimpleGraph.adj_comm, join_activeGraph_adj_inl_inr_iff,
    exam7Left_incidentMinEta_zero, exam7Right_incidentMinEta_two]; norm_num
lemma exam7_act_inl0_inr0 :
    (exam7Left.join exam7Right).activeGraph.Adj (Sum.inl 0) (Sum.inr 0) := by
  rw [join_activeGraph_adj_inl_inr_iff,
    exam7Left_incidentMinEta_zero, exam7Right_incidentMinEta_zero]; norm_num

/-- The 4-cycle `inr 0 - inr 1 - inr 2 - inl 0 - inr 0` in
`(exam7Left.join exam7Right).activeGraph` having unique weakest incidence pair `(inr 1, inr 0)`. -/
def exam7Cycle : (exam7Left.join exam7Right).activeGraph.Walk (Sum.inr 0) (Sum.inr 0) :=
  Walk.cons exam7_act_inr0_inr1 <| Walk.cons exam7_act_inr1_inr2 <|
  Walk.cons exam7_act_inr2_inl0 <| Walk.cons exam7_act_inl0_inr0 Walk.nil

/-- Explicit counterexample showing that the join of two strong fuzzy incidence graphs need not be
strong: `exam7Left` and `exam7Right` are strong, while `exam7Left.join exam7Right` contains a
delta pair at `(inr 1, inr 0)` and a non-WFIC 4-cycle `exam7Cycle`. -/
theorem join_not_isSFIG_counterexample :
    exam7Left.IsSFIG ∧ exam7Right.IsSFIG ∧
      ¬ (exam7Left.join exam7Right).IsSFIG ∧
      (exam7Left.join exam7Right).IsDeltaPair
        ⟨(Sum.inr 1, Sum.inr 0), join_adj_inr.mpr (by decide : (pathGraph 3).Adj 1 0)⟩ ∧
      exam7Cycle.IsCycle ∧ ¬ (exam7Left.join exam7Right).IsWFIC exam7Cycle := by
  have hL : exam7Left.IsSFIG := isSFIG_of_graph_eq_pathGraph_three rfl
  have hR : exam7Right.IsSFIG := isSFIG_of_graph_eq_pathGraph_three rfl
  have h10_j : (exam7Left.join exam7Right).graph.Adj (.inr 1) (.inr 0) := join_adj_inr.mpr p3_adj_10
  have h12_j : (exam7Left.join exam7Right).graph.Adj (.inr 1) (.inr 2) := join_adj_inr.mpr p3_adj_12
  have h20_j : (exam7Left.join exam7Right).graph.Adj (.inr 2) (.inl 0) := join_adj_inr_inl 2 0
  have h00_j : (exam7Left.join exam7Right).graph.Adj (.inl 0) (.inr 0) := join_adj_inl_inr 0 0
  let d : (exam7Left.join exam7Right).graph.Dart := ⟨(.inr 1, .inr 0), h10_j⟩
  have hd_eta : (exam7Left.join exam7Right).eta d = 0.05 :=
    (rfl : _ = exam7RightEta ⟨(1, 0), p3_adj_10⟩).trans (by simp [exam7RightEta])
  have h01_eta : (exam7Left.join exam7Right).eta ⟨(.inr 0, .inr 1), h10_j.symm⟩ = 0.1 :=
    (rfl : _ = exam7RightEta ⟨(0, 1), p3_adj_01⟩).trans (by simp [exam7RightEta, Dart.edge])
  have hds_eta : (exam7Left.join exam7Right).eta d.symm = 0.1 := h01_eta
  have h12_eta : (exam7Left.join exam7Right).eta ⟨(.inr 1, .inr 2), h12_j⟩ = 0.2 :=
    (rfl : _ = exam7RightEta ⟨(1, 2), p3_adj_12⟩).trans (by simp [exam7RightEta, Dart.edge])
  have h21_eta : (exam7Left.join exam7Right).eta ⟨(.inr 2, .inr 1), h12_j.symm⟩ = 0.2 :=
    (rfl : _ = exam7RightEta ⟨(2, 1), p3_adj_21⟩).trans (by simp [exam7RightEta, Dart.edge])
  have h20_eta : (exam7Left.join exam7Right).eta ⟨(.inr 2, .inl 0), h20_j⟩ = 0.1 := by
    rw [join_eta_inr_inl_eq_min, exam7Right_incidentMinEta_two]; norm_num [exam7Left, mkPath3FIG]
  have h02_eta : (exam7Left.join exam7Right).eta ⟨(.inl 0, .inr 2), h20_j.symm⟩ = 0.1 := by
    rw [join_eta_inl_inr_eq_min, exam7Left_incidentMinEta_zero]; norm_num [exam7Right, mkPath3FIG]
  have h00_eta : (exam7Left.join exam7Right).eta ⟨(.inl 0, .inr 0), h00_j⟩ = 0.1 := by
    rw [join_eta_inl_inr_eq_min, exam7Left_incidentMinEta_zero]; norm_num [exam7Right, mkPath3FIG]
  have h00'_eta : (exam7Left.join exam7Right).eta ⟨(.inr 0, .inl 0), h00_j.symm⟩ = 0.1 := by
    rw [join_eta_inr_inl_eq_min, exam7Right_incidentMinEta_zero]; norm_num [exam7Left, mkPath3FIG]
  have hp1 : ((exam7Left.join exam7Right).activeGraph.deleteEdges {d.edge}).Adj (.inr 1) (.inr 2) :=
    deleteEdges_adj.mpr ⟨exam7_act_inr1_inr2, by simp [d, Dart.edge]⟩
  have hp2 : ((exam7Left.join exam7Right).activeGraph.deleteEdges {d.edge}).Adj (.inr 2) (.inl 0) :=
    deleteEdges_adj.mpr ⟨exam7_act_inr2_inl0, by simp [d, Dart.edge]⟩
  have hp3 : ((exam7Left.join exam7Right).activeGraph.deleteEdges {d.edge}).Adj (.inl 0) (.inr 0) :=
    deleteEdges_adj.mpr ⟨exam7_act_inl0_inr0, by simp [d, Dart.edge]⟩
  let p : ((exam7Left.join exam7Right).activeGraph.deleteEdges {d.edge}).Walk (.inr 1) (.inr 0) :=
    Walk.cons hp1 (Walk.cons hp2 (Walk.cons hp3 Walk.nil))
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def]; simp only [p, Walk.support_cons, Walk.support_nil]; decide
  have hstrength : (exam7Left.join exam7Right).walkIncStrength d p = 0.1 := by
    rw [walkIncStrength_def, Walk.map_cons, Walk.map_cons, Walk.map_cons, Walk.map_nil,
      walkMinEta_cons, walkMinEta_cons, walkMinEta_cons, walkMinEta_nil,
      stepMinEta_def, stepMinEta_def, stepMinEta_def]
    simp only [SimpleGraph.Hom.ofLE_apply]
    rw [show (exam7Left.join exam7Right).eta ⟨(.inr 1, .inr 2), _⟩ = 0.2 from h12_eta,
      show (exam7Left.join exam7Right).eta ⟨(.inr 2, .inr 1), _⟩ = 0.2 from h21_eta,
      show (exam7Left.join exam7Right).eta ⟨(.inr 2, .inl 0), _⟩ = 0.1 from h20_eta,
      show (exam7Left.join exam7Right).eta ⟨(.inl 0, .inr 2), _⟩ = 0.1 from h02_eta,
      show (exam7Left.join exam7Right).eta ⟨(.inl 0, .inr 0), _⟩ = 0.1 from h00_eta,
      show (exam7Left.join exam7Right).eta ⟨(.inr 0, .inl 0), _⟩ = 0.1 from h00'_eta, hds_eta]
    norm_num
  have hdelta : (exam7Left.join exam7Right).IsDeltaPair d := by
    rw [isDeltaPair_iff, hd_eta]
    exact lt_of_lt_of_le (by norm_num : (0.05 : ℝ) < 0.1) (hstrength ▸
      (exam7Left.join exam7Right).walkIncStrength_le_etaPrimeInfty hp_path
        (by rw [hds_eta]; norm_num))
  have hnotSFIG : ¬ (exam7Left.join exam7Right).IsSFIG := fun hS ↦
    ((exam7Left.join exam7Right).isStrongPair_iff_not_isDeltaPair d).mp
      (hS d ((mem_etaStar _ d).mpr (by rw [hd_eta]; norm_num))) hdelta
  have hcyc : exam7Cycle.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, fun hnil ↦ by simp [exam7Cycle] at hnil, ?_⟩
    · change ([s(.inr 0, .inr 1), s(.inr 1, .inr 2), s(.inr 2, .inl 0), s(.inl 0, .inr 0)] :
        List (Sym2 (Fin 3 ⊕ Fin 3))).Nodup; decide
    · change ([.inr 1, .inr 2, .inl 0, .inr 0] : List (Fin 3 ⊕ Fin 3)).Nodup; decide
  have hsymm_mk : ∀ (u v : Fin 3 ⊕ Fin 3) (h : (exam7Left.join exam7Right).graph.Adj u v),
      (⟨(u, v), h⟩ : (exam7Left.join exam7Right).graph.Dart).symm = ⟨(v, u), h.symm⟩ :=
    fun _ _ _ ↦ rfl
  have hnotWFIC : ¬ (exam7Left.join exam7Right).IsWFIC exam7Cycle := by
    intro ⟨_, hWFIC⟩
    have hd_cyc : d ∈ (exam7Left.join exam7Right).cycleDartSet exam7Cycle := by
      refine (mem_cycleDartSet _ exam7Cycle d).mpr ⟨d.symm, ?_, Or.inr (Dart.symm_symm d).symm⟩
      change ({ toProd := (.inr 0, .inr 1), adj := _ } : (exam7Left.join exam7Right).graph.Dart) ∈
        ((exam7Cycle.map (SimpleGraph.Hom.ofLE (exam7Left.join exam7Right).activeGraph_le)).darts)
      simp [exam7Cycle]
    obtain ⟨d₁, hd₁, hne, hle⟩ := hWFIC d hd_cyc
    obtain ⟨q, hq, hqeq⟩ := (mem_cycleDartSet _ exam7Cycle d₁).mp hd₁
    simp only [exam7Cycle, Walk.map_cons, Walk.map_nil, Walk.darts_cons, Walk.darts_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rcases hqeq with rfl | rfl <;>
      simp only [SimpleGraph.Hom.ofLE_apply, hsymm_mk] at hle hne
    · rw [hd_eta, show (exam7Left.join exam7Right).eta _ = 0.1 from h01_eta] at hle; norm_num at hle
    · exact hne (Dart.ext _ _ rfl)
    · rw [hd_eta, show (exam7Left.join exam7Right).eta _ = 0.2 from h12_eta] at hle; norm_num at hle
    · rw [hd_eta, show (exam7Left.join exam7Right).eta _ = 0.2 from h21_eta] at hle; norm_num at hle
    · rw [hd_eta, show (exam7Left.join exam7Right).eta _ = 0.1 from h20_eta] at hle; norm_num at hle
    · rw [hd_eta, show (exam7Left.join exam7Right).eta _ = 0.1 from h02_eta] at hle; norm_num at hle
    · rw [hd_eta, show (exam7Left.join exam7Right).eta _ = 0.1 from h00_eta] at hle; norm_num at hle
    · rw [hd_eta, show (exam7Left.join exam7Right).eta _ = 0.1 from h00'_eta] at hle
      norm_num at hle
  exact ⟨hL, hR, hnotSFIG, hdelta, hcyc, hnotWFIC⟩

/-- Edge membership function for `exam12Left`. -/
def exam12LeftRho (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 0.2 else if e = s(1, 2) then 0.3 else 0
/-- Directed incidence pair membership function for `exam12Left`. -/
def exam12LeftEta (d : (pathGraph 3).Dart) : ℝ :=
  if d.fst = 1 ∧ d.snd = 2 then 0.2 else if d.fst = 2 ∧ d.snd = 1 then 0.3 else 0.1

/-- First `pathGraph 3` fuzzy incidence graph witnessing that the equal-incident-weight condition
is not necessary for a strong join: vertex `1` has incident pair weights `0.1` and `0.2`. -/
def exam12Left : FuzzyIncidenceGraph (Fin 3) :=
  mkPath3FIG (fun | 0 => 0.3 | 1 => 0.4 | 2 => 0.5) exam12LeftRho exam12LeftEta
    (fun v ↦ by fin_cases v <;> norm_num) (fun v ↦ by fin_cases v <;> norm_num)
    (fun _ ↦ by dsimp [exam12LeftRho]; split_ifs <;> norm_num)
    (fun a b he ↦ by
      rcases not_or.mp ((pathGraph_three_adj_iff a b).not.mp he) with ⟨h1, h2⟩
      simp [exam12LeftRho, h1, h2])
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> dsimp [exam12LeftRho] <;> simp <;> norm_num)
    (fun _ ↦ by dsimp [exam12LeftEta]; split_ifs <;> norm_num)
    (fun ⟨⟨u, v⟩, h⟩ ↦ by
      fin_cases u <;> fin_cases v <;>
        first | exact absurd h (by decide)
              | (dsimp [exam12LeftEta, exam12LeftRho, Dart.edge]; norm_num))

/-- Edge membership function for `exam12Right`. -/
def exam12RightRho (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) ∨ e = s(1, 2) then 0.1 else 0

/-- Second `pathGraph 3` fuzzy incidence graph with uniform `0.1` weights, paired with `exam12Left`
to yield a strong join despite unequal incident weights at vertex `1` of `exam12Left`. -/
def exam12Right : FuzzyIncidenceGraph (Fin 3) :=
  mkPath3FIG (fun _ ↦ 0.1) exam12RightRho (fun _ ↦ 0.1)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by dsimp [exam12RightRho]; split_ifs <;> norm_num)
    (fun a b he ↦ by
      rcases not_or.mp ((pathGraph_three_adj_iff a b).not.mp he) with ⟨h1, h2⟩
      simp [exam12RightRho, h1, h2])
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> dsimp [exam12RightRho] <;> simp <;> norm_num)
    (fun _ ↦ by norm_num)
    (fun ⟨⟨u, v⟩, h⟩ ↦ by
      fin_cases u <;> fin_cases v <;>
        first | exact absurd h (by decide) | (dsimp [exam12RightRho, Dart.edge]; simp))

private lemma exam12Left_eta_eq {u v : Fin 3} (h : (pathGraph 3).Adj u v) :
    exam12Left.eta ⟨(u, v), h⟩ = exam12LeftEta ⟨(u, v), h⟩ := rfl
private lemma exam12Right_eta_eq (d : exam12Right.graph.Dart) : exam12Right.eta d = 0.1 := rfl

private lemma exam12Left_incidentMinEta_ge (a : Fin 3) :
    (0.1 : ℝ) ≤ exam12Left.incidentMinEta a := by
  by_cases h : ∃ d ∈ exam12Left.etaStar, d.fst = a
  · rw [exam12Left.le_incidentMinEta_iff h]
    rintro ⟨⟨_, _⟩, huv⟩ _ _; rw [exam12Left_eta_eq huv]
    dsimp [exam12LeftEta]; split_ifs <;> norm_num
  · rw [exam12Left.incidentMinEta_eq_eps_of_not_exists h]
    fin_cases a <;> dsimp [exam12Left, mkPath3FIG] <;> norm_num

private lemma exam12Right_incidentMinEta_eq (b : Fin 3) : exam12Right.incidentMinEta b = 0.1 := by
  by_cases h : ∃ d ∈ exam12Right.etaStar, d.fst = b
  · obtain ⟨d, hd, hfst⟩ := h
    refine le_antisymm (hfst ▸ (exam12Right.incidentMinEta_le_eta hd).trans_eq
      (exam12Right_eta_eq d)) ?_
    rw [exam12Right.le_incidentMinEta_iff ⟨d, hd, hfst⟩]
    exact fun d' _ _ ↦ (exam12Right_eta_eq d').ge
  · exact exam12Right.incidentMinEta_eq_eps_of_not_exists h

private def exam12InLeft01 : Fin 3 ⊕ Fin 3 → Bool | .inl 0 | .inl 1 => true | _ => false

private lemma exam12_cross_eta_eq_left (a b : Fin 3)
    (h : (exam12Left.join exam12Right).graph.Adj (Sum.inl a) (Sum.inr b)) :
    (exam12Left.join exam12Right).eta ⟨(Sum.inl a, Sum.inr b), h⟩ = 0.1 := by
  rw [join_eta_inl_inr_eq_min, show exam12Right.eps b = 0.1 from rfl,
    min_eq_left (exam12Left_incidentMinEta_ge a)]

private lemma exam12_cross_eta_eq_right (b a : Fin 3)
    (h : (exam12Left.join exam12Right).graph.Adj (Sum.inr b) (Sum.inl a)) :
    (exam12Left.join exam12Right).eta ⟨(Sum.inr b, Sum.inl a), h⟩ = 0.1 := by
  rw [join_eta_inr_inl_eq_min, exam12Right_incidentMinEta_eq b]
  refine min_eq_right ?_; fin_cases a <;> dsimp [exam12Left, mkPath3FIG] <;> norm_num

private lemma exam12_walk_cross_step {x y : Fin 3 ⊕ Fin 3}
    (w : ((exam12Left.join exam12Right).activeGraph.deleteEdges
      {s(Sum.inl 1, Sum.inl 2)}).Walk x y)
    (hx : exam12InLeft01 x = true) (hy : exam12InLeft01 y = false) :
    (exam12Left.join exam12Right).walkMinEta (w.map (SimpleGraph.Hom.ofLE
      ((SimpleGraph.deleteEdges_le _).trans (exam12Left.join exam12Right).activeGraph_le))) ≤
      0.1 := by
  induction w with
  | nil => simp [hx] at hy
  | @cons u v _ hadj _ ih =>
    rw [Walk.map_cons, walkMinEta_cons]
    cases hv : exam12InLeft01 v
    · obtain ⟨hact, hne⟩ := deleteEdges_adj.mp hadj
      have hadj_g := (exam12Left.join exam12Right).activeGraph_le hact
      have heta : (exam12Left.join exam12Right).eta ⟨(u, v), hadj_g⟩ = 0.1 := by
        rcases u with u₁ | u₂
        · rcases v with v₁ | v₂
          · have hu₁ : u₁ = 0 ∨ u₁ = 1 := by fin_cases u₁ <;> simp_all [exam12InLeft01]
            have hv₁ : v₁ = 2 := by fin_cases v₁ <;> simp_all [exam12InLeft01]
            subst hv₁; rcases hu₁ with rfl | rfl
            · exact absurd (join_adj_inl.mp hadj_g : (pathGraph 3).Adj 0 2) (by decide)
            · exact absurd rfl hne
          · exact exam12_cross_eta_eq_left u₁ v₂ hadj_g
        · simp [exam12InLeft01] at hx
      exact (min_le_left _ _).trans
        (((exam12Left.join exam12Right).stepMinEta_le_left _).trans_eq heta)
    · exact (min_le_right _ _).trans (ih hv hy)

/-- Explicit finite witness showing that the converse of the equal-incident-weight sufficient
condition fails: `exam12Left.join exam12Right` is a strong fuzzy incidence graph (and hence both
factors are strong), even though vertex `1` in `exam12Left` has distinct incident positive-support
pair weights `0.1` and `0.2`. -/
theorem join_isSFIG_not_converse_thm10 :
    (exam12Left.join exam12Right).IsSFIG ∧ exam12Left.IsSFIG ∧ exam12Right.IsSFIG ∧
      ∃ d₁ d₂ : exam12Left.graph.Dart,
        d₁ ∈ exam12Left.etaStar ∧ d₂ ∈ exam12Left.etaStar ∧
        d₁.fst = 1 ∧ d₂.fst = 1 ∧ exam12Left.eta d₁ ≠ exam12Left.eta d₂ := by
  have hSFIG : (exam12Left.join exam12Right).IsSFIG := by
    intro d _
    rw [isStrongPair_iff_etaPrimeInfty_le,
      etaPrimeInfty_le_iff _ ((exam12Left.join exam12Right).eta_nonneg d)]
    intro p _ _
    rcases d with ⟨⟨x, y⟩, hadj⟩
    cases x with
    | inl a =>
      cases y with
      | inl c =>
        have hadj₁ : (pathGraph 3).Adj a c := join_adj_inl.mp hadj
        fin_cases a <;> fin_cases c <;> try exact absurd hadj₁ (by decide)
        · refine ((exam12Left.join exam12Right).walkIncStrength_le_eta_symm _ p).trans ?_
          dsimp [Dart.symm, join, exam12Left, mkPath3FIG, exam12LeftEta]; norm_num
        · refine ((exam12Left.join exam12Right).walkIncStrength_le_eta_symm _ p).trans ?_
          dsimp [Dart.symm, join, exam12Left, mkPath3FIG, exam12LeftEta]; norm_num
        · have hedge : ({({ fst := Sum.inl 1, snd := Sum.inl 2, adj := hadj } :
              (exam12Left.join exam12Right).graph.Dart).edge} : Set (Sym2 (Fin 3 ⊕ Fin 3))) =
              {s(Sum.inl 1, Sum.inl 2)} := rfl
          let p' : ((exam12Left.join exam12Right).activeGraph.deleteEdges
              {s(Sum.inl 1, Sum.inl 2)}).Walk (Sum.inl 1) (Sum.inl 2) := hedge ▸ p
          refine (((exam12Left.join exam12Right).walkIncStrength_le_walkMinEta _ p).trans
            (exam12_walk_cross_step p' rfl rfl)).trans ?_
          dsimp [join, exam12Left, mkPath3FIG, exam12LeftEta]; norm_num
        · refine ((exam12Left.join exam12Right).walkIncStrength_le_eta_symm _ p).trans ?_
          dsimp [Dart.symm, join, exam12Left, mkPath3FIG, exam12LeftEta]; norm_num
      | inr b =>
        refine ((exam12Left.join exam12Right).walkIncStrength_le_eta_symm _ p).trans ?_
        rw [show (exam12Left.join exam12Right).eta
              (⟨(Sum.inl a, Sum.inr b), hadj⟩ : (exam12Left.join exam12Right).graph.Dart).symm =
                0.1 from exam12_cross_eta_eq_right b a hadj.symm,
          exam12_cross_eta_eq_left a b hadj]
    | inr b =>
      cases y with
      | inl a =>
        refine ((exam12Left.join exam12Right).walkIncStrength_le_eta_symm _ p).trans ?_
        rw [show (exam12Left.join exam12Right).eta
              (⟨(Sum.inr b, Sum.inl a), hadj⟩ : (exam12Left.join exam12Right).graph.Dart).symm =
                0.1 from exam12_cross_eta_eq_left a b hadj.symm,
          exam12_cross_eta_eq_right b a hadj]
      | inr _ =>
        exact ((exam12Left.join exam12Right).walkIncStrength_le_eta_symm _ p).trans le_rfl
  obtain ⟨hL, hR⟩ := isSFIG_fst_and_snd_of_join hSFIG
  refine ⟨hSFIG, hL, hR, ⟨(1, 0), p3_adj_10⟩, ⟨(1, 2), p3_adj_12⟩, ?_, ?_, rfl, rfl, ?_⟩
  · rw [exam12Left.mem_etaStar]; dsimp [exam12Left, mkPath3FIG, exam12LeftEta]; norm_num
  · rw [exam12Left.mem_etaStar]; dsimp [exam12Left, mkPath3FIG, exam12LeftEta]; norm_num
  · dsimp [exam12Left, mkPath3FIG, exam12LeftEta]; norm_num

end JoinCounterexamples

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
