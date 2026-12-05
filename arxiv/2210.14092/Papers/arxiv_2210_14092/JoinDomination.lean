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
public import Papers.arxiv_2210_14092.Join
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Strong Incidence Domination in the Join of Fuzzy Incidence Graphs

Formalization of strong incidence neighbors and strong incidence dominating sets (`SIDS`) in the
join $X_1 \oplus X_2$ of fuzzy incidence graphs, repaired upper bounds and exact infimum/cardinality
formulas for the strong incidence domination number $\gamma_{IS}(X_1 \oplus X_2)$, and explicit
finite counterexamples refuting the literal weight and minimum-weight cardinality equalities claimed
in the source paper as well as illustrating why strictly positive vertex memberships are required
for cross-pairs `{inl a, inr b}` to dominate the join, proved under standard Lean axioms.

## Main declarations

- **Strong incidence neighbors and dominating sets in joins**:
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.joinCrossPair`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.join_isSIN_inl_inl_iff`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.join_isSIN_inr_inr_iff`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.join_isSIN_inl_inr`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.isSIDS_join_map_inl`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.isSIDS_join_map_inr`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.isSIDS_join_pair`.
- **Repaired domination bounds, exact infimum, and cardinality identity**:
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.join_sidn_le_min_sidsWeight`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.join_sidn_le_of_forall_incident_eta_eq`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.join_sidn_eq`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.join_minSIDSCard_eq`.
- **Errata and hypothesis-necessity counterexamples**:
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.errataPath3`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.errataPath4`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.thm13_cor15_counterexample`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.cor14_minWeight_counterexample`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.join_eps_zero_pair_not_isSIDS`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Section 3:
- `\label{13}` (Theorem, errata & repaired bound/exact infimum):
  `FuzzyIncidenceGraph.join_sidn_le_min_sidsWeight`, `FuzzyIncidenceGraph.join_sidn_eq`,
  `FuzzyIncidenceGraph.thm13_cor15_counterexample`,
  `FuzzyIncidenceGraph.join_eps_zero_pair_not_isSIDS`.
- `\label{14}` (Corollary, errata & repaired cardinality identity):
  `FuzzyIncidenceGraph.join_minSIDSCard_eq`,
  `FuzzyIncidenceGraph.cor14_minWeight_counterexample`.
- `\label{15}` (Corollary, errata & repaired bound):
  `FuzzyIncidenceGraph.join_sidn_le_of_forall_incident_eta_eq`,
  `FuzzyIncidenceGraph.thm13_cor15_counterexample`.

## Formalization Notes

In `main.tex` (`arXiv:2210.14092v1`), Theorem `\label{13}`,
Corollary `\label{14}`, and Corollary `\label{15}` claim equality between
$\gamma_{IS}(X_1 \oplus X_2)$ (resp. $|D|$) and the minimum over minimum-weight `SIDS`s $D_1$,
$D_2$ and pairs $\{a, b\}$. On `errataPath3.join errataPath4`, the non-minimum-weight `SIDS`
`{1}` of `errataPath3` has join weight `0.15 < 0.24 = W(D₁)` and cardinality `1 < 2`, refuting
literal equality (`thm13_cor15_counterexample`, `cor14_minWeight_counterexample`). Moreover,
`join_eps_zero_pair_not_isSIDS` shows that strictly positive vertex memberships (`0 < eps`) are
needed for cross-pairs `{inl a, inr b}` to dominate $X_1 \oplus X_2$.
-/

public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

namespace FuzzyIncidenceGraph

/-! ### 1. Strong Incidence Neighbors and Dominating Sets in Joins -/

section JoinDominationBounds

variable {V₁ V₂ : Type*}

private lemma isSIDS_nonempty [Nonempty V₁] {X₁ : FuzzyIncidenceGraph V₁} {D : Finset V₁}
    (hD : X₁.IsSIDS (D : Set V₁)) : D.Nonempty := by
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hnot
  subst hnot; rw [Finset.coe_empty] at hD
  obtain ⟨a⟩ := ‹Nonempty V₁›
  obtain ⟨_, hmem, _⟩ := (X₁.isSIDS_iff ∅).mp hD a (Set.notMem_empty a)
  exact Set.notMem_empty _ hmem

lemma join_isSIN_inl_inl_iff {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) (u v : V₁) :
    (X₁.join X₂).IsSIN (Sum.inl u) (Sum.inl v) ↔ X₁.IsSIN u v := by
  have hX₁ : X₁.IsSFIG := isSFIG_fst_of_join hS
  rw [isSIN_iff, isSIN_iff]
  constructor
  · rintro ⟨h, h1, h2, _, _⟩
    have h1' := (X₁.join_etaStar_inl_inl_iff X₂ h).mp h1
    have h2' := (X₁.join_etaStar_inl_inl_iff X₂ h.symm).mp h2
    exact ⟨join_adj_inl.mp h, h1', h2', hX₁ _ h1', hX₁ _ h2'⟩
  · rintro ⟨h, h1, h2, _, _⟩
    have h' : (X₁.join X₂).graph.Adj (Sum.inl u) (Sum.inl v) := join_adj_inl.mpr h
    have h1' := (X₁.join_etaStar_inl_inl_iff X₂ h').mpr h1
    have h2' := (X₁.join_etaStar_inl_inl_iff X₂ h'.symm).mpr h2
    exact ⟨h', h1', h2', hS _ h1', hS _ h2'⟩

lemma join_isSIN_inr_inr_iff {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) (u v : V₂) :
    (X₁.join X₂).IsSIN (Sum.inr u) (Sum.inr v) ↔ X₂.IsSIN u v := by
  have hX₂ : X₂.IsSFIG := isSFIG_snd_of_join hS
  rw [isSIN_iff, isSIN_iff]
  constructor
  · rintro ⟨h, h1, h2, _, _⟩
    have h1' := (X₁.join_etaStar_inr_inr_iff X₂ h).mp h1
    have h2' := (X₁.join_etaStar_inr_inr_iff X₂ h.symm).mp h2
    exact ⟨join_adj_inr.mp h, h1', h2', hX₂ _ h1', hX₂ _ h2'⟩
  · rintro ⟨h, h1, h2, _, _⟩
    have h' : (X₁.join X₂).graph.Adj (Sum.inr u) (Sum.inr v) := join_adj_inr.mpr h
    have h1' := (X₁.join_etaStar_inr_inr_iff X₂ h').mpr h1
    have h2' := (X₁.join_etaStar_inr_inr_iff X₂ h'.symm).mpr h2
    exact ⟨h', h1', h2', hS _ h1', hS _ h2'⟩

lemma join_isSIN_inl_inr [Finite V₁] [Finite V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) (h₁ : ∀ a, 0 < X₁.eps a) (h₂ : ∀ b, 0 < X₂.eps b)
    (a : V₁) (b : V₂) :
    (X₁.join X₂).IsSIN (Sum.inl a) (Sum.inr b) := by
  have h' : (X₁.join X₂).graph.Adj (Sum.inl a) (Sum.inr b) := join_adj_inl_inr a b
  have h1' := (X₁.join_etaStar_inl_inr_iff X₂ h').mpr
    ⟨h₂ b, X₁.incidentMinEta_pos_of_eps_pos (h₁ a)⟩
  have h2' := (X₁.join_etaStar_inr_inl_iff X₂ h'.symm).mpr
    ⟨h₁ a, X₂.incidentMinEta_pos_of_eps_pos (h₂ b)⟩
  exact ⟨h', h1', h2', hS _ h1', hS _ h2'⟩

lemma isSIDS_join_map_inl [Finite V₁] [Finite V₂] [Nonempty V₁]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) (h₁ : ∀ a, 0 < X₁.eps a) (h₂ : ∀ b, 0 < X₂.eps b)
    {D₁ : Finset V₁} (hD₁ : X₁.IsSIDS (D₁ : Set V₁)) :
    (X₁.join X₂).IsSIDS ((D₁.map Function.Embedding.inl : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂)) := by
  rw [isSIDS_iff]
  intro x hx
  simp only [Finset.coe_map, Function.Embedding.inl_apply, Set.mem_image, Finset.mem_coe,
    not_exists, not_and] at hx ⊢
  cases x with
  | inl u =>
    obtain ⟨v, hv, hsin⟩ := (X₁.isSIDS_iff (D₁ : Set V₁)).mp hD₁ u fun hmem ↦ hx u hmem rfl
    exact ⟨Sum.inl v, ⟨v, hv, rfl⟩, (join_isSIN_inl_inl_iff hS u v).mpr hsin⟩
  | inr b =>
    obtain ⟨a, ha⟩ := isSIDS_nonempty hD₁
    exact ⟨Sum.inl a, ⟨a, ha, rfl⟩, (join_isSIN_inl_inr hS h₁ h₂ a b).symm⟩

lemma isSIDS_join_map_inr [Finite V₁] [Finite V₂] [Nonempty V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) (h₁ : ∀ a, 0 < X₁.eps a) (h₂ : ∀ b, 0 < X₂.eps b)
    {D₂ : Finset V₂} (hD₂ : X₂.IsSIDS (D₂ : Set V₂)) :
    (X₁.join X₂).IsSIDS ((D₂.map Function.Embedding.inr : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂)) := by
  rw [isSIDS_iff]
  intro x hx
  simp only [Finset.coe_map, Function.Embedding.inr_apply, Set.mem_image, Finset.mem_coe,
    not_exists, not_and] at hx ⊢
  cases x with
  | inl a =>
    obtain ⟨b, hb⟩ := isSIDS_nonempty hD₂
    exact ⟨Sum.inr b, ⟨b, hb, rfl⟩, join_isSIN_inl_inr hS h₁ h₂ a b⟩
  | inr u =>
    obtain ⟨v, hv, hsin⟩ := (X₂.isSIDS_iff (D₂ : Set V₂)).mp hD₂ u fun hmem ↦ hx u hmem rfl
    exact ⟨Sum.inr v, ⟨v, hv, rfl⟩, (join_isSIN_inr_inr_iff hS u v).mpr hsin⟩

/-- Two-vertex cross set `{Sum.inl a, Sum.inr b}` in `V₁ ⊕ V₂`, defined without requiring
`DecidableEq` instances on `V₁` or `V₂`. -/
def joinCrossPair (a : V₁) (b : V₂) : Finset (V₁ ⊕ V₂) :=
  Finset.cons (Sum.inl a) {Sum.inr b} (by simp)

@[simp]
lemma mem_joinCrossPair {a : V₁} {b : V₂} {x : V₁ ⊕ V₂} :
    x ∈ joinCrossPair a b ↔ x = Sum.inl a ∨ x = Sum.inr b := by
  simp [joinCrossPair]

@[simp]
lemma coe_joinCrossPair (a : V₁) (b : V₂) :
    (joinCrossPair a b : Set (V₁ ⊕ V₂)) = {Sum.inl a, Sum.inr b} := by
  ext x; simp

@[simp]
lemma card_joinCrossPair (a : V₁) (b : V₂) : (joinCrossPair a b).card = 2 := by
  simp [joinCrossPair]

lemma joinCrossPair_eq_pair [DecidableEq V₁] [DecidableEq V₂] (a : V₁) (b : V₂) :
    joinCrossPair a b = {Sum.inl a, Sum.inr b} := by
  ext x; simp

lemma isSIDS_join_pair [Finite V₁] [Finite V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) (h₁ : ∀ a, 0 < X₁.eps a) (h₂ : ∀ b, 0 < X₂.eps b)
    (a : V₁) (b : V₂) :
    (X₁.join X₂).IsSIDS (joinCrossPair a b : Set (V₁ ⊕ V₂)) := by
  rw [isSIDS_iff]
  intro x _
  cases x with
  | inl u => exact ⟨Sum.inr b, by simp, join_isSIN_inl_inr hS h₁ h₂ u b⟩
  | inr v => exact ⟨Sum.inl a, by simp, (join_isSIN_inl_inr hS h₁ h₂ a v).symm⟩

/-- Valid upper bound for strong incidence domination in a strong join: for any strong incidence
dominating sets `D₁` of `X₁` and `D₂` of `X₂` and any `a : V₁`, `b : V₂`, `(X₁.join X₂).sidn` is
at most the minimum of the join weights of `inl '' D₁`, `inr '' D₂`, and `joinCrossPair a b`. -/
theorem join_sidn_le_min_sidsWeight
    [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) (h₁ : ∀ a, 0 < X₁.eps a) (h₂ : ∀ b, 0 < X₂.eps b)
    {D₁ : Finset V₁} {D₂ : Finset V₂}
    (hD₁ : X₁.IsSIDS (D₁ : Set V₁)) (hD₂ : X₂.IsSIDS (D₂ : Set V₂)) (a : V₁) (b : V₂) :
    (X₁.join X₂).sidn ≤
      min ((X₁.join X₂).sidsWeight (D₁.map Function.Embedding.inl))
        (min ((X₁.join X₂).sidsWeight (D₂.map Function.Embedding.inr))
          ((X₁.join X₂).sidsWeight (joinCrossPair a b))) :=
  le_min ((X₁.join X₂).sidn_le_sidsWeight (isSIDS_join_map_inl hS h₁ h₂ hD₁))
    (le_min ((X₁.join X₂).sidn_le_sidsWeight (isSIDS_join_map_inr hS h₁ h₂ hD₂))
      ((X₁.join X₂).sidn_le_sidsWeight (isSIDS_join_pair hS h₁ h₂ a b)))

/-- Valid upper bound for strong incidence domination in the join of two fuzzy incidence graphs
whose incident positive-support pairs at each vertex have equal weight. -/
theorem join_sidn_le_of_forall_incident_eta_eq
    [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hη₁ : ∀ x (d₁ d₂ : X₁.graph.Dart),
      d₁ ∈ X₁.etaStar → d₂ ∈ X₁.etaStar → d₁.fst = x → d₂.fst = x → X₁.eta d₁ = X₁.eta d₂)
    (hη₂ : ∀ y (d₁ d₂ : X₂.graph.Dart),
      d₁ ∈ X₂.etaStar → d₂ ∈ X₂.etaStar → d₁.fst = y → d₂.fst = y → X₂.eta d₁ = X₂.eta d₂)
    (h₁ : ∀ a, 0 < X₁.eps a) (h₂ : ∀ b, 0 < X₂.eps b)
    {D₁ : Finset V₁} {D₂ : Finset V₂}
    (hD₁ : X₁.IsSIDS (D₁ : Set V₁)) (hD₂ : X₂.IsSIDS (D₂ : Set V₂)) (a : V₁) (b : V₂) :
    (X₁.join X₂).sidn ≤
      min ((X₁.join X₂).sidsWeight (D₁.map Function.Embedding.inl))
        (min ((X₁.join X₂).sidsWeight (D₂.map Function.Embedding.inr))
          ((X₁.join X₂).sidsWeight (joinCrossPair a b))) :=
  join_sidn_le_min_sidsWeight (isSFIG_join_of_forall_incident_eta_eq hη₁ hη₂) h₁ h₂ hD₁ hD₂ a b

private lemma exists_subset_of_isSIDS_join
    [Finite V₁] [Finite V₂] {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) {D : Finset (V₁ ⊕ V₂)}
    (hD : (X₁.join X₂).IsSIDS (D : Set (V₁ ⊕ V₂))) :
    (∃ D₁ : Finset V₁, X₁.IsSIDS (D₁ : Set V₁) ∧ D₁.map Function.Embedding.inl ⊆ D) ∨
      (∃ D₂ : Finset V₂, X₂.IsSIDS (D₂ : Set V₂) ∧ D₂.map Function.Embedding.inr ⊆ D) ∨
      (∃ a : V₁, ∃ b : V₂, joinCrossPair a b ⊆ D) := by
  classical
  let _ := Fintype.ofFinite V₁
  let _ := Fintype.ofFinite V₂
  by_cases ha : ∃ a : V₁, Sum.inl a ∈ D
  · by_cases hb : ∃ b : V₂, Sum.inr b ∈ D
    · obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      refine Or.inr (Or.inr ⟨a, b, fun x hx ↦ ?_⟩)
      rw [mem_joinCrossPair] at hx
      rcases hx with rfl | rfl <;> assumption
    · push Not at hb
      refine Or.inl ⟨Finset.univ.filter fun u : V₁ ↦ Sum.inl u ∈ D, ?_, ?_⟩
      · rw [isSIDS_iff]
        intro u hu
        have huD : (Sum.inl u : V₁ ⊕ V₂) ∉ D := by simpa [Finset.mem_filter] using hu
        obtain ⟨y, hyD, hsin⟩ := ((X₁.join X₂).isSIDS_iff (D : Set (V₁ ⊕ V₂))).mp hD (.inl u) huD
        cases y with
        | inl v =>
          exact ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            Finset.mem_coe.mp hyD⟩), (join_isSIN_inl_inl_iff hS u v).mp hsin⟩
        | inr b => exact False.elim (hb b hyD)
      · intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.inl_apply] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        exact hu
  · push Not at ha
    refine Or.inr (Or.inl ⟨Finset.univ.filter fun v : V₂ ↦ Sum.inr v ∈ D, ?_, ?_⟩)
    · rw [isSIDS_iff]
      intro u hu
      have huD : (Sum.inr u : V₁ ⊕ V₂) ∉ D := by simpa [Finset.mem_filter] using hu
      obtain ⟨y, hyD, hsin⟩ := ((X₁.join X₂).isSIDS_iff (D : Set (V₁ ⊕ V₂))).mp hD (.inr u) huD
      cases y with
      | inl a => exact False.elim (ha a hyD)
      | inr v =>
        exact ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          Finset.mem_coe.mp hyD⟩), (join_isSIN_inr_inr_iff hS u v).mp hsin⟩
    · intro x hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.inr_apply] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact hv

/-- Exact characterization of the strong incidence domination number of a strong join on nonempty
finite vertex types with positive vertex memberships. -/
theorem join_sidn_eq
    [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) (h₁ : ∀ a, 0 < X₁.eps a) (h₂ : ∀ b, 0 < X₂.eps b) :
    (X₁.join X₂).sidn =
      min
        (sInf {w | ∃ D₁ : Finset V₁, X₁.IsSIDS (D₁ : Set V₁) ∧
          w = (X₁.join X₂).sidsWeight (D₁.map Function.Embedding.inl)})
        (min
          (sInf {w | ∃ D₂ : Finset V₂, X₂.IsSIDS (D₂ : Set V₂) ∧
            w = (X₁.join X₂).sidsWeight (D₂.map Function.Embedding.inr)})
          (sInf {w | ∃ a : V₁, ∃ b : V₂,
            w = (X₁.join X₂).sidsWeight (joinCrossPair a b)})) := by
  let _ := Fintype.ofFinite V₁
  let _ := Fintype.ofFinite V₂
  let S₁ : Set ℝ := {w | ∃ D₁ : Finset V₁, X₁.IsSIDS (D₁ : Set V₁) ∧
    w = (X₁.join X₂).sidsWeight (D₁.map Function.Embedding.inl)}
  let S₂ : Set ℝ := {w | ∃ D₂ : Finset V₂, X₂.IsSIDS (D₂ : Set V₂) ∧
    w = (X₁.join X₂).sidsWeight (D₂.map Function.Embedding.inr)}
  let S₃ : Set ℝ := {w | ∃ a : V₁, ∃ b : V₂,
    w = (X₁.join X₂).sidsWeight (joinCrossPair a b)}
  have hS₁_ne : S₁.Nonempty := ⟨_, Finset.univ, by simp, rfl⟩
  have hS₂_ne : S₂.Nonempty := ⟨_, Finset.univ, by simp, rfl⟩
  obtain ⟨a₀⟩ := ‹Nonempty V₁›
  obtain ⟨b₀⟩ := ‹Nonempty V₂›
  have hS₃_ne : S₃.Nonempty := ⟨_, a₀, b₀, rfl⟩
  have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ ⟨_, _, hw⟩ ↦ hw ▸ (X₁.join X₂).sidsWeight_nonneg _⟩
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ ⟨_, _, hw⟩ ↦ hw ▸ (X₁.join X₂).sidsWeight_nonneg _⟩
  have hS₃_bdd : BddBelow S₃ := ⟨0, fun _ ⟨_, _, hw⟩ ↦ hw ▸ (X₁.join X₂).sidsWeight_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_min (le_csInf hS₁_ne ?_) (le_min (le_csInf hS₂_ne ?_) (le_csInf hS₃_ne ?_))
    · rintro _ ⟨D₁, hD₁, rfl⟩
      exact (X₁.join X₂).sidn_le_sidsWeight (isSIDS_join_map_inl hS h₁ h₂ hD₁)
    · rintro _ ⟨D₂, hD₂, rfl⟩
      exact (X₁.join X₂).sidn_le_sidsWeight (isSIDS_join_map_inr hS h₁ h₂ hD₂)
    · rintro _ ⟨a, b, rfl⟩
      exact (X₁.join X₂).sidn_le_sidsWeight (isSIDS_join_pair hS h₁ h₂ a b)
  · obtain ⟨D, hD, hDw⟩ := (X₁.join X₂).exists_isSIDS_sidsWeight_eq_sidn
    rw [← hDw]
    rcases exists_subset_of_isSIDS_join hS hD with
      ⟨D₁, hD₁, hsub⟩ | ⟨D₂, hD₂, hsub⟩ | ⟨a, b, hsub⟩
    · exact min_le_of_left_le
        ((csInf_le hS₁_bdd ⟨D₁, hD₁, rfl⟩).trans ((X₁.join X₂).sidsWeight_mono hsub))
    · exact min_le_of_right_le (min_le_of_left_le
        ((csInf_le hS₂_bdd ⟨D₂, hD₂, rfl⟩).trans ((X₁.join X₂).sidsWeight_mono hsub)))
    · exact min_le_of_right_le (min_le_of_right_le
        ((csInf_le hS₃_bdd ⟨a, b, rfl⟩).trans ((X₁.join X₂).sidsWeight_mono hsub)))

/-- Repaired cardinality identity for strong joins: the minimum cardinality of an `SIDS` in
`X₁.join X₂` equals `min X₁.minSIDSCard (min X₂.minSIDSCard 2)`. -/
theorem join_minSIDSCard_eq [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {X₁ : FuzzyIncidenceGraph V₁} {X₂ : FuzzyIncidenceGraph V₂}
    (hS : (X₁.join X₂).IsSFIG) (h₁ : ∀ a, 0 < X₁.eps a) (h₂ : ∀ b, 0 < X₂.eps b) :
    (X₁.join X₂).minSIDSCard = min X₁.minSIDSCard (min X₂.minSIDSCard 2) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨D₁, hD₁, hc₁⟩ := X₁.exists_isSIDS_card_eq_minSIDSCard
    obtain ⟨D₂, hD₂, hc₂⟩ := X₂.exists_isSIDS_card_eq_minSIDSCard
    obtain ⟨a⟩ := ‹Nonempty V₁›
    obtain ⟨b⟩ := ‹Nonempty V₂›
    refine le_min ?_ (le_min ?_ ?_)
    · rw [← hc₁, ← Finset.card_map Function.Embedding.inl]
      exact (X₁.join X₂).minSIDSCard_le_card_of_isSIDS (isSIDS_join_map_inl hS h₁ h₂ hD₁)
    · rw [← hc₂, ← Finset.card_map Function.Embedding.inr]
      exact (X₁.join X₂).minSIDSCard_le_card_of_isSIDS (isSIDS_join_map_inr hS h₁ h₂ hD₂)
    · rw [← card_joinCrossPair a b]
      exact (X₁.join X₂).minSIDSCard_le_card_of_isSIDS (isSIDS_join_pair hS h₁ h₂ a b)
  · obtain ⟨D, hD, hc⟩ := (X₁.join X₂).exists_isSIDS_card_eq_minSIDSCard
    rw [← hc]
    rcases exists_subset_of_isSIDS_join hS hD with
      ⟨D₁, hD₁, hsub⟩ | ⟨D₂, hD₂, hsub⟩ | ⟨a, b, hsub⟩
    · refine min_le_of_left_le ((X₁.minSIDSCard_le_card_of_isSIDS hD₁).trans ?_)
      rw [← Finset.card_map Function.Embedding.inl]
      exact Finset.card_le_card hsub
    · refine min_le_of_right_le (min_le_of_left_le
        ((X₂.minSIDSCard_le_card_of_isSIDS hD₂).trans ?_))
      rw [← Finset.card_map Function.Embedding.inr]
      exact Finset.card_le_card hsub
    · refine min_le_of_right_le (min_le_of_right_le ?_)
      rw [← card_joinCrossPair a b]
      exact Finset.card_le_card hsub

end JoinDominationBounds

/-! ### 2. Errata and Hypothesis-Necessity Counterexamples -/

section JoinDominationCounterexamples

private def errataPath3Rho (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) ∨ e = s(1, 2) then 0.8 else 0

private def errataPath3Eta (d : (pathGraph 3).Dart) : ℝ :=
  if d.fst = 1 then 0.8 else 0.12

/-- Three-vertex path SFIG (`0 - 1 - 2`) with vertex weights `1`, edge weights `0.8`, and
incident pair weights `0.12` at endpoints `0, 2` and `0.8` at center `1`. Here `{1}` is an `SIDS`
of cardinality `1` and weight `0.8`, while `{0, 2}` is the unique minimum-weight `SIDS` (`0.24`).
-/
def errataPath3 : FuzzyIncidenceGraph (Fin 3) where
  graph := pathGraph 3
  pairMem := Set.univ
  eps := fun _ ↦ 1
  rho := errataPath3Rho
  eta := errataPath3Eta
  eps_nonneg _ := by norm_num
  eps_le_one _ := le_rfl
  rho_nonneg e := by dsimp [errataPath3Rho]; split_ifs <;> norm_num
  rho_eq_zero_of_notMem e he := by
    induction e with | h a b =>
    have h := (pathGraph_three_adj_iff a b).not.mp he
    simp only [not_or] at h; dsimp [errataPath3Rho]; simp [h.1, h.2]
  rho_le u v := by fin_cases u <;> fin_cases v <;> dsimp [errataPath3Rho] <;> simp <;> norm_num
  eta_nonneg d := by dsimp [errataPath3Eta]; split_ifs <;> norm_num
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> first
      | exact absurd h (by decide)
      | (dsimp [errataPath3Eta, errataPath3Rho, Dart.edge]; simp; norm_num)

private lemma pathGraph_four_adj_iff (a b : Fin 4) :
    (pathGraph 4).Adj a b ↔ s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) := by
  fin_cases a <;> fin_cases b <;> decide

private def errataPath4Rho (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) then 0.15 else 0

/-- Four-vertex path SFIG (`0 - 1 - 2 - 3`) with uniform `0.15` weights on vertices, edges, and
all directed pairs. Every `SIDS` of `errataPath4` has cardinality at least `2` and weight at least
`0.30`. -/
def errataPath4 : FuzzyIncidenceGraph (Fin 4) where
  graph := pathGraph 4
  pairMem := Set.univ
  eps := fun _ ↦ 0.15
  rho := errataPath4Rho
  eta := fun _ ↦ 0.15
  eps_nonneg _ := by norm_num
  eps_le_one _ := by norm_num
  rho_nonneg e := by dsimp [errataPath4Rho]; split_ifs <;> norm_num
  rho_eq_zero_of_notMem e he := by
    induction e with | h a b =>
    have h := (pathGraph_four_adj_iff a b).not.mp he
    simp only [not_or] at h; dsimp [errataPath4Rho]; simp [h.1, h.2.1, h.2.2]
  rho_le u v := by fin_cases u <;> fin_cases v <;> dsimp [errataPath4Rho] <;> simp <;> norm_num
  eta_nonneg _ := by norm_num
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> first
      | exact absurd h (by decide)
      | (dsimp [errataPath4Rho, Dart.edge]; simp)

private lemma errataPath3_eta_eq {u v : Fin 3} (h : errataPath3.graph.Adj u v) :
    errataPath3.eta ⟨(u, v), h⟩ = errataPath3Eta ⟨(u, v), h⟩ := rfl

private lemma errataPath4_eta_eq (d : errataPath4.graph.Dart) : errataPath4.eta d = 0.15 := rfl

private lemma errataPath3_incident_eq :
    ∀ x (d₁ d₂ : errataPath3.graph.Dart),
      d₁ ∈ errataPath3.etaStar → d₂ ∈ errataPath3.etaStar →
      d₁.fst = x → d₂.fst = x → errataPath3.eta d₁ = errataPath3.eta d₂ := by
  rintro x ⟨⟨_, _⟩, h₁⟩ ⟨⟨_, _⟩, h₂⟩ _ _ hfst₁ hfst₂
  dsimp at hfst₁ hfst₂; subst hfst₁; subst hfst₂
  rw [errataPath3_eta_eq h₁, errataPath3_eta_eq h₂]; rfl

private lemma errataPath4_incident_eq :
    ∀ y (d₁ d₂ : errataPath4.graph.Dart),
      d₁ ∈ errataPath4.etaStar → d₂ ∈ errataPath4.etaStar →
      d₁.fst = y → d₂.fst = y → errataPath4.eta d₁ = errataPath4.eta d₂ := by
  intro _ _ _ _ _ _ _; rw [errataPath4_eta_eq, errataPath4_eta_eq]

private lemma errataPath3_join_isSFIG : (errataPath3.join errataPath4).IsSFIG :=
  isSFIG_join_of_forall_incident_eta_eq errataPath3_incident_eq errataPath4_incident_eq

private lemma errataPath3_eps_pos (a : Fin 3) : 0 < errataPath3.eps a := by
  change (0 : ℝ) < 1; norm_num

private lemma errataPath4_eps_pos (b : Fin 4) : 0 < errataPath4.eps b := by
  change (0 : ℝ) < 0.15; norm_num

private lemma errataPath3_incidentMinEta (a : Fin 3) :
    errataPath3.incidentMinEta a = if a = 1 then 0.8 else 0.12 := by
  have hadj : ∃ v : Fin 3, (pathGraph 3).Adj a v := by
    fin_cases a <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
  obtain ⟨v, hav⟩ := hadj
  have hav' : errataPath3.graph.Adj a v := hav
  have hs : (⟨(a, v), hav'⟩ : errataPath3.graph.Dart) ∈ errataPath3.etaStar := by
    rw [errataPath3.mem_etaStar, errataPath3_eta_eq hav']
    dsimp [errataPath3Eta]; split_ifs <;> norm_num
  rw [errataPath3.incidentMinEta_eq_eta_of_forall_eq hs rfl (errataPath3_incident_eq a),
    errataPath3_eta_eq hav']
  rfl

private lemma errataPath4_incidentMinEta (b : Fin 4) : errataPath4.incidentMinEta b = 0.15 := by
  have hadj : ∃ v : Fin 4, (pathGraph 4).Adj b v := by
    fin_cases b <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩ | exact ⟨2, by decide⟩
  obtain ⟨v, hbv⟩ := hadj
  have hbv' : errataPath4.graph.Adj b v := hbv
  have hs : (⟨(b, v), hbv'⟩ : errataPath4.graph.Dart) ∈ errataPath4.etaStar := by
    rw [errataPath4.mem_etaStar, errataPath4_eta_eq]; norm_num
  rw [errataPath4.incidentMinEta_eq_eta_of_forall_eq hs rfl (errataPath4_incident_eq b),
    errataPath4_eta_eq]

private lemma errataPath3_isSIN_iff (u v : Fin 3) :
    errataPath3.IsSIN u v ↔ (pathGraph 3).Adj u v := by
  have hS : errataPath3.IsSFIG := isSFIG_fst_of_join errataPath3_join_isSFIG
  refine ⟨fun ⟨h, _⟩ ↦ h, fun huv ↦ ?_⟩
  have huv' : errataPath3.graph.Adj u v := huv
  have h1 : (⟨(u, v), huv'⟩ : errataPath3.graph.Dart) ∈ errataPath3.etaStar := by
    rw [errataPath3.mem_etaStar, errataPath3_eta_eq huv']
    dsimp [errataPath3Eta]; split_ifs <;> norm_num
  have h2 : (⟨(v, u), huv'.symm⟩ : errataPath3.graph.Dart) ∈ errataPath3.etaStar := by
    rw [errataPath3.mem_etaStar, errataPath3_eta_eq huv'.symm]
    dsimp [errataPath3Eta]; split_ifs <;> norm_num
  exact ⟨huv', h1, h2, hS _ h1, hS _ h2⟩

private lemma errataPath3_vertexStrongWeight (a : Fin 3) :
    errataPath3.vertexStrongWeight a = if a = 1 then 0.8 else 0.12 := by
  have hadj : ∃ v : Fin 3, (pathGraph 3).Adj a v := by
    fin_cases a <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
  obtain ⟨v, hav⟩ := hadj
  have hsin : errataPath3.IsSIN a v := (errataPath3_isSIN_iff a v).mpr hav
  have hne : (errataPath3.strongNeighborSet a).Nonempty :=
    ⟨v, (errataPath3.mem_strongNeighborSet a v).mpr hsin⟩
  refine le_antisymm
    ((errataPath3.vertexStrongWeight_le_eta_of_isSIN hsin hav).trans_eq
      (errataPath3_eta_eq hav)) ?_
  rw [errataPath3.le_vertexStrongWeight_iff hne]
  intro y _ hy
  rw [errataPath3_eta_eq hy]
  exact le_rfl

private lemma errataPath4_vertexStrongWeight (b : Fin 4) :
    errataPath4.vertexStrongWeight b = 0.15 := by
  have hS : errataPath4.IsSFIG := isSFIG_snd_of_join errataPath3_join_isSFIG
  have hadj : ∃ y : Fin 4, (pathGraph 4).Adj b y := by
    fin_cases b <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩ | exact ⟨2, by decide⟩
  obtain ⟨y, hby⟩ := hadj
  have hby' : errataPath4.graph.Adj b y := hby
  have h1 : (⟨(b, y), hby'⟩ : errataPath4.graph.Dart) ∈ errataPath4.etaStar := by
    rw [errataPath4.mem_etaStar, errataPath4_eta_eq]; norm_num
  have h2 : (⟨(y, b), hby'.symm⟩ : errataPath4.graph.Dart) ∈ errataPath4.etaStar := by
    rw [errataPath4.mem_etaStar, errataPath4_eta_eq]; norm_num
  have hsin : errataPath4.IsSIN b y := ⟨hby', h1, h2, hS _ h1, hS _ h2⟩
  have hne : (errataPath4.strongNeighborSet b).Nonempty :=
    ⟨y, (errataPath4.mem_strongNeighborSet b y).mpr hsin⟩
  refine le_antisymm
    ((errataPath4.vertexStrongWeight_le_eta_of_isSIN hsin hby').trans_eq
      (errataPath4_eta_eq ⟨(b, y), hby'⟩)) ?_
  rw [errataPath4.le_vertexStrongWeight_iff hne]
  intro z _ hz; rw [errataPath4_eta_eq]

private lemma errataJoin_vertexStrongWeight_inl (a : Fin 3) :
    (errataPath3.join errataPath4).vertexStrongWeight (Sum.inl a) =
      if a = 1 then 0.15 else 0.12 := by
  have hsin0 : (errataPath3.join errataPath4).IsSIN (Sum.inl a) (Sum.inr 0) :=
    join_isSIN_inl_inr errataPath3_join_isSFIG errataPath3_eps_pos errataPath4_eps_pos a 0
  have hne : ((errataPath3.join errataPath4).strongNeighborSet (Sum.inl a)).Nonempty :=
    ⟨Sum.inr 0, ((errataPath3.join errataPath4).mem_strongNeighborSet _ _).mpr hsin0⟩
  have hcross_val : ∀ (u : Fin 3) (b : Fin 4)
      (hub : (errataPath3.join errataPath4).graph.Adj (Sum.inl u) (Sum.inr b)),
      (errataPath3.join errataPath4).eta ⟨(Sum.inl u, Sum.inr b), hub⟩ =
        if u = 1 then 0.15 else 0.12 := by
    intro u b hub
    rw [join_eta_inl_inr_eq_min, errataPath3_incidentMinEta,
      show errataPath4.eps b = 0.15 from rfl]
    fin_cases u <;> norm_num
  refine le_antisymm
    (((errataPath3.join errataPath4).vertexStrongWeight_le_eta_of_isSIN hsin0
      (join_adj_inl_inr a 0)).trans_eq (hcross_val a 0 (join_adj_inl_inr a 0))) ?_
  rw [(errataPath3.join errataPath4).le_vertexStrongWeight_iff hne]
  intro y _ hy
  cases y with
  | inl a' =>
    rw [join_eta_inl_inl, errataPath3_eta_eq]; dsimp [errataPath3Eta]
    fin_cases a <;> norm_num
  | inr b => rw [hcross_val a b hy]

private lemma errataJoin_vertexStrongWeight_inr (b : Fin 4) :
    (errataPath3.join errataPath4).vertexStrongWeight (Sum.inr b) = 0.15 := by
  have hsin0 : (errataPath3.join errataPath4).IsSIN (Sum.inr b) (Sum.inl 0) :=
    (join_isSIN_inl_inr errataPath3_join_isSFIG errataPath3_eps_pos errataPath4_eps_pos 0 b).symm
  have hne : ((errataPath3.join errataPath4).strongNeighborSet (Sum.inr b)).Nonempty :=
    ⟨Sum.inl 0, ((errataPath3.join errataPath4).mem_strongNeighborSet _ _).mpr hsin0⟩
  have hcross_val : ∀ (a : Fin 3)
      (hy : (errataPath3.join errataPath4).graph.Adj (Sum.inr b) (Sum.inl a)),
      (errataPath3.join errataPath4).eta ⟨(Sum.inr b, Sum.inl a), hy⟩ = 0.15 := by
    intro a hy
    rw [join_eta_inr_inl_eq_min, errataPath4_incidentMinEta,
      show errataPath3.eps a = 1 from rfl]
    norm_num
  refine le_antisymm
    (((errataPath3.join errataPath4).vertexStrongWeight_le_eta_of_isSIN hsin0
      (join_adj_inr_inl b 0)).trans_eq (hcross_val 0 (join_adj_inr_inl b 0))) ?_
  rw [(errataPath3.join errataPath4).le_vertexStrongWeight_iff hne]
  intro y _ hy
  cases y with
  | inl a => rw [hcross_val a hy]
  | inr b' => rw [join_eta_inr_inr, errataPath4_eta_eq]

private lemma errataPath3_isSIDS_iff (D : Finset (Fin 3)) :
    errataPath3.IsSIDS (D : Set (Fin 3)) ↔ (1 ∈ D ∨ (0 ∈ D ∧ 2 ∈ D)) := by
  rw [errataPath3.isSIDS_iff]
  simp only [Finset.mem_coe, errataPath3_isSIN_iff]
  constructor
  · intro hD
    by_cases h1 : (1 : Fin 3) ∈ D
    · exact Or.inl h1
    · refine Or.inr ⟨?_, ?_⟩
      · by_contra h0
        obtain ⟨v, hvD, h0v⟩ := hD 0 h0
        have hv1 : v = 1 := by fin_cases v <;> first | rfl | exact absurd h0v (by decide)
        exact h1 (hv1 ▸ hvD)
      · by_contra h2
        obtain ⟨v, hvD, h2v⟩ := hD 2 h2
        have hv1 : v = 1 := by fin_cases v <;> first | rfl | exact absurd h2v (by decide)
        exact h1 (hv1 ▸ hvD)
  · rintro (h1 | ⟨h0, h2⟩) u hu
    · fin_cases u
      · exact ⟨1, h1, by decide⟩
      · exact absurd h1 hu
      · exact ⟨1, h1, by decide⟩
    · fin_cases u
      · exact absurd h0 hu
      · exact ⟨0, h0, by decide⟩
      · exact absurd h2 hu

private lemma errataPath3_minWeightSIDS_eq (D₁ : Finset (Fin 3))
    (hD₁ : errataPath3.IsMinWeightSIDS D₁) : D₁ = {0, 2} := by
  have h02 : errataPath3.IsSIDS (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
    (errataPath3_isSIDS_iff {0, 2}).mpr (Or.inr ⟨by simp, by simp⟩)
  have hw02 : errataPath3.sidsWeight {0, 2} = 0.24 := by
    rw [sidsWeight_def, Finset.sum_pair (by decide), errataPath3_vertexStrongWeight,
      errataPath3_vertexStrongWeight]; norm_num
  have hle : errataPath3.sidsWeight D₁ ≤ 0.24 :=
    hD₁.2.trans_le ((errataPath3.sidn_le_sidsWeight h02).trans_eq hw02)
  rcases (errataPath3_isSIDS_iff D₁).mp hD₁.1 with h1 | ⟨h0, h2⟩
  · have hw1 : (0.8 : ℝ) ≤ errataPath3.sidsWeight D₁ := by
      have hs1 : errataPath3.sidsWeight {1} = 0.8 := by
        rw [sidsWeight_singleton, errataPath3_vertexStrongWeight]; norm_num
      exact hs1 ▸ errataPath3.sidsWeight_mono (Finset.singleton_subset_iff.mpr h1)
    linarith
  · by_contra hne
    have h1 : (1 : Fin 3) ∈ D₁ := by
      by_contra h1not; apply hne; ext x; fin_cases x <;> simp [h0, h1not, h2]
    have hsub3 : ({0, 1, 2} : Finset (Fin 3)) ⊆ D₁ := fun x _ ↦ by fin_cases x <;> assumption
    have hw3 : (1.04 : ℝ) ≤ errataPath3.sidsWeight D₁ := by
      have hw : errataPath3.sidsWeight {0, 1, 2} = 1.04 := by
        rw [sidsWeight_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
          errataPath3_vertexStrongWeight, errataPath3_vertexStrongWeight,
          errataPath3_vertexStrongWeight]; norm_num
      exact hw ▸ errataPath3.sidsWeight_mono hsub3
    linarith

private lemma errataPath4_isSIDS_card_ge_two {D₂ : Finset (Fin 4)}
    (hD₂ : errataPath4.IsSIDS (D₂ : Set (Fin 4))) : 2 ≤ D₂.card := by
  by_contra hlt
  rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : D₂.card ≤ 1) with ⟨v, hv⟩
  have hdom : ∀ u : Fin 4, u ≠ v → (pathGraph 4).Adj u v := by
    intro u huv
    have hu : u ∉ D₂ := fun hm ↦ huv (Finset.mem_singleton.mp (hv hm))
    obtain ⟨w, hwD, hsin, _⟩ := (errataPath4.isSIDS_iff (D₂ : Set (Fin 4))).mp hD₂ u hu
    exact (Finset.mem_singleton.mp (hv hwD)) ▸ hsin
  fin_cases v
  · exact absurd (hdom 2 (by decide)) (by decide)
  · exact absurd (hdom 3 (by decide)) (by decide)
  · exact absurd (hdom 0 (by decide)) (by decide)
  · exact absurd (hdom 0 (by decide)) (by decide)

private lemma errataPath4_sidsWeight_ge {D₂ : Finset (Fin 4)}
    (hD₂ : errataPath4.IsSIDS (D₂ : Set (Fin 4))) : 0.3 ≤ errataPath4.sidsWeight D₂ := by
  have hsum : errataPath4.sidsWeight D₂ = (D₂.card : ℝ) * 0.15 := by
    rw [sidsWeight_def, Finset.sum_congr rfl fun x _ ↦ errataPath4_vertexStrongWeight x,
      Finset.sum_const, nsmul_eq_mul]
  have hc : (2 : ℝ) ≤ D₂.card := Nat.cast_le.mpr (errataPath4_isSIDS_card_ge_two hD₂)
  linarith

private lemma errataJoin_isSIDS_singleton_inl1 :
    (errataPath3.join errataPath4).IsSIDS
      (({Sum.inl 1} : Finset (Fin 3 ⊕ Fin 4)) : Set (Fin 3 ⊕ Fin 4)) := by
  have hS := errataPath3_join_isSFIG
  rw [isSIDS_iff]
  intro x hx
  refine ⟨Sum.inl 1, by simp, ?_⟩
  cases x with
  | inl a =>
    fin_cases a
    · exact (join_isSIN_inl_inl_iff hS 0 1).mpr ((errataPath3_isSIN_iff 0 1).mpr (by decide))
    · simp at hx
    · exact (join_isSIN_inl_inl_iff hS 2 1).mpr ((errataPath3_isSIN_iff 2 1).mpr (by decide))
  | inr b =>
    exact (join_isSIN_inl_inr hS errataPath3_eps_pos errataPath4_eps_pos 1 b).symm

private lemma errataJoin_sidn_eq_point15 : (errataPath3.join errataPath4).sidn = 0.15 := by
  have hw1 : (errataPath3.join errataPath4).sidsWeight {Sum.inl 1} = 0.15 := by
    rw [sidsWeight_singleton, errataJoin_vertexStrongWeight_inl]; norm_num
  refine le_antisymm (hw1 ▸ (errataPath3.join errataPath4).sidn_le_sidsWeight
    errataJoin_isSIDS_singleton_inl1) ?_
  obtain ⟨D, hD, hDw⟩ := (errataPath3.join errataPath4).exists_isSIDS_sidsWeight_eq_sidn
  rw [← hDw]
  rcases exists_subset_of_isSIDS_join errataPath3_join_isSFIG hD with
    ⟨D₁, hD₁, hsub⟩ | ⟨D₂, hD₂, hsub⟩ | ⟨a, b, hsub⟩
  · rcases (errataPath3_isSIDS_iff D₁).mp hD₁ with h1 | ⟨h0, h2⟩
    · have hsub1 : ({Sum.inl 1} : Finset (Fin 3 ⊕ Fin 4)) ⊆ D₁.map Function.Embedding.inl :=
        Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨1, h1, rfl⟩)
      exact (hw1 ▸ (errataPath3.join errataPath4).sidsWeight_mono hsub1).trans
        ((errataPath3.join errataPath4).sidsWeight_mono hsub)
    · have h02 : ({Sum.inl 0, Sum.inl 2} : Finset (Fin 3 ⊕ Fin 4)) ⊆
          D₁.map Function.Embedding.inl := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_map.mpr ⟨0, h0, rfl⟩
        · exact Finset.mem_map.mpr ⟨2, h2, rfl⟩
      have hw02 : (errataPath3.join errataPath4).sidsWeight {Sum.inl 0, Sum.inl 2} = 0.24 := by
        rw [sidsWeight_def, Finset.sum_pair (by simp), errataJoin_vertexStrongWeight_inl,
          errataJoin_vertexStrongWeight_inl]; norm_num
      exact ((by norm_num : (0.15 : ℝ) ≤ 0.24).trans
        (hw02 ▸ (errataPath3.join errataPath4).sidsWeight_mono h02)).trans
        ((errataPath3.join errataPath4).sidsWeight_mono hsub)
  · have hsum : (errataPath3.join errataPath4).sidsWeight (D₂.map Function.Embedding.inr) =
        (D₂.card : ℝ) * 0.15 := by
      rw [sidsWeight_def, Finset.sum_map]
      simp_rw [Function.Embedding.inr_apply, errataJoin_vertexStrongWeight_inr,
        Finset.sum_const, nsmul_eq_mul]
    have hc : (2 : ℝ) ≤ D₂.card := Nat.cast_le.mpr (errataPath4_isSIDS_card_ge_two hD₂)
    have hw : (0.15 : ℝ) ≤
        (errataPath3.join errataPath4).sidsWeight (D₂.map Function.Embedding.inr) := by linarith
    exact hw.trans ((errataPath3.join errataPath4).sidsWeight_mono hsub)
  · rw [joinCrossPair_eq_pair] at hsub
    have hwab :
        (0.15 : ℝ) ≤ (errataPath3.join errataPath4).sidsWeight {Sum.inl a, Sum.inr b} := by
      rw [sidsWeight_def, Finset.sum_pair (by simp), errataJoin_vertexStrongWeight_inl,
        errataJoin_vertexStrongWeight_inr]
      split_ifs <;> norm_num
    exact hwab.trans ((errataPath3.join errataPath4).sidsWeight_mono hsub)

/-- Explicit counterexample refuting literal equality between the strong incidence domination
number of a strong join (even under equal incident weights at every vertex) and the minimum over
minimum-weight `SIDS`s `D₁`, `D₂` and cross-pairs `{inl a, inr b}`: `(errataPath3.join
errataPath4).sidn = 0.15`, strictly below both the factor-weight minimum and the join-weight
minimum over minimum-weight `SIDS`s `D₁, D₂` and all `a, b`. -/
theorem thm13_cor15_counterexample :
    (errataPath3.join errataPath4).IsSFIG ∧
      (∀ x (d₁ d₂ : errataPath3.graph.Dart),
        d₁ ∈ errataPath3.etaStar → d₂ ∈ errataPath3.etaStar →
        d₁.fst = x → d₂.fst = x → errataPath3.eta d₁ = errataPath3.eta d₂) ∧
      (∀ y (d₁ d₂ : errataPath4.graph.Dart),
        d₁ ∈ errataPath4.etaStar → d₂ ∈ errataPath4.etaStar →
        d₁.fst = y → d₂.fst = y → errataPath4.eta d₁ = errataPath4.eta d₂) ∧
      ∀ {D₁ : Finset (Fin 3)} {D₂ : Finset (Fin 4)},
        errataPath3.IsMinWeightSIDS D₁ → errataPath4.IsMinWeightSIDS D₂ →
        ∀ (a : Fin 3) (b : Fin 4),
          (errataPath3.join errataPath4).sidn <
            min (errataPath3.sidsWeight D₁)
              (min (errataPath4.sidsWeight D₂)
                ((errataPath3.join errataPath4).sidsWeight {Sum.inl a, Sum.inr b})) ∧
          (errataPath3.join errataPath4).sidn <
            min ((errataPath3.join errataPath4).sidsWeight (D₁.map Function.Embedding.inl))
              (min ((errataPath3.join errataPath4).sidsWeight (D₂.map Function.Embedding.inr))
                ((errataPath3.join errataPath4).sidsWeight {Sum.inl a, Sum.inr b})) := by
  refine ⟨errataPath3_join_isSFIG, errataPath3_incident_eq, errataPath4_incident_eq, ?_⟩
  intro D₁ D₂ hD₁ hD₂ a b
  have hD₁_eq : D₁ = {0, 2} := errataPath3_minWeightSIDS_eq D₁ hD₁
  have hw₁ : errataPath3.sidsWeight D₁ = 0.24 := by
    rw [hD₁_eq, sidsWeight_def, Finset.sum_pair (by decide), errataPath3_vertexStrongWeight,
      errataPath3_vertexStrongWeight]; norm_num
  have hw₁_join :
      (errataPath3.join errataPath4).sidsWeight (D₁.map Function.Embedding.inl) = 0.24 := by
    rw [hD₁_eq, Finset.map_insert, Finset.map_singleton, sidsWeight_def,
      Finset.sum_pair (by simp), Function.Embedding.inl_apply, Function.Embedding.inl_apply,
      errataJoin_vertexStrongWeight_inl, errataJoin_vertexStrongWeight_inl]; norm_num
  have hw₂ : 0.3 ≤ errataPath4.sidsWeight D₂ := errataPath4_sidsWeight_ge hD₂.1
  have hw₂_join :
      0.3 ≤ (errataPath3.join errataPath4).sidsWeight (D₂.map Function.Embedding.inr) := by
    have hsum : (errataPath3.join errataPath4).sidsWeight (D₂.map Function.Embedding.inr) =
        (D₂.card : ℝ) * 0.15 := by
      rw [sidsWeight_def, Finset.sum_map]
      simp_rw [Function.Embedding.inr_apply, errataJoin_vertexStrongWeight_inr,
        Finset.sum_const, nsmul_eq_mul]
    have hc : (2 : ℝ) ≤ D₂.card := Nat.cast_le.mpr (errataPath4_isSIDS_card_ge_two hD₂.1)
    linarith
  have hw_ab : 0.27 ≤ (errataPath3.join errataPath4).sidsWeight {Sum.inl a, Sum.inr b} := by
    rw [sidsWeight_def, Finset.sum_pair (by simp), errataJoin_vertexStrongWeight_inl,
      errataJoin_vertexStrongWeight_inr]
    split_ifs <;> norm_num
  rw [errataJoin_sidn_eq_point15]
  exact ⟨lt_min (by rw [hw₁]; norm_num) (lt_min (by linarith) (by linarith)),
    lt_min (by rw [hw₁_join]; norm_num) (lt_min (by linarith) (by linarith))⟩

/-- Explicit counterexample refuting the minimum-weight `SIDS` cardinality formula for strong
joins: `{Sum.inl 1}` is a minimum-weight `SIDS` of `errataPath3.join errataPath4` of cardinality
`1`, whereas every minimum-weight `SIDS` of `errataPath3` or `errataPath4` has cardinality at
least `2`, so `({Sum.inl 1}).card = 1 ≠ min D₁.card (min D₂.card 2) = 2`. -/
theorem cor14_minWeight_counterexample :
    (errataPath3.join errataPath4).IsSFIG ∧
      (errataPath3.join errataPath4).IsMinWeightSIDS {Sum.inl 1} ∧
      ∀ {D₁ : Finset (Fin 3)} {D₂ : Finset (Fin 4)},
        errataPath3.IsMinWeightSIDS D₁ → errataPath4.IsMinWeightSIDS D₂ →
        ({Sum.inl 1} : Finset (Fin 3 ⊕ Fin 4)).card ≠ min D₁.card (min D₂.card 2) := by
  refine ⟨errataPath3_join_isSFIG, ⟨errataJoin_isSIDS_singleton_inl1, ?_⟩, ?_⟩
  · rw [sidsWeight_singleton, errataJoin_vertexStrongWeight_inl, errataJoin_sidn_eq_point15]
    norm_num
  · intro D₁ D₂ hD₁ hD₂
    have hc₁ : D₁.card = 2 := by rw [errataPath3_minWeightSIDS_eq D₁ hD₁]; decide
    have hc₂ : 2 ≤ D₂.card := errataPath4_isSIDS_card_ge_two hD₂.1
    rw [Finset.card_singleton, hc₁]
    omega

/-- Non-trivial counterexample showing that positive vertex memberships `0 < X₁.eps a` and
`0 < X₂.eps b` are necessary for cross-pairs `{Sum.inl a, Sum.inr b}` to dominate a strong join:
on `Fin 3 ⊕ Fin 3` with non-trivial active-edge path-graph factors (`¬ IsTrivialFIG`), when
`X₁.eps 2 = 0` while `0 < X₁.eps 0`, `0 < X₁.eps 1`, and `∀ b, 0 < X₂.eps b`, `{Sum.inl 0,
Sum.inr 0}` fails to be a strong incidence dominating set of `X₁.join X₂` even though
`(X₁.join X₂).IsSFIG`. -/
theorem join_eps_zero_pair_not_isSIDS :
    ∃ (X₁ X₂ : FuzzyIncidenceGraph (Fin 3)),
      ¬ X₁.IsTrivialFIG ∧ ¬ X₂.IsTrivialFIG ∧
      X₁.etaStar.Nonempty ∧ X₂.etaStar.Nonempty ∧
      (X₁.join X₂).IsSFIG ∧ X₁.eps 2 = 0 ∧ 0 < X₁.eps 0 ∧ 0 < X₁.eps 1 ∧
      (∀ b, 0 < X₂.eps b) ∧
      ¬ (X₁.join X₂).IsSIDS
        (({Sum.inl 0, Sum.inr 0} : Finset (Fin 3 ⊕ Fin 3)) : Set (Fin 3 ⊕ Fin 3)) := by
  let X₁ : FuzzyIncidenceGraph (Fin 3) :=
    mkPath3FIG ![1, 1, 0]
      (fun e ↦ if e = s(0, 1) then 1 else 0)
      (fun d ↦ if d.edge = s(0, 1) then 1 else 0)
      (fun v ↦ by fin_cases v <;> norm_num)
      (fun v ↦ by fin_cases v <;> norm_num)
      (fun _ ↦ by split_ifs <;> norm_num)
      (fun a b he ↦ by
        rcases not_or.mp ((pathGraph_three_adj_iff a b).not.mp he) with ⟨h1, _⟩
        simp [h1])
      (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp)
      (fun _ ↦ by split_ifs <;> norm_num)
      (fun ⟨⟨u, v⟩, h⟩ ↦ by
        fin_cases u <;> fin_cases v <;>
          first | exact absurd h (by decide) | (dsimp [Dart.edge]; simp))
  have hη₁ : ∀ x (d₁ d₂ : X₁.graph.Dart),
      d₁ ∈ X₁.etaStar → d₂ ∈ X₁.etaStar → d₁.fst = x → d₂.fst = x → X₁.eta d₁ = X₁.eta d₂ := by
    intro _ d₁ d₂ hd₁ hd₂ _ _
    rw [X₁.mem_etaStar] at hd₁ hd₂
    change (0 : ℝ) < (if d₁.edge = s(0, 1) then 1 else 0) at hd₁
    change (0 : ℝ) < (if d₂.edge = s(0, 1) then 1 else 0) at hd₂
    have he₁ : d₁.edge = s(0, 1) := by by_contra h; simp [h] at hd₁
    have he₂ : d₂.edge = s(0, 1) := by by_contra h; simp [h] at hd₂
    change (if d₁.edge = s(0, 1) then (1 : ℝ) else 0) = if d₂.edge = s(0, 1) then 1 else 0
    simp [he₁, he₂]
  have hη₂ : ∀ y (d₁ d₂ : exam12Right.graph.Dart),
      d₁ ∈ exam12Right.etaStar → d₂ ∈ exam12Right.etaStar →
      d₁.fst = y → d₂.fst = y → exam12Right.eta d₁ = exam12Right.eta d₂ :=
    fun _ _ _ _ _ _ _ ↦ rfl
  have hS : (X₁.join exam12Right).IsSFIG := isSFIG_join_of_forall_incident_eta_eq hη₁ hη₂
  have hnt₁ : ¬ X₁.IsTrivialFIG := by
    rw [X₁.isTrivialFIG_iff, Set.ncard_eq_one]
    rintro ⟨a, ha⟩
    have h0 : (0 : Fin 3) ∈ X₁.epsStar := by rw [X₁.mem_epsStar]; change (0 : ℝ) < 1; norm_num
    have h1 : (1 : Fin 3) ∈ X₁.epsStar := by rw [X₁.mem_epsStar]; change (0 : ℝ) < 1; norm_num
    rw [ha, Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hnt₂ : ¬ exam12Right.IsTrivialFIG := by
    rw [exam12Right.isTrivialFIG_iff, Set.ncard_eq_one]
    rintro ⟨a, ha⟩
    have h0 : (0 : Fin 3) ∈ exam12Right.epsStar := by
      rw [exam12Right.mem_epsStar]; change (0 : ℝ) < 0.1; norm_num
    have h1 : (1 : Fin 3) ∈ exam12Right.epsStar := by
      rw [exam12Right.mem_epsStar]; change (0 : ℝ) < 0.1; norm_num
    rw [ha, Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hne₁ : X₁.etaStar.Nonempty :=
    ⟨⟨(0, 1), pathGraph_adj.mpr (Or.inl rfl)⟩,
      (X₁.mem_etaStar _).mpr (by change (0 : ℝ) < 1; norm_num)⟩
  have hne₂ : exam12Right.etaStar.Nonempty :=
    ⟨⟨(0, 1), pathGraph_adj.mpr (Or.inl rfl)⟩,
      (exam12Right.mem_etaStar _).mpr (by change (0 : ℝ) < 0.1; norm_num)⟩
  refine ⟨X₁, exam12Right, hnt₁, hnt₂, hne₁, hne₂, hS, rfl, zero_lt_one, zero_lt_one,
    fun _ ↦ by change (0 : ℝ) < 0.1; norm_num, fun hdom ↦ ?_⟩
  have hmem : (Sum.inl 2 : Fin 3 ⊕ Fin 3) ∉
      (({Sum.inl 0, Sum.inr 0} : Finset (Fin 3 ⊕ Fin 3)) : Set (Fin 3 ⊕ Fin 3)) := by decide
  obtain ⟨y, _, _, hstar, _, _, _⟩ :=
    ((X₁.join exam12Right).isSIDS_iff _).mp hdom (Sum.inl 2) hmem
  have hpos := (X₁.join exam12Right).eps_pos_of_eta_pos
    (((X₁.join exam12Right).mem_etaStar _).mp hstar)
  exact lt_irrefl (0 : ℝ) hpos

end JoinDominationCounterexamples

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
