module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Clark, Felipe Thomaz, Andrew
   Stephen, "On the Effect of Data Dimensionality on Eigenvector Centrality", arXiv:2201.12034,
   https://arxiv.org/abs/2201.12034. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12034.BowtieConstruction
public import Papers.arxiv_2201_12034.GeneralizedBowtie

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement-Discrepancy Witnesses for the Generalized Bowtie Section

Formalizes compiling counterexamples for the two statement discrepancies in Section
 of Clark, Thomaz, and Stephen, *"On the Effect of Data Dimensionality on
Eigenvector Centrality"* (`arXiv:2201.12034v1`), under standard Lean axioms.

## Main declarations

- `LiteralBowtieVert`, `literalBowtie`, `literalBowtie_def`, `literalBowtie_vertexSet`,
  `mem_edgeSet_literalBowtie_iff`, `literalBowtie_isUniform`, `literalBowtie_isConnected`:
  the literal-union `t`-pleated bowtie `3`-graph having `t` left pleats instead of `t + 1`.
- `erratum_literalBowtie_eight`: proof that `(literalBowtie 8).umbralIndex 3 ≠ 1` and
  `(literalBowtie 8).shadowPrincipalVec .center <
    (literalBowtie 8).shadowPrincipalVec (.rightHub 0)`.
- `erratum_shadowBound_wrong_expr`: proof that `(bowtie 8).shadowPrincipalVec` has unique rank-1
  vertex `.center`, yet `(2 * lam - lam ^ 2) / (lam + 1) < 0 < 8` at
  `lam = (bowtie 8).shadowSpectralRadius`.

## Source correspondence

Documents statement discrepancies in Section  of
`main.tex` (`arXiv:2201.12034v1`):
- Displayed definition of `B_t` (main.tex line 301): `erratum_literalBowtie_eight`.
- Rational threshold in  (main.tex line 374):
  `erratum_shadowBound_wrong_expr`.

## Formalization Notes

1. In the display defining `B_t`, the left-wing union `\bigcup_{i=1}^t [c, \ell_1, \ell_{i+1}]`
   already contains `[c, \ell_1, \ell_2]`, yielding `t` left pleats instead of the `t + 1` left
   pleats `\ell_2, \dots, \ell_{t+2}` used in the eigenequations (`erratum_literalBowtie_eight`).
2. In the statement of , the rational threshold is printed as
   `(2\lambda - \lambda^2)/(\lambda + 1)` rather than `(\lambda^2 - 2\lambda)/(\lambda + 2)` as
   derived in its proof (`erratum_shadowBound_wrong_expr`).
-/

@[expose] public section

open scoped Finset Matrix Hypergraph

namespace Papers.arxiv_2201_12034

section BowtieErrata

/-- Vertex type of the literal-union `t`-pleated bowtie `3`-graph, having `t` left pleats
`ℓ₂, …, ℓ_{t+1}` alongside center `c`, right hubs `r₁, r₂`, `t` right pleats `r₃, …, r_{t+2}`,
and left hub `ℓ₁`. -/
inductive LiteralBowtieVert (t : ℕ) : Type
  | center
  | rightHub : Fin 2 → LiteralBowtieVert t
  | rightPleat : Fin t → LiteralBowtieVert t
  | leftHub
  | leftPleat : Fin t → LiteralBowtieVert t
  deriving DecidableEq, Fintype

instance instNontrivialLiteralBowtieVert (t : ℕ) : Nontrivial (LiteralBowtieVert t) :=
  ⟨⟨.center, .leftHub, fun h ↦ by cases h⟩⟩

/-- The literal-union `t`-pleated bowtie `3`-graph, where the union over `i : Fin t` of
`{c, ℓ₁, ℓ_{i+1}}` already contains `{c, ℓ₁, ℓ₂}` and thus produces `t` left triangles rather
than `t + 1`. -/
def literalBowtie (t : ℕ) : Hypergraph (LiteralBowtieVert t) where
  vertexSet := Set.univ
  edgeSet :=
    {e | e = {.center, .rightHub 0, .rightHub 1} ∨
      (∃ h : 0 < t, e = {.center, .leftHub, .leftPleat ⟨0, h⟩}) ∨
      (∃ i : Fin t, e = {.center, .leftHub, .leftPleat i}) ∨
      (∃ i : Fin t, e = {.rightHub 0, .rightHub 1, .rightPleat i})}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma literalBowtie_def (t : ℕ) :
    literalBowtie t =
      { vertexSet := Set.univ
        edgeSet :=
          {e | e = {.center, .rightHub 0, .rightHub 1} ∨
            (∃ h : 0 < t, e = {.center, .leftHub, .leftPleat ⟨0, h⟩}) ∨
            (∃ i : Fin t, e = {.center, .leftHub, .leftPleat i}) ∨
            (∃ i : Fin t, e = {.rightHub 0, .rightHub 1, .rightPleat i})}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem literalBowtie_vertexSet (t : ℕ) : (literalBowtie t).vertexSet = Set.univ := rfl

@[simp, grind =] theorem mem_edgeSet_literalBowtie_iff (t : ℕ)
    (e : Set (LiteralBowtieVert t)) :
    e ∈ (literalBowtie t).edgeSet ↔
      e = {.center, .rightHub 0, .rightHub 1} ∨
      (∃ i : Fin t, e = {.rightHub 0, .rightHub 1, .rightPleat i}) ∨
      (∃ i : Fin t, e = {.center, .leftHub, .leftPleat i}) := by
  change (e = {.center, .rightHub 0, .rightHub 1} ∨
    (∃ h : 0 < t, e = {.center, .leftHub, .leftPleat ⟨0, h⟩}) ∨
    (∃ i : Fin t, e = {.center, .leftHub, .leftPleat i}) ∨
    (∃ i : Fin t, e = {.rightHub 0, .rightHub 1, .rightPleat i})) ↔ _
  constructor
  · rintro (h | ⟨ht, h⟩ | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨⟨0, ht⟩, h⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))

/-- Every literal-union `t`-pleated bowtie `literalBowtie t` is `3`-uniform. -/
theorem literalBowtie_isUniform (t : ℕ) : (literalBowtie t).IsUniform 3 := by
  intro e he; rw [mem_edgeSet_literalBowtie_iff] at he
  rcases he with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ncard_triple_eq_three (by simp) (by simp)
      (fun h ↦ Fin.zero_ne_one (LiteralBowtieVert.rightHub.inj h))
  · exact ncard_triple_eq_three (fun h ↦ Fin.zero_ne_one (LiteralBowtieVert.rightHub.inj h))
      (by simp) (by simp)
  · exact ncard_triple_eq_three (by simp) (by simp) (by simp)

/-- For `1 ≤ t`, `literalBowtie t` is connected. -/
theorem literalBowtie_isConnected {t : ℕ} (ht : 1 ≤ t) : (literalBowtie t).IsConnected := by
  rw [Hypergraph.isConnected_iff_exists_walk]
  refine ⟨Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
  have hto : ∀ w : LiteralBowtieVert t, Nonempty ((literalBowtie t).Walk w .center) := fun w ↦ by
    cases w with
    | center =>
      exact ⟨Hypergraph.Walk.nil (Set.mem_univ (LiteralBowtieVert.center : LiteralBowtieVert t))⟩
    | rightHub k =>
      rcases k with ⟨_ | _ | k, hk⟩
      · exact ⟨Hypergraph.Walk.single (H := literalBowtie t)
          ({.center, .rightHub 0, .rightHub 1} : Set (LiteralBowtieVert t))
          (Or.inl rfl) (by simp) (by simp) (by simp)⟩
      · exact ⟨Hypergraph.Walk.single (H := literalBowtie t)
          ({.center, .rightHub 0, .rightHub 1} : Set (LiteralBowtieVert t))
          (Or.inl rfl) (by simp) (by simp) (by simp)⟩
      · omega
    | rightPleat i =>
      exact ⟨Hypergraph.Walk.cons (v := .rightHub 0)
        ({.rightHub 0, .rightHub 1, .rightPleat i} : Set (LiteralBowtieVert t))
        ((mem_edgeSet_literalBowtie_iff t _).mpr (Or.inr (Or.inl ⟨i, rfl⟩)))
        (by simp) (by simp) (by simp)
        (Hypergraph.Walk.single (H := literalBowtie t)
          ({.center, .rightHub 0, .rightHub 1} : Set (LiteralBowtieVert t))
          (Or.inl rfl) (by simp) (by simp) (by simp))⟩
    | leftHub =>
      exact ⟨Hypergraph.Walk.single (H := literalBowtie t)
        ({.center, .leftHub, .leftPleat ⟨0, ht⟩} : Set (LiteralBowtieVert t))
        ((mem_edgeSet_literalBowtie_iff t _).mpr (Or.inr (Or.inr ⟨⟨0, ht⟩, rfl⟩)))
        (by simp) (by simp) (by simp)⟩
    | leftPleat i =>
      exact ⟨Hypergraph.Walk.single (H := literalBowtie t)
        ({.center, .leftHub, .leftPleat i} : Set (LiteralBowtieVert t))
        ((mem_edgeSet_literalBowtie_iff t _).mpr (Or.inr (Or.inr ⟨i, rfl⟩)))
        (by simp) (by simp) (by simp)⟩
  obtain ⟨wu⟩ := hto u; obtain ⟨wv⟩ := hto v; exact ⟨wu.append wv.reverse⟩

private abbrev litBowtieVertEquiv (t : ℕ) :
    LiteralBowtieVert t ≃ Unit ⊕ Fin 2 ⊕ Fin t ⊕ Unit ⊕ Fin t where
  toFun
    | .center => Sum.inl () | .rightHub k => Sum.inr (Sum.inl k)
    | .rightPleat i => Sum.inr (Sum.inr (Sum.inl i))
    | .leftHub => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .leftPleat i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
  invFun
    | Sum.inl () => .center | Sum.inr (Sum.inl k) => .rightHub k
    | Sum.inr (Sum.inr (Sum.inl i)) => .rightPleat i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .leftHub
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .leftPleat i
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | k | i | ⟨⟩ | i <;> rfl

private lemma litBowtie_sum_vertices (t : ℕ) (f : LiteralBowtieVert t → ℝ) :
    ∑ v : LiteralBowtieVert t, f v =
      f .center + (f (.rightHub 0) + f (.rightHub 1)) +
        (∑ i : Fin t, f (.rightPleat i)) + f .leftHub +
        (∑ i : Fin t, f (.leftPleat i)) := by
  rw [Fintype.sum_equiv (litBowtieVertEquiv t) f (fun s ↦ f ((litBowtieVertEquiv t).symm s))
    (fun x ↦ congrArg f ((litBowtieVertEquiv t).symm_apply_apply x).symm)]
  dsimp only [Equiv.symm]
  simp only [Equiv.coe_fn_mk, Fintype.sum_sum_type, Fintype.sum_subsingleton _ (), Fin.sum_univ_two]
  ring

private def litCenterEdge (t : ℕ) : Finset (LiteralBowtieVert t) :=
  {.center, .rightHub 0, .rightHub 1}
private def litRightEdge (t : ℕ) (i : Fin t) : Finset (LiteralBowtieVert t) :=
  {.rightHub 0, .rightHub 1, .rightPleat i}
private def litLeftEdge (t : ℕ) (i : Fin t) : Finset (LiteralBowtieVert t) :=
  {.center, .leftHub, .leftPleat i}

private lemma litBowtie_sum_edgeFinset (t : ℕ) (f : Finset (LiteralBowtieVert t) → ℝ) :
    ∑ e ∈ (literalBowtie t).edgeFinset, f e =
      f (litCenterEdge t) + (∑ i : Fin t, f (litRightEdge t i)) +
        (∑ i : Fin t, f (litLeftEdge t i)) :=
  sum_triple_edgeFinset (literalBowtie t) (litCenterEdge t) (litRightEdge t) (litLeftEdge t)
    (fun e ↦ by simp only [mem_edgeSet_literalBowtie_iff, litCenterEdge, litRightEdge,
      litLeftEdge, Finset.coe_insert, Finset.coe_singleton])
    (fun i₁ i₂ h ↦ by simpa [litRightEdge] using
      (h ▸ by simp [litRightEdge] : LiteralBowtieVert.rightPleat i₁ ∈ litRightEdge t i₂))
    (fun i₁ i₂ h ↦ by simpa [litLeftEdge] using
      (h ▸ by simp [litLeftEdge] : LiteralBowtieVert.leftPleat i₁ ∈ litLeftEdge t i₂))
    (fun i j h ↦ by simpa [litRightEdge] using
      (h ▸ by simp [litLeftEdge] :
        (LiteralBowtieVert.leftHub : LiteralBowtieVert t) ∈ litRightEdge t i))
    (fun i h ↦ by simpa [litRightEdge] using
      (h.symm ▸ by simp [litCenterEdge] :
        (LiteralBowtieVert.center : LiteralBowtieVert t) ∈ litRightEdge t i))
    (fun j h ↦ by simpa [litCenterEdge] using
      (h ▸ by simp [litLeftEdge] :
        (LiteralBowtieVert.leftHub : LiteralBowtieVert t) ∈ litCenterEdge t)) f

private lemma litBowtie_inc_center_eq (t : ℕ) (g : Finset (LiteralBowtieVert t) → ℝ) :
    ∑ e ∈ (literalBowtie t).incEdgeFinset .center, g e =
      g (litCenterEdge t) + ∑ i : Fin t, g (litLeftEdge t i) := by
  simpa using sum_inc_of_mem_iff (literalBowtie t) _ _ _ (litBowtie_sum_edgeFinset t)
    (c₀ := True) (by simp [litCenterEdge])
    (cR := fun _ ↦ False) (fun i ↦ by simp [litRightEdge])
    (cL := fun _ ↦ True) (fun i ↦ by simp [litLeftEdge]) g

private lemma litBowtie_inc_rightHub_eq (t : ℕ) (k : Fin 2)
    (g : Finset (LiteralBowtieVert t) → ℝ) :
    ∑ e ∈ (literalBowtie t).incEdgeFinset (.rightHub k), g e =
      g (litCenterEdge t) + ∑ i : Fin t, g (litRightEdge t i) := by
  simpa using sum_inc_of_mem_iff (literalBowtie t) _ _ _ (litBowtie_sum_edgeFinset t)
    (c₀ := True) (by fin_cases k <;> simp [litCenterEdge])
    (cR := fun _ ↦ True) (fun i ↦ by fin_cases k <;> simp [litRightEdge])
    (cL := fun _ ↦ False) (fun i ↦ by simp [litLeftEdge]) g

private lemma litBowtie_inc_rightPleat_eq (t : ℕ) (i₀ : Fin t)
    (g : Finset (LiteralBowtieVert t) → ℝ) :
    ∑ e ∈ (literalBowtie t).incEdgeFinset (.rightPleat i₀), g e = g (litRightEdge t i₀) := by
  simpa using sum_inc_of_mem_iff (literalBowtie t) _ _ _ (litBowtie_sum_edgeFinset t)
    (c₀ := False) (by simp [litCenterEdge])
    (cR := fun i ↦ i = i₀) (fun i ↦ by simp [litRightEdge, eq_comm])
    (cL := fun _ ↦ False) (fun i ↦ by simp [litLeftEdge]) g

private lemma litBowtie_inc_leftHub_eq (t : ℕ) (g : Finset (LiteralBowtieVert t) → ℝ) :
    ∑ e ∈ (literalBowtie t).incEdgeFinset .leftHub, g e = ∑ i : Fin t, g (litLeftEdge t i) := by
  simpa using sum_inc_of_mem_iff (literalBowtie t) _ _ _ (litBowtie_sum_edgeFinset t)
    (c₀ := False) (by simp [litCenterEdge])
    (cR := fun _ ↦ False) (fun i ↦ by simp [litRightEdge])
    (cL := fun _ ↦ True) (fun i ↦ by simp [litLeftEdge]) g

private lemma litBowtie_inc_leftPleat_eq (t : ℕ) (i₀ : Fin t)
    (g : Finset (LiteralBowtieVert t) → ℝ) :
    ∑ e ∈ (literalBowtie t).incEdgeFinset (.leftPleat i₀), g e = g (litLeftEdge t i₀) := by
  simpa using sum_inc_of_mem_iff (literalBowtie t) _ _ _ (litBowtie_sum_edgeFinset t)
    (c₀ := False) (by simp [litCenterEdge])
    (cR := fun _ ↦ False) (fun i ↦ by simp [litRightEdge])
    (cL := fun i ↦ i = i₀) (fun i ↦ by simp [litLeftEdge, eq_comm]) g

private lemma litBowtie_rightHub_swap_and_shadow {t : ℕ} (ht : 1 ≤ t) :
    (literalBowtie t).principalEigenvec 3 (.rightHub 0) =
      (literalBowtie t).principalEigenvec 3 (.rightHub 1) ∧
    (literalBowtie t).shadowPrincipalVec (.rightHub 0) =
      (literalBowtie t).shadowPrincipalVec (.rightHub 1) := by
  refine eigenvec_eq_of_swap (literalBowtie t) rfl
    (literalBowtie_isUniform t) (literalBowtie_isConnected ht)
    (.rightHub 0) (.rightHub 1) fun e he ↦ ?_
  rw [mem_edgeSet_literalBowtie_iff] at he ⊢
  rcases he with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl (by simp [Equiv.swap_apply_of_ne_of_ne, Set.pair_comm])
  · exact Or.inr (Or.inl ⟨i, by simp [Equiv.swap_apply_of_ne_of_ne, Set.insert_comm]⟩)
  · exact Or.inr (Or.inr ⟨i, by simp [Equiv.swap_apply_of_ne_of_ne]⟩)

private lemma litBowtie_rightPleat_swap_and_shadow {t : ℕ} (ht : 1 ≤ t) (i₁ i₂ : Fin t) :
    (literalBowtie t).principalEigenvec 3 (.rightPleat i₁) =
      (literalBowtie t).principalEigenvec 3 (.rightPleat i₂) ∧
    (literalBowtie t).shadowPrincipalVec (.rightPleat i₁) =
      (literalBowtie t).shadowPrincipalVec (.rightPleat i₂) := by
  refine eigenvec_eq_of_swap (literalBowtie t) rfl
    (literalBowtie_isUniform t) (literalBowtie_isConnected ht)
    (.rightPleat i₁) (.rightPleat i₂) fun e he ↦ ?_
  rw [mem_edgeSet_literalBowtie_iff] at he ⊢
  rcases he with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl (by simp [Equiv.swap_apply_of_ne_of_ne])
  · refine Or.inr (Or.inl ?_)
    rcases eq_or_ne i i₁ with rfl | hi1; · exact ⟨i₂, by simp [Equiv.swap_apply_of_ne_of_ne]⟩
    rcases eq_or_ne i i₂ with rfl | hi2; · exact ⟨i₁, by simp [Equiv.swap_apply_of_ne_of_ne]⟩
    exact ⟨i, by simp [Equiv.swap_apply_of_ne_of_ne, hi1, hi2]⟩
  · exact Or.inr (Or.inr ⟨j, by simp [Equiv.swap_apply_of_ne_of_ne]⟩)

private lemma litBowtie_leftPleat_swap_and_shadow {t : ℕ} (ht : 1 ≤ t) (i₁ i₂ : Fin t) :
    (literalBowtie t).principalEigenvec 3 (.leftPleat i₁) =
      (literalBowtie t).principalEigenvec 3 (.leftPleat i₂) ∧
    (literalBowtie t).shadowPrincipalVec (.leftPleat i₁) =
      (literalBowtie t).shadowPrincipalVec (.leftPleat i₂) := by
  refine eigenvec_eq_of_swap (literalBowtie t) rfl
    (literalBowtie_isUniform t) (literalBowtie_isConnected ht)
    (.leftPleat i₁) (.leftPleat i₂) fun e he ↦ ?_
  rw [mem_edgeSet_literalBowtie_iff] at he ⊢
  rcases he with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl (by simp [Equiv.swap_apply_of_ne_of_ne])
  · exact Or.inr (Or.inl ⟨i, by simp [Equiv.swap_apply_of_ne_of_ne]⟩)
  · refine Or.inr (Or.inr ?_)
    rcases eq_or_ne j i₁ with rfl | hj1; · exact ⟨i₂, by simp [Equiv.swap_apply_of_ne_of_ne]⟩
    rcases eq_or_ne j i₂ with rfl | hj2; · exact ⟨i₁, by simp [Equiv.swap_apply_of_ne_of_ne]⟩
    exact ⟨j, by simp [Equiv.swap_apply_of_ne_of_ne, hj1, hj2]⟩

private def litBowtieEightHyperTest : LiteralBowtieVert 8 → ℝ
  | .center => 13 | .rightHub _ => 13 | .rightPleat _ => 6 | .leftHub => 12 | .leftPleat _ => 6

private lemma litBowtieEight_spectralRadius_lower :
    (53391 / 11775 : ℝ) ≤ (literalBowtie 8).spectralRadius 3 := by
  have hnn : ∀ u : LiteralBowtieVert 8, 0 ≤ litBowtieEightHyperTest u :=
    fun u ↦ by cases u <;> norm_num [litBowtieEightHyperTest]
  have hsum : ∑ u : LiteralBowtieVert 8, litBowtieEightHyperTest u ^ 3 = 11775 := by
    rw [litBowtie_sum_vertices]
    simp only [litBowtieEightHyperTest, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hedge : 3 * ∑ e ∈ (literalBowtie 8).edgeFinset, ∏ v ∈ e, litBowtieEightHyperTest v =
      53391 := by
    rw [litBowtie_sum_edgeFinset]
    have hc : ∏ v ∈ litCenterEdge 8, litBowtieEightHyperTest v = 13 * 13 * 13 := by
      rw [litCenterEdge, prod_triple _ (by simp) (by simp)
        (fun h ↦ Fin.zero_ne_one (LiteralBowtieVert.rightHub.inj h))]; rfl
    have hR : ∀ i : Fin 8, ∏ v ∈ litRightEdge 8 i, litBowtieEightHyperTest v = 13 * 13 * 6 :=
      fun i ↦ by rw [litRightEdge, prod_triple _
        (fun h ↦ Fin.zero_ne_one (LiteralBowtieVert.rightHub.inj h)) (by simp) (by simp)]; rfl
    have hL : ∀ i : Fin 8, ∏ v ∈ litLeftEdge 8 i, litBowtieEightHyperTest v = 13 * 12 * 6 :=
      fun i ↦ by rw [litLeftEdge, prod_triple _ (by simp) (by simp) (by simp)]; rfl
    rw [hc]; simp_rw [hR, hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hle := le_spectralRadius_three_of_nonneg (literalBowtie_isUniform 8)
    litBowtieEightHyperTest hnn 11775 (by norm_num) hsum
  rwa [hedge] at hle

private def litBowtieEightShadowTest : LiteralBowtieVert 8 → ℝ
  | .center => 18 | .rightHub _ => 28 | .rightPleat _ => 5 | .leftHub => 15 | .leftPleat _ => 3

private lemma litBowtieEight_shadowSpectralRadius_upper :
    (literalBowtie 8).shadowSpectralRadius ≤ 56 / 5 := by
  have hConn := literalBowtie_isConnected (by omega : 1 ≤ 8)
  refine shadowSpectralRadius_le_of_mulVec_le (literalBowtie 8) rfl hConn litBowtieEightShadowTest
    (fun u ↦ by cases u <;> norm_num [litBowtieEightShadowTest]) (56 / 5) fun u ↦ ?_
  have h01 : (LiteralBowtieVert.rightHub 0 : LiteralBowtieVert 8) ≠ .rightHub 1 :=
    fun h ↦ Fin.zero_ne_one (LiteralBowtieVert.rightHub.inj h)
  have hdec : (fun a b : LiteralBowtieVert 8 ↦ Classical.propDecidable (a = b)) =
      instDecidableEqLiteralBowtieVert := Subsingleton.elim _ _
  rw [(literalBowtie 8).cooccurrenceMatrix_mulVec_apply]
  rw [hdec]
  cases u with
  | center =>
    rw [litBowtie_inc_center_eq, litCenterEdge, sum_erase_fst (by simp) (by simp) h01]
    have hL : ∀ i : Fin 8,
        (∑ v ∈ (litLeftEdge 8 i).erase .center, litBowtieEightShadowTest v) = 18 := fun i ↦ by
      rw [litLeftEdge, sum_erase_fst (by simp) (by simp) (by simp)]
      norm_num [litBowtieEightShadowTest]
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num [litBowtieEightShadowTest]
  | rightHub k =>
    rw [litBowtie_inc_rightHub_eq]
    rcases k with ⟨_ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
      rw [hk0, litCenterEdge, sum_erase_snd (by simp) h01 (by simp)]
      have hR : ∀ i : Fin 8,
          (∑ v ∈ (litRightEdge 8 i).erase (.rightHub 0),
            litBowtieEightShadowTest v) = 33 := fun i ↦ by
        rw [litRightEdge, sum_erase_fst h01 (by simp) (by simp)]
        norm_num [litBowtieEightShadowTest]
      simp only [hR, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num [litBowtieEightShadowTest]
    · have hk1 : (⟨0 + 1, hk⟩ : Fin 2) = 1 := rfl
      rw [hk1, litCenterEdge, sum_erase_thd (by simp) h01 (by simp)]
      have hR : ∀ i : Fin 8,
          (∑ v ∈ (litRightEdge 8 i).erase (.rightHub 1),
            litBowtieEightShadowTest v) = 33 := fun i ↦ by
        rw [litRightEdge, sum_erase_snd h01 (by simp) (by simp)]
        norm_num [litBowtieEightShadowTest]
      simp only [hR, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num [litBowtieEightShadowTest]
    · omega
  | rightPleat i₀ =>
    rw [litBowtie_inc_rightPleat_eq, litRightEdge, sum_erase_thd (by simp) (by simp) h01]
    norm_num [litBowtieEightShadowTest]
  | leftHub =>
    rw [litBowtie_inc_leftHub_eq]
    have hL : ∀ i : Fin 8,
        (∑ v ∈ (litLeftEdge 8 i).erase .leftHub, litBowtieEightShadowTest v) = 21 := fun i ↦ by
      rw [litLeftEdge, sum_erase_snd (by simp) (by simp) (by simp)]
      norm_num [litBowtieEightShadowTest]
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num [litBowtieEightShadowTest]
  | leftPleat i₀ =>
    rw [litBowtie_inc_leftPleat_eq, litLeftEdge, sum_erase_thd (by simp) (by simp) (by simp)]
    norm_num [litBowtieEightShadowTest]

private lemma litBowtieEight_hyperRankOne :
    Hypergraph.spectralRankSet ((literalBowtie 8).principalEigenvec 3) 1 =
      {.rightHub 0, .rightHub 1} := by
  have ht : 1 ≤ 8 := by omega
  have hU := literalBowtie_isUniform 8; have hConn := literalBowtie_isConnected ht
  have h01 : (LiteralBowtieVert.rightHub 0 : LiteralBowtieVert 8) ≠ .rightHub 1 :=
    fun h ↦ Fin.zero_ne_one (LiteralBowtieVert.rightHub.inj h)
  have hdec : (fun a b : LiteralBowtieVert 8 ↦ Classical.propDecidable (a = b)) =
      instDecidableEqLiteralBowtieVert := Subsingleton.elim _ _
  set H := literalBowtie 8; set y := H.principalEigenvec 3; set ρ := H.spectralRadius 3
  set α := y .center; set β := y (.rightHub 0); set γ := y (.rightPleat 0)
  set δ := y .leftHub; set ε := y (.leftPleat 0)
  have hr1 : y (.rightHub 1) = β := (litBowtie_rightHub_swap_and_shadow ht).1.symm
  have hlp : ∀ i : Fin 8, y (.leftPleat i) = ε :=
    fun i ↦ (litBowtie_leftPleat_swap_and_shadow ht i 0).1
  have h1 : ρ * α ^ 2 = β ^ 2 + 8 * δ * ε := by
    have h := H.spectralRadius_mul_principalEigenvec_pow (by omega : 2 ≤ 3) hU .center
    rw [hdec] at h
    rw [litBowtie_inc_center_eq, litCenterEdge, prod_erase_fst (by simp) (by simp) h01] at h
    have hL : ∀ i : Fin 8,
        (∏ v ∈ (litLeftEdge 8 i).erase .center, H.principalEigenvec 3 v) = δ * ε := fun i ↦ by
      rw [litLeftEdge, prod_erase_fst (by simp) (by simp) (by simp)]
      exact congrArg (δ * ·) (hlp i)
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    change ρ * α ^ 2 = y (.rightHub 0) * y (.rightHub 1) + (8 : ℝ) * (δ * ε) at h
    rw [hr1] at h; linarith [show β * β = β ^ 2 by ring]
  have h3 : ρ * γ ^ 2 = β ^ 2 := by
    have h := H.spectralRadius_mul_principalEigenvec_pow (by omega : 2 ≤ 3) hU (.rightPleat 0)
    rw [hdec] at h
    rw [litBowtie_inc_rightPleat_eq, litRightEdge, prod_erase_thd (by simp) (by simp) h01] at h
    change ρ * γ ^ 2 = y (.rightHub 0) * y (.rightHub 1) at h
    rw [hr1] at h; linarith [show β * β = β ^ 2 by ring]
  have h4 : ρ * δ ^ 2 = 8 * α * ε := by
    have h := H.spectralRadius_mul_principalEigenvec_pow (by omega : 2 ≤ 3) hU .leftHub
    rw [hdec] at h
    rw [litBowtie_inc_leftHub_eq] at h
    have hL : ∀ i : Fin 8,
        (∏ v ∈ (litLeftEdge 8 i).erase .leftHub, H.principalEigenvec 3 v) = α * ε := fun i ↦ by
      rw [litLeftEdge, prod_erase_snd (by simp) (by simp) (by simp)]
      exact congrArg (α * ·) (hlp i)
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    change ρ * δ ^ 2 = (8 : ℝ) * (α * ε) at h; linarith
  have h5 : ρ * ε ^ 2 = α * δ := by
    have h := H.spectralRadius_mul_principalEigenvec_pow (by omega : 2 ≤ 3) hU (.leftPleat 0)
    rw [hdec] at h
    rw [litBowtie_inc_leftPleat_eq, litLeftEdge,
      prod_erase_thd (by simp) (by simp) (by simp)] at h
    exact h
  have ⟨hα, hβ, hγ, hδ, hε, hρ⟩ :
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < ε ∧ 0 < ρ :=
    ⟨H.principalEigenvec_pos (by omega) rfl hU hConn _,
      H.principalEigenvec_pos (by omega) rfl hU hConn _,
      H.principalEigenvec_pos (by omega) rfl hU hConn _,
      H.principalEigenvec_pos (by omega) rfl hU hConn _,
      H.principalEigenvec_pos (by omega) rfl hU hConn _,
      H.spectralRadius_pos_of_isConnected (by omega) rfl hU hConn⟩
  have hde : ρ ^ 2 * (δ * ε) = 8 * α ^ 2 := by
    have hprod : (ρ * δ ^ 2) * (ρ * ε ^ 2) = (8 * α * ε) * (α * δ) := by rw [h4, h5]
    exact mul_right_cancel₀ (mul_pos hδ hε).ne' (by linarith)
  have hab : (ρ ^ 3 - 64) * α ^ 2 = ρ ^ 2 * β ^ 2 := by
    calc (ρ ^ 3 - 64) * α ^ 2 = ρ ^ 2 * (ρ * α ^ 2) - 8 * (8 * α ^ 2) := by ring
      _ = ρ ^ 2 * (β ^ 2 + 8 * δ * ε) - 8 * (ρ ^ 2 * (δ * ε)) := by rw [h1, hde]
      _ = ρ ^ 2 * β ^ 2 := by ring
  have hγα : γ < α := by
    have hpos : 0 < ρ * (α ^ 2 - γ ^ 2) := by
      rw [show ρ * (α ^ 2 - γ ^ 2) = 8 * δ * ε by linarith]; positivity
    have hsq : γ ^ 2 < α ^ 2 := by linarith [pos_of_mul_pos_right hpos hρ.le]
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hα.le hle 2]
  have hd3 : δ ^ 3 = 8 * ε ^ 3 :=
    mul_left_cancel₀ hρ.ne' <| by
      calc ρ * δ ^ 3 = (ρ * δ ^ 2) * δ := by ring
        _ = (8 * α * ε) * δ := by rw [h4]
        _ = 8 * (α * δ) * ε := by ring
        _ = 8 * (ρ * ε ^ 2) * ε := by rw [← h5]
        _ = ρ * (8 * ε ^ 3) := by ring
  have hεδ : ε < δ := by
    have hcube : ε ^ 3 < δ ^ 3 := by linarith [pow_pos hε 3]
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hδ.le hle 3]
  have hρ_ge : (53391 / 11775 : ℝ) ≤ ρ := litBowtieEight_spectralRadius_lower
  have hρ_cube : (64 : ℝ) < ρ ^ 3 := by
    have h3 : (53391 / 11775 : ℝ) ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by norm_num) hρ_ge 3
    have hnum : (64 : ℝ) < (53391 / 11775 : ℝ) ^ 3 := by norm_num
    linarith
  have hδα : δ < α := by
    have h4cube : ρ ^ 3 * δ ^ 6 = 64 * α ^ 3 * δ ^ 3 := by
      calc ρ ^ 3 * δ ^ 6 = (ρ * δ ^ 2) ^ 3 := by ring
        _ = (8 * α * ε) ^ 3 := by rw [h4]
        _ = 64 * α ^ 3 * (8 * ε ^ 3) := by ring
        _ = 64 * α ^ 3 * δ ^ 3 := by rw [← hd3]
    have hrel : ρ ^ 3 * δ ^ 3 = 64 * α ^ 3 :=
      mul_right_cancel₀ (pow_pos hδ 3).ne' (by rw [← h4cube]; ring)
    have hcube : δ ^ 3 < α ^ 3 := by linarith [mul_lt_mul_of_pos_right hρ_cube (pow_pos hδ 3)]
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hα.le hle 3]
  have hαβ : α < β := by
    have hpoly : (64 : ℝ) < ρ ^ 2 * (ρ - 1) := by
      have hprod := mul_le_mul (pow_le_pow_left₀ (by norm_num) hρ_ge 2)
        (by linarith : (53391 / 11775 : ℝ) - 1 ≤ ρ - 1) (by norm_num) (sq_nonneg ρ)
      have hnum : (64 : ℝ) < (53391 / 11775 : ℝ) ^ 2 * ((53391 / 11775 : ℝ) - 1) := by norm_num
      linarith
    have hmul := mul_lt_mul_of_pos_right (by linarith : ρ ^ 2 < ρ ^ 3 - 64) (sq_pos_of_pos hα)
    rw [hab] at hmul
    have hsq : α ^ 2 < β ^ 2 := lt_of_mul_lt_mul_left hmul (sq_nonneg ρ)
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hβ.le hle 2]
  refine (spectralRankSet_eq_pair_iff y
    (by simp) (by simp) (litBowtie_rightHub_swap_and_shadow ht).1 fun v hv0 hv1 hvc ↦ ?_).mpr hαβ
  cases v with
  | center => exact (hvc rfl).elim
  | rightHub k => fin_cases k <;> [exact (hv0 rfl).elim; exact (hv1 rfl).elim]
  | rightPleat i =>
    dsimp only [y]; rw [(litBowtie_rightPleat_swap_and_shadow ht i 0).1]; exact hγα
  | leftHub => exact hδα
  | leftPleat i =>
    dsimp only [y]; rw [(litBowtie_leftPleat_swap_and_shadow ht i 0).1]
    exact hεδ.trans hδα

/-- Witness for the literal-union discrepancy in `B_t`: for `literalBowtie 8`, the umbral index
is not `1` and the center vertex has strictly smaller clique-shadow centrality than
`.rightHub 0`. -/
theorem erratum_literalBowtie_eight :
    (literalBowtie 8).umbralIndex 3 ≠ 1 ∧
      (literalBowtie 8).shadowPrincipalVec .center <
        (literalBowtie 8).shadowPrincipalVec (.rightHub 0) := by
  have ht : 1 ≤ 8 := by omega
  have hConn := literalBowtie_isConnected ht
  have h01 : (LiteralBowtieVert.rightHub 0 : LiteralBowtieVert 8) ≠ .rightHub 1 :=
    fun h ↦ Fin.zero_ne_one (LiteralBowtieVert.rightHub.inj h)
  have hdec : (fun a b : LiteralBowtieVert 8 ↦ Classical.propDecidable (a = b)) =
      instDecidableEqLiteralBowtieVert := Subsingleton.elim _ _
  set H := literalBowtie 8; set x := H.shadowPrincipalVec; set lam := H.shadowSpectralRadius
  set a := x .center; set b := x (.rightHub 0); set c := x (.rightPleat 0)
  set d := x .leftHub; set e := x (.leftPleat 0)
  have heig := H.cooccurrenceMatrix_mulVec_shadowPrincipalVec rfl hConn
  have hr1 : x (.rightHub 1) = b := (litBowtie_rightHub_swap_and_shadow ht).2.symm
  have hrp : ∀ i : Fin 8, x (.rightPleat i) = c :=
    fun i ↦ (litBowtie_rightPleat_swap_and_shadow ht i 0).2
  have hlp : ∀ i : Fin 8, x (.leftPleat i) = e :=
    fun i ↦ (litBowtie_leftPleat_swap_and_shadow ht i 0).2
  have hs1 : lam * a = 2 * b + 8 * (d + e) := by
    have h := (congrFun heig .center).symm
    rw [Pi.smul_apply, smul_eq_mul, H.cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [litBowtie_inc_center_eq, litCenterEdge, sum_erase_fst (by simp) (by simp) h01] at h
    have hL : ∀ i : Fin 8,
        (∑ v ∈ (litLeftEdge 8 i).erase .center, H.shadowPrincipalVec v) = d + e := fun i ↦ by
      rw [litLeftEdge, sum_erase_fst (by simp) (by simp) (by simp)]
      exact congrArg (d + ·) (hlp i)
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    change lam * a = (x (.rightHub 0) + x (.rightHub 1)) + (8 : ℝ) * (d + e) at h
    rw [hr1] at h; linarith
  have hs2 : lam * b = a + 9 * b + 8 * c := by
    have h := (congrFun heig (.rightHub 0)).symm
    rw [Pi.smul_apply, smul_eq_mul, H.cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [litBowtie_inc_rightHub_eq, litCenterEdge, sum_erase_snd (by simp) h01 (by simp)] at h
    have hR : ∀ i : Fin 8,
        (∑ v ∈ (litRightEdge 8 i).erase (.rightHub 0),
          H.shadowPrincipalVec v) = b + c := fun i ↦ by
      rw [litRightEdge, sum_erase_fst h01 (by simp) (by simp)]
      exact congrArg₂ (· + ·) hr1 (hrp i)
    simp only [hR, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    change lam * b = (a + x (.rightHub 1)) + (8 : ℝ) * (b + c) at h; rw [hr1] at h; linarith
  have hs3 : lam * c = 2 * b := by
    have h := (congrFun heig (.rightPleat 0)).symm
    rw [Pi.smul_apply, smul_eq_mul, H.cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [litBowtie_inc_rightPleat_eq, litRightEdge, sum_erase_thd (by simp) (by simp) h01] at h
    change lam * c = x (.rightHub 0) + x (.rightHub 1) at h; rw [hr1] at h; linarith
  have hs4 : lam * d = 8 * (a + e) := by
    have h := (congrFun heig .leftHub).symm
    rw [Pi.smul_apply, smul_eq_mul, H.cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [litBowtie_inc_leftHub_eq] at h
    have hL : ∀ i : Fin 8,
        (∑ v ∈ (litLeftEdge 8 i).erase .leftHub, H.shadowPrincipalVec v) = a + e := fun i ↦ by
      rw [litLeftEdge, sum_erase_snd (by simp) (by simp) (by simp)]
      exact congrArg (a + ·) (hlp i)
    simp only [hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    change lam * d = (8 : ℝ) * (a + e) at h; linarith
  have hs5 : lam * e = a + d := by
    have h := (congrFun heig (.leftPleat 0)).symm
    rw [Pi.smul_apply, smul_eq_mul, H.cooccurrenceMatrix_mulVec_apply] at h
    rw [hdec] at h
    rw [litBowtie_inc_leftPleat_eq, litLeftEdge, sum_erase_thd (by simp) (by simp) (by simp)] at h
    exact h
  have ⟨ha, hb, hc, hd, he, hlam⟩ :
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < lam :=
    ⟨H.shadowPrincipalVec_pos rfl hConn _, H.shadowPrincipalVec_pos rfl hConn _,
      H.shadowPrincipalVec_pos rfl hConn _, H.shadowPrincipalVec_pos rfl hConn _,
      H.shadowPrincipalVec_pos rfl hConn _, H.shadowSpectralRadius_pos rfl hConn⟩
  have hlam_gt9 : 9 < lam := lt_of_mul_lt_mul_right (by linarith : 9 * b < lam * b) hb.le
  have hlam_le : lam ≤ 56 / 5 := litBowtieEight_shadowSpectralRadius_upper
  have hab : a < b := by
    have hrel : lam * (a - b) = (lam ^ 2 - 10 * lam - 16) * b := by
      calc lam * (a - b)
          = (lam * a + 9 * lam * b + 8 * (lam * c)) - 10 * lam * b - 16 * b := by rw [hs3]; ring
        _ = lam * (lam * b) - 10 * lam * b - 16 * b := by rw [hs2]; ring
        _ = (lam ^ 2 - 10 * lam - 16) * b := by ring
    have hneg : lam ^ 2 - 10 * lam - 16 < 0 := by nlinarith
    have hprod_neg : lam * (a - b) < 0 := by rw [hrel]; exact mul_neg_of_neg_of_pos hneg hb
    by_contra hge; push Not at hge; linarith [mul_nonneg hlam.le (sub_nonneg.mpr hge)]
  have hca : c < a := by
    have hpos : 0 < lam * (a - c) := by
      rw [show lam * (a - c) = 8 * (d + e) by linarith]; positivity
    linarith [pos_of_mul_pos_right hpos hlam.le]
  have hda : d < a := by
    have hpos : 0 < (lam + 8) * (a - d) := by
      rw [show (lam + 8) * (a - d) = 2 * b by linarith]; positivity
    linarith [pos_of_mul_pos_right hpos (by linarith)]
  have hed : e < d := by
    have hde_eq : (lam + 8) * d = 8 * (lam + 1) * e := by linarith
    have hmul : (lam + 8) * e < (lam + 8) * d := by
      rw [hde_eq]; exact mul_lt_mul_of_pos_right (by linarith) he
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hrankS : Hypergraph.spectralRankSet x 1 = {.rightHub 0, .rightHub 1} := by
    refine (spectralRankSet_eq_pair_iff x
      (by simp) (by simp) (litBowtie_rightHub_swap_and_shadow ht).2 fun v hv0 hv1 hvc ↦ ?_).mpr hab
    cases v with
    | center => exact (hvc rfl).elim
    | rightHub k => fin_cases k <;> [exact (hv0 rfl).elim; exact (hv1 rfl).elim]
    | rightPleat i =>
      dsimp only [x]; rw [(litBowtie_rightPleat_swap_and_shadow ht i 0).2]; exact hca
    | leftHub => exact hda
    | leftPleat i =>
      dsimp only [x]; rw [(litBowtie_leftPleat_swap_and_shadow ht i 0).2]
      exact hed.trans hda
  refine ⟨?_, hab⟩
  rw [ne_eq, H.umbralIndex_eq_one_iff 3, litBowtieEight_hyperRankOne, hrankS]
  exact fun h ↦ h rfl

/-- Witness for the rational threshold discrepancy in the clique-shadow rank-1 lemma:
for `bowtie 8`, `{.center}` is the unique clique-shadow rank-1 vertex, yet
`(2 * lam - lam ^ 2) / (lam + 1)` is negative and therefore not greater than `8`. -/
theorem erratum_shadowBound_wrong_expr :
    Hypergraph.spectralRankSet (bowtie 8).shadowPrincipalVec 1 = {.center} ∧
      ¬ ((8 : ℝ) < (2 * (bowtie 8).shadowSpectralRadius -
        (bowtie 8).shadowSpectralRadius ^ 2) / ((bowtie 8).shadowSpectralRadius + 1)) := by
  refine ⟨bowtieEight_shadowRankOne_eq, ?_⟩
  set lam := (bowtie 8).shadowSpectralRadius
  have hlam : (367 / 32 : ℝ) ≤ lam := bowtieEight_shadowSpectralRadius_lower
  have hnum : 2 * lam - lam ^ 2 < 0 := by nlinarith
  have hden : 0 < lam + 1 := by linarith
  have hdiv : (2 * lam - lam ^ 2) / (lam + 1) < 0 := div_neg_of_neg_of_pos hnum hden
  linarith

end BowtieErrata

end Papers.arxiv_2201_12034
