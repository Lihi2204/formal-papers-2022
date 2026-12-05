module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Charpenay, Maël le Treust, Aline
   Roumy, "Optimal Zero-Error Coding for Computing under Pairwise Shared Side Information",
   arXiv:2211.03649 (v1), https://arxiv.org/abs/2211.03649. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import Papers.arxiv_2211_03649.General

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probabilistic AND/OR Graph Products and Restricted-Inputs Characteristic Power

Section 4 (`\label{def:ORAND}` and the restricted-inputs source coding connection) of
Charpenay–le Treust–Roumy (`arXiv:2211.03649v1`): probabilistic AND and OR products and $n$-fold
AND and OR powers on canonical `SimpleGraph` carriers (`SimpleGraph.strongProd`,
`SimpleGraph.strongPow`, `SimpleGraph.orProd`, `SimpleGraph.orPow`) equipped with product `PMF`s,
together with the probabilistic graph isomorphism
$G_{[n]} \simeq_{\mathrm{prob}} G_{[1]}^{\wedge n}$ for Alon–Orlitsky's restricted-inputs source
coding setting ($f(X, Y) = X$ with no encoder side information).

## Main declarations

- `Papers.arxiv_2211_03649.strongProd_adj_selfAdj_iff`,
  `Papers.arxiv_2211_03649.orProd_adj_distinct_iff`: equivalence between the self-adjacency
  formulation of probabilistic AND/OR products and `SimpleGraph.strongProd` / `SimpleGraph.orProd`.
- `Papers.arxiv_2211_03649.strongProd_comm_isProbIso`,
  `Papers.arxiv_2211_03649.orProd_comm_isProbIso`,
  `Papers.arxiv_2211_03649.strongPow_one_isProbIso`,
  `Papers.arxiv_2211_03649.strongPow_succ_isProbIso`,
  `Papers.arxiv_2211_03649.orPow_one_isProbIso`,
  `Papers.arxiv_2211_03649.orPow_succ_isProbIso`: probabilistic graph isomorphisms for binary
  products and recursive $n$-th AND / OR powers.
- `Papers.arxiv_2211_03649.charGraph_restrictedInputs_isProbIso_strongPow`: in the
  restricted-inputs source coding problem ($f = \mathrm{fst}$, trivial encoder side information),
  the $n$-shot characteristic probabilistic graph is probabilistically isomorphic to the $n$-th
  AND power of the one-shot characteristic graph.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.03649v1`), Section 4:
- `\label{def:ORAND}` (lines 303–311): `strongProd_adj_selfAdj_iff`, `orProd_adj_distinct_iff`,
  `strongProd_comm_isProbIso`, `orProd_comm_isProbIso`, `strongPow_one_isProbIso`,
  `strongPow_succ_isProbIso`, `orPow_one_isProbIso`, `orPow_succ_isProbIso`,
  `charGraph_restrictedInputs_isProbIso_strongPow`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset Function SimpleGraph

namespace Papers.arxiv_2211_03649

section ProbabilisticProducts

variable {V₁ V₂ V X Y Z : Type*}

/-- Self-adjacency formulation of the AND product on distinct pairs: in `G₁ ⊠ G₂`, two vertices
`(v₁, v₂)` and `(v'₁, v'₂)` are adjacent iff `(v₁, v₂) ≠ (v'₁, v'₂)` and both coordinates satisfy
the self-adjacent edge relation (`v₁ = v'₁ ∨ G₁.Adj v₁ v'₁`) and (`v₂ = v'₂ ∨ G₂.Adj v₂ v'₂`). -/
theorem strongProd_adj_selfAdj_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u v : V₁ × V₂) :
    (G₁ ⊠ G₂).Adj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ G₁.Adj u.1 v.1) ∧ (u.2 = v.2 ∨ G₂.Adj u.2 v.2) :=
  SimpleGraph.strongProd_adj

/-- Explicit distinct-coordinate formulation of the OR product: in `G₁.orProd G₂`, `(v₁, v₂)` and
`(v'₁, v'₂)` are adjacent iff `(G₁.Adj v₁ v'₁ ∧ v₁ ≠ v'₁) ∨ (G₂.Adj v₂ v'₂ ∧ v₂ ≠ v'₂)`. -/
theorem orProd_adj_distinct_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u v : V₁ × V₂) :
    (G₁.orProd G₂).Adj u v ↔
      (G₁.Adj u.1 v.1 ∧ u.1 ≠ v.1) ∨ (G₂.Adj u.2 v.2 ∧ u.2 ≠ v.2) := by
  rw [SimpleGraph.orProd_adj]
  exact or_congr ⟨fun h ↦ ⟨h, G₁.ne_of_adj h⟩, And.left⟩
    ⟨fun h ↦ ⟨h, G₂.ne_of_adj h⟩, And.left⟩

/-- Commutativity of the probabilistic AND product `(G₁ ⊠ G₂, P₁ × P₂)`. -/
theorem strongProd_comm_isProbIso (G₁ : SimpleGraph V₁) (P₁ : PMF V₁)
    (G₂ : SimpleGraph V₂) (P₂ : PMF V₂) :
    (G₁ ⊠ G₂).IsProbIso (P₁.prod P₂) (G₂ ⊠ G₁) (P₂.prod P₁) :=
  ⟨SimpleGraph.Iso.strongProdComm, fun ⟨v₁, v₂⟩ ↦ by
    change (P₂.prod P₁) (v₂, v₁) = (P₁.prod P₂) (v₁, v₂)
    rw [PMF.prod_apply, PMF.prod_apply, mul_comm]⟩

/-- Commutativity of the probabilistic OR product `(G₁.orProd G₂, P₁ × P₂)`. -/
theorem orProd_comm_isProbIso (G₁ : SimpleGraph V₁) (P₁ : PMF V₁)
    (G₂ : SimpleGraph V₂) (P₂ : PMF V₂) :
    (G₁.orProd G₂).IsProbIso (P₁.prod P₂) (G₂.orProd G₁) (P₂.prod P₁) :=
  ⟨SimpleGraph.Iso.orProdComm G₁ G₂, fun ⟨v₁, v₂⟩ ↦ by
    change (P₂.prod P₁) (v₂, v₁) = (P₁.prod P₂) (v₁, v₂)
    rw [PMF.prod_apply, PMF.prod_apply, mul_comm]⟩

/-- First probabilistic AND power `G^{\wedge 1}` is probabilistically isomorphic to `(G, P)`. -/
theorem strongPow_one_isProbIso (G : SimpleGraph V) (P : PMF V) :
    (G.strongPow 1).IsProbIso (PMF.pi fun _ : Fin 1 ↦ P) G P :=
  ⟨SimpleGraph.Iso.strongPowOne G, fun u ↦ by
    change P (u 0) = (PMF.pi fun _ : Fin 1 ↦ P) u
    rw [PMF.pi_apply, Fin.prod_univ_one]⟩

/-- Recursive step for probabilistic AND powers:
`G^{\wedge (n + 1)} ≃_{prob} G ∧ G^{\wedge n}` with distribution `P × P^{\otimes n}`. -/
theorem strongPow_succ_isProbIso (G : SimpleGraph V) (P : PMF V) (n : ℕ) :
    (G.strongPow (n + 1)).IsProbIso (PMF.pi fun _ : Fin (n + 1) ↦ P)
      (G ⊠ G.strongPow n) (P.prod (PMF.pi fun _ : Fin n ↦ P)) :=
  ⟨SimpleGraph.Iso.strongPowSucc G n, fun u ↦ by
    change (P.prod (PMF.pi fun _ : Fin n ↦ P)) (u 0, Fin.tail u) =
      (PMF.pi fun _ : Fin (n + 1) ↦ P) u
    rw [PMF.prod_apply, PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ]
    rfl⟩

/-- First probabilistic OR power `G^{\vee 1}` is probabilistically isomorphic to `(G, P)`. -/
theorem orPow_one_isProbIso (G : SimpleGraph V) (P : PMF V) :
    (G.orPow 1).IsProbIso (PMF.pi fun _ : Fin 1 ↦ P) G P :=
  ⟨SimpleGraph.Iso.orPowOne G, fun u ↦ by
    change P (u 0) = (PMF.pi fun _ : Fin 1 ↦ P) u
    rw [PMF.pi_apply, Fin.prod_univ_one]⟩

/-- Recursive step for probabilistic OR powers:
`G^{\vee (n + 1)} ≃_{prob} G ∨ G^{\vee n}` with distribution `P × P^{\otimes n}`. -/
theorem orPow_succ_isProbIso (G : SimpleGraph V) (P : PMF V) (n : ℕ) :
    (G.orPow (n + 1)).IsProbIso (PMF.pi fun _ : Fin (n + 1) ↦ P)
      (G.orProd (G.orPow n)) (P.prod (PMF.pi fun _ : Fin n ↦ P)) :=
  ⟨SimpleGraph.Iso.orPowSucc G n, fun u ↦ by
    change (P.prod (PMF.pi fun _ : Fin n ↦ P)) (u 0, Fin.tail u) =
      (PMF.pi fun _ : Fin (n + 1) ↦ P) u
    rw [PMF.prod_apply, PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ]
    rfl⟩

private def restrictedInputsEquiv (X Z : Type*) [Unique Z] (n : ℕ) :
    ((Fin n → X) × (Fin n → Z)) ≃ (Fin n → (Fin 1 → X) × (Fin 1 → Z)) where
  toFun p t := (fun _ ↦ p.1 t, fun _ ↦ default)
  invFun u := (fun t ↦ (u t).1 0, fun _ ↦ default)
  left_inv p := by
    rcases p with ⟨x, z⟩
    ext t
    · rfl
    · exact Subsingleton.elim _ _
  right_inv u := by
    funext t
    ext i
    · dsimp only
      rw [Fin.eq_zero i]
    · exact Subsingleton.elim _ _

/-- In Alon–Orlitsky's restricted-inputs source coding problem ($f(x, y) = x$ with trivial encoder
side information `[Unique Z]` and full-support source marginal $P_X$), the $n$-shot characteristic
probabilistic graph `(charGraph P_XY Prod.fst g n, nInputPMF P_XY g n)` is probabilistically
isomorphic to the $n$-th AND power of the one-shot characteristic probabilistic graph. -/
theorem charGraph_restrictedInputs_isProbIso_strongPow [Unique Z]
    {P_XY : PMF (X × Y)} (hx : ∀ x : X, ∃ y : Y, P_XY (x, y) ≠ 0) (g : Y → Z) (n : ℕ) :
    (charGraph P_XY Prod.fst g n).IsProbIso (nInputPMF P_XY g n)
      ((charGraph P_XY Prod.fst g 1).strongPow n)
      (PMF.pi fun _ : Fin n ↦ nInputPMF P_XY g 1) := by
  refine ⟨{ toEquiv := restrictedInputsEquiv X Z n, map_rel_iff' := ?_ }, ?_⟩
  · rintro ⟨x, z⟩ ⟨x', z'⟩
    change ((charGraph P_XY Prod.fst g 1).strongPow n).Adj
        (restrictedInputsEquiv X Z n (x, z)) (restrictedInputsEquiv X Z n (x', z')) ↔
      (charGraph P_XY Prod.fst g n).Adj (x, z) (x', z')
    rw [SimpleGraph.strongPow_adj, charGraph_adj]
    constructor
    · rintro ⟨hne, hcoord⟩
      have hne_x : ∃ t : Fin n, x t ≠ x' t := by
        by_contra hnot
        push Not at hnot
        apply hne
        funext t
        ext i
        · exact hnot t
        · rfl
      have hex : ∀ t : Fin n, ∃ y : Y, P_XY (x t, y) ≠ 0 ∧ P_XY (x' t, y) ≠ 0 := fun t ↦ by
        rcases hcoord t with heq | h1
        · have hxt : x t = x' t := congrFun (congrArg Prod.fst heq) 0
          obtain ⟨y, hy⟩ := hx (x t)
          exact ⟨y, hy, hxt ▸ hy⟩
        · obtain ⟨_, y₁, _, hp₁, _⟩ := charGraph_adj.mp h1
          exact ⟨y₁ 0, hp₁ 0⟩
      choose y hy using hex
      exact ⟨Subsingleton.elim z z', y, fun _ ↦ Subsingleton.elim _ _, hy, hne_x⟩
    · rintro ⟨_, y, _, hp, t₀, ht₀⟩
      refine ⟨fun heq ↦ ht₀ (congrFun (congrArg Prod.fst (congrFun heq t₀)) 0), fun t ↦ ?_⟩
      by_cases hxt : x t = x' t
      · left
        ext i
        · exact hxt
        · rfl
      · right
        exact charGraph_adj.mpr ⟨rfl, fun _ ↦ y t, fun _ ↦ Subsingleton.elim _ _,
          fun _ ↦ hp t, 0, hxt⟩
  · rintro ⟨x, z⟩
    change (PMF.pi fun _ : Fin n ↦ nInputPMF P_XY g 1) (restrictedInputsEquiv X Z n (x, z)) =
      nInputPMF P_XY g n (x, z)
    rw [PMF.pi_apply, nInputPMF_apply]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp only [restrictedInputsEquiv]
    rw [nInputPMF_apply, Fin.prod_univ_one]
    congr 2
    exact Subsingleton.elim _ _

end ProbabilisticProducts

end Papers.arxiv_2211_03649

end
