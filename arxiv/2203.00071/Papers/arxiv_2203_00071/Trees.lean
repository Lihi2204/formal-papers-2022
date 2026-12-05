/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec,
   "A graph related to the sum of element orders of a finite group", arXiv:2203.00071 (v1),
   https://arxiv.org/abs/2203.00071. Original paper copyright (c) 2021-2022 Mihai-Silviu Lazorec,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2203_00071.Girth

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tree Classification and Exact Diameters of $\psi_G$ for Finite Cyclic Groups

This module formalizes Corollary 2.8, Figure 5, and the exact diameter results at the end of
Section 2 of Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite
group"* (`arXiv:2203.00071v1`, lines 614–688):

1. **Subdivided-$K_{1,3}$ tree model (`figure5Graph`) and explicit graph isomorphisms**:
   - $|G| = p$ ($p$ prime): $\psi_G \simeq_g P_1$
     (`Papers.arxiv_2203_00071.psiDivisibilityGraphPrimeIsoPath1`) and $\psi_G$ is a tree
     (`Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_prime`).
   - $|G| = p q$ ($p \ne q$ primes): $\psi_G \simeq_g P_3$ along $(C_p, C_{pq}, C_q)$
     (`Papers.arxiv_2203_00071.divisorGraphCPQIsoPath3`,
     `Papers.arxiv_2203_00071.psiDivisibilityGraphCPQIsoPath3`), hence $\psi_G$ is a tree
     (`Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_pq`).
   - $|G| = p^2 q$ ($p \ne q$ primes, $\psi(p) \nmid \psi(q)$): $\psi_G \simeq_g P_5$ along
     $(C_p, C_{pq}, C_q, C_{p^2 q}, C_{p^2})$
     (`Papers.arxiv_2203_00071.divisorGraphCP2QIsoPath5`,
     `Papers.arxiv_2203_00071.psiDivisibilityGraphCP2QIsoPath5`), hence $\psi_G$ is a tree
     (`Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_p2q`).
   - $|G| = p^3 q$ ($p \ne q$ primes, $\psi(p) \nmid \psi(q)$ and $\psi(p^2) \nmid \psi(q)$,
     Figure 5): $\psi_G \simeq_g \mathrm{figure5Graph}$ with central hub $C_q$ and three length-$2$
     arms $(C_q, C_{pq}, C_p)$, $(C_q, C_{p^2 q}, C_{p^2})$, and $(C_q, C_{p^3 q}, C_{p^3})$
     (`Papers.arxiv_2203_00071.figure5Graph`,
     `Papers.arxiv_2203_00071.divisorGraphCP3QIsoFigure5`,
     `Papers.arxiv_2203_00071.psiDivisibilityGraphCP3QIsoFigure5`), hence $\psi_G$ is a tree
     (`Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_p3q`).
2. **Corollary 2.8 (`isTree_psiDivisibilityGraph_iff`)**: complete characterization of finite cyclic
   groups $G$ whose $\psi$-divisibility graph $\psi_G$ is a tree.
3. **Exact diameter results (`ediam` and `diam`) and concrete witnesses**:
   - Squarefree cyclic groups with $|\pi(G)| \ge 2$ have diameter $2$
     (`Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_eq_two_of_squarefree`,
     `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_eq_two_of_squarefree`).
   - Cyclic groups of order $p^3 q$ with $\psi(p) \nmid \psi(q)$ and $\psi(p^2) \nmid \psi(q)$ have
     diameter $4$ (`Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_p3q_eq_four`,
     `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_p3q_eq_four`).
   - Cyclic groups of order $p^2 q$ with $\psi(p) \mid \psi(q)$ have diameter $3$
     (`Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_p2q_eq_three`,
     `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_p2q_eq_three`).
   - Concrete witnesses on `Multiplicative (ZMod 6)` (tree of diameter $2$),
     `Multiplicative (ZMod 20)` (non-tree of diameter $3$), and `Multiplicative (ZMod 24)` (tree of
     diameter $4$).

## Main declarations

- `Papers.arxiv_2203_00071.figure5Graph`,
  `Papers.arxiv_2203_00071.figure5Graph_adj`,
  `Papers.arxiv_2203_00071.isTree_figure5Graph`,
  `Papers.arxiv_2203_00071.ediam_figure5Graph`,
  `Papers.arxiv_2203_00071.diam_figure5Graph`: $7$-vertex subdivided-$K_{1,3}$ tree model on
  `Fin 7`, its tree property, and its exact diameter $4$.
- `Papers.arxiv_2203_00071.psiDivisibilityGraphPrimeIsoPath1`,
  `Papers.arxiv_2203_00071.divisorGraphCPQIsoPath3`,
  `Papers.arxiv_2203_00071.divisorGraphCPQIsoPath3_symm_vals`,
  `Papers.arxiv_2203_00071.psiDivisibilityGraphCPQIsoPath3`,
  `Papers.arxiv_2203_00071.divisorGraphCP2QIsoPath5`,
  `Papers.arxiv_2203_00071.divisorGraphCP2QIsoPath5_symm_vals`,
  `Papers.arxiv_2203_00071.psiDivisibilityGraphCP2QIsoPath5`,
  `Papers.arxiv_2203_00071.divisorGraphCP3QIsoFigure5`,
  `Papers.arxiv_2203_00071.divisorGraphCP3QIsoFigure5_symm_vals`,
  `Papers.arxiv_2203_00071.psiDivisibilityGraphCP3QIsoFigure5`: explicit graph isomorphisms of
  $\psi_G$ to `pathGraph 1`, `pathGraph 3`, `pathGraph 5`, and `figure5Graph`, their explicit
  vertex correspondences, and the corresponding `IsTree` theorems.
- `Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_iff`: Corollary 2.8 characterizing finite
  cyclic groups $G$ for which $\psi_G$ is a tree.
- `Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_eq_two_of_squarefree`,
  `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_eq_two_of_squarefree`,
  `Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_p3q_eq_four`,
  `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_p3q_eq_four`,
  `Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_p2q_eq_three`,
  `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_p2q_eq_three`: exact extended and `ℕ`-valued
  diameters $2$, $4$, and $3$.
- `Papers.arxiv_2203_00071.isTree_and_diam_psiDivisibilityGraph_zmod_six`,
  `Papers.arxiv_2203_00071.not_isTree_and_diam_psiDivisibilityGraph_zmod_twenty`,
  `Papers.arxiv_2203_00071.isTree_and_diam_psiDivisibilityGraph_zmod_twenty_four`: concrete
  finite cyclic group witnesses for diameters $2$, $3$, and $4$.

## Source correspondence

- `main.tex` (`arXiv:2203.00071v1`, Section 2):
  - Corollary 2.8, its proof, and Figure 5, lines 614–682:
    `Papers.arxiv_2203_00071.figure5Graph`,
    `Papers.arxiv_2203_00071.isTree_figure5Graph`,
    `Papers.arxiv_2203_00071.psiDivisibilityGraphPrimeIsoPath1`,
    `Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_prime`,
    `Papers.arxiv_2203_00071.divisorGraphCPQIsoPath3`,
    `Papers.arxiv_2203_00071.divisorGraphCPQIsoPath3_symm_vals`,
    `Papers.arxiv_2203_00071.psiDivisibilityGraphCPQIsoPath3`,
    `Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_pq`,
    `Papers.arxiv_2203_00071.divisorGraphCP2QIsoPath5`,
    `Papers.arxiv_2203_00071.divisorGraphCP2QIsoPath5_symm_vals`,
    `Papers.arxiv_2203_00071.psiDivisibilityGraphCP2QIsoPath5`,
    `Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_p2q`,
    `Papers.arxiv_2203_00071.divisorGraphCP3QIsoFigure5`,
    `Papers.arxiv_2203_00071.divisorGraphCP3QIsoFigure5_symm_vals`,
    `Papers.arxiv_2203_00071.psiDivisibilityGraphCP3QIsoFigure5`,
    `Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_p3q`,
    `Papers.arxiv_2203_00071.isTree_psiDivisibilityGraph_iff`.
  - Exact diameter results for squarefree cyclic groups, Figure 5, and $C_{p^2 q}$ with
    $\psi(p) \mid \psi(q)$, lines 686–688:
    `Papers.arxiv_2203_00071.ediam_figure5Graph`,
    `Papers.arxiv_2203_00071.diam_figure5Graph`,
    `Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_eq_two_of_squarefree`,
    `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_eq_two_of_squarefree`,
    `Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_p3q_eq_four`,
    `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_p3q_eq_four`,
    `Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_p2q_eq_three`,
    `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_p2q_eq_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_00071

/-! ### 1. General Isomorphism-Diameter Helpers and the Subdivided-$K_{1,3}$ Tree Model -/

section SubdividedClawModel

private lemma iso_ediam_eq {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W} (e : Γ ≃g Δ) :
    Γ.ediam = Δ.ediam := by
  refine le_antisymm
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_)
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_)
  · rw [← e.edist_eq]
    exact SimpleGraph.edist_le_ediam
  · rw [← e.symm.edist_eq]
    exact SimpleGraph.edist_le_ediam

private lemma diam_eq_of_ediam_eq_natCast {V : Type*} {Γ : SimpleGraph V} {k : ℕ}
    (h : Γ.ediam = (k : ℕ∞)) : Γ.diam = k := by
  rw [SimpleGraph.diam_def, ← SimpleGraph.ediam_def, h]
  rfl

private lemma val_le_val_add_walk_length_pathGraph {n : ℕ} {i j : Fin n}
    (w : (SimpleGraph.pathGraph n).Walk i j) : j.val ≤ i.val + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj rest ih =>
    rw [SimpleGraph.pathGraph_adj] at hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma sub_le_edist_pathGraph {n : ℕ} (i j : Fin n) :
    ((j.val - i.val : ℕ) : ℕ∞) ≤ (SimpleGraph.pathGraph n).edist i j := by
  rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  dsimp only
  have hle := val_le_val_add_walk_length_pathGraph w
  exact Nat.cast_le.mpr (by omega)

/-- The $7$-vertex subdivided-$K_{1,3}$ tree on `Fin 7` with central hub `0` and three length-$2$
arms `0 — 1 — 2`, `0 — 3 — 4`, and `0 — 5 — 6`. -/
def figure5Graph : SimpleGraph (Fin 7) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨
      (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
      (i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2) ∨
      (i = 3 ∧ j = 4) ∨ (j = 3 ∧ i = 4) ∨
      (i = 5 ∧ j = 6) ∨ (j = 5 ∧ i = 6)
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

/-- Unfolding characterization of adjacency in `figure5Graph`. -/
@[simp, grind =]
theorem figure5Graph_adj (i j : Fin 7) :
    figure5Graph.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨
        (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
        (i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2) ∨
        (i = 3 ∧ j = 4) ∨ (j = 3 ∧ i = 4) ∨
        (i = 5 ∧ j = 6) ∨ (j = 5 ∧ i = 6) := by rfl

/-- Decidability of adjacency in `figure5Graph`. -/
instance instDecidableRelFigure5GraphAdj : DecidableRel figure5Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable
    ((i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨
      (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
      (i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2) ∨
      (i = 3 ∧ j = 4) ∨ (j = 3 ∧ i = 4) ∨
      (i = 5 ∧ j = 6) ∨ (j = 5 ∧ i = 6)))

private lemma edist_zero_le_two_figure5Graph (w : Fin 7) :
    figure5Graph.edist 0 w ≤ 2 := by
  have h1 : ∀ x : Fin 7, figure5Graph.Adj 0 x → figure5Graph.edist 0 x ≤ 2 := fun x hadj ↦
    le_trans (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj)) (by decide)
  have h2 : ∀ x y : Fin 7, figure5Graph.Adj 0 x → figure5Graph.Adj x y →
      figure5Graph.edist 0 y ≤ 2 := fun x y ha1 ha2 ↦ by
    calc figure5Graph.edist 0 y ≤ figure5Graph.edist 0 x + figure5Graph.edist x y :=
          SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha1, SimpleGraph.edist_eq_one_iff_adj.mpr ha2]
      _ = 2 := rfl
  fin_cases w
  · simp
  · exact h1 1 (by decide)
  · exact h2 1 2 (by decide) (by decide)
  · exact h1 3 (by decide)
  · exact h2 3 4 (by decide) (by decide)
  · exact h1 5 (by decide)
  · exact h2 5 6 (by decide) (by decide)

private lemma connected_figure5Graph : figure5Graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ SimpleGraph.reachable_of_edist_ne_top ?_⟩
  have hle := edist_zero_le_two_figure5Graph w
  intro htop
  rw [htop] at hle
  exact absurd hle (by decide)

/-- The $7$-vertex subdivided-$K_{1,3}$ graph `figure5Graph` is a tree. -/
theorem isTree_figure5Graph : figure5Graph.IsTree where
  connected := connected_figure5Graph
  isAcyclic := by
    intro v₀ c hc
    have htwo : ∀ x : Fin 7, x ∈ c.support →
        ∃ y₁ y₂ : Fin 7, y₁ ≠ y₂ ∧ y₁ ∈ c.support ∧ y₂ ∈ c.support ∧
          figure5Graph.Adj x y₁ ∧ figure5Graph.Adj x y₂ := fun x hx ↦ by
      let c' := c.rotate x hx
      have hc' : c'.IsCycle := hc.rotate hx
      exact ⟨c'.snd, c'.penultimate, hc'.snd_ne_penultimate,
        (c.mem_support_rotate_iff x hx).mp (c'.getVert_mem_support 1),
        (c.mem_support_rotate_iff x hx).mp (c'.getVert_mem_support (c'.length - 1)),
        c'.adj_snd hc'.not_nil, (c'.adj_penultimate hc'.not_nil).symm⟩
    have hdeg1 : ∀ (x u : Fin 7),
        (∀ y : Fin 7, figure5Graph.Adj x y → y = u) → x ∉ c.support :=
      fun x u honly hx ↦ by
        obtain ⟨y₁, y₂, hne, _, _, ha1, ha2⟩ := htwo x hx
        exact hne ((honly y₁ ha1).trans (honly y₂ ha2).symm)
    have hn2 : (2 : Fin 7) ∉ c.support :=
      hdeg1 2 1 fun y hy ↦ by fin_cases y <;> revert hy <;> decide
    have hn4 : (4 : Fin 7) ∉ c.support :=
      hdeg1 4 3 fun y hy ↦ by fin_cases y <;> revert hy <;> decide
    have hn6 : (6 : Fin 7) ∉ c.support :=
      hdeg1 6 5 fun y hy ↦ by fin_cases y <;> revert hy <;> decide
    have harm : ∀ (x leaf : Fin 7), leaf ∉ c.support →
        (∀ y : Fin 7, figure5Graph.Adj x y → y = 0 ∨ y = leaf) → x ∉ c.support :=
      fun x leaf hnl honly hx ↦ by
        obtain ⟨y₁, y₂, hne, hy1, hy2, ha1, ha2⟩ := htwo x hx
        have he1 : y₁ = 0 := (honly y₁ ha1).resolve_right fun hl ↦ hnl (hl ▸ hy1)
        have he2 : y₂ = 0 := (honly y₂ ha2).resolve_right fun hl ↦ hnl (hl ▸ hy2)
        exact hne (he1.trans he2.symm)
    have hn1 : (1 : Fin 7) ∉ c.support :=
      harm 1 2 hn2 fun y hy ↦ by fin_cases y <;> revert hy <;> decide
    have hn3 : (3 : Fin 7) ∉ c.support :=
      harm 3 4 hn4 fun y hy ↦ by fin_cases y <;> revert hy <;> decide
    have hn5 : (5 : Fin 7) ∉ c.support :=
      harm 5 6 hn6 fun y hy ↦ by fin_cases y <;> revert hy <;> decide
    have hn0 : (0 : Fin 7) ∉ c.support := fun h0 ↦ by
      obtain ⟨y₁, _, _, hy1, _, ha1, _⟩ := htwo 0 h0
      have h135 : y₁ = 1 ∨ y₁ = 3 ∨ y₁ = 5 := by fin_cases y₁ <;> revert ha1 <;> decide
      rcases h135 with rfl | rfl | rfl
      · exact hn1 hy1
      · exact hn3 hy1
      · exact hn5 hy1
    have hv₀ : v₀ ∈ c.support := c.start_mem_support
    fin_cases v₀ <;> contradiction

/-- The extended diameter of `figure5Graph` is $4$. -/
theorem ediam_figure5Graph : figure5Graph.ediam = 4 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · calc figure5Graph.edist u v ≤ figure5Graph.edist u 0 + figure5Graph.edist 0 v :=
          SimpleGraph.edist_triangle
      _ = figure5Graph.edist 0 u + figure5Graph.edist 0 v := by
          rw [SimpleGraph.edist_comm (u := u) (v := 0)]
      _ ≤ 2 + 2 := add_le_add (edist_zero_le_two_figure5Graph u) (edist_zero_le_two_figure5Graph v)
      _ = 4 := rfl
  · let proj : figure5Graph →g SimpleGraph.pathGraph 5 :=
      { toFun := fun i ↦ match i with
          | 0 => 2
          | 1 => 1
          | 2 => 0
          | 3 => 3
          | 4 => 4
          | 5 => 3
          | 6 => 4
        map_rel' := fun {i j} hadj ↦ by fin_cases i <;> fin_cases j <;> revert hadj <;> decide }
    have h4 : (4 : ℕ∞) ≤ (SimpleGraph.pathGraph 5).edist (proj 2) (proj 4) := by
      simpa [proj] using sub_le_edist_pathGraph (0 : Fin 5) (4 : Fin 5)
    exact le_trans h4 (le_trans (proj.edist_le 2 4) SimpleGraph.edist_le_ediam)

/-- The `ℕ`-valued diameter of `figure5Graph` is $4$. -/
theorem diam_figure5Graph : figure5Graph.diam = 4 :=
  diam_eq_of_ediam_eq_natCast ediam_figure5Graph

end SubdividedClawModel

/-! ### 2. Divisor Adjacency for $p^\alpha q$ ($\alpha \le 3$) and Explicit Tree Isomorphisms -/

section ExplicitTreeIsomorphisms

private lemma prime_pow_le_three_mul_prime_one_way_iff {p q a₁ b₁ a₂ b₂ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha₂3 : a₂ ≤ 3) (hb₁1 : b₁ ≤ 1) (hb₂1 : b₂ ≤ 1)
    (hne₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) :
    (p ^ a₁ * q ^ b₁ ∣ p ^ a₂ * q ^ b₂ ∧ p ^ a₁ * q ^ b₁ < p ^ a₂ * q ^ b₂ ∧
        Nat.cyclicElementOrderSum (p ^ a₁ * q ^ b₁) ∣
          Nat.cyclicElementOrderSum (p ^ a₂ * q ^ b₂)) ↔
      (a₁ = 0 ∧ b₁ = 1 ∧ 1 ≤ a₂ ∧ b₂ = 1) ∨
        (1 ≤ a₁ ∧ b₁ = 0 ∧ a₂ = a₁ ∧ b₂ = 1) ∨
        (1 ≤ a₁ ∧ a₁ < a₂ ∧ b₁ = 0 ∧ b₂ = 1 ∧
          Nat.cyclicElementOrderSum (p ^ a₁) ∣ Nat.cyclicElementOrderSum q) := by
  refine ⟨fun ⟨hdvd, hlt, hpsi⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · have ha_le : a₁ ≤ a₂ := by
      have hp_dvd : p ^ a₁ ∣ p ^ a₂ * q ^ b₂ := dvd_trans (dvd_mul_right _ _) hdvd
      have hc : (p ^ a₁).Coprime (q ^ b₂) := ((Nat.coprime_primes hp hq).mpr hpq).pow a₁ b₂
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hc.dvd_of_dvd_mul_right hp_dvd)
    have hb_le : b₁ ≤ b₂ := by
      have hq_dvd : q ^ b₁ ∣ p ^ a₂ * q ^ b₂ := dvd_trans (dvd_mul_left _ _) hdvd
      have hc : (q ^ b₁).Coprime (p ^ a₂) := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow b₁ a₂
      exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (hc.dvd_of_dvd_mul_left hq_dvd)
    have hstrict : a₁ < a₂ ∨ b₁ < b₂ := by
      by_contra hnot; push Not at hnot
      rw [le_antisymm ha_le hnot.1, le_antisymm hb_le hnot.2] at hlt
      exact hlt.false
    rcases (by omega : (b₁ = 0 ∧ b₂ = 0) ∨ (b₁ = 1 ∧ b₂ = 1) ∨ (b₁ = 0 ∧ b₂ = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have ha₁1 : 1 ≤ a₁ := by omega
      have ha_lt : a₁ < a₂ := hstrict.resolve_right (lt_irrefl _)
      simp only [pow_zero, mul_one, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
      rcases (by omega : (a₁ = 1 ∧ a₂ = 2) ∨ (a₁ = 1 ∧ a₂ = 3) ∨ (a₁ = 2 ∧ a₂ = 3)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hpsi (by decide)
    · have ha_lt : a₁ < a₂ := hstrict.resolve_right (lt_irrefl _)
      rcases eq_or_ne a₁ 0 with rfl | ha₁0
      · exact Or.inl ⟨rfl, rfl, by omega, rfl⟩
      · exfalso
        exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq ha₂3 (by decide)
          (by omega) le_rfl ha_le le_rfl hstrict (Or.inr rfl) hpsi
    · have ha₁1 : 1 ≤ a₁ := by omega
      rcases eq_or_lt_of_le ha_le with rfl | ha_lt
      · exact Or.inr (Or.inl ⟨ha₁1, rfl, rfl, rfl⟩)
      · refine Or.inr (Or.inr ⟨ha₁1, ha_lt, rfl, rfl, ?_⟩)
        simp only [pow_zero, pow_one, mul_one] at hpsi
        rw [show p ^ a₂ * q = p ^ a₂ * q ^ 1 by simp,
          cyclicOrderSum_prime_pow_mul hp hq hpq a₂ 1, pow_one] at hpsi
        have hcop : (Nat.cyclicElementOrderSum (p ^ a₁)).Coprime
            (Nat.cyclicElementOrderSum (p ^ a₂)) := by
          rcases (by omega : (a₁ = 1 ∧ a₂ = 2) ∨ (a₁ = 1 ∧ a₂ = 3) ∨ (a₁ = 2 ∧ a₂ = 3)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using hp.coprime_cyclicElementOrderSum_one_two
          · simpa using hp.coprime_cyclicElementOrderSum_one_three
          · exact hp.coprime_cyclicElementOrderSum_two_three
        exact hcop.dvd_of_dvd_mul_left hpsi
  · rcases hcond with ⟨rfl, rfl, ha₂1, rfl⟩ | ⟨ha₁1, rfl, ha₂_eq, rfl⟩ |
        ⟨ha₁1, ha_lt, rfl, rfl, hdvd_q⟩
    · simp only [pow_zero, pow_one, one_mul]
      refine ⟨dvd_mul_left q (p ^ a₂),
        lt_mul_of_one_lt_left hq.pos (one_lt_pow₀ hp.one_lt (by omega)), ?_⟩
      rw [show p ^ a₂ * q = p ^ a₂ * q ^ 1 by simp,
        cyclicOrderSum_prime_pow_mul hp hq hpq a₂ 1, pow_one]
      exact dvd_mul_left _ _
    · subst a₂
      simp only [pow_zero, pow_one, mul_one]
      refine ⟨dvd_mul_right (p ^ a₁) q, lt_mul_of_one_lt_right (pow_pos hp.pos a₁) hq.one_lt, ?_⟩
      rw [show p ^ a₁ * q = p ^ a₁ * q ^ 1 by simp,
        cyclicOrderSum_prime_pow_mul hp hq hpq a₁ 1, pow_one]
      exact dvd_mul_right _ _
    · simp only [pow_zero, pow_one, mul_one]
      have hlt_pow : p ^ a₁ < p ^ a₂ := Nat.pow_lt_pow_right hp.one_lt ha_lt
      refine ⟨dvd_mul_of_dvd_left (Nat.pow_dvd_pow p ha_lt.le) q,
        lt_trans hlt_pow (lt_mul_of_one_lt_right (pow_pos hp.pos a₂) hq.one_lt), ?_⟩
      rw [show p ^ a₂ * q = p ^ a₂ * q ^ 1 by simp,
        cyclicOrderSum_prime_pow_mul hp hq hpq a₂ 1, pow_one]
      exact dvd_mul_of_dvd_right hdvd_q _

/-- For a finite group $G$ of prime order $p$, $\psi_G$ is isomorphic to the $1$-vertex path graph
`SimpleGraph.pathGraph 1`. -/
noncomputable def psiDivisibilityGraphPrimeIsoPath1 {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p) :
    psiDivisibilityGraph G ≃g SimpleGraph.pathGraph 1 := by
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hG ▸ hp.one_lt)
  have hsub : ∀ u : PsiVertex G, u = topPsiVertex G := fun u ↦ by
    have hdvd : Nat.card u.1 ∣ p := hG ▸ Subgroup.card_subgroup_dvd_card u.1
    have hge2 := two_le_card_psiVertex u
    have heq : Nat.card u.1 = Nat.card G :=
      (((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)).trans hG.symm
    exact Subtype.ext (Subgroup.eq_top_of_card_eq u.1 heq)
  exact
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ topPsiVertex G
      left_inv := fun u ↦ (hsub u).symm
      right_inv := fun i ↦ Subsingleton.elim _ i
      map_rel_iff' := fun {u v} ↦ by
        rw [hsub u, hsub v]
        simp }

/-- For a finite group $G$ of prime order $p$, $\psi_G$ is a tree. -/
theorem isTree_psiDivisibilityGraph_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p) :
    (psiDivisibilityGraph G).IsTree :=
  (psiDivisibilityGraphPrimeIsoPath1 hp hG).isTree_iff.mpr (SimpleGraph.isTree_pathGraph_add_one 0)

private def cpqExp : Fin 3 → ℕ × ℕ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)

private def mkTwoPrimeDivisor {p q α : ℕ} (hp : p.Prime) (hq : q.Prime) (a b : ℕ)
    (ha : a ≤ α) (hb : b ≤ 1) (hne : a ≠ 0 ∨ b ≠ 0) : NontrivialDivisor (p ^ α * q) :=
  have hdvd : p ^ a * q ^ b ∣ p ^ α * q := by
    simpa using mul_dvd_mul (Nat.pow_dvd_pow p ha) (Nat.pow_dvd_pow q hb)
  have hgt1 : 1 < p ^ a * q ^ b := by
    rcases hne with ha0 | hb0
    · exact lt_of_lt_of_le (one_lt_pow₀ hp.one_lt ha0)
        (Nat.le_mul_of_pos_right _ (pow_pos hq.pos b))
    · exact lt_of_lt_of_le (one_lt_pow₀ hq.one_lt hb0)
        (Nat.le_mul_of_pos_left _ (pow_pos hp.pos a))
  ⟨p ^ a * q ^ b, hdvd, hgt1⟩

private lemma mkTwoPrimeDivisor_factorization {p q α : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a b : ℕ) (ha : a ≤ α) (hb : b ≤ 1) (hne : a ≠ 0 ∨ b ≠ 0) :
    (mkTwoPrimeDivisor hp hq a b ha hb hne).1.factorization p = a ∧
      (mkTwoPrimeDivisor hp hq a b ha hb hne).1.factorization q = b := by
  dsimp [mkTwoPrimeDivisor]
  rw [Nat.factorization_mul (pow_pos hp.pos a).ne' (pow_pos hq.pos b).ne']
  exact ⟨by simp [hp.factorization_pow, hq.factorization_pow, hpq.symm],
    by simp [hp.factorization_pow, hq.factorization_pow, hpq]⟩

private lemma drop_third_disj_iff {A₁ B₁ C₁ A₂ B₂ C₂ : Prop} (hC₁ : ¬ C₁) (hC₂ : ¬ C₂) :
    ((A₁ ∨ B₁ ∨ C₁) ∨ (A₂ ∨ B₂ ∨ C₂)) ↔ ((A₁ ∨ B₁) ∨ (A₂ ∨ B₂)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (h0 | h0 | hc) | (h0 | h0 | hc)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h0)
    · exact absurd hc hC₁
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h0)
    · exact absurd hc hC₂
  · rcases h with (h0 | h0) | (h0 | h0)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))

private lemma cpq_pair_adj_iff (i j : Fin 3) :
    (SimpleGraph.pathGraph 3).Adj i j ↔
      (((cpqExp i).1 = 0 ∧ (cpqExp i).2 = 1 ∧ 1 ≤ (cpqExp j).1 ∧ (cpqExp j).2 = 1) ∨
        (1 ≤ (cpqExp i).1 ∧ (cpqExp i).2 = 0 ∧
          (cpqExp j).1 = (cpqExp i).1 ∧ (cpqExp j).2 = 1)) ∨
      (((cpqExp j).1 = 0 ∧ (cpqExp j).2 = 1 ∧ 1 ≤ (cpqExp i).1 ∧ (cpqExp i).2 = 1) ∨
        (1 ≤ (cpqExp j).1 ∧ (cpqExp j).2 = 0 ∧
          (cpqExp i).1 = (cpqExp j).1 ∧ (cpqExp i).2 = 1)) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit graph isomorphism from `cyclicDivisorPsiGraph (p * q)` ($p \ne q$ primes) to
`SimpleGraph.pathGraph 3` mapping $(p, pq, q)$ to $(0, 1, 2)$. -/
def divisorGraphCPQIsoPath3 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cyclicDivisorPsiGraph (p * q) ≃g SimpleGraph.pathGraph 3 := by
  have hb : ∀ k : Fin 3, (cpqExp k).1 ≤ 1 ∧ (cpqExp k).2 ≤ 1 ∧
      ((cpqExp k).1 ≠ 0 ∨ (cpqExp k).2 ≠ 0) := fun k ↦ by fin_cases k <;> decide
  let toV : Fin 3 → NontrivialDivisor (p * q) := fun i ↦
    let v := mkTwoPrimeDivisor hp hq (cpqExp i).1 (cpqExp i).2 (hb i).1 (hb i).2.1 (hb i).2.2
    ⟨v.1, by simpa using v.2.1, v.2.2⟩
  let fromV : NontrivialDivisor (p * q) → Fin 3 := fun d ↦
    match d.1.factorization p, d.1.factorization q with
    | _, 0 => 0
    | 0, _ => 2
    | _, _ => 1
  have hleft : Function.LeftInverse fromV toV := fun i ↦ by
    obtain ⟨hfp, hfq⟩ := mkTwoPrimeDivisor_factorization hp hq hpq (cpqExp i).1 (cpqExp i).2
      (hb i).1 (hb i).2.1 (hb i).2.2
    dsimp [fromV, toV]
    rw [hfp, hfq]
    fin_cases i <;> rfl
  have hright : Function.RightInverse fromV toV := fun d ↦ by
    let hd' : NontrivialDivisor (p ^ 1 * q ^ 1) := ⟨d.1, by simpa using d.2.1, d.2.2⟩
    obtain ⟨a, b, ha1, hb1, hab, hd_eq, hfp, hfq⟩ :=
      nontrivialDivisor_prime_pow_mul_eq hp hq hpq hd'
    have hfp' : d.1.factorization p = a := hfp
    have hfq' : d.1.factorization q = b := hfq
    have hd_eq' : d.1 = p ^ a * q ^ b := hd_eq
    apply Subtype.ext
    dsimp [fromV]
    rw [hfp', hfq']
    rcases (by omega : (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [toV, mkTwoPrimeDivisor, cpqExp, hd_eq']
  refine
    ({ toFun := toV
       invFun := fromV
       left_inv := hleft
       right_inv := hright
       map_rel_iff' := fun {i j} ↦ ?_ } :
      SimpleGraph.pathGraph 3 ≃g cyclicDivisorPsiGraph (p * q)).symm
  change (cyclicDivisorPsiGraph (p * q)).Adj (toV i) (toV j) ↔ (SimpleGraph.pathGraph 3).Adj i j
  rw [cyclicDivisorPsiGraph_adj]
  dsimp [toV, mkTwoPrimeDivisor]
  rw [prime_pow_le_three_mul_prime_one_way_iff hp hq hpq
      (le_trans (hb j).1 (by decide)) (hb i).2.1 (hb j).2.1 (hb i).2.2,
    prime_pow_le_three_mul_prime_one_way_iff hp hq hpq
      (le_trans (hb i).1 (by decide)) (hb j).2.1 (hb i).2.1 (hb j).2.2,
    cpq_pair_adj_iff i j]
  exact drop_third_disj_iff
    (fun ⟨_, hlt, _⟩ ↦ by have := (hb j).1; omega)
    (fun ⟨_, hlt, _⟩ ↦ by have := (hb i).1; omega)

/-- The inverse of `divisorGraphCPQIsoPath3` maps `(0, 1, 2)` to the divisors $(p, pq, q)$. -/
theorem divisorGraphCPQIsoPath3_symm_vals {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((divisorGraphCPQIsoPath3 hp hq hpq).symm 0).1 = p ∧
      ((divisorGraphCPQIsoPath3 hp hq hpq).symm 1).1 = p * q ∧
      ((divisorGraphCPQIsoPath3 hp hq hpq).symm 2).1 = q := by
  simp [divisorGraphCPQIsoPath3, mkTwoPrimeDivisor, cpqExp]

/-- For distinct primes $p \ne q$ and a finite cyclic group $G$ of order $p q$, $\psi_G$ is
isomorphic to `SimpleGraph.pathGraph 3`. -/
noncomputable def psiDivisibilityGraphCPQIsoPath3 {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p * q) :
    psiDivisibilityGraph G ≃g SimpleGraph.pathGraph 3 :=
  (cyclicPsiDivisibilityGraphIso hG).trans (divisorGraphCPQIsoPath3 hp hq hpq)

/-- For distinct primes $p \ne q$ and a finite cyclic group $G$ of order $p q$, $\psi_G$ is a
tree. -/
theorem isTree_psiDivisibilityGraph_pq {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p * q) :
    (psiDivisibilityGraph G).IsTree :=
  (psiDivisibilityGraphCPQIsoPath3 hp hq hpq hG).isTree_iff.mpr
    (SimpleGraph.isTree_pathGraph_add_one 2)

private def cp2qExp : Fin 5 → ℕ × ℕ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (2, 1)
  | 4 => (2, 0)

private lemma cp2q_path_adj_iff (i j : Fin 5) :
    (SimpleGraph.pathGraph 5).Adj i j ↔
      (((cp2qExp i).1 = 0 ∧ (cp2qExp i).2 = 1 ∧ 1 ≤ (cp2qExp j).1 ∧ (cp2qExp j).2 = 1) ∨
        (1 ≤ (cp2qExp i).1 ∧ (cp2qExp i).2 = 0 ∧
          (cp2qExp j).1 = (cp2qExp i).1 ∧ (cp2qExp j).2 = 1)) ∨
      (((cp2qExp j).1 = 0 ∧ (cp2qExp j).2 = 1 ∧ 1 ≤ (cp2qExp i).1 ∧ (cp2qExp i).2 = 1) ∨
        (1 ≤ (cp2qExp j).1 ∧ (cp2qExp j).2 = 0 ∧
          (cp2qExp i).1 = (cp2qExp j).1 ∧ (cp2qExp i).2 = 1)) := by
  fin_cases i <;> fin_cases j <;> decide

private def cp2qToDivisor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Fin 5 → NontrivialDivisor (p ^ 2 * q) := fun i ↦
  have hb : (cp2qExp i).1 ≤ 2 ∧ (cp2qExp i).2 ≤ 1 ∧
      ((cp2qExp i).1 ≠ 0 ∨ (cp2qExp i).2 ≠ 0) := by fin_cases i <;> decide
  mkTwoPrimeDivisor hp hq (cp2qExp i).1 (cp2qExp i).2 hb.1 hb.2.1 hb.2.2

private def cp2qFromDivisor (p q : ℕ) (d : NontrivialDivisor (p ^ 2 * q)) : Fin 5 :=
  match d.1.factorization p, d.1.factorization q with
  | 1, 0 => 0
  | 1, _ => 1
  | 0, _ => 2
  | _, 0 => 4
  | _, _ => 3

private lemma cp2qEquiv_left_right {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Function.LeftInverse (cp2qFromDivisor p q) (cp2qToDivisor hp hq) ∧
      Function.RightInverse (cp2qFromDivisor p q) (cp2qToDivisor hp hq) := by
  have hb : ∀ k : Fin 5, (cp2qExp k).1 ≤ 2 ∧ (cp2qExp k).2 ≤ 1 ∧
      ((cp2qExp k).1 ≠ 0 ∨ (cp2qExp k).2 ≠ 0) := fun k ↦ by fin_cases k <;> decide
  refine ⟨fun i ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨hfp, hfq⟩ := mkTwoPrimeDivisor_factorization hp hq hpq (cp2qExp i).1 (cp2qExp i).2
      (hb i).1 (hb i).2.1 (hb i).2.2
    dsimp [cp2qFromDivisor, cp2qToDivisor]
    rw [hfp, hfq]
    fin_cases i <;> rfl
  · let hd' : NontrivialDivisor (p ^ 2 * q ^ 1) := ⟨d.1, by simpa using d.2.1, d.2.2⟩
    obtain ⟨a, b, ha2, hb1, hab, hd_eq, hfp, hfq⟩ :=
      nontrivialDivisor_prime_pow_mul_eq hp hq hpq hd'
    have hfp' : d.1.factorization p = a := hfp
    have hfq' : d.1.factorization q = b := hfq
    have hd_eq' : d.1 = p ^ a * q ^ b := hd_eq
    apply Subtype.ext
    dsimp [cp2qFromDivisor]
    rw [hfp', hfq']
    rcases (by omega : (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) ∨
        (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 0)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [cp2qToDivisor, mkTwoPrimeDivisor, cp2qExp, hd_eq']

/-- Explicit graph isomorphism from `cyclicDivisorPsiGraph (p ^ 2 * q)` ($p \ne q$ primes with
$\psi(p) \nmid \psi(q)$) to `SimpleGraph.pathGraph 5` along $(p, pq, q, p^2 q, p^2)$. -/
def divisorGraphCP2QIsoPath5 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hndvd : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q)) :
    cyclicDivisorPsiGraph (p ^ 2 * q) ≃g SimpleGraph.pathGraph 5 := by
  obtain ⟨hleft, hright⟩ := cp2qEquiv_left_right hp hq hpq
  refine
    ({ toFun := cp2qToDivisor hp hq
       invFun := cp2qFromDivisor p q
       left_inv := hleft
       right_inv := hright
       map_rel_iff' := fun {i j} ↦ ?_ } :
      SimpleGraph.pathGraph 5 ≃g cyclicDivisorPsiGraph (p ^ 2 * q)).symm
  have hb : ∀ k : Fin 5, (cp2qExp k).1 ≤ 2 ∧ (cp2qExp k).2 ≤ 1 ∧
      ((cp2qExp k).1 ≠ 0 ∨ (cp2qExp k).2 ≠ 0) := fun k ↦ by fin_cases k <;> decide
  change (cyclicDivisorPsiGraph (p ^ 2 * q)).Adj (cp2qToDivisor hp hq i) (cp2qToDivisor hp hq j) ↔
    (SimpleGraph.pathGraph 5).Adj i j
  rw [cyclicDivisorPsiGraph_adj]
  dsimp [cp2qToDivisor, mkTwoPrimeDivisor]
  rw [prime_pow_le_three_mul_prime_one_way_iff hp hq hpq
      (le_trans (hb j).1 (by decide)) (hb i).2.1 (hb j).2.1 (hb i).2.2,
    prime_pow_le_three_mul_prime_one_way_iff hp hq hpq
      (le_trans (hb i).1 (by decide)) (hb j).2.1 (hb i).2.1 (hb j).2.2,
    cp2q_path_adj_iff i j]
  have hno_cross : ∀ u v : Fin 5,
      ¬ (1 ≤ (cp2qExp u).1 ∧ (cp2qExp u).1 < (cp2qExp v).1 ∧
        (cp2qExp u).2 = 0 ∧ (cp2qExp v).2 = 1 ∧
        Nat.cyclicElementOrderSum (p ^ (cp2qExp u).1) ∣ Nat.cyclicElementOrderSum q) := by
    intro u v ⟨hu1, huv, _, _, hd⟩
    have hv2 := (hb v).1
    have hu_eq : (cp2qExp u).1 = 1 := by omega
    rw [hu_eq, pow_one] at hd
    exact hndvd hd
  exact drop_third_disj_iff (hno_cross i j) (hno_cross j i)

/-- The inverse of `divisorGraphCP2QIsoPath5` maps `(0, 1, 2, 3, 4)` to the divisors
$(p, pq, q, p^2 q, p^2)$. -/
theorem divisorGraphCP2QIsoPath5_symm_vals {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hndvd : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q)) :
    ((divisorGraphCP2QIsoPath5 hp hq hpq hndvd).symm 0).1 = p ∧
      ((divisorGraphCP2QIsoPath5 hp hq hpq hndvd).symm 1).1 = p * q ∧
      ((divisorGraphCP2QIsoPath5 hp hq hpq hndvd).symm 2).1 = q ∧
      ((divisorGraphCP2QIsoPath5 hp hq hpq hndvd).symm 3).1 = p ^ 2 * q ∧
      ((divisorGraphCP2QIsoPath5 hp hq hpq hndvd).symm 4).1 = p ^ 2 := by
  simp [divisorGraphCP2QIsoPath5, cp2qToDivisor, mkTwoPrimeDivisor, cp2qExp]

/-- For distinct primes $p \ne q$ with $\psi(p) \nmid \psi(q)$ and a finite cyclic group $G$ of
order $p^2 q$, $\psi_G$ is isomorphic to `SimpleGraph.pathGraph 5`. -/
noncomputable def psiDivisibilityGraphCP2QIsoPath5 {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 2 * q)
    (hndvd : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q)) :
    psiDivisibilityGraph G ≃g SimpleGraph.pathGraph 5 :=
  (cyclicPsiDivisibilityGraphIso hG).trans (divisorGraphCP2QIsoPath5 hp hq hpq hndvd)

/-- For distinct primes $p \ne q$ with $\psi(p) \nmid \psi(q)$ and a finite cyclic group $G$ of
order $p^2 q$, $\psi_G$ is a tree. -/
theorem isTree_psiDivisibilityGraph_p2q {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 2 * q)
    (hndvd : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q)) :
    (psiDivisibilityGraph G).IsTree :=
  (psiDivisibilityGraphCP2QIsoPath5 hp hq hpq hG hndvd).isTree_iff.mpr
    (SimpleGraph.isTree_pathGraph_add_one 4)

private def figure5Exp : Fin 7 → ℕ × ℕ
  | 0 => (0, 1)
  | 1 => (1, 1)
  | 2 => (1, 0)
  | 3 => (2, 1)
  | 4 => (2, 0)
  | 5 => (3, 1)
  | 6 => (3, 0)

private lemma figure5_pair_adj_iff (i j : Fin 7) :
    figure5Graph.Adj i j ↔
      (((figure5Exp i).1 = 0 ∧ (figure5Exp i).2 = 1 ∧ 1 ≤ (figure5Exp j).1 ∧ (figure5Exp j).2 = 1) ∨
        (1 ≤ (figure5Exp i).1 ∧ (figure5Exp i).2 = 0 ∧
          (figure5Exp j).1 = (figure5Exp i).1 ∧ (figure5Exp j).2 = 1)) ∨
      (((figure5Exp j).1 = 0 ∧ (figure5Exp j).2 = 1 ∧ 1 ≤ (figure5Exp i).1 ∧ (figure5Exp i).2 = 1) ∨
        (1 ≤ (figure5Exp j).1 ∧ (figure5Exp j).2 = 0 ∧
          (figure5Exp i).1 = (figure5Exp j).1 ∧ (figure5Exp i).2 = 1)) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit graph isomorphism from `cyclicDivisorPsiGraph (p ^ 3 * q)` ($p \ne q$ primes with
$\psi(p) \nmid \psi(q)$ and $\psi(p^2) \nmid \psi(q)$) to `figure5Graph`, mapping hub `0` to $q$
and arms `(1, 2)`, `(3, 4)`, `(5, 6)` to $(pq, p)$, $(p^2 q, p^2)$, and $(p^3 q, p^3)$. -/
def divisorGraphCP3QIsoFigure5 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hndvd1 : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q))
    (hndvd2 : ¬ (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q)) :
    cyclicDivisorPsiGraph (p ^ 3 * q) ≃g figure5Graph := by
  have hb : ∀ k : Fin 7, (figure5Exp k).1 ≤ 3 ∧ (figure5Exp k).2 ≤ 1 ∧
      ((figure5Exp k).1 ≠ 0 ∨ (figure5Exp k).2 ≠ 0) := fun k ↦ by fin_cases k <;> decide
  let toV : Fin 7 → NontrivialDivisor (p ^ 3 * q) := fun i ↦
    mkTwoPrimeDivisor hp hq (figure5Exp i).1 (figure5Exp i).2 (hb i).1 (hb i).2.1 (hb i).2.2
  let fromV : NontrivialDivisor (p ^ 3 * q) → Fin 7 := fun d ↦
    match d.1.factorization p, d.1.factorization q with
    | 0, _ => 0
    | 1, 0 => 2
    | 1, _ => 1
    | 2, 0 => 4
    | 2, _ => 3
    | _, 0 => 6
    | _, _ => 5
  have hleft : Function.LeftInverse fromV toV := fun i ↦ by
    obtain ⟨hfp, hfq⟩ := mkTwoPrimeDivisor_factorization hp hq hpq (figure5Exp i).1 (figure5Exp i).2
      (hb i).1 (hb i).2.1 (hb i).2.2
    dsimp [fromV, toV]
    rw [hfp, hfq]
    fin_cases i <;> rfl
  have hright : Function.RightInverse fromV toV := fun d ↦ by
    let hd' : NontrivialDivisor (p ^ 3 * q ^ 1) := ⟨d.1, by simpa using d.2.1, d.2.2⟩
    obtain ⟨a, b, ha3, hb1, hab, hd_eq, hfp, hfq⟩ :=
      nontrivialDivisor_prime_pow_mul_eq hp hq hpq hd'
    have hfp' : d.1.factorization p = a := hfp
    have hfq' : d.1.factorization q = b := hfq
    have hd_eq' : d.1 = p ^ a * q ^ b := hd_eq
    apply Subtype.ext
    dsimp [fromV]
    rw [hfp', hfq']
    rcases (by omega : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
        (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 0)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [toV, mkTwoPrimeDivisor, figure5Exp, hd_eq']
  refine
    ({ toFun := toV
       invFun := fromV
       left_inv := hleft
       right_inv := hright
       map_rel_iff' := fun {i j} ↦ ?_ } :
      figure5Graph ≃g cyclicDivisorPsiGraph (p ^ 3 * q)).symm
  change (cyclicDivisorPsiGraph (p ^ 3 * q)).Adj (toV i) (toV j) ↔ figure5Graph.Adj i j
  rw [cyclicDivisorPsiGraph_adj]
  dsimp [toV, mkTwoPrimeDivisor]
  rw [prime_pow_le_three_mul_prime_one_way_iff hp hq hpq
      (hb j).1 (hb i).2.1 (hb j).2.1 (hb i).2.2,
    prime_pow_le_three_mul_prime_one_way_iff hp hq hpq
      (hb i).1 (hb j).2.1 (hb i).2.1 (hb j).2.2,
    figure5_pair_adj_iff i j]
  have hno_cross : ∀ u v : Fin 7,
      ¬ (1 ≤ (figure5Exp u).1 ∧ (figure5Exp u).1 < (figure5Exp v).1 ∧
        (figure5Exp u).2 = 0 ∧ (figure5Exp v).2 = 1 ∧
        Nat.cyclicElementOrderSum (p ^ (figure5Exp u).1) ∣ Nat.cyclicElementOrderSum q) := by
    intro u v ⟨hu1, huv, _, _, hd⟩
    have hv3 := (hb v).1
    rcases (by omega : (figure5Exp u).1 = 1 ∨ (figure5Exp u).1 = 2) with hu | hu
    · rw [hu, pow_one] at hd
      exact hndvd1 hd
    · rw [hu] at hd
      exact hndvd2 hd
  exact drop_third_disj_iff (hno_cross i j) (hno_cross j i)

/-- The inverse of `divisorGraphCP3QIsoFigure5` maps hub `0` to $q$ and arms `(1, 2)`, `(3, 4)`,
`(5, 6)` to $(pq, p)$, $(p^2 q, p^2)$, and $(p^3 q, p^3)$. -/
theorem divisorGraphCP3QIsoFigure5_symm_vals {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hndvd1 : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q))
    (hndvd2 : ¬ (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q)) :
    ((divisorGraphCP3QIsoFigure5 hp hq hpq hndvd1 hndvd2).symm 0).1 = q ∧
      ((divisorGraphCP3QIsoFigure5 hp hq hpq hndvd1 hndvd2).symm 1).1 = p * q ∧
      ((divisorGraphCP3QIsoFigure5 hp hq hpq hndvd1 hndvd2).symm 2).1 = p ∧
      ((divisorGraphCP3QIsoFigure5 hp hq hpq hndvd1 hndvd2).symm 3).1 = p ^ 2 * q ∧
      ((divisorGraphCP3QIsoFigure5 hp hq hpq hndvd1 hndvd2).symm 4).1 = p ^ 2 ∧
      ((divisorGraphCP3QIsoFigure5 hp hq hpq hndvd1 hndvd2).symm 5).1 = p ^ 3 * q ∧
      ((divisorGraphCP3QIsoFigure5 hp hq hpq hndvd1 hndvd2).symm 6).1 = p ^ 3 := by
  simp [divisorGraphCP3QIsoFigure5, mkTwoPrimeDivisor, figure5Exp]

/-- For distinct primes $p \ne q$ with $\psi(p) \nmid \psi(q)$ and $\psi(p^2) \nmid \psi(q)$ and a
finite cyclic group $G$ of order $p^3 q$, $\psi_G$ is isomorphic to `figure5Graph`. -/
noncomputable def psiDivisibilityGraphCP3QIsoFigure5 {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 3 * q)
    (hndvd1 : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q))
    (hndvd2 : ¬ (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q)) :
    psiDivisibilityGraph G ≃g figure5Graph :=
  (cyclicPsiDivisibilityGraphIso hG).trans (divisorGraphCP3QIsoFigure5 hp hq hpq hndvd1 hndvd2)

/-- For distinct primes $p \ne q$ with $\psi(p) \nmid \psi(q)$ and $\psi(p^2) \nmid \psi(q)$ and a
finite cyclic group $G$ of order $p^3 q$, $\psi_G$ is a tree. -/
theorem isTree_psiDivisibilityGraph_p3q {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 3 * q)
    (hndvd1 : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q))
    (hndvd2 : ¬ (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q)) :
    (psiDivisibilityGraph G).IsTree :=
  (psiDivisibilityGraphCP3QIsoFigure5 hp hq hpq hG hndvd1 hndvd2).isTree_iff.mpr
    isTree_figure5Graph

end ExplicitTreeIsomorphisms

/-! ### 3. Tree Classification for Finite Cyclic Groups -/

section TreeClassification

private lemma not_connected_of_isolated_and_ne {V : Type*} {Γ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hiso : ∀ w : V, ¬ Γ.Adj u w) : ¬ Γ.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact hne rfl
  | @cons _ b _ hadj _ => exact hiso b hadj

private lemma not_connected_psiDivisibilityGraph_prime_pow_two_le_twelve
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {p α : ℕ}
    (hp : p.Prime) (hα2 : 2 ≤ α) (hα12 : α ≤ 12) (hG : Nat.card G = p ^ α) :
    ¬ (psiDivisibilityGraph G).Connected := by
  rw [(cyclicPsiDivisibilityGraphIso hG).connected_iff]
  let v₁ : NontrivialDivisor (p ^ α) := ⟨p, by simpa using Nat.pow_dvd_pow p (by omega : 1 ≤ α),
    hp.one_lt⟩
  have hisolated_pow : ∀ {β : ℕ} (hβ2 : 2 ≤ β) (hβα : β ≤ α),
      (∀ γ : ℕ, 1 ≤ γ → γ ≤ α → γ ≠ β →
        ¬ (2 * β + 1 ∣ 2 * γ + 1 ∨ 2 * γ + 1 ∣ 2 * β + 1)) →
      ¬ (cyclicDivisorPsiGraph (p ^ α)).Connected := by
    intro β hβ2 hβα hno_odd
    let u : NontrivialDivisor (p ^ α) :=
      ⟨p ^ β, Nat.pow_dvd_pow p hβα, one_lt_pow₀ hp.one_lt (by omega)⟩
    have hne : u ≠ v₁ := fun h ↦ by
      have hv : p ^ β = p ^ 1 := by simpa [u, v₁] using congrArg Subtype.val h
      have hβ1 := Nat.pow_right_injective hp.two_le hv
      omega
    refine not_connected_of_isolated_and_ne hne fun w hadj ↦ ?_
    obtain ⟨γ, hγ1, hγα, hw_eq, _⟩ := nontrivialDivisor_prime_pow_eq hp w
    have hγne : γ ≠ β := fun hγβ ↦ by
      subst hγβ
      exact (cyclicDivisorPsiGraph (p ^ α)).ne_of_adj hadj (Subtype.ext hw_eq.symm)
    rw [cyclicDivisorPsiGraph_adj] at hadj
    rcases hadj with ⟨_, _, hpsi⟩ | ⟨_, _, hpsi⟩
    · dsimp [u] at hpsi
      rw [hw_eq, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
      exact hno_odd γ hγ1 hγα hγne (Or.inl hpsi)
    · dsimp [u] at hpsi
      rw [hw_eq, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
      exact hno_odd γ hγ1 hγα hγne (Or.inr hpsi)
  by_cases hα6 : α ≤ 6
  · exact hisolated_pow le_rfl hα2 fun γ hγ1 hγα hγne ↦ by
      have hγ6 : γ ≤ 6 := le_trans hγα hα6
      clear * - hγ1 hγ6 hγne
      interval_cases γ <;> revert hγne <;> decide
  · exact hisolated_pow (β := 5) (by decide) (by omega) fun γ hγ1 hγα hγne ↦ by
      have hγ12 : γ ≤ 12 := le_trans hγα hα12
      clear * - hγ1 hγ12 hγne
      interval_cases γ <;> revert hγne <;> decide

/-- For any finite cyclic group $G$, the $\psi$-divisibility graph $\psi_G$ is a tree if and only
if one of the following four conditions holds:
1. $|G| = p$ for a prime $p$;
2. $|G| = p q$ for distinct primes $p \ne q$;
3. $|G| = p^2 q$ for distinct primes $p \ne q$ with $\psi(p) \nmid \psi(q)$;
4. $|G| = p^3 q$ for distinct primes $p \ne q$ with $\psi(p) \nmid \psi(q)$ and
   $\psi(p^2) \nmid \psi(q)$. -/
theorem isTree_psiDivisibilityGraph_iff (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    (psiDivisibilityGraph G).IsTree ↔
      (∃ p, p.Prime ∧ Nat.card G = p) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 2 * q ∧
          ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q)) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ∧
          ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q) ∧
          ¬ (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q)) := by
  refine ⟨fun hTree ↦ ?_, fun hcond ↦ ?_⟩
  · rcases (isAcyclic_psiDivisibilityGraph_iff G).mp hTree.isAcyclic with
      h1 | ⟨p, α, hp, hα1, hα12, hG⟩ | ⟨p, q, hp, hq, hpq, hsub⟩
    · exfalso
      have hnt : Nontrivial G := (nonempty_psiVertex_iff G).mp hTree.connected.nonempty
      have hgt1 : 1 < Nat.card G := Finite.one_lt_card
      omega
    · rcases eq_or_lt_of_le hα1 with rfl | hα_gt1
      · exact Or.inl ⟨p, hp, by simpa using hG⟩
      · exfalso
        exact not_connected_psiDivisibilityGraph_prime_pow_two_le_twelve hp hα_gt1 hα12 hG
          hTree.connected
    · rcases hsub with hG | ⟨hG, hndvd⟩ | ⟨hG, hndvd1, hndvd2⟩
      · exact Or.inr (Or.inl ⟨p, q, hp, hq, hpq, hG⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, hpq, hG, hndvd⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨p, q, hp, hq, hpq, hG, hndvd1, hndvd2⟩))
  · rcases hcond with
      ⟨p, hp, hG⟩ | ⟨p, q, hp, hq, hpq, hG⟩ | ⟨p, q, hp, hq, hpq, hG, hndvd⟩ |
        ⟨p, q, hp, hq, hpq, hG, hndvd1, hndvd2⟩
    · exact isTree_psiDivisibilityGraph_prime hp hG
    · exact isTree_psiDivisibilityGraph_pq hp hq hpq hG
    · exact isTree_psiDivisibilityGraph_p2q hp hq hpq hG hndvd
    · exact isTree_psiDivisibilityGraph_p3q hp hq hpq hG hndvd1 hndvd2

end TreeClassification

/-! ### 4. Exact Diameter Results ($2$, $4$, and $3$) -/

section ExactDiameters

/-- For any finite cyclic group $G$ of squarefree order with at least two distinct prime factors,
the extended diameter of $\psi_G$ is $2$. -/
theorem ediam_psiDivisibilityGraph_eq_two_of_squarefree {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hπ : 2 ≤ (Nat.card G).primeFactors.card) (hsq : Squarefree (Nat.card G)) :
    (psiDivisibilityGraph G).ediam = 2 := by
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Nat.card G).primeFactors.card)
  have h_er_pos : 0 < ((Nat.card G).primeFactors.erase p).card := by
    rw [Finset.card_erase_of_mem hp_mem]
    omega
  obtain ⟨q, hq_er⟩ := Finset.card_pos.mp h_er_pos
  have hqp : q ≠ p := (Finset.mem_erase.mp hq_er).1
  have hq_mem : q ∈ (Nat.card G).primeFactors := Finset.mem_of_mem_erase hq_er
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
  have hq_dvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq_mem
  have hgt1 : 1 < Nat.card G := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hp_dvd)
  have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
  have hpsi_div : Group.IsPsiDivisible G := Group.IsPsiDivisible.of_isCyclic_squarefree hsq
  have hecc : (psiDivisibilityGraph G).eccent (topPsiVertex G) ≤ 1 := by
    rw [SimpleGraph.eccent_le_one_iff]
    intro v hv
    have hlt : v.1 < (⊤ : Subgroup G) :=
      lt_of_le_of_ne le_top fun htop ↦ hv (Subtype.ext htop.symm)
    refine Or.inr ⟨hlt, ?_⟩
    have htop_sum : Monoid.elementOrderSum (⊤ : Subgroup G) = Monoid.elementOrderSum G :=
      Monoid.elementOrderSum_congr Subgroup.topEquiv
    rw [coe_topPsiVertex, htop_sum]
    exact (Group.isPsiDivisible_iff G).mp hpsi_div v.1
  have hle2 : (psiDivisibilityGraph G).ediam ≤ 2 := by
    calc (psiDivisibilityGraph G).ediam ≤ 2 * (psiDivisibilityGraph G).eccent (topPsiVertex G) :=
          SimpleGraph.ediam_le_two_mul_eccent (topPsiVertex G)
      _ = (psiDivisibilityGraph G).eccent (topPsiVertex G) +
            (psiDivisibilityGraph G).eccent (topPsiVertex G) := two_mul _
      _ ≤ 1 + 1 := add_le_add hecc hecc
      _ = 2 := rfl
  have hge2 : (2 : ℕ∞) ≤ (psiDivisibilityGraph G).ediam := by
    let iso := cyclicPsiDivisibilityGraphIso (rfl : Nat.card G = Nat.card G)
    rw [iso_ediam_eq iso]
    let vp : NontrivialDivisor (Nat.card G) := ⟨p, hp_dvd, hp.one_lt⟩
    let vq : NontrivialDivisor (Nat.card G) := ⟨q, hq_dvd, hq.one_lt⟩
    have hne : vp ≠ vq := fun h ↦ hqp.symm (congrArg Subtype.val h)
    have hnadj : ¬ (cyclicDivisorPsiGraph (Nat.card G)).Adj vp vq := by
      rw [cyclicDivisorPsiGraph_adj]
      rintro (⟨hd, _, _⟩ | ⟨hd, _, _⟩)
      · exact hqp ((hq.dvd_iff_eq hp.ne_one).mp hd)
      · exact hqp.symm ((hp.dvd_iff_eq hq.ne_one).mp hd)
    have hnle1 : ¬ (cyclicDivisorPsiGraph (Nat.card G)).edist vp vq ≤ 1 := by
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
      exact not_or.mpr ⟨hnadj, hne⟩
    have hdist2 : (2 : ℕ∞) ≤ (cyclicDivisorPsiGraph (Nat.card G)).edist vp vq := by
      cases hed : (cyclicDivisorPsiGraph (Nat.card G)).edist vp vq with
      | top => exact le_top
      | coe k =>
        rw [hed] at hnle1
        norm_cast at hnle1 ⊢
        omega
    exact le_trans hdist2 SimpleGraph.edist_le_ediam
  exact le_antisymm hle2 hge2

/-- For any finite cyclic group $G$ of squarefree order with at least two distinct prime factors,
the `ℕ`-valued diameter of $\psi_G$ is $2$. -/
theorem diam_psiDivisibilityGraph_eq_two_of_squarefree {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hπ : 2 ≤ (Nat.card G).primeFactors.card) (hsq : Squarefree (Nat.card G)) :
    (psiDivisibilityGraph G).diam = 2 :=
  diam_eq_of_ediam_eq_natCast (ediam_psiDivisibilityGraph_eq_two_of_squarefree hπ hsq)

/-- For distinct primes $p \ne q$ with $\psi(p) \nmid \psi(q)$ and $\psi(p^2) \nmid \psi(q)$ and a
finite cyclic group $G$ of order $p^3 q$, the extended diameter of $\psi_G$ is $4$. -/
theorem ediam_psiDivisibilityGraph_p3q_eq_four {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 3 * q)
    (hndvd1 : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q))
    (hndvd2 : ¬ (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q)) :
    (psiDivisibilityGraph G).ediam = 4 := by
  rw [iso_ediam_eq (psiDivisibilityGraphCP3QIsoFigure5 hp hq hpq hG hndvd1 hndvd2)]
  exact ediam_figure5Graph

/-- For distinct primes $p \ne q$ with $\psi(p) \nmid \psi(q)$ and $\psi(p^2) \nmid \psi(q)$ and a
finite cyclic group $G$ of order $p^3 q$, the `ℕ`-valued diameter of $\psi_G$ is $4$. -/
theorem diam_psiDivisibilityGraph_p3q_eq_four {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 3 * q)
    (hndvd1 : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q))
    (hndvd2 : ¬ (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q)) :
    (psiDivisibilityGraph G).diam = 4 :=
  diam_eq_of_ediam_eq_natCast (ediam_psiDivisibilityGraph_p3q_eq_four hp hq hpq hG hndvd1 hndvd2)

private def p2qDvdModelGraph : SimpleGraph (Fin 5) where
  Adj i j :=
    (SimpleGraph.pathGraph 5).Adj i j ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

private instance instDecidableRelP2QDvdModelGraphAdj : DecidableRel p2qDvdModelGraph.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((SimpleGraph.pathGraph 5).Adj i j ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)))

private lemma p2q_dvd_adj_iff (i j : Fin 5) :
    p2qDvdModelGraph.Adj i j ↔
      (((cp2qExp i).1 = 0 ∧ (cp2qExp i).2 = 1 ∧ 1 ≤ (cp2qExp j).1 ∧ (cp2qExp j).2 = 1) ∨
        (1 ≤ (cp2qExp i).1 ∧ (cp2qExp i).2 = 0 ∧
          (cp2qExp j).1 = (cp2qExp i).1 ∧ (cp2qExp j).2 = 1) ∨
        (1 ≤ (cp2qExp i).1 ∧ (cp2qExp i).1 < (cp2qExp j).1 ∧
          (cp2qExp i).2 = 0 ∧ (cp2qExp j).2 = 1)) ∨
      (((cp2qExp j).1 = 0 ∧ (cp2qExp j).2 = 1 ∧ 1 ≤ (cp2qExp i).1 ∧ (cp2qExp i).2 = 1) ∨
        (1 ≤ (cp2qExp j).1 ∧ (cp2qExp j).2 = 0 ∧
          (cp2qExp i).1 = (cp2qExp j).1 ∧ (cp2qExp i).2 = 1) ∨
        (1 ≤ (cp2qExp j).1 ∧ (cp2qExp j).1 < (cp2qExp i).1 ∧
          (cp2qExp j).2 = 0 ∧ (cp2qExp i).2 = 1)) := by
  fin_cases i <;> fin_cases j <;> decide

private def divisorGraphCP2QDvdIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hdvd : Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q) :
    cyclicDivisorPsiGraph (p ^ 2 * q) ≃g p2qDvdModelGraph := by
  obtain ⟨hleft, hright⟩ := cp2qEquiv_left_right hp hq hpq
  refine
    ({ toFun := cp2qToDivisor hp hq
       invFun := cp2qFromDivisor p q
       left_inv := hleft
       right_inv := hright
       map_rel_iff' := fun {i j} ↦ ?_ } :
      p2qDvdModelGraph ≃g cyclicDivisorPsiGraph (p ^ 2 * q)).symm
  have hb : ∀ k : Fin 5, (cp2qExp k).1 ≤ 2 ∧ (cp2qExp k).2 ≤ 1 ∧
      ((cp2qExp k).1 ≠ 0 ∨ (cp2qExp k).2 ≠ 0) := fun k ↦ by fin_cases k <;> decide
  change (cyclicDivisorPsiGraph (p ^ 2 * q)).Adj (cp2qToDivisor hp hq i) (cp2qToDivisor hp hq j) ↔
    p2qDvdModelGraph.Adj i j
  rw [cyclicDivisorPsiGraph_adj]
  dsimp [cp2qToDivisor, mkTwoPrimeDivisor]
  rw [prime_pow_le_three_mul_prime_one_way_iff hp hq hpq
      (le_trans (hb j).1 (by decide)) (hb i).2.1 (hb j).2.1 (hb i).2.2,
    prime_pow_le_three_mul_prime_one_way_iff hp hq hpq
      (le_trans (hb i).1 (by decide)) (hb j).2.1 (hb i).2.1 (hb j).2.2,
    p2q_dvd_adj_iff i j]
  have hyes_cross : ∀ u v : Fin 5,
      1 ≤ (cp2qExp u).1 → (cp2qExp u).1 < (cp2qExp v).1 →
      Nat.cyclicElementOrderSum (p ^ (cp2qExp u).1) ∣ Nat.cyclicElementOrderSum q := by
    intro u v hu1 huv
    have hv2 := (hb v).1
    have hu_eq : (cp2qExp u).1 = 1 := by omega
    rwa [hu_eq, pow_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (h0 | h0 | ⟨h1, h2, h3, h4, _⟩) | (h0 | h0 | ⟨h1, h2, h3, h4, _⟩)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (Or.inl h0))
    · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩))
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩))
  · rcases h with (h0 | h0 | ⟨h1, h2, h3, h4⟩) | (h0 | h0 | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (Or.inl h0))
    · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, h3, h4, hyes_cross i j h1 h2⟩))
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, hyes_cross j i h1 h2⟩))

private lemma ediam_p2qDvdModelGraph : p2qDvdModelGraph.ediam = 3 := by
  have hed3_le1 : ∀ u : Fin 5, u ≠ 1 → p2qDvdModelGraph.edist u 3 ≤ 1 := fun u hu ↦ by
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
    fin_cases u
    · exact Or.inl (by decide)
    · exact absurd rfl hu
    · exact Or.inl (by decide)
    · exact Or.inr rfl
    · exact Or.inl (by decide)
  have hed1_3 : p2qDvdModelGraph.edist 1 3 ≤ 2 := by
    calc p2qDvdModelGraph.edist 1 3
        ≤ p2qDvdModelGraph.edist 1 0 + p2qDvdModelGraph.edist 0 3 := SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr (by decide),
            SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)]
      _ = 2 := rfl
  have hed_all_3 : ∀ u : Fin 5, p2qDvdModelGraph.edist u 3 ≤ 2 := fun u ↦ by
    by_cases hu : u = 1
    · exact hu ▸ hed1_3
    · exact le_trans (hed3_le1 u hu) (by decide)
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · by_cases hu : u = 1
    · subst hu
      by_cases hv : v = 1
      · subst hv; simp
      · calc p2qDvdModelGraph.edist 1 v
            ≤ p2qDvdModelGraph.edist 1 3 + p2qDvdModelGraph.edist 3 v := SimpleGraph.edist_triangle
          _ = p2qDvdModelGraph.edist 1 3 + p2qDvdModelGraph.edist v 3 := by
              rw [SimpleGraph.edist_comm (u := 3) (v := v)]
          _ ≤ 2 + 1 := add_le_add hed1_3 (hed3_le1 v hv)
          _ = 3 := rfl
    · calc p2qDvdModelGraph.edist u v
          ≤ p2qDvdModelGraph.edist u 3 + p2qDvdModelGraph.edist 3 v := SimpleGraph.edist_triangle
        _ = p2qDvdModelGraph.edist u 3 + p2qDvdModelGraph.edist v 3 := by
            rw [SimpleGraph.edist_comm (u := 3) (v := v)]
        _ ≤ 1 + 2 := add_le_add (hed3_le1 u hu) (hed_all_3 v)
        _ = 3 := rfl
  · have hgt2 : (2 : ℕ∞) < p2qDvdModelGraph.edist 4 1 := by
      rw [SimpleGraph.two_lt_edist_iff]
      refine ⟨by decide, by decide, ?_⟩
      ext x
      simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
      fin_cases x <;> decide
    have hge3 : (3 : ℕ∞) ≤ p2qDvdModelGraph.edist 4 1 := by
      cases hed : p2qDvdModelGraph.edist 4 1 with
      | top => exact le_top
      | coe k =>
        rw [hed] at hgt2
        norm_cast at hgt2 ⊢
    exact le_trans hge3 SimpleGraph.edist_le_ediam

/-- For distinct primes $p \ne q$ with $\psi(p) \mid \psi(q)$ and a finite cyclic group $G$ of
order $p^2 q$, the extended diameter of $\psi_G$ is $3$. -/
theorem ediam_psiDivisibilityGraph_p2q_eq_three {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 2 * q)
    (hdvd : Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q) :
    (psiDivisibilityGraph G).ediam = 3 := by
  rw [iso_ediam_eq ((cyclicPsiDivisibilityGraphIso hG).trans
    (divisorGraphCP2QDvdIso hp hq hpq hdvd))]
  exact ediam_p2qDvdModelGraph

/-- For distinct primes $p \ne q$ with $\psi(p) \mid \psi(q)$ and a finite cyclic group $G$ of
order $p^2 q$, the `ℕ`-valued diameter of $\psi_G$ is $3$. -/
theorem diam_psiDivisibilityGraph_p2q_eq_three {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 2 * q)
    (hdvd : Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q) :
    (psiDivisibilityGraph G).diam = 3 :=
  diam_eq_of_ediam_eq_natCast (ediam_psiDivisibilityGraph_p2q_eq_three hp hq hpq hG hdvd)

end ExactDiameters

/-! ### 5. Concrete Finite Cyclic Group Witnesses for Diameters $2$, $3$, and $4$ -/

section ConcreteWitnesses

/-- Concrete witness of a tree of diameter $2$: for $G = C_6$ (`Multiplicative (ZMod 6)`),
$\psi_G$ is a tree and $\mathrm{diam}(\psi_G) = 2$. -/
theorem isTree_and_diam_psiDivisibilityGraph_zmod_six :
    (psiDivisibilityGraph (Multiplicative (ZMod 6))).IsTree ∧
      (psiDivisibilityGraph (Multiplicative (ZMod 6))).diam = 2 := by
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hpf : 2 ≤ (Nat.card (Multiplicative (ZMod 6))).primeFactors.card := by
    rw [hcard]
    have hsub : ({2, 3} : Finset ℕ) ⊆ (6 : ℕ).primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [Nat.mem_primeFactors] <;> decide
    calc 2 = ({2, 3} : Finset ℕ).card := by decide
      _ ≤ (6 : ℕ).primeFactors.card := Finset.card_le_card hsub
  have hsq : Squarefree (Nat.card (Multiplicative (ZMod 6))) := by
    rw [hcard, Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hle : p * p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hp2 : 2 ≤ p := hp.two_le
    have hp_eq : p = 2 := by nlinarith
    rw [hp_eq] at hdvd
    exact absurd hdvd (by decide)
  exact ⟨isTree_psiDivisibilityGraph_pq Nat.prime_two Nat.prime_three (by decide) hcard,
    diam_psiDivisibilityGraph_eq_two_of_squarefree hpf hsq⟩

/-- Concrete witness of a non-tree of diameter $3$: for $G = C_{20}$ (`Multiplicative (ZMod 20)`,
$20 = 2^2 \cdot 5$ with $\psi(2) = 3 \mid 21 = \psi(5)$), $\psi_G$ is not a tree and
$\mathrm{diam}(\psi_G) = 3$. -/
theorem not_isTree_and_diam_psiDivisibilityGraph_zmod_twenty :
    ¬ (psiDivisibilityGraph (Multiplicative (ZMod 20))).IsTree ∧
      (psiDivisibilityGraph (Multiplicative (ZMod 20))).diam = 3 := by
  have hcard : Nat.card (Multiplicative (ZMod 20)) = 2 ^ 2 * 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]; decide
  have h2 : Nat.cyclicElementOrderSum 2 = 3 := Nat.cyclicElementOrderSum_two
  have h5 : Nat.cyclicElementOrderSum 5 = 21 := by
    have hm := (by decide : Nat.Prime 5).add_one_mul_cyclicElementOrderSum_pow 1
    simp only [pow_one] at hm
    omega
  have hdvd : Nat.cyclicElementOrderSum 2 ∣ Nat.cyclicElementOrderSum 5 := by
    rw [h2, h5]
    decide
  have hnot_tree : ¬ (psiDivisibilityGraph (Multiplicative (ZMod 20))).IsTree := fun hT ↦ by
    have htop := hT.isAcyclic.egirth_eq_top
    rw [egirth_and_girth_psiDivisibilityGraph_zmod_twenty.1] at htop
    exact absurd htop (by decide)
  exact ⟨hnot_tree, diam_psiDivisibilityGraph_p2q_eq_three Nat.prime_two (by decide) (by decide)
    hcard hdvd⟩

/-- Concrete witness of a tree of diameter $4$: for $G = C_{24}$ (`Multiplicative (ZMod 24)`,
$24 = 2^3 \cdot 3$ with $\psi(2) = 3 \nmid 7 = \psi(3)$ and $\psi(4) = 11 \nmid 7 = \psi(3)$),
$\psi_G$ is a tree and $\mathrm{diam}(\psi_G) = 4$. -/
theorem isTree_and_diam_psiDivisibilityGraph_zmod_twenty_four :
    (psiDivisibilityGraph (Multiplicative (ZMod 24))).IsTree ∧
      (psiDivisibilityGraph (Multiplicative (ZMod 24))).diam = 4 := by
  have hcard : Nat.card (Multiplicative (ZMod 24)) = 2 ^ 3 * 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]; decide
  have h2 : Nat.cyclicElementOrderSum 2 = 3 := Nat.cyclicElementOrderSum_two
  have h3 : Nat.cyclicElementOrderSum 3 = 7 := Nat.cyclicElementOrderSum_three
  have h4 : Nat.cyclicElementOrderSum (2 ^ 2) = 11 := by
    have hm := Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow 2
    omega
  have hndvd1 : ¬ (Nat.cyclicElementOrderSum 2 ∣ Nat.cyclicElementOrderSum 3) := by
    rw [h2, h3]
    decide
  have hndvd2 : ¬ (Nat.cyclicElementOrderSum (2 ^ 2) ∣ Nat.cyclicElementOrderSum 3) := by
    rw [h4, h3]
    decide
  exact ⟨isTree_psiDivisibilityGraph_p3q Nat.prime_two Nat.prime_three (by decide)
      hcard hndvd1 hndvd2,
    diam_psiDivisibilityGraph_p3q_eq_four Nat.prime_two Nat.prime_three (by decide)
      hcard hndvd1 hndvd2⟩

end ConcreteWitnesses

end Papers.arxiv_2203_00071
