module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, John Haslegrave, Ross J.
   Kang, "When removing an independent set is optimal for reducing the chromatic number",
   arXiv:2203.13833, https://arxiv.org/abs/2203.13833, DOI:
   https://doi.org/10.1016/j.ejc.2023.103781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.VertexStability.Defs

import Mathlib.Algebra.Order.Floor.Semiring

/-!
# First $\omega = \chi$ Construction for Chromatic and Clique Vertex Stability

Formalization under standard Lean axioms of Proposition 12 and Figures 2–3 (lines 291–399) in
Section 4 of Stijn Cambie, John Haslegrave, and Ross J. Kang, *When removing an independent set is
optimal for reducing the chromatic number* (*European J. Combin.* **115** (2024), 103781,
`arXiv:2203.13833v2`, source `ivs5.tex`):

1. **Disproof of the literal $\Delta = 2$ boundary case (`Constr1DisproofAtTwo`)**: proves that no
   simple graph $G$ on any vertex type satisfies
   $\chi(G) = \lceil \frac{2}{3}(2 + 1) \rceil - 1 = 1$ together with
   $\mathrm{vs}_\chi(G) < \mathrm{ivs}_\chi(G)$
   (`Papers.arxiv_2203_13833.not_exists_constr1_at_two`,
   `Papers.arxiv_2203_13833.not_exists_constr1_fin_at_two`,
   `Papers.arxiv_2203_13833.not_exists_constr1_maxDegree_two`).
2. **First $\omega = \chi$ construction for $\Delta \ge 3$ (`Constr1Graph`)**: constructs
   `Papers.arxiv_2203_13833.constr1Graph` on a central $K_k$ joined to the shared $K_a$ cores of
   $k$ disjoint copies of $H = K_k \cup_{K_a} K_k$ ($k = \lceil \frac{2}{3}(\Delta + 1) \rceil - 1$,
   $a = 2k - \Delta$), proving for every $\Delta \ge 3$ that $\Delta(G) = \Delta$,
   $\omega(G) = \chi(G) = k$, $\mathrm{vs}_\chi(G) = \mathrm{vs}_\omega(G) = k + 1$, and
   $\mathrm{ivs}_\omega(G) = \mathrm{ivs}_\chi(G) = k + 2$
   (`Papers.arxiv_2203_13833.exists_graph_constr1_of_three_le`).

## Main declarations

- **$\Delta = 2$ disproofs**:
  `Papers.arxiv_2203_13833.not_exists_constr1_at_two`,
  `Papers.arxiv_2203_13833.not_exists_constr1_fin_at_two`,
  `Papers.arxiv_2203_13833.not_exists_constr1_maxDegree_two`.
- **First $\omega = \chi$ construction ($\Delta \ge 3$)**:
  `Papers.arxiv_2203_13833.constr1CliqueParam`,
  `Papers.arxiv_2203_13833.constr1CliqueParam_def`,
  `Papers.arxiv_2203_13833.constr1CliqueParam_eq_ceil`,
  `Papers.arxiv_2203_13833.constr1CoreParam`,
  `Papers.arxiv_2203_13833.constr1CoreParam_def`,
  `Papers.arxiv_2203_13833.constr1_params_bounds`,
  `Papers.arxiv_2203_13833.constr1Graph`,
  `Papers.arxiv_2203_13833.constr1Graph_def`,
  `Papers.arxiv_2203_13833.constr1Graph_adj_inl_inl`,
  `Papers.arxiv_2203_13833.constr1Graph_adj_inl_inr_inl`,
  `Papers.arxiv_2203_13833.not_constr1Graph_adj_inl_inr_inr`,
  `Papers.arxiv_2203_13833.constr1Graph_adj_inr_inl_inl`,
  `Papers.arxiv_2203_13833.not_constr1Graph_adj_inr_inr_inl`,
  `Papers.arxiv_2203_13833.constr1Graph_adj_inr_inl_inr_inl`,
  `Papers.arxiv_2203_13833.constr1Graph_adj_inr_inl_inr_inr`,
  `Papers.arxiv_2203_13833.constr1Graph_adj_inr_inr_inr_inl`,
  `Papers.arxiv_2203_13833.constr1Graph_adj_inr_inr_inr_inr`,
  `Papers.arxiv_2203_13833.instDecidableRelConstr1Graph`,
  `Papers.arxiv_2203_13833.maxDegree_constr1Graph`,
  `Papers.arxiv_2203_13833.cliqueNum_constr1Graph`,
  `Papers.arxiv_2203_13833.chromaticNumber_constr1Graph`,
  `Papers.arxiv_2203_13833.cliqueVertexStability_constr1Graph`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_constr1Graph`,
  `Papers.arxiv_2203_13833.indepCliqueVertexStability_constr1Graph`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_constr1Graph`,
  `Papers.arxiv_2203_13833.exists_graph_constr1_of_three_le`.

## Source correspondence

Corresponds to `ivs5.tex` (`arXiv:2203.13833v2`), Section 4 (lines 291–399):
- Proposition 12 (lines 385–399) and Figures 2–3 (lines 292–383):
  `Papers.arxiv_2203_13833.not_exists_constr1_at_two`,
  `Papers.arxiv_2203_13833.not_exists_constr1_fin_at_two`,
  `Papers.arxiv_2203_13833.not_exists_constr1_maxDegree_two`,
  `Papers.arxiv_2203_13833.constr1Graph`,
  `Papers.arxiv_2203_13833.maxDegree_constr1Graph`,
  `Papers.arxiv_2203_13833.cliqueNum_constr1Graph`,
  `Papers.arxiv_2203_13833.chromaticNumber_constr1Graph`,
  `Papers.arxiv_2203_13833.cliqueVertexStability_constr1Graph`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_constr1Graph`,
  `Papers.arxiv_2203_13833.indepCliqueVertexStability_constr1Graph`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_constr1Graph`,
  `Papers.arxiv_2203_13833.exists_graph_constr1_of_three_le`.

## Formalization notes

In `ivs5.tex` line 386 (Proposition 12), the statement quantifies over $\Delta \ge 2$. At
$\Delta = 2$, $\lceil \frac{2}{3}(2 + 1) \rceil - 1 = 1$, and every $1$-chromatic graph is
edgeless ($G = \bot$), so every vertex subset is independent and
$\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$ (while the proof's parameter $a = 2k - \Delta = 0$
makes each core $K_a$ empty). This is refuted by
`Papers.arxiv_2203_13833.not_exists_constr1_at_two`,
`Papers.arxiv_2203_13833.not_exists_constr1_fin_at_two`, and
`Papers.arxiv_2203_13833.not_exists_constr1_maxDegree_two`, and repaired to $3 \le \Delta$ in
`Papers.arxiv_2203_13833.exists_graph_constr1_of_three_le`.
-/

public section

namespace Papers.arxiv_2203_13833

open SimpleGraph
open scoped Finset

/-! ### 1. Nonexistence at $\Delta = 2$ -/

section Constr1DisproofAtTwo

/-- At `Δ = 2`, `⌈(2 : ℝ) / 3 * (2 + 1)⌉₊ - 1 = 1` and every `1`-chromatic graph is edgeless
(`⊥`), so every vertex subset is independent and no simple graph `G` on any vertex type satisfies
`G.chromaticNumber = ⌈(2 : ℝ) / 3 * (2 + 1)⌉₊ - 1` together with
`G.chromaticVertexStability < G.indepChromaticVertexStability`. -/
theorem not_exists_constr1_at_two.{u} :
    ¬ ∃ (V : Type u) (G : SimpleGraph V),
      G.chromaticNumber = (⌈(2 : ℝ) / 3 * ((2 : ℕ) + 1)⌉₊ - 1 : ℕ) ∧
      G.chromaticVertexStability < G.indepChromaticVertexStability := by
  rintro ⟨V, G, hchi, hlt⟩
  have hceil : ⌈(2 : ℝ) / 3 * ((2 : ℕ) + 1)⌉₊ - 1 = 1 := by
    have h2 : (2 : ℝ) / 3 * ((2 : ℕ) + 1) = (2 : ℕ) := by norm_num
    rw [h2, Nat.ceil_natCast]
  rw [hceil, Nat.cast_one] at hchi
  have hbot : G = ⊥ := colorable_one_iff.mp (chromaticNumber_le_iff_colorable.mp hchi.le)
  subst hbot
  exact hlt.not_ge <| le_iInf₂ fun S hS ↦
    (⊥ : SimpleGraph V).indepChromaticVertexStability_le_encard_of_lt (fun _ _ _ _ _ h ↦ h) hS

/-- Finite-graph specialization of `not_exists_constr1_at_two` on `Fin n` with clique-and-chromatic
vertex-stability chain at `Δ = 2`. -/
theorem not_exists_constr1_fin_at_two :
    ¬ ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.cliqueNum = ⌈(2 : ℝ) / 3 * ((2 : ℕ) + 1)⌉₊ - 1 ∧
      G.chromaticNumber = (⌈(2 : ℝ) / 3 * ((2 : ℕ) + 1)⌉₊ - 1 : ℕ) ∧
      G.chromaticVertexStability = G.cliqueVertexStability ∧
      G.cliqueVertexStability < G.indepCliqueVertexStability ∧
      G.indepCliqueVertexStability = G.indepChromaticVertexStability := by
  rintro ⟨n, G, _, hchi, hvs, hlt, hivs⟩
  exact not_exists_constr1_at_two.{0} ⟨Fin n, G, hchi, by rwa [hvs, ← hivs]⟩

/-- Maximum-degree-`2` finite-graph specialization of `not_exists_constr1_at_two`, demonstrating
sharpness of the hypothesis `3 ≤ Δ` in `exists_graph_constr1_of_three_le`. -/
theorem not_exists_constr1_maxDegree_two :
    ¬ ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.maxDegree = 2 ∧
      G.cliqueNum = ⌈(2 : ℝ) / 3 * ((2 : ℕ) + 1)⌉₊ - 1 ∧
      G.chromaticNumber = (⌈(2 : ℝ) / 3 * ((2 : ℕ) + 1)⌉₊ - 1 : ℕ) ∧
      G.chromaticVertexStability = G.cliqueVertexStability ∧
      G.cliqueVertexStability < G.indepCliqueVertexStability ∧
      G.indepCliqueVertexStability = G.indepChromaticVertexStability := by
  rintro ⟨n, G, _, _, hcl, hchi, hvs, hlt, hivs⟩
  exact not_exists_constr1_fin_at_two ⟨n, G, hcl, hchi, hvs, hlt, hivs⟩

end Constr1DisproofAtTwo

/-! ### 2. First $\omega = \chi$ Construction for All $\Delta \ge 3$ -/

section Constr1Graph

/-- The clique and chromatic parameter `k = (2 * (Δ + 1) + 2) / 3 - 1` (equal to
`⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1`) in `constr1Graph`. -/
def constr1CliqueParam (Δ : ℕ) : ℕ := (2 * (Δ + 1) + 2) / 3 - 1

/-- Definitional expansion of `constr1CliqueParam`. -/
lemma constr1CliqueParam_def (Δ : ℕ) : constr1CliqueParam Δ = (2 * (Δ + 1) + 2) / 3 - 1 := by rfl

/-- Exact equality between `constr1CliqueParam Δ` and `⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1`. -/
theorem constr1CliqueParam_eq_ceil (Δ : ℕ) :
    constr1CliqueParam Δ = ⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1 := by
  rw [constr1CliqueParam_def]
  suffices h : ⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ = (2 * (Δ + 1) + 2) / 3 by rw [h]
  set n := (2 * (Δ + 1) + 2) / 3
  rw [Nat.ceil_eq_iff (by omega)]
  have h1 : (3 * ((n - 1 : ℕ) : ℝ)) < 2 * ((Δ : ℝ) + 1) := by
    exact_mod_cast (by omega : 3 * (n - 1) < 2 * (Δ + 1))
  have h2 : 2 * ((Δ : ℝ) + 1) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (by omega : 2 * (Δ + 1) ≤ 3 * n)
  constructor <;> linarith

/-- The shared-core size `a = 2 * constr1CliqueParam Δ - Δ` of the two intersecting `k`-cliques in
each copy of `H` in `constr1Graph`. -/
def constr1CoreParam (Δ : ℕ) : ℕ := 2 * constr1CliqueParam Δ - Δ

/-- Definitional expansion of `constr1CoreParam`. -/
lemma constr1CoreParam_def (Δ : ℕ) : constr1CoreParam Δ = 2 * constr1CliqueParam Δ - Δ := by rfl

/-- Parameter bounds for `3 ≤ Δ`: `2 ≤ k`, `1 ≤ a`, `1 ≤ k - a`, `2 * k - a = Δ`, and
`max (2 * k - a) (k - 1 + a) = Δ`. -/
theorem constr1_params_bounds {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    2 ≤ constr1CliqueParam Δ ∧
      1 ≤ constr1CoreParam Δ ∧
      1 ≤ constr1CliqueParam Δ - constr1CoreParam Δ ∧
      2 * constr1CliqueParam Δ - constr1CoreParam Δ = Δ ∧
      max (2 * constr1CliqueParam Δ - constr1CoreParam Δ)
        (constr1CliqueParam Δ - 1 + constr1CoreParam Δ) = Δ := by
  simp only [constr1CoreParam_def, constr1CliqueParam_def]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Explicit graph construction `G` for `3 ≤ Δ` on
`Fin k ⊕ (Fin k × (Fin a ⊕ Fin (k - a) ⊕ Fin (k - a)))` (`k = constr1CliqueParam Δ`,
`a = constr1CoreParam Δ`): `Sum.inl` carries a central $K_k$, `Sum.inr` carries `k` disjoint copies
of $H = K_k \cup_{K_a} K_k$ (shared core `.inl`, wings `.inr (.inl _)` and `.inr (.inr _)`), and
central vertex `.inl i` is adjacent outside $K_k$ exclusively to the core of copy `i`. -/
def constr1Graph (Δ : ℕ) :
    SimpleGraph (Fin (constr1CliqueParam Δ) ⊕
      (Fin (constr1CliqueParam Δ) ×
        (Fin (constr1CoreParam Δ) ⊕
          Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
          Fin (constr1CliqueParam Δ - constr1CoreParam Δ)))) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr (j, .inl _) => i = j
    | .inl _, .inr (_, .inr _) => False
    | .inr (j, .inl _), .inl i => j = i
    | .inr (_, .inr _), .inl _ => False
    | .inr (i, .inl x₁), .inr (j, .inl x₂) => i = j ∧ x₁ ≠ x₂
    | .inr (i, .inl _), .inr (j, .inr _) => i = j
    | .inr (i, .inr _), .inr (j, .inl _) => i = j
    | .inr (i, .inr s₁), .inr (j, .inr s₂) => i = j ∧ s₁ ≠ s₂ ∧ s₁.isLeft = s₂.isLeft
  symm := ⟨fun u v h ↦ by
    rcases u with i | ⟨i, x₁ | s₁⟩ <;> rcases v with j | ⟨j, x₂ | s₂⟩ <;>
      simp_all [eq_comm]⟩
  loopless := ⟨fun u h ↦ by rcases u with i | ⟨i, x | s⟩ <;> simp at h⟩

/-- Definitional expansion of `(constr1Graph Δ).Adj`. -/
lemma constr1Graph_def (Δ : ℕ) :
    (constr1Graph Δ).Adj = fun u v ↦ match u, v with
      | .inl i, .inl j => i ≠ j
      | .inl i, .inr (j, .inl _) => i = j
      | .inl _, .inr (_, .inr _) => False
      | .inr (j, .inl _), .inl i => j = i
      | .inr (_, .inr _), .inl _ => False
      | .inr (i, .inl x₁), .inr (j, .inl x₂) => i = j ∧ x₁ ≠ x₂
      | .inr (i, .inl _), .inr (j, .inr _) => i = j
      | .inr (i, .inr _), .inr (j, .inl _) => i = j
      | .inr (i, .inr s₁), .inr (j, .inr s₂) =>
          i = j ∧ s₁ ≠ s₂ ∧ s₁.isLeft = s₂.isLeft := by rfl

@[simp, grind =] theorem constr1Graph_adj_inl_inl {Δ : ℕ} {i j : Fin (constr1CliqueParam Δ)} :
    (constr1Graph Δ).Adj (.inl i) (.inl j) ↔ i ≠ j := by rfl

@[simp, grind =] theorem constr1Graph_adj_inl_inr_inl {Δ : ℕ} {i j : Fin (constr1CliqueParam Δ)}
    {x : Fin (constr1CoreParam Δ)} :
    (constr1Graph Δ).Adj (.inl i) (.inr (j, .inl x)) ↔ i = j := by rfl

@[simp] theorem not_constr1Graph_adj_inl_inr_inr {Δ : ℕ} (i j : Fin (constr1CliqueParam Δ))
    (s : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ)) :
    ¬ (constr1Graph Δ).Adj (.inl i) (.inr (j, .inr s)) := by exact id

@[simp, grind =] theorem constr1Graph_adj_inr_inl_inl {Δ : ℕ} {i j : Fin (constr1CliqueParam Δ)}
    {x : Fin (constr1CoreParam Δ)} :
    (constr1Graph Δ).Adj (.inr (j, .inl x)) (.inl i) ↔ j = i := by rfl

@[simp] theorem not_constr1Graph_adj_inr_inr_inl {Δ : ℕ} (i j : Fin (constr1CliqueParam Δ))
    (s : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ)) :
    ¬ (constr1Graph Δ).Adj (.inr (j, .inr s)) (.inl i) := by exact id

@[simp, grind =] theorem constr1Graph_adj_inr_inl_inr_inl {Δ : ℕ}
    {i j : Fin (constr1CliqueParam Δ)} {x₁ x₂ : Fin (constr1CoreParam Δ)} :
    (constr1Graph Δ).Adj (.inr (i, .inl x₁)) (.inr (j, .inl x₂)) ↔ i = j ∧ x₁ ≠ x₂ := by rfl

@[simp, grind =] theorem constr1Graph_adj_inr_inl_inr_inr {Δ : ℕ}
    {i j : Fin (constr1CliqueParam Δ)} {x : Fin (constr1CoreParam Δ)}
    {s : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ)} :
    (constr1Graph Δ).Adj (.inr (i, .inl x)) (.inr (j, .inr s)) ↔ i = j := by rfl

@[simp, grind =] theorem constr1Graph_adj_inr_inr_inr_inl {Δ : ℕ}
    {i j : Fin (constr1CliqueParam Δ)}
    {s : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ)}
    {x : Fin (constr1CoreParam Δ)} :
    (constr1Graph Δ).Adj (.inr (i, .inr s)) (.inr (j, .inl x)) ↔ i = j := by rfl

@[simp, grind =] theorem constr1Graph_adj_inr_inr_inr_inr {Δ : ℕ}
    {i j : Fin (constr1CliqueParam Δ)}
    {s₁ s₂ : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ)} :
    (constr1Graph Δ).Adj (.inr (i, .inr s₁)) (.inr (j, .inr s₂)) ↔
      i = j ∧ s₁ ≠ s₂ ∧ s₁.isLeft = s₂.isLeft := by rfl

/-- Decidable adjacency instance for `constr1Graph`. -/
scoped instance instDecidableRelConstr1Graph (Δ : ℕ) : DecidableRel (constr1Graph Δ).Adj
  | .inl i, .inl j => decidable_of_iff' (i ≠ j) constr1Graph_adj_inl_inl
  | .inl i, .inr (j, .inl _) => decidable_of_iff' (i = j) constr1Graph_adj_inl_inr_inl
  | .inl i, .inr (j, .inr s) => isFalse (not_constr1Graph_adj_inl_inr_inr i j s)
  | .inr (j, .inl _), .inl i => decidable_of_iff' (j = i) constr1Graph_adj_inr_inl_inl
  | .inr (j, .inr s), .inl i => isFalse (not_constr1Graph_adj_inr_inr_inl i j s)
  | .inr (i, .inl x₁), .inr (j, .inl x₂) =>
      decidable_of_iff' (i = j ∧ x₁ ≠ x₂) constr1Graph_adj_inr_inl_inr_inl
  | .inr (i, .inl _), .inr (j, .inr _) =>
      decidable_of_iff' (i = j) constr1Graph_adj_inr_inl_inr_inr
  | .inr (i, .inr _), .inr (j, .inl _) =>
      decidable_of_iff' (i = j) constr1Graph_adj_inr_inr_inr_inl
  | .inr (i, .inr s₁), .inr (j, .inr s₂) =>
      decidable_of_iff' (i = j ∧ s₁ ≠ s₂ ∧ s₁.isLeft = s₂.isLeft) constr1Graph_adj_inr_inr_inr_inr

private abbrev Constr1V (Δ : ℕ) :=
  Fin (constr1CliqueParam Δ) ⊕
    (Fin (constr1CliqueParam Δ) ×
      (Fin (constr1CoreParam Δ) ⊕
        Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
        Fin (constr1CliqueParam Δ - constr1CoreParam Δ)))

private lemma degree_constr1Graph_inl {Δ : ℕ} (i : Fin (constr1CliqueParam Δ)) :
    (constr1Graph Δ).degree (.inl i) = constr1CliqueParam Δ - 1 + constr1CoreParam Δ := by
  rw [← card_neighborFinset_eq_degree]
  let A : Finset (Constr1V Δ) := (Finset.univ.erase i).image Sum.inl
  let B : Finset (Constr1V Δ) := Finset.univ.image fun x ↦ Sum.inr (i, Sum.inl x)
  have heq : (constr1Graph Δ).neighborFinset (.inl i) = A ∪ B := by
    ext u; rcases u with j | ⟨j, x | s⟩ <;> simp [mem_neighborFinset, A, B, eq_comm]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u ha hb ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hb; cases hEq
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]

private lemma degree_constr1Graph_core {Δ : ℕ} (hΔ : 3 ≤ Δ) (i : Fin (constr1CliqueParam Δ))
    (x : Fin (constr1CoreParam Δ)) :
    (constr1Graph Δ).degree (.inr (i, .inl x)) = Δ := by
  obtain ⟨_, ha, hka, h2ka, _⟩ := constr1_params_bounds hΔ
  rw [← card_neighborFinset_eq_degree]
  let A : Finset (Constr1V Δ) := {.inl i}
  let B : Finset (Constr1V Δ) := (Finset.univ.erase x).image fun x' ↦ Sum.inr (i, Sum.inl x')
  let C : Finset (Constr1V Δ) := Finset.univ.image fun s ↦ Sum.inr (i, Sum.inr s)
  have heq : (constr1Graph Δ).neighborFinset (.inr (i, .inl x)) = A ∪ (B ∪ C) := by
    ext u; rcases u with j | ⟨j, x' | s⟩ <;> simp [mem_neighborFinset, A, B, C, eq_comm, and_comm]
  have hdisjBC : Disjoint B C := Finset.disjoint_left.mpr fun u hb hc ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hc; cases hEq
  have hdisjA : Disjoint A (B ∪ C) := Finset.disjoint_singleton_left.mpr fun hmem ↦ by
    rcases Finset.mem_union.mp hmem with hb | hc <;>
      { obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp ‹_›; cases hEq }
  rw [heq, Finset.card_union_of_disjoint hdisjA, Finset.card_union_of_disjoint hdisjBC,
    Finset.card_singleton, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  omega

private lemma card_filter_same_side {b : ℕ} (s : Fin b ⊕ Fin b) :
    #(Finset.univ.filter fun s' ↦ s ≠ s' ∧ s.isLeft = s'.isLeft) = b - 1 := by
  cases s with
  | inl y =>
    have hf : (Finset.univ.filter fun s' : Fin b ⊕ Fin b ↦
        Sum.inl y ≠ s' ∧ (Sum.inl y : Fin b ⊕ Fin b).isLeft = s'.isLeft) =
        (Finset.univ.erase y).image Sum.inl := by
      ext s'; rcases s' with y' | z' <;> simp [ne_comm]
    rw [hf, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
  | inr z =>
    have hf : (Finset.univ.filter fun s' : Fin b ⊕ Fin b ↦
        Sum.inr z ≠ s' ∧ (Sum.inr z : Fin b ⊕ Fin b).isLeft = s'.isLeft) =
        (Finset.univ.erase z).image Sum.inr := by
      ext s'; rcases s' with y' | z' <;> simp [ne_comm]
    rw [hf, Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]

private lemma degree_constr1Graph_wing {Δ : ℕ} (hΔ : 3 ≤ Δ) (i : Fin (constr1CliqueParam Δ))
    (s : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ)) :
    (constr1Graph Δ).degree (.inr (i, .inr s)) = constr1CliqueParam Δ - 1 := by
  obtain ⟨_, _, hka, _, _⟩ := constr1_params_bounds hΔ
  rw [← card_neighborFinset_eq_degree]
  have hfilt_card := card_filter_same_side s
  let A : Finset (Constr1V Δ) := Finset.univ.image fun x ↦ Sum.inr (i, Sum.inl x)
  let B : Finset (Constr1V Δ) :=
    (Finset.univ.filter fun s' ↦ s ≠ s' ∧ s.isLeft = s'.isLeft).image
      fun s' ↦ Sum.inr (i, Sum.inr s')
  have heq : (constr1Graph Δ).neighborFinset (.inr (i, .inr s)) = A ∪ B := by
    ext u; rcases u with j | ⟨j, x | s'⟩ <;>
      simp [mem_neighborFinset, A, B, eq_comm, and_comm, and_assoc]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u ha hb ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hb; cases hEq
  rw [heq, Finset.card_union_of_disjoint hdisj]
  dsimp only [A, B]
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin, hfilt_card]
  omega

/-- For every `3 ≤ Δ`, `constr1Graph Δ` has maximum degree `Δ`. -/
theorem maxDegree_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) : (constr1Graph Δ).maxDegree = Δ := by
  obtain ⟨hk, ha, _, _, hmax⟩ := constr1_params_bounds hΔ
  refine le_antisymm ((constr1Graph Δ).maxDegree_le_of_forall_degree_le Δ ?_) ?_
  · rintro (i | ⟨i, x | s⟩)
    · rw [degree_constr1Graph_inl]; omega
    · rw [degree_constr1Graph_core hΔ]
    · rw [degree_constr1Graph_wing hΔ]; omega
  · exact (degree_constr1Graph_core hΔ ⟨0, by omega⟩ ⟨0, ha⟩).symm.trans_le
      ((constr1Graph Δ).degree_le_maxDegree _)

private def constr1CentralClique (Δ : ℕ) : Finset (Constr1V Δ) := Finset.univ.image Sum.inl

private lemma isNClique_constr1CentralClique (Δ : ℕ) :
    (constr1Graph Δ).IsNClique (constr1CliqueParam Δ) (constr1CentralClique Δ) := by
  refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact fun heq ↦ huv (congrArg Sum.inl heq)
  · rw [constr1CentralClique, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_univ, Fintype.card_fin]

private def constr1WingClique (Δ : ℕ) (i : Fin (constr1CliqueParam Δ)) (leftWing : Bool) :
    Finset (Constr1V Δ) :=
  (Finset.univ.image fun x : Fin (constr1CoreParam Δ) ↦ Sum.inr (i, Sum.inl x)) ∪
    (Finset.univ.image fun y : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ↦
      Sum.inr (i, Sum.inr (if leftWing then Sum.inl y else Sum.inr y)))

private lemma isNClique_constr1WingClique {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (i : Fin (constr1CliqueParam Δ)) (leftWing : Bool) :
    (constr1Graph Δ).IsNClique (constr1CliqueParam Δ) (constr1WingClique Δ i leftWing) := by
  obtain ⟨_, _, hka, _, _⟩ := constr1_params_bounds hΔ
  refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huA | huB <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvA | hvB
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp huA
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvA
      exact ⟨rfl, fun h ↦ huv (by rw [h])⟩
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp huA
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvB; rfl
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp huB
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvA; rfl
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp huB
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvB
      refine ⟨rfl, fun h ↦ huv (by rw [h]), ?_⟩; cases leftWing <;> rfl
  · have hdisj : Disjoint
        (Finset.univ.image fun x : Fin (constr1CoreParam Δ) ↦
          (Sum.inr (i, Sum.inl x) : Constr1V Δ))
        (Finset.univ.image fun y : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ↦
          (Sum.inr (i, Sum.inr (if leftWing then Sum.inl y else Sum.inr y)) : Constr1V Δ)) :=
      Finset.disjoint_left.mpr fun u ha hb ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hb; cases hEq
    have hinjW : Function.Injective (fun y : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ↦
        (Sum.inr (i, Sum.inr (if leftWing then Sum.inl y else Sum.inr y)) : Constr1V Δ)) := by
      cases leftWing <;> exact fun _ _ h ↦ by cases h; rfl
    rw [constr1WingClique, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_image_of_injective _ hinjW]
    simp only [Finset.card_univ, Fintype.card_fin]; omega

private lemma mod_shift_ne_base {m b t : ℕ} (hb : b < m) (ht : t + 1 < m) :
    (b + 1 + t) % m ≠ b := by
  intro heq
  rcases lt_or_ge (b + 1 + t) m with h1 | h2
  · rw [Nat.mod_eq_of_lt h1] at heq; omega
  · rw [show b + 1 + t = m + (b + 1 + t - m) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at heq; omega

private lemma mod_shift_inj {m b t₁ t₂ : ℕ} (ht₁ : t₁ < m) (ht₂ : t₂ < m)
    (heq : (b + 1 + t₁) % m = (b + 1 + t₂) % m) : t₁ = t₂ := by
  have h1 := Nat.div_add_mod (b + 1 + t₁) m
  have h2 := Nat.div_add_mod (b + 1 + t₂) m
  rw [heq] at h1
  set q₁ := (b + 1 + t₁) / m; set q₂ := (b + 1 + t₂) / m
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_left m hlt; rw [Nat.mul_succ] at this; omega
    · have := Nat.mul_le_mul_left m hgt; rw [Nat.mul_succ] at this; omega
  rw [hq] at h1; omega

private def constr1WingVal {b : ℕ} : Fin b ⊕ Fin b → Fin b
  | .inl y => y
  | .inr z => z

private lemma constr1WingVal_eq_iff {b : ℕ} {s₁ s₂ : Fin b ⊕ Fin b}
    (hs : s₁.isLeft = s₂.isLeft) : constr1WingVal s₁ = constr1WingVal s₂ ↔ s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [constr1WingVal] at hs ⊢

private lemma colorable_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1Graph Δ).Colorable (constr1CliqueParam Δ) := by
  obtain ⟨hk, ha, hka, _, _⟩ := constr1_params_bounds hΔ
  let idxOf : Fin (constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ) → ℕ
    | .inl x => x.val
    | .inr s => constr1CoreParam Δ + (constr1WingVal s).val
  have hidx_lt : ∀ w, idxOf w < constr1CliqueParam Δ := by
    rintro (x | s); · exact x.isLt.trans (by omega)
    · have := (constr1WingVal s).isLt; dsimp [idxOf]; omega
  let col : Constr1V Δ → Fin (constr1CliqueParam Δ)
    | .inl i => i
    | .inr (i, w) => ⟨(i.val + 1 + idxOf w) % constr1CliqueParam Δ, Nat.mod_lt _ (by omega)⟩
  refine ⟨Coloring.mk col fun {u v} hadj heq ↦ ?_⟩
  have hval : (col u).val = (col v).val := congrArg Fin.val heq
  rcases u with i | ⟨i, x₁ | s₁⟩ <;> rcases v with j | ⟨j, x₂ | s₂⟩
  · exact hadj heq
  · rw [constr1Graph_adj_inl_inr_inl] at hadj; subst hadj
    exact mod_shift_ne_base i.isLt (by have := x₂.isLt; dsimp [idxOf]; omega) hval.symm
  · exact hadj
  · rw [constr1Graph_adj_inr_inl_inl] at hadj; subst hadj
    exact mod_shift_ne_base i.isLt (by have := x₁.isLt; dsimp [idxOf]; omega) hval
  · obtain ⟨rfl, hne⟩ := hadj
    exact hne (Fin.ext (mod_shift_inj (hidx_lt (.inl x₁)) (hidx_lt (.inl x₂)) hval))
  · subst hadj
    have := mod_shift_inj (hidx_lt (.inl x₁)) (hidx_lt (.inr s₂)) hval
    dsimp [idxOf] at this; have := x₁.isLt; omega
  · exact hadj
  · subst hadj
    have := mod_shift_inj (hidx_lt (.inr s₁)) (hidx_lt (.inl x₂)) hval
    dsimp [idxOf] at this; have := x₂.isLt; omega
  · obtain ⟨rfl, hne, hsame⟩ := hadj
    have := mod_shift_inj (hidx_lt (.inr s₁)) (hidx_lt (.inr s₂)) hval
    dsimp [idxOf] at this
    exact hne ((constr1WingVal_eq_iff hsame).mp (Fin.ext (by omega)))

/-- For every `3 ≤ Δ`, `constr1Graph Δ` has clique number `⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1`. -/
theorem cliqueNum_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1Graph Δ).cliqueNum = ⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1 := by
  rw [← constr1CliqueParam_eq_ceil]
  have hcl := isNClique_constr1CentralClique Δ
  refine le_antisymm
    (Nat.cast_le (α := ℕ∞).mp <|
      (constr1Graph Δ).cliqueNum_le_chromaticNumber.trans
        (colorable_constr1Graph hΔ).chromaticNumber_le)
    (hcl.2.symm.trans_le hcl.1.card_le_cliqueNum)

/-- For every `3 ≤ Δ`, `constr1Graph Δ` has chromatic number `⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1`. -/
theorem chromaticNumber_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1Graph Δ).chromaticNumber = (⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1 : ℕ) := by
  rw [← constr1CliqueParam_eq_ceil]
  refine le_antisymm (colorable_constr1Graph hΔ).chromaticNumber_le ?_
  have hcl : constr1CliqueParam Δ = (constr1Graph Δ).cliqueNum := by
    rw [cliqueNum_constr1Graph hΔ, constr1CliqueParam_eq_ceil]
  exact (congrArg Nat.cast hcl).trans_le (constr1Graph Δ).cliqueNum_le_chromaticNumber

private lemma cliqueNum_eq_chromaticNumber_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ((constr1Graph Δ).cliqueNum : ℕ∞) = (constr1Graph Δ).chromaticNumber := by
  rw [cliqueNum_constr1Graph hΔ, chromaticNumber_constr1Graph hΔ]

private lemma k_add_one_le_cliqueVertexStability_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1CliqueParam Δ + 1 : ℕ) ≤ (constr1Graph Δ).cliqueVertexStability := by
  have hcl_eq : (constr1Graph Δ).cliqueNum = constr1CliqueParam Δ := by
    rw [cliqueNum_constr1Graph hΔ, constr1CliqueParam_eq_ceil]
  let K : Unit ⊕ Fin (constr1CliqueParam Δ) → Finset (Constr1V Δ)
    | .inl () => constr1CentralClique Δ
    | .inr i => constr1WingClique Δ i true
  have hcl : ∀ idx, (constr1Graph Δ).IsNClique (constr1Graph Δ).cliqueNum (K idx) := by
    rw [hcl_eq]; rintro (⟨⟩ | i)
    · exact isNClique_constr1CentralClique Δ
    · exact isNClique_constr1WingClique hΔ i true
  have hdisj : Pairwise fun idx₁ idx₂ ↦ Disjoint (K idx₁) (K idx₂) := by
    rintro (⟨⟩ | i) (⟨⟩ | j) hne
    · exact (hne rfl).elim
    · refine Finset.disjoint_left.mpr fun u hu hv ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu
      rcases Finset.mem_union.mp hv with hvA | hvB <;>
        { obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp ‹_›; cases hEq }
    · refine Finset.disjoint_left.mpr fun u hu hv ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv
      rcases Finset.mem_union.mp hu with huA | huB <;>
        { obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp ‹_›; cases hEq }
    · have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inr h)
      refine Finset.disjoint_left.mpr fun u hu hv ↦ ?_
      have hi : ∃ w, u = .inr (i, w) := by
        rcases Finset.mem_union.mp hu with huA | huB <;>
          { obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ‹_›; exact ⟨_, rfl⟩ }
      have hj : ∃ w, u = .inr (j, w) := by
        rcases Finset.mem_union.mp hv with hvA | hvB <;>
          { obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ‹_›; exact ⟨_, rfl⟩ }
      obtain ⟨_, rfl⟩ := hi; obtain ⟨_, hEq⟩ := hj
      exact hij (Prod.mk.inj (Sum.inr_injective hEq)).1
  simpa [Nat.add_comm] using card_le_cliqueVertexStability_of_pairwise_disjoint_isNClique hcl hdisj

private lemma colorable_sub_one_of_compl {Δ : ℕ} (hΔ : 3 ≤ Δ) {S : Set (Constr1V Δ)}
    (b0 : Bool)
    (hcent : Sum.inl ⟨0, (constr1_params_bounds hΔ).1.trans' (by decide)⟩ ∈ S)
    (hcore_ne : ∀ i : Fin (constr1CliqueParam Δ), i.val ≠ 0 →
      Sum.inr (i, Sum.inl ⟨0, (constr1_params_bounds hΔ).2.1⟩) ∈ S)
    (hb0 : if b0 then
        Sum.inr (⟨0, (constr1_params_bounds hΔ).1.trans' (by decide)⟩,
            Sum.inr (Sum.inl ⟨0, (constr1_params_bounds hΔ).2.2.1⟩)) ∈ S ∧
          Sum.inr (⟨0, (constr1_params_bounds hΔ).1.trans' (by decide)⟩,
            Sum.inr (Sum.inr ⟨0, (constr1_params_bounds hΔ).2.2.1⟩)) ∈ S
      else
        Sum.inr (⟨0, (constr1_params_bounds hΔ).1.trans' (by decide)⟩,
          Sum.inl ⟨0, (constr1_params_bounds hΔ).2.1⟩) ∈ S) :
    ((constr1Graph Δ).induce Sᶜ).Colorable (constr1CliqueParam Δ - 1) := by
  obtain ⟨hk, ha, hka, _, _⟩ := constr1_params_bounds hΔ
  let idxSub : Fin (constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ) → ℕ
    | .inl x => x.val - 1
    | .inr s => (constr1CoreParam Δ - 1) + (constr1WingVal s).val
  have hidxSub_lt : ∀ w, idxSub w < constr1CliqueParam Δ - 1 := by
    rintro (x | s)
    · have := x.isLt; dsimp [idxSub]; omega
    · have := (constr1WingVal s).isLt; dsimp [idxSub]; omega
  let idxWing0 : Fin (constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ) ⊕
      Fin (constr1CliqueParam Δ - constr1CoreParam Δ) → ℕ
    | .inl x => x.val
    | .inr s => constr1CoreParam Δ + ((constr1WingVal s).val - 1)
  have hk1 : 0 < constr1CliqueParam Δ - 1 := by omega
  let col : (Sᶜ : Set (Constr1V Δ)) → Fin (constr1CliqueParam Δ - 1) := fun ⟨u, _⟩ ↦ match u with
    | .inl i => ⟨i.val - 1, by omega⟩
    | .inr (i, w) =>
      if i.val = 0 ∧ b0 = true then ⟨idxWing0 w % (constr1CliqueParam Δ - 1), Nat.mod_lt _ hk1⟩
      else ⟨((i.val - 1) + 1 + idxSub w) % (constr1CliqueParam Δ - 1), Nat.mod_lt _ hk1⟩
  have hinl_nz : ∀ {i : Fin (constr1CliqueParam Δ)}, Sum.inl i ∈ Sᶜ → i.val ≠ 0 :=
    fun {i} hi hi0 ↦ hi ((Fin.ext hi0 : i = ⟨0, hk.trans' (by decide)⟩) ▸ hcent)
  have hcore_nz : ∀ {i : Fin (constr1CliqueParam Δ)} {x : Fin (constr1CoreParam Δ)},
      ¬ (i.val = 0 ∧ b0 = true) → Sum.inr (i, Sum.inl x) ∈ Sᶜ → x.val ≠ 0 :=
    fun {i x} hnot hx hx0 ↦ by
      have hx_eq : x = ⟨0, ha⟩ := Fin.ext hx0; subst hx_eq
      by_cases hi0 : i.val = 0
      · have hb0f : b0 = false := by cases b0 <;> simp_all
        simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at hb0
        exact hx ((Fin.ext hi0 : i = ⟨0, hk.trans' (by decide)⟩) ▸ hb0)
      · exact hx (hcore_ne i hi0)
  refine ⟨Coloring.mk col fun {u v} hadj heq ↦ ?_⟩
  have hval : (col u).val = (col v).val := congrArg Fin.val heq
  rcases u with ⟨i | ⟨i, w₁⟩, hu⟩ <;> rcases v with ⟨j | ⟨j, w₂⟩, hv⟩
  · have hi := hinl_nz hu; have hj := hinl_nz hv
    dsimp [col] at hval; exact hadj (Fin.ext (by omega))
  · rcases w₂ with x₂ | s₂
    · have hadj' : i = j := hadj; subst hadj'
      have hi := hinl_nz hu
      have hnot : ¬ (i.val = 0 ∧ b0 = true) := fun h ↦ hi h.1
      have hx₂ := hcore_nz hnot hv; have := i.isLt; have := x₂.isLt
      dsimp [col] at hval; simp only [hnot, ↓reduceIte] at hval
      exact mod_shift_ne_base (m := constr1CliqueParam Δ - 1) (by omega)
        (by dsimp [idxSub]; omega) hval.symm
    · exact hadj
  · rcases w₁ with x₁ | s₁
    · have hadj' : i = j := hadj; subst hadj'
      have hj := hinl_nz hv
      have hnot : ¬ (i.val = 0 ∧ b0 = true) := fun h ↦ hj h.1
      have hx₁ := hcore_nz hnot hu; have := i.isLt; have := x₁.isLt
      dsimp [col] at hval; simp only [hnot, ↓reduceIte] at hval
      exact mod_shift_ne_base (m := constr1CliqueParam Δ - 1) (by omega)
        (by dsimp [idxSub]; omega) hval
    · exact hadj
  · have hij : i = j := by
      rcases w₁ with _ | _ <;> rcases w₂ with _ | _ <;> first | exact hadj | exact hadj.1
    subst hij
    have hw_ne : w₁ ≠ w₂ := fun h ↦ by subst h; exact (constr1Graph Δ).loopless.irrefl _ hadj
    have hsame : ∀ s₁ s₂, w₁ = .inr s₁ → w₂ = .inr s₂ → s₁.isLeft = s₂.isLeft := by
      rintro s₁ s₂ rfl rfl; exact hadj.2.2
    dsimp [col] at hval
    by_cases hmode : i.val = 0 ∧ b0 = true
    · simp only [hmode] at hval
      obtain ⟨hi0, hb0t⟩ := hmode
      simp only [hb0t, ↓reduceIte] at hb0
      have hi_eq : i = ⟨0, hk.trans' (by decide)⟩ := Fin.ext hi0
      have hwing_nz : ∀ {s}, Sum.inr (i, Sum.inr s) ∈ Sᶜ → (constr1WingVal s).val ≠ 0 := by
        rintro (y | z) hs h0
        · exact hs (hi_eq ▸ (Fin.ext h0 : y = ⟨0, hka⟩) ▸ hb0.1)
        · exact hs (hi_eq ▸ (Fin.ext h0 : z = ⟨0, hka⟩) ▸ hb0.2)
      have hwing_lt : ∀ {w}, Sum.inr (i, w) ∈ Sᶜ → idxWing0 w < constr1CliqueParam Δ - 1 := by
        rintro (x | s) hw
        · have := x.isLt; dsimp [idxWing0]; omega
        · have := hwing_nz hw; have := (constr1WingVal s).isLt; dsimp [idxWing0]; omega
      change idxWing0 w₁ % (constr1CliqueParam Δ - 1) =
        idxWing0 w₂ % (constr1CliqueParam Δ - 1) at hval
      rw [Nat.mod_eq_of_lt (hwing_lt hu), Nat.mod_eq_of_lt (hwing_lt hv)] at hval
      rcases w₁ with x₁ | s₁ <;> rcases w₂ with x₂ | s₂
      · dsimp [idxWing0] at hval; exact hw_ne (congrArg Sum.inl (Fin.ext hval))
      · dsimp [idxWing0] at hval; have := x₁.isLt; omega
      · dsimp [idxWing0] at hval; have := x₂.isLt; omega
      · dsimp [idxWing0] at hval
        have hs1 := hwing_nz hu; have hs2 := hwing_nz hv
        exact hw_ne (congrArg Sum.inr ((constr1WingVal_eq_iff (hsame s₁ s₂ rfl rfl)).mp
          (Fin.ext (by omega))))
    · simp only [hmode, ↓reduceIte] at hval
      have heq_idx := mod_shift_inj (hidxSub_lt w₁) (hidxSub_lt w₂) hval
      rcases w₁ with x₁ | s₁ <;> rcases w₂ with x₂ | s₂
      · have h1 := hcore_nz hmode hu; have h2 := hcore_nz hmode hv
        dsimp [idxSub] at heq_idx; exact hw_ne (congrArg Sum.inl (Fin.ext (by omega)))
      · have h1 := hcore_nz hmode hu
        dsimp [idxSub] at heq_idx; have := x₁.isLt; omega
      · have h2 := hcore_nz hmode hv
        dsimp [idxSub] at heq_idx; have := x₂.isLt; omega
      · dsimp [idxSub] at heq_idx
        exact hw_ne (congrArg Sum.inr ((constr1WingVal_eq_iff (hsame s₁ s₂ rfl rfl)).mp
          (Fin.ext (by omega))))

private lemma chromaticVertexStability_le_k_add_one_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1Graph Δ).chromaticVertexStability ≤ (constr1CliqueParam Δ + 1 : ℕ) := by
  obtain ⟨hk, ha, _, _, _⟩ := constr1_params_bounds hΔ
  let i₀ : Fin (constr1CliqueParam Δ) := ⟨0, hk.trans' (by decide)⟩
  let x₀ : Fin (constr1CoreParam Δ) := ⟨0, ha⟩
  let coreSet : Finset (Constr1V Δ) := Finset.univ.image fun i ↦ Sum.inr (i, Sum.inl x₀)
  let S₀ : Finset (Constr1V Δ) := insert (.inl i₀) coreSet
  have hnotMem : (.inl i₀ : Constr1V Δ) ∉ coreSet := fun hmem ↦ by
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hmem; cases hEq
  have hcard : #S₀ = constr1CliqueParam Δ + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin, Nat.add_comm]
  have hchi : (constr1Graph Δ).chromaticNumber = (constr1CliqueParam Δ : ℕ) := by
    rw [chromaticNumber_constr1Graph hΔ, constr1CliqueParam_eq_ceil]
  have hcol : ((constr1Graph Δ).induce (S₀ : Set _)ᶜ).Colorable (constr1CliqueParam Δ - 1) :=
    colorable_sub_one_of_compl hΔ false
      (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      (fun i _ ↦ Finset.mem_coe.mpr <|
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (by simp [S₀, coreSet, i₀, x₀])
  exact hcard ▸ (constr1Graph Δ).chromaticVertexStability_le_card_of_lt
    ((chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr hcol)

/-- For every `3 ≤ Δ`, `constr1Graph Δ` has clique vertex stability `constr1CliqueParam Δ + 1`. -/
theorem cliqueVertexStability_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1Graph Δ).cliqueVertexStability = (constr1CliqueParam Δ + 1 : ℕ) :=
  le_antisymm
    ((cliqueVertexStability_le_chromaticVertexStability_of_cliqueNum_eq
      (cliqueNum_eq_chromaticNumber_constr1Graph hΔ)).trans
      (chromaticVertexStability_le_k_add_one_constr1Graph hΔ))
    (k_add_one_le_cliqueVertexStability_constr1Graph hΔ)

/-- For every `3 ≤ Δ`, `constr1Graph Δ` has chromatic vertex stability
`constr1CliqueParam Δ + 1`. -/
theorem chromaticVertexStability_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1Graph Δ).chromaticVertexStability = (constr1CliqueParam Δ + 1 : ℕ) :=
  le_antisymm (chromaticVertexStability_le_k_add_one_constr1Graph hΔ)
    ((k_add_one_le_cliqueVertexStability_constr1Graph hΔ).trans
      (cliqueVertexStability_le_chromaticVertexStability_of_cliqueNum_eq
        (cliqueNum_eq_chromaticNumber_constr1Graph hΔ)))

private lemma k_add_two_le_indepCliqueVertexStability_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1CliqueParam Δ + 2 : ℕ) ≤ (constr1Graph Δ).indepCliqueVertexStability := by
  obtain ⟨hk, _, _, _, _⟩ := constr1_params_bounds hΔ
  have hcl_eq : (constr1Graph Δ).cliqueNum = constr1CliqueParam Δ := by
    rw [cliqueNum_constr1Graph hΔ, constr1CliqueParam_eq_ceil]
  rw [natCast_le_indepCliqueVertexStability_iff]
  intro I hI hlt
  have hhit := cliqueNum_induce_compl_lt_iff.mp hlt
  rw [hcl_eq] at hhit
  obtain ⟨u₀, hu₀⟩ := hhit (constr1CentralClique Δ) (isNClique_constr1CentralClique Δ)
  obtain ⟨hu₀I, hu₀C⟩ := Finset.mem_inter.mp hu₀
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hu₀C
  let inCopy : Fin (constr1CliqueParam Δ) → Constr1V Δ → Bool
    | _, .inl _ => false
    | i, .inr (j, _) => decide (j = i)
  let slice : Fin (constr1CliqueParam Δ) → Finset (Constr1V Δ) :=
    fun i ↦ I.filter fun u ↦ inCopy i u
  have hslice_pos : ∀ i, 1 ≤ #(slice i) := fun i ↦ by
    obtain ⟨u, hu⟩ := hhit (constr1WingClique Δ i true) (isNClique_constr1WingClique hΔ i true)
    obtain ⟨huI, huW⟩ := Finset.mem_inter.mp hu
    refine Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huI, ?_⟩⟩
    rcases Finset.mem_union.mp huW with hA | hB <;>
      { obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ‹_›; simp [inCopy] }
  have hno_core_i0 : ∀ x : Fin (constr1CoreParam Δ), (.inr (i₀, .inl x) : Constr1V Δ) ∉ I :=
    fun x hxI ↦ hI hu₀I hxI (fun h ↦ by cases h) rfl
  have hslice_i0 : 2 ≤ #(slice i₀) := by
    obtain ⟨u₁, hu₁⟩ :=
      hhit (constr1WingClique Δ i₀ true) (isNClique_constr1WingClique hΔ i₀ true)
    obtain ⟨u₂, hu₂⟩ :=
      hhit (constr1WingClique Δ i₀ false) (isNClique_constr1WingClique hΔ i₀ false)
    obtain ⟨hu₁I, hu₁W⟩ := Finset.mem_inter.mp hu₁
    obtain ⟨hu₂I, hu₂W⟩ := Finset.mem_inter.mp hu₂
    have hu₁B : ∃ y, u₁ = .inr (i₀, .inr (.inl y)) := by
      rcases Finset.mem_union.mp hu₁W with hA | hB
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA; exact (hno_core_i0 x hu₁I).elim
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hB; exact ⟨y, rfl⟩
    have hu₂B : ∃ z, u₂ = .inr (i₀, .inr (.inr z)) := by
      rcases Finset.mem_union.mp hu₂W with hA | hB
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA; exact (hno_core_i0 x hu₂I).elim
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB; exact ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hu₁B; obtain ⟨z, rfl⟩ := hu₂B
    exact Finset.one_lt_card_iff.mpr ⟨_, _, Finset.mem_filter.mpr ⟨hu₁I, by simp [inCopy]⟩,
      Finset.mem_filter.mpr ⟨hu₂I, by simp [inCopy]⟩, fun h ↦ by cases h⟩
  have hslice_disj : Pairwise fun i j ↦ Disjoint (slice i) (slice j) :=
    fun i j hij ↦ Finset.disjoint_left.mpr fun u hui huj ↦ by
      rcases u with _ | ⟨i', _⟩
      · exact Bool.noConfusion (Finset.mem_filter.mp hui).2
      · have h1 : i' = i := of_decide_eq_true (Finset.mem_filter.mp hui).2
        have h2 : i' = j := of_decide_eq_true (Finset.mem_filter.mp huj).2
        exact hij (h1.symm.trans h2)
  let U : Finset (Constr1V Δ) := Finset.univ.biUnion slice
  have hnotMemU : (.inl i₀ : Constr1V Δ) ∉ U := fun hmem ↦ by
    obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hmem
    exact Bool.noConfusion (Finset.mem_filter.mp h).2
  have hsubI : insert (.inl i₀) U ⊆ I := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | huU
    · exact hu₀I
    · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp huU; exact (Finset.mem_filter.mp h).1
  have hU_card : constr1CliqueParam Δ + 1 ≤ #U := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hslice_disj hij),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : constr1CliqueParam Δ - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, #(slice i) := by
      calc constr1CliqueParam Δ - 1
          = ∑ _i ∈ Finset.univ.erase i₀, 1 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, #(slice i) :=
              Finset.sum_le_sum fun i _ ↦ hslice_pos i
    omega
  have hins_card : #(insert (.inl i₀) U) = 1 + #U := by
    rw [Finset.card_insert_of_notMem hnotMemU, Nat.add_comm]
  have hI_ge := Finset.card_le_card hsubI
  omega

private lemma indepChromaticVertexStability_le_k_add_two_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1Graph Δ).indepChromaticVertexStability ≤ (constr1CliqueParam Δ + 2 : ℕ) := by
  obtain ⟨hk, ha, hka, _, _⟩ := constr1_params_bounds hΔ
  let i₀ : Fin (constr1CliqueParam Δ) := ⟨0, hk.trans' (by decide)⟩
  let x₀ : Fin (constr1CoreParam Δ) := ⟨0, ha⟩
  let y₀ : Fin (constr1CliqueParam Δ - constr1CoreParam Δ) := ⟨0, hka⟩
  let coreRest : Finset (Constr1V Δ) :=
    (Finset.univ.erase i₀).image fun i ↦ Sum.inr (i, Sum.inl x₀)
  let w₁ : Constr1V Δ := .inr (i₀, .inr (.inl y₀))
  let w₂ : Constr1V Δ := .inr (i₀, .inr (.inr y₀))
  let I₀ : Finset (Constr1V Δ) := insert (.inl i₀) (insert w₁ (insert w₂ coreRest))
  have hw₂_not : w₂ ∉ coreRest := fun h ↦ by
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h
    dsimp [w₂] at hEq; cases hEq
  have hw₁_not : w₁ ∉ insert w₂ coreRest := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun h ↦ (by dsimp [w₁, w₂] at h; cases h), fun h ↦ ?_⟩
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h
    dsimp [w₁] at hEq; cases hEq
  have hc_not : (.inl i₀ : Constr1V Δ) ∉ insert w₁ (insert w₂ coreRest) := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨fun h ↦ (by dsimp [w₁] at h; cases h),
      fun h ↦ (by dsimp [w₂] at h; cases h), fun h ↦ ?_⟩
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
  have hcard : #I₀ = constr1CliqueParam Δ + 2 := by
    rw [Finset.card_insert_of_notMem hc_not, Finset.card_insert_of_notMem hw₁_not,
      Finset.card_insert_of_notMem hw₂_not,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    omega
  have hI₀_ind : (constr1Graph Δ).IsIndepSet (I₀ : Set _) := by
    intro u hu v hv huv hadj
    have hmem : ∀ z ∈ I₀, z = .inl i₀ ∨ z = w₁ ∨ z = w₂ ∨
        ∃ i ≠ i₀, z = .inr (i, .inl x₀) := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_insert.mp hz2 with rfl | hz3
          · exact Or.inr (Or.inr (Or.inl rfl))
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz3
            exact Or.inr (Or.inr (Or.inr ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩))
    rcases hmem u (Finset.mem_coe.mp hu) with rfl | rfl | rfl | ⟨i₁, hi₁, rfl⟩ <;>
    rcases hmem v (Finset.mem_coe.mp hv) with rfl | rfl | rfl | ⟨i₂, hi₂, rfl⟩
    · exact huv rfl
    · exact hadj
    · exact hadj
    · exact hi₂ hadj.symm
    · exact hadj
    · exact huv rfl
    · exact Bool.noConfusion hadj.2.2
    · exact hi₂ hadj.symm
    · exact hadj
    · exact Bool.noConfusion hadj.2.2
    · exact huv rfl
    · exact hi₂ hadj.symm
    · exact hi₁ hadj
    · exact hi₁ hadj
    · exact hi₁ hadj
    · exact hadj.2 rfl
  have hchi : (constr1Graph Δ).chromaticNumber = (constr1CliqueParam Δ : ℕ) := by
    rw [chromaticNumber_constr1Graph hΔ, constr1CliqueParam_eq_ceil]
  have hcol : ((constr1Graph Δ).induce (I₀ : Set _)ᶜ).Colorable (constr1CliqueParam Δ - 1) :=
    colorable_sub_one_of_compl hΔ true
      (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      (fun i hi ↦ Finset.mem_coe.mpr <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
        Finset.mem_insert_of_mem <| Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨fun h ↦ hi (congrArg Fin.val h), Finset.mem_univ i⟩))
      (by simp [I₀, w₁, w₂, i₀, y₀])
  exact hcard ▸ (constr1Graph Δ).indepChromaticVertexStability_le_card_of_lt hI₀_ind
    ((chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr hcol)

/-- For every `3 ≤ Δ`, `constr1Graph Δ` has independent clique vertex stability
`constr1CliqueParam Δ + 2`. -/
theorem indepCliqueVertexStability_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1Graph Δ).indepCliqueVertexStability = (constr1CliqueParam Δ + 2 : ℕ) :=
  le_antisymm
    ((indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq
      (cliqueNum_eq_chromaticNumber_constr1Graph hΔ)).trans
      (indepChromaticVertexStability_le_k_add_two_constr1Graph hΔ))
    (k_add_two_le_indepCliqueVertexStability_constr1Graph hΔ)

/-- For every `3 ≤ Δ`, `constr1Graph Δ` has independent chromatic vertex stability
`constr1CliqueParam Δ + 2`. -/
theorem indepChromaticVertexStability_constr1Graph {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (constr1Graph Δ).indepChromaticVertexStability = (constr1CliqueParam Δ + 2 : ℕ) :=
  le_antisymm (indepChromaticVertexStability_le_k_add_two_constr1Graph hΔ)
    ((k_add_two_le_indepCliqueVertexStability_constr1Graph hΔ).trans
      (indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq
        (cliqueNum_eq_chromaticNumber_constr1Graph hΔ)))

/-- For every integer `3 ≤ Δ`, there exists a finite simple graph `G` on `Fin n` with decidable
adjacency satisfying `G.maxDegree = Δ`, `G.cliqueNum = ⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1`,
`G.chromaticNumber = ⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1`, and
`G.chromaticVertexStability = G.cliqueVertexStability < G.indepCliqueVertexStability =
G.indepChromaticVertexStability`. -/
theorem exists_graph_constr1_of_three_le {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.maxDegree = Δ ∧
      G.cliqueNum = ⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1 ∧
      G.chromaticNumber = (⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1 : ℕ) ∧
      G.chromaticVertexStability = G.cliqueVertexStability ∧
      G.cliqueVertexStability < G.indepCliqueVertexStability ∧
      G.indepCliqueVertexStability = G.indepChromaticVertexStability := by
  let n := Fintype.card (Constr1V Δ)
  let e : Constr1V Δ ≃ Fin n := Fintype.equivFin (Constr1V Δ)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ (constr1Graph Δ).Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ (constr1Graph Δ).loopless.irrefl _ h⟩ }
  let instDec : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable ((constr1Graph Δ).Adj (e.symm u) (e.symm v)))
  let iso : constr1Graph Δ ≃g G := { toEquiv := e, map_rel_iff' := fun {u v} ↦ by simp [G] }
  refine ⟨n, G, instDec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iso.symm.maxDegree_eq.trans (maxDegree_constr1Graph hΔ)
  · exact (cliqueNum_congr iso.symm).trans (cliqueNum_constr1Graph hΔ)
  · exact (chromaticNumber_congr iso.symm).trans (chromaticNumber_constr1Graph hΔ)
  · rw [iso.symm.chromaticVertexStability_eq, iso.symm.cliqueVertexStability_eq,
      chromaticVertexStability_constr1Graph hΔ, cliqueVertexStability_constr1Graph hΔ]
  · rw [iso.symm.cliqueVertexStability_eq, iso.symm.indepCliqueVertexStability_eq,
      cliqueVertexStability_constr1Graph hΔ, indepCliqueVertexStability_constr1Graph hΔ,
      Nat.cast_lt]
    omega
  · rw [iso.symm.indepCliqueVertexStability_eq, iso.symm.indepChromaticVertexStability_eq,
      indepCliqueVertexStability_constr1Graph hΔ, indepChromaticVertexStability_constr1Graph hΔ]

end Constr1Graph

end Papers.arxiv_2203_13833
