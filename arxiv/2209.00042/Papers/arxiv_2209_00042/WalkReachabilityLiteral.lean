module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.WalkReachabilityLin

/-!
# Literal Un-Repaired Walk-Reachability ILP Predicates

Formalizes the literal (un-repaired) constraint variants from Section 3.3 and
Appendices C–D of Dias, Williams, Mumey, and Tomescu
(`arXiv:2209.00042v4`) for use in formulation counterexamples:

1. Single-walk literal variants: `PaperPW_OmitNInReach1`, `PaperPW_OmitMInEq3`,
   `PaperPW_CardEdgesInEq2a`, and `PaperPW_PosD`.
2. Full literal models: `PaperLiteralModPW` and `PaperLiteralModPWII`.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): Section 3.3 (lines 514–661)
  and Appendices C–D (lines 849–913).
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section LiteralUnrepairedPredicates

/-- Literal un-repaired single-walk reachability system omitting the factor `n = |V|` in
`reach1` (`∑_{(u,v) ∈ E} x_{uvi} ≥ d_{vi}`). -/
def PaperPW_OmitNInReach1 {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) : Prop :=
  (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
  (∀ v : V, v ≠ s → v ≠ t →
    excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
  d s = 1 ∧
  (∀ v : V, d v ≤ Fintype.card V) ∧
  (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
  (∀ v : V, v ≠ s →
    (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
      M_in * ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
  (∀ v : V, v ≠ s →
    (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
      M_in * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
  (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
    SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e) ((d v : ℤ) - (d u : ℤ)) (phi e))

/-- Definitional equality for `PaperPW_OmitNInReach1`. -/
theorem paperPW_omitNInReach1_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    PaperPW_OmitNInReach1 D s t M_in x d y phi =
      ((∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
        (∀ v : V, v ≠ s → v ≠ t →
          excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
        d s = 1 ∧
        (∀ v : V, d v ≤ Fintype.card V) ∧
        (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
        (∀ v : V, v ≠ s →
          (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
            M_in * ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
        (∀ v : V, v ≠ s →
          (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
            M_in * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
        (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
          SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e)
            ((d v : ℤ) - (d u : ℤ)) (phi e))) := by rfl

/-- Biconditional characterization for `PaperPW_OmitNInReach1`. -/
theorem paperPW_omitNInReach1_iff {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    PaperPW_OmitNInReach1 D s t M_in x d y phi ↔
      (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
      (∀ v : V, v ≠ s → v ≠ t →
        excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
      d s = 1 ∧
      (∀ v : V, d v ≤ Fintype.card V) ∧
      (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
      (∀ v : V, v ≠ s →
        (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
          M_in * ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
      (∀ v : V, v ≠ s →
        (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
          M_in * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
      (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
        SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e)
          ((d v : ℤ) - (d u : ℤ)) (phi e)) := by rfl

/-- Literal un-repaired single-walk reachability system omitting the big-`M` factor `M_in` in
`\eqref{eq:walks-lin-3}` (`∑_{(u,v) ∈ E} x_{uvi} ≤ ∑_{(u,v) ∈ E} \phi_{uvi}`). -/
def PaperPW_OmitMInEq3 {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) : Prop :=
  (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
  (∀ v : V, v ≠ s → v ≠ t →
    excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
  d s = 1 ∧
  (∀ v : V, d v ≤ Fintype.card V) ∧
  (∀ v : V, v ≠ s →
    (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
  (∀ v : V, v ≠ s →
    (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤ ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
  (∀ v : V, v ≠ s →
    (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
      M_in * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
  (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
    SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e) ((d v : ℤ) - (d u : ℤ)) (phi e))

/-- Definitional equality for `PaperPW_OmitMInEq3`. -/
theorem paperPW_omitMInEq3_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    PaperPW_OmitMInEq3 D s t M_in x d y phi =
      ((∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
        (∀ v : V, v ≠ s → v ≠ t →
          excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
        d s = 1 ∧
        (∀ v : V, d v ≤ Fintype.card V) ∧
        (∀ v : V, v ≠ s →
          (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
        (∀ v : V, v ≠ s →
          (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤ ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
        (∀ v : V, v ≠ s →
          (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
            M_in * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
        (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
          SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e)
            ((d v : ℤ) - (d u : ℤ)) (phi e))) := by rfl

/-- Biconditional characterization for `PaperPW_OmitMInEq3`. -/
theorem paperPW_omitMInEq3_iff {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    PaperPW_OmitMInEq3 D s t M_in x d y phi ↔
      (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
      (∀ v : V, v ≠ s → v ≠ t →
        excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
      d s = 1 ∧
      (∀ v : V, d v ≤ Fintype.card V) ∧
      (∀ v : V, v ≠ s →
        (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
      (∀ v : V, v ≠ s →
        (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤ ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
      (∀ v : V, v ≠ s →
        (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
          M_in * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
      (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
        SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e)
          ((d v : ℤ) - (d u : ℤ)) (phi e)) := by rfl

/-- Literal un-repaired single-walk reachability system using `|E|` instead of `totalEdgeFlow`
in `\eqref{eq:walks-lin-2a}` (`∑_{(u,v) ∈ E} x_{uvi} ≤ |E| ∑_{(u,v) ∈ E} y_{uvi}`). -/
def PaperPW_CardEdgesInEq2a {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) : Prop :=
  (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
  (∀ v : V, v ≠ s → v ≠ t →
    excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
  d s = 1 ∧
  (∀ v : V, d v ≤ Fintype.card V) ∧
  (∀ v : V, v ≠ s →
    (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
  (∀ v : V, v ≠ s →
    (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
      M_in * ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
  (∀ v : V, v ≠ s →
    (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
      (Fintype.card (Σ a b : V, D.AdjHom a b) : ℤ) * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
  (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
    SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e) ((d v : ℤ) - (d u : ℤ)) (phi e))

/-- Definitional equality for `PaperPW_CardEdgesInEq2a`. -/
theorem paperPW_cardEdgesInEq2a_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    PaperPW_CardEdgesInEq2a D s t M_in x d y phi =
      ((∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
        (∀ v : V, v ≠ s → v ≠ t →
          excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
        d s = 1 ∧
        (∀ v : V, d v ≤ Fintype.card V) ∧
        (∀ v : V, v ≠ s →
          (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
        (∀ v : V, v ≠ s →
          (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
            M_in * ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
        (∀ v : V, v ≠ s →
          (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
            (Fintype.card (Σ a b : V, D.AdjHom a b) : ℤ) *
              ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
        (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
          SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e)
            ((d v : ℤ) - (d u : ℤ)) (phi e))) := by rfl

/-- Biconditional characterization for `PaperPW_CardEdgesInEq2a`. -/
theorem paperPW_cardEdgesInEq2a_iff {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    PaperPW_CardEdgesInEq2a D s t M_in x d y phi ↔
      (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
      (∀ v : V, v ≠ s → v ≠ t →
        excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
      d s = 1 ∧
      (∀ v : V, d v ≤ Fintype.card V) ∧
      (∀ v : V, v ≠ s →
        (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
      (∀ v : V, v ≠ s →
        (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
          M_in * ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
      (∀ v : V, v ≠ s →
        (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
          (Fintype.card (Σ a b : V, D.AdjHom a b) : ℤ) * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
      (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
        SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e)
          ((d v : ℤ) - (d u : ℤ)) (phi e)) := by rfl

/-- Un-repaired single-walk reachability system imposing positive depth `1 ≤ d v` alongside
repaired reachability. -/
def PaperPW_PosD {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) : Prop :=
  SatisfiesRepairedWalkReachLin D s t M_in x d y phi ∧ ∀ v : V, 1 ≤ d v

/-- Definitional equality for `PaperPW_PosD`. -/
theorem paperPW_posD_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    PaperPW_PosD D s t M_in x d y phi =
      (SatisfiesRepairedWalkReachLin D s t M_in x d y phi ∧ ∀ v : V, 1 ≤ d v) := by rfl

/-- Biconditional characterization for `PaperPW_PosD`. -/
theorem paperPW_posD_iff {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    PaperPW_PosD D s t M_in x d y phi ↔
      SatisfiesRepairedWalkReachLin D s t M_in x d y phi ∧ ∀ v : V, 1 ≤ d v := by rfl

/-- Literal un-repaired Model 3 with `M = f_{uv}`, `∑ x ≥ d_v`, `∑ x ≤ ∑ phi`,
and `1 ≤ d v`. -/
def PaperLiteralModPW {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y pi phi : Fin k → Assignment N.digraph.AdjHom ℤ) : Prop :=
  (∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) ≤ 1) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source → v ≠ N.sink →
    excessAt (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦ (x i e : ℤ)) v = 0) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    SatisfiesProdLin (N.flow e : ℤ) (x i e : ℤ) (w i) (pi i e)) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source →
    (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≥ (d i v : ℤ)) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (x i e : ℤ) ≥ y i e) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source →
    (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
      ∑ u : V, ∑ e : N.digraph.AdjHom u v, phi i e) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source →
    (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
      (Fintype.card (Σ a b : V, N.digraph.AdjHom a b) : ℤ) *
        ∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source →
    (∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ≤ 1) ∧
  (∀ i : Fin k, d i N.source = 1) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    SatisfiesSignedProdLin (Fintype.card V : ℤ) (y i e)
      ((d i v : ℤ) - (d i u : ℤ)) (phi i e)) ∧
  (∀ i : Fin k, 0 < w i) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x i e ≤ 1) ∧
  (∀ i : Fin k, ∀ v : V, 1 ≤ d i v)

/-- Definitional equality for `PaperLiteralModPW`. -/
theorem paperLiteralModPW_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y pi phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    PaperLiteralModPW N k x w d y pi phi =
      ((∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) ≤ 1) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source → v ≠ N.sink →
          excessAt (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦ (x i e : ℤ)) v = 0) ∧
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e) ∧
        (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
        (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.flow e : ℤ) (x i e : ℤ) (w i) (pi i e)) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source →
          (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≥ (d i v : ℤ)) ∧
        (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (x i e : ℤ) ≥ y i e) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source →
          (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
            ∑ u : V, ∑ e : N.digraph.AdjHom u v, phi i e) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source →
          (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
            (Fintype.card (Σ a b : V, N.digraph.AdjHom a b) : ℤ) *
              ∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source →
          (∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ≤ 1) ∧
        (∀ i : Fin k, d i N.source = 1) ∧
        (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          SatisfiesSignedProdLin (Fintype.card V : ℤ) (y i e)
            ((d i v : ℤ) - (d i u : ℤ)) (phi i e)) ∧
        (∀ i : Fin k, 0 < w i) ∧
        (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x i e ≤ 1) ∧
        (∀ i : Fin k, ∀ v : V, 1 ≤ d i v)) := by rfl

/-- Biconditional characterization for `PaperLiteralModPW`. -/
theorem paperLiteralModPW_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y pi phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    PaperLiteralModPW N k x w d y pi phi ↔
      (∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) ≤ 1) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source → v ≠ N.sink →
        excessAt (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦ (x i e : ℤ)) v = 0) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        SatisfiesProdLin (N.flow e : ℤ) (x i e : ℤ) (w i) (pi i e)) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source →
        (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≥ (d i v : ℤ)) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (x i e : ℤ) ≥ y i e) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source →
        (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
          ∑ u : V, ∑ e : N.digraph.AdjHom u v, phi i e) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source →
        (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
          (Fintype.card (Σ a b : V, N.digraph.AdjHom a b) : ℤ) *
            ∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source →
        (∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ≤ 1) ∧
      (∀ i : Fin k, d i N.source = 1) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        SatisfiesSignedProdLin (Fintype.card V : ℤ) (y i e)
          ((d i v : ℤ) - (d i u : ℤ)) (phi i e)) ∧
      (∀ i : Fin k, 0 < w i) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x i e ≤ 1) ∧
      (∀ i : Fin k, ∀ v : V, 1 ≤ d i v) := by rfl

/-- Literal un-repaired Model 4 with `∑ x ≥ d_v`, `∑ x ≤ ∑ phi`, and
`|E|` in `\eqref{eq:walks-lin-2a}`. -/
def PaperLiteralModPWII {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y : Fin k → Assignment N.digraph.AdjHom ℤ)
    (zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ)
    (phi : Fin k → Assignment N.digraph.AdjHom ℤ) : Prop :=
  (∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) ≤ 1) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source → v ≠ N.sink →
    excessAt (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦ (x i e : ℤ)) v = 0) ∧
  (∀ i : Fin k, w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * zeta i j) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    (N.flow e : ℤ) =
      ∑ i : Fin k, ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * varphi i j e) ∧
  (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
    ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ varphi i j e) ∧
  (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
    ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
      SatisfiesProdLin (N.flow e : ℤ) (zeta i j) (x i e : ℤ) (varphi i j e)) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source →
    (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≥ (d i v : ℤ)) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (x i e : ℤ) ≥ y i e) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source →
    (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
      ∑ u : V, ∑ e : N.digraph.AdjHom u v, phi i e) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source →
    (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
      (Fintype.card (Σ a b : V, N.digraph.AdjHom a b) : ℤ) *
        ∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ∧
  (∀ i : Fin k, ∀ v : V, v ≠ N.source →
    (∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ≤ 1) ∧
  (∀ i : Fin k, d i N.source = 1) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    SatisfiesSignedProdLin (Fintype.card V : ℤ) (y i e)
      ((d i v : ℤ) - (d i u : ℤ)) (phi i e)) ∧
  (∀ i : Fin k, 0 < w i) ∧
  (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
    Optimization.IsBinary ((zeta i j : ℤ) : ℝ))

/-- Definitional equality for `PaperLiteralModPWII`. -/
theorem paperLiteralModPWII_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y : Fin k → Assignment N.digraph.AdjHom ℤ)
    (zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ)
    (phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    PaperLiteralModPWII N k x w d y zeta varphi phi =
      ((∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) ≤ 1) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source → v ≠ N.sink →
          excessAt (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦ (x i e : ℤ)) v = 0) ∧
        (∀ i : Fin k, w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          (2 : ℤ) ^ j.1 * zeta i j) ∧
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          (N.flow e : ℤ) = ∑ i : Fin k, ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
            (2 : ℤ) ^ j.1 * varphi i j e) ∧
        (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ varphi i j e) ∧
        (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
            SatisfiesProdLin (N.flow e : ℤ) (zeta i j) (x i e : ℤ) (varphi i j e)) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source →
          (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≥ (d i v : ℤ)) ∧
        (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (x i e : ℤ) ≥ y i e) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source →
          (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
            ∑ u : V, ∑ e : N.digraph.AdjHom u v, phi i e) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source →
          (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
            (Fintype.card (Σ a b : V, N.digraph.AdjHom a b) : ℤ) *
              ∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ∧
        (∀ i : Fin k, ∀ v : V, v ≠ N.source →
          (∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ≤ 1) ∧
        (∀ i : Fin k, d i N.source = 1) ∧
        (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          SatisfiesSignedProdLin (Fintype.card V : ℤ) (y i e)
            ((d i v : ℤ) - (d i u : ℤ)) (phi i e)) ∧
        (∀ i : Fin k, 0 < w i) ∧
        (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
          Optimization.IsBinary ((zeta i j : ℤ) : ℝ))) := by rfl

/-- Biconditional characterization for `PaperLiteralModPWII`. -/
theorem paperLiteralModPWII_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y : Fin k → Assignment N.digraph.AdjHom ℤ)
    (zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ)
    (phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    PaperLiteralModPWII N k x w d y zeta varphi phi ↔
      (∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) ≤ 1) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source → v ≠ N.sink →
        excessAt (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦ (x i e : ℤ)) v = 0) ∧
      (∀ i : Fin k, w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * zeta i j) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (N.flow e : ℤ) =
          ∑ i : Fin k, ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * varphi i j e) ∧
      (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ varphi i j e) ∧
      (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.flow e : ℤ) (zeta i j) (x i e : ℤ) (varphi i j e)) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source →
        (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≥ (d i v : ℤ)) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (x i e : ℤ) ≥ y i e) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source →
        (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
          ∑ u : V, ∑ e : N.digraph.AdjHom u v, phi i e) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source →
        (∑ u : V, ∑ e : N.digraph.AdjHom u v, (x i e : ℤ)) ≤
          (Fintype.card (Σ a b : V, N.digraph.AdjHom a b) : ℤ) *
            ∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ∧
      (∀ i : Fin k, ∀ v : V, v ≠ N.source →
        (∑ u : V, ∑ e : N.digraph.AdjHom u v, y i e) ≤ 1) ∧
      (∀ i : Fin k, d i N.source = 1) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        SatisfiesSignedProdLin (Fintype.card V : ℤ) (y i e)
          ((d i v : ℤ) - (d i u : ℤ)) (phi i e)) ∧
      (∀ i : Fin k, 0 < w i) ∧
      (∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        Optimization.IsBinary ((zeta i j : ℤ) : ℝ)) := by rfl

end LiteralUnrepairedPredicates

end Papers.arxiv_2209_00042
