module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08980.Defs

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Prediction-Based Control with an Arbitrary Number of Equilibria

This module formalizes the equilibrium-grid hypotheses, derived endpoint one-sided Lipschitz
bounds, monotone invariant-segment dynamics, and counterexamples to two misprinted interval ranges
from Section 3 of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and
cycles with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms. The companion interval-block decomposition from Appendix 6.3.1 is formalized in
`Papers.«arxiv-2208.08980».IntervalClassification`.

## Main declarations

* `Papers.«arxiv-2208.08980».oddPairIdxSet`, `Papers.«arxiv-2208.08980».equilAt`,
  `Papers.«arxiv-2208.08980».segIoo`: index set $I = \{0, \dots, \lfloor j_0/2 - 1 \rfloor\}$,
  extended equilibrium lookup in `WithTop ℝ`, and consecutive open equilibrium segments.
* `Papers.«arxiv-2208.08980».IsArbEquilibriaMap`,
  `Papers.«arxiv-2208.08980».IsArbOneSidedLip`,
  `Papers.«arxiv-2208.08980».IsAdmissibleArbEquilibria`: alternating-displacement equilibrium
  grid assumptions and one-sided Lipschitz hypotheses at odd-indexed equilibria.
* `Papers.«arxiv-2208.08980».leftBoundLip`, `Papers.«arxiv-2208.08980».rightBoundLip`,
  `Papers.«arxiv-2208.08980».minLip`, `Papers.«arxiv-2208.08980».barL`,
  `Papers.«arxiv-2208.08980».iPlusSet`, `Papers.«arxiv-2208.08980».iMinusSet`: derived endpoint
  Lipschitz constants $L_0^+, L_{j_0}^-$, combined constant $\bar{L}$, and partition $I = I^+ \cup
  I^-$.
* `Papers.«arxiv-2208.08980».mapsTo_pbcMap_upperIoo_of_endpoint_lip`,
  `Papers.«arxiv-2208.08980».tendsto_Ioo_of_mem_iMinusSet`,
  `Papers.«arxiv-2208.08980».tendsto_segIoo_of_mem_iPlusSet`,
  `Papers.«arxiv-2208.08980».tendsto_Icc_of_iPlus_iMinus`: global and local monotone invariance
  and convergence under variable PBC.
* `Papers.«arxiv-2208.08980».erratum3Map`,
  `Papers.«arxiv-2208.08980».erratum_lem_comb_iib_counterexample`,
  `Papers.«arxiv-2208.08980».erratum_lem_comb_iic_counterexample`: continuous admissible map
  witnessing the repaired domain and limit ranges in Lemma 3.3.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\eqref{def:i0}`, `\label{as:LL1}` (lines 533--551): `oddPairIdxSet`, `equilAt`, `segIoo`,
    `IsArbEquilibriaMap`.
  * `\eqref{cond:Lrl}`, `\label{as:LLj0}`, `\eqref{cond:-Kj0}` (lines 557--600):
    `IsArbOneSidedLip`, `IsAdmissibleArbEquilibria`, `leftBoundLip`, `rightBoundLip`,
    `IsArbEquilibriaMap.sub_K₀_ge_neg_leftBoundLip_mul`,
    `IsAdmissibleArbEquilibria.sub_coe_le_rightBoundLip_mul`.
  * `\eqref{def:L2i+1}`, `\eqref{def:I12}` (lines 608--624): `minLip`, `barL`, `iPlusSet`,
    `iMinusSet`.
  * `\label{lem:comb}` (lines 627--648): `mapsTo_pbcMap_upperIoo_of_endpoint_lip`,
    `IsAdmissibleArbEquilibria.mapsTo_pbcMap_upperIoo`, `tendsto_Ioo_of_mem_iMinusSet`,
    `tendsto_segIoo_of_mem_iPlusSet`, `tendsto_Icc_of_iPlus_iMinus`.

## Formalization notes

* In `arXiv:2208.08980v1`, Lemma 3.1 (lines 639--646) has two misprinted
  interval subscripts:
  1. Part (ii)(b) (line 640) states that for $x_0 \in (K_{2i+1}, K_{2i+2})$ with $i \in I^+$,
     $x_n$ converges either to $K_{2i+1}$ or to an equilibrium in $(K_{2i}, K_{2i+1})$. Since
     $G(\alpha, \cdot)$ maps $(K_{2i+1}, K_{2i+2})$ into itself, every iterate satisfies
     $x_n > K_{2i+1}$, so interior limits lie in $(K_{2i+1}, K_{2i+2})$ (`segIoo K j₀ Ktop
     (2 * i + 1)`), proved in `tendsto_segIoo_of_mem_iPlusSet` and witnessed by
     `erratum_lem_comb_iib_counterexample`.
  2. Part (ii)(c) (line 645) writes $x_0 \in (K_{2i}, K_{2i+2})$ instead of $[K_{2i+1},
     K_{2i+3}]$ (or $(K_{2i+1}, K_{2i+3})$) for monotonicity and convergence to equilibria in
     $[K_{2i+1}, K_{2i+3}]$. For $0 \in I^+$ and $1 \in I^-$, an initial point $x_0 \in (K_0,
     K_1)$ can overshoot above $K_3$ in one step and then decrease, violating monotonicity
     (`erratum_lem_comb_iic_counterexample`); the sharp domain $[K_{2i+1}, K_{2i+3}]$ is proved
     in `tendsto_Icc_of_iPlus_iMinus`.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Equilibrium Grid, Alternating Displacements, and One-Sided Lipschitz Bounds -/

/-- Index set $I = \{0, \dots, \lfloor j_0 / 2 - 1 \rfloor\}$ of odd-indexed interior equilibrium
pairs $(K_{2i}, K_{2i+1}), (K_{2i+1}, K_{2i+2})$ with $2i + 2 \le j_0$. -/
def oddPairIdxSet (j₀ : ℕ) : Finset ℕ := Finset.range (j₀ / 2)

/-- Definitional unfolding of `oddPairIdxSet`. -/
lemma oddPairIdxSet_def (j₀ : ℕ) : oddPairIdxSet j₀ = Finset.range (j₀ / 2) := by rfl

@[simp, grind =]
lemma mem_oddPairIdxSet {j₀ i : ℕ} : i ∈ oddPairIdxSet j₀ ↔ i < j₀ / 2 := by
  change i ∈ Finset.range (j₀ / 2) ↔ i < j₀ / 2
  exact Finset.mem_range

/-- Membership in `oddPairIdxSet j₀` is equivalent to $2i + 2 \le j_0$. -/
lemma mem_oddPairIdxSet_iff_le {j₀ i : ℕ} : i ∈ oddPairIdxSet j₀ ↔ 2 * i + 2 ≤ j₀ := by
  rw [mem_oddPairIdxSet]; omega

/-- Extended equilibrium point $K_j \in \mathbb{R} \cup \{\infty\}$ returning `(K j : WithTop ℝ)`
for $j < j_0$ and `Ktop` for $j \ge j_0$. -/
def equilAt (K : ℕ → ℝ) (j₀ : ℕ) (Ktop : WithTop ℝ) (j : ℕ) : WithTop ℝ :=
  if j < j₀ then (K j : WithTop ℝ) else Ktop

/-- Unapplied definitional unfolding of `equilAt`. -/
lemma equilAt_def (K : ℕ → ℝ) (j₀ : ℕ) (Ktop : WithTop ℝ) :
    equilAt K j₀ Ktop = fun j ↦ if j < j₀ then (K j : WithTop ℝ) else Ktop := by rfl

@[simp, grind =]
lemma equilAt_apply (K : ℕ → ℝ) (j₀ : ℕ) (Ktop : WithTop ℝ) (j : ℕ) :
    equilAt K j₀ Ktop j = if j < j₀ then (K j : WithTop ℝ) else Ktop := by rfl

/-- Evaluation of `equilAt` at an index strictly below $j_0$. -/
lemma equilAt_of_lt {K : ℕ → ℝ} {j₀ : ℕ} {Ktop : WithTop ℝ} {j : ℕ} (hj : j < j₀) :
    equilAt K j₀ Ktop j = (K j : WithTop ℝ) := by
  rw [equilAt_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- Evaluation of `equilAt` at an index at least $j_0$. -/
lemma equilAt_of_ge {K : ℕ → ℝ} {j₀ : ℕ} {Ktop : WithTop ℝ} {j : ℕ} (hj : j₀ ≤ j) :
    equilAt K j₀ Ktop j = Ktop := by
  rw [equilAt_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hj)]

/-- Consecutive open segment $(K_p, K_{p+1})$ between adjacent grid equilibria, equal to
`Set.Ioo (K p) (K (p + 1))` when $p + 1 < j_0$ and `upperIoo (K p) Ktop` otherwise. -/
def segIoo (K : ℕ → ℝ) (j₀ : ℕ) (Ktop : WithTop ℝ) (p : ℕ) : Set ℝ :=
  if p + 1 < j₀ then Set.Ioo (K p) (K (p + 1)) else upperIoo (K p) Ktop

/-- Unapplied definitional unfolding of `segIoo`. -/
lemma segIoo_def (K : ℕ → ℝ) (j₀ : ℕ) (Ktop : WithTop ℝ) :
    segIoo K j₀ Ktop =
      fun p ↦ if p + 1 < j₀ then Set.Ioo (K p) (K (p + 1)) else upperIoo (K p) Ktop := by rfl

@[simp, grind =]
lemma segIoo_apply (K : ℕ → ℝ) (j₀ : ℕ) (Ktop : WithTop ℝ) (p : ℕ) :
    segIoo K j₀ Ktop p =
      if p + 1 < j₀ then Set.Ioo (K p) (K (p + 1)) else upperIoo (K p) Ktop := by rfl

/-- Interior segment form of `segIoo` when $p + 1 < j_0$. -/
lemma segIoo_of_add_one_lt {K : ℕ → ℝ} {j₀ : ℕ} {Ktop : WithTop ℝ} {p : ℕ} (hp : p + 1 < j₀) :
    segIoo K j₀ Ktop p = Set.Ioo (K p) (K (p + 1)) := by
  rw [segIoo_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

/-- Terminal segment form of `segIoo` when $j_0 \le p + 1$. -/
lemma segIoo_of_le_add_one {K : ℕ → ℝ} {j₀ : ℕ} {Ktop : WithTop ℝ} {p : ℕ} (hp : j₀ ≤ p + 1) :
    segIoo K j₀ Ktop p = upperIoo (K p) Ktop := by
  rw [segIoo_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)]

/-- Unified representation `segIoo K j₀ Ktop p = upperIoo (K p) (equilAt K j₀ Ktop (p + 1))`. -/
lemma segIoo_eq_upperIoo (K : ℕ → ℝ) (j₀ : ℕ) (Ktop : WithTop ℝ) (p : ℕ) :
    segIoo K j₀ Ktop p = upperIoo (K p) (equilAt K j₀ Ktop (p + 1)) := by
  rw [segIoo_apply, equilAt_apply]
  split_ifs with hp
  · exact (upperIoo_coe (K p) (K (p + 1))).symm
  · rfl

/-- Membership in `segIoo K j₀ Ktop p` in terms of `equilAt`. -/
lemma mem_segIoo_iff {K : ℕ → ℝ} {j₀ : ℕ} {Ktop : WithTop ℝ} {p : ℕ} {x : ℝ} :
    x ∈ segIoo K j₀ Ktop p ↔ K p < x ∧ (x : WithTop ℝ) < equilAt K j₀ Ktop (p + 1) := by
  rw [segIoo_eq_upperIoo, mem_upperIoo]

/-- Structural hypothesis for a continuous map $g : \mathbb{R} \to \mathbb{R}$ possessing ordered
equilibria $K_0 < K_1 < \dots < K_{j_0 - 1} < K_{j_0} \le \infty$, non-strict alternating
displacements $g(x) - x$ on consecutive segments $(K_p, K_{p+1})$, and a lower bound with even
$j_0$ when $K_{j_0} = \infty$. -/
def IsArbEquilibriaMap (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) : Prop :=
  1 ≤ j₀ ∧ Continuous g ∧
  ((∀ j : ℕ, j + 1 < j₀ → K j < K (j + 1)) ∧ (K (j₀ - 1) : WithTop ℝ) < Ktop) ∧
  ((∀ j < j₀, g (K j) = K j) ∧ ∀ k : ℝ, Ktop = (k : WithTop ℝ) → g k = k) ∧
  (∀ p < j₀,
    (Even p → ∀ x ∈ segIoo K j₀ Ktop p, 0 ≤ g x - x) ∧
    (Odd p → ∀ x ∈ segIoo K j₀ Ktop p, g x - x ≤ 0)) ∧
  (Ktop = ⊤ → Even j₀ ∧ ∃ b : ℝ, ∀ x : ℝ, K (j₀ - 1) < x → b ≤ g x ∧ g x ≤ x)

/-- Definitional unfolding of `IsArbEquilibriaMap`. -/
lemma isArbEquilibriaMap_def (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) :
    IsArbEquilibriaMap g j₀ K Ktop =
      (1 ≤ j₀ ∧ Continuous g ∧
      ((∀ j : ℕ, j + 1 < j₀ → K j < K (j + 1)) ∧ (K (j₀ - 1) : WithTop ℝ) < Ktop) ∧
      ((∀ j < j₀, g (K j) = K j) ∧ ∀ k : ℝ, Ktop = (k : WithTop ℝ) → g k = k) ∧
      (∀ p < j₀,
        (Even p → ∀ x ∈ segIoo K j₀ Ktop p, 0 ≤ g x - x) ∧
        (Odd p → ∀ x ∈ segIoo K j₀ Ktop p, g x - x ≤ 0)) ∧
      (Ktop = ⊤ → Even j₀ ∧ ∃ b : ℝ, ∀ x : ℝ, K (j₀ - 1) < x → b ≤ g x ∧ g x ≤ x)) := by rfl

@[simp, grind =]
lemma isArbEquilibriaMap_iff {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} :
    IsArbEquilibriaMap g j₀ K Ktop ↔
      1 ≤ j₀ ∧ Continuous g ∧
      ((∀ j : ℕ, j + 1 < j₀ → K j < K (j + 1)) ∧ (K (j₀ - 1) : WithTop ℝ) < Ktop) ∧
      ((∀ j < j₀, g (K j) = K j) ∧ ∀ k : ℝ, Ktop = (k : WithTop ℝ) → g k = k) ∧
      (∀ p < j₀,
        (Even p → ∀ x ∈ segIoo K j₀ Ktop p, 0 ≤ g x - x) ∧
        (Odd p → ∀ x ∈ segIoo K j₀ Ktop p, g x - x ≤ 0)) ∧
      (Ktop = ⊤ → Even j₀ ∧ ∃ b : ℝ, ∀ x : ℝ, K (j₀ - 1) < x → b ≤ g x ∧ g x ≤ x) := by rfl

/-- One-sided Lipschitz constants $L_{2i+1}^-, L_{2i+1}^+ \in (0, \infty]$ around odd-indexed
equilibria $K_{2i+1}$. -/
def IsArbOneSidedLip (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Prop :=
  (∀ i < j₀ / 2, (0 : WithTop ℝ) < Lplus i ∧
    ∀ L : ℝ, Lplus i = (L : WithTop ℝ) →
      ∀ x ∈ segIoo K j₀ Ktop (2 * i + 1), K (2 * i + 1) - g x ≤ L * (x - K (2 * i + 1))) ∧
  (∀ i : ℕ, 2 * i + 1 ≤ j₀ → (0 : WithTop ℝ) < Lminus i ∧
    ∀ (L k : ℝ), Lminus i = (L : WithTop ℝ) →
      equilAt K j₀ Ktop (2 * i + 1) = (k : WithTop ℝ) →
      ∀ x ∈ Set.Ioo (K (2 * i)) k, g x - k ≤ L * (k - x))

/-- Definitional unfolding of `IsArbOneSidedLip`. -/
lemma isArbOneSidedLip_def (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    IsArbOneSidedLip g j₀ K Ktop Lminus Lplus =
      ((∀ i < j₀ / 2, (0 : WithTop ℝ) < Lplus i ∧
        ∀ L : ℝ, Lplus i = (L : WithTop ℝ) →
          ∀ x ∈ segIoo K j₀ Ktop (2 * i + 1), K (2 * i + 1) - g x ≤ L * (x - K (2 * i + 1))) ∧
      (∀ i : ℕ, 2 * i + 1 ≤ j₀ → (0 : WithTop ℝ) < Lminus i ∧
        ∀ (L k : ℝ), Lminus i = (L : WithTop ℝ) →
          equilAt K j₀ Ktop (2 * i + 1) = (k : WithTop ℝ) →
          ∀ x ∈ Set.Ioo (K (2 * i)) k, g x - k ≤ L * (k - x))) := by rfl

@[simp, grind =]
lemma isArbOneSidedLip_iff {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} :
    IsArbOneSidedLip g j₀ K Ktop Lminus Lplus ↔
      (∀ i < j₀ / 2, (0 : WithTop ℝ) < Lplus i ∧
        ∀ L : ℝ, Lplus i = (L : WithTop ℝ) →
          ∀ x ∈ segIoo K j₀ Ktop (2 * i + 1), K (2 * i + 1) - g x ≤ L * (x - K (2 * i + 1))) ∧
      (∀ i : ℕ, 2 * i + 1 ≤ j₀ → (0 : WithTop ℝ) < Lminus i ∧
        ∀ (L k : ℝ), Lminus i = (L : WithTop ℝ) →
          equilAt K j₀ Ktop (2 * i + 1) = (k : WithTop ℝ) →
          ∀ x ∈ Set.Ioo (K (2 * i)) k, g x - k ≤ L * (k - x)) := by rfl

/-- Admissibility assumption combining `IsArbEquilibriaMap`, `IsArbOneSidedLip`, finiteness of
$\min\{L_{2i+1}^-, L_{2i+1}^+\}$ for $i \in I$, and either even $j_0$ or local left-Lipschitz
regularity at $K_{j_0} < \infty$. -/
def IsAdmissibleArbEquilibria (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Prop :=
  IsArbEquilibriaMap g j₀ K Ktop ∧
  IsArbOneSidedLip g j₀ K Ktop Lminus Lplus ∧
  (∀ i < j₀ / 2, min (Lminus i) (Lplus i) < ⊤) ∧
  (Even j₀ ∨ ∃ k : ℝ, Ktop = (k : WithTop ℝ) ∧
    ∃ ε > 0, ∃ Lstar > 0, ∀ x ∈ Set.Ioo (k - ε) k, g x - k ≤ Lstar * (k - x))

/-- Definitional unfolding of `IsAdmissibleArbEquilibria`. -/
lemma isAdmissibleArbEquilibria_def (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus =
      (IsArbEquilibriaMap g j₀ K Ktop ∧
      IsArbOneSidedLip g j₀ K Ktop Lminus Lplus ∧
      (∀ i < j₀ / 2, min (Lminus i) (Lplus i) < ⊤) ∧
      (Even j₀ ∨ ∃ k : ℝ, Ktop = (k : WithTop ℝ) ∧
        ∃ ε > 0, ∃ Lstar > 0, ∀ x ∈ Set.Ioo (k - ε) k, g x - k ≤ Lstar * (k - x))) := by rfl

@[simp, grind =]
lemma isAdmissibleArbEquilibria_iff {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} :
    IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus ↔
      IsArbEquilibriaMap g j₀ K Ktop ∧
      IsArbOneSidedLip g j₀ K Ktop Lminus Lplus ∧
      (∀ i < j₀ / 2, min (Lminus i) (Lplus i) < ⊤) ∧
      (Even j₀ ∨ ∃ k : ℝ, Ktop = (k : WithTop ℝ) ∧
        ∃ ε > 0, ∃ Lstar > 0, ∀ x ∈ Set.Ioo (k - ε) k, g x - k ≤ Lstar * (k - x)) := by rfl

/-- Derived right-hand Lipschitz bound $L_0^+ \ge 1$ at $K_0$ over $(K_0, K_{j_0})$. -/
noncomputable def leftBoundLip (g : ℝ → ℝ) (K₀ : ℝ) (Ktop : WithTop ℝ) : ℝ :=
  max 1 (sSup ((fun x ↦ (K₀ - g x) / (x - K₀)) '' upperIoo K₀ Ktop))

/-- Unapplied definitional unfolding of `leftBoundLip`. -/
lemma leftBoundLip_def (g : ℝ → ℝ) (K₀ : ℝ) :
    leftBoundLip g K₀ = fun Ktop ↦
      max 1 (sSup ((fun x ↦ (K₀ - g x) / (x - K₀)) '' upperIoo K₀ Ktop)) := by rfl

@[simp, grind =]
lemma leftBoundLip_apply (g : ℝ → ℝ) (K₀ : ℝ) (Ktop : WithTop ℝ) :
    leftBoundLip g K₀ Ktop =
      max 1 (sSup ((fun x ↦ (K₀ - g x) / (x - K₀)) '' upperIoo K₀ Ktop)) := by rfl

/-- Derived left-hand Lipschitz bound $L_{j_0}^-$ at $K_{j_0}$ over $(K_0, K_{j_0})$, equal to $0$
when $K_{j_0} = \infty$ and bounded below by $1$ when $K_{j_0} < \infty$. -/
noncomputable def rightBoundLip (g : ℝ → ℝ) (K₀ : ℝ) (Ktop : WithTop ℝ) : ℝ :=
  match Ktop with
  | ⊤ => 0
  | (k : ℝ) => max 1 (sSup ((fun x ↦ (g x - k) / (k - x)) '' Set.Ioo K₀ k))

/-- Unapplied definitional unfolding of `rightBoundLip`. -/
lemma rightBoundLip_def (g : ℝ → ℝ) (K₀ : ℝ) :
    rightBoundLip g K₀ = fun Ktop ↦
      match Ktop with
      | ⊤ => 0
      | (k : ℝ) => max 1 (sSup ((fun x ↦ (g x - k) / (k - x)) '' Set.Ioo K₀ k)) := by rfl

@[simp, grind =]
lemma rightBoundLip_top (g : ℝ → ℝ) (K₀ : ℝ) : rightBoundLip g K₀ ⊤ = 0 := by rfl

@[simp, grind =]
lemma rightBoundLip_coe (g : ℝ → ℝ) (K₀ k : ℝ) :
    rightBoundLip g K₀ (k : WithTop ℝ) =
      max 1 (sSup ((fun x ↦ (g x - k) / (k - x)) '' Set.Ioo K₀ k)) := by rfl

/-- Smaller one-sided Lipschitz constant $L_{2i+1} = \min\{L_{2i+1}^-, L_{2i+1}^+\}$ extracted to
`ℝ` (defaulting to $0$ at $\infty$). -/
noncomputable def minLip (Lminus Lplus : ℕ → WithTop ℝ) (i : ℕ) : ℝ :=
  (min (Lminus i) (Lplus i)).untopD 0

/-- Unapplied definitional unfolding of `minLip`. -/
lemma minLip_def (Lminus Lplus : ℕ → WithTop ℝ) :
    minLip Lminus Lplus = fun i ↦ (min (Lminus i) (Lplus i)).untopD 0 := by rfl

@[simp, grind =]
lemma minLip_apply (Lminus Lplus : ℕ → WithTop ℝ) (i : ℕ) :
    minLip Lminus Lplus i = (min (Lminus i) (Lplus i)).untopD 0 := by rfl

/-- Combined Lipschitz constant $\bar{L} = \max\{L_0^+, L_{j_0}^-, L_{2i+1} : i \in I\}$. -/
noncomputable def barL (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ :=
  (insert (leftBoundLip g (K 0) Ktop)
    (insert (rightBoundLip g (K 0) Ktop)
      ((oddPairIdxSet j₀).image (minLip Lminus Lplus)))).max' (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `barL`. -/
lemma barL_def (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    barL g j₀ K Ktop Lminus Lplus =
      (insert (leftBoundLip g (K 0) Ktop)
        (insert (rightBoundLip g (K 0) Ktop)
          ((oddPairIdxSet j₀).image (minLip Lminus Lplus)))).max'
            (Finset.insert_nonempty _ _) := by rfl

/-- Subset $I^+ = \{i \in I : L_{2i+1}^+ \le L_{2i+1}^-\}$ where the right Lipschitz constant at
$K_{2i+1}$ is minimal. -/
noncomputable def iPlusSet (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) : Finset ℕ :=
  (oddPairIdxSet j₀).filter fun i ↦ Lplus i ≤ Lminus i

/-- Definitional unfolding of `iPlusSet`. -/
lemma iPlusSet_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    iPlusSet j₀ Lminus Lplus = (oddPairIdxSet j₀).filter fun i ↦ Lplus i ≤ Lminus i := by rfl

@[simp, grind =]
lemma mem_iPlusSet {j₀ : ℕ} {Lminus Lplus : ℕ → WithTop ℝ} {i : ℕ} :
    i ∈ iPlusSet j₀ Lminus Lplus ↔ i < j₀ / 2 ∧ Lplus i ≤ Lminus i := by
  change i ∈ (oddPairIdxSet j₀).filter (fun i ↦ Lplus i ≤ Lminus i) ↔ _
  rw [Finset.mem_filter, mem_oddPairIdxSet]

/-- Subset $I^- = \{i \in I : L_{2i+1}^- < L_{2i+1}^+\}$ where the left Lipschitz constant at
$K_{2i+1}$ is strictly smaller. -/
noncomputable def iMinusSet (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) : Finset ℕ :=
  (oddPairIdxSet j₀).filter fun i ↦ Lminus i < Lplus i

/-- Definitional unfolding of `iMinusSet`. -/
lemma iMinusSet_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    iMinusSet j₀ Lminus Lplus = (oddPairIdxSet j₀).filter fun i ↦ Lminus i < Lplus i := by rfl

@[simp, grind =]
lemma mem_iMinusSet {j₀ : ℕ} {Lminus Lplus : ℕ → WithTop ℝ} {i : ℕ} :
    i ∈ iMinusSet j₀ Lminus Lplus ↔ i < j₀ / 2 ∧ Lminus i < Lplus i := by
  change i ∈ (oddPairIdxSet j₀).filter (fun i ↦ Lminus i < Lplus i) ↔ _
  rw [Finset.mem_filter, mem_oddPairIdxSet]

/-- Partition identity $I^+ \cup I^- = I$. -/
lemma iPlusSet_union_iMinusSet (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    iPlusSet j₀ Lminus Lplus ∪ iMinusSet j₀ Lminus Lplus = oddPairIdxSet j₀ := by
  ext i
  simp only [Finset.mem_union, mem_iPlusSet, mem_iMinusSet, mem_oddPairIdxSet]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦
    (le_or_gt (Lplus i) (Lminus i)).imp (And.intro hi) (And.intro hi)⟩

/-- Disjointness $I^+ \cap I^- = \emptyset$. -/
lemma disjoint_iPlusSet_iMinusSet (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    Disjoint (iPlusSet j₀ Lminus Lplus) (iMinusSet j₀ Lminus Lplus) := by
  rw [Finset.disjoint_left]
  intro i hiplus himinus
  exact not_lt_of_ge (mem_iPlusSet.mp hiplus).2 (mem_iMinusSet.mp himinus).2

/-- Dichotomy for indices in $I$: either $i \in I^+$ or $i \in I^-$. -/
lemma mem_iPlusSet_or_mem_iMinusSet {j₀ i : ℕ} (Lminus Lplus : ℕ → WithTop ℝ) (hi : i < j₀ / 2) :
    i ∈ iPlusSet j₀ Lminus Lplus ∨ i ∈ iMinusSet j₀ Lminus Lplus :=
  (le_or_gt (Lplus i) (Lminus i)).imp (fun h ↦ mem_iPlusSet.mpr ⟨hi, h⟩)
    (fun h ↦ mem_iMinusSet.mpr ⟨hi, h⟩)

private lemma bddAbove_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc a b, f x ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨C, fun x hx ↦ le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC x hx)⟩

namespace IsArbEquilibriaMap

variable {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}

/-- Positivity $1 \le j_0$. -/
lemma one_le_j₀ (h : IsArbEquilibriaMap g j₀ K Ktop) : 1 ≤ j₀ :=
  (isArbEquilibriaMap_iff.mp h).1

/-- Continuity of $g$. -/
lemma continuous (h : IsArbEquilibriaMap g j₀ K Ktop) : Continuous g :=
  (isArbEquilibriaMap_iff.mp h).2.1

/-- Strict inequality $K_j < K_{j+1}$ for $j + 1 < j_0$. -/
lemma lt_succ (h : IsArbEquilibriaMap g j₀ K Ktop) {j : ℕ} (hj : j + 1 < j₀) :
    K j < K (j + 1) :=
  (isArbEquilibriaMap_iff.mp h).2.2.1.1 j hj

/-- Strict inequality $K_{j_0 - 1} < K_{j_0}$ in `WithTop ℝ`. -/
lemma coe_pred_lt_Ktop (h : IsArbEquilibriaMap g j₀ K Ktop) :
    (K (j₀ - 1) : WithTop ℝ) < Ktop :=
  (isArbEquilibriaMap_iff.mp h).2.2.1.2

/-- Fixed-point property $g(K_j) = K_j$ for $j < j_0$. -/
lemma map_K (h : IsArbEquilibriaMap g j₀ K Ktop) {j : ℕ} (hj : j < j₀) : g (K j) = K j :=
  (isArbEquilibriaMap_iff.mp h).2.2.2.1.1 j hj

/-- `K j` is a fixed point of $g$ for $j < j_0$. -/
lemma isFixedPt_K (h : IsArbEquilibriaMap g j₀ K Ktop) {j : ℕ} (hj : j < j₀) :
    Function.IsFixedPt g (K j) :=
  h.map_K hj

/-- Fixed-point property at a finite upper endpoint $K_{j_0} = k$. -/
lemma map_of_Ktop_eq (h : IsArbEquilibriaMap g j₀ K Ktop) {k : ℝ}
    (hk : Ktop = (k : WithTop ℝ)) : g k = k :=
  (isArbEquilibriaMap_iff.mp h).2.2.2.1.2 k hk

/-- Nonnegative displacement $g(x) - x \ge 0$ on even-indexed segments $(K_p, K_{p+1})$. -/
lemma even_sub_nonneg (h : IsArbEquilibriaMap g j₀ K Ktop) {p : ℕ} (hp : p < j₀) (he : Even p)
    {x : ℝ} (hx : x ∈ segIoo K j₀ Ktop p) : 0 ≤ g x - x :=
  ((isArbEquilibriaMap_iff.mp h).2.2.2.2.1 p hp).1 he x hx

/-- Nonpositive displacement $g(x) - x \le 0$ on odd-indexed segments $(K_p, K_{p+1})$. -/
lemma odd_sub_nonpos (h : IsArbEquilibriaMap g j₀ K Ktop) {p : ℕ} (hp : p < j₀) (ho : Odd p)
    {x : ℝ} (hx : x ∈ segIoo K j₀ Ktop p) : g x - x ≤ 0 :=
  ((isArbEquilibriaMap_iff.mp h).2.2.2.2.1 p hp).2 ho x hx

/-- Overpopulation condition when $K_{j_0} = \infty$: even $j_0$ and boundedness below on
$(K_{j_0 - 1}, \infty)$. -/
lemma even_and_bdd_of_top (h : IsArbEquilibriaMap g j₀ K Ktop) (htop : Ktop = ⊤) :
    Even j₀ ∧ ∃ b : ℝ, ∀ x : ℝ, K (j₀ - 1) < x → b ≤ g x ∧ g x ≤ x :=
  (isArbEquilibriaMap_iff.mp h).2.2.2.2.2 htop

/-- Strict monotonicity $K_p < K_q$ for $p < q < j_0$. -/
lemma lt_of_lt (h : IsArbEquilibriaMap g j₀ K Ktop) {p q : ℕ} (hpq : p < q) (hq : q < j₀) :
    K p < K q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hpq) with rfl | hpq'
    · exact h.lt_succ hq
    · exact lt_trans (ih hpq' (Nat.lt_of_succ_lt hq)) (h.lt_succ hq)

/-- Monotonicity $K_p \le K_q$ for $p \le q < j_0$. -/
lemma le_of_le (h : IsArbEquilibriaMap g j₀ K Ktop) {p q : ℕ} (hpq : p ≤ q) (hq : q < j₀) :
    K p ≤ K q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · exact (h.lt_of_lt hlt hq).le

/-- Every finite grid equilibrium $K_p$ ($p < j_0$) lies strictly below `Ktop`. -/
lemma coe_lt_Ktop (h : IsArbEquilibriaMap g j₀ K Ktop) {p : ℕ} (hp : p < j₀) :
    (K p : WithTop ℝ) < Ktop := by
  have hle : K p ≤ K (j₀ - 1) := h.le_of_le (by omega) (by omega)
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) h.coe_pred_lt_Ktop

/-- Strict monotonicity of `equilAt` for $p < q \le j_0$. -/
lemma equilAt_lt_equilAt (h : IsArbEquilibriaMap g j₀ K Ktop) {p q : ℕ} (hpq : p < q)
    (hq : q ≤ j₀) : equilAt K j₀ Ktop p < equilAt K j₀ Ktop q := by
  rw [equilAt_of_lt (lt_of_lt_of_le hpq hq)]
  rcases eq_or_lt_of_le hq with rfl | hq'
  · rw [equilAt_of_ge le_rfl]; exact h.coe_lt_Ktop hpq
  · rw [equilAt_of_lt hq']; exact WithTop.coe_lt_coe.mpr (h.lt_of_lt hpq hq')

/-- Monotonicity of `equilAt` across all natural indices. -/
lemma monotone_equilAt (h : IsArbEquilibriaMap g j₀ K Ktop) :
    Monotone (equilAt K j₀ Ktop) := by
  intro p q hpq
  by_cases hq : q < j₀
  · rw [equilAt_of_lt (lt_of_le_of_lt hpq hq), equilAt_of_lt hq]
    exact WithTop.coe_le_coe.mpr (h.le_of_le hpq hq)
  · rw [equilAt_of_ge (not_lt.mp hq)]
    by_cases hp : p < j₀
    · rw [equilAt_of_lt hp]; exact (h.coe_lt_Ktop hp).le
    · rw [equilAt_of_ge (not_lt.mp hp)]

/-- Every $x \in (K_0, K_{j_0})$ is either an interior grid equilibrium $K_p$ ($0 < p < j_0$) or
belongs to a unique open segment `segIoo K j₀ Ktop p` ($p < j_0$). -/
lemma eq_K_or_mem_segIoo (h : IsArbEquilibriaMap g j₀ K Ktop) {x : ℝ}
    (hx : x ∈ upperIoo (K 0) Ktop) :
    (∃ p : ℕ, 0 < p ∧ p < j₀ ∧ x = K p) ∨ ∃ p < j₀, x ∈ segIoo K j₀ Ktop p := by
  have hx' := mem_upperIoo.mp hx
  let S : Finset ℕ := (Finset.range j₀).filter fun p ↦ K p ≤ x
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.one_le_j₀, hx'.1.le⟩⟩
  let p : ℕ := S.max' hS
  have hp_mem : p ∈ S := Finset.max'_mem S hS
  have hp_lt : p < j₀ := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
  have hp_le : K p ≤ x := (Finset.mem_filter.mp hp_mem).2
  rcases eq_or_lt_of_le hp_le with heq | hKpx
  · refine Or.inl ⟨p, ?_, hp_lt, heq.symm⟩
    by_contra hp0
    have hpz : p = 0 := by omega
    exact hx'.1.ne (hpz ▸ heq)
  · refine Or.inr ⟨p, hp_lt, mem_segIoo_iff.mpr ⟨hKpx, ?_⟩⟩
    by_cases hp1 : p + 1 < j₀
    · rw [equilAt_of_lt hp1, WithTop.coe_lt_coe]
      by_contra hge
      have hmem1 : p + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1, not_lt.mp hge⟩
      exact absurd (Finset.le_max' S (p + 1) hmem1) (by omega)
    · rw [equilAt_of_ge (by omega)]; exact hx'.2

/-- Boundedness above of the difference-quotient set defining `leftBoundLip`. -/
lemma bddAbove_leftQuot (h : IsArbEquilibriaMap g j₀ K Ktop) :
    BddAbove ((fun x ↦ (K 0 - g x) / (x - K 0)) '' upperIoo (K 0) Ktop) := by
  let q : ℝ → ℝ := fun x ↦ (K 0 - g x) / (x - K 0)
  have hseg0 : ∀ x ∈ segIoo K j₀ Ktop 0, q x ≤ 0 := by
    intro x hx
    have hx_gt : K 0 < x := (mem_segIoo_iff.mp hx).1
    have hgx : 0 ≤ g x - x := h.even_sub_nonneg h.one_le_j₀ Even.zero hx
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hx_gt).le
  by_cases hj1 : j₀ = 1
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hseg_eq : segIoo K j₀ Ktop 0 = upperIoo (K 0) Ktop := segIoo_of_le_add_one (by omega)
    exact hseg0 x (hseg_eq.symm ▸ hx)
  · have hj0 := h.one_le_j₀
    have hj2 : 1 < j₀ := by omega
    have hK01 : K 0 < K 1 := h.lt_succ hj2
    cases Ktop with
    | coe k =>
      have hcont : ContinuousOn q (Set.Icc (K 1) k) :=
        (continuous_const.sub h.continuous).continuousOn.div
          (continuous_id.sub continuous_const).continuousOn
          fun x hx ↦ sub_ne_zero.mpr (lt_of_lt_of_le hK01 hx.1).ne'
      obtain ⟨M, hM⟩ := bddAbove_continuousOn_Icc hcont
      refine ⟨max 0 M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [upperIoo_coe] at hx
      rcases lt_or_ge x (K 1) with hx1 | hx1
      · have hx0 : x ∈ segIoo K j₀ (k : WithTop ℝ) 0 := by
          rw [segIoo_of_add_one_lt hj2]; exact ⟨hx.1, hx1⟩
        exact le_trans (hseg0 x hx0) (le_max_left _ _)
      · exact le_trans (hM x ⟨hx1, hx.2.le⟩) (le_max_right _ _)
    | top =>
      obtain ⟨_, b, hb⟩ := h.even_and_bdd_of_top rfl
      have hcont : ContinuousOn q (Set.Icc (K 1) (K (j₀ - 1))) :=
        (continuous_const.sub h.continuous).continuousOn.div
          (continuous_id.sub continuous_const).continuousOn
          fun x hx ↦ sub_ne_zero.mpr (lt_of_lt_of_le hK01 hx.1).ne'
      obtain ⟨M, hM⟩ := bddAbove_continuousOn_Icc hcont
      let B : ℝ := max (max 0 M) (|K 0 - b| / (K 1 - K 0))
      refine ⟨B, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [upperIoo_top] at hx
      rcases lt_or_ge x (K 1) with hx1 | hx1
      · have hx0 : x ∈ segIoo K j₀ ⊤ 0 := by
          rw [segIoo_of_add_one_lt hj2]; exact ⟨hx, hx1⟩
        exact le_trans (hseg0 x hx0) (le_trans (le_max_left _ _) (le_max_left _ _))
      · rcases le_or_gt x (K (j₀ - 1)) with hxj | hxj
        · exact le_trans (hM x ⟨hx1, hxj⟩) (le_trans (le_max_right _ _) (le_max_left _ _))
        · have hbx : b ≤ g x := (hb x hxj).1
          have h1j : K 1 ≤ K (j₀ - 1) := h.le_of_le (by omega) (by omega)
          have hden_pos : 0 < K 1 - K 0 := sub_pos.mpr hK01
          have hden_le : K 1 - K 0 ≤ x - K 0 := by linarith
          have hq_le : q x ≤ |K 0 - b| / (K 1 - K 0) := by
            calc
              (K 0 - g x) / (x - K 0) ≤ |K 0 - b| / (x - K 0) :=
                div_le_div_of_nonneg_right (le_trans (by linarith) (le_abs_self _))
                  (by linarith)
              _ ≤ |K 0 - b| / (K 1 - K 0) :=
                div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le
          exact le_trans hq_le (le_max_right _ _)

/-- Derived right-hand Lipschitz inequality $g(x) - K_0 \ge -L_0^+ (x - K_0)$ on
$(K_0, K_{j_0})$. -/
theorem sub_K₀_ge_neg_leftBoundLip_mul (h : IsArbEquilibriaMap g j₀ K Ktop) {x : ℝ}
    (hx : x ∈ upperIoo (K 0) Ktop) :
    -leftBoundLip g (K 0) Ktop * (x - K 0) ≤ g x - K 0 := by
  have hx_pos : 0 < x - K 0 := sub_pos.mpr (mem_upperIoo.mp hx).1
  have hsup : (K 0 - g x) / (x - K 0) ≤ leftBoundLip g (K 0) Ktop := by
    rw [leftBoundLip_apply]
    exact le_trans (le_csSup h.bddAbove_leftQuot ⟨x, hx, rfl⟩) (le_max_right _ _)
  have hmul := (div_le_iff₀ hx_pos).mp hsup
  linarith

end IsArbEquilibriaMap

/-- Lower bound $1 \le L_0^+$. -/
lemma one_le_leftBoundLip (g : ℝ → ℝ) (K₀ : ℝ) (Ktop : WithTop ℝ) :
    1 ≤ leftBoundLip g K₀ Ktop := by
  rw [leftBoundLip_apply]; exact le_max_left _ _

/-- Nonnegativity $0 \le L_{j_0}^-$. -/
lemma rightBoundLip_nonneg (g : ℝ → ℝ) (K₀ : ℝ) (Ktop : WithTop ℝ) :
    0 ≤ rightBoundLip g K₀ Ktop := by
  cases Ktop with
  | top => simp
  | coe k => rw [rightBoundLip_coe]; exact le_trans zero_le_one (le_max_left _ _)

/-- Lower bound $1 \le L_{j_0}^-$ when $K_{j_0} = k < \infty$. -/
lemma one_le_rightBoundLip_coe (g : ℝ → ℝ) (K₀ k : ℝ) :
    1 ≤ rightBoundLip g K₀ (k : WithTop ℝ) := by
  rw [rightBoundLip_coe]; exact le_max_left _ _

private lemma div_add_one_le_div_add_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (a + 1) ≤ b / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

namespace IsAdmissibleArbEquilibria

variable {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}

/-- Underlying `IsArbEquilibriaMap` structure. -/
lemma toArbEquilibriaMap (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) :
    IsArbEquilibriaMap g j₀ K Ktop :=
  (isAdmissibleArbEquilibria_iff.mp h).1

/-- Underlying `IsArbOneSidedLip` bounds. -/
lemma toOneSidedLip (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) :
    IsArbOneSidedLip g j₀ K Ktop Lminus Lplus :=
  (isAdmissibleArbEquilibria_iff.mp h).2.1

/-- Finiteness $\min\{L_{2i+1}^-, L_{2i+1}^+\} < \infty$ for $i < j_0 / 2$. -/
lemma min_lt_top (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) {i : ℕ}
    (hi : i < j₀ / 2) : min (Lminus i) (Lplus i) < ⊤ :=
  (isAdmissibleArbEquilibria_iff.mp h).2.2.1 i hi

/-- Parity or local left-Lipschitz regularity at $K_{j_0}$. -/
lemma even_or_leftLip (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) :
    Even j₀ ∨ ∃ k : ℝ, Ktop = (k : WithTop ℝ) ∧
      ∃ ε > 0, ∃ Lstar > 0, ∀ x ∈ Set.Ioo (k - ε) k, g x - k ≤ Lstar * (k - x) :=
  (isAdmissibleArbEquilibria_iff.mp h).2.2.2

/-- Coercion of `minLip` back to `WithTop ℝ` recovers $\min\{L_{2i+1}^-, L_{2i+1}^+\}$. -/
lemma coe_minLip (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) {i : ℕ}
    (hi : i < j₀ / 2) :
    ((minLip Lminus Lplus i : ℝ) : WithTop ℝ) = min (Lminus i) (Lplus i) := by
  have hlt := h.min_lt_top hi
  rw [minLip_apply]
  cases hmin : min (Lminus i) (Lplus i) with
  | top => exact absurd (hmin ▸ hlt) (lt_irrefl ⊤)
  | coe r => rfl

/-- Positivity $0 < L_{2i+1}$ for $i < j_0 / 2$. -/
lemma minLip_pos (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) {i : ℕ}
    (hi : i < j₀ / 2) : 0 < minLip Lminus Lplus i := by
  have hp : (0 : WithTop ℝ) < Lplus i := ((isArbOneSidedLip_iff.mp h.toOneSidedLip).1 i hi).1
  have hm : (0 : WithTop ℝ) < Lminus i :=
    ((isArbOneSidedLip_iff.mp h.toOneSidedLip).2 i (by omega)).1
  have h0 : (0 : WithTop ℝ) < ((minLip Lminus Lplus i : ℝ) : WithTop ℝ) := by
    rw [h.coe_minLip hi]; exact lt_min hm hp
  exact WithTop.coe_lt_coe.mp h0

/-- For $i \in I^+$, $K_{2i+1} - g(x) \le L_{2i+1} (x - K_{2i+1})$ on $(K_{2i+1}, K_{2i+2})$. -/
lemma right_lip_of_mem_iPlusSet (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) {i : ℕ}
    (hi : i ∈ iPlusSet j₀ Lminus Lplus) {x : ℝ} (hx : x ∈ segIoo K j₀ Ktop (2 * i + 1)) :
    K (2 * i + 1) - g x ≤ minLip Lminus Lplus i * (x - K (2 * i + 1)) := by
  obtain ⟨hi_lt, hle⟩ := mem_iPlusSet.mp hi
  have hLp : Lplus i = ((minLip Lminus Lplus i : ℝ) : WithTop ℝ) := by
    rw [h.coe_minLip hi_lt, min_eq_right hle]
  exact ((isArbOneSidedLip_iff.mp h.toOneSidedLip).1 i hi_lt).2 _ hLp x hx

/-- For $i \in I^-$, $g(x) - K_{2i+1} \le L_{2i+1} (K_{2i+1} - x)$ on $(K_{2i}, K_{2i+1})$. -/
lemma left_lip_of_mem_iMinusSet (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) {i : ℕ}
    (hi : i ∈ iMinusSet j₀ Lminus Lplus) {x : ℝ} (hx : x ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1))) :
    g x - K (2 * i + 1) ≤ minLip Lminus Lplus i * (K (2 * i + 1) - x) := by
  obtain ⟨hi_lt, hlt⟩ := mem_iMinusSet.mp hi
  have hLm : Lminus i = ((minLip Lminus Lplus i : ℝ) : WithTop ℝ) := by
    rw [h.coe_minLip hi_lt, min_eq_left hlt.le]
  have heq : equilAt K j₀ Ktop (2 * i + 1) = (K (2 * i + 1) : WithTop ℝ) :=
    equilAt_of_lt (by omega)
  exact ((isArbOneSidedLip_iff.mp h.toOneSidedLip).2 i (by omega)).2 _ _ hLm heq x hx

/-- Boundedness above of the difference-quotient set defining `rightBoundLip` when
$K_{j_0} = k < \infty$. -/
lemma bddAbove_rightQuot {k : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K (k : WithTop ℝ) Lminus Lplus) :
    BddAbove ((fun x ↦ (g x - k) / (k - x)) '' Set.Ioo (K 0) k) := by
  let q : ℝ → ℝ := fun x ↦ (g x - k) / (k - x)
  have hmap := h.toArbEquilibriaMap
  rcases h.even_or_leftLip with heven | ⟨k', hk', ε, hε, Lstar, hLstar, hloc⟩
  · have hj2 : 2 ≤ j₀ := by
      rcases heven with ⟨m, rfl⟩; have := hmap.one_le_j₀; omega
    have hK_lt_k : K (j₀ - 1) < k := WithTop.coe_lt_coe.mp hmap.coe_pred_lt_Ktop
    have hcont : ContinuousOn q (Set.Icc (K 0) (K (j₀ - 1))) :=
      (hmap.continuous.sub continuous_const).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn
        fun x hx ↦ sub_ne_zero.mpr (lt_of_le_of_lt hx.2 hK_lt_k).ne'
    obtain ⟨M, hM⟩ := bddAbove_continuousOn_Icc hcont
    refine ⟨max 0 M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt x (K (j₀ - 1)) with hxj | hxj
    · exact le_trans (hM x ⟨hx.1.le, hxj⟩) (le_max_right _ _)
    · have hodd : Odd (j₀ - 1) := by
        rcases heven with ⟨m, rfl⟩; refine ⟨m - 1, ?_⟩; omega
      have hx_seg : x ∈ segIoo K j₀ (k : WithTop ℝ) (j₀ - 1) := by
        rw [segIoo_of_le_add_one (by omega), upperIoo_coe]; exact ⟨hxj, hx.2⟩
      have hgx : g x - x ≤ 0 := hmap.odd_sub_nonpos (by omega) hodd hx_seg
      have hq_nonpos : q x ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (sub_pos.mpr hx.2).le
      exact le_trans hq_nonpos (le_max_left _ _)
  · cases WithTop.coe_inj.mp hk'
    have hcont : ContinuousOn q (Set.Icc (K 0) (k - ε)) :=
      (hmap.continuous.sub continuous_const).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn
        fun x hx ↦ sub_ne_zero.mpr (by linarith [hx.2])
    obtain ⟨M, hM⟩ := bddAbove_continuousOn_Icc hcont
    refine ⟨max M Lstar, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt x (k - ε) with hxε | hxε
    · exact le_trans (hM x ⟨hx.1.le, hxε⟩) (le_max_left _ _)
    · have hle : (g x - k) / (k - x) ≤ Lstar :=
        (div_le_iff₀ (sub_pos.mpr hx.2)).mpr (hloc x ⟨hxε, hx.2⟩)
      exact le_trans hle (le_max_right _ _)

/-- Derived left-hand Lipschitz inequality $g(x) - k \le L_{j_0}^- (k - x)$ on $(K_0, k)$ when
$K_{j_0} = k < \infty$. -/
theorem sub_coe_le_rightBoundLip_mul {k : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K (k : WithTop ℝ) Lminus Lplus) {x : ℝ}
    (hx : x ∈ Set.Ioo (K 0) k) :
    g x - k ≤ rightBoundLip g (K 0) (k : WithTop ℝ) * (k - x) := by
  have hx_pos : 0 < k - x := sub_pos.mpr hx.2
  have hsup : (g x - k) / (k - x) ≤ rightBoundLip g (K 0) (k : WithTop ℝ) := by
    rw [rightBoundLip_coe]
    exact le_trans (le_csSup h.bddAbove_rightQuot ⟨x, hx, rfl⟩) (le_max_right _ _)
  exact (div_le_iff₀ hx_pos).mp hsup

end IsAdmissibleArbEquilibria

/-- Bound $L_0^+ \le \bar{L}$. -/
lemma leftBoundLip_le_barL (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    leftBoundLip g (K 0) Ktop ≤ barL g j₀ K Ktop Lminus Lplus := by
  rw [barL_def]
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- Bound $L_{j_0}^- \le \bar{L}$. -/
lemma rightBoundLip_le_barL (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    rightBoundLip g (K 0) Ktop ≤ barL g j₀ K Ktop Lminus Lplus := by
  rw [barL_def]
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

/-- Bound $L_{2i+1} \le \bar{L}$ for $i < j_0 / 2$. -/
lemma minLip_le_barL (g : ℝ → ℝ) {j₀ i : ℕ} (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (hi : i < j₀ / 2) :
    minLip Lminus Lplus i ≤ barL g j₀ K Ktop Lminus Lplus := by
  rw [barL_def]
  refine Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
  exact Finset.mem_image.mpr ⟨i, mem_oddPairIdxSet.mpr hi, rfl⟩

/-- Lower bound $1 \le \bar{L}$. -/
lemma one_le_barL (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    1 ≤ barL g j₀ K Ktop Lminus Lplus :=
  le_trans (one_le_leftBoundLip g (K 0) Ktop) (leftBoundLip_le_barL g j₀ K Ktop Lminus Lplus)

/-- Threshold $\bar{L} / (\bar{L} + 1)$ lies strictly inside $(0, 1)$. -/
lemma barL_div_add_one_mem_Ioo (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : 1 ≤ barL g j₀ K Ktop Lminus Lplus := one_le_barL g j₀ K Ktop Lminus Lplus
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-! ### 2. Global Invariance, Monotone Segment Attractors, and Counterexamples -/

/-- Forward invariance $G(\alpha, \cdot) : (K_0, K_{j_0}) \to (K_0, K_{j_0})$ for
$\alpha \in (\max\{L_{j_0}^- / (1 + L_{j_0}^-), L_0^+ / (1 + L_0^+)\}, 1]$ under endpoint
one-sided Lipschitz bounds. -/
theorem mapsTo_pbcMap_upperIoo_of_endpoint_lip {g : ℝ → ℝ} {K₀ L₀ Lj₀ α : ℝ} {Ktop : WithTop ℝ}
    (hL₀ : 0 ≤ L₀) (hLj₀ : 0 ≤ Lj₀)
    (hleft : ∀ x ∈ upperIoo K₀ Ktop, -L₀ * (x - K₀) ≤ g x - K₀)
    (hright : ∀ k : ℝ, Ktop = (k : WithTop ℝ) → ∀ x ∈ Set.Ioo K₀ k, g x - k ≤ Lj₀ * (k - x))
    (hα : α ∈ Set.Ioc (max (Lj₀ / (1 + Lj₀)) (L₀ / (1 + L₀))) 1) :
    Set.MapsTo (pbcMap g α) (upperIoo K₀ Ktop) (upperIoo K₀ Ktop) := by
  intro x hx
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simpa [pbcMap_one] using hx
  · have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hx' := mem_upperIoo.mp hx
    have hαL₀ : L₀ / (1 + L₀) < α := lt_of_le_of_lt (le_max_right _ _) hα.1
    have hcoef₀ : 0 < (1 + L₀) * α - L₀ := by
      have := (div_lt_iff₀ (by linarith)).mp hαL₀; linarith
    have hlow : K₀ < pbcMap g α x := by
      have hgx := hleft x hx
      have hid : pbcMap g α x - K₀ = (1 - α) * (g x - K₀) + α * (x - K₀) := by
        rw [pbcMap_apply]; ring
      have hpos : 0 < pbcMap g α x - K₀ := by
        rw [hid]
        calc
          0 < ((1 + L₀) * α - L₀) * (x - K₀) := mul_pos hcoef₀ (sub_pos.mpr hx'.1)
          _ ≤ (1 - α) * (g x - K₀) + α * (x - K₀) := by nlinarith
      linarith
    rw [mem_upperIoo]
    refine ⟨hlow, ?_⟩
    cases Ktop with
    | top => exact WithTop.coe_lt_top _
    | coe k =>
      rw [WithTop.coe_lt_coe]
      have hx_k : x < k := WithTop.coe_lt_coe.mp hx'.2
      have hgk := hright k rfl x ⟨hx'.1, hx_k⟩
      have hαLj : Lj₀ / (1 + Lj₀) < α := lt_of_le_of_lt (le_max_left _ _) hα.1
      have hcoefj : 0 < (1 + Lj₀) * α - Lj₀ := by
        have := (div_lt_iff₀ (by linarith)).mp hαLj; linarith
      have hid : k - pbcMap g α x = (1 - α) * (k - g x) + α * (k - x) := by
        rw [pbcMap_apply]; ring
      have hpos : 0 < k - pbcMap g α x := by
        rw [hid]
        calc
          0 < ((1 + Lj₀) * α - Lj₀) * (k - x) := mul_pos hcoefj (sub_pos.mpr hx_k)
          _ ≤ (1 - α) * (k - g x) + α * (k - x) := by nlinarith
      linarith

/-- Forward invariance of $(K_0, K_{j_0})$ under `pbcMap g α` for every
$\alpha \in (\bar{L} / (\bar{L} + 1), 1]$ under `IsAdmissibleArbEquilibria`. -/
theorem IsAdmissibleArbEquilibria.mapsTo_pbcMap_upperIoo
    {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} {α : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hα : α ∈ Set.Ioc
      (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1) :
    Set.MapsTo (pbcMap g α) (upperIoo (K 0) Ktop) (upperIoo (K 0) Ktop) := by
  set L₀ := leftBoundLip g (K 0) Ktop
  set Lj₀ := rightBoundLip g (K 0) Ktop
  have hL₀_nn : 0 ≤ L₀ := le_trans zero_le_one (one_le_leftBoundLip _ _ _)
  have hLj₀_nn : 0 ≤ Lj₀ := rightBoundLip_nonneg _ _ _
  have ha_le : max (Lj₀ / (1 + Lj₀)) (L₀ / (1 + L₀)) ≤
      barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1) := by
    refine max_le ?_ ?_
    · simpa [add_comm] using
        div_add_one_le_div_add_one hLj₀_nn (rightBoundLip_le_barL g j₀ K Ktop Lminus Lplus)
    · simpa [add_comm] using
        div_add_one_le_div_add_one hL₀_nn (leftBoundLip_le_barL g j₀ K Ktop Lminus Lplus)
  refine mapsTo_pbcMap_upperIoo_of_endpoint_lip hL₀_nn hLj₀_nn
    (fun x hx ↦ h.toArbEquilibriaMap.sub_K₀_ge_neg_leftBoundLip_mul hx)
    (fun k hk x hx ↦ ?_) ⟨lt_of_le_of_lt ha_le hα.1, hα.2⟩
  subst hk
  exact h.sub_coe_le_rightBoundLip_mul hx

/-- For $i \in I^-$ and $\alpha \in (\bar{L}/(\bar{L} + 1), 1)$, `pbcMap g α` maps
$(K_{2i}, K_{2i+1})$ into itself with $x \le G(\alpha, x)$. -/
theorem step_Ioo_of_mem_iMinusSet {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {α x₀ : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iMinusSet j₀ Lminus Lplus)
    (hα : α ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1)
    (hx₀ : x₀ ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1))) :
    x₀ ≤ pbcMap g α x₀ ∧ pbcMap g α x₀ ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1)) := by
  have hi_lt : i < j₀ / 2 := (mem_iMinusSet.mp hi).1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hx_seg : x₀ ∈ segIoo K j₀ Ktop (2 * i) := by
    rw [segIoo_of_add_one_lt (by omega)]; exact hx₀
  have hgx_ge : 0 ≤ g x₀ - x₀ :=
    h.toArbEquilibriaMap.even_sub_nonneg (by omega) ⟨i, by ring⟩ hx_seg
  have hstep_ge : x₀ ≤ pbcMap g α x₀ := by
    linarith [mul_nonneg h1α.le hgx_ge, pbcMap_sub_self g α x₀]
  set L := minLip Lminus Lplus i
  have hL_pos : 0 < L := h.minLip_pos hi_lt
  have hαL : L / (L + 1) < α := lt_of_le_of_lt
    (div_add_one_le_div_add_one hL_pos.le (minLip_le_barL g K Ktop Lminus Lplus hi_lt)) hα.1
  have hcoef : 0 < (1 + L) * α - L := by
    have := (div_lt_iff₀ (by linarith)).mp hαL; linarith
  have hlip := h.left_lip_of_mem_iMinusSet hi hx₀
  have hid : K (2 * i + 1) - pbcMap g α x₀ =
      (1 - α) * (K (2 * i + 1) - g x₀) + α * (K (2 * i + 1) - x₀) := by
    rw [pbcMap_apply]; ring
  have hlt_top : pbcMap g α x₀ < K (2 * i + 1) := by
    have hpos : 0 < K (2 * i + 1) - pbcMap g α x₀ := by
      rw [hid]
      calc
        0 < ((1 + L) * α - L) * (K (2 * i + 1) - x₀) := mul_pos hcoef (sub_pos.mpr hx₀.2)
        _ ≤ (1 - α) * (K (2 * i + 1) - g x₀) + α * (K (2 * i + 1) - x₀) := by nlinarith
    linarith
  exact ⟨hstep_ge, lt_of_lt_of_le hx₀.1 hstep_ge, hlt_top⟩

/-- Forward invariance of $[K_{2i}, K_{2i+1}]$ under `pbcMap g α` for $i \in I^-$ and
$\alpha \in (\bar{L}/(\bar{L} + 1), 1)$. -/
theorem mapsTo_Icc_of_mem_iMinusSet {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {α : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iMinusSet j₀ Lminus Lplus)
    (hα : α ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Icc (K (2 * i)) (K (2 * i + 1)))
      (Set.Icc (K (2 * i)) (K (2 * i + 1))) := by
  have hi_lt : i < j₀ / 2 := (mem_iMinusSet.mp hi).1
  have hKlt : K (2 * i) < K (2 * i + 1) := h.toArbEquilibriaMap.lt_succ (by omega)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rw [pbcMap_of_isFixedPt (h.toArbEquilibriaMap.isFixedPt_K (by omega))]; exact ⟨le_rfl, hKlt.le⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · rw [pbcMap_of_isFixedPt (h.toArbEquilibriaMap.isFixedPt_K (by omega))]
      exact ⟨hKlt.le, le_rfl⟩
    · have hm := (step_Ioo_of_mem_iMinusSet h hi hα ⟨hx1, hx2⟩).2
      exact ⟨hm.1.le, hm.2.le⟩

/-- Trajectory invariance and monotonicity on $(K_{2i}, K_{2i+1})$ for $i \in I^-$ and controls in
$(\bar{L}/(\bar{L} + 1), 1)$. -/
theorem monotone_Ioo_of_mem_iMinusSet {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {αSeq x : ℕ → ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iMinusSet j₀ Lminus Lplus)
    (hαSeq : ∀ n : ℕ, αSeq n ∈
      Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1)
    (hx : IsPBCSolution g αSeq x) (hx₀ : x 0 ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1))) :
    (∀ n : ℕ, x n ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1))) ∧ Monotone x := by
  have hmem : ∀ n : ℕ, x n ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1)) := by
    intro n; induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [hx.step_eq_pbcMap n]
      exact (step_Ioo_of_mem_iMinusSet h hi (hαSeq n) ih).2
  refine ⟨hmem, monotone_nat_of_le_succ fun n ↦ ?_⟩
  rw [hx.step_eq_pbcMap n]
  exact (step_Ioo_of_mem_iMinusSet h hi (hαSeq n) (hmem n)).1

/-- Monotone convergence on $(K_{2i}, K_{2i+1})$ for $i \in I^-$ when controls lie in
$[\alpha_*, \alpha^*] \subset (\bar{L}/(\bar{L} + 1), 1)$. -/
theorem tendsto_Ioo_of_mem_iMinusSet {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iMinusSet j₀ Lminus Lplus)
    (hαStar : barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1) < αStar)
    (hαTop : αTop < 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx₀ : x 0 ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1))) :
    Monotone x ∧ ∃ xLim : ℝ, Filter.Tendsto x Filter.atTop (nhds xLim) ∧
      Function.IsFixedPt g xLim ∧
      (xLim = K (2 * i + 1) ∨ xLim ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1))) := by
  have hbar := barL_div_add_one_mem_Ioo g j₀ K Ktop Lminus Lplus
  have hαIoo : ∀ n : ℕ, αSeq n ∈
      Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1 :=
    fun n ↦ ⟨lt_of_lt_of_le hαStar (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop⟩
  obtain ⟨hmem, hmono⟩ := monotone_Ioo_of_mem_iMinusSet h hi hαIoo hx hx₀
  have hbdd : BddAbove (Set.range x) := ⟨K (2 * i + 1), by rintro _ ⟨n, rfl⟩; exact (hmem n).2.le⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hαTop_pos : 0 < αTop :=
    lt_of_lt_of_le (lt_trans hbar.1 hαStar) (le_trans (hαSeq 0).1 (hαSeq 0).2)
  have hfix := isFixedPt_of_tendsto_isPBCSolution h.toArbEquilibriaMap.continuous hx
    ⟨hαTop_pos, hαTop⟩ (fun n ↦ ⟨le_trans (lt_trans hbar.1 hαStar).le (hαSeq n).1, (hαSeq n).2⟩)
    hlim
  have hx0_le : x 0 ≤ ⨆ n, x n := le_ciSup hbdd 0
  have hle_K : ⨆ n, x n ≤ K (2 * i + 1) := ciSup_le fun n ↦ (hmem n).2.le
  refine ⟨hmono, ⨆ n, x n, hlim, hfix, ?_⟩
  rcases eq_or_lt_of_le hle_K with heq | hlt
  · exact Or.inl heq
  · exact Or.inr ⟨lt_of_lt_of_le hx₀.1 hx0_le, hlt⟩

/-- For $i \in I^+$ and $\alpha \in (\bar{L}/(\bar{L} + 1), 1)$, `pbcMap g α` maps
`segIoo K j₀ Ktop (2 * i + 1)` into itself with $G(\alpha, x) \le x$. -/
theorem step_segIoo_of_mem_iPlusSet {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {α x₀ : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iPlusSet j₀ Lminus Lplus)
    (hα : α ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1)
    (hx₀ : x₀ ∈ segIoo K j₀ Ktop (2 * i + 1)) :
    pbcMap g α x₀ ≤ x₀ ∧ pbcMap g α x₀ ∈ segIoo K j₀ Ktop (2 * i + 1) := by
  have hi_lt : i < j₀ / 2 := (mem_iPlusSet.mp hi).1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hgx_le : g x₀ - x₀ ≤ 0 :=
    h.toArbEquilibriaMap.odd_sub_nonpos (by omega) ⟨i, rfl⟩ hx₀
  have hstep_le : pbcMap g α x₀ ≤ x₀ := by
    linarith [mul_nonpos_of_nonneg_of_nonpos h1α.le hgx_le, pbcMap_sub_self g α x₀]
  have hx₀' := mem_segIoo_iff.mp hx₀
  set L := minLip Lminus Lplus i
  have hL_pos : 0 < L := h.minLip_pos hi_lt
  have hαL : L / (L + 1) < α := lt_of_le_of_lt
    (div_add_one_le_div_add_one hL_pos.le (minLip_le_barL g K Ktop Lminus Lplus hi_lt)) hα.1
  have hcoef : 0 < (1 + L) * α - L := by
    have := (div_lt_iff₀ (by linarith)).mp hαL; linarith
  have hlip := h.right_lip_of_mem_iPlusSet hi hx₀
  have hid : pbcMap g α x₀ - K (2 * i + 1) =
      (1 - α) * (g x₀ - K (2 * i + 1)) + α * (x₀ - K (2 * i + 1)) := by
    rw [pbcMap_apply]; ring
  have hgt_bot : K (2 * i + 1) < pbcMap g α x₀ := by
    have hpos : 0 < pbcMap g α x₀ - K (2 * i + 1) := by
      rw [hid]
      calc
        0 < ((1 + L) * α - L) * (x₀ - K (2 * i + 1)) := mul_pos hcoef (sub_pos.mpr hx₀'.1)
        _ ≤ (1 - α) * (g x₀ - K (2 * i + 1)) + α * (x₀ - K (2 * i + 1)) := by nlinarith
    linarith
  exact ⟨hstep_le, mem_segIoo_iff.mpr
    ⟨hgt_bot, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hstep_le) hx₀'.2⟩⟩

/-- Trajectory invariance and antitonicity on `segIoo K j₀ Ktop (2 * i + 1)` for $i \in I^+$ and
controls in $(\bar{L}/(\bar{L} + 1), 1)$. -/
theorem antitone_segIoo_of_mem_iPlusSet {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {αSeq x : ℕ → ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iPlusSet j₀ Lminus Lplus)
    (hαSeq : ∀ n : ℕ, αSeq n ∈
      Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1)
    (hx : IsPBCSolution g αSeq x) (hx₀ : x 0 ∈ segIoo K j₀ Ktop (2 * i + 1)) :
    (∀ n : ℕ, x n ∈ segIoo K j₀ Ktop (2 * i + 1)) ∧ Antitone x := by
  have hmem : ∀ n : ℕ, x n ∈ segIoo K j₀ Ktop (2 * i + 1) := by
    intro n; induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [hx.step_eq_pbcMap n]
      exact (step_segIoo_of_mem_iPlusSet h hi (hαSeq n) ih).2
  refine ⟨hmem, antitone_nat_of_succ_le fun n ↦ ?_⟩
  rw [hx.step_eq_pbcMap n]
  exact (step_segIoo_of_mem_iPlusSet h hi (hαSeq n) (hmem n)).1

/-- Antitone convergence on $(K_{2i+1}, K_{2i+2})$ (`segIoo K j₀ Ktop (2 * i + 1)`) for $i \in I^+$
when controls lie in $[\alpha_*, \alpha^*] \subset (\bar{L}/(\bar{L} + 1), 1)$, repairing the
printed limit interval $(K_{2i}, K_{2i+1})$. -/
theorem tendsto_segIoo_of_mem_iPlusSet {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iPlusSet j₀ Lminus Lplus)
    (hαStar : barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1) < αStar)
    (hαTop : αTop < 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx₀ : x 0 ∈ segIoo K j₀ Ktop (2 * i + 1)) :
    Antitone x ∧ ∃ xLim : ℝ, Filter.Tendsto x Filter.atTop (nhds xLim) ∧
      Function.IsFixedPt g xLim ∧
      (xLim = K (2 * i + 1) ∨ xLim ∈ segIoo K j₀ Ktop (2 * i + 1)) := by
  have hbar := barL_div_add_one_mem_Ioo g j₀ K Ktop Lminus Lplus
  have hαIoo : ∀ n : ℕ, αSeq n ∈
      Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1 :=
    fun n ↦ ⟨lt_of_lt_of_le hαStar (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop⟩
  obtain ⟨hmem, hanti⟩ := antitone_segIoo_of_mem_iPlusSet h hi hαIoo hx hx₀
  have hbdd : BddBelow (Set.range x) :=
    ⟨K (2 * i + 1), by rintro _ ⟨n, rfl⟩; exact (mem_segIoo_iff.mp (hmem n)).1.le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hαTop_pos : 0 < αTop :=
    lt_of_lt_of_le (lt_trans hbar.1 hαStar) (le_trans (hαSeq 0).1 (hαSeq 0).2)
  have hfix := isFixedPt_of_tendsto_isPBCSolution h.toArbEquilibriaMap.continuous hx
    ⟨hαTop_pos, hαTop⟩ (fun n ↦ ⟨le_trans (lt_trans hbar.1 hαStar).le (hαSeq n).1, (hαSeq n).2⟩)
    hlim
  have hK_le : K (2 * i + 1) ≤ ⨅ n, x n := le_ciInf fun n ↦ (mem_segIoo_iff.mp (hmem n)).1.le
  have hle_x0 : ⨅ n, x n ≤ x 0 := ciInf_le hbdd 0
  refine ⟨hanti, ⨅ n, x n, hlim, hfix, ?_⟩
  rcases eq_or_lt_of_le hK_le with heq | hgt
  · exact Or.inl heq.symm
  · refine Or.inr (mem_segIoo_iff.mpr ⟨hgt, ?_⟩)
    exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle_x0) (mem_segIoo_iff.mp hx₀).2

/-- Forward invariance of $(K_{2i+1}, K_{2i+3})$ under `pbcMap g α` when $i \in I^+$ and
$i + 1 \in I^-$. -/
theorem mapsTo_Ioo_of_iPlus_iMinus {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {α : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iPlusSet j₀ Lminus Lplus) (hi1 : i + 1 ∈ iMinusSet j₀ Lminus Lplus)
    (hα : α ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Ioo (K (2 * i + 1)) (K (2 * i + 3)))
      (Set.Ioo (K (2 * i + 1)) (K (2 * i + 3))) := by
  have hi1_lt : i + 1 < j₀ / 2 := (mem_iMinusSet.mp hi1).1
  have hK12 : K (2 * i + 1) < K (2 * i + 2) := h.toArbEquilibriaMap.lt_succ (by omega)
  have hK23 : K (2 * i + 2) < K (2 * i + 3) := h.toArbEquilibriaMap.lt_succ (by omega)
  intro x hx
  rcases lt_trichotomy x (K (2 * i + 2)) with hlt | rfl | hgt
  · have hseg : x ∈ segIoo K j₀ Ktop (2 * i + 1) := by
      rw [segIoo_of_add_one_lt (by omega)]; exact ⟨hx.1, hlt⟩
    have hm := (step_segIoo_of_mem_iPlusSet h hi hα hseg).2
    rw [segIoo_of_add_one_lt (by omega)] at hm
    exact ⟨hm.1, lt_trans hm.2 hK23⟩
  · rw [pbcMap_of_isFixedPt (h.toArbEquilibriaMap.isFixedPt_K (by omega))]
    exact ⟨hK12, hK23⟩
  · have hm := (step_Ioo_of_mem_iMinusSet h hi1 hα ⟨hgt, hx.2⟩).2
    exact ⟨lt_trans hK12 hm.1, hm.2⟩

/-- Forward invariance of $[K_{2i+1}, K_{2i+3}]$ under `pbcMap g α` when $i \in I^+$ and
$i + 1 \in I^-$. -/
theorem mapsTo_Icc_of_iPlus_iMinus {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {α : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iPlusSet j₀ Lminus Lplus) (hi1 : i + 1 ∈ iMinusSet j₀ Lminus Lplus)
    (hα : α ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Icc (K (2 * i + 1)) (K (2 * i + 3)))
      (Set.Icc (K (2 * i + 1)) (K (2 * i + 3))) := by
  have hi1_lt : i + 1 < j₀ / 2 := (mem_iMinusSet.mp hi1).1
  have hK13 : K (2 * i + 1) < K (2 * i + 3) :=
    h.toArbEquilibriaMap.lt_of_lt (by omega) (by omega)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rw [pbcMap_of_isFixedPt (h.toArbEquilibriaMap.isFixedPt_K (by omega))]; exact ⟨le_rfl, hK13.le⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · rw [pbcMap_of_isFixedPt (h.toArbEquilibriaMap.isFixedPt_K (by omega))]
      exact ⟨hK13.le, le_rfl⟩
    · have hm := mapsTo_Ioo_of_iPlus_iMinus h hi hi1 hα ⟨hx1, hx2⟩
      exact ⟨hm.1.le, hm.2.le⟩

/-- Monotonicity and convergence on $[K_{2i+1}, K_{2i+3}]$ when $i \in I^+$ and $i + 1 \in I^-$
for controls in $[\alpha_*, \alpha^*] \subset (\bar{L}/(\bar{L} + 1), 1)$, repairing the printed
initial domain $(K_{2i}, K_{2i+2})$. -/
theorem tendsto_Icc_of_iPlus_iMinus {g : ℝ → ℝ} {j₀ i : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hi : i ∈ iPlusSet j₀ Lminus Lplus) (hi1 : i + 1 ∈ iMinusSet j₀ Lminus Lplus)
    (hαStar : barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1) < αStar)
    (hαTop : αTop < 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx₀ : x 0 ∈ Set.Icc (K (2 * i + 1)) (K (2 * i + 3))) :
    (Monotone x ∨ Antitone x) ∧ ∃ xLim : ℝ, Filter.Tendsto x Filter.atTop (nhds xLim) ∧
      Function.IsFixedPt g xLim ∧
      (xLim = K (2 * i + 1) ∨ (x 0 = K (2 * i + 2) ∧ xLim = K (2 * i + 2)) ∨
        xLim = K (2 * i + 3) ∨
        xLim ∈ Set.Ioo (K (2 * i + 1)) (K (2 * i + 2)) ∪
          Set.Ioo (K (2 * i + 2)) (K (2 * i + 3))) := by
  have hi1_lt : i + 1 < j₀ / 2 := (mem_iMinusSet.mp hi1).1
  have hconst_eq : ∀ c : ℝ, Function.IsFixedPt g c → x 0 = c → x = fun _ ↦ c := by
    intro c hc hx0
    rw [hx.eq_pbcTraj, hx0]
    exact (isPBCSolution_const_of_isFixedPt hc αSeq).eq_pbcTraj.symm
  rcases eq_or_lt_of_le hx₀.1 with h1 | h1
  · have hfix := h.toArbEquilibriaMap.isFixedPt_K (j := 2 * i + 1) (by omega)
    have hxeq := hconst_eq _ hfix h1.symm
    exact ⟨Or.inl (hxeq ▸ monotone_const), K (2 * i + 1), hxeq ▸ tendsto_const_nhds, hfix,
      Or.inl rfl⟩
  · rcases eq_or_lt_of_le hx₀.2 with h3 | h3
    · have hfix := h.toArbEquilibriaMap.isFixedPt_K (j := 2 * i + 3) (by omega)
      have hxeq := hconst_eq _ hfix h3
      exact ⟨Or.inl (hxeq ▸ monotone_const), K (2 * i + 3), hxeq ▸ tendsto_const_nhds, hfix,
        Or.inr (Or.inr (Or.inl rfl))⟩
    · rcases lt_trichotomy (x 0) (K (2 * i + 2)) with hlt | h2 | hgt
      · have hseg : x 0 ∈ segIoo K j₀ Ktop (2 * i + 1) := by
          rw [segIoo_of_add_one_lt (by omega)]; exact ⟨h1, hlt⟩
        obtain ⟨hanti, xLim, hlim, hfix, hloc⟩ :=
          tendsto_segIoo_of_mem_iPlusSet h hi hαStar hαTop hαSeq hx hseg
        rw [segIoo_of_add_one_lt (by omega)] at hloc
        refine ⟨Or.inr hanti, xLim, hlim, hfix, ?_⟩
        exact hloc.elim Or.inl fun hm ↦ Or.inr (Or.inr (Or.inr (Or.inl hm)))
      · have hfix := h.toArbEquilibriaMap.isFixedPt_K (j := 2 * i + 2) (by omega)
        have hxeq := hconst_eq _ hfix h2
        exact ⟨Or.inl (hxeq ▸ monotone_const), K (2 * i + 2), hxeq ▸ tendsto_const_nhds, hfix,
          Or.inr (Or.inl ⟨h2, rfl⟩)⟩
      · obtain ⟨hmono, xLim, hlim, hfix, hloc⟩ :=
          tendsto_Ioo_of_mem_iMinusSet h hi1 hαStar hαTop hαSeq hx ⟨hgt, h3⟩
        refine ⟨Or.inl hmono, xLim, hlim, hfix, ?_⟩
        exact hloc.elim (fun he ↦ Or.inr (Or.inr (Or.inl he)))
          fun hm ↦ Or.inr (Or.inr (Or.inr (Or.inr hm)))

/-! ### 3. Concrete Counterexamples for Misprinted Ranges -/

/-- Piecewise-linear continuous map on $\mathbb{R}$ with grid equilibria $K_j = j$ ($j = 0, 1, 2,
3$), $K_4 = \infty$, $0 \in I^+$, $1 \in I^-$, and $\bar{L} = 1$. -/
noncomputable def erratum3Map (x : ℝ) : ℝ :=
  max 0 (min 10 (20 * x)) - max 0 (min 9 (18 * (x - 1 / 2))) +
    max 0 (min (1 / 2) (2 * (x - 5 / 4))) + max 0 (min (3 / 2) (2 * (x - 7 / 4))) +
    max 0 (min 1 (x - 3))

/-- Unapplied definitional unfolding of `erratum3Map`. -/
lemma erratum3Map_def :
    erratum3Map = fun x ↦
      max 0 (min 10 (20 * x)) - max 0 (min 9 (18 * (x - 1 / 2))) +
        max 0 (min (1 / 2) (2 * (x - 5 / 4))) + max 0 (min (3 / 2) (2 * (x - 7 / 4))) +
        max 0 (min 1 (x - 3)) := by rfl

@[simp, grind =]
lemma erratum3Map_apply (x : ℝ) :
    erratum3Map x =
      max 0 (min 10 (20 * x)) - max 0 (min 9 (18 * (x - 1 / 2))) +
        max 0 (min (1 / 2) (2 * (x - 5 / 4))) + max 0 (min (3 / 2) (2 * (x - 7 / 4))) +
        max 0 (min 1 (x - 3)) := by rfl

private def erratum3K (j : ℕ) : ℝ := j
private def erratum3Lminus (i : ℕ) : WithTop ℝ := if i = 0 then (18 : ℝ) else (1 : ℝ)
private def erratum3Lplus (i : ℕ) : WithTop ℝ := if i = 0 then (1 : ℝ) else (2 : ℝ)

private lemma continuous_erratum3Map : Continuous erratum3Map := by
  rw [erratum3Map_def]
  have hc (a b c : ℝ) : Continuous fun x : ℝ ↦ max 0 (min a (b * (x - c))) :=
    continuous_const.max (continuous_const.min
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have h1 : Continuous fun x : ℝ ↦ max 0 (min 10 (20 * x)) := by simpa using hc 10 20 0
  have h5 : Continuous fun x : ℝ ↦ max 0 (min 1 (x - 3)) := by simpa using hc 1 1 3
  exact (((h1.sub (hc 9 18 (1 / 2))).add (hc (1 / 2) 2 (5 / 4))).add
    (hc (3 / 2) 2 (7 / 4))).add h5

private lemma clamp_eq_zero {a y : ℝ} (hy : y ≤ 0) : max 0 (min a y) = 0 :=
  max_eq_left (le_trans (min_le_right a y) hy)

private lemma clamp_eq_top {a y : ℝ} (ha : 0 ≤ a) (hy : a ≤ y) : max 0 (min a y) = a := by
  rw [min_eq_left hy, max_eq_right ha]

private lemma clamp_eq_mid {a y : ℝ} (hy0 : 0 ≤ y) (hya : y ≤ a) : max 0 (min a y) = y := by
  rw [min_eq_right hya, max_eq_right hy0]

private lemma erratum3Map_Icc_0_1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ erratum3Map x ∧ erratum3Map x - 1 ≤ 18 * (1 - x) := by
  rw [erratum3Map_apply, clamp_eq_zero (a := 1 / 2) (by linarith),
    clamp_eq_zero (a := 3 / 2) (by linarith), clamp_eq_zero (a := 1) (by linarith)]
  rcases le_or_gt x (1 / 2) with hm | hm
  · rw [clamp_eq_mid (by linarith) (by linarith), clamp_eq_zero (a := 9) (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [clamp_eq_top (by norm_num) (by linarith), clamp_eq_mid (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith⟩

private lemma erratum3Map_Icc_1_2 {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    1 ≤ erratum3Map x ∧ erratum3Map x ≤ x := by
  rw [erratum3Map_apply, clamp_eq_top (by norm_num) (by linarith),
    clamp_eq_top (by norm_num) (by linarith), clamp_eq_zero (a := 1) (by linarith)]
  refine ⟨by linarith [le_max_left 0 (min (1 / 2) (2 * (x - 5 / 4))),
    le_max_left 0 (min (3 / 2) (2 * (x - 7 / 4)))], ?_⟩
  rcases le_or_gt x (3 / 2) with hm | hm
  · rw [clamp_eq_zero (a := 3 / 2) (by linarith)]
    rcases le_or_gt x (5 / 4) with hm' | hm'
    · rw [clamp_eq_zero (a := 1 / 2) (by linarith)]; linarith
    · rw [clamp_eq_mid (by linarith) (by linarith)]; linarith
  · rw [clamp_eq_top (by norm_num) (by linarith)]
    rcases le_or_gt x (7 / 4) with hm' | hm'
    · rw [clamp_eq_zero (a := 3 / 2) (by linarith)]; linarith
    · rw [clamp_eq_mid (by linarith) (by linarith)]; linarith

private lemma erratum3Map_Icc_2_3 {x : ℝ} (hx2 : 2 ≤ x) (hx3 : x ≤ 3) :
    x ≤ erratum3Map x ∧ erratum3Map x ≤ 3 := by
  rw [erratum3Map_apply, clamp_eq_top (by norm_num) (by linarith),
    clamp_eq_top (by norm_num) (by linarith), clamp_eq_top (by norm_num) (by linarith),
    clamp_eq_zero (a := 1) (by linarith)]
  rcases le_or_gt x (5 / 2) with hm | hm
  · rw [clamp_eq_mid (by linarith) (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [clamp_eq_top (by norm_num) (by linarith)]; exact ⟨by linarith, by linarith⟩

private lemma erratum3Map_Ici_3 {x : ℝ} (hx3 : 3 ≤ x) :
    3 ≤ erratum3Map x ∧ erratum3Map x ≤ x := by
  rw [erratum3Map_apply, clamp_eq_top (by norm_num) (by linarith),
    clamp_eq_top (by norm_num) (by linarith), clamp_eq_top (by norm_num) (by linarith),
    clamp_eq_top (by norm_num) (by linarith)]
  exact ⟨by linarith [le_max_left 0 (min 1 (x - 3))],
    by linarith [max_le (by linarith : 0 ≤ x - 3) (min_le_right 1 (x - 3))]⟩

private lemma erratum3Map_nonneg_pos {x : ℝ} (hx : 0 < x) : 0 ≤ erratum3Map x := by
  rcases le_or_gt x 1 with h1 | h1
  · linarith [(erratum3Map_Icc_0_1 hx.le h1).1]
  · rcases le_or_gt x 2 with h2 | h2
    · linarith [(erratum3Map_Icc_1_2 h1.le h2).1]
    · rcases le_or_gt x 3 with h3 | h3
      · linarith [(erratum3Map_Icc_2_3 h2.le h3).1]
      · linarith [(erratum3Map_Ici_3 h3.le).1]

private lemma erratum3_admissible :
    IsAdmissibleArbEquilibria erratum3Map 4 erratum3K ⊤ erratum3Lminus erratum3Lplus := by
  refine isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr ?_,
    isArbOneSidedLip_iff.mpr ?_, ?_, Or.inl ⟨2, rfl⟩⟩
  · refine ⟨by omega, continuous_erratum3Map, ⟨fun j hj ↦ ?_, WithTop.coe_lt_top _⟩,
      ⟨fun j hj ↦ ?_, fun k hk ↦ (WithTop.top_ne_coe hk).elim⟩, fun p hp ↦ ?_,
      fun _ ↦ ⟨⟨2, rfl⟩, 3, fun x hx ↦ erratum3Map_Ici_3 (by norm_num [erratum3K] at hx; linarith)⟩⟩
    · dsimp [erratum3K]; exact_mod_cast Nat.lt_succ_self j
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        (dsimp [erratum3K]; rw [erratum3Map_apply]; norm_num)
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
      · refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
        rw [segIoo_of_add_one_lt (by omega)] at hx; norm_num [erratum3K] at hx
        linarith [(erratum3Map_Icc_0_1 hx.1.le hx.2.le).1]
      · refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
        rw [segIoo_of_add_one_lt (by omega)] at hx; norm_num [erratum3K] at hx
        linarith [(erratum3Map_Icc_1_2 hx.1.le hx.2.le).2]
      · refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
        rw [segIoo_of_add_one_lt (by omega)] at hx; norm_num [erratum3K] at hx
        linarith [(erratum3Map_Icc_2_3 hx.1.le hx.2.le).1]
      · refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
        rw [segIoo_of_le_add_one (by omega), upperIoo_top] at hx; norm_num [erratum3K] at hx
        linarith [(erratum3Map_Ici_3 hx.le).2]
  · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine ⟨by dsimp [erratum3Lplus]; norm_cast, fun L hL x hx ↦ ?_⟩
        have hL1 : L = 1 := WithTop.coe_inj.mp (by simpa [erratum3Lplus] using hL.symm)
        subst hL1; rw [segIoo_of_add_one_lt (by omega)] at hx; norm_num [erratum3K] at hx
        have hb := (erratum3Map_Icc_1_2 hx.1.le hx.2.le).1
        have hK1 : erratum3K (2 * 0 + 1) = 1 := by norm_num [erratum3K]
        rw [hK1]; linarith
      · refine ⟨by dsimp [erratum3Lplus]; norm_cast, fun L hL x hx ↦ ?_⟩
        have hL2 : L = 2 := WithTop.coe_inj.mp (by simpa [erratum3Lplus] using hL.symm)
        subst hL2; rw [segIoo_of_le_add_one (by omega), upperIoo_top] at hx
        norm_num [erratum3K] at hx
        have hb := (erratum3Map_Ici_3 hx.le).1
        have hK3 : erratum3K (2 * 1 + 1) = 3 := by norm_num [erratum3K]
        rw [hK3]; linarith
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine ⟨by dsimp [erratum3Lminus]; norm_cast, fun L k hL hk x hx ↦ ?_⟩
        have hL18 : L = 18 := WithTop.coe_inj.mp (by simpa [erratum3Lminus] using hL.symm)
        have hk1 : k = 1 := by
          rw [equilAt_of_lt (by omega)] at hk
          exact WithTop.coe_inj.mp (by simpa [erratum3K] using hk.symm)
        subst hL18 hk1; norm_num [erratum3K] at hx
        exact (erratum3Map_Icc_0_1 hx.1.le hx.2.le).2
      · refine ⟨by dsimp [erratum3Lminus]; norm_cast, fun L k hL hk x hx ↦ ?_⟩
        have hL1 : L = 1 := WithTop.coe_inj.mp (by simpa [erratum3Lminus] using hL.symm)
        have hk3 : k = 3 := by
          rw [equilAt_of_lt (by omega)] at hk
          exact WithTop.coe_inj.mp (by simpa [erratum3K] using hk.symm)
        subst hL1 hk3; norm_num [erratum3K] at hx
        linarith [(erratum3Map_Icc_2_3 hx.1.le hx.2.le).2, hx.2]
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [erratum3Lminus, erratum3Lplus]

private lemma erratum3_barL_eq_one :
    barL erratum3Map 4 erratum3K ⊤ erratum3Lminus erratum3Lplus = 1 := by
  have hleft : leftBoundLip erratum3Map (erratum3K 0) ⊤ = 1 := by
    rw [leftBoundLip_apply]
    have hsup : sSup ((fun x ↦ (erratum3K 0 - erratum3Map x) / (x - erratum3K 0)) ''
        upperIoo (erratum3K 0) ⊤) ≤ 0 := by
      refine csSup_le ⟨(erratum3K 0 - erratum3Map 1) / (1 - erratum3K 0), 1, ?_, rfl⟩ ?_
      · rw [upperIoo_top]; simp [erratum3K]
      · rintro _ ⟨x, hx, rfl⟩
        rw [upperIoo_top] at hx
        have hx0 : 0 < x := by simpa [erratum3K] using hx
        have hK0 : erratum3K 0 = 0 := by simp [erratum3K]
        rw [hK0]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [erratum3Map_nonneg_pos hx0])
          (by linarith)
    exact max_eq_left (by linarith)
  refine le_antisymm ?_ (one_le_barL _ _ _ _ _ _)
  rw [barL_def, Finset.max'_le_iff]
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_image, mem_oddPairIdxSet] at hy
  rcases hy with rfl | rfl | ⟨i, hi, rfl⟩
  · linarith
  · simp
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      (rw [minLip_apply]; simp [erratum3Lminus, erratum3Lplus])

/-- Counterexample to the printed limit interval $(K_{2i}, K_{2i+1})$ for $i \in I^+$ on
$(K_{2i+1}, K_{2i+2})$: `erratum3Map` satisfies all admissibility hypotheses with $0 \in I^+$, yet
the trajectory from $x_0 = 7 / 4 \in (K_1, K_2)$ under constant control
$\alpha = 3 / 5 \in (\bar{L}/(\bar{L} + 1), 1)$ converges strictly decreasingly to the interior
equilibrium $3 / 2 \in (K_1, K_2)$, which is neither $K_1$ nor in $(K_0, K_1)$. -/
theorem erratum_lem_comb_iib_counterexample :
    ∃ (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (Lminus Lplus : ℕ → WithTop ℝ)
      (α x₀ : ℝ),
      IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus ∧
      0 ∈ iPlusSet j₀ Lminus Lplus ∧
      α ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1 ∧
      x₀ ∈ segIoo K j₀ Ktop 1 ∧
      let x := pbcTraj g (fun _ ↦ α) x₀
      (∃ xLim : ℝ, Filter.Tendsto x Filter.atTop (nhds xLim) ∧
        xLim ≠ K 1 ∧ xLim ∉ Set.Ioo (K 0) (K 1)) := by
  refine ⟨erratum3Map, 4, erratum3K, ⊤, erratum3Lminus, erratum3Lplus, 3 / 5, 7 / 4,
    erratum3_admissible, ?_, ?_, ?_, ?_⟩
  · rw [mem_iPlusSet]; dsimp [erratum3Lplus, erratum3Lminus]; exact ⟨by omega, by norm_cast⟩
  · rw [erratum3_barL_eq_one]; norm_num
  · rw [segIoo_of_add_one_lt (by omega)]; dsimp [erratum3K]; norm_num
  · dsimp only
    set x := pbcTraj erratum3Map (fun _ ↦ (3 / 5 : ℝ)) (7 / 4)
    have hform : ∀ n : ℕ, x n = 3 / 2 + (3 / 5 : ℝ) ^ n * (1 / 4) := by
      intro n; induction n with
      | zero => simp [x]; norm_num
      | succ n ih =>
        have hpow_nn : 0 ≤ (3 / 5 : ℝ) ^ n := pow_nonneg (by norm_num) n
        have hpow_le : (3 / 5 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hg_eq : erratum3Map (x n) = 3 / 2 := by
          rw [erratum3Map_apply, clamp_eq_top (by norm_num) (by linarith),
            clamp_eq_top (by norm_num) (by linarith), clamp_eq_top (by norm_num) (by linarith),
            clamp_eq_zero (a := 3 / 2) (by linarith), clamp_eq_zero (a := 1) (by linarith)]
          norm_num
        simp only [x, pbcTraj_succ, pbcMap_apply]
        rw [show pbcTraj erratum3Map (fun _ ↦ (3 / 5 : ℝ)) (7 / 4) n = x n from rfl, hg_eq, ih]
        ring
    refine ⟨3 / 2, ?_, by dsimp [erratum3K]; norm_num, fun hm ↦ by norm_num [erratum3K] at hm⟩
    have hlim0 : Filter.Tendsto (fun n : ℕ ↦ (3 / 5 : ℝ) ^ n * (1 / 4)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
        (1 / 4 : ℝ)
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) + (3 / 5) ^ n * (1 / 4)) Filter.atTop
        (nhds (3 / 2)) := by
      simpa using tendsto_const_nhds.add hlim0
    exact hlim.congr fun n ↦ (hform n).symm

/-- Counterexample to the printed initial domain $(K_{2i}, K_{2i+2})$ for $i \in I^+$ and
$i + 1 \in I^-$: `erratum3Map` satisfies $0 \in I^+$ and $1 \in I^-$, yet starting at
$x_0 = 1 / 2 \in (K_0, K_2)$ under constant control $\alpha = 3 / 5 \in (\bar{L}/(\bar{L} + 1), 1)$
produces a non-monotone trajectory ($x_0 < x_1$ and $x_2 < x_1$) converging to
$4 \notin \{K_1, K_3\} \cup (K_1, K_2) \cup (K_2, K_3)$. -/
theorem erratum_lem_comb_iic_counterexample :
    ∃ (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (Lminus Lplus : ℕ → WithTop ℝ)
      (α x₀ : ℝ),
      IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus ∧
      0 ∈ iPlusSet j₀ Lminus Lplus ∧ 1 ∈ iMinusSet j₀ Lminus Lplus ∧
      α ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1 ∧
      x₀ ∈ Set.Ioo (K 0) (K 2) ∧
      let x := pbcTraj g (fun _ ↦ α) x₀
      ¬ Monotone x ∧ ¬ Antitone x ∧
      ∃ xLim : ℝ, Filter.Tendsto x Filter.atTop (nhds xLim) ∧
        xLim ≠ K 1 ∧ xLim ≠ K 3 ∧
        xLim ∉ Set.Ioo (K 1) (K 2) ∪ Set.Ioo (K 2) (K 3) := by
  refine ⟨erratum3Map, 4, erratum3K, ⊤, erratum3Lminus, erratum3Lplus, 3 / 5, 1 / 2,
    erratum3_admissible, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_iPlusSet]; dsimp [erratum3Lplus, erratum3Lminus]; exact ⟨by omega, by norm_cast⟩
  · rw [mem_iMinusSet]; dsimp [erratum3Lplus, erratum3Lminus]; exact ⟨by omega, by norm_cast⟩
  · rw [erratum3_barL_eq_one]; norm_num
  · dsimp [erratum3K]; norm_num
  · dsimp only
    set x := pbcTraj erratum3Map (fun _ ↦ (3 / 5 : ℝ)) (1 / 2)
    have hx0 : x 0 = 1 / 2 := by simp [x]
    have hx1 : x 1 = 43 / 10 := by simp [x, pbcMap_apply, erratum3Map_apply]; norm_num
    have hx2 : x 2 = 209 / 50 := by
      have hs : x 2 = pbcMap erratum3Map (3 / 5) (x 1) := pbcTraj_succ _ _ _ 1
      rw [hs, hx1, pbcMap_apply, erratum3Map_apply]; norm_num
    have hnot_mono : ¬ Monotone x := fun hm ↦ by have := hm (Nat.le_succ 1); linarith
    have hnot_anti : ¬ Antitone x := fun ha ↦ by have := ha (Nat.zero_le 1); linarith
    have htail : ∀ n : ℕ, x (n + 1) = 4 + (3 / 5 : ℝ) ^ n * (3 / 10) := by
      intro n; induction n with
      | zero => rw [hx1]; norm_num
      | succ n ih =>
        have hge4 : 4 ≤ x (n + 1) := by
          have : 0 ≤ (3 / 5 : ℝ) ^ n := pow_nonneg (by norm_num) n
          linarith
        have hg4 : erratum3Map (x (n + 1)) = 4 := by
          rw [erratum3Map_apply, clamp_eq_top (by norm_num) (by linarith),
            clamp_eq_top (by norm_num) (by linarith), clamp_eq_top (by norm_num) (by linarith),
            clamp_eq_top (by norm_num) (by linarith), clamp_eq_top (by norm_num) (by linarith)]
          norm_num
        have hs : x (n + 2) = pbcMap erratum3Map (3 / 5) (x (n + 1)) :=
          pbcTraj_succ _ _ _ (n + 1)
        rw [hs, pbcMap_apply, hg4, ih]; ring
    have hlim_shift : Filter.Tendsto (fun n : ℕ ↦ x (n + 1)) Filter.atTop (nhds 4) := by
      have hlim0 : Filter.Tendsto (fun n : ℕ ↦ (3 / 5 : ℝ) ^ n * (3 / 10)) Filter.atTop
          (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
          (3 / 10 : ℝ)
      have hlim4 : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) + (3 / 5) ^ n * (3 / 10)) Filter.atTop
          (nhds 4) := by
        simpa using tendsto_const_nhds.add hlim0
      exact hlim4.congr fun n ↦ (htail n).symm
    refine ⟨hnot_mono, hnot_anti, 4, (Filter.tendsto_add_atTop_iff_nat 1).mp hlim_shift,
      by dsimp [erratum3K]; norm_num, by dsimp [erratum3K]; norm_num, ?_⟩
    rintro (hm | hm) <;> norm_num [erratum3K] at hm

end Papers.arxiv_2208_08980
