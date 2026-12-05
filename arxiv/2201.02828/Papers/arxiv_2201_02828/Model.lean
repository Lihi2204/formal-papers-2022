module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Pitera, Łukasz Stettner,
   "Discrete-time risk sensitive portfolio optimization with proportional transaction costs",
   arXiv:2201.02828 (v1), https://arxiv.org/abs/2201.02828. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Field

/-!
# Portfolio Simplex, Proportional Transaction Costs, and Capital Decay

This module formalizes the deterministic portfolio simplex geometry ($\mathcal{S}$,
$\mathcal{S}_\delta$, $\mathcal{S}_0$), proportional transaction cost penalty $d(x)$, and capital
decay ratio $s(x, y)$ from Section 2 and Section 5 of Marcin Pitera and Łukasz Stettner,
*"Discrete-time risk sensitive
portfolio optimization with proportional transaction costs"* (`arXiv:2201.02828v1`).

## Main declarations

- `Papers.arxiv_2201_02828.PortfolioSimplex`: the portfolio simplex $\mathcal{S}$ expressed via
  Mathlib's `Convexity.StdSimplex ℝ (Fin d)`.
- `Papers.arxiv_2201_02828.PortfolioSimplexDelta`,
  `Papers.arxiv_2201_02828.PortfolioSimplexInterior`,
  `Papers.arxiv_2201_02828.closure_portfolioSimplexInterior`: restricted simplices
  $\mathcal{S}_\delta$, their interior union $\mathcal{S}_0$, and density
  $\overline{\mathcal{S}_0} = \mathcal{S}$.
- `Papers.arxiv_2201_02828.transactionCostPenalty`: proportional transaction cost penalty
  $d(x) = \langle c, [x]^+\rangle + \langle h, [x]^-\rangle$.
- `Papers.arxiv_2201_02828.capitalDecay`,
  `Papers.arxiv_2201_02828.continuousOn_capitalDecay`,
  `Papers.arxiv_2201_02828.uniformContinuousOn_log_capitalDecay`: the capital decay ratio
  $s(x, y) \in [\tilde{s}, 1]$, its continuity, and uniform continuity of $\ln s$ on
  $\mathcal{S} \times \mathcal{S}$.

## Source correspondence

- Section 2: `PortfolioSimplex`, `transactionCostPenalty`,
  `IsValidCostRates`.
- Lemma 2.1 (, function construction and regularity):
  `capitalDecayLowerBound`, `capitalDecay`, `capitalDecay_mem_Icc`, `continuousOn_capitalDecay`.
- Section 5: `PortfolioSimplexDelta`, `PortfolioSimplexInterior`,
  `closure_portfolioSimplexInterior`.

## Formalization Notes

- In the proof of Lemma 2.1 (, `main.tex:200`), the text states
  $F(1, x, y) > 1$ for all $x, y \in \mathcal{S}$; at $x = y$, $F(1, x, x) = 1 + d(0) = 1$, so the
  non-strict inequality $F(1, x, y) \ge 1$ holds on $\mathcal{S}^2$ (`one_le_capitalDecayAux_one`,
  `capitalDecayAux_one_self`), which suffices for the intermediate value construction of $s(x, y)$.
-/

@[expose] public section

open Finset Filter Topology Convexity

namespace Papers.arxiv_2201_02828

/-! ### 1. Portfolio simplex $\mathcal{S}$, $\mathcal{S}_\delta$, and $\mathcal{S}_0$ -/

/-- The portfolio weight simplex
$\mathcal{S} = \{x \in \mathbb{R}^d : x_i \ge 0,\; \sum_i x_i = 1\}$
representing portfolio factor loadings without short selling, realized as the weight vectors of
`Convexity.StdSimplex ℝ (Fin d)`. -/
def PortfolioSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin d) ↦ ⇑t.weights)

lemma portfolioSimplex_def (d : ℕ) :
    PortfolioSimplex d = Set.range (fun t : Convexity.StdSimplex ℝ (Fin d) ↦ ⇑t.weights) := by
  rfl

@[simp, grind =]
lemma mem_portfolioSimplex_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ PortfolioSimplex d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Every coordinate of a portfolio weight vector in $\mathcal{S}$ is nonnegative. -/
lemma apply_nonneg_of_mem_portfolioSimplex {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) (i : Fin d) : 0 ≤ x i :=
  (mem_portfolioSimplex_iff.mp hx).1 i

/-- The coordinates of a portfolio weight vector in $\mathcal{S}$ sum to $1$. -/
lemma sum_eq_one_of_mem_portfolioSimplex {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) : ∑ i, x i = 1 :=
  (mem_portfolioSimplex_iff.mp hx).2

/-- Every coordinate of a portfolio weight vector in $\mathcal{S}$ is at most $1$. -/
lemma apply_le_one_of_mem_portfolioSimplex {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) (i : Fin d) : x i ≤ 1 := by
  have hx' := mem_portfolioSimplex_iff.mp hx
  rw [← hx'.2]
  exact Finset.single_le_sum (fun j _ ↦ hx'.1 j) (Finset.mem_univ i)

/-- Every coordinate of a portfolio weight vector in $\mathcal{S}$ lies in $[0, 1]$. -/
lemma mem_Icc_of_mem_portfolioSimplex {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) (i : Fin d) : x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨apply_nonneg_of_mem_portfolioSimplex hx i, apply_le_one_of_mem_portfolioSimplex hx i⟩

/-- The portfolio simplex $\mathcal{S}$ is closed in $\mathbb{R}^d$. -/
lemma isClosed_portfolioSimplex (d : ℕ) : IsClosed (PortfolioSimplex d) := by
  have h_eq : PortfolioSimplex d =
      {x : Fin d → ℝ | ∀ i, 0 ≤ x i} ∩ {x : Fin d → ℝ | ∑ i, x i = 1} := by
    ext x
    simp
  rw [h_eq]
  refine IsClosed.inter ?_ ?_
  · have h_iInter : {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i} := by
      ext x
      simp
    rw [h_iInter]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
      continuous_const

/-- The portfolio simplex $\mathcal{S}$ is compact in $\mathbb{R}^d$. -/
lemma isCompact_portfolioSimplex (d : ℕ) : IsCompact (PortfolioSimplex d) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := fun _ ↦ 1))
    (isClosed_portfolioSimplex d) ?_
  intro x hx
  exact ⟨fun i ↦ apply_nonneg_of_mem_portfolioSimplex hx i,
    fun i ↦ apply_le_one_of_mem_portfolioSimplex hx i⟩

/-- The equally weighted portfolio $\hat{\pi} = (1/d, \dots, 1/d) \in \mathbb{R}^d$. -/
noncomputable def uniformWeight (d : ℕ) : Fin d → ℝ :=
  fun _ ↦ (d : ℝ)⁻¹

lemma uniformWeight_def (d : ℕ) : uniformWeight d = fun _ ↦ (d : ℝ)⁻¹ := by
  rfl

@[simp]
lemma uniformWeight_apply (d : ℕ) (i : Fin d) : uniformWeight d i = (d : ℝ)⁻¹ := by
  rfl

/-- For $d \ge 1$, the equally weighted portfolio $\hat{\pi}$ belongs to $\mathcal{S}$. -/
lemma uniformWeight_mem_portfolioSimplex (d : ℕ) [NeZero d] :
    uniformWeight d ∈ PortfolioSimplex d := by
  rw [mem_portfolioSimplex_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d), ?_⟩
  simp [Finset.sum_const, Nat.cast_ne_zero.mpr (NeZero.ne d)]

/-- For $d \ge 1$, the portfolio simplex $\mathcal{S}$ is nonempty. -/
lemma portfolioSimplex_nonempty (d : ℕ) [NeZero d] : (PortfolioSimplex d).Nonempty :=
  ⟨uniformWeight d, uniformWeight_mem_portfolioSimplex d⟩

/-- The restricted portfolio simplex
$\mathcal{S}_\delta = \{x \in \mathcal{S} : \forall i,\; \delta \le x_i\}$
of strategies allocating at least $\delta$ proportion of capital to each asset. -/
def PortfolioSimplexDelta (d : ℕ) (δ : ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ PortfolioSimplex d ∧ ∀ i, δ ≤ x i}

lemma portfolioSimplexDelta_def (d : ℕ) (δ : ℝ) :
    PortfolioSimplexDelta d δ = {x | x ∈ PortfolioSimplex d ∧ ∀ i, δ ≤ x i} := by
  rfl

@[simp, grind =]
lemma mem_portfolioSimplexDelta_iff {d : ℕ} {δ : ℝ} {x : Fin d → ℝ} :
    x ∈ PortfolioSimplexDelta d δ ↔ x ∈ PortfolioSimplex d ∧ ∀ i, δ ≤ x i := by
  rfl

/-- The restricted simplex $\mathcal{S}_\delta$ is a subset of $\mathcal{S}$. -/
lemma portfolioSimplexDelta_subset (d : ℕ) (δ : ℝ) :
    PortfolioSimplexDelta d δ ⊆ PortfolioSimplex d :=
  fun _ hx ↦ (mem_portfolioSimplexDelta_iff.mp hx).1

/-- The restricted simplex $\mathcal{S}_\delta$ is closed in $\mathbb{R}^d$. -/
lemma isClosed_portfolioSimplexDelta (d : ℕ) (δ : ℝ) :
    IsClosed (PortfolioSimplexDelta d δ) := by
  have h_eq : PortfolioSimplexDelta d δ =
      PortfolioSimplex d ∩ {x : Fin d → ℝ | ∀ i, δ ≤ x i} := by
    ext x
    simp
  rw [h_eq]
  refine (isClosed_portfolioSimplex d).inter ?_
  have h_iInter : {x : Fin d → ℝ | ∀ i, δ ≤ x i} = ⋂ i : Fin d, {x : Fin d → ℝ | δ ≤ x i} := by
    ext x
    simp
  rw [h_iInter]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- The restricted simplex $\mathcal{S}_\delta$ is compact in $\mathbb{R}^d$. -/
lemma isCompact_portfolioSimplexDelta (d : ℕ) (δ : ℝ) :
    IsCompact (PortfolioSimplexDelta d δ) :=
  (isCompact_portfolioSimplex d).of_isClosed_subset (isClosed_portfolioSimplexDelta d δ)
    (portfolioSimplexDelta_subset d δ)

/-- When $\delta \le 1/d$, the equally weighted portfolio $\hat{\pi}$ belongs to
$\mathcal{S}_\delta$. -/
lemma uniformWeight_mem_portfolioSimplexDelta (d : ℕ) [NeZero d] {δ : ℝ} (hδ : δ ≤ (d : ℝ)⁻¹) :
    uniformWeight d ∈ PortfolioSimplexDelta d δ :=
  mem_portfolioSimplexDelta_iff.mpr ⟨uniformWeight_mem_portfolioSimplex d, fun _ ↦ hδ⟩

/-- When $\delta \le 1/d$ and $d \ge 1$, the restricted simplex $\mathcal{S}_\delta$ is
nonempty. -/
lemma portfolioSimplexDelta_nonempty (d : ℕ) [NeZero d] {δ : ℝ} (hδ : δ ≤ (d : ℝ)⁻¹) :
    (PortfolioSimplexDelta d δ).Nonempty :=
  ⟨uniformWeight d, uniformWeight_mem_portfolioSimplexDelta d hδ⟩

/-- The family of restricted simplices $\mathcal{S}_\delta$ is antitone in $\delta$. -/
lemma portfolioSimplexDelta_antitone (d : ℕ) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    PortfolioSimplexDelta d δ₂ ⊆ PortfolioSimplexDelta d δ₁ := fun _ hx ↦
  let hx' := mem_portfolioSimplexDelta_iff.mp hx
  mem_portfolioSimplexDelta_iff.mpr ⟨hx'.1, fun i ↦ h.trans (hx'.2 i)⟩

/-- The interior union $\mathcal{S}_0 = \bigcup_{\delta \in (0, 1/d)} \mathcal{S}_\delta$ of
strictly positive portfolio weights used in the span-contraction limit. -/
def PortfolioSimplexInterior (d : ℕ) : Set (Fin d → ℝ) :=
  ⋃ δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹, PortfolioSimplexDelta d δ

lemma portfolioSimplexInterior_def (d : ℕ) :
    PortfolioSimplexInterior d = ⋃ δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹, PortfolioSimplexDelta d δ :=
  rfl

/-- The union $\mathcal{S}_0$ is contained in the portfolio simplex $\mathcal{S}$. -/
lemma portfolioSimplexInterior_subset (d : ℕ) :
    PortfolioSimplexInterior d ⊆ PortfolioSimplex d := by
  intro x hx
  rw [portfolioSimplexInterior_def, Set.mem_iUnion₂] at hx
  rcases hx with ⟨δ, _, hxδ⟩
  exact portfolioSimplexDelta_subset d δ hxδ

/-- The topological closure of $\mathcal{S}_0 = \bigcup_{\delta \in (0, 1/d)} \mathcal{S}_\delta$
is the full portfolio simplex $\mathcal{S}$. -/
lemma closure_portfolioSimplexInterior (d : ℕ) [NeZero d] :
    closure (PortfolioSimplexInterior d) = PortfolioSimplex d := by
  refine Set.Subset.antisymm
    (closure_minimal (portfolioSimplexInterior_subset d) (isClosed_portfolioSimplex d)) ?_
  intro x hx
  have hx0 := apply_nonneg_of_mem_portfolioSimplex hx
  have hx1 := sum_eq_one_of_mem_portfolioSimplex hx
  rw [mem_closure_iff_seq_limit]
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have ht_lt_one : ∀ n : ℕ, t n < 1 := by
    intro n
    dsimp [t]
    rw [inv_lt_one_iff₀]
    right
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd_pos : 0 < (d : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))
  have h_unif : ∑ _ : Fin d, (d : ℝ)⁻¹ = 1 :=
    sum_eq_one_of_mem_portfolioSimplex (uniformWeight_mem_portfolioSimplex d)
  refine ⟨fun n i ↦ (1 - t n) * x i + t n * (d : ℝ)⁻¹, fun n ↦ ?_, ?_⟩
  · rw [portfolioSimplexInterior_def, Set.mem_iUnion₂]
    refine ⟨t n * (d : ℝ)⁻¹, ⟨mul_pos (ht_pos n) hd_pos, ?_⟩, ?_⟩
    · calc t n * (d : ℝ)⁻¹ < 1 * (d : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_right (ht_lt_one n) hd_pos
        _ = (d : ℝ)⁻¹ := one_mul _
    · rw [mem_portfolioSimplexDelta_iff, mem_portfolioSimplex_iff]
      refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
      · have h1 : 0 ≤ 1 - t n := sub_nonneg.mpr (le_of_lt (ht_lt_one n))
        exact add_nonneg (mul_nonneg h1 (hx0 i))
          (mul_nonneg (le_of_lt (ht_pos n)) (le_of_lt hd_pos))
      · calc ∑ i : Fin d, ((1 - t n) * x i + t n * (d : ℝ)⁻¹)
            = (1 - t n) * (∑ i : Fin d, x i) + t n * (∑ _ : Fin d, (d : ℝ)⁻¹) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (1 - t n) * 1 + t n * 1 := by rw [hx1, h_unif]
          _ = 1 := by ring
      · have h1 : 0 ≤ (1 - t n) * x i :=
          mul_nonneg (sub_nonneg.mpr (le_of_lt (ht_lt_one n))) (hx0 i)
        linarith
  · rw [tendsto_pi_nhds]
    intro i
    have ht_zero : Tendsto t atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have h_lim : Tendsto (fun n ↦ (1 - t n) * x i + t n * (d : ℝ)⁻¹) atTop
        (nhds ((1 - 0) * x i + 0 * (d : ℝ)⁻¹)) :=
      ((tendsto_const_nhds.sub ht_zero).mul tendsto_const_nhds).add
        (ht_zero.mul tendsto_const_nhds)
    simpa using h_lim

/-! ### 2. Hadamard product, positive/negative parts, and transaction cost penalty $d(x)$ -/

/-- Component-wise (Hadamard) product $x \cdot y$ of two vectors in $\mathbb{R}^d$. -/
def hadamardProd {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ x i * y i

lemma hadamardProd_def {d : ℕ} (x y : Fin d → ℝ) : hadamardProd x y = fun i ↦ x i * y i :=
  rfl

@[simp]
lemma hadamardProd_apply {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) :
    hadamardProd x y i = x i * y i :=
  rfl

/-- Component-wise positive part $[x]^+$ of a vector $x \in \mathbb{R}^d$. -/
def posPart {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ max (x i) 0

/-- Component-wise negative part $[x]^-$ of a vector $x \in \mathbb{R}^d$. -/
def negPart {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ max (-x i) 0

lemma posPart_def {d : ℕ} (x : Fin d → ℝ) : posPart x = fun i ↦ max (x i) 0 :=
  rfl

lemma negPart_def {d : ℕ} (x : Fin d → ℝ) : negPart x = fun i ↦ max (-x i) 0 :=
  rfl

@[simp]
lemma posPart_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : posPart x i = max (x i) 0 :=
  rfl

@[simp]
lemma negPart_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : negPart x i = max (-x i) 0 :=
  rfl

/-- Every coordinate of the positive part $[x]^+$ is nonnegative. -/
lemma posPart_nonneg {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : 0 ≤ posPart x i :=
  le_max_right (x i) 0

/-- Every coordinate of the negative part $[x]^-$ is nonnegative. -/
lemma negPart_nonneg {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : 0 ≤ negPart x i :=
  le_max_right (-x i) 0

/-- Proportional transaction cost penalty
$d(x) = \langle c, [x]^+\rangle + \langle h, [x]^-\rangle$ for purchase cost rates
$c \in \mathbb{R}^d$ and sale cost rates $h \in \mathbb{R}^d$, written using Mathlib's
`dotProduct` (`⬝ᵥ`). -/
def transactionCostPenalty {d : ℕ} (c h x : Fin d → ℝ) : ℝ :=
  c ⬝ᵥ posPart x + h ⬝ᵥ negPart x

lemma transactionCostPenalty_def {d : ℕ} (c h x : Fin d → ℝ) :
    transactionCostPenalty c h x = c ⬝ᵥ posPart x + h ⬝ᵥ negPart x :=
  rfl

/-- Predicate encoding valid proportional transaction cost rates $0 < c_i < 1$ and $0 < h_i < 1$
for all assets $i \in \{1, \dots, d\}$. -/
def IsValidCostRates {d : ℕ} (c h : Fin d → ℝ) : Prop :=
  (∀ i, 0 < c i ∧ c i < 1) ∧ (∀ i, 0 < h i ∧ h i < 1)

@[simp, grind =]
lemma isValidCostRates_iff {d : ℕ} {c h : Fin d → ℝ} :
    IsValidCostRates c h ↔ (∀ i, 0 < c i ∧ c i < 1) ∧ (∀ i, 0 < h i ∧ h i < 1) :=
  Iff.rfl

/-- Under valid cost rates $c, h \in (0, 1)^d$, the transaction cost penalty $d(x)$ is nonnegative
for all $x \in \mathbb{R}^d$. -/
lemma transactionCostPenalty_nonneg {d : ℕ} {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) (x : Fin d → ℝ) :
    0 ≤ transactionCostPenalty c h x := by
  rw [transactionCostPenalty_def]
  refine add_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (hch.1 i).1) (posPart_nonneg x i)
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (hch.2 i).1) (negPart_nonneg x i)

@[simp]
lemma transactionCostPenalty_zero {d : ℕ} (c h : Fin d → ℝ) :
    transactionCostPenalty c h 0 = 0 := by
  simp [transactionCostPenalty_def, dotProduct]

/-- The transaction cost penalty $d(x)$ is positively homogeneous:
$d(a x) = a d(x)$ for $a \ge 0$. -/
lemma transactionCostPenalty_smul_nonneg {d : ℕ} (c h x : Fin d → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    transactionCostPenalty c h (a • x) = a * transactionCostPenalty c h x := by
  have hpos : ∀ i, posPart (a • x) i = a * posPart x i := by
    intro i
    simp only [posPart_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_max_of_nonneg _ _ ha, mul_zero]
  have hneg : ∀ i, negPart (a • x) i = a * negPart x i := by
    intro i
    simp only [negPart_apply, Pi.smul_apply, smul_eq_mul]
    have h_eq : -(a * x i) = a * (-x i) := by ring
    rw [h_eq, mul_max_of_nonneg _ _ ha, mul_zero]
  simp only [transactionCostPenalty_def, dotProduct, hpos, hneg]
  have h1 : (∑ i, c i * (a * posPart x i)) = a * ∑ i, c i * posPart x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i, h i * (a * negPart x i)) = a * ∑ i, h i * negPart x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, ← mul_add]

/-- The transaction cost penalty $x \mapsto d(x)$ is continuous on $\mathbb{R}^d$. -/
lemma continuous_transactionCostPenalty {d : ℕ} (c h : Fin d → ℝ) :
    Continuous (transactionCostPenalty c h) := by
  rw [show transactionCostPenalty c h = fun x ↦ c ⬝ᵥ posPart x + h ⬝ᵥ negPart x from
    funext (transactionCostPenalty_def c h)]
  refine Continuous.add ?_ ?_
  · exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply i).max continuous_const)
  · exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply i).neg.max continuous_const)

/-! ### 3. Capital decay function $s(x, y)$ and regularity -/

/-- Auxiliary function $F(w, x, y) = w + d(w y - x)$ from the proof of Lemma 2.1 whose unique
root $w \in [\tilde{s}, 1]$ solving $F(w, x, y) = 1$ defines the capital decay ratio $s(x, y)$. -/
def capitalDecayAux {d : ℕ} (c h : Fin d → ℝ) (w : ℝ) (x y : Fin d → ℝ) : ℝ :=
  w + transactionCostPenalty c h (w • y - x)

lemma capitalDecayAux_def {d : ℕ} (c h : Fin d → ℝ) (w : ℝ) (x y : Fin d → ℝ) :
    capitalDecayAux c h w x y = w + transactionCostPenalty c h (w • y - x) :=
  rfl

/-- Maximum coordinate $\max_{i=1,\dots,d} r_i$ of a rate vector $r \in \mathbb{R}^d$. -/
noncomputable def maxCostRate {d : ℕ} [NeZero d] (r : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r

/-- Minimum coordinate $\min_{i=1,\dots,d} r_i$ of a rate vector $r \in \mathbb{R}^d$. -/
noncomputable def minCostRate {d : ℕ} [NeZero d] (r : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty r

lemma maxCostRate_def {d : ℕ} [NeZero d] (r : Fin d → ℝ) :
    maxCostRate r = Finset.univ.sup' Finset.univ_nonempty r :=
  rfl

lemma minCostRate_def {d : ℕ} [NeZero d] (r : Fin d → ℝ) :
    minCostRate r = Finset.univ.inf' Finset.univ_nonempty r :=
  rfl

lemma le_maxCostRate {d : ℕ} [NeZero d] (r : Fin d → ℝ) (i : Fin d) :
    r i ≤ maxCostRate r :=
  Finset.le_sup' r (Finset.mem_univ i)

lemma minCostRate_le {d : ℕ} [NeZero d] (r : Fin d → ℝ) (i : Fin d) :
    minCostRate r ≤ r i :=
  Finset.inf'_le r (Finset.mem_univ i)

lemma maxCostRate_pos_of_pos {d : ℕ} [NeZero d] {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    0 < maxCostRate r :=
  lt_of_lt_of_le (hr 0) (le_maxCostRate r 0)

lemma maxCostRate_lt_one {d : ℕ} [NeZero d] {r : Fin d → ℝ} (hr : ∀ i, r i < 1) :
    maxCostRate r < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i

lemma minCostRate_pos_of_pos {d : ℕ} [NeZero d] {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    0 < minCostRate r :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i

/-- Uniform lower bound $\tilde{s} = (1 - \max_i h_i) / (1 + \max_i c_i) \in (0, 1)$ for the
capital decay function $s(x, y)$ across all $x, y \in \mathcal{S}$. -/
noncomputable def capitalDecayLowerBound {d : ℕ} [NeZero d] (c h : Fin d → ℝ) : ℝ :=
  (1 - maxCostRate h) / (1 + maxCostRate c)

lemma capitalDecayLowerBound_def {d : ℕ} [NeZero d] (c h : Fin d → ℝ) :
    capitalDecayLowerBound c h = (1 - maxCostRate h) / (1 + maxCostRate c) :=
  rfl

/-- Under valid cost rates, the uniform capital decay lower bound $\tilde{s}$ is strictly
positive. -/
lemma capitalDecayLowerBound_pos {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) : 0 < capitalDecayLowerBound c h := by
  have hh : maxCostRate h < 1 := maxCostRate_lt_one fun i ↦ (hch.2 i).2
  have hc : 0 < maxCostRate c := maxCostRate_pos_of_pos fun i ↦ (hch.1 i).1
  rw [capitalDecayLowerBound_def]
  exact div_pos (sub_pos.mpr hh) (by linarith)

/-- Under valid cost rates, the uniform capital decay lower bound $\tilde{s}$ is strictly less
than $1$. -/
lemma capitalDecayLowerBound_lt_one {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) : capitalDecayLowerBound c h < 1 := by
  have hh : 0 < maxCostRate h := maxCostRate_pos_of_pos fun i ↦ (hch.2 i).1
  have hc : 0 < maxCostRate c := maxCostRate_pos_of_pos fun i ↦ (hch.1 i).1
  rw [capitalDecayLowerBound_def, div_lt_one (by linarith)]
  linarith

/-- Under valid cost rates, $\tilde{s} \in (0, 1)$. -/
lemma capitalDecayLowerBound_mem_Ioo {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) : capitalDecayLowerBound c h ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨capitalDecayLowerBound_pos hch, capitalDecayLowerBound_lt_one hch⟩

/-- Lower-slope inequality for $w \mapsto F(w, x, y)$: for $y \in \mathcal{S}$ and $w_1 \le w_2$,
$F(w_2, x, y) - F(w_1, x, y) \ge (1 - \max_i h_i)(w_2 - w_1)$. -/
lemma mul_sub_le_capitalDecayAux_sub {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) (x : Fin d → ℝ) {y : Fin d → ℝ}
    (hy : y ∈ PortfolioSimplex d) {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) :
    (1 - maxCostRate h) * (w₂ - w₁) ≤
      capitalDecayAux c h w₂ x y - capitalDecayAux c h w₁ x y := by
  have hy0 := apply_nonneg_of_mem_portfolioSimplex hy
  have hy1 := sum_eq_one_of_mem_portfolioSimplex hy
  have h_pos_mono : ∀ i : Fin d,
      0 ≤ c i * (posPart (w₂ • y - x) i - posPart (w₁ • y - x) i) := by
    intro i
    refine mul_nonneg (le_of_lt (hch.1 i).1) (sub_nonneg.mpr ?_)
    simp only [posPart_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact max_le_max_right 0 (sub_le_sub_right (mul_le_mul_of_nonneg_right hw (hy0 i)) (x i))
  have h_neg_bound : ∀ i : Fin d,
      -(maxCostRate h * ((w₂ - w₁) * y i)) ≤
        h i * (negPart (w₂ • y - x) i - negPart (w₁ • y - x) i) := by
    intro i
    have h_diff : negPart (w₁ • y - x) i - negPart (w₂ • y - x) i ≤ (w₂ - w₁) * y i := by
      simp only [negPart_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : -(w₁ * y i - x i) ≤ max (-(w₂ * y i - x i)) 0 + (w₂ - w₁) * y i := by
        have : -(w₁ * y i - x i) = -(w₂ * y i - x i) + (w₂ - w₁) * y i := by ring
        linarith [le_max_left (-(w₂ * y i - x i)) 0]
      have h2 : (0 : ℝ) ≤ max (-(w₂ * y i - x i)) 0 + (w₂ - w₁) * y i :=
        add_nonneg (le_max_right _ 0) (mul_nonneg (sub_nonneg.mpr hw) (hy0 i))
      linarith [max_le h1 h2]
    have h_hi : h i * (negPart (w₁ • y - x) i - negPart (w₂ • y - x) i) ≤
        maxCostRate h * ((w₂ - w₁) * y i) := by
      calc h i * (negPart (w₁ • y - x) i - negPart (w₂ • y - x) i)
          ≤ h i * ((w₂ - w₁) * y i) :=
            mul_le_mul_of_nonneg_left h_diff (le_of_lt (hch.2 i).1)
        _ ≤ maxCostRate h * ((w₂ - w₁) * y i) :=
            mul_le_mul_of_nonneg_right (le_maxCostRate h i)
              (mul_nonneg (sub_nonneg.mpr hw) (hy0 i))
    linarith
  have h_sum_pos : 0 ≤ ∑ i : Fin d, c i * (posPart (w₂ • y - x) i - posPart (w₁ • y - x) i) :=
    Finset.sum_nonneg fun i _ ↦ h_pos_mono i
  have h_sum_neg : -(maxCostRate h * (w₂ - w₁)) ≤
      ∑ i : Fin d, h i * (negPart (w₂ • y - x) i - negPart (w₁ • y - x) i) := by
    calc -(maxCostRate h * (w₂ - w₁))
        = -(maxCostRate h * ((w₂ - w₁) * ∑ i : Fin d, y i)) := by rw [hy1, mul_one]
      _ = ∑ i : Fin d, -(maxCostRate h * ((w₂ - w₁) * y i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ ∑ i : Fin d, h i * (negPart (w₂ • y - x) i - negPart (w₁ • y - x) i) :=
          Finset.sum_le_sum fun i _ ↦ h_neg_bound i
  have h_decomp : capitalDecayAux c h w₂ x y - capitalDecayAux c h w₁ x y =
      (w₂ - w₁) + (∑ i : Fin d, c i * (posPart (w₂ • y - x) i - posPart (w₁ • y - x) i)) +
        (∑ i : Fin d, h i * (negPart (w₂ • y - x) i - negPart (w₁ • y - x) i)) := by
    simp only [capitalDecayAux_def, transactionCostPenalty_def, dotProduct]
    have hc_sub : (∑ i, c i * posPart (w₂ • y - x) i) - (∑ i, c i * posPart (w₁ • y - x) i) =
        ∑ i, c i * (posPart (w₂ • y - x) i - posPart (w₁ • y - x) i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hh_sub : (∑ i, h i * negPart (w₂ • y - x) i) - (∑ i, h i * negPart (w₁ • y - x) i) =
        ∑ i, h i * (negPart (w₂ • y - x) i - negPart (w₁ • y - x) i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  linarith

/-- Symmetric absolute-value lower-slope bound for $w \mapsto F(w, x, y)$. -/
lemma mul_abs_sub_le_abs_capitalDecayAux_sub {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) (x : Fin d → ℝ) {y : Fin d → ℝ}
    (hy : y ∈ PortfolioSimplex d) (w₁ w₂ : ℝ) :
    (1 - maxCostRate h) * |w₁ - w₂| ≤
      |capitalDecayAux c h w₁ x y - capitalDecayAux c h w₂ x y| := by
  have h1 : 0 < 1 - maxCostRate h :=
    sub_pos.mpr (maxCostRate_lt_one fun i ↦ (hch.2 i).2)
  rcases le_total w₂ w₁ with hw | hw
  · have h_le := mul_sub_le_capitalDecayAux_sub hch x hy hw
    have h_rhs : 0 ≤ capitalDecayAux c h w₁ x y - capitalDecayAux c h w₂ x y :=
      le_trans (mul_nonneg (le_of_lt h1) (sub_nonneg.mpr hw)) h_le
    rwa [abs_of_nonneg (sub_nonneg.mpr hw), abs_of_nonneg h_rhs]
  · have h_le := mul_sub_le_capitalDecayAux_sub hch x hy hw
    have h_rhs : 0 ≤ capitalDecayAux c h w₂ x y - capitalDecayAux c h w₁ x y :=
      le_trans (mul_nonneg (le_of_lt h1) (sub_nonneg.mpr hw)) h_le
    rw [← abs_neg (w₁ - w₂), neg_sub, abs_of_nonneg (sub_nonneg.mpr hw),
      ← abs_neg (capitalDecayAux c h w₁ x y - capitalDecayAux c h w₂ x y), neg_sub,
      abs_of_nonneg h_rhs]
    exact h_le

/-- For $y \in \mathcal{S}$ and valid cost rates, $w \mapsto F(w, x, y)$ is strictly increasing on
$\mathbb{R}$. -/
lemma strictMono_capitalDecayAux {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) (x : Fin d → ℝ) {y : Fin d → ℝ}
    (hy : y ∈ PortfolioSimplex d) :
    StrictMono (fun w ↦ capitalDecayAux c h w x y) := by
  intro w₁ w₂ hw
  have h_slope := mul_sub_le_capitalDecayAux_sub hch x hy (le_of_lt hw)
  have h_pos : 0 < (1 - maxCostRate h) * (w₂ - w₁) :=
    mul_pos (sub_pos.mpr (maxCostRate_lt_one fun i ↦ (hch.2 i).2)) (sub_pos.mpr hw)
  linarith

/-- The joint map $(w, x, y) \mapsto F(w, x, y)$ is continuous. -/
lemma continuous_capitalDecayAux {d : ℕ} (c h : Fin d → ℝ) :
    Continuous (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ capitalDecayAux c h p.1 p.2.1 p.2.2) := by
  rw [show (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ capitalDecayAux c h p.1 p.2.1 p.2.2) =
      fun p ↦ p.1 + transactionCostPenalty c h (p.1 • p.2.2 - p.2.1) from
    funext fun p ↦ capitalDecayAux_def c h p.1 p.2.1 p.2.2]
  refine continuous_fst.add ((continuous_transactionCostPenalty c h).comp ?_)
  exact (continuous_fst.smul continuous_snd.snd).sub continuous_snd.fst

/-- At $w = 0$ and $x \in \mathcal{S}$, $F(0, x, y) \ge \min_i h_i$. -/
lemma minCostRate_le_capitalDecayAux_zero {d : ℕ} [NeZero d] (c h : Fin d → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ PortfolioSimplex d) (y : Fin d → ℝ) :
    minCostRate h ≤ capitalDecayAux c h 0 x y := by
  have hx0 := apply_nonneg_of_mem_portfolioSimplex hx
  have hx1 := sum_eq_one_of_mem_portfolioSimplex hx
  have hpos : posPart ((0 : ℝ) • y - x) = 0 := by
    ext i
    simp [posPart_apply, hx0 i]
  have hneg : negPart ((0 : ℝ) • y - x) = x := by
    ext i
    simp [negPart_apply, hx0 i]
  simp only [capitalDecayAux_def, zero_add, transactionCostPenalty_def, hpos, hneg, dotProduct,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  calc minCostRate h = (∑ i : Fin d, x i) * minCostRate h := by rw [hx1, one_mul]
    _ = ∑ i : Fin d, minCostRate h * x i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ ≤ ∑ i : Fin d, h i * x i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (minCostRate_le h i) (hx0 i)

/-- At $w = 0$ and $x \in \mathcal{S}$, $F(0, x, y) \le \max_i h_i$. -/
lemma capitalDecayAux_zero_le_maxCostRate {d : ℕ} [NeZero d] (c h : Fin d → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ PortfolioSimplex d) (y : Fin d → ℝ) :
    capitalDecayAux c h 0 x y ≤ maxCostRate h := by
  have hx0 := apply_nonneg_of_mem_portfolioSimplex hx
  have hx1 := sum_eq_one_of_mem_portfolioSimplex hx
  have hpos : posPart ((0 : ℝ) • y - x) = 0 := by
    ext i
    simp [posPart_apply, hx0 i]
  have hneg : negPart ((0 : ℝ) • y - x) = x := by
    ext i
    simp [negPart_apply, hx0 i]
  simp only [capitalDecayAux_def, zero_add, transactionCostPenalty_def, hpos, hneg, dotProduct,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  calc ∑ i : Fin d, h i * x i
      ≤ ∑ i : Fin d, maxCostRate h * x i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_maxCostRate h i) (hx0 i)
    _ = maxCostRate h * ∑ i : Fin d, x i := by rw [← Finset.mul_sum]
    _ = maxCostRate h := by rw [hx1, mul_one]

/-- Under valid cost rates and $x \in \mathcal{S}$, $F(0, x, y) < 1$. -/
lemma capitalDecayAux_zero_lt_one {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) {x : Fin d → ℝ} (hx : x ∈ PortfolioSimplex d)
    (y : Fin d → ℝ) : capitalDecayAux c h 0 x y < 1 :=
  lt_of_le_of_lt (capitalDecayAux_zero_le_maxCostRate c h hx y)
    (maxCostRate_lt_one fun i ↦ (hch.2 i).2)

/-- At $w = \tilde{s}$ and $x, y \in \mathcal{S}$, $F(\tilde{s}, x, y) \le 1$. -/
lemma capitalDecayAux_lowerBound_le_one {d : ℕ} [NeZero d] {c h x y : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hx : x ∈ PortfolioSimplex d) (hy : y ∈ PortfolioSimplex d) :
    capitalDecayAux c h (capitalDecayLowerBound c h) x y ≤ 1 := by
  have hx0 := apply_nonneg_of_mem_portfolioSimplex hx
  have hx1 := sum_eq_one_of_mem_portfolioSimplex hx
  have hy0 := apply_nonneg_of_mem_portfolioSimplex hy
  have hy1 := sum_eq_one_of_mem_portfolioSimplex hy
  set w := capitalDecayLowerBound c h
  have hw_nonneg : 0 ≤ w := le_of_lt (capitalDecayLowerBound_pos hch)
  have hpos_le : ∀ i : Fin d, posPart (w • y - x) i ≤ w * y i := by
    intro i
    simp only [posPart_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact max_le (sub_le_self _ (hx0 i)) (mul_nonneg hw_nonneg (hy0 i))
  have hneg_le : ∀ i : Fin d, negPart (w • y - x) i ≤ x i := by
    intro i
    simp only [negPart_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_sub]
    exact max_le (sub_le_self _ (mul_nonneg hw_nonneg (hy0 i))) (hx0 i)
  have hc_sum : c ⬝ᵥ posPart (w • y - x) ≤ w * maxCostRate c := by
    calc ∑ i : Fin d, c i * posPart (w • y - x) i
        ≤ ∑ i : Fin d, maxCostRate c * (w * y i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul (le_maxCostRate c i) (hpos_le i) (posPart_nonneg _ i)
            (le_of_lt (maxCostRate_pos_of_pos fun j ↦ (hch.1 j).1))
      _ = maxCostRate c * (w * ∑ i : Fin d, y i) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = w * maxCostRate c := by rw [hy1]; ring
  have hh_sum : h ⬝ᵥ negPart (w • y - x) ≤ maxCostRate h := by
    calc ∑ i : Fin d, h i * negPart (w • y - x) i
        ≤ ∑ i : Fin d, maxCostRate h * x i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul (le_maxCostRate h i) (hneg_le i) (negPart_nonneg _ i)
            (le_of_lt (maxCostRate_pos_of_pos fun j ↦ (hch.2 j).1))
      _ = maxCostRate h * ∑ i : Fin d, x i := by rw [← Finset.mul_sum]
      _ = maxCostRate h := by rw [hx1, mul_one]
  have hc_pos : 0 < 1 + maxCostRate c := by
    linarith [maxCostRate_pos_of_pos fun i ↦ (hch.1 i).1]
  have hw_eq : w * (1 + maxCostRate c) + maxCostRate h = 1 := by
    dsimp [w]
    rw [capitalDecayLowerBound_def, div_mul_cancel₀ _ (ne_of_gt hc_pos)]
    ring
  calc capitalDecayAux c h w x y
      = w + c ⬝ᵥ posPart (w • y - x) + h ⬝ᵥ negPart (w • y - x) := by
        simp [capitalDecayAux_def, transactionCostPenalty_def, add_assoc]
    _ ≤ w + w * maxCostRate c + maxCostRate h := by linarith
    _ = w * (1 + maxCostRate c) + maxCostRate h := by ring
    _ = 1 := hw_eq

/-- At $w = 1$, $F(1, x, y) \ge 1$ under valid cost rates. -/
lemma one_le_capitalDecayAux_one {d : ℕ} {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) (x y : Fin d → ℝ) :
    1 ≤ capitalDecayAux c h 1 x y := by
  simp only [capitalDecayAux_def, le_add_iff_nonneg_right]
  exact transactionCostPenalty_nonneg hch _

/-- At $w = 1$ and $x = y$, $F(1, x, x) = 1$ since rebalancing requires zero trades. -/
@[simp]
lemma capitalDecayAux_one_self {d : ℕ} (c h x : Fin d → ℝ) :
    capitalDecayAux c h 1 x x = 1 := by
  simp [capitalDecayAux_def]

/-- The capital decay function $s(x, y)$ from Lemma 2.1, defined as the unique root $w \ge 0$ of
$F(w, x, y) = w + d(w y - x) = 1$. -/
noncomputable def capitalDecay {d : ℕ} (c h x y : Fin d → ℝ) : ℝ :=
  sInf {w : ℝ | 0 ≤ w ∧ 1 ≤ capitalDecayAux c h w x y}

lemma capitalDecay_def {d : ℕ} (c h x y : Fin d → ℝ) :
    capitalDecay c h x y = sInf {w : ℝ | 0 ≤ w ∧ 1 ≤ capitalDecayAux c h w x y} :=
  rfl

private lemma exists_capitalDecayAux_eq_one {d : ℕ} [NeZero d] {c h x y : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hx : x ∈ PortfolioSimplex d) (hy : y ∈ PortfolioSimplex d) :
    ∃ w ∈ Set.Icc (capitalDecayLowerBound c h) 1, capitalDecayAux c h w x y = 1 := by
  have h_le : capitalDecayLowerBound c h ≤ 1 := le_of_lt (capitalDecayLowerBound_lt_one hch)
  have h_cont : ContinuousOn (fun w ↦ capitalDecayAux c h w x y)
      (Set.Icc (capitalDecayLowerBound c h) 1) := by
    rw [show (fun w ↦ capitalDecayAux c h w x y) =
        fun w ↦ w + transactionCostPenalty c h (w • y - x) from
      funext fun w ↦ capitalDecayAux_def c h w x y]
    refine Continuous.continuousOn (continuous_id.add ?_)
    exact (continuous_transactionCostPenalty c h).comp
      ((continuous_id.smul continuous_const).sub continuous_const)
  have h1 : (1 : ℝ) ∈ Set.Icc (capitalDecayAux c h (capitalDecayLowerBound c h) x y)
      (capitalDecayAux c h 1 x y) :=
    ⟨capitalDecayAux_lowerBound_le_one hch hx hy, one_le_capitalDecayAux_one hch x y⟩
  exact intermediate_value_Icc h_le h_cont h1

/-- For $x, y \in \mathcal{S}$, the capital decay ratio $s(x, y)$ satisfies
$F(s(x, y), x, y) = 1$. -/
lemma capitalDecayAux_capitalDecay {d : ℕ} [NeZero d] {c h x y : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hx : x ∈ PortfolioSimplex d) (hy : y ∈ PortfolioSimplex d) :
    capitalDecayAux c h (capitalDecay c h x y) x y = 1 := by
  rcases exists_capitalDecayAux_eq_one hch hx hy with ⟨w₀, hw₀_mem, hw₀_eq⟩
  have h_strict := strictMono_capitalDecayAux hch x hy
  have hw₀_pos : 0 < w₀ := lt_of_lt_of_le (capitalDecayLowerBound_pos hch) hw₀_mem.1
  have h_set : {w : ℝ | 0 ≤ w ∧ 1 ≤ capitalDecayAux c h w x y} = Set.Ici w₀ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← hw₀_eq, h_strict.le_iff_le]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans (le_of_lt hw₀_pos) h, h⟩⟩
  rw [capitalDecay_def, h_set, csInf_Ici]
  exact hw₀_eq

/-- For $x, y \in \mathcal{S}$, $s(x, y) = w$ if and only if $F(w, x, y) = 1$. -/
lemma capitalDecay_eq_iff {d : ℕ} [NeZero d] {c h x y : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hx : x ∈ PortfolioSimplex d) (hy : y ∈ PortfolioSimplex d)
    {w : ℝ} : capitalDecay c h x y = w ↔ capitalDecayAux c h w x y = 1 := by
  constructor
  · rintro rfl
    exact capitalDecayAux_capitalDecay hch hx hy
  · intro hw
    have h_strict := strictMono_capitalDecayAux hch x hy
    exact h_strict.injective ((capitalDecayAux_capitalDecay hch hx hy).trans hw.symm)

/-- For $x, y \in \mathcal{S}$, the capital decay ratio $s(x, y)$ lies in $[\tilde{s}, 1]$. -/
lemma capitalDecay_mem_Icc {d : ℕ} [NeZero d] {c h x y : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hx : x ∈ PortfolioSimplex d) (hy : y ∈ PortfolioSimplex d) :
    capitalDecay c h x y ∈ Set.Icc (capitalDecayLowerBound c h) 1 := by
  rcases exists_capitalDecayAux_eq_one hch hx hy with ⟨w₀, hw₀_mem, hw₀_eq⟩
  rwa [(capitalDecay_eq_iff hch hx hy).mpr hw₀_eq]

/-- For $x, y \in \mathcal{S}$, the capital decay ratio $s(x, y)$ is strictly positive. -/
lemma capitalDecay_pos {d : ℕ} [NeZero d] {c h x y : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hx : x ∈ PortfolioSimplex d) (hy : y ∈ PortfolioSimplex d) :
    0 < capitalDecay c h x y :=
  lt_of_lt_of_le (capitalDecayLowerBound_pos hch) (capitalDecay_mem_Icc hch hx hy).1

/-- When no portfolio rebalancing occurs ($x = y$), the capital decay ratio is $s(x, x) = 1$. -/
lemma capitalDecay_self {d : ℕ} [NeZero d] {c h x : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hx : x ∈ PortfolioSimplex d) :
    capitalDecay c h x x = 1 :=
  (capitalDecay_eq_iff hch hx hx).mpr (capitalDecayAux_one_self c h x)

/-- The capital decay function $(x, y) \mapsto s(x, y)$ is continuous on
$\mathcal{S} \times \mathcal{S}$. -/
lemma continuousOn_capitalDecay {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) :
    ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ capitalDecay c h p.1 p.2)
      (PortfolioSimplex d ×ˢ PortfolioSimplex d) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ε hε
  set w := capitalDecay c h x y
  have h1 : 0 < 1 - maxCostRate h :=
    sub_pos.mpr (maxCostRate_lt_one fun i ↦ (hch.2 i).2)
  have h_cont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ capitalDecayAux c h w p.1 p.2) :=
    (continuous_capitalDecayAux c h).comp (continuous_const.prodMk continuous_id)
  have h_at := Metric.continuous_iff.mp h_cont (x, y) ((1 - maxCostRate h) * ε) (mul_pos h1 hε)
  rcases h_at with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨x', y'⟩ ⟨hx', hy'⟩ h_dist
  set w' := capitalDecay c h x' y'
  have h_slope := mul_abs_sub_le_abs_capitalDecayAux_sub hch x' hy' w' w
  have hw'_eq : capitalDecayAux c h w' x' y' = 1 :=
    capitalDecayAux_capitalDecay hch hx' hy'
  have hw_eq : capitalDecayAux c h w x y = 1 :=
    capitalDecayAux_capitalDecay hch hx hy
  have h_bound : (1 - maxCostRate h) * |w' - w| < (1 - maxCostRate h) * ε := by
    calc (1 - maxCostRate h) * |w' - w|
        ≤ |capitalDecayAux c h w' x' y' - capitalDecayAux c h w x' y'| := h_slope
      _ = |capitalDecayAux c h w x' y' - capitalDecayAux c h w x y| := by
          rw [hw'_eq, hw_eq, abs_sub_comm]
      _ < (1 - maxCostRate h) * ε := by
          simpa [Real.dist_eq] using hδ (x', y') h_dist
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left h_bound (le_of_lt h1)

/-- The log capital decay function $(x, y) \mapsto \ln s(x, y)$ is continuous on
$\mathcal{S} \times \mathcal{S}$. -/
lemma continuousOn_log_capitalDecay {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) :
    ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Real.log (capitalDecay c h p.1 p.2))
      (PortfolioSimplex d ×ˢ PortfolioSimplex d) :=
  ContinuousOn.log (continuousOn_capitalDecay hch) fun _ hp ↦
    ne_of_gt (capitalDecay_pos hch hp.1 hp.2)

/-- The log capital decay function $(x, y) \mapsto \ln s(x, y)$ is uniformly continuous on the
compact product $\mathcal{S} \times \mathcal{S}$. -/
lemma uniformContinuousOn_log_capitalDecay {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) :
    UniformContinuousOn
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Real.log (capitalDecay c h p.1 p.2))
      (PortfolioSimplex d ×ˢ PortfolioSimplex d) :=
  ((isCompact_portfolioSimplex d).prod
    (isCompact_portfolioSimplex d)).uniformContinuousOn_of_continuous
    (continuousOn_log_capitalDecay hch)

end Papers.arxiv_2201_02828
