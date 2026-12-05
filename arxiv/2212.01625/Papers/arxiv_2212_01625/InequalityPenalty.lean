module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Colucci, Stan van der Linde, Frank
   Phillipson, "Power network optimization: a quantum approach", arXiv:2212.01625 (v1),
   https://arxiv.org/abs/2212.01625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01625.PenaltyToolbox
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Analysis of the Approximate Linear-Inequality Penalty Function

This module formalizes Appendix A.2 of Colucci, van der Linde, and Phillipson
(`arXiv:2212.01625v1`, `main_v1.tex`):
1. The $\frac{1}{4}$-threshold feasibility characterization for the rescaled approximate
   inequality penalty $P(\bm{x}, \bm{z})$.
2. Analysis of the scaling constant $\alpha_K = \frac{2^K - 1/2}{b - c}$,
   including a genuine discrete counterexample for fixed $(\bm{a}, b)$, the two-root continuum
   characterization on $[c, \infty)$, and repaired nonnegative continuum and universal
   binary-vector uniqueness theorems.
3. Exact evaluation of the minimum infeasible penalty
   $\min_{\bm{z} \in \{0, 1\}^K} P(\bm{x}, \bm{z}) =
   \frac{1}{4} + \alpha_K \varepsilon + (\alpha_K \varepsilon)^2$
   where $\varepsilon = \bm{a}^\intercal \bm{x} - b$.

## Main declarations

* `Papers.arxiv_2212_01625.exists_nat_lt_two_pow_sq_sub_le_quarter`,
  `Papers.arxiv_2212_01625.mem_feasibleSet_iff_exists_ineqPenalty_le_quarter`,
  `Papers.arxiv_2212_01625.mem_feasibleSet_iff_exists_ineqPenalty_tightLowerBound_le_quarter`,
  `Papers.arxiv_2212_01625.csInf_ineqPenalty_le_quarter_iff_mem_feasibleSet`,
  `Papers.arxiv_2212_01625.not_mem_feasibleSet_iff_forall_quarter_lt_ineqPenalty`:
  nearest-integer coverage of $[-1/2, 2^K - 1/2]$ and the $\frac{1}{4}$-threshold feasibility
  characterization.
* `Papers.arxiv_2212_01625.scaledIneqPenalty`,
  `Papers.arxiv_2212_01625.scaledIneqPenalty_equiv_of_eq_ineqScale`,
  `Papers.arxiv_2212_01625.exists_ne_ineqScale_scaledIneqPenalty_equiv`,
  `Papers.arxiv_2212_01625.continuum_scaledPenalty_equiv_iff_eq_ineqScale_or_neg_half_div`,
  `Papers.arxiv_2212_01625.continuum_scaledPenalty_equiv_iff_eq_ineqScale`,
  `Papers.arxiv_2212_01625.universal_scaledIneqPenalty_equiv_iff_eq_ineqScale`,
  `Papers.arxiv_2212_01625.universal_scaledIneqPenalty_tightLowerBound_equiv_iff_eq_ineqScale`:
  scaling-constant equivalence, discrete counterexample, continuum characterization, and universal
  uniqueness repairs.
* `Papers.arxiv_2212_01625.ineqPenalty_ones_eq`,
  `Papers.arxiv_2212_01625.le_ineqPenalty_of_not_mem_feasibleSet`,
  `Papers.arxiv_2212_01625.csInf_ineqPenalty_eq_of_not_mem_feasibleSet`:
  minimum penalty of an infeasible binary vector in terms of the violation
  $\varepsilon = \bm{a}^\intercal \bm{x} - b$.

## Source correspondence

* Appendix A.2, Theorem 1 (, `main_v1.tex` lines 636–696):
  `Papers.arxiv_2212_01625.mem_feasibleSet_iff_exists_ineqPenalty_le_quarter`,
  `Papers.arxiv_2212_01625.mem_feasibleSet_iff_exists_ineqPenalty_tightLowerBound_le_quarter`,
  `Papers.arxiv_2212_01625.csInf_ineqPenalty_le_quarter_iff_mem_feasibleSet`,
  `Papers.arxiv_2212_01625.not_mem_feasibleSet_iff_forall_quarter_lt_ineqPenalty`.
* Appendix A.2, Proposition 2 (, `main_v1.tex` lines 699–753):
  `Papers.arxiv_2212_01625.scaledIneqPenalty`,
  `Papers.arxiv_2212_01625.scaledIneqPenalty_equiv_of_eq_ineqScale`,
  `Papers.arxiv_2212_01625.exists_ne_ineqScale_scaledIneqPenalty_equiv`,
  `Papers.arxiv_2212_01625.continuum_scaledPenalty_equiv_iff_eq_ineqScale_or_neg_half_div`,
  `Papers.arxiv_2212_01625.continuum_scaledPenalty_equiv_iff_eq_ineqScale`,
  `Papers.arxiv_2212_01625.universal_scaledIneqPenalty_equiv_iff_eq_ineqScale`,
  `Papers.arxiv_2212_01625.universal_scaledIneqPenalty_tightLowerBound_equiv_iff_eq_ineqScale`.
* Appendix A.2, Proposition 3 (, `main_v1.tex` lines 761–797):
  `Papers.arxiv_2212_01625.ineqPenalty_ones_eq`,
  `Papers.arxiv_2212_01625.le_ineqPenalty_of_not_mem_feasibleSet`,
  `Papers.arxiv_2212_01625.csInf_ineqPenalty_eq_of_not_mem_feasibleSet`.

## Formalization Notes

* In Appendix A.2, Proposition 2, for a fixed pair $(\bm{a}, b)$,
  $\bm{a}^\intercal \bm{x}$ takes only finitely many values on $\{0, 1\}^n$, so an entire interval
  of scaling constants $\alpha_K > 0$ satisfies the feasibility equivalence
  (`exists_ne_ineqScale_scaledIneqPenalty_equiv`). Moreover, on the continuous domain
  $y \in [c, \infty)$, Case (iv) ($\alpha_K < 0$, line 744) assumes $b \ge c - 1 / \alpha_K$,
  which omits the degenerate negative root $\alpha_K = \frac{-1/2}{b - c} < 0$. See
  `README.md#formalization-notes` for details.
-/

public noncomputable section

namespace Papers.arxiv_2212_01625

open Optimization Optimization.Qubo PaperLib.UnitCommitment
open scoped Matrix

/-! ### 1. Feasibility characterization of the approximate inequality penalty -/

private lemma sq_le_quarter_iff (t : ℝ) : t ^ 2 ≤ 1 / 4 ↔ -1 / 2 ≤ t ∧ t ≤ 1 / 2 :=
  ⟨fun _ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ by nlinarith⟩

private lemma exists_nat_lt_two_pow_binaryAncillaVal :
    ∀ {K : ℕ} {z : Fin K → ℝ},
      IsBinaryVec z → ∃ m : ℕ, m < 2 ^ K ∧ binaryAncillaVal z = (m : ℝ)
  | 0, z, _ => ⟨0, by simp, by simp⟩
  | K + 1, z, hz => by
      have hsplit : binaryAncillaVal z =
          binaryAncillaVal (fun i : Fin K ↦ z i.castSucc) + (2 : ℝ) ^ K * z (Fin.last K) := by
        simp [Fin.sum_univ_castSucc]
      rcases exists_nat_lt_two_pow_binaryAncillaVal
        ((isBinaryVec_iff _).mpr fun i ↦ (isBinaryVec_iff z).mp hz i.castSucc) with
        ⟨m₀, hm₀, hsum₀⟩
      rw [hsplit, hsum₀]
      rcases (isBinaryVec_iff z).mp hz (Fin.last K) with h0 | h1
      · refine ⟨m₀, lt_of_lt_of_le hm₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)), ?_⟩
        rw [h0]; ring
      · refine ⟨m₀ + 2 ^ K, by rw [Nat.pow_succ]; omega, ?_⟩
        rw [h1]; push_cast; ring

/-- A real number $u$ lies within distance $\frac{1}{2}$ of some natural number
$m \in \{0, 1, \dots, 2^K - 1\}$ if and only if $-\frac{1}{2} \le u \le 2^K - \frac{1}{2}$. -/
theorem exists_nat_lt_two_pow_sq_sub_le_quarter (K : ℕ) (u : ℝ) :
    (∃ m : ℕ, m < 2 ^ K ∧ (u - (m : ℝ)) ^ 2 ≤ 1 / 4) ↔
      -1 / 2 ≤ u ∧ u ≤ (2 : ℝ) ^ K - 1 / 2 := by
  constructor
  · rintro ⟨m, hm, hsq⟩
    rw [sq_le_quarter_iff] at hsq
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ K := by
      have hle : m + 1 ≤ 2 ^ K := hm
      exact_mod_cast hle
    constructor <;> linarith
  · rintro ⟨hlow, hhigh⟩
    rcases lt_or_eq_of_le hhigh with hlt | rfl
    · set m : ℕ := ⌊u + 1 / 2⌋₊
      have hfloor_le : (m : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by linarith)
      have hlt_floor : u + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (u + 1 / 2)
      have hm_lt : m < 2 ^ K := by
        have hcast : (m : ℝ) < ((2 ^ K : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat]; linarith
        exact Nat.cast_lt.mp hcast
      refine ⟨m, hm_lt, ?_⟩
      rw [sq_le_quarter_iff]
      constructor <;> linarith
    · have hpow_pos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
      refine ⟨2 ^ K - 1, Nat.sub_lt hpow_pos (by norm_num), ?_⟩
      rw [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      norm_num

/-- Given $(\bm{a}, b)$ defining $F = \{\bm{x} \in \{0, 1\}^n \mid \bm{a}^\intercal \bm{x} \le b\}$
and a lower bound $c < b$ of $\bm{a}^\intercal \bm{y}$ on $\{0, 1\}^n$, a binary vector
$\bm{x} \in \{0, 1\}^n$ belongs to $F$ if and only if there exists $\bm{z} \in \{0, 1\}^K$ such
that $P(\bm{x}, \bm{z}) \le \frac{1}{4}$. -/
theorem mem_feasibleSet_iff_exists_ineqPenalty_le_quarter {n : Type*} [Fintype n] {K : ℕ}
    (a : n → ℝ) (b c : ℝ) (hcb : c < b)
    (hc : ∀ y : n → ℝ, IsBinaryVec y → c ≤ a ⬝ᵥ y)
    {x : n → ℝ} (hx : IsBinaryVec x) :
    x ∈ feasibleSet a b ↔
      ∃ z : Fin K → ℝ, IsBinaryVec z ∧ ineqPenalty a b c x z ≤ 1 / 4 := by
  have hcx : c ≤ a ⬝ᵥ x := hc x hx
  have hnonneg : 0 ≤ ineqScale b c K * (a ⬝ᵥ x - c) :=
    mul_nonneg (le_of_lt (ineqScale_pos hcb K)) (sub_nonneg.mpr hcx)
  rw [mem_feasibleSet_iff, and_iff_right hx, rescaled_dotProduct_bounds_iff a hcb K hcx]
  have hcov := exists_nat_lt_two_pow_sq_sub_le_quarter K (ineqScale b c K * (a ⬝ᵥ x - c))
  constructor
  · rintro ⟨_, hub⟩
    rcases hcov.mpr ⟨by linarith, hub⟩ with ⟨m, hm, hsq⟩
    rcases exists_isBinaryVec_binaryAncillaVal_eq_iff.mpr hm with ⟨z, hz, hsum⟩
    refine ⟨z, hz, ?_⟩
    rw [ineqPenalty_def, hsum]
    exact hsq
  · rintro ⟨z, hz, hpen⟩
    rcases exists_nat_lt_two_pow_binaryAncillaVal hz with ⟨m, hm, hsum⟩
    rw [ineqPenalty_def, hsum] at hpen
    exact ⟨hnonneg, (hcov.mp ⟨m, hm, hpen⟩).2⟩

/-- Specialization of `mem_feasibleSet_iff_exists_ineqPenalty_le_quarter` to the canonical tight
lower bound $c = \mathrm{tightLowerBound}(\bm{a})$. -/
theorem mem_feasibleSet_iff_exists_ineqPenalty_tightLowerBound_le_quarter
    {n : Type*} [Fintype n] {K : ℕ}
    (a : n → ℝ) (b : ℝ) (hcb : tightLowerBound a < b) {x : n → ℝ} (hx : IsBinaryVec x) :
    x ∈ feasibleSet a b ↔
      ∃ z : Fin K → ℝ, IsBinaryVec z ∧ ineqPenalty a b (tightLowerBound a) x z ≤ 1 / 4 :=
  mem_feasibleSet_iff_exists_ineqPenalty_le_quarter a b (tightLowerBound a) hcb
    (fun _ hy ↦ tightLowerBound_le_dotProduct a hy) hx

/-- Contrapositive violation characterization: for any binary vector $\bm{x} \in \{0, 1\}^n$,
$\bm{x} \notin F$ if and only if $P(\bm{x}, \bm{z}) > \frac{1}{4}$ for every binary slack vector
$\bm{z} \in \{0, 1\}^K$. -/
theorem not_mem_feasibleSet_iff_forall_quarter_lt_ineqPenalty {n : Type*} [Fintype n] {K : ℕ}
    (a : n → ℝ) (b c : ℝ) (hcb : c < b)
    (hc : ∀ y : n → ℝ, IsBinaryVec y → c ≤ a ⬝ᵥ y)
    {x : n → ℝ} (hx : IsBinaryVec x) :
    x ∉ feasibleSet a b ↔ ∀ z : Fin K → ℝ, IsBinaryVec z → 1 / 4 < ineqPenalty a b c x z := by
  rw [mem_feasibleSet_iff_exists_ineqPenalty_le_quarter (K := K) a b c hcb hc hx]
  push Not
  rfl

/-- Minimum-penalty threshold characterization: for any binary vector $\bm{x} \in \{0, 1\}^n$, the
minimum of $P(\bm{x}, \bm{z})$ over $\bm{z} \in \{0, 1\}^K$ is at most $\frac{1}{4}$ if and only if
$\bm{x} \in F$. -/
theorem csInf_ineqPenalty_le_quarter_iff_mem_feasibleSet {n : Type*} [Fintype n] (K : ℕ)
    (a : n → ℝ) (b c : ℝ) (hcb : c < b)
    (hc : ∀ y : n → ℝ, IsBinaryVec y → c ≤ a ⬝ᵥ y)
    {x : n → ℝ} (hx : IsBinaryVec x) :
    sInf ((fun z : Fin K → ℝ ↦ ineqPenalty a b c x z) '' {z | IsBinaryVec z}) ≤ 1 / 4 ↔
      x ∈ feasibleSet a b := by
  have hfin : {z : Fin K → ℝ | IsBinaryVec z}.Finite :=
    PaperLib.UnitCommitment.finite_isBinaryVec
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr ⟨0, isBinaryVec_zero⟩
  obtain ⟨zmin, hzmin_mem, hzmin_le⟩ :=
    Finset.exists_min_image hfin.toFinset (fun z ↦ ineqPenalty a b c x z) hne
  have hzmin : IsBinaryVec zmin := hfin.mem_toFinset.mp hzmin_mem
  have hcsInf :
      sInf ((fun z : Fin K → ℝ ↦ ineqPenalty a b c x z) '' {z | IsBinaryVec z}) =
        ineqPenalty a b c x zmin :=
    IsLeast.csInf_eq ⟨⟨zmin, hzmin, rfl⟩,
      by rintro _ ⟨z, hz, rfl⟩; exact hzmin_le z (hfin.mem_toFinset.mpr hz)⟩
  rw [hcsInf, mem_feasibleSet_iff_exists_ineqPenalty_le_quarter (K := K) a b c hcb hc hx]
  exact ⟨fun hle ↦ ⟨zmin, hzmin, hle⟩,
    fun ⟨z, hz, hle⟩ ↦ le_trans (hzmin_le z (hfin.mem_toFinset.mpr hz)) hle⟩

/-! ### 2. Scaling-constant uniqueness, discrete counterexample, and repaired characterizations -/

/-- The integer-slack penalty $P(\bm{x}, z) = (\alpha(\bm{a}^\intercal \bm{x} - c) - z)^2$
parameterized by an arbitrary real scaling constant $\alpha \in \mathbb{R}$ and integer slack
$z \in \{0, 1, \dots, 2^K - 1\}$. -/
def scaledIneqPenalty {n : Type*} [Fintype n] (α : ℝ) (a : n → ℝ) (c : ℝ)
    (x : n → ℝ) (z : ℕ) : ℝ :=
  (α * (a ⬝ᵥ x - c) - (z : ℝ)) ^ 2

theorem scaledIneqPenalty_def {n : Type*} [Fintype n] (α : ℝ) (a : n → ℝ) (c : ℝ)
    (x : n → ℝ) (z : ℕ) :
    scaledIneqPenalty α a c x z = (α * (a ⬝ᵥ x - c) - (z : ℝ)) ^ 2 := by rfl

/-- Forward direction of the scaling characterization: when $\alpha = \frac{2^K - 1/2}{b - c}$, a
binary vector $\bm{x} \in \{0, 1\}^n$ belongs to $F$ if and only if there exists
$z \in \{0, 1, \dots, 2^K - 1\}$ such that $P(\bm{x}, z) \le \frac{1}{4}$. -/
theorem scaledIneqPenalty_equiv_of_eq_ineqScale {n : Type*} [Fintype n] {K : ℕ}
    (a : n → ℝ) (b c α : ℝ) (hcb : c < b)
    (hc : ∀ y : n → ℝ, IsBinaryVec y → c ≤ a ⬝ᵥ y)
    (hα : α = ineqScale b c K) {x : n → ℝ} (hx : IsBinaryVec x) :
    x ∈ feasibleSet a b ↔ ∃ z < 2 ^ K, scaledIneqPenalty α a c x z ≤ 1 / 4 := by
  subst hα
  rw [mem_feasibleSet_iff_exists_ineqPenalty_le_quarter (K := K) a b c hcb hc hx]
  constructor
  · rintro ⟨z, hz, hpen⟩
    rcases exists_nat_lt_two_pow_binaryAncillaVal hz with ⟨m, hm, hsum⟩
    refine ⟨m, hm, ?_⟩
    rw [scaledIneqPenalty_def]
    rw [ineqPenalty_def, hsum] at hpen
    exact hpen
  · rintro ⟨m, hm, hpen⟩
    rcases exists_isBinaryVec_binaryAncillaVal_eq_iff.mpr hm with ⟨z, hz, hsum⟩
    refine ⟨z, hz, ?_⟩
    rw [ineqPenalty_def, hsum]
    rw [scaledIneqPenalty_def] at hpen
    exact hpen

/-- Coefficient vector $\bm{a} = (\frac{1}{2}, 1) \in \mathbb{R}^2$ for the discrete
counterexample to fixed-$(\bm{a}, b)$ uniqueness of the scaling constant $\alpha_K$. -/
def propUniqueCounterexampleA : Fin 2 → ℝ := ![1 / 2, 1]

/-- Threshold $b = \frac{1}{2}$ for the discrete counterexample to fixed-$(\bm{a}, b)$ uniqueness
of $\alpha_K$. -/
def propUniqueCounterexampleB : ℝ := 1 / 2

/-- Tight lower bound $c = 0$ for the discrete counterexample to fixed-$(\bm{a}, b)$ uniqueness
of $\alpha_K$. -/
def propUniqueCounterexampleC : ℝ := 0

/-- The tight lower bound of `propUniqueCounterexampleA` on $\{0, 1\}^2$ is $c = 0$. -/
@[simp]
theorem tightLowerBound_propUniqueCounterexampleA :
    tightLowerBound propUniqueCounterexampleA = propUniqueCounterexampleC := by
  rw [tightLowerBound_def, Fin.sum_univ_two]
  dsimp [propUniqueCounterexampleA, propUniqueCounterexampleC]
  norm_num

/-- In the counterexample instance, $c < b$ ($0 < \frac{1}{2}$). -/
theorem propUniqueCounterexampleC_lt_B :
    propUniqueCounterexampleC < propUniqueCounterexampleB := by
  dsimp [propUniqueCounterexampleC, propUniqueCounterexampleB]
  norm_num

/-- The binary vector $(1, 0) \in \{0, 1\}^2$ is feasible and attains the threshold
$\bm{a}^\intercal (1, 0) = b = \frac{1}{2}$. -/
theorem mem_feasibleSet_propUniqueCounterexample_e0 :
    ![(1 : ℝ), 0] ∈ feasibleSet propUniqueCounterexampleA propUniqueCounterexampleB ∧
      propUniqueCounterexampleA ⬝ᵥ ![(1 : ℝ), 0] = propUniqueCounterexampleB := by
  rw [mem_feasibleSet_iff]
  refine ⟨⟨(isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp, ?_⟩, ?_⟩ <;> {
    simp only [dotProduct, Fin.sum_univ_two, propUniqueCounterexampleA, propUniqueCounterexampleB]
    norm_num
  }

/-- The binary vector $(0, 1) \in \{0, 1\}^2$ violates $\bm{a}^\intercal \bm{x} \le b$. -/
theorem not_mem_feasibleSet_propUniqueCounterexample_e1 :
    ![(0 : ℝ), 1] ∉ feasibleSet propUniqueCounterexampleA propUniqueCounterexampleB := by
  intro h
  rw [mem_feasibleSet_iff] at h
  have hle := h.2
  simp only [dotProduct, Fin.sum_univ_two, propUniqueCounterexampleA, propUniqueCounterexampleB]
    at hle
  norm_num at hle

/-- The canonical formula $\alpha_K = \frac{2^K - 1/2}{b - c}$ at $K = 1$ gives $\alpha_1 = 3$ on
the counterexample instance. -/
@[simp]
theorem ineqScale_propUniqueCounterexample :
    ineqScale propUniqueCounterexampleB propUniqueCounterexampleC 1 = 3 := by
  rw [ineqScale_def]
  dsimp [propUniqueCounterexampleB, propUniqueCounterexampleC]
  norm_num

/-- Discrete counterexample to fixed-$(\bm{a}, b)$ uniqueness of the scaling constant: for
$\bm{a} = (\frac{1}{2}, 1)$, $b = \frac{1}{2}$, $c = 0 = \mathrm{tightLowerBound}(\bm{a})$, and
$K = 1$, there exists a strictly positive scaling constant $\alpha = 2 \ne 3 =
\frac{2^1 - 1/2}{b - c}$ for which the $\frac{1}{4}$-threshold feasibility equivalence holds for
every binary vector $\bm{x} \in \{0, 1\}^2$. -/
theorem exists_ne_ineqScale_scaledIneqPenalty_equiv :
    ∃ α : ℝ, 0 < α ∧ α ≠ ineqScale propUniqueCounterexampleB propUniqueCounterexampleC 1 ∧
      ∀ x : Fin 2 → ℝ, IsBinaryVec x →
        (x ∈ feasibleSet propUniqueCounterexampleA propUniqueCounterexampleB ↔
          ∃ z < 2 ^ 1,
            scaledIneqPenalty α propUniqueCounterexampleA propUniqueCounterexampleC x z ≤
              1 / 4) := by
  refine ⟨2, by norm_num, by rw [ineqScale_propUniqueCounterexample]; norm_num, fun x hx ↦ ?_⟩
  have hx0 : x 0 = 0 ∨ x 0 = 1 := (isBinaryVec_iff x).mp hx 0
  have hx1 : x 1 = 0 ∨ x 1 = 1 := (isBinaryVec_iff x).mp hx 1
  rw [mem_feasibleSet_iff, and_iff_right hx]
  have hlin : propUniqueCounterexampleA ⬝ᵥ x = (1 / 2 : ℝ) * x 0 + 1 * x 1 := by
    simp [dotProduct, Fin.sum_univ_two, propUniqueCounterexampleA]
  have hz_iff :
      (∃ z < 2 ^ 1,
        scaledIneqPenalty 2 propUniqueCounterexampleA propUniqueCounterexampleC x z ≤ 1 / 4) ↔
        scaledIneqPenalty 2 propUniqueCounterexampleA propUniqueCounterexampleC x 0 ≤ 1 / 4 ∨
          scaledIneqPenalty 2 propUniqueCounterexampleA propUniqueCounterexampleC x 1 ≤ 1 / 4 := by
    constructor
    · rintro ⟨z, hz, hle⟩
      have hz01 : z = 0 ∨ z = 1 := by omega
      rcases hz01 with rfl | rfl
      · exact Or.inl hle
      · exact Or.inr hle
    · rintro (h0 | h1)
      · exact ⟨0, by norm_num, h0⟩
      · exact ⟨1, by norm_num, h1⟩
  rw [hz_iff, scaledIneqPenalty_def, scaledIneqPenalty_def, hlin]
  dsimp [propUniqueCounterexampleB, propUniqueCounterexampleC]
  rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;> rw [h0, h1] <;> norm_num

/-- Complete two-root continuum characterization of the scaling constant $\alpha \in \mathbb{R}$:
for $c < b$, the equivalence between $y \le b$ and
$\exists z < 2^K,\ (\alpha(y - c) - z)^2 \le \frac{1}{4}$ holds for all real $y \ge c$ if and only
if $\alpha = \frac{2^K - 1/2}{b - c}$ or $\alpha = \frac{-1/2}{b - c}$ (where the negative root
maps $[c, b]$ onto $[-1/2, 0]$, covered by $z = 0$ alone). -/
theorem continuum_scaledPenalty_equiv_iff_eq_ineqScale_or_neg_half_div {b c α : ℝ}
    (hcb : c < b) (K : ℕ) :
    (∀ y : ℝ, c ≤ y →
      (y ≤ b ↔ ∃ z : ℕ, z < 2 ^ K ∧ (α * (y - c) - (z : ℝ)) ^ 2 ≤ 1 / 4)) ↔
      α = ineqScale b c K ∨ α = (-1 / 2) / (b - c) := by
  have hbc_pos : 0 < b - c := sub_pos.mpr hcb
  have hbc_ne : b - c ≠ 0 := ne_of_gt hbc_pos
  have hnum_pos : (0 : ℝ) < (2 : ℝ) ^ K - 1 / 2 := by linarith [half_lt_two_pow K]
  have hcov : ∀ y : ℝ,
      (∃ z : ℕ, z < 2 ^ K ∧ (α * (y - c) - (z : ℝ)) ^ 2 ≤ 1 / 4) ↔
        -1 / 2 ≤ α * (y - c) ∧ α * (y - c) ≤ (2 : ℝ) ^ K - 1 / 2 :=
    fun y ↦ exists_nat_lt_two_pow_sq_sub_le_quarter K (α * (y - c))
  constructor
  · intro H
    have Hb := ((H b (le_of_lt hcb)).trans (hcov b)).mp le_rfl
    rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
    · right
      have h1 : α * (b - c) = -1 / 2 := by
        by_contra hne
        have hlt : -1 / 2 < α * (b - c) := lt_of_le_of_ne Hb.1 (Ne.symm hne)
        set y : ℝ := c + (-1 / 2) / α
        have hmul_y : α * (y - c) = -1 / 2 := by
          dsimp [y]; rw [add_sub_cancel_left, mul_div_cancel₀ _ (ne_of_lt hα_neg)]
        have hy_gt_b : b < y := by nlinarith
        have hcy : c ≤ y := le_of_lt (lt_trans hcb hy_gt_b)
        have hy_le_b : y ≤ b := ((H y hcy).trans (hcov y)).mpr ⟨by linarith, by linarith⟩
        linarith
      exact eq_div_of_mul_eq hbc_ne h1
    · exfalso
      have hbp1 : b + 1 ≤ b :=
        ((H (b + 1) (by linarith)).trans (hcov (b + 1))).mpr ⟨by norm_num, by linarith⟩
      linarith
    · left
      rw [ineqScale_def]
      have h1 : α * (b - c) = (2 : ℝ) ^ K - 1 / 2 := by
        by_contra hne
        have hlt : α * (b - c) < (2 : ℝ) ^ K - 1 / 2 := lt_of_le_of_ne Hb.2 hne
        set y : ℝ := c + ((2 : ℝ) ^ K - 1 / 2) / α
        have hmul_y : α * (y - c) = (2 : ℝ) ^ K - 1 / 2 := by
          dsimp [y]; rw [add_sub_cancel_left, mul_div_cancel₀ _ (ne_of_gt hα_pos)]
        have hy_gt_b : b < y := by nlinarith
        have hcy : c ≤ y := le_of_lt (lt_trans hcb hy_gt_b)
        have hy_le_b : y ≤ b := ((H y hcy).trans (hcov y)).mpr ⟨by linarith, by linarith⟩
        linarith
      exact eq_div_of_mul_eq hbc_ne h1
  · rintro (rfl | rfl)
    · intro y hcy
      rw [hcov y]
      have hα_pos : 0 < ineqScale b c K := ineqScale_pos hcb K
      have hmul : ineqScale b c K * (b - c) = (2 : ℝ) ^ K - 1 / 2 := ineqScale_mul_sub hcb K
      have hnonneg : 0 ≤ ineqScale b c K * (y - c) :=
        mul_nonneg (le_of_lt hα_pos) (sub_nonneg.mpr hcy)
      constructor
      · intro hyb
        refine ⟨by linarith, ?_⟩
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hyb c) (le_of_lt hα_pos)
      · rintro ⟨_, hub⟩
        rw [← hmul] at hub
        linarith [le_of_mul_le_mul_left hub hα_pos]
    · intro y hcy
      rw [hcov y]
      have hα_neg : (-1 / 2) / (b - c) < 0 := div_neg_of_neg_of_pos (by norm_num) hbc_pos
      have hmul : ((-1 / 2) / (b - c)) * (b - c) = -1 / 2 := div_mul_cancel₀ _ hbc_ne
      have hnonpos : ((-1 / 2) / (b - c)) * (y - c) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hα_neg) (sub_nonneg.mpr hcy)
      constructor
      · intro hyb
        have hle : ((-1 / 2) / (b - c)) * (b - c) ≤ ((-1 / 2) / (b - c)) * (y - c) :=
          mul_le_mul_of_nonpos_left (sub_le_sub_right hyb c) (le_of_lt hα_neg)
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hlb, _⟩
        nlinarith

/-- Repaired continuum uniqueness of the scaling constant $\alpha_K$: among nonnegative scaling
constants $\alpha \ge 0$ with $c < b$, the equivalence between $y \le b$ and
$\exists z < 2^K,\ (\alpha(y - c) - z)^2 \le \frac{1}{4}$ holds for all real $y \ge c$ if and only
if $\alpha = \frac{2^K - 1/2}{b - c}$. -/
theorem continuum_scaledPenalty_equiv_iff_eq_ineqScale {b c α : ℝ}
    (hcb : c < b) (hα : 0 ≤ α) (K : ℕ) :
    (∀ y : ℝ, c ≤ y →
      (y ≤ b ↔ ∃ z : ℕ, z < 2 ^ K ∧ (α * (y - c) - (z : ℝ)) ^ 2 ≤ 1 / 4)) ↔
      α = ineqScale b c K := by
  rw [continuum_scaledPenalty_equiv_iff_eq_ineqScale_or_neg_half_div hcb K]
  have hneg : (-1 / 2) / (b - c) < 0 := div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hcb)
  exact ⟨fun h ↦ h.elim id (fun h' ↦ by linarith), Or.inl⟩

/-- Repaired universal binary-vector uniqueness of the scaling constant $\alpha_K$ over exact
tight-lower-bound instances: for dimension $n \ge 2$, nonpositive tight lower bound $c \le 0$ with
$c < b$, and nonnegative $\alpha \ge 0$, the penalty threshold equivalence holds across all
coefficient vectors $\bm{a} \in \mathbb{R}^n$ having `tightLowerBound a = c` if and only if
$\alpha = \frac{2^K - 1/2}{b - c}$. -/
theorem universal_scaledIneqPenalty_tightLowerBound_equiv_iff_eq_ineqScale {n K : ℕ} (hn : 2 ≤ n)
    {b c α : ℝ} (hc0 : c ≤ 0) (hcb : c < b) (hα : 0 ≤ α) :
    (∀ a : Fin n → ℝ, tightLowerBound a = c →
      ∀ x : Fin n → ℝ, IsBinaryVec x →
        (x ∈ feasibleSet a b ↔ ∃ z < 2 ^ K, scaledIneqPenalty α a c x z ≤ 1 / 4)) ↔
      α = ineqScale b c K := by
  constructor
  · intro H
    rw [← continuum_scaledPenalty_equiv_iff_eq_ineqScale hcb hα K]
    intro y hcy
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by
      have hval : (i₀ : ℕ) = (i₁ : ℕ) := congrArg Fin.val h
      simp [i₀, i₁] at hval
    let a : Fin n → ℝ := fun i ↦ if i = i₀ then c else if i = i₁ then y - c else 0
    let x : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else if i = i₁ then 1 else 0
    have hx : IsBinaryVec x :=
      (isBinaryVec_iff _).mpr fun i ↦ by dsimp [x]; split_ifs <;> simp
    have ha0 : a i₀ = c := by simp [a]
    have ha_nonneg : ∀ i : Fin n, i ≠ i₀ → 0 ≤ a i := by
      intro i hi0
      have hai : a i = if i = i₁ then y - c else 0 := by simp [a, hi0]
      rw [hai]
      split_ifs <;> linarith
    have htlb_a : tightLowerBound a = c := by
      rw [tightLowerBound_def, Finset.sum_eq_single i₀]
      · simp only [ha0]
        rcases lt_or_eq_of_le hc0 with hlt | rfl
        · simp [hlt]
        · simp
      · intro i _ hi0
        simp [not_lt_of_ge (ha_nonneg i hi0)]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
    have hlin_x : a ⬝ᵥ x = y := by
      rw [dotProduct, Finset.sum_eq_add i₀ i₁ h01]
      · dsimp [a, x]
        split_ifs with h1
        · exact False.elim (h01 h1.symm)
        · ring
      · rintro i _ ⟨hi₀, hi₁⟩
        dsimp [a, x]
        split_ifs <;> first | contradiction | ring
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₁))
    have Hx := H a htlb_a x hx
    rw [mem_feasibleSet_iff, and_iff_right hx, hlin_x] at Hx
    rw [Hx]
    simp_rw [scaledIneqPenalty_def, hlin_x]
  · intro hα_eq a htlb x hx
    exact scaledIneqPenalty_equiv_of_eq_ineqScale a b c α hcb
      (fun w hw ↦ htlb ▸ tightLowerBound_le_dotProduct a hw) hα_eq hx

/-- Repaired universal binary-vector uniqueness across all coefficient vectors $\bm{a} \in
\mathbb{R}^n$ bounded below by $c$ on $\{0, 1\}^n$ (for $n \ge 2$, $c \le 0$, $c < b$, and
$\alpha \ge 0$). -/
theorem universal_scaledIneqPenalty_equiv_iff_eq_ineqScale {n K : ℕ} (hn : 2 ≤ n)
    {b c α : ℝ} (hc0 : c ≤ 0) (hcb : c < b) (hα : 0 ≤ α) :
    (∀ a : Fin n → ℝ, (∀ y : Fin n → ℝ, IsBinaryVec y → c ≤ a ⬝ᵥ y) →
      ∀ x : Fin n → ℝ, IsBinaryVec x →
        (x ∈ feasibleSet a b ↔ ∃ z < 2 ^ K, scaledIneqPenalty α a c x z ≤ 1 / 4)) ↔
      α = ineqScale b c K := by
  constructor
  · intro H
    exact (universal_scaledIneqPenalty_tightLowerBound_equiv_iff_eq_ineqScale hn hc0 hcb hα).mp
      fun a htlb x hx ↦ H a (fun y hy ↦ htlb ▸ tightLowerBound_le_dotProduct a hy) x hx
  · intro hα_eq a hc x hx
    exact scaledIneqPenalty_equiv_of_eq_ineqScale a b c α hcb hc hα_eq hx

/-! ### 3. Minimum penalty of an infeasible binary vector -/

/-- At the all-ones slack vector $\bm{z} = (1, \dots, 1) \in \{0, 1\}^K$, the approximate
inequality penalty evaluates to
$\frac{1}{4} + \alpha_K \varepsilon + (\alpha_K \varepsilon)^2$ where
$\varepsilon = \bm{a}^\intercal \bm{x} - b$. -/
theorem ineqPenalty_ones_eq {n : Type*} [Fintype n] {K : ℕ}
    (a : n → ℝ) (b c : ℝ) (hcb : c < b) (x : n → ℝ) :
    ineqPenalty a b c x (1 : Fin K → ℝ) =
      1 / 4 + ineqScale b c K * (a ⬝ᵥ x - b) +
        (ineqScale b c K * (a ⬝ᵥ x - b)) ^ 2 := by
  rw [ineqPenalty_def, binaryAncillaVal_one]
  have hsplit : ineqScale b c K * (a ⬝ᵥ x - c) =
      ineqScale b c K * (b - c) + ineqScale b c K * (a ⬝ᵥ x - b) := by ring
  rw [hsplit, ineqScale_mul_sub hcb K]
  ring

/-- For any infeasible binary vector $\bm{x} \in \{0, 1\}^n \setminus F$ and any binary slack
vector $\bm{z} \in \{0, 1\}^K$, the approximate inequality penalty satisfies
$\frac{1}{4} + \alpha_K \varepsilon + (\alpha_K \varepsilon)^2 \le P(\bm{x}, \bm{z})$ where
$\varepsilon = \bm{a}^\intercal \bm{x} - b$. -/
theorem le_ineqPenalty_of_not_mem_feasibleSet {n : Type*} [Fintype n] {K : ℕ}
    (a : n → ℝ) (b c : ℝ) (hcb : c < b)
    {x : n → ℝ} (hx : IsBinaryVec x) (hnot : x ∉ feasibleSet a b)
    {z : Fin K → ℝ} (hz : IsBinaryVec z) :
    1 / 4 + ineqScale b c K * (a ⬝ᵥ x - b) +
        (ineqScale b c K * (a ⬝ᵥ x - b)) ^ 2 ≤ ineqPenalty a b c x z := by
  rw [← ineqPenalty_ones_eq (K := K) a b c hcb x, ineqPenalty_def, ineqPenalty_def,
    binaryAncillaVal_one]
  have hgt : b < a ⬝ᵥ x := by
    rw [mem_feasibleSet_iff, and_iff_right hx, not_le] at hnot
    exact hnot
  have hα_pos : 0 < ineqScale b c K := ineqScale_pos hcb K
  have hmul : (2 : ℝ) ^ K - 1 / 2 < ineqScale b c K * (a ⬝ᵥ x - c) := by
    rw [← ineqScale_mul_sub hcb K]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hgt c) hα_pos
  have hz_le : binaryAncillaVal z ≤ (2 : ℝ) ^ K - 1 := binaryAncillaVal_le fun i ↦ hz.le_one i
  nlinarith

/-- For any infeasible binary vector $\bm{x} \in \{0, 1\}^n \setminus F$, the minimum of
$P(\bm{x}, \bm{z})$ over all binary slack vectors $\bm{z} \in \{0, 1\}^K$ equals
$\frac{1}{4} + \alpha_K \varepsilon + (\alpha_K \varepsilon)^2$ where
$\varepsilon = \bm{a}^\intercal \bm{x} - b$. -/
theorem csInf_ineqPenalty_eq_of_not_mem_feasibleSet {n : Type*} [Fintype n] {K : ℕ}
    (a : n → ℝ) (b c : ℝ) (hcb : c < b)
    {x : n → ℝ} (hx : IsBinaryVec x) (hnot : x ∉ feasibleSet a b) :
    sInf ((fun z : Fin K → ℝ ↦ ineqPenalty a b c x z) '' {z | IsBinaryVec z}) =
      1 / 4 + ineqScale b c K * (a ⬝ᵥ x - b) +
        (ineqScale b c K * (a ⬝ᵥ x - b)) ^ 2 :=
  IsLeast.csInf_eq ⟨⟨1, isBinaryVec_one, ineqPenalty_ones_eq a b c hcb x⟩,
    by rintro _ ⟨z, hz, rfl⟩; exact le_ineqPenalty_of_not_mem_feasibleSet a b c hcb hx hnot hz⟩

end Papers.arxiv_2212_01625

end
