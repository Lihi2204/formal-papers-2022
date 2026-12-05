module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "New
   fixed point theorems for (\phi, F)-contraction on rectangular b-metric spaces",
   arXiv:2201.05689 (v1), https://arxiv.org/abs/2201.05689. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2201_05689.ContractionExamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Statement Discrepancies, Counterexamples, and Repairs for `arXiv:2201.05689v1`

This module formalizes compiling counterexamples on genuine $b$-rectangular metric spaces and sharp
repaired statements for five statement discrepancies in Mohamed Rossafi and Abdelkarim Kari, *New
fixed point theorems for $(\phi, F)$-contraction on rectangular $b$-metric spaces*
(`arXiv:2201.05689v1`), under standard Lean axioms:

1. **Lemma 2.3(a)**: without eventual distinctness $x_n \ne y_n$, the lower asymptotic distortion
   bound $\frac{1}{s} d(x, y) \le \liminf_{n \to \infty} d(x_n, y_n)$ fails on Branciari's complete
   $1$-rectangular metric space (`RectangularBMetric.BranciariPt`) for every $s \ge 1$.
2. **Lemma 2.4**: without injectivity of $(x_n)$, `nonCauchyRepeatSeq` on the star $1$-rectangular
   metric space (`RectangularBMetric.StarPt`) has $d(x_n, x_{n+1}) \to 0$ and
   $d(x_n, x_{n+2}) \to 0$ and is non-Cauchy, yet at least one of the four cross-step distances
   vanishes at every index pair.
3. **Theorem 3.5 at $s = 1$**: Definition 3.1 assumes $s > 1$, whereas Theorem 3.5 states $s \ge 1$.
   At $s = 1$, `erratum_theorem35_one_counterexample` constructs a complete metric ($1$-rectangular)
   space `Option ℕ` (`{0} ∪ {2^{-n}}`), $F = \ln \in \Im$, $\phi(t) = \min(t, \frac{1}{2}\ln 2)
   \in \Phi$, and a fixed-point-free map $T$ satisfying `IsBRecImContractionWith 1`.
4. **Section 4 proof claim**: on $C([a, b], \mathbb{R})$, $d_s(x, y) = \Vert x - y \Vert_\infty^s$
   ($s > 1$) fails the $b$-rectangular inequality with constant $s$ itself; its sharp constant is
   $3^{s - 1}$.
5. **Examples 3.4 and 3.10**: `hybridDist34 b` fails the $b$-rectangular inequality for every
   $s < 141/41 \approx 3.439$ (in particular $s = 3$); taking $s = 7/2$ makes
   `(HybridSet34 b, hybridDist34 b)` a complete $b$-rectangular metric space while preserving the
   $(\phi, F)$-contraction bounds of both Example 3.4 and Example 3.10.

## Main declarations

- `Papers.arxiv_2201_05689.erratum_lemma23a_counterexample`,
  `Papers.arxiv_2201_05689.lemma23a_repaired`.
- `Papers.arxiv_2201_05689.nonCauchyRepeatSeq`,
  `Papers.arxiv_2201_05689.erratum_lemma24_counterexample`,
  `Papers.arxiv_2201_05689.lemma24_repaired`.
- `Papers.arxiv_2201_05689.thm35CounterDist`, `Papers.arxiv_2201_05689.thm35CounterMap`,
  `Papers.arxiv_2201_05689.erratum_theorem35_one_counterexample`.
- `Papers.arxiv_2201_05689.not_isRectangularBMetric_supDist_rpow_self`,
  `Papers.arxiv_2201_05689.supDist_rpow_isRectangularBMetric_and_isComplete`.
- `Papers.arxiv_2201_05689.not_isRectangularBMetric_lt_hybridDist34`,
  `Papers.arxiv_2201_05689.not_isRectangularBMetric_three_example34Dist`,
  `Papers.arxiv_2201_05689.not_isRectangularBMetric_three_example310Dist`,
  `Papers.arxiv_2201_05689.example34_and_example310_repaired`.

## Source correspondence

- `main.tex` (`arXiv:2201.05689v1`):
  - Lemma 2.3(a) (`lines 126–129`): `Papers.arxiv_2201_05689.erratum_lemma23a_counterexample`,
    `Papers.arxiv_2201_05689.lemma23a_repaired`.
  - Lemma 2.4 (`lines 137–147`): `Papers.arxiv_2201_05689.erratum_lemma24_counterexample`,
    `Papers.arxiv_2201_05689.lemma24_repaired`.
  - Theorem 3.5 (`lines 639–643`): `Papers.arxiv_2201_05689.erratum_theorem35_one_counterexample`.
  - Examples 3.4 and 3.10 (`lines 548–571`, `917–940`):
    `Papers.arxiv_2201_05689.not_isRectangularBMetric_three_example34Dist`,
    `Papers.arxiv_2201_05689.not_isRectangularBMetric_three_example310Dist`,
    `Papers.arxiv_2201_05689.example34_and_example310_repaired`.
  - Section 4 (`line 1015`): `Papers.arxiv_2201_05689.not_isRectangularBMetric_supDist_rpow_self`,
    `Papers.arxiv_2201_05689.supDist_rpow_isRectangularBMetric_and_isComplete`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2201_05689

open BMetric Filter FixedPoint Function RectangularBMetric Set
open scoped Topology

/-! ### Lemma 2.3(a): Missing Eventual Distinctness $x_n \ne y_n$ -/

section Lemma23a

/-- Counterexample to literal Lemma 2.3(a) for every constant $s \ge 1$: on Branciari's complete
$1$-rectangular metric space (`BranciariPt`, `branciariDist`), the sequences
$x_n = y_n = \mathrm{inr}\,n$ avoid and converge simultaneously to the distinct points
$l_x = \mathrm{inl}\,\mathrm{false}$ and $l_y = \mathrm{inl}\,\mathrm{true}$, yet
$\liminf_{n \to \infty} d(x_n, y_n) = 0 < \frac{1}{s} d(l_x, l_y)$. -/
theorem erratum_lemma23a_counterexample {s : ℝ} (hs : 1 ≤ s) :
    ∃ (x y : ℕ → BranciariPt) (lx ly : BranciariPt),
      IsRectangularBMetric s branciariDist ∧ BMetric.IsComplete branciariDist ∧
      BMetric.ConvergesTo branciariDist x lx ∧ BMetric.ConvergesTo branciariDist y ly ∧
      lx ≠ ly ∧ (∀ n, x n ≠ lx) ∧ (∀ n, y n ≠ ly) ∧
      ¬ (branciariDist lx ly / s ≤ liminf (fun n ↦ branciariDist (x n) (y n)) atTop) := by
  refine ⟨fun n ↦ .inr n, fun n ↦ .inr n, .inl false, .inl true,
    isRectangularBMetric_one_branciariDist.mono_const hs, isComplete_branciariDist,
    convergesTo_branciariDist_false, convergesTo_branciariDist_true,
    by decide, fun _ ↦ Sum.inr_ne_inl, fun _ ↦ Sum.inr_ne_inl, ?_⟩
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hzero : (fun n : ℕ ↦ branciariDist (.inr n) (.inr n)) = fun _ ↦ (0 : ℝ) := by
    ext n
    exact isRectangularBMetric_one_branciariDist.self (.inr n)
  rw [hzero, liminf_const]
  have hdist : branciariDist (.inl false) (.inl true) = 1 := by simp [branciariDist_apply]
  rw [hdist]
  exact not_le_of_gt (div_pos one_pos hs_pos)

/-- Sharp repaired Lemma 2.3(a): adding `∀ᶠ n in atTop, x n ≠ y n` restores both the two-sided
asymptotic distortion chain and boundedness of $d(x_n, y_n)$. -/
theorem lemma23a_repaired {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x y : ℕ → X} {lx ly : X}
    (hx : BMetric.ConvergesTo d x lx) (hy : BMetric.ConvergesTo d y ly)
    (hxy : lx ≠ ly) (hx_ne : ∀ n, x n ≠ lx) (hy_ne : ∀ n, y n ≠ ly)
    (hne : ∀ᶠ n in atTop, x n ≠ y n) :
    d lx ly / s ≤ liminf (fun n ↦ d (x n) (y n)) atTop ∧
      liminf (fun n ↦ d (x n) (y n)) atTop ≤ limsup (fun n ↦ d (x n) (y n)) atTop ∧
      limsup (fun n ↦ d (x n) (y n)) atTop ≤ s * d lx ly :=
  hd.dist_div_le_liminf_le_limsup_le_mul_of_ne hx hy hxy hx_ne hy_ne hne

end Lemma23a

/-! ### Lemma 2.4: Missing Injectivity of $(x_n)$ -/

section Lemma24

/-- Stuttered star-ray sequence $x_{3k} = x_{3k+1} = \mathrm{none}$,
$x_{3k+2} = \mathrm{some}(\mathrm{false}, k)$ in `StarPt`. -/
def nonCauchyRepeatSeq (n : ℕ) : StarPt :=
  if n % 3 = 2 then some (false, n / 3) else none

/-- Definitional unfolding of `nonCauchyRepeatSeq`. -/
lemma nonCauchyRepeatSeq_def (n : ℕ) :
    nonCauchyRepeatSeq n = if n % 3 = 2 then some (false, n / 3) else none := rfl

@[simp, grind =]
lemma nonCauchyRepeatSeq_apply (n : ℕ) :
    nonCauchyRepeatSeq n = if n % 3 = 2 then some (false, n / 3) else none := rfl

private lemma nonCauchyRepeatSeq_or_succ_eq_none (p : ℕ) :
    nonCauchyRepeatSeq p = none ∨ nonCauchyRepeatSeq (p + 1) = none := by
  by_cases hp : p % 3 = 2
  · right
    have hsucc : (p + 1) % 3 ≠ 2 := by omega
    simp [nonCauchyRepeatSeq_apply, hsucc]
  · left
    simp [nonCauchyRepeatSeq_apply, hp]

private lemma starDist_nonCauchyRepeatSeq_le (n k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    starDist (nonCauchyRepeatSeq n) (nonCauchyRepeatSeq (n + k)) ≤
      1 / (((n / 3 : ℕ) : ℝ) + 2) := by
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · by_cases h0 : n % 3 = 0
    · have h1 : (n + 1) % 3 ≠ 2 := by omega
      simp only [nonCauchyRepeatSeq_apply, h0, ↓reduceIte, h1, starDist_apply]
      positivity
    · by_cases h1 : n % 3 = 1
      · have h2 : (n + 1) % 3 = 2 := by omega
        have hdiv : (n + 1) / 3 = n / 3 := by omega
        simp [nonCauchyRepeatSeq_apply, h1, h2, hdiv]
      · have h2 : n % 3 = 2 := by omega
        have h3 : (n + 1) % 3 ≠ 2 := by omega
        simp [nonCauchyRepeatSeq_apply, h2, h3]
  · by_cases h0 : n % 3 = 0
    · have h2 : (n + 2) % 3 = 2 := by omega
      have hdiv : (n + 2) / 3 = n / 3 := by omega
      simp [nonCauchyRepeatSeq_apply, h0, h2, hdiv]
    · by_cases h1 : n % 3 = 1
      · have h3 : (n + 2) % 3 ≠ 2 := by omega
        simp only [nonCauchyRepeatSeq_apply, h1, ↓reduceIte, h3, starDist_apply]
        positivity
      · have h2 : n % 3 = 2 := by omega
        have h4 : (n + 2) % 3 ≠ 2 := by omega
        simp [nonCauchyRepeatSeq_apply, h2, h4]

private lemma tendsto_nonCauchyRepeatSeq_step (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    Tendsto (fun n ↦ starDist (nonCauchyRepeatSeq n) (nonCauchyRepeatSeq (n + k)))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ isRectangularBMetric_one_starDist.nonneg _ _)
    (fun n ↦ starDist_nonCauchyRepeatSeq_le n k hk hk2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨3 * M, fun n hn ↦ ?_⟩
  have hMn : M ≤ n / 3 := by omega
  have hpos : (0 : ℝ) < ((n / 3 : ℕ) : ℝ) + 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hpos), div_lt_iff₀ hpos]
  have hMn_r : (M : ℝ) ≤ (n / 3 : ℕ) := by exact_mod_cast hMn
  have hmul := (div_lt_iff₀ hε).mp (by linarith : 1 / ε < ((n / 3 : ℕ) : ℝ) + 2)
  linarith

/-- One-step distances along `nonCauchyRepeatSeq` converge to `0`. -/
theorem tendsto_succ_nonCauchyRepeatSeq :
    Tendsto (fun n ↦ starDist (nonCauchyRepeatSeq n) (nonCauchyRepeatSeq (n + 1)))
      atTop (nhds 0) :=
  tendsto_nonCauchyRepeatSeq_step 1 le_rfl (by omega)

/-- Two-step distances along `nonCauchyRepeatSeq` converge to `0`. -/
theorem tendsto_add_two_nonCauchyRepeatSeq :
    Tendsto (fun n ↦ starDist (nonCauchyRepeatSeq n) (nonCauchyRepeatSeq (n + 2)))
      atTop (nhds 0) :=
  tendsto_nonCauchyRepeatSeq_step 2 (by omega) le_rfl

/-- `nonCauchyRepeatSeq` is not Cauchy in `(StarPt, starDist)`. -/
theorem not_isCauchySeq_nonCauchyRepeatSeq :
    ¬ BMetric.IsCauchySeq starDist nonCauchyRepeatSeq := by
  rw [BMetric.isCauchySeq_iff]
  intro hc
  obtain ⟨N, hN⟩ := hc 1 zero_lt_one
  let p := 3 * N + 2
  let q := 3 * (N + 1) + 2
  have hp_ge : N ≤ p := by omega
  have hq_ge : N ≤ q := by omega
  have hlt := hN p hp_ge q hq_ge
  have hp_mod : p % 3 = 2 := by omega
  have hq_mod : q % 3 = 2 := by omega
  have hp_div : p / 3 = N := by omega
  have hq_div : q / 3 = N + 1 := by omega
  have hne : (false, N) ≠ (false, N + 1) := by simp
  simp [nonCauchyRepeatSeq_apply, hp_mod, hq_mod, hp_div, hq_div, hne] at hlt

/-- For every pair of indices `(m, n)`, at least one of the four cross-step distances along
`nonCauchyRepeatSeq` equals `0`. -/
theorem starDist_nonCauchyRepeatSeq_min_zero (m n : ℕ) :
    starDist (nonCauchyRepeatSeq m) (nonCauchyRepeatSeq n) = 0 ∨
      starDist (nonCauchyRepeatSeq n) (nonCauchyRepeatSeq (m + 1)) = 0 ∨
      starDist (nonCauchyRepeatSeq m) (nonCauchyRepeatSeq (n + 1)) = 0 ∨
      starDist (nonCauchyRepeatSeq (m + 1)) (nonCauchyRepeatSeq (n + 1)) = 0 := by
  rcases nonCauchyRepeatSeq_or_succ_eq_none m with hm | hm <;>
    rcases nonCauchyRepeatSeq_or_succ_eq_none n with hn | hn
  · exact Or.inl (by simp only [hm, hn, starDist_apply])
  · exact Or.inr (Or.inr (Or.inl (by simp only [hm, hn, starDist_apply])))
  · exact Or.inr (Or.inl (by simp only [hm, hn, starDist_apply]))
  · exact Or.inr (Or.inr (Or.inr (by simp only [hm, hn, starDist_apply])))

private lemma starDist_bounded_ge (f : ℕ → StarPt) (g : ℕ → StarPt) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ starDist (f k) (g k)) :=
  ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ isRectangularBMetric_one_starDist.nonneg (f k) (g k)⟩⟩

private lemma frequently_or_four {P₁ P₂ P₃ P₄ : ℕ → Prop}
    (h : ∀ k, P₁ k ∨ P₂ k ∨ P₃ k ∨ P₄ k) :
    (∃ᶠ k in atTop, P₁ k) ∨ (∃ᶠ k in atTop, P₂ k) ∨
      (∃ᶠ k in atTop, P₃ k) ∨ (∃ᶠ k in atTop, P₄ k) := by
  by_contra hnot
  simp only [not_or, not_frequently, eventually_atTop] at hnot
  rcases hnot with ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩, ⟨N₃, h₃⟩, ⟨N₄, h₄⟩⟩
  let N := max (max N₁ N₂) (max N₃ N₄)
  rcases h N with hN | hN | hN | hN
  · exact h₁ N ((le_max_left _ _).trans (le_max_left _ _)) hN
  · exact h₂ N ((le_max_right _ _).trans (le_max_left _ _)) hN
  · exact h₃ N ((le_max_left _ _).trans (le_max_right _ _)) hN
  · exact h₄ N ((le_max_right _ _).trans (le_max_right _ _)) hN

private lemma liminf_starDist_nonCauchyRepeatSeq_le_zero {f g : ℕ → ℕ}
    (hf : ∃ᶠ k in atTop, starDist (nonCauchyRepeatSeq (f k)) (nonCauchyRepeatSeq (g k)) = 0) :
    liminf (fun k ↦ starDist (nonCauchyRepeatSeq (f k)) (nonCauchyRepeatSeq (g k))) atTop ≤ 0 :=
  liminf_le_of_frequently_le (hf.mono fun _ hk ↦ hk.le)
    (starDist_bounded_ge (fun k ↦ nonCauchyRepeatSeq (f k)) (fun k ↦ nonCauchyRepeatSeq (g k)))

/-- Counterexample to literal Lemma 2.4 without injectivity for every $s \ge 1$:
`nonCauchyRepeatSeq` in `(StarPt, starDist)` satisfies $d(x_n, x_{n+1}) \to 0$ and
$d(x_n, x_{n+2}) \to 0$ and is not Cauchy, yet for every $\varepsilon > 0$ and every pair of
index sequences $m, n : \mathbb{N} \to \mathbb{N}$, at least one of the four cross-step distances
has $\liminf \le 0 < \varepsilon / s \le \varepsilon$. -/
theorem erratum_lemma24_counterexample {s : ℝ} (hs : 1 ≤ s) :
    ∃ x : ℕ → StarPt,
      IsRectangularBMetric s starDist ∧
      Tendsto (fun n ↦ starDist (x n) (x (n + 1))) atTop (nhds 0) ∧
      Tendsto (fun n ↦ starDist (x n) (x (n + 2))) atTop (nhds 0) ∧
      ¬ BMetric.IsCauchySeq starDist x ∧
      ∀ (ε : ℝ) (_ : 0 < ε) (m n : ℕ → ℕ),
        ¬ (ε ≤ liminf (fun k ↦ starDist (x (m k)) (x (n k))) atTop ∧
           ε ≤ liminf (fun k ↦ starDist (x (n k)) (x (m k + 1))) atTop ∧
           ε ≤ liminf (fun k ↦ starDist (x (m k)) (x (n k + 1))) atTop ∧
           ε / s ≤ liminf (fun k ↦ starDist (x (m k + 1)) (x (n k + 1))) atTop) := by
  refine ⟨nonCauchyRepeatSeq, isRectangularBMetric_one_starDist.mono_const hs,
    tendsto_succ_nonCauchyRepeatSeq, tendsto_add_two_nonCauchyRepeatSeq,
    not_isCauchySeq_nonCauchyRepeatSeq, fun ε hε m n ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  rcases frequently_or_four (fun k ↦ starDist_nonCauchyRepeatSeq_min_zero (m k) (n k)) with
    hf | hf | hf | hf
  · linarith [liminf_starDist_nonCauchyRepeatSeq_le_zero hf]
  · linarith [liminf_starDist_nonCauchyRepeatSeq_le_zero hf]
  · linarith [liminf_starDist_nonCauchyRepeatSeq_le_zero hf]
  · linarith [liminf_starDist_nonCauchyRepeatSeq_le_zero hf, div_pos hε hs_pos]

/-- Sharp repaired Lemma 2.4: adding `Function.Injective x` yields the full subsequence extraction
and cross-step asymptotic bounds. -/
theorem lemma24_repaired {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X} (hinj : Function.Injective x)
    (h1 : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0))
    (h2 : Tendsto (fun n ↦ d (x n) (x (n + 2))) atTop (nhds 0))
    (hnc : ¬ BMetric.IsCauchySeq d x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ,
      (∀ k, k + 1 ≤ m k ∧ m k < n k) ∧
      (ε ≤ liminf (fun k ↦ d (x (m k)) (x (n k))) atTop ∧
        liminf (fun k ↦ d (x (m k)) (x (n k))) atTop ≤
          limsup (fun k ↦ d (x (m k)) (x (n k))) atTop ∧
        limsup (fun k ↦ d (x (m k)) (x (n k))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (x (n k)) (x (m k + 1))) atTop ∧
        liminf (fun k ↦ d (x (n k)) (x (m k + 1))) atTop ≤
          limsup (fun k ↦ d (x (n k)) (x (m k + 1))) atTop ∧
        limsup (fun k ↦ d (x (n k)) (x (m k + 1))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (x (m k)) (x (n k + 1))) atTop ∧
        liminf (fun k ↦ d (x (m k)) (x (n k + 1))) atTop ≤
          limsup (fun k ↦ d (x (m k)) (x (n k + 1))) atTop ∧
        limsup (fun k ↦ d (x (m k)) (x (n k + 1))) atTop ≤ s * ε) ∧
      (ε / s ≤ liminf (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop ∧
        liminf (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop ≤
          limsup (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop ∧
        limsup (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop ≤ s ^ 2 * ε) := by
  obtain ⟨ε, hε, m, n, hidx, _, _, _, _, _, _, _, _, hA, hB, hC, hD⟩ :=
    hd.exists_nonCauchy_subseq hinj h1 h2 hnc
  exact ⟨ε, hε, m, n, hidx, hA, hB, hC, hD⟩

end Lemma24

/-! ### Theorem 3.5 at $s = 1$: Sharpness of Standing Parameter $s > 1$ -/

section Theorem35AtOne

/-- Embedding `Option ℕ → ℝ` realizing $\{0\} \cup \{2^{-n} \mid n \in \mathbb{N}\}$:
`none ↦ 0` and `some n ↦ (1/2)^n`. -/
noncomputable def thm35CounterEmbed : Option ℕ → ℝ
  | none => 0
  | some n => (1 / 2 : ℝ) ^ n

/-- Definitional unfolding of `thm35CounterEmbed`. -/
lemma thm35CounterEmbed_def (x : Option ℕ) :
    thm35CounterEmbed x = Option.elim x 0 (fun n ↦ (1 / 2 : ℝ) ^ n) := by
  cases x <;> rfl

@[simp, grind =]
lemma thm35CounterEmbed_none : thm35CounterEmbed none = 0 := rfl

@[simp, grind =]
lemma thm35CounterEmbed_some (n : ℕ) : thm35CounterEmbed (some n) = (1 / 2 : ℝ) ^ n := rfl

private lemma thm35CounterEmbed_injective : Function.Injective thm35CounterEmbed := by
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some n =>
      simp only [thm35CounterEmbed_none, thm35CounterEmbed_some] at hxy
      linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  | some m =>
    cases y with
    | none =>
      simp only [thm35CounterEmbed_none, thm35CounterEmbed_some] at hxy
      linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
    | some n =>
      simp only [thm35CounterEmbed_some] at hxy
      exact congr_arg Option.some
        ((pow_right_strictAnti₀ (by norm_num) (by norm_num)).injective hxy)

/-- Induced Euclidean distance $d(x, y) = |\mathrm{embed}(x) - \mathrm{embed}(y)|$ on `Option ℕ`. -/
noncomputable def thm35CounterDist (x y : Option ℕ) : ℝ :=
  |thm35CounterEmbed x - thm35CounterEmbed y|

/-- Definitional unfolding of `thm35CounterDist`. -/
lemma thm35CounterDist_def (x y : Option ℕ) :
    thm35CounterDist x y = |thm35CounterEmbed x - thm35CounterEmbed y| := rfl

@[simp, grind =]
lemma thm35CounterDist_apply (x y : Option ℕ) :
    thm35CounterDist x y = |thm35CounterEmbed x - thm35CounterEmbed y| := rfl

/-- `(Option ℕ, thm35CounterDist)` is a $1$-rectangular metric space. -/
theorem isRectangularBMetric_one_thm35CounterDist :
    IsRectangularBMetric 1 thm35CounterDist := by
  rw [isRectangularBMetric_iff]
  refine ⟨le_rfl, fun _ _ ↦ abs_nonneg _, fun x y ↦ ?_, fun x y ↦ abs_sub_comm _ _,
    fun x y u v _ _ _ _ _ ↦ ?_⟩
  · simp only [thm35CounterDist_apply, abs_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ thm35CounterEmbed_injective h, fun h ↦ h ▸ rfl⟩
  · simp only [thm35CounterDist_apply, one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add_left (abs_sub_le _ _ _) _)

/-- `(Option ℕ, thm35CounterDist)` is complete. -/
theorem isComplete_thm35CounterDist : BMetric.IsComplete thm35CounterDist := by
  rw [BMetric.isComplete_iff]
  intro z hz
  have hcauchy : CauchySeq (fun k ↦ thm35CounterEmbed (z k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := BMetric.isCauchySeq_iff.mp hz ε hε
    exact ⟨N, fun m hm n hn ↦ by
      simpa only [Real.dist_eq, thm35CounterDist_apply] using hN m hm n hn⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_nn : 0 ≤ L := ge_of_tendsto' hL fun k ↦ by
    cases z k <;> simp [pow_nonneg]
  rcases eq_or_lt_of_le hL_nn with h0 | hpos
  · refine ⟨none, ?_⟩
    rw [← h0] at hL
    rw [BMetric.convergesTo_iff]
    exact (tendsto_iff_dist_tendsto_zero.mp hL).congr fun k ↦ by
      simp [thm35CounterDist_apply]
  · have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < L / 2 :=
      (hpow0.eventually (gt_mem_nhds (half_pos hpos))).exists
    have hev : ∀ᶠ k in atTop, L / 2 < thm35CounterEmbed (z k) :=
      hL.eventually (Ioi_mem_nhds (half_lt_self hpos))
    let S : Set ℝ := ((Finset.range m).image (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) : Set ℝ)
    have hmem_ev : ∀ᶠ k in atTop, thm35CounterEmbed (z k) ∈ S := by
      filter_upwards [hev] with k hk
      cases hzk : z k with
      | none =>
        rw [hzk, thm35CounterEmbed_none] at hk
        linarith
      | some n =>
        rw [hzk, thm35CounterEmbed_some] at hk
        rw [thm35CounterEmbed_some]
        have hnm : n < m := by
          by_contra! hge
          have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
          linarith
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnm, rfl⟩)
    have hL_mem : L ∈ S := (Finset.finite_toSet _).isClosed.mem_of_tendsto hL hmem_ev
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hL_mem)
    refine ⟨some n, ?_⟩
    rw [BMetric.convergesTo_iff]
    exact (tendsto_iff_dist_tendsto_zero.mp hL).congr fun k ↦ by
      simp [Real.dist_eq, thm35CounterDist_apply]

/-- Fixed-point-free self-map on `Option ℕ`: `none ↦ some 1` and `some n ↦ some (n + 1)`. -/
def thm35CounterMap : Option ℕ → Option ℕ
  | none => some 1
  | some n => some (n + 1)

/-- Definitional unfolding of `thm35CounterMap`. -/
lemma thm35CounterMap_def (x : Option ℕ) :
    thm35CounterMap x = Option.elim x (some 1) (fun n ↦ some (n + 1)) := by
  cases x <;> rfl

@[simp, grind =]
lemma thm35CounterMap_none : thm35CounterMap none = some 1 := rfl

@[simp, grind =]
lemma thm35CounterMap_some (n : ℕ) : thm35CounterMap (some n) = some (n + 1) := rfl

private lemma thm35Counter_none_some_ineq {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 1 / 2 ≤ M) :
    Real.log (1 ^ 2 * thm35CounterDist (some 1) (some (n + 1))) +
        min ((1 / 2 : ℝ) ^ n) (Real.log 2 / 2) ≤ Real.log M := by
  let u : ℝ := (1 / 2 : ℝ) ^ n
  have hu_pos : 0 < u := pow_pos (by norm_num) n
  have hu_le : u ≤ 1 / 2 := by
    simpa only [u, pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn
  have hdist : thm35CounterDist (some 1) (some (n + 1)) = (1 / 2 : ℝ) * (1 - u) := by
    simp only [thm35CounterDist_apply, thm35CounterEmbed_some, pow_succ', pow_zero, mul_one, u]
    rw [abs_of_pos (by nlinarith)]
    ring
  rw [one_pow, one_mul, hdist, Real.log_mul (by norm_num) (by linarith)]
  have hlog1 : Real.log (1 - u) ≤ -u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - u)]
  have hmin : min u (Real.log 2 / 2) ≤ u := min_le_left _ _
  have hlogM : Real.log (1 / 2) ≤ Real.log M := Real.log_le_log (by norm_num) hM
  linarith

/-- Counterexample showing Theorem 3.5 fails at $s = 1$ (confirming that the standing parameter
$s > 1$ of Definition 3.1 is required): on the complete metric ($1$-rectangular) space
`(Option ℕ, thm35CounterDist)`, `thm35CounterMap` is a type-$(\Im)$ $(\phi, F)$-contraction with
$F = \ln$ and $\phi(t) = \min(t, \frac{1}{2}\ln 2)$, yet has no fixed point. -/
theorem erratum_theorem35_one_counterexample :
    IsRectangularBMetric 1 thm35CounterDist ∧
      BMetric.IsComplete thm35CounterDist ∧
      IsBRecImContractionWith 1 thm35CounterDist Real.log
        (fun t ↦ min t (Real.log 2 / 2)) thm35CounterMap ∧
      ∀ z : Option ℕ, ¬ IsFixedPt thm35CounterMap z := by
  have hφ : IsPhiControl (fun t ↦ min t (Real.log 2 / 2)) :=
    isPhiControl_of_continuousOn
      (fun t (ht : 0 < t) ↦ lt_min ht (div_pos (Real.log_pos one_lt_two) two_pos))
      (continuous_id.min continuous_const).continuousOn
  refine ⟨isRectangularBMetric_one_thm35CounterDist, isComplete_thm35CounterDist,
    ⟨⟨isPiriKumamFunction_real_log, hφ⟩, fun x y hpos ↦ ?_⟩, fun z hz ↦ ?_⟩
  · cases x with
    | none =>
      cases y with
      | none =>
        rw [isRectangularBMetric_one_thm35CounterDist.self] at hpos
        exact absurd hpos (lt_irrefl _)
      | some n =>
        have hn : 1 ≤ n := by
          rcases Nat.eq_zero_or_pos n with rfl | hgt
          · simp [thm35CounterDist_apply] at hpos
          · exact hgt
        have hM : 1 / 2 ≤ brecImMax thm35CounterDist thm35CounterMap none (some n) := by
          have hd : thm35CounterDist none (thm35CounterMap none) = 1 / 2 := by
            norm_num [thm35CounterDist_apply]
          linarith [le_brecImMax_left_apply thm35CounterDist thm35CounterMap none (some n)]
        have hdxy : thm35CounterDist none (some n) = (1 / 2 : ℝ) ^ n := by
          simp only [thm35CounterDist_apply, thm35CounterEmbed_none, thm35CounterEmbed_some,
            zero_sub, abs_neg]
          exact abs_of_pos (pow_pos (by norm_num) n)
        simpa only [thm35CounterMap_none, thm35CounterMap_some, hdxy] using
          thm35Counter_none_some_ineq hn hM
    | some m =>
      cases y with
      | none =>
        have hm : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hgt
          · simp [thm35CounterDist_apply] at hpos
          · exact hgt
        have hM : 1 / 2 ≤ brecImMax thm35CounterDist thm35CounterMap (some m) none := by
          have hd : thm35CounterDist none (thm35CounterMap none) = 1 / 2 := by
            norm_num [thm35CounterDist_apply]
          linarith [le_brecImMax_right_apply thm35CounterDist thm35CounterMap (some m) none]
        have hdxy : thm35CounterDist (some m) none = (1 / 2 : ℝ) ^ m := by
          simp only [thm35CounterDist_apply, thm35CounterEmbed_none, thm35CounterEmbed_some,
            sub_zero]
          exact abs_of_pos (pow_pos (by norm_num) m)
        rw [thm35CounterMap_some, thm35CounterMap_none,
          isRectangularBMetric_one_thm35CounterDist.symm (some (m + 1)) (some 1), hdxy]
        exact thm35Counter_none_some_ineq hm hM
      | some n =>
        have hdist_half : thm35CounterDist (some (m + 1)) (some (n + 1)) =
            thm35CounterDist (some m) (some n) / 2 := by
          simp only [thm35CounterDist_apply, thm35CounterEmbed_some, pow_succ']
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          ring
        have hd_pos : 0 < thm35CounterDist (some m) (some n) := by
          simp only [thm35CounterMap_some, hdist_half] at hpos
          linarith
        have hM_ge : thm35CounterDist (some m) (some n) ≤
            brecImMax thm35CounterDist thm35CounterMap (some m) (some n) :=
          le_brecImMax_self _ _ _ _
        rw [thm35CounterMap_some, thm35CounterMap_some, one_pow, one_mul, hdist_half,
          Real.log_div hd_pos.ne' two_ne_zero]
        have hmin : min (thm35CounterDist (some m) (some n)) (Real.log 2 / 2) ≤ Real.log 2 / 2 :=
          min_le_right _ _
        have hlogM : Real.log (thm35CounterDist (some m) (some n)) ≤
            Real.log (brecImMax thm35CounterDist thm35CounterMap (some m) (some n)) :=
          Real.log_le_log hd_pos hM_ge
        linarith [Real.log_pos one_lt_two]
  · cases z with
    | none => simp [IsFixedPt] at hz
    | some n =>
      have heq := Option.some.inj hz.eq
      omega

end Theorem35AtOne

/-! ### Section 4 Proof Claim: $b$-Rectangular Constant for $\Vert x - y \Vert_\infty^s$ -/

section SupDistRpow

private lemma dist_const_continuousMap {a b : ℝ} (hab : a ≤ b) (c₁ c₂ : ℝ) :
    dist (ContinuousMap.const (Set.Icc a b) c₁) (ContinuousMap.const (Set.Icc a b) c₂) =
      |c₁ - c₂| := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.dist_le (abs_nonneg _)]
    intro _
    simp [Real.dist_eq]
  · simpa [Real.dist_eq] using
      ContinuousMap.dist_apply_le_dist (f := ContinuousMap.const (Set.Icc a b) c₁)
        (g := ContinuousMap.const (Set.Icc a b) c₂) ⟨a, left_mem_Icc.mpr hab⟩

/-- Counterexample to the Section 4 proof claim (`line 1015`) that $(C([a, b], \mathbb{R}), d_s)$
with $d_s(x, y) = \Vert x - y \Vert_\infty^s$ ($s > 1$) is a $b$-rectangular metric space with
constant $s$: along constant functions $0, 1, 2, 3 \in C([0, 1], \mathbb{R})$, one has
$d_s(0, 3) = 3^s > 3 s = s\bigl(d_s(0, 1) + d_s(1, 2) + d_s(2, 3)\bigr)$ for every $s > 1$. -/
theorem not_isRectangularBMetric_supDist_rpow_self {s : ℝ} (hs : 1 < s) :
    ¬ IsRectangularBMetric s
      (fun x y : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ dist x y ^ s) := by
  intro hd
  let c0 : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 0
  let c1 : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  let c2 : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 2
  let c3 : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 3
  have hc_ne : ∀ {p q : ℝ}, p ≠ q →
      ContinuousMap.const (Set.Icc (0 : ℝ) 1) p ≠ ContinuousMap.const (Set.Icc (0 : ℝ) 1) q := by
    intro p q hpq heq
    exact hpq (congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f ⟨0, by norm_num⟩) heq)
  have hquad := hd.quadrilateral (x := c0) (y := c3) (u := c1) (v := c2)
    (hc_ne (by norm_num)) (hc_ne (by norm_num)) (hc_ne (by norm_num))
    (hc_ne (by norm_num)) (hc_ne (by norm_num))
  have d03 : dist c0 c3 = 3 := by
    dsimp only [c0, c3]; rw [dist_const_continuousMap (zero_le_one' ℝ) 0 3]; norm_num
  have d01 : dist c0 c1 = 1 := by
    dsimp only [c0, c1]; rw [dist_const_continuousMap (zero_le_one' ℝ) 0 1]; norm_num
  have d12 : dist c1 c2 = 1 := by
    dsimp only [c1, c2]; rw [dist_const_continuousMap (zero_le_one' ℝ) 1 2]; norm_num
  have d23 : dist c2 c3 = 1 := by
    dsimp only [c2, c3]; rw [dist_const_continuousMap (zero_le_one' ℝ) 2 3]; norm_num
  rw [d03, d01, d12, d23, Real.one_rpow] at hquad
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  have hs_lt : s < (3 : ℝ) ^ (s - 1) := by
    have hlin : s < 1 + (s - 1) * Real.log 3 := by
      have : s - 1 < (s - 1) * Real.log 3 := lt_mul_of_one_lt_right (sub_pos.mpr hs) hlog3
      linarith
    have hexp : 1 + (s - 1) * Real.log 3 ≤ Real.exp ((s - 1) * Real.log 3) := by
      linarith [Real.add_one_le_exp ((s - 1) * Real.log 3)]
    have hrpow : Real.exp ((s - 1) * Real.log 3) = (3 : ℝ) ^ (s - 1) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
    linarith
  have h3s : (3 : ℝ) ^ s = 3 * (3 : ℝ) ^ (s - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    ring
  linarith

/-- Sharp repaired constant for $(C([a, b], \mathbb{R}), d_s)$ ($s \ge 1$): $d_s$ is a complete
$b$-rectangular metric space with constant $3^{s - 1}$. -/
theorem supDist_rpow_isRectangularBMetric_and_isComplete {a b s : ℝ} (hs : 1 ≤ s) :
    IsRectangularBMetric (3 ^ (s - 1))
        (fun x y : C(Set.Icc a b, ℝ) ↦ dist x y ^ s) ∧
      BMetric.IsComplete (fun x y : C(Set.Icc a b, ℝ) ↦ dist x y ^ s) :=
  ⟨rpow_dist_isRectangularBMetric hs, rpow_dist_isComplete hs⟩

end SupDistRpow

/-! ### Examples 3.4 and 3.10: Failure of $s = 3$ on `HybridSet34 b` -/

section HybridSpace34Erratum

/-- For every $b \ge 141/100$ and $s < 141/41$, `hybridDist34 b` fails the $b$-rectangular
inequality on `HybridSet34 b` at the distinct quadruple $x = 141/100$, $y = 0$, $u = 1$,
$v = 1/2$, where $d(x, y) = 1.9881$ and $d(x, u) + d(u, v) + d(v, y) = 0.5781$. -/
theorem not_isRectangularBMetric_lt_hybridDist34 {b s : ℝ} (hb : 141 / 100 ≤ b)
    (hs : s < 141 / 41) : ¬ IsRectangularBMetric s (hybridDist34 b) := by
  intro hd
  let px : HybridSet34 b := ⟨141 / 100, Or.inr ⟨by norm_num, hb⟩⟩
  let py : HybridSet34 b := ⟨0, Or.inl (by simp)⟩
  let pu : HybridSet34 b := ⟨1, Or.inr ⟨le_rfl, by linarith⟩⟩
  let pv : HybridSet34 b := ⟨1 / 2, Or.inl (by simp)⟩
  have hquad := hd.quadrilateral (x := px) (y := py) (u := pu) (v := pv)
    (ne_of_apply_ne Subtype.val (by norm_num [px, pu]))
    (ne_of_apply_ne Subtype.val (by norm_num [pu, py]))
    (ne_of_apply_ne Subtype.val (by norm_num [px, pv]))
    (ne_of_apply_ne Subtype.val (by norm_num [pv, py]))
    (ne_of_apply_ne Subtype.val (by norm_num [pu, pv]))
  norm_num [px, py, pu, pv, hybridDist34_apply] at hquad
  linarith

/-- Counterexample to the Example 3.4 claim (`lines 548–571`) that `(Example34Set, example34Dist)`
is a $b$-rectangular metric space with constant $s = 3$. -/
theorem not_isRectangularBMetric_three_example34Dist :
    ¬ IsRectangularBMetric 3 example34Dist :=
  not_isRectangularBMetric_lt_hybridDist34 (b := 2) (by norm_num) (by norm_num)

/-- Counterexample to the Example 3.10 claim (`lines 917–940`) that
`(Example310Set, example310Dist)` is a $b$-rectangular metric space with constant $s = 3$. -/
theorem not_isRectangularBMetric_three_example310Dist :
    ¬ IsRectangularBMetric 3 example310Dist :=
  not_isRectangularBMetric_lt_hybridDist34 (b := 5 / 2) (by norm_num) (by norm_num)

/-- Sharp repair for Examples 3.4 and 3.10: with $s = 7/2$, both spaces are complete
$b$-rectangular metric spaces and both contraction hypotheses hold. -/
theorem example34_and_example310_repaired :
    IsRectangularBMetric (7 / 2) example34Dist ∧ BMetric.IsComplete example34Dist ∧
      IsBRecPhiFContractionWith (7 / 2) example34Dist example34F (fun t ↦ 1 / (1 + t))
        example34Map ∧
      IsRectangularBMetric (7 / 2) example310Dist ∧ BMetric.IsComplete example310Dist ∧
      IsBRecImContractionWith (7 / 2) example310Dist example310F (fun t ↦ 1 / (2 + t))
        example310Map :=
  ⟨isRectangularBMetric_example34Dist, isComplete_example34Dist,
    isBRecPhiFContractionWith_example34, isRectangularBMetric_example310Dist,
    isComplete_example310Dist, isBRecImContractionWith_example310⟩

end HybridSpace34Erratum

end Papers.arxiv_2201_05689
