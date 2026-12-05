module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kyle Hammer, Kevin McGown, and Skip Moses, "Euclidean rings of $S$-integers in complex quadratic
fields", arXiv:2203.15223 (v1), https://arxiv.org/abs/2203.15223. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15223.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Coverings and $S$-Norm-Euclidean Complex Quadratic Fields

Interval-covering reductions, fractional-part criteria, quantitative prime bounds, and explicit
examples of $S$-norm-Euclidean rings of $S$-integers in complex quadratic fields
$K = \mathbb{Q}(\sqrt{-d})$, following Hammer, McGown, and Moses (`arXiv:2203.15223v1`).

## Main declarations

- `fundamentalGridPoint`, `horizontalStrip`,
  `projectedInterval`: grid points $\alpha_{i,j}^k = (i + j w) / k$, horizontal
  strips $R_j^k$, and projected open intervals $I_j^k$.
- `exists_gridPoint_dist_lt_of_mem_projectedInterval`,
  `exists_sNorm_lt_one_of_coordY_mem_projectedInterval`: single-row Euclidean
  distance and $S$-norm approximation from membership in $I_j^k$.
- `isSNormEuclidean_of_rat_unitInterval_subset_iUnion_projectedInterval`,
  `isSNormEuclidean_of_rat_unitInterval_subset_iUnion_coprime_projectedInterval`:
  interval-covering criteria for $S$-norm-Euclideanity.
- `isSNormEuclidean_of_forall_rat_exists_fract_lt`,
  `absDiscr_le_three_mul_sq_of_prime_notMem`: fractional-part criterion and its
  $D \le 3 q^2$ obstruction for omitted primes.
- `isSNormEuclidean_of_primes_lt_ceil_sqrt_absDiscr_div_three`,
  `isSNormEuclidean_of_primes_lt_natCeil_sqrt_absDiscr_div_three`,
  `isSNormEuclidean_of_absDiscr_lt_three_mul_sq`: quantitative prime bound
  $\lceil \sqrt{D} / \sqrt{3} \rceil$ via pigeonhole on fractional parts and its $D < 3 q^2$
  consequence.
- `isSNormEuclidean_empty_of_mem_list`,
  `isSNormEuclidean_two_of_mem_list`,
  `isSNormEuclidean_two_three_of_mem_list`,
  `isSNormEuclidean_two_three_five_of_mem_list`: explicit families of
  $S$-norm-Euclidean fields for $S = \emptyset, \{2\}, \{2, 3\}, \{2, 3, 5\}$.
- `isSNormEuclidean_five_two`,
  `not_isSNormEuclidean_five_empty`,
  `sixtySevenCoverIntervals`,
  `unitInterval_subset_sixtySevenCoverIntervals`,
  `isSNormEuclidean_sixtySeven_two_three`,
  `isSNormEuclidean_163_two_three_five_seven`,
  `not_isSNormEuclidean_163_empty`,
  `one_seventh_mem_sIntSubring_163_and_notMem_closure_120`,
  `sIntSubring_163_eq_closure_210`,
  `sIntSubring_163_eq_closure_omega_210`: worked examples for $d = 5, 67, 163$.

## Source correspondence

- `S_Euclidean_paper_arxiv.tex` (`arXiv:2203.15223v1`):
  - , , :
    `isSNormEuclidean_empty_of_mem_list`,
    `isSNormEuclidean_two_of_mem_list`,
    `isSNormEuclidean_two_three_of_mem_list`,
    `isSNormEuclidean_two_three_five_of_mem_list`,
    `isSNormEuclidean_of_primes_lt_ceil_sqrt_absDiscr_div_three`,
    `isSNormEuclidean_of_primes_lt_natCeil_sqrt_absDiscr_div_three`,
    `isSNormEuclidean_of_absDiscr_lt_three_mul_sq`,
    `isSNormEuclidean_five_two`,
    `not_isSNormEuclidean_five_empty`,
    `isSNormEuclidean_163_two_three_five_seven`,
    `not_isSNormEuclidean_163_empty`,
    `one_seventh_mem_sIntSubring_163_and_notMem_closure_120`,
    `sIntSubring_163_eq_closure_210`,
    `sIntSubring_163_eq_closure_omega_210`.
  - , , , :
    `fundamentalGridPoint`,
    `mem_sIntSubring_and_fundamentalDomain_iff`,
    `horizontalStrip`, `projectedInterval`,
    `mem_horizontalStrip_iff_mem_projectedInterval`,
    `exists_gridPoint_dist_lt_of_mem_projectedInterval`,
    `exists_sNorm_lt_one_of_coordY_mem_projectedInterval`,
    `isSNormEuclidean_of_rat_unitInterval_subset_iUnion_projectedInterval`,
    `isSNormEuclidean_of_rat_unitInterval_subset_iUnion_coprime_projectedInterval`,
    `sixtySevenCoverIntervals`,
    `unitInterval_subset_sixtySevenCoverIntervals`,
    `isSNormEuclidean_sixtySeven_two_three`,
    `isSNormEuclidean_of_forall_rat_exists_fract_lt`,
    `absDiscr_le_three_mul_sq_of_prime_notMem`.
  - : proofs of  and .

## Formalization Notes

- In  (displayed equation for $K = \mathbb{Q}(\sqrt{-163})$ and
  $S = \{2, 3, 5, 7\}$), the denominator $120 = 2^3 \cdot 3 \cdot 5$ omits the prime $7 \in S$:
  $1 / 7 \in \mathcal{O}_S$ does not belong to $\mathbb{Z}[(1 + \sqrt{-163}) / 2, 1 / 120]$
  (`one_seventh_mem_sIntSubring_163_and_notMem_closure_120`), whereas replacing
  $1 / 120$ by $1 / 210$ with $210 = 2 \cdot 3 \cdot 5 \cdot 7$ yields exact equality
  (`sIntSubring_163_eq_closure_210`,
  `sIntSubring_163_eq_closure_omega_210`).
- In  (`\lceil x \rceil` prose definition), $\lceil x \rceil$ is described in
  words as "the smallest integer greater than $x$", whereas standard notation and the proof of
   use the least integer $\ge x$ (`Int.ceil`). Both `Int.ceil` and `Nat.ceil`
  formulations hold sharply as stated.
-/

@[expose] public section

namespace Papers.arxiv_2203_15223

open QuadraticAlgebra
open scoped Papers.arxiv_2203_15223

/-! ### Grid points $\alpha_{i,j}^k$, horizontal strips $R_j^k$, and projected intervals $I_j^k$ -/

/-- Fundamental-domain grid point $\alpha_{i,j}^k = (i + j w) / k$ in $\mathbb{Q}(\sqrt{-d})$. -/
def fundamentalGridPoint (d : ℕ) (i j k : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0 :=
  ((i : _) + (j : _) * intGen d) / (k : _)

/-- Definitional formula for `fundamentalGridPoint`. -/
lemma fundamentalGridPoint_def (d : ℕ) (i j k : ℕ) :
    fundamentalGridPoint d i j k = ((i : _) + (j : _) * intGen d) / (k : _) := rfl

/-- First `{1, w}`-coordinate of `fundamentalGridPoint d i j k`. -/
@[simp] theorem coordX_fundamentalGridPoint (d : ℕ) (i j k : ℕ) :
    coordX d (fundamentalGridPoint d i j k) = (i : ℚ) / (k : ℚ) := by
  rw [fundamentalGridPoint_def, coordX_div_natCast]
  have hcast : ((i : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + ((j : ℕ) : _) * intGen d =
      (((i : ℚ) : _) + ((j : ℚ) : _) * intGen d) := by norm_cast
  rw [hcast, coordX_add_mul_intGen]

/-- Second `{1, w}`-coordinate of `fundamentalGridPoint d i j k`. -/
@[simp] theorem coordY_fundamentalGridPoint (d : ℕ) (i j k : ℕ) :
    coordY d (fundamentalGridPoint d i j k) = (j : ℚ) / (k : ℚ) := by
  rw [fundamentalGridPoint_def, coordY_div_natCast]
  have hcast : ((i : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + ((j : ℕ) : _) * intGen d =
      (((i : ℚ) : _) + ((j : ℚ) : _) * intGen d) := by norm_cast
  rw [hcast, coordY_add_mul_intGen]

/-- Every grid point `fundamentalGridPoint d i j k` with `k ∈ T(S)` belongs to `sIntSubring d S`. -/
theorem fundamentalGridPoint_mem_sIntSubring {d : ℕ} {S : Finset ℕ} {i j k : ℕ}
    (hk : k ∈ sProdSubmonoid S) :
    fundamentalGridPoint d i j k ∈ sIntSubring d S := by
  rw [mem_sIntSubring_iff]
  exact ⟨i, j, k, hk, by rw [fundamentalGridPoint_def]; norm_cast⟩

/-- Characterization of $\mathcal{O}_S \cap \mathcal{F}$: for `d > 0`, an element belongs to both
`sIntSubring d S` and `fundamentalDomain d` iff it is a grid point `fundamentalGridPoint d i j k`
with `k ∈ T(S)` and `i, j ≤ k`. -/
theorem mem_sIntSubring_and_fundamentalDomain_iff {d : ℕ} [NeZero d] {S : Finset ℕ}
    {ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0} :
    ξ ∈ sIntSubring d S ∧ canonComplexEmbedding d ξ ∈ fundamentalDomain d ↔
      ∃ k ∈ sProdSubmonoid S, ∃ i ≤ k, ∃ j ≤ k, ξ = fundamentalGridPoint d i j k := by
  constructor
  · rintro ⟨hS, hfd⟩
    rw [mem_sIntSubring_iff] at hS
    rcases hS with ⟨a, b, k, hk, rfl⟩
    rw [canonComplexEmbedding_mem_fundamentalDomain_iff] at hfd
    have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr (pos_of_mem_sProdSubmonoid hk)
    have hcast : ((a : ℤ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + ((b : ℤ) : _) * intGen d =
        (((a : ℚ) : _) + ((b : ℚ) : _) * intGen d) := by norm_cast
    rw [coordX_div_natCast, coordY_div_natCast, hcast, coordX_add_mul_intGen,
      coordY_add_mul_intGen] at hfd
    rcases hfd with ⟨ha0, hak, hb0, hbk⟩
    have ha_nn : 0 ≤ a := by
      have : (0 : ℚ) ≤ a := by
        have := mul_nonneg ha0 hk_pos.le
        rwa [div_mul_cancel₀ _ hk_pos.ne'] at this
      exact_mod_cast this
    have hb_nn : 0 ≤ b := by
      have : (0 : ℚ) ≤ b := by
        have := mul_nonneg hb0 hk_pos.le
        rwa [div_mul_cancel₀ _ hk_pos.ne'] at this
      exact_mod_cast this
    have ha_le : a ≤ k := by
      have : (a : ℚ) ≤ k := (div_le_one hk_pos).mp hak
      exact_mod_cast this
    have hb_le : b ≤ k := by
      have : (b : ℚ) ≤ k := (div_le_one hk_pos).mp hbk
      exact_mod_cast this
    lift a to ℕ using ha_nn
    lift b to ℕ using hb_nn
    exact ⟨k, hk, a, by exact_mod_cast ha_le, b, by exact_mod_cast hb_le,
      by rw [fundamentalGridPoint_def]; norm_cast⟩
  · rintro ⟨k, hk, i, hik, j, hjk, rfl⟩
    refine ⟨fundamentalGridPoint_mem_sIntSubring hk, ?_⟩
    rw [canonComplexEmbedding_mem_fundamentalDomain_iff, coordX_fundamentalGridPoint,
      coordY_fundamentalGridPoint]
    have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr (pos_of_mem_sProdSubmonoid hk)
    exact ⟨by positivity, (div_le_one hk_pos).mpr (Nat.cast_le.mpr hik),
      by positivity, (div_le_one hk_pos).mpr (Nat.cast_le.mpr hjk)⟩

/-- Horizontal strip $R_j^k = \{ z \in \mathcal{F} : |\mathrm{Im}(z) - j \, \mathrm{Im}(w) / k| <
\sqrt{3} / (2 k) \} \subseteq \mathbb{C}$ associated to the $j$-th row of grid points. -/
noncomputable def horizontalStrip (d : ℕ) (j k : ℕ) : Set ℂ :=
  {z ∈ fundamentalDomain d |
    |z.im - (j : ℝ) * (canonComplexEmbedding d (intGen d)).im / (k : ℝ)| <
      Real.sqrt 3 / (2 * (k : ℝ))}

/-- Definitional formula for `horizontalStrip`. -/
lemma horizontalStrip_def (d : ℕ) (j k : ℕ) :
    horizontalStrip d j k =
      {z ∈ fundamentalDomain d |
        |z.im - (j : ℝ) * (canonComplexEmbedding d (intGen d)).im / (k : ℝ)| <
          Real.sqrt 3 / (2 * (k : ℝ))} := rfl

/-- Projected open interval $I_j^k = ((j - \sqrt{3 / D}) / k, (j + \sqrt{3 / D}) / k) \subseteq
\mathbb{R}$. -/
noncomputable def projectedInterval (d : ℕ) (j k : ℕ) : Set ℝ :=
  Set.Ioo (((j : ℝ) - Real.sqrt (3 / (absDiscr d : ℝ))) / (k : ℝ))
    (((j : ℝ) + Real.sqrt (3 / (absDiscr d : ℝ))) / (k : ℝ))

/-- Definitional formula for `projectedInterval`. -/
lemma projectedInterval_def (d : ℕ) (j k : ℕ) :
    projectedInterval d j k =
      Set.Ioo (((j : ℝ) - Real.sqrt (3 / (absDiscr d : ℝ))) / (k : ℝ))
        (((j : ℝ) + Real.sqrt (3 / (absDiscr d : ℝ))) / (k : ℝ)) := rfl

/-- Membership characterization for `projectedInterval`. -/
@[simp, grind =] theorem mem_projectedInterval_iff {d : ℕ} {j k : ℕ} {y : ℝ} :
    y ∈ projectedInterval d j k ↔
      ((j : ℝ) - Real.sqrt (3 / (absDiscr d : ℝ))) / (k : ℝ) < y ∧
        y < ((j : ℝ) + Real.sqrt (3 / (absDiscr d : ℝ))) / (k : ℝ) := Iff.rfl

/-- Equivalence between `horizontalStrip d j k` and `projectedInterval d j k` under the vertical
projection $z \mapsto \mathrm{Im}(z) / \mathrm{Im}(w)$ when `d > 0` and `k ≠ 0`. -/
theorem mem_horizontalStrip_iff_mem_projectedInterval {d : ℕ} [NeZero d] {j k : ℕ} (hk : k ≠ 0)
    {z : ℂ} :
    z ∈ horizontalStrip d j k ↔
      z ∈ fundamentalDomain d ∧
        z.im / (canonComplexEmbedding d (intGen d)).im ∈ projectedInterval d j k := by
  rw [horizontalStrip_def, Set.mem_ofPred_eq, mem_projectedInterval_iff]
  refine and_congr_right fun _ ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hD_pos : (0 : ℝ) < absDiscr d := Nat.cast_pos.mpr absDiscr_pos
  have hsqrtD_pos : 0 < Real.sqrt (absDiscr d : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hw_im : (canonComplexEmbedding d (intGen d)).im = Real.sqrt (absDiscr d : ℝ) / 2 :=
    im_canonComplexEmbedding_intGen d
  have hw_pos : 0 < (canonComplexEmbedding d (intGen d)).im := by rw [hw_im]; positivity
  have hsqrt_div : Real.sqrt (3 / (absDiscr d : ℝ)) = Real.sqrt 3 / Real.sqrt (absDiscr d : ℝ) :=
    Real.sqrt_div (by norm_num) _
  have hrad : Real.sqrt 3 / (2 * (k : ℝ)) =
      (canonComplexEmbedding d (intGen d)).im *
        (Real.sqrt (3 / (absDiscr d : ℝ)) / (k : ℝ)) := by
    rw [hw_im, hsqrt_div]
    field_simp [hk_pos.ne', hsqrtD_pos.ne']
  have hdiff : z.im - (j : ℝ) * (canonComplexEmbedding d (intGen d)).im / (k : ℝ) =
      (canonComplexEmbedding d (intGen d)).im *
        (z.im / (canonComplexEmbedding d (intGen d)).im - (j : ℝ) / (k : ℝ)) := by
    field_simp [hw_pos.ne', hk_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos hw_pos, hrad, mul_lt_mul_iff_right₀ hw_pos, abs_sub_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> [linarith [sub_div (j : ℝ) (Real.sqrt (3 / (absDiscr d : ℝ))) (k : ℝ)];
      linarith [add_div (j : ℝ) (Real.sqrt (3 / (absDiscr d : ℝ))) (k : ℝ)]]
  · rintro ⟨h1, h2⟩
    constructor <;> [linarith [add_div (j : ℝ) (Real.sqrt (3 / (absDiscr d : ℝ))) (k : ℝ)];
      linarith [sub_div (j : ℝ) (Real.sqrt (3 / (absDiscr d : ℝ))) (k : ℝ)]]

private lemma exists_nat_le_abs_sub_le_half {k : ℕ} {t : ℝ}
    (hlo : -(1 / 2 : ℝ) ≤ t) (hhi : t ≤ (k : ℝ) + 1 / 2) :
    ∃ i ≤ k, |t - (i : ℝ)| ≤ 1 / 2 := by
  by_cases ht0 : t ≤ 0
  · exact ⟨0, Nat.zero_le k, by
      simp only [CharP.cast_eq_zero, sub_zero, one_div]
      rw [abs_le]; constructor <;> linarith⟩
  · by_cases htk : (k : ℝ) ≤ t
    · exact ⟨k, le_rfl, by rw [abs_le]; constructor <;> linarith⟩
    · push Not at ht0 htk
      refine ⟨⌊t + 1 / 2⌋₊, ?_, ?_⟩
      · have hpos : 0 ≤ t + 1 / 2 := by linarith
        have hlt : t + 1 / 2 < (k : ℝ) + 1 := by linarith
        have hfloor_le : (⌊t + 1 / 2⌋₊ : ℝ) ≤ t + 1 / 2 := Nat.floor_le hpos
        have hlt_nat : (⌊t + 1 / 2⌋₊ : ℝ) < (k + 1 : ℕ) := by push_cast; linarith
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt_nat)
      · have hpos : 0 ≤ t + 1 / 2 := by linarith
        have hle1 : (⌊t + 1 / 2⌋₊ : ℝ) ≤ t + 1 / 2 := Nat.floor_le hpos
        have hlt2 : t + 1 / 2 < (⌊t + 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t + 1 / 2)
        rw [abs_le]
        constructor <;> linarith

/-- Single-row covering lemma: for squarefree `d > 0`, `0 < k`, and `j ≤ k`, any
$\xi \in K \cap \mathcal{F}$ whose vertical coordinate lies in `projectedInterval d j k` lies
within open complex distance $1 / k$ of `fundamentalGridPoint d i j k` for some `i ≤ k`. -/
theorem exists_gridPoint_dist_lt_of_mem_projectedInterval {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {j k : ℕ} (hk : 0 < k) (hjk : j ≤ k) {ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0}
    (hξ : canonComplexEmbedding d ξ ∈ fundamentalDomain d)
    (hy : (coordY d ξ : ℝ) ∈ projectedInterval d j k) :
    ∃ i ≤ k, ‖canonComplexEmbedding d (ξ - fundamentalGridPoint d i j k)‖ < 1 / (k : ℝ) := by
  rw [canonComplexEmbedding_mem_fundamentalDomain_iff] at hξ
  rcases hξ with ⟨hx0Q, hx1Q, _, _⟩
  have hjkR : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  have hx0 : (0 : ℝ) ≤ (coordX d ξ : ℝ) := by exact_mod_cast hx0Q
  have hx1 : (coordX d ξ : ℝ) ≤ 1 := by exact_mod_cast hx1Q
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hD3 : (3 : ℝ) ≤ absDiscr d := by exact_mod_cast three_le_absDiscr hsf
  have hD_pos : (0 : ℝ) < absDiscr d := by linarith
  have h3D_le_one : 3 / (absDiscr d : ℝ) ≤ 1 := (div_le_one hD_pos).mpr hD3
  have hsqrt_le_one : Real.sqrt (3 / (absDiscr d : ℝ)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h3D_le_one
  rw [mem_projectedInterval_iff] at hy
  rcases hy with ⟨hy_lo, hy_hi⟩
  have hky_lo : (j : ℝ) - Real.sqrt (3 / (absDiscr d : ℝ)) < (k : ℝ) * (coordY d ξ : ℝ) := by
    have := (div_lt_iff₀ hkR).mp hy_lo; linarith
  have hky_hi : (k : ℝ) * (coordY d ξ : ℝ) < (j : ℝ) + Real.sqrt (3 / (absDiscr d : ℝ)) := by
    have := (lt_div_iff₀ hkR).mp hy_hi; linarith
  have hky_abs : |(k : ℝ) * (coordY d ξ : ℝ) - (j : ℝ)| < Real.sqrt (3 / (absDiscr d : ℝ)) := by
    rw [abs_lt]; constructor <;> linarith
  have hky_abs_le : |(k : ℝ) * (coordY d ξ : ℝ) - (j : ℝ)| ≤ 1 := by
    linarith [hky_abs.le, hsqrt_le_one, hjkR]
  set δy : ℝ := (k : ℝ) * (coordY d ξ : ℝ) - (j : ℝ)
  set w := canonComplexEmbedding d (intGen d)
  have hw_re_bounds : 0 ≤ w.re ∧ w.re ≤ 1 / 2 := by
    rw [re_canonComplexEmbedding_intGen]
    split_ifs <;> constructor <;> norm_num
  set t : ℝ := (k : ℝ) * (coordX d ξ : ℝ) + δy * w.re
  have hδy_w : |δy * w.re| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hw_re_bounds.1]
    nlinarith [abs_nonneg δy, hw_re_bounds.2, hky_abs_le]
  have ht_lo : -(1 / 2 : ℝ) ≤ t := by
    have := (abs_le.mp hδy_w).1
    have hkx : 0 ≤ (k : ℝ) * (coordX d ξ : ℝ) := mul_nonneg hkR.le hx0
    linarith
  have ht_hi : t ≤ (k : ℝ) + 1 / 2 := by
    have := (abs_le.mp hδy_w).2
    have hkx : (k : ℝ) * (coordX d ξ : ℝ) ≤ (k : ℝ) := by nlinarith
    linarith
  obtain ⟨i, hik, hi_dist⟩ := exists_nat_le_abs_sub_le_half ht_lo ht_hi
  refine ⟨i, hik, ?_⟩
  set Δ := ξ - fundamentalGridPoint d i j k
  have hΔ_emb : canonComplexEmbedding d Δ =
      ((coordX d Δ : ℝ) : ℂ) + ((coordY d Δ : ℝ) : ℂ) * w := by
    conv_lhs => rw [eq_coordX_add_coordY_mul_intGen d Δ]
    simp [w]
  have hxΔ : (coordX d Δ : ℝ) = ((k : ℝ) * (coordX d ξ : ℝ) - (i : ℝ)) / (k : ℝ) := by
    rw [coordX_sub, coordX_fundamentalGridPoint]
    push_cast
    field_simp [hkR.ne']
  have hyΔ : (coordY d Δ : ℝ) = δy / (k : ℝ) := by
    rw [coordY_sub, coordY_fundamentalGridPoint]
    push_cast
    dsimp [δy]
    field_simp [hkR.ne']
  have hre : (canonComplexEmbedding d Δ).re = (t - (i : ℝ)) / (k : ℝ) := by
    rw [hΔ_emb]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, hxΔ, hyΔ]
    dsimp [t]
    field_simp [hkR.ne']
    ring
  have him : (canonComplexEmbedding d Δ).im =
      (δy * Real.sqrt (absDiscr d : ℝ)) / (2 * (k : ℝ)) := by
    rw [hΔ_emb]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add, hyΔ]
    have hw_im : w.im = Real.sqrt (absDiscr d : ℝ) / 2 := im_canonComplexEmbedding_intGen d
    rw [hw_im]
    ring
  have hre_sq : (canonComplexEmbedding d Δ).re ^ 2 ≤ 1 / (4 * (k : ℝ) ^ 2) := by
    rw [hre, div_pow]
    have h1 : (t - (i : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi_dist 2
    have h2 : (1 / 2 : ℝ) ^ 2 / (k : ℝ) ^ 2 = 1 / (4 * (k : ℝ) ^ 2) := by ring
    rw [← h2]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have him_sq : (canonComplexEmbedding d Δ).im ^ 2 < 3 / (4 * (k : ℝ) ^ 2) := by
    rw [him, div_pow, mul_pow, Real.sq_sqrt hD_pos.le]
    have hδ_sq : δy ^ 2 < 3 / (absDiscr d : ℝ) := by
      have h1 : |δy| ^ 2 < Real.sqrt (3 / (absDiscr d : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hky_abs (abs_nonneg _) (by norm_num)
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h1
    have hmul : δy ^ 2 * (absDiscr d : ℝ) < 3 := by
      have := mul_lt_mul_of_pos_right hδ_sq hD_pos
      rwa [div_mul_cancel₀ 3 hD_pos.ne'] at this
    have h2 : (2 * (k : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 := by ring
    rw [h2]
    exact div_lt_div_of_pos_right hmul (by positivity)
  have hnorm_sq : ‖canonComplexEmbedding d Δ‖ ^ 2 < (1 / (k : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hsum : 1 / (4 * (k : ℝ) ^ 2) + 3 / (4 * (k : ℝ) ^ 2) = (1 / (k : ℝ)) ^ 2 := by
      field_simp [hkR.ne']; ring
    linarith
  nlinarith [_root_.norm_nonneg (canonComplexEmbedding d Δ), one_div_pos.mpr hkR]

/-- Pointwise $S$-norm consequence of the single-row covering lemma: if $\xi = (x + y w) / z \in
\mathcal{F}$ has denominator $z \neq 0$ coprime to `S` and vertical coordinate in
`projectedInterval d j k` with `k ∈ T(S)` and `j ≤ k`, then some $\alpha \in \mathcal{O}_S$
satisfies $N_S(\xi - \alpha) < 1$. -/
theorem exists_sNorm_lt_one_of_coordY_mem_projectedInterval {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {S : Finset ℕ} {j k : ℕ} (hk : k ∈ sProdSubmonoid S) (hjk : j ≤ k)
    {ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0} {x y z : ℤ} (hz : z ≠ 0)
    (hzS : ∀ p ∈ S, p.Prime → ¬ (p : ℤ) ∣ z)
    (hξ_eq : ξ = ((x : _) + (y : _) * intGen d) / (z : _))
    (hξ_fd : canonComplexEmbedding d ξ ∈ fundamentalDomain d)
    (hy : (coordY d ξ : ℝ) ∈ projectedInterval d j k) :
    ∃ α ∈ sIntSubring d S, sNorm d S (ξ - α) < 1 := by
  have hk_pos : 0 < k := pos_of_mem_sProdSubmonoid hk
  obtain ⟨i, _, hdist⟩ :=
    exists_gridPoint_dist_lt_of_mem_projectedInterval hsf hk_pos hjk hξ_fd hy
  refine ⟨fundamentalGridPoint d i j k, fundamentalGridPoint_mem_sIntSubring hk, ?_⟩
  have hα_eq : fundamentalGridPoint d i j k =
      (((i : ℤ) : _) + ((j : ℤ) : _) * intGen d) / (k : _) := by
    rw [fundamentalGridPoint_def]; norm_cast
  have hle := sNorm_sub_le_sq_mul_norm hz hzS hk hξ_eq hα_eq
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hlt : (k : ℚ) ^ 2 * Algebra.norm ℚ (ξ - fundamentalGridPoint d i j k) < 1 := by
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    rw [norm_eq_norm_canonComplexEmbedding_sq]
    have hsq : ‖canonComplexEmbedding d (ξ - fundamentalGridPoint d i j k)‖ ^ 2 <
        (1 / (k : ℝ)) ^ 2 :=
      sq_lt_sq'
        (by linarith [_root_.norm_nonneg (canonComplexEmbedding d
          (ξ - fundamentalGridPoint d i j k))])
        hdist
    calc (k : ℝ) ^ 2 * ‖canonComplexEmbedding d (ξ - fundamentalGridPoint d i j k)‖ ^ 2
        < (k : ℝ) ^ 2 * (1 / (k : ℝ)) ^ 2 := mul_lt_mul_of_pos_left hsq (pow_pos hkR 2)
      _ = 1 := by field_simp [hkR.ne']
  exact hle.trans_lt hlt

/-- Interval-covering criterion: if $[0, 1] \cap \mathbb{Q}$ is covered by the projected intervals
`projectedInterval d j k` for `k ∈ T(S)` and `0 ≤ j ≤ k`, then $\mathbb{Q}(\sqrt{-d})$ is
$S$-norm-Euclidean. -/
theorem isSNormEuclidean_of_rat_unitInterval_subset_iUnion_projectedInterval {d : ℕ} [NeZero d]
    (hsf : Squarefree d) {S : Finset ℕ}
    (hcover : ∀ y : ℚ, 0 ≤ y → y ≤ 1 →
      (y : ℝ) ∈ ⋃ (k ∈ sProdSubmonoid S) (j ∈ Finset.range (k + 1)),
        projectedInterval d j k) :
    IsSNormEuclidean d S := by
  refine isSNormEuclidean_of_forall_mem_fundamentalDomain_repr fun ξ hξ ↦ ?_
  have hbounds := (canonComplexEmbedding_mem_fundamentalDomain_iff d ξ).mp hξ
  have hmem := hcover (coordY d ξ) hbounds.2.2.1 hbounds.2.2.2
  simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff] at hmem
  rcases hmem with ⟨k, hk, j, hjk, hy⟩
  obtain ⟨i, _, hdist⟩ := exists_gridPoint_dist_lt_of_mem_projectedInterval hsf
    (pos_of_mem_sProdSubmonoid hk) hjk hξ hy
  refine ⟨i, j, k, hk, ?_⟩
  rw [fundamentalGridPoint_def] at hdist
  simpa using hdist

/-- Coprime-indexed interval-covering criterion: if $[0, 1] \cap \mathbb{Q}$ is covered by the
projected intervals `projectedInterval d j k` with `k ∈ T(S)`, `j ≤ k`, and `Nat.Coprime j k`, then
$\mathbb{Q}(\sqrt{-d})$ is $S$-norm-Euclidean. -/
theorem isSNormEuclidean_of_rat_unitInterval_subset_iUnion_coprime_projectedInterval {d : ℕ}
    [NeZero d] (hsf : Squarefree d) {S : Finset ℕ}
    (hcover : ∀ y : ℚ, 0 ≤ y → y ≤ 1 →
      ∃ k ∈ sProdSubmonoid S, ∃ j ≤ k, j.Coprime k ∧ (y : ℝ) ∈ projectedInterval d j k) :
    IsSNormEuclidean d S := by
  refine isSNormEuclidean_of_rat_unitInterval_subset_iUnion_projectedInterval hsf fun y hy0 hy1 ↦ ?_
  obtain ⟨k, hk, j, hjk, _, hy⟩ := hcover y hy0 hy1
  simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨k, hk, j, hjk, hy⟩

/-! ### Fractional-part criterion and omitted-prime obstruction -/

/-- Fractional-part criterion for $S$-norm-Euclideanity: if every rational $y \in [0, 1]$ admits
$c \in T(S)$ with $\{c y\} < \sqrt{3} / \sqrt{D}$ or $\{c y\} > 1 - \sqrt{3} / \sqrt{D}$, then
$\mathbb{Q}(\sqrt{-d})$ is $S$-norm-Euclidean. -/
theorem isSNormEuclidean_of_forall_rat_exists_fract_lt {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {S : Finset ℕ}
    (h : ∀ y : ℚ, 0 ≤ y → y ≤ 1 →
      ∃ c ∈ sProdSubmonoid S,
        Int.fract ((c : ℝ) * (y : ℝ)) < Real.sqrt 3 / Real.sqrt (absDiscr d) ∨
          1 - Real.sqrt 3 / Real.sqrt (absDiscr d) < Int.fract ((c : ℝ) * (y : ℝ))) :
    IsSNormEuclidean d S := by
  refine isSNormEuclidean_of_rat_unitInterval_subset_iUnion_projectedInterval hsf fun y hy0 hy1 ↦ ?_
  simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
  have hy0R : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
  have hy1R : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  have hsqrt_div : Real.sqrt (3 / (absDiscr d : ℝ)) = Real.sqrt 3 / Real.sqrt (absDiscr d : ℝ) :=
    Real.sqrt_div (by norm_num) _
  have hrad_pos : 0 < Real.sqrt (3 / (absDiscr d : ℝ)) := by
    have hD_pos : (0 : ℝ) < absDiscr d := Nat.cast_pos.mpr absDiscr_pos
    positivity
  rcases eq_or_lt_of_le hy1R with hy_eq_one | hy_lt_one
  · refine ⟨1, one_mem _, 1, le_rfl, ?_⟩
    rw [mem_projectedInterval_iff, hy_eq_one]
    simp only [Nat.cast_one, div_one]
    constructor <;> linarith
  · obtain ⟨c, hc, hfract⟩ := h y hy0 hy1
    have hc_pos : 0 < c := pos_of_mem_sProdSubmonoid hc
    have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
    have hcy_nn : 0 ≤ (c : ℝ) * (y : ℝ) := mul_nonneg hcR.le hy0R
    have hcy_lt : (c : ℝ) * (y : ℝ) < (c : ℝ) := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hy_lt_one hcR
    let m : ℕ := ⌊(c : ℝ) * (y : ℝ)⌋₊
    have hm_lt_nat : m < c := by
      have hmR : (m : ℝ) ≤ (c : ℝ) * (y : ℝ) := Nat.floor_le hcy_nn
      exact Nat.cast_lt.mp (hmR.trans_lt hcy_lt)
    have hfract_eq : Int.fract ((c : ℝ) * (y : ℝ)) = (c : ℝ) * (y : ℝ) - (m : ℝ) := by
      have hfloor_eq : ⌊(c : ℝ) * (y : ℝ)⌋ = (m : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨Nat.floor_le hcy_nn, Nat.lt_floor_add_one _⟩
      rw [Int.fract, hfloor_eq, Int.cast_natCast]
    rcases hfract with hlo | hhi
    · refine ⟨c, hc, m, hm_lt_nat.le, ?_⟩
      rw [mem_projectedInterval_iff, div_lt_iff₀ hcR, lt_div_iff₀ hcR, hsqrt_div]
      have hfr_nn : 0 ≤ Int.fract ((c : ℝ) * (y : ℝ)) := Int.fract_nonneg _
      rw [hfract_eq] at hlo hfr_nn
      rw [hsqrt_div] at hrad_pos
      constructor <;> linarith
    · refine ⟨c, hc, m + 1, hm_lt_nat, ?_⟩
      rw [mem_projectedInterval_iff, div_lt_iff₀ hcR, lt_div_iff₀ hcR, hsqrt_div, Nat.cast_add,
        Nat.cast_one]
      have hfr_lt : Int.fract ((c : ℝ) * (y : ℝ)) < 1 := Int.fract_lt_one _
      rw [hfract_eq] at hhi hfr_lt
      rw [hsqrt_div] at hrad_pos
      constructor <;> linarith

/-- Omitted-prime obstruction for the fractional-part criterion: if $q$ is a prime outside `S` and
the fractional-part hypothesis holds on $[0, 1] \cap \mathbb{Q}$, then $D \le 3 q^2$. -/
theorem absDiscr_le_three_mul_sq_of_prime_notMem {d : ℕ} [NeZero d] {S : Finset ℕ} {q : ℕ}
    (hq : q.Prime) (hqS : q ∉ S)
    (h : ∀ y : ℚ, 0 ≤ y → y ≤ 1 →
      ∃ c ∈ sProdSubmonoid S,
        Int.fract ((c : ℝ) * (y : ℝ)) < Real.sqrt 3 / Real.sqrt (absDiscr d) ∨
          1 - Real.sqrt 3 / Real.sqrt (absDiscr d) < Int.fract ((c : ℝ) * (y : ℝ))) :
    absDiscr d ≤ 3 * q ^ 2 := by
  have hq_pos : 0 < q := hq.pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hy0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  have hy1 : (1 : ℚ) / (q : ℚ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hq_pos)).mpr (by exact_mod_cast hq.one_lt.le)
  obtain ⟨c, hc, hfract⟩ := h (1 / (q : ℚ)) hy0 hy1
  have hnot_dvd : ¬ q ∣ c := fun hqc ↦ hqS ((mem_sProdSubmonoid_iff.mp hc).2 q hq hqc)
  have hmod_ne : c % q ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnot_dvd
  have hmod_ge : 1 ≤ c % q := Nat.one_le_iff_ne_zero.mpr hmod_ne
  have hmod_le : c % q ≤ q - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt c hq_pos)
  have hfr_eq : Int.fract ((c : ℝ) * ((1 / (q : ℚ) : ℚ) : ℝ)) = ((c % q : ℕ) : ℝ) / (q : ℝ) := by
    have hcast : (c : ℝ) * ((1 / (q : ℚ) : ℚ) : ℝ) = (c : ℝ) / (q : ℝ) := by
      push_cast; ring
    rw [hcast, Int.fract_div_natCast_eq_div_natCast_mod]
  have hfr_lo : 1 / (q : ℝ) ≤ Int.fract ((c : ℝ) * ((1 / (q : ℚ) : ℚ) : ℝ)) := by
    rw [hfr_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmod_ge) hqR.le
  have hfr_hi : Int.fract ((c : ℝ) * ((1 / (q : ℚ) : ℚ) : ℝ)) ≤ 1 - 1 / (q : ℝ) := by
    rw [hfr_eq]
    have hleR : ((c % q : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
      have := Nat.cast_le (α := ℝ).mpr hmod_le
      rwa [Nat.cast_sub hq_pos, Nat.cast_one] at this
    calc ((c % q : ℕ) : ℝ) / (q : ℝ)
        ≤ ((q : ℝ) - 1) / (q : ℝ) := div_le_div_of_nonneg_right hleR hqR.le
      _ = 1 - 1 / (q : ℝ) := by field_simp [hqR.ne']
  have hlt : 1 / (q : ℝ) < Real.sqrt 3 / Real.sqrt (absDiscr d : ℝ) := by
    rcases hfract with h1 | h2 <;> linarith
  have hD_pos : (0 : ℝ) < absDiscr d := Nat.cast_pos.mpr absDiscr_pos
  have hsqrtD_pos : 0 < Real.sqrt (absDiscr d : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hcross : Real.sqrt (absDiscr d : ℝ) < Real.sqrt 3 * (q : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hlt (mul_pos hqR hsqrtD_pos)
    have hlhs : 1 / (q : ℝ) * ((q : ℝ) * Real.sqrt (absDiscr d : ℝ)) =
        Real.sqrt (absDiscr d : ℝ) := by field_simp [hqR.ne']
    have hrhs : Real.sqrt 3 / Real.sqrt (absDiscr d : ℝ) *
        ((q : ℝ) * Real.sqrt (absDiscr d : ℝ)) = Real.sqrt 3 * (q : ℝ) := by
      field_simp [hsqrtD_pos.ne']
    linarith
  have hsq : Real.sqrt (absDiscr d : ℝ) ^ 2 < (Real.sqrt 3 * (q : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hcross hsqrtD_pos.le (by norm_num)
  rw [Real.sq_sqrt hD_pos.le, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hlt_nat : absDiscr d < 3 * q ^ 2 := by exact_mod_cast hsq
  exact hlt_nat.le

/-! ### Quantitative prime bound via Dirichlet-type pigeonhole -/

private lemma absDiscr_ne_three_mul_sq_of_ne_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd3 : d ≠ 3) (m : ℕ) : absDiscr d ≠ 3 * m ^ 2 := by
  intro hEq
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := absDiscr_pos (d := d)
    omega
  by_cases hd4 : (-(d : ℤ)) % 4 = 1
  · rw [absDiscr_of_neg_mod_four_eq_one hd4] at hEq
    have hm1 : m = 1 := by
      have hdvd : m * m ∣ d := ⟨3, by linarith [sq m]⟩
      exact Nat.isUnit_iff.mp (hsf m hdvd)
    subst hm1
    exact hd3 (by linarith)
  · rw [absDiscr_of_neg_mod_four_ne_one hd4] at hEq
    have h4dvd : 4 ∣ 3 * m ^ 2 := ⟨d, hEq.symm⟩
    have hcop : Nat.Coprime 4 3 := by decide
    have h4m2 : 4 ∣ m ^ 2 := hcop.dvd_of_dvd_mul_left h4dvd
    have h2m : 2 ∣ m := by
      have : 2 ∣ m ^ 2 := dvd_trans (by decide : 2 ∣ 4) h4m2
      exact Nat.prime_two.dvd_of_dvd_pow this
    rcases h2m with ⟨k, rfl⟩
    have hdk : d = 3 * k ^ 2 := by nlinarith
    have hk1 : k = 1 := by
      have hdvd : k * k ∣ d := ⟨3, by linarith [sq k]⟩
      exact Nat.isUnit_iff.mp (hsf k hdvd)
    subst hk1
    exact hd3 (by linarith)

private lemma fract_sub_close {a b ε : ℝ} (hab : |Int.fract a - Int.fract b| < ε) :
    Int.fract (a - b) < ε ∨ 1 - ε < Int.fract (a - b) := by
  rw [← Int.fract_fract_sub_fract]
  set u := Int.fract a - Int.fract b
  have hu_abs : |u| < ε := hab
  by_cases hu0 : 0 ≤ u
  · left
    have hu_lt1 : u < 1 := by
      have := Int.fract_lt_one a
      have := Int.fract_nonneg b
      linarith [show u = Int.fract a - Int.fract b from rfl]
    rw [Int.fract_eq_self.mpr ⟨hu0, hu_lt1⟩]
    exact (abs_lt.mp hu_abs).2
  · right
    push Not at hu0
    have hu_gt : -1 < u := by
      have := Int.fract_nonneg a
      have := Int.fract_lt_one b
      linarith [show u = Int.fract a - Int.fract b from rfl]
    have hfr : Int.fract u = u + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    rw [hfr]
    have := (abs_lt.mp hu_abs).1
    linarith

/-- Quantitative prime criterion (`Nat.ceil` form): if `d > 0` is squarefree and `S` contains all
primes strictly less than `⌈√D / √3⌉₊`, then $\mathbb{Q}(\sqrt{-d})$ is $S$-norm-Euclidean. -/
theorem isSNormEuclidean_of_primes_lt_natCeil_sqrt_absDiscr_div_three {d : ℕ} [NeZero d]
    (hsf : Squarefree d) {S : Finset ℕ}
    (hS : ∀ p : ℕ, p.Prime → p < ⌈Real.sqrt (absDiscr d) / Real.sqrt 3⌉₊ → p ∈ S) :
    IsSNormEuclidean d S := by
  refine isSNormEuclidean_of_forall_rat_exists_fract_lt hsf fun y _ _ ↦ ?_
  by_cases hd3 : d = 3
  · subst hd3
    refine ⟨1, one_mem _, Or.inl ?_⟩
    have hD : absDiscr 3 = 3 := rfl
    rw [hD, Nat.cast_three, div_self (Real.sqrt_pos.mpr (by norm_num)).ne']
    exact Int.fract_lt_one _
  · set X : ℝ := Real.sqrt (absDiscr d : ℝ) / Real.sqrt 3
    set k : ℕ := ⌈X⌉₊
    have hD3 : 3 ≤ absDiscr d := three_le_absDiscr hsf
    have hD_gt3 : 3 < absDiscr d :=
      lt_of_le_of_ne hD3 (fun h ↦ hd3 ((absDiscr_eq_three_iff hsf).mp h.symm))
    have hD_pos : (0 : ℝ) < absDiscr d := Nat.cast_pos.mpr absDiscr_pos
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hX_gt_one : 1 < X := by
      dsimp [X]
      rw [one_lt_div hsqrt3_pos]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hD_gt3)
    have hk_ge_two : 2 ≤ k := by
      dsimp [k]
      exact Nat.add_one_le_ceil_iff.mpr (by norm_cast)
    have hX_le_k : X ≤ (k : ℝ) := Nat.le_ceil X
    have hX_ne_k : X ≠ (k : ℝ) := by
      intro hEq
      have hsq : Real.sqrt (absDiscr d : ℝ) = (k : ℝ) * Real.sqrt 3 := by
        dsimp [X] at hEq
        exact (div_eq_iff hsqrt3_pos.ne').mp hEq
      have hsq2 := congrArg (· ^ 2) hsq
      simp only [Real.sq_sqrt hD_pos.le, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq2
      have hnat : absDiscr d = 3 * k ^ 2 := by
        have : (absDiscr d : ℝ) = ((3 * k ^ 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact absDiscr_ne_three_mul_sq_of_ne_three hsf hd3 k hnat
    have hX_lt_k : X < (k : ℝ) := lt_of_le_of_ne hX_le_k hX_ne_k
    have hkR : (0 : ℝ) < k := by positivity
    have hinv_lt : 1 / (k : ℝ) < Real.sqrt 3 / Real.sqrt (absDiscr d : ℝ) := by
      have hX_pos : 0 < X := by linarith
      have h1 : 1 / (k : ℝ) < 1 / X := one_div_lt_one_div_of_lt hX_pos hX_lt_k
      have h2 : 1 / X = Real.sqrt 3 / Real.sqrt (absDiscr d : ℝ) := by
        dsimp [X]; rw [one_div_div]
      rwa [h2] at h1
    have hmem_T : ∀ c : ℕ, 1 ≤ c → c ≤ k - 1 → c ∈ sProdSubmonoid S := by
      intro c hc1 hck
      rw [mem_sProdSubmonoid_iff]
      refine ⟨hc1, fun p hp hpc ↦ hS p hp ?_⟩
      have hpc_le : p ≤ c := Nat.le_of_dvd hc1 hpc
      omega
    by_cases hex : ∃ r ∈ Finset.Icc 1 (k - 1),
        Int.fract ((r : ℝ) * (y : ℝ)) < 1 / (k : ℝ) ∨
          1 - 1 / (k : ℝ) ≤ Int.fract ((r : ℝ) * (y : ℝ))
    · obtain ⟨r, hr, hcond⟩ := hex
      rw [Finset.mem_Icc] at hr
      refine ⟨r, hmem_T r hr.1 hr.2, ?_⟩
      rcases hcond with h1 | h2
      · exact Or.inl (h1.trans hinv_lt)
      · exact Or.inr (by linarith)
    · push Not at hex
      let f : ℕ → ℕ := fun r ↦ ⌊(k : ℝ) * Int.fract ((r : ℝ) * (y : ℝ))⌋₊
      have hmaps : ∀ r ∈ Finset.Icc 1 (k - 1), f r ∈ Finset.Icc 1 (k - 2) := by
        intro r hr
        obtain ⟨hlo_r, hhi_r⟩ := hex r hr
        rw [Finset.mem_Icc]
        have hkfr_lo : 1 ≤ (k : ℝ) * Int.fract ((r : ℝ) * (y : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlo_r hkR.le
          rwa [mul_one_div_cancel hkR.ne'] at this
        have hkfr_hi : (k : ℝ) * Int.fract ((r : ℝ) * (y : ℝ)) < (k : ℝ) - 1 := by
          have := mul_lt_mul_of_pos_left hhi_r hkR
          have hrhs : (k : ℝ) * (1 - 1 / (k : ℝ)) = (k : ℝ) - 1 := by
            field_simp [hkR.ne']
          rwa [hrhs] at this
        constructor
        · exact Nat.le_floor (by exact_mod_cast hkfr_lo)
        · have hkfr_nn : 0 ≤ (k : ℝ) * Int.fract ((r : ℝ) * (y : ℝ)) := by linarith
          have hfl_le : (f r : ℝ) ≤ (k : ℝ) * Int.fract ((r : ℝ) * (y : ℝ)) :=
            Nat.floor_le hkfr_nn
          have hlt_sub1 : (f r : ℝ) < ((k - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            linarith
          have hlt_nat : f r < k - 1 := Nat.cast_lt.mp hlt_sub1
          omega
      have hcard : (Finset.Icc 1 (k - 2)).card < (Finset.Icc 1 (k - 1)).card := by
        rw [Nat.card_Icc, Nat.card_Icc]
        omega
      obtain ⟨r₁, hr₁, r₂, hr₂, hne, hfeq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
          (fun r hr ↦ Finset.mem_coe.mpr (hmaps r (Finset.mem_coe.mp hr)))
      have hclose_pair : ∀ u v : ℕ, u ∈ Finset.Icc 1 (k - 1) → v ∈ Finset.Icc 1 (k - 1) →
          u < v → f u = f v →
          ∃ c ∈ sProdSubmonoid S,
            Int.fract ((c : ℝ) * (y : ℝ)) < Real.sqrt 3 / Real.sqrt (absDiscr d : ℝ) ∨
              1 - Real.sqrt 3 / Real.sqrt (absDiscr d : ℝ) < Int.fract ((c : ℝ) * (y : ℝ)) := by
        intro u v hu hv huv hfuv
        rw [Finset.mem_Icc] at hu hv
        have hc_mem : v - u ∈ sProdSubmonoid S := hmem_T (v - u) (by omega) (by omega)
        have hku_nn : 0 ≤ (k : ℝ) * Int.fract ((u : ℝ) * (y : ℝ)) :=
          mul_nonneg hkR.le (Int.fract_nonneg _)
        have hkv_nn : 0 ≤ (k : ℝ) * Int.fract ((v : ℝ) * (y : ℝ)) :=
          mul_nonneg hkR.le (Int.fract_nonneg _)
        have hu1 : (f u : ℝ) ≤ (k : ℝ) * Int.fract ((u : ℝ) * (y : ℝ)) := Nat.floor_le hku_nn
        have hu2 : (k : ℝ) * Int.fract ((u : ℝ) * (y : ℝ)) < (f u : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hv1 : (f v : ℝ) ≤ (k : ℝ) * Int.fract ((v : ℝ) * (y : ℝ)) := Nat.floor_le hkv_nn
        have hv2 : (k : ℝ) * Int.fract ((v : ℝ) * (y : ℝ)) < (f v : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hk_abs : |(k : ℝ) * Int.fract ((v : ℝ) * (y : ℝ)) -
            (k : ℝ) * Int.fract ((u : ℝ) * (y : ℝ))| < 1 := by
          rw [hfuv] at hu1 hu2
          rw [abs_lt]; constructor <;> linarith
        have habs : |Int.fract ((v : ℝ) * (y : ℝ)) - Int.fract ((u : ℝ) * (y : ℝ))| <
            1 / (k : ℝ) := by
          rw [← mul_sub, abs_mul, abs_of_pos hkR] at hk_abs
          exact (lt_div_iff₀' hkR).mpr hk_abs
        have hsub_eq : ((v - u : ℕ) : ℝ) * (y : ℝ) =
            (v : ℝ) * (y : ℝ) - (u : ℝ) * (y : ℝ) := by
          rw [Nat.cast_sub huv.le]; ring
        refine ⟨v - u, hc_mem, ?_⟩
        rw [hsub_eq]
        rcases fract_sub_close habs with h1 | h2
        · exact Or.inl (h1.trans hinv_lt)
        · exact Or.inr (by linarith)
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exact hclose_pair r₁ r₂ hr₁ hr₂ hlt hfeq
      · exact absurd rfl hne
      · exact hclose_pair r₂ r₁ hr₂ hr₁ hgt hfeq.symm

/-- Quantitative prime criterion (`Int.ceil` form): if `d > 0` is squarefree and `S` contains all
primes strictly less than `⌈√D / √3⌉`, then $\mathbb{Q}(\sqrt{-d})$ is $S$-norm-Euclidean. -/
theorem isSNormEuclidean_of_primes_lt_ceil_sqrt_absDiscr_div_three {d : ℕ} [NeZero d]
    (hsf : Squarefree d) {S : Finset ℕ}
    (hS : ∀ p : ℕ, p.Prime →
      (p : ℝ) < (⌈Real.sqrt (absDiscr d) / Real.sqrt 3⌉ : ℤ) → p ∈ S) :
    IsSNormEuclidean d S := by
  refine isSNormEuclidean_of_primes_lt_natCeil_sqrt_absDiscr_div_three hsf fun p hp hlt ↦ ?_
  apply hS p hp
  set X : ℝ := Real.sqrt (absDiscr d) / Real.sqrt 3
  have hX_nn : 0 ≤ X := by positivity
  have hceil_eq : (⌈X⌉ : ℤ) = (⌈X⌉₊ : ℤ) := by
    apply le_antisymm
    · exact Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil X)
    · have hceil_nn : 0 ≤ ⌈X⌉ := Int.ceil_nonneg hX_nn
      have hle_nat : ⌈X⌉₊ ≤ (⌈X⌉).toNat := by
        rw [Nat.ceil_le]
        have : X ≤ (⌈X⌉ : ℝ) := Int.le_ceil X
        rwa [← Int.cast_natCast, Int.toNat_of_nonneg hceil_nn]
      omega
  rw [hceil_eq, Int.cast_natCast]
  exact Nat.cast_lt.mpr hlt

/-- Consequence of the quantitative prime bound: if `d > 0` is squarefree, `absDiscr d < 3 * q ^ 2`,
and `S` contains all primes `< q`, then $\mathbb{Q}(\sqrt{-d})$ is $S$-norm-Euclidean. -/
theorem isSNormEuclidean_of_absDiscr_lt_three_mul_sq {d q : ℕ} [NeZero d] (hsf : Squarefree d)
    (hD : absDiscr d < 3 * q ^ 2) {S : Finset ℕ} (hS : ∀ p : ℕ, p.Prime → p < q → p ∈ S) :
    IsSNormEuclidean d S := by
  have hq_pos : 0 < q := by
    rcases eq_or_ne q 0 with rfl | hq0
    · exact absurd hD (by simp)
    · exact Nat.pos_of_ne_zero hq0
  refine isSNormEuclidean_of_primes_lt_natCeil_sqrt_absDiscr_div_three hsf fun p hp hlt ↦ ?_
  apply hS p hp
  have hceil_le : ⌈Real.sqrt (absDiscr d) / Real.sqrt 3⌉₊ ≤ q := by
    rw [Nat.ceil_le, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hle_sq : (absDiscr d : ℝ) ≤ ((q : ℝ) * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hDR : (absDiscr d : ℝ) < 3 * (q : ℝ) ^ 2 := by exact_mod_cast hD
      linarith
    have hsqrt := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  exact hlt.trans_le hceil_le

/-! ### Explicit families of $S$-norm-Euclidean fields -/

private def isSquarefreeUnder200 (n : ℕ) : Bool :=
  0 < n && n < 200 && (List.range 15).all fun k ↦ k < 2 || ¬ (k * k ∣ n)

private lemma squarefree_of_isSquarefreeUnder200 {n : ℕ} (h : isSquarefreeUnder200 n = true) :
    0 < n ∧ Squarefree n := by
  simp only [isSquarefreeUnder200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  refine ⟨h.1.1, fun m hm ↦ ?_⟩
  rcases lt_or_ge m 2 with hm2 | hm2
  · have hm_pos : 0 < m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hm; omega
      · exact Nat.pos_of_ne_zero hm0
    have hm1 : m = 1 := by omega
    subst hm1; exact isUnit_one
  · have hmm_le : m * m ≤ n := Nat.le_of_dvd h.1.1 hm
    have hm15 : m < 15 := by nlinarith [h.1.2]
    rcases h.2 m hm15 with hlt | hndvd
    · omega
    · exact absurd hm hndvd

private def checkDiscrEntry (B d : ℕ) : Bool :=
  isSquarefreeUnder200 d && decide (absDiscr d < B)

private lemma check_list_member {L : List ℕ} {B d : ℕ}
    (hall : L.all (checkDiscrEntry B) = true) (hd : d ∈ L) :
    0 < d ∧ Squarefree d ∧ absDiscr d < B := by
  have h := List.all_eq_true.mp hall d hd
  simp only [checkDiscrEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd_pos, hsf⟩ := squarefree_of_isSquarefreeUnder200 h.1
  exact ⟨hd_pos, hsf, h.2⟩

private lemma primes_lt_two {p : ℕ} (hp : p.Prime) (hlt : p < 2) : p ∈ (∅ : Finset ℕ) :=
  absurd hlt (not_lt_of_ge hp.two_le)

private lemma primes_lt_three {p : ℕ} (hp : p.Prime) (hlt : p < 3) : p ∈ ({2} : Finset ℕ) := by
  have h2 := hp.two_le
  have hp2 : p = 2 := by omega
  subst hp2; simp

private lemma primes_lt_five {p : ℕ} (hp : p.Prime) (hlt : p < 5) : p ∈ ({2, 3} : Finset ℕ) := by
  have h2 := hp.two_le
  interval_cases p
  · simp
  · simp
  · exact absurd hp (by decide)

private lemma primes_lt_seven {p : ℕ} (hp : p.Prime) (hlt : p < 7) :
    p ∈ ({2, 3, 5} : Finset ℕ) := by
  have h2 := hp.two_le
  interval_cases p
  · simp
  · simp
  · exact absurd hp (by decide)
  · simp
  · exact absurd hp (by decide)

/-- Every $d \in \{1, 2, 3, 7, 11\}$ yields a norm-Euclidean ($S = \emptyset$) field
$\mathbb{Q}(\sqrt{-d})$. -/
theorem isSNormEuclidean_empty_of_mem_list {d : ℕ}
    (hd : d ∈ ({1, 2, 3, 7, 11} : Finset ℕ)) : IsSNormEuclidean d ∅ := by
  have hdL : d ∈ ([1, 2, 3, 7, 11] : List ℕ) := by simpa using hd
  obtain ⟨hd_pos, hsf, hD⟩ := check_list_member (B := 3 * 2 ^ 2) (by decide) hdL
  have : NeZero d := ⟨hd_pos.ne'⟩
  exact isSNormEuclidean_of_absDiscr_lt_three_mul_sq hsf hD fun _ hp hlt ↦ primes_lt_two hp hlt

/-- Every $d \in \{1, 2, 3, 5, 6, 7, 11, 15, 19, 23\}$ yields a $\{2\}$-norm-Euclidean field
$\mathbb{Q}(\sqrt{-d})$. -/
theorem isSNormEuclidean_two_of_mem_list {d : ℕ}
    (hd : d ∈ ({1, 2, 3, 5, 6, 7, 11, 15, 19, 23} : Finset ℕ)) :
    IsSNormEuclidean d {2} := by
  have hdL : d ∈ ([1, 2, 3, 5, 6, 7, 11, 15, 19, 23] : List ℕ) := by simpa using hd
  obtain ⟨hd_pos, hsf, hD⟩ := check_list_member (B := 3 * 3 ^ 2) (by decide) hdL
  have : NeZero d := ⟨hd_pos.ne'⟩
  exact isSNormEuclidean_of_absDiscr_lt_three_mul_sq hsf hD fun _ hp hlt ↦ primes_lt_three hp hlt

/-- Every $d$ in the 24-element list for $S = \{2, 3\}$ yields a $\{2, 3\}$-norm-Euclidean field
$\mathbb{Q}(\sqrt{-d})$. -/
theorem isSNormEuclidean_two_three_of_mem_list {d : ℕ}
    (hd : d ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 23, 31, 35, 39, 43, 47, 51, 55, 59,
      67, 71} : Finset ℕ)) :
    IsSNormEuclidean d {2, 3} := by
  have hdL : d ∈ ([1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 23, 31, 35, 39, 43, 47, 51, 55,
      59, 67, 71] : List ℕ) := by simpa using hd
  obtain ⟨hd_pos, hsf, hD⟩ := check_list_member (B := 3 * 5 ^ 2) (by decide) hdL
  have : NeZero d := ⟨hd_pos.ne'⟩
  exact isSNormEuclidean_of_absDiscr_lt_three_mul_sq hsf hD fun _ hp hlt ↦ primes_lt_five hp hlt

/-- Every $d$ in the 46-element list for $S = \{2, 3, 5\}$ yields a $\{2, 3, 5\}$-norm-Euclidean
field $\mathbb{Q}(\sqrt{-d})$. -/
theorem isSNormEuclidean_two_three_five_of_mem_list {d : ℕ}
    (hd : d ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34,
      35, 39, 43, 47, 51, 55, 59, 67, 71, 79, 83, 87, 91, 95, 103, 107, 111, 115, 119, 123, 127,
      131, 139, 143} : Finset ℕ)) :
    IsSNormEuclidean d {2, 3, 5} := by
  have hdL : d ∈ ([1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33,
      34, 35, 39, 43, 47, 51, 55, 59, 67, 71, 79, 83, 87, 91, 95, 103, 107, 111, 115, 119, 123,
      127, 131, 139, 143] : List ℕ) := by simpa using hd
  obtain ⟨hd_pos, hsf, hD⟩ := check_list_member (B := 3 * 7 ^ 2) (by decide) hdL
  have : NeZero d := ⟨hd_pos.ne'⟩
  exact isSNormEuclidean_of_absDiscr_lt_three_mul_sq hsf hD fun _ hp hlt ↦ primes_lt_seven hp hlt

/-! ### Worked examples: $d = 5$, $d = 67$, and $d = 163$ -/

/-- $\mathbb{Q}(\sqrt{-5})$ is $\{2\}$-norm-Euclidean. -/
theorem isSNormEuclidean_five_two : IsSNormEuclidean 5 {2} :=
  isSNormEuclidean_two_of_mem_list (by simp)

/-- $\mathbb{Q}(\sqrt{-5})$ is not norm-Euclidean ($S = \emptyset$). -/
theorem not_isSNormEuclidean_five_empty : ¬ IsSNormEuclidean 5 ∅ := by
  intro h
  rw [isSNormEuclidean_iff] at h
  let ξ : QuadraticAlgebra ℚ (-((5 : ℕ) : ℚ)) 0 := ⟨1 / 2, 1 / 2⟩
  obtain ⟨γ, hγ, hlt⟩ := h ξ
  rw [mem_sIntSubring_iff] at hγ
  rcases hγ with ⟨a, b, c, hc, rfl⟩
  rw [mem_sProdSubmonoid_empty_iff.mp hc] at hlt
  simp only [Nat.cast_one, div_one, sNorm_empty] at hlt
  have hw : intGen 5 = ω := intGen_of_neg_mod_four_ne_one (by decide)
  rw [hw, norm_eq_re_sq_add_im_sq] at hlt
  have hre :
      (ξ - ((a : QuadraticAlgebra ℚ (-((5 : ℕ) : ℚ)) 0) +
        (b : QuadraticAlgebra ℚ (-((5 : ℕ) : ℚ)) 0) * ω)).re = 1 / 2 - (a : ℚ) := by
    simp only [ξ, re_sub, re_add, re_mul, re_intCast, im_intCast, re_omega, im_omega]; ring
  have him :
      (ξ - ((a : QuadraticAlgebra ℚ (-((5 : ℕ) : ℚ)) 0) +
        (b : QuadraticAlgebra ℚ (-((5 : ℕ) : ℚ)) 0) * ω)).im = 1 / 2 - (b : ℚ) := by
    simp only [ξ, im_sub, im_add, im_mul, re_intCast, im_intCast, re_omega, im_omega]; ring
  rw [hre, him] at hlt
  have h5Q : (((5 : ℕ) : ℚ)) = 5 := by norm_num
  have hre_nn : 0 ≤ (1 / 2 - (a : ℚ)) ^ 2 := sq_nonneg _
  have him_lt : (((5 : ℕ) : ℚ)) * (1 / 2 - (b : ℚ)) ^ 2 < 1 := by linarith
  rw [h5Q] at him_lt
  have h4Z : 5 * (1 - 2 * b) ^ 2 < 4 := by
    have h4Q : 5 * (1 - 2 * (b : ℚ)) ^ 2 < 4 := by linarith
    exact_mod_cast h4Q
  have hb_abs : 1 ≤ |1 - 2 * b| := by
    have : 1 - 2 * b ≠ 0 := by omega
    exact Int.one_le_abs this
  have hb_sq : 1 ≤ (1 - 2 * b) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) hb_abs 2
    rwa [one_pow, sq_abs] at this
  linarith

/-- Explicit 7-interval covering list $[(j, k)]$ of $[0, 1]$ for $K = \mathbb{Q}(\sqrt{-67})$ and
$S = \{2, 3\}$. -/
def sixtySevenCoverIntervals : List (ℕ × ℕ) :=
  [(0, 1), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (1, 1)]

/-- Every $y \in [0, 1]$ belongs to `projectedInterval 67 jk.1 jk.2` for one of the seven pairs in
`sixtySevenCoverIntervals`. -/
theorem unitInterval_subset_sixtySevenCoverIntervals :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      ∃ jk ∈ sixtySevenCoverIntervals, y ∈ projectedInterval 67 jk.1 jk.2 := by
  intro y hy0 hy1
  have hD : (absDiscr 67 : ℝ) = 67 := by
    have : absDiscr 67 = 67 := absDiscr_of_neg_mod_four_eq_one (by decide)
    exact_mod_cast this
  set r : ℝ := Real.sqrt (3 / 67)
  have hr_eq : Real.sqrt (3 / (absDiscr 67 : ℝ)) = r := by rw [hD]
  have hr_gt : (1 / 5 : ℝ) < r := by
    have h1 : (1 / 5 : ℝ) ^ 2 < 3 / 67 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  by_cases h1 : y ≤ (1 : ℝ) / 5
  · refine ⟨(0, 1), by simp [sixtySevenCoverIntervals], ?_⟩
    rw [mem_projectedInterval_iff, hr_eq]; norm_num; constructor <;> linarith
  · by_cases h2 : y ≤ (29 : ℝ) / 100
    · refine ⟨(1, 4), by simp [sixtySevenCoverIntervals], ?_⟩
      rw [mem_projectedInterval_iff, hr_eq]; norm_num; constructor <;> linarith
    · by_cases h3 : y ≤ (2 : ℝ) / 5
      · refine ⟨(1, 3), by simp [sixtySevenCoverIntervals], ?_⟩
        rw [mem_projectedInterval_iff, hr_eq]; norm_num; constructor <;> linarith
      · by_cases h4 : y ≤ (3 : ℝ) / 5
        · refine ⟨(1, 2), by simp [sixtySevenCoverIntervals], ?_⟩
          rw [mem_projectedInterval_iff, hr_eq]; norm_num; constructor <;> linarith
        · by_cases h5 : y ≤ (71 : ℝ) / 100
          · refine ⟨(2, 3), by simp [sixtySevenCoverIntervals], ?_⟩
            rw [mem_projectedInterval_iff, hr_eq]; norm_num; constructor <;> linarith
          · by_cases h6 : y ≤ (4 : ℝ) / 5
            · refine ⟨(3, 4), by simp [sixtySevenCoverIntervals], ?_⟩
              rw [mem_projectedInterval_iff, hr_eq]; norm_num; constructor <;> linarith
            · refine ⟨(1, 1), by simp [sixtySevenCoverIntervals], ?_⟩
              rw [mem_projectedInterval_iff, hr_eq]; norm_num; constructor <;> linarith

/-- $\mathbb{Q}(\sqrt{-67})$ is $\{2, 3\}$-norm-Euclidean, proved directly from the 7-interval
covering `sixtySevenCoverIntervals`. -/
theorem isSNormEuclidean_sixtySeven_two_three : IsSNormEuclidean 67 {2, 3} := by
  have hsf : Squarefree 67 := (squarefree_of_isSquarefreeUnder200 (by decide)).2
  refine isSNormEuclidean_of_rat_unitInterval_subset_iUnion_coprime_projectedInterval hsf
    fun y hy0 hy1 ↦ ?_
  obtain ⟨jk, hmem, hy⟩ := unitInterval_subset_sixtySevenCoverIntervals (y : ℝ)
    (by exact_mod_cast hy0) (by exact_mod_cast hy1)
  have h2 : (2 : ℕ) ∈ sProdSubmonoid {2, 3} :=
    mem_sProdSubmonoid_of_mem (by simp) Nat.prime_two
  have h3 : (3 : ℕ) ∈ sProdSubmonoid {2, 3} :=
    mem_sProdSubmonoid_of_mem (by simp) Nat.prime_three
  have h4 : (4 : ℕ) ∈ sProdSubmonoid {2, 3} := by
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this]; exact mul_mem h2 h2
  simp only [sixtySevenCoverIntervals, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, one_mem _, 0, by decide, by decide, hy⟩
  · exact ⟨4, h4, 1, by decide, by decide, hy⟩
  · exact ⟨3, h3, 1, by decide, by decide, hy⟩
  · exact ⟨2, h2, 1, by decide, by decide, hy⟩
  · exact ⟨3, h3, 2, by decide, by decide, hy⟩
  · exact ⟨4, h4, 3, by decide, by decide, hy⟩
  · exact ⟨1, one_mem _, 1, by decide, by decide, hy⟩

/-- $\mathbb{Q}(\sqrt{-163})$ is $\{2, 3, 5, 7\}$-norm-Euclidean. -/
theorem isSNormEuclidean_163_two_three_five_seven : IsSNormEuclidean 163 {2, 3, 5, 7} := by
  have hsf : Squarefree 163 := (squarefree_of_isSquarefreeUnder200 (by decide)).2
  have hD : absDiscr 163 < 3 * 11 ^ 2 := by decide
  refine isSNormEuclidean_of_absDiscr_lt_three_mul_sq hsf hD fun p hp hlt ↦ ?_
  have h2 := hp.two_le
  interval_cases p
  · simp
  · simp
  · exact absurd hp (by decide)
  · simp
  · exact absurd hp (by decide)
  · simp
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

/-- $\mathbb{Q}(\sqrt{-163})$ is not norm-Euclidean ($S = \emptyset$). -/
theorem not_isSNormEuclidean_163_empty : ¬ IsSNormEuclidean 163 ∅ := by
  intro h
  rw [isSNormEuclidean_iff] at h
  let ξ : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0 := ⟨1 / 4, 1 / 4⟩
  obtain ⟨γ, hγ, hlt⟩ := h ξ
  rw [mem_sIntSubring_iff] at hγ
  rcases hγ with ⟨a, b, c, hc, rfl⟩
  rw [mem_sProdSubmonoid_empty_iff.mp hc] at hlt
  simp only [Nat.cast_one, div_one, sNorm_empty] at hlt
  have hw : intGen 163 = ⟨1 / 2, 1 / 2⟩ := by
    rw [intGen_def]; simp [show (-(163 : ℤ)) % 4 = 1 by decide]
  have him : (ξ - ((a : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) +
      (b : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) * intGen 163)).im =
      (1 - 2 * (b : ℚ)) / 4 := by
    rw [hw]
    simp only [ξ, im_sub, im_add, im_mul, re_intCast, im_intCast]
    ring
  rw [norm_eq_re_sq_add_im_sq, him] at hlt
  have hre_sq : 0 ≤ (ξ - ((a : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) +
      (b : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) * intGen 163)).re ^ 2 :=
    sq_nonneg _
  have h163Q : (((163 : ℕ) : ℚ)) = 163 := by norm_num
  have him_lt' : (((163 : ℕ) : ℚ)) * ((1 - 2 * (b : ℚ)) / 4) ^ 2 < 1 := by linarith
  rw [h163Q] at him_lt'
  have h16 : 163 * (1 - 2 * (b : ℚ)) ^ 2 < 16 := by linarith
  have h16Z : 163 * (1 - 2 * b) ^ 2 < 16 := by exact_mod_cast h16
  have hb_abs : 1 ≤ |1 - 2 * b| := by
    have : 1 - 2 * b ≠ 0 := by omega
    exact Int.one_le_abs this
  have hb_sq : 1 ≤ (1 - 2 * b) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) hb_abs 2
    rwa [one_pow, sq_abs] at this
  linarith

private lemma inv_ratCast_nat_eq (d : ℕ) [NeZero d] {n : ℕ} (hn : n ≠ 0) :
    ((1 / (n : ℚ) : ℚ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) =
      ((n : QuadraticAlgebra ℚ (-(d : ℚ)) 0))⁻¹ := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  apply eq_inv_of_mul_eq_one_right
  have hmul : (n : QuadraticAlgebra ℚ (-(d : ℚ)) 0) *
      ((1 / (n : ℚ) : ℚ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) =
      (((n : ℚ) * (1 / (n : ℚ)) : ℚ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) := by
    push_cast; rfl
  rw [hmul, mul_one_div_cancel hnQ, Rat.cast_one]

/-- Discrepancy witness for $K = \mathbb{Q}(\sqrt{-163})$ and $S = \{2, 3, 5, 7\}$: $1 / 7$ belongs
to `sIntSubring 163 {2, 3, 5, 7}` but not to $\mathbb{Z}[w, 1 / 120]$. -/
theorem one_seventh_mem_sIntSubring_163_and_notMem_closure_120 :
    ((1 / 7 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) ∈ sIntSubring 163 {2, 3, 5, 7} ∧
      ((1 / 7 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) ∉
        Subring.closure
          {intGen 163, ((1 / 120 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0)} := by
  have h7_mem : (7 : ℕ) ∈ sProdSubmonoid {2, 3, 5, 7} :=
    mem_sProdSubmonoid_of_mem (by simp) (by decide)
  have h17_eq : ((1 / 7 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) =
      ((7 : ℕ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0)⁻¹ :=
    inv_ratCast_nat_eq 163 (n := 7) (by decide)
  refine ⟨h17_eq ▸ inv_natCast_mem_sIntSubring h7_mem, fun hcl ↦ ?_⟩
  have hsub : Subring.closure
      {intGen 163, ((1 / 120 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0)} ≤
      sIntSubring 163 {2, 3, 5} := by
    rw [Subring.closure_le]
    rintro x (rfl | rfl)
    · exact intGen_mem_sIntSubring 163 {2, 3, 5}
    · have h120 : (120 : ℕ) ∈ sProdSubmonoid {2, 3, 5} := by
        rw [mem_sProdSubmonoid_iff]
        refine ⟨by decide, fun p hp hdiv ↦ ?_⟩
        by_contra hpS
        have hp_ge7 : 7 ≤ p := by
          by_contra hlt7
          push Not at hlt7
          exact hpS (primes_lt_seven hp hlt7)
        have h120_eq : 120 = 2 ^ 3 * 3 * 5 := rfl
        rw [h120_eq] at hdiv
        rcases hp.dvd_mul.mp hdiv with h1 | h5
        · rcases hp.dvd_mul.mp h1 with h2 | h3
          · have := hp.dvd_of_dvd_pow h2
            have := Nat.le_of_dvd (by decide) this; omega
          · have := Nat.le_of_dvd (by decide) h3; omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      have h120_inv : ((1 / 120 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) =
          ((120 : ℕ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0)⁻¹ :=
        inv_ratCast_nat_eq 163 (n := 120) (by decide)
      exact h120_inv ▸ inv_natCast_mem_sIntSubring h120
  have hmem235 := hsub hcl
  rw [mem_sIntSubring_iff] at hmem235
  rcases hmem235 with ⟨a, b, c, hc, heq⟩
  have hx := congrArg (coordX 163) heq
  have hcast : ((a : ℤ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) +
      ((b : ℤ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) * intGen 163 =
      (((a : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) +
        ((b : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) * intGen 163) := by norm_cast
  have hx_lhs : coordX 163 ((1 / 7 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) = 1 / 7 := by
    have : ((1 / 7 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) =
        ((1 / 7 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) +
          ((0 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0) * intGen 163 := by
      rw [Rat.cast_zero, zero_mul, add_zero]
    rw [this, coordX_add_mul_intGen]
  rw [hx_lhs, coordX_div_natCast, hcast, coordX_add_mul_intGen] at hx
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_mem_sProdSubmonoid hc)
  have hcrossQ : (c : ℚ) = 7 * (a : ℚ) := by field_simp [hc0] at hx; linarith
  have hcrossZ : (c : ℤ) = 7 * a := by exact_mod_cast hcrossQ
  have h7_dvd_c : 7 ∣ c := by
    have : (7 : ℤ) ∣ (c : ℤ) := ⟨a, hcrossZ⟩
    exact Int.natCast_dvd_natCast.mp this
  have h7_mem_235 : 7 ∈ ({2, 3, 5} : Finset ℕ) :=
    (mem_sProdSubmonoid_iff.mp hc).2 7 (by decide) h7_dvd_c
  simp at h7_mem_235

/-- Repaired generator presentation for $K = \mathbb{Q}(\sqrt{-163})$ and $S = \{2, 3, 5, 7\}$:
$\mathcal{O}_S = \mathbb{Z}[w, 1 / 210]$. -/
theorem sIntSubring_163_eq_closure_210 :
    sIntSubring 163 {2, 3, 5, 7} =
      Subring.closure
        {intGen 163, ((1 / 210 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0)} := by
  let K := QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0
  let R := Subring.closure {intGen 163, ((1 / 210 : ℚ) : K)}
  have h1210_eq : ((1 / 210 : ℚ) : K) = (((210 : ℕ) : K))⁻¹ := by
    have hq : (1 / 210 : ℚ) = 1 / ((210 : ℕ) : ℚ) := by norm_num
    rw [hq, inv_ratCast_nat_eq 163 (n := 210) (by decide)]
  have h210_inv_R : (((210 : ℕ) : K))⁻¹ ∈ R := by
    rw [← h1210_eq]
    exact Subring.subset_closure (by simp)
  have hw_R : intGen 163 ∈ R := Subring.subset_closure (by simp)
  apply le_antisymm
  · intro α hα
    rw [mem_sIntSubring_iff] at hα
    rcases hα with ⟨a, b, c, hc, rfl⟩
    have hnum_R : ((a : K) + (b : K) * intGen 163) ∈ R :=
      add_mem (intCast_mem R a) (mul_mem (intCast_mem R b) hw_R)
    have hc_inv_R : (((c : ℕ) : K))⁻¹ ∈ R := by
      induction hc using Submonoid.closure_induction with
      | mem p hp =>
        rcases hp with ⟨hpS, hp_prime⟩
        have hmul_mem : ∀ m : ℕ, p * m = 210 → (((p : ℕ) : K))⁻¹ ∈ R := by
          intro m hpm
          have heq : (((p : ℕ) : K))⁻¹ = ((m : ℕ) : K) * (((210 : ℕ) : K))⁻¹ := by
            have hp0 : ((p : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
            apply mul_left_cancel₀ hp0
            rw [mul_inv_cancel₀ hp0, ← mul_assoc, ← Nat.cast_mul, hpm,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by decide : 210 ≠ 0))]
          rw [heq]
          exact mul_mem (natCast_mem R m) h210_inv_R
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · exact hmul_mem 105 rfl
        · exact hmul_mem 70 rfl
        · exact hmul_mem 42 rfl
        · exact hmul_mem 30 rfl
      | one => simp [one_mem R]
      | mul x y _ _ ihx ihy =>
        rw [Nat.cast_mul, mul_inv_rev]
        exact mul_mem ihy ihx
    rw [div_eq_mul_inv]
    exact mul_mem hnum_R hc_inv_R
  · rw [Subring.closure_le]
    rintro x (rfl | rfl)
    · exact intGen_mem_sIntSubring 163 {2, 3, 5, 7}
    · rw [h1210_eq]
      have h210 : (210 : ℕ) ∈ sProdSubmonoid {2, 3, 5, 7} := by
        have h210_eq : (210 : ℕ) = 2 * 3 * 5 * 7 := rfl
        rw [h210_eq]
        exact mul_mem (mul_mem (mul_mem
          (mem_sProdSubmonoid_of_mem (by simp) Nat.prime_two)
          (mem_sProdSubmonoid_of_mem (by simp) Nat.prime_three))
          (mem_sProdSubmonoid_of_mem (by simp) (by decide)))
          (mem_sProdSubmonoid_of_mem (by simp) (by decide))
      exact inv_natCast_mem_sIntSubring h210

/-- Repaired radical-generator presentation for $K = \mathbb{Q}(\sqrt{-163})$ and
$S = \{2, 3, 5, 7\}$: $\mathcal{O}_S = \mathbb{Z}[\sqrt{-163}, 1 / 210]$. -/
theorem sIntSubring_163_eq_closure_omega_210 :
    sIntSubring 163 {2, 3, 5, 7} =
      Subring.closure
        {(ω : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0),
          ((1 / 210 : ℚ) : QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0)} := by
  rw [sIntSubring_163_eq_closure_210]
  let K := QuadraticAlgebra ℚ (-((163 : ℕ) : ℚ)) 0
  let R₁ := Subring.closure {intGen 163, ((1 / 210 : ℚ) : K)}
  let R₂ := Subring.closure {(ω : K), ((1 / 210 : ℚ) : K)}
  have hw_eq : intGen 163 = (1 + ω) / 2 := intGen_of_neg_mod_four_eq_one (by decide)
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro x (rfl | rfl)
    · have hhalf_eq : ((2 : K))⁻¹ = (105 : K) * ((1 / 210 : ℚ) : K) := by
        have hmul : (2 : K) * ((105 : K) * ((1 / 210 : ℚ) : K)) = 1 := by
          have : (2 : K) * ((105 : K) * ((1 / 210 : ℚ) : K)) =
              (((2 * 105 * (1 / 210) : ℚ) : K)) := by push_cast; ring
          rw [this]; norm_num
        exact (eq_inv_of_mul_eq_one_right hmul).symm
      have hhalf_R₂ : ((2 : K))⁻¹ ∈ R₂ := by
        rw [hhalf_eq]
        exact mul_mem (natCast_mem R₂ 105) (Subring.subset_closure (by simp))
      rw [hw_eq, div_eq_mul_inv]
      exact mul_mem (add_mem (one_mem R₂) (Subring.subset_closure (by simp))) hhalf_R₂
    · exact Subring.subset_closure (by simp)
  · rw [Subring.closure_le]
    rintro x (rfl | rfl)
    · have hω_eq : (ω : K) = 2 * intGen 163 - 1 := by
        rw [hw_eq]
        have h2 : (2 : K) ≠ 0 := by norm_num
        rw [mul_div_cancel₀ _ h2]; ring
      rw [hω_eq]
      exact sub_mem (mul_mem (natCast_mem R₁ 2) (Subring.subset_closure (by simp))) (one_mem R₁)
    · exact Subring.subset_closure (by simp)

end Papers.arxiv_2203_15223
