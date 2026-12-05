module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01095.Basic
public import Papers.arxiv_2212_01095.BauerMuir
public import Papers.arxiv_2212_01095.PolygammaValues
public import Papers.arxiv_2212_01095.ZetaFamilies

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Tactic.ComputeDegree

/-!
# Shifted Polygamma and $L$-Value Continued Fractions

Shifted continued-fraction families for the trigamma function $\psi'(z)$ and tetragamma function
$\psi''(z)$ for all real $z > 1 / 2 - k$ away from nonpositive integer poles, infinite
$k$-parameter polynomial continued-fraction families at rational arguments with $\varphi(m) \le 2$,
and all $12$ simplified continued fractions for linear combinations of $\zeta(2)$, $G$, $G_3$,
$\zeta(3)$, and $\pi^3 / \sqrt{3}$, for Henri Cohen, *Elementary Continued Fractions for Linear
Combinations of Zeta and $L$ Values* (`arXiv:2212.01095v1`), formalized under standard Lean axioms.

## Main declarations

- `polyCF_const_equiv_convs`, `convergesTo_polyCF_const_equiv_iff`,
  `ConvergesTo.polyCF_scale_equiv`: constant-tail equivalence transformations and scaled scalar
  multiplication on `polyCF` (reusing `polyCF_mul_dens` and `ConvergesTo.polyCF_mul_scale` from
  `ZetaFamilies`).
- `polygamma_one_eq_add_one_add_inv_sq`, `polygamma_one_eq_add_nat_add_sum`, `trigammaShiftedCF`,
  `hasBidegreeAtMost_trigammaShiftedCF`, `convergesTo_trigammaShiftedCF`: shifted trigamma
  recurrences and bidegree-$(1, 4)$ continued fractions for $\psi'(z)$ on $z > 1 / 2 - k$.
- `convergesTo_eight_zeta_two_sub_nine_g3_family` through
  `convergesTo_eight_zeta_two_add_fifteen_g3_family`, and `convergesTo_eight_zeta_two_sub_nine_g3`
  through `convergesTo_eight_zeta_two_add_fifteen_g3` (with `hasBidegreeAtMost_*`): infinite
  $k$-parameter families and the $6$ concrete bidegree-$(1, 4)$ continued fractions for
  $8\zeta(2) \pm 9G_3$, $3\zeta(2) \pm 4G$, and $8\zeta(2) \pm 15G_3$.
- `polygamma_two_eq_add_one_sub_two_div_cube`, `polygamma_two_eq_add_nat_sub_two_mul_sum`,
  `tetragammaShiftedCF`, `hasBidegreeAtMost_tetragammaShiftedCF`,
  `convergesTo_tetragammaShiftedCF`: shifted tetragamma recurrences and bidegree-$(3, 6)$ continued
  fractions for $\psi''(z)$ on $z > 1 / 2 - k$.
- `convergesTo_thirty_nine_zeta_three_sub_two_pi_cube_div_sqrt_three_family` through
  `convergesTo_ninety_one_zeta_three_add_six_pi_cube_div_sqrt_three_family`, and
  `convergesTo_thirty_nine_zeta_three_sub_two_pi_cube_div_sqrt_three` through
  `convergesTo_ninety_one_zeta_three_add_six_pi_cube_div_sqrt_three` (with `hasBidegreeAtMost_*`):
  infinite $k$-parameter families and the $6$ concrete bidegree-$(3, 6)$ continued fractions for
  $39\zeta(3) \pm 2\pi^3 / \sqrt{3}$, $28\zeta(3) \pm \pi^3$, and
  $91\zeta(3) \pm 6\pi^3 / \sqrt{3}$.

## Source correspondence

- `main.tex` lines 418–426 (shifted $\psi'(z)$ continued fractions and rational $k$-families):
  `polygamma_one_eq_add_one_add_inv_sq`, `polygamma_one_eq_add_nat_add_sum`, `trigammaShiftedCF`,
  `hasBidegreeAtMost_trigammaShiftedCF`, `convergesTo_trigammaShiftedCF`, and the six
  `*_zeta_two_*_family` theorems.
- `main.tex` lines 428–433 (six simplified continued fractions for $8\zeta(2) \pm 9G_3$,
  $3\zeta(2) \pm 4G$, and $8\zeta(2) \pm 15G_3$): `convergesTo_eight_zeta_two_sub_nine_g3` through
  `convergesTo_eight_zeta_two_add_fifteen_g3` and their `hasBidegreeAtMost_*` bounds.
- `main.tex` lines 439–447 (shifted $\psi''(z)$ continued fractions and rational $k$-families):
  `polygamma_two_eq_add_one_sub_two_div_cube`, `polygamma_two_eq_add_nat_sub_two_mul_sum`,
  `tetragammaShiftedCF`, `hasBidegreeAtMost_tetragammaShiftedCF`,
  `convergesTo_tetragammaShiftedCF`, and the six `*_zeta_three_*_family` theorems.
- `main.tex` lines 449–455 (six simplified continued fractions for
  $39\zeta(3) \pm 2\pi^3 / \sqrt{3}$, $28\zeta(3) \pm \pi^3$, and
  $91\zeta(3) \pm 6\pi^3 / \sqrt{3}$):
  `convergesTo_thirty_nine_zeta_three_sub_two_pi_cube_div_sqrt_three` through
  `convergesTo_ninety_one_zeta_three_add_six_pi_cube_div_sqrt_three` and their
  `hasBidegreeAtMost_*` bounds.

## Formalization Notes

None.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2212_01095

/-! ### 1. Constant-Tail Equivalence for `polyCF` -/

section PolyCFScaling

/-- Constant-tail equivalence transformation on `polyCF`: multiplying $A$ by $r$, $b_0$ by $r$,
and $B$ by $r^2$ ($r \neq 0$) leaves the sequence of convergents identically unchanged. -/
theorem polyCF_const_equiv_convs {K : Type*} [Field K] (a₀ : K) (A : Polynomial K) (b₀ : K)
    (B : Polynomial K) {r : K} (hr : r ≠ 0) :
    (polyCF a₀ (C r * A) (r * b₀) (C (r ^ 2) * B)).convs = (polyCF a₀ A b₀ B).convs := by
  let a : ℕ → K := fun n ↦ if n = 0 then a₀ else A.eval (n : K)
  let b : ℕ → K := fun n ↦ if n = 0 then b₀ else B.eval (n : K)
  let rSeq : ℕ → K := fun n ↦ if n = 0 then 1 else r
  have hbase : polyCF a₀ A b₀ B = cohenCF a b := by rw [polyCF_def, seqCF_def]
  have htrans : polyCF a₀ (C r * A) (r * b₀) (C (r ^ 2) * B) = equivTransformCF a b rSeq := by
    rw [polyCF_def, seqCF_def, equivTransformCF_def]
    refine cohenCF_congr (fun n ↦ ?_) (fun n ↦ ?_)
    · rcases n with _ | m <;> simp [a, rSeq]
    · rcases n with _ | m <;> simp [b, rSeq, sq]
  rw [htrans, hbase]
  exact equivTransformCF_convs a b rfl fun n hn ↦ by simp [rSeq, Nat.ne_of_gt hn, hr]

/-- Invariance of `ConvergesTo` for `polyCF` under a nonzero constant-tail equivalence multiplier
$r \neq 0$. -/
theorem convergesTo_polyCF_const_equiv_iff {K : Type*} [Field K] [TopologicalSpace K]
    (a₀ : K) (A : Polynomial K) (b₀ : K) (B : Polynomial K) {r : K} (hr : r ≠ 0) {S : K} :
    ConvergesTo (polyCF a₀ (C r * A) (r * b₀) (C (r ^ 2) * B)) S ↔
      ConvergesTo (polyCF a₀ A b₀ B) S := by
  rw [convergesTo_iff, convergesTo_iff, polyCF_const_equiv_convs a₀ A b₀ B hr]

/-- Combined scalar-limit multiplication by `c` and constant-tail equivalence transformation by
`r ≠ 0` on `polyCF`. -/
theorem ConvergesTo.polyCF_scale_equiv {K : Type*} [Field K] [TopologicalSpace K] [ContinuousMul K]
    (c : K) {r : K} (hr : r ≠ 0) {a₀ : K} {A : Polynomial K} {b₀ : K} {B : Polynomial K} {S : K}
    (hg : ConvergesTo (polyCF a₀ A b₀ B) S) :
    ConvergesTo (polyCF (c * a₀) (C r * A) (r * (c * b₀)) (C (r ^ 2) * B)) (c * S) :=
  (convergesTo_polyCF_const_equiv_iff (c * a₀) A (c * b₀) B hr).mpr (hg.polyCF_mul_scale c)

end PolyCFScaling

/-! ### 2. Shifted Trigamma $\psi'(z)$ Continued Fractions and Rational Families -/

private lemma forall_add_nat_ne_zero_of_gt_half_sub {z : ℝ} {k : ℕ} (hz : 1 / 2 - (k : ℝ) < z)
    (hpole : ∀ j < k, z + (j : ℝ) ≠ 0) (n : ℕ) : z + (n : ℝ) ≠ 0 := by
  by_cases hnk : n < k
  · exact hpole n hnk
  · have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_not_gt hnk
    linarith

/-- One-step trigamma recurrence $\psi'(z) = \psi'(z + 1) + 1 / z^2$ away from nonpositive integer
poles. -/
theorem polygamma_one_eq_add_one_add_inv_sq {z : ℝ} (hz : ∀ n : ℕ, z + (n : ℝ) ≠ 0) :
    Real.polygamma 1 z = Real.polygamma 1 (z + 1) + 1 / z ^ 2 := by
  have h := Real.polygamma_add_one (le_rfl : 1 ≤ 1) hz
  norm_num [Nat.factorial] at h
  linear_combination -h

/-- $k$-step trigamma shift $\psi'(z) = \psi'(z + k) + \sum_{j = 0}^{k - 1} 1 / (z + j)^2$ for
$z > 1 / 2 - k$ away from the poles $z + j = 0$ ($0 \le j < k$). -/
theorem polygamma_one_eq_add_nat_add_sum {z : ℝ} {k : ℕ} (hz : 1 / 2 - (k : ℝ) < z)
    (hpole : ∀ j < k, z + (j : ℝ) ≠ 0) :
    Real.polygamma 1 z =
      Real.polygamma 1 (z + (k : ℝ)) + ∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 2 := by
  have h := Real.polygamma_add_nat (le_rfl : 1 ≤ 1)
    (forall_add_nat_ne_zero_of_gt_half_sub hz hpole) k
  have hsum : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ 1 * (Nat.factorial 1 : ℝ) / (z + (j : ℝ)) ^ 2) =
      -∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by norm_num [Nat.factorial]; ring
  rw [show 1 + 1 = 2 from rfl, hsum] at h
  linear_combination -h

/-- The $k$-shifted continued fraction
`[[∑_{0 ≤ j < k} 1 / (z + j)^2, (2z + 2k - 1)(2n - 1)], [2, n^4]]` for $\psi'(z)$. -/
noncomputable def trigammaShiftedCF (z : ℝ) (k : ℕ) : GenContFract ℝ :=
  polyCF (∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 2)
    (C (2 * z + 2 * (k : ℝ) - 1) * (2 * X - 1)) 2 (X ^ 4)

/-- Definitional unfolding of `trigammaShiftedCF`. -/
theorem trigammaShiftedCF_def (z : ℝ) (k : ℕ) :
    trigammaShiftedCF z k =
      polyCF (∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 2)
        (C (2 * z + 2 * (k : ℝ) - 1) * (2 * X - 1)) 2 (X ^ 4) := by rfl

/-- At $k = 0$, `trigammaShiftedCF z 0` coincides with `trigammaBaseCF z`. -/
@[simp, grind =]
theorem trigammaShiftedCF_zero (z : ℝ) : trigammaShiftedCF z 0 = trigammaBaseCF z := by
  simp [trigammaShiftedCF_def, trigammaBaseCF_def]

/-- `trigammaShiftedCF z k` has polynomial bidegree at most `(1, 4)`. -/
theorem hasBidegreeAtMost_trigammaShiftedCF (z : ℝ) (k : ℕ) :
    HasBidegreeAtMost (trigammaShiftedCF z k) 1 4 := by
  rw [trigammaShiftedCF_def]
  refine hasBidegreeAtMost_polyCF _ 2 ?_ (by compute_degree!)
  exact natDegree_mul_le.trans (by simp only [natDegree_C, zero_add]; compute_degree!)

/-- For every $z > 1 / 2 - k$ with $z + j \neq 0$ for $0 \le j < k$, `trigammaShiftedCF z k`
converges to $\psi'(z)$ (`Real.polygamma 1 z`). -/
theorem convergesTo_trigammaShiftedCF {z : ℝ} {k : ℕ} (hz : 1 / 2 - (k : ℝ) < z)
    (hpole : ∀ j < k, z + (j : ℝ) ≠ 0) :
    ConvergesTo (trigammaShiftedCF z k) (Real.polygamma 1 z) := by
  have hzk : 1 / 2 < z + (k : ℝ) := by linarith
  have hbase := convergesTo_trigammaBaseCF hzk
  have hdens : ∀ᶠ n in atTop, (trigammaBaseCF (z + (k : ℝ))).dens n ≠ 0 :=
    Eventually.of_forall fun n ↦ (trigammaBaseCF_dens_pos hzk n).ne'
  rw [trigammaBaseCF_def] at hbase hdens
  have hshift := hbase.polyCF_add (∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 2) 0 hdens
  have hcf_eq : polyCF ((∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 2) + 0)
      (C (2 * (z + (k : ℝ)) - 1) * (2 * X - 1)) 2 (X ^ 4) = trigammaShiftedCF z k := by
    rw [trigammaShiftedCF_def, add_zero, show 2 * (z + (k : ℝ)) - 1 = 2 * z + 2 * (k : ℝ) - 1 by
      ring]
  rw [hcf_eq] at hshift
  rw [polygamma_one_eq_add_nat_add_sum hz hpole, add_comm]
  exact hshift

private lemma convergesTo_scaled_trigamma_rat {p q c r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : r ≠ 0) {k : ℕ} (hz : 1 / 2 - (k : ℝ) < p / q)
    {num a₁ b₀' S : ℝ} {B' : Polynomial ℝ}
    (hnum : c * q ^ 2 = num)
    (ha₁ : r * (2 * (p / q) + 2 * (k : ℝ) - 1) = a₁)
    (hb₀ : r * (c * 2) = b₀') (hB : C (r ^ 2) * (X ^ 4 : Polynomial ℝ) = B')
    (hS : c * Real.polygamma 1 (p / q) = S) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, num / (q * (j : ℝ) + p) ^ 2)
        (C a₁ * (2 * X - 1)) b₀' B') S := by
  have hconv := (convergesTo_trigammaShiftedCF hz fun j _ ↦ by positivity).polyCF_scale_equiv c hr
  rw [hS] at hconv
  have ha₀ : c * (∑ j ∈ Finset.range k, 1 / (p / q + (j : ℝ)) ^ 2) =
      ∑ j ∈ Finset.range k, num / (q * (j : ℝ) + p) ^ 2 := by
    rw [← hnum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : q * (j : ℝ) + p ≠ 0 := by positivity
    field_simp [hq.ne', hden]; ring
  have hA : C r * (C (2 * (p / q) + 2 * (k : ℝ) - 1) * (2 * X - 1)) = C a₁ * (2 * X - 1) := by
    rw [← mul_assoc, ← map_mul, ha₁]
  rwa [ha₀, hA, hb₀, hB] at hconv

/-- Infinite $k$-parameter family of polynomial continued fractions for
$8\zeta(2) - 9G_3 = 2\psi'(2/3)$ ($k \ge 0$). -/
theorem convergesTo_eight_zeta_two_sub_nine_g3_family (k : ℕ) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 18 / (3 * (j : ℝ) + 2) ^ 2)
        (C (6 * (k : ℝ) + 1) * (2 * X - 1)) 12 (9 * X ^ 4))
      (8 * cohenZeta 2 - 9 * g3Constant) :=
  convergesTo_scaled_trigamma_rat (p := 2) (q := 3) (c := 2) (r := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by ring) (by norm_num)
    (by norm_num [map_ofNat]) (by rw [polygamma_one_at_two_thirds]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$8\zeta(2) + 9G_3 = 2\psi'(1/3)$ ($k \ge 1$). -/
theorem convergesTo_eight_zeta_two_add_nine_g3_family {k : ℕ} (hk : 1 ≤ k) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 18 / (3 * (j : ℝ) + 1) ^ 2)
        (C (6 * (k : ℝ) - 1) * (2 * X - 1)) 12 (9 * X ^ 4))
      (8 * cohenZeta 2 + 9 * g3Constant) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact convergesTo_scaled_trigamma_rat (p := 1) (q := 3) (c := 2) (r := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by ring) (by norm_num) (by norm_num [map_ofNat])
    (by rw [polygamma_one_at_one_third]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$3\zeta(2) - 4G = \frac{1}{2}\psi'(3/4)$ ($k \ge 0$). -/
theorem convergesTo_three_zeta_two_sub_four_catalan_family (k : ℕ) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 8 / (4 * (j : ℝ) + 3) ^ 2)
        (C (4 * (k : ℝ) + 1) * (2 * X - 1)) 2 (4 * X ^ 4))
      (3 * cohenZeta 2 - 4 * catalanConstant) :=
  convergesTo_scaled_trigamma_rat (p := 3) (q := 4) (c := 1 / 2) (r := 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by ring) (by norm_num)
    (by norm_num [map_ofNat]) (by rw [polygamma_one_at_three_quarters]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$3\zeta(2) + 4G = \frac{1}{2}\psi'(1/4)$ ($k \ge 1$). -/
theorem convergesTo_three_zeta_two_add_four_catalan_family {k : ℕ} (hk : 1 ≤ k) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 8 / (4 * (j : ℝ) + 1) ^ 2)
        (C (4 * (k : ℝ) - 1) * (2 * X - 1)) 2 (4 * X ^ 4))
      (3 * cohenZeta 2 + 4 * catalanConstant) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact convergesTo_scaled_trigamma_rat (p := 1) (q := 4) (c := 1 / 2) (r := 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by ring) (by norm_num) (by norm_num [map_ofNat])
    (by rw [polygamma_one_at_one_quarter]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$8\zeta(2) - 15G_3 = \frac{2}{3}\psi'(5/6)$ ($k \ge 0$). -/
theorem convergesTo_eight_zeta_two_sub_fifteen_g3_family (k : ℕ) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 24 / (6 * (j : ℝ) + 5) ^ 2)
        (C (6 * (k : ℝ) + 2) * (2 * X - 1)) 4 (9 * X ^ 4))
      (8 * cohenZeta 2 - 15 * g3Constant) :=
  convergesTo_scaled_trigamma_rat (p := 5) (q := 6) (c := 2 / 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by ring) (by norm_num)
    (by norm_num [map_ofNat]) (by rw [polygamma_one_at_five_sixths]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$8\zeta(2) + 15G_3 = \frac{2}{3}\psi'(1/6)$ ($k \ge 1$). -/
theorem convergesTo_eight_zeta_two_add_fifteen_g3_family {k : ℕ} (hk : 1 ≤ k) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 24 / (6 * (j : ℝ) + 1) ^ 2)
        (C (6 * (k : ℝ) - 2) * (2 * X - 1)) 4 (9 * X ^ 4))
      (8 * cohenZeta 2 + 15 * g3Constant) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact convergesTo_scaled_trigamma_rat (p := 1) (q := 6) (c := 2 / 3) (r := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by ring) (by norm_num) (by norm_num [map_ofNat])
    (by rw [polygamma_one_at_one_sixth]; ring)

/-! ### 3. Six Concrete Simplified $\zeta(2)$ and $L$-Value Continued Fractions -/

/-- Simplified continued fraction $8\zeta(2) - 9G_3 = [[0, 2n - 1], [12, 9n^4]]$. -/
theorem convergesTo_eight_zeta_two_sub_nine_g3 :
    ConvergesTo (polyCF (0 : ℝ) (2 * X - 1) 12 (9 * X ^ 4))
      (8 * cohenZeta 2 - 9 * g3Constant) := by
  have h := convergesTo_eight_zeta_two_sub_nine_g3_family 0
  have ha₀ : (∑ j ∈ Finset.range 0, 18 / (3 * (j : ℝ) + 2) ^ 2) = 0 := by simp
  have hA : C (6 * ((0 : ℕ) : ℝ) + 1) * (2 * X - 1) = (2 * X - 1 : Polynomial ℝ) := by
    norm_num
  rwa [ha₀, hA] at h

/-- Bidegree $(1, 4)$ bound for $8\zeta(2) - 9G_3 = [[0, 2n - 1], [12, 9n^4]]$. -/
theorem hasBidegreeAtMost_eight_zeta_two_sub_nine_g3 :
    HasBidegreeAtMost (polyCF (0 : ℝ) (2 * X - 1) 12 (9 * X ^ 4)) 1 4 :=
  hasBidegreeAtMost_polyCF 0 12 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction $8\zeta(2) + 9G_3 = [[18, 10n - 5], [12, 9n^4]]$. -/
theorem convergesTo_eight_zeta_two_add_nine_g3 :
    ConvergesTo (polyCF (18 : ℝ) (10 * X - 5) 12 (9 * X ^ 4))
      (8 * cohenZeta 2 + 9 * g3Constant) := by
  have h := convergesTo_eight_zeta_two_add_nine_g3_family (le_rfl : 1 ≤ 1)
  have ha₀ : (∑ j ∈ Finset.range 1, 18 / (3 * (j : ℝ) + 1) ^ 2) = 18 := by norm_num
  have hA : C (6 * ((1 : ℕ) : ℝ) - 1) * (2 * X - 1) = (10 * X - 5 : Polynomial ℝ) := by
    norm_num [map_ofNat]; ring
  rwa [ha₀, hA] at h

/-- Bidegree $(1, 4)$ bound for $8\zeta(2) + 9G_3 = [[18, 10n - 5], [12, 9n^4]]$. -/
theorem hasBidegreeAtMost_eight_zeta_two_add_nine_g3 :
    HasBidegreeAtMost (polyCF (18 : ℝ) (10 * X - 5) 12 (9 * X ^ 4)) 1 4 :=
  hasBidegreeAtMost_polyCF 18 12 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction $3\zeta(2) - 4G = [[0, 2n - 1], [2, 4n^4]]$. -/
theorem convergesTo_three_zeta_two_sub_four_catalan :
    ConvergesTo (polyCF (0 : ℝ) (2 * X - 1) 2 (4 * X ^ 4))
      (3 * cohenZeta 2 - 4 * catalanConstant) := by
  have h := convergesTo_three_zeta_two_sub_four_catalan_family 0
  have ha₀ : (∑ j ∈ Finset.range 0, 8 / (4 * (j : ℝ) + 3) ^ 2) = 0 := by simp
  have hA : C (4 * ((0 : ℕ) : ℝ) + 1) * (2 * X - 1) = (2 * X - 1 : Polynomial ℝ) := by
    norm_num
  rwa [ha₀, hA] at h

/-- Bidegree $(1, 4)$ bound for $3\zeta(2) - 4G = [[0, 2n - 1], [2, 4n^4]]$. -/
theorem hasBidegreeAtMost_three_zeta_two_sub_four_catalan :
    HasBidegreeAtMost (polyCF (0 : ℝ) (2 * X - 1) 2 (4 * X ^ 4)) 1 4 :=
  hasBidegreeAtMost_polyCF 0 2 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction $3\zeta(2) + 4G = [[8, 6n - 3], [2, 4n^4]]$. -/
theorem convergesTo_three_zeta_two_add_four_catalan :
    ConvergesTo (polyCF (8 : ℝ) (6 * X - 3) 2 (4 * X ^ 4))
      (3 * cohenZeta 2 + 4 * catalanConstant) := by
  have h := convergesTo_three_zeta_two_add_four_catalan_family (le_rfl : 1 ≤ 1)
  have ha₀ : (∑ j ∈ Finset.range 1, 8 / (4 * (j : ℝ) + 1) ^ 2) = 8 := by norm_num
  have hA : C (4 * ((1 : ℕ) : ℝ) - 1) * (2 * X - 1) = (6 * X - 3 : Polynomial ℝ) := by
    norm_num [map_ofNat]; ring
  rwa [ha₀, hA] at h

/-- Bidegree $(1, 4)$ bound for $3\zeta(2) + 4G = [[8, 6n - 3], [2, 4n^4]]$. -/
theorem hasBidegreeAtMost_three_zeta_two_add_four_catalan :
    HasBidegreeAtMost (polyCF (8 : ℝ) (6 * X - 3) 2 (4 * X ^ 4)) 1 4 :=
  hasBidegreeAtMost_polyCF 8 2 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction $8\zeta(2) - 15G_3 = [[0, 4n - 2], [4, 9n^4]]$. -/
theorem convergesTo_eight_zeta_two_sub_fifteen_g3 :
    ConvergesTo (polyCF (0 : ℝ) (4 * X - 2) 4 (9 * X ^ 4))
      (8 * cohenZeta 2 - 15 * g3Constant) := by
  have h := convergesTo_eight_zeta_two_sub_fifteen_g3_family 0
  have ha₀ : (∑ j ∈ Finset.range 0, 24 / (6 * (j : ℝ) + 5) ^ 2) = 0 := by simp
  have hA : C (6 * ((0 : ℕ) : ℝ) + 2) * (2 * X - 1) = (4 * X - 2 : Polynomial ℝ) := by
    norm_num [map_ofNat]; ring
  rwa [ha₀, hA] at h

/-- Bidegree $(1, 4)$ bound for $8\zeta(2) - 15G_3 = [[0, 4n - 2], [4, 9n^4]]$. -/
theorem hasBidegreeAtMost_eight_zeta_two_sub_fifteen_g3 :
    HasBidegreeAtMost (polyCF (0 : ℝ) (4 * X - 2) 4 (9 * X ^ 4)) 1 4 :=
  hasBidegreeAtMost_polyCF 0 4 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction $8\zeta(2) + 15G_3 = [[24, 8n - 4], [4, 9n^4]]$. -/
theorem convergesTo_eight_zeta_two_add_fifteen_g3 :
    ConvergesTo (polyCF (24 : ℝ) (8 * X - 4) 4 (9 * X ^ 4))
      (8 * cohenZeta 2 + 15 * g3Constant) := by
  have h := convergesTo_eight_zeta_two_add_fifteen_g3_family (le_rfl : 1 ≤ 1)
  have ha₀ : (∑ j ∈ Finset.range 1, 24 / (6 * (j : ℝ) + 1) ^ 2) = 24 := by norm_num
  have hA : C (6 * ((1 : ℕ) : ℝ) - 2) * (2 * X - 1) = (8 * X - 4 : Polynomial ℝ) := by
    norm_num [map_ofNat]; ring
  rwa [ha₀, hA] at h

/-- Bidegree $(1, 4)$ bound for $8\zeta(2) + 15G_3 = [[24, 8n - 4], [4, 9n^4]]$. -/
theorem hasBidegreeAtMost_eight_zeta_two_add_fifteen_g3 :
    HasBidegreeAtMost (polyCF (24 : ℝ) (8 * X - 4) 4 (9 * X ^ 4)) 1 4 :=
  hasBidegreeAtMost_polyCF 24 4 (by compute_degree!) (by compute_degree!)

/-! ### 4. Shifted Tetragamma $\psi''(z)$ Continued Fractions and Rational Families -/

/-- One-step tetragamma recurrence $\psi''(z) = \psi''(z + 1) - 2 / z^3$ away from nonpositive
integer poles. -/
theorem polygamma_two_eq_add_one_sub_two_div_cube {z : ℝ} (hz : ∀ n : ℕ, z + (n : ℝ) ≠ 0) :
    Real.polygamma 2 z = Real.polygamma 2 (z + 1) - 2 / z ^ 3 := by
  have h := Real.polygamma_add_one (by omega : 1 ≤ 2) hz
  norm_num [Nat.factorial] at h
  linear_combination -h

/-- $k$-step tetragamma shift $\psi''(z) = \psi''(z + k) - 2 \sum_{j = 0}^{k - 1} 1 / (z + j)^3$
for $z > 1 / 2 - k$ away from the poles $z + j = 0$ ($0 \le j < k$). -/
theorem polygamma_two_eq_add_nat_sub_two_mul_sum {z : ℝ} {k : ℕ} (hz : 1 / 2 - (k : ℝ) < z)
    (hpole : ∀ j < k, z + (j : ℝ) ≠ 0) :
    Real.polygamma 2 z =
      Real.polygamma 2 (z + (k : ℝ)) - 2 * ∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 3 := by
  have h := Real.polygamma_add_nat (by omega : 1 ≤ 2)
    (forall_add_nat_ne_zero_of_gt_half_sub hz hpole) k
  have hsum : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ 2 * (Nat.factorial 2 : ℝ) / (z + (j : ℝ)) ^ 3) =
      2 * ∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by norm_num [Nat.factorial]; ring
  rw [show 2 + 1 = 3 from rfl, hsum] at h
  linear_combination -h

/-- The $k$-shifted continued fraction
`[[-2 ∑_{0 ≤ j < k} 1 / (z + j)^3, (2n - 1)(n^2 - n + 1 + 2(z + k)(z + k - 1))], [-2, -n^6]]`
for $\psi''(z)$. -/
noncomputable def tetragammaShiftedCF (z : ℝ) (k : ℕ) : GenContFract ℝ :=
  polyCF (-2 * ∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 3)
    ((2 * X - 1) * (X ^ 2 - X + C (1 + 2 * (z + (k : ℝ)) * (z + (k : ℝ) - 1)))) (-2) (-X ^ 6)

/-- Definitional unfolding of `tetragammaShiftedCF`. -/
theorem tetragammaShiftedCF_def (z : ℝ) (k : ℕ) :
    tetragammaShiftedCF z k =
      polyCF (-2 * ∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 3)
        ((2 * X - 1) * (X ^ 2 - X + C (1 + 2 * (z + (k : ℝ)) * (z + (k : ℝ) - 1))))
        (-2) (-X ^ 6) := by rfl

/-- At $k = 0$, `tetragammaShiftedCF z 0` coincides with `tetragammaBaseCF z`. -/
@[simp, grind =]
theorem tetragammaShiftedCF_zero (z : ℝ) : tetragammaShiftedCF z 0 = tetragammaBaseCF z := by
  simp [tetragammaShiftedCF_def, tetragammaBaseCF_def]

private lemma hasBidegreeAtMost_cubic_sextic (a₀ : ℝ) {Q : Polynomial ℝ} (b₀ : ℝ)
    {B : Polynomial ℝ} (hQ : Q.natDegree ≤ 2) (hB : B.natDegree ≤ 6) :
    HasBidegreeAtMost (polyCF a₀ ((2 * X - 1) * Q) b₀ B) 3 6 := by
  refine hasBidegreeAtMost_polyCF a₀ b₀ ?_ hB
  have h1 : (2 * X - 1 : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
  exact natDegree_mul_le.trans (by omega)

/-- `tetragammaShiftedCF z k` has polynomial bidegree at most `(3, 6)`. -/
theorem hasBidegreeAtMost_tetragammaShiftedCF (z : ℝ) (k : ℕ) :
    HasBidegreeAtMost (tetragammaShiftedCF z k) 3 6 := by
  rw [tetragammaShiftedCF_def]
  exact hasBidegreeAtMost_cubic_sextic _ (-2) (by compute_degree!)
    (by rw [natDegree_neg, natDegree_X_pow])

/-- For every $z > 1 / 2 - k$ with $z + j \neq 0$ for $0 \le j < k$, `tetragammaShiftedCF z k`
converges to $\psi''(z)$ (`Real.polygamma 2 z`). -/
theorem convergesTo_tetragammaShiftedCF {z : ℝ} {k : ℕ} (hz : 1 / 2 - (k : ℝ) < z)
    (hpole : ∀ j < k, z + (j : ℝ) ≠ 0) :
    ConvergesTo (tetragammaShiftedCF z k) (Real.polygamma 2 z) := by
  have hbase := convergesTo_tetragammaBaseCF (by linarith : 1 / 2 < z + (k : ℝ))
  have hdens : ∀ᶠ n in atTop, (tetragammaBaseCF (z + (k : ℝ))).dens n ≠ 0 :=
    Eventually.of_forall fun n ↦ (tetragammaBaseCF_dens_pos (z + (k : ℝ)) n).ne'
  rw [tetragammaBaseCF_def] at hbase hdens
  have hshift := hbase.polyCF_add (-2 * ∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 3) 0 hdens
  rw [add_zero, ← tetragammaShiftedCF_def] at hshift
  have hlim : -2 * (∑ j ∈ Finset.range k, 1 / (z + (j : ℝ)) ^ 3) +
      Real.polygamma 2 (z + (k : ℝ)) = Real.polygamma 2 z := by
    linarith [polygamma_two_eq_add_nat_sub_two_mul_sum hz hpole]
  rwa [hlim] at hshift

private lemma convergesTo_scaled_tetragamma_rat {p q c r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : r ≠ 0) {k : ℕ} (hz : 1 / 2 - (k : ℝ) < p / q)
    {num c₀ b₀' S : ℝ} {Rpoly B' : Polynomial ℝ}
    (hnum : -2 * c * q ^ 3 = num)
    (hc₀ : r * (1 + 2 * (p / q + (k : ℝ)) * (p / q + (k : ℝ) - 1)) = c₀)
    (hR : C r = Rpoly)
    (hb₀ : r * (c * (-2)) = b₀')
    (hB : C (r ^ 2) * (-X ^ 6 : Polynomial ℝ) = B')
    (hS : c * Real.polygamma 2 (p / q) = S) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, num / (q * (j : ℝ) + p) ^ 3)
        ((2 * X - 1) * (Rpoly * X ^ 2 - Rpoly * X + C c₀)) b₀' B') S := by
  have hconv := (convergesTo_tetragammaShiftedCF hz fun j _ ↦ by positivity).polyCF_scale_equiv c hr
  rw [hS] at hconv
  have ha₀ : c * (-2 * ∑ j ∈ Finset.range k, 1 / (p / q + (j : ℝ)) ^ 3) =
      ∑ j ∈ Finset.range k, num / (q * (j : ℝ) + p) ^ 3 := by
    rw [← hnum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : q * (j : ℝ) + p ≠ 0 := by positivity
    field_simp [hq.ne', hden]; ring
  have hA : C r * ((2 * X - 1) *
        (X ^ 2 - X + C (1 + 2 * (p / q + (k : ℝ)) * (p / q + (k : ℝ) - 1)))) =
      (2 * X - 1) * (Rpoly * X ^ 2 - Rpoly * X + C c₀) := by
    rw [← hR, ← hc₀, map_mul]; ring
  rwa [ha₀, hA, hb₀, hB] at hconv

/-- Infinite $k$-parameter family of polynomial continued fractions for
$39\zeta(3) - 2\pi^3 / \sqrt{3} = -\frac{3}{2}\psi''(2/3)$ ($k \ge 0$). -/
theorem convergesTo_thirty_nine_zeta_three_sub_two_pi_cube_div_sqrt_three_family (k : ℕ) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 81 / (3 * (j : ℝ) + 2) ^ 3)
        ((2 * X - 1) * (9 * X ^ 2 - 9 * X + C (18 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 5)))
        27 (-81 * X ^ 6))
      (39 * cohenZeta 3 - 2 * Real.pi ^ 3 / Real.sqrt 3) := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  exact convergesTo_scaled_tetragamma_rat (p := 2) (q := 3) (c := -3 / 2) (r := 9)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by ring)
    (by rw [map_ofNat]) (by norm_num) (by norm_num [map_ofNat])
    (by rw [polygamma_two_at_two_thirds]; field_simp [hs3]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$39\zeta(3) + 2\pi^3 / \sqrt{3} = -\frac{3}{2}\psi''(1/3)$ ($k \ge 1$). -/
theorem convergesTo_thirty_nine_zeta_three_add_two_pi_cube_div_sqrt_three_family {k : ℕ}
    (hk : 1 ≤ k) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 81 / (3 * (j : ℝ) + 1) ^ 3)
        ((2 * X - 1) * (9 * X ^ 2 - 9 * X + C (18 * (k : ℝ) ^ 2 - 6 * (k : ℝ) + 5)))
        27 (-81 * X ^ 6))
      (39 * cohenZeta 3 + 2 * Real.pi ^ 3 / Real.sqrt 3) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  exact convergesTo_scaled_tetragamma_rat (p := 1) (q := 3) (c := -3 / 2) (r := 9)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by ring)
    (by rw [map_ofNat]) (by norm_num) (by norm_num [map_ofNat])
    (by rw [polygamma_two_at_one_third]; field_simp [hs3]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$28\zeta(3) - \pi^3 = -\frac{1}{2}\psi''(3/4)$ ($k \ge 0$). -/
theorem convergesTo_twenty_eight_zeta_three_sub_pi_cube_family (k : ℕ) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 64 / (4 * (j : ℝ) + 3) ^ 3)
        ((2 * X - 1) * (8 * X ^ 2 - 8 * X + C (16 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 5)))
        8 (-64 * X ^ 6))
      (28 * cohenZeta 3 - Real.pi ^ 3) :=
  convergesTo_scaled_tetragamma_rat (p := 3) (q := 4) (c := -1 / 2) (r := 8)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by ring)
    (by rw [map_ofNat]) (by norm_num) (by norm_num [map_ofNat])
    (by rw [polygamma_two_at_three_quarters]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$28\zeta(3) + \pi^3 = -\frac{1}{2}\psi''(1/4)$ ($k \ge 1$). -/
theorem convergesTo_twenty_eight_zeta_three_add_pi_cube_family {k : ℕ} (hk : 1 ≤ k) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 64 / (4 * (j : ℝ) + 1) ^ 3)
        ((2 * X - 1) * (8 * X ^ 2 - 8 * X + C (16 * (k : ℝ) ^ 2 - 8 * (k : ℝ) + 5)))
        8 (-64 * X ^ 6))
      (28 * cohenZeta 3 + Real.pi ^ 3) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact convergesTo_scaled_tetragamma_rat (p := 1) (q := 4) (c := -1 / 2) (r := 8)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by ring)
    (by rw [map_ofNat]) (by norm_num) (by norm_num [map_ofNat])
    (by rw [polygamma_two_at_one_quarter]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$91\zeta(3) - 6\pi^3 / \sqrt{3} = -\frac{1}{2}\psi''(5/6)$ ($k \ge 0$). -/
theorem convergesTo_ninety_one_zeta_three_sub_six_pi_cube_div_sqrt_three_family (k : ℕ) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 216 / (6 * (j : ℝ) + 5) ^ 3)
        ((2 * X - 1) * (9 * X ^ 2 - 9 * X + C (18 * (k : ℝ) ^ 2 + 12 * (k : ℝ) + 13 / 2)))
        9 (-81 * X ^ 6))
      (91 * cohenZeta 3 - 6 * Real.pi ^ 3 / Real.sqrt 3) := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  exact convergesTo_scaled_tetragamma_rat (p := 5) (q := 6) (c := -1 / 2) (r := 9)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by ring)
    (by rw [map_ofNat]) (by norm_num) (by norm_num [map_ofNat])
    (by rw [polygamma_two_at_five_sixths]; field_simp [hs3]; ring)

/-- Infinite $k$-parameter family of polynomial continued fractions for
$91\zeta(3) + 6\pi^3 / \sqrt{3} = -\frac{1}{2}\psi''(1/6)$ ($k \ge 1$). -/
theorem convergesTo_ninety_one_zeta_three_add_six_pi_cube_div_sqrt_three_family {k : ℕ}
    (hk : 1 ≤ k) :
    ConvergesTo
      (polyCF (∑ j ∈ Finset.range k, 216 / (6 * (j : ℝ) + 1) ^ 3)
        ((2 * X - 1) * (9 * X ^ 2 - 9 * X + C (18 * (k : ℝ) ^ 2 - 12 * (k : ℝ) + 13 / 2)))
        9 (-81 * X ^ 6))
      (91 * cohenZeta 3 + 6 * Real.pi ^ 3 / Real.sqrt 3) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  exact convergesTo_scaled_tetragamma_rat (p := 1) (q := 6) (c := -1 / 2) (r := 9)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by ring)
    (by rw [map_ofNat]) (by norm_num) (by norm_num [map_ofNat])
    (by rw [polygamma_two_at_one_sixth]; field_simp [hs3]; ring)

/-! ### 5. Six Concrete Simplified $\zeta(3)$ and $\pi^3$ Continued Fractions -/

/-- Simplified continued fraction
$39\zeta(3) - 2\pi^3 / \sqrt{3} = [[0, (2n - 1)(9n^2 - 9n + 5)], [27, -81n^6]]$. -/
theorem convergesTo_thirty_nine_zeta_three_sub_two_pi_cube_div_sqrt_three :
    ConvergesTo (polyCF (0 : ℝ) ((2 * X - 1) * (9 * X ^ 2 - 9 * X + 5)) 27 (-81 * X ^ 6))
      (39 * cohenZeta 3 - 2 * Real.pi ^ 3 / Real.sqrt 3) := by
  have h := convergesTo_thirty_nine_zeta_three_sub_two_pi_cube_div_sqrt_three_family 0
  have ha₀ : (∑ j ∈ Finset.range 0, 81 / (3 * (j : ℝ) + 2) ^ 3) = 0 := by simp
  have hc : C (18 * ((0 : ℕ) : ℝ) ^ 2 + 6 * ((0 : ℕ) : ℝ) + 5) = (5 : Polynomial ℝ) := by
    norm_num [map_ofNat]
  rwa [ha₀, hc] at h

/-- Bidegree $(3, 6)$ bound for
$39\zeta(3) - 2\pi^3 / \sqrt{3} = [[0, (2n - 1)(9n^2 - 9n + 5)], [27, -81n^6]]$. -/
theorem hasBidegreeAtMost_thirty_nine_zeta_three_sub_two_pi_cube_div_sqrt_three :
    HasBidegreeAtMost
      (polyCF (0 : ℝ) ((2 * X - 1) * (9 * X ^ 2 - 9 * X + 5)) 27 (-81 * X ^ 6)) 3 6 :=
  hasBidegreeAtMost_cubic_sextic 0 27 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction
$39\zeta(3) + 2\pi^3 / \sqrt{3} = [[81, (2n - 1)(9n^2 - 9n + 17)], [27, -81n^6]]$. -/
theorem convergesTo_thirty_nine_zeta_three_add_two_pi_cube_div_sqrt_three :
    ConvergesTo (polyCF (81 : ℝ) ((2 * X - 1) * (9 * X ^ 2 - 9 * X + 17)) 27 (-81 * X ^ 6))
      (39 * cohenZeta 3 + 2 * Real.pi ^ 3 / Real.sqrt 3) := by
  have h :=
    convergesTo_thirty_nine_zeta_three_add_two_pi_cube_div_sqrt_three_family (le_rfl : 1 ≤ 1)
  have ha₀ : (∑ j ∈ Finset.range 1, 81 / (3 * (j : ℝ) + 1) ^ 3) = 81 := by norm_num
  have hc : C (18 * ((1 : ℕ) : ℝ) ^ 2 - 6 * ((1 : ℕ) : ℝ) + 5) = (17 : Polynomial ℝ) := by
    norm_num [map_ofNat]
  rwa [ha₀, hc] at h

/-- Bidegree $(3, 6)$ bound for
$39\zeta(3) + 2\pi^3 / \sqrt{3} = [[81, (2n - 1)(9n^2 - 9n + 17)], [27, -81n^6]]$. -/
theorem hasBidegreeAtMost_thirty_nine_zeta_three_add_two_pi_cube_div_sqrt_three :
    HasBidegreeAtMost
      (polyCF (81 : ℝ) ((2 * X - 1) * (9 * X ^ 2 - 9 * X + 17)) 27 (-81 * X ^ 6)) 3 6 :=
  hasBidegreeAtMost_cubic_sextic 81 27 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction
$28\zeta(3) - \pi^3 = [[0, (2n - 1)(8n^2 - 8n + 5)], [8, -64n^6]]$. -/
theorem convergesTo_twenty_eight_zeta_three_sub_pi_cube :
    ConvergesTo (polyCF (0 : ℝ) ((2 * X - 1) * (8 * X ^ 2 - 8 * X + 5)) 8 (-64 * X ^ 6))
      (28 * cohenZeta 3 - Real.pi ^ 3) := by
  have h := convergesTo_twenty_eight_zeta_three_sub_pi_cube_family 0
  have ha₀ : (∑ j ∈ Finset.range 0, 64 / (4 * (j : ℝ) + 3) ^ 3) = 0 := by simp
  have hc : C (16 * ((0 : ℕ) : ℝ) ^ 2 + 8 * ((0 : ℕ) : ℝ) + 5) = (5 : Polynomial ℝ) := by
    norm_num [map_ofNat]
  rwa [ha₀, hc] at h

/-- Bidegree $(3, 6)$ bound for
$28\zeta(3) - \pi^3 = [[0, (2n - 1)(8n^2 - 8n + 5)], [8, -64n^6]]$. -/
theorem hasBidegreeAtMost_twenty_eight_zeta_three_sub_pi_cube :
    HasBidegreeAtMost
      (polyCF (0 : ℝ) ((2 * X - 1) * (8 * X ^ 2 - 8 * X + 5)) 8 (-64 * X ^ 6)) 3 6 :=
  hasBidegreeAtMost_cubic_sextic 0 8 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction
$28\zeta(3) + \pi^3 = [[64, (2n - 1)(8n^2 - 8n + 13)], [8, -64n^6]]$. -/
theorem convergesTo_twenty_eight_zeta_three_add_pi_cube :
    ConvergesTo (polyCF (64 : ℝ) ((2 * X - 1) * (8 * X ^ 2 - 8 * X + 13)) 8 (-64 * X ^ 6))
      (28 * cohenZeta 3 + Real.pi ^ 3) := by
  have h := convergesTo_twenty_eight_zeta_three_add_pi_cube_family (le_rfl : 1 ≤ 1)
  have ha₀ : (∑ j ∈ Finset.range 1, 64 / (4 * (j : ℝ) + 1) ^ 3) = 64 := by norm_num
  have hc : C (16 * ((1 : ℕ) : ℝ) ^ 2 - 8 * ((1 : ℕ) : ℝ) + 5) = (13 : Polynomial ℝ) := by
    norm_num [map_ofNat]
  rwa [ha₀, hc] at h

/-- Bidegree $(3, 6)$ bound for
$28\zeta(3) + \pi^3 = [[64, (2n - 1)(8n^2 - 8n + 13)], [8, -64n^6]]$. -/
theorem hasBidegreeAtMost_twenty_eight_zeta_three_add_pi_cube :
    HasBidegreeAtMost
      (polyCF (64 : ℝ) ((2 * X - 1) * (8 * X ^ 2 - 8 * X + 13)) 8 (-64 * X ^ 6)) 3 6 :=
  hasBidegreeAtMost_cubic_sextic 64 8 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction
$91\zeta(3) - 6\pi^3 / \sqrt{3} = [[0, (2n - 1)(9n^2 - 9n + 13/2)], [9, -81n^6]]$. -/
theorem convergesTo_ninety_one_zeta_three_sub_six_pi_cube_div_sqrt_three :
    ConvergesTo (polyCF (0 : ℝ) ((2 * X - 1) * (9 * X ^ 2 - 9 * X + C (13 / 2))) 9 (-81 * X ^ 6))
      (91 * cohenZeta 3 - 6 * Real.pi ^ 3 / Real.sqrt 3) := by
  have h := convergesTo_ninety_one_zeta_three_sub_six_pi_cube_div_sqrt_three_family 0
  have ha₀ : (∑ j ∈ Finset.range 0, 216 / (6 * (j : ℝ) + 5) ^ 3) = 0 := by simp
  have hc : (18 * ((0 : ℕ) : ℝ) ^ 2 + 12 * ((0 : ℕ) : ℝ) + 13 / 2) = 13 / 2 := by norm_num
  rwa [ha₀, hc] at h

/-- Bidegree $(3, 6)$ bound for
$91\zeta(3) - 6\pi^3 / \sqrt{3} = [[0, (2n - 1)(9n^2 - 9n + 13/2)], [9, -81n^6]]$. -/
theorem hasBidegreeAtMost_ninety_one_zeta_three_sub_six_pi_cube_div_sqrt_three :
    HasBidegreeAtMost
      (polyCF (0 : ℝ) ((2 * X - 1) * (9 * X ^ 2 - 9 * X + C (13 / 2))) 9 (-81 * X ^ 6)) 3 6 :=
  hasBidegreeAtMost_cubic_sextic 0 9 (by compute_degree!) (by compute_degree!)

/-- Simplified continued fraction
$91\zeta(3) + 6\pi^3 / \sqrt{3} = [[216, (2n - 1)(9n^2 - 9n + 25/2)], [9, -81n^6]]$. -/
theorem convergesTo_ninety_one_zeta_three_add_six_pi_cube_div_sqrt_three :
    ConvergesTo
      (polyCF (216 : ℝ) ((2 * X - 1) * (9 * X ^ 2 - 9 * X + C (25 / 2))) 9 (-81 * X ^ 6))
      (91 * cohenZeta 3 + 6 * Real.pi ^ 3 / Real.sqrt 3) := by
  have h :=
    convergesTo_ninety_one_zeta_three_add_six_pi_cube_div_sqrt_three_family (le_rfl : 1 ≤ 1)
  have ha₀ : (∑ j ∈ Finset.range 1, 216 / (6 * (j : ℝ) + 1) ^ 3) = 216 := by norm_num
  have hc : (18 * ((1 : ℕ) : ℝ) ^ 2 - 12 * ((1 : ℕ) : ℝ) + 13 / 2) = 25 / 2 := by norm_num
  rwa [ha₀, hc] at h

/-- Bidegree $(3, 6)$ bound for
$91\zeta(3) + 6\pi^3 / \sqrt{3} = [[216, (2n - 1)(9n^2 - 9n + 25/2)], [9, -81n^6]]$. -/
theorem hasBidegreeAtMost_ninety_one_zeta_three_add_six_pi_cube_div_sqrt_three :
    HasBidegreeAtMost
      (polyCF (216 : ℝ) ((2 * X - 1) * (9 * X ^ 2 - 9 * X + C (25 / 2))) 9 (-81 * X ^ 6)) 3 6 :=
  hasBidegreeAtMost_cubic_sextic 216 9 (by compute_degree!) (by compute_degree!)

end Papers.arxiv_2212_01095
