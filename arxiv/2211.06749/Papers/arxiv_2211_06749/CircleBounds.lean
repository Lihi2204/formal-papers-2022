module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2211_06749.ArcCounting
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# Arc-Box Asymptotics, Jacobi Circle Cardinality, and Disc-Box Area Bounds

Formalization of Propositions 2.3 and 2.4, Corollary 2.5
( and the $n = 3$ example), Corollary 2.6, and
Corollary 2.7 from Section 2 (`main.tex`,
lines 208, 329–464) of Martin Klazar, "Bertrand's paradox on a monitor" (`arXiv:2211.06749v1`), in
standard Lean axioms.

## Main declarations

* `exists_abs_card_verticalArcBoxes_sub_le_upper`,
  `exists_abs_card_verticalArcBoxes_sub_le_lower`,
  `exists_abs_card_horizontalArcBoxes_sub_le_right`,
  `exists_abs_card_horizontalArcBoxes_sub_le_left`: uniform and asymptotic $O(1)$ estimates for
  vertical and horizontal arc-box counts on semicircles.
* `quadrantTrig₁`, `quadrantTrig₂`, `quadrantTrig₃`, `quadrantTrig₄`,
  `quadrantTrig₁_def`, `quadrantTrig₂_def`, `quadrantTrig₃_def`, `quadrantTrig₄_def`,
  `exists_card_arcBoxes_quad₁`, `exists_card_arcBoxes_quad₂`, `exists_card_arcBoxes_quad₃`,
  `exists_card_arcBoxes_quad₄`, `card_arcBoxes_le_of_sub_le`: uniform and fixed-$(\alpha,\beta)$
  quadrant arc-box approximations with error $E_n - \Delta_n$ where $E_n = O(1)$ and
  $0 \le \Delta_n \le O_\varepsilon(n^\varepsilon)$.
* `card_circleBoxes_eq`, `card_circleBoxes_three`, `four_mul_le_card_circleBoxes`,
  `card_circleBoxes_lt_eight_mul`: Jacobi divisor-sum formula
  $|C(n)| = 8n - 4\sum_{d\mid n^2,\, d=2e+1} (-1)^e$ and $|C(3)| = 20$.
* `card_circleBoxes_product_sub_isBigO`, `card_circleBoxes_sq_sub_isBigO`,
  `card_innerDiscBoxes_le_pi_mul_sq`, `pi_mul_sq_le_card_discBoxes`,
  `card_discBoxes_sub_pi_mul_sq_bounds`, `card_discBoxes_lt_unordered_chords`,
  `card_discBoxes_lt_card_discreteChords`:
  $|C(n) \times C(n)| = 64n^2 + O_\varepsilon(n^{1+\varepsilon})$,
  area bounds $|D(n)| = \pi n^2 + \Delta_n$ ($0 \le \Delta_n \le |C(n)| < 8n$), and impossibility of
  Bertrand's Solution 3 on square grids.
* `tendsto_card_arcBoxes_zero_pi_div_three_div_card_circleBoxes`:
  $\lim_{n\to\infty} |C_{0,\pi/3}(n)| / |C(n)| = (1 + \sqrt{3}) / 16$.

## Source correspondence

* `main.tex`, `arXiv:2211.06749v1`:
  * Lines 329–340 (Proposition 2.3): `exists_abs_card_verticalArcBoxes_sub_le_upper`,
    `exists_abs_card_verticalArcBoxes_sub_le_lower`,
    `exists_abs_card_horizontalArcBoxes_sub_le_right`,
    `exists_abs_card_horizontalArcBoxes_sub_le_left`, and `=O[atTop] 1` corollaries.
  * Lines 363–380 (Proposition 2.4, ): `quadrantTrig₁`–`quadrantTrig₄`,
    `exists_card_arcBoxes_quad₁`–`exists_card_arcBoxes_quad₄`, and `card_arcBoxes_le_of_sub_le`.
  * Lines 208, 382–406 (Corollary 2.5, ): `card_circleBoxes_eq`,
    `card_circleBoxes_three`.
  * Lines 417–441 (Corollary 2.6, ): `card_circleBoxes_product_sub_isBigO`,
    `card_discBoxes_sub_pi_mul_sq_bounds`, `card_discBoxes_lt_unordered_chords`,
    `card_discBoxes_lt_card_discreteChords`.
  * Lines 446–464 (Corollary 2.7, ):
    `tendsto_card_arcBoxes_zero_pi_div_three_div_card_circleBoxes`.

## Formalization Notes

None for the statements and proofs formalized here (`arXiv:2211.06749v1`, lines 208, 329–464).
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2211_06749

/-! ### Exact circle box cardinality, $n = 3$ example, and $D(n)$ area bounds
(Corollaries 2.5 & 2.6) -/

private theorem sum_odd_divisors_kronecker_eq (m : ℕ) :
    ∑ d ∈ m.divisors with d % 2 = 1, (-1 : ℤ) ^ (d / 2) =
      ∑ d ∈ m.divisors, TauCeti.kroneckerSym (-4) d := by
  have hk (d : ℕ) : TauCeti.kroneckerSym (-4 : ℤ) (d : ℤ) =
      if d % 2 = 1 then (-1 : ℤ) ^ (d / 2) else 0 := by
    by_cases hodd : d % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hd_odd : Odd d := Nat.odd_iff.mpr hodd
      have hcop : (2 : ℤ).gcd (d : ℤ) = 1 := by
        exact_mod_cast Nat.coprime_two_left.mpr hd_odd
      rw [show (-4 : ℤ) = (-1) * 2 ^ 2 by ring,
        TauCeti.kroneckerSym_mul_left (by norm_num) (by norm_num) (d : ℤ),
        TauCeti.kroneckerSym_sq_one hcop, mul_one,
        TauCeti.kroneckerSym_eq_jacobiSym (-1) hd_odd, jacobiSym.at_neg_one hd_odd]
      have hmod : d % 4 = 1 ∨ d % 4 = 3 := by omega
      rcases hmod with h1 | h3
      · rw [ZMod.χ₄_nat_one_mod_four h1]
        have hdiv : d / 2 % 2 = 0 := by omega
        rw [← Nat.mod_add_div (d / 2) 2, hdiv, zero_add, pow_mul, neg_one_sq, one_pow]
      · rw [ZMod.χ₄_nat_three_mod_four h3]
        have hdiv : d / 2 % 2 = 1 := by omega
        rw [← Nat.mod_add_div (d / 2) 2, hdiv, pow_add, pow_one, pow_mul, neg_one_sq, one_pow,
          mul_one]
    · simp only [hodd, ↓reduceIte]
      refine TauCeti.kroneckerSym_eq_zero_iff.mpr fun hgcd ↦ ?_
      have hdvd : 2 ∣ (-4 : ℤ).gcd (d : ℤ) :=
        Int.dvd_gcd (by decide) ⟨d / 2, by omega⟩
      rw [hgcd] at hdvd
      omega
  simp_rw [hk, Finset.sum_filter]

/-- **Jacobi's explicit circle-cardinality formula** (Corollary 2.5): for every $n \ge 1$,
$|C(n)| = 8n - 4 \sum_{d \mid n^2,\; d = 2e + 1} (-1)^e$. -/
theorem card_circleBoxes_eq {n : ℕ} (hn : 1 ≤ n) :
    ((circleBoxes n).card : ℤ) =
      8 * (n : ℤ) - 4 * ∑ d ∈ (n ^ 2).divisors with d % 2 = 1, (-1 : ℤ) ^ (d / 2) := by
  have hpart := verticalCircleBoxes_union_horizontalCircleBoxes hn
  have hcard_union : (circleBoxes n).card + (vertexEntryCircleBoxes n).card =
      (verticalCircleBoxes n).card + (horizontalCircleBoxes n).card := by
    rw [← hpart, vertexEntryCircleBoxes_def]
    exact Finset.card_union_add_card_inter (verticalCircleBoxes n) (horizontalCircleBoxes n)
  have h1 : (verticalCircleBoxes n).card = 4 * n := card_verticalCircleBoxes hn
  have h2 : (horizontalCircleBoxes n).card = 4 * n := card_horizontalCircleBoxes hn
  have h3 : (vertexEntryCircleBoxes n).card =
      (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount (n ^ 2) :=
    card_vertexEntryCircleBoxes_eq_reprCount hn
  have hr2 := TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one
    (n := n ^ 2) (Nat.one_le_pow 2 n hn)
  have hZ : ((circleBoxes n).card : ℤ) =
      8 * (n : ℤ) - 4 * ∑ d ∈ (n ^ 2).divisors, TauCeti.kroneckerSym (-4) d := by
    have hnat : ((circleBoxes n).card : ℤ) + ((vertexEntryCircleBoxes n).card : ℤ) =
        8 * (n : ℤ) := by
      exact_mod_cast (by omega : (circleBoxes n).card + (vertexEntryCircleBoxes n).card = 8 * n)
    have hr2Z : ((vertexEntryCircleBoxes n).card : ℤ) =
        4 * ∑ d ∈ (n ^ 2).divisors, TauCeti.kroneckerSym (-4) d := by
      rw [h3]; exact_mod_cast hr2
    linarith
  rw [hZ, sum_odd_divisors_kronecker_eq]

/-- Exact value $|C(3)| = 20$ on the $3 \times 3$ quadrant grid. -/
theorem card_circleBoxes_three : (circleBoxes 3).card = 20 := by
  have h := card_circleBoxes_eq (n := 3) (by decide)
  have hsum : (∑ d ∈ (3 ^ 2).divisors with d % 2 = 1, (-1 : ℤ) ^ (d / 2)) = 1 := by
    decide
  rw [hsum] at h
  omega

/-- Crude uniform lower bound $4n \le |C(n)|$ for $n \ge 1$. -/
theorem four_mul_le_card_circleBoxes {n : ℕ} (hn : 1 ≤ n) :
    4 * n ≤ (circleBoxes n).card := by
  rw [← verticalCircleBoxes_union_horizontalCircleBoxes hn, ← card_verticalCircleBoxes hn]
  exact Finset.card_le_card Finset.subset_union_left

/-- Strict upper bound $|C(n)| < 8n$ for $n \ge 1$ (since $r_2(n^2) \ge 4 > 0$). -/
theorem card_circleBoxes_lt_eight_mul {n : ℕ} (hn : 1 ≤ n) :
    (circleBoxes n).card < 8 * n := by
  have hpart := verticalCircleBoxes_union_horizontalCircleBoxes hn
  have hcard_union : (circleBoxes n).card + (vertexEntryCircleBoxes n).card =
      (verticalCircleBoxes n).card + (horizontalCircleBoxes n).card := by
    rw [← hpart, vertexEntryCircleBoxes_def]
    exact Finset.card_union_add_card_inter (verticalCircleBoxes n) (horizontalCircleBoxes n)
  have hpos : 0 < (vertexEntryCircleBoxes n).card := by
    rw [card_vertexEntryCircleBoxes_eq_reprCount hn, TauCeti.BinaryQuadraticForm.reprCount_def,
      Finset.card_pos]
    have ha : 0 < (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).a := by decide
    have hD : (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).discrim < 0 := by
      norm_num [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
    refine ⟨((n : ℤ), 0), ?_⟩
    rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
      TauCeti.BinaryQuadraticForm.eval_def]
    push_cast; ring
  rw [card_verticalCircleBoxes hn, card_horizontalCircleBoxes hn] at hcard_union
  omega

/-- $O_\varepsilon(n^\varepsilon)$ bound on $|r_2(n^2)| = |C_{\mathrm{e}}(n)|$ for $n \ge 1$. -/
theorem exists_card_vertexEntryCircleBoxes_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ((vertexEntryCircleBoxes n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, hbd⟩ := exists_card_exceptionalBoxes_le_rpow hε
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have hsub : vertexEntryCircleBoxes n ⊆ exceptionalBoxes n := by
    intro B hB
    rw [mem_vertexEntryCircleBoxes_iff] at hB
    exact (mem_exceptionalBoxes_iff hn).mpr
      (isExceptionalBox_of_mem_vertical_and_horizontal hn hB.1 hB.2)
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hbd n hn)

/-- Asymptotic $O_\varepsilon(n^\varepsilon)$ estimate $|C(n)| - 8n = O_\varepsilon(n^\varepsilon)$.
-/
theorem card_circleBoxes_sub_eight_mul_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ ((circleBoxes n).card : ℝ) - 8 * (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ε) := by
  obtain ⟨C, _, hbd⟩ := exists_card_vertexEntryCircleBoxes_le_rpow hε
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hpart := verticalCircleBoxes_union_horizontalCircleBoxes hn
  have hcard_union : (circleBoxes n).card + (vertexEntryCircleBoxes n).card = 8 * n := by
    rw [← hpart, vertexEntryCircleBoxes_def,
      Finset.card_union_add_card_inter (verticalCircleBoxes n) (horizontalCircleBoxes n)]
    have h1 := card_verticalCircleBoxes hn
    have h2 := card_horizontalCircleBoxes hn
    linarith
  have heq : ((circleBoxes n).card : ℝ) - 8 * (n : ℝ) = -((vertexEntryCircleBoxes n).card : ℝ) := by
    have hR : ((circleBoxes n).card : ℝ) + ((vertexEntryCircleBoxes n).card : ℝ) = 8 * (n : ℝ) := by
      exact_mod_cast hcard_union
    linarith
  rw [heq, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hbd n hn

/-- **Corollary 2.6(1)**: for every $\varepsilon > 0$,
$|(C(n) \times C(n))| - 64n^2 = O_\varepsilon(n^{1+\varepsilon})$. -/
theorem card_circleBoxes_product_sub_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (((circleBoxes n ×ˢ circleBoxes n).card : ℝ)) - 64 * (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + ε)) := by
  obtain ⟨C, hC, hbd⟩ := exists_card_vertexEntryCircleBoxes_le_rpow hε
  refine Asymptotics.IsBigO.of_bound (16 * C) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hpart := verticalCircleBoxes_union_horizontalCircleBoxes hn
  have hcard_union :
      ((circleBoxes n).card : ℝ) = 8 * (n : ℝ) - (vertexEntryCircleBoxes n).card := by
    have hnat : (circleBoxes n).card + (vertexEntryCircleBoxes n).card =
        (verticalCircleBoxes n).card + (horizontalCircleBoxes n).card := by
      rw [← hpart, vertexEntryCircleBoxes_def]
      exact Finset.card_union_add_card_inter (verticalCircleBoxes n) (horizontalCircleBoxes n)
    rw [card_verticalCircleBoxes hn, card_horizontalCircleBoxes hn] at hnat
    have hR : ((circleBoxes n).card : ℝ) + ((vertexEntryCircleBoxes n).card : ℝ) =
        4 * (n : ℝ) + 4 * (n : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hprod : (((circleBoxes n ×ˢ circleBoxes n).card : ℝ)) - 64 * (n : ℝ) ^ 2 =
      -(((vertexEntryCircleBoxes n).card : ℝ)) * (8 * (n : ℝ) + (circleBoxes n).card) := by
    rw [Finset.card_product, Nat.cast_mul, hcard_union]
    ring
  have hc_lt : ((circleBoxes n).card : ℝ) < 8 * (n : ℝ) := by
    exact_mod_cast card_circleBoxes_lt_eight_mul hn
  have hc_nn : (0 : ℝ) ≤ (circleBoxes n).card := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ) ^ (1 + ε) = (n : ℝ) * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  rw [hprod, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    hrpow]
  calc ((vertexEntryCircleBoxes n).card : ℝ) * (8 * (n : ℝ) + (circleBoxes n).card)
      ≤ (C * (n : ℝ) ^ ε) * (16 * (n : ℝ)) := by
          gcongr
          · exact hbd n hn
          · linarith
    _ = 16 * C * ((n : ℝ) * (n : ℝ) ^ ε) := by ring

/-- Square-cardinality form of Corollary 2.6(1):
$|C(n)|^2 - 64n^2 = O_\varepsilon(n^{1+\varepsilon})$. -/
theorem card_circleBoxes_sq_sub_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ ((circleBoxes n).card : ℝ) ^ 2 - 64 * (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + ε)) := by
  simpa only [Finset.card_product, Nat.cast_mul, ← sq, Nat.cast_pow] using
    card_circleBoxes_product_sub_isBigO hε

private lemma volume_gridBox_eq {n : ℕ} (hn : 1 ≤ n) (i j : ℤ) :
    volume (gridBox n i j) = ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he_mp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have hpre : gridBox n i j = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.pi univ fun k : Fin 2 ↦
      if k = 0 then Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)
      else Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n)) := by
    ext p
    simp only [mem_gridBox_iff, mem_preimage, mem_univ_pi, Fin.forall_fin_two, Fin.isValue,
      ↓reduceIte, one_ne_zero, mem_Icc]
    tauto
  rw [hpre, he_mp.measure_preimage (MeasurableSet.univ_pi fun k ↦ by
      fin_cases k <;> exact measurableSet_Icc).nullMeasurableSet, volume_pi,
    Measure.pi_pi, Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Icc]
  have h1 : (((i : ℝ) + 1) / n) - (i : ℝ) / n = 1 / n := by ring
  have h2 : (((j : ℝ) + 1) / n) - (j : ℝ) / n = 1 / n := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma volume_interior_gridBox_eq {n : ℕ} (hn : 1 ≤ n) (i j : ℤ) :
    volume (interior (gridBox n i j)) = ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he_mp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have hpre : interior (gridBox n i j) = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
      (Set.pi univ fun k : Fin 2 ↦
        if k = 0 then Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n)
        else Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n)) := by
    ext p
    simp only [mem_interior_gridBox_iff hn, mem_preimage, mem_univ_pi, Fin.forall_fin_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, mem_Ioo]
    tauto
  rw [hpre, he_mp.measure_preimage (MeasurableSet.univ_pi fun k ↦ by
      fin_cases k <;> exact measurableSet_Ioo).nullMeasurableSet, volume_pi,
    Measure.pi_pi, Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Ioo]
  have h1 : (((i : ℝ) + 1) / n) - (i : ℝ) / n = 1 / n := by ring
  have h2 : (((j : ℝ) + 1) / n) - (j : ℝ) / n = 1 / n := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma volume_unitClosedDisc_eq_pi : volume unitClosedDisc = ENNReal.ofReal π := by
  rw [unitClosedDisc_def, InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin]
  have hgamma : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    have h1 := Real.Gamma_nat_eq_factorial 1
    norm_num at h1
    norm_num [h1]
  rw [hgamma, Real.sq_sqrt Real.pi_pos.le]
  norm_num

/-- Upper area bound $|U(n)| \le \pi n^2$ for $n \ge 1$. -/
theorem card_innerDiscBoxes_le_pi_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    ((innerDiscBoxes n).card : ℝ) ≤ π * (n : ℝ) ^ 2 := by
  classical
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hsub : (⋃ B ∈ innerDiscBoxes n, interior B) ⊆ unitClosedDisc := by
    rw [unitClosedDisc_def]
    refine iUnion₂_subset fun B hB ↦ ?_
    have hBopen := ((mem_innerDiscBoxes_iff hn).mp hB).2
    rw [unitOpenDisc_def] at hBopen
    exact hBopen.trans Metric.ball_subset_closedBall
  have hdisj :
      (innerDiscBoxes n : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint interior := by
    intro B₁ hB₁ B₂ hB₂ hne
    exact disjoint_interior_of_mem_gridBoxes hn
      ((mem_innerDiscBoxes_iff hn).mp (Finset.mem_coe.mp hB₁)).1
      ((mem_innerDiscBoxes_iff hn).mp (Finset.mem_coe.mp hB₂)).1 hne
  have hvol_iUnion : volume (⋃ B ∈ innerDiscBoxes n, interior B) =
      ∑ B ∈ innerDiscBoxes n, volume (interior B) :=
    measure_biUnion_finset hdisj fun B _ ↦ isOpen_interior.measurableSet
  have hsum_eq : ∑ B ∈ innerDiscBoxes n, volume (interior B) =
      ((innerDiscBoxes n).card : ENNReal) * ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp ((mem_innerDiscBoxes_iff hn).mp hB).1
    exact volume_interior_gridBox_eq hn i j
  have hle : (((innerDiscBoxes n).card : ENNReal) * ENNReal.ofReal (1 / (n : ℝ) ^ 2)) ≤
      ENNReal.ofReal π := by
    rw [← hsum_eq, ← hvol_iUnion, ← volume_unitClosedDisc_eq_pi]
    exact measure_mono hsub
  have hleR : ((innerDiscBoxes n).card : ℝ) * (1 / (n : ℝ) ^ 2) ≤ π := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff Real.pi_pos.le).mp hle
  calc ((innerDiscBoxes n).card : ℝ)
      = ((innerDiscBoxes n).card : ℝ) * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
          field_simp [hn2.ne']
    _ ≤ π * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hleR hn2.le

/-- Lower area bound $\pi n^2 \le |D(n)|$ for $n \ge 1$. -/
theorem pi_mul_sq_le_card_discBoxes {n : ℕ} (hn : 1 ≤ n) :
    π * (n : ℝ) ^ 2 ≤ (discBoxes n).card := by
  classical
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hsub : unitOpenDisc ⊆ ⋃ B ∈ discBoxes n, B := by
    intro p hpD
    set i : ℤ := ⌊(n : ℝ) * p 0⌋
    set j : ℤ := ⌊(n : ℝ) * p 1⌋
    have hpB : p ∈ gridBox n i j := by
      refine mem_gridBox_iff.mpr ⟨?_, ?_, ?_, ?_⟩
      · exact (div_le_iff₀ hnR).mpr (by linarith [Int.floor_le ((n : ℝ) * p 0)])
      · exact (le_div_iff₀ hnR).mpr (by linarith [Int.lt_floor_add_one ((n : ℝ) * p 0)])
      · exact (div_le_iff₀ hnR).mpr (by linarith [Int.floor_le ((n : ℝ) * p 1)])
      · exact (le_div_iff₀ hnR).mpr (by linarith [Int.lt_floor_add_one ((n : ℝ) * p 1)])
    have hp_cl : p ∈ closure (interior (gridBox n i j)) := by
      have hne : (interior (gridBox n i j)).Nonempty := nonempty_interior_gridBox hn i j
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior (convex_gridBox n i j) hne,
        (isClosed_gridBox n i j).closure_eq]
      exact hpB
    have hp_int_D : (interior (gridBox n i j) ∩ unitOpenDisc).Nonempty := by
      rw [unitOpenDisc_def] at hpD ⊢
      exact (_root_.mem_closure_iff.mp hp_cl (Metric.ball 0 1) Metric.isOpen_ball hpD).imp
        fun q ⟨hqD, hqB⟩ ↦ ⟨hqB, hqD⟩
    have hB_mem : gridBox n i j ∈ discBoxes n :=
      (mem_discBoxes_iff hn).mpr (mem_boxApprox_iff.mpr ⟨mem_gridBoxes_iff.mpr ⟨i, j, rfl⟩,
        hp_int_D⟩)
    exact mem_iUnion₂.mpr ⟨gridBox n i j, hB_mem, hpB⟩
  have hsub_cl : unitClosedDisc ⊆ ⋃ B ∈ discBoxes n, B := by
    have hcl : IsClosed (⋃ B ∈ discBoxes n, B) :=
      isClosed_biUnion_finset fun B hB ↦ by
        obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp ((mem_boxApprox_iff.mp
          ((mem_discBoxes_iff hn).mp hB)).1)
        exact isClosed_gridBox n i j
    have hcl_D : closure unitOpenDisc = unitClosedDisc := by
      rw [unitOpenDisc_def, unitClosedDisc_def]
      exact closure_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num)
    exact hcl_D ▸ hcl.closure_subset_iff.mpr hsub
  have hle : volume unitClosedDisc ≤ ∑ B ∈ discBoxes n, volume B :=
    (measure_mono hsub_cl).trans (measure_biUnion_finset_le _ _)
  have hsum_eq : ∑ B ∈ discBoxes n, volume B =
      ((discBoxes n).card : ENNReal) * ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp ((mem_boxApprox_iff.mp
      ((mem_discBoxes_iff hn).mp hB)).1)
    exact volume_gridBox_eq hn i j
  rw [volume_unitClosedDisc_eq_pi, hsum_eq, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle
  have hleR := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  calc π * (n : ℝ) ^ 2
      ≤ ((discBoxes n).card : ℝ) * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hleR hn2.le
    _ = ((discBoxes n).card : ℝ) := by field_simp [hn2.ne']

/-- **Corollary 2.6(2)**: for $n \ge 1$, $|D(n)| = \pi n^2 + \Delta_n$ with
$0 \le \Delta_n \le |C(n)| < 8n$. -/
theorem card_discBoxes_sub_pi_mul_sq_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ((discBoxes n).card : ℝ) - π * (n : ℝ) ^ 2 ∧
      ((discBoxes n).card : ℝ) - π * (n : ℝ) ^ 2 ≤ ((circleBoxes n).card : ℝ) ∧
      ((circleBoxes n).card : ℝ) < 8 * (n : ℝ) := by
  have hdiff : (discBoxes n).card - (innerDiscBoxes n).card = (circleBoxes n).card := by
    rw [← Finset.card_sdiff_of_subset (innerDiscBoxes_subset_discBoxes n),
      discBoxes_sdiff_innerDiscBoxes hn]
  have hle : (innerDiscBoxes n).card ≤ (discBoxes n).card :=
    Finset.card_le_card (innerDiscBoxes_subset_discBoxes n)
  have hdiffR : ((discBoxes n).card : ℝ) - ((innerDiscBoxes n).card : ℝ) =
      ((circleBoxes n).card : ℝ) := by exact_mod_cast hdiff
  refine ⟨sub_nonneg.mpr (pi_mul_sq_le_card_discBoxes hn), ?_,
    by exact_mod_cast card_circleBoxes_lt_eight_mul hn⟩
  linarith [card_innerDiscBoxes_le_pi_mul_sq hn, hdiffR]

private lemma exists_gridBox_index_of_mem_discBoxes {n : ℕ} (hn : 1 ≤ n)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B ∈ discBoxes n) :
    ∃ i j : ℤ, -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ) - 1 ∧ -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ) - 1 ∧
      B = gridBox n i j := by
  obtain ⟨hBgrid, _⟩ := mem_boxApprox_iff.mp ((mem_discBoxes_iff hn).mp hB)
  obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hBgrid
  have hsq := (gridBox_mem_discBoxes_iff hn).mp hB
  have hmin_nn (k : ℤ) : (0 : ℤ) ≤ min (k ^ 2) ((k + 1) ^ 2) :=
    le_min (sq_nonneg _) (sq_nonneg _)
  have hbnd (k : ℤ) (hk : min (k ^ 2) ((k + 1) ^ 2) < (n : ℤ) ^ 2) :
      -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ) - 1 := by
    rcases min_lt_iff.mp hk with h1 | h2
    · constructor <;> (by_contra!; nlinarith)
    · constructor <;> (by_contra!; nlinarith)
  exact ⟨i, j, (hbnd i (by linarith [hmin_nn j])).1, (hbnd i (by linarith [hmin_nn j])).2,
    (hbnd j (by linarith [hmin_nn i])).1, (hbnd j (by linarith [hmin_nn i])).2, rfl⟩

/-- For $n \ge 1$, there are strictly fewer disc boxes in $D(n)$ than unordered pairs of distinct
boxes in $C(n)$: $|D(n)| < \binom{|C(n)|}{2}$. -/
theorem card_discBoxes_lt_unordered_chords {n : ℕ} (hn : 1 ≤ n) :
    (discBoxes n).card < Nat.choose (circleBoxes n).card 2 := by
  have hdiff : ((discBoxes n).card : ℝ) ≤ π * (n : ℝ) ^ 2 + 8 * (n : ℝ) := by
    obtain ⟨_, h2, h3⟩ := card_discBoxes_sub_pi_mul_sq_bounds hn
    linarith
  have hc_lo : (4 : ℝ) * (n : ℝ) ≤ ((circleBoxes n).card : ℝ) := by
    exact_mod_cast four_mul_le_card_circleBoxes hn
  have hpi : π < (4 : ℝ) := by linarith [Real.pi_lt_d6]
  have hc4 : 4 * n ≤ (circleBoxes n).card := four_mul_le_card_circleBoxes hn
  have hD_le : (discBoxes n).card ≤ 4 * n ^ 2 := by
    have hsub : discBoxes n ⊆
        ((Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1) ×ˢ
          Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1))).map (gridBoxEmb hn) := by
      intro B hB
      obtain ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩ := exists_gridBox_index_of_mem_discBoxes hn hB
      exact Finset.mem_map.mpr ⟨(i, j),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi2⟩, Finset.mem_Icc.mpr ⟨hj1, hj2⟩⟩,
        gridBoxEmb_apply hn (i, j)⟩
    calc (discBoxes n).card
        ≤ ((Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1) ×ˢ
            Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)).map (gridBoxEmb hn)).card :=
          Finset.card_le_card hsub
      _ = (Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)).card *
            (Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)).card := by
          rw [Finset.card_map, Finset.card_product]
      _ = (2 * n) * (2 * n) := by rw [Int.card_Icc]; congr 1 <;> omega
      _ = 4 * n ^ 2 := by ring
  have hchoose_eq : Nat.choose (circleBoxes n).card 2 =
      (circleBoxes n).card * ((circleBoxes n).card - 1) / 2 := Nat.choose_two_right _
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hD1 : (discBoxes 1).card ≤ 4 := by
      have hsub : discBoxes 1 ⊆
          ((Finset.Icc (-1 : ℤ) 0 ×ˢ Finset.Icc (-1 : ℤ) 0)).map (gridBoxEmb hn) := by
        intro B hB
        obtain ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩ := exists_gridBox_index_of_mem_discBoxes hn hB
        exact Finset.mem_map.mpr ⟨(i, j),
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, gridBoxEmb_apply hn (i, j)⟩
      calc (discBoxes 1).card
          ≤ ((Finset.Icc (-1 : ℤ) 0 ×ˢ Finset.Icc (-1 : ℤ) 0).map (gridBoxEmb hn)).card :=
            Finset.card_le_card hsub
        _ = 4 := by rw [Finset.card_map, Finset.card_product]; decide
    have hc1 : 4 ≤ (circleBoxes 1).card := hc4
    have hch : 6 ≤ Nat.choose (circleBoxes 1).card 2 := by
      rw [hchoose_eq]
      have : 4 * 3 ≤ (circleBoxes 1).card * ((circleBoxes 1).card - 1) :=
        Nat.mul_le_mul hc1 (by omega)
      omega
    omega
  · by_cases hn3 : n ≤ 2
    · obtain rfl : n = 2 := by omega
      have hc2 : (circleBoxes 2).card = 12 := by
        have h := card_circleBoxes_eq (n := 2) (by decide)
        have hsum : (∑ d ∈ (2 ^ 2).divisors with d % 2 = 1, (-1 : ℤ) ^ (d / 2)) = 1 := by
          decide
        rw [hsum] at h; omega
      have hD2 : (discBoxes 2).card ≤ 16 := by simpa using hD_le
      rw [hc2]
      have hch : Nat.choose 12 2 = 66 := by decide
      omega
    · have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      have hch_lo : (8 : ℝ) * (n : ℝ) ^ 2 - 2 * (n : ℝ) ≤
          (Nat.choose (circleBoxes n).card 2 : ℝ) := by
        have hc4R : (4 : ℝ) * n ≤ (circleBoxes n).card := by exact_mod_cast hc4
        have hchR : ((Nat.choose (circleBoxes n).card 2 : ℕ) : ℝ) =
            ((circleBoxes n).card : ℝ) * (((circleBoxes n).card : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right, Nat.cast_div]
          · rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat]
          · exact Nat.even_mul_pred_self _ |>.two_dvd
          · norm_num
        rw [hchR]
        nlinarith
      have hstrict : π * (n : ℝ) ^ 2 + 8 * (n : ℝ) < 8 * (n : ℝ) ^ 2 - 2 * (n : ℝ) := by
        nlinarith
      exact_mod_cast (lt_of_le_of_lt hdiff (lt_of_lt_of_le hstrict hch_lo))

/-- For $n \ge 1$, $|D(n)| < |T(n)|$: there are strictly fewer disc boxes in $D(n)$ than
ordered discrete chords in $T(n)$. -/
theorem card_discBoxes_lt_card_discreteChords {n : ℕ} (hn : 1 ≤ n) :
    (discBoxes n).card < (discreteChords n).card := by
  rw [card_discreteChords]
  have h1 := card_discBoxes_lt_unordered_chords hn
  rw [Nat.choose_two_right] at h1
  exact lt_of_lt_of_le h1 (Nat.div_le_self _ 2)

/-! ### Semicircle vertical and horizontal arc-box estimates (Proposition 2.3) -/

private theorem card_filter_vertical_upper_sub_le {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ π) :
    |((verticalArcBoxes n α β).card : ℝ) - (Real.cos α - Real.cos β) * n| ≤ 2 := by
  classical
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let colMap : Set (EuclideanSpace ℝ (Fin 2)) → ℤ := fun B ↦
    if h : ∃ i j : ℤ, B = gridBox n i j then h.choose else 0
  have hcolMap_eq (i j : ℤ) : colMap (gridBox n i j) = i := by
    dsimp [colMap]
    have hex : ∃ i' j' : ℤ, gridBox n i j = gridBox n i' j' := ⟨i, j, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact ((gridBox_inj hn).mp hex.choose_spec.choose_spec).1.symm
  let b : ℝ := (n : ℝ) * Real.cos β
  let a : ℝ := (n : ℝ) * Real.cos α
  have hba : b ≤ a :=
    mul_le_mul_of_nonneg_left (Real.strictAntiOn_cos.antitoneOn ⟨hα, hαβ.trans hβ⟩
      ⟨hα.trans hαβ, hβ⟩ hαβ) hnR.le
  -- Step 1: every box in `verticalArcBoxes n α β` satisfies `0 ≤ j`, maps via `colMap` into
  -- `Icc ⌊b⌋ (⌈a⌉ - 1)`, and `colMap` is injective on `verticalArcBoxes n α β`.
  have hmem_prop {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B ∈ verticalArcBoxes n α β) :
      ∃ i j : ℤ, B = gridBox n i j ∧ 0 ≤ j ∧ i ∈ Finset.Icc ⌊b⌋ (⌈a⌉ - 1) := by
    rw [mem_verticalArcBoxes_iff, mem_arcBoxes_iff hn, mem_boxApprox_iff] at hB
    obtain ⟨⟨hBg, q, hqB, hq_arc⟩, _⟩ := hB
    rw [openCircleArc_def] at hq_arc
    obtain ⟨t, ⟨htα, htβ⟩, rfl⟩ := hq_arc
    obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hBg
    rw [mem_interior_gridBox_iff hn, circlePoint_apply_zero, circlePoint_apply_one] at hqB
    have ht_Ioo : t ∈ Ioo 0 π := ⟨hα.trans_lt htα, htβ.trans_le hβ⟩
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_Ioo.1 ht_Ioo.2
    have hj_pos : 0 < j + 1 := by
      have : (0 : ℝ) < ((j : ℝ) + 1) / n := hsin_pos.trans hqB.2.2.2
      exact_mod_cast (div_pos_iff_of_pos_right hnR).mp this
    have hcos_lt : Real.cos t < Real.cos α := Real.strictAntiOn_cos ⟨hα, hαβ.trans hβ⟩
      ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ htα
    have hcos_gt : Real.cos β < Real.cos t := Real.strictAntiOn_cos ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
      ⟨hα.trans hαβ, hβ⟩ htβ
    have hi_lo : ⌊b⌋ ≤ i := by
      have h1 : b - 1 < (i : ℝ) := by
        have := (lt_div_iff₀ hnR).mp (hcos_gt.trans hqB.2.1)
        dsimp [b]; linarith
      exact Int.le_of_lt_add_one (by exact_mod_cast (lt_of_le_of_lt (Int.floor_le b)
        (by linarith : b < (i : ℝ) + 1)))
    have hi_hi : i ≤ ⌈a⌉ - 1 := by
      have h1 : (i : ℝ) < a := by
        have := (div_lt_iff₀ hnR).mp (hqB.1.trans hcos_lt)
        dsimp [a]; linarith
      have h2 : i < ⌈a⌉ := by exact_mod_cast lt_of_lt_of_le h1 (Int.le_ceil a)
      omega
    exact ⟨i, j, rfl, by omega, Finset.mem_Icc.mpr ⟨hi_lo, hi_hi⟩⟩
  have hcol_inj : Set.InjOn colMap (verticalArcBoxes n α β) := by
    intro B₁ hB₁ B₂ hB₂ heq
    obtain ⟨i₁, j₁, rfl, hj₁, _⟩ := hmem_prop hB₁
    obtain ⟨i₂, j₂, rfl, hj₂, _⟩ := hmem_prop hB₂
    rw [hcolMap_eq, hcolMap_eq] at heq; subst heq
    have hentry_x {j : ℤ} (hj : 0 ≤ j) (hBv : gridBox n i₁ j ∈ verticalCircleBoxes n) :
        ∃ t₀ ∈ Ico 0 π, (∀ᶠ t in 𝓝[>] t₀, circlePoint t ∈ interior (gridBox n i₁ j)) ∧
          Real.cos t₀ = ((i₁ : ℝ) + 1) / n := by
      have hvert := mem_verticalCircleBoxes_iff.mp hBv
      rw [isVerticalCircleBox_def] at hvert
      obtain ⟨_, i', j', heq', p, hp, hpv⟩ := hvert
      obtain ⟨rfl, rfl⟩ := (gridBox_inj hn).mp heq'
      obtain ⟨t, ht, _, _, hpost⟩ := (isCircleEntryPoint_def _ _).mp hp
      have hpC : circlePoint t ∈ unitCircle := circlePoint_mem_unitCircle t
      obtain ⟨t₀, ⟨ht₀_Ico, ht₀_eq⟩, _⟩ := existsUnique_angle_Ico_two_pi hpC
      obtain ⟨k, hk⟩ := circlePoint_eq_iff.mp ht₀_eq
      have hk' : t = t₀ + 2 * π * ((-k : ℤ) : ℝ) := by push_cast; linarith
      have hshift : Tendsto (fun s : ℝ ↦ s + 2 * π * ((-k : ℤ) : ℝ)) (𝓝[>] t₀) (𝓝[>] t) := by
        rw [hk']
        exact tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_id.add continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hs ↦ add_lt_add_left hs _⟩
      have hpost₀ : ∀ᶠ s in 𝓝[>] t₀, circlePoint s ∈ interior (gridBox n i₁ j) :=
        (hshift.eventually hpost).mono fun s hs ↦ by rwa [circlePoint_add_two_pi_mul_int] at hs
      have ht₀_lt_pi : t₀ < π := by
        by_contra! hge
        have hIoo : Ioo t₀ (2 * π) ∈ 𝓝[>] t₀ := Ioo_mem_nhdsGT ht₀_Ico.2
        obtain ⟨s, hs1, hs2⟩ := (hpost₀.and hIoo).exists
        rw [mem_interior_gridBox_iff hn, circlePoint_apply_one] at hs1
        have hsin_neg : Real.sin s < 0 := by
          have := Real.sin_neg_of_neg_of_neg_pi_lt (x := s - 2 * π) (by linarith [hs2.1])
            (by linarith [hs2.2])
          rwa [show s - 2 * π = s + (-1 : ℤ) * (2 * π) by ring,
            Real.sin_add_int_mul_two_pi] at this
        have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) / n := div_nonneg (by exact_mod_cast hj) hnR.le
        linarith [hs1.2.2.1]
      have hcos_lt : (i₁ : ℝ) / n < Real.cos t₀ := by
        have hIoo : Ioo t₀ π ∈ 𝓝[>] t₀ := Ioo_mem_nhdsGT ht₀_lt_pi
        obtain ⟨s, hs1, hs2⟩ := (hpost₀.and hIoo).exists
        rw [mem_interior_gridBox_iff hn, circlePoint_apply_zero] at hs1
        have hcos_dec : Real.cos s < Real.cos t₀ :=
          Real.strictAntiOn_cos ⟨ht₀_Ico.1, ht₀_lt_pi.le⟩ ⟨hs2.1.le.trans' ht₀_Ico.1, hs2.2.le⟩
            hs2.1
        exact hs1.1.trans hcos_dec
      have hp0 : p 0 = (i₁ : ℝ) / n ∨ p 0 = ((i₁ : ℝ) + 1) / n :=
        (mem_verticalBoxSides_iff.mp hpv).2
      rw [← ht, ← ht₀_eq, circlePoint_apply_zero] at hp0
      have hp0_eq : Real.cos t₀ = ((i₁ : ℝ) + 1) / n :=
        hp0.elim (fun h ↦ False.elim (hcos_lt.ne' h)) id
      exact ⟨t₀, ⟨ht₀_Ico.1, ht₀_lt_pi⟩, hpost₀, hp0_eq⟩
    have hBv₁ := (mem_verticalArcBoxes_iff.mp hB₁).2
    have hBv₂ := (mem_verticalArcBoxes_iff.mp hB₂).2
    obtain ⟨t₁, ht₁, hpost₁, hcos₁⟩ := hentry_x hj₁ hBv₁
    obtain ⟨t₂, ht₂, hpost₂, hcos₂⟩ := hentry_x hj₂ hBv₂
    have ht_eq : t₁ = t₂ :=
      Real.strictAntiOn_cos.injOn ⟨ht₁.1, ht₁.2.le⟩ ⟨ht₂.1, ht₂.2.le⟩ (hcos₁.trans hcos₂.symm)
    subst ht_eq
    obtain ⟨s, hs1, hs2⟩ := (hpost₁.and hpost₂).exists
    by_contra hne
    exact (disjoint_interior_gridBox hn (fun h ↦ hne (by
      rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]))).notMem_of_mem_left hs1 hs2
  -- Step 2: every column `i ∈ Icc ⌊b⌋ (⌈a⌉ - 2)` produces a box in `verticalArcBoxes n α β`
  -- with `colMap B = i`.
  have hmem_of_Icc {i : ℤ} (hi : i ∈ Finset.Icc ⌊b⌋ (⌈a⌉ - 2)) :
      ∃ B ∈ verticalArcBoxes n α β, colMap B = i := by
    rw [Finset.mem_Icc] at hi
    set m : ℤ := i + 1
    have hb_lt : b < (m : ℝ) := by
      have h1 : (⌊b⌋ : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : ⌊b⌋ + 1 ≤ m)
      linarith [Int.lt_floor_add_one b]
    have hm_lt_a : (m : ℝ) < a := by
      have h1 : m ≤ ⌈a⌉ - 1 := by omega
      have h2 : (m : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ ⌈a⌉)
      linarith [Int.ceil_lt_add_one a]
    have hcos_bt : Real.cos β < (m : ℝ) / n :=
      (lt_div_iff₀ hnR).mpr (by dsimp [b] at hb_lt; linarith)
    have hcos_at : (m : ℝ) / n < Real.cos α :=
      (div_lt_iff₀ hnR).mpr (by dsimp [a] at hm_lt_a; linarith)
    have hx_bounds : -1 < (m : ℝ) / n ∧ (m : ℝ) / n < 1 :=
      ⟨lt_of_le_of_lt (Real.neg_one_le_cos β) hcos_bt,
       lt_of_lt_of_le hcos_at (Real.cos_le_one α)⟩
    set t₀ : ℝ := Real.arccos ((m : ℝ) / n)
    have ht₀_Ioo : t₀ ∈ Ioo α β := by
      have ht₀_cos : Real.cos t₀ = (m : ℝ) / n := Real.cos_arccos hx_bounds.1.le hx_bounds.2.le
      have ht₀_mem : t₀ ∈ Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have ht₀_gt : α < t₀ :=
        (Real.strictAntiOn_cos.lt_iff_gt ht₀_mem ⟨hα, hαβ.trans hβ⟩).mp (ht₀_cos ▸ hcos_at)
      have ht₀_lt : t₀ < β :=
        (Real.strictAntiOn_cos.lt_iff_gt ⟨hα.trans hαβ, hβ⟩ ht₀_mem).mp (ht₀_cos ▸ hcos_bt)
      exact ⟨ht₀_gt, ht₀_lt⟩
    have ht₀_0pi : t₀ ∈ Ioo 0 π := ⟨hα.trans_lt ht₀_Ioo.1, ht₀_Ioo.2.trans_le hβ⟩
    have hsin_pos : 0 < Real.sin t₀ := Real.sin_pos_of_pos_of_lt_pi ht₀_0pi.1 ht₀_0pi.2
    have hcos_t₀ : Real.cos t₀ = (m : ℝ) / n := Real.cos_arccos hx_bounds.1.le hx_bounds.2.le
    by_cases hm_pos : 0 < m
    · set j : ℤ := ⌊(n : ℝ) * Real.sin t₀⌋
      have hj_nn : 0 ≤ j := Int.floor_nonneg.mpr (mul_nonneg hnR.le hsin_pos.le)
      have hj_lo : (j : ℝ) / n ≤ Real.sin t₀ :=
        (div_le_iff₀ hnR).mpr (by linarith [Int.floor_le ((n : ℝ) * Real.sin t₀)])
      have hj_hi : Real.sin t₀ < ((j : ℝ) + 1) / n :=
        (lt_div_iff₀ hnR).mpr (by linarith [Int.lt_floor_add_one ((n : ℝ) * Real.sin t₀)])
      have ht₀_lt_pi2 : t₀ < π / 2 := by
        have hcos_pos : 0 < Real.cos t₀ := by rw [hcos_t₀]; positivity
        by_contra! hge
        linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
          (ht₀_0pi.2.le.trans (by linarith [Real.pi_pos]))]
      have hpost_in : ∀ᶠ t in 𝓝[>] t₀, circlePoint t ∈ interior (gridBox n i j) := by
        have hnear : ∀ᶠ t in 𝓝[>] t₀, Real.cos t > (i : ℝ) / n ∧ Real.sin t < ((j : ℝ) + 1) / n ∧
            t ∈ Ioo t₀ (π / 2) := by
          have h1 : ∀ᶠ t in 𝓝[>] t₀, (i : ℝ) / n < Real.cos t :=
            (Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (isOpen_Ioi.mem_nhds (by
                rw [hcos_t₀]
                exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : i < m)) hnR))
          have h2 : ∀ᶠ t in 𝓝[>] t₀, Real.sin t < ((j : ℝ) + 1) / n :=
            (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (isOpen_Iio.mem_nhds hj_hi)
          exact h1.and (h2.and (Ioo_mem_nhdsGT ht₀_lt_pi2))
        filter_upwards [hnear] with t ⟨h1, h2, ht1, ht2⟩
        rw [mem_interior_gridBox_iff hn, circlePoint_apply_zero, circlePoint_apply_one]
        have hcos_lt : Real.cos t < ((i : ℝ) + 1) / n := by
          rw [show ((i : ℝ) + 1) / n = (m : ℝ) / n by push_cast [m]; ring, ← hcos_t₀]
          exact Real.strictAntiOn_cos
            ⟨ht₀_0pi.1.le, ht₀_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩
            ⟨ht₀_0pi.1.le.trans ht1.le, ht2.le.trans (by linarith [Real.pi_pos])⟩ ht1
        have hsin_gt : (j : ℝ) / n < Real.sin t := lt_of_le_of_lt hj_lo
          (Real.strictMonoOn_sin ⟨by linarith [ht₀_0pi.1, Real.pi_pos], ht₀_lt_pi2.le⟩
            ⟨by linarith [ht₀_0pi.1, ht1, Real.pi_pos], ht2.le⟩ ht1)
        exact ⟨h1, hcos_lt, hsin_gt, h2⟩
      have hpre_out : ∀ᶠ t in 𝓝[<] t₀, circlePoint t ∉ gridBox n i j := by
        filter_upwards [Ioo_mem_nhdsLT ht₀_0pi.1] with t ⟨ht1, ht2⟩
        rw [mem_gridBox_iff, circlePoint_apply_zero, not_and_or, not_and_or]
        right; left; apply not_le.mpr
        rw [show ((i : ℝ) + 1) / n = (m : ℝ) / n by push_cast [m]; ring, ← hcos_t₀]
        exact Real.strictAntiOn_cos ⟨ht1.le, ht2.le.trans ht₀_0pi.2.le⟩
          ⟨ht₀_0pi.1.le, ht₀_0pi.2.le⟩ ht2
      have hmem_box : circlePoint t₀ ∈ gridBox n i j := by
        rw [mem_gridBox_iff, circlePoint_apply_zero, circlePoint_apply_one, hcos_t₀,
          show ((i : ℝ) + 1) / n = (m : ℝ) / n by push_cast [m]; ring]
        exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i ≤ m)) hnR.le, le_rfl,
          hj_lo, hj_hi.le⟩
      have hentry : IsCircleEntryPoint (gridBox n i j) (circlePoint t₀) :=
        (isCircleEntryPoint_def _ _).mpr ⟨t₀, rfl, hmem_box, hpre_out, hpost_in⟩
      have harc : gridBox n i j ∈ arcBoxes n α β := by
        rw [mem_arcBoxes_iff hn, mem_boxApprox_iff]
        refine ⟨mem_gridBoxes_iff.mpr ⟨i, j, rfl⟩, ?_⟩
        obtain ⟨t, ht_in, ht_arc⟩ := (hpost_in.and (Ioo_mem_nhdsGT ht₀_Ioo.2)).exists
        have ht_mem_arc : circlePoint t ∈ openCircleArc α β := by
          rw [openCircleArc_def]
          exact ⟨t, ⟨ht₀_Ioo.1.trans ht_arc.1, ht_arc.2⟩, rfl⟩
        exact ⟨circlePoint t, ht_in, ht_mem_arc⟩
      have hBc : gridBox n i j ∈ circleBoxes n := arcBoxes_subset_circleBoxes n α β harc
      have hvside : circlePoint t₀ ∈ verticalBoxSides n i j := by
        rw [mem_verticalBoxSides_iff, circlePoint_apply_zero, hcos_t₀]
        exact ⟨hmem_box, Or.inr (by push_cast [m]; ring)⟩
      have hBv : gridBox n i j ∈ verticalCircleBoxes n :=
        mem_verticalCircleBoxes_iff.mpr
          ((isVerticalCircleBox_def n (gridBox n i j)).mpr
            ⟨hBc, i, j, rfl, circlePoint t₀, hentry, hvside⟩)
      exact ⟨gridBox n i j, mem_verticalArcBoxes_iff.mpr ⟨harc, hBv⟩, hcolMap_eq i j⟩
    · set j : ℤ := ⌈(n : ℝ) * Real.sin t₀⌉ - 1
      have hj_nn : 0 ≤ j := by
        have hpos : 0 < (n : ℝ) * Real.sin t₀ := mul_pos hnR hsin_pos
        have : 0 < ⌈(n : ℝ) * Real.sin t₀⌉ := Int.ceil_pos.mpr hpos
        omega
      have hj_lo : (j : ℝ) / n < Real.sin t₀ := by
        have : (j : ℝ) < (n : ℝ) * Real.sin t₀ := by
          have := Int.ceil_lt_add_one ((n : ℝ) * Real.sin t₀)
          dsimp [j]; push_cast; linarith
        exact (div_lt_iff₀ hnR).mpr (by linarith)
      have hj_hi : Real.sin t₀ ≤ ((j : ℝ) + 1) / n := by
        have : (n : ℝ) * Real.sin t₀ ≤ (j : ℝ) + 1 := by
          have := Int.le_ceil ((n : ℝ) * Real.sin t₀)
          dsimp [j]; push_cast; linarith
        exact (le_div_iff₀ hnR).mpr (by linarith)
      have hpi2_le_t₀ : π / 2 ≤ t₀ := by
        have hcos_np : Real.cos t₀ ≤ 0 := by
          rw [hcos_t₀]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : m ≤ 0))
            hnR.le
        by_contra! hlt
        linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₀_0pi.1], hlt⟩]
      have hpost_in : ∀ᶠ t in 𝓝[>] t₀, circlePoint t ∈ interior (gridBox n i j) := by
        have hnear : ∀ᶠ t in 𝓝[>] t₀, Real.cos t > (i : ℝ) / n ∧ Real.sin t > (j : ℝ) / n ∧
            t ∈ Ioo t₀ π := by
          have h1 : ∀ᶠ t in 𝓝[>] t₀, (i : ℝ) / n < Real.cos t :=
            (Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (isOpen_Ioi.mem_nhds (by
                rw [hcos_t₀]
                exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : i < m)) hnR))
          have h2 : ∀ᶠ t in 𝓝[>] t₀, (j : ℝ) / n < Real.sin t :=
            (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (isOpen_Ioi.mem_nhds hj_lo)
          exact h1.and (h2.and (Ioo_mem_nhdsGT ht₀_0pi.2))
        filter_upwards [hnear] with t ⟨h1, h2, ht1, ht2⟩
        rw [mem_interior_gridBox_iff hn, circlePoint_apply_zero, circlePoint_apply_one]
        have hcos_lt : Real.cos t < ((i : ℝ) + 1) / n := by
          rw [show ((i : ℝ) + 1) / n = (m : ℝ) / n by push_cast [m]; ring, ← hcos_t₀]
          exact Real.strictAntiOn_cos ⟨ht₀_0pi.1.le, ht₀_0pi.2.le⟩
            ⟨ht₀_0pi.1.le.trans ht1.le, ht2.le⟩ ht1
        have hsin_lt : Real.sin t < ((j : ℝ) + 1) / n := by
          refine lt_of_lt_of_le ?_ hj_hi
          have hcos_sin : Real.cos (t - π / 2) = Real.sin t := Real.cos_sub_pi_div_two t
          have hcos_sin0 : Real.cos (t₀ - π / 2) = Real.sin t₀ := Real.cos_sub_pi_div_two t₀
          rw [← hcos_sin, ← hcos_sin0]
          exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            (by linarith)
        exact ⟨h1, hcos_lt, h2, hsin_lt⟩
      have hpre_out : ∀ᶠ t in 𝓝[<] t₀, circlePoint t ∉ gridBox n i j := by
        filter_upwards [Ioo_mem_nhdsLT ht₀_0pi.1] with t ⟨ht1, ht2⟩
        rw [mem_gridBox_iff, circlePoint_apply_zero, not_and_or, not_and_or]
        right; left; apply not_le.mpr
        rw [show ((i : ℝ) + 1) / n = (m : ℝ) / n by push_cast [m]; ring, ← hcos_t₀]
        exact Real.strictAntiOn_cos ⟨ht1.le, ht2.le.trans ht₀_0pi.2.le⟩
          ⟨ht₀_0pi.1.le, ht₀_0pi.2.le⟩ ht2
      have hmem_box : circlePoint t₀ ∈ gridBox n i j := by
        rw [mem_gridBox_iff, circlePoint_apply_zero, circlePoint_apply_one, hcos_t₀,
          show ((i : ℝ) + 1) / n = (m : ℝ) / n by push_cast [m]; ring]
        exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i ≤ m)) hnR.le, le_rfl,
          hj_lo.le, hj_hi⟩
      have hentry : IsCircleEntryPoint (gridBox n i j) (circlePoint t₀) :=
        (isCircleEntryPoint_def _ _).mpr ⟨t₀, rfl, hmem_box, hpre_out, hpost_in⟩
      have harc : gridBox n i j ∈ arcBoxes n α β := by
        rw [mem_arcBoxes_iff hn, mem_boxApprox_iff]
        refine ⟨mem_gridBoxes_iff.mpr ⟨i, j, rfl⟩, ?_⟩
        obtain ⟨t, ht_in, ht_arc⟩ := (hpost_in.and (Ioo_mem_nhdsGT ht₀_Ioo.2)).exists
        have ht_mem_arc : circlePoint t ∈ openCircleArc α β := by
          rw [openCircleArc_def]
          exact ⟨t, ⟨ht₀_Ioo.1.trans ht_arc.1, ht_arc.2⟩, rfl⟩
        exact ⟨circlePoint t, ht_in, ht_mem_arc⟩
      have hBc : gridBox n i j ∈ circleBoxes n := arcBoxes_subset_circleBoxes n α β harc
      have hvside : circlePoint t₀ ∈ verticalBoxSides n i j := by
        rw [mem_verticalBoxSides_iff, circlePoint_apply_zero, hcos_t₀]
        exact ⟨hmem_box, Or.inr (by push_cast [m]; ring)⟩
      have hBv : gridBox n i j ∈ verticalCircleBoxes n :=
        mem_verticalCircleBoxes_iff.mpr
          ((isVerticalCircleBox_def n (gridBox n i j)).mpr
            ⟨hBc, i, j, rfl, circlePoint t₀, hentry, hvside⟩)
      exact ⟨gridBox n i j, mem_verticalArcBoxes_iff.mpr ⟨harc, hBv⟩, hcolMap_eq i j⟩
  have hup_card : ((verticalArcBoxes n α β).card : ℝ) ≤ a - b + 2 := by
    have hcard_le : (verticalArcBoxes n α β).card ≤ (Finset.Icc ⌊b⌋ (⌈a⌉ - 1)).card :=
      Finset.card_le_card_of_injOn colMap
        (fun _ hB ↦ by obtain ⟨_, _, rfl, _, hmem⟩ := hmem_prop hB; rwa [hcolMap_eq])
        hcol_inj
    have hIcc_le : ((Finset.Icc ⌊b⌋ (⌈a⌉ - 1)).card : ℝ) ≤ a - b + 2 := by
      rw [Int.card_Icc]
      by_cases hle : ⌊b⌋ ≤ ⌈a⌉ - 1
      · have htoNat : ((⌈a⌉ - 1 + 1 - ⌊b⌋).toNat : ℝ) = (⌈a⌉ : ℝ) - (⌊b⌋ : ℝ) := by
          have h0 : (0 : ℤ) ≤ ⌈a⌉ - 1 + 1 - ⌊b⌋ := by omega
          have hcast : ((⌈a⌉ - 1 + 1 - ⌊b⌋).toNat : ℝ) = ((⌈a⌉ - 1 + 1 - ⌊b⌋ : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg h0
          rw [hcast]; push_cast; ring
        rw [htoNat]
        linarith [Int.ceil_lt_add_one a, Int.lt_floor_add_one b]
      · have : (⌈a⌉ - 1 + 1 - ⌊b⌋).toNat = 0 := Int.toNat_of_nonpos (by omega)
        rw [this, Nat.cast_zero]
        linarith
    exact le_trans (Nat.cast_le.mpr hcard_le) hIcc_le
  have hlo_card : a - b - 2 ≤ ((verticalArcBoxes n α β).card : ℝ) := by
    have hcard_ge : (Finset.Icc ⌊b⌋ (⌈a⌉ - 2)).card ≤ (verticalArcBoxes n α β).card := by
      let g : ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
        if hi : i ∈ Finset.Icc ⌊b⌋ (⌈a⌉ - 2) then (hmem_of_Icc hi).choose else ∅
      refine Finset.card_le_card_of_injOn g (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      · simp only [Finset.mem_coe] at hi
        dsimp [g]; rw [dite_eq_left hi]
        exact (hmem_of_Icc hi).choose_spec.1
      · simp only [Finset.mem_coe] at hi₁ hi₂
        dsimp [g] at heq
        rw [dite_eq_left hi₁, dite_eq_left hi₂] at heq
        have h1 := (hmem_of_Icc hi₁).choose_spec.2
        have h2 := (hmem_of_Icc hi₂).choose_spec.2
        rw [← h1, ← h2, heq]
    have hIcc_ge : a - b - 2 ≤ ((Finset.Icc ⌊b⌋ (⌈a⌉ - 2)).card : ℝ) := by
      rw [Int.card_Icc]
      by_cases hle : ⌊b⌋ ≤ ⌈a⌉ - 1
      · have htoNat : ((⌈a⌉ - 2 + 1 - ⌊b⌋).toNat : ℝ) = (⌈a⌉ : ℝ) - 1 - (⌊b⌋ : ℝ) := by
          have h0 : (0 : ℤ) ≤ ⌈a⌉ - 2 + 1 - ⌊b⌋ := by omega
          have hcast : ((⌈a⌉ - 2 + 1 - ⌊b⌋).toNat : ℝ) = ((⌈a⌉ - 2 + 1 - ⌊b⌋ : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg h0
          rw [hcast]; push_cast; ring
        rw [htoNat]
        linarith [Int.le_ceil a, Int.floor_le b]
      · have hlt : (⌈a⌉ : ℝ) ≤ (⌊b⌋ : ℝ) := by exact_mod_cast (by omega : ⌈a⌉ ≤ ⌊b⌋)
        have h0 : a - b ≤ 0 := by linarith [Int.le_ceil a, Int.floor_le b]
        linarith [Nat.cast_nonneg (α := ℝ) ((⌈a⌉ - 2 + 1 - ⌊b⌋).toNat)]
    exact le_trans hIcc_ge (Nat.cast_le.mpr hcard_ge)
  rw [show (Real.cos α - Real.cos β) * n = a - b by dsimp [a, b]; ring]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Proposition 2.3(1a)** (upper semicircle vertical boxes, uniform bound): for all $n \ge 1$
and $0 \le \alpha \le \beta \le \pi$,
$||C_{\alpha,\beta,\mathrm{v}}(n)| - (-\cos t)|_\alpha^\beta \cdot n| \le 2$. -/
theorem abs_card_verticalArcBoxes_sub_cos_le {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ π) :
    |((verticalArcBoxes n α β).card : ℝ) - (Real.cos α - Real.cos β) * n| ≤ 2 :=
  card_filter_vertical_upper_sub_le hn hα hαβ hβ

/-- **Proposition 2.3(1a)** (asymptotic $O(1)$ form). -/
theorem card_verticalArcBoxes_sub_cos_isBigO {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ π) :
    (fun n : ℕ ↦ ((verticalArcBoxes n α β).card : ℝ) - (Real.cos α - Real.cos β) * n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  simpa using abs_card_verticalArcBoxes_sub_cos_le hn hα hαβ hβ

private lemma rot90_image_verticalArcBoxes {n : ℕ} (hn : 1 ≤ n) (α β : ℝ) :
    (verticalArcBoxes n α β).map ⟨fun B ↦ rot90 '' B, Set.image_injective.mpr rot90.injective⟩ =
      horizontalArcBoxes n (α + π / 2) (β + π / 2) := by
  ext B
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_verticalArcBoxes_iff,
    mem_horizontalArcBoxes_iff]
  refine ⟨fun ⟨A, ⟨hAa, hAv⟩, hAB⟩ ↦ ?_, fun ⟨hBa, hBh⟩ ↦ ?_⟩
  · subst hAB
    refine ⟨?_, ?_⟩
    · rw [← rot90_image_arcBoxes hn, Finset.mem_map]; exact ⟨A, hAa, rfl⟩
    · rw [← rot90_image_verticalCircleBoxes hn, Finset.mem_map]; exact ⟨A, hAv, rfl⟩
  · rw [← rot90_image_arcBoxes hn, Finset.mem_map] at hBa
    rw [← rot90_image_verticalCircleBoxes hn, Finset.mem_map] at hBh
    obtain ⟨A₁, hA₁a, hA₁B⟩ := hBa
    obtain ⟨A₂, hA₂v, hA₂B⟩ := hBh
    have hAeq : A₁ = A₂ := Set.image_injective.mpr rot90.injective (hA₁B.trans hA₂B.symm)
    subst hAeq
    exact ⟨A₁, ⟨hA₁a, hA₂v⟩, hA₁B⟩

private lemma rot90_image_horizontalArcBoxes {n : ℕ} (hn : 1 ≤ n) (α β : ℝ) :
    (horizontalArcBoxes n α β).map ⟨fun B ↦ rot90 '' B, Set.image_injective.mpr rot90.injective⟩ =
      verticalArcBoxes n (α + π / 2) (β + π / 2) := by
  ext B
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_horizontalArcBoxes_iff,
    mem_verticalArcBoxes_iff]
  refine ⟨fun ⟨A, ⟨hAa, hAh⟩, hAB⟩ ↦ ?_, fun ⟨hBa, hBv⟩ ↦ ?_⟩
  · subst hAB
    refine ⟨?_, ?_⟩
    · rw [← rot90_image_arcBoxes hn, Finset.mem_map]; exact ⟨A, hAa, rfl⟩
    · rw [← rot90_image_horizontalCircleBoxes hn, Finset.mem_map]; exact ⟨A, hAh, rfl⟩
  · rw [← rot90_image_arcBoxes hn, Finset.mem_map] at hBa
    rw [← rot90_image_horizontalCircleBoxes hn, Finset.mem_map] at hBv
    obtain ⟨A₁, hA₁a, hA₁B⟩ := hBa
    obtain ⟨A₂, hA₂h, hA₂B⟩ := hBv
    have hAeq : A₁ = A₂ := Set.image_injective.mpr rot90.injective (hA₁B.trans hA₂B.symm)
    subst hAeq
    exact ⟨A₁, ⟨hA₁a, hA₂h⟩, hA₁B⟩

/-- **Proposition 2.3(2a)** (right semicircle horizontal boxes, uniform bound): for all $n \ge 1$
and $-\pi/2 \le \alpha \le \beta \le \pi/2$,
$||C_{\alpha,\beta,\mathrm{h}}(n)| - [\sin t]_\alpha^\beta \cdot n| \le 2$. -/
theorem abs_card_horizontalArcBoxes_sub_sin_le {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hα : -(π / 2) ≤ α) (hαβ : α ≤ β) (hβ : β ≤ π / 2) :
    |((horizontalArcBoxes n α β).card : ℝ) - (Real.sin β - Real.sin α) * n| ≤ 2 := by
  have hrot := congrArg Finset.card (rot90_image_horizontalArcBoxes hn α β)
  rw [Finset.card_map] at hrot
  have h1 := abs_card_verticalArcBoxes_sub_cos_le hn (by linarith : 0 ≤ α + π / 2)
    (by linarith) (by linarith : β + π / 2 ≤ π)
  rwa [← hrot, Real.cos_add_pi_div_two, Real.cos_add_pi_div_two,
    show -Real.sin α - -Real.sin β = Real.sin β - Real.sin α by ring] at h1

/-- **Proposition 2.3(2a)** (asymptotic $O(1)$ form). -/
theorem card_horizontalArcBoxes_sub_sin_isBigO {α β : ℝ}
    (hα : -(π / 2) ≤ α) (hαβ : α ≤ β) (hβ : β ≤ π / 2) :
    (fun n : ℕ ↦ ((horizontalArcBoxes n α β).card : ℝ) - (Real.sin β - Real.sin α) * n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  simpa using abs_card_horizontalArcBoxes_sub_sin_le hn hα hαβ hβ

/-- **Proposition 2.3(1b)** (lower semicircle vertical boxes, uniform bound): for all $n \ge 1$
and $\pi \le \alpha \le \beta \le 2\pi$,
$||C_{\alpha,\beta,\mathrm{v}}(n)| - [\cos t]_\alpha^\beta \cdot n| \le 2$. -/
theorem abs_card_verticalArcBoxes_lower_sub_cos_le {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hα : π ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * π) :
    |((verticalArcBoxes n α β).card : ℝ) - (Real.cos β - Real.cos α) * n| ≤ 2 := by
  have hrot1 := congrArg Finset.card (rot90_image_verticalArcBoxes hn (α - π) (β - π))
  have hrot2 := congrArg Finset.card (rot90_image_horizontalArcBoxes hn (α - π / 2) (β - π / 2))
  rw [Finset.card_map, show α - π + π / 2 = α - π / 2 by ring,
    show β - π + π / 2 = β - π / 2 by ring] at hrot1
  rw [Finset.card_map, sub_add_cancel, sub_add_cancel] at hrot2
  have hcard : (verticalArcBoxes n (α - π) (β - π)).card = (verticalArcBoxes n α β).card :=
    hrot1.trans hrot2
  have h1 := abs_card_verticalArcBoxes_sub_cos_le hn (by linarith : 0 ≤ α - π)
    (by linarith) (by linarith : β - π ≤ π)
  rwa [hcard, Real.cos_sub_pi, Real.cos_sub_pi,
    show -Real.cos α - -Real.cos β = Real.cos β - Real.cos α by ring] at h1

/-- **Proposition 2.3(1b)** (asymptotic $O(1)$ form). -/
theorem card_verticalArcBoxes_lower_sub_cos_isBigO {α β : ℝ}
    (hα : π ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * π) :
    (fun n : ℕ ↦ ((verticalArcBoxes n α β).card : ℝ) - (Real.cos β - Real.cos α) * n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  simpa using abs_card_verticalArcBoxes_lower_sub_cos_le hn hα hαβ hβ

/-- **Proposition 2.3(2b)** (left semicircle horizontal boxes, uniform bound): for all $n \ge 1$
and $\pi/2 \le \alpha \le \beta \le 3\pi/2$,
$||C_{\alpha,\beta,\mathrm{h}}(n)| - [-\sin t]_\alpha^\beta \cdot n| \le 2$. -/
theorem abs_card_horizontalArcBoxes_left_sub_sin_le {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hα : π / 2 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 3 * π / 2) :
    |((horizontalArcBoxes n α β).card : ℝ) - (Real.sin α - Real.sin β) * n| ≤ 2 := by
  have hrot := congrArg Finset.card (rot90_image_horizontalArcBoxes hn α β)
  rw [Finset.card_map] at hrot
  have h1 := abs_card_verticalArcBoxes_lower_sub_cos_le hn (by linarith : π ≤ α + π / 2)
    (by linarith) (by linarith : β + π / 2 ≤ 2 * π)
  rwa [← hrot, Real.cos_add_pi_div_two, Real.cos_add_pi_div_two,
    show -Real.sin β - -Real.sin α = Real.sin α - Real.sin β by ring] at h1

/-- **Proposition 2.3(2b)** (asymptotic $O(1)$ form). -/
theorem card_horizontalArcBoxes_left_sub_sin_isBigO {α β : ℝ}
    (hα : π / 2 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 3 * π / 2) :
    (fun n : ℕ ↦ ((horizontalArcBoxes n α β).card : ℝ) - (Real.sin α - Real.sin β) * n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  simpa using abs_card_horizontalArcBoxes_left_sub_sin_le hn hα hαβ hβ

/-! ### Quadrant arc-box approximations and clock-hand corollary
(Proposition 2.4 & Corollary 2.7) -/

/-- Quadrant 1 ($\theta \in [0, \pi/2]$) arc-box density antiderivative $\sin t - \cos t$. -/
noncomputable def quadrantTrig₁ (t : ℝ) : ℝ := Real.sin t - Real.cos t
/-- Quadrant 2 ($\theta \in [\pi/2, \pi]$) arc-box density antiderivative $-\sin t - \cos t$. -/
noncomputable def quadrantTrig₂ (t : ℝ) : ℝ := -Real.sin t - Real.cos t
/-- Quadrant 3 ($\theta \in [\pi, 3\pi/2]$) arc-box density antiderivative $-\sin t + \cos t$. -/
noncomputable def quadrantTrig₃ (t : ℝ) : ℝ := -Real.sin t + Real.cos t
/-- Quadrant 4 ($\theta \in [3\pi/2, 2\pi]$) arc-box density antiderivative $\sin t + \cos t$. -/
noncomputable def quadrantTrig₄ (t : ℝ) : ℝ := Real.sin t + Real.cos t

theorem quadrantTrig₁_def (t : ℝ) : quadrantTrig₁ t = Real.sin t - Real.cos t := by rfl
theorem quadrantTrig₂_def (t : ℝ) : quadrantTrig₂ t = -Real.sin t - Real.cos t := by rfl
theorem quadrantTrig₃_def (t : ℝ) : quadrantTrig₃ t = -Real.sin t + Real.cos t := by rfl
theorem quadrantTrig₄_def (t : ℝ) : quadrantTrig₄ t = Real.sin t + Real.cos t := by rfl

private theorem arcBoxes_card_decomp {n : ℕ} (hn : 1 ≤ n) (α β : ℝ) :
    (arcBoxes n α β).card + ((arcBoxes n α β ∩ vertexEntryCircleBoxes n).card : ℕ) =
      (verticalArcBoxes n α β).card + (horizontalArcBoxes n α β).card := by
  have hpart : verticalArcBoxes n α β ∪ horizontalArcBoxes n α β = arcBoxes n α β := by
    rw [verticalArcBoxes_def, horizontalArcBoxes_def, ← Finset.inter_union_distrib_left,
      verticalCircleBoxes_union_horizontalCircleBoxes hn]
    exact Finset.inter_eq_left.mpr (arcBoxes_subset_circleBoxes n α β)
  have hinter : verticalArcBoxes n α β ∩ horizontalArcBoxes n α β =
      arcBoxes n α β ∩ vertexEntryCircleBoxes n := by
    ext B; simp [mem_verticalArcBoxes_iff, mem_horizontalArcBoxes_iff,
      mem_vertexEntryCircleBoxes_iff, and_assoc, and_left_comm]
  rw [← hinter, ← hpart]
  exact Finset.card_union_add_card_inter (verticalArcBoxes n α β) (horizontalArcBoxes n α β)

private theorem arcBoxes_quad_decomp {ε : ℝ} (hε : 0 < ε) (α β : ℝ) :
    let Δn : ℕ → ℝ := fun n ↦ ((arcBoxes n α β ∩ vertexEntryCircleBoxes n).card : ℝ)
    (∀ n : ℕ, 1 ≤ n →
      ((arcBoxes n α β).card : ℝ) =
        ((verticalArcBoxes n α β).card : ℝ) + ((horizontalArcBoxes n α β).card : ℝ) - Δn n) ∧
    (∃ C > 0, ∀ n : ℕ, 1 ≤ n → 0 ≤ Δn n ∧ Δn n ≤ ((arcBoxes n α β).card : ℝ) ∧
      Δn n ≤ C * (n : ℝ) ^ ε) := by
  intro Δn
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have h := arcBoxes_card_decomp hn α β
    have hR : ((arcBoxes n α β).card : ℝ) + Δn n =
        ((verticalArcBoxes n α β).card : ℝ) + ((horizontalArcBoxes n α β).card : ℝ) := by
      dsimp [Δn]; exact_mod_cast h
    linarith
  · obtain ⟨C, hC, hbd⟩ := exists_card_vertexEntryCircleBoxes_le_rpow hε
    refine ⟨C, hC, fun n hn ↦ ⟨Nat.cast_nonneg _, ?_, ?_⟩⟩
    · dsimp [Δn]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    · exact le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
        (hbd n hn)

/-- **Proposition 2.4** (, Quadrant 1): for any fixed $\varepsilon > 0$
and $0 \le \alpha \le \beta \le \pi/2$, there exist $E, \Delta : \mathbb{N} \to \mathbb{R}$
such that for all $n \ge 1$,
$|C_{\alpha,\beta}(n)| = [\sin t - \cos t]_\alpha^\beta \cdot n + E(n) - \Delta(n)$, with
$|E(n)| \le 4$ (`E =O[atTop] 1`) and
$0 \le \Delta(n) \le \min([\sin t - \cos t]_\alpha^\beta \cdot n + E(n),\; C n^\varepsilon)$. -/
theorem exists_card_arcBoxes_quad₁ {ε : ℝ} (hε : 0 < ε) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ π / 2) :
    ∃ (E Δ : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, 1 ≤ n →
        ((arcBoxes n α β).card : ℝ) =
          (quadrantTrig₁ β - quadrantTrig₁ α) * n + E n - Δ n ∧
        |E n| ≤ 4 ∧
        0 ≤ Δ n ∧
        Δ n ≤ min ((quadrantTrig₁ β - quadrantTrig₁ α) * n + E n) (C * (n : ℝ) ^ ε)) ∧
      E =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  let E : ℕ → ℝ := fun n ↦
    ((verticalArcBoxes n α β).card : ℝ) - (Real.cos α - Real.cos β) * n +
    (((horizontalArcBoxes n α β).card : ℝ) - (Real.sin β - Real.sin α) * n)
  let Δ : ℕ → ℝ := fun n ↦ ((arcBoxes n α β ∩ vertexEntryCircleBoxes n).card : ℝ)
  obtain ⟨hdec, C, hC, hΔ⟩ := arcBoxes_quad_decomp hε α β
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ 4 := fun n hn ↦ by
    have hv := abs_card_verticalArcBoxes_sub_cos_le hn hα hαβ (hβ.trans (by linarith [Real.pi_pos]))
    have hh := abs_card_horizontalArcBoxes_sub_sin_le hn
      (by linarith [Real.pi_pos] : -(π / 2) ≤ α) hαβ hβ
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨E, Δ, C, hC, fun n hn ↦ ?_, Asymptotics.IsBigO.of_bound 4
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by simpa using hE_bd n hn⟩)⟩
  have hmain : ((arcBoxes n α β).card : ℝ) =
      (quadrantTrig₁ β - quadrantTrig₁ α) * n + E n - Δ n := by
    have hd := hdec n hn
    dsimp [E, Δ, quadrantTrig₁] at hd ⊢; linarith
  obtain ⟨hΔ0, hΔ_card, hΔ_rpow⟩ := hΔ n hn
  have hΔ_le_rhs : Δ n ≤ (quadrantTrig₁ β - quadrantTrig₁ α) * n + E n := by
    have hcard_nn : (0 : ℝ) ≤ (arcBoxes n α β).card := Nat.cast_nonneg _
    linarith
  exact ⟨hmain, hE_bd n hn, hΔ0, le_min hΔ_le_rhs hΔ_rpow⟩

/-- **Proposition 2.4** (Quadrant 2, $\pi/2 \le \alpha \le \beta \le \pi$). -/
theorem exists_card_arcBoxes_quad₂ {ε : ℝ} (hε : 0 < ε) {α β : ℝ}
    (hα : π / 2 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ π) :
    ∃ (E Δ : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, 1 ≤ n →
        ((arcBoxes n α β).card : ℝ) =
          (quadrantTrig₂ β - quadrantTrig₂ α) * n + E n - Δ n ∧
        |E n| ≤ 4 ∧
        0 ≤ Δ n ∧
        Δ n ≤ min ((quadrantTrig₂ β - quadrantTrig₂ α) * n + E n) (C * (n : ℝ) ^ ε)) ∧
      E =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  let E : ℕ → ℝ := fun n ↦
    ((verticalArcBoxes n α β).card : ℝ) - (Real.cos α - Real.cos β) * n +
    (((horizontalArcBoxes n α β).card : ℝ) - (Real.sin α - Real.sin β) * n)
  let Δ : ℕ → ℝ := fun n ↦ ((arcBoxes n α β ∩ vertexEntryCircleBoxes n).card : ℝ)
  obtain ⟨hdec, C, hC, hΔ⟩ := arcBoxes_quad_decomp hε α β
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ 4 := fun n hn ↦ by
    have hv := abs_card_verticalArcBoxes_sub_cos_le hn
      (by linarith [Real.pi_pos] : 0 ≤ α) hαβ hβ
    have hh := abs_card_horizontalArcBoxes_left_sub_sin_le hn hα hαβ
      (hβ.trans (by linarith [Real.pi_pos]))
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨E, Δ, C, hC, fun n hn ↦ ?_, Asymptotics.IsBigO.of_bound 4
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by simpa using hE_bd n hn⟩)⟩
  have hmain : ((arcBoxes n α β).card : ℝ) =
      (quadrantTrig₂ β - quadrantTrig₂ α) * n + E n - Δ n := by
    have hd := hdec n hn
    dsimp [E, Δ, quadrantTrig₂] at hd ⊢; linarith
  obtain ⟨hΔ0, hΔ_card, hΔ_rpow⟩ := hΔ n hn
  have hΔ_le_rhs : Δ n ≤ (quadrantTrig₂ β - quadrantTrig₂ α) * n + E n := by
    have hcard_nn : (0 : ℝ) ≤ (arcBoxes n α β).card := Nat.cast_nonneg _
    linarith
  exact ⟨hmain, hE_bd n hn, hΔ0, le_min hΔ_le_rhs hΔ_rpow⟩

/-- **Proposition 2.4** (Quadrant 3, $\pi \le \alpha \le \beta \le 3\pi/2$). -/
theorem exists_card_arcBoxes_quad₃ {ε : ℝ} (hε : 0 < ε) {α β : ℝ}
    (hα : π ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 3 * π / 2) :
    ∃ (E Δ : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, 1 ≤ n →
        ((arcBoxes n α β).card : ℝ) =
          (quadrantTrig₃ β - quadrantTrig₃ α) * n + E n - Δ n ∧
        |E n| ≤ 4 ∧
        0 ≤ Δ n ∧
        Δ n ≤ min ((quadrantTrig₃ β - quadrantTrig₃ α) * n + E n) (C * (n : ℝ) ^ ε)) ∧
      E =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  let E : ℕ → ℝ := fun n ↦
    ((verticalArcBoxes n α β).card : ℝ) - (Real.cos β - Real.cos α) * n +
    (((horizontalArcBoxes n α β).card : ℝ) - (Real.sin α - Real.sin β) * n)
  let Δ : ℕ → ℝ := fun n ↦ ((arcBoxes n α β ∩ vertexEntryCircleBoxes n).card : ℝ)
  obtain ⟨hdec, C, hC, hΔ⟩ := arcBoxes_quad_decomp hε α β
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ 4 := fun n hn ↦ by
    have hv := abs_card_verticalArcBoxes_lower_sub_cos_le hn hα hαβ
      (hβ.trans (by linarith [Real.pi_pos]))
    have hh := abs_card_horizontalArcBoxes_left_sub_sin_le hn
      (by linarith [Real.pi_pos] : π / 2 ≤ α) hαβ hβ
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨E, Δ, C, hC, fun n hn ↦ ?_, Asymptotics.IsBigO.of_bound 4
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by simpa using hE_bd n hn⟩)⟩
  have hmain : ((arcBoxes n α β).card : ℝ) =
      (quadrantTrig₃ β - quadrantTrig₃ α) * n + E n - Δ n := by
    have hd := hdec n hn
    dsimp [E, Δ, quadrantTrig₃] at hd ⊢; linarith
  obtain ⟨hΔ0, hΔ_card, hΔ_rpow⟩ := hΔ n hn
  have hΔ_le_rhs : Δ n ≤ (quadrantTrig₃ β - quadrantTrig₃ α) * n + E n := by
    have hcard_nn : (0 : ℝ) ≤ (arcBoxes n α β).card := Nat.cast_nonneg _
    linarith
  exact ⟨hmain, hE_bd n hn, hΔ0, le_min hΔ_le_rhs hΔ_rpow⟩

/-- **Proposition 2.4** (Quadrant 4, $3\pi/2 \le \alpha \le \beta \le 2\pi$). -/
theorem exists_card_arcBoxes_quad₄ {ε : ℝ} (hε : 0 < ε) {α β : ℝ}
    (hα : 3 * π / 2 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * π) :
    ∃ (E Δ : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, 1 ≤ n →
        ((arcBoxes n α β).card : ℝ) =
          (quadrantTrig₄ β - quadrantTrig₄ α) * n + E n - Δ n ∧
        |E n| ≤ 4 ∧
        0 ≤ Δ n ∧
        Δ n ≤ min ((quadrantTrig₄ β - quadrantTrig₄ α) * n + E n) (C * (n : ℝ) ^ ε)) ∧
      E =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  let E : ℕ → ℝ := fun n ↦
    ((verticalArcBoxes n α β).card : ℝ) - (Real.cos β - Real.cos α) * n +
    (((horizontalArcBoxes n α β).card : ℝ) - (Real.sin β - Real.sin α) * n)
  let Δ : ℕ → ℝ := fun n ↦ ((arcBoxes n α β ∩ vertexEntryCircleBoxes n).card : ℝ)
  obtain ⟨hdec, C, hC, hΔ⟩ := arcBoxes_quad_decomp hε α β
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ 4 := fun n hn ↦ by
    have hv := abs_card_verticalArcBoxes_lower_sub_cos_le hn
      (by linarith [Real.pi_pos] : π ≤ α) hαβ hβ
    have hh := by
      have hper : horizontalArcBoxes n (α - 2 * π) (β - 2 * π) = horizontalArcBoxes n α β := by
        ext B; simp only [mem_horizontalArcBoxes_iff, and_congr_left_iff]
        intro _; rw [mem_arcBoxes_iff hn, mem_arcBoxes_iff hn, mem_boxApprox_iff,
          mem_boxApprox_iff]
        have heq : openCircleArc (α - 2 * π) (β - 2 * π) = openCircleArc α β := by
          convert openCircleArc_add_two_pi_mul_int α β (-1) using 2 <;> ring
        rw [heq]
      have h2 := abs_card_horizontalArcBoxes_sub_sin_le hn
        (by linarith : -(π / 2) ≤ α - 2 * π) (by linarith) (by linarith : β - 2 * π ≤ π / 2)
      rwa [hper, Real.sin_sub_two_pi, Real.sin_sub_two_pi] at h2
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨E, Δ, C, hC, fun n hn ↦ ?_, Asymptotics.IsBigO.of_bound 4
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by simpa using hE_bd n hn⟩)⟩
  have hmain : ((arcBoxes n α β).card : ℝ) =
      (quadrantTrig₄ β - quadrantTrig₄ α) * n + E n - Δ n := by
    have hd := hdec n hn
    dsimp [E, Δ, quadrantTrig₄] at hd ⊢; linarith
  obtain ⟨hΔ0, hΔ_card, hΔ_rpow⟩ := hΔ n hn
  have hΔ_le_rhs : Δ n ≤ (quadrantTrig₄ β - quadrantTrig₄ α) * n + E n := by
    have hcard_nn : (0 : ℝ) ≤ (arcBoxes n α β).card := Nat.cast_nonneg _
    linarith
  exact ⟨hmain, hE_bd n hn, hΔ0, le_min hΔ_le_rhs hΔ_rpow⟩

private lemma verticalArcBoxes_subset_union_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {α γ β : ℝ}
    (hαγ : α < γ) (hγβ : γ < β) :
    verticalArcBoxes n α β ⊆ verticalArcBoxes n α γ ∪ verticalArcBoxes n γ β := by
  intro B hB
  rw [Finset.mem_union, mem_verticalArcBoxes_iff, mem_verticalArcBoxes_iff]
  rw [mem_verticalArcBoxes_iff, mem_arcBoxes_iff hn, mem_boxApprox_iff] at hB
  obtain ⟨⟨hBg, q, hqB, hq_arc⟩, hBv⟩ := hB
  rw [openCircleArc_def] at hq_arc
  obtain ⟨t, ⟨htα, htβ⟩, rfl⟩ := hq_arc
  rcases lt_trichotomy t γ with hlt | rfl | hgt
  · left
    refine ⟨(mem_arcBoxes_iff hn).mpr (mem_boxApprox_iff.mpr ⟨hBg, circlePoint t, hqB, ?_⟩), hBv⟩
    rw [openCircleArc_def]; exact ⟨t, ⟨htα, hlt⟩, rfl⟩
  · left
    have hnhds : (circlePoint ⁻¹' interior B) ∈ 𝓝 t :=
      (isOpen_interior.preimage continuous_circlePoint).mem_nhds hqB
    obtain ⟨t', ht'B, ht'Ioo⟩ :=
      (Filter.Eventually.and (nhdsWithin_le_nhds hnhds) (Ioo_mem_nhdsLT hαγ)).exists
    refine ⟨(mem_arcBoxes_iff hn).mpr (mem_boxApprox_iff.mpr ⟨hBg, circlePoint t', ht'B, ?_⟩), hBv⟩
    rw [openCircleArc_def]; exact ⟨t', ht'Ioo, rfl⟩
  · right
    refine ⟨(mem_arcBoxes_iff hn).mpr (mem_boxApprox_iff.mpr ⟨hBg, circlePoint t, hqB, ?_⟩), hBv⟩
    rw [openCircleArc_def]; exact ⟨t, ⟨hgt, htβ⟩, rfl⟩

private lemma verticalArcBoxes_card_le_semicircle {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hαβ : α ≤ β) (hα : 0 ≤ α) (hβ : β ≤ 2 * π) :
    ((verticalArcBoxes n α β).card : ℝ) ≤ (β - α) * n + 4 := by
  have hcos_lip (x y : ℝ) (hxy : x ≤ y) : |Real.cos x - Real.cos y| ≤ y - x := by
    have := Real.abs_cos_sub_cos_le x y
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at this
    exact this
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases le_or_gt β π with hβ_pi | hβ_pi
  · have h1 := (abs_sub_le_iff.mp (abs_card_verticalArcBoxes_sub_cos_le hn hα hαβ hβ_pi)).1
    have h2 : Real.cos α - Real.cos β ≤ β - α := (le_abs_self _).trans (hcos_lip α β hαβ)
    linarith [mul_le_mul_of_nonneg_right h2 hnR.le]
  · rcases le_or_gt π α with hα_pi | hα_pi
    · have h1 := (abs_sub_le_iff.mp
        (abs_card_verticalArcBoxes_lower_sub_cos_le hn hα_pi hαβ hβ)).1
      have h2 : Real.cos β - Real.cos α ≤ β - α := by
        rw [← neg_sub (Real.cos α) (Real.cos β)]
        exact (neg_le_abs _).trans (hcos_lip α β hαβ)
      linarith [mul_le_mul_of_nonneg_right h2 hnR.le]
    · have hcard_le : (verticalArcBoxes n α β).card ≤
          (verticalArcBoxes n α π).card + (verticalArcBoxes n π β).card :=
        (Finset.card_le_card (verticalArcBoxes_subset_union_of_mem_Ioo hn hα_pi hβ_pi)).trans
          (Finset.card_union_le _ _)
      have h1 := (abs_sub_le_iff.mp
        (abs_card_verticalArcBoxes_sub_cos_le hn hα hα_pi.le le_rfl)).1
      have h2 := (abs_sub_le_iff.mp
        (abs_card_verticalArcBoxes_lower_sub_cos_le hn le_rfl hβ_pi.le hβ)).1
      have hc1 : Real.cos α - Real.cos π ≤ π - α :=
        (le_abs_self _).trans (hcos_lip α π hα_pi.le)
      have hc2 : Real.cos β - Real.cos π ≤ β - π := by
        rw [← neg_sub (Real.cos π) (Real.cos β)]
        exact (neg_le_abs _).trans (hcos_lip π β hβ_pi.le)
      have hR : ((verticalArcBoxes n α β).card : ℝ) ≤
          ((verticalArcBoxes n α π).card : ℝ) + ((verticalArcBoxes n π β).card : ℝ) := by
        exact_mod_cast hcard_le
      nlinarith

private lemma verticalArcBoxes_add_two_pi_mul_int {n : ℕ} (hn : 1 ≤ n) (α β : ℝ) (k : ℤ) :
    verticalArcBoxes n (α + 2 * π * k) (β + 2 * π * k) = verticalArcBoxes n α β := by
  ext B
  simp only [mem_verticalArcBoxes_iff, and_congr_left_iff]
  intro _; rw [mem_arcBoxes_iff hn, mem_arcBoxes_iff hn, mem_boxApprox_iff, mem_boxApprox_iff,
    openCircleArc_add_two_pi_mul_int]

private lemma verticalArcBoxes_card_le_any {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hαβ : α ≤ β) (hspan : β - α ≤ 2 * π) :
    ((verticalArcBoxes n α β).card : ℝ) ≤ (β - α) * n + 6 := by
  have htwo_pi : 0 < 2 * π := by positivity
  set k : ℤ := ⌊α / (2 * π)⌋
  set α' : ℝ := α + 2 * π * (-k : ℤ)
  set β' : ℝ := β + 2 * π * (-k : ℤ)
  have hα'_mem : α' ∈ Ico 0 (2 * π) := by
    have hk_le : (k : ℝ) ≤ α / (2 * π) := Int.floor_le _
    have hk_lt : α / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (k : ℝ) * (2 * π) ≤ α := (le_div_iff₀ htwo_pi).mp hk_le
    have h2 : α < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ htwo_pi).mp hk_lt
    dsimp [α']; push_cast; exact ⟨by linarith, by linarith⟩
  have hcard_eq : (verticalArcBoxes n α' β').card = (verticalArcBoxes n α β).card := by
    rw [verticalArcBoxes_add_two_pi_mul_int hn]
  have hspan' : β' - α' = β - α := by dsimp [α', β']; ring
  rw [← hcard_eq, ← hspan']
  rcases le_or_gt β' (2 * π) with hβ' | hβ'
  · exact (verticalArcBoxes_card_le_semicircle hn (by linarith) hα'_mem.1 hβ').trans (by linarith)
  · have hcard_le : (verticalArcBoxes n α' β').card ≤
        (verticalArcBoxes n α' (2 * π)).card + (verticalArcBoxes n (2 * π) β').card :=
      (Finset.card_le_card (verticalArcBoxes_subset_union_of_mem_Ioo hn hα'_mem.2 hβ')).trans
        (Finset.card_union_le _ _)
    have h2_eq : verticalArcBoxes n (2 * π) β' = verticalArcBoxes n 0 (β' - 2 * π) := by
      simpa [sub_eq_add_neg] using (verticalArcBoxes_add_two_pi_mul_int hn (2 * π) β' (-1)).symm
    have hcos_lip (x y : ℝ) (hxy : x ≤ y) : |Real.cos x - Real.cos y| ≤ y - x := by
      have := Real.abs_cos_sub_cos_le x y
      rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at this
      exact this
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hR : ((verticalArcBoxes n α' β').card : ℝ) ≤
        ((verticalArcBoxes n α' (2 * π)).card : ℝ) +
          ((verticalArcBoxes n (2 * π) β').card : ℝ) := by exact_mod_cast hcard_le
    rcases le_or_gt (β' - 2 * π) π with hβ''_le | hβ''_gt
    · have h1 := verticalArcBoxes_card_le_semicircle hn hα'_mem.2.le hα'_mem.1 le_rfl
      have h2_sub : ((verticalArcBoxes n (2 * π) β').card : ℝ) ≤ (β' - 2 * π) * n + 2 := by
        rw [h2_eq]
        have h2 := (abs_sub_le_iff.mp (abs_card_verticalArcBoxes_sub_cos_le hn le_rfl
          (by linarith) hβ''_le)).1
        have hc : Real.cos 0 - Real.cos (β' - 2 * π) ≤ β' - 2 * π := by
          simpa using (le_abs_self _).trans (hcos_lip 0 (β' - 2 * π) (by linarith))
        linarith [mul_le_mul_of_nonneg_right hc hnR.le]
      linarith
    · have hα'_pi : π ≤ α' := by linarith [hspan, hspan']
      have h1_sub : ((verticalArcBoxes n α' (2 * π)).card : ℝ) ≤ (2 * π - α') * n + 2 := by
        have h1 := (abs_sub_le_iff.mp (abs_card_verticalArcBoxes_lower_sub_cos_le hn hα'_pi
          hα'_mem.2.le le_rfl)).1
        have hc : Real.cos (2 * π) - Real.cos α' ≤ 2 * π - α' := by
          rw [← neg_sub (Real.cos α') (Real.cos (2 * π))]
          exact (neg_le_abs _).trans (hcos_lip α' (2 * π) hα'_mem.2.le)
        linarith [mul_le_mul_of_nonneg_right hc hnR.le]
      have h2_sub : ((verticalArcBoxes n (2 * π) β').card : ℝ) ≤ (β' - 2 * π) * n + 4 := by
        rw [h2_eq]
        simpa using verticalArcBoxes_card_le_semicircle hn (by linarith : (0 : ℝ) ≤ β' - 2 * π)
          le_rfl (by linarith [hspan, hα'_mem.2, hspan'] : β' - 2 * π ≤ 2 * π)
      linarith

/-- Uniform linear upper bound $|C_{\alpha,\beta}(n)| \le 2 (\beta - \alpha) n + 12$ when
$\beta - \alpha \le 2\pi$ and $n \ge 1$. -/
theorem card_arcBoxes_le_of_sub_le {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hαβ : α ≤ β) (hspan : β - α ≤ 2 * π) :
    ((arcBoxes n α β).card : ℝ) ≤ 2 * (β - α) * n + 12 := by
  have hpart : verticalArcBoxes n α β ∪ horizontalArcBoxes n α β = arcBoxes n α β := by
    rw [verticalArcBoxes_def, horizontalArcBoxes_def, ← Finset.inter_union_distrib_left,
      verticalCircleBoxes_union_horizontalCircleBoxes hn]
    exact Finset.inter_eq_left.mpr (arcBoxes_subset_circleBoxes n α β)
  have hcard_le : (arcBoxes n α β).card ≤
      (verticalArcBoxes n α β).card + (horizontalArcBoxes n α β).card := by
    rw [← hpart]; exact Finset.card_union_le _ _
  have hv := verticalArcBoxes_card_le_any hn hαβ hspan
  have hrot := congrArg Finset.card (rot90_image_horizontalArcBoxes hn α β)
  rw [Finset.card_map] at hrot
  have hh := verticalArcBoxes_card_le_any hn (by linarith : α + π / 2 ≤ β + π / 2)
    (by linarith : (β + π / 2) - (α + π / 2) ≤ 2 * π)
  rw [← hrot, show β + π / 2 - (α + π / 2) = β - α by ring] at hh
  have hR : ((arcBoxes n α β).card : ℝ) ≤
      ((verticalArcBoxes n α β).card : ℝ) + ((horizontalArcBoxes n α β).card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- **Corollary 2.7**: on a square $n \times n$ quadrant grid, the limiting
fraction of circle boxes between clock hours $1$ and $3$ ($\theta \in (0, \pi/3)$) is
$\lim_{n\to\infty} |C_{0,\pi/3}(n)| / |C(n)| = (1 + \sqrt{3}) / 16$. -/
theorem tendsto_card_arcBoxes_zero_pi_div_three_div_card_circleBoxes :
    Tendsto (fun n : ℕ ↦ ((arcBoxes n 0 (π / 3)).card : ℝ) / (circleBoxes n).card)
      atTop (𝓝 ((1 + √3) / 16)) := by
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨E, Δ, C, hC, hq1, hE_O⟩ := exists_card_arcBoxes_quad₁ (α := 0) (β := π / 3) hε
    le_rfl (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨C₂, hC₂, hce_bd⟩ := exists_card_vertexEntryCircleBoxes_le_rpow hε
  have hnum_val : quadrantTrig₁ (π / 3) - quadrantTrig₁ 0 = (1 + √3) / 2 := by
    rw [quadrantTrig₁_def, quadrantTrig₁_def, Real.sin_pi_div_three, Real.cos_pi_div_three,
      Real.sin_zero, Real.cos_zero]
    ring
  have hnum_tend : Tendsto (fun n : ℕ ↦ ((arcBoxes n 0 (π / 3)).card : ℝ) / n)
      atTop (𝓝 ((1 + √3) / 2)) := by
    have hrew : ∀ᶠ n : ℕ in atTop,
        ((arcBoxes n 0 (π / 3)).card : ℝ) / n =
          (1 + √3) / 2 + (E n - Δ n) / n := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 := (hq1 n hn).1
      rw [hnum_val] at h1
      rw [h1]; field_simp [hnR]; ring
    have herr_tend : Tendsto (fun n : ℕ ↦ (E n - Δ n) / n) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have h_sqrt : Tendsto (fun n : ℕ ↦ (4 + C * (n : ℝ) ^ (1 / 2 : ℝ)) / n) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / n) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
              tendsto_natCast_atTop_atTop)
        have h12 := h1.add h2
        rw [add_zero] at h12
        refine h12.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hpow_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) / n := by
          rw [Real.rpow_neg hnR.le, inv_eq_one_div, div_eq_div_iff
            (Real.rpow_pos_of_pos hnR _).ne' hnR.ne', one_mul, ← Real.rpow_add hnR]
          norm_num
        rw [hpow_eq]; ring
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_sqrt) δ hδ
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hbd1 : |E n - Δ n| ≤ 4 + C * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have := (hq1 n hn1).2.1
        have hΔ_bd := (hq1 n hn1).2.2.2
        have hΔ_nn := (hq1 n hn1).2.2.1
        have hΔ_le : Δ n ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) := hΔ_bd.trans (min_le_right _ _)
        calc |E n - Δ n| ≤ |E n| + |Δ n| := abs_sub _ _
          _ = |E n| + Δ n := by rw [abs_of_nonneg hΔ_nn]
          _ ≤ 4 + C * (n : ℝ) ^ (1 / 2 : ℝ) := add_le_add this hΔ_le
      have hN' := hN n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnR]
      exact (div_le_div_of_nonneg_right hbd1 hnR.le).trans_lt hN'
    have h_lim : Tendsto (fun n : ℕ ↦ (1 + √3) / 2 + (E n - Δ n) / n)
        atTop (𝓝 ((1 + √3) / 2)) := by
      simpa using tendsto_const_nhds.add herr_tend
    refine h_lim.congr' (hrew.mono fun n hn ↦ hn.symm)
  have hden_tend : Tendsto (fun n : ℕ ↦ ((circleBoxes n).card : ℝ) / n) atTop (𝓝 8) := by
    have herr_tend :
        Tendsto (fun n : ℕ ↦ (((circleBoxes n).card : ℝ) - 8 * n) / n) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have h_sqrt : Tendsto (fun n : ℕ ↦ C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
            tendsto_natCast_atTop_atTop)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_sqrt) δ hδ
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hpart := verticalCircleBoxes_union_horizontalCircleBoxes hn1
      have hcard_union : (circleBoxes n).card + (vertexEntryCircleBoxes n).card = 8 * n := by
        rw [← hpart, vertexEntryCircleBoxes_def,
          Finset.card_union_add_card_inter (verticalCircleBoxes n) (horizontalCircleBoxes n),
          card_verticalCircleBoxes hn1, card_horizontalCircleBoxes hn1]; ring
      have heq : (((circleBoxes n).card : ℝ) - 8 * (n : ℝ)) / (n : ℝ) =
          -((vertexEntryCircleBoxes n).card : ℝ) / (n : ℝ) := by
        have hnum : ((circleBoxes n).card : ℝ) - 8 * (n : ℝ) =
            -((vertexEntryCircleBoxes n).card : ℝ) := by
          have hR : ((circleBoxes n).card : ℝ) + ((vertexEntryCircleBoxes n).card : ℝ) =
              8 * (n : ℝ) := by
            exact_mod_cast hcard_union
          linarith
        rw [hnum]
      have hN' := hN n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
      rw [Real.dist_eq, sub_zero, heq, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos hnR]
      have hbd : ((vertexEntryCircleBoxes n).card : ℝ) / n ≤ C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1 := div_le_div_of_nonneg_right (hce_bd n hn1) hnR.le
        have hpow_eq : C₂ * (n : ℝ) ^ (1 / 2 : ℝ) / n = C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hnR.le, ← div_eq_mul_inv, div_eq_div_iff hnR.ne'
            (Real.rpow_pos_of_pos hnR _).ne', mul_assoc, ← Real.rpow_add hnR]
          norm_num
        rwa [hpow_eq] at h1
      exact hbd.trans_lt hN'
    have hrew : ∀ᶠ n : ℕ in atTop,
        ((circleBoxes n).card : ℝ) / n = 8 + (((circleBoxes n).card : ℝ) - 8 * n) / n := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnR]; ring
    have h_lim : Tendsto (fun n : ℕ ↦ (8 : ℝ) + (((circleBoxes n).card : ℝ) - 8 * n) / n)
        atTop (𝓝 8) := by
      simpa using tendsto_const_nhds.add herr_tend
    refine h_lim.congr' (hrew.mono fun n hn ↦ hn.symm)
  have hdiv : Tendsto (fun n : ℕ ↦
      (((arcBoxes n 0 (π / 3)).card : ℝ) / n) / (((circleBoxes n).card : ℝ) / n))
      atTop (𝓝 (((1 + √3) / 2) / 8)) :=
    hnum_tend.div hden_tend (by norm_num)
  rw [show ((1 + √3) / 2) / 8 = (1 + √3) / 16 by ring] at hdiv
  refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hnR]

end Papers.arxiv_2211_06749
