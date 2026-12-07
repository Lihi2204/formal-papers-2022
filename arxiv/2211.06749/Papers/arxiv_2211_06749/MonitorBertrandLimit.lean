module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06749.LongChords
public import Papers.arxiv_2211_06749.MonitorDensityIntegral

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Asymptotic Chord Count and Limiting Monitor Bertrand Probability

Formalization of Steps 2–7 and Theorem 3.1 (`main.tex`,
lines 504–509 and 611–831) of Martin Klazar, "Bertrand's paradox on a monitor"
(`arXiv:2211.06749v2`), in Lean under standard Lean axioms: the quadrant chord sums
$S_1(n), S_2(n), S_3(n), S_2'(n), S_2''(n), S_2'''(n)$, the reflection symmetries
$S_1(n) = S_3(n)$ and $S_2'(n) = S_2'''(n)$ (`\eqref{symmetry}`), the trigonometric
expansions `\eqref{S1asympt}`–`\eqref{S2''asympt}`, the asymptotic expansion
$|\mathrm{Ch}(n)| = \frac{24 + 24\sqrt{3} + \pi(2\sqrt{3} - 4)}{3} n^2 +
O_\varepsilon(n^{3/2 + \varepsilon})$ (`\eqref{asympt_Ch}`), and **Theorem 3.1**:
$$\mathrm{Pr}_{\mathrm{Be},\,\Box} = \lim_{n \to \infty} \frac{|\mathrm{Ch}(n)|}{|C(n)|^2}
  = \frac{1 + \sqrt{3}}{8} - \frac{\pi(2 - \sqrt{3})}{96}.$$

## Main declarations

* `quadChordSum₁`, `quadChordSum₂`, `quadChordSum₃`, `quadChordSum₂'`, `quadChordSum₂''`,
  `quadChordSum₂'''`, `sum_Icc_subArc_prod_eq_quadChordSums`, `quadChordSum₁_eq_quadChordSum₃`,
  `quadChordSum₂'_eq_quadChordSum₂'''`, `exists_abs_card_longChordsQuadrant_sub_quadChordSums`:
  quadrant chord sums $S_1(n), S_2(n), S_3(n), S_2'(n), S_2''(n), S_2'''(n)$ and the reflection
  symmetries `\eqref{symmetry}`.
* `exists_abs_quadChordSum₁_sub_le`, `exists_abs_quadChordSum₂'_sub_le`,
  `exists_abs_quadChordSum₂''_sub_le`: asymptotic trigonometric expansions
  `\eqref{S1asympt}`–`\eqref{S2''asympt}` via Proposition 2.4.
* `card_longChords_sub_isBigO`, `tendsto_card_longChords_div_sq`,
  `tendsto_card_longChords_div_discreteChords`,
  `tendsto_card_longChords_div_sq_eq_bertrandMonitorProb`: asymptotic formula `\eqref{asympt_Ch}`
  and **Theorem 3.1** in both $|C(n)|^2$ and $|T(n)|$ normalizations.

## Source correspondence

* `main.tex`, Section 3 (`arXiv:2211.06749v2`):
  * Lines 611–648 (Step 2, ): `quadChordSum₁`–`quadChordSum₂'''`,
    `quadChordSum₁_eq_quadChordSum₃`, `quadChordSum₂'_eq_quadChordSum₂'''`,
    `exists_abs_card_longChordsQuadrant_sub_quadChordSums`.
  * Lines 650–682 (Step 3, –):
    `exists_abs_quadChordSum₁_sub_le`, `exists_abs_quadChordSum₂'_sub_le`,
    `exists_abs_quadChordSum₂''_sub_le`.
  * Lines 504–509, 816–831 (Step 7 & Theorem 3.1, , ):
    `card_longChords_sub_isBigO`, `tendsto_card_longChords_div_sq`,
    `tendsto_card_longChords_div_discreteChords`,
    `tendsto_card_longChords_div_sq_eq_bertrandMonitorProb`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2211_06749

/-! ### Step 2: Quadrant sums $S_1(n), S_2(n), S_3(n)$ and symmetries (`\eqref{symmetry}`) -/

/-- First-regime quadrant chord sum $S_1(n) = \sum_{i=1}^k |C_i(n)| \cdot |C_{L(i,k)}(n)|$. -/
@[expose] noncomputable def quadChordSum₁ (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, ((circleApproxBoxes n (subArc k i)).card : ℝ) *
    ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ)

theorem quadChordSum₁_def (n k : ℕ) :
    quadChordSum₁ n k = ∑ i ∈ Finset.Icc 1 k, ((circleApproxBoxes n (subArc k i)).card : ℝ) *
      ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ) := rfl

/-- Second-regime quadrant chord sum $S_2(n) = \sum_{i=k+1}^{2k} |C_i(n)| \cdot |C_{L(i,k)}(n)|$.
-/
@[expose] noncomputable def quadChordSum₂ (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + 1) (2 * k), ((circleApproxBoxes n (subArc k i)).card : ℝ) *
    ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ)

theorem quadChordSum₂_def (n k : ℕ) :
    quadChordSum₂ n k = ∑ i ∈ Finset.Icc (k + 1) (2 * k),
      ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ) := rfl

/-- Third-regime quadrant chord sum $S_3(n) = \sum_{i=2k+1}^{3k} |C_i(n)| \cdot |C_{L(i,k)}(n)|$.
-/
@[expose] noncomputable def quadChordSum₃ (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (2 * k + 1) (3 * k), ((circleApproxBoxes n (subArc k i)).card : ℝ) *
    ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ)

theorem quadChordSum₃_def (n k : ℕ) :
    quadChordSum₃ n k = ∑ i ∈ Finset.Icc (2 * k + 1) (3 * k),
      ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ) := rfl

/-- Second-quadrant part $S_2'(n) = \sum_{i=k+1}^{2k} |C_i(n)| \cdot |C_{I_2(i,k)}(n)|$. -/
@[expose] noncomputable def quadChordSum₂' (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + 1) (2 * k), ((circleApproxBoxes n (subArc k i)).card : ℝ) *
    ((circleApproxBoxes n (subArcSet k (idxI₂ i k))).card : ℝ)

theorem quadChordSum₂'_def (n k : ℕ) :
    quadChordSum₂' n k = ∑ i ∈ Finset.Icc (k + 1) (2 * k),
      ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        ((circleApproxBoxes n (subArcSet k (idxI₂ i k))).card : ℝ) := rfl

/-- Third-quadrant part $S_2''(n) = \sum_{i=k+1}^{2k} |C_i(n)| \cdot |C_{J_2(k)}(n)|$. -/
@[expose] noncomputable def quadChordSum₂'' (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + 1) (2 * k), ((circleApproxBoxes n (subArc k i)).card : ℝ) *
    ((circleApproxBoxes n (subArcSet k (idxJ₂ k))).card : ℝ)

theorem quadChordSum₂''_def (n k : ℕ) :
    quadChordSum₂'' n k = ∑ i ∈ Finset.Icc (k + 1) (2 * k),
      ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        ((circleApproxBoxes n (subArcSet k (idxJ₂ k))).card : ℝ) := rfl

/-- Fourth-quadrant part $S_2'''(n) = \sum_{i=k+1}^{2k} |C_i(n)| \cdot |C_{K_2(i,k)}(n)|$. -/
@[expose] noncomputable def quadChordSum₂''' (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + 1) (2 * k), ((circleApproxBoxes n (subArc k i)).card : ℝ) *
    ((circleApproxBoxes n (subArcSet k (idxK₂ i k))).card : ℝ)

theorem quadChordSum₂'''_def (n k : ℕ) :
    quadChordSum₂''' n k = ∑ i ∈ Finset.Icc (k + 1) (2 * k),
      ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        ((circleApproxBoxes n (subArcSet k (idxK₂ i k))).card : ℝ) := rfl

/-- Splitting $\sum_{i=1}^{3k} |C_i(n)| |C_{L(i,k)}(n)| = S_1(n) + S_2(n) + S_3(n)$. -/
theorem sum_Icc_subArc_prod_eq_quadChordSums (n k : ℕ) :
    (∑ i ∈ Finset.Icc 1 (3 * k),
      ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ)) =
      quadChordSum₁ n k + quadChordSum₂ n k + quadChordSum₃ n k := by
  have hd (a b c d : ℕ) (hbc : b < c) : Disjoint (Finset.Icc a b) (Finset.Icc c d) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have h12 : Finset.Icc 1 (2 * k) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (2 * k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have h123 : Finset.Icc 1 (3 * k) = Finset.Icc 1 (2 * k) ∪ Finset.Icc (2 * k + 1) (3 * k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [h123, Finset.sum_union (hd _ _ _ _ (by omega)), h12, Finset.sum_union (hd _ _ _ _ (by omega))]
  rfl

private theorem card_circleApproxBoxes_subArcSet_Icc_reflect {n k a b : ℕ} (hn : 0 < n)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a - 1 ≤ b) (hb : b ≤ 15 * k) :
    (circleApproxBoxes n (subArcSet k (Finset.Icc (15 * k + 1 - b) (15 * k + 1 - a)))).card =
      (circleApproxBoxes n (subArcSet k (Finset.Icc a b))).card := by
  have h5pi : π / 2 + 2 * π * ((1 : ℤ) : ℝ) = ((15 * k : ℕ) : ℝ) * subArcStep k := by
    rw [fifteen_mul_subArcStep hk]; push_cast; ring
  rw [circleApproxBoxes_subArcSet_Icc hn (by omega) (by omega),
    circleApproxBoxes_subArcSet_Icc hn ha hab,
    show ((15 * k + 1 - b - 1 : ℕ) : ℝ) * subArcStep k =
      (π / 2 - (b : ℝ) * subArcStep k) + 2 * π * ((1 : ℤ) : ℝ) by
      rw [show 15 * k + 1 - b - 1 = 15 * k - b by omega, Nat.cast_sub hb, sub_mul, ← h5pi]; ring,
    show ((15 * k + 1 - a : ℕ) : ℝ) * subArcStep k =
      (π / 2 - ((a - 1 : ℕ) : ℝ) * subArcStep k) + 2 * π * ((1 : ℤ) : ℝ) by
      rw [show 15 * k + 1 - a = 15 * k - (a - 1) by omega,
        Nat.cast_sub (by omega : a - 1 ≤ 15 * k), sub_mul, ← h5pi]; ring,
    arcBoxes_add_two_pi_mul_int, card_arcBoxes_pi_div_two_sub hn]

private theorem card_circleApproxBoxes_subArc_reflect {n k i : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    (circleApproxBoxes n (subArc k (subArcReflectQ₁ k i))).card =
      (circleApproxBoxes n (subArc k i)).card := by
  rw [subArc_def, subArc_def, circleApproxBoxes_openCircleArc hn,
    circleApproxBoxes_openCircleArc hn]
  exact card_arcBoxes_subArcReflectQ₁ hn hk hi

private theorem sum_subArc_reflect_eq {n k a b : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (ha : 1 ≤ a) (hb : b ≤ 3 * k) (idx₁ idx₂ : ℕ → Finset ℕ)
    (hidx : ∀ i ∈ Finset.Icc a b,
      ∃ u v : ℕ, 1 ≤ u ∧ u - 1 ≤ v ∧ v ≤ 15 * k ∧
        idx₁ i = Finset.Icc u v ∧
        idx₂ (subArcReflectQ₁ k i) = Finset.Icc (15 * k + 1 - v) (15 * k + 1 - u)) :
    (∑ i ∈ Finset.Icc a b, ((circleApproxBoxes n (subArc k i)).card : ℝ) *
      ((circleApproxBoxes n (subArcSet k (idx₁ i))).card : ℝ)) =
      ∑ j ∈ (Finset.Icc a b).image (subArcReflectQ₁ k),
        ((circleApproxBoxes n (subArc k j)).card : ℝ) *
          ((circleApproxBoxes n (subArcSet k (idx₂ j))).card : ℝ) := by
  rw [Finset.sum_image (fun i₁ hi₁ i₂ hi₂ h ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc, subArcReflectQ₁_def] at hi₁ hi₂ h; omega)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_Icc.mp hi
  obtain ⟨u, v, hu, huv, hv, h1, h2⟩ := hidx i hi
  rw [card_circleApproxBoxes_subArc_reflect hn hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
    h1, h2, card_circleApproxBoxes_subArcSet_Icc_reflect hn hk hu huv hv]

/-- First reflection symmetry in `\eqref{symmetry}`: $S_1(n) = S_3(n)$ for $n > 0$ and $k \ge 1$.
-/
theorem quadChordSum₁_eq_quadChordSum₃ {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    quadChordSum₁ n k = quadChordSum₃ n k := by
  rw [quadChordSum₁_def, quadChordSum₃_def, ← image_subArcReflectQ₁_Icc_one k]
  refine sum_subArc_reflect_eq hn hk le_rfl (by omega) (fun i ↦ idxL i k) (fun j ↦ idxL j k) ?_
  intro i hi; have hi' := Finset.mem_Icc.mp hi
  refine ⟨4 * k + i + 1, 8 * k + i - 1, by omega, by omega, by omega, idxL_def i k, ?_⟩
  rw [subArcReflectQ₁_eq_sub_add_one (by omega : i ≤ 3 * k), idxL_def]
  congr 1 <;> omega

/-- Second reflection symmetry in `\eqref{symmetry}`: $S_2'(n) = S_2'''(n)$ for $n > 0$ and
$k \ge 1$. -/
theorem quadChordSum₂'_eq_quadChordSum₂''' {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    quadChordSum₂' n k = quadChordSum₂''' n k := by
  rw [quadChordSum₂'_def, quadChordSum₂'''_def]
  conv_rhs => rw [← image_subArcReflectQ₁_Icc_mid k]
  refine sum_subArc_reflect_eq hn hk (by omega) (by omega) (fun i ↦ idxI₂ i k)
    (fun j ↦ idxK₂ j k) ?_
  intro i hi; have hi' := Finset.mem_Icc.mp hi
  refine ⟨4 * k + i + 1, 6 * k, by omega, by omega, by omega, idxI₂_def i k, ?_⟩
  rw [subArcReflectQ₁_eq_sub_add_one (by omega : i ≤ 3 * k), idxK₂_def]
  congr 1 <;> omega

private theorem abs_card_subArcSet_Icc_union_sub_le {n k a b c : ℕ}
    (hbasic : BasicStepAssumption n k) (ha : 1 ≤ a) (hab : a - 1 ≤ b) (hbc : b ≤ c)
    (hspan : c - (a - 1) ≤ 6 * k) :
    |((circleApproxBoxes n (subArcSet k (Finset.Icc a c))).card : ℝ) -
      (((circleApproxBoxes n (subArcSet k (Finset.Icc a b))).card : ℝ) +
       ((circleApproxBoxes n (subArcSet k (Finset.Icc (b + 1) c))).card : ℝ))| ≤ 49 := by
  have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1
  have hn0 : 0 < n := by omega
  have hγ_nn : 0 ≤ subArcStep k := subArcStep_nonneg k
  have hemp : circleApproxBoxes n (subArcSet k ∅) = ∅ := by
    classical ext B; simp [circleApproxBoxes_def, subArcSet_def]
  rcases eq_or_lt_of_le hab with hab_eq | hlt_ab
  · have h1 : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : b + 1 = a := by omega
    rw [h1, h2, hemp]; simp
  · rcases eq_or_lt_of_le hbc with hbc_eq | hlt_bc
    · have h1 : Finset.Icc (b + 1) c = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h1, hemp, ← hbc_eq]; simp
    · rw [circleApproxBoxes_subArcSet_Icc hn0 ha (by omega),
        circleApproxBoxes_subArcSet_Icc hn0 ha (by omega),
        circleApproxBoxes_subArcSet_Icc hn0 (by omega) (by omega), Nat.add_sub_cancel]
      set A := arcBoxes n (((a - 1 : ℕ) : ℝ) * subArcStep k) ((b : ℝ) * subArcStep k)
      set B := arcBoxes n ((b : ℝ) * subArcStep k) ((c : ℝ) * subArcStep k)
      have hunion := arcBoxes_union_adjacent (n := n) hn0
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hγ_nn)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbc) hγ_nn)
      have hcardR : ((arcBoxes n (((a - 1 : ℕ) : ℝ) * subArcStep k) ((c : ℝ) * subArcStep k)).card :
            ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
        have hnat := Finset.card_union_add_card_inter A B
        rw [hunion] at hnat; exact_mod_cast hnat
      have hac : a - 1 ≤ c := hab.trans hbc
      have hinterR : ((A ∩ B).card : ℝ) ≤ 49 := by
        exact_mod_cast card_arcBoxes_adj_inter_le hn0 (by
          have hcast : (c : ℝ) - ((a - 1 : ℕ) : ℝ) ≤ ((6 * k : ℕ) : ℝ) := by
            rw [← Nat.cast_sub hac]; exact_mod_cast hspan
          calc (c : ℝ) * subArcStep k - ((a - 1 : ℕ) : ℝ) * subArcStep k
              = ((c : ℝ) - ((a - 1 : ℕ) : ℝ)) * subArcStep k := by ring
            _ ≤ ((6 * k : ℕ) : ℝ) * subArcStep k := mul_le_mul_of_nonneg_right hcast hγ_nn
            _ = π := six_mul_subArcStep hk1)
      rw [abs_le]
      exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) (A ∩ B).card]⟩

private theorem abs_sum_Icc_sub_mul_le (a b : ℕ) (f g : ℕ → ℝ) (B : ℝ)
    (hterm : ∀ i ∈ Finset.Icc a b, |f i - g i| ≤ B) :
    |∑ i ∈ Finset.Icc a b, f i - ∑ i ∈ Finset.Icc a b, g i| ≤
      ((b + 1 - a : ℕ) : ℝ) * B := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]

/-- Quadrant-block decomposition (`\eqref{cardinal}` and `\eqref{S2_sumofthree}`) combined with the
reflection symmetries `\eqref{symmetry}`:
$|\mathrm{Ch}_{1\mathrm{q}}(n)| = 2 S_1(n) + 2 S_2'(n) + S_2''(n) + O(kn) + O(n^2 / k)$. -/
theorem exists_abs_card_longChordsQuadrant_sub_quadChordSums :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n k : ℕ, BasicStepAssumption n k →
      |((longChordsQuadrant n 1).card : ℝ) -
        (2 * quadChordSum₁ n k + 2 * quadChordSum₂' n k + quadChordSum₂'' n k)| ≤
        C₁ * (k : ℝ) * (n : ℝ) + C₂ * ((n : ℝ) ^ 2 / (k : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hstep1⟩ := exists_abs_card_longChordsQuadrant_sub_le
  refine ⟨C₁ + 392, C₂, by positivity, hC₂, fun n k hbasic ↦ ?_⟩
  have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have h1 := hstep1 n k hbasic
  rw [sum_Icc_subArc_prod_eq_quadChordSums, ← quadChordSum₁_eq_quadChordSum₃ hn0 hk1] at h1
  have h2' : 2 * quadChordSum₂' n k + quadChordSum₂'' n k =
      quadChordSum₂' n k + quadChordSum₂'' n k + quadChordSum₂''' n k := by
    rw [quadChordSum₂'_eq_quadChordSum₂''' hn0 hk1]; ring
  have hS2_err : |quadChordSum₂ n k - (2 * quadChordSum₂' n k + quadChordSum₂'' n k)| ≤
      392 * (k : ℝ) * (n : ℝ) := by
    rw [h2', quadChordSum₂_def, quadChordSum₂'_def, quadChordSum₂''_def, quadChordSum₂'''_def,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsum_eq : (∑ i ∈ Finset.Icc (k + 1) (2 * k),
          (((circleApproxBoxes n (subArc k i)).card : ℝ) *
              ((circleApproxBoxes n (subArcSet k (idxI₂ i k))).card : ℝ) +
            ((circleApproxBoxes n (subArc k i)).card : ℝ) *
              ((circleApproxBoxes n (subArcSet k (idxJ₂ k))).card : ℝ) +
            ((circleApproxBoxes n (subArc k i)).card : ℝ) *
              ((circleApproxBoxes n (subArcSet k (idxK₂ i k))).card : ℝ))) =
        ∑ i ∈ Finset.Icc (k + 1) (2 * k),
          ((circleApproxBoxes n (subArc k i)).card : ℝ) *
            (((circleApproxBoxes n (subArcSet k (idxI₂ i k))).card : ℝ) +
             ((circleApproxBoxes n (subArcSet k (idxJ₂ k))).card : ℝ) +
             ((circleApproxBoxes n (subArcSet k (idxK₂ i k))).card : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    have hbd := abs_sum_Icc_sub_mul_le (k + 1) (2 * k)
      (fun i ↦ ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ))
      (fun i ↦ ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        (((circleApproxBoxes n (subArcSet k (idxI₂ i k))).card : ℝ) +
         ((circleApproxBoxes n (subArcSet k (idxJ₂ k))).card : ℝ) +
         ((circleApproxBoxes n (subArcSet k (idxK₂ i k))).card : ℝ)))
      (392 * (n : ℝ)) (fun i hi ↦ ?_)
    · rw [show 2 * k + 1 - (k + 1) = k by omega] at hbd; linarith
    · have hi' := Finset.mem_Icc.mp hi
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hsplit1 := abs_card_subArcSet_Icc_union_sub_le (a := 4 * k + i + 1) (b := 6 * k)
        (c := 8 * k + i - 1) hbasic (by omega) (by omega) (by omega) (by omega)
      have hsplit2 := abs_card_subArcSet_Icc_union_sub_le (a := 6 * k + 1) (b := 9 * k)
        (c := 8 * k + i - 1) hbasic (by omega) (by omega) (by omega) (by omega)
      rw [← idxL_def, ← idxI₂_def] at hsplit1; rw [← idxJ₂_def, ← idxK₂_def] at hsplit2
      rw [abs_le] at hsplit1 hsplit2
      have hdiff98 : |((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ) -
          (((circleApproxBoxes n (subArcSet k (idxI₂ i k))).card : ℝ) +
           ((circleApproxBoxes n (subArcSet k (idxJ₂ k))).card : ℝ) +
           ((circleApproxBoxes n (subArcSet k (idxK₂ i k))).card : ℝ))| ≤ 98 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hleft := card_circleApproxBoxes_subArc_le (i := i) hn1 hk1
      have hnk_le : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) := div_le_self hnR.le (by exact_mod_cast hk1)
      have hn6R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
      exact (mul_le_mul hleft hdiff98 (abs_nonneg _) (by positivity)).trans (by nlinarith)
  have h1' : |((longChordsQuadrant n 1).card : ℝ) -
      (2 * quadChordSum₁ n k + quadChordSum₂ n k)| ≤
      C₁ * (k : ℝ) * (n : ℝ) + C₂ * ((n : ℝ) ^ 2 / (k : ℝ)) := by convert h1 using 2; ring
  have htri := abs_add_le
    (((longChordsQuadrant n 1).card : ℝ) - (2 * quadChordSum₁ n k + quadChordSum₂ n k))
    (quadChordSum₂ n k - (2 * quadChordSum₂' n k + quadChordSum₂'' n k))
  rw [show ((longChordsQuadrant n 1).card : ℝ) -
      (2 * quadChordSum₁ n k + 2 * quadChordSum₂' n k + quadChordSum₂'' n k) =
      (((longChordsQuadrant n 1).card : ℝ) - (2 * quadChordSum₁ n k + quadChordSum₂ n k)) +
      (quadChordSum₂ n k - (2 * quadChordSum₂' n k + quadChordSum₂'' n k)) by ring]
  linarith [show (C₁ + 392) * (k : ℝ) * (n : ℝ) = C₁ * (k : ℝ) * (n : ℝ) + 392 * (k : ℝ) * (n : ℝ)
    by ring]

/-! ### Step 3: Substituting Proposition 2.4 (`\eqref{S1asympt}`–`\eqref{S2''asympt}`) -/

private theorem card_arcBoxes_plus_vertex_eq {n : ℕ} (hn : 1 ≤ n) (α β : ℝ) :
    ((arcBoxes n α β).card : ℝ) +
      ((arcBoxes n α β ∩ vertexEntryCircleBoxes n).card : ℝ) =
      ((verticalArcBoxes n α β).card : ℝ) + ((horizontalArcBoxes n α β).card : ℝ) := by
  have hpart : verticalArcBoxes n α β ∪ horizontalArcBoxes n α β = arcBoxes n α β := by
    rw [verticalArcBoxes_def, horizontalArcBoxes_def, ← Finset.inter_union_distrib_left,
      verticalCircleBoxes_union_horizontalCircleBoxes hn]
    exact Finset.inter_eq_left.mpr (arcBoxes_subset_circleBoxes n α β)
  have hinter : verticalArcBoxes n α β ∩ horizontalArcBoxes n α β =
      arcBoxes n α β ∩ vertexEntryCircleBoxes n := by
    ext B; simp [mem_verticalArcBoxes_iff, mem_horizontalArcBoxes_iff,
      mem_vertexEntryCircleBoxes_iff, and_assoc, and_left_comm]
  have hnat := Finset.card_union_add_card_inter (verticalArcBoxes n α β) (horizontalArcBoxes n α β)
  rw [hpart, hinter] at hnat; exact_mod_cast hnat

private theorem abs_arcBoxes_sub_vh_le {n : ℕ} (hn : 1 ≤ n) (α β : ℝ) {cv ch C ε : ℝ}
    (hv : |((verticalArcBoxes n α β).card : ℝ) - cv * n| ≤ 2)
    (hh : |((horizontalArcBoxes n α β).card : ℝ) - ch * n| ≤ 2)
    (hΔ : ((arcBoxes n α β ∩ vertexEntryCircleBoxes n).card : ℝ) ≤ C * (n : ℝ) ^ ε) :
    |((arcBoxes n α β).card : ℝ) - (cv + ch) * n| ≤ 4 + C * (n : ℝ) ^ ε := by
  have hd := card_arcBoxes_plus_vertex_eq hn α β
  have hΔ_nn : (0 : ℝ) ≤ (arcBoxes n α β ∩ vertexEntryCircleBoxes n).card := Nat.cast_nonneg _
  rw [abs_le] at hv hh ⊢
  refine ⟨by linarith, by linarith⟩

private theorem uniform_quad_arcBoxes_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      (∀ {n : ℕ} {α β : ℝ}, 1 ≤ n → 0 ≤ α → α ≤ β → β ≤ π / 2 →
        |((arcBoxes n α β).card : ℝ) - (quadrantTrig₁ β - quadrantTrig₁ α) * n| ≤
          4 + C * (n : ℝ) ^ ε) ∧
      (∀ {n : ℕ} {α β : ℝ}, 1 ≤ n → π / 2 ≤ α → α ≤ β → β ≤ π →
        |((arcBoxes n α β).card : ℝ) - (quadrantTrig₂ β - quadrantTrig₂ α) * n| ≤
          4 + C * (n : ℝ) ^ ε) ∧
      (∀ {n : ℕ} {α β : ℝ}, 1 ≤ n → π ≤ α → α ≤ β → β ≤ 3 * π / 2 →
        |((arcBoxes n α β).card : ℝ) - (quadrantTrig₃ β - quadrantTrig₃ α) * n| ≤
          4 + C * (n : ℝ) ^ ε) := by
  obtain ⟨C, hC, hve⟩ := exists_card_vertexEntryCircleBoxes_le_rpow hε
  have hΔ (n : ℕ) (α β : ℝ) (hn : 1 ≤ n) :
      ((arcBoxes n α β ∩ vertexEntryCircleBoxes n).card : ℝ) ≤ C * (n : ℝ) ^ ε :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (hve n hn)
  refine ⟨C, hC,
    fun {n α β} hn hα hαβ hβ ↦ ?_, fun {n α β} hn hα hαβ hβ ↦ ?_, fun {n α β} hn hα hαβ hβ ↦ ?_⟩
  · have h := abs_arcBoxes_sub_vh_le hn α β
      (abs_card_verticalArcBoxes_sub_cos_le hn hα hαβ (hβ.trans (by linarith [Real.pi_pos])))
      (abs_card_horizontalArcBoxes_sub_sin_le hn (by linarith [Real.pi_pos] : -(π / 2) ≤ α) hαβ hβ)
      (hΔ n α β hn)
    rw [quadrantTrig₁_def, quadrantTrig₁_def]; convert h using 2; ring
  · have h := abs_arcBoxes_sub_vh_le hn α β
      (abs_card_verticalArcBoxes_sub_cos_le hn (by linarith [Real.pi_pos] : 0 ≤ α) hαβ hβ)
      (abs_card_horizontalArcBoxes_left_sub_sin_le hn hα hαβ (hβ.trans (by linarith [Real.pi_pos])))
      (hΔ n α β hn)
    rw [quadrantTrig₂_def, quadrantTrig₂_def]; convert h using 2; ring
  · have h := abs_arcBoxes_sub_vh_le hn α β
      (abs_card_verticalArcBoxes_lower_sub_cos_le hn hα hαβ (hβ.trans (by linarith [Real.pi_pos])))
      (abs_card_horizontalArcBoxes_left_sub_sin_le hn
        (by linarith [Real.pi_pos] : π / 2 ≤ α) hαβ hβ)
      (hΔ n α β hn)
    rw [quadrantTrig₃_def, quadrantTrig₃_def]; convert h using 2; ring

private theorem abs_subArc_quad₁_err {ε C : ℝ}
    (hbound : ∀ {n : ℕ} {α β : ℝ}, 1 ≤ n → 0 ≤ α → α ≤ β → β ≤ π / 2 →
      |((arcBoxes n α β).card : ℝ) - (quadrantTrig₁ β - quadrantTrig₁ α) * n| ≤
        4 + C * (n : ℝ) ^ ε)
    {n k i : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hi : i ∈ Finset.Icc 1 (3 * k)) :
    |((circleApproxBoxes n (subArc k i)).card : ℝ) -
      (quadrantTrig₁ ((i : ℝ) * subArcStep k) -
        quadrantTrig₁ (((i - 1 : ℕ) : ℝ) * subArcStep k)) * n| ≤ 4 + C * (n : ℝ) ^ ε := by
  have hi' := Finset.mem_Icc.mp hi
  rw [subArc_def, circleApproxBoxes_openCircleArc (by omega : 0 < n)]
  exact hbound hn (mul_nonneg (Nat.cast_nonneg _) (subArcStep_nonneg k))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (subArcStep_nonneg k))
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi'.2) (subArcStep_nonneg k)).trans_eq
      (three_mul_subArcStep hk))

private theorem abs_subArcSet_Icc_quad_err {ε C : ℝ} {f : ℝ → ℝ} {lo hi : ℝ}
    (hbound : ∀ {n : ℕ} {α β : ℝ}, 1 ≤ n → lo ≤ α → α ≤ β → β ≤ hi →
      |((arcBoxes n α β).card : ℝ) - (f β - f α) * n| ≤ 4 + C * (n : ℝ) ^ ε)
    {n k a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hab : a - 1 ≤ b)
    (hlo : lo ≤ ((a - 1 : ℕ) : ℝ) * subArcStep k) (hhi : (b : ℝ) * subArcStep k ≤ hi) :
    |((circleApproxBoxes n (subArcSet k (Finset.Icc a b))).card : ℝ) -
      subArcBracket f (Finset.Icc a b) k * n| ≤ 4 + C * (n : ℝ) ^ ε := by
  rw [subArcBracket_Icc ha hab k, circleApproxBoxes_subArcSet_Icc (by omega : 0 < n) ha hab]
  exact hbound hn hlo (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (subArcStep_nonneg k)) hhi

private theorem abs_quadrantTrig₁_step_le {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    |quadrantTrig₁ ((i : ℝ) * subArcStep k) -
      quadrantTrig₁ (((i - 1 : ℕ) : ℝ) * subArcStep k)| ≤ 2 / (k : ℝ) := by
  have hdiff : (i : ℝ) * subArcStep k - ((i - 1 : ℕ) : ℝ) * subArcStep k = subArcStep k := by
    rw [Nat.cast_sub hi, Nat.cast_one]; ring
  have hsin : |Real.sin ((i : ℝ) * subArcStep k) - Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k)| ≤
      subArcStep k := by
    refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
    rw [hdiff, abs_of_nonneg (subArcStep_nonneg k)]
  have hcos : |Real.cos ((i : ℝ) * subArcStep k) - Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k)| ≤
      subArcStep k := by
    refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
    rw [hdiff, abs_of_nonneg (subArcStep_nonneg k)]
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hstep_le : subArcStep k ≤ 1 / (k : ℝ) := by
    rw [subArcStep_def, div_le_div_iff₀ (by positivity) hkR]
    nlinarith [Real.pi_le_four]
  have htri := abs_add_le
    (Real.sin ((i : ℝ) * subArcStep k) - Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k))
    (-(Real.cos ((i : ℝ) * subArcStep k) - Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k)))
  rw [abs_neg] at htri
  have heq : (Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
      (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
        Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k)) =
      (Real.sin ((i : ℝ) * subArcStep k) - Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k)) +
      -(Real.cos ((i : ℝ) * subArcStep k) - Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k)) := by ring
  calc |quadrantTrig₁ ((i : ℝ) * subArcStep k) -
          quadrantTrig₁ (((i - 1 : ℕ) : ℝ) * subArcStep k)|
      ≤ |Real.sin ((i : ℝ) * subArcStep k) - Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k)| +
          |Real.cos ((i : ℝ) * subArcStep k) - Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k)| := by
        rw [quadrantTrig₁_def, quadrantTrig₁_def, heq]; exact htri
    _ ≤ subArcStep k + subArcStep k := add_le_add hsin hcos
    _ ≤ 1 / (k : ℝ) + 1 / (k : ℝ) := add_le_add hstep_le hstep_le
    _ = 2 / (k : ℝ) := by ring

private theorem abs_prod_step_err {n k : ℕ} {A B a b C₀ ε : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hε : 0 < ε) (hC₀ : 0 < C₀)
    (ha_err : |A - a * (n : ℝ)| ≤ 4 + C₀ * (n : ℝ) ^ ε)
    (hb_err : |B - b * (n : ℝ)| ≤ 8 + 2 * C₀ * (n : ℝ) ^ ε)
    (ha_le : |a| ≤ 2 / (k : ℝ)) (hB_nn : 0 ≤ B) (hB_le : B ≤ 8 * (n : ℝ)) :
    |A * B - a * b * (n : ℝ) ^ 2| ≤ 16 * (4 + C₀) * (n : ℝ) ^ (1 + ε) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have hE_le : 4 + C₀ * (n : ℝ) ^ ε ≤ (4 + C₀) * (n : ℝ) ^ ε := by nlinarith
  have han_le : |a * (n : ℝ)| ≤ 2 * (n : ℝ) / (k : ℝ) := by
    rw [abs_mul, abs_of_pos hnR]
    calc |a| * (n : ℝ) ≤ (2 / (k : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right ha_le hnR.le
      _ = 2 * (n : ℝ) / (k : ℝ) := by ring
  rw [show A * B - a * b * (n : ℝ) ^ 2 =
      (A - a * (n : ℝ)) * B + (a * (n : ℝ)) * (B - b * (n : ℝ)) by ring,
    Real.rpow_add hnR, Real.rpow_one]
  have htri := abs_add_le ((A - a * (n : ℝ)) * B) ((a * (n : ℝ)) * (B - b * (n : ℝ)))
  rw [abs_mul, abs_mul, abs_of_nonneg hB_nn] at htri
  have hm1 := mul_le_mul ha_err hB_le hB_nn (by positivity)
  have hm2 := mul_le_mul han_le hb_err (abs_nonneg _) (by positivity)
  have hm3 : (2 * (n : ℝ) / (k : ℝ)) * (8 + 2 * C₀ * (n : ℝ) ^ ε) ≤
      (2 * (n : ℝ)) * (2 * ((4 + C₀) * (n : ℝ) ^ ε)) :=
    mul_le_mul (div_le_self (by positivity) (by exact_mod_cast hk))
      (by linarith) (by positivity) (by positivity)
  have hm4 : (4 + C₀ * (n : ℝ) ^ ε) * (8 * (n : ℝ)) ≤
      ((4 + C₀) * (n : ℝ) ^ ε) * (8 * (n : ℝ)) := by gcongr
  nlinarith

private theorem card_circleApproxBoxes_le_eight_mul {n : ℕ} (hn : 1 ≤ n)
    (X : Set (EuclideanSpace ℝ (Fin 2))) :
    ((circleApproxBoxes n X).card : ℝ) ≤ 8 * (n : ℝ) := by
  classical
  have hsub : circleApproxBoxes n X ⊆ circleBoxes n := by
    intro B hB; simp only [circleApproxBoxes_def, Finset.mem_filter] at hB; exact hB.1
  exact_mod_cast (Finset.card_le_card hsub).trans (card_circleBoxes_lt_eight_mul hn).le

private theorem abs_Icc_subArc_prod_sum_sub_le {ε C₀ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀)
    (hq1 : ∀ {n : ℕ} {α β : ℝ}, 1 ≤ n → 0 ≤ α → α ≤ β → β ≤ π / 2 →
      |((arcBoxes n α β).card : ℝ) - (quadrantTrig₁ β - quadrantTrig₁ α) * n| ≤
        4 + C₀ * (n : ℝ) ^ ε)
    {n k lo hi : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hlo1 : 1 ≤ lo) (hhi3 : hi ≤ 3 * k)
    (hlen : hi + 1 - lo ≤ k) (B b : ℕ → ℝ)
    (hb_err : ∀ i ∈ Finset.Icc lo hi, |B i - b i * (n : ℝ)| ≤ 8 + 2 * C₀ * (n : ℝ) ^ ε)
    (hB_nn : ∀ i ∈ Finset.Icc lo hi, 0 ≤ B i)
    (hB_le : ∀ i ∈ Finset.Icc lo hi, B i ≤ 8 * (n : ℝ)) :
    |(∑ i ∈ Finset.Icc lo hi, ((circleApproxBoxes n (subArc k i)).card : ℝ) * B i) -
      (∑ i ∈ Finset.Icc lo hi,
        (quadrantTrig₁ ((i : ℝ) * subArcStep k) -
          quadrantTrig₁ (((i - 1 : ℕ) : ℝ) * subArcStep k)) * b i) * (n : ℝ) ^ 2| ≤
      16 * (4 + C₀) * (k : ℝ) * (n : ℝ) ^ (1 + ε) := by
  rw [Finset.sum_mul]
  have hbd := abs_sum_Icc_sub_mul_le lo hi
    (fun i ↦ ((circleApproxBoxes n (subArc k i)).card : ℝ) * B i)
    (fun i ↦ (quadrantTrig₁ ((i : ℝ) * subArcStep k) -
      quadrantTrig₁ (((i - 1 : ℕ) : ℝ) * subArcStep k)) * b i * (n : ℝ) ^ 2)
    (16 * (4 + C₀) * (n : ℝ) ^ (1 + ε)) (fun i hi_mem ↦ ?_)
  · have hcard_le : ((hi + 1 - lo : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlen
    exact hbd.trans (by
      rw [show 16 * (4 + C₀) * (k : ℝ) * (n : ℝ) ^ (1 + ε) =
        (k : ℝ) * (16 * (4 + C₀) * (n : ℝ) ^ (1 + ε)) by ring]
      exact mul_le_mul_of_nonneg_right hcard_le (by positivity))
  · rcases Finset.mem_Icc.mp hi_mem with ⟨hi_lo, hi_hi⟩
    simpa only [mul_assoc] using abs_prod_step_err hn hk hε hC₀
      (abs_subArc_quad₁_err hq1 hn hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hb_err i hi_mem) (abs_quadrantTrig₁_step_le hk (by omega)) (hB_nn i hi_mem) (hB_le i hi_mem)

/-- Asymptotic expansion `\eqref{S1asympt}`: for every $\varepsilon > 0$, there exists $C > 0$ such
that for all $n, k \in \mathbb{N}$ satisfying `BasicStepAssumption n k`,
$|S_1(n) - S_1(k) n^2| \le C k n^{1 + \varepsilon}$. -/
theorem exists_abs_quadChordSum₁_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n k : ℕ, BasicStepAssumption n k →
      |quadChordSum₁ n k - trigSumS₁ k * (n : ℝ) ^ 2| ≤ C * (k : ℝ) * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hq1, hq2, hq3⟩ := uniform_quad_arcBoxes_bounds hε
  refine ⟨16 * (4 + C₀), by positivity, fun n k hbasic ↦ ?_⟩
  have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1; have hn1 : 1 ≤ n := by omega
  have hγ_nn : 0 ≤ subArcStep k := subArcStep_nonneg k
  have hmain := abs_Icc_subArc_prod_sum_sub_le (lo := 1) (hi := k) hε hC₀ hq1 hn1 hk1
    le_rfl (by omega) (by omega) (fun i ↦ ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ))
    (fun i ↦ subArcBracket quadrantTrig₂ (idxI₁ i k) k +
      subArcBracket quadrantTrig₃ (idxJ₁ i k) k)
    (fun i hi ↦ ?_) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun _ _ ↦ card_circleApproxBoxes_le_eight_mul hn1 _)
  · have hfun2 : quadrantTrig₂ = fun t ↦ -Real.sin t - Real.cos t := funext quadrantTrig₂_def
    have hfun3 : quadrantTrig₃ = fun t ↦ -Real.sin t + Real.cos t := funext quadrantTrig₃_def
    rw [quadChordSum₁_def, trigSumS₁_def, ← hfun2, ← hfun3]
    simp only [quadrantTrig₁_def] at hmain; exact hmain
  · rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    have hbds := idxI₁_idxJ₁_bounds hk1 hi
    have hL_eq : circleApproxBoxes n (subArcSet k (idxL i k)) =
        circleApproxBoxes n (subArcSet k (idxI₁ i k)) ∪
          circleApproxBoxes n (subArcSet k (idxJ₁ i k)) := by
      rw [idxL_def, idxI₁_def, idxJ₁_def,
        circleApproxBoxes_subArcSet_Icc hn1 (by omega) (by omega),
        circleApproxBoxes_subArcSet_Icc hn1 (by omega) hbds.2.1,
        circleApproxBoxes_subArcSet_Icc hn1 (by omega) hbds.2.2.2, Nat.add_sub_cancel]
      exact (arcBoxes_union_adjacent hn1
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ_nn)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ_nn)).symm
    have hdisj : Disjoint (circleApproxBoxes n (subArcSet k (idxI₁ i k)))
        (circleApproxBoxes n (subArcSet k (idxJ₁ i k))) := by
      rw [idxI₁_def, idxJ₁_def,
        circleApproxBoxes_subArcSet_Icc hn1 (by omega) hbds.2.1,
        circleApproxBoxes_subArcSet_Icc hn1 (by omega) hbds.2.2.2, Nat.add_sub_cancel]
      have hdisj_q : Disjoint (arcBoxes n (π / 2) π) (arcBoxes n π (3 * π / 2)) := by
        have h := disjoint_arcBoxes_quadrant hn1 (j₁ := 2) (j₂ := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        norm_num at h; convert h using 2 <;> ring
      refine Finset.disjoint_left.mpr fun M hM1 hM2 ↦
        (Finset.disjoint_left.mp hdisj_q) (a := M) ?_ ?_
      · rw [← three_mul_subArcStep hk1, ← six_mul_subArcStep hk1]
        exact arcBoxes_mono n (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ_nn)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le_rfl) hγ_nn) hM1
      · rw [← nine_mul_subArcStep hk1, ← six_mul_subArcStep hk1]
        exact arcBoxes_mono n (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ_nn)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ_nn) hM2
    have hL_split : ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ) =
        ((circleApproxBoxes n (subArcSet k (idxI₁ i k))).card : ℝ) +
          ((circleApproxBoxes n (subArcSet k (idxJ₁ i k))).card : ℝ) := by
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [← hL_eq] at hcard; exact_mod_cast hcard
    have hI := abs_subArcSet_Icc_quad_err (n := n) (k := k) (a := 4 * k + i + 1) (b := 6 * k)
      hq2 hn1 (by omega) hbds.2.1
      (by rw [← three_mul_subArcStep hk1]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ_nn)
      (by rw [← six_mul_subArcStep hk1])
    have hJ := abs_subArcSet_Icc_quad_err (n := n) (k := k) (a := 6 * k + 1) (b := 8 * k + i - 1)
      hq3 hn1 (by omega) hbds.2.2.2
      (by rw [← six_mul_subArcStep hk1]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ_nn)
      (by rw [← nine_mul_subArcStep hk1]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ_nn)
    rw [← idxI₁_def] at hI; rw [← idxJ₁_def] at hJ; rw [hL_split]
    have htri := abs_add_le
      (((circleApproxBoxes n (subArcSet k (idxI₁ i k))).card : ℝ) -
        subArcBracket quadrantTrig₂ (idxI₁ i k) k * (n : ℝ))
      (((circleApproxBoxes n (subArcSet k (idxJ₁ i k))).card : ℝ) -
        subArcBracket quadrantTrig₃ (idxJ₁ i k) k * (n : ℝ))
    have hsum_le : |((circleApproxBoxes n (subArcSet k (idxI₁ i k))).card : ℝ) -
        subArcBracket quadrantTrig₂ (idxI₁ i k) k * (n : ℝ) +
        (((circleApproxBoxes n (subArcSet k (idxJ₁ i k))).card : ℝ) -
          subArcBracket quadrantTrig₃ (idxJ₁ i k) k * (n : ℝ))| ≤
        8 + 2 * C₀ * (n : ℝ) ^ ε := htri.trans (by linarith)
    convert hsum_le using 2; ring

private theorem abs_quadChordSum₂_part_sub_le {ε C₀ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀)
    (hq1 : ∀ {n : ℕ} {α β : ℝ}, 1 ≤ n → 0 ≤ α → α ≤ β → β ≤ π / 2 →
      |((arcBoxes n α β).card : ℝ) - (quadrantTrig₁ β - quadrantTrig₁ α) * n| ≤
        4 + C₀ * (n : ℝ) ^ ε)
    (idx : ℕ → ℕ → Finset ℕ) (f : ℝ → ℝ)
    (hq : ∀ {n k : ℕ}, BasicStepAssumption n k →
      ∀ i ∈ Finset.Icc (k + 1) (2 * k),
        |((circleApproxBoxes n (subArcSet k (idx i k))).card : ℝ) -
          subArcBracket f (idx i k) k * (n : ℝ)| ≤ 4 + C₀ * (n : ℝ) ^ ε) :
    ∃ C > 0, ∀ n k : ℕ, BasicStepAssumption n k →
      |(∑ i ∈ Finset.Icc (k + 1) (2 * k), ((circleApproxBoxes n (subArc k i)).card : ℝ) *
          ((circleApproxBoxes n (subArcSet k (idx i k))).card : ℝ)) -
        (∑ i ∈ Finset.Icc (k + 1) (2 * k),
          (quadrantTrig₁ ((i : ℝ) * subArcStep k) -
            quadrantTrig₁ (((i - 1 : ℕ) : ℝ) * subArcStep k)) *
            subArcBracket f (idx i k) k) * (n : ℝ) ^ 2| ≤
        C * (k : ℝ) * (n : ℝ) ^ (1 + ε) := by
  refine ⟨16 * (4 + C₀), by positivity, fun n k hbasic ↦ ?_⟩
  have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1; have hn1 : 1 ≤ n := by omega
  exact abs_Icc_subArc_prod_sum_sub_le hε hC₀ hq1 hn1 hk1 (by omega) (by omega) (by omega)
    (fun i ↦ ((circleApproxBoxes n (subArcSet k (idx i k))).card : ℝ))
    (fun i ↦ subArcBracket f (idx i k) k)
    (fun i hi ↦ (hq hbasic i hi).trans
      (by linarith [show 0 ≤ C₀ * (n : ℝ) ^ ε by positivity]))
    (fun _ _ ↦ Nat.cast_nonneg _)
    (fun _ _ ↦ card_circleApproxBoxes_le_eight_mul hn1 _)

/-- Asymptotic expansion `\eqref{S2'asympt}`: for every $\varepsilon > 0$, there exists $C > 0$ such
that for all $n, k \in \mathbb{N}$ satisfying `BasicStepAssumption n k`,
$|S_2'(n) - S_2'(k) n^2| \le C k n^{1 + \varepsilon}$. -/
theorem exists_abs_quadChordSum₂'_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n k : ℕ, BasicStepAssumption n k →
      |quadChordSum₂' n k - trigSumS₂₁ k * (n : ℝ) ^ 2| ≤ C * (k : ℝ) * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hq1, hq2, _⟩ := uniform_quad_arcBoxes_bounds hε
  obtain ⟨C, hC, hmain⟩ := abs_quadChordSum₂_part_sub_le hε hC₀ hq1 idxI₂ quadrantTrig₂
    (fun {n k} hbasic i hi ↦ by
      have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1
      have hbds := idxI₂_idxJ₂_idxK₂_bounds hk1 hi
      have h := abs_subArcSet_Icc_quad_err (n := n) (k := k) (a := 4 * k + i + 1) (b := 6 * k) hq2
        (by omega) (by omega) hbds.1
        (by rw [← three_mul_subArcStep hk1]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (subArcStep_nonneg _))
        (by rw [← six_mul_subArcStep hk1])
      rw [← idxI₂_def] at h; exact h)
  refine ⟨C, hC, fun n k hbasic ↦ ?_⟩
  have h := hmain n k hbasic
  rw [quadChordSum₂'_def, trigSumS₂₁_def]
  have hfun : quadrantTrig₂ = fun t ↦ -Real.sin t - Real.cos t := funext quadrantTrig₂_def
  rw [hfun] at h; simp only [quadrantTrig₁_def] at h; exact h

/-- Asymptotic expansion `\eqref{S2''asympt}`: for every $\varepsilon > 0$, there exists $C > 0$
such that for all $n, k \in \mathbb{N}$ satisfying `BasicStepAssumption n k`,
$|S_2''(n) - S_2''(k) n^2| \le C k n^{1 + \varepsilon}$. -/
theorem exists_abs_quadChordSum₂''_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n k : ℕ, BasicStepAssumption n k →
      |quadChordSum₂'' n k - trigSumS₂₂ k * (n : ℝ) ^ 2| ≤ C * (k : ℝ) * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hq1, _, hq3⟩ := uniform_quad_arcBoxes_bounds hε
  obtain ⟨C, hC, hmain⟩ := abs_quadChordSum₂_part_sub_le hε hC₀ hq1 (fun _ k ↦ idxJ₂ k)
    quadrantTrig₃
    (fun {n k} hbasic _ _ ↦ by
      have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1
      have h := abs_subArcSet_Icc_quad_err (n := n) (k := k) (a := 6 * k + 1) (b := 9 * k) hq3
        (by omega) (by omega) (by omega)
        (by rw [← six_mul_subArcStep hk1]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (subArcStep_nonneg _))
        (by rw [← nine_mul_subArcStep hk1])
      rw [← idxJ₂_def] at h; exact h)
  refine ⟨C, hC, fun n k hbasic ↦ ?_⟩
  have h := hmain n k hbasic
  rw [quadChordSum₂''_def, trigSumS₂₂_def]
  have hfun : quadrantTrig₃ = fun t ↦ -Real.sin t + Real.cos t := funext quadrantTrig₃_def
  rw [hfun] at h; simp only [quadrantTrig₁_def] at h; exact h

/-! ### Step 7 & Theorem 3.1 ( and ) -/

private theorem basicStepAssumption_sqrt {n : ℕ} (hn : 49 ≤ n) :
    BasicStepAssumption n (Nat.sqrt n) := by
  have hsqrt7 : 7 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega : 7 * 7 ≤ n)
  have hsq : (Nat.sqrt n) ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  exact ⟨by omega, by omega, by nlinarith⟩

private theorem nat_sqrt_rpow_bounds {n : ℕ} (hn : 49 ≤ n) :
    (Nat.sqrt n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧ (n : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk1 : (1 : ℝ) ≤ Nat.sqrt n := by
    have h7 := Nat.le_sqrt.mpr (by omega : 7 * 7 ≤ n); exact_mod_cast (by omega : 1 ≤ Nat.sqrt n)
  have hlo_sq : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have hsq : (Nat.sqrt n) ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
    exact_mod_cast hsq
  have hhi_sq : (n : ℝ) ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    have hlt : n ≤ (Nat.sqrt n + 1) ^ 2 := by rw [sq]; exact (Nat.lt_succ_sqrt n).le
    have hle : (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt
    simpa [Nat.cast_add, Nat.cast_one] using hle
  have hrpow_sq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn]; norm_num
  have hsqrt_nn : (0 : ℝ) ≤ Nat.sqrt n := Nat.cast_nonneg _
  have hrpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn_nn _
  refine ⟨by nlinarith, ?_⟩
  have hle1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by nlinarith
  linarith

/-- Equation `\eqref{asympt_Ch}`: for every $\varepsilon > 0$,
$$|\mathrm{Ch}(n)| = \frac{24 + 24\sqrt{3} + \pi(2\sqrt{3} - 4)}{3} \cdot n^2 +
  O_\varepsilon(n^{3/2 + \varepsilon}).$$ -/
theorem card_longChords_sub_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ ((longChords n).card : ℝ) -
      ((24 + 24 * √3 + π * (2 * √3 - 4)) / 3) * (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) + ε)) := by
  obtain ⟨C₁, C₂, _, _, hquad⟩ := exists_abs_card_longChordsQuadrant_sub_quadChordSums
  obtain ⟨C₃, _, hS1⟩ := exists_abs_quadChordSum₁_sub_le hε
  obtain ⟨C₄, _, hS21⟩ := exists_abs_quadChordSum₂'_sub_le hε
  obtain ⟨C₅, _, hS22⟩ := exists_abs_quadChordSum₂''_sub_le hε
  obtain ⟨C₆, _, hcomb⟩ := exists_abs_combinedTrigSum_sub_le
  set M := (24 + 24 * √3 + π * (2 * √3 - 4)) / 3
  set Ctot := 4 * C₁ + 2 * (4 * C₂ + C₆) + (8 * C₃ + 8 * C₄ + 4 * C₅)
  refine Asymptotics.IsBigO.of_bound Ctot (eventually_atTop.mpr ⟨49, fun n hn ↦ ?_⟩)
  set k := Nat.sqrt n
  have hbasic := basicStepAssumption_sqrt hn
  have hk1 : 1 ≤ k := hbasic.2.1; have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hk_le, hsqrt_le⟩ := nat_sqrt_rpow_bounds hn
  have hCh4 : ((longChords n).card : ℝ) = 4 * ((longChordsQuadrant n 1).card : ℝ) := by
    exact_mod_cast card_longChords_eq_four_mul hn1
  have hq := hquad n k hbasic; have hs1 := hS1 n k hbasic
  have hs21 := hS21 n k hbasic; have hs22 := hS22 n k hbasic; have hc := hcomb k hk1
  have hc_mul : |4 * (2 * trigSumS₁ k + 2 * trigSumS₂₁ k + trigSumS₂₂ k) * (n : ℝ) ^ 2 -
      M * (n : ℝ) ^ 2| ≤ C₆ * ((n : ℝ) ^ 2 / (k : ℝ)) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
    calc |4 * (2 * trigSumS₁ k + 2 * trigSumS₂₁ k + trigSumS₂₂ k) - M| * (n : ℝ) ^ 2
        ≤ (C₆ / (k : ℝ)) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg (n : ℝ))
      _ = C₆ * ((n : ℝ) ^ 2 / (k : ℝ)) := by ring
  set e₀ := ((longChordsQuadrant n 1).card : ℝ) -
    (2 * quadChordSum₁ n k + 2 * quadChordSum₂' n k + quadChordSum₂'' n k)
  set e₁ := quadChordSum₁ n k - trigSumS₁ k * (n : ℝ) ^ 2
  set e₂ := quadChordSum₂' n k - trigSumS₂₁ k * (n : ℝ) ^ 2
  set e₃ := quadChordSum₂'' n k - trigSumS₂₂ k * (n : ℝ) ^ 2
  set e₄ := 4 * (2 * trigSumS₁ k + 2 * trigSumS₂₁ k + trigSumS₂₂ k) * (n : ℝ) ^ 2 - M * (n : ℝ) ^ 2
  have habs_tot : |((longChords n).card : ℝ) - M * (n : ℝ) ^ 2| ≤
      (4 * C₁) * ((k : ℝ) * (n : ℝ)) + (4 * C₂ + C₆) * ((n : ℝ) ^ 2 / (k : ℝ)) +
      (8 * C₃ + 8 * C₄ + 4 * C₅) * ((k : ℝ) * (n : ℝ) ^ (1 + ε)) := by
    rw [show ((longChords n).card : ℝ) - M * (n : ℝ) ^ 2 =
      4 * e₀ + 8 * e₁ + 8 * e₂ + 4 * e₃ + e₄ by dsimp [e₀, e₁, e₂, e₃, e₄]; rw [hCh4]; ring]
    have htri1 := abs_add_le (4 * e₀ + 8 * e₁ + 8 * e₂ + 4 * e₃) e₄
    have htri2 := abs_add_le (4 * e₀ + 8 * e₁ + 8 * e₂) (4 * e₃)
    have htri3 := abs_add_le (4 * e₀ + 8 * e₁) (8 * e₂)
    have htri4 := abs_add_le (4 * e₀) (8 * e₁)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at htri2 htri4
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)] at htri3 htri4; linarith
  have hterm1 : (k : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) + ε) := by
    calc (k : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hk_le hn_pos.le
      _ = (n : ℝ) ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ ((3 / 2 : ℝ) + ε) := Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
  have hterm2 : (n : ℝ) ^ 2 / (k : ℝ) ≤ 2 * (n : ℝ) ^ ((3 / 2 : ℝ) + ε) := by
    have h1 := div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) (by positivity)
      (by linarith : (n : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (k : ℝ))
    have h2 : (n : ℝ) ^ 2 / ((n : ℝ) ^ (1 / 2 : ℝ) / 2) = 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have hrpow_sq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
      calc (n : ℝ) ^ 2 / ((n : ℝ) ^ (1 / 2 : ℝ) / 2)
          = (((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 / ((n : ℝ) ^ (1 / 2 : ℝ) / 2) := by rw [hrpow_sq]
        _ = 2 * (((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
        _ = 2 * ((n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by rw [hrpow_sq]
    have h3 := Real.rpow_le_rpow_of_exponent_le hn1R (by linarith : (3 / 2 : ℝ) ≤ 3 / 2 + ε)
    linarith
  have hterm3 : (k : ℝ) * (n : ℝ) ^ (1 + ε) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) + ε) := by
    have h1 := mul_le_mul_of_nonneg_right hk_le (Real.rpow_nonneg hn_pos.le (1 + ε))
    rw [← Real.rpow_add hn_pos] at h1; convert h1 using 2; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have ha := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 4 * C₁)
  have hb := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ 4 * C₂ + C₆)
  have hc' := mul_le_mul_of_nonneg_left hterm3 (by positivity : 0 ≤ 8 * C₃ + 8 * C₄ + 4 * C₅)
  dsimp [Ctot] at *; linarith

private theorem tendsto_div_sq_of_sub_isBigO {f : ℕ → ℝ} {M δ : ℝ} (hδ : 0 < δ)
    (hbigO : (fun n : ℕ ↦ f n - M * (n : ℝ) ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (2 - δ))) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ 2) atTop (𝓝 M) := by
  obtain ⟨C, _, hbd⟩ := hbigO.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hbd; obtain ⟨N₀, hN₀⟩ := hbd
  have herr_tend : Tendsto (fun n : ℕ ↦ (f n - M * (n : ℝ) ^ 2) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (by
      simpa using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop) :
        Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-δ)) atTop (𝓝 0))) η hη
    refine ⟨max (max N₀ N₁) 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
    have h0 := hN₀ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have h1 := hN₁ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
    have hpow_eq : C * (n : ℝ) ^ (2 - δ) / (n : ℝ) ^ 2 = C * (n : ℝ) ^ (-δ) := by
      rw [mul_div_assoc, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
      congr 2; push_cast; ring
    exact (div_le_div_of_nonneg_right h0 (sq_nonneg _)).trans_lt (hpow_eq ▸ h1)
  exact (by simpa using tendsto_const_nhds.add herr_tend :
    Tendsto (fun n : ℕ ↦ M + (f n - M * (n : ℝ) ^ 2) / (n : ℝ) ^ 2) atTop (𝓝 M)).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hnR]; ring⟩)

/-- **Theorem 3.1**: the limiting proportion of long physical chords
among all pairs in $C(n) \times C(n)$ equals
$$\mathrm{Pr}_{\mathrm{Be},\,\Box} = \lim_{n \to \infty} \frac{|\mathrm{Ch}(n)|}{|C(n)|^2}
  = \frac{1 + \sqrt{3}}{8} - \frac{\pi(2 - \sqrt{3})}{96}.$$ -/
theorem tendsto_card_longChords_div_sq :
    Tendsto (fun n : ℕ ↦ ((longChords n).card : ℝ) / ((circleBoxes n).card : ℝ) ^ 2)
      atTop (𝓝 ((1 + √3) / 8 - π * (2 - √3) / 96)) := by
  have hnum := tendsto_div_sq_of_sub_isBigO (δ := 1 / 4) (by norm_num) (by
    convert card_longChords_sub_isBigO (by norm_num : (0 : ℝ) < 1 / 4) using 2; norm_num)
  have hden := tendsto_div_sq_of_sub_isBigO (δ := 1 / 2) (by norm_num) (by
    convert card_circleBoxes_sq_sub_isBigO (by norm_num : (0 : ℝ) < 1 / 2) using 2; norm_num)
  have hdiv := hnum.div hden (by norm_num : (64 : ℝ) ≠ 0)
  rw [combinedTrigSum_div_sixty_four] at hdiv
  refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only [Pi.div_apply]; have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hnR]

/-- **Theorem 3.1** (, discrete-chord normalization): the limiting proportion
of long physical chords among all discrete chords in $T(n)$ has the same value
$\frac{1 + \sqrt{3}}{8} - \frac{\pi(2 - \sqrt{3})}{96}$. -/
theorem tendsto_card_longChords_div_discreteChords :
    Tendsto (fun n : ℕ ↦ ((longChords n).card : ℝ) / ((discreteChords n).card : ℝ))
      atTop (𝓝 ((1 + √3) / 8 - π * (2 - √3) / 96)) := by
  have hratio : Tendsto (fun n : ℕ ↦
      ((circleBoxes n).card : ℝ) ^ 2 / ((discreteChords n).card : ℝ)) atTop (𝓝 1) := by
    have herr : Tendsto (fun n : ℕ ↦ 1 / (((circleBoxes n).card : ℝ) - 1)) atTop (𝓝 0) :=
      squeeze_zero'
        (eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hc4 : 4 * (n : ℝ) ≤ ((circleBoxes n).card : ℝ) := by
            exact_mod_cast four_mul_le_card_circleBoxes hn
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hsub_pos : (0 : ℝ) < ((circleBoxes n).card : ℝ) - 1 := by linarith
          exact div_nonneg zero_le_one hsub_pos.le⟩)
        (eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hc4 : 4 * (n : ℝ) ≤ ((circleBoxes n).card : ℝ) := by
            exact_mod_cast four_mul_le_card_circleBoxes hn
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hpos4 : (0 : ℝ) < 4 * (n : ℝ) + (-1 : ℝ) := by linarith
          exact div_le_div_of_nonneg_left zero_le_one hpos4 (by linarith)⟩)
        (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
            tendsto_const_nhds))
    refine (by simpa using tendsto_const_nhds.add herr :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (((circleBoxes n).card : ℝ) - 1)) atTop (𝓝 1)).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; have hc4 : 4 * n ≤ (circleBoxes n).card := four_mul_le_card_circleBoxes hn
    have hcR : (4 : ℝ) ≤ ((circleBoxes n).card : ℝ) := by
      exact_mod_cast (by omega : 4 ≤ (circleBoxes n).card)
    rw [card_discreteChords, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ (circleBoxes n).card),
      Nat.cast_one]
    field_simp [show ((circleBoxes n).card : ℝ) ≠ 0 by linarith,
      show ((circleBoxes n).card : ℝ) - 1 ≠ 0 by linarith]; ring
  refine (by simpa using tendsto_card_longChords_div_sq.mul hratio :
    Tendsto (fun n : ℕ ↦ (((longChords n).card : ℝ) / ((circleBoxes n).card : ℝ) ^ 2) *
      (((circleBoxes n).card : ℝ) ^ 2 / ((discreteChords n).card : ℝ)))
      atTop (𝓝 ((1 + √3) / 8 - π * (2 - √3) / 96))).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only; have hc4 : 4 * n ≤ (circleBoxes n).card := four_mul_le_card_circleBoxes hn
  have hcR : (4 : ℝ) ≤ ((circleBoxes n).card : ℝ) := by
    exact_mod_cast (by omega : 4 ≤ (circleBoxes n).card)
  have hdisc_ne : ((discreteChords n).card : ℝ) ≠ 0 := by
    rw [card_discreteChords, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ (circleBoxes n).card),
      Nat.cast_one]; nlinarith
  field_simp [hdisc_ne, show ((circleBoxes n).card : ℝ) ^ 2 ≠ 0 by positivity]

/-- **Theorem 3.1** in terms of `bertrandMonitorProb` (matching the
referee's double integral `integral_monitorCircleDensity_double`). -/
theorem tendsto_card_longChords_div_sq_eq_bertrandMonitorProb :
    Tendsto (fun n : ℕ ↦ ((longChords n).card : ℝ) / ((circleBoxes n).card : ℝ) ^ 2)
      atTop (𝓝 bertrandMonitorProb) := by
  rw [bertrandMonitorProb_def]; exact tendsto_card_longChords_div_sq

end Papers.arxiv_2211_06749
