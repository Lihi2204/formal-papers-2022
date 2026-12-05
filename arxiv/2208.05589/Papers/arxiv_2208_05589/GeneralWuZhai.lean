module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Stucky, "Certain floor function sums
   over powers", arXiv:2208.05589, https://arxiv.org/abs/2208.05589. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05589.Defs
public import Papers.arxiv_2208_05589.Spacing

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# General Wu--Zhai Bound for Power-Supported Floor Sums

Formalization of Section 3.1, Section 3.2, Theorem 1.1, and the trivial-bound comparison from
Joshua Stucky, *Certain floor function sums over powers* (`arXiv:2208.05589`), in Lean with
standard Lean axioms.

## Main declarations

- `floorSum_decomposition_boundary_counterexample`
- `decomp_sub_floorSum_eq`, `norm_floorSum_sub_decomp_le`
- `norm_floorFlatSum_le`, `norm_floorSharpSum_sub_main_le`
- `abs_sawtoothFlat_le`, `norm_sawtoothSharp_le`, `sawtoothErr_trivial_le`
- `norm_floorSum_sub_main_four_terms`
- `general_wu_zhai_quantitative`, `general_wu_zhai`
- `norm_floorTruncSum_trivial_le`, `norm_floorClosedTruncSum_trivial_le`,
  `floorSum_trivial_bound`, `general_wu_zhai_exponent_lt_trivial`
- `general_wu_zhai_benchmark_two`

## Source correspondence

- `Fractional_Sums_over_Powers.tex`: Section 3.1 hyperbola
  decomposition (`floorSum_decomposition_boundary_counterexample`, `decomp_sub_floorSum_eq`,
  `norm_floorSum_sub_decomp_le`), `\eqref{eq:FracTailBound}` (`norm_floorFlatSum_le`),
  `\eqref{eq:Main+Error}` (`norm_floorSharpSum_sub_main_le`), `\eqref{eq:coleTrivial}`
  (`abs_sawtoothFlat_le`, `norm_sawtoothSharp_le`, `sawtoothErr_trivial_le`),
  `\eqref{eq:FourErrorTerms}` (`norm_floorSum_sub_main_four_terms`), `\label{thm:GeneralWuZhai}`
  and Section 3.2 (`general_wu_zhai_quantitative`, `general_wu_zhai`),
  `\eqref{eq:SfDaggerTrivial}` and the trivial-bound remark (`norm_floorTruncSum_trivial_le`,
  `norm_floorClosedTruncSum_trivial_le`, `floorSum_trivial_bound`,
  `general_wu_zhai_exponent_lt_trivial`).

## Formalization Notes

In Section 3.1, the literal identity
$S_f(x) = S_f^\dagger(x; B) + S_f^\flat(x; A; B) + S_f^\sharp(x; A)$ can overcount the boundary
term $n = \lfloor B \rfloor$ by one copy (witnessed by
`floorSum_decomposition_boundary_counterexample` at $r = 2$, $h \equiv 1$, $x = 9$, $A = 3$,
$B = 2$). The exact boundary discrepancy is isolated in `decomp_sub_floorSum_eq`, bounded by
$C (x / B)^{\alpha / r}$ in `norm_floorSum_sub_decomp_le`, and absorbed into the spacing error
term in `norm_floorSum_sub_main_four_terms`.
-/

public section

namespace Papers.arxiv_2208_05589

open scoped Asymptotics

section ElementaryPowerSumBounds

private lemma rpow_one_div_pow {a : ℝ} (ha : 0 ≤ a) {r : ℕ} (hr : 1 ≤ r) :
    (a ^ (1 / (r : ℝ))) ^ r = a := by
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [← Real.rpow_natCast _ r, ← Real.rpow_mul ha, one_div_mul_cancel hr_ne, Real.rpow_one]

private lemma norm_sub_four_le (a b c d e : ℂ) :
    ‖a - e‖ ≤ ‖a - (b + c + d)‖ + ‖b‖ + ‖c‖ + ‖d - e‖ := by
  have hid : a - e = (a - (b + c + d)) + b + c + (d - e) := by ring
  rw [hid]
  have h1 := norm_add_le ((a - (b + c + d)) + b + c) (d - e)
  have h2 := norm_add_le ((a - (b + c + d)) + b) c
  have h3 := norm_add_le (a - (b + c + d)) b
  linarith

private lemma rpow_neg_le_sub_rpow_div {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-p) ≤
      ((k : ℝ) ^ (1 - p) - ((k + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - p)) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun t ht ↦ (Real.continuousAt_rpow_const t (1 - p)
      (Or.inl (hk_pos.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt (fun u : ℝ ↦ u ^ (1 - p)) ((1 - p) * t ^ (-p)) t := fun t ht ↦ by
    have hd := Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (hk_pos.trans ht.1).ne')
    rwa [show 1 - p - 1 = -p by ring] at hd
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - p))
    (fun t : ℝ ↦ (1 - p) * t ^ (-p)) hlt hcont hderiv
  rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
  have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (-p) ≤ c ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le (by linarith)
  rw [le_div_iff₀ (sub_pos.mpr hp)]; nlinarith [hslope]

private lemma sum_Ioc_rpow_neg_le {p : ℝ} (hp : 1 < p) {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ n ∈ Finset.Ioc M N, (n : ℝ) ^ (-p) ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  by_cases hMN : M ≤ N
  · have haux : ∀ k : ℕ, ∑ n ∈ Finset.Ioc M (M + k), (n : ℝ) ^ (-p) ≤
        ((M : ℝ) ^ (1 - p) - ((M + k : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Ioc M (M + (k + 1)) =
            insert (M + k + 1) (Finset.Ioc M (M + k)) := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), show M + (k + 1) = M + k + 1 by omega]
        have hstep := rpow_neg_le_sub_rpow_div hp (by omega : 1 ≤ M + k)
        linarith [add_le_add hstep ih,
          show (((M + k : ℕ) : ℝ) ^ (1 - p) - ((M + k + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) +
              ((M : ℝ) ^ (1 - p) - ((M + k : ℕ) : ℝ) ^ (1 - p)) / (p - 1) =
              ((M : ℝ) ^ (1 - p) - ((M + k + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) by ring]
    have hN := haux (N - M)
    rw [Nat.add_sub_of_le hMN] at hN
    exact hN.trans (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hp1.le)
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _) hp1.le

private lemma summable_shift_rpow_neg {p : ℝ} (hp : 1 < p) (M : ℕ) :
    Summable fun k : ℕ ↦ ((k + M + 1 : ℕ) : ℝ) ^ (-p) := by
  have hs := (Real.summable_nat_rpow_inv.mpr hp).comp_injective
    (fun a b (h : a + M + 1 = b + M + 1) ↦ by omega)
  exact hs.congr fun k ↦ (Real.rpow_neg (Nat.cast_nonneg (k + M + 1)) p).symm

private lemma tsum_shift_rpow_neg_le {p : ℝ} (hp : 1 < p) {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-p) ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun K ↦ ?_
  have himg : Finset.Ioc M (M + K) = (Finset.range K).image (fun k ↦ k + M + 1) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - (M + 1), by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
  rw [← Finset.sum_image (f := fun n : ℕ ↦ (n : ℝ) ^ (-p))
    (fun _ _ _ _ h ↦ by omega), ← himg]
  exact sum_Ioc_rpow_neg_le hp hM (M + K)

private lemma floor_rpow_sub_le {p Y : ℝ} (hp : 1 < p) (hY : 1 ≤ Y) :
    (⌊Y⌋₊ : ℝ) ^ (1 - p) / (p - 1) ≤ (2 ^ (p - 1) / (p - 1)) * Y ^ (1 - p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hM1 : 1 ≤ ⌊Y⌋₊ := by have := Nat.floor_pos.mpr hY; omega
  have hY2 : Y / 2 ≤ (⌊Y⌋₊ : ℝ) := by
    have h1 := Nat.lt_floor_add_one Y
    have h2 : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hM1
    linarith
  have hpow : (⌊Y⌋₊ : ℝ) ^ (1 - p) ≤ 2 ^ (p - 1) * Y ^ (1 - p) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hY2 (by linarith)).trans_eq ?_
    rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num), show -(1 - p) = p - 1 by ring, mul_comm]
  calc (⌊Y⌋₊ : ℝ) ^ (1 - p) / (p - 1)
      ≤ (2 ^ (p - 1) * Y ^ (1 - p)) / (p - 1) := div_le_div_of_nonneg_right hpow hp1.le
    _ = (2 ^ (p - 1) / (p - 1)) * Y ^ (1 - p) := by ring

private lemma rpow_one_sub_two_mul_r {r : ℕ} (hr : 1 ≤ r) {α x A : ℝ}
    (hx : 1 ≤ x) (hA : 1 ≤ A) :
    x * ((x / A) ^ (1 / (r : ℝ))) ^ (1 - (2 * (r : ℝ) - α)) =
      (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  have hA_pos : 0 < A := by linarith
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [← Real.rpow_mul (by positivity),
    show (1 / (r : ℝ)) * (1 - (2 * (r : ℝ) - α)) = (1 + α) / (r : ℝ) - 2 by
      field_simp [hr_ne]; ring,
    Real.rpow_sub (by positivity), Real.rpow_two, div_pow]
  field_simp [hx_pos.ne', hA_pos.ne']

private lemma norm_powerMainTerm_le {r : ℕ} {α C : ℝ} (hC : 0 ≤ C) (h : ℕ → ℂ)
    (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) (d : ℕ) :
    ‖h (d + 1) / ((((d + 1 : ℕ) ^ r : ℕ) : ℂ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℂ)))‖ ≤
      C * ((d + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) - α)) := by
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hden : ((d + 1 : ℕ) : ℝ) ^ r * ((d + 1 : ℕ) : ℝ) ^ r ≤
      (((d + 1 : ℕ) ^ r : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℝ)) := by
    push_cast; gcongr; linarith
  calc ‖h (d + 1)‖ / ((((d + 1 : ℕ) ^ r : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℝ)))
      ≤ (C * ((d + 1 : ℕ) : ℝ) ^ α) / (((d + 1 : ℕ) : ℝ) ^ r * ((d + 1 : ℕ) : ℝ) ^ r) :=
        div_le_div₀ (by positivity) (hh (d + 1) (by omega)) (by positivity) hden
    _ = C * ((d + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) - α)) := by
        rw [← Real.rpow_natCast ((d + 1 : ℕ) : ℝ) r, ← Real.rpow_add hd_pos, mul_div_assoc,
          ← Real.rpow_sub hd_pos]; congr 2; ring

private lemma sum_Icc_rpow_neg_le_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-q) ≤ (N : ℝ) ^ (1 - q) / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction N with
  | zero => simp [Real.zero_rpow h1q.ne']
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-q) ≤
        (((k + 1 : ℕ) : ℝ) ^ (1 - q) - (k : ℝ) ^ (1 - q)) / (1 - q) := by
      rcases k.eq_zero_or_pos with rfl | hk_pos_nat
      · simp only [zero_add, Nat.cast_one, Real.one_rpow, Nat.cast_zero,
          Real.zero_rpow h1q.ne', sub_zero]
        exact (le_div_iff₀ h1q).mpr (by linarith)
      · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
        have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - q))
            (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun t ht ↦
          (Real.continuousAt_rpow_const t (1 - q)
            (Or.inl (hk_pos.trans_le ht.1).ne')).continuousWithinAt
        have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
            HasDerivAt (fun u : ℝ ↦ u ^ (1 - q)) ((1 - q) * t ^ (-q)) t := fun t ht ↦ by
          have hd := Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl (hk_pos.trans ht.1).ne')
          rwa [show 1 - q - 1 = -q by ring] at hd
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - q))
          (fun t : ℝ ↦ (1 - q) * t ^ (-q)) hlt hcont hderiv
        rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
        have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (-q) ≤ c ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le (by linarith)
        rw [le_div_iff₀ h1q]; nlinarith [hslope]
    linarith [add_le_add hstep ih,
      show (((k + 1 : ℕ) : ℝ) ^ (1 - q) - (k : ℝ) ^ (1 - q)) / (1 - q) +
          (k : ℝ) ^ (1 - q) / (1 - q) = ((k + 1 : ℕ) : ℝ) ^ (1 - q) / (1 - q) by ring]

private lemma natFloor_eq_sub_periodicBernoulli {t : ℝ} (ht : 0 ≤ t) :
    (⌊t⌋₊ : ℝ) = t - Asymptotics.periodicBernoulli 1 t - 1 / 2 := by
  have hfl : ⌊t⌋ = (⌊t⌋₊ : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by simpa using Nat.floor_le ht, by simpa using Nat.lt_floor_add_one t⟩
  rw [Asymptotics.periodicBernoulli_one_eq, Int.fract, hfl]; push_cast; ring

private lemma floor_sub_floor_eq_real {r d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (⌊x / (d : ℝ) ^ r⌋₊ : ℝ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℝ) =
      x / ((d : ℝ) ^ r * ((d : ℝ) ^ r + 1)) +
        Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + 1)) -
        Asymptotics.periodicBernoulli 1 (x / (d : ℝ) ^ r) := by
  have hdr_pos : (0 : ℝ) < (d : ℝ) ^ r := pow_pos (by exact_mod_cast hd) r
  have hdr1_pos : (0 : ℝ) < (d : ℝ) ^ r + 1 := by linarith
  rw [natFloor_eq_sub_periodicBernoulli (div_nonneg hx hdr_pos.le),
    natFloor_eq_sub_periodicBernoulli (div_nonneg hx hdr1_pos.le)]
  have hdiff : x / (d : ℝ) ^ r - x / ((d : ℝ) ^ r + 1) =
      x / ((d : ℝ) ^ r * ((d : ℝ) ^ r + 1)) := by
    field_simp [hdr_pos.ne', hdr1_pos.ne']; ring
  linarith

private lemma floor_sub_floor_eq_complex {r d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (⌊x / (d : ℝ) ^ r⌋₊ : ℂ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℂ) =
      (x : ℂ) / ((((d ^ r : ℕ) : ℂ) * (((d ^ r + 1 : ℕ) : ℂ)))) +
        (Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + 1)) : ℂ) -
        (Asymptotics.periodicBernoulli 1 (x / (d : ℝ) ^ r) : ℂ) := by
  have h := congr_arg ((↑) : ℝ → ℂ) (floor_sub_floor_eq_real (r := r) hd hx)
  push_cast at h ⊢; exact h

end ElementaryPowerSumBounds

section HyperbolaDecomposition

private lemma powerSupported_two_one_eq_zero_of_two_three {k : ℕ} (hk : k = 2 ∨ k = 3) :
    powerSupported 2 (fun _ ↦ (1 : ℂ)) k = 0 := by
  refine powerSupported_eq_zero_of_not_exists 2 _ fun ⟨d, hd1, hdr⟩ ↦ ?_
  have : d = 1 ∨ 2 ≤ d := by omega
  rcases this with rfl | h2 <;> rcases hk with rfl | rfl <;> nlinarith

/-- Concrete counterexample showing that the literal hyperbola decomposition
$S_f(x) = S_f^\dagger(x; B) + S_f^\flat(x; A; B) + S_f^\sharp(x; A)$ can fail at the boundary
$n = \lfloor B \rfloor$: for $r = 2$, $h \equiv 1$, $x = 9$, $A = 3$, $B = 2$ (satisfying
$1 \le B \le A \le \sqrt{x}$), $S_f(9) = 7$ whereas the right-hand sum equals $8$. -/
theorem floorSum_decomposition_boundary_counterexample :
    (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ (9 : ℝ) ^ (1 / 2 : ℝ) ∧
    floorSum (powerSupported 2 (fun _ ↦ (1 : ℂ))) 9 = 7 ∧
    floorClosedTruncSum (powerSupported 2 (fun _ ↦ (1 : ℂ))) 9 2 +
      floorFlatSum 2 (fun _ ↦ (1 : ℂ)) 9 3 2 +
      floorSharpSum 2 (fun _ ↦ (1 : ℂ)) 9 3 = 8 ∧
    floorSum (powerSupported 2 (fun _ ↦ (1 : ℂ))) 9 ≠
      floorClosedTruncSum (powerSupported 2 (fun _ ↦ (1 : ℂ))) 9 2 +
        floorFlatSum 2 (fun _ ↦ (1 : ℂ)) 9 3 2 +
        floorSharpSum 2 (fun _ ↦ (1 : ℂ)) 9 3 := by
  have hsqrt9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hsqrt4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  let f := powerSupported 2 (fun _ ↦ (1 : ℂ))
  have hp9 : f 9 = 1 := powerSupported_pow (r := 2) (d := 3) (by decide) (by decide) _
  have hp4 : f 4 = 1 := powerSupported_pow (r := 2) (d := 2) (by decide) (by decide) _
  have hp1 : f 1 = 1 := powerSupported_pow (r := 2) (d := 1) (by decide) (by decide) _
  have hp3 : f 3 = 0 := powerSupported_two_one_eq_zero_of_two_three (Or.inr rfl)
  have hp2 : f 2 = 0 := powerSupported_two_one_eq_zero_of_two_three (Or.inl rfl)
  have hfl : ∀ n m : ℕ, (m : ℝ) ≤ (9 : ℝ) / (n : ℝ) → (9 : ℝ) / (n : ℝ) < (m : ℝ) + 1 →
      ⌊(9 : ℝ) / (n : ℝ)⌋₊ = m := fun n m h1 h2 ↦
    (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩
  have hS : floorSum f 9 = 7 := by
    rw [floorSum_def, show ⌊(9 : ℝ)⌋₊ = 9 by norm_num]
    simp only [show (9 : ℕ) = 8 + 1 from rfl, show (8 : ℕ) = 7 + 1 from rfl,
      show (7 : ℕ) = 6 + 1 from rfl, show (6 : ℕ) = 5 + 1 from rfl,
      show (5 : ℕ) = 4 + 1 from rfl, show (4 : ℕ) = 3 + 1 from rfl,
      show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 _), Finset.Icc_self, Finset.sum_singleton]
    rw [hfl 1 9 (by norm_num) (by norm_num), hfl 2 4 (by norm_num) (by norm_num),
      hfl 3 3 (by norm_num) (by norm_num), hfl 4 2 (by norm_num) (by norm_num),
      hfl 5 1 (by norm_num) (by norm_num), hfl 6 1 (by norm_num) (by norm_num),
      hfl 7 1 (by norm_num) (by norm_num), hfl 8 1 (by norm_num) (by norm_num),
      hfl 9 1 (by norm_num) (by norm_num), hp9, hp4, hp3, hp2, hp1]; norm_num
  have hDagger : floorClosedTruncSum f 9 2 = 2 := by
    rw [floorClosedTruncSum_def, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 1 + 1), Finset.Icc_self, Finset.sum_singleton,
      hfl 1 9 (by norm_num) (by norm_num), hfl 2 4 (by norm_num) (by norm_num), hp9, hp4]
    norm_num
  have hfl_sqrt3 : ⌊((9 : ℝ) / 3) ^ (1 / ((2 : ℕ) : ℝ))⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by positivity)]
    refine ⟨by norm_num; exact Real.one_le_rpow (by norm_num) (by norm_num), ?_⟩
    have hlt : (3 : ℝ) ^ (1 / (2 : ℝ)) < (4 : ℝ) ^ (1 / (2 : ℝ)) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    norm_num at hlt ⊢; linarith [hsqrt4]
  have hceil_sqrt45 : ⌈((9 : ℝ) / 2) ^ (1 / ((2 : ℕ) : ℝ))⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by decide)]
    refine ⟨?_, ?_⟩
    · have hlt : (4 : ℝ) ^ (1 / (2 : ℝ)) < (9 / 2 : ℝ) ^ (1 / (2 : ℝ)) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      norm_num at hlt ⊢; linarith [hsqrt4]
    · have hle : (9 / 2 : ℝ) ^ (1 / (2 : ℝ)) ≤ (9 : ℝ) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      norm_num at hle ⊢; linarith [hsqrt9]
  have hFlat : floorFlatSum 2 (fun _ ↦ (1 : ℂ)) 9 3 2 = 1 := by
    rw [floorFlatSum_def, hfl_sqrt3, hceil_sqrt45, show Finset.Ioo 1 3 = {2} by decide,
      Finset.sum_singleton,
      show ⌊(9 : ℝ) / ((2 : ℕ) : ℝ) ^ 2⌋₊ = 2 by rw [Nat.floor_eq_iff (by norm_num)]; norm_num,
      show ⌊(9 : ℝ) / (((2 : ℕ) : ℝ) ^ 2 + 1)⌋₊ = 1 by
        rw [Nat.floor_eq_iff (by norm_num)]; norm_num]
    norm_num
  have hSharp : floorSharpSum 2 (fun _ ↦ (1 : ℂ)) 9 3 = 5 := by
    rw [floorSharpSum_def, hfl_sqrt3, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton,
      show ⌊(9 : ℝ) / ((1 : ℕ) : ℝ) ^ 2⌋₊ = 9 by rw [Nat.floor_eq_iff (by norm_num)]; norm_num,
      show ⌊(9 : ℝ) / (((1 : ℕ) : ℝ) ^ 2 + 1)⌋₊ = 4 by
        rw [Nat.floor_eq_iff (by norm_num)]; norm_num]
    norm_num
  refine ⟨by norm_num, by norm_num, by linarith, hS, by rw [hDagger, hFlat, hSharp]; norm_num,
    by rw [hS, hDagger, hFlat, hSharp]; norm_num⟩

private lemma mem_filter_natFloor_div_eq_iff {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hm : 1 ≤ m) :
    (n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ⌊x / (n : ℝ)⌋₊ = m) ↔
      n ∈ Finset.Ioc ⌊x / ((m : ℝ) + 1)⌋₊ ⌊x / (m : ℝ)⌋₊ := by
  have hx0 : 0 < x := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  constructor
  · rintro ⟨hn_icc, hfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn_icc).1
    have hlo : (m : ℝ) ≤ x / (n : ℝ) := by rw [← hfl]; exact Nat.floor_le (by positivity)
    have hhi : x / (n : ℝ) < (m : ℝ) + 1 := by
      rw [← hfl]; exact Nat.lt_floor_add_one (x / (n : ℝ))
    rw [Finset.mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)]
    exact ⟨(div_lt_iff₀ hm1_pos).mpr (by have := (div_lt_iff₀ hn_pos).mp hhi; linarith),
      (le_div_iff₀ hm_pos).mpr (by have := (le_div_iff₀ hn_pos).mp hlo; linarith)⟩
  · intro hn_ioc
    rw [Finset.mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)] at hn_ioc
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < (n : ℝ) := (div_pos hx0 hm1_pos).trans hn_ioc.1
      have : 0 < n := Nat.cast_pos.mp this; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    refine ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor
      (hn_ioc.2.trans (div_le_self hx0.le (by exact_mod_cast hm)))⟩, ?_⟩
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨(le_div_iff₀ hn_pos).mpr (by have := (le_div_iff₀ hm_pos).mp hn_ioc.2; linarith),
      (div_lt_iff₀ hn_pos).mpr (by have := (div_lt_iff₀ hm1_pos).mp hn_ioc.1; linarith)⟩

/-- Exact boundary discrepancy for the hyperbola decomposition of $S_f(x)$ when
$1 \le B \le A \le \sqrt{x}$: the sum $S_f^\dagger(x; B) + S_f^\flat(x; A; B) + S_f^\sharp(x; A)$
differs from $S_f(x)$ by at most the single boundary term at $n = \lfloor B \rfloor$. -/
theorem decomp_sub_floorSum_eq {r : ℕ} (hr : 1 ≤ r) (h : ℕ → ℂ) {x A B : ℝ}
    (hx : 1 ≤ x) (hB : 1 ≤ B) (hBA : B ≤ A) (hAx : A ≤ x ^ (1 / 2 : ℝ)) :
    let M : ℕ := max ⌊(x / A) ^ (1 / (r : ℝ))⌋₊ (⌈(x / B) ^ (1 / (r : ℝ))⌉₊ - 1)
    floorClosedTruncSum (powerSupported r h) x B + floorFlatSum r h x A B +
        floorSharpSum r h x A - floorSum (powerSupported r h) x =
      if ∃ d ∈ Finset.Icc 1 M, ⌊x / (⌊B⌋₊ : ℝ)⌋₊ = d ^ r then
        powerSupported r h ⌊x / (⌊B⌋₊ : ℝ)⌋₊
      else 0 := by
  classical
  intro M
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hB_sq : B ^ 2 ≤ x := (pow_le_pow_left₀ hB0.le (hBA.trans hAx) 2).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num)
  have hAx_le : A ≤ x := hAx.trans
    ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_eq (Real.rpow_one x))
  have hBx_le : B ≤ x := hBA.trans hAx_le
  have hflB1 : 1 ≤ ⌊B⌋₊ := by have := Nat.floor_pos.mpr hB; omega
  have hflBx : ⌊B⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hBx_le
  let a : ℕ := ⌊(x / A) ^ (1 / (r : ℝ))⌋₊
  let b : ℕ := ⌈(x / B) ^ (1 / (r : ℝ))⌉₊
  have ha1 : 1 ≤ a := by
    have : 1 ≤ (x / A) ^ (1 / (r : ℝ)) :=
      Real.one_le_rpow ((one_le_div hA0).mpr hAx_le) (by positivity)
    have := Nat.floor_pos.mpr this; omega
  have hab : a ≤ b := by
    have hle : (a : ℝ) ≤ (x / B) ^ (1 / (r : ℝ)) :=
      (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hx0.le hB0 hBA)
          (by positivity))
    exact_mod_cast hle.trans (Nat.le_ceil _)
  have hIcc_union : Finset.Icc 1 a ∪ Finset.Ioo a b = Finset.Icc 1 M := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo, M]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 a) (Finset.Ioo a b) :=
    Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioo] at h2; omega
  have hM_le : ∀ d ∈ Finset.Icc 1 M, (d : ℝ) ^ r ≤ x / B := fun d hd ↦ by
    have hd_rpow : (d : ℝ) ≤ (x / B) ^ (1 / (r : ℝ)) := by
      rcases le_max_iff.mp (Finset.mem_Icc.mp hd).2 with hda | hdb
      · exact (Nat.cast_le.mpr hda).trans ((Nat.floor_le (by positivity)).trans
          (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hx0.le hB0 hBA)
            (by positivity)))
      · exact (Nat.lt_ceil.mp (by omega : d < b)).le
    exact (pow_le_pow_left₀ (Nat.cast_nonneg d) hd_rpow r).trans_eq
      (rpow_one_div_pow (by positivity) hr)
  have hFS_split : floorSum (powerSupported r h) x -
      floorClosedTruncSum (powerSupported r h) x B =
      ∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊x⌋₊, powerSupported r h ⌊x / (n : ℝ)⌋₊ := by
    rw [floorSum_def, floorClosedTruncSum_def]
    have hsplit : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊B⌋₊ ∪ Finset.Ioc ⌊B⌋₊ ⌊x⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊B⌋₊) (Finset.Ioc ⌊B⌋₊ ⌊x⌋₊) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  let F : ℕ → Finset ℕ := fun d ↦ (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ ⌊x / (n : ℝ)⌋₊ = d ^ r
  have hF_eq : ∀ d ∈ Finset.Icc 1 M,
      F d = Finset.Ioc ⌊x / ((d : ℝ) ^ r + 1)⌋₊ ⌊x / (d : ℝ) ^ r⌋₊ := fun d hd ↦ by
    ext n
    have h1 := mem_filter_natFloor_div_eq_iff hx (m := d ^ r) (n := n)
      (Nat.one_le_pow r d (Finset.mem_Icc.mp hd).1)
    simpa [F, Finset.mem_filter, Nat.cast_pow] using h1
  have hF_disj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) F := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne ?_
    exact (Nat.pow_left_strictMono (by omega : r ≠ 0)).injective
      ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  let U : Finset ℕ := (Finset.Icc 1 M).biUnion F
  have hFlatSharp : floorFlatSum r h x A B + floorSharpSum r h x A =
      ∑ n ∈ U, powerSupported r h ⌊x / (n : ℝ)⌋₊ := by
    rw [add_comm, floorSharpSum_def, floorFlatSum_def, ← Finset.sum_union hIcc_disj, hIcc_union,
      Finset.sum_biUnion hF_disj]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hle : ⌊x / ((d : ℝ) ^ r + 1)⌋₊ ≤ ⌊x / (d : ℝ) ^ r⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_left hx0.le
        (pow_pos (by exact_mod_cast hd1) r) (by linarith))
    have hsum_F : ∑ n ∈ F d, powerSupported r h ⌊x / (n : ℝ)⌋₊ = ((F d).card : ℂ) * h d := by
      calc ∑ n ∈ F d, powerSupported r h ⌊x / (n : ℝ)⌋₊
          = ∑ _n ∈ F d, h d := Finset.sum_congr rfl fun n hn ↦ by
              rw [(Finset.mem_filter.mp hn).2, powerSupported_pow hr hd1]
        _ = ((F d).card : ℂ) * h d := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_F, hF_eq d hd, Nat.card_Ioc, Nat.cast_sub hle, mul_comm]
  have hU_sub : U ⊆ Finset.Icc 1 ⌊x⌋₊ := fun n hn ↦ by
    obtain ⟨d, _, hnd⟩ := Finset.mem_biUnion.mp hn; exact (Finset.mem_filter.mp hnd).1
  have hU_split : U = (U ∩ Finset.Icc 1 ⌊B⌋₊) ∪ (U ∩ Finset.Ioc ⌊B⌋₊ ⌊x⌋₊) := by
    ext n; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · intro hn; have hnx := Finset.mem_Icc.mp (hU_sub hn)
      by_cases hle : n ≤ ⌊B⌋₊
      · exact Or.inl ⟨hn, hnx.1, hle⟩
      · exact Or.inr ⟨hn, by omega, hnx.2⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hU_disj : Disjoint (U ∩ Finset.Icc 1 ⌊B⌋₊) (U ∩ Finset.Ioc ⌊B⌋₊ ⌊x⌋₊) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      have a1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp h1).2).2
      have a2 := (Finset.mem_Ioc.mp (Finset.mem_inter.mp h2).2).1; omega
  have hU_hi : ∑ n ∈ U ∩ Finset.Ioc ⌊B⌋₊ ⌊x⌋₊, powerSupported r h ⌊x / (n : ℝ)⌋₊ =
      ∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊x⌋₊, powerSupported r h ⌊x / (n : ℝ)⌋₊ := by
    refine Finset.sum_subset Finset.inter_subset_right fun n hn hnot ↦ ?_
    refine powerSupported_eq_zero_of_not_exists r h fun ⟨d, hd1, hdr⟩ ↦ hnot ?_
    refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨d, ?_, ?_⟩, hn⟩
    · have hn_ioc := Finset.mem_Ioc.mp hn
      have hBn : B < (n : ℝ) :=
        (Nat.lt_floor_add_one B).trans_le (by exact_mod_cast (by omega : ⌊B⌋₊ + 1 ≤ n))
      have hdr_lt : (d : ℝ) ^ r < x / B := by
        have h1 : ((d ^ r : ℕ) : ℝ) ≤ x / (n : ℝ) := by
          rw [hdr]; exact Nat.floor_le (by positivity)
        simpa [Nat.cast_pow] using h1.trans_lt (div_lt_div_of_pos_left hx0 hB0 hBn)
      have hd_lt : (d : ℝ) < (x / B) ^ (1 / (r : ℝ)) := by
        have hlt := Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg d) r) hdr_lt
          (by positivity : 0 < 1 / (r : ℝ))
        rwa [← Real.rpow_natCast (d : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg d),
          mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hlt
      exact Finset.mem_Icc.mpr ⟨hd1, by have := Nat.lt_ceil.mpr hd_lt; omega⟩
    · have hn_ioc := Finset.mem_Ioc.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn_ioc.2⟩, hdr.symm⟩
  have hU_low_sub : U ∩ Finset.Icc 1 ⌊B⌋₊ ⊆ {⌊B⌋₊} := fun n hn ↦ by
    rw [Finset.mem_singleton]
    obtain ⟨hnU, hn_low⟩ := Finset.mem_inter.mp hn
    obtain ⟨d, hdM, hnF⟩ := Finset.mem_biUnion.mp hnU
    have hfl : ⌊x / (n : ℝ)⌋₊ = d ^ r := (Finset.mem_filter.mp hnF).2
    have hn_icc := Finset.mem_Icc.mp hn_low
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_icc.1
    have hn_le_B : (n : ℝ) ≤ B := (Nat.cast_le.mpr hn_icc.2).trans (Nat.floor_le hB0.le)
    have hlt1 : x / (n : ℝ) < x / B + 1 := by
      have h1 : x / (n : ℝ) < ((d ^ r : ℕ) : ℝ) + 1 := by
        rw [← hfl]; exact Nat.lt_floor_add_one (x / (n : ℝ))
      push_cast at h1; linarith [hM_le d hdM]
    have hlt2 : x * (B - (n : ℝ)) < (n : ℝ) * B := by
      have h1 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hn_pos).mp hlt1) hB0
      have h3 : (x / B + 1) * (n : ℝ) * B = x * (n : ℝ) + (n : ℝ) * B := by field_simp [hB0.ne']
      linarith
    have hnB_le_x : (n : ℝ) * B ≤ x :=
      (mul_le_mul_of_nonneg_right hn_le_B hB0.le).trans (by simpa [sq] using hB_sq)
    have hflB_lt : (⌊B⌋₊ : ℝ) < (n : ℝ) + 1 := (Nat.floor_le hB0.le).trans_lt (by nlinarith)
    have : ⌊B⌋₊ < n + 1 := by exact_mod_cast hflB_lt
    omega
  have hdiff : floorClosedTruncSum (powerSupported r h) x B + floorFlatSum r h x A B +
      floorSharpSum r h x A - floorSum (powerSupported r h) x =
      ∑ n ∈ U ∩ Finset.Icc 1 ⌊B⌋₊, powerSupported r h ⌊x / (n : ℝ)⌋₊ := by
    calc floorClosedTruncSum (powerSupported r h) x B + floorFlatSum r h x A B +
            floorSharpSum r h x A - floorSum (powerSupported r h) x
        = (floorFlatSum r h x A B + floorSharpSum r h x A) -
            (floorSum (powerSupported r h) x - floorClosedTruncSum (powerSupported r h) x B) := by
          ring
      _ = (∑ n ∈ U, powerSupported r h ⌊x / (n : ℝ)⌋₊) -
            ∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊x⌋₊, powerSupported r h ⌊x / (n : ℝ)⌋₊ := by
          rw [hFlatSharp, hFS_split]
      _ = ∑ n ∈ U ∩ Finset.Icc 1 ⌊B⌋₊, powerSupported r h ⌊x / (n : ℝ)⌋₊ := by
          conv_lhs => rw [hU_split]
          rw [Finset.sum_union hU_disj, hU_hi, add_sub_cancel_right]
  rw [hdiff]
  have hmem_iff : ⌊B⌋₊ ∈ U ∩ Finset.Icc 1 ⌊B⌋₊ ↔
      ∃ d ∈ Finset.Icc 1 M, ⌊x / (⌊B⌋₊ : ℝ)⌋₊ = d ^ r := by
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, U, F]
    exact ⟨fun ⟨⟨d, hdM, _, hfl⟩, _⟩ ↦ ⟨d, hdM, hfl⟩,
      fun ⟨d, hdM, hfl⟩ ↦ ⟨⟨d, hdM, ⟨hflB1, hflBx⟩, hfl⟩, hflB1, le_rfl⟩⟩
  split_ifs with hex
  · rw [Finset.Subset.antisymm hU_low_sub (Finset.singleton_subset_iff.mpr (hmem_iff.mpr hex)),
      Finset.sum_singleton]
  · rw [Finset.eq_empty_iff_forall_notMem.mpr fun n hn ↦
      hex (hmem_iff.mp ((Finset.mem_singleton.mp (hU_low_sub hn)) ▸ hn)), Finset.sum_empty]

/-- Quantitative repaired hyperbola decomposition: for $1 \le B \le A \le \sqrt{x}$, the
discrepancy between $S_f(x)$ and $S_f^\dagger(x; B) + S_f^\flat(x; A; B) + S_f^\sharp(x; A)$ has
norm at most $C (x / B)^{\alpha / r}$. -/
theorem norm_floorSum_sub_decomp_le {r : ℕ} (hr : 1 ≤ r) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α)
    {x A B : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B) (hBA : B ≤ A) (hAx : A ≤ x ^ (1 / 2 : ℝ)) :
    ‖floorSum (powerSupported r h) x -
        (floorClosedTruncSum (powerSupported r h) x B + floorFlatSum r h x A B +
          floorSharpSum r h x A)‖ ≤
      C * (x / B) ^ (α / (r : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  rw [norm_sub_rev, decomp_sub_floorSum_eq hr h hx hB hBA hAx]
  split_ifs with hex
  · obtain ⟨d, hdM, hfl⟩ := hex
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdM).1
    have hd_rpow : (d : ℝ) ≤ (x / B) ^ (1 / (r : ℝ)) := by
      rcases le_max_iff.mp (Finset.mem_Icc.mp hdM).2 with hda | hdb
      · exact (Nat.cast_le.mpr hda).trans ((Nat.floor_le (by positivity)).trans
          (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hx0.le hB0 hBA)
            (by positivity)))
      · have hAx_le : A ≤ x := hAx.trans
          ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_eq (Real.rpow_one x))
        have h1 : 1 ≤ (x / B) ^ (1 / (r : ℝ)) :=
          Real.one_le_rpow ((one_le_div hB0).mpr (hBA.trans hAx_le)) (by positivity)
        have hceil_pos : 1 ≤ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊ := by
          exact_mod_cast h1.trans (Nat.le_ceil _)
        exact (Nat.lt_ceil.mp (by omega)).le
    rw [hfl, powerSupported_pow hr hd1]
    calc ‖h d‖ ≤ C * (d : ℝ) ^ α := hh d hd1
      _ ≤ C * ((x / B) ^ (1 / (r : ℝ))) ^ α := by gcongr
      _ = C * (x / B) ^ (α / (r : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  · rw [norm_zero]; exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)

end HyperbolaDecomposition

section Section31Estimates

/-- Upper bound for the middle-range power-supported sum `floorFlatSum` in terms of the tail
$(A^2 / x)(x / A)^{(1 + \alpha) / r}$ and the middle-range sawtooth sums `sawtoothFlat`. -/
theorem norm_floorFlatSum_le {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα : α < 2 * (r : ℝ) - 1) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
        ∀ (x A B : ℝ), 1 ≤ x → 1 ≤ B → B ≤ A → A ≤ x →
          ‖floorFlatSum r h x A B‖ ≤
            K * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) +
              |sawtoothFlat r α 0 x A B| + |sawtoothFlat r α 1 x A B|) := by
  let p : ℝ := 2 * (r : ℝ) - α
  have hp : 1 < p := by dsimp [p]; linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let M_p : ℝ := max 1 (2 ^ (p - 1) / (p - 1))
  have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(C + 1) * M_p, by positivity, fun h hh x A B hx hB hBA hAx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  let Y : ℝ := (x / A) ^ (1 / (r : ℝ))
  let Z : ℝ := (x / B) ^ (1 / (r : ℝ))
  have hY1 : 1 ≤ Y := Real.one_le_rpow ((one_le_div hA0).mpr hAx) (by positivity)
  have hflY1 : 1 ≤ ⌊Y⌋₊ := by have := Nat.floor_pos.mpr hY1; omega
  have hstep1 : ‖floorFlatSum r h x A B‖ ≤
      C * ∑ d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊,
        (d : ℝ) ^ α * ((⌊x / (d : ℝ) ^ r⌋₊ : ℝ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℝ)) := by
    rw [floorFlatSum_def, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    have hd1 : 1 ≤ d := by have := (Finset.mem_Ioo.mp hd).1; omega
    have hfl_le : ⌊x / ((d : ℝ) ^ r + 1)⌋₊ ≤ ⌊x / (d : ℝ) ^ r⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_left hx0.le
        (pow_pos (by exact_mod_cast hd1) r) (by linarith))
    have hdiff_nn : 0 ≤ (⌊x / (d : ℝ) ^ r⌋₊ : ℝ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr hfl_le)
    rw [norm_mul, show ((⌊x / (d : ℝ) ^ r⌋₊ : ℂ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℂ)) =
        (((⌊x / (d : ℝ) ^ r⌋₊ : ℝ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hdiff_nn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh d hd1) hdiff_nn
  have hsplit : ∑ d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊,
        (d : ℝ) ^ α * ((⌊x / (d : ℝ) ^ r⌋₊ : ℝ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℝ)) =
      x * (∑ d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊, (d : ℝ) ^ α / ((d : ℝ) ^ r * ((d : ℝ) ^ r + 1))) +
        sawtoothFlat r α 1 x A B - sawtoothFlat r α 0 x A B := by
    rw [sawtoothFlat_def, sawtoothFlat_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := by have := (Finset.mem_Ioo.mp hd).1; omega
    rw [floor_sub_floor_eq_real hd1 hx0.le, add_zero]; ring
  have htail : x * (∑ d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊,
        (d : ℝ) ^ α / ((d : ℝ) ^ r * ((d : ℝ) ^ r + 1))) ≤
      (2 ^ (p - 1) / (p - 1)) * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ))) := by
    have hsum_le : ∑ d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊,
          (d : ℝ) ^ α / ((d : ℝ) ^ r * ((d : ℝ) ^ r + 1)) ≤
        ∑ d ∈ Finset.Ioc ⌊Y⌋₊ ⌈Z⌉₊, (d : ℝ) ^ (-p) := by
      refine (Finset.sum_le_sum fun d hd ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp hd).1, (Finset.mem_Ioo.mp hd).2.le⟩)
          (fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioo.mp hd).1; omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      calc (d : ℝ) ^ α / ((d : ℝ) ^ r * ((d : ℝ) ^ r + 1))
          ≤ (d : ℝ) ^ α / ((d : ℝ) ^ r * (d : ℝ) ^ r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; linarith)
        _ = (d : ℝ) ^ (-p) := by
            rw [← Real.rpow_natCast (d : ℝ) r, ← Real.rpow_add hd_pos, ← Real.rpow_sub hd_pos]
            congr 1; dsimp [p]; ring
    calc x * (∑ d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊, (d : ℝ) ^ α / ((d : ℝ) ^ r * ((d : ℝ) ^ r + 1)))
        ≤ x * ((⌊Y⌋₊ : ℝ) ^ (1 - p) / (p - 1)) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (sum_Ioc_rpow_neg_le hp hflY1 ⌈Z⌉₊)) hx0.le
      _ ≤ x * ((2 ^ (p - 1) / (p - 1)) * Y ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left (floor_rpow_sub_le hp hY1) hx0.le
      _ = (2 ^ (p - 1) / (p - 1)) * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ))) := by
          rw [mul_left_comm, rpow_one_sub_two_mul_r hr hx (hB.trans hBA)]
  have htail_nn : 0 ≤ (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) := by positivity
  have hcomb : ∑ d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊,
        (d : ℝ) ^ α * ((⌊x / (d : ℝ) ^ r⌋₊ : ℝ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℝ)) ≤
      M_p * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) +
        |sawtoothFlat r α 0 x A B| + |sawtoothFlat r α 1 x A B|) := by
    rw [hsplit]
    have h1 : sawtoothFlat r α 1 x A B - sawtoothFlat r α 0 x A B ≤
        |sawtoothFlat r α 0 x A B| + |sawtoothFlat r α 1 x A B| := by
      linarith [le_abs_self (sawtoothFlat r α 1 x A B), neg_le_abs (sawtoothFlat r α 0 x A B)]
    nlinarith [htail, h1, le_max_left 1 (2 ^ (p - 1) / (p - 1)),
      le_max_right 1 (2 ^ (p - 1) / (p - 1)), abs_nonneg (sawtoothFlat r α 0 x A B),
      abs_nonneg (sawtoothFlat r α 1 x A B)]
  have hRHS_nn : 0 ≤ M_p * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) +
      |sawtoothFlat r α 0 x A B| + |sawtoothFlat r α 1 x A B|) := by positivity
  calc ‖floorFlatSum r h x A B‖
      ≤ C * (M_p * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) +
          |sawtoothFlat r α 0 x A B| + |sawtoothFlat r α 1 x A B|)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hcomb hC)
    _ ≤ (C + 1) * (M_p * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) +
          |sawtoothFlat r α 0 x A B| + |sawtoothFlat r α 1 x A B|)) :=
        mul_le_mul_of_nonneg_right (by linarith) hRHS_nn
    _ = _ := by ring

/-- Upper bound for `floorSharpSum r h x A - floorMainConst (powerSupported r h) * x` in terms
of the tail $(A^2 / x)(x / A)^{(1 + \alpha) / r}$ and the small-$d$ sawtooth sums
`sawtoothSharp`. -/
theorem norm_floorSharpSum_sub_main_le {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα : α < 2 * (r : ℝ) - 1) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
        ∀ (x A : ℝ), 1 ≤ x → 1 ≤ A → A ≤ x →
          ‖floorSharpSum r h x A - floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
            K * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) +
              ‖sawtoothSharp r h 0 x A‖ + ‖sawtoothSharp r h 1 x A‖) := by
  let p : ℝ := 2 * (r : ℝ) - α
  have hp : 1 < p := by dsimp [p]; linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let K : ℝ := max 1 (C * (2 ^ (p - 1) / (p - 1)))
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun h hh x A hx hA hAx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  let Y : ℝ := (x / A) ^ (1 / (r : ℝ))
  have hY1 : 1 ≤ Y := Real.one_le_rpow ((one_le_div hA0).mpr hAx) (by positivity)
  have hflY1 : 1 ≤ ⌊Y⌋₊ := by have := Nat.floor_pos.mpr hY1; omega
  let g : ℕ → ℂ := fun d ↦
    h (d + 1) / ((((d + 1 : ℕ) ^ r : ℕ) : ℂ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℂ)))
  have hg_bd : ∀ d : ℕ, ‖g d‖ ≤ C * ((d + 1 : ℕ) : ℝ) ^ (-p) := norm_powerMainTerm_le hC h hh
  have hg_sum : Summable g := ((summable_shift_rpow_neg hp 0).mul_left C).of_norm_bounded hg_bd
  have hmain_split : floorMainConst (powerSupported r h) =
      (∑ d ∈ Finset.range ⌊Y⌋₊, g d) + ∑' k : ℕ, g (k + ⌊Y⌋₊) := by
    rw [floorMainConst_powerSupported hr h]; exact (hg_sum.sum_add_tsum_nat_add ⌊Y⌋₊).symm
  have hsharp_split : floorSharpSum r h x A =
      (∑ d ∈ Finset.range ⌊Y⌋₊, g d) * (x : ℂ) +
        sawtoothSharp r h 1 x A - sawtoothSharp r h 0 x A := by
    rw [floorSharpSum_def, sawtoothSharp_def, sawtoothSharp_def]
    have hreidx : ∑ d ∈ Finset.range ⌊Y⌋₊, g d =
        ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, h d / ((((d ^ r : ℕ) : ℂ) * (((d ^ r + 1 : ℕ) : ℂ)))) := by
      have himg : Finset.Icc 1 ⌊Y⌋₊ = (Finset.range ⌊Y⌋₊).image (· + 1) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
      rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    rw [hreidx, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [floor_sub_floor_eq_complex (Finset.mem_Icc.mp hd).1 hx0.le, add_zero]; ring
  have htail_norm : ‖-(∑' k : ℕ, g (k + ⌊Y⌋₊)) * (x : ℂ)‖ ≤
      C * (2 ^ (p - 1) / (p - 1)) * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ))) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hg_shift : Summable fun k : ℕ ↦ ‖g (k + ⌊Y⌋₊)‖ :=
      (hg_sum.comp_injective (fun a b (h : a + ⌊Y⌋₊ = b + ⌊Y⌋₊) ↦ by omega)).norm
    have htsum_bd : ∑' k : ℕ, ‖g (k + ⌊Y⌋₊)‖ ≤ C * ((2 ^ (p - 1) / (p - 1)) * Y ^ (1 - p)) := by
      have h1 := hg_shift.tsum_le_tsum (fun k ↦ hg_bd (k + ⌊Y⌋₊))
        ((summable_shift_rpow_neg hp ⌊Y⌋₊).mul_left C)
      rw [tsum_mul_left] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((tsum_shift_rpow_neg_le hp hflY1).trans (floor_rpow_sub_le hp hY1)) hC)
    calc ‖∑' k : ℕ, g (k + ⌊Y⌋₊)‖ * x
        ≤ (∑' k : ℕ, ‖g (k + ⌊Y⌋₊)‖) * x :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hg_shift) hx0.le
      _ ≤ (C * ((2 ^ (p - 1) / (p - 1)) * Y ^ (1 - p))) * x :=
          mul_le_mul_of_nonneg_right htsum_bd hx0.le
      _ = C * (2 ^ (p - 1) / (p - 1)) * (x * Y ^ (1 - p)) := by ring
      _ = C * (2 ^ (p - 1) / (p - 1)) * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ))) := by
          rw [rpow_one_sub_two_mul_r hr hx hA]
  have htri : ‖floorSharpSum r h x A - floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
      ‖-(∑' k : ℕ, g (k + ⌊Y⌋₊)) * (x : ℂ)‖ +
        ‖sawtoothSharp r h 0 x A‖ + ‖sawtoothSharp r h 1 x A‖ := by
    rw [show floorSharpSum r h x A - floorMainConst (powerSupported r h) * (x : ℂ) =
      -(∑' k : ℕ, g (k + ⌊Y⌋₊)) * (x : ℂ) + sawtoothSharp r h 1 x A - sawtoothSharp r h 0 x A by
      rw [hsharp_split, hmain_split]; ring]
    linarith [norm_sub_le (-(∑' k : ℕ, g (k + ⌊Y⌋₊)) * (x : ℂ) + sawtoothSharp r h 1 x A)
      (sawtoothSharp r h 0 x A),
      norm_add_le (-(∑' k : ℕ, g (k + ⌊Y⌋₊)) * (x : ℂ)) (sawtoothSharp r h 1 x A)]
  have htail_nn : 0 ≤ (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) := by positivity
  nlinarith [htri, htail_norm, le_max_left 1 (C * (2 ^ (p - 1) / (p - 1))),
    le_max_right 1 (C * (2 ^ (p - 1) / (p - 1))),
    norm_nonneg (sawtoothSharp r h 0 x A), norm_nonneg (sawtoothSharp r h 1 x A)]

/-- Trivial bound on the middle-range sawtooth sum `sawtoothFlat`. -/
theorem abs_sawtoothFlat_le {r : ℕ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 ≤ α) (δ : ℝ)
    {x A B : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B) (hBA : B ≤ A) (hAx : A ≤ x) :
    |sawtoothFlat r α δ x A B| ≤ (1 / 2) * (x / B) ^ ((1 + α) / (r : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  let Y : ℝ := (x / A) ^ (1 / (r : ℝ))
  let Z : ℝ := (x / B) ^ (1 / (r : ℝ))
  have hY1 : 1 ≤ Y := Real.one_le_rpow ((one_le_div hA0).mpr hAx) (by positivity)
  have hZ1 : 1 ≤ Z := Real.one_le_rpow ((one_le_div hB0).mpr (hBA.trans hAx)) (by positivity)
  have hflY1 : 1 ≤ ⌊Y⌋₊ := by have := Nat.floor_pos.mpr hY1; omega
  have hceilZ1 : 1 ≤ ⌈Z⌉₊ := by exact_mod_cast hZ1.trans (Nat.le_ceil Z)
  have hcard_le : ((Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊).card : ℝ) ≤ Z := by
    have hsub : Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊ ⊆ Finset.Ico 1 ⌈Z⌉₊ := fun d hd ↦
      Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ioo.mp hd).1; omega, (Finset.mem_Ioo.mp hd).2⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq (Nat.card_Ico 1 ⌈Z⌉₊))).trans
      (Nat.lt_ceil.mp (by omega : ⌈Z⌉₊ - 1 < ⌈Z⌉₊)).le
  rw [sawtoothFlat_def]
  calc |∑ d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊,
          (d : ℝ) ^ α * Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))|
      ≤ ∑ d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊,
          |(d : ℝ) ^ α * Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊, ((1 / 2) * Z ^ α) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) α)]
        have h1 : (d : ℝ) ^ α ≤ Z ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg d) (Nat.lt_ceil.mp (Finset.mem_Ioo.mp hd).2).le hα
        have h2 := Asymptotics.abs_periodicBernoulli_one_le (x / ((d : ℝ) ^ r + δ))
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg d) α,
          Real.rpow_nonneg (by positivity : 0 ≤ Z) α]
    _ = ((Finset.Ioo ⌊Y⌋₊ ⌈Z⌉₊).card : ℝ) * ((1 / 2) * Z ^ α) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z * ((1 / 2) * Z ^ α) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (1 / 2) * (x / B) ^ ((1 + α) / (r : ℝ)) := by
        have hZ_pow : Z * Z ^ α = (x / B) ^ ((1 + α) / (r : ℝ)) := by
          dsimp [Z]; rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
          congr 1; ring
        rw [← hZ_pow]; ring

/-- Trivial bound on the small-$d$ sawtooth sum `sawtoothSharp`. -/
theorem norm_sawtoothSharp_le {r : ℕ} (hr : 1 ≤ r) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) (δ : ℝ)
    {x A : ℝ} (hx : 1 ≤ x) (hA : 1 ≤ A) (hAx : A ≤ x) :
    ‖sawtoothSharp r h δ x A‖ ≤ (C / 2) * (x / A) ^ ((1 + α) / (r : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  let Y : ℝ := (x / A) ^ (1 / (r : ℝ))
  have hY1 : 1 ≤ Y := Real.one_le_rpow ((one_le_div hA0).mpr hAx) (by positivity)
  rw [sawtoothSharp_def]
  calc ‖∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
          h d * (Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ)) : ℂ)‖
      ≤ ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
          ‖h d * (Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ)) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊Y⌋₊, ((C / 2) * Y ^ α) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hdY : (d : ℝ) ≤ Y :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by positivity))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖h d‖ ≤ C * Y ^ α := (hh d (Finset.mem_Icc.mp hd).1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg d) hdY hα) hC)
        have h2 := Asymptotics.abs_periodicBernoulli_one_le (x / ((d : ℝ) ^ r + δ))
        nlinarith [norm_nonneg (h d), Real.rpow_nonneg (by positivity : 0 ≤ Y) α]
    _ = ((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) * ((C / 2) * Y ^ α) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Y * ((C / 2) * Y ^ α) := by
        have hcard : ((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) ≤ Y := by
          rw [Nat.card_Icc, show ⌊Y⌋₊ + 1 - 1 = ⌊Y⌋₊ by omega]; exact Nat.floor_le (by positivity)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (C / 2) * (x / A) ^ ((1 + α) / (r : ℝ)) := by
        have hY_pow : Y * Y ^ α = (x / A) ^ ((1 + α) / (r : ℝ)) := by
          dsimp [Y]; rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
          congr 1; ring
        rw [← hY_pow]; ring

/-- Trivial bound on the combined sawtooth error `sawtoothErr`. -/
theorem sawtoothErr_trivial_le {r : ℕ} (hr : 1 ≤ r) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α)
    {x A B : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B) (hBA : B ≤ A) (hAx : A ≤ x) :
    sawtoothErr r h α x A B ≤ (1 + C) * (x / B) ^ ((1 + α) / (r : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  rw [sawtoothErr_def]
  have hmono : (x / A) ^ ((1 + α) / (r : ℝ)) ≤ (x / B) ^ ((1 + α) / (r : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hx0.le hB0 hBA) (by positivity)
  have hf0 := abs_sawtoothFlat_le hr hα 0 hx hB hBA hAx
  have hf1 := abs_sawtoothFlat_le hr hα 1 hx hB hBA hAx
  have hs0 := (norm_sawtoothSharp_le hr hα hC h hh 0 hx (hB.trans hBA) hAx).trans
    (mul_le_mul_of_nonneg_left hmono (by positivity))
  have hs1 := (norm_sawtoothSharp_le hr hα hC h hh 1 hx (hB.trans hBA) hAx).trans
    (mul_le_mul_of_nonneg_left hmono (by positivity))
  linarith

/-- Combined four-term asymptotic error estimate for $S_f(x) - C_f x$ in the admissible parameter
range $1 \le l \le r$, $0 \le \alpha < (r + 1 - l) / (2l - 1)$,
$1 \le B \le A \le \sqrt{x}$, and $B \le C_r x^{(r + 1 - l) / (2r + 1 - l)}$. -/
theorem norm_floorSum_sub_main_four_terms {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_r : ℝ, 0 < C_r ∧ C_r ≤ 1 ∧
      ∀ (l : ℕ), 1 ≤ l → l ≤ r →
        ∀ (α C : ℝ), 0 ≤ α →
          α < ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ) → 0 ≤ C →
            ∃ K : ℝ, 0 < K ∧
              ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
                ∀ (x A B : ℝ), 1 ≤ x → 1 ≤ B → B ≤ A → A ≤ x ^ (1 / 2 : ℝ) →
                  B ≤ C_r * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) →
                  ‖floorSum (powerSupported r h) x -
                      floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
                    K * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) +
                      (x / B) ^ (α / (r : ℝ)) *
                        x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) *
                        B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) +
                      sawtoothErr r h α x A B) := by
  obtain ⟨C₀, hC₀_pos, hsp⟩ := norm_floorClosedTruncSum_le_of_spacing hr
  refine ⟨min 1 C₀, lt_min zero_lt_one hC₀_pos, min_le_left _ _,
    fun l hl1 hlr α C hα0 hα_lt hC ↦ ?_⟩
  have hα_lt_2r : α < 2 * (r : ℝ) - 1 := by
    have hden1 : (1 : ℝ) ≤ ((2 * l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * l - 1)
    have hcast : ((r + 1 - l : ℕ) : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact hα_lt.trans_le ((div_le_self (by positivity) hden1).trans hcast)
  obtain ⟨K_sp, hKsp_pos, hbd_sp⟩ := hsp l hl1 hlr α C hα0 hC hα_lt.ne
  obtain ⟨K_fl, hKfl_pos, hbd_fl⟩ := norm_floorFlatSum_le hr hα_lt_2r hC
  obtain ⟨K_sh, hKsh_pos, hbd_sh⟩ := norm_floorSharpSum_sub_main_le hr hα_lt_2r hC
  refine ⟨C + 2 * K_sp + K_fl + K_sh, by linarith, fun h hh x A B hx hB hBA hAx hBC ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have hAx_le : A ≤ x := hAx.trans
    ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_eq (Real.rpow_one x))
  have hBC₀ : B ≤ C₀ * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) :=
    hBC.trans (mul_le_mul_of_nonneg_right (min_le_right 1 C₀) (by positivity))
  have hdecomp := norm_floorSum_sub_decomp_le hr hα0 hC h hh hx hB hBA hAx
  have hsp_bd := hbd_sp h hh x B hx hB0.le hBC₀
  have hfl_bd := hbd_fl h hh x A B hx hB hBA hAx_le
  have hsh_bd := hbd_sh h hh x A hx (hB.trans hBA) hAx_le
  let T_sp : ℝ := (x / B) ^ (α / (r : ℝ)) *
    x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) *
    B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ))
  have hTsp_nn : 0 ≤ T_sp := by positivity
  have hdecomp_le : C * (x / B) ^ (α / (r : ℝ)) ≤ C * T_sp := by
    have hx_ge1 : 1 ≤ x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) :=
      Real.one_le_rpow hx (by positivity)
    have hB_ge1 : 1 ≤ B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) :=
      Real.one_le_rpow hB (by positivity)
    exact mul_le_mul_of_nonneg_left
      (by dsimp [T_sp]; calc (x / B) ^ (α / (r : ℝ))
          = (x / B) ^ (α / (r : ℝ)) * 1 * 1 := by ring
        _ ≤ _ := by gcongr) hC
  have hsp_simp : K_sp * x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) *
        (B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) + 1) ≤
      (2 * K_sp) * T_sp := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hγ_pos : 0 < ((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ) := by
      rw [sub_pos, Nat.cast_mul, mul_comm (r : ℝ), ← div_div]
      exact div_lt_div_of_pos_right hα_lt hr_pos
    have hBγ : 1 ≤ B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) :=
      Real.one_le_rpow hB hγ_pos.le
    have hprod_eq : x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) *
          B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) = T_sp := by
      dsimp [T_sp]
      rw [Real.rpow_add hx0, Real.rpow_sub hB0, Real.div_rpow hx0.le hB0.le]; ring
    calc K_sp * x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) *
            (B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) + 1)
        ≤ K_sp * x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) *
            (2 * B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ))) := by
          gcongr; linarith
      _ = (2 * K_sp) * T_sp := by rw [← hprod_eq]; ring
  have htri := norm_sub_four_le (floorSum (powerSupported r h) x)
    (floorClosedTruncSum (powerSupported r h) x B) (floorFlatSum r h x A B)
    (floorSharpSum r h x A) (floorMainConst (powerSupported r h) * (x : ℂ))
  have hfl_le' : ‖floorFlatSum r h x A B‖ ≤
      K_fl * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) + sawtoothErr r h α x A B) :=
    hfl_bd.trans (mul_le_mul_of_nonneg_left (by
      rw [sawtoothErr_def]
      linarith [norm_nonneg (sawtoothSharp r h 0 x A), norm_nonneg (sawtoothSharp r h 1 x A)])
      hKfl_pos.le)
  have hsh_le' : ‖floorSharpSum r h x A - floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
      K_sh * ((A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) + sawtoothErr r h α x A B) :=
    hsh_bd.trans (mul_le_mul_of_nonneg_left (by
      rw [sawtoothErr_def]
      linarith [abs_nonneg (sawtoothFlat r α 0 x A B), abs_nonneg (sawtoothFlat r α 1 x A B)])
      hKsh_pos.le)
  have htail_nn : 0 ≤ (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) := by positivity
  have hsaw_nn : 0 ≤ sawtoothErr r h α x A B := sawtoothErr_nonneg r h α x A B
  nlinarith [htri, hdecomp, hdecomp_le, hsp_bd, hsp_simp, hfl_le', hsh_le']

end Section31Estimates

section TheoremGeneralWuZhai

private lemma norm_floorMainConst_powerSupported_le {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα : α < 2 * (r : ℝ) - 1) (hC : 0 ≤ C)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) :
    ‖floorMainConst (powerSupported r h)‖ ≤ C * (1 + 1 / (2 * (r : ℝ) - α - 1)) := by
  let p : ℝ := 2 * (r : ℝ) - α
  have hp : 1 < p := by dsimp [p]; linarith
  let g : ℕ → ℂ := fun d ↦
    h (d + 1) / ((((d + 1 : ℕ) ^ r : ℕ) : ℂ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℂ)))
  have hg_bd : ∀ d : ℕ, ‖g d‖ ≤ C * ((d + 1 : ℕ) : ℝ) ^ (-p) := norm_powerMainTerm_le hC h hh
  have hg_sum : Summable g := ((summable_shift_rpow_neg hp 0).mul_left C).of_norm_bounded hg_bd
  rw [floorMainConst_powerSupported hr h]
  have h1 : ‖∑' d : ℕ, g d‖ ≤ ∑' d : ℕ, C * ((d + 1 : ℕ) : ℝ) ^ (-p) :=
    (norm_tsum_le_tsum_norm hg_sum.norm).trans
      (hg_sum.norm.tsum_le_tsum hg_bd ((summable_shift_rpow_neg hp 0).mul_left C))
  have hsplit : ∑' d : ℕ, ((d + 1 : ℕ) : ℝ) ^ (-p) =
      1 + ∑' k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ (-p) := by
    have h := ((summable_shift_rpow_neg hp 0).sum_add_tsum_nat_add 1).symm
    simpa only [add_zero, Finset.sum_range_one, zero_add, Nat.cast_one, Real.one_rpow] using h
  rw [tsum_mul_left, hsplit] at h1
  have htail := tsum_shift_rpow_neg_le hp (M := 1) le_rfl
  simp only [Nat.cast_one, Real.one_rpow] at htail
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC)

private lemma norm_floorSum_sub_main_bounded_le {r : ℕ} (hr : 1 ≤ r) {α C x₀ : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * (r : ℝ) - 1) (hC : 0 ≤ C) (hx₀ : 1 ≤ x₀)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α)
    {x : ℝ} (hx1 : 1 ≤ x) (hxx₀ : x ≤ x₀) :
    ‖floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
      C * (x₀ * x₀ ^ (α / (r : ℝ)) + (1 + 1 / (2 * (r : ℝ) - α - 1)) * x₀) := by
  have hx0 : 0 < x := by linarith
  have hx₀0 : 0 < x₀ := by linarith
  have hp1 : 0 < 2 * (r : ℝ) - α - 1 := by linarith
  have hS : ‖floorSum (powerSupported r h) x‖ ≤ C * (x₀ * x₀ ^ (α / (r : ℝ))) := by
    rw [floorSum_def]
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, powerSupported r h ⌊x / (n : ℝ)⌋₊‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖powerSupported r h ⌊x / (n : ℝ)⌋₊‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (C * x₀ ^ (α / (r : ℝ))) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hfl_le : (⌊x / (n : ℝ)⌋₊ : ℝ) ≤ x₀ :=
            (Nat.floor_le (by positivity)).trans ((div_le_self hx0.le hn1).trans hxx₀)
          exact (norm_powerSupported_le hr h hh _).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le (by positivity)) hC)
      _ = ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) * (C * x₀ ^ (α / (r : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x₀ * (C * x₀ ^ (α / (r : ℝ))) := by
          have hcard : ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) ≤ x₀ := by
            rw [Nat.card_Icc, show ⌊x⌋₊ + 1 - 1 = ⌊x⌋₊ by omega]
            exact (Nat.floor_le hx0.le).trans hxx₀
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C * (x₀ * x₀ ^ (α / (r : ℝ))) := by ring
  have hM : ‖floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
      C * ((1 + 1 / (2 * (r : ℝ) - α - 1)) * x₀) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    calc ‖floorMainConst (powerSupported r h)‖ * x
        ≤ (C * (1 + 1 / (2 * (r : ℝ) - α - 1))) * x₀ :=
          mul_le_mul (norm_floorMainConst_powerSupported_le hr hα hC h hh) hxx₀ hx0.le
            (by positivity)
      _ = C * ((1 + 1 / (2 * (r : ℝ) - α - 1)) * x₀) := by ring
  linarith [norm_sub_le (floorSum (powerSupported r h) x)
    (floorMainConst (powerSupported r h) * (x : ℂ))]

/-- Quantitative form of the general Wu--Zhai bound for power-supported floor sums: for every
$r \ge 1$ and $0 \le \alpha < (r + 2 - \eta(r)) / (2r - 2 + 2\eta(r))$, if
$\|h(d)\| \le C d^\alpha$ for all $d \ge 1$, then
$\|S_f(x) - C_f x\| \le K x^{2(1 + \alpha) / (3r + \eta(r))}$ uniformly for all $x \ge 1$. -/
theorem general_wu_zhai_quantitative {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα0 : 0 ≤ α)
    (hα : α < ((r : ℝ) + 2 - eta r) / (2 * (r : ℝ) - 2 + 2 * eta r))
    (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
        ∀ x : ℝ, 1 ≤ x →
          ‖floorSum (powerSupported r h) x -
              floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
            K * x ^ (2 * (1 + α) / (3 * (r : ℝ) + eta r)) := by
  let l : ℕ := (r + if r % 2 = 1 then 1 else 0) / 2
  have hl1 : 1 ≤ l := by dsimp [l]; split_ifs <;> omega
  have hlr : l ≤ r := by dsimp [l]; split_ifs <;> omega
  have h2l_le : 2 * l ≤ r + 1 := by dsimp [l]; split_ifs <;> omega
  have h2l_real : 2 * (l : ℝ) = (r : ℝ) + eta r := by
    rw [eta_def]; dsimp [l]; split_ifs with hmod
    · exact_mod_cast (by omega : 2 * ((r + 1) / 2) = r + 1)
    · exact_mod_cast (by omega : 2 * ((r + 0) / 2) = r + 0)
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have heta : 0 ≤ eta r := by rw [eta_def]; split_ifs <;> norm_num
  have hα_range : α < ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ) := by
    have heq : ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ) =
        ((r : ℝ) + 2 - eta r) / (2 * (r : ℝ) - 2 + 2 * eta r) := by
      have h1 : ((r + 1 - l : ℕ) : ℝ) = (r : ℝ) + 1 - (l : ℝ) := by
        rw [Nat.cast_sub (by omega : l ≤ r + 1)]; push_cast; ring
      have h2 : ((2 * l - 1 : ℕ) : ℝ) = 2 * (l : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * l)]; push_cast; ring
      rw [h1, h2, div_eq_div_iff (by linarith) (by linarith)]; nlinarith
    rwa [heq]
  have hθ_eq : (1 + α) / ((r + l : ℕ) : ℝ) = 2 * (1 + α) / (3 * (r : ℝ) + eta r) := by
    rw [div_eq_div_iff (by positivity) (by linarith)]; push_cast; nlinarith
  have hα_lt_2r : α < 2 * (r : ℝ) - 1 := by
    have hden1 : (1 : ℝ) ≤ ((2 * l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * l - 1)
    have hcast : ((r + 1 - l : ℕ) : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact hα_range.trans_le ((div_le_self (by positivity) hden1).trans hcast)
  obtain ⟨C_r, hCr_pos, hCr_le1, hfour⟩ := norm_floorSum_sub_main_four_terms hr
  obtain ⟨K₀, hK₀_pos, hbd₀⟩ := hfour l hl1 hlr α C hα0 hα_range hC
  let x₀ : ℝ := (1 / C_r) ^ (((r + l : ℕ) : ℝ) / (l : ℝ))
  have hx₀_ge1 : 1 ≤ x₀ := Real.one_le_rpow ((one_le_div hCr_pos).mpr hCr_le1) (by positivity)
  have hx₀_pos : 0 < x₀ := by linarith
  have hp1 : 0 < 2 * (r : ℝ) - α - 1 := by linarith
  let K_hi : ℝ := K₀ * ((2 + C) * (1 / C_r) ^ ((1 + α) / (r : ℝ)) +
    (1 / C_r) ^ (α / (r : ℝ)) * C_r ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)))
  let K_lo : ℝ := C * (x₀ * x₀ ^ (α / (r : ℝ)) + (1 + 1 / (2 * (r : ℝ) - α - 1)) * x₀)
  refine ⟨max K_hi (K_lo + 1), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun h hh x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  rw [← hθ_eq]
  by_cases hxx₀ : x₀ ≤ x
  · let A : ℝ := C_r * x ^ ((l : ℝ) / ((r + l : ℕ) : ℝ))
    have hrl_pos : (0 : ℝ) < ((r + l : ℕ) : ℝ) := by positivity
    have hA_ge1 : 1 ≤ A := by
      have h1 : 1 / C_r ≤ x ^ ((l : ℝ) / ((r + l : ℕ) : ℝ)) := by
        have hpow := Real.rpow_le_rpow (by positivity) hxx₀
          (by positivity : 0 ≤ (l : ℝ) / ((r + l : ℕ) : ℝ))
        have hl_ne : (l : ℝ) ≠ 0 := by linarith
        dsimp [x₀] at hpow
        rwa [← Real.rpow_mul (by positivity),
          show ((r + l : ℕ) : ℝ) / (l : ℝ) * ((l : ℝ) / ((r + l : ℕ) : ℝ)) = 1 by
            field_simp [hl_ne, hrl_pos.ne'], Real.rpow_one] at hpow
      dsimp [A]
      calc (1 : ℝ) = C_r * (1 / C_r) := by field_simp [hCr_pos.ne']
        _ ≤ C_r * x ^ ((l : ℝ) / ((r + l : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 hCr_pos.le
    have hA_sqrt : A ≤ x ^ (1 / 2 : ℝ) := by
      have hexp : (l : ℝ) / ((r + l : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hrl_pos (by norm_num)]
        have : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
        push_cast; linarith
      calc A ≤ 1 * x ^ ((l : ℝ) / ((r + l : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hCr_le1 (by positivity)
        _ ≤ x ^ (1 / 2 : ℝ) := by
            rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hx hexp
    have hA_param : A ≤ C_r * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) := by
      have h2rl_pos : (0 : ℝ) < ((2 * r + 1 - l : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * r + 1 - l)
      have hexp : (l : ℝ) / ((r + l : ℕ) : ℝ) ≤
          ((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hrl_pos h2rl_pos]
        have hnat : l * (2 * r + 1 - l) ≤ (r + 1 - l) * (r + l) := by
          zify [show l ≤ 2 * r + 1 by omega, show l ≤ r + 1 by omega]
          nlinarith [show (2 * l : ℤ) ≤ r + 1 by exact_mod_cast h2l_le,
            show (1 : ℤ) ≤ r by exact_mod_cast hr]
        exact_mod_cast hnat
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hexp) hCr_pos.le
    have hAx_le : A ≤ x := hA_sqrt.trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_eq (Real.rpow_one x))
    have hfour_x := hbd₀ h hh x A A hx hA_ge1 le_rfl hA_sqrt hA_param
    have hxA_eq : x / A = (1 / C_r) * x ^ ((r : ℝ) / ((r + l : ℕ) : ℝ)) := by
      have hprod : ((1 / C_r) * x ^ ((r : ℝ) / ((r + l : ℕ) : ℝ))) * A = x := by
        dsimp [A]
        rw [show (1 / C_r) * x ^ ((r : ℝ) / ((r + l : ℕ) : ℝ)) *
            (C_r * x ^ ((l : ℝ) / ((r + l : ℕ) : ℝ))) =
          (C_r * (1 / C_r)) * (x ^ ((r : ℝ) / ((r + l : ℕ) : ℝ)) *
            x ^ ((l : ℝ) / ((r + l : ℕ) : ℝ))) by ring,
          mul_one_div_cancel hCr_pos.ne', one_mul, ← Real.rpow_add hx0, ← add_div,
          show (r : ℝ) + (l : ℝ) = ((r + l : ℕ) : ℝ) by push_cast; ring,
          div_self hrl_pos.ne', Real.rpow_one]
      exact (div_eq_iff (by positivity : A ≠ 0)).mpr hprod.symm
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hxA_pow : (x / A) ^ ((1 + α) / (r : ℝ)) =
        (1 / C_r) ^ ((1 + α) / (r : ℝ)) * x ^ ((1 + α) / ((r + l : ℕ) : ℝ)) := by
      rw [hxA_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
      congr 2; field_simp [hr_ne]
    have hterm1 : (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) ≤
        (1 / C_r) ^ ((1 + α) / (r : ℝ)) * x ^ ((1 + α) / ((r + l : ℕ) : ℝ)) := by
      have hA2 : A ^ 2 / x ≤ 1 := (div_le_one hx0).mpr
        ((pow_le_pow_left₀ (by linarith) hA_sqrt 2).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num))
      rw [hxA_pow]; exact mul_le_of_le_one_left (by positivity) hA2
    have hterm3 : sawtoothErr r h α x A A ≤
        (1 + C) * (1 / C_r) ^ ((1 + α) / (r : ℝ)) * x ^ ((1 + α) / ((r + l : ℕ) : ℝ)) := by
      rw [mul_assoc, ← hxA_pow]
      exact sawtoothErr_trivial_le hr hα0 hC h hh hx hA_ge1 le_rfl hAx_le
    have hterm2 : (x / A) ^ (α / (r : ℝ)) *
          x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) *
          A ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) =
        ((1 / C_r) ^ (α / (r : ℝ)) *
          C_r ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ))) *
          x ^ ((1 + α) / ((r + l : ℕ) : ℝ)) := by
      rw [hxA_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
      dsimp [A]
      rw [Real.mul_rpow hCr_pos.le (by positivity), ← Real.rpow_mul hx0.le]
      have hmul : (1 / C_r) ^ (α / (r : ℝ)) * x ^ ((r : ℝ) / ((r + l : ℕ) : ℝ) * (α / (r : ℝ))) *
            x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) *
            (C_r ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) *
              x ^ ((l : ℝ) / ((r + l : ℕ) : ℝ) *
                (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)))) =
          ((1 / C_r) ^ (α / (r : ℝ)) *
            C_r ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ))) *
          (x ^ ((r : ℝ) / ((r + l : ℕ) : ℝ) * (α / (r : ℝ))) *
            x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)) *
            x ^ ((l : ℝ) / ((r + l : ℕ) : ℝ) *
              (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ)))) := by ring
      rw [hmul, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 2
      have hnum1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl1, Nat.cast_one]
      have hnum2 : ((r + 1 - l : ℕ) : ℝ) = (r : ℝ) + 1 - (l : ℝ) := by
        rw [Nat.cast_sub (by omega : l ≤ r + 1)]; push_cast; ring
      have hden2 : ((2 * l - 1 : ℕ) : ℝ) = 2 * (l : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * l)]; push_cast; ring
      have h2l_pos : 0 < 2 * (l : ℝ) - 1 := by linarith
      have hrl_pos' : 0 < (r : ℝ) + (l : ℝ) := by linarith
      have hden_pos : 0 < ((r : ℝ) + (l : ℝ)) * ((r : ℝ) * (2 * (l : ℝ) - 1)) := by positivity
      rw [Nat.cast_mul, Nat.cast_add, hnum1, hnum2, hden2]
      refine mul_right_cancel₀ hden_pos.ne' ?_
      have h1 : (r : ℝ) / ((r : ℝ) + (l : ℝ)) * (α / (r : ℝ)) *
          (((r : ℝ) + (l : ℝ)) * ((r : ℝ) * (2 * (l : ℝ) - 1))) =
          (r : ℝ) * α * (2 * (l : ℝ) - 1) := by
        calc _ = ((r : ℝ) / ((r : ℝ) + (l : ℝ)) * ((r : ℝ) + (l : ℝ))) *
            (α / (r : ℝ) * (r : ℝ)) * (2 * (l : ℝ) - 1) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hrl_pos'.ne', div_mul_cancel₀ _ hr_ne]
      have h2 : ((l : ℝ) - 1) / ((r : ℝ) * (2 * (l : ℝ) - 1)) *
          (((r : ℝ) + (l : ℝ)) * ((r : ℝ) * (2 * (l : ℝ) - 1))) =
          ((r : ℝ) + (l : ℝ)) * ((l : ℝ) - 1) := by
        calc _ = (((l : ℝ) - 1) / ((r : ℝ) * (2 * (l : ℝ) - 1)) *
            ((r : ℝ) * (2 * (l : ℝ) - 1))) * ((r : ℝ) + (l : ℝ)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (mul_pos (by linarith) h2l_pos).ne']; ring
      have h3 : (l : ℝ) / ((r : ℝ) + (l : ℝ)) *
          (((r : ℝ) + 1 - (l : ℝ)) / ((r : ℝ) * (2 * (l : ℝ) - 1))) *
          (((r : ℝ) + (l : ℝ)) * ((r : ℝ) * (2 * (l : ℝ) - 1))) =
          (l : ℝ) * ((r : ℝ) + 1 - (l : ℝ)) := by
        calc _ = ((l : ℝ) / ((r : ℝ) + (l : ℝ)) * ((r : ℝ) + (l : ℝ))) *
            (((r : ℝ) + 1 - (l : ℝ)) / ((r : ℝ) * (2 * (l : ℝ) - 1)) *
              ((r : ℝ) * (2 * (l : ℝ) - 1))) := by ring
          _ = _ := by
            rw [div_mul_cancel₀ _ hrl_pos'.ne',
              div_mul_cancel₀ _ (mul_pos (by linarith) h2l_pos).ne']
      have h4 : (1 + α) / ((r : ℝ) + (l : ℝ)) *
          (((r : ℝ) + (l : ℝ)) * ((r : ℝ) * (2 * (l : ℝ) - 1))) =
          (1 + α) * ((r : ℝ) * (2 * (l : ℝ) - 1)) := by
        calc _ = ((1 + α) / ((r : ℝ) + (l : ℝ)) * ((r : ℝ) + (l : ℝ))) *
            ((r : ℝ) * (2 * (l : ℝ) - 1)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hrl_pos'.ne']
      rw [add_mul, add_mul, h1, h2, h3, h4]; ring
    have hbound : ‖floorSum (powerSupported r h) x -
          floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
        K_hi * x ^ ((1 + α) / ((r + l : ℕ) : ℝ)) := by
      refine hfour_x.trans ?_
      rw [hterm2]
      have hsum_le : (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) +
            ((1 / C_r) ^ (α / (r : ℝ)) *
              C_r ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ))) *
              x ^ ((1 + α) / ((r + l : ℕ) : ℝ)) +
            sawtoothErr r h α x A A ≤
          ((2 + C) * (1 / C_r) ^ ((1 + α) / (r : ℝ)) +
            (1 / C_r) ^ (α / (r : ℝ)) *
              C_r ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ))) *
            x ^ ((1 + α) / ((r + l : ℕ) : ℝ)) := by linarith [hterm1, hterm3]
      exact (mul_le_mul_of_nonneg_left hsum_le hK₀_pos.le).trans_eq (by dsimp [K_hi]; ring)
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hxx₀
    have hbd_lo := norm_floorSum_sub_main_bounded_le hr hα0 hα_lt_2r hC hx₀_ge1 h hh hx hxx₀.le
    have hx_pow_ge1 : 1 ≤ x ^ ((1 + α) / ((r + l : ℕ) : ℝ)) := Real.one_le_rpow hx (by positivity)
    have hKlo_nn : 0 ≤ K_lo := by dsimp [K_lo]; positivity
    calc ‖floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ)‖
        ≤ K_lo := hbd_lo
      _ ≤ (K_lo + 1) * 1 := by linarith
      _ ≤ max K_hi (K_lo + 1) * x ^ ((1 + α) / ((r + l : ℕ) : ℝ)) :=
          mul_le_mul (le_max_right _ _) hx_pow_ge1 zero_le_one (by positivity)

/-- General Wu--Zhai theorem for power-supported floor sums: for every integer $r \ge 1$ and
real $\alpha \in [0, (r + 2 - \eta(r)) / (2r - 2 + 2\eta(r)))$, if $h(d) = O(d^\alpha)$ and
$f$ is supported on $r$th powers via $h$, then
$S_f(x) = C_f x + O(x^{2(1 + \alpha) / (3r + \eta(r))})$. -/
theorem general_wu_zhai {r : ℕ} (hr : 1 ≤ r) {α : ℝ}
    (hα0 : 0 ≤ α)
    (hα : α < ((r : ℝ) + 2 - eta r) / (2 * (r : ℝ) - 2 + 2 * eta r))
    (h : ℕ → ℂ) (hh : h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α)) :
    (fun x : ℝ ↦
      floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (2 * (1 + α) / (3 * (r : ℝ) + eta r))) := by
  obtain ⟨C, hC, hbd⟩ := isBigO_rpow_iff_exists_bound.mp hh
  obtain ⟨K, _, hquant⟩ := general_wu_zhai_quantitative hr hα0 hα hC
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact hquant h hbd x hx

end TheoremGeneralWuZhai

section TrivialBoundAndBenchmark

private lemma sum_Icc_norm_powerSupported_le {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα0 : 0 ≤ α) (hαr : α < (r : ℝ)) (hC : 0 ≤ C)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α)
    {x B : ℝ} (hx : 1 ≤ x) (hB : 0 < B) :
    ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, ‖powerSupported r h ⌊x / (n : ℝ)⌋₊‖ ≤
      (C / (1 - α / (r : ℝ))) * B * (x / B) ^ (α / (r : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hq0 : 0 ≤ α / (r : ℝ) := by positivity
  have hq1 : α / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr hαr
  have h1q : 0 < 1 - α / (r : ℝ) := sub_pos.mpr hq1
  calc ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, ‖powerSupported r h ⌊x / (n : ℝ)⌋₊‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, C * x ^ (α / (r : ℝ)) * (n : ℝ) ^ (-(α / (r : ℝ))) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        calc ‖powerSupported r h ⌊x / (n : ℝ)⌋₊‖
            ≤ C * (⌊x / (n : ℝ)⌋₊ : ℝ) ^ (α / (r : ℝ)) := norm_powerSupported_le hr h hh _
          _ ≤ C * (x / (n : ℝ)) ^ (α / (r : ℝ)) := by gcongr; exact Nat.floor_le (by positivity)
          _ = C * x ^ (α / (r : ℝ)) * (n : ℝ) ^ (-(α / (r : ℝ))) := by
              rw [Real.div_rpow hx0.le hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv,
                mul_assoc]
    _ = C * x ^ (α / (r : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, (n : ℝ) ^ (-(α / (r : ℝ))) := by
        rw [← Finset.mul_sum]
    _ ≤ C * x ^ (α / (r : ℝ)) * ((⌊B⌋₊ : ℝ) ^ (1 - α / (r : ℝ)) / (1 - α / (r : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le_of_lt_one hq0 hq1 ⌊B⌋₊) (by positivity)
    _ ≤ C * x ^ (α / (r : ℝ)) * (B ^ (1 - α / (r : ℝ)) / (1 - α / (r : ℝ))) := by
        gcongr; exact Nat.floor_le hB.le
    _ = (C / (1 - α / (r : ℝ))) * B * (x / B) ^ (α / (r : ℝ)) := by
        rw [Real.rpow_sub hB, Real.rpow_one, Real.div_rpow hx0.le hB.le]; ring

/-- Trivial estimate for the closed truncated floor sum `floorClosedTruncSum` when
$0 \le \alpha < r$: $\|S_f^\dagger(x; B)\| \le (C / (1 - \alpha / r)) B (x / B)^{\alpha / r}$. -/
theorem norm_floorClosedTruncSum_trivial_le {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα0 : 0 ≤ α) (hαr : α < (r : ℝ)) (hC : 0 ≤ C)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α)
    {x B : ℝ} (hx : 1 ≤ x) (hB : 0 ≤ B) :
    ‖floorClosedTruncSum (powerSupported r h) x B‖ ≤
      (C / (1 - α / (r : ℝ))) * B * (x / B) ^ (α / (r : ℝ)) := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [floorClosedTruncSum_def, Nat.floor_zero, Finset.Icc_eq_empty (by decide),
      Finset.sum_empty, norm_zero]; simp
  · rw [floorClosedTruncSum_def]
    exact (norm_sum_le _ _).trans (sum_Icc_norm_powerSupported_le hr hα0 hαr hC h hh hx hB_pos)

/-- Trivial estimate for the open truncated floor sum `floorTruncSum` when $0 \le \alpha < r$:
$\|S_f^\dagger(x; A)\| \le (C / (1 - \alpha / r)) A (x / A)^{\alpha / r}$. -/
theorem norm_floorTruncSum_trivial_le {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα0 : 0 ≤ α) (hαr : α < (r : ℝ)) (hC : 0 ≤ C)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α)
    {x A : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) :
    ‖floorTruncSum (powerSupported r h) x A‖ ≤
      (C / (1 - α / (r : ℝ))) * A * (x / A) ^ (α / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1q : 0 < 1 - α / (r : ℝ) := sub_pos.mpr ((div_lt_one hr_pos).mpr hαr)
  by_cases hA1 : A ≤ 1
  · have hceil : ⌈A⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hA1)
    rw [floorTruncSum_def, Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    have hx0 : 0 < x := by linarith
    positivity
  · push Not at hA1
    have hsub : Finset.Ico 1 ⌈A⌉₊ ⊆ Finset.Icc 1 ⌊A⌋₊ := fun n hn ↦ by
      rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]
      exact ⟨hn.1, Nat.le_floor (Nat.lt_ceil.mp hn.2).le⟩
    rw [floorTruncSum_def]
    exact ((norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)).trans
      (sum_Icc_norm_powerSupported_le hr hα0 hαr hC h hh hx (by linarith))

/-- Asymptotic estimate obtained from the trivial bound on $S_f^\dagger(x; A)$: for every
$r \ge 1$ and $0 \le \alpha < r$, if $h(d) = O(d^\alpha)$ then
$S_f(x) = C_f x + O(x^{(1 + \alpha) / (r + 1)})$. -/
theorem floorSum_trivial_bound {r : ℕ} (hr : 1 ≤ r) {α : ℝ}
    (hα0 : 0 ≤ α) (hαr : α < (r : ℝ))
    (h : ℕ → ℂ) (hh : h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α)) :
    (fun x : ℝ ↦
      floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 + α) / ((r : ℝ) + 1))) := by
  obtain ⟨C, hC, hbd⟩ := isBigO_rpow_iff_exists_bound.mp hh
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα_2r : α < 2 * (r : ℝ) - 1 := by linarith
  obtain ⟨K_fl, hKfl_pos, hbd_fl⟩ := norm_floorFlatSum_le hr hα_2r hC
  obtain ⟨K_sh, hKsh_pos, hbd_sh⟩ := norm_floorSharpSum_sub_main_le hr hα_2r hC
  let K : ℝ := C + C / (1 - α / (r : ℝ)) + (K_fl + K_sh) * (2 + C)
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
  have hx0 : 0 < x := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  let A : ℝ := x ^ (1 / ((r : ℝ) + 1))
  have hA1 : 1 ≤ A := Real.one_le_rpow hx (by positivity)
  have hA_sqrt : A ≤ x ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hAx_le : A ≤ x := hA_sqrt.trans
    ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_eq (Real.rpow_one x))
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by linarith
  have hxA_eq : x / A = x ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
    dsimp [A]; rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]; congr 1; field_simp [hr1_ne]; ring
  have hxA_pow : (x / A) ^ ((1 + α) / (r : ℝ)) = x ^ ((1 + α) / ((r : ℝ) + 1)) := by
    rw [hxA_eq, ← Real.rpow_mul hx0.le]; congr 1; field_simp [hr_ne]
  have hA_triv_eq : A * (x / A) ^ (α / (r : ℝ)) = x ^ ((1 + α) / ((r : ℝ) + 1)) := by
    rw [hxA_eq, ← Real.rpow_mul hx0.le]; dsimp [A]
    rw [← Real.rpow_add hx0]; congr 1; field_simp [hr_ne, hr1_ne]
  have hdecomp := norm_floorSum_sub_decomp_le hr hα0 hC h hbd hx hA1 le_rfl hA_sqrt
  have htriv := norm_floorClosedTruncSum_trivial_le hr hα0 hαr hC h hbd hx (by linarith : 0 ≤ A)
  have hfl := hbd_fl h hbd x A A hx hA1 le_rfl hAx_le
  have hsh := hbd_sh h hbd x A hx hA1 hAx_le
  have hsaw := sawtoothErr_trivial_le hr hα0 hC h hbd hx hA1 le_rfl hAx_le
  have hA2_le1 : A ^ 2 / x ≤ 1 := (div_le_one hx0).mpr
    ((pow_le_pow_left₀ (by linarith) hA_sqrt 2).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num))
  have hdecomp_le : C * (x / A) ^ (α / (r : ℝ)) ≤ C * x ^ ((1 + α) / ((r : ℝ) + 1)) := by
    rw [← hA_triv_eq]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hA1) hC
  have htriv_le : (C / (1 - α / (r : ℝ))) * A * (x / A) ^ (α / (r : ℝ)) =
      (C / (1 - α / (r : ℝ))) * x ^ ((1 + α) / ((r : ℝ) + 1)) := by rw [mul_assoc, hA_triv_eq]
  have hfl_le : ‖floorFlatSum r h x A A‖ ≤ K_fl * ((2 + C) * x ^ ((1 + α) / ((r : ℝ) + 1))) := by
    refine hfl.trans (mul_le_mul_of_nonneg_left ?_ hKfl_pos.le)
    have h1 : (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) ≤ x ^ ((1 + α) / ((r : ℝ) + 1)) := by
      rw [hxA_pow]; exact mul_le_of_le_one_left (by positivity) hA2_le1
    rw [sawtoothErr_def, hxA_pow] at hsaw
    linarith [norm_nonneg (sawtoothSharp r h 0 x A), norm_nonneg (sawtoothSharp r h 1 x A)]
  have hsh_le : ‖floorSharpSum r h x A - floorMainConst (powerSupported r h) * (x : ℂ)‖ ≤
      K_sh * ((2 + C) * x ^ ((1 + α) / ((r : ℝ) + 1))) := by
    refine hsh.trans (mul_le_mul_of_nonneg_left ?_ hKsh_pos.le)
    have h1 : (A ^ 2 / x) * (x / A) ^ ((1 + α) / (r : ℝ)) ≤ x ^ ((1 + α) / ((r : ℝ) + 1)) := by
      rw [hxA_pow]; exact mul_le_of_le_one_left (by positivity) hA2_le1
    rw [sawtoothErr_def, hxA_pow] at hsaw
    linarith [abs_nonneg (sawtoothFlat r α 0 x A A), abs_nonneg (sawtoothFlat r α 1 x A A)]
  have htri := norm_sub_four_le (floorSum (powerSupported r h) x)
    (floorClosedTruncSum (powerSupported r h) x A) (floorFlatSum r h x A A)
    (floorSharpSum r h x A) (floorMainConst (powerSupported r h) * (x : ℂ))
  dsimp [K]; linarith [htri, hdecomp, hdecomp_le, htriv, htriv_le, hfl_le, hsh_le]

/-- For every integer $r \ge 3$ and $\alpha \ge 0$, the exponent $2(1 + \alpha) / (3r + \eta(r))$
in `general_wu_zhai` strictly improves upon the trivial exponent $(1 + \alpha) / (r + 1)$. -/
theorem general_wu_zhai_exponent_lt_trivial {r : ℕ} (hr : 3 ≤ r) {α : ℝ} (hα : 0 ≤ α) :
    2 * (1 + α) / (3 * (r : ℝ) + eta r) < (1 + α) / ((r : ℝ) + 1) := by
  have heta : 0 ≤ eta r := by rw [eta_def]; split_ifs <;> norm_num
  have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Concrete non-vacuity benchmark for `general_wu_zhai` at $r = 2$, $\alpha = 0$, and
$h \equiv 1$: the asymptotic main constant $C_f$ is strictly nonzero and
$S_f(x) = C_f x + O(x^{1/3})$. -/
theorem general_wu_zhai_benchmark_two :
    floorMainConst (powerSupported 2 (fun _ ↦ (1 : ℂ))) ≠ 0 ∧
    (fun x : ℝ ↦
      floorSum (powerSupported 2 (fun _ ↦ (1 : ℂ))) x -
        floorMainConst (powerSupported 2 (fun _ ↦ (1 : ℂ))) * (x : ℂ))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) := by
  have hhh : (fun _ : ℕ ↦ (1 : ℂ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (0 : ℝ)) :=
    isBigO_rpow_iff_exists_bound.mpr ⟨1, zero_le_one, fun d _ ↦ by simp⟩
  have hmain := general_wu_zhai (r := 2) (by decide) (α := 0) le_rfl
    (by rw [eta_even (by decide)]; norm_num) (fun _ ↦ (1 : ℂ)) hhh
  rw [eta_even (by decide), show 2 * (1 + (0 : ℝ)) / (3 * ((2 : ℕ) : ℝ) + 0) = 1 / 3 by
    norm_num] at hmain
  refine ⟨?_, hmain⟩
  intro hzero
  have hre : (floorMainConst (powerSupported 2 (fun _ ↦ (1 : ℂ)))).re = 0 := by
    rw [hzero]; simp
  rw [floorMainConst_powerSupported (by decide)] at hre
  let u : ℕ → ℝ := fun d ↦
    1 / ((((d + 1 : ℕ) ^ 2 : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ 2 + 1 : ℕ) : ℝ)))
  have hu_sum : Summable u := by
    refine (summable_shift_rpow_neg (p := 4) (by norm_num) 0).of_nonneg_of_le
      (fun _ ↦ by dsimp [u]; positivity) fun d ↦ ?_
    dsimp [u]
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hden : ((d + 1 : ℕ) : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) ^ 2 ≤
        (((d + 1 : ℕ) ^ 2 : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ 2 + 1 : ℕ) : ℝ)) := by
      push_cast; gcongr; linarith
    calc 1 / ((((d + 1 : ℕ) ^ 2 : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ 2 + 1 : ℕ) : ℝ)))
        ≤ 1 / (((d + 1 : ℕ) : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = ((d + 0 + 1 : ℕ) : ℝ) ^ (-(4 : ℝ)) := by
          rw [add_zero, Real.rpow_neg hd_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, one_div]; ring_nf
  have hcast_eq : (∑' d : ℕ, (1 : ℂ) /
        ((((d + 1 : ℕ) ^ 2 : ℕ) : ℂ) * ((((d + 1 : ℕ) ^ 2 + 1 : ℕ) : ℂ)))) =
      ((∑' d : ℕ, u d : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun d ↦ by dsimp [u]; push_cast; rfl
  rw [hcast_eq, Complex.ofReal_re] at hre
  have hpos : (0 : ℝ) < ∑' d : ℕ, u d :=
    lt_of_lt_of_le (by dsimp [u]; positivity : 0 < u 0)
      (hu_sum.le_tsum 0 fun d _ ↦ by dsimp [u]; positivity)
  linarith

end TrivialBoundAndBenchmark

end Papers.arxiv_2208_05589
