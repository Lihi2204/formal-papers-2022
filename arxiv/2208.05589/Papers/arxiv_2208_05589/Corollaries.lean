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

public import PaperLib.NumberTheory.ExponentialSum.BProcess
public import Papers.arxiv_2208_05589.ExponentPairBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Corollary 1.4 ($r = 2, 3$) and Conjecture 1.2 for $r = 2$

Formalization of Parts 1 and 2 of Corollary 1.4 and the proof of
Conjecture 1.2 for $r = 2$ on the full closed interval $[0, 1/3]$ from
Joshua Stucky, *Certain floor function sums over powers* (`arXiv:2208.05589`), together with
non-vacuity benchmarks at $r = 2$ and $r = 3$, under standard Lean axioms.

## Main declarations

- `cor_conj_proof_two`
- `power_floor_sum_conjecture_two`
- `cor_conj_proof_three`
- `cor_conj_proof_two_benchmark`
- `cor_conj_proof_three_benchmark`

## Source correspondence

- `Fractional_Sums_over_Powers.tex`: `\label{cor:ConjProof}`
  item 1 (`cor_conj_proof_two`) using $(2/7, 4/7) = B A^2 (1/2, 1/2)$, the consequence
  `\label{conj:Trivial}` at $r = 2$ (`power_floor_sum_conjecture_two`), and
  `\label{cor:ConjProof}` item 2 (`cor_conj_proof_three`) using
  $(11/53, 33/53) = B A B A^2 B A^2 (1/2, 1/2)$.

## Formalization Notes

None (the right endpoint $\alpha = 1 / 3$ for $r = 2$ is established verbatim without a
logarithmic factor via `conj_proof` and
`DualSawtooth.norm_floorClosedTruncSum_le_of_dual_sawtooth`).
-/

public section

namespace Papers.arxiv_2208_05589

open scoped Asymptotics

section CorollariesTwoAndThree

/-- Asymptotic formula for squares ($r = 2$) across the full closed interval $\alpha \in [0, 1/3]$:
if $h(d) = O(d^\alpha)$ then
$$S_f(x) = C_f x + O\!\left(x^{\frac{\alpha}{3} + \frac{2}{9}}
\cdot (\text{if }\alpha = 0\text{ then }\log x\text{ else }1) + x^{\frac{1 + \alpha}{4}}\right),$$
using the exponent pair $(2/7, 4/7) = B A^2 (1/2, 1/2)$. -/
theorem cor_conj_proof_two {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 3)
    (h : ℕ → ℂ) (hh : h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α)) :
    (fun x : ℝ ↦
      floorSum (powerSupported 2 h) x - floorMainConst (powerSupported 2 h) * (x : ℂ))
      =O[Filter.atTop]
        (fun x : ℝ ↦
          x ^ (α / 3 + 2 / 9) * (if α = 0 then Real.log x else 1) +
            x ^ ((1 + α) / 4)) := by
  have hpair := CircleMethod.isGKExponentPair_two_sevenths_four_sevenths
  have hlam : (4 / 7 : ℝ) = ((2 : ℕ) : ℝ) * (2 / 7 : ℝ) := by norm_num
  have hmain := conj_proof (r := 2) (by decide) hpair hlam hα0 (by norm_num; linarith) h hh
  refine hmain.congr_right fun x ↦ ?_
  have hE1 : α / (((2 : ℕ) : ℝ) + 1) + (2 / 7 : ℝ) / ((2 / 7 : ℝ) + 1) = α / 3 + 2 / 9 := by
    norm_num
  have hE2 : (1 + α) / (2 * ((2 : ℕ) : ℝ)) = (1 + α) / 4 := by norm_num
  rw [hE1, hE2]

/-- Unconditional resolution of `PowerFloorSumConjectureAt 2`: for every $\alpha \in [0, 1/3]$ and
every arithmetic function $h$ with $h(d) = O(d^\alpha)$,
$$S_f(x) = C_f x + O\!\left(x^{\frac{1 + \alpha}{4}}\right).$$ -/
theorem power_floor_sum_conjecture_two : PowerFloorSumConjectureAt 2 := by
  rw [powerFloorSumConjectureAt_iff]
  intro α hα0 hα h hh
  have hα_le : α ≤ 1 / 3 := by norm_num at hα; linarith
  have hmain := cor_conj_proof_two hα0 hα_le h hh
  have hE2_eq : (1 + α) / (2 * ((2 : ℕ) : ℝ)) = (1 + α) / 4 := by norm_num
  rw [hE2_eq]
  have hdom : (fun x : ℝ ↦
        x ^ (α / 3 + 2 / 9) * (if α = 0 then Real.log x else 1) + x ^ ((1 + α) / 4))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 + α) / 4)) := by
    by_cases hαz : α = 0
    · subst hαz
      simp only [zero_div, zero_add, add_zero, ↓reduceIte]
      have hlogO : (fun x : ℝ ↦ Real.log x) =O[Filter.atTop] (fun x : ℝ ↦ x ^ (1 / 36 : ℝ)) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 36)).isBigO
      have hE1O : (fun x : ℝ ↦ x ^ (2 / 9 : ℝ) * Real.log x) =O[Filter.atTop]
          (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) := by
        have hmul := (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ (2 / 9 : ℝ)) Filter.atTop).mul hlogO
        refine hmul.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        rw [one_mul, ← Real.rpow_add hx, show (2 / 9 : ℝ) + 1 / 36 = 1 / 4 by norm_num]
      exact hE1O.add (Asymptotics.isBigO_refl _ _)
    · simp only [hαz, ↓reduceIte, mul_one]
      rw [Asymptotics.isBigO_iff]
      refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
      have hx0 : 0 < x := by linarith
      have hexp : α / 3 + 2 / 9 ≤ (1 + α) / 4 := by linarith
      have hpow : x ^ (α / 3 + 2 / 9) ≤ x ^ ((1 + α) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hx hexp
      rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      linarith
  exact hmain.trans hdom

/-- Asymptotic formula for cubes ($r = 3$) across the full closed interval $\alpha \in [0, 1/5]$:
if $h(d) = O(d^\alpha)$ then
$$S_f(x) = C_f x + O\!\left(x^{\frac{\alpha}{4} + \frac{11}{64}}
\cdot (\text{if }\alpha = 0\text{ then }\log x\text{ else }1)\right),$$
using the exponent pair $(11/53, 33/53) = B A B A^2 B A^2 (1/2, 1/2)$. -/
theorem cor_conj_proof_three {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 5)
    (h : ℕ → ℂ) (hh : h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α)) :
    (fun x : ℝ ↦
      floorSum (powerSupported 3 h) x - floorMainConst (powerSupported 3 h) * (x : ℂ))
      =O[Filter.atTop]
        (fun x : ℝ ↦
          x ^ (α / 4 + 11 / 64) * (if α = 0 then Real.log x else 1)) := by
  have hpair := CircleMethod.isGKExponentPair_eleven_fiftythirds_thirtythree_fiftythirds
  have hlam : (33 / 53 : ℝ) = ((3 : ℕ) : ℝ) * (11 / 53 : ℝ) := by norm_num
  have hmain := conj_proof (r := 3) (by decide) hpair hlam hα0 (by norm_num; linarith) h hh
  have hdom : (fun x : ℝ ↦
        x ^ (α / (((3 : ℕ) : ℝ) + 1) + (11 / 53 : ℝ) / ((11 / 53 : ℝ) + 1)) *
            (if α = 0 then Real.log x else 1) +
          x ^ ((1 + α) / (2 * ((3 : ℕ) : ℝ))))
      =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ (α / 4 + 11 / 64) * (if α = 0 then Real.log x else 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨Real.exp 1, fun x hx ↦ ?_⟩⟩
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hlogx : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hx; rwa [Real.log_exp] at this
    have hfac1 : 1 ≤ (if α = 0 then Real.log x else 1) := by split_ifs <;> linarith
    have hexp1 : α / (((3 : ℕ) : ℝ) + 1) + (11 / 53 : ℝ) / ((11 / 53 : ℝ) + 1) =
        α / 4 + 11 / 64 := by norm_num
    have hexp2 : (1 + α) / (2 * ((3 : ℕ) : ℝ)) ≤ α / 4 + 11 / 64 := by norm_num; linarith
    have hpow_le : x ^ ((1 + α) / (2 * ((3 : ℕ) : ℝ))) ≤ x ^ (α / 4 + 11 / 64) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp2
    have hE1_nn : 0 ≤ x ^ (α / 4 + 11 / 64) * (if α = 0 then Real.log x else 1) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
    rw [hexp1, Real.norm_of_nonneg (add_nonneg hE1_nn (Real.rpow_nonneg (by linarith) _)),
      Real.norm_of_nonneg hE1_nn]
    nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ x) (α / 4 + 11 / 64)]
  exact hmain.trans hdom

end CorollariesTwoAndThree

section Benchmarks

private lemma floorMainConst_powerSupported_ne_zero {r : ℕ} (hr : 2 ≤ r) :
    floorMainConst (powerSupported r (fun _ ↦ (1 : ℂ))) ≠ 0 := by
  intro hzero
  have hre : (floorMainConst (powerSupported r (fun _ ↦ (1 : ℂ)))).re = 0 := by
    rw [hzero]; simp
  rw [floorMainConst_powerSupported (by omega)] at hre
  let u : ℕ → ℝ := fun d ↦
    1 / ((((d + 1 : ℕ) ^ r : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℝ)))
  have hu_sum : Summable u := by
    have h2r : (1 : ℝ) < (2 * r : ℕ) := by exact_mod_cast (by omega : 1 < 2 * r)
    have hp : Summable fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) ^ (-((2 * r : ℕ) : ℝ)) := by
      have hs := (Real.summable_nat_rpow_inv.mpr h2r).comp_injective
        (fun a b (h : a + 1 = b + 1) ↦ by omega)
      exact hs.congr fun d ↦ (Real.rpow_neg (Nat.cast_nonneg (d + 1)) _).symm
    refine hp.of_nonneg_of_le (fun _ ↦ by dsimp [u]; positivity) fun d ↦ ?_
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hden : ((d + 1 : ℕ) : ℝ) ^ r * ((d + 1 : ℕ) : ℝ) ^ r ≤
        (((d + 1 : ℕ) ^ r : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℝ)) := by
      push_cast; gcongr; linarith
    refine (one_div_le_one_div_of_le (by positivity) hden).trans_eq ?_
    rw [Real.rpow_neg hd_pos.le, Real.rpow_natCast, one_div, pow_mul]
    ring_nf
  have hcast_eq : (∑' d : ℕ, (1 : ℂ) /
        ((((d + 1 : ℕ) ^ r : ℕ) : ℂ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℂ)))) =
      ((∑' d : ℕ, u d : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun d ↦ by dsimp [u]; push_cast; rfl
  rw [hcast_eq, Complex.ofReal_re] at hre
  have hpos : (0 : ℝ) < ∑' d : ℕ, u d :=
    lt_of_lt_of_le (by dsimp [u]; positivity : 0 < u 0)
      (hu_sum.le_tsum 0 fun d _ ↦ by dsimp [u]; positivity)
  linarith

/-- Concrete non-vacuity benchmark for `power_floor_sum_conjecture_two` at $r = 2$, $\alpha = 0$,
and $h \equiv 1$: $C_f \ne 0$ and $S_f(x) = C_f x + O(x^{1/4})$ (compared with $O(x^{1/3})$ in
`general_wu_zhai_benchmark_two`). -/
theorem cor_conj_proof_two_benchmark :
    floorMainConst (powerSupported 2 (fun _ ↦ (1 : ℂ))) ≠ 0 ∧
    (fun x : ℝ ↦
      floorSum (powerSupported 2 (fun _ ↦ (1 : ℂ))) x -
        floorMainConst (powerSupported 2 (fun _ ↦ (1 : ℂ))) * (x : ℂ))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) := by
  have hhh : (fun _ : ℕ ↦ (1 : ℂ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (0 : ℝ)) :=
    isBigO_rpow_iff_exists_bound.mpr ⟨1, zero_le_one, fun d _ ↦ by simp⟩
  have hmain := (powerFloorSumConjectureAt_iff 2).mp power_floor_sum_conjecture_two
    0 le_rfl (by norm_num) (fun _ ↦ (1 : ℂ)) hhh
  rw [show (1 + (0 : ℝ)) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num] at hmain
  exact ⟨floorMainConst_powerSupported_ne_zero (by decide), hmain⟩

/-- Concrete non-vacuity benchmark for `cor_conj_proof_three` at $r = 3$, $\alpha = 0$, and
$h \equiv 1$: $C_f \ne 0$ and $S_f(x) = C_f x + O(x^{11/64} \log x)$. -/
theorem cor_conj_proof_three_benchmark :
    floorMainConst (powerSupported 3 (fun _ ↦ (1 : ℂ))) ≠ 0 ∧
    (fun x : ℝ ↦
      floorSum (powerSupported 3 (fun _ ↦ (1 : ℂ))) x -
        floorMainConst (powerSupported 3 (fun _ ↦ (1 : ℂ))) * (x : ℂ))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (11 / 64 : ℝ) * Real.log x) := by
  have hhh : (fun _ : ℕ ↦ (1 : ℂ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (0 : ℝ)) :=
    isBigO_rpow_iff_exists_bound.mpr ⟨1, zero_le_one, fun d _ ↦ by simp⟩
  have hmain := cor_conj_proof_three (α := 0) le_rfl (by norm_num) (fun _ ↦ (1 : ℂ)) hhh
  simp only [zero_div, zero_add, ite_true] at hmain
  exact ⟨floorMainConst_powerSupported_ne_zero (by decide), hmain⟩

end Benchmarks

end Papers.arxiv_2208_05589
