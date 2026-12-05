module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Akula, Ghaith Hiary, "New Formulas
   for the Riemann Zeta Function", arXiv:2207.06552, https://arxiv.org/abs/2207.06552v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_06552.Convergence
public import Papers.arxiv_2207_06552.Defs
public import Papers.arxiv_2207_06552.MatrixSingularity

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncation Error Analysis and Main Existence Formula for `Z_m(s)`

This module formalizes the truncation error estimates from Section 4.1 and the unified main
existence and analytic continuation theorem
from Section 2.4 of Akula--Hiary (`arXiv:2207.06552`):

1. Improper integral evaluation of `((m : ℝ) * x + (m : ℝ) / 2) ^ (-p)` on `Set.Ioi a` and its
   specialization at `a = (N : ℝ) - 1`, `p = \mathrm{Re}(s) + d(m)` matching `truncationTailBound`.
2. Strict monotonicity bounds comparing the tail series
   `∑' k : ℕ, ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(σ + d(m)))`
   with the improper integrals over `(N, ∞)` and `(N - 1, ∞)`, yielding `< truncationTailBound`.
3. Exact norm factorization and tail upper bounds for the leading binomial Taylor term
   `taylorRemainderTerm m b s (N + k) d(m) / divisorDirichletPoly m a s`, together with the
   higher-order Taylor remainder bound and full `N`-term truncation error estimate.
4. Critical-line (`\mathrm{Re}(s) = 1 / 2`) specialization of `truncationTailBound` and the scaling
   exponent identity `\eta^{1 / (d(m) - 1/2)}`.
5. Unified main existence and analytic continuation theorem `exists_akulaHiary_formula_of_four_le`
   for all `1 ≤ m` with `4 ≤ d(m)`.

## Main declarations

* `Papers.arxiv_2207_06552.integrableOn_Ioi_add_half_rpow`,
  `Papers.arxiv_2207_06552.integral_Ioi_add_half_rpow_eq`, and
  `Papers.arxiv_2207_06552.integral_Ioi_add_half_rpow_sub_one_eq_truncationTailBound`:
  improper integrability and exact evaluation matching `truncationTailBound m s N`.
* `Papers.arxiv_2207_06552.summable_add_half_rpow_tail`,
  `Papers.arxiv_2207_06552.integral_Ioi_lt_tsum_add_half_rpow`,
  `Papers.arxiv_2207_06552.tsum_add_half_rpow_lt_integral_Ioi`, and
  `Papers.arxiv_2207_06552.tsum_add_half_rpow_lt_truncationTailBound`: summability and strict
  integral-sum comparisons on `\mathrm{Re}(s) > 2 - d(m)`.
* `Papers.arxiv_2207_06552.norm_taylorRemainderTerm_card_div_eq`,
  `Papers.arxiv_2207_06552.tsum_norm_leading_taylorRemainderTerm_le`,
  `Papers.arxiv_2207_06552.tsum_norm_leading_taylorRemainderTerm_lt`,
  `Papers.arxiv_2207_06552.norm_tsum_leading_taylorRemainderTerm_le`,
  `Papers.arxiv_2207_06552.norm_higherOrder_taylorRemainderTerm_le`,
  `Papers.arxiv_2207_06552.norm_tsum_higherOrder_taylorRemainderTerm_div_le`, and
  `Papers.arxiv_2207_06552.norm_riemannZeta_sub_partialSum_le`: leading-term, higher-order,
  and full `N`-term truncation error estimates.
* `Papers.arxiv_2207_06552.truncationTailBound_criticalLine_eq`,
  `Papers.arxiv_2207_06552.truncationTailBound_criticalLine_le`, and
  `Papers.arxiv_2207_06552.rpow_inv_sub_half_self`: critical-line specialization and scaling
  exponent identity.
* `Papers.arxiv_2207_06552.exists_akulaHiary_formula_of_four_le`: unified existence and
  analytic continuation theorem for `4 ≤ d(m)`.

## Source correspondence

* Section 4.1 (`\label{numerical_experiments}`, `arXiv:2207.06552`):
  `integral_Ioi_add_half_rpow_sub_one_eq_truncationTailBound`, `integral_Ioi_lt_tsum_add_half_rpow`,
  `tsum_add_half_rpow_lt_integral_Ioi`, and `tsum_add_half_rpow_lt_truncationTailBound`.
* `\eqref{firstterm}` and `\eqref{error1}` (`arXiv:2207.06552`, Section 4.1):
  `norm_taylorRemainderTerm_card_div_eq`, `tsum_norm_leading_taylorRemainderTerm_le`,
  `tsum_norm_leading_taylorRemainderTerm_lt`, `norm_higherOrder_taylorRemainderTerm_le`,
  `norm_tsum_higherOrder_taylorRemainderTerm_div_le`, and `norm_riemannZeta_sub_partialSum_le`.
* `\eqref{error3}` (`arXiv:2207.06552`, Section 4.1): `truncationTailBound_criticalLine_eq`,
  `truncationTailBound_criticalLine_le`, and `rpow_inv_sub_half_self`.
* `\eqref{mainformula}`, `\eqref{zetaformula}`, Theorem `\ref{maintheorem}`, and Section 2.4
  (`arXiv:2207.06552`): `exists_akulaHiary_formula_of_four_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_06552

open scoped BigOperators Matrix Topology
open Filter MeasureTheory Set

/-! ### Improper integrals of `(m * x + m / 2) ^ (-p)` -/

private lemma hasDerivAt_antideriv_add_half_rpow {m : ℕ} {a p x : ℝ}
    (hm : 1 ≤ m) (hp : 1 < p) (ha : 0 < (m : ℝ) * a + (m : ℝ) / 2) (hx : x ∈ Set.Ici a) :
    HasDerivAt
      (fun t : ℝ ↦ -(((m : ℝ) * t + (m : ℝ) / 2) ^ (-(p - 1))) / ((m : ℝ) * (p - 1)))
      (((m : ℝ) * x + (m : ℝ) / 2) ^ (-p)) x := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hden : (m : ℝ) * (p - 1) ≠ 0 := (mul_pos hm0 hp1).ne'
  have hx' : a ≤ x := Set.mem_Ici.mp hx
  have hg_pos : 0 < (m : ℝ) * x + (m : ℝ) / 2 := by nlinarith
  have hg : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t + (m : ℝ) / 2) (m : ℝ) x := by
    simpa using (((hasDerivAt_id x).const_mul (m : ℝ)).add_const ((m : ℝ) / 2))
  have hpow : HasDerivAt (fun t : ℝ ↦ ((m : ℝ) * t + (m : ℝ) / 2) ^ (-(p - 1)))
      ((m : ℝ) * (-(p - 1)) * ((m : ℝ) * x + (m : ℝ) / 2) ^ (-(p - 1) - 1)) x :=
    hg.rpow_const (Or.inl hg_pos.ne')
  refine (hpow.neg.div_const ((m : ℝ) * (p - 1))).congr_deriv ?_
  have hexp : -(p - 1) - 1 = -p := by ring
  rw [hexp]
  have hmul : -((m : ℝ) * (-(p - 1)) * ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p)) =
      ((m : ℝ) * (p - 1)) * ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p) := by
    ring
  rw [hmul, mul_div_cancel_left₀ _ hden]

private lemma tendsto_antideriv_add_half_rpow_atTop {m : ℕ} {p : ℝ}
    (hm : 1 ≤ m) (hp : 1 < p) :
    Tendsto
      (fun t : ℝ ↦ -(((m : ℝ) * t + (m : ℝ) / 2) ^ (-(p - 1))) / ((m : ℝ) * (p - 1)))
      atTop (𝓝 0) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlin : Tendsto (fun t : ℝ ↦ (m : ℝ) * t + (m : ℝ) / 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop ((m : ℝ) / 2) (tendsto_id.const_mul_atTop hm0)
  have hrpow : Tendsto (fun t : ℝ ↦ ((m : ℝ) * t + (m : ℝ) / 2) ^ (-(p - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp1).comp hlin
  simpa using (hrpow.neg.div_const ((m : ℝ) * (p - 1)))

/-- Integrability of `x ↦ (m * x + m / 2) ^ (-p)` on `Set.Ioi a` for `1 ≤ m`, `1 < p`, and
`0 < m * a + m / 2`. -/
theorem integrableOn_Ioi_add_half_rpow {m : ℕ} {a p : ℝ}
    (hm : 1 ≤ m) (hp : 1 < p) (ha : 0 < (m : ℝ) * a + (m : ℝ) / 2) :
    IntegrableOn (fun x : ℝ ↦ ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p)) (Set.Ioi a) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx ↦ hasDerivAt_antideriv_add_half_rpow hm hp ha hx)
    (fun x hx ↦ ?_)
    (tendsto_antideriv_add_half_rpow_atTop hm hp)
  have hx' : a < x := Set.mem_Ioi.mp hx
  exact Real.rpow_nonneg (by nlinarith) (-p)

/-- Exact improper integral evaluation
`∫ x in Set.Ioi a, (m * x + m / 2) ^ (-p) = 1 / (m * (p - 1) * (m * a + m / 2) ^ (p - 1))`
for `1 ≤ m`, `1 < p`, and `0 < m * a + m / 2`. -/
theorem integral_Ioi_add_half_rpow_eq {m : ℕ} {a p : ℝ}
    (hm : 1 ≤ m) (hp : 1 < p) (ha : 0 < (m : ℝ) * a + (m : ℝ) / 2) :
    ∫ x in Set.Ioi a, ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p) =
      1 / ((m : ℝ) * (p - 1) * ((m : ℝ) * a + (m : ℝ) / 2) ^ (p - 1)) := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx ↦ hasDerivAt_antideriv_add_half_rpow hm hp ha hx)
    (integrableOn_Ioi_add_half_rpow hm hp ha)
    (tendsto_antideriv_add_half_rpow_atTop hm hp)
  rw [hftc, zero_sub, neg_div, neg_neg, Real.rpow_neg ha.le, div_eq_mul_inv, one_div,
    ← mul_inv_rev]

/-- Specialization of `integral_Ioi_add_half_rpow_eq` to `a = (N : ℝ) - 1` and
`p = s.re + d(m)` matching `truncationTailBound m s N`. -/
theorem integral_Ioi_add_half_rpow_sub_one_eq_truncationTailBound {m N : ℕ} {s : ℂ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    ∫ x in Set.Ioi ((N : ℝ) - 1),
        ((m : ℝ) * x + (m : ℝ) / 2) ^ (-(s.re + ((Nat.divisors m).card : ℝ))) =
      truncationTailBound m s N := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < (m : ℝ) * ((N : ℝ) - 1) + (m : ℝ) / 2 := by nlinarith
  have hp : 1 < s.re + ((Nat.divisors m).card : ℝ) := by linarith
  rw [integral_Ioi_add_half_rpow_eq hm hp ha, truncationTailBound_def]
  have hbase : (m : ℝ) * ((N : ℝ) - 1) + (m : ℝ) / 2 = (m : ℝ) * (N : ℝ) - (m : ℝ) / 2 := by ring
  rw [hbase]

/-! ### Strict integral-sum monotonicity bounds -/

/-- Strict monotonicity upper bound on a unit interval:
`∫ x in u..(u + 1), (m * x + m / 2) ^ (-p) < (m * u + m / 2) ^ (-p)`
for `1 ≤ m`, `0 < p`, and `0 < m * u + m / 2`. -/
theorem intervalIntegral_add_half_rpow_lt {m : ℕ} {u p : ℝ}
    (hm : 1 ≤ m) (hp : 0 < p) (hu : 0 < (m : ℝ) * u + (m : ℝ) / 2) :
    ∫ x in u..(u + 1), ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p) <
      ((m : ℝ) * u + (m : ℝ) / 2) ^ (-p) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcont : ContinuousOn (fun x : ℝ ↦ ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p)) (Set.Icc u (u + 1)) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).rpow_const
      fun x hx ↦ Or.inl (by dsimp; nlinarith [hx.1])
  have hlt :
      ∫ x in u..(u + 1), ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p) <
        ∫ _ in u..(u + 1), ((m : ℝ) * u + (m : ℝ) / 2) ^ (-p) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith) hcont continuousOn_const (fun x hx ↦ ?_) ⟨u + 1, ⟨by linarith, le_rfl⟩, ?_⟩
    · refine Real.rpow_le_rpow_of_nonpos hu (by nlinarith [hx.1]) (by linarith)
    · exact Real.rpow_lt_rpow_of_neg hu (by nlinarith) (by linarith)
  simpa using hlt

/-- Strict monotonicity lower bound on a unit interval:
`(m * (u + 1) + m / 2) ^ (-p) < ∫ x in u..(u + 1), (m * x + m / 2) ^ (-p)`
for `1 ≤ m`, `0 < p`, and `0 < m * u + m / 2`. -/
theorem add_half_rpow_succ_lt_intervalIntegral {m : ℕ} {u p : ℝ}
    (hm : 1 ≤ m) (hp : 0 < p) (hu : 0 < (m : ℝ) * u + (m : ℝ) / 2) :
    ((m : ℝ) * (u + 1) + (m : ℝ) / 2) ^ (-p) <
      ∫ x in u..(u + 1), ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcont : ContinuousOn (fun x : ℝ ↦ ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p)) (Set.Icc u (u + 1)) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).rpow_const
      fun x hx ↦ Or.inl (by dsimp; nlinarith [hx.1])
  have hlt :
      ∫ _ in u..(u + 1), ((m : ℝ) * (u + 1) + (m : ℝ) / 2) ^ (-p) <
        ∫ x in u..(u + 1), ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith) continuousOn_const hcont (fun x hx ↦ ?_) ⟨u, ⟨le_rfl, by linarith⟩, ?_⟩
    · have hx_pos : 0 < (m : ℝ) * x + (m : ℝ) / 2 := by nlinarith [hx.1]
      exact Real.rpow_le_rpow_of_nonpos hx_pos (by nlinarith [hx.2]) (by linarith)
    · exact Real.rpow_lt_rpow_of_neg hu (by nlinarith) (by linarith)
  simpa using hlt

private lemma hasSum_intervalIntegral_add_half_rpow {m : ℕ} {a p : ℝ}
    (hm : 1 ≤ m) (hp : 1 < p) (ha : 0 < (m : ℝ) * a + (m : ℝ) / 2) :
    HasSum
      (fun k : ℕ ↦
        ∫ x in (a + (k : ℝ))..(a + ((k + 1 : ℕ) : ℝ)),
          ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p))
      (∫ x in Set.Ioi a, ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p)) := by
  let f : ℝ → ℝ := fun x ↦ ((m : ℝ) * x + (m : ℝ) / 2) ^ (-p)
  let F : ℕ → ℝ := fun k ↦ ∫ x in (a + (k : ℝ))..(a + ((k + 1 : ℕ) : ℝ)), f x
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hf_int : IntegrableOn f (Set.Ioi a) := integrableOn_Ioi_add_half_rpow hm hp ha
  have hf_nonneg : ∀ x ∈ Set.Ioi a, 0 ≤ f x := fun x hx ↦
    Real.rpow_nonneg (by nlinarith [Set.mem_Ioi.mp hx]) (-p)
  have hinterval : ∀ k : ℕ, IntervalIntegrable f volume (a + (k : ℝ)) (a + ((k + 1 : ℕ) : ℝ)) := by
    intro k
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)]
    refine hf_int.mono_set fun x hx ↦ ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact lt_of_le_of_lt (by linarith) hx.1
  have hF_nonneg : ∀ k : ℕ, 0 ≤ F k := by
    intro k
    refine intervalIntegral.integral_nonneg (by push_cast; linarith) fun x hx ↦ ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact Real.rpow_nonneg (by nlinarith [hx.1]) (-p)
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, F k = ∫ x in a..(a + (K : ℝ)), f x := by
    intro K
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ a + (k : ℝ)) (n := K) (f := f) (μ := volume) fun k _ ↦ hinterval k
    simpa [F] using hsum
  have hbound : ∀ K : ℕ, ∑ k ∈ Finset.range K, F k ≤ ∫ x in Set.Ioi a, f x := by
    intro K
    rw [hpart K, intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) K])]
    refine setIntegral_mono_set hf_int ?_ Ioc_subset_Ioi_self.eventuallySubset
    exact ae_restrict_of_forall_mem measurableSet_Ioi hf_nonneg
  have hF_sum : Summable F := summable_of_sum_range_le hF_nonneg hbound
  have htend_top : Tendsto (fun K : ℕ ↦ a + (K : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, F k) atTop (𝓝 (∫ x in Set.Ioi a, f x)) :=
    (intervalIntegral_tendsto_integral_Ioi a hf_int htend_top).congr fun K ↦ (hpart K).symm
  exact (hF_sum.hasSum_iff_tendsto_nat).mpr htend

/-- Summability of the tail series
`∑' k : ℕ, ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(σ + d(m)))`
for `1 ≤ m`, `1 ≤ N`, and `2 - d(m) < σ`. -/
theorem summable_add_half_rpow_tail {m N : ℕ} {σ : ℝ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hσ : 2 - ((Nat.divisors m).card : ℝ) < σ) :
    Summable (fun k : ℕ ↦
      ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(σ + ((Nat.divisors m).card : ℝ)))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < (m : ℝ) * ((N : ℝ) - 1) + (m : ℝ) / 2 := by nlinarith
  have hp : 1 < σ + ((Nat.divisors m).card : ℝ) := by linarith
  have hsum := hasSum_intervalIntegral_add_half_rpow hm hp ha
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (by positivity) _) (fun k ↦ ?_)
    hsum.summable
  have hu : 0 < (m : ℝ) * (((N : ℝ) - 1) + (k : ℝ)) + (m : ℝ) / 2 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hlt := add_half_rpow_succ_lt_intervalIntegral hm (by linarith : 0 < σ +
    ((Nat.divisors m).card : ℝ)) hu
  have heq1 : ((N : ℝ) - 1) + (k : ℝ) + 1 = ((N + k : ℕ) : ℝ) := by push_cast; ring
  have heq2 : ((N : ℝ) - 1) + ((k + 1 : ℕ) : ℝ) = ((N : ℝ) - 1) + (k : ℝ) + 1 := by
    push_cast; ring
  rw [heq2]
  conv_lhs => rw [← heq1]
  exact hlt.le

/-- Lower integral bound
`∫ x in Set.Ioi (N : ℝ), (m * x + m / 2) ^ (-(σ + d(m))) < ∑' k, (m * (N + k) + m / 2) ^ ...`
for `1 ≤ m`, `1 ≤ N`, and `2 - d(m) < σ`. -/
theorem integral_Ioi_lt_tsum_add_half_rpow {m N : ℕ} {σ : ℝ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hσ : 2 - ((Nat.divisors m).card : ℝ) < σ) :
    ∫ x in Set.Ioi (N : ℝ),
        ((m : ℝ) * x + (m : ℝ) / 2) ^ (-(σ + ((Nat.divisors m).card : ℝ))) <
      ∑' k : ℕ,
        ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(σ + ((Nat.divisors m).card : ℝ))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : 0 < (m : ℝ) * (N : ℝ) + (m : ℝ) / 2 := by positivity
  have hp : 1 < σ + ((Nat.divisors m).card : ℝ) := by linarith
  have hF := hasSum_intervalIntegral_add_half_rpow hm hp ha
  have hg := (summable_add_half_rpow_tail hm hN hσ).hasSum
  have hle : ∀ k : ℕ,
      (∫ x in ((N : ℝ) + (k : ℝ))..((N : ℝ) + ((k + 1 : ℕ) : ℝ)),
        ((m : ℝ) * x + (m : ℝ) / 2) ^ (-(σ + ((Nat.divisors m).card : ℝ)))) <
      ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(σ + ((Nat.divisors m).card : ℝ))) := by
    intro k
    have hu : 0 < (m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2 := by positivity
    have hlt := intervalIntegral_add_half_rpow_lt hm
      (by linarith : 0 < σ + ((Nat.divisors m).card : ℝ)) hu
    have hL : (N : ℝ) + (k : ℝ) = ((N + k : ℕ) : ℝ) := by push_cast; ring
    have hR : (N : ℝ) + ((k + 1 : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    simpa only [hL, hR] using hlt
  exact hasSum_lt (fun k ↦ (hle k).le) (hle 0) hF hg

/-- Upper integral bound
`∑' k, (m * (N + k) + m / 2) ^ (-(σ + d(m))) < ∫ x in Set.Ioi ((N : ℝ) - 1), ...`
for `1 ≤ m`, `1 ≤ N`, and `2 - d(m) < σ`. -/
theorem tsum_add_half_rpow_lt_integral_Ioi {m N : ℕ} {σ : ℝ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hσ : 2 - ((Nat.divisors m).card : ℝ) < σ) :
    ∑' k : ℕ,
        ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(σ + ((Nat.divisors m).card : ℝ))) <
      ∫ x in Set.Ioi ((N : ℝ) - 1),
        ((m : ℝ) * x + (m : ℝ) / 2) ^ (-(σ + ((Nat.divisors m).card : ℝ))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < (m : ℝ) * ((N : ℝ) - 1) + (m : ℝ) / 2 := by nlinarith
  have hp : 1 < σ + ((Nat.divisors m).card : ℝ) := by linarith
  have hf := (summable_add_half_rpow_tail hm hN hσ).hasSum
  have hg := hasSum_intervalIntegral_add_half_rpow hm hp ha
  have hlt : ∀ k : ℕ,
      ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(σ + ((Nat.divisors m).card : ℝ))) <
      ∫ x in (((N : ℝ) - 1) + (k : ℝ))..(((N : ℝ) - 1) + ((k + 1 : ℕ) : ℝ)),
        ((m : ℝ) * x + (m : ℝ) / 2) ^ (-(σ + ((Nat.divisors m).card : ℝ))) := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hu : 0 < (m : ℝ) * (((N : ℝ) - 1) + (k : ℝ)) + (m : ℝ) / 2 := by nlinarith
    have hk := add_half_rpow_succ_lt_intervalIntegral hm
      (by linarith : 0 < σ + ((Nat.divisors m).card : ℝ)) hu
    have heq1 : ((N : ℝ) - 1) + (k : ℝ) + 1 = ((N + k : ℕ) : ℝ) := by push_cast; ring
    have heq2 : ((N : ℝ) - 1) + ((k + 1 : ℕ) : ℝ) = ((N : ℝ) - 1) + (k : ℝ) + 1 := by
      push_cast; ring
    rw [heq2]
    conv_lhs => rw [← heq1]
    exact hk
  exact hasSum_lt (fun k ↦ (hlt k).le) (hlt 0) hf hg

/-- Strict upper bound on the tail sum by `truncationTailBound m s N` for `1 ≤ m`, `1 ≤ N`, and
`2 - d(m) < s.re`. -/
theorem tsum_add_half_rpow_lt_truncationTailBound {m N : ℕ} {s : ℂ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    ∑' k : ℕ,
        ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(s.re + ((Nat.divisors m).card : ℝ))) <
      truncationTailBound m s N :=
  (tsum_add_half_rpow_lt_integral_Ioi hm hN hs).trans_eq
    (integral_Ioi_add_half_rpow_sub_one_eq_truncationTailBound hm hN hs)

/-! ### Leading-term truncation error estimate -/

/-- Exact norm factorization of the leading Taylor term
`taylorRemainderTerm m b s (N + k) d(m) / divisorDirichletPoly m a s`. -/
theorem norm_taylorRemainderTerm_card_div_eq {m : ℕ} (b : Fin m → ℂ)
    (a : Fin (Nat.divisors m).card → ℂ) (s : ℂ) (N k : ℕ) (hm : 1 ≤ m) :
    ‖taylorRemainderTerm m b s (N + k) (Nat.divisors m).card / divisorDirichletPoly m a s‖ =
      ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(s.re + ((Nat.divisors m).card : ℝ))) *
        ‖(∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
            ((Nat.divisors m).card.factorial : ℂ) *
          ((∑ j : Fin m, b j * ((j.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card) /
            divisorDirichletPoly m a s)‖ := by
  set A : ℝ := (m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hA_pos : 0 < A := by positivity
  have hnorm_cpow :
      ‖((A : ℝ) : ℂ) ^ (s + ((Nat.divisors m).card : ℂ))‖ =
        A ^ (s.re + ((Nat.divisors m).card : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hA_pos]
    simp
  have hnorm_coeff :
      ‖taylorCoeff s (Nat.divisors m).card‖ =
        ‖(∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
          ((Nat.divisors m).card.factorial : ℂ)‖ := by
    rw [taylorCoeff_def, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      norm_div, one_div, inv_mul_eq_div]
  rw [taylorRemainderTerm_card_eq, norm_div, norm_mul, norm_div, hnorm_cpow, hnorm_coeff,
    div_eq_mul_inv (‖(∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
      ((Nat.divisors m).card.factorial : ℂ)‖), ← Real.rpow_neg hA_pos.le]
  simp only [div_eq_mul_inv, norm_mul, norm_inv]
  ring

/-- Summability of the norms of the leading Taylor terms
`taylorRemainderTerm m b s (N + k) d(m) / divisorDirichletPoly m a s` for `1 ≤ m`, `1 ≤ N`, and
`2 - d(m) < s.re`. -/
theorem summable_norm_leading_taylorRemainderTerm {m N : ℕ} (b : Fin m → ℂ)
    (a : Fin (Nat.divisors m).card → ℂ) {s : ℂ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    Summable (fun k : ℕ ↦
      ‖taylorRemainderTerm m b s (N + k) (Nat.divisors m).card / divisorDirichletPoly m a s‖) := by
  simp_rw [norm_taylorRemainderTerm_card_div_eq b a s N _ hm]
  exact (summable_add_half_rpow_tail hm hN hs).mul_right _

/-- Truncation error upper bound for the leading Taylor term series in terms of
`truncationTailBound m s N`. -/
theorem tsum_norm_leading_taylorRemainderTerm_le {m N : ℕ} (b : Fin m → ℂ)
    (a : Fin (Nat.divisors m).card → ℂ) {s : ℂ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    ∑' k : ℕ,
        ‖taylorRemainderTerm m b s (N + k) (Nat.divisors m).card / divisorDirichletPoly m a s‖ ≤
      truncationTailBound m s N *
        ‖(∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
            ((Nat.divisors m).card.factorial : ℂ) *
          ((∑ j : Fin m, b j * ((j.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card) /
            divisorDirichletPoly m a s)‖ := by
  simp_rw [norm_taylorRemainderTerm_card_div_eq b a s N _ hm, tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (tsum_add_half_rpow_lt_truncationTailBound hm hN hs).le
    (norm_nonneg _)

/-- Strict truncation error bound for the leading Taylor term series whenever the constant factor is
nonzero. -/
theorem tsum_norm_leading_taylorRemainderTerm_lt {m N : ℕ} {b : Fin m → ℂ}
    {a : Fin (Nat.divisors m).card → ℂ} {s : ℂ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re)
    (hfac :
      (∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
          ((Nat.divisors m).card.factorial : ℂ) *
        ((∑ j : Fin m, b j * ((j.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card) /
          divisorDirichletPoly m a s) ≠ 0) :
    ∑' k : ℕ,
        ‖taylorRemainderTerm m b s (N + k) (Nat.divisors m).card / divisorDirichletPoly m a s‖ <
      truncationTailBound m s N *
        ‖(∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
            ((Nat.divisors m).card.factorial : ℂ) *
          ((∑ j : Fin m, b j * ((j.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card) /
            divisorDirichletPoly m a s)‖ := by
  simp_rw [norm_taylorRemainderTerm_card_div_eq b a s N _ hm, tsum_mul_right]
  exact mul_lt_mul_of_pos_right (tsum_add_half_rpow_lt_truncationTailBound hm hN hs)
    (norm_pos_iff.mpr hfac)

/-- Norm bound on the complex sum of the leading Taylor terms in terms of
`truncationTailBound m s N`. -/
theorem norm_tsum_leading_taylorRemainderTerm_le {m N : ℕ} (b : Fin m → ℂ)
    (a : Fin (Nat.divisors m).card → ℂ) {s : ℂ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    ‖∑' k : ℕ,
        taylorRemainderTerm m b s (N + k) (Nat.divisors m).card / divisorDirichletPoly m a s‖ ≤
      truncationTailBound m s N *
        ‖(∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
            ((Nat.divisors m).card.factorial : ℂ) *
          ((∑ j : Fin m, b j * ((j.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card) /
            divisorDirichletPoly m a s)‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_leading_taylorRemainderTerm b a hm hN hs)).trans
    (tsum_norm_leading_taylorRemainderTerm_le b a hm hN hs)

/-- Exact truncation remainder formula expressing `ζ(s)` minus the `N`-term partial sum of
`akulaHiarySeries` as the tail series divided by `divisorDirichletPoly m a s`. -/
theorem riemannZeta_sub_partialSum_eq {m : ℕ} {a : Fin (Nat.divisors m).card → ℂ} {s : ℂ}
    (hm : 1 ≤ m) (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0)
    (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) (hs1 : s ≠ 1)
    (hpoly : divisorDirichletPoly m a s ≠ 0) (N : ℕ) :
    riemannZeta s -
        (∑ n ∈ Finset.range N, innerBlockSum m (divisorWeightsVec m a) s n) /
          divisorDirichletPoly m a s =
      (∑' k : ℕ, innerBlockSum m (divisorWeightsVec m a) s (N + k)) /
        divisorDirichletPoly m a s := by
  have hb : VanishesLowMoments m (divisorWeightsVec m a) :=
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero ha
  rw [riemannZeta_eq_akulaHiarySeries_div hm ha hs hs1 hpoly, akulaHiarySeries_def,
    ← (summable_innerBlockSum hm hb hs).sum_add_tsum_nat_add N, add_div, add_sub_cancel_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [Nat.add_comm]

/-- Summability of the leading Taylor terms `taylorRemainderTerm m b s (N + k) d(m)` for
`1 ≤ m`, `1 ≤ N`, and `2 - d(m) < s.re`. -/
theorem summable_leading_taylorRemainderTerm {m N : ℕ} (b : Fin m → ℂ) {s : ℂ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    Summable (fun k : ℕ ↦ taylorRemainderTerm m b s (N + k) (Nat.divisors m).card) := by
  refine Summable.of_norm ?_
  have hnorm : ∀ k : ℕ,
      ‖taylorRemainderTerm m b s (N + k) (Nat.divisors m).card‖ =
        ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(s.re + ((Nat.divisors m).card : ℝ))) *
          ‖taylorCoeff s (Nat.divisors m).card *
            ∑ j : Fin m, b j * ((j.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card‖ := by
    intro k
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hA_pos : 0 < (m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2 := by positivity
    rw [taylorRemainderTerm_card_eq, norm_mul, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos hA_pos, div_eq_mul_inv,
      ← Real.rpow_neg hA_pos.le, norm_mul]
    simp only [Complex.add_re, Complex.natCast_re]
    ring
  simp_rw [hnorm]
  exact (summable_add_half_rpow_tail hm hN hs).mul_right _

/-- Exact decomposition of the `N`-term truncation remainder into the leading Taylor term sum
plus the higher-order Taylor remainder when `1 ≤ m`, `3 ≤ N`, `A *ᵥ a = 0`, `2 - d(m) < s.re`,
`s ≠ 1`, and `divisorDirichletPoly m a s ≠ 0`. -/
theorem riemannZeta_sub_partialSum_eq_leading_add_higher {m N : ℕ}
    {a : Fin (Nat.divisors m).card → ℂ} {s : ℂ}
    (hm : 1 ≤ m) (hN : 3 ≤ N) (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0)
    (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) (hs1 : s ≠ 1)
    (hpoly : divisorDirichletPoly m a s ≠ 0) :
    riemannZeta s -
        (∑ n ∈ Finset.range N, innerBlockSum m (divisorWeightsVec m a) s n) /
          divisorDirichletPoly m a s =
      (∑' k : ℕ,
        taylorRemainderTerm m (divisorWeightsVec m a) s (N + k) (Nat.divisors m).card /
          divisorDirichletPoly m a s) +
      (∑' k : ℕ,
        (∑' l : ℕ,
          taylorRemainderTerm m (divisorWeightsVec m a) s (N + k)
            (l + 1 + (Nat.divisors m).card)) /
          divisorDirichletPoly m a s) := by
  have hb : VanishesLowMoments m (divisorWeightsVec m a) :=
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero ha
  have hN1 : 1 ≤ N := by omega
  have hsum_block : Summable (fun k : ℕ ↦ innerBlockSum m (divisorWeightsVec m a) s (N + k)) := by
    have h := (summable_nat_add_iff N).mpr (summable_innerBlockSum hm hb hs)
    refine h.congr fun k ↦ ?_
    rw [Nat.add_comm]
  have hsum_lead :
      Summable (fun k : ℕ ↦
        taylorRemainderTerm m (divisorWeightsVec m a) s (N + k) (Nat.divisors m).card) :=
    summable_leading_taylorRemainderTerm (divisorWeightsVec m a) hm hN1 hs
  have hsplit : ∀ k : ℕ,
      innerBlockSum m (divisorWeightsVec m a) s (N + k) =
        taylorRemainderTerm m (divisorWeightsVec m a) s (N + k) (Nat.divisors m).card +
          ∑' l : ℕ, taylorRemainderTerm m (divisorWeightsVec m a) s (N + k)
            (l + 1 + (Nat.divisors m).card) := by
    intro k
    rw [innerBlockSum_eq_first_nonzero_add s hm (by omega : 3 ≤ N + k) hb,
      taylorRemainderTerm_card_eq]
  have hsum_higher :
      Summable (fun k : ℕ ↦
        ∑' l : ℕ, taylorRemainderTerm m (divisorWeightsVec m a) s (N + k)
          (l + 1 + (Nat.divisors m).card)) := by
    have hdiff : (fun k : ℕ ↦
        innerBlockSum m (divisorWeightsVec m a) s (N + k) -
          taylorRemainderTerm m (divisorWeightsVec m a) s (N + k) (Nat.divisors m).card) =
        fun k : ℕ ↦ ∑' l : ℕ, taylorRemainderTerm m (divisorWeightsVec m a) s (N + k)
          (l + 1 + (Nat.divisors m).card) := by
      ext k
      rw [hsplit k, add_sub_cancel_left]
    rw [← hdiff]
    exact hsum_block.sub hsum_lead
  rw [riemannZeta_sub_partialSum_eq hm ha hs hs1 hpoly N]
  have htsum_eq :
      (∑' k : ℕ, innerBlockSum m (divisorWeightsVec m a) s (N + k)) =
        (∑' k : ℕ,
          taylorRemainderTerm m (divisorWeightsVec m a) s (N + k) (Nat.divisors m).card) +
        (∑' k : ℕ, ∑' l : ℕ,
          taylorRemainderTerm m (divisorWeightsVec m a) s (N + k)
            (l + 1 + (Nat.divisors m).card)) := by
    rw [← hsum_lead.tsum_add hsum_higher]
    exact tsum_congr hsplit
  rw [htsum_eq, add_div]
  simp only [div_eq_mul_inv, tsum_mul_right]

/-! ### Higher-order Taylor remainder and full truncation error estimates -/

private lemma norm_taylorRemainderSum_le {m : ℕ} (b : Fin m → ℂ) (hm : 1 ≤ m) (l : ℕ) :
    ‖∑ r ∈ Finset.Icc (Nat.divisors m).card l,
      (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
        ∑ q : Fin m, b q * ((q.1 + 1 : ℕ) : ℂ) ^ r‖ ≤
      (∑ q : Fin m, ‖b q‖) * (3 / 4 : ℝ) ^ l * (2 * (m : ℝ)) ^ l := by
  set d : ℕ := (Nat.divisors m).card
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h1 :
      ‖∑ r ∈ Finset.Icc d l,
        (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
          ∑ q : Fin m, b q * ((q.1 + 1 : ℕ) : ℂ) ^ r‖ ≤
      ∑ r ∈ Finset.Icc d l,
        (Nat.choose l r : ℝ) * ((m : ℝ) / 2) ^ (l - r) *
          ∑ q : Fin m, ‖b q‖ * ((q.1 + 1 : ℕ) : ℝ) ^ r := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_div, norm_neg,
      Complex.norm_natCast, Complex.norm_ofNat]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
  have h2 :
      ∑ r ∈ Finset.Icc d l,
        (Nat.choose l r : ℝ) * ((m : ℝ) / 2) ^ (l - r) *
          ∑ q : Fin m, ‖b q‖ * ((q.1 + 1 : ℕ) : ℝ) ^ r ≤
      ∑ r ∈ Finset.range (l + 1),
        (Nat.choose l r : ℝ) * ((m : ℝ) / 2) ^ (l - r) *
          ∑ q : Fin m, ‖b q‖ * ((q.1 + 1 : ℕ) : ℝ) ^ r := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ ↦ by positivity)
    intro r hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
  have h3 :
      ∑ r ∈ Finset.range (l + 1),
        (Nat.choose l r : ℝ) * ((m : ℝ) / 2) ^ (l - r) *
          ∑ q : Fin m, ‖b q‖ * ((q.1 + 1 : ℕ) : ℝ) ^ r =
      ∑ q : Fin m, ‖b q‖ * (((q.1 + 1 : ℕ) : ℝ) + (m : ℝ) / 2) ^ l := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have h4 :
      ∑ q : Fin m, ‖b q‖ * (((q.1 + 1 : ℕ) : ℝ) + (m : ℝ) / 2) ^ l ≤
        ∑ q : Fin m, ‖b q‖ * ((3 / 4 : ℝ) * (2 * (m : ℝ))) ^ l := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine pow_le_pow_left₀ (by positivity) ?_ l
    have hq := add_half_div_two_mul_le hm (by omega : q.1 + 1 ≤ m)
    exact (div_le_iff₀ h2m).mp hq
  refine h1.trans (h2.trans (h3.trans_le (h4.trans_eq ?_)))
  rw [← Finset.sum_mul, mul_pow]
  ring

/-- Pointwise-in-`k` norm bound on the higher-order Taylor remainder
`∑' j : ℕ, taylorRemainderTerm m b s (N + k) (j + 1 + d(m))` for `1 ≤ m`, `3 ≤ N`, and
`2 - d(m) < s.re`. -/
theorem norm_higherOrder_taylorRemainderTerm_le {m N : ℕ} (b : Fin m → ℂ) {s : ℂ}
    (hm : 1 ≤ m) (hN : 3 ≤ N) (_hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) (k : ℕ) :
    ‖∑' j : ℕ, taylorRemainderTerm m b s (N + k) (j + 1 + (Nat.divisors m).card)‖ ≤
      ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^
          (-(s.re + ((Nat.divisors m).card : ℝ))) *
        ((2 * (m : ℝ)) ^ ((Nat.divisors m).card + 1) / ((m : ℝ) * (N : ℝ) + (m : ℝ) / 2)) *
        (∑ r : Fin m, ‖b r‖) *
        ∑' j : ℕ, ‖taylorCoeff s (j + 1 + (Nat.divisors m).card)‖ *
          (3 / 4 : ℝ) ^ (j + 1 + (Nat.divisors m).card) := by
  set d : ℕ := (Nat.divisors m).card
  set A : ℝ := (m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2
  set B : ℝ := (m : ℝ) * (N : ℝ) + (m : ℝ) / 2
  set S : ℝ := ∑ r : Fin m, ‖b r‖
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hB_pos : 0 < B := by positivity
  have hA_pos : 0 < A := by positivity
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2m_le_B : 2 * (m : ℝ) ≤ B := two_mul_le_add_half m hN
  have hB_le_A : B ≤ A := by
    dsimp [B, A]
    have hNk : (N : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N k
    nlinarith
  have h2m_le_A : 2 * (m : ℝ) ≤ A := h2m_le_B.trans hB_le_A
  set C : ℝ := A ^ (-(s.re + (d : ℝ))) * ((2 * (m : ℝ)) ^ (d + 1) / B) * S
  have hC_nonneg : 0 ≤ C := by positivity
  have hterm_le : ∀ j : ℕ,
      ‖taylorRemainderTerm m b s (N + k) (j + 1 + d)‖ ≤
        C * (‖taylorCoeff s (j + 1 + d)‖ * (3 / 4 : ℝ) ^ (j + 1 + d)) := by
    intro j
    set l : ℕ := j + 1 + d
    have hnorm_cpow : ‖(A : ℂ) ^ (s + (l : ℂ))‖ = A ^ (s.re + (l : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hA_pos]
      simp
    have hsum_le := norm_taylorRemainderSum_le b hm l
    have hA_split :
        A ^ (-(s.re + (l : ℝ))) = A ^ (-(s.re + (d : ℝ))) * (A ^ (j + 1))⁻¹ := by
      have hexp : -(s.re + (l : ℝ)) = -(s.re + (d : ℝ)) + -((j + 1 : ℕ) : ℝ) := by
        dsimp [l]
        push_cast
        ring
      rw [hexp, Real.rpow_add hA_pos]
      congr 1
      rw [Real.rpow_neg hA_pos.le, Real.rpow_natCast]
    have hratio_le : (2 * (m : ℝ)) ^ (j + 1) * (A ^ (j + 1))⁻¹ ≤ 2 * (m : ℝ) / B := by
      have hq_le : 2 * (m : ℝ) / A ≤ 1 := (div_le_one hA_pos).mpr h2m_le_A
      have hpow_le : (2 * (m : ℝ) / A) ^ j ≤ 1 := pow_le_one₀ (by positivity) hq_le
      have hhead_le : 2 * (m : ℝ) / A ≤ 2 * (m : ℝ) / B :=
        div_le_div_of_nonneg_left h2m.le hB_pos hB_le_A
      calc
        (2 * (m : ℝ)) ^ (j + 1) * (A ^ (j + 1))⁻¹
            = (2 * (m : ℝ) / A) * (2 * (m : ℝ) / A) ^ j := by
              rw [div_pow, pow_succ']
              ring
        _ ≤ (2 * (m : ℝ) / B) * 1 :=
              mul_le_mul hhead_le hpow_le (by positivity) (by positivity)
        _ = 2 * (m : ℝ) / B := mul_one _
    have h2m_pow :
        (2 * (m : ℝ)) ^ l = (2 * (m : ℝ)) ^ d * (2 * (m : ℝ)) ^ (j + 1) := by
      rw [show l = d + (j + 1) by omega, pow_add]
    have hcomb :
        A ^ (-(s.re + (l : ℝ))) * (2 * (m : ℝ)) ^ l ≤
          A ^ (-(s.re + (d : ℝ))) * ((2 * (m : ℝ)) ^ (d + 1) / B) := by
      rw [hA_split, h2m_pow]
      calc
        A ^ (-(s.re + (d : ℝ))) * (A ^ (j + 1))⁻¹ *
            ((2 * (m : ℝ)) ^ d * (2 * (m : ℝ)) ^ (j + 1))
            = A ^ (-(s.re + (d : ℝ))) *
                ((2 * (m : ℝ)) ^ d * ((2 * (m : ℝ)) ^ (j + 1) * (A ^ (j + 1))⁻¹)) := by ring
        _ ≤ A ^ (-(s.re + (d : ℝ))) * ((2 * (m : ℝ)) ^ d * (2 * (m : ℝ) / B)) := by
              gcongr
        _ = A ^ (-(s.re + (d : ℝ))) * ((2 * (m : ℝ)) ^ (d + 1) / B) := by
              rw [← mul_div_assoc, ← pow_succ]
    rw [taylorRemainderTerm_def, norm_mul, norm_div, hnorm_cpow]
    calc
      ‖taylorCoeff s l‖ / A ^ (s.re + (l : ℝ)) *
          ‖∑ r ∈ Finset.Icc d l,
            (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
              ∑ q : Fin m, b q * ((q.1 + 1 : ℕ) : ℂ) ^ r‖
          ≤ (‖taylorCoeff s l‖ * A ^ (-(s.re + (l : ℝ)))) *
              (S * (3 / 4 : ℝ) ^ l * (2 * (m : ℝ)) ^ l) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hA_pos.le]
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (A ^ (-(s.re + (l : ℝ))) * (2 * (m : ℝ)) ^ l) * S *
            (‖taylorCoeff s l‖ * (3 / 4 : ℝ) ^ l) := by ring
      _ ≤ (A ^ (-(s.re + (d : ℝ))) * ((2 * (m : ℝ)) ^ (d + 1) / B)) * S *
            (‖taylorCoeff s l‖ * (3 / 4 : ℝ) ^ l) := by
            gcongr
      _ = C * (‖taylorCoeff s l‖ * (3 / 4 : ℝ) ^ l) := rfl
  have hsum_coeff :
      Summable (fun j : ℕ ↦ ‖taylorCoeff s (j + 1 + d)‖ * (3 / 4 : ℝ) ^ (j + 1 + d)) := by
    have h := (summable_nat_add_iff (d + 1)).mpr
      (summable_norm_taylorCoeff_mul_three_fourths_pow s)
    refine h.congr fun j ↦ ?_
    rw [show j + (d + 1) = j + 1 + d by omega]
  have hsum_maj :
      Summable (fun j : ℕ ↦ C * (‖taylorCoeff s (j + 1 + d)‖ * (3 / 4 : ℝ) ^ (j + 1 + d))) :=
    hsum_coeff.mul_left C
  have hsum_norm :
      Summable (fun j : ℕ ↦ ‖taylorRemainderTerm m b s (N + k) (j + 1 + d)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_maj
  calc
    ‖∑' j : ℕ, taylorRemainderTerm m b s (N + k) (j + 1 + d)‖
        ≤ ∑' j : ℕ, ‖taylorRemainderTerm m b s (N + k) (j + 1 + d)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, C * (‖taylorCoeff s (j + 1 + d)‖ * (3 / 4 : ℝ) ^ (j + 1 + d)) :=
          hsum_norm.tsum_le_tsum hterm_le hsum_maj
    _ = C * ∑' j : ℕ, ‖taylorCoeff s (j + 1 + d)‖ * (3 / 4 : ℝ) ^ (j + 1 + d) :=
          tsum_mul_left

/-- Tail norm bound on the higher-order Taylor remainder series divided by
`divisorDirichletPoly m a s` in terms of `truncationTailBound m s N`. -/
theorem norm_tsum_higherOrder_taylorRemainderTerm_div_le {m N : ℕ} (b : Fin m → ℂ)
    (a : Fin (Nat.divisors m).card → ℂ) {s : ℂ}
    (hm : 1 ≤ m) (hN : 3 ≤ N) (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    ‖∑' k : ℕ,
        (∑' j : ℕ, taylorRemainderTerm m b s (N + k) (j + 1 + (Nat.divisors m).card)) /
          divisorDirichletPoly m a s‖ ≤
      truncationTailBound m s N *
        ((2 * (m : ℝ)) ^ ((Nat.divisors m).card + 1) / ((m : ℝ) * (N : ℝ) + (m : ℝ) / 2)) *
        ((∑ r : Fin m, ‖b r‖) / ‖divisorDirichletPoly m a s‖) *
        ∑' j : ℕ, ‖taylorCoeff s (j + 1 + (Nat.divisors m).card)‖ *
          (3 / 4 : ℝ) ^ (j + 1 + (Nat.divisors m).card) := by
  let d : ℕ := (Nat.divisors m).card
  let M : ℝ :=
    ((2 * (m : ℝ)) ^ (d + 1) / ((m : ℝ) * (N : ℝ) + (m : ℝ) / 2)) *
      ((∑ r : Fin m, ‖b r‖) / ‖divisorDirichletPoly m a s‖) *
      ∑' j : ℕ, ‖taylorCoeff s (j + 1 + d)‖ * (3 / 4 : ℝ) ^ (j + 1 + d)
  have hM_nonneg : 0 ≤ M := by
    refine mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)))
      (tsum_nonneg fun _ ↦ by positivity)
  have hterm_le : ∀ k : ℕ,
      ‖(∑' j : ℕ, taylorRemainderTerm m b s (N + k) (j + 1 + d)) /
          divisorDirichletPoly m a s‖ ≤
        ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(s.re + (d : ℝ))) * M := by
    intro k
    rw [norm_div]
    have hk := norm_higherOrder_taylorRemainderTerm_le b hm hN hs k
    have hdiv := div_le_div_of_nonneg_right hk (norm_nonneg (divisorDirichletPoly m a s))
    refine hdiv.trans_eq ?_
    dsimp [M, d]
    ring
  have hN1 : 1 ≤ N := by omega
  have hsum_tail := summable_add_half_rpow_tail hm hN1 hs
  have hsum_maj := hsum_tail.mul_right M
  have hsum_norm :
      Summable (fun k : ℕ ↦
        ‖(∑' j : ℕ, taylorRemainderTerm m b s (N + k) (j + 1 + d)) /
          divisorDirichletPoly m a s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_maj
  calc
    ‖∑' k : ℕ,
        (∑' j : ℕ, taylorRemainderTerm m b s (N + k) (j + 1 + d)) /
          divisorDirichletPoly m a s‖
        ≤ ∑' k : ℕ,
            ‖(∑' j : ℕ, taylorRemainderTerm m b s (N + k) (j + 1 + d)) /
              divisorDirichletPoly m a s‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ,
          ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(s.re + (d : ℝ))) * M :=
          hsum_norm.tsum_le_tsum hterm_le hsum_maj
    _ = (∑' k : ℕ,
          ((m : ℝ) * ((N + k : ℕ) : ℝ) + (m : ℝ) / 2) ^ (-(s.re + (d : ℝ)))) * M :=
          tsum_mul_right
    _ ≤ truncationTailBound m s N * M :=
          mul_le_mul_of_nonneg_right
            (tsum_add_half_rpow_lt_truncationTailBound hm hN1 hs).le hM_nonneg
    _ = truncationTailBound m s N *
          ((2 * (m : ℝ)) ^ (d + 1) / ((m : ℝ) * (N : ℝ) + (m : ℝ) / 2)) *
          ((∑ r : Fin m, ‖b r‖) / ‖divisorDirichletPoly m a s‖) *
          ∑' j : ℕ, ‖taylorCoeff s (j + 1 + d)‖ * (3 / 4 : ℝ) ^ (j + 1 + d) := by
          dsimp [M]
          ring

/-- Full `N`-term truncation error upper bound (`\eqref{firstterm}` and `\eqref{error1}`,
Section 4.1) bounding `‖ζ(s) - Z_{m, N}(s) / ∑ a_j d_j^{-s}‖` by `truncationTailBound m s N`
times the sum of the leading-term and higher-order constants. -/
theorem norm_riemannZeta_sub_partialSum_le {m N : ℕ}
    {a : Fin (Nat.divisors m).card → ℂ} {s : ℂ}
    (hm : 1 ≤ m) (hN : 3 ≤ N) (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0)
    (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) (hs1 : s ≠ 1)
    (hpoly : divisorDirichletPoly m a s ≠ 0) :
    ‖riemannZeta s -
        (∑ n ∈ Finset.range N, innerBlockSum m (divisorWeightsVec m a) s n) /
          divisorDirichletPoly m a s‖ ≤
      truncationTailBound m s N *
        (‖(∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
            ((Nat.divisors m).card.factorial : ℂ) *
          ((∑ j : Fin m,
            divisorWeightsVec m a j * ((j.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card) /
            divisorDirichletPoly m a s)‖ +
         ((2 * (m : ℝ)) ^ ((Nat.divisors m).card + 1) / ((m : ℝ) * (N : ℝ) + (m : ℝ) / 2)) *
           ((∑ r : Fin m, ‖divisorWeightsVec m a r‖) / ‖divisorDirichletPoly m a s‖) *
           ∑' j : ℕ, ‖taylorCoeff s (j + 1 + (Nat.divisors m).card)‖ *
             (3 / 4 : ℝ) ^ (j + 1 + (Nat.divisors m).card)) := by
  have hN1 : 1 ≤ N := by omega
  rw [riemannZeta_sub_partialSum_eq_leading_add_higher hm hN ha hs hs1 hpoly]
  have hlead := norm_tsum_leading_taylorRemainderTerm_le (divisorWeightsVec m a) a hm hN1 hs
  have hhigh := norm_tsum_higherOrder_taylorRemainderTerm_div_le (divisorWeightsVec m a) a hm hN hs
  calc
    ‖(∑' k : ℕ,
        taylorRemainderTerm m (divisorWeightsVec m a) s (N + k) (Nat.divisors m).card /
          divisorDirichletPoly m a s) +
      (∑' k : ℕ,
        (∑' l : ℕ,
          taylorRemainderTerm m (divisorWeightsVec m a) s (N + k)
            (l + 1 + (Nat.divisors m).card)) /
          divisorDirichletPoly m a s)‖
        ≤ ‖∑' k : ℕ,
            taylorRemainderTerm m (divisorWeightsVec m a) s (N + k) (Nat.divisors m).card /
              divisorDirichletPoly m a s‖ +
          ‖∑' k : ℕ,
            (∑' l : ℕ,
              taylorRemainderTerm m (divisorWeightsVec m a) s (N + k)
                (l + 1 + (Nat.divisors m).card)) /
              divisorDirichletPoly m a s‖ :=
          norm_add_le _ _
    _ ≤ truncationTailBound m s N *
          ‖(∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
              ((Nat.divisors m).card.factorial : ℂ) *
            ((∑ j : Fin m,
              divisorWeightsVec m a j * ((j.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card) /
              divisorDirichletPoly m a s)‖ +
        truncationTailBound m s N *
          ((2 * (m : ℝ)) ^ ((Nat.divisors m).card + 1) / ((m : ℝ) * (N : ℝ) + (m : ℝ) / 2)) *
          ((∑ r : Fin m, ‖divisorWeightsVec m a r‖) / ‖divisorDirichletPoly m a s‖) *
          ∑' j : ℕ, ‖taylorCoeff s (j + 1 + (Nat.divisors m).card)‖ *
            (3 / 4 : ℝ) ^ (j + 1 + (Nat.divisors m).card) :=
          add_le_add hlead hhigh
    _ = truncationTailBound m s N *
          (‖(∏ u ∈ Finset.range (Nat.divisors m).card, (s + (u : ℂ))) /
              ((Nat.divisors m).card.factorial : ℂ) *
            ((∑ j : Fin m,
              divisorWeightsVec m a j * ((j.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card) /
              divisorDirichletPoly m a s)‖ +
           ((2 * (m : ℝ)) ^ ((Nat.divisors m).card + 1) / ((m : ℝ) * (N : ℝ) + (m : ℝ) / 2)) *
             ((∑ r : Fin m, ‖divisorWeightsVec m a r‖) / ‖divisorDirichletPoly m a s‖) *
             ∑' j : ℕ, ‖taylorCoeff s (j + 1 + (Nat.divisors m).card)‖ *
               (3 / 4 : ℝ) ^ (j + 1 + (Nat.divisors m).card)) := by
          ring

/-! ### Critical-line specialization and scaling exponent -/

/-- Critical-line (`s.re = 1 / 2`) specialization of `truncationTailBound m s N`
(`\eqref{error3}`, Section 4.1). -/
theorem truncationTailBound_criticalLine_eq {m N : ℕ} {s : ℂ} (hs : s.re = 1 / 2) :
    truncationTailBound m s N =
      1 / ((m : ℝ) * (((Nat.divisors m).card : ℝ) - 1 / 2) *
        ((m : ℝ) * (N : ℝ) - (m : ℝ) / 2) ^ (((Nat.divisors m).card : ℝ) - 1 / 2)) := by
  rw [truncationTailBound_def, hs]
  have hexp : (1 / 2 : ℝ) + ((Nat.divisors m).card : ℝ) - 1 =
      ((Nat.divisors m).card : ℝ) - 1 / 2 := by ring
  rw [hexp]

/-- Critical-line (`s.re = 1 / 2`) upper bound on `truncationTailBound m s N` when `1 ≤ m`,
`1 ≤ N`, and `2 ≤ d(m)`. -/
theorem truncationTailBound_criticalLine_le {m N : ℕ} {s : ℂ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hd : 2 ≤ (Nat.divisors m).card) (hs : s.re = 1 / 2) :
    truncationTailBound m s N ≤
      1 / ((m : ℝ) *
        ((m : ℝ) * (N : ℝ) - (m : ℝ) / 2) ^ (((Nat.divisors m).card : ℝ) - 1 / 2)) := by
  rw [truncationTailBound_criticalLine_eq hs]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd2 : (2 : ℝ) ≤ ((Nat.divisors m).card : ℝ) := by exact_mod_cast hd
  have hbase : 0 < (m : ℝ) * (N : ℝ) - (m : ℝ) / 2 := by nlinarith
  have hpow : 0 < ((m : ℝ) * (N : ℝ) - (m : ℝ) / 2) ^ (((Nat.divisors m).card : ℝ) - 1 / 2) :=
    Real.rpow_pos_of_pos hbase _
  have hden_pos :
      0 < (m : ℝ) * ((m : ℝ) * (N : ℝ) - (m : ℝ) / 2) ^ (((Nat.divisors m).card : ℝ) - 1 / 2) :=
    mul_pos hm0 hpow
  have hden_le :
      (m : ℝ) * ((m : ℝ) * (N : ℝ) - (m : ℝ) / 2) ^ (((Nat.divisors m).card : ℝ) - 1 / 2) ≤
        (m : ℝ) * (((Nat.divisors m).card : ℝ) - 1 / 2) *
          ((m : ℝ) * (N : ℝ) - (m : ℝ) / 2) ^ (((Nat.divisors m).card : ℝ) - 1 / 2) := by
    have h1 : (1 : ℝ) ≤ ((Nat.divisors m).card : ℝ) - 1 / 2 := by linarith
    nlinarith
  exact one_div_le_one_div_of_le hden_pos hden_le

/-- Scaling exponent identity `\kappa^{d(m) - 1/2} = \eta` for
`\kappa = \eta^{1 / (d(m) - 1/2)}` when `0 < \eta` and `2 ≤ d(m)` (Section 4.1). -/
theorem rpow_inv_sub_half_self {m : ℕ} {η : ℝ}
    (hη : 0 < η) (hd : 2 ≤ (Nat.divisors m).card) :
    (η ^ (1 / (((Nat.divisors m).card : ℝ) - 1 / 2))) ^ (((Nat.divisors m).card : ℝ) - 1 / 2) =
      η := by
  have hd2 : (2 : ℝ) ≤ ((Nat.divisors m).card : ℝ) := by exact_mod_cast hd
  have hne : ((Nat.divisors m).card : ℝ) - 1 / 2 ≠ 0 := by linarith
  rw [← Real.rpow_mul hη.le, one_div_mul_cancel hne, Real.rpow_one]

/-! ### Unified main existence and analytic continuation theorem -/

/-- Main existence and analytic continuation theorem (`\eqref{mainformula}`, `\eqref{zetaformula}`,
Theorem `\ref{maintheorem}`, Section 2.4): for every `1 ≤ m` with `4 ≤ d(m)`, there exists a
nonzero coefficient vector `a` (with nonzero periodic weights `b = divisorWeightsVec m a`) such
that `Z_m(s)` is analytic on `{s : ℂ | 2 - d(m) < s.re}`, satisfies
`ζ(s) * divisorDirichletPoly m a s = Z_m(s)` away from `s = 1`, yields
`ζ(s) = Z_m(s) / divisorDirichletPoly m a s` wherever the denominator is nonzero, and has
nonvanishing denominator for all sufficiently large real `s`. -/
theorem exists_akulaHiary_formula_of_four_le {m : ℕ}
    (hm : 1 ≤ m) (hd : 4 ≤ (Nat.divisors m).card) :
    ∃ a : Fin (Nat.divisors m).card → ℂ,
      a ≠ 0 ∧ divisorWeightsVec m a ≠ 0 ∧
      akulaHiaryMatrix ℂ m *ᵥ a = 0 ∧
      VanishesLowMoments m (divisorWeightsVec m a) ∧
      AnalyticOnNhd ℂ (akulaHiarySeries m (divisorWeightsVec m a))
        {s : ℂ | 2 - ((Nat.divisors m).card : ℝ) < s.re} ∧
      (∀ s : ℂ, 2 - ((Nat.divisors m).card : ℝ) < s.re → s ≠ 1 →
        riemannZeta s * divisorDirichletPoly m a s =
          akulaHiarySeries m (divisorWeightsVec m a) s) ∧
      (∀ s : ℂ, 2 - ((Nat.divisors m).card : ℝ) < s.re →
        divisorDirichletPoly m a s ≠ 0 →
        riemannZeta s =
          akulaHiarySeries m (divisorWeightsVec m a) s / divisorDirichletPoly m a s) ∧
      (∃ σ₀ : ℝ, ∀ σ : ℝ, σ₀ ≤ σ →
        2 - ((Nat.divisors m).card : ℝ) < σ ∧ divisorDirichletPoly m a (σ : ℂ) ≠ 0) := by
  rcases exists_ne_zero_divisorWeightsVec_vanishesLowMoments_of_four_le (R := ℂ) hm hd with
    ⟨a, ha0, hb0, ha_mul, hb_van⟩
  refine ⟨a, ha0, hb0, ha_mul, hb_van, analyticOnNhd_akulaHiarySeries hm hb_van,
    fun s hs hs1 ↦ akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly hm ha_mul hs hs1,
    fun s hs hpoly ↦ ?_, ?_⟩
  · have hs1 : s ≠ 1 := by
      rintro rfl
      exact hpoly (divisorDirichletPoly_one_eq_zero hm ha_mul)
    exact riemannZeta_eq_akulaHiarySeries_div hm ha_mul hs hs1 hpoly
  · obtain ⟨σ₁, hσ₁⟩ := exists_forall_ge_divisorDirichletPoly_ne_zero hm ha0
    refine ⟨max σ₁ 2, fun σ hσ ↦ ⟨?_, hσ₁ σ ((le_max_left σ₁ 2).trans hσ)⟩⟩
    have hd4 : (4 : ℝ) ≤ ((Nat.divisors m).card : ℝ) := by exact_mod_cast hd
    have h2σ : (2 : ℝ) ≤ σ := (le_max_right σ₁ 2).trans hσ
    linarith

end Papers.arxiv_2207_06552
