module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Kalyabin, "Remainder in Modified
   Mertens Formula and Ramanujan Inequality", arXiv:2201.02663 (v1),
   https://arxiv.org/abs/2201.02663. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.Defs
public import Papers.arxiv_2201_02663.MainTheorem

import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup

/-!
# Prime-Reciprocal Corollary, Meissel–Mertens Identities, and Source Discrepancy Witnesses

This module formalizes Section 4, Remark 2 and the Corollary (`(4.2)`–`(4.6)`) of Gennadiy
Kalyabin, *Remainder in Modified Mertens Formula and Ramanujan Inequality* (`arXiv:2201.02663v1`),
together with concrete counterexamples backing the statement-discrepancy entries in
`README.md#formalization-notes`.

Section 4, Remark 3 (`(4.6)`–`(4.7)`) is explicitly announced in the source as unproved future work
(*"These results will be presented in the next author's papers"*) and is therefore outside the
proved theorems of `arXiv:2201.02663v1`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2201_02663`:
* Meissel–Mertens identities `(4.5)`–`(4.6)` (standard Lean axioms):
  `tendsto_meisselMertens_modified`,
  `meisselMertensConstant_eq_eulerMascheroni_sub_tsum_log_sub_inv`,
  `meisselMertensConstant_eq_eulerMascheroni_sub_double_tsum`,
  `sum_prime_recip_add_log_one_sub_isBigO`.
* Prime-reciprocal conditions `(4.2)`–`(4.4)`:
  `PrimeRecipUpperBound`, `PrimeRecipLowerBound`, `PrimeRecipSharpUpperBound`.
* Equivalences (under standard Lean axioms) with `RiemannHypothesis`:
  `riemannHypothesis_iff_primeRecipUpperBound`, `riemannHypothesis_iff_primeRecipLowerBound`.
* Full Section 4 Corollary (using `PaperLib.Nat.robinInequality_of_rh` via `MainTheorem`):
  `ramanujanInequality_iff_primeRecip_conditions`,
  `riemannHypothesis_iff_primeRecip_conditions`, `robinInequality_iff_primeRecip_conditions`.
* Compiled-source discrepancy witnesses (standard Lean axioms):
  `theta_two_lt_one`, `frequently_eulerMascheroni_lt_robinQuotient`,
  `eulerMascheroni_lt_robinQuotient_5042_lt_exp`, `extremalExp_extremalNu_succ_lt`.

## Source correspondence

* `arXiv:2201.02663v1`, Section 4, Remark 2 & Corollary `(4.2)`–`(4.6)`:
  `PrimeRecipUpperBound`, `PrimeRecipLowerBound`, `PrimeRecipSharpUpperBound`,
  `tendsto_meisselMertens_modified`,
  `meisselMertensConstant_eq_eulerMascheroni_sub_tsum_log_sub_inv`,
  `meisselMertensConstant_eq_eulerMascheroni_sub_double_tsum`,
  `sum_prime_recip_add_log_one_sub_isBigO`, `ramanujanInequality_iff_primeRecip_conditions`,
  `riemannHypothesis_iff_primeRecip_conditions`, `robinInequality_iff_primeRecip_conditions`.

## Formalization Notes

See `README.md#formalization-notes` for full details on:
1. Domain $x \ge 3$ of $\log\log\theta(x)$ vs. printed $x > 1$ in `(1.8)`–`(1.9)`
   (`theta_two_lt_one`).
2. Printed $G(N) > \gamma$ on line 187 vs. $G(N) > e^\gamma$
   (`frequently_eulerMascheroni_lt_robinQuotient`, `eulerMascheroni_lt_robinQuotient_5042_lt_exp`).
3. Printed $\alpha_\nu = \alpha_{\nu+1} = r$ on line 390 (`extremalExp_extremalNu_succ_lt`).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2201_02663

/-! ### Section 4 `(4.5)`–`(4.6)`: Meissel–Mertens Constant and Bridge -/

/-- Equation `(4.5)` (limit form):
$\lim_{k \to \infty} \bigl(\sum_{j=0}^k 1/p_j - \log\log\theta(p_k)\bigr) = B_1$. -/
theorem tendsto_meisselMertens_modified :
    Tendsto (fun k : ℕ ↦
      (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) -
        Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))))
      atTop (𝓝 EulerProduct.meisselMertensConstant) :=
  PaperLib.EulerProduct.tendsto_sum_one_div_nth_prime_sub_log_log_theta

/-- Equation `(4.5)` (prime-series form):
$B_1 = \gamma - \sum_p (\log(p/(p-1)) - 1/p)$. -/
theorem meisselMertensConstant_eq_eulerMascheroni_sub_tsum_log_sub_inv :
    EulerProduct.meisselMertensConstant =
      Real.eulerMascheroniConstant -
        ∑' p : Nat.Primes,
          (Real.log (((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1)) - 1 / ((p : ℕ) : ℝ)) := by
  rw [EulerProduct.meisselMertensConstant_eq_eulerMascheroni_add_tsum, sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun p ↦ ?_
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr p.prop.two_le
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
  have hinv : (1 - ((p : ℕ) : ℝ)⁻¹) = (((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1))⁻¹ := by
    field_simp [hp_pos.ne', hsub_pos.ne']
  rw [hinv, Real.log_inv, one_div]
  ring

/-- Equation `(4.5)` (double-series form):
$B_1 = \gamma - \sum_p \sum_{m=2}^\infty 1 / (m p^m)$. -/
theorem meisselMertensConstant_eq_eulerMascheroni_sub_double_tsum :
    EulerProduct.meisselMertensConstant =
      Real.eulerMascheroniConstant -
        ∑' p : Nat.Primes, ∑' m : ℕ,
          (1 : ℝ) / (((m + 2 : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (m + 2)) := by
  rw [meisselMertensConstant_eq_eulerMascheroni_sub_tsum_log_sub_inv]
  congr 1
  refine tsum_congr fun p ↦ ?_
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr p.prop.two_le
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
  have habs : |((p : ℕ) : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hp_pos)]
    exact inv_lt_one_iff₀.mpr (Or.inr (by linarith))
  have hmerc := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hlog_eq : -Real.log (1 - ((p : ℕ) : ℝ)⁻¹) =
      Real.log (((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1)) := by
    have hinv : (1 - ((p : ℕ) : ℝ)⁻¹) = (((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1))⁻¹ := by
      field_simp [hp_pos.ne', hsub_pos.ne']
    rw [hinv, Real.log_inv, neg_neg]
  rw [hlog_eq] at hmerc
  have hshift := (hasSum_nat_add_iff' 1).mpr hmerc
  simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one] at hshift
  rw [← one_div] at hshift
  refine hshift.tsum_eq.symm.trans ?_
  refine tsum_congr fun m ↦ ?_
  rw [one_div_pow, div_div]
  have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, mul_comm]

/-- Equation `(4.6)` of Section 4:
$\sum_{j=0}^k \bigl(1/p_j + \log(1 - 1/p_j)\bigr) = B_1 - \gamma + O(1/p_k)$. -/
theorem sum_prime_recip_add_log_one_sub_isBigO :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      |(∑ j ∈ Finset.range (k + 1),
          ((1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) +
            Real.log (1 - 1 / (Nat.nth Nat.Prime j : ℝ)))) -
        (EulerProduct.meisselMertensConstant - Real.eulerMascheroniConstant)| ≤
        C / (Nat.nth Nat.Prime k : ℝ) :=
  ⟨4, by norm_num, PaperLib.EulerProduct.abs_sum_one_div_add_log_one_sub_nth_prime_sub_le⟩

private lemma sum_prime_recip_sub_log_log_theta_eq (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) -
        (Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
          EulerProduct.meisselMertensConstant) =
      PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) +
        ((∑ j ∈ Finset.range (k + 1),
            ((1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) +
              Real.log (1 - 1 / (Nat.nth Nat.Prime j : ℝ)))) -
          (EulerProduct.meisselMertensConstant - Real.eulerMascheroniConstant)) := by
  rw [PaperLib.EulerProduct.modifiedMertensRem_def, PaperLib.EulerProduct.mertensLogSum_nth_prime]
  have hsum : ∑ j ∈ Finset.range (k + 1),
        ((1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) + Real.log (1 - 1 / (Nat.nth Nat.Prime j : ℝ))) =
      (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) -
        ∑ j ∈ Finset.range (k + 1),
          Real.log ((Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1)) := by
    rw [Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
      Nat.ofNat_le_cast.mpr (Nat.prime_nth_prime j).two_le
    have hinv : 1 - 1 / (Nat.nth Nat.Prime j : ℝ) =
        ((Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1))⁻¹ := by
      field_simp [(by linarith : (Nat.nth Nat.Prime j : ℝ) ≠ 0),
        (by linarith : (Nat.nth Nat.Prime j : ℝ) - 1 ≠ 0)]
    rw [hinv, Real.log_inv]
  rw [hsum]
  ring

/-! ### Section 4 `(4.2)`–`(4.4)`: Prime-Reciprocal Conditions and Corollary -/

/-- Condition `(4.2)` of Section 4 Corollary: for every $\varepsilon > 0$, eventually
$\sum_{j=0}^k 1/p_j < \log\log\theta(p_k) + B_1 + p_k^{-1/2 + \varepsilon}$. -/
def PrimeRecipUpperBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) <
      Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
        EulerProduct.meisselMertensConstant +
        (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε)

/-- Definitional unfolding of `PrimeRecipUpperBound`. -/
theorem primeRecipUpperBound_def :
    PrimeRecipUpperBound =
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) <
          Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
            EulerProduct.meisselMertensConstant +
            (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  rfl

/-- Logical characterization of `PrimeRecipUpperBound`. -/
@[simp, grind =]
theorem primeRecipUpperBound_iff :
    PrimeRecipUpperBound ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) <
          Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
            EulerProduct.meisselMertensConstant +
            (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  rfl

/-- Condition `(4.3)` of Section 4 Corollary: for every $\varepsilon > 0$, eventually
$\sum_{j=0}^k 1/p_j > \log\log\theta(p_k) + B_1 - p_k^{-1/2 + \varepsilon}$. -/
def PrimeRecipLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
        EulerProduct.meisselMertensConstant -
        (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) <
      ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)

/-- Definitional unfolding of `PrimeRecipLowerBound`. -/
theorem primeRecipLowerBound_def :
    PrimeRecipLowerBound =
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
            EulerProduct.meisselMertensConstant -
            (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) <
          ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) := by
  rfl

/-- Logical characterization of `PrimeRecipLowerBound`. -/
@[simp, grind =]
theorem primeRecipLowerBound_iff :
    PrimeRecipLowerBound ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
            EulerProduct.meisselMertensConstant -
            (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) <
          ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) := by
  rfl

/-- Condition `(4.4)` of Section 4 Corollary: there exists a finite constant $A_0 \in \mathbb{R}$
such that eventually
$\sum_{j=0}^k 1/p_j < \log\log\theta(p_k) + B_1 + A_0 / (\sqrt{p_k} \log p_k)$. -/
def PrimeRecipSharpUpperBound : Prop :=
  ∃ A₀ : ℝ, ∀ᶠ k : ℕ in atTop,
    (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) <
      Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
        EulerProduct.meisselMertensConstant +
        A₀ / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))

/-- Definitional unfolding of `PrimeRecipSharpUpperBound`. -/
theorem primeRecipSharpUpperBound_def :
    PrimeRecipSharpUpperBound =
      ∃ A₀ : ℝ, ∀ᶠ k : ℕ in atTop,
        (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) <
          Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
            EulerProduct.meisselMertensConstant +
            A₀ / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) := by
  rfl

/-- Logical characterization of `PrimeRecipSharpUpperBound`. -/
@[simp, grind =]
theorem primeRecipSharpUpperBound_iff :
    PrimeRecipSharpUpperBound ↔
      ∃ A₀ : ℝ, ∀ᶠ k : ℕ in atTop,
        (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) <
          Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) +
            EulerProduct.meisselMertensConstant +
            A₀ / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) := by
  rfl

private lemma tendsto_const_mul_nth_prime_rpow_neg {C a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ C * (Nat.nth Nat.Prime k : ℝ) ^ (-a)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_nth_prime_real
  simpa only [mul_zero] using tendsto_const_nhds.mul h1

private lemma tendsto_four_mul_nth_prime_rpow_sub {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ (4 : ℝ) * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) - ε))
      atTop (𝓝 0) := by
  have h := tendsto_const_mul_nth_prime_rpow_neg (C := 4) (a := (1 / 2 : ℝ) + ε) (by linarith)
  refine h.congr fun k ↦ ?_
  congr 2; ring

private lemma ereal_limsup_lt_top_iff_cor {α : Type*} {l : Filter α} {f : α → ℝ} :
    Filter.limsup (fun a ↦ (f a : EReal)) l < (⊤ : EReal) ↔
      ∃ M : ℝ, ∀ᶠ a in l, f a ≤ M := by
  constructor
  · intro hlt
    have hex : ∃ y : ℝ, Filter.limsup (fun a ↦ (f a : EReal)) l < (y : EReal) := by
      cases hlim : Filter.limsup (fun a ↦ (f a : EReal)) l using EReal.rec with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | top => rw [hlim] at hlt; exact absurd hlt (lt_irrefl _)
      | coe x => exact ⟨x + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    obtain ⟨y, hy⟩ := hex
    have hev : ∀ᶠ a in l, (f a : EReal) < (y : EReal) :=
      Filter.eventually_lt_of_limsup_lt hy
    exact ⟨y, hev.mono fun a ha ↦ (EReal.coe_lt_coe_iff.mp ha).le⟩
  · rintro ⟨M, hM⟩
    exact (Filter.limsup_le_of_le (by isBoundedDefault)
      (hM.mono fun a ha ↦ EReal.coe_le_coe_iff.mpr ha)).trans_lt (EReal.coe_lt_top M)

private lemma discreteUpperBound_iff_primeRecipUpperBound :
    DiscreteModifiedMertensUpperBound ↔ PrimeRecipUpperBound := by
  constructor
  · intro h ε hε
    obtain ⟨C, _, hbd⟩ := discreteModifiedMertensUpperBound_iff.mp h (ε / 2) (by positivity)
    have h1 := tendsto_const_mul_nth_prime_rpow_neg (C := C) (a := ε / 2) (by positivity)
    have h2 := tendsto_four_mul_nth_prime_rpow_sub hε
    filter_upwards [eventually_ge_atTop 1,
      h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk1 h1k h2k
    have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hpow_pos : 0 < (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
      Real.rpow_pos_of_pos hpk_pos _
    have hQ := hbd k hk1
    have herr :=
      (abs_le.mp (PaperLib.EulerProduct.abs_sum_one_div_add_log_one_sub_nth_prime_sub_le k)).2
    have hterm1 : C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2) <
        (1 / 2 : ℝ) * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      have hmul := mul_lt_mul_of_pos_right h1k hpow_pos
      rw [mul_assoc, ← Real.rpow_add hpk_pos] at hmul
      convert hmul using 2; congr 1; ring
    have hterm2 : 4 / (Nat.nth Nat.Prime k : ℝ) <
        (1 / 2 : ℝ) * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      have hmul := mul_lt_mul_of_pos_right h2k hpow_pos
      rw [mul_assoc, ← Real.rpow_add hpk_pos] at hmul
      have hrew : (4 : ℝ) *
            (Nat.nth Nat.Prime k : ℝ) ^ ((-(1 / 2 : ℝ) - ε) + (-(1 / 2 : ℝ) + ε)) =
          4 / (Nat.nth Nat.Prime k : ℝ) := by
        rw [show (-(1 / 2 : ℝ) - ε) + (-(1 / 2 : ℝ) + ε) = -1 by ring,
          Real.rpow_neg_one, div_eq_mul_inv]
      rwa [hrew] at hmul
    have hbr := sum_prime_recip_sub_log_log_theta_eq k
    linarith
  · intro h
    rw [discreteModifiedMertensUpperBound_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (h ε hε)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      ((tendsto_four_mul_nth_prime_rpow_sub hε).eventually (gt_mem_nhds zero_lt_one))
    set K : ℕ := max (max K₀ K₁) 1
    let g : ℕ → ℝ := fun j ↦
      |PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime j)| /
        (Nat.nth Nat.Prime j : ℝ) ^ (-(1 / 2 : ℝ) + ε)
    set B : ℝ := ∑ j ∈ Finset.range K, g j
    have hg_nn : ∀ j : ℕ, 0 ≤ g j := fun j ↦
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hg_nn j
    refine ⟨max 2 (B + 1), by positivity, fun k hk1 ↦ ?_⟩
    have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hpow_pos : 0 < (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
      Real.rpow_pos_of_pos hpk_pos _
    rcases lt_or_ge k K with hk_lt | hk_ge
    · have hsingle : g k ≤ B :=
        Finset.single_le_sum (fun j _ ↦ hg_nn j) (Finset.mem_range.mpr hk_lt)
      have hQ_le : PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) ≤
          B * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
        (le_abs_self _).trans ((div_le_iff₀ hpow_pos).mp hsingle)
      have hB_lt : B < max 2 (B + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact hQ_le.trans_lt (mul_lt_mul_of_pos_right hB_lt hpow_pos)
    · have hk_K₀ : K₀ ≤ k := ((le_max_left K₀ K₁).trans (le_max_left _ 1)).trans hk_ge
      have hk_K₁ : K₁ ≤ k := ((le_max_right K₀ K₁).trans (le_max_left _ 1)).trans hk_ge
      have hpr := hK₀ k hk_K₀
      have herr :=
        (abs_le.mp (PaperLib.EulerProduct.abs_sum_one_div_add_log_one_sub_nth_prime_sub_le k)).1
      have hterm2 : 4 / (Nat.nth Nat.Prime k : ℝ) <
          (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
        have hmul := mul_lt_mul_of_pos_right (hK₁ k hk_K₁) hpow_pos
        rw [one_mul, mul_assoc, ← Real.rpow_add hpk_pos] at hmul
        have hrew : (4 : ℝ) *
              (Nat.nth Nat.Prime k : ℝ) ^ ((-(1 / 2 : ℝ) - ε) + (-(1 / 2 : ℝ) + ε)) =
            4 / (Nat.nth Nat.Prime k : ℝ) := by
          rw [show (-(1 / 2 : ℝ) - ε) + (-(1 / 2 : ℝ) + ε) = -1 by ring,
            Real.rpow_neg_one, div_eq_mul_inv]
        rwa [hrew] at hmul
      have hbr := sum_prime_recip_sub_log_log_theta_eq k
      have h2_le : (2 : ℝ) ≤ max 2 (B + 1) := le_max_left _ _
      calc PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k)
          < 2 * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by linarith
        _ ≤ max 2 (B + 1) * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
            mul_le_mul_of_nonneg_right h2_le hpow_pos.le

private lemma discreteLowerBound_iff_primeRecipLowerBound :
    DiscreteModifiedMertensLowerBound ↔ PrimeRecipLowerBound := by
  constructor
  · intro h ε hε
    obtain ⟨C, _, hbd⟩ := discreteModifiedMertensLowerBound_iff.mp h (ε / 2) (by positivity)
    have h1 := tendsto_const_mul_nth_prime_rpow_neg (C := C) (a := ε / 2) (by positivity)
    have h2 := tendsto_four_mul_nth_prime_rpow_sub hε
    filter_upwards [eventually_ge_atTop 1,
      h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk1 h1k h2k
    have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hpow_pos : 0 < (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
      Real.rpow_pos_of_pos hpk_pos _
    have hQ := hbd k hk1
    have herr :=
      (abs_le.mp (PaperLib.EulerProduct.abs_sum_one_div_add_log_one_sub_nth_prime_sub_le k)).1
    have hterm1 : C * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε / 2) <
        (1 / 2 : ℝ) * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      have hmul := mul_lt_mul_of_pos_right h1k hpow_pos
      rw [mul_assoc, ← Real.rpow_add hpk_pos] at hmul
      convert hmul using 2; congr 1; ring
    have hterm2 : 4 / (Nat.nth Nat.Prime k : ℝ) <
        (1 / 2 : ℝ) * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      have hmul := mul_lt_mul_of_pos_right h2k hpow_pos
      rw [mul_assoc, ← Real.rpow_add hpk_pos] at hmul
      have hrew : (4 : ℝ) *
            (Nat.nth Nat.Prime k : ℝ) ^ ((-(1 / 2 : ℝ) - ε) + (-(1 / 2 : ℝ) + ε)) =
          4 / (Nat.nth Nat.Prime k : ℝ) := by
        rw [show (-(1 / 2 : ℝ) - ε) + (-(1 / 2 : ℝ) + ε) = -1 by ring,
          Real.rpow_neg_one, div_eq_mul_inv]
      rwa [hrew] at hmul
    have hbr := sum_prime_recip_sub_log_log_theta_eq k
    linarith
  · intro h
    rw [discreteModifiedMertensLowerBound_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (h ε hε)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      ((tendsto_four_mul_nth_prime_rpow_sub hε).eventually (gt_mem_nhds zero_lt_one))
    set K : ℕ := max (max K₀ K₁) 1
    let g : ℕ → ℝ := fun j ↦
      |PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime j)| /
        (Nat.nth Nat.Prime j : ℝ) ^ (-(1 / 2 : ℝ) + ε)
    set B : ℝ := ∑ j ∈ Finset.range K, g j
    have hg_nn : ∀ j : ℕ, 0 ≤ g j := fun j ↦
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hg_nn j
    refine ⟨max 2 (B + 1), by positivity, fun k hk1 ↦ ?_⟩
    have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hpow_pos : 0 < (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
      Real.rpow_pos_of_pos hpk_pos _
    rcases lt_or_ge k K with hk_lt | hk_ge
    · have hsingle : g k ≤ B :=
        Finset.single_le_sum (fun j _ ↦ hg_nn j) (Finset.mem_range.mpr hk_lt)
      have hQ_ge : -(B * (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ≤
          PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) := by
        have h := (div_le_iff₀ hpow_pos).mp hsingle
        linarith [neg_abs_le (PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k))]
      have hB_lt : B < max 2 (B + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hmul := mul_lt_mul_of_pos_right hB_lt hpow_pos
      linarith
    · have hk_K₀ : K₀ ≤ k := ((le_max_left K₀ K₁).trans (le_max_left _ 1)).trans hk_ge
      have hk_K₁ : K₁ ≤ k := ((le_max_right K₀ K₁).trans (le_max_left _ 1)).trans hk_ge
      have hpr := hK₀ k hk_K₀
      have herr :=
        (abs_le.mp (PaperLib.EulerProduct.abs_sum_one_div_add_log_one_sub_nth_prime_sub_le k)).2
      have hterm2 : 4 / (Nat.nth Nat.Prime k : ℝ) <
          (Nat.nth Nat.Prime k : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
        have hmul := mul_lt_mul_of_pos_right (hK₁ k hk_K₁) hpow_pos
        rw [one_mul, mul_assoc, ← Real.rpow_add hpk_pos] at hmul
        have hrew : (4 : ℝ) *
              (Nat.nth Nat.Prime k : ℝ) ^ ((-(1 / 2 : ℝ) - ε) + (-(1 / 2 : ℝ) + ε)) =
            4 / (Nat.nth Nat.Prime k : ℝ) := by
          rw [show (-(1 / 2 : ℝ) - ε) + (-(1 / 2 : ℝ) + ε) = -1 by ring,
            Real.rpow_neg_one, div_eq_mul_inv]
        rwa [hrew] at hmul
      have hbr := sum_prime_recip_sub_log_log_theta_eq k
      have h2_le : (2 : ℝ) ≤ max 2 (B + 1) := le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_right h2_le hpow_pos.le
      linarith

private lemma discreteLimsup_lt_top_iff_primeRecipSharpUpperBound :
    discreteModifiedMertensLimsup < (⊤ : EReal) ↔ PrimeRecipSharpUpperBound := by
  have hlog_div : Tendsto (fun k : ℕ ↦
      4 * Real.log (Nat.nth Nat.Prime k : ℝ) / Real.sqrt (Nat.nth Nat.Prime k : ℝ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h4 : Tendsto (fun x : ℝ ↦ 4 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h0
    refine (h4.comp tendsto_nth_prime_real).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.sqrt_eq_rpow]
    ring
  rw [discreteModifiedMertensLimsup_def, ereal_limsup_lt_top_iff_cor, primeRecipSharpUpperBound_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M + 1, ?_⟩
    filter_upwards [hM, hlog_div.eventually (gt_mem_nhds zero_lt_one)] with k hk h4k
    have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hsqrt_pos : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) := Real.sqrt_pos.mpr hpk_pos
    have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)
    have hden_pos : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) :=
      mul_pos hsqrt_pos hlog_pos
    have hQ_le : PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) ≤
        M / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) := by
      rw [le_div_iff₀ hden_pos]
      simpa only [modifiedMertensScaled_def, mul_assoc] using hk
    have herr :=
      (abs_le.mp (PaperLib.EulerProduct.abs_sum_one_div_add_log_one_sub_nth_prime_sub_le k)).2
    have h4_lt : 4 / (Nat.nth Nat.Prime k : ℝ) <
        1 / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) := by
      rw [div_lt_div_iff₀ hpk_pos hden_pos, one_mul]
      have hsq := Real.mul_self_sqrt hpk_pos.le
      have h4k' : 4 * Real.log (Nat.nth Nat.Prime k : ℝ) < Real.sqrt (Nat.nth Nat.Prime k : ℝ) := by
        simpa only [one_mul] using (div_lt_iff₀ hsqrt_pos).mp h4k
      nlinarith
    have hbr := sum_prime_recip_sub_log_log_theta_eq k
    have hadd_div : (M + 1) /
          (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) =
        M / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) +
          1 / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) :=
      add_div _ _ _
    linarith
  · rintro ⟨A₀, hA₀⟩
    refine ⟨A₀ + 1, ?_⟩
    filter_upwards [hA₀, hlog_div.eventually (gt_mem_nhds zero_lt_one)] with k hk h4k
    have hpk_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hsqrt_pos : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) := Real.sqrt_pos.mpr hpk_pos
    have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)
    have hden_pos : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) :=
      mul_pos hsqrt_pos hlog_pos
    have herr :=
      (abs_le.mp (PaperLib.EulerProduct.abs_sum_one_div_add_log_one_sub_nth_prime_sub_le k)).1
    have h4_lt : 4 / (Nat.nth Nat.Prime k : ℝ) <
        1 / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) := by
      rw [div_lt_div_iff₀ hpk_pos hden_pos, one_mul]
      have hsq := Real.mul_self_sqrt hpk_pos.le
      have h4k' : 4 * Real.log (Nat.nth Nat.Prime k : ℝ) < Real.sqrt (Nat.nth Nat.Prime k : ℝ) := by
        simpa only [one_mul] using (div_lt_iff₀ hsqrt_pos).mp h4k
      nlinarith
    have hbr := sum_prime_recip_sub_log_log_theta_eq k
    have hQ_lt : PaperLib.EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime k) <
        (A₀ + 1) / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) := by
      have hadd_div : (A₀ + 1) /
            (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) =
          A₀ / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) +
            1 / (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) :=
        add_div _ _ _
      linarith
    rw [modifiedMertensScaled_def, mul_assoc]
    exact ((lt_div_iff₀ hden_pos).mp hQ_lt).le

/-- Equivalence of `RiemannHypothesis` with prime-reciprocal upper bound `(4.2)`
(proved under standard Lean axioms). -/
theorem riemannHypothesis_iff_primeRecipUpperBound :
    RiemannHypothesis ↔ PrimeRecipUpperBound :=
  riemannHypothesis_iff_modifiedMertensUpperBound.trans
    (modifiedMertensUpperBound_iff_discrete.trans discreteUpperBound_iff_primeRecipUpperBound)

/-- Equivalence of `RiemannHypothesis` with prime-reciprocal lower bound `(4.3)`
(proved under standard Lean axioms). -/
theorem riemannHypothesis_iff_primeRecipLowerBound :
    RiemannHypothesis ↔ PrimeRecipLowerBound :=
  riemannHypothesis_iff_modifiedMertensLowerBound.trans
    (modifiedMertensLowerBound_iff_discrete.trans discreteLowerBound_iff_primeRecipLowerBound)

/-- **Corollary** of `arXiv:2201.02663v1` (Section 4, `(4.2)`–`(4.4)`): Ramanujan's inequality
`(1.6)` is equivalent to each of the three unilateral prime-reciprocal estimates `(4.2)`, `(4.3)`,
and `(4.4)`. -/
theorem ramanujanInequality_iff_primeRecip_conditions :
    (PaperLib.Nat.RamanujanInequality ↔ PrimeRecipUpperBound) ∧
    (PaperLib.Nat.RamanujanInequality ↔ PrimeRecipLowerBound) ∧
    (PaperLib.Nat.RamanujanInequality ↔ PrimeRecipSharpUpperBound) :=
  ⟨ramanujanInequality_iff_riemannHypothesis.trans riemannHypothesis_iff_primeRecipUpperBound,
    ramanujanInequality_iff_riemannHypothesis.trans riemannHypothesis_iff_primeRecipLowerBound,
    robinInequality_iff_ramanujanInequality.symm.trans
      (robinInequality_iff_modifiedMertensLimsup_lt_top.trans
        (modifiedMertensLimsup_lt_top_iff_discrete.trans
          discreteLimsup_lt_top_iff_primeRecipSharpUpperBound))⟩

/-- Equivalent formulation of the Section 4 Corollary for `RiemannHypothesis`. -/
theorem riemannHypothesis_iff_primeRecip_conditions :
    (RiemannHypothesis ↔ PrimeRecipUpperBound) ∧
    (RiemannHypothesis ↔ PrimeRecipLowerBound) ∧
    (RiemannHypothesis ↔ PrimeRecipSharpUpperBound) :=
  ⟨riemannHypothesis_iff_primeRecipUpperBound,
    riemannHypothesis_iff_primeRecipLowerBound,
    ramanujanInequality_iff_riemannHypothesis.symm.trans
      ramanujanInequality_iff_primeRecip_conditions.2.2⟩

/-- Equivalent formulation of the Section 4 Corollary for `PaperLib.Nat.RobinInequality`. -/
theorem robinInequality_iff_primeRecip_conditions :
    (PaperLib.Nat.RobinInequality ↔ PrimeRecipUpperBound) ∧
    (PaperLib.Nat.RobinInequality ↔ PrimeRecipLowerBound) ∧
    (PaperLib.Nat.RobinInequality ↔ PrimeRecipSharpUpperBound) :=
  ⟨robinInequality_iff_ramanujanInequality.trans ramanujanInequality_iff_primeRecip_conditions.1,
    robinInequality_iff_ramanujanInequality.trans ramanujanInequality_iff_primeRecip_conditions.2.1,
    robinInequality_iff_ramanujanInequality.trans
      ramanujanInequality_iff_primeRecip_conditions.2.2⟩

/-! ### Compiled-Source Discrepancy Witnesses (Standard Lean Axioms) -/

/-- Errata witness for `(1.8)`–`(1.9)` domain $x > 1$ vs. $x \ge 3$: at $x = 2$,
$\theta(2) = \log 2 < 1$, so $\log\theta(2) < 0$ and $\log\log\theta(x)$ is not classically
real-valued on $(1, 3)$. -/
theorem theta_two_lt_one : Chebyshev.theta 2 < 1 := by
  rw [Chebyshev.theta_eq_log_primorial]
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hprim : primorial 2 = 2 := by decide
  rw [hfl, hprim]
  have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast]
  linarith [Real.log_two_lt_d9]

/-- Errata witness for Section 1 (line 187, printed $G(N) > \gamma$ instead of $G(N) > e^\gamma$):
unconditionally (regardless of `RiemannHypothesis`), infinitely many integers $n$ satisfy
$G(n) > \gamma$. -/
theorem frequently_eulerMascheroni_lt_robinQuotient :
    ∃ᶠ n : ℕ in atTop, Real.eulerMascheroniConstant < n.robinQuotient := by
  have hε : 0 < Real.exp Real.eulerMascheroniConstant - Real.eulerMascheroniConstant := by
    have := Real.add_one_le_exp Real.eulerMascheroniConstant
    linarith
  exact (PaperLib.Nat.frequently_gt_sub_robinQuotient hε).mono fun n hn ↦ by linarith

/-- Concrete errata witness above $5040$: $n = 5042 = 2 \cdot 2521$ satisfies
$\gamma < G(5042) < e^\gamma$, demonstrating that $G(n) > \gamma$ does not violate Robin's
inequality. -/
theorem eulerMascheroni_lt_robinQuotient_5042_lt_exp :
    Real.eulerMascheroniConstant < (5042 : ℕ).robinQuotient ∧
      (5042 : ℕ).robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have h2521 : Nat.Prime 2521 := by
    refine Nat.prime_def_lt'.mpr ⟨by norm_num, fun m hm hmlt hdvd ↦ ?_⟩
    have hm51 : m ≤ 50 ∨ 51 ≤ m := by omega
    rcases hm51 with hle | hge
    · interval_cases m <;> omega
    · obtain ⟨k, hk⟩ := hdvd
      have hk50 : k ≤ 50 := by nlinarith
      have hk2 : 2 ≤ k := by nlinarith
      interval_cases k <;> omega
  have hcop : Nat.Coprime 2 2521 := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
  have h5042 : (5042 : ℕ) = 2 * 2521 := by norm_num
  have hI : ((5042 : ℕ).abundancyIndex : ℝ) = (3 / 2 : ℝ) * (2522 / 2521 : ℝ) := by
    rw [h5042, hcop.abundancyIndex_mul, Rat.cast_mul]
    have hI2 : ((2 : ℕ).abundancyIndex : ℝ) = 3 / 2 := by
      have h := Nat.Prime.cast_abundancyIndex_pow_eq_geom_sum_real Nat.prime_two 1
      simpa [Finset.sum_range_succ] using h.trans (by norm_num)
    have hI2521 : ((2521 : ℕ).abundancyIndex : ℝ) = 2522 / 2521 := by
      have h := Nat.Prime.cast_abundancyIndex_pow_eq_geom_sum_real h2521 1
      simpa [Finset.sum_range_succ] using h.trans (by norm_num)
    rw [hI2, hI2521]
  have hlog_gt8 : (8 : ℝ) < Real.log (5042 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he8 : Real.exp 8 < 3000 := by
      have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (272 / 100 : ℝ) ^ 8 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < 3000 := by norm_num
    linarith
  have hlog_lt9 : Real.log (5042 : ℝ) < 9 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he9 : (8000 : ℝ) < Real.exp 9 := by
      have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (8000 : ℝ) < (2718 / 1000 : ℝ) ^ 9 := by norm_num
        _ < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hll_gt2 : (2 : ℝ) < Real.log (Real.log (5042 : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he2 : Real.exp 2 < 8 := by
      have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (272 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < 8 := by norm_num
    linarith
  have hll_lt : Real.log (Real.log (5042 : ℝ)) < 23 / 10 := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    have he23 : (9 : ℝ) < Real.exp (23 / 10 : ℝ) := by
      have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (9 : ℝ) ^ 10 < (Real.exp (23 / 10 : ℝ)) ^ 10 := by
        rw [← Real.exp_nat_mul, show (10 : ℕ) * (23 / 10 : ℝ) = 23 by norm_num]
        calc (9 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 23 := by norm_num
          _ < (Real.exp 1) ^ 23 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
          _ = Real.exp 23 := by rw [← Real.exp_nat_mul]; norm_num
      exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hpow
    linarith
  have hγ_lt : Real.eulerMascheroniConstant < 6 / 10 := by
    have hexp_lt : Real.exp Real.eulerMascheroniConstant < 179 / 100 :=
      Real.exp_eulerMascheroniConstant_lt.trans (by norm_num)
    have h6 : (179 / 100 : ℝ) < Real.exp (6 / 10 : ℝ) := by
      have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (179 / 100 : ℝ) ^ 10 < (Real.exp (6 / 10 : ℝ)) ^ 10 := by
        rw [← Real.exp_nat_mul, show (10 : ℕ) * (6 / 10 : ℝ) = 6 by norm_num]
        calc (179 / 100 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 6 := by norm_num
          _ < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
          _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hpow
    exact Real.exp_lt_exp.mp (hexp_lt.trans h6)
  rw [Nat.robinQuotient_def, hI]
  constructor
  · calc Real.eulerMascheroniConstant
        < 6 / 10 := hγ_lt
      _ < (3 / 2 : ℝ) * (2522 / 2521 : ℝ) / (23 / 10) := by norm_num
      _ < (3 / 2 : ℝ) * (2522 / 2521 : ℝ) / Real.log (Real.log (5042 : ℝ)) :=
          div_lt_div_of_pos_left (by norm_num) (by linarith) hll_lt
  · calc (3 / 2 : ℝ) * (2522 / 2521 : ℝ) / Real.log (Real.log (5042 : ℝ))
        < (3 / 2 : ℝ) * (2522 / 2521 : ℝ) / 2 :=
          div_lt_div_of_pos_left (by norm_num) zero_lt_two hll_gt2
      _ < 178 / 100 := by norm_num
      _ < Real.exp Real.eulerMascheroniConstant := Real.exp_eulerMascheroniConstant_gt

/-- Errata witness for Section 2 (line 390, printed $\alpha_\nu = \alpha_{\nu+1} = r$): for all
sufficiently large $k$, $\alpha_\nu = r_k$ while $\alpha_{\nu+1} < r_k$. -/
theorem extremalExp_extremalNu_succ_lt :
    ∀ᶠ k : ℕ in atTop,
      extremalExp k (extremalNu k) = extremalR k ∧
        extremalExp k (extremalNu k + 1) < extremalR k := by
  filter_upwards [tendsto_extremalR.eventually_ge_atTop 2] with k hr2
  have hlt_k : extremalNu k < k := by
    have hq_lt : extremalQ k (extremalR k) < extremalQ k 1 :=
      extremalQ_strictAntiOn k (Set.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (Set.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by omega)
    rw [extremalQ_one] at hq_lt
    have hq_pr : (extremalQ k (extremalR k)).Prime :=
      extremalQ_prime (by omega) le_rfl
    have hnth : Nat.nth Nat.Prime (extremalNu k) = extremalQ k (extremalR k) := by
      rw [extremalNu_def]
      exact Nat.nth_count hq_pr
    rw [← hnth] at hq_lt
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp hq_lt
  exact ⟨extremalExp_extremalNu hr2,
    extremalExp_lt_extremalR hr2 (Nat.lt_succ_self _) hlt_k⟩

end Papers.arxiv_2201_02663
