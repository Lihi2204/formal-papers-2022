module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02167.BSplineBiorthogonality
public import Papers.arxiv_2208_02167.GegenbauerSeries

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proposition 3.6: Weighted Gegenbauer Series for Higher-Dimensional B-Spline Means

This module formalizes Proposition 3.6 (`\label{eq:mnd-series}` and `\label{eq:aj-recur}`) of
Buhmann--Jäger--Xu (`arXiv:2208.02167v1`) under standard Lean axioms:

1. **Uniqueness of the binomial recurrence** (`\label{eq:aj-recur}`): the unique sequence satisfying
   $\sum_{j=0}^{\ell} (-1)^j \binom{d-1}{j} a_{\ell - j} = \delta_{0, \ell}$ for all $\ell \in
   \mathbb{N}$ is $a_j = (d - 1)_j / j!$.
2. **Weighted Gegenbauer series on $[-1, 1]$** (`\label{eq:mnd-series}`): for $d \ge 3$, $n \in
   \mathbb{N}$, and every $u \in [-1, 1]$, the $(1 - u^2)^{d - 3/2}$-weighted partial sums converge
   to $m_{n,d}(u)$, and on $(-1, 1)$ the unweighted Pochhammer--Gegenbauer partial sums converge to
   $m_{n,d}(u) / ((1 - u^2)^{d - 3/2} c_{d-1} / (d - 1)!)$.

## Main declarations

* `sum_neg_one_pow_choose_mul_eq_ite_iff`,
  `sum_range_choose_mul_ascPochhammer_div_factorial_ite`: uniqueness of `\label{eq:aj-recur}` and
  its `Finset.range d` form.
* `tendsto_weighted_gegenbauer_bsplineFourierMean`,
  `tendsto_pochhammer_gegenbauer_eq_bsplineFourierMean`: Proposition 3.6 on `[-1, 1]` and on
  `(-1, 1)` (`3 ≤ d`).

## Source correspondence

* `main.tex` (Section 3, lines 686–741):
  - `\label{eq:aj-recur}` (lines 723–740): `sum_neg_one_pow_choose_mul_eq_ite_iff`,
    `sum_range_choose_mul_ascPochhammer_div_factorial_ite`.
  - `\label{eq:mnd-series}` (lines 686–741): `tendsto_weighted_gegenbauer_bsplineFourierMean`,
    `tendsto_pochhammer_gegenbauer_eq_bsplineFourierMean`.

-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2208_02167

/-! ### 1. Uniqueness of the binomial recurrence `\label{eq:aj-recur}` -/

/-- **Uniqueness and closed form of the alternating binomial recurrence**: for `2 ≤ d`, a sequence
`a : ℕ → ℝ` satisfies `∑ j ∈ range (l + 1), (-1)^j * C(d - 1, j) * a (l - j) = δ_{0, l}` for all
`l : ℕ` if and only if `a j = (d - 1)_j / j!` for all `j : ℕ`. -/
theorem sum_neg_one_pow_choose_mul_eq_ite_iff {d : ℕ} (hd : 2 ≤ d) (a : ℕ → ℝ) :
    (∀ l : ℕ,
      ∑ j ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) * a (l - j) =
      if l = 0 then 1 else 0) ↔
    ∀ j : ℕ, a j = (ascPochhammer ℝ j).eval ((d : ℝ) - 1) / (j ! : ℝ) := by
  let p : ℕ → ℝ := fun j ↦ (ascPochhammer ℝ j).eval ((d : ℝ) - 1) / (j ! : ℝ)
  have hp : ∀ l : ℕ,
      ∑ j ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) * p (l - j) =
      if l = 0 then 1 else 0 :=
    sum_neg_one_pow_choose_mul_ascPochhammer_div_factorial hd
  constructor
  · intro ha j
    induction j using Nat.strongRecOn with
    | ind m ih =>
      have hm_eq := (ha m).trans (hp m).symm
      rw [Finset.sum_range_succ' (fun j ↦
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) * a (m - j)) m,
        Finset.sum_range_succ' (fun j ↦
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) * p (m - j)) m] at hm_eq
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero] at hm_eq
      have htail :
          (∑ k ∈ Finset.range m,
            (-1 : ℝ) ^ (k + 1) * (Nat.choose (d - 1) (k + 1) : ℝ) * a (m - (k + 1))) =
          ∑ k ∈ Finset.range m,
            (-1 : ℝ) ^ (k + 1) * (Nat.choose (d - 1) (k + 1) : ℝ) * p (m - (k + 1)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have := Finset.mem_range.mp hk
          rw [ih _ (by omega)]
      linarith
  · intro ha l
    simpa [ha] using hp l

/-- Truncated `Finset.range d` form of the alternating binomial--Pochhammer identity: since
`C(d - 1, j) = 0` for `j ≥ d`, summing `(-1)^j * C(d - 1, j) * ((d - 1)_{r - j} / (r - j)!)` over
`j ∈ range d` with `j ≤ r` equals `δ_{0, r}` for `2 ≤ d` and `r : ℕ`. -/
theorem sum_range_choose_mul_ascPochhammer_div_factorial_ite {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    (∑ j ∈ Finset.range d,
      if j ≤ r then
        (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
          ((ascPochhammer ℝ (r - j)).eval ((d : ℝ) - 1) / (((r - j)! : ℕ) : ℝ))
      else 0) = if r = 0 then 1 else 0 := by
  let f : ℕ → ℝ := fun j ↦
    if j ≤ r then
      (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
        ((ascPochhammer ℝ (r - j)).eval ((d : ℝ) - 1) / (((r - j)! : ℕ) : ℝ))
    else 0
  have h1 : ∑ j ∈ Finset.range d, f j = ∑ j ∈ Finset.range (max d (r + 1)), f j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left d (r + 1))) fun j _ hj ↦ ?_
    have hjd : d ≤ j := not_lt.mp (mt Finset.mem_range.mpr hj)
    simp [f, Nat.choose_eq_zero_of_lt (by omega : d - 1 < j)]
  have h2 : ∑ j ∈ Finset.range (r + 1), f j = ∑ j ∈ Finset.range (max d (r + 1)), f j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right d (r + 1))) fun j _ hj ↦ ?_
    have := not_lt.mp (mt Finset.mem_range.mpr hj)
    simp [f, show ¬ j ≤ r by omega]
  change ∑ j ∈ Finset.range d, f j = _
  rw [h1, ← h2]
  have h3 : ∑ j ∈ Finset.range (r + 1), f j =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
          ((ascPochhammer ℝ (r - j)).eval ((d : ℝ) - 1) / (((r - j)! : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [f, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  rw [h3, sum_neg_one_pow_choose_mul_ascPochhammer_div_factorial hd r]

/-! ### 2. Compact-subset Weierstrass bounds and Proposition 3.6 (`\label{eq:mnd-series}`) -/

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {A : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun u ↦ ∑ i ∈ s, f i u) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_aux s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private def pochhammerAbelCoeff (d n k : ℕ) : ℝ :=
  ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
    (((d : ℝ) - 1) / (((n + 2 * k : ℕ) : ℝ) + ((d : ℝ) - 1))) /
    (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1

private def pochhammerSeriesLim (d n : ℕ) (u : ℝ) : ℝ :=
  -(pochhammerAbelCoeff d n 0 * (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u) +
    ∑' k : ℕ,
      (pochhammerAbelCoeff d n k - pochhammerAbelCoeff d n (k + 1)) *
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u

private def weightedPochhammerPartialSum (d n K : ℕ) (u : ℝ) : ℝ :=
  (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
    (gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ)) *
    ∑ k ∈ Finset.range K,
      ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
        ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
          (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1)

private def weightedPochhammerLim (d n : ℕ) (u : ℝ) : ℝ :=
  (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
    (gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ)) *
    pochhammerSeriesLim d n u

private lemma ascPochhammer_div_factorial_le_pow_aux {lam : ℕ} (hlam : 1 ≤ lam) (k : ℕ) :
    (ascPochhammer ℝ k).eval (lam : ℝ) / (k ! : ℝ) ≤ ((k : ℝ) + (lam : ℝ)) ^ (lam - 1) := by
  have h1 : (ascPochhammer ℝ k).eval (lam : ℝ) / (k ! : ℝ) =
      (Nat.choose (k + lam - 1) (lam - 1) : ℝ) := by
    have hmult : ((k ! : ℕ) : ℝ) * Ring.multichoose (lam : ℝ) k =
        (ascPochhammer ℕ k).smeval (lam : ℝ) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (lam : ℝ) k
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at hmult
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [(div_eq_iff hkf).mpr (by rw [mul_comm]; exact hmult.symm)]
    have hcast : (k : ℝ) + (lam : ℝ) - 1 = ((k + lam - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, Ring.choose_natCast,
      Nat.choose_symm_of_eq_add (by omega : k + lam - 1 = k + (lam - 1))]
  rw [h1]
  have hle : Nat.choose (k + lam - 1) (lam - 1) ≤ (k + lam - 1) ^ (lam - 1) :=
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; exact Nat.div_le_self _ _ :
        Nat.choose (k + lam - 1) (lam - 1) ≤
          Nat.descFactorial (k + lam - 1) (lam - 1)).trans (Nat.descFactorial_le_pow _ _)
  refine (show (Nat.choose (k + lam - 1) (lam - 1) : ℝ) ≤
      (((k + lam - 1 : ℕ) : ℝ) ^ (lam - 1)) by exact_mod_cast hle).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [Nat.cast_sub (by omega)]; push_cast; linarith

private lemma eval_one_gegenbauer_step_ratio_aux {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    (Polynomial.gegenbauerPoly ℝ (lam + 1) m).eval 1 /
        (Polynomial.gegenbauerPoly ℝ lam m).eval 1 =
      (((m : ℝ) + 2 * lam) * ((m : ℝ) + 2 * lam + 1)) / (2 * lam * (2 * lam + 1)) := by
  rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma (by linarith : 0 < lam + 1) m,
    Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam m]
  have hg1 : Real.Gamma ((m : ℝ) + 2 * (lam + 1)) =
      ((m : ℝ) + 2 * lam + 1) * ((m : ℝ) + 2 * lam) * Real.Gamma ((m : ℝ) + 2 * lam) := by
    rw [show (m : ℝ) + 2 * (lam + 1) = ((m : ℝ) + 2 * lam + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]; ring
  have hg2 : Real.Gamma (2 * (lam + 1)) =
      (2 * lam + 1) * (2 * lam) * Real.Gamma (2 * lam) := by
    rw [show 2 * (lam + 1) = (2 * lam + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]; ring
  rw [hg1, hg2]
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hG1 : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((m : ℝ) + 2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hmf, hG1, hG2, (by linarith : 2 * lam ≠ 0), (by linarith : 2 * lam + 1 ≠ 0)]

private lemma eval_one_gegenbauer_add_two_ratio_aux {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    (Polynomial.gegenbauerPoly ℝ lam m).eval 1 /
        (Polynomial.gegenbauerPoly ℝ lam (m + 2)).eval 1 =
      (((m : ℝ) + 1) * ((m : ℝ) + 2)) / (((m : ℝ) + 2 * lam) * ((m : ℝ) + 2 * lam + 1)) := by
  rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam m,
    Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam (m + 2)]
  have hg : Real.Gamma (((m + 2 : ℕ) : ℝ) + 2 * lam) =
      ((m : ℝ) + 2 * lam + 1) * ((m : ℝ) + 2 * lam) * Real.Gamma ((m : ℝ) + 2 * lam) := by
    rw [show ((m + 2 : ℕ) : ℝ) + 2 * lam = ((m : ℝ) + 2 * lam + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]; ring
  have hfac : (((m + 2)! : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hg, hfac]
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hG1 : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((m : ℝ) + 2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hmf, hG1, hG2, (by positivity : (m : ℝ) + 2 * lam ≠ 0),
    (by positivity : (m : ℝ) + 2 * lam + 1 ≠ 0)]

private lemma pochhammerAbelCoeff_compact_bounds {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ M : ℝ, 0 < M ∧
      (∀ k : ℕ, ∀ u ∈ Set.Icc (-ρ) ρ,
        |pochhammerAbelCoeff d n k *
          (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| ≤ M / ((k : ℝ) + 1)) ∧
      (∀ k : ℕ, ∀ u ∈ Set.Icc (-ρ) ρ,
        |(pochhammerAbelCoeff d n k - pochhammerAbelCoeff d n (k + 1)) *
          (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| ≤
          (4 * ((d : ℝ) - 1) + 2) * M * ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
  set lamN : ℕ := d - 1
  have hlamN : 1 ≤ lamN := by omega
  have hlam_eq : (d : ℝ) - 1 = (lamN : ℝ) := by
    rw [show lamN = d - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
  have hlam : (0 : ℝ) < (lamN : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_eq : (lamN : ℝ) + 1 = (d : ℝ) := by rw [← hlam_eq]; ring
  have hsρ_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  let M : ℝ := 2 * MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
    (Real.sqrt (1 - ρ ^ 2)) ^ (-(d : ℝ))
  have hM_pos : 0 < M :=
    mul_pos (mul_pos two_pos (MvPolynomial.sphericalLegendreDecayConst_pos (by omega)))
      (Real.rpow_pos_of_pos hsρ_pos _)
  have hb_eq : ∀ k : ℕ, pochhammerAbelCoeff d n k =
      ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ)) *
        ((lamN : ℝ) / (((n + 2 * k : ℕ) : ℝ) + (lamN : ℝ))) /
        (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (n + 2 * k)).eval 1 := by
    intro k; simp only [pochhammerAbelCoeff, hlam_eq]
  have hb_pos : ∀ k : ℕ, 0 < pochhammerAbelCoeff d n k := fun k ↦ by
    rw [hb_eq k]
    have hpoch_pos : 0 < (ascPochhammer ℝ k).eval (lamN : ℝ) := by
      induction k with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; positivity
    exact div_pos (mul_pos (div_pos hpoch_pos (Nat.cast_pos.mpr k.factorial_pos))
      (div_pos hlam (by positivity))) (Polynomial.eval_one_gegenbauerPoly_pos hlam _)
  have hterm : ∀ k : ℕ, ∀ u ∈ Set.Icc (-ρ) ρ,
      pochhammerAbelCoeff d n k *
        |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| ≤ M / ((k : ℝ) + 1) := by
    intro k u hu
    have hu_ioo : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    set θ : ℝ := Real.arccos u
    have hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨Real.arccos_pos.mpr hu_ioo.2, Real.arccos_lt_pi.mpr hu_ioo.1⟩
    have hcos : Real.cos θ = u := Real.cos_arccos hu_ioo.1.le hu_ioo.2.le
    have hsin_ge : Real.sqrt (1 - ρ ^ 2) ≤ Real.sin θ := by
      rw [Real.sin_arccos u]; exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2, hρ0])
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hsρ_pos hsin_ge
    have hsin_rpow_le : (Real.sin θ) ^ (-(d : ℝ)) ≤ (Real.sqrt (1 - ρ ^ 2)) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg hsin_pos.le, Real.rpow_neg hsρ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hsρ_pos _)
        (Real.rpow_le_rpow hsρ_pos.le hsin_ge (Nat.cast_nonneg d))
    set m : ℕ := n + 2 * k
    have hbern := abs_gegenbauerPoly_cos_le_bernstein (lam := d) (by omega) hθ m
    rw [hcos] at hbern
    have hC1d_pos := Polynomial.eval_one_gegenbauerPoly_pos
      (show (0 : ℝ) < (d : ℝ) by exact_mod_cast (by omega : 0 < d)) m
    have hCd_le : |(Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval u| ≤
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 *
          MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
          (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) := by
      have h1 := (div_le_iff₀ hC1d_pos).mp hbern
      linarith [show MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
        (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) *
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 =
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 *
        MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
        (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) by ring]
    have hratio := eval_one_gegenbauer_step_ratio_aux hlam m
    rw [hd_eq] at hratio
    have hbC1 : pochhammerAbelCoeff d n k * (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 =
        ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ)) *
          ((((m : ℝ) + 2 * (lamN : ℝ)) * ((m : ℝ) + 2 * (lamN : ℝ) + 1)) /
            (2 * (2 * (lamN : ℝ) + 1) * ((m : ℝ) + (lamN : ℝ)))) := by
      rw [hb_eq k]
      change ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ) *
          ((lamN : ℝ) / ((m : ℝ) + (lamN : ℝ))) /
          (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) m).eval 1) *
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 = _
      rw [mul_comm, ← mul_div_assoc, mul_comm ((Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1),
        mul_div_assoc, hratio]
      field_simp [hlam.ne', (by positivity : ((m : ℝ) + (lamN : ℝ)) ≠ 0),
        (by linarith : 2 * (lamN : ℝ) + 1 ≠ 0)]
    have hfrac_le :
        (((m : ℝ) + 2 * (lamN : ℝ)) * ((m : ℝ) + 2 * (lamN : ℝ) + 1)) /
          (2 * (2 * (lamN : ℝ) + 1) * ((m : ℝ) + (lamN : ℝ))) ≤
        2 * ((m : ℝ) + (d : ℝ)) := by
      rw [div_le_iff₀ (by positivity), ← hd_eq]
      have h1 : (m : ℝ) + 2 * (lamN : ℝ) ≤ 2 * ((m : ℝ) + (lamN : ℝ)) := by linarith
      have h2 : (m : ℝ) + 2 * (lamN : ℝ) + 1 ≤
          (2 * (lamN : ℝ) + 1) * ((m : ℝ) + (lamN : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
    have hpoch_le : (ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ) ≤
        ((m : ℝ) + (d : ℝ)) ^ (lamN - 1) :=
      (ascPochhammer_div_factorial_le_pow_aux hlamN k).trans
        (pow_le_pow_left₀ (by positivity) (by rw [← hd_eq]; dsimp only [m]; push_cast; linarith) _)
    have hprod_le : pochhammerAbelCoeff d n k * (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 ≤
        2 * ((m : ℝ) + (d : ℝ)) ^ lamN := by
      rw [hbC1]
      refine (mul_le_mul hpoch_le hfrac_le (by positivity) (by positivity)).trans_eq ?_
      conv_rhs => rw [show lamN = (lamN - 1) + 1 by omega, pow_succ]
      ring
    have hrpow_split : (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) =
        (((m : ℝ) + (d : ℝ)) ^ d)⁻¹ * (Real.sin θ) ^ (-(d : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hsin_pos.le, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    have hpow_cancel : ((m : ℝ) + (d : ℝ)) ^ lamN * (((m : ℝ) + (d : ℝ)) ^ d)⁻¹ =
        ((m : ℝ) + (d : ℝ))⁻¹ := by
      rw [show d = lamN + 1 by omega, pow_succ, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    have hmd_ge : (k : ℝ) + 1 ≤ (m : ℝ) + (d : ℝ) := by
      dsimp only [m]; push_cast
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    calc pochhammerAbelCoeff d n k * |(Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval u|
        ≤ pochhammerAbelCoeff d n k *
            ((Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 *
              MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
              (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left hCd_le (hb_pos k).le
      _ = (pochhammerAbelCoeff d n k * (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1) *
            MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
            ((((m : ℝ) + (d : ℝ)) ^ d)⁻¹ * (Real.sin θ) ^ (-(d : ℝ))) := by
          rw [hrpow_split]; ring
      _ ≤ (2 * ((m : ℝ) + (d : ℝ)) ^ lamN) *
            MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
            ((((m : ℝ) + (d : ℝ)) ^ d)⁻¹ * (Real.sqrt (1 - ρ ^ 2)) ^ (-(d : ℝ))) := by
          have hdec_nn : 0 ≤ MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) :=
            (MvPolynomial.sphericalLegendreDecayConst_pos (by omega)).le
          exact mul_le_mul (mul_le_mul_of_nonneg_right hprod_le hdec_nn)
            (mul_le_mul_of_nonneg_left hsin_rpow_le (by positivity))
            (by positivity) (mul_nonneg (by positivity) hdec_nn)
      _ = M / ((m : ℝ) + (d : ℝ)) := by
          dsimp only [M]
          rw [show (2 * ((m : ℝ) + (d : ℝ)) ^ lamN) *
              MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
              ((((m : ℝ) + (d : ℝ)) ^ d)⁻¹ * (Real.sqrt (1 - ρ ^ 2)) ^ (-(d : ℝ))) =
            (2 * MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
              (Real.sqrt (1 - ρ ^ 2)) ^ (-(d : ℝ))) *
              (((m : ℝ) + (d : ℝ)) ^ lamN * (((m : ℝ) + (d : ℝ)) ^ d)⁻¹) by ring,
            hpow_cancel, div_eq_mul_inv]
      _ ≤ M / ((k : ℝ) + 1) := div_le_div_of_nonneg_left hM_pos.le (by positivity) hmd_ge
  have hdiff : ∀ k : ℕ,
      |pochhammerAbelCoeff d n k - pochhammerAbelCoeff d n (k + 1)| ≤
        pochhammerAbelCoeff d n k * ((4 * ((d : ℝ) - 1) + 2) / ((k : ℝ) + 1)) := by
    intro k
    set m : ℕ := n + 2 * k
    have hratio_eq : pochhammerAbelCoeff d n (k + 1) / pochhammerAbelCoeff d n k =
        (((k : ℝ) + (lamN : ℝ)) / ((k : ℝ) + 1)) *
        ((((m : ℝ) + (lamN : ℝ)) / ((m : ℝ) + 2 + (lamN : ℝ))) *
        ((((m : ℝ) + 1) / ((m : ℝ) + 2 * (lamN : ℝ))) *
        (((m : ℝ) + 2) / ((m : ℝ) + 2 * (lamN : ℝ) + 1)))) := by
      rw [hb_eq (k + 1), hb_eq k]
      have hpoch_s : (ascPochhammer ℝ (k + 1)).eval (lamN : ℝ) =
          (ascPochhammer ℝ k).eval (lamN : ℝ) * ((lamN : ℝ) + (k : ℝ)) :=
        ascPochhammer_succ_eval k (lamN : ℝ)
      have hfac_s : (((k + 1)! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hC_s := eval_one_gegenbauer_add_two_ratio_aux hlam m
      rw [show n + 2 * (k + 1) = m + 2 by omega, hpoch_s, hfac_s]
      have hpoch_ne : (ascPochhammer ℝ k).eval (lamN : ℝ) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨j, _, hj⟩; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hCm : (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) m).eval 1 ≠ 0 :=
        (Polynomial.eval_one_gegenbauerPoly_pos hlam m).ne'
      have hCm2 : (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (m + 2)).eval 1 ≠ 0 :=
        (Polynomial.eval_one_gegenbauerPoly_pos hlam (m + 2)).ne'
      have hstep :
          ((ascPochhammer ℝ k).eval (lamN : ℝ) * ((lamN : ℝ) + (k : ℝ)) /
              (((k : ℝ) + 1) * (k ! : ℝ)) *
              ((lamN : ℝ) / (((m + 2 : ℕ) : ℝ) + (lamN : ℝ))) /
              (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (m + 2)).eval 1) /
          ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ) *
              ((lamN : ℝ) / ((m : ℝ) + (lamN : ℝ))) /
              (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) m).eval 1) =
          (((k : ℝ) + (lamN : ℝ)) / ((k : ℝ) + 1)) *
          (((m : ℝ) + (lamN : ℝ)) / ((m : ℝ) + 2 + (lamN : ℝ))) *
          ((Polynomial.gegenbauerPoly ℝ (lamN : ℝ) m).eval 1 /
            (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (m + 2)).eval 1) := by
        push_cast
        field_simp [hpoch_ne, hkf, hlam.ne', hCm, hCm2,
          (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + (lamN : ℝ) ≠ 0),
          (by positivity : (m : ℝ) + 2 + (lamN : ℝ) ≠ 0)]; ring
      rw [hstep, hC_s]
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0),
        (by positivity : (m : ℝ) + 2 + (lamN : ℝ) ≠ 0),
        (by positivity : (m : ℝ) + 2 * (lamN : ℝ) ≠ 0),
        (by positivity : (m : ℝ) + 2 * (lamN : ℝ) + 1 ≠ 0)]
    set f1 : ℝ := ((k : ℝ) + (lamN : ℝ)) / ((k : ℝ) + 1)
    set f2 : ℝ := ((m : ℝ) + (lamN : ℝ)) / ((m : ℝ) + 2 + (lamN : ℝ))
    set f3 : ℝ := ((m : ℝ) + 1) / ((m : ℝ) + 2 * (lamN : ℝ))
    set f4 : ℝ := ((m : ℝ) + 2) / ((m : ℝ) + 2 * (lamN : ℝ) + 1)
    have hlam1R : (1 : ℝ) ≤ (lamN : ℝ) := by exact_mod_cast hlamN
    have hf1_ge : 1 ≤ f1 := by dsimp only [f1]; rw [one_le_div (by positivity)]; linarith
    have hf1_le : f1 ≤ 1 + (lamN : ℝ) / ((k : ℝ) + 1) := by
      dsimp only [f1]; rw [div_le_iff₀ (by positivity)]
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; linarith
    have hf2_nn : 0 ≤ f2 := by positivity
    have hf2_le : f2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hf3_nn : 0 ≤ f3 := by positivity
    have hf3_le : f3 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hf4_nn : 0 ≤ f4 := by positivity
    have hf4_le : f4 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h1f2 : 1 - f2 ≤ 2 / ((k : ℝ) + 1) := by
      have hden : (k : ℝ) + 1 ≤ (m : ℝ) + 2 + (lamN : ℝ) := by dsimp only [m]; push_cast; linarith
      have heq : 1 - f2 = 2 / ((m : ℝ) + 2 + (lamN : ℝ)) := by
        dsimp only [f2]; field_simp [(by positivity : (m : ℝ) + 2 + (lamN : ℝ) ≠ 0)]; ring
      rw [heq]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have h1f3 : 1 - f3 ≤ (2 * (lamN : ℝ)) / ((k : ℝ) + 1) := by
      have hden : (k : ℝ) + 1 ≤ (m : ℝ) + 2 * (lamN : ℝ) := by dsimp only [m]; push_cast; linarith
      have heq : 1 - f3 = (2 * (lamN : ℝ) - 1) / ((m : ℝ) + 2 * (lamN : ℝ)) := by
        dsimp only [f3]; field_simp [(by positivity : (m : ℝ) + 2 * (lamN : ℝ) ≠ 0)]; ring
      rw [heq]
      exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have h1f4 : 1 - f4 ≤ (2 * (lamN : ℝ)) / ((k : ℝ) + 1) := by
      have hden : (k : ℝ) + 1 ≤ (m : ℝ) + 2 * (lamN : ℝ) + 1 := by
        dsimp only [m]; push_cast; linarith
      have heq : 1 - f4 = (2 * (lamN : ℝ) - 1) / ((m : ℝ) + 2 * (lamN : ℝ) + 1) := by
        dsimp only [f4]; field_simp [(by positivity : (m : ℝ) + 2 * (lamN : ℝ) + 1 ≠ 0)]; ring
      rw [heq]
      exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hprod_lb : 1 - f2 * (f3 * f4) ≤ (1 - f2) + (1 - f3) + (1 - f4) := by
      have h1 : 1 - f2 * (f3 * f4) = (1 - f2) + f2 * (1 - f3) + (f2 * f3) * (1 - f4) := by ring
      rw [h1]
      have hf23_le : f2 * f3 ≤ 1 := (mul_le_of_le_one_left hf3_nn hf2_le).trans hf3_le
      nlinarith [mul_le_of_le_one_left (sub_nonneg.mpr hf3_le) hf2_le,
        mul_le_of_le_one_left (sub_nonneg.mpr hf4_le) hf23_le]
    have hratio_lb : f2 * (f3 * f4) ≤
        pochhammerAbelCoeff d n (k + 1) / pochhammerAbelCoeff d n k := by
      rw [hratio_eq]
      exact le_mul_of_one_le_left (mul_nonneg hf2_nn (mul_nonneg hf3_nn hf4_nn)) hf1_ge
    have hratio_ub : pochhammerAbelCoeff d n (k + 1) / pochhammerAbelCoeff d n k ≤ f1 := by
      rw [hratio_eq]
      have hf34_le : f3 * f4 ≤ 1 := (mul_le_of_le_one_left hf4_nn hf3_le).trans hf4_le
      have hf234_le : f2 * (f3 * f4) ≤ 1 :=
        (mul_le_of_le_one_left (mul_nonneg hf3_nn hf4_nn) hf2_le).trans hf34_le
      exact mul_le_of_le_one_right (by linarith) hf234_le
    have habs_ratio :
        |1 - pochhammerAbelCoeff d n (k + 1) / pochhammerAbelCoeff d n k| ≤
          (4 * ((d : ℝ) - 1) + 2) / ((k : ℝ) + 1) := by
      rw [hlam_eq, abs_le]
      constructor
      · have h1 : pochhammerAbelCoeff d n (k + 1) / pochhammerAbelCoeff d n k - 1 ≤
            (lamN : ℝ) / ((k : ℝ) + 1) := by linarith
        have h2 : (lamN : ℝ) / ((k : ℝ) + 1) ≤ (4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      · have : 2 / ((k : ℝ) + 1) + 2 * (lamN : ℝ) / ((k : ℝ) + 1) +
            2 * (lamN : ℝ) / ((k : ℝ) + 1) = (4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1) := by ring
        linarith
    have hrewrite : pochhammerAbelCoeff d n k - pochhammerAbelCoeff d n (k + 1) =
        pochhammerAbelCoeff d n k *
          (1 - pochhammerAbelCoeff d n (k + 1) / pochhammerAbelCoeff d n k) := by
      field_simp [(hb_pos k).ne']
    rw [hrewrite, abs_mul, abs_of_pos (hb_pos k)]
    exact mul_le_mul_of_nonneg_left habs_ratio (hb_pos k).le
  refine ⟨M, hM_pos, fun k u hu ↦ ?_, fun k u hu ↦ ?_⟩
  · rw [abs_mul, abs_of_pos (hb_pos k)]; exact hterm k u hu
  · rw [abs_mul]
    calc |pochhammerAbelCoeff d n k - pochhammerAbelCoeff d n (k + 1)| *
            |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u|
        ≤ (pochhammerAbelCoeff d n k * ((4 * ((d : ℝ) - 1) + 2) / ((k : ℝ) + 1))) *
            |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| :=
          mul_le_mul_of_nonneg_right (hdiff k) (abs_nonneg _)
      _ = ((4 * ((d : ℝ) - 1) + 2) / ((k : ℝ) + 1)) *
            (pochhammerAbelCoeff d n k *
              |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u|) := by ring
      _ ≤ ((4 * ((d : ℝ) - 1) + 2) / ((k : ℝ) + 1)) * (M / ((k : ℝ) + 1)) := by
          have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd
          exact mul_le_mul_of_nonneg_left (hterm k u hu)
            (div_nonneg (by linarith) (by positivity))
      _ = (4 * ((d : ℝ) - 1) + 2) * M * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast]; field_simp

private lemma summable_inv_add_one_sq :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
  have h0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  refine ((summable_nat_add_iff 1).mpr h0).congr fun k ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast]

private lemma continuousOn_pochhammerSeriesLim {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ContinuousOn (pochhammerSeriesLim d n) (Set.Ioo (-1 : ℝ) 1) := by
  intro u₀ hu₀
  let ρ : ℝ := (|u₀| + 1) / 2
  have hu₀_abs : |u₀| < 1 := abs_lt.mpr hu₀
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hu₀_in : u₀ ∈ Set.Ioo (-ρ) ρ := by
    have := neg_abs_le u₀; have := le_abs_self u₀
    exact ⟨by dsimp only [ρ]; linarith, by dsimp only [ρ]; linarith⟩
  obtain ⟨M, _, _, hbd2⟩ := pochhammerAbelCoeff_compact_bounds hd n hρ0 hρ1
  have humaj : Summable (fun k : ℕ ↦ (4 * ((d : ℝ) - 1) + 2) * M * ((k : ℝ) + 1) ^ (-2 : ℝ)) :=
    summable_inv_add_one_sq.mul_left _
  have hunif : TendstoUniformlyOn
      (fun K u ↦ ∑ k ∈ Finset.range K,
        (pochhammerAbelCoeff d n k - pochhammerAbelCoeff d n (k + 1)) *
          (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u)
      (fun u ↦ ∑' k : ℕ,
        (pochhammerAbelCoeff d n k - pochhammerAbelCoeff d n (k + 1)) *
          (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u)
      Filter.atTop (Set.Icc (-ρ) ρ) :=
    tendstoUniformlyOn_tsum_nat humaj fun k u hu ↦ by rw [Real.norm_eq_abs]; exact hbd2 k u hu
  have hcont_tsum : ContinuousOn
      (fun u ↦ ∑' k : ℕ,
        (pochhammerAbelCoeff d n k - pochhammerAbelCoeff d n (k + 1)) *
          (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u)
      (Set.Icc (-ρ) ρ) :=
    hunif.continuousOn (Filter.Eventually.frequently (.of_forall fun K ↦
      continuousOn_finset_sum_aux (Finset.range K) fun k _ ↦
        (continuous_const.mul (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).continuous
          ).continuousOn))
  have hcont_icc : ContinuousOn (pochhammerSeriesLim d n) (Set.Icc (-ρ) ρ) :=
    ((continuous_const.mul (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).continuous).neg.continuousOn).add
      hcont_tsum
  exact (hcont_icc.continuousAt (Icc_mem_nhds hu₀_in.1 hu₀_in.2)).continuousWithinAt

private lemma tendsto_pochhammerSeriesLim {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun K : ℕ ↦
        ∑ k ∈ Finset.range K,
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
            ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
              (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1))
      Filter.atTop (𝓝 (pochhammerSeriesLim d n u)) := by
  let ρ : ℝ := |u|
  have hu_icc : u ∈ Set.Icc (-ρ) ρ := ⟨neg_abs_le u, le_abs_self u⟩
  obtain ⟨M, _, hbd1, hbd2⟩ :=
    pochhammerAbelCoeff_compact_bounds hd n (abs_nonneg u) (abs_lt.mpr hu)
  have hs : Summable (fun k : ℕ ↦
      (pochhammerAbelCoeff d n k - pochhammerAbelCoeff d n (k + 1)) *
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u) :=
    Summable.of_norm_bounded (summable_inv_add_one_sq.mul_left ((4 * ((d : ℝ) - 1) + 2) * M))
      fun k ↦ by rw [Real.norm_eq_abs]; exact hbd2 k u hu_icc
  have htop : Filter.Tendsto
      (fun k : ℕ ↦ pochhammerAbelCoeff d n k *
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u)
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ M / ((k : ℝ) + 1))
      (fun k ↦ by rw [Real.norm_eq_abs]; exact hbd1 k u hu_icc) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul M
  have hcomb :=
    ((htop.comp (tendsto_sub_atTop_nat 1)).sub
      (tendsto_const_nhds (x := pochhammerAbelCoeff d n 0 *
        (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u))).add
      (hs.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1))
  rw [zero_sub] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have htel := sum_ascPochhammer_div_factorial_mul_gegenbauer_telescoping hd n u K
  dsimp only at htel; rw [htel]; simp [pochhammerAbelCoeff, show K ≠ 0 by omega]

private lemma continuousOn_one_sub_sq_rpow {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun u : ℝ ↦ (1 - u ^ 2) ^ p) (Set.Icc (-1 : ℝ) 1) :=
  (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr hp

private lemma one_sub_sq_eq_zero_of_notMem_Ioo {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hu_ioo : u ∉ Set.Ioo (-1 : ℝ) 1) : 1 - u ^ 2 = 0 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu1
  · norm_num
  · have hu2 : u = 1 := le_antisymm hu.2 (not_lt.mp fun h ↦ hu_ioo ⟨hu1, h⟩)
    subst hu2; norm_num

private lemma integral_weightedPochhammerPartialSum_mul_hPoly {d : ℕ} (hd : 2 ≤ d) (n l K : ℕ)
    (hKl : l < K) :
    ∫ u in (-1 : ℝ)..1, weightedPochhammerPartialSum d n K u * (hPoly d l).eval u =
      if n = l then 1 else 0 := by
  have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < (d : ℝ) - 1 := by linarith
  have hfac_ne : (((d - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hw_cont : ContinuousOn (fun u : ℝ ↦ (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2))
      (Set.Icc (-1 : ℝ) 1) := continuousOn_one_sub_sq_rpow (by linarith)
  have hrew : ∀ u : ℝ,
      weightedPochhammerPartialSum d n K u * (hPoly d l).eval u =
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range d,
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
            ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
            (gegenbauerNormConst ((d : ℝ) - 1) *
              (((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
                  (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1) *
                (normalizedGegenbauer ((d : ℝ) - 1) ((l : ℤ) - 2 * (j : ℤ))).eval u *
                (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2))) := by
    intro u
    rw [weightedPochhammerPartialSum, hPoly_eq_sum_normalizedGegenbauer hd l]
    simp only [eval_mul, eval_C, eval_finsetSum]
    set S₁ := ∑ k ∈ Finset.range K, ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
      ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
        (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1)
    set S₂ := ∑ j ∈ Finset.range d, (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
      (normalizedGegenbauer ((d : ℝ) - 1) ((l : ℤ) - 2 * (j : ℤ))).eval u
    have hcancel : (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
        (gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ)) * S₁ *
        ((((d - 1)! : ℕ) : ℝ) * S₂) =
        (gegenbauerNormConst ((d : ℝ) - 1) * (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2)) * (S₁ * S₂) := by
      field_simp [hfac_ne]
    rw [hcancel]; dsimp only [S₁, S₂]; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrew]
  have hint_term (k j : ℕ) : IntervalIntegrable
      (fun u : ℝ ↦
        (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
          (gegenbauerNormConst ((d : ℝ) - 1) *
            (((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
                (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1) *
              (normalizedGegenbauer ((d : ℝ) - 1) ((l : ℤ) - 2 * (j : ℤ))).eval u *
              (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2))))
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    exact ((((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).continuous.div_const _).mul
      (normalizedGegenbauer ((d : ℝ) - 1) ((l : ℤ) - 2 * (j : ℤ))).continuous).continuousOn).mul
      hw_cont
  rw [intervalIntegral_finset_sum_aux (Finset.range K) fun k _ ↦
    intervalIntegrable_finset_sum_aux (Finset.range d) fun j _ ↦ hint_term k j]
  have heval_k (k : ℕ) :
      ∫ u in (-1 : ℝ)..1,
        ∑ j ∈ Finset.range d,
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
            ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
            (gegenbauerNormConst ((d : ℝ) - 1) *
              (((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
                  (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1) *
                (normalizedGegenbauer ((d : ℝ) - 1) ((l : ℤ) - 2 * (j : ℤ))).eval u *
                (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2))) =
      ∑ j ∈ Finset.range d,
        (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
          if n + 2 * k + 2 * j = l then 1 else 0 := by
    rw [intervalIntegral_finset_sum_aux (Finset.range d) fun j _ ↦ hint_term k j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    congr 1
    by_cases h2j : 2 * j ≤ l
    · have hZ : normalizedGegenbauer ((d : ℝ) - 1) ((l : ℤ) - 2 * (j : ℤ)) =
          normalizedGegenbauer ((d : ℝ) - 1) ((l - 2 * j : ℕ) : ℤ) := by congr 1; omega
      rw [hZ, show ((d : ℝ) - 3 / 2) = ((d : ℝ) - 1) - 1 / 2 by ring,
        gegenbauer_orthogonality_Z hlam (n + 2 * k) (l - 2 * j)]
      have hiff : (n + 2 * k = l - 2 * j) ↔ (n + 2 * k + 2 * j = l) := by omega
      simp [hiff]
    · rw [normalizedGegenbauer_of_neg _ (by omega)]
      simp [show n + 2 * k + 2 * j ≠ l by omega]
  simp_rw [heval_k]; rw [Finset.sum_comm]
  by_cases hpar : ∃ r : ℕ, l = n + 2 * r
  · obtain ⟨r, rfl⟩ := hpar
    have hj_eval (j : ℕ) :
        (∑ k ∈ Finset.range K,
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
            ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
            if n + 2 * k + 2 * j = n + 2 * r then (1 : ℝ) else 0) =
        if j ≤ r then
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
            ((ascPochhammer ℝ (r - j)).eval ((d : ℝ) - 1) / (((r - j)! : ℕ) : ℝ))
        else 0 := by
      by_cases hjr : j ≤ r
      · simp only [hjr, ↓reduceIte]
        rw [Finset.sum_eq_single (r - j)]
        · simp [show n + 2 * (r - j) + 2 * j = n + 2 * r by omega]
        · intro k _ hk; simp [show n + 2 * k + 2 * j ≠ n + 2 * r by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hjr, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [show n + 2 * k + 2 * j ≠ n + 2 * r by omega]
    simp_rw [hj_eval]
    rw [sum_range_choose_mul_ascPochhammer_div_factorial_ite hd r]
    by_cases hr0 : r = 0 <;> simp [hr0]
  · have hzero : ∀ j ∈ Finset.range d,
        (∑ k ∈ Finset.range K,
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
            ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
            if n + 2 * k + 2 * j = l then (1 : ℝ) else 0) = 0 := fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ by
        simp [show n + 2 * k + 2 * j ≠ l from fun h ↦ hpar ⟨k + j, by omega⟩]
    rw [Finset.sum_eq_zero hzero]
    simp [show n ≠ l from fun h ↦ hpar ⟨0, by omega⟩]

/-- **Weighted Gegenbauer series for `bsplineFourierMean` on `[-1, 1]`**: for `3 ≤ d`, `n : ℕ`, and
`u ∈ [-1, 1]`, the `(1 - u^2)^{d - 3/2}`-weighted Pochhammer--Gegenbauer partial sums converge to
`bsplineFourierMean d n u`. -/
theorem tendsto_weighted_gegenbauer_bsplineFourierMean {d : ℕ} (hd : 3 ≤ d) (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun K : ℕ ↦
        (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
          (gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range K,
            ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
              ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
                (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1))
      Filter.atTop (𝓝 (bsplineFourierMean d n u)) := by
  have hd2 : 2 ≤ d := by omega
  have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_pos : 0 < (d : ℝ) - 3 / 2 := by linarith
  have hc_pos : 0 < gegenbauerNormConst ((d : ℝ) - 1) := gegenbauerNormConst_pos (by linarith)
  have hpref_nn : 0 ≤ gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ) :=
    div_nonneg hc_pos.le (Nat.cast_nonneg _)
  have hpw_icc : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      Filter.Tendsto (fun K : ℕ ↦ weightedPochhammerPartialSum d n K v)
        Filter.atTop (𝓝 (weightedPochhammerLim d n v)) := by
    intro v hv
    by_cases hv_ioo : v ∈ Set.Ioo (-1 : ℝ) 1
    · exact (tendsto_pochhammerSeriesLim hd2 n hv_ioo).const_mul _
    · have hz : (1 - v ^ 2) ^ ((d : ℝ) - 3 / 2) = 0 := by
        rw [one_sub_sq_eq_zero_of_notMem_Ioo hv hv_ioo, Real.zero_rpow hexp_pos.ne']
      simp [weightedPochhammerPartialSum, weightedPochhammerLim, hz]
  by_cases hu_ioo : u ∈ Set.Ioo (-1 : ℝ) 1
  · obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ :=
      exists_uniform_bound_weighted_pochhammer_gegenbauer_series hd n
    let C₁ : ℝ := (gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ)) * C₀
    have hC₁_nn : 0 ≤ C₁ := mul_nonneg hpref_nn hC₀_nn
    have hSK_bd : ∀ (K : ℕ) (v : ℝ), v ∈ Set.Icc (-1 : ℝ) 1 →
        |weightedPochhammerPartialSum d n K v| ≤ C₁ := by
      intro K v hv
      by_cases hv_ioo : v ∈ Set.Ioo (-1 : ℝ) 1
      · have h1v : 0 ≤ (1 - v ^ 2) ^ ((d : ℝ) - 3 / 2) :=
          Real.rpow_nonneg (by nlinarith [hv.1, hv.2]) _
        rw [weightedPochhammerPartialSum, abs_mul, abs_mul, abs_of_nonneg h1v,
          abs_of_nonneg hpref_nn, mul_right_comm]
        exact (mul_le_mul_of_nonneg_right (hC₀_bd K hv_ioo) hpref_nn).trans_eq (mul_comm _ _)
      · have hz : (1 - v ^ 2) ^ ((d : ℝ) - 3 / 2) = 0 := by
          rw [one_sub_sq_eq_zero_of_notMem_Ioo hv hv_ioo, Real.zero_rpow hexp_pos.ne']
        simpa [weightedPochhammerPartialSum, hz] using hC₁_nn
    have hSK_cont (K : ℕ) : ContinuousOn (weightedPochhammerPartialSum d n K)
        (Set.Icc (-1 : ℝ) 1) := by
      refine ((continuousOn_one_sub_sq_rpow hexp_pos.le).mul continuousOn_const).mul ?_
      exact continuousOn_finset_sum_aux (Finset.range K) fun k _ ↦
        (continuous_const.mul
          ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).continuous.div_const _)
          ).continuousOn
    have hg_cont : ContinuousOn (weightedPochhammerLim d n) (Set.Ioo (-1 : ℝ) 1) :=
      (((continuousOn_one_sub_sq_rpow hexp_pos.le).mono Set.Ioo_subset_Icc_self).mul
        continuousOn_const).mul (continuousOn_pochhammerSeriesLim hd2 n)
    have hg_meas : AEStronglyMeasurable (weightedPochhammerLim d n)
        (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (f := fun K ↦ weightedPochhammerPartialSum d n K)
        (fun K ↦ ((hSK_cont K).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hpw_icc v (Set.Ioc_subset_Icc_self hv)
    have hg_bd : ∀ v ∈ Set.Icc (-1 : ℝ) 1, |weightedPochhammerLim d n v| ≤ C₁ := fun v hv ↦
      le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hpw_icc v hv))
        (.of_forall fun K ↦ hSK_bd K v hv)
    have hg_ivl : IntervalIntegrable (weightedPochhammerLim d n) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine (MeasureTheory.integrableOn_const (C := C₁)
        (hs := measure_Ioc_lt_top.ne)).mono' hg_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs]; exact hg_bd v (Set.Ioc_subset_Icc_self hv)
    have hmom (l : ℕ) :
        ∫ v in (-1 : ℝ)..1, bsplineFourierMean d n v * (hPoly d l).eval v =
          ∫ v in (-1 : ℝ)..1, weightedPochhammerLim d n v * (hPoly d l).eval v := by
      rw [integral_bsplineFourierMean_mul_hPoly hd2 n l]
      let B_l : ℝ := (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) l).eval 1
      have hdct : Filter.Tendsto
          (fun K : ℕ ↦
            ∫ v in (-1 : ℝ)..1, weightedPochhammerPartialSum d n K v * (hPoly d l).eval v)
          Filter.atTop
          (𝓝 (∫ v in (-1 : ℝ)..1, weightedPochhammerLim d n v * (hPoly d l).eval v)) := by
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ : ℝ ↦ C₁ * B_l)
          (fun K ↦ (((hSK_cont K).mono Set.Ioc_subset_Icc_self).mul
            (hPoly d l).continuous.continuousOn).aestronglyMeasurable measurableSet_Ioc)
          (MeasureTheory.integrableOn_const (C := C₁ * B_l) (hs := measure_Ioc_lt_top.ne))
          (fun K ↦ ?_) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hSK_bd K v (Set.Ioc_subset_Icc_self hv))
            (abs_eval_hPoly_le (by omega) l (Set.Ioc_subset_Icc_self hv))
            (abs_nonneg _) hC₁_nn
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          exact (hpw_icc v (Set.Ioc_subset_Icc_self hv)).mul_const _
      have hev : Filter.Tendsto
          (fun K : ℕ ↦
            ∫ v in (-1 : ℝ)..1, weightedPochhammerPartialSum d n K v * (hPoly d l).eval v)
          Filter.atTop (𝓝 (if n = l then (1 : ℝ) else 0)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop l] with K hK
        exact (integral_weightedPochhammerPartialSum_mul_hPoly hd2 n l K hK).symm
      exact tendsto_nhds_unique hev hdct
    have heq_ioo := eqOn_Ioo_of_integral_mul_hPoly_eq (by omega : 1 ≤ d)
      (intervalIntegrable_bsplineFourierMean hd2 n) hg_ivl
      (continuousOn_bsplineFourierMean hd2 n) hg_cont hmom
    rw [heq_ioo hu_ioo]; exact hpw_icc u hu
  · rw [bsplineFourierMean_eq_zero_of_notMem_Ioo hd2 n hu_ioo]
    have hz : (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) = 0 := by
      rw [one_sub_sq_eq_zero_of_notMem_Ioo hu hu_ioo, Real.zero_rpow hexp_pos.ne']
    simp [hz]

/-- **Interior unweighted Pochhammer--Gegenbauer series on `(-1, 1)`**: for `3 ≤ d`, `n : ℕ`, and
`u ∈ (-1, 1)`, the unweighted Pochhammer--Gegenbauer partial sums converge to
`bsplineFourierMean d n u / ((1 - u^2)^{d - 3/2} * (c_{d-1} / (d - 1)!))`. -/
theorem tendsto_pochhammer_gegenbauer_eq_bsplineFourierMean {d : ℕ} (hd : 3 ≤ d) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun K : ℕ ↦
        ∑ k ∈ Finset.range K,
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
            ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
              (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1))
      Filter.atTop
      (𝓝 (bsplineFourierMean d n u /
        ((1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
          (gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ))))) := by
  let W : ℝ := (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
    (gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ))
  have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hW_pos : 0 < W :=
    mul_pos (Real.rpow_pos_of_pos h1u _)
      (div_pos (gegenbauerNormConst_pos (by linarith))
        (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  have hw := (tendsto_weighted_gegenbauer_bsplineFourierMean hd n ⟨hu.1.le, hu.2.le⟩).div_const W
  refine hw.congr fun K ↦ ?_
  dsimp only [W]; exact mul_div_cancel_left₀ _ hW_pos.ne'

end Papers.arxiv_2208_02167

end
