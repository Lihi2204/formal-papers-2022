module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Almudena Carrera Vazquez, Daniel J. Egger,
   David Ochsner, Stefan Woerner, "Well-conditioned multi-product formulas for hardware-friendly
   Hamiltonian simulation", arXiv:2207.11268, https://arxiv.org/abs/2207.11268, DOI:
   https://doi.org/10.22331/q-2023-07-25-1067. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spin–Boson Circuit Scaling via Stirling's Inequality and the Lambert W Function

This module formalizes the analytical circuit-depth derivation of Section 3 (`main.tex:404-418`)
and Appendix F (`main.tex:882-921`) of `arXiv:2207.11268`.

## Main definitions

- `Papers.arxiv_2207_11268.lambertW`: principal branch $W_0 : [0, \infty) \to [0, \infty)$ of
  the Lambert $W$ function solving $W(z) e^{W(z)} = z$.
- `Papers.arxiv_2207_11268.spinBosonExtrapPoints`: explicit extrapolation count
  $l(y) \in \mathbb{N}$ determined from $2l + 1 \ge \ln y / W(\ln y / e)$ (`main.tex:904`).
- `Papers.arxiv_2207_11268.spinBosonCircuitDepth`: worst-case rescaled deepest-circuit Trotter
  step upper bound $\max(1, t) \cdot l(y)^2$ (`main.tex:913-917`).

## Main results

- `Papers.arxiv_2207_11268.hoorfar_hassani_bounds`: for $z > e$,
  $\ln z - \ln\ln z < W(z) < \ln z$ (`main.tex:907`).
- `Papers.arxiv_2207_11268.stirling_factorial_gt_of_pow_ge`: exact Stirling guarantee
  $(n / e)^n \ge y \implies n! > y$ for all $n \ge 1$ (`main.tex:897`).
- `Papers.arxiv_2207_11268.stirling_eq_iff_rearranged` and
  `Papers.arxiv_2207_11268.stirling_eq_iff_lambertW`: exact equivalence
  $(x / e)^x = y \iff \frac{1}{x} y^{1/x} = e^{-1} \iff x = \frac{\ln y}{W(\ln y / e)}$
  (`main.tex:898-905`).
- `Papers.arxiv_2207_11268.spinBosonExtrapPoints_satisfies_bound`:
  $N_q / (2 l(N_q/\varepsilon_t) + 1)! < \varepsilon_t$ (`main.tex:894`).
- `Papers.arxiv_2207_11268.spinBosonExtrapPoints_isBigO` and
  `Papers.arxiv_2207_11268.spinBosonCircuitDepth_isBigO`: asymptotic bounds
  $l(y) = O(\log y / \log\log y)$ and $k_l = O(t \log^2 y / \log^2\log y)$
  (`main.tex:409, 910, 917`).
- `Papers.arxiv_2207_11268.spinBosonCircuitDepth_isLittleO_s2`: asymptotic separation showing
  MPF circuit depth is $o(\sqrt{t^3 y})$ (hence strictly beats polynomial $S_2$ and $S_1$
  scaling as $y = N_q / \varepsilon_t \to \infty$).
-/

public section

namespace Papers.arxiv_2207_11268

open Asymptotics Filter
open scoped Nat

section LambertW

private lemma lambertWFun_strictMonoOn :
    StrictMonoOn (fun w : ℝ ↦ w * Real.exp w) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hexp_lt : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have hexp_pos : 0 < Real.exp b := Real.exp_pos b
  have h1 : a * Real.exp a ≤ a * Real.exp b := mul_le_mul_of_nonneg_left (le_of_lt hexp_lt) ha0
  have h2 : a * Real.exp b < b * Real.exp b := mul_lt_mul_of_pos_right hab hexp_pos
  exact lt_of_le_of_lt h1 h2

private lemma exists_mul_exp_eq {z : ℝ} (hz : 0 ≤ z) :
    ∃ w : ℝ, 0 ≤ w ∧ w * Real.exp w = z := by
  have hcont : ContinuousOn (fun w : ℝ ↦ w * Real.exp w) (Set.Icc 0 z) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have h0 : (0 : ℝ) * Real.exp 0 = 0 := by simp
  have hz_le : z ≤ z * Real.exp z := by
    have h1 : (1 : ℝ) ≤ Real.exp z := Real.one_le_exp hz
    nlinarith
  have hmem : z ∈ Set.Icc ((0 : ℝ) * Real.exp 0) (z * Real.exp z) := ⟨by linarith, hz_le⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hz hcont hmem
  exact ⟨w, hw_mem.1, hw_eq⟩

/-- Principal branch of the Lambert `W` function on `[0, ∞)`, satisfying
`lambertW z * exp (lambertW z) = z` for all `z ≥ 0` (and `0` for `z < 0`). -/
noncomputable def lambertW (z : ℝ) : ℝ :=
  if hz : 0 ≤ z then Classical.choose (exists_mul_exp_eq hz) else 0

theorem lambertW_nonneg (z : ℝ) : 0 ≤ lambertW z := by
  unfold lambertW
  split_ifs with hz
  · exact (Classical.choose_spec (exists_mul_exp_eq hz)).1
  · exact le_rfl

theorem lambertW_mul_exp {z : ℝ} (hz : 0 ≤ z) :
    lambertW z * Real.exp (lambertW z) = z := by
  unfold lambertW
  simp only [hz, ↓reduceDIte]
  exact (Classical.choose_spec (exists_mul_exp_eq hz)).2

theorem lambertW_pos {z : ℝ} (hz : 0 < z) : 0 < lambertW z := by
  have hnn := lambertW_nonneg z
  have heq := lambertW_mul_exp (le_of_lt hz)
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0, zero_mul] at heq
    linarith
  · exact hpos

theorem lambertW_eq_of_mul_exp {w z : ℝ} (hw : 0 ≤ w) (heq : w * Real.exp w = z) :
    lambertW z = w := by
  have hz : 0 ≤ z := by rw [← heq]; positivity
  exact lambertWFun_strictMonoOn.injOn (lambertW_nonneg z) hw ((lambertW_mul_exp hz).trans heq.symm)

theorem lt_lambertW_iff {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    w < lambertW z ↔ w * Real.exp w < z := by
  conv_rhs => rw [← lambertW_mul_exp hz]
  exact (lambertWFun_strictMonoOn.lt_iff_lt hw (lambertW_nonneg z)).symm

theorem lambertW_lt_iff {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    lambertW z < w ↔ z < w * Real.exp w := by
  conv_rhs => rw [← lambertW_mul_exp hz]
  exact (lambertWFun_strictMonoOn.lt_iff_lt (lambertW_nonneg z) hw).symm

/-- Hoorfar–Hassani (2008) Lambert `W` bounds (`main.tex:907`):
for every `z > e`, `log z - log (log z) < W(z) < log z`. -/
theorem hoorfar_hassani_bounds {z : ℝ} (hz : Real.exp 1 < z) :
    Real.log z - Real.log (Real.log z) < lambertW z ∧ lambertW z < Real.log z := by
  have hz_pos : 0 < z := lt_trans (Real.exp_pos 1) hz
  have hlog_gt1 : 1 < Real.log z := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hz
  have hlog_pos : 0 < Real.log z := by linarith
  have hloglog_pos : 0 < Real.log (Real.log z) := Real.log_pos hlog_gt1
  have hloglog_lt : Real.log (Real.log z) < Real.log z := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have ha_nonneg : 0 ≤ Real.log z - Real.log (Real.log z) := by linarith
  constructor
  · rw [lt_lambertW_iff ha_nonneg (le_of_lt hz_pos)]
    have hexp_a : Real.exp (Real.log z - Real.log (Real.log z)) = z / Real.log z := by
      rw [Real.exp_sub, Real.exp_log hz_pos, Real.exp_log hlog_pos]
    rw [hexp_a]
    have hmul : (Real.log z - Real.log (Real.log z)) * (z / Real.log z) =
        z * (1 - Real.log (Real.log z) / Real.log z) := by
      field_simp [ne_of_gt hlog_pos]
    rw [hmul]
    have hfrac_pos : 0 < Real.log (Real.log z) / Real.log z := div_pos hloglog_pos hlog_pos
    nlinarith
  · rw [lambertW_lt_iff (le_of_lt hlog_pos) (le_of_lt hz_pos)]
    rw [Real.exp_log hz_pos]
    nlinarith

end LambertW

section StirlingAndAlgebraicEquivalence

/-- Exact Stirling guarantee (`main.tex:897`): for any `n ≥ 1`, if `(n / e)^n ≥ y` then `n! > y`. -/
theorem stirling_factorial_gt_of_pow_ge {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : y ≤ ((n : ℝ) / Real.exp 1) ^ n) : y < (n ! : ℝ) := by
  have hst := Stirling.le_factorial_stirling n
  have hpow_pos : 0 < ((n : ℝ) / Real.exp 1) ^ n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact pow_pos (div_pos hn_pos (Real.exp_pos 1)) n
  have hsqrt_gt1 : 1 < Real.sqrt (2 * Real.pi * (n : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hlt : ((n : ℝ) / Real.exp 1) ^ n < Real.sqrt (2 * Real.pi * (n : ℝ)) *
      ((n : ℝ) / Real.exp 1) ^ n := lt_mul_of_one_lt_left hpow_pos hsqrt_gt1
  exact lt_of_le_of_lt hy (lt_of_lt_of_le hlt hst)

/-- Rearrangement in Appendix F (`main.tex:900`): for `x > 0` and `y > 0`,
`(x / e)^x = y ↔ (1 / x) * y^(1 / x) = e⁻¹`. -/
theorem stirling_eq_iff_rearranged {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x / Real.exp 1) ^ x = y ↔ (1 / x) * y ^ (1 / x) = (Real.exp 1)⁻¹ := by
  have hxe_pos : 0 < x / Real.exp 1 := div_pos hx (Real.exp_pos 1)
  constructor
  · intro h
    have hrpow : y ^ (1 / x) = x / Real.exp 1 := by
      rw [← h, ← Real.rpow_mul (le_of_lt hxe_pos), mul_one_div_cancel (ne_of_gt hx), Real.rpow_one]
    rw [hrpow]
    field_simp [ne_of_gt hx, ne_of_gt (Real.exp_pos 1)]
  · intro h
    have hy_rpow : y ^ (1 / x) = x / Real.exp 1 := by
      have h1 := congrArg (x * ·) h
      field_simp [ne_of_gt hx, ne_of_gt (Real.exp_pos 1)] at h1 ⊢
      linarith
    calc
      (x / Real.exp 1) ^ x = (y ^ (1 / x)) ^ x := by rw [hy_rpow]
      _ = y ^ ((1 / x) * x) := (Real.rpow_mul (le_of_lt hy) (1 / x) x).symm
      _ = y := by rw [one_div_mul_cancel (ne_of_gt hx), Real.rpow_one]

/-- Exact Lambert `W` solution in Appendix F (`main.tex:904`): for `x > 0` and `y > 1`,
`(x / e)^x = y ↔ x = log y / W(log y / e)`. -/
theorem stirling_eq_iff_lambertW {x y : ℝ} (hx : 0 < x) (hy : 1 < y) :
    (x / Real.exp 1) ^ x = y ↔ x = Real.log y / lambertW (Real.log y / Real.exp 1) := by
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  have hz_pos : 0 < Real.log y / Real.exp 1 := div_pos hlogy_pos (Real.exp_pos 1)
  set w : ℝ := lambertW (Real.log y / Real.exp 1)
  have hw_pos : 0 < w := lambertW_pos hz_pos
  have hw_eq : w * Real.exp w = Real.log y / Real.exp 1 := lambertW_mul_exp (le_of_lt hz_pos)
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_rpow (div_pos hx (Real.exp_pos 1)), Real.log_div (ne_of_gt hx)
      (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog
    set u : ℝ := Real.log (x / Real.exp 1)
    have hxe : Real.exp u = x / Real.exp 1 := Real.exp_log (div_pos hx (Real.exp_pos 1))
    have hu_eq : u * Real.exp u = Real.log y / Real.exp 1 := by
      rw [hxe]
      have : u = Real.log x - 1 := by
        dsimp [u]
        rw [Real.log_div (ne_of_gt hx) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
      rw [this]
      field_simp [ne_of_gt (Real.exp_pos 1)]
      linarith
    have hu_pos : 0 < u := by
      have : 0 < u * Real.exp u := by rw [hu_eq]; exact hz_pos
      exact pos_of_mul_pos_left this (le_of_lt (Real.exp_pos u))
    have hwu : w = u := lambertW_eq_of_mul_exp (le_of_lt hu_pos) hu_eq
    have hx_eq : x = Real.exp 1 * Real.exp w := by
      rw [hwu, hxe]
      field_simp [ne_of_gt (Real.exp_pos 1)]
    rw [hx_eq]
    have : Real.exp w = (Real.log y / Real.exp 1) / w :=
      eq_div_of_mul_eq (ne_of_gt hw_pos) (by linarith)
    rw [this]
    field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hw_pos]
  · intro hx_eq
    rw [hx_eq]
    have hx_exp : Real.log y / w = Real.exp 1 * Real.exp w := by
      have h1 : Real.log y = Real.exp 1 * (w * Real.exp w) := by
        rw [hw_eq]; field_simp [ne_of_gt (Real.exp_pos 1)]
      rw [h1]
      field_simp [ne_of_gt hw_pos]
    have hbase : (Real.log y / w) / Real.exp 1 = Real.exp w := by
      rw [hx_exp]
      field_simp [ne_of_gt (Real.exp_pos 1)]
    rw [hbase, ← Real.exp_mul, mul_div_cancel₀ _ (ne_of_gt hw_pos), Real.exp_log hy_pos]

end StirlingAndAlgebraicEquivalence

section CircuitScaling

/-- Explicit choice of extrapolation point count `l(y)` for `y = N_q / ε_t` (`main.tex:904`). -/
noncomputable def spinBosonExtrapPoints (y : ℝ) : ℕ :=
  if 1 < y then
    Nat.ceil ((Real.log y / lambertW (Real.log y / Real.exp 1) - 1) / 2)
  else 1

/-- Worst-case rescaled deepest-circuit Trotter-step upper bound `k_l ≤ max(1, t) * l(y)²`
(`main.tex:913-917`). -/
noncomputable def spinBosonCircuitDepth (t y : ℝ) : ℝ :=
  max 1 t * ((spinBosonExtrapPoints y : ℝ) ^ 2)

private lemma rpow_div_exp_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a / Real.exp 1) ^ a ≤ (b / Real.exp 1) ^ b := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have h1 : Real.log ((a / Real.exp 1) ^ a) ≤ Real.log ((b / Real.exp 1) ^ b) := by
    rw [Real.log_rpow (div_pos ha_pos (Real.exp_pos 1)),
      Real.log_rpow (div_pos hb_pos (Real.exp_pos 1)),
      Real.log_div (ne_of_gt ha_pos) (ne_of_gt (Real.exp_pos 1)),
      Real.log_div (ne_of_gt hb_pos) (ne_of_gt (Real.exp_pos 1)),
      Real.log_exp]
    -- Show `a * (log a - 1) ≤ b * (log b - 1)` for `1 ≤ a ≤ b`
    have hlog_b_ge : Real.log a ≤ Real.log b := Real.log_le_log ha_pos hab
    have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg ha
    have hlog_diff : b * (Real.log b - 1) - a * (Real.log a - 1) =
        a * (Real.log b - Real.log a) + (b - a) * (Real.log b - 1) := by ring
    -- Better: by `log(b/a) ≥ 1 - a/b` (i.e. `a * (log b - log a) ≥ a * (1 - a/b)`), wait:
    -- Even simpler: derivative of `u ↦ u * (log u - 1)` is `log u ≥ 0` on `[1, ∞)`!
    have hmono : MonotoneOn (fun u : ℝ ↦ u * (Real.log u - 1)) (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact (continuousOn_id.mul
          ((Real.continuousOn_log.mono (fun u hu ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hu))).sub
            continuousOn_const))
      · intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (interior_subset hu)
        exact (differentiableAt_id.mul
          ((Real.differentiableAt_log (ne_of_gt hu_pos)).sub
            (differentiableAt_const 1))).differentiableWithinAt
      · intro u hu
        have hu1 : 1 ≤ u := interior_subset hu
        have hu_pos : 0 < u := by linarith
        have hd : HasDerivAt (fun s : ℝ ↦ s * (Real.log s - 1)) (Real.log u) u := by
          have h1 := (hasDerivAt_id u).fun_mul ((Real.hasDerivAt_log (ne_of_gt hu_pos)).sub_const 1)
          have hval : 1 * (Real.log u - 1) + u * u⁻¹ = Real.log u := by
            field_simp [ne_of_gt hu_pos]
            ring
          dsimp only [id_eq] at h1
          rw [hval] at h1
          exact h1
        rw [hd.deriv]
        exact Real.log_nonneg hu1
    exact hmono ha (le_trans ha hab) hab
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos ha_pos (Real.exp_pos 1)) _)
    (Real.rpow_pos_of_pos (div_pos hb_pos (Real.exp_pos 1)) _)).mp h1

/-- Appendix F (`\label{eqn:ineq_bound}`, `main.tex:894`): for every `N_q > 0` and target error
`ε_t > 0`, choosing `l = spinBosonExtrapPoints (N_q / ε_t)` guarantees `N_q / (2l + 1)! < ε_t`. -/
theorem spinBosonExtrapPoints_satisfies_bound {Nq εt : ℝ} (hNq : 0 < Nq) (hε : 0 < εt) :
    Nq / ((2 * spinBosonExtrapPoints (Nq / εt) + 1)! : ℝ) < εt := by
  set y : ℝ := Nq / εt
  have hy_pos : 0 < y := div_pos hNq hε
  have hfac_pos : (0 : ℝ) < ((2 * spinBosonExtrapPoints y + 1)! : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  rw [div_lt_iff₀ hfac_pos]
  suffices hy_lt : y < ((2 * spinBosonExtrapPoints y + 1)! : ℝ) by
    have hNq_eq : Nq = y * εt := (div_mul_cancel₀ Nq (ne_of_gt hε)).symm
    rw [hNq_eq]
    nlinarith
  unfold spinBosonExtrapPoints
  split_ifs with hy1
  · set w : ℝ := lambertW (Real.log y / Real.exp 1)
    set x : ℝ := Real.log y / w
    have hlogy_pos : 0 < Real.log y := Real.log_pos hy1
    have hz_pos : 0 < Real.log y / Real.exp 1 := div_pos hlogy_pos (Real.exp_pos 1)
    have hw_pos : 0 < w := lambertW_pos hz_pos
    have hx_eq : x = Real.exp 1 * Real.exp w := by
      have hw : w * Real.exp w = Real.log y / Real.exp 1 := lambertW_mul_exp (le_of_lt hz_pos)
      have h1 : Real.log y = Real.exp 1 * (w * Real.exp w) := by
        rw [hw]; field_simp [ne_of_gt (Real.exp_pos 1)]
      dsimp [x]
      rw [h1]
      field_simp [ne_of_gt hw_pos]
    have hx_gt_e : Real.exp 1 < x := by
      rw [hx_eq]
      exact lt_mul_of_one_lt_right (Real.exp_pos 1) (Real.one_lt_exp_iff.mpr hw_pos)
    have hx_ge1 : 1 ≤ x := le_of_lt (lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hx_gt_e)
    have hpow_y : (x / Real.exp 1) ^ x = y :=
      (stirling_eq_iff_lambertW (by linarith) hy1).mpr rfl
    set l : ℕ := Nat.ceil ((x - 1) / 2)
    have hx_le_n : x ≤ ((2 * l + 1 : ℕ) : ℝ) := by
      have hc : (x - 1) / 2 ≤ (l : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    have hmono := rpow_div_exp_mono hx_ge1 hx_le_n
    rw [hpow_y, Real.rpow_natCast] at hmono
    exact stirling_factorial_gt_of_pow_ge (by omega : 1 ≤ 2 * l + 1) hmono
  · have hy_le1 : y ≤ 1 := not_lt.mp hy1
    have hfac3 : ((2 * 1 + 1)! : ℝ) = 6 := by norm_num [Nat.factorial]
    linarith

/-- Explicit non-asymptotic upper bound for `y > exp(exp 2)`:
`spinBosonExtrapPoints y ≤ 4 * log y / log (log y)`. -/
theorem spinBosonExtrapPoints_le_explicit {y : ℝ} (hy : Real.exp (Real.exp 2) < y) :
    (spinBosonExtrapPoints y : ℝ) ≤ 4 * (Real.log y / Real.log (Real.log y)) := by
  have he2_gt1 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hy_gt1 : 1 < y := lt_trans (Real.one_lt_exp_iff.mpr (by positivity)) hy
  have hlogy_gt : Real.exp 2 < Real.log y := by
    rw [← Real.log_exp (Real.exp 2)]
    exact Real.log_lt_log (Real.exp_pos _) hy
  have hz_gt_e : Real.exp 1 < Real.log y / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos 1), ← Real.exp_add]
    norm_num
    exact hlogy_gt
  have hhh := (hoorfar_hassani_bounds hz_gt_e).1
  set z : ℝ := Real.log y / Real.exp 1
  have hlogz_gt1 : 1 < Real.log z := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hz_gt_e
  have hlogz_pos : 0 < Real.log z := by linarith
  have hloglogz_le : Real.log (Real.log z) ≤ Real.log z / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlogz_pos (Real.exp_pos 1))
    rw [Real.log_div (ne_of_gt hlogz_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h1
    linarith
  have hlogz_eq : Real.log z = Real.log (Real.log y) - 1 := by
    dsimp [z]
    rw [Real.log_div (ne_of_gt (lt_trans (Real.exp_pos 2) hlogy_gt)) (ne_of_gt (Real.exp_pos 1)),
      Real.log_exp]
  have hll_gt2 : 2 < Real.log (Real.log y) := by
    have : Real.log (Real.exp 2) < Real.log (Real.log y) :=
      Real.log_lt_log (Real.exp_pos 2) hlogy_gt
    rwa [Real.log_exp] at this
  have hlogz_half : Real.log (Real.log y) / 2 < Real.log z := by linarith
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h1_sub_inv_e : (1 / 2 : ℝ) < 1 - (Real.exp 1)⁻¹ := by
    have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num; exact he_gt2
    linarith
  have hw_lower : Real.log (Real.log y) / 4 < lambertW z := by
    have h1 : (1 - (Real.exp 1)⁻¹) * Real.log z ≤ Real.log z - Real.log (Real.log z) := by
      have : Real.log z / Real.exp 1 = (Real.exp 1)⁻¹ * Real.log z := by
        rw [div_eq_mul_inv, mul_comm]
      linarith
    have h2 : (1 / 2 : ℝ) * Real.log z < (1 - (Real.exp 1)⁻¹) * Real.log z :=
      mul_lt_mul_of_pos_right h1_sub_inv_e hlogz_pos
    linarith
  have hll_pos : 0 < Real.log (Real.log y) := by linarith
  have hlogy_pos : 0 < Real.log y := lt_trans (Real.exp_pos 2) hlogy_gt
  have hx_le : Real.log y / lambertW z ≤ 4 * (Real.log y / Real.log (Real.log y)) := by
    have hw_pos : 0 < lambertW z := lt_trans (by positivity) hw_lower
    rw [mul_div_assoc', div_le_div_iff₀ hw_pos hll_pos]
    nlinarith
  -- Compare `Nat.ceil ((x - 1) / 2) ≤ (x - 1) / 2 + 1 = (x + 1) / 2 ≤ x ≤ 4 * log y / log log y`
  unfold spinBosonExtrapPoints
  simp only [hy_gt1, ↓reduceIte]
  have hceil : (Nat.ceil ((Real.log y / lambertW z - 1) / 2) : ℝ) <
      (Real.log y / lambertW z - 1) / 2 + 1 := Nat.ceil_lt_add_one (by
        have hw_pos : 0 < lambertW z := lt_trans (by positivity) hw_lower
        have hx_gt1 : 1 < Real.log y / lambertW z := by
          have : lambertW z < Real.log z := (hoorfar_hassani_bounds hz_gt_e).2
          have h1 : Real.log z < Real.log y := by
            linarith [Real.log_le_sub_one_of_pos hlogy_pos]
          exact (one_lt_div hw_pos).mpr (lt_trans this h1)
        linarith)
  have hx_ge1 : 1 ≤ Real.log y / lambertW z := by
    have hw_pos : 0 < lambertW z := lt_trans (by positivity) hw_lower
    have : lambertW z < Real.log z := (hoorfar_hassani_bounds hz_gt_e).2
    have h1 : Real.log z < Real.log y := by
      linarith [Real.log_le_sub_one_of_pos hlogy_pos]
    exact le_of_lt ((one_lt_div hw_pos).mpr (lt_trans this h1))
  linarith

private lemma log_and_loglog_gt_of_gt {y : ℝ} (hy : Real.exp (Real.exp 2) < y) :
    Real.exp 2 < Real.log y ∧ 2 < Real.log (Real.log y) := by
  have hlogy_gt : Real.exp 2 < Real.log y := by
    rw [← Real.log_exp (Real.exp 2)]
    exact Real.log_lt_log (Real.exp_pos _) hy
  have hll_gt : 2 < Real.log (Real.log y) := by
    have : Real.log (Real.exp 2) < Real.log (Real.log y) :=
      Real.log_lt_log (Real.exp_pos 2) hlogy_gt
    rwa [Real.log_exp] at this
  exact ⟨hlogy_gt, hll_gt⟩

/-- Appendix F (`\label{eqn:bound_small_time}`, `main.tex:910`):
`l(y) = O(log y / log (log y))` as `y = N_q / ε_t → ∞`. -/
theorem spinBosonExtrapPoints_isBigO :
    (fun y : ℝ ↦ (spinBosonExtrapPoints y : ℝ)) =O[atTop]
      fun y : ℝ ↦ Real.log y / Real.log (Real.log y) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 2))] with y hy
  have hle := spinBosonExtrapPoints_le_explicit hy
  obtain ⟨hlogy_gt, hll_gt⟩ := log_and_loglog_gt_of_gt hy
  have hfrac_nn : 0 ≤ Real.log y / Real.log (Real.log y) :=
    div_nonneg (le_of_lt (lt_trans (Real.exp_pos 2) hlogy_gt)) (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hfrac_nn]
  exact hle

/-- Section 3 / Appendix F (`\label{eq:spin_circuit_scaling}`,
`main.tex:409, 917`): for any simulation time `t > 0`, the rescaled deepest-circuit Trotter depth
`k_l` scales as `O(t * (log y)² / (log (log y))²)` as `y = N_q / ε_t → ∞`. -/
theorem spinBosonCircuitDepth_isBigO {t : ℝ} (ht : 0 < t) :
    (fun y : ℝ ↦ spinBosonCircuitDepth t y) =O[atTop]
      fun y : ℝ ↦ t * (Real.log y) ^ 2 / (Real.log (Real.log y)) ^ 2 := by
  refine IsBigO.of_bound (16 * (max 1 t / t)) ?_
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 2))] with y hy
  have hle := spinBosonExtrapPoints_le_explicit hy
  obtain ⟨hlogy_gt, hll_gt⟩ := log_and_loglog_gt_of_gt hy
  have hfrac_nn : 0 ≤ Real.log y / Real.log (Real.log y) :=
    div_nonneg (le_of_lt (lt_trans (Real.exp_pos 2) hlogy_gt)) (by linarith)
  have hsq : ((spinBosonExtrapPoints y : ℝ) ^ 2) ≤
      16 * ((Real.log y) ^ 2 / (Real.log (Real.log y)) ^ 2) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    rw [mul_pow, div_pow] at h1
    linarith
  have hmax_nn : 0 ≤ max 1 t := le_trans zero_le_one (le_max_left 1 t)
  have hnorm1 : ‖spinBosonCircuitDepth t y‖ = max 1 t * ((spinBosonExtrapPoints y : ℝ) ^ 2) := by
    rw [spinBosonCircuitDepth, Real.norm_of_nonneg (by positivity)]
  have hnorm2 : ‖t * (Real.log y) ^ 2 / (Real.log (Real.log y)) ^ 2‖ =
      t * ((Real.log y) ^ 2 / (Real.log (Real.log y)) ^ 2) := by
    rw [mul_div_assoc, Real.norm_of_nonneg (by positivity)]
  rw [hnorm1, hnorm2]
  have hcancel : 16 * (max 1 t / t) * (t * ((Real.log y) ^ 2 / (Real.log (Real.log y)) ^ 2)) =
      max 1 t * (16 * ((Real.log y) ^ 2 / (Real.log (Real.log y)) ^ 2)) := by
    field_simp [ne_of_gt ht]
  rw [hcancel]
  exact mul_le_mul_of_nonneg_left hsq hmax_nn

/-- Asymptotic separation (`main.tex:181, 411, 414-416`): for any fixed `t > 0`, the MPF circuit
depth is `o(√(t³ y))` as `y = N_q / ε_t → ∞` (hence strictly smaller than both `S₂`'s
`O(√(t³ N_q² / ε_t))` and `S₁`'s `O(t² N_q / ε_t)` scaling). -/
theorem spinBosonCircuitDepth_isLittleO_s2 {t : ℝ} (ht : 0 < t) :
    (fun y : ℝ ↦ spinBosonCircuitDepth t y) =o[atTop]
      fun y : ℝ ↦ Real.sqrt (t ^ 3 * y) := by
  have hO := spinBosonCircuitDepth_isBigO ht
  refine hO.trans_isLittleO ?_
  -- Show `(log y)^2 = o(y^(1/2))` since `log y = o(y^(1/4))`
  have hlog_o : Real.log =o[atTop] fun y : ℝ ↦ y ^ ((1 : ℝ) / 4) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hlog2_o : (fun y : ℝ ↦ (Real.log y) ^ 2) =o[atTop] fun y : ℝ ↦ Real.sqrt y := by
    have hmul := hlog_o.mul hlog_o
    refine hmul.congr' (Eventually.of_forall fun y ↦ by ring) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [← Real.rpow_add hy, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hden_ge1 : (fun y : ℝ ↦ t * (Real.log y) ^ 2 / (Real.log (Real.log y)) ^ 2) =O[atTop]
      fun y : ℝ ↦ (Real.log y) ^ 2 := by
    refine IsBigO.of_bound t ?_
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 2))] with y hy
    obtain ⟨_, hll_gt⟩ := log_and_loglog_gt_of_gt hy
    have hsq_ge1 : 1 ≤ (Real.log (Real.log y)) ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
    exact div_le_self (by positivity) hsq_ge1
  have hsqrt_scale : (fun y : ℝ ↦ Real.sqrt y) =O[atTop] fun y : ℝ ↦ Real.sqrt (t ^ 3 * y) := by
    refine IsBigO.of_bound ((Real.sqrt (t ^ 3))⁻¹) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.sqrt_mul (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    have hst : Real.sqrt (t ^ 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    rw [inv_mul_cancel_left₀ hst]
  exact hden_ge1.trans_isLittleO (hlog2_o.trans_isBigO hsqrt_scale)

end CircuitScaling

end Papers.arxiv_2207_11268
