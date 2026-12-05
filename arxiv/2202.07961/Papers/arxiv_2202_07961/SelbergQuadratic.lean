module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.LSeries.ZetaMul

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.Analysis.MellinTransform.UpperTail
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.PartialSum
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.LSeries.Quadratic.RealZero
import TauCeti.NumberTheory.LSeries.SumCoeff

/-!
# Dirichlet Hyperbola Approximation and Normalizer Lower Bound for `1 * χ₁` (`arXiv:2202.07961`)

This module proves the Dirichlet hyperbola summatory approximation for `1 * χ₁` and the
lower bound on `∑_{m ≤ z} (1 * χ₁)(m) / m` in the presence of a real zero `β₁ ∈ [3/4, 1)` of
`L(s, χ₁)`, feeding the exceptional quadratic prime bound in `SelbergQuadraticPrime.lean`.

## Main results

- `norm_sum_zetaMul_sub_le`: Dirichlet hyperbola approximation
  `‖∑_{m ≤ Y} (1 * χ₁)(m) - L(1, χ₁) * Y‖ ≤ 8 * (1 + log q₁) * √(q₁ * Y)`.
- `half_LFunction_one_div_le_sum_zetaMul_div`: lower bound
  `L(1, χ₁) / (2 * (1 - β₁)) ≤ ∑_{m ≤ z} (1 * χ₁)(m) / m` when `L(β₁, χ₁) = 0`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Filter Topology MeasureTheory ArithmeticFunction
open scoped BigOperators Real ComplexOrder

namespace Papers.arxiv_2202_07961

/-! ### 3. Hyperbola method and Selberg sieve bound for quadratic `1 * χ₁` -/

/-- Partial-sum tail bound for `∑_{k > D} χ(k) / k` via Abel summation: for any nonprincipal
character `χ` of level `q` and integer `D ≥ 1`, `‖L(1, χ) - ∑_{k=1}^D χ(k) / k‖ ≤ 2 * q / D`. -/
private lemma norm_LFunction_one_sub_sum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {D : ℕ} (hD : 1 ≤ D) :
    ‖χ.LFunction 1 - ∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ)‖ ≤ 2 * (q : ℝ) / (D : ℝ) := by
  have htend := χ.tendsto_sum_Icc_div_LFunction_one hχ
  -- Show for every `K ≥ D`, `‖∑_{k=D+1}^K χ(k) / k‖ ≤ 2 * q / D`, then pass to the limit `K → ∞`.
  have hfin : ∀ K : ℕ, D ≤ K →
      ‖(∑ k ∈ Finset.Icc 1 K, χ k / (k : ℂ)) - ∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ)‖ ≤
        2 * (q : ℝ) / (D : ℝ) := by
    intro K hDK
    set S : ℕ → ℂ := fun m => ∑ k ∈ Finset.Icc 1 m, χ k
    have hS_bd : ∀ m : ℕ, ‖S m‖ ≤ (q : ℝ) := fun m => χ.norm_sum_Icc_le_level hχ m
    have habel : (∑ k ∈ Finset.Icc 1 K, χ k / (k : ℂ)) - ∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ) =
        S K / (K : ℂ) - S D / (D : ℂ) +
          ∑ m ∈ Finset.Ico D K, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)) := by
      induction K, hDK using Nat.le_induction with
      | base => simp
      | succ M hDM ih =>
          have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
          have hIco : Finset.Ico D (M + 1) = insert M (Finset.Ico D M) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot_ico : M ∉ Finset.Ico D M := by simp
          have hSM : S (M + 1) - S M = χ (M + 1) := by
            simp only [S, hIcc, Finset.sum_insert hnot]
            push_cast; ring
          rw [hIcc, Finset.sum_insert hnot, hIco, Finset.sum_insert hnot_ico]
          have hstep : χ (M + 1) / ((M + 1 : ℕ) : ℂ) =
              S (M + 1) / ((M + 1 : ℕ) : ℂ) - S M / (M : ℂ) +
                S M * (1 / (M : ℂ) - 1 / ((M + 1 : ℕ) : ℂ)) := by
            rw [← hSM]; simp only [div_eq_mul_inv, one_mul]; ring
          push_cast at ih hstep ⊢
          linear_combination ih + hstep
    rw [habel]
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hD hDK)
    have h1 : ‖S K / (K : ℂ)‖ ≤ (q : ℝ) / (K : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hS_bd K) hK_pos.le
    have h2 : ‖S D / (D : ℂ)‖ ≤ (q : ℝ) / (D : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hS_bd D) hD_pos.le
    have h3 : ‖∑ m ∈ Finset.Ico D K, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ ≤
        (q : ℝ) * (1 / (D : ℝ) - 1 / (K : ℝ)) := by
      calc ‖∑ m ∈ Finset.Ico D K, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖
          ≤ ∑ m ∈ Finset.Ico D K, ‖S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Ico D K, (q : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_pos : (0 : ℝ) < (m : ℝ) :=
              Nat.cast_pos.mpr (lt_of_lt_of_le hD (Finset.mem_Ico.mp hm).1)
            have hsub_real : (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)) =
                ((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
            have hsub_nn : 0 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
              rw [sub_nonneg]
              exact div_le_div_of_nonneg_left zero_le_one hm_pos (by exact_mod_cast Nat.le_succ m)
            rw [norm_mul, hsub_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub_nn]
            exact mul_le_mul_of_nonneg_right (hS_bd m) hsub_nn
        _ = (q : ℝ) * ∑ m ∈ Finset.Ico D K, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ = (q : ℝ) * (1 / (D : ℝ) - 1 / (K : ℝ)) := by
            congr 1
            have htel : ∀ N : ℕ, D ≤ N →
                ∑ m ∈ Finset.Ico D N, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
                  1 / (D : ℝ) - 1 / (N : ℝ) := by
              intro N hDN
              induction N, hDN using Nat.le_induction with
              | base => simp
              | succ M hDM ih =>
                  have hIco : Finset.Ico D (M + 1) = insert M (Finset.Ico D M) := by
                    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                  have hnotM : M ∉ Finset.Ico D M := by simp
                  rw [hIco, Finset.sum_insert hnotM, ih]; ring
            exact htel K hDK
    have htri : ‖S K / (K : ℂ) - S D / (D : ℂ) +
        ∑ m ∈ Finset.Ico D K, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ ≤
        ‖S K / (K : ℂ)‖ + ‖S D / (D : ℂ)‖ +
          ‖∑ m ∈ Finset.Ico D K, S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have halg : (q : ℝ) / (K : ℝ) + (q : ℝ) / (D : ℝ) +
        (q : ℝ) * (1 / (D : ℝ) - 1 / (K : ℝ)) = 2 * (q : ℝ) / (D : ℝ) := by ring
    linarith
  have htend_norm : Tendsto
      (fun K : ℕ => ‖(∑ k ∈ Finset.Icc 1 K, χ k / (k : ℂ)) - ∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ)‖)
      atTop (𝓝 ‖χ.LFunction 1 - ∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ)‖) :=
    (htend.sub tendsto_const_nhds).norm
  exact le_of_tendsto htend_norm (eventually_atTop.mpr ⟨D, hfin⟩)

/-- **Dirichlet hyperbola approximation for `1 * χ₁`**: for every nonprincipal character
`χ₁ : DirichletCharacter ℂ q₁` and every `Y ≥ 1`,
`‖∑_{n ≤ Y} χ₁.zetaMul n - χ₁.LFunction 1 * Y‖ ≤ 8 * (1 + log q₁) * √(q₁ * Y)`. -/
theorem norm_sum_zetaMul_sub_le {q₁ : ℕ} [NeZero q₁] (χ₁ : DirichletCharacter ℂ q₁)
    (hχ : χ₁ ≠ 1) {Y : ℝ} (hY : 1 ≤ Y) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ₁.zetaMul n) - χ₁.LFunction 1 * (Y : ℂ)‖ ≤
      8 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * Y) := by
  have hq_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₁)
  have hlogq_nn : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (NeZero.one_le))
  -- First express `∑_{n=1}^{⌊Y⌋₊} χ₁.zetaMul n = ∑_{a=1}^{⌊Y⌋₊} ∑_{b=1}^{⌊Y/a⌋₊} χ₁ b`.
  have hsum_conv : ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ₁.zetaMul n =
      ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ b ∈ Finset.Icc 1 (⌊Y⌋₊ / a), χ₁ b := by
    have h1 : ∀ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        χ₁.zetaMul n = ∑ b ∈ n.divisors, χ₁ b := fun n hn => by
      simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
      refine Finset.sum_congr rfl fun b hb => ?_
      exact (χ₁.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hb).ne').symm
    rw [Finset.sum_congr rfl h1]
    set N := ⌊Y⌋₊
    rw [← Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun n => n.divisors)
        (f := fun x : (_ : ℕ) × ℕ => χ₁ x.2),
      ← Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun a => Finset.Icc 1 (N / a))
        (f := fun x : (_ : ℕ) × ℕ => χ₁ x.2)]
    refine Finset.sum_bij (fun x _ => ⟨x.1 / x.2, x.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n, b⟩ hnb
      obtain ⟨hn, hb⟩ := Finset.mem_sigma.mp hnb
      have hb_pos : 0 < b := Nat.pos_of_mem_divisors hb
      have hbn : b ∣ n := Nat.dvd_of_mem_divisors hb
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hn2 := (Finset.mem_Icc.mp hn).2
      have ha_pos : 1 ≤ n / b := Nat.div_pos (Nat.le_of_dvd hn1 hbn) hb_pos
      have ha_le : n / b ≤ N := (Nat.div_le_self n b).trans hn2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩,
        Finset.mem_Icc.mpr ⟨hb_pos, (Nat.le_div_iff_mul_le ha_pos).mpr ?_⟩⟩
      rw [mul_comm, Nat.div_mul_cancel hbn]; exact hn2
    · rintro ⟨n₁, b₁⟩ h₁ ⟨n₂, b₂⟩ h₂ heq
      have hb1 : b₁ ∣ n₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h₁).2
      have hb2 : b₂ ∣ n₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h₂).2
      have hfst : n₁ / b₁ = n₂ / b₂ := congrArg Sigma.fst heq
      have hsnd : b₁ = b₂ := by
        simpa using congrArg Sigma.snd heq
      have hn_eq : n₁ = n₂ := by
        rw [← Nat.div_mul_cancel hb1, ← Nat.div_mul_cancel hb2, hfst, hsnd]
      exact Sigma.ext hn_eq (by simp [hsnd])
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hab
      have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hb_pos : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hab_le : a * b ≤ N := by
        have := (Nat.le_div_iff_mul_le ha_pos).mp (Finset.mem_Icc.mp hb).2; linarith
      refine ⟨⟨a * b, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos hb_pos,
        hab_le⟩, Nat.mem_divisors.mpr ⟨dvd_mul_left b a, (Nat.mul_pos ha_pos hb_pos).ne'⟩⟩,
        Sigma.ext (Nat.mul_div_cancel a hb_pos) (by simp)⟩
    · rintro ⟨_, _⟩ _; rfl
  by_cases hYq : Y < (q₁ : ℝ)
  · -- Small range `1 ≤ Y < q₁`: bound `‖∑_{n ≤ Y} g(n)‖ ≤ Y * (1 + log q₁)` and `‖L(1, χ₁) * Y‖`.
    have hL1 := χ₁.norm_LFunction_one_le_one_add_log hχ
    have hS_le : ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ₁.zetaMul n‖ ≤ Y * (1 + Real.log (q₁ : ℝ)) := by
      rw [hsum_conv]
      calc ‖∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ b ∈ Finset.Icc 1 (⌊Y⌋₊ / a), χ₁ b‖
          ≤ ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, ‖∑ b ∈ Finset.Icc 1 (⌊Y⌋₊ / a), χ₁ b‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, Y * (a : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
            calc ‖∑ b ∈ Finset.Icc 1 (⌊Y⌋₊ / a), χ₁ b‖
                ≤ ∑ _b ∈ Finset.Icc 1 (⌊Y⌋₊ / a), (1 : ℝ) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => χ₁.norm_le_one b)
              _ = ((⌊Y⌋₊ / a : ℕ) : ℝ) := by simp
              _ ≤ (⌊Y⌋₊ : ℝ) / (a : ℝ) := Nat.cast_div_le
              _ ≤ Y * (a : ℝ)⁻¹ := by
                  rw [← div_eq_mul_inv]
                  exact div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) ha_pos.le
        _ = Y * ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ Y * (1 + Real.log Y) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have hharm := harmonic_le_one_add_log ⌊Y⌋₊
            have hlog_le : Real.log (⌊Y⌋₊ : ℝ) ≤ Real.log Y :=
              Real.log_le_log (Nat.cast_pos.mpr ((Nat.one_le_floor_iff Y).mpr hY))
                (Nat.floor_le (by linarith))
            simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
              hharm.trans (by linarith)
        _ ≤ Y * (1 + Real.log (q₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log (by linarith) hYq.le])
              (by linarith)
    have hY_le_sqrt : Y ≤ Real.sqrt ((q₁ : ℝ) * Y) := by
      rw [Real.le_sqrt (by linarith) (by positivity)]
      nlinarith
    calc ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ₁.zetaMul n) - χ₁.LFunction 1 * (Y : ℂ)‖
        ≤ ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ₁.zetaMul n‖ + ‖χ₁.LFunction 1 * (Y : ℂ)‖ := norm_sub_le _ _
      _ ≤ Y * (1 + Real.log (q₁ : ℝ)) + (1 + Real.log (q₁ : ℝ)) * Y := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          exact add_le_add hS_le (mul_le_mul_of_nonneg_right hL1 (by linarith))
      _ = 2 * (1 + Real.log (q₁ : ℝ)) * Y := by ring
      _ ≤ 8 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * Y) := by nlinarith
  · -- Large range `q₁ ≤ Y`: Dirichlet hyperbola split at `D = ⌊√(q₁ * Y)⌋₊` (`1 ≤ D ≤ ⌊Y⌋₊`).
    push Not at hYq
    set D : ℕ := ⌊Real.sqrt ((q₁ : ℝ) * Y)⌋₊
    set A : ℕ := ⌊Y⌋₊ / D
    have hsqrt_ge1 : 1 ≤ Real.sqrt ((q₁ : ℝ) * Y) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have hq1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
      nlinarith
    have hD_pos : 1 ≤ D := (Nat.one_le_floor_iff _).mpr hsqrt_ge1
    have hD_le_Y : D ≤ ⌊Y⌋₊ := by
      refine Nat.floor_mono ?_
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hD_ge_half : Real.sqrt ((q₁ : ℝ) * Y) / 2 ≤ (D : ℝ) := by
      have h1 := Nat.lt_floor_add_one (Real.sqrt ((q₁ : ℝ) * Y))
      have h2 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
      linarith
    have hD_le_sqrt : (D : ℝ) ≤ Real.sqrt ((q₁ : ℝ) * Y) := Nat.floor_le (by positivity)
    -- Hyperbola identity: `∑_{a*b ≤ N} χ₁ b = ∑_{b ≤ D} χ₁ b * (N / b) + ∑_{a ≤ N / D} ∑_{D < b ≤ N
    -- / a} χ₁ b`.
    set N := ⌊Y⌋₊
    have hhyp : ∑ n ∈ Finset.Icc 1 N, χ₁.zetaMul n =
        (∑ b ∈ Finset.Icc 1 D, χ₁ b * ((N / b : ℕ) : ℂ)) +
        ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Ioc D (N / a), χ₁ b := by
      rw [hsum_conv]
      -- Split `(a, b)` with `a * b ≤ N` into `b ≤ D` and `b > D` (which forces `a ≤ N / D = A`).
      let S_all : Finset ((_ : ℕ) × ℕ) := (Finset.Icc 1 N).sigma fun a => Finset.Icc 1 (N / a)
      let S₁ : Finset ((_ : ℕ) × ℕ) := S_all.filter fun x => x.2 ≤ D
      let S₂ : Finset ((_ : ℕ) × ℕ) := S_all.filter fun x => ¬ x.2 ≤ D
      rw [← Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun a => Finset.Icc 1 (N / a))
          (f := fun x : (_ : ℕ) × ℕ => χ₁ x.2),
        ← Finset.sum_filter_add_sum_filter_not S_all (fun x => x.2 ≤ D)]
      congr 1
      · -- `S₁` reindexed by `b ∈ Icc 1 D`, `a ∈ Icc 1 (N / b)`.
        have h1 : ∑ x ∈ S₁, χ₁ x.2 =
            ∑ b ∈ Finset.Icc 1 D, ∑ _a ∈ Finset.Icc 1 (N / b), χ₁ b := by
          rw [← Finset.sum_sigma (s := Finset.Icc 1 D) (t := fun b => Finset.Icc 1 (N / b))
            (f := fun x : (_ : ℕ) × ℕ => χ₁ x.1)]
          refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
          · rintro ⟨a, b⟩ hx
            obtain ⟨hsig, hbD⟩ := Finset.mem_filter.mp hx
            obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hsig
            have ha1 := (Finset.mem_Icc.mp ha).1
            have hb1 := (Finset.mem_Icc.mp hb).1
            have hab_le : a * b ≤ N := by
              have := (Nat.le_div_iff_mul_le ha1).mp (Finset.mem_Icc.mp hb).2; linarith
            exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbD⟩,
              Finset.mem_Icc.mpr ⟨ha1, (Nat.le_div_iff_mul_le hb1).mpr (by linarith)⟩⟩
          · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
            have hb : b₁ = b₂ := congrArg Sigma.fst heq
            have ha : a₁ = a₂ := by simpa using congrArg Sigma.snd heq
            exact Sigma.ext ha (by simp [hb])
          · rintro ⟨b, a⟩ hx
            obtain ⟨hb, ha⟩ := Finset.mem_sigma.mp hx
            have hb1 := (Finset.mem_Icc.mp hb).1
            have hbD := (Finset.mem_Icc.mp hb).2
            have ha1 := (Finset.mem_Icc.mp ha).1
            have hab_le : b * a ≤ N := by
              have := (Nat.le_div_iff_mul_le hb1).mp (Finset.mem_Icc.mp ha).2; linarith
            have haN : a ≤ N := by nlinarith
            refine ⟨⟨a, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
              ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩,
                Finset.mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le ha1).mpr (by linarith)⟩⟩, hbD⟩, rfl⟩
          · rintro ⟨_, _⟩ _; rfl
        rw [h1]
        refine Finset.sum_congr rfl fun b _ => by simp [mul_comm]
      · -- `S₂` equals `∑_{a ∈ Icc 1 A} ∑_{b ∈ Ioc D (N / a)} χ₁ b`.
        rw [← Finset.sum_sigma (s := Finset.Icc 1 A) (t := fun a => Finset.Ioc D (N / a))
          (f := fun x : (_ : ℕ) × ℕ => χ₁ x.2)]
        refine Finset.sum_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_ (fun _ _ => rfl)
        · rintro ⟨a, b⟩ hx
          obtain ⟨hsig, hnot⟩ := Finset.mem_filter.mp hx
          obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hsig
          have ha1 := (Finset.mem_Icc.mp ha).1
          have hb_gt : D < b := Nat.lt_of_not_ge hnot
          have hab_le : a * b ≤ N := by
            have := (Nat.le_div_iff_mul_le ha1).mp (Finset.mem_Icc.mp hb).2; linarith
          have haA : a ≤ A := (Nat.le_div_iff_mul_le hD_pos).mpr (by nlinarith)
          exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haA⟩,
            Finset.mem_Ioc.mpr ⟨hb_gt, (Finset.mem_Icc.mp hb).2⟩⟩
        · rintro ⟨a, b⟩ hx
          obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hx
          have ha1 := (Finset.mem_Icc.mp ha).1
          have haN : a ≤ N := (Finset.mem_Icc.mp ha).2.trans (Nat.div_le_self N D)
          have hbD := (Finset.mem_Ioc.mp hb).1
          have hb2 := (Finset.mem_Ioc.mp hb).2
          exact ⟨⟨a, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
            ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Icc.mpr ⟨by omega, hb2⟩⟩, by omega⟩, rfl⟩
    rw [hhyp]
    -- Bound `(∑_{b ≤ D} χ₁ b * (N / b) - Y * ∑_{b ≤ D} χ₁ b / b)` by `D`.
    have hpart1 : ‖(∑ b ∈ Finset.Icc 1 D, χ₁ b * ((N / b : ℕ) : ℂ)) -
        (Y : ℂ) * ∑ b ∈ Finset.Icc 1 D, χ₁ b / (b : ℂ)‖ ≤ (D : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc ‖∑ b ∈ Finset.Icc 1 D, (χ₁ b * ((N / b : ℕ) : ℂ) - (Y : ℂ) * (χ₁ b / (b : ℂ)))‖
          ≤ ∑ b ∈ Finset.Icc 1 D, ‖χ₁ b * ((N / b : ℕ) : ℂ) - (Y : ℂ) * (χ₁ b / (b : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _b ∈ Finset.Icc 1 D, (1 : ℝ) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
            have heq : χ₁ b * ((N / b : ℕ) : ℂ) - (Y : ℂ) * (χ₁ b / (b : ℂ)) =
                χ₁ b * ((((N / b : ℕ) : ℝ) - Y / (b : ℝ) : ℝ) : ℂ) := by push_cast; ring
            rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hdiff : |(((N / b : ℕ) : ℝ) - Y / (b : ℝ))| ≤ 1 := by
              have h1 : ((N / b : ℕ) : ℝ) ≤ Y / (b : ℝ) :=
                (Nat.cast_div_le : ((N / b : ℕ) : ℝ) ≤ (N : ℝ) / (b : ℝ)).trans
                  (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (Nat.cast_nonneg b))
              have h2 : Y / (b : ℝ) - 1 ≤ ((N / b : ℕ) : ℝ) := by
                have hdiv : N < (N / b + 1) * b := by
                  have := Nat.div_add_mod N b; have := Nat.mod_lt N hb_pos; nlinarith
                have hY_lt : Y < (N : ℝ) + 1 := Nat.lt_floor_add_one Y
                have hdiv_r : (N : ℝ) + 1 ≤ ((N / b + 1 : ℕ) : ℝ) * (b : ℝ) := by
                  exact_mod_cast hdiv
                rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hb_pos)]
                push_cast at hdiv_r
                linarith
              rw [abs_le]; constructor <;> linarith
            exact (mul_le_mul (χ₁.norm_le_one b) hdiff (abs_nonneg _) zero_le_one).trans
              (by norm_num)
        _ = (D : ℝ) := by simp
    -- Bound `‖Y * (∑_{b ≤ D} χ₁ b / b - L(1, χ₁))‖ ≤ 2 * q₁ * Y / D ≤ 4 * √(q₁ * Y)`.
    have hpart2 : ‖(Y : ℂ) * ∑ b ∈ Finset.Icc 1 D, χ₁ b / (b : ℂ) -
        χ₁.LFunction 1 * (Y : ℂ)‖ ≤ 4 * Real.sqrt ((q₁ : ℝ) * Y) := by
      have heq : (Y : ℂ) * ∑ b ∈ Finset.Icc 1 D, χ₁ b / (b : ℂ) - χ₁.LFunction 1 * (Y : ℂ) =
          -(Y : ℂ) * (χ₁.LFunction 1 - ∑ b ∈ Finset.Icc 1 D, χ₁ b / (b : ℂ)) := by ring
      rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have htail := norm_LFunction_one_sub_sum_le χ₁ hχ hD_pos
      calc Y * ‖χ₁.LFunction 1 - ∑ b ∈ Finset.Icc 1 D, χ₁ b / (b : ℂ)‖
          ≤ Y * (2 * (q₁ : ℝ) / (D : ℝ)) := mul_le_mul_of_nonneg_left htail (by linarith)
        _ ≤ Y * (2 * (q₁ : ℝ) / (Real.sqrt ((q₁ : ℝ) * Y) / 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge_half) (by linarith)
        _ = 4 * Real.sqrt ((q₁ : ℝ) * Y) := by
            have hne : Real.sqrt ((q₁ : ℝ) * Y) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hne]
            rw [Real.sq_sqrt (by positivity)]
            ring
    -- Bound `‖∑_{a=1}^A ∑_{D < b ≤ N/a} χ₁ b‖ ≤ 2 * q₁ * A ≤ 4 * √(q₁ * Y)`.
    have hpart3 : ‖∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Ioc D (N / a), χ₁ b‖ ≤
        4 * Real.sqrt ((q₁ : ℝ) * Y) := by
      have hinner : ∀ a ∈ Finset.Icc 1 A, ‖∑ b ∈ Finset.Ioc D (N / a), χ₁ b‖ ≤ 2 * (q₁ : ℝ) := by
        intro a ha
        by_cases hle : D ≤ N / a
        · have hsplit : (∑ b ∈ Finset.Ioc D (N / a), χ₁ b) =
              (∑ b ∈ Finset.Icc 1 (N / a), χ₁ b) - ∑ b ∈ Finset.Icc 1 D, χ₁ b := by
            have hun : Finset.Icc 1 (N / a) = Finset.Icc 1 D ∪ Finset.Ioc D (N / a) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
            have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D (N / a)) :=
              Finset.disjoint_left.mpr fun x hx1 hx2 => by
                have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Ioc.mp hx2).1; omega
            rw [hun, Finset.sum_union hdisj]; ring
          rw [hsplit]
          exact (norm_sub_le _ _).trans
            (by linarith [χ₁.norm_sum_Icc_le_level hχ (N / a), χ₁.norm_sum_Icc_le_level hχ D])
        · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
      have hA_le : (A : ℝ) ≤ 2 * Real.sqrt (Y / (q₁ : ℝ)) := by
        calc (A : ℝ) ≤ (N : ℝ) / (D : ℝ) := Nat.cast_div_le
          _ ≤ Y / (Real.sqrt ((q₁ : ℝ) * Y) / 2) :=
              div_le_div₀ (by linarith) (Nat.floor_le (by linarith)) (by positivity) hD_ge_half
          _ = 2 * Real.sqrt (Y / (q₁ : ℝ)) := by
              rw [Real.sqrt_mul hq_pos.le, Real.sqrt_div (by linarith)]
              have hne1 : Real.sqrt (q₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
              have hne2 : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
              have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt (by linarith)
              field_simp [hne1, hne2]; linarith
      calc ‖∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Ioc D (N / a), χ₁ b‖
          ≤ ∑ a ∈ Finset.Icc 1 A, ‖∑ b ∈ Finset.Ioc D (N / a), χ₁ b‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ Finset.Icc 1 A, (2 * (q₁ : ℝ)) := Finset.sum_le_sum hinner
        _ = (A : ℝ) * (2 * (q₁ : ℝ)) := by simp
        _ ≤ (2 * Real.sqrt (Y / (q₁ : ℝ))) * (2 * (q₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hA_le (by positivity)
        _ = 4 * Real.sqrt ((q₁ : ℝ) * Y) := by
            rw [Real.sqrt_div (by linarith), Real.sqrt_mul hq_pos.le]
            have hne : Real.sqrt (q₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
            have hsq : Real.sqrt (q₁ : ℝ) ^ 2 = (q₁ : ℝ) := Real.sq_sqrt hq_pos.le
            field_simp [hne]; linarith
    -- Combine: total error `≤ D + 4 √(q₁ Y) + 4 √(q₁ Y) ≤ 9 √(q₁ Y)` — wait: `9 ≤ 8 * (1 + log 3)`!
    have hq3 : (3 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast χ₁.three_le_level_of_ne_one hχ
    have hlog3 : 1 ≤ Real.log (q₁ : ℝ) :=
      (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
        (Real.log_le_log (by norm_num) hq3)
    have hsplit_eq : (∑ b ∈ Finset.Icc 1 D, χ₁ b * ((N / b : ℕ) : ℂ)) +
          (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Ioc D (N / a), χ₁ b) - χ₁.LFunction 1 * (Y : ℂ) =
        ((∑ b ∈ Finset.Icc 1 D, χ₁ b * ((N / b : ℕ) : ℂ)) -
            (Y : ℂ) * ∑ b ∈ Finset.Icc 1 D, χ₁ b / (b : ℂ)) +
          ((Y : ℂ) * ∑ b ∈ Finset.Icc 1 D, χ₁ b / (b : ℂ) - χ₁.LFunction 1 * (Y : ℂ)) +
          (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Ioc D (N / a), χ₁ b) := by ring
    rw [hsplit_eq]
    set T1 : ℂ := (∑ b ∈ Finset.Icc 1 D, χ₁ b * ((N / b : ℕ) : ℂ)) -
      (Y : ℂ) * ∑ b ∈ Finset.Icc 1 D, χ₁ b / (b : ℂ)
    set T2 : ℂ := (Y : ℂ) * ∑ b ∈ Finset.Icc 1 D, χ₁ b / (b : ℂ) - χ₁.LFunction 1 * (Y : ℂ)
    set T3 : ℂ := ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Ioc D (N / a), χ₁ b
    have htri : ‖T1 + T2 + T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ :=
      (norm_add_le (T1 + T2) T3).trans (add_le_add (norm_add_le T1 T2) le_rfl)
    nlinarith [Real.sqrt_nonneg ((q₁ : ℝ) * Y)]

/-- Upper bound `riemannZeta β ≤ 1 - 1 / (1 - β)` for real `β ∈ (0, 1)`. -/
private lemma riemannZeta_re_le_one_sub_inv {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (riemannZeta (β : ℂ)).re ≤ 1 - 1 / (1 - β) := by
  -- Use `riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s`, and show `(riemannZeta₀ s).re ≤ 1` for real
  -- `s ∈ (0, 1)` by identifying `riemannZeta₀ s = 1 + s * ∫_{t > 1} (⌊t⌋₊ - t) * t^{-(s + 1)} dt`.
  let F : ℂ → ℂ := fun s =>
    1 + s * ∫ t in Set.Ioi (1 : ℝ), (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hint_frac : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s +
        1))) (Set.Ioi 1) := by
    intro s hs
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-(s.re + 1))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine ((Measurable.comp Complex.continuous_ofReal.measurable
        ((Measurable.comp (measurable_from_top (f := (Nat.cast : ℕ → ℝ)))
          Nat.measurable_floor).sub measurable_id)).aestronglyMeasurable.mul
        ((continuousOn_of_forall_continuousAt fun t ht =>
          Complex.continuousAt_ofReal_cpow_const _ _
            (Or.inr (zero_lt_one.trans ht).ne')).aestronglyMeasurable
          measurableSet_Ioi))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      have habs : |(⌊t⌋₊ : ℝ) - t| ≤ 1 := by
        have h1 := Nat.floor_le ht0.le
        have h2 := Nat.lt_floor_add_one t
        rw [abs_le]; constructor <;> linarith
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) habs
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re} := by
    have h1 : DifferentiableOn ℂ
        (fun s : ℂ => ∫ t in Set.Ioi (1 : ℝ), (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
        {s : ℂ | 0 < s.re} := by
      refine TauCeti.differentiableOn_integral_mul_cpow_of_isBigO (r := 0) ?_
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : (0 : ℝ) ≤ t := by linarith
      have h1 := Nat.floor_le ht0; have h2 := Nat.lt_floor_add_one t
      rw [Real.rpow_zero, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    exact differentiableOn_const _ |>.add (differentiableOn_id.mul h1)
  have hF_eq : ∀ s : ℂ, 1 < s.re → F s = riemannZeta₀ s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    have hO1 : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (1 : ℕ → ℂ) k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [Real.rpow_one]
    have hζ := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs
      (LSeriesSummable_one_iff.mpr hs) hO1
    rw [LSeries_one_eq_riemannZeta hs] at hζ
    have hsum_eq : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k = ((⌊t⌋₊ : ℝ) : ℂ) := by
      intro t; simp
    simp_rw [hsum_eq] at hζ
    have hint_t : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1) := by
      have heq : Set.EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi 1) := fun t ht => by
        dsimp only
        have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
        conv_lhs => arg 1; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
        congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
      simp only [Complex.ofReal_one, Complex.one_cpow, one_div, neg_div]
      rw [← inv_neg]
      congr 1; ring
    have hint1 : IntegrableOn (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s +
      1))) (Set.Ioi 1) := by
      simpa only [hsum_eq] using
        TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (1 : ℕ → ℂ) hO1 hs
    have hint2 : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
      have heq : Set.EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi 1) := fun t ht => by
        dsimp only
        have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
        conv_lhs => arg 1; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
        congr 1; ring
      exact (integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one).congr_fun
        (fun t ht => (heq ht).symm) measurableSet_Ioi
    have hsub_int : ∫ t in Set.Ioi (1 : ℝ), (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) -
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_; push_cast; ring
    dsimp only [F]
    rw [hsub_int, mul_sub, ← hζ, hint_t, riemannZeta_eq_inv_sub_add hs1]
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub_ne]; ring
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : F =ᶠ[𝓝 (2 : ℂ)] riemannZeta₀ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with z hz
    exact hF_eq z hz
  have hident := (hF_diff.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hopen)
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) hev
  have hβ_eq : riemannZeta₀ (β : ℂ) = F (β : ℂ) := (hident (by simp [hβ0])).symm
  have hβ_ne1 : (β : ℂ) ≠ 1 := fun h => hβ1.ne (by exact_mod_cast h)
  rw [riemannZeta_eq_inv_sub_add hβ_ne1, hβ_eq]
  have hinv_re : (((β : ℂ) - 1)⁻¹).re = -1 / (1 - β) := by
    have : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hne1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne
    have hne2 : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
    field_simp [hne1, hne2]; ring
  have hF_re : (F (β : ℂ)).re ≤ 1 := by
    dsimp only [F]
    have hint_real : (∫ t in Set.Ioi (1 : ℝ),
          (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-((β : ℂ) + 1))).re =
        ∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) - t) * t ^ (-(β + 1)) := by
      have hre := (Complex.reCLM.integral_comp_comm (hint_frac (β : ℂ) (by simp [hβ0]))).symm
      rw [Complex.reCLM_apply] at hre
      refine hre.trans (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Complex.reCLM_apply, show -((β : ℂ) + 1) = ((-(β + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, hint_real]
    have hnonpos : ∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) - t) * t ^ (-(β + 1)) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.floor_le ht0.le))
        (Real.rpow_nonneg ht0.le _)
    nlinarith
  rw [Complex.add_re, hinv_re]
  linarith [show (-1 : ℝ) / (1 - β) = -(1 / (1 - β)) by ring]

/-- Numerical lower bound `2 / 5 < log φ` for the golden ratio. -/
private lemma two_fifth_lt_log_goldenRatio : (2 / 5 : ℝ) < Real.log Real.goldenRatio := by
  have hgr : (3 / 2 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    have : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h1 : Real.log (3 / 2 : ℝ) < Real.log Real.goldenRatio := Real.log_lt_log (by norm_num) hgr
  have h2 : (2 / 5 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_bound (x := (2 / 5 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num [Nat.factorial] at this
    linarith [(abs_le.mp this).2]
  linarith

/-- Analytic continuation identity for `ζ(s) * (L(s, χ₁) - L(1, χ₁))` evaluated at a real zero
`β₁ ∈ [3/4, 1)` of `L(·, χ₁)`, factored out of `half_LFunction_one_div_le_sum_zetaMul_div`. -/
private lemma zeta_mul_neg_LFunction_one_eq_phi {q₁ : ℕ} [NeZero q₁]
    (χ₁ : DirichletCharacter ℂ q₁) (hne : χ₁ ≠ 1) {β₁ : ℝ} (hβ_lo : 3 / 4 ≤ β₁) (hβ_hi : β₁ < 1)
    (hβ_zero : χ₁.LFunction (β₁ : ℂ) = 0) (M : ℕ)
    (hO_tail : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (if k ≤ M then (0 : ℂ) else χ₁.zetaMul k - χ₁.LFunction 1)) =O[atTop]
      fun n => (n : ℝ) ^ (1 / 2 : ℝ)) :
    riemannZeta (β₁ : ℂ) * (-χ₁.LFunction 1) =
      (∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k - χ₁.LFunction 1) / (k : ℂ) ^ (β₁ : ℂ)) +
        (β₁ : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊,
            (if k ≤ M then (0 : ℂ) else χ₁.zetaMul k - χ₁.LFunction 1)) *
            (t : ℂ) ^ (-((β₁ : ℂ) + 1)) := by
  let f_tail : ℕ → ℂ := fun n => if n ≤ M then 0 else χ₁.zetaMul n - χ₁.LFunction 1
  let Φ : ℂ → ℂ := fun s =>
    (∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k - χ₁.LFunction 1) / (k : ℂ) ^ s) +
      s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-(s + 1))
  let G₁ : ℂ → ℂ := fun s =>
    (1 + (s - 1) * riemannZeta₀ s) * (χ₁.LFunction s - χ₁.LFunction 1)
  let G₂ : ℂ → ℂ := fun s => (s - 1) * Φ s
  have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hG₁_diff : DifferentiableOn ℂ G₁ {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    ((differentiable_const 1).add ((differentiable_id.sub (differentiable_const 1)).mul
      differentiable_riemannZeta₀)).mul
      ((DirichletCharacter.differentiable_LFunction hne).sub (differentiable_const _))
      |>.differentiableOn
  have hG₂_diff : DifferentiableOn ℂ G₂ {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    have hsum_d : DifferentiableOn ℂ
        (fun s => ∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k - χ₁.LFunction 1) / (k : ℂ) ^ s)
        {s : ℂ | (1 / 2 : ℝ) < s.re} := by
      refine DifferentiableOn.fun_sum fun k hk => ?_
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      exact (differentiable_const _).div
        (Differentiable.const_cpow differentiable_id (Or.inl hk_ne))
        (fun s => by rw [Complex.cpow_def_of_ne_zero hk_ne]; exact Complex.exp_ne_zero _)
        |>.differentiableOn
    have hint_d := TauCeti.LSeries.differentiableOn_mul_integral_of_isBigO f_tail hO_tail
    exact (differentiableOn_id.sub (differentiableOn_const 1)).mul (hsum_d.add hint_d)
  have hev : G₁ =ᶠ[𝓝 (2 : ℂ)] G₂ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with s hs
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    have hsum_z := χ₁.LSeriesSummable_zetaMul hs
    have hsum_1 : LSeriesSummable (fun _ : ℕ => χ₁.LFunction 1) s := by
      have hfun : (χ₁.LFunction 1 • (1 : ℕ → ℂ)) = fun _ : ℕ => χ₁.LFunction 1 := by
        funext n; simp
      exact hfun ▸ LSeriesSummable.smul (χ₁.LFunction 1) (LSeriesSummable_one_iff.mpr hs)
    have hsum_tail : LSeriesSummable f_tail s := by
      have hdiff := hsum_z.sub hsum_1
      refine hdiff.congr_cofinite ?_
      refine Filter.eventually_cofinite.mpr ((Set.finite_le_nat M).subset fun n hn => ?_)
      simp only [Set.mem_ofPred_eq] at hn
      by_contra hgt
      simp only [Set.mem_ofPred_eq] at hgt
      apply hn
      have hne0 : n ≠ 0 := by omega
      have hnot : ¬ n ≤ M := hgt
      simp [LSeries.term, hne0, f_tail, hnot, sub_div]
    have hL_tail : LSeries f_tail s =
        riemannZeta s * (χ₁.LFunction s - χ₁.LFunction 1) -
          ∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k - χ₁.LFunction 1) / (k : ℂ) ^ s := by
      have hfull : LSeries (fun n => χ₁.zetaMul n - χ₁.LFunction 1) s =
          riemannZeta s * (χ₁.LFunction s - χ₁.LFunction 1) := by
        rw [show (fun n => χ₁.zetaMul n - χ₁.LFunction 1) =
            (⇑χ₁.zetaMul - fun _ => χ₁.LFunction 1) from rfl,
          LSeries_sub hsum_z hsum_1,
          DirichletCharacter.LSeries_zetaMul χ₁ hs]
        have h1 : LSeries (fun _ => χ₁.LFunction 1) s = χ₁.LFunction 1 * riemannZeta s := by
          have hfun : (χ₁.LFunction 1 • (1 : ℕ → ℂ)) = fun _ : ℕ => χ₁.LFunction 1 := by
            funext n; simp
          rw [← hfun, LSeries_smul, LSeries_one_eq_riemannZeta hs]
        rw [h1]; ring
      rw [← hfull]
      have hfin_eq : LSeries (fun n => if n ≤ M then χ₁.zetaMul n - χ₁.LFunction 1 else 0) s =
          ∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k - χ₁.LFunction 1) / (k : ℂ) ^ s := by
        rw [LSeries, tsum_eq_sum (s := Finset.Icc 1 M) (fun n hn => by
          by_cases hn0 : n = 0
          · simp [LSeries.term, hn0]
          · have hgt : ¬ n ≤ M := fun hle => hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩)
            simp [LSeries.term, hn0, hgt])]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [LSeries.term, hk0, (Finset.mem_Icc.mp hk).2]
      rw [← hfin_eq]
      have hsum_fin : LSeriesSummable (fun n => if n ≤
        M then χ₁.zetaMul n - χ₁.LFunction 1 else 0) s :=
        summable_of_ne_finset_zero (s := Finset.Icc 1 M) fun n hn => by
          by_cases hn0 : n = 0
          · simp [LSeries.term, hn0]
          · have hgt : ¬ n ≤ M := fun hle => hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩)
            simp [LSeries.term, hn0, hgt]
      rw [show (fun n => χ₁.zetaMul n - χ₁.LFunction 1) =
          (⇑χ₁.zetaMul - fun _ => χ₁.LFunction 1) from rfl,
        ← LSeries_sub (hsum_z.sub hsum_1) hsum_fin]
      refine LSeries_congr (fun {n} _ => ?_) s
      dsimp only [f_tail, Pi.sub_apply]; split_ifs <;> ring
    have hmul_int := LSeries_eq_mul_integral f_tail (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by linarith) hsum_tail hO_tail
    dsimp only [G₁, G₂, Φ]
    rw [← hmul_int, hL_tail, add_sub_cancel, riemannZeta_eq_inv_sub_add hs1]
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub_ne]
  have hident := (hG₁_diff.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hG₂_diff.analyticOnNhd hopen) (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {s : ℂ | (1 / 2 : ℝ) < s.re}) hev
  have hβ_ident := hident (by simp; linarith : (β₁ : ℂ) ∈ {s : ℂ | (1 / 2 : ℝ) < s.re})
  have hβ_ne1 : (β₁ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hβ_hi.ne (by exact_mod_cast h))
  apply mul_left_cancel₀ hβ_ne1
  dsimp only [G₁, G₂] at hβ_ident
  rw [hβ_zero, zero_sub] at hβ_ident
  rw [← hβ_ident, riemannZeta_eq_inv_sub_add (sub_ne_zero.mp hβ_ne1)]
  field_simp [hβ_ne1]

/-- Elementary lower bound on the Selberg normalizer sum `∑_{m ≤ z} g(m) / m` when `χ₁` has a real
zero `β₁ ∈ [3/4, 1)` and `z ≥ C_z * q₁ ^ 3`. -/
theorem half_LFunction_one_div_le_sum_zetaMul_div {q₁ : ℕ} [NeZero q₁]
    (χ₁ : DirichletCharacter ℂ q₁) (hprim : χ₁.IsPrimitive) (hq : χ₁.IsQuadratic) (hne : χ₁ ≠ 1)
    {β₁ : ℝ} (hβ_lo : 3 / 4 ≤ β₁) (hβ_hi : β₁ < 1) (hβ_zero : χ₁.LFunction (β₁ : ℂ) = 0)
    {z : ℝ} (hz : 2 ^ 16 * (q₁ : ℝ) ^ 4 ≤ z) :
    (χ₁.LFunction 1).re / (2 * (1 - β₁)) ≤
      ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (χ₁.zetaMul m).re / (m : ℝ) := by
  have hq3 : (3 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast χ₁.three_le_level_of_ne_one hne
  have hz_ge4 : 4 ≤ z := by
    have h1 : (1 : ℝ) ≤ (q₁ : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  set M : ℕ := ⌊z⌋₊
  have hM_ge4 : 4 ≤ M := (Nat.le_floor_iff (by linarith)).mpr hz_ge4
  -- Define `f_tail n = if n ≤ M then 0 else χ₁.zetaMul n - χ₁.LFunction 1`.
  let f_tail : ℕ → ℂ := fun n => if n ≤ M then 0 else χ₁.zetaMul n - χ₁.LFunction 1
  set E : ℕ → ℂ := fun n => (∑ k ∈ Finset.Icc 1 n, χ₁.zetaMul k) - χ₁.LFunction 1 * (n : ℂ)
  have hE_bd : ∀ n : ℕ, 1 ≤ n →
      ‖E n‖ ≤ 8 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * (n : ℝ)) := fun n hn => by
    have := norm_sum_zetaMul_sub_le χ₁ hne (Y := (n : ℝ)) (Nat.one_le_cast.mpr hn)
    simpa only [E, Nat.floor_natCast, Complex.ofReal_natCast] using this
  have hftail_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f_tail k =
      if n ≤ M then 0 else E n - E M := by
    intro n
    by_cases hnM : n ≤ M
    · simp only [hnM, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk => by
        have hle : k ≤ M := (Finset.mem_Icc.mp hk).2.trans hnM
        simp [f_tail, hle]
    · simp only [hnM, ↓reduceIte]
      have hun : Finset.Icc 1 n = Finset.Icc 1 M ∪ Finset.Ioc M n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M n) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hun, Finset.sum_union hdisj]
      have hlo : ∑ k ∈ Finset.Icc 1 M, f_tail k = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [f_tail, (Finset.mem_Icc.mp hk).2]
      have hhi : ∑ k ∈ Finset.Ioc M n, f_tail k =
          ∑ k ∈ Finset.Ioc M n, (χ₁.zetaMul k - χ₁.LFunction 1) :=
        Finset.sum_congr rfl fun k hk => by
          have hgt : ¬ k ≤ M := by have := (Finset.mem_Ioc.mp hk).1; omega
          simp [f_tail, hgt]
      rw [hlo, zero_add, hhi, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
        Nat.cast_sub (by omega : M ≤ n)]
      have hsum_z : ∑ k ∈ Finset.Ioc M n, χ₁.zetaMul k =
          (∑ k ∈ Finset.Icc 1 n, χ₁.zetaMul k) - ∑ k ∈ Finset.Icc 1 M, χ₁.zetaMul k := by
        rw [hun, Finset.sum_union hdisj]; ring
      rw [hsum_z]; dsimp only [E]; ring
  have hO_tail : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f_tail k) =O[atTop]
      fun n => (n : ℝ) ^ (1 / 2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (16 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ)) ?_
    filter_upwards [eventually_ge_atTop (M + 1)] with n hn
    rw [hftail_sum, ite_eq_right (fun h => by omega)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_le_n : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have h1 := hE_bd n (by omega)
    have h2 := (hE_bd M (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM_le_n (Nat.cast_nonneg q₁)))
      (by positivity))
    rw [Real.norm_of_nonneg (by positivity), ← Real.sqrt_eq_rpow]
    rw [Real.sqrt_mul (Nat.cast_nonneg q₁)] at h1 h2
    exact (norm_sub_le _ _).trans (by linarith)
  let Φ : ℂ → ℂ := fun s =>
    (∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k - χ₁.LFunction 1) / (k : ℂ) ^ s) +
      s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-(s + 1))
  have hΦ_β : riemannZeta (β₁ : ℂ) * (-χ₁.LFunction 1) = Φ (β₁ : ℂ) :=
    zeta_mul_neg_LFunction_one_eq_phi χ₁ hne hβ_lo hβ_hi hβ_zero M hO_tail
  -- Take real parts of `hΦ_β` and isolate `∑_{k=1}^M g(k) k^{-β₁}`!
  have hre_eq : (χ₁.LFunction 1).re * ((∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-β₁)) -
        (riemannZeta (β₁ : ℂ)).re) =
      (∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k).re * (k : ℝ) ^ (-β₁)) +
        ((β₁ : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))).re := by
    have hL1_im : (χ₁.LFunction 1).im = 0 := by
      have hconj := DirichletCharacter.LFunction_conj_of_isQuadratic hq (Or.inr hne) (s := 1)
      simp only [map_one] at hconj
      have := congrArg Complex.im hconj; simp at this; linarith
    have hζ_im : (riemannZeta (β₁ : ℂ)).im = 0 := by
      have h1 := riemannZeta_conj (β₁ : ℂ)
      simp only [Complex.conj_ofReal] at h1
      have := congrArg Complex.im h1; simp at this; linarith
    have hre := congrArg Complex.re hΦ_β
    dsimp only [Φ] at hre
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, hL1_im, hζ_im] at hre
    simp only [neg_zero, mul_zero, sub_zero, Complex.add_re, Complex.re_sum] at hre
    have hsum_re : ∑ k ∈ Finset.Icc 1 M, ((χ₁.zetaMul k - χ₁.LFunction 1) / (k : ℂ) ^ (β₁ : ℂ)).re =
        (∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k).re * (k : ℝ) ^ (-β₁)) -
          (χ₁.LFunction 1).re * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-β₁) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [div_eq_mul_inv, ← Complex.cpow_neg, show (k : ℂ) = ((k : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow hk_pos.le, mul_comm, Complex.re_ofReal_mul,
        Complex.sub_re]
      ring
    rw [hsum_re] at hre
    linarith
  -- Lower bound `∑_{k=1}^M k^{-β₁} - (riemannZeta β₁).re ≥ (3 / 4) * z ^ (1 - β₁) / (1 - β₁)`.
  have h1mβ_pos : 0 < 1 - β₁ := by linarith
  have hsum_k_ge : (z ^ (1 - β₁) - 1) / (1 - β₁) ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-β₁) := by
    have hstep : ∀ k : ℕ, 1 ≤ k →
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-β₁) ≤ (k : ℝ) ^ (-β₁) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hint : IntervalIntegrable (fun t : ℝ => t ^ (-β₁)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (ContinuousOn.intervalIntegrable (continuousOn_id.rpow_const fun t ht =>
          Or.inl (by
            have h1 : (k : ℝ) ≤ t := by
              rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)] at ht; exact ht.1
            exact (lt_of_lt_of_le hk_pos h1).ne')))
      have hle := intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k) hint
        intervalIntegrable_const fun t ht =>
          Real.rpow_le_rpow_of_nonpos hk_pos ht.1 (by linarith)
      simpa using hle
    have htot : ∫ t in (1 : ℝ)..((M + 1 : ℕ) : ℝ), t ^ (-β₁) ≤
        ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-β₁) := by
      have hind : ∀ m : ℕ, 1 ≤ m →
          ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-β₁) ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-β₁) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simpa using hstep 1 le_rfl
        | succ m hm ih =>
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hi1 : IntervalIntegrable (fun t : ℝ => t ^ (-β₁)) volume (1 : ℝ) ((m +
              1 : ℕ) : ℝ) :=
              ContinuousOn.intervalIntegrable (continuousOn_id.rpow_const fun t ht => Or.inl (by
                rw [Set.uIcc_of_le (by exact_mod_cast Nat.succ_pos m)] at ht
                exact (by linarith [ht.1] : (0 : ℝ) < t).ne'))
            have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (-β₁)) volume ((m + 1 : ℕ) : ℝ)
                ((m + 2 : ℕ) : ℝ) :=
              ContinuousOn.intervalIntegrable (continuousOn_id.rpow_const fun t ht => Or.inl (by
                rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ (m + 1))] at ht
                have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
                exact (by linarith [ht.1] : (0 : ℝ) < t).ne'))
            rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
            linarith [hstep (m + 1) (Nat.succ_pos m)]
      exact hind M (by omega)
    have hval : ∫ t in (1 : ℝ)..((M + 1 : ℕ) : ℝ), t ^ (-β₁) =
        (((M + 1 : ℕ) : ℝ) ^ (1 - β₁) - 1) / (1 - β₁) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < -β₁))]
      have : -β₁ + 1 = 1 - β₁ := by ring
      rw [this, Real.one_rpow]
    have hM1 : z ≤ ((M + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one z; push_cast; linarith
    have hpow_le : z ^ (1 - β₁) ≤ ((M + 1 : ℕ) : ℝ) ^ (1 - β₁) :=
      Real.rpow_le_rpow (by linarith) hM1 h1mβ_pos.le
    calc (z ^ (1 - β₁) - 1) / (1 - β₁)
        ≤ (((M + 1 : ℕ) : ℝ) ^ (1 - β₁) - 1) / (1 - β₁) :=
          div_le_div_of_nonneg_right (by linarith) h1mβ_pos.le
      _ = ∫ t in (1 : ℝ)..((M + 1 : ℕ) : ℝ), t ^ (-β₁) := hval.symm
      _ ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-β₁) := htot
  have hζ_le := riemannZeta_re_le_one_sub_inv (by linarith) hβ_hi
  have hmain_coeff : (3 / 4 : ℝ) * (z ^ (1 - β₁) / (1 - β₁)) ≤
      (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-β₁)) - (riemannZeta (β₁ : ℂ)).re := by
    have hzpow_ge1 : 1 ≤ z ^ (1 - β₁) := Real.one_le_rpow (by linarith) h1mβ_pos.le
    have h4_le : 4 ≤ z ^ (1 - β₁) / (1 - β₁) := by
      rw [le_div_iff₀ h1mβ_pos]; linarith
    have hsum_add : z ^ (1 - β₁) / (1 - β₁) - 1 ≤
        (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-β₁)) - (riemannZeta (β₁ : ℂ)).re := by
      have : (z ^ (1 - β₁) - 1) / (1 - β₁) + (1 / (1 - β₁) - 1) = z ^ (1 - β₁) / (1 - β₁) - 1 := by
        field_simp [h1mβ_pos.ne']; ring
      linarith
    linarith
  -- Upper bound the tail integral by `64 * (1 + log q₁) * √(q₁) * z ^ (1/2 - β₁)`.
  have htail_bd : ‖(β₁ : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))‖ ≤
      128 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * z ^ ((1 / 2 : ℝ) - β₁) := by
    set C_e : ℝ := 16 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ge_half : z / 2 ≤ (M : ℝ) := by
      have := Nat.lt_floor_add_one z; linarith
    have hint_all := TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO f_tail hO_tail
      (s := (β₁ : ℂ)) (by simp; linarith)
    have hsplit_int : ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1)) =
        ∫ t in Set.Ioi (M : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1)) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      rw [← Set.Ioc_union_Ioi_eq_Ioi hM1, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (hint_all.mono_set Set.Ioc_subset_Ioi_self)
        (hint_all.mono_set (Set.Ioi_subset_Ioi hM1))]
      have hzero : ∫ t in Set.Ioc (1 : ℝ) (M : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        have hfl : ⌊t⌋₊ ≤ M := Nat.floor_le_of_le ht.2
        rw [hftail_sum]; simp only [hfl, ↓reduceIte, zero_mul]
      rw [hzero, zero_add]
    rw [hsplit_int, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hdom : IntegrableOn (fun t : ℝ => C_e * t ^ (-(β₁ + 1 / 2))) (Set.Ioi (M : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hM_pos).const_mul C_e
    have hint_le : ‖∫ t in Set.Ioi (M : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))‖ ≤
        ∫ t in Set.Ioi (M : ℝ), C_e * t ^ (-(β₁ + 1 / 2)) := by
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hM_pos.trans ht
      have hfl_ge : M ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht_pos.le).mpr ht.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
      have hsum_le : ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k‖ ≤ C_e * t ^ (1 / 2 : ℝ) := by
        rw [hftail_sum]
        split_ifs with hle
        · rw [norm_zero]; positivity
        · have h1 := hE_bd ⌊t⌋₊ (by omega)
          have h2 := (hE_bd M (by omega)).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfl_ge)
              (Nat.cast_nonneg q₁))) (by positivity))
          have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_pos.le
          have hsq_le : Real.sqrt ((q₁ : ℝ) * (⌊t⌋₊ : ℝ)) ≤
            Real.sqrt (q₁ : ℝ) * t ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg q₁), Real.sqrt_eq_rpow (⌊t⌋₊ : ℝ)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le (by norm_num)) (Real.sqrt_nonneg _)
          have h3 : 8 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * (⌊t⌋₊ : ℝ)) ≤
              8 * (1 + Real.log (q₁ : ℝ)) * (Real.sqrt (q₁ : ℝ) * t ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
          have htri := norm_sub_le (E ⌊t⌋₊) (E M)
          dsimp only [C_e]
          linarith
      calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k‖ * t ^ (-(β₁ + 1))
          ≤ (C_e * t ^ (1 / 2 : ℝ)) * t ^ (-(β₁ + 1)) :=
            mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg ht_pos.le _)
        _ = C_e * t ^ (-(β₁ + 1 / 2)) := by
            rw [mul_assoc, ← Real.rpow_add ht_pos]; congr 2; ring
    have hval : ∫ t in Set.Ioi (M : ℝ), C_e * t ^ (-(β₁ + 1 / 2)) =
        C_e * ((M : ℝ) ^ ((1 / 2 : ℝ) - β₁) / (β₁ - 1 / 2)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hM_pos]
      have h1 : -(β₁ + 1 / 2) + 1 = (1 / 2 : ℝ) - β₁ := by ring
      have h2 : -(M : ℝ) ^ ((1 / 2 : ℝ) - β₁) / ((1 / 2 : ℝ) - β₁) =
          (M : ℝ) ^ ((1 / 2 : ℝ) - β₁) / (β₁ - 1 / 2) := by
        rw [neg_div, ← div_neg]; congr 1; ring
      rw [h1, h2]
    have hMpow : (M : ℝ) ^ ((1 / 2 : ℝ) - β₁) ≤ 2 * z ^ ((1 / 2 : ℝ) - β₁) := by
      have h1 : (M : ℝ) ^ ((1 / 2 : ℝ) - β₁) ≤ (z / 2) ^ ((1 / 2 : ℝ) - β₁) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge_half (by linarith)
      have h2 : (z / 2) ^ ((1 / 2 : ℝ) - β₁) =
          (2 : ℝ) ^ (β₁ - 1 / 2) * z ^ ((1 / 2 : ℝ) - β₁) := by
        rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num),
          mul_comm]
        congr 2; ring
      have h3 : (2 : ℝ) ^ (β₁ - 1 / 2) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : β₁ - 1 / 2 ≤ 1)).trans_eq
          (Real.rpow_one 2)
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    calc β₁ * ‖∫ t in Set.Ioi (M : ℝ),
            (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))‖
        ≤ 1 * (C_e * ((M : ℝ) ^ ((1 / 2 : ℝ) - β₁) / (β₁ - 1 / 2))) :=
          mul_le_mul hβ_hi.le (hint_le.trans_eq hval) (norm_nonneg _) zero_le_one
      _ ≤ C_e * (2 * z ^ ((1 / 2 : ℝ) - β₁) / (1 / 4)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) hMpow (by norm_num) (by linarith)) (by positivity)
      _ = 128 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * z ^ ((1 / 2 : ℝ) - β₁) := by
          dsimp only [C_e]; ring
  -- Upper bound `∑_{k=1}^M g(k) k^{-β₁} ≤ z ^ (1 - β₁) * ∑_{k=1}^M g(k) / k`.
  have hsum_g_le : ∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k).re * (k : ℝ) ^ (-β₁) ≤
      z ^ (1 - β₁) * ∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k).re / (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hk_le : (k : ℝ) ≤ z :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))
    have hg_nn : 0 ≤ (χ₁.zetaMul k).re := by
      have h0 := χ₁.zetaMul_nonneg (MulChar.isQuadratic_iff_sq_eq_one.mp hq) k
      exact (Complex.le_def.mp h0).1
    have hpow : (k : ℝ) ^ (-β₁) = (k : ℝ) ^ (1 - β₁) / (k : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos]; congr 1; ring
    rw [hpow, ← mul_div_assoc, ← mul_div_assoc, mul_comm (z ^ (1 - β₁))]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk_pos.le hk_le h1mβ_pos.le) hg_nn)
      hk_pos.le
  -- Compare the tail error divided by `z ^ (1 - β₁)` with `(1 / 4) * L(1, χ₁).re / (1 - β₁)`.
  have hL1_lo := χ₁.two_mul_log_goldenRatio_div_sqrt_le_LFunction_one_re hprim hq hne
  have hφ_gt : (2 / 5 : ℝ) < Real.log Real.goldenRatio := two_fifth_lt_log_goldenRatio
  have hL1_pos : (4 / 5 : ℝ) / Real.sqrt (q₁ : ℝ) ≤ (χ₁.LFunction 1).re := by
    refine le_trans ?_ hL1_lo
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have htail_small : 128 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) / Real.sqrt z ≤
      (χ₁.LFunction 1).re / (4 * (1 - β₁)) := by
    have hlogq_le : 1 + Real.log (q₁ : ℝ) ≤ 2 * (q₁ : ℝ) ^ (1 / 2 : ℝ) := by
      set u : ℝ := (q₁ : ℝ) ^ (1 / 4 : ℝ)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith) _
      have hu_sq : u ^ 2 = (q₁ : ℝ) ^ (1 / 2 : ℝ) := by
        dsimp only [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      have hlog_eq : Real.log (q₁ : ℝ) = 4 * Real.log u := by
        dsimp only [u]
        rw [Real.log_rpow (by linarith)]
        ring
      have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
      nlinarith [sq_nonneg (u - 1)]
    have hsqrtz_ge : 256 * (q₁ : ℝ) ^ 2 ≤ Real.sqrt z := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      calc (256 * (q₁ : ℝ) ^ 2) ^ 2 = 2 ^ 16 * (q₁ : ℝ) ^ 4 := by ring
        _ ≤ z := hz
    have hnum_le : 128 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) ≤ 256 * (q₁ : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hsq : (q₁ : ℝ) ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) = (q₁ : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hmul := mul_le_mul_of_nonneg_right hlogq_le
        (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ (q₁ : ℝ)) (1 / 2 : ℝ))
      nlinarith
    have hsqrt_le : Real.sqrt (q₁ : ℝ) ≤ (4 / 5 : ℝ) * (q₁ : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    calc 128 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) / Real.sqrt z
        ≤ (256 * (q₁ : ℝ)) / (256 * (q₁ : ℝ) ^ 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hsqrtz_ge
      _ = 1 / (q₁ : ℝ) := by field_simp [show (q₁ : ℝ) ≠ 0 by linarith]
      _ ≤ (4 / 5 : ℝ) / Real.sqrt (q₁ : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
          linarith
      _ ≤ (χ₁.LFunction 1).re := hL1_pos
      _ ≤ (χ₁.LFunction 1).re / (4 * (1 - β₁)) := by
          rw [le_div_iff₀ (by positivity)]
          have : 0 ≤ (χ₁.LFunction 1).re := by
            linarith [div_pos (by norm_num : (0 : ℝ) < 4 / 5)
              (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < q₁))]
          nlinarith
  -- Assemble and divide by `z ^ (1 - β₁) > 0`.
  have hzpow_pos : 0 < z ^ (1 - β₁) := Real.rpow_pos_of_pos (by linarith) _
  have hre_tail : ((β₁ : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f_tail k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))).re ≤
      128 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * z ^ ((1 / 2 : ℝ) - β₁) :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans htail_bd)
  have hL1_nn : 0 ≤ (χ₁.LFunction 1).re := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 4 / 5)
      (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < q₁))]
  have hcomb : (3 / 4 : ℝ) * ((χ₁.LFunction 1).re * (z ^ (1 - β₁) / (1 - β₁))) ≤
      z ^ (1 - β₁) * (∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k).re / (k : ℝ)) +
        128 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * z ^ ((1 / 2 : ℝ) - β₁) := by
    have h1 := mul_le_mul_of_nonneg_left hmain_coeff hL1_nn
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hzpow_pos.le
  have hlhs_eq : (3 / 4 : ℝ) * ((χ₁.LFunction 1).re * (z ^ (1 - β₁) / (1 - β₁))) / z ^ (1 - β₁) =
      3 * (χ₁.LFunction 1).re / (4 * (1 - β₁)) := by
    field_simp [hzpow_pos.ne', h1mβ_pos.ne']
  have hrhs_eq : (z ^ (1 - β₁) * (∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k).re / (k : ℝ)) +
        128 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * z ^ ((1 / 2 : ℝ) - β₁)) /
        z ^ (1 - β₁) =
      (∑ k ∈ Finset.Icc 1 M, (χ₁.zetaMul k).re / (k : ℝ)) +
        128 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) / Real.sqrt z := by
    rw [add_div, mul_div_cancel_left₀ _ hzpow_pos.ne', mul_div_assoc]
    congr 2
    rw [← Real.rpow_sub (by linarith), Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]
    congr 1; ring
  rw [hlhs_eq, hrhs_eq] at hdiv
  have hhalf_eq : (χ₁.LFunction 1).re / (2 * (1 - β₁)) =
      3 * (χ₁.LFunction 1).re / (4 * (1 - β₁)) - (χ₁.LFunction 1).re / (4 * (1 - β₁)) := by
    field_simp [h1mβ_pos.ne']; ring
  linarith


end Papers.arxiv_2202_07961

end
