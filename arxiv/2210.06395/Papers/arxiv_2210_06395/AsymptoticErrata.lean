/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2210_06395.OneDimAsymptotics

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Formalization Notes 1–3 Disproofs for `arXiv:2210.06395`

Standard-Lean-axiom disproofs of three Case-1 source discrepancies in Fabio Ciolli and Francesco
Fidaleo, *"Spectral actions for $q$-particles and their asymptotics"* (`arXiv:2210.06395`,
`asyquJTPArev.tex`):

1. **Erratum 1 (`asyquJTPArev.tex:805–807`)**: the 1D massive `q = 0` Jacobi theta identity and
   `o(β^∞)` asymptotic omit the activity prefactor `z`.
2. **Erratum 2 (`asyquJTPArev.tex:826–831`)**: the literal infinite Euler–Maclaurin series in
   `\eqref{berrie}` diverges at `q = -1, z = c = h = L = 1` for every `β > 0`.
3. **Erratum 3 (`asyquJTPArev.tex:868, 874`, `fig.png`)**: condition `(b)` (`|g^{(2n)}(0)|^{1/(2n)}`
   bounded) fails for `g(x) = (2 e^x - 1)⁻¹` (`q = 1, z = 1/2`), as `|g^{(2n)}(0)|^{1/(2n)} → +∞`.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2210_06395

/-- **Erratum 1a** (`asyquJTPArev.tex:805–806`): the displayed 1D massive `q = 0` Jacobi theta
formula omits the activity prefactor `z`. At `m = L = h = β = 1, z = 2`, the actual spectral
action `torusMassiveNumber 1 1 1 1 0 1 2` is strictly twice the printed right-hand side. -/
theorem erratum_oneDimMassive_missing_z :
    ¬ (∀ m L h β z : ℝ, 0 < m → 0 < L → 0 < h → 0 < β → 0 < z →
      torusMassiveNumber 1 h m L 0 β z =
        Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β +
          2 * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β *
            ∑' n : ℕ, Real.exp
              (-2 * m * L ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (h ^ 2 * β))) := by
  intro hforall
  have hval := hforall 1 1 1 1 2 one_pos one_pos one_pos one_pos (by norm_num)
  have hθ := torusMassiveNumber_one_zero_eq_theta (h := 1) (m := 1) (L := 1) (β := 1) (z := 2)
    one_pos one_pos one_pos one_pos (by norm_num)
  set S : ℝ :=
    ∑' n : ℕ, Real.exp (-2 * 1 * 1 ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (1 ^ 2 * 1))
  set R : ℝ := Real.sqrt (2 * 1 * Real.pi) * 1 / Real.sqrt 1 +
    2 * Real.sqrt (2 * 1 * Real.pi) * 1 / Real.sqrt 1 * S
  have hR_pos : 0 < R := by
    have hsqrt : 0 < Real.sqrt (2 * 1 * Real.pi) * 1 / Real.sqrt 1 := by positivity
    have hS : 0 ≤ S := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have hprod : 0 ≤ 2 * Real.sqrt (2 * 1 * Real.pi) * 1 / Real.sqrt 1 * S :=
      mul_nonneg (by positivity) hS
    dsimp only [R]
    linarith
  have hθ' : torusMassiveNumber 1 1 1 1 0 1 2 = 2 * R := by
    rw [hθ]
    dsimp only [R, S]
    ring
  linarith

/-- **Erratum 1b** (`asyquJTPArev.tex:807`): the 1D massive `q = 0` `o(β^∞)` asymptotic claim also
omits the activity factor `z`, failing at `m = L = h = 1, z = 2`. -/
theorem erratum_oneDimMassive_asymptotic_missing_z :
    ¬ (∀ m L h z : ℝ, 0 < m → 0 < L → 0 < h → 0 < z →
      IsLittleORapidDecay fun β : ℝ ↦
        torusMassiveNumber 1 h m L 0 β z - Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β) := by
  intro hforall
  have hbad := (isLittleORapidDecay_def _).mp
    (hforall 1 1 1 2 one_pos one_pos one_pos (by norm_num)) 0
  have hgood := (isLittleORapidDecay_def _).mp
    (torusMassiveNumber_one_zero_asymptotic (h := 1) (m := 1) (L := 1) (z := 2)
      one_pos one_pos one_pos (by norm_num)) 0
  have hdiff : (fun β : ℝ ↦ Real.sqrt (2 * 1 * Real.pi) * 1 / Real.sqrt β) =o[𝓝[>] 0]
      fun β : ℝ ↦ β ^ 0 := by
    refine (hbad.sub hgood).congr' ?_ EventuallyEq.rfl
    filter_upwards with β
    ring
  have hbd_ev := isLittleO_iff.mp hdiff one_pos
  obtain ⟨β, hle1, hβ_pos, hβ_lt1⟩ := (hbd_ev.and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  rw [pow_zero, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hle1
  have hsqrt_lt : Real.sqrt β < 1 := by
    calc Real.sqrt β < Real.sqrt 1 := Real.sqrt_lt_sqrt hβ_pos.le hβ_lt1
      _ = 1 := Real.sqrt_one
  have hpi_gt : (1 : ℝ) < Real.sqrt (2 * 1 * Real.pi) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have hgt1 : 1 < Real.sqrt (2 * 1 * Real.pi) / Real.sqrt β :=
    (one_lt_div (Real.sqrt_pos.mpr hβ_pos)).mpr (hsqrt_lt.trans hpi_gt)
  linarith

/-! #### Erratum 2: Divergence of Literal `\eqref{berrie}` Series at `q = -1` (`L826–831`) -/

private def fermiKernel (x : ℝ) : ℝ := (Real.exp x + 1)⁻¹

private def fermiCoeff (n : ℕ) : ℝ :=
  if n = 0 then 1 / 2
  else if Odd n then
    (_root_.bernoulli (n + 1) : ℝ) * (1 - (2 : ℝ) ^ (n + 1)) / ((n + 1).factorial : ℝ)
  else 0

private lemma fermiCoeff_one_le_radius :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ fermiCoeff).radius := by
  refine FormalMultilinearSeries.le_radius_of_bound
    (FormalMultilinearSeries.ofScalars ℝ fermiCoeff) 2 (r := 1) fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, NNReal.coe_one, one_pow, mul_one]
  dsimp only [fermiCoeff]
  split_ifs with h0 hodd
  · norm_num
  · obtain ⟨m, rfl⟩ := hodd
    have hm_rew : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hm_rew]
    have hb := Bernoulli.abs_bernoulli_le_factorial (m + 1)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hb
    have hfac : (0 : ℝ) < ((2 * (m + 1)).factorial : ℝ) := by positivity
    have hpow2 : |1 - (2 : ℝ) ^ (2 * (m + 1))| ≤ (2 : ℝ) ^ (2 * (m + 1)) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 1)) := one_le_pow₀ (by norm_num)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge1)]
      linarith
    have h2pow : (2 : ℝ) ^ (2 * (m + 1)) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
    have hpi1 : (1 : ℝ) ≤ Real.pi ^ (2 * m + 1) := one_le_pow₀ (by linarith [Real.two_le_pi])
    rw [abs_div, abs_mul, abs_of_pos hfac]
    calc
      |(_root_.bernoulli (2 * (m + 1)) : ℝ)| * |1 - (2 : ℝ) ^ (2 * (m + 1))| /
            ((2 * (m + 1)).factorial : ℝ)
          ≤ (((2 * (m + 1)).factorial : ℝ) / (2 * Real.pi) ^ (2 * m + 1)) *
              (2 : ℝ) ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) := by gcongr
      _ = 2 / Real.pi ^ (2 * m + 1) := by
          rw [h2pow, mul_pow]
          field_simp [hfac.ne', Real.pi_pos.ne']
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left zero_le_two zero_lt_one hpi1
      _ = 2 := div_one 2
  · rw [abs_zero]; norm_num

private lemma fermiKernel_eq_one_sub_tanh_div_two (x : ℝ) :
    fermiKernel x = (1 - Real.tanh (x / 2)) / 2 := by
  rw [fermiKernel, Real.tanh_eq]
  have hexp : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := Real.exp_neg (x / 2)
  have hp : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hden1 : Real.exp (x / 2) + (Real.exp (x / 2))⁻¹ ≠ 0 := by positivity
  have hden2 : Real.exp (x / 2) * Real.exp (x / 2) + 1 ≠ 0 := by positivity
  rw [hexp, hneg]
  field_simp [hp, hden1, hden2]
  ring

private lemma fermiKernel_eq_ofScalarsSum {x : ℝ} (hx : |x| < Real.pi) :
    fermiKernel x = FormalMultilinearSeries.ofScalarsSum (E := ℝ) fermiCoeff x := by
  rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum, fermiKernel_eq_one_sub_tanh_div_two]
  have hx2 : |x / 2| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact div_lt_div_of_pos_right hx zero_lt_two
  have htan := (Bernoulli.hasSum_rescaled_bernoulli_div_factorial hx2).mul_left (1 / 2 : ℝ)
  have h0 : HasSum (fun n : ℕ ↦ if n = 0 then (1 / 2 : ℝ) else 0) (1 / 2) :=
    hasSum_ite_eq 0 (1 / 2 : ℝ)
  have hodd_sub :
      HasSum (fun m : ℕ ↦ fermiCoeff (2 * m + 1) * x ^ (2 * m + 1)) (-Real.tanh (x / 2) / 2) := by
    have htan' :
        HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) *
          ((_root_.bernoulli (2 * m + 2) : ℝ) * ((4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)) /
            ((2 * m + 2).factorial : ℝ) * (x / 2) ^ (2 * m + 1))) (-Real.tanh (x / 2) / 2) := by
      convert htan using 1
      ring
    refine htan'.congr_fun fun m ↦ ?_
    simp only [fermiCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      odd_two_mul_add_one, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
    have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m + 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    have h16 : (16 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (4 * m + 4) := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; ring
    have h2 : (2 : ℝ) ^ (4 * m + 4) = (2 : ℝ) ^ (2 * m + 2) * (2 : ℝ) ^ (2 * m + 2) := by
      rw [← pow_add]; congr 1; ring
    have h2_eq : (2 : ℝ) ^ (2 * m + 2) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ']
    rw [h4, h16, h2, div_pow]
    field_simp [(pow_pos (zero_lt_two : (0 : ℝ) < 2) (2 * m + 1)).ne',
      (pow_pos (zero_lt_two : (0 : ℝ) < 2) (2 * m + 2)).ne']
    rw [h2_eq]
    ring
  let g₁ : ℕ → ℝ := fun n ↦ if Odd n then fermiCoeff n * x ^ n else 0
  have hodd_full : HasSum g₁ (-Real.tanh (x / 2) / 2) := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b h ↦ by dsimp at h; omega
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mp (hodd_sub.congr_fun fun m ↦ ?_)
    · have hnot : ¬ Odd n := by
        rintro ⟨k, rfl⟩
        exact hn ⟨k, rfl⟩
      simp [g₁, hnot]
    · simp [g₁]
  have htot := h0.add hodd_full
  have hcongr : (fun n : ℕ ↦ (if n = 0 then (1 / 2 : ℝ) else 0) + g₁ n) =
      fun n : ℕ ↦ fermiCoeff n • x ^ n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g₁, fermiCoeff]
    · dsimp only [g₁, fermiCoeff]
      rcases Nat.even_or_odd n with heven | hodd
      · have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
        simp [hn, hnot]
      · simp [hn, hodd, smul_eq_mul]
  rw [hcongr] at htot
  dsimp only
  rw [htot.tsum_eq]
  ring

private lemma iteratedDeriv_fermiKernel_odd (m : ℕ) :
    iteratedDeriv (2 * m + 1) fermiKernel 0 / ((2 * m + 1).factorial : ℝ) =
      (_root_.bernoulli (2 * m + 2) : ℝ) * (1 - (2 : ℝ) ^ (2 * m + 2)) /
        ((2 * m + 2).factorial : ℝ) := by
  have hev : fermiKernel =ᶠ[𝓝 0] FormalMultilinearSeries.ofScalarsSum (E := ℝ) fermiCoeff := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 Real.pi_pos) fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    exact fermiKernel_eq_ofScalarsSum hx
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℝ fermiCoeff).radius :=
    lt_of_lt_of_le (by norm_num) fermiCoeff_one_le_radius
  rw [hev.iteratedDeriv_eq (2 * m + 1),
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero fermiCoeff hrad (2 * m + 1)]
  have hfac : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hfac]
  simp [fermiCoeff, show 2 * m + 1 + 1 = 2 * m + 2 by omega]

private lemma factorial_div_le_abs_bernoulli (m : ℕ) :
    ((2 * m + 2).factorial : ℝ) / ((2 : ℝ) ^ (2 * m + 1) * Real.pi ^ (2 * m + 2)) ≤
      |(_root_.bernoulli (2 * m + 2) : ℝ)| := by
  have hzeta := hasSum_zeta_nat (Nat.succ_ne_zero m)
  have h1 : (1 : ℝ) ≤
      (-1 : ℝ) ^ (m + 1 + 1) * (2 : ℝ) ^ (2 * (m + 1) - 1) * Real.pi ^ (2 * (m + 1)) *
        (_root_.bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1)).factorial : ℝ) := by
    have hsum1 := le_hasSum hzeta 1 fun _ _ ↦ by positivity
    simpa only [Nat.cast_one, one_pow, div_one] using hsum1
  have habs : (1 : ℝ) ≤
      (2 : ℝ) ^ (2 * m + 1) * Real.pi ^ (2 * m + 2) * |(_root_.bernoulli (2 * m + 2) : ℝ)| /
        ((2 * m + 2).factorial : ℝ) := by
    have hnorm := (le_abs_self _).trans' h1
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega] at hnorm
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos zero_lt_two _), abs_of_pos (pow_pos Real.pi_pos _),
      abs_of_pos (show (0 : ℝ) < ((2 * m + 2).factorial : ℝ) by positivity)] at hnorm
    exact hnorm
  rw [div_le_iff₀ (by positivity)]
  have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < ((2 * m + 2).factorial : ℝ))).mp habs
  linarith

/-- **Erratum 2** (`asyquJTPArev.tex:826–831`): the literal infinite series in `\eqref{berrie}`
diverges at `q = -1, z = c = h = L = 1` for every `β > 0`. Proposition `\ref{mls}` holds as an
all-orders Poincaré asymptotic expansion (`torusMasslessNumber_one_asymptotic`), not a convergent
infinite series. -/
theorem erratum_mls_series_diverges :
    ∀ β : ℝ, 0 < β →
      ¬ Summable fun n : ℕ ↦
        (riemannZeta (-(n : ℂ))).re *
          iteratedDeriv n (fun x : ℝ ↦ (Real.exp x + 1)⁻¹) 0 / (n.factorial : ℝ) * β ^ n := by
  intro β hβ hsum
  let a : ℕ → ℝ := fun n ↦
    (riemannZeta (-(n : ℂ))).re *
      iteratedDeriv n (fun x : ℝ ↦ (Real.exp x + 1)⁻¹) 0 / (n.factorial : ℝ) * β ^ n
  let R₀ : ℝ := (2 * Real.pi) ^ 2 / β
  have hR₀ : 0 < R₀ := by positivity
  let δ : ℝ := (2 * Real.pi) ^ (-2 : ℤ) * Real.exp (-2 * R₀)
  have hδ : 0 < δ := by positivity
  have hlow : ∀ m : ℕ, δ ≤ a (2 * m + 1) := fun m ↦ by
    have hzeta_re : (riemannZeta (-((2 * m + 1 : ℕ) : ℂ))).re =
        -(_root_.bernoulli (2 * m + 2) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) := by
      rw [riemannZeta_neg_nat_re (2 * m + 1), (odd_two_mul_add_one m).neg_one_pow,
        show 2 * m + 1 + 1 = 2 * m + 2 by omega]
      push_cast; ring
    have hderiv := iteratedDeriv_fermiKernel_odd m
    change iteratedDeriv (2 * m + 1) (fun x : ℝ ↦ (Real.exp x + 1)⁻¹) 0 /
        ((2 * m + 1).factorial : ℝ) =
      (_root_.bernoulli (2 * m + 2) : ℝ) * (1 - (2 : ℝ) ^ (2 * m + 2)) /
        ((2 * m + 2).factorial : ℝ) at hderiv
    have ha_eq : a (2 * m + 1) =
        ((2 : ℝ) ^ (2 * m + 2) - 1) * |(_root_.bernoulli (2 * m + 2) : ℝ)| ^ 2 /
          (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ)) * β ^ (2 * m + 1) := by
      dsimp only [a]
      rw [mul_div_assoc, hderiv, hzeta_re, sq_abs]
      ring
    have hb_sq :
        ((2 * m + 2).factorial : ℝ) ^ 2 /
            ((2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4)) ≤
          |(_root_.bernoulli (2 * m + 2) : ℝ)| ^ 2 := by
      have hb := factorial_div_le_abs_bernoulli m
      have hsq := pow_le_pow_left₀ (by positivity) hb 2
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul] at hsq
      simpa only [show (2 * m + 1) * 2 = 4 * m + 2 by omega,
        show (2 * m + 2) * 2 = 4 * m + 4 by omega] using hsq
    have hfac_succ : ((2 * m + 2).factorial : ℝ) =
        ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * m + 1)
    have h2ge : (3 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 2) - 1 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * m + 2) := pow_le_pow_right₀ one_le_two (by omega)
      linarith
    have hfac_exp : Real.exp (-2 * R₀) ≤
        ((2 * m + 1).factorial : ℝ) / R₀ ^ (2 * m + 1) := by
      have hpow := Real.pow_div_factorial_le_exp (2 * R₀) (by positivity) (2 * m + 1)
      have hinv : Real.exp (-2 * R₀) * (2 * R₀) ^ (2 * m + 1) ≤
          ((2 * m + 1).factorial : ℝ) := by
        rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
        have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m + 1)))).mp hpow
        linarith
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1) := one_le_pow₀ one_le_two
      rw [mul_pow] at hinv
      rw [le_div_iff₀ (pow_pos hR₀ _)]
      calc
        Real.exp (-2 * R₀) * R₀ ^ (2 * m + 1)
            ≤ Real.exp (-2 * R₀) * ((2 : ℝ) ^ (2 * m + 1) * R₀ ^ (2 * m + 1)) := by
              gcongr; exact le_mul_of_one_le_left (pow_nonneg hR₀.le _) h2pow
        _ ≤ ((2 * m + 1).factorial : ℝ) := hinv
    have hrew : ((2 * m + 1).factorial : ℝ) / ((2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4)) *
        β ^ (2 * m + 1) =
        (2 * Real.pi) ^ (-2 : ℤ) * 4 * (((2 * m + 1).factorial : ℝ) / R₀ ^ (2 * m + 1)) := by
      dsimp only [R₀]
      rw [zpow_neg, zpow_two, div_pow, mul_pow]
      have hpow2 : (2 : ℝ) ^ (4 * m + 2) * 4 = (2 : ℝ) ^ (4 * m + 4) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      have hpi4 : Real.pi ^ (4 * m + 4) = Real.pi ^ 2 * (Real.pi ^ 2) ^ (2 * m + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h24 : (2 : ℝ) ^ (4 * m + 4) = (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 2) ^ (2 * m + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h2_sq : (2 : ℝ) ^ 2 = 4 := by norm_num
      field_simp [Real.pi_pos.ne', hβ.ne']
      calc (2 : ℝ) ^ 2 * Real.pi ^ 2 * ((2 : ℝ) ^ 2 * Real.pi ^ 2) ^ (2 * m + 1)
          = (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 2) ^ (2 * m + 1) *
              (Real.pi ^ 2 * (Real.pi ^ 2) ^ (2 * m + 1)) := by ring
        _ = (2 : ℝ) ^ (4 * m + 4) * Real.pi ^ (4 * m + 4) := by rw [h24, hpi4]
        _ = ((2 : ℝ) ^ (4 * m + 2) * 4) * Real.pi ^ (4 * m + 4) := by rw [hpow2]
        _ = (2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4) * 4 := by ring
    rw [ha_eq]
    calc
      δ = (2 * Real.pi) ^ (-2 : ℤ) * Real.exp (-2 * R₀) := rfl
      _ ≤ (2 * Real.pi) ^ (-2 : ℤ) * 4 * (((2 * m + 1).factorial : ℝ) / R₀ ^ (2 * m + 1)) := by
          have h4 : (1 : ℝ) ≤ 4 := by norm_num
          calc (2 * Real.pi) ^ (-2 : ℤ) * Real.exp (-2 * R₀)
              ≤ (2 * Real.pi) ^ (-2 : ℤ) * 4 * Real.exp (-2 * R₀) := by
                gcongr; exact le_mul_of_one_le_right (zpow_nonneg (by positivity) _) h4
            _ ≤ (2 * Real.pi) ^ (-2 : ℤ) * 4 * (((2 * m + 1).factorial : ℝ) / R₀ ^ (2 * m + 1)) :=
                mul_le_mul_of_nonneg_left hfac_exp (by positivity)
      _ = ((2 * m + 1).factorial : ℝ) / ((2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4)) *
            β ^ (2 * m + 1) := hrew.symm
      _ ≤ 3 * (((2 * m + 2).factorial : ℝ) ^ 2 /
            ((2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4))) /
            (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ)) * β ^ (2 * m + 1) := by
          have hid :
              ((2 * m + 2).factorial : ℝ) ^ 2 /
                  ((2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4)) /
                  (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ)) =
                ((2 * m + 1).factorial : ℝ) /
                  ((2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4)) := by
            rw [hfac_succ]
            field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * m + 1)),
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1)), Real.pi_pos.ne']
          have hmul3 : 3 * (((2 * m + 2).factorial : ℝ) ^ 2 /
              ((2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4))) /
              (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ)) * β ^ (2 * m + 1) =
              3 * (((2 * m + 1).factorial : ℝ) / ((2 : ℝ) ^ (4 * m + 2) * Real.pi ^ (4 * m + 4)) *
                β ^ (2 * m + 1)) := by
            rw [← hid]; ring
          rw [hmul3]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ ((2 : ℝ) ^ (2 * m + 2) - 1) * |(_root_.bernoulli (2 * m + 2) : ℝ)| ^ 2 /
            (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ)) * β ^ (2 * m + 1) := by
          gcongr
  have hlim := (hsum.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 hδ))
  rw [Filter.eventually_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim
  have hbd := hN (2 * N + 1) (by omega)
  rw [Real.dist_eq, sub_zero] at hbd
  have hge := (hlow N).trans (le_abs_self _)
  exact absurd hge (not_le.mpr hbd)

/-! #### Erratum 3: Failure of Condition (b) on `g(x) = (2 e^x - 1)⁻¹` (`L868, L874`, `fig.png`) -/

private noncomputable def boseDoubleTerm (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (p.1 + 1) * (-(p.1 + 1 : ℝ)) ^ p.2 / (p.2.factorial : ℝ) * x ^ p.2

private noncomputable def boseCoeff (n : ℕ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (-(k + 1 : ℝ)) ^ n / (n.factorial : ℝ)

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_two hsq

private lemma summable_norm_boseDoubleTerm {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Summable fun p : ℕ × ℕ ↦ ‖boseDoubleTerm x p‖ := by
  rw [← (Equiv.sigmaEquivProd ℕ ℕ).summable_iff]
  change Summable fun p : (_ : ℕ) × ℕ ↦ ‖boseDoubleTerm x (p.1, p.2)‖
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ ‖boseDoubleTerm x (k, n)‖)
      (((1 / 2 : ℝ) * Real.exp |x|) ^ (k + 1)) := fun k ↦ by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp ((k + 1 : ℝ) * |x|)).mul_left
      ((1 / 2 : ℝ) ^ (k + 1))
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have hpow : (1 / 2 : ℝ) ^ (k + 1) * Real.exp ((k + 1 : ℝ) * |x|) =
        ((1 / 2 : ℝ) * Real.exp |x|) ^ (k + 1) := by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
    rw [hpow] at hexp
    refine hexp.congr_fun fun n ↦ ?_
    dsimp only [boseDoubleTerm]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
      abs_of_pos (Nat.cast_pos.mpr n.factorial_pos), mul_pow]
    ring
  refine ⟨fun k ↦ (hrow k).summable, ?_⟩
  have hts : (fun k : ℕ ↦ ∑' n : ℕ, ‖boseDoubleTerm x (k, n)‖) =
      fun k : ℕ ↦ ((1 / 2 : ℝ) * Real.exp |x|) ^ (k + 1) :=
    funext fun k ↦ (hrow k).tsum_eq
  rw [hts]
  have hr0 : 0 ≤ (1 / 2 : ℝ) * Real.exp |x| := by positivity
  have hr1 : (1 / 2 : ℝ) * Real.exp |x| < 1 := by
    have hle : Real.exp |x| ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hx
    linarith [exp_half_lt_two]
  exact ((summable_geometric_of_lt_one hr0 hr1).mul_left _).congr fun k ↦ (pow_succ' _ k).symm

private lemma boseDouble_summable_col (n : ℕ) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * (-(k + 1 : ℝ)) ^ n / (n.factorial : ℝ) := by
  have hs := ((summable_norm_boseDoubleTerm (x := 1 / 2) (by rw [abs_of_pos]; norm_num)).of_norm
    ).comp_injective (i := fun k : ℕ ↦ (k, n)) (fun a b h ↦ (Prod.mk.inj h).1)
  have hs' := hs.mul_right ((1 / 2 : ℝ) ^ n)⁻¹
  refine hs'.congr fun k ↦ ?_
  dsimp only [Function.comp_def, boseDoubleTerm]
  have hne : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hne]

private lemma boseKernel_eq_ofScalarsSum {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (2 * Real.exp x - 1)⁻¹ = FormalMultilinearSeries.ofScalarsSum (E := ℝ) boseCoeff x := by
  have hs_norm : Summable fun p : ℕ × ℕ ↦ ‖boseDoubleTerm x p‖ := summable_norm_boseDoubleTerm hx
  have hs : Summable (boseDoubleTerm x) := hs_norm.of_norm
  have hswap : ∑' p : ℕ × ℕ, boseDoubleTerm x p =
      ∑' n : ℕ, ∑' k : ℕ, boseDoubleTerm x (k, n) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    have hs_swap : Summable (fun p : ℕ × ℕ ↦ boseDoubleTerm x p.swap) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
    exact hs_swap.tsum_prod' fun n ↦ (hs_swap.prod_factor n)
  have hrow_sum : ∑' p : ℕ × ℕ, boseDoubleTerm x p = ∑' k : ℕ, ∑' n : ℕ, boseDoubleTerm x (k, n) :=
    hs.tsum_prod' fun k ↦ hs.prod_factor k
  have hrow : ∀ k : ℕ,
      (∑' n : ℕ, boseDoubleTerm x (k, n)) = ((1 / 2 : ℝ) * Real.exp (-x)) ^ (k + 1) := fun k ↦ by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (-((k + 1 : ℝ) * x))).mul_left
      ((1 / 2 : ℝ) ^ (k + 1))
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have hpow : ((1 / 2 : ℝ) ^ (k + 1)) * Real.exp (-((k + 1 : ℝ) * x)) =
        ((1 / 2 : ℝ) * Real.exp (-x)) ^ (k + 1) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hpow] at hexp
    refine (hexp.congr_fun fun n ↦ ?_).tsum_eq
    dsimp only [boseDoubleTerm]
    rw [show -((k + 1 : ℝ) * x) = (-(k + 1 : ℝ)) * x by ring, mul_pow]
    ring
  have hr0 : 0 ≤ (1 / 2 : ℝ) * Real.exp (-x) := by positivity
  have hnx : -x ≤ 1 / 2 := by linarith [(abs_le.mp hx).1]
  have hr1 : (1 / 2 : ℝ) * Real.exp (-x) < 1 := by
    have hle : Real.exp (-x) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hnx
    linarith [exp_half_lt_two]
  have hgeom : (∑' k : ℕ, ((1 / 2 : ℝ) * Real.exp (-x)) ^ (k + 1)) = (2 * Real.exp x - 1)⁻¹ := by
    have hgeo := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((1 / 2 : ℝ) * Real.exp (-x))
    have hsum_val : (∑' k : ℕ, ((1 / 2 : ℝ) * Real.exp (-x)) ^ (k + 1)) =
        ((1 / 2 : ℝ) * Real.exp (-x)) * (1 - (1 / 2 : ℝ) * Real.exp (-x))⁻¹ := by
      rw [← hgeo.tsum_eq]
      exact tsum_congr fun k ↦ pow_succ' ((1 / 2 : ℝ) * Real.exp (-x)) k
    rw [hsum_val, Real.exp_neg]
    have hpos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hden1 : 1 - 1 / 2 * (Real.exp x)⁻¹ ≠ 0 := by
      have := sub_ne_zero.mpr hr1.ne'
      rwa [Real.exp_neg] at this
    have hden2 : 2 * Real.exp x - 1 ≠ 0 := by
      intro h0
      have hex : Real.exp (-x) = 2 := by
        rw [Real.exp_neg]
        have : Real.exp x = 1 / 2 := by linarith
        rw [this]
        norm_num
      linarith [Real.exp_le_exp.mpr hnx, exp_half_lt_two]
    field_simp [hpos, hden1, hden2]
  rw [← hgeom]
  simp_rw [← hrow]
  rw [← hrow_sum, hswap, FormalMultilinearSeries.ofScalarsSum_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [boseCoeff, boseDoubleTerm]
  rw [tsum_mul_right, smul_eq_mul]

private lemma boseCoeff_half_le_radius :
    (1 / 2 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ boseCoeff).radius := by
  have hs_norm : Summable fun p : ℕ × ℕ ↦ ‖boseDoubleTerm (1 / 2) p‖ :=
    summable_norm_boseDoubleTerm (by rw [abs_of_pos]; norm_num)
  have hs_swap : Summable fun n : ℕ ↦ ∑' k : ℕ, boseDoubleTerm (1 / 2) (k, n) := by
    have hs' : Summable (fun q : (_ : ℕ) × ℕ ↦ boseDoubleTerm (1 / 2) (q.2, q.1)) :=
      ((Equiv.sigmaEquivProd ℕ ℕ).trans (Equiv.prodComm ℕ ℕ)).summable_iff.mpr hs_norm.of_norm
    exact hs'.sigma
  have hlim : Tendsto (fun n : ℕ ↦ |boseCoeff n| * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hn := hs_swap.tendsto_atTop_zero.norm
    rw [norm_zero] at hn
    refine hn.congr fun n ↦ ?_
    dsimp only [boseCoeff, boseDoubleTerm]
    rw [tsum_mul_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 (by norm_num : (0 : ℝ) < 1)
  let C : ℝ := 1 + ∑ n ∈ Finset.range N, |boseCoeff n| * (1 / 2 : ℝ) ^ n
  have hr_coe : (1 / 2 : ℝ≥0∞) = (((2 : NNReal)⁻¹ : NNReal) : ℝ≥0∞) := by
    rw [one_div, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  rw [hr_coe]
  refine FormalMultilinearSeries.le_radius_of_bound
    (FormalMultilinearSeries.ofScalars ℝ boseCoeff) C (r := (2 : NNReal)⁻¹) fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, NNReal.coe_inv, NNReal.coe_ofNat,
    ← one_div]
  change |boseCoeff n| * (1 / 2 : ℝ) ^ n ≤ C
  by_cases hn : N ≤ n
  · have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |boseCoeff k| * (1 / 2 : ℝ) ^ k :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp only [C]
    linarith
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hn)
    have hsingle := Finset.single_le_sum
      (f := fun k ↦ |boseCoeff k| * (1 / 2 : ℝ) ^ k) (fun _ _ ↦ by positivity) hmem
    dsimp only [C]
    linarith

/-- **Erratum 3a** (`asyquJTPArev.tex:868, 874`, `fig.png`): for `g(x) = (2 e^x - 1)⁻¹`
(`q = 1, z = 1/2, c = h = L = 1`), `|g^{(2n)}(0)|^{1/(2n)} → +∞` as `n → ∞`. -/
theorem erratum_condition_b_tendsto_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦
        |iteratedDeriv (2 * n) (fun x : ℝ ↦ (2 * Real.exp x - 1)⁻¹) 0| ^ (1 / (2 * (n : ℝ))))
      Filter.atTop Filter.atTop := by
  have hev : (fun x : ℝ ↦ (2 * Real.exp x - 1)⁻¹) =ᶠ[𝓝 0]
      FormalMultilinearSeries.ofScalarsSum (E := ℝ) boseCoeff := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    exact boseKernel_eq_ofScalarsSum hx.le
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℝ boseCoeff).radius :=
    lt_of_lt_of_le (by norm_num) boseCoeff_half_le_radius
  have hge_n : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ≤ |iteratedDeriv (2 * n) (fun x : ℝ ↦ (2 * Real.exp x - 1)⁻¹) 0| ^
        (1 / (2 * (n : ℝ))) := fun n hn ↦ by
    rw [hev.iteratedDeriv_eq (2 * n),
      FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero boseCoeff hrad (2 * n)]
    have hderiv_eq : ((2 * n).factorial : ℝ) * boseCoeff (2 * n) =
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (k + 1 : ℝ) ^ (2 * n) := by
      dsimp only [boseCoeff]
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hneg : (-(k + 1 : ℝ)) ^ (2 * n) = (k + 1 : ℝ) ^ (2 * n) := by
        rw [pow_mul, pow_mul, neg_sq]
      rw [hneg]
      have hfac : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac]
    have hs_col : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * (k + 1 : ℝ) ^ (2 * n) := by
      have hs0 := (boseDouble_summable_col (2 * n)).mul_left ((2 * n).factorial : ℝ)
      refine hs0.congr fun k ↦ ?_
      have hneg : (-(k + 1 : ℝ)) ^ (2 * n) = (k + 1 : ℝ) ^ (2 * n) := by
        rw [pow_mul, pow_mul, neg_sq]
      rw [hneg]
      have hfac : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac]
    have hterm_ge : (n : ℝ) ^ (2 * n) ≤
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (k + 1 : ℝ) ^ (2 * n) := by
      have hsingle := hs_col.le_tsum (2 * n - 1) (fun _ _ ↦ by positivity)
      have hk_eq : (1 / 2 : ℝ) ^ (2 * n - 1 + 1) * ((2 * n - 1 : ℕ) + 1 : ℝ) ^ (2 * n) =
          (n : ℝ) ^ (2 * n) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)]
        have hcast : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
          have : (2 * n - 1 : ℕ) + 1 = 2 * n := by omega
          exact_mod_cast this
        rw [hcast, ← mul_pow]
        congr 1; ring
      exact hk_eq ▸ hsingle
    rw [hderiv_eq, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
    have hpow := Real.rpow_le_rpow (by positivity) hterm_ge (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
    have hinv_pow : ((n : ℝ) ^ (2 * n)) ^ (1 / (2 * (n : ℝ))) = (n : ℝ) := by
      have hn0 : (2 * (n : ℝ)) ≠ 0 := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), Nat.cast_mul, Nat.cast_ofNat,
        mul_one_div_cancel hn0, Real.rpow_one]
    rwa [hinv_pow] at hpow
  exact Filter.tendsto_atTop_mono' _ (Filter.eventually_atTop.mpr ⟨1, hge_n⟩)
    tendsto_natCast_atTop_atTop

/-- **Erratum 3b** (`asyquJTPArev.tex:868, 874`): condition `(b)` fails for
`g(x) = (2 e^x - 1)⁻¹` (`q = 1, z = 1/2`), refuting the `L874` claim that condition `(b)`
holds for Bose-like parameters `0 < z < 1/q`. -/
theorem erratum_condition_b_fails :
    ∀ M : ℝ, ¬ (∀ᶠ n in Filter.atTop,
      |iteratedDeriv (2 * n) (fun x : ℝ ↦ (2 * Real.exp x - 1)⁻¹) 0| ^
        (1 / (2 * (n : ℝ))) ≤ M) := by
  intro M hM
  have hev := (Filter.tendsto_atTop.mp erratum_condition_b_tendsto_atTop (M + 1)).and hM
  obtain ⟨_, hge, hle⟩ := hev.exists
  linarith

end Papers.arxiv_2210_06395
