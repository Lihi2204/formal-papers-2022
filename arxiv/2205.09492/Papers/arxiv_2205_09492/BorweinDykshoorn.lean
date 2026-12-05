module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, "H\"older and Kurokawa
   meet Borwein--Dykshoorn and Adamchik", arXiv:2205.09492, https://arxiv.org/abs/2205.09492.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Kurokawa
public import PaperLib.Analysis.SpecialFunctions.MultipleSine.KurokawaValues
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import Mathlib.Analysis.Meromorphic.Basic

import PaperLib.NumberTheory.LanglandsTrace.BarnesDoubleGamma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The Borwein--Dykshoorn Function and Kurokawa's Double Sine

Formalization of Section 3 and Section 7 Question 1 of J.-P. Allouche,
*"H\"older and Kurokawa meet Borwein--Dykshoorn and Adamchik"* (`arXiv:2205.09492`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2205_09492

open Complex Filter Topology PaperLib

/-! ### Definitions and basic identities -/

/-- The `n`-th odd-cutoff partial product
$D_n(z) = \prod_{k=1}^{2n+1} (1 + z / k)^{k (-1)^{k+1}}$. -/
noncomputable def borweinDykshoornPartial (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 (2 * n + 1), (1 + z / (k : ℂ)) ^ ((k : ℤ) * (-1 : ℤ) ^ (k + 1))

theorem borweinDykshoornPartial_def (n : ℕ) (z : ℂ) : borweinDykshoornPartial n z =
    ∏ k ∈ Finset.Icc 1 (2 * n + 1),
      (1 + z / (k : ℂ)) ^ ((k : ℤ) * (-1 : ℤ) ^ (k + 1)) := by rfl

/-- The Borwein--Dykshoorn function $D(z) = \lim_{n \to \infty} D_n(z)$. -/
noncomputable def borweinDykshoorn (z : ℂ) : ℂ :=
  limUnder Filter.atTop (fun n ↦ borweinDykshoornPartial n z)

theorem borweinDykshoorn_def (z : ℂ) :
    borweinDykshoorn z = limUnder Filter.atTop (fun n ↦ borweinDykshoornPartial n z) := by rfl

/-- Paired factor $(1 + z / (2(m+1)))^{-2(m+1)} (1 + z / (2(m+1)+1))^{2(m+1)+1}$. -/
noncomputable def borweinDykshoornPairFactor (m : ℕ) (z : ℂ) : ℂ :=
  (1 + z / (2 * ((m : ℂ) + 1))) ^ (-((2 * (m + 1) : ℕ) : ℤ)) *
    (1 + z / (2 * ((m : ℂ) + 1) + 1)) ^ (2 * (m + 1) + 1)

theorem borweinDykshoornPairFactor_def (m : ℕ) (z : ℂ) : borweinDykshoornPairFactor m z =
    (1 + z / (2 * ((m : ℂ) + 1))) ^ (-((2 * (m + 1) : ℕ) : ℤ)) *
      (1 + z / (2 * ((m : ℂ) + 1) + 1)) ^ (2 * (m + 1) + 1) := by rfl

/-- Generalized Euler constant function $\gamma_\alpha(z)$ via conditional summation. -/
noncomputable def genEulerConstFun (α z : ℂ) : ℂ :=
  ∑'[SummationFilter.conditional ℕ] n : ℕ,
    z ^ n * (α - ((n : ℂ) + 1) * Complex.log (1 + α / ((n : ℂ) + 1)))

theorem genEulerConstFun_def (α z : ℂ) : genEulerConstFun α z =
    ∑'[SummationFilter.conditional ℕ] n : ℕ,
      z ^ n * (α - ((n : ℂ) + 1) * Complex.log (1 + α / ((n : ℂ) + 1))) := by rfl

/-- Real generalized Euler constant function $\gamma_\alpha(x)$ via conditional summation. -/
noncomputable def genEulerConstFunReal (α x : ℝ) : ℝ :=
  ∑'[SummationFilter.conditional ℕ] n : ℕ,
    x ^ n * (α - ((n : ℝ) + 1) * Real.log (1 + α / ((n : ℝ) + 1)))

theorem genEulerConstFunReal_def (α x : ℝ) : genEulerConstFunReal α x =
    ∑'[SummationFilter.conditional ℕ] n : ℕ,
      x ^ n * (α - ((n : ℝ) + 1) * Real.log (1 + α / ((n : ℝ) + 1))) := by rfl

private lemma neg_one_pow_two_mul {R : Type*} [Ring R] (k : ℕ) : (-1 : R) ^ (2 * k) = 1 := by
  rw [pow_mul]; norm_num

private lemma neg_one_pow_two_mul_add_one {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ (2 * k + 1) = -1 := by rw [pow_succ, neg_one_pow_two_mul]; norm_num

@[simp] theorem borweinDykshoornPartial_zero (z : ℂ) : borweinDykshoornPartial 0 z = 1 + z := by
  rw [borweinDykshoornPartial_def]; norm_num

@[simp] theorem borweinDykshoornPairFactor_zero (m : ℕ) :
    borweinDykshoornPairFactor m 0 = 1 := by rw [borweinDykshoornPairFactor_def]; simp

theorem borweinDykshoornPartial_succ (n : ℕ) (z : ℂ) : borweinDykshoornPartial (n + 1) z =
    borweinDykshoornPartial n z * borweinDykshoornPairFactor n z := by
  rw [borweinDykshoornPartial_def, borweinDykshoornPartial_def, borweinDykshoornPairFactor_def,
    show 2 * (n + 1) + 1 = 2 * n + 3 by omega, Finset.prod_Icc_succ_top (by omega),
    Finset.prod_Icc_succ_top (by omega), mul_assoc]
  congr 1; rw [show ((2 * n + 2 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * n + 2 + 1) =
      -((2 * (n + 1) : ℕ) : ℤ) by
      rw [show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by omega, neg_one_pow_two_mul_add_one]; omega,
    show ((2 * n + 3 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * n + 3 + 1) = ((2 * (n + 1) + 1 : ℕ) : ℤ) by
      rw [show 2 * n + 3 + 1 = 2 * (n + 2) by omega, neg_one_pow_two_mul]; omega,
    zpow_natCast, show 2 * n + 2 = 2 * (n + 1) by omega,
    show 2 * n + 3 = 2 * (n + 1) + 1 by omega]; push_cast; rfl

theorem borweinDykshoornPartial_eq_mul_prod_pair (n : ℕ) (z : ℂ) : borweinDykshoornPartial n z =
    (1 + z) * ∏ m ∈ Finset.range n, borweinDykshoornPairFactor m z := by
  induction n with
  | zero => simp
  | succ n ih => rw [borweinDykshoornPartial_succ, ih, Finset.prod_range_succ, mul_assoc]

@[simp] theorem borweinDykshoornPartial_at_zero (n : ℕ) : borweinDykshoornPartial n 0 = 1 := by
  rw [borweinDykshoornPartial_eq_mul_prod_pair]; simp

@[simp] theorem genEulerConstFun_zero_left (z : ℂ) : genEulerConstFun 0 z = 0 := by
  rw [genEulerConstFun_def]; simp

@[simp] theorem genEulerConstFun_zero_right (α : ℂ) :
    genEulerConstFun α 0 = α - Complex.log (1 + α) := by
  rw [genEulerConstFun_def]
  have h : ∀ n ∉ ({0} : Finset ℕ),
      (0 : ℂ) ^ n * (α - ((n : ℂ) + 1) * Complex.log (1 + α / ((n : ℂ) + 1))) = 0 :=
    fun n hn ↦ by simp [zero_pow (by simpa using hn)]
  simpa using (hasSum_sum_of_ne_finset_zero (L := SummationFilter.conditional ℕ) h).tsum_eq

@[simp] theorem genEulerConstFunReal_zero_left (x : ℝ) : genEulerConstFunReal 0 x = 0 := by
  rw [genEulerConstFunReal_def]; simp

@[simp] theorem genEulerConstFunReal_zero_right (α : ℝ) :
    genEulerConstFunReal α 0 = α - Real.log (1 + α) := by
  rw [genEulerConstFunReal_def]
  have h : ∀ n ∉ ({0} : Finset ℕ),
      (0 : ℝ) ^ n * (α - ((n : ℝ) + 1) * Real.log (1 + α / ((n : ℝ) + 1))) = 0 :=
    fun n hn ↦ by simp [zero_pow (by simpa using hn)]
  simpa using (hasSum_sum_of_ne_finset_zero (L := SummationFilter.conditional ℕ) h).tsum_eq

/-! ### Private algebraic and analytic helpers -/

private lemma one_add_div_ne_zero {z d : ℂ} (hd : d ≠ 0) (hz : z ≠ -d) : 1 + z / d ≠ 0 :=
  fun h0 ↦ hz <| by rw [← div_mul_cancel₀ z hd, (by linear_combination h0 : z / d = -1)]; ring

private lemma two_mul_add_one_ne_zero (m : ℕ) : (2 * ((m : ℂ) + 1)) ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1)).ne'

private lemma two_mul_add_three_ne_zero (m : ℕ) : (2 * ((m : ℂ) + 1) + 1) ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1).ne'

private lemma eq_ofReal_re {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl hz
private lemma norm_natCast_add_one (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
  rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]

private lemma norm_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

private lemma ofReal_ne_neg_add_one {x : ℝ} (hx : -1 < x) (k : ℕ) :
    (x : ℂ) ≠ -((k : ℂ) + 1) := fun hk ↦ by
  linarith [show x = -((k : ℝ) + 1) by simpa using congrArg Complex.re hk, k.cast_nonneg (α := ℝ)]

private lemma borweinDykshoornPartial_ofReal (n : ℕ) (x : ℝ) :
    borweinDykshoornPartial n (x : ℂ) = ((∏ k ∈ Finset.Icc 1 (2 * n + 1),
      (1 + x / (k : ℝ)) ^ ((k : ℤ) * (-1 : ℤ) ^ (k + 1)) : ℝ) : ℂ) := by
  rw [borweinDykshoornPartial_def, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Complex.ofReal_zpow]; push_cast; rfl

private lemma borweinDykshoornPairFactor_ofReal (m : ℕ) (x : ℝ) :
    borweinDykshoornPairFactor m (x : ℂ) =
      (((1 + x / (2 * ((m : ℝ) + 1))) ^ (-((2 * (m + 1) : ℕ) : ℤ)) *
        (1 + x / (2 * ((m : ℝ) + 1) + 1)) ^ (2 * (m + 1) + 1) : ℝ) : ℂ) := by
  rw [borweinDykshoornPairFactor_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zpow]
  push_cast; rfl

private lemma tendsto_two_mul_add (c : ℕ) : Tendsto (fun n : ℕ ↦ 2 * n + c) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩

private lemma tendsto_one_add_div_two_mul (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 + a / (2 * (n : ℝ) + b)) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := a)).div_atTop
    (tendsto_atTop_add_const_right atTop b (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)))

private lemma tendsto_of_even_odd {α : Type*} [PseudoMetricSpace α] {f : ℕ → α} {L : α}
    (hodd : Tendsto (fun n : ℕ ↦ f (2 * n + 1)) atTop (𝓝 L))
    (heven : Tendsto (fun n : ℕ ↦ f (2 * n + 2)) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hodd heven ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hodd ε hε; obtain ⟨N₂, hN₂⟩ := heven ε hε
  refine ⟨2 * max N₁ N₂ + 1, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show N = 2 * k + 2 by omega]; exact hN₂ k (by omega)
  · rw [hm]; exact hN₁ m (by omega)

private lemma norm_log_sub_quad_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 := by
  have hlog : Complex.logTaylor 3 u = u - u ^ 2 / 2 := by
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply, zero_add,
      Nat.cast_zero, div_zero, Nat.cast_one, div_one, pow_zero, pow_one, mul_one]; norm_num; ring
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [← hlog]; refine (Complex.norm_log_sub_logTaylor_le 2 (by linarith)).trans ?_
  calc ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / ((2 : ℕ) + 1 : ℝ) ≤ ‖u‖ ^ 3 * 2 / 3 := by norm_num; gcongr
    _ ≤ ‖u‖ ^ 3 := by linarith [pow_nonneg (norm_nonneg u) 3]

private lemma borweinDykshoornPairFactor_locally_summable :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ m in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖borweinDykshoornPairFactor m z - 1‖ ≤ u m := by
  intro R hR; refine ⟨fun m : ℕ ↦ 2 * (R ^ 2 + R ^ 3) / ((m : ℝ) + 1) ^ 2, ?_, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left (2 * (R ^ 2 + R ^ 3))
  obtain ⟨N, hN⟩ := exists_nat_gt (max R (R ^ 2 + R ^ 3))
  refine eventually_atTop.mpr ⟨N, fun m hm z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hm_gt := lt_of_lt_of_le hN (Nat.cast_le.mpr hm)
  have hmR : R < (m : ℝ) + 1 := by linarith [le_max_left R (R ^ 2 + R ^ 3)]
  have hmR23 : R ^ 2 + R ^ 3 < (m : ℝ) + 1 := by linarith [le_max_right R (R ^ 2 + R ^ 3)]
  set a : ℕ := 2 * (m + 1)
  have hrem : ∀ c : ℝ, 2 * ((m : ℝ) + 1) ≤ c → 1 + z / (c : ℂ) ≠ 0 ∧
      ‖(c : ℂ) * (Complex.log (1 + z / (c : ℂ)) -
        (z / (c : ℂ) - (z / (c : ℂ)) ^ 2 / 2))‖ ≤ R ^ 3 / (4 * ((m : ℝ) + 1) ^ 2) := by
    intro c hc; have hc0 : 0 < c := by linarith
    have huc : ‖z / (c : ℂ)‖ ≤ R / c := by
      rw [norm_div, norm_ofReal_nonneg hc0.le]; exact div_le_div_of_nonneg_right hzR hc0.le
    have huh : ‖z / (c : ℂ)‖ ≤ 1 / 2 :=
      huc.trans (by rw [div_le_div_iff₀ hc0 (by norm_num)]; linarith)
    refine ⟨fun h ↦ by
      have hn := congrArg (‖·‖) (eq_neg_iff_add_eq_zero.mpr h); rw [norm_one, norm_neg] at hn
      linarith, ?_⟩
    rw [norm_mul, norm_ofReal_nonneg hc0.le]
    calc c * ‖Complex.log (1 + z / (c : ℂ)) - (z / (c : ℂ) - (z / (c : ℂ)) ^ 2 / 2)‖
        ≤ c * (R / c) ^ 3 := mul_le_mul_of_nonneg_left
          ((norm_log_sub_quad_le huh).trans (pow_le_pow_left₀ (norm_nonneg _) huc 3)) hc0.le
      _ = R ^ 3 / c ^ 2 := by field_simp [hc0.ne']
      _ ≤ R ^ 3 / (4 * ((m : ℝ) + 1) ^ 2) := by gcongr; nlinarith
  obtain ⟨h1u₁, hrem1⟩ := hrem (a : ℝ) (by dsimp [a]; push_cast; linarith)
  obtain ⟨h1u₂, hrem2⟩ := hrem ((a : ℝ) + 1) (by dsimp [a]; push_cast; linarith)
  set u₁ : ℂ := z / (a : ℂ); set u₂ : ℂ := z / ((a : ℂ) + 1)
  set L₁ : ℂ := Complex.log (1 + u₁) - (u₁ - u₁ ^ 2 / 2)
  set L₂ : ℂ := Complex.log (1 + u₂) - (u₂ - u₂ ^ 2 / 2)
  set H : ℂ := -(a : ℂ) * Complex.log (1 + u₁) + ((a : ℂ) + 1) * Complex.log (1 + u₂)
  have hfac_eq : borweinDykshoornPairFactor m z = Complex.exp H := by
    rw [borweinDykshoornPairFactor_def,
      show 2 * ((m : ℂ) + 1) = (a : ℂ) by dsimp [a]; push_cast; ring, zpow_neg, zpow_natCast,
      ← Complex.exp_log (show 1 + u₁ ≠ 0 by simpa [u₁] using h1u₁),
      ← Complex.exp_log (show 1 + u₂ ≠ 0 by simpa [u₂] using h1u₂),
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; dsimp [H, a]; push_cast; ring
  have hH_eq : H = z ^ 2 / (2 * (a : ℂ) * ((a : ℂ) + 1)) - (a : ℂ) * L₁ +
      ((a : ℂ) + 1) * L₂ := by
    have ha_ne : (a : ℂ) ≠ 0 := by
      dsimp [a]; exact_mod_cast Nat.mul_ne_zero two_ne_zero m.succ_ne_zero
    have ha1_ne : (a : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by dsimp [a]; positivity : (0 : ℝ) < (a : ℝ) + 1).ne'
    dsimp [H, L₁, L₂, u₁, u₂]; field_simp [ha_ne, ha1_ne]; ring
  have hquad : ‖z ^ 2 / (2 * (a : ℂ) * ((a : ℂ) + 1))‖ ≤ R ^ 2 / ((m : ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
      norm_natCast_add_one]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzR 2)
      (by positivity)).trans (div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
        (by dsimp [a]; push_cast; nlinarith))
  have hH_norm : ‖H‖ ≤ (R ^ 2 + R ^ 3) / ((m : ℝ) + 1) ^ 2 := by
    have htri : ‖H‖ ≤ ‖z ^ 2 / (2 * (a : ℂ) * ((a : ℂ) + 1))‖ + ‖(a : ℂ) * L₁‖ +
        ‖((a : ℂ) + 1) * L₂‖ := by
      rw [hH_eq]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h1' : ‖(a : ℂ) * L₁‖ ≤ R ^ 3 / (4 * ((m : ℝ) + 1) ^ 2) := by simpa [L₁, u₁] using hrem1
    have h2' : ‖((a : ℂ) + 1) * L₂‖ ≤ R ^ 3 / (4 * ((m : ℝ) + 1) ^ 2) := by
      simpa [L₂, u₂] using hrem2
    have hm1_sq : ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    calc ‖H‖ ≤ R ^ 2 / ((m : ℝ) + 1) ^ 2 + R ^ 3 / (4 * ((m : ℝ) + 1) ^ 2) +
          R ^ 3 / (4 * ((m : ℝ) + 1) ^ 2) := by linarith
      _ = (R ^ 2 + R ^ 3 / 2) / ((m : ℝ) + 1) ^ 2 := by field_simp [hm1_sq]; ring
      _ ≤ (R ^ 2 + R ^ 3) / ((m : ℝ) + 1) ^ 2 := by gcongr; linarith [pow_nonneg hR.le 3]
  rw [hfac_eq]
  exact (Complex.norm_exp_sub_one_le (hH_norm.trans ((div_le_one (by positivity)).mpr
    (by nlinarith [Nat.cast_nonneg (α := ℝ) m])))).trans
    ((mul_le_mul_of_nonneg_left hH_norm (by norm_num)).trans_eq (by ring))

/-! ### Convergence, meromorphicity, and Melzak's special value -/

/-- Unconditional multipliability of the paired Borwein--Dykshoorn factors for all `z : ℂ`. -/
theorem multipliable_borweinDykshoornPairFactor (z : ℂ) :
    Multipliable (fun m : ℕ ↦ borweinDykshoornPairFactor m z) :=
  AutomorphicForm.multipliable_of_locally_summable borweinDykshoornPairFactor_locally_summable z

private lemma tendsto_partial_tprod (z : ℂ) :
    Tendsto (fun n ↦ borweinDykshoornPartial n z) atTop
      (𝓝 ((1 + z) * ∏' m : ℕ, borweinDykshoornPairFactor m z)) :=
  ((tendsto_const_nhds (x := 1 + z)).mul
    (multipliable_borweinDykshoornPairFactor z).tendsto_prod_tprod_nat).congr
    fun n ↦ (borweinDykshoornPartial_eq_mul_prod_pair n z).symm

/-- Product representation of the Borwein--Dykshoorn function for all `z : ℂ`. -/
theorem borweinDykshoorn_eq_tprod_pair (z : ℂ) :
    borweinDykshoorn z = (1 + z) * ∏' m : ℕ, borweinDykshoornPairFactor m z := by
  rw [borweinDykshoorn_def]; exact (tendsto_partial_tprod z).limUnder_eq

/-- Convergence of `borweinDykshoornPartial n z` to `borweinDykshoorn z` for all `z : ℂ`
(matching totalized `0 ^ (-k) = 0` at the poles `z = -2(m + 1)`; see
`differentiableAt_borweinDykshoorn` and `tendsto_norm_borweinDykshoorn_pole` away from poles). -/
theorem tendsto_borweinDykshoornPartial (z : ℂ) :
    Tendsto (fun n ↦ borweinDykshoornPartial n z) atTop (𝓝 (borweinDykshoorn z)) := by
  rw [borweinDykshoorn_eq_tprod_pair]; exact tendsto_partial_tprod z

/-- Nonvanishing of `borweinDykshoorn z` away from negative integers. -/
theorem borweinDykshoorn_ne_zero {z : ℂ} (hz : ∀ k : ℕ, z ≠ -((k : ℂ) + 1)) :
    borweinDykshoorn z ≠ 0 := by
  rw [borweinDykshoorn_eq_tprod_pair]
  refine mul_ne_zero (fun h ↦ hz 0 (by push_cast; linear_combination h)) fun h0 ↦ ?_
  obtain ⟨m, hm⟩ := (AutomorphicForm.tprod_eq_zero_iff_of_locally_summable
    borweinDykshoornPairFactor_locally_summable z).mp h0
  rw [borweinDykshoornPairFactor_def] at hm
  exact mul_ne_zero (zpow_ne_zero _ (one_add_div_ne_zero (two_mul_add_one_ne_zero m)
    fun h ↦ hz (2 * m + 1) (by push_cast; linear_combination h))) (pow_ne_zero _
      (one_add_div_ne_zero (two_mul_add_three_ne_zero m) fun h ↦
        hz (2 * m + 2) (by push_cast; linear_combination h))) hm

@[simp] theorem borweinDykshoorn_zero : borweinDykshoorn 0 = 1 := by
  rw [borweinDykshoorn_eq_tprod_pair]; simp

theorem borweinDykshoorn_neg_odd (m : ℕ) : borweinDykshoorn (-(2 * (m : ℂ) + 1)) = 0 := by
  have h0 : ∀ n, m ≤ n → borweinDykshoornPartial n (-(2 * (m : ℂ) + 1)) = 0 := fun n hn ↦ by
    rw [borweinDykshoornPartial_def]
    refine Finset.prod_eq_zero (i := 2 * m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
    have hc : ((2 * m + 1 : ℕ) : ℂ) = 2 * (m : ℂ) + 1 := by push_cast; rfl
    rw [hc, neg_div, div_self (hc ▸ Nat.cast_ne_zero.mpr (by omega)), add_neg_cancel,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega, neg_one_pow_two_mul, mul_one]
    exact zero_zpow _ (Int.natCast_ne_zero.mpr (by omega))
  rw [borweinDykshoorn_def]
  exact (tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨m, fun n hn ↦ (h0 n hn).symm⟩)).limUnder_eq

theorem borweinDykshoorn_real (x : ℝ) : (borweinDykshoorn (x : ℂ)).im = 0 :=
  tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
    (borweinDykshoorn_eq_tprod_pair (x : ℂ) ▸ tendsto_partial_tprod (x : ℂ)))
    (tendsto_const_nhds.congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [borweinDykshoornPartial_ofReal, Complex.ofReal_im])

private lemma borweinDykshoornPairFactor_tail_on_ball {R : ℝ} (hR : 0 < R) :
    ∃ M : ℕ, (∀ m : ℕ, M ≤ m → R < 2 * ((m : ℝ) + 1)) ∧
      DifferentiableOn ℂ (fun w ↦ ∏' n : ℕ, borweinDykshoornPairFactor (M + n) w)
        (Metric.ball (0 : ℂ) R) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R, (∏' n : ℕ, borweinDykshoornPairFactor (M + n) w) ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R, borweinDykshoorn w =
        (1 + w) * ((∏ m ∈ Finset.range M, borweinDykshoornPairFactor m w) *
          (∏' n : ℕ, borweinDykshoornPairFactor (M + n) w))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  obtain ⟨u₀, hu₀, hbound⟩ := borweinDykshoornPairFactor_locally_summable R hR
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hbound
  set M : ℕ := max N M₀; let U : Set ℂ := Metric.ball (0 : ℂ) R
  have hM_gt : ∀ m : ℕ, M ≤ m → R < 2 * ((m : ℝ) + 1) := fun m hm ↦ by
    have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hm); linarith
  have hball_ne : ∀ n : ℕ, ∀ w ∈ U, 1 + w / (2 * (((M + n : ℕ) : ℂ) + 1)) ≠ 0 ∧
      1 + w / (2 * (((M + n : ℕ) : ℂ) + 1) + 1) ≠ 0 := fun n w hw ↦ by
    have hwR : ‖w‖ < R := by simpa [U, Metric.mem_ball, dist_zero_right] using hw
    have hge : R < 2 * (((M + n : ℕ) : ℝ) + 1) := hM_gt (M + n) (Nat.le_add_right M n)
    have hne : ∀ c : ℝ, R < c → 1 + w / (c : ℂ) ≠ 0 := fun c hc h0 ↦ by
      have h1 := congrArg (‖·‖) (eq_neg_iff_add_eq_zero.mpr h0)
      rw [norm_one, norm_neg, norm_div, norm_ofReal_nonneg (by linarith), eq_comm,
        div_eq_one_iff_eq (by linarith)] at h1; linarith
    have hc1 : ((2 * (((M + n : ℕ) : ℝ) + 1) : ℝ) : ℂ) = 2 * (((M + n : ℕ) : ℂ) + 1) := by
      push_cast; rfl
    have hc2 : ((2 * (((M + n : ℕ) : ℝ) + 1) + 1 : ℝ) : ℂ) =
        2 * (((M + n : ℕ) : ℂ) + 1) + 1 := by push_cast; rfl
    exact ⟨hc1 ▸ hne _ hge, hc2 ▸ hne _ (by linarith)⟩
  have htail_diff : ∀ n : ℕ,
      DifferentiableOn ℂ (fun w ↦ borweinDykshoornPairFactor (M + n) w) U := fun n w hw ↦ by
    have h1 : DifferentiableAt ℂ (fun v : ℂ ↦ 1 + v / (2 * (((M + n : ℕ) : ℂ) + 1))) w :=
      (differentiableAt_const 1).add (differentiableAt_id.div_const _)
    have h2 : DifferentiableAt ℂ (fun v : ℂ ↦ 1 + v / (2 * (((M + n : ℕ) : ℂ) + 1) + 1)) w :=
      (differentiableAt_const 1).add (differentiableAt_id.div_const _)
    rw [show borweinDykshoornPairFactor (M + n) = _ from
      funext (borweinDykshoornPairFactor_def (M + n))]
    exact ((h1.zpow (Or.inl (hball_ne n w hw).1)).mul (h2.pow _)).differentiableWithinAt
  have hu_shift : Summable (fun n : ℕ ↦ u₀ (M + n)) := hu₀.comp_injective (add_right_injective M)
  have htail_bound : ∀ n w, w ∈ U → ‖borweinDykshoornPairFactor (M + n) w - 1‖ ≤ u₀ (M + n) :=
    fun n w hw ↦ hM₀ (M + n) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)) w
      (Metric.ball_subset_closedBall hw)
  have hprod : HasProdLocallyUniformlyOn (fun n w ↦ borweinDykshoornPairFactor (M + n) w)
      (fun w ↦ ∏' n : ℕ, borweinDykshoornPairFactor (M + n) w) U := by
    refine hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball fun K hKU hK ↦ ?_
    simpa only [add_sub_cancel] using Summable.hasProdUniformlyOn_nat_one_add
      (f := fun n w ↦ borweinDykshoornPairFactor (M + n) w - 1) hK hu_shift
      (by filter_upwards with n w hw using htail_bound n w (hKU hw))
      (fun n ↦ ((htail_diff n).mono hKU).continuousOn.sub continuousOn_const)
  refine ⟨M, hM_gt, hprod.differentiableOn (Eventually.of_forall fun F ↦
    DifferentiableOn.fun_finsetProd fun n _ ↦ htail_diff n) Metric.isOpen_ball, fun w hw h0 ↦ ?_,
    fun w hw ↦ ?_⟩
  · have hsum_w : Summable (fun n : ℕ ↦ ‖borweinDykshoornPairFactor (M + n) w - 1‖) :=
      Summable.of_norm_bounded (g := fun n ↦ u₀ (M + n)) hu_shift fun n ↦ by
        simpa only [Real.norm_eq_abs, abs_norm] using htail_bound n w hw
    have hnz := tprod_one_add_ne_zero_of_summable (fun n ↦ by
      simpa only [add_sub_cancel, borweinDykshoornPairFactor_def] using
        mul_ne_zero (zpow_ne_zero _ (hball_ne n w hw).1) (pow_ne_zero _ (hball_ne n w hw).2))
      hsum_w
    simp only [add_sub_cancel] at hnz; exact hnz h0
  · rw [borweinDykshoorn_eq_tprod_pair]; congr 1
    exact tendsto_nhds_unique (((multipliable_borweinDykshoornPairFactor w).tendsto_prod_tprod_nat
      |>.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)).congr
      fun N ↦ Finset.prod_range_add (fun m ↦ borweinDykshoornPairFactor m w) M N)
      ((tendsto_const_nhds (x := ∏ m ∈ Finset.range M, borweinDykshoornPairFactor m w)).mul
        (hprod.hasProd hw).tendsto_prod_nat)

private lemma differentiableAt_borweinDykshoornPairFactor {z : ℂ} (m : ℕ)
    (hz : z ≠ -(2 * ((m : ℂ) + 1))) : DifferentiableAt ℂ (borweinDykshoornPairFactor m) z := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + w / (2 * ((m : ℂ) + 1))) z :=
    (differentiableAt_const 1).add (differentiableAt_id.div_const _)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + w / (2 * ((m : ℂ) + 1) + 1)) z :=
    (differentiableAt_const 1).add (differentiableAt_id.div_const _)
  rw [show borweinDykshoornPairFactor m = _ from funext (borweinDykshoornPairFactor_def m)]
  exact (h1.zpow (Or.inl (one_add_div_ne_zero (two_mul_add_one_ne_zero m) hz))).mul (h2.pow _)

/-- Complex differentiability of `borweinDykshoorn` away from the negative even integers. -/
theorem differentiableAt_borweinDykshoorn {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(2 * ((m : ℂ) + 1))) :
    DifferentiableAt ℂ borweinDykshoorn z := by
  obtain ⟨M, _, htail_diff, _, hsplit⟩ :=
    borweinDykshoornPairFactor_tail_on_ball (R := ‖z‖ + 1) (by positivity)
  have hzU : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by simp [Metric.mem_ball, dist_zero_right]
  have hdt := (htail_diff z hzU).differentiableAt (Metric.isOpen_ball.mem_nhds hzU)
  exact ((differentiableAt_const 1).add differentiableAt_id |>.mul
    ((DifferentiableAt.fun_finsetProd fun m _ ↦
      differentiableAt_borweinDykshoornPairFactor m (hz m)).mul hdt)).congr_of_eventuallyEq
    (Eventually.mono (Metric.isOpen_ball.mem_nhds hzU) hsplit)

/-- Global meromorphicity of the Borwein--Dykshoorn function on `ℂ`. -/
theorem meromorphic_borweinDykshoorn : Meromorphic borweinDykshoorn := fun z ↦ by
  obtain ⟨M, _, htail_diff, _, hsplit⟩ :=
    borweinDykshoornPairFactor_tail_on_ball (R := ‖z‖ + 1) (by positivity)
  have hzU : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by simp [Metric.mem_ball, dist_zero_right]
  have hfin : ∀ K : ℕ, MeromorphicAt
      (fun w : ℂ ↦ ∏ m ∈ Finset.range K, borweinDykshoornPairFactor m w) z := fun K ↦ by
    induction K with
    | zero => simp [(analyticAt_const (v := (1 : ℂ))).meromorphicAt]
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]; refine ih.mul ?_
      rw [show borweinDykshoornPairFactor k = _ from funext (borweinDykshoornPairFactor_def k)]
      exact ((analyticAt_const.add (analyticAt_id.div analyticAt_const
        (two_mul_add_one_ne_zero k))).meromorphicAt.zpow _).mul
        ((analyticAt_const.add (analyticAt_id.div analyticAt_const
          (two_mul_add_three_ne_zero k))).meromorphicAt.pow _)
  exact ((analyticAt_const.add analyticAt_id).meromorphicAt.mul ((hfin M).mul
    (htail_diff.analyticOnNhd Metric.isOpen_ball z hzU).meromorphicAt)).congr
    (nhdsWithin_le_nhds (Eventually.mono (Metric.isOpen_ball.mem_nhds hzU) fun w hw ↦
      (hsplit w hw).symm))

/-- Pole divergence of `‖borweinDykshoorn z‖` at every negative even integer `z = -2(m + 1)`. -/
theorem tendsto_norm_borweinDykshoorn_pole (m : ℕ) :
    Tendsto (fun z : ℂ ↦ ‖borweinDykshoorn z‖) (𝓝[≠] (-(2 * ((m : ℂ) + 1)))) atTop := by
  set p : ℂ := -(2 * ((m : ℂ) + 1)); set R : ℝ := ‖p‖ + 1
  obtain ⟨M, hM_gt, htail_diff, htail_ne, hsplit⟩ :=
    borweinDykshoornPairFactor_tail_on_ball (R := R) (by positivity)
  have hp_norm : ‖p‖ = 2 * ((m : ℝ) + 1) := by
    rw [show p = -((2 * ((m : ℝ) + 1) : ℝ) : ℂ) by dsimp [p]; push_cast; rfl,
      norm_neg, norm_ofReal_nonneg (by positivity)]
  have hm_lt_M : m < M := by by_contra hle; linarith [hM_gt m (not_lt.mp hle), hp_norm]
  have hpU : p ∈ Metric.ball (0 : ℂ) R := by simp [R, Metric.mem_ball, dist_zero_right]
  have hp_ne_other : ∀ j, j ≠ m → p ≠ -(2 * ((j : ℂ) + 1)) := fun j hjm heq ↦ hjm <| by
    have hre : -(2 * ((m : ℝ) + 1)) = -(2 * ((j : ℝ) + 1)) := by
      simpa [p] using congrArg Complex.re heq
    exact Nat.cast_injective (by linarith : (j : ℝ) = (m : ℝ))
  have hp_ne_odd : ∀ j : ℕ, p ≠ -(2 * ((j : ℂ) + 1) + 1) := fun j heq ↦ by
    have hre : -(2 * ((m : ℝ) + 1)) = -(2 * ((j : ℝ) + 1) + 1) := by
      simpa [p] using congrArg Complex.re heq
    have : (2 * m + 2 : ℤ) = (2 * j + 3 : ℤ) := by
      exact_mod_cast (by linarith : 2 * (m : ℝ) + 2 = 2 * (j : ℝ) + 3)
    omega
  let g : ℂ → ℂ := fun w ↦ (1 + w) * (1 + w / (2 * ((m : ℂ) + 1) + 1)) ^ (2 * (m + 1) + 1) *
    (∏ j ∈ (Finset.range M).erase m, borweinDykshoornPairFactor j w) *
    (∏' n : ℕ, borweinDykshoornPairFactor (M + n) w) * (2 * ((m : ℂ) + 1)) ^ (2 * (m + 1))
  have hg_cont : ContinuousAt g p :=
    ((((continuousAt_const.add continuousAt_id).mul
      ((continuousAt_const.add (continuousAt_id.div_const _)).pow _)).mul
      (DifferentiableAt.fun_finsetProd fun j hj ↦ differentiableAt_borweinDykshoornPairFactor j
        (hp_ne_other j (Finset.mem_erase.mp hj).1)).continuousAt).mul
      ((htail_diff p hpU).differentiableAt
        (Metric.isOpen_ball.mem_nhds hpU)).continuousAt).mul continuousAt_const
  have hg_ne : g p ≠ 0 := by
    have h1p : 1 + p ≠ 0 := fun h0 ↦ by
      have hre : 1 - 2 * ((m : ℝ) + 1) = 0 := by
        simpa [p, sub_eq_add_neg] using congrArg Complex.re h0
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h3p : (∏ j ∈ (Finset.range M).erase m, borweinDykshoornPairFactor j p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        rw [borweinDykshoornPairFactor_def]
        exact mul_ne_zero (zpow_ne_zero _ (one_add_div_ne_zero (two_mul_add_one_ne_zero j)
          (hp_ne_other j (Finset.mem_erase.mp hj).1))) (pow_ne_zero _
            (one_add_div_ne_zero (two_mul_add_three_ne_zero j) (hp_ne_odd j)))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1p (pow_ne_zero _
      (one_add_div_ne_zero (two_mul_add_three_ne_zero m) (hp_ne_odd m)))) h3p)
      (htail_ne p hpU)) (pow_ne_zero _ (two_mul_add_one_ne_zero m))
  have heq : ∀ w ∈ Metric.ball (0 : ℂ) R,
      borweinDykshoorn w = g w * (w - p) ^ (-((2 * (m + 1) : ℕ) : ℤ)) := fun w hw ↦ by
    rw [hsplit w hw, ← Finset.mul_prod_erase (Finset.range M)
      (fun j ↦ borweinDykshoornPairFactor j w) (Finset.mem_range.mpr hm_lt_M),
      borweinDykshoornPairFactor_def,
      show 1 + w / (2 * ((m : ℂ) + 1)) = (w - p) / (2 * ((m : ℂ) + 1)) by
        have hd := two_mul_add_one_ne_zero m; dsimp [p]; field_simp [hd]; ring,
      div_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_inv_eq_mul]
    dsimp [g]; ring
  have hsub0 : Tendsto (fun w : ℂ ↦ ‖w - p‖) (𝓝[≠] p) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero] using
      ((continuous_norm.comp (continuous_sub_right p)).continuousAt (x := p)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {p}ᶜ))
  have hsub : Tendsto (fun w : ℂ ↦ ‖w - p‖) (𝓝[≠] p) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hsub0, eventually_nhdsWithin_of_forall fun w hw ↦ norm_pos_iff.mpr (sub_ne_zero.mpr hw)⟩
  have hpow0 : Tendsto (fun r : ℝ ↦ r ^ (2 * (m + 1))) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.mul_ne_zero two_ne_zero (Nat.succ_ne_zero m))] using
      ((continuous_pow (2 * (m + 1))).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hinv : Tendsto (fun w : ℂ ↦ ‖(w - p) ^ (-((2 * (m + 1) : ℕ) : ℤ))‖) (𝓝[≠] p) atTop :=
    ((tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hpow0, eventually_nhdsWithin_of_forall fun r hr ↦ pow_pos hr _⟩)).comp hsub).congr
      fun w ↦ by dsimp only [Function.comp_apply]; rw [zpow_neg, zpow_natCast, norm_inv, norm_pow]
  refine (((continuous_norm.continuousAt.comp hg_cont).tendsto.mono_left
    nhdsWithin_le_nhds).pos_mul_atTop (norm_pos_iff.mpr hg_ne) hinv).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hpU)] with w hw
  rw [heq w hw]; exact (norm_mul _ _).symm

private lemma borweinDykshoornPartial_two_eq_wallis (n : ℕ) :
    (borweinDykshoornPartial n 2).re = Real.Wallis.W n * (2 * (n : ℝ) + 3) ^ (2 * n + 1) /
      ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) ^ (2 * n)) := by
  induction n with
  | zero => rw [borweinDykshoornPartial_zero, Real.Wallis.W_eq_factorial_ratio 0]; norm_num
  | succ n ih =>
    have hfac := borweinDykshoornPairFactor_ofReal n 2
    rw [show ((2 : ℝ) : ℂ) = 2 by rfl] at hfac
    rw [borweinDykshoornPartial_succ, hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, ih, Real.Wallis.W_succ]
    have ha : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hb : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    have hc : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have hd : 2 * (n : ℝ) + 4 ≠ 0 := by positivity
    rw [show 1 + 2 / (2 * ((n : ℝ) + 1)) = (2 * (n : ℝ) + 4) / (2 * (n : ℝ) + 2) by
        field_simp [hb]; ring,
      show 1 + 2 / (2 * ((n : ℝ) + 1) + 1) = (2 * (n : ℝ) + 5) / (2 * (n : ℝ) + 3) by
        field_simp [hc]; ring,
      zpow_neg, zpow_natCast, div_pow, inv_div, div_pow,
      show 2 * ((n + 1 : ℕ) : ℝ) + 3 = 2 * (n : ℝ) + 5 by push_cast; ring,
      show 2 * ((n + 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 3 by push_cast; ring,
      show 2 * ((n + 1 : ℕ) : ℝ) + 2 = 2 * (n : ℝ) + 4 by push_cast; ring,
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega, show 2 * (n + 1) = 2 * n + 2 by omega,
      pow_add _ (2 * n) 2, pow_add _ (2 * n + 1) 2]
    field_simp [ha, hb, hc, hd]; ring

/-- Melzak's real partial-product limit:
$\lim_{n \to \infty} \prod_{k=1}^{2n+1} (1 + 2 / k)^{k (-1)^{k+1}} = \pi e / 2$. -/
theorem melzak_tendsto_real_partial :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.Icc 1 (2 * n + 1),
      (1 + 2 / (k : ℝ)) ^ ((k : ℤ) * (-1 : ℤ) ^ (k + 1)))
      atTop (𝓝 (Real.pi * Real.exp 1 / 2)) := by
  have hratio : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 1)) atTop (𝓝 1) :=
    (tendsto_one_add_div_two_mul 2 1).congr fun n ↦ by
      have hn : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]; ring
  have h2n_lim : Tendsto (fun n : ℕ ↦ (1 + 1 / (2 * (n : ℝ) + 2)) ^ (2 * n + 2))
      atTop (𝓝 (Real.exp 1)) :=
    ((Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_two_mul_add 2)).congr fun n ↦ by
      simp [Function.comp_apply]
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((1 + 1 / (2 * (n : ℝ) + 2)) ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_one_add_div_two_mul 1 2).pow 2).inv₀ (by norm_num)
  have hexp_mul : Tendsto (fun n : ℕ ↦
      (1 + 1 / (2 * (n : ℝ) + 2)) ^ (2 * n + 2) * ((1 + 1 / (2 * (n : ℝ) + 2)) ^ 2)⁻¹)
      atTop (𝓝 (Real.exp 1)) := by simpa using h2n_lim.mul hinv_lim
  have hexp_lim : Tendsto (fun n : ℕ ↦ (1 + 1 / (2 * (n : ℝ) + 2)) ^ (2 * n))
      atTop (𝓝 (Real.exp 1)) :=
    hexp_mul.congr fun n ↦ by rw [pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hcomb := (Real.Wallis.tendsto_W_nhds_pi_div_two.mul hratio).mul hexp_lim
  rw [show Real.pi / 2 * 1 * Real.exp 1 = Real.pi * Real.exp 1 / 2 by ring] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hc := borweinDykshoornPartial_ofReal n 2; rw [show ((2 : ℝ) : ℂ) = 2 by rfl] at hc
  rw [show (∏ k ∈ Finset.Icc 1 (2 * n + 1), (1 + 2 / (k : ℝ)) ^ ((k : ℤ) * (-1 : ℤ) ^ (k + 1))) =
      (borweinDykshoornPartial n 2).re by rw [hc, Complex.ofReal_re],
    borweinDykshoornPartial_two_eq_wallis]
  have ha : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hb : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  rw [show 1 + 1 / (2 * (n : ℝ) + 2) = (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2) by
    field_simp [hb]; ring, div_pow, pow_succ]
  field_simp [ha, hb]

/-- Melzak's special value: $D(2) = \pi e / 2$. -/
theorem melzak_borweinDykshoorn_two :
    borweinDykshoorn 2 = ((Real.pi * Real.exp 1 / 2 : ℝ) : ℂ) := by
  have hlimC : Tendsto (fun n ↦ borweinDykshoornPartial n 2) atTop
      (𝓝 ((Real.pi * Real.exp 1 / 2 : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp melzak_tendsto_real_partial).congr fun n ↦ by
      have hc := borweinDykshoornPartial_ofReal n 2
      rw [show ((2 : ℝ) : ℂ) = 2 by rfl] at hc; exact hc.symm
  exact tendsto_nhds_unique (tendsto_borweinDykshoornPartial 2) hlimC

/-! ### Theorem 1: Relation between $D(z)$ and $\mathcal{S}_2(z)$ -/

private lemma prod_Icc_one_eq_prod_range (f : ℕ → ℂ) (N : ℕ) :
    (∏ k ∈ Finset.Icc 1 N, f k) = ∏ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

private lemma borweinDykshoornPartial_eq_div_even (n : ℕ) {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    borweinDykshoornPartial n z = (∏ k ∈ Finset.Icc 1 (2 * n + 1), (1 + z / (k : ℂ)) ^ k) /
      (∏ j ∈ Finset.Icc 1 n, (1 + z / (2 * (j : ℂ))) ^ (4 * j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hj_ne : 1 + z / (2 * ((n : ℂ) + 1)) ≠ 0 :=
      one_add_div_ne_zero (two_mul_add_one_ne_zero n) fun h ↦
        hz (-(2 * (n + 1) : ℤ)) (by push_cast; linear_combination h)
    have hpow : (1 + z / (2 * ((n : ℂ) + 1))) ^ (4 * (n + 1)) =
        (1 + z / (2 * ((n : ℂ) + 1))) ^ (2 * (n + 1)) *
          (1 + z / (2 * ((n : ℂ) + 1))) ^ (2 * (n + 1)) := by
      rw [← pow_add, show 2 * (n + 1) + 2 * (n + 1) = 4 * (n + 1) by omega]
    rw [borweinDykshoornPartial_succ, ih, borweinDykshoornPairFactor_def,
      show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * n + 3),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * n + 2),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
      show ((2 * n + 2 : ℕ) : ℂ) = 2 * ((n : ℂ) + 1) by push_cast; ring,
      show ((2 * n + 3 : ℕ) : ℂ) = 2 * ((n : ℂ) + 1) + 1 by push_cast; ring,
      show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl, zpow_neg, zpow_natCast,
      show 2 * n + 2 = 2 * (n + 1) by omega, hpow]
    field_simp [pow_ne_zero (2 * (n + 1)) hj_ne]

private lemma multipliable_sineTwoFactor_explicit (w : ℂ) : Multipliable (fun n : ℕ ↦
    ((1 - w / ((n : ℂ) + 1)) / (1 + w / ((n : ℂ) + 1))) ^ (n + 1) * Complex.exp (2 * w)) := by
  refine (Complex.multipliable_kurokawaSine (r := 2) (by decide) w).congr fun n ↦ ?_
  set u : ℂ := w / ((n : ℂ) + 1)
  have hs : ∀ t : ℂ, -Complex.logTaylor (2 + 1) (-t) = t + t ^ 2 / 2 := fun t ↦ by
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply, zero_add,
      Nat.cast_zero, div_zero, Nat.cast_one, div_one, pow_zero, pow_one, mul_one]
    norm_num; ring
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, show -w / ((n : ℂ) + 1) = -u by dsimp [u]; ring,
    Complex.weierstrassFactor_def, Complex.weierstrassFactor_def, hs, hs, neg_sq, sub_neg_eq_add,
    pow_one, zpow_neg_one, mul_inv, ← Complex.exp_neg,
    show (1 - u) * Complex.exp (u + u ^ 2 / 2) * ((1 + u)⁻¹ * Complex.exp (-(-u + u ^ 2 / 2))) =
      ((1 - u) / (1 + u)) * (Complex.exp (u + u ^ 2 / 2) * Complex.exp (-(-u + u ^ 2 / 2))) by
      rw [div_eq_mul_inv]; ring,
    ← Complex.exp_add, show (u + u ^ 2 / 2) + -(-u + u ^ 2 / 2) = 2 * u by ring,
    mul_pow, ← Complex.exp_nat_mul]
  congr 2; dsimp [u]; push_cast; field_simp [Nat.cast_add_one_ne_zero n]

/-- Theorem 1: for all `z ∉ ℤ`,
$D(z) / D(-z) = e^z \mathcal{S}_2(z / 2)^4 / \mathcal{S}_2(z)$. -/
theorem borweinDykshoorn_div_neg {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    borweinDykshoorn z / borweinDykshoorn (-z) =
      Complex.exp z * (Complex.kurokawaSine 2 (z / 2) ^ 4 / Complex.kurokawaSine 2 z) := by
  have hz_neg : ∀ k : ℤ, -z ≠ k := fun k hk ↦ hz (-k) (by push_cast; linear_combination -hk)
  have hD_neg_ne : borweinDykshoorn (-z) ≠ 0 :=
    borweinDykshoorn_ne_zero fun k hk ↦ hz_neg (-((k : ℤ) + 1)) (by push_cast; exact hk)
  have hlim_div : Tendsto (fun n ↦ borweinDykshoornPartial n z / borweinDykshoornPartial n (-z))
      atTop (𝓝 (borweinDykshoorn z / borweinDykshoorn (-z))) :=
    (tendsto_borweinDykshoornPartial z).div (tendsto_borweinDykshoornPartial (-z)) hD_neg_ne
  let f₁ : ℕ → ℂ := fun k ↦
    ((1 - (-z) / ((k : ℂ) + 1)) / (1 + (-z) / ((k : ℂ) + 1))) ^ (k + 1) * Complex.exp (2 * (-z))
  let f₂ : ℕ → ℂ := fun j ↦
    ((1 - (z / 2) / ((j : ℂ) + 1)) / (1 + (z / 2) / ((j : ℂ) + 1))) ^ (j + 1) *
      Complex.exp (2 * (z / 2))
  have hsplit_eq : ∀ n : ℕ, borweinDykshoornPartial n z / borweinDykshoornPartial n (-z) =
      (∏ k ∈ Finset.range (2 * n + 1), f₁ k) *
      (Complex.exp (z / 2) * ∏ j ∈ Finset.range n, f₂ j) ^ 4 := fun n ↦ by
    rw [borweinDykshoornPartial_eq_div_even n hz, borweinDykshoornPartial_eq_div_even n hz_neg]
    let A₁ := ∏ k ∈ Finset.Icc 1 (2 * n + 1), (1 + z / (k : ℂ)) ^ k
    let B₁ := ∏ j ∈ Finset.Icc 1 n, (1 + z / (2 * (j : ℂ))) ^ (4 * j)
    let A₂ := ∏ k ∈ Finset.Icc 1 (2 * n + 1), (1 + -z / (k : ℂ)) ^ k
    let B₂ := ∏ j ∈ Finset.Icc 1 n, (1 + -z / (2 * (j : ℂ))) ^ (4 * j)
    set P₁ := ∏ k ∈ Finset.range (2 * n + 1),
      ((1 - (-z) / ((k : ℂ) + 1)) / (1 + (-z) / ((k : ℂ) + 1))) ^ (k + 1)
    set P₂ := ∏ j ∈ Finset.range n,
      ((1 - (z / 2) / ((j : ℂ) + 1)) / (1 + (z / 2) / ((j : ℂ) + 1))) ^ (j + 1)
    have h1 : A₁ / A₂ = P₁ := by
      dsimp [A₁, A₂, P₁]; rw [← Finset.prod_div_distrib, prod_Icc_one_eq_prod_range]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [div_pow, show 1 - (-z) / ((k : ℂ) + 1) = 1 + z / ((k : ℂ) + 1) by ring]
        push_cast; rfl
    have h2 : B₂ / B₁ = P₂ ^ 4 := by
      dsimp [B₁, B₂, P₂]
      rw [← Finset.prod_div_distrib, ← Finset.prod_pow, prod_Icc_one_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show 4 * (j + 1) = (j + 1) * 4 by omega, pow_mul, pow_mul, ← div_pow, ← div_pow]
      congr 1; push_cast; field_simp [Nat.cast_add_one_ne_zero j]; ring
    have hexp_one : Complex.exp (((2 * n + 1 : ℕ) : ℂ) * (2 * -z)) *
        (Complex.exp ((4 : ℕ) * (z / 2)) *
          Complex.exp ((4 : ℕ) * ((n : ℂ) * (2 * (z / 2))))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
    change (A₁ / B₁) / (A₂ / B₂) = _; dsimp [f₁, f₂]
    rw [show (A₁ / B₁) / (A₂ / B₂) = (A₁ / A₂) * (B₂ / B₁) by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring,
      h1, h2, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_const, Finset.card_range, Finset.card_range, mul_pow, mul_pow,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    calc P₁ * P₂ ^ 4 = (P₁ * P₂ ^ 4) * (Complex.exp (((2 * n + 1 : ℕ) : ℂ) * (2 * -z)) *
          (Complex.exp ((4 : ℕ) * (z / 2)) *
            Complex.exp ((4 : ℕ) * ((n : ℂ) * (2 * (z / 2)))))) := by rw [hexp_one, mul_one]
      _ = _ := by ring
  have hm1 := (multipliable_sineTwoFactor_explicit (-z)).tendsto_prod_tprod_nat.comp
    (tendsto_two_mul_add 1)
  have hm2 := ((tendsto_const_nhds (x := Complex.exp (z / 2))).mul
    (multipliable_sineTwoFactor_explicit (z / 2)).tendsto_prod_tprod_nat).pow 4
  have hprod_s1 : (∏' k : ℕ, f₁ k) = Complex.exp z * Complex.kurokawaSine 2 (-z) := by
    dsimp [f₁]; rw [Complex.kurokawaSine_two_eq_tprod (-z), ← mul_assoc, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_mul]
  refine (tendsto_nhds_unique hlim_div ((hm1.mul hm2).congr fun n ↦ (hsplit_eq n).symm)).trans ?_
  rw [hprod_s1, show Complex.exp (z / 2) * (∏' j : ℕ, f₂ j) = Complex.kurokawaSine 2 (z / 2) from
      (Complex.kurokawaSine_two_eq_tprod (z / 2)).symm,
    Complex.kurokawaSine_two_neg fun k _ ↦ hz k, div_eq_mul_inv]; ring

private lemma kurokawaSine_two_ofReal_im (x : ℝ) : (Complex.kurokawaSine 2 (x : ℂ)).im = 0 := by
  rw [Complex.kurokawaSine_two_eq_barnesG_ratio]
  have h1 : (2 * (Real.pi : ℂ)) ^ (x : ℂ) = (((2 * Real.pi) ^ x : ℝ) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
  have hc : ∀ s : ℂ, starRingEnd ℂ s = s → (AutomorphicForm.barnesG s).im = 0 := fun s hs ↦ by
    rw [← Complex.conj_eq_iff_im, ← AutomorphicForm.barnesG_conj, hs]
  have h2 := eq_ofReal_re (hc (1 - (x : ℂ)) (by simp))
  have h3 := eq_ofReal_re (hc (1 + (x : ℂ)) (by simp))
  rw [h1, h2, h3, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Real-valued corollary of Theorem 1: for `x : ℝ` with `x ∉ ℤ`,
$D(x) / D(-x) = e^x \mathcal{S}_2(x / 2)^4 / \mathcal{S}_2(x)$. -/
theorem borweinDykshoorn_div_neg_real {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    (borweinDykshoorn (x : ℂ)).re / (borweinDykshoorn ((-x : ℝ) : ℂ)).re =
      Real.exp x * ((Complex.kurokawaSine 2 ((x / 2 : ℝ) : ℂ)).re ^ 4 /
        (Complex.kurokawaSine 2 (x : ℂ)).re) := by
  have h := congrArg Complex.re
    (borweinDykshoorn_div_neg fun k hk ↦ hx k (Complex.ofReal_inj.mp (by simpa using hk)))
  have hs1 : Complex.kurokawaSine 2 ((x : ℂ) / 2) =
      ((Complex.kurokawaSine 2 ((x / 2 : ℝ) : ℂ)).re : ℂ) := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact eq_ofReal_re (kurokawaSine_two_ofReal_im (x / 2))
  rw [eq_ofReal_re (borweinDykshoorn_real x),
    show borweinDykshoorn (-(x : ℂ)) = ((borweinDykshoorn ((-x : ℝ) : ℂ)).re : ℂ) by
      rw [← Complex.ofReal_neg]; exact eq_ofReal_re (borweinDykshoorn_real (-x)),
    hs1, eq_ofReal_re (kurokawaSine_two_ofReal_im x), (Complex.ofReal_exp x).symm,
    ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

/-- Non-vacuity witness check for Theorem 1 at `z = 1 / 2`. -/
theorem borweinDykshoorn_div_neg_half_witness :
    (∀ k : ℤ, (1 / 2 : ℂ) ≠ k) ∧ borweinDykshoorn (1 / 2) / borweinDykshoorn (-1 / 2) =
      Complex.exp (1 / 2) *
        (Complex.kurokawaSine 2 (1 / 4) ^ 4 / Complex.kurokawaSine 2 (1 / 2)) := by
  have hhalf : ∀ k : ℤ, (1 / 2 : ℂ) ≠ k := fun k hk ↦ by
    have hre : (1 / 2 : ℝ) = k := by simpa using congrArg Complex.re hk
    have : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
    omega
  refine ⟨hhalf, ?_⟩; have h := borweinDykshoorn_div_neg hhalf; norm_num at h ⊢; exact h

/-! ### Corollary 1: Kachi--Tzermias Catalan-constant products -/

private lemma kachiTzermias_term_eq_div (k : ℕ) (hk : 1 ≤ k) :
    ((1 - 2 / (2 * (k : ℝ) + 1)) ^ ((k : ℤ) * (-1 : ℤ) ^ k) : ℝ) =
      (1 + (1 / 2 : ℝ) / (k : ℝ)) ^ ((k : ℤ) * (-1 : ℤ) ^ (k + 1)) /
        (1 + (-1 / 2 : ℝ) / (k : ℝ)) ^ ((k : ℤ) * (-1 : ℤ) ^ (k + 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  rw [show 1 - 2 / (2 * (k : ℝ) + 1) = (2 * (k : ℝ) - 1) / (2 * (k : ℝ) + 1) by
      field_simp [h2k1]; ring,
    ← div_zpow, show (1 + (1 / 2 : ℝ) / (k : ℝ)) / (1 + (-1 / 2 : ℝ) / (k : ℝ)) =
      (2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) by
      rw [show 1 + (-1 / 2 : ℝ) / (k : ℝ) = (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) by
        field_simp [hk0]; ring,
        show 1 + (1 / 2 : ℝ) / (k : ℝ) = (2 * (k : ℝ) + 1) / (2 * (k : ℝ)) by field_simp [hk0],
        div_div_div_cancel_right₀ (by positivity)],
    show ((k : ℤ) * (-1 : ℤ) ^ k) = -((k : ℤ) * (-1 : ℤ) ^ (k + 1)) by
      rw [pow_succ, mul_neg_one]; ring, zpow_neg, ← inv_zpow, inv_div]

/-- Corollary 1 (odd cutoff):
$\lim_{n \to \infty} \prod_{k=1}^{2n+1} (1 - 2/(2k+1))^{k (-1)^k} = \exp(2G/\pi + 1/2)$. -/
theorem kachiTzermias_catalan_odd :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.Icc 1 (2 * n + 1),
        (1 - 2 / (2 * (k : ℝ) + 1)) ^ ((k : ℤ) * (-1 : ℤ) ^ k))
      atTop (𝓝 (Real.exp (2 * DirichletBeta.catalanConstant / Real.pi + 1 / 2))) := by
  have hpart_eq : ∀ n : ℕ, ((∏ k ∈ Finset.Icc (1 : ℕ) (2 * n + 1),
      (1 - 2 / (2 * (k : ℝ) + 1)) ^ ((k : ℤ) * (-1 : ℤ) ^ k) : ℝ) : ℂ) =
      borweinDykshoornPartial n (1 / 2) / borweinDykshoornPartial n (-1 / 2) := fun n ↦ by
    rw [borweinDykshoornPartial_def, borweinDykshoornPartial_def, ← Finset.prod_div_distrib,
      Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k hk ↦ by
      rw [kachiTzermias_term_eq_div k (Finset.mem_Icc.mp hk).1, Complex.ofReal_div,
        Complex.ofReal_zpow, Complex.ofReal_zpow]; push_cast; rfl
  have hne : borweinDykshoorn (-1 / 2) ≠ 0 := borweinDykshoorn_ne_zero fun k hk ↦ by
    have hre : (-1 / 2 : ℝ) = -((k : ℝ) + 1) := by simpa using congrArg Complex.re hk
    have : (2 : ℤ) * k + 1 = 0 := by exact_mod_cast (by linarith : 2 * (k : ℝ) + 1 = 0)
    omega
  have hlimC := (tendsto_borweinDykshoornPartial (1 / 2 : ℂ)).div
    (tendsto_borweinDykshoornPartial (-1 / 2 : ℂ)) hne
  have hreal_id : Real.exp (1 / 2) * (((2 : ℝ) ^ (1 / 8 : ℝ) *
      Real.exp (DirichletBeta.catalanConstant / (2 * Real.pi))) ^ 4 / Real.sqrt 2) =
      Real.exp (2 * DirichletBeta.catalanConstant / Real.pi + 1 / 2) := by
    have h2 : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 4 = Real.sqrt 2 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
      rw [Real.sqrt_eq_rpow]
    have hexp4 : (Real.exp (DirichletBeta.catalanConstant / (2 * Real.pi))) ^ 4 =
        Real.exp (2 * DirichletBeta.catalanConstant / Real.pi) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [Real.pi_pos.ne']; ring
    rw [mul_pow, h2, hexp4, mul_div_assoc, mul_comm (Real.sqrt 2),
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne', ← Real.exp_add, add_comm]
  rw [show borweinDykshoorn (1 / 2) / borweinDykshoorn (-1 / 2) =
      ((Real.exp (2 * DirichletBeta.catalanConstant / Real.pi + 1 / 2) : ℝ) : ℂ) by
    rw [borweinDykshoorn_div_neg_half_witness.2, Complex.kurokawaSine_two_quarter,
      Complex.kurokawaSine_two_one_half, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      hreal_id]] at hlimC
  refine (Complex.continuous_re.continuousAt.tendsto.comp hlimC).congr fun n ↦ ?_
  dsimp [Function.comp_apply]; rw [← hpart_eq n, Complex.ofReal_re]

/-- Corollary 1 (even cutoff):
$\lim_{n \to \infty} \prod_{k=1}^{2n} (1 - 2 / (2k + 1))^{k (-1)^k} = \exp(2 G / \pi - 1 / 2)$. -/
theorem kachiTzermias_catalan_even :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.Icc 1 (2 * n),
        (1 - 2 / (2 * (k : ℝ) + 1)) ^ ((k : ℤ) * (-1 : ℤ) ^ k))
      atTop (𝓝 (Real.exp (2 * DirichletBeta.catalanConstant / Real.pi - 1 / 2))) := by
  have hden : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right atTop 3
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have harg : Tendsto (fun n : ℕ ↦ (-1 / 2 : ℝ) + 3 / (2 * (4 * (n : ℝ) + 3)))
      atTop (𝓝 (-1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (-1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop (hden.const_mul_atTop two_pos))
  have hbase : Tendsto (fun n : ℕ ↦ (1 + (-2 / (4 * (n : ℝ) + 3))) ^ n)
      atTop (𝓝 (Real.exp (-1 / 2))) :=
    Real.tendsto_one_add_pow_exp_of_tendsto (harg.congr fun n ↦ by
      have hn : 4 * (n : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hn]; ring)
  have h1 : Tendsto (fun n : ℕ ↦ 1 - 2 / (4 * (n : ℝ) + 3)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hden)
  have hmul : Tendsto (fun n : ℕ ↦ ((1 + (-2 / (4 * (n : ℝ) + 3))) ^ n) ^ 2 *
      (1 - 2 / (4 * (n : ℝ) + 3))) atTop (𝓝 (Real.exp (-1))) := by
    convert (hbase.pow 2).mul h1 using 2; rw [← Real.exp_nat_mul]; norm_num
  have hlast_pow : Tendsto (fun n : ℕ ↦ (1 - 2 / (4 * (n : ℝ) + 3)) ^ (2 * n + 1))
      atTop (𝓝 (Real.exp (-1))) :=
    hmul.congr fun n ↦ by rw [neg_div, ← sub_eq_add_neg, ← pow_mul, mul_comm n 2, ← pow_succ]
  have hcomb := kachiTzermias_catalan_odd.mul hlast_pow
  rw [← Real.exp_add, show 2 * DirichletBeta.catalanConstant / Real.pi + 1 / 2 + -1 =
    2 * DirichletBeta.catalanConstant / Real.pi - 1 / 2 by ring] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hpos : 0 < 1 - 2 / (4 * (n : ℝ) + 3) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * n + 1), neg_one_pow_two_mul_add_one,
    mul_neg_one, zpow_neg, zpow_natCast,
    show 2 * ((2 * n + 1 : ℕ) : ℝ) + 1 = 4 * (n : ℝ) + 3 by push_cast; ring,
    mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpos.ne'), mul_one]

/-! ### Remark 1 and Section 7 Question 1 -/

private lemma exp_prod_partial_odd_eq (n : ℕ) (z : ℂ) :
    Complex.exp z * ∏ k ∈ Finset.Icc 1 (2 * n + 1),
      (Complex.exp (-z) * (1 + z / (k : ℂ)) ^ k) ^ ((-1 : ℤ) ^ (k + 1)) =
      borweinDykshoornPartial n z := by
  induction n with
  | zero => simp [← mul_assoc, ← Complex.exp_add]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * n + 3),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * n + 2),
      ← mul_assoc, ← mul_assoc, ih, mul_assoc (borweinDykshoornPartial n z),
      borweinDykshoornPartial_succ]
    congr 1
    rw [show (-1 : ℤ) ^ (2 * n + 2 + 1) = -1 by
        rw [show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by omega, neg_one_pow_two_mul_add_one],
      show (-1 : ℤ) ^ (2 * n + 2 + 1 + 1) = 1 by
        rw [show 2 * n + 2 + 1 + 1 = 2 * (n + 2) by omega, neg_one_pow_two_mul],
      zpow_neg_one, zpow_one, mul_inv, ← Complex.exp_neg, neg_neg, borweinDykshoornPairFactor_def,
      show ((2 * n + 2 : ℕ) : ℂ) = 2 * ((n : ℂ) + 1) by push_cast; ring,
      show ((2 * n + 2 + 1 : ℕ) : ℂ) = 2 * ((n : ℂ) + 1) + 1 by push_cast; ring,
      show 2 * n + 2 = 2 * (n + 1) by omega, zpow_neg, zpow_natCast]
    calc Complex.exp z * ((1 + z / (2 * ((n : ℂ) + 1))) ^ (2 * (n + 1)))⁻¹ *
          (Complex.exp (-z) * (1 + z / (2 * ((n : ℂ) + 1) + 1)) ^ (2 * (n + 1) + 1))
        = (Complex.exp z * Complex.exp (-z)) *
            (((1 + z / (2 * ((n : ℂ) + 1))) ^ (2 * (n + 1)))⁻¹ *
              (1 + z / (2 * ((n : ℂ) + 1) + 1)) ^ (2 * (n + 1) + 1)) := by ring
      _ = _ := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Remark 1 item 1 (L280): conditional exponential infinite product formula for $D(z)$ for all
`z : ℂ` (matching totalized `0 ^ (-k) = 0` at negative even poles `z = -2(m + 1)`; see
`differentiableAt_borweinDykshoorn` and `tendsto_norm_borweinDykshoorn_pole` away from poles). -/
theorem tendsto_borweinDykshoorn_exp_prod (z : ℂ) :
    Tendsto (fun N : ℕ ↦ Complex.exp z * ∏ k ∈ Finset.Icc 1 N,
      (Complex.exp (-z) * (1 + z / (k : ℂ)) ^ k) ^ ((-1 : ℤ) ^ (k + 1)))
      atTop (𝓝 (borweinDykshoorn z)) := by
  set F : ℕ → ℂ := fun N ↦ Complex.exp z * ∏ k ∈ Finset.Icc 1 N,
    (Complex.exp (-z) * (1 + z / (k : ℂ)) ^ k) ^ ((-1 : ℤ) ^ (k + 1))
  have hodd : Tendsto (fun n ↦ F (2 * n + 1)) atTop (𝓝 (borweinDykshoorn z)) :=
    (tendsto_borweinDykshoornPartial z).congr fun n ↦ (exp_prod_partial_odd_eq n z).symm
  have hinv : Tendsto (fun n : ℕ ↦
      ((1 + z / ((2 * n + 2 : ℕ) : ℂ)) ^ (2 * n + 2))⁻¹ * Complex.exp z) atTop (𝓝 1) := by
    simpa [inv_mul_cancel₀ (Complex.exp_ne_zero z)] using
      (((Complex.tendsto_one_add_div_pow_exp z).comp (tendsto_two_mul_add 2)).inv₀
        (Complex.exp_ne_zero z)).mul_const (Complex.exp z)
  have hstep : Tendsto (fun n : ℕ ↦ (Complex.exp (-z) *
      (1 + z / ((2 * n + 2 : ℕ) : ℂ)) ^ (2 * n + 2)) ^ ((-1 : ℤ) ^ (2 * n + 3)))
      atTop (𝓝 1) := hinv.congr fun n ↦ by
    rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega, neg_one_pow_two_mul_add_one,
      zpow_neg_one, mul_inv, ← Complex.exp_neg, neg_neg, mul_comm]
  have hmul : Tendsto (fun n ↦ F (2 * n + 1) * (Complex.exp (-z) *
      (1 + z / ((2 * n + 2 : ℕ) : ℂ)) ^ (2 * n + 2)) ^ ((-1 : ℤ) ^ (2 * n + 3)))
      atTop (𝓝 (borweinDykshoorn z)) := by simpa using hodd.mul hstep
  have heven : Tendsto (fun n ↦ F (2 * n + 2)) atTop (𝓝 (borweinDykshoorn z)) :=
    hmul.congr fun n ↦ by
      dsimp [F]; rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * n + 2), ← mul_assoc]
  exact tendsto_of_even_odd hodd heven

/-- Remark 1 item 2 (L283--286): inversion symmetry of both sides of Theorem 1 under `z ↦ -z`. -/
theorem borweinDykshoorn_ratio_neg {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    borweinDykshoorn (-z) / borweinDykshoorn (-(-z)) =
      (borweinDykshoorn z / borweinDykshoorn (-z))⁻¹ ∧
      Complex.exp (-z) * (Complex.kurokawaSine 2 (-z / 2) ^ 4 / Complex.kurokawaSine 2 (-z)) =
        (Complex.exp z * (Complex.kurokawaSine 2 (z / 2) ^ 4 / Complex.kurokawaSine 2 z))⁻¹ := by
  refine ⟨by rw [neg_neg, inv_div], ?_⟩
  have h1 : Complex.kurokawaSine 2 (-z / 2) = (Complex.kurokawaSine 2 (z / 2))⁻¹ := by
    rw [neg_div]; exact Complex.kurokawaSine_two_neg fun k _ hk ↦
      hz (2 * k) (by push_cast; linear_combination 2 * hk)
  rw [Complex.exp_neg, h1, Complex.kurokawaSine_two_neg fun k _ ↦ hz k,
    inv_pow, div_inv_eq_mul, mul_inv, inv_div, div_eq_mul_inv]; ring

/-- Remark 1 item 3 (L297): absolute summability of `genEulerConstFun` for `‖z‖ < 1` (since tail
terms satisfy `2 * ‖α‖ < n + 1`; at `α = -(n + 1)` both `genEulerConstFun` and the series share
Lean's totalized `Complex.log 0 = 0`). -/
theorem summable_genEulerConstFun {α z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ z ^ n * (α - ((n : ℂ) + 1) * Complex.log (1 + α / ((n : ℂ) + 1)))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖α‖)
  refine Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖α‖ ^ 2)) ?_
  rw [Nat.cofinite_eq_atTop, eventually_atTop]; refine ⟨N, fun n hn ↦ ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_gt : 2 * ‖α‖ < (n : ℝ) + 1 :=
    lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1))
  set u : ℂ := α / ((n : ℂ) + 1)
  have hu_norm : ‖u‖ = ‖α‖ / ((n : ℝ) + 1) := by rw [norm_div, norm_natCast_add_one]
  have hu_lt : ‖u‖ < 1 / 2 := by rw [hu_norm, div_lt_div_iff₀ hn1_pos (by norm_num)]; linarith
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hlog : ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 :=
    (Complex.norm_log_one_add_sub_self_le (lt_trans hu_lt (by norm_num))).trans
      (by calc ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
        _ = ‖u‖ ^ 2 := by ring)
  have hdiff : α - ((n : ℂ) + 1) * Complex.log (1 + u) =
      -((n : ℂ) + 1) * (Complex.log (1 + u) - u) := by
    dsimp [u]; field_simp [Nat.cast_add_one_ne_zero n]; ring
  rw [norm_mul, norm_pow, hdiff, norm_mul, norm_neg, norm_natCast_add_one]
  have hle1 : ((n : ℝ) + 1) * ‖Complex.log (1 + u) - u‖ ≤ ‖α‖ ^ 2 := by
    calc ((n : ℝ) + 1) * ‖Complex.log (1 + u) - u‖ ≤ ((n : ℝ) + 1) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlog hn1_pos.le
      _ = ‖α‖ ^ 2 / ((n : ℝ) + 1) := by rw [hu_norm, div_pow]; field_simp [hn1_pos.ne']
      _ ≤ ‖α‖ ^ 2 / 1 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = ‖α‖ ^ 2 := div_one _
  calc ‖z‖ ^ n * (((n : ℝ) + 1) * ‖Complex.log (1 + u) - u‖)
      ≤ ‖z‖ ^ n * ‖α‖ ^ 2 := mul_le_mul_of_nonneg_left hle1 (pow_nonneg (norm_nonneg _) _)
    _ = ‖α‖ ^ 2 * ‖z‖ ^ n := mul_comm _ _

/-- For `‖z‖ < 1`, `genEulerConstFun α z` coincides with the unconditional series `∑'`
(matching `genEulerConstFun_zero_right`; mathematically `α ≠ -(n + 1)` avoids log poles). -/
theorem genEulerConstFun_eq_tsum {α z : ℂ} (hz : ‖z‖ < 1) :
    genEulerConstFun α z =
      ∑' n : ℕ, z ^ n * (α - ((n : ℂ) + 1) * Complex.log (1 + α / ((n : ℂ) + 1))) := by
  rw [genEulerConstFun_def]
  exact tsum_eq_of_summable_unconditional (summable_genEulerConstFun hz)

private lemma real_one_add_div_pos {α : ℝ} (hα : -1 < α) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 + α / (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [show 1 + α / (k : ℝ) = ((k : ℝ) + α) / (k : ℝ) by field_simp [hk_pos.ne']]
  exact div_pos (by linarith) hk_pos

private lemma borweinDykshoorn_ofReal_pos {α : ℝ} (hα : -1 < α) :
    0 < (borweinDykshoorn (α : ℂ)).re := by
  have hpart_pos : ∀ n : ℕ, 0 ≤ (borweinDykshoornPartial n (α : ℂ)).re := fun n ↦ by
    rw [borweinDykshoornPartial_ofReal, Complex.ofReal_re]
    exact Finset.prod_nonneg fun k hk ↦
      zpow_nonneg (real_one_add_div_pos hα (Finset.mem_Icc.mp hk).1).le _
  have hlim : Tendsto (fun n ↦ (borweinDykshoornPartial n (α : ℂ)).re) atTop
      (𝓝 (borweinDykshoorn (α : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_borweinDykshoornPartial (α : ℂ))
  exact lt_of_le_of_ne (ge_of_tendsto hlim (Eventually.of_forall hpart_pos)) fun h0 ↦
    borweinDykshoorn_ne_zero (ofReal_ne_neg_add_one hα)
      (Complex.ext h0.symm (borweinDykshoorn_real α))

/-- Conditional `HasSum` for $\gamma_\alpha(-1)$ for all real $\alpha > -1$:
$\gamma_\alpha(-1) = \alpha - \log D(\alpha)$. -/
theorem hasSum_genEulerConstFunReal_neg_one {α : ℝ} (hα : -1 < α) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (α - ((n : ℝ) + 1) * Real.log (1 + α / ((n : ℝ) + 1))))
      (α - Real.log ((borweinDykshoorn (α : ℂ)).re)) (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (α - ((n : ℝ) + 1) * Real.log (1 + α / ((n : ℝ) + 1)))
  have hsum_odd : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n + 1), f k =
      α - Real.log ((borweinDykshoornPartial n (α : ℂ)).re) := fun n ↦ by
    induction n with
    | zero => rw [borweinDykshoornPartial_zero]; simp [f]
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have hfac_re : (borweinDykshoornPartial (n + 1) (α : ℂ)).re =
          (borweinDykshoornPartial n (α : ℂ)).re *
            ((1 + α / (2 * ((n : ℝ) + 1))) ^ (-((2 * (n + 1) : ℕ) : ℤ)) *
              (1 + α / (2 * ((n : ℝ) + 1) + 1)) ^ (2 * (n + 1) + 1)) := by
        rw [borweinDykshoornPartial_succ, borweinDykshoornPairFactor_ofReal, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hpart_pos : 0 < (borweinDykshoornPartial n (α : ℂ)).re := by
        rw [borweinDykshoornPartial_ofReal, Complex.ofReal_re]
        exact Finset.prod_pos fun k hk ↦
          zpow_pos (real_one_add_div_pos hα (Finset.mem_Icc.mp hk).1) _
      have hpos1 : 0 < 1 + α / (2 * ((n : ℝ) + 1)) := by
        simpa using real_one_add_div_pos hα (k := 2 * (n + 1)) (by omega)
      have hpos2 : 0 < 1 + α / (2 * ((n : ℝ) + 1) + 1) := by
        simpa using real_one_add_div_pos hα (k := 2 * (n + 1) + 1) (by omega)
      dsimp [f]
      rw [hfac_re, Real.log_mul hpart_pos.ne'
        (mul_ne_zero (zpow_ne_zero _ hpos1.ne') (pow_ne_zero _ hpos2.ne')),
        Real.log_mul (zpow_ne_zero _ hpos1.ne') (pow_ne_zero _ hpos2.ne'),
        Real.log_zpow, Real.log_pow, neg_one_pow_two_mul_add_one,
        show 2 * n + 2 = 2 * (n + 1) by omega, neg_one_pow_two_mul]
      push_cast; ring
  have hodd : Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 * n + 1), f k) atTop
      (𝓝 (α - Real.log ((borweinDykshoorn (α : ℂ)).re))) :=
    ((tendsto_const_nhds (x := α)).sub ((Real.continuousAt_log
      (borweinDykshoorn_ofReal_pos hα).ne').tendsto.comp
        (Complex.continuous_re.continuousAt.tendsto.comp
          (tendsto_borweinDykshoornPartial (α : ℂ))))).congr
      fun n ↦ (hsum_odd n).symm
  have hterm0 : Tendsto (fun n : ℕ ↦ α - (((2 * n + 2 : ℕ) : ℝ) *
      Real.log (1 + α / ((2 * n + 2 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := α)).sub
      ((Real.tendsto_mul_log_one_add_div_atTop α).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_two_mul_add 2)))
  have hterm : Tendsto
      (fun n : ℕ ↦ α - ((2 * (n : ℝ) + 2) * Real.log (1 + α / (2 * (n : ℝ) + 2))))
      atTop (𝓝 0) := hterm0.congr fun n ↦ by push_cast; rfl
  have hsub : Tendsto (fun n ↦ (∑ k ∈ Finset.range (2 * n + 1), f k) -
      (α - (2 * (n : ℝ) + 2) * Real.log (1 + α / (2 * (n : ℝ) + 2)))) atTop
      (𝓝 (α - Real.log ((borweinDykshoorn (α : ℂ)).re))) := by simpa using hodd.sub hterm
  have heven : Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 * n + 2), f k) atTop
      (𝓝 (α - Real.log ((borweinDykshoorn (α : ℂ)).re))) :=
    hsub.congr fun n ↦ by
      nth_rw 2 [Finset.sum_range_succ]
      rw [show f (2 * n + 1) =
          -(α - (2 * (n : ℝ) + 2) * Real.log (1 + α / (2 * (n : ℝ) + 2))) by
        dsimp [f]; rw [neg_one_pow_two_mul_add_one]; push_cast; ring]; ring
  exact (tendsto_of_even_odd hodd heven).congr fun n ↦ rfl

/-- Exponential formula $D(\alpha) = \exp(\alpha - \gamma_\alpha(-1))$ for $\alpha > -1$. -/
theorem borweinDykshoorn_eq_exp_genEulerConstFunReal {α : ℝ} (hα : -1 < α) :
    borweinDykshoorn (α : ℂ) = ((Real.exp (α - genEulerConstFunReal α (-1)) : ℝ) : ℂ) := by
  rw [show genEulerConstFunReal α (-1) = α - Real.log ((borweinDykshoorn (α : ℂ)).re) by
    rw [genEulerConstFunReal_def]; exact (hasSum_genEulerConstFunReal_neg_one hα).tsum_eq,
    sub_sub_cancel, Real.exp_log (borweinDykshoorn_ofReal_pos hα)]
  exact Complex.ext rfl (borweinDykshoorn_real α)

private lemma kurokawaSine_two_ofReal_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    0 < (Complex.kurokawaSine 2 (x : ℂ)).re := by
  have hIoo : ∀ t : ℝ, 0 < t → t < 1 → 0 < (Complex.kurokawaSine 2 (t : ℂ)).re :=
    fun t ht0 ht1 ↦ by
      rw [Complex.kurokawaSine_two_eq_mul_exp_clausen ht0 ht1, Complex.ofReal_re]
      exact mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
          (by nlinarith [Real.pi_pos]))) t) (Real.exp_pos _)
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hinv := Complex.kurokawaSine_two_neg (z := (-x : ℂ)) fun k _ hk ↦ by
      have hkx : -x = (k : ℝ) := by simpa using congrArg Complex.re hk
      have : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
      have : k < (1 : ℤ) := by exact_mod_cast (by linarith [abs_lt.mp hx] : (k : ℝ) < 1)
      omega
    rw [show -(-x : ℂ) = (x : ℂ) by ring] at hinv
    have hC := eq_ofReal_re (kurokawaSine_two_ofReal_im (-x))
    rw [Complex.ofReal_neg] at hC
    rw [hinv, hC, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr (by
      simpa [Complex.ofReal_neg] using
        hIoo (-x) (neg_pos.mpr hneg) (by linarith [(abs_lt.mp hx).1]))
  · exact hIoo x hpos (abs_lt.mp hx).2

/-- Section 7 Question 1 (L521--525): relation between `genEulerConstFunReal` at `-1` and
Kurokawa's double sine function for `|x| < 1`, `x ≠ 0`:
$\gamma_{-x}(-1) - \gamma_x(-1) = 4 \log \mathcal{S}_2(x / 2) - \log \mathcal{S}_2(x) - x$. -/
theorem genEulerConstFunReal_neg_sub_eq_log_kurokawaSine_two
    {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    genEulerConstFunReal (-x) (-1) - genEulerConstFunReal x (-1) =
      4 * Real.log (Complex.kurokawaSine 2 ((x / 2 : ℝ) : ℂ)).re -
        Real.log (Complex.kurokawaSine 2 (x : ℂ)).re - x := by
  have hx_lt := abs_lt.mp hx
  have hx_not_int : ∀ k : ℤ, x ≠ k := fun k hk ↦ by
    rcases lt_trichotomy k 0 with hk0 | rfl | hk1
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      linarith [hx_lt.1, hk]
    · exact hx0 (by simpa using hk)
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith [hx_lt.2, hk]
  have hd1 := congrArg Complex.re (borweinDykshoorn_eq_exp_genEulerConstFunReal hx_lt.1)
  have hd2 := congrArg Complex.re
    (borweinDykshoorn_eq_exp_genEulerConstFunReal (by linarith [hx_lt.2] : -1 < -x))
  rw [Complex.ofReal_re] at hd1 hd2
  have hthm1 := borweinDykshoorn_div_neg_real hx_not_int
  rw [hd1, hd2, ← Real.exp_sub] at hthm1
  have hs_half_pos := kurokawaSine_two_ofReal_pos_of_abs_lt_one (by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith) (div_ne_zero hx0 two_ne_zero)
  have hs_pos := kurokawaSine_two_ofReal_pos_of_abs_lt_one hx hx0
  have hlog := congrArg Real.log hthm1
  rw [Real.log_exp, Real.log_mul (Real.exp_pos x).ne'
      (div_ne_zero (pow_ne_zero 4 hs_half_pos.ne') hs_pos.ne'),
    Real.log_exp, Real.log_div (pow_ne_zero 4 hs_half_pos.ne') hs_pos.ne',
    Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

end Papers.arxiv_2205_09492
