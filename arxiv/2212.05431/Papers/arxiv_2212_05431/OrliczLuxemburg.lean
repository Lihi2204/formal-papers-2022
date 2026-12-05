module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ModularFunctional
public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dyadic Weight, Young Functions, and Luxemburg Norms on `(0, 1)`

Foundational definitions and properties from Section 3 of `arXiv:2212.05431` (*Trigonometric
subsystems*):

1. **Dyadic support and weight `\rho(n)`** (`\eqref{x18}`): `dyadicSupport n` and
   `dyadicWeight n = (dyadicSupport n).card`, binary reconstruction
   `sum_two_pow_dyadicSupport`, and Walsh factorization `walshFun_eq_prod_dyadicSupport`.
2. **Young functions and Luxemburg norm on `(0, 1)`**: `IsPaperYoungFunction Φ`
   (nonnegative convex on `[0, ∞)` with `\Phi(t)/t \to 0` as `t \to 0+` and `\Phi(t)/t \to \infty`
   as `t \to \infty`), unit-interval Orlicz modular `unitOrliczModular Φ`, Luxemburg norm
   `luxemburgNormUnit Φ f` defined via `Convex.luxemburgFunctional` on
   `MeasureTheory.unitIntervalVolume`, triangle inequality `luxemburgNormUnit_add_le`,
   a.e. monotonicity `luxemburgNormUnit_mono_ae`, and `L^p(0, 1)` recovery `luxemburgNormUnit_rpow`.

## Main declarations

* `Papers.arxiv_2212_05431.dyadicSupport`, `Papers.arxiv_2212_05431.dyadicWeight`,
  `Papers.arxiv_2212_05431.sum_two_pow_dyadicSupport`,
  `Papers.arxiv_2212_05431.walshFun_eq_prod_dyadicSupport`.
* `Papers.arxiv_2212_05431.IsPaperYoungFunction`,
  `Papers.arxiv_2212_05431.isPaperYoungFunction_rpow`,
  `Papers.arxiv_2212_05431.isPaperYoungFunction_xlogx`,
  `Papers.arxiv_2212_05431.unitOrliczModular`,
  `Papers.arxiv_2212_05431.luxemburgNormUnit`,
  `Papers.arxiv_2212_05431.luxemburgNormUnit_add_le`,
  `Papers.arxiv_2212_05431.luxemburgNormUnit_mono_ae`,
  `Papers.arxiv_2212_05431.luxemburgNormUnit_rpow`.

## Source correspondence

- Specification file: `main.tex`.
- Section 3 (`\eqref{x18}`, Young functions, Luxemburg norm): `dyadicSupport`, `dyadicWeight`,
  `IsPaperYoungFunction`, `unitOrliczModular`, `luxemburgNormUnit`, `luxemburgNormUnit_rpow`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2212_05431

section DyadicWeight

/-- The dyadic support `{i ≤ ⌊log₂ n⌋ | (n / 2^i) % 2 = 1}` of `n : ℕ`. -/
@[expose] def dyadicSupport (n : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 n + 1)).filter (fun i ↦ (n / 2 ^ i) % 2 = 1)

/-- Definitional unfolding of `dyadicSupport`. -/
theorem dyadicSupport_def (n : ℕ) :
    dyadicSupport n = (Finset.range (Nat.log 2 n + 1)).filter (fun i ↦ (n / 2 ^ i) % 2 = 1) :=
  rfl

/-- The dyadic weight `\rho(n)` counting nonzero binary digits of `n : ℕ`. -/
@[expose] def dyadicWeight (n : ℕ) : ℕ :=
  (dyadicSupport n).card

/-- Definitional unfolding of `dyadicWeight`. -/
theorem dyadicWeight_def (n : ℕ) : dyadicWeight n = (dyadicSupport n).card :=
  rfl

/-- The dyadic support of `0` is empty. -/
@[simp, grind =]
theorem dyadicSupport_zero : dyadicSupport 0 = ∅ := by ext i; simp [dyadicSupport_def]

/-- The dyadic weight of `0` is `0`. -/
@[simp, grind =]
theorem dyadicWeight_zero : dyadicWeight 0 = 0 := by simp [dyadicWeight_def]

/-- The dyadic support of `2 ^ k` is `{k}`. -/
@[simp, grind =]
theorem dyadicSupport_two_pow (k : ℕ) : dyadicSupport (2 ^ k) = {k} := by
  ext i
  rw [dyadicSupport_def, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
    Nat.log_pow (by decide : 1 < 2) k]
  refine ⟨fun ⟨hik, hmod⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hpow : 2 ^ k = 2 ^ i * (2 ^ (k - 1 - i) * 2) := by
      rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
    rw [hpow, Nat.mul_div_right _ (Nat.two_pow_pos i), Nat.mul_mod_left] at hmod; omega
  · rintro rfl; refine ⟨by omega, ?_⟩; rw [Nat.div_self (Nat.two_pow_pos i)]

/-- Every power of two `2 ^ k` has dyadic weight `1`. -/
@[simp, grind =]
theorem dyadicWeight_two_pow (k : ℕ) : dyadicWeight (2 ^ k) = 1 := by simp [dyadicWeight_def]

private theorem sum_binary_digits_aux (m a : ℕ) :
    ∑ i ∈ Finset.range m, ((a / 2 ^ i) % 2) * 2 ^ i = a % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 := Nat.div_add_mod (a % (2 ^ m * 2)) (2 ^ m)
    rw [Nat.mod_mul_right_div_self a (2 ^ m) 2, Nat.mod_mul_right_mod a (2 ^ m) 2,
      mul_comm] at h1; omega

/-- Binary reconstruction: summing `2 ^ i` over `dyadicSupport n` recovers `n`. -/
theorem sum_two_pow_dyadicSupport (n : ℕ) : ∑ i ∈ dyadicSupport n, 2 ^ i = n := by
  have hcongr :
      ∑ i ∈ Finset.range (Nat.log 2 n + 1), (if (n / 2 ^ i) % 2 = 1 then 2 ^ i else 0) =
        ∑ i ∈ Finset.range (Nat.log 2 n + 1), ((n / 2 ^ i) % 2) * 2 ^ i :=
    Finset.sum_congr rfl fun i _ ↦ by
      have : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases (n / 2 ^ i) % 2 <;> simp
  rw [dyadicSupport_def, Finset.sum_filter, hcongr, sum_binary_digits_aux]
  exact Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

/-- Injectivity of `dyadicSupport` on `ℕ`. -/
theorem dyadicSupport_injective : Function.Injective dyadicSupport := fun m n h ↦ by
  rw [← sum_two_pow_dyadicSupport m, ← sum_two_pow_dyadicSupport n, h]

/-- A natural number has dyadic weight `0` if and only if it is `0`. -/
@[simp, grind =]
theorem dyadicWeight_eq_zero_iff {n : ℕ} : dyadicWeight n = 0 ↔ n = 0 := by
  refine ⟨fun hw ↦ ?_, by rintro rfl; exact dyadicWeight_zero⟩
  rw [dyadicWeight_def, Finset.card_eq_zero] at hw
  have hsum := sum_two_pow_dyadicSupport n
  rw [hw, Finset.sum_empty] at hsum; exact hsum.symm

/-- Canonical Walsh numeration: `walshFun n x` is the product of `rademacherFun (i + 1) x`
over `i ∈ dyadicSupport n`. -/
theorem walshFun_eq_prod_dyadicSupport (n : ℕ) (x : ℝ) :
    MeasureTheory.walshFun n x = ∏ i ∈ dyadicSupport n, MeasureTheory.rademacherFun (i + 1) x := by
  rw [MeasureTheory.walshFun_def, dyadicSupport_def, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (n / 2 ^ i) % 2 <;> simp

end DyadicWeight

section PaperYoungFunctions

/-- A Young function `Φ : ℝ → ℝ` on `[0, ∞)`: convex and nonnegative on `[0, ∞)` with
`Φ(0) = 0`, `\lim_{t \to 0+} Φ(t)/t = 0`, and `\lim_{t \to \infty} Φ(t)/t = \infty`. -/
@[expose] def IsPaperYoungFunction (Φ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici 0) Φ ∧
    Φ 0 = 0 ∧
    (∀ t ≥ 0, 0 ≤ Φ t) ∧
    Filter.Tendsto (fun t ↦ Φ t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun t ↦ Φ t / t) Filter.atTop Filter.atTop

/-- Simp/grind equivalence characterization of `IsPaperYoungFunction`. -/
@[simp, grind =]
theorem isPaperYoungFunction_iff {Φ : ℝ → ℝ} :
    IsPaperYoungFunction Φ ↔
      ConvexOn ℝ (Set.Ici 0) Φ ∧
        Φ 0 = 0 ∧
        (∀ t ≥ 0, 0 ≤ Φ t) ∧
        Filter.Tendsto (fun t ↦ Φ t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (fun t ↦ Φ t / t) Filter.atTop Filter.atTop :=
  Iff.rfl

/-- Convexity of `IsPaperYoungFunction Φ` on `[0, ∞)`. -/
theorem IsPaperYoungFunction.convexOn {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    ConvexOn ℝ (Set.Ici 0) Φ :=
  hΦ.1

/-- Every `IsPaperYoungFunction Φ` vanishes at `0`. -/
theorem IsPaperYoungFunction.map_zero {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) : Φ 0 = 0 :=
  hΦ.2.1

/-- Nonnegativity of `IsPaperYoungFunction Φ` on `[0, ∞)`. -/
theorem IsPaperYoungFunction.nonneg {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Φ t :=
  hΦ.2.2.1 t ht

/-- Right-hand slope limit `\lim_{t \to 0+} Φ(t) / t = 0` for `IsPaperYoungFunction Φ`. -/
theorem IsPaperYoungFunction.tendsto_div_nhdsWithin_zero {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    Filter.Tendsto (fun t ↦ Φ t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  hΦ.2.2.2.1

/-- Superlinear growth limit `\lim_{t \to \infty} Φ(t) / t = \infty` for
`IsPaperYoungFunction Φ`. -/
theorem IsPaperYoungFunction.tendsto_div_atTop {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    Filter.Tendsto (fun t ↦ Φ t / t) Filter.atTop Filter.atTop :=
  hΦ.2.2.2.2

/-- Superlinear growth limit `\lim_{t \to \infty} t / Φ(t) = 0` for `IsPaperYoungFunction Φ`. -/
theorem IsPaperYoungFunction.tendsto_id_div_atTop {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    Filter.Tendsto (fun t ↦ t / Φ t) Filter.atTop (nhds 0) :=
  hΦ.tendsto_div_atTop.inv_tendsto_atTop.congr fun t ↦ inv_div (Φ t) t

/-- Star-shaped scaling inequality `Φ (θ * t) ≤ θ * Φ t` for `0 ≤ θ ≤ 1` and `0 ≤ t`. -/
theorem IsPaperYoungFunction.map_mul_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t) :
    Φ (θ * t) ≤ θ * Φ t := by
  have hconv := hΦ.convexOn.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht)
    (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  simpa [smul_eq_mul, hΦ.map_zero] using hconv

/-- Every `IsPaperYoungFunction Φ` is monotone increasing on `[0, ∞)`. -/
theorem IsPaperYoungFunction.monotoneOn {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    MonotoneOn Φ (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy with rfl | hypos
  · rw [le_antisymm hxy hx]
  · have hθ1 : x / y ≤ 1 := (div_le_one hypos).mpr hxy
    have hmul := hΦ.map_mul_le (div_nonneg hx hypos.le) hθ1 hypos.le
    rw [div_mul_cancel₀ x hypos.ne'] at hmul
    exact hmul.trans (mul_le_of_le_one_left (hΦ.nonneg hypos.le) hθ1)

/-- Every `IsPaperYoungFunction Φ` is continuous on `[0, ∞)`. -/
theorem IsPaperYoungFunction.continuousOn {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    ContinuousOn Φ (Set.Ici 0) := by
  have hint : ContinuousOn Φ (Set.Ioi 0) := by
    simpa [interior_Ici] using hΦ.convexOn.continuousOn_interior
  have h0_oi : ContinuousWithinAt Φ (Set.Ioi 0) 0 := by
    rw [ContinuousWithinAt, hΦ.map_zero]
    have hlim : Tendsto (fun t : ℝ ↦ t * (Φ t / t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).mul
        hΦ.tendsto_div_nhdsWithin_zero
    rw [mul_zero] at hlim
    exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun _ ht ↦ mul_div_cancel₀ _ ht.ne')
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [Metric.continuousWithinAt_iff] at h0_oi ⊢
    intro ε hε; obtain ⟨δ, hδ, h⟩ := h0_oi ε hε
    refine ⟨δ, hδ, fun {y} hy hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hypos
    · simp [hε]
    · exact h hypos hdist
  · exact ((hint x hxpos).continuousAt (Ioi_mem_nhds hxpos)).continuousWithinAt

private theorem IsPaperYoungFunction.pos_of_ge_pos {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (hΦt₀ : 0 < Φ t₀) (ht : t₀ ≤ t) :
    0 < Φ t :=
  lt_of_lt_of_le hΦt₀ (hΦ.monotoneOn ht₀.le (ht₀.le.trans ht) ht)

/-- Every `IsPaperYoungFunction Φ` satisfies `Φ(t) → ∞` as `t → ∞`. -/
theorem IsPaperYoungFunction.tendsto_atTop {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    Filter.Tendsto Φ Filter.atTop Filter.atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [hΦ.tendsto_div_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with
    t ht hpos
  exact (one_le_div hpos).mp ht

/-- Every `IsPaperYoungFunction Φ` takes a strictly positive value at some `t₀ > 0`. -/
theorem IsPaperYoungFunction.exists_pos {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    ∃ t₀ > 0, 0 < Φ t₀ := by
  obtain ⟨t, ht1, ht0⟩ := ((hΦ.tendsto_atTop.eventually_ge_atTop (1 : ℝ)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  exact ⟨t, ht0, lt_of_lt_of_le zero_lt_one ht1⟩

/-- The identically zero function is not an `IsPaperYoungFunction`. -/
theorem not_isPaperYoungFunction_zero : ¬ IsPaperYoungFunction (fun _ ↦ 0) := by
  intro hΦ
  obtain ⟨t, ht⟩ := (hΦ.tendsto_div_atTop.eventually_ge_atTop (1 : ℝ)).exists
  simp only [zero_div] at ht
  linarith

/-- For every `p > 1`, `t ↦ t ^ p` is an `IsPaperYoungFunction`. -/
theorem isPaperYoungFunction_rpow {p : ℝ} (hp : 1 < p) :
    IsPaperYoungFunction (fun t : ℝ ↦ t ^ p) := by
  have hp0 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨convexOn_rpow hp.le, Real.zero_rpow (zero_lt_one.trans hp).ne',
    fun t ht ↦ Real.rpow_nonneg ht p, ?_, ?_⟩
  · have hlim : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (nhds 0) (nhds 0) := by
      simpa [Real.zero_rpow hp0.ne'] using
        ((Real.continuous_rpow_const hp0.le).continuousAt (x := (0 : ℝ))).tendsto
    exact (tendsto_nhdsWithin_of_tendsto_nhds hlim).congr'
      (Eventually.mono self_mem_nhdsWithin fun _ ht ↦ Real.rpow_sub_one ht.ne' p)
  · refine (tendsto_rpow_atTop hp0).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact Real.rpow_sub_one ht.ne' p

/-- `t ↦ t * Real.log (1 + t)` is an `IsPaperYoungFunction`. -/
theorem isPaperYoungFunction_xlogx :
    IsPaperYoungFunction (fun t : ℝ ↦ t * Real.log (1 + t)) := by
  refine ⟨?_, by simp, fun t (ht : 0 ≤ t) ↦ mul_nonneg ht
    (Real.log_nonneg (le_add_of_nonneg_right ht)), ?_, ?_⟩
  · let f : ℝ → ℝ := fun t ↦ t * Real.log (1 + t)
    let f' : ℝ → ℝ := fun t ↦ Real.log (1 + t) + t / (1 + t)
    let f'' : ℝ → ℝ := fun t ↦ (1 + t)⁻¹ + 1 / (1 + t) ^ 2
    have hf_cont : ContinuousOn f (Set.Ici 0) :=
      continuousOn_id.mul
        (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
          fun t (ht : 0 ≤ t) ↦ (add_pos_of_pos_of_nonneg zero_lt_one ht).ne')
    have hf' : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivWithinAt f (f' x) (interior (Set.Ici 0)) x := by
      intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
      have hx1 : 1 + x ≠ 0 := by linarith
      have hd := (hasDerivAt_id x).mul
        ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1))
      dsimp only [Function.comp_apply, id_eq] at hd
      rw [show 1 * Real.log (1 + x) + x * ((1 + x)⁻¹ * 1) = f' x by
        simp only [f', div_eq_mul_inv, one_mul, mul_one]] at hd
      exact hd.hasDerivWithinAt
    have hf'' : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivWithinAt f' (f'' x) (interior (Set.Ici 0)) x := by
      intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
      have hx1 : 1 + x ≠ 0 := by linarith
      have hd := ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1)).add
        ((hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) hx1)
      dsimp only [Function.comp_apply, id_eq] at hd
      rw [show (1 + x)⁻¹ * 1 + (1 * (1 + x) - x * 1) / (1 + x) ^ 2 = f'' x by
        simp only [f'']; ring] at hd
      exact hd.hasDerivWithinAt
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) hf_cont hf' hf'' fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx1 : 0 < 1 + x := by linarith
    positivity
  · have hcont : ContinuousAt (fun t : ℝ ↦ Real.log (1 + t)) 0 :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp
        (continuous_const.add continuous_id).continuousAt
    have hcont0 : Tendsto (fun t : ℝ ↦ Real.log (1 + t)) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto
    exact (tendsto_nhdsWithin_of_tendsto_nhds hcont0).congr'
      (Eventually.mono self_mem_nhdsWithin fun _ ht ↦ (mul_div_cancel_left₀ _ ht.ne').symm)
  · refine (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (mul_div_cancel_left₀ _ ht.ne').symm

/-- The unit-interval Orlicz modular `ρ_Φ(f) = ∫⁻ x, Φ(|f(x)|) dμ` on
`MeasureTheory.unitIntervalVolume`. -/
noncomputable def unitOrliczModular (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂MeasureTheory.unitIntervalVolume

/-- Definitional unfolding of `unitOrliczModular`. -/
theorem unitOrliczModular_def (Φ : ℝ → ℝ) :
    unitOrliczModular Φ =
      fun f ↦ ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂MeasureTheory.unitIntervalVolume := by
  rfl

/-- Pointwise evaluation formula for `unitOrliczModular`. -/
@[simp, grind =]
theorem unitOrliczModular_apply (Φ : ℝ → ℝ) (f : ℝ → ℝ) :
    unitOrliczModular Φ f = ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂MeasureTheory.unitIntervalVolume := by
  rfl

/-- The Luxemburg norm `‖f‖_Φ` on `(0, 1)` with respect to Lebesgue measure,
defined via `Convex.luxemburgFunctional` (`PaperLib.Analysis.Convex.ModularFunctional`)
on `MeasureTheory.unitIntervalVolume`. -/
noncomputable abbrev luxemburgNormUnit (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  (Convex.luxemburgFunctional (unitOrliczModular Φ) f).toReal

/-- Composition of a continuous function on `[0, ∞)` with an a.e.-nonnegative measurable function
is a.e.-strongly measurable. -/
theorem aemeasurable_comp_nonneg_of_continuousOn {Φ : ℝ → ℝ}
    (hΦ : ContinuousOn Φ (Set.Ici 0)) {g : ℝ → ℝ} {μ : Measure ℝ}
    (hg : AEStronglyMeasurable g μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    AEStronglyMeasurable (fun x ↦ Φ (g x)) μ := by
  have hcont₀ : Continuous (fun t ↦ Φ (max t 0)) :=
    hΦ.comp_continuous (continuous_id.max continuous_const)
      fun x ↦ Set.mem_Ici.mpr (le_max_right x 0)
  exact (hcont₀.comp_aestronglyMeasurable hg).congr (hnn.mono fun x hx ↦ by simp [max_eq_left hx])

private theorem unitOrliczModular_inv_smul_eq {Φ : ℝ → ℝ} {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    unitOrliczModular Φ (lam⁻¹ • f) =
      ∫⁻ x, ENNReal.ofReal (Φ (|f x| / lam)) ∂volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [unitOrliczModular_apply, MeasureTheory.unitIntervalVolume_def]
  congr 1; ext x
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hlam, inv_mul_eq_div]

private theorem unitOrliczModular_le_one_of_integral_le_one {Φ : ℝ → ℝ}
    (hΦ : IsPaperYoungFunction Φ) {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hint : IntegrableOn (fun x ↦ Φ (|f x| / lam)) (Set.Ioo 0 1) volume)
    (hle : ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|f x| / lam) ≤ 1) :
    unitOrliczModular Φ (lam⁻¹ • f) ≤ 1 := by
  rw [unitOrliczModular_inv_smul_eq hlam,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ hΦ.nonneg (div_nonneg (abs_nonneg _) hlam.le))]
  exact ENNReal.ofReal_le_one.mpr hle

private theorem integrableOn_and_integral_le_one_of_unitOrliczModular_le_one {Φ : ℝ → ℝ}
    (hΦ : IsPaperYoungFunction Φ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1))) {lam : ℝ} (hlam : 0 < lam)
    (hmod : unitOrliczModular Φ (lam⁻¹ • f) ≤ 1) :
    IntegrableOn (fun x ↦ Φ (|f x| / lam)) (Set.Ioo 0 1) volume ∧
      ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|f x| / lam) ≤ 1 := by
  rw [unitOrliczModular_inv_smul_eq hlam] at hmod
  have hmeas : AEStronglyMeasurable (fun x ↦ Φ (|f x| / lam)) (volume.restrict (Set.Ioo 0 1)) :=
    aemeasurable_comp_nonneg_of_continuousOn hΦ.continuousOn
      ((continuous_abs.div_const lam).comp_aestronglyMeasurable hf)
      (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) hlam.le)
  have hfin : HasFiniteIntegral (fun x ↦ Φ (|f x| / lam)) (volume.restrict (Set.Ioo 0 1)) := by
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x, ‖Φ (|f x| / lam)‖ₑ ∂volume.restrict (Set.Ioo (0 : ℝ) 1)) =
        ∫⁻ x, ENNReal.ofReal (Φ (|f x| / lam)) ∂volume.restrict (Set.Ioo (0 : ℝ) 1) := by
      congr 1; ext x
      exact Real.eNorm_eq_ofReal (hΦ.nonneg (div_nonneg (abs_nonneg _) hlam.le))
    rw [heq]
    exact hmod.trans_lt ENNReal.one_lt_top
  have hint : IntegrableOn (fun x ↦ Φ (|f x| / lam)) (Set.Ioo 0 1) volume := ⟨hmeas, hfin⟩
  have hle : ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|f x| / lam) ≤ 1 := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ hΦ.nonneg (div_nonneg (abs_nonneg _) hlam.le))] at hmod
    exact (ENNReal.ofReal_le_one).mp hmod
  exact ⟨hint, hle⟩

private theorem luxemburgFunctional_lt_top_of_bdd {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)))
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ M) :
    Convex.luxemburgFunctional (unitOrliczModular Φ) f < ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hΦ.continuousOn 0 (Set.mem_Ici.mpr le_rfl)) 1 zero_lt_one
  let lam : ℝ := M' / (δ / 2)
  have hlam_pos : 0 < lam := div_pos hM'_pos (half_pos hδ_pos)
  have hpt_le : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), Φ (|f x| / lam) ≤ 1 := by
    filter_upwards [hM] with x hx
    have hnn : 0 ≤ |f x| / lam := div_nonneg (abs_nonneg _) hlam_pos.le
    have hlt : |f x| / lam < δ := by
      have h1 : |f x| / lam ≤ δ / 2 := by
        rw [div_le_iff₀ hlam_pos]
        have heq : (δ / 2) * lam = M' := by simp only [lam]; field_simp [hδ_pos.ne']
        linarith [hx.trans (le_max_left M 1)]
      linarith
    have hΦ_lt := hδ (Set.mem_Ici.mpr hnn) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; exact hlt)
    rw [hΦ.map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hΦ.nonneg hnn)] at hΦ_lt
    exact hΦ_lt.le
  have hint : IntegrableOn (fun x ↦ Φ (|f x| / lam)) (Set.Ioo 0 1) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      (aemeasurable_comp_nonneg_of_continuousOn hΦ.continuousOn
        ((continuous_abs.div_const lam).comp_aestronglyMeasurable hf)
        (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) hlam_pos.le))
      (hpt_le.mono fun _ hx ↦ by
        rw [Real.norm_of_nonneg (hΦ.nonneg (div_nonneg (abs_nonneg _) hlam_pos.le))]; exact hx)
  have hle : ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|f x| / lam) ≤ 1 := by
    have hmono := integral_mono_ae hint (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hpt_le
    rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one,
      one_mul] at hmono
  exact (Convex.luxemburgFunctional_le_ofReal hlam_pos
    (unitOrliczModular_le_one_of_integral_le_one hΦ hlam_pos hint hle)).trans_lt
      ENNReal.ofReal_lt_top

/-- Nonnegativity of `luxemburgNormUnit`. -/
theorem luxemburgNormUnit_nonneg (Φ : ℝ → ℝ) (f : ℝ → ℝ) :
    0 ≤ luxemburgNormUnit Φ f :=
  ENNReal.toReal_nonneg

/-- The Luxemburg norm of the zero function vanishes for every `IsPaperYoungFunction`. -/
theorem luxemburgNormUnit_zero {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    luxemburgNormUnit Φ 0 = 0 := by
  have hmod0 : ∀ c : ℝ, 0 < c → unitOrliczModular Φ (c⁻¹ • (0 : ℝ → ℝ)) ≤ 1 := fun c _ ↦ by
    simp [unitOrliczModular_apply, hΦ.map_zero]
  have hlux0 : Convex.luxemburgFunctional (unitOrliczModular Φ) (0 : ℝ → ℝ) = 0 := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_) bot_le
    rcases eq_or_ne r ⊤ with rfl | htop
    · exact le_top
    · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
      exact (Convex.luxemburgFunctional_le_ofReal hrpos (hmod0 r.toReal hrpos)).trans_eq
        (ENNReal.ofReal_toReal htop)
  simp [luxemburgNormUnit, hlux0]

/-- Upper bound `luxemburgNormUnit Φ f ≤ lam` from a single feasible scale `lam > 0`
with `∫_{(0, 1)} Φ(|f|/lam) ≤ 1`. -/
theorem luxemburgNormUnit_le_of_integral_le_one {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hint : IntegrableOn (fun x ↦ Φ (|f x| / lam)) (Set.Ioo 0 1) volume)
    (hle : ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|f x| / lam) ≤ 1) :
    luxemburgNormUnit Φ f ≤ lam := by
  have hle' := Convex.luxemburgFunctional_le_ofReal hlam
    (unitOrliczModular_le_one_of_integral_le_one hΦ hlam hint hle)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle').trans_eq (ENNReal.toReal_ofReal hlam.le)

/-- Strict upper bound `luxemburgNormUnit Φ f < c` yields a feasible scale `0 < lam < c`
with `IntegrableOn (fun x ↦ Φ (|f x| / lam)) (Set.Ioo 0 1) volume` and
`∫ x in Set.Ioo 0 1, Φ (|f x| / lam) ≤ 1`. -/
theorem exists_lt_integral_le_one_of_luxemburgNormUnit_lt {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)))
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ M)
    {c : ℝ} (hlt : luxemburgNormUnit Φ f < c) :
    ∃ lam : ℝ, 0 < lam ∧ lam < c ∧
      IntegrableOn (fun x ↦ Φ (|f x| / lam)) (Set.Ioo 0 1) volume ∧
      ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|f x| / lam) ≤ 1 := by
  have hc_pos : 0 < c := lt_of_le_of_lt (luxemburgNormUnit_nonneg Φ f) hlt
  have hfin : Convex.luxemburgFunctional (unitOrliczModular Φ) f ≠ ⊤ :=
    (luxemburgFunctional_lt_top_of_bdd hΦ hf hbdd).ne
  have hlt_enn : Convex.luxemburgFunctional (unitOrliczModular Φ) f < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hlt
  rw [Convex.luxemburgFunctional_apply, sInf_lt_iff] at hlt_enn
  obtain ⟨_, ⟨lam, hlam_pos, rfl, hmod⟩, hlam_lt_enn⟩ := hlt_enn
  have hlam_lt : lam < c := (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hlam_lt_enn
  obtain ⟨hint, hle⟩ :=
    integrableOn_and_integral_le_one_of_unitOrliczModular_le_one hΦ hf hlam_pos hmod
  exact ⟨lam, hlam_pos, hlam_lt, hint, hle⟩

/-- Scalar homogeneity of `luxemburgNormUnit`. -/
theorem luxemburgNormUnit_smul {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) (c : ℝ) (f : ℝ → ℝ) :
    luxemburgNormUnit Φ (fun x ↦ c * f x) = |c| * luxemburgNormUnit Φ f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, abs_zero]
    exact luxemburgNormUnit_zero hΦ
  · have hle : ∀ (b : ℝ) (y : ℝ → ℝ), b ≠ 0 →
        Convex.luxemburgFunctional (unitOrliczModular Φ) (fun x ↦ b * y x) ≤
          ENNReal.ofReal |b| * Convex.luxemburgFunctional (unitOrliczModular Φ) y := by
      intro b y hb
      have hab : 0 < |b| := abs_pos.mpr hb
      rw [← ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hab).ne' ENNReal.ofReal_ne_top]
      rw [Convex.luxemburgFunctional_apply (unitOrliczModular Φ) y]
      refine le_sInf ?_
      rintro _ ⟨d, hd, rfl, hdy⟩
      rw [ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hab).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hab.le]
      refine Convex.luxemburgFunctional_le_ofReal (mul_pos hab hd) ?_
      have heq : unitOrliczModular Φ ((|b| * d)⁻¹ • (fun x ↦ b * y x)) =
          unitOrliczModular Φ (d⁻¹ • y) := by
        simp only [unitOrliczModular_apply, Pi.smul_apply, smul_eq_mul]
        congr 1; ext x; congr 1; congr 1
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos (mul_pos hab hd), mul_inv,
          abs_mul, abs_inv, abs_of_pos hd]
        field_simp [hab.ne', hd.ne']
      rwa [heq]
    have ha : 0 < |c| := abs_pos.mpr hc
    have heq_enn : Convex.luxemburgFunctional (unitOrliczModular Φ) (fun x ↦ c * f x) =
        ENNReal.ofReal |c| * Convex.luxemburgFunctional (unitOrliczModular Φ) f := by
      refine le_antisymm (hle c f hc) ?_
      have hinv := hle c⁻¹ (fun x ↦ c * f x) (inv_ne_zero hc)
      have hsimp : (fun x ↦ c⁻¹ * (c * f x)) = f := by ext x; rw [inv_mul_cancel_left₀ hc]
      rw [hsimp, abs_inv] at hinv
      calc ENNReal.ofReal |c| * Convex.luxemburgFunctional (unitOrliczModular Φ) f
          ≤ ENNReal.ofReal |c| *
              (ENNReal.ofReal |c|⁻¹ *
                Convex.luxemburgFunctional (unitOrliczModular Φ) (fun x ↦ c * f x)) := by gcongr
        _ = Convex.luxemburgFunctional (unitOrliczModular Φ) (fun x ↦ c * f x) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
                ENNReal.ofReal_one, one_mul]
    rw [luxemburgNormUnit, heq_enn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]

private noncomputable def aeUnitOrliczModular (Φ : ℝ → ℝ)
    (g : ℝ →ₘ[MeasureTheory.unitIntervalVolume] ℝ) : ℝ≥0∞ :=
  unitOrliczModular Φ g

private theorem aeUnitOrliczModular_isGroundedConvex {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    Convex.IsGroundedConvex (aeUnitOrliczModular Φ) := by
  rw [Convex.isGroundedConvex_iff]
  refine ⟨?_, ?_⟩
  · simp only [aeUnitOrliczModular, unitOrliczModular_apply]
    have h0 : ∀ᵐ x ∂MeasureTheory.unitIntervalVolume,
        ENNReal.ofReal (Φ |(0 : ℝ →ₘ[MeasureTheory.unitIntervalVolume] ℝ) x|) = 0 := by
      filter_upwards [AEEqFun.coeFn_zero (α := ℝ) (β := ℝ)
        (μ := MeasureTheory.unitIntervalVolume)] with x hx
      simp [hx, hΦ.map_zero]
    rw [lintegral_congr_ae h0, lintegral_zero]
  · intro f g a b ha hb hab
    simp only [aeUnitOrliczModular, unitOrliczModular_apply]
    have hmeas_f : AEMeasurable (fun x ↦ ENNReal.ofReal (Φ |f x|))
        MeasureTheory.unitIntervalVolume :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (aemeasurable_comp_nonneg_of_continuousOn hΦ.continuousOn
          (continuous_abs.comp_aestronglyMeasurable f.aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)).aemeasurable
    have hmeas_g : AEMeasurable (fun x ↦ ENNReal.ofReal (Φ |g x|))
        MeasureTheory.unitIntervalVolume :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (aemeasurable_comp_nonneg_of_continuousOn hΦ.continuousOn
          (continuous_abs.comp_aestronglyMeasurable g.aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)).aemeasurable
    have hpt : ∀ᵐ x ∂MeasureTheory.unitIntervalVolume,
        ENNReal.ofReal (Φ |(a • f + b • g) x|) ≤
          ENNReal.ofReal a * ENNReal.ofReal (Φ |f x|) +
            ENNReal.ofReal b * ENNReal.ofReal (Φ |g x|) := by
      filter_upwards [AEEqFun.coeFn_add (a • f) (b • g),
        AEEqFun.coeFn_smul a f, AEEqFun.coeFn_smul b g] with x hadd hsf hsg
      rw [hadd, Pi.add_apply, hsf, hsg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 : |a * f x + b * g x| ≤ a * |f x| + b * |g x| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      have h2 := hΦ.monotoneOn (abs_nonneg _)
        (add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))) h1
      have h3 := hΦ.convexOn.2 (Set.mem_Ici.mpr (abs_nonneg (f x)))
        (Set.mem_Ici.mpr (abs_nonneg (g x))) ha hb hab
      simp only [smul_eq_mul] at h3
      calc ENNReal.ofReal (Φ |a * f x + b * g x|)
          ≤ ENNReal.ofReal (a * Φ |f x| + b * Φ |g x|) := ENNReal.ofReal_le_ofReal (h2.trans h3)
        _ = ENNReal.ofReal a * ENNReal.ofReal (Φ |f x|) +
              ENNReal.ofReal b * ENNReal.ofReal (Φ |g x|) := by
            rw [ENNReal.ofReal_add (mul_nonneg ha (hΦ.nonneg (abs_nonneg _)))
                (mul_nonneg hb (hΦ.nonneg (abs_nonneg _))),
              ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    calc ∫⁻ x, ENNReal.ofReal (Φ |(a • f + b • g) x|) ∂MeasureTheory.unitIntervalVolume
        ≤ ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (Φ |f x|) +
            ENNReal.ofReal b * ENNReal.ofReal (Φ |g x|)) ∂MeasureTheory.unitIntervalVolume :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂MeasureTheory.unitIntervalVolume) +
            ENNReal.ofReal b *
              (∫⁻ x, ENNReal.ofReal (Φ |g x|) ∂MeasureTheory.unitIntervalVolume) := by
          rw [lintegral_add_left' (hmeas_f.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem luxemburgFunctional_eq_ae {Φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f MeasureTheory.unitIntervalVolume) :
    Convex.luxemburgFunctional (unitOrliczModular Φ) f =
      Convex.luxemburgFunctional (aeUnitOrliczModular Φ) (AEEqFun.mk f hf) := by
  have hcongr : ∀ c : ℝ,
      aeUnitOrliczModular Φ (c⁻¹ • AEEqFun.mk f hf) = unitOrliczModular Φ (c⁻¹ • f) := fun c ↦ by
    simp only [aeUnitOrliczModular, unitOrliczModular_apply]
    refine lintegral_congr_ae ?_
    filter_upwards [AEEqFun.coeFn_smul c⁻¹ (AEEqFun.mk f hf),
      AEEqFun.coeFn_mk f hf] with x hs hmk
    rw [hs, Pi.smul_apply, hmk, Pi.smul_apply]
  simp only [Convex.luxemburgFunctional_apply, hcongr]

/-- Triangle inequality for `luxemburgNormUnit` on bounded measurable functions on `(0, 1)`. -/
theorem luxemburgNormUnit_add_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 1)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |g x| ≤ M) :
    luxemburgNormUnit Φ (fun x ↦ f x + g x) ≤ luxemburgNormUnit Φ f + luxemburgNormUnit Φ g := by
  have hf' : AEStronglyMeasurable f MeasureTheory.unitIntervalVolume := by
    rwa [MeasureTheory.unitIntervalVolume_def]
  have hg' : AEStronglyMeasurable g MeasureTheory.unitIntervalVolume := by
    rwa [MeasureTheory.unitIntervalVolume_def]
  have hfg' : AEStronglyMeasurable (fun x ↦ f x + g x) MeasureTheory.unitIntervalVolume :=
    hf'.add hg'
  have hfin_f : Convex.luxemburgFunctional (unitOrliczModular Φ) f ≠ ⊤ :=
    (luxemburgFunctional_lt_top_of_bdd hΦ hf hf_bdd).ne
  have hfin_g : Convex.luxemburgFunctional (unitOrliczModular Φ) g ≠ ⊤ :=
    (luxemburgFunctional_lt_top_of_bdd hΦ hg hg_bdd).ne
  have hadd_ae : AEEqFun.mk (fun x ↦ f x + g x) hfg' =
      AEEqFun.mk f hf' + AEEqFun.mk g hg' := by
    rw [AEEqFun.mk_add_mk]; rfl
  have hle_enn : Convex.luxemburgFunctional (unitOrliczModular Φ) (fun x ↦ f x + g x) ≤
      Convex.luxemburgFunctional (unitOrliczModular Φ) f +
        Convex.luxemburgFunctional (unitOrliczModular Φ) g := by
    rw [luxemburgFunctional_eq_ae hfg', hadd_ae,
      luxemburgFunctional_eq_ae hf', luxemburgFunctional_eq_ae hg']
    exact (aeUnitOrliczModular_isGroundedConvex hΦ).luxemburgFunctional_add_le _ _
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_g⟩) hle_enn).trans_eq
    (ENNReal.toReal_add hfin_f hfin_g)

/-- Finite-sum triangle inequality for `luxemburgNormUnit` on bounded measurable functions. -/
theorem luxemburgNormUnit_sum_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) (volume.restrict (Set.Ioo 0 1)))
    (hf_bdd : ∀ i ∈ s, ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f i x| ≤ M) :
    luxemburgNormUnit Φ (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, luxemburgNormUnit Φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (luxemburgNormUnit_zero hΦ).le
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x)
        (volume.restrict (Set.Ioo 0 1)) := by
      have hfin : AEStronglyMeasurable (∑ i ∈ s, f i) (volume.restrict (Set.Ioo 0 1)) :=
        Finset.aestronglyMeasurable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine hfin.congr (Eventually.of_forall fun x ↦ ?_)
      simp
    have hsum_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |∑ i ∈ s, f i x| ≤ M := by
      have hex : ∀ i : s, ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f i.1 x| ≤ M :=
        fun i ↦ hf_bdd i.1 (Finset.mem_insert_of_mem i.2)
      choose M hM using hex
      refine ⟨∑ i : s, M i, ?_⟩
      have hall : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), ∀ i : s, |f i.1 x| ≤ M i :=
        ae_all_iff.mpr hM
      filter_upwards [hall] with x hx
      calc |∑ i ∈ s, f i x| ≤ ∑ i ∈ s, |f i x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : s, |f i.1 x| := (Finset.sum_coe_sort s (fun i ↦ |f i x|)).symm
        _ ≤ ∑ i : s, M i := Finset.sum_le_sum fun i _ ↦ hx i
    calc luxemburgNormUnit Φ (fun x ↦ f a x + ∑ i ∈ s, f i x)
        ≤ luxemburgNormUnit Φ (f a) + luxemburgNormUnit Φ (fun x ↦ ∑ i ∈ s, f i x) :=
          luxemburgNormUnit_add_le hΦ (hf a (Finset.mem_insert_self a s)) hsum_meas
            (hf_bdd a (Finset.mem_insert_self a s)) hsum_bdd
      _ ≤ luxemburgNormUnit Φ (f a) + ∑ i ∈ s, luxemburgNormUnit Φ (f i) :=
          add_le_add_right (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hf_bdd i (Finset.mem_insert_of_mem hi))) _

/-- Almost-everywhere monotonicity of `luxemburgNormUnit` on `(0, 1)`. -/
theorem luxemburgNormUnit_mono_ae {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {f g : ℝ → ℝ}
    (_hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 1)))
    (hg_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |g x| ≤ M)
    (hfg : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ |g x|) :
    luxemburgNormUnit Φ f ≤ luxemburgNormUnit Φ g := by
  have hfin_g : Convex.luxemburgFunctional (unitOrliczModular Φ) g ≠ ⊤ :=
    (luxemburgFunctional_lt_top_of_bdd hΦ hg hg_bdd).ne
  refine ENNReal.toReal_mono hfin_g ?_
  rw [Convex.luxemburgFunctional_apply, Convex.luxemburgFunctional_apply]
  refine sInf_le_sInf ?_
  rintro r ⟨c, hc, rfl, hcg⟩
  refine ⟨c, hc, rfl, le_trans ?_ hcg⟩
  rw [unitOrliczModular_inv_smul_eq hc, unitOrliczModular_inv_smul_eq hc]
  refine lintegral_mono_ae (hfg.mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
  exact hΦ.monotoneOn (div_nonneg (abs_nonneg _) hc.le) (div_nonneg (abs_nonneg _) hc.le)
    (div_le_div_of_nonneg_right hx hc.le)

/-- Integral domination `∫_{(0, 1)} Φ(|f|/λ) ≤ ∫_{(0, 1)} Φ(|g|/λ)` for every `λ > 0` implies
`luxemburgNormUnit Φ f ≤ luxemburgNormUnit Φ g`. -/
theorem luxemburgNormUnit_le_of_integral_le {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ)
    {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 1)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |g x| ≤ M)
    (hint_le : ∀ lam : ℝ, 0 < lam →
      ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|f x| / lam) ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, Φ (|g x| / lam)) :
    luxemburgNormUnit Φ f ≤ luxemburgNormUnit Φ g := by
  obtain ⟨Mf, hMf⟩ := hf_bdd
  have hfin_g : Convex.luxemburgFunctional (unitOrliczModular Φ) g ≠ ⊤ :=
    (luxemburgFunctional_lt_top_of_bdd hΦ hg hg_bdd).ne
  refine ENNReal.toReal_mono hfin_g ?_
  rw [Convex.luxemburgFunctional_apply, Convex.luxemburgFunctional_apply]
  refine sInf_le_sInf ?_
  rintro r ⟨lam, hlam, rfl, hmod_g⟩
  obtain ⟨_, hle_g⟩ :=
    integrableOn_and_integral_le_one_of_unitOrliczModular_le_one hΦ hg hlam hmod_g
  have hint_f : IntegrableOn (fun x ↦ Φ (|f x| / lam)) (Set.Ioo 0 1) volume := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
      (C := Φ (max Mf 0 / lam))).mono'
      (aemeasurable_comp_nonneg_of_continuousOn hΦ.continuousOn
        ((continuous_abs.div_const lam).comp_aestronglyMeasurable hf)
        (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) hlam.le)) ?_
    filter_upwards [hMf] with x hx
    rw [Real.norm_of_nonneg (hΦ.nonneg (div_nonneg (abs_nonneg _) hlam.le))]
    exact hΦ.monotoneOn (div_nonneg (abs_nonneg _) hlam.le)
      (div_nonneg (le_max_right Mf 0) hlam.le)
      (div_le_div_of_nonneg_right (hx.trans (le_max_left Mf 0)) hlam.le)
  exact ⟨lam, hlam, rfl,
    unitOrliczModular_le_one_of_integral_le_one hΦ hlam hint_f ((hint_le lam hlam).trans hle_g)⟩

/-- For `p > 1`, `luxemburgNormUnit (fun t ↦ t ^ p) f` recovers the `L^p(0, 1)` norm
`(∫ x in Set.Ioo (0 : ℝ) 1, |f x| ^ p) ^ (1 / p)` for bounded measurable `f` on `(0, 1)`. -/
theorem luxemburgNormUnit_rpow {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)))
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ M) :
    luxemburgNormUnit (fun t ↦ t ^ p) f =
      (∫ x in Set.Ioo (0 : ℝ) 1, |f x| ^ p) ^ (1 / p) := by
  have hΦ := isPaperYoungFunction_rpow hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨M, hM⟩ := hbdd
  have hint_p : IntegrableOn (fun x ↦ |f x| ^ p) (Set.Ioo 0 1) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (max M 0) ^ p)).mono'
      (aemeasurable_comp_nonneg_of_continuousOn hΦ.continuousOn hf.norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _))
      (hM.mono fun _ hx ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx.trans (le_max_left M 0)) hp0.le)
  set I : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, |f x| ^ p
  have hI_nonneg : 0 ≤ I :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hfn : ∀ lam : ℝ, 0 < lam →
      (fun x ↦ (|f x| / lam) ^ p) = fun x ↦ (lam ^ p)⁻¹ * |f x| ^ p := fun lam hlam ↦ by
    ext x; rw [Real.div_rpow (abs_nonneg _) hlam.le, div_eq_mul_inv, mul_comm]
  have hint_div : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun x ↦ (|f x| / lam) ^ p) (Set.Ioo 0 1) volume := fun lam hlam ↦ by
    rw [hfn lam hlam]; exact hint_p.const_mul _
  have hval : ∀ lam : ℝ, 0 < lam →
      ∫ x in Set.Ioo (0 : ℝ) 1, (|f x| / lam) ^ p = (lam ^ p)⁻¹ * I := fun lam hlam ↦ by
    rw [hfn lam hlam, integral_const_mul]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set lam : ℝ := I ^ (1 / p) + ε
    have hlam_pos : 0 < lam := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hI_nonneg _) hε
    have hle_lam : I ^ (1 / p) ≤ lam := le_add_of_nonneg_right hε.le
    refine luxemburgNormUnit_le_of_integral_le_one hΦ hlam_pos (hint_div lam hlam_pos) ?_
    rw [hval lam hlam_pos, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hlam_pos p), mul_one]
    calc I = I ^ ((1 / p) * p) := by rw [one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ = (I ^ (1 / p)) ^ p := Real.rpow_mul hI_nonneg (1 / p) p
      _ ≤ lam ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hI_nonneg _) hle_lam hp0.le
  · by_contra hlt; push Not at hlt
    obtain ⟨lam, hlam_pos, hlam_lt, _, hle⟩ :=
      exists_lt_integral_le_one_of_luxemburgNormUnit_lt hΦ hf ⟨M, hM⟩ hlt
    rw [hval lam hlam_pos, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hlam_pos p), mul_one] at hle
    have hge : I ^ (1 / p) ≤ lam := by
      calc I ^ (1 / p) ≤ (lam ^ p) ^ (1 / p) := Real.rpow_le_rpow hI_nonneg hle (by positivity)
        _ = lam ^ (p * (1 / p)) := (Real.rpow_mul hlam_pos.le p (1 / p)).symm
        _ = lam := by rw [mul_one_div_cancel hp0.ne', Real.rpow_one]
    linarith

end PaperYoungFunctions

end Papers.arxiv_2212_05431
