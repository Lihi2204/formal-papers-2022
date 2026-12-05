module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su-Chan Park, Joachim Krug, Léo Touzo,
   Peter Mörters, "Branching with selection and mutation I: Mutant fitness of Fr\'echet type",
   arXiv:2212.02631, https://arxiv.org/abs/2212.02631, DOI:
   https://doi.org/10.1007/s10955-023-03125-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02631.Couplings
public import Papers.arxiv_2212_02631.Periodicity

import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Shifted Tagged `MMM` Chain, Thresholds, and One-Step / Non-Mutant Envelopes

Formalizes the deterministic multiplier sequence `theta`, the shifted upper-bound parameters and
thresholds (`upDeltaZero`, `upNHat`, `upDelta`, `upChi`, `upKappa`, `upGamma`, `upThreshold`),
the fitness interval classifier `upClassOf`, the tagged shifted `MMM` Markov chain
(`TaggedMmmState`, `tildeInit`, `taggedMmmKernel`, `taggedMmmLaw`, `mmmUntag`), the exact
one-step Poisson mutant law (`hasLaw_classCount_taggedMmmKernel`), and the non-mutated offspring
envelope (`taggedMmm_nonmut_bound`) from `arXiv:2212.02631` under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_02631

open TauCeti.Probability (markovChainLaw markovChainLaw_map_eval_zero)

/-! ### 1. Deterministic Sequence `theta` (`Eq:theta`) -/

section ThetaSequence

/-- Upper-bound generation multiplier `θ_t`: equals `T` for `t ≤ T` and `2 ^ (t - T - 1) * (2 T +
nHat)` for `t > T`. -/
def theta (T nHat t : ℕ) : ℕ :=
  if t ≤ T then T else 2 ^ (t - T - 1) * (2 * T + nHat)

/-- Definitional unfolding of `theta`. -/
theorem theta_def :
    theta = fun T nHat t : ℕ ↦ if t ≤ T then T else 2 ^ (t - T - 1) * (2 * T + nHat) := by
  rfl

/-- Pointwise evaluation of `theta`. -/
@[simp, grind =] theorem theta_apply (T nHat t : ℕ) :
    theta T nHat t = if t ≤ T then T else 2 ^ (t - T - 1) * (2 * T + nHat) := by
  rfl

/-- `theta T nHat t = T` whenever `t ≤ T`. -/
theorem theta_of_le {T nHat t : ℕ} (ht : t ≤ T) : theta T nHat t = T := by
  rw [theta_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Explicit closed form of `theta T nHat t` for `T < t`. -/
theorem theta_of_gt {T nHat t : ℕ} (ht : T < t) :
    theta T nHat t = 2 ^ (t - T - 1) * (2 * T + nHat) := by
  rw [theta_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

/-- `1 ≤ theta T nHat t` whenever `1 ≤ T`. -/
theorem theta_pos {T nHat : ℕ} (hT : 1 ≤ T) (t : ℕ) : 1 ≤ theta T nHat t := by
  rw [theta_apply]; split_ifs with h
  · exact hT
  · exact Nat.mul_pos (pow_pos (by decide) _) (by omega)

/-- Exponential upper bound `theta T nHat (T + k) ≤ 2 ^ k * (2 * T + nHat)` for all `k`. -/
theorem theta_le_pow_mul (T nHat k : ℕ) : theta T nHat (T + k) ≤ 2 ^ k * (2 * T + nHat) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [add_zero, theta_of_le le_rfl, pow_zero, one_mul]; omega
  · rw [theta_of_gt (by omega)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Cumulative recursion for `theta` (`Eq:theta`): for `1 ≤ T` and `T < t`,
`theta T nHat t = nHat + ∑ m ∈ Finset.Icc (T - 1) (t - 1), theta T nHat m`. -/
theorem theta_rec {T nHat t : ℕ} (hT : 1 ≤ T) (ht : T < t) :
    theta T nHat t = nHat + ∑ m ∈ Finset.Icc (T - 1) (t - 1), theta T nHat m := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [theta_of_gt (Nat.lt_succ_self T), show T + 1 - T - 1 = 0 by omega, pow_zero, one_mul,
      show T + 1 - 1 = (T - 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : T - 1 ≤ (T - 1) + 1)]
    have hself : Finset.Icc (T - 1) (T - 1) = {T - 1} := Finset.Icc_self (T - 1)
    rw [hself, Finset.sum_singleton, theta_of_le (Nat.sub_le T 1),
      show T - 1 + 1 = T by omega, theta_of_le le_rfl]
    omega
  | succ k hk ih =>
    have hpow : k + 1 - T - 1 = (k - T - 1) + 1 := by omega
    have hstep : theta T nHat (k + 1) = 2 * theta T nHat k := by
      rw [theta_of_gt (by omega), theta_of_gt hk, hpow, pow_succ', mul_assoc]
    rw [show k + 1 - 1 = (k - 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : T - 1 ≤ (k - 1) + 1),
      show k - 1 + 1 = k by omega]
    omega

end ThetaSequence

/-! ### 2. Shifted Process Parameters and Thresholds -/

section UpperParameters

/-- Effective exponent `α' = α / (1 + 3 * ε)` used in the upper-bound discretization. -/
def upAlpha' (α ε : ℝ) : ℝ := α / (1 + 3 * ε)

/-- Definitional unfolding of `upAlpha'`. -/
theorem upAlpha'_def : upAlpha' = fun α ε : ℝ ↦ α / (1 + 3 * ε) := by rfl

/-- Pointwise evaluation of `upAlpha'`. -/
@[simp, grind =] theorem upAlpha'_apply (α ε : ℝ) : upAlpha' α ε = α / (1 + 3 * ε) := by rfl

/-- `0 < upAlpha' α ε` for `0 < α` and `0 < ε`. -/
theorem upAlpha'_pos {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) : 0 < upAlpha' α ε :=
  div_pos hα (by linarith)

/-- `upAlpha' α ε < α` for `0 < α` and `0 < ε`. -/
theorem upAlpha'_lt {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) : upAlpha' α ε < α :=
  (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

/-- Step size ceiling `Δ₀ = ε / (nu α' * (1 + 3 * ε))`. -/
def upDeltaZero (α ε : ℝ) : ℝ := ε / (nu (upAlpha' α ε) * (1 + 3 * ε))

/-- Definitional unfolding of `upDeltaZero`. -/
theorem upDeltaZero_def :
    upDeltaZero = fun α ε : ℝ ↦ ε / (nu (upAlpha' α ε) * (1 + 3 * ε)) := by rfl

/-- Pointwise evaluation of `upDeltaZero`. -/
@[simp, grind =] theorem upDeltaZero_apply (α ε : ℝ) :
    upDeltaZero α ε = ε / (nu (upAlpha' α ε) * (1 + 3 * ε)) := by rfl

/-- `0 < upDeltaZero α ε` for `0 < α` and `0 < ε`. -/
theorem upDeltaZero_pos {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) : 0 < upDeltaZero α ε :=
  div_pos hε (mul_pos (nu_pos (upAlpha'_pos hα hε)) (by linarith))

/-- Number of subintervals `nHat = max 1 ⌈T(α') / Δ₀⌉`. -/
def upNHat (α ε : ℝ) : ℕ :=
  max 1 (Nat.ceil ((timeLag (upAlpha' α ε) : ℝ) / upDeltaZero α ε))

/-- Definitional unfolding of `upNHat`. -/
theorem upNHat_def : upNHat = fun α ε : ℝ ↦
    max 1 (Nat.ceil ((timeLag (upAlpha' α ε) : ℝ) / upDeltaZero α ε)) := by rfl

/-- Pointwise evaluation of `upNHat`. -/
@[simp, grind =] theorem upNHat_apply (α ε : ℝ) :
    upNHat α ε = max 1 (Nat.ceil ((timeLag (upAlpha' α ε) : ℝ) / upDeltaZero α ε)) := by rfl

/-- `1 ≤ upNHat α ε` always holds. -/
theorem one_le_upNHat (α ε : ℝ) : 1 ≤ upNHat α ε := le_max_left _ _

/-- Discretized fitness mesh width `Δ = T(α') / nHat`. -/
def upDelta (α ε : ℝ) : ℝ := (timeLag (upAlpha' α ε) : ℝ) / (upNHat α ε : ℝ)

/-- Definitional unfolding of `upDelta`. -/
theorem upDelta_def :
    upDelta = fun α ε : ℝ ↦ (timeLag (upAlpha' α ε) : ℝ) / (upNHat α ε : ℝ) := by rfl

/-- Pointwise evaluation of `upDelta`. -/
@[simp, grind =] theorem upDelta_apply (α ε : ℝ) :
    upDelta α ε = (timeLag (upAlpha' α ε) : ℝ) / (upNHat α ε : ℝ) := by rfl

/-- `0 < upDelta α ε` always holds. -/
theorem upDelta_pos (α ε : ℝ) : 0 < upDelta α ε :=
  div_pos (Nat.cast_pos.mpr (timeLag_pos _)) (Nat.cast_pos.mpr (one_le_upNHat α ε))

/-- `upDelta α ε ≤ upDeltaZero α ε` for `0 < α` and `0 < ε`. -/
theorem upDelta_le_upDeltaZero {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    upDelta α ε ≤ upDeltaZero α ε := by
  have hΔ₀ := upDeltaZero_pos hα hε
  have hn : (0 : ℝ) < upNHat α ε := Nat.cast_pos.mpr (one_le_upNHat α ε)
  have hceil : (timeLag (upAlpha' α ε) : ℝ) / upDeltaZero α ε ≤ (upNHat α ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [upDelta_apply, div_le_iff₀ hn]
  exact (div_le_iff₀ hΔ₀).mp hceil |>.trans (by rw [mul_comm])

/-- Exact mesh identity `(upNHat α ε : ℝ) * upDelta α ε = timeLag (upAlpha' α ε)`. -/
theorem upNHat_mul_upDelta (α ε : ℝ) :
    (upNHat α ε : ℝ) * upDelta α ε = (timeLag (upAlpha' α ε) : ℝ) := by
  have hn : (upNHat α ε : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_upNHat α ε)).ne'
  rw [upDelta_apply, mul_div_cancel₀ _ hn]

/-- Lookback parameter bound `nu α' * upDelta + (1 + 2 * ε) / (1 + 3 * ε) ≤ 1`. -/
theorem nu_mul_upDelta_add_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    nu (upAlpha' α ε) * upDelta α ε + (1 + 2 * ε) / (1 + 3 * ε) ≤ 1 := by
  have hα' := upAlpha'_pos hα hε
  have hnu := nu_pos hα'
  have h13 : (0 : ℝ) < 1 + 3 * ε := by linarith
  have hΔ := mul_le_mul_of_nonneg_left (upDelta_le_upDeltaZero hα hε) hnu.le
  have heq : nu (upAlpha' α ε) * upDeltaZero α ε + (1 + 2 * ε) / (1 + 3 * ε) = 1 := by
    rw [upDeltaZero_apply]; field_simp [hnu.ne', h13.ne']; ring
  linarith

/-- Exponential growth exponent `χ'_t = exp (nu α' * t)`. -/
def upChi (α' : ℝ) (t : ℕ) : ℝ := Real.exp (nu α' * (t : ℝ))

/-- Definitional unfolding of `upChi`. -/
theorem upChi_def : upChi = fun (α' : ℝ) (t : ℕ) ↦ Real.exp (nu α' * (t : ℝ)) := by rfl

/-- Pointwise evaluation of `upChi`. -/
@[simp, grind =] theorem upChi_apply (α' : ℝ) (t : ℕ) :
    upChi α' t = Real.exp (nu α' * (t : ℝ)) := by rfl

/-- Discretized threshold exponent `κ_{n, t} = exp (nu α' * (t - T(α') + n * Δ))`. -/
def upKappa (α' Δ : ℝ) (n t : ℕ) : ℝ :=
  Real.exp (nu α' * ((t : ℝ) - (timeLag α' : ℝ) + (n : ℝ) * Δ))

/-- Definitional unfolding of `upKappa`. -/
theorem upKappa_def : upKappa = fun (α' Δ : ℝ) (n t : ℕ) ↦
    Real.exp (nu α' * ((t : ℝ) - (timeLag α' : ℝ) + (n : ℝ) * Δ)) := by rfl

/-- Pointwise evaluation of `upKappa`. -/
@[simp, grind =] theorem upKappa_apply (α' Δ : ℝ) (n t : ℕ) :
    upKappa α' Δ n t = Real.exp (nu α' * ((t : ℝ) - (timeLag α' : ℝ) + (n : ℝ) * Δ)) := by rfl

/-- At `n = upNHat α ε`, `upKappa` equals `upChi`. -/
theorem upKappa_upNHat (α ε : ℝ) (t : ℕ) :
    upKappa (upAlpha' α ε) (upDelta α ε) (upNHat α ε) t = upChi (upAlpha' α ε) t := by
  rw [upKappa_apply, upChi_apply, upNHat_mul_upDelta]; ring_nf

/-- At `n = 0`, `upKappa α' Δ 0 t = Real.exp (nu α' * (t - timeLag α'))`. -/
theorem upKappa_zero (α' Δ : ℝ) (t : ℕ) :
    upKappa α' Δ 0 t = Real.exp (nu α' * ((t : ℝ) - (timeLag α' : ℝ))) := by
  rw [upKappa_apply]; simp

/-- Lower bound `Real.exp (nu α' * (t - timeLag α')) ≤ upKappa α' Δ n t` when `0 < α'`,
`0 ≤ Δ`. -/
theorem exp_nu_sub_le_upKappa {α' Δ : ℝ} (hα' : 0 < α') (hΔ : 0 ≤ Δ) (n t : ℕ) :
    Real.exp (nu α' * ((t : ℝ) - (timeLag α' : ℝ))) ≤ upKappa α' Δ n t := by
  rw [upKappa_apply]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hΔ)) (nu_pos hα').le)

/-- `1 ≤ upKappa α' Δ n t` whenever `0 < α'`, `0 ≤ Δ`, and `timeLag α' ≤ t`. -/
theorem one_le_upKappa {α' Δ : ℝ} (hα' : 0 < α') (hΔ : 0 ≤ Δ) (n : ℕ) {t : ℕ}
    (ht : timeLag α' ≤ t) : 1 ≤ upKappa α' Δ n t := by
  have h1 : 1 ≤ Real.exp (nu α' * ((t : ℝ) - (timeLag α' : ℝ))) := Real.one_le_exp
    (mul_nonneg (nu_pos hα').le (sub_nonneg.mpr (Nat.cast_le.mpr ht)))
  exact h1.trans (exp_nu_sub_le_upKappa hα' hΔ n t)

/-- `1 ≤ upChi α' t` for `0 < α'`. -/
theorem one_le_upChi {α' : ℝ} (hα' : 0 < α') (t : ℕ) : 1 ≤ upChi α' t := by
  rw [upChi_apply]; exact Real.one_le_exp (mul_nonneg (nu_pos hα').le (Nat.cast_nonneg t))

/-- Initial-condition fitness scale `Γ_{n, t} = f ^ (κ_{n, t} / α)`. -/
def upGamma (α α' Δ f : ℝ) (n t : ℕ) : ℝ := f ^ (upKappa α' Δ n t / α)

/-- Definitional unfolding of `upGamma`. -/
theorem upGamma_def : upGamma = fun α α' Δ f n t ↦ f ^ (upKappa α' Δ n t / α) := by rfl

/-- Pointwise evaluation of `upGamma`. -/
@[simp, grind =] theorem upGamma_apply (α α' Δ f : ℝ) (n t : ℕ) :
    upGamma α α' Δ f n t = f ^ (upKappa α' Δ n t / α) := by rfl

/-- Upper-bound mutant classification threshold `h_{n, t} = f ^ ((1 + ε) * κ_{n, t} / α)`. -/
def upThreshold (α α' ε Δ f : ℝ) (n t : ℕ) : ℝ := f ^ ((1 + ε) * upKappa α' Δ n t / α)

/-- Definitional unfolding of `upThreshold`. -/
theorem upThreshold_def :
    upThreshold = fun α α' ε Δ f n t ↦ f ^ ((1 + ε) * upKappa α' Δ n t / α) := by rfl

/-- Pointwise evaluation of `upThreshold`. -/
@[simp, grind =] theorem upThreshold_apply (α α' ε Δ f : ℝ) (n t : ℕ) :
    upThreshold α α' ε Δ f n t = f ^ ((1 + ε) * upKappa α' Δ n t / α) := by rfl

/-- `0 ≤ upGamma α α' Δ f n t` for `0 ≤ f`. -/
theorem upGamma_nonneg {f : ℝ} (hf : 0 ≤ f) (α α' Δ : ℝ) (n t : ℕ) :
    0 ≤ upGamma α α' Δ f n t := by
  rw [upGamma_apply]; exact Real.rpow_nonneg hf _

/-- `1 ≤ upGamma α α' Δ f n t` for `1 ≤ f` and `0 < α`. -/
theorem one_le_upGamma {f : ℝ} (hf : 1 ≤ f) {α : ℝ} (hα : 0 < α) (α' Δ : ℝ) (n t : ℕ) :
    1 ≤ upGamma α α' Δ f n t := by
  rw [upGamma_apply]
  exact Real.one_le_rpow hf (div_nonneg (Real.exp_pos _).le hα.le)

/-- `0 ≤ upThreshold α α' ε Δ f n t` for `0 ≤ f`. -/
theorem upThreshold_nonneg {f : ℝ} (hf : 0 ≤ f) (α α' ε Δ : ℝ) (n t : ℕ) :
    0 ≤ upThreshold α α' ε Δ f n t := by
  rw [upThreshold_apply]; exact Real.rpow_nonneg hf _

/-- `1 ≤ upThreshold α α' ε Δ f n t` for `1 ≤ f`, `0 < α`, `0 ≤ ε`. -/
theorem one_le_upThreshold {f : ℝ} (hf : 1 ≤ f) {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (α' Δ : ℝ) (n t : ℕ) : 1 ≤ upThreshold α α' ε Δ f n t := by
  rw [upThreshold_apply]
  exact Real.one_le_rpow hf (div_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hα.le)

/-- `upKappa α' Δ · t` is strictly increasing in `n` when `0 < α'` and `0 < Δ`. -/
theorem strictMono_upKappa {α' Δ : ℝ} (hα' : 0 < α') (hΔ : 0 < Δ) (t : ℕ) :
    StrictMono (fun n ↦ upKappa α' Δ n t) := by
  intro n₁ n₂ hlt; dsimp only
  rw [upKappa_apply, upKappa_apply]
  have hnu := nu_pos hα'
  exact Real.exp_lt_exp.mpr (by gcongr)

/-- `upThreshold α α' ε Δ f · t` is strictly increasing in `n` for `1 < f`. -/
theorem strictMono_upThreshold {α α' ε Δ f : ℝ} (hα : 0 < α) (hα' : 0 < α') (hε : 0 < ε)
    (hΔ : 0 < Δ) (hf : 1 < f) (t : ℕ) :
    StrictMono (fun n ↦ upThreshold α α' ε Δ f n t) := by
  intro n₁ n₂ hlt; dsimp only
  rw [upThreshold_apply, upThreshold_apply]
  exact Real.rpow_lt_rpow_of_exponent_lt hf (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (strictMono_upKappa hα' hΔ t hlt) (by linarith)) hα)

/-- `upThreshold α α' ε Δ f n ·` is monotone in `t` for `1 ≤ f`. -/
theorem monotone_upThreshold_time {α α' ε Δ f : ℝ} (hα : 0 < α) (hα' : 0 < α') (hε : 0 ≤ ε)
    (hf : 1 ≤ f) (n : ℕ) : Monotone (fun t ↦ upThreshold α α' ε Δ f n t) := by
  intro t₁ t₂ hle; dsimp only
  rw [upThreshold_apply, upThreshold_apply, upKappa_apply, upKappa_apply]
  refine Real.rpow_le_rpow_of_exponent_le hf (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
      (nu_pos hα').le)) (by linarith)) hα.le)
  linarith [show (t₁ : ℝ) ≤ (t₂ : ℝ) from Nat.cast_le.mpr hle]

/-- Global monotonicity lower bound `upThreshold α α' ε Δ f 0 T ≤ upThreshold α α' ε Δ f n t`
for all `n` and `T ≤ t`. -/
theorem upThreshold_zero_le {α α' ε Δ f : ℝ} (hα : 0 < α) (hα' : 0 < α') (hε : 0 ≤ ε)
    (hΔ : 0 ≤ Δ) (hf : 1 ≤ f) (n : ℕ) {T t : ℕ} (ht : T ≤ t) :
    upThreshold α α' ε Δ f 0 T ≤ upThreshold α α' ε Δ f n t := by
  refine (monotone_upThreshold_time hα hα' hε hf 0 ht).trans ?_
  dsimp only; rw [upThreshold_apply, upThreshold_apply, upKappa_apply, upKappa_apply]
  refine Real.rpow_le_rpow_of_exponent_le hf (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
      (nu_pos hα').le)) (by linarith)) hα.le)
  simp [mul_nonneg (Nat.cast_nonneg n) hΔ]

end UpperParameters

/-! ### 3. Fitness Class Classifier `upClassOf` -/

section Classifier

/-- Index `n ∈ {0, ..., upNHat α ε + 1}` of the fitness threshold interval containing `x` at
generation `t`. -/
def upClassOf (α α' ε Δ f : ℝ) (t : ℕ) (x : ℝ) : ℕ :=
  match (List.range (upNHat α ε + 1)).find?
      (fun n ↦ decide (x ≤ upThreshold α α' ε Δ f n t)) with
  | some n => n
  | none => upNHat α ε + 1

/-- Definitional unfolding of `upClassOf`. -/
theorem upClassOf_def : upClassOf = fun α α' ε Δ f t x ↦
    match (List.range (upNHat α ε + 1)).find?
        (fun n ↦ decide (x ≤ upThreshold α α' ε Δ f n t)) with
    | some n => n | none => upNHat α ε + 1 := by rfl

/-- Pointwise evaluation of `upClassOf`. -/
@[simp, grind =] theorem upClassOf_apply (α α' ε Δ f : ℝ) (t : ℕ) (x : ℝ) :
    upClassOf α α' ε Δ f t x =
      match (List.range (upNHat α ε + 1)).find?
          (fun n ↦ decide (x ≤ upThreshold α α' ε Δ f n t)) with
      | some n => n | none => upNHat α ε + 1 := by rfl

private lemma measurable_list_find_nat (h : ℕ → ℝ) (d : ℕ) : ∀ l : List ℕ,
    Measurable fun x : ℝ ↦ match l.find? (fun n ↦ decide (x ≤ h n)) with
      | some n => n | none => d
  | [] => measurable_const
  | n :: l => by
    have heq : (fun x : ℝ ↦ match (n :: l).find? (fun k ↦ decide (x ≤ h k)) with
        | some k => k | none => d) = fun x : ℝ ↦ if x ≤ h n then n else
        match l.find? (fun k ↦ decide (x ≤ h k)) with | some k => k | none => d := by
      funext x; dsimp [List.find?_cons]; by_cases hx : x ≤ h n <;> simp [hx]
    exact heq ▸ Measurable.ite measurableSet_Iic measurable_const (measurable_list_find_nat h d l)

/-- `upClassOf α α' ε Δ f t` is measurable. -/
@[fun_prop] theorem measurable_upClassOf (α α' ε Δ f : ℝ) (t : ℕ) :
    Measurable (upClassOf α α' ε Δ f t) :=
  measurable_list_find_nat (fun n ↦ upThreshold α α' ε Δ f n t) _ _

private lemma find?_range_eq_some_iff (p : ℕ → Bool) :
    ∀ N k : ℕ, (List.range N).find? p = some k ↔ k < N ∧ p k = true ∧ ∀ j < k, p j = false
  | 0, k => by simp
  | N + 1, k => by
    rw [List.range_succ, List.find?_append]
    cases hf : (List.range N).find? p with
    | some m =>
      obtain ⟨hm1, hm2, hm3⟩ := (find?_range_eq_some_iff p N m).mp hf
      simp only [Option.some_or, Option.some.injEq]
      exact ⟨fun h ↦ h ▸ ⟨by omega, hm2, hm3⟩, fun ⟨_, hk2, hk3⟩ ↦
        by_contra fun hne ↦ by
          rcases lt_or_gt_of_ne hne with h | h
          · exact Bool.false_ne_true ((hk3 m h).symm.trans hm2)
          · exact Bool.false_ne_true ((hm3 k h).symm.trans hk2)⟩
    | none =>
      have hnone : ∀ j < N, p j = false := fun j hj ↦ by
        simpa using List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
      by_cases hp : p N = true
      · rw [Option.none_or, List.find?_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
        refine ⟨fun h ↦ Option.some.inj h ▸ ⟨Nat.lt_succ_self N, hp, hnone⟩,
          fun ⟨hkN, hk2, hk3⟩ ↦ ?_⟩
        have hkn : N = k := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact Bool.false_ne_true ((hk3 N h).symm.trans hp)
          · exact Bool.false_ne_true ((hnone k h).symm.trans hk2)
        rw [hkn]
      · rw [Option.none_or, List.find?_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
        refine ⟨(fun h ↦ by cases h), fun ⟨hkN, hk2, _⟩ ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkN with h | rfl
        · exact absurd hk2 (by simp [hnone k h])
        · exact absurd hk2 hp

private lemma find?_range_eq_none_iff (p : ℕ → Bool) (N : ℕ) :
    (List.range N).find? p = none ↔ ∀ j < N, p j = false := by
  rw [List.find?_eq_none]; simp [List.mem_range]

/-- `upClassOf α α' ε Δ f t x` always lies in `{0, ..., upNHat α ε + 1}`. -/
theorem upClassOf_le (α α' ε Δ f : ℝ) (t : ℕ) (x : ℝ) :
    upClassOf α α' ε Δ f t x ≤ upNHat α ε + 1 := by
  rw [upClassOf_apply]
  cases hf : (List.range (upNHat α ε + 1)).find?
      (fun n ↦ decide (x ≤ upThreshold α α' ε Δ f n t)) with
  | none => exact le_rfl
  | some n => exact ((find?_range_eq_some_iff _ _ _).mp hf).1.le

/-- Whenever `upClassOf ... x = n ≤ upNHat α ε`, we have `x ≤ upThreshold ... n t`. -/
theorem le_upThreshold_of_upClassOf_eq {α α' ε Δ f : ℝ} {t n : ℕ} {x : ℝ}
    (h : upClassOf α α' ε Δ f t x = n) (hn : n ≤ upNHat α ε) :
    x ≤ upThreshold α α' ε Δ f n t := by
  rw [upClassOf_apply] at h
  split at h
  · rename_i k hf; subst h
    simpa only [decide_eq_true_eq] using ((find?_range_eq_some_iff _ _ _).mp hf).2.1
  · rw [← h] at hn; exact absurd hn (Nat.not_succ_le_self _)

/-- Characterization of `upClassOf ... x = 0`. -/
theorem upClassOf_eq_zero_iff (α α' ε Δ f : ℝ) (t : ℕ) (x : ℝ) :
    upClassOf α α' ε Δ f t x = 0 ↔ x ≤ upThreshold α α' ε Δ f 0 t := by
  rw [upClassOf_apply]
  cases hf : (List.range (upNHat α ε + 1)).find?
      (fun n ↦ decide (x ≤ upThreshold α α' ε Δ f n t)) with
  | none =>
    have h0 := (find?_range_eq_none_iff _ _).mp hf 0 (Nat.zero_lt_succ _)
    simp only [decide_eq_false_iff_not] at h0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff]
    exact h0
  | some k =>
    obtain ⟨_, hk2, hk3⟩ := (find?_range_eq_some_iff _ _ _).mp hf
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hk2 hk3
    constructor
    · rintro rfl; exact hk2
    · intro hx; by_contra hne
      exact hk3 0 (Nat.pos_of_ne_zero hne) hx

/-- Characterization of `upClassOf ... x = n` for `1 ≤ n ≤ upNHat α ε` when `upThreshold` is
strictly monotone in `n`. -/
theorem upClassOf_eq_of_mem_Icc {α α' ε Δ f : ℝ} {t n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ upNHat α ε) (hmono : StrictMono (fun k ↦ upThreshold α α' ε Δ f k t)) (x : ℝ) :
    upClassOf α α' ε Δ f t x = n ↔
      upThreshold α α' ε Δ f (n - 1) t < x ∧ x ≤ upThreshold α α' ε Δ f n t := by
  rw [upClassOf_apply]
  cases hf : (List.range (upNHat α ε + 1)).find?
      (fun k ↦ decide (x ≤ upThreshold α α' ε Δ f k t)) with
  | none =>
    have hn := (find?_range_eq_none_iff _ _).mp hf n (by omega)
    simp only [decide_eq_false_iff_not] at hn
    simp only [show upNHat α ε + 1 ≠ n by omega, false_iff, not_and]
    exact fun _ ↦ hn
  | some k =>
    obtain ⟨_, hk2, hk3⟩ := (find?_range_eq_some_iff _ _ _).mp hf
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hk2 hk3
    dsimp only
    constructor
    · intro hkn; rw [hkn] at hk2 hk3; exact ⟨not_le.mp (hk3 (n - 1) (by omega)), hk2⟩
    · rintro ⟨hgt, hle⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd (hk2.trans (hmono.monotone (by omega : k ≤ n - 1))) (not_le.mpr hgt)
      · exact hk3 n h hle

/-- Characterization of `upClassOf ... x = upNHat α ε + 1` when `upThreshold` is monotone in `n`.
-/
theorem upClassOf_eq_succ_iff {α α' ε Δ f : ℝ} {t : ℕ}
    (hmono : Monotone (fun k ↦ upThreshold α α' ε Δ f k t)) (x : ℝ) :
    upClassOf α α' ε Δ f t x = upNHat α ε + 1 ↔ upThreshold α α' ε Δ f (upNHat α ε) t < x := by
  rw [upClassOf_apply]
  cases hf : (List.range (upNHat α ε + 1)).find?
      (fun k ↦ decide (x ≤ upThreshold α α' ε Δ f k t)) with
  | none =>
    have hn := (find?_range_eq_none_iff _ _).mp hf (upNHat α ε) (Nat.lt_succ_self _)
    simp only [decide_eq_false_iff_not] at hn
    exact ⟨fun _ ↦ not_le.mp hn, fun _ ↦ rfl⟩
  | some k =>
    obtain ⟨hk1, hk2, _⟩ := (find?_range_eq_some_iff _ _ _).mp hf
    simp only [decide_eq_true_eq] at hk2
    dsimp only
    constructor
    · intro h; exfalso; omega
    · intro hgt; exfalso; exact absurd (hk2.trans (hmono (by omega : k ≤ upNHat α ε)))
        (not_le.mpr hgt)

end Classifier

/-! ### 4. Tagged Shifted `MMM` Markov Chain and `MMM` Projection -/

section TaggedMmmChain

/-- Tagged population state for the upper bound: each individual records
`(fitness, classIdx, birthGenTag)`, where `birthGenTag = k + 1` represents generation `k` (`0` is
the out-of-range sentinel). -/
abbrev TaggedMmmState := List (ℝ × ℕ × ℕ)

/-- Initial multi-class state `tildeInit α ε f` at step `0` (representing generation `T - 1`). -/
def tildeInit (α ε f : ℝ) : TaggedMmmState :=
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  (List.finRange T).flatMap fun m ↦
    List.replicate (Nat.floor (upGamma α α' Δ f nHat m.1 ^ (T - m.1 - 1)))
      (upGamma α α' Δ f nHat m.1, m.1, 1)

/-- Definitional unfolding of `tildeInit`. -/
theorem tildeInit_def : tildeInit = fun α ε f ↦
    let α' := upAlpha' α ε
    let T := timeLag α'
    let nHat := upNHat α ε
    let Δ := upDelta α ε
    (List.finRange T).flatMap fun m ↦
      List.replicate (Nat.floor (upGamma α α' Δ f nHat m.1 ^ (T - m.1 - 1)))
        (upGamma α α' Δ f nHat m.1, m.1, 1) := by rfl

/-- Pointwise evaluation of `tildeInit`. -/
@[simp, grind =] theorem tildeInit_apply (α ε f : ℝ) : tildeInit α ε f =
    let α' := upAlpha' α ε
    let T := timeLag α'
    let nHat := upNHat α ε
    let Δ := upDelta α ε
    (List.finRange T).flatMap fun m ↦
      List.replicate (Nat.floor (upGamma α α' Δ f nHat m.1 ^ (T - m.1 - 1)))
        (upGamma α α' Δ f nHat m.1, m.1, 1) := by rfl

/-- For any `α`, `ε`, `f`, `tildeInit α ε f` contains `(upGamma ... (T - 1), T - 1, 1)` (the
`T - 1` class has count `⌊x ^ 0⌋ = 1`). -/
theorem mem_tildeInit_last (α ε f : ℝ) :
    (upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) (timeLag (upAlpha' α ε) - 1),
      timeLag (upAlpha' α ε) - 1, 1) ∈ tildeInit α ε f := by
  let T := timeLag (upAlpha' α ε)
  have hT : 1 ≤ T := one_le_timeLag (upAlpha' α ε)
  let m₀ : Fin T := ⟨T - 1, by omega⟩
  rw [tildeInit_apply, List.mem_flatMap]
  refine ⟨m₀, List.mem_finRange m₀, List.mem_replicate.mpr ⟨?_, rfl⟩⟩
  rw [show T - m₀.1 - 1 = 0 by dsimp [m₀]; omega, pow_zero, Nat.floor_one]
  exact Nat.one_ne_zero

/-- Projection from tagged shifted `MMM` states at step `k` to `PopState`. -/
def mmmUntag (k : ℕ) (s : TaggedMmmState) : PopState :=
  s.map (fun u ↦ (u.1, 1 < u.2.2 && decide (u.2.2 == k + 1)))

/-- Definitional unfolding of `mmmUntag`. -/
theorem mmmUntag_def :
    mmmUntag = fun k s ↦ s.map (fun u ↦ (u.1, 1 < u.2.2 && decide (u.2.2 == k + 1))) := by rfl

/-- Pointwise evaluation of `mmmUntag`. -/
@[simp, grind =] theorem mmmUntag_apply (k : ℕ) (s : TaggedMmmState) :
    mmmUntag k s = s.map (fun u ↦ (u.1, 1 < u.2.2 && decide (u.2.2 == k + 1))) := by rfl

/-- Measurability of `mmmUntag k`. -/
@[fun_prop] theorem measurable_mmmUntag (k : ℕ) : Measurable (mmmUntag k) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
  have heq : (fun g : Fin n → ℝ × ℕ × ℕ ↦ mmmUntag k (List.ofFn g)) =
      fun g ↦ List.ofFn fun i : Fin n ↦ ((g i).1, 1 < (g i).2.2 && decide ((g i).2.2 == k + 1)) :=
    funext fun g ↦ by simp only [mmmUntag_apply, List.map_ofFn]; rfl
  rw [heq]
  refine TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hm1 : Measurable fun g : Fin n → ℝ × ℕ × ℕ ↦ (g i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  have hm2 : Measurable fun g : Fin n → ℝ × ℕ × ℕ ↦
      1 < (g i).2.2 && decide ((g i).2.2 == k + 1) :=
    (Measurable.of_discrete (f := fun t : ℕ ↦ 1 < t && decide (t == k + 1))).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))
  exact hm1.prodMk hm2

/-- `mmmUntag k` preserves list length. -/
theorem mmmUntag_length (k : ℕ) (s : TaggedMmmState) :
    (mmmUntag k s).length = s.length := by
  rw [mmmUntag_apply, List.length_map]

/-- At step `0`, every individual in `mmmUntag 0 (tildeInit α ε f)` has mutant flag `false`. -/
theorem mmmUntag_zero_tildeInit (α ε f : ℝ) :
    mmmUntag 0 (tildeInit α ε f) = (tildeInit α ε f).map (fun u ↦ (u.1, false)) := by
  rw [mmmUntag_apply]
  refine List.map_congr_left fun u hu ↦ ?_
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp (tildeInit_apply α ε f ▸ hu)
  rw [(List.mem_replicate.mp hm).2]
  simp

/-- At step `0`, `(upGamma ... (T - 1), false)` belongs to `mmmUntag 0 (tildeInit α ε f)`. -/
theorem mem_mmmUntag_zero_tildeInit_last (α ε f : ℝ) :
    (upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) (timeLag (upAlpha' α ε) - 1), false) ∈
      mmmUntag 0 (tildeInit α ε f) := by
  rw [mmmUntag_zero_tildeInit]
  exact List.mem_map.mpr ⟨_, mem_tildeInit_last α ε f, rfl⟩

/-- Deterministic one-step offspring assembly for the tagged shifted `MMM` chain at step `k`. -/
def taggedMmmStepFn (α ε f : ℝ) (k : ℕ) {n : ℕ} (g : Fin n → ℝ × ℕ × ℕ) (m : Fin n → ℕ)
    (c : ℕ → Bool × ℝ) : TaggedMmmState :=
  (List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (m i) ↦
    let off := c (globalOffset m i + j.1)
    if off.1 then
      (off.2, upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
        (timeLag (upAlpha' α ε) - 1 + (k + 1)) off.2, k + 2)
    else
      ((g i).1, (g i).2.1, if (g i).2.2 ≤ k + 1 then (g i).2.2 else 0)

/-- Definitional unfolding of `taggedMmmStepFn`. -/
theorem taggedMmmStepFn_def (α ε f : ℝ) (k : ℕ) {n : ℕ} :
    @taggedMmmStepFn α ε f k n = fun g m c ↦ (List.finRange n).flatMap fun i ↦
      List.ofFn fun j : Fin (m i) ↦
        let off := c (globalOffset m i + j.1)
        if off.1 then
          (off.2, upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
            (timeLag (upAlpha' α ε) - 1 + (k + 1)) off.2, k + 2)
        else
          ((g i).1, (g i).2.1, if (g i).2.2 ≤ k + 1 then (g i).2.2 else 0) := by rfl

/-- Pointwise evaluation of `taggedMmmStepFn`. -/
@[simp, grind =] theorem taggedMmmStepFn_apply (α ε f : ℝ) (k : ℕ) {n : ℕ}
    (g : Fin n → ℝ × ℕ × ℕ) (m : Fin n → ℕ) (c : ℕ → Bool × ℝ) :
    taggedMmmStepFn α ε f k g m c = (List.finRange n).flatMap fun i ↦
      List.ofFn fun j : Fin (m i) ↦
        let off := c (globalOffset m i + j.1)
        if off.1 then
          (off.2, upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
            (timeLag (upAlpha' α ε) - 1 + (k + 1)) off.2, k + 2)
        else
          ((g i).1, (g i).2.1, if (g i).2.2 ≤ k + 1 then (g i).2.2 else 0) := by rfl

/-- Projecting `taggedMmmStepFn` at step `k + 1` recovers `mmmStepFn`. -/
theorem mmmUntag_taggedMmmStepFn (α ε f : ℝ) (k : ℕ) {n : ℕ} (g : Fin n → ℝ × ℕ × ℕ)
    (m : Fin n → ℕ) (c : ℕ → Bool × ℝ) :
    mmmUntag (k + 1) (taggedMmmStepFn α ε f k g m c) =
      mmmStepFn (fun i ↦ ((g i).1, false)) m c := by
  rw [mmmUntag_apply, taggedMmmStepFn_apply, mmmStepFn_apply, List.map_flatMap]
  congr 1; funext i
  rw [List.map_ofFn]; congr 1; funext j
  dsimp only [Function.comp_def]
  by_cases hb : (c (globalOffset m i + j.1)).1 = true
  · simp only [hb, ite_true]
    have hk1 : 1 < k + 2 := by omega
    have hk2 : k + 2 = k + 1 + 1 := by omega
    simp only [hk1, decide_true, hk2, beq_self_eq_true, Bool.and_self]
  · have hbf := Bool.eq_false_iff.mpr hb
    have htag : ¬((if (g i).2.2 ≤ k + 1 then (g i).2.2 else 0) = k + 1 + 1) := by
      by_cases hle : (g i).2.2 ≤ k + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]; omega
    simp only [hbf, Bool.false_eq_true, ite_false, beq_iff_eq, htag,
      decide_false, Bool.and_false]

private noncomputable def taggedStepCountKernel (n : ℕ) :
    Kernel (Fin n → ℝ × ℕ × ℕ) (Fin n → ℕ) where
  toFun g := Measure.pi fun i : Fin n ↦ poissonMeasure (Real.toNNReal (g i).1)
  measurable' := TauCeti.Probability.measurable_pi_poissonMeasure.comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_fst.comp (measurable_pi_apply i)).real_toNNReal)

private instance instIsMarkovKernelTaggedStepCountKernel (n : ℕ) :
    IsMarkovKernel (taggedStepCountKernel n) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩

private noncomputable def taggedStepNoiseKernel (n : ℕ) (β : unitInterval) (μ : Measure ℝ) :
    Kernel (Fin n → ℝ × ℕ × ℕ) ((Fin n → ℕ) × (ℕ → Bool × ℝ)) :=
  (taggedStepCountKernel n) ×ₖ Kernel.const _ (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)

private instance instIsMarkovKernelTaggedStepNoiseKernel (n : ℕ) (β : unitInterval)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsMarkovKernel (taggedStepNoiseKernel n β μ) :=
  Kernel.IsMarkovKernel.prod _ _

private lemma measurable_flatMap_tagged {X : Type*} [MeasurableSpace X] {n : ℕ} (k : Fin n → ℕ)
    (h : ∀ i : Fin n, Fin (k i) → X → ℝ × ℕ × ℕ) (hh : ∀ i j, Measurable (h i j)) :
    Measurable (fun x : X ↦ (List.finRange n).flatMap fun i ↦ List.ofFn fun j ↦ h i j x) := by
  let idxList : List ((i : Fin n) × Fin (k i)) :=
    (List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (k i) ↦ ⟨i, j⟩
  rw [show (fun x : X ↦ (List.finRange n).flatMap fun i ↦ List.ofFn fun j ↦ h i j x) =
      fun x ↦ List.ofFn fun m : Fin idxList.length ↦ h idxList[m].1 idxList[m].2 x from
    funext fun x ↦ by
      rw [show ((List.finRange n).flatMap fun i ↦ List.ofFn fun j ↦ h i j x) =
          idxList.map (fun p : (i : Fin n) × Fin (k i) ↦ h p.1 p.2 x) from by
        simp only [idxList, List.map_flatMap]; congr 1; funext i; rw [List.map_ofFn]; rfl]
      exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp]
  exact TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun _ ↦ hh _ _)

/-- Measurability of the deterministic tagged step function `taggedMmmStepFn`. -/
@[fun_prop] theorem measurable_taggedMmmStepFn (α ε f : ℝ) (k n : ℕ) :
    Measurable (fun p : (Fin n → ℝ × ℕ × ℕ) × ((Fin n → ℕ) × (ℕ → Bool × ℝ)) ↦
      taggedMmmStepFn α ε f k p.1 p.2.1 p.2.2) := by
  refine Measurable.comp (g := fun q : ((Fin n → ℝ × ℕ × ℕ) × (ℕ → Bool × ℝ)) × (Fin n → ℕ) ↦
      taggedMmmStepFn α ε f k q.1.1 q.2 q.1.2) ?_ ((measurable_fst.prodMk
    (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd))
  refine measurable_from_prod_countable_left fun m ↦ measurable_flatMap_tagged m
    (fun i j (gc : (Fin n → ℝ × ℕ × ℕ) × (ℕ → Bool × ℝ)) ↦
      let off := gc.2 (globalOffset m i + j.1)
      if off.1 then
        (off.2, upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
          (timeLag (upAlpha' α ε) - 1 + (k + 1)) off.2, k + 2)
      else
        ((gc.1 i).1, (gc.1 i).2.1, if (gc.1 i).2.2 ≤ k + 1 then (gc.1 i).2.2 else 0))
    fun i j ↦ ?_
  have hbool : Measurable (fun gc : (Fin n → ℝ × ℕ × ℕ) × (ℕ → Bool × ℝ) ↦
      (gc.2 (globalOffset m i + j.1)).1) :=
    measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
  have hmut_fit : Measurable (fun gc : (Fin n → ℝ × ℕ × ℕ) × (ℕ → Bool × ℝ) ↦
      (gc.2 (globalOffset m i + j.1)).2) :=
    measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)
  have hmut_cls : Measurable (fun gc : (Fin n → ℝ × ℕ × ℕ) × (ℕ → Bool × ℝ) ↦
      upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
        (timeLag (upAlpha' α ε) - 1 + (k + 1)) (gc.2 (globalOffset m i + j.1)).2) :=
    (measurable_upClassOf _ _ _ _ _ _).comp hmut_fit
  have hnm_fit : Measurable (fun gc : (Fin n → ℝ × ℕ × ℕ) × (ℕ → Bool × ℝ) ↦ (gc.1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hnm_tag : Measurable (fun gc : (Fin n → ℝ × ℕ × ℕ) × (ℕ → Bool × ℝ) ↦
      ((gc.1 i).2.1, if (gc.1 i).2.2 ≤ k + 1 then (gc.1 i).2.2 else 0)) :=
    (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (p.1, if p.2 ≤ k + 1 then p.2 else 0))).comp
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
  exact Measurable.ite ((measurableSet_singleton true).preimage hbool)
    (hmut_fit.prodMk (hmut_cls.prodMk measurable_const)) (hnm_fit.prodMk hnm_tag)

/-- One-step inhomogeneous Markov kernel for the tagged shifted `MMM` process at step `k`. -/
def taggedMmmKernel (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α ε f : ℝ) (k : ℕ) : Kernel TaggedMmmState TaggedMmmState where
  toFun s := (stepNoiseMeasure β μ (fun i : Fin s.length ↦ (s[i].1, false))).map
    (fun p ↦ taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2)
  measurable' := by
    let tk (n : ℕ) : Kernel (Fin n → ℝ × ℕ × ℕ) TaggedMmmState :=
      (Kernel.id ×ₖ taggedStepNoiseKernel n β μ).map
        (fun p : (Fin n → ℝ × ℕ × ℕ) × ((Fin n → ℕ) × (ℕ → Bool × ℝ)) ↦
          taggedMmmStepFn α ε f k p.1 p.2.1 p.2.2)
    refine TauCeti.measurable_from_list_iff.mpr fun n ↦ ?_
    rw [show (fun g : Fin n → ℝ × ℕ × ℕ ↦ (stepNoiseMeasure β μ
        (fun i : Fin (List.ofFn g).length ↦ ((List.ofFn g)[i].1, false))).map
          (fun p ↦ taggedMmmStepFn α ε f k
            (fun i : Fin (List.ofFn g).length ↦ (List.ofFn g)[i]) p.1 p.2)) =
        tk n from funext fun g ↦ by
      have hcast : ∀ {m : ℕ} (h : m = n) (g' : Fin n → ℝ × ℕ × ℕ),
          tk m (fun i : Fin m ↦ g' (Fin.cast h i)) = tk n g' := fun h _ ↦ by subst h; rfl
      rw [show (fun i : Fin (List.ofFn g).length ↦ ((List.ofFn g)[i].1, false)) =
          fun i ↦ ((g (Fin.cast List.length_ofFn i)).1, false) from
        funext fun i ↦ by simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl,
        show (fun i : Fin (List.ofFn g).length ↦ (List.ofFn g)[i]) =
          fun i ↦ g (Fin.cast List.length_ofFn i) from
        funext fun i ↦ by simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl,
        ← hcast List.length_ofFn g, Kernel.map_apply _ (measurable_taggedMmmStepFn α ε f k _),
        Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, taggedStepNoiseKernel,
        Kernel.prod_apply, taggedStepCountKernel, stepNoiseMeasure_apply,
        Measure.map_map (measurable_taggedMmmStepFn α ε f k _) measurable_prodMk_left]; rfl]
    exact (tk n).measurable

/-- Definitional unfolding of `taggedMmmKernel`. -/
theorem taggedMmmKernel_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α ε f : ℝ) (k : ℕ) : ⇑(taggedMmmKernel β μ α ε f k) = fun s ↦
      (stepNoiseMeasure β μ (fun i : Fin s.length ↦ (s[i].1, false))).map
        (fun p ↦ taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2) := by rfl

/-- Pointwise evaluation of `taggedMmmKernel`. -/
@[simp, grind =] theorem taggedMmmKernel_apply (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (k : ℕ) (s : TaggedMmmState) :
    taggedMmmKernel β μ α ε f k s =
      (stepNoiseMeasure β μ (fun i : Fin s.length ↦ (s[i].1, false))).map
        (fun p ↦ taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2) := by rfl

/-- `taggedMmmKernel β μ α ε f k` is a Markov kernel. -/
instance instIsMarkovKernelTaggedMmmKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (k : ℕ) :
    IsMarkovKernel (taggedMmmKernel β μ α ε f k) :=
  ⟨fun s ↦ by rw [taggedMmmKernel_apply]; exact instIsProbabilityMeasureMap⟩

private lemma mmmStepFn_congr_fst {n : ℕ} {g₁ g₂ : Fin n → ℝ × Bool} (h : ∀ i, (g₁ i).1 = (g₂ i).1)
    (m : Fin n → ℕ) (c : ℕ → Bool × ℝ) : mmmStepFn g₁ m c = mmmStepFn g₂ m c := by
  rw [mmmStepFn_apply, mmmStepFn_apply]
  congr 1; funext i; congr 1; funext j; simp only [h i]

private lemma stepNoiseMeasure_congr_fst {n : ℕ} (β : unitInterval) (μ : Measure ℝ)
    {g₁ g₂ : Fin n → ℝ × Bool} (h : ∀ i, (g₁ i).1 = (g₂ i).1) :
    stepNoiseMeasure β μ g₁ = stepNoiseMeasure β μ g₂ := by
  rw [stepNoiseMeasure_apply, stepNoiseMeasure_apply]
  congr 2; funext i; rw [h i]

/-- Pushing forward `taggedMmmKernel β μ α ε f k s` along `mmmUntag (k + 1)` gives
`mmmStepKernel β μ (mmmUntag k s)`. -/
theorem taggedMmmKernel_map_mmmUntag (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α ε f : ℝ) (k : ℕ) (s : TaggedMmmState) :
    (taggedMmmKernel β μ α ε f k s).map (mmmUntag (k + 1)) =
      mmmStepKernel β μ (mmmUntag k s) := by
  have hm : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2) :=
    (measurable_taggedMmmStepFn α ε f k s.length).comp measurable_prodMk_left
  have hcomp : mmmUntag (k + 1) ∘ (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
        taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2) =
      fun p ↦ mmmStepFn (fun i : Fin s.length ↦ (s[i].1, false)) p.1 p.2 :=
    funext fun p ↦ mmmUntag_taggedMmmStepFn α ε f k _ p.1 p.2
  rw [taggedMmmKernel_apply, Measure.map_map (measurable_mmmUntag (k + 1)) hm, hcomp,
    mmmStepKernel_apply]
  have hcast : ∀ {l : ℕ} (hl : l = s.length) (g' : Fin l → ℝ × Bool),
      (∀ i : Fin l, (g' i).1 = (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hl)).1) →
      (stepNoiseMeasure β μ g').map (fun p ↦ mmmStepFn g' p.1 p.2) =
      (stepNoiseMeasure β μ (fun i : Fin s.length ↦ (s[i].1, false))).map
        (fun p ↦ mmmStepFn (fun i : Fin s.length ↦ (s[i].1, false)) p.1 p.2) := by
    intro l hl g' hg'
    subst hl
    rw [stepNoiseMeasure_congr_fst β μ (g₂ := fun i : Fin s.length ↦ (s[i].1, false)) hg']
    congr 1; funext ⟨m, c⟩
    exact mmmStepFn_congr_fst (g₂ := fun i : Fin s.length ↦ (s[i].1, false)) hg' m c
  exact (hcast (mmmUntag_length k s) (fun i ↦ (mmmUntag k s)[i]) fun i ↦ by
    simp only [mmmUntag_apply, List.getElem_map, Fin.getElem_fin]).symm

private lemma inhomMarkovChainLaw_map_coord_hom {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (ν : Measure A) [IsFiniteMeasure ν] (κA : ℕ → Kernel A A)
    [∀ n, IsMarkovKernel (κA n)] (κB : Kernel B B) [IsMarkovKernel κB] (φ : ℕ → A → B)
    (hφ : ∀ n, Measurable (φ n)) (hκ : ∀ n a, (κA n a).map (φ (n + 1)) = κB (φ n a)) :
    (inhomMarkovChainLaw ν κA).map (fun ω t ↦ φ t (ω t)) = markovChainLaw (ν.map (φ 0)) κB := by
  let π : (ℕ → A) → (ℕ → B) := fun ω t ↦ φ t (ω t)
  have hπ : Measurable π := measurable_pi_iff.mpr fun t ↦ (hφ t).comp (measurable_pi_apply t)
  refine MeasureTheory.Measure.eq_markovChainLaw (ν.map (φ 0)) κB ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hπ,
      show (fun x : ℕ → B ↦ x 0) ∘ π = (φ 0) ∘ fun ω : ℕ → A ↦ ω 0 from rfl,
      ← Measure.map_map (hφ 0) (measurable_pi_apply 0), inhomMarkovChainLaw_map_eval_zero]
  · let liftP : (Fin (n + 1) → A) → (Fin (n + 1) → B) := fun w i ↦ φ i.1 (w i)
    let liftIic : (Π _ : Finset.Iic n, A) → Fin (n + 1) → A :=
      fun u i ↦ u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩
    let prefB : (ℕ → B) → Fin (n + 1) → B := fun x i ↦ x i.1
    have hliftIic : Measurable liftIic := by fun_prop
    have hliftP : Measurable liftP := measurable_pi_iff.mpr fun i ↦ (hφ i.1).comp (by fun_prop)
    have hstepA : inhomMarkovStep κA n =
        ((κA n).comap (fun w : Fin (n + 1) → A ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).comap liftIic hliftIic := by
      ext u s _; simp [inhomMarkovStep_def, Kernel.comap_apply, liftIic]
    have hcomp_pref : (fun ω : ℕ → A ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) =
        Prod.map liftIic (id : A → A) ∘ (fun ω : ℕ → A ↦ (Preorder.frestrictLe n ω, ω (n + 1))) :=
      rfl
    have h_lawA : (inhomMarkovChainLaw ν κA).map
          (fun ω : ℕ → A ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) =
        ((inhomMarkovChainLaw ν κA).map fun ω (i : Fin (n + 1)) ↦ ω i.1) ⊗ₘ
          ((κA n).comap (fun w : Fin (n + 1) → A ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n))) := by
      rw [hcomp_pref, ← Measure.map_map (hliftIic.prodMap measurable_id) (by fun_prop),
        inhomMarkovChainLaw_def,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite, hstepA,
        Measure.map_prodMap_compProd_comap _ _ hliftIic,
        Measure.map_map hliftIic (Preorder.measurable_frestrictLe n)]
      rfl
    have hK_map : ((κA n).comap (fun w : Fin (n + 1) → A ↦ w (Fin.last n))
          (measurable_pi_apply _)).map (φ (n + 1)) =
        (κB.comap (fun w : Fin (n + 1) → B ↦ w (Fin.last n))
          (measurable_pi_apply _)).comap liftP hliftP := by
      ext w : 1
      simp only [Kernel.map_apply _ (hφ (n + 1)), Kernel.comap_apply, hκ n]
      rfl
    rw [Measure.map_map (by fun_prop) hπ,
      show (fun x : ℕ → B ↦ (prefB x, x (n + 1))) ∘ π =
        Prod.map liftP (φ (n + 1)) ∘ (fun ω : ℕ → A ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)))
        from rfl,
      ← Measure.map_map (hliftP.prodMap (hφ (n + 1))) (by fun_prop), h_lawA,
      show Prod.map liftP (φ (n + 1)) = Prod.map liftP id ∘ Prod.map id (φ (n + 1)) from rfl,
      ← Measure.map_map (hliftP.prodMap measurable_id) (measurable_id.prodMap (hφ (n + 1))),
      ← Measure.compProd_map (hφ (n + 1)), hK_map,
      Measure.map_prodMap_compProd_comap _ _ hliftP,
      Measure.map_map hliftP (by fun_prop),
      show liftP ∘ (fun ω (i : Fin (n + 1)) ↦ ω i.1) = prefB ∘ π from rfl,
      ← Measure.map_map (by fun_prop) hπ]

/-- Path law of the tagged shifted `MMM` chain started deterministically from `tildeInit α ε f`.
-/
def taggedMmmLaw (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α ε f : ℝ) : Measure (ℕ → TaggedMmmState) :=
  inhomMarkovChainLaw (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f)

/-- Definitional unfolding of `taggedMmmLaw`. -/
theorem taggedMmmLaw_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α ε f : ℝ) : taggedMmmLaw β μ α ε f =
      inhomMarkovChainLaw (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f) := by rfl

/-- Pointwise evaluation of `taggedMmmLaw`. -/
@[simp, grind =] theorem taggedMmmLaw_apply (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) : taggedMmmLaw β μ α ε f =
      inhomMarkovChainLaw (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f) := by rfl

/-- `taggedMmmLaw β μ α ε f` is a probability measure. -/
instance instIsProbabilityMeasureTaggedMmmLaw (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) :
    IsProbabilityMeasure (taggedMmmLaw β μ α ε f) := by
  rw [taggedMmmLaw_apply]; infer_instance

/-- Pushing forward `taggedMmmLaw β μ α ε f` along `fun ω k ↦ mmmUntag k (ω k)` yields the
homogeneous `MMM` Markov chain started from `mmmUntag 0 (tildeInit α ε f)`. -/
theorem taggedMmmLaw_map_mmmUntag (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α ε f : ℝ) :
    (taggedMmmLaw β μ α ε f).map (fun ω k ↦ mmmUntag k (ω k)) =
      markovChainLaw (Measure.dirac (mmmUntag 0 (tildeInit α ε f))) (mmmStepKernel β μ) := by
  rw [taggedMmmLaw_apply,
    inhomMarkovChainLaw_map_coord_hom _ _ _ mmmUntag measurable_mmmUntag
      (taggedMmmKernel_map_mmmUntag β μ α ε f),
    Measure.map_dirac' (measurable_mmmUntag 0)]

end TaggedMmmChain

/-! ### 5. Class Counts, Newborn Poisson Law, and Non-Mutant Envelope -/

section ClassCountsAndEnvelopes

/-- Number of individuals in class `n` born at step `k_m` (`genTag = k_m + 1`). -/
def classCount (n k_m : ℕ) (s : TaggedMmmState) : ℕ :=
  (s.filter (fun u ↦ u.2.1 == n && u.2.2 == k_m + 1)).length

/-- Definitional unfolding of `classCount`. -/
theorem classCount_def (n k_m : ℕ) : classCount n k_m =
    fun s : TaggedMmmState ↦ (s.filter (fun u ↦ u.2.1 == n && u.2.2 == k_m + 1)).length := by rfl

/-- Pointwise evaluation of `classCount`. -/
@[simp, grind =] theorem classCount_apply (n k_m : ℕ) (s : TaggedMmmState) :
    classCount n k_m s = (s.filter (fun u ↦ u.2.1 == n && u.2.2 == k_m + 1)).length := by rfl

/-- Measurability of `classCount n k_m`. -/
@[fun_prop] theorem measurable_classCount (n k_m : ℕ) : Measurable (classCount n k_m) := by
  refine TauCeti.measurable_from_list_iff.mpr fun len ↦ ?_
  have hsum : (fun g : Fin len → ℝ × ℕ × ℕ ↦ classCount n k_m (List.ofFn g)) =
      fun g ↦ ∑ i : Fin len, if (g i).2.1 = n ∧ (g i).2.2 = k_m + 1 then (1 : ℕ) else 0 := by
    funext g
    have hfilt : ∀ l : List (Fin len),
        (l.filter (fun i ↦ (g i).2.1 == n && (g i).2.2 == k_m + 1)).length =
          (l.map fun i ↦ if (g i).2.1 = n ∧ (g i).2.2 = k_m + 1 then (1 : ℕ) else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        by_cases hi : (g i).2.1 = n ∧ (g i).2.2 = k_m + 1
        · have ht : ((g i).2.1 == n && (g i).2.2 == k_m + 1) = true := by simp [hi]
          rw [List.filter_cons_of_pos (p := fun i ↦ (g i).2.1 == n && (g i).2.2 == k_m + 1) ht,
            List.length_cons, List.map_cons, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
            List.sum_cons, ih, Nat.add_comm]
        · have hf : ¬((g i).2.1 == n && (g i).2.2 == k_m + 1) = true := by
            by_cases h1 : (g i).2.1 = n <;> by_cases h2 : (g i).2.2 = k_m + 1 <;> simp_all
          rw [List.filter_cons_of_neg (p := fun i ↦ (g i).2.1 == n && (g i).2.2 == k_m + 1) hf,
            List.map_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hi, List.sum_cons, zero_add, ih]
    rw [classCount_apply, List.ofFn_eq_map, List.filter_map, List.length_map,
      show ((fun u : ℝ × ℕ × ℕ ↦ u.2.1 == n && u.2.2 == k_m + 1) ∘ g) =
          (fun i ↦ (g i).2.1 == n && (g i).2.2 == k_m + 1) from rfl,
      hfilt (List.finRange len), ← List.ofFn_eq_map, List.sum_ofFn]
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (Measurable.of_discrete
    (f := fun p : ℕ × ℕ ↦ if p.1 = n ∧ p.2 = k_m + 1 then (1 : ℕ) else 0)).comp
      (measurable_snd.comp (measurable_pi_apply i))

/-- Fitness-invariant subset `invBound n k_m b`: every individual in class `(n, k_m)` has fitness
at most `b`. -/
def invBound (n k_m : ℕ) (b : ℝ) : Set TaggedMmmState :=
  {s : TaggedMmmState | ∀ u ∈ s, u.2.1 = n → u.2.2 = k_m + 1 → u.1 ≤ b}

/-- Definitional unfolding of `invBound`. -/
theorem invBound_def (n k_m : ℕ) (b : ℝ) : invBound n k_m b =
    {s : TaggedMmmState | ∀ u ∈ s, u.2.1 = n → u.2.2 = k_m + 1 → u.1 ≤ b} := by rfl

/-- Membership characterization for `invBound`. -/
@[simp, grind =] theorem mem_invBound_iff (n k_m : ℕ) (b : ℝ) (s : TaggedMmmState) :
    s ∈ invBound n k_m b ↔ ∀ u ∈ s, u.2.1 = n → u.2.2 = k_m + 1 → u.1 ≤ b := by rfl

/-- Measurability of `invBound n k_m b`. -/
theorem measurableSet_invBound (n k_m : ℕ) (b : ℝ) : MeasurableSet (invBound n k_m b) := by
  have heq : invBound n k_m b = ⋃ len : ℕ, (List.ofFn : (Fin len → ℝ × ℕ × ℕ) → TaggedMmmState) ''
      ⋂ i : Fin len, (({g : Fin len → ℝ × ℕ × ℕ | (g i).2.1 = n} ∩
        {g | (g i).2.2 = k_m + 1})ᶜ ∪ {g | (g i).1 ≤ b}) := by
    ext s
    simp only [mem_invBound_iff, Set.mem_iUnion, Set.mem_image, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hs ↦ ⟨s.length, fun i ↦ s[i], fun i ↦ ?_, List.ofFn_getElem⟩, ?_⟩
    · by_cases h : s[i].2.1 = n ∧ s[i].2.2 = k_m + 1
      exacts [Or.inr (hs s[i] (List.getElem_mem _) h.1 h.2), Or.inl h]
    · rintro ⟨len, g, hg, rfl⟩ u hu h1 h2
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact (hg i).elim (fun hc ↦ absurd ⟨h1, h2⟩ hc) id
  rw [heq]
  refine MeasurableSet.iUnion fun len ↦
    (measurableEmbedding_listOfFn len).measurableSet_image.mpr (MeasurableSet.iInter fun i ↦
      MeasurableSet.union (MeasurableSet.inter
        ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i)))
          (measurableSet_singleton n))
        ((measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))
          (measurableSet_singleton (k_m + 1)))).compl
        (measurableSet_le (measurable_fst.comp (measurable_pi_apply i)) measurable_const))

private lemma classCount_taggedMmmStepFn_eq_countMutantsIn (α ε f : ℝ) (k n : ℕ)
    {len : ℕ} (g : Fin len → ℝ × ℕ × ℕ) (m : Fin len → ℕ) (c : ℕ → Bool × ℝ)
    [DecidablePred (· ∈ {x : ℝ | upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
      (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n})] :
    classCount n (k + 1) (taggedMmmStepFn α ε f k g m c) =
      countMutantsIn {x : ℝ | upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
        (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n}
        (mmmUntag (k + 1) (taggedMmmStepFn α ε f k g m c)) := by
  rw [classCount_apply, countMutantsIn_apply, mmmUntag_apply, taggedMmmStepFn_apply,
    List.filter_flatMap, List.map_flatMap, List.filter_flatMap, List.length_flatMap,
    List.length_flatMap]
  congr 1; refine List.map_congr_left fun i _ ↦ ?_
  rw [List.ofFn_eq_map, List.filter_map, List.map_map, List.filter_map, List.length_map,
    List.length_map]
  congr 1; refine List.filter_congr fun j _ ↦ ?_
  dsimp only [Function.comp_def]
  by_cases hb : (c (globalOffset m i + j.1)).1 = true
  · simp only [hb, ite_true, Set.mem_ofPred_eq]
    have hk1 : 1 < k + 2 := by omega
    have hk2 : k + 2 = k + 1 + 1 := by omega
    by_cases hx : upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
        (timeLag (upAlpha' α ε) - 1 + (k + 1)) (c (globalOffset m i + j.1)).2 = n
    · simp only [hx, beq_self_eq_true, hk2, hk1, decide_true, Bool.and_self]
    · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_and, Bool.and_false, hx, decide_false]
  · have hbf := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ite_false]
    by_cases hle : (g i).2.2 ≤ k + 1
    · have hne : (g i).2.2 ≠ k + 1 + 1 := by omega
      simp only [hle, ite_true, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, decide_false,
        Bool.and_false, Bool.false_and]
    · have h0lt : ¬(1 < 0) := by omega
      have h0eq : (0 : ℕ) ≠ k + 1 + 1 := by omega
      simp only [hle, ite_false, beq_eq_false_iff_ne.mpr h0eq, Bool.and_false, h0lt, decide_false,
        Bool.false_and]

/-- Exact Poisson law of newborn mutants `classCount n (k + 1)` under
`taggedMmmKernel β μ α ε f k s`. -/
theorem hasLaw_classCount_taggedMmmKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (k n : ℕ) (s : TaggedMmmState) :
    HasLaw (classCount n (k + 1))
      (poissonMeasure (Real.toNNReal ((β : ℝ) * totalFitness (mmmUntag k s) *
        μ.real {x : ℝ | upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
          (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n})))
      (taggedMmmKernel β μ α ε f k s) := by
  classical
  let S : Set ℝ := {x : ℝ | upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
    (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n}
  have hS : MeasurableSet S := (measurable_upClassOf _ _ _ _ _ _) (measurableSet_singleton n)
  have hm_step : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2) :=
    (measurable_taggedMmmStepFn α ε f k s.length).comp measurable_prodMk_left
  refine ⟨(measurable_classCount n (k + 1)).aemeasurable, ?_⟩
  rw [taggedMmmKernel_apply, Measure.map_map (measurable_classCount n (k + 1)) hm_step,
    show classCount n (k + 1) ∘ (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
        taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2) =
      (countMutantsIn S ∘ mmmUntag (k + 1)) ∘
        (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
          taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2) from funext fun p ↦
      classCount_taggedMmmStepFn_eq_countMutantsIn α ε f k n _ p.1 p.2,
    ← Measure.map_map ((measurable_countMutantsIn hS).comp (measurable_mmmUntag (k + 1))) hm_step,
    ← taggedMmmKernel_apply,
    ← Measure.map_map (measurable_countMutantsIn hS) (measurable_mmmUntag (k + 1)),
    taggedMmmKernel_map_mmmUntag]
  exact (hasLaw_countMutantsIn_mmmStepKernel β μ (mmmUntag k s) hS).map_eq

private lemma taggedMmmKernel_real_classCount_eq_mmmStepKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (k n : ℕ) (s : TaggedMmmState) (T : Set ℕ) :
    (taggedMmmKernel β μ α ε f k s).real (classCount n (k + 1) ⁻¹' T) =
      (mmmStepKernel β μ (mmmUntag k s)).real (countMutantsIn {x : ℝ |
        upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
          (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n} ⁻¹' T) := by
  classical
  let S : Set ℝ := {x : ℝ | upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
    (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n}
  have hS : MeasurableSet S := (measurable_upClassOf _ _ _ _ _ _) (measurableSet_singleton n)
  rw [← map_measureReal_apply (measurable_classCount n (k + 1)) MeasurableSet.of_discrete,
    (hasLaw_classCount_taggedMmmKernel β μ α ε f k n s).map_eq,
    ← (hasLaw_countMutantsIn_mmmStepKernel β μ (mmmUntag k s) hS).map_eq,
    map_measureReal_apply (measurable_countMutantsIn hS) MeasurableSet.of_discrete]

/-- Markov tail upper bound (`Eq:ZmM`) for newborn mutants `classCount n (k + 1)` under
`taggedMmmKernel`. -/
theorem taggedMmmKernel_real_classCount_gt_le_markov (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (k n : ℕ) (s : TaggedMmmState) {K : ℝ} (hK : 0 < K) :
    (taggedMmmKernel β μ α ε f k s).real {s' | K < (classCount n (k + 1) s' : ℝ)} ≤
      (β : ℝ) * totalFitness (mmmUntag k s) * μ.real {x : ℝ | upClassOf α (upAlpha' α ε) ε
        (upDelta α ε) f (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n} / K := by
  classical
  let S : Set ℝ := {x : ℝ | upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
    (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n}
  have hS : MeasurableSet S := (measurable_upClassOf _ _ _ _ _ _) (measurableSet_singleton n)
  rw [show {s' : TaggedMmmState | K < (classCount n (k + 1) s' : ℝ)} =
      classCount n (k + 1) ⁻¹' {m : ℕ | K < (m : ℝ)} from rfl,
    taggedMmmKernel_real_classCount_eq_mmmStepKernel]
  exact reZm_markov β μ (mmmUntag k s) hS hK

/-- Chebyshev tail upper bound (`Eq:ZmC`) for newborn mutants `classCount n (k + 1)` under
`taggedMmmKernel` when `(β : ℝ) * totalFitness (mmmUntag k s) < K`. -/
theorem taggedMmmKernel_real_classCount_gt_le_chebyshev (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (k n : ℕ) (s : TaggedMmmState) {K : ℝ}
    (hYK : (β : ℝ) * totalFitness (mmmUntag k s) < K) :
    (taggedMmmKernel β μ α ε f k s).real {s' | K < (classCount n (k + 1) s' : ℝ)} ≤
      (β : ℝ) * totalFitness (mmmUntag k s) / (K - (β : ℝ) * totalFitness (mmmUntag k s)) ^ 2 := by
  classical
  let S : Set ℝ := {x : ℝ | upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
    (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n}
  have hS : MeasurableSet S := (measurable_upClassOf _ _ _ _ _ _) (measurableSet_singleton n)
  rw [show {s' : TaggedMmmState | K < (classCount n (k + 1) s' : ℝ)} =
      classCount n (k + 1) ⁻¹' {m : ℕ | K < (m : ℝ)} from rfl,
    taggedMmmKernel_real_classCount_eq_mmmStepKernel]
  have h := reZm_chebyshev β μ (mmmUntag k s) hS hYK
  exact h.1.trans h.2

/-- Non-zero mutant probability upper bound (`Eq:Z0`) for `classCount n (k + 1)` under
`taggedMmmKernel`. -/
theorem taggedMmmKernel_real_classCount_ne_zero_le (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (k n : ℕ) (s : TaggedMmmState) :
    (taggedMmmKernel β μ α ε f k s).real {s' | classCount n (k + 1) s' ≠ 0} ≤
      (β : ℝ) * totalFitness (mmmUntag k s) * μ.real {x : ℝ | upClassOf α (upAlpha' α ε) ε
        (upDelta α ε) f (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n} := by
  classical
  let S : Set ℝ := {x : ℝ | upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
    (timeLag (upAlpha' α ε) - 1 + (k + 1)) x = n}
  have hS : MeasurableSet S := (measurable_upClassOf _ _ _ _ _ _) (measurableSet_singleton n)
  have hm0 : MeasurableSet {s' : TaggedMmmState | classCount n (k + 1) s' = 0} :=
    (measurable_classCount n (k + 1)) (measurableSet_singleton 0)
  rw [show {s' : TaggedMmmState | classCount n (k + 1) s' ≠ 0} =
      ({s' : TaggedMmmState | classCount n (k + 1) s' = 0})ᶜ from rfl,
    probReal_compl_eq_one_sub hm0,
    show {s' : TaggedMmmState | classCount n (k + 1) s' = 0} =
      classCount n (k + 1) ⁻¹' {0} from rfl,
    taggedMmmKernel_real_classCount_eq_mmmStepKernel]
  have hz : 1 - (β : ℝ) * totalFitness (mmmUntag k s) * μ.real S ≤
      (mmmStepKernel β μ (mmmUntag k s)).real (countMutantsIn S ⁻¹' {0}) :=
    (reZm_zero β μ (mmmUntag k s) hS).2
  change _ ≤ (β : ℝ) * totalFitness (mmmUntag k s) * μ.real S
  linarith

/-- One step of `taggedMmmKernel β μ α ε f (k_m + j)` preserves `invBound n k_m b` for every
`j : ℕ`. -/
theorem taggedMmmKernel_invBound_compl_eq_zero (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (n k_m j : ℕ) (b : ℝ) {s : TaggedMmmState}
    (hs : s ∈ invBound n k_m b) :
    taggedMmmKernel β μ α ε f (k_m + j) s (invBound n k_m b)ᶜ = 0 := by
  have hm_step : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      taggedMmmStepFn α ε f (k_m + j) (fun i : Fin s.length ↦ s[i]) p.1 p.2) :=
    (measurable_taggedMmmStepFn α ε f (k_m + j) s.length).comp measurable_prodMk_left
  rw [taggedMmmKernel_apply, Measure.map_apply hm_step (measurableSet_invBound n k_m b).compl,
    show (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦ taggedMmmStepFn α ε f (k_m + j)
        (fun i : Fin s.length ↦ s[i]) p.1 p.2) ⁻¹' (invBound n k_m b)ᶜ = ∅ from ?_,
    measure_empty]
  ext ⟨m, c⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, mem_invBound_iff, Set.mem_empty_iff_false,
    iff_false, not_not]
  intro u hu hn hgen
  rw [taggedMmmStepFn_apply] at hu
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hu
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hi
  dsimp only at hn hgen ⊢
  by_cases hb : (c (globalOffset m i + r.1)).1 = true
  · simp only [hb, ite_true] at hgen
    exfalso; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb] at hn hgen ⊢
    have htag : s[i].2.2 = k_m + 1 := by
      by_cases hle : s[i].2.2 ≤ k_m + j + 1
      · rwa [ite_eq_left_iff.mpr fun h ↦ absurd hle h] at hgen
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle] at hgen
        exfalso; exact Nat.zero_ne_add_one k_m hgen
    exact hs s[i] (List.getElem_mem i.2) hn htag

private lemma classCount_eq_card_filter_fin (n k_m : ℕ) (s : TaggedMmmState) :
    classCount n k_m s =
      (Finset.univ.filter fun i : Fin s.length ↦ s[i].2.1 = n ∧ s[i].2.2 = k_m + 1).card := by
  rw [classCount_apply]
  have hmap : s.filter (fun u ↦ u.2.1 == n && u.2.2 == k_m + 1) =
      ((List.finRange s.length).filter
        (fun i ↦ s[i].2.1 == n && s[i].2.2 == k_m + 1)).map (fun i ↦ s[i]) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := s), List.ofFn_eq_map]
    rw [List.filter_map]; rfl
  rw [hmap, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter]
  congr 1; ext i; simp

private lemma classCount_taggedMmmStepFn_nonmut (α ε f : ℝ) (n k_m j : ℕ)
    (s : TaggedMmmState) (m : Fin s.length → ℕ) (c : ℕ → Bool × ℝ) :
    (classCount n k_m (taggedMmmStepFn α ε f (k_m + j) (fun i ↦ s[i]) m c) : ℝ≥0∞) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s.length ↦ s[i].2.1 = n ∧ s[i].2.2 = k_m + 1),
        (((Finset.range (m i)).filter fun r ↦ !(c (globalOffset m i + r)).1).card : ℝ≥0∞) := by
  classical
  rw [classCount_apply, taggedMmmStepFn_apply, List.filter_flatMap, List.length_flatMap,
    ← List.ofFn_eq_map, List.sum_ofFn, Nat.cast_sum]
  have hsum : ∀ i : Fin s.length,
      ((List.ofFn fun r : Fin (m i) ↦
          let off := c (globalOffset m i + r.1)
          if off.1 then
            (off.2, upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
              (timeLag (upAlpha' α ε) - 1 + (k_m + j + 1)) off.2, k_m + j + 2)
          else
            (s[i].1, s[i].2.1, if s[i].2.2 ≤ k_m + j + 1 then s[i].2.2 else 0)).filter
        (fun u ↦ u.2.1 == n && u.2.2 == k_m + 1)).length =
      if s[i].2.1 = n ∧ s[i].2.2 = k_m + 1 then
        ((Finset.range (m i)).filter fun r ↦ !(c (globalOffset m i + r)).1).card
      else 0 := fun i ↦ by
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]
    rw [show ((List.finRange (m i)).filter
          ((fun u : ℝ × ℕ × ℕ ↦ u.2.1 == n && u.2.2 == k_m + 1) ∘ fun r : Fin (m i) ↦
            let off := c (globalOffset m i + r.1)
            if off.1 then (off.2, upClassOf α (upAlpha' α ε) ε (upDelta α ε) f
              (timeLag (upAlpha' α ε) - 1 + (k_m + j + 1)) off.2, k_m + j + 2)
            else (s[i].1, s[i].2.1, if s[i].2.2 ≤ k_m + j + 1 then s[i].2.2 else 0))).length =
        ((List.finRange (m i)).filter fun r ↦
          if s[i].2.1 = n ∧ s[i].2.2 = k_m + 1 then
            !(c (globalOffset m i + r.1)).1 else false).length
        from congrArg List.length (List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_def]
      by_cases hb : (c (globalOffset m i + r.1)).1 = true
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, hb, Bool.not_true]
        simp only [ite_self, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        exact Or.inr (by omega)
      · have hbf := Bool.eq_false_iff.mpr hb
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, hbf, Bool.not_false]
        by_cases hs : s[i].2.1 = n ∧ s[i].2.2 = k_m + 1
        · have hle : s[i].2.2 ≤ k_m + j + 1 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
          simp only [hs.1, hs.2, beq_self_eq_true, Bool.and_self]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
          by_cases h1 : s[i].2.1 = n
          · have h2 : s[i].2.2 ≠ k_m + 1 := fun h ↦ hs ⟨h1, h⟩
            have hneq : (if s[i].2.2 ≤ k_m + j + 1 then s[i].2.2 else 0) ≠ k_m + 1 := by
              by_cases hle : s[i].2.2 ≤ k_m + j + 1
              · rwa [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]; omega
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            exact Or.inr hneq
          · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            exact Or.inl h1)]
    split_ifs with hs
    · have hrange : List.range (m i) = (List.finRange (m i)).map (fun r : Fin (m i) ↦ r.1) :=
        List.ext_getElem (by simp) fun k hk1 _ ↦ by simp
      have heq : ((List.finRange (m i)).filter fun r ↦ !(c (globalOffset m i + r.1)).1).map
          (fun r : Fin (m i) ↦ r.1) =
          (List.range (m i)).filter fun r ↦ !(c (globalOffset m i + r)).1 := by
        rw [hrange, List.filter_map]; rfl
      rw [← List.length_map (f := fun r : Fin (m i) ↦ r.1), heq,
        ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
        List.toFinset_range]
    · simp
  simp_rw [hsum, Nat.cast_ite, Nat.cast_zero, Finset.sum_filter]

/-- One-step `lintegral` bound for `classCount n k_m` under `taggedMmmKernel` on
`invBound n k_m b`. -/
theorem taggedMmmKernel_lintegral_classCount_le (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (n k_m j : ℕ) (b : ℝ) {s : TaggedMmmState}
    (hs : s ∈ invBound n k_m b) :
    ∫⁻ s', (classCount n k_m s' : ℝ≥0∞) ∂(taggedMmmKernel β μ α ε f (k_m + j) s) ≤
      ENNReal.ofReal ((1 - (β : ℝ)) * max b 0) * (classCount n k_m s : ℝ≥0∞) := by
  have hm_step : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      taggedMmmStepFn α ε f (k_m + j) (fun i : Fin s.length ↦ s[i]) p.1 p.2) :=
    (measurable_taggedMmmStepFn α ε f (k_m + j) s.length).comp measurable_prodMk_left
  rw [taggedMmmKernel_apply, lintegral_map
    (f := fun s' : TaggedMmmState ↦ (classCount n k_m s' : ℝ≥0∞))
    (Measurable.of_discrete.comp (measurable_classCount n k_m)) hm_step]
  simp_rw [classCount_taggedMmmStepFn_nonmut α ε f n k_m j s]
  let idx := Finset.univ.filter (fun i : Fin s.length ↦ s[i].2.1 = n ∧ s[i].2.2 = k_m + 1)
  have hm_term (i : Fin s.length) : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      (((Finset.range (p.1 i)).filter fun r ↦ !(p.2 (globalOffset p.1 i + r)).1).card : ℝ≥0∞)) :=
    Measurable.of_discrete.comp (measurable_from_prod_countable_right fun m ↦ by
      simp_rw [Finset.card_filter, Bool.not_eq_true']
      exact Finset.measurable_sum (Finset.range (m i)) fun r _ ↦
        Measurable.ite (((measurableSet_singleton false).preimage measurable_fst).preimage
          (measurable_pi_apply (globalOffset m i + r))) measurable_const measurable_const)
  rw [MeasureTheory.lintegral_finsetSum idx fun i _ ↦ hm_term i]
  have hterm_le (i : Fin s.length) (hi : i ∈ idx) :
      ∫⁻ p, (((Finset.range (p.1 i)).filter fun r ↦ !(p.2 (globalOffset p.1 i + r)).1).card :
        ℝ≥0∞) ∂(stepNoiseMeasure β μ (fun i' : Fin s.length ↦ (s[i'].1, false))) ≤
      ENNReal.ofReal ((1 - (β : ℝ)) * max b 0) := by
    rw [stepNoiseMeasure_apply, lintegral_prod _ (hm_term i).aemeasurable]
    have hinner (m : Fin s.length → ℕ) :
        ∫⁻ c : ℕ → Bool × ℝ, (((Finset.range (m i)).filter
            fun r ↦ !(c (globalOffset m i + r)).1).card : ℝ≥0∞)
          ∂(Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ) =
        (m i : ℝ≥0∞) * ENNReal.ofReal (1 - (β : ℝ)) := by
      have hcard : (fun c : ℕ → Bool × ℝ ↦ (((Finset.range (m i)).filter
            fun r ↦ !(c (globalOffset m i + r)).1).card : ℝ≥0∞)) =
          fun c ↦ ∑ r ∈ Finset.range (m i),
            Set.indicator {c : ℕ → Bool × ℝ | (c (globalOffset m i + r)).1 = false}
              (fun _ ↦ (1 : ℝ≥0∞)) c := funext fun c ↦ by
        simp_rw [Finset.card_filter, Bool.not_eq_true', Nat.cast_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp
      have hm_ind (r : ℕ) : Measurable (fun c : ℕ → Bool × ℝ ↦
          Set.indicator {c | (c (globalOffset m i + r)).1 = false} (fun _ ↦ (1 : ℝ≥0∞)) c) :=
        measurable_const.indicator
          (((measurableSet_singleton false).preimage measurable_fst).preimage
            (measurable_pi_apply _))
      rw [hcard, MeasureTheory.lintegral_finsetSum (Finset.range (m i)) fun r _ ↦ hm_ind r]
      have hsingle (r : ℕ) :
          ∫⁻ c : ℕ → Bool × ℝ, Set.indicator {c | (c (globalOffset m i + r)).1 = false}
            (fun _ ↦ (1 : ℝ≥0∞)) c ∂(Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ) =
          ENNReal.ofReal (1 - (β : ℝ)) := by
        let q := globalOffset m i + r
        have hS : MeasurableSet {u : Bool × ℝ | u.1 = false} :=
          (measurableSet_singleton false).preimage measurable_fst
        rw [show {c : ℕ → Bool × ℝ | (c (globalOffset m i + r)).1 = false} =
              (fun c : ℕ → Bool × ℝ ↦ c q) ⁻¹' {u : Bool × ℝ | u.1 = false} from rfl,
          lintegral_indicator (hS.preimage (measurable_pi_apply q)), setLIntegral_one,
          ← Measure.map_apply (measurable_pi_apply q) hS, Measure.infinitePi_map_eval,
          mutStepLaw_apply, show {u : Bool × ℝ | u.1 = false} = {false} ×ˢ Set.univ by
            ext ⟨b', _⟩; cases b' <;> simp,
          Measure.prod_prod, measure_univ, mul_one, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
          ← Measure.real_def, bernoulliMeasure_real_apply_of_notMem_of_mem β
            (measurableSet_singleton false) (by simp) rfl]
      simp_rw [hsingle, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [hinner]
    have heval : ∫⁻ a : Fin s.length → ℕ, (a i : ℝ≥0∞) ∂Measure.pi (fun i' ↦
          poissonMeasure (Real.toNNReal s[i'].1)) =
        ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure (Real.toNNReal s[i].1) := by
      rw [← MeasureTheory.lintegral_map (f := fun k : ℕ ↦ (k : ℝ≥0∞)) Measurable.of_discrete
        (measurable_pi_apply i), MeasureTheory.Measure.pi_map_eval]
      simp
    rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete, heval]
    have hmean : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure (Real.toNNReal s[i].1) =
        ENNReal.ofReal (Real.toNNReal s[i].1 : ℝ) := by
      simpa only [ENNReal.ofReal_natCast] using TauCeti.Probability.lintegral_ofReal_poissonMeasure
        (fun k : ℕ ↦ Nat.cast_nonneg k) (Real.toNNReal s[i].1)
        (by simpa only [Nat.descFactorial_one, pow_one] using
          TauCeti.Probability.hasSum_descFactorial_poissonMeasure (Real.toNNReal s[i].1) 1)
    have his := (Finset.mem_filter.mp hi).2
    have hle_b : s[i].1 ≤ b := hs s[i] (List.getElem_mem i.2) his.1 his.2
    rw [hmean, ← ENNReal.ofReal_mul (Real.coe_toNNReal' _ ▸ le_max_right _ _), mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.coe_toNNReal' _ ▸ max_le_max_right 0 hle_b) (sub_nonneg.mpr β.2.2))
  refine (Finset.sum_le_sum hterm_le).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← classCount_eq_card_filter_fin n k_m s, mul_comm]

/-- Non-mutated offspring envelope (`Th:nonmut`) for `classCount n k_m` along the shifted tagged
`MMM` chain started from any state `s₀ ∈ invBound n k_m b`. -/
theorem taggedMmm_nonmut_bound (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α ε f : ℝ) (n k_m : ℕ) (s₀ : TaggedMmmState) {b K₀ K B : ℝ}
    (hs₀ : s₀ ∈ invBound n k_m b) (hK₀ : 0 ≤ K₀)
    (hlen : (classCount n k_m s₀ : ℝ) ≤ K₀) (hB : 1 < B) (hK : 0 < K) :
    1 - K₀ / (K * (B - 1)) ≤
      (inhomMarkovChainLaw (Measure.dirac s₀)
          (fun j ↦ taggedMmmKernel β μ α ε f (k_m + j))).real
        {ω | ∀ j ≥ 1, (classCount n k_m (ω j) : ℝ) ≤
          K * ((1 - (β : ℝ)) * max b 0 * B) ^ j} := by
  have hinv0 : (Measure.dirac s₀) (invBound n k_m b)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_invBound n k_m b).compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hs₀)]
  have h0 : ∫⁻ s, (classCount n k_m s : ℝ≥0∞) ∂Measure.dirac s₀ ≤ ENNReal.ofReal K₀ := by
    rw [lintegral_dirac' _ (f := fun s : TaggedMmmState ↦ (classCount n k_m s : ℝ≥0∞))
        (Measurable.of_discrete.comp (measurable_classCount n k_m)),
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hlen
  refine (inhomMarkovChainLaw_tdG_bound_of_step_lintegral_le (Measure.dirac s₀)
    (fun j ↦ taggedMmmKernel β μ α ε f (k_m + j)) (classCount n k_m)
    (measurable_classCount n k_m) (invBound n k_m b) (measurableSet_invBound n k_m b) hinv0
    (fun j _ hs ↦ taggedMmmKernel_invBound_compl_eq_zero β μ α ε f n k_m j b hs)
    (mul_nonneg (sub_nonneg.mpr β.2.2) (le_max_right b 0)) hK₀ h0
    (fun j _ hs ↦ taggedMmmKernel_lintegral_classCount_le β μ α ε f n k_m j b hs) hB hK).trans_eq
    (congrArg (Measure.real _) (by ext ω; simp only [Set.mem_ofPred_eq, mul_pow, ← mul_assoc]))

end ClassCountsAndEnvelopes

end Papers.arxiv_2212_02631

end
