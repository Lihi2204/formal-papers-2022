module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2210_07306.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Phase Analysis of Dips in Feynman Checkers

This module formalizes the phase-analytic core of Fedor Kuyanov and Alexey Slizkov,
*"Feynman checkers: number-theoretic properties"* (`arXiv:2210.07306`, Section 5), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_07306.rhoDist`, `Papers.arxiv_2210_07306.rhoDist_eq_dist_addCircle`,
  `Papers.arxiv_2210_07306.TendstoMod`, `Papers.arxiv_2210_07306.IsDipSeq`,
  `Papers.arxiv_2210_07306.SatisfiesDipLim`, `Papers.arxiv_2210_07306.IsDipEps1`,
  `Papers.arxiv_2210_07306.IsDip`
- `Papers.arxiv_2210_07306.deltaMinus`, `Papers.arxiv_2210_07306.deltaPlus`,
  `Papers.arxiv_2210_07306.gammaSeq`, `Papers.arxiv_2210_07306.theta_taylor_bound`,
  `Papers.arxiv_2210_07306.dipVelocityFormula`, `Papers.arxiv_2210_07306.dispersionEnergy`
- `Papers.arxiv_2210_07306.tendsto_sin_theta_sub_zero_iff_gammaSeq`,
  `Papers.arxiv_2210_07306.tendsto_deltaMinus`,
  `Papers.arxiv_2210_07306.tendstoMod_deltaMinus_zero_iff`,
  `Papers.arxiv_2210_07306.exists_odd_isDipSeq_not_tendstoMod_deltaPlus`,
  `Papers.arxiv_2210_07306.exists_isDipSeq_not_tendstoMod_deltaPlus`,
  `Papers.arxiv_2210_07306.hasDerivAt_dispersionEnergy_dip`,
  `Papers.arxiv_2210_07306.exists_odd_dipVelocityFormula_gt`

## Source correspondence

- §5, Definition 2: `IsDipSeq`,
  `SatisfiesDipLim`, `IsDipEps1`, `IsDip`.
- §5, Theorem 5 & Remark 3: `dipVelocityFormula`, `dispersionEnergy`,
  `hasDerivAt_dispersionEnergy_dip`.
- §5, Lemma 2 trig step & Lemmas 3–4: `rhoDist_eq_dist_addCircle`, `tendstoMod_deltaMinus_zero_iff`,
  `exists_isDipSeq_not_tendstoMod_deltaPlus`, `exists_odd_dipVelocityFormula_gt`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_07306

open Asymptotics Filter

/-! ### Quotient metric `ρ_p` and `p`-modular convergence on `AddCircle p` -/

/-- Distance from `b - a` to the closest integer multiple of `p` in `ℝ`. -/
noncomputable def rhoDist (p a b : ℝ) : ℝ := ⨅ k : ℤ, |(b - a) - (k : ℝ) * p|

theorem rhoDist_def (p a b : ℝ) : rhoDist p a b = ⨅ k : ℤ, |(b - a) - (k : ℝ) * p| := by rfl

/-- Nonnegativity of the modular distance `rhoDist p a b`. -/
theorem rhoDist_nonneg (p a b : ℝ) : 0 ≤ rhoDist p a b := Real.iInf_nonneg fun _ ↦ abs_nonneg _

/-- Upper bound `rhoDist p a b ≤ |(b - a) - k * p|` for every integer `k`. -/
theorem rhoDist_le_abs_sub_mul (p a b : ℝ) (k : ℤ) : rhoDist p a b ≤ |(b - a) - (k : ℝ) * p| :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _⟩ k

/-- Identification of `rhoDist p a b` with the canonical quotient metric on `AddCircle p`. -/
theorem rhoDist_eq_dist_addCircle (p : ℝ) [Fact (0 < p)] (a b : ℝ) :
    rhoDist p a b = dist (a : AddCircle p) (b : AddCircle p) := by
  have hp : 0 < p := Fact.out
  rw [dist_comm, dist_eq_norm, ← QuotientAddGroup.mk_sub, rhoDist_def]
  refine le_antisymm ?_ (le_ciInf fun k ↦ ?_)
  · rw [AddCircle.norm_eq' p hp, show p * |p⁻¹ * (b - a) - (round (p⁻¹ * (b - a)) : ℝ)| =
        |(b - a) - (round (p⁻¹ * (b - a)) : ℝ) * p| by
      rw [← abs_of_pos hp, ← abs_mul]; congr 1; rw [abs_of_pos hp]; field_simp [hp.ne']]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _⟩ (round (p⁻¹ * (b - a)))
  · rw [← show (((b - a) - (k : ℝ) * p : ℝ) : AddCircle p) = ((b - a : ℝ) : AddCircle p) by
      rw [QuotientAddGroup.mk_sub, sub_eq_self, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm

/-- Convergence of a real sequence `u` to `c` modulo `p` in `AddCircle p`. -/
def TendstoMod (p : ℝ) (u : ℕ → ℝ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun n ↦ (u n : AddCircle p)) Filter.atTop (nhds (c : AddCircle p))

theorem tendstoMod_def (p : ℝ) (u : ℕ → ℝ) (c : ℝ) : TendstoMod p u c ↔
    Filter.Tendsto (fun n ↦ (u n : AddCircle p)) Filter.atTop (nhds (c : AddCircle p)) := by rfl

/-- Equivalence between `TendstoMod p u c` and convergence `rhoDist p c (u n) → 0`. -/
theorem tendstoMod_iff_rhoDist_tendsto_zero {p : ℝ} (hp : 0 < p) {u : ℕ → ℝ} {c : ℝ} :
    TendstoMod p u c ↔ Filter.Tendsto (fun n ↦ rhoDist p c (u n)) Filter.atTop (nhds 0) := by
  have : Fact (0 < p) := ⟨hp⟩
  rw [tendstoMod_def, tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_comm _ (c : AddCircle p), ← rhoDist_eq_dist_addCircle p]

/-- Closure of `TendstoMod p` under pointwise addition. -/
theorem TendstoMod.add {p : ℝ} {u₁ u₂ : ℕ → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoMod p u₁ c₁) (h₂ : TendstoMod p u₂ c₂) :
    TendstoMod p (fun n ↦ u₁ n + u₂ n) (c₁ + c₂) := by
  rw [tendstoMod_def] at h₁ h₂ ⊢; simpa only [QuotientAddGroup.mk_add] using h₁.add h₂

/-- Closure of `TendstoMod p` under pointwise subtraction. -/
theorem TendstoMod.sub {p : ℝ} {u₁ u₂ : ℕ → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoMod p u₁ c₁) (h₂ : TendstoMod p u₂ c₂) :
    TendstoMod p (fun n ↦ u₁ n - u₂ n) (c₁ - c₂) := by
  rw [tendstoMod_def] at h₁ h₂ ⊢; simpa only [QuotientAddGroup.mk_sub] using h₁.sub h₂

private lemma tendstoMod_zero_iff_of_tendsto {p : ℝ} (hp : 0 < p) {u : ℕ → ℝ} {L : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds L)) :
    TendstoMod p u 0 ↔ ∃ k : ℤ, L = (k : ℝ) * p := by
  have : Fact (0 < p) := ⟨hp⟩
  have hcont : Filter.Tendsto (fun n ↦ rhoDist p 0 (u n)) Filter.atTop (nhds (rhoDist p 0 L)) := by
    simp_rw [rhoDist_eq_dist_addCircle p]
    exact tendsto_const_nhds.dist (continuous_quotient_mk'.continuousAt.tendsto.comp hu)
  rw [tendstoMod_iff_rhoDist_tendsto_zero hp]
  refine ⟨fun h0 ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have heq : rhoDist p 0 L = 0 := tendsto_nhds_unique hcont h0
    rw [rhoDist_eq_dist_addCircle p, dist_comm, QuotientAddGroup.mk_zero, dist_zero_right,
      AddCircle.norm_eq, abs_eq_zero, sub_eq_zero] at heq
    exact ⟨round (p⁻¹ * L), heq⟩
  · subst hk
    rwa [show rhoDist p 0 ((k : ℝ) * p) = 0 from le_antisymm
      (by simpa using rhoDist_le_abs_sub_mul p 0 ((k : ℝ) * p) k) (rhoDist_nonneg _ _ _)] at hcont

/-! ### Dips of order `T`, phase difference sequences, and trigonometric equivalence -/

/-- Condition that an integer sequence `x_t` satisfies `x_t - v t = o(t^w)` as `t → ∞`. -/
def IsDipSeq (w v : ℝ) (xSeq : ℕ → ℤ) : Prop :=
  (fun t : ℕ ↦ (xSeq t : ℝ) - v * (t : ℝ)) =o[Filter.atTop] (fun t : ℕ ↦ (t : ℝ) ^ w)

theorem isDipSeq_def (w v : ℝ) (xSeq : ℕ → ℤ) : IsDipSeq w v xSeq ↔
    (fun t : ℕ ↦ (xSeq t : ℝ) - v * (t : ℝ)) =o[Filter.atTop] (fun t : ℕ ↦ (t : ℝ) ^ w) := by rfl

@[simp, grind =]
theorem isDipSeq_iff (w v : ℝ) (xSeq : ℕ → ℤ) : IsDipSeq w v xSeq ↔
    (fun t : ℕ ↦ (xSeq t : ℝ) - v * (t : ℝ)) =o[Filter.atTop] (fun t : ℕ ↦ (t : ℝ) ^ w) := by rfl

private lemma isLittleO_rpow_of_abs_le {w C : ℝ} (hw : 0 < w) {f : ℕ → ℝ}
    (hf : ∀ t : ℕ, |f t| ≤ C) : f =o[Filter.atTop] (fun t : ℕ ↦ (t : ℝ) ^ w) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with t ht ht0
    exact absurd ht0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) w).ne'),
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using ((tendsto_rpow_neg_atTop hw).comp tendsto_natCast_atTop_atTop).const_mul |C|)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hrpow_pos : 0 < (t : ℝ) ^ w := Real.rpow_pos_of_pos ht_pos w
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hrpow_pos, Real.rpow_neg ht_pos.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((hf t).trans (le_abs_self C)) hrpow_pos.le

/-- Adding an integer constant preserves `IsDipSeq w v` when `0 < w`. -/
theorem IsDipSeq.add_const {w v : ℝ} (hw : 0 < w) {xSeq : ℕ → ℤ} (hx : IsDipSeq w v xSeq)
    (c : ℤ) : IsDipSeq w v (fun t ↦ xSeq t + c) :=
  (hx.add (isLittleO_rpow_of_abs_le hw (f := fun _ ↦ (c : ℝ)) fun _ ↦ le_rfl)).congr'
    (Eventually.of_forall fun _ ↦ by push_cast; ring) EventuallyEq.rfl

/-- Subtracting an integer constant preserves `IsDipSeq w v` when `0 < w`. -/
theorem IsDipSeq.sub_const {w v : ℝ} (hw : 0 < w) {xSeq : ℕ → ℤ} (hx : IsDipSeq w v xSeq)
    (c : ℤ) : IsDipSeq w v (fun t ↦ xSeq t - c) := by
  simpa [sub_eq_add_neg] using hx.add_const hw (-c)

/-- Any integer sequence `x_t` with `x_t - v t = o(t^w)` for `w < 1` satisfies `x_t / t → v`. -/
theorem IsDipSeq.tendsto_div {w v : ℝ} (hw : w < 1) {xSeq : ℕ → ℤ} (hx : IsDipSeq w v xSeq) :
    Filter.Tendsto (fun t : ℕ ↦ (xSeq t : ℝ) / (t : ℝ)) Filter.atTop (nhds v) := by
  have h1 := (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with t ht ht0
    exact absurd ht0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) w).ne')).mp hx
  have h2 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - w)).comp tendsto_natCast_atTop_atTop
  refine (show Filter.Tendsto (fun t : ℕ ↦ v + (((xSeq t : ℝ) - v * (t : ℝ)) / (t : ℝ) ^ w) *
      (t : ℝ) ^ (-(1 - w))) Filter.atTop (nhds v) by
    simpa using tendsto_const_nhds.add (h1.mul h2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, div_div, ← Real.rpow_add ht_pos, add_sub_cancel,
    Real.rpow_one]
  field_simp [ht_pos.ne']; ring

/-- Oscillation decay `ã_1(x_t, t, m, 1) - ã_1(x_t - 2T, t, m, 1) = o(t^d)` as `t → ∞`. -/
def SatisfiesDipLim (d m : ℝ) (T : ℕ) (xSeq : ℕ → ℤ) : Prop :=
  (fun t : ℕ ↦ tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
    tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1) =o[Filter.atTop]
    (fun t : ℕ ↦ (t : ℝ) ^ d)

theorem satisfiesDipLim_def (d m : ℝ) (T : ℕ) (xSeq : ℕ → ℤ) : SatisfiesDipLim d m T xSeq ↔
    (fun t : ℕ ↦ tildeA1 (xSeq t : ℝ) (t : ℝ) m 1 -
      tildeA1 ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1) =o[Filter.atTop]
        (fun t : ℕ ↦ (t : ℝ) ^ d) := by rfl

/-- Dip of order `T` of `ã_1(x, t, m, 1)` with width exponent `w` and depth exponent `d`. -/
def IsDipEps1 (w d m : ℝ) (T : ℕ) (v : ℝ) : Prop :=
  0 < T ∧ v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)) ∧
    ∀ xSeq : ℕ → ℤ, IsDipSeq w v xSeq → SatisfiesDipLim d m T xSeq

theorem isDipEps1_def (w d m : ℝ) (T : ℕ) (v : ℝ) : IsDipEps1 w d m T v ↔
    0 < T ∧ v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)) ∧
      ∀ xSeq : ℕ → ℤ, IsDipSeq w v xSeq → SatisfiesDipLim d m T xSeq := by rfl

/-- Dip of order `T` of `ã_1(x, t, m, ε)` defined via rescaling to `m * ε` at step `1`. -/
def IsDip (w d m ε : ℝ) (T : ℕ) (v : ℝ) : Prop := IsDipEps1 w d (m * ε) T v

theorem isDip_def (w d m ε : ℝ) (T : ℕ) (v : ℝ) :
    IsDip w d m ε T v ↔ IsDipEps1 w d (m * ε) T v := by rfl

@[simp, grind =]
theorem isDip_eps_one (w d m : ℝ) (T : ℕ) (v : ℝ) :
    IsDip w d m 1 T v ↔ IsDipEps1 w d m T v := by simp [IsDip]

/-- Phase difference sequence `δ_t^-(x_t) := θ(x_t, t, m, 1) - θ(x_t - 2T, t, m, 1)`. -/
noncomputable def deltaMinus (m : ℝ) (T : ℕ) (xSeq : ℕ → ℤ) (t : ℕ) : ℝ :=
  theta (xSeq t : ℝ) (t : ℝ) m 1 - theta ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1

theorem deltaMinus_def (m : ℝ) (T : ℕ) (xSeq : ℕ → ℤ) (t : ℕ) : deltaMinus m T xSeq t =
    theta (xSeq t : ℝ) (t : ℝ) m 1 - theta ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1 := by rfl

/-- Phase sum sequence `δ_t^+(x_t) := θ(x_t, t, m, 1) + θ(x_t - 2T, t, m, 1)`. -/
noncomputable def deltaPlus (m : ℝ) (T : ℕ) (xSeq : ℕ → ℤ) (t : ℕ) : ℝ :=
  theta (xSeq t : ℝ) (t : ℝ) m 1 + theta ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1

theorem deltaPlus_def (m : ℝ) (T : ℕ) (xSeq : ℕ → ℤ) (t : ℕ) : deltaPlus m T xSeq t =
    theta (xSeq t : ℝ) (t : ℝ) m 1 + theta ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1 := by rfl

/-- Combined modular phase distance `γ_t(x_t) := min(ρ_{2π}(0, δ_t^-), ρ_{2π}(π, δ_t^+))`. -/
noncomputable def gammaSeq (m : ℝ) (T : ℕ) (xSeq : ℕ → ℤ) (t : ℕ) : ℝ :=
  min (rhoDist (2 * Real.pi) 0 (deltaMinus m T xSeq t))
    (rhoDist (2 * Real.pi) Real.pi (deltaPlus m T xSeq t))

theorem gammaSeq_def (m : ℝ) (T : ℕ) (xSeq : ℕ → ℤ) (t : ℕ) :
    gammaSeq m T xSeq t = min (rhoDist (2 * Real.pi) 0 (deltaMinus m T xSeq t))
      (rhoDist (2 * Real.pi) Real.pi (deltaPlus m T xSeq t)) := by rfl

/-- Two-sided Jordan bound comparing `|sin (u / 2)|` with `rhoDist (2 * π) 0 u`. -/
theorem abs_sin_half_bounds (u : ℝ) :
    rhoDist (2 * Real.pi) 0 u / Real.pi ≤ |Real.sin (u / 2)| ∧
      |Real.sin (u / 2)| ≤ rhoDist (2 * Real.pi) 0 u / 2 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let k : ℤ := round ((2 * Real.pi)⁻¹ * u)
  let r : ℝ := u - (k : ℝ) * (2 * Real.pi)
  have hrho : rhoDist (2 * Real.pi) 0 u = |r| := by
    rw [rhoDist_eq_dist_addCircle (2 * Real.pi), dist_comm, QuotientAddGroup.mk_zero,
      dist_zero_right, AddCircle.norm_eq]
  have hsin_eq : |Real.sin (u / 2)| = |Real.sin (r / 2)| := by
    rw [show u / 2 = r / 2 + (k : ℝ) * Real.pi by simp [r]; ring, Real.sin_add_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hrho, hsin_eq]
  refine ⟨?_, (Real.abs_sin_le_abs (x := r / 2)).trans_eq (by rw [abs_div, abs_two])⟩
  have hr_le : |r| ≤ Real.pi := by
    have hle := AddCircle.norm_le_half_period (2 * Real.pi) (by positivity)
      (x := (u : AddCircle (2 * Real.pi)))
    rw [AddCircle.norm_eq, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)] at hle
    linarith [show |u - ↑(round ((2 * Real.pi)⁻¹ * u)) * (2 * Real.pi)| = |r| from rfl]
  have hsin_abs : |Real.sin (r / 2)| = Real.sin (|r| / 2) := by
    rcases le_total 0 r with hr0 | hr0 <;> [rw [abs_of_nonneg hr0] at hr_le ⊢;
      (rw [abs_of_nonpos hr0] at hr_le ⊢; rw [show r / 2 = -(-r / 2) by ring, Real.sin_neg,
        abs_neg])] <;>
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [hsin_abs]
  linarith [Real.mul_le_sin (x := |r| / 2) (by positivity) (by linarith),
    show 2 / Real.pi * (|r| / 2) = |r| / Real.pi by ring]

/-- Equivalence between `sin θ(x_t, t, m, 1) - sin θ(x_t - 2T, t, m, 1) → 0` and `γ_t(x_t) → 0`. -/
theorem tendsto_sin_theta_sub_zero_iff_gammaSeq (m : ℝ) (T : ℕ) (xSeq : ℕ → ℤ) :
    Filter.Tendsto (fun t : ℕ ↦ Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1) -
      Real.sin (theta ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (gammaSeq m T xSeq) Filter.atTop (nhds 0) := by
  let diffSin : ℕ → ℝ := fun t ↦ Real.sin (theta (xSeq t : ℝ) (t : ℝ) m 1) -
    Real.sin (theta ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1)
  have hpoint : ∀ t : ℕ, 0 ≤ gammaSeq m T xSeq t ∧
      2 / Real.pi ^ 2 * (gammaSeq m T xSeq t) ^ 2 ≤ |diffSin t| ∧
      |diffSin t| ≤ gammaSeq m T xSeq t := fun t ↦ by
    set α := theta (xSeq t : ℝ) (t : ℝ) m 1
    set β := theta ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ) (t : ℝ) m 1
    have htrig : Real.sin α - Real.sin β =
        -2 * Real.sin ((α - β) / 2) * Real.sin ((α + β - Real.pi) / 2) := by
      have hcos : Real.sin ((α + β - Real.pi) / 2) = -Real.cos ((α + β) / 2) := by
        rw [show (α + β - Real.pi) / 2 = (α + β) / 2 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
      calc Real.sin α - Real.sin β
          = Real.sin ((α + β) / 2 + (α - β) / 2) - Real.sin ((α + β) / 2 - (α - β) / 2) := by
              congr 1 <;> congr 1 <;> ring
        _ = 2 * Real.sin ((α - β) / 2) * Real.cos ((α + β) / 2) := by
              rw [Real.sin_add, Real.sin_sub]; ring
        _ = -2 * Real.sin ((α - β) / 2) * Real.sin ((α + β - Real.pi) / 2) := by rw [hcos]; ring
    have habs_s : |diffSin t| = 2 * |Real.sin (deltaMinus m T xSeq t / 2)| *
        |Real.sin ((deltaPlus m T xSeq t - Real.pi) / 2)| := by
      change |Real.sin α - Real.sin β| = _
      rw [htrig, abs_mul, abs_mul, abs_neg, abs_two]; rfl
    have hb1 := abs_sin_half_bounds (deltaMinus m T xSeq t)
    have hb2 := abs_sin_half_bounds (deltaPlus m T xSeq t - Real.pi)
    rw [show rhoDist (2 * Real.pi) 0 (deltaPlus m T xSeq t - Real.pi) =
        rhoDist (2 * Real.pi) Real.pi (deltaPlus m T xSeq t) by simp [rhoDist_def]] at hb2
    set a := rhoDist (2 * Real.pi) 0 (deltaMinus m T xSeq t)
    set b := rhoDist (2 * Real.pi) Real.pi (deltaPlus m T xSeq t)
    have hg0 : 0 ≤ min a b := le_min (rhoDist_nonneg _ _ _) (rhoDist_nonneg _ _ _)
    refine ⟨hg0, ?_, ?_⟩
    · rw [habs_s]
      have hga := (div_le_div_of_nonneg_right (min_le_left a b) Real.pi_pos.le).trans hb1.1
      have hgb := (div_le_div_of_nonneg_right (min_le_right a b) Real.pi_pos.le).trans hb2.1
      have hmul := mul_le_mul hga hgb (by positivity) (by positivity)
      calc 2 / Real.pi ^ 2 * (gammaSeq m T xSeq t) ^ 2
          = 2 * ((min a b / Real.pi) * (min a b / Real.pi)) := by rw [gammaSeq_def]; ring
        _ ≤ 2 * |Real.sin (deltaMinus m T xSeq t / 2)| *
              |Real.sin ((deltaPlus m T xSeq t - Real.pi) / 2)| := by linarith
    · rw [habs_s, gammaSeq_def]
      exact le_min
        (by nlinarith [hb1.2, Real.abs_sin_le_one ((deltaPlus m T xSeq t - Real.pi) / 2),
          abs_nonneg (Real.sin (deltaMinus m T xSeq t / 2))])
        (by nlinarith [hb2.2, Real.abs_sin_le_one (deltaMinus m T xSeq t / 2),
          abs_nonneg (Real.sin ((deltaPlus m T xSeq t - Real.pi) / 2))])
  change Filter.Tendsto diffSin Filter.atTop (nhds 0) ↔ _
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [Real.norm_eq_abs]
  refine ⟨fun hs ↦ ?_, fun hg ↦ squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ (hpoint t).2.2) hg⟩
  have hsq : Filter.Tendsto (fun t ↦ (gammaSeq m T xSeq t) ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
      (by simpa using hs.const_mul (Real.pi ^ 2 / 2))
    have hp := mul_le_mul_of_nonneg_left (hpoint t).2.1 (by positivity : 0 ≤ Real.pi ^ 2 / 2)
    rwa [show Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * (gammaSeq m T xSeq t) ^ 2) =
      (gammaSeq m T xSeq t) ^ 2 by field_simp [Real.pi_ne_zero]] at hp
  exact (show Filter.Tendsto (fun t ↦ Real.sqrt ((gammaSeq m T xSeq t) ^ 2))
      Filter.atTop (nhds 0) by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq).congr
      fun t ↦ Real.sqrt_sq (hpoint t).1

/-! ### Lagrangian Taylor expansion and `δ_t^-` convergence -/

private noncomputable def lagrangian (m u : ℝ) : ℝ :=
  Real.arcsin (m / Real.sqrt ((1 + m ^ 2) * (1 - u ^ 2))) -
    u * Real.arcsin (m * u / Real.sqrt (1 - u ^ 2))

private lemma arcsin_mem_Ioo_pi_div_two {y : ℝ} (hy : |y| < 1) :
    -(Real.pi / 2) < Real.arcsin y ∧ Real.arcsin y < Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hy
  exact ⟨Real.arcsin_neg_one ▸ Real.arcsin_lt_arcsin (by norm_num) h1 (by linarith),
    Real.arcsin_one ▸ Real.arcsin_lt_arcsin (by linarith) h2 (by norm_num)⟩

private lemma lagrangian_domain_aux {m u : ℝ} (hm : 0 < m)
    (hu : u ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2))) :
    0 < 1 - (1 + m ^ 2) * u ^ 2 ∧ 0 < 1 - u ^ 2 ∧
      |m / Real.sqrt ((1 + m ^ 2) * (1 - u ^ 2))| < 1 ∧ |m * u / Real.sqrt (1 - u ^ 2)| < 1 := by
  have hm1 : 0 < 1 + m ^ 2 := by positivity
  have hneg : -1 / Real.sqrt (1 + m ^ 2) = -(1 / Real.sqrt (1 + m ^ 2)) := neg_div _ _
  have habs_u : |u| < 1 / Real.sqrt (1 + m ^ 2) := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
  have hu_sq : u ^ 2 < 1 / (1 + m ^ 2) := by
    have hmul := mul_lt_mul'' habs_u habs_u (abs_nonneg u) (abs_nonneg u)
    rwa [← sq, sq_abs, ← sq, div_pow, one_pow, Real.sq_sqrt hm1.le] at hmul
  have h1m : 0 < 1 - (1 + m ^ 2) * u ^ 2 := by linarith [(lt_div_iff₀' hm1).mp hu_sq]
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [sq_nonneg m, sq_nonneg u]
  have hf1_sq : (m / Real.sqrt ((1 + m ^ 2) * (1 - u ^ 2))) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]; nlinarith
  have hf2_sq : (m * u / Real.sqrt (1 - u ^ 2)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt h1u.le, div_lt_one h1u]; nlinarith
  exact ⟨h1m, h1u, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

private lemma hasDerivAt_momentum_term {m u : ℝ} (hm : 0 < m)
    (hu : u ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2))) :
    HasDerivAt (fun w ↦ Real.arcsin (m * w / Real.sqrt (1 - w ^ 2)))
      (m / ((1 - u ^ 2) * Real.sqrt (1 - (1 + m ^ 2) * u ^ 2))) u := by
  obtain ⟨h1m, h1u, _, hf2⟩ := lagrangian_domain_aux hm hu
  have hsq : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-2 * u) u :=
    ((hasDerivAt_pow 2 u).const_sub 1).congr_deriv (by ring)
  have hquot := (((hasDerivAt_id u).const_mul m).congr_deriv (mul_one m)).div
    (hsq.sqrt h1u.ne') (Real.sqrt_pos.mpr h1u).ne'
  have hf2_lt := abs_lt.mp hf2
  refine ((Real.hasDerivAt_arcsin hf2_lt.1.ne' hf2_lt.2.ne).comp u hquot).congr_deriv ?_
  rw [show Real.sqrt (1 - (m * u / Real.sqrt (1 - u ^ 2)) ^ 2) =
      Real.sqrt (1 - (1 + m ^ 2) * u ^ 2) / Real.sqrt (1 - u ^ 2) by
    rw [show 1 - (m * u / Real.sqrt (1 - u ^ 2)) ^ 2 = (1 - (1 + m ^ 2) * u ^ 2) / (1 - u ^ 2) by
      rw [div_pow, Real.sq_sqrt h1u.le]; field_simp [h1u.ne']; ring, Real.sqrt_div h1m.le],
    Real.sq_sqrt h1u.le]
  simp only [id_eq]
  field_simp [(Real.sqrt_pos.mpr h1u).ne', (Real.sqrt_pos.mpr h1m).ne', h1u.ne']
  rw [Real.sq_sqrt h1u.le]; ring

private lemma hasDerivAt_lagrangian {m u : ℝ} (hm : 0 < m)
    (hu : u ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2))) :
    HasDerivAt (lagrangian m) (-Real.arcsin (m * u / Real.sqrt (1 - u ^ 2))) u := by
  obtain ⟨h1m, h1u, hf1, _⟩ := lagrangian_domain_aux hm hu
  have hm1 : 0 < 1 + m ^ 2 := by positivity
  have hprod_pos : 0 < (1 + m ^ 2) * (1 - u ^ 2) := mul_pos hm1 h1u
  have hpoly : HasDerivAt (fun w : ℝ ↦ (1 + m ^ 2) * (1 - w ^ 2)) ((1 + m ^ 2) * (-2 * u)) u :=
    (((hasDerivAt_pow 2 u).const_sub 1).congr_deriv (by ring)).const_mul (1 + m ^ 2)
  have hquot1 := (hasDerivAt_const u m).div (hpoly.sqrt hprod_pos.ne')
    (Real.sqrt_pos.mpr hprod_pos).ne'
  have hf1_lt := abs_lt.mp hf1
  refine (((Real.hasDerivAt_arcsin hf1_lt.1.ne' hf1_lt.2.ne).comp u hquot1).sub
    ((hasDerivAt_id u).mul (hasDerivAt_momentum_term hm hu))).congr_deriv ?_
  rw [show Real.sqrt (1 - (m / Real.sqrt ((1 + m ^ 2) * (1 - u ^ 2))) ^ 2) =
      Real.sqrt (1 - (1 + m ^ 2) * u ^ 2) / Real.sqrt ((1 + m ^ 2) * (1 - u ^ 2)) by
    rw [show 1 - (m / Real.sqrt ((1 + m ^ 2) * (1 - u ^ 2))) ^ 2 =
        (1 - (1 + m ^ 2) * u ^ 2) / ((1 + m ^ 2) * (1 - u ^ 2)) by
      rw [div_pow, Real.sq_sqrt hprod_pos.le]; field_simp [hprod_pos.ne']; ring,
      Real.sqrt_div h1m.le], Real.sq_sqrt hprod_pos.le]
  simp only [id_eq, one_mul, zero_mul, zero_sub]
  have hcancel : 1 / (Real.sqrt (1 - (1 + m ^ 2) * u ^ 2) / Real.sqrt ((1 + m ^ 2) * (1 - u ^ 2))) *
      (-(m * ((1 + m ^ 2) * (-2 * u) / (2 * Real.sqrt ((1 + m ^ 2) * (1 - u ^ 2))))) /
        ((1 + m ^ 2) * (1 - u ^ 2))) =
      u * (m / ((1 - u ^ 2) * Real.sqrt (1 - (1 + m ^ 2) * u ^ 2))) := by
    field_simp [(Real.sqrt_pos.mpr hprod_pos).ne', (Real.sqrt_pos.mpr h1m).ne', hm1.ne', h1u.ne']
  linarith

/-- Quadratic Taylor approximation bound for `θ(x, t, m, 1)` near `x / t = v` on compact subsets
`[-1 / √(1 + m^2) + δ_v, 1 / √(1 + m^2) - δ_v]`. -/
theorem theta_taylor_bound {m δv v x t : ℝ} (hm : 0 < m) (hδ : 0 < δv)
    (hv : |v| ≤ 1 / Real.sqrt (1 + m ^ 2) - δv) (ht : 0 < t)
    (hx : |x / t| ≤ 1 / Real.sqrt (1 + m ^ 2) - δv) :
    |theta x t m 1 - (theta (v * t) t m 1 -
        t * (x / t - v) * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2)))| ≤
      (m / ((1 - (1 / Real.sqrt (1 + m ^ 2) - δv) ^ 2) *
        Real.sqrt (1 - (1 + m ^ 2) * (1 / Real.sqrt (1 + m ^ 2) - δv) ^ 2))) *
        (t * (x / t - v) ^ 2) := by
  set r := 1 / Real.sqrt (1 + m ^ 2) - δv; set u := x / t
  have hr0 : 0 ≤ r := (abs_nonneg v).trans hv
  have hneg_inv : -1 / Real.sqrt (1 + m ^ 2) = -(1 / Real.sqrt (1 + m ^ 2)) := neg_div _ _
  have hr_mem : Set.Icc (-r) r ⊆
      Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)) :=
    fun w hw ↦ ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨hr1, hr2, _, _⟩ := lagrangian_domain_aux hm (hr_mem ⟨by linarith, le_rfl⟩)
  set C := m / ((1 - r ^ 2) * Real.sqrt (1 - (1 + m ^ 2) * r ^ 2))
  have hC0 : 0 ≤ C := by positivity
  let f : ℝ → ℝ := fun w ↦ Real.arcsin (m * w / Real.sqrt (1 - w ^ 2))
  have hlip_f : ∀ w ∈ Set.Icc (-r) r, ‖f w - f v‖ ≤ C * ‖w - v‖ := fun w hw ↦
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hasDerivAt_momentum_term hm (hr_mem hz)).hasDerivWithinAt)
      (fun z hz ↦ by
        have hz_sq : z ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hr0, abs_le])
        obtain ⟨hz1, hz2, _, _⟩ := lagrangian_domain_aux hm (hr_mem hz)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left hm.le (by positivity)
          (mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by nlinarith)) (by positivity) hz2.le))
      (convex_Icc (-r) r) (abs_le.mp hv) hw
  let R : ℝ → ℝ := fun w ↦ lagrangian m w - lagrangian m v + (w - v) * f v
  have hseg_sub : segment ℝ v u ⊆ Set.Icc (-r) r :=
    (convex_Icc (-r) r).segment_subset (abs_le.mp hv) (abs_le.mp hx)
  have hderiv_R : ∀ w ∈ segment ℝ v u, HasDerivWithinAt R (-f w + f v) (segment ℝ v u) w :=
    fun w hw ↦ (((hasDerivAt_lagrangian hm (hr_mem (hseg_sub hw))).sub_const (lagrangian m v)).add
      (by simpa using ((hasDerivAt_id w).sub_const v).mul_const (f v))).hasDerivWithinAt
  have hbound_R : ∀ w ∈ segment ℝ v u, ‖-f w + f v‖ ≤ C * ‖u - v‖ := fun w hw ↦ by
    have hw_norm : ‖w - v‖ ≤ ‖u - v‖ := by
      rcases mem_segment_iff_div.mp hw with ⟨a, b, _, hb, hab, rfl⟩
      have h1 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
      rw [show (a / (a + b)) • v + (b / (a + b)) • u - v = (b / (a + b)) • (u - v) by
        simp only [smul_eq_mul]; linear_combination (v : ℝ) * h1,
        norm_smul, Real.norm_of_nonneg (div_nonneg hb hab.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hab).mpr (by linarith))
    exact ((show ‖-f w + f v‖ = ‖f w - f v‖ by rw [← norm_neg]; congr 1; ring).trans_le
      (hlip_f w (hseg_sub hw))).trans (mul_le_mul_of_nonneg_left hw_norm hC0)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_R hbound_R
    (convex_segment v u) (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)
  rw [show R v = 0 by simp [R], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    show C * |u - v| * |u - v| = C * (u - v) ^ 2 by rw [mul_assoc, ← sq, sq_abs]] at hmvt
  rw [show theta x t m 1 - (theta (v * t) t m 1 - t * (u - v) * f v) = t * R u by
    simp only [theta_def, lagrangian, R, f, u, div_one, mul_one, one_pow,
      mul_div_cancel_right₀ v ht.ne']; ring, abs_mul, abs_of_pos ht, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hmvt ht.le

private lemma tendsto_theta_sub_linear {m v : ℝ} (hm : 0 < m)
    (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)))
    {xSeq : ℕ → ℤ} (hx : IsDipSeq (1 / 2) v xSeq) :
    Filter.Tendsto (fun t : ℕ ↦ theta (xSeq t : ℝ) (t : ℝ) m 1 -
      (theta (v * (t : ℝ)) (t : ℝ) m 1 -
        ((xSeq t : ℝ) - v * (t : ℝ)) * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2))))
      Filter.atTop (nhds 0) := by
  have hneg : -1 / Real.sqrt (1 + m ^ 2) = -(1 / Real.sqrt (1 + m ^ 2)) := neg_div _ _
  have habs_v : |v| < 1 / Real.sqrt (1 + m ^ 2) := abs_lt.mpr ⟨by linarith [hv.1], hv.2⟩
  set δv := (1 / Real.sqrt (1 + m ^ 2) - |v|) / 2
  have hδ : 0 < δv := by dsimp only [δv]; linarith
  have hv_le : |v| ≤ 1 / Real.sqrt (1 + m ^ 2) - δv := by dsimp only [δv]; linarith
  set r := 1 / Real.sqrt (1 + m ^ 2) - δv
  set C := m / ((1 - r ^ 2) * Real.sqrt (1 - (1 + m ^ 2) * r ^ 2))
  have hev_x : ∀ᶠ t : ℕ in Filter.atTop, |(xSeq t : ℝ) / (t : ℝ)| ≤ r := by
    filter_upwards [(hx.tendsto_div (by norm_num)).eventually (Metric.ball_mem_nhds v hδ)] with t ht
    rw [Real.dist_eq, abs_lt] at ht; rw [abs_le]; dsimp only [r, δv] at ht ⊢
    exact ⟨by linarith [neg_le_abs v], by linarith [le_abs_self v]⟩
  have hquot0 := (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with t ht ht0
    exact absurd ht0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _).ne')).mp hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by have hp := (hquot0.pow 2).const_mul C; rwa [zero_pow two_ne_zero, mul_zero] at hp)
  filter_upwards [eventually_gt_atTop 0, hev_x] with t ht hxt
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hbound := theta_taylor_bound hm hδ hv_le ht_pos hxt
  rw [show (t : ℝ) * ((xSeq t : ℝ) / (t : ℝ) - v) = (xSeq t : ℝ) - v * (t : ℝ) by
      field_simp [ht_pos.ne'],
    show (t : ℝ) * ((xSeq t : ℝ) / (t : ℝ) - v) ^ 2 =
        (((xSeq t : ℝ) - v * (t : ℝ)) / (t : ℝ) ^ (1 / 2 : ℝ)) ^ 2 by
      rw [div_pow, ← Real.rpow_natCast ((t : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      field_simp [ht_pos.ne']] at hbound
  rw [Real.norm_eq_abs]; simpa only [mul_assoc] using hbound

/-- Formula `sin(π k / T) / √(m^2 ε^2 + sin^2(π k / T))` for dip velocities of order `T`. -/
noncomputable def dipVelocityFormula (m ε : ℝ) (T : ℕ) (k : ℤ) : ℝ :=
  Real.sin (Real.pi * (k : ℝ) / (T : ℝ)) /
    Real.sqrt (m ^ 2 * ε ^ 2 + Real.sin (Real.pi * (k : ℝ) / (T : ℝ)) ^ 2)

theorem dipVelocityFormula_def (m ε : ℝ) (T : ℕ) (k : ℤ) :
    dipVelocityFormula m ε T k = Real.sin (Real.pi * (k : ℝ) / (T : ℝ)) /
      Real.sqrt (m ^ 2 * ε ^ 2 + Real.sin (Real.pi * (k : ℝ) / (T : ℝ)) ^ 2) := by rfl

@[simp, grind =]
theorem dipVelocityFormula_eps_scaling (m ε : ℝ) (T : ℕ) (k : ℤ) :
    dipVelocityFormula (m * ε) 1 T k = dipVelocityFormula m ε T k := by
  simp [dipVelocityFormula_def, mul_pow]

private lemma sin_div_sqrt_props {m θ : ℝ} (hm : 0 < m)
    (hθ1 : -(Real.pi / 2) < θ) (hθ2 : θ < Real.pi / 2) :
    let v := Real.sin θ / Real.sqrt (m ^ 2 + Real.sin θ ^ 2)
    v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)) ∧
      Real.arcsin (m * v / Real.sqrt (1 - v ^ 2)) = θ := by
  set s := Real.sin θ; intro v
  have hs1 : -1 < s := (show (-1 : ℝ) = Real.sin (-(Real.pi / 2)) by
    rw [Real.sin_neg, Real.sin_pi_div_two]) ▸
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hθ2.le hθ1
  have hs2 : s < 1 := Real.sin_pi_div_two ▸
    Real.sin_lt_sin_of_lt_of_le_pi_div_two hθ1.le le_rfl hθ2
  have hs_sq : s ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < m ^ 2 + s ^ 2 := by positivity
  have hv_sq : v ^ 2 < (1 / Real.sqrt (1 + m ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hden_pos.le, Real.sq_sqrt (by positivity),
      div_lt_div_iff₀ hden_pos (by positivity)]; nlinarith [sq_pos_of_pos hm]
  have habs := abs_lt.mp (abs_lt_of_sq_lt_sq hv_sq (by positivity))
  have hneg : -1 / Real.sqrt (1 + m ^ 2) = -(1 / Real.sqrt (1 + m ^ 2)) := neg_div _ _
  have h1v_eq : 1 - v ^ 2 = m ^ 2 / (m ^ 2 + s ^ 2) := by
    simp only [v, div_pow, Real.sq_sqrt hden_pos.le]; field_simp [hden_pos.ne']; ring
  have hg_eq : m * v / Real.sqrt (1 - v ^ 2) = s := by
    simp only [v, h1v_eq, Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le]
    field_simp [hm.ne', (Real.sqrt_pos.mpr hden_pos).ne']
  exact ⟨⟨by linarith [habs.1], habs.2⟩, hg_eq.symm ▸ Real.arcsin_sin hθ1.le hθ2.le⟩

private lemma pi_mul_div_mem_Ioo {T : ℕ} (hT : 0 < T) {k : ℤ}
    (hk1 : -(T : ℝ) / 2 < (k : ℝ)) (hk2 : (k : ℝ) < (T : ℝ) / 2) :
    -(Real.pi / 2) < Real.pi * (k : ℝ) / (T : ℝ) ∧
      Real.pi * (k : ℝ) / (T : ℝ) < Real.pi / 2 := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  exact ⟨by rw [show -(Real.pi / 2) = Real.pi * (-(T : ℝ) / 2) / (T : ℝ) by field_simp [hT_pos.ne']]
            exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hk1 Real.pi_pos) hT_pos,
    by rw [show Real.pi / 2 = Real.pi * ((T : ℝ) / 2) / (T : ℝ) by field_simp [hT_pos.ne']]
       exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hk2 Real.pi_pos) hT_pos⟩

/-- Every velocity given by `dipVelocityFormula m ε T k` with `0 < m`, `0 < ε`, `0 < T`, and
`-T / 2 < k < T / 2` lies strictly inside `(-1 / √(1 + m^2 ε^2), 1 / √(1 + m^2 ε^2))`. -/
theorem dipVelocityFormula_mem_Ioo {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    {k : ℤ} (hk1 : -(T : ℝ) / 2 < (k : ℝ)) (hk2 : (k : ℝ) < (T : ℝ) / 2) :
    dipVelocityFormula m ε T k ∈
      Set.Ioo (-1 / Real.sqrt (1 + m ^ 2 * ε ^ 2)) (1 / Real.sqrt (1 + m ^ 2 * ε ^ 2)) := by
  obtain ⟨hθ1, hθ2⟩ := pi_mul_div_mem_Ioo hT hk1 hk2
  simpa [dipVelocityFormula_def, mul_pow] using (sin_div_sqrt_props (mul_pos hm hε) hθ1 hθ2).1

/-- Convergence `δ_t^-(x_t) → -2 T arcsin (m v / √(1 - v^2))` when `x_t - v t = o(t^(1/2))`. -/
theorem tendsto_deltaMinus {m v : ℝ} (hm : 0 < m)
    (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2))) (T : ℕ)
    {xSeq : ℕ → ℤ} (hx : IsDipSeq (1 / 2) v xSeq) :
    Filter.Tendsto (deltaMinus m T xSeq) Filter.atTop
      (nhds (-2 * (T : ℝ) * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2)))) := by
  have hlim := ((tendsto_theta_sub_linear hm hv hx).sub
    (tendsto_theta_sub_linear hm hv (hx.sub_const (by norm_num) (2 * (T : ℤ))))).add
      (tendsto_const_nhds (x := -2 * (T : ℝ) * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2))))
  rw [sub_self, zero_add] at hlim
  exact hlim.congr fun t ↦ by rw [deltaMinus_def]; push_cast; ring

/-- Characterization of modular convergence `δ_t^-(x_t) \xrightarrow{2π} 0` by the dip velocity
formula `v = sin(π k / T) / √(m^2 + sin^2(π k / T))` for `-T / 2 < k < T / 2`. -/
theorem tendstoMod_deltaMinus_zero_iff {m v : ℝ} (hm : 0 < m)
    (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)))
    {T : ℕ} (hT : 0 < T) {xSeq : ℕ → ℤ} (hx : IsDipSeq (1 / 2) v xSeq) :
    TendstoMod (2 * Real.pi) (deltaMinus m T xSeq) 0 ↔
      ∃ k : ℤ, -(T : ℝ) / 2 < (k : ℝ) ∧ (k : ℝ) < (T : ℝ) / 2 ∧
        v = dipVelocityFormula m 1 T k := by
  rw [tendstoMod_zero_iff_of_tendsto (by positivity) (tendsto_deltaMinus hm hv T hx)]
  obtain ⟨_, h1v, _, hg_abs⟩ := lagrangian_domain_aux hm hv
  set g := m * v / Real.sqrt (1 - v ^ 2)
  obtain ⟨ha1, ha2⟩ := arcsin_mem_Ioo_pi_div_two hg_abs
  have hg_lt := abs_lt.mp hg_abs
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    refine ⟨-j, by push_cast; nlinarith [Real.pi_pos, hT_pos],
      by push_cast; nlinarith [Real.pi_pos, hT_pos], ?_⟩
    rw [dipVelocityFormula_def, one_pow, mul_one,
      show Real.pi * ((-j : ℤ) : ℝ) / (T : ℝ) = Real.arcsin g by
        push_cast; field_simp [hT_pos.ne']; linarith,
      Real.sin_arcsin hg_lt.1.le hg_lt.2.le,
      show m ^ 2 + g ^ 2 = m ^ 2 / (1 - v ^ 2) by
        simp only [g, div_pow, Real.sq_sqrt h1v.le]; field_simp [h1v.ne']; ring,
      Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le]
    simp only [g]; field_simp [hm.ne', (Real.sqrt_pos.mpr h1v).ne']
  · rintro ⟨k, hk1, hk2, rfl⟩
    obtain ⟨hθ1, hθ2⟩ := pi_mul_div_mem_Ioo hT hk1 hk2
    have harcsin : Real.arcsin g = Real.pi * (k : ℝ) / (T : ℝ) := by
      simpa [g, dipVelocityFormula_def] using (sin_div_sqrt_props hm hθ1 hθ2).2
    exact ⟨-k, by rw [harcsin, Int.cast_neg]; field_simp [hT_pos.ne']⟩

/-! ### Asymptotic expansion and non-convergence of `δ_t^+` modulo `2π` -/

/-- Asymptotic expansion `δ_t^+(x_t) = 2 θ(v t, t, m, 1) + (2 v t - x_t - x'_t) arcsin(...) + o(1)`
when `x_t - v t = o(t^(1/2))`. -/
theorem tendsto_deltaPlus_sub_linear {m v : ℝ} (hm : 0 < m)
    (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2))) (T : ℕ)
    {xSeq : ℕ → ℤ} (hx : IsDipSeq (1 / 2) v xSeq) :
    Filter.Tendsto (fun t : ℕ ↦ deltaPlus m T xSeq t -
      (2 * theta (v * (t : ℝ)) (t : ℝ) m 1 +
        (2 * v * (t : ℝ) - (xSeq t : ℝ) - ((xSeq t - 2 * (T : ℤ) : ℤ) : ℝ)) *
          Real.arcsin (m * v / Real.sqrt (1 - v ^ 2)))) Filter.atTop (nhds 0) := by
  have hsum := (tendsto_theta_sub_linear hm hv hx).add
    (tendsto_theta_sub_linear hm hv (hx.sub_const (by norm_num) (2 * (T : ℤ))))
  rw [add_zero] at hsum; exact hsum.congr fun t ↦ by rw [deltaPlus_def]; ring

/-- Parity-refined existence of a dip-width sequence `x_t` with `x_t + t` odd for all `t` such that
`δ_t^+(x_t)` fails to converge to `c` modulo `2π`. -/
theorem exists_odd_isDipSeq_not_tendstoMod_deltaPlus (T : ℕ) {m : ℝ} (hm : 0 < m)
    {v : ℝ} (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2))) (c : ℝ) :
    ∃ xSeq : ℕ → ℤ, (∀ t : ℕ, Odd (xSeq t + (t : ℤ))) ∧
      IsDipSeq (1 / 2) v xSeq ∧ ¬ TendstoMod (2 * Real.pi) (deltaPlus m T xSeq) c := by
  let ySeq : ℕ → ℤ := fun t ↦
    if (⌊v * (t : ℝ)⌋ + (t : ℤ)) % 2 = 1 then ⌊v * (t : ℝ)⌋ else ⌊v * (t : ℝ)⌋ + 1
  let zSeq : ℕ → ℤ := fun t ↦ ySeq t + 2
  have hy_odd : ∀ t : ℕ, Odd (ySeq t + (t : ℤ)) := fun t ↦ by
    dsimp only [ySeq]; split_ifs with hmod <;> rw [Int.odd_iff] <;> omega
  have hz_odd : ∀ t : ℕ, Odd (zSeq t + (t : ℤ)) := fun t ↦ by
    obtain ⟨k, hk⟩ := hy_odd t; exact ⟨k + 1, by dsimp [zSeq]; omega⟩
  have hy_bound : ∀ t : ℕ, |(ySeq t : ℝ) - v * (t : ℝ)| ≤ 1 := fun t ↦ by
    have hfl1 := Int.sub_one_lt_floor (v * (t : ℝ)); have hfl2 := Int.floor_le (v * (t : ℝ))
    dsimp only [ySeq]; split_ifs <;> push_cast <;> rw [abs_le] <;> exact ⟨by linarith, by linarith⟩
  have hz_bound : ∀ t : ℕ, |(zSeq t : ℝ) - v * (t : ℝ)| ≤ 3 := fun t ↦ by
    have hy := abs_le.mp (hy_bound t); dsimp only [zSeq]; push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy_dip : IsDipSeq (1 / 2) v ySeq := isLittleO_rpow_of_abs_le (by norm_num) hy_bound
  have hz_dip : IsDipSeq (1 / 2) v zSeq := isLittleO_rpow_of_abs_le (by norm_num) hz_bound
  by_contra h_all; push Not at h_all
  have hy_mod := h_all ySeq hy_odd hy_dip
  have hdiff_mod : TendstoMod (2 * Real.pi)
      (fun t ↦ deltaPlus m T ySeq t - deltaPlus m T zSeq t) 0 := by
    simpa using hy_mod.sub (h_all zSeq hz_odd hz_dip)
  have hy_exp := tendsto_deltaPlus_sub_linear hm hv T hy_dip
  have hdiff_lim : Filter.Tendsto (fun t ↦ deltaPlus m T ySeq t - deltaPlus m T zSeq t)
      Filter.atTop (nhds (4 * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2)))) := by
    have hlim := (hy_exp.sub (tendsto_deltaPlus_sub_linear hm hv T hz_dip)).add
      (tendsto_const_nhds (x := 4 * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2))))
    rw [sub_self, zero_add] at hlim; exact hlim.congr fun t ↦ by dsimp only [zSeq]; push_cast; ring
  obtain ⟨k, hk⟩ := (tendstoMod_zero_iff_of_tendsto (by positivity) hdiff_lim).mp hdiff_mod
  obtain ⟨_, h1v, _, hg_abs⟩ := lagrangian_domain_aux hm hv
  obtain ⟨ha1, ha2⟩ := arcsin_mem_Ioo_pi_div_two hg_abs
  have hg_lt := abs_lt.mp hg_abs
  have hk_zero : k = 0 := by
    have : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
    have : -1 < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < (k : ℝ))
    omega
  have hv_zero : v = 0 := by
    rw [hk_zero, Int.cast_zero, zero_mul] at hk
    have hs := congr_arg Real.sin (by linarith : Real.arcsin (m * v / Real.sqrt (1 - v ^ 2)) = 0)
    rw [Real.sin_arcsin hg_lt.1.le hg_lt.2.le, Real.sin_zero] at hs
    exact (div_eq_zero_iff.mp hs).elim (fun hmv ↦ (mul_eq_zero.mp hmv).resolve_left hm.ne')
      (fun hs0 ↦ absurd hs0 (Real.sqrt_pos.mpr h1v).ne')
  subst hv_zero; set α := Real.arcsin (m / Real.sqrt (1 + m ^ 2))
  have hy0_exp : Filter.Tendsto (fun t : ℕ ↦ deltaPlus m T ySeq t - (Real.pi / 2 + 2 * (t : ℝ) * α))
      Filter.atTop (nhds 0) := hy_exp.congr fun t ↦ by simp [theta_def, α]; ring
  have hstep_lim : Filter.Tendsto (fun t ↦ deltaPlus m T ySeq (t + 1) - deltaPlus m T ySeq t)
      Filter.atTop (nhds (2 * α)) := by
    have hlim := ((hy0_exp.comp (tendsto_add_atTop_nat 1)).sub hy0_exp).add
      (tendsto_const_nhds (x := 2 * α))
    rw [sub_self, zero_add] at hlim
    exact hlim.congr fun t ↦ by dsimp only [Function.comp_def]; push_cast; ring
  have hstep_mod : TendstoMod (2 * Real.pi)
      (fun t ↦ deltaPlus m T ySeq (t + 1) - deltaPlus m T ySeq t) 0 := by
    simpa using (show TendstoMod (2 * Real.pi) (fun t ↦ deltaPlus m T ySeq (t + 1)) c from
      hy_mod.comp (tendsto_add_atTop_nat 1)).sub hy_mod
  obtain ⟨j, hj⟩ := (tendstoMod_zero_iff_of_tendsto (by positivity) hstep_lim).mp hstep_mod
  have hm_div_lt1 : m / Real.sqrt (1 + m ^ 2) < 1 := by
    have hsq : (m / Real.sqrt (1 + m ^ 2)) ^ 2 < 1 := by
      rw [div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]; linarith
    nlinarith
  have hα_pos : 0 < α := Real.arcsin_pos.mpr (by positivity)
  have hα_lt : α < Real.pi / 2 := Real.arcsin_one ▸ Real.arcsin_lt_arcsin
    (by linarith [show 0 < m / Real.sqrt (1 + m ^ 2) by positivity]) hm_div_lt1 le_rfl
  have : 0 < j := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < (j : ℝ))
  have : j < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (j : ℝ) < 1)
  omega

/-- Existence of an integer sequence `x_t = v t + o(t^(1/2))` for `T : ℕ`, `m > 0`, and
`v ∈ (-1 / √(1 + m^2), 1 / √(1 + m^2))` such that `δ_t^+(x_t)` fails to converge to `c` mod `2π`. -/
theorem exists_isDipSeq_not_tendstoMod_deltaPlus (T : ℕ) {m : ℝ} (hm : 0 < m)
    {v : ℝ} (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2))) (c : ℝ) :
    ∃ xSeq : ℕ → ℤ, IsDipSeq (1 / 2) v xSeq ∧
      ¬ TendstoMod (2 * Real.pi) (deltaPlus m T xSeq) c := by
  obtain ⟨xSeq, _, hx, hnot⟩ := exists_odd_isDipSeq_not_tendstoMod_deltaPlus T hm hv c
  exact ⟨xSeq, hx, hnot⟩

/-- Quotient-carrier statement of `exists_isDipSeq_not_tendstoMod_deltaPlus` on `AddCircle (2π)`. -/
theorem exists_isDipSeq_not_tendsto_addCircle_deltaPlus (T : ℕ) {m : ℝ} (hm : 0 < m)
    {v : ℝ} (hv : v ∈ Set.Ioo (-1 / Real.sqrt (1 + m ^ 2)) (1 / Real.sqrt (1 + m ^ 2)))
    (c : AddCircle (2 * Real.pi)) :
    ∃ xSeq : ℕ → ℤ, IsDipSeq (1 / 2) v xSeq ∧
      ¬ Filter.Tendsto (fun t ↦ (deltaPlus m T xSeq t : AddCircle (2 * Real.pi)))
          Filter.atTop (nhds c) := by
  obtain ⟨c₀, rfl⟩ := Quotient.exists_rep c
  exact exists_isDipSeq_not_tendstoMod_deltaPlus T hm hv c₀

/-! ### Dispersion relation derivative and density of odd-order dip velocities -/

/-- Dispersion energy `ω(m, ε, p) := (1 / ε) * arccos (cos (p ε) / √(1 + m^2 ε^2))`. -/
noncomputable def dispersionEnergy (m ε p : ℝ) : ℝ :=
  (1 / ε) * Real.arccos (Real.cos (p * ε) / Real.sqrt (1 + m ^ 2 * ε ^ 2))

theorem dispersionEnergy_def (m ε p : ℝ) : dispersionEnergy m ε p =
    (1 / ε) * Real.arccos (Real.cos (p * ε) / Real.sqrt (1 + m ^ 2 * ε ^ 2)) := by rfl

/-- Group-velocity identity `∂ω_p / ∂p |_{p = π k / (T ε)} = dipVelocityFormula m ε T k` for
`m > 0`, `ε > 0`, `T > 0`, and `k : ℤ`. -/
theorem hasDerivAt_dispersionEnergy_dip {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    {k : ℤ} :
    HasDerivAt (dispersionEnergy m ε) (dipVelocityFormula m ε T k)
      (Real.pi * (k : ℝ) / ((T : ℝ) * ε)) := by
  set p := Real.pi * (k : ℝ) / ((T : ℝ) * ε)
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hpε : p * ε = Real.pi * (k : ℝ) / (T : ℝ) := by dsimp [p]; field_simp [hT_pos.ne', hε.ne']
  have h1me : 0 < 1 + m ^ 2 * ε ^ 2 := by positivity
  have hme : 0 < m ^ 2 * ε ^ 2 + Real.sin (p * ε) ^ 2 := by positivity
  have hcos_sq : (Real.cos (p * ε) / Real.sqrt (1 + m ^ 2 * ε ^ 2)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt h1me.le, div_lt_one h1me]
    nlinarith [abs_le.mp (Real.abs_cos_le_one (p * ε)), show 0 < m ^ 2 * ε ^ 2 by positivity]
  have hcos_lt : -1 < Real.cos (p * ε) / Real.sqrt (1 + m ^ 2 * ε ^ 2) ∧
      Real.cos (p * ε) / Real.sqrt (1 + m ^ 2 * ε ^ 2) < 1 := ⟨by nlinarith, by nlinarith⟩
  have hinner : HasDerivAt (fun q ↦ Real.cos (q * ε) / Real.sqrt (1 + m ^ 2 * ε ^ 2))
      ((-Real.sin (p * ε) * ε) / Real.sqrt (1 + m ^ 2 * ε ^ 2)) p :=
    ((Real.hasDerivAt_cos (p * ε)).comp p
      (by simpa using (hasDerivAt_id p).mul_const ε)).div_const _
  refine (((Real.hasDerivAt_arccos hcos_lt.1.ne' hcos_lt.2.ne).comp p hinner).const_mul
    (1 / ε)).congr_deriv ?_
  rw [show Real.sqrt (1 - (Real.cos (p * ε) / Real.sqrt (1 + m ^ 2 * ε ^ 2)) ^ 2) =
      Real.sqrt (m ^ 2 * ε ^ 2 + Real.sin (p * ε) ^ 2) / Real.sqrt (1 + m ^ 2 * ε ^ 2) by
    rw [show 1 - (Real.cos (p * ε) / Real.sqrt (1 + m ^ 2 * ε ^ 2)) ^ 2 =
        (m ^ 2 * ε ^ 2 + Real.sin (p * ε) ^ 2) / (1 + m ^ 2 * ε ^ 2) by
      rw [div_pow, Real.sq_sqrt h1me.le]; field_simp [h1me.ne']
      linarith [Real.sin_sq_add_cos_sq (p * ε)], Real.sqrt_div hme.le]]
  rw [dipVelocityFormula_def, ← hpε]
  field_simp [hε.ne', (Real.sqrt_pos.mpr h1me).ne', (Real.sqrt_pos.mpr hme).ne']

/-- Density of odd-order dip velocities near the upper threshold `1 / √(1 + m^2)`. -/
theorem exists_odd_dipVelocityFormula_gt {m v₀ : ℝ} (hm : 0 < m)
    (hv₀ : v₀ < 1 / Real.sqrt (1 + m ^ 2)) :
    ∃ (T : ℕ) (k : ℤ), Odd T ∧ 1 ≤ T ∧ -(T : ℝ) / 2 < (k : ℝ) ∧ (k : ℝ) < (T : ℝ) / 2 ∧
      max v₀ (-1 / Real.sqrt (1 + m ^ 2)) < dipVelocityFormula m 1 T k ∧
      dipVelocityFormula m 1 T k < 1 / Real.sqrt (1 + m ^ 2) := by
  have hrem : Filter.Tendsto (fun n : ℕ ↦ (Real.pi / 2) / (2 * (n : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp
        tendsto_natCast_atTop_atTop).const_mul (Real.pi / 2))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.rpow_neg hn_pos.le, Real.rpow_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)
  have hθ : Filter.Tendsto (fun n : ℕ ↦ Real.pi * (n : ℝ) / (2 * (n : ℝ) + 1))
      Filter.atTop (nhds (Real.pi / 2)) := by
    have hsub := tendsto_const_nhds (x := Real.pi / 2).sub hrem; rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity]; ring
  let ψ : ℝ → ℝ := fun θ ↦ Real.sin θ / Real.sqrt (m ^ 2 + Real.sin θ ^ 2)
  have hψ_cont : Continuous ψ :=
    Real.continuous_sin.div ((continuous_const.add (Real.continuous_sin.pow 2)).sqrt) fun _ ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have hψ_lim : Filter.Tendsto (fun n : ℕ ↦ dipVelocityFormula m 1 (2 * n + 1) (n : ℤ))
      Filter.atTop (nhds (1 / Real.sqrt (1 + m ^ 2))) := by
    have hc := (hψ_cont.tendsto (Real.pi / 2)).comp hθ
    rw [show ψ (Real.pi / 2) = 1 / Real.sqrt (1 + m ^ 2) by
      simp [ψ, Real.sin_pi_div_two, add_comm]] at hc
    exact hc.congr fun n ↦ by simp [ψ, dipVelocityFormula_def]
  have hneg_lt : -1 / Real.sqrt (1 + m ^ 2) < 1 / Real.sqrt (1 + m ^ 2) := by
    rw [neg_div]; exact neg_lt_self (by positivity)
  obtain ⟨n, hn⟩ := (hψ_lim.eventually (isOpen_Ioi.mem_nhds (max_lt hv₀ hneg_lt))).exists
  have hk1 : -((2 * n + 1 : ℕ) : ℝ) / 2 < ((n : ℤ) : ℝ) := by push_cast; linarith
  have hk2 : ((n : ℤ) : ℝ) < ((2 * n + 1 : ℕ) : ℝ) / 2 := by push_cast; linarith
  exact ⟨2 * n + 1, (n : ℤ), ⟨n, rfl⟩, by omega, hk1, hk2, hn,
    by simpa using (dipVelocityFormula_mem_Ioo hm zero_lt_one (by omega) hk1 hk2).2⟩

end Papers.arxiv_2210_07306
