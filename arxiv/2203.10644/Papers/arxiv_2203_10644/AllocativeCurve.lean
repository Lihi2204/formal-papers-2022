module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard Heaton, Sam Green, "Equitable
   Continuous Organizations with Self-Assessed Valuations", arXiv:2203.10644,
   https://arxiv.org/abs/2203.10644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10644.BondingCurve
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Basic

/-!
# Allocative Curves and Equitable Continuous Organizations

Formalizes Section 3 and Appendix A.1 of Howard Heaton and Sam Green, *Equitable Continuous
Organizations with Self-Assessed Valuations* (`arXiv:2203.10644v1`): the axiomatic definition of
allocative curves, the efficiency trade-off lemma, the constructive family of allocative curves
$q(s; a, \tau, p) = \frac{(1 - \tau + \tau a) p(s)}{1 + \tau p(s)}$, comparative statics in the
assessment $a$ and tax rate $\tau$, the ECO Mint/Burn state transitions (Algorithms 1 and 2), and
the investor utility and front-running (sandwich attack) bounds.

## Main declarations

- `Papers.arxiv_2203_10644.IsAllocativeCurve`: axiomatic characterization of an allocative curve
  family $q(s, a; \tau, p)$ for a bonding curve $p$ (Definition 3.1).
- `Papers.arxiv_2203_10644.efficiency_of_allocative_curve`: tax-rate efficiency trade-off
  (Lemma 3.1 / ).
- `Papers.arxiv_2203_10644.allocativeCurveFn` and `Papers.arxiv_2203_10644.allocativeCurve`:
  explicit allocative curve construction (Equation (6)).
- `Papers.arxiv_2203_10644.allocativeCurveFn_isAllocativeCurve`: proof that `allocativeCurveFn`
  defines an allocative curve for any bonding curve $p$ (Theorem 3.1).
- `Papers.arxiv_2203_10644.EcoParams`, `Papers.arxiv_2203_10644.EcoState`,
  `Papers.arxiv_2203_10644.mintStep`, `Papers.arxiv_2203_10644.burnStep`: ECO mint and burn
  transitions (Algorithms 1 and 2).
- `Papers.arxiv_2203_10644.sandwich_attack_loss`: net loss of a sandwich attacker when the
  victim's assessment lowers the post-mint price below the pre-mint price (Figure 5).

## Source correspondence

- Definition 3.1 (`Allocative Curve`) → `IsAllocativeCurve`.
- Lemma 3.1 (`thm: efficiency-cos`) → `efficiency_of_allocative_curve`.
- Theorem 3.1 (`thm: allocative-curve-bound-increasing`, Eq. (6)) → `allocativeCurveFn`,
  `allocativeCurve`, `allocativeCurveFn_isAllocativeCurve`.
- Algorithms 1 & 2 (`alg: buy-function`, `alg: sell-function`) → `mintStep`, `burnStep`.
- Figures 1, 3, 4, 5 & Proof-of-Vote discussion → `tendsto_allocativeCurve_linear_atTop`,
  `allocativeCurveFn_strictMono_assessment`, `allocativeCurveFn_strictAnti_tax`,
  `abs_allocativeCurveFn_sub_assessment`, `investor_utility_maximized_at_zero`,
  `sandwich_attack_loss`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10644

open Set Filter Topology

/-- Definition 3.1: A family `q s a τ` (representing `q(s, a; τ, p)`) is an allocative curve for a
bonding curve `p` if:
1. For every `S > 0` and `a ≥ 0`, `q · a τ` converges uniformly to `p` on `[0, S]` as `τ → 0⁺`;
2. For every `a ≥ 0` and `s ≥ 0`, the limit `lim_{τ → 1⁻} q s a τ` exists and is `≤ a`;
3. For every `a ≥ 0` and `τ ∈ (0, 1)`, `s ↦ q s a τ` is a bounded bonding curve on `[0, ∞)`. -/
structure IsAllocativeCurve (p : BondingCurve) (q : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- Uniform convergence `q(·, a; τ, p) → p(·)` on `[0, S]` as `τ → 0⁺`. -/
  uniform_tendsto_zero :
    ∀ {S a : ℝ}, 0 < S → 0 ≤ a →
      TendstoUniformlyOn (fun τ s ↦ q s a τ) p (nhdsWithin 0 (Ioi 0)) (Icc 0 S)
  /-- Upper bound `lim_{τ → 1⁻} q(s, a; τ, p) ≤ a` for all `a, s ≥ 0`. -/
  limit_one_le :
    ∀ {a s : ℝ}, 0 ≤ a → 0 ≤ s →
      ∃ L ≤ a, Tendsto (fun τ ↦ q s a τ) (nhdsWithin 1 (Iio 1)) (nhds L)
  /-- For each `a ≥ 0` and `τ ∈ (0, 1)`, `s ↦ q(s, a; τ, p)` is a bounded bonding curve. -/
  bounded_bonding_curve :
    ∀ {a τ : ℝ}, 0 ≤ a → τ ∈ Ioo (0 : ℝ) 1 →
      ContinuousOn (fun s ↦ q s a τ) (Ici 0) ∧
      StrictMonoOn (fun s ↦ q s a τ) (Ici 0) ∧
      q 0 a τ = 0 ∧
      ∃ B > 0, ∀ s ∈ Ici 0, q s a τ ≤ B

/-- Extract the `BondingCurve` `s ↦ q s a τ` for fixed `a ≥ 0` and `τ ∈ (0, 1)`. -/
def IsAllocativeCurve.toBondingCurve {p : BondingCurve} {q : ℝ → ℝ → ℝ → ℝ}
    (hq : IsAllocativeCurve p q) {a τ : ℝ} (ha : 0 ≤ a) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    BondingCurve where
  toFun s := q s a τ
  continuousOn' := (hq.bounded_bonding_curve ha hτ).1
  strictMonoOn' := (hq.bounded_bonding_curve ha hτ).2.1
  map_zero' := (hq.bounded_bonding_curve ha hτ).2.2.1

@[simp]
theorem IsAllocativeCurve.toBondingCurve_apply {p : BondingCurve} {q : ℝ → ℝ → ℝ → ℝ}
    (hq : IsAllocativeCurve p q) {a τ : ℝ} (ha : 0 ≤ a) (hτ : τ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    hq.toBondingCurve ha hτ s = q s a τ := rfl

/-- Lemma 3.1 (`thm: efficiency-cos`): Given tolerance `ε > 0`, share supply `S > 0`, and
assessment `a ≥ 0`, if `q` is an allocative curve for `p`, then there exist `τLow, τHigh ∈ (0, 1)`
such that:
1. For every `τ ∈ [τHigh, 1)`, `q(·, a; τ, p)` is `ε`-allocatively efficient on `[0, S]`;
2. For every `τ ∈ (0, τLow]`, `q(·, a; τ, p)` is `(p - ε)`-investment efficient on `[0, S]`. -/
theorem efficiency_of_allocative_curve {p : BondingCurve} {q : ℝ → ℝ → ℝ → ℝ}
    (hq : IsAllocativeCurve p q) {a ε S : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hS : 0 < S) :
    ∃ (τLow : ℝ) (hτLow : τLow ∈ Ioo 0 1), ∃ (τHigh : ℝ) (hτHigh : τHigh ∈ Ioo 0 1),
      (∀ τ (hτ : τ ∈ Ico τHigh 1),
        IsAllocativeEfficient (hq.toBondingCurve ha ⟨lt_of_lt_of_le hτHigh.1 hτ.1, hτ.2⟩) a ε S) ∧
      (∀ τ (hτ : τ ∈ Ioc 0 τLow),
        IsInvestmentEfficient (fun s ↦ p s - ε)
          (hq.toBondingCurve ha ⟨hτ.1, lt_of_le_of_lt hτ.2 hτLow.2⟩) S) := by
  obtain ⟨L, hLa, hlim1⟩ := hq.limit_one_le ha (le_of_lt hS)
  have hev1 : ∀ᶠ τ in nhdsWithin 1 (Iio 1), q S a τ < a + ε :=
    hlim1.eventually (gt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  obtain ⟨δ₁, hδ₁, hball1⟩ := hev1
  let τHigh : ℝ := max (1 / 2) (1 - δ₁ / 2)
  have hτHigh_mem : τHigh ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) ?_⟩
    linarith
  have hunif0 := Metric.tendstoUniformlyOn_iff.mp (hq.uniform_tendsto_zero hS ha) ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hunif0
  obtain ⟨δ₀, hδ₀, hball0⟩ := hunif0
  let τLow : ℝ := min (1 / 2) (δ₀ / 2)
  have hτLow_mem : τLow ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (by norm_num) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  refine ⟨τLow, hτLow_mem, τHigh, hτHigh_mem, ?_, ?_⟩
  · intro τ hτ s hs
    have hτ_ioo : τ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hτHigh_mem.1 hτ.1, hτ.2⟩
    have hdist1 : dist τ 1 < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2)]
      have hge : 1 - δ₁ / 2 ≤ τ := le_trans (le_max_right _ _) hτ.1
      linarith
    have hqS : q S a τ ≤ a + ε := le_of_lt (hball1 hdist1 hτ.2)
    have hmono := (hq.toBondingCurve ha hτ_ioo).le_iff_le hs.1 (le_of_lt hS)
    exact le_trans (hmono.mpr hs.2) hqS
  · intro τ hτ s hs
    have hdist0 : dist τ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
      have hle : τ ≤ δ₀ / 2 := le_trans hτ.2 (min_le_right _ _)
      linarith
    have hclose := hball0 hdist0 hτ.1 s hs
    rw [Real.dist_eq, abs_sub_lt_iff] at hclose
    dsimp [IsAllocativeCurve.toBondingCurve]
    linarith [hclose.1]

/-- Equation (6): Constructive allocative curve formula
`q(s; a, τ, p) = ((1 - τ + τ * a) * p(s)) / (1 + τ * p(s))`. -/
noncomputable def allocativeCurveFn (p : BondingCurve) (a τ s : ℝ) : ℝ :=
  (1 - τ + τ * a) * p s / (1 + τ * p s)

theorem allocativeCurveFn_def (p : BondingCurve) (a τ s : ℝ) :
    allocativeCurveFn p a τ s = (1 - τ + τ * a) * p s / (1 + τ * p s) := rfl

@[simp]
theorem allocativeCurveFn_zero (p : BondingCurve) (a τ : ℝ) :
    allocativeCurveFn p a τ 0 = 0 := by
  simp [allocativeCurveFn]

theorem allocativeCurveFn_denom_pos (p : BondingCurve) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    0 < 1 + τ * p s := by
  have hps : 0 ≤ p s := p.nonneg hs
  nlinarith

private theorem allocativeCurveFn_coeff_pos {a τ : ℝ} (ha : 0 ≤ a) (hτ1 : τ < 1) (hτ0 : 0 ≤ τ) :
    0 < 1 - τ + τ * a := by
  nlinarith

theorem allocativeCurveFn_sub (p : BondingCurve) {a τ s₁ s₂ : ℝ}
    (hτ : 0 ≤ τ) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    allocativeCurveFn p a τ s₂ - allocativeCurveFn p a τ s₁ =
      (1 - τ + τ * a) * (p s₂ - p s₁) / ((1 + τ * p s₂) * (1 + τ * p s₁)) := by
  have hd₁ : 1 + τ * p s₁ ≠ 0 := ne_of_gt (allocativeCurveFn_denom_pos p hτ hs₁)
  have hd₂ : 1 + τ * p s₂ ≠ 0 := ne_of_gt (allocativeCurveFn_denom_pos p hτ hs₂)
  simp only [allocativeCurveFn]
  rw [div_sub_div _ _ hd₂ hd₁]
  congr 1
  ring

/-- Equation (11): Upper bound `q(s; a, τ, p) ≤ a + (1 - τ) / τ` for all `s ≥ 0`. -/
theorem allocativeCurveFn_le_upper (p : BondingCurve) {a τ s : ℝ}
    (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s) :
    allocativeCurveFn p a τ s ≤ a + (1 - τ) / τ := by
  have hd : 0 < 1 + τ * p s := allocativeCurveFn_denom_pos p (le_of_lt hτ0) hs
  have hc : 0 < 1 - τ + τ * a := allocativeCurveFn_coeff_pos ha hτ1 (le_of_lt hτ0)
  have hτne : τ ≠ 0 := ne_of_gt hτ0
  rw [allocativeCurveFn, div_le_iff₀ hd]
  have hmul : (a + (1 - τ) / τ) * (1 + τ * p s) =
      (1 - τ + τ * a) * p s + (1 - τ + τ * a) / τ := by
    field_simp
    ring
  rw [hmul]
  have hpos : 0 < (1 - τ + τ * a) / τ := div_pos hc hτ0
  linarith

/-- Strict upper bound `q(s; a, τ, p) < a + (1 - τ) / τ` for all `s ≥ 0` (Figure 1). -/
theorem allocativeCurveFn_lt_upper (p : BondingCurve) {a τ s : ℝ}
    (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s) :
    allocativeCurveFn p a τ s < a + (1 - τ) / τ := by
  have hd : 0 < 1 + τ * p s := allocativeCurveFn_denom_pos p (le_of_lt hτ0) hs
  have hc : 0 < 1 - τ + τ * a := allocativeCurveFn_coeff_pos ha hτ1 (le_of_lt hτ0)
  have hτne : τ ≠ 0 := ne_of_gt hτ0
  rw [allocativeCurveFn, div_lt_iff₀ hd]
  have hmul : (a + (1 - τ) / τ) * (1 + τ * p s) =
      (1 - τ + τ * a) * p s + (1 - τ + τ * a) / τ := by
    field_simp
    ring
  rw [hmul]
  have hpos : 0 < (1 - τ + τ * a) / τ := div_pos hc hτ0
  linarith

/-- Equation (14): Derivative of `q(·; a, τ, p)` at `s ≥ 0` whenever `p` has derivative `p'` at
`s`. -/
theorem hasDerivAt_allocativeCurveFn (p : BondingCurve) {a τ s p' : ℝ}
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hp : HasDerivAt p p' s) :
    HasDerivAt (allocativeCurveFn p a τ)
      ((1 - τ + τ * (a - allocativeCurveFn p a τ s)) * p' / (1 + τ * p s)) s := by
  have hd : 1 + τ * p s ≠ 0 := ne_of_gt (allocativeCurveFn_denom_pos p hτ hs)
  have hnum : HasDerivAt (fun x ↦ (1 - τ + τ * a) * p x) ((1 - τ + τ * a) * p') s :=
    hp.const_mul (1 - τ + τ * a)
  have hden : HasDerivAt (fun x ↦ 1 + τ * p x) (τ * p') s :=
    (hp.const_mul τ).const_add 1
  have hq : HasDerivAt (fun x ↦ (1 - τ + τ * a) * p x / (1 + τ * p x))
      (((1 - τ + τ * a) * p' * (1 + τ * p s) -
        (1 - τ + τ * a) * p s * (τ * p')) / (1 + τ * p s) ^ 2) s :=
    hnum.div hden hd
  convert hq using 1
  · ext x
    simp [allocativeCurveFn]
  · simp only [allocativeCurveFn]
    field_simp
    ring

/-- Bundle `allocativeCurveFn p a τ` as a `BondingCurve` for `a ≥ 0` and `τ ∈ (0, 1)`. -/
noncomputable def allocativeCurve (p : BondingCurve) (a τ : ℝ)
    (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) : BondingCurve where
  toFun := allocativeCurveFn p a τ
  continuousOn' := by
    refine ContinuousOn.div (continuousOn_const.mul p.continuousOn)
      (continuousOn_const.add (continuousOn_const.mul p.continuousOn)) ?_
    intro s hs
    exact ne_of_gt (allocativeCurveFn_denom_pos p (le_of_lt hτ0) hs)
  strictMonoOn' s₁ hs₁ s₂ hs₂ hlt := by
    rw [← sub_pos, allocativeCurveFn_sub p (le_of_lt hτ0) hs₁ hs₂]
    refine div_pos (mul_pos (allocativeCurveFn_coeff_pos ha hτ1 (le_of_lt hτ0)) ?_)
      (mul_pos (allocativeCurveFn_denom_pos p (le_of_lt hτ0) hs₂)
        (allocativeCurveFn_denom_pos p (le_of_lt hτ0) hs₁))
    exact sub_pos.mpr ((p.lt_iff_lt hs₁ hs₂).mpr hlt)
  map_zero' := allocativeCurveFn_zero p a τ

@[simp]
theorem allocativeCurve_apply (p : BondingCurve) (a τ : ℝ)
    (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) (s : ℝ) :
    allocativeCurve p a τ ha hτ0 hτ1 s = allocativeCurveFn p a τ s := rfl

/-- Theorem 3.1 (`thm: allocative-curve-bound-increasing`): For any bonding curve `p`, the
explicit family `q(s, a; τ, p) = ((1 - τ + τ * a) * p(s)) / (1 + τ * p(s))` forms an allocative
curve for `p`. -/
theorem allocativeCurveFn_isAllocativeCurve (p : BondingCurve) :
    IsAllocativeCurve p (fun s a τ ↦ allocativeCurveFn p a τ s) where
  uniform_tendsto_zero {S a} hS ha := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let C : ℝ := (1 + p S + a) * p S + 1
    have hCpos : 0 < C := by
      have hpS : 0 ≤ p S := p.nonneg (le_of_lt hS)
      nlinarith
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨ε / C, div_pos hε hCpos, ?_⟩
    intro τ hdist hτIoi s hs
    have hτpos : 0 < τ := hτIoi
    rw [Real.dist_eq, sub_zero, abs_of_pos hτpos] at hdist
    have hd : 1 + τ * p s ≠ 0 := ne_of_gt (allocativeCurveFn_denom_pos p (le_of_lt hτpos) hs.1)
    have hd1 : 1 ≤ 1 + τ * p s := by
      have hps : 0 ≤ p s := p.nonneg hs.1
      nlinarith
    have hdiff : p s - allocativeCurveFn p a τ s =
        τ * (1 + p s - a) * p s / (1 + τ * p s) := by
      simp only [allocativeCurveFn]
      rw [sub_div' hd]
      congr 1
      ring
    rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (by linarith : 0 < 1 + τ * p s), abs_mul,
      abs_mul, abs_of_pos hτpos, abs_of_nonneg (p.nonneg hs.1)]
    have hps_le : p s ≤ p S := (p.le_iff_le hs.1 (le_of_lt hS)).mpr hs.2
    have hps_nonneg : 0 ≤ p s := p.nonneg hs.1
    have habs : |1 + p s - a| ≤ 1 + p S + a := by
      rw [abs_le]
      constructor <;> linarith
    have hnum_le : τ * |1 + p s - a| * p s ≤ τ * (1 + p S + a) * p S := by
      have h1 : τ * |1 + p s - a| ≤ τ * (1 + p S + a) :=
        mul_le_mul_of_nonneg_left habs (le_of_lt hτpos)
      have h2 : τ * |1 + p s - a| * p s ≤ τ * (1 + p S + a) * p s :=
        mul_le_mul_of_nonneg_right h1 hps_nonneg
      have h3 : τ * (1 + p S + a) * p s ≤ τ * (1 + p S + a) * p S :=
        mul_le_mul_of_nonneg_left hps_le (by nlinarith)
      linarith
    have hdiv_le : τ * |1 + p s - a| * p s / (1 + τ * p s) ≤ τ * (1 + p S + a) * p S :=
      le_trans (div_le_self (by positivity) hd1) hnum_le
    have hlt_eps : τ * (1 + p S + a) * p S < ε := by
      have hC_ge : (1 + p S + a) * p S < C := by dsimp [C]; linarith
      have hmul : τ * C < ε := (lt_div_iff₀ hCpos).mp hdist
      have h1 : τ * ((1 + p S + a) * p S) ≤ τ * C :=
        mul_le_mul_of_nonneg_left (le_of_lt hC_ge) (le_of_lt hτpos)
      linarith
    exact lt_of_le_of_lt hdiv_le hlt_eps
  limit_one_le {a s} ha hs := by
    refine ⟨a * p s / (1 + p s), ?_, ?_⟩
    · have hps : 0 ≤ p s := p.nonneg hs
      have hd : 0 < 1 + p s := by linarith
      rw [div_le_iff₀ hd]
      nlinarith
    · have hd1 : 1 + 1 * p s ≠ 0 := by
        have hps : 0 ≤ p s := p.nonneg hs
        linarith
      have hcont : ContinuousAt (fun τ ↦ (1 - τ + τ * a) * p s / (1 + τ * p s)) 1 :=
        ContinuousAt.div
          (((continuousAt_const.sub continuousAt_id).add
            (continuousAt_id.mul continuousAt_const)).mul continuousAt_const)
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) hd1
      have heval : (1 - (1 : ℝ) + 1 * a) * p s / (1 + 1 * p s) = a * p s / (1 + p s) := by ring
      rw [← heval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  bounded_bonding_curve {a τ} ha hτ := by
    let q := allocativeCurve p a τ ha hτ.1 hτ.2
    refine ⟨q.continuousOn, q.strictMonoOn, q.map_zero, a + (1 - τ) / τ, ?_, ?_⟩
    · have h1 : 0 < (1 - τ) / τ := div_pos (sub_pos.mpr hτ.2) hτ.1
      linarith
    · intro s hs
      exact allocativeCurveFn_le_upper p ha hτ.1 hτ.2 hs

/-- Figure 1: For a linear bonding curve `p(s) = k * s`, the allocative curve `q(s; a, τ, p)`
approaches `a + (1 - τ) / τ` as share supply `s → +∞`. -/
theorem tendsto_allocativeCurve_linear_atTop {k a τ : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1) atTop
      (nhds (a + (1 - τ) / τ)) := by
  have hτne : τ ≠ 0 := ne_of_gt hτ0
  have hkne : k ≠ 0 := ne_of_gt hk
  have hev : (fun s ↦ allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1 s) =ᶠ[atTop]
      (fun s ↦ (1 - τ + τ * a) * k / (1 / s + τ * k)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hsne : s ≠ 0 := ne_of_gt hs
    simp only [allocativeCurve_apply, allocativeCurveFn, linearBondingCurve_apply]
    field_simp
  rw [tendsto_congr' hev]
  have hlim_den : Tendsto (fun s : ℝ ↦ 1 / s + τ * k) atTop (nhds (0 + τ * k)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hden_ne : (0 : ℝ) + τ * k ≠ 0 := by positivity
  have hlim := (tendsto_const_nhds (x := (1 - τ + τ * a) * k)).div hlim_den hden_ne
  convert hlim using 1
  congr 1
  field_simp
  ring

/-- Figure 3a: For fixed `s > 0` and `τ ∈ (0, 1)`, `q(s; a, τ, p)` is strictly increasing in the
assessment `a`. -/
theorem allocativeCurveFn_strictMono_assessment (p : BondingCurve) {s τ a₁ a₂ : ℝ}
    (hs : 0 < s) (hτ0 : 0 < τ) (ha : a₁ < a₂) :
    allocativeCurveFn p a₁ τ s < allocativeCurveFn p a₂ τ s := by
  have hd : 0 < 1 + τ * p s := allocativeCurveFn_denom_pos p (le_of_lt hτ0) (le_of_lt hs)
  have hps : 0 < p s := p.pos_of_pos hs
  simp only [allocativeCurveFn]
  rw [div_lt_div_iff_of_pos_right hd]
  have hgap : 0 < τ * (a₂ - a₁) * p s := mul_pos (mul_pos hτ0 (sub_pos.mpr ha)) hps
  linarith

/-- Proof-of-Vote sensitivity bound (Section 3): `q(s; a, τ, p)` is Lipschitz in the assessment
`a` with contraction factor `τ * p(s) / (1 + τ * p(s)) < 1`. -/
theorem abs_allocativeCurveFn_sub_assessment (p : BondingCurve) {s τ : ℝ} (a₁ a₂ : ℝ)
    (hs : 0 ≤ s) (hτ : 0 < τ) :
    |allocativeCurveFn p a₂ τ s - allocativeCurveFn p a₁ τ s| =
      (τ * p s / (1 + τ * p s)) * |a₂ - a₁| := by
  have hd : 0 < 1 + τ * p s := allocativeCurveFn_denom_pos p (le_of_lt hτ) hs
  have hps : 0 ≤ p s := p.nonneg hs
  have hfactor_nonneg : 0 ≤ τ * p s / (1 + τ * p s) := by positivity
  have hdiff : allocativeCurveFn p a₂ τ s - allocativeCurveFn p a₁ τ s =
      (τ * p s / (1 + τ * p s)) * (a₂ - a₁) := by
    simp only [allocativeCurveFn]
    have hdne : 1 + τ * p s ≠ 0 := ne_of_gt hd
    field_simp
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hfactor_nonneg]

/-- Figure 3b: Whenever `s ≥ 0` and `p(s) > a ≥ 0`, increasing the tax rate `τ ∈ (0, 1)` strictly
pulls `q(s; a, τ, p)` downward toward `a`. -/
theorem allocativeCurveFn_strictAnti_tax (p : BondingCurve) {a s τ₁ τ₂ : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hps : a < p s) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    allocativeCurveFn p a τ₂ s < allocativeCurveFn p a τ₁ s := by
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · simp at hps; linarith
    · exact hpos
  have hd₁ : 0 < 1 + τ₁ * p s := allocativeCurveFn_denom_pos p (le_of_lt hτ₁) hs
  have hd₂ : 0 < 1 + τ₂ * p s := allocativeCurveFn_denom_pos p (le_of_lt (lt_trans hτ₁ hτ)) hs
  simp only [allocativeCurveFn]
  rw [div_lt_div_iff₀ hd₂ hd₁]
  have hdiff : (1 - τ₁ + τ₁ * a) * p s * (1 + τ₂ * p s) -
      (1 - τ₂ + τ₂ * a) * p s * (1 + τ₁ * p s) =
      (τ₂ - τ₁) * p s * (p s + 1 - a) := by ring
  have hpos : 0 < (τ₂ - τ₁) * p s * (p s + 1 - a) := by
    have hps_pos : 0 < p s := p.pos_of_pos hs0
    have hgap : 0 < p s + 1 - a := by linarith
    exact mul_pos (mul_pos (sub_pos.mpr hτ) hps_pos) hgap
  linarith

/-- Parameters of an Equitable Continuous Organization (Algorithms 1 and 2). -/
structure EcoParams where
  /-- Base bonding curve `p`. -/
  curve : BondingCurve
  /-- Tax rate `τ ∈ (0, 1)`. -/
  taxRate : ℝ
  /-- Relative assessment clamp rate `c ∈ (0, 1)`. -/
  clampRate : ℝ
  /-- Assessment averaging weight `θ ∈ (0, 1)`. -/
  avgWeight : ℝ
  taxRate_pos : 0 < taxRate
  taxRate_lt_one : taxRate < 1
  clampRate_pos : 0 < clampRate
  clampRate_lt_one : clampRate < 1
  avgWeight_pos : 0 < avgWeight
  avgWeight_lt_one : avgWeight < 1

/-- Current on-chain state of an Equitable Continuous Organization: share supply `s`, aggregate
assessment `aBar`, and reserves `r`. -/
@[ext]
structure EcoState where
  /-- Total share supply `s ≥ 0`. -/
  supply : ℝ
  /-- Aggregate per-token assessment `ā ≥ 0`. -/
  assessment : ℝ
  /-- Monetary reserves `r ≥ 0` held by the contract. -/
  reserves : ℝ

/-- Lines 2–3 of Algorithm 1: weighted average `α = (1 - θ) ā + θ a` clamped to
`[(1 - c) ā, (1 + c) ā]`. -/
def clampAssessment (aBar a c θ : ℝ) : ℝ :=
  max (min ((1 - θ) * aBar + θ * a) ((1 + c) * aBar)) ((1 - c) * aBar)

theorem clampAssessment_mem_Icc {aBar a c θ : ℝ} (haBar : 0 ≤ aBar) (hc0 : 0 < c) :
    clampAssessment aBar a c θ ∈ Icc ((1 - c) * aBar) ((1 + c) * aBar) := by
  have hlo_le_hi : (1 - c) * aBar ≤ (1 + c) * aBar := by nlinarith
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hlo_le_hi⟩

theorem clampAssessment_nonneg {aBar a c θ : ℝ} (haBar : 0 ≤ aBar) (hc0 : 0 < c) (hc1 : c < 1) :
    0 ≤ clampAssessment aBar a c θ := by
  have hmem := clampAssessment_mem_Icc (a := a) (θ := θ) haBar hc0
  have hlo : 0 ≤ (1 - c) * aBar := mul_nonneg (by linarith) haBar
  linarith [hmem.1]

/-- Algorithm 1 (`Mint`): Given state `st`, payment `m ≥ 0`, per-token assessment `a ≥ 0`, and
minted shares `x ≥ 0` solving `m = ∫_s^{s+x} q(ζ; ā', τ, p) dζ`, returns the updated state. -/
def mintStep (st : EcoState) (a m x : ℝ) (c θ : ℝ) : EcoState where
  supply := st.supply + x
  assessment := clampAssessment st.assessment a c θ
  reserves := st.reserves + m

/-- Algorithm 2 (`Burn`): Given state `st`, burned shares `x < 0` (`-s ≤ x`), and signed trade
amount `m ≤ 0`, returns the updated state with supply `s + x` and reserves `r - |m|`. -/
def burnStep (st : EcoState) (m x : ℝ) : EcoState where
  supply := st.supply + x
  assessment := st.assessment
  reserves := st.reserves - |m|

/-- Figure 4: For an investor with valuation `v` purchasing `x ≥ 0` tokens at supply `s ≥ 0`
under tax rate `τ ∈ (0, 1)`, utility `v * x - m` is maximized over assessments `a ≥ 0` at
`a = 0`. -/
theorem investor_utility_maximized_at_zero (p : BondingCurve) {v s x a τ : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    v * x - tradeAmount (allocativeCurve p a τ ha hτ0 hτ1) s x ≤
      v * x - tradeAmount (allocativeCurve p 0 τ le_rfl hτ0 hτ1) s x := by
  suffices h : tradeAmount (allocativeCurve p 0 τ le_rfl hτ0 hτ1) s x ≤
      tradeAmount (allocativeCurve p a τ ha hτ0 hτ1) s x by linarith
  simp only [tradeAmount_def]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((allocativeCurve p 0 τ le_rfl hτ0 hτ1).intervalIntegrable hs (by linarith))
    ((allocativeCurve p a τ ha hτ0 hτ1).intervalIntegrable hs (by linarith)) ?_
  intro ζ hζ
  simp only [allocativeCurve_apply, allocativeCurveFn]
  have hd : 0 < 1 + τ * p ζ := allocativeCurveFn_denom_pos p (le_of_lt hτ0) (le_trans hs hζ.1)
  have hpζ : 0 ≤ p ζ := p.nonneg (le_trans hs hζ.1)
  rw [div_le_div_iff_of_pos_right hd]
  have hgap : 0 ≤ τ * a * p ζ := mul_nonneg (mul_nonneg (le_of_lt hτ0) ha) hpζ
  linarith

/-- Figure 5: If a front-runner mints `x₀ > 0` tokens at supply `s ≥ 0` under assessment `a ≥ 0`,
and a subsequent victim mint of `x > 0` tokens shifts the aggregate assessment to `a' ≥ 0` so
that the post-mint price `q(s + x₀ + x; a', τ, p)` is strictly below the pre-mint price
`q(s; a, τ, p)`, then immediately burning `-x₀` tokens yields a reward strictly smaller than the
front-runner's entry payment. -/
theorem sandwich_attack_loss (p : BondingCurve) {s x₀ x a a' τ : ℝ}
    (hs : 0 ≤ s) (hx₀ : 0 < x₀) (hx : 0 < x)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hdrop : allocativeCurveFn p a' τ (s + x₀ + x) < allocativeCurveFn p a τ s) :
    -tradeAmount (allocativeCurve p a' τ ha' hτ0 hτ1) (s + x₀ + x) (-x₀) <
      tradeAmount (allocativeCurve p a τ ha hτ0 hτ1) s x₀ := by
  let qPre := allocativeCurve p a τ ha hτ0 hτ1
  let qPost := allocativeCurve p a' τ ha' hτ0 hτ1
  have hburn_eq : -tradeAmount qPost (s + x₀ + x) (-x₀) =
      ∫ ζ in (s + x)..(s + x₀ + x), qPost ζ := by
    rw [neg_tradeAmount_burn_eq]
    have hsub : s + x₀ + x + -x₀ = s + x := by ring
    rw [hsub]
  have hburn_le : ∫ ζ in (s + x)..(s + x₀ + x), qPost ζ ≤
      x₀ * allocativeCurveFn p a' τ (s + x₀ + x) := by
    have hconst : ∫ _ in (s + x)..(s + x₀ + x), allocativeCurveFn p a' τ (s + x₀ + x) =
        x₀ * allocativeCurveFn p a' τ (s + x₀ + x) := by
      simp [intervalIntegral.integral_const]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (qPost.intervalIntegrable (by linarith) (by linarith))
      intervalIntegrable_const ?_
    intro ζ hζ
    exact (qPost.le_iff_le (by linarith [hζ.1]) (by linarith)).mpr hζ.2
  have hmint_ge : x₀ * allocativeCurveFn p a τ s ≤ tradeAmount qPre s x₀ := by
    have hconst : ∫ _ in s..(s + x₀), allocativeCurveFn p a τ s =
        x₀ * allocativeCurveFn p a τ s := by
      simp [intervalIntegral.integral_const]
    rw [tradeAmount_def, ← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const
      (qPre.intervalIntegrable hs (by linarith)) ?_
    intro ζ hζ
    exact (qPre.le_iff_le hs (le_trans hs hζ.1)).mpr hζ.1
  have hstrict : x₀ * allocativeCurveFn p a' τ (s + x₀ + x) <
      x₀ * allocativeCurveFn p a τ s :=
    mul_lt_mul_of_pos_left hdrop hx₀
  linarith

end Papers.arxiv_2203_10644

end
