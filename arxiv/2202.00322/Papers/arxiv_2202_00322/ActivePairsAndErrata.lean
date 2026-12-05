module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Götz, "Analysis of an SIR--model
   with global and local infections", arXiv:2202.00322 (v1), https://arxiv.org/abs/2202.00322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Papers.arxiv_2202_00322.GlobalAndLocalEquilibria
public import Papers.arxiv_2202_00322.MixedEquilibria
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Active Pair Fraction, Extremal Comparison, and Quintic Leading-Coefficient Erratum

This module formalizes Section 6 (*Discussion and Conclusion*) of Thomas Götz,
*"Analysis of an SIR--model with global and local infections"* (`arXiv:2202.00322v1`),
together with the compiling counterexample for the typographical omission of $\mu$ in the
simplified leading coefficient of the quintic equilibrium polynomial in Section 3.3.

## Main declarations

- `Papers.arxiv_2202_00322.activePairRatio`: fraction $\rho_p = Y / (4I)$ of active `SI` pairs
  among all infected pairs.
- `Papers.arxiv_2202_00322.eqActivePairRatio`: equilibrium active pair fraction
  $\rho_p^* = \frac{1}{1 - p}(S_1^* - p S_p^*)$ for $p < 1$.
- `Papers.arxiv_2202_00322.globalActivePairRatio_eq`,
  `Papers.arxiv_2202_00322.localActivePairRatio_eq`: equality of the equilibrium active pair
  fraction $\rho_1^* = \rho_0^* = (\gamma + \mu) / \beta = S_1^*$ in both extremal regimes.
- `Papers.arxiv_2202_00322.localFactorG0_at_globalEqS`,
  `Papers.arxiv_2202_00322.localFactorG0_at_globalEqS_neg`,
  `Papers.arxiv_2202_00322.globalEqS_lt_localEqS`: exact rational evaluation of $G_0(S_1^*)$,
  proof that $G_0(S_1^*) < 0$, and proof that $S_1^* < S_0^*$ for $\beta > \tilde{\beta}_0$.
- `Papers.arxiv_2202_00322.hasDerivAt_eqActivePairRatio_zero`,
  `Papers.arxiv_2202_00322.exists_smooth_equilibrium_branch_and_activePair_deriv`: existence of
  a $C^1$ local equilibrium branch $p \mapsto S_p^*$ near $p = 0$ via the implicit function
  theorem and proof that $\left.\frac{d}{dp}\rho_p^*\right|_{p=0} = S_1^* - S_0^* < 0$.
- `Papers.arxiv_2202_00322.globalThreshold_lt_mixedThreshold`,
  `Papers.arxiv_2202_00322.eqFactorG_at_globalEqS_neg`,
  `Papers.arxiv_2202_00322.eqActivePairRatio_lt_extremal`,
  `Papers.arxiv_2202_00322.exists_mixedEndemicEq_activePairRatio_lt_extremal`: proof that
  $\tilde{\beta}_1 < \tilde{\beta}_p$, $G_p(S_1^*) < 0$, and $P_p(S_1^*) < 0$, exhibiting a
  positive mixed endemic equilibrium $S^* \in (S_1^*, 1)$ of `pairModelRHS` for $0 < p < 1$ and
  $\beta > \tilde{\beta}_p$ with $\rho_p^*(S^*) < \rho_0^* = \rho_1^*$.
- `Papers.arxiv_2202_00322.paperReportedQuinticLeadCoeff`,
  `Papers.arxiv_2202_00322.errata_quinticLeadingCoeff_counterexample`: counterexample at
  $(\beta, \gamma, \mu, p) = (3, 1, 1/2, 1/2)$ showing that the simplified fraction
  $p^3 \beta^2 / ((1 - p)(\gamma + \mu)^3) = 2/3$ in Section 3.3 (line 277) omits the factor
  $\mu$ from the true leading coefficient $\mu p^3 \beta^2 / ((1 - p)(\gamma + \mu)^3) = 1/3$.

## Source correspondence

- `goetz_sir_globallocal.tex` (`arXiv:2202.00322v1`), Section 6
  (lines 430–464) and Section 3.3 (lines 273–278).

## Formalization Notes

- Section 3.3 (`goetz_sir_globallocal.tex`, line 277): the simplified leading coefficient of
  $P_p(S)$ is written as $p^3 \beta^2 / (q(\gamma + \mu)^3)$, omitting the factor $\mu$ present in
  the immediately preceding product (line 275); the true leading coefficient is
  $\mu p^3 \beta^2 / (q(\gamma + \mu)^3)$, verified in
  `errata_quinticLeadingCoeff_counterexample`.
-/

public section

namespace Papers.arxiv_2202_00322

/-! ### Active pair fraction and extremal equality -/

/-- Fraction `ρ_p = Y / (4I)` of active `SI` pairs among all pairs involving an infected
individual (`Y + 2 Z_II + Z_IR = 4I`). -/
noncomputable def activePairRatio (I Y : ℝ) : ℝ :=
  Y / (4 * I)

/-- Unfolding lemma for `activePairRatio`. -/
theorem activePairRatio_def (I Y : ℝ) :
    activePairRatio I Y = Y / (4 * I) := by
  unfold activePairRatio; rfl

/-- Pair-marginal identity `activePairRatio I Y = Y / (Y + 2 Z_II + Z_IR)` whenever the total
number of infected-containing pairs satisfies `Y + 2 Z_II + Z_IR = 4I`. -/
theorem activePairRatio_eq_of_infectedPairsTotal {I Y Z_II Z_IR : ℝ}
    (htot : Y + 2 * Z_II + Z_IR = 4 * I) :
    activePairRatio I Y = Y / (Y + 2 * Z_II + Z_IR) := by
  rw [activePairRatio_def, htot]

/-- Equilibrium fraction of active pairs `ρ_p* = (1 / (1 - p)) * (S₁* - p S)` for `p < 1`. -/
noncomputable def eqActivePairRatio (β γ μ p S : ℝ) : ℝ :=
  1 / (1 - p) * ((γ + μ) / β - p * S)

/-- Unfolding lemma for `eqActivePairRatio`. -/
theorem eqActivePairRatio_def (β γ μ p S : ℝ) :
    eqActivePairRatio β γ μ p S = 1 / (1 - p) * ((γ + μ) / β - p * S) := by
  unfold eqActivePairRatio; rfl

/-- At any stationary state with `S ≠ 1`, `activePairRatio (I(S)) (Y(S)) = eqActivePairRatio`. -/
theorem activePairRatio_eq_eqActivePairRatio {β γ μ p S : ℝ}
    (hβ : β ≠ 0) (hμ : μ ≠ 0) (hγμ : γ + μ ≠ 0) (hq : 1 - p ≠ 0) (hS : S ≠ 1) :
    activePairRatio (eqInfected γ μ S) (eqActivePairs β γ μ p S) =
      eqActivePairRatio β γ μ p S := by
  have h1S : 1 - S ≠ 0 := sub_ne_zero.mpr hS.symm
  simp only [activePairRatio_def, eqInfected_def, eqActivePairs_def, eqActivePairRatio_def]
  field_simp [hβ, hμ, hγμ, hq, h1S]

/-- In the global regime `p = 1`, the endemic equilibrium active pair fraction equals
`ρ₁* = (γ + μ) / β = S₁*`. -/
theorem globalActivePairRatio_eq {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hcrit : globalThreshold γ μ < β) :
    activePairRatio (globalEqI β γ μ) (globalEqY β γ μ) = globalEqS β γ μ := by
  have hI : 0 < globalEqI β γ μ := (globalEq_pos_and_lt_one hγ hμ hcrit).2.2.1
  simp only [activePairRatio_def, globalEqY_def]
  field_simp [hI.ne']

/-- In the local regime `p = 0`, the endemic equilibrium active pair fraction equals
`ρ₀* = (γ + μ) / β = S₁* = ρ₁*`. -/
theorem localActivePairRatio_eq (β γ μ : ℝ) :
    eqActivePairRatio β γ μ 0 (localEqS β γ μ) = globalEqS β γ μ := by
  simp only [eqActivePairRatio_def, globalEqS_def]
  ring

/-! ### Comparison `G₀(S₁*) < 0`, `S₁* < S₀*`, and derivative at `p = 0` -/

/-- Exact rational expression for `G₀(S₁*)` at `S₁* = (γ + μ) / β` (Section 6, line 455). -/
theorem localFactorG0_at_globalEqS {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    localFactorG0 β γ μ (globalEqS β γ μ) =
      -(β * γ ^ 2 + 3 * β * μ ^ 2 + 4 * β * γ * μ + 3 * β ^ 2 * γ +
          (5 * μ + 4 * γ) * (γ + μ) ^ 2) /
        (β * (3 * β + γ + μ) * (γ + μ)) := by
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hdenom : 0 < 3 * β + γ + μ := by linarith
  simp only [localFactorG0_def, localConstC0_def, globalEqS_def]
  field_simp [hβ.ne', hγμ.ne', hdenom.ne']
  ring

/-- `G₀(S₁*) < 0` for all positive disease parameters `β, γ, μ > 0`. -/
theorem localFactorG0_at_globalEqS_neg {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    localFactorG0 β γ μ (globalEqS β γ μ) < 0 := by
  rw [localFactorG0_at_globalEqS hβ hγ hμ]
  have hnum : 0 < β * γ ^ 2 + 3 * β * μ ^ 2 + 4 * β * γ * μ + 3 * β ^ 2 * γ +
      (5 * μ + 4 * γ) * (γ + μ) ^ 2 := by positivity
  have hden : 0 < β * (3 * β + γ + μ) * (γ + μ) := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

private lemma twelve_add_localConstC0_pos {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hlead : localLeadPosThreshold γ μ < β) :
    0 < 12 + localConstC0 β γ μ := by
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hd : 0 < 11 * γ + 15 * μ := by linarith
  have hlead_pos : 0 < localLeadPosThreshold γ μ := by
    simp only [localLeadPosThreshold_def]; positivity
  have hβ : 0 < β := lt_trans hlead_pos hlead
  rw [localLeadPosThreshold_def, div_mul_eq_mul_div, div_lt_iff₀ hd] at hlead
  have heq : 12 + localConstC0 β γ μ =
      (β * (11 * γ + 15 * μ) - (4 * γ + 5 * μ) * (γ + μ)) / (β * (γ + μ)) := by
    simp only [localConstC0_def]
    field_simp [hβ.ne', hγμ.ne']
    ring
  rw [heq]
  exact div_pos (sub_pos.mpr hlead) (mul_pos hβ hγμ)

/-- For `β > \tilde{\beta}_0` with `γ, μ > 0`, the global endemic susceptible fraction `S₁*` is
strictly smaller than the local endemic susceptible fraction `S₀*`. -/
theorem globalEqS_lt_localEqS {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hcrit : localThreshold γ μ < β) :
    globalEqS β γ μ < localEqS β γ μ := by
  have hlead_lt : localLeadPosThreshold γ μ < β :=
    lt_trans (localLeadPosThreshold_lt_localThreshold hγ hμ) hcrit
  have hlead_pos : 0 < localLeadPosThreshold γ μ := by
    simp only [localLeadPosThreshold_def]; positivity
  have hβ : 0 < β := lt_trans hlead_pos hlead_lt
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hS1_pos : 0 < globalEqS β γ μ := by
    simp only [globalEqS_def]; positivity
  have hS1_3 : globalEqS β γ μ + 3 ≠ 0 := by linarith
  have hP0_S1 : (localQuadP0 β γ μ).eval (globalEqS β γ μ) < 0 := by
    rw [localQuadP0_eval_eq_mul_localFactorG0 hβ.ne' hS1_pos.ne' hS1_3]
    exact mul_neg_of_pos_of_neg (by positivity) (localFactorG0_at_globalEqS_neg hβ hγ hμ)
  have hP0_S0 : (localQuadP0 β γ μ).eval (localEqS β γ μ) = 0 :=
    localEqS_isRoot hγ hμ hlead_lt
  have hS0_pos : 0 < localEqS β γ μ := localEqS_pos hγ hμ hlead_lt
  have ha : 0 < 12 + localConstC0 β γ μ := twelve_add_localConstC0_pos hγ hμ hlead_lt
  have hb : 0 < (12 + localConstC0 β γ μ) * (localEqS β γ μ + globalEqS β γ μ) +
      (3 * localConstC0 β γ μ - 3 * μ / β) := by
    have hlin : (12 + localConstC0 β γ μ) * localEqS β γ μ ^ 2 +
        (3 * localConstC0 β γ μ - 3 * μ / β) * localEqS β γ μ - 9 * μ / β = 0 := by
      simpa only [localQuadP0_eval] using hP0_S0
    have hsum : ((12 + localConstC0 β γ μ) * localEqS β γ μ +
        (3 * localConstC0 β γ μ - 3 * μ / β)) * localEqS β γ μ = 9 * μ / β := by
      linarith
    have hpos1 : 0 < (12 + localConstC0 β γ μ) * localEqS β γ μ +
        (3 * localConstC0 β γ μ - 3 * μ / β) := by
      by_contra hle
      push Not at hle
      have hle2 : ((12 + localConstC0 β γ μ) * localEqS β γ μ +
          (3 * localConstC0 β γ μ - 3 * μ / β)) * localEqS β γ μ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hS0_pos.le
      have hpos3 : 0 < 9 * μ / β := by positivity
      linarith
    have hpos2 : 0 < (12 + localConstC0 β γ μ) * globalEqS β γ μ := mul_pos ha hS1_pos
    linarith
  have hdiff : (localQuadP0 β γ μ).eval (localEqS β γ μ) -
      (localQuadP0 β γ μ).eval (globalEqS β γ μ) =
      (localEqS β γ μ - globalEqS β γ μ) *
        ((12 + localConstC0 β γ μ) * (localEqS β γ μ + globalEqS β γ μ) +
          (3 * localConstC0 β γ μ - 3 * μ / β)) := by
    simp only [localQuadP0_eval]
    ring
  have hprod_pos : 0 < (localEqS β γ μ - globalEqS β γ μ) *
      ((12 + localConstC0 β γ μ) * (localEqS β γ μ + globalEqS β γ μ) +
        (3 * localConstC0 β γ μ - 3 * μ / β)) := by
    linarith
  have hsub_pos : 0 < localEqS β γ μ - globalEqS β γ μ :=
    (mul_pos_iff_of_pos_right hb).mp hprod_pos
  linarith

/-- Derivative of `p ↦ eqActivePairRatio β γ μ p (S_star p)` at `p = 0` equals `S₁* - S₀*`
for any curve `S_star` differentiable at `0` with `S_star 0 = S₀*`. -/
theorem hasDerivAt_eqActivePairRatio_zero {β γ μ d : ℝ} {S_star : ℝ → ℝ}
    (hS : HasDerivAt S_star d 0) (hS0 : S_star 0 = localEqS β γ μ) :
    HasDerivAt (fun p : ℝ ↦ eqActivePairRatio β γ μ p (S_star p))
      (globalEqS β γ μ - localEqS β γ μ) 0 := by
  have hnum : HasDerivAt (fun p : ℝ ↦ (γ + μ) / β - p * S_star p)
      (-localEqS β γ μ) 0 := by
    have hmul : HasDerivAt (fun p : ℝ ↦ p * S_star p) (1 * S_star 0 + 0 * d) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul hS
    convert (hasDerivAt_const (0 : ℝ) ((γ + μ) / β)).sub hmul using 1
    rw [hS0]
    ring
  have hden : HasDerivAt (fun p : ℝ ↦ 1 - p) (0 - 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
  have hden' : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) 0 := by
    simpa [sub_eq_add_neg] using hden
  have hdiv := hnum.div hden' (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hfun : (fun p : ℝ ↦ eqActivePairRatio β γ μ p (S_star p)) =
      (fun p : ℝ ↦ (γ + μ) / β - p * S_star p) / (fun p : ℝ ↦ 1 - p) := by
    ext p; simp only [eqActivePairRatio_def, Pi.div_apply]; ring
  have hval : (-localEqS β γ μ * (1 - 0) - ((γ + μ) / β - 0 * S_star 0) * (-1)) / (1 - 0) ^ 2 =
      globalEqS β γ μ - localEqS β γ μ := by
    simp only [globalEqS_def, hS0]; ring
  rwa [hfun, ← hval]

private lemma mixedQuinticP_zero_eval_eq_localQuadP0 (β γ μ S : ℝ) :
    (mixedQuinticP β γ μ 0).eval S = (localQuadP0 β γ μ).eval S := by
  simp only [mixedQuinticP_eval, eqSusceptibleDenom_def, eqActivePairs_def,
    localQuadP0_eval, localConstC0_def]
  ring

/-- Existence of a local $C^1$ equilibrium root branch `p ↦ S_star p` near `p = 0` via the
implicit function theorem, together with strict negativity of the active pair fraction
derivative `d/dp ρ_p*|_{p=0} = S₁* - S₀* < 0` for `β > \tilde{\beta}_0`. -/
theorem exists_smooth_equilibrium_branch_and_activePair_deriv {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hcrit : localThreshold γ μ < β) :
    ∃ S_star : ℝ → ℝ,
      S_star 0 = localEqS β γ μ ∧
      (∀ᶠ p in nhds (0 : ℝ), (mixedQuinticP β γ μ p).eval (S_star p) = 0) ∧
      HasDerivAt (fun p : ℝ ↦ eqActivePairRatio β γ μ p (S_star p))
        (globalEqS β γ μ - localEqS β γ μ) 0 ∧
      globalEqS β γ μ - localEqS β γ μ < 0 := by
  have hlead_lt : localLeadPosThreshold γ μ < β :=
    lt_trans (localLeadPosThreshold_lt_localThreshold hγ hμ) hcrit
  have hlead_pos : 0 < localLeadPosThreshold γ μ := by
    simp only [localLeadPosThreshold_def]; positivity
  have hβ : 0 < β := lt_trans hlead_pos hlead_lt
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  set S₀ := localEqS β γ μ
  let F : ℝ × ℝ → ℝ := fun z ↦ (mixedQuinticP β γ μ z.1).eval z.2
  have hF0 : F (0, S₀) = 0 := by
    dsimp only [F, S₀]
    rw [mixedQuinticP_zero_eval_eq_localQuadP0]
    exact localEqS_isRoot hγ hμ hlead_lt
  have hcd : ContDiffAt ℝ 1 F (0, S₀) := by
    have hq_ne : (1 - ((0, S₀) : ℝ × ℝ).1) * β ≠ 0 := by norm_num [hβ.ne']
    have hγμ_ne : γ + μ ≠ 0 := hγμ.ne'
    have hp : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ z.1) (0, S₀) := contDiffAt_fst
    have hS : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ z.2) (0, S₀) := contDiffAt_snd
    have hQ_cd : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ eqSusceptibleDenom β γ μ z.1 z.2) (0, S₀) := by
      simp only [eqSusceptibleDenom_def]
      fun_prop
    have hk_cd : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ z.1 * β / (γ + μ)) (0, S₀) :=
      (hp.mul contDiffAt_const).div contDiffAt_const hγμ_ne
    have hq1_cd : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ 4 * μ / ((1 - z.1) * β)) (0, S₀) :=
      contDiffAt_const.div ((contDiffAt_const.sub hp).mul contDiffAt_const) hq_ne
    have hq2_cd : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ 4 * (γ + μ) / ((1 - z.1) * β)) (0, S₀) :=
      contDiffAt_const.div ((contDiffAt_const.sub hp).mul contDiffAt_const) hq_ne
    have h1kS_cd : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ 1 - z.1 * β / (γ + μ) * z.2) (0, S₀) :=
      contDiffAt_const.sub (hk_cd.mul hS)
    have hY_cd : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ eqActivePairs β γ μ z.1 z.2) (0, S₀) := by
      simp only [eqActivePairs_def]
      exact (hq1_cd.mul h1kS_cd).mul (contDiffAt_const.sub hS)
    have hF_eq : F = fun z : ℝ × ℝ ↦
        4 * (z.1 * β / (γ + μ)) * z.2 ^ 3 + 12 * z.2 ^ 2 +
          eqSusceptibleDenom β γ μ z.1 z.2 *
            (4 * μ / (γ + μ) * z.2 -
              (4 * μ / ((1 - z.1) * β) + z.2 + 4 * (γ + μ) / ((1 - z.1) * β) * z.2 -
                1 / 4 * eqActivePairs β γ μ z.1 z.2) *
                (1 - z.1 * β / (γ + μ) * z.2)) := by
      ext z
      exact mixedQuinticP_eval β γ μ z.1 z.2
    rw [hF_eq]
    refine (((contDiffAt_const.mul hk_cd).mul (hS.pow 3)).add
      (contDiffAt_const.mul (hS.pow 2))).add
      (hQ_cd.mul ((contDiffAt_const.mul hS).sub
        ((((hq1_cd.add hS).add (hq2_cd.mul hS)).sub (contDiffAt_const.mul hY_cd)).mul h1kS_cd)))
  have dfu : HasStrictFDerivAt F (fderiv ℝ F (0, S₀)) (0, S₀) :=
    hcd.hasStrictFDerivAt_fderiv one_ne_zero
  set dS : ℝ := 2 * (12 + localConstC0 β γ μ) * S₀ + (3 * localConstC0 β γ μ - 3 * μ / β)
  have hdS_pos : 0 < dS := by
    have ha : 0 < 12 + localConstC0 β γ μ := twelve_add_localConstC0_pos hγ hμ hlead_lt
    have ha0 : 12 + localConstC0 β γ μ ≠ 0 := ha.ne'
    set c := localConstC0 β γ μ - μ / β
    set D := c ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ)
    have hD_pos : 0 < D := by
      dsimp only [D]
      have h1 : 0 ≤ c ^ 2 := sq_nonneg c
      have h2 : 0 < 4 * μ / β * (12 + localConstC0 β γ μ) := by positivity
      linarith
    have hdS_eq : dS = 3 * √D := by
      dsimp only [dS, S₀, c, D]
      rw [localEqS_def]
      field_simp [ha0]
      ring
    rw [hdS_eq]
    positivity
  have hpartS : (fderiv ℝ F (0, S₀)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dS := by
    have hslice : HasFDerivAt (fun S : ℝ ↦ F (0, S))
        ((fderiv ℝ F (0, S₀)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) S₀ :=
      dfu.hasFDerivAt.comp S₀ ((hasFDerivAt_const (0 : ℝ) S₀).prodMk (hasFDerivAt_id S₀))
    have hslice2 : HasFDerivAt (fun S : ℝ ↦ F (0, S))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dS) S₀ := by
      have hderiv : HasDerivAt (fun S : ℝ ↦ (localQuadP0 β γ μ).eval S) dS S₀ := by
        have hp0 : (fun S : ℝ ↦ (localQuadP0 β γ μ).eval S) =
            fun S : ℝ ↦ (12 + localConstC0 β γ μ) * S ^ 2 +
              (3 * localConstC0 β γ μ - 3 * μ / β) * S - 9 * μ / β := by
          ext S; exact localQuadP0_eval β γ μ S
        have hderiv' : HasDerivAt (fun S : ℝ ↦
            (12 + localConstC0 β γ μ) * S ^ 2 +
              (3 * localConstC0 β γ μ - 3 * μ / β) * S - 9 * μ / β)
            ((12 + localConstC0 β γ μ) * ((2 : ℕ) * S₀ ^ (2 - 1)) +
              (3 * localConstC0 β γ μ - 3 * μ / β) * 1 - 0) S₀ :=
          (((hasDerivAt_pow 2 S₀).const_mul (12 + localConstC0 β γ μ)).add
            ((hasDerivAt_id S₀).const_mul (3 * localConstC0 β γ μ - 3 * μ / β))).sub
            (hasDerivAt_const S₀ (9 * μ / β))
        have hdS_val : (12 + localConstC0 β γ μ) * ((2 : ℕ) * S₀ ^ (2 - 1)) +
            (3 * localConstC0 β γ μ - 3 * μ / β) * 1 - 0 = dS := by
          dsimp only [dS]; norm_num; ring
        rw [hp0, ← hdS_val]
        exact hderiv'
      have hfun : (fun S : ℝ ↦ F (0, S)) = fun S : ℝ ↦ (localQuadP0 β γ μ).eval S := by
        ext S; exact mixedQuinticP_zero_eval_eq_localQuadP0 β γ μ S
      rw [hfun]
      exact hderiv.hasFDerivAt
    exact hslice.unique hslice2
  have if₂u : ((fderiv ℝ F (0, S₀)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hpartS]
    refine ⟨(ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 dS hdS_pos.ne')).toContinuousLinearEquiv, ?_⟩
    ext
    simp [ContinuousLinearMap.smulRight_apply]
  let S_star := dfu.implicitFunctionOfProdDomain if₂u
  have hS_star_0 : S_star 0 = S₀ := by
    have hiff := (dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u).self_of_nhds
    dsimp only [S_star]
    exact hiff.mp rfl
  have hS_star_root : ∀ᶠ p in nhds (0 : ℝ), F (p, S_star p) = 0 := by
    filter_upwards [dfu.eventually_apply_implicitFunctionOfProdDomain if₂u] with p hp
    rwa [hF0] at hp
  have hS_star_deriv : HasDerivAt S_star
      (((-(fderiv ℝ F (0, S₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L
        (fderiv ℝ F (0, S₀) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ))) 1) 0 :=
    (dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u).hasFDerivAt.hasDerivAt
  refine ⟨S_star, hS_star_0, hS_star_root,
    hasDerivAt_eqActivePairRatio_zero hS_star_deriv hS_star_0,
    sub_neg.mpr (globalEqS_lt_localEqS hγ hμ hcrit)⟩

/-! ### Strict interior reduction of active pair fraction for `0 < p < 1` -/

/-- For all `0 < β, γ, μ` and `0 ≤ p < 1`, `G_p(S₁*) < 0` and `P_p(S₁*) < 0`. -/
theorem eqFactorG_at_globalEqS_neg {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    eqFactorG β γ μ p (globalEqS β γ μ) < 0 ∧
      (mixedQuinticP β γ μ p).eval (globalEqS β γ μ) < 0 := by
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  set r := globalEqS β γ μ
  have hr_pos : 0 < r := by dsimp only [r]; rw [globalEqS_def]; positivity
  have hQ_pos : 0 < eqSusceptibleDenom β γ μ p r := by
    simp only [eqSusceptibleDenom_def, r, globalEqS_def]
    have hQ_eq : (γ + μ) / β + 3 + p * β / (γ + μ) * ((γ + μ) / β) * (1 - (γ + μ) / β) =
        3 + p + (1 - p) * ((γ + μ) / β) := by
      field_simp [hβ.ne', hγμ.ne']
      ring
    rw [hQ_eq]
    positivity
  have hG_eq : eqFactorG β γ μ p r =
      -(1 - p) * (γ / (γ + μ) + μ / (γ + μ) * r +
        4 * r ^ 2 / eqSusceptibleDenom β γ μ p r) := by
    simp only [eqFactorG_def, eqSusceptiblePairs_def, eqActivePairs_def, r, globalEqS_def]
    have hQ_simp : eqSusceptibleDenom β γ μ p ((γ + μ) / β) =
        3 + p + (1 - p) * ((γ + μ) / β) := by
      simp only [eqSusceptibleDenom_def]
      field_simp [hβ.ne', hγμ.ne']
      ring
    have hQ_simp_ne : 3 + p + (1 - p) * ((γ + μ) / β) ≠ 0 := by
      have hterm : 0 < (1 - p) * ((γ + μ) / β) := by positivity
      linarith
    rw [hQ_simp]
    field_simp [hβ.ne', hγμ.ne', hq.ne', hQ_simp_ne]
    ring
  have hG_neg : eqFactorG β γ μ p r < 0 := by
    rw [hG_eq]
    have hbr : 0 < γ / (γ + μ) + μ / (γ + μ) * r +
        4 * r ^ 2 / eqSusceptibleDenom β γ μ p r := by positivity
    nlinarith
  refine ⟨hG_neg, ?_⟩
  rw [mixedQuinticP_eval_eq_mul_eqFactorG hβ.ne' hγμ.ne' hq.ne' hr_pos.ne' hQ_pos.ne']
  exact mul_neg_of_pos_of_neg (mul_pos hr_pos hQ_pos) hG_neg

/-- For any intermediate locality `0 < p < 1` and any endemic equilibrium `S ∈ (S₁*, 1)`,
the equilibrium fraction of active pairs satisfies `ρ_p*(S) < ρ₀* = ρ₁* = S₁*`. -/
theorem eqActivePairRatio_lt_extremal {β γ μ p S : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hS : globalEqS β γ μ < S) :
    eqActivePairRatio β γ μ p S < globalEqS β γ μ := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rw [eqActivePairRatio_def, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hq]
  simp only [globalEqS_def] at hS ⊢
  nlinarith

/-- Strict threshold ordering `\tilde{\beta}_1 < \tilde{\beta}_p` for `0 < p < 1`. -/
theorem globalThreshold_lt_mixedThreshold {γ μ p : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    globalThreshold γ μ < mixedThreshold γ μ p := by
  rw [globalThreshold_def]
  exact add_lt_mixedThreshold hγ hμ hp0 hp1

/-- For any intermediate locality `0 < p < 1` and supercritical transmission rate
`β > \tilde{\beta}_p`, there exists a positive interior endemic equilibrium
`(S*, I*, X*, Y*)` of `pairModelRHS β γ μ p` with `S* ∈ (S₁*, 1)` whose active pair fraction
`ρ_p* = Y* / (4 I*)` is strictly smaller than the extremal value `ρ₀* = ρ₁* = S₁*`. -/
theorem exists_mixedEndemicEq_activePairRatio_lt_extremal {β γ μ p : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : mixedThreshold γ μ p < β) :
    ∃ S ∈ Set.Ioo (globalEqS β γ μ) 1,
      (mixedQuinticP β γ μ p).eval S = 0 ∧
      pairModelRHS β γ μ p
        ![S, eqInfected γ μ S, eqSusceptiblePairs β γ μ p S, eqActivePairs β γ μ p S] = 0 ∧
      0 < eqInfected γ μ S ∧
      0 < eqSusceptiblePairs β γ μ p S ∧
      0 < eqActivePairs β γ μ p S ∧
      activePairRatio (eqInfected γ μ S) (eqActivePairs β γ μ p S) < globalEqS β γ μ := by
  have hβ : 0 < β := lt_trans (mixedThreshold_pos hγ hμ hp0 hp1) hcrit
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hglob_lt : globalThreshold γ μ < β :=
    lt_trans (globalThreshold_lt_mixedThreshold hγ hμ hp0 hp1) hcrit
  have hS1_pos : 0 < globalEqS β γ μ := by simp only [globalEqS_def]; positivity
  have hS1_lt1 : globalEqS β γ μ < 1 := by
    simp only [globalEqS_def, globalThreshold_def] at hglob_lt ⊢
    exact (div_lt_one hβ).mpr hglob_lt
  have hP_lo : (mixedQuinticP β γ μ p).eval (globalEqS β γ μ) < 0 :=
    (eqFactorG_at_globalEqS_neg hβ hγ hμ hp0.le hp1).2
  have hP_hi : 0 < (mixedQuinticP β γ μ p).eval 1 :=
    (mixedQuinticP_eval_one_pos_iff hβ hγ hμ hp0 hp1).mpr hcrit
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((mixedQuinticP β γ μ p).eval (globalEqS β γ μ))
      ((mixedQuinticP β γ μ p).eval 1) := ⟨hP_lo.le, hP_hi.le⟩
  have hcont : Continuous (fun S : ℝ ↦ (mixedQuinticP β γ μ p).eval S) := by
    simp only [mixedQuinticP_eval, eqSusceptibleDenom_def, eqActivePairs_def]
    fun_prop
  obtain ⟨S, ⟨hS_ge, hS_le⟩, hPS⟩ :=
    intermediate_value_Icc hS1_lt1.le hcont.continuousOn h0_mem
  dsimp only at hPS
  have hSne_lo : S ≠ globalEqS β γ μ := by rintro rfl; linarith
  have hSne_hi : S ≠ 1 := by rintro rfl; linarith
  have hS_gt : globalEqS β γ μ < S := lt_of_le_of_ne hS_ge hSne_lo.symm
  have hS_lt1 : S < 1 := lt_of_le_of_ne hS_le hSne_hi
  have hS0 : 0 < S := lt_trans hS1_pos hS_gt
  have hS_mem : S ∈ Set.Ioo (0 : ℝ) 1 := ⟨hS0, hS_lt1⟩
  have hQ : 0 < eqSusceptibleDenom β γ μ p S :=
    eqSusceptibleDenom_pos hβ hγ hμ hp0.le ⟨hS0.le, hS_lt1.le⟩
  have hG : eqFactorG β γ μ p S = 0 := by
    have hmul := mixedQuinticP_eval_eq_mul_eqFactorG hβ.ne' hγμ.ne' hq.ne' hS0.ne' hQ.ne'
    rw [hPS] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left (mul_ne_zero hS0.ne' hQ.ne')
  have hF : eqResidualF β γ μ p S = 0 := by
    rw [eqResidualF_eq_mul_eqFactorG hβ.ne' hγμ.ne' hq.ne' hS0.ne', hG, mul_zero]
  have hrhs : pairModelRHS β γ μ p
      ![S, eqInfected γ μ S, eqSusceptiblePairs β γ μ p S, eqActivePairs β γ μ p S] = 0 :=
    (pairModelRHS_eq_zero_iff hβ.ne' hμ.ne' hγμ.ne' hq.ne' hS0.ne' hQ.ne').mpr
      ⟨rfl, rfl, rfl, hF⟩
  have hI : 0 < eqInfected γ μ S := by
    simp only [eqInfected_def]
    have : 0 < 1 - S := sub_pos.mpr hS_lt1
    positivity
  have hX : 0 < eqSusceptiblePairs β γ μ p S := by
    simp only [eqSusceptiblePairs_def]
    positivity
  have hY : 0 < eqActivePairs β γ μ p S :=
    (eqActivePairs_pos_of_eqFactorG_eq_zero hβ hγ hμ hp0 hp1 hS_mem hG).2
  have hrho : activePairRatio (eqInfected γ μ S) (eqActivePairs β γ μ p S) < globalEqS β γ μ := by
    rw [activePairRatio_eq_eqActivePairRatio hβ.ne' hμ.ne' hγμ.ne' hq.ne' hSne_hi]
    exact eqActivePairRatio_lt_extremal hp0 hp1 hS_gt
  exact ⟨S, ⟨hS_gt, hS_lt1⟩, hPS, hrhs, hI, hX, hY, hrho⟩

/-! ### Compiling counterexample for Section 3.3 leading-coefficient erratum -/

/-- Simplified formula `p^3 β^2 / ((1 - p)(γ + μ)^3)` written in Section 3.3 (line 277) of
`arXiv:2202.00322v1`, which omits the factor `μ` from the numerator. -/
noncomputable def paperReportedQuinticLeadCoeff (β γ μ p : ℝ) : ℝ :=
  p ^ 3 * β ^ 2 / ((1 - p) * (γ + μ) ^ 3)

/-- Unfolding lemma for `paperReportedQuinticLeadCoeff`. -/
theorem paperReportedQuinticLeadCoeff_def (β γ μ p : ℝ) :
    paperReportedQuinticLeadCoeff β γ μ p =
      p ^ 3 * β ^ 2 / ((1 - p) * (γ + μ) ^ 3) := by
  unfold paperReportedQuinticLeadCoeff; rfl

/-- Counterexample on genuine parameters `(β, γ, μ, p) = (3, 1, 1/2, 1/2)` showing that
`(mixedQuinticP β γ μ p).leadingCoeff = 1 / 3 ≠ 2 / 3 = paperReportedQuinticLeadCoeff β γ μ p`. -/
theorem errata_quinticLeadingCoeff_counterexample :
    (mixedQuinticP 3 1 (1 / 2) (1 / 2)).leadingCoeff = 1 / 3 ∧
      paperReportedQuinticLeadCoeff 3 1 (1 / 2) (1 / 2) = 2 / 3 ∧
      (mixedQuinticP 3 1 (1 / 2) (1 / 2)).leadingCoeff ≠
        paperReportedQuinticLeadCoeff 3 1 (1 / 2) (1 / 2) := by
  have htrue : (mixedQuinticP 3 1 (1 / 2) (1 / 2)).leadingCoeff = 1 / 3 := by
    rw [mixedQuinticP_leadingCoeff (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have hrep : paperReportedQuinticLeadCoeff 3 1 (1 / 2) (1 / 2) = 2 / 3 := by
    simp only [paperReportedQuinticLeadCoeff_def]
    norm_num
  refine ⟨htrue, hrep, ?_⟩
  rw [htrue, hrep]
  norm_num

end Papers.arxiv_2202_00322
