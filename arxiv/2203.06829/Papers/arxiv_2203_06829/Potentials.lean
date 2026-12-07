module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v1),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.ClassicSchemes
public import Papers.arxiv_2203_06829.SecondOrderStability

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Double-Well and Flory–Huggins Potentials and Benchmark Instantiations

Analytical potential theory and joint scheme instantiations for the two nonlinear free-energy
potentials studied in Ju–Li–Qiao (`arXiv:2203.06829v1`, Section 4):

1. **Polynomial double-well potential**:
   $F(u) = \frac{1}{4}(u^2 - 1)^2$ and reaction $f(u) = -F'(u) = u - u^3$, with exact MBP threshold
   $\beta = 1$, derivative supremum norm $\|f'\|_{C[-1, 1]} = 2$, potential lower bound $C_* = 0$,
   and exact stabilized split-energy lower-bound constant $C_0 = \frac{1}{4}(\kappa^2 + 2\kappa)$
   attained at $u = \pm\sqrt{1 + \kappa}$ when $1 + \kappa \ge 0$.
2. **Flory–Huggins logarithmic potential**:
   $F(u) = \frac{\theta}{2}[(1 + u)\ln(1 + u) + (1 - u)\ln(1 - u)] - \frac{\theta_c}{2} u^2$ and
   reaction $f(u) = -F'(u) = \frac{\theta}{2}\ln\frac{1 - u}{1 + u} + \theta_c u$ on $(-1, 1)$ for
   $0 < \theta < \theta_c$, including local $C^k$ regularity on $(-1, 1)$, existence and uniqueness
   of the positive equilibrium root $\beta \in (0, 1)$ of $f(\beta) = 0$, exact derivative supremum
   norm $\|f'\|_{C[-\beta, \beta]} = \max(|\theta_c - \theta|,
   |\theta_c - \theta / (1 - \beta^2)|)$, stabilized split-energy lower-bound constant
   $C_0 = -F(\alpha) + \frac{\kappa}{2}\alpha^2$ at the unique root $\alpha \in (0, 1)$ of
   $f(\alpha) + \kappa\alpha = 0$, and certified root/derivative enclosures under standard Lean
   axioms at $(\theta, \theta_c) = (4 / 5, 8 / 5)$ giving $0.9575 < \beta < 0.95753$ and
   $\|f'\|_{C[-\beta, \beta]} \le 8.02$.
3. **Joint benchmark instantiations for `sESAV1` and `sESAV2`**:
   smooth $1$-periodic spatially non-constant initial datum
   $u_{\mathrm{init}}(x, y) = \frac{1}{10}\sin(2\pi x)\sin(2\pi y)$ on $\Omega = (0, 1)^2$ with
   $\varepsilon = 1 / 100$ and terminal time $T = 2$, simultaneously certifying unique rollout
   solvability, unconditional modified-energy dissipation, the discrete maximum bound principle
   (strictly separating Flory–Huggins iterates from the logarithmic singularities $\pm 1$),
   uniform two-sided `savWeight` bounds $0 < G_* \le g \le G^*$, and discrete $H^2$ /
   time-difference stability for both `sESAV1` and `sESAV2`.

## Main declarations

* **Double-well potential and split-energy bounds**:
  `doubleWellPotential`, `doubleWellReaction`,
  `hasDerivAt_doubleWellPotential`,
  `contDiff_doubleWellPotential`, `contDiff_doubleWellReaction`,
  `satisfiesMBPCondition_doubleWellReaction`,
  `derivSupNorm_doubleWellReaction`,
  `potentialLowerBound_doubleWellPotential`,
  `doubleWellSplitBound`, `doubleWell_split_ge`,
  `doubleWell_split_eq_at_sqrt`,
  `allenCahnSplitEnergy_doubleWell_ge`,
  `discreteSplitPotentialEnergy_doubleWell_ge`,
  `classicSAVModifiedEnergy_doubleWell_sqrt`.
* **Flory–Huggins logarithmic potential, equilibrium root, and split-energy bounds**:
  `floryHugginsPotential`, `floryHugginsReaction`,
  `hasDerivAt_floryHugginsPotential`,
  `hasDerivAt_floryHugginsReaction`,
  `contDiffAt_floryHugginsPotential`,
  `contDiffAt_floryHugginsReaction`,
  `existsUnique_floryHuggins_pos_root`, `floryHugginsBeta`,
  `floryHugginsBeta_mem_Ioo`,
  `floryHugginsReaction_floryHugginsBeta`,
  `floryHugginsBeta_unique`,
  `satisfiesMBPCondition_floryHugginsReaction`,
  `derivSupNorm_floryHugginsReaction`,
  `floryHugginsPotential_ge_at_beta`,
  `potentialLowerBound_floryHugginsPotential`,
  `floryHugginsSplitBound`, `floryHuggins_split_ge`,
  `allenCahnSplitEnergy_floryHuggins_ge`,
  `discreteSplitPotentialEnergy_floryHuggins_ge`,
  `classicSAVModifiedEnergy_floryHuggins_sqrt`,
  `floryHugginsBeta_benchmark_bounds`,
  `derivSupNorm_floryHuggins_benchmark_le`.
* **Benchmark initial datum and joint `sESAV1` / `sESAV2` instantiations**:
  `benchmarkInit`, `contDiff_benchmarkInit`,
  `isPeriodic2D_benchmarkInit`, `abs_benchmarkInit_le`,
  `gridRestrict_benchmarkInit_four_ne`,
  `doubleWell_section4_benchmark`,
  `floryHuggins_section4_benchmark`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Section 4.1 double-well potential (lines 2012–2018): `doubleWellPotential`,
    `doubleWellReaction`, `hasDerivAt_doubleWellPotential`,
    `satisfiesMBPCondition_doubleWellReaction`, `derivSupNorm_doubleWellReaction`,
    `doubleWellSplitBound`, `doubleWell_split_ge`, `doubleWell_split_eq_at_sqrt`,
    `allenCahnSplitEnergy_doubleWell_ge`, `discreteSplitPotentialEnergy_doubleWell_ge`,
    `classicSAVModifiedEnergy_doubleWell_sqrt`.
  * Section 4.1 Flory–Huggins potential (lines 2019–2034): `floryHugginsPotential`,
    `floryHugginsReaction`, `hasDerivAt_floryHugginsPotential`,
    `hasDerivAt_floryHugginsReaction`, `existsUnique_floryHuggins_pos_root`,
    `floryHugginsBeta`, `satisfiesMBPCondition_floryHugginsReaction`,
    `derivSupNorm_floryHugginsReaction`, `floryHugginsSplitBound`, `floryHuggins_split_ge`,
    `allenCahnSplitEnergy_floryHuggins_ge`, `discreteSplitPotentialEnergy_floryHuggins_ge`,
    `floryHugginsBeta_benchmark_bounds`, `derivSupNorm_floryHuggins_benchmark_le`.
  * Section 4.1 initial datum and benchmarks (lines 2040–2056): `benchmarkInit`,
    `doubleWell_section4_benchmark`, `floryHuggins_section4_benchmark`.

## Formalization Notes

None (uses the repaired 2D `sESAV2` time-step threshold `sESAV2TimeStepBound`
from `Papers/arxiv_2203_06829/SecondOrderScheme.lean`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_06829

/-! ### 1. Double-Well Potential Analytical Theory -/

section DoubleWell

/-- Quartic double-well free-energy density $F(u) = \frac{1}{4}(u^2 - 1)^2$. -/
@[expose]
noncomputable def doubleWellPotential (u : ℝ) : ℝ := (1 / 4) * (u ^ 2 - 1) ^ 2

/-- Definitional unfolding of `doubleWellPotential`. -/
theorem doubleWellPotential_def (u : ℝ) :
    doubleWellPotential u = (1 / 4) * (u ^ 2 - 1) ^ 2 := rfl

@[simp, grind =] theorem doubleWellPotential_neg (u : ℝ) :
    doubleWellPotential (-u) = doubleWellPotential u := by
  rw [doubleWellPotential_def, doubleWellPotential_def, neg_sq]

@[simp, grind =] theorem doubleWellPotential_zero : doubleWellPotential 0 = 1 / 4 := by
  rw [doubleWellPotential_def]; norm_num

@[simp, grind =] theorem doubleWellPotential_one : doubleWellPotential 1 = 0 := by
  rw [doubleWellPotential_def]; norm_num

/-- Vanishing of `doubleWellPotential` at the equilibrium $-1$. -/
@[grind =] theorem doubleWellPotential_neg_one : doubleWellPotential (-1) = 0 := by
  rw [doubleWellPotential_def]; norm_num

/-- Global nonnegativity $0 \le F(u)$ of the quartic double-well potential. -/
theorem doubleWellPotential_nonneg (u : ℝ) : 0 ≤ doubleWellPotential u := by
  rw [doubleWellPotential_def]; positivity

/-- Cubic Allen–Cahn reaction term $f(u) = -F'(u) = u - u^3$ associated with
`doubleWellPotential`. -/
@[expose]
noncomputable def doubleWellReaction (u : ℝ) : ℝ := u - u ^ 3

/-- Definitional unfolding of `doubleWellReaction`. -/
theorem doubleWellReaction_def (u : ℝ) : doubleWellReaction u = u - u ^ 3 := rfl

@[simp, grind =] theorem doubleWellReaction_neg (u : ℝ) :
    doubleWellReaction (-u) = -doubleWellReaction u := by
  rw [doubleWellReaction_def, doubleWellReaction_def]; ring

@[simp, grind =] theorem doubleWellReaction_zero : doubleWellReaction 0 = 0 := by
  rw [doubleWellReaction_def]; norm_num

@[simp, grind =] theorem doubleWellReaction_one : doubleWellReaction 1 = 0 := by
  rw [doubleWellReaction_def]; norm_num

/-- Vanishing of `doubleWellReaction` at the equilibrium $-1$. -/
@[grind =] theorem doubleWellReaction_neg_one : doubleWellReaction (-1) = 0 := by
  rw [doubleWellReaction_def]; norm_num

/-- Exact derivative relation $F'(u) = -f(u)$ for `doubleWellPotential` and
`doubleWellReaction`. -/
theorem hasDerivAt_doubleWellPotential (u : ℝ) :
    HasDerivAt doubleWellPotential (-doubleWellReaction u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * u) u :=
    ((hasDerivAt_pow 2 u).sub_const 1).congr_deriv (by ring)
  exact ((h1.pow 2).const_mul (1 / 4)).congr_deriv (by rw [doubleWellReaction_def]; ring)

/-- Pointwise `deriv` identity `deriv doubleWellPotential u = -doubleWellReaction u`. -/
theorem deriv_doubleWellPotential (u : ℝ) :
    deriv doubleWellPotential u = -doubleWellReaction u :=
  (hasDerivAt_doubleWellPotential u).deriv

/-- Derivative $f'(u) = 1 - 3 u^2$ of `doubleWellReaction`. -/
theorem hasDerivAt_doubleWellReaction (u : ℝ) :
    HasDerivAt doubleWellReaction (1 - 3 * u ^ 2) u :=
  ((hasDerivAt_id u).sub (hasDerivAt_pow 3 u)).congr_deriv (by ring)

/-- Pointwise `deriv` identity `deriv doubleWellReaction u = 1 - 3 * u ^ 2`. -/
theorem deriv_doubleWellReaction (u : ℝ) :
    deriv doubleWellReaction u = 1 - 3 * u ^ 2 :=
  (hasDerivAt_doubleWellReaction u).deriv

/-- Global $C^n$ smoothness of `doubleWellPotential` on $\mathbb{R}$. -/
theorem contDiff_doubleWellPotential {n : WithTop ℕ∞} : ContDiff ℝ n doubleWellPotential := by
  rw [show doubleWellPotential = fun u : ℝ ↦ (1 / 4) * (u ^ 2 - 1) ^ 2 from
    funext doubleWellPotential_def]
  fun_prop

/-- Global $C^n$ smoothness of `doubleWellReaction` on $\mathbb{R}$. -/
theorem contDiff_doubleWellReaction {n : WithTop ℕ∞} : ContDiff ℝ n doubleWellReaction := by
  rw [show doubleWellReaction = fun u : ℝ ↦ u - u ^ 3 from funext doubleWellReaction_def]
  fun_prop

/-- `doubleWellReaction` satisfies the MBP sign condition $f(1) \le 0 \le f(-1)$ at $\beta = 1$. -/
theorem satisfiesMBPCondition_doubleWellReaction :
    SatisfiesMBPCondition 1 doubleWellReaction := by
  rw [satisfiesMBPCondition_def, doubleWellReaction_one, doubleWellReaction_neg_one]
  exact ⟨le_rfl, le_rfl⟩

/-- Exact derivative supremum norm $\|f'\|_{C[-1, 1]} = 2$ for `doubleWellReaction`. -/
theorem derivSupNorm_doubleWellReaction : derivSupNorm 1 doubleWellReaction = 2 := by
  rw [show doubleWellReaction = fun u : ℝ ↦ u - u ^ 3 from funext doubleWellReaction_def]
  exact derivSupNorm_doubleWell_one

/-- Exact potential lower-bound constant $C_* = 0$ for `doubleWellPotential` on $[-1, 1]$. -/
theorem potentialLowerBound_doubleWellPotential (L : ℝ) :
    potentialLowerBound L 1 doubleWellPotential = 0 := by
  rw [potentialLowerBound_def]
  have hsup : sSup ((fun x ↦ -doubleWellPotential x) '' Set.Icc (-1 : ℝ) 1) ≤ 0 := by
    refine csSup_le ⟨-doubleWellPotential 1, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    linarith [doubleWellPotential_nonneg x]
  rw [max_eq_left hsup, mul_zero]

/-- Stabilized split-potential lower-bound constant
$C_0(\kappa) = \frac{\kappa^2 + 2\kappa}{4}$ for `doubleWellPotential`. -/
@[expose]
noncomputable def doubleWellSplitBound (κ : ℝ) : ℝ := (κ ^ 2 + 2 * κ) / 4

/-- Definitional unfolding of `doubleWellSplitBound`. -/
theorem doubleWellSplitBound_def (κ : ℝ) : doubleWellSplitBound κ = (κ ^ 2 + 2 * κ) / 4 := rfl

/-- Nonnegativity $0 \le \frac{\kappa^2 + 2\kappa}{4}$ for $\kappa \ge 0$. -/
theorem doubleWellSplitBound_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ doubleWellSplitBound κ := by
  rw [doubleWellSplitBound_def]; positivity

/-- Completing-the-square identity
$F(u) - \frac{\kappa}{2} u^2 = \frac{1}{4}(u^2 - (1 + \kappa))^2 - \frac{\kappa^2 + 2\kappa}{4}$. -/
theorem doubleWell_split_eq_sq_sub (κ u : ℝ) :
    doubleWellPotential u - (κ / 2) * u ^ 2 =
      (1 / 4) * (u ^ 2 - (1 + κ)) ^ 2 - (κ ^ 2 + 2 * κ) / 4 := by
  rw [doubleWellPotential_def]; ring

/-- Sharp pointwise lower bound
$-\frac{\kappa^2 + 2\kappa}{4} \le F(u) - \frac{\kappa}{2} u^2$ for all $\kappa, u \in \mathbb{R}$.
-/
theorem doubleWell_split_ge (κ u : ℝ) :
    -(κ ^ 2 + 2 * κ) / 4 ≤ doubleWellPotential u - (κ / 2) * u ^ 2 := by
  rw [doubleWell_split_eq_sq_sub]; linarith [sq_nonneg (u ^ 2 - (1 + κ))]

/-- Attainment of the pointwise split-potential lower bound at $u = \sqrt{1 + \kappa}$ whenever
$0 \le 1 + \kappa$. -/
theorem doubleWell_split_eq_at_sqrt {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    doubleWellPotential (Real.sqrt (1 + κ)) - (κ / 2) * (Real.sqrt (1 + κ)) ^ 2 =
      -(κ ^ 2 + 2 * κ) / 4 := by
  rw [doubleWell_split_eq_sq_sub, Real.sq_sqrt hκ]; ring

/-- Continuous stabilized split-energy lower bound
$-\frac{L^2 (\kappa^2 + 2\kappa)}{4} \le E_2(\varphi)$ for `doubleWellPotential` when $0 \le L$
and $\varphi$ is continuous. -/
theorem allenCahnSplitEnergy_doubleWell_ge {L κ : ℝ} {φ : ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hφ : Continuous φ) :
    -(L ^ 2 * (κ ^ 2 + 2 * κ) / 4) ≤ allenCahnSplitEnergy L κ doubleWellPotential φ := by
  rw [allenCahnSplitEnergy_def]
  have hcont : Continuous fun p : ℝ × ℝ ↦ doubleWellPotential (φ p) - (κ / 2) * (φ p) ^ 2 :=
    ((contDiff_doubleWellPotential (n := 1)).continuous.comp hφ).sub
      (continuous_const.mul (hφ.pow 2))
  have hmono := boxIntegral_mono hL
    (continuous_const : Continuous fun _ : ℝ × ℝ ↦ -(κ ^ 2 + 2 * κ) / 4) hcont
    (fun p _ ↦ doubleWell_split_ge κ (φ p))
  rw [boxIntegral_const] at hmono; linarith

/-- Attainment of the continuous split-energy lower bound on the constant state
$\varphi \equiv \sqrt{1 + \kappa}$ when $0 \le 1 + \kappa$. -/
theorem allenCahnSplitEnergy_doubleWell_const_sqrt (L : ℝ) {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    allenCahnSplitEnergy L κ doubleWellPotential (fun _ ↦ Real.sqrt (1 + κ)) =
      -(L ^ 2 * (κ ^ 2 + 2 * κ) / 4) := by
  rw [allenCahnSplitEnergy_def]
  simp only [doubleWell_split_eq_at_sqrt hκ, boxIntegral_const]; ring

/-- Discrete stabilized split-potential energy lower bound
$-\frac{L^2 (\kappa^2 + 2\kappa)}{4} \le E_{2h}(v)$ for `doubleWellPotential` on any 2D periodic
grid `ZMod M × ZMod M` with `M ≠ 0`. -/
theorem discreteSplitPotentialEnergy_doubleWell_ge (L : ℝ) (M : ℕ) [NeZero M]
    (κ : ℝ) (v : ZMod M × ZMod M → ℝ) :
    -(L ^ 2 * (κ ^ 2 + 2 * κ) / 4) ≤
      discreteSplitPotentialEnergy L M κ doubleWellPotential v := by
  rw [discreteSplitPotentialEnergy_def, discreteInner_def]
  have hsum : ∑ _p : ZMod M × ZMod M, (-(κ ^ 2 + 2 * κ) / 4) ≤
      ∑ p : ZMod M × ZMod M, (doubleWellPotential (v p) - (κ / 2) * (v p) ^ 2) * 1 :=
    Finset.sum_le_sum fun p _ ↦ by simpa only [mul_one] using doubleWell_split_ge κ (v p)
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (meshStep L M))
  refine (le_of_eq ?_).trans hmul
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    Nat.cast_mul]
  calc -(L ^ 2 * (κ ^ 2 + 2 * κ) / 4)
      = -(((M : ℝ) ^ 2 * (meshStep L M) ^ 2) * ((κ ^ 2 + 2 * κ) / 4)) := by
          rw [sq_mul_meshStep_sq L M]; ring
    _ = (meshStep L M) ^ 2 * (((M : ℝ) * (M : ℝ)) * (-(κ ^ 2 + 2 * κ) / 4)) := by ring

/-- Exact attainment of the discrete split-potential lower bound on the constant grid state
$v \equiv \sqrt{1 + \kappa}$ whenever $0 \le 1 + \kappa$ (in particular for all $\kappa \ge 0$). -/
theorem discreteSplitPotentialEnergy_doubleWell_const_sqrt (L : ℝ) (M : ℕ) [NeZero M]
    {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    discreteSplitPotentialEnergy L M κ doubleWellPotential (fun _ ↦ Real.sqrt (1 + κ)) =
      -(L ^ 2 * (κ ^ 2 + 2 * κ) / 4) := by
  rw [discreteSplitPotentialEnergy_def, discreteInner_def]
  simp only [doubleWell_split_eq_at_sqrt hκ, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
  calc (meshStep L M) ^ 2 * (((M : ℝ) * (M : ℝ)) * (-(κ ^ 2 + 2 * κ) / 4))
      = -(((M : ℝ) ^ 2 * (meshStep L M) ^ 2) * ((κ ^ 2 + 2 * κ) / 4)) := by ring
    _ = -(L ^ 2 * (κ ^ 2 + 2 * κ) / 4) := by rw [sq_mul_meshStep_sq L M]; ring

/-- Unconditional positivity of the classic SAV radicand $E_{2h}(v) + \delta > 0$ and exact
consistency of `classicSAVModifiedEnergy` with `discreteAllenCahnEnergy` for `doubleWellPotential`
whenever $\delta > \frac{L^2 (\kappa^2 + 2\kappa)}{4}$. -/
theorem classicSAVModifiedEnergy_doubleWell_sqrt {L ε κ δ : ℝ} {M : ℕ} [NeZero M]
    (hδ : L ^ 2 * (κ ^ 2 + 2 * κ) / 4 < δ) (v : ZMod M × ZMod M → ℝ) :
    0 < discreteSplitPotentialEnergy L M κ doubleWellPotential v + δ ∧
      classicSAVModifiedEnergy L M ε κ δ v
          (Real.sqrt (discreteSplitPotentialEnergy L M κ doubleWellPotential v + δ)) =
        discreteAllenCahnEnergy L M ε doubleWellPotential v := by
  have hpos : 0 < discreteSplitPotentialEnergy L M κ doubleWellPotential v + δ := by
    linarith [discreteSplitPotentialEnergy_doubleWell_ge L M κ v]
  exact ⟨hpos, classicSAVModifiedEnergy_sqrt hpos.le⟩

end DoubleWell

/-! ### 2. Flory–Huggins Logarithmic Potential Analytical Theory -/

section FloryHuggins

/-- Flory–Huggins logarithmic free-energy density
$$F(u) = \frac{\theta}{2}\bigl[(1 + u)\ln(1 + u) + (1 - u)\ln(1 - u)\bigr]
  - \frac{\theta_c}{2} u^2.$$ -/
@[expose]
noncomputable def floryHugginsPotential (θ θc u : ℝ) : ℝ :=
  (θ / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) - (θc / 2) * u ^ 2

/-- Definitional unfolding of `floryHugginsPotential`. -/
theorem floryHugginsPotential_def (θ θc u : ℝ) :
    floryHugginsPotential θ θc u =
      (θ / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) -
        (θc / 2) * u ^ 2 := rfl

@[simp, grind =] theorem floryHugginsPotential_neg (θ θc u : ℝ) :
    floryHugginsPotential θ θc (-u) = floryHugginsPotential θ θc u := by
  rw [floryHugginsPotential_def, floryHugginsPotential_def]
  have h1 : 1 + -u = 1 - u := by ring
  have h2 : 1 - -u = 1 + u := by ring
  rw [h1, h2, neg_sq]; ring

@[simp, grind =] theorem floryHugginsPotential_zero (θ θc : ℝ) :
    floryHugginsPotential θ θc 0 = 0 := by
  rw [floryHugginsPotential_def]; simp

/-- Quadratic splitting identity
$F_{\theta, \theta_c}(u) - \frac{\kappa}{2} u^2 = F_{\theta, \theta_c + \kappa}(u)$. -/
theorem floryHugginsPotential_sub_quad (θ θc κ u : ℝ) :
    floryHugginsPotential θ θc u - (κ / 2) * u ^ 2 = floryHugginsPotential θ (θc + κ) u := by
  rw [floryHugginsPotential_def, floryHugginsPotential_def]; ring

/-- Flory–Huggins logarithmic reaction term
$$f(u) = -F'(u) = \frac{\theta}{2}\ln\frac{1 - u}{1 + u} + \theta_c u.$$ -/
@[expose]
noncomputable def floryHugginsReaction (θ θc u : ℝ) : ℝ :=
  (θ / 2) * Real.log ((1 - u) / (1 + u)) + θc * u

/-- Definitional unfolding of `floryHugginsReaction`. -/
theorem floryHugginsReaction_def (θ θc u : ℝ) :
    floryHugginsReaction θ θc u = (θ / 2) * Real.log ((1 - u) / (1 + u)) + θc * u := rfl

@[simp, grind =] theorem floryHugginsReaction_neg (θ θc u : ℝ) :
    floryHugginsReaction θ θc (-u) = -floryHugginsReaction θ θc u := by
  rw [floryHugginsReaction_def, floryHugginsReaction_def]
  have h1 : (1 - -u) / (1 + -u) = ((1 - u) / (1 + u))⁻¹ := by
    rw [inv_div]
    exact congrArg₂ (· / ·) (by ring) (by ring)
  rw [h1, Real.log_inv]; ring

@[simp, grind =] theorem floryHugginsReaction_zero (θ θc : ℝ) :
    floryHugginsReaction θ θc 0 = 0 := by
  rw [floryHugginsReaction_def]; simp

/-- Stabilized linear shift identity
$f_{\theta, \theta_c}(u) + \kappa u = f_{\theta, \theta_c + \kappa}(u)$. -/
theorem floryHugginsReaction_add_linear (θ θc κ u : ℝ) :
    floryHugginsReaction θ θc u + κ * u = floryHugginsReaction θ (θc + κ) u := by
  rw [floryHugginsReaction_def, floryHugginsReaction_def]; ring

/-- Exact derivative relation $F'(u) = -f(u)$ for `floryHugginsPotential` and
`floryHugginsReaction` on $(-1, 1)$. -/
theorem hasDerivAt_floryHugginsPotential (θ θc : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) :
    HasDerivAt (floryHugginsPotential θ θc) (-floryHugginsReaction θ θc u) u := by
  have hadd : 0 < 1 + u := by linarith [hu.1]
  have hsub : 0 < 1 - u := by linarith [hu.2]
  have hd1 : HasDerivAt (fun x ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
  have hd2 : HasDerivAt (fun x ↦ 1 - x) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
  have hterm1 : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x)) (Real.log (1 + u) + 1) u :=
    (hd1.mul (hd1.log hadd.ne')).congr_deriv (by rw [one_mul, mul_div_cancel₀ 1 hadd.ne'])
  have hterm2 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x)) (-Real.log (1 - u) - 1) u :=
    (hd2.mul (hd2.log hsub.ne')).congr_deriv (by
      have hc : (1 - u) * (-1 / (1 - u)) = -1 := by field_simp [hsub.ne']
      rw [hc]; ring)
  have hquad : HasDerivAt (fun x ↦ (θc / 2) * x ^ 2) (θc * u) u :=
    ((hasDerivAt_pow 2 u).const_mul (θc / 2)).congr_deriv (by ring)
  exact (((hterm1.add hterm2).const_mul (θ / 2)).sub hquad).congr_deriv
    (by rw [floryHugginsReaction_def, Real.log_div hsub.ne' hadd.ne']; ring)

/-- Pointwise `deriv` identity for `floryHugginsPotential` on $(-1, 1)$. -/
theorem deriv_floryHugginsPotential (θ θc : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) :
    deriv (floryHugginsPotential θ θc) u = -floryHugginsReaction θ θc u :=
  (hasDerivAt_floryHugginsPotential θ θc hu).deriv

/-- Exact derivative $f'(u) = \theta_c - \frac{\theta}{1 - u^2}$ of `floryHugginsReaction` on
$(-1, 1)$. -/
theorem hasDerivAt_floryHugginsReaction (θ θc : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) :
    HasDerivAt (floryHugginsReaction θ θc) (θc - θ / (1 - u ^ 2)) u := by
  have hadd : 0 < 1 + u := by linarith [hu.1]
  have hsub : 0 < 1 - u := by linarith [hu.2]
  have hquot_pos : 0 < (1 - u) / (1 + u) := div_pos hsub hadd
  have hd_sub : HasDerivAt (fun x ↦ 1 - x) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
  have hd_add : HasDerivAt (fun x ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
  have hd_div : HasDerivAt (fun x ↦ (1 - x) / (1 + x)) (-2 / (1 + u) ^ 2) u :=
    (hd_sub.div hd_add hadd.ne').congr_deriv (by ring)
  have hd_log : HasDerivAt (fun x ↦ Real.log ((1 - x) / (1 + x))) (-2 / (1 - u ^ 2)) u :=
    (hd_div.log hquot_pos.ne').congr_deriv (by
      have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hadd, hsub]
      field_simp [hadd.ne', hsub.ne', h1u2]; ring)
  exact ((hd_log.const_mul (θ / 2)).add ((hasDerivAt_id u).const_mul θc)).congr_deriv (by ring)

/-- Pointwise `deriv` identity for `floryHugginsReaction` on $(-1, 1)$. -/
theorem deriv_floryHugginsReaction (θ θc : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) :
    deriv (floryHugginsReaction θ θc) u = θc - θ / (1 - u ^ 2) :=
  (hasDerivAt_floryHugginsReaction θ θc hu).deriv

/-- Local $C^n$ regularity of `floryHugginsPotential` at every point $u \in (-1, 1)$. -/
theorem contDiffAt_floryHugginsPotential {n : WithTop ℕ∞} (θ θc : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) :
    ContDiffAt ℝ n (floryHugginsPotential θ θc) u := by
  have hadd : (1 + u : ℝ) ≠ 0 := by linarith [hu.1]
  have hsub : (1 - u : ℝ) ≠ 0 := by linarith [hu.2]
  have hc1 : ContDiffAt ℝ n (fun x ↦ 1 + x) u := contDiffAt_const.add contDiffAt_id
  have hc2 : ContDiffAt ℝ n (fun x ↦ 1 - x) u := contDiffAt_const.sub contDiffAt_id
  exact (contDiffAt_const.mul ((hc1.mul (hc1.log hadd)).add (hc2.mul (hc2.log hsub)))).sub
    (contDiffAt_const.mul (contDiffAt_id.pow 2))

/-- Local $C^n$ regularity of `floryHugginsReaction` at every point $u \in (-1, 1)$. -/
theorem contDiffAt_floryHugginsReaction {n : WithTop ℕ∞} (θ θc : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) :
    ContDiffAt ℝ n (floryHugginsReaction θ θc) u := by
  have hadd : 0 < 1 + u := by linarith [hu.1]
  have hsub : 0 < 1 - u := by linarith [hu.2]
  have hquot : (1 - u) / (1 + u) ≠ 0 := (div_pos hsub hadd).ne'
  have hc_div : ContDiffAt ℝ n (fun x ↦ (1 - x) / (1 + x)) u :=
    (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) hadd.ne'
  exact (contDiffAt_const.mul (hc_div.log hquot)).add (contDiffAt_const.mul contDiffAt_id)

private lemma floryHugginsReaction_strictMonoOn_to_crit {θ θc : ℝ}
    (hθ : 0 < θ) (hθc : θ < θc) :
    StrictMonoOn (floryHugginsReaction θ θc) (Set.Icc 0 (Real.sqrt (1 - θ / θc))) := by
  let u0 := Real.sqrt (1 - θ / θc)
  have hθc_pos : 0 < θc := hθ.trans hθc
  have harg_pos : 0 < 1 - θ / θc := sub_pos.mpr ((div_lt_one hθc_pos).mpr hθc)
  have hu0_lt : u0 < 1 := (Real.sqrt_lt_sqrt harg_pos.le
    (by linarith [div_pos hθ hθc_pos])).trans_eq Real.sqrt_one
  have hsub : Set.Icc 0 u0 ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hu0_lt⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 u0)
    (fun x hx ↦ (contDiffAt_floryHugginsReaction (n := 1) θ θc
      (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_floryHugginsReaction θ θc
      (hsub (interior_subset hx))).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx2 : x ^ 2 < 1 - θ / θc :=
    (pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num)).trans_eq (Real.sq_sqrt harg_pos.le)
  have h1x2 : 0 < 1 - x ^ 2 := by linarith [div_pos hθ hθc_pos]
  have hdiv : θ / (1 - x ^ 2) < θc := (div_lt_iff₀ h1x2).mpr (by
    have hmul := mul_lt_mul_of_pos_left (show θ / θc < 1 - x ^ 2 by linarith) hθc_pos
    rwa [mul_div_cancel₀ _ hθc_pos.ne'] at hmul)
  linarith

private lemma floryHugginsReaction_strictAntiOn_from_crit {θ θc : ℝ}
    (hθ : 0 < θ) (hθc : θ < θc) :
    StrictAntiOn (floryHugginsReaction θ θc) (Set.Ico (Real.sqrt (1 - θ / θc)) 1) := by
  let u0 := Real.sqrt (1 - θ / θc)
  have hθc_pos : 0 < θc := hθ.trans hθc
  have harg_pos : 0 < 1 - θ / θc := sub_pos.mpr ((div_lt_one hθc_pos).mpr hθc)
  have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr harg_pos
  have hsub : Set.Ico u0 1 ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1, hu0_pos], hx.2⟩
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico u0 1)
    (fun x hx ↦ (contDiffAt_floryHugginsReaction (n := 1) θ θc
      (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_floryHugginsReaction θ θc
      (hsub (interior_subset hx))).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx2 : 1 - θ / θc < x ^ 2 :=
    (Real.sq_sqrt harg_pos.le).symm.trans_lt (pow_lt_pow_left₀ hx.1 hu0_pos.le (by norm_num))
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hu0_pos]
  have hdiv : θc < θ / (1 - x ^ 2) := (lt_div_iff₀ h1x2).mpr (by
    have hmul := mul_lt_mul_of_pos_left (show 1 - x ^ 2 < θ / θc by linarith) hθc_pos
    rwa [mul_div_cancel₀ _ hθc_pos.ne'] at hmul)
  linarith

/-- **Existence and uniqueness of the positive Flory–Huggins equilibrium root**: for any
$0 < \theta < \theta_c$, there exists a unique $\beta \in (0, 1)$ such that
$f_{\theta, \theta_c}(\beta) = 0$. -/
theorem existsUnique_floryHuggins_pos_root {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    ∃! β : ℝ, β ∈ Set.Ioo 0 1 ∧ floryHugginsReaction θ θc β = 0 := by
  have hθc_pos : 0 < θc := hθ.trans hθc
  let u0 := Real.sqrt (1 - θ / θc)
  have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hθc_pos).mpr hθc))
  have hmono := floryHugginsReaction_strictMonoOn_to_crit hθ hθc
  have hanti := floryHugginsReaction_strictAntiOn_from_crit hθ hθc
  have hpos_le : ∀ x ∈ Set.Ioc 0 u0, 0 < floryHugginsReaction θ θc x := fun x hx ↦ by
    have h0 := hmono ⟨le_rfl, hu0_pos.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
    rwa [floryHugginsReaction_zero] at h0
  let E := Real.exp (2 * θc / θ + 1)
  have hE_gt : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  let u1 := (E - 1) / (E + 1)
  have hu1_pos : 0 < u1 := div_pos (by linarith) (by linarith)
  have hu1_lt : u1 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hfu1 : floryHugginsReaction θ θc u1 < 0 := by
    have hquot : (1 - u1) / (1 + u1) = Real.exp (-(2 * θc / θ + 1)) := by
      rw [Real.exp_neg]; dsimp only [u1, E]
      have hEp : E + 1 ≠ 0 := by linarith
      have hEn : E ≠ 0 := by linarith
      field_simp [hEp, hEn]; ring
    rw [floryHugginsReaction_def, hquot, Real.log_exp]
    have hcalc : (θ / 2) * -(2 * θc / θ + 1) + θc * u1 = θc * (u1 - 1) - θ / 2 := by
      field_simp [hθ.ne']; ring
    rw [hcalc]; nlinarith
  have hu0_lt_u1 : u0 < u1 := by
    by_contra hle; push Not at hle; linarith [hpos_le u1 ⟨hu1_pos, hle⟩]
  have hcont_Icc : ContinuousOn (floryHugginsReaction θ θc) (Set.Icc u0 u1) :=
    fun x hx ↦ (contDiffAt_floryHugginsReaction (n := 1) θ θc
      ⟨by linarith [hx.1, hu0_pos], lt_of_le_of_lt hx.2 hu1_lt⟩).continuousAt.continuousWithinAt
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc' hu0_lt_u1.le hcont_Icc
    ⟨hfu1.le, (hpos_le u0 ⟨hu0_pos, le_rfl⟩).le⟩
  have hβ_Ioo : β ∈ Set.Ioo 0 1 :=
    ⟨lt_of_lt_of_le hu0_pos hβ_mem.1, lt_of_le_of_lt hβ_mem.2 hu1_lt⟩
  refine ⟨β, ⟨hβ_Ioo, hβ_eq⟩, fun y ⟨hy_Ioo, hy_eq⟩ ↦ ?_⟩
  have hy_ge : u0 ≤ y := by
    by_contra hlt; push Not at hlt; linarith [hpos_le y ⟨hy_Ioo.1, hlt.le⟩]
  exact hanti.injOn ⟨hy_ge, hy_Ioo.2⟩ ⟨hβ_mem.1, hβ_Ioo.2⟩ (hy_eq.trans hβ_eq.symm)

/-- Positive equilibrium root $\beta(\theta, \theta_c) \in (0, 1)$ of
$f_{\theta, \theta_c}(\beta) = 0$ when $0 < \theta < \theta_c$, and $0$ otherwise. -/
@[expose]
noncomputable def floryHugginsBeta (θ θc : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < θc then (existsUnique_floryHuggins_pos_root h.1 h.2).choose else 0

/-- Definitional unfolding of `floryHugginsBeta`. -/
theorem floryHugginsBeta_def (θ θc : ℝ) :
    floryHugginsBeta θ θc =
      if h : 0 < θ ∧ θ < θc then (existsUnique_floryHuggins_pos_root h.1 h.2).choose else 0 := rfl

/-- Fallback value `floryHugginsBeta θ θc = 0` outside the phase-separation regime
$0 < \theta < \theta_c$. -/
theorem floryHugginsBeta_of_not_lt {θ θc : ℝ} (h : ¬ (0 < θ ∧ θ < θc)) :
    floryHugginsBeta θ θc = 0 := by
  rw [floryHugginsBeta_def]; simp [h]

/-- For $0 < \theta < \theta_c$, `floryHugginsBeta θ θc` lies strictly in $(0, 1)$. -/
theorem floryHugginsBeta_mem_Ioo {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    floryHugginsBeta θ θc ∈ Set.Ioo 0 1 := by
  rw [floryHugginsBeta_def]; split_ifs with h
  · exact (existsUnique_floryHuggins_pos_root h.1 h.2).choose_spec.1.1
  · exact False.elim (h ⟨hθ, hθc⟩)

/-- Equilibrium root identity $f_{\theta, \theta_c}(\beta) = 0$ (which holds for all
$\theta, \theta_c \in \mathbb{R}$, both in the phase-separation regime $0 < \theta < \theta_c$ and
on the fallback $\beta = 0$). -/
@[simp, grind =] theorem floryHugginsReaction_floryHugginsBeta (θ θc : ℝ) :
    floryHugginsReaction θ θc (floryHugginsBeta θ θc) = 0 := by
  rw [floryHugginsBeta_def]; split_ifs with h
  · exact (existsUnique_floryHuggins_pos_root h.1 h.2).choose_spec.1.2
  · exact floryHugginsReaction_zero θ θc

/-- Uniqueness of `floryHugginsBeta θ θc` among positive roots in $(0, 1)$ when
$0 < \theta < \theta_c$. -/
theorem floryHugginsBeta_unique {θ θc u : ℝ} (hθ : 0 < θ) (hθc : θ < θc)
    (hu : u ∈ Set.Ioo 0 1) (hroot : floryHugginsReaction θ θc u = 0) :
    u = floryHugginsBeta θ θc := by
  rw [floryHugginsBeta_def]; split_ifs with h
  · exact (existsUnique_floryHuggins_pos_root h.1 h.2).choose_spec.2 u ⟨hu, hroot⟩
  · exact False.elim (h ⟨hθ, hθc⟩)

private lemma floryHugginsCrit_le_beta {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    Real.sqrt (1 - θ / θc) ≤ floryHugginsBeta θ θc := by
  let u0 := Real.sqrt (1 - θ / θc)
  have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (hθ.trans hθc)).mpr hθc))
  have hβ_Ioo := floryHugginsBeta_mem_Ioo hθ hθc
  by_contra hlt; push Not at hlt
  have h0 := floryHugginsReaction_strictMonoOn_to_crit hθ hθc ⟨le_rfl, hu0_pos.le⟩
    ⟨hβ_Ioo.1.le, hlt.le⟩ hβ_Ioo.1
  rw [floryHugginsReaction_zero, floryHugginsReaction_floryHugginsBeta] at h0
  exact lt_irrefl 0 h0

/-- Strict positivity $f_{\theta, \theta_c}(u) > 0$ on $(0, \beta)$ for $0 < \theta < \theta_c$. -/
theorem floryHugginsReaction_pos_of_lt_beta {θ θc u : ℝ} (hθ : 0 < θ) (hθc : θ < θc)
    (hu : u ∈ Set.Ioo 0 (floryHugginsBeta θ θc)) :
    0 < floryHugginsReaction θ θc u := by
  let u0 := Real.sqrt (1 - θ / θc)
  have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (hθ.trans hθc)).mpr hθc))
  have hβ_Ioo := floryHugginsBeta_mem_Ioo hθ hθc
  rcases le_or_gt u u0 with hle | hgt
  · have h0 := floryHugginsReaction_strictMonoOn_to_crit hθ hθc ⟨le_rfl, hu0_pos.le⟩
      ⟨hu.1.le, hle⟩ hu.1
    rwa [floryHugginsReaction_zero] at h0
  · have hlt := floryHugginsReaction_strictAntiOn_from_crit hθ hθc
      ⟨hgt.le, hu.2.trans hβ_Ioo.2⟩ ⟨(floryHugginsCrit_le_beta hθ hθc), hβ_Ioo.2⟩ hu.2
    rwa [floryHugginsReaction_floryHugginsBeta] at hlt

/-- Strict negativity $f_{\theta, \theta_c}(u) < 0$ on $(\beta, 1)$ for $0 < \theta < \theta_c$. -/
theorem floryHugginsReaction_neg_of_beta_lt {θ θc u : ℝ} (hθ : 0 < θ) (hθc : θ < θc)
    (hu : u ∈ Set.Ioo (floryHugginsBeta θ θc) 1) :
    floryHugginsReaction θ θc u < 0 := by
  have hβ_ge := floryHugginsCrit_le_beta hθ hθc
  have hβ_Ioo := floryHugginsBeta_mem_Ioo hθ hθc
  have hlt := floryHugginsReaction_strictAntiOn_from_crit hθ hθc
    ⟨hβ_ge, hβ_Ioo.2⟩ ⟨hβ_ge.trans hu.1.le, hu.2⟩ hu.1
  rwa [floryHugginsReaction_floryHugginsBeta] at hlt

/-- Sign characterization $u < \beta \iff 0 < f_{\theta, \theta_c}(u)$ for $u \in (0, 1)$ when
$0 < \theta < \theta_c$. -/
theorem lt_floryHugginsBeta_iff {θ θc u : ℝ} (hθ : 0 < θ) (hθc : θ < θc)
    (hu : u ∈ Set.Ioo 0 1) :
    u < floryHugginsBeta θ θc ↔ 0 < floryHugginsReaction θ θc u := by
  refine ⟨fun hlt ↦ floryHugginsReaction_pos_of_lt_beta hθ hθc ⟨hu.1, hlt⟩, fun hpos ↦ ?_⟩
  rcases lt_trichotomy u (floryHugginsBeta θ θc) with hlt | rfl | hgt
  · exact hlt
  · rw [floryHugginsReaction_floryHugginsBeta] at hpos; exact False.elim (lt_irrefl 0 hpos)
  · exact False.elim (lt_asymm hpos (floryHugginsReaction_neg_of_beta_lt hθ hθc ⟨hgt, hu.2⟩))

/-- Sign characterization $\beta < u \iff f_{\theta, \theta_c}(u) < 0$ for $u \in (0, 1)$ when
$0 < \theta < \theta_c$. -/
theorem floryHugginsBeta_lt_iff {θ θc u : ℝ} (hθ : 0 < θ) (hθc : θ < θc)
    (hu : u ∈ Set.Ioo 0 1) :
    floryHugginsBeta θ θc < u ↔ floryHugginsReaction θ θc u < 0 := by
  refine ⟨fun hgt ↦ floryHugginsReaction_neg_of_beta_lt hθ hθc ⟨hgt, hu.2⟩, fun hneg ↦ ?_⟩
  rcases lt_trichotomy u (floryHugginsBeta θ θc) with hlt | rfl | hgt
  · exact False.elim (lt_asymm hneg (floryHugginsReaction_pos_of_lt_beta hθ hθc ⟨hu.1, hlt⟩))
  · rw [floryHugginsReaction_floryHugginsBeta] at hneg; exact False.elim (lt_irrefl 0 hneg)
  · exact hgt

/-- `floryHugginsReaction θ θc` satisfies the MBP sign condition at `floryHugginsBeta θ θc`. -/
theorem satisfiesMBPCondition_floryHugginsReaction (θ θc : ℝ) :
    SatisfiesMBPCondition (floryHugginsBeta θ θc) (floryHugginsReaction θ θc) := by
  rw [satisfiesMBPCondition_def, floryHugginsReaction_neg, floryHugginsReaction_floryHugginsBeta,
    neg_zero]
  exact ⟨le_rfl, le_rfl⟩

/-- Exact derivative supremum norm formula
$$\|f'\|_{C[-\beta, \beta]} = \max\!\left(|\theta_c - \theta|,
  \left|\theta_c - \frac{\theta}{1 - \beta^2}\right|\right)$$
for `floryHugginsReaction θ θc` when $0 < \theta$ and $\beta \in [0, 1)$. -/
theorem derivSupNorm_floryHugginsReaction {θ β : ℝ} (θc : ℝ)
    (hθ : 0 < θ) (hβ : β ∈ Set.Ico 0 1) :
    derivSupNorm β (floryHugginsReaction θ θc) =
      max |θc - θ| |θc - θ / (1 - β ^ 2)| := by
  have hsub_Ioo : Set.Icc (-β) β ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1, hβ.2], by linarith [hx.2, hβ.2]⟩
  have hreg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 (floryHugginsReaction θ θc) x :=
    fun x hx ↦ contDiffAt_floryHugginsReaction θ θc (hsub_Ioo hx)
  apply le_antisymm
  · rw [derivSupNorm_def]
    refine csSup_le ⟨|deriv (floryHugginsReaction θ θc) 0|,
      ⟨0, ⟨by linarith [hβ.1], hβ.1⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only; rw [deriv_floryHugginsReaction θ θc (hsub_Ioo hu)]
    have hu2 : u ^ 2 ≤ β ^ 2 := sq_le_sq.mpr ((abs_le.mpr hu).trans_eq (abs_of_nonneg hβ.1).symm)
    have h1β2 : 0 < 1 - β ^ 2 := by nlinarith [hβ.1, hβ.2]
    have h1u2 : 0 < 1 - u ^ 2 := by linarith
    have hdiv_lo : θ ≤ θ / (1 - u ^ 2) := by
      have := div_le_div_of_nonneg_left hθ.le h1u2 (show 1 - u ^ 2 ≤ 1 by nlinarith [sq_nonneg u])
      rwa [div_one] at this
    have hdiv_hi : θ / (1 - u ^ 2) ≤ θ / (1 - β ^ 2) :=
      div_le_div_of_nonneg_left hθ.le h1β2 (by linarith)
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (θc - θ / (1 - β ^ 2)),
          le_max_right |θc - θ| |θc - θ / (1 - β ^ 2)|],
       by linarith [le_abs_self (θc - θ), le_max_left |θc - θ| |θc - θ / (1 - β ^ 2)|]⟩
  · refine max_le ?_ ?_
    · have h0 := abs_deriv_le_derivSupNorm hreg (ξ := 0) ⟨by linarith [hβ.1], hβ.1⟩
      rw [deriv_floryHugginsReaction θ θc ⟨by norm_num, by norm_num⟩] at h0
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one]
        using h0
    · have hb := abs_deriv_le_derivSupNorm hreg (ξ := β) ⟨by linarith [hβ.1], le_rfl⟩
      rwa [deriv_floryHugginsReaction θ θc (hsub_Ioo ⟨by linarith [hβ.1], le_rfl⟩)] at hb

private lemma floryHugginsPotential_strictAntiOn_to_beta {θ θc : ℝ}
    (hθ : 0 < θ) (hθc : θ < θc) :
    StrictAntiOn (floryHugginsPotential θ θc) (Set.Icc 0 (floryHugginsBeta θ θc)) := by
  let β := floryHugginsBeta θ θc
  have hβ := floryHugginsBeta_mem_Ioo hθ hθc
  have hsub : Set.Icc 0 β ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hβ.2⟩
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 β)
    (fun x hx ↦ (contDiffAt_floryHugginsPotential (n := 1) θ θc
      (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_floryHugginsPotential θ θc
      (hsub (interior_subset hx))).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  linarith [floryHugginsReaction_pos_of_lt_beta hθ hθc hx]

/-- Strict negativity $F_{\theta, \theta_c}(\beta) < 0$ of the Flory–Huggins free energy at the
equilibrium root $\beta \in (0, 1)$ when $0 < \theta < \theta_c$. -/
theorem floryHugginsPotential_beta_lt_zero {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    floryHugginsPotential θ θc (floryHugginsBeta θ θc) < 0 := by
  have hβ := floryHugginsBeta_mem_Ioo hθ hθc
  have hlt := floryHugginsPotential_strictAntiOn_to_beta hθ hθc
    ⟨le_rfl, hβ.1.le⟩ ⟨hβ.1.le, le_rfl⟩ hβ.1
  rwa [floryHugginsPotential_zero] at hlt

/-- **Global minimum of the Flory–Huggins potential on $(-1, 1)$**: for $0 < \theta < \theta_c$ and
every $u \in (-1, 1)$, $F_{\theta, \theta_c}(\beta) \le F_{\theta, \theta_c}(u)$. -/
theorem floryHugginsPotential_ge_at_beta {θ θc u : ℝ} (hθ : 0 < θ) (hθc : θ < θc)
    (hu : u ∈ Set.Ioo (-1) 1) :
    floryHugginsPotential θ θc (floryHugginsBeta θ θc) ≤ floryHugginsPotential θ θc u := by
  let β := floryHugginsBeta θ θc
  have hβ := floryHugginsBeta_mem_Ioo hθ hθc
  have heven : floryHugginsPotential θ θc |u| = floryHugginsPotential θ θc u := by
    rcases le_or_gt 0 u with hnn | hneg
    · rw [abs_of_nonneg hnn]
    · rw [abs_of_neg hneg, floryHugginsPotential_neg]
  rw [← heven]
  rcases le_or_gt |u| β with hle | hgt
  · exact (floryHugginsPotential_strictAntiOn_to_beta hθ hθc).antitoneOn
      ⟨abs_nonneg u, hle⟩ ⟨hβ.1.le, le_rfl⟩ hle
  · have hsub : Set.Ico β 1 ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1, hβ.1], hx.2⟩
    have hmono : MonotoneOn (floryHugginsPotential θ θc) (Set.Ico β 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico β 1)
        (fun x hx ↦ (contDiffAt_floryHugginsPotential (n := 1) θ θc
          (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hasDerivAt_floryHugginsPotential θ θc
          (hsub (interior_subset hx))).hasDerivWithinAt) fun x hx ↦ ?_
      rw [interior_Ico] at hx
      linarith [floryHugginsReaction_neg_of_beta_lt hθ hθc hx]
    exact hmono ⟨le_rfl, hβ.2⟩ ⟨hgt.le, abs_lt.mpr hu⟩ hgt.le

/-- Exact evaluation of `potentialLowerBound` for `floryHugginsPotential` at
$\beta = \mathrm{floryHugginsBeta}(\theta, \theta_c)$ when $0 < \theta < \theta_c$. -/
theorem potentialLowerBound_floryHugginsPotential (L : ℝ) {θ θc : ℝ}
    (hθ : 0 < θ) (hθc : θ < θc) :
    potentialLowerBound L (floryHugginsBeta θ θc) (floryHugginsPotential θ θc) =
      -L ^ 2 * floryHugginsPotential θ θc (floryHugginsBeta θ θc) := by
  let β := floryHugginsBeta θ θc
  have hβ := floryHugginsBeta_mem_Ioo hθ hθc
  have hsub : Set.Icc (-β) β ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1, hβ.2], by linarith [hx.2, hβ.2]⟩
  have hF_cont : ContinuousOn (floryHugginsPotential θ θc) (Set.Icc (-β) β) :=
    fun x hx ↦ (contDiffAt_floryHugginsPotential (n := 1) θ θc
      (hsub hx)).continuousAt.continuousWithinAt
  have hsup : sSup ((fun x ↦ -floryHugginsPotential θ θc x) '' Set.Icc (-β) β) =
      -floryHugginsPotential θ θc β := by
    apply le_antisymm
    · refine csSup_le ⟨-floryHugginsPotential θ θc β, ⟨β, ⟨by linarith [hβ.1], le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (floryHugginsPotential_ge_at_beta hθ hθc (hsub hx))
    · exact le_csSup (isCompact_Icc.bddAbove_image (continuous_neg.comp_continuousOn hF_cont))
        ⟨β, ⟨by linarith [hβ.1], le_rfl⟩, rfl⟩
  rw [potentialLowerBound_def, hsup,
    max_eq_right (by linarith [floryHugginsPotential_beta_lt_zero hθ hθc])]
  ring

/-- Stabilized split-potential lower-bound constant
$$C_0(\theta, \theta_c, \kappa) = -F_{\theta, \theta_c}(\alpha) + \frac{\kappa}{2} \alpha^2,$$
where $\alpha = \mathrm{floryHugginsBeta}(\theta, \theta_c + \kappa)$ solves
$f_{\theta, \theta_c}(\alpha) + \kappa \alpha = 0$. -/
@[expose]
noncomputable def floryHugginsSplitBound (θ θc κ : ℝ) : ℝ :=
  -floryHugginsPotential θ θc (floryHugginsBeta θ (θc + κ)) +
    (κ / 2) * (floryHugginsBeta θ (θc + κ)) ^ 2

/-- Definitional unfolding of `floryHugginsSplitBound`. -/
theorem floryHugginsSplitBound_def (θ θc κ : ℝ) :
    floryHugginsSplitBound θ θc κ =
      -floryHugginsPotential θ θc (floryHugginsBeta θ (θc + κ)) +
        (κ / 2) * (floryHugginsBeta θ (θc + κ)) ^ 2 := rfl

/-- Equivalent shifted-potential representation
$C_0(\theta, \theta_c, \kappa) = -F_{\theta, \theta_c + \kappa}(\alpha)$. -/
theorem floryHugginsSplitBound_eq_neg_potential_add (θ θc κ : ℝ) :
    floryHugginsSplitBound θ θc κ =
      -floryHugginsPotential θ (θc + κ) (floryHugginsBeta θ (θc + κ)) := by
  rw [floryHugginsSplitBound_def, ← floryHugginsPotential_sub_quad]; ring

/-- For $0 < \theta$ and $\theta < \theta_c + \kappa$ (in particular for $0 < \theta < \theta_c$
and $0 \le \kappa$), $\alpha = \mathrm{floryHugginsBeta}(\theta, \theta_c + \kappa)$ is the unique
root in $(0, 1)$ of the stabilized equation $f_{\theta, \theta_c}(\alpha) + \kappa \alpha = 0$. -/
theorem floryHugginsReaction_add_mul_beta_add {θ θc κ : ℝ}
    (hθ : 0 < θ) (hθκ : θ < θc + κ) :
    floryHugginsBeta θ (θc + κ) ∈ Set.Ioo 0 1 ∧
      floryHugginsReaction θ θc (floryHugginsBeta θ (θc + κ)) +
        κ * floryHugginsBeta θ (θc + κ) = 0 ∧
      ∀ u ∈ Set.Ioo 0 1, floryHugginsReaction θ θc u + κ * u = 0 →
        u = floryHugginsBeta θ (θc + κ) := by
  refine ⟨floryHugginsBeta_mem_Ioo hθ hθκ, ?_, fun u hu hroot ↦ ?_⟩
  · rw [floryHugginsReaction_add_linear, floryHugginsReaction_floryHugginsBeta]
  · rw [floryHugginsReaction_add_linear] at hroot; exact floryHugginsBeta_unique hθ hθκ hu hroot

/-- Strict positivity $0 < C_0(\theta, \theta_c, \kappa)$ when $0 < \theta$ and
$\theta < \theta_c + \kappa$. -/
theorem floryHugginsSplitBound_pos {θ θc κ : ℝ} (hθ : 0 < θ) (hθκ : θ < θc + κ) :
    0 < floryHugginsSplitBound θ θc κ := by
  rw [floryHugginsSplitBound_eq_neg_potential_add]
  exact neg_pos.mpr (floryHugginsPotential_beta_lt_zero hθ hθκ)

/-- **Sharp pointwise split-potential lower bound for Flory–Huggins**: for $0 < \theta$,
$\theta < \theta_c + \kappa$, and every $u \in (-1, 1)$,
$-C_0(\theta, \theta_c, \kappa) \le F_{\theta, \theta_c}(u) - \frac{\kappa}{2} u^2$. -/
theorem floryHuggins_split_ge {θ θc κ u : ℝ} (hθ : 0 < θ) (hθκ : θ < θc + κ)
    (hu : u ∈ Set.Ioo (-1) 1) :
    -floryHugginsSplitBound θ θc κ ≤ floryHugginsPotential θ θc u - (κ / 2) * u ^ 2 := by
  rw [floryHugginsSplitBound_eq_neg_potential_add, neg_neg, floryHugginsPotential_sub_quad]
  exact floryHugginsPotential_ge_at_beta hθ hθκ hu

/-- Attainment of the Flory–Huggins split-potential lower bound at
$u = \mathrm{floryHugginsBeta}(\theta, \theta_c + \kappa)$. -/
theorem floryHuggins_split_eq_at_alpha (θ θc κ : ℝ) :
    floryHugginsPotential θ θc (floryHugginsBeta θ (θc + κ)) -
        (κ / 2) * (floryHugginsBeta θ (θc + κ)) ^ 2 =
      -floryHugginsSplitBound θ θc κ := by
  rw [floryHugginsSplitBound_def]; ring

/-- Continuous stabilized split-energy lower bound
$-L^2 C_0(\theta, \theta_c, \kappa) \le E_2(\varphi)$ for `floryHugginsPotential` when $0 \le L$,
$0 < \theta$, $\theta < \theta_c + \kappa$, and $\varphi$ is continuous with values in $(-1, 1)$. -/
theorem allenCahnSplitEnergy_floryHuggins_ge {L θ θc κ : ℝ} {φ : ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hθ : 0 < θ) (hθκ : θ < θc + κ) (hφ : Continuous φ)
    (hφ_mem : ∀ p : ℝ × ℝ, φ p ∈ Set.Ioo (-1) 1) :
    -(L ^ 2 * floryHugginsSplitBound θ θc κ) ≤
      allenCahnSplitEnergy L κ (floryHugginsPotential θ θc) φ := by
  rw [allenCahnSplitEnergy_def]
  have hcont : Continuous fun p : ℝ × ℝ ↦
      floryHugginsPotential θ θc (φ p) - (κ / 2) * (φ p) ^ 2 :=
    continuous_iff_continuousAt.mpr fun p ↦
      (((contDiffAt_floryHugginsPotential (n := 1) θ θc
        (hφ_mem p)).continuousAt.comp hφ.continuousAt).sub
        (continuousAt_const.mul (hφ.continuousAt.pow 2)))
  have hmono := boxIntegral_mono hL
    (continuous_const : Continuous fun _ : ℝ × ℝ ↦ -floryHugginsSplitBound θ θc κ) hcont
    (fun p _ ↦ floryHuggins_split_ge hθ hθκ (hφ_mem p))
  rw [boxIntegral_const] at hmono; linarith

/-- Discrete stabilized split-potential energy lower bound
$-L^2 C_0(\theta, \theta_c, \kappa) \le E_{2h}(v)$ for `floryHugginsPotential` whenever every
nodal value $v(p)$ lies in $(-1, 1)$. -/
theorem discreteSplitPotentialEnergy_floryHuggins_ge (L : ℝ) (M : ℕ) [NeZero M]
    {θ θc κ : ℝ} (hθ : 0 < θ) (hθκ : θ < θc + κ)
    {v : ZMod M × ZMod M → ℝ} (hv : ∀ p : ZMod M × ZMod M, v p ∈ Set.Ioo (-1) 1) :
    -(L ^ 2 * floryHugginsSplitBound θ θc κ) ≤
      discreteSplitPotentialEnergy L M κ (floryHugginsPotential θ θc) v := by
  rw [discreteSplitPotentialEnergy_def, discreteInner_def]
  have hsum : ∑ _p : ZMod M × ZMod M, (-floryHugginsSplitBound θ θc κ) ≤
      ∑ p : ZMod M × ZMod M,
        (floryHugginsPotential θ θc (v p) - (κ / 2) * (v p) ^ 2) * 1 :=
    Finset.sum_le_sum fun p _ ↦ by simpa only [mul_one] using floryHuggins_split_ge hθ hθκ (hv p)
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (meshStep L M))
  refine (le_of_eq ?_).trans hmul
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    Nat.cast_mul]
  calc -(L ^ 2 * floryHugginsSplitBound θ θc κ)
      = -(((M : ℝ) ^ 2 * (meshStep L M) ^ 2) * floryHugginsSplitBound θ θc κ) := by
          rw [sq_mul_meshStep_sq L M]
    _ = (meshStep L M) ^ 2 * (((M : ℝ) * (M : ℝ)) * -floryHugginsSplitBound θ θc κ) := by ring

/-- Positivity of the classic SAV radicand $E_{2h}(v) + \delta > 0$ and exact consistency of
`classicSAVModifiedEnergy` with `discreteAllenCahnEnergy` for `floryHugginsPotential` whenever
$\delta > L^2 C_0(\theta, \theta_c, \kappa)$ and $v$ takes values in $(-1, 1)$. -/
theorem classicSAVModifiedEnergy_floryHuggins_sqrt {L ε θ θc κ δ : ℝ} {M : ℕ} [NeZero M]
    (hθ : 0 < θ) (hθκ : θ < θc + κ) (hδ : L ^ 2 * floryHugginsSplitBound θ θc κ < δ)
    {v : ZMod M × ZMod M → ℝ} (hv : ∀ p : ZMod M × ZMod M, v p ∈ Set.Ioo (-1) 1) :
    0 < discreteSplitPotentialEnergy L M κ (floryHugginsPotential θ θc) v + δ ∧
      classicSAVModifiedEnergy L M ε κ δ v
          (Real.sqrt (discreteSplitPotentialEnergy L M κ (floryHugginsPotential θ θc) v + δ)) =
        discreteAllenCahnEnergy L M ε (floryHugginsPotential θ θc) v := by
  have hpos : 0 < discreteSplitPotentialEnergy L M κ (floryHugginsPotential θ θc) v + δ := by
    linarith [discreteSplitPotentialEnergy_floryHuggins_ge L M hθ hθκ hv]
  exact ⟨hpos, classicSAVModifiedEnergy_sqrt hpos.le⟩

end FloryHuggins

/-! ### 3. Certified Numerical Enclosures for the Benchmark Flory–Huggins Parameters -/

section FloryHugginsBenchmarkBounds

private lemma floryHugginsReaction_benchmark_eq (u : ℝ) :
    floryHugginsReaction (4 / 5) (8 / 5) u =
      (2 / 5) * (4 * u - Real.log ((1 + u) / (1 - u))) := by
  rw [floryHugginsReaction_def, ← inv_div (1 + u) (1 - u), Real.log_inv]; ring

/-- Tight upper bound $\mathrm{floryHugginsBeta}(4 / 5, 8 / 5) < 0.95751$. -/
theorem floryHugginsBeta_benchmark_lt_95751 :
    floryHugginsBeta (4 / 5) (8 / 5) < 0.95751 := by
  let u2 : ℝ := 95751 / 100000
  rw [show (0.95751 : ℝ) = u2 by norm_num,
    floryHugginsBeta_lt_iff (by norm_num) (by norm_num) ⟨by norm_num [u2], by norm_num [u2]⟩,
    floryHugginsReaction_benchmark_eq]
  have hexp4 : Real.exp 4 < (2.7182818286 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have htaylor := Real.sum_le_exp_of_nonneg (x := 4 - 4 * u2) (by norm_num [u2]) 4
  have hprod : Real.exp 4 = Real.exp (4 * u2) * Real.exp (4 - 4 * u2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : (1 - u2) * (Real.exp (4 * u2) * Real.exp (4 - 4 * u2)) <
      (1 + u2) * Real.exp (4 - 4 * u2) := by
    rw [← hprod]
    norm_num [Finset.sum_range_succ, Nat.factorial, u2] at htaylor ⊢
    nlinarith [hexp4, htaylor]
  have hexp_lt : Real.exp (4 * u2) < (1 + u2) / (1 - u2) := by
    have hcancel : (1 - u2) * Real.exp (4 * u2) < 1 + u2 :=
      lt_of_mul_lt_mul_right (by simpa only [mul_assoc] using hmul) (Real.exp_pos _).le
    exact (lt_div_iff₀ (by norm_num [u2])).mpr (by linarith)
  linarith [(Real.lt_log_iff_exp_lt (by norm_num [u2])).mpr hexp_lt]

/-- Certified enclosure $0.9575 < \mathrm{floryHugginsBeta}(4 / 5, 8 / 5) < 0.95753$ for the
equilibrium root at $(\theta, \theta_c) = (4 / 5, 8 / 5)$. -/
theorem floryHugginsBeta_benchmark_bounds :
    0.9575 < floryHugginsBeta (4 / 5) (8 / 5) ∧
      floryHugginsBeta (4 / 5) (8 / 5) < 0.95753 := by
  refine ⟨?_, floryHugginsBeta_benchmark_lt_95751.trans (by norm_num)⟩
  let u1 : ℝ := 383 / 400
  rw [show (0.9575 : ℝ) = u1 by norm_num,
    lt_floryHugginsBeta_iff (by norm_num) (by norm_num) ⟨by norm_num [u1], by norm_num [u1]⟩,
    floryHugginsReaction_benchmark_eq]
  have hexp4 : (2.7182818283 : ℝ) ^ 4 < Real.exp 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have htaylor := Real.exp_bound' (x := 4 - 4 * u1) (by norm_num [u1]) (by norm_num [u1])
    (n := 4) (by norm_num)
  have hprod : Real.exp 4 = Real.exp (4 * u1) * Real.exp (4 - 4 * u1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : (1 + u1) * Real.exp (4 - 4 * u1) <
      (1 - u1) * (Real.exp (4 * u1) * Real.exp (4 - 4 * u1)) := by
    rw [← hprod]
    norm_num [Finset.sum_range_succ, Nat.factorial, u1] at htaylor ⊢
    nlinarith [hexp4, htaylor]
  have hlt_exp : (1 + u1) / (1 - u1) < Real.exp (4 * u1) := by
    have hcancel : 1 + u1 < (1 - u1) * Real.exp (4 * u1) :=
      lt_of_mul_lt_mul_right (by simpa only [mul_assoc] using hmul) (Real.exp_pos _).le
    exact (div_lt_iff₀ (by norm_num [u1])).mpr (by linarith)
  linarith [(Real.log_lt_iff_lt_exp (by norm_num [u1])).mpr hlt_exp]

/-- Two-sided enclosure $8.016 < \|f'\|_{C[-\beta, \beta]} < 8.02$ for
`floryHugginsReaction (4 / 5) (8 / 5)` at $\beta = \mathrm{floryHugginsBeta}(4 / 5, 8 / 5)$. -/
theorem derivSupNorm_floryHuggins_benchmark_bounds :
    8016 / 1000 <
        derivSupNorm (floryHugginsBeta (4 / 5) (8 / 5)) (floryHugginsReaction (4 / 5) (8 / 5)) ∧
      derivSupNorm (floryHugginsBeta (4 / 5) (8 / 5)) (floryHugginsReaction (4 / 5) (8 / 5)) <
        802 / 100 := by
  let β := floryHugginsBeta (4 / 5) (8 / 5)
  have hlo : (383 / 400 : ℝ) < β := by
    simpa only [show (0.9575 : ℝ) = 383 / 400 by norm_num] using floryHugginsBeta_benchmark_bounds.1
  have hhi : β < (95751 / 100000 : ℝ) := by
    simpa only [show (0.95751 : ℝ) = 95751 / 100000 by norm_num] using
      floryHugginsBeta_benchmark_lt_95751
  rw [derivSupNorm_floryHugginsReaction (8 / 5) (by norm_num) ⟨by linarith, by linarith⟩]
  have hdiv_gt : (4 / 5 : ℝ) / (1 - (383 / 400 : ℝ) ^ 2) < (4 / 5) / (1 - β ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by nlinarith) (by nlinarith)
  have hdiv_lt : (4 / 5 : ℝ) / (1 - β ^ 2) < (4 / 5) / (1 - (95751 / 100000 : ℝ) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
  have habs_eq : |(8 / 5 : ℝ) - (4 / 5) / (1 - β ^ 2)| = (4 / 5) / (1 - β ^ 2) - 8 / 5 := by
    rw [abs_of_neg (by norm_num at hdiv_gt; linarith)]; ring
  rw [habs_eq, max_eq_right (by norm_num at hdiv_gt ⊢; linarith)]
  norm_num at hdiv_gt hdiv_lt ⊢
  exact ⟨by linarith, by linarith⟩

/-- Certification that $\kappa = 8.02 = \frac{802}{100}$ satisfies
$\|f'\|_{C[-\beta, \beta]} \le \kappa$ for `floryHugginsReaction (4 / 5) (8 / 5)` at
$\beta = \mathrm{floryHugginsBeta}(4 / 5, 8 / 5)$. -/
theorem derivSupNorm_floryHuggins_benchmark_le :
    derivSupNorm (floryHugginsBeta (4 / 5) (8 / 5)) (floryHugginsReaction (4 / 5) (8 / 5)) ≤
      802 / 100 :=
  derivSupNorm_floryHuggins_benchmark_bounds.2.le

end FloryHugginsBenchmarkBounds

/-! ### 4. Benchmark Initial Datum and Joint `sESAV1` / `sESAV2` Instantiations -/

section BenchmarkInstantiations

/-- Smooth $1$-periodic two-dimensional benchmark initial datum
$u_{\mathrm{init}}(x, y) = \frac{1}{10} \sin(2\pi x) \sin(2\pi y)$. -/
@[expose]
noncomputable def benchmarkInit (p : ℝ × ℝ) : ℝ :=
  (1 / 10) * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)

/-- Definitional unfolding of `benchmarkInit`. -/
theorem benchmarkInit_def (p : ℝ × ℝ) :
    benchmarkInit p =
      (1 / 10) * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2) := rfl

@[simp, grind =] theorem benchmarkInit_zero : benchmarkInit 0 = 0 := by
  rw [benchmarkInit_def]; simp

/-- Peak value $u_{\mathrm{init}}(1 / 4, 1 / 4) = 1 / 10$. -/
theorem benchmarkInit_quarter : benchmarkInit (1 / 4, 1 / 4) = 1 / 10 := by
  rw [benchmarkInit_def]
  have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  simp only [harg, Real.sin_pi_div_two]; norm_num

/-- Global $C^n$ smoothness of `benchmarkInit` on $\mathbb{R}^2$. -/
theorem contDiff_benchmarkInit {n : WithTop ℕ∞} : ContDiff ℝ n benchmarkInit := by
  rw [show benchmarkInit = fun p : ℝ × ℝ ↦
    (1 / 10) * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2) from
    funext benchmarkInit_def]
  fun_prop

/-- Spatial $1$-periodicity of `benchmarkInit` on $\mathbb{R}^2$. -/
theorem isPeriodic2D_benchmarkInit : IsPeriodic2D 1 benchmarkInit := by
  rw [isPeriodic2D_def]; intro x y; simp only [benchmarkInit_def]
  have hx : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  have hy : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
  rw [hx, hy, Real.sin_add_two_pi, Real.sin_add_two_pi]; exact ⟨rfl, rfl⟩

/-- Pointwise amplitude bound $|u_{\mathrm{init}}(p)| \le \frac{1}{10}$ on $\mathbb{R}^2$. -/
theorem abs_benchmarkInit_le (p : ℝ × ℝ) : |benchmarkInit p| ≤ 1 / 10 := by
  rw [benchmarkInit_def, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  calc (1 / 10) * |Real.sin (2 * Real.pi * p.1)| * |Real.sin (2 * Real.pi * p.2)|
      ≤ (1 / 10) * 1 * 1 := by gcongr <;> exact Real.abs_sin_le_one _
    _ = 1 / 10 := by norm_num

private lemma gridRestrict_benchmarkInit_mul_four {K : ℕ} (hK : 1 ≤ K) :
    have : NeZero (4 * K) := ⟨by omega⟩
    gridRestrict 1 (4 * K) benchmarkInit ((K : ZMod (4 * K)), (K : ZMod (4 * K))) = 1 / 10 ∧
      gridRestrict 1 (4 * K) benchmarkInit (0, 0) = 0 := by
  have : NeZero (4 * K) := ⟨by omega⟩
  have hval : ((K : ZMod (4 * K))).val = K := ZMod.val_natCast_of_lt (by omega)
  have hcoord : (K : ℝ) * meshStep 1 (4 * K) = 1 / 4 := by
    rw [meshStep_def]
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hKne]
  refine ⟨?_, ?_⟩
  · rw [gridRestrict_apply, gridPoint_def, hval, hcoord]; exact benchmarkInit_quarter
  · rw [gridRestrict_apply, show ((0 : ZMod (4 * K)), (0 : ZMod (4 * K))) = 0 from rfl,
      gridPoint_zero, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, benchmarkInit_zero]

/-- Explicit nodal non-constancy of `benchmarkInit` on the $4 \times 4$ periodic grid:
`gridRestrict 1 4 benchmarkInit (1, 1) = 1 / 10` whereas
`gridRestrict 1 4 benchmarkInit (0, 0) = 0`. -/
theorem gridRestrict_benchmarkInit_four_ne :
    gridRestrict 1 4 benchmarkInit (1, 1) = 1 / 10 ∧
      gridRestrict 1 4 benchmarkInit (0, 0) = 0 := by
  simpa using gridRestrict_benchmarkInit_mul_four (K := 1) le_rfl

private def benchmarkSESAV1OnMesh (β κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ) : Prop :=
  let Gsup := savWeightUpperBound 1 (1 / 100) β F benchmarkInit
  let G1inf := savWeightLowerBound 1 2 (1 / 100) β κ F f benchmarkInit
  let M1 := sESAV1H2Bound 1 2 (1 / 100) β κ F f benchmarkInit
  let u0 := gridRestrict 1 M benchmarkInit
  ∀ τ : ℝ, 0 < τ →
    let u1 := fun n ↦ (sESAV1Seq 1 (1 / 100) κ τ M F f u0 n).1
    let s1 := fun n ↦ (sESAV1Seq 1 (1 / 100) κ τ M F f u0 n).2
    IsSESAV1Rollout 1 (1 / 100) κ τ M F f u0 u1 s1 ∧
    Antitone (fun n ↦ savModifiedEnergy 1 M (1 / 100) (u1 n) (s1 n)) ∧
    (∀ n : ℕ, ‖u1 n‖ ≤ β) ∧
    (∀ n : ℕ, n ≤ Nat.floor (2 / τ) →
      0 < G1inf ∧ G1inf ≤ savWeight 1 M F (u1 n) (s1 n) ∧ savWeight 1 M F (u1 n) (s1 n) ≤ Gsup) ∧
    (∀ n : ℕ, n + 1 ≤ Nat.floor (2 / τ) →
      discreteL2Norm 1 M (discreteTimeDiff τ (u1 (n + 1)) (u1 n)) +
        discreteL2Norm 1 M (discreteLaplacian 1 M (u1 (n + 1))) ≤ M1)

private def benchmarkSESAV2OnMesh (β κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ) : Prop :=
  let Gsup := savWeightUpperBound 1 (1 / 100) β F benchmarkInit
  let G2inf := sESAV2WeightLowerBound 1 2 (1 / 100) β κ F f benchmarkInit
  let M2 := sESAV2H2Bound 1 2 (1 / 100) β κ F f benchmarkInit
  let u0 := gridRestrict 1 M benchmarkInit
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 → τ ≤ sESAV2TimeStepBound 1 (1 / 100) β κ M F benchmarkInit →
    let u2 := fun n ↦ (sESAV2Seq 1 (1 / 100) κ τ M F f u0 n).1
    let s2 := fun n ↦ (sESAV2Seq 1 (1 / 100) κ τ M F f u0 n).2
    let uHat2 := fun n ↦ (sESAV2HatSeq 1 (1 / 100) κ τ M F f u0 n).1
    let sHat2 := fun n ↦ (sESAV2HatSeq 1 (1 / 100) κ τ M F f u0 n).2
    IsSESAV2Rollout 1 (1 / 100) κ τ M F f u0 u2 s2 uHat2 sHat2 ∧
    Antitone (fun n ↦ savModifiedEnergy 1 M (1 / 100) (u2 n) (s2 n)) ∧
    (∀ n : ℕ, ‖u2 n‖ ≤ β ∧ ‖uHat2 n‖ ≤ β) ∧
    (∀ n : ℕ, n ≤ Nat.floor (2 / τ) →
      0 < G2inf ∧
      (G2inf ≤ savWeight 1 M F (u2 n) (s2 n) ∧ savWeight 1 M F (u2 n) (s2 n) ≤ Gsup) ∧
      (G2inf ≤ savWeight 1 M F (uHat2 n) (sHat2 n) ∧ savWeight 1 M F (uHat2 n) (sHat2 n) ≤ Gsup)) ∧
    (∀ n : ℕ, n ≤ Nat.floor (2 / τ) →
      τ⁻¹ * discreteL2Norm 1 M (uHat2 n - u2 n) +
        discreteL2Norm 1 M (discreteLaplacian 1 M (uHat2 n)) ≤ M2) ∧
    (∀ n : ℕ, n + 1 ≤ Nat.floor (2 / τ) →
      τ⁻¹ * discreteL2Norm 1 M (u2 (n + 1) - u2 n) +
        discreteL2Norm 1 M (discreteLaplacian 1 M (u2 (n + 1))) ≤ M2)

private lemma section4_joint_benchmark_core {β κ : ℝ} {F f : ℝ → ℝ}
    (hβ_ge : 1 / 10 ≤ β) (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x)
    (hmbp : SatisfiesMBPCondition β f) (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (hκ : derivSupNorm β f ≤ κ) :
    0 < initMeshThreshold 1 (1 / 100) F benchmarkInit ∧
      (∃ (M : ℕ) (_ : NeZero M) (k : ℕ), 4 ≤ M ∧ 4 ≤ k ∧
        meshStep 1 M ≤ initMeshThreshold 1 (1 / 100) F benchmarkInit ∧
        ((2 : ℝ)⁻¹ ^ k) ≤ sESAV2TimeStepBound 1 (1 / 100) β κ M F benchmarkInit ∧
        ∃ p : ZMod M × ZMod M,
          gridRestrict 1 M benchmarkInit p = 1 / 10 ∧ gridRestrict 1 M benchmarkInit 0 = 0) ∧
      ∀ (M : ℕ) [NeZero M], meshStep 1 M ≤ initMeshThreshold 1 (1 / 100) F benchmarkInit →
        0 < sESAV2TimeStepBound 1 (1 / 100) β κ M F benchmarkInit ∧
          benchmarkSESAV1OnMesh β κ M F f ∧ benchmarkSESAV2OnMesh β κ M F f := by
  have hL : (0 : ℝ) < 1 := zero_lt_one
  have hT : (0 : ℝ) < 2 := by norm_num
  have hε : (0 : ℝ) < 1 / 100 := by norm_num
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have huInit : ContDiff ℝ 4 benchmarkInit := contDiff_benchmarkInit
  have hper : IsPeriodic2D 1 benchmarkInit := isPeriodic2D_benchmarkInit
  have hInit_bound : ∀ p : ℝ × ℝ, |benchmarkInit p| ≤ β :=
    fun p ↦ (abs_benchmarkInit_le p).trans hβ_ge
  have hh0 : 0 < initMeshThreshold 1 (1 / 100) F benchmarkInit :=
    initMeshThreshold_pos_of_contDiffAt_Icc hL huInit hper hInit_bound hF_reg
  refine ⟨hh0, ?_, ?_⟩
  · obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / initMeshThreshold 1 (1 / 100) F benchmarkInit)
    let K : ℕ := max 1 K₀
    let M : ℕ := 4 * K
    let instM : NeZero M := ⟨by omega⟩
    have hM_step : meshStep 1 M ≤ initMeshThreshold 1 (1 / 100) F benchmarkInit := by
      rw [meshStep_def]
      have hgt : 1 / initMeshThreshold 1 (1 / 100) F benchmarkInit < (M : ℝ) :=
        hK₀.trans_le ((Nat.cast_le.mpr (le_max_right 1 K₀)).trans (Nat.cast_le.mpr (by omega)))
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))).mpr ((div_lt_iff₀' hh0).mp hgt).le
    let dtB := sESAV2TimeStepBound 1 (1 / 100) β κ M F benchmarkInit
    have hdtB : 0 < dtB := sESAV2TimeStepBound_pos F benchmarkInit hL hε hκ0
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / dtB)
    let k : ℕ := max 4 k₀
    have hk_dt : ((2 : ℝ)⁻¹ ^ k) ≤ dtB := by
      have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
      have hgt : 1 / dtB < (2 : ℝ) ^ k :=
        (hk₀.trans_le (Nat.cast_le.mpr (le_max_right 4 k₀))).trans hk_lt_pow
      rw [inv_pow]
      exact inv_le_of_inv_le₀ hdtB (by simpa only [one_div] using hgt.le)
    have hpeak := gridRestrict_benchmarkInit_mul_four (K := K) (le_max_left 1 K₀)
    exact ⟨M, instM, k, by omega, le_max_left 4 k₀, hM_step, hk_dt,
      ⟨((K : ZMod M), (K : ZMod M)), hpeak.1, hpeak.2⟩⟩
  · intro M _ hM
    have hu0 : ‖gridRestrict 1 M benchmarkInit‖ ≤ β :=
      norm_gridRestrict_le fun p ↦ hInit_bound (gridPoint 1 M p)
    refine ⟨sESAV2TimeStepBound_pos F benchmarkInit hL hε hκ0, fun τ hτ ↦ ?_,
      fun τ hτ hτ1 hdt ↦ ?_⟩
    · have hroll := isSESAV1Rollout_sESAV1Seq (ε := 1 / 100) F f
        (gridRestrict 1 M benchmarkInit) hL hκ0 hτ
      refine ⟨hroll, savModifiedEnergy_antitone_of_isSESAV1Rollout hκ0 hτ hroll,
        norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · exact ⟨savWeightLowerBound_pos 1 2 (1 / 100) β κ F f benchmarkInit,
          savWeightLowerBound_le_savWeight hL hT hε hτ huInit hper hF_reg hmbp hf_reg hκ
            hInit_bound hM hroll hn,
          (savWeight_le_savWeightUpperBound hL hτ huInit hper hF_reg hmbp hf_reg hκ
            hInit_bound hM hroll n).2⟩
      · exact sESAV1_h2_and_timeDiff_le hL hT hε hτ huInit hper hF_reg hmbp hf_reg hκ
          hInit_bound hM hroll hn
    · have hroll := isSESAV2Rollout_sESAV2Seq (ε := 1 / 100) F f
        (gridRestrict 1 M benchmarkInit) hL hκ0 hτ
      refine ⟨hroll, savModifiedEnergy_antitone_of_isSESAV2Rollout hτ hroll,
        fun n ↦ ⟨norm_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ
          hInit_bound hM hdt hroll n,
          norm_uHat_le_of_isSESAV2Rollout hL hτ huInit hper hF_reg hmbp hf_reg hκ
            hInit_bound hM hdt hroll n⟩,
        fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · have hlow := sESAV2WeightLowerBound_le_savWeight hL hT hε hτ hτ1 huInit hper hF_reg
          hmbp hf_reg hκ hInit_bound hM hdt hroll hn
        exact ⟨sESAV2WeightLowerBound_pos 1 2 (1 / 100) β κ F f benchmarkInit,
          ⟨hlow.1, (savWeight_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ huInit hper
            hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll n).2⟩,
          ⟨hlow.2, (savWeight_hat_le_savWeightUpperBound_of_isSESAV2Rollout hL hτ huInit hper
            hF_reg hmbp hf_reg hκ hInit_bound hM hdt hroll n).2⟩⟩
      · exact sESAV2_hat_h2_and_timeDiff_le hL hT hε hτ hτ1 huInit hper hF_reg hmbp hf_reg hκ
          hInit_bound hM hdt hroll hn
      · exact sESAV2_h2_and_timeDiff_le hL hT hε hτ hτ1 huInit hper hF_reg hmbp hf_reg hκ
          hInit_bound hM hdt hroll hn

/-- **Joint double-well benchmark theorem for `sESAV1` and `sESAV2`** on $\Omega = (0, 1)^2$ with
$\varepsilon = 1 / 100$, $T = 2$, $\beta = 1$, $\kappa = 2 = \|f'\|_{C[-1, 1]}$, and
$u_{\mathrm{init}} = \mathrm{benchmarkInit}$: certifies positivity of `initMeshThreshold`,
existence of a non-degenerate grid `M ≥ 4` and dyadic time step $\tau = 2^{-k}$ (`k ≥ 4`) with
spatially non-constant nodal initial datum, and simultaneous energy dissipation, discrete MBP
($\|u^n\|_\infty \le 1$), uniform two-sided `savWeight` bounds, and discrete $H^2$ /
time-difference stability for both `sESAV1` and `sESAV2`. -/
theorem doubleWell_section4_benchmark :
    let F := doubleWellPotential
    let f := doubleWellReaction
    let Gsup := savWeightUpperBound 1 (1 / 100) 1 F benchmarkInit
    let G1inf := savWeightLowerBound 1 2 (1 / 100) 1 2 F f benchmarkInit
    let M1 := sESAV1H2Bound 1 2 (1 / 100) 1 2 F f benchmarkInit
    let G2inf := sESAV2WeightLowerBound 1 2 (1 / 100) 1 2 F f benchmarkInit
    let M2 := sESAV2H2Bound 1 2 (1 / 100) 1 2 F f benchmarkInit
    0 < initMeshThreshold 1 (1 / 100) F benchmarkInit ∧
      (∃ (M : ℕ) (_ : NeZero M) (k : ℕ), 4 ≤ M ∧ 4 ≤ k ∧
        meshStep 1 M ≤ initMeshThreshold 1 (1 / 100) F benchmarkInit ∧
        ((2 : ℝ)⁻¹ ^ k) ≤ sESAV2TimeStepBound 1 (1 / 100) 1 2 M F benchmarkInit ∧
        ∃ p : ZMod M × ZMod M,
          gridRestrict 1 M benchmarkInit p = 1 / 10 ∧ gridRestrict 1 M benchmarkInit 0 = 0) ∧
      ∀ (M : ℕ) [NeZero M], meshStep 1 M ≤ initMeshThreshold 1 (1 / 100) F benchmarkInit →
        let u0 := gridRestrict 1 M benchmarkInit
        0 < sESAV2TimeStepBound 1 (1 / 100) 1 2 M F benchmarkInit ∧
        (∀ τ : ℝ, 0 < τ →
          let u1 := fun n ↦ (sESAV1Seq 1 (1 / 100) 2 τ M F f u0 n).1
          let s1 := fun n ↦ (sESAV1Seq 1 (1 / 100) 2 τ M F f u0 n).2
          IsSESAV1Rollout 1 (1 / 100) 2 τ M F f u0 u1 s1 ∧
          Antitone (fun n ↦ savModifiedEnergy 1 M (1 / 100) (u1 n) (s1 n)) ∧
          (∀ n : ℕ, ‖u1 n‖ ≤ 1) ∧
          (∀ n : ℕ, n ≤ Nat.floor (2 / τ) →
            0 < G1inf ∧ G1inf ≤ savWeight 1 M F (u1 n) (s1 n) ∧
              savWeight 1 M F (u1 n) (s1 n) ≤ Gsup) ∧
          (∀ n : ℕ, n + 1 ≤ Nat.floor (2 / τ) →
            discreteL2Norm 1 M (discreteTimeDiff τ (u1 (n + 1)) (u1 n)) +
              discreteL2Norm 1 M (discreteLaplacian 1 M (u1 (n + 1))) ≤ M1)) ∧
        (∀ τ : ℝ, 0 < τ → τ ≤ 1 →
          τ ≤ sESAV2TimeStepBound 1 (1 / 100) 1 2 M F benchmarkInit →
          let u2 := fun n ↦ (sESAV2Seq 1 (1 / 100) 2 τ M F f u0 n).1
          let s2 := fun n ↦ (sESAV2Seq 1 (1 / 100) 2 τ M F f u0 n).2
          let uHat2 := fun n ↦ (sESAV2HatSeq 1 (1 / 100) 2 τ M F f u0 n).1
          let sHat2 := fun n ↦ (sESAV2HatSeq 1 (1 / 100) 2 τ M F f u0 n).2
          IsSESAV2Rollout 1 (1 / 100) 2 τ M F f u0 u2 s2 uHat2 sHat2 ∧
          Antitone (fun n ↦ savModifiedEnergy 1 M (1 / 100) (u2 n) (s2 n)) ∧
          (∀ n : ℕ, ‖u2 n‖ ≤ 1 ∧ ‖uHat2 n‖ ≤ 1) ∧
          (∀ n : ℕ, n ≤ Nat.floor (2 / τ) →
            0 < G2inf ∧
            (G2inf ≤ savWeight 1 M F (u2 n) (s2 n) ∧ savWeight 1 M F (u2 n) (s2 n) ≤ Gsup) ∧
            (G2inf ≤ savWeight 1 M F (uHat2 n) (sHat2 n) ∧
              savWeight 1 M F (uHat2 n) (sHat2 n) ≤ Gsup)) ∧
          (∀ n : ℕ, n ≤ Nat.floor (2 / τ) →
            τ⁻¹ * discreteL2Norm 1 M (uHat2 n - u2 n) +
              discreteL2Norm 1 M (discreteLaplacian 1 M (uHat2 n)) ≤ M2) ∧
          (∀ n : ℕ, n + 1 ≤ Nat.floor (2 / τ) →
            τ⁻¹ * discreteL2Norm 1 M (u2 (n + 1) - u2 n) +
              discreteL2Norm 1 M (discreteLaplacian 1 M (u2 (n + 1))) ≤ M2)) :=
  section4_joint_benchmark_core (by norm_num)
    (fun _ _ ↦ contDiff_doubleWellPotential.contDiffAt)
    satisfiesMBPCondition_doubleWellReaction
    (fun _ _ ↦ contDiff_doubleWellReaction.contDiffAt)
    derivSupNorm_doubleWellReaction.le

/-- **Joint Flory–Huggins benchmark theorem for `sESAV1` and `sESAV2`** on $\Omega = (0, 1)^2$ with
$\varepsilon = 1 / 100$, $T = 2$, $(\theta, \theta_c) = (4 / 5, 8 / 5)$,
$\beta = \mathrm{floryHugginsBeta}(4 / 5, 8 / 5) \in (0.9575, 0.95753)$,
$\kappa = 802 / 100 \ge \|f'\|_{C[-\beta, \beta]}$, and initial datum `benchmarkInit`:
certifies positivity of `initMeshThreshold`, existence of a non-degenerate grid `M ≥ 4` and dyadic
time step $\tau = 2^{-k}$ (`k ≥ 4`) with spatially non-constant nodal initial datum, and
simultaneous energy dissipation, discrete MBP ($\|u^n\|_\infty \le \beta < 1$, strictly separating
all iterates from the logarithmic singularities $\pm 1$), uniform two-sided `savWeight` bounds,
and discrete $H^2$ / time-difference stability for both `sESAV1` and `sESAV2`. -/
theorem floryHuggins_section4_benchmark :
    let F := floryHugginsPotential (4 / 5) (8 / 5)
    let f := floryHugginsReaction (4 / 5) (8 / 5)
    let β := floryHugginsBeta (4 / 5) (8 / 5)
    let κ : ℝ := 802 / 100
    let Gsup := savWeightUpperBound 1 (1 / 100) β F benchmarkInit
    let G1inf := savWeightLowerBound 1 2 (1 / 100) β κ F f benchmarkInit
    let M1 := sESAV1H2Bound 1 2 (1 / 100) β κ F f benchmarkInit
    let G2inf := sESAV2WeightLowerBound 1 2 (1 / 100) β κ F f benchmarkInit
    let M2 := sESAV2H2Bound 1 2 (1 / 100) β κ F f benchmarkInit
    (0.9575 < β ∧ β < 0.95753) ∧ derivSupNorm β f ≤ κ ∧
      0 < initMeshThreshold 1 (1 / 100) F benchmarkInit ∧
      (∃ (M : ℕ) (_ : NeZero M) (k : ℕ), 4 ≤ M ∧ 4 ≤ k ∧
        meshStep 1 M ≤ initMeshThreshold 1 (1 / 100) F benchmarkInit ∧
        ((2 : ℝ)⁻¹ ^ k) ≤ sESAV2TimeStepBound 1 (1 / 100) β κ M F benchmarkInit ∧
        ∃ p : ZMod M × ZMod M,
          gridRestrict 1 M benchmarkInit p = 1 / 10 ∧ gridRestrict 1 M benchmarkInit 0 = 0) ∧
      ∀ (M : ℕ) [NeZero M], meshStep 1 M ≤ initMeshThreshold 1 (1 / 100) F benchmarkInit →
        let u0 := gridRestrict 1 M benchmarkInit
        0 < sESAV2TimeStepBound 1 (1 / 100) β κ M F benchmarkInit ∧
        (∀ τ : ℝ, 0 < τ →
          let u1 := fun n ↦ (sESAV1Seq 1 (1 / 100) κ τ M F f u0 n).1
          let s1 := fun n ↦ (sESAV1Seq 1 (1 / 100) κ τ M F f u0 n).2
          IsSESAV1Rollout 1 (1 / 100) κ τ M F f u0 u1 s1 ∧
          Antitone (fun n ↦ savModifiedEnergy 1 M (1 / 100) (u1 n) (s1 n)) ∧
          (∀ n : ℕ, ‖u1 n‖ ≤ β ∧ ∀ p : ZMod M × ZMod M, u1 n p ∈ Set.Ioo (-1) 1) ∧
          (∀ n : ℕ, n ≤ Nat.floor (2 / τ) →
            0 < G1inf ∧ G1inf ≤ savWeight 1 M F (u1 n) (s1 n) ∧
              savWeight 1 M F (u1 n) (s1 n) ≤ Gsup) ∧
          (∀ n : ℕ, n + 1 ≤ Nat.floor (2 / τ) →
            discreteL2Norm 1 M (discreteTimeDiff τ (u1 (n + 1)) (u1 n)) +
              discreteL2Norm 1 M (discreteLaplacian 1 M (u1 (n + 1))) ≤ M1)) ∧
        (∀ τ : ℝ, 0 < τ → τ ≤ 1 →
          τ ≤ sESAV2TimeStepBound 1 (1 / 100) β κ M F benchmarkInit →
          let u2 := fun n ↦ (sESAV2Seq 1 (1 / 100) κ τ M F f u0 n).1
          let s2 := fun n ↦ (sESAV2Seq 1 (1 / 100) κ τ M F f u0 n).2
          let uHat2 := fun n ↦ (sESAV2HatSeq 1 (1 / 100) κ τ M F f u0 n).1
          let sHat2 := fun n ↦ (sESAV2HatSeq 1 (1 / 100) κ τ M F f u0 n).2
          IsSESAV2Rollout 1 (1 / 100) κ τ M F f u0 u2 s2 uHat2 sHat2 ∧
          Antitone (fun n ↦ savModifiedEnergy 1 M (1 / 100) (u2 n) (s2 n)) ∧
          (∀ n : ℕ, (‖u2 n‖ ≤ β ∧ ‖uHat2 n‖ ≤ β) ∧
            ∀ p : ZMod M × ZMod M, u2 n p ∈ Set.Ioo (-1) 1 ∧ uHat2 n p ∈ Set.Ioo (-1) 1) ∧
          (∀ n : ℕ, n ≤ Nat.floor (2 / τ) →
            0 < G2inf ∧
            (G2inf ≤ savWeight 1 M F (u2 n) (s2 n) ∧ savWeight 1 M F (u2 n) (s2 n) ≤ Gsup) ∧
            (G2inf ≤ savWeight 1 M F (uHat2 n) (sHat2 n) ∧
              savWeight 1 M F (uHat2 n) (sHat2 n) ≤ Gsup)) ∧
          (∀ n : ℕ, n ≤ Nat.floor (2 / τ) →
            τ⁻¹ * discreteL2Norm 1 M (uHat2 n - u2 n) +
              discreteL2Norm 1 M (discreteLaplacian 1 M (uHat2 n)) ≤ M2) ∧
          (∀ n : ℕ, n + 1 ≤ Nat.floor (2 / τ) →
            τ⁻¹ * discreteL2Norm 1 M (u2 (n + 1) - u2 n) +
              discreteL2Norm 1 M (discreteLaplacian 1 M (u2 (n + 1))) ≤ M2)) := by
  dsimp only
  let β := floryHugginsBeta (4 / 5) (8 / 5)
  have hbounds := floryHugginsBeta_benchmark_bounds
  have hβ_lt_one : β < 1 := hbounds.2.trans (by norm_num)
  have hsub : Set.Icc (-β) β ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1, hβ_lt_one], by linarith [hx.2, hβ_lt_one]⟩
  have hcore := section4_joint_benchmark_core
    (F := floryHugginsPotential (4 / 5) (8 / 5)) (f := floryHugginsReaction (4 / 5) (8 / 5))
    (κ := 802 / 100) (by linarith [hbounds.1])
    (fun x hx ↦ contDiffAt_floryHugginsPotential (4 / 5) (8 / 5) (hsub hx))
    (satisfiesMBPCondition_floryHugginsReaction (4 / 5) (8 / 5))
    (fun x hx ↦ contDiffAt_floryHugginsReaction (4 / 5) (8 / 5) (hsub hx))
    derivSupNorm_floryHuggins_benchmark_le
  refine ⟨hbounds, derivSupNorm_floryHuggins_benchmark_le, hcore.1, hcore.2.1, ?_⟩
  intro M _ hM
  obtain ⟨hdt_pos, hs1, hs2⟩ := hcore.2.2 M hM
  refine ⟨hdt_pos, fun τ hτ ↦ ?_, fun τ hτ hτ1 hdt ↦ ?_⟩
  · obtain ⟨hr1, ha1, hn1, hw1, hh1⟩ := hs1 τ hτ
    exact ⟨hr1, ha1, fun n ↦ ⟨hn1 n, fun p ↦ hsub (abs_le.mp ((abs_apply_le_norm _ p).trans
      (hn1 n)))⟩, hw1, hh1⟩
  · obtain ⟨hr2, ha2, hn2, hw2, hhat2, hh2⟩ := hs2 τ hτ hτ1 hdt
    exact ⟨hr2, ha2, fun n ↦ ⟨hn2 n, fun p ↦
      ⟨hsub (abs_le.mp ((abs_apply_le_norm _ p).trans (hn2 n).1)),
       hsub (abs_le.mp ((abs_apply_le_norm _ p).trans (hn2 n).2))⟩⟩, hw2, hhat2, hh2⟩

end BenchmarkInstantiations

end Papers.arxiv_2203_06829
