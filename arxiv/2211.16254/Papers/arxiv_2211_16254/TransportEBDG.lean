module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric J. Ching, Ryan F. Johnson, Andrew D.
   Kercher, "Positivity-preserving and entropy-bounded discontinuous Galerkin method for the
   chemically reacting, compressible Euler equations. Part I: The one-dimensional case",
   arXiv:2211.16254, https://arxiv.org/abs/2211.16254, DOI:
   https://doi.org/10.1016/j.jcp.2024.112881. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_16254.EntropyConvexity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination
import Papers.arxiv_2211_16254.SpecificEntropyLemmas

/-!
# Transport Step: Entropy-Bounded Discontinuous Galerkin Scheme in One Dimension

Formalizes Section 5 of Eric J. Ching, Ryan F. Johnson, and
Andrew D. Kercher, *"Positivity-preserving and entropy-bounded discontinuous Galerkin method for
the chemically reacting, compressible Euler equations. Part I: The one-dimensional case"*
(`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024) 112881) under standard Lean axioms.

## Main declarations and source correspondence

* **Section 5.1 (, Eqs. (1065), (1370),
  `eq:three-point-system`, `eq:p0-time-step-constraint`, `eq:p0-minimum-entropy-principle`)**:
  `StrictEntropyBoundedSet`, `EntropyBoundedSet`, `strictEntropyBoundedSet_subset`,
  `mem_entropyBoundedSet_iff_specificEntropy_ge`, `convex_strictEntropyBoundedSet`,
  `convex_entropyBoundedSet`, `threePointUpdate`, `IsConservativeNumericalFlux`,
  `IsInvariantRegionPreservingOn`, `threePointUpdate_minimum_entropy_principle`,
  `laxFriedrichsFlux`, `eulerLaxFriedrichsFlux`, `isConservativeNumericalFlux_laxFriedrichs`,
  `laxFriedrichsBarState`, `threePointUpdate_laxFriedrichs_eq_barState`,
  `isInvariantRegionPreservingOn_laxFriedrichs`,
  `exists_waveSpeed_eulerLaxFriedrichs_barState_mem_strict`,
  `exists_waveSpeed_eulerLaxFriedrichs_irp_strict`,
  `exists_waveSpeed_eulerLaxFriedrichs_irp_admissible`.
* **Section 5.2 (, Eq. (1173), Theorem 1
  , Remark 2)**: `dgAverageUpdate`, `quadratureSplit_lagrange`,
  `exists_pos_theta_lagrange`, `dgAverageUpdate_eq_convexComb`, `ebdg_cfl_invariance`,
  `ebdg_cfl_invariance_strict`, `ebdg_cfl_invariance_admissible`, `stencilMinEntropy`,
  `ebdg_cfl_specificEntropy_ge_min`, `ssprk_convexComb_mem_entropyBoundedSet`,
  `ssprk_convexComb_mem_strictEntropyBoundedSet`.
* **Section 5.2.1**: `linearScalingPath`,
  `densityLimiterParam`, `densityLimiter`, `speciesConcLimiterParam`, `speciesConcLimiter`,
  `speciesConcLimiter_violates_density_bound`, `concLimiterParam`, `concLimiter`,
  `shiftedEnergyLimiterParam`, `shiftedEnergyLimiter`, `entropyLimiterParam`, `entropyLimiter`,
  `ebdgLimiter`, `ebdgLimiter_mem_entropyBoundedSet`, `average_ebdgLimiter`.
* **Section 5.2.2**: `modifiedFluxAverageUpdate`,
  `modifiedFluxAverageUpdate_eq_decomp`, `modifiedFluxAverageUpdate_eq_dgAverageUpdate`,
  `modifiedFlux_ebdg_cfl_invariance`.
* **Section 5.2.3**: `cfl_implies_local_entropy_bound_cfl`,
  `localEntropyBound_hierarchy`, `p1BasisLeft`, `p1BasisRight`,
  `p1_linear_element_min_specificEntropy`.
* **Section 5.2.4**: `artificialViscosityFlux`,
  `artificialViscosityCoeff`, `artificialViscosityCoeff_nonneg`,
  `artificialViscosityPairing_const_test_eq_zero`.

## Formalization notes

Line 1200 prints $+\theta_R y_\kappa(x_R)$ instead of $-\theta_R y_\kappa(x_R)$ in an intermediate
step leading to Eq. (1173); `quadratureSplit_lagrange` proves Eq. (1173). In Stage 2 (line 1428),
per-species $\theta_i^{(2)}$ enforces $C_i^{(2)} \ge 0$ (`speciesConcLimiter`) but can violate
$\rho \ge \epsilon$ (`speciesConcLimiter_violates_density_bound`), whereas uniform
$\theta^{(2)} = \min_i \theta_i^{(2)}$ (`concLimiter`) preserves $\rho \ge \epsilon$ for Stage 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16254

open Filter Set
open scoped BigOperators Matrix Topology

/-! ### 1. Entropy-Bounded Admissible Sets -/

section EntropyBoundedSets

variable {d n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-- Strict-interior entropy-bounded invariant set
$\mathcal{G}_\sigma^+ = \{y \mid C_1 > 0, \dots, C_{n_s} > 0, \rho > 0, \rho u^* > 0,
s(y) \ge \sigma\}$ (Section 5.1, Eq. (1065)). -/
def StrictEntropyBoundedSet (σ : ℝ) : Set (State d n_s) :=
  {y : State d n_s | IsStrictAdmissibleState mix y ∧ σ ≤ specificEntropy mix y}

@[simp]
theorem mem_strictEntropyBoundedSet_iff (σ : ℝ) (y : State d n_s) :
    y ∈ StrictEntropyBoundedSet mix σ ↔
      IsStrictAdmissibleState mix y ∧ σ ≤ specificEntropy mix y :=
  Iff.rfl

/-- Boundary-inclusive entropy-bounded invariant set
$\mathcal{G}_\sigma = \{y \mid \rho > 0, \rho u^* > 0, C_i \ge 0, \chi_\sigma(y) \ge 0\}$
(Section 5.2, Eq. (1370)). -/
def EntropyBoundedSet (σ : ℝ) : Set (State d n_s) :=
  {y : State d n_s | IsAdmissibleState mix y ∧ 0 ≤ entropyConstraint mix σ y}

@[simp]
theorem mem_entropyBoundedSet_iff (σ : ℝ) (y : State d n_s) :
    y ∈ EntropyBoundedSet mix σ ↔
      IsAdmissibleState mix y ∧ 0 ≤ entropyConstraint mix σ y :=
  Iff.rfl

/-- On admissible states ($\rho > 0$), $\chi_\sigma(y) \ge 0$ is equivalent to $s(y) \ge \sigma$. -/
theorem mem_entropyBoundedSet_iff_specificEntropy_ge (σ : ℝ) (y : State d n_s) :
    y ∈ EntropyBoundedSet mix σ ↔
      IsAdmissibleState mix y ∧ σ ≤ specificEntropy mix y := by
  simp only [mem_entropyBoundedSet_iff]
  refine and_congr_right fun hy ↦ ?_
  have hρ : 0 < density mix y := ((isAdmissibleState_iff mix y).mp hy).2.1
  rw [entropyConstraint_eq_density_mul_sub mix hρ.ne', mul_nonneg_iff_of_pos_left hρ, sub_nonneg]

/-- The strict-interior entropy-bounded set is contained in the boundary-inclusive set
$\mathcal{G}_\sigma$. -/
theorem strictEntropyBoundedSet_subset (σ : ℝ) :
    StrictEntropyBoundedSet (d := d) mix σ ⊆ EntropyBoundedSet mix σ := by
  intro y hy
  rw [mem_entropyBoundedSet_iff_specificEntropy_ge]
  exact ⟨hy.1.isAdmissibleState mix, hy.2⟩

/-- Convexity of the boundary-inclusive entropy-bounded set $\mathcal{G}_\sigma$. -/
theorem convex_entropyBoundedSet (σ : ℝ) :
    Convex ℝ (EntropyBoundedSet (d := d) mix σ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨convex_isAdmissibleState mix hy₁.1 hy₂.1 ha hb hab, ?_⟩
  have hconc := (concaveOn_entropyConstraint mix σ).2 hy₁.1 hy₂.1 ha hb hab
  simp only [smul_eq_mul] at hconc
  exact (add_nonneg (mul_nonneg ha hy₁.2) (mul_nonneg hb hy₂.2)).trans hconc

/-- Convexity of the strict-interior entropy-bounded set $\mathcal{G}_\sigma^+$. -/
theorem convex_strictEntropyBoundedSet (σ : ℝ) :
    Convex ℝ (StrictEntropyBoundedSet (d := d) mix σ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨convex_isStrictAdmissibleState mix hy₁.1 hy₂.1 ha hb hab, ?_⟩
  have hmem := convex_entropyBoundedSet mix σ
    (strictEntropyBoundedSet_subset mix σ hy₁)
    (strictEntropyBoundedSet_subset mix σ hy₂) ha hb hab
  exact ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ _).mp hmem).2

end EntropyBoundedSets

/-! ### 2. Three-Point System and Invariant-Region-Preserving Numerical Fluxes -/

section ThreePointSystem

variable {n_s : ℕ}

/-- One-dimensional $p = 0$ forward-Euler three-point update
$y_\kappa^{j+1} = y_\kappa^j - \frac{\Delta t}{h}
[\mathcal{F}^\dagger(y_\kappa^j, y_{\kappa_L}^j, -1) +
\mathcal{F}^\dagger(y_\kappa^j, y_{\kappa_R}^j, 1)]$
(Equation `eq:three-point-system`). -/
def threePointUpdate (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s)
    (dt h : ℝ) (y yL yR : State 1 n_s) : State 1 n_s :=
  y - (dt / h) • (FNum y yL (-1) + FNum y yR 1)

theorem threePointUpdate_def (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s)
    (dt h : ℝ) (y yL yR : State 1 n_s) :
    threePointUpdate FNum dt h y yL yR =
      y - (dt / h) • (FNum y yL (-1) + FNum y yR 1) := by rfl

/-- Conservation property of a 1D numerical flux:
$\mathcal{F}^\dagger(y_L, y_R, 1) = -\mathcal{F}^\dagger(y_R, y_L, -1)$. -/
def IsConservativeNumericalFlux
    (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s) : Prop :=
  ∀ yL yR : State 1 n_s, FNum yL yR 1 = -FNum yR yL (-1)

@[simp]
theorem isConservativeNumericalFlux_iff
    (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s) :
    IsConservativeNumericalFlux FNum ↔
      ∀ yL yR : State 1 n_s, FNum yL yR 1 = -FNum yR yL (-1) :=
  Iff.rfl

/-- Invariant-region preservation of the 3-point update into `S` for all triples in a
wave-speed-bounded subset `K` under the $p = 0$ CFL constraint $\Delta t \lambda / h \le 1 / 2$
(Section 5.1, Eq. `eq:p0-time-step-constraint`). -/
def IsInvariantRegionPreservingOn (S K : Set (State 1 n_s))
    (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s) (lam : ℝ) : Prop :=
  ∀ ⦃y yL yR : State 1 n_s⦄,
    y ∈ S ∩ K → yL ∈ S ∩ K → yR ∈ S ∩ K →
    ∀ ⦃dt h : ℝ⦄, 0 < dt → 0 < h → dt * lam / h ≤ (1 / 2 : ℝ) →
      threePointUpdate FNum dt h y yL yR ∈ S

@[simp]
theorem isInvariantRegionPreservingOn_iff (S K : Set (State 1 n_s))
    (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s) (lam : ℝ) :
    IsInvariantRegionPreservingOn S K FNum lam ↔
      ∀ ⦃y yL yR : State 1 n_s⦄,
        y ∈ S ∩ K → yL ∈ S ∩ K → yR ∈ S ∩ K →
        ∀ ⦃dt h : ℝ⦄, 0 < dt → 0 < h → dt * lam / h ≤ (1 / 2 : ℝ) →
          threePointUpdate FNum dt h y yL yR ∈ S :=
  Iff.rfl

/-- $p = 0$ discrete minimum entropy principle (Equation `eq:p0-minimum-entropy-principle`):
an invariant-region-preserving 3-point update satisfies
$s(y_\kappa^{j+1}) \ge \min\{s(y_{\kappa_L}^j), s(y_\kappa^j), s(y_{\kappa_R}^j)\}$. -/
theorem threePointUpdate_minimum_entropy_principle (mix : ThermallyPerfectMixture n_s)
    {K : Set (State 1 n_s)}
    {FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s} {lam dt h : ℝ}
    {y yL yR : State 1 n_s}
    (hy : IsAdmissibleState mix y) (hyL : IsAdmissibleState mix yL)
    (hyR : IsAdmissibleState mix yR)
    (hyK : y ∈ K) (hyLK : yL ∈ K) (hyRK : yR ∈ K)
    (hirp : IsInvariantRegionPreservingOn
      (EntropyBoundedSet mix
        (min (specificEntropy mix yL) (min (specificEntropy mix y) (specificEntropy mix yR))))
      K FNum lam)
    (hdt : 0 < dt) (hh : 0 < h) (hcfl : dt * lam / h ≤ (1 / 2 : ℝ)) :
    min (specificEntropy mix yL) (min (specificEntropy mix y) (specificEntropy mix yR)) ≤
      specificEntropy mix (threePointUpdate FNum dt h y yL yR) := by
  set σ := min (specificEntropy mix yL) (min (specificEntropy mix y) (specificEntropy mix yR))
  have hmem : threePointUpdate FNum dt h y yL yR ∈ EntropyBoundedSet mix σ :=
    hirp
      ⟨(mem_entropyBoundedSet_iff_specificEntropy_ge mix σ y).mpr
        ⟨hy, (min_le_right _ _).trans (min_le_left _ _)⟩, hyK⟩
      ⟨(mem_entropyBoundedSet_iff_specificEntropy_ge mix σ yL).mpr ⟨hyL, min_le_left _ _⟩, hyLK⟩
      ⟨(mem_entropyBoundedSet_iff_specificEntropy_ge mix σ yR).mpr
        ⟨hyR, (min_le_right _ _).trans (min_le_right _ _)⟩, hyRK⟩
      hdt hh hcfl
  exact ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ _).mp hmem).2

/-- Global Lax–Friedrichs (Rusanov) numerical flux for a 1D physical flux `F` and wave-speed
estimate `lam`. -/
def laxFriedrichsFlux (F : State 1 n_s → State 1 n_s) (lam : ℝ)
    (yPlus yMinus : State 1 n_s) (n : ℝ) : State 1 n_s :=
  (1 / 2 : ℝ) • (n • (F yPlus + F yMinus) - lam • (yMinus - yPlus))

theorem laxFriedrichsFlux_def (F : State 1 n_s → State 1 n_s) (lam : ℝ)
    (yPlus yMinus : State 1 n_s) (n : ℝ) :
    laxFriedrichsFlux F lam yPlus yMinus n =
      (1 / 2 : ℝ) • (n • (F yPlus + F yMinus) - lam • (yMinus - yPlus)) := by rfl

/-- One-dimensional multicomponent Euler Lax–Friedrichs numerical flux. -/
def eulerLaxFriedrichsFlux (mix : ThermallyPerfectMixture n_s) (lam : ℝ) :
    State 1 n_s → State 1 n_s → ℝ → State 1 n_s :=
  laxFriedrichsFlux (fun y ↦ convectiveFlux mix (0 : Fin 1) y) lam

theorem eulerLaxFriedrichsFlux_def (mix : ThermallyPerfectMixture n_s) (lam : ℝ) :
    eulerLaxFriedrichsFlux mix lam =
      laxFriedrichsFlux (fun y ↦ convectiveFlux mix (0 : Fin 1) y) lam := by rfl

/-- The Lax–Friedrichs numerical flux is conservative for every physical flux `F` and parameter
`lam`. -/
theorem isConservativeNumericalFlux_laxFriedrichs (F : State 1 n_s → State 1 n_s) (lam : ℝ) :
    IsConservativeNumericalFlux (laxFriedrichsFlux F lam) := by
  intro yL yR
  simp only [laxFriedrichsFlux_def]
  module

/-- The multicomponent Euler Lax–Friedrichs numerical flux is conservative. -/
theorem isConservativeNumericalFlux_eulerLaxFriedrichs
    (mix : ThermallyPerfectMixture n_s) (lam : ℝ) :
    IsConservativeNumericalFlux (eulerLaxFriedrichsFlux mix lam) :=
  isConservativeNumericalFlux_laxFriedrichs _ lam

/-- Guermond–Popov / Jiang–Liu Lax–Friedrichs bar state
$\overline{y}_{LR} = \frac{1}{2}(y_L + y_R) + \frac{1}{2\lambda}(F(y_L) - F(y_R))$. -/
def laxFriedrichsBarState (F : State 1 n_s → State 1 n_s) (lam : ℝ)
    (yL yR : State 1 n_s) : State 1 n_s :=
  (1 / 2 : ℝ) • (yL + yR) + (1 / (2 * lam)) • (F yL - F yR)

theorem laxFriedrichsBarState_def (F : State 1 n_s → State 1 n_s) (lam : ℝ)
    (yL yR : State 1 n_s) :
    laxFriedrichsBarState F lam yL yR =
      (1 / 2 : ℝ) • (yL + yR) + (1 / (2 * lam)) • (F yL - F yR) := by rfl

@[simp]
theorem laxFriedrichsBarState_self (F : State 1 n_s → State 1 n_s) (lam : ℝ)
    (y : State 1 n_s) :
    laxFriedrichsBarState F lam y y = y := by
  rw [laxFriedrichsBarState_def, sub_self, smul_zero, add_zero]
  module

/-- Bar-state convex-combination decomposition of the Lax–Friedrichs 3-point update:
with $\mu = \Delta t \lambda / h$,
$y^{j+1} = (1 - \mu) y + \mu \overline{y}_{LR}$. -/
theorem threePointUpdate_laxFriedrichs_eq_barState (F : State 1 n_s → State 1 n_s)
    {lam dt h : ℝ} (hlam : lam ≠ 0) (y yL yR : State 1 n_s) :
    let μ := dt * lam / h
    threePointUpdate (laxFriedrichsFlux F lam) dt h y yL yR =
      (1 - μ) • y + μ • laxFriedrichsBarState F lam yL yR := by
  intro μ
  ext idx
  simp only [threePointUpdate_def, laxFriedrichsFlux_def, laxFriedrichsBarState_def,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, μ]
  field_simp [hlam]
  ring

/-- Invariant-region preservation of the Lax–Friedrichs flux on any convex set `S` whenever the
bar states $\overline{y}_{LR}$ for pairs in `S ∩ K` lie in `S`. -/
theorem isInvariantRegionPreservingOn_laxFriedrichs {S K : Set (State 1 n_s)}
    {F : State 1 n_s → State 1 n_s} {lam : ℝ}
    (hS : Convex ℝ S) (hlam : 0 < lam)
    (hbar : ∀ ⦃yL yR : State 1 n_s⦄, yL ∈ S ∩ K → yR ∈ S ∩ K →
      laxFriedrichsBarState F lam yL yR ∈ S) :
    IsInvariantRegionPreservingOn S K (laxFriedrichsFlux F lam) lam := by
  intro y yL yR hy hyL hyR dt h hdt hh hcfl
  rw [threePointUpdate_laxFriedrichs_eq_barState F hlam.ne']
  set μ := dt * lam / h
  have hμ_pos : 0 < μ := by positivity
  exact hS hy.1 (hbar hyL hyR) (by linarith) hμ_pos.le (sub_add_cancel 1 μ)

/-- Pairwise Lax–Friedrichs bar-state invariance for the physical 1D multicomponent Euler flux:
for any two states $y_L, y_R \in \mathcal{G}_\sigma^+$, there exists a finite wave-speed bound
$\lambda_0 > 0$ above which $\overline{y}_{LR} \in \mathcal{G}_\sigma^+$. -/
theorem exists_waveSpeed_eulerLaxFriedrichs_barState_mem_strict [NeZero n_s]
    (mix : ThermallyPerfectMixture n_s) {σ : ℝ} {yL yR : State 1 n_s}
    (hyL : yL ∈ StrictEntropyBoundedSet mix σ) (hyR : yR ∈ StrictEntropyBoundedSet mix σ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      laxFriedrichsBarState (fun y ↦ convectiveFlux mix (0 : Fin 1) y) lam yL yR ∈
        StrictEntropyBoundedSet mix σ := by
  by_cases hEq : yL = yR
  · subst hEq
    exact ⟨1, zero_lt_one, fun lam _ ↦ by simpa only [laxFriedrichsBarState_self] using hyL⟩
  · let yMid : State 1 n_s := (1 / 2 : ℝ) • yL + (1 / 2 : ℝ) • yR
    let w : State 1 n_s :=
      (1 / 2 : ℝ) • (convectiveFlux mix (0 : Fin 1) yL - convectiveFlux mix (0 : Fin 1) yR)
    let γ : ℝ → State 1 n_s := fun t ↦ yMid + t • w
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = yMid := by simp [γ]
    have hyMid_strict : IsStrictAdmissibleState mix yMid :=
      convex_isStrictAdmissibleState mix hyL.1 hyR.1 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hyMid_C, hyMid_ρ, hyMid_u⟩ := (isStrictAdmissibleState_iff mix yMid).mp hyMid_strict
    have hyMid_s : σ < specificEntropy mix yMid := by
      have hq := quasi_concavity_specificEntropy mix hyL.1 hyR.1 hEq
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [hhalf] at hq
      exact (le_min hyL.2 hyR.2).trans_lt hq
    have hyMid_χ : 0 < entropyConstraint mix σ yMid := by
      rw [entropyConstraint_eq_density_mul_sub mix hyMid_ρ.ne']
      exact mul_pos hyMid_ρ (sub_pos.mpr hyMid_s)
    have hC_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin n_s, 0 < stateConc (γ t) i := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      have hCi : Continuous (fun t ↦ stateConc (γ t) i) := by
        simp_rw [stateConc_apply]; exact (continuous_apply _).comp hγ_cont
      exact (isOpen_lt continuous_const hCi).mem_nhds (by simpa [hγ0] using hyMid_C i)
    have hρ_cont : Continuous (fun t ↦ density mix (γ t)) := by
      have heq : (fun t ↦ density mix (γ t)) =
          fun t ↦ ∑ i : Fin n_s, mix.W i * (γ t) ⟨1 + 1 + (i : ℕ), by omega⟩ := by
        ext t; simp only [density_apply, stateConc_apply]
      rw [heq]; fun_prop
    have hρ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < density mix (γ t) :=
      (isOpen_lt continuous_const hρ_cont).mem_nhds (by simpa [hγ0] using hyMid_ρ)
    have hu_contAt : ContinuousAt (fun t ↦ shiftedInternalEnergyDensity mix (γ t)) 0 := by
      have heq : (fun t ↦ shiftedInternalEnergyDensity mix (γ t)) = fun t ↦
          (γ t) ⟨1, by omega⟩ -
            (∑ k : Fin 1, ((γ t) ⟨(k : ℕ), by omega⟩) ^ 2) / (2 * density mix (γ t)) -
            ∑ i : Fin n_s, mix.W i * (γ t) ⟨1 + 1 + (i : ℕ), by omega⟩ *
              internalEnergyCoeff mix i 0 := by
        ext t
        simp only [shiftedInternalEnergyDensity_def, stateTotalEnergy_apply,
          stateMomentum_apply, stateConc_apply]
      rw [heq]
      have hden : 2 * density mix (γ 0) ≠ 0 :=
        mul_ne_zero two_ne_zero (by simpa [hγ0] using hyMid_ρ.ne')
      fun_prop (disch := assumption)
    have hu_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < shiftedInternalEnergyDensity mix (γ t) :=
      hu_contAt.eventually (Ioi_mem_nhds (by simpa [hγ0] using hyMid_u))
    have hstrict_ev : ∀ᶠ t in 𝓝 (0 : ℝ), IsStrictAdmissibleState mix (γ t) := by
      filter_upwards [hC_ev, hρ_ev, hu_ev] with t hC hρ hu
      exact (isStrictAdmissibleState_iff mix (γ t)).mpr ⟨hC, hρ, hu⟩
    have hadm_ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ {z : State 1 n_s | IsAdmissibleState mix z} :=
      hstrict_ev.mono fun t ht ↦ ht.isAdmissibleState mix
    have hχ_contAt : ContinuousAt (fun t ↦ entropyConstraint mix σ (γ t)) 0 := by
      have hχ_cwa := (continuousOn_entropyConstraint_of_admissible mix σ) (γ 0)
        (by simpa [hγ0] using hyMid_strict.isAdmissibleState mix)
      exact hχ_cwa.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_cont.continuousAt hadm_ev)
    have hχ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < entropyConstraint mix σ (γ t) :=
      hχ_contAt.eventually (Ioi_mem_nhds (by simpa [hγ0] using hyMid_χ))
    have hmem_ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ StrictEntropyBoundedSet mix σ := by
      filter_upwards [hstrict_ev, hχ_ev] with t ht hχ
      have htρ := ((isStrictAdmissibleState_iff mix (γ t)).mp ht).2.1
      rw [entropyConstraint_eq_density_mul_sub mix htρ.ne'] at hχ
      exact ⟨ht, by linarith [pos_of_mul_pos_right hχ htρ.le]⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmem_ev
    refine ⟨2 / δ, div_pos two_pos hδ_pos, fun lam hlam ↦ ?_⟩
    have hlam_pos : 0 < lam := (div_pos two_pos hδ_pos).trans_le hlam
    have hdist : dist lam⁻¹ (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hlam_pos)]
      have hinv : lam⁻¹ ≤ δ / 2 := by
        rw [inv_le_comm₀ hlam_pos (half_pos hδ_pos)]; simpa [one_div] using hlam
      linarith
    have hbar_eq :
        laxFriedrichsBarState (fun y ↦ convectiveFlux mix (0 : Fin 1) y) lam yL yR = γ lam⁻¹ := by
      ext idx
      simp only [laxFriedrichsBarState_def, γ, yMid, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hlam_pos.ne']
    rw [hbar_eq]
    exact hδ hdist

/-- Invariant-region preservation of the physical 1D multicomponent Euler Lax–Friedrichs flux
`eulerLaxFriedrichsFlux` on $\mathcal{G}_\sigma^+$ over any finite stencil $K \subseteq
\mathcal{G}_\sigma^+$ for sufficiently large wave-speed estimate $\lambda \ge \lambda_0$. -/
theorem exists_waveSpeed_eulerLaxFriedrichs_irp_strict [NeZero n_s]
    (mix : ThermallyPerfectMixture n_s) (σ : ℝ) (K : Finset (State 1 n_s))
    (hK : (K : Set (State 1 n_s)) ⊆ StrictEntropyBoundedSet mix σ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      IsInvariantRegionPreservingOn (StrictEntropyBoundedSet mix σ) (K : Set (State 1 n_s))
        (eulerLaxFriedrichsFlux mix lam) lam := by
  by_cases hKne : K.Nonempty
  · classical
    let lamPair : State 1 n_s × State 1 n_s → ℝ := fun p ↦
      if hp : p.1 ∈ K ∧ p.2 ∈ K then
        (exists_waveSpeed_eulerLaxFriedrichs_barState_mem_strict mix
          (hK hp.1) (hK hp.2)).choose
      else 1
    set lam₀ := (K ×ˢ K).sup' (hKne.product hKne) lamPair
    obtain ⟨y₀, hy₀⟩ := hKne
    have hlam₀_pos : 0 < lam₀ := by
      have hmem : (y₀, y₀) ∈ K ×ˢ K := Finset.mem_product.mpr ⟨hy₀, hy₀⟩
      have hpos : 0 < lamPair (y₀, y₀) := by
        simp only [lamPair, hy₀, and_self, ↓reduceDIte]
        exact (exists_waveSpeed_eulerLaxFriedrichs_barState_mem_strict mix
          (hK hy₀) (hK hy₀)).choose_spec.1
      exact hpos.trans_le (Finset.le_sup' lamPair hmem)
    refine ⟨lam₀, hlam₀_pos, fun lam hlam ↦ ?_⟩
    rw [eulerLaxFriedrichsFlux_def]
    refine isInvariantRegionPreservingOn_laxFriedrichs (convex_strictEntropyBoundedSet mix σ)
      (hlam₀_pos.trans_le hlam) fun yL yR hyL hyR ↦ ?_
    have hyLK : yL ∈ K := hyL.2
    have hyRK : yR ∈ K := hyR.2
    have hmem : (yL, yR) ∈ K ×ˢ K := Finset.mem_product.mpr ⟨hyLK, hyRK⟩
    have hle : lamPair (yL, yR) ≤ lam := (Finset.le_sup' lamPair hmem).trans hlam
    simp only [lamPair, hyLK, hyRK, and_self, ↓reduceDIte] at hle
    exact (exists_waveSpeed_eulerLaxFriedrichs_barState_mem_strict mix
      (hK hyLK) (hK hyRK)).choose_spec.2 lam hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    refine ⟨1, zero_lt_one, fun lam _ y yL yR hy _ _ _ _ _ _ _ ↦ ?_⟩
    simp at hy

/-- Invariant-region preservation of the physical 1D multicomponent Euler Lax–Friedrichs flux
`eulerLaxFriedrichsFlux` on the boundary-inclusive set $\mathcal{G}_\sigma$ over any finite
stencil $K \subseteq \mathcal{G}_\sigma^+$ for sufficiently large $\lambda \ge \lambda_0$. -/
theorem exists_waveSpeed_eulerLaxFriedrichs_irp_admissible [NeZero n_s]
    (mix : ThermallyPerfectMixture n_s) (σ : ℝ) (K : Finset (State 1 n_s))
    (hK : (K : Set (State 1 n_s)) ⊆ StrictEntropyBoundedSet mix σ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      IsInvariantRegionPreservingOn (EntropyBoundedSet mix σ) (K : Set (State 1 n_s))
        (eulerLaxFriedrichsFlux mix lam) lam := by
  obtain ⟨lam₀, hlam₀, hstrict⟩ := exists_waveSpeed_eulerLaxFriedrichs_irp_strict mix σ K hK
  refine ⟨lam₀, hlam₀, fun lam hlam y yL yR hy hyL hyR dt h hdt hh hcfl ↦
    strictEntropyBoundedSet_subset mix σ ?_⟩
  exact hstrict lam hlam ⟨hK hy.2, hy.2⟩ ⟨hK hyL.2, hyL.2⟩ ⟨hK hyR.2, hyR.2⟩ hdt hh hcfl

end ThreePointSystem

/-! ### 3. Quadrature Splitting, Theorem 1 (1D EBDG CFL Condition), Remark 2, and SSPRK -/

section Theorem1CFL

variable {n_s : ℕ}

/-- One-dimensional DG element-average forward-Euler update
$\overline{y}_\kappa^{j+1} = \overline{y}_\kappa^j - \frac{\Delta t}{h}
[\mathcal{F}^\dagger(y_\kappa^j(x_L), y_{\kappa_L}^j(x_L), -1) +
\mathcal{F}^\dagger(y_\kappa^j(x_R), y_{\kappa_R}^j(x_R), 1)]$
(Equation `eq:fully-discrete-form-average-unexpanded`). -/
def dgAverageUpdate (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s)
    (dt h : ℝ) (yBar yL yR yLMinus yRMinus : State 1 n_s) : State 1 n_s :=
  yBar - (dt / h) • (FNum yL yLMinus (-1) + FNum yR yRMinus 1)

theorem dgAverageUpdate_def (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s)
    (dt h : ℝ) (yBar yL yR yLMinus yRMinus : State 1 n_s) :
    dgAverageUpdate FNum dt h yBar yL yR yLMinus yRMinus =
      yBar - (dt / h) • (FNum yL yLMinus (-1) + FNum yR yRMinus 1) := by rfl

/-- Quadrature splitting using Lagrange basis functions $\psi_q$ for non-endpoint quadrature rules
(Equation `eq:element-average-convex-combination`, Section 5.2):
setting $\theta_q = w_q - \theta_L \psi_q(x_L) - \theta_R \psi_q(x_R)$ yields both
$\sum_q \theta_q + \theta_L + \theta_R = 1$ and
$\sum_q w_q y_q = \sum_q \theta_q y_q + \theta_L y_L + \theta_R y_R$. -/
theorem quadratureSplit_lagrange {d : ℕ} {ι : Type*} [Fintype ι]
    (w ψL ψR : ι → ℝ) (y : ι → State d n_s) (yL yR : State d n_s) (θL θR : ℝ)
    (hw_sum : ∑ q : ι, w q = 1) (hψL_sum : ∑ q : ι, ψL q = 1) (hψR_sum : ∑ q : ι, ψR q = 1)
    (hyL : ∑ q : ι, ψL q • y q = yL) (hyR : ∑ q : ι, ψR q • y q = yR) :
    ((∑ q : ι, (w q - θL * ψL q - θR * ψR q)) + θL + θR = 1) ∧
      (∑ q : ι, w q • y q =
        (∑ q : ι, (w q - θL * ψL q - θR * ψR q) • y q) + θL • yL + θR • yR) := by
  constructor
  · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hψL_sum, hψR_sum]
    ring
  · have hsplit :
        (∑ q : ι, (w q - θL * ψL q - θR * ψR q) • y q) =
          (∑ q : ι, w q • y q) - θL • (∑ q : ι, ψL q • y q) - θR • (∑ q : ι, ψR q • y q) := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
    rw [hsplit, hyL, hyR]
    abel

/-- Existence of positive endpoint weights $\theta_L > 0, \theta_R > 0$ keeping all interior
splitting weights $\theta_q = w_q - \theta_L \psi_q(x_L) - \theta_R \psi_q(x_R) \ge 0$ whenever
the quadrature weights $w_q > 0$ (Section 5.2, lines 1203–1205). -/
theorem exists_pos_theta_lagrange {ι : Type*} [Finite ι] (w ψL ψR : ι → ℝ)
    (hw : ∀ q : ι, 0 < w q) :
    ∃ θL θR : ℝ, 0 < θL ∧ 0 < θR ∧ ∀ q : ι, 0 ≤ w q - θL * ψL q - θR * ψR q := by
  have : Fintype ι := Fintype.ofFinite ι
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · set wMin := Finset.univ.inf' hne w
    set M := Finset.univ.sup' hne (fun q ↦ |ψL q| + |ψR q|) + 1
    have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff hne).mpr fun q _ ↦ hw q
    have hM_pos : 0 < M := by
      obtain ⟨q₀, hq₀⟩ := hne
      linarith [(add_nonneg (abs_nonneg (ψL q₀)) (abs_nonneg (ψR q₀))).trans
        (Finset.le_sup' (fun q ↦ |ψL q| + |ψR q|) hq₀)]
    refine ⟨wMin / M, wMin / M, div_pos hwMin_pos hM_pos, div_pos hwMin_pos hM_pos, fun q ↦ ?_⟩
    have hwq : wMin ≤ w q := Finset.inf'_le w (Finset.mem_univ q)
    have hψq : |ψL q| + |ψR q| ≤ M := by
      linarith [Finset.le_sup' (fun r ↦ |ψL r| + |ψR r|) (Finset.mem_univ q)]
    have hbound : wMin / M * ψL q + wMin / M * ψR q ≤ wMin :=
      calc wMin / M * ψL q + wMin / M * ψR q = wMin / M * (ψL q + ψR q) := by ring
        _ ≤ wMin / M * (|ψL q| + |ψR q|) :=
            mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _))
              (div_nonneg hwMin_pos.le hM_pos.le)
        _ ≤ wMin / M * M := mul_le_mul_of_nonneg_left hψq (div_nonneg hwMin_pos.le hM_pos.le)
        _ = wMin := div_mul_cancel₀ wMin hM_pos.ne'
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun q ↦
      absurd (Finset.mem_univ q) (hne ▸ Finset.notMem_empty q)⟩

/-- Convex-combination decomposition of the 1D DG element-average update into interior quadrature
states and two $p = 0$ three-point updates (Equation `eq:fully-discrete-form-average` and proof
of Theorem 1). -/
theorem dgAverageUpdate_eq_convexComb {ι : Type*} [Fintype ι]
    {FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s}
    {dt h θL θR : ℝ} {θ : ι → ℝ} {y : ι → State 1 n_s}
    {yBar yL yR yLMinus yRMinus : State 1 n_s}
    (hcons : IsConservativeNumericalFlux FNum)
    (hyBar : yBar = (∑ q : ι, θ q • y q) + θL • yL + θR • yR)
    (hθL : θL ≠ 0) (hθR : θR ≠ 0) :
    dgAverageUpdate FNum dt h yBar yL yR yLMinus yRMinus =
      (∑ q : ι, θ q • y q) +
        θL • threePointUpdate FNum dt (θL * h) yL yLMinus yR +
        θR • threePointUpdate FNum dt (θR * h) yR yL yRMinus := by
  have h1 : θL * (dt / (θL * h)) = dt / h := by field_simp [hθL]
  have h2 : θR * (dt / (θR * h)) = dt / h := by field_simp [hθR]
  have hcancel : FNum yL yR 1 + FNum yR yL (-1) = 0 := by rw [hcons yL yR, neg_add_cancel]
  rw [dgAverageUpdate_def, threePointUpdate_def, threePointUpdate_def, hyBar]
  simp only [smul_sub, smul_smul, h1, h2]
  ext idx
  have hcancel_i : FNum yL yR 1 idx + FNum yR yL (-1) idx = 0 := congrFun hcancel idx
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (dt / h) * hcancel_i

/-- **Theorem 1**: If all interior quadrature states and
interior/exterior boundary states lie in a convex invariant region `S` with boundary states in a
wave-speed-bounded subset `K`, the numerical flux is conservative and invariant-region-preserving
on `(S, K)` with wave-speed bound `lam`, and
$\frac{\Delta t \lambda}{h} \le \frac{1}{2} \min\{\theta_L, \theta_R\}$ with
$\theta_L > 0, \theta_R > 0, \theta_q \ge 0$, then the updated element average
$\overline{y}_\kappa^{j+1}$ lies in `S`. -/
theorem ebdg_cfl_invariance {ι : Type*} [Fintype ι] {S K : Set (State 1 n_s)}
    {FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s}
    {lam dt h θL θR : ℝ} {θ : ι → ℝ} {y : ι → State 1 n_s}
    {yBar yL yR yLMinus yRMinus : State 1 n_s}
    (hS : Convex ℝ S)
    (hyBar : yBar = (∑ q : ι, θ q • y q) + θL • yL + θR • yR)
    (hθq : ∀ q : ι, 0 ≤ θ q) (hθL : 0 < θL) (hθR : 0 < θR)
    (hsum : (∑ q : ι, θ q) + θL + θR = 1)
    (hy : ∀ q : ι, y q ∈ S) (hyL : yL ∈ S) (hyR : yR ∈ S)
    (hyLMinus : yLMinus ∈ S) (hyRMinus : yRMinus ∈ S)
    (hyLK : yL ∈ K) (hyRK : yR ∈ K) (hyLMinusK : yLMinus ∈ K) (hyRMinusK : yRMinus ∈ K)
    (hcons : IsConservativeNumericalFlux FNum)
    (hirp : IsInvariantRegionPreservingOn S K FNum lam)
    (hdt : 0 < dt) (hh : 0 < h)
    (hcfl : dt * lam / h ≤ (1 / 2 : ℝ) * min θL θR) :
    dgAverageUpdate FNum dt h yBar yL yR yLMinus yRMinus ∈ S := by
  rw [dgAverageUpdate_eq_convexComb hcons hyBar hθL.ne' hθR.ne']
  have hcflL : dt * lam / (θL * h) ≤ (1 / 2 : ℝ) := by
    rw [div_mul_eq_div_div_swap, div_le_iff₀ hθL]
    exact hcfl.trans (mul_le_mul_of_nonneg_left (min_le_left θL θR) (by norm_num))
  have hcflR : dt * lam / (θR * h) ≤ (1 / 2 : ℝ) := by
    rw [div_mul_eq_div_div_swap, div_le_iff₀ hθR]
    exact hcfl.trans (mul_le_mul_of_nonneg_left (min_le_right θL θR) (by norm_num))
  set yS1 := threePointUpdate FNum dt (θL * h) yL yLMinus yR
  set yS2 := threePointUpdate FNum dt (θR * h) yR yL yRMinus
  have hyS1 : yS1 ∈ S :=
    hirp ⟨hyL, hyLK⟩ ⟨hyLMinus, hyLMinusK⟩ ⟨hyR, hyRK⟩ hdt (mul_pos hθL hh) hcflL
  have hyS2 : yS2 ∈ S :=
    hirp ⟨hyR, hyRK⟩ ⟨hyL, hyLK⟩ ⟨hyRMinus, hyRMinusK⟩ hdt (mul_pos hθR hh) hcflR
  set sQ := ∑ q : ι, θ q
  set sB := θL + θR
  have hsB_pos : 0 < sB := add_pos hθL hθR
  have hyB : (θL / sB) • yS1 + (θR / sB) • yS2 ∈ S :=
    hS hyS1 hyS2 (div_nonneg hθL.le hsB_pos.le) (div_nonneg hθR.le hsB_pos.le)
      (by rw [← add_div, div_self hsB_pos.ne'])
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun q _ ↦ hθq q) with hsQ0 | hsQ_pos
  · have hθ0 : ∀ q : ι, θ q = 0 := fun q ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hθq r).mp hsQ0.symm q (Finset.mem_univ q)
    have hsB1 : sB = 1 := by linarith
    have heq : (∑ q : ι, θ q • y q) + θL • yS1 + θR • yS2 = (θL / sB) • yS1 + (θR / sB) • yS2 := by
      simp [hθ0, hsB1]
    rwa [heq]
  · have hyQ : (∑ q : ι, (θ q / sQ) • y q) ∈ S :=
      hS.sum_mem (fun q _ ↦ div_nonneg (hθq q) hsQ_pos.le)
        (by rw [← Finset.sum_div, div_self hsQ_pos.ne']) (fun q _ ↦ hy q)
    have hcomb := hS hyQ hyB hsQ_pos.le hsB_pos.le (by linarith)
    convert hcomb using 1
    rw [Finset.smul_sum, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hsB_pos.ne', mul_div_cancel₀ _ hsB_pos.ne', add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hsQ_pos.ne']

/-- Theorem 1 specialized to the strict-interior entropy-bounded set $\mathcal{G}_\sigma^+$. -/
theorem ebdg_cfl_invariance_strict {ι : Type*} [Fintype ι] (mix : ThermallyPerfectMixture n_s)
    {K : Set (State 1 n_s)}
    {σ lam dt h θL θR : ℝ} {FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s}
    {θ : ι → ℝ} {y : ι → State 1 n_s} {yBar yL yR yLMinus yRMinus : State 1 n_s}
    (hyBar : yBar = (∑ q : ι, θ q • y q) + θL • yL + θR • yR)
    (hθq : ∀ q : ι, 0 ≤ θ q) (hθL : 0 < θL) (hθR : 0 < θR)
    (hsum : (∑ q : ι, θ q) + θL + θR = 1)
    (hy : ∀ q : ι, y q ∈ StrictEntropyBoundedSet mix σ)
    (hyL : yL ∈ StrictEntropyBoundedSet mix σ) (hyR : yR ∈ StrictEntropyBoundedSet mix σ)
    (hyLMinus : yLMinus ∈ StrictEntropyBoundedSet mix σ)
    (hyRMinus : yRMinus ∈ StrictEntropyBoundedSet mix σ)
    (hyLK : yL ∈ K) (hyRK : yR ∈ K) (hyLMinusK : yLMinus ∈ K) (hyRMinusK : yRMinus ∈ K)
    (hcons : IsConservativeNumericalFlux FNum)
    (hirp : IsInvariantRegionPreservingOn (StrictEntropyBoundedSet mix σ) K FNum lam)
    (hdt : 0 < dt) (hh : 0 < h) (hcfl : dt * lam / h ≤ (1 / 2 : ℝ) * min θL θR) :
    dgAverageUpdate FNum dt h yBar yL yR yLMinus yRMinus ∈ StrictEntropyBoundedSet mix σ :=
  ebdg_cfl_invariance (convex_strictEntropyBoundedSet mix σ) hyBar hθq hθL hθR hsum hy hyL hyR
    hyLMinus hyRMinus hyLK hyRK hyLMinusK hyRMinusK hcons hirp hdt hh hcfl

/-- Theorem 1 specialized to the boundary-inclusive entropy-bounded set $\mathcal{G}_\sigma$. -/
theorem ebdg_cfl_invariance_admissible {ι : Type*} [Fintype ι]
    (mix : ThermallyPerfectMixture n_s) {K : Set (State 1 n_s)} {σ lam dt h θL θR : ℝ}
    {FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s}
    {θ : ι → ℝ} {y : ι → State 1 n_s} {yBar yL yR yLMinus yRMinus : State 1 n_s}
    (hyBar : yBar = (∑ q : ι, θ q • y q) + θL • yL + θR • yR)
    (hθq : ∀ q : ι, 0 ≤ θ q) (hθL : 0 < θL) (hθR : 0 < θR)
    (hsum : (∑ q : ι, θ q) + θL + θR = 1)
    (hy : ∀ q : ι, y q ∈ EntropyBoundedSet mix σ)
    (hyL : yL ∈ EntropyBoundedSet mix σ) (hyR : yR ∈ EntropyBoundedSet mix σ)
    (hyLMinus : yLMinus ∈ EntropyBoundedSet mix σ)
    (hyRMinus : yRMinus ∈ EntropyBoundedSet mix σ)
    (hyLK : yL ∈ K) (hyRK : yR ∈ K) (hyLMinusK : yLMinus ∈ K) (hyRMinusK : yRMinus ∈ K)
    (hcons : IsConservativeNumericalFlux FNum)
    (hirp : IsInvariantRegionPreservingOn (EntropyBoundedSet mix σ) K FNum lam)
    (hdt : 0 < dt) (hh : 0 < h) (hcfl : dt * lam / h ≤ (1 / 2 : ℝ) * min θL θR) :
    dgAverageUpdate FNum dt h yBar yL yR yLMinus yRMinus ∈ EntropyBoundedSet mix σ :=
  ebdg_cfl_invariance (convex_entropyBoundedSet mix σ) hyBar hθq hθL hθR hsum hy hyL hyR
    hyLMinus hyRMinus hyLK hyRK hyLMinusK hyRMinusK hcons hirp hdt hh hcfl

/-- Minimum specific thermodynamic entropy over the stencil $\mathcal{D}_\kappa \cup \partial
\mathcal{D}_\kappa^-$ (Equation `eq:sigma-definition` and Remark 2). -/
def stencilMinEntropy {ι : Type*} [Fintype ι] (mix : ThermallyPerfectMixture n_s)
    (y : ι → State 1 n_s) (yL yR yLMinus yRMinus : State 1 n_s) : ℝ :=
  let sB := min (min (specificEntropy mix yL) (specificEntropy mix yR))
    (min (specificEntropy mix yLMinus) (specificEntropy mix yRMinus))
  if h : (Finset.univ : Finset ι).Nonempty then
    min (Finset.univ.inf' h (fun q ↦ specificEntropy mix (y q))) sB
  else sB

theorem stencilMinEntropy_le_interior {ι : Type*} [Fintype ι] (mix : ThermallyPerfectMixture n_s)
    (y : ι → State 1 n_s) (yL yR yLMinus yRMinus : State 1 n_s) (q : ι) :
    stencilMinEntropy mix y yL yR yLMinus yRMinus ≤ specificEntropy mix (y q) := by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨q, Finset.mem_univ q⟩
  simp only [stencilMinEntropy, hne, ↓reduceDIte]
  exact (min_le_left _ _).trans (Finset.inf'_le (fun r ↦ specificEntropy mix (y r))
    (Finset.mem_univ q))

private theorem stencilMinEntropy_le_boundary {ι : Type*} [Fintype ι]
    (mix : ThermallyPerfectMixture n_s) (y : ι → State 1 n_s)
    (yL yR yLMinus yRMinus : State 1 n_s) :
    stencilMinEntropy mix y yL yR yLMinus yRMinus ≤
      min (min (specificEntropy mix yL) (specificEntropy mix yR))
        (min (specificEntropy mix yLMinus) (specificEntropy mix yRMinus)) := by
  simp only [stencilMinEntropy]
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- **Remark 2** (Section 5.2, line 1309): Under the hypotheses of Theorem 1, the updated element
average satisfies the discrete minimum entropy principle
$s(\overline{y}_\kappa^{j+1}) \ge \min_{x \in \mathcal{D}_\kappa \cup \partial\mathcal{D}_\kappa^-}
s(y^j(x))$. -/
theorem ebdg_cfl_specificEntropy_ge_min {ι : Type*} [Fintype ι]
    (mix : ThermallyPerfectMixture n_s) {K : Set (State 1 n_s)} {lam dt h θL θR : ℝ}
    {FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s}
    {θ : ι → ℝ} {y : ι → State 1 n_s} {yBar yL yR yLMinus yRMinus : State 1 n_s}
    (hyBar : yBar = (∑ q : ι, θ q • y q) + θL • yL + θR • yR)
    (hθq : ∀ q : ι, 0 ≤ θ q) (hθL : 0 < θL) (hθR : 0 < θR)
    (hsum : (∑ q : ι, θ q) + θL + θR = 1)
    (hy : ∀ q : ι, IsAdmissibleState mix (y q))
    (hyL : IsAdmissibleState mix yL) (hyR : IsAdmissibleState mix yR)
    (hyLMinus : IsAdmissibleState mix yLMinus) (hyRMinus : IsAdmissibleState mix yRMinus)
    (hyLK : yL ∈ K) (hyRK : yR ∈ K) (hyLMinusK : yLMinus ∈ K) (hyRMinusK : yRMinus ∈ K)
    (hcons : IsConservativeNumericalFlux FNum)
    (hirp : IsInvariantRegionPreservingOn
      (EntropyBoundedSet mix (stencilMinEntropy mix y yL yR yLMinus yRMinus)) K FNum lam)
    (hdt : 0 < dt) (hh : 0 < h) (hcfl : dt * lam / h ≤ (1 / 2 : ℝ) * min θL θR) :
    stencilMinEntropy mix y yL yR yLMinus yRMinus ≤
      specificEntropy mix (dgAverageUpdate FNum dt h yBar yL yR yLMinus yRMinus) := by
  set σ := stencilMinEntropy mix y yL yR yLMinus yRMinus
  have hB := stencilMinEntropy_le_boundary mix y yL yR yLMinus yRMinus
  have hmem := ebdg_cfl_invariance_admissible mix (σ := σ) hyBar hθq hθL hθR hsum
    (fun q ↦ (mem_entropyBoundedSet_iff_specificEntropy_ge mix σ (y q)).mpr
      ⟨hy q, stencilMinEntropy_le_interior mix y yL yR yLMinus yRMinus q⟩)
    ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ yL).mpr
      ⟨hyL, hB.trans ((min_le_left _ _).trans (min_le_left _ _))⟩)
    ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ yR).mpr
      ⟨hyR, hB.trans ((min_le_left _ _).trans (min_le_right _ _))⟩)
    ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ yLMinus).mpr
      ⟨hyLMinus, hB.trans ((min_le_right _ _).trans (min_le_left _ _))⟩)
    ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ yRMinus).mpr
      ⟨hyRMinus, hB.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)
    hyLK hyRK hyLMinusK hyRMinusK hcons hirp hdt hh hcfl
  exact ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ _).mp hmem).2

/-- SSPRK compatibility (Section 5.2, lines 1237–1239): any convex combination of forward-Euler
stages lying in $\mathcal{G}_\sigma$ remains in $\mathcal{G}_\sigma$. -/
theorem ssprk_convexComb_mem_entropyBoundedSet {d m : ℕ} (mix : ThermallyPerfectMixture n_s)
    {σ : ℝ} {α : Fin m → ℝ} {stages : Fin m → State d n_s}
    (hα : ∀ k, 0 ≤ α k) (hsum : ∑ k : Fin m, α k = 1)
    (hstages : ∀ k, stages k ∈ EntropyBoundedSet mix σ) :
    (∑ k : Fin m, α k • stages k) ∈ EntropyBoundedSet mix σ :=
  (convex_entropyBoundedSet mix σ).sum_mem (fun k _ ↦ hα k) hsum (fun k _ ↦ hstages k)

/-- SSPRK compatibility for the strict-interior entropy-bounded set $\mathcal{G}_\sigma^+$. -/
theorem ssprk_convexComb_mem_strictEntropyBoundedSet {d m : ℕ} (mix : ThermallyPerfectMixture n_s)
    {σ : ℝ} {α : Fin m → ℝ} {stages : Fin m → State d n_s}
    (hα : ∀ k, 0 ≤ α k) (hsum : ∑ k : Fin m, α k = 1)
    (hstages : ∀ k, stages k ∈ StrictEntropyBoundedSet mix σ) :
    (∑ k : Fin m, α k • stages k) ∈ StrictEntropyBoundedSet mix σ :=
  (convex_strictEntropyBoundedSet mix σ).sum_mem (fun k _ ↦ hα k) hsum (fun k _ ↦ hstages k)

end Theorem1CFL

/-! ### 4. Four-Stage Positivity-Preserving and Entropy Limiter -/

section LimitingProcedure

variable {X : Type*} {d n_s : ℕ}

private theorem scalingParam_nonneg_mem_Icc {gBar m t : ℝ} (ht : t ≤ gBar) :
    (if t ≤ m then (1 : ℝ) else (gBar - t) / (gBar - m)) ∈ Icc (0 : ℝ) 1 := by
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h
    have hden : 0 < gBar - m := by linarith
    exact ⟨div_nonneg (sub_nonneg.mpr ht) hden.le, (div_le_one hden).mpr (by linarith)⟩

private theorem affine_lower_of_le_scalingParam_nonneg {gBar m gx t θ : ℝ}
    (ht : t ≤ gBar) (hm : m ≤ gx) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ if t ≤ m then (1 : ℝ) else (gBar - t) / (gBar - m)) :
    t ≤ (1 - θ) * gBar + θ * gx := by
  split_ifs at hθ with h
  · have h1 : (1 - θ) * t ≤ (1 - θ) * gBar := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hθ)
    have h2 : θ * t ≤ θ * gx := mul_le_mul_of_nonneg_left (h.trans hm) hθ0
    linarith
  · push Not at h
    have hden : 0 < gBar - m := by linarith
    have hmul : θ * (gBar - m) ≤ gBar - t := (le_div_iff₀ hden).mp hθ
    have hmg : θ * m ≤ θ * gx := mul_le_mul_of_nonneg_left hm hθ0
    linarith

/-- Zhang–Shu linear scaling toward the element average
$\overline{u} + \theta (u(x) - \overline{u})$. -/
def linearScalingPath {E : Type*} [AddCommGroup E] [Module ℝ E]
    (uBar : E) (u : X → E) (θ : ℝ) (x : X) : E :=
  uBar + θ • (u x - uBar)

theorem linearScalingPath_eq_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (uBar : E) (u : X → E) (θ : ℝ) (x : X) :
    linearScalingPath uBar u θ x = (1 - θ) • uBar + θ • u x := by
  simp only [linearScalingPath, sub_smul, smul_sub, one_smul]
  abel

theorem linearScalingPath_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Set E} {uBar : E} {u : X → E} {θ : ℝ} {x : X}
    (hB : Convex ℝ B) (huBar : uBar ∈ B) (hu : u x ∈ B) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    linearScalingPath uBar u θ x ∈ B := by
  rw [linearScalingPath_eq_convex_comb]
  exact hB huBar hu (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)

private theorem weightedAverage_linearScalingPath {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Finset X} {w : X → ℝ} {y : X → E} {yBar : E}
    (hw : ∑ x ∈ D, w x = 1) (havg : ∑ x ∈ D, w x • y x = yBar) (θ : ℝ) :
    ∑ x ∈ D, w x • linearScalingPath yBar y θ x = yBar := by
  have hterm : ∀ x ∈ D, w x • linearScalingPath yBar y θ x =
      (w x * (1 - θ)) • yBar + (θ * w x) • y x := fun x _ ↦ by
    rw [linearScalingPath_eq_convex_comb, smul_add, smul_smul, smul_smul, mul_comm (w x) θ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Finset.sum_mul, hw, one_mul]
  have h2 : (∑ x ∈ D, (θ * w x) • y x) = θ • ∑ x ∈ D, w x • y x := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ ↦ mul_smul θ (w x) (y x)
  rw [h2, havg, ← add_smul, sub_add_cancel, one_smul]

/-- Helper applying `linearScalingPath` to each species concentration component while leaving
momentum and total energy unchanged (Stages 1 and 2 of Section 5.2.1). -/
def scaleConcState (yBar : State d n_s) (y : X → State d n_s)
    (θ : Fin n_s → ℝ) (x : X) : State d n_s :=
  mkState
    (stateMomentum (y x))
    (stateTotalEnergy (y x))
    (fun i ↦ linearScalingPath (stateConc yBar i) (fun z ↦ stateConc (y z) i) (θ i) x)

@[simp]
theorem stateMomentum_scaleConcState (yBar : State d n_s) (y : X → State d n_s)
    (θ : Fin n_s → ℝ) (x : X) (k : Fin d) :
    stateMomentum (scaleConcState yBar y θ x) k = stateMomentum (y x) k :=
  stateMomentum_mkState _ _ _ k

@[simp]
theorem stateTotalEnergy_scaleConcState (yBar : State d n_s) (y : X → State d n_s)
    (θ : Fin n_s → ℝ) (x : X) :
    stateTotalEnergy (scaleConcState yBar y θ x) = stateTotalEnergy (y x) :=
  stateTotalEnergy_mkState _ _ _

@[simp]
theorem stateConc_scaleConcState (yBar : State d n_s) (y : X → State d n_s)
    (θ : Fin n_s → ℝ) (x : X) (i : Fin n_s) :
    stateConc (scaleConcState yBar y θ x) i =
      linearScalingPath (stateConc yBar i) (fun z ↦ stateConc (y z) i) (θ i) x :=
  stateConc_mkState _ _ _ i

private theorem weightedAverage_scaleConcState {D : Finset X} {w : X → ℝ}
    {y : X → State d n_s} {yBar : State d n_s}
    (hw : ∑ x ∈ D, w x = 1) (havg : ∑ x ∈ D, w x • y x = yBar) (θ : Fin n_s → ℝ) :
    ∑ x ∈ D, w x • scaleConcState yBar y θ x = yBar := by
  have hmom_sum : ∀ (f : X → State d n_s) (k : Fin d),
      stateMomentum (∑ x ∈ D, w x • f x) k = ∑ x ∈ D, w x * stateMomentum (f x) k := fun f k ↦ by
    simp only [stateMomentum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hetot_sum : ∀ f : X → State d n_s,
      stateTotalEnergy (∑ x ∈ D, w x • f x) = ∑ x ∈ D, w x * stateTotalEnergy (f x) := fun f ↦ by
    simp only [stateTotalEnergy_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hconc_sum : ∀ (f : X → State d n_s) (i : Fin n_s),
      stateConc (∑ x ∈ D, w x • f x) i = ∑ x ∈ D, w x * stateConc (f x) i := fun f i ↦ by
    simp only [stateConc_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine state_ext (fun k ↦ ?_) ?_ (fun i ↦ ?_)
  · rw [hmom_sum, ← havg, hmom_sum]; simp only [stateMomentum_scaleConcState]
  · rw [hetot_sum, ← havg, hetot_sum]; simp only [stateTotalEnergy_scaleConcState]
  · rw [hconc_sum]
    have hci : ∑ x ∈ D, w x • stateConc (y x) i = stateConc yBar i := by
      simpa only [smul_eq_mul] using
        (hconc_sum y i).symm.trans (congrArg (fun z ↦ stateConc z i) havg)
    simpa only [stateConc_scaleConcState, smul_eq_mul] using
      weightedAverage_linearScalingPath hw hci (θ i)

private theorem density_scaleConcState_uniform (mix : ThermallyPerfectMixture n_s)
    (yBar : State d n_s) (y : X → State d n_s) (θ : ℝ) (x : X) :
    density mix (scaleConcState yBar y (fun _ ↦ θ) x) =
      (1 - θ) * density mix yBar + θ * density mix (y x) := by
  simp only [density_apply, stateConc_scaleConcState, linearScalingPath_eq_convex_comb,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! #### Stage 1: Density positivity limiter -/

/-- Stage 1 density-positivity limiter parameter $\theta^{(1)}$ (Section 5.2.1, line 1418). -/
def densityLimiterParam (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (ε : ℝ) : ℝ :=
  let ρMin := D.inf' hD (fun x ↦ density mix (y x))
  if ε ≤ ρMin then 1 else (density mix yBar - ε) / (density mix yBar - ρMin)

theorem densityLimiterParam_def (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (ε : ℝ) :
    densityLimiterParam mix hD yBar y ε =
      if ε ≤ D.inf' hD (fun x ↦ density mix (y x)) then 1
      else (density mix yBar - ε) /
        (density mix yBar - D.inf' hD (fun x ↦ density mix (y x))) := by rfl

/-- Stage 1 density-positivity limiter $y^{(1)}$ scaling species concentrations via
`linearScalingPath` (Section 5.2.1, line 1414). -/
def densityLimiter (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (ε : ℝ) :
    X → State d n_s :=
  scaleConcState yBar y (fun _ ↦ densityLimiterParam mix hD yBar y ε)

theorem densityLimiterParam_mem_Icc (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {yBar : State d n_s} {y : X → State d n_s} {ε : ℝ}
    (hε : ε ≤ density mix yBar) :
    densityLimiterParam mix hD yBar y ε ∈ Icc (0 : ℝ) 1 :=
  scalingParam_nonneg_mem_Icc hε

theorem density_densityLimiter_ge (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {yBar : State d n_s} {y : X → State d n_s} {ε : ℝ}
    (hε : ε ≤ density mix yBar) {x : X} (hx : x ∈ D) :
    ε ≤ density mix (densityLimiter mix hD yBar y ε x) := by
  rw [densityLimiter, density_scaleConcState_uniform]
  exact affine_lower_of_le_scalingParam_nonneg hε
    (Finset.inf'_le (fun z ↦ density mix (y z)) hx)
    (densityLimiterParam_mem_Icc mix hD hε).1 le_rfl

theorem average_densityLimiter (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {w : X → ℝ} {y : X → State d n_s} {yBar : State d n_s}
    (ε : ℝ) (hw : ∑ x ∈ D, w x = 1) (havg : ∑ x ∈ D, w x • y x = yBar) :
    ∑ x ∈ D, w x • densityLimiter mix hD yBar y ε x = yBar :=
  weightedAverage_scaleConcState hw havg _

/-! #### Stage 2: Species-concentration nonnegativity limiter -/

/-- Per-species Stage 2 concentration limiter parameter $\theta_i^{(2)}$ (Section 5.2.1,
line 1428). -/
def speciesConcLimiterParam {D : Finset X} (hD : D.Nonempty)
    (yBar : State d n_s) (y : X → State d n_s) (i : Fin n_s) : ℝ :=
  let cMin := D.inf' hD (fun x ↦ stateConc (y x) i)
  if 0 ≤ cMin then 1 else stateConc yBar i / (stateConc yBar i - cMin)

theorem speciesConcLimiterParam_def {D : Finset X} (hD : D.Nonempty)
    (yBar : State d n_s) (y : X → State d n_s) (i : Fin n_s) :
    speciesConcLimiterParam hD yBar y i =
      if 0 ≤ D.inf' hD (fun x ↦ stateConc (y x) i) then 1
      else stateConc yBar i /
        (stateConc yBar i - D.inf' hD (fun x ↦ stateConc (y x) i)) := by rfl

/-- Per-species Stage 2 limiter $y^{(2)}$ matching line 1424–1430. -/
def speciesConcLimiter {D : Finset X} (hD : D.Nonempty)
    (yBar : State d n_s) (y : X → State d n_s) : X → State d n_s :=
  scaleConcState yBar y (speciesConcLimiterParam hD yBar y)

theorem speciesConcLimiterParam_mem_Icc {D : Finset X} (hD : D.Nonempty)
    {yBar : State d n_s} {y : X → State d n_s} {i : Fin n_s} (hC : 0 ≤ stateConc yBar i) :
    speciesConcLimiterParam hD yBar y i ∈ Icc (0 : ℝ) 1 := by
  simpa only [speciesConcLimiterParam_def, sub_zero] using scalingParam_nonneg_mem_Icc
    (m := D.inf' hD (fun x ↦ stateConc (y x) i)) hC

theorem stateConc_speciesConcLimiter_nonneg {D : Finset X} (hD : D.Nonempty)
    {yBar : State d n_s} {y : X → State d n_s} {i : Fin n_s} (hC : 0 ≤ stateConc yBar i)
    {x : X} (hx : x ∈ D) :
    0 ≤ stateConc (speciesConcLimiter hD yBar y x) i := by
  rw [speciesConcLimiter, stateConc_scaleConcState, linearScalingPath_eq_convex_comb,
    smul_eq_mul, smul_eq_mul]
  refine affine_lower_of_le_scalingParam_nonneg hC
    (Finset.inf'_le (fun z ↦ stateConc (y z) i) hx)
    (speciesConcLimiterParam_mem_Icc hD hC).1 ?_
  simpa only [speciesConcLimiterParam_def, sub_zero] using le_rfl

theorem average_speciesConcLimiter {D : Finset X} (hD : D.Nonempty) {w : X → ℝ}
    {y : X → State d n_s} {yBar : State d n_s}
    (hw : ∑ x ∈ D, w x = 1) (havg : ∑ x ∈ D, w x • y x = yBar) :
    ∑ x ∈ D, w x • speciesConcLimiter hD yBar y x = yBar :=
  weightedAverage_scaleConcState hw havg _

/-- Counterexample showing that the literal per-species Stage 2 limiter `speciesConcLimiter` can
violate the Stage 1 density lower bound $\rho \ge \epsilon$ even when every point in $D$ and the
cell average $\overline{y}$ satisfy $\rho \ge \epsilon$ (motivating the uniform minimum
$\theta^{(2)} = \min_i \theta_i^{(2)}$ in `concLimiter` and `ebdgLimiter`). -/
theorem speciesConcLimiter_violates_density_bound :
    let D : Finset Bool := {false, true}
    let hD : D.Nonempty := ⟨false, by simp [D]⟩
    ∃ (mix : ThermallyPerfectMixture 2) (yBar : State 1 2) (y : Bool → State 1 2),
      (∑ x ∈ D, (1 / 2 : ℝ) • y x = yBar) ∧
      (∀ i, 0 ≤ stateConc yBar i) ∧
      (∀ x ∈ D, (1 : ℝ) ≤ density mix (y x)) ∧
      (1 : ℝ) ≤ density mix yBar ∧
      density mix (speciesConcLimiter hD yBar y false) = 0 ∧
      density mix (speciesConcLimiter hD yBar y false) < 1 := by
  intro D hD
  let mix : ThermallyPerfectMixture 2 :=
    { R0 := 1, Tref := 1, Pref := 1, W := fun _ ↦ 1, href := fun _ ↦ 0, sref := fun _ ↦ 0,
      np := 0, cpCoeff := fun _ _ ↦ 2, hR0 := zero_lt_one, hTref := zero_lt_one,
      hPref := zero_lt_one, hW := fun _ ↦ zero_lt_one,
      hCv := fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp; norm_num⟩ }
  let yBar : State 1 2 := mkState (fun _ ↦ 0) 10 ![0, 3]
  let y : Bool → State 1 2 := fun b ↦
    if b then mkState (fun _ ↦ 0) 10 ![-2, 13 / 2] else mkState (fun _ ↦ 0) 10 ![2, -1 / 2]
  have havg : ∑ x ∈ D, (1 / 2 : ℝ) • y x = yBar := by
    rw [Finset.sum_pair (by decide : false ≠ true)]
    refine state_ext
      (fun k ↦ by
        change (1 / 2 : ℝ) * stateMomentum (y false) k + (1 / 2 : ℝ) * stateMomentum (y true) k =
          stateMomentum yBar k
        simp [y, yBar])
      (by
        change (1 / 2 : ℝ) * stateTotalEnergy (y false) + (1 / 2 : ℝ) * stateTotalEnergy (y true) =
          stateTotalEnergy yBar
        simp [y, yBar]; norm_num)
      (fun i ↦ by
        change (1 / 2 : ℝ) * stateConc (y false) i + (1 / 2 : ℝ) * stateConc (y true) i =
          stateConc yBar i
        fin_cases i
        · simp [y, yBar]
        · simp [y, yBar]; norm_num)
  have hρBar : (1 : ℝ) ≤ density mix yBar := by
    rw [density_apply, Fin.sum_univ_two]; simp [mix, yBar]
  have hρx : ∀ x ∈ D, (1 : ℝ) ≤ density mix (y x) := fun x _ ↦ by
    cases x <;> rw [density_apply, Fin.sum_univ_two] <;> simp [mix, y] <;> norm_num
  have hc0 : D.inf' hD (fun x ↦ stateConc (y x) 0) = -2 := by simp [D, y]
  have hc1 : D.inf' hD (fun x ↦ stateConc (y x) 1) = -1 / 2 := by
    simp [D, y, min_eq_left (by norm_num : (-1 / 2 : ℝ) ≤ 13 / 2)]
  have hθ0 : speciesConcLimiterParam hD yBar y 0 = 0 := by
    rw [speciesConcLimiterParam_def, hc0]; simp [yBar]
  have hθ1 : speciesConcLimiterParam hD yBar y 1 = 6 / 7 := by
    rw [speciesConcLimiterParam_def, hc1]
    have hnot : ¬ (0 : ℝ) ≤ -1 / 2 := by norm_num
    simp only [hnot, ↓reduceIte, yBar, stateConc_mkState, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hρlim : density mix (speciesConcLimiter hD yBar y false) = 0 := by
    rw [density_apply, Fin.sum_univ_two]
    simp only [speciesConcLimiter, stateConc_scaleConcState, linearScalingPath_eq_convex_comb,
      hθ0, hθ1, smul_eq_mul, mix, yBar, y, Bool.false_eq_true, ↓reduceIte, stateConc_mkState,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨mix, yBar, y, havg, fun i ↦ by fin_cases i <;> simp [yBar], hρx, hρBar, hρlim,
    by linarith⟩

/-- Uniform Stage 2 concentration limiter parameter $\theta^{(2)} = \min_i \theta_i^{(2)}$,
enforcing both $C_i^{(2)} \ge 0$ and preservation of $\rho(y^{(2)}) \ge \epsilon$. -/
def concLimiterParam {D : Finset X} (hD : D.Nonempty)
    (yBar : State d n_s) (y : X → State d n_s) : ℝ :=
  if h : (Finset.univ : Finset (Fin n_s)).Nonempty then
    Finset.univ.inf' h (speciesConcLimiterParam hD yBar y)
  else 1

/-- Uniform Stage 2 concentration limiter $y^{(2)}$. -/
def concLimiter {D : Finset X} (hD : D.Nonempty)
    (yBar : State d n_s) (y : X → State d n_s) : X → State d n_s :=
  scaleConcState yBar y (fun _ ↦ concLimiterParam hD yBar y)

theorem concLimiterParam_mem_Icc {D : Finset X} (hD : D.Nonempty)
    {yBar : State d n_s} {y : X → State d n_s} (hC : ∀ i, 0 ≤ stateConc yBar i) :
    concLimiterParam hD yBar y ∈ Icc (0 : ℝ) 1 := by
  unfold concLimiterParam
  split_ifs with h
  · refine ⟨(Finset.le_inf'_iff h _).mpr fun i _ ↦ (speciesConcLimiterParam_mem_Icc hD (hC i)).1,
      ?_⟩
    obtain ⟨i₀, hi₀⟩ := h
    exact (Finset.inf'_le (speciesConcLimiterParam hD yBar y) hi₀).trans
      (speciesConcLimiterParam_mem_Icc hD (hC i₀)).2
  · exact ⟨zero_le_one, le_rfl⟩

theorem stateConc_concLimiter_nonneg {D : Finset X} (hD : D.Nonempty)
    {yBar : State d n_s} {y : X → State d n_s} (hC : ∀ i, 0 ≤ stateConc yBar i)
    {x : X} (hx : x ∈ D) (i : Fin n_s) :
    0 ≤ stateConc (concLimiter hD yBar y x) i := by
  rw [concLimiter, stateConc_scaleConcState, linearScalingPath_eq_convex_comb,
    smul_eq_mul, smul_eq_mul]
  have hle : concLimiterParam hD yBar y ≤ speciesConcLimiterParam hD yBar y i := by
    have hne : (Finset.univ : Finset (Fin n_s)).Nonempty := ⟨i, Finset.mem_univ i⟩
    simp only [concLimiterParam, hne, ↓reduceDIte]
    exact Finset.inf'_le (speciesConcLimiterParam hD yBar y) (Finset.mem_univ i)
  refine affine_lower_of_le_scalingParam_nonneg (hC i)
    (Finset.inf'_le (fun z ↦ stateConc (y z) i) hx) (concLimiterParam_mem_Icc hD hC).1 ?_
  simpa only [speciesConcLimiterParam_def, sub_zero] using hle

theorem density_concLimiter_ge (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {yBar : State d n_s} {y : X → State d n_s} {ε : ℝ}
    (hC : ∀ i, 0 ≤ stateConc yBar i) (hρBar : ε ≤ density mix yBar)
    {x : X} (hρx : ε ≤ density mix (y x)) :
    ε ≤ density mix (concLimiter hD yBar y x) := by
  rw [concLimiter, density_scaleConcState_uniform]
  have hθ := concLimiterParam_mem_Icc hD (y := y) hC
  linarith [mul_le_mul_of_nonneg_left hρBar (sub_nonneg.mpr hθ.2),
    mul_le_mul_of_nonneg_left hρx hθ.1]

theorem average_concLimiter {D : Finset X} (hD : D.Nonempty) {w : X → ℝ}
    {y : X → State d n_s} {yBar : State d n_s}
    (hw : ∑ x ∈ D, w x = 1) (havg : ∑ x ∈ D, w x • y x = yBar) :
    ∑ x ∈ D, w x • concLimiter hD yBar y x = yBar :=
  weightedAverage_scaleConcState hw havg _

/-! #### Stage 3: Shifted internal energy positivity limiter -/

/-- Stage 3 shifted-internal-energy limiter parameter $\theta^{(3)}$ (Section 5.2.1, line 1438). -/
def shiftedEnergyLimiterParam (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (ε : ℝ) : ℝ :=
  let uMin := D.inf' hD (fun x ↦ shiftedInternalEnergyDensity mix (y x))
  if ε ≤ uMin then 1
  else (shiftedInternalEnergyDensity mix yBar - ε) /
    (shiftedInternalEnergyDensity mix yBar - uMin)

theorem shiftedEnergyLimiterParam_def (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (ε : ℝ) :
    shiftedEnergyLimiterParam mix hD yBar y ε =
      if ε ≤ D.inf' hD (fun x ↦ shiftedInternalEnergyDensity mix (y x)) then 1
      else (shiftedInternalEnergyDensity mix yBar - ε) /
        (shiftedInternalEnergyDensity mix yBar -
          D.inf' hD (fun x ↦ shiftedInternalEnergyDensity mix (y x))) := by rfl

/-- Stage 3 shifted-internal-energy limiter $y^{(3)}$ using `linearScalingPath`
(Section 5.2.1, line 1434). -/
def shiftedEnergyLimiter (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (ε : ℝ) :
    X → State d n_s :=
  linearScalingPath yBar y (shiftedEnergyLimiterParam mix hD yBar y ε)

theorem shiftedEnergyLimiterParam_mem_Icc (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {yBar : State d n_s} {y : X → State d n_s} {ε : ℝ}
    (huBar : ε ≤ shiftedInternalEnergyDensity mix yBar) :
    shiftedEnergyLimiterParam mix hD yBar y ε ∈ Icc (0 : ℝ) 1 :=
  scalingParam_nonneg_mem_Icc huBar

theorem shiftedInternalEnergyDensity_shiftedEnergyLimiter_ge (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {yBar : State d n_s} {y : X → State d n_s} {ε : ℝ}
    (hρBar : 0 < density mix yBar) (huBar : ε ≤ shiftedInternalEnergyDensity mix yBar)
    {x : X} (hx : x ∈ D) (hρx : 0 < density mix (y x)) :
    ε ≤ shiftedInternalEnergyDensity mix (shiftedEnergyLimiter mix hD yBar y ε x) := by
  set θ := shiftedEnergyLimiterParam mix hD yBar y ε
  have hθ := shiftedEnergyLimiterParam_mem_Icc mix hD (y := y) huBar
  have hconc := (concaveOn_shiftedInternalEnergyDensity mix).2 hρBar hρx
    (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
  have haff := affine_lower_of_le_scalingParam_nonneg huBar
    (Finset.inf'_le (fun z ↦ shiftedInternalEnergyDensity mix (y z)) hx) hθ.1 le_rfl
  rw [shiftedEnergyLimiter, linearScalingPath_eq_convex_comb]
  simp only [smul_eq_mul] at hconc
  exact haff.trans hconc

theorem isAdmissibleState_shiftedEnergyLimiter (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {yBar : State d n_s} {y : X → State d n_s} {ε : ℝ}
    (hε : 0 < ε) (hCBar : ∀ i, 0 ≤ stateConc yBar i) (hρBar : 0 < density mix yBar)
    (huBar : ε ≤ shiftedInternalEnergyDensity mix yBar)
    {x : X} (hx : x ∈ D) (hCx : ∀ i, 0 ≤ stateConc (y x) i) (hρx : 0 < density mix (y x)) :
    IsAdmissibleState mix (shiftedEnergyLimiter mix hD yBar y ε x) := by
  set θ := shiftedEnergyLimiterParam mix hD yBar y ε
  have hθ := shiftedEnergyLimiterParam_mem_Icc mix hD (y := y) huBar
  refine (isAdmissibleState_iff mix _).mpr ⟨fun i ↦ ?_, ?_, ?_⟩
  · rw [shiftedEnergyLimiter, linearScalingPath_eq_convex_comb, stateConc_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (hCBar i)) (mul_nonneg hθ.1 (hCx i))
  · rw [shiftedEnergyLimiter, linearScalingPath_eq_convex_comb]
    exact convex_density_pos mix hρBar hρx (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
  · exact hε.trans_le
      (shiftedInternalEnergyDensity_shiftedEnergyLimiter_ge mix hD hρBar huBar hx hρx)

theorem average_shiftedEnergyLimiter (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {w : X → ℝ} {y : X → State d n_s} {yBar : State d n_s}
    (ε : ℝ) (hw : ∑ x ∈ D, w x = 1) (havg : ∑ x ∈ D, w x • y x = yBar) :
    ∑ x ∈ D, w x • shiftedEnergyLimiter mix hD yBar y ε x = yBar :=
  weightedAverage_linearScalingPath hw havg _

/-! #### Stage 4: Entropy constraint limiter and full 4-stage pipeline -/

/-- Stage 4 entropy limiter parameter $\theta^{(4)}$ (Section 5.2.1, line 1452). -/
def entropyLimiterParam (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (s_b : ℝ) : ℝ :=
  let χMin := D.inf' hD (fun x ↦ entropyConstraint mix s_b (y x))
  if 0 ≤ χMin then 1
  else entropyConstraint mix s_b yBar / (entropyConstraint mix s_b yBar - χMin)

theorem entropyLimiterParam_def (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (s_b : ℝ) :
    entropyLimiterParam mix hD yBar y s_b =
      if 0 ≤ D.inf' hD (fun x ↦ entropyConstraint mix s_b (y x)) then 1
      else entropyConstraint mix s_b yBar /
        (entropyConstraint mix s_b yBar -
          D.inf' hD (fun x ↦ entropyConstraint mix s_b (y x))) := by rfl

/-- Stage 4 entropy limiter $y^{(4)}$ using `linearScalingPath` (Section 5.2.1, line 1448). -/
def entropyLimiter (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (s_b : ℝ) :
    X → State d n_s :=
  linearScalingPath yBar y (entropyLimiterParam mix hD yBar y s_b)

theorem entropyLimiterParam_mem_Icc (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {yBar : State d n_s} {y : X → State d n_s} {s_b : ℝ}
    (hχBar : 0 ≤ entropyConstraint mix s_b yBar) :
    entropyLimiterParam mix hD yBar y s_b ∈ Icc (0 : ℝ) 1 := by
  simpa only [entropyLimiterParam_def, sub_zero] using scalingParam_nonneg_mem_Icc
    (m := D.inf' hD (fun x ↦ entropyConstraint mix s_b (y x))) hχBar

theorem entropyLimiter_mem_entropyBoundedSet (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {yBar : State d n_s} {y : X → State d n_s} {s_b : ℝ}
    (hyBar : yBar ∈ EntropyBoundedSet mix s_b)
    {x : X} (hx : x ∈ D) (hyx : IsAdmissibleState mix (y x)) :
    entropyLimiter mix hD yBar y s_b x ∈ EntropyBoundedSet mix s_b := by
  set θ := entropyLimiterParam mix hD yBar y s_b
  have hθ := entropyLimiterParam_mem_Icc mix hD (y := y) hyBar.2
  refine ⟨?_, ?_⟩
  · exact linearScalingPath_mem (convex_isAdmissibleState mix) hyBar.1 hyx hθ
  · have hconc := (concaveOn_entropyConstraint mix s_b).2 hyBar.1 hyx
      (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
    have haff : 0 ≤ (1 - θ) * entropyConstraint mix s_b yBar +
        θ * entropyConstraint mix s_b (y x) := by
      refine affine_lower_of_le_scalingParam_nonneg hyBar.2
        (Finset.inf'_le (fun z ↦ entropyConstraint mix s_b (y z)) hx) hθ.1 ?_
      simpa only [θ, entropyLimiterParam_def, sub_zero] using le_rfl
    rw [entropyLimiter, linearScalingPath_eq_convex_comb]
    simp only [smul_eq_mul] at hconc
    exact haff.trans hconc

theorem average_entropyLimiter (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {w : X → ℝ} {y : X → State d n_s} {yBar : State d n_s}
    (s_b : ℝ) (hw : ∑ x ∈ D, w x = 1) (havg : ∑ x ∈ D, w x • y x = yBar) :
    ∑ x ∈ D, w x • entropyLimiter mix hD yBar y s_b x = yBar :=
  weightedAverage_linearScalingPath hw havg _

/-- Full 4-stage positivity-preserving and entropy-bounded limiter
$y \mapsto y^{(1)} \mapsto y^{(2)} \mapsto y^{(3)} \mapsto y^{(4)}$ (Section 5.2.1). -/
def ebdgLimiter (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) (yBar : State d n_s) (y : X → State d n_s) (ε s_b : ℝ) :
    X → State d n_s :=
  let y1 := densityLimiter mix hD yBar y ε
  let y2 := concLimiter hD yBar y1
  let y3 := shiftedEnergyLimiter mix hD yBar y2 ε
  entropyLimiter mix hD yBar y3 s_b

/-- The 4-stage limiter maps every point in `D` into $\mathcal{G}_{s_b}$ (and thus enforces
$s(y^{(4)}(x)) \ge s_b$). -/
theorem ebdgLimiter_mem_entropyBoundedSet (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {yBar : State d n_s} {y : X → State d n_s} {ε s_b : ℝ}
    (hε : 0 < ε) (hρBar : ε ≤ density mix yBar)
    (huBar : ε ≤ shiftedInternalEnergyDensity mix yBar)
    (hyBar : yBar ∈ EntropyBoundedSet mix s_b) {x : X} (hx : x ∈ D) :
    ebdgLimiter mix hD yBar y ε s_b x ∈ EntropyBoundedSet mix s_b := by
  have hCBar : ∀ i, 0 ≤ stateConc yBar i := ((isAdmissibleState_iff mix yBar).mp hyBar.1).1
  have hρ1 : ε ≤ density mix (densityLimiter mix hD yBar y ε x) :=
    density_densityLimiter_ge mix hD hρBar hx
  have hC2 : ∀ i, 0 ≤ stateConc (concLimiter hD yBar (densityLimiter mix hD yBar y ε) x) i :=
    stateConc_concLimiter_nonneg hD hCBar hx
  have hρ2 : 0 < density mix (concLimiter hD yBar (densityLimiter mix hD yBar y ε) x) :=
    hε.trans_le (density_concLimiter_ge mix hD hCBar hρBar hρ1)
  have hadm3 := isAdmissibleState_shiftedEnergyLimiter mix hD hε hCBar (hε.trans_le hρBar)
    huBar hx hC2 hρ2
  exact entropyLimiter_mem_entropyBoundedSet mix hD hyBar hx hadm3

/-- Conservation of the element average across all four limiting stages. -/
theorem average_ebdgLimiter (mix : ThermallyPerfectMixture n_s)
    {D : Finset X} (hD : D.Nonempty) {w : X → ℝ} {y : X → State d n_s} {yBar : State d n_s}
    (ε s_b : ℝ) (hw : ∑ x ∈ D, w x = 1) (havg : ∑ x ∈ D, w x • y x = yBar) :
    ∑ x ∈ D, w x • ebdgLimiter mix hD yBar y ε s_b x = yBar := by
  have h1 := average_densityLimiter mix hD ε hw havg
  have h2 := average_concLimiter hD hw h1
  have h3 := average_shiftedEnergyLimiter mix hD ε hw h2
  exact average_entropyLimiter mix hD s_b hw h3

end LimitingProcedure

/-! ### 5. Modified Flux Interpolation -/

section ModifiedFluxInterpolation

variable {n_s : ℕ}

/-- Element-average update under modified flux interpolation (Section 5.2.2, Eq. (1479)). -/
def modifiedFluxAverageUpdate (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s)
    (dt h : ℝ) (yBar yTildeL yTildeR yTildeLMinus yTildeRMinus : State 1 n_s) : State 1 n_s :=
  yBar - (dt / h) • (FNum yTildeL yTildeLMinus (-1) + FNum yTildeR yTildeRMinus 1)

theorem modifiedFluxAverageUpdate_def (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s)
    (dt h : ℝ) (yBar yTildeL yTildeR yTildeLMinus yTildeRMinus : State 1 n_s) :
    modifiedFluxAverageUpdate FNum dt h yBar yTildeL yTildeR yTildeLMinus yTildeRMinus =
      yBar - (dt / h) • (FNum yTildeL yTildeLMinus (-1) + FNum yTildeR yTildeRMinus 1) := by rfl

/-- Modified average-update decomposition (Section 5.2.2, Eq. (1486)). -/
theorem modifiedFluxAverageUpdate_eq_decomp {ι : Type*} [Fintype ι]
    {FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s}
    {dt h θL θR : ℝ} {θ : ι → ℝ} {y : ι → State 1 n_s}
    {yBar yL yR yTildeL yTildeR yTildeLMinus yTildeRMinus : State 1 n_s}
    (hcons : IsConservativeNumericalFlux FNum)
    (hyBar : yBar = (∑ q : ι, θ q • y q) + θL • yL + θR • yR)
    (hθL : θL ≠ 0) (hθR : θR ≠ 0) :
    modifiedFluxAverageUpdate FNum dt h yBar yTildeL yTildeR yTildeLMinus yTildeRMinus =
      (∑ q : ι, θ q • y q) +
        θL • (yL - (dt / (θL * h)) •
          (FNum yTildeL yTildeLMinus (-1) + FNum yTildeL yTildeR 1)) +
        θR • (yR - (dt / (θR * h)) •
          (FNum yTildeR yTildeL (-1) + FNum yTildeR yTildeRMinus 1)) := by
  have h1 : θL * (dt / (θL * h)) = dt / h := by field_simp [hθL]
  have h2 : θR * (dt / (θR * h)) = dt / h := by field_simp [hθR]
  have hcancel : FNum yTildeL yTildeR 1 + FNum yTildeR yTildeL (-1) = 0 := by
    rw [hcons yTildeL yTildeR, neg_add_cancel]
  rw [modifiedFluxAverageUpdate_def, hyBar]
  simp only [smul_sub, smul_smul, h1, h2]
  ext idx
  have hcancel_i : FNum yTildeL yTildeR 1 idx + FNum yTildeR yTildeL (-1) idx = 0 :=
    congrFun hcancel idx
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (dt / h) * hcancel_i

/-- When the nodal set includes the endpoints so that $\widetilde{y}_\kappa = y_\kappa$ at
$x_L, x_R$, the modified flux average update recovers `dgAverageUpdate` identically
(Section 5.2.2, lines 1502–1506). -/
theorem modifiedFluxAverageUpdate_eq_dgAverageUpdate
    (FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s) (dt h : ℝ)
    {yBar yL yR yLMinus yRMinus yTildeL yTildeR yTildeLMinus yTildeRMinus : State 1 n_s}
    (hL : yTildeL = yL) (hR : yTildeR = yR)
    (hLM : yTildeLMinus = yLMinus) (hRM : yTildeRMinus = yRMinus) :
    modifiedFluxAverageUpdate FNum dt h yBar yTildeL yTildeR yTildeLMinus yTildeRMinus =
      dgAverageUpdate FNum dt h yBar yL yR yLMinus yRMinus := by
  subst hL hR hLM hRM
  rfl

/-- Theorem 1 carries over verbatim to modified flux interpolation when the nodal set includes the
element endpoints (Section 5.2.2, lines 1506–1510). -/
theorem modifiedFlux_ebdg_cfl_invariance {ι : Type*} [Fintype ι] {S K : Set (State 1 n_s)}
    {FNum : State 1 n_s → State 1 n_s → ℝ → State 1 n_s}
    {lam dt h θL θR : ℝ} {θ : ι → ℝ} {y : ι → State 1 n_s}
    {yBar yL yR yLMinus yRMinus yTildeL yTildeR yTildeLMinus yTildeRMinus : State 1 n_s}
    (hS : Convex ℝ S)
    (hyBar : yBar = (∑ q : ι, θ q • y q) + θL • yL + θR • yR)
    (hθq : ∀ q : ι, 0 ≤ θ q) (hθL : 0 < θL) (hθR : 0 < θR)
    (hsum : (∑ q : ι, θ q) + θL + θR = 1)
    (hy : ∀ q : ι, y q ∈ S) (hyL : yL ∈ S) (hyR : yR ∈ S)
    (hyLMinus : yLMinus ∈ S) (hyRMinus : yRMinus ∈ S)
    (hyLK : yL ∈ K) (hyRK : yR ∈ K) (hyLMinusK : yLMinus ∈ K) (hyRMinusK : yRMinus ∈ K)
    (hL : yTildeL = yL) (hR : yTildeR = yR)
    (hLM : yTildeLMinus = yLMinus) (hRM : yTildeRMinus = yRMinus)
    (hcons : IsConservativeNumericalFlux FNum)
    (hirp : IsInvariantRegionPreservingOn S K FNum lam)
    (hdt : 0 < dt) (hh : 0 < h)
    (hcfl : dt * lam / h ≤ (1 / 2 : ℝ) * min θL θR) :
    modifiedFluxAverageUpdate FNum dt h yBar yTildeL yTildeR yTildeLMinus yTildeRMinus ∈ S := by
  rw [modifiedFluxAverageUpdate_eq_dgAverageUpdate FNum dt h hL hR hLM hRM]
  exact ebdg_cfl_invariance hS hyBar hθq hθL hθR hsum hy hyL hyR hyLMinus hyRMinus
    hyLK hyRK hyLMinusK hyRMinusK hcons hirp hdt hh hcfl

end ModifiedFluxInterpolation

/-! ### 6. Local Entropy Bounds and Exact $p = 1$ Linear-Element Minimum -/

section EntropyBoundsAndP1

variable {n_s : ℕ}

/-- The EBDG CFL condition (Eq. `eq:CFL-condition`) implies the local-entropy-bound CFL condition
$\Delta t v_{\max} / h \le 1$ (Eq. `eq:CFL-condition-local-entropy-bound` and Eq. (1674)). -/
theorem cfl_implies_local_entropy_bound_cfl {dt h lam vMax θL θR : ℝ}
    (hdt : 0 < dt) (hh : 0 < h) (hvlam : vMax ≤ lam)
    (hθL : 0 < θL) (hθR : 0 < θR) (hθsum : θL + θR ≤ 1)
    (hcfl : dt * lam / h ≤ (1 / 2 : ℝ) * min θL θR) :
    dt * vMax / h ≤ 1 := by
  have hmin : min θL θR ≤ 1 := (min_le_left θL θR).trans (by linarith)
  have hdtv : dt * vMax / h ≤ dt * lam / h :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvlam hdt.le) hh.le
  linarith

/-- Local entropy bound hierarchy (Section 5.2.3, Eq. (1718) and line 1724):
for relaxation parameter $\mathsf{c} \in (0, 1]$ with nonnegative neighborhood minimum (or
$\mathsf{c} = 1$), $s_{b,\kappa}^{j+1} \le \min_{\mathcal{D}_\kappa \cup \mathcal{D}_{\kappa_L}
\cup \mathcal{D}_{\kappa_R}} s \le \min_{\mathcal{D}_\kappa \cup \partial\mathcal{D}_\kappa^-} s
\le s(\overline{y}_\kappa^{j+1})$. -/
theorem localEntropyBound_hierarchy {X : Type*} [DecidableEq X]
    (mix : ThermallyPerfectMixture n_s)
    {Dκ DL DR : Finset X} (hDκ : Dκ.Nonempty)
    {xL xR : X} (hxL : xL ∈ DL) (hxR : xR ∈ DR)
    (y : X → State 1 n_s) {yBarNext : State 1 n_s} {c : ℝ}
    (hAvg : (Dκ ∪ {xL, xR}).inf' (hDκ.mono Finset.subset_union_left)
      (fun x ↦ specificEntropy mix (y x)) ≤ specificEntropy mix yBarNext)
    (hrelax :
      (c ∈ Ioc (0 : ℝ) 1 ∧
        0 ≤ (Dκ ∪ DL ∪ DR).inf'
          (hDκ.mono (Finset.subset_union_left.trans Finset.subset_union_left))
          (fun x ↦ specificEntropy mix (y x))) ∨
      c = 1) :
    let hSt : (Dκ ∪ {xL, xR}).Nonempty := hDκ.mono Finset.subset_union_left
    let hNb : (Dκ ∪ DL ∪ DR).Nonempty :=
      hDκ.mono (Finset.subset_union_left.trans Finset.subset_union_left)
    let sStencil := (Dκ ∪ {xL, xR}).inf' hSt (fun x ↦ specificEntropy mix (y x))
    let sNeigh := (Dκ ∪ DL ∪ DR).inf' hNb (fun x ↦ specificEntropy mix (y x))
    c * sNeigh ≤ sNeigh ∧ sNeigh ≤ sStencil ∧ sStencil ≤ specificEntropy mix yBarNext := by
  intro hSt hNb sStencil sNeigh
  have hsub : Dκ ∪ {xL, xR} ⊆ Dκ ∪ DL ∪ DR := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with hx | rfl | rfl
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hxL)
    · exact Or.inr hxR
  have h1 : c * sNeigh ≤ sNeigh := by
    rcases hrelax with ⟨⟨_, hc1⟩, hnn⟩ | rfl
    · nlinarith
    · simp
  have h2 : sNeigh ≤ sStencil :=
    (Finset.le_inf'_iff hSt _).mpr fun x hx ↦
      Finset.inf'_le (fun z ↦ specificEntropy mix (y z)) (hsub hx)
  exact ⟨h1, h2, hAvg⟩

/-- Left linear ($p = 1$) Lagrange basis function $\phi_1(x) = (x_R - x) / (x_R - x_L)$
(Section 5.2.3, Eq. (1739)). -/
def p1BasisLeft (xL xR x : ℝ) : ℝ :=
  (xR - x) / (xR - xL)

/-- Right linear ($p = 1$) Lagrange basis function $\phi_2(x) = (x - x_L) / (x_R - x_L)$
(Section 5.2.3, Eq. (1739)). -/
def p1BasisRight (xL xR x : ℝ) : ℝ :=
  (x - xL) / (xR - xL)

theorem p1BasisLeft_add_right {xL xR : ℝ} (h : xL < xR) (x : ℝ) :
    p1BasisLeft xL xR x + p1BasisRight xL xR x = 1 := by
  unfold p1BasisLeft p1BasisRight
  rw [← add_div, show xR - x + (x - xL) = xR - xL by ring, div_self (sub_pos.mpr h).ne']

/-- Exact $p = 1$ minimum entropy principle on a linear element $\kappa = [x_L, x_R]$
(Section 5.2.3, Eqs. (1739)–(1744)): the specific entropy of the linear interpolant
$y_\kappa(x) = \phi_1(x) y_L + \phi_2(x) y_R$ achieves its minimum at the endpoints. -/
theorem p1_linear_element_min_specificEntropy {d : ℕ} (mix : ThermallyPerfectMixture n_s)
    {xL xR x : ℝ} (hxLR : xL < xR) (hx : x ∈ Icc xL xR)
    {yL yR : State d n_s} (hyL : IsAdmissibleState mix yL) (hyR : IsAdmissibleState mix yR) :
    min (specificEntropy mix yL) (specificEntropy mix yR) ≤
      specificEntropy mix (p1BasisLeft xL xR x • yL + p1BasisRight xL xR x • yR) := by
  set σ := min (specificEntropy mix yL) (specificEntropy mix yR)
  have hden : 0 < xR - xL := sub_pos.mpr hxLR
  have hcomb := convex_entropyBoundedSet mix σ
    ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ yL).mpr ⟨hyL, min_le_left _ _⟩)
    ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ yR).mpr ⟨hyR, min_le_right _ _⟩)
    (div_nonneg (sub_nonneg.mpr hx.2) hden.le) (div_nonneg (sub_nonneg.mpr hx.1) hden.le)
    (p1BasisLeft_add_right hxLR x)
  exact ((mem_entropyBoundedSet_iff_specificEntropy_ge mix σ _).mp hcomb).2

end EntropyBoundsAndP1

/-! ### 7. Artificial Viscosity Average Preservation -/

section ArtificialViscosity

variable {n_s : ℕ}

/-- Artificial viscosity flux $\mathcal{F}^{\mathrm{AV}}(y, \nabla y) = \nu_{\mathrm{AV}} \nabla y$
(Section 5.2.4, line 1761). -/
def artificialViscosityFlux (ν : ℝ) (gradY : State 1 n_s) : State 1 n_s :=
  ν • gradY

theorem artificialViscosityFlux_def (ν : ℝ) (gradY : State 1 n_s) :
    artificialViscosityFlux ν gradY = ν • gradY := by rfl

/-- Residual-based artificial viscosity coefficient
$\nu_{\mathrm{AV}} = (C_{\mathrm{AV}} + S_{\mathrm{AV}})
\left(\frac{h^2}{p + 1} \left|\frac{\partial T}{\partial y} \cdot \frac{\mathcal{R}}{T}\right|
\right)$ (Section 5.2.4, line 1766). -/
def artificialViscosityCoeff (C_AV S_AV h : ℝ) (p : ℕ)
    (dTdy res : State 1 n_s) (T : ℝ) : ℝ :=
  (C_AV + S_AV) * (h ^ 2 / ((p : ℝ) + 1) * |dTdy ⬝ᵥ ((1 / T) • res)|)

theorem artificialViscosityCoeff_def (C_AV S_AV h : ℝ) (p : ℕ)
    (dTdy res : State 1 n_s) (T : ℝ) :
    artificialViscosityCoeff C_AV S_AV h p dTdy res T =
      (C_AV + S_AV) * (h ^ 2 / ((p : ℝ) + 1) * |dTdy ⬝ᵥ ((1 / T) • res)|) := by rfl

/-- Nonnegativity of the artificial viscosity coefficient when $C_{\mathrm{AV}} + S_{\mathrm{AV}}
\ge 0$. -/
theorem artificialViscosityCoeff_nonneg {C_AV S_AV h : ℝ} (p : ℕ)
    (dTdy res : State 1 n_s) (T : ℝ) (hCS : 0 ≤ C_AV + S_AV) :
    0 ≤ artificialViscosityCoeff C_AV S_AV h p dTdy res T := by
  rw [artificialViscosityCoeff_def]
  exact mul_nonneg hCS (mul_nonneg (div_nonneg (sq_nonneg h) (by positivity)) (abs_nonneg _))

/-- Vanishing of the artificial-viscosity dissipation term for piecewise-constant test functions
$\mathfrak{v} \in V_h^0$ (Section 5.2.4, Eq. `eq:artificial-viscosity-integral` and lines
1774–1778), leaving the element-average update equation and Theorem 1 unchanged. -/
theorem artificialViscosityPairing_const_test_eq_zero (xL xR : ℝ)
    (ν : ℝ → ℝ) (gradY : ℝ → State 1 n_s) (c : State 1 n_s) :
    (∫ x in xL..xR,
      artificialViscosityFlux (ν x) (gradY x) ⬝ᵥ deriv (fun _ : ℝ ↦ c) x) = 0 := by
  have hzero : (fun x : ℝ ↦
      artificialViscosityFlux (ν x) (gradY x) ⬝ᵥ deriv (fun _ : ℝ ↦ c) x) = fun _ ↦ (0 : ℝ) := by
    ext x; simp [deriv_const]
  rw [hzero, intervalIntegral.integral_zero]

end ArtificialViscosity

end Papers.arxiv_2211_16254

end
