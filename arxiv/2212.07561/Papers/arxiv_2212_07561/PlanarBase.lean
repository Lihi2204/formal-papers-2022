/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fábio Natali, Giovana Alves, "Monotonicity
   of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$", arXiv:2212.07561,
   https://arxiv.org/abs/2212.07561, DOI: https://doi.org/10.1007/s00605-024-01969-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarHamiltonian.Classification
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Planar ODE and Positive Periodic Orbits for $-\varphi'' + \varphi - \varphi^k = 0$

Formalization of the nonlinear ODE, energy first integral, planar Hamiltonian system, homoclinic
separatrix, and positive periodic orbit family in Sections 1–2 of Giovana Alves and Fábio Natali,
*Monotonicity of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$*
(`arXiv:2212.07561`), built in Lean under standard Lean axioms directly on top of
`PaperLib.Analysis.PlanarHamiltonian`.

## Main declarations

* **Nonlinear ODE, energy first integral, and planar system** (Section 1, line 138; Eq. (1.1);
  Section 2, line 202; Eq. (2.1); Eq. (2.2)): `IsPowerWaveSol`,
  `powerWaveEnergy`, `powerWaveMinEnergy`, `IsPowerPlanarOrbit`, bridges to
  `ODE.IsAngularODESol (-1) (-1) k` (for arbitrary `1 < k` on positive functions, and for odd
  integers `k : ℕ`, `1 < k` unconditionally on all real-valued functions), first-integral
  conservation, equilibrium characterizations, and translation/reflection symmetries.
* **Positive homoclinic separatrix** (`1 < k`, Section 2, line 219 & `fig1.jpeg`):
  `homoclinicWave`, `contDiff_homoclinicWave`, `homoclinicWave_pos`, `homoclinicWave_zero_eq`,
  `isPowerWaveSol_homoclinicWave`, `powerWaveEnergy_homoclinicWave`,
  `tendsto_iteratedDeriv_homoclinicWave`.
* **Positive periodic family** (`1 < k`, `B ∈ Ioo (powerWaveMinEnergy k) 0`, Section 1, line 149;
  Section 2, line 239): `posOrbitParamS`, `posLowerTurning`, `posUpperTurning`,
  `posPeriodMap`, `posPeriodicProfile`, quadrature period formula, two-zero derivative
  count on `[0, L)` and shift invariance (`ncard_deriv_eq_zero_shift`), complete classification
  up to shift (`posPeriodic_classification`), endpoint limits, exact image, and Erratum 1
  counterexamples (`erratum1_posPeriodMap_limit_five_ne_two_pi`,
  `erratum1_exists_pos_periodic_sol_period_lt_two_pi`).

## Source correspondence

* `monot-per-map3-ip.tex`, Sections 1–2 (lines 135–249):
  Section 1 ODE (line 138), Eq. (1.1), Section 1 quadrature formula (line 149), Section 2 ODE
  (line 202), Eq. (2.1), Eq. (2.2), Section 2 quadrature formula (line 239), homoclinic separatrix
  (line 219), and Section 2 positive-orbit asymptotic limits (line 247).
-/

public section

namespace Papers.arxiv_2212_07561

open _root_.ODE Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Nonlinear ODE, Energy First Integral, and Planar System -/

/-- Classical `C²` solution predicate for `-φ'' + φ - φ ^ k = 0` on `ℝ` (Section 1, line 138;
Section 2, line 202). -/
def IsPowerWaveSol (k : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ ∀ x : ℝ, -iteratedDeriv 2 φ x + φ x - φ x ^ k = 0

/-- Explicit defining formula for `Papers.«arxiv-2212.07561».IsPowerWaveSol`. -/
theorem isPowerWaveSol_def (k : ℝ) :
    IsPowerWaveSol k =
      fun φ ↦ ContDiff ℝ 2 φ ∧ ∀ x : ℝ, -iteratedDeriv 2 φ x + φ x - φ x ^ k = 0 := by
  unfold IsPowerWaveSol; rfl

@[simp, grind =]
theorem isPowerWaveSol_iff (k : ℝ) (φ : ℝ → ℝ) :
    IsPowerWaveSol k φ ↔ ContDiff ℝ 2 φ ∧ ∀ x : ℝ, -iteratedDeriv 2 φ x + φ x - φ x ^ k = 0 := by
  unfold IsPowerWaveSol; rfl

theorem IsPowerWaveSol.contDiff {k : ℝ} {φ : ℝ → ℝ} (h : IsPowerWaveSol k φ) :
    ContDiff ℝ 2 φ := h.1

theorem IsPowerWaveSol.ode {k : ℝ} {φ : ℝ → ℝ} (h : IsPowerWaveSol k φ) (x : ℝ) :
    -iteratedDeriv 2 φ x + φ x - φ x ^ k = 0 := h.2 x

/-- Energy first integral `ℰ(φ, ξ) = ξ² / 2 - φ² / 2 + φ ^ (k + 1) / (k + 1)`
(Eq. (1.1), Eq. (2.1)). -/
noncomputable def powerWaveEnergy (k φ ξ : ℝ) : ℝ :=
  ξ ^ 2 / 2 - φ ^ 2 / 2 + φ ^ (k + 1) / (k + 1)

/-- Explicit defining formula for `Papers.«arxiv-2212.07561».powerWaveEnergy`. -/
theorem powerWaveEnergy_def (k : ℝ) :
    powerWaveEnergy k = fun φ ξ ↦ ξ ^ 2 / 2 - φ ^ 2 / 2 + φ ^ (k + 1) / (k + 1) := by
  unfold powerWaveEnergy; rfl

@[simp, grind =]
theorem powerWaveEnergy_apply (k φ ξ : ℝ) :
    powerWaveEnergy k φ ξ = ξ ^ 2 / 2 - φ ^ 2 / 2 + φ ^ (k + 1) / (k + 1) := by
  unfold powerWaveEnergy; rfl

/-- Minimum potential energy `(1 - k) / (2 * (k + 1))` attained at the center `(1, 0)`. -/
noncomputable def powerWaveMinEnergy (k : ℝ) : ℝ := (1 - k) / (2 * (k + 1))

/-- Explicit defining formula for `Papers.«arxiv-2212.07561».powerWaveMinEnergy`. -/
theorem powerWaveMinEnergy_def :
    powerWaveMinEnergy = fun k ↦ (1 - k) / (2 * (k + 1)) := by
  unfold powerWaveMinEnergy; rfl

@[simp, grind =]
theorem powerWaveMinEnergy_apply (k : ℝ) : powerWaveMinEnergy k = (1 - k) / (2 * (k + 1)) := by
  unfold powerWaveMinEnergy; rfl

/-- When `1 < k`, the center energy `powerWaveMinEnergy k` is strictly negative. -/
theorem powerWaveMinEnergy_neg {k : ℝ} (hk : 1 < k) : powerWaveMinEnergy k < 0 := by
  rw [powerWaveMinEnergy_apply]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- First-order planar Hamiltonian system `φ' = ξ`, `ξ' = φ - φ ^ k` (Eq. (2.2)). -/
def IsPowerPlanarOrbit (k : ℝ) (φ ξ : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, HasDerivAt φ (ξ x) x) ∧ (∀ x : ℝ, HasDerivAt ξ (φ x - φ x ^ k) x)

/-- Explicit defining formula for `Papers.«arxiv-2212.07561».IsPowerPlanarOrbit`. -/
theorem isPowerPlanarOrbit_def (k : ℝ) :
    IsPowerPlanarOrbit k =
      fun φ ξ ↦ (∀ x : ℝ, HasDerivAt φ (ξ x) x) ∧ (∀ x : ℝ, HasDerivAt ξ (φ x - φ x ^ k) x) := by
  unfold IsPowerPlanarOrbit; rfl

@[simp, grind =]
theorem isPowerPlanarOrbit_iff (k : ℝ) (φ ξ : ℝ → ℝ) :
    IsPowerPlanarOrbit k φ ξ ↔
      (∀ x : ℝ, HasDerivAt φ (ξ x) x) ∧ (∀ x : ℝ, HasDerivAt ξ (φ x - φ x ^ k) x) := by
  unfold IsPowerPlanarOrbit; rfl

private lemma iteratedDeriv_two_eq_deriv_deriv (φ : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 φ x = deriv (deriv φ) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma odd_rpow_natCast {k : ℕ} (hk : Odd k) (x : ℝ) :
    x ^ (k : ℝ) = x ^ k ∧ x ^ (k : ℝ) = signedPow (k : ℝ) x := by
  rw [Real.rpow_natCast]; refine ⟨rfl, ?_⟩
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [signedPow_of_neg hneg, Real.rpow_natCast, hk.neg_pow]; ring
  · rw [signedPow_zero]; exact zero_pow hk.pos.ne'
  · rw [signedPow_of_pos hpos, Real.rpow_natCast]

private lemma odd_rpow_add_one {k : ℕ} (hk : Odd k) (x : ℝ) :
    x ^ ((k : ℝ) + 1) = x ^ (k + 1) ∧ x ^ ((k : ℝ) + 1) = |x| ^ ((k : ℝ) + 1) := by
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact ⟨rfl, by rw [Real.rpow_natCast, hk.add_one.pow_abs]⟩

private lemma isPowerWaveSol_iff_isAngularODESol_of_force {k : ℝ} {φ : ℝ → ℝ} (hk : 0 < k)
    (hforce : ∀ x, planarForceQ (-1) (-1) k (φ x) = φ x - φ x ^ k) :
    IsPowerWaveSol k φ ↔ IsAngularODESol (-1) (-1) k φ := by
  constructor
  · rintro ⟨hC2, heq⟩ x
    have hdiff1 : Differentiable ℝ φ := hC2.differentiable (by norm_num)
    have h1 : ContDiff ℝ 1 (deriv φ) := by
      simpa using ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).mp
        (by simpa [show (1 + 1 : ℕ) = 2 from rfl] using hC2)).2
    have hdiff2 : Differentiable ℝ (deriv φ) := h1.differentiable (by norm_num)
    refine ⟨(hdiff1 x).hasDerivAt, ?_⟩
    have hdd : deriv (deriv φ) x = planarForceQ (-1) (-1) k (φ x) := by
      have hx := heq x; rw [iteratedDeriv_two_eq_deriv_deriv] at hx; linarith [hforce x]
    rw [← hdd]; exact (hdiff2 x).hasDerivAt
  · intro hsol
    refine ⟨hsol.contDiff_two hk, fun x ↦ ?_⟩
    rw [iteratedDeriv_two_eq_deriv_deriv, hsol.deriv_deriv x, hforce x]; ring

private lemma isPowerWaveSol_iff_isPowerPlanarOrbit_of_force {k : ℝ} {φ : ℝ → ℝ} (hk : 0 < k)
    (hforce : ∀ x, planarForceQ (-1) (-1) k (φ x) = φ x - φ x ^ k) :
    IsPowerWaveSol k φ ↔ IsPowerPlanarOrbit k φ (deriv φ) := by
  rw [isPowerWaveSol_iff_isAngularODESol_of_force hk hforce,
    isAngularODESol_iff_isPlanarSystemSol, isPlanarSystemSol_iff, isPowerPlanarOrbit_iff]
  exact ⟨fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ by rw [← hforce x]; exact (h x).2⟩,
    fun h x ↦ ⟨h.1 x, by rw [hforce x]; exact h.2 x⟩⟩

/-- Bridge between `IsPowerWaveSol k φ` and `IsAngularODESol (-1) (-1) k φ` for positive
solutions (`1 < k`). -/
theorem isPowerWaveSol_iff_isAngularODESol_of_pos {k : ℝ} {φ : ℝ → ℝ} (hk : 1 < k)
    (hpos : ∀ x : ℝ, 0 < φ x) :
    IsPowerWaveSol k φ ↔ IsAngularODESol (-1) (-1) k φ :=
  isPowerWaveSol_iff_isAngularODESol_of_force (zero_lt_one.trans hk) fun x ↦ by
    rw [planarForceQ_of_pos (hpos x)]; ring

/-- Bridge between `IsPowerWaveSol k φ` and the planar system `IsPowerPlanarOrbit k φ (deriv φ)`
for positive solutions (`1 < k`). -/
theorem isPowerWaveSol_iff_isPowerPlanarOrbit_of_pos {k : ℝ} {φ : ℝ → ℝ} (hk : 1 < k)
    (hpos : ∀ x : ℝ, 0 < φ x) :
    IsPowerWaveSol k φ ↔ IsPowerPlanarOrbit k φ (deriv φ) :=
  isPowerWaveSol_iff_isPowerPlanarOrbit_of_force (zero_lt_one.trans hk) fun x ↦ by
    rw [planarForceQ_of_pos (hpos x)]; ring

/-- Exact energy relation `2 * powerWaveEnergy k φ ξ = planarEnergyE (-1) (-1) k φ ξ` when
`0 ≤ φ` and `k ≠ -1`. -/
theorem two_mul_powerWaveEnergy_eq_planarEnergyE_of_nonneg {k φ ξ : ℝ} (hk : k ≠ -1)
    (hφ : 0 ≤ φ) :
    2 * powerWaveEnergy k φ ξ = planarEnergyE (-1) (-1) k φ ξ := by
  have hk1 : k + 1 ≠ 0 := fun h ↦ hk (by linarith)
  rw [powerWaveEnergy_apply, planarEnergyE_apply, planarPotentialU_apply, abs_of_nonneg hφ]
  field_simp [hk1]; ring

/-- Unconditional bridge between `IsPowerWaveSol (k : ℝ) φ` and
`IsAngularODESol (-1) (-1) (k : ℝ) φ` for odd integers `k : ℕ`, `1 < k`, on all `φ`. -/
theorem isPowerWaveSol_iff_isAngularODESol_of_odd {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    (φ : ℝ → ℝ) : IsPowerWaveSol (k : ℝ) φ ↔ IsAngularODESol (-1) (-1) (k : ℝ) φ :=
  isPowerWaveSol_iff_isAngularODESol_of_force (by exact_mod_cast zero_lt_one.trans hk1) fun x ↦ by
    rw [planarForceQ_apply, ← (odd_rpow_natCast hkodd (φ x)).2]; ring

/-- Unconditional bridge between `IsPowerWaveSol (k : ℝ) φ` and
`IsPowerPlanarOrbit (k : ℝ) φ (deriv φ)` for odd integers `k : ℕ`, `1 < k`, on all `φ`. -/
theorem isPowerWaveSol_iff_isPowerPlanarOrbit_of_odd {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    (φ : ℝ → ℝ) : IsPowerWaveSol (k : ℝ) φ ↔ IsPowerPlanarOrbit (k : ℝ) φ (deriv φ) :=
  isPowerWaveSol_iff_isPowerPlanarOrbit_of_force
    (by exact_mod_cast zero_lt_one.trans hk1) fun x ↦ by
      rw [planarForceQ_apply, ← (odd_rpow_natCast hkodd (φ x)).2]; ring

/-- Exact energy identity `2 * powerWaveEnergy (k : ℝ) φ ξ = planarEnergyE (-1) (-1) (k : ℝ) φ ξ`
for odd integers `k : ℕ` on all real `(φ, ξ)`. -/
theorem two_mul_powerWaveEnergy_eq_planarEnergyE_of_odd {k : ℕ} (hkodd : Odd k) (φ ξ : ℝ) :
    2 * powerWaveEnergy (k : ℝ) φ ξ = planarEnergyE (-1) (-1) (k : ℝ) φ ξ := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [powerWaveEnergy_apply, planarEnergyE_apply, planarPotentialU_apply,
    (odd_rpow_add_one hkodd φ).2]
  field_simp [hk1]; ring

/-- Energy first-integral conservation along any positive solution of `-φ'' + φ - φ ^ k = 0`
(`1 < k`). -/
theorem powerWaveEnergy_eq_const_of_isPowerWaveSol_of_pos {k : ℝ} (hk : 1 < k) {φ : ℝ → ℝ}
    (hsol : IsPowerWaveSol k φ) (hpos : ∀ x : ℝ, 0 < φ x) (x x₀ : ℝ) :
    powerWaveEnergy k (φ x) (deriv φ x) = powerWaveEnergy k (φ x₀) (deriv φ x₀) := by
  have hang := (isPowerWaveSol_iff_isAngularODESol_of_pos hk hpos).mp hsol
  have hE := planarEnergyE_eq_const_of_isPlanarSystemSol (zero_lt_one.trans hk)
    hang.isPlanarSystemSol x x₀
  rw [← two_mul_powerWaveEnergy_eq_planarEnergyE_of_nonneg (by linarith) (hpos x).le,
    ← two_mul_powerWaveEnergy_eq_planarEnergyE_of_nonneg (by linarith) (hpos x₀).le] at hE
  linarith

/-- Unconditional energy first-integral conservation along any real solution of
`-φ'' + φ - φ ^ k = 0` when `k : ℕ`, `1 < k`, `Odd k`. -/
theorem powerWaveEnergy_eq_const_of_isPowerWaveSol_of_odd {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol (k : ℝ) φ) (x x₀ : ℝ) :
    powerWaveEnergy (k : ℝ) (φ x) (deriv φ x) = powerWaveEnergy (k : ℝ) (φ x₀) (deriv φ x₀) := by
  have hang := (isPowerWaveSol_iff_isAngularODESol_of_odd hk1 hkodd φ).mp hsol
  have hE := planarEnergyE_eq_const_of_isPlanarSystemSol
    (by exact_mod_cast zero_lt_one.trans hk1) hang.isPlanarSystemSol x x₀
  rw [← two_mul_powerWaveEnergy_eq_planarEnergyE_of_odd hkodd (φ x) (deriv φ x),
    ← two_mul_powerWaveEnergy_eq_planarEnergyE_of_odd hkodd (φ x₀) (deriv φ x₀)] at hE
  linarith

/-- Equilibrium characterization of constant planar orbits `(a, b)` for `1 < k` on `0 ≤ a`
(and in particular `(0, 0)` and `(1, 0)`). -/
theorem isPowerPlanarOrbit_const_iff_of_nonneg {k : ℝ} (hk : 1 < k) {a b : ℝ} (ha : 0 ≤ a) :
    IsPowerPlanarOrbit k (fun _ ↦ a) (fun _ ↦ b) ↔ b = 0 ∧ (a = 0 ∨ a = 1) := by
  rw [isPowerPlanarOrbit_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = 0 := ((hasDerivAt_const 0 a).unique (h1 0)).symm
    have ha_eq : a - a ^ k = 0 := ((hasDerivAt_const 0 b).unique (h2 0)).symm
    refine ⟨hb, ?_⟩
    rcases ha.eq_or_lt with rfl | hpos
    · exact Or.inl rfl
    · right
      have hpow : a ^ k = a * a ^ (k - 1) := by
        calc a ^ k = a ^ (1 + (k - 1)) := by ring_nf
          _ = a * a ^ (k - 1) := by rw [Real.rpow_add hpos 1 (k - 1), Real.rpow_one]
      rw [hpow, show a - a * a ^ (k - 1) = a * (1 - a ^ (k - 1)) by ring, mul_eq_zero] at ha_eq
      rcases ha_eq with rfl | hpow1
      · exact False.elim (hpos.ne' rfl)
      · rcases lt_trichotomy a 1 with hlt | rfl | hgt
        · linarith [Real.rpow_lt_one hpos.le hlt (sub_pos.mpr hk)]
        · rfl
        · linarith [show 1 < a ^ (k - 1) by
            simpa using Real.rpow_lt_rpow zero_le_one hgt (sub_pos.mpr hk)]
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨fun x ↦ hasDerivAt_const x 0, fun x ↦ by
        simpa [Real.zero_rpow (zero_lt_one.trans hk).ne'] using hasDerivAt_const x (0 : ℝ)⟩
    · exact ⟨fun x ↦ hasDerivAt_const x 1, fun x ↦ by
        simpa [Real.one_rpow] using hasDerivAt_const x (0 : ℝ)⟩

/-- Equilibrium characterization of constant planar orbits `(a, b)` for odd `k : ℕ`, `1 < k`:
precisely `(0, 0)`, `(1, 0)`, and `(-1, 0)`. -/
theorem isPowerPlanarOrbit_const_iff_of_odd {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) (a b : ℝ) :
    IsPowerPlanarOrbit (k : ℝ) (fun _ ↦ a) (fun _ ↦ b) ↔
      b = 0 ∧ (a = 0 ∨ a = 1 ∨ a = -1) := by
  have hk_ne : (k : ℝ) ≠ 1 := by exact_mod_cast hk1.ne'
  have hQ : a - a ^ (k : ℝ) = planarForceQ (-1) (-1) (k : ℝ) a := by
    rw [planarForceQ_apply, ← (odd_rpow_natCast hkodd a).2]; ring
  rw [isPowerPlanarOrbit_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = 0 := ((hasDerivAt_const 0 a).unique (h1 0)).symm
    have hQa : planarForceQ (-1) (-1) (k : ℝ) a = 0 := by
      rw [← hQ]; exact ((hasDerivAt_const 0 b).unique (h2 0)).symm
    rw [planarForceQ_neg_one_eq_zero_iff_of_mu_neg (by norm_num) hk_ne] at hQa
    simpa [planarCriticalPoint_apply] using And.intro hb hQa
  · rintro ⟨rfl, ha⟩
    have hQa : planarForceQ (-1) (-1) (k : ℝ) a = 0 := by
      rw [planarForceQ_neg_one_eq_zero_iff_of_mu_neg (by norm_num) hk_ne]
      simpa [planarCriticalPoint_apply] using ha
    exact ⟨fun x ↦ hasDerivAt_const x a, fun x ↦ by rw [hQ, hQa]; exact hasDerivAt_const x 0⟩

/-- Translation symmetry `φ (· - r)` of `IsPowerWaveSol k`. -/
theorem IsPowerWaveSol.sub_const {k : ℝ} {φ : ℝ → ℝ} (hsol : IsPowerWaveSol k φ) (r : ℝ) :
    IsPowerWaveSol k (fun x ↦ φ (x - r)) := by
  refine ⟨hsol.1.comp (contDiff_id.sub contDiff_const), fun x ↦ ?_⟩
  have hsh := congr_fun (iteratedDeriv_comp_sub_const 2 φ r) x
  dsimp only at hsh ⊢; rw [hsh]; exact hsol.2 (x - r)

/-- Reflection symmetry `φ (- ·)` of `IsPowerWaveSol k`. -/
theorem IsPowerWaveSol.neg_arg {k : ℝ} {φ : ℝ → ℝ} (hsol : IsPowerWaveSol k φ) :
    IsPowerWaveSol k (fun x ↦ φ (-x)) := by
  refine ⟨hsol.1.comp contDiff_neg, fun x ↦ ?_⟩
  have href := iteratedDeriv_comp_neg 2 φ x
  simp only [neg_one_pow_two, smul_eq_mul, one_mul] at href
  rw [href]; exact hsol.2 (-x)

/-! ### 2. Positive Periodic Family (`1 < k`, `B ∈ (powerWaveMinEnergy k, 0)`) & Erratum 1 -/

private lemma mu_one_sub_pos {k : ℝ} (hk : 1 < k) : 0 < (-1 : ℝ) * (1 - k) := by nlinarith
private lemma eps_neg_one_abs : (-1 : ℝ) * |(-1 : ℝ)| = -1 := by norm_num

private lemma planarPotentialU_at_one_lt_one (k : ℝ) (hk : 1 < k) :
    planarPotentialU (-1) (-1) k 1 = 2 * powerWaveMinEnergy k := by
  rw [planarPotentialU_apply, abs_of_pos zero_lt_one, Real.one_rpow, powerWaveMinEnergy_apply]
  have hk1 : k + 1 ≠ 0 := by linarith
  field_simp [hk1]; ring

private lemma planarCriticalPoint_neg_one (k : ℝ) : planarCriticalPoint (-1) k = 1 := by
  simp [planarCriticalPoint_apply]

private lemma sq_planarThresholdGamma_powerWave {k : ℝ} (hk : 1 < k) :
    planarThresholdGamma (-1) (-1) k ^ 2 = -2 * powerWaveMinEnergy k := by
  rw [sq_planarThresholdGamma_neg_one (by norm_num) hk, planarCriticalPoint_neg_one,
    powerWaveMinEnergy_apply]
  have hk1 : k + 1 ≠ 0 := by linarith
  field_simp [hk1]; ring

/-- Velocity offset parameter `s = √(2B - U(1)) = √(2B + (k - 1)/(k + 1))` indexing positive
periodic orbits of energy `B ∈ (powerWaveMinEnergy k, 0)`. -/
noncomputable def posOrbitParamS (k B : ℝ) : ℝ :=
  Real.sqrt (2 * B - planarPotentialU (-1) (-1) k 1)

theorem posOrbitParamS_def (k : ℝ) :
    posOrbitParamS k = fun B ↦ Real.sqrt (2 * B - planarPotentialU (-1) (-1) k 1) := by
  unfold posOrbitParamS; rfl

@[simp, grind =]
theorem posOrbitParamS_apply (k B : ℝ) :
    posOrbitParamS k B = Real.sqrt (2 * B - planarPotentialU (-1) (-1) k 1) := by
  unfold posOrbitParamS; rfl

/-- Explicit algebraic formula `posOrbitParamS k B = √(2 B + (k - 1) / (k + 1))` for `1 < k`. -/
theorem posOrbitParamS_eq_sqrt {k B : ℝ} (hk : 1 < k) :
    posOrbitParamS k B = Real.sqrt (2 * B + (k - 1) / (k + 1)) := by
  rw [posOrbitParamS_apply, planarPotentialU_at_one_lt_one k hk, powerWaveMinEnergy_apply]
  have hk1 : k + 1 ≠ 0 := by linarith
  congr 1; field_simp [hk1]; ring

/-- Lower turning point `b₁(B) ∈ (0, 1)` of the positive periodic orbit at energy `B`. -/
noncomputable def posLowerTurning (k B : ℝ) : ℝ :=
  lowerTurningBranch (-1) (-1) k (posOrbitParamS k B)
theorem posLowerTurning_def (k : ℝ) :
    posLowerTurning k = fun B ↦ lowerTurningBranch (-1) (-1) k (posOrbitParamS k B) := by
  unfold posLowerTurning; rfl
@[simp, grind =] theorem posLowerTurning_apply (k B : ℝ) :
    posLowerTurning k B = lowerTurningBranch (-1) (-1) k (posOrbitParamS k B) := by
  unfold posLowerTurning; rfl

/-- Upper turning point `b₂(B) > 1` of the positive periodic orbit at energy `B`. -/
noncomputable def posUpperTurning (k B : ℝ) : ℝ :=
  upperTurningBranch (-1) (-1) k (posOrbitParamS k B)
theorem posUpperTurning_def (k : ℝ) :
    posUpperTurning k = fun B ↦ upperTurningBranch (-1) (-1) k (posOrbitParamS k B) := by
  unfold posUpperTurning; rfl
@[simp, grind =] theorem posUpperTurning_apply (k B : ℝ) :
    posUpperTurning k B = upperTurningBranch (-1) (-1) k (posOrbitParamS k B) := by
  unfold posUpperTurning; rfl

/-- Period map `L(B)` of the positive periodic orbit at energy `B ∈ (powerWaveMinEnergy k, 0)`. -/
noncomputable def posPeriodMap (k B : ℝ) : ℝ :=
  positiveOrbitTimeMap (-1) (-1) k (posOrbitParamS k B)
theorem posPeriodMap_def (k : ℝ) :
    posPeriodMap k = fun B ↦ positiveOrbitTimeMap (-1) (-1) k (posOrbitParamS k B) := by
  unfold posPeriodMap; rfl
@[simp, grind =] theorem posPeriodMap_apply (k B : ℝ) :
    posPeriodMap k B = positiveOrbitTimeMap (-1) (-1) k (posOrbitParamS k B) := by
  unfold posPeriodMap; rfl

/-- Even positive periodic profile `φ_B` solving `-φ'' + φ - φ^k = 0` at energy `B`, normalized so
`φ_B(0) = posLowerTurning k B` and `φ_B(-x) = φ_B(x)`. -/
noncomputable def posPeriodicProfile (k B x : ℝ) : ℝ :=
  asymmPeriodicSol (planarPotentialU (-1) (-1) k)
    (planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2)
    (posLowerTurning k B) (posUpperTurning k B) x

theorem posPeriodicProfile_def (k B : ℝ) :
    posPeriodicProfile k B = fun x ↦ asymmPeriodicSol (planarPotentialU (-1) (-1) k)
      (planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2)
      (posLowerTurning k B) (posUpperTurning k B) x := by
  unfold posPeriodicProfile; rfl

@[simp, grind =]
theorem posPeriodicProfile_apply (k B x : ℝ) :
    posPeriodicProfile k B x = asymmPeriodicSol (planarPotentialU (-1) (-1) k)
      (planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2)
      (posLowerTurning k B) (posUpperTurning k B) x := by
  unfold posPeriodicProfile; rfl

/-- `posOrbitParamS k` maps `(powerWaveMinEnergy k, 0)` strictly monotonically onto
`(0, planarThresholdGamma (-1) (-1) k)`. -/
theorem posOrbitParamS_mem_Ioo {k B : ℝ} (hk : 1 < k) (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    posOrbitParamS k B ∈ Ioo 0 (planarThresholdGamma (-1) (-1) k) := by
  have hdiff : 0 < 2 * B - planarPotentialU (-1) (-1) k 1 := by
    linarith [planarPotentialU_at_one_lt_one k hk, hB.1]
  have hsq : 2 * B - planarPotentialU (-1) (-1) k 1 < planarThresholdGamma (-1) (-1) k ^ 2 := by
    rw [sq_planarThresholdGamma_powerWave hk, planarPotentialU_at_one_lt_one k hk]; linarith [hB.2]
  exact ⟨Real.sqrt_pos.mpr hdiff,
    (Real.sqrt_lt' (planarThresholdGamma_neg_one_pos (by norm_num) hk)).mpr hsq⟩

/-- Squared identity `(posOrbitParamS k B) ^ 2 = 2 * B - U(1)` for `powerWaveMinEnergy k < B`. -/
theorem sq_posOrbitParamS {k B : ℝ} (hk : 1 < k) (hB : powerWaveMinEnergy k < B) :
    posOrbitParamS k B ^ 2 = 2 * B - planarPotentialU (-1) (-1) k 1 := by
  rw [posOrbitParamS_apply, Real.sq_sqrt]; linarith [planarPotentialU_at_one_lt_one k hk]

/-- Strict monotonicity of `posOrbitParamS k` on `(powerWaveMinEnergy k, 0)`. -/
theorem strictMonoOn_posOrbitParamS {k : ℝ} (hk : 1 < k) :
    StrictMonoOn (posOrbitParamS k) (Ioo (powerWaveMinEnergy k) 0) := fun _ hB₁ _ _ hlt ↦ by
  rw [posOrbitParamS_apply, posOrbitParamS_apply]
  exact Real.sqrt_lt_sqrt (by linarith [planarPotentialU_at_one_lt_one k hk, hB₁.1]) (by linarith)

/-- Continuity of `posOrbitParamS k` on `(powerWaveMinEnergy k, 0)`. -/
theorem continuousOn_posOrbitParamS {k : ℝ} :
    ContinuousOn (posOrbitParamS k) (Ioo (powerWaveMinEnergy k) 0) :=
  (continuous_const.mul continuous_id |>.sub continuous_const).sqrt.continuousOn

/-- Derivative `d/dB (posOrbitParamS k B) = (posOrbitParamS k B)⁻¹` on `(B_min, 0)`. -/
theorem hasDerivAt_posOrbitParamS {k B : ℝ} (hk : 1 < k) (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    HasDerivAt (posOrbitParamS k) (posOrbitParamS k B)⁻¹ B := by
  have hdiff : 0 < 2 * B - planarPotentialU (-1) (-1) k 1 := by
    linarith [planarPotentialU_at_one_lt_one k hk, hB.1]
  refine ((((hasDerivAt_id B).const_mul 2).sub_const
    (planarPotentialU (-1) (-1) k 1)).sqrt hdiff.ne').congr_deriv ?_
  change 2 * 1 / (2 * Real.sqrt (2 * B - planarPotentialU (-1) (-1) k 1)) = (posOrbitParamS k B)⁻¹
  rw [← posOrbitParamS_apply]; field_simp [(posOrbitParamS_mem_Ioo hk hB).1.ne']

/-- Right-hand limit `posOrbitParamS k B → 0⁺` as `B → (powerWaveMinEnergy k)⁺`. -/
theorem tendsto_posOrbitParamS_minEnergy {k : ℝ} (hk : 1 < k) :
    Tendsto (posOrbitParamS k) (𝓝[>] (powerWaveMinEnergy k)) (𝓝[>] 0) := by
  have hcont : Continuous (posOrbitParamS k) :=
    (continuous_const.mul continuous_id |>.sub continuous_const).sqrt
  have h0 : posOrbitParamS k (powerWaveMinEnergy k) = 0 := by
    rw [posOrbitParamS_apply, planarPotentialU_at_one_lt_one k hk, sub_self, Real.sqrt_zero]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (h0 ▸ (hcont.continuousAt (x := powerWaveMinEnergy k)).tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with B (hB : powerWaveMinEnergy k < B)
  rw [mem_Ioi, posOrbitParamS_apply, Real.sqrt_pos, planarPotentialU_at_one_lt_one k hk]; linarith

/-- Left-hand limit `posOrbitParamS k B → γ⁻` as `B → 0⁻`. -/
theorem tendsto_posOrbitParamS_zero {k : ℝ} (hk : 1 < k) :
    Tendsto (posOrbitParamS k) (𝓝[<] 0) (𝓝[<] (planarThresholdGamma (-1) (-1) k)) := by
  have hcont : Continuous (posOrbitParamS k) :=
    (continuous_const.mul continuous_id |>.sub continuous_const).sqrt
  have hγ : posOrbitParamS k 0 = planarThresholdGamma (-1) (-1) k := by
    rw [posOrbitParamS_apply, mul_zero, zero_sub, planarPotentialU_at_one_lt_one k hk,
      ← Real.sqrt_sq (planarThresholdGamma_neg_one_pos (by norm_num) hk).le,
      sq_planarThresholdGamma_powerWave hk]; ring_nf
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hγ ▸ (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT (powerWaveMinEnergy_neg hk)] with B hB
  exact (posOrbitParamS_mem_Ioo hk hB).2

/-- Turning-point properties of `posLowerTurning k B` (`b₁ ∈ (0, 1)`) and
`posUpperTurning k B` (`b₂ > 1`). -/
theorem posTurning_spec {k B : ℝ} (hk : 1 < k) (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    let b₁ := posLowerTurning k B
    let b₂ := posUpperTurning k B
    0 < b₁ ∧ b₁ < 1 ∧ 1 < b₂ ∧
      powerWaveEnergy k b₁ 0 = B ∧ powerWaveEnergy k b₂ 0 = B ∧
      0 < b₁ - b₁ ^ k ∧ b₂ - b₂ ^ k < 0 := by
  have hs := posOrbitParamS_mem_Ioo hk hB
  have hμq := mu_one_sub_pos hk; have hq0 := zero_lt_one.trans hk; have hε := eps_neg_one_abs
  have hy := lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2
  have hz := upperTurningBranch_spec hμq hq0 hε hs.1 hs.2
  rw [planarCriticalPoint_neg_one] at hy hz
  have hE : planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2 = 2 * B := by
    rw [sq_posOrbitParamS hk hB.1]; ring
  have hU₁ : planarPotentialU (-1) (-1) k (posLowerTurning k B) = 2 * B := by
    have h := hy.2; rw [positiveEnergyOffset_apply, planarCriticalPoint_neg_one] at h
    rw [posLowerTurning_apply]; linarith
  have hU₂ : planarPotentialU (-1) (-1) k (posUpperTurning k B) = 2 * B := by
    have h := hz.2; rw [positiveEnergyOffset_apply, planarCriticalPoint_neg_one] at h
    rw [posUpperTurning_apply]; linarith
  have hE₁ : powerWaveEnergy k (posLowerTurning k B) 0 = B := by
    have h := two_mul_powerWaveEnergy_eq_planarEnergyE_of_nonneg (k := k)
      (by linarith) hy.1.1.le (ξ := 0)
    rw [← posLowerTurning_apply, planarEnergyE_zero_right, hU₁] at h; linarith
  have hE₂ : powerWaveEnergy k (posUpperTurning k B) 0 = B := by
    have h := two_mul_powerWaveEnergy_eq_planarEnergyE_of_nonneg (k := k)
      (by linarith) (zero_lt_one.trans hz.1.1).le (ξ := 0)
    rw [← posUpperTurning_apply, planarEnergyE_zero_right, hU₂] at h; linarith
  have hU1_neg : planarPotentialUDeriv1 (-1) (-1) k (posLowerTurning k B) < 0 :=
    planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hy.1.1
      (by rw [planarCriticalPoint_neg_one]; exact hy.1.2)
  have hU2_pos : 0 < planarPotentialUDeriv1 (-1) (-1) k (posUpperTurning k B) :=
    planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε
      (by rw [planarCriticalPoint_neg_one]; exact hz.1.1)
  refine ⟨hy.1.1, hy.1.2, hz.1.1, hE₁, hE₂, ?_, ?_⟩ <;> [
    rw [show posLowerTurning k B - posLowerTurning k B ^ k =
      -planarPotentialUDeriv1 (-1) (-1) k (posLowerTurning k B) / 2 by
      rw [planarPotentialUDeriv1_apply]; ring];
    rw [show posUpperTurning k B - posUpperTurning k B ^ k =
      -planarPotentialUDeriv1 (-1) (-1) k (posUpperTurning k B) / 2 by
      rw [planarPotentialUDeriv1_apply]; ring]] <;> linarith

/-- Energy derivative of the lower turning branch: `db₁/dB = -(b₁ - b₁^k)⁻¹`. -/
theorem hasDerivAt_posLowerTurning {k B : ℝ} (hk : 1 < k) (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    HasDerivAt (posLowerTurning k) (-(posLowerTurning k B - posLowerTurning k B ^ k)⁻¹) B := by
  have hs := posOrbitParamS_mem_Ioo hk hB
  refine ((hasDerivAt_lowerTurningBranch (mu_one_sub_pos hk) (zero_lt_one.trans hk)
    eps_neg_one_abs hs.1 hs.2).comp B (hasDerivAt_posOrbitParamS hk hB)).congr_deriv ?_
  have hne : posLowerTurning k B - posLowerTurning k B ^ k ≠ 0 :=
    (posTurning_spec hk hB).2.2.2.2.2.1.ne'
  rw [← posLowerTurning_apply, show planarPotentialUDeriv1 (-1) (-1) k (posLowerTurning k B) =
    -2 * (posLowerTurning k B - posLowerTurning k B ^ k) by rw [planarPotentialUDeriv1_apply]; ring]
  have hsne : posOrbitParamS k B ≠ 0 := hs.1.ne'; field_simp [hsne, hne]

/-- Energy derivative of the upper turning branch: `db₂/dB = -(b₂ - b₂^k)⁻¹`. -/
theorem hasDerivAt_posUpperTurning {k B : ℝ} (hk : 1 < k) (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    HasDerivAt (posUpperTurning k) (-(posUpperTurning k B - posUpperTurning k B ^ k)⁻¹) B := by
  have hs := posOrbitParamS_mem_Ioo hk hB
  refine ((hasDerivAt_upperTurningBranch (mu_one_sub_pos hk) (zero_lt_one.trans hk)
    eps_neg_one_abs hs.1 hs.2).comp B (hasDerivAt_posOrbitParamS hk hB)).congr_deriv ?_
  have hne : posUpperTurning k B - posUpperTurning k B ^ k ≠ 0 :=
    (posTurning_spec hk hB).2.2.2.2.2.2.ne
  rw [← posUpperTurning_apply, show planarPotentialUDeriv1 (-1) (-1) k (posUpperTurning k B) =
    -2 * (posUpperTurning k B - posUpperTurning k B ^ k) by rw [planarPotentialUDeriv1_apply]; ring]
  have hsne : posOrbitParamS k B ≠ 0 := hs.1.ne'; field_simp [hsne, hne]

private lemma posProfile_eq_asymm {k B : ℝ} :
    posPeriodicProfile k B = asymmPeriodicSol (planarPotentialU (-1) (-1) k)
      (planarPotentialU (-1) (-1) k (planarCriticalPoint (-1) k) + posOrbitParamS k B ^ 2)
      (lowerTurningBranch (-1) (-1) k (posOrbitParamS k B))
      (upperTurningBranch (-1) (-1) k (posOrbitParamS k B)) := by
  ext x; rw [posPeriodicProfile_apply, posLowerTurning_apply, posUpperTurning_apply,
    planarCriticalPoint_neg_one]

/-- `posPeriodicProfile k B` is a global classical solution of `-φ'' + φ - φ ^ k = 0`. -/
theorem isPowerWaveSol_posPeriodicProfile {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    IsPowerWaveSol k (posPeriodicProfile k B) := by
  have hs := posOrbitParamS_mem_Ioo hk hB; rw [posProfile_eq_asymm]
  exact (isPowerWaveSol_iff_isAngularODESol_of_pos hk
    (asymmPeriodicSol_pos (mu_one_sub_pos hk) (zero_lt_one.trans hk) eps_neg_one_abs
      hs.1 hs.2)).mpr
    (isAngularODESol_asymmPeriodicSol (mu_one_sub_pos hk) (zero_lt_one.trans hk) eps_neg_one_abs
      hs.1 hs.2)

/-- `posPeriodicProfile k B` is strictly positive everywhere on `ℝ`. -/
theorem posPeriodicProfile_pos {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) (x : ℝ) :
    0 < posPeriodicProfile k B x := by
  have hs := posOrbitParamS_mem_Ioo hk hB; rw [posProfile_eq_asymm]
  exact asymmPeriodicSol_pos (mu_one_sub_pos hk) (zero_lt_one.trans hk) eps_neg_one_abs hs.1 hs.2 x

private lemma posProfile_quad_facts {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    let U := planarPotentialU (-1) (-1) k
    let E := U 1 + posOrbitParamS k B ^ 2
    let y := posLowerTurning k B
    let z := posUpperTurning k B
    y < z ∧ Continuous U ∧
      IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume y z ∧
      (∀ x ∈ Ioo y z, U x < E) ∧ U y = E ∧ U z = E ∧
      2 * quadratureTime U E y z = posPeriodMap k B := by
  have hs := posOrbitParamS_mem_Ioo hk hB
  have hμq := mu_one_sub_pos hk; have hq0 := zero_lt_one.trans hk; have hε := eps_neg_one_abs
  have hy := lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2
  have hz := upperTurningBranch_spec hμq hq0 hε hs.1 hs.2
  have hyz : posLowerTurning k B < posUpperTurning k B := by
    rw [posLowerTurning_apply, posUpperTurning_apply]; exact hy.1.2.trans hz.1.1
  have hUc := continuous_planarPotentialU_of_neg_one_lt (-1) (-1) (q := k) (by linarith)
  have hlt : ∀ x ∈ Ioo (posLowerTurning k B) (posUpperTurning k B),
      planarPotentialU (-1) (-1) k x <
        planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2 := fun x hx ↦ by
    have hoff : positiveEnergyOffset (-1) (-1) k x < posOrbitParamS k B ^ 2 := by
      rcases lt_trichotomy x 1 with h1 | rfl | h2
      · rw [← hy.2]; exact strictAntiOn_positiveEnergyOffset hμq hq0 hε
          ⟨hy.1.1.le, by simpa [planarCriticalPoint_neg_one] using hy.1.2.le⟩
          ⟨(hy.1.1.trans hx.1).le, by simpa [planarCriticalPoint_neg_one] using h1.le⟩ hx.1
      · have hzero := positiveEnergyOffset_planarCriticalPoint (-1) (-1) k
        rw [planarCriticalPoint_neg_one] at hzero; rw [hzero]; exact sq_pos_of_pos hs.1
      · rw [← hz.2]; exact strictMonoOn_positiveEnergyOffset hμq hq0 hε
          (by simpa [planarCriticalPoint_neg_one] using h2.le)
          (by simpa [planarCriticalPoint_neg_one] using hz.1.1.le) hx.2
    rw [positiveEnergyOffset_apply, planarCriticalPoint_neg_one] at hoff; linarith
  have hEy : planarPotentialU (-1) (-1) k (posLowerTurning k B) =
      planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2 := by
    have h := hy.2; rw [positiveEnergyOffset_apply, planarCriticalPoint_neg_one] at h
    rw [posLowerTurning_apply]; linarith
  have hEz : planarPotentialU (-1) (-1) k (posUpperTurning k B) =
      planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2 := by
    have h := hz.2; rw [positiveEnergyOffset_apply, planarCriticalPoint_neg_one] at h
    rw [posUpperTurning_apply]; linarith
  have hspec := posTurning_spec hk hB
  have hQy : 0 < planarForceQ (-1) (-1) k (posLowerTurning k B) := by
    rw [planarForceQ_of_pos hspec.1]; linarith [hspec.2.2.2.2.2.1]
  have hQz : planarForceQ (-1) (-1) k (posUpperTurning k B) < 0 := by
    rw [planarForceQ_of_pos (zero_lt_one.trans hspec.2.2.1)]; linarith [hspec.2.2.2.2.2.2]
  have hint := intervalIntegrable_inv_sqrt_two_turning hyz
    (hasDerivAt_planarPotentialU (-1) (-1) hq0) hlt hEy hEz hQy hQz
  have hbase := two_mul_quadratureTime_eq_positiveOrbitTimeMap (-1) (-1) k (posOrbitParamS k B)
  rw [planarCriticalPoint_neg_one] at hbase
  exact ⟨hyz, hUc, hint, hlt, hEy, hEz,
    by simpa [posPeriodMap_apply, posLowerTurning_apply, posUpperTurning_apply] using hbase⟩

/-- Evenness of `posPeriodicProfile k B`: `φ_B (-x) = φ_B x`. -/
theorem posPeriodicProfile_even {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) (x : ℝ) :
    posPeriodicProfile k B (-x) = posPeriodicProfile k B x := by
  obtain ⟨hyz, hUc, hint, hlt, _, _, _⟩ := posProfile_quad_facts hk hB
  rw [posPeriodicProfile_apply, posPeriodicProfile_apply]
  exact asymmPeriodicSol_neg (quadratureTime_pos hyz hUc hint hlt) x

/-- `posPeriodMap k B` is the least positive period of `posPeriodicProfile k B`. -/
theorem isLeastPosPeriod_posPeriodicProfile {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    IsLeastPosPeriod (posPeriodMap k B) (posPeriodicProfile k B) := by
  have hs := posOrbitParamS_mem_Ioo hk hB; rw [posProfile_eq_asymm, posPeriodMap_apply]
  exact isLeastPosPeriod_asymmPeriodicSol (mu_one_sub_pos hk) (zero_lt_one.trans hk)
    eps_neg_one_abs hs.1 hs.2

/-- Constant Hamiltonian energy `powerWaveEnergy k (φ_B x) (deriv φ_B x) = B`. -/
theorem powerWaveEnergy_posPeriodicProfile {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) (x : ℝ) :
    powerWaveEnergy k (posPeriodicProfile k B x) (deriv (posPeriodicProfile k B) x) = B := by
  have hs := posOrbitParamS_mem_Ioo hk hB
  have hE := planarEnergyE_asymmPeriodicSol (mu_one_sub_pos hk) (zero_lt_one.trans hk)
    eps_neg_one_abs hs.1 hs.2 x
  rw [← posProfile_eq_asymm, planarCriticalPoint_neg_one, sq_posOrbitParamS hk hB.1] at hE
  linarith [two_mul_powerWaveEnergy_eq_planarEnergyE_of_nonneg (k := k) (by linarith)
    (posPeriodicProfile_pos hk hB x).le (ξ := deriv (posPeriodicProfile k B) x)]

/-- Nonzero second derivative at `0` for `posPeriodicProfile k B`. -/
theorem iteratedDeriv_two_posPeriodicProfile_zero_ne_zero {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    iteratedDeriv 2 (posPeriodicProfile k B) 0 ≠ 0 := by
  have heq := (isPowerWaveSol_posPeriodicProfile hk hB).2 0
  obtain ⟨hyz, hUc, hint, hlt, _, _, _⟩ := posProfile_quad_facts hk hB
  have h0 : posPeriodicProfile k B 0 = posLowerTurning k B := by
    rw [posPeriodicProfile_apply]; exact asymmPeriodicSol_zero hyz hUc hint hlt
  intro hz; rw [hz, neg_zero, zero_add, h0] at heq; linarith [(posTurning_spec hk hB).2.2.2.2.2.1]

/-- Exact quadrature period formula (Section 1, line 149; Section 2, line 239) for positive
periodic orbits: `L(B) = 2 ∫_{b₁}^{b₂} dh / √(-2 h^{k+1}/(k+1) + h² + 2B)`. -/
theorem posPeriodMap_eq_integral {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    posPeriodMap k B =
      2 * ∫ h in posLowerTurning k B..posUpperTurning k B,
        (Real.sqrt (-(2 * h ^ (k + 1) / (k + 1)) + h ^ 2 + 2 * B))⁻¹ := by
  rw [posPeriodMap_apply, positiveOrbitTimeMap_eq_integral_planarPotentialU,
    ← posLowerTurning_apply, ← posUpperTurning_apply, planarCriticalPoint_neg_one,
    sq_posOrbitParamS hk hB.1]
  congr 1; have hspec := posTurning_spec hk hB
  refine intervalIntegral.integral_congr fun h hh ↦ ?_
  rw [uIcc_of_le (hspec.2.1.le.trans hspec.2.2.1.le)] at hh
  rw [planarPotentialU_apply, planarPotentialU_apply, abs_of_pos zero_lt_one, Real.one_rpow,
    abs_of_nonneg (hspec.1.trans_le hh.1).le]
  congr 2; ring

/-- Minimum and maximum of `posPeriodicProfile k B` over `[0, L]` equal `b₁` and `b₂`. -/
theorem posPeriodicProfile_min_max {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    IsLeast ((posPeriodicProfile k B) '' Set.Icc 0 (posPeriodMap k B)) (posLowerTurning k B) ∧
      IsGreatest ((posPeriodicProfile k B) '' Set.Icc 0 (posPeriodMap k B))
        (posUpperTurning k B) := by
  obtain ⟨hyz, hUc, hint, hlt, _, _, hT⟩ := posProfile_quad_facts hk hB
  have hmem : ∀ x, posPeriodicProfile k B x ∈ Icc (posLowerTurning k B) (posUpperTurning k B) :=
    fun x ↦ by rw [posPeriodicProfile_apply]; exact asymmPeriodicSol_mem_Icc hyz hUc hint hlt x
  have h0 : posPeriodicProfile k B 0 = posLowerTurning k B := by
    rw [posPeriodicProfile_apply]; exact asymmPeriodicSol_zero hyz hUc hint hlt
  have hhalf : posPeriodicProfile k B (posPeriodMap k B / 2) = posUpperTurning k B := by
    have hdiv : posPeriodMap k B / 2 = quadratureTime (planarPotentialU (-1) (-1) k)
        (planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2)
        (posLowerTurning k B) (posUpperTurning k B) := by linarith
    rw [hdiv, posPeriodicProfile_apply]; exact asymmPeriodicSol_half hyz hUc hint hlt
  have hLpos : 0 < posPeriodMap k B := (isLeastPosPeriod_posPeriodicProfile hk hB).pos
  exact ⟨⟨⟨0, ⟨le_rfl, hLpos.le⟩, h0⟩, fun _ ⟨x, _, hx⟩ ↦ hx ▸ (hmem x).1⟩,
    ⟨⟨posPeriodMap k B / 2, ⟨by linarith, by linarith⟩, hhalf⟩,
      fun _ ⟨x, _, hx⟩ ↦ hx ▸ (hmem x).2⟩⟩

/-- Exact two-zero property of `deriv (posPeriodicProfile k B)` on `[0, L)`: the zeros are
precisely `0` and `L / 2` (and hence `.ncard = 2`). -/
theorem deriv_posPeriodicProfile_eq_zero_iff {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Ioo (powerWaveMinEnergy k) 0) :
    {x ∈ Set.Ico 0 (posPeriodMap k B) | deriv (posPeriodicProfile k B) x = 0} =
      {0, posPeriodMap k B / 2} ∧
      {x ∈ Set.Ico 0 (posPeriodMap k B) | deriv (posPeriodicProfile k B) x = 0}.ncard = 2 := by
  obtain ⟨hyz, hUc, hint, hlt, hEy, hEz, hT⟩ := posProfile_quad_facts hk hB
  set U := planarPotentialU (-1) (-1) k; set E := U 1 + posOrbitParamS k B ^ 2
  set y := posLowerTurning k B; set z := posUpperTurning k B; set T := quadratureTime U E y z
  have hTpos : 0 < T := quadratureTime_pos hyz hUc hint hlt
  have hspec := posTurning_spec hk hB
  have hQy : 0 < planarForceQ (-1) (-1) k y := by
    rw [planarForceQ_of_pos hspec.1]; linarith [hspec.2.2.2.2.2.1]
  have hQz : planarForceQ (-1) (-1) k z < 0 := by
    rw [planarForceQ_of_pos (zero_lt_one.trans hspec.2.2.1)]; linarith [hspec.2.2.2.2.2.2]
  have hderiv : ∀ x : ℝ,
      deriv (posPeriodicProfile k B) x = asymmPeriodicSolDeriv U E y z x := fun x ↦
    (asymmPeriodicSol_hasDerivAt hyz (hasDerivAt_planarPotentialU (-1) (-1)
      (zero_lt_one.trans hk)) hlt hEy hEz hQy hQz
      (continuous_planarForceQ_of_pos (-1) (-1) (zero_lt_one.trans hk)) x).1.deriv
  have hset : {x ∈ Set.Ico 0 (posPeriodMap k B) | deriv (posPeriodicProfile k B) x = 0} =
      {0, posPeriodMap k B / 2} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, hderiv, ← hT]
    constructor
    · rintro ⟨⟨hx0, hx2T⟩, hdx⟩
      rcases hx0.eq_or_lt with rfl | hxpos
      · exact Or.inl rfl
      · rcases lt_trichotomy x T with h1 | h2 | h3
        · exact False.elim ((asymmPeriodicSolDeriv_pos_of_mem_Ioo hyz hUc hint hlt
            ⟨hxpos, h1⟩).ne' hdx)
        · right; linarith
        · exact False.elim ((asymmPeriodicSolDeriv_neg_of_mem_Ioo hyz hUc hint hlt
            ⟨h3, hx2T⟩).ne hdx)
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, by linarith⟩, asymmPeriodicSolDeriv_zero hyz hUc hint hlt hEy hEz⟩
      · rw [show 2 * T / 2 = T by ring]
        exact ⟨⟨hTpos.le, by linarith⟩, asymmPeriodicSolDeriv_half hyz hUc hint hlt hEy hEz⟩
  exact ⟨hset, by rw [hset, Set.ncard_pair (by linarith)]⟩

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  rw [← deriv_comp_add_const f L x, show (fun t ↦ f (t + L)) = f from funext hper]

/-- Invariance of `{x ∈ [0, L) | deriv f x = 0}.ncard` under spatial translation `g x = f (x + x₀)`
of an `L`-periodic function (`0 < L`). -/
theorem ncard_deriv_eq_zero_shift {f g : ℝ → ℝ} {L x₀ : ℝ} (hLpos : 0 < L)
    (hper_f : Function.Periodic f L) (hshift : ∀ x : ℝ, g x = f (x + x₀)) :
    {x ∈ Set.Ico 0 L | deriv g x = 0}.ncard = {y ∈ Set.Ico 0 L | deriv f y = 0}.ncard := by
  have hper_df : Function.Periodic (deriv f) L := periodic_deriv_of_periodic hper_f
  have hdg : ∀ x, deriv g x = deriv f (x + x₀) := fun x ↦ by
    rw [show g = fun t ↦ f (t + x₀) from funext hshift, deriv_comp_add_const]
  let Zg := {x ∈ Set.Ico 0 L | deriv g x = 0}
  let map : ∀ x ∈ Zg, ℝ := fun x _ ↦ x + x₀ - ⌊(x + x₀) / L⌋ * L
  refine Set.ncard_congr map ?_ ?_ ?_
  · rintro x ⟨_, hdx⟩
    refine ⟨⟨by linarith [(le_div_iff₀ hLpos).mp (Int.floor_le ((x + x₀) / L))],
      by linarith [(div_lt_iff₀ hLpos).mp (Int.lt_floor_add_one ((x + x₀) / L))]⟩, ?_⟩
    have hp := hper_df.int_mul (-⌊(x + x₀) / L⌋) (x + x₀)
    dsimp only [map]; rw [show x + x₀ - (⌊(x + x₀) / L⌋ : ℝ) * L =
      x + x₀ + ((-⌊(x + x₀) / L⌋ : ℤ) : ℝ) * L by push_cast; ring, hp, ← hdg, hdx]
  · rintro x₁ x₂ ⟨hx₁, _⟩ ⟨hx₂, _⟩ heq; dsimp only [map] at heq
    have hsub : x₁ - x₂ = ((⌊(x₁ + x₀) / L⌋ - ⌊(x₂ + x₀) / L⌋ : ℤ) : ℝ) * L := by
      push_cast; linarith
    have hlt : |x₁ - x₂| < L := abs_lt.mpr ⟨by linarith [hx₁.1, hx₂.2], by linarith [hx₁.2, hx₂.1]⟩
    have hzero : ⌊(x₁ + x₀) / L⌋ - ⌊(x₂ + x₀) / L⌋ = 0 := by_contra fun hne' ↦ by
      have h1r : (1 : ℝ) ≤ (|⌊(x₁ + x₀) / L⌋ - ⌊(x₂ + x₀) / L⌋| : ℤ) :=
        by exact_mod_cast Int.one_le_abs hne'
      rw [hsub, abs_mul, abs_of_pos hLpos, ← Int.cast_abs] at hlt
      linarith [le_mul_of_one_le_left hLpos.le h1r]
    rw [hzero, Int.cast_zero, zero_mul] at hsub; linarith
  · intro y ⟨hy_mem, hyL⟩
    let m : ℤ := ⌊(y - x₀) / L⌋; let x : ℝ := y - x₀ - m * L
    refine ⟨x, ⟨⟨by linarith [(le_div_iff₀ hLpos).mp (Int.floor_le ((y - x₀) / L))],
      by linarith [(div_lt_iff₀ hLpos).mp (Int.lt_floor_add_one ((y - x₀) / L))]⟩, ?_⟩, ?_⟩
    · rw [hdg]; have hp := hper_df.int_mul (-m) y
      rw [show y + ((-m : ℤ) : ℝ) * L = x + x₀ by dsimp [x]; push_cast; ring] at hp; rw [hp, hyL]
    · have hfl : ⌊(x + x₀) / L⌋ = -m := by
        rw [show x + x₀ = y + ((-m : ℤ) : ℝ) * L by dsimp [x]; push_cast; ring,
          add_div, mul_div_cancel_right₀ _ hLpos.ne', Int.floor_add_intCast,
          Int.floor_eq_zero_iff.mpr ⟨div_nonneg hy_mem.1 hLpos.le, (div_lt_one hLpos).mpr hy_mem.2⟩,
          zero_add]
      dsimp only [map]; rw [hfl]; dsimp [x]; push_cast; ring

private lemma periodic_pos_classification_aux {k T : ℝ} {w : ℝ → ℝ} (hk : 1 < k)
    (hw : IsAngularODESol (-1) (-1) k w) (hwpos : ∀ t, 0 < w t)
    (hne : ∃ t₁ t₂, w t₁ ≠ w t₂) (hT : 0 < T) (hper : Function.Periodic w T) :
    ∃ s ∈ Ioo 0 (planarThresholdGamma (-1) (-1) k),
      IsLeastPosPeriod (positiveOrbitTimeMap (-1) (-1) k s) w ∧
      ∃ t₀ : ℝ, ∀ t, w t = asymmPeriodicSol (planarPotentialU (-1) (-1) k)
        (planarPotentialU (-1) (-1) k 1 + s ^ 2)
        (lowerTurningBranch (-1) (-1) k s) (upperTurningBranch (-1) (-1) k s) (t + t₀) := by
  have hμq := mu_one_sub_pos hk; have hq0 := zero_lt_one.trans hk; have hε := eps_neg_one_abs
  have hcx : (1 : ℝ) < planarZeroIntercept (-1) k := by
    simpa [planarCriticalPoint_neg_one] using
      planarCriticalPoint_lt_planarZeroIntercept (μ := -1) (q := k) (by norm_num) hq0 hk.ne'
  obtain ⟨tmin, tmax, hbd, ⟨_, hQmin⟩, ⟨_, hQmax⟩, ⟨hUm, hUM⟩, _, hE⟩ :=
    exists_min_max_of_isAngularODESol_periodic hq0 hw hT hper
  set m := w tmin; set M := w tmax; have hm0 : 0 < m := hwpos tmin
  have hmM : m < M := lt_of_le_of_ne (hbd tmax).1 fun heq ↦ by
    obtain ⟨t₁, t₂, hne'⟩ := hne
    exact hne' (le_antisymm ((hbd t₁).2.trans heq.symm.le) (hbd t₁).1 |>.trans
      (le_antisymm ((hbd t₂).2.trans heq.symm.le) (hbd t₂).1).symm)
  have hm_le_1 : m ≤ 1 := by_contra fun h ↦ by
    have hD := planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε
      (by simpa [planarCriticalPoint_neg_one] using lt_of_not_ge h)
    linarith [(hasDerivAt_planarPotentialU_of_pos (-1) (-1) hq0 hm0).unique
      (hasDerivAt_planarPotentialU (-1) (-1) hq0 m)]
  have h1_le_M : 1 ≤ M := by_contra fun h ↦ by
    have hD := planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε (hwpos tmax)
      (by simpa [planarCriticalPoint_neg_one] using lt_of_not_ge h)
    linarith [(hasDerivAt_planarPotentialU_of_pos (-1) (-1) hq0 (hwpos tmax)).unique
      (hasDerivAt_planarPotentialU (-1) (-1) hq0 M)]
  have hm_lt_1 : m < 1 := lt_of_le_of_ne hm_le_1 fun hm1 ↦ by
    have hlt := strictMonoOn_positiveEnergyOffset hμq hq0 hε
      (by rw [mem_Ici, planarCriticalPoint_neg_one])
      (by rw [mem_Ici, planarCriticalPoint_neg_one]; exact h1_le_M) (by linarith : 1 < M)
    rw [positiveEnergyOffset_apply, positiveEnergyOffset_apply, hUM, ← hUm, hm1] at hlt; linarith
  have h1_lt_M : 1 < M := lt_of_le_of_ne h1_le_M fun h1M ↦ by
    have hlt := strictAntiOn_positiveEnergyOffset hμq hq0 hε
      ⟨hm0.le, by rw [planarCriticalPoint_neg_one]; exact hm_lt_1.le⟩
      ⟨zero_le_one, by rw [planarCriticalPoint_neg_one]⟩ hm_lt_1
    rw [positiveEnergyOffset_apply, positiveEnergyOffset_apply, hUm, ← hUM, ← h1M] at hlt; linarith
  have hEm_pos : 0 < positiveEnergyOffset (-1) (-1) k m :=
    positiveEnergyOffset_pos_of_ne_critical hμq hq0 hε hm0
      (by rw [planarCriticalPoint_neg_one]; exact hm_lt_1.ne)
  have hEm_lt : positiveEnergyOffset (-1) (-1) k m < planarThresholdGamma (-1) (-1) k ^ 2 := by
    rw [← positiveEnergyOffset_zero hμq hq0 hε]
    exact strictAntiOn_positiveEnergyOffset hμq hq0 hε
      ⟨le_rfl, by rw [planarCriticalPoint_neg_one]; norm_num⟩
      ⟨hm0.le, by rw [planarCriticalPoint_neg_one]; exact hm_lt_1.le⟩ hm0
  set s := Real.sqrt (positiveEnergyOffset (-1) (-1) k m)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hEm_pos
  have hsγ : s < planarThresholdGamma (-1) (-1) k := by
    rw [← Real.sqrt_sq (planarThresholdGamma_neg_one_pos (by norm_num) hk).le]
    exact Real.sqrt_lt_sqrt hEm_pos.le hEm_lt
  have hs2 : s ^ 2 = positiveEnergyOffset (-1) (-1) k m := Real.sq_sqrt hEm_pos.le
  have hM_lt_xs : M < planarZeroIntercept (-1) k := by_contra fun hle ↦ by
    push Not at hle
    have hge := (strictMonoOn_positiveEnergyOffset hμq hq0 hε).monotoneOn
      (by rw [planarCriticalPoint_neg_one]; exact hcx.le)
      (by rw [planarCriticalPoint_neg_one]; exact hcx.le.trans hle) hle
    rw [positiveEnergyOffset_planarZeroIntercept hμq hq0 hε, positiveEnergyOffset_apply,
      hUM, ← hUm] at hge
    have hlt := hEm_lt; rw [positiveEnergyOffset_apply] at hlt; linarith
  have hm_branch := lowerTurningBranch_eq_of_mem_Ioo hμq hq0 hε hs0 hsγ
    ⟨hm0, by rw [planarCriticalPoint_neg_one]; exact hm_lt_1⟩ hs2.symm
  have hM_branch := upperTurningBranch_eq_of_mem_Ioo hμq hq0 hε hs0 hsγ
    ⟨by rw [planarCriticalPoint_neg_one]; exact h1_lt_M, hM_lt_xs⟩
    (by rw [hs2, positiveEnergyOffset_apply, positiveEnergyOffset_apply, hUm, hUM])
  obtain ⟨t₀, ht₀⟩ := exists_shift_eq_asymmPeriodicSol hμq hq0 hε hs0 hsγ hw (t₁ := tmin)
    (by rw [hE tmin, hs2, positiveEnergyOffset_apply, planarCriticalPoint_neg_one, hUm]; ring)
    (by rw [hm_branch, hM_branch]; exact ⟨le_rfl, hmM.le⟩)
  have hper_eq := (isLeastPosPeriod_asymmPeriodicSol hμq hq0 hε hs0 hsγ).shift t₀
  rw [show (fun t ↦ asymmPeriodicSol (planarPotentialU (-1) (-1) k)
    (planarPotentialU (-1) (-1) k (planarCriticalPoint (-1) k) + s ^ 2)
    (lowerTurningBranch (-1) (-1) k s) (upperTurningBranch (-1) (-1) k s) (t + t₀)) = w
    from funext fun t ↦ (ht₀ t).symm] at hper_eq
  rw [planarCriticalPoint_neg_one] at ht₀
  exact ⟨s, ⟨hs0, hsγ⟩, hper_eq, t₀, ht₀⟩

/-- Complete classification of positive non-constant periodic solutions of `-φ'' + φ - φ ^ k = 0`
(`1 < k`): every such solution has energy `B ∈ (powerWaveMinEnergy k, 0)`, least positive period
`posPeriodMap k B`, is a time shift of `posPeriodicProfile k B`, and its derivative has exactly
`2` zeros on `[0, L)`. -/
theorem posPeriodic_classification {k P : ℝ} {φ : ℝ → ℝ} (hk : 1 < k) (hsol : IsPowerWaveSol k φ)
    (hpos : ∀ x : ℝ, 0 < φ x) (hP : 0 < P) (hper : Function.Periodic φ P)
    (hne : ∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) :
    let B := powerWaveEnergy k (φ 0) (deriv φ 0)
    B ∈ Set.Ioo (powerWaveMinEnergy k) 0 ∧
      IsLeastPosPeriod (posPeriodMap k B) φ ∧
      (∃ x₀ : ℝ, ∀ x : ℝ, φ x = posPeriodicProfile k B (x + x₀)) ∧
      (∀ L : ℝ, IsLeastPosPeriod L φ →
        L = posPeriodMap k B ∧ {x ∈ Set.Ico 0 L | deriv φ x = 0}.ncard = 2) := by
  have hang := (isPowerWaveSol_iff_isAngularODESol_of_pos hk hpos).mp hsol
  obtain ⟨s, hs, hTs, x₀, hx₀⟩ := periodic_pos_classification_aux hk hang hpos hne hP hper
  dsimp only; set B := powerWaveEnergy k (φ 0) (deriv φ 0)
  have hE0 : planarEnergyE (-1) (-1) k (φ 0) (deriv φ 0) =
      planarPotentialU (-1) (-1) k 1 + s ^ 2 := by
    let p : ℝ → ℝ := asymmPeriodicSol (planarPotentialU (-1) (-1) k)
      (planarPotentialU (-1) (-1) k 1 + s ^ 2)
      (lowerTurningBranch (-1) (-1) k s) (upperTurningBranch (-1) (-1) k s)
    have hE := planarEnergyE_asymmPeriodicSol (mu_one_sub_pos hk) (zero_lt_one.trans hk)
      eps_neg_one_abs hs.1 hs.2 x₀
    rw [planarCriticalPoint_neg_one] at hE
    have hval : p x₀ = φ 0 := by have h0 := hx₀ 0; rw [zero_add] at h0; exact h0.symm
    have hder : deriv p x₀ = deriv φ 0 := by
      rw [show φ = fun t ↦ p (t + x₀) from funext hx₀, deriv_comp_add_const, zero_add]
    change planarEnergyE (-1) (-1) k (p x₀) (deriv p x₀) = planarPotentialU (-1) (-1) k 1 + s ^ 2
      at hE
    rwa [hval, hder] at hE
  have h2B : 2 * B = planarPotentialU (-1) (-1) k 1 + s ^ 2 := by
    rw [← hE0]; exact two_mul_powerWaveEnergy_eq_planarEnergyE_of_nonneg (by linarith) (hpos 0).le
  have hB_mem : B ∈ Ioo (powerWaveMinEnergy k) 0 := by
    have hU1 := planarPotentialU_at_one_lt_one k hk
    have hsqγ := sq_planarThresholdGamma_powerWave hk
    have hs2_lt : s ^ 2 < planarThresholdGamma (-1) (-1) k ^ 2 :=
      pow_lt_pow_left₀ hs.2 hs.1.le two_ne_zero
    exact ⟨by linarith [sq_pos_of_pos hs.1], by linarith⟩
  have hs_eq : posOrbitParamS k B = s := by
    rw [posOrbitParamS_apply, show 2 * B - planarPotentialU (-1) (-1) k 1 = s ^ 2 by linarith,
      Real.sqrt_sq hs.1.le]
  have hprof_eq : ∀ x, posPeriodicProfile k B x = asymmPeriodicSol (planarPotentialU (-1) (-1) k)
      (planarPotentialU (-1) (-1) k 1 + s ^ 2)
      (lowerTurningBranch (-1) (-1) k s) (upperTurningBranch (-1) (-1) k s) x := fun x ↦ by
    rw [posPeriodicProfile_apply, posLowerTurning_apply, posUpperTurning_apply, hs_eq]
  have hper_B : IsLeastPosPeriod (posPeriodMap k B) φ := by
    rw [posPeriodMap_apply, hs_eq]; exact hTs
  have hx₀' : ∀ x, φ x = posPeriodicProfile k B (x + x₀) := fun x ↦ by rw [hx₀ x, hprof_eq]
  refine ⟨hB_mem, hper_B, ⟨x₀, hx₀'⟩, fun L hL ↦ ?_⟩
  have hLeq := hL.eq_of_isLeastPosPeriod hper_B; subst hLeq
  refine ⟨rfl, ?_⟩
  rw [ncard_deriv_eq_zero_shift hper_B.pos
    (isLeastPosPeriod_posPeriodicProfile hk hB_mem).periodic hx₀']
  exact (deriv_posPeriodicProfile_eq_zero_iff hk hB_mem).2

/-- Asymptotic limit of the positive-orbit period as `B → powerWaveMinEnergy k` from above:
`L(B) → 2π / √(k - 1)`. -/
theorem tendsto_posPeriodMap_minEnergy {k : ℝ} (hk : 1 < k) :
    Tendsto (posPeriodMap k) (𝓝[>] (powerWaveMinEnergy k))
      (𝓝 (2 * Real.pi / Real.sqrt (k - 1))) := by
  have hT := tendsto_positiveOrbitTimeMap_zero_of_neg_one_one_lt (μ := -1) (q := k) (by norm_num) hk
  rw [show -(-1 : ℝ) * (k - 1) = k - 1 by ring] at hT
  exact hT.comp (tendsto_posOrbitParamS_minEnergy hk)

/-- Asymptotic blow-up of the positive-orbit period as `B → 0⁻`: `L(B) → +∞`. -/
theorem tendsto_posPeriodMap_zero {k : ℝ} (hk : 1 < k) :
    Tendsto (posPeriodMap k) (𝓝[<] 0) atTop :=
  (tendsto_positiveOrbitTimeMap_gamma_of_neg_one_one_lt (μ := -1) (q := k) (by norm_num) hk).comp
    (tendsto_posOrbitParamS_zero hk)

/-- Exact image of `posPeriodMap k` on `(powerWaveMinEnergy k, 0)`: `(2π / √(k - 1), +∞)`. -/
theorem image_posPeriodMap {k : ℝ} (hk : 1 < k) :
    posPeriodMap k '' Set.Ioo (powerWaveMinEnergy k) 0 =
      Set.Ioi (2 * Real.pi / Real.sqrt (k - 1)) := by
  have himg_s : posOrbitParamS k '' Ioo (powerWaveMinEnergy k) 0 =
      Ioo 0 (planarThresholdGamma (-1) (-1) k) := by
    ext s; constructor
    · rintro ⟨B, hB, rfl⟩; exact posOrbitParamS_mem_Ioo hk hB
    · intro hs
      let B := (s ^ 2 + planarPotentialU (-1) (-1) k 1) / 2
      have hU1 := planarPotentialU_at_one_lt_one k hk
      have hsqγ := sq_planarThresholdGamma_powerWave hk
      have hs2_lt : s ^ 2 < planarThresholdGamma (-1) (-1) k ^ 2 :=
        pow_lt_pow_left₀ hs.2 hs.1.le two_ne_zero
      have hB_eq : B = (s ^ 2 + planarPotentialU (-1) (-1) k 1) / 2 := rfl
      refine ⟨B, ⟨by rw [hB_eq, hU1]; linarith [sq_pos_of_pos hs.1],
        by rw [hB_eq, hU1]; linarith⟩, ?_⟩
      rw [posOrbitParamS_apply, show 2 * B - planarPotentialU (-1) (-1) k 1 = s ^ 2 by
        rw [hB_eq]; ring, Real.sqrt_sq hs.1.le]
  rw [posPeriodMap_def, show (fun B ↦ positiveOrbitTimeMap (-1) (-1) k (posOrbitParamS k B)) =
      positiveOrbitTimeMap (-1) (-1) k ∘ posOrbitParamS k from rfl, image_comp, himg_s]
  simpa [show -(-1 : ℝ) * (k - 1) = k - 1 by ring] using
    image_positiveOrbitTimeMap_of_neg_one_one_lt (μ := -1) (q := k) (by norm_num) hk

/-- **Erratum 1 counterexample (limit discrepancy)**: at `k = 5`, `powerWaveMinEnergy 5 = -1 / 3`
and `posPeriodMap 5 B → π` as `B → (-1 / 3)⁺`, refuting the Section 2 assertion that the
limiting period is `2π`. -/
theorem erratum1_posPeriodMap_limit_five_ne_two_pi :
    Tendsto (posPeriodMap 5) (𝓝[>] (-1 / 3 : ℝ)) (𝓝 Real.pi) ∧ Real.pi ≠ 2 * Real.pi := by
  have hmin : powerWaveMinEnergy 5 = (-1 / 3 : ℝ) := by rw [powerWaveMinEnergy_apply]; norm_num
  have hlim := tendsto_posPeriodMap_minEnergy (k := 5) (by norm_num)
  rw [hmin, show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show 2 * Real.pi / 2 = Real.pi by ring] at hlim
  exact ⟨hlim, by linarith [Real.pi_pos]⟩

/-- **Erratum 1 counterexample (sub-`2π` positive periodic orbit)**: at `k = 5`, there exists a
strictly positive non-constant classical solution of `-φ'' + φ - φ ^ 5 = 0` whose least positive
period is `3 * π / 2 < 2 * π`. -/
theorem erratum1_exists_pos_periodic_sol_period_lt_two_pi :
    ∃ φ : ℝ → ℝ, IsPowerWaveSol 5 φ ∧ (∀ x : ℝ, 0 < φ x) ∧
      (∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) ∧ IsLeastPosPeriod (3 * Real.pi / 2) φ ∧
      3 * Real.pi / 2 < 2 * Real.pi := by
  have himg := image_posPeriodMap (k := 5) (by norm_num)
  have hsqrt4 : Real.sqrt ((5 : ℝ) - 1) = 2 := by
    rw [show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmem : 3 * Real.pi / 2 ∈ Set.Ioi (2 * Real.pi / Real.sqrt ((5 : ℝ) - 1)) := by
    rw [mem_Ioi, hsqrt4]; linarith [Real.pi_pos]
  rw [← himg] at hmem; obtain ⟨B, hB, hLB⟩ := hmem
  have hper := isLeastPosPeriod_posPeriodicProfile (by norm_num : (1 : ℝ) < 5) hB
  rw [hLB] at hper
  exact ⟨posPeriodicProfile 5 B, isPowerWaveSol_posPeriodicProfile (by norm_num) hB,
    posPeriodicProfile_pos (by norm_num) hB, hper.exists_ne, hper, by linarith [Real.pi_pos]⟩

/-! ### 3. Positive Homoclinic Separatrix (`1 < k`, Section 2, line 219, `fig1.jpeg`) -/

/-- Explicit positive homoclinic separatrix
`φ̃(x) = ((k + 1) / 2) ^ (1 / (k - 1)) * Real.cosh ((k - 1) / 2 * x) ^ (-2 / (k - 1))`
for `-φ'' + φ - φ^k = 0` (`1 < k`), connecting `(0, 0)` back to `(0, 0)` around `(1, 0)`
(`monot-per-map3-ip.tex`, line 219; `fig1.jpeg`). -/
noncomputable def homoclinicWave (k x : ℝ) : ℝ :=
  ((k + 1) / 2) ^ (1 / (k - 1)) * Real.cosh ((k - 1) / 2 * x) ^ (-2 / (k - 1))

theorem homoclinicWave_def (k : ℝ) :
    homoclinicWave k = fun x ↦
      ((k + 1) / 2) ^ (1 / (k - 1)) * Real.cosh ((k - 1) / 2 * x) ^ (-2 / (k - 1)) := by
  unfold homoclinicWave; rfl

@[simp, grind =]
theorem homoclinicWave_apply (k x : ℝ) :
    homoclinicWave k x =
      ((k + 1) / 2) ^ (1 / (k - 1)) * Real.cosh ((k - 1) / 2 * x) ^ (-2 / (k - 1)) := by
  unfold homoclinicWave; rfl

/-- `homoclinicWave k` is strictly positive everywhere on `ℝ` for `1 < k`. -/
theorem homoclinicWave_pos {k : ℝ} (hk : 1 < k) (x : ℝ) : 0 < homoclinicWave k x := by
  rw [homoclinicWave_apply]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (Real.cosh_pos _) _)

/-- Evenness of the homoclinic separatrix: `homoclinicWave k (-x) = homoclinicWave k x`. -/
theorem homoclinicWave_even (k x : ℝ) : homoclinicWave k (-x) = homoclinicWave k x := by
  simp only [homoclinicWave_apply, mul_neg, Real.cosh_neg]

/-- Peak amplitude at `x = 0`: `homoclinicWave k 0 = planarZeroIntercept (-1) k`. -/
theorem homoclinicWave_zero_eq (k : ℝ) :
    homoclinicWave k 0 = planarZeroIntercept (-1) k := by
  rw [homoclinicWave_apply, mul_zero, Real.cosh_zero, Real.one_rpow, mul_one,
    planarZeroIntercept_apply]
  norm_num

/-- `homoclinicWave k` is `C^∞` on `ℝ` (`ContDiff ℝ ∞`). -/
theorem contDiff_homoclinicWave (k : ℝ) : ContDiff ℝ ∞ (homoclinicWave k) := by
  rw [homoclinicWave_def]
  refine contDiff_const.mul ?_
  rw [contDiff_iff_contDiffAt]
  intro x
  have hc : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cosh ((k - 1) / 2 * t)) :=
    (Real.contDiff_cosh (n := ∞)).comp (contDiff_const.mul contDiff_id)
  exact hc.contDiffAt.rpow_const_of_ne (Real.cosh_pos _).ne'

private lemma real_sinh_div_cosh (u : ℝ) : Real.sinh u / Real.cosh u = Real.tanh u := by
  have h := congrFun Real.logDeriv_cosh u
  rw [logDeriv_apply, (Real.hasDerivAt_cosh u).deriv] at h
  exact h

private lemma real_tanh_sq (u : ℝ) : Real.tanh u ^ 2 = 1 - (Real.cosh u ^ 2)⁻¹ := by
  rw [← real_sinh_div_cosh, div_pow]
  have hsq : Real.sinh u ^ 2 = Real.cosh u ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  have hne : Real.cosh u ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos u).ne'
  rw [hsq]
  field_simp [hne]

/-- First derivative formula `d/dx (homoclinicWave k) = -homoclinicWave k x * tanh ((k - 1)/2 * x)`
for `1 < k`. -/
theorem hasDerivAt_homoclinicWave {k : ℝ} (hk : 1 < k) (x : ℝ) :
    HasDerivAt (homoclinicWave k)
      (-homoclinicWave k x * Real.tanh ((k - 1) / 2 * x)) x := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk.ne'
  have hcpos : 0 < Real.cosh ((k - 1) / 2 * x) := Real.cosh_pos _
  have harg : HasDerivAt (fun t : ℝ ↦ (k - 1) / 2 * t) ((k - 1) / 2) x := by
    simpa using (hasDerivAt_id x).const_mul ((k - 1) / 2)
  have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh ((k - 1) / 2 * t))
      (Real.sinh ((k - 1) / 2 * x) * ((k - 1) / 2)) x :=
    (Real.hasDerivAt_cosh _).comp x harg
  have hrpow : HasDerivAt (fun t : ℝ ↦ Real.cosh ((k - 1) / 2 * t) ^ (-2 / (k - 1)))
      (Real.sinh ((k - 1) / 2 * x) * ((k - 1) / 2) * (-2 / (k - 1)) *
        Real.cosh ((k - 1) / 2 * x) ^ (-2 / (k - 1) - 1)) x :=
    hcosh.rpow_const (Or.inl hcpos.ne')
  have hmul : HasDerivAt (homoclinicWave k)
      (((k + 1) / 2) ^ (1 / (k - 1)) *
        (Real.sinh ((k - 1) / 2 * x) * ((k - 1) / 2) * (-2 / (k - 1)) *
          Real.cosh ((k - 1) / 2 * x) ^ (-2 / (k - 1) - 1))) x := by
    rw [homoclinicWave_def]
    exact hrpow.const_mul _
  refine hmul.congr_deriv ?_
  rw [Real.rpow_sub_one hcpos.ne', homoclinicWave_apply, ← real_sinh_div_cosh]
  field_simp [hk1, hcpos.ne']

private lemma homoclinicWave_rpow_sub_one {k : ℝ} (hk : 1 < k) (x : ℝ) :
    homoclinicWave k x ^ (k - 1) = (k + 1) / 2 * (Real.cosh ((k - 1) / 2 * x) ^ 2)⁻¹ := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk.ne'
  have hcpos : 0 < Real.cosh ((k - 1) / 2 * x) := Real.cosh_pos _
  have h1 : 0 ≤ ((k + 1) / 2) ^ (1 / (k - 1)) :=
    (Real.rpow_pos_of_pos (by linarith) _).le
  have h2 : 0 ≤ Real.cosh ((k - 1) / 2 * x) ^ (-2 / (k - 1)) :=
    (Real.rpow_pos_of_pos hcpos _).le
  rw [homoclinicWave_apply, Real.mul_rpow h1 h2,
    ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (k + 1) / 2),
    ← Real.rpow_mul hcpos.le,
    show 1 / (k - 1) * (k - 1) = 1 by field_simp [hk1],
    show -2 / (k - 1) * (k - 1) = (-2 : ℝ) by field_simp [hk1],
    Real.rpow_one, Real.rpow_neg hcpos.le, Real.rpow_two]

/-- `homoclinicWave k` is a global classical solution of `-φ'' + φ - φ^k = 0` (`1 < k`). -/
theorem isPowerWaveSol_homoclinicWave {k : ℝ} (hk : 1 < k) :
    IsPowerWaveSol k (homoclinicWave k) := by
  refine ⟨(contDiff_homoclinicWave k).of_le (by norm_num), fun x ↦ ?_⟩
  have hd_fn : deriv (homoclinicWave k) =
      fun t ↦ -homoclinicWave k t * Real.tanh ((k - 1) / 2 * t) :=
    funext fun t ↦ (hasDerivAt_homoclinicWave hk t).deriv
  have hd1 : HasDerivAt (fun t ↦ -homoclinicWave k t)
      (-(-homoclinicWave k x * Real.tanh ((k - 1) / 2 * x))) x :=
    (hasDerivAt_homoclinicWave hk x).neg
  have hd2 : HasDerivAt (fun t ↦ Real.tanh ((k - 1) / 2 * t))
      (1 / Real.cosh ((k - 1) / 2 * x) ^ 2 * ((k - 1) / 2)) x :=
    (Real.hasDerivAt_tanh _).comp x (by simpa using (hasDerivAt_id x).const_mul ((k - 1) / 2))
  have hdd : iteratedDeriv 2 (homoclinicWave k) x =
      (-(-homoclinicWave k x * Real.tanh ((k - 1) / 2 * x))) * Real.tanh ((k - 1) / 2 * x) +
        (-homoclinicWave k x) * (1 / Real.cosh ((k - 1) / 2 * x) ^ 2 * ((k - 1) / 2)) := by
    rw [iteratedDeriv_two_eq_deriv_deriv, hd_fn]
    exact (hd1.mul hd2).deriv
  have hpowk : homoclinicWave k x ^ k = homoclinicWave k x * homoclinicWave k x ^ (k - 1) := by
    have h1 := Real.rpow_add_one (homoclinicWave_pos hk x).ne' (k - 1)
    rw [sub_add_cancel] at h1
    rw [h1, mul_comm]
  rw [hdd, hpowk, homoclinicWave_rpow_sub_one hk x,
    show (-(-homoclinicWave k x * Real.tanh ((k - 1) / 2 * x))) * Real.tanh ((k - 1) / 2 * x) =
      homoclinicWave k x * Real.tanh ((k - 1) / 2 * x) ^ 2 by ring, real_tanh_sq]
  ring

/-- The homoclinic separatrix lies on the zero-energy level `ℰ(φ̃, φ̃') = 0` (`1 < k`). -/
theorem powerWaveEnergy_homoclinicWave {k : ℝ} (hk : 1 < k) (x : ℝ) :
    powerWaveEnergy k (homoclinicWave k x) (deriv (homoclinicWave k) x) = 0 := by
  have hd : deriv (homoclinicWave k) x = -homoclinicWave k x * Real.tanh ((k - 1) / 2 * x) :=
    (hasDerivAt_homoclinicWave hk x).deriv
  have hpow : homoclinicWave k x ^ (k + 1) =
      homoclinicWave k x ^ 2 * homoclinicWave k x ^ (k - 1) := by
    have hpos := homoclinicWave_pos hk x
    calc homoclinicWave k x ^ (k + 1)
        = homoclinicWave k x ^ ((2 : ℝ) + (k - 1)) := by ring_nf
      _ = homoclinicWave k x ^ (2 : ℝ) * homoclinicWave k x ^ (k - 1) :=
            Real.rpow_add hpos 2 (k - 1)
      _ = homoclinicWave k x ^ 2 * homoclinicWave k x ^ (k - 1) := by rw [Real.rpow_two]
  have hk1 : k + 1 ≠ 0 := by linarith
  rw [powerWaveEnergy_apply, hd, mul_pow, neg_sq, hpow, homoclinicWave_rpow_sub_one hk x,
    real_tanh_sq]
  field_simp [hk1]
  ring

private lemma homoclinicWave_iteratedDeriv_factor {k : ℝ} (hk : 1 < k) (n : ℕ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x : ℝ,
      iteratedDeriv n (homoclinicWave k) x =
        homoclinicWave k x * g (Real.tanh ((k - 1) / 2 * x)) := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ 1, contDiff_const, fun x ↦ by simp⟩
  | succ n ih =>
    obtain ⟨g, hg_cd, hg_eq⟩ := ih
    let α : ℝ := (k - 1) / 2
    let g' : ℝ → ℝ := fun t ↦ -t * g t + α * (1 - t ^ 2) * deriv g t
    have hg'_cd : ContDiff ℝ ∞ g' := by
      have hd_cd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg_cd).2
      exact ((contDiff_id.neg.mul hg_cd).add
        ((contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))).mul hd_cd))
    refine ⟨g', hg'_cd, fun x ↦ ?_⟩
    have hfun : iteratedDeriv n (homoclinicWave k) =
        fun t ↦ homoclinicWave k t * g (Real.tanh (α * t)) := funext hg_eq
    have hderiv_tanh : HasDerivAt (fun t : ℝ ↦ Real.tanh (α * t))
        (α * (1 - Real.tanh (α * x) ^ 2)) x := by
      have h1 := (Real.hasDerivAt_tanh (α * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul α)
      refine h1.congr_deriv ?_
      rw [real_tanh_sq (α * x)]
      ring
    have hderiv_g : HasDerivAt g (deriv g (Real.tanh (α * x))) (Real.tanh (α * x)) :=
      ((contDiff_infty_iff_deriv.mp hg_cd).1 (Real.tanh (α * x))).hasDerivAt
    have hderiv_comp : HasDerivAt (fun t ↦ g (Real.tanh (α * t)))
        (deriv g (Real.tanh (α * x)) * (α * (1 - Real.tanh (α * x) ^ 2))) x :=
      hderiv_g.comp x hderiv_tanh
    have hprod := (hasDerivAt_homoclinicWave hk x).mul hderiv_comp
    rw [iteratedDeriv_succ, hfun]
    change deriv (homoclinicWave k * fun t ↦ g (Real.tanh (α * t))) x =
      homoclinicWave k x * g' (Real.tanh (α * x))
    rw [hprod.deriv]
    dsimp only [α, g']
    ring

private lemma tendsto_homoclinicWave_atTop {k : ℝ} (hk : 1 < k) :
    Tendsto (homoclinicWave k) atTop (𝓝 0) := by
  have hω : 0 < (k - 1) / 2 := by linarith
  have harg : Tendsto (fun x : ℝ ↦ (k - 1) / 2 * x) atTop atTop :=
    Tendsto.const_mul_atTop hω tendsto_id
  have hcosh : Tendsto (fun x : ℝ ↦ Real.cosh ((k - 1) / 2 * x)) atTop atTop :=
    Real.tendsto_cosh_atTop.comp harg
  have hrpow : Tendsto (fun x : ℝ ↦ Real.cosh ((k - 1) / 2 * x) ^ (-(2 / (k - 1)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos two_pos (sub_pos.mpr hk))).comp hcosh
  have hmul := hrpow.const_mul (((k + 1) / 2) ^ (1 / (k - 1)))
  rw [mul_zero] at hmul
  refine hmul.congr fun x ↦ ?_
  rw [homoclinicWave_apply]
  congr 2; ring

private lemma tendsto_homoclinicWave_atBot {k : ℝ} (hk : 1 < k) :
    Tendsto (homoclinicWave k) atBot (𝓝 0) := by
  have h := (tendsto_homoclinicWave_atTop hk).comp tendsto_neg_atBot_atTop
  refine h.congr fun x ↦ ?_
  exact homoclinicWave_even k x

/-- Exponential decay of all derivatives of the homoclinic separatrix as `x → ±∞`:
`lim_{x → ±∞} φ̃^{(n)}(x) = 0` for every `n : ℕ` (`monot-per-map3-ip.tex`, line 219). -/
theorem tendsto_iteratedDeriv_homoclinicWave {k : ℝ} (hk : 1 < k) (n : ℕ) :
    Tendsto (iteratedDeriv n (homoclinicWave k)) atTop (𝓝 0) ∧
      Tendsto (iteratedDeriv n (homoclinicWave k)) atBot (𝓝 0) := by
  obtain ⟨g, hg_cd, hg_eq⟩ := homoclinicWave_iteratedDeriv_factor hk n
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg_cd.continuous.continuousOn
  have hle : ∀ x : ℝ, ‖iteratedDeriv n (homoclinicWave k) x‖ ≤ C * homoclinicWave k x := fun x ↦ by
    have hth : Real.tanh ((k - 1) / 2 * x) ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 : Real.tanh ((k - 1) / 2 * x) < 1 := Real.tanh_lt_one _
      have h2 : -1 < Real.tanh ((k - 1) / 2 * x) := by
        rw [← neg_lt, ← Real.tanh_neg]; exact Real.tanh_lt_one _
      exact ⟨h2.le, h1.le⟩
    rw [hg_eq x, norm_mul, Real.norm_of_nonneg (homoclinicWave_pos hk x).le, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _ hth) (homoclinicWave_pos hk x).le
  have hlim_top : Tendsto (fun x ↦ C * homoclinicWave k x) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_homoclinicWave_atTop hk).const_mul C
  have hlim_bot : Tendsto (fun x ↦ C * homoclinicWave k x) atBot (𝓝 0) := by
    simpa [mul_zero] using (tendsto_homoclinicWave_atBot hk).const_mul C
  exact ⟨squeeze_zero_norm (fun x ↦ hle x) hlim_top,
    squeeze_zero_norm (fun x ↦ hle x) hlim_bot⟩

end Papers.arxiv_2212_07561
