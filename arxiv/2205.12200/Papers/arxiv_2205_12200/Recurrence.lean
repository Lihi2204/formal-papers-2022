module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Papers.arxiv_2205_12200.BoundaryLift

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.CompactOpen
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Quasi-Periodic and Almost-Periodic Recurrence Theory for Boundary-Forced Kawahara Flows

Recurrence predicates, canonical bridges to `ODE.IsQuasiPeriodic` and `ODE.IsBohrAlmostPeriodic`,
torus-hull Dugundji extension, Bochner simultaneous almost-period lemmas, and concrete periodic
and non-periodic quasi-periodic boundary forcing witnesses for the boundary-forced Kawahara
equation on `I = (0, 1)`, following Roberto de A. Capistrano-Filho and Isadora Maria de Jesus,
*Massera's theorems for a higher order dispersive system* (`arXiv:2205.12200v1`, *Acta Applicandae
Mathematicae* 185, 5 (2023)), proved under standard Lean axioms.

## Main declarations

* `IsRationallyIndependent`, `IsOmegaQuasiPeriodicForcing`, `IsQuasiPeriodicForcing`,
  `IsOmegaQuasiPeriodicCurve`, `IsQuasiPeriodicCurve`, `IsOmegaTorusQuasiPeriodicUniform`,
  `IsOmegaQuasiPeriodicUniform`, `IsQuasiPeriodicUniform`: rational frequency independence and
  `2π`-torus quasi-periodicity predicates, together with `H²(I) → C([0, 1], ℝ)` trace bridges.
* `IsMetricAlmostPeriodic`, `isMetricAlmostPeriodic_iff_sSup`,
  `isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic`, `isQuasiPeriodicCurve_iff_isQuasiPeriodic`,
  `isQuasiPeriodicForcing_iff_isQuasiPeriodic`: metric almost periodicity and `ODE` bridges.
* `omegaQuasiPeriodicCurve_of_forcing_lipschitz`,
  `denseRange_torus_orbit_of_isRationallyIndependent`: torus-hull Dugundji lift and Kronecker
  orbit density / uniqueness.
* `exists_common_almost_period_shift`, `exists_simultaneous_almost_period_lifted`,
  `isMetricAlmostPeriodic_of_shift_controlled`: Bochner simultaneous almost periods.
* `periodicSinForcing`, `quasiPeriodicTwoFreqForcing`: concrete non-zero `ContDiffBoundedOne`
  boundary forcings witnessing periodic and genuinely non-periodic quasi-periodic inputs.

## Source correspondence

* Section 3.2 (`main.tex` L600–661): `IsRationallyIndependent`,
  `IsOmegaQuasiPeriodicUniform`, `IsOmegaQuasiPeriodicForcing`,
  `isQuasiPeriodicCurve_iff_isQuasiPeriodic`, `omegaQuasiPeriodicCurve_of_forcing_lipschitz`,
  `denseRange_torus_orbit_of_isRationallyIndependent`, `isOmegaQuasiPeriodicUniform_of_curve`.
* Section 3.3 (`main.tex` L664–748): `IsMetricAlmostPeriodic`, `isMetricAlmostPeriodic_iff_sSup`,
  `isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic`, `exists_common_almost_period_shift`,
  `exists_simultaneous_almost_period_lifted`, `isMetricAlmostPeriodic_of_shift_controlled`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Topology

namespace Papers.arxiv_2205_12200

/-! ### 1. Frequency independence, quasi-periodicity, and metric almost periodicity -/

/-- Rational linear independence of a finite real frequency tuple `ω : Fin k → ℝ`. -/
def IsRationallyIndependent {k : ℕ} (ω : Fin k → ℝ) : Prop := LinearIndependent ℚ ω
theorem isRationallyIndependent_def {k : ℕ} (ω : Fin k → ℝ) :
    IsRationallyIndependent ω = LinearIndependent ℚ ω := by rfl
@[simp] theorem isRationallyIndependent_iff {k : ℕ} {ω : Fin k → ℝ} :
    IsRationallyIndependent ω ↔ ∀ m : Fin k → ℚ, ∑ i, (m i : ℝ) * ω i = 0 → ∀ i, m i = 0 := by
  rw [isRationallyIndependent_def, Fintype.linearIndependent_iff]; simp only [Rat.smul_def]

private lemma rat_num_mul_div_den {k : ℕ} (q : Fin k → ℚ) (j : Fin k) :
    (((q j).num * ((∏ r : Fin k, (q r).den) / (q j).den : ℕ) : ℤ) : ℝ) =
      ((∏ r : Fin k, (q r).den : ℕ) : ℝ) * (q j : ℝ) := by
  let D : ℕ := ∏ r : Fin k, (q r).den
  have hdvd : (q j).den * (D / (q j).den) = D :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hq_rat : q j * ((q j).den : ℚ) = ((q j).num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den (q j)]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (q j).pos.ne')
  have hq_eq : (q j : ℝ) * ((q j).den : ℝ) = ((q j).num : ℝ) := by exact_mod_cast hq_rat
  calc (((q j).num * (D / (q j).den : ℕ) : ℤ) : ℝ)
      = ((q j).num : ℝ) * ((D / (q j).den : ℕ) : ℝ) := by push_cast; rfl
    _ = (q j : ℝ) * (((q j).den * (D / (q j).den) : ℕ) : ℝ) := by rw [← hq_eq]; push_cast; ring
    _ = (D : ℝ) * (q j : ℝ) := by rw [hdvd]; ring

theorem isRationallyIndependent_iff_int {k : ℕ} {ω : Fin k → ℝ} :
    IsRationallyIndependent ω ↔ ∀ m : Fin k → ℤ, ∑ i, (m i : ℝ) * ω i = 0 → m = 0 := by
  rw [isRationallyIndependent_iff]
  refine ⟨fun h m hm ↦ funext fun i ↦ Int.cast_eq_zero.mp <|
    h (fun j ↦ (m j : ℚ)) (by simpa only [Rat.cast_intCast] using hm) i, fun h q hq i ↦ ?_⟩
  let D : ℕ := ∏ j : Fin k, (q j).den
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (q j).pos).ne'
  let m : Fin k → ℤ := fun j ↦ (q j).num * (D / (q j).den : ℕ)
  have hsum : ∑ j, (m j : ℝ) * ω j = 0 := by
    calc ∑ j, (m j : ℝ) * ω j = ∑ j, (D : ℝ) * ((q j : ℝ) * ω j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [rat_num_mul_div_den q j, mul_assoc]
      _ = (D : ℝ) * ∑ j, (q j : ℝ) * ω j := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hq, mul_zero]
  have hDq : (D : ℝ) * (q i : ℝ) = 0 := by
    rw [← rat_num_mul_div_den q i]; exact_mod_cast congrFun (h m hsum) i
  exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hDq).resolve_left hD_ne)

/-- A scalar forcing `φ : ℝ → ℝ` is `ω`-quasi-periodic if `φ(t) = Φ(t ω)` for a continuous map
`Φ : C(Fin k → ℝ, ℝ)` that is `2π`-periodic in each coordinate. -/
def IsOmegaQuasiPeriodicForcing {k : ℕ} (ω : Fin k → ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ Φ : C(Fin k → ℝ, ℝ), (∀ v i, Φ (v + (2 * Real.pi) • Pi.single i 1) = Φ v) ∧
    ∀ t : ℝ, φ t = Φ (fun i ↦ t * ω i)
theorem isOmegaQuasiPeriodicForcing_def {k : ℕ} (ω : Fin k → ℝ) (φ : ℝ → ℝ) :
    IsOmegaQuasiPeriodicForcing ω φ = (∃ Φ : C(Fin k → ℝ, ℝ),
      (∀ v i, Φ (v + (2 * Real.pi) • Pi.single i 1) = Φ v) ∧
      ∀ t : ℝ, φ t = Φ (fun i ↦ t * ω i)) := by rfl
@[simp] theorem isOmegaQuasiPeriodicForcing_iff {k : ℕ} {ω : Fin k → ℝ} {φ : ℝ → ℝ} :
    IsOmegaQuasiPeriodicForcing ω φ ↔ ∃ Φ : C(Fin k → ℝ, ℝ),
      (∀ v i, Φ (v + (2 * Real.pi) • Pi.single i 1) = Φ v) ∧
      ∀ t : ℝ, φ t = Φ (fun i ↦ t * ω i) := by rfl

/-- Existentially quantified quasi-periodicity of `φ : ℝ → ℝ` with rationally independent basic
frequencies `ω : Fin k → ℝ`. -/
def IsQuasiPeriodicForcing (φ : ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (ω : Fin k → ℝ), IsRationallyIndependent ω ∧ IsOmegaQuasiPeriodicForcing ω φ
theorem isQuasiPeriodicForcing_def (φ : ℝ → ℝ) : IsQuasiPeriodicForcing φ =
    ∃ k ω, IsRationallyIndependent (k := k) ω ∧ IsOmegaQuasiPeriodicForcing ω φ := by rfl
@[simp] theorem isQuasiPeriodicForcing_iff {φ : ℝ → ℝ} : IsQuasiPeriodicForcing φ ↔
    ∃ k ω, IsRationallyIndependent (k := k) ω ∧ IsOmegaQuasiPeriodicForcing ω φ := by rfl

/-- A trajectory `u : ℝ → E` into a topological space `E` is `ω`-quasi-periodic if `u(t) = U(t ω)`
for a continuous map `U : C(Fin k → ℝ, E)` that is `2π`-periodic in each coordinate. -/
def IsOmegaQuasiPeriodicCurve {k : ℕ} (ω : Fin k → ℝ) {E : Type*} [TopologicalSpace E]
    (u : ℝ → E) : Prop :=
  ∃ U : C(Fin k → ℝ, E), (∀ v i, U (v + (2 * Real.pi) • Pi.single i 1) = U v) ∧
    ∀ t : ℝ, u t = U (fun i ↦ t * ω i)
theorem isOmegaQuasiPeriodicCurve_def {k : ℕ} (ω : Fin k → ℝ) {E : Type*} [TopologicalSpace E]
    (u : ℝ → E) : IsOmegaQuasiPeriodicCurve ω u = (∃ U : C(Fin k → ℝ, E),
      (∀ v i, U (v + (2 * Real.pi) • Pi.single i 1) = U v) ∧
      ∀ t : ℝ, u t = U (fun i ↦ t * ω i)) := by rfl
@[simp] theorem isOmegaQuasiPeriodicCurve_iff {k : ℕ} {ω : Fin k → ℝ}
    {E : Type*} [TopologicalSpace E] {u : ℝ → E} : IsOmegaQuasiPeriodicCurve ω u ↔
      ∃ U : C(Fin k → ℝ, E), (∀ v i, U (v + (2 * Real.pi) • Pi.single i 1) = U v) ∧
      ∀ t : ℝ, u t = U (fun i ↦ t * ω i) := by rfl
theorem isOmegaQuasiPeriodicForcing_iff_curve {k : ℕ} {ω : Fin k → ℝ} {φ : ℝ → ℝ} :
    IsOmegaQuasiPeriodicForcing ω φ ↔ IsOmegaQuasiPeriodicCurve ω φ := by rfl

/-- Existentially quantified quasi-periodicity of a trajectory `u : ℝ → E` with rationally
independent basic frequencies `ω : Fin k → ℝ`. -/
def IsQuasiPeriodicCurve {E : Type*} [TopologicalSpace E] (u : ℝ → E) : Prop :=
  ∃ (k : ℕ) (ω : Fin k → ℝ), IsRationallyIndependent ω ∧ IsOmegaQuasiPeriodicCurve ω u
theorem isQuasiPeriodicCurve_def {E : Type*} [TopologicalSpace E] (u : ℝ → E) :
    IsQuasiPeriodicCurve u =
      ∃ k ω, IsRationallyIndependent (k := k) ω ∧ IsOmegaQuasiPeriodicCurve ω u := by rfl
@[simp] theorem isQuasiPeriodicCurve_iff {E : Type*} [TopologicalSpace E] {u : ℝ → E} :
    IsQuasiPeriodicCurve u ↔
      ∃ k ω, IsRationallyIndependent (k := k) ω ∧ IsOmegaQuasiPeriodicCurve ω u := by rfl
theorem isQuasiPeriodicForcing_iff_curve {φ : ℝ → ℝ} :
    IsQuasiPeriodicForcing φ ↔ IsQuasiPeriodicCurve φ := by rfl

/-- Torus representation `f(x, t) = F(x, t ω)` uniformly on `[0, 1]` via a continuous profile
`F : C([0, 1] × ℝ^k, ℝ)` that is `2π`-periodic in each torus coordinate. -/
def IsOmegaTorusQuasiPeriodicUniform {k : ℕ} (ω : Fin k → ℝ)
    (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ) : Prop :=
  ∃ F : C(Set.Icc (0 : ℝ) 1 × (Fin k → ℝ), ℝ),
    (∀ x v i, F (x, v + (2 * Real.pi) • Pi.single i 1) = F (x, v)) ∧
    ∀ x t, f x t = F (x, fun i ↦ t * ω i)
theorem isOmegaTorusQuasiPeriodicUniform_def {k : ℕ} (ω : Fin k → ℝ)
    (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ) : IsOmegaTorusQuasiPeriodicUniform ω f =
      (∃ F : C(Set.Icc (0 : ℝ) 1 × (Fin k → ℝ), ℝ),
        (∀ x v i, F (x, v + (2 * Real.pi) • Pi.single i 1) = F (x, v)) ∧
        ∀ x t, f x t = F (x, fun i ↦ t * ω i)) := by rfl
@[simp] theorem isOmegaTorusQuasiPeriodicUniform_iff {k : ℕ} {ω : Fin k → ℝ}
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ} : IsOmegaTorusQuasiPeriodicUniform ω f ↔
      ∃ F : C(Set.Icc (0 : ℝ) 1 × (Fin k → ℝ), ℝ),
        (∀ x v i, F (x, v + (2 * Real.pi) • Pi.single i 1) = F (x, v)) ∧
        ∀ x t, f x t = F (x, fun i ↦ t * ω i) := by rfl

/-- Uniform `ω`-quasi-periodicity in `t` with respect to `x ∈ [0, 1]`, bundling rational
independence of `ω` with a continuous `2π`-periodic torus representation. -/
def IsOmegaQuasiPeriodicUniform {k : ℕ} (ω : Fin k → ℝ) (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ) : Prop :=
  IsRationallyIndependent ω ∧ IsOmegaTorusQuasiPeriodicUniform ω f
theorem isOmegaQuasiPeriodicUniform_def {k : ℕ} (ω : Fin k → ℝ)
    (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ) : IsOmegaQuasiPeriodicUniform ω f =
      (IsRationallyIndependent ω ∧ IsOmegaTorusQuasiPeriodicUniform ω f) := by rfl
@[simp] theorem isOmegaQuasiPeriodicUniform_iff {k : ℕ} {ω : Fin k → ℝ}
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ} : IsOmegaQuasiPeriodicUniform ω f ↔
      IsRationallyIndependent ω ∧ IsOmegaTorusQuasiPeriodicUniform ω f := by rfl

/-- Existentially quantified uniform quasi-periodicity in `t` with respect to `x ∈ [0, 1]`. -/
def IsQuasiPeriodicUniform (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (ω : Fin k → ℝ), IsOmegaQuasiPeriodicUniform ω f
theorem isQuasiPeriodicUniform_def (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ) :
    IsQuasiPeriodicUniform f = ∃ k ω, IsOmegaQuasiPeriodicUniform (k := k) ω f := by rfl
@[simp] theorem isQuasiPeriodicUniform_iff {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ} :
    IsQuasiPeriodicUniform f ↔ ∃ k ω, IsOmegaQuasiPeriodicUniform (k := k) ω f := by rfl

/-- Evaluating the continuous `[0, 1]` representative of an `ω`-quasi-periodic `H²(I)` curve
yields an `ω`-torus quasi-periodic profile uniformly on `[0, 1]`. -/
theorem isOmegaTorusQuasiPeriodicUniform_of_curve {k : ℕ} {ω : Fin k → ℝ} {u : ℝ → HkSpace 2}
    (hu : IsOmegaQuasiPeriodicCurve ω u) :
    IsOmegaTorusQuasiPeriodicUniform ω (fun x t ↦ iteratedRepL 0 2 (by decide) (u t) x) := by
  obtain ⟨U, hU_per, hu_eq⟩ := hu
  refine ⟨⟨fun p ↦ iteratedRepL 0 2 (by decide) (U p.2) p.1,
    continuous_eval.comp (((iteratedRepL 0 2 (by decide)).continuous.comp
      (U.continuous.comp continuous_snd)).prodMk continuous_fst)⟩,
    fun x v i ↦ congrArg (fun w ↦ iteratedRepL 0 2 (by decide) w x) (hU_per v i),
    fun x t ↦ congrArg (fun w ↦ iteratedRepL 0 2 (by decide) w x) (hu_eq t)⟩

/-- Under rational independence of `ω`, an `ω`-quasi-periodic `H²(I)` trajectory induces a
uniformly `ω`-quasi-periodic spacetime profile on `[0, 1] × ℝ`. -/
theorem isOmegaQuasiPeriodicUniform_of_curve {k : ℕ} {ω : Fin k → ℝ} {u : ℝ → HkSpace 2}
    (hω : IsRationallyIndependent ω) (hu : IsOmegaQuasiPeriodicCurve ω u) :
    IsOmegaQuasiPeriodicUniform ω (fun x t ↦ iteratedRepL 0 2 (by decide) (u t) x) :=
  ⟨hω, isOmegaTorusQuasiPeriodicUniform_of_curve hu⟩

/-- Any quasi-periodic `H²(I)` trajectory induces a uniformly quasi-periodic spacetime profile on
`[0, 1] × ℝ`. -/
theorem isQuasiPeriodicUniform_of_curve {u : ℝ → HkSpace 2} (hu : IsQuasiPeriodicCurve u) :
    IsQuasiPeriodicUniform (fun x t ↦ iteratedRepL 0 2 (by decide) (u t) x) := by
  obtain ⟨k, ω, hω, huω⟩ := hu; exact ⟨k, ω, isOmegaQuasiPeriodicUniform_of_curve hω huω⟩

/-- Metric-space Bohr almost periodicity of `f : ℝ → Y`: `f` is continuous and for every `δ > 0`
there exists `l > 0` such that every interval `[a, a + l]` contains `τ` with
`sup_{t ∈ ℝ} dist (f (t + τ)) (f t) < δ` (expressed via a uniform bound `η < δ`). -/
def IsMetricAlmostPeriodic {Y : Type*} [MetricSpace Y] (f : ℝ → Y) : Prop :=
  Continuous f ∧ ∀ δ : ℝ, 0 < δ → ∃ l : ℝ, 0 < l ∧ ∀ a : ℝ, ∃ τ ∈ Set.Icc a (a + l),
    ∃ η : ℝ, η < δ ∧ ∀ t : ℝ, dist (f (t + τ)) (f t) ≤ η
theorem isMetricAlmostPeriodic_def {Y : Type*} [MetricSpace Y] (f : ℝ → Y) :
    IsMetricAlmostPeriodic f = (Continuous f ∧ ∀ δ : ℝ, 0 < δ → ∃ l : ℝ, 0 < l ∧ ∀ a : ℝ,
      ∃ τ ∈ Set.Icc a (a + l), ∃ η : ℝ, η < δ ∧ ∀ t : ℝ, dist (f (t + τ)) (f t) ≤ η) := by rfl
@[simp] theorem isMetricAlmostPeriodic_iff {Y : Type*} [MetricSpace Y] {f : ℝ → Y} :
    IsMetricAlmostPeriodic f ↔ Continuous f ∧ ∀ δ : ℝ, 0 < δ → ∃ l : ℝ, 0 < l ∧ ∀ a : ℝ,
      ∃ τ ∈ Set.Icc a (a + l), ∃ η : ℝ, η < δ ∧ ∀ t : ℝ, dist (f (t + τ)) (f t) ≤ η := by rfl

/-- Equivalence of `IsMetricAlmostPeriodic` with the boundedness and strict supremum formulation
`⨆ t : ℝ, dist (f (t + τ)) (f t) < δ`. -/
theorem isMetricAlmostPeriodic_iff_sSup {Y : Type*} [MetricSpace Y] {f : ℝ → Y} :
    IsMetricAlmostPeriodic f ↔
      Continuous f ∧ ∀ δ : ℝ, 0 < δ → ∃ l : ℝ, 0 < l ∧ ∀ a : ℝ, ∃ τ ∈ Set.Icc a (a + l),
        BddAbove (Set.range fun t : ℝ ↦ dist (f (t + τ)) (f t)) ∧
          (⨆ t : ℝ, dist (f (t + τ)) (f t)) < δ := by
  refine and_congr_right' (forall₂_congr fun δ _ ↦ exists_congr fun l ↦
    and_congr_right' (forall_congr' fun a ↦ exists_congr fun τ ↦ and_congr_right' ?_))
  exact ⟨fun ⟨η, hηδ, hle⟩ ↦ ⟨⟨η, by rintro _ ⟨t, rfl⟩; exact hle t⟩,
      (ciSup_le hle).trans_lt hηδ⟩,
    fun ⟨hbdd, hsup⟩ ↦ ⟨⨆ t : ℝ, dist (f (t + τ)) (f t), hsup, fun t ↦ le_ciSup hbdd t⟩⟩

/-! ### 2. Canonical equivalences with `ODE.IsBohrAlmostPeriodic` and `ODE.IsQuasiPeriodic` -/

/-- On any normed additive group, `IsMetricAlmostPeriodic` coincides with
`ODE.IsBohrAlmostPeriodic`. -/
theorem isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} : IsMetricAlmostPeriodic f ↔ ODE.IsBohrAlmostPeriodic f := by
  rw [isMetricAlmostPeriodic_iff, ODE.isBohrAlmostPeriodic_iff]
  refine and_congr_right' ⟨fun h ε hε ↦ ?_, fun h δ hδ ↦ ?_⟩
  · obtain ⟨l, hl, hτ⟩ := h ε hε; refine ⟨l, hl, fun a ↦ ?_⟩
    obtain ⟨τ, hτ_mem, η, hηε, hdist⟩ := hτ a
    exact ⟨τ, hτ_mem, fun t ↦ by rw [← dist_eq_norm]; exact (hdist t).trans hηε.le⟩
  · obtain ⟨L, hL, hτ⟩ := h (δ / 2) (half_pos hδ); refine ⟨L, hL, fun a ↦ ?_⟩
    obtain ⟨τ, hτ_mem, hnorm⟩ := hτ a
    exact ⟨τ, hτ_mem, δ / 2, half_lt_self hδ, fun t ↦ by rw [dist_eq_norm]; exact hnorm t⟩

private lemma periodic_one_int_shift {E : Type*} {m : ℕ} {G : (Fin m → ℝ) → E}
    (hG : ∀ (x : Fin m → ℝ) (j : Fin m), G (x + Pi.single j 1) = G x)
    (x : Fin m → ℝ) (n : Fin m → ℤ) : G (fun j ↦ x j + (n j : ℝ)) = G x := by
  have hcoord (y : Fin m → ℝ) (j : Fin m) (z : ℤ) : G (y + Pi.single j (z : ℝ)) = G y := by
    induction z using Int.induction_on with
    | zero => simp
    | succ a ih =>
      rw [show y + Pi.single j (((a : ℤ) + 1 : ℤ) : ℝ) =
        (y + Pi.single j ((a : ℤ) : ℝ)) + Pi.single j 1 by
          ext r; by_cases hr : r = j <;> simp [hr, add_assoc], hG, ih]
    | pred a ih =>
      rw [← ih, ← hG (y + Pi.single j _) j]; congr 1; ext r; by_cases hr : r = j
      · subst hr; push_cast; simp only [Pi.add_apply, Pi.single_eq_same]; ring
      · simp [hr]
  have hsum : ∀ (s : Finset (Fin m)) (y : Fin m → ℝ),
      G (y + ∑ j ∈ s, Pi.single j (n j : ℝ)) = G y := fun s ↦ by
    classical
    refine Finset.induction_on s (fun _ ↦ by simp) fun a s ha ih y ↦ ?_
    rw [Finset.sum_insert ha, ← add_assoc, add_right_comm, hcoord, ih]
  rw [show (fun j ↦ x j + (n j : ℝ)) = x + ∑ j ∈ Finset.univ, Pi.single j (n j : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply], hsum]

private lemma exists_ratIndep_int_basis : ∀ (m : ℕ) (ν : Fin m → ℝ),
    ∃ (k : ℕ) (μ : Fin k → ℝ) (P : Fin m → Fin k → ℤ),
      IsRationallyIndependent μ ∧ ∀ j : Fin m, ν j = ∑ i : Fin k, (P j i : ℝ) * μ i
  | 0, _ => ⟨0, Fin.elim0, Fin.elim0, linearIndependent_empty_type, fun j ↦ Fin.elim0 j⟩
  | m + 1, ν => by
      classical
      obtain ⟨k, μ, P₀, hμ, hP₀⟩ := exists_ratIndep_int_basis m (fun j ↦ ν j.castSucc)
      let x : ℝ := ν (Fin.last m)
      by_cases hx : ∃ q : Fin k → ℚ, x = ∑ i : Fin k, (q i : ℝ) * μ i
      · obtain ⟨q, hq⟩ := hx
        let D : ℕ := ∏ i : Fin k, (q i).den
        have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ (q i).pos).ne'
        let μ' : Fin k → ℝ := fun i ↦ μ i / (D : ℝ)
        have hμ' : IsRationallyIndependent μ' := isRationallyIndependent_iff.mpr fun r hr ↦
          isRationallyIndependent_iff.mp hμ r <| by
            have hmul : (D : ℝ) * ∑ i, (r i : ℝ) * μ' i = 0 := by rw [hr, mul_zero]
            rw [Finset.mul_sum] at hmul
            exact (Finset.sum_congr rfl fun i _ ↦ by dsimp [μ']; field_simp [hD_ne]).trans hmul
        let plast : Fin k → ℤ := fun i ↦ (q i).num * (D / (q i).den : ℕ)
        let P : Fin (m + 1) → Fin k → ℤ := Fin.lastCases plast (fun j i ↦ (D : ℤ) * P₀ j i)
        refine ⟨k, μ', P, hμ', Fin.lastCases ?_ fun j ↦ ?_⟩
        · simp only [P, Fin.lastCases_last]; rw [show ν (Fin.last m) = x from rfl, hq]
          exact Finset.sum_congr rfl fun i _ ↦ by
            have hp_eq : (plast i : ℝ) = (D : ℝ) * (q i : ℝ) := rat_num_mul_div_den q i
            dsimp only [μ']; rw [hp_eq]; field_simp [hD_ne]
        · simp only [P, Fin.lastCases_castSucc, hP₀ j]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ']; push_cast; field_simp [hD_ne]
      · let μ' : Fin (k + 1) → ℝ := Fin.snoc μ x
        have hμ' : IsRationallyIndependent μ' := isRationallyIndependent_iff.mpr fun r hr ↦ by
          rw [Fin.sum_univ_castSucc] at hr; simp only [μ', Fin.snoc_castSucc, Fin.snoc_last] at hr
          have hrlast : r (Fin.last k) = 0 := by
            by_contra hne
            have hne_real : (r (Fin.last k) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
            refine hx ⟨fun i ↦ -r i.castSucc / r (Fin.last k), ?_⟩
            have hx_eq : x = (-(∑ i : Fin k, (r i.castSucc : ℝ) * μ i)) /
                (r (Fin.last k) : ℝ) := eq_div_of_mul_eq hne_real (by linarith)
            rw [hx_eq, ← Finset.sum_neg_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
          rw [hrlast, Rat.cast_zero, zero_mul, add_zero] at hr
          exact Fin.lastCases hrlast (isRationallyIndependent_iff.mp hμ (fun i ↦ r i.castSucc) hr)
        let p_last : Fin (k + 1) → ℤ := Pi.single (M := fun _ : Fin (k + 1) ↦ ℤ) (Fin.last k) 1
        let P : Fin (m + 1) → Fin (k + 1) → ℤ := Fin.lastCases p_last (fun j ↦ Fin.snoc (P₀ j) 0)
        refine ⟨k + 1, μ', P, hμ', Fin.lastCases ?_ fun j ↦ ?_⟩
        · simp only [P, p_last, Fin.lastCases_last, Fin.sum_univ_castSucc, Pi.single_eq_same,
            μ', Fin.snoc_last, Int.cast_one, one_mul]
          have hzero : ∑ i : Fin k,
              ((Pi.single (M := fun _ : Fin (k + 1) ↦ ℤ) (Fin.last k) 1 i.castSucc : ℤ) : ℝ) *
                μ' i.castSucc = 0 := Finset.sum_eq_zero fun i _ ↦ by
            rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), Int.cast_zero, zero_mul]
          rw [hzero, zero_add]
        · simp only [P, Fin.lastCases_castSucc, Fin.sum_univ_castSucc, μ',
            Fin.snoc_castSucc, Fin.snoc_last, Int.cast_zero, zero_mul, add_zero]; exact hP₀ j

/-- Equivalence between `IsQuasiPeriodicCurve` (`2π`-periodic torus with rationally independent
frequencies) and `ODE.IsQuasiPeriodic` (`1`-periodic torus with arbitrary finite frequencies). -/
theorem isQuasiPeriodicCurve_iff_isQuasiPeriodic {E : Type*} [TopologicalSpace E] {u : ℝ → E} :
    IsQuasiPeriodicCurve u ↔ ODE.IsQuasiPeriodic u := by
  rw [ODE.isQuasiPeriodic_iff]; have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  constructor
  · rintro ⟨k, ω, _, U, hU_per, hu_eq⟩
    refine ⟨k, fun i ↦ ω i / (2 * Real.pi), fun x ↦ U (fun i ↦ (2 * Real.pi) * x i),
      U.continuous.comp (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)),
      fun x i ↦ ?_, fun t ↦ ?_⟩
    · dsimp only
      have hshift : (fun j ↦ (2 * Real.pi) * (x + Pi.single (M := fun _ : Fin k ↦ ℝ) i 1) j) =
          (fun j ↦ (2 * Real.pi) * x j) + (2 * Real.pi) • Pi.single i 1 := by
        ext j; by_cases hj : j = i <;> simp [hj, mul_add]
      rw [hshift, hU_per]
    · rw [hu_eq t]; congr 1; ext i; field_simp [h2pi]
  · rintro ⟨m, ν, G, hG_cont, hG_per, hu_eq⟩
    obtain ⟨k, μ, P, hμ, hν⟩ := exists_ratIndep_int_basis m ν
    let ω : Fin k → ℝ := fun i ↦ (2 * Real.pi) * μ i
    have hω : IsRationallyIndependent ω := isRationallyIndependent_iff.mpr fun q hq ↦
      isRationallyIndependent_iff.mp hμ q <| by
        have hmul : (2 * Real.pi) * ∑ i, (q i : ℝ) * μ i = 0 := by
          rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun i _ ↦ by dsimp [ω]; ring).trans hq
        exact (mul_eq_zero.mp hmul).resolve_left h2pi
    let U : C(Fin k → ℝ, E) := ⟨fun v ↦ G (fun j ↦ ∑ i, (P j i : ℝ) * (v i / (2 * Real.pi))),
      hG_cont.comp (continuous_pi fun j ↦ by fun_prop)⟩
    refine ⟨k, ω, hω, U, fun v i₀ ↦ ?_, fun t ↦ ?_⟩
    · change G (fun j ↦ ∑ i, (P j i : ℝ) *
          ((v + (2 * Real.pi) • Pi.single (M := fun _ : Fin k ↦ ℝ) i₀ 1) i / (2 * Real.pi))) =
        G (fun j ↦ ∑ i, (P j i : ℝ) * (v i / (2 * Real.pi)))
      have harg : (fun j ↦ ∑ i, (P j i : ℝ) *
          ((v + (2 * Real.pi) • Pi.single (M := fun _ : Fin k ↦ ℝ) i₀ 1) i / (2 * Real.pi))) =
          fun j ↦ (∑ i, (P j i : ℝ) * (v i / (2 * Real.pi))) + (P j i₀ : ℝ) := by
        ext j
        have hterm (i : Fin k) : (P j i : ℝ) *
            ((v + (2 * Real.pi) • Pi.single (M := fun _ : Fin k ↦ ℝ) i₀ 1) i / (2 * Real.pi)) =
              (P j i : ℝ) * (v i / (2 * Real.pi)) + if i = i₀ then (P j i₀ : ℝ) else 0 := by
          by_cases hi : i = i₀
          · subst hi; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
              mul_one, ↓reduceIte]; field_simp [h2pi]
          · simp [hi]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [harg, periodic_one_int_shift hG_per]
    · rw [hu_eq t]; dsimp only [U]; congr 1; ext j; rw [hν j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [ω]; field_simp [h2pi]

/-- Scalar specialization: `IsQuasiPeriodicForcing φ` is equivalent to `ODE.IsQuasiPeriodic φ`. -/
theorem isQuasiPeriodicForcing_iff_isQuasiPeriodic {φ : ℝ → ℝ} :
    IsQuasiPeriodicForcing φ ↔ ODE.IsQuasiPeriodic φ :=
  isQuasiPeriodicForcing_iff_curve.trans isQuasiPeriodicCurve_iff_isQuasiPeriodic

/-! ### 3. Torus hull Dugundji extension and Kronecker orbit density -/

private local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private abbrev TwoPiTorus (k : ℕ) : Type := Fin k → AddCircle (2 * Real.pi)
private def toTwoPiTorus (k : ℕ) (v : Fin k → ℝ) : TwoPiTorus k :=
  fun i ↦ (v i : AddCircle (2 * Real.pi))
private theorem isOpenQuotientMap_toTwoPiTorus (k : ℕ) : IsOpenQuotientMap (toTwoPiTorus k) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

private lemma periodic_twoPi_int_shift {E : Type*} {k : ℕ} {F : (Fin k → ℝ) → E}
    (hF : ∀ (v : Fin k → ℝ) (i : Fin k), F (v + (2 * Real.pi) • Pi.single i 1) = F v)
    (v : Fin k → ℝ) (n : Fin k → ℤ) : F (fun i ↦ v i + (n i : ℝ) * (2 * Real.pi)) = F v := by
  let G : (Fin k → ℝ) → E := fun x ↦ F (fun i ↦ (2 * Real.pi) * x i)
  have hG : ∀ (x : Fin k → ℝ) (i : Fin k), G (x + Pi.single i 1) = G x := fun x i ↦ by
    dsimp only [G]
    have hshift : (fun j ↦ (2 * Real.pi) * (x + Pi.single (M := fun _ : Fin k ↦ ℝ) i 1) j) =
        (fun j ↦ (2 * Real.pi) * x j) + (2 * Real.pi) • Pi.single i 1 := by
      ext j; by_cases hj : j = i <;> simp [hj, mul_add]
    rw [hshift, hF]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have h1 := periodic_one_int_shift hG (fun i ↦ v i / (2 * Real.pi)) n
  dsimp only [G] at h1; convert h1 using 2 <;> ext i <;> field_simp [h2pi]

private lemma quotient_out_twoPi_eq {E : Type*} {k : ℕ} (F : (Fin k → ℝ) → E)
    (hF : ∀ (v : Fin k → ℝ) (i : Fin k), F (v + (2 * Real.pi) • Pi.single i 1) = F v)
    (v : Fin k → ℝ) : F (fun i ↦ Quotient.out (v i : AddCircle (2 * Real.pi))) = F v := by
  have hex (i : Fin k) : ∃ n : ℤ,
      Quotient.out (v i : AddCircle (2 * Real.pi)) = v i + (n : ℝ) * (2 * Real.pi) := by
    have hmk : ((Quotient.out (v i : AddCircle (2 * Real.pi)) : ℝ) : AddCircle (2 * Real.pi)) =
      (v i : AddCircle (2 * Real.pi)) := Quotient.out_eq _
    have hquot : ((Quotient.out (v i : AddCircle (2 * Real.pi)) - v i : ℝ) :
        AddCircle (2 * Real.pi)) = 0 := by rw [AddCircle.coe_sub (2 * Real.pi), hmk, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hquot
    exact ⟨n, by rw [zsmul_eq_mul] at hn; linarith⟩
  choose n hn using hex
  rw [show (fun i ↦ Quotient.out (v i : AddCircle (2 * Real.pi))) =
    fun i ↦ v i + (n i : ℝ) * (2 * Real.pi) from funext hn]
  exact periodic_twoPi_int_shift hF v n
private def descendToTwoPiTorus {E : Type*} [TopologicalSpace E] {k : ℕ} (F : C(Fin k → ℝ, E))
    (hF : ∀ (v : Fin k → ℝ) (i : Fin k), F (v + (2 * Real.pi) • Pi.single i 1) = F v) :
    C(TwoPiTorus k, E) :=
  ⟨fun θ ↦ F (fun i ↦ Quotient.out (θ i)),
    (isOpenQuotientMap_toTwoPiTorus k).continuous_comp_iff.mp <|
      F.continuous.congr fun v ↦ (quotient_out_twoPi_eq F hF v).symm⟩
private theorem descendToTwoPiTorus_coe {E : Type*} [TopologicalSpace E] {k : ℕ}
    (F : C(Fin k → ℝ, E))
    (hF : ∀ (v : Fin k → ℝ) (i : Fin k), F (v + (2 * Real.pi) • Pi.single i 1) = F v)
    (v : Fin k → ℝ) : descendToTwoPiTorus F hF (toTwoPiTorus k v) = F v :=
  quotient_out_twoPi_eq F hF v

/-- **Torus-hull Dugundji extension theorem**: if `φ : ℝ → ℝ` is `ω`-quasi-periodic and a
trajectory `u : ℝ → E` into a Banach space `E` is uniformly controlled by the `C_b(ℝ)`
shift-differences of `φ`, then `u` is `ω`-quasi-periodic (with the same frequency vector `ω`,
whether or not the entries of `ω` are rationally independent). -/
theorem omegaQuasiPeriodicCurve_of_forcing_lipschitz {k : ℕ} {ω : Fin k → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → ℝ} (hφ : IsOmegaQuasiPeriodicForcing ω φ) {u : ℝ → E}
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r₁ r₂ : ℝ,
      (∀ s : ℝ, |φ (s + r₁) - φ (s + r₂)| < δ) → ‖u r₁ - u r₂‖ < ε) :
    IsOmegaQuasiPeriodicCurve ω u := by
  obtain ⟨Φ, hΦ_per, hφ_eq⟩ := hφ
  let Φ_torus : C(TwoPiTorus k, ℝ) := descendToTwoPiTorus Φ hΦ_per
  have hΦ_uc : UniformContinuous Φ_torus :=
    CompactSpace.uniformContinuous_of_continuous Φ_torus.continuous
  let q : ℝ → TwoPiTorus k := fun r i ↦ ((r * ω i : ℝ) : AddCircle (2 * Real.pi))
  have hq_add : ∀ s r : ℝ, q (s + r) = q s + q r := fun s r ↦ by ext i; simp [q, add_mul]
  have hφ_torus (t : ℝ) : φ t = Φ_torus (q t) := by
    rw [hφ_eq t]; exact (descendToTwoPiTorus_coe Φ hΦ_per (fun i ↦ t * ω i)).symm
  have hu_uc (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ r₁ r₂ : ℝ,
      dist (q r₁) (q r₂) < η → ‖u r₁ - u r₂‖ < ε := by
    obtain ⟨δ, hδ, huδ⟩ := hu ε hε
    obtain ⟨η, hη, hΦη⟩ := Metric.uniformContinuous_iff.mp hΦ_uc δ hδ
    refine ⟨η, hη, fun r₁ r₂ hdist ↦ huδ r₁ r₂ fun s ↦ ?_⟩
    rw [hφ_torus (s + r₁), hφ_torus (s + r₂), hq_add, hq_add, ← Real.dist_eq]
    exact hΦη (by rw [dist_add_left]; exact hdist)
  have hu_wd (r₁ r₂ : ℝ) (hqeq : q r₁ = q r₂) : u r₁ = u r₂ := by
    apply sub_eq_zero.mp; rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    obtain ⟨η, hη, hηu⟩ := hu_uc ε hε
    rw [zero_add]; exact (hηu r₁ r₂ (by rw [hqeq, dist_self]; exact hη)).le
  let S : Set (TwoPiTorus k) := Set.range q
  let g : S → E := fun y ↦ u y.2.choose
  have hg_eq (r : ℝ) : g ⟨q r, ⟨r, rfl⟩⟩ = u r :=
    hu_wd (⟨r, rfl⟩ : q r ∈ S).choose r (⟨r, rfl⟩ : q r ∈ S).choose_spec
  have hg_uc : UniformContinuous g := Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
    obtain ⟨η, hη, hηu⟩ := hu_uc ε hε; refine ⟨η, hη, fun y₁ y₂ hy ↦ ?_⟩
    obtain ⟨r₁, hr₁⟩ := y₁.2; obtain ⟨r₂, hr₂⟩ := y₂.2
    rw [show g y₁ = u r₁ by rw [show y₁ = ⟨q r₁, ⟨r₁, rfl⟩⟩ from Subtype.ext hr₁.symm, hg_eq],
      show g y₂ = u r₂ by rw [show y₂ = ⟨q r₂, ⟨r₂, rfl⟩⟩ from Subtype.ext hr₂.symm, hg_eq],
      dist_eq_norm]
    exact hηu r₁ r₂ (by simpa only [Subtype.dist_eq, hr₁, hr₂] using hy)
  let inc : S → closure S := Set.inclusion subset_closure
  have hinc_ui : IsUniformInducing inc :=
    (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hinc_dense : DenseRange inc := fun z ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨w, hwS, hwdist⟩ := Metric.mem_closure_iff.mp z.2 ε hε
    exact ⟨inc ⟨w, hwS⟩, ⟨⟨w, hwS⟩, rfl⟩, hwdist⟩
  have hinc_di : IsDenseInducing inc := hinc_ui.isDenseInducing hinc_dense
  let U_cl : C(closure S, E) :=
    ⟨hinc_di.extend g, (uniformContinuous_uniformly_extend hinc_ui hinc_dense hg_uc).continuous⟩
  obtain ⟨U_torus, hU_ext⟩ :=
    (TopologicalSpace.isAbsoluteRetractForMetrizable_of_normedSpace E).exists_extension
      isClosed_closure U_cl
  refine ⟨U_torus.comp ⟨toTwoPiTorus k, (isOpenQuotientMap_toTwoPiTorus k).continuous⟩,
    fun v i ↦ ?_, fun t ↦ ?_⟩
  · change U_torus (toTwoPiTorus k (v + (2 * Real.pi) • Pi.single i 1)) =
      U_torus (toTwoPiTorus k v)
    congr 1; ext j; by_cases hj : j = i
    · subst hj; simp only [toTwoPiTorus, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    · simp [toTwoPiTorus, hj]
  · change _ = U_torus (q t)
    have hres := congrArg (fun f : C(closure S, E) ↦ f ⟨q t, subset_closure ⟨t, rfl⟩⟩) hU_ext
    have hcl : U_cl ⟨q t, subset_closure ⟨t, rfl⟩⟩ = u t := by
      change hinc_di.extend g (inc ⟨q t, ⟨t, rfl⟩⟩) = u t
      rw [hinc_di.extend_eq hg_uc.continuous, hg_eq]
    exact (hres.trans hcl).symm

/-- Existentially quantified corollary of `omegaQuasiPeriodicCurve_of_forcing_lipschitz`. -/
theorem isQuasiPeriodicCurve_of_forcing_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : ℝ → ℝ} (hφ : IsQuasiPeriodicForcing φ) {u : ℝ → E}
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r₁ r₂ : ℝ,
      (∀ s : ℝ, |φ (s + r₁) - φ (s + r₂)| < δ) → ‖u r₁ - u r₂‖ < ε) :
    IsQuasiPeriodicCurve u := by
  obtain ⟨k, ω, hω, hφω⟩ := hφ
  exact ⟨k, ω, hω, omegaQuasiPeriodicCurve_of_forcing_lipschitz hφω hu⟩

/-- **Kronecker torus-orbit characterization**: the linear flow `t ↦ (t ω_1, …, t ω_k)` has dense
image in `(ℝ / 2πℤ)^k` if and only if `ω` is rationally independent. -/
theorem denseRange_torus_orbit_iff {k : ℕ} {ω : Fin k → ℝ} :
    DenseRange (fun t : ℝ ↦ fun i : Fin k ↦ ((t * ω i : ℝ) : AddCircle (2 * Real.pi))) ↔
      IsRationallyIndependent ω := by
  have h := TauCeti.AddCircle.denseRange_coe_add_mul_iff
    (p := 2 * Real.pi) Real.two_pi_pos.ne' (0 : Fin k → ℝ) ω
  simp only [Pi.zero_apply, zero_add, mul_comm (ω _)] at h
  exact h.trans isRationallyIndependent_iff_int.symm

/-- **Kronecker density**: when `IsRationallyIndependent ω`, the orbit
`t ↦ (t ω_1, …, t ω_k)` is dense in `(ℝ / 2πℤ)^k`. -/
theorem denseRange_torus_orbit_of_isRationallyIndependent {k : ℕ} {ω : Fin k → ℝ}
    (hω : IsRationallyIndependent ω) :
    DenseRange (fun t : ℝ ↦ fun i : Fin k ↦ ((t * ω i : ℝ) : AddCircle (2 * Real.pi))) :=
  denseRange_torus_orbit_iff.mpr hω

/-- Uniqueness of the continuous torus hull profile under `IsRationallyIndependent ω`: any two
continuous maps on `(ℝ / 2πℤ)^k` into a Hausdorff space `E` that agree along the linear orbit
`t ↦ t ω` are identical on the entire torus. -/
theorem eq_of_torus_orbit_eq_of_isRationallyIndependent {k : ℕ} {ω : Fin k → ℝ}
    (hω : IsRationallyIndependent ω) {E : Type*} [TopologicalSpace E] [T2Space E]
    {U₁ U₂ : C(Fin k → AddCircle (2 * Real.pi), E)}
    (heq : ∀ t : ℝ, U₁ (fun i ↦ ((t * ω i : ℝ) : AddCircle (2 * Real.pi))) =
      U₂ (fun i ↦ ((t * ω i : ℝ) : AddCircle (2 * Real.pi)))) : U₁ = U₂ :=
  ContinuousMap.ext <| congrFun <|
    (denseRange_torus_orbit_of_isRationallyIndependent hω).equalizer
      U₁.continuous U₂.continuous (funext heq)

/-! ### 4. Bochner translation-hull lemmas and simultaneous almost periods -/

private def bcfShift {E : Type*} [SeminormedAddCommGroup E] (h : ℝ) (f : ℝ →ᵇ E) : ℝ →ᵇ E :=
  f.compContinuous ⟨fun t ↦ t + h, continuous_id.add continuous_const⟩
private lemma bcfShift_apply {E : Type*} [SeminormedAddCommGroup E] (h : ℝ) (f : ℝ →ᵇ E) (t : ℝ) :
    bcfShift h f t = f (t + h) := by rfl

private lemma uniformContinuous_of_isBohrAlmostPeriodic {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ODE.IsBohrAlmostPeriodic f) : UniformContinuous f := by
  obtain ⟨hf_cont, hf_rel⟩ := ODE.isBohrAlmostPeriodic_iff.mp hf
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
  obtain ⟨L, _, hrel⟩ := hf_rel (ε / 3) (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (-1 : ℝ)) (b := L + 1)).uniformContinuousOn_of_continuous
      hf_cont.continuousOn) (ε / 3) (by positivity)
  refine ⟨min δ 1, lt_min hδ one_pos, fun t₁ t₂ ht ↦ ?_⟩
  obtain ⟨τ, hτ, hdist⟩ := hrel (-t₁)
  have habs := abs_lt.mp (show |t₁ - t₂| < 1 by
    rw [← Real.dist_eq]; exact ht.trans_le (min_le_right _ _))
  have hmid : dist (f (t₁ + τ)) (f (t₂ + τ)) < ε / 3 :=
    huc (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (t₂ + τ) ⟨by linarith [hτ.1, habs.1, habs.2], by linarith [hτ.2, habs.1, habs.2]⟩
      (by rw [Real.dist_eq, show (t₁ + τ) - (t₂ + τ) = t₁ - t₂ by ring, ← Real.dist_eq]
          exact ht.trans_le (min_le_left _ _))
  have h1 : dist (f t₁) (f (t₁ + τ)) ≤ ε / 3 := by rw [dist_comm, dist_eq_norm]; exact hdist t₁
  have h2 : dist (f (t₂ + τ)) (f t₂) ≤ ε / 3 := by rw [dist_eq_norm]; exact hdist t₂
  linarith [dist_triangle4 (f t₁) (f (t₁ + τ)) (f (t₂ + τ)) (f t₂)]

private lemma totallyBounded_shifts_of_isBohrAlmostPeriodic {E : Type*} [NormedAddCommGroup E]
    (f : ℝ →ᵇ E) (hf : ODE.IsBohrAlmostPeriodic (f : ℝ → E)) :
    TotallyBounded (Set.range fun h : ℝ ↦ bcfShift h f) := by
  obtain ⟨_, hf_rel⟩ := ODE.isBohrAlmostPeriodic_iff.mp hf
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨L, _, hrel⟩ := hf_rel (ε / 3) (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (uniformContinuous_of_isBohrAlmostPeriodic hf) (ε / 3) (by positivity)
  obtain ⟨t_fin, ht_cov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).elim_finite_subcover
    (fun c : ℝ ↦ Metric.ball c δ) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  refine ⟨(fun c : ℝ ↦ bcfShift c f) '' (t_fin : Set ℝ), t_fin.finite_toSet.image _, ?_⟩
  rintro _ ⟨h, rfl⟩; obtain ⟨τ, hτ, hdist⟩ := hrel (-h)
  obtain ⟨c, hc_mem, hc_ball⟩ :=
    Set.mem_iUnion₂.mp (ht_cov (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : h + τ ∈ Icc 0 L))
  refine Set.mem_iUnion₂.mpr ⟨bcfShift c f, ⟨c, hc_mem, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr (fun t ↦ ?_) |>.trans_lt
    (show 2 * ε / 3 < ε by linarith)
  change ‖f (t + h) - f (t + c)‖ ≤ 2 * ε / 3
  have h1 : ‖f ((t + h) + τ) - f (t + h)‖ ≤ ε / 3 := hdist (t + h)
  have h2 : ‖f (t + (h + τ)) - f (t + c)‖ ≤ ε / 3 := by
    rw [← dist_eq_norm]; refine (huc ?_).le
    rw [Real.dist_eq, show (t + (h + τ)) - (t + c) = (h + τ) - c by ring, ← Real.dist_eq]
    exact Metric.mem_ball.mp hc_ball
  calc ‖f (t + h) - f (t + c)‖
      ≤ ‖f (t + h) - f ((t + h) + τ)‖ + ‖f (t + (h + τ)) - f (t + c)‖ := by
          rw [show (t + h) + τ = t + (h + τ) by ring]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ε / 3 := by rw [norm_sub_rev]; linarith
private lemma exists_relDense_of_isometric_totallyBounded {X : Type*} [MetricSpace X]
    (S : ℝ → X → X) (x₀ : X) (hS0 : S 0 x₀ = x₀)
    (hS_add : ∀ h₁ h₂ : ℝ, S h₂ (S h₁ x₀) = S (h₁ + h₂) x₀)
    (hS_iso : ∀ c r₁ r₂ : ℝ, dist (S c (S r₁ x₀)) (S c (S r₂ x₀)) = dist (S r₁ x₀) (S r₂ x₀))
    (htb : TotallyBounded (Set.range fun h : ℝ ↦ S h x₀)) :
    ∀ η : ℝ, 0 < η → ∃ l : ℝ, 0 < l ∧ ∀ a : ℝ, ∃ τ ∈ Icc a (a + l), dist (S τ x₀) x₀ < η := by
  classical
  intro η hη
  obtain ⟨centers, hfin, hcov⟩ := Metric.totallyBounded_iff.mp htb (η / 2) (half_pos hη)
  let T_ne : Finset X := hfin.toFinset.filter fun y ↦ ∃ h : ℝ, dist (S h x₀) y < η / 2
  have hch (y : X) (hy : y ∈ T_ne) : ∃ h : ℝ, dist (S h x₀) y < η / 2 :=
    (Finset.mem_filter.mp hy).2
  obtain ⟨y₀, hy₀_mem, hy₀_ball⟩ := Set.mem_iUnion₂.mp (hcov ⟨0, rfl⟩)
  have hT_ne : T_ne.Nonempty := ⟨y₀, Finset.mem_filter.mpr
    ⟨hfin.mem_toFinset.mpr hy₀_mem, 0, Metric.mem_ball.mp hy₀_ball⟩⟩
  let f_abs : {z // z ∈ T_ne} → ℝ := fun y ↦ |(hch y.1 y.2).choose|
  let M : ℝ := T_ne.attach.sup' hT_ne.attach f_abs
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (Finset.le_sup' f_abs hT_ne.attach.choose_spec)
  refine ⟨2 * M + 1, by positivity, fun a ↦ ?_⟩
  obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (hcov ⟨-a - M, rfl⟩)
  have hy_dist : dist (S (-a - M) x₀) y < η / 2 := Metric.mem_ball.mp hy_ball
  have hy_ne : y ∈ T_ne := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hy_mem, -a - M, hy_dist⟩
  let py : ℝ := (hch y hy_ne).choose
  have hpy_dist : dist (S py x₀) y < η / 2 := (hch y hy_ne).choose_spec
  have habs := abs_le.mp
    (show |py| ≤ M from Finset.le_sup' f_abs (Finset.mem_attach _ ⟨y, hy_ne⟩))
  refine ⟨a + M + py, ⟨by linarith [habs.1], by linarith [habs.2]⟩, ?_⟩
  have hclose : dist (S (-a - M) x₀) (S py x₀) < η := by
    have htri := dist_triangle (S (-a - M) x₀) y (S py x₀); rw [dist_comm y] at htri; linarith
  have hiso := hS_iso (a + M) (-a - M) py
  rw [hS_add, hS_add, show -a - M + (a + M) = 0 by ring, hS0,
    show py + (a + M) = a + M + py by ring, dist_comm] at hiso
  rwa [hiso]

/-- Every `ω`-quasi-periodic curve into a normed additive group is metric almost-periodic (and
hence Bohr almost-periodic), without requiring rational independence of `ω`. -/
theorem isMetricAlmostPeriodic_of_isOmegaQuasiPeriodicCurve {k : ℕ} {ω : Fin k → ℝ}
    {E : Type*} [NormedAddCommGroup E] {u : ℝ → E} (hu : IsOmegaQuasiPeriodicCurve ω u) :
    IsMetricAlmostPeriodic u := by
  obtain ⟨U, hU_per, hu_eq⟩ := hu
  let U_torus : C(TwoPiTorus k, E) := descendToTwoPiTorus U hU_per
  have hU_uc : UniformContinuous U_torus :=
    CompactSpace.uniformContinuous_of_continuous U_torus.continuous
  let q : ℝ → TwoPiTorus k := fun t i ↦ ((t * ω i : ℝ) : AddCircle (2 * Real.pi))
  have hq_add (s r : ℝ) : q (s + r) = q s + q r := by ext i; simp [q, add_mul]
  have hu_torus (t : ℝ) : u t = U_torus (q t) := by
    rw [hu_eq t]; exact (descendToTwoPiTorus_coe U hU_per (fun i ↦ t * ω i)).symm
  have hq_cont : Continuous q := continuous_pi fun i ↦
    (AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_id.mul continuous_const)
  have hrel := exists_relDense_of_isometric_totallyBounded (fun h θ ↦ θ + q h) (0 : TwoPiTorus k)
    (by ext i; simp [q]) (fun h₁ h₂ ↦ by rw [add_assoc, ← hq_add])
    (fun c _ _ ↦ dist_add_right _ _ (q c)) (isCompact_univ.totallyBounded.subset (subset_univ _))
  rw [isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic, ODE.isBohrAlmostPeriodic_iff]
  refine ⟨(U_torus.continuous.comp hq_cont).congr fun t ↦ (hu_torus t).symm, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hUδ⟩ := Metric.uniformContinuous_iff.mp hU_uc ε hε
  obtain ⟨l, hl, hτ⟩ := hrel δ hδ; refine ⟨l, hl, fun a ↦ ?_⟩
  obtain ⟨τ, hτ_mem, hdist⟩ := hτ a; rw [zero_add] at hdist
  refine ⟨τ, hτ_mem, fun t ↦ ?_⟩; rw [hu_torus (t + τ), hu_torus t, hq_add, ← dist_eq_norm]
  refine (hUδ ?_).le
  rw [show dist (q t + q τ) (q t) = dist (q t + q τ) (q t + 0) by rw [add_zero], dist_add_left]
  exact hdist

/-- Every `ODE.IsQuasiPeriodic` function into a normed additive group is metric
almost-periodic. -/
theorem isMetricAlmostPeriodic_of_isQuasiPeriodic {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ODE.IsQuasiPeriodic f) : IsMetricAlmostPeriodic f := by
  obtain ⟨_, _, _, hu⟩ := isQuasiPeriodicCurve_iff_isQuasiPeriodic.mpr hf
  exact isMetricAlmostPeriodic_of_isOmegaQuasiPeriodicCurve hu

/-- Every continuous periodic function `f : ℝ → E` with positive period `T > 0` is metric
almost-periodic. -/
theorem isMetricAlmostPeriodic_of_periodic {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf_cont : Continuous f) {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T) :
    IsMetricAlmostPeriodic f := by
  refine ⟨hf_cont, fun δ hδ ↦ ⟨T, hT, fun a ↦ ?_⟩⟩
  let n : ℤ := ⌈a / T⌉
  refine ⟨(n : ℝ) * T, ⟨(div_le_iff₀ hT).mp (Int.le_ceil (a / T)), ?_⟩, 0, hδ, fun t ↦ ?_⟩
  · have hmul := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (a / T)) hT
    rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at hmul; exact hmul.le
  · rw [show f (t + (n : ℝ) * T) = f t by simpa only [zsmul_eq_mul] using hf_per.int_mul n t,
      dist_self]

/-- **Bochner common-almost-period theorem on `C¹_b(ℝ)`**: if `φ : ContDiffBoundedOne` and its
derivative `deriv φ` are both metric almost-periodic, then the `ContDiffBoundedOne` translation
orbit `h ↦ φ.shift h` has relatively dense `η`-almost periods (`‖φ.shift τ - φ‖ < η`). -/
theorem exists_common_almost_period_shift {φ : ContDiffBoundedOne}
    (hφ : IsMetricAlmostPeriodic (φ : ℝ → ℝ))
    (hdφ : IsMetricAlmostPeriodic (deriv (φ : ℝ → ℝ))) :
    ∀ η : ℝ, 0 < η → ∃ l : ℝ, 0 < l ∧ ∀ a : ℝ, ∃ τ ∈ Set.Icc a (a + l), ‖φ.shift τ - φ‖ < η := by
  have htb0 := totallyBounded_shifts_of_isBohrAlmostPeriodic φ.valBCF
    (by rw [φ.coe_valBCF]; exact isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic.mp hφ)
  have htb1 := totallyBounded_shifts_of_isBohrAlmostPeriodic φ.derivBCF
    (by rw [← φ.deriv_eq_derivBCF]; exact isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic.mp hdφ)
  have htb_c1 : TotallyBounded (Set.range fun h : ℝ ↦ φ.shift h) := by
    classical
    rw [Metric.totallyBounded_iff]; intro ε hε
    obtain ⟨C₀, hfin₀, hcov₀⟩ := Metric.totallyBounded_iff.mp htb0 (ε / 4) (by positivity)
    obtain ⟨C₁, hfin₁, hcov₁⟩ := Metric.totallyBounded_iff.mp htb1 (ε / 4) (by positivity)
    let P_ne : Finset ((ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) :=
      (hfin₀.toFinset ×ˢ hfin₁.toFinset).filter fun p ↦
        ∃ h : ℝ, dist (bcfShift h φ.valBCF) p.1 < ε / 4 ∧
          dist (bcfShift h φ.derivBCF) p.2 < ε / 4
    have hch (p) (hp : p ∈ P_ne) : ∃ h : ℝ, dist (bcfShift h φ.valBCF) p.1 < ε / 4 ∧
        dist (bcfShift h φ.derivBCF) p.2 < ε / 4 := (Finset.mem_filter.mp hp).2
    refine ⟨(fun p : {q // q ∈ P_ne} ↦ φ.shift (hch p.1 p.2).choose) ''
      (P_ne.attach : Set _), P_ne.attach.finite_toSet.image _, ?_⟩
    rintro _ ⟨h, rfl⟩
    obtain ⟨c₀, hc₀_mem, hc₀_ball⟩ := Set.mem_iUnion₂.mp (hcov₀ ⟨h, rfl⟩)
    obtain ⟨c₁, hc₁_mem, hc₁_ball⟩ := Set.mem_iUnion₂.mp (hcov₁ ⟨h, rfl⟩)
    have hd₀ : dist (bcfShift h φ.valBCF) c₀ < ε / 4 := Metric.mem_ball.mp hc₀_ball
    have hd₁ : dist (bcfShift h φ.derivBCF) c₁ < ε / 4 := Metric.mem_ball.mp hc₁_ball
    have hp_ne : (c₀, c₁) ∈ P_ne := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hfin₀.mem_toFinset.mpr hc₀_mem, hfin₁.mem_toFinset.mpr hc₁_mem⟩,
        h, hd₀, hd₁⟩
    let r : ℝ := (hch (c₀, c₁) hp_ne).choose
    obtain ⟨hr₀, hr₁⟩ := (hch (c₀, c₁) hp_ne).choose_spec
    refine Set.mem_iUnion₂.mpr ⟨φ.shift r, ⟨⟨(c₀, c₁), hp_ne⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [Metric.mem_ball, ContDiffBoundedOne.dist_def]
    have hv_eq : ‖(φ.shift h).valBCF - (φ.shift r).valBCF‖ =
        dist (bcfShift h φ.valBCF) (bcfShift r φ.valBCF) := by
      rw [dist_eq_norm]; congr 1; ext s; simp [bcfShift_apply]
    have hd_eq : ‖(φ.shift h).derivBCF - (φ.shift r).derivBCF‖ =
        dist (bcfShift h φ.derivBCF) (bcfShift r φ.derivBCF) := by
      rw [dist_eq_norm]; congr 1; ext s; simp [bcfShift_apply]
    have htri0 := dist_triangle (bcfShift h φ.valBCF) c₀ (bcfShift r φ.valBCF)
    have htri1 := dist_triangle (bcfShift h φ.derivBCF) c₁ (bcfShift r φ.derivBCF)
    rw [dist_comm c₀] at htri0; rw [dist_comm c₁] at htri1; linarith
  have hrel := exists_relDense_of_isometric_totallyBounded
    (fun h ψ ↦ ψ.shift h) φ φ.shift_zero (fun h₁ h₂ ↦ φ.shift_add h₁ h₂)
    (fun c r₁ r₂ ↦ by rw [dist_eq_norm, dist_eq_norm, ← ContDiffBoundedOne.shift_map_sub,
      ContDiffBoundedOne.norm_shift]) htb_c1
  intro η hη; obtain ⟨l, hl, hτ⟩ := hrel η hη; refine ⟨l, hl, fun a ↦ ?_⟩
  obtain ⟨τ, hτ_mem, hdist⟩ := hτ a; exact ⟨τ, hτ_mem, by rwa [← dist_eq_norm]⟩
private lemma norm_bcfShift_sub_le_of_uc {f : ℝ →ᵇ ℝ} (hf : UniformContinuous (f : ℝ → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t t₀, dist t t₀ < δ → ‖bcfShift t f - bcfShift t₀ f‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  refine ⟨δ, hδ, fun t t₀ ht ↦ (BoundedContinuousFunction.norm_le hε.le).mpr fun s ↦ ?_⟩
  rw [sub_apply, bcfShift_apply, bcfShift_apply, ← dist_eq_norm]
  exact (h (by rw [Real.dist_eq, show (s + t) - (s + t₀) = t - t₀ by ring, ← Real.dist_eq]
               exact ht)).le

/-- When `φ` and `deriv φ` are metric almost-periodic, the translation curve `t ↦ φ.shift t` is
itself `ODE.IsBohrAlmostPeriodic` in `ContDiffBoundedOne`. -/
theorem isBohrAlmostPeriodic_contDiffBoundedOne_shift {φ : ContDiffBoundedOne}
    (hφ : IsMetricAlmostPeriodic (φ : ℝ → ℝ))
    (hdφ : IsMetricAlmostPeriodic (deriv (φ : ℝ → ℝ))) :
    ODE.IsBohrAlmostPeriodic (fun t : ℝ ↦ φ.shift t) := by
  have huc0 : UniformContinuous (φ.valBCF : ℝ → ℝ) := by
    rw [φ.coe_valBCF]; exact uniformContinuous_of_isBohrAlmostPeriodic
      (isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic.mp hφ)
  have huc1 : UniformContinuous (φ.derivBCF : ℝ → ℝ) := by
    rw [← φ.deriv_eq_derivBCF]; exact uniformContinuous_of_isBohrAlmostPeriodic
      (isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic.mp hdφ)
  have hcont : Continuous (fun t : ℝ ↦ φ.shift t) := Metric.continuous_iff.mpr fun t₀ ε hε ↦ by
    obtain ⟨δ₀, hδ₀, h0⟩ := norm_bcfShift_sub_le_of_uc huc0 (show 0 < ε / 3 by positivity)
    obtain ⟨δ₁, hδ₁, h1⟩ := norm_bcfShift_sub_le_of_uc huc1 (show 0 < ε / 3 by positivity)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t ht ↦ ?_⟩; rw [ContDiffBoundedOne.dist_def]
    have hv : ‖(φ.shift t).valBCF - (φ.shift t₀).valBCF‖ ≤ ε / 3 := by
      rw [show (φ.shift t).valBCF - (φ.shift t₀).valBCF =
        bcfShift t φ.valBCF - bcfShift t₀ φ.valBCF by ext s; simp [bcfShift_apply]]
      exact h0 t t₀ (ht.trans_le (min_le_left _ _))
    have hd : ‖(φ.shift t).derivBCF - (φ.shift t₀).derivBCF‖ ≤ ε / 3 := by
      rw [show (φ.shift t).derivBCF - (φ.shift t₀).derivBCF =
        bcfShift t φ.derivBCF - bcfShift t₀ φ.derivBCF by ext s; simp [bcfShift_apply]]
      exact h1 t t₀ (ht.trans_le (min_le_right _ _))
    linarith
  rw [ODE.isBohrAlmostPeriodic_iff]; refine ⟨hcont, fun ε hε ↦ ?_⟩
  obtain ⟨l, hl, hrel⟩ := exists_common_almost_period_shift hφ hdφ ε hε
  refine ⟨l, hl, fun a ↦ ?_⟩; obtain ⟨τ, hτ_mem, hτ_norm⟩ := hrel a
  refine ⟨τ, hτ_mem, fun t ↦ ?_⟩
  rw [add_comm t τ, ← φ.shift_add τ t, ← ContDiffBoundedOne.shift_map_sub,
    ContDiffBoundedOne.norm_shift]; exact hτ_norm.le

/-- Metric almost periodicity of `t ↦ φ.shift t` in `ContDiffBoundedOne`. -/
theorem isMetricAlmostPeriodic_contDiffBoundedOne_shift {φ : ContDiffBoundedOne}
    (hφ : IsMetricAlmostPeriodic (φ : ℝ → ℝ))
    (hdφ : IsMetricAlmostPeriodic (deriv (φ : ℝ → ℝ))) :
    IsMetricAlmostPeriodic (fun t : ℝ ↦ φ.shift t) :=
  isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic.mpr
    (isBohrAlmostPeriodic_contDiffBoundedOne_shift hφ hdφ)

/-- Simultaneous `δ`-almost periods in `SolutionSpace` for the lifted Kawahara coefficients
`liftedCoeffA α φ`, `liftedCoeffB α φ`, and `liftedForcingF α φ`. -/
theorem exists_simultaneous_almost_period_lifted (α : ℝ) {φ : ContDiffBoundedOne}
    (hφ : IsMetricAlmostPeriodic (φ : ℝ → ℝ))
    (hdφ : IsMetricAlmostPeriodic (deriv (φ : ℝ → ℝ))) :
    ∀ δ : ℝ, 0 < δ → ∃ l : ℝ, 0 < l ∧ ∀ a : ℝ, ∃ τ ∈ Set.Icc a (a + l),
      ‖solutionShift τ (liftedCoeffA α φ) - liftedCoeffA α φ‖ < δ ∧
      ‖solutionShift τ (liftedCoeffB α φ) - liftedCoeffB α φ‖ < δ ∧
      ‖solutionShift τ (liftedForcingF α φ) - liftedForcingF α φ‖ < δ := by
  intro δ hδ
  let C : ℝ := 1 + ‖kawaharaLiftHk α 2‖ + ‖kawaharaLiftDerivHk α 2‖ +
    (‖kawaharaLiftHk α 2‖ + 2 * ‖φ‖ * ‖kawaharaLiftProdDerivHk α 2‖)
  have hC_pos : 0 < C := by positivity
  obtain ⟨l, hl, hrel⟩ := exists_common_almost_period_shift hφ hdφ (δ / C) (div_pos hδ hC_pos)
  refine ⟨l, hl, fun a ↦ ?_⟩; obtain ⟨τ, hτ_mem, hτ⟩ := hrel a
  have hlt (K : ℝ) (hKC : K ≤ C) : K * ‖φ.shift τ - φ‖ < δ :=
    (mul_le_mul_of_nonneg_right hKC (norm_nonneg _)).trans_lt <|
      (mul_lt_mul_of_pos_left hτ hC_pos).trans_eq (mul_div_cancel₀ δ hC_pos.ne')
  have h0A := norm_nonneg (kawaharaLiftHk α 2)
  have h0B := norm_nonneg (kawaharaLiftDerivHk α 2)
  have h0F : 0 ≤ 2 * ‖φ‖ * ‖kawaharaLiftProdDerivHk α 2‖ := by positivity
  exact ⟨τ, hτ_mem,
    (norm_solutionShift_liftedCoeffA_sub_le α φ τ).trans_lt (hlt _ (by dsimp [C]; linarith)),
    (norm_solutionShift_liftedCoeffB_sub_le α φ τ).trans_lt (hlt _ (by dsimp [C]; linarith)),
    (norm_solutionShift_liftedForcingF_sub_le α φ τ).trans_lt (hlt _ (by dsimp [C]; linarith))⟩

/-- Any trajectory `u : SolutionSpace` whose `SolutionSpace` time-shifts are uniformly controlled
by `‖φ.shift σ - φ‖` for an almost-periodic `C¹_b(ℝ)` forcing `φ` with almost-periodic
derivative is `ODE.IsBohrAlmostPeriodic`. -/
theorem isBohrAlmostPeriodic_of_shift_controlled {φ : ContDiffBoundedOne}
    (hφ : IsMetricAlmostPeriodic (φ : ℝ → ℝ))
    (hdφ : IsMetricAlmostPeriodic (deriv (φ : ℝ → ℝ))) {u : SolutionSpace}
    (hu : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ σ : ℝ,
      ‖φ.shift σ - φ‖ < η → ‖solutionShift σ u - u‖ < ε) :
    ODE.IsBohrAlmostPeriodic (u : ℝ → HkSpace 2) := by
  rw [ODE.isBohrAlmostPeriodic_iff]; refine ⟨u.continuous, fun ε hε ↦ ?_⟩
  obtain ⟨η, hη, huη⟩ := hu ε hε
  obtain ⟨l, hl, hrel⟩ := exists_common_almost_period_shift hφ hdφ η hη
  refine ⟨l, hl, fun a ↦ ?_⟩; obtain ⟨τ, hτ_mem, hτ⟩ := hrel a
  refine ⟨τ, hτ_mem, fun t ↦ ?_⟩; have hpt := (solutionShift τ u - u).norm_coe_le_norm t
  rw [sub_apply, solutionShift_apply] at hpt; exact hpt.trans (huη τ hτ).le

/-- Metric almost periodicity of a shift-controlled trajectory `u : SolutionSpace`. -/
theorem isMetricAlmostPeriodic_of_shift_controlled {φ : ContDiffBoundedOne}
    (hφ : IsMetricAlmostPeriodic (φ : ℝ → ℝ))
    (hdφ : IsMetricAlmostPeriodic (deriv (φ : ℝ → ℝ))) {u : SolutionSpace}
    (hu : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ σ : ℝ,
      ‖φ.shift σ - φ‖ < η → ‖solutionShift σ u - u‖ < ε) :
    IsMetricAlmostPeriodic (u : ℝ → HkSpace 2) :=
  isMetricAlmostPeriodic_iff_isBohrAlmostPeriodic.mpr
    (isBohrAlmostPeriodic_of_shift_controlled hφ hdφ hu)

/-! ### 5. Concrete non-zero periodic and two-frequency quasi-periodic forcing witnesses -/

private lemma deriv_mul_sin (δ : ℝ) :
    deriv (fun t : ℝ ↦ δ * Real.sin t) = fun t ↦ δ * Real.cos t :=
  funext fun t ↦ ((Real.hasDerivAt_sin t).const_mul δ).deriv

/-- Non-zero `2π`-periodic smooth boundary forcing `t ↦ δ sin t` in `ContDiffBoundedOne`. -/
def periodicSinForcing (δ : ℝ) : ContDiffBoundedOne :=
  ContDiffBoundedOne.ofBounded (fun t ↦ δ * Real.sin t) (by fun_prop) |δ| |δ|
    (fun t ↦ by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg δ) (Real.abs_sin_le_one t))
    (fun t ↦ by rw [deriv_mul_sin, abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg δ) (Real.abs_cos_le_one t))
@[simp] theorem periodicSinForcing_apply (δ t : ℝ) : periodicSinForcing δ t = δ * Real.sin t :=
  ContDiffBoundedOne.ofBounded_apply _ _ _ _ _ _ t
theorem deriv_periodicSinForcing_apply (δ t : ℝ) :
    deriv (periodicSinForcing δ) t = δ * Real.cos t := by
  rw [show (periodicSinForcing δ : ℝ → ℝ) = fun s ↦ δ * Real.sin s from
    funext (periodicSinForcing_apply δ), deriv_mul_sin]
theorem periodicSinForcing_pi_div_two (δ : ℝ) :
    periodicSinForcing δ (Real.pi / 2) = δ := by simp
theorem periodicSinForcing_pi_div_two_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    periodicSinForcing δ (Real.pi / 2) ≠ 0 := by rw [periodicSinForcing_pi_div_two]; exact hδ
theorem norm_periodicSinForcing_le (δ : ℝ) : ‖periodicSinForcing δ‖ ≤ 2 * |δ| :=
  (ContDiffBoundedOne.norm_ofBounded_le _ _ |δ| |δ| _ _).trans_eq (by ring)
theorem periodic_periodicSinForcing (δ : ℝ) :
    Function.Periodic (periodicSinForcing δ : ℝ → ℝ) (2 * Real.pi) := fun t ↦ by
  simp only [periodicSinForcing_apply, Real.sin_add_two_pi]
theorem isMetricAlmostPeriodic_periodicSinForcing (δ : ℝ) :
    IsMetricAlmostPeriodic (periodicSinForcing δ : ℝ → ℝ) :=
  isMetricAlmostPeriodic_of_periodic (periodicSinForcing δ).continuous
    Real.two_pi_pos (periodic_periodicSinForcing δ)
theorem isMetricAlmostPeriodic_deriv_periodicSinForcing (δ : ℝ) :
    IsMetricAlmostPeriodic (deriv (periodicSinForcing δ : ℝ → ℝ)) :=
  isMetricAlmostPeriodic_of_periodic (periodicSinForcing δ).continuous_deriv Real.two_pi_pos
    fun t ↦ by rw [deriv_periodicSinForcing_apply, deriv_periodicSinForcing_apply,
      Real.cos_add_two_pi]

/-- Rational linear independence of the two-frequency pair `(1, √2)`. -/
theorem isRationallyIndependent_one_sqrt_two : IsRationallyIndependent ![1, Real.sqrt 2] := by
  rw [isRationallyIndependent_iff]; intro m hm; rw [Fin.sum_univ_two] at hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hm
  have hm1 : m 1 = 0 := by
    by_contra hne
    have hsqrt : Real.sqrt 2 = (((-m 0 / m 1 : ℚ) : ℚ) : ℝ) := by
      push_cast; exact eq_div_of_mul_eq (Rat.cast_ne_zero.mpr hne) (by linarith)
    exact irrational_sqrt_two.ne_rat (-m 0 / m 1) hsqrt
  rw [hm1, Rat.cast_zero, zero_mul, add_zero] at hm
  exact Fin.forall_fin_two.mpr ⟨Rat.cast_eq_zero.mp hm, hm1⟩
private lemma deriv_twoFreq (δ : ℝ) :
    deriv (fun s : ℝ ↦ δ * (Real.sin s + Real.sin (Real.sqrt 2 * s))) =
      fun t ↦ δ * (Real.cos t + Real.sqrt 2 * Real.cos (Real.sqrt 2 * t)) := by
  ext t; have hinner := ((hasDerivAt_id' t).const_mul (Real.sqrt 2)).congr_deriv (mul_one _)
  exact (((Real.hasDerivAt_sin t).add ((Real.hasDerivAt_sin _).comp t hinner)).const_mul δ).deriv
    |>.trans (by ring)

/-- Two-frequency quasi-periodic smooth boundary forcing `t ↦ δ (sin t + sin(√2 t))` in
`ContDiffBoundedOne`. -/
def quasiPeriodicTwoFreqForcing (δ : ℝ) : ContDiffBoundedOne :=
  ContDiffBoundedOne.ofBounded
    (fun t ↦ δ * (Real.sin t + Real.sin (Real.sqrt 2 * t))) (by fun_prop) (2 * |δ|) (3 * |δ|)
    (fun t ↦ by
      rw [abs_mul, mul_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg δ)
      linarith [Real.abs_sin_le_one t, Real.abs_sin_le_one (Real.sqrt 2 * t)])
    (fun t ↦ by
      rw [deriv_twoFreq, abs_mul, mul_comm (3 : ℝ)]
      have hsqrt_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg δ)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      linarith [Real.abs_cos_le_one t,
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.sqrt 2 * t)) (Real.sqrt_nonneg 2)])
@[simp] theorem quasiPeriodicTwoFreqForcing_apply (δ t : ℝ) :
    quasiPeriodicTwoFreqForcing δ t = δ * (Real.sin t + Real.sin (Real.sqrt 2 * t)) :=
  ContDiffBoundedOne.ofBounded_apply _ _ _ _ _ _ t
theorem deriv_quasiPeriodicTwoFreqForcing_apply (δ t : ℝ) :
    deriv (quasiPeriodicTwoFreqForcing δ) t =
      δ * (Real.cos t + Real.sqrt 2 * Real.cos (Real.sqrt 2 * t)) := by
  rw [show (quasiPeriodicTwoFreqForcing δ : ℝ → ℝ) =
    fun s ↦ δ * (Real.sin s + Real.sin (Real.sqrt 2 * s)) from
      funext (quasiPeriodicTwoFreqForcing_apply δ), deriv_twoFreq]
theorem quasiPeriodicTwoFreqForcing_pi_div_two_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    quasiPeriodicTwoFreqForcing δ (Real.pi / 2) ≠ 0 := by
  rw [quasiPeriodicTwoFreqForcing_apply, Real.sin_pi_div_two]; apply mul_ne_zero hδ
  have hsqrt_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have hsin_pos : 0 < Real.sin (Real.sqrt 2 * (Real.pi / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (Real.sqrt_pos.mpr two_pos) Real.pi_div_two_pos)
      ((mul_lt_mul_of_pos_right hsqrt_lt Real.pi_div_two_pos).trans_eq (by ring))
  linarith
theorem norm_quasiPeriodicTwoFreqForcing_le (δ : ℝ) :
    ‖quasiPeriodicTwoFreqForcing δ‖ ≤ 5 * |δ| :=
  (ContDiffBoundedOne.norm_ofBounded_le _ _ (2 * |δ|) (3 * |δ|) _ _).trans_eq (by ring)
theorem isOmegaQuasiPeriodicForcing_quasiPeriodicTwoFreqForcing (δ : ℝ) :
    IsOmegaQuasiPeriodicForcing ![1, Real.sqrt 2] (quasiPeriodicTwoFreqForcing δ) := by
  refine ⟨⟨fun v ↦ δ * (Real.sin (v 0) + Real.sin (v 1)), by fun_prop⟩,
    fun v i ↦ ?_, fun t ↦ ?_⟩
  · fin_cases i <;> simp [Real.sin_add_two_pi]
  · change quasiPeriodicTwoFreqForcing δ t = δ * (Real.sin (t * 1) + Real.sin (t * Real.sqrt 2))
    rw [quasiPeriodicTwoFreqForcing_apply, mul_one, mul_comm t (Real.sqrt 2)]
theorem isQuasiPeriodicForcing_quasiPeriodicTwoFreqForcing (δ : ℝ) :
    IsQuasiPeriodicForcing (quasiPeriodicTwoFreqForcing δ) :=
  ⟨2, ![1, Real.sqrt 2], isRationallyIndependent_one_sqrt_two,
    isOmegaQuasiPeriodicForcing_quasiPeriodicTwoFreqForcing δ⟩
private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun t ↦
  (deriv_comp_add_const f T t).symm.trans (by rw [show (fun s ↦ f (s + T)) = f from funext hper])

/-- For every `δ ≠ 0`, `quasiPeriodicTwoFreqForcing δ` has no positive period `T > 0`. -/
theorem not_exists_periodic_quasiPeriodicTwoFreqForcing {δ : ℝ} (hδ : δ ≠ 0) :
    ¬ ∃ T : ℝ, 0 < T ∧ Function.Periodic (quasiPeriodicTwoFreqForcing δ : ℝ → ℝ) T := by
  rintro ⟨T, hT, hper⟩
  let h : ℝ → ℝ := fun t ↦ Real.sin t + Real.sin (Real.sqrt 2 * t)
  have hh_per : Function.Periodic h T := fun t ↦
    mul_left_cancel₀ hδ (by simpa only [quasiPeriodicTwoFreqForcing_apply, h] using hper t)
  have hh1_eq : deriv h = fun t ↦ Real.cos t + Real.sqrt 2 * Real.cos (Real.sqrt 2 * t) := by
    simpa only [one_mul] using deriv_twoFreq 1
  have hh2_eq : deriv (deriv h) = fun t ↦ -Real.sin t - 2 * Real.sin (Real.sqrt 2 * t) := by
    rw [hh1_eq]; ext t
    have hinner := ((hasDerivAt_id' t).const_mul (Real.sqrt 2)).congr_deriv (mul_one _)
    have hcos2 := ((Real.hasDerivAt_cos (Real.sqrt 2 * t)).comp t hinner).const_mul (Real.sqrt 2)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    exact ((Real.hasDerivAt_cos t).add hcos2).deriv.trans
      (by linear_combination -hsq * Real.sin (Real.sqrt 2 * t))
  have hh2_per : Function.Periodic (deriv (deriv h)) T :=
    periodic_deriv_of_periodic (periodic_deriv_of_periodic hh_per)
  have hsin1_per : Function.Periodic Real.sin T := fun t ↦ by
    have h0 := hh_per t; have h2 := hh2_per t; rw [hh2_eq] at h2; dsimp only [h] at h0; linarith
  have hsin2_per : Function.Periodic (fun t ↦ Real.sin (Real.sqrt 2 * t)) T := fun t ↦ by
    have h0 := hh_per t; have h2 := hh2_per t; rw [hh2_eq] at h2; dsimp only [h] at h0; linarith
  have hcosT : Real.cos T = 1 := by
    simpa only [Real.deriv_sin, zero_add, Real.cos_zero] using
      periodic_deriv_of_periodic hsin1_per 0
  have hcos_sqrt2T : Real.cos (Real.sqrt 2 * T) = 1 := by
    have hd := periodic_deriv_of_periodic hsin2_per 0
    have hd_eq (s : ℝ) : deriv (fun u : ℝ ↦ Real.sin (Real.sqrt 2 * u)) s =
        Real.cos (Real.sqrt 2 * s) * Real.sqrt 2 :=
      ((Real.hasDerivAt_sin _).comp s
        (((hasDerivAt_id' s).const_mul (Real.sqrt 2)).congr_deriv (mul_one _))).deriv
    rw [zero_add, hd_eq T, hd_eq 0, mul_zero, Real.cos_zero, one_mul] at hd
    exact mul_right_cancel₀ (Real.sqrt_pos.mpr two_pos).ne' (by linarith)
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff T).mp hcosT
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (Real.sqrt 2 * T)).mp hcos_sqrt2T
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun hm0 ↦ by
    rw [hm0, Int.cast_zero, zero_mul] at hm; linarith
  have hrel : (n : ℝ) = Real.sqrt 2 * (m : ℝ) :=
    mul_right_cancel₀ Real.two_pi_pos.ne' (by rw [hn, mul_assoc, hm])
  have hrat : Real.sqrt 2 = (((n : ℚ) / (m : ℚ) : ℚ) : ℝ) := by
    push_cast; exact eq_div_of_mul_eq hm_ne hrel.symm
  exact irrational_sqrt_two.ne_rat ((n : ℚ) / (m : ℚ)) hrat
theorem isMetricAlmostPeriodic_quasiPeriodicTwoFreqForcing (δ : ℝ) :
    IsMetricAlmostPeriodic (quasiPeriodicTwoFreqForcing δ : ℝ → ℝ) :=
  isMetricAlmostPeriodic_of_isOmegaQuasiPeriodicCurve
    (isOmegaQuasiPeriodicForcing_iff_curve.mp
      (isOmegaQuasiPeriodicForcing_quasiPeriodicTwoFreqForcing δ))
theorem isMetricAlmostPeriodic_deriv_quasiPeriodicTwoFreqForcing (δ : ℝ) :
    IsMetricAlmostPeriodic (deriv (quasiPeriodicTwoFreqForcing δ : ℝ → ℝ)) := by
  refine isMetricAlmostPeriodic_of_isOmegaQuasiPeriodicCurve
    (k := 2) (ω := ![1, Real.sqrt 2]) ⟨⟨fun v ↦ δ * (Real.cos (v 0) +
      Real.sqrt 2 * Real.cos (v 1)), by fun_prop⟩, fun v i ↦ ?_, fun t ↦ ?_⟩
  · fin_cases i <;> simp [Real.cos_add_two_pi]
  · rw [deriv_quasiPeriodicTwoFreqForcing_apply]
    change _ = δ * (Real.cos (t * 1) + Real.sqrt 2 * Real.cos (t * Real.sqrt 2))
    rw [mul_one, mul_comm t (Real.sqrt 2)]

end Papers.arxiv_2205_12200
