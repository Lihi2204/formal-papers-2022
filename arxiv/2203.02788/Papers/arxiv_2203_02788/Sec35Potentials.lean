module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02788.NewtonianFeedback
public import Papers.arxiv_2203_02788.RelativisticFeedback

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Kinematic Steering Transformation and Concrete Potentials (`arXiv:2203.02788`)

Formalizes the trajectory-level equivalence between the front-wheel kinematic bicycle model and
the angular-rate control system, asymptotic vanishing of the physical steering angle, the concrete
repulsive pair potential, lateral boundary potential, viscosity kernel, and smoothed ramp function
of Section 3.5, homogeneous road/potential constructors, and equilibrium gain evaluations under
standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `IsKinematicBicycleTrajectoryOn`, `isKinematicBicycleTrajectoryOn_steeringAngle_iff`,
  `tendsto_steeringAngle_zero`: front-wheel kinematic bicycle ODE equivalence and $\delta_i \to 0$.
* `sec35PairPotential`, `sec35BoundaryPotential`, `sec35ViscKernel`, `sec35Ramp`: concrete
  repulsive potentials, viscosity kernel, and $C^1$ smoothed ramp with regularity, blow-up,
  cutoff, nonnegativity, and derivative formulas.
* `sec35RoadGeometry`, `sec35CruisePotentials`, `isAdmissibleRoad_sec35`,
  `isAdmissiblePotentials_sec35`, `isInviscid_sec35_iff`, `prccQ_at_setpoint`,
  `nccLambda_eq_zero_of_lam_le`, `nccGainK_at_isolated_setpoint`: assembled structures,
  admissibility, inviscid characterization, and equilibrium gain identities.

## Source correspondence & errata

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
Section 2 (`\eqref{GrindEQ__2_1_}`–`\eqref{GrindEQ__2_2_}`, lines 92–106) and Section 3.5
(`\eqref{GrindEQ__3_34_}`–`\eqref{GrindEQ__3_37_}`, lines 292–309). Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_02788
open Filter Set Topology

/-! ### 1. Trajectory-Level Kinematic Bicycle Input Transformation -/
section KinematicBicycle

/-- Predicate asserting that `w : ℝ → TrafficState n` remains in `roadDomain G` on `s : Set ℝ` and
solves the front-wheel kinematic bicycle equations with vehicle lengths `σ : Fin n → ℝ`, steering
angles `δ : ℝ → Fin n → ℝ`, and longitudinal accelerations `F : ℝ → Fin n → ℝ`. -/
def IsKinematicBicycleTrajectoryOn {n : ℕ} (G : RoadGeometry n) (σ : Fin n → ℝ)
    (w : ℝ → TrafficState n) (δ F : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, w t ∈ roadDomain G ∧ ∀ i,
    HasDerivAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) t ∧
    HasDerivAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) t ∧
    HasDerivAt (fun τ ↦ heading (w τ) i) ((σ i)⁻¹ * speed (w t) i * Real.tan (δ t i)) t ∧
    HasDerivAt (fun τ ↦ speed (w τ) i) (F t i) t

lemma isKinematicBicycleTrajectoryOn_def {n : ℕ} (G : RoadGeometry n) (σ : Fin n → ℝ)
    (w : ℝ → TrafficState n) (δ F : ℝ → Fin n → ℝ) (s : Set ℝ) :
    IsKinematicBicycleTrajectoryOn G σ w δ F s ↔ ∀ t ∈ s, w t ∈ roadDomain G ∧ ∀ i,
      HasDerivAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) t ∧
      HasDerivAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) t ∧
      HasDerivAt (fun τ ↦ heading (w τ) i) ((σ i)⁻¹ * speed (w t) i * Real.tan (δ t i)) t ∧
      HasDerivAt (fun τ ↦ speed (w τ) i) (F t i) t := by rfl

@[simp, grind =] theorem isKinematicBicycleTrajectoryOn_iff {n : ℕ} (G : RoadGeometry n)
    (σ : Fin n → ℝ) (w : ℝ → TrafficState n) (δ F : ℝ → Fin n → ℝ) (s : Set ℝ) :
    IsKinematicBicycleTrajectoryOn G σ w δ F s ↔ ∀ t ∈ s, w t ∈ roadDomain G ∧ ∀ i,
      HasDerivAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) t ∧
      HasDerivAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) t ∧
      HasDerivAt (fun τ ↦ heading (w τ) i) ((σ i)⁻¹ * speed (w t) i * Real.tan (δ t i)) t ∧
      HasDerivAt (fun τ ↦ speed (w τ) i) (F t i) t := by rfl

/-- Under the steering input transformation `δ_i(t) = steeringAngle (σ i) (v_i(t)) (u_i(t))` with
positive vehicle lengths `σ i > 0`, solving the front-wheel kinematic bicycle system on `s` is
equivalent to solving the angular-rate bicycle system `IsBicycleTrajectoryOn G w u F s`. -/
theorem isKinematicBicycleTrajectoryOn_steeringAngle_iff {n : ℕ} {G : RoadGeometry n}
    {σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i) (w : ℝ → TrafficState n) (u F : ℝ → Fin n → ℝ)
    (s : Set ℝ) : IsKinematicBicycleTrajectoryOn G σ w
      (fun t i ↦ steeringAngle (σ i) (speed (w t) i) (u t i)) F s ↔
      IsBicycleTrajectoryOn G w u F s := by
  simp only [isKinematicBicycleTrajectoryOn_iff, isBicycleTrajectoryOn_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun hw ↦ forall_congr' fun i ↦ ?_
  have hv := ((mem_stateBox_iff G (w t)).mp ((mem_roadDomain_iff G (w t)).mp hw).1 i).2.2.2.2.1
  rw [bicycle_angular_rate_eq (hσ i) hv (u t i)]

/-- Whenever vehicle speed `v(t)` converges to a positive set-point `vStar > 0` and angular-rate
control `u(t)` converges to `0` as `t → ∞`, the physical front-wheel steering angle
`steeringAngle σ (v t) (u t)` converges to `0`. -/
theorem tendsto_steeringAngle_zero {vStar : ℝ} (σ : ℝ) {v u : ℝ → ℝ} (hvStar : 0 < vStar)
    (hv : Tendsto v atTop (𝓝 vStar)) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun t ↦ steeringAngle σ (v t) (u t)) atTop (𝓝 0) := by
  simp_rw [steeringAngle_def]
  have hprod : Tendsto (fun t ↦ σ * (v t)⁻¹ * u t) atTop (𝓝 (σ * vStar⁻¹ * 0)) :=
    (tendsto_const_nhds.mul (hv.inv₀ hvStar.ne')).mul hu
  rw [mul_zero] at hprod
  simpa [Real.arctan_zero, Function.comp_def] using
    Real.continuous_arctan.continuousAt.tendsto.comp hprod
end KinematicBicycle

/-! ### 2. Concrete Potentials, Viscosity Kernel, and Smoothed Ramp -/
section ConcretePotentials

private def posPow (k : ℕ) (u : ℝ) : ℝ := if 0 ≤ u then u ^ k else 0
private lemma posPow_apply (k : ℕ) (u : ℝ) : posPow k u = if 0 ≤ u then u ^ k else 0 := rfl
private lemma posPow_nonneg (k : ℕ) (u : ℝ) : 0 ≤ posPow k u := by
  rw [posPow_apply]; split_ifs with h; exacts [pow_nonneg h k, le_rfl]
private lemma posPow_eq_zero_of_nonpos {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : u ≤ 0) :
    posPow k u = 0 := by
  rw [posPow_apply]; split_ifs with h
  · rw [le_antisymm hu h]; exact zero_pow (Nat.one_le_iff_ne_zero.mp hk)
  · rfl
private lemma posPow_eq_max_pow {k : ℕ} (hk : 1 ≤ k) (u : ℝ) : posPow k u = max 0 u ^ k := by
  rw [posPow_apply]; split_ifs with h
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h), zero_pow (Nat.one_le_iff_ne_zero.mp hk)]

private lemma hasDerivAt_posPow_succ {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    HasDerivAt (posPow (k + 1)) ((k + 1 : ℝ) * posPow k u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [posPow_eq_zero_of_nonpos hk hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_Iio.mem_nhds hu) fun _ hx ↦ posPow_eq_zero_of_nonpos (by omega) hx.le)
  · rw [posPow_eq_zero_of_nonpos hk le_rfl, mul_zero, ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := (0 : ℝ))]
    have hp : HasDerivWithinAt (fun x : ℝ ↦ x ^ (k + 1)) ((k + 1 : ℝ) * (0 : ℝ) ^ k) (Ici 0) 0 := by
      simpa using (hasDerivAt_pow (k + 1) (0 : ℝ)).hasDerivWithinAt
    rw [zero_pow (Nat.one_le_iff_ne_zero.mp hk), mul_zero] at hp
    exact HasDerivWithinAt.union ((hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
      (fun _ hx ↦ posPow_eq_zero_of_nonpos (by omega) hx)
      (posPow_eq_zero_of_nonpos (by omega) le_rfl))
      (hp.congr (fun x (hx : 0 ≤ x) ↦ by simp [posPow_apply, hx]) (by simp [posPow_apply]))
  · have hp : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) ((k + 1 : ℝ) * u ^ k) u := by
      simpa using hasDerivAt_pow (k + 1) u
    rw [show posPow k u = u ^ k by simp [posPow_apply, hu.le]]
    exact hp.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu)
      fun _ (hx : 0 < _) ↦ by simp [posPow_apply, hx.le])

private lemma contDiff_posPow : ∀ m : ℕ, ContDiff ℝ m (posPow (m + 1))
  | 0 => by
    rw [Nat.cast_zero, contDiff_zero, show posPow 1 = fun u : ℝ ↦ max 0 u from
      funext fun u ↦ by simpa using posPow_eq_max_pow (le_refl 1) u]
    exact continuous_const.max continuous_id
  | m + 1 => by
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_posPow_succ (by omega) u).differentiableAt, fun h ↦ by simp at h,
      ?_⟩
    rw [show deriv (posPow (m + 2)) = fun u ↦ ((m + 2 : ℕ) : ℝ) * posPow (m + 1) u from
      funext fun u ↦ by exact_mod_cast (hasDerivAt_posPow_succ (by omega) u).deriv]
    exact contDiff_const.mul (contDiff_posPow m)

/-- Pairwise repulsive inter-vehicle potential `q₁ (lam - d)³ / (d - L)` for `d ≤ lam`, vanishing
above the interaction cutoff `lam`. -/
def sec35PairPotential (L lam q₁ d : ℝ) : ℝ :=
  if d ≤ lam then q₁ * (lam - d) ^ 3 / (d - L) else 0
lemma sec35PairPotential_def (L lam q₁ : ℝ) :
    sec35PairPotential L lam q₁ = fun d ↦ if d ≤ lam then q₁ * (lam - d) ^ 3 / (d - L) else 0 := by
  rfl
@[simp, grind =] theorem sec35PairPotential_apply (L lam q₁ d : ℝ) :
    sec35PairPotential L lam q₁ d =
      if d ≤ lam then q₁ * (lam - d) ^ 3 / (d - L) else 0 := by rfl

private lemma sec35PairPotential_eq_posPow (L lam q₁ d : ℝ) :
    sec35PairPotential L lam q₁ d = q₁ * posPow 3 (lam - d) / (d - L) := by
  by_cases hd : d ≤ lam
  · simp [sec35PairPotential_apply, posPow_apply, hd, sub_nonneg.mpr hd]
  · simp [sec35PairPotential_apply, posPow_apply, hd, show ¬ 0 ≤ lam - d from
      fun h ↦ hd (sub_nonneg.mp h)]

/-- `sec35PairPotential L lam q₁` is `C²` on `(L, ∞)`. -/
theorem contDiffOn_sec35PairPotential (L lam q₁ : ℝ) :
    ContDiffOn ℝ 2 (sec35PairPotential L lam q₁) (Ioi L) := by
  rw [funext (sec35PairPotential_eq_posPow L lam q₁)]
  exact (contDiff_const.mul ((contDiff_posPow 2).comp
    (by fun_prop : ContDiff ℝ 2 fun d ↦ lam - d))).contDiffOn.div
    (by fun_prop : ContDiffOn ℝ 2 (fun d ↦ d - L) (Ioi L)) fun _ (hd : L < _) ↦ (sub_pos.mpr hd).ne'

/-- `sec35PairPotential L lam q₁ d → +∞` as `d → L⁺` whenever `L < lam` and `0 < q₁`. -/
theorem tendsto_sec35PairPotential_atTop {L lam q₁ : ℝ} (hLlam : L < lam) (hq₁ : 0 < q₁) :
    Tendsto (sec35PairPotential L lam q₁) (𝓝[>] L) atTop := by
  rw [tendsto_atTop]; intro M
  let δ₀ : ℝ := (lam - L) / 2; have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  have hc_pos : 0 < q₁ * δ₀ ^ 3 := mul_pos hq₁ (pow_pos hδ₀ 3)
  let δ : ℝ := if M ≤ 0 then δ₀ else min δ₀ (q₁ * δ₀ ^ 3 / M)
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hM; exacts [hδ₀, lt_min hδ₀ (div_pos hc_pos (lt_of_not_ge hM))]
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ_pos, fun d hd ↦ ?_⟩
  change M ≤ sec35PairPotential L lam q₁ d; have hd_gt : L < d := hd.2
  have hd_lt_δ : d - L < δ := by
    have hball := Metric.mem_ball.mp hd.1
    rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hd_gt)] at hball
  have hδ_le : δ ≤ δ₀ := by dsimp [δ]; split_ifs with hM; exacts [le_rfl, min_le_left _ _]
  have hlam_sub : δ₀ ≤ lam - d := by dsimp [δ₀] at *; linarith
  have hlow : q₁ * δ₀ ^ 3 / (d - L) ≤ sec35PairPotential L lam q₁ d := by
    rw [sec35PairPotential_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀.le hlam_sub 3) hq₁.le) (sub_pos.mpr hd_gt).le
  by_cases hM : M ≤ 0
  · exact hM.trans ((div_nonneg hc_pos.le (sub_pos.mpr hd_gt).le).trans hlow)
  · have hM_pos : 0 < M := lt_of_not_ge hM
    have hδ_bd : d - L < q₁ * δ₀ ^ 3 / M := hd_lt_δ.trans_le (by
      dsimp [δ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hM]; exact min_le_right _ _)
    exact ((le_div_iff₀ (sub_pos.mpr hd_gt)).mpr
      (by linarith [(lt_div_iff₀ hM_pos).mp hδ_bd])).trans hlow

/-- Nonnegativity of `sec35PairPotential L lam q₁ d` for `d > L` and `0 ≤ q₁`. -/
theorem sec35PairPotential_nonneg {L lam q₁ d : ℝ} (hq₁ : 0 ≤ q₁) (hd : L < d) :
    0 ≤ sec35PairPotential L lam q₁ d := by
  rw [sec35PairPotential_eq_posPow]
  exact div_nonneg (mul_nonneg hq₁ (posPow_nonneg 3 _)) (sub_pos.mpr hd).le

/-- `sec35PairPotential L lam q₁ d` vanishes for `d ≥ lam`. -/
theorem sec35PairPotential_eq_zero_of_ge {L lam q₁ d : ℝ} (hd : lam ≤ d) :
    sec35PairPotential L lam q₁ d = 0 := by
  rw [sec35PairPotential_eq_posPow, posPow_eq_zero_of_nonpos (by omega) (by linarith), mul_zero,
    zero_div]

/-- Lateral road-boundary repulsive potential vanishing on the central dead-zone
`[-a √(c - 1) / √c, a √(c - 1) / √c]` and growing as `(1 / (a² - y²) - c / a²)⁴` near `±a`. -/
def sec35BoundaryPotential (a c y : ℝ) : ℝ :=
  if -a * Real.sqrt (c - 1) / Real.sqrt c ≤ y ∧ y ≤ a * Real.sqrt (c - 1) / Real.sqrt c then 0
  else (1 / (a ^ 2 - y ^ 2) - c / a ^ 2) ^ 4
lemma sec35BoundaryPotential_def (a c : ℝ) :
    sec35BoundaryPotential a c = fun y ↦
      if -a * Real.sqrt (c - 1) / Real.sqrt c ≤ y ∧ y ≤ a * Real.sqrt (c - 1) / Real.sqrt c then 0
      else (1 / (a ^ 2 - y ^ 2) - c / a ^ 2) ^ 4 := by rfl
@[simp, grind =] theorem sec35BoundaryPotential_apply (a c y : ℝ) :
    sec35BoundaryPotential a c y =
      if -a * Real.sqrt (c - 1) / Real.sqrt c ≤ y ∧ y ≤ a * Real.sqrt (c - 1) / Real.sqrt c then 0
      else (1 / (a ^ 2 - y ^ 2) - c / a ^ 2) ^ 4 := by rfl

/-- Evenness of `sec35BoundaryPotential a c` in the lateral coordinate `y`. -/
theorem sec35BoundaryPotential_neg (a c y : ℝ) :
    sec35BoundaryPotential a c (-y) = sec35BoundaryPotential a c y := by
  let b : ℝ := a * Real.sqrt (c - 1) / Real.sqrt c
  have hb : a * Real.sqrt (c - 1) / Real.sqrt c = b := rfl
  have hnb : -a * Real.sqrt (c - 1) / Real.sqrt c = -b := by dsimp [b]; ring
  have hiff : (-b ≤ -y ∧ -y ≤ b) ↔ (-b ≤ y ∧ y ≤ b) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [sec35BoundaryPotential_apply, hnb, hb, neg_sq, hiff]

private lemma sec35BoundaryPotential_eq_posPow {a c y : ℝ} (ha : 0 < a) (hc : 1 ≤ c)
    (hy : y ∈ Ioo (-a) a) :
    sec35BoundaryPotential a c y = posPow 4 (1 / (a ^ 2 - y ^ 2) - c / a ^ 2) := by
  have hc_pos : 0 < c := by linarith
  have hay : 0 < a ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  let b : ℝ := a * Real.sqrt (c - 1) / Real.sqrt c
  have hb : a * Real.sqrt (c - 1) / Real.sqrt c = b := rfl
  have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hneg_b : -a * Real.sqrt (c - 1) / Real.sqrt c = -b := by dsimp [b]; ring
  have hb_sq : b ^ 2 = a ^ 2 * (c - 1) / c := by
    dsimp [b]; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hc_pos.le]
  have hcond : (-b ≤ y ∧ y ≤ b) ↔ 1 / (a ^ 2 - y ^ 2) - c / a ^ 2 ≤ 0 := by
    rw [← abs_le, ← sq_le_sq₀ (abs_nonneg y) hb_nn, sq_abs, hb_sq, le_div_iff₀ hc_pos,
      show 1 / (a ^ 2 - y ^ 2) - c / a ^ 2 = (y ^ 2 * c - a ^ 2 * (c - 1)) /
        ((a ^ 2 - y ^ 2) * a ^ 2) by field_simp [hay.ne', ha2.ne']; ring, div_nonpos_iff]
    refine ⟨fun h ↦ Or.inr ⟨by linarith, (mul_pos hay ha2).le⟩, fun h ↦ ?_⟩
    rcases h with ⟨_, hden⟩ | ⟨hnum, _⟩
    exacts [absurd hden (not_le.mpr (mul_pos hay ha2)), by linarith]
  rw [sec35BoundaryPotential_apply, hneg_b, hb]
  by_cases h : -b ≤ y ∧ y ≤ b
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
      posPow_eq_zero_of_nonpos (by omega) (hcond.mp h)]
  · have hu : 0 ≤ 1 / (a ^ 2 - y ^ 2) - c / a ^ 2 := le_of_not_ge (mt hcond.mpr h)
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, posPow_apply,
      ite_eq_left_iff.mpr fun hn ↦ absurd hu hn]

/-- On `(-a, a)` with `0 < a` and `1 ≤ c`, `sec35BoundaryPotential a c y` equals
`max 0 (1 / (a² - y²) - c / a²) ^ 4`. -/
theorem sec35BoundaryPotential_eq_max_pow {a c y : ℝ} (ha : 0 < a) (hc : 1 ≤ c)
    (hy : y ∈ Ioo (-a) a) :
    sec35BoundaryPotential a c y = max 0 (1 / (a ^ 2 - y ^ 2) - c / a ^ 2) ^ 4 := by
  rw [sec35BoundaryPotential_eq_posPow ha hc hy, posPow_eq_max_pow (by omega)]

/-- `sec35BoundaryPotential a c` is `C³` on `(-a, a)` for `0 < a` and `1 ≤ c`. -/
theorem contDiffOn_three_sec35BoundaryPotential {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c) :
    ContDiffOn ℝ 3 (sec35BoundaryPotential a c) (Ioo (-a) a) := by
  have hin : ContDiffOn ℝ 3 (fun y : ℝ ↦ 1 / (a ^ 2 - y ^ 2) - c / a ^ 2) (Ioo (-a) a) :=
    (contDiffOn_const.div (by fun_prop : ContDiffOn ℝ 3 (fun y ↦ a ^ 2 - y ^ 2) (Ioo (-a) a))
      fun y hy ↦ (show 0 < a ^ 2 - y ^ 2 by nlinarith [hy.1, hy.2]).ne').sub contDiffOn_const
  exact ((contDiff_posPow 3).comp_contDiffOn hin).congr fun _ hy ↦
    sec35BoundaryPotential_eq_posPow ha hc hy

/-- `sec35BoundaryPotential a c` is `C²` on `(-a, a)` for `0 < a` and `1 ≤ c`. -/
theorem contDiffOn_sec35BoundaryPotential {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c) :
    ContDiffOn ℝ 2 (sec35BoundaryPotential a c) (Ioo (-a) a) :=
  (contDiffOn_three_sec35BoundaryPotential ha hc).of_le (by norm_num)

/-- `sec35BoundaryPotential a c` vanishes at `y = 0` for `0 < a` and `1 ≤ c`. -/
theorem sec35BoundaryPotential_zero {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c) :
    sec35BoundaryPotential a c 0 = 0 := by
  rw [sec35BoundaryPotential_eq_posPow ha hc ⟨neg_lt_zero.mpr ha, ha⟩]
  refine posPow_eq_zero_of_nonpos (by omega) ?_
  rw [show 1 / (a ^ 2 - (0 : ℝ) ^ 2) - c / a ^ 2 = (1 - c) / a ^ 2 by ring]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg a)

/-- Nonnegativity of `sec35BoundaryPotential a c` on `(-a, a)` for `0 < a` and `1 ≤ c`. -/
theorem sec35BoundaryPotential_nonneg {a c y : ℝ} (ha : 0 < a) (hc : 1 ≤ c)
    (hy : y ∈ Ioo (-a) a) : 0 ≤ sec35BoundaryPotential a c y := by
  rw [sec35BoundaryPotential_eq_posPow ha hc hy]; exact posPow_nonneg 4 _

/-- `sec35BoundaryPotential a c y → +∞` as `y → a⁻` whenever `0 < a` and `1 ≤ c`. -/
theorem tendsto_sec35BoundaryPotential_nhdsLT {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c) :
    Tendsto (sec35BoundaryPotential a c) (𝓝[<] a) atTop := by
  rw [tendsto_atTop]; intro M
  let K : ℝ := max 0 M + 1; have hK1 : 1 ≤ K := by dsimp [K]; linarith [le_max_left (0 : ℝ) M]
  have hMK : M ≤ K := by dsimp [K]; linarith [le_max_right (0 : ℝ) M]
  have hden_pos : 0 < 2 * a * (K + c / a ^ 2) := mul_pos (mul_pos two_pos ha)
    (add_pos_of_pos_of_nonneg (by linarith) (div_nonneg (by linarith) (sq_nonneg a)))
  let δ : ℝ := min a (1 / (2 * a * (K + c / a ^ 2)))
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, lt_min ha (one_div_pos.mpr hden_pos), fun y hy ↦ ?_⟩
  change M ≤ sec35BoundaryPotential a c y; have hy_lt : y < a := hy.2
  have hay_lt_δ : a - y < δ := by
    have hball := Metric.mem_ball.mp hy.1
    rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt), neg_sub] at hball
  have hy_pos : 0 < y := by linarith [min_le_left a (1 / (2 * a * (K + c / a ^ 2)))]
  have hay_pos : 0 < a ^ 2 - y ^ 2 := by nlinarith
  have hay_le : a ^ 2 - y ^ 2 ≤ 1 / (K + c / a ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right a (1 / (2 * a * (K + c / a ^ 2))))
      (mul_pos two_pos ha).le
    have h3 : 2 * a * (1 / (2 * a * (K + c / a ^ 2))) = 1 / (K + c / a ^ 2) := by
      field_simp [ha.ne']
    nlinarith
  have hinv_ge : K + c / a ^ 2 ≤ 1 / (a ^ 2 - y ^ 2) := by
    simpa [one_div_one_div] using one_div_le_one_div_of_le hay_pos hay_le
  have hu_ge : K ≤ 1 / (a ^ 2 - y ^ 2) - c / a ^ 2 := by linarith
  rw [sec35BoundaryPotential_eq_posPow ha hc ⟨by linarith, hy_lt⟩, posPow_apply,
    ite_eq_left_iff.mpr fun hn ↦ absurd (by linarith : 0 ≤ 1 / (a ^ 2 - y ^ 2) - c / a ^ 2) hn]
  exact (hMK.trans (by nlinarith [sq_nonneg K, sq_nonneg (K - 1)] : K ≤ K ^ 4)).trans
    (pow_le_pow_left₀ (by linarith) hu_ge 4)

/-- `sec35BoundaryPotential a c y → +∞` as `y → (-a)⁺` whenever `0 < a` and `1 ≤ c`. -/
theorem tendsto_sec35BoundaryPotential_nhdsGT_neg {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c) :
    Tendsto (sec35BoundaryPotential a c) (𝓝[>] (-a)) atTop := by
  have hneg : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] (-a)) (𝓝[<] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun y (hy : -a < y) ↦ ?_⟩
    · simpa using (continuous_neg.tendsto (-a)).mono_left nhdsWithin_le_nhds
    · change -y < a; linarith
  simpa only [Function.comp_def, sec35BoundaryPotential_neg] using
    (tendsto_sec35BoundaryPotential_nhdsLT ha hc).comp hneg

/-- Quadratic viscosity kernel `q₂ (lam - d)²` for `d ≤ lam`, vanishing above `lam`. -/
def sec35ViscKernel (lam q₂ d : ℝ) : ℝ := if d ≤ lam then q₂ * (lam - d) ^ 2 else 0
lemma sec35ViscKernel_def (lam q₂ : ℝ) :
    sec35ViscKernel lam q₂ = fun d ↦ if d ≤ lam then q₂ * (lam - d) ^ 2 else 0 := by rfl
@[simp, grind =] theorem sec35ViscKernel_apply (lam q₂ d : ℝ) :
    sec35ViscKernel lam q₂ d = if d ≤ lam then q₂ * (lam - d) ^ 2 else 0 := by rfl

private lemma sec35ViscKernel_eq_posPow (lam q₂ d : ℝ) :
    sec35ViscKernel lam q₂ d = q₂ * posPow 2 (lam - d) := by
  by_cases hd : d ≤ lam
  · simp [sec35ViscKernel_apply, posPow_apply, hd, sub_nonneg.mpr hd]
  · simp [sec35ViscKernel_apply, posPow_apply, hd, show ¬ 0 ≤ lam - d from
      fun h ↦ hd (sub_nonneg.mp h)]

/-- Global representation `sec35ViscKernel lam q₂ d = q₂ * max 0 (lam - d) ^ 2`. -/
theorem sec35ViscKernel_eq_max_sq (lam q₂ d : ℝ) :
    sec35ViscKernel lam q₂ d = q₂ * max 0 (lam - d) ^ 2 := by
  rw [sec35ViscKernel_eq_posPow, posPow_eq_max_pow (by omega)]

/-- `sec35ViscKernel lam q₂` is `C¹` on `ℝ`. -/
theorem contDiff_sec35ViscKernel (lam q₂ : ℝ) : ContDiff ℝ 1 (sec35ViscKernel lam q₂) := by
  rw [funext (sec35ViscKernel_eq_posPow lam q₂)]
  exact contDiff_const.mul ((contDiff_posPow 1).comp (by fun_prop : ContDiff ℝ 1 fun d ↦ lam - d))

/-- `sec35ViscKernel lam q₂` is `C¹` on `(L, ∞)`. -/
theorem contDiffOn_sec35ViscKernel (L lam q₂ : ℝ) :
    ContDiffOn ℝ 1 (sec35ViscKernel lam q₂) (Ioi L) := (contDiff_sec35ViscKernel lam q₂).contDiffOn

/-- Nonnegativity of `sec35ViscKernel lam q₂ d` when `0 ≤ q₂`. -/
theorem sec35ViscKernel_nonneg {lam q₂ : ℝ} (hq₂ : 0 ≤ q₂) (d : ℝ) :
    0 ≤ sec35ViscKernel lam q₂ d := by
  rw [sec35ViscKernel_eq_posPow]; exact mul_nonneg hq₂ (posPow_nonneg 2 _)

/-- `sec35ViscKernel lam q₂ d` vanishes for `d ≥ lam`. -/
theorem sec35ViscKernel_eq_zero_of_ge {lam q₂ d : ℝ} (hd : lam ≤ d) :
    sec35ViscKernel lam q₂ d = 0 := by
  rw [sec35ViscKernel_eq_posPow, posPow_eq_zero_of_nonpos (by omega) (by linarith), mul_zero]

/-- Vanishing of `sec35ViscKernel lam 0 d` when the viscosity gain vanishes (`q₂ = 0`). -/
theorem sec35ViscKernel_zero_gain (lam d : ℝ) :
    sec35ViscKernel lam 0 d = 0 := by simp [sec35ViscKernel_apply]

/-- Strict positivity of `sec35ViscKernel lam q₂` at `(L + lam) / 2` when `L < lam` and `0 < q₂`. -/
theorem sec35ViscKernel_midpoint_pos {L lam q₂ : ℝ} (hLlam : L < lam) (hq₂ : 0 < q₂) :
    0 < sec35ViscKernel lam q₂ ((L + lam) / 2) := by
  rw [sec35ViscKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]
  exact mul_pos hq₂ (sq_pos_of_pos (by linarith))

/-- Smoothed `C¹` ramp function majorizing `max 0 x` for the Newtonian cruise controller gain. -/
def sec35Ramp (ε x : ℝ) : ℝ :=
  if x ≤ -ε then 0 else if x < 0 then (x + ε) ^ 2 / (2 * ε) else (ε ^ 2 + 2 * ε * x) / (2 * ε)
lemma sec35Ramp_def (ε : ℝ) :
    sec35Ramp ε = fun x ↦ if x ≤ -ε then 0 else if x < 0 then (x + ε) ^ 2 / (2 * ε)
      else (ε ^ 2 + 2 * ε * x) / (2 * ε) := by rfl
@[simp, grind =] theorem sec35Ramp_apply (ε x : ℝ) :
    sec35Ramp ε x = if x ≤ -ε then 0 else if x < 0 then (x + ε) ^ 2 / (2 * ε)
      else (ε ^ 2 + 2 * ε * x) / (2 * ε) := by rfl

private lemma sec35Ramp_of_le {ε x : ℝ} (hx : x ≤ -ε) : sec35Ramp ε x = 0 := by
  rw [sec35Ramp_apply]; split_ifs; rfl
private lemma sec35Ramp_of_Icc {ε x : ℝ} (hε : 0 < ε) (h1 : -ε ≤ x) (h2 : x ≤ 0) :
    sec35Ramp ε x = (x + ε) ^ 2 / (2 * ε) := by
  rw [sec35Ramp_apply]; split_ifs with ha hb
  · have h := le_antisymm ha h1; subst h; ring
  · rfl
  · have h := le_antisymm h2 (not_lt.mp hb); subst h; field_simp [hε.ne']; ring
private lemma sec35Ramp_of_nonneg {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    sec35Ramp ε x = (ε ^ 2 + 2 * ε * x) / (2 * ε) := by
  rw [sec35Ramp_apply]; split_ifs with ha hb
  · exfalso; linarith
  · exfalso; linarith
  · rfl

/-- Evaluation `sec35Ramp ε 0 = ε / 2` at the origin for `0 < ε`. -/
theorem sec35Ramp_zero {ε : ℝ} (hε : 0 < ε) : sec35Ramp ε 0 = ε / 2 := by
  rw [sec35Ramp_of_nonneg hε le_rfl]; field_simp [hε.ne']; ring

/-- Exact derivative of `sec35Ramp ε` on `ℝ` for `0 < ε`. -/
theorem hasDerivAt_sec35Ramp {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (sec35Ramp ε) (max 0 (min 1 ((x + ε) / ε))) x := by
  have hquad : ∀ z : ℝ, HasDerivAt (fun y : ℝ ↦ (y + ε) ^ 2 / (2 * ε)) ((z + ε) / ε) z :=
    fun z ↦ ((((hasDerivAt_id' z).add_const ε).pow 2).div_const (2 * ε)).congr_deriv
      (by field_simp [hε.ne']; ring)
  have hlin : ∀ z : ℝ, HasDerivAt (fun y : ℝ ↦ (ε ^ 2 + 2 * ε * y) / (2 * ε)) 1 z :=
    fun z ↦ (((hasDerivAt_const z (ε ^ 2)).add
      ((hasDerivAt_id' z).const_mul (2 * ε))).div_const (2 * ε)).congr_deriv
      (by field_simp [hε.ne']; ring)
  rcases lt_trichotomy x (-ε) with hx | rfl | hx
  · rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_Iio.mem_nhds hx) fun _ (hy : _ < -ε) ↦ sec35Ramp_of_le hy.le)
  · rw [show (-ε + ε) / ε = 0 by ring, min_eq_right zero_le_one, max_self,
      ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := -ε)]
    have hq0 : HasDerivWithinAt (fun y : ℝ ↦ (y + ε) ^ 2 / (2 * ε)) 0 (Ici (-ε)) (-ε) := by
      simpa using (hquad (-ε)).hasDerivWithinAt
    exact HasDerivWithinAt.union ((hasDerivWithinAt_const (-ε) (Iic (-ε)) (0 : ℝ)).congr
      (fun _ hy ↦ sec35Ramp_of_le hy) (sec35Ramp_of_le le_rfl))
      (hq0.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (neg_lt_zero.mpr hε))))
        fun _ ⟨hy1, hy2⟩ ↦ sec35Ramp_of_Icc hε hy1 (mem_Iio.mp hy2).le)
        (sec35Ramp_of_Icc hε le_rfl (neg_lt_zero.mpr hε).le))
  · rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · rw [min_eq_right ((div_lt_one hε).mpr (by linarith)).le,
        max_eq_right (div_pos (by linarith) hε).le]
      exact (hquad x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (isOpen_Ioo.mem_nhds ⟨hx, hx0⟩) fun _ ⟨hy1, hy2⟩ ↦ sec35Ramp_of_Icc hε hy1.le hy2.le)
    · rw [zero_add, div_self hε.ne', min_self, max_eq_right zero_le_one,
        ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      have hq1 : HasDerivWithinAt (fun y : ℝ ↦ (y + ε) ^ 2 / (2 * ε)) 1 (Iic 0) 0 := by
        simpa [hε.ne'] using (hquad 0).hasDerivWithinAt
      exact HasDerivWithinAt.union (hq1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hε))))
        fun _ ⟨hy1, hy2⟩ ↦ sec35Ramp_of_Icc hε (mem_Ioi.mp hy2).le hy1)
        (sec35Ramp_of_Icc hε (neg_lt_zero.mpr hε).le le_rfl))
        ((hlin 0).hasDerivWithinAt.congr (fun _ hy ↦ sec35Ramp_of_nonneg hε hy)
          (sec35Ramp_of_nonneg hε le_rfl))
    · rw [min_eq_left ((one_lt_div hε).mpr (by linarith)).le, max_eq_right zero_le_one]
      exact (hlin x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx0)
        fun _ (hy : 0 < _) ↦ sec35Ramp_of_nonneg hε hy.le)

/-- `sec35Ramp ε` is `C¹` on `ℝ` for `0 < ε`. -/
theorem contDiff_sec35Ramp {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (sec35Ramp ε) := by
  change ContDiff ℝ ((0 + 1 : ℕ)) (sec35Ramp ε); rw [Nat.cast_succ, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_sec35Ramp hε x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv (sec35Ramp ε) = fun x ↦ max 0 (min 1 ((x + ε) / ε)) from
    funext fun x ↦ (hasDerivAt_sec35Ramp hε x).deriv, Nat.cast_zero, contDiff_zero]
  exact continuous_const.max
    (continuous_const.min ((continuous_id.add continuous_const).div_const ε))

/-- `sec35Ramp ε x` majorizes `max 0 x` everywhere on `ℝ` for `0 < ε`. -/
theorem max_le_sec35Ramp {ε : ℝ} (hε : 0 < ε) (x : ℝ) : max 0 x ≤ sec35Ramp ε x := by
  by_cases h1 : x ≤ -ε
  · rw [sec35Ramp_of_le h1]; exact max_le le_rfl (by linarith)
  · by_cases h2 : x < 0
    · rw [sec35Ramp_of_Icc hε (le_of_not_ge h1) h2.le, max_eq_left h2.le]; positivity
    · have hx0 : 0 ≤ x := not_lt.mp h2
      rw [sec35Ramp_of_nonneg hε hx0, max_eq_right hx0,
        show (ε ^ 2 + 2 * ε * x) / (2 * ε) = ε / 2 + x by field_simp [hε.ne']]
      linarith

/-- Homogeneous road geometry with constant lateral weight `p` and safety distance `L`. -/
def sec35RoadGeometry (n : ℕ) (a vMax vStar phi p L : ℝ) : RoadGeometry n :=
  { roadHalfWidth := a, vMax := vMax, vStar := vStar, phi := phi,
    p := fun _ _ ↦ p, L := fun _ _ ↦ L }
lemma sec35RoadGeometry_def (n : ℕ) (a vMax vStar phi p L : ℝ) :
    sec35RoadGeometry n a vMax vStar phi p L =
      { roadHalfWidth := a, vMax := vMax, vStar := vStar, phi := phi,
        p := fun _ _ ↦ p, L := fun _ _ ↦ L } := by rfl
@[simp, grind =] theorem roadHalfWidth_sec35RoadGeometry (n : ℕ) (a vMax vStar phi p L : ℝ) :
    (sec35RoadGeometry n a vMax vStar phi p L).roadHalfWidth = a := by rfl
@[simp, grind =] theorem vMax_sec35RoadGeometry (n : ℕ) (a vMax vStar phi p L : ℝ) :
    (sec35RoadGeometry n a vMax vStar phi p L).vMax = vMax := by rfl
@[simp, grind =] theorem vStar_sec35RoadGeometry (n : ℕ) (a vMax vStar phi p L : ℝ) :
    (sec35RoadGeometry n a vMax vStar phi p L).vStar = vStar := by rfl
@[simp, grind =] theorem phi_sec35RoadGeometry (n : ℕ) (a vMax vStar phi p L : ℝ) :
    (sec35RoadGeometry n a vMax vStar phi p L).phi = phi := by rfl
@[simp, grind =] theorem p_sec35RoadGeometry (n : ℕ) (a vMax vStar phi p L : ℝ) (i j : Fin n) :
    (sec35RoadGeometry n a vMax vStar phi p L).p i j = p := by rfl
@[simp, grind =] theorem L_sec35RoadGeometry (n : ℕ) (a vMax vStar phi p L : ℝ) (i j : Fin n) :
    (sec35RoadGeometry n a vMax vStar phi p L).L i j = L := by rfl

/-- Homogeneous potential and viscosity bundle built from `sec35PairPotential`,
`sec35BoundaryPotential`, and `sec35ViscKernel`. -/
def sec35CruisePotentials (n : ℕ) (a L lam c q₁ q₂ : ℝ) : CruisePotentials n :=
  { lam := lam, V := fun _ _ ↦ sec35PairPotential L lam q₁,
    U := fun _ ↦ sec35BoundaryPotential a c, kappa := fun _ _ ↦ sec35ViscKernel lam q₂ }
lemma sec35CruisePotentials_def (n : ℕ) (a L lam c q₁ q₂ : ℝ) :
    sec35CruisePotentials n a L lam c q₁ q₂ =
      { lam := lam, V := fun _ _ ↦ sec35PairPotential L lam q₁,
        U := fun _ ↦ sec35BoundaryPotential a c,
        kappa := fun _ _ ↦ sec35ViscKernel lam q₂ } := by rfl
@[simp, grind =] theorem lam_sec35CruisePotentials (n : ℕ) (a L lam c q₁ q₂ : ℝ) :
    (sec35CruisePotentials n a L lam c q₁ q₂).lam = lam := by rfl
@[simp, grind =] theorem V_sec35CruisePotentials (n : ℕ) (a L lam c q₁ q₂ : ℝ) (i j : Fin n) :
    (sec35CruisePotentials n a L lam c q₁ q₂).V i j = sec35PairPotential L lam q₁ := by rfl
@[simp, grind =] theorem U_sec35CruisePotentials (n : ℕ) (a L lam c q₁ q₂ : ℝ) (i : Fin n) :
    (sec35CruisePotentials n a L lam c q₁ q₂).U i = sec35BoundaryPotential a c := by rfl
@[simp, grind =] theorem kappa_sec35CruisePotentials (n : ℕ) (a L lam c q₁ q₂ : ℝ)
    (i j : Fin n) :
    (sec35CruisePotentials n a L lam c q₁ q₂).kappa i j = sec35ViscKernel lam q₂ := by rfl

/-- Admissibility of `sec35RoadGeometry`. -/
theorem isAdmissibleRoad_sec35 (n : ℕ) {a vMax vStar phi p L : ℝ} (ha : 0 < a)
    (hvStar : 0 < vStar) (hvMax : vStar < vMax) (hphi_pos : 0 < phi)
    (hphi_lt : phi < Real.pi / 2) (hcos : vStar / vMax < Real.cos phi) (hp : 1 ≤ p)
    (hL : 0 < L) : IsAdmissibleRoad (sec35RoadGeometry n a vMax vStar phi p L) := by
  rw [isAdmissibleRoad_def]
  exact ⟨ha, hvStar.trans hvMax, hvStar, hvMax, hphi_pos, hphi_lt, hcos,
    fun _ _ ↦ ⟨hp, rfl⟩, fun _ _ _ ↦ ⟨hL, rfl⟩⟩

/-- Admissibility of `sec35CruisePotentials` relative to `sec35RoadGeometry`. -/
theorem isAdmissiblePotentials_sec35 (n : ℕ) (vMax vStar phi p : ℝ) {a L lam c q₁ q₂ : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hLlam : L < lam) (hc : 1 ≤ c) (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    IsAdmissiblePotentials (sec35RoadGeometry n a vMax vStar phi p L)
      (sec35CruisePotentials n a L lam c q₁ q₂) := by
  rw [isAdmissiblePotentials_def]
  exact ⟨hL.trans hLlam, fun _ _ _ ↦ hLlam,
    fun _ _ _ ↦ tendsto_sec35PairPotential_atTop hLlam hq₁,
    fun _ _ _ _ hd ↦ sec35PairPotential_eq_zero_of_ge hd, fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ hd ↦ sec35PairPotential_nonneg hq₁.le hd,
    fun _ _ _ ↦ contDiffOn_sec35PairPotential L lam q₁,
    fun _ ↦ tendsto_sec35BoundaryPotential_nhdsGT_neg ha hc,
    fun _ ↦ tendsto_sec35BoundaryPotential_nhdsLT ha hc,
    fun _ ↦ sec35BoundaryPotential_zero ha hc,
    fun _ _ hy ↦ sec35BoundaryPotential_nonneg ha hc hy,
    fun _ ↦ contDiffOn_sec35BoundaryPotential ha hc,
    fun _ _ _ _ hd ↦ sec35ViscKernel_eq_zero_of_ge hd, fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ d _ ↦ sec35ViscKernel_nonneg hq₂ d,
    fun _ _ _ ↦ contDiffOn_sec35ViscKernel L lam q₂⟩

/-- For `q₂ = 0`, `sec35CruisePotentials` is inviscid for every vehicle count `n`. -/
theorem isInviscid_sec35_zero (n : ℕ) (a vMax vStar phi p L lam c q₁ : ℝ) :
    IsInviscid (sec35RoadGeometry n a vMax vStar phi p L)
      (sec35CruisePotentials n a L lam c q₁ 0) := by
  rw [isInviscid_iff]; intro _ _ _ d _; simp

/-- For `2 ≤ n` and `L < lam`, `sec35CruisePotentials` is inviscid if and only if `q₂ = 0`. -/
theorem isInviscid_sec35_iff {n : ℕ} (hn : 2 ≤ n) (a vMax vStar phi p : ℝ) {L lam : ℝ}
    (hLlam : L < lam) (c q₁ q₂ : ℝ) :
    IsInviscid (sec35RoadGeometry n a vMax vStar phi p L)
        (sec35CruisePotentials n a L lam c q₁ q₂) ↔ q₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun hq ↦ hq ▸ isInviscid_sec35_zero n a vMax vStar phi p L lam c q₁⟩
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by intro heq; have hv := congrArg Fin.val heq; simp [i₀, i₁] at hv
  have hmid : (sec35RoadGeometry n a vMax vStar phi p L).L i₀ i₁ < (L + lam) / 2 := by
    rw [L_sec35RoadGeometry]; linarith
  have hval := (isInviscid_iff _ _).mp h i₀ i₁ hij ((L + lam) / 2) hmid
  simp only [kappa_sec35CruisePotentials, sec35ViscKernel_apply,
    ite_eq_left_iff.mpr fun hle ↦ absurd (by linarith : (L + lam) / 2 ≤ lam) hle] at hval
  exact (mul_eq_zero.mp hval).resolve_right (pow_ne_zero 2 (by linarith))

/-- Exact evaluation of the PRCC acceleration factor `prccQ` at `v = vStar`, `θ = 0`. -/
theorem prccQ_at_setpoint {vMax vStar : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax) :
    prccQ vMax vStar vStar 0 = 1 / ((vMax - vStar) * vStar) := by
  rw [prccQ_def, Real.cos_zero]; field_simp [hvStar.ne', (sub_pos.mpr hvMax).ne']; ring

/-- Vanishing of `nccLambda` at vehicle `i` whenever all neighbors lie at distance `≥ P.lam`. -/
theorem nccLambda_eq_zero_of_lam_le {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) (g₁ : ℝ → ℝ) {w : TrafficState n} {i : Fin n}
    (hd : ∀ j ≠ i, P.lam ≤ ellipticalDist G w i j) : nccLambda G P g₁ w i = 0 := by
  rw [nccLambda_def, longForce_def, viscCoupling_def, Finset.sum_eq_zero fun j hj ↦ by
    have hij := (Finset.mem_erase.mp hj).1
    rw [hP.deriv_V_eq_zero_of_lam_le hij.symm (hd j hij), zero_mul],
    Finset.sum_eq_zero fun j hj ↦ by
      have hij := (Finset.mem_erase.mp hj).1
      rw [hP.kappa_eq_zero_of_lam_le hij.symm (hd j hij), zero_mul], sub_zero]

/-- Exact evaluation of `nccGainK` with `sec35Ramp ε` when `nccLambda = 0` and `heading = 0`. -/
theorem nccGainK_at_isolated_setpoint {n : ℕ} {G : RoadGeometry n} (P : CruisePotentials n)
    (μ₂ : ℝ) {ε : ℝ} (g₁ : ℝ → ℝ) {w : TrafficState n} {i : Fin n}
    (hvStar : 0 < G.vStar) (hvMax : G.vStar < G.vMax) (hε : 0 < ε)
    (hΛ : nccLambda G P g₁ w i = 0) (hθ : heading w i = 0) :
    nccGainK G P μ₂ (sec35Ramp ε) g₁ w i =
      μ₂ + (G.vMax / (G.vStar * (G.vMax - G.vStar))) * (ε / 2) := by
  rw [nccGainK_def, hΛ, hθ, Real.cos_zero, neg_zero, sec35Ramp_zero hε]
  field_simp [hvStar.ne', (sub_pos.mpr hvMax).ne']; ring
end ConcretePotentials

end Papers.arxiv_2203_02788
