module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhang, "Finite-time enclosing control
   for multiple moving targets: a continuous estimator approach", arXiv:2202.00347,
   https://arxiv.org/abs/2202.00347. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00347.Controller
public import Papers.arxiv_2202_00347.ControllerModel
public import Papers.arxiv_2202_00347.Estimator
public import Papers.arxiv_2202_00347.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Literal Theorem 4 Case-1 Counterexamples and Coupled Non-Vacuity Witness

Provides the inhabited Case-1 counterexamples and non-vacuity witness for Section V.A Theorem 4
(, `contineous_main.tex:573–595`) in Liang
Zhang, *"Finite-time enclosing control for multiple moving targets: a continuous estimator
approach"* (`arXiv:2202.00347`):

1. `theorem4_reversed_order_counterexample`: `n = 3` steady rotating trajectory satisfying every
   assumption of Theorem 4 globally in time with reversed follower cyclic order, yielding
   `estRadiusErr ≡ 0` and `estAngleErr ≡ 1` (`|estIncludedAngle - a_i| ≡ 2π/3`) for all `t ≥ 0`.
2. `theorem4_overtaking_counterexample`: `n = 2` inhabited pre-overtaking closed-loop trajectory
   starting from strictly CCW cyclic ordered initial state `ρ'_0(0) = 1/4 < ρ'_1(0) = 4 = ρ_d` and
   `θ̄'_0(0) = π/10` (`1 < T₂`), solved on `[0, t*]` via 1D Picard--Lindelöf until angular
   collision `estIncludedAngle (pF t*) (r t*) 0 = 0` (`¬ IsStrictCyclicCCWOrder`) occurs at
   `0 < t* < 1 < T₂`.
3. `enclosingController_nonvacuous_witness`: `n = 2` coupled closed-loop trajectory with strictly
   nonzero initial radial and angular errors settling in finite time.
-/

public section

namespace Papers.arxiv_2202_00347

open Filter MeasureTheory Set Topology

private lemma norm_mkVec2_cos_sin (ψ : ℝ) :
    ‖mkVec2 (Real.cos ψ) (Real.sin ψ)‖ = 1 := by
  rw [norm_vec2_eq_sqrt, mkVec2_apply_zero, mkVec2_apply_one, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma polar_vec2_geom {ρ ψ : ℝ} (hρ : 0 < ρ) :
    let v : Vec2 := ρ • mkVec2 (Real.cos ψ) (Real.sin ψ)
    v ≠ 0 ∧ ‖v‖ = ρ ∧
      unitRadial v = mkVec2 (Real.cos ψ) (Real.sin ψ) ∧
      unitTangential v = mkVec2 (-Real.sin ψ) (Real.cos ψ) := by
  intro v
  have hnorm : ‖v‖ = ρ := by
    dsimp [v]; rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_mkVec2_cos_sin, mul_one]
  have hne : v ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hρ)
  have hur : unitRadial v = mkVec2 (Real.cos ψ) (Real.sin ψ) := by
    rw [unitRadial_apply, hnorm]; dsimp [v]
    rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have hut : unitTangential v = mkVec2 (-Real.sin ψ) (Real.cos ψ) := by
    rw [unitTangential_apply, hnorm]; ext k
    fin_cases k <;> simp [v, PiLp.smul_apply, smul_eq_mul, mkVec2_apply_zero, mkVec2_apply_one,
      inv_mul_cancel_left₀ hρ.ne']
  exact ⟨hne, hnorm, hur, hut⟩

private lemma hasDerivAt_polar_vec2 {ρ θ : ℝ → ℝ} {ρ' θ' t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hθ : HasDerivAt θ θ' t) (hρ_pos : 0 < ρ t) :
    let p : ℝ → Vec2 := fun s ↦ ρ s • mkVec2 (Real.cos (θ s)) (Real.sin (θ s))
    p t ≠ 0 ∧ ‖p t‖ = ρ t ∧
      unitRadial (p t) = mkVec2 (Real.cos (θ t)) (Real.sin (θ t)) ∧
      unitTangential (p t) = mkVec2 (-Real.sin (θ t)) (Real.cos (θ t)) ∧
      HasDerivAt p (ρ' • unitRadial (p t) + (ρ t * θ') • unitTangential (p t)) t := by
  intro p
  obtain ⟨hne, hnorm, hur, hut⟩ := polar_vec2_geom (ψ := θ t) hρ_pos
  refine ⟨hne, hnorm, hur, hut, ?_⟩
  let e₀ : Vec2 := mkVec2 1 0
  let e₁ : Vec2 := mkVec2 0 1
  have hp_eq : p = fun s ↦ (ρ s * Real.cos (θ s)) • e₀ + (ρ s * Real.sin (θ s)) • e₁ := by
    funext s; ext k; fin_cases k <;> simp [p, e₀, e₁]
  have hsum := ((hρ.fun_mul hθ.cos).smul_const e₀).fun_add ((hρ.fun_mul hθ.sin).smul_const e₁)
  rw [← hp_eq] at hsum
  refine hsum.congr_deriv ?_
  ext k; rw [hur, hut]; fin_cases k <;> simp [e₀, e₁] <;> ring

private lemma trivial_zero_estimator_setup (n : ℕ) [NeZero n]
    [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] :
    let G : SimpleGraph (Fin n) := ⊤
    let obs : Fin n → Fin 1 → Prop := fun _ _ ↦ True
    let pL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ 0
    let vL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ 0
    let Φ : ℝ → Fin n → Vec2 := fun _ _ ↦ 0
    let r : ℝ → Fin n → Vec2 := fun _ _ ↦ 0
    UndirectedConnectedTopology G ∧ LeastObservation obs ∧
      BoundedLeaderVelocity 1 vL 1 ∧ IsLeaderTrajectory 1 pL vL ∧
      IsContinuousEstimatorTraj G obs pL 1 ((3 : ℕ) / (1 : ℕ)) Φ r ∧
      ∑ i : Fin n, Φ 0 i = 0 ∧
      ∀ t i, estimatorStateDeriv G obs vL 1 ((3 : ℕ) / (1 : ℕ)) r t i = 0 := by
  intro G obs pL vL Φ r
  classical
  have hG : UndirectedConnectedTopology G := by
    rw [undirectedConnectedTopology_iff]
    exact ⟨fun u v ↦ if h : u = v then ⟨h ▸ .nil⟩ else ⟨.cons h .nil⟩⟩
  have hobs : LeastObservation obs := fun _ ↦ ⟨0, (mem_observingFollowers obs 0 _).mpr trivial⟩
  have hv : BoundedLeaderVelocity 1 vL 1 := ⟨zero_lt_one, fun _ _ _ ↦ by simp [vL]⟩
  have hp : IsLeaderTrajectory 1 pL vL := fun _ t _ ↦ hasDerivAt_const t (0 : Vec2)
  have hpart : ∀ t i, observedTargetPart obs (pL t) i = 0 := fun _ _ ↦ by
    simp [observedTargetPart_apply, pL]
  have hest_rhs : ∀ t i, estimatorPhiRhs G 1 ((3 : ℕ) / (1 : ℕ)) (r t) i = 0 := fun _ _ ↦ by
    simp [estimatorPhiRhs_apply, r, vecSignedPow_zero]
  have hest : IsContinuousEstimatorTraj G obs pL 1 ((3 : ℕ) / (1 : ℕ)) Φ r := by
    rw [isContinuousEstimatorTraj_iff]
    refine ⟨fun i t _ ↦ by dsimp [r, Φ]; rw [hpart t i, zero_add], fun i t _ ↦ ?_⟩
    rw [hest_rhs t i]; exact hasDerivAt_const t (0 : Vec2)
  refine ⟨hG, hobs, hv, hp, hest, by simp [Φ], fun t i ↦ ?_⟩
  rw [estimatorStateDeriv_apply, hest_rhs t i, observedTargetPart_apply]; simp [vL]

private lemma polar_closedLoop_of_zero_r {n : ℕ} [NeZero n] {P : SpacingPattern n}
    {k_z α₂ k_δ α₃ : ℝ} {ρ : ℝ → ℝ} {θ : Fin n → ℝ → ℝ} {pF r rDot : ℝ → Fin n → Vec2}
    (hpF : ∀ t i, pF t i = ρ t • mkVec2 (Real.cos (θ i t)) (Real.sin (θ i t)))
    (hr : r = fun _ _ ↦ 0) (hrDot : ∀ t i, rDot t i = 0)
    (hρ_pos : ∀ t : ℝ, 0 < ρ t)
    (hρ_deriv : ∀ t ≥ 0, HasDerivAt ρ (enclosingRadialCtrl k_z α₂ (ρ t - P.desiredRadius)) t)
    (hθ_deriv : ∀ t ≥ 0, ∀ i : Fin n, HasDerivAt (θ i)
      (enclosingAngularCtrl k_δ α₃ P.desiredAngularVel
        (estAngleErr P (pF t) (r t) i) / ρ t) t) :
    IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot := by
  subst hr
  have hrel : ∀ t i, estRelPos (pF t) (fun _ ↦ 0) i = pF t i := fun t i ↦ by
    rw [estRelPos_apply, sub_zero]
  have hrad : ∀ t i, estRadius (pF t) (fun _ ↦ 0) i = ρ t := fun t i ↦ by
    rw [estRadius_apply, hrel t i, hpF t i]; exact (polar_vec2_geom (hρ_pos t)).2.1
  refine isEnclosingClosedLoop_iff.mpr
    ⟨fun i t _ ↦ by rw [hrel t i, hpF t i]; exact (polar_vec2_geom (hρ_pos t)).1,
      fun _ ↦ continuousOn_const,
      fun i t _ ↦ by rw [hrDot t i]; exact hasDerivAt_const t (0 : Vec2),
      fun i t ht ↦ ?_⟩
  have hraw := hasDerivAt_polar_vec2 (hρ_deriv t ht) (hθ_deriv t ht i) (hρ_pos t)
  have hfun : (fun s ↦ ρ s • mkVec2 (Real.cos (θ i s)) (Real.sin (θ i s))) = fun s ↦ pF s i :=
    funext fun s ↦ (hpF s i).symm
  rw [hfun] at hraw
  refine hraw.2.2.2.2.congr_deriv ?_
  rw [enclosingCtrl_apply, hrDot t i, add_zero, hrel t i, estRadiusErr_apply, hrad t i,
    mul_div_cancel₀ _ (hρ_pos t).ne']

private lemma hasDerivAt_max_rpow_three_halves (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max (a - s) 0) ^ (3 / 2 : ℝ))
      (-(3 / 2 : ℝ) * ODE.signedPow (1 / 3) ((max (a - t) 0) ^ (3 / 2 : ℝ))) t := by
  let f : ℝ → ℝ := fun s ↦ (max (a - s) 0) ^ (3 / 2 : ℝ)
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · have hev : f =ᶠ[𝓝 t] fun s ↦ (a - s) ^ (3 / 2 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s (hs : s < a)
      dsimp [f]; rw [max_eq_left (by linarith)]
    have hsub : HasDerivAt (fun s : ℝ ↦ a - s) (-1) t := by
      simpa using (hasDerivAt_const t a).fun_sub (hasDerivAt_id t)
    have hcomp := ((Real.hasDerivAt_rpow_const (Or.inl (by linarith : a - t ≠ 0))).comp t hsub
      ).congr_of_eventuallyEq hev
    refine hcomp.congr_deriv ?_
    have hat : 0 < a - t := by linarith
    rw [max_eq_left hat.le, ODE.signedPow_of_pos (Real.rpow_pos_of_pos hat _),
      ← Real.rpow_mul hat.le]; norm_num
  · have hf_t : f t = 0 := by dsimp [f]; rw [sub_self, max_self, Real.zero_rpow (by norm_num)]
    rw [show -(3 / 2 : ℝ) * ODE.signedPow (1 / 3) ((max (t - t) 0) ^ (3 / 2 : ℝ)) = 0 by
      rw [sub_self, max_self, Real.zero_rpow (by norm_num), ODE.signedPow_zero, mul_zero]]
    refine hasDerivAt_iff_tendsto_slope.mpr ?_
    have hcont : ContinuousAt (fun s : ℝ ↦ |s - t| ^ (1 / 2 : ℝ)) t :=
      ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦
        Or.inr (by norm_num)).continuousAt
    have hlim : Tendsto (fun s : ℝ ↦ |s - t| ^ (1 / 2 : ℝ)) (𝓝[≠] t) (𝓝 0) :=
      ((show |t - t| ^ (1 / 2 : ℝ) = 0 by rw [sub_self, abs_zero, Real.zero_rpow (by norm_num)])
        ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun s (_ : s ≠ t) ↦ ?_) hlim
    rw [slope_def_field, show max (t - t) 0 ^ (3 / 2 : ℝ) = 0 from hf_t, sub_zero,
      Real.norm_eq_abs, abs_div]
    rcases le_or_gt t s with hle | hlt
    · rw [max_eq_right (by linarith), Real.zero_rpow (by norm_num), abs_zero, zero_div]
      exact Real.rpow_nonneg (abs_nonneg _) _
    · have hts : 0 < t - s := by linarith
      rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _), max_eq_left hts.le,
        show (t - s) ^ (3 / 2 : ℝ) = (t - s) * (t - s) ^ (1 / 2 : ℝ) by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hts, Real.rpow_one],
        show |s - t| = t - s by rw [abs_sub_comm, abs_of_pos hts], mul_div_cancel_left₀ _ hts.ne']
  · have hev : f =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hgt] with s (hs : a < s)
      dsimp [f]; rw [max_eq_right (by linarith), Real.zero_rpow (by norm_num)]
    rw [show -(3 / 2 : ℝ) * ODE.signedPow (1 / 3) ((max (a - t) 0) ^ (3 / 2 : ℝ)) = 0 by
      rw [max_eq_right (by linarith), Real.zero_rpow (by norm_num), ODE.signedPow_zero, mul_zero]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- **Case-1 counterexample to literal Theorem 4 (reversed follower ordering)**: for $n = 3$,
$m = 1$, $\mathbb{P} = \{1, 8, [2\pi/3, 2\pi/3, 2\pi/3]^T\}$, $\mathbf{r} \equiv \bar{\mathbf{p}}^t
\equiv 0$, and initial angles $[0, -2\pi/3, 2\pi/3]^T$ rotating smoothly at constant radius $8$
and angular speed $\omega = (k_\delta + 1)/8$, every assumption of Theorem 4 holds while
$\bar{\theta}'_i(t) \equiv 4\pi/3$, $\delta_i(t) \equiv 1$, and
$|\bar{\theta}'_i(t) - a_i| \equiv 2\pi/3$ for all $t \ge 0$. -/
theorem theorem4_reversed_order_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (obs : Fin 3 → Fin 1 → Prop) (_ : DecidableRel obs)
      (P : SpacingPattern 3) (pL vL : ℝ → Fin 1 → Vec2) (Φ r pF : ℝ → Fin 3 → Vec2)
      (β k_e k_z k_δ : ℝ) (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ),
      UndirectedConnectedTopology G ∧ LeastObservation obs ∧
        BoundedLeaderVelocity 1 vL β ∧ IsLeaderTrajectory 1 pL vL ∧
        (∀ t ≥ 0, IsAdmissiblePattern P (pL t)) ∧
        0 < k_e ∧ Odd p₁ ∧ Odd q₁ ∧ 0 < q₁ ∧ q₁ < p₁ ∧
        0 < k_z ∧ Odd p₂ ∧ Odd q₂ ∧ 0 < q₂ ∧ q₂ < p₂ ∧
        0 < k_δ ∧ Odd p₃ ∧ Odd q₃ ∧ 1 < q₃ ∧ q₃ < p₃ ∧
        IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r ∧
        ∑ i : Fin 3, Φ 0 i = 0 ∧
        IsEnclosingClosedLoop P k_z ((p₂ : ℝ) / q₂) k_δ ((p₃ : ℝ) / q₃) pF r
          (estimatorStateDeriv G obs vL k_e ((p₁ : ℝ) / q₁) r) ∧
        (∀ t ≥ 0, ∀ i : Fin 3, estRadius (pF t) (r t) i = P.desiredRadius) ∧
        (∀ t ≥ 0, ∀ i : Fin 3, estAngleErr P (pF t) (r t) i = 1) ∧
        (∀ t ≥ 0, ∀ i : Fin 3,
          |estIncludedAngle (pF t) (r t) i - P.desiredAngles i| = 2 * Real.pi / 3) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let obs : Fin 3 → Fin 1 → Prop := fun _ _ ↦ True
  let P : SpacingPattern 3 := ⟨1, 8, ![2 * Real.pi / 3, 2 * Real.pi / 3, 2 * Real.pi / 3]⟩
  let pL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ 0
  let vL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ 0
  let Φ : ℝ → Fin 3 → Vec2 := fun _ _ ↦ 0
  let r : ℝ → Fin 3 → Vec2 := fun _ _ ↦ 0
  let θ₀ : Fin 3 → ℝ := ![0, -(2 * Real.pi / 3), 2 * Real.pi / 3]
  let ω : ℝ := 1 / 4
  let θ : Fin 3 → ℝ → ℝ := fun i t ↦ ω * t + θ₀ i
  let pF : ℝ → Fin 3 → Vec2 := fun t i ↦ (8 : ℝ) • mkVec2 (Real.cos (θ i t)) (Real.sin (θ i t))
  obtain ⟨hG, hobs, hv, hp, hest, hΦ0, hdot0⟩ := trivial_zero_estimator_setup 3
  have hpi : 0 < Real.pi := Real.pi_pos
  have hP : ∀ t ≥ 0, IsAdmissiblePattern P (pL t) := fun _ _ ↦
    ⟨zero_lt_one, by norm_num [P],
      fun i ↦ by fin_cases i <;> exact div_pos (mul_pos two_pos hpi) (by norm_num),
      by simp [P, Fin.sum_univ_three]; ring, fun _ ↦ by simp [P, pL, leaderAveragePos_def]⟩
  have hrad : ∀ t : ℝ, ∀ i : Fin 3, estRadius (pF t) (r t) i = 8 := fun t i ↦ by
    rw [estRadius_apply, estRelPos_apply]; simp only [r, sub_zero]
    exact (polar_vec2_geom (ψ := θ i t) (by norm_num)).2.1
  have hinc : ∀ t : ℝ, ∀ i : Fin 3, estIncludedAngle (pF t) (r t) i = 4 * Real.pi / 3 := by
    intro t i
    have hrep : ∀ j : Fin 3, estRelPos (pF t) (r t) j =
        ‖estRelPos (pF t) (r t) j‖ • mkVec2 (Real.cos (θ j t)) (Real.sin (θ j t)) := fun j ↦ by
      rw [← estRadius_apply, hrad t j, estRelPos_apply]; simp [r, pF]
    have hne : ∀ j : Fin 3, estRelPos (pF t) (r t) j ≠ 0 := fun j ↦ by
      rw [estRelPos_apply]; simp only [r, sub_zero]
      exact (polar_vec2_geom (ψ := θ j t) (by norm_num)).1
    let k : Fin 3 → ℤ := ![1, 0, 1]
    have hcn : ∀ j : Fin 3, cyclicNext j = ![1, 2, 0] j := fun j ↦ by fin_cases j <;> decide
    have hmem : θ (cyclicNext i) t - θ i t + (k i : ℝ) * (2 * Real.pi) ∈
        Set.Ico 0 (2 * Real.pi) := by
      rw [hcn i]; fin_cases i <;> · dsimp [θ, θ₀, k]; exact ⟨by linarith, by linarith⟩
    have heq := includedAngle_eq_lift_diff_of_mem_Ico (estRelPos (pF t) (r t)) i
      (hne i) (hne (cyclicNext i)) (hrep i) (hrep (cyclicNext i)) hmem
    rw [estIncludedAngle_apply, estRelAngle_def, heq, hcn i]
    fin_cases i <;> · dsimp [θ, θ₀, k]; ring
  have herr_d : ∀ t : ℝ, ∀ i : Fin 3, estAngleErr P (pF t) (r t) i = 1 := fun t i ↦ by
    rw [estAngleErr_apply, hinc t i, show P.desiredAngles i = 2 * Real.pi / 3 by
      fin_cases i <;> simp [P]]
    field_simp [hpi.ne']; ring
  have hcl := polar_closedLoop_of_zero_r (P := P) (k_z := 1) (α₂ := (3 : ℕ) / (1 : ℕ))
    (k_δ := 1) (α₃ := (5 : ℕ) / (3 : ℕ)) (ρ := fun _ ↦ 8) (θ := θ) (pF := pF) (r := r)
    (rDot := estimatorStateDeriv G obs vL 1 ((3 : ℕ) / (1 : ℕ)) r)
    (fun _ _ ↦ rfl) rfl hdot0 (fun _ ↦ by norm_num)
    (fun t _ ↦ by
      rw [enclosingRadialCtrl_apply, show (8 : ℝ) - P.desiredRadius = 0 by simp [P],
        ODE.signedPow_zero, mul_zero]; exact hasDerivAt_const t (8 : ℝ))
    (fun t _ i ↦ by
      rw [enclosingAngularCtrl_apply, herr_d t i, ODE.signedPow_one_right,
        show P.desiredAngularVel = 1 by rfl, show (1 * 1 + 1 : ℝ) / 8 = ω by dsimp [ω]; norm_num]
      simpa [θ] using ((hasDerivAt_id t).const_mul ω).add_const (θ₀ i))
  refine ⟨G, inferInstance, obs, inferInstance, P, pL, vL, Φ, r, pF,
    1, 1, 1, 1, 3, 1, 3, 1, 5, 3,
    hG, hobs, hv, hp, hP, zero_lt_one, ⟨1, by decide⟩, ⟨0, by decide⟩, Nat.zero_lt_one,
    by decide, zero_lt_one, ⟨1, by decide⟩, ⟨0, by decide⟩, Nat.zero_lt_one, by decide,
    zero_lt_one, ⟨2, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
    hest, hΦ0, hcl, fun t _ i ↦ hrad t i, fun t _ i ↦ herr_d t i, fun t _ i ↦ ?_⟩
  rw [hinc t i, show P.desiredAngles i = 2 * Real.pi / 3 by fin_cases i <;> simp [P],
    show 4 * Real.pi / 3 - 2 * Real.pi / 3 = 2 * Real.pi / 3 by ring, abs_of_pos (by positivity)]

private noncomputable def overtakingRho0 (t : ℝ) : ℝ :=
  4 - (max ((15 / 4 : ℝ) ^ (2 / 3 : ℝ) - t / 15) 0) ^ (3 / 2 : ℝ)

private lemma overtakingRho0_zero : overtakingRho0 0 = 1 / 4 := by
  have hc_pos : (0 : ℝ) < (15 / 4 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hc_pow : ((15 / 4 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = 15 / 4 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 15 / 4)]; norm_num
  dsimp only [overtakingRho0]
  rw [zero_div, sub_zero, max_eq_left hc_pos.le, hc_pow]; norm_num

private lemma overtakingRho0_cont : Continuous overtakingRho0 :=
  continuous_const.sub
    (((continuous_const.sub (continuous_id.div_const 15)).max continuous_const).rpow_const
      fun _ ↦ Or.inr (by norm_num))

private lemma overtakingRho0_deriv (t : ℝ) :
    HasDerivAt overtakingRho0
      ((1 / 10 : ℝ) * ODE.signedPow (1 / 3) (4 - overtakingRho0 t)) t := by
  have hcomp := (hasDerivAt_max_rpow_three_halves ((15 / 4 : ℝ) ^ (2 / 3 : ℝ)) (t / 15)).comp t
    ((hasDerivAt_id t).div_const 15)
  refine (hasDerivAt_const t (4 : ℝ) |>.sub hcomp).congr_deriv ?_
  dsimp only [overtakingRho0]; rw [sub_sub_cancel]; ring

private lemma overtakingRho0_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 / 4 ≤ overtakingRho0 t ∧ overtakingRho0 t ≤ 4 := by
  let c₀ : ℝ := (15 / 4 : ℝ) ^ (2 / 3 : ℝ)
  have hc_pos : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hc_pow : c₀ ^ (3 / 2 : ℝ) = 15 / 4 := by
    dsimp only [c₀]; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 15 / 4)]; norm_num
  have hmax_le : max (c₀ - t / 15) 0 ≤ c₀ := max_le (by linarith) hc_pos.le
  have hrpow_le : (max (c₀ - t / 15) 0) ^ (3 / 2 : ℝ) ≤ 15 / 4 :=
    (Real.rpow_le_rpow (le_max_right _ _) hmax_le (by norm_num)).trans_eq hc_pow
  have hrpow_nn : 0 ≤ (max (c₀ - t / 15) 0) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (le_max_right _ _) _
  dsimp only [overtakingRho0]; exact ⟨by linarith, by linarith⟩

private lemma overtakingRho0_Icc_ub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 55)) :
    overtakingRho0 t ≤ 3 / 10 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · linarith [overtakingRho0_zero]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope overtakingRho0
      (fun s ↦ (1 / 10 : ℝ) * ODE.signedPow (1 / 3) (4 - overtakingRho0 s)) ht_pos
      overtakingRho0_cont.continuousOn (fun s _ ↦ overtakingRho0_deriv s)
    have hc_bd := overtakingRho0_bounds hc.1.le
    have h4_bd : 0 ≤ 4 - overtakingRho0 c ∧ 4 - overtakingRho0 c ≤ 8 := ⟨by linarith, by linarith⟩
    have h8_pow : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hsp_le : ODE.signedPow (1 / 3) (4 - overtakingRho0 c) ≤ 2 := by
      rw [ODE.signedPow_of_nonneg (by norm_num) h4_bd.1]
      exact (Real.rpow_le_rpow h4_bd.1 h4_bd.2 (by norm_num)).trans_eq h8_pow
    have hslope_le : (overtakingRho0 t - overtakingRho0 0) / t ≤ 1 / 5 := by
      simpa [sub_zero] using hslope.symm.trans_le (by nlinarith)
    have hmul := (div_le_iff₀ ht_pos).mp hslope_le
    nlinarith [overtakingRho0_zero, ht.2]

private lemma overtaking_angle_system :
    ∃ (u θ₀ θ₁ : ℝ → ℝ) (tstar : ℝ),
      0 < tstar ∧ tstar < 1 / 55 ∧ u 0 = Real.pi / 10 ∧ u tstar = 0 ∧
      (∀ t ∈ Ico 0 tstar, 0 < u t ∧ u t ≤ Real.pi / 10) ∧
      Continuous θ₀ ∧ Continuous θ₁ ∧ (∀ t ∈ Icc 0 tstar, θ₁ t - θ₀ t = u t) ∧
      ∀ t ∈ Ico 0 tstar,
        HasDerivAt θ₀ ((-(1 - u t / Real.pi) ^ (1 / 3 : ℝ) + 10) / overtakingRho0 t) t ∧
        HasDerivAt θ₁ (((1 - u t / Real.pi) ^ (1 / 3 : ℝ) + 10) / 4) t := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi : 0 < Real.pi := Real.pi_pos
  let lo : ℝ := Real.pi / 10 - 3 / 4
  let hi : ℝ := Real.pi / 10 + 3 / 4
  have hlo_lt_hi : lo < hi := by dsimp [lo, hi]; linarith
  let clamp : ℝ → ℝ := fun u ↦ max lo (min hi u)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Icc lo hi := fun u ↦ by
    refine ⟨le_max_left _ _, max_le hlo_lt_hi.le (min_le_left _ _)⟩
  have hclamp_lip : ∀ u v : ℝ, |clamp u - clamp v| ≤ |u - v| := fun u v ↦ by
    have hmin : ∀ a b : ℝ, |min hi a - min hi b| ≤ |a - b| := fun a b ↦ by
      rcases le_total a hi with ha | ha <;> rcases le_total b hi with hb | hb
      · rw [min_eq_right ha, min_eq_right hb]
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.mpr ha), neg_sub,
          abs_of_nonpos (sub_nonpos.mpr (ha.trans hb)), neg_sub]; linarith
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb),
          abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    have hmax : ∀ a b : ℝ, |max lo a - max lo b| ≤ |a - b| := fun a b ↦ by
      rcases le_total a lo with ha | ha <;> rcases le_total b lo with hb | hb
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (sub_nonpos.mpr hb), neg_sub,
          abs_of_nonpos (sub_nonpos.mpr (ha.trans hb)), neg_sub]; linarith
      · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (sub_nonneg.mpr ha),
          abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
      · rw [max_eq_right ha, max_eq_right hb]
    dsimp only [clamp]
    exact (hmax (min hi u) (min hi v)).trans (hmin u v)
  let hfn : ℝ → ℝ := fun w ↦ (1 - w / Real.pi) ^ (1 / 3 : ℝ)
  let g : ℝ → ℝ := fun u ↦ hfn (clamp u)
  have hw_Icc : ∀ w ∈ Icc lo hi, 1 / 2 ≤ 1 - w / Real.pi ∧ 1 - w / Real.pi ≤ 2 := by
    intro w hw
    have hlo' : Real.pi / 10 - 3 / 4 ≤ w := hw.1
    have hhi' : w ≤ Real.pi / 10 + 3 / 4 := hw.2
    have hdiv1 : w / Real.pi ≤ 1 / 2 := (div_le_iff₀ hpi).mpr (by linarith)
    have hdiv2 : -1 ≤ w / Real.pi := (le_div_iff₀ hpi).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hw_half_le : ∀ w ∈ Icc lo hi, 1 / 2 ≤ (1 - w / Real.pi) ^ (2 / 3 : ℝ) := fun w hw ↦ by
    have h12 := (hw_Icc w hw).1
    have hsq : (1 / 8 : ℝ) ≤ (1 - w / Real.pi) ^ (2 : ℕ) := by nlinarith
    have hpow := Real.rpow_le_rpow (by norm_num) hsq (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hl : ((1 / 8 : ℝ)) ^ (1 / 3 : ℝ) = 1 / 2 := by
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have hr : ((1 - w / Real.pi) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) = (1 - w / Real.pi) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (1 - w / Real.pi) 2, ← Real.rpow_mul (by linarith)]; norm_num
    linarith
  have hg_bd : ∀ u : ℝ, 0 ≤ g u ∧ g u ≤ 2 := fun u ↦ by
    have hIcc := hw_Icc (clamp u) (hclamp_mem u)
    have h8 : 1 - clamp u / Real.pi ≤ 8 := by linarith [hIcc.2]
    have h8_pow : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
        ← Real.rpow_mul (by norm_num)]; norm_num
    exact ⟨Real.rpow_nonneg (by linarith [hIcc.1]) _,
      (Real.rpow_le_rpow (by linarith [hIcc.1]) h8 (by norm_num)).trans_eq h8_pow⟩
  have hhfn_deriv : ∀ w ∈ Icc lo hi,
      HasDerivAt hfn ((1 / 3 : ℝ) * (1 - w / Real.pi) ^ ((1 / 3 : ℝ) - 1) * (-Real.pi⁻¹)) w :=
    fun w hw ↦ by
      have hpos : 0 < 1 - w / Real.pi := by linarith [(hw_Icc w hw).1]
      have hsub : HasDerivAt (fun x ↦ 1 - x / Real.pi) (-Real.pi⁻¹) w :=
        ((hasDerivAt_const w (1 : ℝ)).fun_sub ((hasDerivAt_id w).div_const Real.pi)).congr_deriv
          (by ring)
      exact (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp w hsub
  have hhfn_lip : ∀ w₁ ∈ Icc lo hi, ∀ w₂ ∈ Icc lo hi,
      |hfn w₁ - hfn w₂| ≤ (1 / 4 : ℝ) * |w₁ - w₂| := by
    intro w₁ hw₁ w₂ hw₂
    rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
    · have hcont : ContinuousOn hfn (Icc w₁ w₂) := fun w hw ↦
        (hhfn_deriv w ⟨hw₁.1.trans hw.1, hw.2.trans hw₂.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope hfn _ hlt hcont
        fun w hw ↦ hhfn_deriv w ⟨hw₁.1.trans hw.1.le, hw.2.le.trans hw₂.2⟩
      have hc_mem : c ∈ Icc lo hi := ⟨hw₁.1.trans hc.1.le, hc.2.le.trans hw₂.2⟩
      have hpos : 0 < 1 - c / Real.pi := by linarith [(hw_Icc c hc_mem).1]
      have hexp : (1 - c / Real.pi) ^ ((1 / 3 : ℝ) - 1) =
          ((1 - c / Real.pi) ^ (2 / 3 : ℝ))⁻¹ := by
        rw [show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hpos.le]
      have hinv_le : ((1 - c / Real.pi) ^ (2 / 3 : ℝ))⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpos _)]
        linarith [hw_half_le c hc_mem]
      have hder_bd : |(1 / 3 : ℝ) * (1 - c / Real.pi) ^ ((1 / 3 : ℝ) - 1) * (-Real.pi⁻¹)| ≤
          1 / 4 := by
        rw [hexp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
          abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hpos _)), abs_neg,
          abs_of_pos (inv_pos.mpr hpi)]
        have hpi_inv : Real.pi⁻¹ < 1 / 3 := by rw [inv_lt_iff_one_lt_mul₀ hpi]; linarith
        nlinarith [inv_pos.mpr hpi]
      have hdiff : hfn w₂ - hfn w₁ =
          ((1 / 3 : ℝ) * (1 - c / Real.pi) ^ ((1 / 3 : ℝ) - 1) * (-Real.pi⁻¹)) * (w₂ - w₁) :=
        (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
      rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm w₂ w₁]
      exact mul_le_mul_of_nonneg_right hder_bd (abs_nonneg _)
    · simp
    · have hcont : ContinuousOn hfn (Icc w₂ w₁) := fun w hw ↦
        (hhfn_deriv w ⟨hw₂.1.trans hw.1, hw.2.trans hw₁.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope hfn _ hgt hcont
        fun w hw ↦ hhfn_deriv w ⟨hw₂.1.trans hw.1.le, hw.2.le.trans hw₁.2⟩
      have hc_mem : c ∈ Icc lo hi := ⟨hw₂.1.trans hc.1.le, hc.2.le.trans hw₁.2⟩
      have hpos : 0 < 1 - c / Real.pi := by linarith [(hw_Icc c hc_mem).1]
      have hexp : (1 - c / Real.pi) ^ ((1 / 3 : ℝ) - 1) =
          ((1 - c / Real.pi) ^ (2 / 3 : ℝ))⁻¹ := by
        rw [show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hpos.le]
      have hinv_le : ((1 - c / Real.pi) ^ (2 / 3 : ℝ))⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpos _)]
        linarith [hw_half_le c hc_mem]
      have hder_bd : |(1 / 3 : ℝ) * (1 - c / Real.pi) ^ ((1 / 3 : ℝ) - 1) * (-Real.pi⁻¹)| ≤
          1 / 4 := by
        rw [hexp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
          abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hpos _)), abs_neg,
          abs_of_pos (inv_pos.mpr hpi)]
        have hpi_inv : Real.pi⁻¹ < 1 / 3 := by rw [inv_lt_iff_one_lt_mul₀ hpi]; linarith
        nlinarith [inv_pos.mpr hpi]
      have hdiff : hfn w₁ - hfn w₂ =
          ((1 / 3 : ℝ) * (1 - c / Real.pi) ^ ((1 / 3 : ℝ) - 1) * (-Real.pi⁻¹)) * (w₁ - w₂) :=
        (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hslope.symm
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right hder_bd (abs_nonneg _)
  have hg_lip : ∀ u v : ℝ, |g u - g v| ≤ (1 / 4 : ℝ) * |u - v| := fun u v ↦
    (hhfn_lip _ (hclamp_mem u) _ (hclamp_mem v)).trans
      (mul_le_mul_of_nonneg_left (hclamp_lip u v) (by norm_num))
  have hg_cont : Continuous g :=
    (continuous_const.sub
      ((continuous_const.max (continuous_const.min continuous_id)).div_const Real.pi)).rpow_const
      fun _ ↦ Or.inr (by norm_num)
  let f : ℝ → ℝ → ℝ := fun t u ↦ (g u + 10) / 4 - (-g u + 10) / overtakingRho0 t
  have hf_lip : ∀ t ∈ Icc (0 : ℝ) (1 / 55),
      LipschitzOnWith 2 (f t) (Metric.closedBall (Real.pi / 10) (3 / 4)) := by
    intro t ht
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u _ v _
    have hρ_lo := (overtakingRho0_bounds ht.1).1
    have hdiff_eq : f t u - f t v = (g u - g v) * (1 / 4 + (overtakingRho0 t)⁻¹) := by
      dsimp only [f]; ring
    have hfac : |1 / 4 + (overtakingRho0 t)⁻¹| = 1 / 4 + (overtakingRho0 t)⁻¹ :=
      abs_of_nonneg (add_nonneg (by norm_num) (inv_nonneg.mpr (by linarith)))
    rw [Real.dist_eq, Real.dist_eq, hdiff_eq, abs_mul, hfac]
    have hinv_le : (overtakingRho0 t)⁻¹ ≤ 4 :=
      (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    calc |g u - g v| * (1 / 4 + (overtakingRho0 t)⁻¹)
        ≤ ((1 / 4 : ℝ) * |u - v|) * (1 / 4 + 4) :=
          mul_le_mul (hg_lip u v) (by linarith) (by positivity) (by positivity)
      _ ≤ ((2 : NNReal) : ℝ) * |u - v| := by norm_num; linarith [abs_nonneg (u - v)]
  have hf_cont : ∀ x ∈ Metric.closedBall (Real.pi / 10) (3 / 4),
      ContinuousOn (fun t ↦ f t x) (Icc (0 : ℝ) (1 / 55)) := fun x _ ↦
    continuousOn_const.sub (continuousOn_const.div overtakingRho0_cont.continuousOn
      fun t ht ↦ by linarith [(overtakingRho0_bounds ht.1).1])
  have hf_ub : ∀ t ∈ Icc (0 : ℝ) (1 / 55), ∀ u : ℝ, f t u < -23 := fun t ht u ↦ by
    have hgu := hg_bd u
    have hρ_lo := (overtakingRho0_bounds ht.1).1
    have hρ_hi := overtakingRho0_Icc_ub ht
    have h1 : (g u + 10) / 4 ≤ 3 := by linarith
    have h2 : (80 / 3 : ℝ) ≤ (-g u + 10) / overtakingRho0 t := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    dsimp only [f]; linarith
  have hf_lb : ∀ t ∈ Icc (0 : ℝ) (1 / 55), ∀ u : ℝ, -40 ≤ f t u := fun t ht u ↦ by
    have hgu := hg_bd u
    have hρ_lo := (overtakingRho0_bounds ht.1).1
    have h1 : (5 / 2 : ℝ) ≤ (g u + 10) / 4 := by linarith
    have h2 : (-g u + 10) / overtakingRho0 t ≤ 40 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    dsimp only [f]; linarith
  have hf_norm : ∀ t ∈ Icc (0 : ℝ) (1 / 55), ∀ u ∈ Metric.closedBall (Real.pi / 10) (3 / 4),
      ‖f t u‖ ≤ ((40 : NNReal) : ℝ) := fun t ht u _ ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hf_lb t ht u, (hf_ub t ht u).le.trans (by norm_num)⟩
  have hpl : IsPicardLindelof f (⟨0, ⟨le_rfl, by norm_num⟩⟩ : Icc (0 : ℝ) (1 / 55))
      (Real.pi / 10) (3 / 4) 0 40 2 :=
    { lipschitzOnWith := hf_lip
      continuousOn := hf_cont
      norm_le := hf_norm
      mul_max_le := by norm_num }
  obtain ⟨u, hu0, hu_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) (1 / 55)) := fun t ht ↦
    (hu_deriv t ht).continuousWithinAt
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) (1 / 55), u t ∈ Icc lo hi := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hu0]; exact ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ f s (u s)) ht_pos
        (hu_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hu_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      have hc_mem : c ∈ Icc (0 : ℝ) (1 / 55) := ⟨hc.1.le, hc.2.le.trans ht.2⟩
      have hdiff : u t - u 0 = t * f c (u c) := by
        rw [sub_zero] at hslope
        exact ((eq_div_iff ht_pos.ne').mp hslope).symm.trans (mul_comm _ _)
      have habs : |f c (u c)| ≤ 40 :=
        abs_le.mpr ⟨hf_lb c hc_mem (u c), (hf_ub c hc_mem (u c)).le.trans (by norm_num)⟩
      have hdist : |u t - Real.pi / 10| ≤ 8 / 11 := by
        rw [← hu0, hdiff, abs_mul, abs_of_pos ht_pos]
        calc t * |f c (u c)|
            ≤ (1 / 55 : ℝ) * 40 := mul_le_mul ht.2 habs (abs_nonneg _) (by norm_num)
          _ = 8 / 11 := by norm_num
      dsimp [lo, hi]; exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
  have hu_anti : StrictAntiOn u (Icc (0 : ℝ) (1 / 55)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) (1 / 55)) hu_cont
    intro t ht
    rw [interior_Icc] at ht
    have hdt := (hu_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hdt.deriv]
    exact (hf_ub t ⟨ht.1.le, ht.2.le⟩ (u t)).trans (by norm_num)
  have hu_end_neg : u (1 / 55) < 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ f s (u s))
      (by norm_num : (0 : ℝ) < 1 / 55) hu_cont
      (fun s hs ↦ (hu_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    have hc_ub := hf_ub c ⟨hc.1.le, hc.2.le⟩ (u c)
    have hdiff : u (1 / 55) - u 0 = (1 / 55 : ℝ) * f c (u c) := by
      rw [sub_zero] at hslope
      exact ((eq_div_iff (by norm_num : (1 / 55 : ℝ) ≠ 0)).mp hslope).symm.trans (mul_comm _ _)
    linarith [hu0]
  let Z : Set ℝ := {s ∈ Icc (0 : ℝ) (1 / 55) | u s ≤ 0}
  let tstar : ℝ := sInf Z
  have hZ_closed : IsClosed Z :=
    hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZ_ne : Z.Nonempty := ⟨1 / 55, ⟨⟨by norm_num, le_rfl⟩, hu_end_neg.le⟩⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_mem : tstar ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h ↦ by
    have h0 : u 0 ≤ 0 := h ▸ htstar_mem.2
    linarith [hu0]
  have htstar_lt_end : tstar < 1 / 55 := lt_of_le_of_ne htstar_mem.1.2 fun h ↦ by
    have h_before : ∀ s ∈ Ico 0 (1 / 55 : ℝ), 0 < u s := fun s hs ↦ by
      by_contra hle
      exact (not_le_of_gt hs.2) (h ▸ csInf_le hZ_bdd ⟨⟨hs.1, hs.2.le⟩, not_lt.mp hle⟩)
    have ht_at : ContinuousWithinAt u (Ico 0 (1 / 55)) (1 / 55) :=
      (hu_cont (1 / 55) ⟨by norm_num, le_rfl⟩).mono Ico_subset_Icc_self
    have hne : (𝓝[Ico (0 : ℝ) (1 / 55)] (1 / 55)).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT (by norm_num : (0 : ℝ) < 1 / 55)]; infer_instance
    have hge : 0 ≤ u (1 / 55) :=
      ge_of_tendsto ht_at (eventually_nhdsWithin_of_forall fun s hs ↦ (h_before s hs).le)
    linarith
  have hu_pos_before : ∀ t ∈ Ico 0 tstar, 0 < u t := fun t ht ↦ by
    by_contra hle
    exact (not_le_of_gt ht.2)
      (csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩, not_lt.mp hle⟩)
  have hu_tstar : u tstar = 0 := by
    have ht_at : ContinuousWithinAt u (Ico 0 tstar) tstar :=
      (hu_cont tstar htstar_mem.1).mono fun _ hs ↦ ⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩
    have hne : (𝓝[Ico (0 : ℝ) tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    exact le_antisymm htstar_mem.2
      (ge_of_tendsto ht_at (eventually_nhdsWithin_of_forall fun s hs ↦ (hu_pos_before s hs).le))
  let u_ext : ℝ → ℝ := fun s ↦ u (max 0 (min (1 / 55) s))
  have hu_ext_eq : ∀ s ∈ Icc (0 : ℝ) (1 / 55), u_ext s = u s := fun s hs ↦ by
    dsimp only [u_ext]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hu_ext_cont : Continuous u_ext := by
    refine hu_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let ρ_safe : ℝ → ℝ := fun s ↦ max (1 / 8 : ℝ) (overtakingRho0 s)
  have hρ_safe_cont : Continuous ρ_safe := continuous_const.max overtakingRho0_cont
  have hρ_safe_pos : ∀ s : ℝ, 0 < ρ_safe s := fun s ↦ by
    dsimp only [ρ_safe]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ_safe_eq : ∀ s ≥ 0, ρ_safe s = overtakingRho0 s := fun s hs ↦
    max_eq_right (by linarith [(overtakingRho0_bounds hs).1])
  let θ₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (-g (u_ext s) + 10) / ρ_safe s
  let θ₁ : ℝ → ℝ := fun t ↦ Real.pi / 10 + ∫ s in (0 : ℝ)..t, (g (u_ext s) + 10) / 4
  have hint0_cont : Continuous fun s : ℝ ↦ (-g (u_ext s) + 10) / ρ_safe s :=
    ((hg_cont.comp hu_ext_cont).neg.add continuous_const).div hρ_safe_cont
      fun s ↦ (hρ_safe_pos s).ne'
  have hint1_cont : Continuous fun s : ℝ ↦ (g (u_ext s) + 10) / 4 :=
    ((hg_cont.comp hu_ext_cont).add continuous_const).div_const 4
  have hθ₀_deriv : ∀ t ≥ 0, HasDerivAt θ₀ ((-g (u_ext t) + 10) / overtakingRho0 t) t :=
    fun t ht ↦ by
      rw [← hρ_safe_eq t ht]
      exact intervalIntegral.integral_hasDerivAt_right (hint0_cont.intervalIntegrable 0 t)
        (hint0_cont.stronglyMeasurableAtFilter _ _) hint0_cont.continuousAt
  have hθ₁_deriv : ∀ t : ℝ, HasDerivAt θ₁ ((g (u_ext t) + 10) / 4) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hint1_cont.intervalIntegrable 0 t)
      (hint1_cont.stronglyMeasurableAtFilter _ _) hint1_cont.continuousAt).const_add
      (Real.pi / 10)
  have hθ_diff_eq : ∀ t ∈ Icc (0 : ℝ) (1 / 55), θ₁ t - θ₀ t = u t := by
    let w : ℝ → ℝ := fun s ↦ θ₁ s - θ₀ s - u s
    have hθ₁_cont : ContinuousOn θ₁ (Icc (0 : ℝ) (1 / 55)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hθ₁_deriv t).continuousAt).continuousOn
    have hθ₀_cont : ContinuousOn θ₀ (Icc (0 : ℝ) (1 / 55)) := fun t ht ↦
      (hθ₀_deriv t ht.1).continuousAt.continuousWithinAt
    have hw_cont : ContinuousOn w (Icc (0 : ℝ) (1 / 55)) := (hθ₁_cont.sub hθ₀_cont).sub hu_cont
    have hw_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 55), HasDerivAt w 0 t := fun t ht ↦ by
      have hIcc : t ∈ Icc (0 : ℝ) (1 / 55) := ⟨ht.1.le, ht.2.le⟩
      have hu_d := (hu_deriv t hIcc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      refine ((hθ₁_deriv t).sub (hθ₀_deriv t ht.1.le) |>.sub hu_d).congr_deriv ?_
      dsimp only [f]; rw [hu_ext_eq t hIcc]; ring
    have hw0 : w 0 = 0 := by
      dsimp only [w, θ₀, θ₁]
      rw [intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero, sub_zero, hu0,
        sub_self]
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hw_zero : w 0 = 0 := hw0
      dsimp only [w] at hw_zero; linarith
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) ht_pos
        (hw_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hw_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      have hzero : (w t - w 0) / (t - 0) = 0 := hslope.symm
      rw [sub_zero, div_eq_zero_iff] at hzero
      have hwt : w t = 0 := by
        rcases hzero with hsub | htz
        · linarith [hw0]
        · exact absurd htz ht_pos.ne'
      dsimp only [w] at hwt; linarith
  have hθ₀_cont : Continuous θ₀ := continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hint0_cont.intervalIntegrable 0 t)
      (hint0_cont.stronglyMeasurableAtFilter _ _) hint0_cont.continuousAt).continuousAt
  have hθ₁_cont : Continuous θ₁ := continuous_iff_continuousAt.mpr fun t ↦
    (hθ₁_deriv t).continuousAt
  refine ⟨u, θ₀, θ₁, tstar, htstar_pos, htstar_lt_end, hu0, hu_tstar, fun t ht ↦ ?_,
    hθ₀_cont, hθ₁_cont, fun t ht ↦ hθ_diff_eq t ⟨ht.1, ht.2.trans htstar_lt_end.le⟩,
    fun t ht ↦ ?_⟩
  · have ht_155 : t ∈ Icc (0 : ℝ) (1 / 55) := ⟨ht.1, ht.2.le.trans htstar_lt_end.le⟩
    refine ⟨hu_pos_before t ht, ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_p
    · rw [hu0]
    · exact (hu_anti ⟨le_rfl, by norm_num⟩ ht_155 ht_p).le.trans_eq hu0
  · have ht_155 : t ∈ Icc (0 : ℝ) (1 / 55) := ⟨ht.1, ht.2.le.trans htstar_lt_end.le⟩
    have hg_u : g (u_ext t) = (1 - u t / Real.pi) ^ (1 / 3 : ℝ) := by
      have hm := hu_mem t ht_155
      rw [hu_ext_eq t ht_155]
      dsimp only [g, hfn, clamp]; rw [min_eq_right hm.2, max_eq_right hm.1]
    exact ⟨hg_u ▸ hθ₀_deriv t ht.1, hg_u ▸ hθ₁_deriv t⟩

/-- **Case-1 counterexample to literal Theorem 4 (heterogeneous-radii angular overtaking)**:
for $n = 2$, $m = 1$, $\mathbb{P} = \{10, 4, [\pi, \pi]^T\}$, $k_z = 1/10$, $\alpha_2 = 3$,
$k_\delta = 1$, $\alpha_3 = 9/3 = 3$, there exists an explicit inhabited pre-overtaking closed-loop
trajectory starting from a strictly CCW-ordered admissible initial state with
$\rho'_0(0) = 1/4 < \rho'_1(0) = 4 = \rho_d$, $\bar{\theta}'_0(0) = \pi/10$, and $T_2 > 1$, solving
the exact estimator and enclosing controller ODEs on $[0, t_*)$ while hitting angular overtaking
$\bar{\theta}'_0(t_*) = 0$ ($|\delta_0(t_*)| = 1$, $\theta'_0(t_*) = \theta'_1(t_*)$, and failure of
`IsStrictCyclicCCWOrder`) at an explicit time $0 < t_* < 1 < T_2$. -/
theorem theorem4_overtaking_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj)
      (obs : Fin 2 → Fin 1 → Prop) (_ : DecidableRel obs)
      (P : SpacingPattern 2) (pL vL : ℝ → Fin 1 → Vec2) (Φ r pF : ℝ → Fin 2 → Vec2)
      (β k_e k_z k_δ : ℝ) (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ) (tstar : ℝ),
      UndirectedConnectedTopology G ∧ LeastObservation obs ∧
        BoundedLeaderVelocity 1 vL β ∧ IsLeaderTrajectory 1 pL vL ∧
        (∀ t ≥ 0, IsAdmissiblePattern P (pL t)) ∧
        0 < k_e ∧ Odd p₁ ∧ Odd q₁ ∧ 0 < q₁ ∧ q₁ < p₁ ∧
        0 < k_z ∧ Odd p₂ ∧ Odd q₂ ∧ 0 < q₂ ∧ q₂ < p₂ ∧
        0 < k_δ ∧ Odd p₃ ∧ Odd q₃ ∧ 1 < q₃ ∧ q₃ < p₃ ∧
        IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r ∧
        ∑ i : Fin 2, Φ 0 i = 0 ∧
        let α₂ : ℝ := (p₂ : ℝ) / q₂
        let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
        let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
        0 < tstar ∧ tstar < 1 ∧ 1 < T₂ ∧
        estRadius (pF 0) (r 0) 0 = 1 / 4 ∧
        estRadius (pF 0) (r 0) 1 = 4 ∧
        estIncludedAngle (pF 0) (r 0) 0 = Real.pi / 10 ∧
        (∀ t ∈ Icc 0 tstar, ∀ i : Fin 2, estRelPos (pF t) (r t) i ≠ 0) ∧
        (∀ i : Fin 2, ContinuousOn (fun t ↦ pF t i) (Icc 0 tstar)) ∧
        (∀ t ∈ Ico 0 tstar,
          IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t)) ∧
          ∀ i : Fin 2, HasDerivAt (fun s ↦ pF s i)
            (enclosingCtrl P k_z α₂ k_δ ((p₃ : ℝ) / q₃) (pF t) (r t)
              (estimatorStateDeriv G obs vL k_e ((p₁ : ℝ) / q₁) r t) i) t) ∧
        estIncludedAngle (pF tstar) (r tstar) 0 = 0 ∧
        |estAngleErr P (pF tstar) (r tstar) 0| = 1 ∧
        estRelAngle (pF tstar) (r tstar) 0 = estRelAngle (pF tstar) (r tstar) 1 ∧
        ¬ IsStrictCyclicCCWOrder (estRelAngle (pF tstar) (r tstar)) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let obs : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
  let P : SpacingPattern 2 := ⟨10, 4, ![Real.pi, Real.pi]⟩
  let pL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ 0
  let vL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ 0
  let Φ : ℝ → Fin 2 → Vec2 := fun _ _ ↦ 0
  let r : ℝ → Fin 2 → Vec2 := fun _ _ ↦ 0
  obtain ⟨hG, hobs, hv, hp, hest, hΦ0, hdot0⟩ := trivial_zero_estimator_setup 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hP : ∀ t ≥ 0, IsAdmissiblePattern P (pL t) := fun _ _ ↦
    ⟨by norm_num [P], by norm_num [P], fun i ↦ by fin_cases i <;> exact hpi,
      by simp [P, Fin.sum_univ_two]; ring, fun _ ↦ by simp [P, pL, leaderAveragePos_def]⟩
  obtain ⟨u, θ₀, θ₁, tstar, htstar_pos, htstar_lt_end, hu0, hu_tstar, hu_Ico,
    hθ₀_cont, hθ₁_cont, hθ_diff_eq, hθ_deriv⟩ := overtaking_angle_system
  let ρ : Fin 2 → ℝ → ℝ := ![overtakingRho0, fun _ ↦ 4]
  let θ : Fin 2 → ℝ → ℝ := ![θ₀, θ₁]
  let pF : ℝ → Fin 2 → Vec2 := fun t i ↦ ρ i t • mkVec2 (Real.cos (θ i t)) (Real.sin (θ i t))
  have hrel : ∀ t i, estRelPos (pF t) (r t) i = pF t i := fun t i ↦ by
    simp [estRelPos_apply, r]
  have hρ_pos : ∀ t ∈ Icc (0 : ℝ) tstar, ∀ i : Fin 2, 0 < ρ i t := fun t ht i ↦ by
    fin_cases i
    · change 0 < overtakingRho0 t; linarith [(overtakingRho0_bounds ht.1).1]
    · norm_num [ρ]
  have hne : ∀ t ∈ Icc (0 : ℝ) tstar, ∀ i : Fin 2, estRelPos (pF t) (r t) i ≠ 0 := fun t ht i ↦ by
    rw [hrel t i]; exact (polar_vec2_geom (ψ := θ i t) (hρ_pos t ht i)).1
  have hrad : ∀ t ∈ Icc (0 : ℝ) tstar, ∀ i : Fin 2, estRadius (pF t) (r t) i = ρ i t :=
    fun t ht i ↦ by rw [estRadius_apply, hrel t i]; exact (polar_vec2_geom (hρ_pos t ht i)).2.1
  have hrep : ∀ t ∈ Icc (0 : ℝ) tstar, ∀ i : Fin 2, estRelPos (pF t) (r t) i =
      ‖estRelPos (pF t) (r t) i‖ • mkVec2 (Real.cos (θ i t)) (Real.sin (θ i t)) :=
    fun t ht i ↦ by rw [← estRadius_apply, hrad t ht i, hrel t i]
  have h0_mem : (0 : ℝ) ∈ Icc 0 tstar := ⟨le_rfl, htstar_pos.le⟩
  have hinc₀ : estIncludedAngle (pF 0) (r 0) 0 = Real.pi / 10 := by
    have hdiff0 : θ 1 0 - θ 0 0 = Real.pi / 10 := by
      change θ₁ 0 - θ₀ 0 = Real.pi / 10
      rw [hθ_diff_eq 0 h0_mem, hu0]
    have heq := includedAngle_eq_lift_diff_of_mem_Ico (estRelPos (pF 0) (r 0)) 0
      (hne 0 h0_mem 0) (hne 0 h0_mem 1) (hrep 0 h0_mem 0) (hrep 0 h0_mem 1) (k := (0 : ℤ))
      (by rw [hdiff0, Int.cast_zero, zero_mul, add_zero]
          exact ⟨by positivity, by linarith⟩)
    rw [estIncludedAngle_apply, estRelAngle_def, heq]; simpa using hdiff0
  have hVz : estRadiusLyapunov P (pF 0) (r 0) = 225 / 32 := by
    rw [estRadiusLyapunov_apply, Fin.sum_univ_two, estRadiusErr_apply, estRadiusErr_apply,
      hrad 0 h0_mem 0, hrad 0 h0_mem 1]
    simp only [ρ, Matrix.cons_val_zero, Matrix.cons_val_one, overtakingRho0_zero, P]
    norm_num
  have hT₂_gt : 1 < (2 * (((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) /
      ((1 / 10 : ℝ) * ((((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) - 1))) *
      (estRadiusLyapunov P (pF 0) (r 0)) ^
        (((((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) - 1) / (2 * (((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)))) := by
    rw [hVz]; norm_num
    nlinarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 225 / 32) (by norm_num : (0 : ℝ) < 1 / 3)]
  have hinc_Ico : ∀ t ∈ Ico (0 : ℝ) tstar,
      estIncludedAngle (pF t) (r t) 0 = u t ∧
      estIncludedAngle (pF t) (r t) 1 = 2 * Real.pi - u t := fun t ht ↦ by
    have ht_Icc : t ∈ Icc 0 tstar := ⟨ht.1, ht.2.le⟩
    have hu_pos : 0 < u t := (hu_Ico t ht).1
    have hu_le_pi10 : u t ≤ Real.pi / 10 := (hu_Ico t ht).2
    have hdiff : θ 1 t - θ 0 t = u t := hθ_diff_eq t ht_Icc
    have hcn0 : cyclicNext (0 : Fin 2) = 1 := by decide
    have hcn1 : cyclicNext (1 : Fin 2) = 0 := by decide
    have heq0 := includedAngle_eq_lift_diff_of_mem_Ioo (estRelPos (pF t) (r t)) 0
      (hne t ht_Icc 0) (hne t ht_Icc (cyclicNext 0)) (hrep t ht_Icc 0)
      (hrep t ht_Icc (cyclicNext 0)) (k := (0 : ℤ))
      (by rw [hcn0, Int.cast_zero, zero_mul, add_zero, hdiff]; exact ⟨hu_pos, by linarith⟩)
    have heq1 := includedAngle_eq_lift_diff_of_mem_Ioo (estRelPos (pF t) (r t)) 1
      (hne t ht_Icc 1) (hne t ht_Icc (cyclicNext 1)) (hrep t ht_Icc 1)
      (hrep t ht_Icc (cyclicNext 1)) (k := (1 : ℤ))
      (by rw [hcn1, Int.cast_one, one_mul, show θ 0 t - θ 1 t = -(θ 1 t - θ 0 t) by ring, hdiff]
          exact ⟨by linarith, by linarith⟩)
    rw [estIncludedAngle_apply, estRelAngle_def, heq0, estIncludedAngle_apply, estRelAngle_def,
      heq1, hcn0, hcn1]
    exact ⟨by rw [Int.cast_zero, zero_mul, add_zero, hdiff],
      by rw [Int.cast_one, one_mul, show θ 0 t - θ 1 t + 2 * Real.pi =
        2 * Real.pi - (θ 1 t - θ 0 t) by ring, hdiff]⟩
  have hpF_cont : ∀ i : Fin 2, ContinuousOn (fun t ↦ pF t i) (Icc 0 tstar) := fun i ↦ by
    have hθ_cont : Continuous (θ i) := by
      fin_cases i
      · exact hθ₀_cont
      · exact hθ₁_cont
    have hρ_cont_i : Continuous (ρ i) := by
      fin_cases i
      · exact overtakingRho0_cont
      · exact continuous_const
    let e₀ : Vec2 := mkVec2 1 0
    let e₁ : Vec2 := mkVec2 0 1
    have hp_eq : (fun t ↦ pF t i) =
        fun t ↦ (ρ i t * Real.cos (θ i t)) • e₀ + (ρ i t * Real.sin (θ i t)) • e₁ := by
      funext t; ext k; fin_cases k <;> simp [pF, e₀, e₁]
    rw [hp_eq]
    exact (((hρ_cont_i.mul (Real.continuous_cos.comp hθ_cont)).smul continuous_const).add
      ((hρ_cont_i.mul (Real.continuous_sin.comp hθ_cont)).smul continuous_const)).continuousOn
  have hθ_Ico_deriv : ∀ t ∈ Ico (0 : ℝ) tstar,
      IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t)) ∧
      ∀ i : Fin 2, HasDerivAt (fun s ↦ pF s i)
        (enclosingCtrl P (1 / 10) ((3 : ℕ) / (1 : ℕ)) 1 ((9 : ℕ) / (3 : ℕ)) (pF t) (r t)
          (estimatorStateDeriv G obs vL 1 ((3 : ℕ) / (1 : ℕ)) r t) i) t := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 tstar := ⟨ht.1, ht.2.le⟩
    have hinc_t := hinc_Ico t ht
    have hu_pos : 0 < u t := (hu_Ico t ht).1
    have hu_le_pi10 : u t ≤ Real.pi / 10 := (hu_Ico t ht).2
    have hdiv_pi : u t / Real.pi ≤ 1 / 10 := (div_le_iff₀ hpi).mpr (by linarith)
    have hpos_one_sub : 0 ≤ 1 - u t / Real.pi := by linarith
    have herr0 : estAngleErr P (pF t) (r t) 0 = -(1 - u t / Real.pi) := by
      rw [estAngleErr_apply, hinc_t.1, show P.desiredAngles 0 = Real.pi from rfl]
      field_simp [hpi.ne']; ring
    have herr1 : estAngleErr P (pF t) (r t) 1 = 1 - u t / Real.pi := by
      rw [estAngleErr_apply, hinc_t.2, show P.desiredAngles 1 = Real.pi from rfl]
      field_simp [hpi.ne']; ring
    refine ⟨(isStrictCyclicCCWOrder_iff).mpr ⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
    · fin_cases i
      · change 0 < includedAngle (estRelAngle (pF t) (r t)) 0
        rw [← estIncludedAngle_apply, hinc_t.1]; exact hu_pos
      · change 0 < includedAngle (estRelAngle (pF t) (r t)) 1
        rw [← estIncludedAngle_apply, hinc_t.2]; linarith
    · simp_rw [← estIncludedAngle_apply]
      rw [Fin.sum_univ_two, hinc_t.1, hinc_t.2]; ring
    · have ha2 : ((3 : ℕ) : ℝ) / (1 : ℕ) = 3 := by norm_num
      have ha3 : ((9 : ℕ) : ℝ) / (3 : ℕ) = 3 := by norm_num
      obtain ⟨hθ₀_d, hθ₁_d⟩ := hθ_deriv t ht
      fin_cases i
      · change HasDerivAt (fun s ↦ pF s 0)
          (enclosingCtrl P (1 / 10) ((3 : ℕ) / (1 : ℕ)) 1 ((9 : ℕ) / (3 : ℕ)) (pF t) (r t)
            (estimatorStateDeriv G obs vL 1 ((3 : ℕ) / (1 : ℕ)) r t) 0) t
        have hraw := hasDerivAt_polar_vec2 (overtakingRho0_deriv t) hθ₀_d (hρ_pos t ht_Icc 0)
        refine hraw.2.2.2.2.congr_deriv ?_
        rw [enclosingCtrl_apply, hdot0 t 0, add_zero, ha2, ha3, hrel t 0, estRadiusErr_apply,
          hrad t ht_Icc 0, enclosingRadialCtrl_apply, enclosingAngularCtrl_apply, herr0]
        change ((1 / 10 : ℝ) * ODE.signedPow (1 / 3) (4 - overtakingRho0 t)) •
              unitRadial (pF t 0) +
            (overtakingRho0 t * ((-(1 - u t / Real.pi) ^ (1 / 3 : ℝ) + 10) /
              overtakingRho0 t)) • unitTangential (pF t 0) =
          (-(1 / 10 : ℝ) * ODE.signedPow (1 / 3) (overtakingRho0 t - 4)) •
              unitRadial (pF t 0) +
            (1 * ODE.signedPow (1 / 3) (-(1 - u t / Real.pi)) + 10) • unitTangential (pF t 0)
        rw [show overtakingRho0 t - 4 = -(4 - overtakingRho0 t) by ring, ODE.signedPow_neg,
          ODE.signedPow_neg, ODE.signedPow_of_nonneg (by norm_num) hpos_one_sub,
          mul_div_cancel₀ _ (show (0 : ℝ) < overtakingRho0 t from hρ_pos t ht_Icc 0).ne']
        congr 1 <;> congr 1 <;> ring
      · change HasDerivAt (fun s ↦ pF s 1)
          (enclosingCtrl P (1 / 10) ((3 : ℕ) / (1 : ℕ)) 1 ((9 : ℕ) / (3 : ℕ)) (pF t) (r t)
            (estimatorStateDeriv G obs vL 1 ((3 : ℕ) / (1 : ℕ)) r t) 1) t
        have hraw := hasDerivAt_polar_vec2 (hasDerivAt_const t (4 : ℝ)) hθ₁_d (by norm_num)
        refine hraw.2.2.2.2.congr_deriv ?_
        rw [enclosingCtrl_apply, hdot0 t 1, add_zero, ha2, ha3, hrel t 1, estRadiusErr_apply,
          hrad t ht_Icc 1, enclosingRadialCtrl_apply, enclosingAngularCtrl_apply, herr1]
        change (0 : ℝ) • unitRadial (pF t 1) +
            ((4 : ℝ) * (((1 - u t / Real.pi) ^ (1 / 3 : ℝ) + 10) / 4)) •
              unitTangential (pF t 1) =
          (-(1 / 10 : ℝ) * ODE.signedPow (1 / 3) (4 - 4)) • unitRadial (pF t 1) +
            (1 * ODE.signedPow (1 / 3) (1 - u t / Real.pi) + 10) • unitTangential (pF t 1)
        rw [sub_self, ODE.signedPow_zero, ODE.signedPow_of_nonneg (by norm_num) hpos_one_sub]
        congr 1 <;> congr 1 <;> ring
  have htstar_Icc : tstar ∈ Icc 0 tstar := ⟨htstar_pos.le, le_rfl⟩
  have hθ_eq_tstar : θ 1 tstar = θ 0 tstar := by
    have hdiff := hθ_diff_eq tstar htstar_Icc
    rw [hu_tstar, sub_eq_zero] at hdiff
    exact hdiff
  have hinc_tstar : estIncludedAngle (pF tstar) (r tstar) 0 = 0 := by
    have heq := includedAngle_eq_lift_diff_of_mem_Ico (estRelPos (pF tstar) (r tstar)) 0
      (hne tstar htstar_Icc 0) (hne tstar htstar_Icc 1) (hrep tstar htstar_Icc 0)
      (hrep tstar htstar_Icc 1) (k := (0 : ℤ))
      (by rw [hθ_eq_tstar, sub_self, Int.cast_zero, zero_mul, add_zero]
          exact ⟨le_rfl, by positivity⟩)
    rw [estIncludedAngle_apply, estRelAngle_def, heq, hθ_eq_tstar, sub_self, Int.cast_zero,
      zero_mul, add_zero]
  have herr_tstar : |estAngleErr P (pF tstar) (r tstar) 0| = 1 := by
    rw [estAngleErr_apply, hinc_tstar, zero_div, zero_sub, abs_neg, abs_one]
  have hang_tstar : estRelAngle (pF tstar) (r tstar) 0 = estRelAngle (pF tstar) (r tstar) 1 := by
    let w : ℂ := ⟨Real.cos (θ 0 tstar), Real.sin (θ 0 tstar)⟩
    have h0 : estRelAngle (pF tstar) (r tstar) 0 = Complex.arg w := by
      rw [estRelAngle_apply, hrel, planarAngle_def]
      have hz0 : (⟨pF tstar 0 0, pF tstar 0 1⟩ : ℂ) = (ρ 0 tstar : ℂ) * w := by
        apply Complex.ext <;> simp [pF, w]
      rw [hz0, Complex.arg_real_mul w (hρ_pos tstar htstar_Icc 0)]
    have h1 : estRelAngle (pF tstar) (r tstar) 1 = Complex.arg w := by
      rw [estRelAngle_apply, hrel, planarAngle_def]
      have hz1 : (⟨pF tstar 1 0, pF tstar 1 1⟩ : ℂ) = (ρ 1 tstar : ℂ) * w := by
        apply Complex.ext <;> simp [pF, w, hθ_eq_tstar]
      rw [hz1, Complex.arg_real_mul w (hρ_pos tstar htstar_Icc 1)]
    exact h0.trans h1.symm
  have hnot_ord : ¬ IsStrictCyclicCCWOrder (estRelAngle (pF tstar) (r tstar)) := fun hord ↦ by
    have hpos := (isStrictCyclicCCWOrder_iff.mp hord).1 0
    rw [← estIncludedAngle_apply, hinc_tstar] at hpos
    exact lt_irrefl 0 hpos
  have hodd1 : Odd 1 := ⟨0, by decide⟩
  have hodd3 : Odd 3 := ⟨1, by decide⟩
  have hodd9 : Odd 9 := ⟨4, by decide⟩
  have h01 : 0 < 1 := Nat.zero_lt_one
  have h13 : 1 < 3 := by decide
  have h39 : 3 < 9 := by decide
  have hkz : (0 : ℝ) < 1 / 10 := by norm_num
  have htstar_lt_one : tstar < 1 := htstar_lt_end.trans (by norm_num)
  have hrad0 : estRadius (pF 0) (r 0) 0 = 1 / 4 := by
    simpa [ρ] using (hrad 0 h0_mem 0).trans overtakingRho0_zero
  have hrad1 : estRadius (pF 0) (r 0) 1 = 4 := hrad 0 h0_mem 1
  exact ⟨G, inferInstance, obs, inferInstance, P, pL, vL, Φ, r, pF,
    1, 1, 1 / 10, 1, 3, 1, 3, 1, 9, 3, tstar,
    hG, hobs, hv, hp, hP, zero_lt_one, hodd3, hodd1, h01, h13,
    hkz, hodd3, hodd1, h01, h13,
    zero_lt_one, hodd9, hodd3, h13, h39,
    hest, hΦ0, htstar_pos, htstar_lt_one, hT₂_gt,
    hrad0, hrad1, hinc₀, hne, hpF_cont, hθ_Ico_deriv, hinc_tstar, herr_tstar, hang_tstar, hnot_ord⟩

/-- **Non-vacuous `n = 2` coupled closed-loop witness**: explicit trajectory satisfying
Assumptions 1–3, `IsAdmissiblePattern`, `IsContinuousEstimatorTraj` (`∑ Φ 0 = 0`),
`IsEnclosingClosedLoop`, and `IsStrictCyclicCCWOrder` at `t = 0`, with strictly nonzero initial
errors `estRadiusErr P (pF 0) (r 0) ≠ 0` and `estAngleErr P (pF 0) (r 0) ≠ 0`, settling to zero
in finite time (`z ≡ 0` for `t ≥ 1` and `δ ≡ 0` for `t ≥ T₃`). -/
theorem enclosingController_nonvacuous_witness :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj)
      (obs : Fin 2 → Fin 1 → Prop) (_ : DecidableRel obs)
      (P : SpacingPattern 2) (pL vL : ℝ → Fin 1 → Vec2) (Φ r pF : ℝ → Fin 2 → Vec2)
      (β k_e k_z k_δ : ℝ) (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ),
      UndirectedConnectedTopology G ∧ LeastObservation obs ∧
        BoundedLeaderVelocity 1 vL β ∧ IsLeaderTrajectory 1 pL vL ∧
        (∀ t ≥ 0, IsAdmissiblePattern P (pL t)) ∧
        0 < k_e ∧ Odd p₁ ∧ Odd q₁ ∧ 0 < q₁ ∧ q₁ < p₁ ∧
        0 < k_z ∧ Odd p₂ ∧ Odd q₂ ∧ 0 < q₂ ∧ q₂ < p₂ ∧
        0 < k_δ ∧ Odd p₃ ∧ Odd q₃ ∧ 1 < q₃ ∧ q₃ < p₃ ∧
        IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r ∧
        ∑ i : Fin 2, Φ 0 i = 0 ∧
        IsEnclosingClosedLoop P k_z ((p₂ : ℝ) / q₂) k_δ ((p₃ : ℝ) / q₃) pF r
          (estimatorStateDeriv G obs vL k_e ((p₁ : ℝ) / q₁) r) ∧
        IsStrictCyclicCCWOrder (estRelAngle (pF 0) (r 0)) ∧
        estRadiusErr P (pF 0) (r 0) ≠ 0 ∧
        estAngleErr P (pF 0) (r 0) ≠ 0 ∧
        (∀ t ≥ 1, ∀ i : Fin 2, estRadiusErr P (pF t) (r t) i = 0) ∧
        ∃ T₃ ≥ 0, ∀ t ≥ T₃, ∀ i : Fin 2, estAngleErr P (pF t) (r t) i = 0 := by
  let G : SimpleGraph (Fin 2) := ⊤
  let obs : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
  let P : SpacingPattern 2 := ⟨1, 2, ![Real.pi, Real.pi]⟩
  let pL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ 0
  let vL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ 0
  let Φ : ℝ → Fin 2 → Vec2 := fun _ _ ↦ 0
  let r : ℝ → Fin 2 → Vec2 := fun _ _ ↦ 0
  let k_δ : ℝ := 3 * Real.pi / 4
  let ρ : ℝ → ℝ := fun t ↦ 2 + (max (1 - t) 0) ^ (3 / 2 : ℝ)
  let τ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (ρ s)⁻¹
  let δ₀ : ℝ → ℝ := fun t ↦ (max ((1 / 4 : ℝ) - τ t) 0) ^ (3 / 2 : ℝ)
  let θ₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (k_δ * ODE.signedPow (1 / 3) (δ₀ s) + 1) / ρ s
  let θ : Fin 2 → ℝ → ℝ := ![θ₀, fun t ↦ θ₀ t + Real.pi * (1 + δ₀ t)]
  let pF : ℝ → Fin 2 → Vec2 := fun t i ↦ ρ t • mkVec2 (Real.cos (θ i t)) (Real.sin (θ i t))
  obtain ⟨hG, hobs, hv, hp, hest, hΦ0, hdot0⟩ := trivial_zero_estimator_setup 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hρ_pos : ∀ t : ℝ, 0 < ρ t := fun t ↦ by
    dsimp [ρ]; linarith [Real.rpow_nonneg (le_max_right (1 - t) (0 : ℝ)) (3 / 2 : ℝ)]
  have hρ_cont : Continuous ρ := continuous_const.add
    (((continuous_const.sub continuous_id).max continuous_const).rpow_const fun _ ↦
      Or.inr (by norm_num))
  have hρ_inv_cont : Continuous fun s ↦ (ρ s)⁻¹ := hρ_cont.inv₀ fun s ↦ (hρ_pos s).ne'
  have hτ_deriv : ∀ t : ℝ, HasDerivAt τ (ρ t)⁻¹ t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hρ_inv_cont.intervalIntegrable 0 t)
      (hρ_inv_cont.stronglyMeasurableAtFilter _ _) hρ_inv_cont.continuousAt
  have hτ_nonneg : ∀ t ≥ 0, 0 ≤ τ t := fun t ht ↦
    intervalIntegral.integral_nonneg ht fun s _ ↦ (inv_pos.mpr (hρ_pos s)).le
  have hδ₀_cont : Continuous δ₀ :=
    (((continuous_const.sub (continuous_iff_continuousAt.mpr fun t ↦
      (hτ_deriv t).continuousAt)).max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))
  have hδ₀_deriv : ∀ t : ℝ,
      HasDerivAt δ₀ (-(3 / 2 : ℝ) * ODE.signedPow (1 / 3) (δ₀ t) * (ρ t)⁻¹) t := fun t ↦
    (hasDerivAt_max_rpow_three_halves (1 / 4) (τ t)).comp t (hτ_deriv t)
  have hδ₀_nonneg : ∀ t : ℝ, 0 ≤ δ₀ t := fun t ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hquarter_pow : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (1 / 2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hδ₀_le : ∀ t ≥ 0, δ₀ t ≤ 1 / 8 := fun t ht ↦ by
    have hrpow := Real.rpow_le_rpow (le_max_right _ _)
      (max_le (by linarith [hτ_nonneg t ht]) (by norm_num) : max ((1 / 4 : ℝ) - τ t) 0 ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    exact hrpow.trans_eq hquarter_pow
  have hθ₀_int_cont : Continuous fun s ↦ (k_δ * ODE.signedPow (1 / 3) (δ₀ s) + 1) / ρ s :=
    ((continuous_const.mul ((ODE.continuous_signedPow_of_pos (by norm_num)).comp hδ₀_cont)).add
      continuous_const).div hρ_cont fun s ↦ (hρ_pos s).ne'
  have hθ₀_deriv : ∀ t : ℝ,
      HasDerivAt θ₀ ((k_δ * ODE.signedPow (1 / 3) (δ₀ t) + 1) / ρ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hθ₀_int_cont.intervalIntegrable 0 t)
      (hθ₀_int_cont.stronglyMeasurableAtFilter _ _) hθ₀_int_cont.continuousAt
  have hP : ∀ t ≥ 0, IsAdmissiblePattern P (pL t) := fun _ _ ↦
    ⟨zero_lt_one, by norm_num [P], fun i ↦ by fin_cases i <;> exact Real.pi_pos,
      by simp [P, Fin.sum_univ_two]; ring, fun _ ↦ by simp [P, pL, leaderAveragePos_def]⟩
  have hrel : ∀ t i, estRelPos (pF t) (r t) i = pF t i := fun t i ↦ by simp [estRelPos_apply, r]
  have hne : ∀ t i, estRelPos (pF t) (r t) i ≠ 0 := fun t i ↦ by
    rw [hrel]; exact (polar_vec2_geom (ψ := θ i t) (hρ_pos t)).1
  have hrad : ∀ t i, estRadius (pF t) (r t) i = ρ t := fun t i ↦ by
    rw [estRadius_apply, hrel]; exact (polar_vec2_geom (ψ := θ i t) (hρ_pos t)).2.1
  have hinc : ∀ t ≥ 0, estIncludedAngle (pF t) (r t) 0 = Real.pi * (1 + δ₀ t) ∧
      estIncludedAngle (pF t) (r t) 1 = Real.pi * (1 - δ₀ t) := fun t ht ↦ by
    have hrep : ∀ j : Fin 2, estRelPos (pF t) (r t) j =
        ‖estRelPos (pF t) (r t) j‖ • mkVec2 (Real.cos (θ j t)) (Real.sin (θ j t)) := fun j ↦ by
      rw [← estRadius_apply, hrad t j, hrel]
    have hδ_0 := hδ₀_nonneg t; have hδ_ub := hδ₀_le t ht
    have hcn0 : cyclicNext (0 : Fin 2) = 1 := by decide
    have hcn1 : cyclicNext (1 : Fin 2) = 0 := by decide
    have heq0 := includedAngle_eq_lift_diff_of_mem_Ioo (estRelPos (pF t) (r t)) 0 (hne t 0)
      (hne t (cyclicNext 0)) (hrep 0) (hrep (cyclicNext 0)) (k := (0 : ℤ))
      (by rw [hcn0]; dsimp [θ]; rw [Int.cast_zero, zero_mul, add_zero]; constructor <;> nlinarith)
    have heq1 := includedAngle_eq_lift_diff_of_mem_Ioo (estRelPos (pF t) (r t)) 1 (hne t 1)
      (hne t (cyclicNext 1)) (hrep 1) (hrep (cyclicNext 1)) (k := (1 : ℤ))
      (by rw [hcn1]; dsimp [θ]; rw [Int.cast_one, one_mul]; constructor <;> nlinarith)
    rw [estIncludedAngle_apply, estRelAngle_def, heq0, estIncludedAngle_apply,
      estRelAngle_def, heq1, hcn0, hcn1]
    dsimp [θ]; exact ⟨by ring, by ring⟩
  have herr_z : ∀ t : ℝ, ∀ i : Fin 2, estRadiusErr P (pF t) (r t) i = ρ t - 2 := fun t i ↦ by
    rw [estRadiusErr_apply, hrad t i]
  have herr_d : ∀ t ≥ 0,
      estAngleErr P (pF t) (r t) 0 = δ₀ t ∧ estAngleErr P (pF t) (r t) 1 = -δ₀ t := fun t ht ↦ by
    rw [estAngleErr_apply, estAngleErr_apply, (hinc t ht).1, (hinc t ht).2,
      show P.desiredAngles 0 = Real.pi from rfl, show P.desiredAngles 1 = Real.pi from rfl]
    refine ⟨?_, ?_⟩ <;> { field_simp [hpi.ne']; ring }
  have hcl := polar_closedLoop_of_zero_r (P := P) (k_z := 3 / 2) (α₂ := (3 : ℕ) / (1 : ℕ))
    (k_δ := k_δ) (α₃ := (9 : ℕ) / (3 : ℕ)) (ρ := ρ) (θ := θ) (pF := pF) (r := r)
    (rDot := estimatorStateDeriv G obs vL 1 ((3 : ℕ) / (1 : ℕ)) r)
    (fun _ _ ↦ rfl) rfl hdot0 hρ_pos
    (fun t _ ↦ by
      rw [enclosingRadialCtrl_apply, show P.desiredRadius = 2 from rfl,
        show ((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 3 by norm_num]
      simpa [ρ, add_sub_cancel_left] using (hasDerivAt_max_rpow_three_halves 1 t).const_add (2 : ℝ))
    (fun t ht i ↦ by
      rw [enclosingAngularCtrl_apply, show P.desiredAngularVel = 1 from rfl,
        show ((9 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 3 by norm_num]
      fin_cases i
      · change HasDerivAt θ₀ ((k_δ * ODE.signedPow (1 / 3) (estAngleErr P (pF t) (r t) 0) + 1) /
          ρ t) t
        rw [(herr_d t ht).1]; exact hθ₀_deriv t
      · change HasDerivAt (fun s ↦ θ₀ s + Real.pi * (1 + δ₀ s))
          ((k_δ * ODE.signedPow (1 / 3) (estAngleErr P (pF t) (r t) 1) + 1) / ρ t) t
        rw [(herr_d t ht).2, ODE.signedPow_neg]
        refine ((hθ₀_deriv t).add (((hδ₀_deriv t).const_add 1).const_mul Real.pi)).congr_deriv ?_
        dsimp [k_δ]; field_simp [(hρ_pos t).ne']; ring)
  have hord0 : IsStrictCyclicCCWOrder (estRelAngle (pF 0) (r 0)) := by
    rw [isStrictCyclicCCWOrder_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change 0 < includedAngle (estRelAngle (pF 0) (r 0)) 0
        rw [← estIncludedAngle_apply, (hinc 0 le_rfl).1]; nlinarith [hδ₀_nonneg 0]
      · change 0 < includedAngle (estRelAngle (pF 0) (r 0)) 1
        rw [← estIncludedAngle_apply, (hinc 0 le_rfl).2]; nlinarith [hδ₀_le 0 le_rfl]
    · simp_rw [← estIncludedAngle_apply]
      rw [Fin.sum_univ_two, (hinc 0 le_rfl).1, (hinc 0 le_rfl).2]; ring
  have hz0_ne : estRadiusErr P (pF 0) (r 0) ≠ 0 := fun h ↦ by
    have h0 : estRadiusErr P (pF 0) (r 0) 0 = 0 := congrFun h 0; rw [herr_z 0 0] at h0
    have hρ0 : ρ 0 = 3 := by
      dsimp [ρ]; rw [sub_zero, max_eq_left zero_le_one, Real.one_rpow]; norm_num
    linarith
  have hδ0_ne : estAngleErr P (pF 0) (r 0) ≠ 0 := fun h ↦ by
    have h0 : estAngleErr P (pF 0) (r 0) 0 = 0 := congrFun h 0; rw [(herr_d 0 le_rfl).1] at h0
    have hδ_val : δ₀ 0 = 1 / 8 := by
      dsimp [δ₀, τ]
      rw [intervalIntegral.integral_same, sub_zero, max_eq_left (by norm_num), hquarter_pow]
    linarith
  have hz_one : ∀ t ≥ 1, ∀ i : Fin 2, estRadiusErr P (pF t) (r t) i = 0 := fun t ht i ↦ by
    rw [herr_z t i]; dsimp [ρ]; rw [max_eq_right (by linarith), Real.zero_rpow (by norm_num)]; ring
  obtain ⟨_, _, T₃, hT₃_ge, hδ_fin⟩ := enclosingController_finiteTime_equal_init_radii (le_refl 2)
    (show 0 < P.desiredRadius by norm_num [P]) (fun i ↦ by fin_cases i <;> exact Real.pi_pos)
    (by simp [P, Fin.sum_univ_two]; ring) (by norm_num) (by norm_num)
    (by dsimp [k_δ]; positivity) (by norm_num) hcl (hρ_pos 0) (fun i ↦ hrad 0 i) hord0
  refine ⟨G, inferInstance, obs, inferInstance, P, pL, vL, Φ, r, pF,
    1, 1, 3 / 2, k_δ, 3, 1, 3, 1, 9, 3,
    hG, hobs, hv, hp, hP, zero_lt_one, ⟨1, by decide⟩, ⟨0, by decide⟩, Nat.zero_lt_one,
    by decide, by norm_num, ⟨1, by decide⟩, ⟨0, by decide⟩, Nat.zero_lt_one, by decide,
    by dsimp [k_δ]; positivity, ⟨4, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
    hest, hΦ0, hcl, hord0, hz0_ne, hδ0_ne, hz_one, T₃, hT₃_ge, fun t ht i ↦ ?_⟩
  have heq := hδ_fin t ht i
  rw [abs_eq_zero, sub_eq_zero] at heq
  rw [estAngleErr_apply, heq, div_self (by fin_cases i <;> simp [P, hpi.ne']), sub_self]

end Papers.arxiv_2202_00347
