module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Optimal Control
   for Kinematic Bicycle Model with Continuous-time Safety Guarantees: A Sequential Second-order
   Cone Programming Approach", arXiv:2204.08980 (v1), https://arxiv.org/abs/2204.08980, DOI:
   https://doi.org/10.1109/LRA.2022.3204903. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08980.PathConvexification
public import Papers.arxiv_2204_08980.SpeedConvexification

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Main Continuous-Time Safety Theorem and Non-Vacuity Witnesses (`arXiv:2204.08980v1`)

This module proves the main theorem (Theorem 1, `\label{main}`, `\eqref{thrm1_safety}`) of
Freire and Xu, `arXiv:2204.08980v1`: any pair `(θ, s)` consisting of a B-spline path feasible in
`PATH-SOCP` (`\eqref{A-SOCP}`) and a B-spline speed profile of duration `t_f` feasible in
`SPEED-SOCP` (`\eqref{C-SOCP}`) yields a continuous-time trajectory `(x(t), u(t))` that is feasible
in both `FLAT-OPT` (`\eqref{FLAT-OPT}`) and the original optimal control problem `OPT`
(`\eqref{OPT-CTRL}`) on the entire closed horizon `[0, t_f]`.

We also establish:
* `theorem1_literal_arctan`: specialization to the literal principal-branch flat maps
  `\eqref{flat_map}` (`rawFlatState`, `rawFlatInput`) whenever `φ = 0` and `0 < speedDeriv`.
* `prop3_safeCorridor_path_mem`: segmentwise convex safe-corridor containment (Remark 2).
* `heuristicUnitDir_norm` and `heuristicAlpha_pos`: properties of the Remark 3 heuristic
  parameters `(α, \hat{r})`.
* `lagrangeCost_paramFlat_in_ab` and `timeSocp_totalDuration_eq_integral`: algebraic and
  integral bridges connecting `OPT`/`FLAT-OPT` to `TIME-SOCP` (`\eqref{B-SOCP}`).
* `exists_curved_soc_feasible_witness` and `exists_quartic_restToRest_feasible_witness`:
  concrete non-degenerate intended-domain witnesses demonstrating joint satisfiability of
  `ProblemData`, `IsPathSocpFeasible`, `IsTimeSocpFeasible`, `IsSpeedSocpFeasible`,
  `IsFlatOptFeasible`, and `IsOptFeasible` with non-zero steering angle, non-zero acceleration,
  a strict second-order cone drivable region, and rest-to-rest zero-speed motion.
-/

public section

namespace Papers.arxiv_2204_08980

/-! ### 1. Heading-Branch Recovery and Auxiliary Bridges (Remarks 2–3, `TIME-SOCP`) -/

/-- Whenever `|ψ - φ| ≤ π` and `0 < inner ℝ (unitDir φ) (c • unitDir ψ)` with `0 < c`, the
angular separation satisfies `|ψ - φ| < π / 2`. -/
theorem abs_sub_lt_pi_div_two_of_inner_pos {φ ψ c : ℝ} (hc : 0 < c)
    (hbranch : |ψ - φ| ≤ Real.pi)
    (hpos : 0 < inner ℝ (unitDir φ) (c • unitDir ψ)) :
    |ψ - φ| < Real.pi / 2 := by
  have hinner : inner ℝ (unitDir φ) (c • unitDir ψ) = c * Real.cos (ψ - φ) := by
    rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, unitDir_zero_coord, unitDir_one_coord]
    have hcos : Real.cos (ψ - φ) = Real.cos φ * Real.cos ψ + Real.sin φ * Real.sin ψ := by
      rw [Real.cos_sub]; ring
    rw [hcos]; ring
  rw [hinner] at hpos
  have hcos_pos : 0 < Real.cos (ψ - φ) := pos_of_mul_pos_right hpos hc.le
  by_contra hnot
  push Not at hnot
  have hle_pi : Real.pi / 2 ≤ |ψ - φ| := hnot
  have hle_sub : 0 ≤ |ψ - φ| - Real.pi / 2 := sub_nonneg.mpr hle_pi
  have hsub_le : |ψ - φ| - Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (|ψ - φ| - Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hle_sub hsub_le
  have hcos_nonpos : Real.cos (ψ - φ) ≤ 0 := by
    have h1 : Real.cos (ψ - φ) = Real.cos |ψ - φ| := (Real.cos_abs (ψ - φ)).symm
    have h2 : |ψ - φ| = (|ψ - φ| - Real.pi / 2) + Real.pi / 2 := by ring
    rw [h1, h2, Real.cos_add_pi_div_two]
    linarith
  linarith

/-- **Remark 2 (safe corridor containment)**: if a B-spline path (`1 ≤ d ≤ N`) has its locally
active control points `j ∈ {i - d, ..., i}` inside a convex corridor segment `D_seg i` on each
span `i ∈ {d, ..., N}`, then the path lies in `D_seg i` on `[ζ_i, ζ_{i+1})` and in `D_seg N` at
`s = 1`. -/
theorem prop3_safeCorridor_path_mem {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {Θ : Fin (N + 1) → Pos} {D_seg : ℕ → Set Pos}
    (hconv : ∀ i, d ≤ i → i ≤ N → Convex ℝ (D_seg i))
    (hctrl : ∀ i, d ≤ i → i ≤ N →
      ∀ j : Fin (N + 1), i - d ≤ j.val → j.val ≤ i → Θ j ∈ D_seg i) :
    (∀ i, d ≤ i → i ≤ N →
      ∀ s ∈ Set.Ico (BSpline.clampedUniformKnot N d 0 1 i)
        (BSpline.clampedUniformKnot N d 0 1 (i + 1)),
        bsplinePath d N Θ s ∈ D_seg i) ∧
    bsplinePath d N Θ 1 ∈ D_seg N := by
  refine ⟨fun i hdi hiN s hs ↦ ?_, ?_⟩
  · rw [bsplinePath_def]
    have hmem := BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex_local
      (d := d) (N := N) (r := 0) (by omega) hdi hiN zero_lt_one Θ (hconv i hdi hiN)
      (fun j hj1 hj2 ↦ by simpa [BSpline.vcp_zero] using hctrl i hdi hiN j hj1 hj2) hs
    simpa [iteratedDerivWithin_zero] using hmem
  · rw [bsplinePath_one hdN Θ]
    exact hctrl N hdN le_rfl (Fin.last N) (by dsimp; omega) (by dsimp; omega)

/-- **Remark 3 (heuristic direction unit norm)**: whenever `r_f ≠ r_0`, the heuristic reference
direction `(r_f - r_0) / ‖r_f - r_0‖` has unit Euclidean norm. -/
theorem heuristicUnitDir_norm {r0 rf : Pos} (hne : rf ≠ r0) :
    ‖(‖rf - r0‖)⁻¹ • (rf - r0)‖ = 1 := by
  have hpos : 0 < ‖rf - r0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- **Remark 3 (heuristic slope positivity)**: for `0 < L`, `0 < γBar < π / 2`, and `r_f ≠ r_0`,
the heuristic slope `2 * tan γBar * ‖r_f - r_0‖ / L` is strictly positive. -/
theorem heuristicAlpha_pos {L γBar : ℝ} {r0 rf : Pos} (hL : 0 < L)
    (hγ_pos : 0 < γBar) (hγ_lt : γBar < Real.pi / 2) (hne : rf ≠ r0) :
    0 < 2 * Real.tan γBar * ‖rf - r0‖ / L := by
  have htan : 0 < Real.tan γBar := Real.tan_pos_of_pos_of_lt_pi_div_two hγ_pos hγ_lt
  have hpos : 0 < ‖rf - r0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  positivity

/-- Objective bridge (§III-C, `OPT` vs `FLAT-OPT`): for the acceleration-norm Lagrange cost
`lagrangeCost`, the objective functional evaluated on `(paramFlatState, paramFlatInput)` equals
`ν * t_f + ∫ t in 0..t_f, ‖paramFlatOutputDDot t_f θ s t‖ ^ 2`. -/
theorem optObjective_paramFlat_eq_lagrange {ν φ t_f : ℝ} {θ : ℝ → Pos} {s : ℝ → ℝ}
    (htf : 0 ≤ t_f)
    (hθ' : ∀ t ∈ Set.Icc 0 t_f, pathDeriv θ (s t) ≠ 0) :
    optObjective ν t_f lagrangeCost (paramFlatState φ t_f θ s) (paramFlatInput t_f θ s) =
      ν * t_f + ∫ t in (0 : ℝ)..t_f, ‖paramFlatOutputDDot t_f θ s t‖ ^ 2 := by
  rw [optObjective_def]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le htf] at ht
  exact lagrangeCost_paramFlat_eq_norm_sq (hθ' t ht)

/-- Reparameterization of the Lagrange cost in terms of `(a, b) = (\ddot{s}, \dot{s}^2)` (§IV-B,
L783–793): whenever `θ'(s(t)) ≠ 0`, `lagrangeCost` equals `timeSocpLagrange θ (s t) s'' (s'^2)`. -/
theorem lagrangeCost_paramFlat_in_ab {φ t_f : ℝ} {θ : ℝ → Pos} {s : ℝ → ℝ} {t : ℝ}
    (hθ' : pathDeriv θ (s t) ≠ 0) :
    lagrangeCost (paramFlatState φ t_f θ s t) (paramFlatInput t_f θ s t) =
      timeSocpLagrange θ (s t) (speedDeriv2 t_f s t) ((speedDeriv t_f s t) ^ 2) := by
  rw [lagrangeCost_paramFlat_eq_norm_sq hθ', paramFlatOutputDDot_def, timeSocpLagrange_def]

/-- Exact total-duration integral identity for `TIME-SOCP` (`\eqref{time_int}`): for any
piecewise-constant-acceleration profile `a, b` feasible for the `TIME-SOCP` finite-difference laws
with `b i > 0`, the sum of segment time integrals equals `timeSocpTotalDuration N_t b`. -/
theorem timeSocp_totalDuration_eq_integral {N_t : ℕ} (hNt : 1 ≤ N_t)
    {a b : Fin (N_t + 1) → ℝ} (hb_pos : ∀ i : Fin (N_t + 1), 0 < b i)
    (hdiff : ∀ i : Fin N_t, 2 * (1 / (N_t : ℝ)) * a i.succ = b i.succ - b i.castSucc) :
    (∑ i : Fin N_t,
      ∫ s in (timeGridPoint N_t i.castSucc)..(timeGridPoint N_t i.succ),
        (Real.sqrt (b i.castSucc + 2 * a i.succ * (s - timeGridPoint N_t i.castSucc)))⁻¹) =
      timeSocpTotalDuration N_t b := by
  have hNt_pos : (0 : ℝ) < (N_t : ℝ) := by positivity
  have hΔ : (0 : ℝ) < 1 / (N_t : ℝ) := div_pos one_pos hNt_pos
  rw [timeSocpTotalDuration_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsucc : timeGridPoint N_t i.succ = timeGridPoint N_t i.castSucc + 1 / (N_t : ℝ) := by
    simp only [timeGridPoint_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsucc]
  exact timeSocp_segment_integral_eq hΔ (hb_pos i.castSucc) (hb_pos i.succ) (hdiff i)

/-! ### 2. Main Theorem (`\label{main}`, `\eqref{thrm1_safety}`) -/

/-- **Main Safety and Feasibility Theorem (Theorem 1, `\label{main}`, `\eqref{thrm1_safety}`)**:
Let `θ` be a B-spline path feasible in `PATH-SOCP` (`\eqref{A-SOCP}`) with reference unit direction
`unitDir φ` and convex obstacle-free region `P.D`, and let `s` be a B-spline speed profile of
duration `t_f` feasible in `SPEED-SOCP` (`\eqref{C-SOCP}`). Provided the endpoint headings lie in
the canonical `2π`-branch `|statePsi P.x0 - φ| ≤ π` and `|statePsi P.xf - φ| ≤ π`, the
state-input trajectory `(x(t), u(t))` recovered from the parameterized flat output
`y(t) = θ(s(t))` via `(paramFlatState φ, paramFlatInput)` satisfies:
1. All boundary conditions `x(0) = P.x0`, `x(t_f) = P.xf`, and the kinematic bicycle ODE on
   `[0, t_f]`;
2. All four continuous-time safety specifications (`steeringSafetySet`, `drivableSafetySet`,
   `speedSafetySet`, `accelSafetySet`) for every `t ∈ [0, t_f]` (in particular `[0, t_f)`);
3. Feasibility in both `FLAT-OPT` (`\eqref{FLAT-OPT}`) and `OPT` (`\eqref{OPT-CTRL}`), with
   Lagrange integrand `lagrangeCost (x t) (u t) = ‖paramFlatOutputDDot t_f θ s t‖ ^ 2`. -/
theorem theorem1_main {P : ProblemData} {α φ t_f : ℝ} {dθ Nθ ds Ns : ℕ}
    {Θ : Fin (Nθ + 1) → Pos} {vOver vUnder aBarTheta β : ℝ}
    {p : Fin (Ns + 1) → ℝ} {κBar εBar : Fin (Ns - ds + 1) → ℝ}
    (hD : Convex ℝ P.D)
    (hpath : IsPathSocpFeasible P α (unitDir φ) dθ Nθ Θ vOver vUnder aBarTheta β)
    (hspeed : IsSpeedSocpFeasible P vOver aBarTheta t_f ds Ns p κBar εBar)
    (hψ0 : |statePsi P.x0 - φ| ≤ Real.pi)
    (hψf : |statePsi P.xf - φ| ≤ Real.pi) :
    let θ := bsplinePath dθ Nθ Θ
    let s := bsplineSpeed ds Ns t_f p
    let x := paramFlatState φ t_f θ s
    let u := paramFlatInput t_f θ s
    IsFlatOptFeasible P φ t_f θ s ∧
    IsOptFeasible P t_f x u ∧
    x 0 = P.x0 ∧
    x t_f = P.xf ∧
    (∀ t ∈ Set.Icc 0 t_f,
      (x t, u t) ∈ steeringSafetySet P.L P.γBar ∧
      x t ∈ drivableSafetySet P.D ∩ speedSafetySet P.vBar ∧
      u t ∈ accelSafetySet P.aBar) ∧
    (∀ t ∈ Set.Ico 0 t_f,
      (x t, u t) ∈ steeringSafetySet P.L P.γBar ∧
      x t ∈ drivableSafetySet P.D ∩ speedSafetySet P.vBar ∧
      u t ∈ accelSafetySet P.aBar) ∧
    optObjective P.ν t_f lagrangeCost x u =
      P.ν * t_f + ∫ t in (0 : ℝ)..t_f, ‖paramFlatOutputDDot t_f θ s t‖ ^ 2 := by
  dsimp only
  set θ := bsplinePath dθ Nθ Θ
  set s := bsplineSpeed ds Ns t_f p
  set x := paramFlatState φ t_f θ s
  set u := paramFlatInput t_f θ s
  obtain ⟨hθ_path, hθ0, hθ1, hθ'0, hθ'1, _hvUnder_pos, _hv_le, hvOver_pos, haBarTheta_nn,
    hreg, hθ'_ub, hθ''_ub, hcurv, hobs⟩ := pathSocp_consequences hD hpath
  obtain ⟨hs_prof, _hs_surj, ⟨hs0, hstf⟩, ⟨hv0_eq, hvf_eq⟩, hvel_bnd, hacc_bnd⟩ :=
    speedSocp_consequences hspeed hvOver_pos haBarTheta_nn hθ'_ub hθ''_ub
  have htf_pos : 0 < t_f := hspeed.1
  have hψ0_lt : |statePsi P.x0 - φ| < Real.pi / 2 := by
    have hinner0 := hreg 0 ⟨le_rfl, zero_le_one⟩
    rw [hθ'0] at hinner0
    exact abs_sub_lt_pi_div_two_of_inner_pos hvOver_pos hψ0 hinner0
  have hψf_lt : |statePsi P.xf - φ| < Real.pi / 2 := by
    have hinner1 := hreg 1 ⟨zero_le_one, le_rfl⟩
    rw [hθ'1] at hinner1
    exact abs_sub_lt_pi_div_two_of_inner_pos hvOver_pos hψf hinner1
  have hθ0_eq : θ 0 = statePos P.x0 := hθ0
  have hθ1_eq : θ 1 = statePos P.xf := hθ1
  have hθ'0_eq : pathDeriv θ 0 = vOver • unitDir (statePsi P.x0) := hθ'0
  have hθ'1_eq : pathDeriv θ 1 = vOver • unitDir (statePsi P.xf) := hθ'1
  have hs0_eq : s 0 = 0 := hs0
  have hstf_eq : s t_f = 1 := hstf
  have hnorm_θ'0 : ‖pathDeriv θ 0‖ = vOver := by
    rw [hθ'0_eq, norm_smul, Real.norm_of_nonneg hvOver_pos.le, norm_unitDir, mul_one]
  have hnorm_θ'1 : ‖pathDeriv θ 1‖ = vOver := by
    rw [hθ'1_eq, norm_smul, Real.norm_of_nonneg hvOver_pos.le, norm_unitDir, mul_one]
  have hx0 : x 0 = P.x0 := by
    ext i
    fin_cases i
    · change θ (s 0) 0 = P.x0 0
      rw [hs0_eq, hθ0_eq]; rfl
    · change θ (s 0) 1 = P.x0 1
      rw [hs0_eq, hθ0_eq]; rfl
    · change speedDeriv t_f s 0 * ‖pathDeriv θ (s 0)‖ = P.x0 2
      rw [hs0_eq, hnorm_θ'0, mul_comm]; exact hv0_eq
    · change rotatedHeading φ (pathDeriv θ (s 0)) = P.x0 3
      rw [hs0_eq, hθ'0_eq]
      exact rotatedHeading_smul_unitDir hvOver_pos hψ0_lt
  have hxf : x t_f = P.xf := by
    ext i
    fin_cases i
    · change θ (s t_f) 0 = P.xf 0
      rw [hstf_eq, hθ1_eq]; rfl
    · change θ (s t_f) 1 = P.xf 1
      rw [hstf_eq, hθ1_eq]; rfl
    · change speedDeriv t_f s t_f * ‖pathDeriv θ (s t_f)‖ = P.xf 2
      rw [hstf_eq, hnorm_θ'1, mul_comm]; exact hvf_eq
    · change rotatedHeading φ (pathDeriv θ (s t_f)) = P.xf 3
      rw [hstf_eq, hθ'1_eq]
      exact rotatedHeading_smul_unitDir hvOver_pos hψf_lt
  have hflat : IsFlatOptFeasible P φ t_f θ s :=
    ⟨htf_pos, hθ_path, hs_prof, hreg, hx0, hxf, hcurv, hobs, hvel_bnd, hacc_bnd⟩
  obtain ⟨hopt, _hlag⟩ := prop_flatOpt_implies_opt hflat
  have hθ'ne : ∀ t ∈ Set.Icc 0 t_f, pathDeriv θ (s t) ≠ 0 := fun t ht ↦ by
    have hpos := hreg (s t) (hs_prof.2 ht)
    intro hzero
    rw [hzero, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hsafe_Icc : ∀ t ∈ Set.Icc 0 t_f,
      (x t, u t) ∈ steeringSafetySet P.L P.γBar ∧
      x t ∈ drivableSafetySet P.D ∩ speedSafetySet P.vBar ∧
      u t ∈ accelSafetySet P.aBar := fun t ht ↦
    ⟨hopt.2.2.2.2.2.2.1 t ht,
      ⟨hopt.2.2.2.2.2.2.2 t ht, hopt.2.2.2.2.1 t ht⟩,
      hopt.2.2.2.2.2.1 t ht⟩
  refine ⟨hflat, hopt, hx0, hxf, hsafe_Icc, fun t ht ↦ hsafe_Icc t ⟨ht.1, ht.2.le⟩,
    optObjective_paramFlat_eq_lagrange htf_pos.le hθ'ne⟩

/-- **Literal `arctan` specialization of Theorem 1 (`\eqref{flat_map}`, `\label{main}`)**:
When `rHat = !₂[1, 0] = unitDir 0` (eastward heading sector `ψ ∈ (-π/2, π/2)`), at every positive
speed instant `0 < speedDeriv t_f s t`, the parameterized flat maps coincide verbatim with the
literal principal-branch flat maps `rawFlatState` and `rawFlatInput`. When `0 < speedDeriv t_f s t`
across the entire horizon `[0, t_f]`, `(rawFlatState, rawFlatInput)` itself is feasible in `OPT`. -/
theorem theorem1_literal_arctan {P : ProblemData} {α t_f : ℝ} {dθ Nθ ds Ns : ℕ}
    {Θ : Fin (Nθ + 1) → Pos} {vOver vUnder aBarTheta β : ℝ}
    {p : Fin (Ns + 1) → ℝ} {κBar εBar : Fin (Ns - ds + 1) → ℝ}
    (hD : Convex ℝ P.D)
    (hpath : IsPathSocpFeasible P α (unitDir 0) dθ Nθ Θ vOver vUnder aBarTheta β)
    (hspeed : IsSpeedSocpFeasible P vOver aBarTheta t_f ds Ns p κBar εBar)
    (hψ0 : |statePsi P.x0| ≤ Real.pi)
    (hψf : |statePsi P.xf| ≤ Real.pi) :
    let θ := bsplinePath dθ Nθ Θ
    let s := bsplineSpeed ds Ns t_f p
    let xRaw : ℝ → State := fun t ↦
      rawFlatState (paramFlatOutput θ s t) (paramFlatOutputDot t_f θ s t)
    let uRaw : ℝ → Input := fun t ↦
      rawFlatInput (paramFlatOutputDot t_f θ s t) (paramFlatOutputDDot t_f θ s t)
    IsOptFeasible P t_f (paramFlatState 0 t_f θ s) (paramFlatInput t_f θ s) ∧
    (∀ t ∈ Set.Icc 0 t_f, 0 < speedDeriv t_f s t →
      paramFlatState 0 t_f θ s t = xRaw t ∧ paramFlatInput t_f θ s t = uRaw t) ∧
    ((∀ t ∈ Set.Icc 0 t_f, 0 < speedDeriv t_f s t) → IsOptFeasible P t_f xRaw uRaw) := by
  dsimp only
  set θ := bsplinePath dθ Nθ Θ
  set s := bsplineSpeed ds Ns t_f p
  set xRaw : ℝ → State := fun t ↦
    rawFlatState (paramFlatOutput θ s t) (paramFlatOutputDot t_f θ s t)
  set uRaw : ℝ → Input := fun t ↦
    rawFlatInput (paramFlatOutputDot t_f θ s t) (paramFlatOutputDDot t_f θ s t)
  obtain ⟨hflat, hopt, _hx0, _hxf, _hsafe1, _hsafe2, _hobj⟩ :=
    theorem1_main hD hpath hspeed (by simpa using hψ0) (by simpa using hψf)
  have hagree : ∀ t ∈ Set.Icc 0 t_f, 0 < speedDeriv t_f s t →
      paramFlatState 0 t_f θ s t = xRaw t ∧ paramFlatInput t_f θ s t = uRaw t := by
    intro t ht hspos
    have hreg := hflat.2.2.2.1 (s t) (hflat.2.2.1.2 ht)
    have hne : pathDeriv θ (s t) ≠ 0 := by
      intro hzero
      rw [hzero, inner_zero_right] at hreg
      exact lt_irrefl 0 hreg
    exact paramFlat_eq_rawFlat hspos hne
  refine ⟨hopt, hagree, fun hpos ↦ ?_⟩
  have htf_pos : 0 < t_f := hopt.1
  have hxeq : ∀ t ∈ Set.Icc 0 t_f, xRaw t = paramFlatState 0 t_f θ s t :=
    fun t ht ↦ (hagree t ht (hpos t ht)).1.symm
  have hueq : ∀ t ∈ Set.Icc 0 t_f, uRaw t = paramFlatInput t_f θ s t :=
    fun t ht ↦ (hagree t ht (hpos t ht)).2.symm
  have htraj : IsBicycleTrajectory t_f xRaw uRaw := by
    intro t ht
    have hd := hopt.2.1 t ht
    rw [hxeq t ht, hueq t ht]
    exact hd.congr (fun τ hτ ↦ hxeq τ hτ) (hxeq t ht)
  exact ⟨htf_pos, htraj,
    by rw [hxeq 0 ⟨le_rfl, htf_pos.le⟩, hopt.2.2.1],
    by rw [hxeq t_f ⟨htf_pos.le, le_rfl⟩, hopt.2.2.2.1],
    fun t ht ↦ by rw [hxeq t ht]; exact hopt.2.2.2.2.1 t ht,
    fun t ht ↦ by rw [hueq t ht]; exact hopt.2.2.2.2.2.1 t ht,
    fun t ht ↦ by rw [hxeq t ht, hueq t ht]; exact hopt.2.2.2.2.2.2.1 t ht,
    fun t ht ↦ by rw [hxeq t ht]; exact hopt.2.2.2.2.2.2.2 t ht⟩

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

private def curvedObstacleSet : Set Pos :=
  socSet (ContinuousLinearMap.id ℝ Pos) (-!₂[6, 2]) 0 10

private noncomputable def curvedProblem : ProblemData where
  x0 := mkState 0 0 (1 / 2) 0
  xf := mkState 13 4 (3 / 2) 0
  L := 1
  vBar := 2
  aBar := 1
  γBar := Real.pi / 4
  D := curvedObstacleSet
  ν := 1
  hL := zero_lt_one
  hvBar := by norm_num
  haBar := zero_lt_one
  hγBar_pos := by linarith [Real.pi_pos]
  hγBar_lt := by linarith [Real.pi_pos]
  hν := zero_lt_one

private def curvedTheta : Fin 4 → Pos :=
  ![!₂[0, 0], !₂[5, 0], !₂[8, 4], !₂[13, 4]]

private noncomputable def curvedSpeedCtrl : Fin 4 → ℝ :=
  ![0, 1 / 6, 1 / 2, 1]

private theorem norm_pos_sq_witness (a b : ℝ) : ‖(!₂[a, b] : Pos)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem norm_le_of_sq_le_sq {v : Pos} {c : ℝ} (hc : 0 ≤ c) (hsq : ‖v‖ ^ 2 ≤ c ^ 2) :
    ‖v‖ ≤ c := by
  nlinarith [norm_nonneg v]

private theorem vcp_clampedUniform_diag_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} {a b : ℝ} (p : Fin (N + 1) → E)
    {j : Fin (N + 2)} (hlo : 1 ≤ j.val) (hhi : j.val ≤ N) :
    BSpline.vcp (BSpline.clampedUniformKnot N N a b) N N p 1 j =
      ((N : ℝ) / (b - a)) • (p ⟨j.val, by omega⟩ - p ⟨j.val - 1, by omega⟩) := by
  rw [BSpline.vcp_succ_of_mem _ N N p 0 hlo hhi, BSpline.vcp_zero, BSpline.vcp_zero,
    BSpline.clampedUniformKnot_of_ge le_rfl a b (by omega),
    BSpline.clampedUniformKnot_of_le N N a b hhi, Nat.sub_zero]

private theorem vcp_clampedUniform_diag_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} {a b : ℝ} (p : Fin (N + 1) → E)
    {j : ℕ} (hlo : 2 ≤ j) (hhi : j ≤ N) :
    BSpline.vcp (BSpline.clampedUniformKnot N N a b) N N p 2 ⟨j, by omega⟩ =
      (((N - 1 : ℕ) : ℝ) / (b - a)) •
        (BSpline.vcp (BSpline.clampedUniformKnot N N a b) N N p 1 ⟨j, by omega⟩ -
         BSpline.vcp (BSpline.clampedUniformKnot N N a b) N N p 1 ⟨j - 1, by omega⟩) := by
  rw [BSpline.vcp_succ_of_mem _ N N p 1 (by dsimp; omega) (by dsimp; omega),
    BSpline.clampedUniformKnot_of_ge le_rfl a b (by dsimp; omega),
    BSpline.clampedUniformKnot_of_le N N a b (by dsimp; exact hhi)]

private theorem pos_sub_eq {a b c d x y : ℝ} (hx : a - c = x) (hy : b - d = y) :
    (!₂[a, b] : Pos) - !₂[c, d] = !₂[x, y] := by
  ext i
  fin_cases i
  · simp [hx]
  · simp [hy]

private theorem curvedTheta_vcp1 (j : Fin 5) (hlo : 1 ≤ j.val) (hhi : j.val ≤ 3) :
    bsplinePathVcp 3 3 curvedTheta 1 j =
      if j.val = 2 then !₂[9, 12] else !₂[15, 0] := by
  fin_cases j <;> dsimp
  · exact absurd hlo (by decide)
  · rw [bsplinePathVcp_def]
    refine (vcp_clampedUniform_diag_one curvedTheta (j := 1) (by decide) (by decide)).trans ?_
    ext i; fin_cases i
    · simp [curvedTheta]; norm_num
    · simp [curvedTheta]
  · rw [bsplinePathVcp_def]
    refine (vcp_clampedUniform_diag_one curvedTheta (j := 2) (by decide) (by decide)).trans ?_
    ext i; fin_cases i <;> simp [curvedTheta] <;> norm_num
  · rw [bsplinePathVcp_def]
    refine (vcp_clampedUniform_diag_one curvedTheta (j := 3) (by decide) (by decide)).trans ?_
    ext i; fin_cases i
    · simp [curvedTheta]; norm_num
    · simp [curvedTheta]
  · exact absurd hhi (by decide)

private theorem curvedTheta_vcp2 (j : Fin 6) (hlo : 2 ≤ j.val) (hhi : j.val ≤ 3) :
    bsplinePathVcp 3 3 curvedTheta 2 j =
      if j.val = 2 then !₂[-12, 24] else !₂[12, -24] := by
  have hv1 : BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 1) 3 3 curvedTheta 1 ⟨1, by decide⟩ =
      !₂[15, 0] := by
    simpa [bsplinePathVcp_def] using curvedTheta_vcp1 ⟨1, by decide⟩ (by decide) (by decide)
  have hv2 : BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 1) 3 3 curvedTheta 1 ⟨2, by decide⟩ =
      !₂[9, 12] := by
    simpa [bsplinePathVcp_def] using curvedTheta_vcp1 ⟨2, by decide⟩ (by decide) (by decide)
  have hv3 : BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 1) 3 3 curvedTheta 1 ⟨3, by decide⟩ =
      !₂[15, 0] := by
    simpa [bsplinePathVcp_def] using curvedTheta_vcp1 ⟨3, by decide⟩ (by decide) (by decide)
  fin_cases j <;> dsimp
  · exact absurd hlo (by decide)
  · exact absurd hlo (by decide)
  · rw [bsplinePathVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 1) 3 3 curvedTheta 2 ⟨2, by decide⟩ =
      !₂[-12, 24]
    rw [vcp_clampedUniform_diag_two curvedTheta (j := 2) (by decide) (by decide), hv2,
      show (⟨2 - 1, by decide⟩ : Fin 5) = ⟨1, by decide⟩ from rfl, hv1]
    ext i; fin_cases i <;> norm_num
  · rw [bsplinePathVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 1) 3 3 curvedTheta 2 ⟨3, by decide⟩ =
      !₂[12, -24]
    rw [vcp_clampedUniform_diag_two curvedTheta (j := 3) (by decide) (by decide), hv3,
      show (⟨3 - 1, by decide⟩ : Fin 5) = ⟨2, by decide⟩ from rfl, hv2]
    ext i; fin_cases i <;> norm_num
  · exact absurd hhi (by decide)
  · exact absurd hhi (by decide)

private theorem curvedSpeedCtrl_vcp1 (j : Fin 5) (hlo : 1 ≤ j.val) (hhi : j.val ≤ 3) :
    bsplineSpeedVcp 3 3 15 curvedSpeedCtrl 1 j =
      if j.val = 1 then 1 / 30 else if j.val = 2 then 1 / 15 else 1 / 10 := by
  fin_cases j <;> dsimp
  · exact absurd hlo (by decide)
  · rw [bsplineSpeedVcp_def]
    refine (vcp_clampedUniform_diag_one curvedSpeedCtrl (j := 1) (by decide) (by decide)).trans ?_
    simp [curvedSpeedCtrl]; norm_num
  · rw [bsplineSpeedVcp_def]
    refine (vcp_clampedUniform_diag_one curvedSpeedCtrl (j := 2) (by decide) (by decide)).trans ?_
    simp [curvedSpeedCtrl]; norm_num
  · rw [bsplineSpeedVcp_def]
    refine (vcp_clampedUniform_diag_one curvedSpeedCtrl (j := 3) (by decide) (by decide)).trans ?_
    simp [curvedSpeedCtrl]; norm_num
  · exact absurd hhi (by decide)

private theorem curvedSpeedCtrl_vcp2 (j : Fin 6) (hlo : 2 ≤ j.val) (hhi : j.val ≤ 3) :
    bsplineSpeedVcp 3 3 15 curvedSpeedCtrl 2 j = 1 / 225 := by
  have hv1 :
      BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 15) 3 3 curvedSpeedCtrl 1 ⟨1, by decide⟩ =
        1 / 30 := by
    simpa [bsplineSpeedVcp_def] using curvedSpeedCtrl_vcp1 ⟨1, by decide⟩ (by decide) (by decide)
  have hv2 :
      BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 15) 3 3 curvedSpeedCtrl 1 ⟨2, by decide⟩ =
        1 / 15 := by
    simpa [bsplineSpeedVcp_def] using curvedSpeedCtrl_vcp1 ⟨2, by decide⟩ (by decide) (by decide)
  have hv3 :
      BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 15) 3 3 curvedSpeedCtrl 1 ⟨3, by decide⟩ =
        1 / 10 := by
    simpa [bsplineSpeedVcp_def] using curvedSpeedCtrl_vcp1 ⟨3, by decide⟩ (by decide) (by decide)
  fin_cases j <;> dsimp
  · exact absurd hlo (by decide)
  · exact absurd hlo (by decide)
  · rw [bsplineSpeedVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 15) 3 3 curvedSpeedCtrl 2
      ⟨2, by decide⟩ = 1 / 225
    rw [vcp_clampedUniform_diag_two curvedSpeedCtrl (j := 2) (by decide) (by decide), hv2,
      show (⟨2 - 1, by decide⟩ : Fin 5) = ⟨1, by decide⟩ from rfl, hv1]
    norm_num
  · rw [bsplineSpeedVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 3 3 0 15) 3 3 curvedSpeedCtrl 2
      ⟨3, by decide⟩ = 1 / 225
    rw [vcp_clampedUniform_diag_two curvedSpeedCtrl (j := 3) (by decide) (by decide), hv3,
      show (⟨3 - 1, by decide⟩ : Fin 5) = ⟨2, by decide⟩ from rfl, hv2]
    norm_num
  · exact absurd hhi (by decide)
  · exact absurd hhi (by decide)

/-- **Joint non-vacuity witness on a curved cubic B-spline lane-change inside a strict SOC disk**:
All hypotheses of `theorem1_main` (together with `IsTimeSocpFeasible` and `theorem1_literal_arctan`)
are jointly satisfied by a non-degenerate curved trajectory (`d = 3, N = 3`, `t_f = 15`) with
strict SOC obstacle set `‖r - (6, 2)‖ ≤ 10`, strictly positive speed, non-zero steering angle
`steeringAngle ≠ 0`, and non-zero longitudinal acceleration `inputVdot ≠ 0`. -/
theorem exists_curved_soc_feasible_witness :
    ∃ (P : ProblemData) (Θ : Fin 4 → Pos) (p : Fin 4 → ℝ)
      (a b c d : Fin 2 → ℝ) (κBar εBar : Fin 1 → ℝ),
      Convex ℝ P.D ∧
      P.D ≠ Set.univ ∧
      IsPathSocpFeasible P 6 (unitDir 0) 3 3 Θ 15 9 27 27 ∧
      IsTimeSocpFeasible P (bsplinePath 3 3 Θ) 1 a b c d ∧
      IsSpeedSocpFeasible P 15 27 15 3 3 p κBar εBar ∧
      let θ := bsplinePath 3 3 Θ
      let s := bsplineSpeed 3 3 15 p
      let x := paramFlatState 0 15 θ s
      let u := paramFlatInput 15 θ s
      IsOptFeasible P 15 x u ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 15, 0 < speedDeriv 15 s t) ∧
      steeringAngle P.L (x 0) (u 0) ≠ 0 ∧
      inputVdot (u 0) ≠ 0 := by
  let P := curvedProblem
  let Θ := curvedTheta
  let p := curvedSpeedCtrl
  let a : Fin 2 → ℝ := ![1 / 225, 1 / 225]
  let b : Fin 2 → ℝ := ![1 / 900, 1 / 100]
  let c : Fin 2 → ℝ := ![1 / 30, 1 / 10]
  let d : Fin 2 → ℝ := ![15, 15]
  let κBar : Fin 1 → ℝ := fun _ ↦ 1 / 10
  let εBar : Fin 1 → ℝ := fun _ ↦ 1 / 225
  have hD : Convex ℝ P.D := by
    change Convex ℝ curvedObstacleSet
    rw [curvedObstacleSet]
    exact convex_socSet _ _ _ _
  have hD_ne : P.D ≠ Set.univ := by
    intro h
    have hmem : (!₂[100, 100] : Pos) ∈ P.D := h.symm ▸ Set.mem_univ _
    rw [show P.D = curvedObstacleSet from rfl, curvedObstacleSet,
      mem_socSet_iff, memSOC_iff] at hmem
    have hsq : ‖(!₂[100, 100] : Pos) - !₂[6, 2]‖ ^ 2 ≤
        (inner ℝ (0 : Pos) !₂[100, 100] + 10) ^ 2 := by
      have hle : ‖ContinuousLinearMap.id ℝ Pos (!₂[100, 100] : Pos) + (-!₂[6, 2])‖ ≤
          inner ℝ (0 : Pos) !₂[100, 100] + 10 := hmem
      have heq : ContinuousLinearMap.id ℝ Pos (!₂[100, 100] : Pos) + (-!₂[6, 2]) =
          !₂[100, 100] - !₂[6, 2] := (sub_eq_add_neg _ _).symm
      rw [heq] at hle
      have hnn : 0 ≤ ‖(!₂[100, 100] : Pos) - !₂[6, 2]‖ := norm_nonneg _
      nlinarith
    have hcalc : (!₂[100, 100] : Pos) - !₂[6, 2] = !₂[94, 98] := by
      ext i; fin_cases i <;> norm_num
    rw [hcalc, norm_pos_sq_witness, inner_zero_left, zero_add] at hsq
    norm_num at hsq
  have hunit0 : unitDir 0 = !₂[1, 0] := by
    rw [unitDir_def, Real.cos_zero, Real.sin_zero]
  have hpath : IsPathSocpFeasible P 6 (unitDir 0) 3 3 Θ 15 9 27 27 := by
    refine ⟨le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx0 : P.x0 = mkState 0 0 (1 / 2) 0 := rfl
      rw [hx0, statePos_mkState, mkPos_def]
      ext i; fin_cases i <;> simp [Θ, curvedTheta]
    · have hxf : P.xf = mkState 13 4 (3 / 2) 0 := rfl
      rw [hxf, statePos_mkState, mkPos_def]
      ext i; fin_cases i <;> simp [Θ, curvedTheta]
    · rw [curvedTheta_vcp1 ⟨1, by decide⟩ (by decide) (by decide)]
      change (!₂[15, 0] : Pos) = (15 : ℝ) • unitDir (statePsi (mkState 0 0 (1 / 2) 0))
      rw [statePsi_mkState, hunit0]; ext i; fin_cases i <;> norm_num
    · rw [curvedTheta_vcp1 ⟨3, by decide⟩ (by decide) (by decide)]
      change (!₂[15, 0] : Pos) = (15 : ℝ) • unitDir (statePsi (mkState 13 4 (3 / 2) 0))
      rw [statePsi_mkState, hunit0]; ext i; fin_cases i <;> norm_num
    · intro j hlo hhi
      rw [curvedTheta_vcp1 j hlo hhi]
      split_ifs
      · exact norm_le_of_sq_le_sq (by norm_num) (by rw [norm_pos_sq_witness]; norm_num)
      · exact norm_le_of_sq_le_sq (by norm_num) (by rw [norm_pos_sq_witness]; norm_num)
    · refine ⟨by norm_num, norm_unitDir 0, by norm_num, by norm_num, ?_, ?_, ?_, by norm_num⟩
      · intro j hlo hhi
        rw [curvedTheta_vcp1 j hlo hhi, hunit0, EuclideanSpace.inner_eq_star_dotProduct]
        split_ifs
        · simp [dotProduct, Fin.sum_univ_two]
        · simp [dotProduct, Fin.sum_univ_two]; norm_num
      · intro j hlo hhi
        rw [curvedTheta_vcp2 j hlo hhi]
        split_ifs
        · exact norm_le_of_sq_le_sq (by norm_num) (by rw [norm_pos_sq_witness]; norm_num)
        · exact norm_le_of_sq_le_sq (by norm_num) (by rw [norm_pos_sq_witness]; norm_num)
      · rw [memSOC_fin2_iff]
        change 0 ≤ 4 * 27 * Real.tan (Real.pi / 4) / 1 + 1 ∧
          (2 * 6) ^ 2 + (4 * Real.tan (Real.pi / 4) / 1 * 27 - 1) ^ 2 ≤
            (4 * 27 * Real.tan (Real.pi / 4) / 1 + 1) ^ 2
        rw [Real.tan_pi_div_four]
        norm_num
    · intro j
      rw [show P.D = curvedObstacleSet from rfl, curvedObstacleSet, mem_socSet_iff, memSOC_iff]
      change ‖ContinuousLinearMap.id ℝ Pos (Θ j) + (-!₂[6, 2])‖ ≤ inner ℝ (0 : Pos) (Θ j) + 10
      rw [inner_zero_left, zero_add]
      have hid : ContinuousLinearMap.id ℝ Pos (Θ j) + (-!₂[6, 2]) = Θ j - !₂[6, 2] :=
        (sub_eq_add_neg _ _).symm
      rw [hid]
      refine norm_le_of_sq_le_sq (by norm_num) ?_
      fin_cases j <;> dsimp only
      · change ‖Θ 0 - !₂[6, 2]‖ ^ 2 ≤ 10 ^ 2
        have hsub : Θ 0 - !₂[6, 2] = !₂[-6, -2] := by
          dsimp [Θ, curvedTheta]; exact pos_sub_eq (by norm_num) (by norm_num)
        rw [hsub, norm_pos_sq_witness]; norm_num
      · change ‖Θ 1 - !₂[6, 2]‖ ^ 2 ≤ 10 ^ 2
        have hsub : Θ 1 - !₂[6, 2] = !₂[-1, -2] := by
          dsimp [Θ, curvedTheta]; exact pos_sub_eq (by norm_num) (by norm_num)
        rw [hsub, norm_pos_sq_witness]; norm_num
      · change ‖Θ 2 - !₂[6, 2]‖ ^ 2 ≤ 10 ^ 2
        have hsub : Θ 2 - !₂[6, 2] = !₂[2, 2] := by
          dsimp [Θ, curvedTheta]; exact pos_sub_eq (by norm_num) (by norm_num)
        rw [hsub, norm_pos_sq_witness]; norm_num
      · change ‖Θ 3 - !₂[6, 2]‖ ^ 2 ≤ 10 ^ 2
        have hsub : Θ 3 - !₂[6, 2] = !₂[7, 2] := by
          dsimp [Θ, curvedTheta]; exact pos_sub_eq (by norm_num) (by norm_num)
        rw [hsub, norm_pos_sq_witness]; norm_num
  have hθ'_0 : pathDeriv (bsplinePath 3 3 Θ) 0 = !₂[15, 0] := by
    rw [pathDeriv_bsplinePath_zero (by decide) le_rfl Θ,
      curvedTheta_vcp1 ⟨1, by decide⟩ (by decide) (by decide)]
    simp
  have hθ'_1 : pathDeriv (bsplinePath 3 3 Θ) 1 = !₂[15, 0] := by
    rw [pathDeriv_bsplinePath_one (by decide) le_rfl Θ,
      curvedTheta_vcp1 ⟨3, by decide⟩ (by decide) (by decide)]
    simp
  have hθ''_0 : pathDeriv2 (bsplinePath 3 3 Θ) 0 = !₂[-12, 24] := by
    rw [pathDeriv2_def, bsplinePath_def,
      BSpline.iteratedDerivWithin_clampedUniformCurve_left (r := 2) (by decide) le_rfl
        zero_lt_one Θ,
      ← bsplinePathVcp_def, curvedTheta_vcp2 ⟨2, by decide⟩ (by decide) (by decide)]
    simp
  have hθ''_1 : pathDeriv2 (bsplinePath 3 3 Θ) 1 = !₂[12, -24] := by
    rw [pathDeriv2_def, bsplinePath_def,
      BSpline.iteratedDerivWithin_clampedUniformCurve_right (r := 2) (by decide) le_rfl
        zero_lt_one Θ,
      ← bsplinePathVcp_def, curvedTheta_vcp2 ⟨3, by decide⟩ (by decide) (by decide)]
    simp
  have htime : IsTimeSocpFeasible P (bsplinePath 3 3 Θ) 1 a b c d := by
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> rw [timeSocp_soc1_iff] <;> simp [b, c] <;> norm_num
    · intro i; fin_cases i; rw [timeSocp_soc2_iff]; simp [c, d]; norm_num
    · intro i; fin_cases i; simp [a, b]; norm_num
    · have hx0 : P.x0 = mkState 0 0 (1 / 2) 0 := rfl
      rw [hθ'_0, norm_pos_sq_witness, hx0, stateV_mkState]; simp [b]; norm_num
    · have hxf : P.xf = mkState 13 4 (3 / 2) 0 := rfl
      rw [hθ'_1, norm_pos_sq_witness, hxf, stateV_mkState]; simp [b]; norm_num
    · intro i; fin_cases i
      · simp only [timeGridPoint_def, Nat.cast_zero, zero_div]
        rw [hθ'_0, norm_pos_sq_witness]; simp [b, P, curvedProblem]; norm_num
      · simp only [timeGridPoint_def, Nat.cast_one, div_one]
        rw [hθ'_1, norm_pos_sq_witness]; simp [b, P, curvedProblem]; norm_num
    · intro i; fin_cases i
      · simp only [timeGridPoint_def, Nat.cast_zero, zero_div]
        rw [hθ'_0, hθ''_0]
        have hnorm0 : ‖(!₂[15, 0] : Pos)‖ = 15 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        have hinner0 : inner ℝ (!₂[15, 0] : Pos) !₂[-12, 24] = -180 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two]; norm_num
        rw [hnorm0, hinner0]; simp [a, b, P, curvedProblem]; norm_num
      · simp only [timeGridPoint_def, Nat.cast_one, div_one]
        rw [hθ'_1, hθ''_1]
        have hnorm1 : ‖(!₂[15, 0] : Pos)‖ = 15 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        have hinner1 : inner ℝ (!₂[15, 0] : Pos) !₂[12, -24] = 180 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two]; norm_num
        rw [hnorm1, hinner1]; simp [a, b, P, curvedProblem]; norm_num
  have hspeed : IsSpeedSocpFeasible P 15 27 15 3 3 p κBar εBar := by
    refine ⟨by norm_num, le_rfl, le_rfl, by simp [p, curvedSpeedCtrl], by simp [p, curvedSpeedCtrl],
      ?_, ?_, ?_, ?_⟩
    · have hx0 : P.x0 = mkState 0 0 (1 / 2) 0 := rfl
      rw [curvedSpeedCtrl_vcp1 ⟨1, by decide⟩ (by decide) (by decide), hx0, stateV_mkState]
      dsimp; norm_num
    · have hxf : P.xf = mkState 13 4 (3 / 2) 0 := rfl
      rw [curvedSpeedCtrl_vcp1 ⟨3, by decide⟩ (by decide) (by decide), hxf, stateV_mkState]
      dsimp; norm_num
    · intro j hlo hhi
      rw [curvedSpeedCtrl_vcp1 j hlo hhi]
      change 0 ≤ (15 : ℝ) * _ ∧ (15 : ℝ) * _ ≤ 2
      split_ifs <;> norm_num
    · refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
      · intro _ j hlo hhi
        rw [curvedSpeedCtrl_vcp1 j (by omega) (by omega)]
        change 0 ≤ _ ∧ _ ≤ (1 / 10 : ℝ)
        split_ifs <;> norm_num
      · intro _ j hlo hhi
        rw [curvedSpeedCtrl_vcp2 j (by omega) (by omega)]
        change -(1 / 225 : ℝ) ≤ 1 / 225 ∧ (1 / 225 : ℝ) ≤ 1 / 225
        norm_num
      · intro _
        rw [accel_soc_iff (by norm_num)]
        change (27 : ℝ) * (1 / 10 : ℝ) ^ 2 + 15 * (1 / 225 : ℝ) ≤ 1
        norm_num
  obtain ⟨_hflat, hopt, _hx0, _hxf, _hsafe1, _hsafe2, _hobj⟩ :=
    theorem1_main hD hpath hspeed
      (by have h : P.x0 = mkState 0 0 (1 / 2) 0 := rfl
          rw [h, statePsi_mkState]; simp [Real.pi_pos.le])
      (by have h : P.xf = mkState 13 4 (3 / 2) 0 := rfl
          rw [h, statePsi_mkState]; simp [Real.pi_pos.le])
  have hs'_pos : ∀ t ∈ Set.Icc (0 : ℝ) 15, 0 < speedDeriv 15 (bsplineSpeed 3 3 15 p) t := by
    intro t ht
    have hmem := BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex
      (d := 3) (N := 3) (r := 1) (by decide) le_rfl (by norm_num : (0 : ℝ) < 15) p
      (convex_Icc (1 / 30 : ℝ) (1 / 10)) (fun j hlo hhi ↦ by
        rw [← bsplineSpeedVcp_def, curvedSpeedCtrl_vcp1 j hlo hhi]
        split_ifs <;> norm_num) ht
    rw [speedDeriv_def, ← iteratedDerivWithin_one, bsplineSpeed_def]
    linarith [hmem.1]
  have hs'0 : speedDeriv 15 (bsplineSpeed 3 3 15 p) 0 = 1 / 30 := by
    rw [speedDeriv_bsplineSpeed_zero (by decide) le_rfl (by norm_num) p,
      curvedSpeedCtrl_vcp1 ⟨1, by decide⟩ (by decide) (by decide)]
    norm_num
  have hs''0 : speedDeriv2 15 (bsplineSpeed 3 3 15 p) 0 = 1 / 225 := by
    rw [speedDeriv2_def, bsplineSpeed_def,
      BSpline.iteratedDerivWithin_clampedUniformCurve_left (r := 2) (by decide) le_rfl
        (by norm_num) p,
      ← bsplineSpeedVcp_def, curvedSpeedCtrl_vcp2 ⟨2, by decide⟩ (by decide) (by decide)]
  have hs0 : bsplineSpeed 3 3 15 p 0 = 0 := by
    rw [bsplineSpeed_zero le_rfl (by norm_num) p]; rfl
  have hsteer_ne : steeringAngle P.L
      (paramFlatState 0 15 (bsplinePath 3 3 Θ) (bsplineSpeed 3 3 15 p) 0)
      (paramFlatInput 15 (bsplinePath 3 3 Θ) (bsplineSpeed 3 3 15 p) 0) ≠ 0 := by
    rw [steeringAngle_param_eq_pathSteeringAngle (by rw [hs'0]; norm_num)
      (by rw [hs0, hθ'_0]; intro h; have := congrArg (fun v : Pos ↦ v 0) h; norm_num at this)]
    rw [pathSteeringAngle_def, hs0, hθ'_0, hθ''_0]
    have harg : (1 : ℝ) * cross2D !₂[15, 0] !₂[-12, 24] / ‖(!₂[15, 0] : Pos)‖ ^ 3 ≠ 0 := by
      have hcr : cross2D !₂[15, 0] !₂[-12, 24] = 360 := by rw [cross2D_def]; norm_num
      have hnm : ‖(!₂[15, 0] : Pos)‖ = 15 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
      rw [hcr, hnm]; norm_num
    intro hzero
    exact harg ((Real.arctan_eq_zero_iff).mp hzero)
  have hacc_ne : inputVdot (paramFlatInput 15 (bsplinePath 3 3 Θ) (bsplineSpeed 3 3 15 p) 0) ≠ 0 :=
    by
    rw [paramFlatInput_def, inputVdot_mkInput, tangentialAccel_def, normalAccel_def, hs0, hs'0,
      hs''0, hθ'_0, hθ''_0]
    have hnm : ‖(!₂[15, 0] : Pos)‖ = 15 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    have hin : inner ℝ (!₂[15, 0] : Pos) !₂[-12, 24] = -180 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]; norm_num
    rw [hnm, hin]; norm_num
  exact ⟨P, Θ, p, a, b, c, d, κBar, εBar, hD, hD_ne, hpath, htime, hspeed, hopt, hs'_pos,
    hsteer_ne, hacc_ne⟩

private def quarticRestObstacleSet : Set Pos :=
  socSet (ContinuousLinearMap.id ℝ Pos) (-!₂[8, 4]) 0 12

private noncomputable def quarticRestProblem : ProblemData where
  x0 := mkState 0 0 0 0
  xf := mkState 16 8 0 0
  L := 1
  vBar := 5
  aBar := 4
  γBar := Real.pi / 4
  D := quarticRestObstacleSet
  ν := 1
  hL := zero_lt_one
  hvBar := by norm_num
  haBar := by norm_num
  hγBar_pos := by linarith [Real.pi_pos]
  hγBar_lt := by linarith [Real.pi_pos]
  hν := zero_lt_one

private def quarticTheta : Fin 5 → Pos :=
  ![!₂[0, 0], !₂[5, 0], !₂[8, 4], !₂[11, 8], !₂[16, 8]]

private noncomputable def quarticSpeedCtrl : Fin 5 → ℝ :=
  ![0, 0, 1 / 2, 1, 1]

private theorem quarticTheta_vcp1 (j : Fin 6) (hlo : 1 ≤ j.val) (hhi : j.val ≤ 4) :
    bsplinePathVcp 4 4 quarticTheta 1 j =
      if j.val = 2 ∨ j.val = 3 then !₂[12, 16] else !₂[20, 0] := by
  fin_cases j <;> dsimp
  · exact absurd hlo (by decide)
  · rw [bsplinePathVcp_def]
    refine (vcp_clampedUniform_diag_one quarticTheta (j := 1) (by decide) (by decide)).trans ?_
    ext i; fin_cases i
    · simp [quarticTheta]; norm_num
    · simp [quarticTheta]
  · rw [bsplinePathVcp_def]
    refine (vcp_clampedUniform_diag_one quarticTheta (j := 2) (by decide) (by decide)).trans ?_
    ext i; fin_cases i <;> simp [quarticTheta] <;> norm_num
  · rw [bsplinePathVcp_def]
    refine (vcp_clampedUniform_diag_one quarticTheta (j := 3) (by decide) (by decide)).trans ?_
    ext i; fin_cases i <;> simp [quarticTheta] <;> norm_num
  · rw [bsplinePathVcp_def]
    refine (vcp_clampedUniform_diag_one quarticTheta (j := 4) (by decide) (by decide)).trans ?_
    ext i; fin_cases i
    · simp [quarticTheta]; norm_num
    · simp [quarticTheta]
  · exact absurd hhi (by decide)

private theorem quarticTheta_vcp2 (j : Fin 7) (hlo : 2 ≤ j.val) (hhi : j.val ≤ 4) :
    bsplinePathVcp 4 4 quarticTheta 2 j =
      if j.val = 2 then !₂[-24, 48] else if j.val = 3 then 0 else !₂[24, -48] := by
  have hv1 : BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 1) 4 4 quarticTheta 1 ⟨1, by decide⟩ =
      !₂[20, 0] := by
    simpa [bsplinePathVcp_def] using quarticTheta_vcp1 ⟨1, by decide⟩ (by decide) (by decide)
  have hv2 : BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 1) 4 4 quarticTheta 1 ⟨2, by decide⟩ =
      !₂[12, 16] := by
    simpa [bsplinePathVcp_def] using quarticTheta_vcp1 ⟨2, by decide⟩ (by decide) (by decide)
  have hv3 : BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 1) 4 4 quarticTheta 1 ⟨3, by decide⟩ =
      !₂[12, 16] := by
    simpa [bsplinePathVcp_def] using quarticTheta_vcp1 ⟨3, by decide⟩ (by decide) (by decide)
  have hv4 : BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 1) 4 4 quarticTheta 1 ⟨4, by decide⟩ =
      !₂[20, 0] := by
    simpa [bsplinePathVcp_def] using quarticTheta_vcp1 ⟨4, by decide⟩ (by decide) (by decide)
  fin_cases j <;> dsimp
  · exact absurd hlo (by decide)
  · exact absurd hlo (by decide)
  · rw [bsplinePathVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 1) 4 4 quarticTheta 2 ⟨2, by decide⟩ =
      !₂[-24, 48]
    rw [vcp_clampedUniform_diag_two quarticTheta (j := 2) (by decide) (by decide), hv2,
      show (⟨2 - 1, by decide⟩ : Fin 6) = ⟨1, by decide⟩ from rfl, hv1]
    ext i; fin_cases i <;> norm_num
  · rw [bsplinePathVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 1) 4 4 quarticTheta 2 ⟨3, by decide⟩ = 0
    rw [vcp_clampedUniform_diag_two quarticTheta (j := 3) (by decide) (by decide), hv3,
      show (⟨3 - 1, by decide⟩ : Fin 6) = ⟨2, by decide⟩ from rfl, hv2]
    ext i; fin_cases i <;> simp
  · rw [bsplinePathVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 1) 4 4 quarticTheta 2 ⟨4, by decide⟩ =
      !₂[24, -48]
    rw [vcp_clampedUniform_diag_two quarticTheta (j := 4) (by decide) (by decide), hv4,
      show (⟨4 - 1, by decide⟩ : Fin 6) = ⟨3, by decide⟩ from rfl, hv3]
    ext i; fin_cases i <;> norm_num
  · exact absurd hhi (by decide)
  · exact absurd hhi (by decide)

private theorem quarticSpeedCtrl_vcp1 (j : Fin 6) (hlo : 1 ≤ j.val) (hhi : j.val ≤ 4) :
    bsplineSpeedVcp 4 4 10 quarticSpeedCtrl 1 j =
      if j.val = 2 ∨ j.val = 3 then 1 / 5 else 0 := by
  fin_cases j <;> dsimp
  · exact absurd hlo (by decide)
  · rw [bsplineSpeedVcp_def]
    refine (vcp_clampedUniform_diag_one quarticSpeedCtrl (j := 1) (by decide) (by decide)).trans ?_
    simp [quarticSpeedCtrl]
  · rw [bsplineSpeedVcp_def]
    refine (vcp_clampedUniform_diag_one quarticSpeedCtrl (j := 2) (by decide) (by decide)).trans ?_
    simp [quarticSpeedCtrl]; norm_num
  · rw [bsplineSpeedVcp_def]
    refine (vcp_clampedUniform_diag_one quarticSpeedCtrl (j := 3) (by decide) (by decide)).trans ?_
    simp [quarticSpeedCtrl]; norm_num
  · rw [bsplineSpeedVcp_def]
    refine (vcp_clampedUniform_diag_one quarticSpeedCtrl (j := 4) (by decide) (by decide)).trans ?_
    simp [quarticSpeedCtrl]
  · exact absurd hhi (by decide)

private theorem quarticSpeedCtrl_vcp2 (j : Fin 7) (hlo : 2 ≤ j.val) (hhi : j.val ≤ 4) :
    bsplineSpeedVcp 4 4 10 quarticSpeedCtrl 2 j =
      if j.val = 2 then 3 / 50 else if j.val = 3 then 0 else -(3 / 50) := by
  have hv1 : BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 10) 4 4 quarticSpeedCtrl 1
      ⟨1, by decide⟩ = 0 := by
    simpa [bsplineSpeedVcp_def] using quarticSpeedCtrl_vcp1 ⟨1, by decide⟩ (by decide) (by decide)
  have hv2 : BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 10) 4 4 quarticSpeedCtrl 1
      ⟨2, by decide⟩ = 1 / 5 := by
    simpa [bsplineSpeedVcp_def] using quarticSpeedCtrl_vcp1 ⟨2, by decide⟩ (by decide) (by decide)
  have hv3 : BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 10) 4 4 quarticSpeedCtrl 1
      ⟨3, by decide⟩ = 1 / 5 := by
    simpa [bsplineSpeedVcp_def] using quarticSpeedCtrl_vcp1 ⟨3, by decide⟩ (by decide) (by decide)
  have hv4 : BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 10) 4 4 quarticSpeedCtrl 1
      ⟨4, by decide⟩ = 0 := by
    simpa [bsplineSpeedVcp_def] using quarticSpeedCtrl_vcp1 ⟨4, by decide⟩ (by decide) (by decide)
  fin_cases j <;> dsimp
  · exact absurd hlo (by decide)
  · exact absurd hlo (by decide)
  · rw [bsplineSpeedVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 10) 4 4 quarticSpeedCtrl 2
      ⟨2, by decide⟩ = 3 / 50
    rw [vcp_clampedUniform_diag_two quarticSpeedCtrl (j := 2) (by decide) (by decide), hv2,
      show (⟨2 - 1, by decide⟩ : Fin 6) = ⟨1, by decide⟩ from rfl, hv1]
    norm_num
  · rw [bsplineSpeedVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 10) 4 4 quarticSpeedCtrl 2
      ⟨3, by decide⟩ = 0
    rw [vcp_clampedUniform_diag_two quarticSpeedCtrl (j := 3) (by decide) (by decide), hv3,
      show (⟨3 - 1, by decide⟩ : Fin 6) = ⟨2, by decide⟩ from rfl, hv2]
    norm_num
  · rw [bsplineSpeedVcp_def]
    change BSpline.vcp (BSpline.clampedUniformKnot 4 4 0 10) 4 4 quarticSpeedCtrl 2
      ⟨4, by decide⟩ = -(3 / 50)
    rw [vcp_clampedUniform_diag_two quarticSpeedCtrl (j := 4) (by decide) (by decide), hv4,
      show (⟨4 - 1, by decide⟩ : Fin 6) = ⟨3, by decide⟩ from rfl, hv3]
    norm_num
  · exact absurd hhi (by decide)
  · exact absurd hhi (by decide)

/-- **Joint non-vacuity witness on a quartic (`d = 4`) rest-to-rest curved trajectory**:
Models a rest-to-rest (`v_0 = v_f = 0`) quartic B-spline maneuver in a convex SOC disk,
showing zero-speed smoothness across the flat-map singularity (`\dot{s}(0) = \dot{s}(t_f) = 0`)
together with strictly positive interior velocity and non-zero initial acceleration (`6 / 5`). -/
theorem exists_quartic_restToRest_feasible_witness :
    ∃ (P : ProblemData) (Θ : Fin 5 → Pos) (p : Fin 5 → ℝ) (κBar εBar : Fin 1 → ℝ),
      Convex ℝ P.D ∧
      stateV P.x0 = 0 ∧
      stateV P.xf = 0 ∧
      IsPathSocpFeasible P 9 (unitDir 0) 4 4 Θ 20 12 54 54 ∧
      IsSpeedSocpFeasible P 20 54 10 4 4 p κBar εBar ∧
      let θ := bsplinePath 4 4 Θ
      let s := bsplineSpeed 4 4 10 p
      let x := paramFlatState 0 10 θ s
      let u := paramFlatInput 10 θ s
      IsOptFeasible P 10 x u ∧
      inputVdot (u 0) ≠ 0 := by
  let P := quarticRestProblem
  let Θ := quarticTheta
  let p := quarticSpeedCtrl
  let κBar : Fin 1 → ℝ := fun _ ↦ 1 / 5
  let εBar : Fin 1 → ℝ := fun _ ↦ 3 / 50
  have hD : Convex ℝ P.D := by
    change Convex ℝ quarticRestObstacleSet
    rw [quarticRestObstacleSet]
    exact convex_socSet _ _ _ _
  have hunit0 : unitDir 0 = !₂[1, 0] := by
    rw [unitDir_def, Real.cos_zero, Real.sin_zero]
  have hpath : IsPathSocpFeasible P 9 (unitDir 0) 4 4 Θ 20 12 54 54 := by
    refine ⟨by decide, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx0 : P.x0 = mkState 0 0 0 0 := rfl
      rw [hx0, statePos_mkState, mkPos_def]
      ext i; fin_cases i <;> simp [Θ, quarticTheta]
    · have hxf : P.xf = mkState 16 8 0 0 := rfl
      rw [hxf, statePos_mkState, mkPos_def]
      ext i; fin_cases i <;> simp [Θ, quarticTheta]
    · rw [quarticTheta_vcp1 ⟨1, by decide⟩ (by decide) (by decide)]
      change (!₂[20, 0] : Pos) = (20 : ℝ) • unitDir (statePsi (mkState 0 0 0 0))
      rw [statePsi_mkState, hunit0]; ext i; fin_cases i <;> norm_num
    · rw [quarticTheta_vcp1 ⟨4, by decide⟩ (by decide) (by decide)]
      change (!₂[20, 0] : Pos) = (20 : ℝ) • unitDir (statePsi (mkState 16 8 0 0))
      rw [statePsi_mkState, hunit0]; ext i; fin_cases i <;> norm_num
    · intro j hlo hhi
      rw [quarticTheta_vcp1 j hlo hhi]
      split_ifs
      · exact norm_le_of_sq_le_sq (by norm_num) (by rw [norm_pos_sq_witness]; norm_num)
      · exact norm_le_of_sq_le_sq (by norm_num) (by rw [norm_pos_sq_witness]; norm_num)
    · refine ⟨by norm_num, norm_unitDir 0, by norm_num, by norm_num, ?_, ?_, ?_, by norm_num⟩
      · intro j hlo hhi
        rw [quarticTheta_vcp1 j hlo hhi, hunit0, EuclideanSpace.inner_eq_star_dotProduct]
        split_ifs
        · simp [dotProduct, Fin.sum_univ_two]
        · simp [dotProduct, Fin.sum_univ_two]; norm_num
      · intro j hlo hhi
        rw [quarticTheta_vcp2 j hlo hhi]
        split_ifs
        · exact norm_le_of_sq_le_sq (by norm_num) (by rw [norm_pos_sq_witness]; norm_num)
        · rw [norm_zero]; norm_num
        · exact norm_le_of_sq_le_sq (by norm_num) (by rw [norm_pos_sq_witness]; norm_num)
      · rw [memSOC_fin2_iff]
        change 0 ≤ 4 * 54 * Real.tan (Real.pi / 4) / 1 + 1 ∧
          (2 * 9) ^ 2 + (4 * Real.tan (Real.pi / 4) / 1 * 54 - 1) ^ 2 ≤
            (4 * 54 * Real.tan (Real.pi / 4) / 1 + 1) ^ 2
        rw [Real.tan_pi_div_four]
        norm_num
    · intro j
      rw [show P.D = quarticRestObstacleSet from rfl, quarticRestObstacleSet, mem_socSet_iff,
        memSOC_iff, inner_zero_left, zero_add]
      have hid : ContinuousLinearMap.id ℝ Pos (Θ j) + (-!₂[8, 4]) = Θ j - !₂[8, 4] :=
        (sub_eq_add_neg _ _).symm
      rw [hid]
      refine norm_le_of_sq_le_sq (by norm_num) ?_
      fin_cases j <;> dsimp only
      · change ‖Θ 0 - !₂[8, 4]‖ ^ 2 ≤ 12 ^ 2
        have hsub : Θ 0 - !₂[8, 4] = !₂[-8, -4] := by
          dsimp [Θ, quarticTheta]; exact pos_sub_eq (by norm_num) (by norm_num)
        rw [hsub, norm_pos_sq_witness]; norm_num
      · change ‖Θ 1 - !₂[8, 4]‖ ^ 2 ≤ 12 ^ 2
        have hsub : Θ 1 - !₂[8, 4] = !₂[-3, -4] := by
          dsimp [Θ, quarticTheta]; exact pos_sub_eq (by norm_num) (by norm_num)
        rw [hsub, norm_pos_sq_witness]; norm_num
      · change ‖Θ 2 - !₂[8, 4]‖ ^ 2 ≤ 12 ^ 2
        have hsub : Θ 2 - !₂[8, 4] = !₂[0, 0] := by
          dsimp [Θ, quarticTheta]; exact pos_sub_eq (by norm_num) (by norm_num)
        rw [hsub, norm_pos_sq_witness]; norm_num
      · change ‖Θ 3 - !₂[8, 4]‖ ^ 2 ≤ 12 ^ 2
        have hsub : Θ 3 - !₂[8, 4] = !₂[3, 4] := by
          dsimp [Θ, quarticTheta]; exact pos_sub_eq (by norm_num) (by norm_num)
        rw [hsub, norm_pos_sq_witness]; norm_num
      · change ‖Θ 4 - !₂[8, 4]‖ ^ 2 ≤ 12 ^ 2
        have hsub : Θ 4 - !₂[8, 4] = !₂[8, 4] := by
          dsimp [Θ, quarticTheta]; exact pos_sub_eq (by norm_num) (by norm_num)
        rw [hsub, norm_pos_sq_witness]; norm_num
  have hspeed : IsSpeedSocpFeasible P 20 54 10 4 4 p κBar εBar := by
    refine ⟨by norm_num, by decide, le_rfl, by simp [p, quarticSpeedCtrl],
      by simp [p, quarticSpeedCtrl], ?_, ?_, ?_, ?_⟩
    · have hx0 : P.x0 = mkState 0 0 0 0 := rfl
      rw [quarticSpeedCtrl_vcp1 ⟨1, by decide⟩ (by decide) (by decide), hx0, stateV_mkState]
      simp
    · have hxf : P.xf = mkState 16 8 0 0 := rfl
      rw [quarticSpeedCtrl_vcp1 ⟨4, by decide⟩ (by decide) (by decide), hxf, stateV_mkState]
      simp
    · intro j hlo hhi
      rw [quarticSpeedCtrl_vcp1 j hlo hhi]
      change 0 ≤ (20 : ℝ) * _ ∧ (20 : ℝ) * _ ≤ 5
      split_ifs <;> norm_num
    · refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
      · intro _ j hlo hhi
        rw [quarticSpeedCtrl_vcp1 j (by omega) (by omega)]
        change 0 ≤ _ ∧ _ ≤ (1 / 5 : ℝ)
        split_ifs <;> norm_num
      · intro _ j hlo hhi
        rw [quarticSpeedCtrl_vcp2 j (by omega) (by omega)]
        change -(3 / 50 : ℝ) ≤ _ ∧ _ ≤ (3 / 50 : ℝ)
        split_ifs <;> norm_num
      · intro _
        rw [accel_soc_iff (by norm_num)]
        change (54 : ℝ) * (1 / 5 : ℝ) ^ 2 + 20 * (3 / 50 : ℝ) ≤ 4
        norm_num
  obtain ⟨_hflat, hopt, _hx0, _hxf, _hsafe1, _hsafe2, _hobj⟩ :=
    theorem1_main hD hpath hspeed
      (by have h : P.x0 = mkState 0 0 0 0 := rfl
          rw [h, statePsi_mkState]; simp [Real.pi_pos.le])
      (by have h : P.xf = mkState 16 8 0 0 := rfl
          rw [h, statePsi_mkState]; simp [Real.pi_pos.le])
  have hs0 : bsplineSpeed 4 4 10 p 0 = 0 := by
    rw [bsplineSpeed_zero le_rfl (by norm_num) p]; rfl
  have hs'0 : speedDeriv 10 (bsplineSpeed 4 4 10 p) 0 = 0 := by
    rw [speedDeriv_bsplineSpeed_zero (by decide) le_rfl (by norm_num) p,
      quarticSpeedCtrl_vcp1 ⟨1, by decide⟩ (by decide) (by decide)]
    simp
  have hs''0 : speedDeriv2 10 (bsplineSpeed 4 4 10 p) 0 = 3 / 50 := by
    rw [speedDeriv2_def, bsplineSpeed_def,
      BSpline.iteratedDerivWithin_clampedUniformCurve_left (r := 2) (by decide) le_rfl
        (by norm_num) p,
      ← bsplineSpeedVcp_def, quarticSpeedCtrl_vcp2 ⟨2, by decide⟩ (by decide) (by decide)]
    simp
  have hθ'0 : pathDeriv (bsplinePath 4 4 Θ) 0 = !₂[20, 0] := by
    rw [pathDeriv_bsplinePath_zero (by decide) le_rfl Θ,
      quarticTheta_vcp1 ⟨1, by decide⟩ (by decide) (by decide)]
    simp
  have hacc_ne : inputVdot (paramFlatInput 10 (bsplinePath 4 4 Θ) (bsplineSpeed 4 4 10 p) 0) ≠ 0 :=
    by
    rw [paramFlatInput_def, inputVdot_mkInput, tangentialAccel_def, normalAccel_def, hs0, hs'0,
      hs''0, hθ'0]
    have hnm : ‖(!₂[20, 0] : Pos)‖ = 20 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [hnm]; norm_num
  exact ⟨P, Θ, p, κBar, εBar, hD, rfl, rfl, hpath, hspeed, hopt, hacc_ne⟩

end Papers.arxiv_2204_08980
