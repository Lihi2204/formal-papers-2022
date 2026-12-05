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

public import Papers.arxiv_2202_00347.BoundedError
public import Papers.arxiv_2202_00347.Controller
public import Papers.arxiv_2202_00347.ControllerModel
public import Papers.arxiv_2202_00347.Estimator
public import Papers.arxiv_2202_00347.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section VI Simulation Configuration, Eq. (25) Bounds, and End-to-End Coupled Witness

Formalizes Section VI (`Simulation`, `contineous_main.tex:712–773`) and provides a full
end-to-end moving-leader coupled witness for Problem 1 in Liang Zhang, *"Finite-time enclosing
control for multiple moving targets: a continuous estimator approach"* (`arXiv:2202.00347`):

1. **Fig. 3 network topology, initial positions, and controller parameters**:
   - `benchmarkGraph` (undirected 4-cycle $F_1 \leftrightarrow F_2 \leftrightarrow F_3
     \leftrightarrow F_4 \leftrightarrow F_1$) and `benchmarkGraph_connected`.
   - `benchmarkObs` ($F_2, F_3 \to L_2$, $F_4 \to L_1$, $F_1 \to \emptyset$) and
     `benchmarkObs_leastObservation`.
   - `benchmarkFollowerInitPos` (`Tab. initialPositions`), `benchmarkFollowerInitPos_strictMono`,
     and `benchmarkFollowerInitPos_ccw`.
   - `benchmarkLeaderTraj` (explicit integral of `benchmarkLeaderVel` from
     `benchmarkLeaderInitPos`), `benchmarkLeaderTraj_isLeaderTrajectory`,
     `benchmarkLeaderTraj_init`, and `benchmarkLeaderTraj_admissible_init`.
   - `benchmarkKe`, `benchmarkP1`, `benchmarkQ1`, `benchmarkKz`, `benchmarkP2`, `benchmarkQ2`,
     `benchmarkKDelta`, `benchmarkP3`, `benchmarkQ3` (`Tab. ControllerParameters`).
2. **Eq. (25) numerical bound verification**:
   - `benchmark_eq25_paper_epsilon_interval`: verifies
     `paperOptimisticThreshold 4 (Real.sqrt 5 / 2) 6 (7 / 3 : ℝ) 0 ∈ (0.09994, 0.09995)`
     (matching `0.099949`; recording the printed $2\alpha_1$ vs. $\alpha_1$ exponent typo).
   - `benchmark_eq25_arcsin_lt_bound`: proves both the printed `arctan` bound and the repaired
     sharp `arcsin` bound are strictly below `0.0199`, together with the wrap-avoidance
     inequality $\varepsilon < 8 \sin(\pi / 5)$.
3. **Full end-to-end coupled Problem 1 witness**:
   - `problem1_full_coupled_nonvacuous_witness`: explicit non-degenerate moving-leader system
     ($n = 2$, $m = 1$, $\mathbf{v}_L \equiv [1, 0]^T$, nonzero initial estimator disagreement,
     radial error, and angular error) satisfying all hypotheses and conclusions of Theorems 3, 4,
     5 (`realErrors_finiteTime_bounded_sharp`), and `problem1_finiteTime_enclosing`
     simultaneously.

## Source correspondence

* `contineous_main.tex` (`arXiv:2202.00347`, Section VI):
  - Fig. 3 (`fig. simulationTopology`, `figures/simulationTopology.eps`): `benchmarkGraph`,
    `benchmarkObs`.
  - Table `Tab. initialPositions` (`745–755`): `benchmarkFollowerInitPos`,
    `benchmarkLeaderTraj`.
  - Table `Tab. ControllerParameters` (`757–767`): `benchmarkKe` through `benchmarkQ3`.
  - Equation (25) (`738–743`): `benchmark_eq25_paper_epsilon_interval`,
    `benchmark_eq25_arcsin_lt_bound`.
-/

public section

namespace Papers.arxiv_2202_00347

open Filter Set Topology

/-! ### 1. Fig. 3 Network Topology, Initial Positions, and Controller Parameters -/

/-- Undirected 4-cycle follower communication graph `0 ~ 1 ~ 2 ~ 3 ~ 0` from Fig. 3
(`fig. simulationTopology`). -/
def benchmarkGraph : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

theorem benchmarkGraph_def :
    benchmarkGraph =
      { Adj := fun i j : Fin 4 ↦ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun i h ↦ by omega⟩ } := by rfl

@[simp]
theorem benchmarkGraph_adj (i j : Fin 4) :
    benchmarkGraph.Adj i j ↔ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val := by
  exact Iff.rfl

instance instDecidableRelBenchmarkGraphAdj : DecidableRel benchmarkGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))

/-- Assumption 1 holds for `benchmarkGraph`. -/
theorem benchmarkGraph_connected : UndirectedConnectedTopology benchmarkGraph := by
  rw [undirectedConnectedTopology_iff]
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact ⟨.nil⟩
  · exact ⟨.cons (by simp) .nil⟩
  · exact ⟨.cons (by simp : benchmarkGraph.Adj 0 1) (.cons (by simp) .nil)⟩
  · exact ⟨.cons (by simp) .nil⟩
  · exact ⟨.cons (by simp) .nil⟩
  · exact ⟨.nil⟩
  · exact ⟨.cons (by simp) .nil⟩
  · exact ⟨.cons (by simp : benchmarkGraph.Adj 1 2) (.cons (by simp) .nil)⟩
  · exact ⟨.cons (by simp : benchmarkGraph.Adj 2 1) (.cons (by simp) .nil)⟩
  · exact ⟨.cons (by simp) .nil⟩
  · exact ⟨.nil⟩
  · exact ⟨.cons (by simp) .nil⟩
  · exact ⟨.cons (by simp) .nil⟩
  · exact ⟨.cons (by simp : benchmarkGraph.Adj 3 2) (.cons (by simp) .nil)⟩
  · exact ⟨.cons (by simp) .nil⟩
  · exact ⟨.nil⟩

/-- Bipartite leader observation relation from Fig. 3 (`fig. simulationTopology`):
followers `1` and `2` ($F_2, F_3$) observe leader `1` ($L_2$), follower `3` ($F_4$) observes
leader `0` ($L_1$), and follower `0` ($F_1$) observes no leader. -/
def benchmarkObs (i : Fin 4) (j : Fin 2) : Prop :=
  ((i = 1 ∨ i = 2) ∧ j = 1) ∨ (i = 3 ∧ j = 0)

theorem benchmarkObs_def :
    benchmarkObs = fun (i : Fin 4) (j : Fin 2) ↦
      ((i = 1 ∨ i = 2) ∧ j = 1) ∨ (i = 3 ∧ j = 0) := by rfl

@[simp]
theorem benchmarkObs_apply (i : Fin 4) (j : Fin 2) :
    benchmarkObs i j ↔ ((i = 1 ∨ i = 2) ∧ j = 1) ∨ (i = 3 ∧ j = 0) := by exact Iff.rfl

instance instDecidableRelBenchmarkObs : DecidableRel benchmarkObs :=
  fun i j ↦ inferInstanceAs (Decidable (((i = 1 ∨ i = 2) ∧ j = 1) ∨ (i = 3 ∧ j = 0)))

/-- Assumption 2 holds for `benchmarkObs`: every leader is observed by at least one follower. -/
theorem benchmarkObs_leastObservation : LeastObservation benchmarkObs := by
  intro j
  fin_cases j
  · exact ⟨3, (mem_observingFollowers benchmarkObs 3 0).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨1, (mem_observingFollowers benchmarkObs 1 1).mpr (Or.inl ⟨Or.inl rfl, rfl⟩)⟩

/-- Initial follower positions $[10, -20]^T, [18, 12]^T, [4, 12]^T, [-2, 16]^T$ from
`Tab. initialPositions` (`contineous_main.tex:753`). -/
noncomputable def benchmarkFollowerInitPos : Fin 4 → Vec2 :=
  ![mkVec2 10 (-20), mkVec2 18 12, mkVec2 4 12, mkVec2 (-2) 16]

theorem benchmarkFollowerInitPos_def :
    benchmarkFollowerInitPos = ![mkVec2 10 (-20), mkVec2 18 12, mkVec2 4 12, mkVec2 (-2) 16] := by
  rfl

@[simp]
theorem benchmarkFollowerInitPos_apply (i : Fin 4) :
    benchmarkFollowerInitPos i =
      (![mkVec2 10 (-20), mkVec2 18 12, mkVec2 4 12, mkVec2 (-2) 16] : Fin 4 → Vec2) i := by
  rfl

private lemma planarAngle_lt_zero_of_im_neg {v : Vec2} (hv : v 1 < 0) : planarAngle v < 0 := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by
    have := congrArg Complex.im h
    dsimp [z] at this
    linarith
  have him : ‖z‖ * Real.sin z.arg = v 1 := Complex.norm_mul_sin_arg z
  change z.arg < 0
  by_contra hle
  have hnonneg : 0 ≤ Real.sin z.arg :=
    Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.mp hle) (Complex.arg_le_pi z)
  linarith [mul_nonneg hnorm_pos.le hnonneg]

private lemma planarAngle_eq_arctan_of_pos {v : Vec2} (hx : 0 < v 0) (hy : 0 < v 1) :
    0 < planarAngle v ∧ planarAngle v < Real.pi / 2 ∧
      planarAngle v = Real.arctan (v 1 / v 0) := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by
    have := congrArg Complex.re h
    dsimp [z] at this
    linarith
  have hre : ‖z‖ * Real.cos z.arg = v 0 := Complex.norm_mul_cos_arg z
  have him : ‖z‖ * Real.sin z.arg = v 1 := Complex.norm_mul_sin_arg z
  have hcos_pos : 0 < Real.cos z.arg := by nlinarith
  have hsin_pos : 0 < Real.sin z.arg := by nlinarith
  have harg_pos : 0 < z.arg := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have hsin_neg := Real.sin_neg_of_neg_of_neg_pi_lt hlt (Complex.neg_pi_lt_arg z)
      linarith
    · simp [heq] at hsin_pos
  have harg_lt : z.arg < Real.pi / 2 := by
    by_contra hle
    have hnonpos : Real.cos z.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hle)
        (by linarith [Real.pi_pos, Complex.arg_le_pi z])
    linarith
  have htan : Real.tan z.arg = v 1 / v 0 := by
    rw [Real.tan_eq_sin_div_cos, ← him, ← hre]
    field_simp [hnorm_pos.ne', hcos_pos.ne']
  have harctan : z.arg = Real.arctan (v 1 / v 0) := by
    rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) harg_lt]
  exact ⟨harg_pos, harg_lt, harctan⟩

private lemma pi_div_two_lt_planarAngle_of_re_neg_im_pos {v : Vec2} (hx : v 0 < 0) (hy : 0 < v 1) :
    Real.pi / 2 < planarAngle v := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by
    have := congrArg Complex.im h
    dsimp [z] at this
    linarith
  have hre : ‖z‖ * Real.cos z.arg = v 0 := Complex.norm_mul_cos_arg z
  have him : ‖z‖ * Real.sin z.arg = v 1 := Complex.norm_mul_sin_arg z
  have hcos_neg : Real.cos z.arg < 0 := by nlinarith
  have hsin_pos : 0 < Real.sin z.arg := by nlinarith
  have harg_pos : 0 < z.arg := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have hsin_neg := Real.sin_neg_of_neg_of_neg_pi_lt hlt (Complex.neg_pi_lt_arg z)
      linarith
    · simp [heq] at hsin_pos
  change Real.pi / 2 < z.arg
  by_contra hle
  have hcos_nn : 0 ≤ Real.cos z.arg :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], not_lt.mp hle⟩
  linarith

private lemma benchmark_lap_init :
    leaderAveragePos benchmarkLeaderInitPos = mkVec2 (1 / 2) (1 / 2) := by
  rw [leaderAveragePos_def, Fin.sum_univ_two, benchmarkLeaderInitPos_apply,
    benchmarkLeaderInitPos_apply]
  ext k
  fin_cases k <;> simp

/-- Initial benchmark follower polar angles are strictly increasing in follower index
$0 < 1 < 2 < 3$. -/
theorem benchmarkFollowerInitPos_strictMono :
    StrictMono (fun i ↦ realRelAngle benchmarkFollowerInitPos benchmarkLeaderInitPos i) := by
  let θ := fun i ↦ realRelAngle benchmarkFollowerInitPos benchmarkLeaderInitPos i
  have hrel0 :
      relPos benchmarkFollowerInitPos benchmarkLeaderInitPos 0 = mkVec2 (19 / 2) (-41 / 2) := by
    ext k; fin_cases k <;> simp [relPos_def, benchmark_lap_init] <;> norm_num
  have hrel1 :
      relPos benchmarkFollowerInitPos benchmarkLeaderInitPos 1 = mkVec2 (35 / 2) (23 / 2) := by
    ext k; fin_cases k <;> simp [relPos_def, benchmark_lap_init] <;> norm_num
  have hrel2 :
      relPos benchmarkFollowerInitPos benchmarkLeaderInitPos 2 = mkVec2 (7 / 2) (23 / 2) := by
    ext k; fin_cases k <;> simp [relPos_def, benchmark_lap_init] <;> norm_num
  have hrel3 :
      relPos benchmarkFollowerInitPos benchmarkLeaderInitPos 3 = mkVec2 (-5 / 2) (31 / 2) := by
    ext k; fin_cases k <;> simp [relPos_def, benchmark_lap_init] <;> norm_num
  have h0_lt : θ 0 < 0 := by
    dsimp [θ]; rw [realRelAngle_apply, hrel0]
    exact planarAngle_lt_zero_of_im_neg (by norm_num)
  obtain ⟨h1_pos, h1_lt_pi2, h1_eq⟩ :=
    planarAngle_eq_arctan_of_pos (v := mkVec2 (35 / 2) (23 / 2)) (by norm_num) (by norm_num)
  obtain ⟨h2_pos, h2_lt_pi2, h2_eq⟩ :=
    planarAngle_eq_arctan_of_pos (v := mkVec2 (7 / 2) (23 / 2)) (by norm_num) (by norm_num)
  have h1_val : θ 1 = Real.arctan (23 / 35) := by
    dsimp [θ]; rw [realRelAngle_apply, hrel1, h1_eq]; norm_num
  have h2_val : θ 2 = Real.arctan (23 / 7) := by
    dsimp [θ]; rw [realRelAngle_apply, hrel2, h2_eq]; norm_num
  have h1_lt_2 : θ 1 < θ 2 := by
    rw [h1_val, h2_val]
    exact Real.arctan_strictMono (by norm_num)
  have h2_lt_pi2 : θ 2 < Real.pi / 2 := by
    dsimp [θ]; rw [realRelAngle_apply, hrel2]; exact h2_lt_pi2
  have h1_gt0 : 0 < θ 1 := by
    dsimp [θ]; rw [realRelAngle_apply, hrel1]; exact h1_pos
  have h3_gt : Real.pi / 2 < θ 3 := by
    dsimp [θ]; rw [realRelAngle_apply, hrel3]
    exact pi_div_two_lt_planarAngle_of_re_neg_im_pos (by norm_num) (by norm_num)
  have hθ01 : θ 0 < θ 1 := h0_lt.trans h1_gt0
  have hθ12 : θ 1 < θ 2 := h1_lt_2
  have hθ23 : θ 2 < θ 3 := h2_lt_pi2.trans h3_gt
  intro i j hij
  change θ i < θ j
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact hθ01
    | exact hθ01.trans hθ12
    | exact hθ01.trans (hθ12.trans hθ23)
    | exact hθ12
    | exact hθ12.trans hθ23
    | exact hθ23

/-- Initial benchmark follower positions satisfy strict cyclic CCW angular order. -/
theorem benchmarkFollowerInitPos_ccw :
    IsStrictCyclicCCWOrder
      (fun i ↦ realRelAngle benchmarkFollowerInitPos benchmarkLeaderInitPos i) :=
  isStrictCyclicCCWOrder_of_strictMono_Ioc (by norm_num) benchmarkFollowerInitPos_strictMono
    fun i ↦ by rw [realRelAngle_apply]; exact ⟨neg_pi_lt_planarAngle _, planarAngle_le_pi _⟩

/-- Explicit leader trajectories $\mathbf{p}_1^t(t) = [t, 0]^T$ and
$\mathbf{p}_2^t(t) = [1 + t,\, 1 + 5\cos(\pi/4) - 5\cos(t/10 + \pi/4)]^T$ integrating
`benchmarkLeaderVel` from `benchmarkLeaderInitPos`. -/
noncomputable def benchmarkLeaderTraj (t : ℝ) : Fin 2 → Vec2 :=
  ![mkVec2 t 0,
    mkVec2 (1 + t) (1 + 5 * Real.cos (Real.pi / 4) - 5 * Real.cos (t / 10 + Real.pi / 4))]

theorem benchmarkLeaderTraj_def :
    benchmarkLeaderTraj = fun t : ℝ ↦ ![mkVec2 t 0,
      mkVec2 (1 + t) (1 + 5 * Real.cos (Real.pi / 4) - 5 * Real.cos (t / 10 + Real.pi / 4))] := by
  rfl

@[simp]
theorem benchmarkLeaderTraj_apply (t : ℝ) (j : Fin 2) :
    benchmarkLeaderTraj t j = (![mkVec2 t 0,
      mkVec2 (1 + t) (1 + 5 * Real.cos (Real.pi / 4) - 5 * Real.cos (t / 10 + Real.pi / 4))] :
      Fin 2 → Vec2) j := by
  rfl

/-- `benchmarkLeaderTraj` satisfies the leader velocity ODE `benchmarkLeaderVel`. -/
theorem benchmarkLeaderTraj_isLeaderTrajectory :
    IsLeaderTrajectory 2 benchmarkLeaderTraj benchmarkLeaderVel := by
  intro i t _
  let e₀ : Vec2 := mkVec2 1 0
  let e₁ : Vec2 := mkVec2 0 1
  fin_cases i
  · have hfun : (fun s ↦ benchmarkLeaderTraj s 0) = fun s ↦ s • e₀ := by
      funext s; ext k; fin_cases k <;> simp [e₀]
    change HasDerivAt (fun s ↦ benchmarkLeaderTraj s 0) (benchmarkLeaderVel t 0) t
    rw [hfun]
    refine ((hasDerivAt_id t).smul_const e₀).congr_deriv ?_
    ext k; fin_cases k <;> simp [e₀, benchmarkLeaderVel_apply]
  · have hfun : (fun s ↦ benchmarkLeaderTraj s 1) = fun s ↦
        (1 + s) • e₀ +
          (1 + 5 * Real.cos (Real.pi / 4) - 5 * Real.cos (s / 10 + Real.pi / 4)) • e₁ := by
      funext s; ext k; fin_cases k <;> simp [e₀, e₁]
    change HasDerivAt (fun s ↦ benchmarkLeaderTraj s 1) (benchmarkLeaderVel t 1) t
    rw [hfun]
    have hx : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have harg : HasDerivAt (fun s : ℝ ↦ s / 10 + Real.pi / 4) (1 / 10) t := by
      simpa using ((hasDerivAt_id t).div_const 10).add_const (Real.pi / 4)
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 10 + Real.pi / 4))
        (-Real.sin (t / 10 + Real.pi / 4) * (1 / 10)) t :=
      (Real.hasDerivAt_cos _).comp t harg
    have hy : HasDerivAt
        (fun s : ℝ ↦ 1 + 5 * Real.cos (Real.pi / 4) - 5 * Real.cos (s / 10 + Real.pi / 4))
        ((1 / 2 : ℝ) * Real.sin (t / 10 + Real.pi / 4)) t := by
      have hc := (hasDerivAt_const t (1 + 5 * Real.cos (Real.pi / 4))).sub (hcos.const_mul 5)
      exact hc.congr_deriv (by ring)
    refine (((hx.smul_const e₀).fun_add (hy.smul_const e₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ext k; rfl)).congr_deriv ?_
    ext k; fin_cases k <;> simp [e₀, e₁, benchmarkLeaderVel_apply]

/-- At $t = 0$, `benchmarkLeaderTraj 0` equals `benchmarkLeaderInitPos`. -/
theorem benchmarkLeaderTraj_init : benchmarkLeaderTraj 0 = benchmarkLeaderInitPos := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [benchmarkLeaderInitPos_apply]

/-- The initial state `benchmarkLeaderTraj 0` admits `benchmarkPattern`. -/
theorem benchmarkLeaderTraj_admissible_init :
    IsAdmissiblePattern benchmarkPattern (benchmarkLeaderTraj 0) := by
  rw [benchmarkLeaderTraj_init]
  exact benchmark_jointly_admissible.1

/-- Estimator gain $k_e = 6$ from `Tab. ControllerParameters` (`contineous_main.tex:764`). -/
def benchmarkKe : ℝ := 6

@[simp]
theorem benchmarkKe_eq : benchmarkKe = 6 := by rfl

theorem benchmarkKe_pos : 0 < benchmarkKe := by simp

/-- Numerator $p_1 = 7$ of $\alpha_1 = 7/3$ from `Tab. ControllerParameters`. -/
def benchmarkP1 : ℕ := 7

@[simp]
theorem benchmarkP1_eq : benchmarkP1 = 7 := by rfl

theorem benchmarkP1_odd : Odd benchmarkP1 := ⟨3, by rfl⟩

/-- Denominator $q_1 = 3$ of $\alpha_1 = 7/3$ from `Tab. ControllerParameters`. -/
def benchmarkQ1 : ℕ := 3

@[simp]
theorem benchmarkQ1_eq : benchmarkQ1 = 3 := by rfl

theorem benchmarkQ1_odd : Odd benchmarkQ1 := ⟨1, by rfl⟩

theorem benchmarkQ1_pos : 0 < benchmarkQ1 := by simp

theorem benchmarkQ1_lt_p1 : benchmarkQ1 < benchmarkP1 := by simp

/-- Radial control gain $k_z = 2$ from `Tab. ControllerParameters`. -/
def benchmarkKz : ℝ := 2

@[simp]
theorem benchmarkKz_eq : benchmarkKz = 2 := by rfl

theorem benchmarkKz_pos : 0 < benchmarkKz := by simp

/-- Numerator $p_2 = 3$ of $\alpha_2 = 3$ from `Tab. ControllerParameters`. -/
def benchmarkP2 : ℕ := 3

@[simp]
theorem benchmarkP2_eq : benchmarkP2 = 3 := by rfl

theorem benchmarkP2_odd : Odd benchmarkP2 := ⟨1, by rfl⟩

/-- Denominator $q_2 = 1$ of $\alpha_2 = 3$ from `Tab. ControllerParameters`. -/
def benchmarkQ2 : ℕ := 1

@[simp]
theorem benchmarkQ2_eq : benchmarkQ2 = 1 := by rfl

theorem benchmarkQ2_odd : Odd benchmarkQ2 := ⟨0, by rfl⟩

theorem benchmarkQ2_pos : 0 < benchmarkQ2 := by simp

theorem benchmarkQ2_lt_p2 : benchmarkQ2 < benchmarkP2 := by simp

/-- Angular control gain $k_\delta = 2$ from `Tab. ControllerParameters`. -/
def benchmarkKDelta : ℝ := 2

@[simp]
theorem benchmarkKDelta_eq : benchmarkKDelta = 2 := by rfl

theorem benchmarkKDelta_pos : 0 < benchmarkKDelta := by simp

/-- Numerator $p_3 = 3$ of $\alpha_3 = 3$ from `Tab. ControllerParameters`. -/
def benchmarkP3 : ℕ := 3

@[simp]
theorem benchmarkP3_eq : benchmarkP3 = 3 := by rfl

theorem benchmarkP3_odd : Odd benchmarkP3 := ⟨1, by rfl⟩

/-- Denominator $q_3 = 1$ of $\alpha_3 = 3$ from `Tab. ControllerParameters`. -/
def benchmarkQ3 : ℕ := 1

@[simp]
theorem benchmarkQ3_eq : benchmarkQ3 = 1 := by rfl

theorem benchmarkQ3_odd : Odd benchmarkQ3 := ⟨0, by rfl⟩

theorem benchmarkQ3_pos : 0 < benchmarkQ3 := by simp

theorem benchmarkQ3_lt_p3 : benchmarkQ3 < benchmarkP3 := by simp

/-! ### 2. Eq. (25) Numerical Bound Verification -/

/-- **Eq. (25) numerical bound (`contineous_main.tex:740`)**: verifies
`paperOptimisticThreshold 4 (Real.sqrt 5 / 2) 6 (7 / 3 : ℝ) 0 ∈ (0.09994, 0.09995)`
(matching `0.099949`).

*Note on eq. (25) print typo*: eq. (25) (`contineous_main.tex:740`) prints the exponent as
$2\alpha_1$, whereas the printed value $0.099949$ equals $(\sqrt{5}/6)^{\alpha_1}$ with
$\alpha_1 = 7/3$ (consistent with $\epsilon = \sqrt{V_1} \le (\cdots)^{\alpha_1}$). -/
theorem benchmark_eq25_paper_epsilon_interval :
    paperOptimisticThreshold 4 (Real.sqrt 5 / 2) 6 (7 / 3 : ℝ) 0 ∈
      Set.Ioo (9994 / 100000 : ℝ) (9995 / 100000 : ℝ) := by
  let x : ℝ := paperOptimisticThreshold 4 (Real.sqrt 5 / 2) 6 (7 / 3 : ℝ) 0
  have hx_eq : x = (Real.sqrt 5 / 6) ^ (7 / 3 : ℝ) := by
    dsimp [x]; rw [paperOptimisticThreshold_apply]; ring_nf
  have hx_pos : 0 < x := by
    rw [hx_eq]
    exact Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) _
  have hx_pow6 : x ^ 6 = (5 : ℝ) ^ 7 / (6 : ℝ) ^ 14 := by
    rw [hx_eq]
    have hnn : 0 ≤ Real.sqrt 5 / 6 := by positivity
    rw [← Real.rpow_natCast ((Real.sqrt 5 / 6) ^ (7 / 3 : ℝ)) 6, ← Real.rpow_mul hnn,
      show (7 / 3 : ℝ) * (6 : ℕ) = (14 : ℕ) by norm_num, Real.rpow_natCast, div_pow,
      show (Real.sqrt 5) ^ 14 = ((Real.sqrt 5) ^ 2) ^ 7 by ring, Real.sq_sqrt (by norm_num)]
  have hlo6 : (9994 / 100000 : ℝ) ^ 6 < x ^ 6 := by rw [hx_pow6]; norm_num
  have hhi6 : x ^ 6 < (9995 / 100000 : ℝ) ^ 6 := by rw [hx_pow6]; norm_num
  exact ⟨lt_of_pow_lt_pow_left₀ 6 hx_pos.le hlo6, lt_of_pow_lt_pow_left₀ 6 (by norm_num) hhi6⟩

/-- **Eq. (25) angular error and wrap-avoidance bounds (`contineous_main.tex:741`)**: for any
`ε ∈ [0, 0.09995]`, both the printed `arctan` formula and the repaired sharp `arcsin` bound are
strictly below `0.0199`, and `ε` satisfies the wrap-avoidance condition for $\min_i a_i = 2\pi / 5$
and $\rho_d = 8$. -/
theorem benchmark_eq25_arcsin_lt_bound {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (9995 / 100000 : ℝ)) :
    2 * Real.arctan (ε / 8) / (2 * Real.pi / 5) < 199 / 10000 ∧
      2 * Real.arcsin (ε / 8) / (2 * Real.pi / 5) < 199 / 10000 ∧
      ε < 8 * Real.sin ((2 * Real.pi / 5) / 2) := by
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  let y : ℝ := (199 / 10000 : ℝ) * (Real.pi / 5)
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_lo : (12503 / 1000000 : ℝ) < y := by dsimp [y]; linarith
  have hy_hi : y < 1 / 50 := by dsimp [y]; linarith
  have hsin_gt : (9995 / 100000 : ℝ) / 8 < Real.sin y := by
    have hcube := Real.sin_gt_sub_cube hy_pos
    have hy3 : y ^ 3 < (1 / 50 : ℝ) ^ 3 := pow_lt_pow_left₀ hy_hi hy_pos.le (by norm_num)
    linarith
  have hε_div_lt : ε / 8 < Real.sin y := lt_of_le_of_lt (by linarith [hε.2]) hsin_gt
  have harcsin_lt : Real.arcsin (ε / 8) < y := by
    have hlt := Real.arcsin_lt_arcsin (by linarith [hε.1]) hε_div_lt (Real.sin_le_one y)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hlt
  have harctan_lt : Real.arctan (ε / 8) < y :=
    (Real.arctan_le_self (by linarith [hε.1])).trans_lt (by linarith [hε.2, hy_lo])
  have hwrap : ε < 8 * Real.sin ((2 * Real.pi / 5) / 2) := by
    have hsin_pi5 : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 5) := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [show (2 * Real.pi / 5) / 2 = Real.pi / 5 by ring]
    linarith [hε.2]
  have hdiv_pi : 0 < 2 * Real.pi / 5 := by linarith
  refine ⟨?_, ?_, hwrap⟩
  · rw [div_lt_iff₀ hdiv_pi]
    have : (199 / 10000 : ℝ) * (2 * Real.pi / 5) = 2 * y := by dsimp [y]; ring
    linarith
  · rw [div_lt_iff₀ hdiv_pi]
    have : (199 / 10000 : ℝ) * (2 * Real.pi / 5) = 2 * y := by dsimp [y]; ring
    linarith

/-! ### 3. Full End-to-End Coupled Problem 1 Witness -/

private lemma hasDerivAt_max_one_sub_rpow_three_halves_signedPow (a t : ℝ) :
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
      ← Real.rpow_mul hat.le]
    norm_num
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

private lemma polar_vec2_geom_local {ρ ψ : ℝ} (hρ : 0 < ρ) :
    let v : Vec2 := ρ • mkVec2 (Real.cos ψ) (Real.sin ψ)
    v ≠ 0 ∧ ‖v‖ = ρ ∧
      unitRadial v = mkVec2 (Real.cos ψ) (Real.sin ψ) ∧
      unitTangential v = mkVec2 (-Real.sin ψ) (Real.cos ψ) := by
  intro v
  have hnorm1 : ‖mkVec2 (Real.cos ψ) (Real.sin ψ)‖ = 1 := by
    rw [norm_vec2_eq_sqrt, mkVec2_apply_zero, mkVec2_apply_one, Real.cos_sq_add_sin_sq,
      Real.sqrt_one]
  have hnorm : ‖v‖ = ρ := by
    dsimp [v]; rw [norm_smul, Real.norm_of_nonneg hρ.le, hnorm1, mul_one]
  have hne : v ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hρ)
  have hur : unitRadial v = mkVec2 (Real.cos ψ) (Real.sin ψ) := by
    rw [unitRadial_apply, hnorm]; dsimp [v]
    rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have hut : unitTangential v = mkVec2 (-Real.sin ψ) (Real.cos ψ) := by
    rw [unitTangential_apply, hnorm]; ext k
    fin_cases k <;> simp [v, PiLp.smul_apply, smul_eq_mul, mkVec2_apply_zero, mkVec2_apply_one,
      inv_mul_cancel_left₀ hρ.ne']
  exact ⟨hne, hnorm, hur, hut⟩

private lemma hasDerivAt_polar_vec2_local {ρ θ : ℝ → ℝ} {ρ' θ' t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hθ : HasDerivAt θ θ' t) (hρ_pos : 0 < ρ t) :
    let p : ℝ → Vec2 := fun s ↦ ρ s • mkVec2 (Real.cos (θ s)) (Real.sin (θ s))
    HasDerivAt p (ρ' • unitRadial (p t) + (ρ t * θ') • unitTangential (p t)) t := by
  intro p
  obtain ⟨_, _, hur, hut⟩ := polar_vec2_geom_local (ψ := θ t) hρ_pos
  let e₀ : Vec2 := mkVec2 1 0
  let e₁ : Vec2 := mkVec2 0 1
  have hp_eq : p = fun s ↦ (ρ s * Real.cos (θ s)) • e₀ + (ρ s * Real.sin (θ s)) • e₁ := by
    funext s; ext k; fin_cases k <;> simp [p, e₀, e₁]
  have hsum :=
    ((hρ.fun_mul hθ.cos).smul_const e₀).fun_add ((hρ.fun_mul hθ.sin).smul_const e₁)
  rw [← hp_eq] at hsum
  refine hsum.congr_deriv ?_
  ext k; rw [hur, hut]; fin_cases k <;> simp [e₀, e₁] <;> ring

/-- **Full end-to-end coupled Problem 1 witness**: explicit moving-leader system (`n = 2`,
`m = 1`, `v_L ≡ [1, 0]ᵀ`, `G = ⊤`, `k_e = 48`, `(p₁, q₁) = (3, 1)`, `P = ⟨1, 8, ![π, π]⟩`)
with nonzero initial estimator disagreement (`r 0 0 ≠ r 0 1`), nonzero initial radial error
(`estRadiusErr ≠ 0`), and nonzero initial angular error (`estAngleErr ≠ 0`), satisfying every
hypothesis and conclusion of Theorems 3, 4, 5 (`realErrors_finiteTime_bounded_sharp`), and
`problem1_finiteTime_enclosing` simultaneously. -/
theorem problem1_full_coupled_nonvacuous_witness :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj)
      (obs : Fin 2 → Fin 1 → Prop) (_ : DecidableRel obs)
      (P : SpacingPattern 2) (pL vL : ℝ → Fin 1 → Vec2) (Φ r pF : ℝ → Fin 2 → Vec2)
      (β η k_e k_z k_δ : ℝ) (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ),
      UndirectedConnectedTopology G ∧ LeastObservation obs ∧
        BoundedLeaderVelocity 1 vL β ∧ IsLeaderTrajectory 1 pL vL ∧
        (∀ i : Fin 1, ∀ t : ℝ, vL t i ≠ 0) ∧
        (∀ t ≥ 0, IsAdmissiblePattern P (pL t)) ∧
        0 < η ∧ 0 < k_e ∧ Odd p₁ ∧ Odd q₁ ∧ 0 < q₁ ∧ q₁ < p₁ ∧
        0 < k_z ∧ Odd p₂ ∧ Odd q₂ ∧ 0 < q₂ ∧ q₂ < p₂ ∧
        0 < k_δ ∧ Odd p₃ ∧ Odd q₃ ∧ 0 < q₃ ∧ q₃ < p₃ ∧
        IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r ∧
        ∑ i : Fin 2, Φ 0 i = 0 ∧
        IsFollowerTrajectory 2 pF
          (fun t ↦ enclosingCtrl P k_z ((p₂ : ℝ) / q₂) k_δ ((p₃ : ℝ) / q₃) (pF t) (r t)
            (estimatorStateDeriv G obs vL k_e ((p₁ : ℝ) / q₁) r t)) ∧
        (∀ i : Fin 2, ∀ t ≥ 0, estRelPos (pF t) (r t) i ≠ 0) ∧
        IsEnclosingClosedLoop P k_z ((p₂ : ℝ) / q₂) k_δ ((p₃ : ℝ) / q₃) pF r
          (estimatorStateDeriv G obs vL k_e ((p₁ : ℝ) / q₁) r) ∧
        r 0 0 ≠ r 0 1 ∧
        (∃ ρ₀ > 0, ∀ i : Fin 2, estRadius (pF 0) (r 0) i = ρ₀) ∧
        IsStrictCyclicCCWOrder (estRelAngle (pF 0) (r 0)) ∧
        estRadiusErr P (pF 0) (r 0) ≠ 0 ∧
        estAngleErr P (pF 0) (r 0) ≠ 0 ∧
        (∀ i : Fin 2, estimatorAccuracyBound 2 β k_e ((p₁ : ℝ) / q₁) η < P.desiredRadius *
          Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2)) ∧
        let α₁ : ℝ := (p₁ : ℝ) / q₁
        let α₂ : ℝ := (p₂ : ℝ) / q₂
        let T₁ : ℝ := 2 * Real.sqrt (max (estimatorLyapunov (r 0) -
          estimatorSublevelBound 2 β k_e α₁ η) 0) / η
        let ε : ℝ := estimatorAccuracyBound 2 β k_e α₁ η
        let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) *
          (estRadiusLyapunov P (pF 0) (r 0)) ^ ((α₂ - 1) / (2 * α₂))
        0 ≤ T₁ ∧ 0 ≤ T₂ ∧ 0 < ε ∧
          (∀ t ≥ 0, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) ∧
          ∃ T₃ ≥ T₂, ∀ t ≥ max T₁ T₃, ∀ i : Fin 2,
            ‖r t i - leaderAveragePos (pL t)‖ ≤ ε ∧
            estRadiusErr P (pF t) (r t) i = 0 ∧
            estAngleErr P (pF t) (r t) i = 0 ∧
            |realRadiusErr P (pF t) (pL t) i| ≤ ε ∧
            |realAngleErr P (pF t) (pL t) i| ≤
              2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i := by
  let G : SimpleGraph (Fin 2) := ⊤
  let obs : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
  let e₀ : Vec2 := mkVec2 1 0
  let pL : ℝ → Fin 1 → Vec2 := fun t _ ↦ t • e₀
  let vL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ e₀
  let P : SpacingPattern 2 := ⟨1, 8, ![Real.pi, Real.pi]⟩
  let xfn : ℝ → ℝ := fun s ↦ 256 * max (1 - s) 0 ^ (3 / 2 : ℝ)
  let Φ : ℝ → Fin 2 → Vec2 := fun s i ↦ (if i = 0 then xfn s else -xfn s) • e₀
  let r : ℝ → Fin 2 → Vec2 := fun s i ↦ Φ s i + s • e₀
  let k_δ : ℝ := 3 * Real.pi / 4
  let ρ : ℝ → ℝ := fun s ↦ 8 + max (1 - s) 0 ^ (3 / 2 : ℝ)
  let τ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, (ρ u)⁻¹
  let δ₀ : ℝ → ℝ := fun s ↦ max ((1 / 4 : ℝ) - τ s) 0 ^ (3 / 2 : ℝ)
  let θ₀ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, (k_δ * ODE.signedPow (1 / 3) (δ₀ u) + 1) / ρ u
  let θ : Fin 2 → ℝ → ℝ := ![θ₀, fun s ↦ θ₀ s + Real.pi * (1 + δ₀ s)]
  let pF : ℝ → Fin 2 → Vec2 := fun s i ↦ r s i + ρ s • mkVec2 (Real.cos (θ i s)) (Real.sin (θ i s))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hG : UndirectedConnectedTopology G := by
    rw [undirectedConnectedTopology_iff]
    exact ⟨fun u v ↦ if h : u = v then ⟨h ▸ .nil⟩ else ⟨.cons h .nil⟩⟩
  have hobs : LeastObservation obs := fun _ ↦ ⟨0, (mem_observingFollowers obs 0 _).mpr trivial⟩
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : Vec2 ↦ v 0) h; simp [e₀] at h0
  have he₀_norm : ‖e₀‖ = 1 := by rw [norm_vec2_eq_sqrt]; simp [e₀]
  have hv : BoundedLeaderVelocity 1 vL 1 := ⟨zero_lt_one, fun _ _ _ ↦ by simp [vL, he₀_norm]⟩
  have hp : IsLeaderTrajectory 1 pL vL :=
    fun _ t _ ↦ by simpa [pL, vL] using (hasDerivAt_id t).smul_const e₀
  have hv_ne : ∀ i : Fin 1, ∀ t : ℝ, vL t i ≠ 0 := fun _ _ ↦ he₀_ne
  have hP : ∀ t ≥ 0, IsAdmissiblePattern P (pL t) := fun _ _ ↦
    ⟨zero_lt_one, by norm_num [P], fun i ↦ by fin_cases i <;> exact Real.pi_pos,
      by simp [P, Fin.sum_univ_two]; ring, fun _ ↦ by simp [P, pL, leaderAveragePos_def]⟩
  have hpart : ∀ (i : Fin 2) (t : ℝ), observedTargetPart obs (pL t) i = t • e₀ := fun i t ↦ by
    have hL : observedLeaders obs i = Finset.univ :=
      Finset.eq_univ_of_forall fun j ↦ (mem_observedLeaders obs i j).mpr trivial
    have hF : observingFollowers obs 0 = Finset.univ :=
      Finset.eq_univ_of_forall fun a ↦ (mem_observingFollowers obs a 0).mpr trivial
    rw [observedTargetPart_apply, hL, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hF, Finset.card_univ, Fintype.card_fin]
    dsimp only [pL]; rw [smul_smul]; norm_num
  have hpart_vel : ∀ (i : Fin 2) (t : ℝ), observedTargetPart obs (vL t) i = e₀ := fun i t ↦ by
    have hL : observedLeaders obs i = Finset.univ :=
      Finset.eq_univ_of_forall fun j ↦ (mem_observedLeaders obs i j).mpr trivial
    have hF : observingFollowers obs 0 = Finset.univ :=
      Finset.eq_univ_of_forall fun a ↦ (mem_observingFollowers obs a 0).mpr trivial
    rw [observedTargetPart_apply, hL, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hF, Finset.card_univ, Fintype.card_fin]
    dsimp only [vL]; rw [smul_smul]; norm_num
  have hΦ_deriv : ∀ i : Fin 2, ∀ t : ℝ,
      HasDerivAt (fun s ↦ Φ s i) (estimatorPhiRhs G 48 ((3 : ℕ) / (1 : ℕ)) (r t) i) t := by
    intro i t
    have hder := (hasDerivAt_max_one_sub_rpow_three_halves_signedPow 1 t).const_mul (256 : ℝ)
    have hvec_sp : ∀ c : ℝ, vecSignedPow (1 / ((3 : ℕ) / (1 : ℕ))) (c • e₀) =
        ODE.signedPow (1 / 3 : ℝ) c • e₀ := fun c ↦ by ext k; fin_cases k <;> simp [e₀]
    have hx_nn : 0 ≤ max (1 - t) 0 ^ (3 / 2 : ℝ) := Real.rpow_nonneg (le_max_right _ 0) _
    have h512 : (512 : ℝ) ^ (1 / 3 : ℝ) = 8 := by
      rw [show (512 : ℝ) = (8 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (8 : ℝ) 3,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsp_512 : ODE.signedPow (1 / 3 : ℝ) (2 * xfn t) =
        8 * ODE.signedPow (1 / 3 : ℝ) (max (1 - t) 0 ^ (3 / 2 : ℝ)) := by
      rw [show 2 * xfn t = 512 * max (1 - t) 0 ^ (3 / 2 : ℝ) by dsimp [xfn]; ring,
        ODE.signedPow_of_nonneg (by norm_num) (mul_nonneg (by norm_num) hx_nn),
        Real.mul_rpow (by norm_num) hx_nn, h512,
        ODE.signedPow_of_nonneg (by norm_num) hx_nn]
    fin_cases i
    · change HasDerivAt (fun s ↦ Φ s 0) (estimatorPhiRhs G 48 ((3 : ℕ) / (1 : ℕ)) (r t) 0) t
      rw [show (fun s ↦ Φ s 0) = fun s ↦ xfn s • e₀ from funext fun s ↦ by simp [Φ],
        estimatorPhiRhs_apply, Fin.sum_univ_two, adjWeight_of_not_adj (by decide : ¬ G.Adj 0 0),
        zero_smul, zero_add, adjWeight_of_adj (by decide : G.Adj 0 1), one_smul,
        show r t 1 - r t 0 = (-(2 * xfn t)) • e₀ by
          simp only [r, Φ, Fin.isValue, one_ne_zero, ↓reduceIte]; module,
        hvec_sp, ODE.signedPow_neg, hsp_512, smul_smul]
      exact (hder.smul_const e₀).congr_deriv (congrArg (· • e₀) (by ring))
    · change HasDerivAt (fun s ↦ Φ s 1) (estimatorPhiRhs G 48 ((3 : ℕ) / (1 : ℕ)) (r t) 1) t
      rw [show (fun s ↦ Φ s 1) = fun s ↦ (-xfn s) • e₀ from funext fun s ↦ by simp [Φ],
        estimatorPhiRhs_apply, Fin.sum_univ_two, adjWeight_of_not_adj (by decide : ¬ G.Adj 1 1),
        zero_smul, add_zero, adjWeight_of_adj (by decide : G.Adj 1 0), one_smul,
        show r t 0 - r t 1 = (2 * xfn t) • e₀ by
          simp only [r, Φ, Fin.isValue, one_ne_zero, ↓reduceIte]; module,
        hvec_sp, hsp_512, smul_smul]
      exact (hder.neg.smul_const e₀).congr_deriv (congrArg (· • e₀) (by ring))
  have htraj : IsContinuousEstimatorTraj G obs pL 48 ((3 : ℕ) / (1 : ℕ)) Φ r :=
    isContinuousEstimatorTraj_iff.mpr ⟨fun i t _ ↦ by simp only [r, hpart i t],
      fun i t _ ↦ hΦ_deriv i t⟩
  have hr_deriv_all : ∀ i : Fin 2, ∀ t : ℝ,
      HasDerivAt (fun s ↦ r s i) (estimatorStateDeriv G obs vL 48 ((3 : ℕ) / (1 : ℕ)) r t i) t :=
    fun i t ↦ by
      have hid : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
        simpa using (hasDerivAt_id t).smul_const e₀
      have hsum := ((hΦ_deriv i t).fun_add hid).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ rfl)
      refine hsum.congr_deriv ?_
      rw [estimatorStateDeriv_apply, hpart_vel i t]
  have hΦ0 : ∑ i : Fin 2, Φ 0 i = 0 := by simp [Φ, Fin.sum_univ_two]
  have hr_ne : r 0 0 ≠ r 0 1 := fun heq ↦ by
    have h0 := congrArg (fun v : Vec2 ↦ v 0) heq
    simp [r, Φ, xfn, e₀] at h0
    norm_num at h0
  have hρ_pos : ∀ s : ℝ, 0 < ρ s := fun s ↦ by
    dsimp [ρ]; linarith [Real.rpow_nonneg (le_max_right (1 - s) (0 : ℝ)) (3 / 2 : ℝ)]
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
    (hasDerivAt_max_one_sub_rpow_three_halves_signedPow (1 / 4) (τ t)).comp t (hτ_deriv t)
  have hδ₀_nonneg : ∀ t : ℝ, 0 ≤ δ₀ t := fun t ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hquarter_pow : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (1 / 2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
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
  have hrel : ∀ t i, estRelPos (pF t) (r t) i =
      ρ t • mkVec2 (Real.cos (θ i t)) (Real.sin (θ i t)) := fun t i ↦ by
    simp [estRelPos_apply, pF]
  have hne : ∀ i : Fin 2, ∀ t ≥ 0, estRelPos (pF t) (r t) i ≠ 0 := fun i t _ ↦ by
    rw [hrel t i]; exact (polar_vec2_geom_local (ψ := θ i t) (hρ_pos t)).1
  have hrad : ∀ t i, estRadius (pF t) (r t) i = ρ t := fun t i ↦ by
    rw [estRadius_apply, hrel t i]; exact (polar_vec2_geom_local (ψ := θ i t) (hρ_pos t)).2.1
  have hinc : ∀ t ≥ 0, estIncludedAngle (pF t) (r t) 0 = Real.pi * (1 + δ₀ t) ∧
      estIncludedAngle (pF t) (r t) 1 = Real.pi * (1 - δ₀ t) := fun t ht ↦ by
    have hrep : ∀ j : Fin 2, estRelPos (pF t) (r t) j =
        ‖estRelPos (pF t) (r t) j‖ • mkVec2 (Real.cos (θ j t)) (Real.sin (θ j t)) := fun j ↦ by
      rw [← estRadius_apply, hrad t j, hrel t j]
    have hδ_0 := hδ₀_nonneg t; have hδ_ub := hδ₀_le t ht
    have hcn0 : cyclicNext (0 : Fin 2) = 1 := by decide
    have hcn1 : cyclicNext (1 : Fin 2) = 0 := by decide
    have heq0 := includedAngle_eq_lift_diff_of_mem_Ioo (estRelPos (pF t) (r t)) 0 (hne 0 t ht)
      (hne (cyclicNext 0) t ht) (hrep 0) (hrep (cyclicNext 0)) (k := (0 : ℤ))
      (by rw [hcn0]; dsimp [θ]; rw [Int.cast_zero, zero_mul, add_zero]; constructor <;> nlinarith)
    have heq1 := includedAngle_eq_lift_diff_of_mem_Ioo (estRelPos (pF t) (r t)) 1 (hne 1 t ht)
      (hne (cyclicNext 1) t ht) (hrep 1) (hrep (cyclicNext 1)) (k := (1 : ℤ))
      (by rw [hcn1]; dsimp [θ]; rw [Int.cast_one, one_mul]; constructor <;> nlinarith)
    rw [estIncludedAngle_apply, estRelAngle_def, heq0, estIncludedAngle_apply,
      estRelAngle_def, heq1, hcn0, hcn1]
    dsimp [θ]; exact ⟨by ring, by ring⟩
  have herr_z : ∀ t : ℝ, ∀ i : Fin 2, estRadiusErr P (pF t) (r t) i = ρ t - 8 := fun t i ↦ by
    rw [estRadiusErr_apply, hrad t i]
  have herr_d : ∀ t ≥ 0,
      estAngleErr P (pF t) (r t) 0 = δ₀ t ∧ estAngleErr P (pF t) (r t) 1 = -δ₀ t := fun t ht ↦ by
    rw [estAngleErr_apply, estAngleErr_apply, (hinc t ht).1, (hinc t ht).2,
      show P.desiredAngles 0 = Real.pi from rfl, show P.desiredAngles 1 = Real.pi from rfl]
    refine ⟨?_, ?_⟩ <;> { field_simp [hpi.ne']; ring }
  have hfol : IsFollowerTrajectory 2 pF
      (fun t ↦ enclosingCtrl P (3 / 2) ((3 : ℕ) / (1 : ℕ)) k_δ ((3 : ℕ) / (1 : ℕ)) (pF t) (r t)
        (estimatorStateDeriv G obs vL 48 ((3 : ℕ) / (1 : ℕ)) r t)) := by
    intro i t ht
    have hρ_der : HasDerivAt ρ
        (enclosingRadialCtrl (3 / 2) ((3 : ℕ) / (1 : ℕ)) (ρ t - 8)) t := by
      rw [enclosingRadialCtrl_apply, show ((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 3 by norm_num]
      simpa [ρ, add_sub_cancel_left] using
        (hasDerivAt_max_one_sub_rpow_three_halves_signedPow 1 t).const_add (8 : ℝ)
    have hθ_der : HasDerivAt (θ i)
        (enclosingAngularCtrl k_δ ((3 : ℕ) / (1 : ℕ)) 1
          (estAngleErr P (pF t) (r t) i) / ρ t) t := by
      rw [enclosingAngularCtrl_apply, show ((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 3 by norm_num]
      fin_cases i
      · change HasDerivAt θ₀
          ((k_δ * ODE.signedPow (1 / 3) (estAngleErr P (pF t) (r t) 0) + 1) / ρ t) t
        rw [(herr_d t ht).1]
        exact hθ₀_deriv t
      · change HasDerivAt (fun s ↦ θ₀ s + Real.pi * (1 + δ₀ s))
          ((k_δ * ODE.signedPow (1 / 3) (estAngleErr P (pF t) (r t) 1) + 1) / ρ t) t
        rw [(herr_d t ht).2, ODE.signedPow_neg]
        refine ((hθ₀_deriv t).add (((hδ₀_deriv t).const_add 1).const_mul Real.pi)).congr_deriv ?_
        dsimp [k_δ]; field_simp [(hρ_pos t).ne']; ring
    have hpol := hasDerivAt_polar_vec2_local hρ_der hθ_der (hρ_pos t)
    have hsum := (hr_deriv_all i t).fun_add hpol
    refine hsum.congr_deriv ?_
    dsimp only
    rw [enclosingCtrl_apply, herr_z t i, hrel t i,
      show P.desiredAngularVel = 1 from rfl, mul_div_cancel₀ _ (hρ_pos t).ne']
    abel
  have hcl := isEnclosingClosedLoop_of_estimator htraj hp hfol hne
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
    have h0 : estRadiusErr P (pF 0) (r 0) 0 = 0 := congrFun h 0
    rw [herr_z 0 0] at h0
    have hρ0 : ρ 0 = 9 := by
      dsimp [ρ]; rw [sub_zero, max_eq_left zero_le_one, Real.one_rpow]; norm_num
    linarith
  have hδ0_ne : estAngleErr P (pF 0) (r 0) ≠ 0 := fun h ↦ by
    have h0 : estAngleErr P (pF 0) (r 0) 0 = 0 := congrFun h 0
    rw [(herr_d 0 le_rfl).1] at h0
    have hδ_val : δ₀ 0 = 1 / 8 := by
      dsimp [δ₀, τ]
      rw [intervalIntegral.integral_same, sub_zero, max_eq_left (by norm_num), hquarter_pow]
    linarith
  have hsmall : ∀ i : Fin 2,
      estimatorAccuracyBound 2 1 48 ((3 : ℕ) / (1 : ℕ)) 1 < P.desiredRadius *
        Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2) := by
    intro i
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hdp : (2 / (2 : ℝ) ^ 4) ^ (((3 : ℝ) / 1 + 1) / (2 * ((3 : ℝ) / 1))) = 1 / 4 := by
      rw [show (2 / (2 : ℝ) ^ 4) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
        show ((3 : ℝ) / 1 + 1) / (2 * ((3 : ℝ) / 1)) = 2 / 3 by norm_num,
        ← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsub_lt : estimatorSublevelBound 2 1 48 ((3 : ℕ) / (1 : ℕ)) 1 < 1 := by
      rw [estimatorSublevelBound_apply]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [hdp]
      have hnum : (1 + 2 * Real.sqrt 2 * (2 : ℝ) ^ 2 * 1) /
          ((2 : ℝ) * 48 * (1 / 4 : ℝ)) < 1 := by linarith
      have hnn : 0 ≤ (1 + 2 * Real.sqrt 2 * (2 : ℝ) ^ 2 * 1) /
          ((2 : ℝ) * 48 * (1 / 4 : ℝ)) := by positivity
      have hexp : 2 * ((3 : ℝ) / 1) = (6 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact pow_lt_one₀ hnn hnum (by norm_num)
    have hε_lt : estimatorAccuracyBound 2 1 48 ((3 : ℕ) / (1 : ℕ)) 1 < 1 := by
      rw [estimatorAccuracyBound_apply]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hsub_lt)
    have hai : P.desiredAngles i = Real.pi := by fin_cases i <;> rfl
    rw [hai, show 2 * Real.pi - Real.pi = Real.pi by ring, min_self,
      show P.desiredRadius = 8 by rfl, Real.sin_pi_div_two, mul_one]
    linarith
  obtain ⟨hT₁_nn, hT₂_nn, hε_pos, hord_all, T₃, hT₃_ge, hsharp, _⟩ :=
    problem1_finiteTime_enclosing (le_refl 2) hG hobs hv hp (hP 0 le_rfl)
      ⟨1, by decide⟩ ⟨0, by decide⟩ Nat.zero_lt_one (by decide)
      ⟨1, by decide⟩ ⟨0, by decide⟩ Nat.zero_lt_one (by decide)
      ⟨1, by decide⟩ ⟨0, by decide⟩ Nat.zero_lt_one (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by dsimp [k_δ]; positivity)
      htraj hΦ0 hfol hne (hρ_pos 0) (fun i ↦ hrad 0 i) hord0 hsmall
  exact ⟨G, inferInstance, obs, inferInstance, P, pL, vL, Φ, r, pF,
    1, 1, 48, 3 / 2, k_δ, 3, 1, 3, 1, 3, 1,
    hG, hobs, hv, hp, hv_ne, hP,
    zero_lt_one, by norm_num, ⟨1, by decide⟩, ⟨0, by decide⟩, Nat.zero_lt_one, by decide,
    by norm_num, ⟨1, by decide⟩, ⟨0, by decide⟩, Nat.zero_lt_one, by decide,
    by dsimp [k_δ]; positivity, ⟨1, by decide⟩, ⟨0, by decide⟩, Nat.zero_lt_one, by decide,
    htraj, hΦ0, hfol, hne, hcl, hr_ne,
    ⟨ρ 0, hρ_pos 0, fun i ↦ hrad 0 i⟩, hord0, hz0_ne, hδ0_ne, hsmall,
    hT₁_nn, hT₂_nn, hε_pos, hord_all, T₃, hT₃_ge, hsharp⟩

end Papers.arxiv_2202_00347
