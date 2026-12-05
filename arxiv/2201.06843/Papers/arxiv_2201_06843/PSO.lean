module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohitash Chandra, Yash Vardhan Sharma,
   "Surrogate-assisted distributed swarm optimisation for computationally expensive
   geoscientific models", arXiv:2201.06843, https://arxiv.org/abs/2201.06843, DOI:
   https://doi.org/10.1007/s10596-023-10223-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Particle Swarm Optimization Dynamics and Stability

Formalizes the canonical Particle Swarm Optimization (PSO) velocity and position updates
from Section 3.1 (Equations (1)–(2), `main.tex:216-223`), box boundary clamping from
Algorithm 1 Stage 1.1 (`main.tex:315`), and the experimental PSO coefficients from
Section 5.1 (`main.tex:631`) of Chandra and Sharma (`arXiv:2201.06843`).

## Main definitions

- `Papers.arxiv_2201_06843.PsoCoefficients`: inertia weight `α` and cognitive/social
  acceleration coefficients `c₁`, `c₂`.
- `Papers.arxiv_2201_06843.SearchBox`: coordinatewise lower and upper bounds
  `[minx, maxx]` on `EuclideanSpace ℝ (Fin d)` with projection `SearchBox.clamp`.
- `Papers.arxiv_2201_06843.psoVelocityUpdate`, `psoPositionUpdate`: Equations (1) and (2).
- `Papers.arxiv_2201_06843.psoAttractor`, `psoTrajectory`, `psoLyapunov`: attractor center,
  iterated dynamics under fixed `pbest`/`gbest`, and Jury–Lyapunov quadratic form.

## Main results

- `Papers.arxiv_2201_06843.clamp_memBox`, `clamp_lipschitzWith`: box clamping is an
  idempotent 1-Lipschitz retraction onto the feasible search box.
- `Papers.arxiv_2201_06843.pso_universal_fixedPoint_iff`: characterization of equilibria
  invariant across all random weights `γ₁, γ₂ ∈ [0, 1]`.
- `Papers.arxiv_2201_06843.psoLyapunov_step`: exact one-step Lyapunov dissipation identity
  for the second-order PSO recurrence.
- `Papers.arxiv_2201_06843.psoTrajectory_tendsto_attractor`: convergence of position to
  the attractor and velocity to zero across the Jury stability region
  `-1 < α < 1`, `0 < φ < 2 * (1 + α)`.
- `Papers.arxiv_2201_06843.paperPsoCoefficients_converges`: stability specialization for
  the paper's experimental parameters `α = 0.729`, `c₁ = c₂ = 1.4`.
-/

public section

namespace Papers.arxiv_2201_06843

open Filter Topology

/-- Hyperparameter triple `(α, c₁, c₂)` governing the PSO velocity update (Eq. (1),
`main.tex:216-225`). -/
@[ext]
structure PsoCoefficients where
  /-- Inertia weight `α`. -/
  inertia : ℝ
  /-- Cognitive acceleration coefficient `c₁`. -/
  cognitive : ℝ
  /-- Social acceleration coefficient `c₂`. -/
  social : ℝ

/-- Experimental PSO coefficients `α = 0.729`, `c₁ = 1.4`, `c₂ = 1.4` from Section 5.1
(`main.tex:631`). -/
noncomputable def paperPsoCoefficients : PsoCoefficients where
  inertia := 729 / 1000
  cognitive := 7 / 5
  social := 7 / 5

/-- Axis-aligned search box `[minx, maxx]` in `EuclideanSpace ℝ (Fin d)` used for parameter
bounds in Algorithm 1 (`main.tex:291, 303, 315`). -/
@[ext]
structure SearchBox (d : ℕ) where
  /-- Componentwise lower bound `minx`. -/
  lower : EuclideanSpace ℝ (Fin d)
  /-- Componentwise upper bound `maxx`. -/
  upper : EuclideanSpace ℝ (Fin d)
  /-- Consistency condition `minx_j ≤ maxx_j` on every coordinate. -/
  lower_le : ∀ j : Fin d, lower j ≤ upper j

/-- Membership predicate `x ∈ [minx, maxx]` in a search box. -/
def SearchBox.MemBox {d : ℕ} (box : SearchBox d) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, box.lower j ≤ x j ∧ x j ≤ box.upper j

/-- Coordinatewise characterization of `SearchBox.MemBox`. -/
theorem SearchBox.memBox_iff {d : ℕ} (box : SearchBox d) (x : EuclideanSpace ℝ (Fin d)) :
    box.MemBox x ↔ ∀ j : Fin d, box.lower j ≤ x j ∧ x j ≤ box.upper j := by
  simp [SearchBox.MemBox]

/-- Coordinatewise clamping of a vector onto the search box `[minx, maxx]`
(Algorithm 1 Stage 1.1, `main.tex:315`). -/
noncomputable def SearchBox.clamp {d : ℕ} (box : SearchBox d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ max (box.lower j) (min (box.upper j) (x j)))

/-- Coordinate evaluation of `SearchBox.clamp`. -/
theorem SearchBox.clamp_apply {d : ℕ} (box : SearchBox d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    box.clamp x j = max (box.lower j) (min (box.upper j) (x j)) := by
  simp [SearchBox.clamp]

/-- Every clamped point lies inside the search box. -/
theorem clamp_memBox {d : ℕ} (box : SearchBox d) (x : EuclideanSpace ℝ (Fin d)) :
    box.MemBox (box.clamp x) := by
  intro j
  constructor
  · exact le_max_left _ _
  · exact max_le (box.lower_le j) (min_le_left _ _)

/-- Clamping fixes every point already in the search box. -/
theorem clamp_eq_self_of_memBox {d : ℕ} (box : SearchBox d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : box.MemBox x) :
    box.clamp x = x := by
  ext j
  obtain ⟨hlo, hhi⟩ := hx j
  simp only [SearchBox.clamp_apply, min_eq_right hhi, max_eq_right hlo]

/-- A vector is fixed by clamping if and only if it belongs to the search box. -/
theorem clamp_eq_self_iff {d : ℕ} (box : SearchBox d) (x : EuclideanSpace ℝ (Fin d)) :
    box.clamp x = x ↔ box.MemBox x := by
  constructor
  · intro h
    rw [← h]
    exact clamp_memBox box x
  · exact clamp_eq_self_of_memBox box

/-- Clamping is idempotent. -/
@[simp]
theorem clamp_clamp {d : ℕ} (box : SearchBox d) (x : EuclideanSpace ℝ (Fin d)) :
    box.clamp (box.clamp x) = box.clamp x :=
  clamp_eq_self_of_memBox box (clamp_memBox box x)

private lemma abs_clamp_coord_sub_le (lo hi a b : ℝ) :
    |max lo (min hi a) - max lo (min hi b)| ≤ |a - b| := by
  have h1 : |min hi a - min hi b| ≤ |a - b| := by
    rcases le_total hi a with ha | ha <;> rcases le_total hi b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb, sub_self, abs_zero, abs_nonneg, le_refl]
    · rw [abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
      linarith
  have h2 : |max lo (min hi a) - max lo (min hi b)| ≤ |min hi a - min hi b| := by
    rcases le_total lo (min hi a) with ha | ha <;> rcases le_total lo (min hi b) with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb, sub_self, abs_zero, abs_nonneg, le_refl]
    · rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hb), abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
      linarith
  exact h2.trans h1

/-- Box clamping is nonexpansive in the Euclidean norm. -/
theorem norm_clamp_sub_le {d : ℕ} (box : SearchBox d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖box.clamp x - box.clamp y‖ ≤ ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcoord : |box.clamp x j - box.clamp y j| ≤ |x j - y j| :=
    abs_clamp_coord_sub_le (box.lower j) (box.upper j) (x j) (y j)
  have hnorm : ‖(box.clamp x - box.clamp y) j‖ ≤ ‖(x - y) j‖ := by
    simpa [Real.norm_eq_abs] using hcoord
  nlinarith [norm_nonneg ((box.clamp x - box.clamp y) j), norm_nonneg ((x - y) j)]

/-- Box clamping is 1-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem clamp_lipschitzWith {d : ℕ} (box : SearchBox d) :
    LipschitzWith 1 box.clamp := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm] using norm_clamp_sub_le box x y

/-- The midpoint of a search box lies in the box. -/
theorem midpoint_memBox {d : ℕ} (box : SearchBox d) :
    box.MemBox ((1 / 2 : ℝ) • box.lower + (1 / 2 : ℝ) • box.upper) := by
  intro j
  have h := box.lower_le j
  constructor <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> linarith

/-- Search boxes are convex: any convex combination of two feasible points remains feasible. -/
theorem convex_memBox {d : ℕ} (box : SearchBox d)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : box.MemBox x) (hy : box.MemBox y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    box.MemBox (a • x + b • y) := by
  intro j
  obtain ⟨hxlo, hxhi⟩ := hx j
  obtain ⟨hylo, hyhi⟩ := hy j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · calc box.lower j = (a + b) * box.lower j := by rw [hab, one_mul]
      _ = a * box.lower j + b * box.lower j := by ring
      _ ≤ a * x j + b * y j :=
        add_le_add (mul_le_mul_of_nonneg_left hxlo ha) (mul_le_mul_of_nonneg_left hylo hb)
  · calc a * x j + b * y j
        ≤ a * box.upper j + b * box.upper j :=
          add_le_add (mul_le_mul_of_nonneg_left hxhi ha) (mul_le_mul_of_nonneg_left hyhi hb)
      _ = (a + b) * box.upper j := by ring
      _ = box.upper j := by rw [hab, one_mul]

/-- Particle Swarm Optimization velocity update (Equation (1), `main.tex:216-219`):
`v_{t+1} = α v_t + c₁ γ₁ (x_pbest - x_t) + c₂ γ₂ (x_gbest - x_t)`. -/
def psoVelocityUpdate {d : ℕ} (cfg : PsoCoefficients) (γ₁ γ₂ : ℝ)
    (v x pbest gbest : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  cfg.inertia • v + (cfg.cognitive * γ₁) • (pbest - x) + (cfg.social * γ₂) • (gbest - x)

/-- Particle Swarm Optimization position update (Equation (2), `main.tex:220-223`):
`x_{t+1} = x_t + v_{t+1}`. -/
def psoPositionUpdate {d : ℕ} (cfg : PsoCoefficients) (γ₁ γ₂ : ℝ)
    (v x pbest gbest : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + psoVelocityUpdate cfg γ₁ γ₂ v x pbest gbest

/-- Equilibrium characterization for a single PSO step with fixed weights `(γ₁, γ₂)`. -/
theorem pso_fixedPoint_iff {d : ℕ} (cfg : PsoCoefficients) (γ₁ γ₂ : ℝ)
    (v x pbest gbest : EuclideanSpace ℝ (Fin d)) :
    (psoPositionUpdate cfg γ₁ γ₂ v x pbest gbest = x ∧
      psoVelocityUpdate cfg γ₁ γ₂ v x pbest gbest = v) ↔
    v = 0 ∧ (cfg.cognitive * γ₁) • (pbest - x) + (cfg.social * γ₂) • (gbest - x) = 0 := by
  constructor
  · rintro ⟨hx, hv⟩
    have hv0 : psoVelocityUpdate cfg γ₁ γ₂ v x pbest gbest = 0 := by
      have h : x + psoVelocityUpdate cfg γ₁ γ₂ v x pbest gbest = x + 0 := by
        simpa [psoPositionUpdate] using hx
      exact add_left_cancel h
    have hvzero : v = 0 := hv.symm.trans hv0
    refine ⟨hvzero, ?_⟩
    simpa [psoVelocityUpdate, hvzero, add_assoc] using hv0
  · rintro ⟨hvzero, hforce⟩
    have hv' : psoVelocityUpdate cfg γ₁ γ₂ v x pbest gbest = 0 := by
      simp [psoVelocityUpdate, hvzero, hforce]
    exact ⟨by simp [psoPositionUpdate, hv'], by rw [hv', hvzero]⟩

/-- When `v = 0` and `x = pbest = gbest`, the particle is stationary for all random draws. -/
theorem pso_consensus_fixedPoint {d : ℕ} (cfg : PsoCoefficients) (γ₁ γ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    psoPositionUpdate cfg γ₁ γ₂ 0 x x x = x ∧
      psoVelocityUpdate cfg γ₁ γ₂ 0 x x x = 0 := by
  rw [pso_fixedPoint_iff]
  simp

/-- For `c₁, c₂ > 0`, a state `(x, v)` is fixed by Eqs. (1)–(2) for every pair of uniform weights
`γ₁, γ₂ ∈ [0, 1]` if and only if `v = 0` and `x = pbest = gbest`. -/
theorem pso_universal_fixedPoint_iff {d : ℕ} (cfg : PsoCoefficients)
    (hc₁ : 0 < cfg.cognitive) (hc₂ : 0 < cfg.social)
    (v x pbest gbest : EuclideanSpace ℝ (Fin d)) :
    (∀ γ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ γ₂ ∈ Set.Icc (0 : ℝ) 1,
      psoPositionUpdate cfg γ₁ γ₂ v x pbest gbest = x ∧
        psoVelocityUpdate cfg γ₁ γ₂ v x pbest gbest = v) ↔
    v = 0 ∧ x = pbest ∧ x = gbest := by
  constructor
  · intro hall
    have h10 := (pso_fixedPoint_iff cfg 1 0 v x pbest gbest).mp
      (hall 1 ⟨by norm_num, le_rfl⟩ 0 ⟨le_rfl, by norm_num⟩)
    have h01 := (pso_fixedPoint_iff cfg 0 1 v x pbest gbest).mp
      (hall 0 ⟨le_rfl, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩)
    refine ⟨h10.1, ?_, ?_⟩
    · have hp : cfg.cognitive • (pbest - x) = 0 := by simpa using h10.2
      rcases smul_eq_zero.mp hp with hc | hsub
      · exact (hc₁.ne' hc).elim
      · exact (sub_eq_zero.mp hsub).symm
    · have hg : cfg.social • (gbest - x) = 0 := by simpa using h01.2
      rcases smul_eq_zero.mp hg with hc | hsub
      · exact (hc₂.ne' hc).elim
      · exact (sub_eq_zero.mp hsub).symm
  · rintro ⟨rfl, rfl, rfl⟩ γ₁ _ γ₂ _
    exact pso_consensus_fixedPoint cfg γ₁ γ₂ x

/-- Effective total acceleration weight `φ = c₁ γ₁ + c₂ γ₂`. -/
def psoAccelSum (cfg : PsoCoefficients) (γ₁ γ₂ : ℝ) : ℝ :=
  cfg.cognitive * γ₁ + cfg.social * γ₂

/-- Convex attractor center `p = (c₁ γ₁ / φ) x_pbest + (c₂ γ₂ / φ) x_gbest` of the PSO force
when `φ = c₁ γ₁ + c₂ γ₂ ≠ 0`. -/
noncomputable def psoAttractor {d : ℕ} (cfg : PsoCoefficients) (γ₁ γ₂ : ℝ)
    (pbest gbest : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let φ := psoAccelSum cfg γ₁ γ₂
  (cfg.cognitive * γ₁ / φ) • pbest + (cfg.social * γ₂ / φ) • gbest

/-- The attractor lies inside any search box containing both `pbest` and `gbest` whenever
cognitive and social weights are nonnegative with positive sum. -/
theorem psoAttractor_memBox {d : ℕ} (box : SearchBox d) (cfg : PsoCoefficients)
    {γ₁ γ₂ : ℝ} (h₁ : 0 ≤ cfg.cognitive * γ₁) (h₂ : 0 ≤ cfg.social * γ₂)
    (hφ : 0 < psoAccelSum cfg γ₁ γ₂)
    {pbest gbest : EuclideanSpace ℝ (Fin d)} (hp : box.MemBox pbest) (hg : box.MemBox gbest) :
    box.MemBox (psoAttractor cfg γ₁ γ₂ pbest gbest) := by
  have hsum : cfg.cognitive * γ₁ / psoAccelSum cfg γ₁ γ₂ +
      cfg.social * γ₂ / psoAccelSum cfg γ₁ γ₂ = 1 := by
    rw [← add_div]
    exact div_self hφ.ne'
  exact convex_memBox box hp hg (div_nonneg h₁ hφ.le) (div_nonneg h₂ hφ.le) hsum

/-- Equivalent attractor form of Equation (1): `v_{t+1} = α v_t + φ (p - x_t)`. -/
theorem psoVelocityUpdate_eq_attractor {d : ℕ} (cfg : PsoCoefficients) {γ₁ γ₂ : ℝ}
    (hφ : psoAccelSum cfg γ₁ γ₂ ≠ 0) (v x pbest gbest : EuclideanSpace ℝ (Fin d)) :
    psoVelocityUpdate cfg γ₁ γ₂ v x pbest gbest =
      cfg.inertia • v +
        psoAccelSum cfg γ₁ γ₂ • (psoAttractor cfg γ₁ γ₂ pbest gbest - x) := by
  ext j
  simp only [psoVelocityUpdate, psoAttractor, psoAccelSum, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hne : cfg.cognitive * γ₁ + cfg.social * γ₂ ≠ 0 := hφ
  field_simp [hne]
  ring

/-- Iterated PSO trajectory `(x_t, v_t)` generated by Equations (1)–(2) for fixed attractors
`pbest`, `gbest` and weights `γ₁`, `γ₂`. -/
def psoTrajectory {d : ℕ} (cfg : PsoCoefficients) (γ₁ γ₂ : ℝ)
    (pbest gbest x₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x₀, v₀)
  | t + 1 =>
    let st := psoTrajectory cfg γ₁ γ₂ pbest gbest x₀ v₀ t
    let v' := psoVelocityUpdate cfg γ₁ γ₂ st.2 st.1 pbest gbest
    (st.1 + v', v')

/-- Second-order linear recurrence satisfied by the error `e_t = x_t - p` along a PSO trajectory:
`e_{t+2} = (1 + α - φ) e_{t+1} - α e_t`. -/
theorem psoTrajectory_error_recurrence {d : ℕ} (cfg : PsoCoefficients) {γ₁ γ₂ : ℝ}
    (hφ : psoAccelSum cfg γ₁ γ₂ ≠ 0)
    (pbest gbest x₀ v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let traj := psoTrajectory cfg γ₁ γ₂ pbest gbest x₀ v₀
    let p := psoAttractor cfg γ₁ γ₂ pbest gbest
    let φ := psoAccelSum cfg γ₁ γ₂
    (traj (t + 2)).1 - p =
      (1 + cfg.inertia - φ) • ((traj (t + 1)).1 - p) - cfg.inertia • ((traj t).1 - p) := by
  intro traj p φ
  have hstep1 : (traj (t + 1)).1 = (traj t).1 + (traj (t + 1)).2 := rfl
  have hv2 : (traj (t + 2)).2 =
      cfg.inertia • (traj (t + 1)).2 + φ • (p - (traj (t + 1)).1) := by
    simpa [traj, p, φ, psoTrajectory] using
      psoVelocityUpdate_eq_attractor cfg hφ (traj (t + 1)).2 (traj (t + 1)).1 pbest gbest
  have hx2 : (traj (t + 2)).1 = (traj (t + 1)).1 + (traj (t + 2)).2 := rfl
  ext j
  have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) hstep1
  have h2 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) hv2
  have h3 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) hx2
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
  have hv1 : (traj (t + 1)).2 j = (traj (t + 1)).1 j - (traj t).1 j := by linarith
  rw [h3, h2, hv1]
  ring

/-- Jury–Lyapunov quadratic functional for the second-order PSO error recurrence with inertia `α`
and total acceleration `φ`. -/
noncomputable def psoLyapunov {d : ℕ} (α φ : ℝ) (u w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + α) * ‖u‖ ^ 2 - 2 * α * (1 + α - φ) * @inner ℝ _ _ u w + α ^ 2 * (1 + α) * ‖w‖ ^ 2

/-- Nonnegativity of the Jury–Lyapunov functional throughout the stability strip
`-1 ≤ α`, `0 ≤ φ ≤ 2 * (1 + α)`. -/
theorem psoLyapunov_nonneg {d : ℕ} {α φ : ℝ} (hα : -1 ≤ α)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 2 * (1 + α)) (u w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ psoLyapunov α φ u w := by
  set s := 1 + α - φ
  have hs_abs : |s| ≤ 1 + α := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcs : |@inner ℝ _ _ u w| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
  have hcross : α * s * @inner ℝ _ _ u w ≤ |α| * (1 + α) * (‖u‖ * ‖w‖) := by
    calc α * s * @inner ℝ _ _ u w
        ≤ |α * s * @inner ℝ _ _ u w| := le_abs_self _
      _ = |α| * |s| * |@inner ℝ _ _ u w| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * (1 + α) * (‖u‖ * ‖w‖) := by
          have h1 : |α| * |s| ≤ |α| * (1 + α) :=
            mul_le_mul_of_nonneg_left hs_abs (abs_nonneg α)
          have h2 : 0 ≤ |α| * (1 + α) := mul_nonneg (abs_nonneg α) (by linarith)
          exact mul_le_mul h1 hcs (abs_nonneg _) h2
  have hsq : 0 ≤ (1 + α) * (‖u‖ - |α| * ‖w‖) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have habs_sq : |α| ^ 2 = α ^ 2 := sq_abs α
  have hexp : (1 + α) * (‖u‖ - |α| * ‖w‖) ^ 2 =
      (1 + α) * ‖u‖ ^ 2 - 2 * |α| * (1 + α) * (‖u‖ * ‖w‖) + α ^ 2 * (1 + α) * ‖w‖ ^ 2 := by
    calc (1 + α) * (‖u‖ - |α| * ‖w‖) ^ 2
        = (1 + α) * ‖u‖ ^ 2 - 2 * |α| * (1 + α) * (‖u‖ * ‖w‖) +
            |α| ^ 2 * (1 + α) * ‖w‖ ^ 2 := by ring
      _ = (1 + α) * ‖u‖ ^ 2 - 2 * |α| * (1 + α) * (‖u‖ * ‖w‖) +
            α ^ 2 * (1 + α) * ‖w‖ ^ 2 := by rw [habs_sq]
  have hs_eq : 1 + α - φ = s := rfl
  unfold psoLyapunov
  rw [hs_eq]
  linarith

/-- Exact one-step dissipation identity for `psoLyapunov` along the recurrence
`u' = (1 + α - φ) u - α w`, `w' = u`. -/
theorem psoLyapunov_step {d : ℕ} (α φ : ℝ) (u w : EuclideanSpace ℝ (Fin d)) :
    psoLyapunov α φ u w - psoLyapunov α φ ((1 + α - φ) • u - α • w) u =
      (1 - α) * φ * (2 * (1 + α) - φ) * ‖u‖ ^ 2 := by
  set s := 1 + α - φ
  have hnorm_next : ‖s • u - α • w‖ ^ 2 =
      s ^ 2 * ‖u‖ ^ 2 - 2 * s * α * @inner ℝ _ _ u w + α ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hinner_next : @inner ℝ _ _ (s • u - α • w) u =
      s * ‖u‖ ^ 2 - α * @inner ℝ _ _ u w := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm]
  unfold psoLyapunov
  rw [hnorm_next, hinner_next]
  have hs_def : s = 1 + α - φ := rfl
  rw [hs_def]
  ring

/-- Convergence of the PSO trajectory to the convex attractor center `p` and of its velocity
to `0` throughout the Jury stability region `-1 < α < 1`, `0 < φ < 2 * (1 + α)`. -/
theorem psoTrajectory_tendsto_attractor {d : ℕ} (cfg : PsoCoefficients) {γ₁ γ₂ : ℝ}
    (hα_lo : -1 < cfg.inertia) (hα_hi : cfg.inertia < 1)
    (hφ_pos : 0 < psoAccelSum cfg γ₁ γ₂)
    (hφ_hi : psoAccelSum cfg γ₁ γ₂ < 2 * (1 + cfg.inertia))
    (pbest gbest x₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    let traj := psoTrajectory cfg γ₁ γ₂ pbest gbest x₀ v₀
    let p := psoAttractor cfg γ₁ γ₂ pbest gbest
    Tendsto (fun t ↦ (traj t).1) atTop (𝓝 p) ∧
      Tendsto (fun t ↦ (traj t).2) atTop (𝓝 0) := by
  intro traj p
  set α := cfg.inertia
  set φ := psoAccelSum cfg γ₁ γ₂
  set e : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (traj t).1 - p
  set c : ℝ := (1 - α) * φ * (2 * (1 + α) - φ)
  have hc_pos : 0 < c := by
    have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 2 * (1 + α) - φ := by linarith
    positivity
  have hstep : ∀ t : ℕ,
      psoLyapunov α φ (e (t + 1)) (e t) - psoLyapunov α φ (e (t + 2)) (e (t + 1)) =
        c * ‖e (t + 1)‖ ^ 2 := by
    intro t
    have hrec : e (t + 2) = (1 + α - φ) • e (t + 1) - α • e t :=
      psoTrajectory_error_recurrence cfg hφ_pos.ne' pbest gbest x₀ v₀ t
    rw [hrec]
    exact psoLyapunov_step α φ (e (t + 1)) (e t)
  have hsum_le : ∀ N : ℕ,
      ∑ t ∈ Finset.range N, ‖e (t + 1)‖ ^ 2 ≤ psoLyapunov α φ (e 1) (e 0) / c := by
    intro N
    have htel : ∑ t ∈ Finset.range N, (c * ‖e (t + 1)‖ ^ 2) =
        psoLyapunov α φ (e 1) (e 0) - psoLyapunov α φ (e (N + 1)) (e N) := by
      have hrewrite : ∑ t ∈ Finset.range N, (c * ‖e (t + 1)‖ ^ 2) =
          ∑ t ∈ Finset.range N,
            (psoLyapunov α φ (e (t + 1)) (e t) - psoLyapunov α φ (e (t + 2)) (e (t + 1))) :=
        Finset.sum_congr rfl fun t _ ↦ (hstep t).symm
      rw [hrewrite, Finset.sum_range_sub' (fun k ↦ psoLyapunov α φ (e (k + 1)) (e k)) N]
    have hnonneg_end : 0 ≤ psoLyapunov α φ (e (N + 1)) (e N) :=
      psoLyapunov_nonneg hα_lo.le hφ_pos.le hφ_hi.le (e (N + 1)) (e N)
    rw [← Finset.mul_sum] at htel
    rw [le_div_iff₀' hc_pos]
    linarith
  have hsummable : Summable (fun t ↦ ‖e (t + 1)‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le
  have hsq_zero : Tendsto (fun t ↦ ‖e (t + 1)‖ ^ 2) atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero
  have hnorm_succ : Tendsto (fun t ↦ ‖e (t + 1)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hnorm : Tendsto (fun t ↦ ‖(traj t).1 - p‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hnorm_succ
  have hx_tendsto : Tendsto (fun t ↦ (traj t).1) atTop (𝓝 p) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hv_succ : Tendsto (fun t ↦ (traj (t + 1)).2) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun t ↦ (traj (t + 1)).1 - (traj t).1) atTop (𝓝 (p - p)) :=
      ((tendsto_add_atTop_iff_nat 1).mpr hx_tendsto).sub hx_tendsto
    rw [sub_self] at hdiff
    refine hdiff.congr fun t ↦ ?_
    change (traj t).1 + (traj (t + 1)).2 - (traj t).1 = (traj (t + 1)).2
    abel
  exact ⟨hx_tendsto, (tendsto_add_atTop_iff_nat 1).mp hv_succ⟩

/-- The experimental PSO coefficients `α = 0.729`, `c₁ = c₂ = 1.4` from Section 5.1
(`main.tex:631`) satisfy the Jury stability inequalities for all uniform weights
`γ₁, γ₂ ∈ [0, 1]` with `γ₁ + γ₂ > 0`, ensuring convergence to the attractor. -/
theorem paperPsoCoefficients_converges {d : ℕ} {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Icc (0 : ℝ) 1) (hγ₂ : γ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hpos : 0 < γ₁ + γ₂) (pbest gbest x₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    let traj := psoTrajectory paperPsoCoefficients γ₁ γ₂ pbest gbest x₀ v₀
    let p := psoAttractor paperPsoCoefficients γ₁ γ₂ pbest gbest
    Tendsto (fun t ↦ (traj t).1) atTop (𝓝 p) ∧
      Tendsto (fun t ↦ (traj t).2) atTop (𝓝 0) := by
  refine psoTrajectory_tendsto_attractor paperPsoCoefficients ?_ ?_ ?_ ?_ pbest gbest x₀ v₀
  · unfold paperPsoCoefficients; norm_num
  · unfold paperPsoCoefficients; norm_num
  · unfold psoAccelSum paperPsoCoefficients; linarith
  · unfold psoAccelSum paperPsoCoefficients
    have h1 := hγ₁.2
    have h2 := hγ₂.2
    linarith

end Papers.arxiv_2201_06843

end
