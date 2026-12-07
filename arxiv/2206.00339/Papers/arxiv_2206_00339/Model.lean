module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Per Lötstedt, Sonja Mathias, "Adaptive time integration of mechanical forces in center-based models
for biological cell populations", arXiv:2206.00339 (v3), https://arxiv.org/abs/2206.00339. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Center-Based Model Force Law, Potential, Gradient System, and Invariants

Formalization of Section 2 (and Section 3 Euler conservation/frame-invariance statements) of
Lötstedt–Mathias, *Adaptive time integration of mechanical forces in center-based models for
biological cell populations*, `arXiv:2206.00339v3`, on `EuclideanSpace ℝ (Fin d)` and
`EuclideanSpace ℝ (Fin N × Fin d)`.

## Main declarations

* Geometry & forces: `cellCoord`, `cellCoordCLM`, `relPos`, `relDist`, `relDir`, `unitDir3D`,
  `norm_unitDir3D`, `IsCBMForce`, `cubicForce`, `cubicForce_isCBMForce`,
  `hasDerivAt_cubicForce_of_mem_Ioo`, `hasDerivAt_cubicForce_of_ge`.
* Potentials & system gradient: `pairPotential`, `pairForce`, `hasGradientAt_pairPotential_relDist`,
  `systemForce`, `systemPotential`, `hasGradientAt_systemPotential`, `paperPotential`,
  `exists_paperPotential_neg_gradient_ne_systemForce`.
* Gradient flow (Theorem 1 & repairs/counterexample): `gradientFlow_hasDerivAt_potential`,
  `gradientFlow_antitoneOn_potential`, `gradientFlow_tendsto_potential`,
  `gradientFlow_no_nonconstant_periodic`, `gradientFlow_const_solves`,
  `gradientFlow_eq_const_of_locallyLipschitz`,
  `gradientFlow_tendsto_grad_zero_of_isCompact_closure`,
  `gradientFlow_tendsto_of_isolated_omegaLimit`, `counterexample_theorem1_unbounded`.
* Frame invariance & Proposition 1 / division / witness: `rigidTransform`, `blockOrthogonal`,
  `systemForce_rigidTransform`, `hasDerivAt_rigidTransform_ode`, `forwardEuler_rigidTransform`,
  `backwardEuler_rigidTransform`, `centerOfGravity`, `forceAntisymMatrix`, `prop1_sum_coords_const`,
  `prop1_centerOfGravity_const`, `forwardEuler_centerOfGravity`, `backwardEuler_centerOfGravity`,
  `proliferationPotentialJump_eq`, `exists_paperProliferationJump_ne_exact`,
  `twoCell3D_cubic_witness`.

## Source correspondence

* `arXiv:2206.00339v3`, Section 2: ,
  (`relPos`, `relDist`, `relDir`, `unitDir3D`, `norm_unitDir3D`); ,
   (`IsCBMForce`, `cubicForce`, `cubicForce_isCBMForce`,
  `hasDerivAt_cubicForce_of_mem_Ioo`, `hasDerivAt_cubicForce_of_ge`); ,
   (`pairPotential`, `pairForce`, `pairForce_swap`, `norm_pairForce_of_ne`,
  `hasGradientAt_pairPotential_relDist`); , ,
   (`systemForce`, `systemPotential`, `paperPotential`,
  `hasGradientAt_systemPotential`, `exists_paperPotential_neg_gradient_ne_systemForce`);
  Theorem 1;  (`rigidTransform`, `blockOrthogonal`,
  `systemForce_rigidTransform`, `hasDerivAt_rigidTransform_ode`, `forwardEuler_rigidTransform`,
  `backwardEuler_rigidTransform`); Proposition 1 (, ,
  , , , `centerOfGravity`,
  `forceAntisymMatrix`, `prop1_sum_coords_const`, `prop1_centerOfGravity_const`);
  , ,  (`cbmForwardEulerStep`,
  `cbmForwardEulerStep_eq_forwardEulerStep`, `forwardEuler_centerOfGravity`,
  `backwardEuler_centerOfGravity`, `cbmForwardEulerStep_eq_self_of_zero`); ,
   (`proliferationPotentialJump_eq`, `exists_paperProliferationJump_ne_exact`).

## Formalization Notes

*  places `1/2` outside the combined sum over both free–free and
  free–stationary interactions, halving stationary forces when `N₀ > 0`
  (`exists_paperPotential_neg_gradient_ne_systemForce`); `systemPotential` restricts `1/2` to
  the free–free sum.
* Theorem 1 omits trajectory precompactness (and isolated-limit/Łojasiewicz hypotheses for
  pointwise convergence) and local Lipschitz uniqueness for equilibrium constancy;
  `counterexample_theorem1_unbounded` gives a smooth nonnegative potential on `ℝ` with unique
  critical point `0` and an unbounded trajectory diverging to `+∞`.
*  double-counts `G(r_{i,N+1})` under the `1/2` factor of
   (`exists_paperProliferationJump_ne_exact`).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2206_00339

/-! ### 1. Cell Coordinates and Projection Maps -/

section CellCoordinates
variable {N d : ℕ}
/-- Coordinate vector `x_i ∈ ℝ^d` of cell `i` in an `N`-cell configuration. -/
noncomputable def cellCoord (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ x (i, k))
theorem cellCoord_def (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    cellCoord x i = WithLp.toLp 2 (fun k : Fin d ↦ x (i, k)) := rfl
@[simp, grind =] theorem cellCoord_apply (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N)
    (k : Fin d) : cellCoord x i k = x (i, k) := rfl
@[simp, grind =] theorem cellCoord_zero (i : Fin N) :
    cellCoord (0 : EuclideanSpace ℝ (Fin N × Fin d)) i = 0 := by ext k; simp
@[simp, grind =] theorem cellCoord_add (x y : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    cellCoord (x + y) i = cellCoord x i + cellCoord y i := by ext k; simp
@[simp, grind =] theorem cellCoord_sub (x y : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    cellCoord (x - y) i = cellCoord x i - cellCoord y i := by ext k; simp
@[simp, grind =] theorem cellCoord_neg (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    cellCoord (-x) i = -cellCoord x i := by ext k; simp
@[simp, grind =] theorem cellCoord_smul (a : ℝ) (x : EuclideanSpace ℝ (Fin N × Fin d))
    (i : Fin N) : cellCoord (a • x) i = a • cellCoord x i := by ext k; simp
/-- Coordinate extraction `x ↦ x_i` as a continuous linear map. -/
noncomputable def cellCoordCLM (N d : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin N × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ cellCoord x i
      map_add' := fun x y ↦ cellCoord_add x y i
      map_smul' := fun a x ↦ cellCoord_smul a x i }
theorem cellCoordCLM_def (N d : ℕ) (i : Fin N) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    cellCoordCLM N d i x = cellCoord x i := rfl
@[simp, grind =] theorem cellCoordCLM_apply (N d : ℕ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : cellCoordCLM N d i x = cellCoord x i := rfl
/-- The Fréchet derivative of `x ↦ cellCoord x i` is `cellCoordCLM N d i`. -/
theorem hasFDerivAt_cellCoord (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    HasFDerivAt (fun z ↦ cellCoord z i) (cellCoordCLM N d i) x := (cellCoordCLM N d i).hasFDerivAt
private lemma inner_eq_sum_cellCoord (x y : EuclideanSpace ℝ (Fin N × Fin d)) :
    inner ℝ x y = ∑ i : Fin N, inner ℝ (cellCoord x i) (cellCoord y i) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type, cellCoord_apply]
end CellCoordinates

/-! ### 2. Relative Geometry and Spherical Directions -/

section RelativeGeometry
variable {d : ℕ}
/-- Relative position vector `r_{ij} = y - x` pointing from `x` to `y`. -/
noncomputable def relPos (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := y - x
theorem relPos_def (x y : EuclideanSpace ℝ (Fin d)) : relPos x y = y - x := rfl
@[simp, grind =] theorem relPos_self (x : EuclideanSpace ℝ (Fin d)) : relPos x x = 0 := sub_self x
theorem relPos_swap (x y : EuclideanSpace ℝ (Fin d)) : relPos y x = -relPos x y := by
  simp [relPos_def]
/-- Euclidean distance `r_{ij} = ‖y - x‖` between two cell centers. -/
noncomputable def relDist (x y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖relPos x y‖
theorem relDist_def (x y : EuclideanSpace ℝ (Fin d)) : relDist x y = ‖y - x‖ := rfl
@[simp, grind =] theorem relDist_self (x : EuclideanSpace ℝ (Fin d)) : relDist x x = 0 := by
  simp [relDist_def]
theorem relDist_nonneg (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ relDist x y := norm_nonneg _
theorem relDist_pos_of_ne {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) : 0 < relDist x y :=
  norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
theorem relDist_comm (x y : EuclideanSpace ℝ (Fin d)) : relDist x y = relDist y x := by
  simpa [relDist_def] using norm_sub_rev y x
/-- Unit direction vector `r̂_{ij} = r_{ij}⁻¹ • (y - x)` (totalized to `0` when `x = y`). -/
noncomputable def relDir (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (relDist x y)⁻¹ • relPos x y
theorem relDir_def (x y : EuclideanSpace ℝ (Fin d)) :
    relDir x y = (relDist x y)⁻¹ • relPos x y := rfl
@[simp, grind =] theorem relDir_self (x : EuclideanSpace ℝ (Fin d)) : relDir x x = 0 := by
  simp [relDir_def]
theorem relDir_swap (x y : EuclideanSpace ℝ (Fin d)) : relDir y x = -relDir x y := by
  rw [relDir_def, relDir_def, relDist_comm, relPos_swap, smul_neg]
/-- For distinct centers `x ≠ y`, the relative direction `relDir x y` has unit Euclidean norm. -/
theorem norm_relDir_of_ne {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) : ‖relDir x y‖ = 1 := by
  have hr : 0 < relDist x y := relDist_pos_of_ne hxy
  rw [relDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact inv_mul_cancel₀ hr.ne'
/-- Three-dimensional spherical unit direction `(cos θ cos φ, cos θ sin φ, sin θ)`. -/
noncomputable def unitDir3D (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, Real.sin θ]
theorem unitDir3D_def (θ φ : ℝ) : unitDir3D θ φ =
    WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, Real.sin θ] := rfl
@[simp, grind =] theorem unitDir3D_zero (θ φ : ℝ) :
    unitDir3D θ φ 0 = Real.cos θ * Real.cos φ := rfl
@[simp, grind =] theorem unitDir3D_one (θ φ : ℝ) :
    unitDir3D θ φ 1 = Real.cos θ * Real.sin φ := rfl
@[simp, grind =] theorem unitDir3D_two (θ φ : ℝ) : unitDir3D θ φ 2 = Real.sin θ := rfl
/-- Planar specialization `θ = 0`: `unitDir3D 0 φ = (cos φ, sin φ, 0)`. -/
theorem unitDir3D_planar (φ : ℝ) :
    unitDir3D 0 φ = WithLp.toLp 2 ![Real.cos φ, Real.sin φ, 0] := by
  ext k; fin_cases k <;> simp [unitDir3D_def]
/-- The spherical direction vector `unitDir3D θ φ` always has unit Euclidean norm. -/
theorem norm_unitDir3D (θ φ : ℝ) : ‖unitDir3D θ φ‖ = 1 := by
  have hsq : ‖unitDir3D θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, unitDir3D_zero, unitDir3D_one,
      unitDir3D_two]
    nlinarith [Real.cos_sq_add_sin_sq φ, Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (unitDir3D θ φ)]
end RelativeGeometry

/-! ### 3. Pairwise Force Law and Cubic Force Model -/

section ForceLaw
/-- Admissibility predicate for a CBM pairwise force strength `g : ℝ → ℝ` with rest length
`s > 0` and cutoff `rA > s`. -/
def IsCBMForce (g : ℝ → ℝ) (s rA : ℝ) : Prop :=
  ContinuousOn g (Ici 0) ∧ 0 < s ∧ s < rA ∧
    (∀ r ∈ Icc 0 s, g r ≤ 0) ∧ (∀ r ∈ Ioo s rA, 0 < g r) ∧ (∀ r, rA ≤ r → g r = 0)
theorem isCBMForce_def (g : ℝ → ℝ) (s rA : ℝ) : IsCBMForce g s rA ↔
    ContinuousOn g (Ici 0) ∧ 0 < s ∧ s < rA ∧
      (∀ r ∈ Icc 0 s, g r ≤ 0) ∧ (∀ r ∈ Ioo s rA, 0 < g r) ∧ (∀ r, rA ≤ r → g r = 0) :=
  Iff.rfl
@[simp, grind =] theorem isCBMForce_iff (g : ℝ → ℝ) (s rA : ℝ) : IsCBMForce g s rA ↔
    ContinuousOn g (Ici 0) ∧ 0 < s ∧ s < rA ∧
      (∀ r ∈ Icc 0 s, g r ≤ 0) ∧ (∀ r ∈ Ioo s rA, 0 < g r) ∧ (∀ r, rA ≤ r → g r = 0) :=
  Iff.rfl
/-- Any admissible CBM force vanishes at the rest length `s`. -/
theorem IsCBMForce.apply_rest_eq_zero {g : ℝ → ℝ} {s rA : ℝ} (hg : IsCBMForce g s rA) :
    g s = 0 := by
  obtain ⟨hcont, hs, hsrA, hle, hpos, _⟩ := hg
  have hct : ContinuousWithinAt g (Ioo s rA) s :=
    (hcont s hs.le).mono fun r hr ↦ hs.le.trans hr.1.le
  have hne : (𝓝[Ioo s rA] s).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hsrA]; infer_instance
  exact le_antisymm (hle s ⟨hs.le, le_rfl⟩)
    (ge_of_tendsto hct (eventually_nhdsWithin_of_forall fun r hr ↦ (hpos r hr).le))
/-- Cubic pairwise interaction force `g^{\mathrm{cubic}}(r) = μ (r - r_A)^2 (r - s)` for
`0 ≤ r ≤ r_A` and `0` otherwise. -/
noncomputable def cubicForce (μ s rA r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ rA then μ * (r - rA) ^ 2 * (r - s) else 0
theorem cubicForce_def (μ s rA r : ℝ) :
    cubicForce μ s rA r = if 0 ≤ r ∧ r ≤ rA then μ * (r - rA) ^ 2 * (r - s) else 0 := rfl
@[simp, grind =] theorem cubicForce_of_mem_Icc {μ s rA r : ℝ} (hr0 : 0 ≤ r) (hrA : r ≤ rA) :
    cubicForce μ s rA r = μ * (r - rA) ^ 2 * (r - s) := by simp [cubicForce_def, hr0, hrA]
@[simp, grind =] theorem cubicForce_of_ge {μ s rA r : ℝ} (hrA : rA ≤ r) :
    cubicForce μ s rA r = 0 := by
  by_cases h : 0 ≤ r ∧ r ≤ rA
  · simp [cubicForce_def, le_antisymm h.2 hrA]
  · simp [cubicForce_def, h]
/-- The cubic force law is an admissible CBM force whenever `0 < μ`, `0 < s`, and `s < rA`. -/
theorem cubicForce_isCBMForce {μ s rA : ℝ} (hμ : 0 < μ) (hs : 0 < s) (hsrA : s < rA) :
    IsCBMForce (cubicForce μ s rA) s rA := by
  refine ⟨fun r hr ↦ ?_, hs, hsrA, ?_, ?_, fun r hr ↦ cubicForce_of_ge hr⟩
  · by_cases hlt : r < rA
    · have hEq : cubicForce μ s rA =ᶠ[𝓝[Ici 0] r] fun ρ ↦ μ * (ρ - rA) ^ 2 * (ρ - s) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with ρ hρlt hρ0
        exact cubicForce_of_mem_Icc hρ0 hρlt.le
      exact (((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).mul
        (continuous_id.sub continuous_const)).continuousWithinAt).congr_of_eventuallyEq hEq
        (cubicForce_of_mem_Icc hr hlt.le)
    · by_cases hgt : rA < r
      · exact continuousWithinAt_const.congr_of_eventuallyEq (by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with ρ hρ
          exact cubicForce_of_ge hρ.le) (cubicForce_of_ge hgt.le)
      · have hrEq : r = rA := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [hrEq, ContinuousWithinAt, cubicForce_of_ge le_rfl]
        have hcts : Continuous fun ρ : ℝ ↦ μ * (ρ - rA) ^ 2 * (ρ - s) :=
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).mul
            (continuous_id.sub continuous_const)
        have hpoly : Tendsto (fun ρ : ℝ ↦ μ * (ρ - rA) ^ 2 * (ρ - s)) (𝓝[Ici 0] rA) (𝓝 0) := by
          have h0 : μ * (rA - rA) ^ 2 * (rA - s) = 0 := by ring
          exact h0 ▸ hcts.continuousWithinAt (s := Ici 0) (x := rA)
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        filter_upwards [Metric.tendsto_nhds.mp hpoly ε hε] with ρ hρ
        by_cases hρA : ρ ≤ rA
        · by_cases hρ0 : 0 ≤ ρ
          · rwa [cubicForce_of_mem_Icc hρ0 hρA]
          · simp [cubicForce_def, hρ0, hε]
        · simpa [cubicForce_of_ge (not_le.mp hρA).le] using hε
  · intro r hr; rw [cubicForce_of_mem_Icc hr.1 (hr.2.trans hsrA.le)]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hμ.le (sq_nonneg _)) (sub_nonpos.mpr hr.2)
  · intro r hr; rw [cubicForce_of_mem_Icc (hs.le.trans hr.1.le) hr.2.le]
    exact mul_pos (mul_pos hμ (sq_pos_of_ne_zero (sub_ne_zero.mpr hr.2.ne))) (sub_pos.mpr hr.1)
/-- Derivative of `cubicForce μ s rA` on `(0, rA)`. -/
theorem hasDerivAt_cubicForce_of_mem_Ioo {μ s rA r : ℝ} (hr : r ∈ Ioo 0 rA) :
    HasDerivAt (cubicForce μ s rA) (μ * (r - rA) * (3 * r - rA - 2 * s)) r := by
  have h1 : HasDerivAt (fun ρ : ℝ ↦ (ρ - rA) ^ 2) (2 * (r - rA)) r := by
    simpa using ((hasDerivAt_id r).sub_const rA).fun_pow 2
  have h2 : HasDerivAt (fun ρ : ℝ ↦ ρ - s) 1 r := (hasDerivAt_id r).sub_const s
  refine ((h1.const_mul μ).mul h2).congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr] with ρ hρ; exact cubicForce_of_mem_Icc hρ.1.le hρ.2.le
/-- Derivative of `cubicForce μ s rA` on `[rA, ∞)` is `0`, including at `r = rA`. -/
theorem hasDerivAt_cubicForce_of_ge {μ s rA r : ℝ} (hrA_pos : 0 < rA) (hr : rA ≤ r) :
    HasDerivAt (cubicForce μ s rA) 0 r := by
  rcases hr.eq_or_lt with rfl | hgt
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    set M : ℝ := |μ| * (|rA - s| + 1) + 1; have hM : 0 < M := by positivity
    filter_upwards [Metric.ball_mem_nhds rA
      (lt_min zero_lt_one (lt_min (div_pos hc hM) hrA_pos))] with ρ hρ
    rw [Metric.mem_ball, Real.dist_eq] at hρ
    have hρ1 : |ρ - rA| < 1 := hρ.trans_le (min_le_left _ _)
    have hρc : |ρ - rA| < c / M := hρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hρ0 : 0 < ρ := by
      linarith [(abs_lt.mp (hρ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).1]
    simp only [cubicForce_of_ge le_rfl, sub_zero, smul_zero, Real.norm_eq_abs]
    by_cases hρle : ρ ≤ rA
    · rw [cubicForce_of_mem_Icc hρ0.le hρle, abs_mul, abs_mul, abs_pow, sq]
      have hρs : |ρ - s| ≤ |rA - s| + 1 := by
        rw [show ρ - s = (ρ - rA) + (rA - s) by ring]; linarith [abs_add_le (ρ - rA) (rA - s)]
      have hμle : |μ| * |ρ - s| ≤ M := by
        linarith [mul_le_mul_of_nonneg_left hρs (abs_nonneg μ)]
      have hMρ : M * |ρ - rA| ≤ c := by
        have := mul_le_mul_of_nonneg_left hρc.le hM.le; rwa [mul_div_cancel₀ _ hM.ne'] at this
      have hmul1 : |μ| * (|ρ - rA| * |ρ - rA|) * |ρ - s| ≤ M * |ρ - rA| * |ρ - rA| := by
        nlinarith [abs_nonneg (ρ - rA), sq_nonneg |ρ - rA|]
      nlinarith [abs_nonneg (ρ - rA)]
    · rw [cubicForce_of_ge (not_le.mp hρle).le, abs_zero]; exact mul_nonneg hc.le (abs_nonneg _)
  · refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with ρ hρ; exact cubicForce_of_ge hρ.le
end ForceLaw

/-! ### 4. Pairwise Potential, Pairwise Force, and Gradient Relation -/

section PairwisePotential
variable {d : ℕ}

/-- Pairwise interaction potential `G(r) = ∫_s^r g(ρ) dρ`. -/
noncomputable def pairPotential (g : ℝ → ℝ) (s r : ℝ) : ℝ := ∫ ρ in s..r, g ρ
theorem pairPotential_def (g : ℝ → ℝ) (s r : ℝ) : pairPotential g s r = ∫ ρ in s..r, g ρ := rfl
@[simp, grind =] theorem pairPotential_self_eq_zero (g : ℝ → ℝ) (s : ℝ) :
    pairPotential g s s = 0 := by simp [pairPotential_def]

private lemma intervalIntegrable_of_continuousOn_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable g MeasureTheory.volume a b :=
  (hg.mono fun ρ hρ ↦ by rw [uIcc_of_le hab] at hρ; exact ha.trans hρ.1).intervalIntegrable

/-- For `0 ≤ r ≤ s`, `G(r) = -∫_r^s g(ρ) dρ ≥ 0` for any admissible CBM force `g`. -/
theorem pairPotential_eq_neg_integral_of_le {g : ℝ → ℝ} {s rA r : ℝ}
    (hg : IsCBMForce g s rA) (hr0 : 0 ≤ r) (hrs : r ≤ s) :
    pairPotential g s r = -(∫ ρ in r..s, g ρ) ∧ 0 ≤ pairPotential g s r := by
  obtain ⟨hcont, _, _, hle, _, _⟩ := hg
  have heq : pairPotential g s r = -(∫ ρ in r..s, g ρ) := by
    rw [pairPotential_def, intervalIntegral.integral_symm]
  refine ⟨heq, ?_⟩; rw [heq, neg_nonneg]
  simpa using intervalIntegral.integral_mono_on hrs
    (intervalIntegrable_of_continuousOn_Ici hcont hr0 hrs) intervalIntegrable_const
    fun ρ hρ ↦ hle ρ ⟨hr0.trans hρ.1, hρ.2⟩

/-- For `s < r`, `pairPotential g s r > 0` for any admissible CBM force. -/
theorem pairPotential_pos_of_gt {g : ℝ → ℝ} {s rA r : ℝ}
    (hg : IsCBMForce g s rA) (hsr : s < r) : 0 < pairPotential g s r := by
  obtain ⟨hcont, hs, hsrA, hle, hpos, hzero⟩ := hg
  set b : ℝ := min r rA
  have hsb : s < b := lt_min hsr hsrA; have hbr : b ≤ r := min_le_left _ _
  have hbrA : b ≤ rA := min_le_right _ _
  have hint1 := intervalIntegrable_of_continuousOn_Ici hcont hs.le hsb.le
  have hint2 := intervalIntegrable_of_continuousOn_Ici hcont (hs.le.trans hsb.le) hbr
  have hpart : pairPotential g s r = (∫ ρ in s..b, g ρ) + ∫ ρ in b..r, g ρ := by
    rw [pairPotential_def, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI2 : 0 ≤ ∫ ρ in b..r, g ρ := by
    simpa using intervalIntegral.integral_mono_on hbr intervalIntegrable_const hint2 fun ρ hρ ↦
      if hlt : ρ < rA then (hpos ρ ⟨hsb.trans_le hρ.1, hlt⟩).le
      else (hzero ρ (not_lt.mp hlt)).ge
  set m : ℝ := (s + b) / 2
  have hm_mem : m ∈ Ioo s b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hgm_pos : 0 < g m := hpos m ⟨hm_mem.1, hm_mem.2.trans_le hbrA⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((hcont m (hs.le.trans hm_mem.1.le)).continuousAt (Ici_mem_nhds (hs.trans hm_mem.1)))
    (g m / 2) (half_pos hgm_pos)
  set η : ℝ := min (δ / 2) ((b - s) / 4)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by linarith)
  have hη_bs : η ≤ (b - s) / 4 := min_le_right _ _
  have hsub1 : s ≤ m - η := by dsimp [m]; linarith
  have hsub_mid : m - η ≤ m + η := by linarith
  have hsub2 : m + η ≤ b := by dsimp [m]; linarith
  have h12 := intervalIntegrable_of_continuousOn_Ici hcont hs.le hsub1
  have h23 := intervalIntegrable_of_continuousOn_Ici hcont (hs.le.trans hsub1) hsub_mid
  have h34 := intervalIntegrable_of_continuousOn_Ici hcont
    (hs.le.trans (hsub1.trans hsub_mid)) hsub2
  have hsplit : ∫ ρ in s..b, g ρ =
      (∫ ρ in s..(m - η), g ρ) + (∫ ρ in (m - η)..(m + η), g ρ) + ∫ ρ in (m + η)..b, g ρ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals h12 h23
    have h2 := intervalIntegral.integral_add_adjacent_intervals (h12.trans h23) h34; linarith
  have hrest_zero : g s = 0 := IsCBMForce.apply_rest_eq_zero ⟨hcont, hs, hsrA, hle, hpos, hzero⟩
  have hnn1 : 0 ≤ ∫ ρ in s..(m - η), g ρ := by
    have h0 := intervalIntegral.integral_mono_on hsub1 intervalIntegrable_const h12 fun ρ hρ ↦ by
      rcases hρ.1.eq_or_lt with rfl | hgt
      · rw [hrest_zero]
      · have hltb : ρ < b := hρ.2.trans_lt (by linarith [hη_pos, hm_mem.2])
        exact (hpos ρ ⟨hgt, hltb.trans_le hbrA⟩).le
    simpa using h0
  have hnn3 : 0 ≤ ∫ ρ in (m + η)..b, g ρ := by
    have h0 := intervalIntegral.integral_mono_on hsub2 intervalIntegrable_const h34 fun ρ hρ ↦
      if hlt : ρ < rA then (hpos ρ ⟨by linarith [hsub1, hsub_mid, hρ.1], hlt⟩).le
      else (hzero ρ (not_lt.mp hlt)).ge
    simpa using h0
  have hmid : (g m / 2) * (2 * η) ≤ ∫ ρ in (m - η)..(m + η), g ρ := by
    have hge := intervalIntegral.integral_mono_on hsub_mid intervalIntegrable_const h23
      fun ρ hρ ↦ show g m / 2 ≤ g ρ by
        have hdist : dist ρ m < δ := by
          rw [Real.dist_eq, abs_lt]
          have hηδ : η ≤ δ / 2 := min_le_left _ _; constructor <;> linarith [hρ.1, hρ.2]
        have hgm := hδ hdist; rw [Real.dist_eq, abs_lt] at hgm; linarith [hgm.1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge; linarith
  have hpos_prod : 0 < (g m / 2) * (2 * η) := by positivity
  linarith

/-- Nonnegativity of `pairPotential g s r` for all `r ≥ 0`. -/
theorem pairPotential_nonneg {g : ℝ → ℝ} {s rA r : ℝ} (hg : IsCBMForce g s rA) (hr0 : 0 ≤ r) :
    0 ≤ pairPotential g s r := by
  rcases le_or_gt r s with hrs | hsr
  · exact (pairPotential_eq_neg_integral_of_le hg hr0 hrs).2
  · exact (pairPotential_pos_of_gt hg hsr).le

/-- Beyond `rA`, `pairPotential g s r` equals `pairPotential g s rA`. -/
theorem pairPotential_eq_const_of_ge_rA {g : ℝ → ℝ} {s rA r : ℝ}
    (hg : IsCBMForce g s rA) (hr : rA ≤ r) : pairPotential g s r = pairPotential g s rA := by
  obtain ⟨hcont, hs, hsrA, _, _, hzero⟩ := hg
  have h1 : IntervalIntegrable g MeasureTheory.volume s rA :=
    (hcont.mono fun ρ hρ ↦ by
      rw [uIcc_of_le hsrA.le] at hρ; exact hs.le.trans hρ.1).intervalIntegrable
  have h2 : IntervalIntegrable g MeasureTheory.volume rA r :=
    (hcont.mono fun ρ hρ ↦ by
      rw [uIcc_of_le hr] at hρ; exact (hs.le.trans hsrA.le).trans hρ.1).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [pairPotential_def, pairPotential_def, ← hadd]
  have hzero_int : ∫ ρ in rA..r, g ρ = 0 := by
    have heq := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := rA) (b := r)
      (f := g) (g := fun _ ↦ (0 : ℝ)) fun ρ hρ ↦ by
        rw [uIcc_of_le hr] at hρ; exact hzero ρ hρ.1
    rw [heq]; simp
  rw [hzero_int, add_zero]

/-- Fundamental Theorem of Calculus for `pairPotential`: for `r > 0`, `G'(r) = g(r)`. -/
theorem hasDerivAt_pairPotential {g : ℝ → ℝ} {s r : ℝ}
    (hcont : ContinuousOn g (Ici 0)) (hs : 0 ≤ s) (hr : 0 < r) :
    HasDerivAt (pairPotential g s) (g r) r := by
  have hint : IntervalIntegrable g MeasureTheory.volume s r :=
    (hcont.mono fun ρ hρ ↦ by
      rcases le_total s r with hsr | hrs
      · rw [uIcc_of_le hsr] at hρ; exact hs.trans hρ.1
      · rw [uIcc_of_ge hrs] at hρ; exact hr.le.trans hρ.1).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcont.mono fun _ h ↦ h.le) r hr)
    ((hcont r hr.le).continuousAt (Ici_mem_nhds hr))

/-- Pairwise force `f_{ij} = g(r_{ij}) • r̂_{ij}` exerted on cell `i` at `x` by cell `j` at `y`. -/
noncomputable def pairForce (g : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := g (relDist x y) • relDir x y
theorem pairForce_def (g : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    pairForce g x y = g (relDist x y) • relDir x y := rfl
@[simp, grind =] theorem pairForce_self (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pairForce g x x = 0 := by simp [pairForce_def]
theorem pairForce_swap (g : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    pairForce g y x = -pairForce g x y := by
  rw [pairForce_def, pairForce_def, relDist_comm, relDir_swap, smul_neg]
theorem norm_pairForce_of_ne (g : ℝ → ℝ) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ‖pairForce g x y‖ = |g (relDist x y)| := by
  rw [pairForce_def, norm_smul, norm_relDir_of_ne hxy, mul_one, Real.norm_eq_abs]

/-- Gradient identity for a single pair potential: for `x ≠ y`, `∇_x G(‖y - x‖) = -f_{ij}(x, y)`. -/
theorem hasGradientAt_pairPotential_relDist {g : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousOn g (Ici 0)) (hs : 0 ≤ s)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    HasGradientAt (fun z ↦ pairPotential g s (relDist z y)) (-pairForce g x y) x := by
  have hG : HasDerivAt (pairPotential g s) (g (relDist x y)) (relDist x y) :=
    hasDerivAt_pairPotential hcont hs (relDist_pos_of_ne hxy)
  have haff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ y - z)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    ((hasFDerivAt_const y x).sub (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖y - z‖)
      ((‖y - x‖⁻¹ • innerSL ℝ (y - x)).comp (-ContinuousLinearMap.id ℝ _)) x :=
    (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hxy.symm)).comp x haff
  have hdist : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ relDist z y) (-relDir x y) x := by
    rw [hasGradientAt_iff_hasFDerivAt]; refine hnorm.congr_fderiv ?_; ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, smul_apply, innerSL_apply_apply, relDir_def,
      relDist_def, relPos_def, inner_neg_left, inner_neg_right, real_inner_smul_left, smul_eq_mul]
    ring
  have hcomp : HasGradientAt ((pairPotential g s) ∘ fun z ↦ relDist z y)
      (g (relDist x y) • (-relDir x y)) x :=
    HasDerivAt.comp_hasGradientAt (g := fun z ↦ relDist z y) hG hdist
  simpa [Function.comp_def, pairForce_def, smul_neg] using hcomp

end PairwisePotential

/-! ### 5. System Force, System Potential, and Gradient Identity -/

section SystemPotential
variable {N N₀ d : ℕ}
/-- Total force `F(x)` on all `N` free cells in the presence of `N₀` stationary cells `x₀`. -/
noncomputable def systemForce (g : ℝ → ℝ) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 fun p : Fin N × Fin d ↦
    ((∑ j ∈ Finset.univ.erase p.1, pairForce g (cellCoord x p.1) (cellCoord x j)) +
      ∑ m : Fin N₀, pairForce g (cellCoord x p.1) (x₀ m)) p.2
theorem systemForce_def (g : ℝ → ℝ) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : systemForce g x₀ x =
      WithLp.toLp 2 fun p : Fin N × Fin d ↦
        ((∑ j ∈ Finset.univ.erase p.1, pairForce g (cellCoord x p.1) (cellCoord x j)) +
          ∑ m : Fin N₀, pairForce g (cellCoord x p.1) (x₀ m)) p.2 := rfl
@[simp, grind =] theorem cellCoord_systemForce (g : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    cellCoord (systemForce g x₀ x) i =
      (∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord x i) (cellCoord x j)) +
        ∑ m : Fin N₀, pairForce g (cellCoord x i) (x₀ m) := by
  ext k; simp [cellCoord_apply, systemForce_def]
/-- Exact total interaction potential `V(x)` whose negative gradient equals `systemForce g x₀ x`. -/
noncomputable def systemPotential (g : ℝ → ℝ) (s : ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      pairPotential g s (relDist (cellCoord x i) (cellCoord x j))) +
    ∑ i : Fin N, ∑ m : Fin N₀, pairPotential g s (relDist (cellCoord x i) (x₀ m))
theorem systemPotential_def (g : ℝ → ℝ) (s : ℝ) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : systemPotential g s x₀ x =
      (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          pairPotential g s (relDist (cellCoord x i) (cellCoord x j))) +
        ∑ i : Fin N, ∑ m : Fin N₀, pairPotential g s (relDist (cellCoord x i) (x₀ m)) := rfl
/-- Nonnegativity of `systemPotential` for any admissible CBM force. -/
theorem systemPotential_nonneg {g : ℝ → ℝ} {s rA : ℝ} (hg : IsCBMForce g s rA)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    0 ≤ systemPotential g s x₀ x := by
  rw [systemPotential_def]
  have h1 : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      pairPotential g s (relDist (cellCoord x i) (cellCoord x j)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      pairPotential_nonneg hg (relDist_nonneg _ _)
  have h2 : 0 ≤ ∑ i : Fin N, ∑ m : Fin N₀, pairPotential g s (relDist (cellCoord x i) (x₀ m)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      pairPotential_nonneg hg (relDist_nonneg _ _)
  linarith
private lemma hasFDerivAt_pairPotential_freePair {g : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousOn g (Ici 0)) (hs : 0 ≤ s)
    {x : EuclideanSpace ℝ (Fin N × Fin d)} {i j : Fin N} (hij : cellCoord x i ≠ cellCoord x j) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N × Fin d) ↦
        pairPotential g s (relDist (cellCoord z i) (cellCoord z j)))
      (-(innerSL ℝ (pairForce g (cellCoord x i) (cellCoord x j))).comp (cellCoordCLM N d i) +
        (innerSL ℝ (pairForce g (cellCoord x i) (cellCoord x j))).comp (cellCoordCLM N d j)) x := by
  have hG := hasDerivAt_pairPotential hcont hs (relDist_pos_of_ne hij)
  have hnorm := (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hij.symm)).comp x
    ((hasFDerivAt_cellCoord x j).sub (hasFDerivAt_cellCoord x i))
  refine (hG.comp_hasFDerivAt x hnorm).congr_fderiv ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, add_apply, neg_apply,
    cellCoordCLM_apply, innerSL_apply_apply, smul_eq_mul, pairForce_def, relDir_def, relDist_def,
    relPos_def, real_inner_smul_left, inner_sub_right]; ring
private lemma hasFDerivAt_pairPotential_fixedPair {g : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousOn g (Ici 0)) (hs : 0 ≤ s)
    {x : EuclideanSpace ℝ (Fin N × Fin d)} {i : Fin N} {y : EuclideanSpace ℝ (Fin d)}
    (hxy : cellCoord x i ≠ y) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N × Fin d) ↦
        pairPotential g s (relDist (cellCoord z i) y))
      (-(innerSL ℝ (pairForce g (cellCoord x i) y)).comp (cellCoordCLM N d i)) x := by
  refine (((hasGradientAt_pairPotential_relDist hcont hs hxy).hasFDerivAt).comp x
    (hasFDerivAt_cellCoord x i)).congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, InnerProductSpace.toDual_apply_apply,
    cellCoordCLM_apply, innerSL_apply_apply, inner_neg_left]
/-- Exact gradient relation `∇ V(x) = -F(x)` for `systemPotential` at distinct cell centers. -/
theorem hasGradientAt_systemPotential {g : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousOn g (Ici 0)) (hs : 0 ≤ s)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hfree : ∀ i j : Fin N, i ≠ j → cellCoord x i ≠ cellCoord x j)
    (hfixed : ∀ (i : Fin N) (m : Fin N₀), cellCoord x i ≠ x₀ m) :
    HasGradientAt (systemPotential g s x₀) (-systemForce g x₀ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfree_deriv : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin N × Fin d) ↦
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          pairPotential g s (relDist (cellCoord z i) (cellCoord z j)))
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (-(innerSL ℝ (pairForce g (cellCoord x i) (cellCoord x j))).comp (cellCoordCLM N d i) +
          (innerSL ℝ (pairForce g (cellCoord x i) (cellCoord x j))).comp (cellCoordCLM N d j)))
      x := HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j hj ↦
        hasFDerivAt_pairPotential_freePair hcont hs (hfree i j (Finset.ne_of_mem_erase hj).symm)
  have hfixed_deriv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N × Fin d) ↦
        ∑ i : Fin N, ∑ m : Fin N₀, pairPotential g s (relDist (cellCoord z i) (x₀ m)))
      (∑ i : Fin N, ∑ m : Fin N₀,
        -(innerSL ℝ (pairForce g (cellCoord x i) (x₀ m))).comp (cellCoordCLM N d i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun m _ ↦
      hasFDerivAt_pairPotential_fixedPair hcont hs (hfixed i m)
  refine ((hfree_deriv.const_mul (1 / 2 : ℝ)).add hfixed_deriv).congr_fderiv ?_; ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_eq_sum_cellCoord,
    cellCoord_systemForce, inner_add_left, sum_inner, add_apply, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, neg_apply, ContinuousLinearMap.comp_apply, cellCoordCLM_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        inner ℝ (pairForce g (cellCoord x i) (cellCoord x j)) (cellCoord v j)) =
      -(∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        inner ℝ (pairForce g (cellCoord x i) (cellCoord x j)) (cellCoord v i)) := by
    have h1 : ∀ i : Fin N, (∑ j ∈ Finset.univ.erase i,
          inner ℝ (pairForce g (cellCoord x i) (cellCoord x j)) (cellCoord v j)) =
        ∑ j : Fin N, inner ℝ (pairForce g (cellCoord x i) (cellCoord x j)) (cellCoord v j) :=
      fun i ↦ by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pairForce_self,
        inner_zero_left, zero_add]
    have h2 : ∀ i : Fin N, (∑ j ∈ Finset.univ.erase i,
          inner ℝ (pairForce g (cellCoord x i) (cellCoord x j)) (cellCoord v i)) =
        ∑ j : Fin N, inner ℝ (pairForce g (cellCoord x i) (cellCoord x j)) (cellCoord v i) :=
      fun i ↦ by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pairForce_self,
        inner_zero_left, zero_add]
    simp_rw [h1, h2]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pairForce_swap, inner_neg_left]
  simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; rw [hswap]; ring
/-- Pairwise-sum potential placing `1 / 2` outside both free-free and free-fixed sums. -/
noncomputable def paperPotential (g : ℝ → ℝ) (s : ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      pairPotential g s (relDist (cellCoord x i) (cellCoord x j))) +
    ∑ i : Fin N, ∑ m : Fin N₀, pairPotential g s (relDist (cellCoord x i) (x₀ m)))
theorem paperPotential_def (g : ℝ → ℝ) (s : ℝ) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    paperPotential g s x₀ x = (1 / 2 : ℝ) * ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        pairPotential g s (relDist (cellCoord x i) (cellCoord x j))) +
      ∑ i : Fin N, ∑ m : Fin N₀, pairPotential g s (relDist (cellCoord x i) (x₀ m))) := rfl
/-- When `N₀ = 0`, `paperPotential` coincides with `systemPotential`. -/
theorem paperPotential_eq_systemPotential_of_zero (g : ℝ → ℝ) (s : ℝ)
    (x₀ : Fin 0 → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    paperPotential g s x₀ x = systemPotential g s x₀ x := by
  simp [paperPotential_def, systemPotential_def]
/-- Counterexample (`N = 1`, `N₀ = 1`, `d = 1`, `μ = 5.7`, `s = 1`, `r_A = 1.5`, `x_1 = 0.3`,
`x_0 = 0`) showing `-∇(paperPotential) ≠ systemForce` when `N₀ > 0`. -/
theorem exists_paperPotential_neg_gradient_ne_systemForce :
    let g := cubicForce (57 / 10) 1 (3 / 2)
    let x₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 1 × Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 / 10 : ℝ))
    HasGradientAt (paperPotential g 1 x₀) (-((1 / 2 : ℝ) • systemForce g x₀ x)) x ∧
      -((1 / 2 : ℝ) • systemForce g x₀ x) ≠ -systemForce g x₀ x := by
  intro g x₀ x
  have hg : IsCBMForce g 1 (3 / 2) :=
    cubicForce_isCBMForce (by norm_num) (by norm_num) (by norm_num)
  have hfixed : ∀ (i : Fin 1) (m : Fin 1), cellCoord x i ≠ x₀ m := fun i m h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x, x₀, cellCoord_apply] at h0
  have hpot_eq : paperPotential g 1 x₀ =
      fun z : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦ (1 / 2 : ℝ) * systemPotential g 1 x₀ z := by
    ext z; simp [paperPotential_def, systemPotential_def]
  have hsys := hasGradientAt_systemPotential hg.1 (by norm_num : (0 : ℝ) ≤ 1) x₀
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) hfixed
  have hgrad : HasGradientAt (paperPotential g 1 x₀) (-((1 / 2 : ℝ) • systemForce g x₀ x)) x := by
    rw [hpot_eq, hasGradientAt_iff_hasFDerivAt]
    refine (hsys.hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  refine ⟨hgrad, fun heq ↦ ?_⟩
  have hsf : systemForce g x₀ x = 0 := by
    have h1 : (1 / 2 : ℝ) • systemForce g x₀ x = systemForce g x₀ x := neg_inj.mp heq
    have hsub : (1 / 2 : ℝ) • systemForce g x₀ x - (1 : ℝ) • systemForce g x₀ x = 0 := by
      simpa [one_smul] using sub_eq_zero.mpr h1
    rw [← sub_smul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hsub
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦ v (0, 0)) hsf
  have hdist : relDist (cellCoord x 0) (x₀ 0) = 3 / 10 := by
    have hsq : relDist (cellCoord x 0) (x₀ 0) ^ 2 = (3 / 10 : ℝ) ^ 2 := by
      rw [relDist_def, EuclideanSpace.norm_sq_eq]
      simp only [x, x₀, cellCoord_apply, PiLp.sub_apply, PiLp.zero_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [relDist_nonneg (cellCoord x 0) (x₀ 0)]
  have hgval : g (3 / 10) ≠ 0 := by
    dsimp [g]; rw [cubicForce_of_mem_Icc (by norm_num) (by norm_num)]; norm_num
  have hcoord : (systemForce g x₀ x) (0, 0) = -g (3 / 10) := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (cellCoord_systemForce g x₀ x 0)
    simp only [cellCoord_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, zero_add, Finset.sum_singleton, pairForce_def, relDir_def, hdist,
      PiLp.smul_apply, smul_eq_mul, relPos_def, PiLp.sub_apply] at hc
    have hdiff : (x₀ 0).ofLp 0 - x.ofLp (0, 0) = -(3 / 10 : ℝ) := by simp [x, x₀]
    rw [hdiff] at hc; linarith
  rw [hcoord] at hval; simp only [PiLp.zero_apply, neg_eq_zero] at hval; exact hgval hval
end SystemPotential

/-! ### 6. Gradient-System Dynamics (Theorem 1, Repairs, and Counterexample) -/

section GradientDynamics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Along any solution `x' = -∇V(x)` of a gradient system, `d/dt (V (x t)) = -‖∇V(x t)‖²`. -/
theorem gradientFlow_hasDerivAt_potential {V : E → ℝ} {gradV : E → E} {x : ℝ → E}
    (hgrad : ∀ t ≥ 0, HasGradientAt V (gradV (x t)) (x t))
    (hx : ∀ t ≥ 0, HasDerivAt x (-gradV (x t)) t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (V ∘ x) (-‖gradV (x t)‖ ^ 2) t := by
  have hcomp : HasDerivAt (V ∘ x) (inner ℝ (gradV (x t)) (-gradV (x t))) t := by
    simpa [InnerProductSpace.toDual_apply_apply] using
      (hgrad t ht).hasFDerivAt.comp_hasDerivAt t (hx t ht)
  simpa [inner_neg_right, real_inner_self_eq_norm_sq] using hcomp

/-- Strict decay of `V ∘ x` at any non-equilibrium point (`gradV (x t) ≠ 0`). -/
theorem gradientFlow_deriv_potential_neg {V : E → ℝ} {gradV : E → E} {x : ℝ → E}
    (hgrad : ∀ t ≥ 0, HasGradientAt V (gradV (x t)) (x t))
    (hx : ∀ t ≥ 0, HasDerivAt x (-gradV (x t)) t) {t : ℝ} (ht : 0 ≤ t) (hne : gradV (x t) ≠ 0) :
    deriv (V ∘ x) t < 0 := by
  rw [(gradientFlow_hasDerivAt_potential hgrad hx ht).deriv]
  exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- The potential `V ∘ x` is antitone on `[0, ∞)` along any gradient-flow trajectory. -/
theorem gradientFlow_antitoneOn_potential {V : E → ℝ} {gradV : E → E} {x : ℝ → E}
    (hgrad : ∀ t ≥ 0, HasGradientAt V (gradV (x t)) (x t))
    (hx : ∀ t ≥ 0, HasDerivAt x (-gradV (x t)) t) :
    AntitoneOn (V ∘ x) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht ↦ (gradientFlow_hasDerivAt_potential hgrad hx ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (gradientFlow_hasDerivAt_potential hgrad hx
      (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  rw [(gradientFlow_hasDerivAt_potential hgrad hx (interior_subset ht)).deriv]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- If `V ∘ x` is bounded below by `V_min` on `[0, ∞)`, `V (x t)` converges to `V_inf ≥ V_min`. -/
theorem gradientFlow_tendsto_potential {V : E → ℝ} {gradV : E → E} {x : ℝ → E} {V_min : ℝ}
    (hgrad : ∀ t ≥ 0, HasGradientAt V (gradV (x t)) (x t))
    (hx : ∀ t ≥ 0, HasDerivAt x (-gradV (x t)) t)
    (hmin : ∀ t ≥ 0, V_min ≤ V (x t)) : ∃ V_inf ≥ V_min, Tendsto (V ∘ x) atTop (𝓝 V_inf) := by
  have hanti := gradientFlow_antitoneOn_potential hgrad hx
  have hbdd : BddBelow ((V ∘ x) '' Ici 0) := ⟨V_min, by rintro _ ⟨t, ht, rfl⟩; exact hmin t ht⟩
  have hne : ((V ∘ x) '' Ici 0).Nonempty := ⟨V (x 0), 0, le_rfl, rfl⟩
  refine ⟨sInf ((V ∘ x) '' Ici 0), le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hmin t ht),
    tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · exact (eventually_ge_atTop 0).mono fun t ht ↦ ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
    exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hanti ht₁ (ht₁.trans ht) ht).trans_lt hlt

/-- **No nonconstant periodic orbits** in a gradient system along which `V` has gradient `gradV`
and `gradV` is continuous on `x '' Icc 0 T`. -/
theorem gradientFlow_no_nonconstant_periodic {V : E → ℝ} {gradV : E → E} {x : ℝ → E} {T : ℝ}
    (hgrad : ∀ t ≥ 0, HasGradientAt V (gradV (x t)) (x t))
    (hcont : ContinuousOn gradV (x '' Icc 0 T))
    (hx : ∀ t ≥ 0, HasDerivAt x (-gradV (x t)) t)
    (hT : 0 < T) (hper : ∀ t ≥ 0, x (t + T) = x t) : ∀ t ≥ 0, x t = x 0 := by
  have hanti := gradientFlow_antitoneOn_potential hgrad hx
  have hV_const : ∀ t ∈ Icc 0 T, V (x t) = V (x 0) := fun t ht ↦ by
    have h1 : V (x t) ≤ V (x 0) := hanti le_rfl ht.1 ht.1
    have h2 : V (x T) ≤ V (x t) := hanti ht.1 hT.le ht.2
    have h3 : V (x T) = V (x 0) := congrArg V (by simpa using hper 0 le_rfl)
    linarith
  have hgrad_zero_Ioo : ∀ t ∈ Ioo 0 T, gradV (x t) = 0 := fun t ht ↦ by
    have hEq : (V ∘ x) =ᶠ[𝓝 t] fun _ ↦ V (x 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hV_const s ⟨hs.1.le, hs.2.le⟩
    have hsq := (gradientFlow_hasDerivAt_potential hgrad hx ht.1.le).unique
      ((hasDerivAt_const t (V (x 0))).congr_of_eventuallyEq hEq)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (gradV (x t))])
  have hx_const_Icc : ∀ t ∈ Icc 0 T, x t = x 0 := fun t ht ↦ by
    have hcx : ContinuousOn x (Icc 0 T) := fun s hs ↦ (hx s hs.1).continuousAt.continuousWithinAt
    refine constant_of_has_deriv_right_zero hcx (fun s hs ↦ ?_) t ht
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · have hne : (𝓝[Ioo 0 T] (0 : ℝ)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hT]; infer_instance
      have hg0 : gradV (x 0) = 0 := tendsto_nhds_unique
        (((hcont.comp hcx fun s hs ↦ ⟨s, hs, rfl⟩) 0 ⟨le_rfl, hT.le⟩).mono
          Ioo_subset_Icc_self)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
          (hgrad_zero_Ioo u hu).symm))
      simpa [hg0] using (hx 0 le_rfl).hasDerivWithinAt
    · simpa [hgrad_zero_Ioo s ⟨hs_pos, hs.2⟩] using (hx s hs.1).hasDerivWithinAt
  intro t ht
  have hshift : ∀ n : ℕ, ∀ s ≥ 0, x (s + n * T) = x s := fun n ↦ by
    induction n with
    | zero => intro s _; simp
    | succ n ih =>
      intro s hs
      rw [show s + ((n + 1 : ℕ) : ℝ) * T = (s + n * T) + T by push_cast; ring,
        hper (s + n * T) (by positivity), ih s hs]
  set k : ℕ := ⌊t / T⌋₊
  have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have hlt_k : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hr_mem : t - (k : ℝ) * T ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  rw [show t = (t - k * T) + k * T by ring, hshift k (t - k * T) hr_mem.1, hx_const_Icc _ hr_mem]

omit [CompleteSpace E] in
/-- Any critical point `gradV x₀ = 0` gives a constant solution of the gradient ODE. -/
theorem gradientFlow_const_solves (gradV : E → E) {x₀ : E} (h0 : gradV x₀ = 0) :
    ∀ t : ℝ, HasDerivAt (Function.const ℝ x₀) (-gradV x₀) t := fun t ↦ by
  simpa [Function.const_def, h0] using hasDerivAt_const t x₀

omit [CompleteSpace E] in
/-- Under local Lipschitz regularity of `gradV` on a ball around `x 0`, any gradient-flow
trajectory starting at an equilibrium `gradV (x 0) = 0` remains constant for all `t ≥ 0`. -/
theorem gradientFlow_eq_const_of_locallyLipschitz {gradV : E → E} {x : ℝ → E}
    (hx : ∀ t ≥ 0, HasDerivAt x (-gradV (x t)) t) (h0 : gradV (x 0) = 0)
    (hlip : ∃ r > 0, ∃ K : NNReal, LipschitzOnWith K gradV (Metric.ball (x 0) r)) :
    ∀ t ≥ 0, x t = x 0 := by
  obtain ⟨r, hr, K, hK⟩ := hlip
  have hcont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx s hs).continuousAt.continuousWithinAt
  have huniq : ∀ b ≥ 0, (∀ s ∈ Icc 0 b, x s ∈ Metric.ball (x 0) r) →
      ∀ s ∈ Icc 0 b, x s = x 0 := fun b _ hball s hs ↦ by
    have hKneg : LipschitzOnWith K (fun y ↦ -gradV y) (Metric.ball (x 0) r) :=
      LipschitzOnWith.of_dist_le_mul fun a ha c hc ↦ by
        simpa [dist_neg_neg] using hK.dist_le_mul a ha c hc
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ y ↦ -gradV y)
      (s := fun _ ↦ Metric.ball (x 0) r) (K := K) (a := 0) (b := b)
      (fun _ _ ↦ hKneg) (hcont.mono fun _ h ↦ h.1)
      (fun u hu ↦ (hx u hu.1).hasDerivWithinAt) (fun u hu ↦ hball u ⟨hu.1, hu.2.le⟩)
      continuousOn_const
      (fun u _ ↦ by simpa [h0] using (hasDerivAt_const u (x 0)).hasDerivWithinAt)
      (fun _ _ ↦ Metric.mem_ball_self hr) rfl hs
  by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hne⟩ := hnot
  let S : Set ℝ := {s ∈ Icc 0 t₁ | r / 2 ≤ dist (x s) (x 0)}
  by_cases hS : S.Nonempty
  · have hdist_cont : ContinuousOn (fun s ↦ dist (x s) (x 0)) (Icc 0 t₁) :=
      (continuous_id.dist continuous_const).comp_continuousOn (hcont.mono fun _ hs ↦ hs.1)
    have hS_closed : IsClosed S :=
      hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sInf S
    have hmem : tstar ∈ S := hS_closed.csInf_mem hS ⟨0, fun s hs ↦ hs.1.1⟩
    have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h0eq ↦ by
      have hge := hmem.2; rw [← h0eq, dist_self] at hge; linarith
    have hball : ∀ s ∈ Icc 0 tstar, x s ∈ Metric.ball (x 0) r := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hlt
      · have hne_nb : (𝓝[Ico 0 tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
        have hle_half : dist (x tstar) (x 0) ≤ r / 2 := le_of_tendsto
          ((hdist_cont tstar hmem.1).mono fun u (hu : u ∈ Ico 0 tstar) ↦
            ⟨hu.1, hu.2.le.trans hmem.1.2⟩)
          (eventually_nhdsWithin_of_forall fun u (hu : u ∈ Ico 0 tstar) ↦ by
            by_contra hgt; push Not at hgt
            exact (not_le_of_gt hu.2)
              (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, hgt.le⟩))
        rw [Metric.mem_ball]; linarith
      · have hlt_half : dist (x s) (x 0) < r / 2 := by
          by_contra hge; push Not at hge
          exact (not_le_of_gt hlt)
            (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.trans hmem.1.2⟩, hge⟩)
        rw [Metric.mem_ball]; linarith
    have heq := huniq tstar hmem.1.1 hball tstar ⟨hmem.1.1, le_rfl⟩
    have hge := hmem.2; rw [heq, dist_self] at hge; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    refine hne (huniq t₁ ht₁ (fun s hs ↦ ?_) t₁ ⟨ht₁, le_rfl⟩)
    have hlt : dist (x s) (x 0) < r / 2 := by
      by_contra hge; push Not at hge; exact (hS.symm ▸ Set.notMem_empty s) ⟨hs, hge⟩
    rw [Metric.mem_ball]; linarith

/-- **Gradient-system asymptotic convergence to the critical set**: when `V` has gradient `gradV`
along `x` (`t ≥ 0`), `V ∘ x` is bounded below, `closure (x '' Ici 0)` is compact, and `gradV` is
continuous on `closure (x '' Ici 0)`, `gradV (x t) → 0` and
`Metric.infDist (x t) {y | gradV y = 0} → 0`. -/
theorem gradientFlow_tendsto_grad_zero_of_isCompact_closure {V : E → ℝ} {gradV : E → E}
    {x : ℝ → E} {V_min : ℝ} (hgrad : ∀ t ≥ 0, HasGradientAt V (gradV (x t)) (x t))
    (hcont : ContinuousOn gradV (closure (x '' Ici 0)))
    (hx : ∀ t ≥ 0, HasDerivAt x (-gradV (x t)) t) (hmin : ∀ t ≥ 0, V_min ≤ V (x t))
    (hcomp : IsCompact (closure (x '' Ici 0))) :
    Tendsto (fun t ↦ gradV (x t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (x t) {y | gradV y = 0}) atTop (𝓝 0) := by
  set K : Set E := closure (x '' Ici 0)
  have hxK : ∀ t ≥ 0, x t ∈ K := fun t ht ↦ subset_closure ⟨t, ht, rfl⟩
  obtain ⟨M, hM_ball⟩ := (hcomp.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  have hM : ∀ y ∈ K, ‖gradV y‖ ≤ M := fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM_ball ⟨y, hy, rfl⟩
  have hM_nn : 0 ≤ M := (norm_nonneg (gradV (x 0))).trans (hM (x 0) (hxK 0 le_rfl))
  have hx_lip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    wlog hst : s ≤ t generalizing s t
    · simpa [norm_sub_rev, abs_sub_comm] using this t ht s hs (le_of_not_ge hst)
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := x) (f' := fun u ↦ -gradV (x u))
      (a := s) (b := t) (C := M) (fun u hu ↦ (hx u (hs.trans hu.1)).hasDerivWithinAt)
      (fun u hu ↦ by rw [norm_neg]; exact hM (x u) (hxK u (hs.trans hu.1))) t ⟨hst, le_rfl⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hst)]
  have hx_uc : UniformContinuousOn x (Ici 0) :=
    Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ⟨ε / (M + 1), by positivity, fun s hs t ht hd ↦ by
      rw [dist_eq_norm]
      calc ‖x s - x t‖ ≤ M * |s - t| := hx_lip t ht s hs
        _ ≤ M * (ε / (M + 1)) :=
            mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hd.le) hM_nn
        _ < ε := by
            have hdiv : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            calc M * (ε / (M + 1)) = (M / (M + 1)) * ε := by ring
              _ < 1 * ε := mul_lt_mul_of_pos_right hdiv hε
              _ = ε := one_mul ε⟩
  obtain ⟨V_inf, -, hV_lim⟩ := gradientFlow_tendsto_potential hgrad hx hmin
  have hsq_lim : Tendsto (fun t ↦ -‖gradV (x t)‖ ^ 2) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hV_lim
      (fun t ht ↦ gradientFlow_hasDerivAt_potential hgrad hx ht)
      ((hcomp.uniformContinuousOn_of_continuous ((hcont.norm.pow 2).neg)).comp
        hx_uc (fun t ht ↦ hxK t ht))
  have hgrad_lim : Tendsto (fun t ↦ gradV (x t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrt : Tendsto (fun t ↦ Real.sqrt (‖gradV (x t)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (by simpa using hsq_lim.neg)
    rw [Real.sqrt_zero] at hrt; exact hrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hΩ_sub : ODE.omegaLimitSet x ⊆ {y : E | gradV y = 0} := fun y hy ↦ by
    rw [ODE.mem_omegaLimitSet_iff_exists_seq_ge 0] at hy; obtain ⟨t, ht0, ht_top, hx_lim⟩ := hy
    have hyK : y ∈ K :=
      mem_closure_of_tendsto hx_lim (Eventually.of_forall fun k ↦ ⟨t k, ht0 k, rfl⟩)
    exact tendsto_nhds_unique
      ((hcont y hyK).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
        (Eventually.of_forall fun k ↦ hxK (t k) (ht0 k))))
      (hgrad_lim.comp ht_top)
  exact ⟨hgrad_lim, squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun t ↦ Metric.infDist_le_infDist_of_subset hΩ_sub
      (ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp))
    (ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp)⟩

/-- **Gradient-system pointwise convergence at an isolated ω-limit point**: under the same
hypotheses, if `x_inf ∈ ODE.omegaLimitSet x` is isolated in `{y | gradV y = 0}`, then
`x t → x_inf` and `gradV x_inf = 0`. -/
theorem gradientFlow_tendsto_of_isolated_omegaLimit {V : E → ℝ} {gradV : E → E}
    {x : ℝ → E} {V_min : ℝ} {x_inf : E} (hgrad : ∀ t ≥ 0, HasGradientAt V (gradV (x t)) (x t))
    (hcont : ContinuousOn gradV (closure (x '' Ici 0)))
    (hx : ∀ t ≥ 0, HasDerivAt x (-gradV (x t)) t)
    (hmin : ∀ t ≥ 0, V_min ≤ V (x t)) (hcomp : IsCompact (closure (x '' Ici 0)))
    (hmem : x_inf ∈ ODE.omegaLimitSet x)
    (hisol : ∃ r > 0, Metric.ball x_inf r ∩ {y : E | gradV y = 0} ⊆ {x_inf}) :
    Tendsto x atTop (𝓝 x_inf) ∧ gradV x_inf = 0 := by
  have hgrad_lim :=
    (gradientFlow_tendsto_grad_zero_of_isCompact_closure hgrad hcont hx hmin hcomp).1
  have hΩ_sub : ODE.omegaLimitSet x ⊆ {y : E | gradV y = 0} := fun y hy ↦ by
    rw [ODE.mem_omegaLimitSet_iff_exists_seq_ge 0] at hy; obtain ⟨t, ht0, ht_top, hx_lim⟩ := hy
    have hyK : y ∈ closure (x '' Ici 0) :=
      mem_closure_of_tendsto hx_lim (Eventually.of_forall fun k ↦ ⟨t k, ht0 k, rfl⟩)
    exact tendsto_nhds_unique
      ((hcont y hyK).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
        (Eventually.of_forall fun k ↦ subset_closure ⟨t k, ht0 k, rfl⟩)))
      (hgrad_lim.comp ht_top)
  obtain ⟨r, hr, hball⟩ := hisol
  have hconn := ODE.isConnected_omegaLimitSet_of_isCompact_closure
    (fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt) hcomp
  have hΩ_eq : ODE.omegaLimitSet x = {x_inf} := by
    classical
    refine Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr hmem)
    by_contra hy_ne
    obtain ⟨z, hzΩ, hzB, hzne⟩ := hconn.2 (Metric.ball x_inf r) ({x_inf}ᶜ)
      Metric.isOpen_ball isOpen_compl_singleton
      (fun z _ ↦ if hzx : z = x_inf then Or.inl (hzx ▸ Metric.mem_ball_self hr) else Or.inr hzx)
      ⟨x_inf, hmem, Metric.mem_ball_self hr⟩ ⟨y, hy, hy_ne⟩
    exact hzne (hball ⟨hzB, hΩ_sub hzΩ⟩)
  have hdist := ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp
  rw [hΩ_eq] at hdist
  exact ⟨tendsto_iff_dist_tendsto_zero.mpr (hdist.congr fun t ↦ Metric.infDist_singleton),
    hΩ_sub hmem⟩

/-- **Counterexample to bare gradient-flow convergence without boundedness**: on `ℝ`,
`V(y) = (1 + y²)⁻¹` is smooth and nonnegative with unique critical point `0`, yet the
gradient-flow trajectory from `x(0) = 1` diverges to `+∞`. -/
theorem counterexample_theorem1_unbounded :
    let V : ℝ → ℝ := fun y ↦ (1 + y ^ 2)⁻¹
    let gradV : ℝ → ℝ := fun y ↦ -(2 * y) / (1 + y ^ 2) ^ 2
    (∀ y, 0 ≤ V y) ∧ (∀ y, HasGradientAt V (gradV y) y) ∧ Continuous gradV ∧
    ({y : ℝ | gradV y = 0} = {0}) ∧
    ∃ x : ℝ → ℝ, x 0 = 1 ∧ (∀ t, HasDerivAt x (-gradV (x t)) t) ∧
      Tendsto x atTop atTop ∧ ¬ ∃ x_inf : ℝ, Tendsto x atTop (𝓝 x_inf) := by
  intro V gradV
  have hden_pos : ∀ y : ℝ, 0 < 1 + y ^ 2 := fun y ↦ by positivity
  have hV_grad : ∀ y, HasGradientAt V (gradV y) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)
    exact ((h1.inv (hden_pos y).ne').congr_deriv (by simp [gradV, neg_div])).hasGradientAt'
  have hgrad_cont : Continuous gradV := (continuous_const.mul continuous_id).neg.div
    ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun y ↦ pow_ne_zero 2 (hden_pos y).ne')
  have hcrit : {y : ℝ | gradV y = 0} = {0} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, gradV, div_eq_zero_iff,
      neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
      pow_eq_zero_iff (by norm_num : 2 ≠ 0)]
    exact ⟨fun h ↦ h.resolve_right (hden_pos y).ne', fun h ↦ Or.inl h⟩
  let f : ℝ → ℝ := fun y ↦ -gradV y
  have hf_eq : ∀ y, f y = (2 * y) / (1 + y ^ 2) ^ 2 := fun y ↦ by simp [f, gradV, neg_div]
  have hf_deriv : ∀ y, HasDerivAt f ((2 - 6 * y ^ 2) / (1 + y ^ 2) ^ 3) y := fun y ↦ by
    have hnum : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
    have hden : HasDerivAt (fun z : ℝ ↦ (1 + z ^ 2) ^ 2) (2 * (1 + y ^ 2) * (2 * y)) y := by
      convert ((hasDerivAt_pow 2 y).const_add (1 : ℝ)).pow 2 using 1; ring
    refine ((hnum.div hden (pow_ne_zero 2 (hden_pos y).ne')).congr_of_eventuallyEq
      (Eventually.of_forall hf_eq)).congr_deriv ?_
    have hp := (hden_pos y).ne'; field_simp; ring
  have hf_lip : LipschitzWith 2 f := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun y ↦ (hf_deriv y).differentiableAt) fun y ↦ ?_
    rw [(hf_deriv y).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    simp only [NNReal.coe_ofNat, abs_div, abs_of_pos (pow_pos (hden_pos y) 3),
      div_le_iff₀ (pow_pos (hden_pos y) 3), abs_le]
    constructor <;> nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  let x : ℝ → ℝ := fun t ↦ TauCeti.flowOfLipschitz f hf_lip t 1
  have hx0 : x 0 = 1 := by simp [x]
  have hx_deriv : ∀ t, HasDerivAt x (-gradV (x t)) t := fun t ↦
    TauCeti.hasDerivAt_flowOfLipschitz hf_lip 1 t
  have hx_ne_zero : ∀ t, x t ≠ 0 := fun t ht ↦ by
    have hrest : f (TauCeti.flowOfLipschitz f hf_lip t 1) = 0 := by
      change f (x t) = 0; rw [ht, hf_eq]; norm_num
    have hconst := TauCeti.flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero hf_lip hrest t
    change x t = 1 at hconst; rw [ht] at hconst; exact one_ne_zero hconst.symm
  have hx_pos : ∀ t, 0 < x t := fun t ↦ by
    by_contra hle; push Not at hle
    have hcont_x : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt
    have h0_mem : (0 : ℝ) ∈ uIcc (x 0) (x t) := by
      rw [hx0, uIcc_of_ge (by linarith)]; exact ⟨hle, zero_le_one⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hcont_x.continuousOn h0_mem
    exact hx_ne_zero s hs
  let Φ : ℝ → ℝ := fun t ↦ (x t) ^ 4 / 4 + (x t) ^ 2 + Real.log (x t)
  have hΦ_eq : ∀ t, Φ t = 5 / 4 + 2 * t := fun t ↦ by
    have hΦ_deriv : ∀ s, HasDerivAt Φ 2 s := fun s ↦ by
      have h1 := ((hx_deriv s).pow 4).div_const 4; have h2 := (hx_deriv s).pow 2
      have h3 := (hx_deriv s).log (hx_pos s).ne'
      refine ((h1.add h2).add h3).congr_deriv ?_
      have hxt := (hx_pos s).ne'; have hden := (hden_pos (x s)).ne'
      simp only [gradV, neg_div, neg_neg]; field_simp; ring
    have hsub : ∀ s, HasDerivAt (fun u ↦ Φ u - 2 * u) 0 s := fun s ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      exact ((hΦ_deriv s).sub hlin).congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hsub s).differentiableAt)
      (fun s ↦ (hsub s).deriv) t 0
    have hΦ0 : Φ 0 = 5 / 4 := by dsimp [Φ]; rw [hx0]; norm_num
    linarith
  have hx_tendsto : Tendsto x atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; set M : ℝ := max b 1
    refine ⟨(M ^ 4 / 4 + M ^ 2 + M) / 2, fun t ht ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hxb : x t < M := hlt.trans_le (le_max_left b 1)
    have hlog : Real.log (x t) ≤ x t := (Real.log_le_sub_one_of_pos (hx_pos t)).trans (by linarith)
    have hpow4 : (x t) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (hx_pos t).le hxb.le 4
    have hpow2 : (x t) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hx_pos t).le hxb.le 2
    have hΦt := hΦ_eq t; dsimp [Φ] at hΦt; linarith
  exact ⟨fun y ↦ inv_nonneg.mpr (hden_pos y).le, hV_grad, hgrad_cont, hcrit, x, hx0, hx_deriv,
    hx_tendsto, fun ⟨x_inf, hlim⟩ ↦ not_tendsto_nhds_of_tendsto_atTop hx_tendsto x_inf hlim⟩
end GradientDynamics

/-! ### 7. Frame Invariance -/

section FrameInvariance
variable {N N₀ d : ℕ}
/-- Cellwise rigid motion `y_i = Q x_i + c` on `EuclideanSpace ℝ (Fin N × Fin d)`. -/
noncomputable def rigidTransform (Q : Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 fun p : Fin N × Fin d ↦ (Q.toEuclideanLin (cellCoord x p.1) + c) p.2
theorem rigidTransform_def (Q : Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : rigidTransform Q c x =
      WithLp.toLp 2 fun p : Fin N × Fin d ↦ (Q.toEuclideanLin (cellCoord x p.1) + c) p.2 := rfl
@[simp, grind =] theorem cellCoord_rigidTransform (Q : Matrix (Fin d) (Fin d) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    cellCoord (rigidTransform Q c x) i = Q.toEuclideanLin (cellCoord x i) + c := by
  ext k; simp [cellCoord_apply, rigidTransform_def]
/-- Cellwise orthogonal linear map `y_i = Q x_i` on `EuclideanSpace ℝ (Fin N × Fin d)`. -/
noncomputable def blockOrthogonal (Q : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin N × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        WithLp.toLp 2 fun p : Fin N × Fin d ↦ (Q.toEuclideanLin (cellCoord x p.1)) p.2
      map_add' := fun x y ↦ by ext ⟨i, k⟩; simp [map_add]
      map_smul' := fun a x ↦ by ext ⟨i, k⟩; simp [map_smul] }
theorem blockOrthogonal_def (Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : blockOrthogonal Q x =
      WithLp.toLp 2 fun p : Fin N × Fin d ↦ (Q.toEuclideanLin (cellCoord x p.1)) p.2 := rfl
@[simp, grind =] theorem cellCoord_blockOrthogonal (Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    cellCoord (blockOrthogonal Q x) i = Q.toEuclideanLin (cellCoord x i) := by
  ext k; simp [cellCoord_apply, blockOrthogonal_def]
private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Q.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖Q.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    have hmul : (Q.toEuclideanLin v).ofLp = Q *ᵥ v.ofLp := rfl
    have hqtq : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).mp hQ
    rw [hmul, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hqtq]; simp
  nlinarith [norm_nonneg (Q.toEuclideanLin v), norm_nonneg v]
/-- Relative position transforms linearly under a rigid motion. -/
theorem relPos_rigidTransform (Q : Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    relPos (Q.toEuclideanLin x + c) (Q.toEuclideanLin y + c) = Q.toEuclideanLin (relPos x y) := by
  simp [relPos_def, map_sub]
/-- Relative distance is invariant under an orthogonal rigid motion. -/
theorem relDist_rigidTransform {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    relDist (Q.toEuclideanLin x + c) (Q.toEuclideanLin y + c) = relDist x y := by
  rw [relDist_def, ← relPos_def, relPos_rigidTransform,
    norm_toEuclideanLin_of_mem_orthogonalGroup hQ]; rfl
/-- Relative direction rotates equivariantly under an orthogonal rigid motion. -/
theorem relDir_rigidTransform {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    relDir (Q.toEuclideanLin x + c) (Q.toEuclideanLin y + c) = Q.toEuclideanLin (relDir x y) := by
  rw [relDir_def, relDist_rigidTransform hQ, relPos_rigidTransform, ← map_smul]; rfl
/-- Pairwise force is frame-equivariant under orthogonal rigid motions. -/
theorem pairForce_rigidTransform (g : ℝ → ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    pairForce g (Q.toEuclideanLin x + c) (Q.toEuclideanLin y + c) =
      Q.toEuclideanLin (pairForce g x y) := by
  rw [pairForce_def, relDist_rigidTransform hQ, relDir_rigidTransform hQ, ← map_smul]; rfl
/-- Total system force is frame-equivariant under cellwise orthogonal rigid motions. -/
theorem systemForce_rigidTransform (g : ℝ → ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    systemForce g (fun m ↦ Q.toEuclideanLin (x₀ m) + c) (rigidTransform Q c x) =
      blockOrthogonal Q (systemForce g x₀ x) := by
  ext ⟨i, k⟩
  have hc : cellCoord (systemForce g (fun m ↦ Q.toEuclideanLin (x₀ m) + c)
      (rigidTransform Q c x)) i = cellCoord (blockOrthogonal Q (systemForce g x₀ x)) i := by
    calc cellCoord (systemForce g (fun m ↦ Q.toEuclideanLin (x₀ m) + c)
            (rigidTransform Q c x)) i
        = (∑ j ∈ Finset.univ.erase i,
            pairForce g (Q.toEuclideanLin (cellCoord x i) + c)
              (Q.toEuclideanLin (cellCoord x j) + c)) +
          ∑ m : Fin N₀,
            pairForce g (Q.toEuclideanLin (cellCoord x i) + c) (Q.toEuclideanLin (x₀ m) + c) := by
            simp [cellCoord_systemForce, cellCoord_rigidTransform]
      _ = Q.toEuclideanLin
            ((∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord x i) (cellCoord x j)) +
              ∑ m : Fin N₀, pairForce g (cellCoord x i) (x₀ m)) := by
            simp_rw [pairForce_rigidTransform g hQ, map_add, map_sum]
      _ = cellCoord (blockOrthogonal Q (systemForce g x₀ x)) i := by
            simp [cellCoord_blockOrthogonal, cellCoord_systemForce]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hc
private lemma rigidTransform_add_smul (Q : Matrix (Fin d) (Fin d) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) (x v : EuclideanSpace ℝ (Fin N × Fin d)) :
    rigidTransform Q c (x + Δt • v) = rigidTransform Q c x + Δt • blockOrthogonal Q v := by
  ext ⟨i, k⟩
  have h : cellCoord (rigidTransform Q c (x + Δt • v)) i =
      cellCoord (rigidTransform Q c x + Δt • blockOrthogonal Q v) i := by
    simp only [cellCoord_rigidTransform, cellCoord_add, cellCoord_smul, map_add, map_smul,
      cellCoord_blockOrthogonal]; abel
  exact congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u k) h
/-- **ODE frame invariance**: if `x` solves `x' = F(x)`, then `y(t) = rigidTransform Q c (x t)`
solves the transformed CBM ODE. -/
theorem hasDerivAt_rigidTransform_ode (g : ℝ → ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {x : ℝ → EuclideanSpace ℝ (Fin N × Fin d)}
    {t : ℝ} (hx : HasDerivAt x (systemForce g x₀ (x t)) t) :
    HasDerivAt (fun s ↦ rigidTransform Q c (x s))
      (systemForce g (fun m ↦ Q.toEuclideanLin (x₀ m) + c) (rigidTransform Q c (x t))) t := by
  let cVec : EuclideanSpace ℝ (Fin N × Fin d) := WithLp.toLp 2 fun p : Fin N × Fin d ↦ c p.2
  have hEq : (fun s ↦ rigidTransform Q c (x s)) = fun s ↦ blockOrthogonal Q (x s) + cVec := by
    ext s ⟨i, k⟩; simp [rigidTransform_def, blockOrthogonal_def, cVec]
  rw [hEq, systemForce_rigidTransform g hQ]
  exact ((blockOrthogonal Q).hasFDerivAt.comp_hasDerivAt t hx).add_const cVec
/-- One step of the forward Euler method `x^{n+1} = x^n + Δt • F(x^n)` for `systemForce`,
instantiating `forwardEulerStep`. -/
noncomputable def cbmForwardEulerStep (g : ℝ → ℝ) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (x : EuclideanSpace ℝ (Fin N × Fin d)) : EuclideanSpace ℝ (Fin N × Fin d) :=
  forwardEulerStep (systemForce g x₀) Δt x
theorem cbmForwardEulerStep_def (g : ℝ → ℝ) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    cbmForwardEulerStep g x₀ Δt x = x + Δt • systemForce g x₀ x := rfl
theorem cbmForwardEulerStep_eq_forwardEulerStep (g : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (Δt : ℝ) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    cbmForwardEulerStep g x₀ Δt x = forwardEulerStep (systemForce g x₀) Δt x := rfl
/-- Forward Euler is frame invariant under orthogonal rigid motions. -/
theorem forwardEuler_rigidTransform (g : ℝ → ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    cbmForwardEulerStep g (fun m ↦ Q.toEuclideanLin (x₀ m) + c) Δt (rigidTransform Q c x) =
      rigidTransform Q c (cbmForwardEulerStep g x₀ Δt x) := by
  rw [cbmForwardEulerStep_def, cbmForwardEulerStep_def, rigidTransform_add_smul,
    systemForce_rigidTransform g hQ]
/-- Backward Euler is frame invariant under orthogonal rigid motions. -/
theorem backwardEuler_rigidTransform (g : ℝ → ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (Δt : ℝ)
    {x x' : EuclideanSpace ℝ (Fin N × Fin d)} (hbe : x' = x + Δt • systemForce g x₀ x') :
    rigidTransform Q c x' = rigidTransform Q c x +
      Δt • systemForce g (fun m ↦ Q.toEuclideanLin (x₀ m) + c) (rigidTransform Q c x') := by
  conv_lhs => rw [hbe]
  rw [rigidTransform_add_smul, systemForce_rigidTransform g hQ]
end FrameInvariance

/-! ### 8. Proposition 1: Conservation of Center of Gravity and Cell Division -/

section CenterOfGravity
variable {N N₀ d : ℕ}
/-- Center of gravity `x_G = N⁻¹ ∑_{i=1}^N x_i` of an `N`-cell configuration. -/
noncomputable def centerOfGravity (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ i : Fin N, cellCoord x i
theorem centerOfGravity_def (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    centerOfGravity x = (N : ℝ)⁻¹ • ∑ i : Fin N, cellCoord x i := rfl
@[simp, grind =] theorem centerOfGravity_apply (x : EuclideanSpace ℝ (Fin N × Fin d)) (k : Fin d) :
    centerOfGravity x k = (N : ℝ)⁻¹ * ∑ i : Fin N, x (i, k) := by
  simp [centerOfGravity_def, Finset.sum_apply]
/-- Block-diagonal pairwise-force matrix `H ∈ ℝ^{(N d) × (N d)}`. -/
noncomputable def forceAntisymMatrix (f : Fin N → Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then 0 else if p.2 = q.2 then f p.1 q.1 p.2 else 0
theorem forceAntisymMatrix_def (f : Fin N → Fin N → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin d) : forceAntisymMatrix f p q =
      if p.1 = q.1 then 0 else if p.2 = q.2 then f p.1 q.1 p.2 else 0 := rfl
/-- By Newton's third law `f j i = -f i j`, `H` is skew-symmetric (`Hᵀ = -H`). -/
theorem forceAntisymMatrix_transpose {f : Fin N → Fin N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i j, f j i = -f i j) : (forceAntisymMatrix f)ᵀ = -forceAntisymMatrix f := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp only [Matrix.transpose_apply, Matrix.neg_apply, forceAntisymMatrix_def]
  by_cases hij : i = j
  · simp [hij]
  · have hji : j ≠ i := Ne.symm hij
    by_cases hkl : k = l
    · subst hkl; simp [hij, hji, hf i j]
    · simp [hij, hji, hkl, Ne.symm hkl]
/-- Every quadratic form of the skew-symmetric force matrix vanishes: `yᵀ H y = 0`. -/
theorem dotProduct_forceAntisymMatrix_mulVec {f : Fin N → Fin N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i j, f j i = -f i j) (y : Fin N × Fin d → ℝ) :
    y ⬝ᵥ (forceAntisymMatrix f *ᵥ y) = 0 := by
  have h1 := Matrix.dotProduct_mulVec y (forceAntisymMatrix f) y
  have h2 : y ᵥ* forceAntisymMatrix f = -((forceAntisymMatrix f) *ᵥ y) := by
    rw [← Matrix.mulVec_transpose, forceAntisymMatrix_transpose hf, Matrix.neg_mulVec]
  have hself : -(y ⬝ᵥ (forceAntisymMatrix f *ᵥ y)) = y ⬝ᵥ (forceAntisymMatrix f *ᵥ y) := by
    calc -(y ⬝ᵥ (forceAntisymMatrix f *ᵥ y))
        = (-(forceAntisymMatrix f *ᵥ y)) ⬝ᵥ y := by rw [neg_dotProduct, dotProduct_comm]
      _ = (y ᵥ* forceAntisymMatrix f) ⬝ᵥ y := by rw [← h2]
      _ = y ⬝ᵥ (forceAntisymMatrix f *ᵥ y) := h1.symm
  linarith
private lemma sum_antisym_erase {α : Type*} [DecidableEq α]
    (C : Finset α) (f : α → α → EuclideanSpace ℝ (Fin d)) (hf : ∀ i j, f j i = -f i j) :
    ∑ i ∈ C, ∑ j ∈ C.erase i, f i j = 0 := by
  have hdiag : ∀ i, f i i = 0 := fun i ↦ by
    ext k; have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) (hf i i)
    simp only [PiLp.neg_apply, PiLp.zero_apply] at h ⊢; linarith
  have hfull : ∀ i ∈ C, ∑ j ∈ C.erase i, f i j = ∑ j ∈ C, f i j := fun i hi ↦ by
    rw [← Finset.add_sum_erase C (fun j ↦ f i j) hi, hdiag i, zero_add]
  rw [Finset.sum_congr rfl fun i hi ↦ hfull i hi]
  have hneg : ∑ i ∈ C, ∑ j ∈ C, f i j = -(∑ i ∈ C, ∑ j ∈ C, f i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hf j i
  ext k; have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hneg
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hk ⊢; linarith
/-- For a free CBM system (`N₀ = 0`), the sum of all pairwise forces vanishes. -/
theorem sum_cellCoord_systemForce_free (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∑ i : Fin N, cellCoord (systemForce g Fin.elim0 x) i = 0 := by
  have hsum : ∑ i : Fin N, cellCoord (systemForce g Fin.elim0 x) i =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord x i) (cellCoord x j) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [cellCoord_systemForce]
  rw [hsum]
  exact sum_antisym_erase Finset.univ (fun i j ↦ pairForce g (cellCoord x i) (cellCoord x j))
    (fun i j ↦ pairForce_swap g (cellCoord x i) (cellCoord x j))
/-- **Isolated subset coordinate-sum conservation**: for an isolated subset
`C ⊆ Fin N` with `x_i'(t) = ∑_{j ∈ C \ {i}} f_{ij}(t)` and `f_{ji}(t) = -f_{ij}(t)`, both
`∑_{i ∈ C} x_i(t)` and `∑_{i ∈ C} ∑_{l=1}^d x_{il}(t)` are constant for `t ≥ 0`. -/
theorem prop1_sum_coords_const {C : Finset (Fin N)} {x : ℝ → EuclideanSpace ℝ (Fin N × Fin d)}
    {f : Fin N → Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hasym : ∀ i j t, f j i t = -f i j t)
    (hx : ∀ i ∈ C, ∀ t ≥ 0,
      HasDerivAt (fun s ↦ cellCoord (x s) i) (∑ j ∈ C.erase i, f i j t) t) :
    (∀ t ≥ 0, ∑ i ∈ C, cellCoord (x t) i = ∑ i ∈ C, cellCoord (x 0) i) ∧
    (∀ t ≥ 0, ∑ i ∈ C, ∑ l : Fin d, x t (i, l) = ∑ i ∈ C, ∑ l : Fin d, x 0 (i, l)) := by
  have hsum_deriv : ∀ t ≥ 0, HasDerivAt (fun s ↦ ∑ i ∈ C, cellCoord (x s) i) 0 t := fun t ht ↦ by
    have h := HasDerivAt.fun_sum fun i hi ↦ hx i hi t ht
    rwa [sum_antisym_erase C (fun i j ↦ f i j t) (fun i j ↦ hasym i j t)] at h
  have hvec : ∀ t ≥ 0, ∑ i ∈ C, cellCoord (x t) i = ∑ i ∈ C, cellCoord (x 0) i := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rfl
    · exact constant_of_has_deriv_right_zero
        (fun s hs ↦ (hsum_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hsum_deriv s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  refine ⟨hvec, fun t ht ↦ ?_⟩
  have hcoord : ∀ l : Fin d, ∑ i ∈ C, x t (i, l) = ∑ i ∈ C, x 0 (i, l) := fun l ↦ by
    simpa [Finset.sum_apply, cellCoord_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v l) (hvec t ht)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ ↦ hcoord l, Finset.sum_comm]
/-- **Center of gravity conservation**: for a free CBM system (`N₀ = 0`) solving
`x'(t) = F(x(t))` on `[0, ∞)`, `centerOfGravity (x t)` is constant. -/
theorem prop1_centerOfGravity_const (g : ℝ → ℝ) {x : ℝ → EuclideanSpace ℝ (Fin N × Fin d)}
    (hx : ∀ t ≥ 0, HasDerivAt x (systemForce g Fin.elim0 (x t)) t) :
    ∀ t ≥ 0, centerOfGravity (x t) = centerOfGravity (x 0) := by
  have hx_i : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ t ≥ 0,
      HasDerivAt (fun s ↦ cellCoord (x s) i)
        (∑ j ∈ Finset.univ.erase i, pairForce g (cellCoord (x t) i) (cellCoord (x t) j)) t :=
    fun i _ t ht ↦ ((hasFDerivAt_cellCoord (x t) i).comp_hasDerivAt t (hx t ht)).congr_deriv
      (by simp [cellCoord_systemForce])
  have hsum := (prop1_sum_coords_const (C := Finset.univ)
    (f := fun i j t ↦ pairForce g (cellCoord (x t) i) (cellCoord (x t) j))
    (fun i j t ↦ pairForce_swap g (cellCoord (x t) i) (cellCoord (x t) j)) hx_i).1
  intro t ht; rw [centerOfGravity_def, centerOfGravity_def, hsum t ht]
/-- Forward Euler conserves the coordinate sum and center of gravity of a free CBM (`N₀ = 0`). -/
theorem forwardEuler_centerOfGravity (g : ℝ → ℝ) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    (∑ i : Fin N, cellCoord (cbmForwardEulerStep g Fin.elim0 Δt x) i =
        ∑ i : Fin N, cellCoord x i) ∧
    centerOfGravity (cbmForwardEulerStep g Fin.elim0 Δt x) = centerOfGravity x := by
  have hsum : ∑ i : Fin N, cellCoord (cbmForwardEulerStep g Fin.elim0 Δt x) i =
      ∑ i : Fin N, cellCoord x i := by
    simp only [cbmForwardEulerStep_def, cellCoord_add, cellCoord_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum, sum_cellCoord_systemForce_free, smul_zero, add_zero]
  exact ⟨hsum, by rw [centerOfGravity_def, centerOfGravity_def, hsum]⟩
/-- Backward Euler conserves the coordinate sum and center of gravity of a free CBM (`N₀ = 0`). -/
theorem backwardEuler_centerOfGravity (g : ℝ → ℝ) (Δt : ℝ)
    {x x' : EuclideanSpace ℝ (Fin N × Fin d)} (hbe : x' = x + Δt • systemForce g Fin.elim0 x') :
    (∑ i : Fin N, cellCoord x' i = ∑ i : Fin N, cellCoord x i) ∧
    centerOfGravity x' = centerOfGravity x := by
  have hsum : ∑ i : Fin N, cellCoord x' i = ∑ i : Fin N, cellCoord x i := by
    conv_lhs => rw [hbe]
    simp only [cellCoord_add, cellCoord_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      sum_cellCoord_systemForce_free, smul_zero, add_zero]
  exact ⟨hsum, by rw [centerOfGravity_def, centerOfGravity_def, hsum]⟩
/-- Equilibria are fixed points of forward Euler: if `F(x) = 0`, then `x + Δt • F(x) = x`. -/
theorem cbmForwardEulerStep_eq_self_of_zero (g : ℝ → ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (Δt : ℝ)
    {x : EuclideanSpace ℝ (Fin N × Fin d)} (h0 : systemForce g x₀ x = 0) :
    cbmForwardEulerStep g x₀ Δt x = x := by simp [cbmForwardEulerStep_def, h0]
private lemma sum_erase_last {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ b ∈ Finset.univ.erase (Fin.last N), f b = ∑ a : Fin N, f a.castSucc := by
  have hsub : (Finset.univ.erase (Fin.last N) : Finset (Fin (N + 1))) =
      Finset.univ.image Fin.castSucc := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨fun hx ↦ ⟨x.castPred hx, Fin.castSucc_castPred x hx⟩,
      fun ⟨a, ha⟩ ↦ ha ▸ Fin.castSucc_ne_last a⟩
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective N h)]
private lemma sum_erase_castSucc {N : ℕ} (a : Fin N) (f : Fin (N + 1) → ℝ) :
    ∑ b ∈ Finset.univ.erase a.castSucc, f b =
      (∑ b ∈ Finset.univ.erase a, f b.castSucc) + f (Fin.last N) := by
  have hsub : (Finset.univ.erase a.castSucc : Finset (Fin (N + 1))) =
      insert (Fin.last N) ((Finset.univ.erase a).image Fin.castSucc) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
    by_cases hx : x = Fin.last N
    · subst hx; simp [(Fin.castSucc_ne_last a).symm]
    · refine ⟨fun hne ↦ Or.inr ⟨x.castPred hx, fun heq ↦ hne (by
        rw [← Fin.castSucc_castPred x hx, heq]), Fin.castSucc_castPred x hx⟩, ?_⟩
      rintro (rfl | ⟨b, hb, rfl⟩)
      · exact (hx rfl).elim
      · exact fun h ↦ hb (Fin.castSucc_injective N h)
  have hnm : Fin.last N ∉ (Finset.univ.erase a).image Fin.castSucc := by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
    intro b _ h; exact Fin.castSucc_ne_last b h
  rw [hsub, Finset.sum_insert hnm,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective N h), add_comm]
/-- **Exact potential jump after cell division**: when cell `i₀` divides into `i₀` and `Fin.last N`
leaving non-proliferating cells fixed and rest/cutoff pairs zero, the potential jump is
`G(r⁺_{i₀, N}) + ∑_{j ∈ J} G(r⁺_{i₀, j}) + ∑_{j ∈ J} G(r⁺_{N, j})`. -/
theorem proliferationPotentialJump_eq {g : ℝ → ℝ} {s : ℝ}
    {xMinus : EuclideanSpace ℝ (Fin N × Fin d)} {xPlus : EuclideanSpace ℝ (Fin (N + 1) × Fin d)}
    (i₀ : Fin N) (J : Finset (Fin N)) (hi₀J : i₀ ∉ J)
    (hother : ∀ j : Fin N, j ≠ i₀ → cellCoord xPlus j.castSucc = cellCoord xMinus j)
    (hpre_zero : ∀ j ∈ Finset.univ.erase i₀,
      pairPotential g s (relDist (cellCoord xMinus i₀) (cellCoord xMinus j)) = 0)
    (hpostCellZero : ∀ j ∈ Finset.univ.erase i₀, j ∉ J →
      pairPotential g s (relDist (cellCoord xPlus i₀.castSucc) (cellCoord xPlus j.castSucc)) = 0)
    (hpost_new_zero : ∀ j ∈ Finset.univ.erase i₀, j ∉ J →
      pairPotential g s (relDist (cellCoord xPlus (Fin.last N)) (cellCoord xPlus j.castSucc)) = 0) :
    systemPotential g s Fin.elim0 xPlus - systemPotential g s Fin.elim0 xMinus =
      pairPotential g s (relDist (cellCoord xPlus i₀.castSucc) (cellCoord xPlus (Fin.last N))) +
      (∑ j ∈ J, pairPotential g s
        (relDist (cellCoord xPlus i₀.castSucc) (cellCoord xPlus j.castSucc))) +
      (∑ j ∈ J, pairPotential g s
        (relDist (cellCoord xPlus (Fin.last N)) (cellCoord xPlus j.castSucc))) := by
  let Gp : Fin (N + 1) → Fin (N + 1) → ℝ := fun a b ↦
    pairPotential g s (relDist (cellCoord xPlus a) (cellCoord xPlus b))
  let Gm : Fin N → Fin N → ℝ := fun a b ↦
    pairPotential g s (relDist (cellCoord xMinus a) (cellCoord xMinus b))
  have hGp_symm : ∀ a b, Gp a b = Gp b a := fun a b ↦ by simp only [Gp, relDist_comm]
  have hGm_symm : ∀ a b, Gm a b = Gm b a := fun a b ↦ by simp only [Gm, relDist_comm]
  have hSplus : (∑ a : Fin (N + 1), ∑ b ∈ Finset.univ.erase a, Gp a b) =
      (∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, Gp a.castSucc b.castSucc) +
      2 * (∑ a : Fin N, Gp (Fin.last N) a.castSucc) := by
    rw [Fin.sum_univ_castSucc, sum_erase_last]
    simp_rw [fun a ↦ sum_erase_castSucc a (Gp a.castSucc), Finset.sum_add_distrib]
    rw [show ∑ a : Fin N, Gp a.castSucc (Fin.last N) = ∑ a : Fin N, Gp (Fin.last N) a.castSucc
      from Finset.sum_congr rfl fun a _ ↦ hGp_symm _ _]; ring
  have hJsub : J ⊆ Finset.univ.erase i₀ := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hi₀J (h ▸ hj), Finset.mem_univ j⟩
  have hcast_diff : (∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, Gp a.castSucc b.castSucc) -
      (∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, Gm a b) =
      2 * (∑ j ∈ J, Gp i₀.castSucc j.castSucc) := by
    have hrow_p : ∑ j ∈ Finset.univ.erase i₀, Gp i₀.castSucc j.castSucc =
        ∑ j ∈ J, Gp i₀.castSucc j.castSucc :=
      (Finset.sum_subset hJsub fun j hj hjJ ↦ hpostCellZero j hj hjJ).symm
    have hcol_p : ∑ a ∈ Finset.univ.erase i₀, Gp a.castSucc i₀.castSucc =
        ∑ j ∈ J, Gp i₀.castSucc j.castSucc := by
      rw [← hrow_p]; exact Finset.sum_congr rfl fun a _ ↦ hGp_symm _ _
    have hsame : ∀ a ∈ Finset.univ.erase i₀,
        (∑ b ∈ (Finset.univ.erase a).erase i₀, Gp a.castSucc b.castSucc) =
        ∑ b ∈ (Finset.univ.erase a).erase i₀, Gm a b := fun a ha ↦
      Finset.sum_congr rfl fun b hb ↦ by
        simp only [Gp, Gm, hother a (Finset.ne_of_mem_erase ha),
          hother b (Finset.ne_of_mem_erase hb)]
    have hinner_p : ∀ a ∈ Finset.univ.erase i₀,
        (∑ b ∈ Finset.univ.erase a, Gp a.castSucc b.castSucc) = Gp a.castSucc i₀.castSucc +
        ∑ b ∈ (Finset.univ.erase a).erase i₀, Gp a.castSucc b.castSucc := fun a ha ↦
      (Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, Finset.mem_univ _⟩)).symm
    have hinner_m : ∀ a ∈ Finset.univ.erase i₀, (∑ b ∈ Finset.univ.erase a, Gm a b) =
        Gm a i₀ + ∑ b ∈ (Finset.univ.erase a).erase i₀, Gm a b := fun a ha ↦
      (Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, Finset.mem_univ _⟩)).symm
    rw [← Finset.add_sum_erase Finset.univ
        (fun a ↦ ∑ b ∈ Finset.univ.erase a, Gp a.castSucc b.castSucc) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ
        (fun a ↦ ∑ b ∈ Finset.univ.erase a, Gm a b) (Finset.mem_univ i₀),
      Finset.sum_congr rfl hinner_p, Finset.sum_congr rfl hinner_m,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_congr rfl hsame,
      Finset.sum_eq_zero fun j hj ↦ hpre_zero j hj,
      Finset.sum_eq_zero fun a ha ↦ (hGm_symm a i₀).trans (hpre_zero a ha),
      hrow_p, hcol_p]; ring
  have hnew_sum : ∑ a : Fin N, Gp (Fin.last N) a.castSucc =
      Gp i₀.castSucc (Fin.last N) + ∑ j ∈ J, Gp (Fin.last N) j.castSucc := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      hGp_symm (Fin.last N) i₀.castSucc,
      (Finset.sum_subset hJsub fun j hj hjJ ↦ hpost_new_zero j hj hjJ).symm]
  have hV_eq : systemPotential g s Fin.elim0 xPlus - systemPotential g s Fin.elim0 xMinus =
      (1 / 2 : ℝ) * (∑ a : Fin (N + 1), ∑ b ∈ Finset.univ.erase a, Gp a b) -
      (1 / 2 : ℝ) * (∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, Gm a b) := by
    change (1 / 2 : ℝ) * (∑ i : Fin (N + 1), ∑ j ∈ Finset.univ.erase i, Gp i j) +
        (∑ _ : Fin (N + 1), (0 : ℝ)) -
      ((1 / 2 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Gm i j) + (∑ _ : Fin N, (0 : ℝ))) = _
    simp only [Finset.sum_const_zero, add_zero]
  rw [hV_eq, hSplus, hnew_sum]; linarith
private lemma cubicForce_pairPotential_03_pos :
    0 < pairPotential (cubicForce (57 / 10) 1 (3 / 2)) 1 (3 / 10) := by
  have hg : IsCBMForce (cubicForce (57 / 10) 1 (3 / 2)) 1 (3 / 2) :=
    cubicForce_isCBMForce (by norm_num) (by norm_num) (by norm_num)
  rw [(pairPotential_eq_neg_integral_of_le hg (by norm_num) (by norm_num)).1, neg_pos]
  have hEq : ∫ ρ in (3 / 10 : ℝ)..(1 : ℝ), cubicForce (57 / 10) 1 (3 / 2) ρ =
      ∫ ρ in (3 / 10 : ℝ)..(1 : ℝ), (57 / 10 : ℝ) * (ρ - 3 / 2) ^ 2 * (ρ - 1) :=
    intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [uIcc_of_le (by norm_num : (3 / 10 : ℝ) ≤ 1)] at hρ
      exact cubicForce_of_mem_Icc (by linarith [hρ.1]) (by linarith [hρ.2])
  have hint1 : IntervalIntegrable (fun ρ : ℝ ↦ (57 / 10 : ℝ) * (ρ - 3 / 2) ^ 2 * (ρ - 1))
      MeasureTheory.volume (3 / 10) (1 / 2) :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).mul
      (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun ρ : ℝ ↦ (57 / 10 : ℝ) * (ρ - 3 / 2) ^ 2 * (ρ - 1))
      MeasureTheory.volume (1 / 2) 1 :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).mul
      (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hnp : ∫ ρ in (1 / 2 : ℝ)..(1 : ℝ), (57 / 10 : ℝ) * (ρ - 3 / 2) ^ 2 * (ρ - 1) ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1) hint2
      intervalIntegrable_const fun ρ hρ ↦
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hρ.2])
  have hupper : ∫ ρ in (3 / 10 : ℝ)..(1 / 2 : ℝ), (57 / 10 : ℝ) * (ρ - 3 / 2) ^ 2 * (ρ - 1) ≤
      ∫ _ in (3 / 10 : ℝ)..(1 / 2 : ℝ), (-(1 : ℝ)) :=
    intervalIntegral.integral_mono_on (by norm_num : (3 / 10 : ℝ) ≤ 1 / 2) hint1
      intervalIntegrable_const fun ρ hρ ↦ by
        have h1 : (1 : ℝ) ≤ (ρ - 3 / 2) ^ 2 := by nlinarith [hρ.2]
        have h2 : ρ - 1 ≤ -(1 / 2 : ℝ) := by linarith [hρ.2]
        nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hupper
  rw [hEq, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; linarith
/-- Discrepancy witness for the proliferation potential-jump formula (`N = 1`, `J = ∅`, `r₀ = 0.3`,
`μ = 5.7`, `s = 1`, `r_A = 1.5`): exact `ΔV = G(0.3) > 0`, whereas `G(r_{0,1}) + G(r_{1,0}) =
2 ΔV`. -/
theorem exists_paperProliferationJump_ne_exact :
    let g := cubicForce (57 / 10) 1 (3 / 2)
    let xMinus : EuclideanSpace ℝ (Fin 1 × Fin 1) := 0
    let xPlus : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then 0 else (3 / 10 : ℝ)
    let ΔV_exact := systemPotential g 1 Fin.elim0 xPlus - systemPotential g 1 Fin.elim0 xMinus
    let ΔV_paper := pairPotential g 1 (relDist (cellCoord xPlus 0) (cellCoord xPlus 1)) +
      pairPotential g 1 (relDist (cellCoord xPlus 1) (cellCoord xPlus 0))
    0 < ΔV_exact ∧ ΔV_paper = 2 * ΔV_exact ∧ ΔV_paper ≠ ΔV_exact := by
  intro g xMinus xPlus ΔV_exact ΔV_paper
  have hdist01 : relDist (cellCoord xPlus 0) (cellCoord xPlus 1) = 3 / 10 := by
    have hsq : relDist (cellCoord xPlus 0) (cellCoord xPlus 1) ^ 2 = (3 / 10 : ℝ) ^ 2 := by
      rw [relDist_def, EuclideanSpace.norm_sq_eq]
      simp only [xPlus, cellCoord_apply, PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.norm_eq_abs, sq_abs]; norm_num
    nlinarith [relDist_nonneg (cellCoord xPlus 0) (cellCoord xPlus 1)]
  have hexact : ΔV_exact = pairPotential g 1 (3 / 10) := by
    have h := proliferationPotentialJump_eq (g := g) (s := 1) (xMinus := xMinus) (xPlus := xPlus)
      (0 : Fin 1) ∅ (Finset.notMem_empty _) (fun j hj ↦ (hj (Subsingleton.elim j 0)).elim)
      (fun j hj ↦ by simp at hj) (fun j hj _ ↦ by simp at hj) (fun j hj _ ↦ by simp at hj)
    simpa [ΔV_exact, hdist01] using h
  have hpaper : ΔV_paper = 2 * ΔV_exact := by
    simp only [ΔV_paper, relDist_comm (cellCoord xPlus 1) (cellCoord xPlus 0), hdist01, hexact]
    ring
  exact ⟨hexact ▸ cubicForce_pairPotential_03_pos, hpaper,
    by have := hexact ▸ cubicForce_pairPotential_03_pos; linarith⟩
end CenterOfGravity
/-! ### 9. Concrete Intended-Domain Non-Vacuity Witness (3D Two-Cell Cubic CBM) -/
section Witness
/-- Intended-domain witness for cubic-force parameters (`μ = 5.7`, `s = 1`, `r_A = 1.5`,
`r_0 = 0.3`) in 3D (`d = 3`, `N = 2`, `N₀ = 0`). -/
theorem twoCell3D_cubic_witness :
    let g := cubicForce (57 / 10) 1 (3 / 2)
    let mkPair : ℝ → EuclideanSpace ℝ (Fin 2 × Fin 3) := fun r ↦
      WithLp.toLp 2 fun p ↦ if p.1 = 1 ∧ p.2 = 0 then r else 0
    IsCBMForce g 1 (3 / 2) ∧ systemForce g Fin.elim0 (mkPair 1) = 0 ∧
    systemForce g Fin.elim0 (mkPair 2) = 0 ∧ systemForce g Fin.elim0 (mkPair (3 / 10)) ≠ 0 ∧
    0 < systemPotential g 1 Fin.elim0 (mkPair (3 / 10)) := by
  intro g mkPair
  have hg : IsCBMForce g 1 (3 / 2) :=
    cubicForce_isCBMForce (by norm_num) (by norm_num) (by norm_num)
  have hdist : ∀ r : ℝ, 0 ≤ r → relDist (cellCoord (mkPair r) 0) (cellCoord (mkPair r) 1) = r :=
    fun r hr ↦ by rw [relDist_def, EuclideanSpace.norm_eq]; simp [mkPair, cellCoord_apply, hr]
  have hforce_zero_of_g : ∀ r : ℝ, 0 ≤ r → g r = 0 →
      systemForce g Fin.elim0 (mkPair r) = 0 := fun r hr hgr ↦ by
    ext ⟨i, k⟩
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k)
      (cellCoord_systemForce g Fin.elim0 (mkPair r) i)
    simp only [cellCoord_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hc
    rw [hc]; fin_cases i
    · have h1 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
      change (∑ j ∈ Finset.univ.erase (0 : Fin 2), pairForce g (cellCoord (mkPair r) 0)
        (cellCoord (mkPair r) j)).ofLp k = 0
      rw [h1, Finset.sum_singleton, pairForce_def, hdist r hr, hgr, zero_smul, PiLp.zero_apply]
    · have h0 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
      change (∑ j ∈ Finset.univ.erase (1 : Fin 2), pairForce g (cellCoord (mkPair r) 1)
        (cellCoord (mkPair r) j)).ofLp k = 0
      rw [h0, Finset.sum_singleton, pairForce_def, relDist_comm, hdist r hr, hgr, zero_smul,
        PiLp.zero_apply]
  have heq1 : systemForce g Fin.elim0 (mkPair 1) = 0 := hforce_zero_of_g 1 (by norm_num) (by
    dsimp [g]; rw [cubicForce_of_mem_Icc (by norm_num) (by norm_num)]; norm_num)
  have heq2 : systemForce g Fin.elim0 (mkPair 2) = 0 :=
    hforce_zero_of_g 2 (by norm_num) (cubicForce_of_ge (by norm_num))
  have hne : systemForce g Fin.elim0 (mkPair (3 / 10)) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
      (congrArg (fun x ↦ cellCoord x 0) h0)
    have her : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    simp only [cellCoord_systemForce, cellCoord_zero, PiLp.zero_apply, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, her, Finset.sum_singleton, pairForce_def, relDir_def,
      hdist (3 / 10) (by norm_num), PiLp.smul_apply, smul_eq_mul, relPos_def, PiLp.sub_apply,
      cellCoord_apply, mkPair] at hc
    simp only [↓reduceIte, and_self] at hc
    dsimp [g] at hc; rw [cubicForce_of_mem_Icc (by norm_num) (by norm_num)] at hc; norm_num at hc
  have hpot_pos : 0 < systemPotential g 1 Fin.elim0 (mkPair (3 / 10)) := by
    have her0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    have her1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    have hpot_eq :
        systemPotential g 1 Fin.elim0 (mkPair (3 / 10)) = pairPotential g 1 (3 / 10) := by
      simp only [systemPotential_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Fin.sum_univ_two, her0, her1, Finset.sum_singleton,
        relDist_comm (cellCoord (mkPair (3 / 10)) 1) (cellCoord (mkPair (3 / 10)) 0),
        hdist (3 / 10) (by norm_num)]
      ring
    rw [hpot_eq]; exact cubicForce_pairPotential_03_pos
  exact ⟨hg, heq1, heq2, hne, hpot_pos⟩
end Witness
end Papers.arxiv_2206_00339
