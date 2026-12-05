module

/-
Source paper attribution (adapted work):
Authors: Ting Wang, Jaroslaw Knap
Title: Stochastic Deep-Ritz for Parametric Uncertainty Quantification
Source: arXiv:2206.00867 (v1), https://arxiv.org/abs/2206.00867
Copyright © 2022 Ting Wang, Jaroslaw Knap. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided "as-is" without warranties of any kind; see Section 5
  (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
Adaptation notice: These Lean 4 modules are an AI-generated mathematical formalization
  adapted and modified from the source preprint.
Non-endorsement: Nothing in this adaptation constitutes or implies endorsement by the
  original authors or licensors.
-/

public import Papers.arxiv_2206_00867.VariationalModel

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Section 4.2: Quadratic and Semilinear Elliptic Neumann Benchmark

Formalization of Section 4.2 of `arXiv:2206.00867v1`: the
$d$-dimensional semilinear and quadratic Neumann benchmark on $[0, 1]^d$ ($d = 2$ and $d = 10$)
with random diffusivity $\kappa(x, Z) = d + 1 + \sum_{i=1}^d Z_i$.

## Main declarations

- `unitCubeOpenSet`, `unitCubeClosedSet`, `isOpen_unitCubeOpenSet`, `isClosed_unitCubeClosedSet`,
  `unitCubeOpenSet_subset_closedSet`, `isCompact_unitCubeClosedSet`, `closure_unitCubeOpenSet`,
  `volume_unitCubeOpenSet`: unit hypercube $(0, 1)^d$ and $[0, 1]^d$ geometry and measure.
- `neumannDiffusivity`, `neumannExactSol`, `neumannSemilinearForcing`, `neumannPrintedLagrangian`,
  `neumannVariationalLagrangian`: Section 4.2 fields and Lagrangians.
- `neumannDiffusivity_bounds_on_unitCube`, `neumannDiffusivity_pos_of_mem_unitCube`,
  `contDiff_neumannExactSol`, `hasGradientAt_neumannExactSol`, `gradient_neumannExactSol_apply`,
  `neumannExactSol_normal_deriv_eq_zero`, `neumannExactSol_strong_pde`: coercivity, smoothness,
  homogeneous Neumann boundary conditions, and strong PDE identity.
- `neumann_printed_lagrangian_nonstationary`: counterexample witness showing the printed Lagrangian
  $-f(x, u, Z) u$ is not stationary at $u(\cdot, Z)$.
- `neumannExactSol_unique_min_C1`, `neumannExactSol_unique_min_dim_two`,
  `neumannExactSol_unique_min_dim_ten`, `neumannExactSol_stochastic_min_C1`: unique
  unconstrained $C^1(\mathbb{R}^d)$ and stochastic $Z \sim \mathrm{Unif}([0,1]^d)$ minimization of
  the repaired antiderivative variational Lagrangian ($d \ge 1$, $d = 2$, and $d = 10$).

## Source correspondence

From `arXiv:2206.00867v1` (`stochastic_deep_Ritz_final.tex`):
- `\label{eqn:semilinear_Lagrangian}`, `\label{sec:Neumann_BC}` (lines 751–855).

## Source notes

In Section 4.2 (`\eqref{eqn:semilinear_Lagrangian}`, lines 755 and 781), for
$f(x, u, Z) = -\pi^2 \kappa(x, Z) u + 2\pi^2 \sum_{i=1}^d \cos(\pi x_i)$, the printed Lagrangian
$\frac{1}{2}\kappa |\nabla u|^2 - f(x, u, Z) u$ uses $-f(x, u, Z) u$ rather than the antiderivative
potential $-\int_0^u f(x, s, Z)\,ds$, yielding $\pi^2 \kappa u^2$ instead of
$\frac{1}{2}\pi^2 \kappa u^2$. Along $u(\cdot, Z) + \varepsilon \cos(\pi x_0)$ (which preserves
homogeneous Neumann BCs), the printed first variation is $\varepsilon \pi^2 / 2 \neq 0$
(`neumann_printed_lagrangian_nonstationary`). Replacing $-f(x, u, Z) u$ by
$-\int_0^u f(x, s, Z)\,ds$ (`neumannVariationalLagrangian`) restores unique unconstrained
$C^1(\mathbb{R}^d)$ optimality (`neumannExactSol_unique_min_C1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Filter TopologicalSpace
open scoped Distributions ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2206_00867

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### Unit Hypercube Geometry, Calculus Helpers, and Separable Integrals -/

section UnitCubeGeometry

/-- Open unit hypercube $(0, 1)^d \subset \mathbb{R}^d$. -/
def unitCubeOpenSet (d : ℕ) : Set Euc[d] := {x : Euc[d] | ∀ i : Fin d, x i ∈ Ioo (0 : ℝ) 1}
lemma unitCubeOpenSet_def (d : ℕ) :
    unitCubeOpenSet d = {x : Euc[d] | ∀ i : Fin d, x i ∈ Ioo (0 : ℝ) 1} := rfl
@[simp, grind =] lemma mem_unitCubeOpenSet_iff {d : ℕ} {x : Euc[d]} :
    x ∈ unitCubeOpenSet d ↔ ∀ i : Fin d, x i ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- Closed unit hypercube $[0, 1]^d \subset \mathbb{R}^d$. -/
def unitCubeClosedSet (d : ℕ) : Set Euc[d] := {x : Euc[d] | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
lemma unitCubeClosedSet_def (d : ℕ) :
    unitCubeClosedSet d = {x : Euc[d] | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} := rfl
@[simp, grind =] lemma mem_unitCubeClosedSet_iff {d : ℕ} {x : Euc[d]} :
    x ∈ unitCubeClosedSet d ↔ ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1 := Iff.rfl

private lemma unitCubeOpenSet_eq_preimage (d : ℕ) :
    unitCubeOpenSet d = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin d ↦ Ioo (0 : ℝ) 1) := by
  ext x; simp [unitCubeOpenSet_def]

private lemma unitCubeClosedSet_eq_preimage (d : ℕ) :
    unitCubeClosedSet d = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
  ext x; simp [unitCubeClosedSet_def, Pi.le_def, forall_and]

/-- `unitCubeOpenSet d` is open in `Euc[d]`. -/
theorem isOpen_unitCubeOpenSet (d : ℕ) : IsOpen (unitCubeOpenSet d) := by
  rw [unitCubeOpenSet_eq_preimage]
  exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)

/-- `unitCubeClosedSet d` is closed in `Euc[d]`. -/
theorem isClosed_unitCubeClosedSet (d : ℕ) : IsClosed (unitCubeClosedSet d) := by
  rw [unitCubeClosedSet_eq_preimage]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (PiLp.continuous_ofLp 2 _)

/-- `unitCubeOpenSet d ⊆ unitCubeClosedSet d`. -/
theorem unitCubeOpenSet_subset_closedSet (d : ℕ) : unitCubeOpenSet d ⊆ unitCubeClosedSet d :=
  fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

/-- `unitCubeClosedSet d` is compact in `Euc[d]`. -/
theorem isCompact_unitCubeClosedSet (d : ℕ) : IsCompact (unitCubeClosedSet d) := by
  rw [unitCubeClosedSet_eq_preimage]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The closure of $(0, 1)^d$ in `Euc[d]` is $[0, 1]^d$. -/
theorem closure_unitCubeOpenSet (d : ℕ) : closure (unitCubeOpenSet d) = unitCubeClosedSet d := by
  apply Subset.antisymm
  · exact (isClosed_unitCubeClosedSet d).closure_subset_iff.mpr (unitCubeOpenSet_subset_closedSet d)
  · intro x hx; rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ WithLp.toLp 2 (fun i : Fin d ↦
      (1 - ((n : ℝ) + 2)⁻¹) * x i + ((n : ℝ) + 2)⁻¹ * (1 / 2 : ℝ)), fun n ↦ ?_, ?_⟩
    · intro i
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
      have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h1m : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹ := by linarith
      exact ⟨by have := mul_nonneg h1m (hx i).1; linarith,
        by have := mul_le_of_le_one_right h1m (hx i).2; linarith⟩
    · have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine ((PiLp.continuous_toLp 2 _).tendsto x.ofLp).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
      have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hxi : Tendsto (fun _ : ℕ ↦ x i) atTop (𝓝 (x i)) := tendsto_const_nhds
      have hhalf : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
      simpa using ((hc1.sub ht).mul hxi).add (ht.mul hhalf)

/-- Lebesgue measure of `unitCubeOpenSet d` is `1`. -/
theorem volume_unitCubeOpenSet (d : ℕ) : volume (unitCubeOpenSet d) = 1 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hm : MeasurableSet (Set.pi univ fun _ : Fin d ↦ Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [unitCubeOpenSet_eq_preimage, hmp.measure_preimage hm.nullMeasurableSet, Real.volume_pi_Ioo]
  simp

private noncomputable def eucCoordCLM (d : ℕ) (i : Fin d) : Euc[d] →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap

private lemma eucCoordCLM_apply {d : ℕ} (i : Fin d) (x : Euc[d]) : eucCoordCLM d i x = x i := rfl
private lemma continuous_eucCoord {d : ℕ} (i : Fin d) : Continuous (fun x : Euc[d] ↦ x i) :=
  (eucCoordCLM d i).continuous
private lemma contDiff_eucCoord {d : ℕ} {r : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ r (fun x : Euc[d] ↦ x i) := (eucCoordCLM d i).contDiff
private lemma continuous_cos_pi {d : ℕ} (i : Fin d) :
    Continuous (fun x : Euc[d] ↦ Real.cos (Real.pi * x i)) :=
  Real.continuous_cos.comp (continuous_const.mul (continuous_eucCoord i))
private lemma continuous_sin_pi {d : ℕ} (i : Fin d) :
    Continuous (fun x : Euc[d] ↦ Real.sin (Real.pi * x i)) :=
  Real.continuous_sin.comp (continuous_const.mul (continuous_eucCoord i))
private lemma continuous_quadEnergy {d : ℕ} (c : ℝ) {v : Euc[d] → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (fun x : Euc[d] ↦ c * ‖gradient v x‖ ^ 2) :=
  continuous_const.mul ((hv.continuous_gradient one_ne_zero).norm.pow 2)
private lemma integrableOn_unitCube_of_continuous {d : ℕ} {g : Euc[d] → ℝ} (hg : Continuous g) :
    IntegrableOn g (unitCubeOpenSet d) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_unitCubeClosedSet d)).mono_set
    (unitCubeOpenSet_subset_closedSet d)

private lemma integrableOn_finset_sum_unitCube {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Euc[d] → ℝ) (hint : ∀ i ∈ s, IntegrableOn (f i) (unitCubeOpenSet d) volume) :
    IntegrableOn (fun x : Euc[d] ↦ ∑ i ∈ s, f i x) (unitCubeOpenSet d) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hsum : (fun x : Euc[d] ↦ ∑ i ∈ insert a t, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hint a (Finset.mem_insert_self a t)).add
      (ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum_zero {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Euc[d] → ℝ)
    (hint : ∀ i ∈ s, IntegrableOn (f i) (unitCubeOpenSet d) volume)
    (hzero : ∀ i ∈ s, (∫ x in unitCubeOpenSet d, f i x) = 0) :
    (∫ x in unitCubeOpenSet d, ∑ i ∈ s, f i x) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hsum : (fun x : Euc[d] ↦ ∑ i ∈ insert a t, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hsum, integral_add (hint a (Finset.mem_insert_self a t))
        (integrableOn_finset_sum_unitCube t f fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)),
      hzero a (Finset.mem_insert_self a t),
      ih (fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hzero j (Finset.mem_insert_of_mem hj)), add_zero]

private lemma hasDerivAt_update_euc {d : ℕ} (y : Euc[d]) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (Function.update y.ofLp i s))
      (WithLp.toLp 2 (Pi.single i 1)) t := by
  let c₀ : Euc[d] := WithLp.toLp 2 (Function.update y.ofLp i 0)
  let eᵢ : Euc[d] := WithLp.toLp 2 (Pi.single i 1)
  have hlin : (fun s : ℝ ↦ WithLp.toLp 2 (Function.update y.ofLp i s)) =
      fun s ↦ c₀ + id s • eᵢ := by ext s k; by_cases hk : k = i <;> simp [c₀, eᵢ, hk]
  rw [hlin]
  have h := ((hasDerivAt_id t).smul_const eᵢ).const_add c₀
  rwa [one_smul] at h

private lemma hasDerivAt_comp_update_euc {d : ℕ} {w : Euc[d] → ℝ} (hw : ContDiff ℝ 1 w)
    (y : Euc[d]) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ w (WithLp.toLp 2 (Function.update y.ofLp i s)))
      (gradient w (WithLp.toLp 2 (Function.update y.ofLp i t)) i) t := by
  let x₀ := WithLp.toLp 2 (Function.update y.ofLp i t)
  have h2 := ((hw.differentiable one_ne_zero x₀).hasGradientAt.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_update_euc y i t)
  have hin : ((InnerProductSpace.toDual ℝ Euc[d]) (gradient w x₀))
      (WithLp.toLp 2 (Pi.single i 1)) = gradient w x₀ i := by
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Pi.single_apply]
  rwa [hin] at h2

private lemma integral_Ioo_one : ∫ _t in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_smul]

private lemma integral_Ioo_cos_pi_sq :
    ∫ t in Ioo (0 : ℝ) 1, Real.cos (Real.pi * t) ^ 2 = 1 / 2 := by
  have hcos2 : ∫ t in Ioo (0 : ℝ) 1, Real.cos (2 * Real.pi * t) = 0 := by
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ (2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1).const_mul (2 * Real.pi)⁻¹
      have hval : (2 * Real.pi)⁻¹ * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) =
          Real.cos (2 * Real.pi * t) := by field_simp [Real.pi_ne_zero]
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp [Real.sin_two_pi]
  have hpt : (fun t : ℝ ↦ Real.cos (Real.pi * t) ^ 2) =
      fun t ↦ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t) := by
    ext t; have h := Real.cos_two_mul (Real.pi * t)
    rw [show 2 * (Real.pi * t) = 2 * Real.pi * t by ring] at h; linarith
  have hi2 : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t))
      (Ioo (0 : ℝ) 1) volume :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).const_mul _
  rw [hpt, integral_add ((integrableOn_const (hs := by simp [Real.volume_Ioo])).const_mul _) hi2,
    integral_const_mul, integral_const_mul, integral_Ioo_one, hcos2]; ring

private lemma integral_Ioo_sin_pi_sq :
    ∫ t in Ioo (0 : ℝ) 1, Real.sin (Real.pi * t) ^ 2 = 1 / 2 := by
  have hpt : (fun t : ℝ ↦ Real.sin (Real.pi * t) ^ 2) =
      fun t ↦ (1 : ℝ) - Real.cos (Real.pi * t) ^ 2 := by
    ext t; linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have hi2 : IntegrableOn (fun t : ℝ ↦ Real.cos (Real.pi * t) ^ 2) (Ioo (0 : ℝ) 1) volume :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).pow 2).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [hpt, integral_sub (integrableOn_const (hs := by simp [Real.volume_Ioo])) hi2,
    integral_Ioo_one, integral_Ioo_cos_pi_sq]; ring

private lemma setIntegral_unitCubeOpenSet_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    (∫ x in unitCubeOpenSet d, ∏ i : Fin d, f i (x i)) =
      ∏ i : Fin d, ∫ t in Ioo (0 : ℝ) 1, f i t := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hm : MeasurableSet (Set.pi univ fun _ : Fin d ↦ Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hemb : MeasurableEmbedding (WithLp.ofLp : Euc[d] → Fin d → ℝ) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).measurableEmbedding
  have hvol_pi : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ ↦ volume) := rfl
  rw [unitCubeOpenSet_eq_preimage]
  exact ((hmp.restrict_preimage hm).integral_comp hemb
    (fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i))).trans
    (by rw [hvol_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod])

private lemma setIntegral_unitCubeOpenSet_cos_pi_sq {d : ℕ} (i : Fin d) :
    (∫ x in unitCubeOpenSet d, Real.cos (Real.pi * x i) ^ 2) = 1 / 2 := by
  have hprod : (fun x : Euc[d] ↦ Real.cos (Real.pi * x i) ^ 2) =
      fun x ↦ ∏ k : Fin d, if k = i then Real.cos (Real.pi * x k) ^ 2 else 1 := by ext x; simp
  rw [hprod,
    setIntegral_unitCubeOpenSet_prod (fun k t ↦ if k = i then Real.cos (Real.pi * t) ^ 2 else 1),
    Finset.prod_eq_single i]
  · simp [integral_Ioo_cos_pi_sq]
  · intro k _ hk; simp [hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma setIntegral_unitCubeOpenSet_sin_pi_sq {d : ℕ} (i : Fin d) :
    (∫ x in unitCubeOpenSet d, Real.sin (Real.pi * x i) ^ 2) = 1 / 2 := by
  have hprod : (fun x : Euc[d] ↦ Real.sin (Real.pi * x i) ^ 2) =
      fun x ↦ ∏ k : Fin d, if k = i then Real.sin (Real.pi * x k) ^ 2 else 1 := by ext x; simp
  rw [hprod,
    setIntegral_unitCubeOpenSet_prod (fun k t ↦ if k = i then Real.sin (Real.pi * t) ^ 2 else 1),
    Finset.prod_eq_single i]
  · simp [integral_Ioo_sin_pi_sq]
  · intro k _ hk; simp [hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma setIntegral_unitCubeOpenSet_succAbove_eq_zero {n : ℕ} (i : Fin (n + 1))
    {G : Euc[n + 1] → ℝ} (hG : Continuous G)
    (hslice : ∀ y ∈ unitCubeClosedSet (n + 1),
      ∫ t in (0 : ℝ)..1, G (WithLp.toLp 2 (Function.update y.ofLp i t)) = 0) :
    (∫ x in unitCubeOpenSet (n + 1), G x) = 0 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have hm : MeasurableSet (Set.pi univ fun _ : Fin (n + 1) ↦ Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hemb : MeasurableEmbedding (WithLp.ofLp : Euc[n + 1] → Fin (n + 1) → ℝ) :=
    (PiLp.homeomorph 2 (fun _ : Fin (n + 1) ↦ ℝ)).measurableEmbedding
  have hvol_pi : (volume : Measure (Fin (n + 1) → ℝ)) = Measure.pi (fun _ ↦ volume) := rfl
  rw [unitCubeOpenSet_eq_preimage]
  change (∫ x in WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin (n + 1) ↦ Ioo (0 : ℝ) 1),
    (fun y : Fin (n + 1) → ℝ ↦ G (WithLp.toLp 2 y)) x.ofLp) = 0
  rw [(hmp.restrict_preimage hm).integral_comp hemb
    (fun y : Fin (n + 1) → ℝ ↦ G (WithLp.toLp 2 y))]
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  let μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ μ₁)
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp_e : MeasurePreserving e
      ((volume : Measure (Fin (n + 1) → ℝ)).restrict (Set.pi univ fun _ ↦ Ioo (0 : ℝ) 1))
      (μ₁.prod μn) := by
    rw [hvol_pi, Measure.restrict_pi_pi]; exact measurePreserving_piFinSuccAbove (fun _ ↦ μ₁) i
  have hae_n : ∀ᵐ y' ∂μn, y' ∈ Set.pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
    rw [ae_iff]; refine measure_mono_null (t := (Set.pi univ (fun _ : Fin n ↦ Ioo (0 : ℝ) 1))ᶜ)
      (fun y' hy' h ↦ hy' fun j _ ↦ Ioo_subset_Icc_self (h j trivial)) ?_
    have hμn_eq : μn = (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))).restrict
        (Set.pi univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
      dsimp only [μn, μ₁]; rw [Measure.restrict_pi_pi]
    rw [hμn_eq, Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
      compl_inter_self, measure_empty]
  have hInt : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ G (WithLp.toLp 2 (e.symm p))) (μ₁.prod μn) := by
    have hcont_symm : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (e.symm p : Fin (n + 1) → ℝ)) := by
      refine continuous_pi fun k ↦ ?_
      by_cases hk : k = i
      · subst k
        have hcoord : (fun p : ℝ × (Fin n → ℝ) ↦ e.symm p i) = fun p ↦ p.1 :=
          funext fun p ↦ by simp [e]
        rw [hcoord]; exact continuous_fst
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        have hcoord : (fun p : ℝ × (Fin n → ℝ) ↦ e.symm p (i.succAbove j)) = fun p ↦ p.2 j :=
          funext fun p ↦ by simp [e]
        rw [hcoord]; exact (continuous_apply j).comp continuous_snd
    have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ G (WithLp.toLp 2 (e.symm p))) :=
      hG.comp ((PiLp.continuous_toLp 2 _).comp hcont_symm)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ_pi fun _ : Fin n ↦
      isCompact_Icc)).exists_bound_of_continuousOn hcont.continuousOn
    have hae : ∀ᵐ p ∂μ₁.prod μn,
        p ∈ Icc (0 : ℝ) 1 ×ˢ Set.pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem
        (isClosed_Icc.measurableSet.prod
          (MeasurableSet.univ_pi fun _ ↦ isClosed_Icc.measurableSet))]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      filter_upwards [hae_n] with y' hy' using ⟨Ioo_subset_Icc_self ht, hy'⟩
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (by filter_upwards [hae] with p hp using hC p hp)
  have heq : (∫ y in Set.pi univ (fun _ : Fin (n + 1) ↦ Ioo (0 : ℝ) 1), G (WithLp.toLp 2 y)) =
      ∫ y in Set.pi univ (fun _ : Fin (n + 1) ↦ Ioo (0 : ℝ) 1),
        G (WithLp.toLp 2 (e.symm (e y))) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y _ ↦ by simp
  rw [heq, hmp_e.integral_comp e.measurableEmbedding
    (fun p : ℝ × (Fin n → ℝ) ↦ G (WithLp.toLp 2 (e.symm p))),
    integral_prod_symm _ hInt]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_n] with y' hy'
  have hupd : ∀ t : ℝ, e.symm (t, y') =
      Function.update (WithLp.toLp 2 (e.symm (0, y'))).ofLp i t := by
    intro t; ext k
    by_cases hk : k = i
    · subst hk; simp [e]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp [e, hk]
  have hy0_cl : WithLp.toLp 2 (e.symm (0, y')) ∈ unitCubeClosedSet (n + 1) := by
    intro k; by_cases hk : k = i
    · subst hk; simp [e]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simpa [e] using hy' j trivial
  have hupd_int : (∫ t in Ioo (0 : ℝ) 1, G (WithLp.toLp 2 (e.symm (t, y')))) =
      ∫ t in Ioo (0 : ℝ) 1,
        G (WithLp.toLp 2 (Function.update (WithLp.toLp 2 (e.symm (0, y'))).ofLp i t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [hupd t]
  dsimp only [μ₁]
  rw [hupd_int, MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact hslice _ hy0_cl

private lemma setIntegral_unitCubeOpenSet_ibp_coord {n : ℕ} (i : Fin (n + 1))
    {G : Euc[n + 1] → ℝ} (hG : Continuous G) (F : Euc[n + 1] → ℝ → ℝ)
    (hderiv : ∀ y ∈ unitCubeClosedSet (n + 1), ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (F y) (G (WithLp.toLp 2 (Function.update y.ofLp i t))) t)
    (hend : ∀ y ∈ unitCubeClosedSet (n + 1), F y 1 = F y 0) :
    (∫ x in unitCubeOpenSet (n + 1), G x) = 0 := by
  refine setIntegral_unitCubeOpenSet_succAbove_eq_zero i hG fun y hy ↦ ?_
  let γ : ℝ → Euc[n + 1] := fun t ↦ WithLp.toLp 2 (Function.update y.ofLp i t)
  have hcγ : Continuous γ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.update i continuous_id)
  have hint : IntervalIntegrable (fun t ↦ G (γ t)) volume 0 1 :=
    (show Continuous (fun t ↦ G (γ t)) from hG.comp hcγ).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv y hy) hint, hend y hy, sub_self]

end UnitCubeGeometry

/-! ### Section 4.2: $d$-Dimensional Semilinear/Quadratic Neumann Benchmark -/

section NeumannBenchmark

/-- Random diffusivity field $\kappa(x, z) = d + 1 + \sum_{i=1}^d z_i$ on `Euc[d]`. -/
def neumannDiffusivity (d : ℕ) (_x z : Euc[d]) : ℝ := (d : ℝ) + 1 + ∑ i : Fin d, z i
lemma neumannDiffusivity_def (d : ℕ) (x z : Euc[d]) :
    neumannDiffusivity d x z = (d : ℝ) + 1 + ∑ i : Fin d, z i := rfl
@[simp, grind =] lemma neumannDiffusivity_apply (d : ℕ) (x z : Euc[d]) :
    neumannDiffusivity d x z = (d : ℝ) + 1 + ∑ i : Fin d, z i := rfl

/-- Exact cosine solution $u(x, z) = \kappa(x, z)^{-1} \sum_{i=1}^d \cos(\pi x_i)$
of Section 4.2. -/
noncomputable def neumannExactSol (d : ℕ) (x z : Euc[d]) : ℝ :=
  (neumannDiffusivity d x z)⁻¹ * ∑ i : Fin d, Real.cos (Real.pi * x i)
lemma neumannExactSol_def (d : ℕ) (x z : Euc[d]) :
    neumannExactSol d x z =
      (neumannDiffusivity d x z)⁻¹ * ∑ i : Fin d, Real.cos (Real.pi * x i) := rfl
@[simp, grind =] lemma neumannExactSol_apply (d : ℕ) (x z : Euc[d]) :
    neumannExactSol d x z =
      (neumannDiffusivity d x z)⁻¹ * ∑ i : Fin d, Real.cos (Real.pi * x i) := rfl

/-- Semilinear reaction forcing
$f(x, u, z) = -\pi^2 \kappa(x, z) u + 2\pi^2 \sum_{i=1}^d \cos(\pi x_i)$ of Section 4.2. -/
noncomputable def neumannSemilinearForcing (d : ℕ) (x : Euc[d]) (uVal : ℝ) (z : Euc[d]) : ℝ :=
  -(Real.pi ^ 2) * neumannDiffusivity d x z * uVal +
    2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)
lemma neumannSemilinearForcing_def (d : ℕ) (x : Euc[d]) (uVal : ℝ) (z : Euc[d]) :
    neumannSemilinearForcing d x uVal z =
      -(Real.pi ^ 2) * neumannDiffusivity d x z * uVal +
        2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i) := rfl
@[simp, grind =] lemma neumannSemilinearForcing_apply (d : ℕ) (x : Euc[d]) (uVal : ℝ)
    (z : Euc[d]) : neumannSemilinearForcing d x uVal z =
      -(Real.pi ^ 2) * neumannDiffusivity d x z * uVal +
        2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i) := rfl

/-- Printed Section 4.2 Lagrangian
$I_{\mathrm{printed}}(x, u, g, z) = \frac{1}{2} \kappa(x, z) \|g\|^2 - f(x, u, z) u$. -/
noncomputable def neumannPrintedLagrangian (d : ℕ) (x : Euc[d]) (uVal : ℝ) (g z : Euc[d]) : ℝ :=
  (1 / 2 : ℝ) * neumannDiffusivity d x z * ‖g‖ ^ 2 -
    neumannSemilinearForcing d x uVal z * uVal
lemma neumannPrintedLagrangian_def (d : ℕ) (x : Euc[d]) (uVal : ℝ) (g z : Euc[d]) :
    neumannPrintedLagrangian d x uVal g z =
      (1 / 2 : ℝ) * neumannDiffusivity d x z * ‖g‖ ^ 2 -
        neumannSemilinearForcing d x uVal z * uVal := rfl
@[simp, grind =] lemma neumannPrintedLagrangian_apply (d : ℕ) (x : Euc[d]) (uVal : ℝ)
    (g z : Euc[d]) : neumannPrintedLagrangian d x uVal g z =
      (1 / 2 : ℝ) * neumannDiffusivity d x z * ‖g‖ ^ 2 -
        neumannSemilinearForcing d x uVal z * uVal := rfl

/-- Repaired antiderivative variational Lagrangian
$I_{\mathrm{var}}(x, u, g, z) = \frac{1}{2} \kappa(x, z) \|g\|^2 + \frac{1}{2} \pi^2 \kappa(x, z)
u^2 - \left(2\pi^2 \sum_{i=1}^d \cos(\pi x_i)\right) u$. -/
noncomputable def neumannVariationalLagrangian (d : ℕ) (x : Euc[d]) (uVal : ℝ)
    (g z : Euc[d]) : ℝ :=
  (1 / 2 : ℝ) * neumannDiffusivity d x z * ‖g‖ ^ 2 +
    (1 / 2 : ℝ) * Real.pi ^ 2 * neumannDiffusivity d x z * uVal ^ 2 -
    (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * uVal
lemma neumannVariationalLagrangian_def (d : ℕ) (x : Euc[d]) (uVal : ℝ) (g z : Euc[d]) :
    neumannVariationalLagrangian d x uVal g z =
      (1 / 2 : ℝ) * neumannDiffusivity d x z * ‖g‖ ^ 2 +
        (1 / 2 : ℝ) * Real.pi ^ 2 * neumannDiffusivity d x z * uVal ^ 2 -
        (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * uVal := rfl
@[simp, grind =] lemma neumannVariationalLagrangian_apply (d : ℕ) (x : Euc[d]) (uVal : ℝ)
    (g z : Euc[d]) : neumannVariationalLagrangian d x uVal g z =
      (1 / 2 : ℝ) * neumannDiffusivity d x z * ‖g‖ ^ 2 +
        (1 / 2 : ℝ) * Real.pi ^ 2 * neumannDiffusivity d x z * uVal ^ 2 -
        (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * uVal := rfl

/-- Uniform ellipticity and upper bound $d + 1 \le \kappa(x, z) \le 2 d + 1$ for
$z \in [0, 1]^d$. -/
theorem neumannDiffusivity_bounds_on_unitCube {d : ℕ} (x : Euc[d]) {z : Euc[d]}
    (hz : z ∈ unitCubeClosedSet d) :
    (d : ℝ) + 1 ≤ neumannDiffusivity d x z ∧ neumannDiffusivity d x z ≤ 2 * (d : ℝ) + 1 := by
  rw [neumannDiffusivity_def]
  have h0 : 0 ≤ ∑ i : Fin d, z i := Finset.sum_nonneg fun i _ ↦ (hz i).1
  have h1 : ∑ i : Fin d, z i ≤ (d : ℝ) := by
    calc ∑ i : Fin d, z i ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hz i).2
      _ = (d : ℝ) := by simp
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity $\kappa(x, z) > 0$ for $z \in [0, 1]^d$. -/
theorem neumannDiffusivity_pos_of_mem_unitCube {d : ℕ} (x : Euc[d]) {z : Euc[d]}
    (hz : z ∈ unitCubeClosedSet d) : 0 < neumannDiffusivity d x z := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith [(neumannDiffusivity_bounds_on_unitCube x hz).1]

/-- Evaluation of `neumannSemilinearForcing` at `neumannExactSol`. -/
theorem neumannSemilinearForcing_exactSol {d : ℕ} (x z : Euc[d])
    (hκ : neumannDiffusivity d x z ≠ 0) :
    neumannSemilinearForcing d x (neumannExactSol d x z) z =
      Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i) := by
  rw [neumannSemilinearForcing_def, neumannExactSol_def]
  have hcancel : -(Real.pi ^ 2) * neumannDiffusivity d x z *
      ((neumannDiffusivity d x z)⁻¹ * ∑ i : Fin d, Real.cos (Real.pi * x i)) =
      -(Real.pi ^ 2) * ∑ i : Fin d, Real.cos (Real.pi * x i) := by field_simp [hκ]
  linarith

/-- Smoothness (`ContDiff ℝ r` for every `r`) of `x ↦ neumannExactSol d x z`. -/
theorem contDiff_neumannExactSol {d : ℕ} {r : WithTop ℕ∞} (z : Euc[d]) :
    ContDiff ℝ r (fun x : Euc[d] ↦ neumannExactSol d x z) := by
  simp only [neumannExactSol_def, neumannDiffusivity_def]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ Real.contDiff_cos.comp
    (contDiff_const.mul (contDiff_eucCoord i)))

/-- Exact spatial `HasGradientAt` for `neumannExactSol`. -/
theorem hasGradientAt_neumannExactSol {d : ℕ} (x z : Euc[d]) :
    HasGradientAt (fun y : Euc[d] ↦ neumannExactSol d y z)
      (WithLp.toLp 2 (fun i : Fin d ↦
        -(Real.pi * (neumannDiffusivity d x z)⁻¹ * Real.sin (Real.pi * x i)))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let c : ℝ := (neumannDiffusivity d x z)⁻¹
  have hterm : ∀ i : Fin d, HasFDerivAt (fun y : Euc[d] ↦ Real.cos (Real.pi * y i))
      ((-Real.sin (Real.pi * x i) * Real.pi) • eucCoordCLM d i) x := fun i ↦ by
    have h1 : HasFDerivAt (fun y : Euc[d] ↦ Real.pi * y i) (Real.pi • eucCoordCLM d i) x :=
      ((eucCoordCLM d i).hasFDerivAt (x := x)).const_mul Real.pi
    have hc := (Real.hasDerivAt_cos (Real.pi * x i)).comp_hasFDerivAt x h1
    refine hc.congr_fderiv ?_
    ext v; simp [mul_assoc]
  have hsum : HasFDerivAt (fun y : Euc[d] ↦ ∑ i : Fin d, Real.cos (Real.pi * y i))
      (∑ i : Fin d, (-Real.sin (Real.pi * x i) * Real.pi) • eucCoordCLM d i) x := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have htot : HasFDerivAt (fun y : Euc[d] ↦ neumannExactSol d y z)
      (c • ∑ i : Fin d, (-Real.sin (Real.pi * x i) * Real.pi) • eucCoordCLM d i) x := by
    simpa [neumannExactSol_def, c] using hsum.const_mul c
  refine htot.congr_fderiv ?_
  ext v
  simp only [neg_mul, smul_apply, sum_apply, star_trivial,
    smul_eq_mul, neumannDiffusivity_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eucCoordCLM_apply, Finset.mul_sum, c]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Coordinatewise spatial gradient of `neumannExactSol`:
$\partial_{x_i} u(x, z) = -\frac{\pi}{\kappa(x, z)} \sin(\pi x_i)$. -/
theorem gradient_neumannExactSol_apply {d : ℕ} (x z : Euc[d]) (i : Fin d) :
    gradient (fun y : Euc[d] ↦ neumannExactSol d y z) x i =
      -(Real.pi * (neumannDiffusivity d x z)⁻¹ * Real.sin (Real.pi * x i)) := by
  rw [(hasGradientAt_neumannExactSol x z).gradient, WithLp.ofLp_toLp]

/-- Homogeneous Neumann boundary condition: on every face $x_i = 0$ or $x_i = 1$,
$\partial_{x_i} u(x, z) = 0$. -/
theorem neumannExactSol_normal_deriv_eq_zero {d : ℕ} {x : Euc[d]} (z : Euc[d]) {i : Fin d}
    (hface : x i = 0 ∨ x i = 1) :
    gradient (fun y : Euc[d] ↦ neumannExactSol d y z) x i = 0 := by
  rw [gradient_neumannExactSol_apply]
  rcases hface with h0 | h0 <;> simp [h0, Real.sin_pi]

/-- **Strong Elliptic PDE Identity** for Section 4.2:
$-\sum_{i=1}^d \partial_{x_i}(\kappa \partial_{x_i} u)(x, z) = f(x, u(x, z), z)$. -/
theorem neumannExactSol_strong_pde {d : ℕ} (x z : Euc[d]) (hκ : neumannDiffusivity d x z ≠ 0) :
    -∑ i : Fin d, deriv (fun t : ℝ ↦
      neumannDiffusivity d (WithLp.toLp 2 (Function.update x.ofLp i t)) z *
        gradient (fun y : Euc[d] ↦ neumannExactSol d y z)
          (WithLp.toLp 2 (Function.update x.ofLp i t)) i) (x i) =
      neumannSemilinearForcing d x (neumannExactSol d x z) z := by
  have hcoord : ∀ i : Fin d, (fun t : ℝ ↦
      neumannDiffusivity d (WithLp.toLp 2 (Function.update x.ofLp i t)) z *
        gradient (fun y : Euc[d] ↦ neumannExactSol d y z)
          (WithLp.toLp 2 (Function.update x.ofLp i t)) i) =
      fun t ↦ -Real.pi * Real.sin (Real.pi * t) := fun i ↦ funext fun t ↦ by
    rw [gradient_neumannExactSol_apply]
    have hκ' : neumannDiffusivity d (WithLp.toLp 2 (Function.update x.ofLp i t)) z =
        neumannDiffusivity d x z := rfl
    have hupd : (WithLp.toLp 2 (Function.update x.ofLp i t) : Euc[d]) i = t := by simp
    rw [hκ', hupd]; field_simp [hκ]
  have hderiv : ∀ i : Fin d,
      deriv (fun t : ℝ ↦ -Real.pi * Real.sin (Real.pi * t)) (x i) =
        -(Real.pi ^ 2 * Real.cos (Real.pi * x i)) := fun i ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi (x i) := by
      simpa using (hasDerivAt_id (x i)).const_mul Real.pi
    exact (((Real.hasDerivAt_sin (Real.pi * x i)).comp (x i) h1).const_mul (-Real.pi)).deriv.trans
      (by ring)
  simp_rw [hcoord, hderiv, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum,
    neumannSemilinearForcing_exactSol x z hκ]

end NeumannBenchmark

/-! ### Section 4.2: Statement Discrepancy Witness & Repaired Unique $C^1$ Minimization -/

section NeumannDiscrepancyAndRepair

private lemma hasGradientAt_cos_coord {d : ℕ} (i₀ : Fin d) (x : Euc[d]) :
    HasGradientAt (fun y : Euc[d] ↦ Real.cos (Real.pi * y i₀))
      (WithLp.toLp 2 (fun i : Fin d ↦ if i = i₀ then -Real.pi * Real.sin (Real.pi * x i₀) else 0))
      x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : Euc[d] ↦ Real.pi * y i₀) (Real.pi • eucCoordCLM d i₀) x :=
    ((eucCoordCLM d i₀).hasFDerivAt (x := x)).const_mul Real.pi
  have hc := (Real.hasDerivAt_cos (Real.pi * x i₀)).comp_hasFDerivAt x h1
  refine hc.congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eucCoordCLM_apply]
  ring

private lemma gradient_cos_coord_apply {d : ℕ} (i₀ : Fin d) (x : Euc[d]) (i : Fin d) :
    gradient (fun y : Euc[d] ↦ Real.cos (Real.pi * y i₀)) x i =
      if i = i₀ then -Real.pi * Real.sin (Real.pi * x i₀) else 0 := by
  rw [(hasGradientAt_cos_coord i₀ x).gradient, WithLp.ofLp_toLp]

/-- **Section 4.2 Discrepancy Witness**: for every dimension $d \ge 1$ and every
$z \in [0, 1]^d$, perturbing $u(\cdot, z)$ by $\varepsilon \cos(\pi x_0)$ (which preserves the
homogeneous Neumann boundary condition on every face of $[0, 1]^d$) strictly decreases the
printed Section 4.2 integral $\int_{(0, 1)^d} I_{\mathrm{printed}}\,dx$. -/
theorem neumann_printed_lagrangian_nonstationary {d : ℕ} [NeZero d] {z : Euc[d]}
    (hz : z ∈ unitCubeClosedSet d) :
    let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    ∃ ε : ℝ,
      (∀ (x : Euc[d]) (i : Fin d), x i = 0 ∨ x i = 1 →
        gradient (fun y ↦ neumannExactSol d y z + ε * Real.cos (Real.pi * y i₀)) x i = 0) ∧
      (∫ x in unitCubeOpenSet d, neumannPrintedLagrangian d x
          (neumannExactSol d x z + ε * Real.cos (Real.pi * x i₀))
          (gradient (fun y ↦ neumannExactSol d y z + ε * Real.cos (Real.pi * y i₀)) x) z) <
        (∫ x in unitCubeOpenSet d, neumannPrintedLagrangian d x
          (neumannExactSol d x z) (gradient (fun y ↦ neumannExactSol d y z) x) z) := by
  intro i₀
  let κ : ℝ := neumannDiffusivity d 0 z
  have hκpos : 0 < κ := neumannDiffusivity_pos_of_mem_unitCube 0 hz
  let ε : ℝ := -(3 * κ)⁻¹
  let u₀ : Euc[d] → ℝ := fun y ↦ neumannExactSol d y z
  let φ : Euc[d] → ℝ := fun y ↦ Real.cos (Real.pi * y i₀)
  have hu₀ : ContDiff ℝ 1 u₀ := contDiff_neumannExactSol z
  have hφ : ContDiff ℝ 1 φ := Real.contDiff_cos.comp (contDiff_const.mul (contDiff_eucCoord i₀))
  have hgrad_pert : ∀ x, gradient (fun y ↦ u₀ y + ε * φ y) x = gradient u₀ x + ε • gradient φ x :=
    fun x ↦ by
      have hfun : (fun y ↦ u₀ y + ε * φ y) = u₀ + ε • φ := rfl
      rw [hfun, TauCeti.gradient_add (hu₀.differentiable one_ne_zero x)
        ((hφ.differentiable one_ne_zero x).const_smul ε), TauCeti.gradient_const_smul,
        RCLike.conj_to_real]
  refine ⟨ε, fun x i hface ↦ ?_, ?_⟩
  · rw [hgrad_pert x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      neumannExactSol_normal_deriv_eq_zero z hface, gradient_cos_coord_apply]
    split_ifs with hi
    · subst hi; rcases hface with h0 | h0 <;> simp [h0, Real.sin_pi]
    · simp
  · have hκx : ∀ x : Euc[d], neumannDiffusivity d x z = κ := fun _ ↦ rfl
    have hinner_uφ : ∀ x, κ * ⟪gradient u₀ x, gradient φ x⟫ =
        Real.pi ^ 2 * Real.sin (Real.pi * x i₀) ^ 2 := fun x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      dsimp only [u₀, φ]
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin d,
          κ * (gradient (fun y ↦ Real.cos (Real.pi * y i₀)) x i *
            star (gradient (fun y ↦ neumannExactSol d y z) x i)) =
          if i = i₀ then Real.pi ^ 2 * Real.sin (Real.pi * x i₀) ^ 2 else 0 := fun i ↦ by
        rw [star_trivial, gradient_neumannExactSol_apply, gradient_cos_coord_apply, hκx]
        split_ifs with hi
        · subst hi; field_simp [hκpos.ne']
        · ring
      exact (Finset.sum_congr rfl fun i _ ↦ hterm i).trans (by simp)
    have hnorm_φ : ∀ x, ‖gradient φ x‖ ^ 2 = Real.pi ^ 2 * Real.sin (Real.pi * x i₀) ^ 2 :=
      fun x ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]; dsimp only [φ]
        simp_rw [gradient_cos_coord_apply]
        have hsq : ∀ i : Fin d,
            (if i = i₀ then -Real.pi * Real.sin (Real.pi * x i₀) else 0) ^ 2 =
              if i = i₀ then Real.pi ^ 2 * Real.sin (Real.pi * x i₀) ^ 2 else 0 := fun i ↦ by
          split_ifs <;> ring
        simp_rw [hsq]; simp
    have hpt : ∀ x,
        neumannPrintedLagrangian d x (u₀ x + ε * φ x) (gradient (fun y ↦ u₀ y + ε * φ y) x) z -
          neumannPrintedLagrangian d x (u₀ x) (gradient u₀ x) z =
        ε * (Real.pi ^ 2 * Real.sin (Real.pi * x i₀) ^ 2) +
          ε ^ 2 * ((1 / 2 : ℝ) * κ * Real.pi ^ 2 * Real.sin (Real.pi * x i₀) ^ 2 +
            Real.pi ^ 2 * κ * Real.cos (Real.pi * x i₀) ^ 2) := fun x ↦ by
      rw [neumannPrintedLagrangian_def, neumannPrintedLagrangian_def, hgrad_pert x,
        norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hku : κ * u₀ x = ∑ i : Fin d, Real.cos (Real.pi * x i) := by
        simp only [u₀, neumannExactSol_def, hκx]; field_simp [hκpos.ne']
      have h1 : (1 / 2 : ℝ) * neumannDiffusivity d x z *
            (‖gradient u₀ x‖ ^ 2 + 2 * (ε * ⟪gradient u₀ x, gradient φ x⟫) +
              ε ^ 2 * ‖gradient φ x‖ ^ 2) -
            neumannSemilinearForcing d x (u₀ x + ε * φ x) z * (u₀ x + ε * φ x) -
            ((1 / 2 : ℝ) * neumannDiffusivity d x z * ‖gradient u₀ x‖ ^ 2 -
              neumannSemilinearForcing d x (u₀ x) z * u₀ x) =
          ε * (κ * ⟪gradient u₀ x, gradient φ x⟫ +
            (2 * Real.pi ^ 2 * (κ * u₀ x) -
              2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * φ x) +
            ε ^ 2 * ((1 / 2 : ℝ) * κ * ‖gradient φ x‖ ^ 2 + Real.pi ^ 2 * κ * φ x ^ 2) := by
        simp only [neumannSemilinearForcing_def, hκx]; ring
      rw [h1, hku, sub_self, zero_mul, add_zero, hinner_uφ x, hnorm_φ x]
      simp only [φ]; ring
    have hc_sum : Continuous (fun x : Euc[d] ↦ ∑ i : Fin d, Real.cos (Real.pi * x i)) :=
      (ContDiff.sum (n := 0) fun i _ ↦ Real.contDiff_cos.comp
        (contDiff_const.mul (contDiff_eucCoord i))).continuous
    have hc_print : ∀ {w : Euc[d] → ℝ}, ContDiff ℝ 1 w →
        Continuous (fun x ↦ neumannPrintedLagrangian d x (w x) (gradient w x) z) := fun hw ↦ by
      simp only [neumannPrintedLagrangian_def, neumannSemilinearForcing_def, hκx]
      exact (continuous_quadEnergy ((1 / 2 : ℝ) * κ) hw).sub
        (((continuous_const (y := -(Real.pi ^ 2) * κ).mul hw.continuous).add
          (continuous_const (y := 2 * Real.pi ^ 2).mul hc_sum)).mul hw.continuous)
    have hIpert : IntegrableOn (fun x ↦ neumannPrintedLagrangian d x (u₀ x + ε * φ x)
        (gradient (fun y ↦ u₀ y + ε * φ y) x) z) (unitCubeOpenSet d) volume :=
      integrableOn_unitCube_of_continuous (hc_print (hu₀.add (contDiff_const.mul hφ)))
    have hI0 : IntegrableOn (fun x ↦ neumannPrintedLagrangian d x (u₀ x) (gradient u₀ x) z)
        (unitCubeOpenSet d) volume :=
      integrableOn_unitCube_of_continuous (hc_print hu₀)
    have hsin_int : IntegrableOn (fun x : Euc[d] ↦ Real.sin (Real.pi * x i₀) ^ 2)
        (unitCubeOpenSet d) volume :=
      integrableOn_unitCube_of_continuous ((continuous_sin_pi i₀).pow 2)
    have hcos_int : IntegrableOn (fun x : Euc[d] ↦ Real.cos (Real.pi * x i₀) ^ 2)
        (unitCubeOpenSet d) volume :=
      integrableOn_unitCube_of_continuous ((continuous_cos_pi i₀).pow 2)
    have hint1 : IntegrableOn (fun x : Euc[d] ↦ ε * (Real.pi ^ 2 * Real.sin (Real.pi * x i₀) ^ 2))
        (unitCubeOpenSet d) volume :=
      (hsin_int.const_mul (Real.pi ^ 2)).const_mul ε
    have hint2 : IntegrableOn (fun x : Euc[d] ↦
        ε ^ 2 * ((1 / 2 : ℝ) * κ * Real.pi ^ 2 * Real.sin (Real.pi * x i₀) ^ 2 +
          Real.pi ^ 2 * κ * Real.cos (Real.pi * x i₀) ^ 2)) (unitCubeOpenSet d) volume :=
      ((hsin_int.const_mul ((1 / 2 : ℝ) * κ * Real.pi ^ 2)).add
        (hcos_int.const_mul (Real.pi ^ 2 * κ))).const_mul (ε ^ 2)
    have hdiff : (∫ x in unitCubeOpenSet d, neumannPrintedLagrangian d x
          (u₀ x + ε * φ x) (gradient (fun y ↦ u₀ y + ε * φ y) x) z) -
        (∫ x in unitCubeOpenSet d, neumannPrintedLagrangian d x (u₀ x) (gradient u₀ x) z) =
        -(Real.pi ^ 2) / (12 * κ) := by
      rw [← integral_sub hIpert hI0, integral_congr_ae (Eventually.of_forall hpt),
        integral_add hint1 hint2]
      simp only [integral_const_mul]
      rw [integral_add (hsin_int.const_mul _) (hcos_int.const_mul _)]
      simp only [integral_const_mul, setIntegral_unitCubeOpenSet_sin_pi_sq i₀,
        setIntegral_unitCubeOpenSet_cos_pi_sq i₀, ε]
      field_simp [hκpos.ne']; ring
    have hneg := div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero Real.pi_ne_zero))
      (by positivity : (0 : ℝ) < 12 * κ)
    linarith

private lemma setIntegral_unitCubeOpenSet_cos_sin_ibp {n : ℕ} (i : Fin (n + 1))
    {w : Euc[n + 1] → ℝ} (hw : ContDiff ℝ 1 w) :
    (∫ x in unitCubeOpenSet (n + 1),
      (-Real.pi * Real.sin (Real.pi * x i) * gradient w x i -
        Real.pi ^ 2 * Real.cos (Real.pi * x i) * w x)) = 0 := by
  have hcont : Continuous (fun x : Euc[n + 1] ↦
      -Real.pi * Real.sin (Real.pi * x i) * gradient w x i -
        Real.pi ^ 2 * Real.cos (Real.pi * x i) * w x) :=
    ((continuous_const.mul (continuous_sin_pi i)).mul
      ((continuous_eucCoord i).comp (hw.continuous_gradient one_ne_zero))).sub
      ((continuous_const.mul (continuous_cos_pi i)).mul hw.continuous)
  refine setIntegral_unitCubeOpenSet_ibp_coord i hcont
    (fun y t ↦ -Real.pi * Real.sin (Real.pi * t) *
      w (WithLp.toLp 2 (Function.update y.ofLp i t))) (fun y _ t _ ↦ ?_) (fun y _ ↦ by
    simp [Real.sin_pi])
  have h1 : HasDerivAt (fun s ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hsin0 : HasDerivAt (fun s ↦ Real.sin (Real.pi * s))
      (Real.cos (Real.pi * t) * Real.pi) t :=
    (Real.hasDerivAt_sin (Real.pi * t)).comp t h1
  have hsin : HasDerivAt (fun s ↦ -Real.pi * Real.sin (Real.pi * s))
      (-(Real.pi ^ 2) * Real.cos (Real.pi * t)) t :=
    (hsin0.const_mul (-Real.pi)).congr_deriv (by ring)
  exact (hsin.mul (hasDerivAt_comp_update_euc hw y i t)).congr_deriv (by simp; ring)

/-- **Unique Unconstrained $C^1(\mathbb{R}^d)$ Minimization for Section 4.2**:
for every $d \ge 1$, $z \in [0, 1]^d$, and every $v \in C^1(\mathbb{R}^d)$ (no boundary condition
imposed — natural homogeneous Neumann BC!), `neumannExactSol d · z` minimizes the repaired
variational integral on $(0, 1)^d$, with equality if and only if $v = u(\cdot, z)$ everywhere on
$[0, 1]^d$. -/
theorem neumannExactSol_unique_min_C1 {d : ℕ} [NeZero d] {z : Euc[d]}
    (hz : z ∈ unitCubeClosedSet d) {v : Euc[d] → ℝ} (hv : ContDiff ℝ 1 v) :
    (∫ x in unitCubeOpenSet d, neumannVariationalLagrangian d x
        (neumannExactSol d x z) (gradient (fun y ↦ neumannExactSol d y z) x) z) ≤
      (∫ x in unitCubeOpenSet d, neumannVariationalLagrangian d x (v x) (gradient v x) z) ∧
    ((∫ x in unitCubeOpenSet d, neumannVariationalLagrangian d x (v x) (gradient v x) z) =
      (∫ x in unitCubeOpenSet d, neumannVariationalLagrangian d x
        (neumannExactSol d x z) (gradient (fun y ↦ neumannExactSol d y z) x) z) ↔
      ∀ x ∈ unitCubeClosedSet d, v x = neumannExactSol d x z) := by
  let κ : ℝ := neumannDiffusivity d 0 z
  have hκpos : 0 < κ := neumannDiffusivity_pos_of_mem_unitCube 0 hz
  let u₀ : Euc[d] → ℝ := fun y ↦ neumannExactSol d y z
  let w : Euc[d] → ℝ := fun y ↦ v y - u₀ y
  have hu₀ : ContDiff ℝ 1 u₀ := contDiff_neumannExactSol z
  have hw : ContDiff ℝ 1 w := hv.sub hu₀
  have hκx : ∀ x : Euc[d], neumannDiffusivity d x z = κ := fun _ ↦ rfl
  have hgrad_v : ∀ x, gradient v x = gradient u₀ x + gradient w x := fun x ↦ by
    have hv_eq : v = u₀ + w := by ext y; simp [w]
    rw [hv_eq, TauCeti.gradient_add (hu₀.differentiable one_ne_zero x)
      (hw.differentiable one_ne_zero x)]
  have hpt : ∀ x,
      neumannVariationalLagrangian d x (v x) (gradient v x) z -
        neumannVariationalLagrangian d x (u₀ x) (gradient u₀ x) z =
      (∑ i : Fin d, (-Real.pi * Real.sin (Real.pi * x i) * gradient w x i -
          Real.pi ^ 2 * Real.cos (Real.pi * x i) * w x)) +
        ((1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 + (1 / 2 : ℝ) * Real.pi ^ 2 * κ * w x ^ 2) :=
    fun x ↦ by
      have hv_val : v x = u₀ x + w x := by simp [w]
      rw [neumannVariationalLagrangian_def, neumannVariationalLagrangian_def, hgrad_v x, hv_val,
        norm_add_sq_real]
      have hku : κ * u₀ x = ∑ i : Fin d, Real.cos (Real.pi * x i) := by
        simp only [u₀, neumannExactSol_def, hκx]; field_simp [hκpos.ne']
      have hkin : κ * ⟪gradient u₀ x, gradient w x⟫ =
          ∑ i : Fin d, (-Real.pi * Real.sin (Real.pi * x i) * gradient w x i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [star_trivial, u₀, gradient_neumannExactSol_apply, hκx]; field_simp [hκpos.ne']
      have hmass : Real.pi ^ 2 * κ * u₀ x * w x -
          (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * w x =
          ∑ i : Fin d, (-Real.pi ^ 2 * Real.cos (Real.pi * x i) * w x) := by
        have hmul : Real.pi ^ 2 * κ * u₀ x * w x -
            (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * w x =
            (∑ i : Fin d, Real.cos (Real.pi * x i)) * (-(Real.pi ^ 2) * w x) := by
          calc Real.pi ^ 2 * κ * u₀ x * w x -
                (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * w x
              = Real.pi ^ 2 * (κ * u₀ x) * w x -
                  (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * w x := by ring
            _ = (∑ i : Fin d, Real.cos (Real.pi * x i)) * (-(Real.pi ^ 2) * w x) := by
              rw [hku]; ring
        rw [hmul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h1 : (1 / 2 : ℝ) * neumannDiffusivity d x z *
            (‖gradient u₀ x‖ ^ 2 + 2 * ⟪gradient u₀ x, gradient w x⟫ + ‖gradient w x‖ ^ 2) +
          (1 / 2 : ℝ) * Real.pi ^ 2 * neumannDiffusivity d x z * (u₀ x + w x) ^ 2 -
          (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * (u₀ x + w x) -
          ((1 / 2 : ℝ) * neumannDiffusivity d x z * ‖gradient u₀ x‖ ^ 2 +
            (1 / 2 : ℝ) * Real.pi ^ 2 * neumannDiffusivity d x z * u₀ x ^ 2 -
            (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * u₀ x) =
        (κ * ⟪gradient u₀ x, gradient w x⟫ +
          (Real.pi ^ 2 * κ * u₀ x * w x -
            (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * w x)) +
          ((1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 + (1 / 2 : ℝ) * Real.pi ^ 2 * κ * w x ^ 2) := by
        rw [hκx]; ring
      rw [h1, hkin, hmass, ← Finset.sum_add_distrib]
      simp_rw [neg_mul, ← sub_eq_add_neg]
  have hc_sum : Continuous (fun x : Euc[d] ↦ ∑ i : Fin d, Real.cos (Real.pi * x i)) :=
    (ContDiff.sum (n := 0) fun i _ ↦ Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_eucCoord i))).continuous
  have hc_var : ∀ {g : Euc[d] → ℝ}, ContDiff ℝ 1 g →
      Continuous (fun x ↦ neumannVariationalLagrangian d x (g x) (gradient g x) z) := fun hg ↦ by
    simp only [neumannVariationalLagrangian_def, hκx]
    exact ((continuous_quadEnergy ((1 / 2 : ℝ) * κ) hg).add
      (continuous_const (y := (1 / 2 : ℝ) * Real.pi ^ 2 * κ).mul (hg.continuous.pow 2))).sub
      ((continuous_const (y := 2 * Real.pi ^ 2).mul hc_sum).mul hg.continuous)
  have hIv : IntegrableOn (fun x ↦ neumannVariationalLagrangian d x (v x) (gradient v x) z)
      (unitCubeOpenSet d) volume := integrableOn_unitCube_of_continuous (hc_var hv)
  have hIu : IntegrableOn (fun x ↦ neumannVariationalLagrangian d x (u₀ x) (gradient u₀ x) z)
      (unitCubeOpenSet d) volume := integrableOn_unitCube_of_continuous (hc_var hu₀)
  have hterm_int : ∀ i : Fin d, IntegrableOn (fun x : Euc[d] ↦
      -Real.pi * Real.sin (Real.pi * x i) * gradient w x i -
        Real.pi ^ 2 * Real.cos (Real.pi * x i) * w x) (unitCubeOpenSet d) volume := fun i ↦
    integrableOn_unitCube_of_continuous
      (((continuous_const.mul (continuous_sin_pi i)).mul
        ((continuous_eucCoord i).comp (hw.continuous_gradient one_ne_zero))).sub
        ((continuous_const.mul (continuous_cos_pi i)).mul hw.continuous))
  have hquad_int : IntegrableOn (fun x : Euc[d] ↦
      (1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 + (1 / 2 : ℝ) * Real.pi ^ 2 * κ * w x ^ 2)
      (unitCubeOpenSet d) volume :=
    integrableOn_unitCube_of_continuous
      ((continuous_quadEnergy ((1 / 2 : ℝ) * κ) hw).add
        (continuous_const (y := (1 / 2 : ℝ) * Real.pi ^ 2 * κ).mul (hw.continuous.pow 2)))
  have hlin_int : IntegrableOn (fun x : Euc[d] ↦
      ∑ i : Fin d, (-Real.pi * Real.sin (Real.pi * x i) * gradient w x i -
        Real.pi ^ 2 * Real.cos (Real.pi * x i) * w x)) (unitCubeOpenSet d) volume :=
    ((hIv.sub hIu).sub hquad_int).congr_fun
      (fun x _ ↦ by dsimp only [Pi.sub_apply]; linarith [hpt x])
      (isOpen_unitCubeOpenSet d).measurableSet
  have hlin_zero : (∫ x in unitCubeOpenSet d,
      ∑ i : Fin d, (-Real.pi * Real.sin (Real.pi * x i) * gradient w x i -
        Real.pi ^ 2 * Real.cos (Real.pi * x i) * w x)) = 0 :=
    setIntegral_finset_sum_zero Finset.univ _ (fun i _ ↦ hterm_int i) fun i _ ↦ by
      cases d with
      | zero => exact Fin.elim0 i
      | succ n => exact setIntegral_unitCubeOpenSet_cos_sin_ibp i hw
  have hexcess :
      (∫ x in unitCubeOpenSet d, neumannVariationalLagrangian d x (v x) (gradient v x) z) -
        (∫ x in unitCubeOpenSet d, neumannVariationalLagrangian d x (u₀ x) (gradient u₀ x) z) =
      ∫ x in unitCubeOpenSet d,
        ((1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 + (1 / 2 : ℝ) * Real.pi ^ 2 * κ * w x ^ 2) := by
    rw [← integral_sub hIv hIu, integral_congr_ae (Eventually.of_forall hpt),
      integral_add hlin_int hquad_int, hlin_zero, zero_add]
  have hquad_nn : 0 ≤ ∫ x in unitCubeOpenSet d,
      ((1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 + (1 / 2 : ℝ) * Real.pi ^ 2 * κ * w x ^ 2) :=
    integral_nonneg fun _ ↦ by positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq_on ↦ ?_⟩⟩
  · have hae0 : ∀ᵐ x ∂volume.restrict (unitCubeOpenSet d),
        (1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 + (1 / 2 : ℝ) * Real.pi ^ 2 * κ * w x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
        hquad_int).mp (by linarith)
    have hw_ae0 : w =ᵐ[volume.restrict (unitCubeOpenSet d)] 0 := by
      filter_upwards [hae0] with x hx
      have h1 : 0 ≤ (1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 := by positivity
      have h2 : 0 ≤ (1 / 2 : ℝ) * Real.pi ^ 2 * κ * w x ^ 2 := by positivity
      have hcoef_ne : (1 / 2 : ℝ) * Real.pi ^ 2 * κ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)) hκpos.ne'
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith :
        (1 / 2 : ℝ) * Real.pi ^ 2 * κ * w x ^ 2 = 0)).resolve_left hcoef_ne)
    have hw_open : EqOn w 0 (unitCubeOpenSet d) :=
      Measure.eqOn_of_ae_eq hw_ae0 hw.continuous.continuousOn continuousOn_const
        (by rw [(isOpen_unitCubeOpenSet d).interior_eq]; exact subset_closure)
    have hw_on : EqOn w 0 (unitCubeClosedSet d) := by
      rw [← closure_unitCubeOpenSet]
      exact (isClosed_eq hw.continuous continuous_const).closure_subset_iff.mpr hw_open
    intro x hx; exact sub_eq_zero.mp (hw_on hx)
  · refine setIntegral_congr_fun (isOpen_unitCubeOpenSet d).measurableSet fun x hx ↦ ?_
    have hev : v =ᶠ[𝓝 x] u₀ :=
      Filter.eventuallyEq_of_mem ((isOpen_unitCubeOpenSet d).mem_nhds hx)
        fun y hy ↦ heq_on y (unitCubeOpenSet_subset_closedSet d hy)
    have hgrad : gradient v x = gradient u₀ x := by rw [gradient, gradient, hev.fderiv_eq]
    rw [heq_on x (unitCubeOpenSet_subset_closedSet d hx), hgrad]

/-- Dimension $d = 2$ specialization (lines 789–830) of `neumannExactSol_unique_min_C1`. -/
theorem neumannExactSol_unique_min_dim_two {z : Euc[2]} (hz : z ∈ unitCubeClosedSet 2)
    {v : Euc[2] → ℝ} (hv : ContDiff ℝ 1 v) :
    (∫ x in unitCubeOpenSet 2, neumannVariationalLagrangian 2 x
        (neumannExactSol 2 x z) (gradient (fun y ↦ neumannExactSol 2 y z) x) z) ≤
      (∫ x in unitCubeOpenSet 2, neumannVariationalLagrangian 2 x (v x) (gradient v x) z) :=
  (neumannExactSol_unique_min_C1 hz hv).1

/-- Dimension $d = 10$ specialization (lines 832–854) of `neumannExactSol_unique_min_C1`. -/
theorem neumannExactSol_unique_min_dim_ten {z : Euc[10]} (hz : z ∈ unitCubeClosedSet 10)
    {v : Euc[10] → ℝ} (hv : ContDiff ℝ 1 v) :
    (∫ x in unitCubeOpenSet 10, neumannVariationalLagrangian 10 x
        (neumannExactSol 10 x z) (gradient (fun y ↦ neumannExactSol 10 y z) x) z) ≤
      (∫ x in unitCubeOpenSet 10, neumannVariationalLagrangian 10 x (v x) (gradient v x) z) :=
  (neumannExactSol_unique_min_C1 hz hv).1

/-- Parameter-factored Section 4.2 repaired variational Lagrangian indexed by scalar diffusivity
$\kappa \in \mathbb{R}$, matching `neumannVariationalLagrangian` when
$\kappa = \mathrm{neumannDiffusivity}\ d\ x\ z$. -/
noncomputable def neumannScalarLagrangian (d : ℕ) (x : Euc[d]) (uVal : ℝ)
    (g : Euc[d]) (κ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * κ * ‖g‖ ^ 2 + (1 / 2 : ℝ) * Real.pi ^ 2 * κ * uVal ^ 2 -
    (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * uVal

lemma neumannScalarLagrangian_def (d : ℕ) (x : Euc[d]) (uVal : ℝ) (g : Euc[d]) (κ : ℝ) :
    neumannScalarLagrangian d x uVal g κ =
      (1 / 2 : ℝ) * κ * ‖g‖ ^ 2 + (1 / 2 : ℝ) * Real.pi ^ 2 * κ * uVal ^ 2 -
        (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * uVal := rfl

@[simp, grind =] lemma neumannScalarLagrangian_apply (d : ℕ) (x : Euc[d]) (uVal : ℝ)
    (g : Euc[d]) (κ : ℝ) : neumannScalarLagrangian d x uVal g κ =
      (1 / 2 : ℝ) * κ * ‖g‖ ^ 2 + (1 / 2 : ℝ) * Real.pi ^ 2 * κ * uVal ^ 2 -
        (2 * Real.pi ^ 2 * ∑ i : Fin d, Real.cos (Real.pi * x i)) * uVal := rfl

@[simp] lemma neumannScalarLagrangian_diffusivity (d : ℕ) (x : Euc[d]) (uVal : ℝ)
    (g z : Euc[d]) :
    neumannScalarLagrangian d x uVal g (neumannDiffusivity d x z) =
      neumannVariationalLagrangian d x uVal g z := rfl

/-- **Stochastic Variational Minimization for Section 4.2**: for $d \ge 1$ and
$Z \sim \mathrm{Unif}([0, 1]^d)$, `neumannExactSol d` minimizes the expected repaired variational
functional over all jointly $C^1$ fields $v : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$
(natural homogeneous Neumann boundary condition). -/
theorem neumannExactSol_stochastic_min_C1 {d : ℕ} [NeZero d]
    {v : Euc[d] → Euc[d] → ℝ} (hv : ContDiff ℝ 1 (fun p : Euc[d] × Euc[d] ↦ v p.1 p.2)) :
    let μZ := uniformDomainMeasure (unitCubeClosedSet d)
    scalarParamStochasticFunctional (unitCubeOpenSet d) μZ
        (neumannScalarLagrangian d) (neumannDiffusivity d) (neumannExactSol d) ≤
      scalarParamStochasticFunctional (unitCubeOpenSet d) μZ
        (neumannScalarLagrangian d) (neumannDiffusivity d) v := by
  intro μZ
  have hvol_z : volume (unitCubeClosedSet d) = 1 := by
    have hmp := PiLp.volume_preserving_ofLp (Fin d)
    have hvol_pi : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ ↦ volume) := rfl
    have hm : MeasurableSet (Set.pi univ fun _ : Fin d ↦ Icc (0 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [unitCubeClosedSet_eq_preimage, hmp.measure_preimage hm.nullMeasurableSet, hvol_pi,
      Measure.pi_pi]
    simp
  have hprobZ : IsProbabilityMeasure μZ :=
    isProbabilityMeasure_uniformDomainMeasure (by simp [hvol_z]) (by simp [hvol_z])
  have : IsFiniteMeasure ((volume : Measure Euc[d]).restrict (unitCubeOpenSet d)) :=
    isFiniteMeasure_restrict.2 (by simp [volume_unitCubeOpenSet])
  have hcomp_z : IsCompact (unitCubeClosedSet d) := isCompact_unitCubeClosedSet d
  have hmeas_z : MeasurableSet (unitCubeClosedSet d) := (isClosed_unitCubeClosedSet d).measurableSet
  have haeZ : ∀ᵐ z ∂μZ, z ∈ unitCubeClosedSet d := by
    have hemp : {a : Euc[d] | a ∉ unitCubeClosedSet d} ∩ unitCubeClosedSet d = ∅ := by
      ext x; simp
    rw [ae_iff,
      show μZ = (volume (unitCubeClosedSet d))⁻¹ • volume.restrict (unitCubeClosedSet d) from rfl,
      smul_apply, Measure.restrict_apply' hmeas_z, hemp, measure_empty, smul_zero]
  have hc_κ : Continuous (fun p : Euc[d] × Euc[d] ↦ neumannDiffusivity d p.1 p.2) := by
    simp only [neumannDiffusivity_def]
    exact continuous_const.add (ContDiff.sum (n := 0) fun i _ ↦
      (contDiff_eucCoord i).comp contDiff_snd).continuous
  have hc_sum : Continuous (fun p : Euc[d] × Euc[d] ↦ ∑ i : Fin d, Real.cos (Real.pi * p.1 i)) :=
    (ContDiff.sum (n := 0) fun i _ ↦ Real.contDiff_cos.comp
      (contDiff_const.mul ((contDiff_eucCoord i).comp contDiff_fst))).continuous
  have hne_κ : ∀ p ∈ unitCubeClosedSet d ×ˢ unitCubeClosedSet d,
      neumannDiffusivity d p.1 p.2 ≠ 0 := fun p hp ↦
    (neumannDiffusivity_pos_of_mem_unitCube p.1 hp.2).ne'
  have hc_u : ContinuousOn (fun p : Euc[d] × Euc[d] ↦ neumannExactSol d p.1 p.2)
      (unitCubeClosedSet d ×ˢ unitCubeClosedSet d) := by
    simp only [neumannExactSol_def]
    exact (hc_κ.continuousOn.inv₀ hne_κ).mul hc_sum.continuousOn
  have hc_gu : ContinuousOn (fun p : Euc[d] × Euc[d] ↦
      gradient (fun y ↦ neumannExactSol d y p.2) p.1)
      (unitCubeClosedSet d ×ˢ unitCubeClosedSet d) := by
    refine (PiLp.continuous_toLp 2 _).continuousOn.comp
      (continuousOn_pi.mpr fun i ↦ ?_) (mapsTo_univ _ _)
    refine (continuousOn_congr fun p _ ↦ gradient_neumannExactSol_apply p.1 p.2 i).mpr ?_
    exact ((continuousOn_const.mul (hc_κ.continuousOn.inv₀ hne_κ)).mul
      ((continuous_sin_pi i).comp continuous_fst).continuousOn).neg
  have hc_gv : Continuous (fun p : Euc[d] × Euc[d] ↦ gradient (fun y ↦ v y p.2) p.1) := by
    let inlEuc : Euc[d] →L[ℝ] Euc[d] × Euc[d] := ContinuousLinearMap.inl ℝ Euc[d] Euc[d]
    have hgrad_eq : ∀ p : Euc[d] × Euc[d], gradient (fun y ↦ v y p.2) p.1 =
        (InnerProductSpace.toDual ℝ Euc[d]).symm
          ((fderiv ℝ (fun q : Euc[d] × Euc[d] ↦ v q.1 q.2) p).comp inlEuc) := fun p ↦ by
      rw [gradient]; congr 1
      have hinl : HasFDerivAt (fun y : Euc[d] ↦ (y, p.2)) inlEuc p.1 :=
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).congr_fderiv
          (by ext v <;> simp [inlEuc])
      exact ((hv.differentiable one_ne_zero p).hasFDerivAt.comp p.1 hinl).fderiv
    simp_rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ Euc[d] (Euc[d] × Euc[d]) ℝ).flip inlEuc).continuous.comp
        (hv.continuous_fderiv one_ne_zero))
  have hae_prod : ∀ᵐ p ∂(volume.restrict (unitCubeOpenSet d)).prod μZ,
      p ∈ unitCubeClosedSet d ×ˢ unitCubeClosedSet d := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      ((isClosed_unitCubeClosedSet d).measurableSet.prod hmeas_z)]
    filter_upwards [ae_restrict_mem (isOpen_unitCubeOpenSet d).measurableSet] with x hx
    filter_upwards [haeZ] with z hz using ⟨unitCubeOpenSet_subset_closedSet d hx, hz⟩
  have hInt_u : Integrable (fun p : Euc[d] × Euc[d] ↦
      neumannScalarLagrangian d p.1 (neumannExactSol d p.1 p.2)
        (gradient (fun y ↦ neumannExactSol d y p.2) p.1) (neumannDiffusivity d p.1 p.2))
      ((volume.restrict (unitCubeOpenSet d)).prod μZ) := by
    let S := unitCubeClosedSet d ×ˢ unitCubeClosedSet d
    have hS_meas : MeasurableSet S := (isClosed_unitCubeClosedSet d).measurableSet.prod hmeas_z
    have hcont : ContinuousOn (fun p : Euc[d] × Euc[d] ↦
        neumannScalarLagrangian d p.1 (neumannExactSol d p.1 p.2)
          (gradient (fun y ↦ neumannExactSol d y p.2) p.1) (neumannDiffusivity d p.1 p.2))
        S := by
      simp only [neumannScalarLagrangian_def]
      exact (((continuousOn_const.mul hc_κ.continuousOn).mul (hc_gu.norm.pow 2)).add
        ((continuousOn_const.mul hc_κ.continuousOn).mul (hc_u.pow 2))).sub
        ((continuousOn_const.mul hc_sum.continuousOn).mul hc_u)
    have haesm : AEStronglyMeasurable (fun p : Euc[d] × Euc[d] ↦
        neumannScalarLagrangian d p.1 (neumannExactSol d p.1 p.2)
          (gradient (fun y ↦ neumannExactSol d y p.2) p.1) (neumannDiffusivity d p.1 p.2))
        ((volume.restrict (unitCubeOpenSet d)).prod μZ) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae_prod]
      exact hcont.aestronglyMeasurable hS_meas
    obtain ⟨C, hC⟩ :=
      ((isCompact_unitCubeClosedSet d).prod hcomp_z).exists_bound_of_continuousOn hcont
    exact Integrable.of_bound haesm C (by filter_upwards [hae_prod] with p hp using hC p hp)
  have hInt_v : Integrable (fun p : Euc[d] × Euc[d] ↦
      neumannScalarLagrangian d p.1 (v p.1 p.2)
        (gradient (fun y ↦ v y p.2) p.1) (neumannDiffusivity d p.1 p.2))
      ((volume.restrict (unitCubeOpenSet d)).prod μZ) := by
    have hcont : Continuous (fun p : Euc[d] × Euc[d] ↦
        neumannScalarLagrangian d p.1 (v p.1 p.2)
          (gradient (fun y ↦ v y p.2) p.1) (neumannDiffusivity d p.1 p.2)) := by
      simp only [neumannScalarLagrangian_def]
      exact (((continuous_const.mul hc_κ).mul (hc_gv.norm.pow 2)).add
        ((continuous_const.mul hc_κ).mul (hv.continuous.pow 2))).sub
        ((continuous_const.mul hc_sum).mul hv.continuous)
    obtain ⟨C, hC⟩ :=
      ((isCompact_unitCubeClosedSet d).prod hcomp_z).exists_bound_of_continuousOn
        hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (by filter_upwards [hae_prod] with p hp using hC p hp)
  rw [scalarParamStochasticFunctional_def, scalarParamStochasticFunctional_def]
  refine integral_mono_ae hInt_u.integral_prod_right hInt_v.integral_prod_right ?_
  filter_upwards [haeZ] with z hz
  simp only [neumannScalarLagrangian_diffusivity]
  exact (neumannExactSol_unique_min_C1 hz (hv.comp (contDiff_id.prodMk contDiff_const))).1

end NeumannDiscrepancyAndRepair

end Papers.arxiv_2206_00867
