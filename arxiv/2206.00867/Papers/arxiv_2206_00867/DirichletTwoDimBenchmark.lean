module

/-
Source paper attribution (adapted work):
Authors: Ting Wang, Jaroslaw Knap
Title: Stochastic Deep-Ritz for Parametric Uncertainty Quantification
Source: arXiv:2206.00867 (v3), https://arxiv.org/abs/2206.00867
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

public import Papers.arxiv_2206_00867.NeumannBenchmark
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Section 4.3: 2D Quadratic Elliptic Dirichlet Benchmark

Formalization of Section 4.3 of `arXiv:2206.00867v3`: the
2D quadratic elliptic Dirichlet benchmark on $(0, 1)^2$ with random diffusivity
$\kappa(x, Z) = 3 + Z_1 + Z_2$ for $Z \sim \mathrm{Unif}([-1, 1]^2)$.

## Main declarations

- `unitSquareOpens`, `coe_unitSquareOpens`: open unit square $(0, 1)^2 \subset \mathbb{R}^2$.
- `symmUnitSquareClosedSet`: symmetric parameter cube $[-1, 1]^2 \subset \mathbb{R}^2$.
- `dirichlet2DDiffusivity`, `dirichlet2DForcing`, `dirichlet2DExactSol`,
  `dirichlet2DLagrangian`: Section 4.3 diffusivity, forcing, exact solution, and Lagrangian.
- `dirichlet2DDiffusivity_bounds`, `dirichlet2DExactSol_eq_zero_on_frontier`,
  `contDiff_dirichlet2DExactSol`, `hasGradientAt_dirichlet2DExactSol`,
  `gradient_dirichlet2DExactSol_apply`, `dirichlet2DExactSol_strong_pde`: ellipticity,
  homogeneous Dirichlet boundary condition, smoothness, gradient, and strong PDE identity.
- `dirichlet2DExactSol_weak_form_w1p0`: weak formulation in `TauCeti.W1p0 volume unitSquareOpens 2`.
- `dirichlet2DExactSol_unique_min_C1`: unique deterministic $C^1(\mathbb{R}^2)$ minimization
  among functions vanishing on $\partial((0, 1)^2)$.
- `dirichlet2DExactSol_stochastic_min_C1`: expected bulk Deep-Ritz minimization over
  $Z \sim \mathrm{Unif}([-1, 1]^2)$.

## Source correspondence

From `arXiv:2206.00867v3` (`stochastic_deep_Ritz_final.tex`):
- `\label{sec:quadratic_Lagrangian}` (lines 859–938).

## Source notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Filter TopologicalSpace
open scoped Distributions ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2206_00867

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### Internal Calculus and Unit-Square Integration Helpers -/

section Helpers

private noncomputable def dirichletCoordCLM (i : Fin 2) : Euc[2] →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma dirichletCoordCLM_apply (i : Fin 2) (x : Euc[2]) : dirichletCoordCLM i x = x i := rfl
private lemma continuous_dirichletCoord (i : Fin 2) : Continuous (fun x : Euc[2] ↦ x i) :=
  (dirichletCoordCLM i).continuous
private lemma contDiff_dirichletCoord {r : WithTop ℕ∞} (i : Fin 2) :
    ContDiff ℝ r (fun x : Euc[2] ↦ x i) := (dirichletCoordCLM i).contDiff
private lemma continuous_cos_pi2 (i : Fin 2) :
    Continuous (fun x : Euc[2] ↦ Real.cos (Real.pi * x i)) :=
  Real.continuous_cos.comp (continuous_const.mul (continuous_dirichletCoord i))
private lemma continuous_sin_pi2 (i : Fin 2) :
    Continuous (fun x : Euc[2] ↦ Real.sin (Real.pi * x i)) :=
  Real.continuous_sin.comp (continuous_const.mul (continuous_dirichletCoord i))
private lemma continuous_quadEnergy2 (c : ℝ) {v : Euc[2] → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (fun x : Euc[2] ↦ c * ‖gradient v x‖ ^ 2) :=
  continuous_const.mul ((hv.continuous_gradient one_ne_zero).norm.pow 2)
private lemma integrableOn_unitSquare_of_continuous {g : Euc[2] → ℝ} (hg : Continuous g) :
    IntegrableOn g (unitCubeOpenSet 2) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_unitCubeClosedSet 2)).mono_set
    (unitCubeOpenSet_subset_closedSet 2)

private lemma hasDerivAt_update_euc2 (y : Euc[2]) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (Function.update y.ofLp i s))
      (WithLp.toLp 2 (Pi.single i 1)) t := by
  let c₀ : Euc[2] := WithLp.toLp 2 (Function.update y.ofLp i 0)
  let eᵢ : Euc[2] := WithLp.toLp 2 (Pi.single i 1)
  have hlin : (fun s : ℝ ↦ WithLp.toLp 2 (Function.update y.ofLp i s)) =
      fun s ↦ c₀ + id s • eᵢ := by ext s k; by_cases hk : k = i <;> simp [c₀, eᵢ, hk]
  rw [hlin]
  have h := ((hasDerivAt_id t).smul_const eᵢ).const_add c₀
  rwa [one_smul] at h

private lemma hasDerivAt_comp_update_euc2 {w : Euc[2] → ℝ} (hw : ContDiff ℝ 1 w)
    (y : Euc[2]) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ w (WithLp.toLp 2 (Function.update y.ofLp i s)))
      (gradient w (WithLp.toLp 2 (Function.update y.ofLp i t)) i) t := by
  let x₀ := WithLp.toLp 2 (Function.update y.ofLp i t)
  have h2 := ((hw.differentiable one_ne_zero x₀).hasGradientAt.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_update_euc2 y i t)
  have hin : ((InnerProductSpace.toDual ℝ Euc[2]) (gradient w x₀))
      (WithLp.toLp 2 (Pi.single i 1)) = gradient w x₀ i := by
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Pi.single_apply]
  rwa [hin] at h2

private lemma setIntegral_unitSquare_ibp_coord (i : Fin 2)
    {G : Euc[2] → ℝ} (hG : Continuous G) (F : Euc[2] → ℝ → ℝ)
    (hderiv : ∀ y ∈ unitCubeClosedSet 2, ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (F y) (G (WithLp.toLp 2 (Function.update y.ofLp i t))) t)
    (hend : ∀ y ∈ unitCubeClosedSet 2, F y 1 = F y 0) :
    (∫ x in unitCubeOpenSet 2, G x) = 0 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 2)
  have hm : MeasurableSet (Set.pi univ fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hemb : MeasurableEmbedding (WithLp.ofLp : Euc[2] → Fin 2 → ℝ) :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).measurableEmbedding
  have hvol_pi : (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ ↦ volume) := rfl
  have hopen_eq : unitCubeOpenSet 2 =
      WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) := by
    ext x; simp [unitCubeOpenSet_def]
  rw [hopen_eq]
  change (∫ x in WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1),
    (fun y : Fin 2 → ℝ ↦ G (WithLp.toLp 2 y)) x.ofLp) = 0
  rw [(hmp.restrict_preimage hm).integral_comp hemb
    (fun y : Fin 2 → ℝ ↦ G (WithLp.toLp 2 y))]
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  let μn : Measure (Fin 1 → ℝ) := Measure.pi (fun _ : Fin 1 ↦ μ₁)
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) i
  have hmp_e : MeasurePreserving e
      ((volume : Measure (Fin 2 → ℝ)).restrict (Set.pi univ fun _ ↦ Ioo (0 : ℝ) 1))
      (μ₁.prod μn) := by
    rw [hvol_pi, Measure.restrict_pi_pi]; exact measurePreserving_piFinSuccAbove (fun _ ↦ μ₁) i
  have hae_n : ∀ᵐ y' ∂μn, y' ∈ Set.pi univ (fun _ : Fin 1 ↦ Icc (0 : ℝ) 1) := by
    rw [ae_iff]; refine measure_mono_null (t := (Set.pi univ (fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1))ᶜ)
      (fun y' hy' h ↦ hy' fun j _ ↦ Ioo_subset_Icc_self (h j trivial)) ?_
    have hμn_eq : μn = (Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))).restrict
        (Set.pi univ fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1) := by
      dsimp only [μn, μ₁]; rw [Measure.restrict_pi_pi]
    rw [hμn_eq, Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
      compl_inter_self, measure_empty]
  have hInt : Integrable (fun p : ℝ × (Fin 1 → ℝ) ↦ G (WithLp.toLp 2 (e.symm p)))
      (μ₁.prod μn) := by
    have hcont_symm : Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ (e.symm p : Fin 2 → ℝ)) := by
      refine continuous_pi fun k ↦ ?_
      by_cases hk : k = i
      · subst k
        have hcoord : (fun p : ℝ × (Fin 1 → ℝ) ↦ e.symm p i) = fun p ↦ p.1 :=
          funext fun p ↦ by simp [e]
        rw [hcoord]; exact continuous_fst
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        have hcoord : (fun p : ℝ × (Fin 1 → ℝ) ↦ e.symm p (i.succAbove j)) = fun p ↦ p.2 j :=
          funext fun p ↦ by simp [e]
        rw [hcoord]; exact (continuous_apply j).comp continuous_snd
    have hcont : Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ G (WithLp.toLp 2 (e.symm p))) :=
      hG.comp ((PiLp.continuous_toLp 2 _).comp hcont_symm)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ_pi fun _ : Fin 1 ↦
      isCompact_Icc)).exists_bound_of_continuousOn hcont.continuousOn
    have hae : ∀ᵐ p ∂μ₁.prod μn,
        p ∈ Icc (0 : ℝ) 1 ×ˢ Set.pi univ (fun _ : Fin 1 ↦ Icc (0 : ℝ) 1) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem
        (isClosed_Icc.measurableSet.prod
          (MeasurableSet.univ_pi fun _ ↦ isClosed_Icc.measurableSet))]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      filter_upwards [hae_n] with y' hy' using ⟨Ioo_subset_Icc_self ht, hy'⟩
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (by filter_upwards [hae] with p hp using hC p hp)
  have heq : (∫ y in Set.pi univ (fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1), G (WithLp.toLp 2 y)) =
      ∫ y in Set.pi univ (fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1),
        G (WithLp.toLp 2 (e.symm (e y))) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y _ ↦ by simp
  rw [heq, hmp_e.integral_comp e.measurableEmbedding
    (fun p : ℝ × (Fin 1 → ℝ) ↦ G (WithLp.toLp 2 (e.symm p))),
    integral_prod_symm _ hInt]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_n] with y' hy'
  have hupd : ∀ t : ℝ, e.symm (t, y') =
      Function.update (WithLp.toLp 2 (e.symm (0, y'))).ofLp i t := by
    intro t; ext k
    by_cases hk : k = i
    · subst hk; simp [e]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp [e, hk]
  have hy0_cl : WithLp.toLp 2 (e.symm (0, y')) ∈ unitCubeClosedSet 2 := by
    intro k; by_cases hk : k = i
    · subst hk; simp [e]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simpa [e] using hy' j trivial
  let γ : ℝ → Euc[2] := fun t ↦
    WithLp.toLp 2 (Function.update (WithLp.toLp 2 (e.symm (0, y'))).ofLp i t)
  have hcγ : Continuous γ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.update i continuous_id)
  have hint : IntervalIntegrable (fun t ↦ G (γ t)) volume 0 1 :=
    (show Continuous (fun t ↦ G (γ t)) from hG.comp hcγ).intervalIntegrable 0 1
  have hupd_int : (∫ t in Ioo (0 : ℝ) 1, G (WithLp.toLp 2 (e.symm (t, y')))) =
      ∫ t in Ioo (0 : ℝ) 1,
        G (WithLp.toLp 2 (Function.update (WithLp.toLp 2 (e.symm (0, y'))).ofLp i t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [hupd t]
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (F (WithLp.toLp 2 (e.symm (0, y'))))
        (G (WithLp.toLp 2 (Function.update (WithLp.toLp 2 (e.symm (0, y'))).ofLp i t))) t :=
    hderiv _ hy0_cl
  dsimp only [μ₁]
  rw [hupd_int, MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hend _ hy0_cl, sub_self,
    Pi.zero_apply]

end Helpers

/-! ### Section 4.3: 2D Quadratic Elliptic Dirichlet Benchmark on $(0, 1)^2$ -/

section Dirichlet2DBenchmark

/-- Open unit square $(0, 1)^2 \subset \mathbb{R}^2$ bundled as `Opens Euc[2]`. -/
noncomputable def unitSquareOpens : Opens Euc[2] :=
  ⟨unitCubeOpenSet 2, isOpen_unitCubeOpenSet 2⟩
lemma coe_unitSquareOpens : (unitSquareOpens : Set Euc[2]) = unitCubeOpenSet 2 := rfl

/-- Symmetric noise parameter cube $[-1, 1]^2 \subset \mathbb{R}^2$ for Section 4.3. -/
def symmUnitSquareClosedSet : Set Euc[2] :=
  {z : Euc[2] | z 0 ∈ Icc (-1 : ℝ) 1 ∧ z 1 ∈ Icc (-1 : ℝ) 1}
lemma symmUnitSquareClosedSet_def :
    symmUnitSquareClosedSet = {z : Euc[2] | z 0 ∈ Icc (-1 : ℝ) 1 ∧ z 1 ∈ Icc (-1 : ℝ) 1} := rfl
@[simp, grind =] lemma mem_symmUnitSquareClosedSet_iff {z : Euc[2]} :
    z ∈ symmUnitSquareClosedSet ↔ z 0 ∈ Icc (-1 : ℝ) 1 ∧ z 1 ∈ Icc (-1 : ℝ) 1 := Iff.rfl

/-- Random diffusivity field $\kappa(x, z) = 3 + z_0 + z_1$ of Section 4.3. -/
def dirichlet2DDiffusivity (_x z : Euc[2]) : ℝ := 3 + z 0 + z 1
lemma dirichlet2DDiffusivity_def (x z : Euc[2]) : dirichlet2DDiffusivity x z = 3 + z 0 + z 1 := rfl
@[simp, grind =] lemma dirichlet2DDiffusivity_apply (x z : Euc[2]) :
    dirichlet2DDiffusivity x z = 3 + z 0 + z 1 := rfl

/-- Elliptic forcing $f(x) = 2\pi^2 \sin(\pi x_0) \sin(\pi x_1)$ of Section 4.3. -/
noncomputable def dirichlet2DForcing (x : Euc[2]) : ℝ :=
  2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)
lemma dirichlet2DForcing_def (x : Euc[2]) :
    dirichlet2DForcing x =
      2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl
@[simp, grind =] lemma dirichlet2DForcing_apply (x : Euc[2]) :
    dirichlet2DForcing x =
      2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Exact Dirichlet solution $u(x, z) = \kappa(x, z)^{-1} \sin(\pi x_0) \sin(\pi x_1)$ on
$(0, 1)^2$. -/
noncomputable def dirichlet2DExactSol (x z : Euc[2]) : ℝ :=
  (dirichlet2DDiffusivity x z)⁻¹ * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)
lemma dirichlet2DExactSol_def (x z : Euc[2]) :
    dirichlet2DExactSol x z =
      (dirichlet2DDiffusivity x z)⁻¹ * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl
@[simp, grind =] lemma dirichlet2DExactSol_apply (x z : Euc[2]) :
    dirichlet2DExactSol x z =
      (dirichlet2DDiffusivity x z)⁻¹ * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Quadratic elliptic Deep-Ritz Lagrangian for Section 4.3:
$I(x, u, g, \kappa) = \frac{1}{2} \kappa \|g\|^2 - f(x) u$. -/
noncomputable def dirichlet2DLagrangian (x : Euc[2]) (uVal : ℝ) (g : Euc[2]) (κ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * κ * ‖g‖ ^ 2 - dirichlet2DForcing x * uVal
lemma dirichlet2DLagrangian_def (x : Euc[2]) (uVal : ℝ) (g : Euc[2]) (κ : ℝ) :
    dirichlet2DLagrangian x uVal g κ =
      (1 / 2 : ℝ) * κ * ‖g‖ ^ 2 - dirichlet2DForcing x * uVal := rfl
@[simp, grind =] lemma dirichlet2DLagrangian_apply (x : Euc[2]) (uVal : ℝ) (g : Euc[2]) (κ : ℝ) :
    dirichlet2DLagrangian x uVal g κ =
      (1 / 2 : ℝ) * κ * ‖g‖ ^ 2 - dirichlet2DForcing x * uVal := rfl

/-- Uniform ellipticity bounds $1 \le \kappa(x, z) \le 5$ for $z_0, z_1 \in [-1, 1]$. -/
theorem dirichlet2DDiffusivity_bounds (x : Euc[2]) {z : Euc[2]}
    (hz0 : z 0 ∈ Icc (-1 : ℝ) 1) (hz1 : z 1 ∈ Icc (-1 : ℝ) 1) :
    1 ≤ dirichlet2DDiffusivity x z ∧ dirichlet2DDiffusivity x z ≤ 5 := by
  rw [dirichlet2DDiffusivity_def]; exact ⟨by linarith [hz0.1, hz1.1], by linarith [hz0.2, hz1.2]⟩

/-- Homogeneous Dirichlet boundary condition: $u(x, z) = 0$ for all
$x \in \partial((0, 1)^2)$ and $z \in \mathbb{R}^2$. -/
theorem dirichlet2DExactSol_eq_zero_on_frontier {x : Euc[2]}
    (hx : x ∈ frontier (unitSquareOpens : Set Euc[2])) (z : Euc[2]) :
    dirichlet2DExactSol x z = 0 := by
  rw [coe_unitSquareOpens, frontier, closure_unitCubeOpenSet,
    (isOpen_unitCubeOpenSet 2).interior_eq] at hx
  rcases hx with ⟨hcl, hnotopen⟩
  simp only [mem_unitCubeOpenSet_iff, not_forall] at hnotopen
  obtain ⟨i, hi⟩ := hnotopen
  have hface : x i = 0 ∨ x i = 1 := by
    by_cases h0 : x i = 0
    · exact Or.inl h0
    · by_cases h1 : x i = 1
      · exact Or.inr h1
      · exfalso; exact hi ⟨lt_of_le_of_ne (hcl i).1 (Ne.symm h0), lt_of_le_of_ne (hcl i).2 h1⟩
  fin_cases i
  · simp only [Fin.zero_eta] at hface
    rcases hface with h0 | h0
    · simp [h0]
    · simp [h0, Real.sin_pi]
  · simp only [Fin.mk_one] at hface
    rcases hface with h0 | h0
    · simp [h0]
    · simp [h0, Real.sin_pi]

/-- Smoothness (`ContDiff ℝ r` for every `r`) of `x ↦ dirichlet2DExactSol x z`. -/
theorem contDiff_dirichlet2DExactSol {r : WithTop ℕ∞} (z : Euc[2]) :
    ContDiff ℝ r (fun x : Euc[2] ↦ dirichlet2DExactSol x z) := by
  simp only [dirichlet2DExactSol_def, dirichlet2DDiffusivity_def]
  exact (contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul (contDiff_dirichletCoord 0)))).mul
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_dirichletCoord 1)))

/-- Exact spatial `HasGradientAt` for `dirichlet2DExactSol`. -/
theorem hasGradientAt_dirichlet2DExactSol (x z : Euc[2]) :
    HasGradientAt (fun y : Euc[2] ↦ dirichlet2DExactSol y z)
      (WithLp.toLp 2 ![
        Real.pi * (dirichlet2DDiffusivity x z)⁻¹ *
          Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1),
        Real.pi * (dirichlet2DDiffusivity x z)⁻¹ *
          Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)
      ]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let c : ℝ := (dirichlet2DDiffusivity x z)⁻¹
  have hs0 : HasFDerivAt (fun y : Euc[2] ↦ Real.sin (Real.pi * y 0))
      ((Real.cos (Real.pi * x 0) * Real.pi) • dirichletCoordCLM 0) x := by
    have h1 : HasFDerivAt (fun y : Euc[2] ↦ Real.pi * y 0) (Real.pi • dirichletCoordCLM 0) x :=
      ((dirichletCoordCLM 0).hasFDerivAt (x := x)).const_mul Real.pi
    have hc := (Real.hasDerivAt_sin (Real.pi * x 0)).comp_hasFDerivAt x h1
    refine hc.congr_fderiv ?_
    ext v; simp; ring
  have hs1 : HasFDerivAt (fun y : Euc[2] ↦ Real.sin (Real.pi * y 1))
      ((Real.cos (Real.pi * x 1) * Real.pi) • dirichletCoordCLM 1) x := by
    have h1 : HasFDerivAt (fun y : Euc[2] ↦ Real.pi * y 1) (Real.pi • dirichletCoordCLM 1) x :=
      ((dirichletCoordCLM 1).hasFDerivAt (x := x)).const_mul Real.pi
    have hc := (Real.hasDerivAt_sin (Real.pi * x 1)).comp_hasFDerivAt x h1
    refine hc.congr_fderiv ?_
    ext v; simp; ring
  have hprod : HasFDerivAt
      (fun y : Euc[2] ↦ Real.sin (Real.pi * y 0) * Real.sin (Real.pi * y 1))
      (Real.sin (Real.pi * x 0) •
          ((Real.cos (Real.pi * x 1) * Real.pi) • dirichletCoordCLM 1) +
        Real.sin (Real.pi * x 1) •
          ((Real.cos (Real.pi * x 0) * Real.pi) • dirichletCoordCLM 0)) x :=
    hs0.mul hs1
  have htot : HasFDerivAt (fun y : Euc[2] ↦ dirichlet2DExactSol y z)
      (c • (Real.sin (Real.pi * x 0) •
          ((Real.cos (Real.pi * x 1) * Real.pi) • dirichletCoordCLM 1) +
        Real.sin (Real.pi * x 1) •
          ((Real.cos (Real.pi * x 0) * Real.pi) • dirichletCoordCLM 0))) x := by
    simpa [dirichlet2DExactSol_def, c, mul_assoc] using hprod.const_mul c
  exact htot.congr_fderiv (by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, add_apply, dirichletCoordCLM_apply, c]
    ring)

/-- Coordinatewise spatial gradient of `dirichlet2DExactSol`. -/
theorem gradient_dirichlet2DExactSol_apply (x z : Euc[2]) (i : Fin 2) :
    gradient (fun y : Euc[2] ↦ dirichlet2DExactSol y z) x i =
      if i = 0 then
        Real.pi * (dirichlet2DDiffusivity x z)⁻¹ *
          Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)
      else
        Real.pi * (dirichlet2DDiffusivity x z)⁻¹ *
          Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by
  rw [(hasGradientAt_dirichlet2DExactSol x z).gradient, WithLp.ofLp_toLp]
  fin_cases i <;> simp

/-- **Strong Elliptic PDE Identity** for Section 4.3:
$-\sum_{i=0}^1 \partial_{x_i}(\kappa \partial_{x_i} u)(x, z) = f(x) =
2\pi^2 \sin(\pi x_0) \sin(\pi x_1)$. -/
theorem dirichlet2DExactSol_strong_pde (x z : Euc[2]) (hκ : dirichlet2DDiffusivity x z ≠ 0) :
    -∑ i : Fin 2, deriv (fun t : ℝ ↦
      dirichlet2DDiffusivity (WithLp.toLp 2 (Function.update x.ofLp i t)) z *
        gradient (fun y : Euc[2] ↦ dirichlet2DExactSol y z)
          (WithLp.toLp 2 (Function.update x.ofLp i t)) i) (x i) =
      dirichlet2DForcing x := by
  have hflux0 : (fun t : ℝ ↦
      dirichlet2DDiffusivity (WithLp.toLp 2 (Function.update x.ofLp 0 t)) z *
        gradient (fun y : Euc[2] ↦ dirichlet2DExactSol y z)
          (WithLp.toLp 2 (Function.update x.ofLp 0 t)) 0) =
      fun t ↦ Real.pi * Real.cos (Real.pi * t) * Real.sin (Real.pi * x 1) := by
    ext t; rw [gradient_dirichlet2DExactSol_apply]
    have hκ' : dirichlet2DDiffusivity (WithLp.toLp 2 (Function.update x.ofLp 0 t)) z =
        dirichlet2DDiffusivity x z := rfl
    rw [hκ']; simp only [↓reduceIte, Function.update_self, Function.update_of_ne one_ne_zero]
    field_simp [hκ]
  have hflux1 : (fun t : ℝ ↦
      dirichlet2DDiffusivity (WithLp.toLp 2 (Function.update x.ofLp 1 t)) z *
        gradient (fun y : Euc[2] ↦ dirichlet2DExactSol y z)
          (WithLp.toLp 2 (Function.update x.ofLp 1 t)) 1) =
      fun t ↦ Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * t) := by
    ext t; rw [gradient_dirichlet2DExactSol_apply]
    have hκ' : dirichlet2DDiffusivity (WithLp.toLp 2 (Function.update x.ofLp 1 t)) z =
        dirichlet2DDiffusivity x z := rfl
    rw [hκ']; simp only [one_ne_zero, ↓reduceIte, Function.update_self,
      Function.update_of_ne zero_ne_one]
    field_simp [hκ]
  have hd0 : deriv (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t) * Real.sin (Real.pi * x 1))
      (x 0) = -(Real.pi ^ 2) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi (x 0) := by
      simpa using (hasDerivAt_id (x 0)).const_mul Real.pi
    exact ((((Real.hasDerivAt_cos (Real.pi * x 0)).comp (x 0) h1).const_mul Real.pi).mul_const
      (Real.sin (Real.pi * x 1))).deriv.trans (by ring)
  have hd1 : deriv (fun t : ℝ ↦ Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * t))
      (x 1) = -(Real.pi ^ 2) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi (x 1) := by
      simpa using (hasDerivAt_id (x 1)).const_mul Real.pi
    exact (((Real.hasDerivAt_cos (Real.pi * x 1)).comp (x 1) h1).const_mul
      (Real.pi * Real.sin (Real.pi * x 0))).deriv.trans (by ring)
  rw [Fin.sum_univ_two, hflux0, hflux1, hd0, hd1, dirichlet2DForcing_def]; ring

private lemma continuous_dirichlet2DForcing : Continuous dirichlet2DForcing := by
  unfold dirichlet2DForcing
  exact (continuous_const.mul (continuous_sin_pi2 0)).mul (continuous_sin_pi2 1)

private lemma setIntegral_unitCubeOpenSet_dirichlet2D_ibp {w : Euc[2] → ℝ}
    (hw : ContDiff ℝ 1 w) (hbdry : ∀ x ∈ frontier (unitSquareOpens : Set Euc[2]), w x = 0)
    (i : Fin 2) :
    (∫ x in unitCubeOpenSet 2,
      (Real.pi * Real.cos (Real.pi * x i) * Real.sin (Real.pi * x (1 - i)) * gradient w x i -
        Real.pi ^ 2 * Real.sin (Real.pi * x i) * Real.sin (Real.pi * x (1 - i)) * w x)) = 0 := by
  have hcont : Continuous (fun x : Euc[2] ↦
      Real.pi * Real.cos (Real.pi * x i) * Real.sin (Real.pi * x (1 - i)) * gradient w x i -
        Real.pi ^ 2 * Real.sin (Real.pi * x i) * Real.sin (Real.pi * x (1 - i)) * w x) :=
    (((continuous_const.mul (continuous_cos_pi2 i)).mul (continuous_sin_pi2 (1 - i))).mul
      ((continuous_dirichletCoord i).comp (hw.continuous_gradient one_ne_zero))).sub
      (((continuous_const.mul (continuous_sin_pi2 i)).mul (continuous_sin_pi2 (1 - i))).mul
        hw.continuous)
  have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
  refine setIntegral_unitSquare_ibp_coord i hcont
    (fun y t ↦ Real.pi * Real.cos (Real.pi * t) * Real.sin (Real.pi * y (1 - i)) *
      w (WithLp.toLp 2 (Function.update y.ofLp i t))) (fun y _ t _ ↦ ?_) (fun y hy ↦ ?_)
  · have h1 : HasDerivAt (fun s ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have hcos0 : HasDerivAt (fun s ↦ Real.cos (Real.pi * s))
        (-Real.sin (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_cos (Real.pi * t)).comp t h1
    have hcos : HasDerivAt (fun s ↦ Real.pi * Real.cos (Real.pi * s) *
        Real.sin (Real.pi * y (1 - i)))
        (-(Real.pi ^ 2) * Real.sin (Real.pi * t) * Real.sin (Real.pi * y (1 - i))) t :=
      ((hcos0.const_mul Real.pi).mul_const (Real.sin (Real.pi * y (1 - i)))).congr_deriv (by ring)
    exact (hcos.mul (hasDerivAt_comp_update_euc2 hw y i t)).congr_deriv (by
      simp only [Function.update_self, Function.update_of_ne hne]; ring)
  · have hbd : ∀ t ∈ ({(0 : ℝ), 1} : Set ℝ),
        w (WithLp.toLp 2 (Function.update y.ofLp i t)) = 0 := by
      intro t ht; refine hbdry _ ?_
      rw [coe_unitSquareOpens, frontier, closure_unitCubeOpenSet,
        (isOpen_unitCubeOpenSet 2).interior_eq]
      refine ⟨fun k ↦ ?_, fun hopen ↦ ?_⟩
      · by_cases hk : k = i
        · subst hk; rcases ht with rfl | rfl <;> simp
        · simpa [hk] using hy k
      · have hi_mem := hopen i; rcases ht with rfl | rfl <;> simp at hi_mem
    rw [hbd 1 (Or.inr rfl), hbd 0 (Or.inl rfl), mul_zero, mul_zero]

private lemma integrableOn_dirichlet2D_flux_dot {w : Euc[2] → ℝ} (hw : ContDiff ℝ 1 w) :
    IntegrableOn (fun x : Euc[2] ↦
      Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) * gradient w x 0 +
      Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * gradient w x 1)
      (unitCubeOpenSet 2) volume :=
  integrableOn_unitSquare_of_continuous
    ((((continuous_const.mul (continuous_cos_pi2 0)).mul (continuous_sin_pi2 1)).mul
      ((continuous_dirichletCoord 0).comp (hw.continuous_gradient one_ne_zero))).add
      (((continuous_const.mul (continuous_sin_pi2 0)).mul (continuous_cos_pi2 1)).mul
        ((continuous_dirichletCoord 1).comp (hw.continuous_gradient one_ne_zero))))

private lemma setIntegral_unitCubeOpenSet_dirichlet2D_weak {w : Euc[2] → ℝ}
    (hw : ContDiff ℝ 1 w) (hbdry : ∀ x ∈ frontier (unitSquareOpens : Set Euc[2]), w x = 0) :
    (∫ x in unitCubeOpenSet 2,
      (Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) * gradient w x 0 +
        Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * gradient w x 1)) =
      ∫ x in unitCubeOpenSet 2, dirichlet2DForcing x * w x := by
  have hG : ∀ i : Fin 2, IntegrableOn (fun x : Euc[2] ↦
      Real.pi * Real.cos (Real.pi * x i) * Real.sin (Real.pi * x (1 - i)) * gradient w x i -
        Real.pi ^ 2 * Real.sin (Real.pi * x i) * Real.sin (Real.pi * x (1 - i)) * w x)
      (unitCubeOpenSet 2) volume := fun i ↦
    integrableOn_unitSquare_of_continuous
      ((((continuous_const.mul (continuous_cos_pi2 i)).mul (continuous_sin_pi2 (1 - i))).mul
        ((continuous_dirichletCoord i).comp (hw.continuous_gradient one_ne_zero))).sub
        (((continuous_const.mul (continuous_sin_pi2 i)).mul (continuous_sin_pi2 (1 - i))).mul
          hw.continuous))
  have hsplit : (fun x : Euc[2] ↦
      (Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) * gradient w x 0 +
        Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * gradient w x 1) -
      dirichlet2DForcing x * w x) =
    fun x : Euc[2] ↦
      (Real.pi * Real.cos (Real.pi * x (0 : Fin 2)) * Real.sin (Real.pi * x (1 - (0 : Fin 2))) *
          gradient w x (0 : Fin 2) -
        Real.pi ^ 2 * Real.sin (Real.pi * x (0 : Fin 2)) *
          Real.sin (Real.pi * x (1 - (0 : Fin 2))) * w x) +
      (Real.pi * Real.cos (Real.pi * x (1 : Fin 2)) * Real.sin (Real.pi * x (1 - (1 : Fin 2))) *
          gradient w x (1 : Fin 2) -
        Real.pi ^ 2 * Real.sin (Real.pi * x (1 : Fin 2)) *
          Real.sin (Real.pi * x (1 - (1 : Fin 2))) * w x) := by
    ext x; simp only [dirichlet2DForcing_def, sub_zero, sub_self]; ring
  have hfw : IntegrableOn (fun x : Euc[2] ↦ dirichlet2DForcing x * w x)
      (unitCubeOpenSet 2) volume :=
    integrableOn_unitSquare_of_continuous (continuous_dirichlet2DForcing.mul hw.continuous)
  apply sub_eq_zero.mp
  rw [← integral_sub (integrableOn_dirichlet2D_flux_dot hw) hfw,
    integral_congr_ae (Eventually.of_forall fun x ↦ congrFun hsplit x),
    integral_add (hG 0) (hG 1), setIntegral_unitCubeOpenSet_dirichlet2D_ibp hw hbdry 0,
    setIntegral_unitCubeOpenSet_dirichlet2D_ibp hw hbdry 1, add_zero]

/-- **Master Sobolev $W^{1,2}_0((0, 1)^2)$ Weak Form** for Section 4.3: for every
$z \in \mathbb{R}^2$ with $\kappa(0, z) \neq 0$ and every $w \in W^{1,2}_0((0, 1)^2)$,
$$\int_{(0, 1)^2} \kappa(x, z) \langle \nabla_x u(x, z), \nabla w(x) \rangle \, dx =
  \int_{(0, 1)^2} f(x) w(x) \, dx.$$ -/
theorem dirichlet2DExactSol_weak_form_w1p0 (z : Euc[2]) (hκ : dirichlet2DDiffusivity 0 z ≠ 0)
    (w : TauCeti.W1p0 volume unitSquareOpens 2) :
    (∫ x in (unitSquareOpens : Set Euc[2]),
        dirichlet2DDiffusivity x z *
          ⟪gradient (fun y ↦ dirichlet2DExactSol y z) x,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume unitSquareOpens 2) x⟫) =
      ∫ x in (unitSquareOpens : Set Euc[2]),
        dirichlet2DForcing x *
          TauCeti.W1p.value (w : TauCeti.W1p volume unitSquareOpens 2) x := by
  let μ := (volume : Measure Euc[2]).restrict (unitSquareOpens : Set Euc[2])
  have : IsFiniteMeasure μ := by
    dsimp only [μ]
    rw [coe_unitSquareOpens]; exact isFiniteMeasure_restrict.2 (by simp [volume_unitCubeOpenSet])
  let flux : Euc[2] → Euc[2] := fun x ↦ WithLp.toLp 2 ![
    Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1),
    Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)
  ]
  have hflux_eq : ∀ x : Euc[2],
      dirichlet2DDiffusivity x z • gradient (fun y ↦ dirichlet2DExactSol y z) x =
        flux x := fun x ↦ by
    ext i; have hκx : dirichlet2DDiffusivity x z = dirichlet2DDiffusivity 0 z := rfl
    rw [PiLp.smul_apply, smul_eq_mul, gradient_dirichlet2DExactSol_apply, hκx]
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, flux, Matrix.cons_val_zero]
      field_simp [hκ]
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, flux, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp [hκ]
  have hflux_cont : Continuous flux := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_const.mul (continuous_cos_pi2 0)).mul (continuous_sin_pi2 1)
    · exact (continuous_const.mul (continuous_sin_pi2 0)).mul (continuous_cos_pi2 1)
  obtain ⟨Cf, hCf⟩ :=
    (isCompact_unitCubeClosedSet 2).exists_bound_of_continuousOn hflux_cont.continuousOn
  obtain ⟨Cg, hCg⟩ :=
    (isCompact_unitCubeClosedSet 2).exists_bound_of_continuousOn
      continuous_dirichlet2DForcing.continuousOn
  have hae_cl : ∀ᵐ x ∂μ, x ∈ unitCubeClosedSet 2 := by
    filter_upwards [ae_restrict_mem (isOpen_unitCubeOpenSet 2).measurableSet] with x hx
      using unitCubeOpenSet_subset_closedSet 2 hx
  have hFluxMem : MemLp flux 2 μ :=
    MemLp.of_bound hflux_cont.aestronglyMeasurable Cf
      (by filter_upwards [hae_cl] with x hx using hCf x hx)
  have hForcMem : MemLp dirichlet2DForcing 2 μ :=
    MemLp.of_bound continuous_dirichlet2DForcing.aestronglyMeasurable Cg
      (by filter_upwards [hae_cl] with x hx using hCg x hx)
  let Φ₁ : TauCeti.W1p volume unitSquareOpens 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hFluxMem.toLp _)).comp TauCeti.W1p.gradientL
  let Φ₂ : TauCeti.W1p volume unitSquareOpens 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hForcMem.toLp _)).comp TauCeti.W1p.valueL
  have hΦ₁ : ∀ v : TauCeti.W1p volume unitSquareOpens 2,
      Φ₁ v = ∫ x in (unitSquareOpens : Set Euc[2]),
        dirichlet2DDiffusivity x z *
          ⟪gradient (fun y ↦ dirichlet2DExactSol y z) x, TauCeti.W1p.gradient v x⟫ := fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply, innerSL_apply_apply,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [hFluxMem.coeFn_toLp] with x hx
    rw [hx, ← hflux_eq x, real_inner_smul_left]
  have hΦ₂ : ∀ v : TauCeti.W1p volume unitSquareOpens 2,
      Φ₂ v = ∫ x in (unitSquareOpens : Set Euc[2]),
        dirichlet2DForcing x * TauCeti.W1p.value v x := fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply, innerSL_apply_apply,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [hForcMem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have htest : ∀ φ : 𝓓(unitSquareOpens, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpens 2 φ ∈
        {v : TauCeti.W1p volume unitSquareOpens 2 | Φ₁ v = Φ₂ v} := fun φ ↦ by
    change Φ₁ _ = Φ₂ _; rw [hΦ₁, hΦ₂]
    have hgrad_ae : (TauCeti.W1p.gradient
        (TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpens 2 φ) : Euc[2] → Euc[2])
        =ᵐ[μ] gradient (φ : Euc[2] → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := unitSquareOpens) 2 φ
    have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae
      (mu := volume) (Omega := unitSquareOpens) (p := 2) φ
    have hlhs : (∫ x in (unitSquareOpens : Set Euc[2]), dirichlet2DDiffusivity x z *
          ⟪gradient (fun y ↦ dirichlet2DExactSol y z) x,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpens 2 φ) x⟫) =
        ∫ x in unitCubeOpenSet 2,
          (Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
              gradient (φ : Euc[2] → ℝ) x 0 +
            Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
              gradient (φ : Euc[2] → ℝ) x 1) := by
      refine integral_congr_ae ?_; filter_upwards [hgrad_ae] with x hx
      rw [hx, ← real_inner_smul_left, hflux_eq x, EuclideanSpace.inner_eq_star_dotProduct]
      simp [flux, dotProduct, Fin.sum_univ_two]; ring
    have hrhs : (∫ x in (unitSquareOpens : Set Euc[2]), dirichlet2DForcing x *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpens 2 φ) x) =
        ∫ x in unitCubeOpenSet 2, dirichlet2DForcing x * (φ : Euc[2] → ℝ) x := by
      refine integral_congr_ae ?_; filter_upwards [hval_ae] with x hx using by rw [hx]
    have hφ_bdry : ∀ x ∈ frontier (unitSquareOpens : Set Euc[2]), (φ : Euc[2] → ℝ) x = 0 :=
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ by
        rw [coe_unitSquareOpens] at hx
        exact hx.2 (by rw [(isOpen_unitCubeOpenSet 2).interior_eq]; exact φ.tsupport_subset h)
    rw [hlhs, hrhs]
    exact setIntegral_unitCubeOpenSet_dirichlet2D_weak
      (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) hφ_bdry
  have hw := TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq Φ₁.continuous Φ₂.continuous)
    htest w.2
  change Φ₁ w.1 = Φ₂ w.1 at hw; rwa [hΦ₁, hΦ₂] at hw

/-- **Unique $C^1(\mathbb{R}^2)$ Variational Minimization for Section 4.3**: for every
$z \in [-1, 1]^2$ and every $v \in C^1(\mathbb{R}^2)$ vanishing on $\partial((0, 1)^2)$,
`dirichlet2DExactSol · z` uniquely minimizes the Section 4.3 energy on $[0, 1]^2$. -/
theorem dirichlet2DExactSol_unique_min_C1 {z : Euc[2]} (hz : z ∈ symmUnitSquareClosedSet)
    {v : Euc[2] → ℝ} (hv : ContDiff ℝ 1 v)
    (hbdry : ∀ x ∈ frontier (unitSquareOpens : Set Euc[2]), v x = 0) :
    (∫ x in (unitSquareOpens : Set Euc[2]), dirichlet2DLagrangian x
        (dirichlet2DExactSol x z) (gradient (fun y ↦ dirichlet2DExactSol y z) x)
        (dirichlet2DDiffusivity x z)) ≤
      (∫ x in (unitSquareOpens : Set Euc[2]), dirichlet2DLagrangian x
        (v x) (gradient v x) (dirichlet2DDiffusivity x z)) ∧
    ((∫ x in (unitSquareOpens : Set Euc[2]), dirichlet2DLagrangian x
        (v x) (gradient v x) (dirichlet2DDiffusivity x z)) =
      (∫ x in (unitSquareOpens : Set Euc[2]), dirichlet2DLagrangian x
        (dirichlet2DExactSol x z) (gradient (fun y ↦ dirichlet2DExactSol y z) x)
        (dirichlet2DDiffusivity x z)) ↔
      ∀ x ∈ unitCubeClosedSet 2, v x = dirichlet2DExactSol x z) := by
  let κ : ℝ := dirichlet2DDiffusivity 0 z
  have hκpos : 0 < κ := by linarith [(dirichlet2DDiffusivity_bounds 0 hz.1 hz.2).1]
  let u₀ : Euc[2] → ℝ := fun y ↦ dirichlet2DExactSol y z
  let w : Euc[2] → ℝ := fun y ↦ v y - u₀ y
  have hu₀ : ContDiff ℝ 1 u₀ := contDiff_dirichlet2DExactSol z
  have hw : ContDiff ℝ 1 w := hv.sub hu₀
  have hw_bdry : ∀ x ∈ frontier (unitSquareOpens : Set Euc[2]), w x = 0 := fun x hx ↦ by
    simp only [w, u₀, hbdry x hx, dirichlet2DExactSol_eq_zero_on_frontier hx z, sub_self]
  have hgrad_v : ∀ x, gradient v x = gradient u₀ x + gradient w x := fun x ↦ by
    have hv_eq : v = u₀ + w := by ext y; simp [w]
    rw [hv_eq, TauCeti.gradient_add (hu₀.differentiable one_ne_zero x)
      (hw.differentiable one_ne_zero x)]
  have hpt : ∀ x,
      dirichlet2DLagrangian x (v x) (gradient v x) (dirichlet2DDiffusivity x z) -
        dirichlet2DLagrangian x (u₀ x) (gradient u₀ x) (dirichlet2DDiffusivity x z) =
      ((Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) * gradient w x 0 +
          Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * gradient w x 1) -
        dirichlet2DForcing x * w x) + (1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 := fun x ↦ by
    have hv_val : v x = u₀ x + w x := by simp [w]
    have hκx : dirichlet2DDiffusivity x z = κ := rfl
    rw [dirichlet2DLagrangian_def, dirichlet2DLagrangian_def, hgrad_v x, hv_val,
      norm_add_sq_real, hκx]
    have hkin : κ * ⟪gradient u₀ x, gradient w x⟫ =
        Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) * gradient w x 0 +
          Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * gradient w x 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, u₀, gradient_dirichlet2DExactSol_apply, ↓reduceIte, one_ne_zero, hκx]
      field_simp [hκpos.ne']
    linarith [show (1 / 2 : ℝ) * κ * (‖gradient u₀ x‖ ^ 2 + 2 * ⟪gradient u₀ x, gradient w x⟫ +
        ‖gradient w x‖ ^ 2) - dirichlet2DForcing x * (u₀ x + w x) -
      ((1 / 2 : ℝ) * κ * ‖gradient u₀ x‖ ^ 2 - dirichlet2DForcing x * u₀ x) =
      (κ * ⟪gradient u₀ x, gradient w x⟫ - dirichlet2DForcing x * w x) +
        (1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 by ring]
  have hIv : IntegrableOn (fun x ↦ dirichlet2DLagrangian x (v x) (gradient v x)
      (dirichlet2DDiffusivity x z)) (unitCubeOpenSet 2) volume :=
    integrableOn_unitSquare_of_continuous (by
      simp only [dirichlet2DLagrangian_def]
      exact (continuous_quadEnergy2 ((1 / 2 : ℝ) * κ) hv).sub
        (continuous_dirichlet2DForcing.mul hv.continuous))
  have hIu : IntegrableOn (fun x ↦ dirichlet2DLagrangian x (u₀ x) (gradient u₀ x)
      (dirichlet2DDiffusivity x z)) (unitCubeOpenSet 2) volume :=
    integrableOn_unitSquare_of_continuous (by
      simp only [dirichlet2DLagrangian_def]
      exact (continuous_quadEnergy2 ((1 / 2 : ℝ) * κ) hu₀).sub
        (continuous_dirichlet2DForcing.mul hu₀.continuous))
  have hquad_int : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2)
      (unitCubeOpenSet 2) volume :=
    integrableOn_unitSquare_of_continuous (continuous_quadEnergy2 ((1 / 2 : ℝ) * κ) hw)
  have hfw_int : IntegrableOn (fun x : Euc[2] ↦ dirichlet2DForcing x * w x)
      (unitCubeOpenSet 2) volume :=
    integrableOn_unitSquare_of_continuous (continuous_dirichlet2DForcing.mul hw.continuous)
  have hlin_int : IntegrableOn (fun x : Euc[2] ↦
      (Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) * gradient w x 0 +
        Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * gradient w x 1) -
      dirichlet2DForcing x * w x) (unitCubeOpenSet 2) volume :=
    (integrableOn_dirichlet2D_flux_dot hw).sub hfw_int
  have hlin_zero : (∫ x in unitCubeOpenSet 2,
      ((Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) * gradient w x 0 +
        Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * gradient w x 1) -
      dirichlet2DForcing x * w x)) = 0 := by
    rw [integral_sub (integrableOn_dirichlet2D_flux_dot hw) hfw_int]
    exact sub_eq_zero.mpr (setIntegral_unitCubeOpenSet_dirichlet2D_weak hw hw_bdry)
  have hexcess :
      (∫ x in (unitSquareOpens : Set Euc[2]), dirichlet2DLagrangian x (v x) (gradient v x)
        (dirichlet2DDiffusivity x z)) -
      (∫ x in (unitSquareOpens : Set Euc[2]), dirichlet2DLagrangian x (u₀ x) (gradient u₀ x)
        (dirichlet2DDiffusivity x z)) =
      ∫ x in unitCubeOpenSet 2, (1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 := by
    rw [coe_unitSquareOpens, ← integral_sub hIv hIu, integral_congr_ae (Eventually.of_forall hpt),
      integral_add hlin_int hquad_int, hlin_zero, zero_add]
  have hquad_nn : 0 ≤ ∫ x in unitCubeOpenSet 2, (1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 :=
    integral_nonneg fun _ ↦ by positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq_on ↦ ?_⟩⟩
  · have hae0 : ∀ᵐ x ∂volume.restrict (unitCubeOpenSet 2),
        (1 / 2 : ℝ) * κ * ‖gradient w x‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
        hquad_int).mp (by linarith)
    have hgrad_open : EqOn (gradient w) 0 (unitCubeOpenSet 2) :=
      Measure.eqOn_of_ae_eq (by
        filter_upwards [hae0] with x hx
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left
          (mul_ne_zero (by norm_num) hκpos.ne'))))
        (hw.continuous_gradient one_ne_zero).continuousOn continuousOn_const
        (by rw [(isOpen_unitCubeOpenSet 2).interior_eq]; exact subset_closure)
    have hconv : Convex ℝ (unitCubeOpenSet 2) := by
      intro x hx y hy a b ha hb hab i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · by_cases hb0 : b = 0
        · rw [hb0, show a = 1 by linarith, one_mul, zero_mul, add_zero]; exact (hx i).1
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx i).1.le)
            (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) (hy i).1)
      · by_cases ha0 : a = 0
        · rw [ha0, show b = 1 by linarith, zero_mul, one_mul, zero_add]; exact (hy i).2
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hax : a * x i < a * 1 := mul_lt_mul_of_pos_left (hx i).2 ha_pos
          have hby : b * y i ≤ b * 1 := mul_le_mul_of_nonneg_left (hy i).2.le hb
          linarith
    have hw_const :
        ∀ x ∈ unitCubeOpenSet 2, w x = w (WithLp.toLp 2 (fun _ ↦ 1 / 2)) := by
      have hmid : WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ unitCubeOpenSet 2 :=
        fun _ ↦ by simp; norm_num
      intro x hx
      refine hconv.is_const_of_fderivWithin_eq_zero
        (hw.differentiable one_ne_zero).differentiableOn (fun y hy ↦ ?_) hx hmid
      rw [fderivWithin_of_isOpen (isOpen_unitCubeOpenSet 2) hy]
      have hfd := (hw.differentiable one_ne_zero y).hasGradientAt
      rw [hgrad_open hy, Pi.zero_apply] at hfd
      simpa using HasFDerivAt.fderiv hfd
    have hw_cl : EqOn w (fun _ ↦ w (WithLp.toLp 2 (fun _ ↦ 1 / 2))) (unitCubeClosedSet 2) := by
      rw [← closure_unitCubeOpenSet]
      exact (isClosed_eq hw.continuous continuous_const).closure_subset_iff.mpr hw_const
    have h0_fr : (0 : Euc[2]) ∈ frontier (unitSquareOpens : Set Euc[2]) := by
      rw [coe_unitSquareOpens, frontier, closure_unitCubeOpenSet,
        (isOpen_unitCubeOpenSet 2).interior_eq]
      exact ⟨fun _ ↦ by simp, fun h ↦ by have := (h 0).1; simp at this⟩
    have hconst0 : w (WithLp.toLp 2 (fun _ ↦ 1 / 2)) = 0 := by
      have := hw_cl (fun _ ↦ by simp : (0 : Euc[2]) ∈ unitCubeClosedSet 2)
      rwa [hw_bdry 0 h0_fr, eq_comm] at this
    intro x hx; exact sub_eq_zero.mp ((hw_cl hx).trans hconst0)
  · refine setIntegral_congr_fun (isOpen_unitCubeOpenSet 2).measurableSet fun x hx ↦ ?_
    have hev : v =ᶠ[𝓝 x] u₀ :=
      Filter.eventuallyEq_of_mem ((isOpen_unitCubeOpenSet 2).mem_nhds hx)
        fun y hy ↦ heq_on y (unitCubeOpenSet_subset_closedSet 2 hy)
    have hgrad : gradient v x = gradient u₀ x := by rw [gradient, gradient, hev.fderiv_eq]
    rw [heq_on x (unitCubeOpenSet_subset_closedSet 2 hx), hgrad]

/-- **Stochastic Variational Minimization for Section 4.3**: for $Z \sim \mathrm{Unif}([-1, 1]^2)$,
`dirichlet2DExactSol` minimizes the expected bulk Deep-Ritz functional over all jointly $C^1$
fields $v : \mathbb{R}^2 \times \mathbb{R}^2 \to \mathbb{R}$ vanishing on $\partial((0, 1)^2)$
for every $z \in [-1, 1]^2$. -/
theorem dirichlet2DExactSol_stochastic_min_C1
    {v : Euc[2] → Euc[2] → ℝ} (hv : ContDiff ℝ 1 (fun p : Euc[2] × Euc[2] ↦ v p.1 p.2))
    (hbdry : ∀ z ∈ symmUnitSquareClosedSet,
      ∀ x ∈ frontier (unitSquareOpens : Set Euc[2]), v x z = 0) :
    let μZ := uniformDomainMeasure symmUnitSquareClosedSet
    scalarParamStochasticFunctional (unitSquareOpens : Set Euc[2]) μZ
        dirichlet2DLagrangian dirichlet2DDiffusivity dirichlet2DExactSol ≤
      scalarParamStochasticFunctional (unitSquareOpens : Set Euc[2]) μZ
        dirichlet2DLagrangian dirichlet2DDiffusivity v := by
  intro μZ
  have hsetZ : symmUnitSquareClosedSet =
      WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Icc (-1 : ℝ) 1) := by
    ext z
    simp only [mem_symmUnitSquareClosedSet_iff, mem_preimage, Set.mem_pi, mem_univ,
      forall_true_left, Fin.forall_fin_two]
  have hvol : volume symmUnitSquareClosedSet = 4 := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 2)
    have hvol_pi : (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ ↦ volume) := rfl
    have hm : MeasurableSet (Set.pi univ fun _ : Fin 2 ↦ Icc (-1 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [hsetZ, hmp.measure_preimage hm.nullMeasurableSet, hvol_pi, Measure.pi_pi,
      Fin.prod_univ_two, Real.volume_Icc]
    norm_num
  have hprobZ : IsProbabilityMeasure μZ :=
    isProbabilityMeasure_uniformDomainMeasure (by simp [hvol]) (by simp [hvol])
  have : IsFiniteMeasure ((volume : Measure Euc[2]).restrict (unitSquareOpens : Set Euc[2])) := by
    rw [coe_unitSquareOpens]; exact isFiniteMeasure_restrict.2 (by simp [volume_unitCubeOpenSet])
  have hcomp_z : IsCompact symmUnitSquareClosedSet := by
    rw [hsetZ]; exact (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmeas_z : MeasurableSet symmUnitSquareClosedSet := hcomp_z.isClosed.measurableSet
  have haeZ : ∀ᵐ z ∂μZ, z ∈ symmUnitSquareClosedSet := by
    have hemp : {a : Euc[2] | a ∉ symmUnitSquareClosedSet} ∩ symmUnitSquareClosedSet = ∅ := by
      ext x; simp
    rw [ae_iff,
      show μZ = (volume symmUnitSquareClosedSet)⁻¹ • volume.restrict symmUnitSquareClosedSet
        from rfl, smul_apply, Measure.restrict_apply' hmeas_z, hemp, measure_empty, smul_zero]
  have hc_κ : Continuous (fun p : Euc[2] × Euc[2] ↦ dirichlet2DDiffusivity p.1 p.2) := by
    simp only [dirichlet2DDiffusivity_def]
    exact (continuous_const.add ((continuous_dirichletCoord 0).comp continuous_snd)).add
      ((continuous_dirichletCoord 1).comp continuous_snd)
  have hc_f : Continuous (fun p : Euc[2] × Euc[2] ↦ dirichlet2DForcing p.1) :=
    continuous_dirichlet2DForcing.comp continuous_fst
  have hne_κ : ∀ p ∈ unitCubeClosedSet 2 ×ˢ symmUnitSquareClosedSet,
      dirichlet2DDiffusivity p.1 p.2 ≠ 0 := fun p hp ↦ by
    linarith [(dirichlet2DDiffusivity_bounds p.1 hp.2.1 hp.2.2).1]
  have hc_u : ContinuousOn (fun p : Euc[2] × Euc[2] ↦ dirichlet2DExactSol p.1 p.2)
      (unitCubeClosedSet 2 ×ˢ symmUnitSquareClosedSet) := by
    simp only [dirichlet2DExactSol_def]
    exact ((hc_κ.continuousOn.inv₀ hne_κ).mul
      ((continuous_sin_pi2 0).comp continuous_fst).continuousOn).mul
      ((continuous_sin_pi2 1).comp continuous_fst).continuousOn
  have hc_gu : ContinuousOn (fun p : Euc[2] × Euc[2] ↦
      gradient (fun y ↦ dirichlet2DExactSol y p.2) p.1)
      (unitCubeClosedSet 2 ×ˢ symmUnitSquareClosedSet) := by
    refine (PiLp.continuous_toLp 2 _).continuousOn.comp
      (continuousOn_pi.mpr fun i ↦ ?_) (mapsTo_univ _ _)
    refine (continuousOn_congr fun p _ ↦ gradient_dirichlet2DExactSol_apply p.1 p.2 i).mpr ?_
    fin_cases i
    · simp only [Fin.mk_eq_zero, ↓reduceIte]
      exact ((continuousOn_const.mul (hc_κ.continuousOn.inv₀ hne_κ)).mul
        ((continuous_cos_pi2 0).comp continuous_fst).continuousOn).mul
        ((continuous_sin_pi2 1).comp continuous_fst).continuousOn
    · simp only [Fin.mk_eq_zero, one_ne_zero, ↓reduceIte]
      exact ((continuousOn_const.mul (hc_κ.continuousOn.inv₀ hne_κ)).mul
        ((continuous_sin_pi2 0).comp continuous_fst).continuousOn).mul
        ((continuous_cos_pi2 1).comp continuous_fst).continuousOn
  have hc_gv : Continuous (fun p : Euc[2] × Euc[2] ↦ gradient (fun y ↦ v y p.2) p.1) := by
    let inlEuc : Euc[2] →L[ℝ] Euc[2] × Euc[2] := ContinuousLinearMap.inl ℝ Euc[2] Euc[2]
    have hgrad_eq : ∀ p : Euc[2] × Euc[2], gradient (fun y ↦ v y p.2) p.1 =
        (InnerProductSpace.toDual ℝ Euc[2]).symm
          ((fderiv ℝ (fun q : Euc[2] × Euc[2] ↦ v q.1 q.2) p).comp inlEuc) := fun p ↦ by
      rw [gradient]; congr 1
      have hinl : HasFDerivAt (fun y : Euc[2] ↦ (y, p.2)) inlEuc p.1 :=
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).congr_fderiv
          (by ext v <;> simp [inlEuc])
      exact ((hv.differentiable one_ne_zero p).hasFDerivAt.comp p.1 hinl).fderiv
    simp_rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ Euc[2]).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ Euc[2] (Euc[2] × Euc[2]) ℝ).flip inlEuc).continuous.comp
        (hv.continuous_fderiv one_ne_zero))
  have hae_prod : ∀ᵐ p ∂(volume.restrict (unitSquareOpens : Set Euc[2])).prod μZ,
      p ∈ unitCubeClosedSet 2 ×ˢ symmUnitSquareClosedSet := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      ((isClosed_unitCubeClosedSet 2).measurableSet.prod hmeas_z)]
    filter_upwards [ae_restrict_mem (isOpen_unitCubeOpenSet 2).measurableSet] with x hx
    filter_upwards [haeZ] with z hz using ⟨unitCubeOpenSet_subset_closedSet 2 hx, hz⟩
  have hInt_u : Integrable (fun p : Euc[2] × Euc[2] ↦
      dirichlet2DLagrangian p.1 (dirichlet2DExactSol p.1 p.2)
        (gradient (fun y ↦ dirichlet2DExactSol y p.2) p.1) (dirichlet2DDiffusivity p.1 p.2))
      ((volume.restrict (unitSquareOpens : Set Euc[2])).prod μZ) := by
    let S := unitCubeClosedSet 2 ×ˢ symmUnitSquareClosedSet
    have hS_meas : MeasurableSet S := (isClosed_unitCubeClosedSet 2).measurableSet.prod hmeas_z
    have hcont : ContinuousOn (fun p : Euc[2] × Euc[2] ↦
        dirichlet2DLagrangian p.1 (dirichlet2DExactSol p.1 p.2)
          (gradient (fun y ↦ dirichlet2DExactSol y p.2) p.1) (dirichlet2DDiffusivity p.1 p.2))
        S := by
      simp only [dirichlet2DLagrangian_def]
      exact ((continuousOn_const.mul hc_κ.continuousOn).mul (hc_gu.norm.pow 2)).sub
        (hc_f.continuousOn.mul hc_u)
    have haesm : AEStronglyMeasurable (fun p : Euc[2] × Euc[2] ↦
        dirichlet2DLagrangian p.1 (dirichlet2DExactSol p.1 p.2)
          (gradient (fun y ↦ dirichlet2DExactSol y p.2) p.1) (dirichlet2DDiffusivity p.1 p.2))
        ((volume.restrict (unitSquareOpens : Set Euc[2])).prod μZ) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae_prod]
      exact hcont.aestronglyMeasurable hS_meas
    obtain ⟨C, hC⟩ :=
      ((isCompact_unitCubeClosedSet 2).prod hcomp_z).exists_bound_of_continuousOn hcont
    exact Integrable.of_bound haesm C (by filter_upwards [hae_prod] with p hp using hC p hp)
  have hInt_v : Integrable (fun p : Euc[2] × Euc[2] ↦
      dirichlet2DLagrangian p.1 (v p.1 p.2)
        (gradient (fun y ↦ v y p.2) p.1) (dirichlet2DDiffusivity p.1 p.2))
      ((volume.restrict (unitSquareOpens : Set Euc[2])).prod μZ) := by
    have hcont : Continuous (fun p : Euc[2] × Euc[2] ↦
        dirichlet2DLagrangian p.1 (v p.1 p.2)
          (gradient (fun y ↦ v y p.2) p.1) (dirichlet2DDiffusivity p.1 p.2)) := by
      simp only [dirichlet2DLagrangian_def]
      exact ((continuous_const.mul hc_κ).mul (hc_gv.norm.pow 2)).sub (hc_f.mul hv.continuous)
    obtain ⟨C, hC⟩ :=
      ((isCompact_unitCubeClosedSet 2).prod hcomp_z).exists_bound_of_continuousOn
        hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (by filter_upwards [hae_prod] with p hp using hC p hp)
  rw [scalarParamStochasticFunctional_def, scalarParamStochasticFunctional_def]
  refine integral_mono_ae hInt_u.integral_prod_right hInt_v.integral_prod_right ?_
  filter_upwards [haeZ] with z hz
  exact (dirichlet2DExactSol_unique_min_C1 hz
    (hv.comp (contDiff_id.prodMk contDiff_const)) (hbdry z hz)).1

end Dirichlet2DBenchmark

end Papers.arxiv_2206_00867
