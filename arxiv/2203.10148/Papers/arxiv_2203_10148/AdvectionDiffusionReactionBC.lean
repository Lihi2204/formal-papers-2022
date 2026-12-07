module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Kamel Riahi, "PiTSBiCG: Parallel in
   Time Stable Bi-Conjugate Gradient Algorithm", arXiv:2203.10148,
   https://arxiv.org/abs/2203.10148. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10148.AdvectionDiffusionReaction

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Eq. (9) Boundary Conditions, Time-Space Coefficients, and Overdetermination

Companion to `Papers.arxiv_2203_10148.AdvectionDiffusionReaction` addressing the full generality of
Eq. (9) in Section 4 (`Numerical evidences`) of Mohamed Kamel Riahi, *PiTSBiCG: Parallel in Time
Stable Bi-Conjugate Gradient Algorithm* (`arXiv:2203.10148v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_10148.volume_unitSquareDomain`,
  `Papers.arxiv_2203_10148.volume_unitSquareDomain_toReal`: exact Lebesgue measure `1` of
  $\Omega = (-1/2, 1/2)^2$.
- `Papers.arxiv_2203_10148.not_exists_laplacian_simultaneous_dirichlet_neumann`,
  `Papers.arxiv_2203_10148.not_exists_backwardEuler_simultaneous_dirichlet_neumann`: formal
  overdetermination proofs showing that simultaneous Dirichlet ($y = g$) and Neumann
  ($\partial y / \partial \vec{n} = h$) conditions on all of $\partial\Omega$ admit no weak
  solution for constant forcing $f = 1$ (either for $-\Delta y = 1$ or for any Backward Euler step
  $(I - dt\,\Delta) y = 1$ with $dt > 0$).
- `Papers.arxiv_2203_10148.diffusivityMatrixField`,
  `Papers.arxiv_2203_10148.IsParabolicWeakSolutionTD`,
  `Papers.arxiv_2203_10148.exists_parabolicWeakSolutionTD`,
  `Papers.arxiv_2203_10148.unique_parabolicWeakSolutionTD`: weak-solution existence and uniqueness
  on $[0, 6.4] \times \Omega$ for general jointly measurable bounded time- and space-dependent
  coefficients $\mu(t, x)$, $\mathbf{u}(t, x)$, and $r(t, x)$ with homogeneous Dirichlet
  boundary condition.
- `Papers.arxiv_2203_10148.IsParabolicWeakSolutionDirichletBC`,
  `Papers.arxiv_2203_10148.exists_parabolicWeakSolutionDirichletBC`,
  `Papers.arxiv_2203_10148.unique_parabolicWeakSolutionDirichletBC`: weak-solution existence and
  uniqueness on $[0, 6.4] \times \Omega$ for general non-homogeneous Dirichlet boundary data
  $y(t) - g(t) \in H^1_0(\Omega)$ (and the stationary-$g$ specialization
  `exists_parabolicWeakSolutionDirichletBC_const`).
- `Papers.arxiv_2203_10148.existsUnique_backwardEuler_dirichlet`,
  `Papers.arxiv_2203_10148.existsUnique_backwardEuler_dirichlet_diffusion`,
  `Papers.arxiv_2203_10148.existsUnique_backwardEuler_dirichlet_diffusionReaction`,
  `Papers.arxiv_2203_10148.existsUnique_backwardEuler_dirichlet_advectionDiffusionReaction`:
  unique Backward Euler solvability with arbitrary non-homogeneous Dirichlet boundary data
  $g \in H^1(\Omega)$ and forcing $\ell \in H^{-1}(\Omega)$.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2203_10148

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
  TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-! ### 1. Exact Measure of `unitSquareDomain` and Simultaneous Dirichlet–Neumann Obstruction -/

section SimultaneousBoundaryObstruction

/-- Exact Lebesgue measure of `unitSquareDomain = (-1 / 2, 1 / 2)^2`: `volume Ω = 1`. -/
theorem volume_unitSquareDomain :
    MeasureTheory.volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have hpre : (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    ext x
    simp only [SetLike.mem_coe, mem_unitSquareDomain_iff, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, true_implies, Fin.forall_fin_two]
  have hmeas :
      MeasurableSet (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    hmeas.nullMeasurableSet, Real.volume_pi_Ioo]
  norm_num

/-- Real-valued Lebesgue measure of `unitSquareDomain`: `(volume Ω).toReal = 1`. -/
theorem volume_unitSquareDomain_toReal :
    (MeasureTheory.volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 1 := by
  rw [volume_unitSquareDomain, ENNReal.toReal_one]

private lemma norm_value_w1p_const_one :
    ‖TauCeti.W1p.value (TauCeti.W1p.const (mu := MeasureTheory.volume)
      (Omega := unitSquareDomain) (p := 2) 1)‖ = 1 := by
  have hsq : ‖TauCeti.W1p.value (TauCeti.W1p.const (mu := MeasureTheory.volume)
      (Omega := unitSquareDomain) (p := 2) 1)‖ ^ 2 = 1 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, TauCeti.W1p.value_const]
    have hae : (fun x ↦ (MeasureTheory.Lp.const 2
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))
        (1 : ℝ) x) ^ 2) =ᵐ[MeasureTheory.volume.restrict
          (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [MeasureTheory.Lp.coeFn_const 2
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))
        (1 : ℝ)] with x hx
      simp only [hx, Function.const_apply, one_pow]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_const, smul_eq_mul,
      MeasureTheory.measureReal_def, volume_unitSquareDomain_toReal, mul_one]
  nlinarith [norm_nonneg (TauCeti.W1p.value (TauCeti.W1p.const (mu := MeasureTheory.volume)
    (Omega := unitSquareDomain) (p := 2) 1))]

private lemma setIntegral_value_const_one_eq_one :
    ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      (1 : ℝ) * TauCeti.W1p.value (TauCeti.W1p.const (mu := MeasureTheory.volume)
        (Omega := unitSquareDomain) (p := 2) 1) x ∂MeasureTheory.volume = 1 := by
  have hae : (fun x ↦ (1 : ℝ) * TauCeti.W1p.value (TauCeti.W1p.const (mu := MeasureTheory.volume)
      (Omega := unitSquareDomain) (p := 2) 1) x) =ᵐ[MeasureTheory.volume.restrict
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))]
      (fun _ ↦ (1 : ℝ)) := by
    rw [TauCeti.W1p.value_const]
    filter_upwards [MeasureTheory.Lp.coeFn_const 2
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))
      (1 : ℝ)] with x hx
    simp only [hx, Function.const_apply, mul_one]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_const, smul_eq_mul,
    MeasureTheory.measureReal_def, volume_unitSquareDomain_toReal, mul_one]

private lemma inner_value_const_one (u : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) :
    ⟪TauCeti.W1p.value u, TauCeti.W1p.value (TauCeti.W1p.const (mu := MeasureTheory.volume)
        (Omega := unitSquareDomain) (p := 2) 1)⟫_ℝ =
      ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        (1 : ℝ) * TauCeti.W1p.value u x ∂MeasureTheory.volume := by
  rw [TauCeti.W1p.inner_value_eq_setIntegral, TauCeti.W1p.value_const]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_const 2
    (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))
    (1 : ℝ)] with x hx
  simp only [hx, Function.const_apply]
  ring

private lemma energyFormH1_backwardEuler_unit (dt : ℝ)
    (u v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) :
    TauCeti.PDE.energyFormH1 (backwardEulerDiffusivity dt 1) 0 (backwardEulerReaction dt 0) u v =
      dt * ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ +
        ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ := by
  have hdiff : backwardEulerDiffusivity dt 1 =
      dt • (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext x i j
    simp [backwardEulerDiffusivity_def]
  have hreact : backwardEulerReaction dt 0 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x - (-1 : ℝ) := by
    ext x
    simp [backwardEulerReaction_def]
  have hcoeff0 : MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (backwardEulerDiffusivity dt 1 x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [hdiff]
    exact TauCeti.PDE.memLp_energyIntegrand_const_zero_zero (dt • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hmass := TauCeti.PDE.energyFormH1_mass_sub_const hcoeff0 (-1) u v
  rw [← hreact] at hmass
  rw [hmass, hdiff]
  have hzero0 : (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      dt • (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
    simp
  have hzeroR : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = dt • (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    simp
  conv_lhs =>
    arg 1
    rw [hzero0, hzeroR,
      TauCeti.PDE.energyFormH1_smul_coefficients _ _ _ dt u v,
      TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
  ring

/-- Overdetermination of simultaneous Dirichlet and Neumann boundary conditions on the full boundary
$\partial\Omega$ in Eq. (9): for $-\Delta y = 1$ on $\Omega = (-1/2, 1/2)^2$, no function
$y \in H^1_0(\Omega)$ simultaneously satisfies the weak homogeneous Neumann condition
$\int_\Omega \nabla y \cdot \nabla v = \int_\Omega v$ for all $v \in H^1(\Omega)$. -/
theorem not_exists_laplacian_simultaneous_dirichlet_neumann :
    ¬ ∃ y : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
      ∀ v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2,
        TauCeti.PDE.energyFormH1 (diffusivityMatrix 1) 0 0
            (y : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) v =
          ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
            (1 : ℝ) * TauCeti.W1p.value v x ∂MeasureTheory.volume := by
  rintro ⟨y, hy⟩
  have htest := hy (TauCeti.W1p.const 1)
  have hdiff1 : diffusivityMatrix 1 = fun _ : EuclideanSpace ℝ (Fin 2) ↦
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext x i j
    simp
  rw [hdiff1, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, TauCeti.W1p.gradient_const,
    inner_zero_right, setIntegral_value_const_one_eq_one] at htest
  norm_num at htest

/-- Overdetermination of simultaneous Dirichlet and Neumann boundary conditions for Backward Euler
time marching in Eq. (9): for every $dt > 0$, no function $y \in H^1_0(\Omega)$ simultaneously
satisfies the weak homogeneous Neumann equation $(I - dt\,\Delta) y = 1$ against all
$v \in H^1(\Omega)$. -/
theorem not_exists_backwardEuler_simultaneous_dirichlet_neumann {dt : ℝ} (hdt : 0 < dt) :
    ¬ ∃ y : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
      ∀ v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2,
        TauCeti.PDE.energyFormH1 (backwardEulerDiffusivity dt 1) 0
            (backwardEulerReaction dt 0)
            (y : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) v =
          ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
            (1 : ℝ) * TauCeti.W1p.value v x ∂MeasureTheory.volume := by
  rintro ⟨y, hy⟩
  set yW : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2 :=
    (y : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
  have hconst := hy (TauCeti.W1p.const 1)
  rw [energyFormH1_backwardEuler_unit, TauCeti.W1p.gradient_const, inner_zero_right, mul_zero,
    zero_add, setIntegral_value_const_one_eq_one, inner_value_const_one] at hconst
  have hself := hy yW
  rw [energyFormH1_backwardEuler_unit, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hconst] at hself
  have hcs : 1 ≤ ‖TauCeti.W1p.value yW‖ := by
    have hinner : ⟪TauCeti.W1p.value yW, TauCeti.W1p.value (TauCeti.W1p.const
        (mu := MeasureTheory.volume) (Omega := unitSquareDomain) (p := 2) 1)⟫_ℝ = 1 := by
      rw [inner_value_const_one, hconst]
    have hle := abs_real_inner_le_norm (TauCeti.W1p.value yW)
      (TauCeti.W1p.value (TauCeti.W1p.const (mu := MeasureTheory.volume)
        (Omega := unitSquareDomain) (p := 2) 1))
    rw [hinner, abs_one, norm_value_w1p_const_one, mul_one] at hle
    exact hle
  have hval_sq : 1 ≤ ‖TauCeti.W1p.value yW‖ ^ 2 := by nlinarith
  have hgrad_le : ‖TauCeti.W1p.gradient yW‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖TauCeti.W1p.gradient yW‖]
  have hgrad_zero : ‖TauCeti.W1p.gradient yW‖ = 0 := by
    have := sq_nonneg ‖TauCeti.W1p.gradient yW‖
    nlinarith
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    unitSquareDomain_subset_ball y.2
  change ‖TauCeti.W1p.value yW‖ ≤ (2 * 1) * ‖TauCeti.W1p.gradient yW‖ at hpoinc
  rw [hgrad_zero, mul_zero] at hpoinc
  linarith

end SimultaneousBoundaryObstruction

/-! ### 2. Time- and Space-Dependent Parabolic Weak Solutions and Non-Homogeneous Dirichlet Data -/

section GeneralParabolicEq9

/-- Time- and space-dependent isotropic diffusivity matrix field
`(t, x) ↦ muField t x • 1` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def diffusivityMatrixField (muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t x ↦ muField t x • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `diffusivityMatrixField`. -/
theorem diffusivityMatrixField_def (muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    diffusivityMatrixField muField =
      fun t x ↦ muField t x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Pointwise evaluation of `diffusivityMatrixField`. -/
@[simp, grind =]
theorem diffusivityMatrixField_apply (muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diffusivityMatrixField muField t x = muField t x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

private lemma aestronglyMeasurable_diffusivityMatrixField
    {muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hmu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry muField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))) :
    MeasureTheory.AEStronglyMeasurable
      (Function.uncurry (diffusivityMatrixField muField))
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) := by
  have hcont : Continuous (fun r : ℝ ↦ r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_id.smul continuous_const
  exact hcont.comp_aestronglyMeasurable hmu_meas

private lemma uniformlyEllipticOn_diffusivityMatrixField_ae
    {muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hmu_bounds : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        lam ≤ muField t x ∧ muField t x ≤ Lam) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      TauCeti.PDE.UniformlyEllipticOn
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))
        (diffusivityMatrixField muField t) lam Lam := by
  have hne_Ioo : MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon) ≠ 0 := by
    intro h0
    have hpos : 0 < MeasureTheory.volume (Set.Ioo (0 : ℝ) benchmarkHorizon) :=
      isOpen_Ioo.measure_pos MeasureTheory.volume
        ⟨1, by norm_num, by norm_num [benchmarkHorizon_def]⟩
    have huniv := congr_arg (fun ν : MeasureTheory.Measure ℝ ↦ ν Set.univ) h0
    simp only [MeasureTheory.Measure.restrict_apply_univ, FunLike.coe_zero,
      Pi.zero_apply] at huniv
    exact hpos.ne' huniv
  have : Filter.NeBot
      (MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon))) :=
    MeasureTheory.ae_neBot.2 hne_Ioo
  obtain ⟨t0, ht0⟩ := hmu_bounds.exists
  obtain ⟨hx0_lo, hx0_hi⟩ := ht0 0 zero_mem_unitSquareDomain
  have hlamLam : lam ≤ Lam := hx0_lo.trans hx0_hi
  filter_upwards [hmu_bounds] with t ht
  exact TauCeti.PDE.uniformlyEllipticOn_smul_one
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) (muField t) hlam hlamLam
    fun {x} hx ↦ ht x hx

/-- Weak-solution predicate on `[0, benchmarkHorizon] × unitSquareDomain` for Eq. (9) with
time- and space-dependent diffusivity `muField t x`, advection `uField t x`, reaction
`rField t x`, and homogeneous Dirichlet boundary condition `u(t) ∈ H¹₀(Ω)`. -/
@[expose]
def IsParabolicWeakSolutionTD
    (muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (u₀ : StateSpaceL2) (u : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)
    (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (w : ℝ → StateSpaceL2) : Prop :=
  MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
  MeasureTheory.MemLp u' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
  TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo 0 benchmarkHorizon, isOpen_Ioo⟩
    (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
      (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p0.valueL (u t))) u' 1 ∧
  (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
    ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
      u' t v + TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
          (uField t) (rField t)
          (u t : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
          (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = f t v) ∧
  ContinuousOn w (Set.Icc 0 benchmarkHorizon) ∧
  (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[MeasureTheory.volume.restrict
    (Set.Ioo 0 benchmarkHorizon)] w ∧
  w 0 = u₀

/-- Definitional expansion of `IsParabolicWeakSolutionTD`. -/
theorem isParabolicWeakSolutionTD_def
    (muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (u₀ : StateSpaceL2) (u : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)
    (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (w : ℝ → StateSpaceL2) :
    IsParabolicWeakSolutionTD muField uField rField f u₀ u u' w ↔
      MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
      MeasureTheory.MemLp u' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
      TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo 0 benchmarkHorizon, isOpen_Ioo⟩
        (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
          (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p0.valueL (u t))) u' 1 ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
        ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
          u' t v + TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
              (uField t) (rField t)
              (u t : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
              (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = f t v) ∧
      ContinuousOn w (Set.Icc 0 benchmarkHorizon) ∧
      (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[MeasureTheory.volume.restrict
        (Set.Ioo 0 benchmarkHorizon)] w ∧
      w 0 = u₀ := Iff.rfl

/-- Weak-solution existence on `[0, benchmarkHorizon] × unitSquareDomain` for general time- and
space-dependent coefficients `(muField, uField, rField)`. -/
theorem exists_parabolicWeakSolutionTD
    {muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam Lam beta gamma : ℝ} (hlam : 0 < lam)
    (hmu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry muField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry uField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hr_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry rField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hmu_bounds : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        lam ≤ muField t x ∧ muField t x ≤ Lam)
    (hu_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖uField t x‖ ≤ beta)
    (hr_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖rField t x‖ ≤ gamma)
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)))
    (u₀ : StateSpaceL2) :
    ∃ u u' w, IsParabolicWeakSolutionTD muField uField rField f u₀ u u' w :=
  TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (a := diffusivityMatrixField muField) (b := uField) (c := rField)
    benchmarkHorizon_pos
    (aestronglyMeasurable_diffusivityMatrixField hmu_meas)
    hu_meas hr_meas
    (uniformlyEllipticOn_diffusivityMatrixField_ae hlam hmu_bounds)
    hu_bound hr_bound hf u₀

/-- Weak-solution uniqueness on `[0, benchmarkHorizon] × unitSquareDomain` for general time- and
space-dependent coefficients `(muField, uField, rField)`. -/
theorem unique_parabolicWeakSolutionTD
    {muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam Lam beta gamma : ℝ} (hlam : 0 < lam)
    (hmu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry muField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry uField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hr_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry rField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hmu_bounds : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        lam ≤ muField t x ∧ muField t x ≤ Lam)
    (hu_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖uField t x‖ ≤ beta)
    (hr_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖rField t x‖ ≤ gamma)
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {u₀ : StateSpaceL2} {u₁ u₂ : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {w₁ w₂ : ℝ → StateSpaceL2}
    (hsol₁ : IsParabolicWeakSolutionTD muField uField rField f u₀ u₁ u₁' w₁)
    (hsol₂ : IsParabolicWeakSolutionTD muField uField rField f u₀ u₂ u₂' w₂) :
    Set.EqOn w₁ w₂ (Set.Icc 0 benchmarkHorizon) ∧
      u₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)] u₂ := by
  rcases hsol₁ with ⟨hu₁, hu₁', h₁, heq₁, hw₁, hae₁, h0₁⟩
  rcases hsol₂ with ⟨hu₂, hu₂', h₂, heq₂, hw₂, hae₂, h0₂⟩
  have ha := aestronglyMeasurable_diffusivityMatrixField hmu_meas
  have hell := uniformlyEllipticOn_diffusivityMatrixField_ae hlam hmu_bounds
  exact ⟨TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
      (a := diffusivityMatrixField muField) (b := uField) (c := rField)
      ha hu_meas hr_meas hell hu_bound hr_bound
      h₁ h₂ hu₁ hu₁' hu₂ hu₂' heq₁ heq₂ hw₁ hae₁ hw₂ hae₂ (h0₁.trans h0₂.symm),
    TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
      (a := diffusivityMatrixField muField) (b := uField) (c := rField)
      ha hu_meas hr_meas hell hu_bound hr_bound
      h₁ h₂ hu₁ hu₁' hu₂ hu₂' heq₁ heq₂ hw₁ hae₁ hw₂ hae₂ (h0₁.trans h0₂.symm)⟩

/-- Weak-solution predicate on `[0, benchmarkHorizon] × unitSquareDomain` for Eq. (9) with
non-homogeneous Dirichlet boundary datum `g(t) ∈ H¹(Ω)` (`y t - g t ∈ H¹₀(Ω)`),
time- and space-dependent coefficients `(muField, uField, rField)`, and initial value `y₀ ∈ L²(Ω)`.
-/
@[expose]
def IsParabolicWeakSolutionDirichletBC
    (muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    (f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (y₀ : StateSpaceL2)
    (y : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    (y' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (w : ℝ → StateSpaceL2) : Prop :=
  (∀ t : ℝ, y t - g t ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitSquareDomain 2) ∧
  MeasureTheory.MemLp y 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
  MeasureTheory.MemLp y' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
  TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo 0 benchmarkHorizon, isOpen_Ioo⟩
    (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
      (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p.value (y t))) y' 1 ∧
  (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
    ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
      y' t v + TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
          (uField t) (rField t) (y t)
          (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = f t v) ∧
  ContinuousOn w (Set.Icc 0 benchmarkHorizon) ∧
  (fun t ↦ TauCeti.W1p.value (y t)) =ᵐ[MeasureTheory.volume.restrict
    (Set.Ioo 0 benchmarkHorizon)] w ∧
  w 0 = y₀

/-- Definitional expansion of `IsParabolicWeakSolutionDirichletBC`. -/
theorem isParabolicWeakSolutionDirichletBC_def
    (muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    (f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (y₀ : StateSpaceL2)
    (y : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    (y' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2))
    (w : ℝ → StateSpaceL2) :
    IsParabolicWeakSolutionDirichletBC muField uField rField g f y₀ y y' w ↔
      (∀ t : ℝ, y t - g t ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitSquareDomain 2) ∧
      MeasureTheory.MemLp y 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
      MeasureTheory.MemLp y' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
      TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo 0 benchmarkHorizon, isOpen_Ioo⟩
        (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
          (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p.value (y t))) y' 1 ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
        ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
          y' t v + TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
              (uField t) (rField t) (y t)
              (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = f t v) ∧
      ContinuousOn w (Set.Icc 0 benchmarkHorizon) ∧
      (fun t ↦ TauCeti.W1p.value (y t)) =ᵐ[MeasureTheory.volume.restrict
        (Set.Ioo 0 benchmarkHorizon)] w ∧
      w 0 = y₀ := Iff.rfl

private lemma exists_lift_memLp_energyFormH1
    {muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam Lam beta gamma : ℝ} (hlam : 0 < lam)
    (hmu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry muField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry uField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hr_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry rField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hmu_bounds : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        lam ≤ muField t x ∧ muField t x ≤ Lam)
    (hu_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖uField t x‖ ≤ beta)
    (hr_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖rField t x‖ ≤ gamma)
    {g : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon))) :
    ∃ Lg : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2),
      MeasureTheory.MemLp Lg 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
        MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
          (diffusivityMatrixField muField t x) (uField t x) (rField t x)) ⊤
          (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
          Lg t v = TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
            (uField t) (rField t) (g t)
            (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)) := by
  classical
  have ha := aestronglyMeasurable_diffusivityMatrixField hmu_meas
  have hell := uniformlyEllipticOn_diffusivityMatrixField_ae hlam hmu_bounds
  have hprod :
      MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TauCeti.PDE.energyIntegrand (diffusivityMatrixField muField p.1 p.2)
            (uField p.1 p.2) (rField p.1 p.2))
        ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
          (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :=
    TauCeti.PDE.aestronglyMeasurable_energyIntegrand ha hu_meas hr_meas
  have ha_t : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      MeasureTheory.AEStronglyMeasurable
        (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrixField muField t x)
          (uField t x) (rField t x))
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hprod.prodMk_left
  have hcoeff_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      MeasureTheory.MemLp
        (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrixField muField t x)
          (uField t x) (rField t x))
        ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
    filter_upwards [ha_t, hell, hu_bound, hr_bound] with t hat hellt hub hrb
    refine MeasureTheory.memLp_top_of_bound hat (Lam + |beta| + |gamma|) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem unitSquareDomain.isOpen.measurableSet] with x hx
    exact TauCeti.PDE.opNorm_energyIntegrand_le_of_bounds hellt.upper_nonneg
      (hellt.upper_bound hx)
      ((hub x hx).trans (le_abs_self beta))
      (by simpa [Real.norm_eq_abs] using (hrb x hx).trans (le_abs_self gamma))
  let A : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2 →L[ℝ]
      StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2) := fun t ↦
    if h : MeasureTheory.MemLp
        (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrixField muField t x)
          (uField t x) (rField t x))
        ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))
    then
      LinearMap.mkContinuous
        { toFun := fun u ↦ (TauCeti.PDE.energyFormH1L h u).comp
            (TauCeti.w1p0Submodule MeasureTheory.volume unitSquareDomain 2).toSubmodule.subtypeL
          map_add' := fun u₁ u₂ ↦ by ext v; simp
          map_smul' := fun c u ↦ by ext v; simp }
        ‖TauCeti.PDE.energyFormH1L h‖
        fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          simpa [ContinuousLinearMap.comp_apply] using
            (TauCeti.PDE.abs_energyFormH1_le_norm_energyFormH1L_mul h u
              (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)).trans
              (by rfl)
    else 0
  have hA_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ (u : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
        (v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2),
        A t u v = TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
          (uField t) (rField t) u (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) := by
    filter_upwards [hcoeff_ae] with t ht u v
    simp only [A, ht, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_apply, TauCeti.PDE.energyFormH1L_apply]
    rfl
  have hA_meas : ∀ (u : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
      (v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2),
      MeasureTheory.AEStronglyMeasurable (fun t ↦ A t u v)
        (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) := by
    intro u v
    refine (TauCeti.PDE.aestronglyMeasurable_energyFormH1 ha hu_meas hr_meas u
      (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)).congr ?_
    filter_upwards [hA_ae] with t ht
    exact (ht u v).symm
  have hA_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ‖A t‖ ≤ Lam + |beta| + |gamma| := by
    filter_upwards [hA_ae, hell, hu_bound, hr_bound] with t hAt hellt hub hrb
    have hnonneg : 0 ≤ Lam + |beta| + |gamma| :=
      add_nonneg (add_nonneg hellt.upper_nonneg (abs_nonneg beta)) (abs_nonneg gamma)
    refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hAt u v]
    have hle := hellt.norm_energyFormH1_le
      (beta := |beta|) (gamma := |gamma|)
      (fun x hx ↦ (hub x hx).trans (le_abs_self beta))
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using (hrb x hx).trans (le_abs_self gamma))
      u (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    simpa [Real.norm_eq_abs, Submodule.norm_coe, mul_assoc] using hle
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  refine ⟨fun t ↦ A t (g t), hg.clm_apply_of_forall_aestronglyMeasurable hA_meas hA_bound, ?_⟩
  filter_upwards [hcoeff_ae, hA_ae] with t ht hAt
  exact ⟨ht, fun v ↦ hAt (g t) v⟩

/-- Weak-solution existence on `[0, benchmarkHorizon] × unitSquareDomain` for Eq. (9) with
non-homogeneous Dirichlet boundary data `y(t) - g(t) ∈ H¹₀(Ω)` and general time- and
space-dependent coefficients `(muField, uField, rField)`. -/
theorem exists_parabolicWeakSolutionDirichletBC
    {muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam Lam beta gamma : ℝ} (hlam : 0 < lam)
    (hmu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry muField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry uField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hr_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry rField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hmu_bounds : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        lam ≤ muField t x ∧ muField t x ≤ Lam)
    (hu_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖uField t x‖ ≤ beta)
    (hr_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖rField t x‖ ≤ gamma)
    {g : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2}
    {g' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {gc : ℝ → StateSpaceL2}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)))
    (hg' : MeasureTheory.MemLp g' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)))
    (hg_deriv : TauCeti.HasWeakLineDerivOn MeasureTheory.volume
      ⟨Set.Ioo 0 benchmarkHorizon, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
        (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p.value (g t))) g' 1)
    (hg_cont : ContinuousOn gc (Set.Icc 0 benchmarkHorizon))
    (hg_ae : (fun t ↦ TauCeti.W1p.value (g t)) =ᵐ[MeasureTheory.volume.restrict
      (Set.Ioo 0 benchmarkHorizon)] gc)
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)))
    (y₀ : StateSpaceL2) :
    ∃ y y' w, IsParabolicWeakSolutionDirichletBC muField uField rField g f y₀ y y' w := by
  obtain ⟨Lg, hLg_mem, hLg_ae⟩ := exists_lift_memLp_energyFormH1 hlam hmu_meas hu_meas hr_meas
    hmu_bounds hu_bound hr_bound hg
  let fTilde : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2) :=
    fun t ↦ f t - g' t - Lg t
  have hfTilde : MeasureTheory.MemLp fTilde 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) :=
    (hf.sub hg').sub hLg_mem
  obtain ⟨u, u', w0, hu_mem, hu'_mem, hu_deriv, heq, hw0_cont, hw0_ae, hw0_init⟩ :=
    exists_parabolicWeakSolutionTD hlam hmu_meas hu_meas hr_meas hmu_bounds hu_bound hr_bound
      hfTilde (y₀ - gc 0)
  let y : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2 := fun t ↦ (u t : _) + g t
  let y' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2) :=
    fun t ↦ u' t + g' t
  let w : ℝ → StateSpaceL2 := fun t ↦ w0 t + gc t
  refine ⟨y, y', w, fun t ↦ ?_, ?_, hu'_mem.add hg', ?_, ?_, hw0_cont.add hg_cont, ?_, ?_⟩
  · simp [y]
  · have hsub : MeasureTheory.MemLp
        (fun t ↦ ((u t : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2))) 2
        (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) :=
      (TauCeti.w1p0Submodule MeasureTheory.volume
        unitSquareDomain 2).toSubmodule.subtypeL.comp_memLp' hu_mem
    exact hsub.add hg
  · have hval : (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
        (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p.value (y t))) =
        (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
          (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p0.valueL (u t)) +
          (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
            (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p.value (g t))) := by
      ext1 t
      simp only [y, ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p0.valueL_apply]
    exact (hu_deriv.add hg_deriv).congr_ae
      (Filter.Eventually.of_forall (congr_fun hval.symm))
  · have h_all := heq.and hLg_ae
    refine h_all.mono fun t h v ↦ ?_
    have hadd : TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
          (uField t) (rField t) (y t)
          (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) =
        TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
          (uField t) (rField t) (u t : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
          (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) +
        TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
          (uField t) (rField t) (g t)
          (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) :=
      TauCeti.PDE.energyFormH1_add_left h.2.1
        (u t : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
        (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) (g t)
    have hpde := h.1 v
    have hlg := h.2.2 v
    have hy' : y' t v = u' t v + g' t v := rfl
    have hft : fTilde t v = f t v - g' t v - Lg t v := rfl
    linarith
  · filter_upwards [hw0_ae, hg_ae] with t hwt hgt
    simp only [w, y]
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      ← TauCeti.W1p0.valueL_apply, hwt, hgt]
  · simp [w, hw0_init]

/-- Stationary-boundary specialization of `exists_parabolicWeakSolutionDirichletBC`: for any
time-independent boundary datum `g₀ ∈ H¹(Ω)` (`y(t) - g₀ ∈ H¹₀(Ω)`), forcing
`f ∈ L²(0, T; H⁻¹(Ω))`, and initial value `y₀ ∈ L²(Ω)`, there exists a weak solution of Eq. (9).
-/
theorem exists_parabolicWeakSolutionDirichletBC_const
    {muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam Lam beta gamma : ℝ} (hlam : 0 < lam)
    (hmu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry muField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry uField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hr_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry rField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hmu_bounds : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        lam ≤ muField t x ∧ muField t x ≤ Lam)
    (hu_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖uField t x‖ ≤ beta)
    (hr_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖rField t x‖ ≤ gamma)
    (g₀ : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)))
    (y₀ : StateSpaceL2) :
    ∃ y y' w, IsParabolicWeakSolutionDirichletBC muField uField rField
      (fun _ ↦ g₀) f y₀ y y' w := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) benchmarkHorizon)) :=
    MeasureTheory.isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine exists_parabolicWeakSolutionDirichletBC hlam hmu_meas hu_meas hr_meas hmu_bounds
    hu_bound hr_bound (g' := 0) (gc := fun _ ↦ TauCeti.W1p.value g₀)
    (MeasureTheory.memLp_const g₀) (MeasureTheory.memLp_const 0)
    (TauCeti.hasWeakLineDerivOn_const _) continuousOn_const
    (Filter.EventuallyEq.refl _ _) hf y₀

/-- Weak-solution uniqueness on `[0, benchmarkHorizon] × unitSquareDomain` for Eq. (9) with
non-homogeneous Dirichlet boundary condition `y(t) - g(t) ∈ H¹₀(Ω)` and time- and
space-dependent coefficients `(muField, uField, rField)`. -/
theorem unique_parabolicWeakSolutionDirichletBC
    {muField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uField : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {rField : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam Lam beta gamma : ℝ} (hlam : 0 < lam)
    (hmu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry muField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hu_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry uField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hr_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry rField)
      ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
        (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
    (hmu_bounds : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        lam ≤ muField t x ∧ muField t x ≤ Lam)
    (hu_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖uField t x‖ ≤ beta)
    (hr_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖rField t x‖ ≤ gamma)
    {g : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2}
    {f : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {y₀ : StateSpaceL2}
    {y₁ y₂ : ℝ → TauCeti.W1p MeasureTheory.volume unitSquareDomain 2}
    {y₁' y₂' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)}
    {w₁ w₂ : ℝ → StateSpaceL2}
    (hsol₁ : IsParabolicWeakSolutionDirichletBC muField uField rField g f y₀ y₁ y₁' w₁)
    (hsol₂ : IsParabolicWeakSolutionDirichletBC muField uField rField g f y₀ y₂ y₂' w₂) :
    Set.EqOn w₁ w₂ (Set.Icc 0 benchmarkHorizon) ∧
      y₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)] y₂ := by
  have ha := aestronglyMeasurable_diffusivityMatrixField hmu_meas
  have hell := uniformlyEllipticOn_diffusivityMatrixField_ae hlam hmu_bounds
  have hprod :
      MeasureTheory.AEStronglyMeasurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TauCeti.PDE.energyIntegrand (diffusivityMatrixField muField p.1 p.2)
            (uField p.1 p.2) (rField p.1 p.2))
        ((MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)).prod
          (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :=
    TauCeti.PDE.aestronglyMeasurable_energyIntegrand ha hu_meas hr_meas
  have ha_t := hprod.prodMk_left
  have hcoeff_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      MeasureTheory.MemLp
        (fun x ↦ TauCeti.PDE.energyIntegrand (diffusivityMatrixField muField t x)
          (uField t x) (rField t x))
        ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
    filter_upwards [ha_t, hell, hu_bound, hr_bound] with t hat hellt hub hrb
    refine MeasureTheory.memLp_top_of_bound hat (Lam + |beta| + |gamma|) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem unitSquareDomain.isOpen.measurableSet] with x hx
    exact TauCeti.PDE.opNorm_energyIntegrand_le_of_bounds hellt.upper_nonneg
      (hellt.upper_bound hx)
      ((hub x hx).trans (le_abs_self beta))
      (by simpa [Real.norm_eq_abs] using (hrb x hx).trans (le_abs_self gamma))
  let u : ℝ → TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2 :=
    fun t ↦ ⟨y₁ t - y₂ t, by
      simpa using (TauCeti.w1p0Submodule MeasureTheory.volume unitSquareDomain 2).sub_mem
        (hsol₁.1 t) (hsol₂.1 t)⟩
  let u' : ℝ → StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2) :=
    fun t ↦ y₁' t - y₂' t
  let wc : ℝ → StateSpaceL2 := fun t ↦ w₁ t - w₂ t
  have hu_mem : MeasureTheory.MemLp u 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) := by
    have hdiff := hsol₁.2.1.sub hsol₂.2.1
    exact hdiff.mono
      (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
        hdiff.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ (Submodule.norm_coe (u t)).symm.le)
  have hu'_mem : MeasureTheory.MemLp u' 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon)) :=
    hsol₁.2.2.1.sub hsol₂.2.2.1
  have hu_deriv : TauCeti.HasWeakLineDerivOn MeasureTheory.volume
      ⟨Set.Ioo 0 benchmarkHorizon, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
        (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p0.valueL (u t))) u' 1 := by
    have hval : (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
        (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p0.valueL (u t))) =
        (fun t ↦ (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
          (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p.value (y₁ t)) -
          (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
            (Omega := unitSquareDomain) (p := 2)).gelfandDual (TauCeti.W1p.value (y₂ t))) := by
      ext1 t
      simp only [u, TauCeti.W1p0.valueL_apply, ← TauCeti.W1p.valueL_apply, map_sub]
    exact (hsol₁.2.2.2.1.sub hsol₂.2.2.2.1).congr_ae
      (Filter.Eventually.of_forall (congr_fun hval.symm))
  have heq : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 benchmarkHorizon),
      ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
        u' t v + TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
            (uField t) (rField t) (u t : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
            (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = (0 : StrongDual ℝ _) v := by
    have h_all := hcoeff_ae.and (hsol₁.2.2.2.2.1.and hsol₂.2.2.2.2.1)
    refine h_all.mono fun t h v ↦ ?_
    have hsub : TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
          (uField t) (rField t) (u t : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
          (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) =
        TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
          (uField t) (rField t) (y₁ t)
          (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) -
        TauCeti.PDE.energyFormH1 (diffusivityMatrixField muField t)
          (uField t) (rField t) (y₂ t)
          (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) :=
      TauCeti.PDE.energyFormH1_sub_left h.1 (y₁ t)
        (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) (y₂ t)
    have h1 := h.2.1 v
    have h2 := h.2.2 v
    have hu't : u' t v = y₁' t v - y₂' t v := rfl
    have h0 : (0 : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)) v = 0 := rfl
    linarith
  have hwc_cont : ContinuousOn wc (Set.Icc 0 benchmarkHorizon) :=
    hsol₁.2.2.2.2.2.1.sub hsol₂.2.2.2.2.2.1
  have hwc_ae : (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[MeasureTheory.volume.restrict
      (Set.Ioo 0 benchmarkHorizon)] wc := by
    filter_upwards [hsol₁.2.2.2.2.2.2.1, hsol₂.2.2.2.2.2.2.1] with t ht1 ht2
    simp only [wc, u]
    rw [TauCeti.W1p0.valueL_apply, ← TauCeti.W1p.valueL_apply, map_sub,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, ht1, ht2]
  have hwc0 : wc 0 = 0 := by
    simp [wc, hsol₁.2.2.2.2.2.2.2, hsol₂.2.2.2.2.2.2.2]
  have hsol_diff : IsParabolicWeakSolutionTD muField uField rField 0 0 u u' wc :=
    ⟨hu_mem, hu'_mem, hu_deriv, heq, hwc_cont, hwc_ae, hwc0⟩
  have hsol_zero : IsParabolicWeakSolutionTD muField uField rField 0 0 0 0 0 := by
    refine ⟨MeasureTheory.MemLp.zero, MeasureTheory.MemLp.zero, ?_, ?_,
      continuousOn_const, ?_, rfl⟩
    · refine (TauCeti.hasWeakLineDerivOn_const (μ := MeasureTheory.volume)
          (Ω := ⟨Set.Ioo 0 benchmarkHorizon, isOpen_Ioo⟩) (v := 1) 0).congr_ae ?_
      exact Filter.Eventually.of_forall fun _ ↦ by simp
    · exact Filter.Eventually.of_forall fun t v ↦ by simp
    · exact Filter.Eventually.of_forall fun t ↦ by simp
  obtain ⟨hw_eq, hu_ae⟩ := unique_parabolicWeakSolutionTD hlam hmu_meas hu_meas hr_meas
    hmu_bounds hu_bound hr_bound hsol_diff hsol_zero
  refine ⟨fun t ht ↦ sub_eq_zero.mp (hw_eq ht), ?_⟩
  filter_upwards [hu_ae] with t ht
  exact sub_eq_zero.mp (congr_arg Subtype.val ht)

end GeneralParabolicEq9

/-! ### 3. Backward Euler Solvability with Non-Homogeneous Dirichlet Boundary Data -/

section BackwardEulerDirichletBC

/-- Unique weak solvability of the Backward Euler step `(I + dt · L) y = ℓ` with arbitrary
non-homogeneous Dirichlet boundary datum `g ∈ H¹(Ω)` (`y - g ∈ H¹₀(Ω)`) and spatially varying
uniformly elliptic diffusivity `muField x`, bounded advection `uField x`, and bounded reaction
`rField x`. -/
theorem existsUnique_backwardEuler_dirichlet
    {dt lam Lam beta gamma rMin : ℝ} (hdt : 0 < dt) (hlam : 0 < lam)
    {muField : EuclideanSpace ℝ (Fin 2) → ℝ}
    {uField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {rField : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hmu_meas : MeasureTheory.AEStronglyMeasurable muField
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu_meas : MeasureTheory.AEStronglyMeasurable uField
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    (hr_meas : MeasureTheory.AEStronglyMeasurable rField
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmu_bounds : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      lam ≤ muField x ∧ muField x ≤ Lam)
    (hu_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖uField x‖ ≤ beta)
    (hr_bounds : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      rMin ≤ rField x ∧ ‖rField x‖ ≤ gamma)
    (hmass : dt * beta ^ 2 < 2 * lam * (1 + dt * rMin))
    (g : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    (ℓ : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)) :
    ∃! y : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2,
      y - g ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitSquareDomain 2 ∧
      ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
        TauCeti.PDE.energyFormH1 (fun x ↦ (dt * muField x) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (backwardEulerAdvection dt uField) (fun x ↦ 1 + dt * rField x)
          y (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = ℓ v := by
  have hlamLam : lam ≤ Lam := (hmu_bounds 0 zero_mem_unitSquareDomain).1.trans
    (hmu_bounds 0 zero_mem_unitSquareDomain).2
  have ha_meas : MeasureTheory.AEStronglyMeasurable
      (fun x ↦ (dt * muField x) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Continuous.smul (continuous_const.mul continuous_id)
      continuous_const).comp_aestronglyMeasurable hmu_meas
  have hb_meas : MeasureTheory.AEStronglyMeasurable (backwardEulerAdvection dt uField)
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ dt • v) :=
      continuous_const_smul dt
    rw [show backwardEulerAdvection dt uField = fun x ↦ dt • uField x from
      funext fun x ↦ backwardEulerAdvection_def dt uField x]
    exact hcont.comp_aestronglyMeasurable hu_meas
  have hc_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ 1 + dt * rField x)
      (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (continuous_const.add (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hr_meas
  have hell : TauCeti.PDE.UniformlyEllipticOn
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (dt * muField x) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (dt * lam) (dt * Lam) :=
    TauCeti.PDE.uniformlyEllipticOn_smul_one
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) (fun x ↦ dt * muField x)
      (mul_pos hdt hlam) (mul_le_mul_of_nonneg_left hlamLam hdt.le) fun {x} hx ↦
        ⟨mul_le_mul_of_nonneg_left (hmu_bounds x hx).1 hdt.le,
         mul_le_mul_of_nonneg_left (hmu_bounds x hx).2 hdt.le⟩
  have hb_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      ‖backwardEulerAdvection dt uField x‖ ≤ dt * beta := by
    intro x hx
    rw [backwardEulerAdvection_def, norm_smul, Real.norm_of_nonneg hdt.le]
    exact mul_le_mul_of_nonneg_left (hu_bound x hx) hdt.le
  have hc_bound : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      ‖1 + dt * rField x‖ ≤ 1 + dt * gamma := by
    intro x hx
    rw [Real.norm_eq_abs]
    have hr_abs : |rField x| ≤ gamma := by simpa [Real.norm_eq_abs] using (hr_bounds x hx).2
    calc |1 + dt * rField x| ≤ |1| + |dt * rField x| := abs_add_le _ _
      _ = 1 + dt * |rField x| := by rw [abs_one, abs_mul, abs_of_nonneg hdt.le]
      _ ≤ 1 + dt * gamma := add_le_add_right (mul_le_mul_of_nonneg_left hr_abs hdt.le) 1
  have hc_lower : ∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      1 + dt * rMin ≤ 1 + dt * rField x := fun x hx ↦
    add_le_add_right (mul_le_mul_of_nonneg_left (hr_bounds x hx).1 hdt.le) 1
  have hcoeff : MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand
        ((dt * muField x) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (backwardEulerAdvection dt uField x) (1 + dt * rField x))
      ⊤ (MeasureTheory.volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (gamma := 1 + dt * gamma) hell.upper_nonneg
      ha_meas hb_meas hc_meas
      (fun _ hx eta xi ↦ hell.upper_bound hx eta xi) hb_bound hc_bound
  have hmass_scaled : (dt * beta) ^ 2 < 4 * (dt * lam) * (1 + dt * rMin) := by
    nlinarith [hmass, hdt]
  have hcoerc := TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound
    hell ha_meas hb_meas hc_meas hb_bound hc_bound hc_lower hmass_scaled hcoeff
  exact TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoerc g ℓ

/-- Unique Backward Euler solvability with non-homogeneous Dirichlet boundary data `g ∈ H¹(Ω)`
and forcing `ℓ ∈ H⁻¹(Ω)` for Diffusion (`mu = 1, u = 0, r = 0`). -/
theorem existsUnique_backwardEuler_dirichlet_diffusion
    (g : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    (ℓ : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)) :
    ∃! y : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2,
      y - g ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitSquareDomain 2 ∧
      ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
        TauCeti.PDE.energyFormH1 (backwardEulerDiffusivity backwardEulerStep 1)
          (backwardEulerAdvection backwardEulerStep 0)
          (backwardEulerReaction backwardEulerStep 0)
          y (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = ℓ v :=
  TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq _
    isCoercive_backwardEuler_diffusion g ℓ

/-- Unique Backward Euler solvability with non-homogeneous Dirichlet boundary data `g ∈ H¹(Ω)`
and forcing `ℓ ∈ H⁻¹(Ω)` for Diffusion-Reaction (`mu = 1, u = 0, r = 3 / 2`). -/
theorem existsUnique_backwardEuler_dirichlet_diffusionReaction
    (g : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    (ℓ : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)) :
    ∃! y : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2,
      y - g ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitSquareDomain 2 ∧
      ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
        TauCeti.PDE.energyFormH1 (backwardEulerDiffusivity backwardEulerStep 1)
          (backwardEulerAdvection backwardEulerStep 0)
          (backwardEulerReaction backwardEulerStep (3 / 2))
          y (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = ℓ v :=
  TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq _
    isCoercive_backwardEuler_diffusionReaction g ℓ

/-- Unique Backward Euler solvability with non-homogeneous Dirichlet boundary data `g ∈ H¹(Ω)`
and forcing `ℓ ∈ H⁻¹(Ω)` for Advection-Diffusion-Reaction
(`mu = 1 / 10, u = rotationalAdvection, r = 1 / 2`). -/
theorem existsUnique_backwardEuler_dirichlet_advectionDiffusionReaction
    (g : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2)
    (ℓ : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2)) :
    ∃! y : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2,
      y - g ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitSquareDomain 2 ∧
      ∀ v : TauCeti.W1p0 MeasureTheory.volume unitSquareDomain 2,
        TauCeti.PDE.energyFormH1 (backwardEulerDiffusivity backwardEulerStep (1 / 10))
          (backwardEulerAdvection backwardEulerStep rotationalAdvection)
          (backwardEulerReaction backwardEulerStep (1 / 2))
          y (v : TauCeti.W1p MeasureTheory.volume unitSquareDomain 2) = ℓ v :=
  TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq _
    isCoercive_backwardEuler_advectionDiffusionReaction g ℓ

end BackwardEulerDirichletBC

end Papers.arxiv_2203_10148
