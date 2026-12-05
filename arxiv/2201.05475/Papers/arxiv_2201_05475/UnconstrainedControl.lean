module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingwei Meng, Zhen Zhang, Jérôme Darbon,
   George Em Karniadakis, "SympOCnet: Solving Optimal Control Problems with Applications to
   High-Dimensional Multiagent Path Planning Problems", arXiv:2201.05475,
   https://arxiv.org/abs/2201.05475, DOI: https://doi.org/10.1137/22m1472206. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.CanonicalTransform
public import PaperLib.NumericalAnalysis.NeuralNetwork.SymplecticNetwork
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# SympOCnet for Unconstrained Optimal Control Problems

Formalization under standard Lean axioms of Section 3 of `arXiv:2201.05475`, covering
unconstrained optimal control equivalence, control Hamiltonian optimality sufficiency, symplectic
reduction to position-independent Hamiltonians, and the SympOCnet physics-informed neural network
trajectory parameterization and loss formulation (Section 3.2 is qualitative prose on
pseudospectral post-processing without separate theorems):

1. **Unconstrained optimal control equivalence**: equivalence between the state-control pair and
   pure-trajectory formulations on $[0, T]$ for feasible cost sets, `sInf`, and `IsLeast`.
2. **Control Hamiltonian and Rockafellar–Pontryagin sufficiency**: control Hamiltonian
   $H(x, p) = \sup_{v \in U} \{\langle v, p \rangle - \ell(x, v)\}$, compact boundedness and
   attainment, quadratic kinetic evaluation $\frac{1}{2}\|p\|^2$, and global optimality
   sufficiency under state concavity of $y \mapsto H(y, p(s))$.
3. **Position-independent Hamiltonian reduction on $[0, T]$**: decoupled momentum-only equations
   $\dot{y}(s) = \nabla \tilde{H}(q(s))$, $\dot{q}(s) = 0$ and affine representation
   $(y_0 + s u, q_0)$ on $[0, T]$.
4. **SympOCnet trajectories, chain rule, and PINN losses**: pullback trajectories under
   $\varphi = \phi^{-1}$, chain rule equating ODE-derivative and AD-Jacobian residual losses,
   boundary and total loss characterizations, integrable `GSympNet` zero-loss solvability, optimal
   trajectory synthesis, and minimum-energy benchmark verification.

## Main declarations

- **Optimal control equivalence**: `runningCostIntegral`, `trajCostIntegral`,
  `IsAdmissibleControlPair`, `IsAdmissibleTrajectory`,
  `setOf_isAdmissibleControlPair_runningCostIntegral_eq`,
  `sInf_runningCostIntegral_eq_sInf_trajCostIntegral`,
  `isLeast_runningCostIntegral_iff_isLeast_trajCostIntegral`.
- **Control Hamiltonian & sufficiency**: `controlHamiltonian`, `inner_sub_le_controlHamiltonian`,
  `bddAbove_controlHamiltonian_of_isCompact`, `exists_mem_eq_controlHamiltonian_of_isCompact`,
  `controlHamiltonian_univ_half_norm_sq`, `trajCostIntegral_le_of_isHamiltonianODECurveOn`.
- **Position-independent reduction**: `sympAffineCurve`,
  `isHamiltonianODECurveOn_snd_iff_hasDerivAt`,
  `eq_sympAffine_of_isHamiltonianODECurveOn_snd_Icc`, `isHamiltonianODECurveOn_sympAffineCurve`.
- **SympOCnet trajectories & PINN losses**: `sympPhaseTraj`, `sympStateTraj`, `sympCostateTraj`,
  `hasDerivAt_sympPhaseTraj`, `hasDerivAt_sympStateTraj`, `hasDerivAt_sympCostateTraj`,
  `sympBdLoss`, `sympBdLoss_eq_sympStateTraj`, `sympResLoss`, `sympResLossDeriv`,
  `sympResLossDeriv_eq_sympResLoss`, `sympLoss`, `sympLoss_eq_zero_iff`,
  `isHamiltonianODECurveOn_sympPhaseTraj_gSympNet_of_integrable`,
  `sympLoss_gSympNet_eq_zero_of_integrable`,
  `trajCostIntegral_sympStateTraj_gSympNet_le_of_integrable`,
  `quadratic_kinetic_sympLoss_zero_and_optimal`.

## Source correspondence

From `arXiv:2201.05475`, `sec_unconstrained.tex`:
-  (lines 3–13): `runningCostIntegral`, `trajCostIntegral`,
  `IsAdmissibleControlPair`, `IsAdmissibleTrajectory`,
  `isLeast_runningCostIntegral_iff_isLeast_trajCostIntegral`.
- ,  (lines 15–25):
  `controlHamiltonian`, `trajCostIntegral_le_of_isHamiltonianODECurveOn`.
- ,  (lines 29–50):
  `sympAffineCurve`, `isHamiltonianODECurveOn_snd_iff_hasDerivAt`,
  `eq_sympAffine_of_isHamiltonianODECurveOn_snd_Icc`.
- , ,  (lines 57–103):
  `sympPhaseTraj`, `sympStateTraj`, `sympCostateTraj`, `sympBdLoss`, `sympResLoss`,
  `sympResLossDeriv_eq_sympResLoss`, `sympLoss`, `sympLoss_gSympNet_eq_zero_of_integrable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05475

open Dynamics NeuralNetwork MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Unconstrained Optimal Control Equivalence -/

section RunningCost

/-- Running cost functional $\int_0^T \ell(x(s), v(s))\,ds$ of state `x` and control `v`. -/
noncomputable def runningCostIntegral {E : Type*} (ℓ : E → E → ℝ) (T : ℝ) (x v : ℝ → E) : ℝ :=
  ∫ s in (0 : ℝ)..T, ℓ (x s) (v s)

lemma runningCostIntegral_def {E : Type*} (ℓ : E → E → ℝ) (T : ℝ) :
    runningCostIntegral ℓ T = fun x v ↦ ∫ s in (0 : ℝ)..T, ℓ (x s) (v s) := by rfl
@[simp, grind =] lemma runningCostIntegral_apply {E : Type*} (ℓ : E → E → ℝ) (T : ℝ)
    (x v : ℝ → E) : runningCostIntegral ℓ T x v = ∫ s in (0 : ℝ)..T, ℓ (x s) (v s) := by rfl

end RunningCost

section AdmissibleControl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pure-trajectory cost functional $\int_0^T \ell(x(s), \dot{x}(s))\,ds$ on `[0, T]`. -/
noncomputable def trajCostIntegral (ℓ : E → E → ℝ) (T : ℝ) (x : ℝ → E) : ℝ :=
  ∫ s in (0 : ℝ)..T, ℓ (x s) (deriv x s)

lemma trajCostIntegral_def (ℓ : E → E → ℝ) (T : ℝ) :
    trajCostIntegral ℓ T = fun x ↦ ∫ s in (0 : ℝ)..T, ℓ (x s) (deriv x s) := by rfl
@[simp, grind =] lemma trajCostIntegral_apply (ℓ : E → E → ℝ) (T : ℝ) (x : ℝ → E) :
    trajCostIntegral ℓ T x = ∫ s in (0 : ℝ)..T, ℓ (x s) (deriv x s) := by rfl

/-- Admissibility of a state-control pair `(x, v)` on `[0, T]` with control set `U` and endpoints
`x 0 = x₀`, `x T = xT`: continuity on `[0, T]`, Bochner interval-integrability of `v`, and
`x'(s) = v(s) ∈ U` on `(0, T)`. -/
def IsAdmissibleControlPair (U : Set E) (T : ℝ) (x₀ xT : E) (x v : ℝ → E) : Prop :=
  x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧
    IntervalIntegrable v volume 0 T ∧ ∀ s ∈ Ioo 0 T, HasDerivAt x (v s) s ∧ v s ∈ U

lemma isAdmissibleControlPair_def (U : Set E) (T : ℝ) (x₀ xT : E) :
    IsAdmissibleControlPair U T x₀ xT = fun x v ↦
      x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧
        IntervalIntegrable v volume 0 T ∧ ∀ s ∈ Ioo 0 T, HasDerivAt x (v s) s ∧ v s ∈ U := by rfl
@[simp, grind =] lemma isAdmissibleControlPair_iff {U : Set E} {T : ℝ} {x₀ xT : E}
    {x v : ℝ → E} : IsAdmissibleControlPair U T x₀ xT x v ↔
      x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧
        IntervalIntegrable v volume 0 T ∧ ∀ s ∈ Ioo 0 T, HasDerivAt x (v s) s ∧ v s ∈ U := Iff.rfl

/-- Admissibility of a state trajectory `x` on `[0, T]` with velocity constraint `U` and endpoints
`x 0 = x₀`, `x T = xT`: continuity on `[0, T]`, Bochner interval-integrability of `deriv x`, and
differentiability with `deriv x s ∈ U` on `(0, T)`. -/
def IsAdmissibleTrajectory (U : Set E) (T : ℝ) (x₀ xT : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧
    IntervalIntegrable (deriv x) volume 0 T ∧
    ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ x s ∧ deriv x s ∈ U

lemma isAdmissibleTrajectory_def (U : Set E) (T : ℝ) (x₀ xT : E) :
    IsAdmissibleTrajectory U T x₀ xT = fun x ↦
      x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧
        IntervalIntegrable (deriv x) volume 0 T ∧
        ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ x s ∧ deriv x s ∈ U := by rfl
@[simp, grind =] lemma isAdmissibleTrajectory_iff {U : Set E} {T : ℝ} {x₀ xT : E} {x : ℝ → E} :
    IsAdmissibleTrajectory U T x₀ xT x ↔
      x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧
        IntervalIntegrable (deriv x) volume 0 T ∧
        ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ x s ∧ deriv x s ∈ U := Iff.rfl

private lemma ae_uIoc_mem_Ioo {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ s ∂volume, s ∈ uIoc 0 T → s ∈ Ioo 0 T := by
  have hne : ∀ᵐ s ∂volume, s ≠ T := by
    rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton T
  filter_upwards [hne] with s hs_ne hs_uIoc
  rw [uIoc_of_le hT] at hs_uIoc
  exact ⟨hs_uIoc.1, hs_uIoc.2.lt_of_ne hs_ne⟩

/-- Every admissible state-control pair `(x, v)` on `[0, T]` (`0 ≤ T`) yields an admissible
trajectory `x`. -/
theorem IsAdmissibleControlPair.isAdmissibleTrajectory {U : Set E} {T : ℝ} (hT : 0 ≤ T)
    {x₀ xT : E} {x v : ℝ → E} (h : IsAdmissibleControlPair U T x₀ xT x v) :
    IsAdmissibleTrajectory U T x₀ xT x := by
  rcases h with ⟨hx0, hxT, hcont, hv_int, hd⟩
  refine ⟨hx0, hxT, hcont, hv_int.congr_ae ?_, fun s hs ↦
    ⟨(hd s hs).1.differentiableAt, (hd s hs).1.deriv.symm ▸ (hd s hs).2⟩⟩
  change ∀ᵐ s ∂(volume.restrict (uIoc 0 T)), v s = deriv x s
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_uIoc_mem_Ioo hT] with s hs hmem
  exact (hd s (hs hmem)).1.deriv.symm

/-- Along any admissible state-control pair `(x, v)` on `[0, T]` (`0 ≤ T`), `runningCostIntegral`
equals `trajCostIntegral`. -/
theorem IsAdmissibleControlPair.runningCostIntegral_eq_trajCostIntegral {U : Set E} {T : ℝ}
    (hT : 0 ≤ T) {x₀ xT : E} {x v : ℝ → E} (h : IsAdmissibleControlPair U T x₀ xT x v)
    (ℓ : E → E → ℝ) : runningCostIntegral ℓ T x v = trajCostIntegral ℓ T x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_mem_Ioo hT] with s hs hmem
  rw [(h.2.2.2.2 s (hs hmem)).1.deriv]

/-- Every admissible trajectory `x` forms an admissible state-control pair `(x, deriv x)`. -/
theorem IsAdmissibleTrajectory.isAdmissibleControlPair_deriv {U : Set E} {T : ℝ}
    {x₀ xT : E} {x : ℝ → E} (h : IsAdmissibleTrajectory U T x₀ xT x) :
    IsAdmissibleControlPair U T x₀ xT x (deriv x) := by
  rcases h with ⟨hx0, hxT, hcont, hd_int, hd⟩
  exact ⟨hx0, hxT, hcont, hd_int, fun s hs ↦ ⟨(hd s hs).1.hasDerivAt, (hd s hs).2⟩⟩

/-- For `0 ≤ T`, the feasible cost sets of admissible control pairs and admissible trajectories
coincide. -/
theorem setOf_isAdmissibleControlPair_runningCostIntegral_eq {U : Set E} {T : ℝ} (hT : 0 ≤ T)
    (ℓ : E → E → ℝ) (x₀ xT : E) :
    {c : ℝ | ∃ x v, IsAdmissibleControlPair U T x₀ xT x v ∧ runningCostIntegral ℓ T x v = c} =
      {c : ℝ | ∃ x, IsAdmissibleTrajectory U T x₀ xT x ∧ trajCostIntegral ℓ T x = c} := by
  ext c
  exact ⟨fun ⟨x, v, hpair, hcost⟩ ↦ ⟨x, hpair.isAdmissibleTrajectory hT,
    (hpair.runningCostIntegral_eq_trajCostIntegral hT ℓ).symm.trans hcost⟩,
    fun ⟨x, htraj, hcost⟩ ↦ ⟨x, deriv x, htraj.isAdmissibleControlPair_deriv, hcost⟩⟩

/-- Equivalence of the infimal values of the state-control pair and pure-trajectory problems for
`0 ≤ T`. -/
theorem sInf_runningCostIntegral_eq_sInf_trajCostIntegral {U : Set E} {T : ℝ} (hT : 0 ≤ T)
    (ℓ : E → E → ℝ) (x₀ xT : E) :
    sInf {c : ℝ | ∃ x v, IsAdmissibleControlPair U T x₀ xT x v ∧
        runningCostIntegral ℓ T x v = c} =
      sInf {c : ℝ | ∃ x, IsAdmissibleTrajectory U T x₀ xT x ∧ trajCostIntegral ℓ T x = c} :=
  congrArg sInf (setOf_isAdmissibleControlPair_runningCostIntegral_eq hT ℓ x₀ xT)

/-- Attained-minimum (`IsLeast`) equivalence of the state-control pair and pure-trajectory
formulations for `0 ≤ T`, avoiding empty or unbounded `sInf` defaults. -/
theorem isLeast_runningCostIntegral_iff_isLeast_trajCostIntegral {U : Set E} {T : ℝ} (hT : 0 ≤ T)
    (ℓ : E → E → ℝ) (x₀ xT : E) (c₀ : ℝ) :
    IsLeast {c : ℝ | ∃ x v, IsAdmissibleControlPair U T x₀ xT x v ∧
        runningCostIntegral ℓ T x v = c} c₀ ↔
      IsLeast {c : ℝ | ∃ x, IsAdmissibleTrajectory U T x₀ xT x ∧
        trajCostIntegral ℓ T x = c} c₀ := by
  rw [setOf_isAdmissibleControlPair_runningCostIntegral_eq hT ℓ x₀ xT]

end AdmissibleControl

/-! ### Control Hamiltonian and Rockafellar–Pontryagin Sufficiency -/

section ControlHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unconstrained optimal control Hamiltonian
$H(x, p) = \sup_{v \in U} \{\langle v, p \rangle - \ell(x, v)\}$ on phase space `E × E`. -/
noncomputable def controlHamiltonian (U : Set E) (ℓ : E → E → ℝ) (z : E × E) : ℝ :=
  sSup ((fun v ↦ ⟪v, z.2⟫_ℝ - ℓ z.1 v) '' U)

lemma controlHamiltonian_def (U : Set E) (ℓ : E → E → ℝ) :
    controlHamiltonian U ℓ = fun z ↦ sSup ((fun v ↦ ⟪v, z.2⟫_ℝ - ℓ z.1 v) '' U) := by rfl
@[simp, grind =] lemma controlHamiltonian_apply (U : Set E) (ℓ : E → E → ℝ) (z : E × E) :
    controlHamiltonian U ℓ z = sSup ((fun v ↦ ⟪v, z.2⟫_ℝ - ℓ z.1 v) '' U) := by rfl

/-- Pointwise Fenchel–Pontryagin upper bound `⟪v, z.2⟫ - ℓ z.1 v ≤ controlHamiltonian U ℓ z`
for `v ∈ U` when the image set over `U` is bounded above. -/
theorem inner_sub_le_controlHamiltonian {U : Set E} {ℓ : E → E → ℝ} {z : E × E} {v : E}
    (hv : v ∈ U) (hbdd : BddAbove ((fun w ↦ ⟪w, z.2⟫_ℝ - ℓ z.1 w) '' U)) :
    ⟪v, z.2⟫_ℝ - ℓ z.1 v ≤ controlHamiltonian U ℓ z :=
  le_csSup hbdd (mem_image_of_mem _ hv)

/-- Compactness of `U` and continuity of `v ↦ ℓ z.1 v` on `U` imply boundedness above of the set
defining `controlHamiltonian U ℓ z`. -/
theorem bddAbove_controlHamiltonian_of_isCompact {U : Set E} (hU : IsCompact U)
    {ℓ : E → E → ℝ} {z : E × E} (hℓ : ContinuousOn (ℓ z.1) U) :
    BddAbove ((fun v ↦ ⟪v, z.2⟫_ℝ - ℓ z.1 v) '' U) :=
  (hU.image_of_continuousOn ((continuous_id.inner continuous_const).continuousOn.sub hℓ)).bddAbove

/-- When `U` is compact and nonempty and `v ↦ ℓ z.1 v` is continuous on `U`, the supremum
defining `controlHamiltonian U ℓ z` is attained at some `v ∈ U`. -/
theorem exists_mem_eq_controlHamiltonian_of_isCompact {U : Set E} (hU : IsCompact U)
    (hne : U.Nonempty) {ℓ : E → E → ℝ} {z : E × E} (hℓ : ContinuousOn (ℓ z.1) U) :
    ∃ v ∈ U, ⟪v, z.2⟫_ℝ - ℓ z.1 v = controlHamiltonian U ℓ z := by
  let φ : E → ℝ := fun w ↦ ⟪w, z.2⟫_ℝ - ℓ z.1 w
  have hcont : ContinuousOn φ U := (continuous_id.inner continuous_const).continuousOn.sub hℓ
  obtain ⟨v, hvU, hvmax⟩ := hU.exists_isMaxOn hne hcont
  refine ⟨v, hvU, le_antisymm
    (inner_sub_le_controlHamiltonian hvU (bddAbove_controlHamiltonian_of_isCompact hU hℓ)) ?_⟩
  refine csSup_le (hne.image φ) ?_
  rintro _ ⟨w, hwU, rfl⟩; exact hvmax hwU

/-- Closed-form evaluation $\frac{1}{2}\|p\|^2$ of `controlHamiltonian` for quadratic kinetic
cost $\ell(x, v) = \frac{1}{2}\|v\|^2$ on `U = Set.univ`. -/
theorem controlHamiltonian_univ_half_norm_sq (x p : E) :
    controlHamiltonian Set.univ (fun _ v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) (x, p) =
      (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  have hident : ∀ v : E, ⟪v, p⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2 =
      (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖v - p‖ ^ 2 := fun v ↦ by
    rw [norm_sub_sq_real]; ring
  have hub : ∀ y ∈ (fun v : E ↦ ⟪v, p⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2) '' Set.univ,
      y ≤ (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
    rintro _ ⟨v, -, rfl⟩; dsimp only; rw [hident v]; linarith [sq_nonneg ‖v - p‖]
  refine le_antisymm (csSup_le ((univ_nonempty (α := E)).image _) hub) ?_
  have hp : ⟪p, p⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
    rw [hident p, sub_self, norm_zero]; ring
  rw [← hp]
  exact le_csSup ⟨(1 / 2 : ℝ) * ‖p‖ ^ 2, hub⟩ (mem_image_of_mem _ (mem_univ p))

end ControlHamiltonian

section HamiltonianSufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma concaveOn_univ_sub_le_inner_gradient {g : E → ℝ} {x₀ : E}
    (hconc : ConcaveOn ℝ Set.univ g) (hdiff : DifferentiableAt ℝ g x₀) (y : E) :
    g y - g x₀ ≤ ⟪gradient g x₀, y - x₀⟫_ℝ := by
  have haff : HasDerivAt (fun t : ℝ ↦ x₀ + t • (y - x₀)) (y - x₀) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x₀)).const_add x₀
    rwa [one_smul] at h1
  have hg0 : HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradient g x₀))
      (x₀ + (0 : ℝ) • (y - x₀)) := by
    have h0 : x₀ + (0 : ℝ) • (y - x₀) = x₀ := by simp
    rw [h0]; exact hdiff.hasGradientAt.hasFDerivAt
  have hray : HasDerivAt (fun t : ℝ ↦ g (x₀ + t • (y - x₀))) ⟪gradient g x₀, y - x₀⟫_ℝ 0 := by
    have hc := hg0.comp_hasDerivAt 0 haff
    rwa [InnerProductSpace.toDual_apply_apply] at hc
  refine ge_of_tendsto hray.tendsto_slope_zero_right ?_
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ ht ↦ ⟨ht.2, ht.1⟩⟩
  filter_upwards [hmem] with t ⟨ht0, ht1⟩
  have hconv := hconc.2 (mem_univ x₀) (mem_univ y) (sub_nonneg.mpr ht1.le) ht0.le
    (sub_add_cancel 1 t)
  have hpt : (1 - t) • x₀ + t • y = x₀ + t • (y - x₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hpt] at hconv
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hconv ⊢
  rw [le_inv_mul_iff₀ ht0]; linarith

/-- **Rockafellar–Pontryagin Hamiltonian ODE global optimality sufficiency**: if `(x_star, p)` is
an admissible trajectory and continuous costate on `[0, T]` (`0 ≤ T`) solving the Hamiltonian ODE
for `controlHamiltonian U ℓ` on `(0, T)` where `controlHamiltonian U ℓ` is differentiable,
state-concave, bounded above, and attained by `deriv x_star s`, then `x_star` globally minimizes
`trajCostIntegral ℓ T` over all admissible trajectories with interval-integrable running cost. -/
theorem trajCostIntegral_le_of_isHamiltonianODECurveOn {U : Set E} {ℓ : E → E → ℝ}
    {T : ℝ} (hT : 0 ≤ T) {x₀ xT : E} {x_star p : ℝ → E}
    (hx_star : IsAdmissibleTrajectory U T x₀ xT x_star) (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_int : IntervalIntegrable (deriv p) volume 0 T)
    (hode : IsHamiltonianODECurveOn (controlHamiltonian U ℓ) (fun s ↦ (x_star s, p s)) (Ioo 0 T))
    (hH_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ (controlHamiltonian U ℓ) (x_star s, p s))
    (hH_conc : ∀ s ∈ Ioo 0 T, ConcaveOn ℝ Set.univ (fun y ↦ controlHamiltonian U ℓ (y, p s)))
    (hattain : ∀ s ∈ Ioo 0 T, controlHamiltonian U ℓ (x_star s, p s) =
      ⟪deriv x_star s, p s⟫_ℝ - ℓ (x_star s) (deriv x_star s))
    (hbdd : ∀ s ∈ Ioo 0 T, ∀ y : E, BddAbove ((fun v ↦ ⟪v, p s⟫_ℝ - ℓ y v) '' U))
    (hx_star_cost : IntervalIntegrable (fun s ↦ ℓ (x_star s) (deriv x_star s)) volume 0 T)
    {x : ℝ → E} (hx : IsAdmissibleTrajectory U T x₀ xT x)
    (hx_cost : IntervalIntegrable (fun s ↦ ℓ (x s) (deriv x s)) volume 0 T) :
    trajCostIntegral ℓ T x_star ≤ trajCostIntegral ℓ T x := by
  have hode_grad := (isHamiltonianODECurveOn_iff_hasDerivAt_gradient hH_diff).mp hode
  have hx_sub_cont : ContinuousOn (fun s ↦ x s - x_star s) (Icc 0 T) :=
    hx.2.2.1.sub hx_star.2.2.1
  have hdx_sub_int : IntervalIntegrable (fun s ↦ deriv x s - deriv x_star s) volume 0 T :=
    hx.2.2.2.1.sub hx_star.2.2.2.1
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    (F := ∅) hT hx_sub_cont hp_cont hdx_sub_int hp_int
    (fun s hs ↦ (hx.2.2.2.2 s hs.1).1.hasDerivAt.sub (hx_star.2.2.2.2 s hs.1).1.hasDerivAt)
    (fun s hs ↦ (hode_grad s hs.1).2.differentiableAt.hasDerivAt)
  simp only [hx.1, hx_star.1, hx.2.1, hx_star.2.1, sub_self, inner_zero_right] at hibp
  have hint_lhs := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn
    hT hx_sub_cont hp_cont hdx_sub_int hp_int
  have hmono : ∫ s in (0 : ℝ)..T,
      (⟪p s, deriv x s - deriv x_star s⟫_ℝ + ⟪deriv p s, x s - x_star s⟫_ℝ) ≤
      ∫ s in (0 : ℝ)..T, (ℓ (x s) (deriv x s) - ℓ (x_star s) (deriv x_star s)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hT hint_lhs
      (hx_cost.sub hx_star_cost) fun s hs ↦ ?_
    have hinl : DifferentiableAt ℝ (fun y : E ↦ (y, p s)) (x_star s) :=
      (((ContinuousLinearMap.id ℝ E).hasFDerivAt (x := x_star s)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (p s) (x_star s))).differentiableAt
    have hdiff_q : DifferentiableAt ℝ (controlHamiltonian U ℓ ∘ fun y : E ↦ (y, p s))
        (x_star s) := DifferentiableAt.comp (x_star s) (hH_diff s hs) hinl
    have hconc_ineq := concaveOn_univ_sub_le_inner_gradient (hH_conc s hs) hdiff_q (x s)
    have hdp_eq : deriv p s = -gradient (fun y ↦ controlHamiltonian U ℓ (y, p s)) (x_star s) :=
      (hode_grad s hs).2.deriv
    have hsup_ineq := inner_sub_le_controlHamiltonian (ℓ := ℓ) (z := (x s, p s))
      (hx.2.2.2.2 s hs).2 (hbdd s hs (x s))
    have hatt := hattain s hs
    have hgrad_inner : ⟪gradient (fun y ↦ controlHamiltonian U ℓ (y, p s)) (x_star s),
        x s - x_star s⟫_ℝ = -⟪deriv p s, x s - x_star s⟫_ℝ := by
      rw [hdp_eq, inner_neg_left, neg_neg]
    have hinner_diff : ⟪p s, deriv x s - deriv x_star s⟫_ℝ =
        ⟪deriv x s, p s⟫_ℝ - ⟪deriv x_star s, p s⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm (p s) (deriv x s),
        real_inner_comm (p s) (deriv x_star s)]
    linarith
  rw [hibp, intervalIntegral.integral_sub hx_cost hx_star_cost] at hmono
  simp only [trajCostIntegral_apply]; linarith

end HamiltonianSufficiency

/-! ### Position-Independent Hamiltonian Reduction on `[0, T]` -/

section SympAffineReduction

/-- Affine latent phase-space curve $s \mapsto (y_0 + s u, q_0)$ in transformed coordinates. -/
def sympAffineCurve {E : Type*} [Add E] [SMul ℝ E] (y₀ q₀ u : E) (s : ℝ) : E × E :=
  (y₀ + s • u, q₀)

lemma sympAffineCurve_def {E : Type*} [Add E] [SMul ℝ E] (y₀ q₀ u : E) :
    sympAffineCurve y₀ q₀ u = fun s ↦ (y₀ + s • u, q₀) := by rfl
@[simp, grind =] lemma sympAffineCurve_apply {E : Type*} [Add E] [SMul ℝ E] (y₀ q₀ u : E)
    (s : ℝ) : sympAffineCurve y₀ q₀ u s = (y₀ + s • u, q₀) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When `H₀ : E → ℝ` is differentiable along `(w s).2`, the Hamiltonian ODE for `(y, q) ↦ H₀ q`
reduces to `y'(s) = ∇H₀(q(s))` and `q'(s) = 0`. -/
theorem isHamiltonianODECurveOn_snd_iff_hasDerivAt {H₀ : E → ℝ} {w : ℝ → E × E} {I : Set ℝ}
    (hH₀ : ∀ s ∈ I, DifferentiableAt ℝ H₀ (w s).2) :
    IsHamiltonianODECurveOn (fun p : E × E ↦ H₀ p.2) w I ↔
      ∀ s ∈ I, HasDerivAt (fun t ↦ (w t).1) (gradient H₀ (w s).2) s ∧
        HasDerivAt (fun t ↦ (w t).2) 0 s := by
  have hdiff : ∀ s ∈ I, DifferentiableAt ℝ (fun p : E × E ↦ H₀ p.2) (w s) :=
    fun s hs ↦ (hH₀ s hs).comp (w s) differentiableAt_snd
  rw [isHamiltonianODECurveOn_iff_hasDerivAt_gradient hdiff]
  refine forall₂_congr fun s _ ↦ and_congr_right fun _ ↦ ?_
  rw [(hasGradientAt_const (w s).1 (H₀ (w s).2)).gradient, neg_zero]

/-- On `[0, T]` (`0 ≤ T`), every solution `w` of `IsHamiltonianODECurveOn (fun p ↦ H₀ p.2) w`
satisfies `w s = sympAffineCurve (w 0).1 (w 0).2 (gradient H₀ (w 0).2) s` for all `s ∈ [0, T]`. -/
theorem eq_sympAffine_of_isHamiltonianODECurveOn_snd_Icc {H₀ : E → ℝ} {w : ℝ → E × E}
    {T : ℝ} (hT : 0 ≤ T) (hw : IsHamiltonianODECurveOn (fun p : E × E ↦ H₀ p.2) w (Icc 0 T))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    w s = sympAffineCurve (w 0).1 (w 0).2 (gradient H₀ (w 0).2) s := by
  rw [isHamiltonianODECurveOn_iff] at hw
  have hw' : ∀ t ∈ Icc 0 T, HasDerivAt w
      ((TauCeti.stdSymplecticForm (V := E)).hamiltonianVectorField
        (Dynamics.integrableHamiltonian H₀) (w t)) t := by
    simpa only [show (fun p : E × E ↦ H₀ p.2) = Dynamics.integrableHamiltonian H₀ from
      funext fun p ↦ (Dynamics.integrableHamiltonian_apply H₀ p.1 p.2).symm] using hw
  simpa [sub_zero, sympAffineCurve_apply] using
    Dynamics.eq_unperturbedOrbit_of_hasDerivAt_integrableHamiltonian
      isPreconnected_Icc hw' (left_mem_Icc.mpr hT) hs

/-- Conversely, when `u = gradient H₀ q₀`, `sympAffineCurve y₀ q₀ u` solves the
position-independent Hamiltonian ODE for `(y, q) ↦ H₀ q` on `ℝ`. -/
theorem isHamiltonianODECurveOn_sympAffineCurve (H₀ : E → ℝ) (y₀ q₀ : E) {u : E}
    (hu : u = gradient H₀ q₀) :
    IsHamiltonianODECurveOn (fun p : E × E ↦ H₀ p.2) (sympAffineCurve y₀ q₀ u) Set.univ := by
  subst hu
  rw [isHamiltonianODECurveOn_iff,
    show (fun p : E × E ↦ H₀ p.2) = Dynamics.integrableHamiltonian H₀ from
      funext fun p ↦ (Dynamics.integrableHamiltonian_apply H₀ p.1 p.2).symm]
  exact fun s _ ↦ Dynamics.hasDerivAt_unperturbedOrbit H₀ y₀ q₀ s

end SympAffineReduction

/-! ### SympOCnet Trajectory Parameterization, Chain Rule, and PINN Losses -/

section SympTrajDefs

variable {E : Type*} [Add E] [SMul ℝ E]

/-- Phase-space trajectory $s \mapsto \varphi(y_0 + s u, q_0)$ parameterized by `φ` and
`(y₀, q₀, u)`. -/
def sympPhaseTraj (φ : E × E → E × E) (y₀ q₀ u : E) (s : ℝ) : E × E := φ (y₀ + s • u, q₀)

lemma sympPhaseTraj_def (φ : E × E → E × E) (y₀ q₀ u : E) :
    sympPhaseTraj φ y₀ q₀ u = fun s ↦ φ (y₀ + s • u, q₀) := by rfl
@[simp, grind =] lemma sympPhaseTraj_apply (φ : E × E → E × E) (y₀ q₀ u : E) (s : ℝ) :
    sympPhaseTraj φ y₀ q₀ u s = φ (y₀ + s • u, q₀) := by rfl
lemma sympPhaseTraj_eq_comp (φ : E × E → E × E) (y₀ q₀ u : E) :
    sympPhaseTraj φ y₀ q₀ u = φ ∘ sympAffineCurve y₀ q₀ u := by rfl

/-- State trajectory $s \mapsto \varphi_1(y_0 + s u, q_0)$ from the first component of `φ`. -/
def sympStateTraj (φ : E × E → E × E) (y₀ q₀ u : E) (s : ℝ) : E := (φ (y₀ + s • u, q₀)).1

lemma sympStateTraj_def (φ : E × E → E × E) (y₀ q₀ u : E) :
    sympStateTraj φ y₀ q₀ u = fun s ↦ (φ (y₀ + s • u, q₀)).1 := by rfl
@[simp, grind =] lemma sympStateTraj_apply (φ : E × E → E × E) (y₀ q₀ u : E) (s : ℝ) :
    sympStateTraj φ y₀ q₀ u s = (φ (y₀ + s • u, q₀)).1 := by rfl

/-- Costate trajectory $s \mapsto \varphi_2(y_0 + s u, q_0)$ from the second component of `φ`. -/
def sympCostateTraj (φ : E × E → E × E) (y₀ q₀ u : E) (s : ℝ) : E := (φ (y₀ + s • u, q₀)).2

lemma sympCostateTraj_def (φ : E × E → E × E) (y₀ q₀ u : E) :
    sympCostateTraj φ y₀ q₀ u = fun s ↦ (φ (y₀ + s • u, q₀)).2 := by rfl
@[simp, grind =] lemma sympCostateTraj_apply (φ : E × E → E × E) (y₀ q₀ u : E) (s : ℝ) :
    sympCostateTraj φ y₀ q₀ u s = (φ (y₀ + s • u, q₀)).2 := by rfl

end SympTrajDefs

section SympChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time derivative of `sympPhaseTraj φ y₀ q₀ u` at `s` via the chain rule. -/
theorem hasDerivAt_sympPhaseTraj {φ : E × E → E × E} {y₀ q₀ u : E} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ (y₀ + s • u, q₀)) :
    HasDerivAt (sympPhaseTraj φ y₀ q₀ u) (fderiv ℝ φ (y₀ + s • u, q₀) (u, 0)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ y₀ + t • u) u s := by
    have h0 := ((hasDerivAt_id' s).smul_const u).const_add y₀
    rwa [one_smul] at h0
  exact hφ.hasFDerivAt.comp_hasDerivAt s (h1.prodMk (hasDerivAt_const s q₀))

/-- Chain-rule formula $\frac{d}{ds}\varphi_1(y_0 + s u, q_0) = D_y\varphi_1(y_0 + s u, q_0)\,u$
for the state velocity. -/
theorem hasDerivAt_sympStateTraj {φ : E × E → E × E} {y₀ q₀ u : E} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ (y₀ + s • u, q₀)) :
    HasDerivAt (sympStateTraj φ y₀ q₀ u)
      (fderiv ℝ (fun y ↦ (φ (y, q₀)).1) (y₀ + s • u) u) s := by
  have hinl : HasFDerivAt (fun y : E ↦ (y, q₀)) (ContinuousLinearMap.inl ℝ E E) (y₀ + s • u) :=
    (hasFDerivAt_id (y₀ + s • u)).prodMk (hasFDerivAt_const q₀ (y₀ + s • u))
  have hpart : HasFDerivAt (fun y ↦ (φ (y, q₀)).1)
      ((ContinuousLinearMap.fst ℝ E E).comp
        ((fderiv ℝ φ (y₀ + s • u, q₀)).comp (ContinuousLinearMap.inl ℝ E E))) (y₀ + s • u) :=
    (hφ.hasFDerivAt.comp (y₀ + s • u) hinl).fst
  rw [hpart.fderiv]
  exact (hasDerivAt_sympPhaseTraj hφ).fst

/-- Chain-rule formula $\frac{d}{ds}\varphi_2(y_0 + s u, q_0) = D_y\varphi_2(y_0 + s u, q_0)\,u$
for the costate velocity. -/
theorem hasDerivAt_sympCostateTraj {φ : E × E → E × E} {y₀ q₀ u : E} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ (y₀ + s • u, q₀)) :
    HasDerivAt (sympCostateTraj φ y₀ q₀ u)
      (fderiv ℝ (fun y ↦ (φ (y, q₀)).2) (y₀ + s • u) u) s := by
  have hinl : HasFDerivAt (fun y : E ↦ (y, q₀)) (ContinuousLinearMap.inl ℝ E E) (y₀ + s • u) :=
    (hasFDerivAt_id (y₀ + s • u)).prodMk (hasFDerivAt_const q₀ (y₀ + s • u))
  have hpart : HasFDerivAt (fun y ↦ (φ (y, q₀)).2)
      ((ContinuousLinearMap.snd ℝ E E).comp
        ((fderiv ℝ φ (y₀ + s • u, q₀)).comp (ContinuousLinearMap.inl ℝ E E))) (y₀ + s • u) :=
    (hφ.hasFDerivAt.comp (y₀ + s • u) hinl).snd
  rw [hpart.fderiv]
  exact (hasDerivAt_sympPhaseTraj hφ).snd

end SympChainRule

section SympBdLoss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Boundary-condition squared-norm loss
$\|\varphi_1(y_0, q_0) - x_0\|^2 + \|\varphi_1(y_0 + T u, q_0) - x_T\|^2$. -/
def sympBdLoss (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) : ℝ :=
  ‖(φ (y₀, q₀)).1 - x₀‖ ^ 2 + ‖(φ (y₀ + T • u, q₀)).1 - xT‖ ^ 2

lemma sympBdLoss_def (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) :
    sympBdLoss φ y₀ q₀ u T x₀ xT =
      ‖(φ (y₀, q₀)).1 - x₀‖ ^ 2 + ‖(φ (y₀ + T • u, q₀)).1 - xT‖ ^ 2 := by rfl
@[simp, grind =] lemma sympBdLoss_apply (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) :
    sympBdLoss φ y₀ q₀ u T x₀ xT =
      ‖(φ (y₀, q₀)).1 - x₀‖ ^ 2 + ‖(φ (y₀ + T • u, q₀)).1 - xT‖ ^ 2 := by rfl

/-- Endpoint-trajectory identity $\mathcal{L}_{\mathrm{bd}} = \|x(0) - x_0\|^2 + \|x(T) - x_T\|^2$
along `x = sympStateTraj φ y₀ q₀ u`. -/
theorem sympBdLoss_eq_sympStateTraj (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) :
    sympBdLoss φ y₀ q₀ u T x₀ xT =
      ‖sympStateTraj φ y₀ q₀ u 0 - x₀‖ ^ 2 + ‖sympStateTraj φ y₀ q₀ u T - xT‖ ^ 2 := by
  simp

/-- `sympBdLoss` is nonnegative. -/
theorem sympBdLoss_nonneg (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) :
    0 ≤ sympBdLoss φ y₀ q₀ u T x₀ xT :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `sympBdLoss` vanishes iff `(φ (y₀, q₀)).1 = x₀` and `(φ (y₀ + T • u, q₀)).1 = xT`. -/
theorem sympBdLoss_eq_zero_iff {φ : E × E → E × E} {y₀ q₀ u : E} {T : ℝ} {x₀ xT : E} :
    sympBdLoss φ y₀ q₀ u T x₀ xT = 0 ↔
      (φ (y₀, q₀)).1 = x₀ ∧ (φ (y₀ + T • u, q₀)).1 = xT := by
  rw [sympBdLoss_apply, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero]

end SympBdLoss

section SympLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Physics-informed Hamiltonian residual loss in automatic-differentiation Jacobian form across
collocation times `pts : Fin N → ℝ`. -/
noncomputable def sympResLoss (H : E × E → ℝ) (φ : E × E → E × E)
    (y₀ q₀ u : E) {N : ℕ} (pts : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, ‖fderiv ℝ (fun y ↦ (φ (y, q₀)).1) (y₀ + pts j • u) u -
      gradient (fun p ↦ H ((φ (y₀ + pts j • u, q₀)).1, p)) (φ (y₀ + pts j • u, q₀)).2‖ ^ 2) +
  ∑ j : Fin N, ‖fderiv ℝ (fun y ↦ (φ (y, q₀)).2) (y₀ + pts j • u) u +
      gradient (fun x ↦ H (x, (φ (y₀ + pts j • u, q₀)).2)) (φ (y₀ + pts j • u, q₀)).1‖ ^ 2

lemma sympResLoss_def (H : E × E → ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) {N : ℕ}
    (pts : Fin N → ℝ) : sympResLoss H φ y₀ q₀ u pts =
    (∑ j : Fin N, ‖fderiv ℝ (fun y ↦ (φ (y, q₀)).1) (y₀ + pts j • u) u -
        gradient (fun p ↦ H ((φ (y₀ + pts j • u, q₀)).1, p)) (φ (y₀ + pts j • u, q₀)).2‖ ^ 2) +
    ∑ j : Fin N, ‖fderiv ℝ (fun y ↦ (φ (y, q₀)).2) (y₀ + pts j • u) u +
        gradient (fun x ↦ H (x, (φ (y₀ + pts j • u, q₀)).2)) (φ (y₀ + pts j • u, q₀)).1‖ ^ 2 := by
  rfl
@[simp, grind =] lemma sympResLoss_apply (H : E × E → ℝ) (φ : E × E → E × E) (y₀ q₀ u : E)
    {N : ℕ} (pts : Fin N → ℝ) : sympResLoss H φ y₀ q₀ u pts =
    (∑ j : Fin N, ‖fderiv ℝ (fun y ↦ (φ (y, q₀)).1) (y₀ + pts j • u) u -
        gradient (fun p ↦ H ((φ (y₀ + pts j • u, q₀)).1, p)) (φ (y₀ + pts j • u, q₀)).2‖ ^ 2) +
    ∑ j : Fin N, ‖fderiv ℝ (fun y ↦ (φ (y, q₀)).2) (y₀ + pts j • u) u +
        gradient (fun x ↦ H (x, (φ (y₀ + pts j • u, q₀)).2)) (φ (y₀ + pts j • u, q₀)).1‖ ^ 2 := by
  rfl

/-- Physics-informed Hamiltonian residual loss in time-derivative ODE form along
`sympStateTraj φ y₀ q₀ u` and `sympCostateTraj φ y₀ q₀ u`. -/
noncomputable def sympResLossDeriv (H : E × E → ℝ) (φ : E × E → E × E)
    (y₀ q₀ u : E) {N : ℕ} (pts : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, ‖deriv (sympStateTraj φ y₀ q₀ u) (pts j) -
      gradient (fun p ↦ H (sympStateTraj φ y₀ q₀ u (pts j), p))
        (sympCostateTraj φ y₀ q₀ u (pts j))‖ ^ 2) +
  ∑ j : Fin N, ‖deriv (sympCostateTraj φ y₀ q₀ u) (pts j) +
      gradient (fun x ↦ H (x, sympCostateTraj φ y₀ q₀ u (pts j)))
        (sympStateTraj φ y₀ q₀ u (pts j))‖ ^ 2

lemma sympResLossDeriv_def (H : E × E → ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) {N : ℕ}
    (pts : Fin N → ℝ) : sympResLossDeriv H φ y₀ q₀ u pts =
    (∑ j : Fin N, ‖deriv (sympStateTraj φ y₀ q₀ u) (pts j) -
        gradient (fun p ↦ H (sympStateTraj φ y₀ q₀ u (pts j), p))
          (sympCostateTraj φ y₀ q₀ u (pts j))‖ ^ 2) +
    ∑ j : Fin N, ‖deriv (sympCostateTraj φ y₀ q₀ u) (pts j) +
        gradient (fun x ↦ H (x, sympCostateTraj φ y₀ q₀ u (pts j)))
          (sympStateTraj φ y₀ q₀ u (pts j))‖ ^ 2 := by rfl
@[simp, grind =] lemma sympResLossDeriv_apply (H : E × E → ℝ) (φ : E × E → E × E) (y₀ q₀ u : E)
    {N : ℕ} (pts : Fin N → ℝ) : sympResLossDeriv H φ y₀ q₀ u pts =
    (∑ j : Fin N, ‖deriv (sympStateTraj φ y₀ q₀ u) (pts j) -
        gradient (fun p ↦ H (sympStateTraj φ y₀ q₀ u (pts j), p))
          (sympCostateTraj φ y₀ q₀ u (pts j))‖ ^ 2) +
    ∑ j : Fin N, ‖deriv (sympCostateTraj φ y₀ q₀ u) (pts j) +
        gradient (fun x ↦ H (x, sympCostateTraj φ y₀ q₀ u (pts j)))
          (sympStateTraj φ y₀ q₀ u (pts j))‖ ^ 2 := by rfl

/-- When `φ` is differentiable at every collocation point `(y₀ + pts j • u, q₀)`, the ODE
time-derivative loss `sympResLossDeriv` equals the AD Jacobian loss `sympResLoss`. -/
theorem sympResLossDeriv_eq_sympResLoss (H : E × E → ℝ) {φ : E × E → E × E}
    {y₀ q₀ u : E} {N : ℕ} {pts : Fin N → ℝ}
    (hφ : ∀ j : Fin N, DifferentiableAt ℝ φ (y₀ + pts j • u, q₀)) :
    sympResLossDeriv H φ y₀ q₀ u pts = sympResLoss H φ y₀ q₀ u pts := by
  rw [sympResLossDeriv_apply, sympResLoss_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [(hasDerivAt_sympStateTraj (hφ j)).deriv, sympStateTraj_apply, sympCostateTraj_apply]
  · rw [(hasDerivAt_sympCostateTraj (hφ j)).deriv, sympStateTraj_apply, sympCostateTraj_apply]

/-- Weighted total SympOCnet loss
$\mathcal{L} = \mathcal{L}_{\mathrm{res}} + \lambda\,\mathcal{L}_{\mathrm{bd}}$. -/
noncomputable def sympLoss (H : E × E → ℝ) (lam : ℝ) (φ : E × E → E × E)
    (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) {N : ℕ} (pts : Fin N → ℝ) : ℝ :=
  sympResLoss H φ y₀ q₀ u pts + lam * sympBdLoss φ y₀ q₀ u T x₀ xT

lemma sympLoss_def (H : E × E → ℝ) (lam : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ)
    (x₀ xT : E) {N : ℕ} (pts : Fin N → ℝ) : sympLoss H lam φ y₀ q₀ u T x₀ xT pts =
    sympResLoss H φ y₀ q₀ u pts + lam * sympBdLoss φ y₀ q₀ u T x₀ xT := by rfl
@[simp, grind =] lemma sympLoss_apply (H : E × E → ℝ) (lam : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E)
    (T : ℝ) (x₀ xT : E) {N : ℕ} (pts : Fin N → ℝ) : sympLoss H lam φ y₀ q₀ u T x₀ xT pts =
    sympResLoss H φ y₀ q₀ u pts + lam * sympBdLoss φ y₀ q₀ u T x₀ xT := by rfl

/-- `sympResLoss` is nonnegative. -/
theorem sympResLoss_nonneg (H : E × E → ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) {N : ℕ}
    (pts : Fin N → ℝ) : 0 ≤ sympResLoss H φ y₀ q₀ u pts :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `sympResLossDeriv` is nonnegative. -/
theorem sympResLossDeriv_nonneg (H : E × E → ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) {N : ℕ}
    (pts : Fin N → ℝ) : 0 ≤ sympResLossDeriv H φ y₀ q₀ u pts :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 ≤ lam`, `sympLoss` is nonnegative. -/
theorem sympLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (H : E × E → ℝ) (φ : E × E → E × E)
    (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) {N : ℕ} (pts : Fin N → ℝ) :
    0 ≤ sympLoss H lam φ y₀ q₀ u T x₀ xT pts :=
  add_nonneg (sympResLoss_nonneg H φ y₀ q₀ u pts)
    (mul_nonneg hlam (sympBdLoss_nonneg φ y₀ q₀ u T x₀ xT))

/-- `sympResLoss` vanishes iff Hamilton's state and costate equations in Jacobian form hold at
every collocation point `pts j`. -/
theorem sympResLoss_eq_zero_iff {H : E × E → ℝ} {φ : E × E → E × E}
    {y₀ q₀ u : E} {N : ℕ} {pts : Fin N → ℝ} :
    sympResLoss H φ y₀ q₀ u pts = 0 ↔ ∀ j : Fin N,
      fderiv ℝ (fun y ↦ (φ (y, q₀)).1) (y₀ + pts j • u) u =
        gradient (fun p ↦ H ((φ (y₀ + pts j • u, q₀)).1, p)) (φ (y₀ + pts j • u, q₀)).2 ∧
      fderiv ℝ (fun y ↦ (φ (y, q₀)).2) (y₀ + pts j • u) u =
        -gradient (fun x ↦ H (x, (φ (y₀ + pts j • u, q₀)).2)) (φ (y₀ + pts j • u, q₀)).1 := by
  rw [sympResLoss_apply,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg]
  exact forall_and.symm

/-- For `0 < lam`, `sympLoss` vanishes iff `sympResLoss` vanishes and both state boundary
conditions hold. -/
theorem sympLoss_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) {H : E × E → ℝ} {φ : E × E → E × E}
    {y₀ q₀ u : E} {T : ℝ} {x₀ xT : E} {N : ℕ} {pts : Fin N → ℝ} :
    sympLoss H lam φ y₀ q₀ u T x₀ xT pts = 0 ↔ sympResLoss H φ y₀ q₀ u pts = 0 ∧
      (φ (y₀, q₀)).1 = x₀ ∧ (φ (y₀ + T • u, q₀)).1 = xT := by
  rw [sympLoss_apply, add_eq_zero_iff_of_nonneg (sympResLoss_nonneg H φ y₀ q₀ u pts)
    (mul_nonneg hlam.le (sympBdLoss_nonneg φ y₀ q₀ u T x₀ xT)),
    mul_eq_zero, or_iff_right hlam.ne', sympBdLoss_eq_zero_iff]

end SympLoss

section IntegrableGSympNetLoss

/-- When `φ = GSympNet.eval net σ` has differentiable activation `σ`, reduces `H` to
`(H ∘ φ)(y, q) = H₀ q`, and `u = gradient H₀ q₀`, `sympPhaseTraj φ y₀ q₀ u` solves the
Hamiltonian ODE for `H` on `ℝ`. -/
theorem isHamiltonianODECurveOn_sympPhaseTraj_gSympNet_of_integrable {n : ℕ}
    (net : GSympNet n) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {H₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hH_comp : H ∘ GSympNet.eval net σ = fun w ↦ H₀ w.2)
    {y₀ q₀ u : EuclideanSpace ℝ (Fin n)} (hu : u = gradient H₀ q₀) :
    IsHamiltonianODECurveOn H (sympPhaseTraj (GSympNet.eval net σ) y₀ q₀ u) Set.univ := by
  subst hu
  have hφ_diff : Differentiable ℝ (GSympNet.eval net σ) :=
    (isCanonicalMap_iff.mp (GSympNet.isCanonicalMap_eval net hσ)).1
  rw [isHamiltonianODECurveOn_comp_iff_of_isCanonicalMap
    (GSympNet.eval_evalInv net σ) (GSympNet.evalInv_eval net σ)
    (GSympNet.isCanonicalMap_evalInv net hσ) hφ_diff]
  have hcomp_curve :
      (GSympNet.evalInv net σ ∘ sympPhaseTraj (GSympNet.eval net σ) y₀ q₀ (gradient H₀ q₀)) =
        fun s : ℝ ↦ (y₀ + s • gradient H₀ q₀, q₀) := by ext s <;> simp [Function.comp_apply]
  have hH₀_eq : (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ H₀ w.2) =
      Dynamics.integrableHamiltonian H₀ :=
    funext fun w ↦ (Dynamics.integrableHamiltonian_apply H₀ w.1 w.2).symm
  rw [hH_comp, hcomp_curve, hH₀_eq, isHamiltonianODECurveOn_iff]
  exact fun s _ ↦ Dynamics.hasDerivAt_unperturbedOrbit H₀ y₀ q₀ s

/-- **Exact zero-loss solvability for integrable G-SympNet reductions**: if
`φ = GSympNet.eval net σ` with differentiable `σ` satisfies `H ∘ φ = fun w ↦ H₀ w.2` for a
differentiable `H`, `u = gradient H₀ q₀`, `(φ (y₀, q₀)).1 = x₀`, and
`(φ (y₀ + T • u, q₀)).1 = xT`, then `sympLoss H lam φ y₀ q₀ u T x₀ xT pts = 0`. -/
theorem sympLoss_gSympNet_eq_zero_of_integrable {n : ℕ}
    (net : GSympNet n) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hH : Differentiable ℝ H)
    {H₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hH_comp : H ∘ GSympNet.eval net σ = fun w ↦ H₀ w.2)
    {y₀ q₀ u x₀ xT : EuclideanSpace ℝ (Fin n)} (hu : u = gradient H₀ q₀) {T : ℝ}
    (hx₀ : (GSympNet.eval net σ (y₀, q₀)).1 = x₀)
    (hxT : (GSympNet.eval net σ (y₀ + T • u, q₀)).1 = xT)
    (lam : ℝ) {N : ℕ} (pts : Fin N → ℝ) :
    sympLoss H lam (GSympNet.eval net σ) y₀ q₀ u T x₀ xT pts = 0 := by
  have hode :=
    isHamiltonianODECurveOn_sympPhaseTraj_gSympNet_of_integrable (y₀ := y₀) net hσ hH_comp hu
  have hgrad := (isHamiltonianODECurveOn_iff_hasDerivAt_gradient (fun _ _ ↦ hH _)).mp hode
  have hφ_diff : Differentiable ℝ (GSympNet.eval net σ) :=
    (isCanonicalMap_iff.mp (GSympNet.isCanonicalMap_eval net hσ)).1
  have hres_deriv : sympResLossDeriv H (GSympNet.eval net σ) y₀ q₀ u pts = 0 := by
    rw [sympResLossDeriv_apply]
    have h1 : ∀ j : Fin N, deriv (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u) (pts j) =
        gradient (fun p ↦ H (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u (pts j), p))
          (sympCostateTraj (GSympNet.eval net σ) y₀ q₀ u (pts j)) :=
      fun j ↦ (hgrad (pts j) (mem_univ _)).1.deriv
    have h2 : ∀ j : Fin N, deriv (sympCostateTraj (GSympNet.eval net σ) y₀ q₀ u) (pts j) =
        -gradient (fun x ↦ H (x, sympCostateTraj (GSympNet.eval net σ) y₀ q₀ u (pts j)))
          (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u (pts j)) :=
      fun j ↦ (hgrad (pts j) (mem_univ _)).2.deriv
    simp [h1, h2]
  rw [sympLoss_apply, ← sympResLossDeriv_eq_sympResLoss H (fun _ ↦ hφ_diff _), hres_deriv,
    sympBdLoss_eq_zero_iff.mpr ⟨hx₀, hxT⟩, mul_zero, add_zero]

/-- **End-to-end SympOCnet optimal trajectory synthesis**: when `φ = GSympNet.eval net σ` with
`C^1` activation `σ` reduces `controlHamiltonian U ℓ` to `w ↦ H₀ w.2` with `u = gradient H₀ q₀`
and `x_star = sympStateTraj φ y₀ q₀ u` is admissible and attains `controlHamiltonian U ℓ` under
state concavity, `x_star` globally minimizes `trajCostIntegral ℓ T`. -/
theorem trajCostIntegral_sympStateTraj_gSympNet_le_of_integrable {n : ℕ}
    (net : GSympNet n) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {H₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_comp : controlHamiltonian U ℓ ∘ GSympNet.eval net σ = fun w ↦ H₀ w.2)
    {T : ℝ} (hT : 0 ≤ T) {y₀ q₀ u x₀ xT : EuclideanSpace ℝ (Fin n)} (hu : u = gradient H₀ q₀)
    (hx_star : IsAdmissibleTrajectory U T x₀ xT (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u))
    (hH_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ (controlHamiltonian U ℓ)
      (sympPhaseTraj (GSympNet.eval net σ) y₀ q₀ u s))
    (hH_conc : ∀ s ∈ Ioo 0 T, ConcaveOn ℝ Set.univ (fun y ↦
      controlHamiltonian U ℓ (y, sympCostateTraj (GSympNet.eval net σ) y₀ q₀ u s)))
    (hattain : ∀ s ∈ Ioo 0 T, controlHamiltonian U ℓ
        (sympPhaseTraj (GSympNet.eval net σ) y₀ q₀ u s) =
      ⟪deriv (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u) s,
        sympCostateTraj (GSympNet.eval net σ) y₀ q₀ u s⟫_ℝ -
      ℓ (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u s)
        (deriv (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u) s))
    (hbdd : ∀ s ∈ Ioo 0 T, ∀ y : EuclideanSpace ℝ (Fin n), BddAbove ((fun v ↦
      ⟪v, sympCostateTraj (GSympNet.eval net σ) y₀ q₀ u s⟫_ℝ - ℓ y v) '' U))
    (hx_star_cost : IntervalIntegrable (fun s ↦
      ℓ (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u s)
        (deriv (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u) s)) volume 0 T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsAdmissibleTrajectory U T x₀ xT x)
    (hx_cost : IntervalIntegrable (fun s ↦ ℓ (x s) (deriv x s)) volume 0 T) :
    trajCostIntegral ℓ T (sympStateTraj (GSympNet.eval net σ) y₀ q₀ u) ≤
      trajCostIntegral ℓ T x := by
  let φ := GSympNet.eval net σ
  have hφ_c1 : ContDiff ℝ 1 φ := GSympNet.contDiff_eval net hσ
  have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable one_ne_zero
  have haff_cont : Continuous (sympAffineCurve y₀ q₀ u) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hp_cont : Continuous (sympCostateTraj φ y₀ q₀ u) :=
    continuous_snd.comp (hφ_c1.continuous.comp haff_cont)
  have hp_deriv_eq : deriv (sympCostateTraj φ y₀ q₀ u) =
      fun s ↦ (fderiv ℝ φ (sympAffineCurve y₀ q₀ u s) (u, 0)).2 :=
    deriv_eq fun s ↦ (hasDerivAt_sympPhaseTraj (hφ_diff _)).snd
  have hp_deriv_cont : Continuous (deriv (sympCostateTraj φ y₀ q₀ u)) := by
    rw [hp_deriv_eq]
    exact continuous_snd.comp (((ContinuousLinearMap.apply ℝ _ (u, 0)).continuous).comp
      ((hφ_c1.continuous_fderiv one_ne_zero).comp haff_cont))
  have hode := isHamiltonianODECurveOn_sympPhaseTraj_gSympNet_of_integrable
    (y₀ := y₀) net (hσ.differentiable one_ne_zero) hH_comp hu
  exact trajCostIntegral_le_of_isHamiltonianODECurveOn hT hx_star hp_cont.continuousOn
    (hp_deriv_cont.intervalIntegrable 0 T) (hode.mono (subset_univ _)) hH_diff hH_conc hattain
    hbdd hx_star_cost hx hx_cost

/-- **Minimum-energy unconstrained benchmark**: for `0 < T` and `x₀, xT ∈ ℝ^n` under
$\ell(x, v) = \frac{1}{2}\|v\|^2$ on `U = Set.univ`, the constant-velocity `GSympNet` trajectory
with `u = T⁻¹ • (xT - x₀)` achieves `sympLoss = 0`, cost $\frac{1}{2T}\|x_T - x_0\|^2$, and
global optimality over all admissible trajectories with integrable kinetic cost. -/
theorem quadratic_kinetic_sympLoss_zero_and_optimal {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (lam : ℝ) {N : ℕ} (pts : Fin N → ℝ) :
    let ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun _ v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
    let u := T⁻¹ • (xT - x₀)
    let x_star := sympStateTraj (GSympNet.eval ([] : GSympNet n) σ) x₀ u u
    IsAdmissibleTrajectory Set.univ T x₀ xT x_star ∧
      sympLoss (controlHamiltonian Set.univ ℓ) lam (GSympNet.eval ([] : GSympNet n) σ)
        x₀ u u T x₀ xT pts = 0 ∧
      trajCostIntegral ℓ T x_star = (1 / (2 * T)) * ‖xT - x₀‖ ^ 2 ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsAdmissibleTrajectory Set.univ T x₀ xT x →
        IntervalIntegrable (fun s ↦ ℓ (x s) (deriv x s)) volume 0 T →
        trajCostIntegral ℓ T x_star ≤ trajCostIntegral ℓ T x := by
  intro ℓ u x_star
  let H₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖q‖ ^ 2
  have hH_eq : controlHamiltonian Set.univ ℓ = fun z ↦ H₀ z.2 := by
    ext ⟨y, p⟩; exact controlHamiltonian_univ_half_norm_sq y p
  have hH₀_grad : ∀ q : EuclideanSpace ℝ (Fin n), HasGradientAt H₀ q q := fun q ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasStrictFDerivAt_norm_sq q).hasFDerivAt.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
    ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, Pi.ofNat_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
    ring
  have hu : u = gradient H₀ u := (hH₀_grad u).gradient.symm
  have hx_eq : x_star = fun s : ℝ ↦ x₀ + s • u := by ext s; simp [x_star]
  have hx_deriv : ∀ s : ℝ, HasDerivAt x_star u s := fun s ↦ by
    rw [hx_eq]; have hd := ((hasDerivAt_id' s).smul_const u).const_add x₀; rwa [one_smul] at hd
  have hderiv_eq : deriv x_star = fun _ ↦ u := funext fun s ↦ (hx_deriv s).deriv
  have hxT_end : x₀ + T • u = xT := by
    simp only [u, smul_smul, mul_inv_cancel₀ hT.ne', one_smul, add_sub_cancel]
  have hx_adm : IsAdmissibleTrajectory Set.univ T x₀ xT x_star :=
    ⟨by simp [hx_eq], by simp [hx_eq, hxT_end],
      hx_eq ▸ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn,
      hderiv_eq ▸ intervalIntegrable_const, fun s _ ↦ ⟨(hx_deriv s).differentiableAt, mem_univ _⟩⟩
  have hH₀_diff : Differentiable ℝ H₀ := fun q ↦ (hH₀_grad q).differentiableAt
  have hH_diff : Differentiable ℝ (controlHamiltonian Set.univ ℓ) :=
    hH_eq ▸ hH₀_diff.comp differentiable_snd
  have hcomp : controlHamiltonian Set.univ ℓ ∘ GSympNet.eval ([] : GSympNet n) σ =
      fun w ↦ H₀ w.2 := by ext w; simp [hH_eq]
  have hloss : sympLoss (controlHamiltonian Set.univ ℓ) lam (GSympNet.eval ([] : GSympNet n) σ)
      x₀ u u T x₀ xT pts = 0 :=
    sympLoss_gSympNet_eq_zero_of_integrable [] (hσ.differentiable one_ne_zero) hH_diff hcomp hu
      (by simp) (by simp [hxT_end]) lam pts
  have hcost_val : trajCostIntegral ℓ T x_star = (1 / (2 * T)) * ‖xT - x₀‖ ^ 2 := by
    rw [trajCostIntegral_apply]
    simp only [hderiv_eq, ℓ, intervalIntegral.integral_const, sub_zero, smul_eq_mul, u,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hT, mul_pow, inv_pow]
    field_simp [hT.ne']
  refine ⟨hx_adm, hloss, hcost_val, fun x hx hx_cost ↦ ?_⟩
  refine trajCostIntegral_sympStateTraj_gSympNet_le_of_integrable [] hσ hcomp hT.le hu hx_adm
    (fun s _ ↦ hH_diff _) (fun s _ ↦ ?_) (fun s _ ↦ ?_) (fun s _ _ ↦ ?_) ?_ hx hx_cost
  · simp only [hH_eq]; exact concaveOn_const _ convex_univ
  · change controlHamiltonian Set.univ ℓ _ = ⟪deriv x_star s, _⟫_ℝ - ℓ (x_star s) (deriv x_star s)
    rw [hderiv_eq]
    simp only [hH_eq, GSympNet.eval_nil, id_eq, sympPhaseTraj_apply, sympCostateTraj_apply,
      ℓ, H₀, real_inner_self_eq_norm_sq]
    ring
  · refine ⟨(1 / 2 : ℝ) * ‖u‖ ^ 2, ?_⟩
    rintro _ ⟨v, -, rfl⟩
    simp only [GSympNet.eval_nil, id_eq, sympCostateTraj_apply, ℓ]
    have hsq : 0 ≤ ‖v - u‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq; linarith
  · change IntervalIntegrable (fun s ↦ ℓ (x_star s) (deriv x_star s)) volume 0 T
    rw [hderiv_eq]; exact intervalIntegrable_const

end IntegrableGSympNetLoss

end Papers.arxiv_2201_05475
