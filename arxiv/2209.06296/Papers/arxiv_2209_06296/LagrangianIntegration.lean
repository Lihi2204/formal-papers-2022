module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06296.LegendreTransform
public import Papers.arxiv_2209_06296.HamiltonianIntegration
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lagrangian Integration, Euler–Lagrange Reduction, and Non-Conservation of $(E_0, J_0)$

Formalizes the velocity-Hessian matrix $W^{ik}$, full second-order Euler–Lagrange equations and
their reduction on the constant-$(C_1, C_2)$ surface, closed-form Lagrangian trajectories
`(lagrangianSolQ, lagrangianSolV)`, full nonlinear Euler–Lagrange and stationary-action theorems via
`TauCeti`, and explicit non-conservation of `energy0` and `angMom0` (`arXiv:2209.06296v2`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06296.lagrangianHessianW`, `lagrangianHessianWVec`,
  `lagrangianHessianWCLM`, `hasFDerivAt_lagrangianMomentum_v`,
  `eulerLagrange_lagrangianPair_iff_eq897`, `eulerLagrange_lagrangianPair_iff_eq901`,
  `eulerLagrange_lagrangianPair_iff`, `eulerLagrange_lagrangianPair_of_const`: velocity Hessian
  $W^{ik}$ and Appendix A second-order Euler–Lagrange reductions.
* `Papers.arxiv_2209_06296.lagrangianSolQ`, `lagrangianSolV`,
  `lagrangianSolQ_eq_hamiltonianSolQ`, `lagrangianSolV_eq_hamiltonianVelocity`,
  `lagrangianMomentum_lagrangianSol`, `quadMomentum_lagrangianSol`,
  `eulerLagrange_lagrangianSolQ`, `isActionStationary_lagrangianSolQ`: exact closed-form
  Lagrangian solutions, momentum consistency, invariant conservation, reduced ODE, full
  Euler–Lagrange theorem, and Hamilton's stationary-action principle.
* `Papers.arxiv_2209_06296.not_const_energy0_angMom0_of_pos`,
  `exists_not_const_energy0_angMom0`: explicit proof that `energy0` and `angMom0` are not
  conserved along nonlinear Euler–Lagrange solutions for $\gamma \neq 0$.

## Source correspondence

* Section 4 (`2209.06296v2.tex:506`, non-conservation of $\sigma = E_0$ and $\rho = J_0$).
* Section 5 (`2209.06296v2.tex:508-530`): reduced ODE, closed-form solution, and consistency with
  Hamiltonian solutions.
* Appendix A (`2209.06296v2.tex:895-920`): full nonlinear
  second-order Euler–Lagrange equations and $W^{ik}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_06296

open scoped ContDiff Interval Matrix RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Cotangent2" =>
  EuclideanSpace ℝ (Fin 2) × StrongDual ℝ (EuclideanSpace ℝ (Fin 2))

/-! ### Appendix A: Velocity Hessian $W^{ik}$ and second-order Euler–Lagrange equations -/

/-- Second-order velocity Hessian $W^{ik} = C_1 \delta^{ik} + \partial_{v^k} C_1 \, v^i +
\partial_{v^k} C_2 \, (J_2 q)^i$ (`2209.06296v2.tex:905`). -/
noncomputable def lagrangianHessianW (γ : ℝ) (q v : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i k ↦ (if i = k then coeffC1 γ q v else 0) + gradVCoeffC1 γ q v k * v i +
    gradVCoeffC2 γ q v k * rot90 q i

theorem lagrangianHessianW_def :
    lagrangianHessianW = fun γ q v i k ↦
      (if i = k then coeffC1 γ q v else 0) + gradVCoeffC1 γ q v k * v i +
        gradVCoeffC2 γ q v k * rot90 q i := (rfl)

@[simp] theorem lagrangianHessianW_apply (γ : ℝ) (q v : Vec2) (i k : Fin 2) :
    lagrangianHessianW γ q v i k =
      (if i = k then coeffC1 γ q v else 0) + gradVCoeffC1 γ q v k * v i +
        gradVCoeffC2 γ q v k * rot90 q i := (rfl)

/-- Vector action $W(q, v) a = C_1 a + \langle \nabla_v C_1, a \rangle v +
\langle \nabla_v C_2, a \rangle J_2 q$. -/
noncomputable def lagrangianHessianWVec (γ : ℝ) (q v a : Vec2) : Vec2 :=
  coeffC1 γ q v • a + ⟪gradVCoeffC1 γ q v, a⟫ • v + ⟪gradVCoeffC2 γ q v, a⟫ • rot90 q

theorem lagrangianHessianWVec_def :
    lagrangianHessianWVec = fun γ q v a ↦
      coeffC1 γ q v • a + ⟪gradVCoeffC1 γ q v, a⟫ • v + ⟪gradVCoeffC2 γ q v, a⟫ • rot90 q := (rfl)

@[simp] theorem lagrangianHessianWVec_apply (γ : ℝ) (q v a : Vec2) :
    lagrangianHessianWVec γ q v a =
      coeffC1 γ q v • a + ⟪gradVCoeffC1 γ q v, a⟫ • v + ⟪gradVCoeffC2 γ q v, a⟫ • rot90 q := (rfl)

/-- Matrix-vector equivalence `(lagrangianHessianW γ q v *ᵥ a) i = lagrangianHessianWVec γ q v a i`.
-/
theorem lagrangianHessianW_mulVec (γ : ℝ) (q v a : Vec2) (i : Fin 2) :
    (lagrangianHessianW γ q v *ᵥ fun k ↦ a k) i = lagrangianHessianWVec γ q v a i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lagrangianHessianW_apply,
    lagrangianHessianWVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_two]
  fin_cases i <;> simp <;> ring

/-- Continuous linear map realizing `lagrangianHessianWVec γ q v` on `Vec2`. -/
noncomputable def lagrangianHessianWCLM (γ : ℝ) (q v : Vec2) : Vec2 →L[ℝ] Vec2 :=
  coeffC1 γ q v • ContinuousLinearMap.id ℝ Vec2 +
    (InnerProductSpace.toDual ℝ Vec2 (gradVCoeffC1 γ q v)).smulRight v +
    (InnerProductSpace.toDual ℝ Vec2 (gradVCoeffC2 γ q v)).smulRight (rot90 q)

@[simp] theorem lagrangianHessianWCLM_apply (γ : ℝ) (q v a : Vec2) :
    lagrangianHessianWCLM γ q v a = lagrangianHessianWVec γ q v a := by
  simp only [lagrangianHessianWCLM, add_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    lagrangianHessianWVec_apply]

/-- Joint Fréchet derivative of `lagrangianMomentum γ` at `(q, v)` on $E_0^2 - J_0^2 > 0$. -/
theorem phaseGrad_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ lagrangianMomentum γ x.1 x.2)
      ((phaseGradCLM (gradQCoeffC1 γ q v) (gradVCoeffC1 γ q v)).smulRight v +
        coeffC1 γ q v • ContinuousLinearMap.snd ℝ Vec2 Vec2 +
        (phaseGradCLM (gradQCoeffC2 γ q v) (gradVCoeffC2 γ q v)).smulRight (rot90 q) +
        coeffC2 γ q v • rot90.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Vec2 Vec2))
      (q, v) := by
  have h1 := (phaseGrad_coeffC1 γ hpos).smul hasFDerivAt_snd
  have h2 := (phaseGrad_coeffC2 γ hpos).smul
    (rot90.toContinuousLinearMap.hasFDerivAt.comp (q, v) hasFDerivAt_fst)
  refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ by simp; abel)
  simp [lagrangianMomentum_apply]

/-- Velocity derivative of `lagrangianMomentum γ q` equals `lagrangianHessianWCLM γ q v`. -/
theorem hasFDerivAt_lagrangianMomentum_v (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun u ↦ lagrangianMomentum γ q u) (lagrangianHessianWCLM γ q v) v := by
  refine ((phaseGrad_lagrangianMomentum γ hpos).comp v (hasFDerivAt_prodMk_right q v)).congr_fderiv
    (ContinuousLinearMap.ext fun a ↦ ?_)
  simp; abel

/-- Time derivative of `lagrangianMomentum γ (q s) (v s)` along a curve with `q' = v`, `v' = a`. -/
theorem hasDerivAt_lagrangianMomentum_of_hasDerivAt {γ t : ℝ} {q v : ℝ → Vec2} {a : Vec2}
    (hpos : 0 < energy0 (q t) (v t) ^ 2 - angMom0 (q t) (v t) ^ 2)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ lagrangianMomentum γ (q s) (v s))
      ((⟪gradQCoeffC1 γ (q t) (v t), v t⟫ + ⟪gradVCoeffC1 γ (q t) (v t), a⟫) • v t +
        (⟪gradQCoeffC2 γ (q t) (v t), v t⟫ + ⟪gradVCoeffC2 γ (q t) (v t), a⟫) • rot90 (q t) +
        coeffC1 γ (q t) (v t) • a + coeffC2 γ (q t) (v t) • rot90 (v t)) t := by
  refine ((phaseGrad_lagrangianMomentum γ hpos).comp_hasDerivAt t (hq.prodMk hv)).congr_deriv ?_
  ext i; simp [inner_add_left, inner_smul_left]; ring

/-- Time derivative of `fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s)` in Riesz dual form
along a curve `(q, v)` with `q' = v` and `v' = a`. -/
theorem hasDerivAt_momentumDual_of_hasDerivAt {γ t : ℝ} {q v : ℝ → Vec2} {a : Vec2}
    (hpos : 0 < energy0 (q t) (v t) ^ 2 - angMom0 (q t) (v t) ^ 2)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (heq : ∀ᶠ s in 𝓝 t, 0 < energy0 (q s) (v s) ^ 2 - angMom0 (q s) (v s) ^ 2) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
      (InnerProductSpace.toDual ℝ Vec2
        (lagrangianHessianWVec γ (q t) (v t) a +
          ⟪gradQCoeffC1 γ (q t) (v t), v t⟫ • v t +
          ⟪gradQCoeffC2 γ (q t) (v t), v t⟫ • rot90 (q t) +
          coeffC2 γ (q t) (v t) • rot90 (v t))) t := by
  have hdual : HasDerivAt (fun s ↦ InnerProductSpace.toDual ℝ Vec2
      (lagrangianMomentum γ (q s) (v s))) (InnerProductSpace.toDual ℝ Vec2 _) t :=
    (InnerProductSpace.toDual ℝ Vec2).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_lagrangianMomentum_of_hasDerivAt (γ := γ) hpos hq hv)
  refine (hdual.congr_of_eventuallyEq (heq.mono fun s hs ↦
    (hasFDerivAt_lagrangianPair_v γ hs).fderiv)).congr_deriv ?_
  congr 1; ext i; simp [add_smul]; ring

/-- Expanded Euler–Lagrange equation in `(C₁, C₂)` form (`2209.06296v2.tex:897, 910`). -/
theorem eulerLagrange_lagrangianPair_iff_eq897 {γ t : ℝ} {q v : ℝ → Vec2} {a : Vec2}
    (hpos : 0 < energy0 (q t) (v t) ^ 2 - angMom0 (q t) (v t) ^ 2)
    (hc1 : coeffC1 γ (q t) (v t) ≠ 0) (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (heq : ∀ᶠ s in 𝓝 t, 0 < energy0 (q s) (v s) ^ 2 - angMom0 (q s) (v s) ^ 2) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ lagrangianPair γ (y, v t)) (q t)) t ↔
      (⟪gradQCoeffC1 γ (q t) (v t), v t⟫ + ⟪gradVCoeffC1 γ (q t) (v t), a⟫) • v t +
          (⟪gradQCoeffC2 γ (q t) (v t), v t⟫ + ⟪gradVCoeffC2 γ (q t) (v t), a⟫) • rot90 (q t) +
          coeffC1 γ (q t) (v t) • a + coeffC2 γ (q t) (v t) • rot90 (v t) =
        energy0 (q t) (v t) • gradQCoeffC1 γ (q t) (v t) +
          angMom0 (q t) (v t) • gradQCoeffC2 γ (q t) (v t) +
          ((coeffC2 γ (q t) (v t) ^ 2 - 1) / coeffC1 γ (q t) (v t)) • q t -
          coeffC2 γ (q t) (v t) • rot90 (v t) := by
  have hd' : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s)) _ t :=
    ((InnerProductSpace.toDual ℝ Vec2).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_lagrangianMomentum_of_hasDerivAt (γ := γ) hpos hq hv)).congr_of_eventuallyEq
      (heq.mono fun s hs ↦ (hasFDerivAt_lagrangianPair_v γ hs).fderiv)
  rw [(hasFDerivAt_lagrangianPair_q_force γ hpos hc1).fderiv,
    energy0_smul_gradQCoeffC1_add_angMom0_smul_gradQCoeffC2, zero_add, ← lagrangianForce_apply]
  exact ⟨fun hEL ↦ (InnerProductSpace.toDual ℝ Vec2).injective (hd'.unique hEL),
    fun hEq ↦ hd'.congr_deriv (congrArg (InnerProductSpace.toDual ℝ Vec2) hEq)⟩

/-- Second-order Hessian form of the Euler–Lagrange equation (`2209.06296v2.tex:901, 914`):
$W(q, v) a = -\langle \nabla_q C_1, v \rangle v - \langle \nabla_q C_2, v \rangle J_2 q +
\frac{C_2^2 - 1}{C_1} q - 2 C_2 J_2 v$. -/
theorem eulerLagrange_lagrangianPair_iff {γ t : ℝ} {q v : ℝ → Vec2} {a : Vec2}
    (hpos : 0 < energy0 (q t) (v t) ^ 2 - angMom0 (q t) (v t) ^ 2)
    (hc1 : coeffC1 γ (q t) (v t) ≠ 0) (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (heq : ∀ᶠ s in 𝓝 t, 0 < energy0 (q s) (v s) ^ 2 - angMom0 (q s) (v s) ^ 2) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ lagrangianPair γ (y, v t)) (q t)) t ↔
      lagrangianHessianWVec γ (q t) (v t) a =
        -⟪gradQCoeffC1 γ (q t) (v t), v t⟫ • v t -
          ⟪gradQCoeffC2 γ (q t) (v t), v t⟫ • rot90 (q t) +
          ((coeffC2 γ (q t) (v t) ^ 2 - 1) / coeffC1 γ (q t) (v t)) • q t -
          (2 * coeffC2 γ (q t) (v t)) • rot90 (v t) := by
  rw [eulerLagrange_lagrangianPair_iff_eq897 hpos hc1 hq hv heq,
    energy0_smul_gradQCoeffC1_add_angMom0_smul_gradQCoeffC2, zero_add]
  constructor <;> intro h <;> ext i <;>
    have hi := congr_fun (congrArg (fun z : Vec2 ↦ (z : Fin 2 → ℝ)) h) i <;>
    simp [add_smul] at hi ⊢ <;> linarith

/-- Intermediate second-order Hessian form (`2209.06296v2.tex:901`) retaining the
$\sigma \nabla_q C_1 + \rho \nabla_q C_2$ term prior to the `2209.06296v2.tex:910` cancellation. -/
theorem eulerLagrange_lagrangianPair_iff_eq901 {γ t : ℝ} {q v : ℝ → Vec2} {a : Vec2}
    (hpos : 0 < energy0 (q t) (v t) ^ 2 - angMom0 (q t) (v t) ^ 2)
    (hc1 : coeffC1 γ (q t) (v t) ≠ 0) (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (heq : ∀ᶠ s in 𝓝 t, 0 < energy0 (q s) (v s) ^ 2 - angMom0 (q s) (v s) ^ 2) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ lagrangianPair γ (y, v t)) (q t)) t ↔
      lagrangianHessianWVec γ (q t) (v t) a =
        -⟪gradQCoeffC1 γ (q t) (v t), v t⟫ • v t -
          ⟪gradQCoeffC2 γ (q t) (v t), v t⟫ • rot90 (q t) +
          energy0 (q t) (v t) • gradQCoeffC1 γ (q t) (v t) +
          angMom0 (q t) (v t) • gradQCoeffC2 γ (q t) (v t) +
          ((coeffC2 γ (q t) (v t) ^ 2 - 1) / coeffC1 γ (q t) (v t)) • q t -
          (2 * coeffC2 γ (q t) (v t)) • rot90 (v t) := by
  rw [eulerLagrange_lagrangianPair_iff_eq897 hpos hc1 hq hv heq]
  constructor <;> intro h <;> ext i <;>
    have hi := congr_fun (congrArg (fun z : Vec2 ↦ (z : Fin 2 → ℝ)) h) i <;>
    simp [add_smul] at hi ⊢ <;> linarith

/-- Reduction on the constant-$(C_1, C_2)$ surface (`2209.06296v2.tex:514, 918`): if along a curve
with `q' = v` and `v' = a`, `C_1` and `C_2` are locally constant near `t` (with `C_1 ≠ 0`), then
Euler–Lagrange reduces to $\ddot{q} = \frac{C_2^2 - 1}{C_1^2} q - 2\frac{C_2}{C_1} J_2 \dot{q}$. -/
theorem eulerLagrange_lagrangianPair_of_const {γ t : ℝ} {q v : ℝ → Vec2} {a : Vec2}
    (hpos : 0 < energy0 (q t) (v t) ^ 2 - angMom0 (q t) (v t) ^ 2)
    (hc1 : coeffC1 γ (q t) (v t) ≠ 0) (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (hc1_const : ∀ᶠ s in 𝓝 t, coeffC1 γ (q s) (v s) = coeffC1 γ (q t) (v t))
    (hc2_const : ∀ᶠ s in 𝓝 t, coeffC2 γ (q s) (v s) = coeffC2 γ (q t) (v t))
    (heq : ∀ᶠ s in 𝓝 t, 0 < energy0 (q s) (v s) ^ 2 - angMom0 (q s) (v s) ^ 2) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ lagrangianPair γ (y, v t)) (q t)) t ↔
      a = ((coeffC2 γ (q t) (v t) ^ 2 - 1) / coeffC1 γ (q t) (v t) ^ 2) • q t -
        (2 * coeffC2 γ (q t) (v t) / coeffC1 γ (q t) (v t)) • rot90 (v t) := by
  have hp : (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s)) =ᶠ[𝓝 t]
      fun s ↦ InnerProductSpace.toDual ℝ Vec2
        (coeffC1 γ (q t) (v t) • v s + coeffC2 γ (q t) (v t) • rot90 (q s)) := by
    filter_upwards [heq, hc1_const, hc2_const] with s hs h1 h2
    rw [(hasFDerivAt_lagrangianPair_v γ hs).fderiv, lagrangianMomentum_apply, h1, h2]
  have hrot : HasDerivAt (fun s ↦ rot90 (q s)) (rot90 (v t)) t :=
    rot90.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hq
  have hlin : HasDerivAt
      (fun s ↦ coeffC1 γ (q t) (v t) • v s + coeffC2 γ (q t) (v t) • rot90 (q s))
      (coeffC1 γ (q t) (v t) • a + coeffC2 γ (q t) (v t) • rot90 (v t)) t :=
    (hv.const_smul (coeffC1 γ (q t) (v t))).add (hrot.const_smul (coeffC2 γ (q t) (v t)))
  have hd' : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
      (InnerProductSpace.toDual ℝ Vec2
        (coeffC1 γ (q t) (v t) • a + coeffC2 γ (q t) (v t) • rot90 (v t))) t :=
    ((InnerProductSpace.toDual ℝ Vec2).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hlin).congr_of_eventuallyEq hp
  rw [(hasFDerivAt_lagrangianPair_q_force γ hpos hc1).fderiv]
  constructor
  · intro hEL
    have hid := (InnerProductSpace.toDual ℝ Vec2).injective (hd'.unique hEL)
    ext i
    have hi := congr_fun (congrArg (fun z : Vec2 ↦ (z : Fin 2 → ℝ)) hid) i
    simp only [lagrangianForce_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at hi ⊢
    field_simp [hc1] at hi ⊢; linarith
  · intro ha
    refine hd'.congr_deriv (congrArg (InnerProductSpace.toDual ℝ Vec2) ?_)
    rw [ha, lagrangianForce_apply]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hc1]; ring

/-! ### Section 5: Closed-form Lagrangian integration and Euler–Lagrange verification -/

/-- Closed-form Lagrangian position trajectory $q(t)$ (`2209.06296v2.tex:522`). -/
noncomputable def lagrangianSolQ (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) : Vec2 :=
  let C₁ := coeffC1 γ q₀ v₀
  let C₂ := coeffC2 γ q₀ v₀
  let p₀ := C₁ • v₀ + C₂ • rot90 q₀
  Real.cos (t / C₁) • (Real.cos (C₂ / C₁ * t) • q₀ - Real.sin (C₂ / C₁ * t) • rot90 q₀) +
    Real.sin (t / C₁) • (Real.cos (C₂ / C₁ * t) • p₀ - Real.sin (C₂ / C₁ * t) • rot90 p₀)

theorem lagrangianSolQ_def :
    lagrangianSolQ = fun γ q₀ v₀ t ↦
      let C₁ := coeffC1 γ q₀ v₀
      let C₂ := coeffC2 γ q₀ v₀
      let p₀ := C₁ • v₀ + C₂ • rot90 q₀
      Real.cos (t / C₁) • (Real.cos (C₂ / C₁ * t) • q₀ - Real.sin (C₂ / C₁ * t) • rot90 q₀) +
        Real.sin (t / C₁) •
          (Real.cos (C₂ / C₁ * t) • p₀ - Real.sin (C₂ / C₁ * t) • rot90 p₀) := (rfl)

@[simp] theorem lagrangianSolQ_apply (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    lagrangianSolQ γ q₀ v₀ t =
      Real.cos (t / coeffC1 γ q₀ v₀) •
          (Real.cos (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • q₀ -
            Real.sin (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • rot90 q₀) +
        Real.sin (t / coeffC1 γ q₀ v₀) •
          (Real.cos (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) • lagrangianMomentum γ q₀ v₀ -
            Real.sin (coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t) •
              rot90 (lagrangianMomentum γ q₀ v₀)) := by
  rw [lagrangianSolQ, lagrangianMomentum_apply]

theorem lagrangianSolQ_zero (γ : ℝ) (q₀ v₀ : Vec2) :
    lagrangianSolQ γ q₀ v₀ 0 = q₀ := by simp

/-- Closed-form Lagrangian velocity trajectory $v(t) = \dot{q}(t)$. -/
noncomputable def lagrangianSolV (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) : Vec2 :=
  let C₁ := coeffC1 γ q₀ v₀
  let C₂ := coeffC2 γ q₀ v₀
  let p₀ := C₁ • v₀ + C₂ • rot90 q₀
  let pₜ :=
    Real.cos (t / C₁) • (Real.cos (C₂ / C₁ * t) • p₀ - Real.sin (C₂ / C₁ * t) • rot90 p₀) -
      Real.sin (t / C₁) • (Real.cos (C₂ / C₁ * t) • q₀ - Real.sin (C₂ / C₁ * t) • rot90 q₀)
  C₁⁻¹ • pₜ - (C₂ / C₁) • rot90 (lagrangianSolQ γ q₀ v₀ t)

theorem lagrangianSolV_def :
    lagrangianSolV = fun γ q₀ v₀ t ↦
      let C₁ := coeffC1 γ q₀ v₀
      let C₂ := coeffC2 γ q₀ v₀
      let p₀ := C₁ • v₀ + C₂ • rot90 q₀
      let pₜ :=
        Real.cos (t / C₁) • (Real.cos (C₂ / C₁ * t) • p₀ - Real.sin (C₂ / C₁ * t) • rot90 p₀) -
          Real.sin (t / C₁) • (Real.cos (C₂ / C₁ * t) • q₀ - Real.sin (C₂ / C₁ * t) • rot90 q₀)
      C₁⁻¹ • pₜ - (C₂ / C₁) • rot90 (lagrangianSolQ γ q₀ v₀ t) := (rfl)

theorem lagrangianSolV_zero (γ : ℝ) {q₀ v₀ : Vec2} (hc1 : coeffC1 γ q₀ v₀ ≠ 0) :
    lagrangianSolV γ q₀ v₀ 0 = v₀ := by
  simp only [lagrangianSolV_def, zero_div, mul_zero, Real.cos_zero, Real.sin_zero, one_smul,
    zero_smul, sub_zero, lagrangianSolQ_zero]
  rw [smul_add, smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_smul, inv_mul_eq_div,
    add_sub_cancel_right]

private lemma hasDerivAt_planarRot (w : ℝ) (u : Vec2) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (w * s) • u - Real.sin (w * s) • rot90 u)
      (-(w • rot90 (Real.cos (w * t) • u - Real.sin (w * t) • rot90 u))) t := by
  refine ((((Real.hasDerivAt_cos (w * t)).comp t ((hasDerivAt_id t).const_mul w)).smul_const
    u).sub (((Real.hasDerivAt_sin (w * t)).comp t
    ((hasDerivAt_id t).const_mul w)).smul_const (rot90 u))).congr_deriv ?_
  simp only [map_sub, map_smul, rot90_rot90]; module

/-- Time derivative of `lagrangianSolQ` equals `lagrangianSolV` everywhere. -/
theorem hasDerivAt_lagrangianSolQ (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    HasDerivAt (lagrangianSolQ γ q₀ v₀) (lagrangianSolV γ q₀ v₀ t) t := by
  by_cases hC₁ : coeffC1 γ q₀ v₀ = 0
  · simp only [lagrangianSolQ_def, lagrangianSolV_def, hC₁, div_zero, zero_mul, Real.cos_zero,
      Real.sin_zero, one_smul, zero_smul, sub_zero, add_zero, inv_zero, sub_self]
    exact hasDerivAt_const t q₀
  · set C₁ := coeffC1 γ q₀ v₀; set C₂ := coeffC2 γ q₀ v₀; set p₀ := lagrangianMomentum γ q₀ v₀
    have heqQ : lagrangianSolQ γ q₀ v₀ = fun s ↦
        Real.cos (s / C₁) • (Real.cos (C₂ / C₁ * s) • q₀ - Real.sin (C₂ / C₁ * s) • rot90 q₀) +
        Real.sin (s / C₁) • (Real.cos (C₂ / C₁ * s) • p₀ - Real.sin (C₂ / C₁ * s) • rot90 p₀) :=
      funext fun s ↦ by simp only [lagrangianSolQ_apply, C₁, C₂, p₀]
    have h1 := ((Real.hasDerivAt_cos (t / C₁)).comp t ((hasDerivAt_id t).div_const C₁)).smul
      (hasDerivAt_planarRot (C₂ / C₁) q₀ t)
    have h2 := ((Real.hasDerivAt_sin (t / C₁)).comp t ((hasDerivAt_id t).div_const C₁)).smul
      (hasDerivAt_planarRot (C₂ / C₁) p₀ t)
    rw [heqQ]
    refine (h1.add h2).congr_deriv ?_
    simp only [lagrangianSolV_def, lagrangianSolQ_apply, C₁, C₂, p₀, lagrangianMomentum_apply,
      Function.comp_apply, id_eq, one_div, map_add, map_sub, map_smul, smul_add, smul_sub,
      smul_neg]
    module

/-- Consistency of `lagrangianSolQ` with `hamiltonianSolQ` (`2209.06296v2.tex:527`). -/
theorem lagrangianSolQ_eq_hamiltonianSolQ (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    lagrangianSolQ γ q₀ v₀ t = hamiltonianSolQ γ q₀ (lagrangianMomentum γ q₀ v₀) t := by
  rw [lagrangianSolQ_apply, hamiltonianSolQ_apply, freqA_lagrangianMomentum γ hpos hc1,
    freqB_lagrangianMomentum γ hpos hc1]
  simp only [inv_mul_eq_div, div_eq_mul_inv, neg_mul, Real.cos_neg, Real.sin_neg, neg_smul,
    sub_eq_add_neg]
  rw [mul_comm t (coeffC1 γ q₀ v₀)⁻¹, add_comm]

/-- Velocity `lagrangianSolV` equals `hamiltonianVelocity` along the Hamiltonian trajectory. -/
theorem lagrangianSolV_eq_hamiltonianVelocity (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    let p₀ := lagrangianMomentum γ q₀ v₀
    lagrangianSolV γ q₀ v₀ t =
      hamiltonianVelocity γ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) := by
  intro p₀
  rw [hamiltonianVelocity_apply, freqA_hamiltonianSol, freqB_hamiltonianSol,
    hamiltonianSolP_apply, freqA_lagrangianMomentum γ hpos hc1,
    freqB_lagrangianMomentum γ hpos hc1, ← lagrangianSolQ_eq_hamiltonianSolQ γ hpos hc1,
    lagrangianSolV_def]
  simp only [inv_mul_eq_div, neg_div, neg_mul, Real.cos_neg, Real.sin_neg, neg_smul,
    ← lagrangianMomentum_apply, sub_eq_add_neg]
  abel

private lemma hsol_hyp {γ : ℝ} {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    let p₀ := lagrangianMomentum γ q₀ v₀
    0 < dualityCharge (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) ^ 2 -
        rotCharge (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) ^ 2 ∧
      0 < freqA γ (hamiltonianSolQ γ q₀ p₀ t) (hamiltonianSolP γ q₀ p₀ t) :=
  ⟨by rw [dualityCharge_hamiltonianSol, rotCharge_hamiltonianSol]
      exact dualityCharge_sq_sub_rotCharge_sq_lagrangianMomentum_pos γ hpos hc1,
    by rw [freqA_hamiltonianSol]; exact freqA_lagrangianMomentum_pos γ hpos hc1⟩

/-- Canonical momentum consistency along trajectories (`2209.06296v2.tex:527`):
`lagrangianMomentum γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) =
hamiltonianSolP γ q₀ (lagrangianMomentum γ q₀ v₀) t`. -/
theorem lagrangianMomentum_lagrangianSol (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    lagrangianMomentum γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) =
      hamiltonianSolP γ q₀ (lagrangianMomentum γ q₀ v₀) t := by
  rw [lagrangianSolQ_eq_hamiltonianSolQ γ hpos hc1,
    lagrangianSolV_eq_hamiltonianVelocity γ hpos hc1]
  exact lagrangianMomentum_hamiltonianVelocity γ (hsol_hyp hpos hc1 t).1 (hsol_hyp hpos hc1 t).2

/-- Constant-$(A, B)$ momentum consistency along trajectories (`2209.06296v2.tex:467, 527`):
evaluating `quadMomentum` on `(lagrangianSolQ, lagrangianSolV)` recovers `hamiltonianSolP`. -/
theorem quadMomentum_lagrangianSol (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    let p₀ := lagrangianMomentum γ q₀ v₀
    quadMomentum (freqA γ q₀ p₀) (freqB γ q₀ p₀)
      (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) =
      hamiltonianSolP γ q₀ p₀ t := by
  intro p₀
  rw [lagrangianSolQ_eq_hamiltonianSolQ γ hpos hc1,
    lagrangianSolV_eq_hamiltonianVelocity γ hpos hc1,
    hamiltonianVelocity_apply, freqA_hamiltonianSol, freqB_hamiltonianSol]
  exact quadMomentum_linear_inv (freqA γ q₀ p₀) (freqB γ q₀ p₀)
    (ne_of_gt (freqA_lagrangianMomentum_pos γ hpos hc1)) _ _

/-- Non-degeneracy $E_0^2 - J_0^2 > 0$ along `(lagrangianSolQ, lagrangianSolV)`. -/
theorem energy0_sq_sub_angMom0_sq_lagrangianSol_pos (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    0 < energy0 (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) ^ 2 -
      angMom0 (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) ^ 2 := by
  rw [lagrangianSolQ_eq_hamiltonianSolQ γ hpos hc1,
    lagrangianSolV_eq_hamiltonianVelocity γ hpos hc1]
  exact energy0_sq_sub_angMom0_sq_hamiltonianVelocity_pos γ
    (hsol_hyp hpos hc1 t).1 (hsol_hyp hpos hc1 t).2

/-- Conservation of `coeffC1` along `(lagrangianSolQ, lagrangianSolV)`. -/
theorem coeffC1_lagrangianSol (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    coeffC1 γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) = coeffC1 γ q₀ v₀ := by
  rw [lagrangianSolQ_eq_hamiltonianSolQ γ hpos hc1,
    lagrangianSolV_eq_hamiltonianVelocity γ hpos hc1,
    coeffC1_hamiltonianVelocity γ (hsol_hyp hpos hc1 t).1 (hsol_hyp hpos hc1 t).2,
    freqA_hamiltonianSol, freqA_lagrangianMomentum γ hpos hc1, inv_inv]

/-- Conservation of `coeffC2` along `(lagrangianSolQ, lagrangianSolV)`. -/
theorem coeffC2_lagrangianSol (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    coeffC2 γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) = coeffC2 γ q₀ v₀ := by
  rw [lagrangianSolQ_eq_hamiltonianSolQ γ hpos hc1,
    lagrangianSolV_eq_hamiltonianVelocity γ hpos hc1,
    coeffC2_hamiltonianVelocity γ (hsol_hyp hpos hc1 t).1 (hsol_hyp hpos hc1 t).2,
    freqB_hamiltonianSol, freqA_hamiltonianSol,
    freqB_lagrangianMomentum γ hpos hc1, freqA_lagrangianMomentum γ hpos hc1]
  field_simp [ne_of_gt hc1]

/-- Conservation of `deformedEnergy` along `(lagrangianSolQ, lagrangianSolV)`. -/
theorem deformedEnergy_lagrangianSol (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    deformedEnergy γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) =
      deformedEnergy γ q₀ v₀ := by
  have hpos_t := energy0_sq_sub_angMom0_sq_lagrangianSol_pos γ hpos hc1 t
  have hc1_t : 0 < coeffC1 γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) := by
    rwa [coeffC1_lagrangianSol γ hpos hc1 t]
  rw [deformedEnergy_eq_deformedHamiltonian γ hpos_t hc1_t,
    deformedEnergy_eq_deformedHamiltonian γ hpos hc1, lagrangianSolQ_eq_hamiltonianSolQ γ hpos hc1,
    lagrangianSolV_eq_hamiltonianVelocity γ hpos hc1,
    lagrangianMomentum_hamiltonianVelocity γ (hsol_hyp hpos hc1 t).1 (hsol_hyp hpos hc1 t).2,
    deformedHamiltonian_hamiltonianSol]

/-- Conservation of `deformedAngMom` along `(lagrangianSolQ, lagrangianSolV)`. -/
theorem deformedAngMom_lagrangianSol (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    deformedAngMom γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) =
      deformedAngMom γ q₀ v₀ := by
  have hpos_t := energy0_sq_sub_angMom0_sq_lagrangianSol_pos γ hpos hc1 t
  rw [← rotCharge_lagrangianMomentum γ hpos_t, ← rotCharge_lagrangianMomentum γ hpos,
    lagrangianSolQ_eq_hamiltonianSolQ γ hpos hc1, lagrangianSolV_eq_hamiltonianVelocity γ hpos hc1,
    lagrangianMomentum_hamiltonianVelocity γ (hsol_hyp hpos hc1 t).1 (hsol_hyp hpos hc1 t).2,
    rotCharge_hamiltonianSol]

/-- Closed-form solution satisfies the reduced second-order linear ODE (`2209.06296v2.tex:514`). -/
theorem hasDerivAt_lagrangianSolV (γ : ℝ) (q₀ v₀ : Vec2) (t : ℝ) :
    HasDerivAt (lagrangianSolV γ q₀ v₀)
      (((coeffC2 γ q₀ v₀ ^ 2 - 1) / coeffC1 γ q₀ v₀ ^ 2) • lagrangianSolQ γ q₀ v₀ t -
        (2 * coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀) • rot90 (lagrangianSolV γ q₀ v₀ t)) t := by
  by_cases hC₁ : coeffC1 γ q₀ v₀ = 0
  · simp only [lagrangianSolV_def, lagrangianSolQ_def, hC₁, div_zero, zero_mul, Real.cos_zero,
      Real.sin_zero, one_smul, zero_smul, sub_zero, add_zero, inv_zero, sub_self, sq]
    simpa using hasDerivAt_const t (0 : Vec2)
  · set C₁ := coeffC1 γ q₀ v₀; set C₂ := coeffC2 γ q₀ v₀; set p₀ := lagrangianMomentum γ q₀ v₀
    let pₜ : ℝ → Vec2 := fun s ↦
      Real.cos (s / C₁) • (Real.cos (C₂ / C₁ * s) • p₀ - Real.sin (C₂ / C₁ * s) • rot90 p₀) -
        Real.sin (s / C₁) • (Real.cos (C₂ / C₁ * s) • q₀ - Real.sin (C₂ / C₁ * s) • rot90 q₀)
    have hp_deriv : HasDerivAt pₜ
        (-(C₁⁻¹ • lagrangianSolQ γ q₀ v₀ t) - (C₂ / C₁) • rot90 (pₜ t)) t := by
      have h1 := ((Real.hasDerivAt_cos (t / C₁)).comp t ((hasDerivAt_id t).div_const C₁)).smul
        (hasDerivAt_planarRot (C₂ / C₁) p₀ t)
      have h2 := ((Real.hasDerivAt_sin (t / C₁)).comp t ((hasDerivAt_id t).div_const C₁)).smul
        (hasDerivAt_planarRot (C₂ / C₁) q₀ t)
      refine (h1.sub h2).congr_deriv ?_
      simp only [lagrangianSolQ_apply, C₁, C₂, p₀, pₜ, Function.comp_apply, id_eq, one_div,
        map_sub, map_smul, smul_sub, smul_add, smul_neg]
      module
    have hq_rot : HasDerivAt (fun s ↦ rot90 (lagrangianSolQ γ q₀ v₀ s))
        (rot90 (lagrangianSolV γ q₀ v₀ t)) t :=
      rot90.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_lagrangianSolQ γ q₀ v₀ t)
    have heqV : lagrangianSolV γ q₀ v₀ =
        fun s ↦ C₁⁻¹ • pₜ s - (C₂ / C₁) • rot90 (lagrangianSolQ γ q₀ v₀ s) := by
      funext s; simp only [lagrangianSolV_def, C₁, C₂, pₜ, p₀, lagrangianMomentum_apply]
    rw [heqV]
    refine ((hp_deriv.const_smul C₁⁻¹).sub (hq_rot.const_smul (C₂ / C₁))).congr_deriv ?_
    simp only [lagrangianSolV_def, map_sub, map_smul, rot90_rot90, C₁, C₂, pₜ, p₀,
      lagrangianMomentum_apply]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [hC₁]; ring

private lemma contDiffAt_lagrangianPair {γ : ℝ} {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (lagrangianPair γ) (q, v) := by
  have h1 : ContDiff ℝ n fun x : Vec2 × Vec2 ↦ lagrangian0 x.1 x.2 * Real.cosh γ := by
    simp only [lagrangian0_def]
    exact (contDiff_const.mul ((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ))).mul
      contDiff_const
  have hE : ContDiff ℝ n fun x : Vec2 × Vec2 ↦ energy0 x.1 x.2 ^ 2 - angMom0 x.1 x.2 ^ 2 := by
    simp only [energy0_def, angMom0_def]
    exact ((contDiff_const.mul ((contDiff_snd.norm_sq ℝ).add (contDiff_fst.norm_sq ℝ))).pow 2).sub
      ((contDiff_snd.inner ℝ (rot90.toContinuousLinearMap.contDiff.comp contDiff_fst)).pow 2)
  have h2 : ContDiffAt ℝ n (fun x : Vec2 × Vec2 ↦
      Real.sinh γ * Real.sqrt (energy0 x.1 x.2 ^ 2 - angMom0 x.1 x.2 ^ 2)) (q, v) :=
    contDiffAt_const.mul ((hE.contDiffAt).sqrt (ne_of_gt hpos))
  simpa only [lagrangianPair_def, deformedLagrangian_def, mul_comm (Real.sinh γ)] using
    h1.contDiffAt.add h2

private lemma contDiffAt_cotangentVelocity {γ : ℝ} {z : Cotangent2}
    (hpos : 0 < dualityCharge z.1 (fromCotangentP z) ^ 2 -
      rotCharge z.1 (fromCotangentP z) ^ 2) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (cotangentVelocity γ) z := by
  have hcP : ContDiff ℝ n (fromCotangentP : Cotangent2 → Vec2) := by
    simp only [fromCotangentP_def]
    exact (InnerProductSpace.toDual ℝ Vec2).symm.toContinuousLinearMap.contDiff.comp contDiff_snd
  have hd : ContDiff ℝ n fun w : Cotangent2 ↦ dualityCharge w.1 (fromCotangentP w) := by
    simp only [dualityCharge_def]
    exact contDiff_const.mul ((hcP.norm_sq ℝ).add (contDiff_fst.norm_sq ℝ))
  have hr : ContDiff ℝ n fun w : Cotangent2 ↦ rotCharge w.1 (fromCotangentP w) := by
    simp only [rotCharge_def]
    exact hcP.inner ℝ (rot90.toContinuousLinearMap.contDiff.comp contDiff_fst)
  have hΔ : ContDiffAt ℝ n (fun w : Cotangent2 ↦
      Real.sqrt (dualityCharge w.1 (fromCotangentP w) ^ 2 -
        rotCharge w.1 (fromCotangentP w) ^ 2)) z :=
    (((hd.pow 2).sub (hr.pow 2)).contDiffAt).sqrt (ne_of_gt hpos)
  have hA : ContDiffAt ℝ n (fun w : Cotangent2 ↦ freqA γ w.1 (fromCotangentP w)) z := by
    simp only [freqA_def]
    exact contDiffAt_const.sub ((hd.contDiffAt.mul contDiffAt_const).div hΔ
      (ne_of_gt (Real.sqrt_pos.mpr hpos)))
  have hB : ContDiffAt ℝ n (fun w : Cotangent2 ↦ freqB γ w.1 (fromCotangentP w)) z := by
    simp only [freqB_def]
    exact (hr.contDiffAt.mul contDiffAt_const).div hΔ (ne_of_gt (Real.sqrt_pos.mpr hpos))
  have hrot : ContDiffAt ℝ n (fun w : Cotangent2 ↦ rot90 w.1) z := by
    simpa only [Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using
      (rot90.toContinuousLinearMap.contDiff.comp contDiff_fst).contDiffAt (x := z)
  have hfn : cotangentVelocity γ = fun w ↦
      freqA γ w.1 (fromCotangentP w) • fromCotangentP w +
        freqB γ w.1 (fromCotangentP w) • rot90 w.1 := by
    funext w; simp [cotangentVelocity_apply, hamiltonianVelocity_apply]
  rw [hfn]
  exact (hA.smul hcP.contDiffAt).add (hB.smul hrot)

private lemma contDiffAt_fromCotangentP_disc (γ : ℝ) {z : Cotangent2}
    (hpos : 0 < dualityCharge z.1 (fromCotangentP z) ^ 2 -
      rotCharge z.1 (fromCotangentP z) ^ 2) (hA : 0 < freqA γ z.1 (fromCotangentP z)) :
    ∃ s ∈ 𝓝 z, ∀ w ∈ s, 0 < dualityCharge w.1 (fromCotangentP w) ^ 2 -
        rotCharge w.1 (fromCotangentP w) ^ 2 ∧ 0 < freqA γ w.1 (fromCotangentP w) := by
  have hcP : Continuous (fromCotangentP : Cotangent2 → Vec2) := by
    simp only [fromCotangentP_def]
    exact (InnerProductSpace.toDual ℝ Vec2).symm.continuous.comp continuous_snd
  have hcd : Continuous fun w : Cotangent2 ↦ dualityCharge w.1 (fromCotangentP w) := by
    simp only [dualityCharge_def]
    exact continuous_const.mul ((hcP.norm.pow 2).add (continuous_fst.norm.pow 2))
  have hcr : Continuous fun w : Cotangent2 ↦ rotCharge w.1 (fromCotangentP w) := by
    simp only [rotCharge_def]
    exact hcP.inner (rot90.continuous.comp continuous_fst)
  have hdisc : ContinuousAt (fun w : Cotangent2 ↦
      dualityCharge w.1 (fromCotangentP w) ^ 2 - rotCharge w.1 (fromCotangentP w) ^ 2) z :=
    ((hcd.pow 2).sub (hcr.pow 2)).continuousAt
  have hA_cont : ContinuousAt (fun w : Cotangent2 ↦ freqA γ w.1 (fromCotangentP w)) z := by
    simp only [freqA_def]
    exact continuousAt_const.sub ((hcd.continuousAt.mul continuousAt_const).div
      (hdisc.sqrt) (ne_of_gt (Real.sqrt_pos.mpr hpos)))
  exact ⟨_, (hdisc.eventually (Ioi_mem_nhds hpos)).and (hA_cont.eventually (Ioi_mem_nhds hA)),
    fun w hw ↦ hw⟩

/-- Full nonlinear Euler–Lagrange theorem for `(lagrangianSolQ, lagrangianSolV)` via
`TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField`. -/
theorem eulerLagrange_lagrangianSolQ (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀) (t : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (lagrangianSolQ γ q₀ v₀ s, u))
        (lagrangianSolV γ q₀ v₀ s))
      (fderiv ℝ (fun y ↦ lagrangianPair γ (y, lagrangianSolV γ q₀ v₀ t))
        (lagrangianSolQ γ q₀ v₀ t)) t := by
  let p₀ := lagrangianMomentum γ q₀ v₀
  let curve : ℝ → Cotangent2 := fun s ↦
    toCotangent (hamiltonianSolQ γ q₀ p₀ s) (hamiltonianSolP γ q₀ p₀ s)
  have hpos_p := dualityCharge_sq_sub_rotCharge_sq_lagrangianMomentum_pos γ hpos hc1
  have hA_p := freqA_lagrangianMomentum_pos γ hpos hc1
  have hcfst (s) : (curve s).1 = hamiltonianSolQ γ q₀ p₀ s :=
    congrArg Prod.fst (toCotangent_apply _ _)
  have hcp (s) : fromCotangentP (curve s) = hamiltonianSolP γ q₀ p₀ s :=
    fromCotangentP_toCotangent _ _
  have hpos_curve : ∀ s, 0 < dualityCharge (curve s).1 (fromCotangentP (curve s)) ^ 2 -
      rotCharge (curve s).1 (fromCotangentP (curve s)) ^ 2 := fun s ↦ by
    rw [hcfst, hcp, dualityCharge_hamiltonianSol, rotCharge_hamiltonianSol]; exact hpos_p
  have hA_curve : ∀ s, 0 < freqA γ (curve s).1 (fromCotangentP (curve s)) := fun s ↦ by
    rw [hcfst, hcp, freqA_hamiltonianSol]; exact hA_p
  obtain ⟨U, hU_nhds, hU⟩ := contDiffAt_fromCotangentP_disc γ (hpos_curve t) (hA_curve t)
  have hH_eq : cotangentObs (deformedHamiltonian γ) =ᶠ[𝓝 (curve t)]
      TauCeti.legendreHamiltonian (lagrangianPair γ) (cotangentVelocity γ) := by
    filter_upwards [hU_nhds] with w hw
    have hw_to : toCotangent w.1 (fromCotangentP w) = w := by
      ext <;> simp [toCotangent_apply, fromCotangentP_apply]
    rw [← hw_to, cotangentObs_toCotangent,
      legendreHamiltonian_lagrangianPair γ (hU w hw).1 (hU w hw).2]
  have hγ : HasDerivAt curve
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (TauCeti.legendreHamiltonian (lagrangianPair γ) (cotangentVelocity γ)) (curve t)) t := by
    rw [← TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hH_eq]
    exact hasDerivAt_toCotangent_hamiltonianSol γ hpos_p t
  have hw_diff : DifferentiableAt ℝ (cotangentVelocity γ) (curve t) :=
    (contDiffAt_cotangentVelocity (hpos_curve t) (n := 1)).differentiableAt one_ne_zero
  have hL_diff : DifferentiableAt ℝ (lagrangianPair γ)
      ((curve t).1, cotangentVelocity γ (curve t)) := by
    refine (contDiffAt_lagrangianPair (n := 1) ?_).differentiableAt one_ne_zero
    rw [cotangentVelocity_apply]
    exact energy0_sq_sub_angMom0_sq_hamiltonianVelocity_pos γ (hpos_curve t) (hA_curve t)
  have hp_ev : ∀ᶠ s in 𝓝 t, fderiv ℝ (fun v ↦ lagrangianPair γ ((curve s).1, v))
      (cotangentVelocity γ (curve s)) = (curve s).2 :=
    Filter.Eventually.of_forall fun s ↦ by
      simpa [TauCeti.linearLegendreMap_snd, toCotangent_apply, cotangentVelocity_def,
        fromCotangentP_apply] using congrArg Prod.snd
        (linearLegendreMap_lagrangianPair_hamiltonianVelocity γ (hpos_curve s) (hA_curve s))
  have hEL := (TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField
    hγ hw_diff hL_diff hp_ev).2.2
  have heqQ : ∀ s, (curve s).1 = lagrangianSolQ γ q₀ v₀ s := fun s ↦ by
    rw [hcfst]; exact (lagrangianSolQ_eq_hamiltonianSolQ γ hpos hc1 s).symm
  have heqV : ∀ s, cotangentVelocity γ (curve s) = lagrangianSolV γ q₀ v₀ s := fun s ↦ by
    change cotangentVelocity γ (toCotangent (hamiltonianSolQ γ q₀ p₀ s)
      (hamiltonianSolP γ q₀ p₀ s)) = _
    rw [cotangentVelocity_toCotangent]
    exact (lagrangianSolV_eq_hamiltonianVelocity γ hpos hc1 s).symm
  simpa only [heqQ, heqV] using hEL

/-- Smoothness (`ContDiff ℝ ⊤`) of `lagrangianSolQ`. -/
theorem contDiff_lagrangianSolQ (γ : ℝ) (q₀ v₀ : Vec2) :
    ContDiff ℝ ⊤ (lagrangianSolQ γ q₀ v₀) := by
  simp only [lagrangianSolQ_def]
  exact (((contDiff_id.div_const _).cos).smul
      ((((contDiff_const.mul contDiff_id).cos).smul contDiff_const).sub
        (((contDiff_const.mul contDiff_id).sin).smul contDiff_const))).add
    (((contDiff_id.div_const _).sin).smul
      ((((contDiff_const.mul contDiff_id).cos).smul contDiff_const).sub
        (((contDiff_const.mul contDiff_id).sin).smul contDiff_const)))

/-- Hamilton's principle of stationary action for `(lagrangianSolQ, lagrangianSolV)` via
`TauCeti.isActionStationary_iff_eulerLagrange`. -/
theorem isActionStationary_lagrangianSolQ (γ : ℝ) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀)
    (a b : ℝ) :
    TauCeti.IsActionStationary ∞ (fun _ ↦ lagrangianPair γ) (lagrangianSolQ γ q₀ v₀) a b := by
  have hderiv : deriv (lagrangianSolQ γ q₀ v₀) = lagrangianSolV γ q₀ v₀ :=
    funext fun t ↦ (hasDerivAt_lagrangianSolQ γ q₀ v₀ t).deriv
  refine (TauCeti.isActionStationary_iff_eulerLagrange (n := ∞) (by simp) le_rfl
    (fun t _ ↦ ((contDiff_lagrangianSolQ γ q₀ v₀).of_le le_top).contDiffAt)
    (fun t _ ↦ ?_)).2 (fun t _ ↦ ?_)
  · rw [hderiv]
    exact (contDiffAt_lagrangianPair (energy0_sq_sub_angMom0_sq_lagrangianSol_pos γ hpos hc1 t)
      (n := 2)).comp (t, (lagrangianSolQ γ q₀ v₀ t, lagrangianSolV γ q₀ v₀ t)) contDiffAt_snd
  · rw [hderiv]
    exact eulerLagrange_lagrangianSolQ γ hpos hc1 t

/-! ### Section 4: Non-conservation of $\sigma = E_0$ and $\rho = J_0$ (`2209.06296v2.tex:506`) -/

private lemma noncons_witness_of_bounds {γ v₂ : ℝ} (hγ : γ ≠ 0) (hv₂_pos : 0 < v₂)
    (hv₂_lt1 : v₂ < 1) (hv₂_ltexp : v₂ < Real.exp γ) :
    let q₀ : Vec2 := !₂[1, 0]; let v₀ : Vec2 := !₂[0, v₂]
    0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 ∧ 0 < coeffC1 γ q₀ v₀ ∧
      (∀ t,
        coeffC1 γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) = coeffC1 γ q₀ v₀ ∧
        coeffC2 γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) = coeffC2 γ q₀ v₀) ∧
      (∃ t₁, energy0 (lagrangianSolQ γ q₀ v₀ t₁) (lagrangianSolV γ q₀ v₀ t₁) ≠ energy0 q₀ v₀) ∧
      (∃ t₂, angMom0 (lagrangianSolQ γ q₀ v₀ t₂) (lagrangianSolV γ q₀ v₀ t₂) ≠ angMom0 q₀ v₀) := by
  intro q₀ v₀
  have hqnorm : ‖q₀‖ ^ 2 = 1 := by rw [norm_sq_eq_two]; simp [q₀]
  have hvnorm : ‖v₀‖ ^ 2 = v₂ ^ 2 := by rw [norm_sq_eq_two]; simp [v₀]
  have hE0 : energy0 q₀ v₀ = (1 + v₂ ^ 2) / 2 := by rw [energy0_apply, hqnorm, hvnorm]; ring
  have hJ0 : angMom0 q₀ v₀ = -v₂ := by rw [angMom0_apply, inner_rot90_eq_two]; simp [q₀, v₀]
  have hsub_pos : 0 < 1 - v₂ ^ 2 := by nlinarith
  have hdiff_sq : energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 = ((1 - v₂ ^ 2) / 2) ^ 2 := by
    rw [hE0, hJ0]; ring
  have hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 := by
    rw [hdiff_sq]; exact sq_pos_of_pos (by linarith)
  have hΔ : Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) = (1 - v₂ ^ 2) / 2 := by
    rw [hdiff_sq, Real.sqrt_sq (by linarith)]
  have hC1_eq : coeffC1 γ q₀ v₀ = (Real.exp γ - v₂ ^ 2 * Real.exp (-γ)) / (1 - v₂ ^ 2) := by
    rw [coeffC1_apply, hΔ, hE0, Real.cosh_eq, Real.sinh_eq]; field_simp [ne_of_gt hsub_pos]; ring
  have hC1_pos : 0 < coeffC1 γ q₀ v₀ := by
    rw [hC1_eq]; refine div_pos ?_ hsub_pos
    have h1 : v₂ ^ 2 * Real.exp (-γ) < Real.exp γ ^ 2 * Real.exp (-γ) :=
      mul_lt_mul_of_pos_right (by nlinarith) (Real.exp_pos (-γ))
    rw [sq (Real.exp γ), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    linarith
  have hC2_eq : coeffC2 γ q₀ v₀ = 2 * v₂ * Real.sinh γ / (1 - v₂ ^ 2) := by
    rw [coeffC2_apply, hΔ, hJ0]; field_simp [ne_of_gt hsub_pos]
  let t₁ := Real.pi / 2 * coeffC1 γ q₀ v₀
  set q₁ := lagrangianSolQ γ q₀ v₀ t₁
  set v₁ := lagrangianSolV γ q₀ v₀ t₁
  have hE1_ne : energy0 q₁ v₁ ≠ energy0 q₀ v₀ := by
    have harg : t₁ / coeffC1 γ q₀ v₀ = Real.pi / 2 := mul_div_cancel_right₀ _ (ne_of_gt hC1_pos)
    have hp0 : lagrangianMomentum γ q₀ v₀ = (v₂ * Real.exp (-γ)) • !₂[0, 1] := by
      ext i; rw [lagrangianMomentum_apply, hC1_eq, hC2_eq]
      fin_cases i
      · simp [q₀, v₀]
      · simp [q₀, v₀, Real.sinh_eq]; field_simp [ne_of_gt hsub_pos]; ring
    have hq1_sq : ‖q₁‖ ^ 2 = (v₂ * Real.exp (-γ)) ^ 2 := by
      let θ := coeffC2 γ q₀ v₀ / coeffC1 γ q₀ v₀ * t₁
      have hq1_eq : q₁ = Real.cos θ • lagrangianMomentum γ q₀ v₀ -
          Real.sin θ • rot90 (lagrangianMomentum γ q₀ v₀) := by
        dsimp only [q₁]; rw [lagrangianSolQ_apply, harg, Real.cos_pi_div_two,
          Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
      rw [hq1_eq, norm_sub_sq_real, norm_smul, norm_smul, norm_rot90, inner_smul_left,
        inner_smul_right, inner_rot90_self, hp0, norm_smul]
      have he1 : ‖(!₂[0, 1] : Vec2)‖ ^ 2 = 1 := by rw [norm_sq_eq_two]; simp
      simp only [Real.norm_eq_abs, mul_pow, sq_abs, RCLike.conj_to_real, mul_zero, sub_zero,
        he1, mul_one]
      linear_combination (v₂ * Real.exp (-γ)) ^ 2 * Real.cos_sq_add_sin_sq θ
    have hq1_lt : ‖q₁‖ ^ 2 < ‖q₀‖ ^ 2 := by
      rw [hq1_sq, hqnorm]
      have h1 : v₂ * Real.exp (-γ) < 1 := by
        simpa [← Real.exp_add] using mul_lt_mul_of_pos_right hv₂_ltexp (Real.exp_pos (-γ))
      nlinarith [mul_nonneg (le_of_lt hv₂_pos) (Real.exp_nonneg (-γ))]
    intro heq
    have hpos₁ := energy0_sq_sub_angMom0_sq_lagrangianSol_pos γ hpos hC1_pos t₁
    have hc1₁ := coeffC1_lagrangianSol γ hpos hC1_pos t₁
    have hE₁ := deformedEnergy_lagrangianSol γ hpos hC1_pos t₁
    have hsh_ne : Real.sinh γ ≠ 0 := by simpa [Real.sinh_eq_zero] using hγ
    have hE0_ne : energy0 q₀ v₀ ≠ 0 := by rw [hE0]; positivity
    have hΔ1_eq : Real.sqrt (energy0 q₁ v₁ ^ 2 - angMom0 q₁ v₁ ^ 2) =
        Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) := by
      rw [coeffC1_apply, coeffC1_apply, heq] at hc1₁
      have hc' : (energy0 q₀ v₀ * Real.sinh γ) *
          (Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₁ v₁ ^ 2))⁻¹ =
          (energy0 q₀ v₀ * Real.sinh γ) *
          (Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2))⁻¹ := by
        simpa only [div_eq_mul_inv] using add_left_cancel hc1₁
      rw [heq]; exact inv_injective (mul_left_cancel₀ (mul_ne_zero hE0_ne hsh_ne) hc')
    have hL1_eq : lagrangian0 q₁ v₁ = lagrangian0 q₀ v₀ := by
      change deformedEnergy γ q₁ v₁ = deformedEnergy γ q₀ v₀ at hE₁
      rw [deformedEnergy_apply, deformedEnergy_apply, hΔ1_eq, heq] at hE₁
      have h1 := add_left_cancel (mul_left_cancel₀ hE0_ne hE₁)
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos), hsh_ne] at h1
      exact h1
    have hqn1 : ‖q₁‖ ^ 2 = energy0 q₁ v₁ - lagrangian0 q₁ v₁ := by
      rw [energy0_apply, lagrangian0_apply]; ring
    have hqn0 : ‖q₀‖ ^ 2 = energy0 q₀ v₀ - lagrangian0 q₀ v₀ := by
      rw [energy0_apply, lagrangian0_apply]; ring
    linarith
  refine ⟨hpos, hC1_pos, fun t ↦
    ⟨coeffC1_lagrangianSol γ hpos hC1_pos t, coeffC2_lagrangianSol γ hpos hC1_pos t⟩,
    ⟨t₁, hE1_ne⟩, ⟨t₁, ?_⟩⟩
  intro hJ_eq
  have hconsE := deformedEnergy_lagrangianSol γ hpos hC1_pos t₁
  have hconsJ := deformedAngMom_lagrangianSol γ hpos hC1_pos t₁
  rw [deformedEnergy_apply, deformedEnergy_apply] at hconsE
  rw [deformedAngMom_apply, deformedAngMom_apply, hJ_eq] at hconsJ
  have hJ_ne : angMom0 q₀ v₀ ≠ 0 := by rw [hJ0]; linarith
  have hL0 : lagrangian0 q₀ v₀ = -((1 - v₂ ^ 2) / 2) := by
    rw [lagrangian0_apply, hqnorm, hvnorm]; ring
  have hF0 : Real.cosh γ + lagrangian0 q₀ v₀ * Real.sinh γ /
      Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) = Real.exp (-γ) := by
    rw [hL0, hΔ, Real.cosh_eq, Real.sinh_eq]; field_simp [ne_of_gt hsub_pos]; ring
  rw [hJ_eq, mul_left_cancel₀ hJ_ne hconsJ, hF0] at hconsE
  exact hE1_ne (mul_right_cancel₀ (Real.exp_ne_zero (-γ)) hconsE)

/-- Explicit non-conservation of $\sigma = E_0$ and $\rho = J_0$ for $\gamma > 0$
(`2209.06296v2.tex:506`): $(C_1, C_2)$ are conserved along the exact nonlinear Euler–Lagrange
trajectory from $(q_0, v_0) = ((1, 0), (0, 1/2))$, whereas $E_0$ and $J_0$ are not. -/
theorem not_const_energy0_angMom0_of_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ q₀ v₀ : Vec2, 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 ∧ 0 < coeffC1 γ q₀ v₀ ∧
      (∀ t,
        coeffC1 γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) = coeffC1 γ q₀ v₀ ∧
        coeffC2 γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) = coeffC2 γ q₀ v₀) ∧
      (∃ t₁, energy0 (lagrangianSolQ γ q₀ v₀ t₁) (lagrangianSolV γ q₀ v₀ t₁) ≠ energy0 q₀ v₀) ∧
      (∃ t₂, angMom0 (lagrangianSolQ γ q₀ v₀ t₂) (lagrangianSolV γ q₀ v₀ t₂) ≠ angMom0 q₀ v₀) :=
  ⟨!₂[1, 0], !₂[0, 1 / 2], noncons_witness_of_bounds (ne_of_gt hγ) (by norm_num) (by norm_num)
    (by linarith [Real.one_lt_exp_iff.mpr hγ])⟩

/-- Explicit non-conservation of $\sigma = E_0$ and $\rho = J_0$ for arbitrary $\gamma \neq 0$
(`2209.06296v2.tex:506`). -/
theorem exists_not_const_energy0_angMom0 {γ : ℝ} (hγ : γ ≠ 0) :
    ∃ q₀ v₀ : Vec2, 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 ∧ 0 < coeffC1 γ q₀ v₀ ∧
      (∀ t,
        coeffC1 γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) = coeffC1 γ q₀ v₀ ∧
        coeffC2 γ (lagrangianSolQ γ q₀ v₀ t) (lagrangianSolV γ q₀ v₀ t) = coeffC2 γ q₀ v₀) ∧
      (∃ t₁, energy0 (lagrangianSolQ γ q₀ v₀ t₁) (lagrangianSolV γ q₀ v₀ t₁) ≠ energy0 q₀ v₀) ∧
      (∃ t₂, angMom0 (lagrangianSolQ γ q₀ v₀ t₂) (lagrangianSolV γ q₀ v₀ t₂) ≠ angMom0 q₀ v₀) := by
  by_cases hpos_γ : 0 < γ
  · exact not_const_energy0_angMom0_of_pos hpos_γ
  · refine ⟨!₂[1, 0], !₂[0, 1 / 2 * Real.exp γ], noncons_witness_of_bounds hγ (by positivity) ?_
      (by linarith [Real.exp_pos γ])⟩
    linarith [Real.exp_le_one_iff.mpr (not_lt.mp hpos_γ)]

end Papers.arxiv_2209_06296

