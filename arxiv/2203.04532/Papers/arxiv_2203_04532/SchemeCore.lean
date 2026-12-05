module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lili Ju, Xiao Li, and Zhonghua Qiao, "Generalized SAV-Exponential Integrator Schemes for
Allen--Cahn Type Gradient Flows", arXiv:2203.04532, https://arxiv.org/abs/2203.04532
(journal version: SIAM Journal on Numerical Analysis (2022), DOI: 10.1137/21M1446496).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2203_04532.Preliminaries
public import Papers.arxiv_2203_04532.SpatialDiscretization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# GSAV Conditions, Operators, Uniform Constants, and Shared Analytical Helpers

Core definitions and analytical estimates supporting `Papers.arxiv-2203.04532.Schemes`:

1. **GSAV Conditions $(\Sigma_1)$ and $(\Sigma_2)$**: `IsGSAVSigma`, concrete
   admissible choices (`fun _ ↦ c`, `fun x ↦ Real.exp (a * x)`, `fun x ↦ Real.pi / 2 + arctan x`,
   `fun x ↦ 1 + tanh x`), and a separation counterexample.
2. **Feedback Factor, Modified Energy, Stabilized Operators, and Equivalent ODE Reformulation**:
   `gsavFactor`, `modifiedEnergy`,
   `gsavLinearOp` (symmetry, Hermitianness, positive definiteness, spectral
   bounds, and `L²` operator-norm bound), `gsavNonlinearOp`, and
   `IsSemidiscreteGSAVSolutionOn` with its equivalence to
   `IsSemidiscreteSolutionOn`.
3. **Uniform $\tau$-Independent Constants for Corollaries 3.5 and 3.11**:
   `bulkEnergyBound`, `gsavGUpper`, `gsavMh`,
   `gsavEI1SLower`, `gsavEI1GLower`,
   `gsavEI2SLower`, and `gsavEI2GLower`, together with shared
   step-dissipation, $L^\infty$-contraction, and $L^2$-increment helpers.

## Main declarations

* `IsGSAVSigma`, `isGSAVSigma_const`,
  `isGSAVSigma_exp_mul`, `isGSAVSigma_pi_div_two_add_arctan`,
  `isGSAVSigma_one_add_tanh`.
* `gsavFactor`, `modifiedEnergy`,
  `gsavLinearOp`, `gsavNonlinearOp`,
  `IsSemidiscreteGSAVSolutionOn`,
  `isSemidiscreteGSAVSolutionOn_iff_semidiscrete`.
* `bulkEnergyBound`, `gsavGUpper`, `gsavMh`,
  `gsavEI1SLower`, `gsavEI1GLower`,
  `gsavEI2SLower`, `gsavEI2GLower`.

## Source correspondence

* `GSAV-EI_f.tex` (`arXiv:2203.04532`):
  * Section 3, `(\Sigma_1)`--`(\Sigma_2)`, , ,
    , : `IsGSAVSigma`,
    `gsavFactor`, `modifiedEnergy`,
    `IsSemidiscreteGSAVSolutionOn`,
    `isSemidiscreteGSAVSolutionOn_iff_semidiscrete`.
  * Section 3.1--3.2 operators and uniform bounds: `gsavLinearOp`,
    `gsavNonlinearOp`, `gsavGUpper`,
    `gsavMh`, `gsavEI1GLower`,
    `gsavEI2GLower`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2203_04532

open NumericalAnalysis

/-! ### 1. GSAV Conditions $(\Sigma_1)$ and $(\Sigma_2)$ -/

section SigmaConditions

/-- The GSAV admissibility conditions $(\Sigma_1)$ and $(\Sigma_2)$ on $\sigma : \mathbb{R} \to
\mathbb{R}$: $\sigma(x) > 0$, $\sigma \in C^1(\mathbb{R})$, and $\sigma'(x) \ge 0$ for all
$x \in \mathbb{R}$. -/
def IsGSAVSigma (σ : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < σ x) ∧ ContDiff ℝ 1 σ ∧ ∀ x : ℝ, 0 ≤ deriv σ x

theorem isGSAVSigma_def (σ : ℝ → ℝ) :
    IsGSAVSigma σ ↔ (∀ x : ℝ, 0 < σ x) ∧ ContDiff ℝ 1 σ ∧ ∀ x : ℝ, 0 ≤ deriv σ x :=
  Iff.rfl

@[simp, grind =]
theorem isGSAVSigma_iff {σ : ℝ → ℝ} :
    IsGSAVSigma σ ↔ (∀ x : ℝ, 0 < σ x) ∧ ContDiff ℝ 1 σ ∧ ∀ x : ℝ, 0 ≤ deriv σ x :=
  Iff.rfl

theorem IsGSAVSigma.pos {σ : ℝ → ℝ} (hσ : IsGSAVSigma σ) (x : ℝ) : 0 < σ x :=
  hσ.1 x

theorem IsGSAVSigma.ne_zero {σ : ℝ → ℝ} (hσ : IsGSAVSigma σ) (x : ℝ) : σ x ≠ 0 :=
  (hσ.pos x).ne'

theorem IsGSAVSigma.contDiff {σ : ℝ → ℝ} (hσ : IsGSAVSigma σ) : ContDiff ℝ 1 σ :=
  hσ.2.1

theorem IsGSAVSigma.continuous {σ : ℝ → ℝ} (hσ : IsGSAVSigma σ) : Continuous σ :=
  hσ.contDiff.continuous

theorem IsGSAVSigma.differentiable {σ : ℝ → ℝ} (hσ : IsGSAVSigma σ) : Differentiable ℝ σ :=
  hσ.contDiff.differentiable one_ne_zero

theorem IsGSAVSigma.deriv_nonneg {σ : ℝ → ℝ} (hσ : IsGSAVSigma σ) (x : ℝ) : 0 ≤ deriv σ x :=
  hσ.2.2 x

/-- Every admissible GSAV function $\sigma$ is monotone nondecreasing on $\mathbb{R}$. -/
theorem IsGSAVSigma.monotone {σ : ℝ → ℝ} (hσ : IsGSAVSigma σ) : Monotone σ :=
  monotone_of_deriv_nonneg hσ.differentiable hσ.deriv_nonneg

/-- Any positive constant function $\sigma(x) = c$ ($c > 0$) satisfies `IsGSAVSigma`. -/
theorem isGSAVSigma_const {c : ℝ} (hc : 0 < c) : IsGSAVSigma (fun _ : ℝ ↦ c) :=
  ⟨fun _ ↦ hc, contDiff_const, fun x ↦ by simp⟩

/-- The unit constant function $\sigma(x) = 1$ satisfies `IsGSAVSigma`. -/
theorem isGSAVSigma_const_one : IsGSAVSigma (fun _ : ℝ ↦ (1 : ℝ)) :=
  isGSAVSigma_const one_pos

/-- For any $a \ge 0$, the exponential function $\sigma(x) = e^{a x}$ satisfies `IsGSAVSigma`. -/
theorem isGSAVSigma_exp_mul {a : ℝ} (ha : 0 ≤ a) : IsGSAVSigma (fun x : ℝ ↦ Real.exp (a * x)) := by
  refine ⟨fun x ↦ Real.exp_pos (a * x), (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)),
    fun x ↦ ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (Real.exp (a * x) * a) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
      simpa only [mul_one] using hid.const_mul a
    exact (Real.hasDerivAt_exp (a * x)).comp x hmul
  rw [hd.deriv]
  exact mul_nonneg (Real.exp_pos (a * x)).le ha

/-- The exponential function $\sigma(x) = e^x$ satisfies `IsGSAVSigma`. -/
theorem isGSAVSigma_exp : IsGSAVSigma Real.exp := by
  simpa using isGSAVSigma_exp_mul zero_le_one

/-- The shifted arctangent function $\sigma(x) = \pi / 2 + \arctan x$ satisfies `IsGSAVSigma`. -/
theorem isGSAVSigma_pi_div_two_add_arctan :
    IsGSAVSigma (fun x : ℝ ↦ Real.pi / 2 + Real.arctan x) := by
  refine ⟨fun x ↦ ?_, contDiff_const.add Real.contDiff_arctan, fun x ↦ ?_⟩
  · linarith [Real.neg_pi_div_two_lt_arctan x]
  · have hd : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 + Real.arctan t) (1 / (1 + x ^ 2)) x := by
      simpa only [zero_add] using
        (hasDerivAt_const x (Real.pi / 2)).fun_add (Real.hasDerivAt_arctan x)
    rw [hd.deriv]
    positivity

/-- The shifted hyperbolic tangent function $\sigma(x) = 1 + \tanh x$ satisfies `IsGSAVSigma`. -/
theorem isGSAVSigma_one_add_tanh : IsGSAVSigma (fun x : ℝ ↦ 1 + Real.tanh x) := by
  have heq : (fun x : ℝ ↦ 1 + Real.tanh x) = fun x : ℝ ↦ 1 + Real.sinh x / Real.cosh x := by
    funext x; rw [Real.tanh_eq_sinh_div_cosh]
  rw [heq]
  refine ⟨fun x ↦ ?_,
    contDiff_const.add (Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'),
    fun x ↦ ?_⟩
  · have hcs := Real.cosh_sq_sub_sinh_sq x
    have hlt : Real.sinh x ^ 2 < Real.cosh x ^ 2 := by linarith
    have habs : |Real.sinh x| < Real.cosh x := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (Real.cosh_pos x).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have hneg : -Real.cosh x < Real.sinh x := (abs_lt.mp habs).1
    have hdiv : -1 < Real.sinh x / Real.cosh x := by
      rw [lt_div_iff₀ (Real.cosh_pos x)]; linarith
    linarith
  · have hq := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + Real.sinh t / Real.cosh t)
        ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x := by
      simpa only [zero_add] using (hasDerivAt_const x (1 : ℝ)).fun_add hq
    rw [hd.deriv]
    have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
      rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq x]
    rw [hnum]
    positivity

/-- Separation check: the identity map $x \mapsto x$ is not an admissible GSAV $\sigma$ since it
fails positivity $(\Sigma_1)$. -/
theorem not_isGSAVSigma_id : ¬ IsGSAVSigma (fun x : ℝ ↦ x) := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (h.pos 0)

end SigmaConditions

/-! ### 2. Feedback Factor, Modified Energy, Stabilized Operators, and Equivalent ODE -/

section OperatorsAndReformulation

variable {M : ℕ} [NeZero M]

/-- The GSAV feedback factor $g(v, r) = \sigma(r) / \sigma(E_{1h}(v))$. -/
noncomputable def gsavFactor (h : ℝ) (F : ℝ → ℝ) (σ : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ)
    (r : ℝ) : ℝ :=
  σ r / σ (bulkEnergy h F v)

theorem gsavFactor_def (h : ℝ) (F : ℝ → ℝ) (σ : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) :
    gsavFactor h F σ v r = σ r / σ (bulkEnergy h F v) := rfl

/-- Positivity $g(v, r) > 0$ whenever $\sigma > 0$ on $\mathbb{R}$. -/
theorem gsavFactor_pos {h : ℝ} {F σ : ℝ → ℝ} (hσ : ∀ x : ℝ, 0 < σ x)
    (v : ZMod M × ZMod M → ℝ) (r : ℝ) : 0 < gsavFactor h F σ v r := by
  rw [gsavFactor_def]
  exact div_pos (hσ r) (hσ (bulkEnergy h F v))

/-- Exact identity $g(v, E_{1h}(v)) = 1$ whenever $\sigma(E_{1h}(v)) \ne 0$. -/
theorem gsavFactor_self_bulkEnergy {h : ℝ} {F σ : ℝ → ℝ} {v : ZMod M × ZMod M → ℝ}
    (hσ : σ (bulkEnergy h F v) ≠ 0) :
    gsavFactor h F σ v (bulkEnergy h F v) = 1 := by
  rw [gsavFactor_def, div_self hσ]

/-- Degenerate constant choice: for $\sigma \equiv 1$, $g(v, r) = 1$ identically. -/
@[simp]
theorem gsavFactor_const_one (h : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) :
    gsavFactor h F (fun _ ↦ (1 : ℝ)) v r = 1 := by
  rw [gsavFactor_def, div_one]

/-- The modified Ginzburg--Landau energy $\mathcal{H}_h(v, r) = \frac{\varepsilon^2}{2}
\|\nabla_h v\|^2 + r$. -/
noncomputable def modifiedEnergy (h ε : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) : ℝ :=
  (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h v) ^ 2 + r

theorem modifiedEnergy_def (h ε : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) :
    modifiedEnergy h ε v r = (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h v) ^ 2 + r := rfl

/-- Exact consistency $\mathcal{H}_h(v, E_{1h}(v)) = E_h(v)$. -/
theorem modifiedEnergy_self_bulkEnergy (h ε : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    modifiedEnergy h ε v (bulkEnergy h F v) = discEnergy h ε F v := by
  rw [modifiedEnergy_def, discEnergy_def]

end OperatorsAndReformulation

section LinearOp

/-- The stabilized linear operator $L_\kappa = \kappa c I - \varepsilon^2 \Delta_h$ on the 2D
periodic grid `ZMod M × ZMod M`. -/
noncomputable def gsavLinearOp (M : ℕ) [NeZero M] (h ε κ c : ℝ) :
    Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
  (κ * c) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) - (ε ^ 2) • discreteLaplacian M h

theorem gsavLinearOp_def (M : ℕ) [NeZero M] (h ε κ c : ℝ) :
    gsavLinearOp M h ε κ c =
      (κ * c) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        (ε ^ 2) • discreteLaplacian M h := rfl

/-- `gsavLinearOp M h ε κ c` is symmetric. -/
theorem isSymm_gsavLinearOp (M : ℕ) [NeZero M] (h ε κ c : ℝ) :
    (gsavLinearOp M h ε κ c).IsSymm := by
  rw [Matrix.IsSymm, gsavLinearOp_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, (isSymm_discreteLaplacian M h).eq]

/-- `gsavLinearOp M h ε κ c` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_gsavLinearOp (M : ℕ) [NeZero M] (h ε κ c : ℝ) :
    (gsavLinearOp M h ε κ c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_gsavLinearOp M h ε κ c

/-- For $\kappa c \ge 0$, `gsavLinearOp M h ε κ c` is positive semidefinite. -/
theorem posSemidef_gsavLinearOp (M : ℕ) [NeZero M] {h ε κ c : ℝ} (hkc : 0 ≤ κ * c) :
    (gsavLinearOp M h ε κ c).PosSemidef := by
  have heq : gsavLinearOp M h ε κ c =
      (κ * c) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
        (ε ^ 2) • (-discreteLaplacian M h) := by
    rw [gsavLinearOp_def, smul_neg, sub_eq_add_neg]
  rw [heq]
  exact (Matrix.PosSemidef.one.smul hkc).add
    ((posSemidef_neg_discreteLaplacian M h).smul (sq_nonneg ε))

/-- For $\kappa c > 0$, `gsavLinearOp M h ε κ c` is symmetric positive definite. -/
theorem posDef_gsavLinearOp (M : ℕ) [NeZero M] {h ε κ c : ℝ} (hkc : 0 < κ * c) :
    (gsavLinearOp M h ε κ c).PosDef := by
  have heq : gsavLinearOp M h ε κ c =
      (κ * c) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
        (ε ^ 2) • (-discreteLaplacian M h) := by
    rw [gsavLinearOp_def, smul_neg, sub_eq_add_neg]
  rw [heq]
  exact (Matrix.PosDef.one.smul hkc).add_posSemidef
    ((posSemidef_neg_discreteLaplacian M h).smul (sq_nonneg ε))

private lemma gsavLinearOp_eq_diagMatFun (M : ℕ) [NeZero M] (h ε κ c : ℝ) :
    gsavLinearOp M h ε κ c =
      diagMatFun (fun μ : ℝ ↦ κ * c - ε ^ 2 * μ) (discreteLaplacian M h) := by
  have hdiag := isDiagonalizable_of_isHermitian (isHermitian_discreteLaplacian M h)
  have hid : diagMatFun (fun x : ℝ ↦ x) (discreteLaplacian M h) = discreteLaplacian M h :=
    diagMatFun_id hdiag
  rw [diagMatFun_sub hdiag, diagMatFun_const hdiag, diagMatFun_smul hdiag, hid, gsavLinearOp_def]

/-- Spectral bounds for `gsavLinearOp M h ε κ c`: every real eigenvalue $\mu$ lies in
$[\kappa c, \kappa c + 8\varepsilon^2 / h^2]$. -/
theorem spectrum_gsavLinearOp_bounds (M : ℕ) [NeZero M] (h ε κ c : ℝ) :
    ∀ μ ∈ spectrum ℝ (gsavLinearOp M h ε κ c), κ * c ≤ μ ∧ μ ≤ κ * c + 8 * ε ^ 2 / h ^ 2 := by
  intro μ hμ
  rw [gsavLinearOp_eq_diagMatFun,
    spectrum_diagMatFun (isDiagonalizable_of_isHermitian (isHermitian_discreteLaplacian M h))] at hμ
  rcases hμ with ⟨lam, hlam, rfl⟩
  rw [spectrum_discreteLaplacian_eq] at hlam
  rcases hlam with ⟨⟨k, l⟩, rfl⟩
  have hnonpos := discreteLaplacianEig_nonpos M h k l
  have hlow := neg_eight_div_sq_le_discreteLaplacianEig M h k l
  have hmul_low : -(ε ^ 2 * (8 / h ^ 2)) ≤ ε ^ 2 * discreteLaplacianEig M h k l := by
    nlinarith [sq_nonneg ε]
  have hmul_high : ε ^ 2 * discreteLaplacianEig M h k l ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hnonpos
  refine ⟨by linarith, ?_⟩
  have heq : 8 * ε ^ 2 / h ^ 2 = ε ^ 2 * (8 / h ^ 2) := by ring
  linarith

/-- Sharp $L^2$ operator-norm bound for `gsavLinearOp M h ε κ c` when $\kappa c \ge 0$:
$\|L_\kappa\|_2 \le \kappa c + 8\varepsilon^2 / h^2$. -/
theorem l2_opNorm_gsavLinearOp_le (M : ℕ) [NeZero M] {h ε κ c : ℝ} (hkc : 0 ≤ κ * c) :
    (open scoped Matrix.Norms.L2Operator in ‖gsavLinearOp M h ε κ c‖) ≤
      κ * c + 8 * ε ^ 2 / h ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have hL := isHermitian_gsavLinearOp M h ε κ c
  have hid : gsavLinearOp M h ε κ c = cfc (id : ℝ → ℝ) (gsavLinearOp M h ε κ c) := by
    rw [← diagMatFun_eq_cfc hL, diagMatFun_id (isDiagonalizable_of_isHermitian hL)]
  rw [hid]
  refine l2_opNorm_cfc_le hL (by positivity) fun μ hμ ↦ ?_
  obtain ⟨hlow, hhigh⟩ := spectrum_gsavLinearOp_bounds M h ε κ c μ hμ
  rw [id_eq, abs_of_nonneg (hkc.trans hlow)]
  exact hhigh

end LinearOp

section NonlinearAndODE

variable {M : ℕ} [NeZero M]

/-- The stabilized GSAV nonlinear reaction operator
$N_\kappa^{\mathrm{ref}}(v, r) = g(v, r) f(v) + \kappa g(u_{\mathrm{ref}}, s_{\mathrm{ref}}) v$. -/
noncomputable def gsavNonlinearOp (h : ℝ) (F f σ : ℝ → ℝ) (κ : ℝ)
    (u_ref : ZMod M × ZMod M → ℝ) (s_ref : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) :
    ZMod M × ZMod M → ℝ :=
  fun p ↦ gsavFactor h F σ v r * f (v p) + κ * gsavFactor h F σ u_ref s_ref * v p

theorem gsavNonlinearOp_def (h : ℝ) (F f σ : ℝ → ℝ) (κ : ℝ)
    (u_ref : ZMod M × ZMod M → ℝ) (s_ref : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) :
    gsavNonlinearOp h F f σ κ u_ref s_ref v r =
      fun p ↦ gsavFactor h F σ v r * f (v p) + κ * gsavFactor h F σ u_ref s_ref * v p := rfl

@[simp, grind =]
theorem gsavNonlinearOp_apply (h : ℝ) (F f σ : ℝ → ℝ) (κ : ℝ)
    (u_ref : ZMod M × ZMod M → ℝ) (s_ref : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ)
    (p : ZMod M × ZMod M) :
    gsavNonlinearOp h F f σ κ u_ref s_ref v r p =
      gsavFactor h F σ v r * f (v p) + κ * gsavFactor h F σ u_ref s_ref * v p := rfl

/-- Linear-nonlinear splitting identity:
$-L_\kappa^{\mathrm{ref}} v + N_\kappa^{\mathrm{ref}}(v, r) =
\varepsilon^2 \Delta_h v + g(v, r) f(v)$. -/
theorem neg_gsavLinearOp_mulVec_add_gsavNonlinearOp (h ε : ℝ) (F f σ : ℝ → ℝ) (κ : ℝ)
    (u_ref : ZMod M × ZMod M → ℝ) (s_ref : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) :
    -(gsavLinearOp M h ε κ (gsavFactor h F σ u_ref s_ref) *ᵥ v) +
        gsavNonlinearOp h F f σ κ u_ref s_ref v r =
      ε ^ 2 • (discreteLaplacian M h *ᵥ v) + fun p ↦ gsavFactor h F σ v r * f (v p) := by
  ext p
  simp only [gsavLinearOp_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gsavNonlinearOp_apply]
  ring

/-- Solution predicate for the GSAV-reformulated space-discrete Allen--Cahn ODE system on $[0, T]$.
-/
def IsSemidiscreteGSAVSolutionOn (h ε : ℝ) (F f σ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ZMod M × ZMod M → ℝ) (s : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T,
    let rhs := ε ^ 2 • (discreteLaplacian M h *ᵥ u t) +
      fun p ↦ gsavFactor h F σ (u t) (s t) * f (u t p)
    HasDerivAt u rhs t ∧
      HasDerivAt s (-gsavFactor h F σ (u t) (s t) * discInner h (fun p ↦ f (u t p)) rhs) t

theorem isSemidiscreteGSAVSolutionOn_def (h ε : ℝ) (F f σ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ZMod M × ZMod M → ℝ) (s : ℝ → ℝ) :
    IsSemidiscreteGSAVSolutionOn (M := M) h ε F f σ T u s ↔
      ∀ t ∈ Icc 0 T,
        let rhs := ε ^ 2 • (discreteLaplacian M h *ᵥ u t) +
          fun p ↦ gsavFactor h F σ (u t) (s t) * f (u t p)
        HasDerivAt u rhs t ∧
          HasDerivAt s (-gsavFactor h F σ (u t) (s t) * discInner h (fun p ↦ f (u t p)) rhs) t :=
  Iff.rfl

@[grind =]
theorem isSemidiscreteGSAVSolutionOn_iff {h ε : ℝ} {F f σ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} {s : ℝ → ℝ} :
    IsSemidiscreteGSAVSolutionOn (M := M) h ε F f σ T u s ↔
      ∀ t ∈ Icc 0 T,
        let rhs := ε ^ 2 • (discreteLaplacian M h *ᵥ u t) +
          fun p ↦ gsavFactor h F σ (u t) (s t) * f (u t p)
        HasDerivAt u rhs t ∧
          HasDerivAt s (-gsavFactor h F σ (u t) (s t) * discInner h (fun p ↦ f (u t p)) rhs) t :=
  Iff.rfl

/-- Exact equivalence between the GSAV ODE system and the space-discrete Allen--Cahn ODE when
$s(t) = E_{1h}(u(t))$ and $\sigma$ is nowhere vanishing. -/
theorem isSemidiscreteGSAVSolutionOn_iff_semidiscrete {h ε : ℝ} {F f σ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} {s : ℝ → ℝ}
    (hF : ∀ x : ℝ, HasDerivAt F (-f x) x) (hσ : ∀ x : ℝ, σ x ≠ 0)
    (hs : ∀ t : ℝ, s t = bulkEnergy h F (u t)) :
    IsSemidiscreteGSAVSolutionOn (M := M) h ε F f σ T u s ↔
      IsSemidiscreteSolutionOn h ε f T u := by
  have hs_fun : s = fun t ↦ bulkEnergy h F (u t) := funext hs
  have hg_one : ∀ t : ℝ, gsavFactor h F σ (u t) (s t) = 1 := fun t ↦ by
    rw [hs t]; exact gsavFactor_self_bulkEnergy (hσ _)
  rw [isSemidiscreteGSAVSolutionOn_iff, isSemidiscreteSolutionOn_iff]
  refine ⟨fun hgsav t ht ↦ ?_, fun hsemi t ht ↦ ?_⟩
  · have h1 := (hgsav t ht).1
    simpa only [hg_one t, one_mul] using h1
  · have hu := hsemi t ht
    have heq : ε ^ 2 • (discreteLaplacian M h *ᵥ u t) +
        (fun p ↦ gsavFactor h F σ (u t) (s t) * f (u t p)) =
        ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p) := by
      simp only [hg_one t, one_mul]
    refine ⟨?_, ?_⟩
    · rwa [heq]
    · have hs_deriv := hasDerivAt_bulkEnergy h hF hu
      rw [← hs_fun] at hs_deriv
      simpa only [heq, hg_one t, neg_mul, one_mul] using hs_deriv

/-- If `(u, s)` solves the GSAV-reformulated space-discrete Allen--Cahn ODE system on $[0, T]$ with
$F' = -f$, $\sigma \in C^1(\mathbb{R})$ positive and nondecreasing, $s(0) = E_{1h}(u(0))$, and
$f$ continuous, then $s(t) = E_{1h}(u(t))$ identically for all $t \in [0, T]$. -/
theorem eq_bulkEnergy_of_isSemidiscreteGSAVSolutionOn {h ε T : ℝ} {F f σ : ℝ → ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} {s : ℝ → ℝ}
    (hF : ∀ x : ℝ, HasDerivAt F (-f x) x) (hf : Continuous f) (hσ : IsGSAVSigma σ)
    (hgsav : IsSemidiscreteGSAVSolutionOn (M := M) h ε F f σ T u s)
    (hs0 : s 0 = bulkEnergy h F (u 0)) :
    ∀ t ∈ Icc 0 T, s t = bulkEnergy h F (u t) := by
  intro t ht
  let E : ℝ → ℝ := fun τ ↦ bulkEnergy h F (u τ)
  let δ : ℝ → ℝ := fun τ ↦ s τ - E τ
  have hcont : ContinuousOn u (Icc 0 T) := fun τ hτ ↦
    (hgsav τ hτ).1.continuousAt.continuousWithinAt
  have hδ0 : δ 0 = 0 := sub_eq_zero.mpr hs0
  have hE_deriv : ∀ τ ∈ Icc 0 T, HasDerivAt E
      (-discInner h (fun p ↦ f (u τ p))
        (ε ^ 2 • (discreteLaplacian M h *ᵥ u τ) +
          fun p ↦ gsavFactor h F σ (u τ) (s τ) * f (u τ p))) τ :=
    fun τ hτ ↦ hasDerivAt_bulkEnergy h hF (hgsav τ hτ).1
  have hδ_deriv : ∀ τ ∈ Icc 0 T,
      HasDerivAt δ
        (-(gsavFactor h F σ (u τ) (s τ) - 1) *
          discInner h (fun p ↦ f (u τ p))
            (ε ^ 2 • (discreteLaplacian M h *ᵥ u τ) +
              fun p ↦ gsavFactor h F σ (u τ) (s τ) * f (u τ p))) τ := by
    intro τ hτ
    have hd := (hgsav τ hτ).2.fun_sub (hE_deriv τ hτ)
    refine hd.congr_deriv ?_; ring
  have hsq_deriv : ∀ τ ∈ Icc 0 T,
      HasDerivAt (fun x ↦ δ x ^ 2)
        (2 * δ τ * (-(gsavFactor h F σ (u τ) (s τ) - 1) *
          discInner h (fun p ↦ f (u τ p))
            (ε ^ 2 • (discreteLaplacian M h *ᵥ u τ) +
              fun p ↦ gsavFactor h F σ (u τ) (s τ) * f (u τ p)))) τ := fun τ hτ ↦ by
    have hpow := (hasDerivAt_pow 2 (δ τ)).comp τ (hδ_deriv τ hτ)
    refine hpow.congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have hcont_s : ContinuousOn s (Icc 0 T) := fun τ hτ ↦
    (hgsav τ hτ).2.continuousAt.continuousWithinAt
  have hcont_E : ContinuousOn E (Icc 0 T) := fun τ hτ ↦
    (hE_deriv τ hτ).continuousAt.continuousWithinAt
  have hcont_g : ContinuousOn (fun τ ↦ gsavFactor h F σ (u τ) (s τ)) (Icc 0 T) := fun τ hτ ↦
    (hσ.continuous.continuousAt.comp_continuousWithinAt (hcont_s τ hτ)).div
      (hσ.continuous.continuousAt.comp_continuousWithinAt (hcont_E τ hτ)) (hσ.ne_zero _)
  have hcont_rhs : ContinuousOn (fun τ ↦ ε ^ 2 • (discreteLaplacian M h *ᵥ u τ) +
      fun p ↦ gsavFactor h F σ (u τ) (s τ) * f (u τ p)) (Icc 0 T) := by
    refine ContinuousOn.add ?_ ?_
    · rw [continuousOn_pi]
      intro p
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact continuousOn_const.mul (continuousOn_finsetSum _ fun q _ ↦
        continuousOn_const.mul ((continuous_apply q).comp_continuousOn hcont))
    · rw [continuousOn_pi]
      intro p
      exact hcont_g.mul (hf.comp_continuousOn ((continuous_apply p).comp_continuousOn hcont))
  have hcont_inner : ContinuousOn (fun τ ↦ discInner h (fun p ↦ f (u τ p))
      (ε ^ 2 • (discreteLaplacian M h *ᵥ u τ) +
        fun p ↦ gsavFactor h F σ (u τ) (s τ) * f (u τ p))) (Icc 0 T) := by
    simp_rw [discInner_def]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun p _ ↦ ?_)
    exact (hf.comp_continuousOn ((continuous_apply p).comp_continuousOn hcont)).mul
      ((continuous_apply p).comp_continuousOn hcont_rhs)
  obtain ⟨K_in, hK_in⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_inner
  obtain ⟨B_s, hB_s⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_s
  obtain ⟨B_E, hB_E⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_E
  let R : ℝ := max B_s B_E
  obtain ⟨K_σ, hK_σ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) (hσ.contDiff.continuous_deriv le_rfl).continuousOn
  have hσ_low : 0 < σ (-R) := hσ.pos (-R)
  let K_lip : ℝ := (max K_σ 0) / σ (-R)
  have hK_lip_nn : 0 ≤ K_lip := div_nonneg (le_max_right _ _) hσ_low.le
  have hsq_cont : ContinuousOn (fun τ ↦ δ τ ^ 2) (Icc 0 T) :=
    fun τ hτ ↦ (hsq_deriv τ hτ).continuousAt.continuousWithinAt
  have hsq_0 : δ 0 ^ 2 = 0 := by rw [hδ0]; norm_num
  have hsq_ineq : ∀ τ ∈ Ioo 0 T,
      deriv (fun x ↦ δ x ^ 2) τ ≤ (2 * K_lip * max K_in 0) * δ τ ^ 2 := by
    intro τ hτ
    have hτ_cc := Ioo_subset_Icc_self hτ
    rw [(hsq_deriv τ hτ_cc).deriv]
    have hs_mem : s τ ∈ Icc (-R) R := abs_le.mp ((hB_s τ hτ_cc).trans (le_max_left _ _))
    have hE_mem : E τ ∈ Icc (-R) R := abs_le.mp ((hB_E τ hτ_cc).trans (le_max_right _ _))
    have hσ_lip : |σ (s τ) - σ (E τ)| ≤ max K_σ 0 * |s τ - E τ| := by
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-R) R)
          (fun z _ ↦ hσ.differentiable z) (fun z hz ↦ (hK_σ z hz).trans (le_max_left _ _))
          (convex_Icc (-R) R) hE_mem hs_mem
    have hg_diff : |gsavFactor h F σ (u τ) (s τ) - 1| ≤ K_lip * |δ τ| := by
      rw [gsavFactor_def, show σ (s τ) / σ (E τ) - 1 = (σ (s τ) - σ (E τ)) / σ (E τ) by
        rw [sub_div, div_self (hσ.ne_zero _)], abs_div, abs_of_pos (hσ.pos (E τ))]
      calc |σ (s τ) - σ (E τ)| / σ (E τ)
          ≤ (max K_σ 0 * |s τ - E τ|) / σ (-R) :=
            div_le_div₀ (by positivity) hσ_lip hσ_low (hσ.monotone hE_mem.1)
        _ = K_lip * |δ τ| := by dsimp only [K_lip, δ]; ring
    have hin_bd : |discInner h (fun p ↦ f (u τ p))
        (ε ^ 2 • (discreteLaplacian M h *ᵥ u τ) +
          fun p ↦ gsavFactor h F σ (u τ) (s τ) * f (u τ p))| ≤ max K_in 0 :=
      (hK_in τ hτ_cc).trans (le_max_left _ _)
    have hbound : 2 * δ τ * (-(gsavFactor h F σ (u τ) (s τ) - 1) *
        discInner h (fun p ↦ f (u τ p))
          (ε ^ 2 • (discreteLaplacian M h *ᵥ u τ) +
            fun p ↦ gsavFactor h F σ (u τ) (s τ) * f (u τ p))) ≤
        2 * (K_lip * |δ τ|) * max K_in 0 * |δ τ| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
      calc 2 * |δ τ| * (|gsavFactor h F σ (u τ) (s τ) - 1| * |discInner h _ _|)
          ≤ 2 * |δ τ| * ((K_lip * |δ τ|) * max K_in 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hg_diff hin_bd (abs_nonneg _)
              (mul_nonneg hK_lip_nn (abs_nonneg _))) (by positivity)
        _ = 2 * (K_lip * |δ τ|) * max K_in 0 * |δ τ| := by ring
    calc 2 * δ τ * (-(gsavFactor h F σ (u τ) (s τ) - 1) * discInner h _ _)
        ≤ 2 * (K_lip * |δ τ|) * max K_in 0 * |δ τ| := hbound
      _ = (2 * K_lip * max K_in 0) * (|δ τ| ^ 2) := by ring
      _ = (2 * K_lip * max K_in 0) * δ τ ^ 2 := by rw [sq_abs]
  have hsq_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hsq_cont
    (fun τ hτ ↦ (hsq_deriv τ (Ioo_subset_Icc_self hτ)).differentiableAt) hsq_0
    (fun τ _ ↦ sq_nonneg (δ τ)) hsq_ineq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq_zero ht))

/-- Forward implication from the GSAV ODE system to the original space-discrete Allen--Cahn ODE
requiring only the initial condition $s(0) = E_{1h}(u(0))$. -/
theorem isSemidiscreteSolutionOn_of_isSemidiscreteGSAVSolutionOn {h ε T : ℝ} {F f σ : ℝ → ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} {s : ℝ → ℝ}
    (hF : ∀ x : ℝ, HasDerivAt F (-f x) x) (hf : Continuous f) (hσ : IsGSAVSigma σ)
    (hgsav : IsSemidiscreteGSAVSolutionOn (M := M) h ε F f σ T u s)
    (hs0 : s 0 = bulkEnergy h F (u 0)) :
    IsSemidiscreteSolutionOn h ε f T u := by
  intro t ht
  have hs := eq_bulkEnergy_of_isSemidiscreteGSAVSolutionOn hF hf hσ hgsav hs0 t ht
  have h1 := (hgsav t ht).1
  have hg : gsavFactor h F σ (u t) (s t) = 1 := by
    rw [hs]; exact gsavFactor_self_bulkEnergy (hσ.ne_zero _)
  simpa only [hg, one_mul] using h1

end NonlinearAndODE

/-! ### 3. Shared Step-Dissipation, Contraction, and Increment Helpers -/

section SharedHelpers

variable {M : ℕ} [NeZero M]

/-- Algebraic decomposition of the modified-energy increment `modifiedEnergy h ε u1 s1 -
modifiedEnergy h ε u0 s0` via discrete summation by parts. -/
theorem modifiedEnergy_sub_eq {h : ℝ} (hh : h ≠ 0) (ε : ℝ)
    (u1 u0 : ZMod M × ZMod M → ℝ) (s1 s0 : ℝ) :
    modifiedEnergy h ε u1 s1 - modifiedEnergy h ε u0 s0 =
      -discInner h (ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) (u1 - u0) -
        (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u0)) ^ 2 + (s1 - s0) := by
  rw [modifiedEnergy_def, modifiedEnergy_def]
  have hgrad : discVecL2Norm h (discreteGrad M h u1) ^ 2 -
      discVecL2Norm h (discreteGrad M h u0) ^ 2 =
      2 * discVecInner h (discreteGrad M h u1) (discreteGrad M h (u1 - u0)) -
        discVecL2Norm h (discreteGrad M h (u1 - u0)) ^ 2 := by
    rw [discVecL2Norm_sub_sq_identity, discreteGrad_sub]
  have hsbp : discVecInner h (discreteGrad M h u1) (discreteGrad M h (u1 - u0)) =
      -discInner h (discreteLaplacian M h *ᵥ u1) (u1 - u0) := by
    rw [discInner_discreteLaplacian_left hh, neg_neg]
  have hpull : (ε ^ 2 / 2) * (discVecL2Norm h (discreteGrad M h u1) ^ 2 -
      discVecL2Norm h (discreteGrad M h u0) ^ 2) =
      -discInner h (ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) (u1 - u0) -
        (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u0)) ^ 2 := by
    rw [hgrad, hsbp, discInner_smul_left]; ring
  linarith

/-- Negative-definiteness dissipation inner product for any exponential-integrator update
$u_1 = e^{-\tau L} u_0 + \tau \varphi_1(-\tau L) N$ with positive-definite $L$. -/
theorem discInner_ei_dissip_nonpos {h τ : ℝ} (hτ : 0 < τ)
    {L : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ} (hL : L.PosDef)
    {u0 u1 N : ZMod M × ZMod M → ℝ}
    (hu1 : u1 = NormedSpace.exp (-τ • L) *ᵥ u0 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)) :
    discInner h (L *ᵥ u1 - N) (u1 - u0) ≤ 0 := by
  rw [energy_step_identity hL hτ hu1, discInner_eq_h_sq_mul_dotProduct, dotProduct_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) (dotProduct_energyDissipOp_nonpos hL hτ _)

/-- $L^\infty$ bound on the stabilized nonlinear reaction term
`gsavNonlinearOp h F f σ κ v r v r` on the ball $\|v\|_\infty \le \beta$. -/
theorem discLinfNorm_gsavNonlinearOp_self_le {h β κ : ℝ} {F f σ : ℝ → ℝ}
    (hβ : 0 < β) (hσ : ∀ x : ℝ, 0 < σ x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {v : ZMod M × ZMod M → ℝ} (hv : discLinfNorm v ≤ β) (r : ℝ) :
    discLinfNorm (gsavNonlinearOp h F f σ κ v r v r) ≤ κ * β * gsavFactor h F σ v r := by
  have hg_pos : 0 < gsavFactor h F σ v r := gsavFactor_pos hσ v r
  have hκ_nn : 0 ≤ κ := (c0NormOn_nonneg hβ.le (deriv f)).trans hκ
  rw [discLinfNorm_le_iff (mul_nonneg (mul_nonneg hκ_nn hβ.le) hg_pos.le)]
  intro p
  rw [gsavNonlinearOp_apply]
  have hvp_mem : v p ∈ Set.Icc (-β) β :=
    abs_le.mp ((abs_apply_le_discLinfNorm v p).trans hv)
  have hfac : gsavFactor h F σ v r * f (v p) + κ * gsavFactor h F σ v r * v p =
      gsavFactor h F σ v r * (f (v p) + κ * v p) := by ring
  rw [hfac, abs_mul, abs_of_pos hg_pos]
  calc gsavFactor h F σ v r * |f (v p) + κ * v p|
      ≤ gsavFactor h F σ v r * (κ * β) :=
        mul_le_mul_of_nonneg_left
          (abs_add_mul_le_of_deriv_le hβ hfβ hfnβ hf hκ hvp_mem) hg_pos.le
    _ = κ * β * gsavFactor h F σ v r := by ring

/-- Unified one-step $L^\infty$ contraction bound $\|u_1\|_\infty \le \beta$ for any
exponential-integrator step $u_1 = e^{-\tau L_\kappa(g)} u +
\tau \varphi_1(-\tau L_\kappa(g))(g(f(w) + \kappa w))$. -/
theorem ei_step_discLinfNorm_le {h ε κ τ β g : ℝ} {f : ℝ → ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hg : 0 < g) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {u w : ZMod M × ZMod M → ℝ} (hu : discLinfNorm u ≤ β) (hw : discLinfNorm w ≤ β) :
    let L := gsavLinearOp M h ε κ g
    let N : ZMod M × ZMod M → ℝ := fun p ↦ g * (f (w p) + κ * w p)
    discLinfNorm (NormedSpace.exp (-τ • L) *ᵥ u +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)) ≤ β := by
  intro L N
  have hκ_nn : 0 ≤ κ := (c0NormOn_nonneg hβ.le (deriv f)).trans hκ
  have hL_split (t : ℝ) : -t • L =
      (t * ε ^ 2) • discreteLaplacian M h -
        (t * (κ * g)) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) := by
    simp only [L, gsavLinearOp_def, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hu_bd : discLinfNorm (NormedSpace.exp (-τ • L) *ᵥ u) ≤
      Real.exp (-(τ * (κ * g))) * β := by
    rw [hL_split τ]
    refine (discLinfNorm_exp_laplacian_sub_mulVec_le M h
      (mul_nonneg hτ (sq_nonneg ε)) (τ * (κ * g)) u).trans ?_
    exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  have hN_bd : discLinfNorm N ≤ κ * β * g := by
    rw [discLinfNorm_le_iff (mul_nonneg (mul_nonneg hκ_nn hβ.le) hg.le)]
    intro p
    have hwp : w p ∈ Set.Icc (-β) β := abs_le.mp ((abs_apply_le_discLinfNorm w p).trans hw)
    dsimp only [N]
    rw [abs_mul, abs_of_pos hg]
    calc g * |f (w p) + κ * w p|
        ≤ g * (κ * β) := mul_le_mul_of_nonneg_left
          (abs_add_mul_le_of_deriv_le hβ hfβ hfnβ hf hκ hwp) hg.le
      _ = κ * β * g := by ring
  have hint_eq : τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N) =
      ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-((τ - θ) • L)) *ᵥ N := by
    have hdu := (duhamelMonomialIntegral_eq (-L) 0 τ N).symm
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, zero_add,
      pow_one] at hdu
    rw [show -τ • L = τ • (-L) by rw [smul_neg, neg_smul], hdu]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [smul_neg]
  have hnorm_int : discLinfNorm (τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)) ≤
      ∫ θ in (0 : ℝ)..τ, Real.exp (-((τ - θ) * (κ * g))) * (κ * β * g) := by
    rw [hint_eq, discLinfNorm_def]
    refine (intervalIntegral.norm_integral_le_integral_norm hτ).trans ?_
    have hexp_cont : Continuous fun θ : ℝ ↦ NormedSpace.exp (-((τ - θ) • L)) *ᵥ N := by
      open scoped Matrix.Norms.Operator in
      have hA : Continuous fun θ : ℝ ↦ NormedSpace.exp ((θ - τ) • L) :=
        (differentiable_exp_smul_const ℝ L).continuous.comp (continuous_id.sub continuous_const)
      have hAe : (fun θ : ℝ ↦ NormedSpace.exp (-((τ - θ) • L)) *ᵥ N) =
          fun θ : ℝ ↦ NormedSpace.exp ((θ - τ) • L) *ᵥ N := by
        funext θ; congr 2; rw [← neg_smul, neg_sub]
      rw [hAe]
      exact continuous_pi fun i ↦
        continuous_finsetSum _ fun j _ ↦ (hA.matrix_elem i j).mul continuous_const
    refine intervalIntegral.integral_mono_on hτ (hexp_cont.norm.intervalIntegrable 0 τ)
      (Continuous.intervalIntegrable (by fun_prop) 0 τ) fun θ hθ ↦ ?_
    change discLinfNorm (NormedSpace.exp (-((τ - θ) • L)) *ᵥ N) ≤
      Real.exp (-((τ - θ) * (κ * g))) * (κ * β * g)
    have hτθ : 0 ≤ τ - θ := sub_nonneg.mpr hθ.2
    rw [← neg_smul, hL_split (τ - θ)]
    refine (discLinfNorm_exp_laplacian_sub_mulVec_le M h
      (mul_nonneg hτθ (sq_nonneg ε)) ((τ - θ) * (κ * g)) N).trans ?_
    exact mul_le_mul_of_nonneg_left hN_bd (Real.exp_pos _).le
  have hint_val : (∫ θ in (0 : ℝ)..τ, Real.exp (-((τ - θ) * (κ * g))) * (κ * β * g)) =
      β - Real.exp (-(τ * (κ * g))) * β := by
    let F_int : ℝ → ℝ := fun θ ↦ β * Real.exp (-((τ - θ) * (κ * g)))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt F_int (Real.exp (-((τ - θ) * (κ * g))) * (κ * β * g)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ τ - t) (-1) θ := by
        have hid : HasDerivAt (fun t : ℝ ↦ t) 1 θ := hasDerivAt_id θ
        have ht := (hasDerivAt_const θ τ).fun_sub hid
        simpa only [zero_sub] using ht
      have harg : HasDerivAt (fun t : ℝ ↦ -((τ - t) * (κ * g))) (κ * g) θ := by
        have h2 := (h1.mul_const (κ * g)).neg
        refine h2.congr_deriv ?_; ring
      have hexp := ((Real.hasDerivAt_exp _).comp θ harg).const_mul β
      exact hexp.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)
    have h0 : F_int τ - F_int 0 = β - Real.exp (-(τ * (κ * g))) * β := by
      dsimp only [F_int]
      rw [sub_self, zero_mul, neg_zero, Real.exp_zero, mul_one, sub_zero, mul_comm β]
    exact hftc.trans h0
  have hsum := (discLinfNorm_add_le _ _).trans (add_le_add hu_bd (hnorm_int.trans_eq hint_val))
  linarith

/-- Unified one-step $L^2$ increment estimate for exponential-integrator steps. -/
theorem ei_step_discL2Norm_sub_le {h ε κ τ β g G_upper : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hτ : 0 ≤ τ) (hg : 0 < g) (hgU : g ≤ G_upper)
    (hf : ContDiff ℝ 1 f) (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {u w : ZMod M × ZMod M → ℝ} (hu : discLinfNorm u ≤ β) (hw : discLinfNorm w ≤ β) :
    let L := gsavLinearOp M h ε κ g
    let N : ZMod M × ZMod M → ℝ := fun p ↦ g * (f (w p) + κ * w p)
    let M_h := G_upper * κ + 8 * ε ^ 2 / h ^ 2
    discL2Norm h ((NormedSpace.exp (-τ • L) *ᵥ u +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)) - u) ≤
      τ * β * ((M : ℝ) * h) * (M_h + G_upper * κ) := by
  intro L N M_h
  have hκ_nn : 0 ≤ κ := (c0NormOn_nonneg hβ.le (deriv f)).trans hκ
  have hL_psd : L.PosSemidef := posSemidef_gsavLinearOp M (mul_nonneg hκ_nn hg.le)
  have hMh_nn : 0 ≤ M_h := by
    have hG_nn : 0 ≤ G_upper := hg.le.trans hgU
    dsimp only [M_h]
    positivity
  have hspec : ∀ μ ∈ spectrum ℝ L, μ ≤ M_h := fun μ hμ ↦ by
    have hbd := (spectrum_gsavLinearOp_bounds M h ε κ g μ hμ).2
    have h1 : κ * g ≤ G_upper * κ := by
      rw [mul_comm κ g]; exact mul_le_mul_of_nonneg_right hgU hκ_nn
    dsimp only [M_h]; linarith
  have hdiff : (NormedSpace.exp (-τ • L) *ᵥ u +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)) - u =
      (NormedSpace.exp (-τ • L) - 1) *ᵥ u +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [hdiff]
  have h1 : discL2Norm h ((NormedSpace.exp (-τ • L) - 1) *ᵥ u) ≤
      (τ * M_h) * (β * ((M : ℝ) * h)) := by
    have hmul := discL2Norm_mulVec_le_l2OpNorm h (NormedSpace.exp (-τ • L) - 1) u
    have hop : (open scoped Matrix.Norms.L2Operator in ‖NormedSpace.exp (-τ • L) - 1‖) ≤
        τ * M_h := l2_opNorm_exp_neg_smul_sub_one_le hL_psd hMh_nn hspec hτ
    have hu2 : discL2Norm h u ≤ β * ((M : ℝ) * h) :=
      (discL2Norm_le_discLinfNorm_mul hh.le u).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))
    exact hmul.trans (mul_le_mul hop hu2 (discL2Norm_nonneg h u) (mul_nonneg hτ hMh_nn))
  have h2 : discL2Norm h (τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)) ≤
      τ * (G_upper * κ * β * ((M : ℝ) * h)) := by
    rw [discL2Norm_smul, abs_of_nonneg hτ]
    refine mul_le_mul_of_nonneg_left ?_ hτ
    have hmul := discL2Norm_mulVec_le_l2OpNorm h (NumericalAnalysis.phiSeries 1 (-τ • L)) N
    have hop : (open scoped Matrix.Norms.L2Operator in
        ‖NumericalAnalysis.phiSeries 1 (-τ • L)‖) ≤ 1 :=
      l2_opNorm_phiSeries_one_neg_smul_le_one hL_psd hτ
    have hN_inf : discLinfNorm N ≤ G_upper * κ * β := by
      rw [discLinfNorm_le_iff (mul_nonneg (mul_nonneg (hg.le.trans hgU) hκ_nn) hβ.le)]
      intro p
      have hwp : w p ∈ Set.Icc (-β) β := abs_le.mp ((abs_apply_le_discLinfNorm w p).trans hw)
      dsimp only [N]
      rw [abs_mul, abs_of_pos hg]
      calc g * |f (w p) + κ * w p|
          ≤ g * (κ * β) := mul_le_mul_of_nonneg_left
            (abs_add_mul_le_of_deriv_le hβ hfβ hfnβ hf hκ hwp) hg.le
        _ ≤ G_upper * (κ * β) := mul_le_mul_of_nonneg_right hgU (mul_nonneg hκ_nn hβ.le)
        _ = G_upper * κ * β := by ring
    have hN2 : discL2Norm h N ≤ G_upper * κ * β * ((M : ℝ) * h) :=
      (discL2Norm_le_discLinfNorm_mul hh.le N).trans
        (mul_le_mul_of_nonneg_right hN_inf (by positivity))
    calc discL2Norm h (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)
        ≤ 1 * discL2Norm h N := hmul.trans (mul_le_mul_of_nonneg_right hop (discL2Norm_nonneg h N))
      _ = discL2Norm h N := one_mul _
      _ ≤ G_upper * κ * β * ((M : ℝ) * h) := hN2
  calc discL2Norm h ((NormedSpace.exp (-τ • L) - 1) *ᵥ u +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N))
      ≤ discL2Norm h ((NormedSpace.exp (-τ • L) - 1) *ᵥ u) +
        discL2Norm h (τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)) :=
        discL2Norm_add_le h _ _
    _ ≤ (τ * M_h) * (β * ((M : ℝ) * h)) + τ * (G_upper * κ * β * ((M : ℝ) * h)) :=
        add_le_add h1 h2
    _ = τ * β * ((M : ℝ) * h) * (M_h + G_upper * κ) := by ring

end SharedHelpers

/-! ### 4. Uniform Constants for Feedback-Factor Bounds (Corollaries 3.5 and 3.11) -/

section UniformBounds

variable {M : ℕ}

/-- Explicit $L^\infty$-ball bulk-energy bound $C_* = C^* = h^2 M^2 \|F\|_{C[-\beta,\beta]}$. -/
noncomputable def bulkEnergyBound (M : ℕ) (h β : ℝ) (F : ℝ → ℝ) : ℝ :=
  h ^ 2 * (M : ℝ) ^ 2 * c0NormOn β F

theorem bulkEnergyBound_def (M : ℕ) (h β : ℝ) (F : ℝ → ℝ) :
    bulkEnergyBound M h β F = h ^ 2 * (M : ℝ) ^ 2 * c0NormOn β F := rfl

theorem bulkEnergyBound_nonneg (M : ℕ) (h : ℝ) {β : ℝ} (hβ : 0 ≤ β) (F : ℝ → ℝ) :
    0 ≤ bulkEnergyBound M h β F := by
  rw [bulkEnergyBound_def]
  exact mul_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg _)) (c0NormOn_nonneg hβ F)

variable [NeZero M]

/-- Uniform bulk-energy bound $|E_{1h}(v)| \le C_*$ on the $L^\infty$-ball $\|v\|_\infty \le \beta$.
-/
theorem abs_bulkEnergy_le_bulkEnergyBound (h : ℝ) {β : ℝ} {F : ℝ → ℝ}
    (hF : Continuous F) {v : ZMod M × ZMod M → ℝ} (hv : discLinfNorm v ≤ β) :
    |bulkEnergy h F v| ≤ bulkEnergyBound M h β F := by
  rw [bulkEnergy_eq_sum, bulkEnergyBound_def, abs_mul, abs_of_nonneg (sq_nonneg h)]
  calc h ^ 2 * |∑ p : ZMod M × ZMod M, F (v p)|
      ≤ h ^ 2 * ∑ p : ZMod M × ZMod M, |F (v p)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg h)
    _ ≤ h ^ 2 * ∑ _p : ZMod M × ZMod M, c0NormOn β F := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg h)
        exact abs_le_c0NormOn hF.continuousOn (abs_le.mp ((abs_apply_le_discLinfNorm v p).trans hv))
    _ = h ^ 2 * (M : ℝ) ^ 2 * c0NormOn β F := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast; ring

/-- Uniform $\tau$-independent upper bound $G^* = \sigma(E_h(u_{\mathrm{init}})) / \sigma(-C_*)$
on the GSAV feedback factor $g$. -/
noncomputable def gsavGUpper (h ε β : ℝ) (F σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) : ℝ :=
  σ (discEnergy h ε F uInit) / σ (-bulkEnergyBound M h β F)

theorem gsavGUpper_def (h ε β : ℝ) (F σ : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) :
    gsavGUpper h ε β F σ uInit = σ (discEnergy h ε F uInit) / σ (-bulkEnergyBound M h β F) := rfl

theorem gsavGUpper_pos (h ε β : ℝ) (F : ℝ → ℝ) {σ : ℝ → ℝ} (hσ : ∀ x : ℝ, 0 < σ x)
    (uInit : ZMod M × ZMod M → ℝ) : 0 < gsavGUpper h ε β F σ uInit := by
  rw [gsavGUpper_def]
  exact div_pos (hσ _) (hσ _)

/-- Uniform $\tau$-independent upper bound $M_h = G^* \kappa + 8\varepsilon^2 / h^2$ on
$\rho(L_\kappa)$. -/
noncomputable def gsavMh (h ε β κ : ℝ) (F σ : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) : ℝ :=
  gsavGUpper h ε β F σ uInit * κ + 8 * ε ^ 2 / h ^ 2

theorem gsavMh_def (h ε β κ : ℝ) (F σ : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) :
    gsavMh h ε β κ F σ uInit = gsavGUpper h ε β F σ uInit * κ + 8 * ε ^ 2 / h ^ 2 := rfl

theorem gsavMh_pos (h ε β : ℝ) {κ : ℝ} (hκ : 0 < κ) (F : ℝ → ℝ) {σ : ℝ → ℝ}
    (hσ : ∀ x : ℝ, 0 < σ x) (uInit : ZMod M × ZMod M → ℝ) :
    0 < gsavMh h ε β κ F σ uInit := by
  rw [gsavMh_def]
  have h1 : 0 < gsavGUpper h ε β F σ uInit * κ := mul_pos (gsavGUpper_pos h ε β F hσ uInit) hκ
  have h2 : 0 ≤ 8 * ε ^ 2 / h ^ 2 := by positivity
  linarith

/-- Feedback-factor upper bound $g(v, r) \le G^*$ whenever $\|v\|_\infty \le \beta$ and
$r \le E_h(u_{\mathrm{init}})$. -/
theorem gsavFactor_le_gsavGUpper {h ε β : ℝ} {F σ : ℝ → ℝ}
    (hσ : IsGSAVSigma σ) (hF : Continuous F)
    {uInit v : ZMod M × ZMod M → ℝ} {r : ℝ}
    (hv : discLinfNorm v ≤ β) (hr : r ≤ discEnergy h ε F uInit) :
    gsavFactor h F σ v r ≤ gsavGUpper h ε β F σ uInit := by
  rw [gsavFactor_def, gsavGUpper_def]
  have hbulk := (abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF hv)).1
  have hden_pos : 0 < σ (-bulkEnergyBound M h β F) := hσ.pos _
  have hden_le : σ (-bulkEnergyBound M h β F) ≤ σ (bulkEnergy h F v) := hσ.monotone hbulk
  have hnum_le : σ r ≤ σ (discEnergy h ε F uInit) := hσ.monotone hr
  exact div_le_div₀ (hσ.pos _).le hnum_le hden_pos hden_le

/-- Uniform $\tau$-independent lower bound $S_*$ on the GSAV-EI1 auxiliary variable $s^n$. -/
noncomputable def gsavEI1SLower (h ε β κ T : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) : ℝ :=
  -bulkEnergyBound M h β F -
    gsavGUpper h ε β F σ uInit * c0NormOn β f * β * ((M : ℝ) * h) ^ 2 *
      (gsavMh h ε β κ F σ uInit + gsavGUpper h ε β F σ uInit * κ) * T

theorem gsavEI1SLower_def (h ε β κ T : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) :
    gsavEI1SLower h ε β κ T F f σ uInit =
      -bulkEnergyBound M h β F -
        gsavGUpper h ε β F σ uInit * c0NormOn β f * β * ((M : ℝ) * h) ^ 2 *
          (gsavMh h ε β κ F σ uInit + gsavGUpper h ε β F σ uInit * κ) * T := rfl

/-- Uniform $\tau$-independent lower bound $G_* = \sigma(S_*) / \sigma(C^*)$ on $g(u^n, s^n)$
for GSAV-EI1. -/
noncomputable def gsavEI1GLower (h ε β κ T : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) : ℝ :=
  σ (gsavEI1SLower h ε β κ T F f σ uInit) / σ (bulkEnergyBound M h β F)

theorem gsavEI1GLower_def (h ε β κ T : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) :
    gsavEI1GLower h ε β κ T F f σ uInit =
      σ (gsavEI1SLower h ε β κ T F f σ uInit) / σ (bulkEnergyBound M h β F) := rfl

theorem gsavEI1GLower_pos (h ε β κ T : ℝ) (F f : ℝ → ℝ) {σ : ℝ → ℝ}
    (hσ : ∀ x : ℝ, 0 < σ x) (uInit : ZMod M × ZMod M → ℝ) :
    0 < gsavEI1GLower h ε β κ T F f σ uInit := by
  rw [gsavEI1GLower_def]; exact div_pos (hσ _) (hσ _)

/-- Uniform $\tau$-independent lower bound $\widehat{S}_*$ on the GSAV-EI2 auxiliary variables
$s^n$, $\widetilde{s}^{n+1}$, and $\widetilde{s}^{n+1/2}$. -/
noncomputable def gsavEI2SLower (h ε β κ T : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) : ℝ :=
  -bulkEnergyBound M h β F -
    2 * gsavGUpper h ε β F σ uInit * c0NormOn β f * β * ((M : ℝ) * h) ^ 2 *
      (gsavMh h ε β κ F σ uInit + gsavGUpper h ε β F σ uInit * κ) * T -
    gsavGUpper h ε β F σ uInit * κ * β ^ 2 * ((M : ℝ) * h) ^ 2 *
      (gsavMh h ε β κ F σ uInit + gsavGUpper h ε β F σ uInit * κ) ^ 2 * T ^ 2

theorem gsavEI2SLower_def (h ε β κ T : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) :
    gsavEI2SLower h ε β κ T F f σ uInit =
      -bulkEnergyBound M h β F -
        2 * gsavGUpper h ε β F σ uInit * c0NormOn β f * β * ((M : ℝ) * h) ^ 2 *
          (gsavMh h ε β κ F σ uInit + gsavGUpper h ε β F σ uInit * κ) * T -
        gsavGUpper h ε β F σ uInit * κ * β ^ 2 * ((M : ℝ) * h) ^ 2 *
          (gsavMh h ε β κ F σ uInit + gsavGUpper h ε β F σ uInit * κ) ^ 2 * T ^ 2 := rfl

/-- Uniform $\tau$-independent lower bound $\widehat{G}_* = \sigma(\widehat{S}_*) / \sigma(C^*)$
on $g(u^n, s^n)$ and $g(\widetilde{u}^{n+1/2}, \widetilde{s}^{n+1/2})$ for GSAV-EI2. -/
noncomputable def gsavEI2GLower (h ε β κ T : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) : ℝ :=
  σ (gsavEI2SLower h ε β κ T F f σ uInit) / σ (bulkEnergyBound M h β F)

theorem gsavEI2GLower_def (h ε β κ T : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) :
    gsavEI2GLower h ε β κ T F f σ uInit =
      σ (gsavEI2SLower h ε β κ T F f σ uInit) / σ (bulkEnergyBound M h β F) := rfl

theorem gsavEI2GLower_pos (h ε β κ T : ℝ) (F f : ℝ → ℝ) {σ : ℝ → ℝ}
    (hσ : ∀ x : ℝ, 0 < σ x) (uInit : ZMod M × ZMod M → ℝ) :
    0 < gsavEI2GLower h ε β κ T F f σ uInit := by
  rw [gsavEI2GLower_def]; exact div_pos (hσ _) (hσ _)

/-- Feedback-factor lower bound $\sigma(S_{\mathrm{low}}) / \sigma(C^*) \le g(v, r)$ whenever
$\|v\|_\infty \le \beta$ and $S_{\mathrm{low}} \le r$. -/
theorem gsavFactor_ge_of_s_ge {h β S_low : ℝ} {F σ : ℝ → ℝ}
    (hσ : IsGSAVSigma σ) (hF : Continuous F)
    {v : ZMod M × ZMod M → ℝ} {r : ℝ} (hv : discLinfNorm v ≤ β) (hr : S_low ≤ r) :
    σ S_low / σ (bulkEnergyBound M h β F) ≤ gsavFactor h F σ v r := by
  rw [gsavFactor_def]
  have hbulk := (abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF hv)).2
  exact div_le_div₀ (hσ.pos _).le (hσ.monotone hr) (hσ.pos _) (hσ.monotone hbulk)

end UniformBounds

end Papers.arxiv_2203_04532
