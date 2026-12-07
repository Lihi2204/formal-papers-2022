module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, "Maximum principle for
   time-fractional parabolic equations with a reaction coefficient of arbitrary sign",
   arXiv:2202.10220, https://arxiv.org/abs/2202.10220. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
public import TauCeti.Analysis.Sobolev.W1p.Truncation
public import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Definitions and Carriers for Time-Fractional Parabolic Equations (`arXiv:2202.10220v2`)

This module defines the shared mathematical objects and operators for Natalia Kopteva,
*Maximum principle for time-fractional parabolic equations with a reaction coefficient of
arbitrary sign* (`arXiv:2202.10220v2`):

1. **Caputo time derivative (`caputoTimeDeriv`)**: $D_t^\alpha v(t)$ of order $\alpha \in (0, 1)$
   with basepoint $0$, defined via the canonical `MeasureTheory.caputoDeriv α 0 v t`.
2. **Admissible time-regularity class (`IsCaputoAdmissible`)**: functions
   $v \in C[0, T] \cap W^{1, \infty}(\epsilon, t)$ for all $0 < \epsilon < t \le T$ whose
   Caputo integral is Lebesgue integrable on $(0, t)$ for each $t \in (0, T]$.
3. **Exponential rescaling (`expRescale`)**: $\hat v(t) := e^{-\mu t} v(t)$ and its inverse
   $v(t) = e^{\mu t} \hat v(t)$.
4. **Luchko--Kopteva fractional kernels (`luchkoLambda`, `luchkoLambdaInfty`, `luchkoOmega`,
   `luchkoTildeLambdaInfty`)**: the integral quantities $\Lambda(t)$,
   $\Lambda_\infty = \Gamma(1 - \alpha) \mu^\alpha$, $\omega(t)$, and
   $\widetilde\Lambda_\infty(t)$ appearing in Section 2.
5. **Strong and weak spatial second-order elliptic operators (`strongEllipticOp`,
   `IsEllipticDriftBounded`, `IsWeakBoundaryNonpos`, `IsWeakParabolicSubsolution`)**:
   the spatial operator
   $\mathcal{L}(t) u = -\sum_{i,j=1}^d \partial_{x_i}(a_{ij}(x,t)\partial_{x_j} u)
   + \sum_{i=1}^d b_i(x,t)\partial_{x_i} u$ for classical $C^2(\Omega)$ functions and for weak
   solutions in $H^1(\Omega) = W^{1,2}(\Omega)$ via `TauCeti.PDE.energyFormH1`.

## Main declarations

* `Papers.arxiv_2202_10220.caputoTimeDeriv`: Caputo fractional derivative $D_t^\alpha v(t)$.
* `Papers.arxiv_2202_10220.IsCaputoAdmissible`: the regularity class
  $C[0, T] \cap \bigcap_{0 < \epsilon < t \le T} W^{1, \infty}(\epsilon, t)$ with Caputo
  integrability.
* `Papers.arxiv_2202.10220.expRescale`: the substitution $\hat v(t) = e^{-\mu t} v(t)$.
* `Papers.arxiv_2202.10220.luchkoLambda`:
  $\Lambda(t) = \int_0^t \alpha s^{-\alpha - 1}(1 - e^{-\mu s})\,ds$.
* `Papers.arxiv_2202.10220.luchkoLambdaInfty`:
  $\Lambda_\infty = \Gamma(1 - \alpha)\mu^\alpha$.
* `Papers.arxiv_2202.10220.luchkoOmega`:
  $\omega(t) = \int_t^\infty \alpha s^{-\alpha - 1} e^{-\mu s}\,ds$.
* `Papers.arxiv_2202.10220.luchkoOmegaKernel`:
  $\partial_s \omega(t - s) = \alpha (t - s)^{-\alpha - 1} e^{-\mu (t - s)}$.
* `Papers.arxiv_2202.10220.luchkoTildeLambdaInfty`:
  $\widetilde\Lambda_\infty(t) = t^{-\alpha} e^{-\mu t} - \omega(t)$.
* `Papers.arxiv_2202.10220.strongEllipticOp`: the spatial elliptic operator $\mathcal{L}(t)$ on
  $\Omega \subset \mathbb{R}^d$.
* `Papers.arxiv_2202.10220.IsEllipticDriftBounded`: the weak-solution coefficient condition
  $C_{\mathcal{L}} = \sup_{\Omega \times (0, T)} \frac{\sum_i b_i^2}{4 \lambda_a} < \infty$.
* `Papers.arxiv_2202.10220.IsWeakBoundaryNonpos`: the weak boundary condition
  $w \le 0$ on $\partial\Omega$, i.e., $w^+ \in H^1_0(\Omega)$.

## Source correspondence

* Equation (1.1) (`main.tex:302-310`)
* Equation (1.2) (`main.tex:319-322`)
* Equation (1.3) (`main.tex:328-333`)
* Equation (2.4) (`main.tex:417-421`)
* Equation (2.6) (`main.tex:432-435`)
* Equation (3.1) (`main.tex:527-533`)
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10220

open MeasureTheory Set Filter Topology TopologicalSpace RealInnerProductSpace TauCeti TauCeti.PDE
open scoped NNReal

/-! ### 1. Caputo Time Derivative and Regularity Class -/

/-- The Caputo fractional time derivative $D_t^\alpha v(t)$ of order $\alpha \in (0, 1)$ with
initial time $0$, defined by
$D_t^\alpha v(t) = \frac{1}{\Gamma(1 - \alpha)} \int_0^t (t - s)^{-\alpha} v'(s)\,ds$ via the
canonical `MeasureTheory.caputoDeriv α 0 v t`. -/
def caputoTimeDeriv (α : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  caputoDeriv α 0 v t

theorem caputoTimeDeriv_def (α : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv α v t = caputoDeriv α 0 v t := by
  rfl

theorem caputoTimeDeriv_eq_riemannLiouvilleIntegral (α : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv α v t = riemannLiouvilleIntegral (1 - α) 0 (deriv v) t := by
  rw [caputoTimeDeriv_def, caputoDeriv_def]

theorem caputoTimeDeriv_eq_setIntegral (α : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv α v t =
      ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv v s := by
  rw [caputoTimeDeriv_eq_riemannLiouvilleIntegral, riemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [show 1 - α - 1 = -α by ring, smul_eq_mul]

theorem gamma_mul_caputoTimeDeriv {α : ℝ} (hα1 : α < 1) (v : ℝ → ℝ) (t : ℝ) :
    Real.Gamma (1 - α) * caputoTimeDeriv α v t =
      ∫ s in Ioo 0 t, (t - s) ^ (-α) * deriv v s := by
  have hG : (Real.Gamma (1 - α)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [caputoTimeDeriv_eq_setIntegral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  field_simp [hG]

@[simp]
theorem caputoTimeDeriv_const (α c t : ℝ) :
    caputoTimeDeriv α (fun _ ↦ c) t = 0 := by
  rw [caputoTimeDeriv_def, caputoDeriv_const]

@[simp]
theorem caputoTimeDeriv_zero (α t : ℝ) :
    caputoTimeDeriv α (0 : ℝ → ℝ) t = 0 :=
  caputoTimeDeriv_const α 0 t

theorem caputoTimeDeriv_of_nonpos (α : ℝ) (v : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    caputoTimeDeriv α v t = 0 := by
  rw [caputoTimeDeriv_eq_riemannLiouvilleIntegral, riemannLiouvilleIntegral_of_le ht]

/-- A function $v : \mathbb{R} \to \mathbb{R}$ belongs to the paper's time-regularity class on
$[0, T]$ for fractional order $\alpha \in (0, 1)$ when:
1. $v \in C[0, T]$ (`ContinuousOn v (Icc 0 T)`),
2. $v \in W^{1, \infty}(\epsilon, t)$ for all $0 < \epsilon < t \le T$
   (`∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K v (Icc ε t)`), and
3. the Caputo integral $\int_0^t (t - s)^{-\alpha} v'(s)\,ds$ is Lebesgue integrable on $(0, t)$
   for every $t \in (0, T]$ (`RiemannLiouvilleIntegrable (1 - α) 0 (deriv v) t`). -/
structure IsCaputoAdmissible (α T : ℝ) (v : ℝ → ℝ) : Prop where
  /-- Continuity of $v$ on $[0, T]$. -/
  continuousOn_Icc : ContinuousOn v (Icc 0 T)
  /-- Lipschitz ($W^{1, \infty}$) regularity on every compact subinterval $[\epsilon, t] \subset
  (0, T]$. -/
  lipschitzOnWith_Icc :
    ∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K v (Icc ε t)
  /-- Lebesgue integrability of the Caputo fractional derivative integrand on $(0, t)$ for all
  $t \in (0, T]$. -/
  riemannLiouvilleIntegrable :
    ∀ ⦃t : ℝ⦄, t ∈ Ioc 0 T → RiemannLiouvilleIntegrable (1 - α) 0 (deriv v) t

theorem isCaputoAdmissible_iff (α T : ℝ) (v : ℝ → ℝ) :
    IsCaputoAdmissible α T v ↔
      ContinuousOn v (Icc 0 T) ∧
      (∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K v (Icc ε t)) ∧
      (∀ ⦃t : ℝ⦄, t ∈ Ioc 0 T → RiemannLiouvilleIntegrable (1 - α) 0 (deriv v) t) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem IsCaputoAdmissible.mono_time {α T₁ T₂ : ℝ} {v : ℝ → ℝ}
    (hv : IsCaputoAdmissible α T₂ v) (hT : T₁ ≤ T₂) :
    IsCaputoAdmissible α T₁ v where
  continuousOn_Icc := hv.continuousOn_Icc.mono (Icc_subset_Icc_right hT)
  lipschitzOnWith_Icc _ _ hε hεt ht := hv.lipschitzOnWith_Icc hε hεt (ht.trans hT)
  riemannLiouvilleIntegrable _ ht := hv.riemannLiouvilleIntegrable ⟨ht.1, ht.2.trans hT⟩

theorem isCaputoAdmissible_const (α T c : ℝ) :
    IsCaputoAdmissible α T (fun _ ↦ c) where
  continuousOn_Icc := continuousOn_const
  lipschitzOnWith_Icc _ _ _ _ _ := ⟨0, LipschitzWith.const' c |>.lipschitzOnWith⟩
  riemannLiouvilleIntegrable t _ := by
    have hderiv : deriv (fun _ : ℝ ↦ c) = 0 := by ext s; exact deriv_const s c
    rw [hderiv]
    exact riemannLiouvilleIntegrable_zero (1 - α) 0 t

theorem IsCaputoAdmissible.integrableOn_caputoKernel {α T : ℝ} {v : ℝ → ℝ}
    (hα1 : α < 1) (hv : IsCaputoAdmissible α T v) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntegrableOn (fun s ↦ (t - s) ^ (-α) * deriv v s) (Ioo 0 t) := by
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hint : IntegrableOn
      (fun s ↦ Real.Gamma (1 - α) * (((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv v s))
      (Ioo 0 t) :=
    (riemannLiouvilleIntegrable_iff.mp (hv.riemannLiouvilleIntegrable ht)).const_mul
      (Real.Gamma (1 - α))
  refine hint.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [show 1 - α - 1 = -α by ring, smul_eq_mul]
  field_simp [hG]

/-! ### 2. Exponential Rescaling $\hat v(t) = e^{-\mu t} v(t)$ -/

/-- The exponentially rescaled function $\hat v(t) := e^{-\mu t} v(t)$ used throughout the paper
to absorb an arbitrarily-signed reaction coefficient $c(x, t) \ge -\lambda$. -/
def expRescale (μ : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-μ * t) * v t

theorem expRescale_def (μ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expRescale μ v t = Real.exp (-μ * t) * v t := by
  rfl

theorem expRescale_apply (μ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expRescale μ v t = Real.exp (-μ * t) * v t := by
  rfl

@[simp]
theorem expRescale_zero_left (v : ℝ → ℝ) (t : ℝ) :
    expRescale 0 v t = v t := by
  simp [expRescale]

@[simp]
theorem expRescale_at_zero (μ : ℝ) (v : ℝ → ℝ) :
    expRescale μ v 0 = v 0 := by
  simp [expRescale]

@[simp]
theorem exp_mul_expRescale (μ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    Real.exp (μ * t) * expRescale μ v t = v t := by
  rw [expRescale_apply, ← mul_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring,
    Real.exp_zero, one_mul]

theorem expRescale_pos_iff {μ : ℝ} {v : ℝ → ℝ} {t : ℝ} :
    0 < expRescale μ v t ↔ 0 < v t :=
  mul_pos_iff_of_pos_left (Real.exp_pos (-μ * t))

theorem expRescale_nonpos_iff {μ : ℝ} {v : ℝ → ℝ} {t : ℝ} :
    expRescale μ v t ≤ 0 ↔ v t ≤ 0 := by
  rw [expRescale_apply]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h (Real.exp_pos (-μ * t)),
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-μ * t)).le h⟩

/-! ### 3. Luchko--Kopteva Fractional Kernels $\Lambda(t), \Lambda_\infty, \omega(t)$ -/

/-- The integral $\Lambda(t) := \int_0^t \alpha s^{-\alpha - 1}(1 - e^{-\mu s})\,ds$ from the proof
of Lemma 2.1 (`main.tex:413-414`). -/
def luchkoLambda (α μ t : ℝ) : ℝ :=
  ∫ s in Ioo 0 t, α * s ^ (-α - 1) * (1 - Real.exp (-μ * s))

theorem luchkoLambda_def (α μ t : ℝ) :
    luchkoLambda α μ t = ∫ s in Ioo 0 t, α * s ^ (-α - 1) * (1 - Real.exp (-μ * s)) := by
  rfl

@[simp]
theorem luchkoLambda_zero_mu (α t : ℝ) :
    luchkoLambda α 0 t = 0 := by
  simp [luchkoLambda_def]

/-- The asymptotic constant $\Lambda_\infty := \Gamma(1 - \alpha)\mu^\alpha$ from Equation (2.6)
(`main.tex:432-435`). -/
def luchkoLambdaInfty (α μ : ℝ) : ℝ :=
  Real.Gamma (1 - α) * μ ^ α

theorem luchkoLambdaInfty_def (α μ : ℝ) :
    luchkoLambdaInfty α μ = Real.Gamma (1 - α) * μ ^ α := by
  rfl

@[simp]
theorem luchkoLambdaInfty_zero_mu {α : ℝ} (hα : 0 < α) :
    luchkoLambdaInfty α 0 = 0 := by
  rw [luchkoLambdaInfty_def, Real.zero_rpow hα.ne', mul_zero]

theorem luchkoLambdaInfty_nonneg {α μ : ℝ} (hα1 : α < 1) (hμ : 0 ≤ μ) :
    0 ≤ luchkoLambdaInfty α μ :=
  mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg hμ α)

/-- The tail kernel $\omega(t) := \int_t^\infty \alpha s^{-\alpha - 1} e^{-\mu s}\,ds$ from
Equation (2.4) (`main.tex:417-421`). -/
def luchkoOmega (α μ t : ℝ) : ℝ :=
  ∫ s in Ioi t, α * s ^ (-α - 1) * Real.exp (-μ * s)

theorem luchkoOmega_def (α μ t : ℝ) :
    luchkoOmega α μ t = ∫ s in Ioi t, α * s ^ (-α - 1) * Real.exp (-μ * s) := by
  rfl

/-- The positive difference kernel
$\partial_s \omega(t - s) = \alpha (t - s)^{-\alpha - 1} e^{-\mu (t - s)}$ appearing in
Equations (2.5) and (2.7) (`main.tex:428, 448`). -/
def luchkoOmegaKernel (α μ t s : ℝ) : ℝ :=
  α * (t - s) ^ (-α - 1) * Real.exp (-μ * (t - s))

theorem luchkoOmegaKernel_def (α μ t s : ℝ) :
    luchkoOmegaKernel α μ t s = α * (t - s) ^ (-α - 1) * Real.exp (-μ * (t - s)) := by
  rfl

@[simp]
theorem luchkoOmegaKernel_apply (α μ t s : ℝ) :
    luchkoOmegaKernel α μ t s = α * (t - s) ^ (-α - 1) * Real.exp (-μ * (t - s)) := by
  rfl

theorem luchkoOmegaKernel_pos {α μ t s : ℝ} (hα : 0 < α) (hst : s < t) :
    0 < luchkoOmegaKernel α μ t s := by
  rw [luchkoOmegaKernel_apply]
  exact mul_pos (mul_pos hα (Real.rpow_pos_of_pos (sub_pos.mpr hst) (-α - 1)))
    (Real.exp_pos (-μ * (t - s)))

/-- The auxiliary function $\widetilde\Lambda_\infty(t) := t^{-\alpha} e^{-\mu t} - \omega(t)$
from Remark 2.4 (`main.tex:507-510`). -/
def luchkoTildeLambdaInfty (α μ t : ℝ) : ℝ :=
  t ^ (-α) * Real.exp (-μ * t) - luchkoOmega α μ t

theorem luchkoTildeLambdaInfty_def (α μ t : ℝ) :
    luchkoTildeLambdaInfty α μ t = t ^ (-α) * Real.exp (-μ * t) - luchkoOmega α μ t := by
  rfl

/-! ### 4. Strong and Weak Spatial Second-Order Elliptic Operators -/

/-- The spatial linear second-order elliptic operator $\mathcal{L}(t)$ in divergence form with
first-order drift from Equation (1.2) (`main.tex:319-321`):
$\mathcal{L}(t) u(x) = -\sum_{i,j=1}^d \partial_{x_i}(a_{ij}(x, t)\partial_{x_j} u)(x)
+ \sum_{i=1}^d b_i(x, t)\partial_{x_i} u(x)$. -/
def strongEllipticOp {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fun y ↦ a y t i j * fderiv ℝ w y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) +
    ∑ i : Fin d, b x t i * fderiv ℝ w x (EuclideanSpace.single i 1)

theorem strongEllipticOp_def {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    strongEllipticOp a b t w x =
      -∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fun y ↦ a y t i j * fderiv ℝ w y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1) +
        ∑ i : Fin d, b x t i * fderiv ℝ w x (EuclideanSpace.single i 1) := by
  rfl

theorem strongEllipticOp_const_mul {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t c : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    strongEllipticOp a b t (fun y ↦ c * w y) x = c * strongEllipticOp a b t w x := by
  rw [strongEllipticOp_def, strongEllipticOp_def]
  have hcw : (fun y ↦ c * w y) = c • w := rfl
  have h1 :
      ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun y ↦ a y t i j * fderiv ℝ (fun z ↦ c * w z) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) =
      c * ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun y ↦ a y t i j * fderiv ℝ w y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun :
        (fun y ↦ a y t i j * fderiv ℝ (fun z ↦ c * w z) y (EuclideanSpace.single j 1)) =
        c • (fun y ↦ a y t i j * fderiv ℝ w y (EuclideanSpace.single j 1)) := by
      ext y
      rw [hcw, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hfun, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  have h2 :
      ∑ i : Fin d, b x t i * fderiv ℝ (fun y ↦ c * w y) x (EuclideanSpace.single i 1) =
      c * ∑ i : Fin d, b x t i * fderiv ℝ w x (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcw, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
    ring
  rw [h1, h2]
  ring

/-- At a critical point $x$ of a $C^2$ function $w$ where the coefficients $a_{ij}(\cdot, t)$ are
differentiable, the divergence-form operator $\mathcal{L}(t) w(x)$ reduces to the principal
non-divergence sum $-\sum_{i,j=1}^d a_{ij}(x, t) \partial_{x_i}\partial_{x_j} w(x)$. -/
theorem strongEllipticOp_eq_neg_sum_mul_fderiv_fderiv_of_fderiv_eq_zero {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) {w : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ContDiffAt ℝ 2 w x)
    (ha : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (hcrit : fderiv ℝ w x = 0) :
    strongEllipticOp a b t w x =
      -∑ i : Fin d, ∑ j : Fin d, a x t i j *
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [strongEllipticOp_def]
  have hdrift : ∑ i : Fin d, b x t i * fderiv ℝ w x (EuclideanSpace.single i 1) = 0 := by
    simp [hcrit]
  rw [hdrift, add_zero, neg_inj]
  have hw1 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hwj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) x :=
    hw1.clm_apply (differentiableAt_const _)
  have hmul :
      fderiv ℝ (fun y ↦ a y t i j * fderiv ℝ w y (EuclideanSpace.single j 1)) x =
        a x t i j • fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) x +
          fderiv ℝ w x (EuclideanSpace.single j 1) • fderiv ℝ (fun y ↦ a y t i j) x :=
    fderiv_mul (ha i j) hwj
  have hval :
      fderiv ℝ (fun y ↦ a y t i j * fderiv ℝ w y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) =
      a x t i j * fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) +
      fderiv ℝ w x (EuclideanSpace.single j 1) *
        fderiv ℝ (fun y ↦ a y t i j) x (EuclideanSpace.single i 1) := by
    rw [hmul]
    simp
  rw [hval, hcrit, zero_apply, zero_mul, add_zero]
  congr 1
  have hclm := fderiv_clm_apply hw1 (differentiableAt_const (EuclideanSpace.single j 1))
  change (fderiv ℝ (fun y ↦ (fderiv ℝ w y) (EuclideanSpace.single j 1)) x)
    (EuclideanSpace.single i 1) = _
  rw [hclm]
  simp

/-- At an interior local maximum $x$ of a $C^2$ function $w$, if the coefficient matrix
$a(x, t)$ has nonnegative quadratic form and $a_{ij}(\cdot, t)$ is differentiable at $x$, then
$\mathcal{L}(t) w(x) \ge 0$ (`main.tex:483-485`). -/
theorem strongEllipticOp_nonneg_of_isLocalMax {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) {w : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ContDiffAt ℝ 2 w x)
    (ha : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (hpos : ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ (a x t).toQuadraticForm' ξ)
    (hmax : IsLocalMax w x) :
    0 ≤ strongEllipticOp a b t w x := by
  rw [strongEllipticOp_eq_neg_sum_mul_fderiv_fderiv_of_fderiv_eq_zero a b t hw ha
    hmax.fderiv_eq_zero, neg_nonneg]
  exact TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax hpos hw hmax

/-- Standing coefficient condition for weak solutions in Section 3 (Equation (3.1),
`main.tex:525-533`): at time $t$, the coefficients $a(\cdot, t), b(\cdot, t)$
define an essentially bounded energy integrand on $\Omega$, and there exists a pointwise minimal
eigenvalue bound $\lambda_a(x) > 0$ such that
$\xi^T a(x, t)\xi \ge \lambda_a(x) \|\xi\|^2$ and $\|b(x, t)\|^2 \le 4 C_{\mathcal{L}} \lambda_a(x)$
almost everywhere on $\Omega$. -/
structure IsEllipticDriftBounded {d : ℕ}
    (mu : Measure (EuclideanSpace ℝ (Fin d)))
    (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C_L : ℝ) : Prop where
  /-- Nonnegativity of the drift-to-ellipticity constant $C_{\mathcal{L}} \ge 0$. -/
  c_nonneg : 0 ≤ C_L
  /-- Essential boundedness of the principal and drift coefficients on $\Omega$. -/
  memLp_energyIntegrand :
    MemLp (fun x ↦ energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict Omega)
  /-- Pointwise ellipticity and drift bound $\|b(x)\|^2 / (4 \lambda_a(x)) \le C_{\mathcal{L}}$
  almost everywhere on $\Omega$. -/
  ae_elliptic_drift :
    ∀ᵐ x ∂mu.restrict Omega, ∃ lam_a : ℝ, 0 < lam_a ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d), lam_a * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) ∧
      ‖b x‖ ^ 2 ≤ 4 * C_L * lam_a

/-- Weak boundary nonpositivity condition $w \le 0$ on $\partial\Omega$ for
$w \in H^1(\Omega) = W^{1, 2}(\Omega)$ (`main.tex:543-545`), defined by
$w^+ \in H^1_0(\Omega)$. -/
def IsWeakBoundaryNonpos {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (w : W1p mu Omega 2) : Prop :=
  W1p.posPart (by norm_num) w ∈ w1p0Submodule mu Omega 2

theorem isWeakBoundaryNonpos_def {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (w : W1p mu Omega 2) :
    IsWeakBoundaryNonpos w ↔ W1p.posPart (by norm_num) w ∈ w1p0Submodule mu Omega 2 := by
  rfl

@[simp]
theorem isWeakBoundaryNonpos_iff {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (w : W1p mu Omega 2) :
    IsWeakBoundaryNonpos w ↔ W1p.posPart (by norm_num) w ∈ w1p0Submodule mu Omega 2 := by
  rfl

/-- If $w \in H^1(\Omega)$ satisfies $w \le 0$ on $\partial\Omega$ (`w^+ ∈ H^1_0(Ω)`), then for
every $M' \ge 0$ the truncated test function $\chi_0 = (w - M')^+$ belongs to $H^1_0(\Omega)$
(`main.tex:587-589`). -/
theorem IsWeakBoundaryNonpos.posPartAbove_mem_w1p0Submodule {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {w : W1p mu Omega 2} (hw : IsWeakBoundaryNonpos w) {M' : ℝ} (hM' : 0 ≤ M') :
    W1p.posPartAbove (by norm_num) hM' w ∈ w1p0Submodule mu Omega 2 := by
  have h0 : W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) w ∈ w1p0Submodule mu Omega 2 := by
    rw [W1p.posPartAbove_zero]
    exact hw
  exact W1p.posPartAbove_mem_w1p0Submodule_of_le (by norm_num) (le_refl 0) hM' h0

/-- The weak spatial bilinear pairing $\langle \mathcal{L}(t) w, \chi \rangle$ on $H^1(\Omega)$,
defined via the canonical `TauCeti.PDE.energyFormH1 (a · t) (b · t) 0 w χ`:
$\int_\Omega (\nabla \chi \cdot (a \nabla w) + (b \cdot \nabla w)\chi)\,d\mu$. -/
def weakEllipticPairing {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (w χ : W1p mu Omega 2) : ℝ :=
  energyFormH1 (fun x ↦ a x t) (fun x ↦ b x t) 0 w χ

theorem weakEllipticPairing_def {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (w χ : W1p mu Omega 2) :
    weakEllipticPairing a b t w χ = energyFormH1 (fun x ↦ a x t) (fun x ↦ b x t) 0 w χ := by
  rfl

@[simp]
theorem weakEllipticPairing_smul_left {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t r : ℝ) (w χ : W1p mu Omega 2) :
    weakEllipticPairing a b t (r • w) χ = r * weakEllipticPairing a b t w χ := by
  rw [weakEllipticPairing_def, weakEllipticPairing_def, energyFormH1_smul_left]

@[simp]
theorem weakEllipticPairing_smul_right {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t r : ℝ) (w χ : W1p mu Omega 2) :
    weakEllipticPairing a b t w (r • χ) = r * weakEllipticPairing a b t w χ := by
  rw [weakEllipticPairing_def, weakEllipticPairing_def, energyFormH1_smul_right]

end Papers.arxiv_2202_10220
