module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Wang and Mehran Mesbahi,
   "To charge in-flight or not: an inquiry into parallel-hybrid electric aircraft configurations
   via optimal control", arXiv:2208.08969 (v1), https://arxiv.org/abs/2208.08969.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2208_08969.PropulsionDynamics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# State-Constrained Augmented Hamiltonian and Closed-Form Three-Arc Integration

Formalizes the state-constrained Pontryagin analysis and closed-form arc integration for the
scaled hybrid-electric aircraft cruise power-allocation problem from Section IV-A and Appendix A of
Wang and Mesbahi (`arXiv:2208.08969v1`):

1. **State constraint & boundary control**: $S(\hat{q}) = \hat{q} - 1 \le 0$,
   $\dot{S} = \dot{\hat{q}}$, and feedback boundary control $\tau_b(\hat{m})$.
2. **Augmented Hamiltonian & Pontryagin structure**: $H = H_1 + \sigma\tau$, bridge
   `augmentedHamiltonian_eq_pontryaginHamiltonian` to `_root_.Dynamics.pontryaginHamiltonian`,
   bang-bang characterizations ($\sigma < 0$ / $\sigma > 0$), Maurer's boundary-singular condition
   $\sigma = 0$ on $(\tau_{\min}, \tau_{\max})$, and `IsMaxBoundaryMinControl`.
3. **Closed-form arc integration & ODE uniqueness**: polynomial trajectories on $[0, \hat{t}_1]$ and
   $[\hat{t}_2, 1]$, tangent solution on $[\hat{t}_1, \hat{t}_2]$ via the zero-derivative $\arctan$
   invariant, rational-tangent form, and conceptual-HEA counterexample to the misprinted Appendix A
   phase constant.

## Main declarations

* `Dynamics.scaledStateConstraint`, `Dynamics.hasDerivWithinAt_scaledStateConstraint`,
  `Dynamics.boundaryArcControl`, `Dynamics.scaledChargeRate_eq_zero_iff_eq_boundaryArcControl`,
  `Dynamics.eq_boundaryArcControl_on_boundaryArc`, `Dynamics.scaledStateConstraint_zero_ne_zero`.
* `Dynamics.switchingFun`, `Dynamics.augmentedHamiltonianBase`, `Dynamics.augmentedHamiltonian`,
  `Dynamics.augmentedHamiltonian_eq_pontryaginHamiltonian`,
  `Dynamics.augmentedHamiltonian_eq_base_add_switching`,
  `Dynamics.isMinOn_augmentedHamiltonian_iff_eq_max_of_switching_neg`,
  `Dynamics.isMinOn_augmentedHamiltonian_iff_eq_min_of_switching_pos`,
  `Dynamics.switchingFun_eq_zero_of_isMinOn_Ioo`, `Dynamics.IsMaxBoundaryMinControl`.
* `Dynamics.maxArcH13`, `Dynamics.maxArcH12`, `Dynamics.maxArcH11`, `Dynamics.maxArcMass`,
  `Dynamics.maxArcCharge`, `Dynamics.maxArc_trajectory_iff`.
* `Dynamics.bndK30`, `Dynamics.bndK31`, `Dynamics.bndK32`, `Dynamics.bndR0`, `Dynamics.bndPhaseC0`,
  `Dynamics.bndArcMass`, `Dynamics.bndF1`, `Dynamics.bndF2`, `Dynamics.bndF3`,
  `Dynamics.isScaledPowerAllocationOn_bndArc_of_sq`, `Dynamics.isScaledPowerAllocationOn_bndArc`,
  `Dynamics.eq_bndArcMass_of_isScaledPowerAllocationOn_of_sq`,
  `Dynamics.eq_bndArcMass_of_isScaledPowerAllocationOn`, `Dynamics.bndArcMass_eq_rational_tan`,
  `Dynamics.exists_phys_printed_bndPhaseC0_ne_initial`.
* `Dynamics.minArcG13`, `Dynamics.minArcG12`, `Dynamics.minArcG11`, `Dynamics.minArcMass`,
  `Dynamics.minArcCharge`, `Dynamics.minArc_trajectory_iff`.

## Source correspondence

Anchored to `arXiv:2208.08969v1`: Section IV-A
and Appendix A.

## Formalization Notes

* Appendix A item 2 prints the boundary-arc battery state as
  $\hat{q}(\hat{t}) = 0$; under $S(\hat{q}) = \hat{q} - 1 \le 0$, $S(\hat{q}) = 0$ corresponds
  to $\hat{q}(\hat{t}) = 1$
  (`scaledStateConstraint_eq_zero_iff`, `scaledStateConstraint_zero_ne_zero`), matching $[z, 1]$ in
  .
* Appendix A item 2 prints
  $C_0 = \frac{-2 \arctan((2 k_{32} m(\hat{t}_1) + k_{31}) / r_0)}{r_0}$; the initial condition
  $\hat{m}(\hat{t}_1) = m_1$ and $\Phi_3$ require $C_0 = \arctan((2 k_{32} m_1 + k_{31}) / r_0)$
  (`bndPhaseC0`), whereas the printed formula fails $\hat{m}(\hat{t}_1) = m_1$
  (`exists_phys_printed_bndPhaseC0_ne_initial`).
-/

@[expose] public section

namespace Papers.arxiv_2208_08969

namespace Dynamics

private lemma eq_on_Icc_of_hasDerivWithinAt_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) : f t = f t₀ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ ↦ by simp) (convex_Icc a b) ht₀ ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

private lemma eq_of_hasDerivWithinAt_eq_on_Icc {a b : ℝ} {f g f' : ℝ → ℝ}
    (ht₀ : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (f' t) (Set.Icc a b) t)
    (h0 : f a = g a) :
    ∀ t ∈ Set.Icc a b, f t = g t := by
  have hzero : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun u ↦ f u - g u) 0 (Set.Icc a b) t :=
    fun t ht ↦ by simpa only [sub_self] using (hf t ht).fun_sub (hg t ht)
  intro t ht
  linarith [eq_on_Icc_of_hasDerivWithinAt_zero hzero (Set.left_mem_Icc.mpr ht₀) ht]

private lemma tan_sub_of_cos_ne_zero {x y : ℝ} (hx : Real.cos x ≠ 0) (hy : Real.cos y ≠ 0) :
    Real.tan (x - y) = (Real.tan x - Real.tan y) / (1 + Real.tan x * Real.tan y) := by
  refine Real.tan_sub' ⟨fun k hk ↦ hx ?_, fun l hl ↦ hy ?_⟩ <;>
    exact Real.cos_eq_zero_iff.mpr ⟨_, by assumption⟩

/-! ### State Constraint, Boundary Arc, and Feedback Boundary Control -/

/-- Scaled upper battery-charge state constraint `S(qHat) = qHat - 1`. -/
def scaledStateConstraint (qHat : ℝ) : ℝ := qHat - 1
theorem scaledStateConstraint_def (qHat : ℝ) : scaledStateConstraint qHat = qHat - 1 := rfl
@[simp, grind =] theorem scaledStateConstraint_apply (qHat : ℝ) :
    scaledStateConstraint qHat = qHat - 1 := rfl

/-- `scaledStateConstraint qHat ≤ 0` holds if and only if `qHat ≤ 1`. -/
theorem scaledStateConstraint_le_zero_iff (qHat : ℝ) :
    scaledStateConstraint qHat ≤ 0 ↔ qHat ≤ 1 := by
  simp only [scaledStateConstraint_apply, sub_nonpos]

/-- `scaledStateConstraint qHat = 0` holds if and only if `qHat = 1`. -/
theorem scaledStateConstraint_eq_zero_iff (qHat : ℝ) :
    scaledStateConstraint qHat = 0 ↔ qHat = 1 := by
  simp only [scaledStateConstraint_apply, sub_eq_zero]

/-- Evaluating `scaledStateConstraint` at `0` yields `-1 ≠ 0`, clarifying the Appendix A prose slip
that printed `qHat = 0` along the active upper state boundary. -/
theorem scaledStateConstraint_zero_ne_zero : scaledStateConstraint 0 ≠ 0 := by
  simp only [scaledStateConstraint_apply, zero_sub, ne_eq, neg_eq_zero, one_ne_zero,
    not_false_eq_true]

/-- Time derivative of the scaled state constraint along `qHat` equals `q'`. -/
theorem hasDerivWithinAt_scaledStateConstraint {qHat : ℝ → ℝ} {q' t : ℝ} {s : Set ℝ}
    (hq : HasDerivWithinAt qHat q' s t) :
    HasDerivWithinAt (fun u ↦ scaledStateConstraint (qHat u)) q' s t := by
  simpa only [scaledStateConstraint_apply] using hq.sub_const 1

/-- Feedback boundary-arc throttle control maintaining `scaledChargeRate = 0` for `k₂₁ ≠ 0`. -/
noncomputable def boundaryArcControl (k₂₁ k₂₀ k₂₂ k₂₃ mHat : ℝ) : ℝ :=
  -(k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat) / k₂₁
theorem boundaryArcControl_def (k₂₁ k₂₀ k₂₂ k₂₃ mHat : ℝ) :
    boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ mHat = -(k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat) / k₂₁ := rfl
@[simp, grind =] theorem boundaryArcControl_apply (k₂₁ k₂₀ k₂₂ k₂₃ mHat : ℝ) :
    boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ mHat = -(k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat) / k₂₁ := rfl

/-- For `k₂₁ ≠ 0`, the scaled charge rate vanishes iff `τ = boundaryArcControl ...`. -/
theorem scaledChargeRate_eq_zero_iff_eq_boundaryArcControl
    {k₂₁ k₂₀ k₂₂ k₂₃ mHat τ : ℝ} (hk₂₁ : k₂₁ ≠ 0) :
    scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ mHat τ = 0 ↔
      τ = boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ mHat := by
  simp only [scaledChargeRate_apply, boundaryArcControl_apply]
  rw [eq_div_iff hk₂₁]; constructor <;> intro h <;> linarith

/-- Along any boundary arc `[t₁, t₂]` (`t₁ < t₂`) with `k₂₁ ≠ 0` and
`scaledStateConstraint (qHat t) = 0`, we have `qHat t = 1` and `τ t = boundaryArcControl ...`. -/
theorem eq_boundaryArcControl_on_boundaryArc
    {t₁ t₂ k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ : ℝ} {mHat qHat τ : ℝ → ℝ}
    (ht : t₁ < t₂) (hk₂₁ : k₂₁ ≠ 0)
    (hdyn : IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat τ)
    (hs : ∀ t ∈ Set.Icc t₁ t₂, scaledStateConstraint (qHat t) = 0) :
    ∀ t ∈ Set.Icc t₁ t₂, qHat t = 1 ∧ τ t = boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc t₁ t₂) := uniqueDiffOn_Icc ht
  intro t htm
  refine ⟨(scaledStateConstraint_eq_zero_iff (qHat t)).mp (hs t htm), ?_⟩
  have hq_dyn := ((isScaledPowerAllocationOn_def (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃
    mHat qHat τ).mp hdyn t htm).2
  have hS_dyn := hasDerivWithinAt_scaledStateConstraint hq_dyn
  have hS_zero : HasDerivWithinAt (fun u ↦ scaledStateConstraint (qHat u)) 0 (Set.Icc t₁ t₂) t :=
    (hasDerivWithinAt_const t (Set.Icc t₁ t₂) 0).congr hs (hs t htm)
  exact (scaledChargeRate_eq_zero_iff_eq_boundaryArcControl hk₂₁).mp
    ((hS_dyn.derivWithin (huniq t htm)).symm.trans (hS_zero.derivWithin (huniq t htm)))

/-! ### Augmented Hamiltonian, Switching Function, and Pontryagin Structure -/

/-- Control-affine switching function `σ = λ₁ * k₁₁ + λ₂ * k₂₁`. -/
def switchingFun (k₁₁ k₂₁ lam₁ lam₂ : ℝ) : ℝ := lam₁ * k₁₁ + lam₂ * k₂₁
theorem switchingFun_def (k₁₁ k₂₁ lam₁ lam₂ : ℝ) :
    switchingFun k₁₁ k₂₁ lam₁ lam₂ = lam₁ * k₁₁ + lam₂ * k₂₁ := rfl
@[simp, grind =] theorem switchingFun_apply (k₁₁ k₂₁ lam₁ lam₂ : ℝ) :
    switchingFun k₁₁ k₂₁ lam₁ lam₂ = lam₁ * k₁₁ + lam₂ * k₂₁ := rfl

/-- Control-independent part `H₁` of the augmented Pontryagin Hamiltonian. -/
def augmentedHamiltonianBase (k₁₀ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η : ℝ) : ℝ :=
  lam₁ * k₁₀ + lam₂ * (k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat) + η * (qHat - 1)
theorem augmentedHamiltonianBase_def (k₁₀ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η : ℝ) :
    augmentedHamiltonianBase k₁₀ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η =
      lam₁ * k₁₀ + lam₂ * (k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat) + η * (qHat - 1) := rfl
@[simp, grind =]
theorem augmentedHamiltonianBase_apply (k₁₀ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η : ℝ) :
    augmentedHamiltonianBase k₁₀ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η =
      lam₁ * k₁₀ + lam₂ * (k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat) + η * (qHat - 1) := rfl

/-- Augmented Pontryagin Hamiltonian `H = λ₁ * mHat' + λ₂ * qHat' + η * S(qHat)`. -/
def augmentedHamiltonian (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ : ℝ) : ℝ :=
  lam₁ * scaledMassRate k₁₁ k₁₀ τ + lam₂ * scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ mHat τ +
    η * scaledStateConstraint qHat
theorem augmentedHamiltonian_def (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ : ℝ) :
    augmentedHamiltonian k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ =
      lam₁ * scaledMassRate k₁₁ k₁₀ τ + lam₂ * scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ mHat τ +
        η * scaledStateConstraint qHat := rfl
@[simp, grind =]
theorem augmentedHamiltonian_apply (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ : ℝ) :
    augmentedHamiltonian k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ =
      lam₁ * (k₁₁ * τ + k₁₀) + lam₂ * (k₂₁ * τ + k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat) +
        η * (qHat - 1) := by
  simp only [augmentedHamiltonian_def, scaledMassRate_apply, scaledChargeRate_apply,
    scaledStateConstraint_apply]

/-- Bridge identifying the scalar augmented Hamiltonian `augmentedHamiltonian` with the normal
Pontryagin Hamiltonian `_root_.Dynamics.pontryaginHamiltonian` on `EuclideanSpace ℝ (Fin 2)`
for state `(mHat, qHat)`, costate `(lam₁, lam₂)`, and state-constraint multiplier `η`. -/
theorem augmentedHamiltonian_eq_pontryaginHamiltonian
    (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ t : ℝ) :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ x u ↦ WithLp.toLp 2
        ![scaledMassRate k₁₁ k₁₀ u, scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ (x 0) u]
    let L : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun _ x _ ↦ η * scaledStateConstraint (x 1)
    augmentedHamiltonian k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ =
      _root_.Dynamics.pontryaginHamiltonian f L t
        (WithLp.toLp 2 ![mHat, qHat]) (WithLp.toLp 2 ![lam₁, lam₂]) τ := by
  dsimp only
  rw [_root_.Dynamics.pontryaginHamiltonian_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, augmentedHamiltonian_def]
  ring

/-- Control-affine decomposition `H = H₁ + σ * τ` of the augmented Hamiltonian. -/
theorem augmentedHamiltonian_eq_base_add_switching
    (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ : ℝ) :
    augmentedHamiltonian k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ =
      augmentedHamiltonianBase k₁₀ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η +
        switchingFun k₁₁ k₂₁ lam₁ lam₂ * τ := by
  simp only [augmentedHamiltonian_apply, augmentedHamiltonianBase_apply, switchingFun_apply]; ring

/-- When `switchingFun < 0` and `τMin ≤ τMax`, `τ ∈ [τMin, τMax]` minimizes the augmented
Hamiltonian over `[τMin, τMax]` iff `τ = τMax`. -/
theorem isMinOn_augmentedHamiltonian_iff_eq_max_of_switching_neg
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τMin τMax τ : ℝ}
    (hτ : τMin ≤ τMax) (hσ : switchingFun k₁₁ k₂₁ lam₁ lam₂ < 0) :
    (τ ∈ Set.Icc τMin τMax ∧
      IsMinOn (fun u ↦ augmentedHamiltonian k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η u)
        (Set.Icc τMin τMax) τ) ↔ τ = τMax := by
  constructor
  · rintro ⟨hmem, hmin⟩
    have hle := hmin (Set.right_mem_Icc.mpr hτ)
    simp only [augmentedHamiltonian_eq_base_add_switching, add_le_add_iff_left] at hle
    exact le_antisymm hmem.2
      (by linarith [nonpos_of_mul_nonneg_right (by rw [mul_sub]; exact sub_nonneg.mpr hle) hσ])
  · rintro rfl; refine ⟨Set.right_mem_Icc.mpr hτ, fun u hu ↦ ?_⟩
    simp only [augmentedHamiltonian_eq_base_add_switching, add_le_add_iff_left]
    exact mul_le_mul_of_nonpos_left hu.2 hσ.le

/-- When `τMin ≤ τMax` and `switchingFun < 0`, `τMax` minimizes the augmented Hamiltonian. -/
theorem isMinOn_augmentedHamiltonian_max_of_switching_neg
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τMin τMax : ℝ}
    (hτ : τMin ≤ τMax) (hσ : switchingFun k₁₁ k₂₁ lam₁ lam₂ < 0) :
    τMax ∈ Set.Icc τMin τMax ∧
      IsMinOn (fun u ↦ augmentedHamiltonian k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η u)
        (Set.Icc τMin τMax) τMax :=
  (isMinOn_augmentedHamiltonian_iff_eq_max_of_switching_neg hτ hσ).mpr rfl

/-- When `0 < switchingFun` and `τMin ≤ τMax`, `τ ∈ [τMin, τMax]` minimizes the augmented
Hamiltonian over `[τMin, τMax]` iff `τ = τMin`. -/
theorem isMinOn_augmentedHamiltonian_iff_eq_min_of_switching_pos
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τMin τMax τ : ℝ}
    (hτ : τMin ≤ τMax) (hσ : 0 < switchingFun k₁₁ k₂₁ lam₁ lam₂) :
    (τ ∈ Set.Icc τMin τMax ∧
      IsMinOn (fun u ↦ augmentedHamiltonian k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η u)
        (Set.Icc τMin τMax) τ) ↔ τ = τMin := by
  constructor
  · rintro ⟨hmem, hmin⟩
    have hle := hmin (Set.left_mem_Icc.mpr hτ)
    simp only [augmentedHamiltonian_eq_base_add_switching, add_le_add_iff_left] at hle
    exact le_antisymm
      (by linarith [nonneg_of_mul_nonneg_right (by rw [mul_sub]; exact sub_nonneg.mpr hle) hσ])
      hmem.1
  · rintro rfl; refine ⟨Set.left_mem_Icc.mpr hτ, fun u hu ↦ ?_⟩
    simp only [augmentedHamiltonian_eq_base_add_switching, add_le_add_iff_left]
    exact mul_le_mul_of_nonneg_left hu.1 hσ.le

/-- When `τMin ≤ τMax` and `0 < switchingFun`, `τMin` minimizes the augmented Hamiltonian. -/
theorem isMinOn_augmentedHamiltonian_min_of_switching_pos
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τMin τMax : ℝ}
    (hτ : τMin ≤ τMax) (hσ : 0 < switchingFun k₁₁ k₂₁ lam₁ lam₂) :
    τMin ∈ Set.Icc τMin τMax ∧
      IsMinOn (fun u ↦ augmentedHamiltonian k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η u)
        (Set.Icc τMin τMax) τMin :=
  (isMinOn_augmentedHamiltonian_iff_eq_min_of_switching_pos hτ hσ).mpr rfl

/-- Maurer's boundary-singular optimality condition: if `τb ∈ (τMin, τMax)` minimizes the augmented
Hamiltonian over `[τMin, τMax]`, then `switchingFun k₁₁ k₂₁ lam₁ lam₂ = 0`. -/
theorem switchingFun_eq_zero_of_isMinOn_Ioo
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τMin τMax τb : ℝ}
    (hτ : τb ∈ Set.Ioo τMin τMax)
    (hmin : IsMinOn (fun τ ↦ augmentedHamiltonian k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat lam₁ lam₂ η τ)
      (Set.Icc τMin τMax) τb) : switchingFun k₁₁ k₂₁ lam₁ lam₂ = 0 := by
  have hle_ord : τMin ≤ τMax := (hτ.1.trans hτ.2).le
  have hmin_le := hmin (Set.left_mem_Icc.mpr hle_ord)
  have hmax_le := hmin (Set.right_mem_Icc.mpr hle_ord)
  simp only [augmentedHamiltonian_eq_base_add_switching, add_le_add_iff_left] at hmin_le hmax_le
  exact le_antisymm
    (nonpos_of_mul_nonneg_left (by rw [mul_sub]; exact sub_nonneg.mpr hmin_le) (sub_neg.mpr hτ.1))
    (nonneg_of_mul_nonneg_left (by rw [mul_sub]; exact sub_nonneg.mpr hmax_le) (sub_pos.mpr hτ.2))

/-- Three-arc max-boundary-min control structure: `τ = τMax` before `t₁`, `τ = τb` on `(t₁, t₂)`,
and `τ = τMin` after `t₂`. -/
def IsMaxBoundaryMinControl (τMin τMax t₁ t₂ : ℝ) (τb τ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Iio t₁, τ t = τMax) ∧ (∀ t ∈ Set.Ioo t₁ t₂, τ t = τb t) ∧
    (∀ t ∈ Set.Ioi t₂, τ t = τMin)

/-- Definitional unfolding of `IsMaxBoundaryMinControl`. -/
theorem isMaxBoundaryMinControl_def (τMin τMax t₁ t₂ : ℝ) (τb τ : ℝ → ℝ) :
    IsMaxBoundaryMinControl τMin τMax t₁ t₂ τb τ =
      ((∀ t ∈ Set.Iio t₁, τ t = τMax) ∧ (∀ t ∈ Set.Ioo t₁ t₂, τ t = τb t) ∧
        (∀ t ∈ Set.Ioi t₂, τ t = τMin)) := rfl
@[simp, grind =] theorem isMaxBoundaryMinControl_iff (τMin τMax t₁ t₂ : ℝ) (τb τ : ℝ → ℝ) :
    IsMaxBoundaryMinControl τMin τMax t₁ t₂ τb τ ↔
      (∀ t ∈ Set.Iio t₁, τ t = τMax) ∧ (∀ t ∈ Set.Ioo t₁ t₂, τ t = τb t) ∧
        (∀ t ∈ Set.Ioi t₂, τ t = τMin) := Iff.rfl

/-- Every boundary function `τb` admits a control `τ` satisfying `IsMaxBoundaryMinControl`. -/
theorem exists_isMaxBoundaryMinControl (τMin τMax t₁ t₂ : ℝ) (ht : t₁ ≤ t₂) (τb : ℝ → ℝ) :
    ∃ τ : ℝ → ℝ, IsMaxBoundaryMinControl τMin τMax t₁ t₂ τb τ := by
  classical
  refine ⟨fun t ↦ if t < t₁ then τMax else if t < t₂ then τb t else τMin, ?_⟩
  refine ⟨fun t (hlt : t < t₁) ↦ ?_, fun t (hmem : t₁ < t ∧ t < t₂) ↦ ?_,
    fun t (hgt : t₂ < t) ↦ ?_⟩ <;> dsimp only <;> split_ifs <;> first | rfl | linarith

/-! ### Closed-Form Integration and ODE Uniqueness on the Three Arcs -/

/-! #### Max Arc `[0, t₁]` (`τ = 1`) -/

/-- Cubic charge coefficient `h₁₃ = (1 / 3) * k₂₂ * (k₁₁ + k₁₀) ^ 2` on the max arc. -/
noncomputable def maxArcH13 (k₁₁ k₁₀ k₂₂ : ℝ) : ℝ := (1 / 3) * k₂₂ * (k₁₁ + k₁₀) ^ 2
/-- Definitional unfolding of `maxArcH13`. -/
theorem maxArcH13_def (k₁₁ k₁₀ k₂₂ : ℝ) :
    maxArcH13 k₁₁ k₁₀ k₂₂ = (1 / 3) * k₂₂ * (k₁₁ + k₁₀) ^ 2 := rfl
@[simp, grind =] theorem maxArcH13_apply (k₁₁ k₁₀ k₂₂ : ℝ) :
    maxArcH13 k₁₁ k₁₀ k₂₂ = 3⁻¹ * k₂₂ * (k₁₁ + k₁₀) ^ 2 := by rw [maxArcH13_def, one_div]

/-- Quadratic charge coefficient `h₁₂ = (k₂₂ * m₀ + (1 / 2) * k₂₃) * (k₁₁ + k₁₀)`. -/
noncomputable def maxArcH12 (k₁₁ k₁₀ k₂₂ k₂₃ m₀ : ℝ) : ℝ :=
  (k₂₂ * m₀ + (1 / 2) * k₂₃) * (k₁₁ + k₁₀)
/-- Definitional unfolding of `maxArcH12`. -/
theorem maxArcH12_def (k₁₁ k₁₀ k₂₂ k₂₃ m₀ : ℝ) :
    maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀ = (k₂₂ * m₀ + (1 / 2) * k₂₃) * (k₁₁ + k₁₀) := rfl
@[simp, grind =] theorem maxArcH12_apply (k₁₁ k₁₀ k₂₂ k₂₃ m₀ : ℝ) :
    maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀ = (k₂₂ * m₀ + 2⁻¹ * k₂₃) * (k₁₁ + k₁₀) := by
  rw [maxArcH12_def, one_div]

/-- Linear charge coefficient `h₁₁ = k₂₁ + k₂₀ + k₂₂ * m₀ ^ 2 + k₂₃ * m₀` on the max arc. -/
def maxArcH11 (k₂₁ k₂₀ k₂₂ k₂₃ m₀ : ℝ) : ℝ := k₂₁ + k₂₀ + k₂₂ * m₀ ^ 2 + k₂₃ * m₀
/-- Definitional unfolding of `maxArcH11`. -/
theorem maxArcH11_def (k₂₁ k₂₀ k₂₂ k₂₃ m₀ : ℝ) :
    maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀ = k₂₁ + k₂₀ + k₂₂ * m₀ ^ 2 + k₂₃ * m₀ := rfl
@[simp, grind =] theorem maxArcH11_apply (k₂₁ k₂₀ k₂₂ k₂₃ m₀ : ℝ) :
    maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀ = k₂₁ + k₂₀ + k₂₂ * m₀ ^ 2 + k₂₃ * m₀ := rfl

/-- Closed-form scaled aircraft mass `m₀ + (k₁₁ + k₁₀) * t` on the max arc (`τ = 1`). -/
def maxArcMass (m₀ k₁₁ k₁₀ t : ℝ) : ℝ := m₀ + (k₁₁ + k₁₀) * t
/-- Definitional unfolding of `maxArcMass`. -/
theorem maxArcMass_def (m₀ k₁₁ k₁₀ t : ℝ) : maxArcMass m₀ k₁₁ k₁₀ t = m₀ + (k₁₁ + k₁₀) * t := rfl
@[simp, grind =] theorem maxArcMass_apply (m₀ k₁₁ k₁₀ t : ℝ) :
    maxArcMass m₀ k₁₁ k₁₀ t = m₀ + (k₁₁ + k₁₀) * t := rfl

/-- Closed-form scaled battery charge `h₁₃ * t ^ 3 + h₁₂ * t ^ 2 + h₁₁ * t + h₁₀` on max arc. -/
def maxArcCharge (h₁₃ h₁₂ h₁₁ h₁₀ t : ℝ) : ℝ := h₁₃ * t ^ 3 + h₁₂ * t ^ 2 + h₁₁ * t + h₁₀
/-- Definitional unfolding of `maxArcCharge`. -/
theorem maxArcCharge_def (h₁₃ h₁₂ h₁₁ h₁₀ t : ℝ) :
    maxArcCharge h₁₃ h₁₂ h₁₁ h₁₀ t = h₁₃ * t ^ 3 + h₁₂ * t ^ 2 + h₁₁ * t + h₁₀ := rfl
@[simp, grind =] theorem maxArcCharge_apply (h₁₃ h₁₂ h₁₁ h₁₀ t : ℝ) :
    maxArcCharge h₁₃ h₁₂ h₁₁ h₁₀ t = h₁₃ * t ^ 3 + h₁₂ * t ^ 2 + h₁₁ * t + h₁₀ := rfl

private lemma hasDerivAt_maxArcMass (m₀ k₁₁ k₁₀ t : ℝ) :
    HasDerivAt (maxArcMass m₀ k₁₁ k₁₀) (scaledMassRate k₁₁ k₁₀ 1) t := by
  have hd : HasDerivAt (fun u ↦ m₀ + (k₁₁ + k₁₀) * u) (k₁₁ + k₁₀) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (k₁₁ + k₁₀)).const_add m₀
  rw [funext (maxArcMass_apply m₀ k₁₁ k₁₀), scaledMassRate_apply, mul_one]; exact hd

private lemma hasDerivAt_maxArcCharge (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₀ q₀ t : ℝ) :
    HasDerivAt
      (maxArcCharge (maxArcH13 k₁₁ k₁₀ k₂₂) (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀)
        (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀)
      (scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ (maxArcMass m₀ k₁₁ k₁₀ t) 1) t := by
  let h₁₃ := maxArcH13 k₁₁ k₁₀ k₂₂
  let h₁₂ := maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀
  let h₁₁ := maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀
  have hsum := (((((hasDerivAt_pow 3 t).const_mul h₁₃).fun_add
    ((hasDerivAt_pow 2 t).const_mul h₁₂)).fun_add
    ((hasDerivAt_id t).const_mul h₁₁))).add_const q₀
  rw [funext (maxArcCharge_apply h₁₃ h₁₂ h₁₁ q₀)]
  convert hsum using 1
  · ext u; simp only [id_eq]
  · simp only [h₁₃, h₁₂, h₁₁, maxArcH13_apply, maxArcH12_apply, maxArcH11_apply,
      maxArcMass_apply, scaledChargeRate_apply]
    norm_num; ring

/-- The closed-form polynomials `(maxArcMass, maxArcCharge)` solve the scaled power-allocation
ODEs with constant control `τ = 1` on any time set `s`. -/
theorem isScaledPowerAllocationOn_maxArc (s : Set ℝ) (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₀ q₀ : ℝ) :
    IsScaledPowerAllocationOn s k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ (maxArcMass m₀ k₁₁ k₁₀)
      (maxArcCharge (maxArcH13 k₁₁ k₁₀ k₂₂) (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀)
        (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀) (fun _ ↦ 1) := by
  rw [isScaledPowerAllocationOn_def]; intro t _
  exact ⟨(hasDerivAt_maxArcMass m₀ k₁₁ k₁₀ t).hasDerivWithinAt,
    (hasDerivAt_maxArcCharge k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₀ q₀ t).hasDerivWithinAt⟩

/-- Existence and uniqueness on `[0, t₁]` (`0 < t₁`) for the max arc (`τ = 1`). -/
theorem maxArc_trajectory_iff
    {t₁ k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₀ q₀ : ℝ} {mHat qHat : ℝ → ℝ} (ht₁ : 0 < t₁) :
    (mHat 0 = m₀ ∧ qHat 0 = q₀ ∧
      IsScaledPowerAllocationOn (Set.Icc 0 t₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat (fun _ ↦ 1)) ↔
      ∀ t ∈ Set.Icc 0 t₁, mHat t = maxArcMass m₀ k₁₁ k₁₀ t ∧
        qHat t = maxArcCharge (maxArcH13 k₁₁ k₁₀ k₂₂) (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀)
          (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀ t := by
  have hsol := (isScaledPowerAllocationOn_def (Set.Icc 0 t₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ _ _ _).mp
    (isScaledPowerAllocationOn_maxArc (Set.Icc 0 t₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₀ q₀)
  constructor
  · rintro ⟨hm0, hq0, hdyn⟩
    have hdyn' := (isScaledPowerAllocationOn_def (Set.Icc 0 t₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃
      mHat qHat (fun _ ↦ 1)).mp hdyn
    have hm_eq := eq_of_hasDerivWithinAt_eq_on_Icc ht₁.le
      (fun t ht ↦ (hdyn' t ht).1) (fun t ht ↦ (hsol t ht).1) (by simp [hm0])
    have hq_eq := eq_of_hasDerivWithinAt_eq_on_Icc ht₁.le
      (fun t ht ↦ by rw [← hm_eq t ht]; exact (hdyn' t ht).2)
      (fun t ht ↦ (hsol t ht).2) (by simp [hq0])
    exact fun t ht ↦ ⟨hm_eq t ht, hq_eq t ht⟩
  · intro heq; have h0 := heq 0 (Set.left_mem_Icc.mpr ht₁.le)
    refine ⟨by simpa using h0.1, by simpa using h0.2, ?_⟩
    rw [isScaledPowerAllocationOn_def]; intro t ht
    refine ⟨(hsol t ht).1.congr (fun u hu ↦ (heq u hu).1) (heq t ht).1, ?_⟩
    rw [(heq t ht).1]; exact (hsol t ht).2.congr (fun u hu ↦ (heq u hu).2) (heq t ht).2

/-! #### Boundary Arc `[t₁, t₂]` (`τ = boundaryArcControl`, `qHat = 1`) -/

/-- Constant coefficient `k₃₀ = k₁₁ * k₂₀ / k₂₁ - k₁₀` of the boundary-arc Riccati mass ODE. -/
noncomputable def bndK30 (k₁₁ k₁₀ k₂₁ k₂₀ : ℝ) : ℝ := k₁₁ * k₂₀ / k₂₁ - k₁₀
/-- Definitional unfolding of `bndK30`. -/
theorem bndK30_def (k₁₁ k₁₀ k₂₁ k₂₀ : ℝ) : bndK30 k₁₁ k₁₀ k₂₁ k₂₀ = k₁₁ * k₂₀ / k₂₁ - k₁₀ := rfl
@[simp, grind =] theorem bndK30_apply (k₁₁ k₁₀ k₂₁ k₂₀ : ℝ) :
    bndK30 k₁₁ k₁₀ k₂₁ k₂₀ = k₁₁ * k₂₀ / k₂₁ - k₁₀ := rfl

/-- Linear coefficient `k₃₁ = k₁₁ * k₂₃ / k₂₁` of the boundary-arc Riccati mass ODE. -/
noncomputable def bndK31 (k₁₁ k₂₁ k₂₃ : ℝ) : ℝ := k₁₁ * k₂₃ / k₂₁
/-- Definitional unfolding of `bndK31`. -/
theorem bndK31_def (k₁₁ k₂₁ k₂₃ : ℝ) : bndK31 k₁₁ k₂₁ k₂₃ = k₁₁ * k₂₃ / k₂₁ := rfl
@[simp, grind =] theorem bndK31_apply (k₁₁ k₂₁ k₂₃ : ℝ) :
    bndK31 k₁₁ k₂₁ k₂₃ = k₁₁ * k₂₃ / k₂₁ := rfl

/-- Quadratic coefficient `k₃₂ = k₁₁ * k₂₂ / k₂₁` of the boundary-arc Riccati mass ODE. -/
noncomputable def bndK32 (k₁₁ k₂₁ k₂₂ : ℝ) : ℝ := k₁₁ * k₂₂ / k₂₁
/-- Definitional unfolding of `bndK32`. -/
theorem bndK32_def (k₁₁ k₂₁ k₂₂ : ℝ) : bndK32 k₁₁ k₂₁ k₂₂ = k₁₁ * k₂₂ / k₂₁ := rfl
@[simp, grind =] theorem bndK32_apply (k₁₁ k₂₁ k₂₂ : ℝ) :
    bndK32 k₁₁ k₂₁ k₂₂ = k₁₁ * k₂₂ / k₂₁ := rfl

/-- Discriminant root `r₀ = √(4 * k₃₂ * k₃₀ - k₃₁ ^ 2)` on the boundary arc. -/
noncomputable def bndR0 (k₃₀ k₃₁ k₃₂ : ℝ) : ℝ := Real.sqrt (4 * k₃₂ * k₃₀ - k₃₁ ^ 2)
/-- Definitional unfolding of `bndR0`. -/
theorem bndR0_def (k₃₀ k₃₁ k₃₂ : ℝ) : bndR0 k₃₀ k₃₁ k₃₂ = Real.sqrt (4 * k₃₂ * k₃₀ - k₃₁ ^ 2) := rfl
@[simp, grind =] theorem bndR0_apply (k₃₀ k₃₁ k₃₂ : ℝ) :
    bndR0 k₃₀ k₃₁ k₃₂ = Real.sqrt (4 * k₃₂ * k₃₀ - k₃₁ ^ 2) := rfl

/-- Phase constant `C₀ = arctan ((2 * k₃₂ * m₁ + k₃₁) / r₀)` matching `mHat t₁ = m₁`. -/
noncomputable def bndPhaseC0 (k₃₁ k₃₂ r₀ m₁ : ℝ) : ℝ :=
  Real.arctan ((2 * k₃₂ * m₁ + k₃₁) / r₀)
/-- Definitional unfolding of `bndPhaseC0`. -/
theorem bndPhaseC0_def (k₃₁ k₃₂ r₀ m₁ : ℝ) :
    bndPhaseC0 k₃₁ k₃₂ r₀ m₁ = Real.arctan ((2 * k₃₂ * m₁ + k₃₁) / r₀) := rfl
@[simp, grind =] theorem bndPhaseC0_apply (k₃₁ k₃₂ r₀ m₁ : ℝ) :
    bndPhaseC0 k₃₁ k₃₂ r₀ m₁ = Real.arctan ((2 * k₃₂ * m₁ + k₃₁) / r₀) := rfl

/-- Closed-form scaled aircraft mass on the boundary arc `[t₁, t₂]`. -/
noncomputable def bndArcMass (k₃₁ k₃₂ r₀ t₁ m₁ t : ℝ) : ℝ :=
  (r₀ * Real.tan (-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) - k₃₁) / (2 * k₃₂)
/-- Definitional unfolding of `bndArcMass`. -/
theorem bndArcMass_def (k₃₁ k₃₂ r₀ t₁ m₁ t : ℝ) :
    bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t =
      (r₀ * Real.tan (-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) - k₃₁) / (2 * k₃₂) := rfl
@[simp, grind =] theorem bndArcMass_apply (k₃₁ k₃₂ r₀ t₁ m₁ t : ℝ) :
    bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t =
      (r₀ * Real.tan (-(r₀ * (t - t₁)) / 2 + Real.arctan ((2 * k₃₂ * m₁ + k₃₁) / r₀)) - k₃₁) /
        (2 * k₃₂) := by
  rw [bndArcMass_def, bndPhaseC0_apply]

/-- When `k₃₂ ≠ 0` and `r₀ ≠ 0`, `bndArcMass` recovers the initial mass `m₁` at `t = t₁`. -/
theorem bndArcMass_self {k₃₁ k₃₂ r₀ t₁ m₁ : ℝ} (hk₃₂ : k₃₂ ≠ 0) (hr₀ : r₀ ≠ 0) :
    bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t₁ = m₁ := by
  simp only [bndArcMass_apply, sub_self, mul_zero, neg_zero, zero_div, zero_add, Real.tan_arctan]
  field_simp [hk₃₂, hr₀]; ring

private lemma printed_bndPhaseC0_ne_initial_aux {k₃₀ k₃₁ k₃₂ r₀ : ℝ}
    (hk₃₁ : k₃₁ = 2459367 / 101000000) (hk₃₂ : k₃₂ = 320787 / 252500000)
    (hr₀_eq : r₀ = bndR0 k₃₀ k₃₁ k₃₂)
    (hdisc_lo : (486 / 10000 : ℝ) ^ 2 < 4 * k₃₂ * k₃₀ - k₃₁ ^ 2)
    (hdisc_hi : 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 < (487 / 10000 : ℝ) ^ 2) (t₁ : ℝ) :
    let c0Printed := -2 * Real.arctan ((2 * k₃₂ * (2 / 5) + k₃₁) / r₀) / r₀
    (r₀ * Real.tan (-(r₀ * (t₁ - t₁)) / 2 + c0Printed) - k₃₁) / (2 * k₃₂) ≠ 2 / 5 := by
  dsimp only
  have hr₀_lo : (486 / 10000 : ℝ) < r₀ := by
    rw [hr₀_eq, bndR0_apply]; exact Real.lt_sqrt_of_sq_lt hdisc_lo
  have hr₀_hi : r₀ < 487 / 10000 := by
    rw [hr₀_eq, bndR0_apply]; exact (Real.sqrt_lt' (by norm_num)).mpr hdisc_hi
  obtain ⟨u, hu_eq⟩ : ∃ u, u = (2 * k₃₂ * (2 / 5) + k₃₁) / r₀ := ⟨_, rfl⟩
  have hnum_val : 2 * k₃₂ * (2 / 5) + k₃₁ = 64050471 / 2525000000 := by
    rw [hk₃₁, hk₃₂]; norm_num
  have hu_lo : 520 / 1000 < u := by rw [hu_eq, lt_div_iff₀ (by linarith), hnum_val]; nlinarith
  have hu_hi : u < 523 / 1000 := by rw [hu_eq, div_lt_iff₀ (by linarith), hnum_val]; nlinarith
  have hatan_lo : (46 / 100 : ℝ) < Real.arctan u := by
    have h46 : (46 / 100 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hcos46 : (894 / 1000 : ℝ) < Real.cos (46 / 100) :=
      lt_trans (by norm_num) (Real.one_sub_sq_div_two_lt_cos (x := 46 / 100) (by norm_num))
    have hsin46 := Real.sin_lt (x := 46 / 100) (by norm_num)
    rw [← Real.arctan_tan h46.1 h46.2]
    refine Real.arctan_lt_arctan_iff.mpr ?_
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < u - 520 / 1000)
      (by linarith : (0 : ℝ) < Real.cos (46 / 100) - 894 / 1000)]
  have hatan_hi : Real.arctan u < 49 / 100 := by
    have h49 : (49 / 100 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hsin49 : 470 / 1000 < Real.sin (49 / 100) := by
      linarith [Real.sin_gt_sub_cube (x := 49 / 100) (by norm_num)]
    have hcos49_pos := Real.cos_pos_of_mem_Ioo h49
    have hcos49 : Real.cos (49 / 100) < 885 / 1000 := by nlinarith [Real.cos_sq' (49 / 100)]
    rw [← Real.arctan_tan h49.1 h49.2]
    refine Real.arctan_lt_arctan_iff.mpr ?_
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos49_pos]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 523 / 1000 - u)
      (by linarith : (0 : ℝ) < 885 / 1000 - Real.cos (49 / 100))]
  rw [← hu_eq]
  set c0Printed := -2 * Real.arctan u / r₀
  have htan_neg : Real.tan c0Printed < 0 := by
    have hc0_lo : -202 / 10 < c0Printed := by rw [lt_div_iff₀ (by linarith)]; nlinarith
    have hc0_hi : c0Printed < -1889 / 100 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
      linarith [show (31415 / 10000 : ℝ) = 3.1415 by norm_num, Real.pi_gt_d4]
    have hpi_hi : Real.pi < 31416 / 10000 := by
      linarith [show (31416 / 10000 : ℝ) = 3.1416 by norm_num, Real.pi_lt_d4]
    rw [← Real.tan_add_int_mul_pi c0Printed 6]
    exact Real.tan_neg_of_neg_of_pi_div_two_lt (by push_cast; linarith) (by push_cast; linarith)
  intro heq; simp only [sub_self, mul_zero, neg_zero, zero_div, zero_add] at heq
  have hk₃₂_pos : 0 < k₃₂ := by rw [hk₃₂]; norm_num
  rw [div_eq_iff (by linarith)] at heq
  linarith [show Real.tan c0Printed = u by rw [hu_eq, eq_div_iff (by linarith)]; linarith]

/-- On positive conceptual-HEA cruise parameters satisfying all positivity hypotheses of
`phys_scaled_coeffs_nondegenerate_and_discriminant_pos` with `a₁ > 0` and `a₂ > 0`, the printed
Appendix A phase expression `-2 * arctan ((2 * k₃₂ * m₁ + k₃₁) / r₀) / r₀` fails the boundary
initial condition `mHat t₁ = m₁`. -/
theorem exists_phys_printed_bndPhaseC0_ne_initial :
    ∃ (ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ τMin τMax t₀ tf a₁ b₁ a₂ t₁ m₁ : ℝ),
      0 < ρ ∧ 0 < S ∧ 0 ≤ cD0 ∧ 0 < K ∧ 0 < g ∧ 0 < v ∧
      0 < ηp ∧ 0 < ηm ∧ 0 < U ∧ 0 < pEmax ∧ 0 < c₀ ∧ 0 < c₁ ∧
      τMin < τMax ∧ t₀ < tf ∧ 0 < a₁ ∧ 0 < a₂ ∧
      let k₁₁ := physK11 a₁ t₀ tf c₁ pEmax τMin τMax
      let k₁₀ := physK10 a₁ t₀ tf c₀ c₁ pEmax τMin
      let k₂₁ := physK21 a₂ t₀ tf ηm U pEmax τMin τMax
      let k₂₀ := physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin
      let k₂₂ := physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U
      let k₂₃ := physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U
      let k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀
      let k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
      let k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
      let r₀ := bndR0 k₃₀ k₃₁ k₃₂
      let c0Printed := -2 * Real.arctan ((2 * k₃₂ * m₁ + k₃₁) / r₀) / r₀
      S = 32 ∧ cD0 = 24 / 1000 ∧ K = 56 / 1000 ∧ g = 981 / 100 ∧ v = 100 ∧
      ηp = 7 / 10 ∧ ηm = 95 / 100 ∧ U = 540 ∧ pEmax = 560000 ∧
      0 < 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 ∧
      (r₀ * Real.tan (-(r₀ * (t₁ - t₁)) / 2 + c0Printed) - k₃₁) / (2 * k₃₂) ≠ m₁ := by
  refine ⟨909 / 1000, 32, 24 / 1000, 56 / 1000, 981 / 100, 100, 7 / 10, 95 / 100, 540, 560000,
    2 / 100, 1 / 10000000, 1 / 10, 1, 0, 4000, 1 / 600, -575 / 60, 1 / 1440000, 1 / 5, 2 / 5, ?_⟩
  have hdisc_eq :
      4 * bndK32 (physK11 (1 / 600) 0 4000 (1 / 10000000) 560000 (1 / 10) 1)
          (physK21 (1 / 1440000) 0 4000 (95 / 100) 540 560000 (1 / 10) 1)
          (physK22 (1 / 600) (1 / 1440000) 0 4000 (909 / 1000) 32 (56 / 1000) (981 / 100) 100
            (7 / 10) (95 / 100) 540) *
        bndK30 (physK11 (1 / 600) 0 4000 (1 / 10000000) 560000 (1 / 10) 1)
          (physK10 (1 / 600) 0 4000 (2 / 100) (1 / 10000000) 560000 (1 / 10))
          (physK21 (1 / 1440000) 0 4000 (95 / 100) 540 560000 (1 / 10) 1)
          (physK20 (1 / 600) (-575 / 60) (1 / 1440000) 0 4000 (909 / 1000) 32 (24 / 1000)
            (56 / 1000) (981 / 100) 100 (7 / 10) (95 / 100) 540 560000 (1 / 10)) -
        bndK31 (physK11 (1 / 600) 0 4000 (1 / 10000000) 560000 (1 / 10) 1)
          (physK21 (1 / 1440000) 0 4000 (95 / 100) 540 560000 (1 / 10) 1)
          (physK23 (1 / 600) (-575 / 60) (1 / 1440000) 0 4000 (909 / 1000) 32 (56 / 1000)
            (981 / 100) 100 (7 / 10) (95 / 100) 540) ^ 2 =
      8 * (1 / 10000000) * (4000 - 0) ^ 2 * (56 / 1000) * (981 / 100) ^ 2 /
        ((7 / 10) * (909 / 1000) * 32 * 100) *
        (2 / 100 + (1 / 10000000) * (909 / 1000) * 32 * (24 / 1000) * 100 ^ 3 /
          (2 * (7 / 10))) := by
    simp only [bndK30_apply, bndK31_apply, bndK32_apply]
    exact phys_boundary_discriminant_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [hdisc_eq]; norm_num, ?_⟩
  exact printed_bndPhaseC0_ne_initial_aux
    (by simp only [bndK31_apply, physK11_apply, physK21_apply, physK23_apply]; norm_num)
    (by simp only [bndK32_apply, physK11_apply, physK21_apply, physK22_apply]; norm_num)
    rfl (by rw [hdisc_eq]; norm_num) (by rw [hdisc_eq]; norm_num) (1 / 5)

/-- On the boundary arc, substituting `τ = boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ m` into the scaled
mass rate gives `-(bndK32 * m ^ 2 + bndK31 * m + bndK30)` whenever `k₂₁ ≠ 0`. -/
theorem scaledMassRate_boundaryArcControl_eq
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m : ℝ} (hk₂₁ : k₂₁ ≠ 0) :
    scaledMassRate k₁₁ k₁₀ (boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ m) =
      -(bndK32 k₁₁ k₂₁ k₂₂ * m ^ 2 + bndK31 k₁₁ k₂₁ k₂₃ * m + bndK30 k₁₁ k₁₀ k₂₁ k₂₀) := by
  simp only [scaledMassRate_apply, boundaryArcControl_apply, bndK32_apply, bndK31_apply,
    bndK30_apply]
  field_simp [hk₂₁]; ring

/-- Forward ODE verification for the boundary arc `[t₁, t₂]` for any discriminant root `r₀`
satisfying `r₀ ^ 2 = 4 * k₃₂ * k₃₀ - k₃₁ ^ 2`. -/
theorem isScaledPowerAllocationOn_bndArc_of_sq
    {t₁ t₂ k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₁ r₀ : ℝ}
    (hk₂₁ : k₂₁ ≠ 0) (hk₃₂ : bndK32 k₁₁ k₂₁ k₂₂ ≠ 0)
    (hr₀_sq :
      r₀ ^ 2 =
        4 * bndK32 k₁₁ k₂₁ k₂₂ * bndK30 k₁₁ k₁₀ k₂₁ k₂₀ - bndK31 k₁₁ k₂₁ k₂₃ ^ 2)
    (hphase :
      ∀ t ∈ Set.Icc t₁ t₂,
        |-(r₀ * (t - t₁)) / 2 +
          bndPhaseC0 (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂) r₀ m₁| < Real.pi / 2) :
    let k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
    let k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
    IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃
      (bndArcMass k₃₁ k₃₂ r₀ t₁ m₁) (fun _ ↦ 1)
      (fun t ↦ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t)) := by
  dsimp only
  set k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀; set k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
  set k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
  rw [isScaledPowerAllocationOn_def]; intro t ht
  have hcos_ne : Real.cos (-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hphase t ht))).ne'
  have hlin : HasDerivAt (fun u ↦ -(r₀ * (u - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁)
      (-r₀ / 2) t := by
    convert ((((hasDerivAt_id t).sub_const t₁).const_mul r₀).neg).div_const 2 |>.add_const
      (bndPhaseC0 k₃₁ k₃₂ r₀ m₁) using 1
    · ext u; simp only [Pi.neg_apply, id_eq]
    · ring
  have htan : HasDerivAt (fun u ↦ Real.tan (-(r₀ * (u - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁))
      (1 / Real.cos (-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) ^ 2 * (-r₀ / 2)) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_tan hcos_ne).comp t hlin
  have hm_deriv : HasDerivAt (bndArcMass k₃₁ k₃₂ r₀ t₁ m₁)
      ((r₀ * (1 / Real.cos (-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) ^ 2 *
        (-r₀ / 2))) / (2 * k₃₂)) t := by
    rw [funext (bndArcMass_def k₃₁ k₃₂ r₀ t₁ m₁)]
    exact ((htan.const_mul r₀).sub_const k₃₁).div_const (2 * k₃₂)
  have hsec : 1 / Real.cos (-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) ^ 2 =
      1 + Real.tan (-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) ^ 2 := by
    rw [one_div, ← Real.inv_one_add_tan_sq hcos_ne, inv_inv]
  have hrate : (r₀ * (1 / Real.cos (-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) ^ 2 *
        (-r₀ / 2))) / (2 * k₃₂) = scaledMassRate k₁₁ k₁₀
        (boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t)) := by
    rw [hsec, scaledMassRate_boundaryArcControl_eq hk₂₁]
    change _ = -(k₃₂ * bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t ^ 2 +
      k₃₁ * bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t + k₃₀)
    simp only [bndArcMass_def]; field_simp [hk₃₂]; ring_nf; rw [hr₀_sq]; ring
  constructor
  · rw [hrate] at hm_deriv; exact hm_deriv.hasDerivWithinAt
  · have hq0 : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Set.Icc t₁ t₂) t :=
      hasDerivWithinAt_const t (Set.Icc t₁ t₂) 1
    rwa [(scaledChargeRate_eq_zero_iff_eq_boundaryArcControl hk₂₁).mpr rfl]

/-- Forward ODE verification for the boundary arc `[t₁, t₂]`. -/
theorem isScaledPowerAllocationOn_bndArc
    {t₁ t₂ k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₁ : ℝ}
    (hk₂₁ : k₂₁ ≠ 0) (hk₃₂ : bndK32 k₁₁ k₂₁ k₂₂ ≠ 0)
    (hdisc : 0 < 4 * bndK32 k₁₁ k₂₁ k₂₂ * bndK30 k₁₁ k₁₀ k₂₁ k₂₀ - bndK31 k₁₁ k₂₁ k₂₃ ^ 2)
    (hphase :
      ∀ t ∈ Set.Icc t₁ t₂,
        |-(bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃)
              (bndK32 k₁₁ k₂₁ k₂₂) * (t - t₁)) / 2 +
          bndPhaseC0 (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂)
            (bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃)
              (bndK32 k₁₁ k₂₁ k₂₂)) m₁| < Real.pi / 2) :
    let k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀
    let k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
    let k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
    let r₀ := bndR0 k₃₀ k₃₁ k₃₂
    IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃
      (bndArcMass k₃₁ k₃₂ r₀ t₁ m₁) (fun _ ↦ 1)
      (fun t ↦ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t)) :=
  isScaledPowerAllocationOn_bndArc_of_sq hk₂₁ hk₃₂ (Real.sq_sqrt hdisc.le) hphase

/-- Boundary-arc ODE uniqueness via the zero-derivative `arctan` invariant on `[t₁, t₂]` for any
nonzero discriminant root `r₀` satisfying `r₀ ^ 2 = 4 * k₃₂ * k₃₀ - k₃₁ ^ 2`. -/
theorem eq_bndArcMass_of_isScaledPowerAllocationOn_of_sq
    {t₁ t₂ k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₁ r₀ : ℝ} {mHat qHat τ : ℝ → ℝ}
    (ht : t₁ < t₂) (hk₂₁ : k₂₁ ≠ 0) (hk₃₂ : bndK32 k₁₁ k₂₁ k₂₂ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hr₀_sq :
      r₀ ^ 2 =
        4 * bndK32 k₁₁ k₂₁ k₂₂ * bndK30 k₁₁ k₁₀ k₂₁ k₂₀ - bndK31 k₁₁ k₂₁ k₂₃ ^ 2)
    (hdyn : IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat τ)
    (hm₁ : mHat t₁ = m₁) (hq : ∀ t ∈ Set.Icc t₁ t₂, scaledStateConstraint (qHat t) = 0) :
    let k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
    let k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
    ∀ t ∈ Set.Icc t₁ t₂,
      Real.arctan ((2 * k₃₂ * mHat t + k₃₁) / r₀) + r₀ * (t - t₁) / 2 =
          bndPhaseC0 k₃₁ k₃₂ r₀ m₁ ∧
        |-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁| < Real.pi / 2 ∧
        mHat t = bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t ∧ qHat t = 1 := by
  dsimp only
  set k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀; set k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
  set k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
  have hbdn := eq_boundaryArcControl_on_boundaryArc ht hk₂₁ hdyn hq
  have hdyn' := (isScaledPowerAllocationOn_def (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃
    mHat qHat τ).mp hdyn
  let invar : ℝ → ℝ := fun u ↦ Real.arctan ((2 * k₃₂ * mHat u + k₃₁) / r₀) + r₀ * (u - t₁) / 2
  have hinvar_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt invar 0 (Set.Icc t₁ t₂) t := by
    intro t htm
    have hm_t : HasDerivWithinAt mHat (-(k₃₂ * mHat t ^ 2 + k₃₁ * mHat t + k₃₀))
        (Set.Icc t₁ t₂) t := by
      have hm0 := (hdyn' t htm).1
      rwa [(hbdn t htm).2, scaledMassRate_boundaryArcControl_eq hk₂₁] at hm0
    have harctan_t : HasDerivWithinAt (fun u ↦ Real.arctan ((2 * k₃₂ * mHat u + k₃₁) / r₀))
        ((1 / (1 + ((2 * k₃₂ * mHat t + k₃₁) / r₀) ^ 2)) *
          ((2 * k₃₂ * (-(k₃₂ * mHat t ^ 2 + k₃₁ * mHat t + k₃₀))) / r₀)) (Set.Icc t₁ t₂) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_arctan ((2 * k₃₂ * mHat t + k₃₁) / r₀)).comp_hasDerivWithinAt t
          (((hm_t.const_mul (2 * k₃₂)).add_const k₃₁).div_const r₀)
    have hlin_t : HasDerivWithinAt (fun u ↦ r₀ * (u - t₁) / 2) (r₀ / 2) (Set.Icc t₁ t₂) t := by
      convert (((hasDerivWithinAt_id t (Set.Icc t₁ t₂)).sub_const t₁).const_mul r₀).div_const 2
        using 1
      · ext u; simp only [id_eq]
      · ring
    have hsum := harctan_t.fun_add hlin_t
    have hden_pos : 0 < 1 + ((2 * k₃₂ * mHat t + k₃₁) / r₀) ^ 2 := by positivity
    have hzero : (1 / (1 + ((2 * k₃₂ * mHat t + k₃₁) / r₀) ^ 2)) *
        ((2 * k₃₂ * (-(k₃₂ * mHat t ^ 2 + k₃₁ * mHat t + k₃₀))) / r₀) + r₀ / 2 = 0 := by
      field_simp [hr₀, hden_pos.ne']; rw [hr₀_sq]; ring
    rwa [hzero] at hsum
  intro t htm
  have hinvar_eq : Real.arctan ((2 * k₃₂ * mHat t + k₃₁) / r₀) + r₀ * (t - t₁) / 2 =
      bndPhaseC0 k₃₁ k₃₂ r₀ m₁ := by
    have h := eq_on_Icc_of_hasDerivWithinAt_zero hinvar_deriv (Set.left_mem_Icc.mpr ht.le) htm
    simpa only [invar, sub_self, mul_zero, zero_div, add_zero, hm₁, bndPhaseC0_apply] using h
  have harctan_eq : Real.arctan ((2 * k₃₂ * mHat t + k₃₁) / r₀) =
      -(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁ := by linarith
  have hphase_mem : |-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁| < Real.pi / 2 := by
    rw [← harctan_eq]; exact abs_lt.mpr (Real.arctan_mem_Ioo _)
  have hm_eq : mHat t = bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t := by
    have htan := congrArg Real.tan harctan_eq; rw [Real.tan_arctan] at htan
    simp only [bndArcMass_def]; rw [← htan]; field_simp [hk₃₂, hr₀]; ring
  exact ⟨hinvar_eq, hphase_mem, hm_eq, (hbdn t htm).1⟩

/-- Boundary-arc ODE uniqueness via the zero-derivative `arctan` invariant on `[t₁, t₂]`. -/
theorem eq_bndArcMass_of_isScaledPowerAllocationOn
    {t₁ t₂ k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₁ : ℝ} {mHat qHat τ : ℝ → ℝ}
    (ht : t₁ < t₂) (hk₂₁ : k₂₁ ≠ 0) (hk₃₂ : bndK32 k₁₁ k₂₁ k₂₂ ≠ 0)
    (hdisc : 0 < 4 * bndK32 k₁₁ k₂₁ k₂₂ * bndK30 k₁₁ k₁₀ k₂₁ k₂₀ - bndK31 k₁₁ k₂₁ k₂₃ ^ 2)
    (hdyn : IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat τ)
    (hm₁ : mHat t₁ = m₁) (hq : ∀ t ∈ Set.Icc t₁ t₂, scaledStateConstraint (qHat t) = 0) :
    let k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀
    let k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
    let k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
    let r₀ := bndR0 k₃₀ k₃₁ k₃₂
    ∀ t ∈ Set.Icc t₁ t₂,
      Real.arctan ((2 * k₃₂ * mHat t + k₃₁) / r₀) + r₀ * (t - t₁) / 2 =
          bndPhaseC0 k₃₁ k₃₂ r₀ m₁ ∧
        |-(r₀ * (t - t₁)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁| < Real.pi / 2 ∧
        mHat t = bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t ∧ qHat t = 1 :=
  eq_bndArcMass_of_isScaledPowerAllocationOn_of_sq ht hk₂₁ hk₃₂
    (Real.sqrt_pos.mpr hdisc).ne' (Real.sq_sqrt hdisc.le) hdyn hm₁ hq

/-- Rational-tangent coefficient `f₁ = 2 * k₃₂ / r₀`. -/
noncomputable def bndF1 (k₃₂ r₀ : ℝ) : ℝ := 2 * k₃₂ / r₀
/-- Definitional unfolding of `bndF1`. -/
theorem bndF1_def (k₃₂ r₀ : ℝ) : bndF1 k₃₂ r₀ = 2 * k₃₂ / r₀ := rfl
@[simp, grind =] theorem bndF1_apply (k₃₂ r₀ : ℝ) : bndF1 k₃₂ r₀ = 2 * k₃₂ / r₀ := rfl

/-- Rational-tangent coefficient `f₂ = 2 * k₃₂ * (k₁₁ + k₁₀) / r₀`. -/
noncomputable def bndF2 (k₁₁ k₁₀ k₃₂ r₀ : ℝ) : ℝ := 2 * k₃₂ * (k₁₁ + k₁₀) / r₀
/-- Definitional unfolding of `bndF2`. -/
theorem bndF2_def (k₁₁ k₁₀ k₃₂ r₀ : ℝ) :
    bndF2 k₁₁ k₁₀ k₃₂ r₀ = 2 * k₃₂ * (k₁₁ + k₁₀) / r₀ := rfl
@[simp, grind =] theorem bndF2_apply (k₁₁ k₁₀ k₃₂ r₀ : ℝ) :
    bndF2 k₁₁ k₁₀ k₃₂ r₀ = 2 * k₃₂ * (k₁₁ + k₁₀) / r₀ := rfl

/-- Rational-tangent coefficient `f₃ = k₃₁ / r₀`. -/
noncomputable def bndF3 (k₃₁ r₀ : ℝ) : ℝ := k₃₁ / r₀
/-- Definitional unfolding of `bndF3`. -/
theorem bndF3_def (k₃₁ r₀ : ℝ) : bndF3 k₃₁ r₀ = k₃₁ / r₀ := rfl
@[simp, grind =] theorem bndF3_apply (k₃₁ r₀ : ℝ) : bndF3 k₃₁ r₀ = k₃₁ / r₀ := rfl

/-- Tangent-subtraction identity converting `bndArcMass` into the rational-tangent form in `Φ₃`. -/
theorem bndArcMass_eq_rational_tan
    {k₁₁ k₁₀ k₃₁ k₃₂ r₀ t₁ m₀ ξ₁ ξ₂ : ℝ} (hk₃₂ : k₃₂ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hcos : Real.cos (r₀ * ξ₂ / 2) ≠ 0)
    (hden : 1 + Real.tan (r₀ * ξ₂ / 2) *
      (bndF1 k₃₂ r₀ * m₀ + bndF2 k₁₁ k₁₀ k₃₂ r₀ * ξ₁ + bndF3 k₃₁ r₀) ≠ 0) :
    bndArcMass k₃₁ k₃₂ r₀ t₁ (maxArcMass m₀ k₁₁ k₁₀ ξ₁) (t₁ + ξ₂) =
      (-Real.tan (r₀ * ξ₂ / 2) + bndF1 k₃₂ r₀ * m₀ + bndF2 k₁₁ k₁₀ k₃₂ r₀ * ξ₁ +
          bndF3 k₃₁ r₀) /
        (bndF1 k₃₂ r₀ *
          (1 + Real.tan (r₀ * ξ₂ / 2) *
            (bndF1 k₃₂ r₀ * m₀ + bndF2 k₁₁ k₁₀ k₃₂ r₀ * ξ₁ + bndF3 k₃₁ r₀))) -
        k₃₁ / (2 * k₃₂) := by
  let f₄ := bndF1 k₃₂ r₀ * m₀ + bndF2 k₁₁ k₁₀ k₃₂ r₀ * ξ₁ + bndF3 k₃₁ r₀
  have harg : (2 * k₃₂ * maxArcMass m₀ k₁₁ k₁₀ ξ₁ + k₃₁) / r₀ = f₄ := by
    simp only [f₄, maxArcMass_apply, bndF1_apply, bndF2_apply, bndF3_apply]; field_simp [hr₀]
  have htan_sub : Real.tan (Real.arctan f₄ - r₀ * ξ₂ / 2) =
      (f₄ - Real.tan (r₀ * ξ₂ / 2)) / (1 + f₄ * Real.tan (r₀ * ξ₂ / 2)) := by
    rw [tan_sub_of_cos_ne_zero (Real.cos_arctan_pos f₄).ne' hcos, Real.tan_arctan]
  have hphase_eq :
      -(r₀ * (t₁ + ξ₂ - t₁)) / 2 + Real.arctan ((2 * k₃₂ * maxArcMass m₀ k₁₁ k₁₀ ξ₁ + k₃₁) / r₀) =
        Real.arctan f₄ - r₀ * ξ₂ / 2 := by rw [harg]; ring
  simp only [bndArcMass_apply]; rw [hphase_eq, htan_sub]
  have hden' : 1 + f₄ * Real.tan (r₀ * ξ₂ / 2) ≠ 0 := by
    simpa only [f₄, mul_comm (Real.tan (r₀ * ξ₂ / 2))] using hden
  simp only [f₄] at hden' ⊢; simp only [bndF1_apply]; field_simp [hk₃₂, hr₀, hden']; ring

/-! #### Min Arc `[t₂, 1]` (`τ = 0`, initial `(z, 1)`) -/

/-- Cubic charge coefficient `g₁₃ = (1 / 3) * k₂₂ * k₁₀ ^ 2` on the min arc. -/
noncomputable def minArcG13 (k₁₀ k₂₂ : ℝ) : ℝ := (1 / 3) * k₂₂ * k₁₀ ^ 2
/-- Definitional unfolding of `minArcG13`. -/
theorem minArcG13_def (k₁₀ k₂₂ : ℝ) : minArcG13 k₁₀ k₂₂ = (1 / 3) * k₂₂ * k₁₀ ^ 2 := rfl
@[simp, grind =] theorem minArcG13_apply (k₁₀ k₂₂ : ℝ) :
    minArcG13 k₁₀ k₂₂ = 3⁻¹ * k₂₂ * k₁₀ ^ 2 := by rw [minArcG13_def, one_div]

/-- Quadratic mass-coupled charge coefficient `g₁₂ = k₂₂ * k₁₀` on the min arc. -/
def minArcG12 (k₁₀ k₂₂ : ℝ) : ℝ := k₂₂ * k₁₀
/-- Definitional unfolding of `minArcG12`. -/
theorem minArcG12_def (k₁₀ k₂₂ : ℝ) : minArcG12 k₁₀ k₂₂ = k₂₂ * k₁₀ := rfl
@[simp, grind =] theorem minArcG12_apply (k₁₀ k₂₂ : ℝ) : minArcG12 k₁₀ k₂₂ = k₂₂ * k₁₀ := rfl

/-- Quadratic charge coefficient `g₁₁ = (1 / 2) * k₂₃ * k₁₀` on the min arc. -/
noncomputable def minArcG11 (k₁₀ k₂₃ : ℝ) : ℝ := (1 / 2) * k₂₃ * k₁₀
/-- Definitional unfolding of `minArcG11`. -/
theorem minArcG11_def (k₁₀ k₂₃ : ℝ) : minArcG11 k₁₀ k₂₃ = (1 / 2) * k₂₃ * k₁₀ := rfl
@[simp, grind =] theorem minArcG11_apply (k₁₀ k₂₃ : ℝ) :
    minArcG11 k₁₀ k₂₃ = 2⁻¹ * k₂₃ * k₁₀ := by rw [minArcG11_def, one_div]

/-- Closed-form scaled aircraft mass `z + k₁₀ * (t - t₂)` on the min arc (`τ = 0`). -/
def minArcMass (z k₁₀ t₂ t : ℝ) : ℝ := z + k₁₀ * (t - t₂)
/-- Definitional unfolding of `minArcMass`. -/
theorem minArcMass_def (z k₁₀ t₂ t : ℝ) : minArcMass z k₁₀ t₂ t = z + k₁₀ * (t - t₂) := rfl
@[simp, grind =] theorem minArcMass_apply (z k₁₀ t₂ t : ℝ) :
    minArcMass z k₁₀ t₂ t = z + k₁₀ * (t - t₂) := rfl

/-- Closed-form scaled battery charge on the min arc (`τ = 0`) starting from `(z, 1)` at `t₂`. -/
def minArcCharge (g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z t₂ t : ℝ) : ℝ :=
  g₁₃ * (t - t₂) ^ 3 + g₁₂ * z * (t - t₂) ^ 2 + g₁₁ * (t - t₂) ^ 2 +
    k₂₀ * (t - t₂) + k₂₂ * z ^ 2 * (t - t₂) + k₂₃ * z * (t - t₂) + 1
/-- Definitional unfolding of `minArcCharge`. -/
theorem minArcCharge_def (g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z t₂ t : ℝ) :
    minArcCharge g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z t₂ t =
      g₁₃ * (t - t₂) ^ 3 + g₁₂ * z * (t - t₂) ^ 2 + g₁₁ * (t - t₂) ^ 2 +
        k₂₀ * (t - t₂) + k₂₂ * z ^ 2 * (t - t₂) + k₂₃ * z * (t - t₂) + 1 := rfl
@[simp, grind =] theorem minArcCharge_apply (g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z t₂ t : ℝ) :
    minArcCharge g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z t₂ t =
      g₁₃ * (t - t₂) ^ 3 + g₁₂ * z * (t - t₂) ^ 2 + g₁₁ * (t - t₂) ^ 2 +
        k₂₀ * (t - t₂) + k₂₂ * z ^ 2 * (t - t₂) + k₂₃ * z * (t - t₂) + 1 := rfl

private lemma hasDerivAt_minArcMass (z k₁₁ k₁₀ t₂ t : ℝ) :
    HasDerivAt (minArcMass z k₁₀ t₂) (scaledMassRate k₁₁ k₁₀ 0) t := by
  have hd := (((hasDerivAt_id t).sub_const t₂).const_mul k₁₀).const_add z
  rw [funext (minArcMass_apply z k₁₀ t₂), scaledMassRate_apply]
  convert hd using 1
  · ext u; simp only [id_eq]
  · ring

private lemma hasDerivAt_minArcCharge (k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ z t₂ t : ℝ) :
    HasDerivAt
      (minArcCharge (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂) (minArcG11 k₁₀ k₂₃)
        k₂₀ k₂₂ k₂₃ z t₂)
      (scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ (minArcMass z k₁₀ t₂ t) 0) t := by
  let g₁₃ := minArcG13 k₁₀ k₂₂
  let g₁₂ := minArcG12 k₁₀ k₂₂
  let g₁₁ := minArcG11 k₁₀ k₂₃
  have hδ : HasDerivAt (fun u ↦ u - t₂) 1 t := (hasDerivAt_id t).sub_const t₂
  have h3 := ((hasDerivAt_pow 3 (t - t₂)).comp t hδ).const_mul g₁₃
  have h2z := ((hasDerivAt_pow 2 (t - t₂)).comp t hδ).const_mul (g₁₂ * z)
  have h2 := ((hasDerivAt_pow 2 (t - t₂)).comp t hδ).const_mul g₁₁
  have hsum := (((((h3.fun_add h2z).fun_add h2).fun_add (hδ.const_mul k₂₀)).fun_add
    (hδ.const_mul (k₂₂ * z ^ 2))).fun_add (hδ.const_mul (k₂₃ * z))).add_const 1
  rw [funext (minArcCharge_apply g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z t₂)]
  convert hsum using 1
  · ext u; simp only [Function.comp_def]
  · simp only [g₁₃, g₁₂, g₁₁, minArcG13_apply, minArcG12_apply, minArcG11_apply,
      minArcMass_apply, scaledChargeRate_apply]
    norm_num; ring

/-- The closed-form polynomials `(minArcMass, minArcCharge)` solve the scaled power-allocation
ODEs with constant control `τ = 0` on any time set `s`. -/
theorem isScaledPowerAllocationOn_minArc (s : Set ℝ) (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ z t₂ : ℝ) :
    IsScaledPowerAllocationOn s k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ (minArcMass z k₁₀ t₂)
      (minArcCharge (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂) (minArcG11 k₁₀ k₂₃)
        k₂₀ k₂₂ k₂₃ z t₂) (fun _ ↦ 0) := by
  rw [isScaledPowerAllocationOn_def]; intro t _
  exact ⟨(hasDerivAt_minArcMass z k₁₁ k₁₀ t₂ t).hasDerivWithinAt,
    (hasDerivAt_minArcCharge k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ z t₂ t).hasDerivWithinAt⟩

/-- Existence and uniqueness on `[t₂, 1]` (`t₂ < 1`) for the min arc (`τ = 0`). -/
theorem minArc_trajectory_iff
    {t₂ k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ z : ℝ} {mHat qHat : ℝ → ℝ} (ht₂ : t₂ < 1) :
    (mHat t₂ = z ∧ qHat t₂ = 1 ∧
      IsScaledPowerAllocationOn (Set.Icc t₂ 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat (fun _ ↦ 0)) ↔
      ∀ t ∈ Set.Icc t₂ 1, mHat t = minArcMass z k₁₀ t₂ t ∧
        qHat t = minArcCharge (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂) (minArcG11 k₁₀ k₂₃)
          k₂₀ k₂₂ k₂₃ z t₂ t := by
  have hsol := (isScaledPowerAllocationOn_def (Set.Icc t₂ 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ _ _ _).mp
    (isScaledPowerAllocationOn_minArc (Set.Icc t₂ 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ z t₂)
  constructor
  · rintro ⟨hm2, hq2, hdyn⟩
    have hdyn' := (isScaledPowerAllocationOn_def (Set.Icc t₂ 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃
      mHat qHat (fun _ ↦ 0)).mp hdyn
    have hm_eq := eq_of_hasDerivWithinAt_eq_on_Icc ht₂.le
      (fun t ht ↦ (hdyn' t ht).1) (fun t ht ↦ (hsol t ht).1) (by simp [hm2])
    have hq_eq := eq_of_hasDerivWithinAt_eq_on_Icc ht₂.le
      (fun t ht ↦ by rw [← hm_eq t ht]; exact (hdyn' t ht).2)
      (fun t ht ↦ (hsol t ht).2) (by simp [hq2])
    exact fun t ht ↦ ⟨hm_eq t ht, hq_eq t ht⟩
  · intro heq; have h2 := heq t₂ (Set.left_mem_Icc.mpr ht₂.le)
    refine ⟨by simpa using h2.1, by simpa using h2.2, ?_⟩
    rw [isScaledPowerAllocationOn_def]; intro t ht
    refine ⟨(hsol t ht).1.congr (fun u hu ↦ (heq u hu).1) (heq t ht).1, ?_⟩
    rw [(heq t ht).1]; exact (hsol t ht).2.congr (fun u hu ↦ (heq u hu).2) (heq t ht).2

end Dynamics

end Papers.arxiv_2208_08969

end
