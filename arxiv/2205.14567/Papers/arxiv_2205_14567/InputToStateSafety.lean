module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Anil Alan,
   Adam K. Kiss, Aaron D. Ames, and Gábor Orosz, "Input-to-State Safety with Input Delay in
   Longitudinal Vehicle Control", arXiv:2205.14567 (v1), https://arxiv.org/abs/2205.14567.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2205_14567.DelayFreeSafety
public import Papers.arxiv_2205_14567.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Delay-Free Tunable Input-to-State Safety

Formalization of Section 4.1 and the calculus estimates of Appendix A of `arXiv:2205.14567v1`
(*Input-to-State Safety with Input Delay in Longitudinal Vehicle Control*):

1. **Delay-Free Tunable Input-to-State Safety (`IsTISSfCBF`, `issfMargin`, `issfBarrier`,
   `issfSafeSet`, `tissfModify`)**:
   definition of TISSf-CBFs with tunable gain $\sigma : \mathbb{R} \to \mathbb{R}_{>0}$,
   thickened safe set $S_\delta = \{x \mid h(x) + \gamma(h(x), \delta) \ge 0\}$ with
   $\gamma(h, \delta) = -\alpha^{-1}(-\delta^2 / (4\sigma(h)))$, class-$\mathcal{K}_\infty$
   dependence on $\delta$, and the TISSf controller modification
   $u + \sigma(h(x)) L_g h^\top(t, x)$.
2. **Calculus of $h_\delta$ and Completing-the-Square Drift Estimate**:
   $C^1$ regularity of $h_\delta$, the derivative identity and sharp nonnegativity
   $\frac{\partial \gamma}{\partial r}(r, \delta) \ge 0$, completing-the-square lower bound on
   $\dot{h}(t, x, u + d)$, and Carathéodory comparison engine `issfSafeSet_invariant_along_shifted`.
3. **Delay-Free TISSf Safety Theorem (`safety_of_tissf_cbf`, `safety_of_tissf_cbfWith`)**:
   forward invariance of $S_\delta$ under arbitrary measurable disturbances bounded by $\delta$.

## Main declarations

- `Papers.arxiv_2205_14567.disturbedClosedLoopField`,
  `Papers.arxiv_2205_14567.IsTISSfCBFWith`, `Papers.arxiv_2205_14567.IsTISSfCBF`,
  `Papers.arxiv_2205_14567.issfMargin`, `Papers.arxiv_2205_14567.isClassKInf_issfMargin`,
  `Papers.arxiv_2205_14567.issfBarrier`, `Papers.arxiv_2205_14567.issfSafeSet`,
  `Papers.arxiv_2205_14567.tissfModify`.
- `Papers.arxiv_2205_14567.hasDerivAt_issfMargin`,
  `Papers.arxiv_2205_14567.deriv_issfMargin_nonneg`,
  `Papers.arxiv_2205_14567.contDiff_issfBarrier`,
  `Papers.arxiv_2205_14567.fderiv_issfBarrier_apply`,
  `Papers.arxiv_2205_14567.barrierDeriv_disturbed_ge`,
  `Papers.arxiv_2205_14567.issfBarrier_fderiv_nonneg_of_nonpos`,
  `Papers.arxiv_2205_14567.issfSafeSet_invariant_along_shifted`.
- `Papers.arxiv_2205_14567.safety_of_tissf_cbf`,
  `Papers.arxiv_2205_14567.safety_of_tissf_cbfWith`.

## Source correspondence

- `tds2022.tex`:
  Section 4.1 (Eqs. `(20)–(26)`, Definition 3
  `\label{eq:TISSf_CBF_condition}`, Theorem 3 `\label{thm:safety_disturbance}`, Eq. `(25)`
  `\label{eq:TISSf_condition}`, Eq. `(26)` `\label{eq:gamma}`) and Appendix A (Eqs. `(A.3)–(A.9)`).

## Formalization Notes

- Appendix A, unnumbered display Eq. `(A.4)` (`tds2022.tex`, lines 759–764 of `arXiv:2205.14567v1`):
  claims $\frac{\partial \gamma}{\partial h}(h(x_{\rm p}), \delta) > 0$. The sharp inequality
  $\frac{\partial \gamma}{\partial h}(h(x_{\rm p}), \delta) \ge 0$ (`deriv_issfMargin_nonneg`)
  yields $1 + \frac{\partial \gamma}{\partial h} \ge 1 > 0$; see
  `Papers/arxiv_2205_14567/DelayedInputToStateSafety.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2205_14567

/-! ## 1. Delay-Free Tunable Input-to-State Safety -/

section TISSfDefs

/-- Disturbed closed-loop vector field `f t x + g t x (k t x + d t)`. -/
def disturbedClosedLoopField {n m : ℕ} (f : ℝ → State n → State n)
    (g : ℝ → State n → (Input m →L[ℝ] State n))
    (k : ℝ → State n → Input m) (d : ℝ → Input m)
    (t : ℝ) (x : State n) : State n :=
  f t x + g t x (k t x + d t)

theorem disturbedClosedLoopField_def {n m : ℕ} (f : ℝ → State n → State n)
    (g : ℝ → State n → (Input m →L[ℝ] State n))
    (k : ℝ → State n → Input m) (d : ℝ → Input m)
    (t : ℝ) (x : State n) :
    disturbedClosedLoopField f g k d t x = f t x + g t x (k t x + d t) := by rfl

@[simp, grind =]
theorem disturbedClosedLoopField_apply {n m : ℕ} (f : ℝ → State n → State n)
    (g : ℝ → State n → (Input m →L[ℝ] State n))
    (k : ℝ → State n → Input m) (d : ℝ → Input m)
    (t : ℝ) (x : State n) :
    disturbedClosedLoopField f g k d t x = f t x + g t x (k t x + d t) := by rfl

@[simp]
theorem disturbedClosedLoopField_zero {n m : ℕ} (f : ℝ → State n → State n)
    (g : ℝ → State n → (Input m →L[ℝ] State n))
    (k : ℝ → State n → Input m) :
    disturbedClosedLoopField f g k 0 = closedLoopField f g k := by
  ext t x : 2
  simp only [disturbedClosedLoopField_apply, Pi.zero_apply, add_zero, closedLoopField_apply]

/-- Tunable input-to-state safe control barrier function (TISSf-CBF) condition with explicit
extended class-$\mathcal{K}_\infty$ witness `α`. -/
def IsTISSfCBFWith {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (σ α : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 σ ∧ (∀ r : ℝ, 0 < σ r) ∧ IsExtendedClassKInf α ∧
    ∀ t ≥ (0 : ℝ), ∀ x : State n,
      ((-α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 : ℝ) : EReal) <
        supBarrierDeriv h f g t x

/-- Function `h : State n → ℝ` is a **tunable input-to-state safe control barrier function
(TISSf-CBF)** for `(f, g)` with tunable gain `σ : ℝ → ℝ_{>0}` if there exists
$\alpha \in \mathcal{K}_{\infty}^{\rm e}$ such that
$\sup_{u \in \mathbb{R}^m} \dot{h}(t, x, u) > -\alpha(h(x)) + \sigma(h(x))\|L_g h(t, x)\|^2$
for all $t \ge 0$ and $x \in \mathbb{R}^n$. -/
def IsTISSfCBF {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (σ : ℝ → ℝ) : Prop :=
  ∃ α : ℝ → ℝ, IsTISSfCBFWith h f g σ α

theorem isTISSfCBFWith_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (σ α : ℝ → ℝ) :
    IsTISSfCBFWith h f g σ α =
      (ContDiff ℝ 1 σ ∧ (∀ r : ℝ, 0 < σ r) ∧ IsExtendedClassKInf α ∧
        ∀ t ≥ (0 : ℝ), ∀ x : State n,
          ((-α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 : ℝ) : EReal) <
            supBarrierDeriv h f g t x) := by rfl

theorem isTISSfCBF_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (σ : ℝ → ℝ) :
    IsTISSfCBF h f g σ = (∃ α : ℝ → ℝ, IsTISSfCBFWith h f g σ α) := by rfl

@[simp, grind =]
theorem isTISSfCBFWith_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {σ α : ℝ → ℝ} :
    IsTISSfCBFWith h f g σ α ↔
      ContDiff ℝ 1 σ ∧ (∀ r : ℝ, 0 < σ r) ∧ IsExtendedClassKInf α ∧
        ∀ t ≥ (0 : ℝ), ∀ x : State n,
          ((-α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 : ℝ) : EReal) <
            supBarrierDeriv h f g t x := by rfl

@[simp, grind =]
theorem isTISSfCBF_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {σ : ℝ → ℝ} :
    IsTISSfCBF h f g σ ↔ ∃ α : ℝ → ℝ, IsTISSfCBFWith h f g σ α := by rfl

/-- Every TISSf-CBF with witness `α` is in particular a delay-free CBF with witness `α`. -/
theorem IsTISSfCBFWith.isCBFWith {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {σ α : ℝ → ℝ} (htissf : IsTISSfCBFWith h f g σ α) :
    IsCBFWith h f g α := by
  obtain ⟨_, hσ_pos, hα, hcond⟩ := isTISSfCBFWith_iff.mp htissf
  refine isCBFWith_iff.mpr ⟨hα, fun t ht x _ ↦ ?_⟩
  have hle : (-α (h x) : ℝ) ≤ -α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 := by
    have hnn : 0 ≤ σ (h x) * ‖lieDerivG h g t x‖ ^ 2 :=
      mul_nonneg (hσ_pos (h x)).le (sq_nonneg _)
    linarith
  exact (EReal.coe_le_coe_iff.mpr hle).trans_lt (hcond t ht x)

/-- Every TISSf-CBF is in particular a delay-free CBF. -/
theorem IsTISSfCBF.isCBF {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {σ : ℝ → ℝ} (htissf : IsTISSfCBF h f g σ) :
    IsCBF h f g := by
  obtain ⟨α, hα⟩ := isTISSfCBF_iff.mp htissf
  exact isCBF_iff.mpr ⟨α, hα.isCBFWith⟩

/-- ISSf safety margin $\gamma(r, \delta) = -\alpha^{-1}(-\delta^2 / (4 \sigma(r)))$. -/
noncomputable def issfMargin {α : ℝ → ℝ} (hα : IsExtendedClassKInf α)
    (σ : ℝ → ℝ) (r δ : ℝ) : ℝ :=
  -hα.invFun (-(δ ^ 2) / (4 * σ r))

theorem issfMargin_def {α : ℝ → ℝ} (hα : IsExtendedClassKInf α)
    (σ : ℝ → ℝ) (r δ : ℝ) :
    issfMargin hα σ r δ = -hα.invFun (-(δ ^ 2) / (4 * σ r)) := by rfl

@[simp]
theorem issfMargin_zero_right {α : ℝ → ℝ} (hα : IsExtendedClassKInf α)
    (σ : ℝ → ℝ) (r : ℝ) :
    issfMargin hα σ r 0 = 0 := by
  simp only [issfMargin_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, hα.invFun_zero]

theorem issfMargin_nonneg {α : ℝ → ℝ} (hα : IsExtendedClassKInf α)
    {σ : ℝ → ℝ} {r : ℝ} (hσ : 0 < σ r) (δ : ℝ) :
    0 ≤ issfMargin hα σ r δ := by
  rw [issfMargin_def, neg_nonneg]
  have harg : -(δ ^ 2) / (4 * σ r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg δ)) (by positivity)
  exact (hα.isExtendedClassKInf_invFun.nonpos_iff).mpr harg

theorem issfMargin_mono_delta {α : ℝ → ℝ} (hα : IsExtendedClassKInf α)
    {σ : ℝ → ℝ} {r : ℝ} (hσ : 0 < σ r) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁₂ : δ₁ ≤ δ₂) :
    issfMargin hα σ r δ₁ ≤ issfMargin hα σ r δ₂ := by
  rw [issfMargin_def, issfMargin_def, neg_le_neg_iff]
  apply hα.strictMono_invFun.monotone
  have hsq : δ₁ ^ 2 ≤ δ₂ ^ 2 := sq_le_sq' (by linarith) hδ₁₂
  exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)

/-- For any `r` with `0 < σ r`, `δ ↦ issfMargin hα σ r δ` belongs to class $\mathcal{K}_\infty$. -/
theorem isClassKInf_issfMargin {α : ℝ → ℝ} (hα : IsExtendedClassKInf α)
    {σ : ℝ → ℝ} {r : ℝ} (hσ : 0 < σ r) :
    ODE.IsClassKInf (fun δ ↦ issfMargin hα σ r δ) := by
  have hcont : Continuous (fun δ : ℝ ↦ issfMargin hα σ r δ) :=
    (hα.continuous_invFun.comp
      ((continuous_pow 2).neg.div_const (4 * σ r))).neg
  refine ⟨⟨hcont.continuousOn, issfMargin_zero_right hα σ r, fun δ₁ hδ₁ δ₂ hδ₂ hlt ↦ ?_⟩, ?_⟩
  · dsimp only
    rw [issfMargin_def, issfMargin_def, neg_lt_neg_iff]
    apply hα.strictMono_invFun
    have hsq : δ₁ ^ 2 < δ₂ ^ 2 := sq_lt_sq' (by linarith [Set.mem_Ici.mp hδ₁]) hlt
    exact div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity)
  · have hquad : Tendsto (fun δ : ℝ ↦ -(δ ^ 2) / (4 * σ r)) atTop atBot := by
      have hpow : Tendsto (fun δ : ℝ ↦ δ ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      have hdiv : Tendsto (fun δ : ℝ ↦ δ ^ 2 / (4 * σ r)) atTop atTop :=
        hpow.atTop_div_const (by positivity)
      refine Tendsto.congr (fun δ ↦ ?_) (tendsto_neg_atTop_atBot.comp hdiv)
      simp only [Function.comp_apply, neg_div]
    exact tendsto_neg_atBot_atTop.comp (hα.isExtendedClassKInf_invFun.tendsto_atBot.comp hquad)

/-- Thickened ISSf barrier $h_\delta(x) = h(x) + \gamma(h(x), \delta)$. -/
noncomputable def issfBarrier {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) (σ : ℝ → ℝ) (δ : ℝ) (x : E) : ℝ :=
  h x + issfMargin hα σ (h x) δ

theorem issfBarrier_def {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) (σ : ℝ → ℝ) (δ : ℝ) (x : E) :
    issfBarrier h hα σ δ x = h x + issfMargin hα σ (h x) δ := by rfl

@[simp, grind =]
theorem issfBarrier_apply {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) (σ : ℝ → ℝ) (δ : ℝ) (x : E) :
    issfBarrier h hα σ δ x = h x + issfMargin hα σ (h x) δ := by rfl

theorem issfBarrier_zero {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) (σ : ℝ → ℝ) (x : E) :
    issfBarrier h hα σ 0 x = h x := by
  simp only [issfBarrier_apply, issfMargin_zero_right, add_zero]

theorem le_issfBarrier {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ} {δ : ℝ} {x : E} (hσ : 0 < σ (h x)) :
    h x ≤ issfBarrier h hα σ δ x := by
  rw [issfBarrier_apply]
  exact le_add_of_nonneg_right (issfMargin_nonneg hα hσ δ)

/-- Thickened ISSf safe set $S_\delta = \{x \mid h_\delta(x) \ge 0\}$. -/
noncomputable def issfSafeSet {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) (σ : ℝ → ℝ) (δ : ℝ) : Set E :=
  safeSet (issfBarrier h hα σ δ)

theorem issfSafeSet_def {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) (σ : ℝ → ℝ) (δ : ℝ) :
    issfSafeSet h hα σ δ = safeSet (issfBarrier h hα σ δ) := by rfl

@[simp, grind =]
theorem mem_issfSafeSet_iff {E : Type*} {h : E → ℝ} {α : ℝ → ℝ}
    {hα : IsExtendedClassKInf α} {σ : ℝ → ℝ} {δ : ℝ} {x : E} :
    x ∈ issfSafeSet h hα σ δ ↔ 0 ≤ issfBarrier h hα σ δ x := by
  rw [issfSafeSet_def, mem_safeSet_iff]

@[simp]
theorem issfSafeSet_zero {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) (σ : ℝ → ℝ) :
    issfSafeSet h hα σ 0 = safeSet h := by
  ext x
  simp only [mem_issfSafeSet_iff, issfBarrier_zero, mem_safeSet_iff]

/-- Inclusion $S \subseteq S_\delta$ for positive $\sigma$. -/
theorem safeSet_subset_issfSafeSet {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ} (hσ : ∀ r, 0 < σ r) (δ : ℝ) :
    safeSet h ⊆ issfSafeSet h hα σ δ :=
  fun x hx ↦
    mem_issfSafeSet_iff.mpr ((mem_safeSet_iff.mp hx).trans (le_issfBarrier h hα (hσ (h x))))

/-- Monotonicity $S_{\delta_1} \subseteq S_{\delta_2}$ for $0 \le \delta_1 \le \delta_2$. -/
theorem issfSafeSet_mono_delta {E : Type*} (h : E → ℝ) {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ} (hσ : ∀ r, 0 < σ r)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁₂ : δ₁ ≤ δ₂) :
    issfSafeSet h hα σ δ₁ ⊆ issfSafeSet h hα σ δ₂ := by
  intro x hx
  rw [mem_issfSafeSet_iff, issfBarrier_apply] at hx ⊢
  linarith [issfMargin_mono_delta hα (hσ (h x)) hδ₁ hδ₁₂]

/-- Closedness of $S_\delta$ for continuous `h` and positive continuous `σ`. -/
theorem isClosed_issfSafeSet {E : Type*} [TopologicalSpace E] {h : E → ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ} (hh : Continuous h)
    (hσ_cont : Continuous σ) (hσ_pos : ∀ r, 0 < σ r) (δ : ℝ) :
    IsClosed (issfSafeSet h hα σ δ) := by
  rw [issfSafeSet_def]
  apply isClosed_safeSet
  have heq : issfBarrier h hα σ δ =
      fun x ↦ h x + -hα.invFun (-(δ ^ 2) / (4 * σ (h x))) := by
    ext x
    rw [issfBarrier_apply, issfMargin_def]
  rw [heq]
  refine hh.add (hα.continuous_invFun.comp ?_).neg
  exact continuous_const.div (continuous_const.mul (hσ_cont.comp hh))
    fun x ↦ mul_ne_zero four_ne_zero (hσ_pos (h x)).ne'

/-- TISSf controller modification $u + \sigma(h(x)) L_g h^\top(t, x)$. -/
noncomputable def tissfModify {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (σ : ℝ → ℝ)
    (t : ℝ) (x : State n) (u : Input m) : Input m :=
  u + σ (h x) • lieDerivGTranspose h g t x

theorem tissfModify_def {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (σ : ℝ → ℝ)
    (t : ℝ) (x : State n) (u : Input m) :
    tissfModify h g σ t x u = u + σ (h x) • lieDerivGTranspose h g t x := by rfl

@[simp, grind =]
theorem tissfModify_apply {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (σ : ℝ → ℝ)
    (t : ℝ) (x : State n) (u : Input m) :
    tissfModify h g σ t x u = u + σ (h x) • lieDerivGTranspose h g t x := by rfl

/-- Adding $\sigma(h(x)) L_g h^\top(t, x)$ adds $\sigma(h(x)) \|L_g h(t, x)\|^2$ to $\dot{h}$. -/
theorem barrierDeriv_tissfModify {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (σ : ℝ → ℝ) (t : ℝ) (x : State n) (u : Input m) :
    barrierDeriv h f g t x (tissfModify h g σ t x u) =
      barrierDeriv h f g t x u + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 := by
  rw [tissfModify_apply, barrierDeriv_add_right, map_smul, smul_eq_mul,
    lieDerivG_lieDerivGTranspose]

end TISSfDefs

/-! ## 2. Calculus of $h_\delta$ and Completing-the-Square Drift Estimate -/

section AppendixCalculus

private noncomputable def issfScalarMap {α : ℝ → ℝ} (hα : IsExtendedClassKInf α)
    (σ : ℝ → ℝ) (δ r : ℝ) : ℝ :=
  r + issfMargin hα σ r δ

private lemma contDiff_issfMargin_arg {σ : ℝ → ℝ} (hσ_diff : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ r : ℝ, 0 < σ r) (δ : ℝ) :
    ContDiff ℝ 1 (fun r : ℝ ↦ -(δ ^ 2) / (4 * σ r)) :=
  contDiff_const.div (contDiff_const.mul hσ_diff)
    fun r ↦ mul_ne_zero four_ne_zero (hσ_pos r).ne'

/-- Smoothness `ContDiff ℝ 1` of the ISSf margin $r \mapsto \gamma(r, \delta)$. -/
theorem contDiff_issfMargin {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ}
    (hσ_diff : ContDiff ℝ 1 σ) (hσ_pos : ∀ r : ℝ, 0 < σ r)
    (hα_inv : ContDiff ℝ 1 hα.invFun) (δ : ℝ) :
    ContDiff ℝ 1 (fun r : ℝ ↦ issfMargin hα σ r δ) :=
  (hα_inv.comp (contDiff_issfMargin_arg hσ_diff hσ_pos δ)).neg

/-- Explicit derivative formula for $r \mapsto \gamma(r, \delta)$. -/
theorem hasDerivAt_issfMargin {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ}
    (hσ_diff : ContDiff ℝ 1 σ) (hσ_pos : ∀ r : ℝ, 0 < σ r)
    (hα_inv : ContDiff ℝ 1 hα.invFun) (δ r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ issfMargin hα σ s δ)
      (-(deriv hα.invFun (-(δ ^ 2) / (4 * σ r)) *
        (δ ^ 2 * deriv σ r / (4 * σ r ^ 2)))) r := by
  have hσ_pos_r : 0 < σ r := hσ_pos r
  have hσ_ne : σ r ≠ 0 := hσ_pos_r.ne'
  have hσ_at : HasDerivAt σ (deriv σ r) r :=
    (hσ_diff.differentiable one_ne_zero r).hasDerivAt
  have hden_at : HasDerivAt (fun s ↦ 4 * σ s) (4 * deriv σ r) r :=
    hσ_at.const_mul 4
  have hinv_at : HasDerivAt (fun s ↦ (4 * σ s)⁻¹)
      (-(4 * deriv σ r) / (4 * σ r) ^ 2) r :=
    hden_at.inv (mul_ne_zero four_ne_zero hσ_ne)
  have harg_at : HasDerivAt (fun s ↦ -(δ ^ 2) / (4 * σ s))
      (δ ^ 2 * deriv σ r / (4 * σ r ^ 2)) r := by
    have hmul := hinv_at.const_mul (-(δ ^ 2))
    have hfun_eq : (fun s ↦ -(δ ^ 2) * (4 * σ s)⁻¹) = (fun s ↦ -(δ ^ 2) / (4 * σ s)) := by
      ext s; rw [div_eq_mul_inv]
    have hval_eq : -(δ ^ 2) * (-(4 * deriv σ r) / (4 * σ r) ^ 2) =
        δ ^ 2 * deriv σ r / (4 * σ r ^ 2) := by
      field_simp
    rwa [hfun_eq, hval_eq] at hmul
  have hα_at : HasDerivAt hα.invFun (deriv hα.invFun (-(δ ^ 2) / (4 * σ r)))
      (-(δ ^ 2) / (4 * σ r)) :=
    (hα_inv.differentiable one_ne_zero _).hasDerivAt
  exact (hα_at.comp r harg_at).neg

/-- Sharp nonnegativity $\frac{\partial \gamma}{\partial r}(r, \delta) \ge 0$ under
$\sigma'(r) \le 0$. -/
theorem deriv_issfMargin_nonneg {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ}
    (hσ_diff : ContDiff ℝ 1 σ) (hσ_pos : ∀ r : ℝ, 0 < σ r)
    (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0)
    (hα_inv : ContDiff ℝ 1 hα.invFun) (δ r : ℝ) :
    0 ≤ deriv (fun s : ℝ ↦ issfMargin hα σ s δ) r := by
  have hd := hasDerivAt_issfMargin hα hσ_diff hσ_pos hα_inv δ r
  rw [hd.deriv]
  have hinv_nn : 0 ≤ deriv hα.invFun (-(δ ^ 2) / (4 * σ r)) :=
    hα.deriv_invFun_nonneg (hα_inv.differentiable one_ne_zero _).hasDerivAt
  have hfrac_nn : 0 ≤ -(δ ^ 2 * deriv σ r / (4 * σ r ^ 2)) := by
    rw [← neg_div, neg_mul_eq_mul_neg]
    exact div_nonneg (mul_nonneg (sq_nonneg δ) (neg_nonneg.mpr (hσ_deriv r)))
      (mul_nonneg (by norm_num) (sq_nonneg (σ r)))
  simpa only [neg_mul_eq_mul_neg] using mul_nonneg hinv_nn hfrac_nn

/-- Smoothness `ContDiff ℝ 1` of the thickened barrier
$h_\delta(x) = h(x) + \gamma(h(x), \delta)$. -/
theorem contDiff_issfBarrier {n : ℕ} {h : State n → ℝ} (hh : ContDiff ℝ 1 h)
    {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ}
    (hσ_diff : ContDiff ℝ 1 σ) (hσ_pos : ∀ r : ℝ, 0 < σ r)
    (hα_inv : ContDiff ℝ 1 hα.invFun) (δ : ℝ) :
    ContDiff ℝ 1 (issfBarrier h hα σ δ) := by
  have hscalar : ContDiff ℝ 1 (issfScalarMap hα σ δ) :=
    contDiff_id.add (contDiff_issfMargin hα hσ_diff hσ_pos hα_inv δ)
  have heq : issfBarrier h hα σ δ = issfScalarMap hα σ δ ∘ h := by
    ext x
    rw [issfBarrier_apply, Function.comp_apply, issfScalarMap]
  rw [heq]
  exact hscalar.comp hh

/-- Chain-rule factorization of $\nabla h_\delta(x) v$:
$\nabla h_\delta(x) v =
\bigl(1 + \frac{\partial \gamma}{\partial h}(h(x), \delta)\bigr) \nabla h(x) v$. -/
theorem fderiv_issfBarrier_apply {n : ℕ} {h : State n → ℝ} (hh : ContDiff ℝ 1 h)
    {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ}
    (hσ_diff : ContDiff ℝ 1 σ) (hσ_pos : ∀ r : ℝ, 0 < σ r)
    (hα_inv : ContDiff ℝ 1 hα.invFun) (δ : ℝ) (x v : State n) :
    fderiv ℝ (issfBarrier h hα σ δ) x v =
      (1 + deriv (fun s : ℝ ↦ issfMargin hα σ s δ) (h x)) * fderiv ℝ h x v := by
  have hd_margin : HasDerivAt (fun s : ℝ ↦ issfMargin hα σ s δ)
      (deriv (fun s : ℝ ↦ issfMargin hα σ s δ) (h x)) (h x) :=
    ((contDiff_issfMargin hα hσ_diff hσ_pos hα_inv δ).differentiable
      one_ne_zero (h x)).hasDerivAt
  have hd_scalar : HasDerivAt (issfScalarMap hα σ δ)
      (1 + deriv (fun s : ℝ ↦ issfMargin hα σ s δ) (h x)) (h x) :=
    (hasDerivAt_id (h x)).add hd_margin
  have hf_h : HasFDerivAt h (fderiv ℝ h x) x := (hh.differentiable one_ne_zero x).hasFDerivAt
  have heq : issfBarrier h hα σ δ = issfScalarMap hα σ δ ∘ h := by
    ext z
    rw [issfBarrier_apply, Function.comp_apply, issfScalarMap]
  have hf_comp : HasFDerivAt (issfBarrier h hα σ δ)
      ((1 + deriv (fun s : ℝ ↦ issfMargin hα σ s δ) (h x)) • fderiv ℝ h x) x := by
    rw [heq]
    exact hd_scalar.comp_hasFDerivAt x hf_h
  rw [hf_comp.fderiv, smul_apply, smul_eq_mul]

/-- Completing-the-square lower bound on $\dot{h}(t, x, u + d)$:
if $\dot{h}(t, x, u) \ge -\alpha(h(x)) + \sigma(h(x))\|L_g h(t, x)\|^2$ and $\|d\| \le \delta$, then
$\dot{h}(t, x, u + d) \ge -\alpha(h(x)) + \alpha(h(x) - h_\delta(x))$. -/
theorem barrierDeriv_disturbed_ge {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ} {t : ℝ} {x : State n}
    {u d : Input m} {δ : ℝ} (hσ_pos : 0 < σ (h x)) (hd : ‖d‖ ≤ δ)
    (hu : -α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 ≤ barrierDeriv h f g t x u) :
    -α (h x) + α (h x - issfBarrier h hα σ δ x) ≤ barrierDeriv h f g t x (u + d) := by
  have hadd : barrierDeriv h f g t x (u + d) =
      barrierDeriv h f g t x u + lieDerivG h g t x d :=
    barrierDeriv_add_right h f g t x u d
  have hcs : -(‖lieDerivG h g t x‖ * δ) ≤ lieDerivG h g t x d := by
    have h1 : |lieDerivG h g t x d| ≤ ‖lieDerivG h g t x‖ * δ :=
      (abs_lieDerivG_le_norm_mul h g t x d).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    linarith [neg_abs_le (lieDerivG h g t x d)]
  let s : ℝ := Real.sqrt (σ (h x))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hσ_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = σ (h x) := Real.sq_sqrt hσ_pos.le
  let L : ℝ := ‖lieDerivG h g t x‖
  have hsq_id : (s * L - δ / (2 * s)) ^ 2 =
      σ (h x) * L ^ 2 - L * δ + δ ^ 2 / (4 * σ (h x)) := by
    rw [← hs_sq]
    field_simp
    ring
  have hquad : -(δ ^ 2) / (4 * σ (h x)) ≤ σ (h x) * L ^ 2 - L * δ := by
    have hnn : 0 ≤ (s * L - δ / (2 * s)) ^ 2 := sq_nonneg _
    rw [hsq_id] at hnn
    linarith [show -(δ ^ 2) / (4 * σ (h x)) = -(δ ^ 2 / (4 * σ (h x))) by ring]
  have hα_sub : α (h x - issfBarrier h hα σ δ x) = -(δ ^ 2) / (4 * σ (h x)) := by
    have hsub : h x - issfBarrier h hα σ δ x = hα.invFun (-(δ ^ 2) / (4 * σ (h x))) := by
      rw [issfBarrier_apply, issfMargin_def]
      ring
    rw [hsub, hα.apply_invFun]
  linarith

/-- Nonnegativity of $\dot{h}_\delta(t, x, u + d)$ outside the interior of $S_\delta$
($h_\delta(x) \le 0$). -/
theorem issfBarrier_fderiv_nonneg_of_nonpos {n m : ℕ} {h : State n → ℝ}
    (hh : ContDiff ℝ 1 h) {f : ℝ → State n → State n}
    {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ}
    (hσ_diff : ContDiff ℝ 1 σ) (hσ_pos : ∀ r : ℝ, 0 < σ r)
    (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0) (hα_inv : ContDiff ℝ 1 hα.invFun)
    {t : ℝ} {x : State n} {u d : Input m} {δ : ℝ} (hd : ‖d‖ ≤ δ)
    (hu : -α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 ≤ barrierDeriv h f g t x u)
    (hx_nonpos : issfBarrier h hα σ δ x ≤ 0) :
    0 ≤ fderiv ℝ (issfBarrier h hα σ δ) x (f t x + g t x (u + d)) := by
  rw [fderiv_issfBarrier_apply hh hα hσ_diff hσ_pos hα_inv, ← barrierDeriv_eq_fderiv]
  have h1 : 0 ≤ 1 + deriv (fun s : ℝ ↦ issfMargin hα σ s δ) (h x) := by
    linarith [deriv_issfMargin_nonneg hα hσ_diff hσ_pos hσ_deriv hα_inv δ (h x)]
  have h2 : 0 ≤ barrierDeriv h f g t x (u + d) := by
    have hbd := barrierDeriv_disturbed_ge hα (hσ_pos (h x)) hd hu
    have hmono : α (h x) ≤ α (h x - issfBarrier h hα σ δ x) :=
      hα.strictMono.monotone (by linarith)
    linarith
  exact mul_nonneg h1 h2

/-- Unified Carathéodory comparison engine on $[0, \infty)$ for time-shifted disturbed trajectories:
if `y` solves `y'(r) = f(r + t₀, y(r)) + g(r + t₀, y(r))(u_eff(r) + d_eff(r))` with `y(0) ∈ S_δ`,
`‖d_eff(r)‖ ≤ δ`, and `u_eff(r)` satisfies the TISSf inequality at `(r + t₀, y(r))`, then
`y(r) ∈ S_δ` for all `r ≥ 0`. -/
theorem issfSafeSet_invariant_along_shifted {n m : ℕ} {h : State n → ℝ}
    (hh : ContDiff ℝ 1 h) {f : ℝ → State n → State n}
    {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ}
    (hσ_diff : ContDiff ℝ 1 σ) (hσ_pos : ∀ r : ℝ, 0 < σ r)
    (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0) (hα_inv : ContDiff ℝ 1 hα.invFun)
    {t₀ δ : ℝ} {y : ℝ → State n} {u_eff d_eff : ℝ → Input m}
    (hy_sol : IsCaratheodorySol
      (fun r z ↦ f (r + t₀) z + g (r + t₀) z (u_eff r + d_eff r)) y)
    (hy_int : ∀ T ≥ (0 : ℝ), IntegrableOn
      (fun r ↦ f (r + t₀) (y r) + g (r + t₀) (y r) (u_eff r + d_eff r)) (Icc 0 T))
    (hd_bd : ∀ r ≥ (0 : ℝ), ‖d_eff r‖ ≤ δ)
    (hu_tissf : ∀ r ≥ (0 : ℝ),
      -α (h (y r)) + σ (h (y r)) * ‖lieDerivG h g (r + t₀) (y r)‖ ^ 2 ≤
        barrierDeriv h f g (r + t₀) (y r) (u_eff r))
    (hy0 : y 0 ∈ issfSafeSet h hα σ δ) :
    ∀ r ≥ (0 : ℝ), y r ∈ issfSafeSet h hα σ δ := by
  intro T hT
  have hhδ : ContDiff ℝ 1 (issfBarrier h hα σ δ) :=
    contDiff_issfBarrier hh hα hσ_diff hσ_pos hα_inv δ
  let φ : ℝ → ℝ := fun r ↦ issfBarrier h hα σ δ (y r)
  let φ' : ℝ → ℝ := fun r ↦ fderiv ℝ (issfBarrier h hα σ δ) (y r)
    (f (r + t₀) (y r) + g (r + t₀) (y r) (u_eff r + d_eff r))
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    hhδ.continuous.comp_continuousOn (hy_sol.continuousOn_Icc T)
  have hφ0 : 0 ≤ φ 0 := mem_issfSafeSet_iff.mp hy0
  have hftc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → φ b - φ a = ∫ r in a..b, φ' r :=
    fun a b ha hab hbT ↦
      hy_sol.comp_integral_eq_sub ha hab ((hy_int T hT).mono_set (Icc_subset_Icc_right hbT)) hhδ
  have hnonneg : ∀ r ∈ Icc 0 T, φ r < 0 → 0 ≤ φ' r := fun r hr hφr ↦
    issfBarrier_fderiv_nonneg_of_nonpos hh hα hσ_diff hσ_pos hσ_deriv hα_inv
      (hd_bd r hr.1) (hu_tissf r hr.1) hφr.le
  exact mem_issfSafeSet_iff.mpr
    (nonneg_of_last_exit_integral_nonneg hφ_cont hφ0 hftc hnonneg T ⟨hT, le_rfl⟩)

end AppendixCalculus

/-! ## 3. Delay-Free TISSf Safety Theorem -/

section DelayFreeTISSf

private lemma integrableOn_disturbed_closedLoop {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {k : ℝ → State n → Input m} (hk_lip : LocallyLipschitz (uncurry k))
    {d : ℝ → Input m} (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    {δ : ℝ} (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    {x : ℝ → State n} (hx_cont : ContinuousOn x (Ici 0)) {T : ℝ} :
    IntegrableOn (fun s ↦ f s (x s) + g s (x s) (k s (x s) + d s)) (Icc 0 T) := by
  have hfk_cont : ContinuousOn (fun s ↦ f s (x s) + g s (x s) (k s (x s))) (Icc 0 T) := by
    have h0 : ContinuousOn (fun s ↦ closedLoopField f g k s (x s)) (Icc 0 T) :=
      (locallyLipschitz_closedLoopField hf hg hk_lip).continuous.comp_continuousOn
        (continuousOn_id.prodMk (hx_cont.mono Icc_subset_Ici_self))
    simpa only [closedLoopField_apply] using h0
  have hg_cont : ContinuousOn (fun s ↦ g s (x s)) (Icc 0 T) :=
    hg.continuous.comp_continuousOn (continuousOn_id.prodMk (hx_cont.mono Icc_subset_Ici_self))
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hd_meas_icc : AEStronglyMeasurable d (volume.restrict (Icc 0 T)) :=
    hd_meas.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
  have hgd_int : IntegrableOn (fun s ↦ g s (x s) (d s)) (Icc 0 T) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (((continuous_fst : Continuous fun p : (Input m →L[ℝ] State n) × Input m ↦ p.1).clm_apply
        continuous_snd).comp_aestronglyMeasurable
        ((hg_cont.aestronglyMeasurable measurableSet_Icc).prodMk hd_meas_icc))
      (max Mg 0 * max δ 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖g s (x s) (d s)‖
      _ ≤ ‖g s (x s)‖ * ‖d s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max Mg 0 * max δ 0 :=
          mul_le_mul ((hMg s hs).trans (le_max_left _ _))
            ((hd_bd s hs.1).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hsplit : (fun s ↦ f s (x s) + g s (x s) (k s (x s) + d s)) =
      fun s ↦ (f s (x s) + g s (x s) (k s (x s))) + g s (x s) (d s) := by
    ext s; simp only [map_add]; abel_nf
  rw [hsplit]
  exact hfk_cont.integrableOn_Icc.add hgd_int

/-- **Delay-Free TISSf Safety Theorem**:
If `h` is a TISSf-CBF for `(f, g)` with tunable gain `σ : ℝ → ℝ_{>0}` satisfying
$\sigma'(r) \le 0$ for all $r \in \mathbb{R}$, and $\alpha \in \mathcal{K}_{\infty}^{\rm e}$
has continuously differentiable inverse $\alpha^{-1}$, then any locally Lipschitz continuous
controller $k : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^m$ satisfying
$\dot{h}(t, x, k(t, x)) \ge -\alpha(h(x)) + \sigma(h(x)) \|L_g h(t, x)\|^2$ for all
$t \ge 0$ and $x \in \mathbb{R}^n$ renders $S_\delta$ forward invariant under all measurable
disturbances $d$ bounded by $\|d(t)\| \le \delta$ ($t \ge 0$). -/
theorem safety_of_tissf_cbf {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {σ α : ℝ → ℝ} {k : ℝ → State n → Input m} {d : ℝ → Input m}
    {δ : ℝ} {x : ℝ → State n}
    (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (htissf : IsTISSfCBF h f g σ)
    (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0) (hα : IsExtendedClassKInf α)
    (hα_inv : ContDiff ℝ 1 hα.invFun) (hk_lip : LocallyLipschitz (uncurry k))
    (hk_tissf : ∀ t ≥ (0 : ℝ), ∀ x : State n,
      -α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 ≤ barrierDeriv h f g t x (k t x))
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    (hx_sol : IsCaratheodorySol (disturbedClosedLoopField f g k d) x)
    (hx0 : x 0 ∈ issfSafeSet h hα σ δ) :
    ∀ t ≥ (0 : ℝ), x t ∈ issfSafeSet h hα σ δ := by
  obtain ⟨_, htissf_w⟩ := isTISSfCBF_iff.mp htissf
  obtain ⟨hσ_diff, hσ_pos, _, _⟩ := isTISSfCBFWith_iff.mp htissf_w
  have hx_sol' : IsCaratheodorySol
      (fun r z ↦ f (r + 0) z + g (r + 0) z (k r (x r) + d r)) x := by
    refine isCaratheodorySol_iff.mpr ⟨hx_sol.continuousOn, fun t ht ↦ ?_⟩
    rw [hx_sol.eq_add_intervalIntegral ht]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by
      simp only [add_zero, disturbedClosedLoopField_apply]
  have hx_int : ∀ T ≥ (0 : ℝ), IntegrableOn
      (fun r ↦ f (r + 0) (x r) + g (r + 0) (x r) (k r (x r) + d r)) (Icc 0 T) := by
    intro T _
    simpa only [add_zero] using
      integrableOn_disturbed_closedLoop hf hg hk_lip hd_meas hd_bd hx_sol.continuousOn
  exact issfSafeSet_invariant_along_shifted hh hα hσ_diff hσ_pos hσ_deriv hα_inv
    hx_sol' hx_int hd_bd (fun r hr ↦ by simpa only [add_zero] using hk_tissf r hr (x r)) hx0

/-- Same-$\alpha$ variant of `safety_of_tissf_cbf`. -/
theorem safety_of_tissf_cbfWith {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {σ α : ℝ → ℝ} {k : ℝ → State n → Input m} {d : ℝ → Input m}
    {δ : ℝ} {x : ℝ → State n}
    (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (htissf : IsTISSfCBFWith h f g σ α)
    (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0)
    (hα_inv : ContDiff ℝ 1 (isTISSfCBFWith_iff.mp htissf).2.2.1.invFun)
    (hk_lip : LocallyLipschitz (uncurry k))
    (hk_tissf : ∀ t ≥ (0 : ℝ), ∀ x : State n,
      -α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 ≤ barrierDeriv h f g t x (k t x))
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    (hx_sol : IsCaratheodorySol (disturbedClosedLoopField f g k d) x)
    (hx0 : x 0 ∈ issfSafeSet h (isTISSfCBFWith_iff.mp htissf).2.2.1 σ δ) :
    ∀ t ≥ (0 : ℝ), x t ∈ issfSafeSet h (isTISSfCBFWith_iff.mp htissf).2.2.1 σ δ :=
  safety_of_tissf_cbf hh hf hg (isTISSfCBF_iff.mpr ⟨α, htissf⟩) hσ_deriv
    (isTISSfCBFWith_iff.mp htissf).2.2.1 hα_inv hk_lip hk_tissf hd_meas hd_bd hx_sol hx0

end DelayFreeTISSf

end Papers.arxiv_2205_14567
