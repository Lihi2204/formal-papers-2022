module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.Defs
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diffusionless Nutrient Consumption ODEs: Conservation, Bounds, and Well-Posedness

Exact exponential representations, entropy conservation (`\eqref{nd:idQ}`), uniform bounds,
Hopf--Cole transform (`\eqref{nd:phieps}`), global ODE existence/uniqueness on
$[0, \infty) \times \mathbb{R}$, and initial-data assumptions (`\eqref{nd:as1}`--`\eqref{nd:as2}`)
for the diffusionless system of Jabin and Perthame (`arXiv:2209.00100`).

## Main declarations

- `Papers.arxiv_2209_00100.noDiffPhi`: Hopf--Cole transform $\varphi_\varepsilon = \varepsilon
  \ln u$.
- `Papers.arxiv_2209_00100.IsNoDiffSol.u_eq_exp`,
  `Papers.arxiv_2209_00100.IsNoDiffSol.v_eq_exp`: exact
  exponential solution formulas on $[0, \infty)$.
- `Papers.arxiv_2209_00100.IsNoDiffSol.entropyQ_conserved`: conservation of $\varepsilon u +
  Q_\mu(v)$.
- `Papers.arxiv_2209_00100.exists_uniform_bounds_of_entropyQ_le`,
  `Papers.arxiv_2209_00100.exists_uniform_integral_u_bound`,
  `Papers.arxiv_2209_00100.exists_uniform_phi_deriv_bound`: $\varepsilon$-uniform bounds.
- `Papers.arxiv_2209_00100.exists_isNoDiffSol`, `Papers.arxiv_2209_00100.eq_of_isNoDiffSol`:
  global existence and
  uniqueness on $[0, \infty) \times \mathbb{R}$.
- `Papers.arxiv_2209_00100.IsNoDiffInitAssump`: initial assumptions
  `\eqref{nd:as1}`--`\eqref{nd:as2}`.

## Source correspondence (`arXiv:2209.00100`)

- `nd:idQ`, `nd:phieps`, `nd:as1`, `nd:as2` — `IsNoDiffSol.entropyQ_conserved`, `noDiffPhi`,
  `IsNoDiffSol.hasDerivWithinAt_noDiffPhi`, and `IsNoDiffInitAssump`.
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### Conserved quantity, positivity, and Hopf--Cole transform -/

/-- The Hopf--Cole transform $\varphi_\varepsilon(t, x) = \varepsilon \ln u(t, x)$. -/
def noDiffPhi (ε : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ε * Real.log (u t x)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.noDiffPhi`. -/
lemma noDiffPhi_def (ε : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    noDiffPhi ε u t x = ε * Real.log (u t x) := by rfl

lemma intervalIntegrable_of_continuousOn_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  (uIcc_of_le hab ▸ hf).intervalIntegrable

private lemma eq_mul_exp_of_hasDerivWithinAt_Icc {T : ℝ} (hT : 0 ≤ T) {f c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 T))
    (hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (c s * f s) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t = f 0 * Real.exp (∫ s in (0 : ℝ)..t, c s) := by
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, c s
  have hI_cont : ContinuousOn I (Icc 0 T) := by
    have hi : IntegrableOn c (uIcc 0 T) volume := uIcc_of_le hT ▸ hc.integrableOn_Icc
    simpa [I, uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hi
  let k : ℝ → ℝ := fun s ↦ f s * Real.exp (-I s)
  have hk_cont : ContinuousOn k (Icc 0 T) :=
    (ContinuousOn.mul (fun s hs ↦ (hf s hs).continuousWithinAt)
      (Real.continuous_exp.comp_continuousOn hI_cont.neg))
  have hk_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt k 0 (Ici s) s := fun s hs ↦ by
    have hint := intervalIntegrable_of_continuousOn_Icc hs.1
      (hc.mono (Icc_subset_Icc_right hs.2.le))
    have hI : HasDerivWithinAt (fun r ↦ ∫ y in (0 : ℝ)..r, c y) (c s) (Ici s) s :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        ⟨Icc 0 T, Icc_mem_nhdsGT_of_mem hs, hc.aestronglyMeasurable measurableSet_Icc⟩
        ((hc s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hs))
    have hfs := (hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    convert hfs.mul (hI.neg.exp) using 1; ring
  have hkt : k t = k 0 := constant_of_has_deriv_right_zero hk_cont hk_deriv t ht
  have hk0 : k 0 = f 0 := by simp [k, I]
  rw [hk0] at hkt; dsimp only [k] at hkt
  calc f t = (f t * Real.exp (-I t)) * Real.exp (I t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = f 0 * Real.exp (∫ s in (0 : ℝ)..t, c s) := by rw [hkt]

private lemma noDiff_Icc_entropyQ_conserved {ε μ T : ℝ} (hε : ε ≠ 0) {u v : ℝ → ℝ}
    (hv₀ : 0 < v 0)
    (hdu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (ε⁻¹ * u s * (v s - μ)) (Icc 0 T) s)
    (hdv : ∀ s ∈ Icc 0 T, HasDerivWithinAt v (-(u s * v s)) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ε * u t + entropyQ μ (v t) = entropyQ μ (v 0) + ε * u 0 := by
  have hucont : ContinuousOn u (Icc 0 T) := fun s hs ↦ (hdu s hs).continuousWithinAt
  have hv_pos : ∀ s ∈ Icc 0 T, 0 < v s := fun s hs ↦ by
    have hve := eq_mul_exp_of_hasDerivWithinAt_Icc (ht.1.trans ht.2) hucont.neg
      (fun r hr ↦ by simpa [mul_comm, neg_mul] using hdv r hr) hs
    rw [hve]; exact mul_pos hv₀ (Real.exp_pos _)
  let E : ℝ → ℝ := fun s ↦ ε * u s + entropyQ μ (v s)
  have hE_cont : ContinuousOn E (Icc 0 T) := (continuousOn_const.mul hucont).add fun s hs ↦
    (hasDerivAt_entropyQ μ (hv_pos s hs).ne').continuousAt.comp_continuousWithinAt
      (hdv s hs).continuousWithinAt
  have hE_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt E 0 (Ici s) s := fun s hs ↦ by
    have hs' := Ico_subset_Icc_self hs
    have hdv_s := (hdv s hs').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have hdu_s := (hdu s hs').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have hq := (hasDerivAt_entropyQ μ (hv_pos s hs').ne').comp_hasDerivWithinAt s hdv_s
    have h0 : ε * (ε⁻¹ * u s * (v s - μ)) + (1 - μ / v s) * -(u s * v s) = 0 := by
      have hv0 := (hv_pos s hs').ne'; field_simp; ring
    rw [← h0]; exact ((hdu_s.const_mul ε).add hq).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ rfl) rfl
  simpa [E, add_comm] using constant_of_has_deriv_right_zero hE_cont hE_deriv t ht

lemma continuousOn_u_Icc {ε μ T : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) (x : ℝ) : ContinuousOn (fun s ↦ u s x) (Icc 0 T) :=
  fun _ hs ↦ (h.hasDerivWithinAt_u x hs.1).continuousWithinAt.mono Icc_subset_Ici_self

lemma continuousOn_v_Icc {ε μ T : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) (x : ℝ) : ContinuousOn (fun s ↦ v s x) (Icc 0 T) :=
  fun _ hs ↦ (h.hasDerivWithinAt_v x hs.1).continuousWithinAt.mono Icc_subset_Ici_self

/-- Exact exponential representation of `u` for a diffusionless solution on $[0, \infty)$. -/
lemma IsNoDiffSol.u_eq_exp {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    u t x = u₀ x * Real.exp (ε⁻¹ * ∫ s in (0 : ℝ)..t, (v s x - μ)) := by
  have hvc : ContinuousOn (fun s ↦ ε⁻¹ * (v s x - μ)) (Icc 0 t) :=
    continuousOn_const.mul ((continuousOn_v_Icc h x).sub continuousOn_const)
  have hres := eq_mul_exp_of_hasDerivWithinAt_Icc ht hvc
    (fun s hs ↦ by convert (h.hasDerivWithinAt_u x hs.1).mono Icc_subset_Ici_self using 1; ring)
    ⟨ht, le_rfl⟩
  rwa [h.u_zero x, intervalIntegral.integral_const_mul] at hres

/-- Exact exponential representation of `v` for a diffusionless solution on $[0, \infty)$. -/
lemma IsNoDiffSol.v_eq_exp {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    v t x = v₀ x * Real.exp (-∫ s in (0 : ℝ)..t, u s x) := by
  have huc : ContinuousOn (fun s ↦ -u s x) (Icc 0 t) := (continuousOn_u_Icc h x).neg
  have hres := eq_mul_exp_of_hasDerivWithinAt_Icc ht huc
    (fun s hs ↦ by convert (h.hasDerivWithinAt_v x hs.1).mono Icc_subset_Ici_self using 1; ring)
    ⟨ht, le_rfl⟩
  rwa [h.v_zero x, intervalIntegral.integral_neg] at hres

/-- Strict positivity of `u t x` for `t ≥ 0` when `0 < u₀ x`. -/
lemma IsNoDiffSol.u_pos {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hu₀ : 0 < u₀ x) {t : ℝ} (ht : 0 ≤ t) :
    0 < u t x := by rw [h.u_eq_exp x ht]; exact mul_pos hu₀ (Real.exp_pos _)

/-- Strict positivity of `v t x` for `t ≥ 0` when `0 < v₀ x`. -/
lemma IsNoDiffSol.v_pos {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hv₀ : 0 < v₀ x) {t : ℝ} (ht : 0 ≤ t) :
    0 < v t x := by rw [h.v_eq_exp x ht]; exact mul_pos hv₀ (Real.exp_pos _)

/-- Nonnegativity of `u t x` for `t ≥ 0` when `0 ≤ u₀ x`. -/
lemma IsNoDiffSol.u_nonneg {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hu₀ : 0 ≤ u₀ x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ u t x := by rw [h.u_eq_exp x ht]; exact mul_nonneg hu₀ (Real.exp_pos _).le

/-- Nonnegativity of `v t x` for `t ≥ 0` when `0 ≤ v₀ x`. -/
lemma IsNoDiffSol.v_nonneg {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hv₀ : 0 ≤ v₀ x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ v t x := by rw [h.v_eq_exp x ht]; exact mul_nonneg hv₀ (Real.exp_pos _).le

/-- Nutrient concentration `t ↦ v t x` is antitone on `[0, ∞)` for nonnegative initial data. -/
lemma IsNoDiffSol.v_antitoneOn {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hu₀ : 0 ≤ u₀ x) (hv₀ : 0 ≤ v₀ x) :
    AntitoneOn (fun t ↦ v t x) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle; dsimp only; rw [h.v_eq_exp x ht₁, h.v_eq_exp x ht₂]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hv₀
  refine intervalIntegral.integral_mono_interval le_rfl ht₁ hle ?_
    (intervalIntegrable_of_continuousOn_Icc (ht₁.trans hle) (continuousOn_u_Icc h x))
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun s hs ↦ h.u_nonneg hu₀ hs.1.le

/-- Pointwise upper bound `v t x ≤ v₀ x` for `t ≥ 0`. -/
lemma IsNoDiffSol.v_le_v0 {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hu₀ : 0 ≤ u₀ x) (hv₀ : 0 ≤ v₀ x)
    {t : ℝ} (ht : 0 ≤ t) : v t x ≤ v₀ x := by
  simpa only [h.v_zero x] using h.v_antitoneOn hu₀ hv₀ (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht

/-- Exact entropy conservation identity (`\eqref{nd:idQ}`):
$\varepsilon u(t, x) + Q_\mu(v(t, x)) = Q_\mu(v_0(x)) + \varepsilon u_0(x)$ for all $t \ge 0$. -/
theorem IsNoDiffSol.entropyQ_conserved {ε μ : ℝ} (hε : ε ≠ 0) {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hv₀ : 0 < v₀ x) {t : ℝ} (ht : 0 ≤ t) :
    ε * u t x + entropyQ μ (v t x) = entropyQ μ (v₀ x) + ε * u₀ x := by
  have hres := noDiff_Icc_entropyQ_conserved hε (by simpa only [h.v_zero x] using hv₀)
    (fun s hs ↦ (h.hasDerivWithinAt_u x hs.1).mono Icc_subset_Ici_self)
    (fun s hs ↦ (h.hasDerivWithinAt_v x hs.1).mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩
  simpa only [h.u_zero x, h.v_zero x] using hres

/-- Integral identity $\int_0^T u(s, x)\,ds = \ln v_0(x) - \ln v(T, x)$ for $T \ge 0$. -/
lemma IsNoDiffSol.integral_u_eq_log_sub_log {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hv₀ : 0 < v₀ x) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, u s x = Real.log (v₀ x) - Real.log (v T x) := by
  have hlog : Real.log (v T x) = Real.log (v₀ x) - ∫ s in (0 : ℝ)..T, u s x := by
    rw [h.v_eq_exp x hT, Real.log_mul hv₀.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  linarith

/-- Uniform positive lower and upper bounds `v_m ≤ v(t, x) ≤ v_M` depending only on `μ > 0`
and `Q_M` when $Q_\mu(v_0(x)) + \varepsilon u_0(x) \le Q_M$. -/
theorem exists_uniform_bounds_of_entropyQ_le {μ QM : ℝ} (hμ : 0 < μ) :
    ∃ vm vM : ℝ, 0 < vm ∧ vm ≤ vM ∧
      ∀ {ε : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ},
        0 < ε → IsNoDiffSol ε μ u₀ v₀ u v →
        ∀ {x : ℝ}, 0 < u₀ x → 0 < v₀ x → entropyQ μ (v₀ x) + ε * u₀ x ≤ QM →
        ∀ {t : ℝ}, 0 ≤ t → vm ≤ v t x ∧ v t x ≤ vM := by
  obtain ⟨B, _, hbd⟩ := exists_bound_of_entropyQTilde_le hμ QM
  refine ⟨Real.exp (-B), Real.exp B, Real.exp_pos _, Real.exp_le_exp.mpr (by linarith), ?_⟩
  intro ε u₀ v₀ u v hε hSol x hu₀ hv₀ hQ t ht
  have hvpos := hSol.v_pos hv₀ ht; have hcon := hSol.entropyQ_conserved hε.ne' hv₀ ht
  have hQle : entropyQTilde μ (Real.log (v t x)) ≤ QM := by
    rw [← entropyQ_eq_entropyQTilde_log μ hvpos]; linarith [mul_pos hε (hSol.u_pos hu₀ ht)]
  have habs := abs_le.mp (hbd _ hQle)
  exact ⟨by simpa [Real.exp_log hvpos] using Real.exp_le_exp.mpr habs.1,
    by simpa [Real.exp_log hvpos] using Real.exp_le_exp.mpr habs.2⟩

/-- Uniform bound on $\int_0^T u(s, x)\,ds$ independent of $\varepsilon, T, x$ under the
initial energy bound $Q_\mu(v_0(x)) + \varepsilon u_0(x) \le Q_M$. -/
theorem exists_uniform_integral_u_bound {μ QM : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ},
        0 < ε → IsNoDiffSol ε μ u₀ v₀ u v →
        ∀ {x : ℝ}, 0 < u₀ x → 0 < v₀ x → entropyQ μ (v₀ x) + ε * u₀ x ≤ QM →
        ∀ {T : ℝ}, 0 ≤ T → ∫ s in (0 : ℝ)..T, u s x ≤ C := by
  obtain ⟨vm, vM, hvm_pos, hvm_le, hbd⟩ :=
    exists_uniform_bounds_of_entropyQ_le (μ := μ) (QM := QM) hμ
  refine ⟨Real.log vM - Real.log vm, sub_nonneg.mpr (Real.log_le_log hvm_pos hvm_le), ?_⟩
  intro ε u₀ v₀ u v hε hSol x hu₀ hv₀ hQ T hT
  rw [hSol.integral_u_eq_log_sub_log hv₀ hT]
  have h0 := hbd hε hSol hu₀ hv₀ hQ (t := 0) le_rfl; rw [hSol.v_zero x] at h0
  exact sub_le_sub (Real.log_le_log hv₀ h0.2)
    (Real.log_le_log hvm_pos (hbd hε hSol hu₀ hv₀ hQ hT).1)

/-- Integral formula for the Hopf--Cole transform $\varphi_\varepsilon(t, x)$ on $[0, \infty)$. -/
lemma IsNoDiffSol.noDiffPhi_eq {ε μ : ℝ} (hε : ε ≠ 0) {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hu₀ : 0 < u₀ x) {t : ℝ} (ht : 0 ≤ t) :
    noDiffPhi ε u t x = ε * Real.log (u₀ x) + ∫ s in (0 : ℝ)..t, (v s x - μ) := by
  rw [noDiffPhi_def, h.u_eq_exp x ht, Real.log_mul hu₀.ne' (Real.exp_pos _).ne',
    Real.log_exp, mul_add, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]

/-- The Hopf--Cole transform satisfies $\partial_t \varphi_\varepsilon(t, x) = v(t, x) - \mu$
within $[0, \infty)$ (`\eqref{nd:phieps}`). -/
lemma IsNoDiffSol.hasDerivWithinAt_noDiffPhi {ε μ : ℝ} (hε : ε ≠ 0)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) {x : ℝ} (hu₀ : 0 < u₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ noDiffPhi ε u s x) (v t x - μ) (Ici 0) t := by
  have hvcont : ContinuousOn (fun s ↦ v s x - μ) (Ici 0) :=
    ContinuousOn.sub (fun s hs ↦ (h.hasDerivWithinAt_v x hs).continuousWithinAt) continuousOn_const
  have hint := intervalIntegrable_of_continuousOn_Icc ht (hvcont.mono Icc_subset_Ici_self)
  have hI : HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, (v r x - μ)) (v t x - μ) (Ici 0) t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hmeas : StronglyMeasurableAtFilter (fun s ↦ v s x - μ) (𝓝[>] 0) volume :=
        ⟨Ici 0, mem_nhdsWithin.mpr ⟨univ, isOpen_univ, mem_univ _,
          fun y (hy : y ∈ univ ∩ Ioi 0) ↦ hy.2.le⟩,
          hvcont.aestronglyMeasurable measurableSet_Ici⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
        ((hvcont 0 le_rfl).mono Ioi_subset_Ici_self)
    · have hnhds : Ici 0 ∈ 𝓝 t := Ici_mem_nhds ht_pos
      exact (intervalIntegral.integral_hasDerivAt_right hint
        ⟨Ici 0, hnhds, hvcont.aestronglyMeasurable measurableSet_Ici⟩
        ((hvcont t ht).continuousAt hnhds)).hasDerivWithinAt
  refine (hI.const_add (ε * Real.log (u₀ x))).congr_of_eventuallyEq_of_mem ?_ ht
  exact eventually_nhdsWithin_of_forall fun s hs ↦ h.noDiffPhi_eq hε hu₀ hs

/-- Uniform bound on $|\partial_t \varphi_\varepsilon(t, x)| = |v(t, x) - \mu|$ under the
initial energy bound $Q_\mu(v_0(x)) + \varepsilon u_0(x) \le Q_M$. -/
theorem exists_uniform_phi_deriv_bound {μ QM : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ},
        0 < ε → IsNoDiffSol ε μ u₀ v₀ u v →
        ∀ {x : ℝ}, 0 < u₀ x → 0 < v₀ x → entropyQ μ (v₀ x) + ε * u₀ x ≤ QM →
        ∀ {t : ℝ}, 0 ≤ t → |v t x - μ| ≤ C := by
  obtain ⟨vm, vM, _, _, hbd⟩ := exists_uniform_bounds_of_entropyQ_le (μ := μ) (QM := QM) hμ
  refine ⟨max |vm - μ| |vM - μ|, le_max_of_le_left (abs_nonneg _), ?_⟩
  intro ε u₀ v₀ u v hε hSol x hu₀ hv₀ hQ t ht
  have hv := hbd hε hSol hu₀ hv₀ hQ ht; rw [abs_le]
  exact ⟨by linarith [neg_abs_le (vm - μ), le_max_left |vm - μ| |vM - μ|, hv.1],
    by linarith [le_abs_self (vM - μ), le_max_right |vm - μ| |vM - μ|, hv.2]⟩

/-! ### Global ODE existence and uniqueness via clamped Lipschitz fields -/

/-- Symmetric truncation of a real scalar $z$ to the interval $[-M, M]$. -/
def clampR (M z : ℝ) : ℝ := max (-M) (min M z)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.clampR`. -/
lemma clampR_def (M z : ℝ) : clampR M z = max (-M) (min M z) := by rfl

private lemma clampR_eq_self {M z : ℝ} (hlo : -M ≤ z) (hhi : z ≤ M) : clampR M z = z := by
  rw [clampR, min_eq_right hhi, max_eq_right hlo]

private lemma abs_clampR_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |clampR M z| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_clampR_sub_clampR_le (M x y : ℝ) : |clampR M x - clampR M y| ≤ |x - y| :=
  ((abs_max_sub_max_le_max (-M) (min M x) (-M) (min M y)).trans_eq
    (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])).trans
    ((abs_min_sub_min_le_max M x M y).trans_eq
      (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]))

/-- Clamped Lipschitz vector field $(\varepsilon^{-1}\bar{u}(\bar{v}-\mu), -\bar{u}\bar{v})$
for the diffusionless nutrient consumption ODE system. -/
def clampedNoDiffField (ε μ M : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (ε⁻¹ * clampR M p.1 * (clampR M p.2 - μ), -(clampR M p.1 * clampR M p.2))

/-- Definitional unfolding of `Papers.arxiv_2209_00100.clampedNoDiffField`. -/
lemma clampedNoDiffField_def (ε μ M : ℝ) (p : ℝ × ℝ) :
    clampedNoDiffField ε μ M p =
      (ε⁻¹ * clampR M p.1 * (clampR M p.2 - μ), -(clampR M p.1 * clampR M p.2)) := by rfl

private lemma clampedNoDiffField_eq {ε μ M : ℝ} {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Icc (-M) M) (hp2 : p.2 ∈ Icc (-M) M) :
    clampedNoDiffField ε μ M p = (ε⁻¹ * p.1 * (p.2 - μ), -(p.1 * p.2)) := by
  simp only [clampedNoDiffField, clampR_eq_self hp1.1 hp1.2, clampR_eq_self hp2.1 hp2.2]

lemma lipschitzWith_clampedNoDiffField (ε μ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith (max (|ε⁻¹| * (2 * M + |μ|)) (2 * M)).toNNReal (clampedNoDiffField ε μ M) := by
  let K : ℝ := max (|ε⁻¹| * (2 * M + |μ|)) (2 * M)
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.coe_toNNReal K (le_max_of_le_right (by positivity)), Prod.dist_eq, Prod.dist_eq]
  simp only [Real.dist_eq]
  set u₁ := clampR M p.1; set v₁ := clampR M p.2; set u₂ := clampR M q.1; set v₂ := clampR M q.2
  have hv₁ := abs_clampR_le hM p.2; have hu₂ := abs_clampR_le hM q.1
  have hdu := (abs_clampR_sub_clampR_le M p.1 q.1).trans (le_max_left _ |p.2 - q.2|)
  have hdv := (abs_clampR_sub_clampR_le M p.2 q.2).trans (le_max_right |p.1 - q.1| _)
  have hd_nn : 0 ≤ max |p.1 - q.1| |p.2 - q.2| := le_trans (abs_nonneg _) hdu
  refine max_le ?_ ?_ <;> rw [clampedNoDiffField, clampedNoDiffField]
  · rw [show ε⁻¹ * u₁ * (v₁ - μ) - ε⁻¹ * u₂ * (v₂ - μ) =
      ε⁻¹ * ((u₁ - u₂) * (v₁ - μ) + u₂ * (v₁ - v₂)) by ring, abs_mul]
    have hsum : |(u₁ - u₂) * (v₁ - μ) + u₂ * (v₁ - v₂)| ≤
        (2 * M + |μ|) * max |p.1 - q.1| |p.2 - q.2| := by
      have hvm : |v₁ - μ| ≤ M + |μ| := (abs_sub v₁ μ).trans (add_le_add hv₁ le_rfl)
      calc |(u₁ - u₂) * (v₁ - μ) + u₂ * (v₁ - v₂)|
          ≤ |u₁ - u₂| * |v₁ - μ| + |u₂| * |v₁ - v₂| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ max |p.1 - q.1| |p.2 - q.2| * (M + |μ|) + M * max |p.1 - q.1| |p.2 - q.2| :=
            add_le_add (mul_le_mul hdu hvm (abs_nonneg _) hd_nn)
              (mul_le_mul hu₂ hdv (abs_nonneg _) hM)
        _ = (2 * M + |μ|) * max |p.1 - q.1| |p.2 - q.2| := by ring
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hd_nn)
  · rw [show -(u₁ * v₁) - -(u₂ * v₂) = -((u₁ - u₂) * v₁ + u₂ * (v₁ - v₂)) by ring, abs_neg]
    calc |(u₁ - u₂) * v₁ + u₂ * (v₁ - v₂)| ≤ |u₁ - u₂| * |v₁| + |u₂| * |v₁ - v₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ max |p.1 - q.1| |p.2 - q.2| * M + M * max |p.1 - q.1| |p.2 - q.2| :=
          add_le_add (mul_le_mul hdu hv₁ (abs_nonneg _) hd_nn)
            (mul_le_mul hu₂ hdv (abs_nonneg _) hM)
      _ = (2 * M) * max |p.1 - q.1| |p.2 - q.2| := by ring
      _ ≤ K * max |p.1 - q.1| |p.2 - q.2| := mul_le_mul_of_nonneg_right (le_max_right _ _) hd_nn

private lemma globalSolution_noDiff_stays_in_box {ε μ M : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hM : 0 ≤ M) {u₀ v₀ : ℝ} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    {vM uM : ℝ} (hvM_lt : vM < M) (huM_lt : uM < M)
    (hv_imp : ∀ w, 0 < w → entropyQ μ w ≤ entropyQ μ v₀ + ε * u₀ → w ≤ vM)
    (hu_imp : (entropyQ μ v₀ + ε * u₀ - entropyQ μ μ) / ε ≤ uM)
    (hu0_le : u₀ ≤ uM) (hv0_le : v₀ ≤ vM) :
    let hLip := lipschitzWith_clampedNoDiffField ε μ hM
    let γ := ODE.globalSolution (clampedNoDiffField ε μ M) hLip (u₀, v₀)
    ∀ t ≥ 0, (γ t).1 ∈ Ioo 0 M ∧ (γ t).2 ∈ Ioo 0 M := by
  intro hLip γ; have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply _ hLip _
  let E : Set ℝ := {t : ℝ | 0 ≤ t ∧ ¬ ((γ t).1 ∈ Ioo 0 M ∧ (γ t).2 ∈ Ioo 0 M)}
  have hE_empty : E = ∅ := by
    by_contra hne; have hne' : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hE_closed : IsClosed E := isClosed_Ici.inter
      ((isOpen_Ioo.preimage (continuous_fst.comp hγ_cont)).inter
        (isOpen_Ioo.preimage (continuous_snd.comp hγ_cont))).isClosed_compl
    have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1⟩
    let t₀ := sInf E; have ht₀_mem : t₀ ∈ E := hE_closed.csInf_mem hne' hE_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ ht₀_mem.2 <| by
      have h0' : γ t₀ = (u₀, v₀) := by rw [← h0]; exact ODE.globalSolution_zero _ hLip _
      rw [h0']; exact ⟨⟨hu₀, hu0_le.trans_lt huM_lt⟩, ⟨hv₀, hv0_le.trans_lt hvM_lt⟩⟩
    have hbefore : ∀ s ∈ Ico 0 t₀, (γ s).1 ∈ Ioo 0 M ∧ (γ s).2 ∈ Ioo 0 M := fun s hs ↦ by
      by_contra hnot; exact absurd (csInf_le hE_bdd ⟨hs.1, hnot⟩) (not_le.mpr hs.2)
    have hclosed_before : ∀ s ∈ Icc 0 t₀, (γ s).1 ∈ Icc 0 M ∧ (γ s).2 ∈ Icc 0 M := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · refine ((isClosed_Icc.preimage continuous_fst).inter
          (isClosed_Icc.preimage continuous_snd)).mem_of_tendsto
          (hγ_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₀))) ?_
        filter_upwards [Ico_mem_nhdsLT ht₀_pos] with r hr
        exact ⟨Ioo_subset_Icc_self (hbefore r hr).1, Ioo_subset_Icc_self (hbefore r hr).2⟩
      · exact ⟨Ioo_subset_Icc_self (hbefore s ⟨hs.1, hlt⟩).1,
          Ioo_subset_Icc_self (hbefore s ⟨hs.1, hlt⟩).2⟩
    have hd_on : ∀ s ∈ Icc 0 t₀, HasDerivWithinAt γ
        (ε⁻¹ * (γ s).1 * ((γ s).2 - μ), -((γ s).1 * (γ s).2)) (Icc 0 t₀) s := fun s hs ↦ by
      have hd := ODE.hasDerivAt_globalSolution (clampedNoDiffField ε μ M) hLip (u₀, v₀) s
      have hbox := hclosed_before s hs
      rw [clampedNoDiffField_eq ⟨by linarith [hbox.1.1], hbox.1.2⟩
        ⟨by linarith [hbox.2.1], hbox.2.2⟩] at hd
      exact hd.hasDerivWithinAt
    have hdu : ∀ s ∈ Icc 0 t₀,
        HasDerivWithinAt (fun r ↦ (γ r).1) (ε⁻¹ * (γ s).1 * ((γ s).2 - μ)) (Icc 0 t₀) s :=
      fun s hs ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hd_on s hs)
    have hdv : ∀ s ∈ Icc 0 t₀,
        HasDerivWithinAt (fun r ↦ (γ r).2) (-((γ s).1 * (γ s).2)) (Icc 0 t₀) s :=
      fun s hs ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hd_on s hs)
    have ht₀_memIcc : t₀ ∈ Icc 0 t₀ := ⟨ht₀_pos.le, le_rfl⟩
    have hγ0 : γ 0 = (u₀, v₀) := ODE.globalSolution_zero _ hLip _
    have hu_pos : 0 < (γ t₀).1 := by
      have hvc : ContinuousOn (fun s ↦ ε⁻¹ * ((γ s).2 - μ)) (Icc 0 t₀) := continuousOn_const.mul
        ((continuous_snd.comp hγ_cont).continuousOn.sub continuousOn_const)
      have heq := eq_mul_exp_of_hasDerivWithinAt_Icc ht₀_pos.le hvc
        (fun s hs ↦ by convert hdu s hs using 1; ring) ht₀_memIcc
      rw [heq, hγ0]; exact mul_pos hu₀ (Real.exp_pos _)
    have hv_pos : 0 < (γ t₀).2 := by
      have huc : ContinuousOn (fun s ↦ -(γ s).1) (Icc 0 t₀) :=
        (continuous_fst.comp hγ_cont).continuousOn.neg
      have heq := eq_mul_exp_of_hasDerivWithinAt_Icc ht₀_pos.le huc
        (fun s hs ↦ by convert hdv s hs using 1; ring) ht₀_memIcc
      rw [heq, hγ0]; exact mul_pos hv₀ (Real.exp_pos _)
    have hcon := noDiff_Icc_entropyQ_conserved hε.ne' (by simpa [hγ0] using hv₀) hdu hdv ht₀_memIcc
    simp only [hγ0] at hcon
    have hv_le := hv_imp _ hv_pos (by linarith [mul_pos hε hu_pos])
    have hu_le : (γ t₀).1 ≤ uM := by
      have hQmin := entropyQ_min_le hμ hv_pos
      exact ((le_div_iff₀' hε).mpr (by linarith)).trans hu_imp
    exact ht₀_mem.2 ⟨⟨hu_pos, hu_le.trans_lt huM_lt⟩, ⟨hv_pos, hv_le.trans_lt hvM_lt⟩⟩
  intro t ht; by_contra hnot; have hm : t ∈ E := ⟨ht, hnot⟩; rw [hE_empty] at hm; exact hm

lemma isNoDiffSol_of_globalSolution_box {ε μ M : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hM : 0 ≤ M) {u₀ v₀ : ℝ → ℝ} (hu₀ : ∀ x, 0 < u₀ x) (hv₀ : ∀ x, 0 < v₀ x)
    {vM uM : ℝ → ℝ} (hvM_lt : ∀ x, vM x < M) (huM_lt : ∀ x, uM x < M)
    (hv_imp : ∀ x w, 0 < w → entropyQ μ w ≤ entropyQ μ (v₀ x) + ε * u₀ x → w ≤ vM x)
    (hu_imp : ∀ x, (entropyQ μ (v₀ x) + ε * u₀ x - entropyQ μ μ) / ε ≤ uM x)
    (hu0_le : ∀ x, u₀ x ≤ uM x) (hv0_le : ∀ x, v₀ x ≤ vM x) :
    let hLip := lipschitzWith_clampedNoDiffField ε μ hM
    IsNoDiffSol ε μ u₀ v₀
      (fun t x ↦ (ODE.globalSolution (clampedNoDiffField ε μ M) hLip (u₀ x, v₀ x) t).1)
      (fun t x ↦ (ODE.globalSolution (clampedNoDiffField ε μ M) hLip (u₀ x, v₀ x) t).2) := by
  intro hLip x
  refine ⟨by simp [ODE.globalSolution_zero], by simp [ODE.globalSolution_zero], fun t ht ↦ ?_⟩
  have hbox := globalSolution_noDiff_stays_in_box hε hμ hM (hu₀ x) (hv₀ x)
    (hvM_lt x) (huM_lt x) (hv_imp x) (hu_imp x) (hu0_le x) (hv0_le x) t ht
  have hd := ODE.hasDerivAt_globalSolution (clampedNoDiffField ε μ M) hLip (u₀ x, v₀ x) t
  rw [clampedNoDiffField_eq ⟨by linarith [hbox.1.1, hM], hbox.1.2.le⟩
    ⟨by linarith [hbox.2.1, hM], hbox.2.2.le⟩] at hd
  exact ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt⟩

/-- Global existence of solutions for the diffusionless ODE system (`\eqref{eq:1D}`) for any
$\varepsilon > 0$, $\mu > 0$, and positive initial data $u_0 > 0, v_0 > 0$. -/
theorem exists_isNoDiffSol {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) {u₀ v₀ : ℝ → ℝ}
    (hu₀ : ∀ x, 0 < u₀ x) (hv₀ : ∀ x, 0 < v₀ x) :
    ∃ u v : ℝ → ℝ → ℝ, IsNoDiffSol ε μ u₀ v₀ u v := by
  let M : ℝ → ℝ := fun x ↦
    let Q₀ := entropyQ μ (v₀ x) + ε * u₀ x
    let B := Classical.choose (exists_bound_of_entropyQTilde_le hμ Q₀)
    max (max (v₀ x) (Real.exp B)) (max (u₀ x) ((Q₀ - entropyQ μ μ) / ε)) + 1
  refine ⟨fun t x ↦ (ODE.globalSolution (clampedNoDiffField ε μ (M x))
    (lipschitzWith_clampedNoDiffField ε μ (by dsimp [M]; positivity)) (u₀ x, v₀ x) t).1,
    fun t x ↦ (ODE.globalSolution (clampedNoDiffField ε μ (M x))
    (lipschitzWith_clampedNoDiffField ε μ (by dsimp [M]; positivity)) (u₀ x, v₀ x) t).2,
    fun x ↦ ?_⟩
  have hM : 0 ≤ M x := by dsimp [M]; positivity
  let Q₀ := entropyQ μ (v₀ x) + ε * u₀ x
  let B := Classical.choose (exists_bound_of_entropyQTilde_le hμ Q₀)
  have hB := Classical.choose_spec (exists_bound_of_entropyQTilde_le hμ Q₀)
  have hsol_x := isNoDiffSol_of_globalSolution_box hε hμ hM (fun _ ↦ hu₀ x) (fun _ ↦ hv₀ x)
    (u₀ := fun _ ↦ u₀ x) (v₀ := fun _ ↦ v₀ x)
    (vM := fun _ ↦ max (v₀ x) (Real.exp B)) (uM := fun _ ↦ max (u₀ x) ((Q₀ - entropyQ μ μ) / ε))
    (fun _ ↦ by
      have h1 : max (v₀ x) (Real.exp B) ≤
          max (max (v₀ x) (Real.exp B)) (max (u₀ x) ((Q₀ - entropyQ μ μ) / ε)) := le_max_left _ _
      change max (v₀ x) (Real.exp B) <
        max (max (v₀ x) (Real.exp B)) (max (u₀ x) ((Q₀ - entropyQ μ μ) / ε)) + 1
      linarith)
    (fun _ ↦ by
      have h2 : max (u₀ x) ((Q₀ - entropyQ μ μ) / ε) ≤
          max (max (v₀ x) (Real.exp B)) (max (u₀ x) ((Q₀ - entropyQ μ μ) / ε)) := le_max_right _ _
      change max (u₀ x) ((Q₀ - entropyQ μ μ) / ε) <
        max (max (v₀ x) (Real.exp B)) (max (u₀ x) ((Q₀ - entropyQ μ μ) / ε)) + 1
      linarith)
    (fun _ w hw hQ ↦ by
      rw [entropyQ_eq_entropyQTilde_log μ hw] at hQ
      have hle : w ≤ Real.exp B := by
        simpa [Real.exp_log hw] using Real.exp_le_exp.mpr (abs_le.mp (hB.2 _ hQ)).2
      exact hle.trans (le_max_right _ _))
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _) x
  exact hsol_x

/-- Uniqueness of solutions to the diffusionless ODE system (`\eqref{eq:1D}`) on
$[0, \infty) \times \mathbb{R}$. -/
theorem eq_of_isNoDiffSol {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (h₁ : IsNoDiffSol ε μ u₀ v₀ u₁ v₁) (h₂ : IsNoDiffSol ε μ u₀ v₀ u₂ v₂)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : u₁ t x = u₂ t x ∧ v₁ t x = v₂ t x := by
  let f : ℝ → ℝ × ℝ := fun s ↦ (u₁ s x, v₁ s x)
  let g : ℝ → ℝ × ℝ := fun s ↦ (u₂ s x, v₂ s x)
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (continuousOn_u_Icc h₁ x).prodMk (continuousOn_v_Icc h₁ x)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (continuousOn_u_Icc h₂ x).prodMk (continuousOn_v_Icc h₂ x)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hf_cont.norm
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hg_cont.norm
  let M : ℝ := max 0 (max M₁ M₂)
  have hLip := lipschitzWith_clampedNoDiffField ε μ (le_max_left 0 (max M₁ M₂))
  have hbox : ∀ {h : ℝ → ℝ × ℝ} {hM' : ℝ}, hM' ∈ upperBounds ((‖h ·‖) '' Icc 0 t) →
      hM' ≤ max M₁ M₂ → ∀ s ∈ Ico 0 t, (h s).1 ∈ Icc (-M) M ∧ (h s).2 ∈ Icc (-M) M :=
    fun {h hM'} hhM hle s hs ↦
      have hn : ‖h s‖ ≤ M := (hhM (mem_image_of_mem _ (Ico_subset_Icc_self hs))).trans
        (hle.trans (le_max_right 0 _))
      ⟨abs_le.mp ((Real.norm_eq_abs _ ▸ (le_max_left _ _ : |(h s).1| ≤ ‖h s‖)).trans hn),
       abs_le.mp ((Real.norm_eq_abs _ ▸ (le_max_right _ _ : |(h s).2| ≤ ‖h s‖)).trans hn)⟩
  have hf' : ∀ s ∈ Ico 0 t, HasDerivWithinAt f (clampedNoDiffField ε μ M (f s)) (Ici s) s :=
    fun s hs ↦ by
      have hb := hbox hM₁ (le_max_left _ _) s hs; rw [clampedNoDiffField_eq hb.1 hb.2]
      exact ((h₁.hasDerivWithinAt_u x hs.1).mono (Ici_subset_Ici.mpr hs.1)).prodMk
        ((h₁.hasDerivWithinAt_v x hs.1).mono (Ici_subset_Ici.mpr hs.1))
  have hg' : ∀ s ∈ Ico 0 t, HasDerivWithinAt g (clampedNoDiffField ε μ M (g s)) (Ici s) s :=
    fun s hs ↦ by
      have hb := hbox hM₂ (le_max_right _ _) s hs; rw [clampedNoDiffField_eq hb.1 hb.2]
      exact ((h₂.hasDerivWithinAt_u x hs.1).mono (Ici_subset_Ici.mpr hs.1)).prodMk
        ((h₂.hasDerivWithinAt_v x hs.1).mono (Ici_subset_Ici.mpr hs.1))
  have hdist := dist_le_of_trajectories_ODE (δ := 0) (fun _ ↦ hLip) hf_cont hf' hg_cont hg'
    (by simp [f, g, h₁.u_zero x, h₁.v_zero x, h₂.u_zero x, h₂.v_zero x]) t ⟨ht, le_rfl⟩
  rw [zero_mul, dist_le_zero] at hdist; exact ⟨congrArg Prod.fst hdist, congrArg Prod.snd hdist⟩

/-! ### Initial data assumptions (`\eqref{nd:as1}`--`\eqref{nd:as2}`) -/

/-- Initial data assumptions `\eqref{nd:as1}`--`\eqref{nd:as2}` for the diffusionless
asymptotic limit as $\varepsilon_n \to 0^+$. -/
def IsNoDiffInitAssump (μ Qm QM ρ₀ : ℝ) (v₀lim φ₀lim : ℝ → ℝ) (εseq : ℕ → ℝ)
    (u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ) : Prop :=
  0 < μ ∧ 0 ≤ ρ₀ ∧ entropyQ μ μ < Qm ∧ (∀ n, 0 < εseq n) ∧ Tendsto εseq atTop (𝓝[>] 0) ∧
  (∀ n x, 0 < v₀seq n x) ∧ (∀ n x, 0 < u₀seq n x) ∧
  (∀ n x, u₀seq n x = Real.exp (φ₀seq n x / εseq n)) ∧ (∀ n, ∀ x < 0, v₀seq n x < μ) ∧
  (∀ n, ∀ x > 0, μ < v₀seq n x) ∧ (∀ n x, entropyQ μ (v₀seq n x) + εseq n * u₀seq n x ≤ QM) ∧
  (∀ n x, Qm < entropyQ μ (v₀seq n x)) ∧
  (∀ x ≠ 0, Tendsto (fun n ↦ v₀seq n x) atTop (𝓝 (v₀lim x))) ∧ (∀ n, Measurable (v₀seq n)) ∧
  Continuous φ₀lim ∧ (∀ K, IsCompact K → TendstoUniformlyOn φ₀seq φ₀lim atTop K) ∧
  (∀ x ≠ 0, φ₀lim x < 0) ∧ (∀ n, Measurable (φ₀seq n)) ∧
  TendstoLocalWeak (fun n ↦ densityMeasure (u₀seq n)) (ENNReal.ofReal ρ₀ • Measure.dirac 0)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.IsNoDiffInitAssump`. -/
lemma isNoDiffInitAssump_def (μ Qm QM ρ₀ : ℝ) (v₀lim φ₀lim : ℝ → ℝ) (εseq : ℕ → ℝ)
    (u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ) :
    IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq =
      (0 < μ ∧ 0 ≤ ρ₀ ∧ entropyQ μ μ < Qm ∧ (∀ n, 0 < εseq n) ∧ Tendsto εseq atTop (𝓝[>] 0) ∧
      (∀ n x, 0 < v₀seq n x) ∧ (∀ n x, 0 < u₀seq n x) ∧
      (∀ n x, u₀seq n x = Real.exp (φ₀seq n x / εseq n)) ∧ (∀ n, ∀ x < 0, v₀seq n x < μ) ∧
      (∀ n, ∀ x > 0, μ < v₀seq n x) ∧ (∀ n x, entropyQ μ (v₀seq n x) + εseq n * u₀seq n x ≤ QM) ∧
      (∀ n x, Qm < entropyQ μ (v₀seq n x)) ∧
      (∀ x ≠ 0, Tendsto (fun n ↦ v₀seq n x) atTop (𝓝 (v₀lim x))) ∧ (∀ n, Measurable (v₀seq n)) ∧
      Continuous φ₀lim ∧ (∀ K, IsCompact K → TendstoUniformlyOn φ₀seq φ₀lim atTop K) ∧
      (∀ x ≠ 0, φ₀lim x < 0) ∧ (∀ n, Measurable (φ₀seq n)) ∧
      TendstoLocalWeak (fun n ↦ densityMeasure (u₀seq n))
        (ENNReal.ofReal ρ₀ • Measure.dirac 0)) := by rfl

lemma isNoDiffInitAssump_iff {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ} {εseq : ℕ → ℝ}
    {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ} :
    IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq ↔
      0 < μ ∧ 0 ≤ ρ₀ ∧ entropyQ μ μ < Qm ∧ (∀ n, 0 < εseq n) ∧ Tendsto εseq atTop (𝓝[>] 0) ∧
      (∀ n x, 0 < v₀seq n x) ∧ (∀ n x, 0 < u₀seq n x) ∧
      (∀ n x, u₀seq n x = Real.exp (φ₀seq n x / εseq n)) ∧ (∀ n, ∀ x < 0, v₀seq n x < μ) ∧
      (∀ n, ∀ x > 0, μ < v₀seq n x) ∧ (∀ n x, entropyQ μ (v₀seq n x) + εseq n * u₀seq n x ≤ QM) ∧
      (∀ n x, Qm < entropyQ μ (v₀seq n x)) ∧
      (∀ x ≠ 0, Tendsto (fun n ↦ v₀seq n x) atTop (𝓝 (v₀lim x))) ∧ (∀ n, Measurable (v₀seq n)) ∧
      Continuous φ₀lim ∧ (∀ K, IsCompact K → TendstoUniformlyOn φ₀seq φ₀lim atTop K) ∧
      (∀ x ≠ 0, φ₀lim x < 0) ∧ (∀ n, Measurable (φ₀seq n)) ∧
      TendstoLocalWeak (fun n ↦ densityMeasure (u₀seq n))
        (ENNReal.ofReal ρ₀ • Measure.dirac 0) := Iff.rfl

section InitAssumpAPI

variable {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ} {εseq : ℕ → ℝ} {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ}
  (h : IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq)
include h

lemma IsNoDiffInitAssump.mu_pos : 0 < μ := h.1
lemma IsNoDiffInitAssump.rho0_nonneg : 0 ≤ ρ₀ := h.2.1
lemma IsNoDiffInitAssump.entropyQ_mu_lt_Qm : entropyQ μ μ < Qm := h.2.2.1
lemma IsNoDiffInitAssump.eps_pos (n : ℕ) : 0 < εseq n := h.2.2.2.1 n
lemma IsNoDiffInitAssump.tendsto_eps : Tendsto εseq atTop (𝓝[>] 0) := h.2.2.2.2.1
lemma IsNoDiffInitAssump.v0_pos (n : ℕ) (x : ℝ) : 0 < v₀seq n x := h.2.2.2.2.2.1 n x
lemma IsNoDiffInitAssump.u0_pos (n : ℕ) (x : ℝ) : 0 < u₀seq n x := h.2.2.2.2.2.2.1 n x
lemma IsNoDiffInitAssump.u0_eq_exp (n : ℕ) (x : ℝ) :
    u₀seq n x = Real.exp (φ₀seq n x / εseq n) := h.2.2.2.2.2.2.2.1 n x
lemma IsNoDiffInitAssump.v0_lt_mu (n : ℕ) {x : ℝ} (hx : x < 0) : v₀seq n x < μ :=
  h.2.2.2.2.2.2.2.2.1 n x hx
lemma IsNoDiffInitAssump.mu_lt_v0 (n : ℕ) {x : ℝ} (hx : 0 < x) : μ < v₀seq n x :=
  h.2.2.2.2.2.2.2.2.2.1 n x hx
lemma IsNoDiffInitAssump.entropyQ_add_le (n : ℕ) (x : ℝ) :
    entropyQ μ (v₀seq n x) + εseq n * u₀seq n x ≤ QM := h.2.2.2.2.2.2.2.2.2.2.1 n x
lemma IsNoDiffInitAssump.Qm_lt_entropyQ (n : ℕ) (x : ℝ) : Qm < entropyQ μ (v₀seq n x) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 n x
lemma IsNoDiffInitAssump.tendsto_v0 {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n ↦ v₀seq n x) atTop (𝓝 (v₀lim x)) := h.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx
lemma IsNoDiffInitAssump.measurable_v0 (n : ℕ) : Measurable (v₀seq n) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n
lemma IsNoDiffInitAssump.continuous_phi0lim : Continuous φ₀lim :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsNoDiffInitAssump.tendstoUniformlyOn_phi0 {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn φ₀seq φ₀lim atTop K := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 K hK
lemma IsNoDiffInitAssump.phi0lim_neg {x : ℝ} (hx : x ≠ 0) : φ₀lim x < 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx
lemma IsNoDiffInitAssump.measurable_phi0 (n : ℕ) : Measurable (φ₀seq n) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n
lemma IsNoDiffInitAssump.tendstoLocalWeak_u0 :
    TendstoLocalWeak (fun n ↦ densityMeasure (u₀seq n)) (ENNReal.ofReal ρ₀ • Measure.dirac 0) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

lemma IsNoDiffInitAssump.tendsto_phi0 (x : ℝ) : Tendsto (fun n ↦ φ₀seq n x) atTop (𝓝 (φ₀lim x)) :=
  (h.tendstoUniformlyOn_phi0 isCompact_singleton).tendsto_at (mem_singleton x)

lemma IsNoDiffInitAssump.measurable_u0 (n : ℕ) : Measurable (u₀seq n) := by
  have heq : u₀seq n = fun x ↦ Real.exp (φ₀seq n x / εseq n) := funext (h.u0_eq_exp n)
  rw [heq]; exact ((h.measurable_phi0 n).div_const _).exp

lemma IsNoDiffInitAssump.v0lim_pos {x : ℝ} (hx : x ≠ 0) : 0 < v₀lim x := by
  obtain ⟨B, _, hbd⟩ := exists_bound_of_entropyQTilde_le h.mu_pos QM
  have hlo : ∀ n, Real.exp (-B) ≤ v₀seq n x := fun n ↦ by
    have hv := h.v0_pos n x
    have hQ : entropyQTilde μ (Real.log (v₀seq n x)) ≤ QM := by
      rw [← entropyQ_eq_entropyQTilde_log μ hv]
      linarith [h.entropyQ_add_le n x, mul_pos (h.eps_pos n) (h.u0_pos n x)]
    simpa [Real.exp_log hv] using Real.exp_le_exp.mpr (abs_le.mp (hbd _ hQ)).1
  exact (Real.exp_pos (-B)).trans_le (ge_of_tendsto (h.tendsto_v0 hx) (Eventually.of_forall hlo))

private lemma v0lim_entropyQ_ge {x : ℝ} (hx : x ≠ 0) : Qm ≤ entropyQ μ (v₀lim x) :=
  ge_of_tendsto (((hasDerivAt_entropyQ μ (h.v0lim_pos hx).ne').continuousAt.tendsto).comp
    (h.tendsto_v0 hx)) (Eventually.of_forall fun n ↦ (h.Qm_lt_entropyQ n x).le)

lemma IsNoDiffInitAssump.v0lim_lt_mu {x : ℝ} (hx : x < 0) : v₀lim x < μ := by
  have hle := le_of_tendsto (h.tendsto_v0 hx.ne) (Eventually.of_forall fun n ↦ (h.v0_lt_mu n hx).le)
  have hQge := v0lim_entropyQ_ge h hx.ne
  refine lt_of_le_of_ne hle fun heq ↦ ?_; rw [heq] at hQge; linarith [h.entropyQ_mu_lt_Qm]

lemma IsNoDiffInitAssump.mu_lt_v0lim {x : ℝ} (hx : 0 < x) : μ < v₀lim x := by
  have hge := ge_of_tendsto (h.tendsto_v0 hx.ne')
    (Eventually.of_forall fun n ↦ (h.mu_lt_v0 n hx).le)
  have hQge := v0lim_entropyQ_ge h hx.ne'
  refine lt_of_le_of_ne hge fun heq ↦ ?_; rw [← heq] at hQge; linarith [h.entropyQ_mu_lt_Qm]

lemma IsNoDiffInitAssump.measurable_v0lim : Measurable v₀lim := by
  let f : ℕ → ℝ → ℝ := fun n x ↦ if x = 0 then v₀lim 0 else v₀seq n x
  have hm : ∀ n, Measurable (f n) := fun n ↦
    Measurable.ite (measurableSet_singleton 0) measurable_const (h.measurable_v0 n)
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x = 0
  · subst hx; simp [f]
  · simp [f, hx, h.tendsto_v0 hx]

end InitAssumpAPI

end

end Papers.arxiv_2209_00100
