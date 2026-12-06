module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Hedi Xia, Yiwei Wang, Elena
   Cherkaev, Akil Narayan, Long Chen, Jack Xin, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang,
   "Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs", arXiv:2204.08621v1,
   https://arxiv.org/abs/2204.08621. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.ButcherOrder
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.DahlquistStability
public import PaperLib.Optimization.FirstOrder.VariableProjectionCG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2204_08621.AdjointAndBackwardEuler
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Proximal Implicit ODE Solvers: Inner Optimization, Multi-Stage, and Multistep Formulations

Formalization under standard Lean axioms of Sections 2.1.1–2.4 and Appendix B of Baker et al.,
*Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs* (`arXiv:2204.08621v1`),
re-exporting Sections 1 and 2.1 (Neural ODE adjoint sensitivity and proximal backward Euler) from
`Papers.arxiv_2204_08621.AdjointAndBackwardEuler`.

## Main declarations

- **Inner optimization solvers** (`gdInnerStep`, `gdInnerStep_eq_gradient`,
  `gdInnerStep_fixedPt_iff`, `gdInnerSeq`, `frResidual`, `norm_gdInnerStep_sub_self`,
  `gdInnerStep_stopping_iff`, `gdInnerStep_lipschitz_of_dissipative_lipschitz`,
  `gdInnerSeq_tendsto_backwardEuler_fixedPt`, `frBeta`, `frInnerStep`, `frInnerSeq`,
  `benchmark1DOde_exact_solution`): gradient descent and Fletcher–Reeves CG inner solvers (backed
  by `Optimization.fletcherReevesBeta`), inner stopping criterion equivalence, Remark 2.1
  fixed-point contraction convergence on real Hilbert spaces, and the 1D benchmark ODE solution.
- **Multi-stage proximal scheme** (`proxMultiStageObj`, `IsProxMultiStageStep`,
  `isProxMultiStageStep_one_iff`, `hasGradientAt_proxMultiStageObj`, `multiStage_optimality_eq`,
  `zaitzeffOrderTwoMatrix`, `zaitzeffOrderThreeMatrix`, `zaitzeffOrderTwoAmp`,
  `zaitzeffOrderTwo_scalar_amplification`, `zaitzeffOrderTwoComplexAmp`,
  `zaitzeffOrderTwoComplexAmp_norm_sq_sub`, `zaitzeffOrderTwoComplexAmp_norm_lt_one_of_re_neg`,
  `isAStableAmplification_zaitzeffOrderTwoComplexAmp`): sequential proximal stage minimization,
  Zaitzeff second- and third-order matrices, scalar amplification, and unconditional $A$-stability.
- **Crank–Nicolson & BDF2–BDF4 proximal formulations** (`IsCrankNicolsonStep`,
  `isCrankNicolsonStep_iff_implicitTrapezoidTableau`, `proxCrankNicolsonObj`,
  `IsProxCrankNicolsonStep`, `IsBdf2Step`, `isBdf2Step_iff_bdf2`, `proxBdf2Obj`, `IsProxBdf2Step`,
  `IsBdf3Step`, `isBdf3Step_iff_bdf3`, `proxBdf3Obj`, `IsProxBdf3Step`, `bdf4`,
  `isNormalized_bdf4`, `isConsistentOfOrder_bdf4`, `IsBdf4Step`, `isBdf4Step_iff_bdf4`,
  `proxBdf4Obj`, `IsProxBdf4Step`): variational objectives, Butcher tableau and multistep defect
  bridges, gradients, convexity, and first-order optimality equivalences.

## Source correspondence

- `Eq. (6)`–`Eq. (8)`, `Remark 2.1`, stopping criterion (`main_arxiv.tex:519–529, 559–562, 626`):
  `gdInnerStep`, `gdInnerStep_stopping_iff`,
  `gdInnerStep_lipschitz_of_dissipative_lipschitz`,
  `gdInnerSeq_tendsto_backwardEuler_fixedPt`
- `Eq. (9)`–`Eq. (11)` (`main_arxiv.tex:532–545, 655–658`): `frResidual`, `frBeta`,
  `frInnerStep`, `frInnerSeq`, `benchmark1DOde_exact_solution`
- `Algorithm 2`, Section 2.2 (`main_arxiv.tex:676–739`): `proxMultiStageObj`,
  `IsProxMultiStageStep`, `zaitzeffOrderTwoMatrix`, `zaitzeffOrderThreeMatrix`,
  `zaitzeffOrderTwo_scalar_amplification`,
  `isAStableAmplification_zaitzeffOrderTwoComplexAmp`
- `Eq. (12)`, Sections 2.3–2.4, Appendix B (`main_arxiv.tex:756–861, 1550–1590`):
  `IsCrankNicolsonStep`, `isCrankNicolsonStep_iff_implicitTrapezoidTableau`,
  `proxCrankNicolsonObj`, `IsBdf2Step`, `isBdf2Step_iff_bdf2`, `proxBdf2Obj`, `IsBdf3Step`,
  `isBdf3Step_iff_bdf3`, `proxBdf3Obj`, `bdf4`, `IsBdf4Step`, `isBdf4Step_iff_bdf4`,
  `proxBdf4Obj`

## Formalization Notes

1. In Section 2.4 (`main_arxiv.tex:820`, `arXiv:2204.08621v1`), the general BDF display prints
   `-f(h_{k+1})` instead of `+f(h_{k+1})` on the right-hand side. `IsBdf2Step`, `IsBdf3Step`,
   and `IsBdf4Step` use `+ s • f h_next`, matching `IsBackwardEulerStep` and Appendix B
   (see `counterexample_bdf1_negative_sign` in `Counterexamples.lean`).
2. In Section 2.4 (`main_arxiv.tex:858`, `arXiv:2204.08621v1`), the `BDF4` proximal objective
   prints `‖z - h_{k-2}‖^2 / (8s)` rather than `‖z - h_{k-3}‖^2 / (8s)` in the fourth quadratic
   penalty term. `proxBdf4Obj` uses `‖z - h_3‖^2` so that its stationarity equation reproduces
   the `BDF4` scheme (`hasGradientAt_proxBdf4Obj`, `isProxBdf4Step_iff_isBdf4Step_of_convexOn`;
   see `counterexample_bdf4_literal_functional_mismatch` in `Counterexamples.lean`).
3. In Appendix B (`main_arxiv.tex:1587`, `arXiv:2204.08621v1`), the `BDF4` gradient derivation
   reprints the `BDF3` objective inside `\frac{d}{dz}(...)` while stating the intended `BDF4`
   derivative on the right-hand side.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08621

open Filter Set Topology InnerProductSpace
open scoped RealInnerProductSpace NNReal

/-! ### Private Calculus & Convexity Helpers -/

section Helpers
variable {H : Type*}

private lemma inv_smul_add_neg_eq_zero_iff [AddCommGroup H] [Module ℝ H]
    {s : ℝ} (hs : s ≠ 0) (u w : H) : (1 / s) • u + -w = 0 ↔ u = s • w := by
  rw [← sub_eq_add_neg, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_smul, one_div_mul_cancel hs, one_smul]⟩
  calc u = (s * (1 / s)) • u := by simp [hs]
    _ = s • ((1 / s) • u) := (smul_smul s (1 / s) u).symm
    _ = s • w := by rw [h]

private lemma smul_sub_eq_zero_iff_of_ne_zero [AddCommGroup H] [Module ℝ H]
    {c : ℝ} (hc : c ≠ 0) {u v : H} : u = v ↔ c • (u - v) = 0 := by
  rw [smul_eq_zero, or_iff_right hc, sub_eq_zero]

private lemma two_mul_div_mul_eq (a b r s : ℝ) (hb : b ≠ 0) (hr : 2 * a = b * r) :
    (2 : ℝ) * (a / (b * s)) = (1 / s) * r := by
  by_cases hs : s = 0
  · simp [hs]
  · field_simp; linarith

private lemma convexOn_quad_add [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : ℝ} (ha : 0 ≤ a) (b : H) (c : ℝ) {F : H → ℝ} (hF : ConvexOn ℝ Set.univ F) :
    ConvexOn ℝ Set.univ (fun z : H ↦ a * ‖z‖ ^ 2 + inner ℝ b z + c + F z) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hFxy := hF.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
  have hsq : ‖u • x + v • y‖ ^ 2 ≤ u * ‖x‖ ^ 2 + v * ‖y‖ ^ 2 := by
    have hnonneg : 0 ≤ u * v * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
    have hid : u * ‖x‖ ^ 2 + v * ‖y‖ ^ 2 - ‖u • x + v • y‖ ^ 2 = u * v * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg hu, Real.norm_of_nonneg hv, inner_smul_left, inner_smul_right,
        mul_pow, mul_pow, starRingEnd_apply, star_trivial]
      rw [show u ^ 2 = u - u * v by nlinarith, show v ^ 2 = v - u * v by nlinarith]; ring
    linarith
  have hmul : a * ‖u • x + v • y‖ ^ 2 ≤ u * (a * ‖x‖ ^ 2) + v * (a * ‖y‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hsq ha]
  have hinn : inner ℝ b (u • x + v • y) = u * inner ℝ b x + v * inner ℝ b y := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hc : c = u * c + v * c := by rw [← add_mul, huv, one_mul]
  rw [smul_eq_mul, smul_eq_mul] at hFxy ⊢; linarith

section HilbertHelpers
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasGradientAt_add {f g : H → ℝ} {f' g' x : H}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub {f g : H → ℝ} {f' g' x : H}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z - g z) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_range_sum (m : ℕ) (f : ℕ → H → ℝ) (f' : ℕ → H) (x : H)
    (hf : ∀ i < m, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun z ↦ ∑ i ∈ Finset.range m, f i z) (∑ i ∈ Finset.range m, f' i) x := by
  induction m with
  | zero => simpa using hasGradientAt_const x (0 : ℝ)
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact hasGradientAt_add (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)) (hf m (Nat.lt_succ_self m))

private lemma hasGradientAt_mul_norm_sq_sub (c : ℝ) (y z : H) :
    HasGradientAt (fun x : H ↦ c * ‖x - y‖ ^ 2) ((2 * c) • (z - y)) z := by
  have hsq : HasFDerivAt (fun x : H ↦ ‖x - y‖ ^ 2) (2 • innerSL ℝ (z - y)) z := by
    simpa using ((hasFDerivAt_id z).sub_const y).norm_sq
  have hder : c • (2 • innerSL ℝ (z - y)) = toDual ℝ H ((2 * c) • (z - y)) := by
    ext w; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, toDual_apply_apply,
      inner_smul_left, starRingEnd_apply, star_trivial, innerSL_apply_apply]; ring
  rw [hasGradientAt_iff_hasFDerivAt, ← hder]; exact hsq.const_mul c

private lemma hasGradientAt_div_norm_sq_sub (a b r s : ℝ) (hb : b ≠ 0) (hr : 2 * a = b * r)
    (y z : H) :
    HasGradientAt (fun x : H ↦ (a / (b * s)) * ‖x - y‖ ^ 2) ((1 / s) • (r • (z - y))) z := by
  simpa [two_mul_div_mul_eq a b r s hb hr, smul_smul] using
    hasGradientAt_mul_norm_sq_sub (a / (b * s)) y z

private lemma hasGradientAt_inner_sub_const (v y z : H) :
    HasGradientAt (fun x : H ↦ inner ℝ (x - y) v) v z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hinn : HasFDerivAt (fun x : H ↦ inner ℝ v (x - y))
      ((innerSL ℝ v).comp (ContinuousLinearMap.id ℝ H)) z :=
    (innerSL ℝ v).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
  convert hinn using 1
  · ext x; exact real_inner_comm v (x - y)
  · ext w; simp

private lemma hasGradientAt_eq_zero_of_isMinOn_univ {Φ : H → ℝ} {g z : H}
    (hmin : IsMinOn Φ Set.univ z) (hg : HasGradientAt Φ g z) : g = 0 := by
  have hf : innerSL ℝ g = (0 : StrongDual ℝ H) :=
    (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hg.hasFDerivAt
  rw [← map_zero (innerSL ℝ (E := H))] at hf; exact innerSL_inj.mp hf

private lemma isMinOn_univ_iff_hasGradientAt_zero_of_convexOn {Φ : H → ℝ} {g z : H}
    (hconv : ConvexOn ℝ Set.univ Φ) (hg : HasGradientAt Φ g z) :
    IsMinOn Φ Set.univ z ↔ g = 0 := by
  refine ⟨fun hmin ↦ hasGradientAt_eq_zero_of_isMinOn_univ hmin hg, ?_⟩
  rintro rfl y -
  have hfd : HasFDerivAt Φ (0 : StrongDual ℝ H) z := by simpa using hg.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • (y - z)) (y - z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).const_add z
  have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (z + t • (y - z))) 0 0 := by
    have hfd' : HasFDerivAt Φ (0 : StrongDual ℝ H) (z + (0 : ℝ) • (y - z)) := by simpa using hfd
    simpa [Function.comp_def] using hfd'.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ (Φ (z + t • (y - z)) - Φ z) / t) (𝓝[>] 0) (𝓝 0) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ ?_
    simp [slope_def_field, div_eq_inv_mul]
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (Φ (z + t • (y - z)) - Φ z) / t ≤ Φ y - Φ z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcx : Φ (z + t • (y - z)) ≤ (1 - t) * Φ z + t * Φ y := by
      rw [show z + t • (y - z) = (1 - t) • z + t • y by module]
      exact hconv.2 (Set.mem_univ z) (Set.mem_univ y) (by linarith [ht.2]) ht.1.le (by ring)
    rw [div_le_iff₀ ht.1]; nlinarith
  exact sub_nonneg.mp (le_of_tendsto_of_frequently htend hle.frequently)

private lemma convexOn_of_dissipative_hasGradientAt {F : H → ℝ} {f : H → H} {μ : ℝ} (hμ : 0 ≤ μ)
    (hf_diss : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -μ * ‖u - v‖ ^ 2)
    (hF : ∀ w, HasGradientAt F (-f w) w) : ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [show a • x + b • y = x + b • (y - x) by rw [show a = 1 - b by linarith]; module,
    smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le hb with rfl | hb0
  · simp [show a = 1 by linarith]
  rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with rfl | hb1
  · simp [show a = 0 by linarith]
  let φ : ℝ → ℝ := fun t ↦ F (x + t • (y - x))
  let φ' : ℝ → ℝ := fun t ↦ inner ℝ (-f (x + t • (y - x))) (y - x)
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa [φ, φ', Function.comp_def, toDual_apply_apply] using
      (hF (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline
  have hmono : Monotone φ' := fun t₁ t₂ ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    set u := x + t₂ • (y - x); set v := x + t₁ • (y - x)
    have huv : u - v = (t₂ - t₁) • (y - x) := by dsimp [u, v]; module
    have hmul : 0 ≤ (t₂ - t₁) * (φ' t₂ - φ' t₁) := by
      have hid : (t₂ - t₁) * (φ' t₂ - φ' t₁) = -inner ℝ (f u - f v) (u - v) := by
        simp only [φ', u, v, huv, inner_smul_right, inner_neg_left, inner_sub_left]; ring
      rw [hid]; nlinarith [hf_diss u v, mul_nonneg hμ (sq_nonneg ‖u - v‖)]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hlt))
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope φ φ' hb0
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ t)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope φ φ' hb1
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ t)
  have hle : (φ b - φ 0) / (b - 0) ≤ (φ 1 - φ b) / (1 - b) := by
    rw [← hs₁, ← hs₂]; exact hmono (hc₁.2.trans hc₂.1).le
  rw [sub_zero, div_le_div_iff₀ hb0 (sub_pos.mpr hb1), show 1 - b = a by linarith] at hle
  have hφ0 : φ 0 = F x := by simp [φ]
  have hφ1 : φ 1 = F y := by simp [φ]
  have hcomb_le : φ b * (a + b) ≤ a * φ 0 + b * φ 1 := by linarith
  rw [hab, mul_one, hφ0, hφ1] at hcomb_le
  exact hcomb_le

end HilbertHelpers

end Helpers

/-! ### Section 2.1.1–2.1.2: Inner Optimization Solvers (`Algorithm 1`, `Eqs. 6–11`) -/

section InnerSolvers

variable {H : Type*}

section InnerGD
variable [AddCommGroup H] [Module ℝ H]

/-- One gradient-descent inner iteration for the proximal backward Euler subproblem
(`z^{i+1} = z^i - η ((z^i - h_k)/s - f(z^i))`, `Eq. (7)`–`Eq. (8)`). -/
@[nolint defsWithUnderscore]
def gdInnerStep (f : H → H) (s eta : ℝ) (h_k z : H) : H :=
  z - eta • ((1 / s) • (z - h_k) - f z)
/-- Definitional unfolding of `gdInnerStep`. -/
theorem gdInnerStep_def (f : H → H) (s eta : ℝ) (h_k z : H) :
    gdInnerStep f s eta h_k z = z - eta • ((1 / s) • (z - h_k) - f z) := by rfl

/-- Fixed points of `gdInnerStep` with `s ≠ 0` and `η ≠ 0` coincide with backward Euler steps. -/
theorem gdInnerStep_fixedPt_iff (f : H → H) {s eta : ℝ} (hs : s ≠ 0) (heta : eta ≠ 0)
    (h_k z : H) : gdInnerStep f s eta h_k z = z ↔ IsBackwardEulerStep f s h_k z := by
  rw [gdInnerStep, sub_eq_self, smul_eq_zero, or_iff_right heta, sub_eq_add_neg,
    inv_smul_add_neg_eq_zero_iff hs (z - h_k) (f z), isBackwardEulerStep_iff]
  exact ⟨eq_add_of_sub_eq', fun h ↦ sub_eq_iff_eq_add'.mpr h⟩

/-- Sequence of iterates produced by gradient descent inner steps initialized at `z^0 = h_k`. -/
@[nolint defsWithUnderscore]
def gdInnerSeq (f : H → H) (s eta : ℝ) (h_k : H) : ℕ → H
  | 0 => h_k
  | i + 1 => gdInnerStep f s eta h_k (gdInnerSeq f s eta h_k i)
/-- Initial iterate `z^0 = h_k` of `gdInnerSeq`. -/
@[simp] theorem gdInnerSeq_zero (f : H → H) (s eta : ℝ) (h_k : H) :
    gdInnerSeq f s eta h_k 0 = h_k := by rfl
/-- Recurrence relation `z^{i+1} = gdInnerStep f s eta h_k (z^i)` of `gdInnerSeq`. -/
@[simp] theorem gdInnerSeq_succ (f : H → H) (s eta : ℝ) (h_k : H) (i : ℕ) :
    gdInnerSeq f s eta h_k (i + 1) = gdInnerStep f s eta h_k (gdInnerSeq f s eta h_k i) := by rfl

/-- Inner gradient residual `r(z) = (z - h_k)/s - f(z)` used in inner solvers. -/
@[nolint defsWithUnderscore]
def frResidual (f : H → H) (s : ℝ) (h_k z : H) : H := (1 / s) • (z - h_k) - f z
/-- Definitional unfolding of `frResidual`. -/
theorem frResidual_def (f : H → H) (s : ℝ) (h_k z : H) :
    frResidual f s h_k z = (1 / s) • (z - h_k) - f z := by rfl
/-- `gdInnerStep` expressed in terms of `frResidual`. -/
theorem gdInnerStep_eq_sub_smul_frResidual (f : H → H) (s eta : ℝ) (h_k z : H) :
    gdInnerStep f s eta h_k z = z - eta • frResidual f s h_k z := by rfl

end InnerGD

/-- When `∇F = -f`, `gdInnerStep` equals gradient descent on `proxBackwardEulerObj F s h_k`. -/
theorem gdInnerStep_eq_gradient [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : H → ℝ) (f : H → H) {s : ℝ} (hs : s ≠ 0) (eta : ℝ) (h_k z : H)
    (hf : ∀ w, HasGradientAt F (-f w) w) :
    gdInnerStep f s eta h_k z = z - eta • gradient (proxBackwardEulerObj F s h_k) z := by
  rw [(hasGradientAt_proxBackwardEulerObj hs h_k (hf z)).gradient, gdInnerStep]; module

/-- Norm identity relating `z^{i+1} - z^i` to `frResidual`. -/
theorem norm_gdInnerStep_sub_self [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → H) (s eta : ℝ) (h_k z : H) :
    ‖gdInnerStep f s eta h_k z - z‖ = |eta| * ‖frResidual f s h_k z‖ := by
  rw [gdInnerStep_eq_sub_smul_frResidual, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs]

/-- Equivalence between the gradient-descent inner stopping criterion `‖z^{i+1} - z^i‖ ≤ eps` and
the residual bound `‖frResidual f s h_k z‖ ≤ eps / |eta|` (`eta ≠ 0`). -/
theorem gdInnerStep_stopping_iff [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → H) (s : ℝ) {eta eps : ℝ} (heta : eta ≠ 0) (h_k z : H) :
    ‖gdInnerStep f s eta h_k z - z‖ ≤ eps ↔ ‖frResidual f s h_k z‖ ≤ eps / |eta| := by
  rw [norm_gdInnerStep_sub_self, mul_comm, le_div_iff₀ (abs_pos.mpr heta)]

/-- Quantitative Lipschitz estimate for one gradient-descent inner step on a `μ`-dissipative and
`L`-Lipschitz vector field `f` (Remark 2.1 fixed-point analysis). -/
theorem gdInnerStep_lipschitz_of_dissipative_lipschitz
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} {s μ L eta : ℝ} (hs : 0 < s) (heta : 0 ≤ eta)
    (hf_diss : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -μ * ‖u - v‖ ^ 2)
    (hf_lip : ∀ u v, ‖f u - f v‖ ≤ L * ‖u - v‖) (h_k u v : H) :
    ‖gdInnerStep f s eta h_k u - gdInnerStep f s eta h_k v‖ ≤
      Real.sqrt (1 - 2 * eta * (1 / s + μ) + eta ^ 2 * (1 / s + L) ^ 2) * ‖u - v‖ := by
  set w : H := u - v; set g : H := (1 / s) • w - (f u - f v)
  rw [show gdInnerStep f s eta h_k u - gdInnerStep f s eta h_k v = w - eta • g by
    simp only [gdInnerStep_def, w, g]; module]
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · obtain rfl : u = v := sub_eq_zero.mp (norm_eq_zero.mp hw0.symm); simp [w, g]
  have hinn : (1 / s + μ) * ‖w‖ ^ 2 ≤ inner ℝ g w := by
    have h1 : inner ℝ g w = (1 / s) * ‖w‖ ^ 2 - inner ℝ (f u - f v) w := by
      simp only [g, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
        starRingEnd_apply, star_trivial]
    linarith [hf_diss u v]
  have hgnorm : ‖g‖ ≤ (1 / s + L) * ‖w‖ := by
    have h2 : ‖(1 / s) • w‖ = (1 / s) * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs)]
    linarith [norm_sub_le ((1 / s) • w) (f u - f v), hf_lip u v]
  have hsq : ‖w - eta • g‖ ^ 2 ≤
      (1 - 2 * eta * (1 / s + μ) + eta ^ 2 * (1 / s + L) ^ 2) * ‖w‖ ^ 2 := by
    have hexp : ‖w - eta • g‖ ^ 2 = ‖w‖ ^ 2 - 2 * eta * inner ℝ g w + eta ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg heta,
        inner_smul_right, real_inner_comm w g]; ring
    have hg_sq : ‖g‖ ^ 2 ≤ ((1 / s + L) * ‖w‖) ^ 2 := by nlinarith [norm_nonneg g]
    rw [hexp]
    nlinarith [mul_le_mul_of_nonneg_left hinn (by linarith : 0 ≤ 2 * eta),
      mul_le_mul_of_nonneg_left hg_sq (sq_nonneg eta)]
  have hc_nn : 0 ≤ 1 - 2 * eta * (1 / s + μ) + eta ^ 2 * (1 / s + L) ^ 2 :=
    nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hsq) (sq_pos_of_pos hw_pos)
  calc ‖w - eta • g‖ = Real.sqrt (‖w - eta • g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 - 2 * eta * (1 / s + μ) + eta ^ 2 * (1 / s + L) ^ 2) * ‖w‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (1 - 2 * eta * (1 / s + μ) + eta ^ 2 * (1 / s + L) ^ 2) * ‖w‖ := by
        rw [Real.sqrt_mul hc_nn, Real.sqrt_sq (norm_nonneg _)]

/-- Remark 2.1 fixed-point contraction convergence of `gdInnerSeq` on a real Hilbert space: for a
`μ`-dissipative (`0 ≤ μ`), `L`-Lipschitz (`0 ≤ L`) vector field `f` and inner step size
`0 < eta < 2 * (1 / s + μ) / (1 / s + L) ^ 2`, `gdInnerSeq f s eta h_k` converges to the unique
backward Euler fixed point `zStar`, which also solves `IsProxBackwardEulerStep F s h_k zStar`
whenever `∇F = -f`. -/
theorem gdInnerSeq_tendsto_backwardEuler_fixedPt
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → H} {s μ L eta : ℝ} (hs : 0 < s) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (heta_pos : 0 < eta) (heta_lt : eta < 2 * (1 / s + μ) / (1 / s + L) ^ 2)
    (hf_diss : ∀ u v, inner ℝ (f u - f v) (u - v) ≤ -μ * ‖u - v‖ ^ 2)
    (hf_lip : ∀ u v, ‖f u - f v‖ ≤ L * ‖u - v‖) (h_k : H) :
    ∃ zStar : H,
      IsBackwardEulerStep f s h_k zStar ∧
      Filter.Tendsto (gdInnerSeq f s eta h_k) Filter.atTop (𝓝 zStar) ∧
      (∀ F : H → ℝ, (∀ w, HasGradientAt F (-f w) w) →
        IsProxBackwardEulerStep F s h_k zStar) := by
  let c : ℝ := 1 - 2 * eta * (1 / s + μ) + eta ^ 2 * (1 / s + L) ^ 2
  have hc_lt : c < 1 := by
    have hmul : eta * (1 / s + L) ^ 2 < 2 * (1 / s + μ) :=
      (lt_div_iff₀ (sq_pos_of_pos (by positivity))).mp heta_lt
    dsimp [c]; nlinarith
  let q : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg c⟩
  have hq_lt : q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hcontr : ContractingWith q (gdInnerStep f s eta h_k) :=
    ⟨hq_lt, LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖gdInnerStep f s eta h_k u - gdInnerStep f s eta h_k v‖ ≤ Real.sqrt c * ‖u - v‖
      exact gdInnerStep_lipschitz_of_dissipative_lipschitz hs heta_pos.le hf_diss hf_lip h_k u v⟩
  obtain ⟨zStar, hfix, htend, _⟩ := hcontr.exists_fixedPoint h_k (edist_ne_top _ _)
  have hiter : gdInnerSeq f s eta h_k = fun n ↦ (gdInnerStep f s eta h_k)^[n] h_k := by
    ext n; induction n with
    | zero => rfl
    | succ n ih => rw [gdInnerSeq_succ, ih, Function.iterate_succ_apply']
  have hbe : IsBackwardEulerStep f s h_k zStar :=
    (gdInnerStep_fixedPt_iff f hs.ne' heta_pos.ne' h_k zStar).mp hfix
  refine ⟨zStar, hbe, by rwa [hiter], fun F hF ↦ ?_⟩
  have hconvG := convexOn_proxBackwardEulerObj_of_convexOn hs h_k
    (convexOn_of_dissipative_hasGradientAt hμ hf_diss hF)
  exact (isProxBackwardEulerStep_iff_isBackwardEulerStep_of_convexOn hs hconvG hF).mpr hbe

section InnerFR
variable [NormedAddCommGroup H] [Module ℝ H]

/-- Fletcher–Reeves momentum scalar `β_i = ‖r(z^i)‖² / ‖r(z^{i-1})‖²` for `i ≥ 1`, backed by the
canonical `Optimization.fletcherReevesBeta`. -/
@[nolint defsWithUnderscore]
def frBeta (f : H → H) (s : ℝ) (h_k zPrev zCurr : H) : ℝ :=
  Optimization.fletcherReevesBeta (frResidual f s h_k zPrev) (frResidual f s h_k zCurr)
/-- Unconditional division formula for `frBeta`. -/
theorem frBeta_eq_div (f : H → H) (s : ℝ) (h_k zPrev zCurr : H) :
    frBeta f s h_k zPrev zCurr =
      ‖frResidual f s h_k zCurr‖ ^ 2 / ‖frResidual f s h_k zPrev‖ ^ 2 :=
  Optimization.fletcherReevesBeta_def _ _
/-- `frBeta` vanishes when the previous residual is zero. -/
@[simp] theorem frBeta_of_eq_zero (f : H → H) (s : ℝ) (h_k zPrev zCurr : H)
    (h : frResidual f s h_k zPrev = 0) : frBeta f s h_k zPrev zCurr = 0 := by
  simp [frBeta_eq_div, h]
/-- Nonnegativity of `frBeta`. -/
theorem frBeta_nonneg (f : H → H) (s : ℝ) (h_k zPrev zCurr : H) :
    0 ≤ frBeta f s h_k zPrev zCurr := Optimization.fletcherReevesBeta_nonneg _ _

/-- One Fletcher–Reeves momentum step for `i ≥ 1`: computes `p^i = r^i + β_i p^{i-1}` and
`z^{i+1} = z^i - η p^i`, returning `(z^{i+1}, p^i)`. -/
@[nolint defsWithUnderscore]
def frInnerStep (f : H → H) (s eta : ℝ) (h_k zPrev zCurr pPrev : H) : H × H :=
  let rCurr := frResidual f s h_k zCurr
  let beta := frBeta f s h_k zPrev zCurr
  let pCurr := rCurr + beta • pPrev
  (zCurr - eta • pCurr, pCurr)
/-- Definitional unfolding of `frInnerStep`. -/
theorem frInnerStep_def (f : H → H) (s eta : ℝ) (h_k zPrev zCurr pPrev : H) :
    frInnerStep f s eta h_k zPrev zCurr pPrev =
      let rCurr := frResidual f s h_k zCurr
      let beta := frBeta f s h_k zPrev zCurr
      let pCurr := rCurr + beta • pPrev
      (zCurr - eta • pCurr, pCurr) := by rfl

/-- Fletcher–Reeves inner iteration sequence: index `0`
stores `(z^0, 0) = (h_k, 0)`, and index `i + 1` stores `(z^{i+1}, p^i)` (with `p^0 = r(z^0)`
and `p^i = r(z^i) + β_i p^{i-1}` for `i ≥ 1`). -/
@[nolint defsWithUnderscore]
def frInnerSeq (f : H → H) (s eta : ℝ) (h_k : H) : ℕ → H × H
  | 0 => (h_k, 0)
  | 1 => let r0 := frResidual f s h_k h_k; (h_k - eta • r0, r0)
  | i + 2 =>
      let zPrev := (frInnerSeq f s eta h_k i).1
      let (zCurr, pPrev) := frInnerSeq f s eta h_k (i + 1)
      frInnerStep f s eta h_k zPrev zCurr pPrev
/-- Initial state `(h_k, 0)` of `frInnerSeq`. -/
@[simp] theorem frInnerSeq_zero (f : H → H) (s eta : ℝ) (h_k : H) :
    frInnerSeq f s eta h_k 0 = (h_k, 0) := by rfl
/-- First step of `frInnerSeq`: `z^1 = h_k - η r^0` and effective direction `p^0_eff = r^0`. -/
theorem frInnerSeq_one (f : H → H) (s eta : ℝ) (h_k : H) :
    frInnerSeq f s eta h_k 1 =
      (h_k - eta • frResidual f s h_k h_k, frResidual f s h_k h_k) := by rfl
/-- Recurrence for `frInnerSeq` at index `i + 2`. -/
theorem frInnerSeq_succ_succ (f : H → H) (s eta : ℝ) (h_k : H) (i : ℕ) :
    frInnerSeq f s eta h_k (i + 2) =
      frInnerStep f s eta h_k (frInnerSeq f s eta h_k i).1
        (frInnerSeq f s eta h_k (i + 1)).1 (frInnerSeq f s eta h_k (i + 1)).2 := by rfl
/-- The first Fletcher–Reeves iterate `z^1` agrees with one gradient-descent inner step from
`h_k`. -/
theorem frInnerSeq_one_fst_eq_gdInnerStep (f : H → H) (s eta : ℝ) (h_k : H) :
    (frInnerSeq f s eta h_k 1).1 = gdInnerStep f s eta h_k h_k := by rfl

end InnerFR

/-- Inner-product ratio formula for `frBeta`. -/
theorem frBeta_eq_inner_div [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → H) (s : ℝ) (h_k zPrev zCurr : H) :
    frBeta f s h_k zPrev zCurr =
      inner ℝ (frResidual f s h_k zCurr) (frResidual f s h_k zCurr) /
        inner ℝ (frResidual f s h_k zPrev) (frResidual f s h_k zPrev) := by
  rw [frBeta_eq_div, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Exact analytic solution `h(t) = cos t + sin t` to the 1D benchmark initial-value problem
`dh/dt = 3h(t) - 2 cos(t) - 4 sin(t)`, `h(0) = 1`. -/
theorem benchmark1DOde_exact_solution :
    let h : ℝ → ℝ := fun t ↦ Real.cos t + Real.sin t
    h 0 = 1 ∧ ∀ t, HasDerivAt h (3 * h t - 2 * Real.cos t - 4 * Real.sin t) t := by
  intro h; refine ⟨by simp [h], fun t ↦ ?_⟩
  convert (Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t) using 1; simp only [h]; ring

end InnerSolvers

/-! ### Section 2.2: High-Order Single-Step Multi-Stage Proximal Scheme (`Algorithm 2`) -/

section MultiStage

variable {H : Type*}

section MultiStageDefs
variable [NormedAddCommGroup H]

/-- Stage-`m` variational objective `∑_{i=0}^{m-1} (γ_{m,i} / (2s)) ‖z - z^i‖² + F(z)`. -/
@[nolint defsWithUnderscore]
def proxMultiStageObj (F : H → ℝ) (s : ℝ) (m : ℕ) (γ : ℕ → ℕ → ℝ) (zSeq : ℕ → H) (z : H) : ℝ :=
  (∑ i ∈ Finset.range m, (γ m i / (2 * s)) * ‖z - zSeq i‖ ^ 2) + F z
/-- Definitional unfolding of `proxMultiStageObj`. -/
theorem proxMultiStageObj_def (F : H → ℝ) (s : ℝ) (m : ℕ) (γ : ℕ → ℕ → ℝ) (zSeq : ℕ → H) (z : H) :
    proxMultiStageObj F s m γ zSeq z =
      (∑ i ∈ Finset.range m, (γ m i / (2 * s)) * ‖z - zSeq i‖ ^ 2) + F z := by rfl

/-- One `M`-stage outer step of the proximal single-step multi-stage scheme. -/
@[nolint defsWithUnderscore]
def IsProxMultiStageStep (F : H → ℝ) (s : ℝ) (M : ℕ) (γ : ℕ → ℕ → ℝ) (h_k h_next : H) : Prop :=
  ∃ zSeq : ℕ → H, zSeq 0 = h_k ∧
    (∀ m, 1 ≤ m → m ≤ M → IsMinOn (proxMultiStageObj F s m γ zSeq) Set.univ (zSeq m)) ∧
    zSeq M = h_next
/-- Definitional unfolding of `IsProxMultiStageStep`. -/
theorem isProxMultiStageStep_def (F : H → ℝ) (s : ℝ) (M : ℕ) (γ : ℕ → ℕ → ℝ) (h_k h_next : H) :
    IsProxMultiStageStep F s M γ h_k h_next ↔
      ∃ zSeq : ℕ → H, zSeq 0 = h_k ∧
        (∀ m, 1 ≤ m → m ≤ M → IsMinOn (proxMultiStageObj F s m γ zSeq) Set.univ (zSeq m)) ∧
        zSeq M = h_next := by exact Iff.rfl

/-- When `M = 1` and `γ 1 0 = 1`, `IsProxMultiStageStep` reduces to `IsProxBackwardEulerStep`. -/
theorem isProxMultiStageStep_one_iff (F : H → ℝ) (s : ℝ) (γ : ℕ → ℕ → ℝ) (hγ : γ 1 0 = 1)
    (h_k h_next : H) :
    IsProxMultiStageStep F s 1 γ h_k h_next ↔ IsProxBackwardEulerStep F s h_k h_next := by
  constructor
  · rintro ⟨zSeq, hz0, hmin, hz1⟩
    rw [isProxBackwardEulerStep_iff]; intro z hz
    have hm := hmin 1 le_rfl le_rfl; rw [hz1] at hm
    simpa [proxMultiStageObj, proxBackwardEulerObj_def, hz0, hγ] using hm hz
  · intro hbe
    refine ⟨fun m ↦ if m = 0 then h_k else h_next, rfl, fun m hm1 hm2 ↦ ?_, rfl⟩
    obtain rfl : m = 1 := le_antisymm hm2 hm1
    simp only [one_ne_zero, ↓reduceIte]; rw [isProxBackwardEulerStep_iff] at hbe
    intro z hz; simpa [proxMultiStageObj, proxBackwardEulerObj_def, hγ] using hbe hz

end MultiStageDefs

/-- Gradient of the stage-`m` objective `proxMultiStageObj F s m γ zSeq`. -/
theorem hasGradientAt_proxMultiStageObj [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → ℝ} (s : ℝ) (m : ℕ) (γ : ℕ → ℕ → ℝ) (zSeq : ℕ → H)
    {g z : H} (hg : HasGradientAt F g z) :
    HasGradientAt (proxMultiStageObj F s m γ zSeq)
      ((∑ i ∈ Finset.range m, (γ m i / s) • (z - zSeq i)) + g) z := by
  refine hasGradientAt_add (hasGradientAt_range_sum m _ _ z fun i _ ↦ ?_) hg
  have hi := hasGradientAt_mul_norm_sq_sub (γ m i / (2 * s)) (zSeq i) z
  rwa [show 2 * (γ m i / (2 * s)) = γ m i / s by by_cases hs : s = 0 <;> [simp [hs]; field_simp]]
    at hi

/-- First-order optimality equation at stage `m` of `Algorithm 2`:
`∑_{i=0}^{m-1} γ_{m,i} • (z^m - z^i) = s • f(z^m)`. -/
theorem multiStage_optimality_eq [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {f : H → H} {s : ℝ} (hs : s ≠ 0) (m : ℕ) (γ : ℕ → ℕ → ℝ) (zSeq : ℕ → H)
    (hmin : IsMinOn (proxMultiStageObj F s m γ zSeq) Set.univ (zSeq m))
    (hg : HasGradientAt F (-f (zSeq m)) (zSeq m)) :
    ∑ i ∈ Finset.range m, γ m i • (zSeq m - zSeq i) = s • f (zSeq m) := by
  have hzero := hasGradientAt_eq_zero_of_isMinOn_univ hmin
    (hasGradientAt_proxMultiStageObj s m γ zSeq hg)
  have hsum : ∑ i ∈ Finset.range m, (γ m i / s) • (zSeq m - zSeq i) = f (zSeq m) :=
    eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hzero)
  calc ∑ i ∈ Finset.range m, γ m i • (zSeq m - zSeq i)
      = ∑ i ∈ Finset.range m, s • ((γ m i / s) • (zSeq m - zSeq i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hs]
    _ = s • ∑ i ∈ Finset.range m, (γ m i / s) • (zSeq m - zSeq i) := Finset.smul_sum.symm
    _ = s • f (zSeq m) := by rw [hsum]

/-- Zaitzeff 3-stage second-order unconditionally stable coefficient matrix `Λ` in Section 2.2. -/
@[nolint defsWithUnderscore]
def zaitzeffOrderTwoMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![5, 0, 0], ![-2, 6, 0], ![-2, 3 / 14, 44 / 7]]
/-- Entry evaluation of `zaitzeffOrderTwoMatrix`. -/
@[simp] theorem zaitzeffOrderTwoMatrix_apply (i j : Fin 3) :
    zaitzeffOrderTwoMatrix i j =
      (![![5, 0, 0], ![-2, 6, 0], ![-2, 3 / 14, 44 / 7]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Zaitzeff 6-stage third-order coefficient matrix `Λ` in Section 2.2. -/
@[nolint defsWithUnderscore]
def zaitzeffOrderThreeMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![1117 / 100, 0, 0, 0, 0, 0], ![-75 / 10, 1943 / 100, 0, 0, 0, 0],
    ![-105 / 100, -475 / 100, 1398 / 100, 0, 0, 0], ![18 / 10, 5 / 100, -783 / 100, 138 / 10, 0, 0],
    ![62 / 10, -717 / 100, -133 / 100, 163 / 100, 1152 / 100, 0],
    ![-283 / 100, 469 / 100, 246 / 100, -1155 / 100, 668 / 100, 1195 / 100]]
/-- Entry evaluation of `zaitzeffOrderThreeMatrix`. -/
@[simp] theorem zaitzeffOrderThreeMatrix_apply (i j : Fin 6) :
    zaitzeffOrderThreeMatrix i j =
      (![![1117 / 100, 0, 0, 0, 0, 0], ![-75 / 10, 1943 / 100, 0, 0, 0, 0],
        ![-105 / 100, -475 / 100, 1398 / 100, 0, 0, 0],
        ![18 / 10, 5 / 100, -783 / 100, 138 / 10, 0, 0],
        ![62 / 10, -717 / 100, -133 / 100, 163 / 100, 1152 / 100, 0],
        ![-283 / 100, 469 / 100, 246 / 100, -1155 / 100, 668 / 100, 1195 / 100]] :
        Fin 6 → Fin 6 → ℝ) i j := by rfl

/-- Every row sum of `zaitzeffOrderTwoMatrix` is strictly positive (`5`, `4`, and `9 / 2`). -/
theorem zaitzeffOrderTwoMatrix_rowSum_pos :
    ∀ i : Fin 3, 0 < ∑ j : Fin 3, zaitzeffOrderTwoMatrix i j := fun i ↦ by
  fin_cases i <;>
    simp only [Fin.sum_univ_three, zaitzeffOrderTwoMatrix_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

/-- Every row sum of `zaitzeffOrderThreeMatrix` is strictly positive. -/
theorem zaitzeffOrderThreeMatrix_rowSum_pos :
    ∀ i : Fin 6, 0 < ∑ j : Fin 6, zaitzeffOrderThreeMatrix i j := fun i ↦ by
  fin_cases i <;>
    simp only [Fin.sum_univ_six, zaitzeffOrderThreeMatrix_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

/-- Exact scalar amplification function `R(z)` of the 3-stage Zaitzeff second-order scheme. -/
@[nolint defsWithUnderscore]
def zaitzeffOrderTwoAmp (z : ℝ) : ℝ :=
  (90 + (59 / 2) * z - 2 * z ^ 2) / ((5 - z) * (4 - z) * (9 / 2 - z))

/-- Scalar amplification verification for `zaitzeffOrderTwoMatrix` on `y' = λ y` (`z = s λ`):
polynomial recurrence identity, rational amplification formula, and `O(z^3)` truncation residual. -/
theorem zaitzeffOrderTwo_scalar_amplification (y₀ y₁ y₂ y₃ z : ℝ)
    (hs1 : zaitzeffOrderTwoMatrix 0 0 * (y₁ - y₀) = z * y₁)
    (hs2 : zaitzeffOrderTwoMatrix 1 0 * (y₂ - y₀) +
      zaitzeffOrderTwoMatrix 1 1 * (y₂ - y₁) = z * y₂)
    (hs3 : zaitzeffOrderTwoMatrix 2 0 * (y₃ - y₀) +
      zaitzeffOrderTwoMatrix 2 1 * (y₃ - y₁) +
      zaitzeffOrderTwoMatrix 2 2 * (y₃ - y₂) = z * y₃) :
    (5 - z) * (4 - z) * (9 / 2 - z) * y₃ = (90 + (59 / 2) * z - 2 * z ^ 2) * y₀ ∧
      (5 - z ≠ 0 → 4 - z ≠ 0 → 9 / 2 - z ≠ 0 →
        y₃ = zaitzeffOrderTwoAmp z * y₀ ∧
        (5 - z) * (4 - z) * (9 / 2 - z) * zaitzeffOrderTwoAmp z =
          90 + (59 / 2) * z - 2 * z ^ 2 ∧
        zaitzeffOrderTwoAmp z - (1 + z + z ^ 2 / 2) =
          z ^ 3 * (71 - 23 * z + 2 * z ^ 2) / (4 * (5 - z) * (4 - z) * (9 / 2 - z))) := by
  simp only [zaitzeffOrderTwoMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hs1 hs2 hs3
  have hy1 : (5 - z) * y₁ = 5 * y₀ := by linarith
  have hy2 : (4 - z) * y₂ = -2 * y₀ + 6 * y₁ := by linarith
  have hy2_prod : (5 - z) * (4 - z) * y₂ = (20 + 2 * z) * y₀ := by
    linear_combination (5 - z) * hy2 + 6 * hy1
  have hy3 : (9 / 2 - z) * y₃ = -2 * y₀ + (3 / 14) * y₁ + (44 / 7) * y₂ := by linarith
  have hmain : (5 - z) * (4 - z) * (9 / 2 - z) * y₃ = (90 + (59 / 2) * z - 2 * z ^ 2) * y₀ := by
    linear_combination (5 - z) * (4 - z) * hy3 + (3 / 14) * (4 - z) * hy1 + (44 / 7) * hy2_prod
  refine ⟨hmain, fun h5 h4 h92 ↦ ?_⟩
  have hden : (5 - z) * (4 - z) * (9 / 2 - z) ≠ 0 := mul_ne_zero (mul_ne_zero h5 h4) h92
  have hden4 : 4 * (5 - z) * (4 - z) * (9 / 2 - z) ≠ 0 := by
    rw [show 4 * (5 - z) * (4 - z) * (9 / 2 - z) = 4 * ((5 - z) * (4 - z) * (9 / 2 - z)) by ring]
    exact mul_ne_zero four_ne_zero hden
  exact ⟨by rw [zaitzeffOrderTwoAmp, div_mul_eq_mul_div, eq_div_iff hden]; linarith,
    by rw [zaitzeffOrderTwoAmp, mul_div_cancel₀ _ hden],
    by rw [zaitzeffOrderTwoAmp, div_sub' hden, div_eq_div_iff hden hden4]; ring⟩

/-- Complex rational amplification function `R(z)` of Zaitzeff's 3-stage second-order scheme. -/
@[nolint defsWithUnderscore]
def zaitzeffOrderTwoComplexAmp (z : ℂ) : ℂ :=
  (90 + (59 / 2) * z - 2 * z ^ 2) / ((5 - z) * (4 - z) * (9 / 2 - z))
/-- Compatibility of `zaitzeffOrderTwoComplexAmp` with `zaitzeffOrderTwoAmp`. -/
theorem zaitzeffOrderTwoComplexAmp_ofReal (z : ℝ) :
    zaitzeffOrderTwoComplexAmp z = (zaitzeffOrderTwoAmp z : ℂ) := by
  simp [zaitzeffOrderTwoComplexAmp, zaitzeffOrderTwoAmp]

/-- The denominator `(5 - z) * (4 - z) * (9 / 2 - z)` is nonzero on `z.re ≤ 0`. -/
theorem zaitzeffOrderTwoComplexAmp_denom_ne_zero_of_re_le {z : ℂ} (hz : z.re ≤ 0) :
    (5 - z) * (4 - z) * (9 / 2 - z) ≠ 0 := by
  have hne : ∀ c : ℝ, 0 < c → (c : ℂ) - z ≠ 0 := fun c hc h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith
  exact mul_ne_zero (mul_ne_zero (by simpa using hne 5 (by norm_num))
    (by simpa using hne 4 (by norm_num))) (by simpa using hne (9 / 2) (by norm_num))

/-- Exact real-imaginary polynomial identity for the squared modulus gap of Zaitzeff's scheme. -/
theorem zaitzeffOrderTwoComplexAmp_norm_sq_sub (z : ℂ) :
    ‖(5 - z) * (4 - z) * (9 / 2 - z)‖ ^ 2 - ‖90 + (59 / 2) * z - 2 * z ^ 2‖ ^ 2 =
      z.re ^ 6 - 27 * z.re ^ 5 + (1197 / 4) * z.re ^ 4 - (3391 / 2) * z.re ^ 3 +
        5580 * z.re ^ 2 - 16200 * z.re + z.im ^ 6 +
        z.im ^ 4 * (3 * z.re ^ 2 - 27 * z.re + 229 / 4) +
        z.im ^ 2 * (3 * z.re ^ 4 - 54 * z.re ^ 3 + (713 / 2) * z.re ^ 2 -
          (1951 / 2) * z.re) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.div_ofNat_re, Complex.div_ofNat_im]; ring

private lemma zaitzeffOrderTwo_poly_nonneg {x y : ℝ} (hx : x ≤ 0) :
    0 ≤ x ^ 6 - 27 * x ^ 5 + (1197 / 4) * x ^ 4 - (3391 / 2) * x ^ 3 + 5580 * x ^ 2 + y ^ 6 +
      y ^ 4 * (3 * x ^ 2 - 27 * x + 229 / 4) +
      y ^ 2 * (3 * x ^ 4 - 54 * x ^ 3 + (713 / 2) * x ^ 2 - (1951 / 2) * x) := by
  have hx0 : 0 ≤ -x := neg_nonneg.mpr hx
  have h1 : 0 ≤ (-x) ^ 6 + 27 * (-x) ^ 5 + (1197 / 4) * (-x) ^ 4 + (3391 / 2) * (-x) ^ 3 +
      5580 * (-x) ^ 2 + y ^ 6 + y ^ 4 * (3 * (-x) ^ 2 + 27 * (-x) + 229 / 4) +
      y ^ 2 * (3 * (-x) ^ 4 + 54 * (-x) ^ 3 + (713 / 2) * (-x) ^ 2 + (1951 / 2) * (-x)) := by
    positivity
  linarith [h1]

/-- Strict contractivity `‖zaitzeffOrderTwoComplexAmp z‖ < 1` on `z.re < 0`. -/
theorem zaitzeffOrderTwoComplexAmp_norm_lt_one_of_re_neg {z : ℂ} (hz : z.re < 0) :
    ‖zaitzeffOrderTwoComplexAmp z‖ < 1 := by
  have hden_pos : 0 < ‖(5 - z) * (4 - z) * (9 / 2 - z)‖ :=
    norm_pos_iff.mpr (zaitzeffOrderTwoComplexAmp_denom_ne_zero_of_re_le hz.le)
  have hgap : 0 < ‖(5 - z) * (4 - z) * (9 / 2 - z)‖ ^ 2 - ‖90 + (59 / 2) * z - 2 * z ^ 2‖ ^ 2 := by
    rw [zaitzeffOrderTwoComplexAmp_norm_sq_sub]
    linarith [zaitzeffOrderTwo_poly_nonneg (y := z.im) hz.le]
  rw [zaitzeffOrderTwoComplexAmp, norm_div, div_lt_one hden_pos]
  nlinarith [norm_nonneg (90 + (59 / 2) * z - 2 * z ^ 2)]

/-- Unconditional $A$-stability of Zaitzeff's 3-stage second-order proximal scheme
(`Dahlquist.IsAStableAmplification zaitzeffOrderTwoComplexAmp`). -/
theorem isAStableAmplification_zaitzeffOrderTwoComplexAmp :
    Dahlquist.IsAStableAmplification zaitzeffOrderTwoComplexAmp := by
  rw [Dahlquist.isAStableAmplification_iff]; intro z hz
  have hden_pos : 0 < ‖(5 - z) * (4 - z) * (9 / 2 - z)‖ :=
    norm_pos_iff.mpr (zaitzeffOrderTwoComplexAmp_denom_ne_zero_of_re_le hz)
  have hgap : 0 ≤ ‖(5 - z) * (4 - z) * (9 / 2 - z)‖ ^ 2 - ‖90 + (59 / 2) * z - 2 * z ^ 2‖ ^ 2 := by
    rw [zaitzeffOrderTwoComplexAmp_norm_sq_sub]
    linarith [zaitzeffOrderTwo_poly_nonneg (y := z.im) hz]
  rw [zaitzeffOrderTwoComplexAmp, norm_div, div_le_one hden_pos]
  nlinarith [norm_nonneg (90 + (59 / 2) * z - 2 * z ^ 2)]

end MultiStage

/-! ### Section 2.3–2.4 & Appendix B: Crank–Nicolson & BDF2–BDF4 Proximal Formulations -/

section CrankNicolsonAndBDF

variable {H : Type*}

section CrankNicolson

/-- One step of the implicit Crank–Nicolson scheme
`h_{k+1} = h_k + (s / 2) • (f(h_{k+1}) + f(h_k))`. -/
@[nolint defsWithUnderscore]
def IsCrankNicolsonStep [AddCommMonoid H] [Module ℝ H] (f : H → H) (s : ℝ) (h_k h_next : H) :
    Prop := h_next = h_k + (s / 2) • (f h_next + f h_k)
/-- Definitional unfolding of `IsCrankNicolsonStep`. -/
theorem isCrankNicolsonStep_def [AddCommMonoid H] [Module ℝ H] (f : H → H) (s : ℝ)
    (h_k h_next : H) :
    IsCrankNicolsonStep f s h_k h_next ↔ h_next = h_k + (s / 2) • (f h_next + f h_k) := by
  exact Iff.rfl
/-- Characterization of `IsCrankNicolsonStep`. -/
@[simp] theorem isCrankNicolsonStep_iff [AddCommMonoid H] [Module ℝ H] (f : H → H) (s : ℝ)
    (h_k h_next : H) :
    IsCrankNicolsonStep f s h_k h_next ↔ h_next = h_k + (s / 2) • (f h_next + f h_k) := by
  exact Iff.rfl

/-- Equivalence between `IsCrankNicolsonStep` and the stage equations of the canonical two-stage
implicit trapezoidal Runge–Kutta tableau `implicitTrapezoidTableau`. -/
theorem isCrankNicolsonStep_iff_implicitTrapezoidTableau [AddCommGroup H] [Module ℝ H]
    (f : H → H) (s : ℝ) (h_k h_next : H) :
    IsCrankNicolsonStep f s h_k h_next ↔
      NumericalAnalysis.RungeKutta.implicitTrapezoidTableau.IsStageSolution
        f s h_k ![h_k, h_next] := by
  rw [NumericalAnalysis.RungeKutta.isStageSolution_implicitTrapezoidTableau_iff,
    isCrankNicolsonStep_iff]
  simp [add_comm (f h_k) (f h_next)]

private lemma crankNicolson_grad_eq_zero_iff [AddCommGroup H] [Module ℝ H]
    {s : ℝ} (hs : s ≠ 0) (h_k h_next fn fk : H) :
    (2 / s) • (h_next - h_k) + -fn + -fk = 0 ↔ h_next = h_k + (s / 2) • (fn + fk) := by
  have hre : (2 / s) • (h_next - h_k) + -fn + -fk =
      (1 / (s / 2)) • (h_next - h_k) + -(fn + fk) := by
    rw [show (2 / s) = 1 / (s / 2) by field_simp]; abel
  rw [hre, inv_smul_add_neg_eq_zero_iff (div_ne_zero hs two_ne_zero) (h_next - h_k) (fn + fk)]
  exact ⟨eq_add_of_sub_eq', fun h ↦ sub_eq_iff_eq_add'.mpr h⟩

section HilbertCN
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proximal Crank–Nicolson variational objective
`‖z - h_k‖² / s + F(z) + ⟪z - h_k, ∇F(h_k)⟫`. -/
@[nolint defsWithUnderscore]
def proxCrankNicolsonObj (F : H → ℝ) (s : ℝ) (h_k z : H) : ℝ :=
  (1 / s) * ‖z - h_k‖ ^ 2 + F z + inner ℝ (z - h_k) (gradient F h_k)
/-- Definitional unfolding of `proxCrankNicolsonObj`. -/
theorem proxCrankNicolsonObj_def (F : H → ℝ) (s : ℝ) (h_k z : H) :
    proxCrankNicolsonObj F s h_k z =
      (1 / s) * ‖z - h_k‖ ^ 2 + F z + inner ℝ (z - h_k) (gradient F h_k) := by rfl

/-- One step of the proximal Crank–Nicolson scheme. -/
@[nolint defsWithUnderscore]
def IsProxCrankNicolsonStep (F : H → ℝ) (s : ℝ) (h_k h_next : H) : Prop :=
  IsMinOn (proxCrankNicolsonObj F s h_k) Set.univ h_next
/-- Definitional unfolding of `IsProxCrankNicolsonStep`. -/
theorem isProxCrankNicolsonStep_def (F : H → ℝ) (s : ℝ) (h_k h_next : H) :
    IsProxCrankNicolsonStep F s h_k h_next ↔
      IsMinOn (proxCrankNicolsonObj F s h_k) Set.univ h_next := by exact Iff.rfl
/-- Characterization of `IsProxCrankNicolsonStep`. -/
@[simp] theorem isProxCrankNicolsonStep_iff (F : H → ℝ) (s : ℝ) (h_k h_next : H) :
    IsProxCrankNicolsonStep F s h_k h_next ↔
      IsMinOn (proxCrankNicolsonObj F s h_k) Set.univ h_next := by exact Iff.rfl

/-- Gradient of the proximal Crank–Nicolson objective `proxCrankNicolsonObj F s h_k`. -/
theorem hasGradientAt_proxCrankNicolsonObj {F : H → ℝ} (s : ℝ) (h_k : H) {g z : H}
    (hg : HasGradientAt F g z) :
    HasGradientAt (proxCrankNicolsonObj F s h_k)
      ((2 / s) • (z - h_k) + g + gradient F h_k) z := by
  have hq := hasGradientAt_mul_norm_sq_sub (1 / s) h_k z
  rw [show (2 : ℝ) * (1 / s) = 2 / s by ring] at hq
  exact hasGradientAt_add (hasGradientAt_add hq hg)
    (hasGradientAt_inner_sub_const (gradient F h_k) h_k z)

/-- Appendix B factored gradient identity for Crank–Nicolson:
`2 • ((1 / s) • (z - h_k) + (1 / 2) • (g + ∇F(h_k)))`. -/
theorem appendixB_crankNicolson_gradient_eq {F : H → ℝ} (s : ℝ) (h_k : H) {g z : H}
    (hg : HasGradientAt F g z) :
    HasGradientAt (proxCrankNicolsonObj F s h_k)
      ((2 : ℝ) • ((1 / s) • (z - h_k) + (1 / 2 : ℝ) • (g + gradient F h_k))) z := by
  convert hasGradientAt_proxCrankNicolsonObj s h_k hg using 1; module

/-- Any minimizer of `proxCrankNicolsonObj F s h_k` with `∇F = -f` satisfies the Crank–Nicolson
update equation (`Eq. (12)`, Appendix B). -/
theorem isCrankNicolsonStep_of_isProxCrankNicolsonStep {F : H → ℝ} {f : H → H} {s : ℝ}
    (hs : s ≠ 0) {h_k h_next : H} (hgk : HasGradientAt F (-f h_k) h_k)
    (hgnext : HasGradientAt F (-f h_next) h_next)
    (hprox : IsProxCrankNicolsonStep F s h_k h_next) : IsCrankNicolsonStep f s h_k h_next := by
  have hgrad := hasGradientAt_proxCrankNicolsonObj s h_k hgnext; rw [hgk.gradient] at hgrad
  exact (crankNicolson_grad_eq_zero_iff hs h_k h_next (f h_next) (f h_k)).mp
    (hasGradientAt_eq_zero_of_isMinOn_univ hprox hgrad)

/-- Equivalence between proximal Crank–Nicolson and implicit Crank–Nicolson under convexity
(`Eq. (12)`, Appendix B). -/
theorem isProxCrankNicolsonStep_iff_isCrankNicolsonStep_of_convexOn {F : H → ℝ} {f : H → H}
    {s : ℝ} (hs : 0 < s) {h_k h_next : H}
    (hconv : ConvexOn ℝ Set.univ (proxCrankNicolsonObj F s h_k))
    (hf : ∀ z, HasGradientAt F (-f z) z) :
    IsProxCrankNicolsonStep F s h_k h_next ↔ IsCrankNicolsonStep f s h_k h_next := by
  have hgrad := hasGradientAt_proxCrankNicolsonObj s h_k (hf h_next)
  rw [(hf h_k).gradient] at hgrad
  rw [isProxCrankNicolsonStep_iff, isMinOn_univ_iff_hasGradientAt_zero_of_convexOn hconv hgrad,
    isCrankNicolsonStep_iff]
  exact crankNicolson_grad_eq_zero_iff hs.ne' h_k h_next (f h_next) (f h_k)

/-- Convexity of `proxCrankNicolsonObj F s h_k` when `F` is convex and `0 < s`. -/
theorem convexOn_proxCrankNicolsonObj_of_convexOn {F : H → ℝ} {s : ℝ} (hs : 0 < s) (h_k : H)
    (hF : ConvexOn ℝ Set.univ F) : ConvexOn ℝ Set.univ (proxCrankNicolsonObj F s h_k) := by
  refine (convexOn_quad_add (a := 1 / s) (by positivity) (gradient F h_k - (2 / s) • h_k)
    ((1 / s) * ‖h_k‖ ^ 2 - inner ℝ h_k (gradient F h_k)) hF).congr fun z _ ↦ ?_
  rw [proxCrankNicolsonObj, norm_sub_sq_real]
  simp only [inner_sub_left, inner_smul_left, real_inner_comm z h_k,
    real_inner_comm (gradient F h_k) z, starRingEnd_apply, star_trivial]; ring

end HilbertCN
end CrankNicolson

section BdfSteps
variable [AddCommGroup H] [Module ℝ H]

/-- One step of `BDF2`: `(3/2) h_{k+1} - (2 h_k - (1/2) h_{k-1}) = s f(h_{k+1})`. -/
@[nolint defsWithUnderscore]
def IsBdf2Step (f : H → H) (s : ℝ) (h₀ h₁ h_next : H) : Prop :=
  (3 / 2 : ℝ) • h_next - ((2 : ℝ) • h₀ - (1 / 2 : ℝ) • h₁) = s • f h_next
/-- Definitional unfolding of `IsBdf2Step`. -/
theorem isBdf2Step_def (f : H → H) (s : ℝ) (h₀ h₁ h_next : H) : IsBdf2Step f s h₀ h₁ h_next ↔
    (3 / 2 : ℝ) • h_next - ((2 : ℝ) • h₀ - (1 / 2 : ℝ) • h₁) = s • f h_next := by exact Iff.rfl
/-- Characterization of `IsBdf2Step`. -/
@[simp] theorem isBdf2Step_iff (f : H → H) (s : ℝ) (h₀ h₁ h_next : H) :
    IsBdf2Step f s h₀ h₁ h_next ↔
      (3 / 2 : ℝ) • h_next - ((2 : ℝ) • h₀ - (1 / 2 : ℝ) • h₁) = s • f h_next := by
  exact Iff.rfl
/-- Explicit solved form of `IsBdf2Step`. -/
theorem isBdf2Step_iff_eq (f : H → H) (s : ℝ) (h₀ h₁ h_next : H) : IsBdf2Step f s h₀ h₁ h_next ↔
    h_next = (4 / 3 : ℝ) • h₀ - (1 / 3 : ℝ) • h₁ + (2 * s / 3) • f h_next := by
  rw [isBdf2Step_iff, smul_sub_eq_zero_iff_of_ne_zero (c := (2 / 3 : ℝ)) (by norm_num),
    show (h_next = (4 / 3 : ℝ) • h₀ - (1 / 3 : ℝ) • h₁ + (2 * s / 3) • f h_next) ↔
      h_next - ((4 / 3 : ℝ) • h₀ - (1 / 3 : ℝ) • h₁ + (2 * s / 3) • f h_next) = 0 from
      sub_eq_zero.symm]
  exact iff_of_eq (congrArg (· = 0) (by module))
/-- Equivalence between `IsBdf2Step` and vanishing multistep defect of `LinearMultistep.bdf2`. -/
theorem isBdf2Step_iff_bdf2 (f : H → H) (s : ℝ) (h₀ h₁ h_next : H) {y : ℝ → H} {t : ℝ}
    (hy0 : y t = h₁) (hy1 : y (t + s) = h₀) (hy2 : y (t + 2 * s) = h_next) :
    IsBdf2Step f s h₀ h₁ h_next ↔
      LinearMultistep.bdf2.multistepDefect y (fun τ ↦ f (y τ)) t s = 0 := by
  rw [isBdf2Step_iff, LinearMultistep.multistepDefect_apply, Fin.sum_univ_three,
    smul_sub_eq_zero_iff_of_ne_zero (c := (2 / 3 : ℝ)) (by norm_num),
    show LinearMultistep.bdf2.alpha 0 = 1 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 1 = -4 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 2 = 1 from rfl,
    show LinearMultistep.bdf2.beta 0 = 0 from rfl, show LinearMultistep.bdf2.beta 1 = 0 from rfl,
    show LinearMultistep.bdf2.beta 2 = 2 / 3 from rfl]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, one_mul, add_zero, hy0, hy1, hy2, mul_zero, zero_smul, sub_zero, one_smul]
  exact iff_of_eq (congrArg (· = 0) (by module))

/-- One step of `BDF3` (Section 2.4). -/
@[nolint defsWithUnderscore]
def IsBdf3Step (f : H → H) (s : ℝ) (h₀ h₁ h₂ h_next : H) : Prop :=
  (11 / 6 : ℝ) • h_next - ((3 : ℝ) • h₀ - (3 / 2 : ℝ) • h₁ + (1 / 3 : ℝ) • h₂) = s • f h_next
/-- Definitional unfolding of `IsBdf3Step`. -/
theorem isBdf3Step_def (f : H → H) (s : ℝ) (h₀ h₁ h₂ h_next : H) : IsBdf3Step f s h₀ h₁ h₂ h_next ↔
    (11 / 6 : ℝ) • h_next - ((3 : ℝ) • h₀ - (3 / 2 : ℝ) • h₁ + (1 / 3 : ℝ) • h₂) = s • f h_next :=
  by exact Iff.rfl
/-- Characterization of `IsBdf3Step`. -/
@[simp] theorem isBdf3Step_iff (f : H → H) (s : ℝ) (h₀ h₁ h₂ h_next : H) :
    IsBdf3Step f s h₀ h₁ h₂ h_next ↔
      (11 / 6 : ℝ) • h_next - ((3 : ℝ) • h₀ - (3 / 2 : ℝ) • h₁ + (1 / 3 : ℝ) • h₂) = s • f h_next :=
  by exact Iff.rfl
/-- Equivalence between `IsBdf3Step` and vanishing multistep defect of `LinearMultistep.bdf3`. -/
theorem isBdf3Step_iff_bdf3 (f : H → H) (s : ℝ) (h₀ h₁ h₂ h_next : H) {y : ℝ → H} {t : ℝ}
    (hy0 : y t = h₂) (hy1 : y (t + s) = h₁) (hy2 : y (t + 2 * s) = h₀)
    (hy3 : y (t + 3 * s) = h_next) : IsBdf3Step f s h₀ h₁ h₂ h_next ↔
      LinearMultistep.bdf3.multistepDefect y (fun τ ↦ f (y τ)) t s = 0 := by
  rw [isBdf3Step_iff, LinearMultistep.multistepDefect_apply, Fin.sum_univ_four,
    smul_sub_eq_zero_iff_of_ne_zero (c := (6 / 11 : ℝ)) (by norm_num),
    show LinearMultistep.bdf3.alpha 0 = -2 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 1 = 9 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 2 = -18 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 3 = 1 from rfl,
    show LinearMultistep.bdf3.beta 0 = 0 from rfl, show LinearMultistep.bdf3.beta 1 = 0 from rfl,
    show LinearMultistep.bdf3.beta 2 = 0 from rfl, show LinearMultistep.bdf3.beta 3 =
      6 / 11 from rfl,
    show ((0 : Fin 4) : ℝ) = 0 by norm_num, show ((1 : Fin 4) : ℝ) = 1 by norm_num,
    show ((2 : Fin 4) : ℝ) = 2 by norm_num, show ((3 : Fin 4) : ℝ) = 3 by norm_num]
  simp only [zero_mul, one_mul, add_zero, hy0, hy1, hy2, hy3, mul_zero, zero_smul, sub_zero,
    one_smul]
  exact iff_of_eq (congrArg (· = 0) (by module))

/-- Normalized `4`-step Backward Differentiation Formula (`BDF4`). -/
@[nolint defsWithUnderscore]
def bdf4 : LinearMultistep 4 :=
  ⟨![3 / 25, -16 / 25, 36 / 25, -48 / 25, 1], ![0, 0, 0, 0, 12 / 25]⟩
/-- Definitional unfolding of `bdf4`. -/
theorem bdf4_def :
    bdf4 = ⟨![3 / 25, -16 / 25, 36 / 25, -48 / 25, 1], ![0, 0, 0, 0, 12 / 25]⟩ := by rfl
/-- Normalized `BDF4` satisfies `α_4 = 1`. -/
theorem isNormalized_bdf4 : bdf4.IsNormalized := by rfl
/-- Normalized `BDF4` is consistent of order `4`. -/
theorem isConsistentOfOrder_bdf4 : bdf4.IsConsistentOfOrder 4 := fun q hq ↦ by
  interval_cases q <;> (simp [bdf4, Fin.sum_univ_five, Nat.factorial]; norm_num)

/-- One step of `BDF4` (Section 2.4). -/
@[nolint defsWithUnderscore]
def IsBdf4Step (f : H → H) (s : ℝ) (h₀ h₁ h₂ h₃ h_next : H) : Prop :=
  (25 / 12 : ℝ) • h_next -
    ((4 : ℝ) • h₀ - (3 : ℝ) • h₁ + (4 / 3 : ℝ) • h₂ - (1 / 4 : ℝ) • h₃) = s • f h_next
/-- Definitional unfolding of `IsBdf4Step`. -/
theorem isBdf4Step_def (f : H → H) (s : ℝ) (h₀ h₁ h₂ h₃ h_next : H) :
    IsBdf4Step f s h₀ h₁ h₂ h₃ h_next ↔ (25 / 12 : ℝ) • h_next -
      ((4 : ℝ) • h₀ - (3 : ℝ) • h₁ + (4 / 3 : ℝ) • h₂ - (1 / 4 : ℝ) • h₃) = s • f h_next := by
  exact Iff.rfl
/-- Characterization of `IsBdf4Step`. -/
@[simp] theorem isBdf4Step_iff (f : H → H) (s : ℝ) (h₀ h₁ h₂ h₃ h_next : H) :
    IsBdf4Step f s h₀ h₁ h₂ h₃ h_next ↔ (25 / 12 : ℝ) • h_next -
      ((4 : ℝ) • h₀ - (3 : ℝ) • h₁ + (4 / 3 : ℝ) • h₂ - (1 / 4 : ℝ) • h₃) = s • f h_next := by
  exact Iff.rfl
/-- Equivalence between `IsBdf4Step` and vanishing multistep defect of `bdf4`. -/
theorem isBdf4Step_iff_bdf4 (f : H → H) (s : ℝ) (h₀ h₁ h₂ h₃ h_next : H) {y : ℝ → H} {t : ℝ}
    (hy0 : y t = h₃) (hy1 : y (t + s) = h₂) (hy2 : y (t + 2 * s) = h₁)
    (hy3 : y (t + 3 * s) = h₀) (hy4 : y (t + 4 * s) = h_next) :
    IsBdf4Step f s h₀ h₁ h₂ h₃ h_next ↔ bdf4.multistepDefect y (fun τ ↦ f (y τ)) t s = 0 := by
  rw [isBdf4Step_iff, LinearMultistep.multistepDefect_apply, Fin.sum_univ_five,
    smul_sub_eq_zero_iff_of_ne_zero (c := (12 / 25 : ℝ)) (by norm_num),
    show bdf4.alpha 0 = 3 / 25 from rfl, show bdf4.alpha 1 = -16 / 25 from rfl,
    show bdf4.alpha 2 = 36 / 25 from rfl, show bdf4.alpha 3 = -48 / 25 from rfl,
    show bdf4.alpha 4 = 1 from rfl, show bdf4.beta 0 = 0 from rfl, show bdf4.beta 1 = 0 from rfl,
    show bdf4.beta 2 = 0 from rfl, show bdf4.beta 3 = 0 from rfl, show bdf4.beta 4 =
      12 / 25 from rfl,
    show ((0 : Fin 5) : ℝ) = 0 by norm_num, show ((1 : Fin 5) : ℝ) = 1 by norm_num,
    show ((2 : Fin 5) : ℝ) = 2 by norm_num, show ((3 : Fin 5) : ℝ) = 3 by norm_num,
    show ((4 : Fin 5) : ℝ) = 4 by norm_num]
  simp only [zero_mul, one_mul, add_zero, hy0, hy1, hy2, hy3, hy4, mul_zero, zero_smul, sub_zero,
    one_smul]
  exact iff_of_eq (congrArg (· = 0) (by module))

end BdfSteps

section BdfProxDefs
variable [NormedAddCommGroup H]
/-- Proximal `BDF2` variational objective (Section 2.4). -/
@[nolint defsWithUnderscore]
def proxBdf2Obj (F : H → ℝ) (s : ℝ) (h₀ h₁ z : H) : ℝ :=
  (1 / s) * ‖z - h₀‖ ^ 2 - (1 / (4 * s)) * ‖z - h₁‖ ^ 2 + F z
/-- Definitional unfolding of `proxBdf2Obj`. -/
theorem proxBdf2Obj_def (F : H → ℝ) (s : ℝ) (h₀ h₁ z : H) :
    proxBdf2Obj F s h₀ h₁ z = (1 / s) * ‖z - h₀‖ ^ 2 - (1 / (4 * s)) * ‖z - h₁‖ ^ 2 + F z := by
  rfl
/-- One step of the proximal `BDF2` scheme (Section 2.4). -/
@[nolint defsWithUnderscore]
def IsProxBdf2Step (F : H → ℝ) (s : ℝ) (h₀ h₁ h_next : H) : Prop :=
  IsMinOn (proxBdf2Obj F s h₀ h₁) Set.univ h_next
/-- Definitional unfolding of `IsProxBdf2Step`. -/
theorem isProxBdf2Step_def (F : H → ℝ) (s : ℝ) (h₀ h₁ h_next : H) :
    IsProxBdf2Step F s h₀ h₁ h_next ↔ IsMinOn (proxBdf2Obj F s h₀ h₁) Set.univ h_next := by
  exact Iff.rfl
/-- Characterization of `IsProxBdf2Step`. -/
@[simp] theorem isProxBdf2Step_iff (F : H → ℝ) (s : ℝ) (h₀ h₁ h_next : H) :
    IsProxBdf2Step F s h₀ h₁ h_next ↔ IsMinOn (proxBdf2Obj F s h₀ h₁) Set.univ h_next := by
  exact Iff.rfl
/-- Proximal `BDF3` variational objective (Section 2.4). -/
@[nolint defsWithUnderscore]
def proxBdf3Obj (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ z : H) : ℝ :=
  (3 / (2 * s)) * ‖z - h₀‖ ^ 2 - (3 / (4 * s)) * ‖z - h₁‖ ^ 2 + (1 / (6 * s)) * ‖z - h₂‖ ^ 2 + F z
/-- Definitional unfolding of `proxBdf3Obj`. -/
theorem proxBdf3Obj_def (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ z : H) : proxBdf3Obj F s h₀ h₁ h₂ z =
    (3 / (2 * s)) * ‖z - h₀‖ ^ 2 - (3 / (4 * s)) * ‖z - h₁‖ ^ 2 +
      (1 / (6 * s)) * ‖z - h₂‖ ^ 2 + F z := by rfl
/-- One step of the proximal `BDF3` scheme (Section 2.4). -/
@[nolint defsWithUnderscore]
def IsProxBdf3Step (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ h_next : H) : Prop :=
  IsMinOn (proxBdf3Obj F s h₀ h₁ h₂) Set.univ h_next
/-- Definitional unfolding of `IsProxBdf3Step`. -/
theorem isProxBdf3Step_def (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ h_next : H) :
    IsProxBdf3Step F s h₀ h₁ h₂ h_next ↔ IsMinOn (proxBdf3Obj F s h₀ h₁ h₂) Set.univ h_next := by
  exact Iff.rfl
/-- Characterization of `IsProxBdf3Step`. -/
@[simp] theorem isProxBdf3Step_iff (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ h_next : H) :
    IsProxBdf3Step F s h₀ h₁ h₂ h_next ↔ IsMinOn (proxBdf3Obj F s h₀ h₁ h₂) Set.univ h_next := by
  exact Iff.rfl
/-- Proximal `BDF4` variational objective (Section 2.4, with corrected `‖z - h₃‖²`). -/
@[nolint defsWithUnderscore]
def proxBdf4Obj (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ h₃ z : H) : ℝ :=
  (2 / s) * ‖z - h₀‖ ^ 2 - (3 / (2 * s)) * ‖z - h₁‖ ^ 2 +
    (2 / (3 * s)) * ‖z - h₂‖ ^ 2 - (1 / (8 * s)) * ‖z - h₃‖ ^ 2 + F z
/-- Definitional unfolding of `proxBdf4Obj`. -/
theorem proxBdf4Obj_def (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ h₃ z : H) : proxBdf4Obj F s h₀ h₁ h₂ h₃ z =
    (2 / s) * ‖z - h₀‖ ^ 2 - (3 / (2 * s)) * ‖z - h₁‖ ^ 2 +
      (2 / (3 * s)) * ‖z - h₂‖ ^ 2 - (1 / (8 * s)) * ‖z - h₃‖ ^ 2 + F z := by rfl
/-- One step of the proximal `BDF4` scheme (Section 2.4). -/
@[nolint defsWithUnderscore]
def IsProxBdf4Step (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ h₃ h_next : H) : Prop :=
  IsMinOn (proxBdf4Obj F s h₀ h₁ h₂ h₃) Set.univ h_next
/-- Definitional unfolding of `IsProxBdf4Step`. -/
theorem isProxBdf4Step_def (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ h₃ h_next : H) :
    IsProxBdf4Step F s h₀ h₁ h₂ h₃ h_next ↔
      IsMinOn (proxBdf4Obj F s h₀ h₁ h₂ h₃) Set.univ h_next := by exact Iff.rfl
/-- Characterization of `IsProxBdf4Step`. -/
@[simp] theorem isProxBdf4Step_iff (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ h₃ h_next : H) :
    IsProxBdf4Step F s h₀ h₁ h₂ h₃ h_next ↔
      IsMinOn (proxBdf4Obj F s h₀ h₁ h₂ h₃) Set.univ h_next := by exact Iff.rfl
end BdfProxDefs

section BdfHilbert
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Gradient of the proximal `BDF2` objective `proxBdf2Obj F s h₀ h₁` (Appendix B). -/
theorem hasGradientAt_proxBdf2Obj {F : H → ℝ} (s : ℝ) (h₀ h₁ : H) {g z : H}
    (hg : HasGradientAt F g z) :
    HasGradientAt (proxBdf2Obj F s h₀ h₁)
      ((1 / s) • ((3 / 2 : ℝ) • z - ((2 : ℝ) • h₀ - (1 / 2 : ℝ) • h₁)) + g) z := by
  have hq0 := hasGradientAt_div_norm_sq_sub 1 1 2 s one_ne_zero (by norm_num) h₀ z
  have hq1 := hasGradientAt_div_norm_sq_sub 1 4 (1 / 2) s (by norm_num) (by norm_num) h₁ z
  have hsum := hasGradientAt_add (hasGradientAt_sub hq0 hq1) hg
  simp only [one_mul] at hsum
  change HasGradientAt (fun x ↦ (1 / s) * ‖x - h₀‖ ^ 2 - (1 / (4 * s)) * ‖x - h₁‖ ^ 2 + F x) _ z
  convert hsum using 1; rw [← smul_sub]; congr 2; module
/-- Appendix B difference-form gradient identity for `BDF2`. -/
theorem appendixB_bdf2_gradient_eq {F : H → ℝ} (s : ℝ) (h₀ h₁ : H) {g z : H}
    (hg : HasGradientAt F g z) :
    HasGradientAt (proxBdf2Obj F s h₀ h₁)
      ((1 / s) • ((2 : ℝ) • (z - h₀) - (1 / 2 : ℝ) • (z - h₁)) + g) z := by
  convert hasGradientAt_proxBdf2Obj s h₀ h₁ hg using 1; module
/-- Any minimizer of `proxBdf2Obj F s h₀ h₁` with `∇F = -f` satisfies `IsBdf2Step`. -/
theorem isBdf2Step_of_isProxBdf2Step {F : H → ℝ} {f : H → H} {s : ℝ} (hs : s ≠ 0)
    {h₀ h₁ h_next : H} (hg : HasGradientAt F (-f h_next) h_next)
    (hprox : IsProxBdf2Step F s h₀ h₁ h_next) : IsBdf2Step f s h₀ h₁ h_next :=
  (inv_smul_add_neg_eq_zero_iff hs _ (f h_next)).mp
    (hasGradientAt_eq_zero_of_isMinOn_univ hprox (hasGradientAt_proxBdf2Obj s h₀ h₁ hg))
/-- Equivalence between proximal `BDF2` and implicit `BDF2` under convexity. -/
theorem isProxBdf2Step_iff_isBdf2Step_of_convexOn {F : H → ℝ} {f : H → H} {s : ℝ} (hs : 0 < s)
    {h₀ h₁ h_next : H} (hconv : ConvexOn ℝ Set.univ (proxBdf2Obj F s h₀ h₁))
    (hf : ∀ z, HasGradientAt F (-f z) z) :
    IsProxBdf2Step F s h₀ h₁ h_next ↔ IsBdf2Step f s h₀ h₁ h_next := by
  rw [isProxBdf2Step_iff, isMinOn_univ_iff_hasGradientAt_zero_of_convexOn hconv
    (hasGradientAt_proxBdf2Obj s h₀ h₁ (hf h_next)),
    inv_smul_add_neg_eq_zero_iff hs.ne' _ (f h_next), isBdf2Step_iff]

/-- Gradient of the proximal `BDF3` objective `proxBdf3Obj F s h₀ h₁ h₂` (Appendix B). -/
theorem hasGradientAt_proxBdf3Obj {F : H → ℝ} (s : ℝ) (h₀ h₁ h₂ : H) {g z : H}
    (hg : HasGradientAt F g z) :
    HasGradientAt (proxBdf3Obj F s h₀ h₁ h₂)
      ((1 / s) • ((11 / 6 : ℝ) • z -
        ((3 : ℝ) • h₀ - (3 / 2 : ℝ) • h₁ + (1 / 3 : ℝ) • h₂)) + g) z := by
  have hq0 := hasGradientAt_div_norm_sq_sub 3 2 3 s (by norm_num) (by norm_num) h₀ z
  have hq1 := hasGradientAt_div_norm_sq_sub 3 4 (3 / 2) s (by norm_num) (by norm_num) h₁ z
  have hq2 := hasGradientAt_div_norm_sq_sub 1 6 (1 / 3) s (by norm_num) (by norm_num) h₂ z
  change HasGradientAt (fun x ↦ (3 / (2 * s)) * ‖x - h₀‖ ^ 2 - (3 / (4 * s)) * ‖x - h₁‖ ^ 2 +
    (1 / (6 * s)) * ‖x - h₂‖ ^ 2 + F x) _ z
  convert hasGradientAt_add (hasGradientAt_add (hasGradientAt_sub hq0 hq1) hq2) hg using 1
  rw [← smul_sub, ← smul_add]; congr 2; module

/-- Any minimizer of `proxBdf3Obj F s h₀ h₁ h₂` with `∇F = -f` satisfies `IsBdf3Step`. -/
theorem isBdf3Step_of_isProxBdf3Step {F : H → ℝ} {f : H → H} {s : ℝ} (hs : s ≠ 0)
    {h₀ h₁ h₂ h_next : H} (hg : HasGradientAt F (-f h_next) h_next)
    (hprox : IsProxBdf3Step F s h₀ h₁ h₂ h_next) : IsBdf3Step f s h₀ h₁ h₂ h_next :=
  (inv_smul_add_neg_eq_zero_iff hs _ (f h_next)).mp
    (hasGradientAt_eq_zero_of_isMinOn_univ hprox (hasGradientAt_proxBdf3Obj s h₀ h₁ h₂ hg))

/-- Equivalence between proximal `BDF3` and implicit `BDF3` under convexity. -/
theorem isProxBdf3Step_iff_isBdf3Step_of_convexOn {F : H → ℝ} {f : H → H} {s : ℝ} (hs : 0 < s)
    {h₀ h₁ h₂ h_next : H} (hconv : ConvexOn ℝ Set.univ (proxBdf3Obj F s h₀ h₁ h₂))
    (hf : ∀ z, HasGradientAt F (-f z) z) :
    IsProxBdf3Step F s h₀ h₁ h₂ h_next ↔ IsBdf3Step f s h₀ h₁ h₂ h_next := by
  rw [isProxBdf3Step_iff, isMinOn_univ_iff_hasGradientAt_zero_of_convexOn hconv
    (hasGradientAt_proxBdf3Obj s h₀ h₁ h₂ (hf h_next)),
    inv_smul_add_neg_eq_zero_iff hs.ne' _ (f h_next), isBdf3Step_iff]

/-- Gradient of the proximal `BDF4` objective `proxBdf4Obj F s h₀ h₁ h₂ h₃` (Appendix B). -/
theorem hasGradientAt_proxBdf4Obj {F : H → ℝ} (s : ℝ) (h₀ h₁ h₂ h₃ : H) {g z : H}
    (hg : HasGradientAt F g z) :
    HasGradientAt (proxBdf4Obj F s h₀ h₁ h₂ h₃)
      ((1 / s) • ((25 / 12 : ℝ) • z -
        ((4 : ℝ) • h₀ - (3 : ℝ) • h₁ + (4 / 3 : ℝ) • h₂ - (1 / 4 : ℝ) • h₃)) + g) z := by
  have hq0 := hasGradientAt_div_norm_sq_sub 2 1 4 s one_ne_zero (by norm_num) h₀ z
  have hq1 := hasGradientAt_div_norm_sq_sub 3 2 3 s (by norm_num) (by norm_num) h₁ z
  have hq2 := hasGradientAt_div_norm_sq_sub 2 3 (4 / 3) s (by norm_num) (by norm_num) h₂ z
  have hq3 := hasGradientAt_div_norm_sq_sub 1 8 (1 / 4) s (by norm_num) (by norm_num) h₃ z
  have hsum := hasGradientAt_add
    (hasGradientAt_sub (hasGradientAt_add (hasGradientAt_sub hq0 hq1) hq2) hq3) hg
  simp only [one_mul] at hsum
  change HasGradientAt (fun x ↦ (2 / s) * ‖x - h₀‖ ^ 2 - (3 / (2 * s)) * ‖x - h₁‖ ^ 2 +
    (2 / (3 * s)) * ‖x - h₂‖ ^ 2 - (1 / (8 * s)) * ‖x - h₃‖ ^ 2 + F x) _ z
  convert hsum using 1; rw [← smul_sub, ← smul_add, ← smul_sub]; congr 2; module

/-- Any minimizer of `proxBdf4Obj F s h₀ h₁ h₂ h₃` with `∇F = -f` satisfies `IsBdf4Step`. -/
theorem isBdf4Step_of_isProxBdf4Step {F : H → ℝ} {f : H → H} {s : ℝ} (hs : s ≠ 0)
    {h₀ h₁ h₂ h₃ h_next : H} (hg : HasGradientAt F (-f h_next) h_next)
    (hprox : IsProxBdf4Step F s h₀ h₁ h₂ h₃ h_next) : IsBdf4Step f s h₀ h₁ h₂ h₃ h_next :=
  (inv_smul_add_neg_eq_zero_iff hs _ (f h_next)).mp
    (hasGradientAt_eq_zero_of_isMinOn_univ hprox (hasGradientAt_proxBdf4Obj s h₀ h₁ h₂ h₃ hg))

/-- Equivalence between proximal `BDF4` and implicit `BDF4` under convexity. -/
theorem isProxBdf4Step_iff_isBdf4Step_of_convexOn {F : H → ℝ} {f : H → H} {s : ℝ} (hs : 0 < s)
    {h₀ h₁ h₂ h₃ h_next : H} (hconv : ConvexOn ℝ Set.univ (proxBdf4Obj F s h₀ h₁ h₂ h₃))
    (hf : ∀ z, HasGradientAt F (-f z) z) :
    IsProxBdf4Step F s h₀ h₁ h₂ h₃ h_next ↔ IsBdf4Step f s h₀ h₁ h₂ h₃ h_next := by
  rw [isProxBdf4Step_iff, isMinOn_univ_iff_hasGradientAt_zero_of_convexOn hconv
    (hasGradientAt_proxBdf4Obj s h₀ h₁ h₂ h₃ (hf h_next)),
    inv_smul_add_neg_eq_zero_iff hs.ne' _ (f h_next), isBdf4Step_iff]

end BdfHilbert

section BdfConvex
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convexity of `proxBdf2Obj F s h₀ h₁` when `F` is convex and `0 < s`. -/
theorem convexOn_proxBdf2Obj_of_convexOn {F : H → ℝ} {s : ℝ} (hs : 0 < s) (h₀ h₁ : H)
    (hF : ConvexOn ℝ Set.univ F) : ConvexOn ℝ Set.univ (proxBdf2Obj F s h₀ h₁) := by
  refine (convexOn_quad_add (a := 3 / (4 * s)) (by positivity)
    ((-(2 / s)) • h₀ + (1 / (2 * s)) • h₁)
    ((1 / s) * ‖h₀‖ ^ 2 - (1 / (4 * s)) * ‖h₁‖ ^ 2) hF).congr fun z _ ↦ ?_
  rw [proxBdf2Obj, norm_sub_sq_real, norm_sub_sq_real]
  simp only [inner_add_left, inner_smul_left, real_inner_comm z h₀, real_inner_comm z h₁,
    starRingEnd_apply, star_trivial]; ring

/-- Convexity of `proxBdf3Obj F s h₀ h₁ h₂` when `F` is convex and `0 < s`. -/
theorem convexOn_proxBdf3Obj_of_convexOn {F : H → ℝ} {s : ℝ} (hs : 0 < s) (h₀ h₁ h₂ : H)
    (hF : ConvexOn ℝ Set.univ F) : ConvexOn ℝ Set.univ (proxBdf3Obj F s h₀ h₁ h₂) := by
  refine (convexOn_quad_add (a := 11 / (12 * s)) (by positivity)
    ((-(3 / s)) • h₀ + (3 / (2 * s)) • h₁ - (1 / (3 * s)) • h₂)
    ((3 / (2 * s)) * ‖h₀‖ ^ 2 - (3 / (4 * s)) * ‖h₁‖ ^ 2 +
      (1 / (6 * s)) * ‖h₂‖ ^ 2) hF).congr fun z _ ↦ ?_
  rw [proxBdf3Obj, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  simp only [inner_sub_left, inner_add_left, inner_smul_left,
    real_inner_comm z h₀, real_inner_comm z h₁, real_inner_comm z h₂,
    starRingEnd_apply, star_trivial]; ring

/-- Convexity of `proxBdf4Obj F s h₀ h₁ h₂ h₃` when `F` is convex and `0 < s`. -/
theorem convexOn_proxBdf4Obj_of_convexOn {F : H → ℝ} {s : ℝ} (hs : 0 < s) (h₀ h₁ h₂ h₃ : H)
    (hF : ConvexOn ℝ Set.univ F) : ConvexOn ℝ Set.univ (proxBdf4Obj F s h₀ h₁ h₂ h₃) := by
  refine (convexOn_quad_add (a := 25 / (24 * s)) (by positivity)
    ((-(4 / s)) • h₀ + (3 / s) • h₁ - (4 / (3 * s)) • h₂ + (1 / (4 * s)) • h₃)
    ((2 / s) * ‖h₀‖ ^ 2 - (3 / (2 * s)) * ‖h₁‖ ^ 2 +
      (2 / (3 * s)) * ‖h₂‖ ^ 2 - (1 / (8 * s)) * ‖h₃‖ ^ 2) hF).congr fun z _ ↦ ?_
  rw [proxBdf4Obj, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  simp only [inner_sub_left, inner_add_left, inner_smul_left,
    real_inner_comm z h₀, real_inner_comm z h₁, real_inner_comm z h₂, real_inner_comm z h₃,
    starRingEnd_apply, star_trivial]; ring

end BdfConvex

end CrankNicolsonAndBDF

end Papers.arxiv_2204_08621
