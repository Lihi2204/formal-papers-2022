module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.VolterraOperators

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Coordinatewise Mild Operators, Continuity, and Variation-of-Constants Equivalence

Coordinatewise mild-solution operators for Section 3 of Jorge González-Camus (`arXiv:2207.14110v2`),
in Lean with standard Lean axioms. Because $\ell^\infty(\mathbb{Z})$ is non-separable, a
coordinatewise measurable nonlinearity $f : \mathbb{R} \times \mathbb{R}_0^+ \to \mathbb{R}$ does
not necessarily compose with $u : \mathbb{R} \to \ell^\infty(\mathbb{Z})$ to an
`AEStronglyMeasurable` $\ell^\infty(\mathbb{Z})$-valued function. We define the coordinatewise
Duhamel mild operators `mildCoord` and `shiftedMildCoord`, prove agreement with `mildOp` and
`shiftedMildOp` under Bochner measurability, establish $\ell^\infty(\mathbb{Z})$-norm continuity
on $[0, \infty)$ under only coordinatewise measurability and uniform boundedness, and prove the
coordinatewise variation-of-constants equivalence `mildCoord_eq_shiftedMildCoord_iff`.

## Main declarations

* `aestronglyMeasurable_nemytskiiCoord`.
* `mildCoordVal`, `mildCoord`, `mildCoord_of_nonpos`, `mildCoord_zero`, `memℓp_mildCoordVal_of_le`,
  `mildCoord_apply`, `mildCoord_eq_mildOp`.
* `shiftedMildCoord`, `shiftedMildCoord_def`, `shiftedMildCoord_zero`, `shiftedMildCoord_apply`,
  `shiftedMildCoord_eq_shiftedMildOp`.
* `continuousOn_mildCoord`, `continuousOn_shiftedMildCoord`,
  `continuousOn_shiftedMildCoord_of_mem_LSet`.
* `mildCoord_eq_shiftedMildCoord_iff`, `mildCoord_eq_shiftedMildCoord_iff_of_measurable`.

## Source correspondence

* Section 3 (`main.tex`, lines 419–473): `\eqref{Auxequation}`,
  `\eqref{fixedpointoperator}`, continuity of $\mathcal{K}_\beta$ on
  $C(\mathbb{R}^+, \mathcal{L}_\gamma)$, and the coordinatewise equivalence between the unshifted
  and $-\rho I$-shifted mild equations.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Coordinatewise Series, Measurability, and Integrability Helpers -/

private def coordCLM (n : ℤ) : ConvL1 →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : Multiplicative ℤ ↦ ℝ) 1 (Multiplicative.ofAdd n)).comp
    (DiscreteConvolution.MonoidLpOneAlgebra.linearIsometryEquiv ℝ
      (Multiplicative ℤ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma aestronglyMeasurable_tsum_int {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {F : ℤ → α → ℝ} (hF : ∀ j : ℤ, AEStronglyMeasurable (F j) μ)
    (hsum : ∀ᵐ x ∂μ, Summable fun j : ℤ ↦ F j x) :
    AEStronglyMeasurable (fun x ↦ ∑' j : ℤ, F j x) μ := by
  let e : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun N x ↦ ∑ k ∈ Finset.range N, F (e k) x)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hF (e k)) ?_
  filter_upwards [hsum] with x hx
  have hxe : Summable fun k : ℕ ↦ F (e k) x := (e.summable_iff).mpr hx
  simpa only [Function.comp_apply, ← e.tsum_eq fun j ↦ F j x] using hxe.hasSum.tendsto_sum_nat

private lemma summable_norm_ofConv_mul {n : ℤ} (k : ConvL1) {v : ℤ → ℝ} {M : ℝ}
    (hv : ∀ j : ℤ, |v j| ≤ M) :
    Summable fun j : ℤ ↦ ‖k.ofConv (Multiplicative.ofAdd (n - j)) * v j‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
    (((Equiv.subLeft n).summable_iff.2 (summable_norm_ofConv_int k)).mul_right M)

private lemma abs_tsum_ofConv_mul_le {n : ℤ} (k : ConvL1) {v : ℤ → ℝ} {M : ℝ}
    (hv : ∀ j : ℤ, |v j| ≤ M) :
    |∑' j : ℤ, k.ofConv (Multiplicative.ofAdd (n - j)) * v j| ≤ ‖k‖ * M := by
  have hsn := summable_norm_ofConv_mul (n := n) k hv
  have hts : (∑' j : ℤ, ‖k.ofConv (Multiplicative.ofAdd (n - j))‖) = ‖k‖ :=
    ((Equiv.subLeft n).tsum_eq fun m : ℤ ↦ ‖k.ofConv (Multiplicative.ofAdd m)‖).trans
      (tsum_norm_ofConv_int k)
  calc |∑' j : ℤ, k.ofConv (Multiplicative.ofAdd (n - j)) * v j|
      ≤ ∑' j : ℤ, ‖k.ofConv (Multiplicative.ofAdd (n - j)) * v j‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' j : ℤ, ‖k.ofConv (Multiplicative.ofAdd (n - j))‖ * M :=
        hsn.tsum_le_tsum (fun j ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
          (((Equiv.subLeft n).summable_iff.2 (summable_norm_ofConv_int k)).mul_right M)
    _ = ‖k‖ * M := by rw [tsum_mul_right, hts]

private lemma norm_integralResolventKernel_le_of_le (a : ConvL1) {β t R : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (ht0 : 0 ≤ t) (htR : t ≤ R) :
    ‖integralResolventKernel a β t‖ ≤ Real.mittagLeffler β β (‖a‖ * R ^ β) * t ^ (β - 1) :=
  (norm_integralResolventKernel_le a hβ0 hβ1 ht0).trans
    ((mul_le_mul_of_nonneg_left (mittagLeffler_rpow_le hβ0 hβ0 a ht0 htR)
      (Real.rpow_nonneg ht0 _)).trans_eq (by ring))

private lemma abs_ofConv_integralResolventKernel_le (a : ConvL1) {β t R : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (ht0 : 0 ≤ t) (htR : t ≤ R) (m : ℤ) :
    |(integralResolventKernel a β t).ofConv (Multiplicative.ofAdd m)| ≤
      Real.mittagLeffler β β (‖a‖ * R ^ β) * t ^ (β - 1) := by
  have h2 := lp.norm_apply_le_norm (p := 1) (by simp)
    ((DiscreteConvolution.MonoidLpOneAlgebra.linearIsometryEquiv ℝ
      (Multiplicative ℤ)) (integralResolventKernel a β t)) (Multiplicative.ofAdd m)
  rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h2
  exact h2.trans (norm_integralResolventKernel_le_of_le a hβ0 hβ1 ht0 htR)

private lemma integrableOn_sub_rpow_Ioo {β : ℝ} (hβ0 : 0 < β) (a b C : ℝ) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ C * (b - s) ^ (β - 1)) (Set.Ioo a b) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) a b).const_mul C

private lemma integral_sub_rpow_Ioo {β : ℝ} (hβ0 : 0 < β) (a b C : ℝ) (hab : a ≤ b) :
    (∫ s in Set.Ioo a b, C * (b - s) ^ (β - 1)) = C * ((b - a) ^ β / β) := by
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    TauCeti.integral_sub_rpow (by linarith) a b, sub_add_cancel]

/-- Coordinatewise `AEStronglyMeasurable` composition with a jointly measurable nonlinearity. -/
theorem aestronglyMeasurable_nemytskiiCoord {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (c : ℝ) {u : ℝ → lpSeq ∞}
    (hu : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u s j) (volume.restrict (Set.Ici 0)))
    (j : ℤ) :
    AEStronglyMeasurable (fun s : ℝ ↦ f (j - c * s) (u s j)) (volume.restrict (Set.Ici 0)) :=
  (hf.comp_aemeasurable ((measurable_const.sub (measurable_const.mul
    measurable_id)).aemeasurable.prodMk (hu j).aemeasurable)).aestronglyMeasurable

/-! ### 2. Coordinatewise Mild Operators (`mildCoord`, `shiftedMildCoord`) -/

/-- Coordinate value of the Duhamel mild operator before checking $\ell^\infty(\mathbb{Z})$
membership. -/
def mildCoordVal (a : ConvL1) (β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞)
    (t : ℝ) (n : ℤ) : ℝ :=
  (convOp ∞ (resolventKernel a β t) φ) n +
    ∫ s in Set.Ioo 0 t, ∑' j : ℤ,
      (integralResolventKernel a β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
        f (j - c * s) (u s j)

/-- Definitional unfolding of `mildCoordVal`. -/
lemma mildCoordVal_def (a : ConvL1) (β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞)
    (t : ℝ) (n : ℤ) :
    mildCoordVal a β c f φ u t n = (convOp ∞ (resolventKernel a β t) φ) n +
      ∫ s in Set.Ioo 0 t, ∑' j : ℤ,
        (integralResolventKernel a β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          f (j - c * s) (u s j) := by rfl

/-- Coordinatewise Duhamel mild-solution operator on $\ell^\infty(\mathbb{Z})$, returning `0` if
the sequence of coordinate values does not lie in $\ell^\infty(\mathbb{Z})$. -/
def mildCoord (a : ConvL1) (β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞)
    (t : ℝ) : lpSeq ∞ := by
  classical
  exact if h : Memℓp (mildCoordVal a β c f φ u t) ∞ then ⟨mildCoordVal a β c f φ u t, h⟩ else 0

/-- Coordinate evaluation of `mildCoord` when `Memℓp` holds. -/
theorem mildCoord_apply_of_memℓp {a : ConvL1} {β c : ℝ} {f : ℝ → ℝ → ℝ} {φ : lpSeq ∞}
    {u : ℝ → lpSeq ∞} {t : ℝ} (h : Memℓp (mildCoordVal a β c f φ u t) ∞) (n : ℤ) :
    (mildCoord a β c f φ u t) n = mildCoordVal a β c f φ u t n := by
  classical rw [mildCoord]; split_ifs; rfl

/-- For `t ≤ 0`, `mildCoord a β c f φ u t` reduces to `convOp ∞ (resolventKernel a β t) φ`. -/
theorem mildCoord_of_nonpos (a : ConvL1) (β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞)
    (u : ℝ → lpSeq ∞) {t : ℝ} (ht : t ≤ 0) :
    mildCoord a β c f φ u t = convOp ∞ (resolventKernel a β t) φ := by
  have hempty : Set.Ioo (0 : ℝ) t = ∅ := Set.Ioo_eq_empty (not_lt.mpr ht)
  have hval : mildCoordVal a β c f φ u t = fun n : ℤ ↦ (convOp ∞ (resolventKernel a β t) φ) n :=
    funext fun n ↦ by simp [mildCoordVal_def, hempty]
  ext n; rw [mildCoord_apply_of_memℓp (hval ▸ (convOp ∞ (resolventKernel a β t) φ).2) n, hval]

/-- At $t = 0$, `mildCoord a β c f φ u 0 = φ` for $0 < \beta \le 1$. -/
@[simp] theorem mildCoord_zero (a : ConvL1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (c : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) :
    mildCoord a β c f φ u 0 = φ := by
  rw [mildCoord_of_nonpos a β c f φ u le_rfl, resolventKernel_zero a hβ0 hβ1, map_one,
    one_apply_eq_self]

private lemma abs_integral_mildCoord_sub_le (a : ConvL1) {β c M : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {f : ℝ → ℝ → ℝ} {u : ℝ → lpSeq ∞} {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (hbdd : ∀ s ∈ Set.Ioo t₀ t, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M) (n : ℤ) :
    |∫ s in Set.Ioo t₀ t, ∑' j : ℤ,
        (integralResolventKernel a β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          f (j - c * s) (u s j)| ≤
      Real.mittagLeffler β β (‖a‖ * t ^ β) * max M 0 * ((t - t₀) ^ β / β) := by
  have hC0 : 0 ≤ Real.mittagLeffler β β (‖a‖ * t ^ β) * max M 0 :=
    mul_nonneg (Real.mittagLeffler_pos hβ0 hβ0
      (mul_nonneg (norm_nonneg a) (Real.rpow_nonneg (ht₀.trans ht) β))).le (le_max_right M 0)
  let g : ℝ → ℝ := fun s ↦ ∑' j : ℤ,
    (integralResolventKernel a β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
      f (j - c * s) (u s j)
  change |∫ s in Set.Ioo t₀ t, g s| ≤ _
  by_cases hint : IntegrableOn g (Set.Ioo t₀ t)
  · calc |∫ s in Set.Ioo t₀ t, g s|
        ≤ ∫ s in Set.Ioo t₀ t, |g s| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
      _ ≤ ∫ s in Set.Ioo t₀ t,
          (Real.mittagLeffler β β (‖a‖ * t ^ β) * max M 0) * (t - s) ^ (β - 1) := by
          refine setIntegral_mono_on hint.norm (integrableOn_sub_rpow_Ioo hβ0 t₀ t _ ht)
            measurableSet_Ioo fun s hs ↦ ?_
          exact ((abs_tsum_ofConv_mul_le (integralResolventKernel a β (t - s))
              fun j ↦ (hbdd s hs j).trans (le_max_left M 0)).trans
            (mul_le_mul_of_nonneg_right (norm_integralResolventKernel_le_of_le a hβ0 hβ1
              (sub_nonneg.mpr hs.2.le) (sub_le_self t (ht₀.trans hs.1.le)))
              (le_max_right M 0))).trans_eq (by ring)
      _ = Real.mittagLeffler β β (‖a‖ * t ^ β) * max M 0 * ((t - t₀) ^ β / β) :=
          integral_sub_rpow_Ioo hβ0 t₀ t _ ht
  · rw [integral_undef hint, abs_zero]
    exact mul_nonneg hC0 (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht) β) hβ0.le)

/-- `Memℓp` criterion for `mildCoordVal` on `t ≥ 0` under a uniform coordinate bound. -/
theorem memℓp_mildCoordVal_of_le (a : ConvL1) {β c M t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) {f : ℝ → ℝ → ℝ} {φ : lpSeq ∞} {u : ℝ → lpSeq ∞}
    (hbdd : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M) :
    Memℓp (mildCoordVal a β c f φ u t) ∞ := by
  refine memℓp_infty ⟨‖convOp ∞ (resolventKernel a β t) φ‖ +
    Real.mittagLeffler β β (‖a‖ * t ^ β) * max M 0 * (t ^ β / β), ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only; rw [Real.norm_eq_abs, mildCoordVal_def]
  refine (abs_add_le _ _).trans (add_le_add
    (lp.norm_apply_le_norm (by simp) (convOp ∞ (resolventKernel a β t) φ) n) ?_)
  simpa only [sub_zero] using abs_integral_mildCoord_sub_le a hβ0 hβ1 le_rfl ht hbdd n

/-- Coordinate evaluation of `mildCoord` for `t ≥ 0` under a uniform coordinate bound. -/
theorem mildCoord_apply (a : ConvL1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (c : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) {t M : ℝ} (ht : 0 ≤ t)
    (hbdd : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M) (n : ℤ) :
    (mildCoord a β c f φ u t) n = mildCoordVal a β c f φ u t n :=
  mildCoord_apply_of_memℓp (memℓp_mildCoordVal_of_le a hβ0 hβ1 ht hbdd) n

/-- Agreement `mildCoord = mildOp` whenever `s ↦ nemytskii f c s (u s)` is Bochner
`AEStronglyMeasurable` into $\ell^\infty(\mathbb{Z})$. -/
theorem mildCoord_eq_mildOp (a : ConvL1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (c : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) {t M : ℝ} (ht : 0 ≤ t)
    (hbdd : ∀ s ∈ Set.Ioc 0 t, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M)
    (hmeas : AEStronglyMeasurable (fun s ↦ nemytskii f c s (u s)) (volume.restrict (Set.Ioc 0 t))) :
    mildCoord a β c f φ u t = mildOp a β c f φ u t := by
  have hbdd_ioo : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M :=
    fun s hs ↦ hbdd s ⟨hs.1, hs.2.le⟩
  have hint := intervalIntegrable_convOp_integralResolventKernel a hβ0 hβ1 ht hmeas
    (K := max M 0) fun s hs ↦
      norm_nemytskii_le (le_max_right M 0) fun j ↦ (hbdd_ioo s hs j).trans (le_max_left M 0)
  ext n
  rw [mildCoord_apply a hβ0 hβ1 c f φ u ht hbdd_ioo n, mildCoordVal_def, mildOp_def,
    lp.coeFn_add, Pi.add_apply]
  congr 1
  let eval_n : lpSeq ∞ →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ n
  have hcomm : (∫ s in (0 : ℝ)..t,
      convOp ∞ (integralResolventKernel a β (t - s)) (nemytskii f c s (u s))) n =
      ∫ s in (0 : ℝ)..t,
        eval_n (convOp ∞ (integralResolventKernel a β (t - s)) (nemytskii f c s (u s))) :=
    (eval_n.intervalIntegral_comp_comm hint).symm
  rw [hcomm, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  change _ = (convOp ∞ (integralResolventKernel a β (t - s)) (nemytskii f c s (u s))) n
  rw [convOp_apply_eval]
  exact tsum_congr fun j ↦ by rw [nemytskii_apply_of_le (hbdd_ioo s hs) j]

/-- Coordinatewise shifted Duhamel mild-solution operator $\mathcal{K}_\beta$ with generator
$B - \rho I$ and shifted nonlinearity $F(x, s) = \rho s + f(x, s)$. -/
def shiftedMildCoord (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞)
    (t : ℝ) : lpSeq ∞ :=
  mildCoord (b - ρ • 1) β c (shiftedNonlin ρ f) φ u t

/-- Definitional unfolding of `shiftedMildCoord`. -/
lemma shiftedMildCoord_def (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞)
    (u : ℝ → lpSeq ∞) (t : ℝ) :
    shiftedMildCoord b ρ β c f φ u t = mildCoord (b - ρ • 1) β c (shiftedNonlin ρ f) φ u t := by
  rfl

/-- At $t = 0$, `shiftedMildCoord b ρ β c f φ u 0 = φ` for $0 < \beta \le 1$. -/
@[simp] theorem shiftedMildCoord_zero (b : ConvL1) (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) :
    shiftedMildCoord b ρ β c f φ u 0 = φ :=
  mildCoord_zero (b - ρ • 1) hβ0 hβ1 c (shiftedNonlin ρ f) φ u

/-- Coordinate evaluation of `shiftedMildCoord` for $t \ge 0$ under a uniform coordinate bound. -/
theorem shiftedMildCoord_apply (b : ConvL1) (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (c : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) {t M : ℝ} (ht : 0 ≤ t)
    (hbdd : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |shiftedNonlin ρ f (j - c * s) (u s j)| ≤ M) (n : ℤ) :
    (shiftedMildCoord b ρ β c f φ u t) n =
      (convOp ∞ (resolventKernel (b - ρ • 1) β t) φ) n +
        ∫ s in Set.Ioo 0 t, ∑' j : ℤ,
          (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
            shiftedNonlin ρ f (j - c * s) (u s j) :=
  mildCoord_apply (b - ρ • 1) hβ0 hβ1 c (shiftedNonlin ρ f) φ u ht hbdd n

/-- Agreement `shiftedMildCoord = shiftedMildOp` whenever the shifted Nemytskii composition is
Bochner `AEStronglyMeasurable` into $\ell^\infty(\mathbb{Z})$. -/
theorem shiftedMildCoord_eq_shiftedMildOp (b : ConvL1) (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) {t M : ℝ} (ht : 0 ≤ t)
    (hbdd : ∀ s ∈ Set.Ioc 0 t, ∀ j : ℤ, |shiftedNonlin ρ f (j - c * s) (u s j)| ≤ M)
    (hmeas : AEStronglyMeasurable (fun s ↦ nemytskii (shiftedNonlin ρ f) c s (u s))
      (volume.restrict (Set.Ioc 0 t))) :
    shiftedMildCoord b ρ β c f φ u t = shiftedMildOp b ρ β c f φ u t := by
  rw [shiftedMildCoord_def, shiftedMildOp_def]
  exact mildCoord_eq_mildOp (b - ρ • 1) hβ0 hβ1 c (shiftedNonlin ρ f) φ u ht hbdd hmeas

/-! ### 3. $\ell^\infty(\mathbb{Z})$-Norm Continuity Under Coordinatewise Measurability -/

private lemma integrableOn_mildCoord_integrand (a : ConvL1) {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hM : 0 ≤ M) {g : ℝ → ℤ → ℝ} {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (hbdd : ∀ s ∈ Set.Ioo t₀ t, ∀ j : ℤ, |g s j| ≤ M)
    (hmeas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ g s j) (volume.restrict (Set.Ioo t₀ t)))
    (n : ℤ) :
    IntegrableOn (fun s : ℝ ↦ ∑' j : ℤ,
      (integralResolventKernel a β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * g s j)
      (Set.Ioo t₀ t) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · have hmeas_sum : AEStronglyMeasurable (fun s : ℝ ↦ ∑' j : ℤ,
        (integralResolventKernel a β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * g s j)
        (volume.restrict (Set.Ioo t₀ t)) := by
      refine aestronglyMeasurable_tsum_int (fun j ↦ ?_) ?_
      · have hker : ContinuousOn (fun s : ℝ ↦
            coordCLM (n - j) (integralResolventKernel a β (t - s))) (Set.Ioo t₀ t) :=
          (coordCLM (n - j)).continuous.comp_continuousOn
            ((continuousOn_integralResolventKernel a hβ0 hβ1).comp
              (continuousOn_const.sub continuousOn_id) fun _ hs ↦ sub_pos.mpr hs.2)
        exact (hker.aestronglyMeasurable measurableSet_Ioo).mul (hmeas j)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (summable_norm_ofConv_mul (n := n) (integralResolventKernel a β (t - s))
          (hbdd s hs)).of_norm
    refine (integrableOn_sub_rpow_Ioo hβ0 t₀ t (Real.mittagLeffler β β (‖a‖ * t ^ β) * M)
      hlt.le).mono' hmeas_sum ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]
    exact ((abs_tsum_ofConv_mul_le (integralResolventKernel a β (t - s)) (hbdd s hs)).trans
      (mul_le_mul_of_nonneg_right (norm_integralResolventKernel_le_of_le a hβ0 hβ1
        (sub_nonneg.mpr hs.2.le) (sub_le_self t (ht₀.trans hs.1.le))) hM)).trans_eq (by ring)

private lemma norm_integralResolventKernel_add_sub_le (a : ConvL1) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {u h R : ℝ} (hu : 0 < u) (hh : 0 ≤ h) (huhR : u + h ≤ R) :
    ‖integralResolventKernel a β (u + h) - integralResolventKernel a β u‖ ≤
      2 * Real.mittagLeffler β β (‖a‖ * R ^ β) * u ^ (β - 1) := by
  let C : ℝ := Real.mittagLeffler β β (‖a‖ * R ^ β)
  have hn1 : ‖integralResolventKernel a β (u + h)‖ ≤ C * u ^ (β - 1) :=
    (norm_integralResolventKernel_le_of_le a hβ0 hβ1 (by linarith) huhR).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hu (le_add_of_nonneg_right hh) (by linarith))
        (Real.mittagLeffler_pos hβ0 hβ0
          (mul_nonneg (norm_nonneg a) (Real.rpow_nonneg (by linarith) β))).le)
  have hn2 : ‖integralResolventKernel a β u‖ ≤ C * u ^ (β - 1) :=
    norm_integralResolventKernel_le_of_le a hβ0 hβ1 hu.le (by linarith)
  exact (norm_sub_le _ _).trans ((add_le_add hn1 hn2).trans_eq (by ring))

private lemma integrableOn_norm_diff_integralResolventKernel (a : ConvL1) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {m h R : ℝ} (hm : 0 ≤ m) (hh : 0 ≤ h) (hmhR : m + h ≤ R) :
    IntegrableOn (fun u : ℝ ↦ ‖integralResolventKernel a β (u + h) - integralResolventKernel a β u‖)
      (Set.Ioo 0 m) := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp
  · have hcont1 : ContinuousOn (fun u : ℝ ↦ integralResolventKernel a β (u + h)) (Set.Ioo 0 m) :=
      (continuousOn_integralResolventKernel a hβ0 hβ1).comp
        (continuousOn_id.add continuousOn_const) fun _ hu ↦ add_pos_of_pos_of_nonneg hu.1 hh
    have hcont2 : ContinuousOn (integralResolventKernel a β) (Set.Ioo 0 m) :=
      (continuousOn_integralResolventKernel a hβ0 hβ1).mono fun _ hu ↦ hu.1
    have hdom : IntegrableOn (fun u : ℝ ↦ 2 * Real.mittagLeffler β β (‖a‖ * R ^ β) * u ^ (β - 1))
        (Set.Ioo 0 m) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hm_pos.le]
      exact (intervalIntegral.intervalIntegrable_rpow' (r := β - 1) (by linarith)
        (a := (0 : ℝ)) (b := m)).const_mul _
    refine hdom.mono' ((hcont1.sub hcont2).norm.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_norm]
    exact norm_integralResolventKernel_add_sub_le a hβ0 hβ1 hu.1 hh (by linarith [hu.2, hmhR])

private lemma tendsto_integral_norm_integralResolventKernel_sub (a : ConvL1) {β t₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht₀ : 0 < t₀) :
    Tendsto (fun h : ℝ ↦ ∫ u in Set.Ioo 0 t₀,
        ‖integralResolventKernel a β (u + h) - integralResolventKernel a β u‖)
      (𝓝[≥] 0) (𝓝 0) := by
  let R : ℝ := 2 * t₀ + 1
  let bound : ℝ → ℝ := fun u ↦ (2 * Real.mittagLeffler β β (‖a‖ * R ^ β)) * u ^ (β - 1)
  have hbound_int : IntegrableOn bound (Set.Ioo 0 t₀) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀.le]
    exact (intervalIntegral.intervalIntegrable_rpow' (r := β - 1) (by linarith)
      (a := (0 : ℝ)) (b := t₀)).const_mul _
  have hnhds : Set.Ico (0 : ℝ) (t₀ + 1) ∈ 𝓝[≥] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + 1), isOpen_Iio,
      show (0 : ℝ) ∈ Set.Iio (t₀ + 1) from by simp only [Set.mem_Iio]; linarith,
      fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hmeas : ∀ᶠ h in 𝓝[≥] 0, AEStronglyMeasurable
      (fun u : ℝ ↦ ‖integralResolventKernel a β (u + h) - integralResolventKernel a β u‖)
      (volume.restrict (Set.Ioo 0 t₀)) := by
    filter_upwards [hnhds] with h hh
    exact (integrableOn_norm_diff_integralResolventKernel a hβ0 hβ1 (R := R) ht₀.le hh.1
      (by dsimp only [R]; linarith [hh.2])).aestronglyMeasurable
  have hbound : ∀ᶠ h in 𝓝[≥] 0, ∀ᵐ u ∂volume.restrict (Set.Ioo 0 t₀),
      ‖‖integralResolventKernel a β (u + h) - integralResolventKernel a β u‖‖ ≤ bound u := by
    filter_upwards [hnhds] with h hh
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_norm]
    exact norm_integralResolventKernel_add_sub_le a hβ0 hβ1 hu.1 hh.1
      (by dsimp only [R]; linarith [hu.2, hh.2])
  have hlim : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 t₀), Tendsto (fun h : ℝ ↦
      ‖integralResolventKernel a β (u + h) - integralResolventKernel a β u‖)
      (𝓝[≥] 0) (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hca : ContinuousAt (integralResolventKernel a β) u :=
      (continuousOn_integralResolventKernel a hβ0 hβ1).continuousAt (isOpen_Ioi.mem_nhds hu.1)
    have hadd : Tendsto (fun h : ℝ ↦ u + h) (𝓝[≥] 0) (𝓝 u) := by
      simpa only [add_zero] using
        (tendsto_const_nhds.add ((tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds) :
          Tendsto (fun h : ℝ ↦ u + h) (𝓝[≥] 0) (𝓝 (u + 0)))
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      ((hca.tendsto.comp hadd).sub (tendsto_const_nhds (x := integralResolventKernel a β u))).norm
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    bound hmeas hbound hbound_int hlim

private lemma abs_integral_diff_mildCoord_le (a : ConvL1) {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hM : 0 ≤ M) {g : ℝ → ℤ → ℝ} (hbdd : ∀ s ≥ 0, ∀ j : ℤ, |g s j| ≤ M)
    (hmeas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ g s j) (volume.restrict (Set.Ici 0)))
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Set.Icc 0 (t₀ + 1)) (n : ℤ) :
    |(∫ s in Set.Ioo 0 t, ∑' j : ℤ,
        (integralResolventKernel a β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * g s j) -
      (∫ s in Set.Ioo 0 t₀, ∑' j : ℤ,
        (integralResolventKernel a β (t₀ - s)).ofConv (Multiplicative.ofAdd (n - j)) * g s j)| ≤
      M * Real.mittagLeffler β β (‖a‖ * (2 * t₀ + 1) ^ β) * (|t - t₀| ^ β / β) +
        M * ∫ u in Set.Ioo 0 t₀,
          ‖integralResolventKernel a β (u + |t - t₀|) - integralResolventKernel a β u‖ := by
  let R : ℝ := 2 * t₀ + 1; let C : ℝ := Real.mittagLeffler β β (‖a‖ * R ^ β)
  let K : ℝ → ℝ → ℝ := fun τ s ↦ ∑' j : ℤ,
    (integralResolventKernel a β (τ - s)).ofConv (Multiplicative.ofAdd (n - j)) * g s j
  have hK_full : ∀ τ : ℝ, 0 ≤ τ → IntegrableOn (K τ) (Set.Ioo 0 τ) := fun τ hτ ↦
    integrableOn_mildCoord_integrand a hβ0 hβ1 hM le_rfl hτ (fun s hs ↦ hbdd s hs.1.le)
      (fun j ↦ (hmeas j).mono_set fun s hs ↦ hs.1.le) n
  have hK_tail : ∀ τ ∈ Set.Icc (0 : ℝ) (t₀ + 1), ∀ a₀ : ℝ,
      0 ≤ a₀ → a₀ ≤ τ → |∫ s in Set.Ioo a₀ τ, K τ s| ≤ M * C * ((τ - a₀) ^ β / β) := by
    intro τ hτ a₀ ha₀ haτ
    refine (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (K τ) :
      |∫ s in Set.Ioo a₀ τ, K τ s| ≤ ∫ s in Set.Ioo a₀ τ, |K τ s|).trans
      ((setIntegral_mono_on ((hK_full τ hτ.1).mono_set (Set.Ioo_subset_Ioo_left ha₀)).norm
        (integrableOn_sub_rpow_Ioo hβ0 a₀ τ (M * C) haτ) measurableSet_Ioo fun s hs ↦ ?_).trans_eq
        (integral_sub_rpow_Ioo hβ0 a₀ τ (M * C) haτ))
    exact ((abs_tsum_ofConv_mul_le (integralResolventKernel a β (τ - s))
        fun j ↦ hbdd s (ha₀.trans hs.1.le) j).trans
      (mul_le_mul_of_nonneg_right (norm_integralResolventKernel_le_of_le (R := R) a hβ0 hβ1
        (sub_nonneg.mpr hs.2.le) (by dsimp only [R]; linarith [hτ.2, hs.1, ha₀])) hM)).trans_eq
      (by dsimp only [C]; ring)
  have hsplit : ∀ {τ m : ℝ}, 0 ≤ m → m ≤ τ →
      (∫ s in Set.Ioo 0 τ, K τ s) = (∫ s in Set.Ioo 0 m, K τ s) + ∫ s in Set.Ioo m τ, K τ s := by
    intro τ m hm hmt; have hint := hK_full τ (hm.trans hmt)
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hm.trans hmt),
      ← intervalIntegral.integral_of_le hm, ← intervalIntegral.integral_of_le hmt,
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hm).mpr
          (hint.mono_set (Set.Ioo_subset_Ioo_right hmt)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmt).mpr
          (hint.mono_set (Set.Ioo_subset_Ioo_left hm)))]
  have hdiff_bound : ∀ {τ₁ τ₂ : ℝ}, 0 ≤ τ₂ → τ₂ ≤ τ₁ → τ₂ ≤ t₀ → τ₁ - τ₂ = |t - t₀| →
      |(∫ s in Set.Ioo 0 τ₂, K τ₁ s) - ∫ s in Set.Ioo 0 τ₂, K τ₂ s| ≤
        M * ∫ u in Set.Ioo 0 t₀,
          ‖integralResolventKernel a β (u + |t - t₀|) - integralResolventKernel a β u‖ := by
    intro τ₁ τ₂ hτ₂ hτ₁₂ hτ₂0 hd2
    have habs_le : |t - t₀| ≤ t₀ + 1 :=
      abs_le.mpr ⟨by linarith [ht.1, ht₀], by linarith [ht.2, ht₀]⟩
    have hdom_u := integrableOn_norm_diff_integralResolventKernel a hβ0 hβ1 (R := R) ht₀.le
      (abs_nonneg _) (by dsimp only [R]; linarith)
    have hcomp_ii : IntervalIntegrable (fun s : ℝ ↦ M *
        ‖integralResolventKernel a β (τ₂ - s + |t - t₀|) - integralResolventKernel a β (τ₂ - s)‖)
        volume 0 τ₂ := by
      have h1 := (((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ₂).mpr
        ((hdom_u.mono_set (Set.Ioo_subset_Ioo_right hτ₂0)).const_mul M)).comp_sub_left τ₂).symm
      simpa only [sub_zero, sub_self] using h1
    have hdom_s : IntegrableOn (fun s : ℝ ↦
        M * ‖integralResolventKernel a β (τ₁ - s) - integralResolventKernel a β (τ₂ - s)‖)
        (Set.Ioo 0 τ₂) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ₂).mp hcomp_ii).congr_fun
        (fun s _ ↦ by dsimp only; rw [show τ₂ - s + |t - t₀| = τ₁ - s by linarith])
        measurableSet_Ioo
    have hi1 := (hK_full τ₁ (hτ₂.trans hτ₁₂)).mono_set (Set.Ioo_subset_Ioo_right hτ₁₂)
    have hi2 := hK_full τ₂ hτ₂
    have heq_int : (∫ s in Set.Ioo 0 τ₂,
        M * ‖integralResolventKernel a β (τ₁ - s) - integralResolventKernel a β (τ₂ - s)‖) =
        M * ∫ u in Set.Ioo 0 τ₂,
          ‖integralResolventKernel a β (u + |t - t₀|) - integralResolventKernel a β u‖ := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦
        M * ‖integralResolventKernel a β (u + |t - t₀|) - integralResolventKernel a β u‖) τ₂
        (a := (0 : ℝ)) (b := τ₂)
      simp only [sub_zero, sub_self] at hcomp
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ₂,
        intervalIntegral.integral_congr fun s _ ↦ by
          rw [show τ₁ - s = τ₂ - s + |t - t₀| by linarith],
        hcomp, intervalIntegral.integral_of_le hτ₂, integral_Ioc_eq_integral_Ioo,
        integral_const_mul]
    calc |(∫ s in Set.Ioo 0 τ₂, K τ₁ s) - ∫ s in Set.Ioo 0 τ₂, K τ₂ s|
        = |∫ s in Set.Ioo 0 τ₂, (K τ₁ s - K τ₂ s)| := by rw [integral_sub hi1 hi2]
      _ ≤ ∫ s in Set.Ioo 0 τ₂, |K τ₁ s - K τ₂ s| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s ↦ K τ₁ s - K τ₂ s)
      _ ≤ ∫ s in Set.Ioo 0 τ₂,
            M * ‖integralResolventKernel a β (τ₁ - s) - integralResolventKernel a β (τ₂ - s)‖ := by
          refine setIntegral_mono_on (hi1.sub hi2).norm hdom_s measurableSet_Ioo fun s hs ↦ ?_
          have hsub : K τ₁ s - K τ₂ s = ∑' j : ℤ,
              (integralResolventKernel a β (τ₁ - s) -
                integralResolventKernel a β (τ₂ - s)).ofConv (Multiplicative.ofAdd (n - j)) *
                g s j := by
            dsimp only [K]
            rw [← ((summable_norm_ofConv_mul (n := n) (integralResolventKernel a β (τ₁ - s))
                fun j ↦ hbdd s hs.1.le j).of_norm).tsum_sub
              ((summable_norm_ofConv_mul (n := n) (integralResolventKernel a β (τ₂ - s))
                fun j ↦ hbdd s hs.1.le j).of_norm)]
            exact tsum_congr fun j ↦ by
              rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_sub_apply, sub_mul]
          rw [hsub]
          exact (abs_tsum_ofConv_mul_le (integralResolventKernel a β (τ₁ - s) -
            integralResolventKernel a β (τ₂ - s)) (fun j ↦ hbdd s hs.1.le j)).trans_eq
            (mul_comm _ M)
      _ = M * ∫ u in Set.Ioo 0 τ₂,
            ‖integralResolventKernel a β (u + |t - t₀|) - integralResolventKernel a β u‖ :=
          heq_int
      _ ≤ M * ∫ u in Set.Ioo 0 t₀,
            ‖integralResolventKernel a β (u + |t - t₀|) - integralResolventKernel a β u‖ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hdom_u
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (ae_of_all _ fun _ h ↦ Set.Ioo_subset_Ioo_right hτ₂0 h)) hM
  rcases le_total t₀ t with htt | htt
  · rw [hsplit ht₀.le htt, show (∫ s in Set.Ioo 0 t₀, K t s) + (∫ s in Set.Ioo t₀ t, K t s) -
        ∫ s in Set.Ioo 0 t₀, K t₀ s = (∫ s in Set.Ioo t₀ t, K t s) +
          ((∫ s in Set.Ioo 0 t₀, K t s) - ∫ s in Set.Ioo 0 t₀, K t₀ s) by ring]
    exact (abs_add_le _ _).trans (add_le_add
      (by simpa only [abs_of_nonneg (sub_nonneg.mpr htt)] using hK_tail t ht t₀ ht₀.le htt)
      (hdiff_bound ht₀.le htt le_rfl (abs_of_nonneg (sub_nonneg.mpr htt)).symm))
  · rw [abs_sub_comm, hsplit ht.1 htt, show (∫ s in Set.Ioo 0 t, K t₀ s) +
        (∫ s in Set.Ioo t t₀, K t₀ s) - ∫ s in Set.Ioo 0 t, K t s =
        (∫ s in Set.Ioo t t₀, K t₀ s) +
          ((∫ s in Set.Ioo 0 t, K t₀ s) - ∫ s in Set.Ioo 0 t, K t s) by ring]
    exact (abs_add_le _ _).trans (add_le_add
      (by simpa only [abs_of_nonpos (sub_nonpos.mpr htt), neg_sub] using
            hK_tail t₀ ⟨ht₀.le, by linarith⟩ t ht.1 htt)
      (hdiff_bound ht.1 htt htt (abs_of_nonpos (sub_nonpos.mpr htt) ▸ by ring)))

/-- $\ell^\infty(\mathbb{Z})$-norm continuity of `mildCoord a β c f φ u` on $[0, \infty)$ assuming
only coordinatewise measurability and a uniform bound on $f(j - c s, u(s, j))$ (without assuming
continuity of $u$). -/
theorem continuousOn_mildCoord (a : ConvL1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (c : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) {M : ℝ}
    (hbdd : ∀ s ≥ 0, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M)
    (hmeas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ f (j - c * s) (u s j))
      (volume.restrict (Set.Ici 0))) :
    ContinuousOn (mildCoord a β c f φ u) (Set.Ici 0) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd 0 le_rfl 0)
  let I : ℝ → ℤ → ℝ := fun t n ↦ ∫ s in Set.Ioo 0 t, ∑' j : ℤ,
    (integralResolventKernel a β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
      f (j - c * s) (u s j)
  have hlin_cont : ContinuousOn (fun t : ℝ ↦ convOp ∞ (resolventKernel a β t) φ) (Set.Ici 0) :=
    ((continuous_convOp ∞).comp_continuousOn (continuousOn_resolventKernel a hβ0 hβ1)).clm_apply
      continuousOn_const
  intro t₀ (ht₀ : 0 ≤ t₀)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlin0 : Tendsto (fun t : ℝ ↦
      ‖convOp ∞ (resolventKernel a β t) φ - convOp ∞ (resolventKernel a β t₀) φ‖)
      (𝓝[Set.Ici 0] t₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hlin_cont t₀ ht₀)
  rcases ht₀.eq_or_lt with rfl | hpos
  · let B : ℝ → ℝ := fun t ↦ Real.mittagLeffler β β (‖a‖ * t ^ β) * M * (t ^ β / β)
    have hB_lim : Tendsto B (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have hpow : ContinuousWithinAt (fun t : ℝ ↦ t ^ β) (Set.Ici 0) 0 :=
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ0.le).continuousWithinAt
          (mem_Ici.mpr le_rfl)
      have hpow0 : Tendsto (fun t : ℝ ↦ t ^ β) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
        simpa only [ContinuousWithinAt, Real.zero_rpow hβ0.ne'] using hpow
      have hml : Tendsto (fun t : ℝ ↦ Real.mittagLeffler β β (‖a‖ * t ^ β))
          (𝓝[Set.Ici 0] 0) (𝓝 (Real.mittagLeffler β β 0)) := by
        have hc : ContinuousWithinAt (fun t : ℝ ↦ Real.mittagLeffler β β (‖a‖ * t ^ β))
            (Set.Ici 0) 0 :=
          ((Real.contDiff_mittagLeffler hβ0 β).continuous.comp_continuousOn
            (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ0.le)))
            |>.continuousWithinAt (mem_Ici.mpr le_rfl)
        simpa only [ContinuousWithinAt, Real.zero_rpow hβ0.ne', mul_zero] using hc
      simpa only [B, mul_zero, zero_div] using (hml.mul_const M).mul (hpow0.div_const β)
    refine squeeze_zero_norm' (a := fun t ↦ ‖convOp ∞ (resolventKernel a β t) φ -
        convOp ∞ (resolventKernel a β 0) φ‖ + B t) ?_ (by simpa using hlin0.add hB_lim)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rw [norm_norm]
    refine lp.norm_le_of_forall_le (add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg
      (Real.mittagLeffler_pos hβ0 hβ0 (mul_nonneg (norm_nonneg a)
        (Real.rpow_nonneg ht β))).le hM) (div_nonneg (Real.rpow_nonneg ht β) hβ0.le)))
      fun n ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, mildCoord_apply a hβ0 hβ1 c f φ u ht
        (fun s hs ↦ hbdd s hs.1.le) n,
      mildCoord_zero a hβ0 hβ1, mildCoordVal_def, Real.norm_eq_abs]
    have hlin_n : |(convOp ∞ (resolventKernel a β t) φ) n - φ n| ≤
        ‖convOp ∞ (resolventKernel a β t) φ - convOp ∞ (resolventKernel a β 0) φ‖ := by
      simpa only [resolventKernel_zero a hβ0 hβ1, map_one, one_apply_eq_self,
        lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by simp)
          (convOp ∞ (resolventKernel a β t) φ - convOp ∞ (resolventKernel a β 0) φ) n
    have hint_n : |I t n| ≤ B t := by
      simpa only [sub_zero, max_eq_left hM] using
        abs_integral_mildCoord_sub_le a hβ0 hβ1 le_rfl ht (fun s hs ↦ hbdd s hs.1.le) n
    calc |(convOp ∞ (resolventKernel a β t) φ) n + I t n - φ n|
        ≤ |(convOp ∞ (resolventKernel a β t) φ) n - φ n| + |I t n| := by
          simpa only [add_sub_right_comm] using
            abs_add_le ((convOp ∞ (resolventKernel a β t) φ) n - φ n) (I t n)
      _ ≤ ‖convOp ∞ (resolventKernel a β t) φ - convOp ∞ (resolventKernel a β 0) φ‖ + B t :=
          add_le_add hlin_n hint_n
  · let R : ℝ := 2 * t₀ + 1; let C : ℝ := Real.mittagLeffler β β (‖a‖ * R ^ β)
    let J : ℝ → ℝ := fun h ↦ ∫ u in Set.Ioo 0 t₀,
      ‖integralResolventKernel a β (u + h) - integralResolventKernel a β u‖
    let B : ℝ → ℝ := fun t ↦ M * C * (|t - t₀| ^ β / β) + M * J |t - t₀|
    have hC : 0 ≤ C := (Real.mittagLeffler_pos hβ0 hβ0
      (mul_nonneg (norm_nonneg a) (Real.rpow_nonneg (by linarith) β))).le
    have hJ_lim : Tendsto (fun t : ℝ ↦ J |t - t₀|) (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
      refine (tendsto_integral_norm_integralResolventKernel_sub a hβ0 hβ1 hpos).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun _ ↦ abs_nonneg _))
      have hsub : Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝[Set.Ici 0] t₀) (𝓝 |t₀ - t₀|) :=
        ((continuous_id.sub continuous_const).abs.tendsto t₀).mono_left nhdsWithin_le_nhds
      simpa only [sub_self, abs_zero] using hsub
    have hB_lim : Tendsto B (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ |t - t₀| ^ β) (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ |t - t₀| ^ β) :=
          (continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hβ0.le
        simpa only [sub_self, abs_zero, Real.zero_rpow hβ0.ne'] using
          (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
      simpa only [B, mul_zero, zero_div, add_zero] using
        ((tendsto_const_nhds.mul (hpow.div_const β))).add (tendsto_const_nhds.mul hJ_lim)
    have hIcc : Set.Icc (0 : ℝ) (t₀ + 1) ∈ 𝓝[Set.Ici 0] t₀ :=
      mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + 1), isOpen_Iio, by simp, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
    refine squeeze_zero_norm' (a := fun t ↦ ‖convOp ∞ (resolventKernel a β t) φ -
        convOp ∞ (resolventKernel a β t₀) φ‖ + B t) ?_ (by simpa using hlin0.add hB_lim)
    filter_upwards [hIcc] with t ht
    rw [norm_norm]
    refine lp.norm_le_of_forall_le (add_nonneg (norm_nonneg _)
      (add_nonneg (mul_nonneg (mul_nonneg hM hC)
        (div_nonneg (Real.rpow_nonneg (abs_nonneg _) β) hβ0.le))
        (mul_nonneg hM (integral_nonneg fun _ ↦ norm_nonneg _)))) fun n ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply,
      mildCoord_apply a hβ0 hβ1 c f φ u ht.1 (fun s hs ↦ hbdd s hs.1.le) n,
      mildCoord_apply a hβ0 hβ1 c f φ u hpos.le (fun s hs ↦ hbdd s hs.1.le) n,
      mildCoordVal_def, mildCoordVal_def, Real.norm_eq_abs]
    have hlin_n : |(convOp ∞ (resolventKernel a β t) φ) n -
        (convOp ∞ (resolventKernel a β t₀) φ) n| ≤
        ‖convOp ∞ (resolventKernel a β t) φ - convOp ∞ (resolventKernel a β t₀) φ‖ := by
      simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by simp)
          (convOp ∞ (resolventKernel a β t) φ - convOp ∞ (resolventKernel a β t₀) φ) n
    calc |(convOp ∞ (resolventKernel a β t) φ) n + I t n -
            ((convOp ∞ (resolventKernel a β t₀) φ) n + I t₀ n)|
        = |((convOp ∞ (resolventKernel a β t) φ) n -
              (convOp ∞ (resolventKernel a β t₀) φ) n) + (I t n - I t₀ n)| := by ring_nf
      _ ≤ |(convOp ∞ (resolventKernel a β t) φ) n -
              (convOp ∞ (resolventKernel a β t₀) φ) n| + |I t n - I t₀ n| := abs_add_le _ _
      _ ≤ ‖convOp ∞ (resolventKernel a β t) φ - convOp ∞ (resolventKernel a β t₀) φ‖ + B t :=
          add_le_add hlin_n (abs_integral_diff_mildCoord_le a hβ0 hβ1 hM hbdd hmeas hpos ht n)

/-- $\ell^\infty(\mathbb{Z})$-norm continuity of `shiftedMildCoord b ρ β c f φ u` on $[0, \infty)$
assuming only coordinatewise measurability and a uniform bound on
$F(j - c s, u(s, j)) = \rho u(s, j) + f(j - c s, u(s, j))$. -/
theorem continuousOn_shiftedMildCoord (b : ConvL1) (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) {M : ℝ}
    (hbdd : ∀ s ≥ 0, ∀ j : ℤ, |shiftedNonlin ρ f (j - c * s) (u s j)| ≤ M)
    (hmeas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ shiftedNonlin ρ f (j - c * s) (u s j))
      (volume.restrict (Set.Ici 0))) :
    ContinuousOn (shiftedMildCoord b ρ β c f φ u) (Set.Ici 0) :=
  continuousOn_mildCoord (b - ρ • 1) hβ0 hβ1 c (shiftedNonlin ρ f) φ u hbdd hmeas

/-- $\ell^\infty(\mathbb{Z})$-norm continuity of `shiftedMildCoord b ρ β c f φ u` on $[0, \infty)$
for $u$ taking values in $\mathcal{L}_\gamma$ with coordinatewise measurable coordinates and
bounded $f$ on $\mathbb{R} \times [0, \gamma]$. -/
theorem continuousOn_shiftedMildCoord_of_mem_LSet (b : ConvL1) (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (c : ℝ) {γ M : ℝ} (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞)
    (hu_mem : ∀ s ≥ 0, u s ∈ LSet γ) (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u s j) (volume.restrict (Set.Ici 0)))
    (hf_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ f (j - c * s) (u s j))
      (volume.restrict (Set.Ici 0))) :
    ContinuousOn (shiftedMildCoord b ρ β c f φ u) (Set.Ici 0) :=
  continuousOn_shiftedMildCoord b ρ hβ0 hβ1 c f φ u (M := |ρ| * γ + M)
    (fun s hs j ↦ by
      have hy := (mem_LSet_iff γ (u s)).mp (hu_mem s hs) j
      rw [shiftedNonlin_def]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hf_bdd _ _ hy))
      rw [abs_mul, abs_of_nonneg hy.1]; exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg ρ))
    fun j ↦ (((hu_meas j).const_mul ρ).add (hf_meas j)).congr
      (Eventually.of_forall fun _ ↦ by simp [shiftedNonlin_def])

/-! ### 4. Coordinatewise Variation-of-Constants Equivalence -/

private lemma integral_Ioo_indicator_Ioo_left {t s : ℝ} (hs : s ∈ Set.Ioo 0 t) (g : ℝ → ℝ) :
    (∫ σ in Set.Ioo 0 t, (Set.Ioo 0 s).indicator g σ) = ∫ σ in Set.Ioo 0 s, g σ := by
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le)]

private lemma integral_Ioo_indicator_Ioo_right {t σ : ℝ} (hσ : σ ∈ Set.Ioo 0 t) (g : ℝ → ℝ) :
    (∫ s in Set.Ioo 0 t, (Set.Ioo σ t).indicator g s) = ∫ s in Set.Ioo σ t, g s := by
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hσ.1.le)]

private lemma sum_ofConv_abs_le {n : ℤ} (k : ConvL1) (F : Finset ℤ) :
    (∑ j ∈ F, |k.ofConv (Multiplicative.ofAdd (n - j))|) ≤ ‖k‖ := by
  have h1 : (∑ j ∈ F, ‖k.ofConv (Multiplicative.ofAdd (n - j))‖) ≤
      ∑' j : ℤ, ‖k.ofConv (Multiplicative.ofAdd (n - j))‖ := by
    have h2 := ((Equiv.subLeft n).summable_iff.2 (summable_norm_ofConv_int k)).sum_le_tsum
      F fun _ _ ↦ norm_nonneg _
    dsimp only [Function.comp_apply] at h2; exact h2
  have hts : (∑' j : ℤ, ‖k.ofConv (Multiplicative.ofAdd (n - j))‖) = ‖k‖ :=
    ((Equiv.subLeft n).tsum_eq fun m : ℤ ↦ ‖k.ofConv (Multiplicative.ofAdd m)‖).trans
      (tsum_norm_ofConv_int k)
  simpa only [Real.norm_eq_abs] using h1.trans_eq hts

private lemma sum_prod_ofConv_mul_le {n : ℤ} (k₁ k₂ : ConvL1) {v : ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j : ℤ, |v j| ≤ M) (F₁ F₂ : Finset ℤ) :
    (∑ k ∈ F₁, ∑ j ∈ F₂,
      |k₁.ofConv (Multiplicative.ofAdd (n - k)) *
        (k₂.ofConv (Multiplicative.ofAdd (k - j)) * v j)|) ≤ ‖k₁‖ * (‖k₂‖ * M) := by
  have hin : ∀ k : ℤ, (∑ j ∈ F₂, |k₂.ofConv (Multiplicative.ofAdd (k - j)) * v j|) ≤ ‖k₂‖ * M :=
    fun k ↦ by
      calc (∑ j ∈ F₂, |k₂.ofConv (Multiplicative.ofAdd (k - j)) * v j|)
          ≤ (∑ j ∈ F₂, |k₂.ofConv (Multiplicative.ofAdd (k - j))|) * M := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
        _ ≤ ‖k₂‖ * M := mul_le_mul_of_nonneg_right (sum_ofConv_abs_le k₂ F₂) hM
  calc (∑ k ∈ F₁, ∑ j ∈ F₂,
        |k₁.ofConv (Multiplicative.ofAdd (n - k)) *
          (k₂.ofConv (Multiplicative.ofAdd (k - j)) * v j)|)
      ≤ (∑ k ∈ F₁, |k₁.ofConv (Multiplicative.ofAdd (n - k))|) * (‖k₂‖ * M) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
        calc (∑ j ∈ F₂, |k₁.ofConv (Multiplicative.ofAdd (n - k)) *
              (k₂.ofConv (Multiplicative.ofAdd (k - j)) * v j)|)
            = |k₁.ofConv (Multiplicative.ofAdd (n - k))| *
                ∑ j ∈ F₂, |k₂.ofConv (Multiplicative.ofAdd (k - j)) * v j| := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
          _ ≤ |k₁.ofConv (Multiplicative.ofAdd (n - k))| * (‖k₂‖ * M) :=
              mul_le_mul_of_nonneg_left (hin k) (abs_nonneg _)
    _ ≤ ‖k₁‖ * (‖k₂‖ * M) :=
        mul_le_mul_of_nonneg_right (sum_ofConv_abs_le k₁ F₁) (mul_nonneg (norm_nonneg _) hM)

private lemma integrableOn_finset_sum_norm {ι : Type*} {f : ι → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ i, IntegrableOn (f i) s) (F : Finset ι) :
    IntegrableOn (fun x ↦ ∑ i ∈ F, ‖f i x‖) s ∧
      (∑ i ∈ F, ∫ x in s, ‖f i x‖) = ∫ x in s, ∑ i ∈ F, ‖f i x‖ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(hf a).norm.add ih.1, by rw [ih.2, integral_add (hf a).norm ih.1]⟩

private lemma integrable_finset_sum_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) (F : Finset ι) :
    Integrable (fun x ↦ ∑ i ∈ F, ‖f i x‖) μ ∧
      (∑ i ∈ F, ∫ x, ‖f i x‖ ∂μ) = ∫ x, ∑ i ∈ F, ‖f i x‖ ∂μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(hf a).norm.add ih.1, by rw [ih.2, integral_add (hf a).norm ih.1]⟩

private lemma tsum_integral_swap_int {Term : ℤ → ℤ → ℝ → ℝ} {S : Set ℝ}
    (hTerm_int : ∀ k j : ℤ, IntegrableOn (Term k j) S)
    (hSum : Summable fun p : ℤ × ℤ ↦ ∫ s in S, ‖Term p.1 p.2 s‖) :
    (∑' k : ℤ, ∫ s in S, ∑' j : ℤ, Term k j s) = ∑' j : ℤ, ∫ s in S, ∑' k : ℤ, Term k j s := by
  let F_ij : ℤ → ℤ → ℝ := fun k j ↦ ∫ s in S, Term k j s
  have hSum_uncurry : Summable (Function.uncurry F_ij) :=
    hSum.of_norm_bounded fun p ↦ by
      dsimp only [F_ij, Function.uncurry]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (Term p.1 p.2)
  have hSum_flip : Summable (Function.uncurry (flip F_ij)) :=
    hSum_uncurry.comp_injective (Equiv.prodComm ℤ ℤ).injective
  calc (∑' k : ℤ, ∫ s in S, ∑' j : ℤ, Term k j s)
      = ∑' k : ℤ, ∑' j : ℤ, F_ij k j :=
        tsum_congr fun k ↦ (integral_tsum_of_summable_integral_norm (hTerm_int k)
          (hSum.comp_injective (Prod.mk_right_injective k))).symm
    _ = ∑' p : ℤ × ℤ, Function.uncurry F_ij p :=
        (hSum_uncurry.tsum_prod' fun k ↦
          hSum_uncurry.comp_injective (Prod.mk_right_injective k)).symm
    _ = ∑' p : ℤ × ℤ, Function.uncurry (flip F_ij) p :=
        ((Equiv.prodComm ℤ ℤ).tsum_eq (Function.uncurry F_ij)).symm
    _ = ∑' j : ℤ, ∑' k : ℤ, F_ij k j :=
        hSum_flip.tsum_prod' fun j ↦ hSum_flip.comp_injective (Prod.mk_right_injective j)
    _ = ∑' j : ℤ, ∫ s in S, ∑' k : ℤ, Term k j s :=
        tsum_congr fun j ↦ integral_tsum_of_summable_integral_norm (fun k ↦ hTerm_int k j)
          (hSum.comp_injective (Prod.mk_left_injective j))

private lemma integral_mildCoord_slice_term (b : ConvL1) (r β t σ : ℝ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hσ : σ < t) (c : ℝ) (n j : ℤ) :
    r * (∫ s in Set.Ioo σ t, ∑' k : ℤ,
      (integralResolventKernel (b - r • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
        ((integralResolventKernel b β (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) * c)) =
      (integralResolventKernel b β (t - σ)).ofConv (Multiplicative.ofAdd (n - j)) * c -
        (integralResolventKernel (b - r • 1) β (t - σ)).ofConv (Multiplicative.ofAdd (n - j)) *
          c := by
  let P_r := integralResolventKernel (b - r • 1) β
  let P := integralResolventKernel b β
  have hb_eq : b - r • (1 : ConvL1) - (-r) • (1 : ConvL1) = b := by
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hconv_s : ∀ s : ℝ, (∑' k : ℤ,
      (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
        ((P (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) * c)) =
      coordCLM (n - j) (P_r (t - s) * P (s - σ)) * c := fun s ↦ by
    have hreidx : (∑' k : ℤ, (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
        (P (s - σ)).ofConv (Multiplicative.ofAdd (k - j))) =
        (P_r (t - s) * P (s - σ)).ofConv (Multiplicative.ofAdd (n - j)) := by
      rw [ofConv_mul_ofAdd]
      refine (tsum_congr fun k : ℤ ↦ ?_).trans ((Equiv.subRight j).tsum_eq fun m : ℤ ↦
        (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j - m)) *
          (P (s - σ)).ofConv (Multiplicative.ofAdd m))
      have hidx : n - k = n - j - (Equiv.subRight j k) := by
        change n - k = n - j - (k - j); omega
      rw [hidx]; rfl
    calc ∑' k : ℤ, (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
          ((P (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) * c)
        = (∑' k : ℤ, (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
            (P (s - σ)).ofConv (Multiplicative.ofAdd (k - j))) * c := by
          simp_rw [← mul_assoc]; exact tsum_mul_right
      _ = coordCLM (n - j) (P_r (t - s) * P (s - σ)) * c := by rw [hreidx]; rfl
  have hk : IntervalIntegrable (fun s : ℝ ↦ P_r (t - s) * P (s - σ)) volume σ t := by
    have hcomp := (intervalIntegrable_integralResolventKernel_mul_integralResolventKernel
      (b - r • 1) (-r) hβ0 hβ1 (sub_pos.mpr hσ).le).comp_sub_right σ
    simp only [hb_eq, zero_add, sub_add_cancel] at hcomp
    exact hcomp.congr fun s _ ↦ by rw [sub_sub_sub_cancel_right]
  have hsi : (∫ s in σ..t, P_r (t - s) * P (s - σ)) =
      ∫ s in (0 : ℝ)..(t - σ), P_r ((t - σ) - s) * P s := by
    simpa only [sub_self, sub_sub_sub_cancel_right] using
      intervalIntegral.integral_comp_sub_right
        (fun s ↦ P_r ((t - σ) - s) * P s) σ (a := σ) (b := t)
  have hsm : r * coordCLM (n - j) (∫ x in σ..t, P_r (t - x) * P (x - σ)) =
      coordCLM (n - j) (r • ∫ x in σ..t, P_r (t - x) * P (x - σ)) :=
    ((coordCLM (n - j)).map_smul r _).symm
  rw [setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ hconv_s s,
    integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hσ.le, (coordCLM (n - j)).intervalIntegral_comp_comm hk,
    ← mul_assoc, hsm, hsi,
    integral_shifted_integralResolventKernel_mul_integralResolventKernel_sub
      b r hβ0 hβ1 (sub_pos.mpr hσ), map_sub, sub_mul]
  rfl

private lemma integral_mildCoord_slice_fubini (b : ConvL1) (r β t σ M : ℝ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hσ : σ ∈ Set.Ioo 0 t) (hM : 0 ≤ M) {g : ℝ → ℤ → ℝ}
    (hg_bdd : ∀ s ≥ 0, ∀ j : ℤ, |g s j| ≤ M) (n : ℤ) :
    r * ∑' k : ℤ, ∫ s in Set.Ioo σ t,
      (integralResolventKernel (b - r • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
        ∑' j : ℤ,
          (integralResolventKernel b β (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) * g σ j =
      (∑' j : ℤ,
        (integralResolventKernel b β (t - σ)).ofConv (Multiplicative.ofAdd (n - j)) * g σ j) -
      ∑' j : ℤ,
        (integralResolventKernel (b - r • 1) β (t - σ)).ofConv (Multiplicative.ofAdd (n - j)) *
          g σ j := by
  have hpos : 0 < t := hσ.1.trans hσ.2
  let C₁ := Real.mittagLeffler β β (‖b - r • 1‖ * t ^ β)
  let C₂ := Real.mittagLeffler β β (‖b‖ * t ^ β)
  have hC₁ : 0 ≤ C₁ := (Real.mittagLeffler_pos hβ0 hβ0
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le β))).le
  have hC₂ : 0 ≤ C₂ := (Real.mittagLeffler_pos hβ0 hβ0
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le β))).le
  let Term : ℤ → ℤ → ℝ → ℝ := fun k j s ↦
    (integralResolventKernel (b - r • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
      ((integralResolventKernel b β (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) * g σ j)
  have hdom_kj : IntegrableOn (fun s : ℝ ↦
      C₁ * C₂ * M * (t - s) ^ (β - 1) * (s - σ) ^ (β - 1)) (Set.Ioo σ t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hσ.2.le]
    have hcomp := (intervalIntegrable_sub_rpow_mul_rpow hβ0 hβ0 (sub_pos.mpr hσ.2)).comp_sub_right σ
    simp only [zero_add, sub_add_cancel] at hcomp
    exact ((hcomp.congr fun s _ ↦ by rw [sub_sub_sub_cancel_right]).const_mul
      (C₁ * C₂ * M)).congr fun _ _ ↦ by ring
  have hTerm_int : ∀ k j : ℤ, IntegrableOn (Term k j) (Set.Ioo σ t) := fun k j ↦ by
    have hcont : ContinuousOn (Term k j) (Set.Ioo σ t) :=
      (((coordCLM (n - k)).continuous.comp_continuousOn
        ((continuousOn_integralResolventKernel (b - r • 1) hβ0 hβ1).comp
          (continuousOn_const.sub continuousOn_id) fun _ (hs : _ ∈ Set.Ioo σ t) ↦
            sub_pos.mpr hs.2)).mul
        (((coordCLM (k - j)).continuous.comp_continuousOn
          ((continuousOn_integralResolventKernel b hβ0 hβ1).comp
            (continuousOn_id.sub continuousOn_const) fun _ (hs : _ ∈ Set.Ioo σ t) ↦
              sub_pos.mpr hs.1)).mul continuousOn_const))
    refine hdom_kj.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts := sub_nonneg.mpr hs.2.le; have hsσ := sub_nonneg.mpr hs.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul (abs_ofConv_integralResolventKernel_le (b - r • 1) hβ0 hβ1 hts
        (sub_le_self t (hσ.1.le.trans hs.1.le)) _)
      (mul_le_mul (abs_ofConv_integralResolventKernel_le b hβ0 hβ1 hsσ
          (by linarith [hσ.1, hs.2]) _)
        (hg_bdd σ hσ.1.le j) (abs_nonneg _) (mul_nonneg hC₂ (Real.rpow_nonneg hsσ _)))
      (by positivity) (mul_nonneg hC₁ (Real.rpow_nonneg hts _))).trans_eq (by ring)
  have hSum_pair : Summable fun p : ℤ × ℤ ↦ ∫ s in Set.Ioo σ t, ‖Term p.1 p.2 s‖ := by
    refine summable_of_sum_le
      (c := ∫ s in Set.Ioo σ t, C₁ * C₂ * M * (t - s) ^ (β - 1) * (s - σ) ^ (β - 1))
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun F ↦ ?_
    let F₁ := F.image Prod.fst; let F₂ := F.image Prod.snd
    have hsubF : F ⊆ F₁ ×ˢ F₂ := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have hfin := integrableOn_finset_sum_norm (fun p : ℤ × ℤ ↦ hTerm_int p.1 p.2) (F₁ ×ˢ F₂)
    calc ∑ p ∈ F, ∫ s in Set.Ioo σ t, ‖Term p.1 p.2 s‖
        ≤ ∑ p ∈ F₁ ×ˢ F₂, ∫ s in Set.Ioo σ t, ‖Term p.1 p.2 s‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubF fun _ _ _ ↦
            integral_nonneg fun _ ↦ norm_nonneg _
      _ = ∫ s in Set.Ioo σ t, ∑ p ∈ F₁ ×ˢ F₂, ‖Term p.1 p.2 s‖ := hfin.2
      _ ≤ ∫ s in Set.Ioo σ t, C₁ * C₂ * M * (t - s) ^ (β - 1) * (s - σ) ^ (β - 1) := by
          refine setIntegral_mono_on hfin.1 hdom_kj measurableSet_Ioo fun s hs ↦ ?_
          have hts := sub_nonneg.mpr hs.2.le; have hsσ := sub_nonneg.mpr hs.1.le
          rw [Finset.sum_product]
          simpa only [Term, Real.norm_eq_abs] using
            ((sum_prod_ofConv_mul_le (integralResolventKernel (b - r • 1) β (t - s))
                (integralResolventKernel b β (s - σ)) hM (hg_bdd σ hσ.1.le) F₁ F₂).trans
              (mul_le_mul (norm_integralResolventKernel_le_of_le (R := t) (b - r • 1) hβ0 hβ1 hts
                  (sub_le_self t (hσ.1.le.trans hs.1.le)))
                (mul_le_mul_of_nonneg_right (norm_integralResolventKernel_le_of_le (R := t) b hβ0
                  hβ1 hsσ (by linarith [hσ.1, hs.2])) hM)
                (mul_nonneg (norm_nonneg _) hM)
                (mul_nonneg hC₁ (Real.rpow_nonneg hts _)))).trans_eq (by ring)
  have h_factor : ∀ k : ℤ, (∫ s in Set.Ioo σ t,
      (integralResolventKernel (b - r • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
        ∑' j : ℤ, (integralResolventKernel b β (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) *
          g σ j) = ∫ s in Set.Ioo σ t, ∑' j : ℤ, Term k j s := fun k ↦
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ tsum_mul_left.symm
  rw [tsum_congr h_factor, tsum_integral_swap_int hTerm_int hSum_pair, ← tsum_mul_left]
  refine (tsum_congr fun j ↦
    integral_mildCoord_slice_term b r β t σ hβ0 hβ1 hσ.2 (g σ j) n j).trans ?_
  exact ((summable_norm_ofConv_mul (n := n) (integralResolventKernel b β (t - σ))
      fun j ↦ hg_bdd σ hσ.1.le j).of_norm).tsum_sub
    ((summable_norm_ofConv_mul (n := n) (integralResolventKernel (b - r • 1) β (t - σ))
      fun j ↦ hg_bdd σ hσ.1.le j).of_norm)

private lemma integral_integral_mildCoord_fubini (b : ConvL1) (r β t M : ℝ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hpos : 0 < t) (hM : 0 ≤ M) {g : ℝ → ℤ → ℝ}
    (hg_bdd : ∀ s ≥ 0, ∀ j : ℤ, |g s j| ≤ M)
    (hg_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ g s j) (volume.restrict (Set.Ici 0)))
    (n : ℤ) :
    r * ∫ s in Set.Ioo 0 t, ∑' k : ℤ,
      (integralResolventKernel (b - r • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
        (∫ σ in Set.Ioo 0 s, ∑' j : ℤ,
          (integralResolventKernel b β (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) * g σ j) =
      (∫ σ in Set.Ioo 0 t, ∑' j : ℤ,
        (integralResolventKernel b β (t - σ)).ofConv (Multiplicative.ofAdd (n - j)) * g σ j) -
      ∫ σ in Set.Ioo 0 t, ∑' j : ℤ,
        (integralResolventKernel (b - r • 1) β (t - σ)).ofConv (Multiplicative.ofAdd (n - j)) *
          g σ j := by
  let P_r := integralResolventKernel (b - r • 1) β
  let P := integralResolventKernel b β
  let μ := volume.restrict (Set.Ioo 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let U := (Set.Ioo 0 t ×ˢ Set.Ioo 0 t) ∩ S
  have hU : IsOpen U :=
    (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_snd continuous_fst)
  let C₁ := Real.mittagLeffler β β (‖b - r • 1‖ * t ^ β)
  let C₂ := Real.mittagLeffler β β (‖b‖ * t ^ β)
  have hC₁ : 0 ≤ C₁ := (Real.mittagLeffler_pos hβ0 hβ0
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le β))).le
  have hC₂ : 0 ≤ C₂ := (Real.mittagLeffler_pos hβ0 hβ0
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le β))).le
  let K_dom : ℝ × ℝ → ℝ := S.indicator fun p ↦
    C₁ * C₂ * M * (t - p.1) ^ (β - 1) * (p.1 - p.2) ^ (β - 1)
  have hKdom_meas : AEStronglyMeasurable K_dom (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (U.indicator fun p : ℝ × ℝ ↦
        C₁ * C₂ * M * (t - p.1) ^ (β - 1) * (p.1 - p.2) ^ (β - 1)) (μ.prod μ) := by
      rw [aestronglyMeasurable_indicator_iff hU.measurableSet, Measure.prod_restrict,
        Measure.restrict_restrict_of_subset inter_subset_left]
      exact ((((continuousOn_const.mul ((continuousOn_const.sub continuousOn_fst).rpow_const
        fun _ (hp : _ ∈ U) ↦ Or.inl (sub_pos.mpr hp.1.1.2).ne')).mul
        ((continuousOn_fst.sub continuousOn_snd).rpow_const fun _ (hp : _ ∈ U) ↦
          Or.inl (sub_pos.mpr hp.2).ne')))).aestronglyMeasurable hU.measurableSet
    rw [Measure.prod_restrict] at h1 ⊢; refine h1.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    by_cases hpS : p ∈ S <;> simp [K_dom, U, hp, hpS]
  have hKdom_prod : Integrable K_dom (μ.prod μ) := by
    rw [integrable_prod_iff hKdom_meas]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hi_s := ((integrableOn_sub_rpow_Ioo hβ0 0 s (C₁ * C₂ * M * (t - s) ^ (β - 1))
        hs.1.le).integrable_indicator measurableSet_Ioo).restrict (s := Set.Ioo 0 t)
      refine hi_s.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      by_cases hσs : σ < s
      · rw [indicator_of_mem (⟨hσ.1, hσs⟩ : σ ∈ Set.Ioo 0 s)]
        change _ = S.indicator (fun p : ℝ × ℝ ↦
          C₁ * C₂ * M * (t - p.1) ^ (β - 1) * (p.1 - p.2) ^ (β - 1)) (s, σ)
        rw [indicator_of_mem (hσs : (s, σ) ∈ S)]
      · rw [indicator_of_notMem fun (h : σ ∈ Set.Ioo 0 s) ↦ hσs h.2]
        dsimp only [K_dom, S]; simp [hσs]
    · refine (integrableOn_sub_rpow_Ioo hβ0 0 t (C₁ * C₂ * M * (t ^ β / β)) hpos.le).mono'
        hKdom_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hint_eq : (∫ σ, ‖K_dom (s, σ)‖ ∂μ) = ∫ σ in Set.Ioo 0 s,
          C₁ * C₂ * M * (t - s) ^ (β - 1) * (s - σ) ^ (β - 1) := by
        rw [← integral_Ioo_indicator_Ioo_left hs]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        by_cases hσs : σ < s
        · rw [indicator_of_mem (⟨hσ.1, hσs⟩ : σ ∈ Set.Ioo 0 s)]
          change ‖S.indicator _ (s, σ)‖ = _
          rw [indicator_of_mem (hσs : (s, σ) ∈ S), Real.norm_of_nonneg (by
            have h1 := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) (β - 1)
            have h2 := Real.rpow_nonneg (sub_nonneg.mpr hσs.le) (β - 1); positivity)]
        · have hk0 : K_dom (s, σ) = 0 := by simp [K_dom, S, hσs]
          rw [hk0, norm_zero, indicator_of_notMem fun (h : σ ∈ Set.Ioo 0 s) ↦ hσs h.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_eq,
        integral_sub_rpow_Ioo hβ0 0 s _ hs.1.le, sub_zero,
        mul_right_comm (C₁ * C₂ * M) ((t - s) ^ (β - 1)) (s ^ β / β)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hs.1.le hs.2.le hβ0.le) hβ0.le)
        (mul_nonneg (mul_nonneg hC₁ hC₂) hM))
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  let H : ℤ → ℝ × ℝ → ℝ := fun k p ↦ S.indicator (fun q : ℝ × ℝ ↦
    (P_r (t - q.1)).ofConv (Multiplicative.ofAdd (n - k)) *
      ∑' j : ℤ, (P (q.1 - q.2)).ofConv (Multiplicative.ofAdd (k - j)) * g q.2 j) p
  have hH_meas : ∀ k : ℤ, AEStronglyMeasurable (H k) (μ.prod μ) := fun k ↦ by
    have hk1 : AEStronglyMeasurable (U.indicator fun q : ℝ × ℝ ↦
        (P_r (t - q.1)).ofConv (Multiplicative.ofAdd (n - k))) (μ.prod μ) := by
      rw [aestronglyMeasurable_indicator_iff hU.measurableSet, Measure.prod_restrict,
        Measure.restrict_restrict_of_subset inter_subset_left]
      exact ((coordCLM (n - k)).continuous.comp_continuousOn
        ((continuousOn_integralResolventKernel (b - r • 1) hβ0 hβ1).comp
          (continuousOn_const.sub continuousOn_fst) fun _ (hp : _ ∈ U) ↦
            sub_pos.mpr hp.1.1.2)).aestronglyMeasurable hU.measurableSet
    have hk2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ∑' j : ℤ, U.indicator (fun p : ℝ × ℝ ↦
        (P (p.1 - p.2)).ofConv (Multiplicative.ofAdd (k - j)) * g p.2 j) q) (μ.prod μ) := by
      refine aestronglyMeasurable_tsum_int (fun j ↦ ?_) ?_
      · have hpj : AEStronglyMeasurable (U.indicator fun p : ℝ × ℝ ↦
            (P (p.1 - p.2)).ofConv (Multiplicative.ofAdd (k - j))) (μ.prod μ) := by
          rw [aestronglyMeasurable_indicator_iff hU.measurableSet, Measure.prod_restrict,
            Measure.restrict_restrict_of_subset inter_subset_left]
          exact ((coordCLM (k - j)).continuous.comp_continuousOn
            ((continuousOn_integralResolventKernel b hβ0 hβ1).comp
              (continuousOn_fst.sub continuousOn_snd) fun _ (hp : _ ∈ U) ↦
                sub_pos.mpr hp.2)).aestronglyMeasurable hU.measurableSet
        have hgj : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2 j) (μ.prod μ) :=
          ((hg_meas j).mono_set fun _ (h : _ ∈ Set.Ioo 0 t) ↦ h.1.le).comp_snd
        exact (hpj.mul hgj).congr
          (Eventually.of_forall fun p ↦ by by_cases hpU : p ∈ U <;> simp [hpU])
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
        by_cases hpU : p ∈ U
        · simp only [indicator_of_mem hpU]
          exact (summable_norm_ofConv_mul (n := k) (P (p.1 - p.2))
            fun j ↦ hg_bdd p.2 hp.2.1.le j).of_norm
        · simp [hpU]
    refine (hk1.mul hk2).congr ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    by_cases hpS : p ∈ S
    · have hpU : p ∈ U := ⟨hp, hpS⟩; simp [H, hpS, hpU]
    · have hpU : p ∉ U := fun h ↦ hpS h.2; simp [H, hpS, hpU]
  have hH_fin_ae : ∀ F : Finset ℤ, ∀ᵐ p ∂μ.prod μ, (∑ k ∈ F, ‖H k p‖) ≤ K_dom p := fun F ↦ by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    by_cases hpS : p ∈ S
    · have ht1 := sub_nonneg.mpr hp.1.2.le
      have hp12 : 0 ≤ p.1 - p.2 := sub_nonneg.mpr (show p.2 < p.1 from hpS).le
      have hrem : 0 ≤ C₂ * M * (p.1 - p.2) ^ (β - 1) := by
        have h2 := Real.rpow_nonneg hp12 (β - 1); positivity
      calc (∑ k ∈ F, ‖H k p‖)
          ≤ (∑ k ∈ F, |(P_r (t - p.1)).ofConv (Multiplicative.ofAdd (n - k))|) *
              (C₂ * M * (p.1 - p.2) ^ (β - 1)) := by
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
            simp only [H, indicator_of_mem hpS, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((abs_tsum_ofConv_mul_le (P (p.1 - p.2)) fun j ↦ hg_bdd p.2 hp.2.1.le j).trans
                ((mul_le_mul_of_nonneg_right (norm_integralResolventKernel_le_of_le b hβ0 hβ1 hp12
                  ((sub_le_self p.1 hp.2.1.le).trans hp.1.2.le)) hM).trans_eq (by ring)))
              (abs_nonneg _)
        _ ≤ (C₁ * (t - p.1) ^ (β - 1)) * (C₂ * M * (p.1 - p.2) ^ (β - 1)) :=
            mul_le_mul_of_nonneg_right ((sum_ofConv_abs_le (P_r (t - p.1)) F).trans
              (norm_integralResolventKernel_le_of_le (b - r • 1) hβ0 hβ1 ht1
                (sub_le_self t hp.1.1.le))) hrem
        _ = K_dom p := by simp [K_dom, hpS]; ring
    · simp [H, K_dom, hpS]
  have hH_int : ∀ k : ℤ, Integrable (H k) (μ.prod μ) := fun k ↦
    hKdom_prod.mono' (hH_meas k) (by simpa using hH_fin_ae {k})
  have hH_sum_norm : Summable fun k : ℤ ↦ ∫ p, ‖H k p‖ ∂μ.prod μ := by
    refine summable_of_sum_le (c := ∫ p, K_dom p ∂μ.prod μ)
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun F ↦ ?_
    have hfin := integrable_finset_sum_norm hH_int F
    rw [hfin.2]; exact integral_mono_ae hfin.1 hKdom_prod (hH_fin_ae F)
  have hsum_left_norm : Summable fun k : ℤ ↦ ∫ s, ‖∫ σ, H k (s, σ) ∂μ‖ ∂μ := by
    refine hH_sum_norm.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [← integral_integral (f := fun s σ ↦ ‖H k (s, σ)‖) (hH_int k).norm]
    exact integral_mono (hH_int k).integral_prod_left.norm (hH_int k).norm.integral_prod_left
      fun _ ↦ norm_integral_le_integral_norm _
  have hsum_right_norm : Summable fun k : ℤ ↦ ∫ σ, ‖∫ s, H k (s, σ) ∂μ‖ ∂μ := by
    refine hH_sum_norm.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [← integral_integral (f := fun s σ ↦ ‖H k (s, σ)‖) (hH_int k).norm,
      integral_integral_swap (f := fun s σ ↦ ‖H k (s, σ)‖) (hH_int k).norm]
    exact integral_mono (hH_int k).integral_prod_right.norm (hH_int k).norm.integral_prod_right
      fun _ ↦ norm_integral_le_integral_norm _
  have hlhs_eq : (∫ s in Set.Ioo 0 t, ∑' k : ℤ,
      (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
        (∫ σ in Set.Ioo 0 s, ∑' j : ℤ,
          (P (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) * g σ j)) =
      ∑' k : ℤ, ∫ p, H k p ∂μ.prod μ := by
    have h_s : (∫ s in Set.Ioo 0 t, ∑' k : ℤ,
        (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
          (∫ σ in Set.Ioo 0 s, ∑' j : ℤ,
            (P (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) * g σ j)) =
        ∫ s in Set.Ioo 0 t, ∑' k : ℤ, ∫ σ, H k (s, σ) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ tsum_congr fun k ↦ ?_
      symm; rw [← integral_const_mul, ← integral_Ioo_indicator_Ioo_left hs]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      by_cases hσs : σ < s
      · rw [indicator_of_mem (⟨hσ.1, hσs⟩ : σ ∈ Set.Ioo 0 s)]
        change S.indicator _ (s, σ) = _; rw [indicator_of_mem (hσs : (s, σ) ∈ S)]
      · rw [indicator_of_notMem fun (h : σ ∈ Set.Ioo 0 s) ↦ hσs h.2]
        dsimp only [H]; simp [S, hσs]
    exact h_s.trans
      ((integral_tsum_of_summable_integral_norm
        (fun k ↦ (hH_int k).integral_prod_left) hsum_left_norm).symm.trans
        (tsum_congr fun k ↦ integral_integral (f := fun s σ ↦ H k (s, σ)) (hH_int k)))
  have hrhs_eq : (∑' k : ℤ, ∫ p, H k p ∂μ.prod μ) =
      ∫ σ in Set.Ioo 0 t, ∑' k : ℤ, ∫ s, H k (s, σ) ∂μ := by
    have h_swap : ∀ k : ℤ, (∫ p, H k p ∂μ.prod μ) = ∫ σ, ∫ s, H k (s, σ) ∂μ ∂μ := fun k ↦ by
      rw [← integral_integral (f := fun s σ ↦ H k (s, σ)) (hH_int k),
        integral_integral_swap (f := fun s σ ↦ H k (s, σ)) (hH_int k)]
    exact (tsum_congr h_swap).trans (integral_tsum_of_summable_integral_norm
      (fun k ↦ (hH_int k).integral_prod_right) hsum_right_norm)
  rw [hlhs_eq, hrhs_eq, ← integral_const_mul, ← integral_sub
    (integrableOn_mildCoord_integrand b hβ0 hβ1 hM le_rfl hpos.le
      (fun σ hσ ↦ hg_bdd σ hσ.1.le) (fun j ↦ (hg_meas j).mono_set fun σ hσ ↦ hσ.1.le) n)
    (integrableOn_mildCoord_integrand (b - r • 1) hβ0 hβ1 hM le_rfl hpos.le
      (fun σ hσ ↦ hg_bdd σ hσ.1.le) (fun j ↦ (hg_meas j).mono_set fun σ hσ ↦ hσ.1.le) n)]
  refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
  have hslice_s : ∀ k : ℤ, (∫ s, H k (s, σ) ∂μ) = ∫ s in Set.Ioo σ t,
      (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - k)) *
        ∑' j : ℤ, (P (s - σ)).ofConv (Multiplicative.ofAdd (k - j)) * g σ j := fun k ↦ by
    rw [← integral_Ioo_indicator_Ioo_right hσ]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hσs : σ < s
    · rw [indicator_of_mem (⟨hσs, hs.2⟩ : s ∈ Set.Ioo σ t)]
      change S.indicator _ (s, σ) = _; rw [indicator_of_mem (hσs : (s, σ) ∈ S)]
    · rw [indicator_of_notMem fun (h : s ∈ Set.Ioo σ t) ↦ hσs h.1]
      dsimp only [H]; simp [S, hσs]
  simp_rw [hslice_s]
  exact integral_mildCoord_slice_fubini b r β t σ M hβ0 hβ1 hσ hM hg_bdd n

private lemma mildCoord_implies_shiftedMildCoord (b : ConvL1) (r β c γ M : ℝ) (f : ℝ → ℝ → ℝ)
    (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu_mem : ∀ t ≥ 0, u t ∈ LSet γ) (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u s j) (volume.restrict (Set.Ici 0)))
    (hf_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ f (j - c * s) (u s j))
      (volume.restrict (Set.Ici 0)))
    (hu_mild : ∀ t ≥ 0, u t = mildCoord b β c f φ u t) :
    ∀ t ≥ 0, u t = shiftedMildCoord b r β c f φ u t := by
  intro t ht; rcases ht.eq_or_lt with rfl | hpos
  · rw [shiftedMildCoord_zero b r hβ0 hβ1, hu_mild 0 le_rfl, mildCoord_zero b hβ0 hβ1]
  · let g : ℝ → ℤ → ℝ := fun s j ↦ f (j - c * s) (u s j)
    have h0 := (mem_LSet_iff γ (u 0)).mp (hu_mem 0 le_rfl) 0
    have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0 (u 0 0) h0)
    have hγ : 0 ≤ γ := by linarith [h0.1, h0.2]
    have hg_bdd : ∀ s ≥ 0, ∀ j : ℤ, |g s j| ≤ M :=
      fun s hs j ↦ hf_bdd (j - c * s) (u s j) ((mem_LSet_iff γ (u s)).mp (hu_mem s hs) j)
    have hu_bdd : ∀ s ≥ 0, ∀ j : ℤ, |u s j| ≤ γ := fun s hs j ↦ by
      have hy := (mem_LSet_iff γ (u s)).mp (hu_mem s hs) j
      rw [abs_of_nonneg hy.1]; exact hy.2
    have hF_bdd : ∀ s ≥ 0, ∀ j : ℤ, |shiftedNonlin r f (j - c * s) (u s j)| ≤ |r| * γ + M :=
      fun s hs j ↦ by
        rw [shiftedNonlin_def]
        refine (abs_add_le _ _).trans (add_le_add ?_ (hg_bdd s hs j))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_bdd s hs j) (abs_nonneg r)
    let P_r := integralResolventKernel (b - r • 1) β
    let P := integralResolventKernel b β
    ext n
    rw [hu_mild t hpos.le,
      mildCoord_apply b hβ0 hβ1 c f φ u hpos.le (fun s hs ↦ hg_bdd s hs.1.le) n,
      mildCoordVal_def, shiftedMildCoord_apply b r hβ0 hβ1 c f φ u hpos.le
        (fun s hs ↦ hF_bdd s hs.1.le) n]
    have hsplit_F : (∫ s in Set.Ioo 0 t, ∑' j : ℤ,
        (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          shiftedNonlin r f (j - c * s) (u s j)) =
        (r * ∫ s in Set.Ioo 0 t, ∑' j : ℤ,
          (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * u s j) +
        ∫ s in Set.Ioo 0 t, ∑' j : ℤ,
          (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * g s j := by
      have hint_u := (integrableOn_mildCoord_integrand (b - r • 1) hβ0 hβ1 hγ le_rfl hpos.le
        (fun s hs ↦ hu_bdd s hs.1.le)
        (fun j ↦ (hu_meas j).mono_set fun s hs ↦ hs.1.le) n).const_mul r
      have hint_g := integrableOn_mildCoord_integrand (b - r • 1) hβ0 hβ1 hM le_rfl hpos.le
        (fun s hs ↦ hg_bdd s hs.1.le) (fun j ↦ (hf_meas j).mono_set fun s hs ↦ hs.1.le) n
      rw [← integral_const_mul, ← integral_add hint_u hint_g]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsu :=
        (summable_norm_ofConv_mul (n := n) (P_r (t - s)) fun j ↦ hu_bdd s hs.1.le j).of_norm
      have hsg :=
        (summable_norm_ofConv_mul (n := n) (P_r (t - s)) fun j ↦ hg_bdd s hs.1.le j).of_norm
      rw [← tsum_mul_left, ← (hsu.mul_left r).tsum_add hsg]
      exact tsum_congr fun j ↦ by simp only [shiftedNonlin_def, g]; ring
    let L_nφ : ConvL1 →L[ℝ] ℝ := (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ n).comp
      ((ContinuousLinearMap.apply ℝ (lpSeq ∞) φ).comp convOpCLMInf)
    have hb_eq : b - r • (1 : ConvL1) - (-r) • (1 : ConvL1) = b := by
      rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hsplit_u : (r * ∫ s in Set.Ioo 0 t, ∑' j : ℤ,
        (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * u s j) =
        ((convOp ∞ (resolventKernel b β t) φ) n -
          (convOp ∞ (resolventKernel (b - r • 1) β t) φ) n) +
        ((∫ σ in Set.Ioo 0 t, ∑' j : ℤ,
          (P (t - σ)).ofConv (Multiplicative.ofAdd (n - j)) * g σ j) -
          ∫ σ in Set.Ioo 0 t, ∑' j : ℤ,
            (P_r (t - σ)).ofConv (Multiplicative.ofAdd (n - j)) * g σ j) := by
      have hk_lin : IntervalIntegrable (fun s : ℝ ↦ P_r (t - s) * resolventKernel b β s)
          volume 0 t := by
        simpa only [hb_eq] using
          intervalIntegrable_integralResolventKernel_mul_resolventKernel
            (b - r • 1) (-r) hβ0 hβ1 hpos.le
      have hint_lin : IntegrableOn (fun s : ℝ ↦ L_nφ (P_r (t - s) * resolventKernel b β s))
          (Set.Ioo 0 t) :=
        L_nφ.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le).mp hk_lin)
      have hlin_s : ∀ s : ℝ, (∑' j : ℤ, (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          (convOp ∞ (resolventKernel b β s) φ) j) =
          L_nφ (P_r (t - s) * resolventKernel b β s) := fun s ↦ by
        rw [← convOp_apply_eval]
        simp only [L_nφ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          convOpCLMInf_apply, map_mul, mul_apply_eq_comp]; rfl
      have hsum_φ : ∀ s : ℝ, Summable fun j : ℤ ↦
          (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
            (convOp ∞ (resolventKernel b β s) φ) j := fun s ↦
        (summable_norm_ofConv_mul (n := n) (P_r (t - s)) fun j ↦
          lp.norm_apply_le_norm (p := ∞) (by simp)
            ((convOp ∞ (resolventKernel b β s)) φ) j).of_norm
      have hu_eq : ∀ s ≥ 0, ∀ j : ℤ, u s j = (convOp ∞ (resolventKernel b β s) φ) j +
          ∫ σ in Set.Ioo 0 s, ∑' k : ℤ,
            (P (s - σ)).ofConv (Multiplicative.ofAdd (j - k)) * g σ k := fun s hs j ↦ by
        rw [hu_mild s hs, mildCoord_apply b hβ0 hβ1 c f φ u hs
          (fun σ hσ ↦ hg_bdd σ hσ.1.le) j, mildCoordVal_def]
      have hint_dbl : IntegrableOn (fun s : ℝ ↦ ∑' j : ℤ,
          (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
            (∫ σ in Set.Ioo 0 s, ∑' k : ℤ,
              (P (s - σ)).ofConv (Multiplicative.ofAdd (j - k)) * g σ k)) (Set.Ioo 0 t) := by
        have htot := integrableOn_mildCoord_integrand (b - r • 1) hβ0 hβ1 hγ le_rfl hpos.le
          (fun s hs ↦ hu_bdd s hs.1.le) (fun j ↦ (hu_meas j).mono_set fun s hs ↦ hs.1.le) n
        refine (htot.sub hint_lin).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
        have hs1 :=
          (summable_norm_ofConv_mul (n := n) (P_r (t - s)) fun j ↦ hu_bdd s hs.1.le j).of_norm
        change (∑' j : ℤ, (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * u s j) -
            L_nφ (P_r (t - s) * resolventKernel b β s) = _
        rw [← hlin_s s, ← hs1.tsum_sub (hsum_φ s)]
        exact tsum_congr fun j ↦ by rw [hu_eq s hs.1.le j]; ring
      have h_eq_sum : (∫ s in Set.Ioo 0 t, ∑' j : ℤ,
          (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * u s j) =
          (∫ s in Set.Ioo 0 t, L_nφ (P_r (t - s) * resolventKernel b β s)) +
          ∫ s in Set.Ioo 0 t, ∑' j : ℤ,
            (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
              (∫ σ in Set.Ioo 0 s, ∑' k : ℤ,
                (P (s - σ)).ofConv (Multiplicative.ofAdd (j - k)) * g σ k) := by
        rw [← integral_add hint_lin hint_dbl]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs3 : Summable fun j : ℤ ↦ (P_r (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
            (∫ σ in Set.Ioo 0 s, ∑' k : ℤ,
              (P (s - σ)).ofConv (Multiplicative.ofAdd (j - k)) * g σ k) := by
          refine (summable_norm_ofConv_mul (n := n) (P_r (t - s))
            (M := Real.mittagLeffler β β (‖b‖ * s ^ β) * M * (s ^ β / β)) fun j ↦ ?_).of_norm
          simpa only [sub_zero, max_eq_left hM] using
            abs_integral_mildCoord_sub_le b hβ0 hβ1 le_rfl hs.1.le (fun σ hσ ↦ hg_bdd σ hσ.1.le) j
        dsimp only; rw [← hlin_s s, ← (hsum_φ s).tsum_add hs3]
        exact tsum_congr fun j ↦ by rw [hu_eq s hs.1.le j, mul_add]
      rw [h_eq_sum, mul_add]
      congr 1
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpos.le,
          L_nφ.intervalIntegral_comp_comm hk_lin, ← smul_eq_mul, ← map_smul,
          integral_shifted_integralResolventKernel_mul_resolventKernel_sub b r hβ0 hβ1 hpos.le,
          map_sub]
        simp only [L_nφ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          convOpCLMInf_apply]; rfl
      · exact integral_integral_mildCoord_fubini b r β t M hβ0 hβ1 hpos hM hg_bdd hf_meas n
    rw [hsplit_F, hsplit_u]; ring

/-- Coordinatewise variation-of-constants equivalence (`\eqref{Auxequation}` $\iff$
`\eqref{fixedpointoperator}` in Section 3 of `arXiv:2207.14110`): for $0 < \beta \le 1$,
$u : \mathbb{R} \to \mathcal{L}_\gamma$ with coordinatewise `AEStronglyMeasurable` coordinates
and coordinatewise `AEStronglyMeasurable` composition $s \mapsto f(j - c s, u(s, j))$ is a
coordinatewise mild solution for $(B, f)$ on $[0, \infty)$ if and only if it is a coordinatewise
mild solution for $(B - \rho I, \rho \cdot + f)$ on $[0, \infty)$. -/
theorem mildCoord_eq_shiftedMildCoord_iff (b : ConvL1) (ρ β c γ M : ℝ) (f : ℝ → ℝ → ℝ)
    (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu_mem : ∀ t ≥ 0, u t ∈ LSet γ) (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u s j) (volume.restrict (Set.Ici 0)))
    (hf_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ f (j - c * s) (u s j))
      (volume.restrict (Set.Ici 0))) :
    (∀ t ≥ 0, u t = mildCoord b β c f φ u t) ↔
      (∀ t ≥ 0, u t = shiftedMildCoord b ρ β c f φ u t) := by
  have hF_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |shiftedNonlin ρ f x y| ≤ |ρ| * γ + M :=
    fun x y hy ↦ by
      rw [shiftedNonlin_def]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hf_bdd x y hy))
      rw [abs_mul, abs_of_nonneg hy.1]; exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg ρ)
  have hF_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ shiftedNonlin ρ f (j - c * s) (u s j))
      (volume.restrict (Set.Ici 0)) := fun j ↦
    (((hu_meas j).const_mul ρ).add (hf_meas j)).congr
      (Eventually.of_forall fun _ ↦ by simp [shiftedNonlin_def])
  have hf_inv : shiftedNonlin (-ρ) (shiftedNonlin ρ f) = f :=
    funext fun x ↦ funext fun s ↦ shiftedNonlin_neg_shift ρ f x s
  refine ⟨mildCoord_implies_shiftedMildCoord b ρ β c γ M f φ u hβ0 hβ1 hu_mem hf_bdd
    hu_meas hf_meas, fun hshift ↦ ?_⟩
  have hback := mildCoord_implies_shiftedMildCoord (b - ρ • 1) (-ρ) β c γ (|ρ| * γ + M)
    (shiftedNonlin ρ f) φ u hβ0 hβ1 hu_mem hF_bdd hu_meas hF_meas hshift
  intro t ht
  have h1 := hback t ht
  rwa [shiftedMildCoord_def, neg_smul, sub_neg_eq_add, sub_add_cancel, hf_inv] at h1

/-- Corollary of `mildCoord_eq_shiftedMildCoord_iff` for jointly Borel measurable nonlinearities
`Measurable (Function.uncurry f)` and coordinatewise `AEStronglyMeasurable` trajectories `u`. -/
theorem mildCoord_eq_shiftedMildCoord_iff_of_measurable (b : ConvL1) (ρ β c γ M : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu_mem : ∀ t ≥ 0, u t ∈ LSet γ) (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (hf_meas : Measurable (Function.uncurry f))
    (hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u s j) (volume.restrict (Set.Ici 0))) :
    (∀ t ≥ 0, u t = mildCoord b β c f φ u t) ↔
      (∀ t ≥ 0, u t = shiftedMildCoord b ρ β c f φ u t) :=
  mildCoord_eq_shiftedMildCoord_iff b ρ β c γ M f φ u hβ0 hβ1 hu_mem hf_bdd hu_meas
    (aestronglyMeasurable_nemytskiiCoord hf_meas c hu_meas)

end Papers.arxiv_2207_14110
