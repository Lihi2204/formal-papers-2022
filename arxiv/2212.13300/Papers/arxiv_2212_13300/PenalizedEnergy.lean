module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.GrowthBounds
public import Papers.arxiv_2212_13300.Penalization
public import Papers.arxiv_2212_13300.WeakSolutions
public import PaperLib.Analysis.Variational.Ekeland

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Penalized Energy Functionals, Sphere Barriers, and Palais--Smale Compactness

Defines the penalized energy functionals `penEnergy` ($J$) and `penOddEnergy` ($\hat{J}$), proves
their Fréchet differentiability, $C^1$ smoothness, critical-point weak-solution
bridges, sphere-barrier estimates, Ambrosetti--Rabinowitz coercivity (`\label{aux_K}`,
Corollary 2.4 `\label{2kd}`, Remark 2.5 `\label{hypalso}`, `(5.4)` `\label{estimateui}`), and
Palais--Smale compactness (Lemma 2.2 `\label{ps}`, Remark 2.3 `\label{rem}`).

## Implementation notes

* In equation `(5.4)` (`\label{estimateui}`, `main.tex:1196-1197`, `arXiv:2212.13300v2`),
  `\|u_i\|` omits exponent `2`; `norm_sq_le_of_fderiv_penOddEnergy_eq_zero` proves the sharp
  bound on `‖u‖ ^ 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval NNReal Topology

/-! ### 1. Penalized energy functionals $J$ and $\hat{J}$ and $C^1$ regularity -/

/-- Penalized energy $J(u) = \frac{1}{2}\|u\|^2 - \int_{\mathbb{R}^N} G(x, u)\,dx$ on
`WeightedD12 N V` (`\ref{AP}`). -/
def penEnergy {N : ℕ} (V : RN N → ℝ) {hV : IsAdmissiblePot N V} (f : RN N → ℝ → ℝ) (R θ : ℝ)
    (u : WeightedD12 N V hV) : ℝ :=
  (1 / 2) * ‖u‖ ^ 2 - ∫ x, penGPrim V f R (penK θ) x (u.val x)

/-- Unfolding lemma for `Papers.arxiv_2212_13300.penEnergy`. -/
theorem penEnergy_def {N : ℕ} (V : RN N → ℝ) {hV : IsAdmissiblePot N V} (f : RN N → ℝ → ℝ)
    (R θ : ℝ) (u : WeightedD12 N V hV) :
    penEnergy V f R θ u = (1 / 2) * ‖u‖ ^ 2 - ∫ x, penGPrim V f R (penK θ) x (u.val x) := by rfl

/-- Even penalized energy $\hat{J}(u) = \frac{1}{2}\|u\|^2 - \int \hat{G}(x, u)\,dx$ on
`WeightedD12 N V hV` (`\ref{ODDAP}`). -/
def penOddEnergy {N : ℕ} (V : RN N → ℝ) {hV : IsAdmissiblePot N V} (f : RN N → ℝ → ℝ) (R θ : ℝ)
    (u : WeightedD12 N V hV) : ℝ :=
  (1 / 2) * ‖u‖ ^ 2 - ∫ x, penGOddPrim V f R (penK θ) x (u.val x)

/-- Unfolding lemma for `Papers.arxiv_2212_13300.penOddEnergy`. -/
theorem penOddEnergy_def {N : ℕ} (V : RN N → ℝ) {hV : IsAdmissiblePot N V} (f : RN N → ℝ → ℝ)
    (R θ : ℝ) (u : WeightedD12 N V hV) :
    penOddEnergy V f R θ u =
      (1 / 2) * ‖u‖ ^ 2 - ∫ x, penGOddPrim V f R (penK θ) x (u.val x) := by rfl

section AuxNonlinearRegularity

private theorem penGPrim_eq_primitive {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) :
    penGPrim V f R k = primitive (penG V f R k) :=
  funext fun x ↦ funext fun s ↦ (penGPrim_def V f R k x s).trans (primitive_def _ x s).symm

private theorem penGOddPrim_eq_primitive {N : ℕ} (V : RN N → ℝ) (f : RN N → ℝ → ℝ) (R k : ℝ) :
    penGOddPrim V f R k = primitive (penGOdd V f R k) :=
  funext fun x ↦ funext fun s ↦ (penGOddPrim_def V f R k x s).trans (primitive_def _ x s).symm

private structure IsPenalizedNonlin (N : ℕ) (V : RN N → ℝ) (g : RN N → ℝ → ℝ)
    (R k a₁ a₂ p : ℝ) : Prop where
  carath : IsCaratheodory N g
  R_pos : 0 < R
  k_pos : 0 < k
  pot_nonneg : ∀ x, R < ‖x‖ → 0 ≤ V x
  ext_bound : ∀ x, R < ‖x‖ → ∀ s, |g x s| ≤ (1 / k) * V x * |s|
  a₁_pos : 0 < a₁
  a₂_nonneg : 0 ≤ a₂
  two_lt_p : 2 < p
  p_lt_star : p < TauCeti.sobolevConjugate N 2
  subcrit : ∀ x s, |g x s| ≤ a₁ * |s| ^ (p - 1) + a₂

private theorem isPenalizedNonlin_penG {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf0 : ∀ x, f x 0 = 0) (hf2 : SatisfiesF2 N f a₁ a₂ p) :
    IsPenalizedNonlin N V (penG V f R (penK θ)) R (penK θ) a₁ a₂ p :=
  ⟨isCaratheodory_penG R (penK θ) hV.continuous hf_cont hf0, hR, penK_pos hθ, hV_ext,
    fun x hx s ↦ abs_penG_le_pot (penK_pos hθ) (hV_ext x hx) hx s, hf2.1, hf2.2.1.le, hf2.2.2.1,
    hf2.2.2.2.1, fun x s ↦ (abs_penG_le_abs_f (penK_pos hθ) (hV_ext x) s).trans (hf2.2.2.2.2 x s)⟩

private theorem isPenalizedNonlin_penGOdd {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 N f a₁ a₂ p) :
    IsPenalizedNonlin N V (penGOdd V f R (penK θ)) R (penK θ) a₁ a₂ p :=
  ⟨isCaratheodory_penGOdd R (penK θ) hV.continuous hf_cont, hR, penK_pos hθ, hV_ext,
    fun x hx s ↦ abs_penGOdd_le_pot (penK_pos hθ) (hV_ext x hx) hx s, hf2.1, hf2.2.1.le,
    hf2.2.2.1, hf2.2.2.2.1,
    fun x s ↦ (abs_penGOdd_le_abs_f (penK_pos hθ) (hV_ext x) s).trans (hf2.2.2.2.2 x s)⟩

private theorem abs_mem_uIoc_le_abs {s t : ℝ} (ht : t ∈ Ι (0 : ℝ) s) : |t| ≤ |s| := by
  rcases Ioc_subset_Icc_self ht with ⟨hlo, hhi⟩; rcases le_total 0 s with hs | hs
  · rw [min_eq_left hs] at hlo; rw [max_eq_right hs] at hhi
    rw [abs_of_nonneg hlo, abs_of_nonneg hs]; exact hhi
  · rw [min_eq_right hs] at hlo; rw [max_eq_left hs] at hhi
    rw [abs_of_nonpos hhi, abs_of_nonpos hs]; linarith

private theorem isCaratheodory_primitive {N : ℕ} {g : RN N → ℝ → ℝ} (hg : IsCaratheodory N g) :
    IsCaratheodory N (primitive g) := by
  have hsm : StronglyMeasurable (Function.uncurry g) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun x ↦ hg.2 x)
      (fun s ↦ (hg.1 s).stronglyMeasurable)).comp_measurable measurable_swap
  refine ⟨fun s ↦ ?_,
    fun x ↦ continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_primitive (hg.2 x) s).continuousAt⟩
  rcases le_total 0 s with hs | hs
  · rw [show (fun x : RN N ↦ primitive g x s) = fun x ↦ ∫ t, g x t ∂(volume.restrict (Ioc 0 s))
      from funext fun x ↦ by rw [primitive_def, intervalIntegral.integral_of_le hs] ]
    exact (hsm.integral_prod_right (ν := volume.restrict (Ioc 0 s))).measurable
  · rw [show (fun x : RN N ↦ primitive g x s) = fun x ↦ -∫ t, g x t ∂(volume.restrict (Ioc s 0))
      from funext fun x ↦ by rw [primitive_def, intervalIntegral.integral_of_ge hs] ]
    exact (hsm.integral_prod_right (ν := volume.restrict (Ioc s 0))).measurable.neg

private theorem aestronglyMeasurable_carath_comp {N : ℕ} {g : RN N → ℝ → ℝ}
    (hg : IsCaratheodory N g) {μ : Measure (RN N)} {u : RN N → ℝ} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ g x (u x)) μ :=
  hu.apply_of_forall_of_continuousAt (fun s ↦ (hg.1 s).aestronglyMeasurable)
    (.of_forall fun x ↦ (hg.2 x).continuousAt)

private theorem abs_primitive_le_subcrit {N : ℕ} {V : RN N → ℝ} {g : RN N → ℝ → ℝ}
    {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p) (x : RN N) (s : ℝ) :
    |primitive g x s| ≤ a₁ * |s| ^ p + a₂ * |s| := by
  rw [primitive_def]
  have hle : |∫ t in (0 : ℝ)..s, g x t| ≤ (a₁ * |s| ^ (p - 1) + a₂) * |s| := by
    simpa only [Real.norm_eq_abs, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (f := g x) (C := a₁ * |s| ^ (p - 1) + a₂) fun t ht ↦ by
        simpa only [Real.norm_eq_abs] using (hg.subcrit x t).trans (add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) (abs_mem_uIoc_le_abs ht)
            (by linarith [hg.two_lt_p])) hg.a₁_pos.le) le_rfl)
  refine hle.trans_eq ?_; by_cases hs0 : s = 0
  · subst hs0; simp [Real.zero_rpow (by linarith [hg.two_lt_p] : p ≠ 0)]
  · rw [add_mul, mul_assoc, ← Real.rpow_add_one (abs_pos.mpr hs0).ne', sub_add_cancel]

private theorem abs_primitive_le_ext {N : ℕ} {V : RN N → ℝ} {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ}
    (hg : IsPenalizedNonlin N V g R k a₁ a₂ p) {x : RN N} (hx : R < ‖x‖) (s : ℝ) :
    |primitive g x s| ≤ (1 / k) * max (V x) 0 * s ^ 2 := by
  rw [primitive_def]; have hVx : 0 ≤ V x := hg.pot_nonneg x hx
  have hle : |∫ t in (0 : ℝ)..s, g x t| ≤ ((1 / k) * V x * |s|) * |s| := by
    simpa only [Real.norm_eq_abs, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (f := g x) (C := (1 / k) * V x * |s|) fun t ht ↦ by
        simpa only [Real.norm_eq_abs] using (hg.ext_bound x hx t).trans (mul_le_mul_of_nonneg_left
          (abs_mem_uIoc_le_abs ht) (mul_nonneg (one_div_pos.mpr hg.k_pos).le hVx))
  exact hle.trans_eq (by rw [max_eq_left hVx, mul_assoc ((1 / k) * V x), ← sq, sq_abs])

private theorem integral_abs_eq_toReal_eLpNorm_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) : ∫ x, |f x| ∂μ = (eLpNorm f 1 μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _) hf.norm,
    eLpNorm_one_eq_lintegral_eNorm hf]
  exact congrArg ENNReal.toReal (lintegral_congr fun x ↦ by rw [← Real.norm_eq_abs, ofReal_norm])

private theorem holderTriple_conj_p {p : ℝ} (hp : 2 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (div_pos hp0 hp1), ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr (div_pos hp0 hp1).le) (inv_nonneg.mpr hp0.le), inv_one,
    show (p / (p - 1))⁻¹ + p⁻¹ = 1 by field_simp [hp0.ne', hp1.ne']; ring, ENNReal.ofReal_one]

private theorem memLp_abs_rpow_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {H : α → ℝ}
    {p : ℝ} (hp : 2 < p) (hH : MemLp H (ENNReal.ofReal p) μ) :
    MemLp (fun x ↦ |H x| ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μ := by
  have hp1 : 0 < p - 1 := by linarith
  have hdiv := hH.norm_rpow_div (ENNReal.ofReal (p - 1))
  rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at hdiv
  simpa only [Real.norm_eq_abs] using hdiv

private theorem setIntegral_mul_le_eLpNorm {N : ℕ} {B : Set (RN N)} {p : ℝ} (hp : 2 < p)
    {φ ψ : RN N → ℝ} (hφ : MemLp φ (ENNReal.ofReal (p / (p - 1))) (volume.restrict B))
    (hψ : MemLp ψ (ENNReal.ofReal p) (volume.restrict B)) :
    IntegrableOn (fun x ↦ φ x * ψ x) B volume ∧ ∫ x in B, |φ x * ψ x| ≤
      (eLpNorm φ (ENNReal.ofReal (p / (p - 1))) (volume.restrict B)).toReal *
        (eLpNorm ψ (ENNReal.ofReal p) (volume.restrict B)).toReal := by
  let _ := holderTriple_conj_p hp
  have hint : Integrable (fun x ↦ φ x * ψ x) (volume.restrict B) := hφ.integrable_mul hψ
  refine ⟨hint, ?_⟩; rw [integral_abs_eq_toReal_eLpNorm_one hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hφ.eLpNorm_ne_top hψ.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hφ.aestronglyMeasurable hψ.aestronglyMeasurable)).trans_eq
    ENNReal.toReal_mul

private theorem memLp_val_restrict_of_isCompact {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {K : Set (RN N)} (hK : IsCompact K) (σ : ℝ) (hσ_le : σ ≤ TauCeti.sobolevConjugate N 2)
    (u : WeightedD12 N V hV) : MemLp u.val (ENNReal.ofReal σ) (volume.restrict K) := by
  let _ : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (u.memLp_val.mono_measure Measure.restrict_le_self).mono_exponent
    (by rw [d12Exp_def]; exact ENNReal.ofReal_le_ofReal hσ_le)

private theorem integrableOn_abs_val_of_isCompact {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {K : Set (RN N)} (hK : IsCompact K) (u : WeightedD12 N V hV) :
    IntegrableOn (fun x ↦ |u.val x|) K volume := by
  let _ : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h1 := memLp_val_restrict_of_isCompact hK 1
    (by linarith [two_lt_sobolevConjugate_two hV.dim_ge]) u
  rw [IntegrableOn]
  simpa only [Real.norm_eq_abs] using (h1.integrable (by simp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 1)).norm

private theorem eLpNorm_val_restrict_toReal_le {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {K : Set (RN N)} (hK : IsCompact K) (σ : ℝ) (hσ1 : 1 ≤ σ)
    (hσ_le : σ ≤ TauCeti.sobolevConjugate N 2) (u : WeightedD12 N V hV) :
    (eLpNorm u.val (ENNReal.ofReal σ) (volume.restrict K)).toReal ≤
      (volume.real K) ^ (1 / σ - 1 / TauCeti.sobolevConjugate N 2) *
        ‖WeightedD12.toL2StarL (hV := hV)‖ * ‖u‖ := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  let _ : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ1
  have hexp_nn : 0 ≤ 1 / σ - 1 / TauCeti.sobolevConjugate N 2 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hσ_pos hσ_le)
  have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := ENNReal.ofReal σ) (q := d12Exp N)
    (by rw [d12Exp_def]; exact ENNReal.ofReal_le_ofReal hσ_le)
    (u.memLp_val.aestronglyMeasurable.mono_measure (Measure.restrict_le_self (s := K)))
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hσ_pos.le, d12Exp_toReal hV.dim_ge]
    at hhold
  have hmono : eLpNorm u.val (d12Exp N) (volume.restrict K) ≤ ‖WeightedD12.toL2StarL u‖ₑ :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq (by
      rw [WeightedD12.toL2StarL_apply, Lp.eNorm_def]
      exact congrArg (fun ν ↦ eLpNorm _ _ ν) (restrict_top_eq N).symm)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top eNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp_nn hK.measure_lt_top.ne))
    (hhold.trans (mul_le_mul_of_nonneg_right hmono bot_le))
  rw [ENNReal.toReal_mul, toReal_eNorm, ← ENNReal.toReal_rpow, ← measureReal_def] at hreal
  exact (hreal.trans (mul_le_mul_of_nonneg_right
    ((WeightedD12.toL2StarL (hV := hV)).le_opNorm u)
    (Real.rpow_nonneg measureReal_nonneg _))).trans_eq (by ring)

private theorem setIntegral_posPart_pot_sq_le {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    (S : Set (RN N)) (u : WeightedD12 N V hV) : ∫ x in S, max (V x) 0 * (u.val x) ^ 2 ≤ ‖u‖ ^ 2 :=
  (setIntegral_le_integral u.integrable_posPart_pot_sq
    (.of_forall fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _))).trans
    u.integral_posPart_pot_sq_le

private theorem setIntegral_subcrit_mul_le {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p)
    {K : Set (RN N)} (hK_cpt : IsCompact K) (hK_meas : MeasurableSet K) (u v : WeightedD12 N V hV) :
    IntegrableOn (fun x ↦ g x (u.val x) * v.val x) K volume ∧ ∫ x in K, |g x (u.val x) * v.val x| ≤
      a₁ * (eLpNorm (fun x ↦ |u.val x| ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict K)).toReal *
        (eLpNorm v.val (ENNReal.ofReal p) (volume.restrict K)).toReal +
        a₂ * (eLpNorm v.val 1 (volume.restrict K)).toReal := by
  have hu_conj := memLp_abs_rpow_conj hg.two_lt_p
    (memLp_val_restrict_of_isCompact hK_cpt p hg.p_lt_star.le u)
  obtain ⟨hd1_raw, hd1_bd⟩ := setIntegral_mul_le_eLpNorm hg.two_lt_p hu_conj
    (memLp_val_restrict_of_isCompact hK_cpt p hg.p_lt_star.le v)
  have hd1_int : Integrable (fun x ↦ |u.val x| ^ (p - 1) * |v.val x|) (volume.restrict K) :=
    hd1_raw.abs.congr (.of_forall fun x ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  have hdom : IntegrableOn (fun x ↦ a₁ * (|u.val x| ^ (p - 1) * |v.val x|) + a₂ * |v.val x|)
      K volume :=
    (hd1_int.const_mul a₁).add ((integrableOn_abs_val_of_isCompact hK_cpt v).const_mul a₂)
  have hpt : ∀ x, |g x (u.val x) * v.val x| ≤
      a₁ * (|u.val x| ^ (p - 1) * |v.val x|) + a₂ * |v.val x| := fun x ↦ by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hg.subcrit x (u.val x)) (abs_nonneg _)).trans_eq (by ring)
  have hint : IntegrableOn (fun x ↦ g x (u.val x) * v.val x) K volume :=
    hdom.mono' (((aestronglyMeasurable_carath_comp hg.carath u.memLp_val.aestronglyMeasurable).mul
      v.memLp_val.aestronglyMeasurable).mono_measure Measure.restrict_le_self)
      (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hpt x)
  refine ⟨hint, ?_⟩
  have h1 := (integral_mono hint.abs hdom hpt).trans_eq (by
    rw [integral_add (hd1_int.const_mul a₁)
      ((integrableOn_abs_val_of_isCompact hK_cpt v).const_mul a₂),
      integral_const_mul, integral_const_mul])
  have hd1_eq : ∫ x in K, |u.val x| ^ (p - 1) * |v.val x| =
      ∫ x in K, |(|u.val x| ^ (p - 1) * v.val x)| :=
    setIntegral_congr_fun hK_meas fun x _ ↦ by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hb2 := integral_abs_eq_toReal_eLpNorm_one
    (v.memLp_val.aestronglyMeasurable.mono_measure (Measure.restrict_le_self (s := K)))
  exact (h1.trans (add_le_add (mul_le_mul_of_nonneg_left (hd1_eq.le.trans hd1_bd) hg.a₁_pos.le)
    (by rw [hb2]))).trans_eq (by ring)

private theorem exists_dominated_subseq_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {q : ℝ≥0∞} (hq1 : 1 ≤ q) {w : ℕ → α → ℝ} {w₀ : α → ℝ}
    (hw : ∀ n, AEStronglyMeasurable (w n) ν) (hw₀ : MemLp w₀ q ν)
    (htend : Tendsto (fun n ↦ eLpNorm (w n - w₀) q ν) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (H : α → ℝ), StrictMono σ ∧ MemLp H q ν ∧
      (∀ᵐ x ∂ν, Tendsto (fun j ↦ w (σ j) x) atTop (𝓝 (w₀ x))) ∧
      (∀ j, ∀ᵐ x ∂ν, |w (σ j) x| ≤ H x) := by
  choose N_seq hN_seq using fun j : ℕ ↦ eventually_atTop.mp (htend.eventually
    (gt_mem_nhds (ENNReal.pow_pos (by norm_num) j : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ j)))
  let σ : ℕ → ℕ := fun j ↦ Nat.rec (N_seq 0) (fun k prev ↦ max (prev + 1) (N_seq (k + 1))) j
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let f : ℕ → α → ℝ := fun m x ↦ ∑ j ∈ Finset.range m, |w (σ j) x - w₀ x|
  have htsum : ∑' j : ℕ, ((1 / 2 : ℝ≥0∞) ^ j) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric, show (1 - (1 / 2 : ℝ≥0∞))⁻¹ = 2 by norm_num]
    exact ENNReal.ofNat_ne_top
  obtain ⟨g, hg_sm, hlim, htail⟩ := TauCeti.exists_eLpNorm_edist_le_tsum (f := f) hq1
    (fun m ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((hw (σ j)).sub hw₀.aestronglyMeasurable).norm) htsum fun m ↦ by
    have heq : (fun x ↦ edist (f m x) (f (m + 1) x)) = fun x ↦ ‖(w (σ m) - w₀) x‖ₑ := by
      ext x; dsimp [f]; rw [Finset.sum_range_succ, edist_dist, Real.dist_eq, sub_add_cancel_left,
        abs_neg, abs_of_nonneg (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    rw [heq, eLpNorm_eNorm _ ((hw (σ m)).sub hw₀.aestronglyMeasurable)]
    exact (hN_seq m (σ m) (by
      cases m with | zero => exact le_rfl | succ _ => exact le_max_right _ _)).le
  have hg_lp : MemLp g q ν := by
    rw [MemLp]; have h0 := htail 0
    rw [show (fun x ↦ edist (f 0 x) (g x)) = fun x ↦ ‖g x‖ₑ from funext fun x ↦ by
      simp [f, edist_dist, ← Real.norm_eq_abs, ofReal_norm],
      eLpNorm_eNorm _ hg_sm.aestronglyMeasurable] at h0
    exact lt_of_le_of_lt h0 (by simpa only [zero_add] using htsum.lt_top)
  refine ⟨σ, fun x ↦ |w₀ x| + |g x|, hσ_mono, hw₀.norm.add hg_lp.norm, ?_, fun j ↦ ?_⟩
  · filter_upwards [hlim] with x hx
    have hdiff := (hx.comp (tendsto_add_atTop_nat 1)).sub hx; rw [sub_self] at hdiff
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      simpa only [Real.norm_eq_abs] using hdiff.congr fun j ↦ by
        dsimp [f]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  · filter_upwards [hlim] with x hx
    have hmono : Monotone (fun m ↦ f m x) := monotone_nat_of_le_succ fun m ↦ by
      dsimp [f]; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (abs_nonneg _)
    have hle_g := ge_of_tendsto hx (eventually_atTop.mpr ⟨j + 1, fun _ hm ↦ hmono hm⟩)
    have hterm := Finset.single_le_sum (f := fun k ↦ |w (σ k) x - w₀ x|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))
    have htri : |w (σ j) x| ≤ |w₀ x| + |w (σ j) x - w₀ x| := by
      simpa only [add_sub_cancel] using abs_add_le (w₀ x) (w (σ j) x - w₀ x)
    linarith [le_abs_self (g x)]

private theorem integrable_posPart_pot_abs_mul {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {S : Set (RN N)} (hS : MeasurableSet S) (u v : WeightedD12 N V hV) :
    IntegrableOn (fun x ↦ max (V x) 0 * |u.val x| * |v.val x|) S volume ∧
      ∫ x in S, max (V x) 0 * |u.val x| * |v.val x| ≤
        Real.sqrt (∫ x in S, max (V x) 0 * (u.val x) ^ 2) * ‖v‖ := by
  let f₁ : RN N → ℝ := fun x ↦ Real.sqrt (max (V x) 0) * |u.val x|
  let f₂ : RN N → ℝ := fun x ↦ Real.sqrt (max (V x) 0) * |v.val x|
  have hm_sqrt : AEStronglyMeasurable (fun x ↦ Real.sqrt (max (V x) 0)) volume :=
    (Real.continuous_sqrt.comp (hV.continuous.max continuous_const)).aestronglyMeasurable
  have hmk : ∀ w : WeightedD12 N V hV,
      MemLp (fun x ↦ Real.sqrt (max (V x) 0) * |w.val x|) 2 volume :=
    fun w ↦ (memLp_two_iff_integrable_sq (hm_sqrt.mul w.memLp_val.aestronglyMeasurable.norm)).mpr
      (w.integrable_posPart_pot_sq.congr (.of_forall fun x ↦ by
        dsimp; rw [mul_pow, Real.sq_sqrt (le_max_right _ _), sq_abs]))
  have hprod : (fun x ↦ max (V x) 0 * |u.val x| * |v.val x|) = fun x ↦ f₁ x * f₂ x := funext
    fun x ↦ by dsimp [f₁, f₂]; rw [show Real.sqrt (max (V x) 0) * |u.val x| *
      (Real.sqrt (max (V x) 0) * |v.val x|) = (Real.sqrt (max (V x) 0)) ^ 2 * |u.val x| *
        |v.val x| by ring, Real.sq_sqrt (le_max_right _ _)]
  refine ⟨by rw [hprod]; exact ((hmk u).integrable_mul (hmk v)).integrableOn, ?_⟩
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((hmk u).mono_measure (Measure.restrict_le_self (s := S)))
    ((hmk v).mono_measure (Measure.restrict_le_self (s := S)))
  have hsq : ∀ w : WeightedD12 N V hV, ∫ x in S, (Real.sqrt (max (V x) 0) * |w.val x|) ^ 2 =
      ∫ x in S, max (V x) 0 * (w.val x) ^ 2 := fun w ↦ setIntegral_congr_fun hS fun x _ ↦ by
    rw [mul_pow, Real.sq_sqrt (le_max_right _ _), sq_abs]
  rw [hsq u, hsq v] at hcs
  have hnn₁ : 0 ≤ ∫ x in S, max (V x) 0 * (u.val x) ^ 2 :=
    setIntegral_nonneg hS fun _ _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _)
  rw [hprod]; refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))
  rw [mul_pow, Real.sq_sqrt hnn₁]
  exact hcs.trans (mul_le_mul_of_nonneg_left (setIntegral_posPart_pot_sq_le S v) hnn₁)

private theorem setIntegral_ext_nonlin_mul_le {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p r : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p)
    (hr : R ≤ r) (u u₀ v : WeightedD12 N V hV) :
    IntegrableOn (fun x ↦ g x (u.val x) * v.val x) (closedBall 0 r)ᶜ volume ∧
      ∫ x in (closedBall 0 r)ᶜ, |g x (u.val x) * v.val x| ≤ (1 / k) *
        (‖u - u₀‖ + Real.sqrt (∫ x in (closedBall 0 r)ᶜ, max (V x) 0 * (u₀.val x) ^ 2)) * ‖v‖ := by
  let S : Set (RN N) := (closedBall 0 r)ᶜ
  have hBr : MeasurableSet (closedBall (0 : RN N) r) := measurableSet_closedBall
  have hS : MeasurableSet S := hBr.compl
  obtain ⟨hcs1_int, hcs1_bd⟩ := integrable_posPart_pot_abs_mul hS (u - u₀) v
  obtain ⟨hcs2_int, hcs2_bd⟩ := integrable_posPart_pot_abs_mul hS u₀ v
  have hk_nn : 0 ≤ 1 / k := (one_div_pos.mpr hg.k_pos).le
  have hdom : IntegrableOn (fun x ↦ (1 / k) * (max (V x) 0 * |(u - u₀).val x| * |v.val x|) +
      (1 / k) * (max (V x) 0 * |u₀.val x| * |v.val x|)) S volume :=
    (hcs1_int.const_mul (1 / k)).add (hcs2_int.const_mul (1 / k))
  have hpt : ∀ᵐ x ∂volume.restrict S, |g x (u.val x) * v.val x| ≤
      (1 / k) * (max (V x) 0 * |(u - u₀).val x| * |v.val x|) +
        (1 / k) * (max (V x) 0 * |u₀.val x| * |v.val x|) := by
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (WeightedD12.val_sub_ae u u₀)]
      with x hx hsub
    have hxR : R < ‖x‖ := lt_of_le_of_lt hr
      (not_le.mp (by simpa only [S, mem_compl_iff, mem_closedBall_zero_iff] using hx))
    have hVx := hg.pot_nonneg x hxR; rw [abs_mul, max_eq_left hVx]
    have hu_abs : |u.val x| ≤ |(u - u₀).val x| + |u₀.val x| := by
      rw [show u.val x = (u - u₀).val x + u₀.val x by linarith [hsub] ]; exact abs_add_le _ _
    exact (mul_le_mul_of_nonneg_right ((hg.ext_bound x hxR _).trans
      (mul_le_mul_of_nonneg_left hu_abs (mul_nonneg hk_nn hVx))) (abs_nonneg _)).trans_eq (by ring)
  have hmeas := ((aestronglyMeasurable_carath_comp hg.carath u.memLp_val.aestronglyMeasurable).mul
    v.memLp_val.aestronglyMeasurable).mono_measure (Measure.restrict_le_self (s := S))
  have hint : IntegrableOn (fun x ↦ g x (u.val x) * v.val x) S volume := hdom.mono' hmeas
    (by filter_upwards [hpt] with x hx; simpa only [Real.norm_eq_abs] using hx)
  refine ⟨hint, ?_⟩
  have h1 := (integral_mono_ae hint.abs hdom hpt).trans_eq (by
    rw [integral_add (hcs1_int.const_mul _) (hcs2_int.const_mul _),
      integral_const_mul, integral_const_mul])
  have hsqrt : Real.sqrt (∫ x in S, max (V x) 0 * ((u - u₀).val x) ^ 2) ≤ ‖u - u₀‖ :=
    (Real.sqrt_le_sqrt (setIntegral_posPart_pot_sq_le S (u - u₀))).trans_eq
      (Real.sqrt_sq (norm_nonneg _))
  exact (h1.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hcs1_bd.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg v))) hk_nn)
    (mul_le_mul_of_nonneg_left hcs2_bd hk_nn))).trans_eq (by ring)

private theorem integrable_primitive_comp {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p)
    (u : WeightedD12 N V hV) : Integrable (fun x ↦ primitive g x (u.val x)) volume := by
  let B : Set (RN N) := closedBall 0 R; have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hmeas := aestronglyMeasurable_carath_comp (isCaratheodory_primitive hg.carath)
    u.memLp_val.aestronglyMeasurable
  have hint_in : IntegrableOn (fun x ↦ primitive g x (u.val x)) B volume := by
    have hp_int : Integrable (fun x ↦ |u.val x| ^ p) (volume.restrict B) := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith [hg.two_lt_p] : 0 ≤ p)]
        using (memLp_val_restrict_of_isCompact (isCompact_closedBall 0 R) p hg.p_lt_star.le u)
          |>.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith [hg.two_lt_p])).ne'
            ENNReal.ofReal_ne_top
    refine ((hp_int.const_mul a₁).add ((integrableOn_abs_val_of_isCompact
      (isCompact_closedBall 0 R) u).const_mul a₂)).mono'
      (hmeas.mono_measure Measure.restrict_le_self) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]; exact abs_primitive_le_subcrit hg x (u.val x))
  have hint_out : IntegrableOn (fun x ↦ primitive g x (u.val x)) Bᶜ volume := by
    refine ((u.integrable_posPart_pot_sq.const_mul (1 / k)).integrableOn).mono'
      (hmeas.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem hB_meas.compl] with x hx
    simpa only [Real.norm_eq_abs, mul_assoc] using
      abs_primitive_le_ext hg (by simpa [B, mem_closedBall_zero_iff] using hx) (u.val x)
  rw [← integrableOn_univ, ← union_compl_self B]; exact hint_in.union hint_out

private def nonlinBoundConst {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V} (R k a₁ a₂ p : ℝ)
    (u : WeightedD12 N V hV) : ℝ :=
  let B : Set (RN N) := closedBall 0 R
  a₁ * (eLpNorm (fun x ↦ |u.val x| ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
    (volume.restrict B)).toReal * ((volume.real B) ^ (1 / p - 1 / TauCeti.sobolevConjugate N 2) *
      ‖WeightedD12.toL2StarL (hV := hV)‖) +
    a₂ * ((volume.real B) ^ (1 / 1 - 1 / TauCeti.sobolevConjugate N 2) *
      ‖WeightedD12.toL2StarL (hV := hV)‖) + (1 / k) * ‖u‖

private theorem integrable_nonlin_mul_and_bound {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p)
    (u v : WeightedD12 N V hV) :
    Integrable (fun x ↦ g x (u.val x) * v.val x) volume ∧
      |∫ x, g x (u.val x) * v.val x| ≤ nonlinBoundConst R k a₁ a₂ p u * ‖v‖ := by
  let B : Set (RN N) := closedBall 0 R; have hB_meas : MeasurableSet B := measurableSet_closedBall
  obtain ⟨hint_in, hbd_in⟩ := setIntegral_subcrit_mul_le hg (isCompact_closedBall 0 R) hB_meas u v
  obtain ⟨hint_out, hbd_out⟩ := setIntegral_ext_nonlin_mul_le hg le_rfl u 0 v
  have hint : Integrable (fun x ↦ g x (u.val x) * v.val x) volume := by
    rw [← integrableOn_univ, ← union_compl_self B]; exact hint_in.union hint_out
  refine ⟨hint, ?_⟩; rw [← integral_add_compl hB_meas hint]
  have hin_le : |∫ x in B, g x (u.val x) * v.val x| ≤
      (nonlinBoundConst R k a₁ a₂ p u - (1 / k) * ‖u‖) * ‖v‖ := by
    have hvp := eLpNorm_val_restrict_toReal_le (isCompact_closedBall 0 R) p
      (by linarith [hg.two_lt_p]) hg.p_lt_star.le v
    have hv1 := eLpNorm_val_restrict_toReal_le (isCompact_closedBall 0 R) 1 le_rfl
      (by linarith [two_lt_sobolevConjugate_two hV.dim_ge]) v
    rw [ENNReal.ofReal_one] at hv1
    exact ((abs_integral_le_integral_abs.trans hbd_in).trans (add_le_add
      (mul_le_mul_of_nonneg_left hvp (mul_nonneg hg.a₁_pos.le ENNReal.toReal_nonneg))
      (mul_le_mul_of_nonneg_left hv1 hg.a₂_nonneg))).trans_eq (by dsimp [nonlinBoundConst, B]; ring)
  have h0_int : ∫ x in Bᶜ, max (V x) 0 * ((0 : WeightedD12 N V hV).val x) ^ 2 = 0 :=
    integral_eq_zero_of_ae (ae_restrict_of_ae (by
      filter_upwards [WeightedD12.val_zero_ae (hV := hV)] with x hx; simp [hx]))
  rw [sub_zero, h0_int, Real.sqrt_zero, add_zero] at hbd_out
  exact (abs_add_le _ _).trans ((add_le_add hin_le
    (abs_integral_le_integral_abs.trans hbd_out)).trans_eq (by ring))

private def auxNonlinearDeriv {N : ℕ} (V : RN N → ℝ) (hV : IsAdmissiblePot N V)
    (g : RN N → ℝ → ℝ) {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p)
    (u : WeightedD12 N V hV) : WeightedD12 N V hV →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x, g x (u.val x) * v.val x
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (integrable_nonlin_mul_and_bound hg u v₁).1
          (integrable_nonlin_mul_and_bound hg u v₂).1]; refine integral_congr_ae ?_
        filter_upwards [WeightedD12.val_add_ae v₁ v₂] with x hx; rw [hx, mul_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [WeightedD12.val_smul_ae c v] with x hx; rw [hx]; ring }
    (nonlinBoundConst R k a₁ a₂ p u)
    (fun v ↦ by rw [Real.norm_eq_abs]; exact (integrable_nonlin_mul_and_bound hg u v).2)

private theorem auxNonlinearDeriv_apply {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p)
    (u v : WeightedD12 N V hV) :
    auxNonlinearDeriv V hV g hg u v = ∫ x, g x (u.val x) * v.val x := by rfl

private theorem tendsto_tail_posPart_pot_sq {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    (u : WeightedD12 N V hV) :
    Tendsto (fun m : ℕ ↦ ∫ x in {x : RN N | (m : ℝ) < ‖x‖}, max (V x) 0 * (u.val x) ^ 2)
      atTop (𝓝 0) := by
  have hm : ∀ m : ℕ, MeasurableSet {x : RN N | (m : ℝ) < ‖x‖} := fun _ ↦
    (isOpen_lt continuous_const continuous_norm).measurableSet
  simp_rw [show ∀ m : ℕ, ∫ x in {x : RN N | (m : ℝ) < ‖x‖}, max (V x) 0 * (u.val x) ^ 2 =
    ∫ x, ({x : RN N | (m : ℝ) < ‖x‖}.indicator (fun y ↦ max (V y) 0 * (u.val y) ^ 2)) x
    from fun m ↦ (integral_indicator (hm m)).symm]
  have ht := tendsto_integral_of_dominated_convergence (fun x ↦ max (V x) 0 * (u.val x) ^ 2)
    (fun m ↦ u.integrable_posPart_pot_sq.aestronglyMeasurable.indicator (hm m))
    u.integrable_posPart_pot_sq
    (fun m ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; by_cases hx : (m : ℝ) < ‖x‖
      · rw [indicator_of_mem hx, abs_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
      · rw [indicator_of_notMem hx, abs_zero]; exact mul_nonneg (le_max_right _ _) (sq_nonneg _))
    (.of_forall fun x ↦ by
      obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with m hm
      exact (indicator_of_notMem (not_lt.mpr (hM.le.trans (Nat.cast_le.mpr hm))) _).symm)
  rwa [integral_zero] at ht

private theorem exists_radius_tail_lt {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    (u₀ : WeightedD12 N V hV) (R : ℝ) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    ∃ r > R, c * Real.sqrt (∫ x in (closedBall 0 r)ᶜ, max (V x) 0 * (u₀.val x) ^ 2) < η := by
  have ht : Tendsto (fun m : ℕ ↦ c * Real.sqrt
      (∫ x in {x : RN N | (m : ℝ) < ‖x‖}, max (V x) 0 * (u₀.val x) ^ 2)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp (tendsto_tail_posPart_pot_sq u₀)).const_mul c
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))
  refine ⟨max (R + 1) (m₀ : ℝ), lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  have hsub : (closedBall (0 : RN N) (max (R + 1) (m₀ : ℝ)))ᶜ ⊆ {x : RN N | (m₀ : ℝ) < ‖x‖} :=
    fun x hx ↦ lt_of_le_of_lt (le_max_right _ _)
      (not_le.mp (by simpa only [mem_compl_iff, mem_closedBall_zero_iff] using hx))
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (setIntegral_mono_set u₀.integrable_posPart_pot_sq.integrableOn
      (.of_forall fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _)) hsub.eventuallySubset))
    hc).trans_lt (hm₀ m₀ le_rfl)

private theorem continuous_auxNonlinearDeriv {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p) :
    Continuous (auxNonlinearDeriv V hV g hg) := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  let L := auxNonlinearDeriv V hV g hg
  rw [continuous_iff_seqContinuous]; intro u u₀ hu
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  simp only [not_forall, not_exists, not_lt] at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  choose σ₁ hσ₁ using fun j : ℕ ↦ hfreq j
  let idx₁ : ℕ → ℕ := fun j ↦ Nat.rec (σ₁ 0) (fun _ prev ↦ σ₁ (prev + 1)) j
  have hidx₁_mono : StrictMono idx₁ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hσ₁ (idx₁ m + 1)).1
  have hidx₁_bad : ∀ j, ε₀ ≤ ‖L (u (idx₁ j)) - L u₀‖ := fun j ↦ by
    rw [← dist_eq_norm]
    cases j with | zero => exact (hσ₁ 0).2 | succ m => exact (hσ₁ (idx₁ m + 1)).2
  let u₁ : ℕ → WeightedD12 N V hV := fun j ↦ u (idx₁ j)
  have hu₁ : Tendsto u₁ atTop (𝓝 u₀) := hu.comp hidx₁_mono.tendsto_atTop
  obtain ⟨r, hr_gt_R, htail_r⟩ :=
    exists_radius_tail_lt u₀ R (div_pos two_pos hg.k_pos).le (by positivity : 0 < ε₀ / 4)
  let B_r : Set (RN N) := closedBall 0 r
  have hBr_meas : MeasurableSet B_r := measurableSet_closedBall
  have hBr_cpt : IsCompact B_r := isCompact_closedBall 0 r
  let _ : IsFiniteMeasure (volume.restrict B_r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBr_cpt.measure_lt_top⟩
  let C_Br_p : ℝ := (volume.real B_r) ^ (1 / p - 1 / TauCeti.sobolevConjugate N 2) *
    ‖WeightedD12.toL2StarL (hV := hV)‖
  have hu₁_lp : Tendsto (fun j ↦ eLpNorm ((u₁ j).val - u₀.val) (ENNReal.ofReal p)
      (volume.restrict B_r)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa only [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hu₁).const_mul C_Br_p)) (fun _ ↦ zero_le) fun j ↦ ?_
    have hcongr : eLpNorm ((u₁ j).val - u₀.val) (ENNReal.ofReal p) (volume.restrict B_r) =
        eLpNorm (u₁ j - u₀).val (ENNReal.ofReal p) (volume.restrict B_r) :=
      eLpNorm_congr_ae (ae_restrict_of_ae (by
        filter_upwards [WeightedD12.val_sub_ae (u₁ j) u₀] with x hx; rw [Pi.sub_apply, ← hx]))
    rw [hcongr, ← ENNReal.ofReal_toReal
      (memLp_val_restrict_of_isCompact hBr_cpt p hg.p_lt_star.le (u₁ j - u₀)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [C_Br_p, mul_assoc] using eLpNorm_val_restrict_toReal_le hBr_cpt p
        (by linarith [hg.two_lt_p]) hg.p_lt_star.le (u₁ j - u₀))
  obtain ⟨σ₂, H, hσ₂, hH_lp, hae_lim, hae_dom⟩ := exists_dominated_subseq_of_tendsto_eLpNorm
    (ENNReal.one_le_ofReal.mpr (by linarith [hg.two_lt_p]))
    (fun j ↦
      (memLp_val_restrict_of_isCompact hBr_cpt p hg.p_lt_star.le (u₁ j)).aestronglyMeasurable)
    (memLp_val_restrict_of_isCompact hBr_cpt p hg.p_lt_star.le u₀) hu₁_lp
  let w : ℕ → WeightedD12 N V hV := fun j ↦ u₁ (σ₂ j)
  let q_conj : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  have hdom_g : MemLp (fun x ↦ a₁ * |H x| ^ (p - 1) + a₁ * |u₀.val x| ^ (p - 1) + 2 * a₂)
      q_conj (volume.restrict B_r) :=
    (((memLp_abs_rpow_conj hg.two_lt_p hH_lp).const_mul a₁).add
      ((memLp_abs_rpow_conj hg.two_lt_p (memLp_val_restrict_of_isCompact hBr_cpt p
        hg.p_lt_star.le u₀)).const_mul a₁)).add (memLp_const (2 * a₂))
  have hg_dom_ae : ∀ j, ∀ᵐ x ∂volume.restrict B_r, |g x ((w j).val x) - g x (u₀.val x)| ≤
      a₁ * |H x| ^ (p - 1) + a₁ * |u₀.val x| ^ (p - 1) + 2 * a₂ := fun j ↦
    (hae_dom j).mono fun x hx ↦ by
      have hpow := Real.rpow_le_rpow (abs_nonneg _) (hx.trans (le_abs_self _))
        (by linarith [hg.two_lt_p] : 0 ≤ p - 1)
      nlinarith [abs_sub (g x ((w j).val x)) (g x (u₀.val x)), hg.subcrit x ((w j).val x),
        hg.subcrit x (u₀.val x), hg.a₁_pos]
  have hg_lp_tend : Tendsto (fun j ↦ eLpNorm
      ((fun x ↦ g x ((w j).val x)) - fun x ↦ g x (u₀.val x)) q_conj (volume.restrict B_r))
      atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofReal_ne_top
      (.of_forall fun j ↦ (aestronglyMeasurable_carath_comp hg.carath
        (w j).memLp_val.aestronglyMeasurable).mono_measure Measure.restrict_le_self)
      hdom_g (.of_forall fun j ↦ by
        filter_upwards [hg_dom_ae j] with x hx
        rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs,
          Real.norm_of_nonneg ((abs_nonneg _).trans hx)]
        exact ENNReal.ofReal_le_ofReal hx)
      (hae_lim.mono fun x hx ↦ (hg.carath.2 x).continuousAt.tendsto.comp hx)
  have hop_bound : ∀ j : ℕ, ‖L (w j) - L u₀‖ ≤
      C_Br_p * (eLpNorm ((fun x ↦ g x ((w j).val x)) - fun x ↦ g x (u₀.val x)) q_conj
        (volume.restrict B_r)).toReal + (1 / k) * ‖w j - u₀‖ +
        (2 / k) * Real.sqrt (∫ x in B_rᶜ, max (V x) 0 * (u₀.val x) ^ 2) := fun j ↦ by
    have hC_nn : 0 ≤ C_Br_p := mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (norm_nonneg _)
    have hk_nn : 0 ≤ 1 / k := (one_div_pos.mpr hg.k_pos).le
    have hk2_nn : 0 ≤ 2 / k := (div_pos two_pos hg.k_pos).le
    refine (L (w j) - L u₀).opNorm_le_bound (by positivity) fun v ↦ ?_
    have hint1 := (integrable_nonlin_mul_and_bound hg (w j) v).1
    have hint2 := (integrable_nonlin_mul_and_bound hg u₀ v).1
    have hint_diff : Integrable (fun x ↦ g x ((w j).val x) * v.val x - g x (u₀.val x) * v.val x)
        volume := hint1.sub hint2
    rw [sub_apply, auxNonlinearDeriv_apply, auxNonlinearDeriv_apply, ← integral_sub hint1 hint2,
      Real.norm_eq_abs, ← integral_add_compl hBr_meas hint_diff]
    have hgw_lp : MemLp (fun x ↦ g x ((w j).val x) - g x (u₀.val x)) q_conj (volume.restrict B_r) :=
      hdom_g.mono' (((aestronglyMeasurable_carath_comp hg.carath
        (w j).memLp_val.aestronglyMeasurable).sub (aestronglyMeasurable_carath_comp hg.carath
          u₀.memLp_val.aestronglyMeasurable)).mono_measure Measure.restrict_le_self)
        (by filter_upwards [hg_dom_ae j] with x hx; rwa [Real.norm_eq_abs])
    obtain ⟨_, hhold_in⟩ := setIntegral_mul_le_eLpNorm hg.two_lt_p hgw_lp
      (memLp_val_restrict_of_isCompact hBr_cpt p hg.p_lt_star.le v)
    have hin_le : |∫ x in B_r, (g x ((w j).val x) * v.val x - g x (u₀.val x) * v.val x)| ≤
        C_Br_p * (eLpNorm ((fun x ↦ g x ((w j).val x)) - fun x ↦ g x (u₀.val x)) q_conj
          (volume.restrict B_r)).toReal * ‖v‖ :=
      (((abs_integral_le_integral_abs.trans_eq (setIntegral_congr_fun hBr_meas fun x _ ↦ by
          rw [← sub_mul]))
        |>.trans hhold_in).trans (mul_le_mul_of_nonneg_left
          (eLpNorm_val_restrict_toReal_le hBr_cpt p (by linarith [hg.two_lt_p]) hg.p_lt_star.le v)
          ENNReal.toReal_nonneg)).trans_eq (by
            change (eLpNorm ((fun x ↦ g x ((w j).val x)) - fun x ↦ g x (u₀.val x)) q_conj
              (volume.restrict B_r)).toReal * (C_Br_p * ‖v‖) = _; ring)
    obtain ⟨hout1_int, hout1⟩ := setIntegral_ext_nonlin_mul_le hg hr_gt_R.le (w j) u₀ v
    obtain ⟨hout2_int, hout2⟩ := setIntegral_ext_nonlin_mul_le hg hr_gt_R.le u₀ u₀ v
    rw [sub_self, norm_zero, zero_add] at hout2
    have hout_le : |∫ x in B_rᶜ, (g x ((w j).val x) * v.val x - g x (u₀.val x) * v.val x)| ≤
        ((1 / k) * ‖w j - u₀‖ +
          (2 / k) * Real.sqrt (∫ x in B_rᶜ, max (V x) 0 * (u₀.val x) ^ 2)) * ‖v‖ := by
      rw [integral_sub hout1_int hout2_int]
      exact ((abs_sub _ _).trans (add_le_add (abs_integral_le_integral_abs.trans hout1)
        (abs_integral_le_integral_abs.trans hout2))).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add hin_le hout_le).trans_eq (by ring))
  have ht1 : Tendsto (fun j ↦ C_Br_p * (eLpNorm ((fun x ↦ g x ((w j).val x)) -
      fun x ↦ g x (u₀.val x)) q_conj (volume.restrict B_r)).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg_lp_tend).const_mul C_Br_p
  have ht2 : Tendsto (fun j ↦ (1 / k) * ‖w j - u₀‖) atTop (𝓝 0) := by
    simpa using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hu₁.comp hσ₂.tendsto_atTop)).const_mul (1 / k)
  obtain ⟨J₁, hJ₁⟩ :=
    eventually_atTop.mp (ht1.eventually (gt_mem_nhds (by positivity : 0 < ε₀ / 4)))
  obtain ⟨J₂, hJ₂⟩ :=
    eventually_atTop.mp (ht2.eventually (gt_mem_nhds (by positivity : 0 < ε₀ / 4)))
  have hlt1 := hJ₁ (max J₁ J₂) (le_max_left _ _); have hlt2 := hJ₂ (max J₁ J₂) (le_max_right _ _)
  have hbad := hidx₁_bad (σ₂ (max J₁ J₂)); have hgood := hop_bound (max J₁ J₂)
  dsimp [w, u₁] at hgood hlt1 hlt2; linarith

private theorem exists_mvt_auxPot {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p)
    (u h : WeightedD12 N V hV) :
    ∃ τ ∈ Ioo (0 : ℝ) 1,
      (∫ x, primitive g x ((u + h).val x)) - (∫ x, primitive g x (u.val x)) =
        auxNonlinearDeriv V hV g hg (u + τ • h) h := by
  let F : ℝ → RN N → ℝ := fun t x ↦ primitive g x (u.val x + t * h.val x)
  let F' : ℝ → RN N → ℝ := fun t x ↦ g x (u.val x + t * h.val x) * h.val x
  let ψ : ℝ → ℝ := fun t ↦ ∫ x, F t x
  have hψ_eq : ∀ t : ℝ, ψ t = ∫ x, primitive g x ((u + t • h).val x) := fun t ↦
    integral_congr_ae (by
      filter_upwards [WeightedD12.val_add_ae u (t • h), WeightedD12.val_smul_ae t h] with x ha hs
      dsimp [F]; rw [ha, hs])
  let B : Set (RN N) := closedBall 0 R; have hB_meas : MeasurableSet B := measurableSet_closedBall
  let dom_fn : RN N → ℝ := fun x ↦ |u.val x| + 2 * |h.val x|
  have hdom_in : IntegrableOn
      (fun x ↦ a₁ * (|dom_fn x| ^ (p - 1) * |h.val x|) + a₂ * |h.val x|) B volume := by
    have hh_p := memLp_val_restrict_of_isCompact (isCompact_closedBall 0 R) p hg.p_lt_star.le h
    have hdom_conj := memLp_abs_rpow_conj hg.two_lt_p ((memLp_val_restrict_of_isCompact
      (isCompact_closedBall 0 R) p hg.p_lt_star.le u).norm.add (hh_p.norm.const_mul 2))
    exact ((setIntegral_mul_le_eLpNorm hg.two_lt_p hdom_conj (by simpa only [Real.norm_eq_abs]
      using hh_p.norm)).1.const_mul a₁).add
      ((integrableOn_abs_val_of_isCompact (isCompact_closedBall 0 R) h).const_mul a₂)
  let bound : RN N → ℝ := fun x ↦
    B.indicator (fun y ↦ a₁ * (|dom_fn y| ^ (p - 1) * |h.val y|) + a₂ * |h.val y|) x +
    Bᶜ.indicator (fun y ↦ (1 / k) * (max (V y) 0 * |u.val y| * |h.val y|) +
      (2 / k) * (max (V y) 0 * |h.val y| * |h.val y|)) x
  have hbound_int : Integrable bound volume :=
    ((integrable_indicator_iff hB_meas).mpr hdom_in).add
      ((integrable_indicator_iff hB_meas.compl).mpr
        (((integrable_posPart_pot_abs_mul hB_meas.compl u h).1.const_mul _).add
          ((integrable_posPart_pot_abs_mul hB_meas.compl h h).1.const_mul _)))
  have h_diff : ∀ (x : RN N) (t : ℝ), HasDerivAt (fun s ↦ F s x) (F' t x) t := fun x t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ u.val x + s * h.val x) (h.val x) t := by
      simpa only [one_mul, zero_add] using
        ((hasDerivAt_id' t).mul_const (h.val x)).const_add (u.val x)
    exact (hasDerivAt_primitive (hg.carath.2 x) (u.val x + t * h.val x)).comp t hlin
  have hψ_deriv : ∀ t₀ ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (∫ x, F' t₀ x) t₀ := fun t₀ ht₀ ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ zero_lt_one)
      (.of_forall fun t ↦ aestronglyMeasurable_carath_comp (isCaratheodory_primitive hg.carath)
        (u.memLp_val.aestronglyMeasurable.add (h.memLp_val.aestronglyMeasurable.const_mul t)))
      ((integrable_primitive_comp hg (u + t₀ • h)).congr (by
        filter_upwards [WeightedD12.val_add_ae u (t₀ • h), WeightedD12.val_smul_ae t₀ h]
          with x ha hs
        dsimp [F]; rw [ha, hs]))
      ((aestronglyMeasurable_carath_comp hg.carath (u.memLp_val.aestronglyMeasurable.add
        (h.memLp_val.aestronglyMeasurable.const_mul t₀))).mul h.memLp_val.aestronglyMeasurable)
      (.of_forall fun x t ht ↦ by
        rcases abs_lt.mp (by simpa only [Real.dist_eq] using mem_ball.mp ht) with ⟨hlo, hhi⟩
        have ht_abs : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
        have hut_le : |u.val x + t * h.val x| ≤ dom_fn x := (abs_add_le _ _).trans
          ((by rw [abs_mul] : _ = |u.val x| + |t| * |h.val x|).le.trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _))))
        rw [Real.norm_eq_abs]; dsimp [F', bound]; rw [abs_mul]
        by_cases hxB : x ∈ B
        · rw [indicator_of_mem hxB, indicator_of_notMem (notMem_compl_iff.mpr hxB), add_zero]
          exact (mul_le_mul_of_nonneg_right ((hg.subcrit x _).trans (add_le_add
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hut_le.trans
              (le_abs_self _)) (by linarith [hg.two_lt_p])) hg.a₁_pos.le) le_rfl))
            (abs_nonneg _)).trans_eq (by ring)
        · rw [indicator_of_notMem hxB, indicator_of_mem (mem_compl hxB), zero_add]
          have hxR : R < ‖x‖ := by simpa [B, mem_closedBall_zero_iff] using hxB
          have hVx := hg.pot_nonneg x hxR; rw [max_eq_left hVx]
          exact (mul_le_mul_of_nonneg_right ((hg.ext_bound x hxR _).trans
            (mul_le_mul_of_nonneg_left hut_le (mul_nonneg (one_div_pos.mpr hg.k_pos).le hVx)))
            (abs_nonneg _)).trans_eq (by ring))
      hbound_int (.of_forall fun x t _ ↦ h_diff x t)).2
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun t ↦ ∫ x, F' t x) zero_lt_one
    (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ_deriv t (Ioo_subset_Icc_self ht))
  rw [sub_zero, div_one] at hslope
  have hψ1 : ψ 1 = ∫ x, primitive g x ((u + h).val x) := by simpa only [one_smul] using hψ_eq 1
  have hψ0 : ψ 0 = ∫ x, primitive g x (u.val x) := by simpa only [zero_smul, add_zero] using hψ_eq 0
  have hF'τ : ∫ x, F' τ x = auxNonlinearDeriv V hV g hg (u + τ • h) h := by
    rw [auxNonlinearDeriv_apply]; refine integral_congr_ae ?_
    filter_upwards [WeightedD12.val_add_ae u (τ • h), WeightedD12.val_smul_ae τ h] with x ha hs
    dsimp [F']; rw [ha, hs]
  exact ⟨τ, hτ, by linarith⟩

private theorem hasFDerivAt_auxPot {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p)
    (u : WeightedD12 N V hV) :
    HasFDerivAt (fun w : WeightedD12 N V hV ↦ ∫ x, primitive g x (w.val x))
      (auxNonlinearDeriv V hV g hg u) u := by
  let L := auxNonlinearDeriv V hV g hg
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (continuous_auxNonlinearDeriv hV hg).continuousAt c hc
  filter_upwards [Metric.ball_mem_nhds (0 : WeightedD12 N V hV) hδ_pos] with h hh
  have hh_lt : ‖h‖ < δ := by simpa only [dist_zero_right] using Metric.mem_ball.mp hh
  obtain ⟨τ, hτ, hmvt⟩ := exists_mvt_auxPot hg u h
  rw [show (∫ x, primitive g x ((u + h).val x)) - (∫ x, primitive g x (u.val x)) - L u h =
    (L (u + τ • h) - L u) h by rw [sub_apply]; linarith]
  have hdist : dist (u + τ • h) u < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg h) hτ.2.le).trans_lt hh_lt
  have hlt : ‖L (u + τ • h) - L u‖ < c := by simpa only [dist_eq_norm] using hδ hdist
  exact ((L (u + τ • h) - L u).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg h))

private def auxEnergy {N : ℕ} (V : RN N → ℝ) {hV : IsAdmissiblePot N V} (g : RN N → ℝ → ℝ)
    (u : WeightedD12 N V hV) : ℝ := (1 / 2) * ‖u‖ ^ 2 - ∫ x, primitive g x (u.val x)

private theorem hasFDerivAt_auxEnergy {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p)
    (u : WeightedD12 N V hV) :
    HasFDerivAt (auxEnergy V (hV := hV) g) (innerSL ℝ u - auxNonlinearDeriv V hV g hg u) u := by
  have hquad :
      HasFDerivAt (fun w : WeightedD12 N V hV ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ u) u := by
    convert (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1; ext v; simp
  exact hquad.sub (hasFDerivAt_auxPot hg u)

private theorem contDiff_auxEnergy {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {g : RN N → ℝ → ℝ} {R k a₁ a₂ p : ℝ} (hg : IsPenalizedNonlin N V g R k a₁ a₂ p) :
    ContDiff ℝ 1 (auxEnergy V (hV := hV) g) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_auxEnergy hg u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (auxEnergy V (hV := hV) g) =
      fun u ↦ innerSL ℝ u - auxNonlinearDeriv V hV g hg u from
    funext fun u ↦ (hasFDerivAt_auxEnergy hg u).fderiv]
  exact (innerSL ℝ (E := WeightedD12 N V hV)).continuous.sub (continuous_auxNonlinearDeriv hV hg)

private theorem penEnergy_eq_auxEnergy {N : ℕ} (V : RN N → ℝ) (hV : IsAdmissiblePot N V)
    (f : RN N → ℝ → ℝ) (R θ : ℝ) :
    penEnergy V (hV := hV) f R θ = auxEnergy V (hV := hV) (penG V f R (penK θ)) :=
  funext fun _ ↦ by rw [penEnergy_def, auxEnergy, penGPrim_eq_primitive]

private theorem penOddEnergy_eq_auxEnergy {N : ℕ} (V : RN N → ℝ) (hV : IsAdmissiblePot N V)
    (f : RN N → ℝ → ℝ) (R θ : ℝ) :
    penOddEnergy V (hV := hV) f R θ = auxEnergy V (hV := hV) (penGOdd V f R (penK θ)) :=
  funext fun _ ↦ by rw [penOddEnergy_def, auxEnergy, penGOddPrim_eq_primitive]

end AuxNonlinearRegularity

/-- At `u = 0`, the penalized energy `penEnergy` vanishes. -/
@[simp]
theorem penEnergy_zero {N : ℕ} (V : RN N → ℝ) (hV : IsAdmissiblePot N V) (f : RN N → ℝ → ℝ)
    (R θ : ℝ) : penEnergy V (hV := hV) f R θ 0 = 0 := by
  rw [penEnergy_def, norm_zero, sq, mul_zero, mul_zero, zero_sub, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [WeightedD12.val_zero_ae (hV := hV)] with x hx; simp [hx]

/-- Integrability of `x ↦ penGPrim V f R (penK θ) x (u.val x)` on `ℝ^N`. -/
theorem integrable_penGPrim_comp {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf0 : ∀ x, f x 0 = 0) (hf2 : SatisfiesF2 N f a₁ a₂ p) (u : WeightedD12 N V hV) :
    Integrable (fun x ↦ penGPrim V f R (penK θ) x (u.val x)) volume := by
  rw [penGPrim_eq_primitive]
  exact integrable_primitive_comp
    (isPenalizedNonlin_penG hV hR hθ hV_ext hf_cont hf0 hf2) u

/-- Integrability of `x ↦ penG V f R (penK θ) x (u.val x) * v.val x` on `ℝ^N`. -/
theorem integrable_penG_mul {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V} {f : RN N → ℝ → ℝ}
    {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x)
    (hf_cont : Continuous (Function.uncurry f)) (hf0 : ∀ x, f x 0 = 0)
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (u v : WeightedD12 N V hV) :
    Integrable (fun x ↦ penG V f R (penK θ) x (u.val x) * v.val x) volume :=
  (integrable_nonlin_mul_and_bound
    (isPenalizedNonlin_penG hV hR hθ hV_ext hf_cont hf0 hf2) u v).1

/-- **Equation (2.8)**: Fréchet differentiability of `penEnergy V f R θ`. -/
theorem hasFDerivAt_penEnergy {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V} {f : RN N → ℝ → ℝ}
    {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x)
    (hf_cont : Continuous (Function.uncurry f)) (hf0 : ∀ x, f x 0 = 0)
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (u : WeightedD12 N V hV) :
    ∃ L : WeightedD12 N V hV →L[ℝ] ℝ, HasFDerivAt (penEnergy V (hV := hV) f R θ) L u ∧
      ∀ v : WeightedD12 N V hV,
        L v = ⟪u, v⟫_ℝ - ∫ x, penG V f R (penK θ) x (u.val x) * v.val x := by
  have hg := isPenalizedNonlin_penG hV hR hθ hV_ext hf_cont hf0 hf2
  exact ⟨innerSL ℝ u - auxNonlinearDeriv V hV (penG V f R (penK θ)) hg u,
    by rw [penEnergy_eq_auxEnergy V hV]; exact hasFDerivAt_auxEnergy hg u,
    fun v ↦ by simp [auxNonlinearDeriv_apply]⟩

/-- Evaluation formula for `fderiv ℝ (penEnergy V f R θ) u v`. -/
theorem fderiv_penEnergy_apply {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf0 : ∀ x, f x 0 = 0) (hf2 : SatisfiesF2 N f a₁ a₂ p) (u v : WeightedD12 N V hV) :
    fderiv ℝ (penEnergy V f R θ) u v =
      ⟪u, v⟫_ℝ - ∫ x, penG V f R (penK θ) x (u.val x) * v.val x := by
  obtain ⟨L, hL, hL_eq⟩ := hasFDerivAt_penEnergy hR hθ hV_ext hf_cont hf0 hf2 u
  rw [hL.fderiv, hL_eq]

/-- `C^1` smoothness of `penEnergy V f R θ` on `WeightedD12 N V`. -/
theorem contDiff_penEnergy {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V) {f : RN N → ℝ → ℝ}
    {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x)
    (hf_cont : Continuous (Function.uncurry f)) (hf0 : ∀ x, f x 0 = 0)
    (hf2 : SatisfiesF2 N f a₁ a₂ p) : ContDiff ℝ 1 (penEnergy V (hV := hV) f R θ) := by
  rw [penEnergy_eq_auxEnergy V hV]
  exact contDiff_auxEnergy hV (isPenalizedNonlin_penG hV hR hθ hV_ext hf_cont hf0 hf2)

/-- Testing `fderiv ℝ (penEnergy V f R θ) u` against `u.negPart` yields `-‖u.negPart‖ ^ 2`. -/
theorem fderiv_penEnergy_negPart {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf0 : ∀ x, f x 0 = 0) (hf2 : SatisfiesF2 N f a₁ a₂ p) (u : WeightedD12 N V hV) :
    fderiv ℝ (penEnergy V f R θ) u u.negPart = -‖u.negPart‖ ^ 2 := by
  rw [fderiv_penEnergy_apply hR hθ hV_ext hf_cont hf0 hf2 u u.negPart, u.inner_negPart]
  have hint0 : ∫ x, penG V f R (penK θ) x (u.val x) * u.negPart.val x = 0 := by
    refine integral_eq_zero_of_ae ?_; filter_upwards [u.val_negPart_ae] with x hx
    rw [Pi.zero_apply, hx]; rcases le_or_gt (u.val x) 0 with hle | hgt
    · rw [penG_eq_zero_of_nonpos V f R (penK θ) x hle, zero_mul]
    · rw [max_eq_right (neg_nonpos.mpr hgt.le), mul_zero]
  rw [hint0, sub_zero]

/-- Any critical point `u` of `penEnergy V f R θ` is a nonnegative weak solution of `(\ref{AP})`
with `u.negPart = 0`. -/
theorem criticalPoint_penEnergy_isWeakSol {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf0 : ∀ x, f x 0 = 0) (hf2 : SatisfiesF2 N f a₁ a₂ p) {u : WeightedD12 N V hV}
    (hcrit : fderiv ℝ (penEnergy V f R θ) u = 0) :
    IsWeakSol V (penG V f R (penK θ)) u ∧ u.negPart = 0 ∧ (∀ᵐ x, 0 ≤ u.val x) := by
  have hneg0 : u.negPart = 0 := by
    have hn := fderiv_penEnergy_negPart hR hθ hV_ext hf_cont hf0 hf2 u
    rw [hcrit, zero_apply] at hn; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  refine ⟨fun v ↦ ⟨integrable_penG_mul hR hθ hV_ext hf_cont hf0 hf2 u v, by
      have hv := fderiv_penEnergy_apply hR hθ hV_ext hf_cont hf0 hf2 u v
      rw [hcrit, zero_apply] at hv; linarith⟩, hneg0, ?_⟩
  filter_upwards [u.val_negPart_ae, hneg0 ▸ WeightedD12.val_zero_ae (hV := hV)] with x hx h0
  linarith [(le_max_left (-u.val x) 0).trans_eq (hx.symm.trans (by simpa using h0))]

/-- At `u = 0`, the even penalized energy `penOddEnergy` vanishes. -/
@[simp]
theorem penOddEnergy_zero {N : ℕ} (V : RN N → ℝ) (hV : IsAdmissiblePot N V) (f : RN N → ℝ → ℝ)
    (R θ : ℝ) : penOddEnergy V (hV := hV) f R θ 0 = 0 := by
  rw [penOddEnergy_def, norm_zero, sq, mul_zero, mul_zero, zero_sub, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [WeightedD12.val_zero_ae (hV := hV)] with x hx; simp [hx]

/-- Evenness `penOddEnergy V f R θ (-u) = penOddEnergy V f R θ u` under `(f_4)`. -/
theorem penOddEnergy_even {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V} {f : RN N → ℝ → ℝ}
    {R θ : ℝ} (hθ : 2 < θ) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf4 : SatisfiesF4 N f)
    (u : WeightedD12 N V hV) : penOddEnergy V f R θ (-u) = penOddEnergy V f R θ u := by
  rw [penOddEnergy_def, penOddEnergy_def, norm_neg]; congr 1; refine integral_congr_ae ?_
  filter_upwards [WeightedD12.val_neg_ae u] with x hx
  rw [hx, penGOddPrim_even hf4 (penK_pos hθ) (hV_ext x)]

/-- Integrability of `x ↦ penGOddPrim V f R (penK θ) x (u.val x)` on `ℝ^N`. -/
theorem integrable_penGOddPrim_comp {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (u : WeightedD12 N V hV) :
    Integrable (fun x ↦ penGOddPrim V f R (penK θ) x (u.val x)) volume := by
  rw [penGOddPrim_eq_primitive]
  exact integrable_primitive_comp (isPenalizedNonlin_penGOdd hV hR hθ hV_ext hf_cont hf2) u

/-- Integrability of `x ↦ penGOdd V f R (penK θ) x (u.val x) * v.val x` on `ℝ^N`. -/
theorem integrable_penGOdd_mul {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (u v : WeightedD12 N V hV) :
    Integrable (fun x ↦ penGOdd V f R (penK θ) x (u.val x) * v.val x) volume :=
  (integrable_nonlin_mul_and_bound
    (isPenalizedNonlin_penGOdd hV hR hθ hV_ext hf_cont hf2) u v).1

/-- Fréchet differentiability of `penOddEnergy V f R θ` at `u ∈ WeightedD12 N V`. -/
theorem hasFDerivAt_penOddEnergy {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (u : WeightedD12 N V hV) :
    ∃ L : WeightedD12 N V hV →L[ℝ] ℝ, HasFDerivAt (penOddEnergy V (hV := hV) f R θ) L u ∧
      ∀ v : WeightedD12 N V hV,
        L v = ⟪u, v⟫_ℝ - ∫ x, penGOdd V f R (penK θ) x (u.val x) * v.val x := by
  have hg := isPenalizedNonlin_penGOdd hV hR hθ hV_ext hf_cont hf2
  exact ⟨innerSL ℝ u - auxNonlinearDeriv V hV (penGOdd V f R (penK θ)) hg u,
    by rw [penOddEnergy_eq_auxEnergy V hV]; exact hasFDerivAt_auxEnergy hg u,
    fun v ↦ by simp [auxNonlinearDeriv_apply]⟩

/-- Evaluation formula for `fderiv ℝ (penOddEnergy V f R θ) u v`. -/
theorem fderiv_penOddEnergy_apply {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (u v : WeightedD12 N V hV) :
    fderiv ℝ (penOddEnergy V f R θ) u v =
      ⟪u, v⟫_ℝ - ∫ x, penGOdd V f R (penK θ) x (u.val x) * v.val x := by
  obtain ⟨L, hL, hL_eq⟩ := hasFDerivAt_penOddEnergy hR hθ hV_ext hf_cont hf2 u
  rw [hL.fderiv, hL_eq]

/-- `C^1` smoothness of `penOddEnergy V f R θ` on `WeightedD12 N V`. -/
theorem contDiff_penOddEnergy {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V) {f : RN N → ℝ → ℝ}
    {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x)
    (hf_cont : Continuous (Function.uncurry f)) (hf2 : SatisfiesF2 N f a₁ a₂ p) :
    ContDiff ℝ 1 (penOddEnergy V (hV := hV) f R θ) := by
  rw [penOddEnergy_eq_auxEnergy V hV]
  exact contDiff_auxEnergy hV (isPenalizedNonlin_penGOdd hV hR hθ hV_ext hf_cont hf2)

/-- Any critical point `u` of `penOddEnergy V f R θ` is a weak solution of `(\ref{ODDAP})`. -/
theorem criticalPoint_penOddEnergy_isWeakSol {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 N f a₁ a₂ p) {u : WeightedD12 N V hV}
    (hcrit : fderiv ℝ (penOddEnergy V f R θ) u = 0) :
    IsWeakSol V (penGOdd V f R (penK θ)) u := fun v ↦
  ⟨integrable_penGOdd_mul hR hθ hV_ext hf_cont hf2 u v, by
    have hv := fderiv_penOddEnergy_apply hR hθ hV_ext hf_cont hf2 u v
    rw [hcrit, zero_apply] at hv; linarith⟩

/-! ### 2. Mountain Pass geometry, Palais--Smale compactness, and uniform norm bounds -/

/-- Coercivity constant
$K = \frac{(\theta - 2)^2}{4\theta^2}(1 - \alpha\,\mathrm{volBd}^{2/N} / S)$
from `(2.16)`. -/
def arCoercivityK (N : ℕ) (θ α volBd : ℝ) : ℝ :=
  ((θ - 2) ^ 2 / (4 * θ ^ 2)) * (1 - α * volBd ^ ((2 : ℝ) / (N : ℝ)) / bestSobolevConst N)

/-- Unfolding lemma for `Papers.arxiv_2212_13300.arCoercivityK`. -/
theorem arCoercivityK_def (N : ℕ) (θ α volBd : ℝ) :
    arCoercivityK N θ α volBd =
      ((θ - 2) ^ 2 / (4 * θ ^ 2)) *
        (1 - α * volBd ^ ((2 : ℝ) / (N : ℝ)) / bestSobolevConst N) := by rfl

/-- Strict positivity of `arCoercivityK N θ α volBd` when `3 ≤ N`, `2 < θ`, and
`α * volBd ^ (2 / N) < bestSobolevConst N`. -/
theorem arCoercivityK_pos {N : ℕ} (hN : 3 ≤ N) {θ α volBd : ℝ} (hθ : 2 < θ)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) :
    0 < arCoercivityK N θ α volBd := by
  rw [arCoercivityK_def]; have hθ0 : 0 < θ := by linarith
  exact mul_pos (div_pos (sq_pos_of_pos (sub_pos.mpr hθ)) (by positivity))
    (sub_pos.mpr ((div_lt_one (bestSobolevConst_pos hN)).mpr hsmall))

/-- Upper bound `arCoercivityK N θ α volBd ≤ (θ - 2) ^ 2 / (4 * θ ^ 2)` for `0 ≤ α, volBd`. -/
theorem arCoercivityK_le {N : ℕ} {θ α volBd : ℝ} (hα : 0 ≤ α) (hvol : 0 ≤ volBd) :
    arCoercivityK N θ α volBd ≤ (θ - 2) ^ 2 / (4 * θ ^ 2) := by
  rw [arCoercivityK_def]
  have hq : 0 ≤ α * volBd ^ ((2 : ℝ) / (N : ℝ)) / bestSobolevConst N :=
    div_nonneg (mul_nonneg hα (Real.rpow_nonneg hvol _)) (bestSobolevConst_nonneg N)
  exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (by positivity)) (by linarith)

section AuxVariationalGeometry

private theorem volume_real_closedBall_eq_ball {N : ℕ} (hN : 3 ≤ N) (R : ℝ) :
    volume.real (closedBall (0 : RN N) R) = volume.real (ball (0 : RN N) R) := by
  let _ : Nontrivial (RN N) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hμ : volume (closedBall (0 : RN N) R) = volume (ball (0 : RN N) R) := by
    refine le_antisymm ?_ (measure_mono ball_subset_closedBall)
    rw [← Metric.ball_union_sphere]
    exact (measure_union_le _ _).trans_eq
      (by rw [Measure.addHaar_sphere volume (0 : RN N) R, add_zero])
  simp only [measureReal_def, hμ]

private theorem auxEnergy_sphere_barrier {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {f g : RN N → ℝ → ℝ} {R θ q a₁ a₂ p : ℝ} (hθ : 2 < θ)
    (hg : IsPenalizedNonlin N V g R (penK θ) a₁ a₂ p) (hf1 : SatisfiesF1 N f q)
    (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hg_in : ∀ x, ‖x‖ ≤ R → ∀ s, primitive g x s ≤ |primitive f x s|)
    (hg_out : ∀ x, R < ‖x‖ → ∀ s, primitive g x s ≤ (1 / (2 * penK θ)) * V x * s ^ 2) :
    ∃ ρ > 0, ∃ β > 0, ∀ u : WeightedD12 N V hV, ‖u‖ = ρ → β ≤ auxEnergy V g u := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  let s_star : ℝ := TauCeti.sobolevConjugate N 2
  have hs_gt : 2 < s_star := two_lt_sobolevConjugate_two hV.dim_ge
  let B : Set (RN N) := closedBall 0 R; have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_bdd : Bornology.IsBounded B := isBounded_closedBall
  let c₁ : ℝ := (penK θ - 1) / (2 * penK θ)
  have hc₁_pos : 0 < c₁ := penK_sub_one_div_pos (one_lt_penK hθ)
  have hc_pos := hV.coercivityConst_pos
  let M₂ : ℝ := (volume.real B) ^ ((2 : ℝ) / (N : ℝ)) * TauCeti.sharpSobolevConst N 2 ^ 2 *
    (hV.coercivityConst)⁻¹ + 1
  have hM₂_pos : 0 < M₂ := add_pos_of_nonneg_of_pos (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (sq_nonneg _))
    (inv_nonneg.mpr hc_pos.le)) zero_lt_one
  obtain ⟨C_ε, hC_ε, hF_bd⟩ := exists_abs_primitive_le_eps_add_rpow hf1 hf2
    (div_pos hc₁_pos (mul_pos two_pos hM₂_pos))
  let d₃ : ℝ := C_ε * (‖WeightedD12.toL2StarL (hV := hV)‖ ^ s_star + 1)
  have hd₃_pos : 0 < d₃ := mul_pos hC_ε
    (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg _) _) zero_lt_one)
  let ρ : ℝ := (c₁ / (4 * d₃)) ^ (1 / (s_star - 2))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (div_pos hc₁_pos (by positivity)) _
  refine ⟨ρ, hρ_pos, (c₁ / 4) * ρ ^ 2, by positivity, fun u hu_norm ↦ ?_⟩
  have hint_G := integrable_primitive_comp hg u
  rw [auxEnergy, ← integral_add_compl hB_meas hint_G]
  have hout : ∫ x in Bᶜ, primitive g x (u.val x) ≤ (1 / (2 * penK θ)) * ‖u‖ ^ 2 := by
    have h1 := setIntegral_mono_on hint_G.integrableOn
      ((u.integrable_posPart_pot_sq.const_mul (1 / (2 * penK θ))).integrableOn)
      hB_meas.compl fun x hx ↦ by
        have hxR : R < ‖x‖ := not_le.mp (by simpa [B, mem_closedBall_zero_iff] using hx)
        rw [max_eq_left (hg.pot_nonneg x hxR), ← mul_assoc]; exact hg_out x hxR (u.val x)
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_posPart_pot_sq_le Bᶜ u)
      (one_div_pos.mpr (mul_pos two_pos (penK_pos hθ))).le)
  have hu2_int : IntegrableOn (fun x ↦ (u.val x) ^ 2) B volume := by
    rw [WeightedD12.val_def]; exact integrableOn_sq_d12_of_isBounded hV.dim_ge hB_bdd u.toD12
  have hu_star_int : Integrable (fun x ↦ |u.val x| ^ s_star) volume := by
    simpa only [Real.norm_eq_abs, d12Exp_toReal hV.dim_ge] using
      u.memLp_val.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (zero_lt_two.trans hs_gt)).ne'
        d12Exp_ne_top
  have hsum_in : IntegrableOn
      (fun x ↦ (c₁ / (2 * M₂)) * (u.val x) ^ 2 + C_ε * |u.val x| ^ s_star) B volume :=
    (hu2_int.const_mul _).add (hu_star_int.integrableOn.const_mul C_ε)
  have hin1 : ∫ x in B, primitive g x (u.val x) ≤
      (c₁ / (2 * M₂)) * (∫ x in B, (u.val x) ^ 2) + C_ε * ∫ x in B, |u.val x| ^ s_star :=
    (setIntegral_mono_on hint_G.integrableOn hsum_in hB_meas fun x hx ↦ by
      simpa only [sq_abs] using
        (hg_in x (mem_closedBall_zero_iff.mp hx) (u.val x)).trans (hF_bd x (u.val x))).trans_eq
      (by rw [integral_add (hu2_int.const_mul _) (hu_star_int.integrableOn.const_mul C_ε),
        integral_const_mul, integral_const_mul])
  have hB_sq : ∫ x in B, (u.val x) ^ 2 ≤ M₂ * ‖u‖ ^ 2 := by
    have hsob := setIntegral_sq_le_d12_of_isBounded hV.dim_ge hB_meas hB_bdd u.toD12
    rw [← WeightedD12.val_def, ← d12_norm_sq_eq_integral u.toD12] at hsob
    have hmul := (hsob.trans (mul_le_mul_of_nonneg_left
      ((le_inv_mul_iff₀ hc_pos).mpr u.coercivity_d12)
      (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (sq_nonneg _)))).trans_eq
      (by dsimp [M₂]; ring : _ = (M₂ - 1) * ‖u‖ ^ 2)
    linarith [sq_nonneg ‖u‖]
  have hB_star : ∫ x in B, |u.val x| ^ s_star ≤
      (‖WeightedD12.toL2StarL (hV := hV)‖ ^ s_star + 1) * ‖u‖ ^ s_star := by
    have hle1 : ∫ x in B, |u.val x| ^ s_star ≤ ‖WeightedD12.toL2StarL u‖ ^ s_star :=
      (setIntegral_le_integral hu_star_int (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
        |>.trans_eq u.l2star_norm_rpow_eq_integral.symm
    have hle2 :=
      (Real.rpow_le_rpow (norm_nonneg _) ((WeightedD12.toL2StarL (hV := hV)).le_opNorm u)
        (zero_le_two.trans hs_gt.le)).trans_eq (Real.mul_rpow (norm_nonneg _) (norm_nonneg _))
    have hle12 : ∫ x in B, |u.val x| ^ s_star ≤
        ‖WeightedD12.toL2StarL (hV := hV)‖ ^ s_star * ‖u‖ ^ s_star := hle1.trans hle2
    have hnn : 0 ≤ ‖u‖ ^ s_star := Real.rpow_nonneg (norm_nonneg u) s_star; nlinarith
  have hin : ∫ x in B, primitive g x (u.val x) ≤ (c₁ / 2) * ‖u‖ ^ 2 + d₃ * ‖u‖ ^ s_star := by
    have hsim : (c₁ / (2 * M₂)) * (M₂ * ‖u‖ ^ 2) = (c₁ / 2) * ‖u‖ ^ 2 := by field_simp [hM₂_pos.ne']
    dsimp [d₃]; linarith [mul_le_mul_of_nonneg_left hB_sq (div_pos hc₁_pos
      (mul_pos two_pos hM₂_pos)).le, mul_le_mul_of_nonneg_left hB_star hC_ε.le]
  have hdiff_c : (1 / 2 : ℝ) - 1 / (2 * penK θ) = c₁ := by
    dsimp [c₁]; field_simp [(penK_pos hθ).ne']
  have hd3_rho : d₃ * ρ ^ s_star = (c₁ / 4) * ρ ^ 2 := by
    have hrpow : ρ ^ (s_star - 2) = c₁ / (4 * d₃) := by
      dsimp [ρ]; rw [← Real.rpow_mul (by positivity),
        one_div_mul_cancel (sub_pos.mpr hs_gt).ne', Real.rpow_one]
    rw [show s_star = (s_star - 2) + 2 by ring, Real.rpow_add hρ_pos, hrpow, Real.rpow_ofNat]
    field_simp [hd₃_pos.ne']
  rw [hu_norm] at hout hin ⊢; nlinarith

/-- Sphere barrier for `penEnergy` on `WeightedD12 N V`. -/
theorem penG_sphere_barrier {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V) {R : ℝ}
    (hR : 0 < R) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ : ℝ}
    (hθ : 2 < θ) (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) :
    ∃ ρ > 0, ∃ β > 0, ∀ u : WeightedD12 N V hV, ‖u‖ = ρ → β ≤ penEnergy V f R θ u := by
  obtain ⟨ρ, hρ, β, hβ, hbar⟩ := auxEnergy_sphere_barrier hV hθ
    (isPenalizedNonlin_penG hV hR hθ hV_ext hf1.continuous hf1.map_zero hf2) hf1 hf2
    (fun x hx s ↦ by
      rw [← penGPrim_eq_primitive]; rcases le_or_gt s 0 with hs | hs
      · rw [penGPrim_eq_zero_of_nonpos V f R (penK θ) x hs]; exact abs_nonneg _
      · rw [penGPrim_eq_primitive_of_le V f (penK θ) hx hs.le]; exact le_abs_self _)
    (fun x hx s ↦ by
      rw [← penGPrim_eq_primitive]; exact penGPrim_le_pot (penK_pos hθ) (hV_ext x hx) hx s)
  exact ⟨ρ, hρ, β, hβ, fun u hu ↦ by rw [penEnergy_eq_auxEnergy V hV]; exact hbar u hu⟩

/-- Sphere barrier for `penOddEnergy` on `WeightedD12 N V`. -/
theorem penGOdd_sphere_barrier {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V) {R : ℝ}
    (hR : 0 < R) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ : ℝ}
    (hθ : 2 < θ) (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) :
    ∃ ρ > 0, ∃ β > 0, ∀ u : WeightedD12 N V hV, ‖u‖ = ρ → β ≤ penOddEnergy V f R θ u := by
  obtain ⟨ρ, hρ, β, hβ, hbar⟩ := auxEnergy_sphere_barrier hV hθ
    (isPenalizedNonlin_penGOdd hV hR hθ hV_ext hf1.continuous hf2) hf1 hf2
    (fun x hx s ↦ by
      rw [← penGOddPrim_eq_primitive, penGOddPrim_eq_primitive_of_le V f (penK θ) hx s]
      exact le_abs_self _)
    (fun x hx s ↦ by
      rw [← penGOddPrim_eq_primitive]; exact penGOddPrim_le_pot (penK_pos hθ) (hV_ext x hx) hx s)
  exact ⟨ρ, hρ, β, hβ, fun u hu ↦ by rw [penOddEnergy_eq_auxEnergy V hV]; exact hbar u hu⟩

private theorem auxEnergy_ar_coercivity {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R θ a₁ a₂ p C_ar : ℝ} (hθ : 2 < θ)
    (hg : IsPenalizedNonlin N V g R (penK θ) a₁ a₂ p)
    (hg_ar_in : ∀ x, ‖x‖ ≤ R → ∀ s, -C_ar ≤ (1 / θ) * g x s * s - primitive g x s)
    (hg_out : ∀ x, R < ‖x‖ → ∀ s, primitive g x s ≤ (1 / (2 * penK θ)) * V x * s ^ 2)
    (u : WeightedD12 N V hV) :
    ((θ - 2) ^ 2 / (4 * θ ^ 2)) * ‖u‖ ^ 2 - C_ar * volume.real (ball (0 : RN N) R) ≤
      auxEnergy V g u - (1 / θ) * fderiv ℝ (auxEnergy V (hV := hV) g) u u := by
  have hθ0 : 0 < θ := by linarith
  have hk_pos : 0 < penK θ := penK_pos hθ
  let B : Set (RN N) := closedBall 0 R; have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hint_gu := (integrable_nonlin_mul_and_bound hg u u).1
  have hint_G := integrable_primitive_comp hg u
  have hint_ar : Integrable
      (fun x ↦ (1 / θ) * (g x (u.val x) * u.val x) - primitive g x (u.val x)) volume :=
    (hint_gu.const_mul (1 / θ)).sub hint_G
  have hfderiv : fderiv ℝ (auxEnergy V (hV := hV) g) u u =
      ‖u‖ ^ 2 - ∫ x, g x (u.val x) * u.val x := by
    rw [(hasFDerivAt_auxEnergy hg u).fderiv]; simp [auxNonlinearDeriv_apply]
  have hident : auxEnergy V g u - (1 / θ) * fderiv ℝ (auxEnergy V (hV := hV) g) u u =
      ((θ - 2) / (2 * θ)) * ‖u‖ ^ 2 +
        ∫ x, ((1 / θ) * (g x (u.val x) * u.val x) - primitive g x (u.val x)) := by
    rw [auxEnergy, hfderiv, integral_sub (hint_gu.const_mul (1 / θ)) hint_G, integral_const_mul]
    field_simp [hθ0.ne']; ring
  rw [hident, ← integral_add_compl hB_meas hint_ar]
  have hc_int : IntegrableOn (fun _ : RN N ↦ -C_ar) B volume :=
    integrableOn_const (hs := (isCompact_closedBall 0 R).measure_lt_top.ne)
  have hin : -C_ar * volume.real (ball (0 : RN N) R) ≤
      ∫ x in B, ((1 / θ) * (g x (u.val x) * u.val x) - primitive g x (u.val x)) := by
    have hle := setIntegral_mono_on hc_int hint_ar.integrableOn hB_meas fun x hx ↦ by
      simpa only [mul_assoc] using hg_ar_in x (mem_closedBall_zero_iff.mp hx) (u.val x)
    rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_eq_ball hV.dim_ge R] at hle; linarith
  have hout : -((θ + 2) / (2 * θ * penK θ)) * ‖u‖ ^ 2 ≤
      ∫ x in Bᶜ, ((1 / θ) * (g x (u.val x) * u.val x) - primitive g x (u.val x)) := by
    have h1 := setIntegral_mono_on
      ((u.integrable_posPart_pot_sq.const_mul (-((θ + 2) / (2 * θ * penK θ)))).integrableOn)
      hint_ar.integrableOn hB_meas.compl fun x hx ↦ by
        have hxR : R < ‖x‖ := not_le.mp (by simpa [B, mem_closedBall_zero_iff] using hx)
        rw [max_eq_left (hg.pot_nonneg x hxR), ← mul_assoc]
        simpa only [mul_assoc] using ar_penalized_lower_bound hθ0 hk_pos (u.val x)
          (hg.ext_bound x hxR (u.val x)) (hg_out x hxR (u.val x))
    rw [integral_const_mul] at h1
    nlinarith [setIntegral_posPart_pot_sq_le Bᶜ u,
      show 0 ≤ (θ + 2) / (2 * θ * penK θ) by positivity]
  nlinarith [penK_ar_coeff_eq hθ]

private theorem norm_sq_le_auxEnergy_eq_zero {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R α volBd C_ar d a₁ a₂ p θ : ℝ} (hθ : 2 < θ) (hα : 0 ≤ α)
    (hvol : 0 ≤ volBd) (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N)
    (hg : IsPenalizedNonlin N V g R (penK θ) a₁ a₂ p)
    (hg_ar_in : ∀ x, ‖x‖ ≤ R → ∀ s, -C_ar ≤ (1 / θ) * g x s * s - primitive g x s)
    (hg_out : ∀ x, R < ‖x‖ → ∀ s, primitive g x s ≤ (1 / (2 * penK θ)) * V x * s ^ 2)
    {u : WeightedD12 N V hV} (hcrit : fderiv ℝ (auxEnergy V (hV := hV) g) u = 0)
    (hle_d : auxEnergy V g u ≤ d) :
    ‖u‖ ^ 2 ≤ (arCoercivityK N θ α volBd)⁻¹ * (d + C_ar * volume.real (ball (0 : RN N) R)) := by
  have hcoer := auxEnergy_ar_coercivity hθ hg hg_ar_in hg_out u
  rw [hcrit, zero_apply, mul_zero, sub_zero] at hcoer
  have hK_le := mul_le_mul_of_nonneg_right (arCoercivityK_le (N := N) (θ := θ) hα hvol)
    (sq_nonneg ‖u‖)
  exact (le_inv_mul_iff₀ (arCoercivityK_pos hV.dim_ge hθ hsmall)).mpr (by linarith)

private theorem isPalaisSmale_auxEnergy {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {g : RN N → ℝ → ℝ} {R θ a₁ a₂ p C_ar : ℝ} (hθ : 2 < θ)
    (hg : IsPenalizedNonlin N V g R (penK θ) a₁ a₂ p) (hC_ar : 0 ≤ C_ar)
    (hg_ar_in : ∀ x, ‖x‖ ≤ R → ∀ s, -C_ar ≤ (1 / θ) * g x s * s - primitive g x s)
    (hg_out : ∀ x, R < ‖x‖ → ∀ s, primitive g x s ≤ (1 / (2 * penK θ)) * V x * s ^ 2) :
    TauCeti.IsPalaisSmale (auxEnergy V (hV := hV) g) := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  rw [TauCeti.isPalaisSmale_iff]; intro c; rw [TauCeti.isPalaisSmaleAt_iff]; intro u hu
  have hθ0 : 0 < θ := by linarith
  let κ : ℝ := (θ - 2) ^ 2 / (4 * θ ^ 2)
  have hκ : 0 < κ := div_pos (sq_pos_of_pos (sub_pos.mpr hθ)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu.tendsto_apply 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu.tendsto_norm_fderiv 1 zero_lt_one
  let N₀ := max N₁ N₂; let B₀ : ℝ := |c| + 1 + C_ar * volume.real (ball (0 : RN N) R)
  have hB₀_nn : 0 ≤ B₀ := add_nonneg (by positivity) (mul_nonneg hC_ar measureReal_nonneg)
  let L_tail : ℝ := max 1 ((B₀ + 1 / θ) / κ)
  let S_init : ℝ := (Finset.range (N₀ + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ fun m ↦ ‖u m‖
  let L : ℝ := max L_tail S_init + 1
  have hu_bdd : ∀ n, ‖u n‖ ≤ L := fun n ↦ by
    rcases lt_or_ge n (N₀ + 1) with hn | hn
    · linarith [(Finset.le_sup' (fun m ↦ ‖u m‖) (Finset.mem_range.mpr hn)).trans
        (le_max_right L_tail S_init)]
    · have h1 := hN₁ n ((le_max_left N₁ N₂).trans (by omega : N₀ ≤ n))
      have h2 := hN₂ n ((le_max_right N₁ N₂).trans (by omega : N₀ ≤ n))
      rw [Function.comp_apply, Real.dist_eq] at h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
      have hle1 : |fderiv ℝ (auxEnergy V (hV := hV) g) (u n) (u n)| ≤ ‖u n‖ := by
        have hop := (fderiv ℝ (auxEnergy V (hV := hV) g) (u n)).le_opNorm (u n)
        rw [Real.norm_eq_abs] at hop
        exact hop.trans (mul_le_of_le_one_left (norm_nonneg _) h2.le)
      have heval : -(1 / θ) * fderiv ℝ (auxEnergy V (hV := hV) g) (u n) (u n) ≤
          (1 / θ) * ‖u n‖ := by
        nlinarith [neg_le_of_abs_le hle1, one_div_pos.mpr hθ0]
      have hcoer := auxEnergy_ar_coercivity hθ hg hg_ar_in hg_out (u n)
      have hsq_bd : κ * ‖u n‖ ^ 2 ≤ B₀ + (1 / θ) * ‖u n‖ := by
        dsimp [κ, B₀]; linarith [abs_lt.mp h1, le_abs_self c]
      have hlt_tail : ‖u n‖ ≤ L_tail := by
        by_cases hun1 : ‖u n‖ ≤ 1
        · exact hun1.trans (le_max_left _ _)
        · have hge1 : 1 ≤ ‖u n‖ := (not_le.mp hun1).le
          exact ((le_div_iff₀ hκ).mpr
            (by nlinarith [mul_le_mul_of_nonneg_left hge1 hB₀_nn])).trans (le_max_right _ _)
      linarith [hlt_tail.trans (le_max_left L_tail S_init)]
  obtain ⟨u₀, φ, hφ, hweak, hloc, -⟩ := WeightedD12.exists_subseq_weak_and_local_lp_ae hu_bdd
  refine ⟨u₀, φ, hφ, tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)⟩
  let v : ℕ → WeightedD12 N V hV := fun n ↦ u (φ n) - u₀; let M : ℝ := L + ‖u₀‖ + 1
  have hM_pos : 0 < M := by linarith [norm_nonneg (u 0), hu_bdd 0, norm_nonneg u₀]
  have hv_bdd : ∀ n, ‖v n‖ ≤ M := fun n ↦ by
    dsimp [v, M]; linarith [norm_sub_le (u (φ n)) u₀, hu_bdd (φ n)]
  have hk_pos : 0 < penK θ := penK_pos hθ
  let c_k : ℝ := 1 - 1 / penK θ
  have hc_k_pos : 0 < c_k := sub_pos.mpr ((div_lt_one hk_pos).mpr (one_lt_penK hθ))
  let δ : ℝ := c_k * ε ^ 2; have hδ_pos : 0 < δ := mul_pos hc_k_pos (sq_pos_of_pos hε)
  obtain ⟨r, hr_gt_R, htail_r⟩ := exists_radius_tail_lt u₀ R
    (mul_nonneg (one_div_pos.mpr hk_pos).le hM_pos.le) (by positivity : 0 < δ / 4)
  let B_r : Set (RN N) := closedBall 0 r
  have hBr_meas : MeasurableSet B_r := measurableSet_closedBall
  have hBr_cpt : IsCompact B_r := isCompact_closedBall 0 r
  let _ : IsFiniteMeasure (volume.restrict B_r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBr_cpt.measure_lt_top⟩
  have hp1 : 0 < p - 1 := by linarith [hg.two_lt_p]
  let C_p : ℝ := (volume.real B_r) ^ (1 / p - 1 / TauCeti.sobolevConjugate N 2) *
    ‖WeightedD12.toL2StarL (hV := hV)‖ * L
  have hconj_bd : ∀ n, (eLpNorm (fun x ↦ |(u (φ n)).val x| ^ (p - 1))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict B_r)).toReal ≤ C_p ^ (p - 1) := fun n ↦ by
    have hprod_p : ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_mul (div_pos (by linarith) hp1).le, div_mul_cancel₀ _ hp1.ne']
    have hrp := eLpNorm_norm_rpow (u (φ n)).val (p := ENNReal.ofReal (p / (p - 1)))
      (μ := volume.restrict B_r)
      ((u (φ n)).memLp_val.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hp1
    simp only [Real.norm_eq_abs, hprod_p] at hrp; rw [hrp, ← ENNReal.toReal_rpow]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg ((eLpNorm_val_restrict_toReal_le hBr_cpt p
      (by linarith [hg.two_lt_p]) hg.p_lt_star.le (u (φ n))).trans (mul_le_mul_of_nonneg_left
        (hu_bdd (φ n)) (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (norm_nonneg _)))) hp1.le
  have hvp_eq : ∀ n, eLpNorm (v n).val (ENNReal.ofReal p) (volume.restrict B_r) =
      eLpNorm (fun x ↦ (u (φ n)).val x - u₀.val x) (ENNReal.ofReal p) (volume.restrict B_r) :=
    fun n ↦ eLpNorm_congr_ae (ae_restrict_of_ae (WeightedD12.val_sub_ae (u (φ n)) u₀))
  have hvp_tend : Tendsto (fun n ↦
      (eLpNorm (v n).val (ENNReal.ofReal p) (volume.restrict B_r)).toReal) atTop (𝓝 0) := by
    simp_rw [hvp_eq]; simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (hloc B_r hBr_cpt p (by linarith [hg.two_lt_p]) hg.p_lt_star)
  have hv1_eq : ∀ n, eLpNorm (v n).val 1 (volume.restrict B_r) =
      eLpNorm (fun x ↦ (u (φ n)).val x - u₀.val x) (ENNReal.ofReal 1) (volume.restrict B_r) :=
    fun n ↦ by
      rw [ENNReal.ofReal_one]
      exact eLpNorm_congr_ae (ae_restrict_of_ae (WeightedD12.val_sub_ae (u (φ n)) u₀))
  have hv1_tend : Tendsto
      (fun n ↦ (eLpNorm (v n).val 1 (volume.restrict B_r)).toReal) atTop (𝓝 0) := by
    simp_rw [hv1_eq]; simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (hloc B_r hBr_cpt 1 le_rfl (by linarith [two_lt_sobolevConjugate_two hV.dim_ge]))
  have ht1 : Tendsto
      (fun n ↦ ‖fderiv ℝ (auxEnergy V (hV := hV) g) (u (φ n))‖ * M) atTop (𝓝 0) := by
    simpa using (hu.tendsto_norm_fderiv.comp hφ.tendsto_atTop).mul_const M
  have hwk_sub : Tendsto (fun n ↦ ⟪u (φ n), u₀⟫_ℝ - ⟪u₀, u₀⟫_ℝ) atTop (𝓝 0) := by
    simpa only [sub_self] using (hweak u₀).sub_const ⟪u₀, u₀⟫_ℝ
  have ht2 : Tendsto (fun n ↦ |⟪u₀, v n⟫_ℝ|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp
      (hwk_sub.congr fun n ↦ by dsimp [v]; rw [inner_sub_right, real_inner_comm u₀])
  have ht3 : Tendsto (fun n ↦ a₁ * C_p ^ (p - 1) * (eLpNorm (v n).val (ENNReal.ofReal p)
      (volume.restrict B_r)).toReal + a₂ * (eLpNorm (v n).val 1 (volume.restrict B_r)).toReal)
      atTop (𝓝 0) := by
    simpa using (hvp_tend.const_mul (a₁ * C_p ^ (p - 1))).add (hv1_tend.const_mul a₂)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (ht2.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp (ht3.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)))
  refine ⟨max K₁ (max K₂ K₃), fun n hn ↦ ?_⟩
  have hint_gv := (integrable_nonlin_mul_and_bound hg (u (φ n)) (v n)).1
  have hfderiv_vn : fderiv ℝ (auxEnergy V (hV := hV) g) (u (φ n)) (v n) =
      ⟪u (φ n), v n⟫_ℝ - ∫ x, g x ((u (φ n)).val x) * (v n).val x := by
    rw [(hasFDerivAt_auxEnergy hg (u (φ n))).fderiv]; simp [auxNonlinearDeriv_apply]
  have hv_sq_eq : ‖v n‖ ^ 2 =
      fderiv ℝ (auxEnergy V (hV := hV) g) (u (φ n)) (v n) - ⟪u₀, v n⟫_ℝ +
        ((∫ x in B_r, g x ((u (φ n)).val x) * (v n).val x) +
          ∫ x in B_rᶜ, g x ((u (φ n)).val x) * (v n).val x) := by
    have hsplit := integral_add_compl hBr_meas hint_gv
    have hvv : ⟪v n, v n⟫_ℝ = ⟪u (φ n), v n⟫_ℝ - ⟪u₀, v n⟫_ℝ := by dsimp [v]; rw [inner_sub_left]
    rw [← real_inner_self_eq_norm_sq, hvv]; linarith
  have h_in_bd : ∫ x in B_r, g x ((u (φ n)).val x) * (v n).val x < δ / 4 := by
    obtain ⟨_, hbd⟩ := setIntegral_subcrit_mul_le hg hBr_cpt hBr_meas (u (φ n)) (v n)
    exact (((le_abs_self _).trans (abs_integral_le_integral_abs.trans hbd)).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hconj_bd n) hg.a₁_pos.le)
        ENNReal.toReal_nonneg) le_rfl)).trans_lt
      (hK₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn))
  obtain ⟨_, hout⟩ := setIntegral_ext_nonlin_mul_le hg hr_gt_R.le (u (φ n)) u₀ (v n)
  have h_out_bd :
      ∫ x in B_rᶜ, g x ((u (φ n)).val x) * (v n).val x < (1 / penK θ) * ‖v n‖ ^ 2 + δ / 4 := by
    have h1 : ∫ x in B_rᶜ, g x ((u (φ n)).val x) * (v n).val x ≤
        (1 / penK θ) * (‖v n‖ + Real.sqrt (∫ x in B_rᶜ, max (V x) 0 * (u₀.val x) ^ 2)) * ‖v n‖ :=
      (le_abs_self _).trans (abs_integral_le_integral_abs.trans hout)
    have h2 : (1 / penK θ) * Real.sqrt (∫ x in B_rᶜ, max (V x) 0 * (u₀.val x) ^ 2) * ‖v n‖ ≤
        (1 / penK θ) * M * Real.sqrt (∫ x in B_rᶜ, max (V x) 0 * (u₀.val x) ^ 2) :=
      (mul_le_mul_of_nonneg_left (hv_bdd n)
        (mul_nonneg (one_div_pos.mpr hk_pos).le (Real.sqrt_nonneg _))).trans_eq (by ring)
    nlinarith [htail_r]
  have hdf_bd : fderiv ℝ (auxEnergy V (hV := hV) g) (u (φ n)) (v n) < δ / 4 := by
    have hop := (fderiv ℝ (auxEnergy V (hV := hV) g) (u (φ n))).le_opNorm (v n)
    rw [Real.norm_eq_abs] at hop
    exact ((le_abs_self _).trans (hop.trans (mul_le_mul_of_nonneg_left (hv_bdd n)
      (norm_nonneg _)))).trans_lt (hK₁ n ((le_max_left _ _).trans hn))
  have hwk_bd : -⟪u₀, v n⟫_ℝ < δ / 4 :=
    (neg_le_abs _).trans_lt (hK₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn))
  have hsq_lt : ‖v n‖ ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_left (by dsimp [c_k, δ] at *; linarith : c_k * ‖v n‖ ^ 2 < c_k * ε ^ 2)
      hc_k_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  change ‖v n‖ < ε; nlinarith [norm_nonneg (v n)]

private theorem penG_ar_in {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R θ C_ar : ℝ}
    (hC_ar : 0 ≤ C_ar) (har : ∀ x s, -C_ar ≤ (1 / θ) * f x s * s - primitive f x s)
    {x : RN N} (hx : ‖x‖ ≤ R) (s : ℝ) :
    -C_ar ≤ (1 / θ) * penG V f R (penK θ) x s * s - primitive (penG V f R (penK θ)) x s := by
  rw [← penGPrim_eq_primitive]; rcases le_or_gt s 0 with hs | hs
  · rw [penG_eq_zero_of_nonpos V f R (penK θ) x hs, penGPrim_eq_zero_of_nonpos V f R (penK θ) x hs]
    linarith
  · rw [penG_eq_f_of_le_of_pos V f (penK θ) hx hs,
      penGPrim_eq_primitive_of_le V f (penK θ) hx hs.le]
    exact har x s

private theorem penGOdd_ar_in {N : ℕ} {V : RN N → ℝ} {f : RN N → ℝ → ℝ} {R θ C_ar : ℝ}
    (har : ∀ x s, -C_ar ≤ (1 / θ) * f x s * s - primitive f x s) {x : RN N} (hx : ‖x‖ ≤ R) (s : ℝ) :
    -C_ar ≤ (1 / θ) * penGOdd V f R (penK θ) x s * s - primitive (penGOdd V f R (penK θ)) x s := by
  rw [← penGOddPrim_eq_primitive, penGOdd_eq_f_of_le V f (penK θ) hx s,
    penGOddPrim_eq_primitive_of_le V f (penK θ) hx s]; exact har x s

end AuxVariationalGeometry

/-- **Remark 2.3 for Lemma 2.2**: Palais--Smale compactness of `penEnergy`
requiring only `IsAdmissiblePot N V` and `V ≥ 0` on `R < ‖x‖`. -/
theorem isPalaisSmale_penEnergy_of_pot_pos {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {R : ℝ} (hR : 0 < R) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) : TauCeti.IsPalaisSmale (penEnergy V (hV := hV) f R θ) := by
  obtain ⟨C_ar, hC_ar, -, har⟩ := exists_ar_lower_bound hf2 hf3
  rw [penEnergy_eq_auxEnergy V hV]
  exact isPalaisSmale_auxEnergy hV hf3.1
    (isPenalizedNonlin_penG hV hR hf3.1 hV_ext hf1.continuous hf1.map_zero hf2) hC_ar
    (fun _ hx s ↦ penG_ar_in hC_ar har hx s)
    (fun x hx s ↦ by
      rw [← penGPrim_eq_primitive]; exact penGPrim_le_pot (penK_pos hf3.1) (hV_ext x hx) hx s)

/-- **Lemma 2.2**: `penEnergy` satisfies the Palais--Smale condition under
`(V_1)`--`(V_2)` and `(f_1)`--`(f_3)`. -/
theorem isPalaisSmale_penEnergy {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {q_V R Λ : ℝ} (hV2 : SatisfiesV2 N V q_V R Λ) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    TauCeti.IsPalaisSmale (penEnergy V (hV := hV) f R θ) :=
  isPalaisSmale_penEnergy_of_pot_pos hV hV2.2.1 (fun _ hx ↦ (hV2.pot_pos_of_le_norm hx.le).le)
    hf1 hf2 hf3

/-- **Corollary 2.4 and Remark 2.5**: `‖u‖ ^ 2` bound for any
critical point `u` of `penEnergy` with `penEnergy V f R θ u ≤ d`. -/
theorem norm_sq_le_of_fderiv_penEnergy_eq_zero {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {R α volBd C_ar d : ℝ} (hR : 0 < R) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hα : 0 ≤ α)
    (hvol : 0 ≤ volBd) (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ : ℝ} (hθ : 2 < θ) (hf1 : SatisfiesF1 N f q)
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (hC_ar : 0 ≤ C_ar)
    (har : ∀ x s, -C_ar ≤ (1 / θ) * f x s * s - primitive f x s) {u : WeightedD12 N V hV}
    (hcrit : fderiv ℝ (penEnergy V (hV := hV) f R θ) u = 0) (hle_d : penEnergy V f R θ u ≤ d) :
    ‖u‖ ^ 2 ≤ (arCoercivityK N θ α volBd)⁻¹ * (d + C_ar * volume.real (ball (0 : RN N) R)) := by
  rw [penEnergy_eq_auxEnergy V hV] at hcrit hle_d
  exact norm_sq_le_auxEnergy_eq_zero hθ hα hvol hsmall
    (isPenalizedNonlin_penG hV hR hθ hV_ext hf1.continuous hf1.map_zero hf2)
    (fun _ hx s ↦ penG_ar_in hC_ar har hx s)
    (fun x hx s ↦ by
      rw [← penGPrim_eq_primitive]; exact penGPrim_le_pot (penK_pos hθ) (hV_ext x hx) hx s)
    hcrit hle_d

/-- **Palais--Smale compactness for `penOddEnergy`** requiring only `IsAdmissiblePot N V` and
`V ≥ 0` on `R < ‖x‖`. -/
theorem isPalaisSmale_penOddEnergy_of_pot_pos {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {R : ℝ} (hR : 0 < R) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) : TauCeti.IsPalaisSmale (penOddEnergy V (hV := hV) f R θ) := by
  obtain ⟨C_ar, hC_ar, -, har⟩ := exists_ar_lower_bound hf2 hf3
  rw [penOddEnergy_eq_auxEnergy V hV]
  exact isPalaisSmale_auxEnergy hV hf3.1
    (isPenalizedNonlin_penGOdd hV hR hf3.1 hV_ext hf1.continuous hf2) hC_ar
    (fun _ hx s ↦ penGOdd_ar_in har hx s)
    (fun x hx s ↦ by
      rw [← penGOddPrim_eq_primitive]; exact penGOddPrim_le_pot (penK_pos hf3.1) (hV_ext x hx) hx s)

/-- **Palais--Smale compactness for `penOddEnergy`** under `(V_1)`--`(V_2)` and `(f_1)`--`(f_3)`. -/
theorem isPalaisSmale_penOddEnergy {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {q_V R Λ : ℝ} (hV2 : SatisfiesV2 N V q_V R Λ) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    TauCeti.IsPalaisSmale (penOddEnergy V (hV := hV) f R θ) :=
  isPalaisSmale_penOddEnergy_of_pot_pos hV hV2.2.1 (fun _ hx ↦ (hV2.pot_pos_of_le_norm hx.le).le)
    hf1 hf2 hf3

/-- **Equation `(5.4)`**: `‖u‖ ^ 2` bound for any critical point `u` of
`penOddEnergy` with `penOddEnergy V f R θ u ≤ D_l`. -/
theorem norm_sq_le_of_fderiv_penOddEnergy_eq_zero {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {R α volBd C_ar D_l : ℝ} (hR : 0 < R) (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hα : 0 ≤ α)
    (hvol : 0 ≤ volBd) (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N)
    {f : RN N → ℝ → ℝ} {a₁ a₂ p θ : ℝ} (hθ : 2 < θ) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (har : ∀ x s, -C_ar ≤ (1 / θ) * f x s * s - primitive f x s)
    {u : WeightedD12 N V hV} (hcrit : fderiv ℝ (penOddEnergy V (hV := hV) f R θ) u = 0)
    (hle_D : penOddEnergy V f R θ u ≤ D_l) :
    ‖u‖ ^ 2 ≤ (arCoercivityK N θ α volBd)⁻¹ * (D_l + C_ar * volume.real (ball (0 : RN N) R)) := by
  rw [penOddEnergy_eq_auxEnergy V hV] at hcrit hle_D
  exact norm_sq_le_auxEnergy_eq_zero hθ hα hvol hsmall
    (isPenalizedNonlin_penGOdd hV hR hθ hV_ext hf_cont hf2)
    (fun _ hx s ↦ penGOdd_ar_in har hx s)
    (fun x hx s ↦ by
      rw [← penGOddPrim_eq_primitive]; exact penGOddPrim_le_pot (penK_pos hθ) (hV_ext x hx) hx s)
    hcrit hle_D

end Papers.arxiv_2212_13300

end
