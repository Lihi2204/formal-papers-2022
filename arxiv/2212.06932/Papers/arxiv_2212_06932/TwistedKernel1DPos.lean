module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TemperedFourier
public import Papers.arxiv_2212_06932.ParametricDiff
public import Papers.arxiv_2212_06932.OscillatoryGaussian
public import Papers.arxiv_2212_06932.RieszDistribution
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Positive-Half-Plane 1D Twisted Quadratic Riesz Kernel (Appendix B, Proposition B.6)

One-dimensional twisted quadratic Riesz distribution `twistedQuadDistC` and the regularized
convolution kernel `twistedKernelRepPos1D` for `Re s > 0`, `s ∉ 2ℤ`, `a ≠ 0` from Appendix B
(Proposition B.6 / `PropDefineg`) of Klyuev and Raman, *Multiplication Kernels for the Analytic
Langlands Program in Genus Zero*, `arXiv:2212.06932`:
* `twistedQuadDistC a s`: 1D twisted Riesz distribution `x ↦ E(a, x) |x|^s`.
* `twistedKernelRepPos1D`: regularized convolution kernel, order/cutoff independence,
  `y`-smoothness, `a`-`C^k` regularity (`2k < Re s`), and locally uniform polynomial growth.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff LineDeriv

/-! ### Private Analytic Helpers -/

section Helpers

private lemma ae_ne_zero_C : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by rw [ae_iff]; simp

theorem measurable_norm_cpow (s : ℂ) : Measurable (fun u : ℂ => (‖u‖ : ℂ) ^ s) := by
  have hm : Measurable (fun r : ℝ => (r : ℂ) ^ s) := by
    rw [show (fun r : ℝ => (r : ℂ) ^ s) = fun r : ℝ => if r = 0 then (0 : ℂ) ^ s
        else Complex.exp (Complex.log (r : ℂ) * s) by
      ext r; split_ifs with h; · simp [h]
      · exact Complex.cpow_def_of_ne_zero (by exact_mod_cast h) s]
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (Complex.continuous_exp.measurable.comp
        ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul_const s))
  exact hm.comp continuous_norm.measurable

private lemma norm_cpow_of_ne_zero {u : ℂ} (hu : u ≠ 0) (s : ℂ) :
    ‖(‖u‖ : ℂ) ^ s‖ = ‖u‖ ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hu) s

theorem neg_two_sub_not_evenNegInt {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    ∀ k : ℕ, -2 - s ≠ -2 * ((k : ℂ) + 1) := fun k hk =>
  hs (k : ℤ) (by push_cast; linear_combination -hk)

theorem integrable_poly_mul_schwartz {f : ℂ → ℂ} {C : ℝ} {N : ℕ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ u : ℂ, ‖f u‖ ≤ C * (1 + ‖u‖) ^ N)
    (h : 𝓢(ℂ, ℂ)) : Integrable (fun u : ℂ => f u * h u) volume := by
  set k : ℕ := N + 3
  set M : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) h
  have hdec : ∀ u : ℂ, (1 + ‖u‖) ^ k * ‖h u‖ ≤ M := fun u => by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (k, 0)) (k := k) (n := 0) le_rfl le_rfl h u
  have h1 : Integrable (fun u : ℂ => (1 + ‖u‖) ^ (-(3 : ℝ))) volume := by
    simpa using integrable_one_add_norm (E := ℂ) (r := (3 : ℝ))
      (by rw [Complex.finrank_real_complex]; norm_num)
  refine (h1.const_mul (max C 0 * M)).mono' (hf_m.mul h.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => ?_)
  have hpos : 0 < 1 + ‖u‖ := by positivity
  rw [norm_mul, Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 3)]
  have hb : ‖f u‖ ≤ max C 0 * (1 + ‖u‖) ^ N :=
    (hf_b u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hle : max C 0 * (1 + ‖u‖) ^ N * ‖h u‖ * (1 + ‖u‖) ^ 3 ≤ max C 0 * M := by
    rw [show max C 0 * (1 + ‖u‖) ^ N * ‖h u‖ * (1 + ‖u‖) ^ 3 =
      max C 0 * ((1 + ‖u‖) ^ k * ‖h u‖) by rw [show k = N + 3 from rfl, pow_add]; ring]
    exact mul_le_mul_of_nonneg_left (hdec u) (le_max_right _ _)
  exact (by gcongr : ‖f u‖ * ‖h u‖ * (1 + ‖u‖) ^ 3 ≤ _).trans hle

theorem integrableOn_compl_ball_norm_rpow {α : ℝ} (hα : α < -2) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℂ => ‖u‖ ^ α) (Metric.ball (0 : ℂ) r)ᶜ volume := by
  have h1 : Integrable (fun u : ℂ => (1 + ‖u‖) ^ α) volume := by
    simpa using integrable_one_add_norm (E := ℂ) (r := -α)
      (by rw [Complex.finrank_real_complex]; norm_num; linarith)
  refine (h1.const_mul ((1 + r⁻¹) ^ (-α))).integrableOn.mono'
    (continuous_norm.measurable.pow_const α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with u hu
  have hge : r ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hupos : 0 < ‖u‖ := lt_of_lt_of_le hr hge
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hupos.le _)]
  have hpow := Real.rpow_le_rpow (by positivity)
    (by linarith [show 1 ≤ r⁻¹ * ‖u‖ by rwa [inv_mul_eq_div, one_le_div hr]] :
      1 + ‖u‖ ≤ (1 + r⁻¹) * ‖u‖) (by linarith : 0 ≤ -α)
  rw [Real.mul_rpow (by positivity) hupos.le] at hpow
  rw [show (1 + ‖u‖) ^ α = ((1 + ‖u‖) ^ (-α))⁻¹ by rw [← Real.rpow_neg (by positivity), neg_neg],
      show ‖u‖ ^ α = (‖u‖ ^ (-α))⁻¹ by rw [← Real.rpow_neg hupos.le, neg_neg], ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hupos _)]
  linarith [mul_comm (‖u‖ ^ (-α)) ((1 + r⁻¹) ^ (-α))]

theorem integrableOn_closedBall_norm_rpow {α : ℝ} (hα : -2 < α) (R : ℝ) :
    IntegrableOn (fun u : ℂ => ‖u‖ ^ α) (Metric.closedBall (0 : ℂ) R) volume := by
  refine ((locallyIntegrable_norm_rpow (s := (α : ℂ)) (by simpa using hα)).integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) R)).norm.mono'
    (continuous_norm.measurable.pow_const α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae ae_ne_zero_C] with u hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _), norm_cpow_of_ne_zero hu,
    Complex.ofReal_re]

private noncomputable def quadExpLin (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).flip (z ^ 2) -
    Complex.conjCLE.toContinuousLinearMap.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (z ^ 2))

private lemma hasFDerivAt_quadExpEC_left (b z : ℂ) :
    HasFDerivAt (fun b' : ℂ => quadExpEC b' z) ((quadExpEC b z) • quadExpLin z) b := by
  have h2 := ((Complex.hasDerivAt_exp (quadExpLin z b)).hasFDerivAt.restrictScalars ℝ).comp b
    (quadExpLin z).hasFDerivAt
  rw [show (Complex.exp ∘ fun b' : ℂ => quadExpLin z b') = fun b' => quadExpEC b' z from
    funext fun b' => by simp [quadExpEC_apply, quadExpLin]; ring_nf] at h2
  convert h2 using 1; ext v; simp [quadExpEC_apply, quadExpLin, mul_comm]; ring

private lemma iteratedFDeriv_quadExpEC_left (k : ℕ) (b z : ℂ) (v : Fin k → ℂ) :
    iteratedFDeriv ℝ k (fun b' : ℂ => quadExpEC b' z) b v =
      quadExpEC b z * ∏ j : Fin k, quadExpLin z (v j) := by
  induction k generalizing b with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hcd : ContDiff ℝ ∞ (fun b' : ℂ => quadExpEC b' z) := by
      rw [show (fun b' : ℂ => quadExpEC b' z) = Complex.exp ∘ (quadExpLin z) from
        funext fun b' => by simp [quadExpEC_apply, quadExpLin]; ring_nf]
      exact ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp
        (quadExpLin z).contDiff
    rw [(hcd.contDiffAt.differentiableAt_iteratedFDeriv
        (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k)).iteratedFDeriv_succ_apply_left',
      show (fun b' : ℂ => iteratedFDeriv ℝ k (fun c : ℂ => quadExpEC c z) b' (Fin.tail v)) =
        fun b' => (∏ j : Fin k, quadExpLin z (Fin.tail v j)) * quadExpEC b' z from
        funext fun b' => by rw [ih b' (Fin.tail v), mul_comm],
      ((hasFDerivAt_quadExpEC_left b z).const_mul _).fderiv, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Fin.prod_univ_succ]; simp only [Fin.tail]; ring

private lemma hasTemperateGrowth_quadExpEC_prod :
    (fun p : ℂ × ℂ => quadExpEC p.1 p.2).HasTemperateGrowth := by
  rw [show (fun p : ℂ × ℂ => quadExpEC p.1 p.2) =
      (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) ∘ (fun p : ℂ × ℂ => 2 * (p.1 * p.2 ^ 2).im)
      by ext ⟨b, z⟩; rw [quadExpEC_apply, Function.comp_apply]; set w : ℂ := b * z ^ 2
         congr 1; apply Complex.ext <;> simp; ring]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((Function.HasTemperateGrowth.const (2 : ℝ)).mul (Complex.hasTemperateGrowth_im.comp
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasTemperateGrowth.mul
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasTemperateGrowth.pow 2))))

private lemma exists_bound_iteratedFDeriv_quadExpEC_neg_inv {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a' ∈ Metric.ball a₀ (‖a₀‖ / 2), ∀ z : ℂ,
      ‖iteratedFDeriv ℝ j (fun a'' : ℂ => quadExpEC (-a''⁻¹) z) a'‖ ≤
        C * (1 + ‖z‖) ^ (2 * j) := by
  have hne : ∀ a' ∈ Metric.closedBall a₀ (‖a₀‖ / 2), a' ≠ 0 := fun a' ha' h0 => by
    have hd : ‖a' - a₀‖ ≤ ‖a₀‖ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha'
    rw [h0, zero_sub, norm_neg] at hd; linarith [norm_pos_iff.mpr ha₀]
  have hinv_cd : ContDiffOn ℝ ∞ (fun a' : ℂ => -a'⁻¹) {a' : ℂ | a' ≠ 0} :=
    ((contDiffOn_id (𝕜 := ℂ)).inv fun _ h => h).neg.restrict_scalars ℝ
  obtain ⟨B₀, _, hB₀⟩ := (hinv_cd.of_le (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    |>.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_ne
      (isCompact_closedBall a₀ (‖a₀‖ / 2)) hne
  refine ⟨(j.factorial : ℝ) * (2 ^ j * (max 1 B₀) ^ j), by positivity, fun a' ha' z => ?_⟩
  have ha'_cb : a' ∈ Metric.closedBall a₀ (‖a₀‖ / 2) := Metric.ball_subset_closedBall ha'
  have hql : ‖quadExpLin z‖ ≤ 2 * ‖z‖ ^ 2 := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun b => (norm_sub_le (b * z ^ 2) (starRingEnd ℂ (b * z ^ 2))).trans_eq
      (by rw [Complex.norm_conj, norm_mul, norm_pow]; ring)
  have hq : ∀ i,
      ‖iteratedFDeriv ℝ i (fun b' : ℂ => quadExpEC b' z) (-a'⁻¹)‖ ≤ (2 * ‖z‖ ^ 2) ^ i :=
    fun i => ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => by
      rw [iteratedFDeriv_quadExpEC_left, norm_mul, norm_quadExpEC, one_mul, norm_prod,
        show (2 * ‖z‖ ^ 2) ^ i = ∏ _ : Fin i, (2 * ‖z‖ ^ 2) by simp, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ =>
        ((quadExpLin z).le_opNorm (v l)).trans (mul_le_mul_of_nonneg_right hql (norm_nonneg _))
  refine (TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
    (f := fun a'' : ℂ => -a''⁻¹) (g := fun b' : ℂ => quadExpEC b' z)
    ((hasTemperateGrowth_quadExpEC_prod.1.comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp))
    (((hinv_cd a' (hne a' ha'_cb)).contDiffAt (isOpen_ne.mem_nhds (hne a' ha'_cb))).of_le (by simp))
    (C := (2 * (1 + ‖z‖) ^ 2) ^ j) (D := max 1 B₀)
    (fun i hi => (hq i).trans
      ((pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg z]) i).trans
        (pow_le_pow_right₀ (by nlinarith [norm_nonneg z]) hi)))
    (fun i hi1 hi2 => ((hB₀ i hi2 a' ha'_cb).trans (le_max_right _ _)).trans
      (le_self_pow₀ (le_max_left 1 B₀) (by omega)))).trans_eq ?_
  rw [mul_pow, ← pow_mul, mul_comm 2 j]; ring

private lemma contDiffOn_norm_cpow_prod :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (‖p.2‖ : ℂ) ^ p.1)
      ((Set.univ : Set ℂ) ×ˢ {u : ℂ | u ≠ 0}) := fun ⟨z, u⟩ ⟨_, hu⟩ => by
  have hev : (fun p : ℂ × ℂ => (‖p.2‖ : ℂ) ^ p.1) =ᶠ[𝓝 (z, u)]
      fun p : ℂ × ℂ => Complex.exp (((Real.log (‖p.2‖ ^ 2) : ℝ) : ℂ) * (p.1 / 2)) :=
    Filter.eventually_of_mem ((isOpen_univ.prod isOpen_ne).mem_nhds ⟨trivial, hu⟩)
      fun ⟨w, x⟩ ⟨_, hx⟩ => by
        have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx; dsimp only
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le,
          Real.log_pow]; congr 1; push_cast; ring
  have hlog : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ((Real.log (‖p.2‖ ^ 2) : ℝ) : ℂ)) (z, u) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (z, u)
      ((Real.contDiffAt_log.mpr (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne').comp (z, u)
        (contDiffAt_snd.norm_sq ℝ))
  exact ((((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).contDiffAt.comp (z, u)
    (hlog.mul (contDiffAt_fst.div_const 2))).congr_of_eventuallyEq hev).contDiffWithinAt

theorem contDiffAt_norm_sub_cpow {v y : ℂ} (hvy : v ≠ y) (w : ℂ) :
    ContDiffAt ℝ ∞ (fun x : ℂ => (‖v - x‖ : ℂ) ^ w) y :=
  ((contDiffOn_norm_cpow_prod (w, v - y) ⟨trivial, sub_ne_zero.mpr hvy⟩).contDiffAt
    ((isOpen_univ.prod isOpen_ne).mem_nhds ⟨trivial, sub_ne_zero.mpr hvy⟩)).comp y
    (contDiffAt_const.prodMk (contDiffAt_const.sub contDiffAt_id))

private lemma contDiffOn_iteratedFDeriv_snd {U V : Set ℂ} {f : ℂ → ℂ → ℂ}
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ V)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => iteratedFDeriv ℝ k (fun w : ℂ => f p.1 w) p.2) (U ×ˢ V) := by
  induction k with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ ℂ ℂ).symm.toContinuousLinearEquiv
    rw [show (fun p : ℂ × ℂ => iteratedFDeriv ℝ 0 (fun w : ℂ => f p.1 w) p.2) =
        fun p => e (Function.uncurry f p) by ext p m; simp [e, Function.uncurry]]
    exact e.contDiff.comp_contDiffOn hf
  | succ k ih =>
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℂ) ℂ).symm
      |>.toContinuousLinearEquiv
    have hswap : ContDiffOn ℝ ∞ (Function.uncurry fun w z : ℂ =>
        iteratedFDeriv ℝ k (fun x : ℂ => f z x) w) (V ×ˢ U) :=
      ih.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp => ⟨hp.2, hp.1⟩
    have hfd : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ =>
        fderiv ℝ (fun w : ℂ => iteratedFDeriv ℝ k (fun z : ℂ => f p.1 z) w) p.2) (U ×ˢ V) :=
      (hswap.fderiv_left (𝕜 := ℝ) hV (n := (∞ : WithTop ℕ∞))).comp
        (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp => ⟨hp.2, hp.1⟩
    rw [show (fun p : ℂ × ℂ => iteratedFDeriv ℝ (k + 1) (fun w : ℂ => f p.1 w) p.2) =
        fun p => e (fderiv ℝ (fun w : ℂ => iteratedFDeriv ℝ k (fun z : ℂ => f p.1 z) w) p.2) by
      ext p m; simp [e, iteratedFDeriv_succ_eq_comp_left]]
    exact e.contDiff.comp_contDiffOn hfd

private lemma iteratedFDeriv_norm_sub_cpow_eq (v y z : ℂ) (i : ℕ) :
    iteratedFDeriv ℝ i (fun w : ℂ => (‖v - w‖ : ℂ) ^ z) y =
      ((-1 : ℝ) ^ i) • iteratedFDeriv ℝ i (fun u : ℂ => (‖u‖ : ℂ) ^ z) (v - y) := by
  let g : ℂ → ℂ := fun u => (‖u‖ : ℂ) ^ z
  rw [show (fun w : ℂ => (‖v - w‖ : ℂ) ^ z) = fun w => (fun x => g (x + v)) ((-1 : ℝ) • w) by
      ext w; simp [g, sub_eq_neg_add, add_comm],
    TauCeti.iteratedFDeriv_comp_const_smul_apply (fun x => g (x + v)) (-1 : ℝ) y i,
    iteratedFDeriv_comp_add_right]
  simp [g, sub_eq_neg_add, add_comm]

theorem norm_iteratedFDeriv_norm_sub_cpow_le_of_compact (k : ℕ) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ (v y : ℂ), v ≠ y →
      ‖iteratedFDeriv ℝ k (fun w : ℂ => (‖v - w‖ : ℂ) ^ z) y‖ ≤ M * ‖v - y‖ ^ (z.re - k) := by
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_sphere (0 : ℂ) 1)).exists_bound_of_continuousOn <|
    ((contDiffOn_iteratedFDeriv_snd (f := fun z u : ℂ => (‖u‖ : ℂ) ^ z) isOpen_ne
      contDiffOn_norm_cpow_prod k).continuousOn.norm).mono
      fun _ hp => ⟨trivial, fun h0 => by simp [h0] at hp⟩
  refine ⟨max M 0, le_max_right _ _, fun z hz v y hvy => ?_⟩
  let g : ℂ → ℂ := fun u => (‖u‖ : ℂ) ^ z
  have hr : 0 < ‖v - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvy)
  let r : ℝ := ‖v - y‖; let u : ℂ := r⁻¹ • (v - y)
  have hu_sph : u ∈ Metric.sphere (0 : ℂ) 1 := by simp [u, r, inv_mul_cancel₀ hr.ne']
  have h1 : ‖iteratedFDeriv ℝ k (fun w : ℂ => (‖v - w‖ : ℂ) ^ z) y‖ =
      ‖iteratedFDeriv ℝ k g (v - y)‖ := by
    rw [iteratedFDeriv_norm_sub_cpow_eq, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  have h2 := congrArg (fun f : ℂ → ℂ => ‖iteratedFDeriv ℝ k f u‖)
    (show (fun x : ℂ => g (r • x)) = (ContinuousLinearMap.mul ℝ ℂ ((r : ℂ) ^ z)) ∘ g by
      ext x; dsimp only [g, Function.comp_apply, ContinuousLinearMap.mul_apply']
      rw [norm_smul, Real.norm_of_nonneg hr.le, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hr.le (norm_nonneg x)])
  rw [TauCeti.norm_iteratedFDeriv_comp_const_smul g r u k, Real.norm_of_nonneg hr.le,
    show r • u = v - y by dsimp [u]; exact smul_inv_smul₀ hr.ne' _] at h2
  have hu_ne : u ≠ 0 := fun h0 => by simp [h0] at hu_sph
  have hcd_u : ContDiffAt ℝ k g u :=
    (((contDiffOn_norm_cpow_prod (z, u) ⟨trivial, hu_ne⟩).contDiffAt
      ((isOpen_univ.prod isOpen_ne).mem_nhds ⟨trivial, hu_ne⟩)).comp u
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have hle : r ^ k * ‖iteratedFDeriv ℝ k g (v - y)‖ ≤ r ^ z.re * max M 0 := by
    rw [h2, ← Complex.norm_cpow_eq_rpow_re_of_pos hr z]
    refine ((ContinuousLinearMap.mul ℝ ℂ ((r : ℂ) ^ z)).norm_iteratedFDeriv_comp_left hcd_u le_rfl)
      |>.trans (mul_le_mul
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun _ => by simp [r])
        (by have := hM (z, u) ⟨hz, hu_sph⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
            exact this.trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _))
  rw [h1, Real.rpow_sub hr, Real.rpow_natCast, ← mul_div_assoc, le_div_iff₀ (pow_pos hr k),
    mul_comm]
  exact hle.trans_eq (mul_comm _ _)

private lemma norm_iteratedFDeriv_norm_sub_cpow_le (k : ℕ) (z : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v y : ℂ), v ≠ y →
      ‖iteratedFDeriv ℝ k (fun w : ℂ => (‖v - w‖ : ℂ) ^ z) y‖ ≤ M * ‖v - y‖ ^ (z.re - k) := by
  obtain ⟨M, hM0, hM⟩ := norm_iteratedFDeriv_norm_sub_cpow_le_of_compact k isCompact_singleton
  exact ⟨M, hM0, fun v y hvy => hM z rfl v y hvy⟩

/-- Pointwise planar Laplacian `Δ f = ∂₁² f + ∂_I² f` on functions `ℂ → ℂ`. -/
noncomputable def funLaplacian (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  TauCeti.iteratedFDerivAlong ℝ [(1 : ℂ), (1 : ℂ)] f x +
    TauCeti.iteratedFDerivAlong ℝ [Complex.I, Complex.I] f x

theorem funLaplacian_def :
    funLaplacian = fun (f : ℂ → ℂ) (x : ℂ) =>
      TauCeti.iteratedFDerivAlong ℝ [(1 : ℂ), (1 : ℂ)] f x +
        TauCeti.iteratedFDerivAlong ℝ [Complex.I, Complex.I] f x := by rfl

theorem contDiff_funLaplacian_iterate (m : ℕ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (funLaplacian^[m] f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.iteratedFDerivAlong _ (by simp)).add (ih.iteratedFDerivAlong _ (by simp))

theorem tsupport_funLaplacian_iterate_subset (m : ℕ) (f : ℂ → ℂ) :
    tsupport (funLaplacian^[m] f) ⊆ tsupport f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']; refine Set.Subset.trans (fun x hx => ?_) ih
    by_contra hnot; refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
    have hz := Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)
      fun _ hz => image_eq_zero_of_notMem_tsupport hz
    simp [funLaplacian, TauCeti.iteratedFDerivAlong_eq_zero_of_eventuallyEq_zero hz]

private lemma funLaplacian_iterate_comp_add_right (m : ℕ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (v x : ℂ) : funLaplacian^[m] (fun u => f (u + v)) x = (funLaplacian^[m] f) (x + v) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show funLaplacian^[m] (fun u => f (u + v)) = fun u => (funLaplacian^[m] f) (u + v) from
        funext ih]
    have hφ : ∀ z : ℂ, HasFDerivAt (fun u : ℂ => u + v) (ContinuousLinearMap.id ℝ ℂ) z := fun z =>
      (hasFDerivAt_id z).add_const v
    simp only [funLaplacian, TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ
      (contDiff_funLaplacian_iterate m hf) _ (by simp)]; rfl

theorem funLaplacian_iterate_schwartz (m : ℕ) (f : 𝓢(ℂ, ℂ)) :
    funLaplacian^[m] (f : ℂ → ℂ) = (planarLaplacian^[m] f : ℂ → ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    set g : 𝓢(ℂ, ℂ) := planarLaplacian^[m] f
    ext x; rw [planarLaplacian_def]
    simp only [funLaplacian, add_apply, TauCeti.iteratedFDerivAlong_cons_apply]
    have hdir : ∀ d : ℂ, TauCeti.iteratedFDerivAlong ℝ [d] (g : ℂ → ℂ) =
        ((∂_{d} g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) := fun d => funext fun z => by
      rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil,
        ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hdir 1, hdir Complex.I, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]

end Helpers

/-! ### Part 1: 1D Twisted Quadratic Distribution `twistedQuadDistC` -/

section TwistedQuadDistC

/-- The one-dimensional twisted quadratic Riesz distribution `x ↦ E(a, x) |x|^s` in `𝓢'(ℂ, ℂ)`. -/
noncomputable def twistedQuadDistC (a s : ℂ) : 𝓢'(ℂ, ℂ) :=
  (rieszDistC s).comp (SchwartzMap.smulLeftCLM ℂ (quadExpEC a))

@[simp] theorem twistedQuadDistC_apply (a s : ℂ) (h : 𝓢(ℂ, ℂ)) :
    twistedQuadDistC a s h = rieszDistC s (SchwartzMap.smulLeftCLM ℂ (quadExpEC a) h) := by rfl

/-- Integral representation of `twistedQuadDistC a s` for `Re s > -2`. -/
theorem twistedQuadDistC_eq_integral (a : ℂ) {s : ℂ} (hs : -2 < s.re) (h : 𝓢(ℂ, ℂ)) :
    twistedQuadDistC a s h = ∫ x : ℂ, quadExpEC a x * ((‖x‖ : ℂ) ^ s) * h x := by
  rw [twistedQuadDistC_apply, rieszDistC_eq_integral hs]; congr 1; ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadExpEC a), smul_eq_mul]; ring

/-- For `Re s > -2`, `twistedQuadDistC a s` is represented by `x ↦ E(a, x) |x|^s`. -/
theorem isRepresentedBy_twistedQuadDistC (a : ℂ) {s : ℂ} (hs : -2 < s.re) :
    IsRepresentedBy (twistedQuadDistC a s) (fun x : ℂ => quadExpEC a x * ((‖x‖ : ℂ) ^ s)) := by
  rw [isRepresentedBy_iff]
  refine ⟨MeasureTheory.locallyIntegrable_iff.mpr fun K hK =>
    ((locallyIntegrable_norm_rpow hs).integrableOn_isCompact hK).norm.mono'
      ((continuous_quadExpEC a).aestronglyMeasurable.mul
        (measurable_norm_cpow s).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => by rw [norm_mul, norm_quadExpEC, one_mul]),
    fun h => ⟨(integrable_norm_rpow_mul_schwartz hs h).norm.mono'
      (((continuous_quadExpEC a).aestronglyMeasurable.mul
        (measurable_norm_cpow s).aestronglyMeasurable).mul h.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => by
        rw [norm_mul, norm_mul, norm_quadExpEC, one_mul, norm_mul]),
      twistedQuadDistC_eq_integral a hs h⟩⟩

end TwistedQuadDistC

/-! ### Part 2: Proposition B.6 (`PropDefineg`) in 1D -/

section PropDefineg1D

/-- Standard smooth radial bump on `ℂ`, `1` on `closedBall 0 1`, supported in `ball 0 2`. -/
def unitBumpC : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth compactly supported cutoff near `0`, equal to `1` on `closedBall 0 1`. -/
noncomputable def cutoffNear0 (x : ℂ) : ℝ := unitBumpC x

/-- Smooth far cutoff `1 - cutoffNear0`, vanishing on `closedBall 0 1`. -/
noncomputable def cutoffFar0 (x : ℂ) : ℝ := 1 - unitBumpC x

theorem cutoffFar0_def (x : ℂ) : cutoffFar0 x = 1 - cutoffNear0 x := by rfl
theorem cutoffNear0_neg (x : ℂ) : cutoffNear0 (-x) = cutoffNear0 x := unitBumpC.neg x
theorem cutoffFar0_neg (x : ℂ) : cutoffFar0 (-x) = cutoffFar0 x := by
  simp [cutoffFar0, unitBumpC.neg]

theorem cutoffNear0_contDiff : ContDiff ℝ ∞ cutoffNear0 := unitBumpC.contDiff
theorem cutoffNear0_hasCompactSupport : HasCompactSupport cutoffNear0 :=
  unitBumpC.hasCompactSupport
theorem cutoffNear0_eq_one_of_norm_le {x : ℂ} (hx : ‖x‖ ≤ 1) : cutoffNear0 x = 1 :=
  unitBumpC.one_of_mem_closedBall (by simpa [unitBumpC, Metric.mem_closedBall] using hx)
theorem cutoffNear0_eq_zero_of_le_norm {x : ℂ} (hx : 2 ≤ ‖x‖) : cutoffNear0 x = 0 :=
  unitBumpC.zero_of_le_dist (by simpa [unitBumpC, dist_zero_right] using hx)
theorem cutoffFar0_eq_zero_of_norm_le {x : ℂ} (hx : ‖x‖ ≤ 1) : cutoffFar0 x = 0 := by
  rw [cutoffFar0, show (unitBumpC x : ℝ) = cutoffNear0 x from rfl, cutoffNear0_eq_one_of_norm_le hx,
    sub_self]
theorem abs_cutoffFar0_le_one (x : ℂ) : |cutoffFar0 x| ≤ 1 := by
  rw [cutoffFar0, abs_le]
  constructor <;> linarith [unitBumpC.nonneg (x := x), unitBumpC.le_one (x := x)]

private lemma iteratedFDeriv_zero_apply_zero (n : ℕ) (x : ℂ) :
    iteratedFDeriv ℝ n (0 : ℂ → ℂ) x = 0 := by
  change iteratedFDeriv ℝ n (fun _ : ℂ => (0 : ℂ)) x = 0
  cases n with
  | zero => ext; simp
  | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; rfl

/-- Package a smooth compactly supported function `ℂ → ℂ` as a Schwartz function `𝓢(ℂ, ℂ)`. -/
noncomputable def compactSmoothToSchwartz (f : ℂ → ℂ) (hf_cd : ContDiff ℝ ∞ f)
    (hf_cs : HasCompactSupport f) : 𝓢(ℂ, ℂ) where
  toFun := f
  smooth' := hf_cd
  decay' k n := by
    obtain ⟨R, hR⟩ := hf_cs.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨C, _, hC⟩ := hf_cs.exists_bound_iteratedFDeriv_of_contDiff
      (hf_cd.of_le (by simp : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    refine ⟨(max R 0) ^ k * C, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x)
        ((by simpa [Metric.mem_closedBall] using hR hx : ‖x‖ ≤ R).trans (le_max_left _ _)) k)
        (hC n le_rfl x) (norm_nonneg _) (by positivity)
    · have hev : f =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
        ((isClosed_tsupport f).isOpen_compl.mem_nhds hx) fun _ hz =>
          image_eq_zero_of_notMem_tsupport hz
      rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_zero_apply_zero, norm_zero,
        mul_zero]; positivity

@[simp] theorem compactSmoothToSchwartz_apply (f : ℂ → ℂ) (hf_cd : ContDiff ℝ ∞ f)
    (hf_cs : HasCompactSupport f) (x : ℂ) :
    compactSmoothToSchwartz f hf_cd hf_cs x = f x := by rfl

private lemma contDiffOn_integral_C {W : Set ℂ} (hW : IsOpen W) {f : ℂ → ℂ → ℂ} (k : ℕ)
    (hf_cd : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun x : ℂ => f x v) W)
    (hf_meas : ∀ x ∈ W, ∀ i ≤ k,
      AEStronglyMeasurable (fun v : ℂ => iteratedFDeriv ℝ i (fun z => f z v) x) volume)
    (bound : ℕ → ℂ → ℝ) (hbound_int : ∀ i ≤ k, Integrable (bound i) volume)
    (hbound_le : ∀ x ∈ W, ∀ i ≤ k, ∀ v : ℂ,
      ‖iteratedFDeriv ℝ i (fun z => f z v) x‖ ≤ bound i v) :
    ContDiffOn ℝ k (fun x : ℂ => ∫ v : ℂ, f x v) W ∧
      ∀ x ∈ W, ∀ i ≤ k, iteratedFDeriv ℝ i (fun z : ℂ => ∫ v : ℂ, f z v) x =
        ∫ v : ℂ, iteratedFDeriv ℝ i (fun z : ℂ => f z v) x := by
  have hft : HasFTaylorSeriesUpToOn (k : WithTop ℕ∞) (fun x : ℂ => ∫ v : ℂ, f x v)
      (fun x i => ∫ v : ℂ, iteratedFDeriv ℝ i (fun z : ℂ => f z v) x) W := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound hW
      (fun x hx i hi => hf_meas x hx i (by exact_mod_cast hi))
      (Filter.Eventually.of_forall fun v x hx i hi => hbound_le x hx i (by exact_mod_cast hi) v)
      (fun i hi => hbound_int i (by exact_mod_cast hi)) (Filter.Eventually.of_forall fun v => ?_)
    have hftv := ((hf_cd v).of_le (by simp : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
      |>.ftaylorSeriesWithin hW.uniqueDiffOn
    refine ⟨fun x _ => by simp [iteratedFDeriv_zero_apply], fun i _ x hx => ?_, fun i hi => ?_⟩
    · have hfd := (((hf_cd v x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (ENat.natCast_lt_of_coe_top_le_withTop le_rfl i)).hasFDerivAt
      rw [fderiv_iteratedFDeriv] at hfd; exact hfd.hasFDerivWithinAt
    · exact (hftv.cont i hi).congr fun x hx => (iteratedFDerivWithin_eq_iteratedFDeriv
        hW.uniqueDiffOn (((hf_cd v x hx).contDiffAt (hW.mem_nhds hx)).of_le (by simp)) hx).symm
  refine ⟨hft.contDiffOn, fun x hx i hi => ?_⟩
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hW.uniqueDiffOn
    (((hft.contDiffOn x hx).contDiffAt (hW.mem_nhds hx)).of_le (by exact_mod_cast hi)) hx,
    hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hW.uniqueDiffOn hx]

theorem iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt {g : ℂ → ℂ} (vs : List ℂ)
    {x : ℂ} (hg : ContDiffAt ℝ vs.length g x) :
    TauCeti.iteratedFDerivAlong ℝ vs g x = iteratedFDeriv ℝ vs.length g x (fun i => vs.get i) := by
  induction vs generalizing x with
  | nil => simp [iteratedFDeriv_zero_apply]
  | cons d vs ih =>
    have hev : TauCeti.iteratedFDerivAlong ℝ vs g =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ vs.length g y (fun i => vs.get i) :=
      ((hg.of_le (by simp)).eventually (by simp)).mono fun _ hy => ih hy
    rw [TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq]; dsimp only [List.length_cons]
    rw [(hg.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self vs.length)).iteratedFDeriv_succ_apply_left']; rfl

theorem iteratedFDerivAlong_const_mul {g : ℂ → ℂ} (vs : List ℂ) {x : ℂ} (c : ℂ)
    (hg : ContDiffAt ℝ vs.length g x) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun z : ℂ => c * g z) x =
      c * TauCeti.iteratedFDerivAlong ℝ vs g x := by
  change TauCeti.iteratedFDerivAlong ℝ vs ((ContinuousLinearMap.mul ℝ ℂ c) ∘ g) x = _
  rw [iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt vs
      ((ContinuousLinearMap.mul ℝ ℂ c).contDiff.contDiffAt.comp x hg),
    (ContinuousLinearMap.mul ℝ ℂ c).iteratedFDeriv_comp_left hg le_rfl]
  change c * iteratedFDeriv ℝ vs.length g x (fun i => vs.get i) = _
  rw [← iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt vs hg]

private lemma mul_norm_iteratedFDeriv_comp_le (c : ℂ) {f : ℂ → ℂ} {x : ℂ} {i : ℕ}
    (hf : ContDiffAt ℝ i f x) :
    ‖iteratedFDeriv ℝ i (fun z : ℂ => c * f z) x‖ ≤ ‖c‖ * ‖iteratedFDeriv ℝ i f x‖ :=
  ((ContinuousLinearMap.mul ℝ ℂ c).norm_iteratedFDeriv_comp_left hf le_rfl).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c)
      fun _ => by simp) (norm_nonneg _))

private lemma continuous_compCMM (i : ℕ) :
    Continuous (fun p : (ℂ →L[ℝ] ℂ) × (ℂ [×i]→L[ℝ] ℂ) => p.1.compContinuousMultilinearMap p.2) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i => ℂ) ℂ ℂ)
    |>.isBoundedBilinearMap.continuous

/-- Parametric `C^k` differentiation of `a ↦ ∫ x, K x * F a x` with `K` supported on `S`. -/
theorem contDiffOn_integral_mul_C {S W : Set ℂ} (hS : MeasurableSet S) (hW : IsOpen W)
    {K : ℂ → ℂ} {F : ℂ → ℂ → ℂ} (k : ℕ) (hK_m : AEStronglyMeasurable K volume)
    (hK_supp : ∀ x ∉ S, K x = 0)
    (hF_cd : ContDiffOn ℝ ∞ (Function.uncurry fun x a : ℂ => F a x) (S ×ˢ W))
    {bound : ℂ → ℝ} (hbd_int : Integrable bound volume) (hbd_nn : ∀ x : ℂ, 0 ≤ bound x)
    (hbd_le : ∀ a ∈ W, ∀ i ≤ k, ∀ x ∈ S,
      ‖K x‖ * ‖iteratedFDeriv ℝ i (fun a' => F a' x) a‖ ≤ bound x) :
    ContDiffOn ℝ k (fun a => ∫ x, K x * F a x) W ∧
      (∀ a ∈ W, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun a' => ∫ x, K x * F a' x) a‖ ≤ ∫ x, bound x) ∧
      ∀ a ∈ W, ∀ vs : List ℂ, vs.length ≤ k →
        TauCeti.iteratedFDerivAlong ℝ vs (fun a' => ∫ x, K x * F a' x) a =
          ∫ x, K x * TauCeti.iteratedFDerivAlong ℝ vs (fun a' => F a' x) a := by
  have hF_x : ∀ x ∈ S, ContDiffOn ℝ ∞ (fun a => F a x) W := fun x hx =>
    hF_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun a ha => ⟨hx, ha⟩
  have hcd_all : ∀ x : ℂ, ContDiffOn ℝ ∞ (fun a => K x * F a x) W := fun x => by
    by_cases hx : x ∈ S
    · exact contDiffOn_const.mul (hF_x x hx)
    · rw [show (fun a => K x * F a x) = fun _ => 0 by ext a; simp [hK_supp x hx]]
      exact contDiffOn_const
  have hmeas : ∀ a ∈ W, ∀ i ≤ k,
      AEStronglyMeasurable (fun x => iteratedFDeriv ℝ i (fun a' => K x * F a' x) a) volume := by
    intro a ha i _
    rw [show (fun x => iteratedFDeriv ℝ i (fun a' => K x * F a' x) a) =
        Set.indicator S (fun x => (ContinuousLinearMap.mul ℝ ℂ (K x)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ i (fun a' => F a' x) a)) by
      funext x; by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        exact (ContinuousLinearMap.mul ℝ ℂ (K x)).iteratedFDeriv_comp_left
          (((hF_x x hx a ha).contDiffAt (hW.mem_nhds ha)).of_le (by simp)) le_rfl
      · rw [Set.indicator_of_notMem hx, show (fun a' => K x * F a' x) = 0 from funext fun _ => by
          simp [hK_supp x hx], iteratedFDeriv_zero_apply_zero],
      aestronglyMeasurable_indicator_iff hS]
    exact (continuous_compCMM i).comp_aestronglyMeasurable
      (((ContinuousLinearMap.mul ℝ ℂ).continuous.comp_aestronglyMeasurable hK_m.restrict).prodMk
        (((contDiffOn_iteratedFDeriv_snd hW hF_cd i).continuousOn.comp
          (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, ha⟩).aestronglyMeasurable
          hS))
  have hle : ∀ a ∈ W, ∀ i ≤ k, ∀ x : ℂ,
      ‖iteratedFDeriv ℝ i (fun a' => K x * F a' x) a‖ ≤ bound x := fun a ha i hi x => by
    by_cases hx : x ∈ S
    · exact (mul_norm_iteratedFDeriv_comp_le (K x)
        (((hF_x x hx a ha).contDiffAt (hW.mem_nhds ha)).of_le (by simp))).trans
        (hbd_le a ha i hi x hx)
    · rw [show (fun a' => K x * F a' x) = 0 from funext fun _ => by simp [hK_supp x hx],
        iteratedFDeriv_zero_apply_zero, norm_zero]; exact hbd_nn x
  obtain ⟨hcd, hiter⟩ := contDiffOn_integral_C hW k hcd_all hmeas (fun _ => bound)
    (fun _ _ => hbd_int) hle
  refine ⟨hcd, fun a ha i hi => ?_, fun a ha vs hvs => ?_⟩
  · rw [hiter a ha i hi]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbd_int
      (Filter.Eventually.of_forall fun x => hle a ha i hi x))
  · rw [iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt vs
        (((hcd a ha).contDiffAt (hW.mem_nhds ha)).of_le (by exact_mod_cast hvs)),
      hiter a ha vs.length hvs]
    let ev : (ℂ [×vs.length]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin vs.length => ℂ) ℂ (fun i => vs.get i)
    change ev (∫ x, iteratedFDeriv ℝ vs.length (fun a' => K x * F a' x) a) = _
    rw [← ev.integral_comp_comm (hbd_int.mono' (hmeas a ha vs.length hvs)
      (Filter.Eventually.of_forall fun x => hle a ha vs.length hvs x))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); dsimp only
    by_cases hx : x ∈ S
    · change iteratedFDeriv ℝ vs.length (fun a' => K x * F a' x) a (fun j => vs.get j) = _
      rw [← iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt vs
          (((hcd_all x a ha).contDiffAt (hW.mem_nhds ha)).of_le (by simp)),
        iteratedFDerivAlong_const_mul vs (K x)
          (((hF_x x hx a ha).contDiffAt (hW.mem_nhds ha)).of_le (by simp))]
    · rw [show (fun a' => K x * F a' x) = 0 from funext fun _ => by simp [hK_supp x hx],
        iteratedFDeriv_zero_apply_zero, hK_supp x hx, zero_mul]; rfl

/-- Regularized 1D convolution kernel with an explicit smooth cutoff `ρ` and shift order `m`. -/
noncomputable def twistedKernelRepPos1DWith (ρ : ℂ → ℝ) (m : ℕ) (a s y : ℂ) : ℂ :=
  (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * ((1 - ρ x : ℝ) : ℂ) * quadExpEC (-a⁻¹) (x + y)) +
    rieszShiftCoeff (-2 - s) m *
      ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
        (funLaplacian^[m] (fun u : ℂ => ((ρ u : ℝ) : ℂ) * quadExpEC (-a⁻¹) (u + y))) x

/-- Proposition B.6 (`PropDefineg`) regularized 1D convolution kernel `g(a, s, y)` for `Re s > 0`,
`s ∉ 2ℤ`, `a ≠ 0`. -/
noncomputable def twistedKernelRepPos1D (a s y : ℂ) : ℂ :=
  twistedKernelRepPos1DWith cutoffNear0 (Nat.floor (s.re / 2) + 1) a s y

theorem twistedKernelRepPos1DWith_def (ρ : ℂ → ℝ) (m : ℕ) (a s y : ℂ) :
    twistedKernelRepPos1DWith ρ m a s y =
      (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * ((1 - ρ x : ℝ) : ℂ) * quadExpEC (-a⁻¹) (x + y)) +
        rieszShiftCoeff (-2 - s) m *
          ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
            (funLaplacian^[m] (fun u : ℂ => ((ρ u : ℝ) : ℂ) * quadExpEC (-a⁻¹) (u + y))) x := by rfl

theorem twistedKernelRepPos1D_def (a s y : ℂ) :
    twistedKernelRepPos1D a s y =
      twistedKernelRepPos1DWith cutoffNear0 (Nat.floor (s.re / 2) + 1) a s y := by rfl

theorem nearFun_contDiff_hasCompactSupport {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_cs : HasCompactSupport ρ) (b y : ℂ) :
    ContDiff ℝ ∞ (fun u : ℂ => ((ρ u : ℝ) : ℂ) * quadExpEC b (u + y)) ∧
      HasCompactSupport (fun u : ℂ => ((ρ u : ℝ) : ℂ) * quadExpEC b (u + y)) :=
  ⟨(Complex.ofRealCLM.contDiff.comp hρ_cd).mul
    ((hasTemperateGrowth_quadExpEC b).1.comp (contDiff_id.add contDiff_const)),
    (hρ_cs.comp_left Complex.ofReal_zero).mul_right⟩

theorem twistedKernelRepPos1DWith_eq_far_add_riesz {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_cs : HasCompactSupport ρ) {m : ℕ} {a s : ℂ} (hm : s.re < 2 * (m : ℝ)) (y : ℂ) :
    let h := nearFun_contDiff_hasCompactSupport hρ_cd hρ_cs (-a⁻¹) y
    twistedKernelRepPos1DWith ρ m a s y =
      (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * ((1 - ρ x : ℝ) : ℂ) * quadExpEC (-a⁻¹) (x + y)) +
        rieszDistC (-2 - s) (compactSmoothToSchwartz _ h.1 h.2) := by
  intro h
  rw [twistedKernelRepPos1DWith, rieszDistC_eq_shift_integral (-2 - s) (by simp; linarith)]
  congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rw [← funLaplacian_iterate_schwartz]; rfl

/-- Independence of the regularization order `m` in `twistedKernelRepPos1D` when `Re s < 2m`. -/
theorem twistedKernelRepPos1D_eq_any_m (a : ℂ) {s : ℂ} {m : ℕ} (hm : s.re < 2 * (m : ℝ)) (y : ℂ) :
    twistedKernelRepPos1D a s y = twistedKernelRepPos1DWith cutoffNear0 m a s y := by
  have hm0 : s.re < 2 * ((Nat.floor (s.re / 2) + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.lt_floor_add_one (s.re / 2)]
  rw [twistedKernelRepPos1D,
    twistedKernelRepPos1DWith_eq_far_add_riesz cutoffNear0_contDiff cutoffNear0_hasCompactSupport
      hm0 y,
    twistedKernelRepPos1DWith_eq_far_add_riesz cutoffNear0_contDiff cutoffNear0_hasCompactSupport
      hm y]

theorem integrable_farTerm_1D {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_cs : HasCompactSupport ρ) (hρ_one : ρ =ᶠ[𝓝 (0 : ℂ)] 1) {s : ℂ} (hs : 0 < s.re)
    (b y : ℂ) :
    Integrable (fun x : ℂ => ((‖x‖ : ℂ) ^ (-2 - s)) * ((1 - ρ x : ℝ) : ℂ) * quadExpEC b (x + y))
      volume := by
  obtain ⟨r, hr, hr_one⟩ := Metric.eventually_nhds_iff.mp hρ_one
  obtain ⟨Cρ, hCρ⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
  refine ((integrable_indicator_iff measurableSet_ball.compl).mpr
    ((integrableOn_compl_ball_norm_rpow (α := -2 - s.re) (by linarith) hr).const_mul
      (1 + max Cρ 0))).mono'
    (((measurable_norm_cpow (-2 - s)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (continuous_const.sub hρ_cd.continuous)).aestronglyMeasurable)
      |>.mul ((continuous_quadExpEC b).comp (continuous_id.add continuous_const)
        ).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.ball (0 : ℂ) r
  · simp [hr_one (by simpa [Metric.mem_ball] using hx),
      Set.indicator_of_notMem (show x ∉ (Metric.ball (0 : ℂ) r)ᶜ from not_not.mpr hx)]
  · have hne : x ≠ 0 := fun h0 => hx (by simpa [h0] using hr)
    rw [Set.indicator_of_mem hx, norm_mul, norm_mul, norm_quadExpEC, mul_one,
      norm_cpow_of_ne_zero hne, Complex.norm_real, Real.norm_eq_abs,
      show (-2 - s).re = -2 - s.re by simp]
    have h1ρ : |1 - ρ x| ≤ 1 + max Cρ 0 := (abs_sub 1 (ρ x)).trans
      (by rw [abs_one]; linarith [show |ρ x| ≤ Cρ by simpa [Real.norm_eq_abs] using hCρ x,
        le_max_left Cρ 0])
    exact (mul_le_mul_of_nonneg_left h1ρ (Real.rpow_nonneg (norm_nonneg x) _)).trans_eq
      (mul_comm _ _)

/-- Independence of the smooth compactly supported cutoff `ρ` (with `ρ = 1` near `0`) in
`twistedKernelRepPos1D`. -/
theorem twistedKernelRepPos1D_indep_cutoff (a : ℂ) {s : ℂ} (hs_re : 0 < s.re)
    (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) {m : ℕ} (hm : s.re < 2 * (m : ℝ)) {ρ : ℂ → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ) (hρ_one : ρ =ᶠ[𝓝 (0 : ℂ)] 1) (y : ℂ) :
    twistedKernelRepPos1D a s y = twistedKernelRepPos1DWith ρ m a s y := by
  have h1 := nearFun_contDiff_hasCompactSupport cutoffNear0_contDiff cutoffNear0_hasCompactSupport
    (-a⁻¹) y
  have h2 := nearFun_contDiff_hasCompactSupport hρ_cd hρ_cs (-a⁻¹) y
  let φ₁ : 𝓢(ℂ, ℂ) := compactSmoothToSchwartz _ h1.1 h1.2
  let φ₂ : 𝓢(ℂ, ℂ) := compactSmoothToSchwartz _ h2.1 h2.2
  have h0_notMem : (0 : ℂ) ∉ tsupport ((φ₁ - φ₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one, hρ_one] with x hx hxρ
    change ((cutoffNear0 x : ℝ) : ℂ) * quadExpEC (-a⁻¹) (x + y) -
      ((ρ x : ℝ) : ℂ) * quadExpEC (-a⁻¹) (x + y) = 0
    simp [cutoffNear0_eq_one_of_norm_le (by simpa [Metric.mem_closedBall] using hx), hxρ]
  have hfar1 := integrable_farTerm_1D cutoffNear0_contDiff cutoffNear0_hasCompactSupport
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one) fun _ hx =>
      cutoffNear0_eq_one_of_norm_le (by simpa [Metric.mem_closedBall] using hx)) hs_re (-a⁻¹) y
  have hfar2 := integrable_farTerm_1D hρ_cd hρ_cs hρ_one hs_re (-a⁻¹) y
  rw [twistedKernelRepPos1D_eq_any_m a hm y,
    twistedKernelRepPos1DWith_eq_far_add_riesz cutoffNear0_contDiff cutoffNear0_hasCompactSupport
      hm y, twistedKernelRepPos1DWith_eq_far_add_riesz hρ_cd hρ_cs hm y]
  have hsub : rieszDistC (-2 - s) φ₁ - rieszDistC (-2 - s) φ₂ =
      ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * (φ₁ - φ₂) x := by
    rw [← map_sub, (rieszDistC_eq_integral_of_notMem_tsupport (neg_two_sub_not_evenNegInt hs)
      h0_notMem).2]
  have hfar_sub :
      (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * ((1 - ρ x : ℝ) : ℂ) * quadExpEC (-a⁻¹) (x + y)) -
      (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * ((1 - cutoffNear0 x : ℝ) : ℂ) * quadExpEC (-a⁻¹) (x + y)) =
        ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * (φ₁ - φ₂) x := by
    rw [← integral_sub hfar2 hfar1]; congr 1; ext x
    change _ = ((‖x‖ : ℂ) ^ (-2 - s)) * (((cutoffNear0 x : ℝ) : ℂ) * quadExpEC (-a⁻¹) (x + y) -
      ((ρ x : ℝ) : ℂ) * quadExpEC (-a⁻¹) (x + y))
    push_cast; ring
  linear_combination hsub - hfar_sub

private lemma twistedKernelRepPos1D_shifted (a : ℂ) {s : ℂ} (hs_re : 0 < s.re)
    (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) {m : ℕ} (hm : s.re < 2 * (m : ℝ)) {y₀ y : ℂ}
    (hy : ‖y - y₀‖ < 1 / 2) :
    twistedKernelRepPos1D a s y =
      (∫ v : ℂ, ((‖v - y‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v) +
      rieszShiftCoeff (-2 - s) m *
        ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
          (funLaplacian^[m] (fun v : ℂ => (cutoffNear0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v))
            (x + y) := by
  let ρ_s : ℂ → ℝ := fun x => cutoffNear0 (x + (y - y₀))
  have hρ_cd : ContDiff ℝ ∞ ρ_s := cutoffNear0_contDiff.comp (contDiff_id.add contDiff_const)
  have hρ_cs : HasCompactSupport ρ_s :=
    cutoffNear0_hasCompactSupport.comp_homeomorph (Homeomorph.addRight (y - y₀))
  have hρ_one : ρ_s =ᶠ[𝓝 (0 : ℂ)] 1 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
      fun x hx => cutoffNear0_eq_one_of_norm_le <| (norm_add_le _ _).trans <| by
        linarith [show ‖x‖ < 1 / 2 by simpa [Metric.mem_ball] using hx]
  rw [twistedKernelRepPos1D_indep_cutoff a hs_re hs hm hρ_cd hρ_cs hρ_one y,
    twistedKernelRepPos1DWith]
  congr 1
  · rw [← integral_add_right_eq_self (f := fun v : ℂ =>
      ((‖v - y‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v) y]
    congr 1; funext x; simp [ρ_s, cutoffFar0, cutoffNear0, add_sub_assoc]
  · congr 2; funext x
    have hcd : ContDiff ℝ ∞ (fun v : ℂ => (cutoffNear0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v) :=
      (Complex.ofRealCLM.contDiff.comp (cutoffNear0_contDiff.comp (contDiff_id.sub contDiff_const)))
        |>.mul (hasTemperateGrowth_quadExpEC (-a⁻¹)).1
    rw [← funLaplacian_iterate_comp_add_right m hcd y x,
      show (fun u : ℂ => ((ρ_s u : ℝ) : ℂ) * quadExpEC (-a⁻¹) (u + y)) =
        fun u => (cutoffNear0 (u + y - y₀) : ℂ) * quadExpEC (-a⁻¹) (u + y) from
        funext fun u => by simp [ρ_s, add_sub_assoc]]

private lemma contDiff_integral_mul_translate {k G : ℂ → ℂ} (hk : Integrable k volume)
    (hG_cd : ContDiff ℝ ∞ G) (hG_cs : HasCompactSupport G) :
    ContDiff ℝ ∞ (fun y : ℂ => ∫ x : ℂ, k x * G (x + y)) ∧
      ∀ (vs : List ℂ) (y : ℂ),
        TauCeti.iteratedFDerivAlong ℝ vs (fun z : ℂ => ∫ x : ℂ, k x * G (x + z)) y =
          ∫ x : ℂ, k x * TauCeti.iteratedFDerivAlong ℝ vs G (x + y) := by
  have hprop : ∀ n : ℕ, ContDiffOn ℝ n (fun y : ℂ => ∫ x : ℂ, k x * G (x + y)) Set.univ ∧
      ∀ (vs : List ℂ) (y : ℂ), vs.length ≤ n →
        TauCeti.iteratedFDerivAlong ℝ vs (fun z : ℂ => ∫ x : ℂ, k x * G (x + z)) y =
          ∫ x : ℂ, k x * TauCeti.iteratedFDerivAlong ℝ vs G (x + y) := fun n => by
    obtain ⟨CG, _, hCG⟩ := hG_cs.exists_bound_iteratedFDeriv_of_contDiff
      (hG_cd.of_le (by simp : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    have hF_cd : ContDiffOn ℝ ∞ (Function.uncurry fun x y : ℂ => G (x + y))
        (Set.univ ×ˢ Set.univ) := (hG_cd.comp (contDiff_fst.add contDiff_snd)).contDiffOn
    have h := contDiffOn_integral_mul_C (F := fun y x => G (x + y)) MeasurableSet.univ isOpen_univ n
      hk.aestronglyMeasurable (fun _ h => (h trivial).elim) hF_cd (hk.norm.const_mul CG)
      (fun x => mul_nonneg (by positivity) (norm_nonneg _))
      fun y _ i hi x _ => by
        rw [show (fun z => G (x + z)) = fun z => G (z + x) by ext z; rw [add_comm],
          iteratedFDeriv_comp_add_right]
        exact (mul_le_mul_of_nonneg_left (hCG i hi (y + x)) (norm_nonneg _)).trans_eq (mul_comm _ _)
    refine ⟨h.1, fun vs y hvs => (h.2.2 y trivial vs hvs).trans <| integral_congr_ae <|
      Filter.Eventually.of_forall fun x => congrArg (k x * ·) <| by
        simpa using TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt
          (fun z => (hasFDerivAt_id z).const_add x) hG_cd vs (by simp) y⟩
  exact ⟨contDiff_infty.mpr fun n => contDiffOn_univ.mp (hprop n).1,
    fun vs y => (hprop vs.length).2 vs y le_rfl⟩

private lemma twistedKernelRepPos1D_far_smooth_and_deriv {a s : ℂ} (hs_re : 0 < s.re) (y₀ : ℂ) :
    let F_far : ℂ → ℂ → ℂ := fun y v =>
      ((‖v - y‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v
    (∀ k : ℕ, ContDiffOn ℝ k (fun y : ℂ => ∫ v : ℂ, F_far y v) (Metric.ball y₀ (1 / 2))) ∧
      ∀ vs : List ℂ,
        TauCeti.iteratedFDerivAlong ℝ vs (fun y : ℂ => ∫ v : ℂ, F_far y v) y₀ =
          ∫ v : ℂ, TauCeti.iteratedFDerivAlong ℝ vs (fun w : ℂ => (‖v - w‖ : ℂ) ^ (-2 - s)) y₀ *
            (cutoffFar0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v := by
  intro F_far
  let S : Set ℂ := (Metric.ball y₀ 1)ᶜ; let W : Set ℂ := Metric.ball y₀ (1 / 2)
  let K : ℂ → ℂ := fun v => (cutoffFar0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v
  have hrew : ∀ y : ℂ, (fun v => F_far y v) = fun v => K v * ((‖v - y‖ : ℂ) ^ (-2 - s)) :=
    fun y => funext fun v => by simp [F_far, K]; ring
  simp_rw [hrew]
  have hK_m : AEStronglyMeasurable K volume :=
    ((Complex.continuous_ofReal.comp ((continuous_const.sub cutoffNear0_contDiff.continuous).comp
      (continuous_id.sub continuous_const))).mul (continuous_quadExpEC (-a⁻¹))).aestronglyMeasurable
  have hK_supp : ∀ v ∉ S, K v = 0 := fun v hv => by
    simp [K, cutoffFar0_eq_zero_of_norm_le
      (by simpa [S, Metric.mem_ball, dist_eq_norm] using hv : ‖v - y₀‖ < 1).le]
  have hF_cd : ContDiffOn ℝ ∞ (Function.uncurry fun v y : ℂ => (‖v - y‖ : ℂ) ^ (-2 - s))
      (S ×ˢ W) := contDiffOn_norm_cpow_prod.comp
    (contDiffOn_const.prodMk (contDiffOn_fst.sub contDiffOn_snd)) fun ⟨v, y⟩ ⟨hv, hy⟩ =>
      ⟨trivial, sub_ne_zero.mpr fun h => by
        dsimp only at hv hy h; subst h
        linarith [show 1 ≤ ‖v - y₀‖ by simpa [S, Metric.mem_ball, dist_eq_norm] using hv,
          show ‖v - y₀‖ < 1 / 2 by simpa [W, Metric.mem_ball, dist_eq_norm] using hy]⟩
  choose M hM0 hM using fun i : ℕ => by simpa using norm_iteratedFDeriv_norm_sub_cpow_le i (-2 - s)
  have hstep : ∀ k : ℕ, ContDiffOn ℝ k (fun y => ∫ v, K v * (‖v - y‖ : ℂ) ^ (-2 - s)) W ∧
      ∀ vs : List ℂ, vs.length ≤ k →
        TauCeti.iteratedFDerivAlong ℝ vs (fun y => ∫ v, K v * (‖v - y‖ : ℂ) ^ (-2 - s)) y₀ =
          ∫ v, K v * TauCeti.iteratedFDerivAlong ℝ vs (fun w => (‖v - w‖ : ℂ) ^ (-2 - s)) y₀ :=
    fun k => by
      let CM : ℝ := (Finset.range (k + 1)).sup' ⟨0, by simp⟩ fun i => M i * (2 : ℝ) ^ (2 + s.re + i)
      have hCM0 : 0 ≤ CM := (mul_nonneg (hM0 0) (by positivity)).trans
        (Finset.le_sup' (fun i => M i * (2 : ℝ) ^ (2 + s.re + i))
          (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
      let bd : ℂ → ℝ := Set.indicator S (fun v => CM * ‖v - y₀‖ ^ (-2 - s.re))
      have hbd_int : Integrable bd volume := by
        have hcomp := (measurePreserving_sub_right volume y₀).integrableOn_comp_preimage
          (MeasurableEquiv.subRight y₀).measurableEmbedding (s := (Metric.ball (0 : ℂ) 1)ᶜ)
          (f := fun u : ℂ => ‖u‖ ^ (-2 - s.re))
          |>.mpr (integrableOn_compl_ball_norm_rpow (α := -2 - s.re) (by linarith) zero_lt_one)
        rw [show (fun x : ℂ => x - y₀) ⁻¹' (Metric.ball (0 : ℂ) 1)ᶜ = S by
          ext v; simp [S, Metric.mem_ball, dist_eq_norm]] at hcomp
        exact (integrable_indicator_iff measurableSet_ball.compl).mpr (hcomp.const_mul _)
      have h := contDiffOn_integral_mul_C measurableSet_ball.compl Metric.isOpen_ball k hK_m
        hK_supp (F := fun y v => (‖v - y‖ : ℂ) ^ (-2 - s)) hF_cd hbd_int
        (fun x => Set.indicator_nonneg (fun _ _ => mul_nonneg hCM0
          (Real.rpow_nonneg (norm_nonneg _) _)) x) fun y hy i hi v hv => by
          have hv1 : 1 ≤ ‖v - y₀‖ := by simpa [S, Metric.mem_ball, dist_eq_norm] using hv
          have hy1 : ‖y - y₀‖ < 1 / 2 := by simpa [W, Metric.mem_ball, dist_eq_norm] using hy
          have hvy_ge : ‖v - y₀‖ / 2 ≤ ‖v - y‖ := by
            have := norm_sub_norm_le (v - y₀) (y - y₀)
            rw [show (v - y₀) - (y - y₀) = v - y by ring] at this; linarith
          have hvy : v ≠ y := fun h0 => by subst h0; linarith
          have hKv : ‖K v‖ ≤ 1 := by
            rw [norm_mul, norm_quadExpEC, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact abs_cutoffFar0_le_one _
          have hpow : ‖v - y‖ ^ (-2 - s.re - i) ≤
              (2 : ℝ) ^ (2 + s.re + i) * ‖v - y₀‖ ^ (-2 - s.re) := by
            have h1 := Real.rpow_le_rpow_of_nonpos (by linarith) hvy_ge
              (by linarith : -2 - s.re - i ≤ 0)
            rw [Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv,
              ← Real.rpow_neg zero_le_two, neg_sub,
              show (i : ℝ) - (-2 - s.re) = 2 + s.re + i by ring, mul_comm] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv1
              (by linarith [Nat.cast_nonneg (α := ℝ) i])) (by positivity))
          dsimp only [bd]; rw [Set.indicator_of_mem hv]
          refine (mul_le_mul hKv (hM i v y hvy) (norm_nonneg _) zero_le_one).trans ?_
          rw [one_mul]; refine (mul_le_mul_of_nonneg_left hpow (hM0 i)).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun i => M i * (2 : ℝ) ^ (2 + s.re + i))
            (Finset.mem_range.mpr (by omega))) (Real.rpow_nonneg (norm_nonneg _) _)
      exact ⟨h.1, fun vs hvs => h.2.2 y₀ (Metric.mem_ball_self (by norm_num)) vs hvs⟩
  refine ⟨fun k => (hstep k).1, fun vs => ((hstep vs.length).2 vs le_rfl).trans <|
    integral_congr_ae <| Filter.Eventually.of_forall fun v => by dsimp only [K]; ring⟩

theorem twistedKernelRepPos1D_y_smooth_and_deriv {a s : ℂ} (hs_re : 0 < s.re)
    (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) {m : ℕ} (hm : s.re < 2 * (m : ℝ)) (y₀ : ℂ) :
    ContDiffAt ℝ ∞ (fun y : ℂ => twistedKernelRepPos1D a s y) y₀ ∧
      ∀ vs : List ℂ,
        TauCeti.iteratedFDerivAlong ℝ vs (fun y : ℂ => twistedKernelRepPos1D a s y) y₀ =
          (∫ x : ℂ, TauCeti.iteratedFDerivAlong ℝ vs (fun w : ℂ => (‖x - w‖ : ℂ) ^ (-2 - s)) 0 *
              (cutoffFar0 x : ℂ) * quadExpEC (-a⁻¹) (x + y₀)) +
          rieszShiftCoeff (-2 - s) m *
            ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
              TauCeti.iteratedFDerivAlong ℝ vs
                (funLaplacian^[m] (fun u : ℂ => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + y₀)))
                x := by
  let W : Set ℂ := Metric.ball y₀ (1 / 2)
  have hW : IsOpen W := Metric.isOpen_ball; have hy₀W : y₀ ∈ W := Metric.mem_ball_self (by norm_num)
  let G_m : ℂ → ℂ :=
    funLaplacian^[m] (fun v : ℂ => (cutoffNear0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v)
  have hG_cd : ContDiff ℝ ∞ G_m := contDiff_funLaplacian_iterate m <|
    (Complex.ofRealCLM.contDiff.comp (cutoffNear0_contDiff.comp (contDiff_id.sub contDiff_const)))
      |>.mul (hasTemperateGrowth_quadExpEC (-a⁻¹)).1
  have hG_supp : ∀ z : ℂ, 2 < ‖z - y₀‖ → G_m z = 0 := fun z hz => by
    by_contra hnz
    refine notMem_tsupport_iff_eventuallyEq.mpr (Filter.eventually_of_mem
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hz)
      fun w hw => ?_) (tsupport_funLaplacian_iterate_subset m _ (subset_tsupport _ hnz))
    have hw' : 2 ≤ ‖w - y₀‖ := le_of_lt hw
    change ((cutoffNear0 (w - y₀) : ℝ) : ℂ) * quadExpEC (-a⁻¹) w = 0
    rw [cutoffNear0_eq_zero_of_le_norm hw']; simp
  have hG_cs : HasCompactSupport G_m := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall y₀ 2) fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm]; by_contra hgt; push Not at hgt
      exact hz (hG_supp z hgt)
  let k_near : ℂ → ℂ := Set.indicator (Metric.closedBall (0 : ℂ) 3)
    (fun x : ℂ => (‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ)))
  have hk_int : Integrable k_near volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr <|
      (integrableOn_closedBall_norm_rpow (α := -2 - s.re + 2 * (m : ℝ)) (by linarith) 3).mono'
        (measurable_norm_cpow _).aestronglyMeasurable
        (ae_restrict_of_ae (ae_ne_zero_C.mono fun x hx => by rw [norm_cpow_of_ne_zero hx]; simp))
  have hfar := twistedKernelRepPos1D_far_smooth_and_deriv (a := a) hs_re y₀
  have hnear := contDiff_integral_mul_translate hk_int hG_cd hG_cs
  have hev_eq : (fun y : ℂ => twistedKernelRepPos1D a s y) =ᶠ[𝓝 y₀]
      fun y : ℂ => (∫ v : ℂ, ((‖v - y‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 (v - y₀) : ℂ) *
        quadExpEC (-a⁻¹) v) + rieszShiftCoeff (-2 - s) m * ∫ x : ℂ, k_near x * G_m (x + y) :=
    Filter.eventually_of_mem (hW.mem_nhds hy₀W) fun y hy => by
      dsimp only
      have hy' : ‖y - y₀‖ < 1 / 2 := by simpa [W, Metric.mem_ball, dist_eq_norm] using hy
      rw [twistedKernelRepPos1D_shifted a hs_re hs hm hy']
      congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [k_near]; by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 3
      · rw [Set.indicator_of_mem hx]
      · have hx3 : 3 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
        have htri := norm_sub_norm_le x (y₀ - y)
        rw [show x - (y₀ - y) = x + y - y₀ by ring, norm_sub_rev] at htri
        rw [Set.indicator_of_notMem hx, zero_mul]
        change ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * G_m (x + y) = 0
        rw [hG_supp (x + y) (by linarith), mul_zero]
  refine ⟨contDiffAt_infty.mpr fun k => ((((hfar.1 k y₀ hy₀W).contDiffAt (hW.mem_nhds hy₀W)).add
      (contDiffAt_const.mul (hnear.1.contDiffAt.of_le (by simp)))).congr_of_eventuallyEq hev_eq),
    fun vs => ?_⟩
  rw [hev_eq.iteratedFDerivAlong vs |>.self_of_nhds]
  change TauCeti.iteratedFDerivAlong ℝ vs
    ((fun y => ∫ v : ℂ, ((‖v - y‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 (v - y₀) : ℂ) *
        quadExpEC (-a⁻¹) v) +
      fun y => rieszShiftCoeff (-2 - s) m * ∫ x : ℂ, k_near x * G_m (x + y)) y₀ = _
  rw [TauCeti.iteratedFDerivAlong_add_apply_of_isOpen (hfar.1 vs.length)
      (contDiffOn_const.mul (hnear.1.contDiffOn.of_le (by simp))) hW vs le_rfl hy₀W,
    hfar.2 vs, iteratedFDerivAlong_const_mul vs _ (hnear.1.contDiffAt.of_le (by simp)),
    hnear.2 vs y₀]
  congr 1
  · rw [← integral_add_right_eq_self (f := fun v : ℂ =>
      TauCeti.iteratedFDerivAlong ℝ vs (fun w : ℂ => (‖v - w‖ : ℂ) ^ (-2 - s)) y₀ *
        (cutoffFar0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v) y₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [add_sub_cancel_right]; by_cases hx : ‖x‖ ≤ 1
    · simp [cutoffFar0_eq_zero_of_norm_le hx]
    · push Not at hx; have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; linarith
      rw [iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt vs
            ((contDiffAt_norm_sub_cpow (by simpa using hx0) (-2 - s)).of_le (by simp)),
        iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt vs
            ((contDiffAt_norm_sub_cpow hx0 (-2 - s)).of_le (by simp)),
        show (fun w : ℂ => (‖x + y₀ - w‖ : ℂ) ^ (-2 - s)) =
          fun w => (fun u : ℂ => (‖x - u‖ : ℂ) ^ (-2 - s)) (w + (-y₀)) by
          ext w; simp [sub_eq_add_neg]; ring_nf,
        iteratedFDeriv_comp_add_right (f := fun u : ℂ => (‖x - u‖ : ℂ) ^ (-2 - s)) vs.length (-y₀),
        add_neg_cancel]
  · congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); dsimp only [k_near]
    have hshift : TauCeti.iteratedFDerivAlong ℝ vs G_m (x + y₀) =
        TauCeti.iteratedFDerivAlong ℝ vs
          (funLaplacian^[m] (fun u : ℂ => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + y₀))) x := by
      rw [← show TauCeti.iteratedFDerivAlong ℝ vs (fun u : ℂ => G_m (u + y₀)) x =
          TauCeti.iteratedFDerivAlong ℝ vs G_m (x + y₀) by
        simpa using TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt
          (fun z => (hasFDerivAt_id z).add_const y₀) hG_cd vs (by simp) x]
      congr 1; ext u; dsimp only [G_m]
      have hcd : ContDiff ℝ ∞ (fun v : ℂ => (cutoffNear0 (v - y₀) : ℂ) * quadExpEC (-a⁻¹) v) :=
        (Complex.ofRealCLM.contDiff.comp (cutoffNear0_contDiff.comp
          (contDiff_id.sub contDiff_const))).mul (hasTemperateGrowth_quadExpEC (-a⁻¹)).1
      rw [← funLaplacian_iterate_comp_add_right m hcd y₀ u]; simp only [add_sub_cancel_right]
    by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 3
    · rw [Set.indicator_of_mem hx, hshift]
    · have hx3 : 3 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have h0 : G_m =ᶠ[𝓝 (x + y₀)] 0 := Filter.eventually_of_mem
        ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (by simpa using lt_trans (by norm_num : (2 : ℝ) < 3) hx3)) fun z hz => hG_supp z hz
      rw [Set.indicator_of_notMem hx, zero_mul, ← hshift,
        TauCeti.iteratedFDerivAlong_eq_zero_of_eventuallyEq_zero h0, mul_zero]

/-- Proposition B.6 (`PropDefineg`), smoothness in `y`: for `Re s > 0`, `s ∉ 2ℤ`,
`y ↦ twistedKernelRepPos1D a s y` is smooth on `ℂ`. -/
theorem propDefineg_smooth_y_1D {a s : ℂ} (hs_re : 0 < s.re) (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    ContDiff ℝ ∞ (fun y : ℂ => twistedKernelRepPos1D a s y) :=
  contDiff_iff_contDiffAt.mpr fun y₀ =>
    (twistedKernelRepPos1D_y_smooth_and_deriv hs_re hs
      (by push_cast; linarith [Nat.lt_floor_add_one (s.re / 2)] :
        s.re < 2 * ((Nat.floor (s.re / 2) + 1 : ℕ) : ℝ)) y₀).1

private lemma hasTemperateGrowth_fderiv_snd_snd {F : ℂ × ℂ × ℂ → ℂ} (hF : F.HasTemperateGrowth)
    (d : ℂ) : (fun p : ℂ × ℂ × ℂ =>
      fderiv ℝ (fun u : ℂ => F (p.1, p.2.1, u)) p.2.2 d).HasTemperateGrowth := by
  have heq : (fun p : ℂ × ℂ × ℂ => fderiv ℝ (fun u : ℂ => F (p.1, p.2.1, u)) p.2.2 d) =
      fun p => fderiv ℝ F p ((0 : ℂ), (0 : ℂ), d) := by
    ext ⟨b, y, x⟩
    have hcomp : HasFDerivAt (fun u : ℂ => F (b, y, u))
        ((fderiv ℝ F (b, y, x)).comp ((0 : ℂ →L[ℝ] ℂ).prod ((0 : ℂ →L[ℝ] ℂ).prod
          (ContinuousLinearMap.id ℝ ℂ)))) x :=
      (hF.1.differentiable (by simp) (b, y, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const b x).prodMk ((hasFDerivAt_const y x).prodMk (hasFDerivAt_id x)))
    rw [hcomp.fderiv]; simp
  rw [heq]; exact hF.fderiv_apply ((0 : ℂ), (0 : ℂ), d)

theorem hasTemperateGrowth_near_deriv (m : ℕ) (vs : List ℂ) :
    (fun p : ℂ × ℂ × ℂ => TauCeti.iteratedFDerivAlong ℝ vs
      (funLaplacian^[m] (fun u : ℂ => (cutoffNear0 u : ℂ) * quadExpEC p.1 (u + p.2.1)))
      p.2.2).HasTemperateGrowth := by
  have hbase : (fun p : ℂ × ℂ × ℂ => (cutoffNear0 p.2.2 : ℂ) * quadExpEC p.1 (p.2.2 + p.2.1)
      ).HasTemperateGrowth :=
    ((compactSmoothToSchwartz (fun u => (cutoffNear0 u : ℂ))
      (Complex.ofRealCLM.contDiff.comp cutoffNear0_contDiff)
      (cutoffNear0_hasCompactSupport.comp_left Complex.ofReal_zero)).hasTemperateGrowth.comp
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
          (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))).hasTemperateGrowth)
      |>.mul (hasTemperateGrowth_quadExpEC_prod.comp
        ((ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).prod
          (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))) +
            ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))))
          ).hasTemperateGrowth)
  have hstep : ∀ (ds : List ℂ) {F : ℂ × ℂ × ℂ → ℂ}, F.HasTemperateGrowth →
      (fun p : ℂ × ℂ × ℂ => TauCeti.iteratedFDerivAlong ℝ ds (fun u => F (p.1, p.2.1, u)) p.2.2
      ).HasTemperateGrowth := fun ds => by
    induction ds with
    | nil => intro _ hF; simpa using hF
    | cons d ds ih =>
      intro F hF; simpa only [TauCeti.iteratedFDerivAlong_cons_apply] using
        hasTemperateGrowth_fderiv_snd_snd (ih hF) d
  have hlap : ∀ (n : ℕ) {F : ℂ × ℂ × ℂ → ℂ}, F.HasTemperateGrowth →
      (fun p : ℂ × ℂ × ℂ => (funLaplacian^[n] (fun u => F (p.1, p.2.1, u))) p.2.2
      ).HasTemperateGrowth := fun n => by
    induction n with
    | zero => intro _ hF; simpa using hF
    | succ n ih =>
      intro F hF
      have h := (hstep [(1 : ℂ), (1 : ℂ)] (ih hF)).add (hstep [Complex.I, Complex.I] (ih hF))
      simpa only [Function.iterate_succ_apply', funLaplacian, Pi.add_def] using h
  exact hstep vs (hlap m hbase)

theorem twistedKernelRepPos1D_deriv_a_reg_and_polyGrowth {a₀ s : ℂ} (ha₀ : a₀ ≠ 0)
    (hs_re : 0 < s.re) (hs : ∀ j : ℤ, s ≠ 2 * (j : ℂ)) (vs : List ℂ) {k : ℕ}
    (hk : 2 * (k : ℝ) < s.re) :
    (∀ y : ℂ, ContDiffOn ℝ k
      (fun a : ℂ => TauCeti.iteratedFDerivAlong ℝ vs (twistedKernelRepPos1D a s) y)
      (Metric.ball a₀ (‖a₀‖ / 2))) ∧
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a ∈ Metric.ball a₀ (‖a₀‖ / 2), ∀ i ≤ k, ∀ y : ℂ,
      ‖iteratedFDeriv ℝ i
        (fun a' : ℂ => TauCeti.iteratedFDerivAlong ℝ vs (twistedKernelRepPos1D a' s) y) a‖ ≤
        C * (1 + ‖y‖) ^ N := by
  let W : Set ℂ := Metric.ball a₀ (‖a₀‖ / 2); have hW : IsOpen W := Metric.isOpen_ball
  have hne : ∀ a ∈ Metric.closedBall a₀ (‖a₀‖ / 2), a ≠ 0 := fun a ha h0 => by
    have : ‖a - a₀‖ ≤ ‖a₀‖ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha
    rw [h0, zero_sub, norm_neg] at this; linarith [norm_pos_iff.mpr ha₀]
  let m : ℕ := Nat.floor (s.re / 2) + 1
  have hm : s.re < 2 * (m : ℝ) := by
    dsimp [m]; push_cast; linarith [Nat.lt_floor_add_one (s.re / 2)]
  have hinv_cd : ContDiffOn ℝ ∞ (fun a : ℂ => -a⁻¹) W :=
    ((contDiffOn_id (𝕜 := ℂ)).inv fun a ha =>
      hne a (Metric.ball_subset_closedBall ha)).neg.restrict_scalars ℝ
  -- 1. Far integral
  let K : ℂ → ℂ := fun x =>
    TauCeti.iteratedFDerivAlong ℝ vs (fun w : ℂ => (‖x - w‖ : ℂ) ^ (-2 - s)) 0 * (cutoffFar0 x : ℂ)
  obtain ⟨MK, hMK0, hMK⟩ := norm_iteratedFDeriv_norm_sub_cpow_le vs.length (-2 - s)
  let Vp : ℝ := ∏ j : Fin vs.length, ‖vs.get j‖
  have hK_meas : AEStronglyMeasurable K volume := by
    let g : ℂ → ℂ := fun u => (‖u‖ : ℂ) ^ (-2 - s)
    let ev : (ℂ [×vs.length]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin vs.length => ℂ) ℂ (fun i => vs.get i)
    rw [show K = Set.indicator (Metric.ball (0 : ℂ) 1)ᶜ (fun x =>
        ev (((-1 : ℝ) ^ vs.length) • iteratedFDeriv ℝ vs.length g x) * (cutoffFar0 x : ℂ)) by
      ext x; by_cases hx : x ∈ Metric.ball (0 : ℂ) 1
      · simp [K, cutoffFar0_eq_zero_of_norm_le (by simpa [Metric.mem_ball] using hx : ‖x‖ < 1).le,
          Set.indicator_of_notMem (show x ∉ (Metric.ball (0 : ℂ) 1)ᶜ from not_not.mpr hx)]
      · have hx0 : x ≠ 0 := fun h => by
          have h1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
          rw [h, norm_zero] at h1; linarith
        rw [Set.indicator_of_mem hx]; dsimp only [K, ev]
        rw [iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt vs
          ((contDiffAt_norm_sub_cpow hx0 (-2 - s)).of_le (by simp)),
          iteratedFDeriv_norm_sub_cpow_eq, sub_zero]; rfl,
      aestronglyMeasurable_indicator_iff measurableSet_ball.compl]
    have hcontG : ContinuousOn (fun x : ℂ => iteratedFDeriv ℝ vs.length g x)
        (Metric.ball (0 : ℂ) 1)ᶜ :=
      (contDiffOn_iteratedFDeriv_snd (f := fun z u : ℂ => (‖u‖ : ℂ) ^ z) isOpen_ne
        contDiffOn_norm_cpow_prod vs.length).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨trivial, fun h0 => by
          have h1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
          dsimp only [id_eq] at h0; rw [h0, norm_zero] at h1; linarith⟩
    have hcontK : ContinuousOn (fun x : ℂ =>
        ev (((-1 : ℝ) ^ vs.length) • iteratedFDeriv ℝ vs.length g x) * (cutoffFar0 x : ℂ))
        (Metric.ball (0 : ℂ) 1)ᶜ :=
      (ev.continuous.comp_continuousOn (hcontG.const_smul ((-1 : ℝ) ^ vs.length))).mul
        (Complex.continuous_ofReal.comp
          (continuous_const.sub cutoffNear0_contDiff.continuous)).continuousOn
    exact hcontK.aestronglyMeasurable measurableSet_ball.compl
  choose CE hCE0 hCE using fun i : ℕ => exists_bound_iteratedFDeriv_quadExpEC_neg_inv ha₀ i
  let C_E : ℝ := (Finset.range (k + 1)).sup' ⟨0, by simp⟩ CE
  have hCE_le : ∀ i ≤ k, CE i ≤ C_E := fun i hi =>
    Finset.le_sup' CE (Finset.mem_range.mpr (by omega))
  have hCE_nn : 0 ≤ C_E := (hCE0 0).trans (hCE_le 0 (Nat.zero_le _))
  let bf : ℂ → ℝ := Set.indicator (Metric.ball (0 : ℂ) 1)ᶜ
    (fun x => MK * Vp * (C_E * (2 : ℝ) ^ (2 * k)) * ‖x‖ ^ (-2 - s.re + 2 * (k : ℝ)))
  have hbf_int : Integrable bf volume := (integrable_indicator_iff measurableSet_ball.compl).mpr <|
    (integrableOn_compl_ball_norm_rpow (α := -2 - s.re + 2 * (k : ℝ)) (by linarith)
      zero_lt_one).const_mul _
  have hfar : ∀ y : ℂ, ContDiffOn ℝ k (fun a => ∫ x, K x * quadExpEC (-a⁻¹) (x + y)) W ∧
      ∀ a ∈ W, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun a' => ∫ x, K x * quadExpEC (-a'⁻¹) (x + y)) a‖ ≤
        (∫ x, bf x) * (1 + ‖y‖) ^ (2 * k) := fun y => by
    have hF_cd : ContDiffOn ℝ ∞ (Function.uncurry fun x a : ℂ => quadExpEC (-a⁻¹) (x + y))
        (Set.univ ×ˢ W) := hasTemperateGrowth_quadExpEC_prod.1.comp_contDiffOn
      ((hinv_cd.comp contDiffOn_snd fun _ (hp : _ ∈ Set.univ ×ˢ W) => hp.2).prodMk
        (contDiffOn_fst.add contDiffOn_const))
    have h := contDiffOn_integral_mul_C MeasurableSet.univ hW k hK_meas
      (fun _ h => (h trivial).elim) (F := fun a x => quadExpEC (-a⁻¹) (x + y)) hF_cd
      (hbf_int.const_mul ((1 + ‖y‖) ^ (2 * k)))
      (fun x => mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ =>
        mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) x))
      fun a ha i hi x _ => by
        by_cases hx : x ∈ Metric.ball (0 : ℂ) 1
        · rw [show K x = 0 by simp [K, cutoffFar0_eq_zero_of_norm_le
            (by simpa [Metric.mem_ball] using hx : ‖x‖ < 1).le], norm_zero, zero_mul]
          exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ =>
            mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) x)
        · have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
          have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx1; linarith
          have hKx : ‖K x‖ ≤ MK * Vp * ‖x‖ ^ (-2 - s.re) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt vs
                ((contDiffAt_norm_sub_cpow hx0 (-2 - s)).of_le (by simp))]
            have hrp : ‖x - 0‖ ^ ((-2 - s).re - (vs.length : ℝ)) ≤ ‖x‖ ^ (-2 - s.re) := by
              rw [sub_zero]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by simp)
            have h1 : ‖iteratedFDeriv ℝ vs.length (fun w : ℂ => (‖x - w‖ : ℂ) ^ (-2 - s)) 0
                (fun j => vs.get j)‖ ≤ MK * ‖x‖ ^ (-2 - s.re) * Vp :=
              ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                (hMK x 0 hx0) (by positivity))).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hMK0) (by positivity))
            exact (mul_le_mul h1 (abs_cutoffFar0_le_one x) (abs_nonneg _) (by positivity)).trans_eq
              (by rw [mul_one]; ring)
          have hq : ‖iteratedFDeriv ℝ i (fun a' => quadExpEC (-a'⁻¹) (x + y)) a‖ ≤
              C_E * (2 : ℝ) ^ (2 * k) * ‖x‖ ^ (2 * (k : ℝ)) * (1 + ‖y‖) ^ (2 * k) := by
            refine (hCE i a ha (x + y)).trans ?_
            have hxy : 1 + ‖x + y‖ ≤ (2 * ‖x‖) * (1 + ‖y‖) := by
              have := norm_add_le x y; nlinarith [norm_nonneg y]
            have hpow : (1 + ‖x + y‖) ^ (2 * i) ≤
                (2 : ℝ) ^ (2 * k) * ‖x‖ ^ (2 * (k : ℝ)) * (1 + ‖y‖) ^ (2 * k) :=
              ((pow_le_pow_left₀ (by positivity) hxy (2 * i)).trans (pow_le_pow_right₀
                (by nlinarith [norm_nonneg y]) (by omega : 2 * i ≤ 2 * k))).trans_eq <| by
                rw [mul_pow, mul_pow, show (‖x‖ : ℝ) ^ (2 * k) = ‖x‖ ^ (2 * (k : ℝ)) by
                  rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
                    Real.rpow_natCast]]
            exact (mul_le_mul (hCE_le i hi) hpow (by positivity) hCE_nn).trans_eq (by ring)
          dsimp only [bf]; rw [Set.indicator_of_mem hx]
          exact (mul_le_mul hKx hq (norm_nonneg _) (by positivity)).trans_eq <| by
            rw [show ‖x‖ ^ (-2 - s.re + 2 * (k : ℝ)) = ‖x‖ ^ (-2 - s.re) * ‖x‖ ^ (2 * (k : ℝ)) from
              Real.rpow_add (by linarith) _ _]; ring
    exact ⟨h.1, fun a ha i hi => (h.2.1 a ha i hi).trans_eq (by rw [integral_const_mul, mul_comm])⟩
  -- 2. Near integral via HasTemperateGrowth
  let H : ℂ × ℂ × ℂ → ℂ := fun p => TauCeti.iteratedFDerivAlong ℝ vs
    (funLaplacian^[m] (fun u : ℂ => (cutoffNear0 u : ℂ) * quadExpEC p.1 (u + p.2.1))) p.2.2
  have hH_tg : H.HasTemperateGrowth := hasTemperateGrowth_near_deriv m vs
  have hH_supp : ∀ b y x : ℂ, 2 < ‖x‖ → H (b, y, x) = 0 := fun b y x hx => by
    have h0 : (fun u : ℂ => (cutoffNear0 u : ℂ) * quadExpEC b (u + y)) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
        fun u hu => by dsimp only; rw [cutoffNear0_eq_zero_of_le_norm (le_of_lt hu)]; simp
    exact TauCeti.iteratedFDerivAlong_eq_zero_of_eventuallyEq_zero
      (notMem_tsupport_iff_eventuallyEq.mp fun hmem => (notMem_tsupport_iff_eventuallyEq.mpr h0)
        (tsupport_funLaplacian_iterate_subset m _ hmem)) vs
  choose N_H C_H hC_H using fun j : ℕ => hH_tg.2 j
  let Nn : ℕ := (Finset.range (k + 1)).sup N_H
  let CH : ℝ := (Finset.range (k + 1)).sup' ⟨0, by simp⟩ fun j => max (C_H j) 0
  have hCH0 : 0 ≤ CH := (le_max_right _ _).trans
    (Finset.le_sup' (fun j => max (C_H j) 0) (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
  obtain ⟨B_inv, hB_inv⟩ := (isCompact_closedBall a₀ (‖a₀‖ / 2)).exists_bound_of_continuousOn
    (continuousOn_id.inv₀ hne).neg
  have hinv_open : ContDiffOn ℝ ∞ (fun a : ℂ => -a⁻¹) {a : ℂ | a ≠ 0} :=
    ((contDiffOn_id (𝕜 := ℂ)).inv fun _ h => h).neg.restrict_scalars ℝ
  obtain ⟨D₀, _, hD₀⟩ := (hinv_open.of_le (by simp : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    |>.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_ne
      (isCompact_closedBall a₀ (‖a₀‖ / 2)) hne
  let B₀ : ℝ := max (max B_inv 0) 2 + 1
  let C_n : ℝ := (k.factorial : ℝ) * (CH * B₀ ^ Nn) * (max 1 D₀) ^ k
  let kn : ℂ → ℂ := Set.indicator (Metric.closedBall (0 : ℂ) 2)
    (fun x => (‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ)))
  have hkn_int : Integrable kn volume := (integrable_indicator_iff measurableSet_closedBall).mpr <|
    (integrableOn_closedBall_norm_rpow (α := -2 - s.re + 2 * (m : ℝ)) (by linarith) 2).mono'
      (measurable_norm_cpow _).aestronglyMeasurable
      (ae_restrict_of_ae (ae_ne_zero_C.mono fun x hx => by rw [norm_cpow_of_ne_zero hx]; simp))
  have hnear : ∀ y : ℂ, ContDiffOn ℝ k
      (fun a => ∫ x, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * H (-a⁻¹, y, x)) W ∧
      ∀ a ∈ W, ∀ i ≤ k, ‖iteratedFDeriv ℝ i
          (fun a' => ∫ x, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * H (-a'⁻¹, y, x)) a‖ ≤
        (C_n * ∫ x, ‖kn x‖) * (1 + ‖y‖) ^ Nn := fun y => by
    have hrew : ∀ a, ∫ x, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * H (-a⁻¹, y, x) =
        ∫ x, kn x * H (-a⁻¹, y, x) := fun a => integral_congr_ae <|
      Filter.Eventually.of_forall fun x => by
        dsimp only [kn]; by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 2
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, zero_mul,
            hH_supp _ _ _ (by simpa [Metric.mem_closedBall] using hx), mul_zero]
    simp_rw [hrew]
    have hF_cd : ContDiffOn ℝ ∞ (Function.uncurry fun x a : ℂ => H (-a⁻¹, y, x)) (Set.univ ×ˢ W) :=
      hH_tg.1.comp_contDiffOn ((hinv_cd.comp contDiffOn_snd fun _ (hp : _ ∈ Set.univ ×ˢ W) =>
        hp.2).prodMk (contDiffOn_const.prodMk contDiffOn_fst))
    have h := contDiffOn_integral_mul_C MeasurableSet.univ hW k hkn_int.aestronglyMeasurable
      (fun _ h => (h trivial).elim) (F := fun a x => H (-a⁻¹, y, x)) hF_cd
      (hkn_int.norm.const_mul (C_n * (1 + ‖y‖) ^ Nn)) (fun _ => by positivity)
      fun a ha i hi x _ => by
        by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 2
        · have hx2 : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hx
          have hacb : a ∈ Metric.closedBall a₀ (‖a₀‖ / 2) := Metric.ball_subset_closedBall ha
          have hf_at : ContDiffAt ℝ i (fun a' : ℂ => (-a'⁻¹, y, x)) a :=
            ((hinv_cd a ha).contDiffAt (hW.mem_nhds ha) |>.prodMk
              (contDiffAt_const.prodMk contDiffAt_const)).of_le (by simp)
          have hH_bd : ∀ j ≤ i,
              ‖iteratedFDeriv ℝ j H (-a⁻¹, y, x)‖ ≤ CH * B₀ ^ Nn * (1 + ‖y‖) ^ Nn := fun j hj => by
            have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
            have hnb : ‖-a⁻¹‖ ≤ max B_inv 0 := (hB_inv a hacb).trans (le_max_left _ _)
            have hp_le : 1 + ‖((-a⁻¹, y, x) : ℂ × ℂ × ℂ)‖ ≤ B₀ * (1 + ‖y‖) := by
              have h1 : ‖((-a⁻¹, y, x) : ℂ × ℂ × ℂ)‖ ≤ max (max B_inv 0) 2 + ‖y‖ := by
                rw [Prod.norm_def, Prod.norm_def]
                exact max_le (hnb.trans (by linarith [le_max_left (max B_inv 0) 2, norm_nonneg y]))
                  (max_le (by linarith [le_max_right (max B_inv 0) 2])
                    (hx2.trans (by linarith [le_max_right (max B_inv 0) 2, norm_nonneg y])))
              dsimp only [B₀]; nlinarith [le_max_right (max B_inv 0) 2, norm_nonneg y]
            exact (hC_H j _).trans ((mul_le_mul ((le_max_left _ _).trans
              (Finset.le_sup' (fun j => max (C_H j) 0) hmem))
              ((pow_le_pow_left₀ (by positivity) hp_le _).trans
                (pow_le_pow_right₀
                  (by dsimp [B₀]; nlinarith [le_max_right (max B_inv 0) 2, norm_nonneg y])
                  (Finset.le_sup (f := N_H) hmem))) (by positivity) hCH0).trans_eq
              (by rw [mul_pow]; ring))
          have hf_bd : ∀ j, 1 ≤ j → j ≤ i →
              ‖iteratedFDeriv ℝ j (fun a' : ℂ => (-a'⁻¹, y, x)) a‖ ≤ max 1 D₀ :=
            fun j hj1 hji => by
              have heq : (fun a' : ℂ => (-a'⁻¹, y, x)) =
                  (ContinuousLinearMap.inl ℝ ℂ (ℂ × ℂ)) ∘ (fun a' => -a'⁻¹) + fun _ => (0, y, x) :=
                by ext a' <;> simp
              have h1 : ContDiffAt ℝ j
                  ((ContinuousLinearMap.inl ℝ ℂ (ℂ × ℂ)) ∘ (fun a' => -a'⁻¹)) a :=
                (ContinuousLinearMap.inl ℝ ℂ (ℂ × ℂ)).contDiff.contDiffAt.comp a
                  (((hinv_cd a ha).contDiffAt (hW.mem_nhds ha)).of_le (by simp))
              rw [heq, iteratedFDeriv_add_apply h1 contDiffAt_const,
                iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]
              refine (((ContinuousLinearMap.inl ℝ ℂ (ℂ × ℂ)).norm_iteratedFDeriv_comp_left
                (((hinv_cd a ha).contDiffAt (hW.mem_nhds ha)).of_le (by simp)) le_rfl).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
                  fun _ => by simp [Prod.norm_def]) (norm_nonneg _))).trans ?_
              rw [one_mul]; exact (hD₀ j (hji.trans hi) a hacb).trans (le_max_right _ _)
          have hcomp : ‖iteratedFDeriv ℝ i (fun a' => H (-a'⁻¹, y, x)) a‖ ≤
              C_n * (1 + ‖y‖) ^ Nn :=
            (TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
              (f := fun a' : ℂ => (-a'⁻¹, y, x)) (g := H) (hH_tg.1.contDiffAt.of_le (by simp)) hf_at
              hH_bd (fun j hj1 hji =>
                (hf_bd j hj1 hji).trans (le_self_pow₀ (le_max_left 1 D₀) (by omega)))).trans <| by
                have hfac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by
                  exact_mod_cast Nat.factorial_le hi
                have hpow : (max 1 D₀) ^ i ≤ (max 1 D₀) ^ k :=
                  pow_le_pow_right₀ (le_max_left 1 D₀) hi
                have h1 : (i.factorial : ℝ) * (CH * B₀ ^ Nn * (1 + ‖y‖) ^ Nn) * (max 1 D₀) ^ i ≤
                    (k.factorial : ℝ) * (CH * B₀ ^ Nn * (1 + ‖y‖) ^ Nn) * (max 1 D₀) ^ k := by
                  gcongr
                exact h1.trans_eq (by dsimp [C_n]; ring)
          exact (mul_le_mul_of_nonneg_left hcomp (norm_nonneg _)).trans_eq (mul_comm _ _)
        · rw [show kn x = 0 from Set.indicator_of_notMem hx _, norm_zero, zero_mul, mul_zero]
    exact ⟨h.1, fun a ha i hi => (h.2.1 a ha i hi).trans_eq (by rw [integral_const_mul]; ring)⟩
  -- 3. Combine far + near
  have hsplit : ∀ y a : ℂ, TauCeti.iteratedFDerivAlong ℝ vs (twistedKernelRepPos1D a s) y =
      (∫ x, K x * quadExpEC (-a⁻¹) (x + y)) +
        rieszShiftCoeff (-2 - s) m * ∫ x, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * H (-a⁻¹, y, x) :=
    fun y a => (twistedKernelRepPos1D_y_smooth_and_deriv hs_re hs hm y).2 vs
  have hIf0 : 0 ≤ ∫ x, bf x := integral_nonneg fun x => Set.indicator_nonneg (fun _ _ =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) x
  have hIn0 : 0 ≤ ∫ x, ‖kn x‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨fun y => by simp_rw [hsplit y]; exact (hfar y).1.add (contDiffOn_const.mul (hnear y).1),
    (∫ x, bf x) + ‖rieszShiftCoeff (-2 - s) m‖ * (C_n * ∫ x, ‖kn x‖), max (2 * k) Nn, by positivity,
    fun a ha i hi y => ?_⟩
  simp_rw [hsplit y]
  have hcd_f : ContDiffAt ℝ i (fun a' => ∫ x, K x * quadExpEC (-a'⁻¹) (x + y)) a :=
    (((hfar y).1 a ha).contDiffAt (hW.mem_nhds ha)).of_le (by exact_mod_cast hi)
  have hcd_n : ContDiffAt ℝ i
      (fun a' => ∫ x, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * H (-a'⁻¹, y, x)) a :=
    (((hnear y).1 a ha).contDiffAt (hW.mem_nhds ha)).of_le (by exact_mod_cast hi)
  rw [show (fun a' => (∫ x, K x * quadExpEC (-a'⁻¹) (x + y)) +
      rieszShiftCoeff (-2 - s) m *
        ∫ x, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * H (-a'⁻¹, y, x)) =
      (fun a' => ∫ x, K x * quadExpEC (-a'⁻¹) (x + y)) +
      (fun a' => rieszShiftCoeff (-2 - s) m *
        ∫ x, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * H (-a'⁻¹, y, x)) from rfl,
    iteratedFDeriv_add_apply hcd_f (contDiffAt_const.mul hcd_n)]
  refine (norm_add_le _ _).trans ((add_le_add (((hfar y).2 a ha i hi).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (le_max_left _ _)) hIf0))
    ((mul_norm_iteratedFDeriv_comp_le _ hcd_n).trans (mul_le_mul_of_nonneg_left
      (((hnear y).2 a ha i hi).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (le_max_right _ _)) (by positivity)))
      (norm_nonneg _)))).trans_eq (by ring))

/-- Proposition B.6 (`PropDefineg`), polynomial growth in `y` for `Re s > 0`, `s ∉ 2ℤ`, `a ≠ 0`. -/
theorem propDefineg_polyGrowth_1D {a s : ℂ} (ha : a ≠ 0) (hs_re : 0 < s.re)
    (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ y : ℂ, ‖twistedKernelRepPos1D a s y‖ ≤ C * (1 + ‖y‖) ^ N := by
  obtain ⟨_, C, N, hC0, hbd⟩ := twistedKernelRepPos1D_deriv_a_reg_and_polyGrowth ha hs_re hs []
    (k := 0) (by simpa using hs_re)
  exact ⟨C, N, hC0, fun y => by
    simpa [norm_iteratedFDeriv_zero] using hbd a (Metric.mem_ball_self (by positivity)) 0 le_rfl y⟩

/-- Proposition B.6 (`PropDefineg`), `C^k` regularity in `a` on `ℂ \ {0}` whenever `2k < Re s`. -/
theorem propDefineg_contDiff_a_1D {a s : ℂ} (ha : a ≠ 0) (hs_re : 0 < s.re)
    (hs : ∀ j : ℤ, s ≠ 2 * (j : ℂ)) {k : ℕ} (hk : 2 * (k : ℝ) < s.re) (y : ℂ) :
    ContDiffAt ℝ k (fun a' : ℂ => twistedKernelRepPos1D a' s y) a := by
  simpa only [TauCeti.iteratedFDerivAlong_nil] using
    (((twistedKernelRepPos1D_deriv_a_reg_and_polyGrowth ha hs_re hs [] hk).1 y) a
      (Metric.mem_ball_self (by positivity))).contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by positivity)))

/-- Proposition B.6 (`PropDefineg`), locally uniform polynomial-in-`y` growth of `a`-derivatives of
`twistedKernelRepPos1D` of order `j ≤ k` whenever `2k < Re s`. -/
theorem propDefineg_iteratedFDeriv_a_polyGrowth_1D {a₀ s : ℂ} (ha₀ : a₀ ≠ 0) (hs_re : 0 < s.re)
    (hs : ∀ j : ℤ, s ≠ 2 * (j : ℂ)) {k : ℕ} (hk : 2 * (k : ℝ) < s.re) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a ∈ Metric.ball a₀ (‖a₀‖ / 2), ∀ j ≤ k, ∀ y : ℂ,
      ‖iteratedFDeriv ℝ j (fun a' : ℂ => twistedKernelRepPos1D a' s y) a‖ ≤ C * (1 + ‖y‖) ^ N := by
  simpa only [TauCeti.iteratedFDerivAlong_nil] using
    (twistedKernelRepPos1D_deriv_a_reg_and_polyGrowth ha₀ hs_re hs [] hk).2


end PropDefineg1D

end Papers.arxiv_2212_06932
