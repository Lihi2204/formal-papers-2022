module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2206_02908.OptimalPhotonCount
public import Papers.arxiv_2206_02908.SimplexRegularizer

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Attenuation Gram Matrix, Continuum KL Taylor Bound, and Photon-Count Stability

This module formalizes in Lean with standard Lean axioms the attenuation Gram matrix, the
continuum second-order Taylor upper bound for the Kullback–Leibler fidelity, and the
$L^1$/$L^2$/$L^q$ continuity and stability theorems for the optimal photon counts
$(Y_{\boldsymbol{w}}, y_{\boldsymbol{w}})$ and their energy-weighted integrals from Sections 2.3
and 3.6 of Georgios Papanikos and Benedikt Wirth, *"A non-convex variational model for joint
polyenergetic CT reconstruction, sensor denoising and material decomposition"*
(`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.attenuationGramMatrix`, `attenuationGramMatrix_isHermitian`,
  `quadForm_attenuationGramMatrix_eq`, `posSemidef_attenuationGramMatrix`,
  `posDef_attenuationGramMatrix`: the attenuation Gram matrix
  $G = \int_{E_{\min}}^{E_{\max}} I_0(E)\,\boldsymbol{g}(E) \otimes \boldsymbol{g}(E)\,\mathrm{d}E$
  and its positive definiteness.
* `Papers.arxiv_2206_02908.klFidelity`, `dataFidelity_eq_quad_add_klFidelity`,
  `klFidelity_taylor_upper`: continuum KL fidelity $L(\boldsymbol{w})$ and its second-order
  Taylor quadratic upper bound controlled by $G$.
* `Papers.arxiv_2206_02908.tendsto_optimalTotalPhotonCount_L2`,
  `tendsto_optimalTotalPhotonCount_L1`, `tendsto_optimalPhotonCount_L1`: strong $L^2(\Sigma)$/$L^1$
  continuity of $Y_{\boldsymbol{w}}$ and $y_{\boldsymbol{w}}$.
* `Papers.arxiv_2206_02908.weightedExpectedIntensityLp`, `weightedOptimalPhotonCountLp`,
  `tendsto_weightedExpectedIntensityLp_Lq`, `tendsto_weightedOptimalPhotonCountLp_Lq`: $L^q(\Sigma)$
  constructors, uniform $L^\infty$ bounds, and strong $L^q(\Sigma)$ stability for
  $\int \mathscr{I}(\boldsymbol{w}) g_i\,\mathrm{d}E$ and
  $\int y_{\boldsymbol{w}} g_i\,\mathrm{d}E$.

## Source correspondence

* Section 3.6 ("Convergence analysis"):
  * Lemma 3.4 ("Positivity of $G$"): `attenuationGramMatrix`, `attenuationGramMatrix_isHermitian`,
    `quadForm_attenuationGramMatrix_eq`, `posSemidef_attenuationGramMatrix`,
    `posDef_attenuationGramMatrix`.
  * Proposition 3.3, continuum KL second-order Taylor bound:
    `klFidelity`, `dataFidelity_eq_quad_add_klFidelity`, `klFidelity_taylor_upper`.
  * Theorem 3.8, Steps 1–2 continuity and stability estimates:
    `tendsto_optimalTotalPhotonCount_L2`, `tendsto_optimalTotalPhotonCount_L1`,
    `tendsto_optimalPhotonCount_L1`, `weightedExpectedIntensityLp`,
    `weightedOptimalPhotonCountLp`, `tendsto_weightedExpectedIntensityLp_Lq`,
    `tendsto_weightedOptimalPhotonCountLp_Lq`.

## Formalization Notes

* None in this module (the unscaled $\sigma \ne 1$ discrepancy in `\eqref{eqn:stepY}` is
  documented and witnessed in `OptimalPhotonCount.lean`).
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Filter Function Matrix
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_02908

/-! ### Private Helpers -/

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hf; simp_rw [Finset.sum_cons]; exact hf.1.add (ih hf.2)

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hf; simp_rw [Finset.sum_cons]
    rw [integral_add hf.1 (integrable_sum_finset s hf.2), ih hf.2]

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hf; simp_rw [Finset.sum_cons]
    simpa only [add_zero] using hf.1.add (ih hf.2)

private lemma tendsto_of_lipschitz_pi_sum {ι : Type*} [Fintype ι] {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {uk : ℕ → ι → E} {u : ι → E}
    {fk : ℕ → F} {f₀ : F} (C : ℝ) (htend : Tendsto uk atTop (𝓝 u))
    (hlip : ∀ k, ‖fk k - f₀‖ ≤ C * ∑ i : ι, ‖uk k i - u i‖) : Tendsto fk atTop (𝓝 f₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum := tendsto_sum_finset_zero Finset.univ fun i _ ↦
    tendsto_iff_norm_sub_tendsto_zero.mp ((tendsto_pi_nhds.mp htend) i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hsum.const_mul C) (fun _ ↦ norm_nonneg _) hlip

private lemma exists_uniform_bound_nonneg {Nmat : ℕ} {μ : Measure ℝ} {g : Fin Nmat → ℝ → ℝ}
    (hg_bdd : ∀ i : Fin Nmat, ∃ C : ℝ, ∀ᵐ E ∂μ, g i E ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : Fin Nmat, ∀ᵐ E ∂μ, g i E ≤ M :=
  ⟨∑ i : Fin Nmat, max (hg_bdd i).choose 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun i ↦ (hg_bdd i).choose_spec.mono fun _ hE ↦ hE.trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun j ↦ max (hg_bdd j).choose 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)))⟩

private lemma integrable_I₀_mul_g_mul_g {Nmat : ℕ} (Emin Emax : ℝ) {I₀ : ℝ → ℝ}
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    {g : Fin Nmat → ℝ → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C) (i j : Fin Nmat) :
    Integrable (fun E ↦ I₀ E * g i E * g j E) (energyMeasure Emin Emax) := by
  obtain ⟨Ci, hCi⟩ := hg_bdd i; obtain ⟨Cj, hCj⟩ := hg_bdd j
  exact ((hI₀_int.bdd_mul (hg_meas i).aestronglyMeasurable
    (hCi.mono fun _ hE ↦ by simpa [Real.norm_eq_abs] using hE)).bdd_mul
    (hg_meas j).aestronglyMeasurable
    (hCj.mono fun _ hE ↦ by simpa [Real.norm_eq_abs] using hE)).congr
    (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma quadForm_integrand_eq {Nmat : ℕ} (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (v : Fin Nmat → ℝ) :
    (fun E ↦ I₀ E * (∑ i : Fin Nmat, v i * g i E) ^ 2) =
      fun E ↦ ∑ i : Fin Nmat, ∑ j : Fin Nmat, v i * (I₀ E * g i E * g j E) * v j := by
  funext E; rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isNonnegMaterial_sup_zero_aux {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) : IsNonnegMaterial (fun i ↦ w i ⊔ 0) := by
  rw [isNonnegMaterial_def]; intro i
  filter_upwards [Lp.coeFn_sup (w i) 0, Lp.coeFn_zero ℝ q (domainMeasure Ω)] with _ hsup h0
  rw [hsup, Pi.sup_apply, h0, Pi.zero_apply]; exact le_sup_right

private lemma sup_zero_eq_self_of_nonneg_aux {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) : (fun i ↦ w i ⊔ 0) = w := by
  rw [isNonnegMaterial_def] at hw; funext i; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sup (w i) 0, Lp.coeFn_zero ℝ q (domainMeasure Ω), hw i] with _ hs h0 hz
  rw [hs, Pi.sup_apply, h0, Pi.zero_apply, sup_eq_left]; exact hz

private lemma isNonnegMaterial_matLpToL1 {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    IsNonnegMaterial (matLpToL1 hΩb q w) := by
  rw [isNonnegMaterial_def] at hw ⊢
  exact fun i ↦ (coeFn_matLpToL1 hΩb q w i).mp ((hw i).mono fun _ hz hEq ↦ by rwa [hEq])

private lemma abs_exp_sub_exp_le_of_le {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have h1 : Real.exp x - Real.exp y =
      Real.exp M * (Real.exp (-(M - x)) - Real.exp (-(M - y))) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos M)]
  calc Real.exp M * |Real.exp (-(M - x)) - Real.exp (-(M - y))|
      ≤ Real.exp M * |(M - x) - (M - y)| := mul_le_mul_of_nonneg_left
        (abs_exp_neg_sub_exp_neg_le (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (Real.exp_pos M).le
    _ = Real.exp M * |x - y| := by rw [show (M - x) - (M - y) = -(x - y) by ring, abs_neg]

private lemma exists_subseq_tendsto_ae_of_tendsto_Lp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 0) {uk : ℕ → Lp ℝ p μ} {u : Lp ℝ p μ}
    (ht : Tendsto uk atTop (𝓝 u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun m ↦ uk (φ m) x) atTop (𝓝 (u x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm hp
    ((tendsto_iff_edist_tendsto_0.mp ht).congr fun _ ↦ by rw [Lp.edist_def])).exists_seq_tendsto_ae

private lemma integrable_abs_sub_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (u v : Lp ℝ q μ) :
    Integrable (fun x ↦ |u x - v x|) μ :=
  ((((Lp.memLp u).mono_exponent hq.out).integrable le_rfl).sub
    (((Lp.memLp v).mono_exponent hq.out).integrable le_rfl)).abs

private lemma tendsto_integral_abs_of_tendsto_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] {uk : ℕ → Lp ℝ q μ} {u : Lp ℝ q μ}
    (htend : Tendsto uk atTop (𝓝 u)) : Tendsto (fun k ↦ ∫ x, |uk k x - u x| ∂μ) atTop (𝓝 0) := by
  have hexp_nn : 0 ≤ 1 - 1 / q.toReal := by
    by_cases htop : q = ⊤
    · simp [htop]
    · have h1 : (1 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq.out
      linarith [div_le_one_of_le₀ h1 (by linarith)]
  have hrhs : Tendsto (fun k ↦ ‖uk k - u‖ * (μ Set.univ ^ (1 - 1 / q.toReal)).toReal)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp htend).mul_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_
  have hl1 : ∫ x, |uk k x - u x| ∂μ = (eLpNorm (uk k - u) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal (integrable_abs_sub_Lp (uk k) u)
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (uk k) u] with _ hx
    rw [hx, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
  rw [hl1, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp _).eLpNorm_lt_top.ne
    (ENNReal.rpow_ne_top_of_nonneg hexp_nn (measure_lt_top _ _).ne)) ?_
  simpa only [ENNReal.toReal_one, div_one] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq.out (Lp.aestronglyMeasurable (uk k - u))

private lemma tendsto_L1_of_scheffe {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {uk : ℕ → Lp ℝ 1 μ} {u : Lp ℝ 1 μ}
    (huk_nn : ∀ k, ∀ᵐ x ∂μ, 0 ≤ uk k x) (hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ uk k x) atTop (𝓝 (u x)))
    (hint : Tendsto (fun k ↦ ∫ x, uk k x ∂μ) atTop (𝓝 (∫ x, u x ∂μ))) :
    Tendsto uk atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmax_m : ∀ k, AEStronglyMeasurable (fun x ↦ max (0 : ℝ) (u x - uk k x)) μ := fun k ↦
    aestronglyMeasurable_const.sup
      ((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable (uk k)))
  have hmax_bd : ∀ k, ∀ᵐ x ∂μ, ‖max (0 : ℝ) (u x - uk k x)‖ ≤ u x := fun k ↦ by
    filter_upwards [huk_nn k, hu_nn] with _ hkx hux
    rw [Real.norm_of_nonneg (le_max_left _ _)]; exact max_le hux (by linarith)
  have hpos : Tendsto (fun k ↦ ∫ x, max (0 : ℝ) (u x - uk k x) ∂μ) atTop (𝓝 0) := by
    have hdct := tendsto_integral_of_dominated_convergence (fun x ↦ u x) hmax_m
      (L1.integrable_coeFn u) hmax_bd (hae.mono fun _ hx ↦ by
        simpa only [sub_self, max_self] using tendsto_const_nhds.max (tendsto_const_nhds.sub hx))
    simpa only [sub_self, max_self, integral_zero] using hdct
  have hrhs : Tendsto (fun k ↦ (∫ x, uk k x ∂μ - ∫ x, u x ∂μ) +
      2 * ∫ x, max (0 : ℝ) (u x - uk k x) ∂μ) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, add_zero] using
      (hint.sub (tendsto_const_nhds (x := ∫ x, u x ∂μ))).add (hpos.const_mul (2 : ℝ))
  refine hrhs.congr fun k ↦ ?_
  rw [L1.norm_eq_integral_norm]
  have hcongr : (fun x ↦ ‖(uk k - u) x‖) =ᵐ[μ]
      fun x ↦ (uk k x - u x) + 2 * max (0 : ℝ) (u x - uk k x) := by
    filter_upwards [Lp.coeFn_sub (uk k) u, huk_nn k, hu_nn] with x hsub hkx hux
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs]
    rcases le_total (uk k x) (u x) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
  have hsub_int : Integrable (fun x ↦ uk k x - u x) μ :=
    (L1.integrable_coeFn (uk k)).sub (L1.integrable_coeFn u)
  rw [integral_congr_ae hcongr,
    integral_add hsub_int (((L1.integrable_coeFn u).mono' (hmax_m k) (hmax_bd k)).const_mul 2),
    integral_sub (L1.integrable_coeFn (uk k)) (L1.integrable_coeFn u), integral_const_mul]

/-! ### 1. Attenuation Gram Matrix and Positive Definiteness -/

/-- Energy-weighted attenuation Gram matrix
$G = \int_{E_{\min}}^{E_{\max}} I_0(E)\,\boldsymbol{g}(E) \otimes \boldsymbol{g}(E)\,\mathrm{d}E
\in \mathbb{R}^{N_{\mathrm{mat}} \times N_{\mathrm{mat}}}$. -/
def attenuationGramMatrix {Nmat : ℕ} (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (g : Fin Nmat → ℝ → ℝ) : Matrix (Fin Nmat) (Fin Nmat) ℝ :=
  Matrix.of fun i j ↦ ∫ E, I₀ E * g i E * g j E ∂energyMeasure Emin Emax

/-- Definitional unfolding of `attenuationGramMatrix`. -/
theorem attenuationGramMatrix_def {Nmat : ℕ} (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (g : Fin Nmat → ℝ → ℝ) :
    attenuationGramMatrix Emin Emax I₀ g =
      Matrix.of fun i j ↦ ∫ E, I₀ E * g i E * g j E ∂energyMeasure Emin Emax := by rfl

/-- Entrywise evaluation of the attenuation Gram matrix. -/
@[simp]
theorem attenuationGramMatrix_apply {Nmat : ℕ} (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (g : Fin Nmat → ℝ → ℝ) (i j : Fin Nmat) :
    attenuationGramMatrix Emin Emax I₀ g i j =
      ∫ E, I₀ E * g i E * g j E ∂energyMeasure Emin Emax := by rfl

/-- The attenuation Gram matrix is Hermitian (symmetric). -/
theorem attenuationGramMatrix_isHermitian {Nmat : ℕ} (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (g : Fin Nmat → ℝ → ℝ) : (attenuationGramMatrix Emin Emax I₀ g).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, attenuationGramMatrix_apply]
  congr 1 with E; ring

/-- Quadratic form identity for the attenuation Gram matrix:
$v^\top G v = \int_{E_{\min}}^{E_{\max}} I_0(E) \bigl(\sum_i v_i g_i(E)\bigr)^2\,\mathrm{d}E$. -/
theorem quadForm_attenuationGramMatrix_eq {Nmat : ℕ} (Emin Emax : ℝ) {I₀ : ℝ → ℝ}
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    {g : Fin Nmat → ℝ → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C) (v : Fin Nmat → ℝ) :
    star v ⬝ᵥ (attenuationGramMatrix Emin Emax I₀ g).mulVec v =
      ∫ E, I₀ E * (∑ i : Fin Nmat, v i * g i E) ^ 2 ∂energyMeasure Emin Emax := by
  have hint_ij : ∀ i j : Fin Nmat,
      Integrable (fun E ↦ v i * (I₀ E * g i E * g j E) * v j) (energyMeasure Emin Emax) :=
    fun i j ↦ ((integrable_I₀_mul_g_mul_g Emin Emax hI₀_int hg_meas hg_bdd i j).const_mul
      (v i)).mul_const (v j)
  rw [quadForm_integrand_eq, integral_sum_finset Finset.univ fun i _ ↦
    integrable_sum_finset Finset.univ fun j _ ↦ hint_ij i j]
  simp_rw [integral_sum_finset Finset.univ fun j _ ↦ hint_ij _ j, integral_mul_const,
    integral_const_mul]
  simp only [dotProduct, Pi.star_apply, star_trivial, mulVec, attenuationGramMatrix_apply,
    Finset.mul_sum, mul_assoc]

/-- Positive semidefiniteness of the attenuation Gram matrix for nonnegative integrable $I_0$ and
measurable essentially bounded attenuation curves. -/
theorem posSemidef_attenuationGramMatrix {Nmat : ℕ} (Emin Emax : ℝ) {I₀ : ℝ → ℝ}
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    {g : Fin Nmat → ℝ → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C) :
    (attenuationGramMatrix Emin Emax I₀ g).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (attenuationGramMatrix_isHermitian Emin Emax I₀ g) fun v ↦ ?_
  rw [quadForm_attenuationGramMatrix_eq Emin Emax hI₀_int hg_meas hg_bdd v]
  exact integral_nonneg_of_ae (hI₀_nonneg.mono fun _ hE ↦ mul_nonneg hE (sq_nonneg _))

/-- Positive definiteness of the attenuation Gram matrix when $I_0 > 0$ a.e. and the attenuation
curves $g_i$ are measurable, essentially bounded, and linearly independent as Lebesgue functions.
-/
theorem posDef_attenuationGramMatrix {Nmat : ℕ} (Emin Emax : ℝ) {I₀ : ℝ → ℝ}
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (hI₀_pos : ∀ᵐ E ∂energyMeasure Emin Emax, 0 < I₀ E)
    {g : Fin Nmat → ℝ → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    (hg_indep : ∀ v : Fin Nmat → ℝ,
      (∀ᵐ E ∂energyMeasure Emin Emax, ∑ i : Fin Nmat, v i * g i E = 0) → v = 0) :
    (attenuationGramMatrix Emin Emax I₀ g).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (attenuationGramMatrix_isHermitian Emin Emax I₀ g) fun v hv ↦ ?_
  rw [quadForm_attenuationGramMatrix_eq Emin Emax hI₀_int hg_meas hg_bdd v]
  have hf_nn : 0 ≤ᵐ[energyMeasure Emin Emax] fun E ↦ I₀ E * (∑ i : Fin Nmat, v i * g i E) ^ 2 :=
    hI₀_pos.mono fun _ hE ↦ mul_nonneg hE.le (sq_nonneg _)
  have hf_int : Integrable (fun E ↦ I₀ E * (∑ i : Fin Nmat, v i * g i E) ^ 2)
      (energyMeasure Emin Emax) := by
    rw [quadForm_integrand_eq]
    exact integrable_sum_finset Finset.univ fun i _ ↦ integrable_sum_finset Finset.univ fun j _ ↦
      ((integrable_I₀_mul_g_mul_g Emin Emax hI₀_int hg_meas hg_bdd i j).const_mul (v i)).mul_const
        (v j)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hf_nn) fun hzero ↦ hv (hg_indep v ?_)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hzero.symm, hI₀_pos]
    with _ hE hpos
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hE).resolve_left hpos.ne')

/-! ### 2. Continuum KL Fidelity and Second-Order Taylor Upper Bound -/

section Geometry

variable {n Nmat : ℕ} [Fact (2 ≤ n)]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))

private lemma ae_abs_divXRay_le_diam_mul {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : Lp ℝ q (domainMeasure Ω)} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ᵐ z ∂domainMeasure Ω, |u z| ≤ C) :
    ∀ᵐ r ∂rayMeasure Ω ξ,
      |divXRay hΩb hdisj q u r| ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) * C := by
  have hmem : MemLp (u : EuclideanSpace ℝ (Fin n) → ℝ) ⊤ (domainMeasure Ω) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable u) C
      (hu.mono fun _ hz ↦ by simpa [Real.norm_eq_abs] using hz)
  let uTop : Lp ℝ ⊤ (domainMeasure Ω) := hmem.toLp u
  have huTop_ae : (uTop : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω] u :=
    MemLp.coeFn_toLp hmem
  have huTop_norm : ‖uTop‖ ≤ C := by
    rw [Lp.norm_def]; refine ENNReal.toReal_le_of_le_ofReal hC ?_
    rw [eLpNorm_congr_ae huTop_ae, eLpNorm_exponent_top]
    · exact eLpNormEssSup_le_of_ae_bound (hu.mono fun _ hz ↦ by simpa [Real.norm_eq_abs] using hz)
    · exact Lp.aestronglyMeasurable u
  have hD_ae : divXRay hΩb hdisj q u =ᵐ[rayMeasure Ω ξ] divXRay hΩb hdisj ⊤ uTop :=
    (coeFn_divXRay hΩb hdisj q u).trans
      ((divXRayRaw_congr_ae huTop_ae.symm).trans (coeFn_divXRay hΩb hdisj ⊤ uTop).symm)
  filter_upwards [hD_ae, ae_abs_divXRay_top_le_diam_mul_norm hΩb hdisj uTop] with _ hEq hbd
  rw [hEq]; exact hbd.trans (mul_le_mul_of_nonneg_left huTop_norm Metric.diam_nonneg)

private lemma divXRay_matLpToL1_ae {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) :
    divXRay hΩb hdisj 1 (matLpToL1 hΩb q w i) =ᵐ[rayMeasure Ω ξ] divXRay hΩb hdisj q (w i) :=
  (coeFn_divXRay hΩb hdisj 1 _).trans
    ((divXRayRaw_congr_ae (coeFn_matLpToL1 hΩb q w i)).trans (coeFn_divXRay hΩb hdisj q _).symm)

private lemma expectedIntensityRaw_matLpToL1_ae (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    expectedIntensityRaw hΩb hdisj I₀ g (matLpToL1 hΩb q w) =ᵐ[energyRayMeasure Ω ξ Emin Emax]
      expectedIntensityRaw hΩb hdisj I₀ g w := by
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_all_iff.mpr fun i ↦ divXRay_matLpToL1_ae hΩb hdisj w i)] with _ hEr
  rw [expectedIntensityRaw_def, expectedIntensityRaw_def]
  congr 2; exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by rw [hEr i])

private lemma polyCTForwardRaw_matLpToL1_ae (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    polyCTForwardRaw hΩb hdisj Emin Emax I₀ g (matLpToL1 hΩb q w) =ᵐ[rayMeasure Ω ξ]
      polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w := by
  filter_upwards [ae_all_iff.mpr fun i ↦ divXRay_matLpToL1_ae hΩb hdisj w i] with _ hr
  rw [polyCTForwardRaw_def, polyCTForwardRaw_def]; congr 1 with E
  rw [expectedIntensityRaw_def, expectedIntensityRaw_def]
  congr 2; exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by rw [hr i])

private lemma measurable_expectedIntensityRaw_mul_g_slice {I₀ : ℝ → ℝ} (hI₀_meas : Measurable I₀)
    {g : Fin Nmat → ℝ → ℝ} (hg_meas : ∀ i, Measurable (g i)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) (r : RaySpace n) :
    Measurable fun E ↦ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E := by
  rw [show (fun E ↦ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E) =
    fun E ↦ I₀ E * Real.exp (-∑ j : Fin Nmat, g j E * divXRay hΩb hdisj q (w j) r) * g i E from
    funext fun _ ↦ by rw [expectedIntensityRaw_def]]
  exact (hI₀_meas.mul (Real.continuous_exp.measurable.comp
    ((Finset.measurable_sum Finset.univ fun j _ ↦
      (hg_meas j).mul measurable_const).neg))).mul (hg_meas i)

section Energy

variable (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)

/-- Continuum Kullback–Leibler fidelity term
$L(\boldsymbol{w}) = \int_{[E_{\min}, E_{\max}] \times \Sigma}
  d_{\mathrm{KL}}(y, \mathscr{I}(\boldsymbol{w}))\,\mathrm{d}(E, r) \in [0, \infty]$. -/
def klFidelity (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) : ℝ≥0∞ :=
  ∫⁻ Er, klDivReal (y Er) (expectedIntensityRaw hΩb hdisj I₀ g w Er)
    ∂energyRayMeasure Ω ξ Emin Emax

/-- Definitional unfolding of `klFidelity`. -/
theorem klFidelity_def (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    klFidelity hΩb hdisj Emin Emax I₀ g y w =
      ∫⁻ Er, klDivReal (y Er) (expectedIntensityRaw hΩb hdisj I₀ g w Er)
        ∂energyRayMeasure Ω ξ Emin Emax := by rfl

/-- Decomposition of the data fidelity functional into its Gaussian detector term and its
Kullback–Leibler fidelity term `klFidelity`. -/
theorem dataFidelity_eq_quad_add_klFidelity (σ : ℝ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w =
      ENNReal.ofReal (1 / (2 * σ ^ 2)) *
          (∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp Emin Emax y r) ^ 2) ∂rayMeasure Ω ξ) +
        klFidelity hΩb hdisj Emin Emax I₀ g y w := by
  rw [dataFidelity_def, klFidelity_def]

section Regular

variable (hI₀_meas : Measurable I₀)
  (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
  (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
  (hg_meas : ∀ i, Measurable (g i))
  (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
  (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)

include hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd

/-- Continuum second-order Taylor upper bound for the Kullback–Leibler fidelity functional
$L(\boldsymbol{w})$ on box-admissible $L^2(\Omega)$ material distributions, controlled by the
attenuation Gram matrix $G$. -/
theorem klFidelity_taylor_upper {w₀ w₁ : MaterialDistributionLp Ω 2 Nmat}
    (hw₀ : IsBoxAdmissible w₀) (hw₁ : IsBoxAdmissible w₁)
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (hy_nonneg : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, 0 ≤ y Er)
    (hy_zero : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, I₀ Er.1 = 0 → y Er = 0)
    (hfin₀ : klFidelity hΩb hdisj Emin Emax I₀ g y w₀ < ⊤) :
    klFidelity hΩb hdisj Emin Emax I₀ g y w₁ < ⊤ ∧
      (klFidelity hΩb hdisj Emin Emax I₀ g y w₁).toReal -
        (klFidelity hΩb hdisj Emin Emax I₀ g y w₀).toReal ≤
        ∑ i : Fin Nmat, ∫ r,
          (∫ E, (y (E, r) - expectedIntensityRaw hΩb hdisj I₀ g w₀ (E, r)) * g i E
            ∂energyMeasure Emin Emax) *
          (divXRay hΩb hdisj 2 (w₁ i - w₀ i) r) ∂rayMeasure Ω ξ +
        (1 / 2 : ℝ) * ∫ r, ∑ i : Fin Nmat, ∑ j : Fin Nmat,
          divXRay hΩb hdisj 2 (w₁ i - w₀ i) r *
            attenuationGramMatrix Emin Emax I₀ g i j *
            divXRay hΩb hdisj 2 (w₁ j - w₀ j) r ∂rayMeasure Ω ξ := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have := isFiniteMeasure_energyRayMeasure (Ω := Ω) (ξ := ξ) Emin Emax
  obtain ⟨Mg, hMg0, hMg⟩ := exists_uniform_bound_nonneg hg_bdd
  let μ := energyRayMeasure Ω ξ Emin Emax
  let D := divXRay hΩb hdisj 2
  let h : ℝ × RaySpace n → ℝ := fun Er ↦ ∑ i : Fin Nmat, g i Er.1 * D (w₁ i - w₀ i) Er.2
  let k₀ : ℝ × RaySpace n → ℝ≥0∞ :=
    fun Er ↦ klDivReal (y Er) (expectedIntensityRaw hΩb hdisj I₀ g w₀ Er)
  let k₁ : ℝ × RaySpace n → ℝ≥0∞ :=
    fun Er ↦ klDivReal (y Er) (expectedIntensityRaw hΩb hdisj I₀ g w₁ Er)
  let ψ₁ : ℝ × RaySpace n → ℝ :=
    fun Er ↦ (y Er - expectedIntensityRaw hΩb hdisj I₀ g w₀ Er) * h Er
  let ψ₂ : ℝ × RaySpace n → ℝ := fun Er ↦ (1 / 2 : ℝ) * I₀ Er.1 * (h Er) ^ 2
  have hE_ae : ∀ᵐ E ∂energyMeasure Emin Emax,
      0 ≤ I₀ E ∧ (∀ i : Fin Nmat, 0 ≤ g i E ∧ g i E ≤ Mg) := by
    filter_upwards [hI₀_nonneg, ae_all_iff.mpr hg_nonneg, ae_all_iff.mpr hMg] with _ hI hgn hgb
    exact ⟨hI, fun i ↦ ⟨hgn i, hgb i⟩⟩
  have hE_prod : ∀ᵐ Er ∂μ, 0 ≤ I₀ Er.1 ∧ (∀ i : Fin Nmat, 0 ≤ g i Er.1 ∧ g i Er.1 ≤ Mg) :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hE_ae
  have hr_ae : ∀ᵐ r ∂rayMeasure Ω ξ, ∀ i : Fin Nmat,
      D (w₁ i - w₀ i) r = D (w₁ i) r - D (w₀ i) r ∧
      |D (w₁ i - w₀ i) r| ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      0 ≤ D (w₀ i) r ∧ 0 ≤ D (w₁ i) r :=
    ae_all_iff.mpr fun i ↦ by
      have hdiff_bdd : ∀ᵐ z ∂domainMeasure Ω, |(w₁ i - w₀ i) z| ≤ (1 : ℝ) := by
        filter_upwards [Lp.coeFn_sub (w₁ i) (w₀ i), (isBoxAdmissible_def _).mp hw₁ i,
          (isBoxAdmissible_def _).mp hw₀ i] with _ hsub h1 h0
        rw [hsub, Pi.sub_apply, abs_le]
        exact ⟨by linarith [h1.1, h0.2], by linarith [h1.2, h0.1]⟩
      filter_upwards [Lp.coeFn_sub (D (w₁ i)) (D (w₀ i)),
        ae_abs_divXRay_le_diam_mul hΩb hdisj zero_le_one hdiff_bdd,
        divXRay_nonneg hΩb hdisj (w₀ i) ((isNonnegMaterial_def _).mp hw₀.isNonnegMaterial i),
        divXRay_nonneg hΩb hdisj (w₁ i) ((isNonnegMaterial_def _).mp hw₁.isNonnegMaterial i)]
        with _ hsub hbd h0 h1
      exact ⟨by rw [map_sub, hsub, Pi.sub_apply], by simpa only [mul_one] using hbd, h0, h1⟩
  have hr_prod : ∀ᵐ Er ∂μ, ∀ i : Fin Nmat,
      D (w₁ i - w₀ i) Er.2 = D (w₁ i) Er.2 - D (w₀ i) Er.2 ∧
      |D (w₁ i - w₀ i) Er.2| ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      0 ≤ D (w₀ i) Er.2 ∧ 0 ≤ D (w₁ i) Er.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hr_ae
  have hae_pt : ∀ᵐ Er ∂μ, k₁ Er ≠ ⊤ ∧ k₀ Er ≠ ⊤ ∧
      (k₁ Er).toReal - (k₀ Er).toReal ≤ ψ₁ Er + ψ₂ Er := by
    filter_upwards [hy_nonneg, hy_zero, hE_prod, hr_prod] with Er hy0 hyz hE hr
    let s₀ := ∑ i : Fin Nmat, g i Er.1 * D (w₀ i) Er.2
    let s₁ := ∑ i : Fin Nmat, g i Er.1 * D (w₁ i) Er.2
    have hs₀_nn : 0 ≤ s₀ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hE.2 i).1 (hr i).2.2.1
    have hs_eq : s₀ + h Er = s₁ := by
      dsimp only [s₀, s₁, h]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(hr i).1]; ring
    have hs₁_nn : 0 ≤ s₀ + h Er :=
      hs_eq ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hE.2 i).1 (hr i).2.2.2
    have hpt := klDivReal_exp_taylor_upper hy0 hE.1 hyz hs₀_nn hs₁_nn
    dsimp only [k₁, k₀, ψ₁, ψ₂]; rw [expectedIntensityRaw_def, expectedIntensityRaw_def]
    rwa [show (∑ i, g i Er.1 * D (w₁ i) Er.2) = s₀ + h Er from hs_eq.symm]
  have hgi_aesm : ∀ i, AEStronglyMeasurable (fun Er : ℝ × RaySpace n ↦
      g i Er.1 * D (w₁ i - w₀ i) Er.2) μ := fun i ↦
    ((hg_meas i).comp measurable_fst).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (D (w₁ i - w₀ i))).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hh_aesm : AEStronglyMeasurable h μ :=
    (Finset.aestronglyMeasurable_sum (μ := μ) Finset.univ fun i _ ↦ hgi_aesm i).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [h])
  let diamΩ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hh_bd : ∀ᵐ Er ∂μ, |h Er| ≤ (Nmat : ℝ) * (Mg * diamΩ) := by
    filter_upwards [hE_prod, hr_prod] with Er hE hr
    calc |∑ i : Fin Nmat, g i Er.1 * D (w₁ i - w₀ i) Er.2|
        ≤ ∑ i : Fin Nmat, |g i Er.1 * D (w₁ i - w₀ i) Er.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin Nmat, Mg * diamΩ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (hE.2 i).1]
          exact mul_le_mul (hE.2 i).2 (hr i).2.1 (abs_nonneg _) hMg0
      _ = (Nmat : ℝ) * (Mg * diamΩ) := by simp
  have hdiff_int : Integrable (fun Er ↦ y Er - expectedIntensityRaw hΩb hdisj I₀ g w₀ Er) μ :=
    (L1.integrable_coeFn y).sub (memLp_one_iff_integrable.mp
      (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
        hg_meas hg_nonneg hw₀.isNonnegMaterial))
  have hψ₁_int : Integrable ψ₁ μ :=
    (hdiff_int.bdd_mul hh_aesm (hh_bd.mono fun _ hE ↦ by simpa [Real.norm_eq_abs] using hE)).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hψ₂_int : Integrable ψ₂ μ := by
    have hsq_bd : ∀ᵐ Er ∂μ,
        ‖(1 / 2 : ℝ) * (h Er) ^ 2‖ ≤ (1 / 2 : ℝ) * ((Nmat : ℝ) * (Mg * diamΩ)) ^ 2 :=
      hh_bd.mono fun _ hEr ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hEr 2) (by positivity)
    exact ((hI₀_int.comp_fst (rayMeasure Ω ξ)).bdd_mul
      (aestronglyMeasurable_const.mul (hh_aesm.pow 2)) hsq_bd).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply]; dsimp only [ψ₂]; ring)
  have hk_aem : ∀ w : MaterialDistributionLp Ω 2 Nmat,
      AEMeasurable (fun Er ↦ klDivReal (y Er) (expectedIntensityRaw hΩb hdisj I₀ g w Er)) μ :=
    fun w ↦ measurable_klDivReal.comp_aemeasurable ((Lp.aestronglyMeasurable y).aemeasurable.prodMk
      (aestronglyMeasurable_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas g hg_meas
        w).aemeasurable)
  have hk₀_int : Integrable (fun Er ↦ (k₀ Er).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hk_aem w₀) hfin₀.ne
  have hk₁_int : Integrable (fun Er ↦ (k₁ Er).toReal) μ :=
    ((hk₀_int.add hψ₁_int).add hψ₂_int).mono' (hk_aem w₁).ennreal_toReal.aestronglyMeasurable
      (hae_pt.mono fun _ hEr ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        dsimp only [Pi.add_apply]; linarith [hEr.2.2])
  have hfin₁ : klFidelity hΩb hdisj Emin Emax I₀ g y w₁ < ⊤ := by
    rw [klFidelity_def,
      lintegral_congr_ae (hae_pt.mono fun _ hEr ↦ (ENNReal.ofReal_toReal hEr.1).symm),
      ← ofReal_integral_eq_lintegral_ofReal hk₁_int
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfin₁, ?_⟩
  rw [klFidelity_def, klFidelity_def,
    ← integral_toReal (hk_aem w₁) (hae_pt.mono fun _ hEr ↦ hEr.1.lt_top),
    ← integral_toReal (hk_aem w₀) (hae_pt.mono fun _ hEr ↦ hEr.2.1.lt_top),
    ← integral_sub hk₁_int hk₀_int]
  have hle_int : ∫ Er, ((k₁ Er).toReal - (k₀ Er).toReal) ∂μ ≤
      (∫ Er, ψ₁ Er ∂μ) + (∫ Er, ψ₂ Er ∂μ) := by
    rw [← integral_add hψ₁_int hψ₂_int]
    exact integral_mono_ae (hk₁_int.sub hk₀_int) (hψ₁_int.add hψ₂_int)
      (hae_pt.mono fun _ hEr ↦ hEr.2.2)
  have hterm1 : ∫ Er, ψ₁ Er ∂μ = ∑ i : Fin Nmat, ∫ r,
      (∫ E, (y (E, r) - expectedIntensityRaw hΩb hdisj I₀ g w₀ (E, r)) * g i E
        ∂energyMeasure Emin Emax) * D (w₁ i - w₀ i) r ∂rayMeasure Ω ξ := by
    have hFi_int : ∀ i : Fin Nmat, Integrable (fun Er ↦ (y Er -
        expectedIntensityRaw hΩb hdisj I₀ g w₀ Er) * g i Er.1 * D (w₁ i - w₀ i) Er.2) μ :=
      fun i ↦ (hdiff_int.bdd_mul (hgi_aesm i) (hE_prod.mp (hr_prod.mono fun _ hr hE ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hE.2 i).1]
        exact mul_le_mul (hE.2 i).2 (hr i).2.1 (abs_nonneg _) hMg0))).congr
        (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [show ψ₁ = fun Er ↦ ∑ i : Fin Nmat, (y Er - expectedIntensityRaw hΩb hdisj I₀ g w₀ Er) *
        g i Er.1 * D (w₁ i - w₀ i) Er.2 from funext fun _ ↦ by
      dsimp only [ψ₁, h]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_sum_finset Finset.univ fun i _ ↦ hFi_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_prod_symm _ (hFi_int i)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; exact integral_mul_const _ _)
  have hterm2 : ∫ Er, ψ₂ Er ∂μ = (1 / 2 : ℝ) * ∫ r, ∑ i : Fin Nmat, ∑ j : Fin Nmat,
      D (w₁ i - w₀ i) r * attenuationGramMatrix Emin Emax I₀ g i j *
        D (w₁ j - w₀ j) r ∂rayMeasure Ω ξ := by
    have hI₀h2_int : Integrable (fun Er ↦ I₀ Er.1 * (h Er) ^ 2) μ :=
      (hψ₂_int.const_mul (2 : ℝ)).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [ψ₂]; ring)
    rw [show ψ₂ = fun Er ↦ (1 / 2 : ℝ) * (I₀ Er.1 * (h Er) ^ 2) from
      funext fun _ ↦ by dsimp only [ψ₂]; ring, integral_const_mul, integral_prod_symm _ hI₀h2_int]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_); dsimp only
    rw [show (fun E ↦ I₀ E * (h (E, r)) ^ 2) =
      fun E ↦ I₀ E * (∑ i : Fin Nmat, D (w₁ i - w₀ i) r * g i E) ^ 2 from
      funext fun _ ↦ by dsimp only [h]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      ← quadForm_attenuationGramMatrix_eq Emin Emax hI₀_int hg_meas (fun i ↦
        ⟨Mg, (hg_nonneg i).mp ((hMg i).mono fun _ hle h0 ↦ by rwa [abs_of_nonneg h0])⟩)]
    simp only [dotProduct, Pi.star_apply, star_trivial, mulVec, Finset.mul_sum, mul_assoc]
  linarith [hle_int, hterm1, hterm2]

/-! ### 3. $L^1$/$L^2$/$L^q$ Stability of Optimal Photon Counts -/

/-- Strong $L^2(\Sigma)$ continuity of the optimal energy-integrated photon count
$\boldsymbol{w} \mapsto Y_{\boldsymbol{w}}$ on nonnegative material fields
$\boldsymbol{w} \in (L^q(\Omega))^{N_{\mathrm{mat}}}$ ($1 \le q \le \infty$). -/
theorem tendsto_optimalTotalPhotonCount_L2 {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {wk : ℕ → MaterialDistributionLp Ω q Nmat}
    {w : MaterialDistributionLp Ω q Nmat} (hwk : ∀ k, IsNonnegMaterial (wk k))
    (hw : IsNonnegMaterial w) (htend : Tendsto wk atTop (𝓝 w)) :
    Tendsto (fun k ↦ optimalTotalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
        hg_meas hg_nonneg hσ f (wk k)) atTop
      (𝓝 (optimalTotalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
        hg_meas hg_nonneg hσ f w)) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  obtain ⟨Mg, _, hMg⟩ := exists_uniform_bound_nonneg hg_bdd
  let Y := fun u : MaterialDistributionLp Ω q Nmat ↦
    optimalTotalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_nonneg hσ f u
  let Fop := fun u : MaterialDistributionLp Ω q Nmat ↦
    polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg 1
      (matLpToL1 hΩb q u)
  have hF_tend : Tendsto (fun k ↦ Fop (wk k)) atTop (𝓝 (Fop w)) :=
    tendsto_of_lipschitz_pi_sum ((∫ E, I₀ E ∂energyMeasure Emin Emax) * Mg * ‖divXRay hΩb hdisj 1‖)
      (((continuous_matLpToL1 hΩb q).tendsto w).comp htend) fun k ↦
        lipschitz_polyCTForward_L1 hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
          hg_nonneg Mg hMg (isNonnegMaterial_matLpToL1 hΩb (hwk k))
          (isNonnegMaterial_matLpToL1 hΩb hw)
  refine Filter.tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  obtain ⟨φ, _, hF_ae⟩ := exists_subseq_tendsto_ae_of_tendsto_Lp one_ne_zero (hF_tend.comp hψ)
  refine ⟨φ, ?_⟩
  have hF_raw : ∀ u, IsNonnegMaterial u →
      Fop u =ᵐ[rayMeasure Ω ξ] polyCTForwardRaw hΩb hdisj Emin Emax I₀ g u := fun u hu ↦
    (coeFn_polyCTForward_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_nonneg 1 (isNonnegMaterial_matLpToL1 hΩb hu)).trans
    (polyCTForwardRaw_matLpToL1_ae hΩb hdisj Emin Emax I₀ g u)
  have hY_ae : ∀ᵐ r ∂rayMeasure Ω ξ, Tendsto (fun m ↦ Y (wk (ψ (φ m))) r) atTop (𝓝 (Y w r)) := by
    filter_upwards [hF_ae, ae_all_iff.mpr fun m ↦ hF_raw (wk (ψ (φ m))) (hwk _), hF_raw w hw,
      ae_all_iff.mpr fun m ↦ coeFn_optimalTotalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀
        hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg hσ f (hwk (ψ (φ m))),
      coeFn_optimalTotalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int
        g hg_meas hg_nonneg hσ f hw] with r hrF hFk hFw hYk hYw
    have hrF' : Tendsto (fun m ↦ polyCTForwardRaw hΩb hdisj Emin Emax I₀ g (wk (ψ (φ m))) r)
        atTop (𝓝 (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r)) := by
      simpa only [Function.comp_def, hFk, hFw] using hrF
    have hgt : -Real.exp (-1) < (1 / σ ^ 2) *
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r * Real.exp (f r / σ ^ 2) :=
      lt_of_lt_of_le (neg_lt_zero.mpr (Real.exp_pos _)) (mul_nonneg (mul_nonneg (by positivity)
        (polyCTForwardRaw_nonneg hΩb hdisj Emin Emax I₀ hI₀_nonneg g w r)) (Real.exp_pos _).le)
    have hW := ((Real.continuousAt_lambertW hgt).tendsto.comp
      ((hrF'.const_mul (1 / σ ^ 2)).mul_const (Real.exp (f r / σ ^ 2)))).const_mul (σ ^ 2)
    simpa only [Function.comp_def, ← optimalTotalPhotonCountRaw_def, ← hYk, ← hYw] using hW
  let I₀_tot := ∫ E, I₀ E ∂energyMeasure Emin Emax
  have hbd_Y : ∀ u, IsNonnegMaterial u →
      ∀ᵐ r ∂rayMeasure Ω ξ, 0 ≤ Y u r ∧ Y u r ≤ |f r| + I₀_tot := fun u hu ↦ by
    filter_upwards [coeFn_optimalTotalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas
      hI₀_nonneg hI₀_int g hg_meas hg_nonneg hσ f hu,
      polyCTForwardRaw_bounds_ae hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
        hg_nonneg hu] with r hYr hFr
    have hpt := optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀
      hI₀_nonneg g hσ f u r
    rw [hYr]; exact ⟨hpt.1, by dsimp only [I₀_tot]; linarith [hpt.2.1, hFr.2]⟩
  have hsq : Tendsto (fun m ↦ ∫ r, (Y (wk (ψ (φ m))) r - Y w r) ^ 2 ∂rayMeasure Ω ξ)
      atTop (𝓝 0) := by
    have hmeas_sq : ∀ m, AEStronglyMeasurable
        (fun r ↦ (Y (wk (ψ (φ m))) r - Y w r) ^ 2) (rayMeasure Ω ξ) := fun m ↦
      ((Lp.aestronglyMeasurable (Y (wk (ψ (φ m))))).sub (Lp.aestronglyMeasurable (Y w))).pow 2
    have hdct := tendsto_integral_of_dominated_convergence (fun r ↦ (|f r| + I₀_tot) ^ 2)
      hmeas_sq (((Lp.memLp f).norm.add (memLp_const I₀_tot)).integrable_sq)
      (fun m ↦ by
        filter_upwards [hbd_Y (wk (ψ (φ m))) (hwk _), hbd_Y w hw] with _ hm hwr
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have habs : |Y (wk (ψ (φ m))) _ - Y w _| ≤ |f _| + I₀_tot :=
          abs_le.mpr ⟨by linarith [hm.1, hwr.2], by linarith [hm.2, hwr.1]⟩
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2)
      (hY_ae.mono fun _ hr ↦ by simpa only [sub_self, sq, zero_mul] using
        (hr.sub tendsto_const_nhds).pow 2)
    simpa only [sub_self, sq, zero_mul, integral_zero] using hdct
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun m ↦ Real.sqrt (∫ r, (Y (wk (ψ (φ m))) r - Y w r) ^ 2
      ∂rayMeasure Ω ξ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq
  refine hsqrt.congr fun m ↦ ?_
  have hnorm_sq : ‖Y (wk (ψ (φ m))) - Y w‖ ^ 2 =
      ∫ r, (Y (wk (ψ (φ m))) r - Y w r) ^ 2 ∂rayMeasure Ω ξ := by
    rw [Lp.norm_def, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat]
    have hdiff_int_sq : Integrable (fun r ↦ (Y (wk (ψ (φ m))) r - Y w r) ^ 2) (rayMeasure Ω ξ) :=
      ((Lp.memLp (Y (wk (ψ (φ m))))).sub (Lp.memLp (Y w))).integrable_sq
    have hl : ∫⁻ r, ‖(Y (wk (ψ (φ m))) - Y w) r‖ₑ ^ (2 : ℝ) ∂rayMeasure Ω ξ =
        ENNReal.ofReal (∫ r, (Y (wk (ψ (φ m))) r - Y w r) ^ 2 ∂rayMeasure Ω ξ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hdiff_int_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Y (wk (ψ (φ m)))) (Y w)] with _ hr
      rw [hr, Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hl, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Strong $L^1(\Sigma)$ continuity of the optimal energy-integrated photon count
$\boldsymbol{w} \mapsto Y_{\boldsymbol{w}}$ on nonnegative material fields
$\boldsymbol{w} \in (L^q(\Omega))^{N_{\mathrm{mat}}}$ ($1 \le q \le \infty$). -/
theorem tendsto_optimalTotalPhotonCount_L1 {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {wk : ℕ → MaterialDistributionLp Ω q Nmat}
    {w : MaterialDistributionLp Ω q Nmat} (hwk : ∀ k, IsNonnegMaterial (wk k))
    (hw : IsNonnegMaterial w) (htend : Tendsto wk atTop (𝓝 w)) :
    Tendsto (fun k ↦ ∫ r,
        |optimalTotalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
            hg_nonneg hσ f (wk k) r -
          optimalTotalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
            hg_nonneg hσ f w r| ∂rayMeasure Ω ξ) atTop (𝓝 0) :=
  have := isFiniteMeasure_rayMeasure Ω ξ
  tendsto_integral_abs_of_tendsto_Lp (tendsto_optimalTotalPhotonCount_L2 hΩb hdisj Emin Emax I₀ g
    hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd hσ f hwk hw htend)

/-- Strong $L^1([E_{\min}, E_{\max}] \times \Sigma)$ continuity of the optimal energy-resolved
photon count $\boldsymbol{w} \mapsto y_{\boldsymbol{w}}$ on nonnegative material fields
$\boldsymbol{w} \in (L^q(\Omega))^{N_{\mathrm{mat}}}$ ($1 \le q \le \infty$) for arbitrary
$f \in L^2(\Sigma)$. -/
theorem tendsto_optimalPhotonCount_L1 {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {wk : ℕ → MaterialDistributionLp Ω q Nmat}
    {w : MaterialDistributionLp Ω q Nmat} (hwk : ∀ k, IsNonnegMaterial (wk k))
    (hw : IsNonnegMaterial w) (htend : Tendsto wk atTop (𝓝 w)) :
    Tendsto (fun k ↦ optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
        hg_nonneg hσ f (wk k)) atTop
      (𝓝 (optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
        hg_nonneg hσ f w)) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  obtain ⟨Mg, _, hMg⟩ := exists_uniform_bound_nonneg hg_bdd
  let μ := energyRayMeasure Ω ξ Emin Emax
  let yw := fun u : MaterialDistributionLp Ω q Nmat ↦
    optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg hσ f u
  let Yw := fun u : MaterialDistributionLp Ω q Nmat ↦
    optimalTotalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg
      hσ f u
  let Iop := fun u : MaterialDistributionLp Ω q Nmat ↦
    expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg
      (matLpToL1 hΩb q u)
  have hI_tend : Tendsto (fun k ↦ Iop (wk k)) atTop (𝓝 (Iop w)) :=
    tendsto_of_lipschitz_pi_sum ((∫ E, I₀ E ∂energyMeasure Emin Emax) * Mg * ‖divXRay hΩb hdisj 1‖)
      (((continuous_matLpToL1 hΩb q).tendsto w).comp htend) fun k ↦
        lipschitz_expectedIntensity_L1 hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
          hg_meas hg_nonneg Mg hMg (isNonnegMaterial_matLpToL1 hΩb (hwk k))
          (isNonnegMaterial_matLpToL1 hΩb hw)
  have hY_L2 := tendsto_optimalTotalPhotonCount_L2 hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg
    hI₀_int hg_meas hg_nonneg hg_bdd hσ f hwk hw htend
  have hY_L1 := tendsto_optimalTotalPhotonCount_L1 hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg
    hI₀_int hg_meas hg_nonneg hg_bdd hσ f hwk hw htend
  refine Filter.tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  obtain ⟨φ₁, hφ₁_mono, hI_ae⟩ := exists_subseq_tendsto_ae_of_tendsto_Lp one_ne_zero
    (hI_tend.comp hψ)
  obtain ⟨φ₂, hφ₂_mono, hY_ae⟩ := exists_subseq_tendsto_ae_of_tendsto_Lp two_ne_zero
    (hY_L2.comp (hψ.comp hφ₁_mono.tendsto_atTop))
  let φ := φ₁ ∘ φ₂
  refine ⟨φ, ?_⟩
  have hI_raw : ∀ u, IsNonnegMaterial u → Iop u =ᵐ[μ] expectedIntensityRaw hΩb hdisj I₀ g u :=
    fun u hu ↦ (coeFn_expectedIntensity_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
      hI₀_int g hg_meas hg_nonneg (isNonnegMaterial_matLpToL1 hΩb hu)).trans
      (expectedIntensityRaw_matLpToL1_ae hΩb hdisj Emin Emax I₀ g u)
  have hy_id := fun (u : MaterialDistributionLp Ω q Nmat) (hu : IsNonnegMaterial u) ↦
    optimalPhotonCount_identities_and_minimality hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
      hI₀_int g hg_meas hg_nonneg hσ f hu
  have hy_ae : ∀ᵐ Er ∂μ, Tendsto (fun m ↦ yw (wk (ψ (φ m))) Er) atTop (𝓝 (yw w Er)) := by
    filter_upwards [hI_ae,
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hY_ae,
      ae_all_iff.mpr fun m ↦ hI_raw (wk (ψ (φ m))) (hwk _), hI_raw w hw,
      ae_all_iff.mpr fun m ↦ (hy_id (wk (ψ (φ m))) (hwk _)).1, (hy_id w hw).1]
      with Er hIEr hYEr hIrk hIrw hyk hyw
    have hIsub : Tendsto (fun m ↦ expectedIntensityRaw hΩb hdisj I₀ g (wk (ψ (φ m))) Er)
        atTop (𝓝 (expectedIntensityRaw hΩb hdisj I₀ g w Er)) := by
      have hsub : Tendsto (fun m ↦ Iop (wk (ψ (φ m))) Er) atTop (𝓝 (Iop w Er)) :=
        hIEr.comp hφ₂_mono.tendsto_atTop
      simpa only [hIrk, hIrw] using hsub
    have hYsub : Tendsto (fun m ↦ Yw (wk (ψ (φ m))) Er.2) atTop (𝓝 (Yw w Er.2)) := hYEr
    have hprod := hIsub.mul ((Real.continuous_exp.tendsto _).comp
      (((tendsto_const_nhds (x := f Er.2)).sub hYsub).div_const (σ ^ 2)))
    dsimp only [Function.comp_def, Yw] at hprod
    simpa only [yw, ← hyk, ← hyw] using hprod
  have hy_nn : ∀ u, IsNonnegMaterial u → ∀ᵐ Er ∂μ, 0 ≤ yw u Er := fun u hu ↦ by
    filter_upwards [(hy_id u hu).1,
      expectedIntensityRaw_nonneg_ae hΩb hdisj Emin Emax I₀ hI₀_nonneg g u] with _ hEq hInn
    rw [hEq]; exact mul_nonneg hInn (Real.exp_pos _).le
  have hint_eq : ∀ u, IsNonnegMaterial u → ∫ Er, yw u Er ∂μ = ∫ r, Yw u r ∂rayMeasure Ω ξ :=
    fun u hu ↦ by
      rw [← (integrable_and_integral_energyIntegralLp Emin Emax (yw u)).2]
      exact integral_congr_ae (hy_id u hu).2.1
  have hint_tend : Tendsto (fun m ↦ ∫ Er, yw (wk (ψ (φ m))) Er ∂μ)
      atTop (𝓝 (∫ Er, yw w Er ∂μ)) := by
    simp_rw [hint_eq (wk (ψ (φ _))) (hwk _), hint_eq w hw]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hL1_sub : Tendsto (fun m ↦ ∫ r, |Yw (wk (ψ (φ m))) r - Yw w r| ∂rayMeasure Ω ξ)
        atTop (𝓝 0) :=
      hY_L1.comp (hψ.comp (hφ₁_mono.comp hφ₂_mono).tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_sub
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [← integral_sub (((Lp.memLp _).mono_exponent one_le_two).integrable le_rfl)
      (((Lp.memLp _).mono_exponent one_le_two).integrable le_rfl)]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun r ↦ Yw (wk (ψ (φ m))) r - Yw w r)
  exact tendsto_L1_of_scheffe (fun m ↦ hy_nn (wk (ψ (φ m))) (hwk _)) (hy_nn w hw) hy_ae hint_tend

end Regular

/-! ### 4. Weighted Expected Intensity and Weighted Optimal Photon Count in $L^q(\Sigma)$ -/

/-- Pointwise energy-weighted expected intensity
$r \mapsto \int_{E_{\min}}^{E_{\max}} \mathscr{I}(\boldsymbol{w})(E, r) g_i(E)\,\mathrm{d}E$. -/
def weightedExpectedIntensityRaw {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat)
    (i : Fin Nmat) (r : RaySpace n) : ℝ :=
  ∫ E, expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E ∂energyMeasure Emin Emax

/-- Definitional unfolding of `weightedExpectedIntensityRaw`. -/
theorem weightedExpectedIntensityRaw_def {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) (r : RaySpace n) :
    weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g w i r =
      ∫ E, expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E ∂energyMeasure Emin Emax := by rfl

/-- Pointwise energy-weighted optimal photon count
$r \mapsto \int_{E_{\min}}^{E_{\max}} y_{\boldsymbol{w}}(E, r) g_i(E)\,\mathrm{d}E$. -/
def weightedOptimalPhotonCountRaw (σ : ℝ) (f : RaySpace n → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) (r : RaySpace n) : ℝ :=
  ∫ E, optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w (E, r) * g i E
    ∂energyMeasure Emin Emax

/-- Definitional unfolding of `weightedOptimalPhotonCountRaw`. -/
theorem weightedOptimalPhotonCountRaw_def (σ : ℝ) (f : RaySpace n → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) (r : RaySpace n) :
    weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w i r =
      ∫ E, optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w (E, r) * g i E
        ∂energyMeasure Emin Emax := by rfl

/-- Factorization identity
$\int_{E_{\min}}^{E_{\max}} y_{\boldsymbol{w}}(E, r) g_i(E)\,\mathrm{d}E =
  \bigl(\int_{E_{\min}}^{E_{\max}} \mathscr{I}(\boldsymbol{w})(E, r) g_i(E)\,\mathrm{d}E\bigr)
  \exp\bigl((f(r) - Y_{\boldsymbol{w}}(r)) / \sigma^2\bigr)$. -/
theorem weightedOptimalPhotonCountRaw_eq_mul_exp (σ : ℝ) (f : RaySpace n → ℝ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat)
    (i : Fin Nmat) (r : RaySpace n) :
    weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w i r =
      weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g w i r *
        Real.exp ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r) /
          σ ^ 2) := by
  rw [weightedOptimalPhotonCountRaw_def, weightedExpectedIntensityRaw_def, ← integral_mul_const]
  congr 1 with E; rw [optimalPhotonCountRaw_def]; ring

section WeightedRegular

variable (hI₀_meas : Measurable I₀)
  (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
  (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
  (hg_meas : ∀ i, Measurable (g i))
  (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)

include hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg

private lemma integrable_expectedIntensityRaw_mul_g_ae {i : Fin Nmat} {C : ℝ}
    (hgC : ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    ∀ᵐ r ∂rayMeasure Ω ξ,
      Integrable (fun E ↦ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E)
        (energyMeasure Emin Emax) ∧
      (∀ᵐ E ∂energyMeasure Emin Emax,
        0 ≤ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E ∧
        expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E ≤ I₀ E * C) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hswap := MeasureTheory.QuasiMeasurePreserving.ae
    Measure.measurePreserving_swap.quasiMeasurePreserving
    (expectedIntensityRaw_bounds_ae hΩb hdisj Emin Emax I₀ hI₀_nonneg g hg_nonneg hw)
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with r hr
  have hbds : ∀ᵐ E ∂energyMeasure Emin Emax,
      0 ≤ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E ∧
      expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E ≤ I₀ E * C := by
    filter_upwards [hr, hg_nonneg i, hgC, hI₀_nonneg] with _ hE hg0 hCE hI0
    exact ⟨mul_nonneg hE.1 hg0, mul_le_mul hE.2 hCE hg0 hI0⟩
  exact ⟨(hI₀_int.mul_const C).mono' (measurable_expectedIntensityRaw_mul_g_slice hΩb hdisj
      hI₀_meas hg_meas w i r).aestronglyMeasurable
    (hbds.mono fun _ hE ↦ by rw [Real.norm_of_nonneg hE.1]; exact hE.2), hbds⟩

/-- Uniform almost-everywhere $L^\infty(\Sigma)$ bounds for `weightedExpectedIntensityRaw` on
nonnegative material distributions. -/
theorem weightedExpectedIntensityRaw_bounds_ae {i : Fin Nmat} {C : ℝ}
    (hgC : ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    ∀ᵐ r ∂rayMeasure Ω ξ,
      0 ≤ weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g w i r ∧
        weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g w i r ≤
          (∫ E, I₀ E ∂energyMeasure Emin Emax) * C := by
  filter_upwards [integrable_expectedIntensityRaw_mul_g_ae hΩb hdisj Emin Emax I₀ g hI₀_meas
    hI₀_nonneg hI₀_int hg_meas hg_nonneg hgC hw] with r hr
  rw [weightedExpectedIntensityRaw_def]
  exact ⟨integral_nonneg_of_ae (hr.2.mono fun _ h ↦ h.1),
    by
      rw [← integral_mul_const]
      exact integral_mono_ae hr.1 (hI₀_int.mul_const C) (hr.2.mono fun _ h ↦ h.2)⟩

/-- Uniform almost-everywhere $L^\infty(\Sigma)$ bounds for `weightedOptimalPhotonCountRaw` when
$f$ is essentially bounded. -/
theorem weightedOptimalPhotonCountRaw_bounds_ae {i : Fin Nmat} {C : ℝ}
    (hgC : ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C) {σ : ℝ} (hσ : 0 < σ) {f : RaySpace n → ℝ}
    {Mf : ℝ} (hf_bdd : ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    ∀ᵐ r ∂rayMeasure Ω ξ,
      0 ≤ weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w i r ∧
        weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w i r ≤
          (∫ E, I₀ E ∂energyMeasure Emin Emax) * C * Real.exp (Mf / σ ^ 2) := by
  filter_upwards [weightedExpectedIntensityRaw_bounds_ae hΩb hdisj Emin Emax I₀ g hI₀_meas
    hI₀_nonneg hI₀_int hg_meas hg_nonneg hgC hw, hf_bdd] with r hr hfr
  rw [weightedOptimalPhotonCountRaw_eq_mul_exp]
  have hY0 := (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀ hI₀_nonneg
    g hσ f w r).1
  have hexp_le : Real.exp ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r) /
      σ ^ 2) ≤ Real.exp (Mf / σ ^ 2) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hfr).2]) (sq_nonneg σ))
  exact ⟨mul_nonneg hr.1 (Real.exp_pos _).le,
    mul_le_mul hr.2 hexp_le (Real.exp_pos _).le (hr.1.trans hr.2)⟩

variable (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)

include hg_bdd

/-- $L^p(\Sigma)$ regularity of `weightedExpectedIntensityRaw` ($1 \le p \le \infty$) on
nonnegative material distributions. -/
theorem memLp_weightedExpectedIntensityRaw {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞)
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) (i : Fin Nmat) :
    MemLp (weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g w i) p (rayMeasure Ω ξ) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  obtain ⟨C, hC⟩ := hg_bdd i
  have haesm : AEStronglyMeasurable (weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g w i)
      (rayMeasure Ω ξ) :=
    (((aestronglyMeasurable_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas g hg_meas w).mul
      ((hg_meas i).comp measurable_fst).aestronglyMeasurable).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
  exact (memLp_top_of_bound haesm ((∫ E, I₀ E ∂energyMeasure Emin Emax) * C)
    ((weightedExpectedIntensityRaw_bounds_ae hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
      hg_meas hg_nonneg hC hw).mono fun _ hr ↦ by
      rw [Real.norm_of_nonneg hr.1]; exact hr.2)).mono_exponent le_top

/-- Energy-weighted expected intensity $\int_{E_{\min}}^{E_{\max}} \mathscr{I}(\boldsymbol{w}) g_i\,
\mathrm{d}E \in L^p(\Sigma)$ (clamping negative material components to $0$). -/
def weightedExpectedIntensityLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞)
    (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) : Lp ℝ p (rayMeasure Ω ξ) :=
  (memLp_weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
    hg_meas hg_nonneg hg_bdd p (isNonnegMaterial_sup_zero_aux w) i).toLp
    (weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g (fun j ↦ w j ⊔ 0) i)

/-- Almost-everywhere representative of `weightedExpectedIntensityLp` on nonnegative material
fields. -/
theorem coeFn_weightedExpectedIntensityLp_of_nonneg {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞)
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) (i : Fin Nmat) :
    weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
      hg_nonneg hg_bdd p w i =ᵐ[rayMeasure Ω ξ]
      weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g w i :=
  (MemLp.coeFn_toLp _).trans (EventuallyEq.of_eq (congrArg
    (fun u ↦ weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g u i)
    (sup_zero_eq_self_of_nonneg_aux hw)))

/-- $L^p(\Sigma)$ regularity of `weightedOptimalPhotonCountRaw` ($1 \le p \le \infty$) on
nonnegative material distributions for essentially bounded measurements $f$. -/
theorem memLp_weightedOptimalPhotonCountRaw {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf) {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞)
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) (i : Fin Nmat) :
    MemLp (weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w i) p
      (rayMeasure Ω ξ) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have ⟨C, hC⟩ := hg_bdd i; have ⟨Mf, hMf⟩ := hf_bdd
  have haesm : AEStronglyMeasurable
      (weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w i) (rayMeasure Ω ξ) := by
    rw [show weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w i =
      fun r ↦ weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g w i r *
        Real.exp ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r) / σ ^ 2)
      from funext fun r ↦ weightedOptimalPhotonCountRaw_eq_mul_exp hΩb hdisj Emin Emax I₀ g σ f
        w i r]
    exact (memLp_weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg
      hI₀_int hg_meas hg_nonneg hg_bdd ⊤ hw i).aestronglyMeasurable.mul
      ((Real.continuous_exp.comp (continuous_id.div_const (σ ^ 2))).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable f).sub (memLp_two_optimalTotalPhotonCountRaw hΩb hdisj Emin Emax
          I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg hσ f hw).aestronglyMeasurable))
  exact (memLp_top_of_bound haesm ((∫ E, I₀ E ∂energyMeasure Emin Emax) * C * Real.exp (Mf / σ ^ 2))
    ((weightedOptimalPhotonCountRaw_bounds_ae hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
      hg_meas hg_nonneg hC hσ hMf hw).mono fun _ hr ↦ by
      rw [Real.norm_of_nonneg hr.1]; exact hr.2)).mono_exponent le_top

/-- Energy-weighted optimal photon count
$\int_{E_{\min}}^{E_{\max}} y_{\boldsymbol{w}} g_i\,\mathrm{d}E \in L^p(\Sigma)$ for essentially
bounded measurements $f$ (clamping negative material components to $0$). -/
def weightedOptimalPhotonCountLp {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf) {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞)
    (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) : Lp ℝ p (rayMeasure Ω ξ) :=
  (memLp_weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
    hg_meas hg_nonneg hg_bdd hσ f hf_bdd p (isNonnegMaterial_sup_zero_aux w) i).toLp
    (weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (fun j ↦ w j ⊔ 0) i)

/-- Almost-everywhere representative of `weightedOptimalPhotonCountLp` on nonnegative material
fields. -/
theorem coeFn_weightedOptimalPhotonCountLp_of_nonneg {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞) {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) (i : Fin Nmat) :
    weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
      hg_nonneg hg_bdd hσ f hf_bdd p w i =ᵐ[rayMeasure Ω ξ]
      weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w i :=
  (MemLp.coeFn_toLp _).trans (EventuallyEq.of_eq (congrArg
    (fun u ↦ weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f u i)
    (sup_zero_eq_self_of_nonneg_aux hw)))

/-- Almost-everywhere identification of `weightedOptimalPhotonCountLp` with the energy integral
of `optimalPhotonCount` weighted by $g_i$. -/
theorem coeFn_weightedOptimalPhotonCountLp_eq_integral_optimalPhotonCount {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞) {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) (i : Fin Nmat) :
    ∀ᵐ r ∂rayMeasure Ω ξ,
      weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
        hg_nonneg hg_bdd hσ f hf_bdd p w i r =
        ∫ E, optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
          hg_nonneg hσ f w (E, r) * g i E ∂energyMeasure Emin Emax := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  filter_upwards [coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas
    hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd p hw i,
    Measure.ae_ae_of_ae_prod (MeasureTheory.QuasiMeasurePreserving.ae
      Measure.measurePreserving_swap.quasiMeasurePreserving
      (coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
        hg_meas hg_nonneg hσ f hw))] with r hr hEr
  rw [hr, weightedOptimalPhotonCountRaw_def]
  exact integral_congr_ae (hEr.mono fun _ hE ↦ by dsimp only [Prod.swap] at hE; dsimp only; rw [hE])

/-- Strong $L^q(\Sigma)$ continuity of the energy-weighted expected intensity
$\boldsymbol{w} \mapsto \int_{E_{\min}}^{E_{\max}} \mathscr{I}(\boldsymbol{w}) g_i\,\mathrm{d}E$
on nonnegative material fields in $(L^q(\Omega))^{N_{\mathrm{mat}}}$ ($1 \le q \le \infty$). -/
theorem tendsto_weightedExpectedIntensityLp_Lq {q : ℝ≥0∞} [hq : Fact (1 ≤ q)]
    {wk : ℕ → MaterialDistributionLp Ω q Nmat} {w : MaterialDistributionLp Ω q Nmat}
    (hwk : ∀ k, IsNonnegMaterial (wk k)) (hw : IsNonnegMaterial w)
    (htend : Tendsto wk atTop (𝓝 w)) (i : Fin Nmat) :
    Tendsto (fun k ↦ weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg
        hI₀_int hg_meas hg_nonneg hg_bdd q (wk k) i) atTop
      (𝓝 (weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
        hg_meas hg_nonneg hg_bdd q w i)) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  obtain ⟨Mg, hMg0, hMg⟩ := exists_uniform_bound_nonneg hg_bdd
  let K : ℝ := (∫ E, I₀ E ∂energyMeasure Emin Emax) * Mg ^ 2
  have hK0 : 0 ≤ K := mul_nonneg (integral_nonneg_of_ae hI₀_nonneg) (sq_nonneg Mg)
  let W := fun u : MaterialDistributionLp Ω q Nmat ↦
    weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
      hg_nonneg hg_bdd q u i
  refine tendsto_of_lipschitz_pi_sum (K * ‖divXRay hΩb hdisj q‖) htend fun k ↦ ?_
  have hcoe : ∀ u, IsNonnegMaterial u →
      W u =ᵐ[rayMeasure Ω ξ] weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g u i :=
    fun _ hu ↦ coeFn_weightedExpectedIntensityLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas
      hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd q hu i
  have hbd := fun (u : MaterialDistributionLp Ω q Nmat) (hu : IsNonnegMaterial u) ↦
    integrable_expectedIntensityRaw_mul_g_ae hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg
      hI₀_int hg_meas hg_nonneg (hMg i) hu
  have hD_sub : ∀ j : Fin Nmat, ∀ᵐ r ∂rayMeasure Ω ξ,
      divXRay hΩb hdisj q (wk k j) r - divXRay hΩb hdisj q (w j) r =
        divXRay hΩb hdisj q (wk k j - w j) r := fun j ↦ by
    filter_upwards [Lp.coeFn_sub (divXRay hΩb hdisj q (wk k j))
      (divXRay hΩb hdisj q (w j))] with _ hr; rw [map_sub, hr, Pi.sub_apply]
  have hpt_r : ∀ᵐ r ∂rayMeasure Ω ξ, ‖(W (wk k) - W w) r‖ ≤
      K * ∑ j : Fin Nmat, ‖divXRay hΩb hdisj q (wk k j - w j) r‖ := by
    filter_upwards [Lp.coeFn_sub (W (wk k)) (W w), hcoe (wk k) (hwk k), hcoe w hw,
      hbd (wk k) (hwk k), hbd w hw,
      Measure.ae_ae_of_ae_prod (MeasureTheory.QuasiMeasurePreserving.ae
        Measure.measurePreserving_swap.quasiMeasurePreserving
        (abs_expectedIntensityRaw_sub_le_ae hΩb hdisj Emin Emax I₀ hI₀_nonneg g hg_nonneg Mg hMg
          (hwk k) hw)),
      ae_all_iff.mpr hD_sub] with r hsub hWk hWw hIk hIw hEr hDr
    rw [hsub, Pi.sub_apply, hWk, hWw, weightedExpectedIntensityRaw_def,
      weightedExpectedIntensityRaw_def, ← integral_sub hIk.1 hIw.1]
    have hdom : ∀ᵐ E ∂energyMeasure Emin Emax,
        ‖expectedIntensityRaw hΩb hdisj I₀ g (wk k) (E, r) * g i E -
          expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E‖ ≤
        I₀ E * (Mg ^ 2 * ∑ j : Fin Nmat, ‖divXRay hΩb hdisj q (wk k j - w j) r‖) := by
      filter_upwards [hEr, hg_nonneg i, hMg i, hI₀_nonneg] with _ hE hgi0 hgiM hI0
      dsimp only [Prod.swap] at hE
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hgi0]
      rw [show (∑ j : Fin Nmat, |divXRay hΩb hdisj q (wk k j) r - divXRay hΩb hdisj q (w j) r|) =
        ∑ j : Fin Nmat, ‖divXRay hΩb hdisj q (wk k j - w j) r‖ from
        Finset.sum_congr rfl fun j _ ↦ by rw [hDr j, Real.norm_eq_abs]] at hE
      calc |expectedIntensityRaw hΩb hdisj I₀ g (wk k) (_, r) -
              expectedIntensityRaw hΩb hdisj I₀ g w (_, r)| * g i _
          ≤ (I₀ _ * Mg * ∑ j : Fin Nmat, ‖divXRay hΩb hdisj q (wk k j - w j) r‖) * Mg :=
            mul_le_mul hE hgiM hgi0
              (mul_nonneg (mul_nonneg hI0 hMg0) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        _ = I₀ _ * (Mg ^ 2 * ∑ j : Fin Nmat, ‖divXRay hΩb hdisj q (wk k j - w j) r‖) := by ring
    calc ‖∫ E, (expectedIntensityRaw hΩb hdisj I₀ g (wk k) (E, r) * g i E -
            expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E) ∂energyMeasure Emin Emax‖
        ≤ ∫ E, ‖expectedIntensityRaw hΩb hdisj I₀ g (wk k) (E, r) * g i E -
            expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E‖ ∂energyMeasure Emin Emax :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ E, I₀ E * (Mg ^ 2 * ∑ j : Fin Nmat, ‖divXRay hΩb hdisj q (wk k j - w j) r‖)
            ∂energyMeasure Emin Emax := integral_mono_ae (hIk.1.sub hIw.1).norm
          (hI₀_int.mul_const _) hdom
      _ = K * ∑ j : Fin Nmat, ‖divXRay hΩb hdisj q (wk k j - w j) r‖ := by
          rw [integral_mul_const]; dsimp only [K]; ring
  let gsum : RaySpace n → ℝ := ∑ j : Fin Nmat, fun r ↦ ‖divXRay hΩb hdisj q (wk k j - w j) r‖
  have heLp : eLpNorm (W (wk k) - W w) q (rayMeasure Ω ξ) ≤ ENNReal.ofReal K *
      ∑ j : Fin Nmat, eLpNorm (divXRay hΩb hdisj q (wk k j - w j)) q (rayMeasure Ω ξ) :=
    calc eLpNorm (W (wk k) - W w) q (rayMeasure Ω ξ)
        ≤ eLpNorm (K • gsum) q (rayMeasure Ω ξ) :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hpt_r.mono fun r hr ↦ by
            have hgsum_r : gsum r = ∑ j, ‖divXRay hΩb hdisj q (wk k j - w j) r‖ := by simp [gsum]
            rw [Pi.smul_apply, smul_eq_mul, hgsum_r, Real.norm_of_nonneg
              (mul_nonneg hK0 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]
            exact hr)
      _ = ENNReal.ofReal K * eLpNorm gsum q (rayMeasure Ω ξ) := by
          simpa only [Real.eNorm_eq_ofReal hK0] using eLpNorm_const_smul K gsum q (rayMeasure Ω ξ)
      _ ≤ ENNReal.ofReal K * ∑ j : Fin Nmat,
            eLpNorm (fun r ↦ ‖divXRay hΩb hdisj q (wk k j - w j) r‖) q (rayMeasure Ω ξ) := by
          gcongr; exact eLpNorm_sum_le hq.out
      _ = ENNReal.ofReal K * ∑ j : Fin Nmat,
            eLpNorm (divXRay hΩb hdisj q (wk k j - w j)) q (rayMeasure Ω ξ) := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ eLpNorm_norm _ (Lp.aestronglyMeasurable _)
  calc ‖W (wk k) - W w‖ = (eLpNorm (W (wk k) - W w) q (rayMeasure Ω ξ)).toReal := Lp.norm_def _
    _ ≤ (ENNReal.ofReal K * ∑ j : Fin Nmat,
          eLpNorm (divXRay hΩb hdisj q (wk k j - w j)) q (rayMeasure Ω ξ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr fun j (_ : j ∈ Finset.univ) ↦
            (Lp.memLp (divXRay hΩb hdisj q (wk k j - w j))).eLpNorm_lt_top.ne)) heLp
    _ = K * ∑ j : Fin Nmat, ‖divXRay hΩb hdisj q (wk k j - w j)‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0,
          ENNReal.toReal_sum fun _ _ ↦ (Lp.memLp _).eLpNorm_lt_top.ne]; simp_rw [Lp.norm_def]
    _ ≤ K * ∑ j : Fin Nmat, ‖divXRay hΩb hdisj q‖ * ‖wk k j - w j‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun _ _ ↦ (divXRay hΩb hdisj q).le_opNorm _) hK0
    _ = K * ‖divXRay hΩb hdisj q‖ * ∑ j : Fin Nmat, ‖wk k j - w j‖ := by
        rw [← Finset.mul_sum]; ring

/-- Strong $L^q(\Sigma)$ continuity of the energy-weighted optimal photon count
$\boldsymbol{w} \mapsto \int_{E_{\min}}^{E_{\max}} y_{\boldsymbol{w}} g_i\,\mathrm{d}E$ on
nonnegative material fields in $(L^q(\Omega))^{N_{\mathrm{mat}}}$ for every finite exponent
$1 \le q < \infty$ and essentially bounded measurement $f$. -/
theorem tendsto_weightedOptimalPhotonCountLp_Lq {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {wk : ℕ → MaterialDistributionLp Ω q Nmat} {w : MaterialDistributionLp Ω q Nmat}
    (hwk : ∀ k, IsNonnegMaterial (wk k)) (hw : IsNonnegMaterial w)
    (htend : Tendsto wk atTop (𝓝 w)) (i : Fin Nmat) :
    Tendsto (fun k ↦ weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg
        hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd q (wk k) i) atTop
      (𝓝 (weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
        hg_meas hg_nonneg hg_bdd hσ f hf_bdd q w i)) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have ⟨Ci, hCi⟩ := hg_bdd i; have ⟨Mf, hMf⟩ := hf_bdd
  let Amax : ℝ := (∫ E, I₀ E ∂energyMeasure Emin Emax) * max Ci 0
  have hAmax0 : 0 ≤ Amax := mul_nonneg (integral_nonneg_of_ae hI₀_nonneg) (le_max_right _ _)
  have hCi' : ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ max Ci 0 :=
    hCi.mono fun _ hE ↦ hE.trans (le_max_left _ _)
  let EmaxExp : ℝ := Real.exp (Mf / σ ^ 2)
  let U := fun v : MaterialDistributionLp Ω q Nmat ↦ weightedOptimalPhotonCountLp hΩb hdisj Emin
    Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd q v i
  let A := fun v : MaterialDistributionLp Ω q Nmat ↦ weightedExpectedIntensityLp hΩb hdisj Emin
    Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd q v i
  let Y := fun v : MaterialDistributionLp Ω q Nmat ↦ optimalTotalPhotonCount hΩb hdisj Emin Emax I₀
    hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg hσ f v
  have hcoe_U : ∀ v, IsNonnegMaterial v →
      U v =ᵐ[rayMeasure Ω ξ] weightedOptimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f v i :=
    fun _ hv ↦ coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas
      hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd q hv i
  have hcoe_A : ∀ v, IsNonnegMaterial v →
      A v =ᵐ[rayMeasure Ω ξ] weightedExpectedIntensityRaw hΩb hdisj Emin Emax I₀ g v i :=
    fun _ hv ↦ coeFn_weightedExpectedIntensityLp_of_nonneg hΩb hdisj Emin Emax I₀ g hI₀_meas
      hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd q hv i
  have hcoe_Y : ∀ v, IsNonnegMaterial v →
      Y v =ᵐ[rayMeasure Ω ξ] optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f v :=
    fun _ hv ↦ coeFn_optimalTotalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
      hI₀_int g hg_meas hg_nonneg hσ f hv
  have hbd_U := fun (v : MaterialDistributionLp Ω q Nmat) (hv : IsNonnegMaterial v) ↦
    weightedOptimalPhotonCountRaw_bounds_ae hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
      hg_meas hg_nonneg hCi' hσ hMf hv
  refine tendsto_Lq_of_tendsto_L1_of_ae_bounds hq_top (C := Amax * EmaxExp) (fun k ↦ ?_) ?_
  · filter_upwards [hcoe_U (wk k) (hwk k), hcoe_U w hw, hbd_U (wk k) (hwk k), hbd_U w hw]
      with _ huk hu hkbd hubd
    rw [huk, hu, abs_le]; exact ⟨by linarith [hkbd.1, hubd.2], by linarith [hkbd.2, hubd.1]⟩
  · have ha_L1 := tendsto_integral_abs_of_tendsto_Lp (tendsto_weightedExpectedIntensityLp_Lq hΩb
      hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd hwk hw htend i)
    have hY_L1 := tendsto_optimalTotalPhotonCount_L1 hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg
      hI₀_int hg_meas hg_nonneg hg_bdd hσ f hwk hw htend
    have hL1_real : Tendsto (fun k ↦ ∫ r, |U (wk k) r - U w r| ∂rayMeasure Ω ξ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero, add_zero] using
          (ha_L1.const_mul EmaxExp).add (hY_L1.const_mul (Amax * EmaxExp / σ ^ 2)))
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_
      have hint_a := integrable_abs_sub_Lp (A (wk k)) (A w)
      have hint_Y := integrable_abs_sub_Lp (Y (wk k)) (Y w)
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_a.const_mul EmaxExp) (hint_Y.const_mul _)]
      refine integral_mono_ae (integrable_abs_sub_Lp (U (wk k)) (U w))
        ((hint_a.const_mul EmaxExp).add (hint_Y.const_mul _)) ?_
      filter_upwards [hcoe_U (wk k) (hwk k), hcoe_U w hw, hcoe_A (wk k) (hwk k), hcoe_A w hw,
        hcoe_Y (wk k) (hwk k), hcoe_Y w hw, weightedExpectedIntensityRaw_bounds_ae hΩb hdisj Emin
          Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg hCi' hw, hMf]
        with r huk hu hak ha hYk hY habd hfr
      rw [huk, hu, weightedOptimalPhotonCountRaw_eq_mul_exp,
        weightedOptimalPhotonCountRaw_eq_mul_exp, ← hak, ← ha, ← hYk, ← hY]
      have hYk0 : 0 ≤ Y (wk k) r := hYk ▸ (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb
        hdisj Emin Emax I₀ hI₀_nonneg g hσ f (wk k) r).1
      have hY0 : 0 ≤ Y w r := hY ▸ (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin
        Emax I₀ hI₀_nonneg g hσ f w r).1
      have hx1 : (f r - Y (wk k) r) / σ ^ 2 ≤ Mf / σ ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp hfr).2]) (sq_nonneg σ)
      have hx2 : (f r - Y w r) / σ ^ 2 ≤ Mf / σ ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp hfr).2]) (sq_nonneg σ)
      have hexp_diff : |Real.exp ((f r - Y (wk k) r) / σ ^ 2) -
          Real.exp ((f r - Y w r) / σ ^ 2)| ≤ EmaxExp * (|Y (wk k) r - Y w r| / σ ^ 2) := by
        have hlip_e := abs_exp_sub_exp_le_of_le hx1 hx2
        rw [show (f r - Y (wk k) r) / σ ^ 2 - (f r - Y w r) / σ ^ 2 = -(Y (wk k) r - Y w r) / σ ^ 2
          by ring, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hσ)] at hlip_e
        exact hlip_e
      rw [show A (wk k) r * Real.exp ((f r - Y (wk k) r) / σ ^ 2) -
          A w r * Real.exp ((f r - Y w r) / σ ^ 2) =
        (A (wk k) r - A w r) * Real.exp ((f r - Y (wk k) r) / σ ^ 2) +
          A w r * (Real.exp ((f r - Y (wk k) r) / σ ^ 2) -
            Real.exp ((f r - Y w r) / σ ^ 2)) by ring]
      calc |(A (wk k) r - A w r) * Real.exp ((f r - Y (wk k) r) / σ ^ 2) +
              A w r * (Real.exp ((f r - Y (wk k) r) / σ ^ 2) - Real.exp ((f r - Y w r) / σ ^ 2))|
          ≤ |A (wk k) r - A w r| * Real.exp ((f r - Y (wk k) r) / σ ^ 2) +
              |A w r| * |Real.exp ((f r - Y (wk k) r) / σ ^ 2) -
                Real.exp ((f r - Y w r) / σ ^ 2)| := by
            simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using abs_add_le
              ((A (wk k) r - A w r) * Real.exp ((f r - Y (wk k) r) / σ ^ 2))
              (A w r * (Real.exp ((f r - Y (wk k) r) / σ ^ 2) - Real.exp ((f r - Y w r) / σ ^ 2)))
        _ ≤ |A (wk k) r - A w r| * EmaxExp + Amax * (EmaxExp * (|Y (wk k) r - Y w r| / σ ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx1) (abs_nonneg _))
              (mul_le_mul (by rw [ha, abs_of_nonneg habd.1]; exact habd.2)
                hexp_diff (abs_nonneg _) hAmax0)
        _ = EmaxExp * |A (wk k) r - A w r| + Amax * EmaxExp / σ ^ 2 * |Y (wk k) r - Y w r| := by
            ring
    have hofReal : Tendsto (fun k ↦ ENNReal.ofReal (∫ r, |U (wk k) r - U w r| ∂rayMeasure Ω ξ))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hL1_real
    refine hofReal.congr fun k ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_sub_Lp (U (wk k)) (U w))
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    simp_rw [Real.eNorm_eq_ofReal_abs]; rfl

end WeightedRegular

end Energy

end Geometry

end Papers.arxiv_2206_02908
