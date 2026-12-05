module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Dalle, Léo Baty, Louis Bouvier,
   Axel Parmentier, "Learning with Combinatorial Optimization Layers: a Probabilistic Approach",
   arXiv:2207.13513 (v1), https://arxiv.org/abs/2207.13513. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13513.Defs
public import Papers.arxiv_2207_13513.AdditivePerturbation
public import Papers.arxiv_2207_13513.MultiplicativePerturbation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Inexact Oracle Jacobian Bounds for Perturbed Combinatorial Optimization Layers

Jacobian error bounds for inexact combinatorial optimization oracles under additive and
multiplicative Gaussian perturbations, together with finite-vertex counterexamples to the
exponent-mismatched printed inequalities in `arXiv:2207.13513v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_13513.oracleSupDist`, `Papers.arxiv_2207_13513.minAbsCoord`: supremum
  Euclidean oracle discrepancy $\lVert g - f \rVert_\infty$ and minimum absolute coordinate
  $\min_i |\theta_i|$.
- `Papers.arxiv_2207_13513.integral_norm_sq_stdGaussian`,
  `Papers.arxiv_2207_13513.integral_norm_stdGaussian_le_sqrt`: standard Gaussian second moment
  $\mathbb{E}[\lVert Z \rVert_2^2] = d$ and first moment bound $\mathbb{E}[\lVert Z \rVert_2]
  \le \sqrt{d}$.
- `Papers.arxiv_2207_13513.norm_fderiv_perturbedAdditiveLayer_sub_le`,
  `Papers.arxiv_2207_13513.norm_sq_fderiv_perturbedAdditiveLayer_sub_le`,
  `Papers.arxiv_2207_13513.norm_fderiv_perturbedMultiplicativeLayer_sub_le`,
  `Papers.arxiv_2207_13513.norm_sq_fderiv_perturbedMultiplicativeLayer_sub_le`: sharp unsquared
  and squared spectral-norm error bounds for inexact CO oracles.
- `Papers.arxiv_2207_13513.inexact_oracles_additive_printed_counterexample`,
  `Papers.arxiv_2207_13513.inexact_oracles_multiplicative_printed_counterexample`: explicit
  counterexamples on two-vertex simplices refuting the printed exponent-mismatched inequalities.

## Source correspondence

Anchored to `inferopt_paper_v2.tex` (`arXiv:2207.13513v1`):
- Proposition  (lines 868–878) and Appendix A.3
   (lines 1441–1467).

## Formalization Notes

The printed bounds in  write squared LHS
$\lVert J_\theta \widehat{g} - J_\theta \widehat{f} \rVert^2$ bounded by unsquared RHS
$(\sqrt{d}/\varepsilon)\lVert g - f \rVert_\infty$ and
$(\sqrt{d}/(\varepsilon \min_i |\theta_i|))\lVert g - f \rVert_\infty$, whereas Appendix A.3 proves
the squared RHS $(d/\varepsilon^2)\lVert g - f \rVert_\infty^2$ and
$(d/(\varepsilon^2 \min_i |\theta_i|^2))\lVert g - f \rVert_\infty^2$ (equivalently unsquared LHS).
Both repaired inequalities and explicit counterexamples refuting the printed bounds are proved
here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_13513

open MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace NNReal ENNReal

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "μStd(" d ")" => stdGaussian (EuclideanSpace ℝ (Fin d))

/-! ### Inexact oracle supremum distance and coordinate bounds -/

/-- Supremum Euclidean discrepancy $\lVert g - f \rVert_\infty$ between two CO oracles. -/
noncomputable def oracleSupDist {d : ℕ} (g f : Euc(d) → Euc(d)) : ℝ :=
  sSup (Set.range fun u ↦ ‖g u - f u‖)

theorem oracleSupDist_def {d : ℕ} (g f : Euc(d) → Euc(d)) :
    oracleSupDist g f = sSup (Set.range fun u ↦ ‖g u - f u‖) := by rfl

/-- The oracle supremum discrepancy is always nonnegative. -/
theorem oracleSupDist_nonneg {d : ℕ} (g f : Euc(d) → Euc(d)) : 0 ≤ oracleSupDist g f := by
  rw [oracleSupDist_def]; exact Real.sSup_nonneg fun _ ⟨_, hu⟩ ↦ hu ▸ norm_nonneg _

/-- Boundedness of `g` and `f` implies `BddAbove` for pointwise discrepancy norms. -/
theorem bddAbove_norm_sub_of_bounded {d : ℕ} {g f : Euc(d) → Euc(d)} {B₁ B₂ : ℝ}
    (hg : ∀ u, ‖g u‖ ≤ B₁) (hf : ∀ u, ‖f u‖ ≤ B₂) :
    BddAbove (Set.range fun u ↦ ‖g u - f u‖) :=
  ⟨B₁ + B₂, by rintro _ ⟨u, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (hg u) (hf u))⟩

/-- Finite-image `g` and `f` have bounded pointwise discrepancy norms. -/
theorem bddAbove_norm_sub_of_mem_finset {d : ℕ} {V₁ V₂ : Finset Euc(d)} {g f : Euc(d) → Euc(d)}
    (hg : ∀ u, g u ∈ V₁) (hf : ∀ u, f u ∈ V₂) : BddAbove (Set.range fun u ↦ ‖g u - f u‖) :=
  bddAbove_norm_sub_of_bounded
    (B₁ := V₁.sup' ⟨g 0, hg 0⟩ (fun v ↦ ‖v‖)) (B₂ := V₂.sup' ⟨f 0, hf 0⟩ (fun v ↦ ‖v‖))
    (fun u ↦ Finset.le_sup' (fun v ↦ ‖v‖) (hg u))
    (fun u ↦ Finset.le_sup' (fun v ↦ ‖v‖) (hf u))

/-- Pointwise oracle error is bounded by `oracleSupDist` when the discrepancy is bounded. -/
theorem norm_sub_le_oracleSupDist {d : ℕ} {g f : Euc(d) → Euc(d)}
    (hbdd : BddAbove (Set.range fun u ↦ ‖g u - f u‖)) (u : Euc(d)) :
    ‖g u - f u‖ ≤ oracleSupDist g f := le_csSup hbdd ⟨u, rfl⟩

/-- Minimum absolute coordinate $\min_i |\theta_i|$ for positive dimension $d > 0$. -/
def minAbsCoord {d : ℕ} (hd : 0 < d) (θ : Euc(d)) : ℝ :=
  (Finset.univ : Finset (Fin d)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun i ↦ |θ i|)

theorem minAbsCoord_def {d : ℕ} (hd : 0 < d) (θ : Euc(d)) :
    minAbsCoord hd θ = (Finset.univ : Finset (Fin d)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun i ↦ |θ i|) := by rfl

/-- Each absolute coordinate $|\theta_i|$ dominates `minAbsCoord hd θ`. -/
theorem minAbsCoord_le {d : ℕ} (hd : 0 < d) (θ : Euc(d)) (i : Fin d) :
    minAbsCoord hd θ ≤ |θ i| := Finset.inf'_le (fun j ↦ |θ j|) (Finset.mem_univ i)

/-- The minimum absolute coordinate is nonnegative. -/
theorem minAbsCoord_nonneg {d : ℕ} (hd : 0 < d) (θ : Euc(d)) : 0 ≤ minAbsCoord hd θ :=
  Finset.le_inf' _ _ fun i _ ↦ abs_nonneg (θ i)

/-- If every coordinate $\theta_i$ is nonzero, then $\min_i |\theta_i| > 0$. -/
theorem minAbsCoord_pos {d : ℕ} (hd : 0 < d) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    0 < minAbsCoord hd θ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hθ i)

/-! ### Second moment of standard Gaussian and sharp Jacobian error bounds -/

private lemma continuous_shift {d : ℕ} (ε : ℝ) (θ : Euc(d)) :
    Continuous (fun z : Euc(d) ↦ θ + ε • z) := continuous_const.add (continuous_const_smul ε)

private lemma continuous_multPerturb {d : ℕ} (ε : ℝ) (θ : Euc(d)) :
    Continuous (multPerturb ε θ) :=
  (show multPerturb ε θ = Optimization.diagCLM θ.ofLp ∘ logNormalFactor ε by
    ext z i; simp [multPerturb_apply]) ▸
    (Optimization.diagCLM θ.ofLp).continuous.comp ((funext (logNormalFactor_def ε)) ▸
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        Real.continuous_exp.comp
          ((continuous_const.mul (EuclideanSpace.proj i).continuous).sub continuous_const)))

private lemma hasLaw_eval_stdGaussian {d : ℕ} (i : Fin d) :
    HasLaw (fun z : Euc(d) ↦ z i) (gaussianReal 0 1) μStd(d) :=
  { aemeasurable := (EuclideanSpace.proj i).continuous.measurable.aemeasurable
    map_eq := by
      have hm : Measurable (fun z : Euc(d) ↦ z i) := (EuclideanSpace.proj i).continuous.measurable
      rw [← map_pi_eq_stdGaussian, Measure.map_map hm (PiLp.continuous_toLp 2 _).measurable]
      exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq }

/-- Second moment $\mathbb{E}[\lVert Z \rVert_2^2] = d$ for $Z \sim \mathcal{N}(0, I_d)$. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ z : Euc(d), ‖z‖ ^ 2 ∂μStd(d) = (d : ℝ) := by
  have hint_i : ∀ i : Fin d, Integrable (fun z : Euc(d) ↦ (z i) ^ 2) μStd(d) := fun i ↦
    ((hasLaw_eval_stdGaussian i).memLp (memLp_id_gaussianReal 2)).integrable_sq
  have heval_i : ∀ i : Fin d, ∫ z : Euc(d), (z i) ^ 2 ∂μStd(d) = 1 := fun i ↦ by
    have hlaw := hasLaw_eval_stdGaussian (d := d) i
    have hvar : Var[fun z : Euc(d) ↦ z i; μStd(d)] = 1 := by
      rw [hlaw.variance_eq, variance_id_gaussianReal]; norm_num
    have hmean : ∫ z : Euc(d), z i ∂μStd(d) = 0 := by
      rw [hlaw.integral_eq, integral_id_gaussianReal]
    have hsub := variance_eq_sub (hlaw.memLp (memLp_id_gaussianReal 2))
    simp only [Pi.pow_apply, hvar, hmean, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hsub
    exact hsub.symm
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]; simp [heval_i]

/-- First moment bound $\mathbb{E}[\lVert Z \rVert_2] \le \sqrt{d}$ by Cauchy–Schwarz. -/
theorem integral_norm_stdGaussian_le_sqrt (d : ℕ) :
    ∫ z : Euc(d), ‖z‖ ∂μStd(d) ≤ Real.sqrt d := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (IsGaussian.memLp_two_id (μ := μStd(d))).norm (memLp_const (1 : ℝ))
  simp only [id_eq, mul_one, one_pow, integral_const, probReal_univ, one_smul] at hcs
  rw [integral_norm_sq_stdGaussian] at hcs; exact Real.le_sqrt_of_sq_le hcs

private lemma rankOneCLM_sub_left {d : ℕ} (u₁ u₂ v : Euc(d)) :
    Optimization.rankOneCLM (u₁ - u₂) v =
      Optimization.rankOneCLM u₁ v - Optimization.rankOneCLM u₂ v := by
  simp only [rankOneCLM_eq_rankOne, map_sub, sub_apply]

private lemma norm_integral_rankOne_sub_le {d : ℕ} {T : Euc(d) → Euc(d)}
    (hT_cont : Continuous T) {g f : Euc(d) → Euc(d)} (hg_meas : Measurable g)
    (hf_meas : Measurable f) {B₁ B₂ : ℝ} (hg_bdd : ∀ u, ‖g u‖ ≤ B₁) (hf_bdd : ∀ u, ‖f u‖ ≤ B₂) :
    ‖∫ z, Optimization.rankOneCLM (g (T z)) z ∂μStd(d) -
        ∫ z, Optimization.rankOneCLM (f (T z)) z ∂μStd(d)‖ ≤
      oracleSupDist g f * Real.sqrt d := by
  have hint : ∀ {φ : Euc(d) → Euc(d)} {B : ℝ}, Measurable φ → (∀ u, ‖φ u‖ ≤ B) →
      Integrable (fun z ↦ Optimization.rankOneCLM (φ (T z)) z) μStd(d) := fun {φ B} hφm hφb ↦ by
    have hsm : StronglyMeasurable (fun z ↦ Optimization.rankOneCLM (φ (T z)) z) := by
      simp_rw [rankOneCLM_eq_rankOne, InnerProductSpace.rankOne_def]
      exact (ContinuousLinearMap.smulRightL ℝ Euc(d) Euc(d)).continuous₂.comp_stronglyMeasurable
        ((innerSL ℝ).continuous.stronglyMeasurable.prodMk
          (hφm.comp hT_cont.measurable).stronglyMeasurable)
    exact (IsGaussian.integrable_id.norm.const_mul (max B 0)).mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Optimization.norm_rankOneCLM_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hφb _).trans (le_max_left B 0)) (norm_nonneg z)))
  rw [← integral_sub (hint hg_meas hg_bdd) (hint hf_meas hf_bdd)]
  simp_rw [← rankOneCLM_sub_left]; refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : ∫ z, ‖Optimization.rankOneCLM (g (T z) - f (T z)) z‖ ∂μStd(d) ≤
      ∫ z, oracleSupDist g f * ‖z‖ ∂μStd(d) := by
    refine integral_mono ((hint hg_meas hg_bdd).sub (hint hf_meas hf_bdd) |>.congr
        (ae_of_all _ fun z ↦ (rankOneCLM_sub_left _ _ _).symm)).norm
      (IsGaussian.integrable_id.norm.const_mul (oracleSupDist g f)) fun z ↦ ?_
    exact (Optimization.norm_rankOneCLM_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_sub_le_oracleSupDist (bddAbove_norm_sub_of_bounded hg_bdd hf_bdd) (T z))
      (norm_nonneg z))
  refine hmono.trans ?_; rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_stdGaussian_le_sqrt d) (oracleSupDist_nonneg g f)

/-- Sharp unsquared spectral-norm error bound for additively perturbed inexact CO oracles. -/
theorem norm_fderiv_perturbedAdditiveLayer_sub_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g f : Euc(d) → Euc(d)} (hg_meas : Measurable g) (hf_meas : Measurable f)
    (hg_bdd : ∃ B₁, ∀ u, ‖g u‖ ≤ B₁) (hf_bdd : ∃ B₂, ∀ u, ‖f u‖ ≤ B₂) (θ : Euc(d)) :
    ‖fderiv ℝ (perturbedAdditiveLayer ε g) θ - fderiv ℝ (perturbedAdditiveLayer ε f) θ‖ ≤
      (Real.sqrt d / ε) * oracleSupDist g f := by
  rcases hg_bdd with ⟨B₁, hB₁⟩; rcases hf_bdd with ⟨B₂, hB₂⟩
  rw [fderiv_perturbedAdditiveLayer hε hg_meas ⟨B₁, hB₁⟩ θ,
    fderiv_perturbedAdditiveLayer hε hf_meas ⟨B₂, hB₂⟩ θ, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  have hle := norm_integral_rankOne_sub_le (continuous_shift ε θ) hg_meas hf_meas hB₁ hB₂
  calc ε⁻¹ * ‖∫ z, Optimization.rankOneCLM (g (θ + ε • z)) z ∂μStd(d) -
        ∫ z, Optimization.rankOneCLM (f (θ + ε • z)) z ∂μStd(d)‖
      ≤ ε⁻¹ * (oracleSupDist g f * Real.sqrt d) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε.le)
    _ = (Real.sqrt d / ε) * oracleSupDist g f := by ring

/-- Sharp squared spectral-norm error bound for additively perturbed inexact CO oracles. -/
theorem norm_sq_fderiv_perturbedAdditiveLayer_sub_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g f : Euc(d) → Euc(d)} (hg_meas : Measurable g) (hf_meas : Measurable f)
    (hg_bdd : ∃ B₁, ∀ u, ‖g u‖ ≤ B₁) (hf_bdd : ∃ B₂, ∀ u, ‖f u‖ ≤ B₂) (θ : Euc(d)) :
    ‖fderiv ℝ (perturbedAdditiveLayer ε g) θ - fderiv ℝ (perturbedAdditiveLayer ε f) θ‖ ^ 2 ≤
      ((d : ℝ) / ε ^ 2) * oracleSupDist g f ^ 2 := by
  have hsq : ‖fderiv ℝ (perturbedAdditiveLayer ε g) θ -
      fderiv ℝ (perturbedAdditiveLayer ε f) θ‖ ^ 2 ≤
      ((Real.sqrt d / ε) * oracleSupDist g f) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_fderiv_perturbedAdditiveLayer_sub_le hε hg_meas hf_meas hg_bdd hf_bdd θ) 2
  refine hsq.trans_eq ?_; rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

private lemma norm_diagCLM_invScaledVec_le {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    ‖Optimization.diagCLM (invScaledVec ε θ).ofLp‖ ≤ (ε * minAbsCoord hd θ)⁻¹ := by
  have hm_pos : 0 < ε * minAbsCoord hd θ := mul_pos hε (minAbsCoord_pos hd hθ)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm_pos.le) fun x ↦ ?_
  have hsq : ‖Optimization.diagCLM (invScaledVec ε θ).ofLp x‖ ^ 2 ≤
      ((ε * minAbsCoord hd θ)⁻¹ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Optimization.diagCLM_apply, invScaledVec_apply, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have habs : ε * minAbsCoord hd θ ≤ |ε * θ i| := by
      rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_left (minAbsCoord_le hd θ i) hε.le
    rw [inv_pow, inv_pow, inv_le_inv₀ (sq_pos_of_ne_zero (mul_ne_zero hε.ne' (hθ i)))
      (pow_pos hm_pos 2), ← sq_abs (ε * θ i)]
    exact pow_le_pow_left₀ hm_pos.le habs 2
  exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr hm_pos.le) (norm_nonneg x))

/-- Sharp unsquared spectral-norm error bound for multiplicatively perturbed inexact CO oracles. -/
theorem norm_fderiv_perturbedMultiplicativeLayer_sub_le {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) {g f : Euc(d) → Euc(d)} (hg_meas : Measurable g)
    (hf_meas : Measurable f) (hg_bdd : ∃ B₁, ∀ u, ‖g u‖ ≤ B₁) (hf_bdd : ∃ B₂, ∀ u, ‖f u‖ ≤ B₂) :
    ‖fderiv ℝ (perturbedMultiplicativeLayer ε g) θ -
        fderiv ℝ (perturbedMultiplicativeLayer ε f) θ‖ ≤
      (Real.sqrt d / (ε * minAbsCoord hd θ)) * oracleSupDist g f := by
  rcases hg_bdd with ⟨B₁, hB₁⟩; rcases hf_bdd with ⟨B₂, hB₂⟩
  rw [fderiv_perturbedMultiplicativeLayer_eq_comp_diagCLM hε hg_meas ⟨B₁, hB₁⟩ hθ,
    fderiv_perturbedMultiplicativeLayer_eq_comp_diagCLM hε hf_meas ⟨B₂, hB₂⟩ hθ,
    ← ContinuousLinearMap.sub_comp]
  have h1 := norm_integral_rankOne_sub_le (continuous_multPerturb ε θ) hg_meas hf_meas hB₁ hB₂
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖∫ z, Optimization.rankOneCLM (g (multPerturb ε θ z)) z ∂μStd(d) -
        ∫ z, Optimization.rankOneCLM (f (multPerturb ε θ z)) z ∂μStd(d)‖ *
        ‖Optimization.diagCLM (invScaledVec ε θ).ofLp‖
      ≤ (oracleSupDist g f * Real.sqrt d) * (ε * minAbsCoord hd θ)⁻¹ :=
        mul_le_mul h1 (norm_diagCLM_invScaledVec_le hd hε hθ) (norm_nonneg _)
          (mul_nonneg (oracleSupDist_nonneg g f) (Real.sqrt_nonneg d))
    _ = (Real.sqrt d / (ε * minAbsCoord hd θ)) * oracleSupDist g f := by ring

/-- Sharp squared spectral-norm error bound for multiplicatively perturbed inexact CO oracles. -/
theorem norm_sq_fderiv_perturbedMultiplicativeLayer_sub_le {d : ℕ} (hd : 0 < d) {ε : ℝ}
    (hε : 0 < ε) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) {g f : Euc(d) → Euc(d)}
    (hg_meas : Measurable g) (hf_meas : Measurable f)
    (hg_bdd : ∃ B₁, ∀ u, ‖g u‖ ≤ B₁) (hf_bdd : ∃ B₂, ∀ u, ‖f u‖ ≤ B₂) :
    ‖fderiv ℝ (perturbedMultiplicativeLayer ε g) θ -
        fderiv ℝ (perturbedMultiplicativeLayer ε f) θ‖ ^ 2 ≤
      ((d : ℝ) / (ε ^ 2 * minAbsCoord hd θ ^ 2)) * oracleSupDist g f ^ 2 := by
  have hsq : ‖fderiv ℝ (perturbedMultiplicativeLayer ε g) θ -
      fderiv ℝ (perturbedMultiplicativeLayer ε f) θ‖ ^ 2 ≤
      ((Real.sqrt d / (ε * minAbsCoord hd θ)) * oracleSupDist g f) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_perturbedMultiplicativeLayer_sub_le hd hε hθ hg_meas hf_meas hg_bdd hf_bdd) 2
  refine hsq.trans_eq ?_; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-! ### Counterexamples to the exponent-mismatched printed inequalities -/

private lemma map_diffProj_stdGaussian :
    μStd(2).map (innerSL ℝ (toLp 2 ![1, -1] : Euc(2))) = gaussianReal 0 2 := by
  let L : StrongDual ℝ Euc(2) := innerSL ℝ (toLp 2 ![1, -1])
  have hm : (μStd(2).map L)[id] = 0 := by
    rw [integral_map L.measurable.aemeasurable stronglyMeasurable_id.aestronglyMeasurable]
    simpa only [id_eq] using integral_strongDual_stdGaussian L
  have hv : Var[id; μStd(2).map L] = 2 := by
    rw [variance_id_map L.measurable.aemeasurable, variance_dual_stdGaussian L, innerSL_apply_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hgauss := IsGaussian.eq_gaussianReal (μStd(2).map L) inferInstance
  rwa [hm, hv, show (2 : ℝ).toNNReal = 2 by norm_num] at hgauss

private lemma integral_abs_sub_two_stdGaussian :
    ∫ z : Euc(2), |z 0 - z 1| ∂μStd(2) = Real.sqrt (4 / Real.pi) := by
  let L : StrongDual ℝ Euc(2) := innerSL ℝ (toLp 2 ![1, -1])
  have hL : ∀ z : Euc(2), z 0 - z 1 = L z := fun z ↦ by
    simp [L, PiLp.inner_apply, Fin.sum_univ_two]; ring
  simp_rw [hL]
  rw [← integral_map L.measurable.aemeasurable
      continuous_abs.stronglyMeasurable.aestronglyMeasurable,
    map_diffProj_stdGaussian, TauCeti.Probability.integral_abs_gaussianReal]; norm_num

private lemma ae_ne_two_stdGaussian : ∀ᵐ z : Euc(2) ∂μStd(2), z 0 ≠ z 1 := by
  let L : StrongDual ℝ Euc(2) := innerSL ℝ (toLp 2 ![1, -1])
  have hL : ∀ z : Euc(2), L z = z 0 - z 1 := fun z ↦ by
    simp [L, PiLp.inner_apply, Fin.sum_univ_two]; ring
  rw [ae_iff, show {z : Euc(2) | ¬ z 0 ≠ z 1} = L ⁻¹' {0} by ext z; simp [hL, sub_eq_zero],
    ← Measure.map_apply L.measurable (measurableSet_singleton 0), map_diffProj_stdGaussian]
  exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal (by norm_num)) 0

private lemma printed_counterexample_setup :
    let e₀ : Euc(2) := toLp 2 ![1, 0]; let e₁ : Euc(2) := toLp 2 ![0, 1]
    let V : Finset Euc(2) := {e₀, e₁}
    ∃ (hV : V.Nonempty), let f := canonicalMaxOracle V hV
      let g : Euc(2) → Euc(2) := fun u ↦ if f u = e₀ then e₁ else e₀
      IsMaxOracle V f ∧ Measurable f ∧ Measurable g ∧ (∀ u, g u ∈ V) ∧
        (∀ u, ‖f u‖ ≤ 1) ∧ (∀ u, ‖g u‖ ≤ 1) ∧ oracleSupDist g f = Real.sqrt 2 ∧
        (∀ u, e₁ ≠ e₀ ∧ (⟪u, e₁⟫_ℝ < ⟪u, e₀⟫_ℝ → f u = e₀) ∧
          (⟪u, e₀⟫_ℝ < ⟪u, e₁⟫_ℝ → f u = e₁)) := by
  intro e₀ e₁ V; have hV : V.Nonempty := ⟨e₀, by simp [V]⟩; refine ⟨hV, ?_⟩
  set f := canonicalMaxOracle V hV; set g : Euc(2) → Euc(2) := fun u ↦ if f u = e₀ then e₁ else e₀
  have hf := isMaxOracle_canonicalMaxOracle V hV; have hfm := measurable_canonicalMaxOracle V hV
  have hgV : ∀ u, g u ∈ V := fun u ↦ by dsimp [g]; split_ifs <;> simp [V]
  have hne : e₁ ≠ e₀ := fun h ↦ by
    have := congrArg (fun x : Euc(2) ↦ x 0) h; norm_num [e₀, e₁] at this
  have hnorm_v : ∀ v ∈ V, ‖v‖ ≤ (1 : ℝ) := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv1 <;>
      [rw [EuclideanSpace.norm_eq, Fin.sum_univ_two];
       rw [Finset.mem_singleton.mp hv1, EuclideanSpace.norm_eq, Fin.sum_univ_two]] <;>
      norm_num [e₀, e₁]
  have hdiff_norm : ‖e₁ - e₀‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [e₀, e₁]
  have hdist : oracleSupDist g f = Real.sqrt 2 := by
    have hpt : ∀ u, ‖g u - f u‖ = Real.sqrt 2 := fun u ↦ by
      rcases Finset.mem_insert.mp (((isMaxOracle_iff V f).mp hf u).1) with h0 | h1
      · simp [g, h0, hdiff_norm]
      · simpa [g, Finset.mem_singleton.mp h1, hne, norm_sub_rev] using hdiff_norm
    rw [oracleSupDist_def, show (Set.range fun u ↦ ‖g u - f u‖) = {Real.sqrt 2} from
      Set.Subset.antisymm (by rintro _ ⟨u, rfl⟩; simp [hpt u]) (by simp [← hpt 0])]
    exact csSup_singleton _
  refine ⟨hf, hfm, Measurable.ite (hfm (measurableSet_singleton e₀)) measurable_const
    measurable_const, hgV, fun u ↦ hnorm_v _ (((isMaxOracle_iff V f).mp hf u).1),
    fun u ↦ hnorm_v _ (hgV u), hdist, fun u ↦ ⟨hne, fun hgt ↦ ?_, fun hlt ↦ ?_⟩⟩
  · exact (Finset.mem_insert.mp (((isMaxOracle_iff V f).mp hf u).1)).resolve_right fun h ↦ by
      have hopt := ((isMaxOracle_iff V f).mp hf u).2 e₀ (by simp [V])
      rw [Finset.mem_singleton.mp h] at hopt; linarith
  · exact Finset.mem_singleton.mp ((Finset.mem_insert.mp
      (((isMaxOracle_iff V f).mp hf u).1)).resolve_left fun h ↦ by
      have hopt := ((isMaxOracle_iff V f).mp hf u).2 e₁ (by simp [V])
      rw [h] at hopt; linarith)

private lemma norm_sq_gt_twenty_of_rankOne_integral {T : Euc(2) → Euc(2)}
    (hT_cont : Continuous T) {f g : Euc(2) → Euc(2)} (hfm : Measurable f) (hgm : Measurable g)
    (hfb : ∀ u, ‖f u‖ ≤ 1) (hgb : ∀ u, ‖g u‖ ≤ 1)
    (hpart : ∀ z : Euc(2),
      (z 1 < z 0 → g (T z) - f (T z) = -(toLp 2 ![1, -1] : Euc(2))) ∧
      (z 0 < z 1 → g (T z) - f (T z) = (toLp 2 ![1, -1] : Euc(2)))) :
    20 < ‖((1 / 10 : ℝ)⁻¹ • (∫ z, Optimization.rankOneCLM (g (T z)) z ∂μStd(2) -
      ∫ z, Optimization.rankOneCLM (f (T z)) z ∂μStd(2)))‖ ^ 2 := by
  let w : Euc(2) := toLp 2 ![1, -1]
  let ev : (Euc(2) →L[ℝ] Euc(2)) →L[ℝ] ℝ :=
    (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ Euc(2) w)
  have hw2 : ‖w‖ ^ 2 = 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [w]
  have hint : ∀ {φ : Euc(2) → Euc(2)}, Measurable φ → (∀ u, ‖φ u‖ ≤ 1) →
      Integrable (fun z ↦ Optimization.rankOneCLM (φ (T z)) z) μStd(2) := fun {φ} hφm hφb ↦ by
    have hsm : StronglyMeasurable (fun z ↦ Optimization.rankOneCLM (φ (T z)) z) := by
      simp_rw [rankOneCLM_eq_rankOne, InnerProductSpace.rankOne_def]
      exact (ContinuousLinearMap.smulRightL ℝ Euc(2) Euc(2)).continuous₂.comp_stronglyMeasurable
        ((innerSL ℝ).continuous.stronglyMeasurable.prodMk
          (hφm.comp hT_cont.measurable).stronglyMeasurable)
    exact IsGaussian.integrable_id.norm.mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Optimization.norm_rankOneCLM_le _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg z)))
  let D := (1 / 10 : ℝ)⁻¹ • (∫ z, Optimization.rankOneCLM (g (T z)) z ∂μStd(2) -
    ∫ z, Optimization.rankOneCLM (f (T z)) z ∂μStd(2))
  have hint_sub : Integrable (fun z ↦ Optimization.rankOneCLM (g (T z) - f (T z)) z) μStd(2) :=
    ((hint hgm hgb).sub (hint hfm hfb)).congr (ae_of_all _ fun z ↦ (rankOneCLM_sub_left _ _ _).symm)
  have hD_eq : D = (10 : ℝ) • ∫ z, Optimization.rankOneCLM (g (T z) - f (T z)) z ∂μStd(2) := by
    dsimp [D]; rw [← integral_sub (hint hgm hgb) (hint hfm hfb)]
    simp_rw [← rankOneCLM_sub_left]; norm_num
  have hev_D : -ev D = 20 * ∫ z, |z 0 - z 1| ∂μStd(2) := by
    rw [hD_eq, map_smul, smul_eq_mul, (ev.integral_comp_comm hint_sub).symm]
    have hae : (fun z : Euc(2) ↦ ev (Optimization.rankOneCLM (g (T z) - f (T z)) z)) =ᵐ[μStd(2)]
        fun z ↦ -2 * |z 0 - z 1| := ae_ne_two_stdGaussian.mono fun z hz ↦ by
      have hwz : ⟪z, w⟫_ℝ = z 0 - z 1 := by simp [w, PiLp.inner_apply, Fin.sum_univ_two]; ring
      have hww : ⟪w, (toLp 2 ![1, -1] : Euc(2))⟫_ℝ = 2 := by
        simpa [w] using (real_inner_self_eq_norm_sq w).trans hw2
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          innerSL_apply_apply, Optimization.rankOneCLM_apply, inner_smul_right,
          (hpart z).2 hlt, hwz, hww, abs_of_neg (sub_neg.mpr hlt)]; ring
      · simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          innerSL_apply_apply, Optimization.rankOneCLM_apply, inner_smul_right,
          (hpart z).1 hgt, inner_neg_right, hwz, hww, abs_of_pos (sub_pos.mpr hgt)]; ring
    rw [integral_congr_ae hae, integral_const_mul]; ring
  have hev_le : -ev D ≤ 2 * ‖D‖ := by
    refine (neg_le_abs (ev D)).trans ?_; change |⟪w, D w⟫_ℝ| ≤ 2 * ‖D‖
    calc |⟪w, D w⟫_ℝ| ≤ ‖w‖ * ‖D w‖ := abs_real_inner_le_norm w (D w)
      _ ≤ ‖w‖ * (‖D‖ * ‖w‖) := mul_le_mul_of_nonneg_left (D.le_opNorm w) (norm_nonneg w)
      _ = ‖w‖ ^ 2 * ‖D‖ := by ring
      _ = 2 * ‖D‖ := by rw [hw2]
  have hpi : 1 < Real.sqrt (4 / Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by rw [one_pow, lt_div_iff₀ Real.pi_pos, one_mul]; exact Real.pi_lt_four)
  have hgt10 : (10 : ℝ) < ‖D‖ := by rw [integral_abs_sub_two_stdGaussian] at hev_D; linarith
  change 20 < ‖D‖ ^ 2; nlinarith

/-- Explicit finite-vertex counterexample refuting the printed additive inexact-oracle bound. -/
theorem inexact_oracles_additive_printed_counterexample :
    ∃ (V : Finset Euc(2)) (f g : Euc(2) → Euc(2)) (θ : Euc(2)) (ε : ℝ),
      V.Nonempty ∧ IsMaxOracle V f ∧ Measurable f ∧ Measurable g ∧ (∀ u, g u ∈ V) ∧
      (∀ i, 0 < θ i) ∧ 0 < ε ∧
      ¬ (‖fderiv ℝ (perturbedAdditiveLayer ε g) θ -
          fderiv ℝ (perturbedAdditiveLayer ε f) θ‖ ^ 2 ≤
        (Real.sqrt 2 / ε) * oracleSupDist g f) := by
  let e₀ : Euc(2) := toLp 2 ![1, 0]; let e₁ : Euc(2) := toLp 2 ![0, 1]
  let V : Finset Euc(2) := {e₀, e₁}
  obtain ⟨hV, hf, hfm, hgm, hgV, hfb, hgb, hdist, hpart⟩ := printed_counterexample_setup
  set f := canonicalMaxOracle V hV; set g : Euc(2) → Euc(2) := fun u ↦ if f u = e₀ then e₁ else e₀
  let θ : Euc(2) := toLp 2 ![1, 1]
  refine ⟨V, f, g, θ, 1 / 10, hV, hf, hfm, hgm, hgV,
    fun i ↦ by fin_cases i <;> norm_num [θ], by norm_num, ?_⟩
  rw [fderiv_perturbedAdditiveLayer (by norm_num) hgm ⟨1, hgb⟩ θ,
    fderiv_perturbedAdditiveLayer (by norm_num) hfm ⟨1, hfb⟩ θ, ← smul_sub, hdist,
    show (Real.sqrt 2 / (1 / 10 : ℝ)) * Real.sqrt 2 = 20 by
      rw [div_div_eq_mul_div, div_one, mul_right_comm, Real.mul_self_sqrt (by norm_num)]; norm_num]
  have hp : ∀ z : Euc(2),
      (z 1 < z 0 → g (θ + (1 / 10 : ℝ) • z) - f (θ + (1 / 10 : ℝ) • z) =
        -(toLp 2 ![1, -1] : Euc(2))) ∧
      (z 0 < z 1 → g (θ + (1 / 10 : ℝ) • z) - f (θ + (1 / 10 : ℝ) • z) =
        (toLp 2 ![1, -1] : Euc(2))) := fun z ↦ by
    have hip0 : ⟪θ + (1 / 10 : ℝ) • z, e₀⟫_ℝ = 1 + (1 / 10 : ℝ) * z 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [θ, e₀]
    have hip1 : ⟪θ + (1 / 10 : ℝ) • z, e₁⟫_ℝ = 1 + (1 / 10 : ℝ) * z 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [θ, e₁]
    have hw₀ : e₁ - e₀ = -(toLp 2 ![1, -1] : Euc(2)) := by ext i; fin_cases i <;> norm_num [e₀, e₁]
    have hw₁ : e₀ - e₁ = (toLp 2 ![1, -1] : Euc(2)) := by ext i; fin_cases i <;> norm_num [e₀, e₁]
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · have hf0 : f (θ + (1 / 10 : ℝ) • z) = e₀ := (hpart _).2.1 (by linarith)
      dsimp only [g]
      rw [hf0]
      split_ifs with h
      · exact hw₀
      · exact absurd rfl h
    · have hf1 : f (θ + (1 / 10 : ℝ) • z) = e₁ := (hpart _).2.2 (by linarith)
      dsimp only [g]
      rw [hf1]
      split_ifs with h
      · exact absurd h (hpart 0).1
      · exact hw₁
  exact not_le_of_gt (norm_sq_gt_twenty_of_rankOne_integral
    (continuous_shift (1 / 10) θ) hfm hgm hfb hgb hp)

/-- Explicit finite-vertex counterexample refuting the printed multiplicative bound. -/
theorem inexact_oracles_multiplicative_printed_counterexample :
    ∃ (V : Finset Euc(2)) (f g : Euc(2) → Euc(2)) (θ : Euc(2)) (ε : ℝ),
      V.Nonempty ∧ IsMaxOracle V f ∧ Measurable f ∧ Measurable g ∧ (∀ u, g u ∈ V) ∧
      (∀ i, 0 < θ i) ∧ 0 < ε ∧
      ¬ (‖fderiv ℝ (perturbedMultiplicativeLayer ε g) θ -
          fderiv ℝ (perturbedMultiplicativeLayer ε f) θ‖ ^ 2 ≤
        (Real.sqrt 2 / (ε * minAbsCoord (by decide) θ)) * oracleSupDist g f) := by
  let e₀ : Euc(2) := toLp 2 ![1, 0]; let e₁ : Euc(2) := toLp 2 ![0, 1]
  let V : Finset Euc(2) := {e₀, e₁}
  obtain ⟨hV, hf, hfm, hgm, hgV, hfb, hgb, hdist, hpart⟩ := printed_counterexample_setup
  set f := canonicalMaxOracle V hV; set g : Euc(2) → Euc(2) := fun u ↦ if f u = e₀ then e₁ else e₀
  let θ : Euc(2) := toLp 2 ![1, 1]
  have hθp : ∀ i : Fin 2, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hmin : minAbsCoord (by decide) θ = 1 := le_antisymm
    ((minAbsCoord_le (by decide) θ 0).trans_eq (by norm_num [θ]))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [θ])
  refine ⟨V, f, g, θ, 1 / 10, hV, hf, hfm, hgm, hgV, hθp, by norm_num, ?_⟩
  have hinv : ∀ z : Euc(2), hadamard (invScaledVec (1 / 10) θ) z = (1 / 10 : ℝ)⁻¹ • z :=
    fun z ↦ by ext i; fin_cases i <;> simp [hadamard_apply, invScaledVec_apply, θ]
  have hsmul : ∀ u z : Euc(2),
      Optimization.rankOneCLM u ((1 / 10 : ℝ)⁻¹ • z) =
        (1 / 10 : ℝ)⁻¹ • Optimization.rankOneCLM u z := fun u z ↦ by
    ext v; simp [Optimization.rankOneCLM_apply, inner_smul_left, smul_smul]
  have hint_eq : ∀ {φ : Euc(2) → Euc(2)},
      (∫ z, Optimization.rankOneCLM (φ (multPerturb (1 / 10) θ z))
          (hadamard (invScaledVec (1 / 10) θ) z) ∂μStd(2)) =
        (1 / 10 : ℝ)⁻¹ • ∫ z, Optimization.rankOneCLM (φ (multPerturb (1 / 10) θ z)) z ∂μStd(2) :=
    fun {φ} ↦ by simp_rw [hinv, hsmul]; exact integral_smul _ _
  rw [fderiv_perturbedMultiplicativeLayer (by norm_num) hgm ⟨1, hgb⟩ (fun i ↦ (hθp i).ne'),
    fderiv_perturbedMultiplicativeLayer (by norm_num) hfm ⟨1, hfb⟩ (fun i ↦ (hθp i).ne'),
    hint_eq, hint_eq, ← smul_sub, hmin, hdist,
    show (Real.sqrt 2 / ((1 / 10 : ℝ) * 1)) * Real.sqrt 2 = 20 by
      rw [mul_one, div_div_eq_mul_div, div_one, mul_right_comm, Real.mul_self_sqrt (by norm_num)]
      norm_num]
  have hp : ∀ z : Euc(2),
      (z 1 < z 0 → g (multPerturb (1 / 10) θ z) - f (multPerturb (1 / 10) θ z) =
        -(toLp 2 ![1, -1] : Euc(2))) ∧
      (z 0 < z 1 → g (multPerturb (1 / 10) θ z) - f (multPerturb (1 / 10) θ z) =
        (toLp 2 ![1, -1] : Euc(2))) := fun z ↦ by
    have hip0 : ⟪multPerturb (1 / 10) θ z, e₀⟫_ℝ =
        Real.exp ((1 / 10 : ℝ) * z 0 - (1 / 10 : ℝ) ^ 2 / 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [multPerturb_apply, θ, e₀]
    have hip1 : ⟪multPerturb (1 / 10) θ z, e₁⟫_ℝ =
        Real.exp ((1 / 10 : ℝ) * z 1 - (1 / 10 : ℝ) ^ 2 / 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [multPerturb_apply, θ, e₁]
    have hw₀ : e₁ - e₀ = -(toLp 2 ![1, -1] : Euc(2)) := by ext i; fin_cases i <;> norm_num [e₀, e₁]
    have hw₁ : e₀ - e₁ = (toLp 2 ![1, -1] : Euc(2)) := by ext i; fin_cases i <;> norm_num [e₀, e₁]
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · have hf0 : f (multPerturb (1 / 10) θ z) = e₀ :=
        (hpart _).2.1 (by rw [hip0, hip1, Real.exp_lt_exp]; linarith)
      change (if f (multPerturb (1 / 10) θ z) = e₀ then e₁ else e₀) - _ = _
      rw [hf0]
      split_ifs with h
      · exact hw₀
      · exact absurd rfl h
    · have hf1 : f (multPerturb (1 / 10) θ z) = e₁ :=
        (hpart _).2.2 (by rw [hip0, hip1, Real.exp_lt_exp]; linarith)
      change (if f (multPerturb (1 / 10) θ z) = e₀ then e₁ else e₀) - _ = _
      rw [hf1]
      split_ifs with h
      · exact absurd h (hpart 0).1
      · exact hw₁
  exact not_le_of_gt (norm_sq_gt_twenty_of_rankOne_integral
    (continuous_multPerturb (1 / 10) θ) hfm hgm hfb hgb hp)

end Papers.arxiv_2207_13513
