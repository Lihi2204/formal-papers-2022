module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.HermiteDerivatives

import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Covariance Signs and Variance Inflation for `arXiv:2207.00926v1`

This module formalizes Theorems 2 and 3 of Mei, Yu, and Jiang (*Asymptotic Uncertainty of False
Discovery Proportion*, `arXiv:2207.00926v1`, `FDP-JASA.tex:280-315`, `Supp.tex:900-946`),
determining the signs of pairwise rejection-indicator covariances $\mathrm{Cov}(t_i, t_j)$ from
the pair's null/alternative memberships and deriving the positivity of the covariance inflation
term $V_2(t)$ under weak correlation conditions.

## Main declarations

- `Papers.arxiv_2207_00926.cov_testInd_eq_bivariateRejectCov`: bridges pairwise indicator
  covariance under `HasLaw Z (multivariateGaussian μ Sigma) P` to `bivariateRejectCov`.
- `Papers.arxiv_2207_00926.thm2_part_a`: for $i, j \in \mathcal{H}_0$ with $\sigma_{ij} \neq 0$,
  $\mathrm{Cov}(t_i, t_j) > 0$ (Theorem 2(a)).
- `Papers.arxiv_2207_00926.thm2_part_b`: for $i \in \mathcal{H}_0$, $j \in \mathcal{H}_1$ with
  $\sigma_{ij} \neq 0$, $|\mu_j| > 2|z_{t/2}|$, and $t < 2(1 - \Phi(\sqrt{\log(3)/2}))$,
  $\mathrm{Cov}(t_i, t_j) < 0$ (Theorem 2(b)).
- `Papers.arxiv_2207_00926.erratum_thm2_part_b_literal`: counterexample demonstrating that the
  printed condition $t < 2\{1 - \Phi^{-1}(\sqrt{\log(3)/2})\}$ in `FDP-JASA.tex:284` fails if
  interpreted literally via `quantile` (whereas the intended threshold in `Supp.tex:928` is
  $t < 2(1 - \Phi(\sqrt{\log(3)/2}))$).
- `Papers.arxiv_2207_00926.thm2_part_c`: for $i, j \in \mathcal{H}_1$ with $\sigma_{ij} \neq 0$,
  $|\sigma_{ij}| \le |\mu|_{\min} / (|\mu|_{\max} + z_{t/2})$, and
  $\mathrm{sign}(\sigma_{ij}) = \mathrm{sign}(\mu_i \mu_j)$, $\mathrm{Cov}(t_i, t_j) > 0$
  (Theorem 2(c)).
- `Papers.arxiv_2207_00926.thm3_V2_pos`: under the hypotheses of Theorem 3
  (`FDP-JASA.tex:312-314`, with $|\mu_i| \ge 2|z_{t/2}| > 2\sqrt{\log(3)/2}$ for all
  $i \in \mathcal{H}_1$, the Theorem 2(c) bound/sign condition on correlated pairs in
  $\mathcal{H}_1$, and standing non-degeneracy), $V_2(t) > 0$.

## Source correspondence

- `FDP-JASA.tex` Section 3.2 (`Thm-2`, lines 280–287) and Section 3.3 (`Thm-3`, lines 312–314).
- `Supp.tex` Section 4 (`sec-proof-thm-2`, lines 900–946).

## Formalization Notes

- In `FDP-JASA.tex:284, 293` and `Supp.tex:166, 928`, Theorem 2(b) writes
  $t < 2\{1 - \Phi^{-1}(\sqrt{\log(3)/2})\}$ instead of
  $t < 2\{1 - \Phi(\sqrt{\log(3)/2})\} \approx 0.459$. Because $\sqrt{\log(3)/2} \approx 0.741$,
  $\Phi^{-1}(\sqrt{\log(3)/2}) \approx 0.647$, giving $2(1 - 0.647) \approx 0.706$ instead of
  $2(1 - \Phi(0.741)) \approx 0.459$; at $t = 2(1 - \Phi(0.45)) \approx 0.653$, $\mu_j = 0.91$,
  and small $\sigma_{ij} > 0$, `erratum_thm2_part_b_literal` proves $\mathrm{Cov}(t_i, t_j) > 0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal

namespace Papers.arxiv_2207_00926

/-! ### Bridge from `covTest` / `cov[testInd]` to `bivariateRejectCov` -/

section BivariateBridge

/-- Two-dimensional coordinate rejection indicator used to transfer bivariate covariances. -/
private def twoDimRejectInd (t : ℝ) (k : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if |(gaussianReal 0 1).quantile (t / 2)| < |w k| then 1 else 0

private lemma measurable_twoDimRejectInd (t : ℝ) (k : Fin 2) :
    Measurable (twoDimRejectInd t k) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    measurable_const measurable_const

/-- For any `μ`, `Sigma.PosSemidef` with `∀ k, Sigma k k = 1`, and distinct indices `i ≠ j`, the
off-diagonal correlation satisfies `|Sigma i j| ≤ 1`. -/
theorem abs_sigma_le_one {p : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) (i j : Fin p) :
    |Sigma i j| ≤ 1 := by
  have hsymm : Sigma j i = Sigma i j := by simpa using hSigma.isHermitian.apply i j
  have hpos : ∀ c : ℝ, 0 ≤ 1 + 2 * Sigma i j * c + c ^ 2 := by
    intro c
    let v : Fin p → ℝ := fun k => (if k = i then (1 : ℝ) else 0) + (if k = j then c else 0)
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSigma).2 v
    have hcalc : star v ⬝ᵥ Sigma.mulVec v =
        (if i = j then (1 + c) ^ 2 else 1 + 2 * Sigma i j * c + c ^ 2) := by
      simp only [v, star_trivial, dotProduct, Matrix.mulVec, add_mul, mul_add, ite_mul, zero_mul,
        mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hdiag, hsymm]
      split_ifs with hij
      · subst hij; simp [hdiag]; ring
      · ring
    rw [hcalc] at hv
    split_ifs at hv with hij
    · subst hij
      have h1 : Sigma i i = 1 := hdiag i
      rw [h1]
      nlinarith [sq_nonneg (1 + c)]
    · exact hv
  have h1 := hpos 1
  have hm1 := hpos (-1)
  rw [abs_le]
  constructor <;> linarith

/-- Bridge between `covTest` and `bivariateRejectCov`. -/
theorem covTest_eq_bivariateRejectCov {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) (i j : Fin p) :
    covTest t μ Sigma i j = bivariateRejectCov (μ i) (μ j) t (Sigma i j) := by
  rw [covTest_def, bivariateRejectCov_def]
  let proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 2) :=
    fun z => WithLp.toLp 2 (fun k => z (![i, j] k))
  let m₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ i, μ j]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := corr2x2 (Sigma i j)
  have hm₂ : WithLp.toLp 2 (fun k => μ (![i, j] k)) = m₂ := by
    ext k
    fin_cases k <;> rfl
  have hS₂_eq : Sigma.submatrix ![i, j] ![i, j] = S₂ := by
    have hsymm : Sigma j i = Sigma i j := by simpa using hSigma.isHermitian.apply i j
    ext a b
    fin_cases a <;> fin_cases b <;> simp [S₂, corr2x2_apply, hdiag, hsymm]
  have hmap : (multivariateGaussian μ Sigma).map proj = multivariateGaussian m₂ S₂ := by
    simpa [proj, hm₂, hS₂_eq] using
      TauCeti.Probability.map_comp_multivariateGaussian μ hSigma ![i, j]
  have hlaw : HasLaw proj (multivariateGaussian m₂ S₂) (multivariateGaussian μ Sigma) :=
    ⟨by fun_prop, hmap⟩
  have hcov := hlaw.covariance_fun_comp
    (measurable_twoDimRejectInd t 0).aemeasurable
    (measurable_twoDimRejectInd t 1).aemeasurable
  change cov[fun z => testInd t z i, fun z => testInd t z j; multivariateGaussian μ Sigma] =
      cov[twoDimRejectInd t 0, twoDimRejectInd t 1; multivariateGaussian m₂ S₂]
  have h0_eq : (fun z => testInd t z i) = fun ω => twoDimRejectInd t 0 (proj ω) := rfl
  have h1_eq : (fun z => testInd t z j) = fun ω => twoDimRejectInd t 1 (proj ω) := rfl
  rw [h0_eq, h1_eq, hcov]

/-- Bridge between `cov[testInd t (Z ·) i, testInd t (Z ·) j; P]` and `bivariateRejectCov`. -/
theorem cov_testInd_eq_bivariateRejectCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) (t : ℝ) (i j : Fin p) :
    cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] =
      bivariateRejectCov (μ i) (μ j) t (Sigma i j) := by
  rw [cov_testInd_eq_hasLaw Sigma hZ t i j, ← covTest_def,
    covTest_eq_bivariateRejectCov t μ hSigma hdiag i j]

/-- Symmetry of `bivariateRejectCov` in the mean coordinates `(μ₁, μ₂)` for `|ρ| ≤ 1`. -/
theorem bivariateRejectCov_comm (μ₁ μ₂ t : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateRejectCov μ₁ μ₂ t ρ = bivariateRejectCov μ₂ μ₁ t ρ := by
  let swap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => WithLp.toLp 2 (fun k => w (![1, 0] k))
  have hS : (corr2x2 ρ).PosSemidef := corr2x2_posSemidef hρ
  have hm : WithLp.toLp 2 (fun k => (WithLp.toLp 2 ![μ₁, μ₂]) (![1, 0] k)) =
      WithLp.toLp 2 ![μ₂, μ₁] := by
    ext k; fin_cases k <;> rfl
  have hsub : (corr2x2 ρ).submatrix ![1, 0] ![1, 0] = corr2x2 ρ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [corr2x2_apply]
  have hmap : (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)).map swap =
      multivariateGaussian (WithLp.toLp 2 ![μ₂, μ₁]) (corr2x2 ρ) := by
    simpa [swap, hm, hsub] using
      TauCeti.Probability.map_comp_multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) hS ![1, 0]
  have hlaw : HasLaw swap (multivariateGaussian (WithLp.toLp 2 ![μ₂, μ₁]) (corr2x2 ρ))
      (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)) :=
    ⟨by fun_prop, hmap⟩
  have hcov := hlaw.covariance_fun_comp
    (measurable_twoDimRejectInd t 0).aemeasurable
    (measurable_twoDimRejectInd t 1).aemeasurable
  rw [bivariateRejectCov_def, bivariateRejectCov_def, covariance_comm]
  change cov[twoDimRejectInd t 1, twoDimRejectInd t 0;
      multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)] =
    cov[twoDimRejectInd t 0, twoDimRejectInd t 1;
      multivariateGaussian (WithLp.toLp 2 ![μ₂, μ₁]) (corr2x2 ρ)]
  rw [← hcov]
  rfl

/-- Negating both means `(μ₁, μ₂) ↦ (-μ₁, -μ₂)` leaves `bivariateRejectCov` invariant. -/
theorem bivariateRejectCov_neg_neg (μ₁ μ₂ t : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateRejectCov (-μ₁) (-μ₂) t ρ = bivariateRejectCov μ₁ μ₂ t ρ := by
  have hS : (corr2x2 ρ).PosSemidef := corr2x2_posSemidef hρ
  have hmap : (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)).map
      (fun w : EuclideanSpace ℝ (Fin 2) => -w) =
      multivariateGaussian (WithLp.toLp 2 ![-μ₁, -μ₂]) (corr2x2 ρ) := by
    have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (WithLp.toLp 2 ![μ₁, μ₂]) hS 0 (-1)
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) => (0 : EuclideanSpace ℝ (Fin 2)) +
        (-1 : ℝ) • z) = fun w => -w := by
      ext w k; simp
    have hm : (0 : EuclideanSpace ℝ (Fin 2)) + (-1 : ℝ) • WithLp.toLp 2 ![μ₁, μ₂] =
        WithLp.toLp 2 ![-μ₁, -μ₂] := by
      ext k; fin_cases k <;> simp
    have hcov : (-1 : ℝ) ^ 2 • corr2x2 ρ = corr2x2 ρ := by simp
    rw [hfun, hm, hcov] at haff
    exact haff
  have hlaw : HasLaw (fun w : EuclideanSpace ℝ (Fin 2) => -w)
      (multivariateGaussian (WithLp.toLp 2 ![-μ₁, -μ₂]) (corr2x2 ρ))
      (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)) :=
    ⟨measurable_neg.aemeasurable, hmap⟩
  have hcov := hlaw.covariance_fun_comp
    (measurable_twoDimRejectInd t 0).aemeasurable
    (measurable_twoDimRejectInd t 1).aemeasurable
  rw [bivariateRejectCov_def, bivariateRejectCov_def]
  change cov[twoDimRejectInd t 0, twoDimRejectInd t 1;
      multivariateGaussian (WithLp.toLp 2 ![-μ₁, -μ₂]) (corr2x2 ρ)] =
    cov[twoDimRejectInd t 0, twoDimRejectInd t 1;
      multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)]
  rw [← hcov]
  congr 1 <;> ext w <;> simp [twoDimRejectInd]

/-- Negating the first mean and `ρ` simultaneously leaves `bivariateRejectCov` invariant:
`bivariateRejectCov (-μ₁) μ₂ t (-ρ) = bivariateRejectCov μ₁ μ₂ t ρ`. -/
theorem bivariateRejectCov_neg_fst_neg (μ₁ μ₂ t : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateRejectCov (-μ₁) μ₂ t (-ρ) = bivariateRejectCov μ₁ μ₂ t ρ := by
  let flip : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => WithLp.toLp 2 ![-w 0, w 1]
  have hS : (corr2x2 ρ).PosSemidef := corr2x2_posSemidef hρ
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]
  have hM_eq : (M.toEuclideanLin : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      flip := by
    ext w k
    fin_cases k <;> simp [M, flip, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hMm : M.toEuclideanLin (WithLp.toLp 2 ![μ₁, μ₂]) + 0 = WithLp.toLp 2 ![-μ₁, μ₂] := by
    rw [add_zero, hM_eq]; ext k; fin_cases k <;> rfl
  have hMS : M * corr2x2 ρ * M.transpose = corr2x2 (-ρ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, corr2x2_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hmap : (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)).map flip =
      multivariateGaussian (WithLp.toLp 2 ![-μ₁, μ₂]) (corr2x2 (-ρ)) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (WithLp.toLp 2 ![μ₁, μ₂]) hS M 0
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) => M.toEuclideanLin x + 0) = flip := by
      ext x k; rw [add_zero]; exact congrArg (fun f : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) => f x k) hM_eq
    rw [hfun, hMm, hMS] at haff
    exact haff
  have hlaw : HasLaw flip
      (multivariateGaussian (WithLp.toLp 2 ![-μ₁, μ₂]) (corr2x2 (-ρ)))
      (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)) :=
    ⟨by
      rw [← hM_eq]
      exact M.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable, hmap⟩
  have hcov := hlaw.covariance_fun_comp
    (measurable_twoDimRejectInd t 0).aemeasurable
    (measurable_twoDimRejectInd t 1).aemeasurable
  rw [bivariateRejectCov_def, bivariateRejectCov_def]
  change cov[twoDimRejectInd t 0, twoDimRejectInd t 1;
      multivariateGaussian (WithLp.toLp 2 ![-μ₁, μ₂]) (corr2x2 (-ρ))] =
    cov[twoDimRejectInd t 0, twoDimRejectInd t 1;
      multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)]
  rw [← hcov]
  congr 1; ext w; simp [twoDimRejectInd, flip]

/-- Negating the second mean and `ρ` simultaneously leaves `bivariateRejectCov` invariant:
`bivariateRejectCov μ₁ (-μ₂) t (-ρ) = bivariateRejectCov μ₁ μ₂ t ρ`. -/
theorem bivariateRejectCov_neg_snd_neg (μ₁ μ₂ t : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateRejectCov μ₁ (-μ₂) t (-ρ) = bivariateRejectCov μ₁ μ₂ t ρ := by
  have h1 : |(-ρ)| ≤ 1 := by simpa [abs_neg] using hρ
  rw [bivariateRejectCov_comm μ₁ (-μ₂) t h1,
    bivariateRejectCov_neg_fst_neg μ₂ μ₁ t hρ,
    bivariateRejectCov_comm μ₂ μ₁ t hρ]

end BivariateBridge

/-! ### Theorem 2(a): Null–Null Pairs Have Strictly Positive Rejection Covariance -/

section Theorem2A

/-- Derivative of `ρ ↦ bivariateRejectCov 0 0 t ρ` has strictly positive sign for `ρ ∈ (0, 1)`
and strictly negative sign for `ρ ∈ (-1, 0)`. -/
theorem bivariateRejectDeriv_null_null_pos {t ρ : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < bivariateRejectDeriv 0 0 t ρ := by
  have hz_ne : zQuantile t ≠ 0 := (zQuantile_lt_zero ht).ne
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hpref : 0 < (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ := by positivity
  have hexp_lt : -(zQuantile t ^ 2 / (1 - ρ)) < -(zQuantile t ^ 2 / (1 + ρ)) := by
    have hz2 : 0 < zQuantile t ^ 2 := sq_pos_of_ne_zero hz_ne
    have hlt : 1 - ρ < 1 + ρ := by linarith
    have hdiv : zQuantile t ^ 2 / (1 + ρ) < zQuantile t ^ 2 / (1 - ρ) :=
      div_lt_div_of_pos_left hz2 (by linarith) hlt
    linarith
  have hsimp : bivariateRejectDeriv 0 0 t ρ =
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        (2 * (Real.exp (-(zQuantile t ^ 2 / (1 + ρ))) -
          Real.exp (-(zQuantile t ^ 2 / (1 - ρ))))) := by
    rw [bivariateRejectDeriv_def, ← zQuantile_def]
    dsimp only
    have h1 : ((0 + zQuantile t) ^ 2 + (0 + zQuantile t) ^ 2 -
        2 * ρ * (0 + zQuantile t) * (0 + zQuantile t)) / (2 * (1 - ρ ^ 2)) =
        zQuantile t ^ 2 / (1 + ρ) := by
      field_simp [(show 1 + ρ ≠ 0 by linarith), (show 1 - ρ ≠ 0 by linarith)]; ring
    have h2 : ((0 - zQuantile t) ^ 2 + (0 - zQuantile t) ^ 2 -
        2 * ρ * (0 - zQuantile t) * (0 - zQuantile t)) / (2 * (1 - ρ ^ 2)) =
        zQuantile t ^ 2 / (1 + ρ) := by
      field_simp [(show 1 + ρ ≠ 0 by linarith), (show 1 - ρ ≠ 0 by linarith)]; ring
    have h3 : ((0 + zQuantile t) ^ 2 + (0 - zQuantile t) ^ 2 -
        2 * ρ * (0 + zQuantile t) * (0 - zQuantile t)) / (2 * (1 - ρ ^ 2)) =
        zQuantile t ^ 2 / (1 - ρ) := by
      field_simp [(show 1 + ρ ≠ 0 by linarith), (show 1 - ρ ≠ 0 by linarith)]; ring
    have h4 : ((0 - zQuantile t) ^ 2 + (0 + zQuantile t) ^ 2 -
        2 * ρ * (0 - zQuantile t) * (0 + zQuantile t)) / (2 * (1 - ρ ^ 2)) =
        zQuantile t ^ 2 / (1 - ρ) := by
      field_simp [(show 1 + ρ ≠ 0 by linarith), (show 1 - ρ ≠ 0 by linarith)]; ring
    rw [h1, h2, h3, h4]
    ring
  rw [hsimp]
  exact mul_pos hpref (mul_pos (by norm_num) (sub_pos.mpr (Real.exp_strictMono hexp_lt)))

/-- Evenness in `ρ` of `bivariateRejectCov 0 0 t ρ` for `|ρ| ≤ 1`. -/
theorem bivariateRejectCov_zero_zero_neg (t : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateRejectCov 0 0 t (-ρ) = bivariateRejectCov 0 0 t ρ := by
  simpa using bivariateRejectCov_neg_fst_neg 0 0 t hρ

/-- `bivariateRejectCov 0 0 t ρ > 0` for all `ρ ∈ [-1, 1] \ {0}` and `t ∈ (0, 1)`. -/
theorem bivariateRejectCov_null_null_pos {t ρ : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hρ0 : ρ ≠ 0) (hρ1 : |ρ| ≤ 1) :
    0 < bivariateRejectCov 0 0 t ρ := by
  suffices hpos : ∀ r : ℝ, 0 < r → r ≤ 1 → 0 < bivariateRejectCov 0 0 t r by
    rcases lt_or_gt_of_ne hρ0 with hlt | hgt
    · rw [← neg_neg ρ, bivariateRejectCov_zero_zero_neg t (by simpa using hρ1)]
      exact hpos (-ρ) (neg_pos.mpr hlt) (by linarith [(abs_le.mp hρ1).1])
    · exact hpos ρ hgt (abs_le.mp hρ1).2
  intro r hr0 hr1
  have hcont : ContinuousOn (bivariateRejectCov 0 0 t) (Set.Icc 0 r) :=
    (continuousOn_bivariateRejectCov 0 0 t).mono (Set.Icc_subset_Icc (by norm_num) hr1)
  have hderiv : ∀ x ∈ Set.Ioo 0 r, 0 < deriv (bivariateRejectCov 0 0 t) x := fun x hx => by
    have hda := hasDerivAt_bivariateRejectCov (μ1 := 0) (μ2 := 0) ht
      (abs_lt.mpr ⟨by linarith [hx.1], hx.2.trans_le hr1⟩)
    rw [hda.deriv]
    exact bivariateRejectDeriv_null_null_pos ht hx.1 (hx.2.trans_le hr1)
  have hmono : StrictMonoOn (bivariateRejectCov 0 0 t) (Set.Icc 0 r) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r) hcont fun x hx =>
      hderiv x (by rwa [interior_Icc] at hx)
  have h0 : bivariateRejectCov 0 0 t 0 = 0 := bivariateRejectCov_zero 0 0 t
  have hlt := hmono (Set.left_mem_Icc.mpr hr0.le) (Set.right_mem_Icc.mpr hr0.le) hr0
  rwa [h0] at hlt

/-- **Theorem 2(a)** (`FDP-JASA.tex:283`): for any `i, j ∈ H0 μ` with `Sigma i j ≠ 0`,
`cov[testInd t (Z ·) i, testInd t (Z ·) j; P] > 0`. -/
theorem thm2_part_a {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {i j : Fin p} (hi : i ∈ H0 μ) (hj : j ∈ H0 μ)
    (hσ : Sigma i j ≠ 0) :
    0 < cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] := by
  rw [cov_testInd_eq_bivariateRejectCov hZ hSigma hdiag t i j,
    (mem_H0_iff μ i).mp hi, (mem_H0_iff μ j).mp hj]
  exact bivariateRejectCov_null_null_pos ht hσ (abs_sigma_le_one hSigma hdiag i j)

end Theorem2A

/-! ### Theorem 2(b): Null–Alternative Pairs Have Strictly Negative Rejection Covariance -/

section Theorem2B

/-- The intended upper threshold on `t` for Theorem 2(b): `2 * (1 - phiCdf (sqrt (log 3 / 2)))`. -/
def thm2bThreshold : ℝ :=
  2 * (1 - phiCdf (Real.sqrt (Real.log 3 / 2)))

/-- Definitional equality for `thm2bThreshold`. -/
theorem thm2bThreshold_def :
    thm2bThreshold = 2 * (1 - phiCdf (Real.sqrt (Real.log 3 / 2))) :=
  rfl

/-- Equivalence between `t < thm2bThreshold` and `Real.sqrt (Real.log 3 / 2) < |zQuantile t|`
for `t ∈ (0, 1)`. -/
theorem lt_thm2bThreshold_iff_sqrt_lt_abs_zQuantile {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    t < thm2bThreshold ↔ Real.sqrt (Real.log 3 / 2) < |zQuantile t| := by
  have h1 : t = 2 * (1 - phiCdf |zQuantile t|) := by
    rw [abs_zQuantile_eq_neg ht, phiCdf_neg, phiCdf_zQuantile ht]
    ring
  rw [thm2bThreshold_def]
  constructor
  · intro hlt
    have hlt' : 2 * (1 - phiCdf |zQuantile t|) < 2 * (1 - phiCdf (Real.sqrt (Real.log 3 / 2))) :=
      h1 ▸ hlt
    have hcdf : phiCdf (Real.sqrt (Real.log 3 / 2)) < phiCdf |zQuantile t| := by linarith
    exact strictMono_phiCdf.lt_iff_lt.mp hcdf
  · intro hlt
    have hcdf : phiCdf (Real.sqrt (Real.log 3 / 2)) < phiCdf |zQuantile t| :=
      strictMono_phiCdf hlt
    linarith

/-- For `t < thm2bThreshold`, `3 < exp (2 * zQuantile t ^ 2)`. -/
theorem three_lt_exp_two_mul_zQuantile_sq {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (htb : t < thm2bThreshold) :
    3 < Real.exp (2 * zQuantile t ^ 2) := by
  have hlt := (lt_thm2bThreshold_iff_sqrt_lt_abs_zQuantile ht).mp htb
  have hsq : Real.log 3 / 2 < zQuantile t ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (Real.log 3 / 2) := Real.sqrt_nonneg _
    have hsq1 : Real.sqrt (Real.log 3 / 2) ^ 2 < |zQuantile t| ^ 2 :=
      sq_lt_sq' (by linarith) hlt
    rw [Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)), sq_abs] at hsq1
    exact hsq1
  have hlog : Real.log 3 < 2 * zQuantile t ^ 2 := by linarith
  calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
    _ < Real.exp (2 * zQuantile t ^ 2) := Real.exp_strictMono hlog

/-- For `t ∈ (0, thm2bThreshold)`, `μ ≥ 2 * |zQuantile t|`, and `ρ ∈ (0, 1)`, the derivative
`bivariateRejectDeriv 0 μ t ρ` is strictly negative. -/
theorem bivariateRejectDeriv_null_alt_neg {t μ ρ : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (htb : t < thm2bThreshold) (hμ : 2 * |zQuantile t| ≤ μ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    bivariateRejectDeriv 0 μ t ρ < 0 := by
  have hz : zQuantile t < 0 := zQuantile_lt_zero ht
  have hz_abs : |zQuantile t| = -zQuantile t := abs_of_neg hz
  set z : ℝ := zQuantile t
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hden : 0 < 2 * (1 - ρ ^ 2) := by positivity
  have hpref : 0 < (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ := by positivity
  have hμ_ge : -2 * z ≤ μ := by linarith [hz_abs]
  have hμ_pos : 0 < μ := by linarith
  have hC_pos : 0 < Real.exp (-((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2)))) :=
    Real.exp_pos _
  have hfactor : bivariateRejectDeriv 0 μ t ρ =
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2)))) *
        (Real.exp (-(((1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) +
         Real.exp (-((-(1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) -
         Real.exp (-((-(1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) -
         Real.exp (-(((1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2)))) := by
    rw [bivariateRejectDeriv_def, ← zQuantile_def]
    dsimp only
    rw [one_div, mul_assoc (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹]
    congr 1
    have hdist (c x₁ x₂ x₃ x₄ : ℝ) :
        c * (x₁ + x₂ - x₃ - x₄) = c * x₁ + c * x₂ - c * x₃ - c * x₄ := by ring
    conv_rhs =>
      rw [hdist]
      simp only [← Real.exp_add]
    have ha1 : -((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2))) +
        -(((1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2)) =
        -(((0 + z) ^ 2 + (μ + z) ^ 2 - 2 * ρ * (0 + z) * (μ + z)) / (2 * (1 - ρ ^ 2))) := by
      field_simp [h1ρ.ne']; ring
    have ha2 : -((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2))) +
        -((-(1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2)) =
        -(((0 - z) ^ 2 + (μ - z) ^ 2 - 2 * ρ * (0 - z) * (μ - z)) / (2 * (1 - ρ ^ 2))) := by
      field_simp [h1ρ.ne']; ring
    have ha3 : -((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2))) +
        -((-(1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2)) =
        -(((0 + z) ^ 2 + (μ - z) ^ 2 - 2 * ρ * (0 + z) * (μ - z)) / (2 * (1 - ρ ^ 2))) := by
      field_simp [h1ρ.ne']; ring
    have ha4 : -((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2))) +
        -(((1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2)) =
        -(((0 - z) ^ 2 + (μ + z) ^ 2 - 2 * ρ * (0 - z) * (μ + z)) / (2 * (1 - ρ ^ 2))) := by
      field_simp [h1ρ.ne']; ring
    have he1' := congrArg Real.exp ha1
    have he2' := congrArg Real.exp ha2
    have he3' := congrArg Real.exp ha3
    have he4' := congrArg Real.exp ha4
    have hlhs :
        Real.exp (-(((0 + zQuantile t) ^ 2 + (μ + zQuantile t) ^ 2 -
            2 * ρ * (0 + zQuantile t) * (μ + zQuantile t)) / (2 * (1 - ρ ^ 2)))) +
          Real.exp (-(((0 - zQuantile t) ^ 2 + (μ - zQuantile t) ^ 2 -
            2 * ρ * (0 - zQuantile t) * (μ - zQuantile t)) / (2 * (1 - ρ ^ 2)))) -
          Real.exp (-(((0 + zQuantile t) ^ 2 + (μ - zQuantile t) ^ 2 -
            2 * ρ * (0 + zQuantile t) * (μ - zQuantile t)) / (2 * (1 - ρ ^ 2)))) -
          Real.exp (-(((0 - zQuantile t) ^ 2 + (μ + zQuantile t) ^ 2 -
            2 * ρ * (0 - zQuantile t) * (μ + zQuantile t)) / (2 * (1 - ρ ^ 2)))) =
        Real.exp (-((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2))) +
            -(((1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) +
          Real.exp (-((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2))) +
            -((-(1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) -
          Real.exp (-((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2))) +
            -((-(1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) -
          Real.exp (-((μ ^ 2 + 2 * z ^ 2) / (2 * (1 - ρ ^ 2))) +
            -(((1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) := by
      dsimp only [z] at he1' he2' he3' he4' ⊢
      rw [he1', he2', he3', he4']
    exact hlhs
  have hz2_le : 2 * z ^ 2 ≤ -z * μ := by
    have : 0 < -z := neg_pos.mpr hz
    nlinarith
  have he1 : Real.exp (-(((1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) ≤
      Real.exp (-((2 * z * μ - ρ * z * μ) / (2 * (1 - ρ ^ 2)))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, show ((1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2) =
      (2 * (1 - ρ) * z * μ - 2 * ρ * z ^ 2) / (2 * (1 - ρ ^ 2)) by field_simp [h1ρ.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) hden.le
  have he2 : Real.exp (-((-(1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) ≤
      Real.exp (-((-2 * z * μ + 3 * ρ * z * μ) / (2 * (1 - ρ ^ 2)))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, show (-(1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2) =
      (-2 * (1 - ρ) * z * μ - 2 * ρ * z ^ 2) / (2 * (1 - ρ ^ 2)) by field_simp [h1ρ.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) hden.le
  have he3 : Real.exp (-((-2 * z * μ - 3 * ρ * z * μ) / (2 * (1 - ρ ^ 2)))) ≤
      Real.exp (-((-(1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, show (-(1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2) =
      (-2 * (1 + ρ) * z * μ + 2 * ρ * z ^ 2) / (2 * (1 - ρ ^ 2)) by field_simp [h1ρ.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) hden.le
  have he4 : Real.exp (-((2 * z * μ + ρ * z * μ) / (2 * (1 - ρ ^ 2)))) ≤
      Real.exp (-(((1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, show ((1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2) =
      (2 * (1 + ρ) * z * μ + 2 * ρ * z ^ 2) / (2 * (1 - ρ ^ 2)) by field_simp [h1ρ.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) hden.le
  let a : ℝ := Real.exp (-ρ * z * μ / (2 * (1 - ρ ^ 2)))
  let b : ℝ := Real.exp (-z * μ / (1 - ρ ^ 2))
  have ha_pos : 0 < a := Real.exp_pos _
  have hb_pos : 0 < b := Real.exp_pos _
  have ha_gt : 1 < a := by
    rw [Real.one_lt_exp_iff]
    refine div_pos ?_ hden
    have hnum_pos : 0 < ρ * (-z) * μ := mul_pos (mul_pos hρ0 (neg_pos.mpr hz)) hμ_pos
    linarith
  have h3a2_lt_b2 : 3 * a ^ 2 < b ^ 2 := by
    have ha2 : a ^ 2 = Real.exp (-ρ * z * μ / (1 - ρ ^ 2)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      field_simp [h1ρ.ne']
      ring
    have hb2 : b ^ 2 = Real.exp (-(2 * z * μ) / (1 - ρ ^ 2)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      field_simp [h1ρ.ne']
      ring
    have h3_lt : (3 : ℝ) < Real.exp (-((2 - ρ) * z * μ) / (1 - ρ ^ 2)) := by
      have h3e := three_lt_exp_two_mul_zQuantile_sq ht htb
      have harg : 2 * z ^ 2 < -((2 - ρ) * z * μ) / (1 - ρ ^ 2) := by
        have hnum : 2 * z ^ 2 * (1 - ρ ^ 2) < -(2 - ρ) * z * μ := by
          have hz2_pos : 0 < z ^ 2 := sq_pos_of_ne_zero hz.ne
          have h1 : 2 * z ^ 2 * (1 - ρ ^ 2) < 2 * z ^ 2 * 1 :=
            mul_lt_mul_of_pos_left (by nlinarith [sq_pos_of_pos hρ0]) (by positivity)
          have h2 : 2 * z ^ 2 < (2 - ρ) * (-z * μ) := by
            have h2ρ : 1 < 2 - ρ := by linarith
            calc 2 * z ^ 2 ≤ -z * μ := hz2_le
              _ = 1 * (-z * μ) := (one_mul _).symm
              _ < (2 - ρ) * (-z * μ) := mul_lt_mul_of_pos_right h2ρ (by nlinarith)
          linarith
        rw [lt_div_iff₀ h1ρ]
        linarith
      exact h3e.trans (Real.exp_strictMono (by simpa [neg_mul] using harg))
    calc 3 * a ^ 2 = 3 * Real.exp (-ρ * z * μ / (1 - ρ ^ 2)) := by rw [ha2]
      _ < Real.exp (-((2 - ρ) * z * μ) / (1 - ρ ^ 2)) *
            Real.exp (-ρ * z * μ / (1 - ρ ^ 2)) :=
          mul_lt_mul_of_pos_right h3_lt (Real.exp_pos _)
      _ = b ^ 2 := by
          rw [← Real.exp_add, hb2]
          congr 1
          field_simp [h1ρ.ne']
          ring
  have hpoly : a⁻¹ * b + a ^ 3 * b⁻¹ - a⁻¹ ^ 3 * b⁻¹ - a * b < 0 := by
    have hfactor_ab : a⁻¹ * b + a ^ 3 * b⁻¹ - a⁻¹ ^ 3 * b⁻¹ - a * b =
        a⁻¹ ^ 3 * b⁻¹ * (a ^ 2 - 1) * (a ^ 4 + a ^ 2 + 1 - a ^ 2 * b ^ 2) := by
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    rw [hfactor_ab]
    have h1 : 0 < a⁻¹ ^ 3 * b⁻¹ * (a ^ 2 - 1) := by
      have ha2 : 0 < a ^ 2 - 1 := by
        have : 1 < a ^ 2 := one_lt_pow₀ ha_gt (by norm_num)
        exact sub_pos.mpr this
      positivity
    have h2 : a ^ 4 + a ^ 2 + 1 - a ^ 2 * b ^ 2 < 0 := by
      have ha2_gt : 1 < a ^ 2 := one_lt_pow₀ ha_gt (by norm_num)
      have ha2_lt_a4 : a ^ 2 < a ^ 4 := by
        calc a ^ 2 = a ^ 2 * 1 := (mul_one _).symm
          _ < a ^ 2 * a ^ 2 := mul_lt_mul_of_pos_left ha2_gt (sq_pos_of_pos ha_pos)
          _ = a ^ 4 := by ring
      have h1_lt_a4 : 1 < a ^ 4 := ha2_gt.trans ha2_lt_a4
      have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      have h3a4 : 3 * a ^ 4 < a ^ 2 * b ^ 2 := by
        calc 3 * a ^ 4 = a ^ 2 * (3 * a ^ 2) := by ring
          _ < a ^ 2 * b ^ 2 := mul_lt_mul_of_pos_left h3a2_lt_b2 ha2_pos
      have hsum3 : a ^ 4 + a ^ 2 + 1 < 3 * a ^ 4 := by linarith
      exact sub_neg.mpr (hsum3.trans h3a4)
    exact mul_neg_of_pos_of_neg h1 h2
  have hsum_neg :
      Real.exp (-(((1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) +
        Real.exp (-((-(1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) -
        Real.exp (-((-(1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) -
        Real.exp (-(((1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) < 0 := by
    have hr1 : Real.exp (-((2 * z * μ - ρ * z * μ) / (2 * (1 - ρ ^ 2)))) = a⁻¹ * b := by
      dsimp only [a, b]
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1; field_simp [h1ρ.ne']; ring
    have hr2 : Real.exp (-((-2 * z * μ + 3 * ρ * z * μ) / (2 * (1 - ρ ^ 2)))) = a ^ 3 * b⁻¹ := by
      dsimp only [a, b]
      rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; field_simp [h1ρ.ne']; ring
    have hr3 : Real.exp (-((-2 * z * μ - 3 * ρ * z * μ) / (2 * (1 - ρ ^ 2)))) =
        a⁻¹ ^ 3 * b⁻¹ := by
      dsimp only [a, b]
      simp only [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; field_simp [h1ρ.ne']; ring
    have hr4 : Real.exp (-((2 * z * μ + ρ * z * μ) / (2 * (1 - ρ ^ 2)))) = a * b := by
      dsimp only [a, b]
      rw [← Real.exp_add]
      congr 1; field_simp [h1ρ.ne']; ring
    have hb1 : Real.exp (-(((1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) ≤ a⁻¹ * b :=
      he1.trans hr1.le
    have hb2 : Real.exp (-((-(1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) ≤ a ^ 3 * b⁻¹ :=
      he2.trans hr2.le
    have hb3 : a⁻¹ ^ 3 * b⁻¹ ≤
        Real.exp (-((-(1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) :=
      hr3.symm.le.trans he3
    have hb4 : a * b ≤
        Real.exp (-(((1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) :=
      hr4.symm.le.trans he4
    calc Real.exp (-(((1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) +
          Real.exp (-((-(1 - ρ) * z * μ - ρ * z ^ 2) / (1 - ρ ^ 2))) -
          Real.exp (-((-(1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2))) -
          Real.exp (-(((1 + ρ) * z * μ + ρ * z ^ 2) / (1 - ρ ^ 2)))
        ≤ a⁻¹ * b + a ^ 3 * b⁻¹ - a⁻¹ ^ 3 * b⁻¹ - a * b := by
          exact sub_le_sub (sub_le_sub (add_le_add hb1 hb2) hb3) hb4
      _ < 0 := hpoly
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (mul_pos hpref hC_pos) hsum_neg

/-- Evenness in `ρ` of `bivariateRejectCov 0 μ t ρ` for `|ρ| ≤ 1`. -/
theorem bivariateRejectCov_zero_neg_rho (μ t : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateRejectCov 0 μ t (-ρ) = bivariateRejectCov 0 μ t ρ := by
  simpa using bivariateRejectCov_neg_fst_neg 0 μ t hρ

/-- Evenness in `μ` of `bivariateRejectCov 0 μ t ρ` for `|ρ| ≤ 1`. -/
theorem bivariateRejectCov_zero_neg_mu (μ t : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateRejectCov 0 (-μ) t ρ = bivariateRejectCov 0 μ t ρ := by
  have h1 : bivariateRejectCov 0 (-μ) t ρ = bivariateRejectCov (-0) (-μ) t ρ := by simp
  rw [h1, bivariateRejectCov_neg_neg 0 μ t hρ]

/-- `bivariateRejectCov 0 μ t ρ < 0` for `t ∈ (0, thm2bThreshold)`, `|μ| ≥ 2 * |zQuantile t|`,
and `ρ ∈ [-1, 1] \ {0}`. -/
theorem bivariateRejectCov_null_alt_neg {t μ ρ : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (htb : t < thm2bThreshold) (hμ : 2 * |zQuantile t| ≤ |μ|) (hρ0 : ρ ≠ 0) (hρ1 : |ρ| ≤ 1) :
    bivariateRejectCov 0 μ t ρ < 0 := by
  suffices hpos : ∀ m r : ℝ, 2 * |zQuantile t| ≤ m → 0 < r → r ≤ 1 →
      bivariateRejectCov 0 m t r < 0 by
    rcases lt_or_gt_of_ne hρ0 with hρ_neg | hρ_pos
    · rw [← neg_neg ρ, bivariateRejectCov_zero_neg_rho μ t (by simpa using hρ1)]
      rcases le_total 0 μ with hμ0 | hμ0
      · exact hpos μ (-ρ) (by simpa [abs_of_nonneg hμ0] using hμ) (neg_pos.mpr hρ_neg)
          (by linarith [(abs_le.mp hρ1).1])
      · rw [← neg_neg μ, bivariateRejectCov_zero_neg_mu (-μ) t (by simpa using hρ1)]
        exact hpos (-μ) (-ρ) (by simpa [abs_of_nonpos hμ0] using hμ) (neg_pos.mpr hρ_neg)
          (by linarith [(abs_le.mp hρ1).1])
    · rcases le_total 0 μ with hμ0 | hμ0
      · exact hpos μ ρ (by simpa [abs_of_nonneg hμ0] using hμ) hρ_pos (abs_le.mp hρ1).2
      · rw [← neg_neg μ, bivariateRejectCov_zero_neg_mu (-μ) t hρ1]
        exact hpos (-μ) ρ (by simpa [abs_of_nonpos hμ0] using hμ) hρ_pos (abs_le.mp hρ1).2
  intro m r hm hr0 hr1
  have hcont : ContinuousOn (bivariateRejectCov 0 m t) (Set.Icc 0 r) :=
    (continuousOn_bivariateRejectCov 0 m t).mono (Set.Icc_subset_Icc (by norm_num) hr1)
  have hderiv : ∀ x ∈ Set.Ioo 0 r, deriv (bivariateRejectCov 0 m t) x < 0 := fun x hx => by
    have hda := hasDerivAt_bivariateRejectCov (μ1 := 0) (μ2 := m) ht
      (abs_lt.mpr ⟨by linarith [hx.1], hx.2.trans_le hr1⟩)
    rw [hda.deriv]
    exact bivariateRejectDeriv_null_alt_neg ht htb hm hx.1 (hx.2.trans_le hr1)
  have hanti : StrictAntiOn (bivariateRejectCov 0 m t) (Set.Icc 0 r) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 r) hcont fun x hx =>
      hderiv x (by rwa [interior_Icc] at hx)
  have h0 : bivariateRejectCov 0 m t 0 = 0 := bivariateRejectCov_zero 0 m t
  have hlt := hanti (Set.left_mem_Icc.mpr hr0.le) (Set.right_mem_Icc.mpr hr0.le) hr0
  rwa [h0] at hlt

/-- **Theorem 2(b)** (`FDP-JASA.tex:284`, repaired threshold `Supp.tex:928`):
for `i ∈ H0 μ`, `j ∈ H1 μ` with `Sigma i j ≠ 0`, `2 * |zQuantile t| < |μ j|`, and
`t < thm2bThreshold` (`2 * (1 - Φ(√(log 3 / 2)))`),
`cov[testInd t (Z ·) i, testInd t (Z ·) j; P] < 0`. -/
theorem thm2_part_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (htb : t < thm2bThreshold)
    {i j : Fin p} (hi : i ∈ H0 μ) (hj : j ∈ H1 μ)
    (hμj : 2 * |zQuantile t| < |μ j|) (hσ : Sigma i j ≠ 0) :
    cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] < 0 := by
  have _ := hj
  rw [cov_testInd_eq_bivariateRejectCov hZ hSigma hdiag t i j, (mem_H0_iff μ i).mp hi]
  exact bivariateRejectCov_null_alt_neg ht htb hμj.le hσ (abs_sigma_le_one hSigma hdiag i j)

/-- Certified lower bound on `phiCdf x` for `x ∈ [0, 1]` using `gaussianTailTaylorPoly 2`. -/
private lemma phiCdf_ge_half_add_taylor2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 2 + (0.3989422804 : ℝ) * (x - x ^ 3 / 6) ≤ phiCdf x := by
  have hphi : phiCdf x = 1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x, HasDerivAt phiCdf (phiPdf u) u :=
      fun u _ => hasDerivAt_phiCdf u
    have hint : IntervalIntegrable phiPdf MeasureTheory.volume 0 x :=
      continuous_phiPdf.intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [phiCdf_zero] at hftc
    have hpow : (∫ u in (0 : ℝ)..x, phiPdf u) =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [phiPdf_eq]
      congr 2
      ring
    linarith
  rw [hphi]
  have hpoly : x - x ^ 3 / 6 ≤ ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
    have h := Real.gaussianTailTaylorPoly_even_le_integral 1 hx0
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pow_zero, one_mul, Nat.factorial_zero,
      Nat.mul_zero, pow_one, mul_one, Nat.cast_one, div_one, Nat.factorial_one] at h
    linarith
  have h0_le : 0 ≤ x - x ^ 3 / 6 := by nlinarith [sq_nonneg x]
  have hinv := Real.inv_sqrt_two_pi_gt
  have hmul : (0.3989422804 : ℝ) * (x - x ^ 3 / 6) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
    mul_le_mul hinv.le hpoly h0_le (by positivity)
  linarith

/-- For `t = 2 * (1 - phiCdf (9 / 20))`,
`t < 2 * (1 - quantile (gaussianReal 0 1) (sqrt (log 3 / 2)))`, while
`4 * |zQuantile t|^2 < log 3` (so `t > thm2bThreshold` fails the intended Theorem 2(b) bound). -/
private lemma sqrt_log_three_div_two_lt_phiCdf_phiCdf :
    Real.sqrt (Real.log 3 / 2) < phiCdf (phiCdf (9 / 20 : ℝ)) := by
  have h1 : (0.67346509 : ℝ) ≤ phiCdf (9 / 20 : ℝ) := by
    have h := phiCdf_ge_half_add_taylor2 (x := (9 / 20 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have h2 : (0.748363 : ℝ) ≤ phiCdf (0.67346509 : ℝ) := by
    have h := phiCdf_ge_half_add_taylor2 (x := (0.67346509 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have h3 : (0.748363 : ℝ) ≤ phiCdf (phiCdf (9 / 20 : ℝ)) :=
    h2.trans (strictMono_phiCdf.monotone h1)
  have hexp_ge : (3 : ℝ) < Real.exp (2 * (0.748363 : ℝ) ^ 2) := by
    set y : ℝ := 2 * (0.748363 : ℝ) ^ 2
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ y) 5
    have h5 : (∑ i ∈ Finset.range 5, y ^ i / (i.factorial : ℝ)) =
        1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [h5] at hsum
    have hnum : (3 : ℝ) < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by
      dsimp only [y]
      norm_num
    exact hnum.trans_le hsum
  have hlog_lt : Real.log 3 / 2 < (0.748363 : ℝ) ^ 2 := by
    have hlog : Real.log 3 < 2 * (0.748363 : ℝ) ^ 2 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_ge
    linarith
  have hsq : Real.sqrt (Real.log 3 / 2) < 0.748363 :=
    (Real.sqrt_lt' (by norm_num)).mpr hlog_lt
  exact hsq.trans_le h3

/-- **Source erratum witness for Theorem 2(b)** (`FDP-JASA.tex:284, 293`, `Supp.tex:166, 928`):
under the literally printed threshold `t < 2 * (1 - (gaussianReal 0 1).quantile (√(log 3 / 2)))`,
there exist genuine `2 × 2` Gaussian vectors with `i ∈ H0 μ`, `j ∈ H1 μ`,
`|μ j| > 2 * |zQuantile t|`, and `Sigma i j ≠ 0` such that
`cov[testInd t (Z ·) i, testInd t (Z ·) j; P] > 0`. -/
theorem erratum_thm2_part_b_literal :
    ∃ (t : ℝ) (_ : t ∈ Set.Ioo 0 1)
      (μ : EuclideanSpace ℝ (Fin 2)) (Sigma : Matrix (Fin 2) (Fin 2) ℝ),
      Sigma.PosSemidef ∧ (∀ k, Sigma k k = 1) ∧ Sigma 0 1 ≠ 0 ∧
      (0 : Fin 2) ∈ H0 μ ∧ (1 : Fin 2) ∈ H1 μ ∧
      2 * |zQuantile t| < |μ 1| ∧
      t < 2 * (1 - (gaussianReal 0 1).quantile (Real.sqrt (Real.log 3 / 2))) ∧
      0 < cov[fun z => testInd t z 0, fun z => testInd t z 1; multivariateGaussian μ Sigma] := by
  let c : ℝ := 9 / 20
  let t : ℝ := 2 * (1 - phiCdf c)
  have ht_pos : 0 < t := by linarith [phiCdf_lt_one c]
  have ht_lt_one : t < 1 := by
    have hc : 1 / 2 < phiCdf c := phiCdf_zero ▸ strictMono_phiCdf (by norm_num : (0 : ℝ) < c)
    linarith
  have ht : t ∈ Set.Ioo 0 1 := ⟨ht_pos, ht_lt_one⟩
  have hzt : zQuantile t = -c := by
    apply strictMono_phiCdf.injective
    rw [phiCdf_zQuantile ht, phiCdf_neg]
    ring
  have hzt_abs : |zQuantile t| = c := by rw [hzt, abs_neg, abs_of_pos (by norm_num : 0 < c)]
  have h_lit : t < 2 * (1 - (gaussianReal 0 1).quantile (Real.sqrt (Real.log 3 / 2))) := by
    have hq_mem : Real.sqrt (Real.log 3 / 2) ∈ Set.Ioo 0 1 := by
      refine ⟨Real.sqrt_pos.mpr (div_pos (Real.log_pos (by norm_num)) (by norm_num)), ?_⟩
      exact sqrt_log_three_div_two_lt_phiCdf_phiCdf.trans (phiCdf_lt_one _)
    have h_cdf_lt : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile
        (Real.sqrt (Real.log 3 / 2))) < phiCdf (phiCdf c) := by
      rw [Measure.cdf_quantile _ continuous_phiCdf hq_mem.1 hq_mem.2]
      exact sqrt_log_three_div_two_lt_phiCdf_phiCdf
    have hq_lt : (gaussianReal 0 1).quantile (Real.sqrt (Real.log 3 / 2)) < phiCdf c :=
      strictMono_phiCdf.lt_iff_lt.mp h_cdf_lt
    dsimp only [t]
    linarith
  let μ₁ : ℝ := 91 / 100
  let φ_diff : ℝ := (c + μ₁) * Real.exp (-((c + μ₁) ^ 2 / 2)) -
    (μ₁ - c) * Real.exp (-((μ₁ - c) ^ 2 / 2))
  have hφ_diff_pos : 0 < φ_diff := by
    have hexp_ratio : Real.exp ((c + μ₁) ^ 2 / 2 - (μ₁ - c) ^ 2 / 2) < (c + μ₁) / (μ₁ - c) := by
      have harg : (c + μ₁) ^ 2 / 2 - (μ₁ - c) ^ 2 / 2 < 1 := by
        dsimp only [c, μ₁]; norm_num
      have hexp1 : Real.exp 1 < 272 / 100 :=
        lt_trans (Real.exp_one_lt_d9 : Real.exp 1 < 2.7182818286) (by norm_num)
      have hlt : Real.exp ((c + μ₁) ^ 2 / 2 - (μ₁ - c) ^ 2 / 2) < 272 / 100 :=
        (Real.exp_strictMono harg).trans hexp1
      refine hlt.trans_le ?_
      dsimp only [c, μ₁]; norm_num
    have hmul : (μ₁ - c) * Real.exp ((c + μ₁) ^ 2 / 2 - (μ₁ - c) ^ 2 / 2) < c + μ₁ := by
      have hden : 0 < μ₁ - c := by dsimp only [c, μ₁]; norm_num
      rw [mul_comm]
      exact (lt_div_iff₀ hden).mp hexp_ratio
    have hexp_pos : 0 < Real.exp (-((c + μ₁) ^ 2 / 2)) := Real.exp_pos _
    have hmul2 := mul_lt_mul_of_pos_right hmul hexp_pos
    have heq : (μ₁ - c) * Real.exp ((c + μ₁) ^ 2 / 2 - (μ₁ - c) ^ 2 / 2) *
        Real.exp (-((c + μ₁) ^ 2 / 2)) = (μ₁ - c) * Real.exp (-((μ₁ - c) ^ 2 / 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq] at hmul2
    dsimp only [φ_diff]
    linarith
  let E1 : ℝ → ℝ := fun r =>
    Real.exp (-((-c) ^ 2 + (μ₁ - c) ^ 2 - 2 * r * (-c) * (μ₁ - c)) / (2 * (1 - r ^ 2)))
  let E2 : ℝ → ℝ := fun r =>
    Real.exp (-((c) ^ 2 + (μ₁ + c) ^ 2 - 2 * r * c * (μ₁ + c)) / (2 * (1 - r ^ 2)))
  let E3 : ℝ → ℝ := fun r =>
    Real.exp (-((-c) ^ 2 + (μ₁ + c) ^ 2 - 2 * r * (-c) * (μ₁ + c)) / (2 * (1 - r ^ 2)))
  let E4 : ℝ → ℝ := fun r =>
    Real.exp (-((c) ^ 2 + (μ₁ - c) ^ 2 - 2 * r * c * (μ₁ - c)) / (2 * (1 - r ^ 2)))
  let G : ℝ → ℝ := fun r => E1 r + E2 r - E3 r - E4 r
  have hG0 : G 0 = 0 := by
    simp only [G, E1, E2, E3, E4, mul_zero, zero_mul, sub_zero, neg_sq]
    ring
  have hderiv_E : ∀ (a b : ℝ), HasDerivAt
      (fun r : ℝ => Real.exp (-(a ^ 2 + b ^ 2 - 2 * r * a * b) / (2 * (1 - r ^ 2))))
      (a * b * Real.exp (-(a ^ 2 + b ^ 2) / 2)) 0 := fun a b => by
    have hnum : HasDerivAt (fun r : ℝ => -(a ^ 2 + b ^ 2 - 2 * r * a * b)) (2 * a * b) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => a ^ 2 + b ^ 2 - 2 * r * a * b) (-2 * a * b) 0 := by
        have hid : HasDerivAt (fun r : ℝ => 2 * r * a * b) (2 * a * b) 0 := by
          have h := (hasDerivAt_id (0 : ℝ)).const_mul 2 |>.mul_const a |>.mul_const b
          refine h.congr_deriv ?_; ring
        exact ((hasDerivAt_const 0 (a ^ 2 + b ^ 2)).sub hid).congr_deriv (by ring)
      exact h1.neg.congr_deriv (by ring)
    have hden : HasDerivAt (fun r : ℝ => 2 * (1 - r ^ 2)) 0 0 := by
      have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).const_mul 2
      refine h.congr_deriv ?_
      ring
    have hdiv := hnum.div hden (by norm_num)
    have hdiv' : HasDerivAt (fun r : ℝ => -(a ^ 2 + b ^ 2 - 2 * r * a * b) / (2 * (1 - r ^ 2)))
        (a * b) 0 := by
      refine hdiv.congr_deriv ?_
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one,
        mul_zero, zero_mul]
      ring
    have hexp := hdiv'.exp
    refine hexp.congr_deriv ?_
    simp only [mul_zero, zero_mul, sub_zero, sq]
    norm_num
    ring
  have hG_deriv : HasDerivAt G
      (2 * c * Real.exp (-(c ^ 2 / 2)) * φ_diff) 0 := by
    have h1 := hderiv_E (-c) (μ₁ - c)
    have h2 := hderiv_E c (μ₁ + c)
    have h3 := hderiv_E (-c) (μ₁ + c)
    have h4 := hderiv_E c (μ₁ - c)
    have hcomb := ((h1.add h2).sub h3).sub h4
    refine hcomb.congr_deriv ?_
    dsimp only [φ_diff]
    have ha : -(c ^ 2 / 2) + -((c + μ₁) ^ 2 / 2) = -(c ^ 2 + (μ₁ + c) ^ 2) / 2 := by ring
    have hb : -(c ^ 2 / 2) + -((μ₁ - c) ^ 2 / 2) = -(c ^ 2 + (μ₁ - c) ^ 2) / 2 := by ring
    have he1 : Real.exp (-(c ^ 2 / 2)) * Real.exp (-((c + μ₁) ^ 2 / 2)) =
        Real.exp (-(c ^ 2 + (μ₁ + c) ^ 2) / 2) := by
      rw [← Real.exp_add, ha]
    have he2 : Real.exp (-(c ^ 2 / 2)) * Real.exp (-((μ₁ - c) ^ 2 / 2)) =
        Real.exp (-(c ^ 2 + (μ₁ - c) ^ 2) / 2) := by
      rw [← Real.exp_add, hb]
    have hs1 : (-c) ^ 2 + (μ₁ - c) ^ 2 = c ^ 2 + (μ₁ - c) ^ 2 := by ring
    have hs2 : (-c) ^ 2 + (μ₁ + c) ^ 2 = c ^ 2 + (μ₁ + c) ^ 2 := by ring
    have halg : -c * (μ₁ - c) * Real.exp (-((c ^ 2 + (μ₁ - c) ^ 2) / 2)) +
        c * (μ₁ + c) * Real.exp (-((c ^ 2 + (μ₁ + c) ^ 2) / 2)) -
        -c * (μ₁ + c) * Real.exp (-((c ^ 2 + (μ₁ + c) ^ 2) / 2)) -
        c * (μ₁ - c) * Real.exp (-((c ^ 2 + (μ₁ - c) ^ 2) / 2)) =
        2 * c * ((c + μ₁) * Real.exp (-((c ^ 2 + (μ₁ + c) ^ 2) / 2)) -
          (μ₁ - c) * Real.exp (-((c ^ 2 + (μ₁ - c) ^ 2) / 2))) := by
      ring
    have hdiv1 : -(c ^ 2 + (μ₁ - c) ^ 2) / 2 = -((c ^ 2 + (μ₁ - c) ^ 2) / 2) := by ring
    have hdiv2 : -(c ^ 2 + (μ₁ + c) ^ 2) / 2 = -((c ^ 2 + (μ₁ + c) ^ 2) / 2) := by ring
    rw [hs1, hs2, hdiv1, hdiv2]
    rw [halg]
    rw [← hdiv1, ← hdiv2, ← he1, ← he2]
    ring
  have hG_deriv_pos : 0 < 2 * c * Real.exp (-(c ^ 2 / 2)) * φ_diff := by
    have hc : 0 < c := by dsimp only [c]; norm_num
    positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hG_deriv)
    (2 * c * Real.exp (-(c ^ 2 / 2)) * φ_diff / 2) (half_pos hG_deriv_pos)
  let ρ : ℝ := min (1 / 2) (δ / 2)
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (half_pos hδ_pos)
  have hρ_lt1 : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hG_pos_on : ∀ r ∈ Set.Ioo 0 ρ, 0 < G r := fun r hr => by
    have hr_mem : r ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := hr.1.ne'
    have hr_dist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans_le ((min_le_right _ _).trans_lt (half_lt_self hδ_pos)).le
    have hsl := hδ hr_mem hr_dist
    rw [Real.dist_eq, abs_lt] at hsl
    have hslope : 0 < slope G 0 r := by linarith [hsl.1]
    rw [slope_def_field, hG0, sub_zero, sub_zero, lt_div_iff₀ hr.1] at hslope
    linarith
  have hderiv_pos_on : ∀ r ∈ Set.Ioo 0 ρ, 0 < bivariateRejectDeriv 0 μ₁ t r := fun r hr => by
    have hr1 : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2.trans hρ_lt1⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr1]
    have hpref : 0 < (2 * Real.pi * Real.sqrt (1 - r ^ 2))⁻¹ := by positivity
    have heq : bivariateRejectDeriv 0 μ₁ t r =
        (2 * Real.pi * Real.sqrt (1 - r ^ 2))⁻¹ * G r := by
      rw [bivariateRejectDeriv_def, ← zQuantile_def, hzt]
      dsimp only [G, E1, E2, E3, E4]
      rw [one_div]
      congr 1
      have ha1 : -(((0 + -c) ^ 2 + (μ₁ + -c) ^ 2 - 2 * r * (0 + -c) * (μ₁ + -c)) /
          (2 * (1 - r ^ 2))) =
          -((-c) ^ 2 + (μ₁ - c) ^ 2 - 2 * r * (-c) * (μ₁ - c)) / (2 * (1 - r ^ 2)) := by ring
      have ha2 : -(((0 - -c) ^ 2 + (μ₁ - -c) ^ 2 - 2 * r * (0 - -c) * (μ₁ - -c)) /
          (2 * (1 - r ^ 2))) =
          -(c ^ 2 + (μ₁ + c) ^ 2 - 2 * r * c * (μ₁ + c)) / (2 * (1 - r ^ 2)) := by ring
      have ha3 : -(((0 + -c) ^ 2 + (μ₁ - -c) ^ 2 - 2 * r * (0 + -c) * (μ₁ - -c)) /
          (2 * (1 - r ^ 2))) =
          -((-c) ^ 2 + (μ₁ + c) ^ 2 - 2 * r * (-c) * (μ₁ + c)) / (2 * (1 - r ^ 2)) := by ring
      have ha4 : -(((0 - -c) ^ 2 + (μ₁ + -c) ^ 2 - 2 * r * (0 - -c) * (μ₁ + -c)) /
          (2 * (1 - r ^ 2))) =
          -(c ^ 2 + (μ₁ - c) ^ 2 - 2 * r * c * (μ₁ - c)) / (2 * (1 - r ^ 2)) := by ring
      rw [ha1, ha2, ha3, ha4]
    rw [heq]
    exact mul_pos hpref (hG_pos_on r hr)
  have hcov_pos : 0 < bivariateRejectCov 0 μ₁ t ρ := by
    have hcont : ContinuousOn (bivariateRejectCov 0 μ₁ t) (Set.Icc 0 ρ) :=
      (continuousOn_bivariateRejectCov 0 μ₁ t).mono (Set.Icc_subset_Icc (by norm_num) hρ_lt1.le)
    have hderiv : ∀ x ∈ Set.Ioo 0 ρ, 0 < deriv (bivariateRejectCov 0 μ₁ t) x := fun x hx => by
      have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2.trans hρ_lt1⟩
      rw [(hasDerivAt_bivariateRejectCov ht hx1).deriv]
      exact hderiv_pos_on x hx
    have hmono : StrictMonoOn (bivariateRejectCov 0 μ₁ t) (Set.Icc 0 ρ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 ρ) hcont fun x hx =>
        hderiv x (by rwa [interior_Icc] at hx)
    have hlt := hmono (Set.left_mem_Icc.mpr hρ_pos.le) (Set.right_mem_Icc.mpr hρ_pos.le) hρ_pos
    rwa [bivariateRejectCov_zero 0 μ₁ t] at hlt
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, μ₁]
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := corr2x2 ρ
  have hSigma : Sigma.PosSemidef := corr2x2_posSemidef (abs_le.mpr ⟨by linarith, hρ_lt1.le⟩)
  have hdiag : ∀ k, Sigma k k = 1 := fun k => by fin_cases k <;> simp [Sigma, corr2x2_apply]
  refine ⟨t, ht, μ, Sigma, hSigma, hdiag, ?_, ?_, ?_, ?_, h_lit, ?_⟩
  · simpa [Sigma, corr2x2_apply] using hρ_pos.ne'
  · rw [mem_H0_iff]; simp [μ]
  · rw [mem_H1_iff]; simp [μ, μ₁]
  · rw [hzt_abs]
    have hμ1 : (μ 1 : ℝ) = μ₁ := rfl
    rw [hμ1]
    dsimp only [c, μ₁]
    norm_num
  · rw [← covTest_def, covTest_eq_bivariateRejectCov t μ hSigma hdiag 0 1]
    have hm_eq : (μ 0 : ℝ) = 0 := rfl
    have hm1_eq : (μ 1 : ℝ) = μ₁ := rfl
    have hS_eq : Sigma 0 1 = ρ := by simp [Sigma, corr2x2_apply]
    rw [hm_eq, hm1_eq, hS_eq]
    exact hcov_pos

end Theorem2B

/-! ### Theorem 2(c): Alternative–Alternative Pairs Have Strictly Positive Rejection Covariance -/

section Theorem2C

/-- Sign function matching the paper's `sign(x) = 1` for `x > 0`, `-1` for `x < 0`, `0` for `x = 0`.
-/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional equality for `realSign`. -/
theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 :=
  rfl

/-- `realSign` on a positive real equals `1`. -/
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign_def, hx]

/-- `realSign` on a negative real equals `-1`. -/
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign_def, hx, hx.not_gt]

/-- For `t ∈ (0, 1)`, `0 < μ₁ ≤ μ₂`, and `0 < ρ ≤ μ₁ / (μ₂ + zQuantile t)`, the derivative
`bivariateRejectDeriv μ₁ μ₂ t ρ` is strictly positive (`Supp.tex:934-946`). -/
theorem bivariateRejectDeriv_alt_alt_pos {t μ₁ μ₂ ρ : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ_bound : ρ ≤ μ₁ / (μ₂ + zQuantile t)) :
    0 < bivariateRejectDeriv μ₁ μ₂ t ρ := by
  have hz : zQuantile t < 0 := zQuantile_lt_zero ht
  set z : ℝ := zQuantile t
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hpref : 0 < (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ := by positivity
  have hμ₂z_pos : 0 < μ₂ + z := by
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · have h0 : μ₁ / (μ₂ + z) = 0 := by rw [heq, div_zero]
      linarith
    · have hneg : μ₁ / (μ₂ + z) < 0 := div_neg_of_pos_of_neg hμ₁ hlt
      linarith
  have hρ_strict : ρ * (μ₂ + z) ≤ μ₁ := (le_div_iff₀ hμ₂z_pos).mp hρ_bound
  have hC_pos : 0 < Real.exp (-((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 -
      2 * ρ * (μ₁ * μ₂)) / (2 * (1 - ρ ^ 2)))) := Real.exp_pos _
  let a : ℝ := Real.exp (z ^ 2 * ρ / (1 - ρ ^ 2))
  let x : ℝ := Real.exp (-(z * (μ₁ + μ₂) * (1 - ρ)) / (1 - ρ ^ 2))
  let y : ℝ := Real.exp (z * (μ₁ - μ₂) * (1 + ρ) / (1 - ρ ^ 2))
  have ha_gt : 1 < a := by
    rw [Real.one_lt_exp_iff]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hz.ne) hρ0) h1ρ
  have hx_gt : 1 < x := by
    rw [Real.one_lt_exp_iff]
    have hμ₂_pos : 0 < μ₁ + μ₂ := by linarith
    have h1mρ : 0 < 1 - ρ := by linarith
    have hnum : 0 < -(z * (μ₁ + μ₂) * (1 - ρ)) := by
      have : z * (μ₁ + μ₂) * (1 - ρ) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hz hμ₂_pos) h1mρ
      linarith
    exact div_pos hnum h1ρ
  have hy_ge : 1 ≤ y := by
    rw [Real.one_le_exp_iff]
    have hdiff_le : μ₁ - μ₂ ≤ 0 := by linarith
    have h1pρ : 0 < 1 + ρ := by linarith
    have hnum : 0 ≤ z * (μ₁ - μ₂) * (1 + ρ) :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hz.le hdiff_le) h1pρ.le
    exact div_nonneg hnum h1ρ.le
  have hy_le_a2x : y ≤ a ^ 2 * x := by
    have ha2x : a ^ 2 * x = Real.exp
        ((2 * z ^ 2 * ρ - z * (μ₁ + μ₂) * (1 - ρ)) / (1 - ρ ^ 2)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [ha2x, Real.exp_le_exp]
    refine div_le_div_of_nonneg_right ?_ h1ρ.le
    have hid : (2 * z ^ 2 * ρ - z * (μ₁ + μ₂) * (1 - ρ)) - z * (μ₁ - μ₂) * (1 + ρ) =
        (-2 * z) * (μ₁ - ρ * (μ₂ + z)) := by ring
    linarith [mul_nonneg (show 0 ≤ -2 * z by linarith) (sub_nonneg.mpr hρ_strict)]
  have hmain : a⁻¹ * (y + y⁻¹) < a * (x + x⁻¹) := by
    have ha_pos : 0 < a := zero_lt_one.trans ha_gt
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt
    have hy_pos : 0 < y := zero_lt_one.trans_le hy_ge
    have hmon : y + y⁻¹ ≤ a ^ 2 * x + (a ^ 2 * x)⁻¹ := by
      have ha2x_ge : 1 ≤ a ^ 2 * x := by nlinarith
      have hdiff : a ^ 2 * x + (a ^ 2 * x)⁻¹ - (y + y⁻¹) =
          (a ^ 2 * x - y) * (1 - (a ^ 2 * x * y)⁻¹) := by
        field_simp [ha_pos.ne', hx_pos.ne', hy_pos.ne']
        ring
      have h1 : 0 ≤ 1 - (a ^ 2 * x * y)⁻¹ := by
        have hprod : 1 ≤ a ^ 2 * x * y := by nlinarith
        linarith [inv_le_one_of_one_le₀ hprod]
      linarith [mul_nonneg (sub_nonneg.mpr hy_le_a2x) h1]
    have hstep1 : a⁻¹ * (y + y⁻¹) ≤ a⁻¹ * (a ^ 2 * x + (a ^ 2 * x)⁻¹) :=
      mul_le_mul_of_nonneg_left hmon (inv_nonneg.mpr ha_pos.le)
    have hstep2 : a⁻¹ * (a ^ 2 * x + (a ^ 2 * x)⁻¹) < a * (x + x⁻¹) := by
      have hdiff : a * (x + x⁻¹) - a⁻¹ * (a ^ 2 * x + (a ^ 2 * x)⁻¹) =
          x⁻¹ * (a - a⁻¹ ^ 3) := by
        field_simp [ha_pos.ne', hx_pos.ne']
        ring
      have ha3 : a⁻¹ ^ 3 < a := by
        have ha_inv : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha_gt
        have ha_inv3 : a⁻¹ ^ 3 < 1 := pow_lt_one₀ (inv_nonneg.mpr ha_pos.le) ha_inv (by norm_num)
        exact ha_inv3.trans ha_gt
      linarith [mul_pos (inv_pos.mpr hx_pos) (sub_pos.mpr ha3)]
    exact hstep1.trans_lt hstep2
  have hfactor : bivariateRejectDeriv μ₁ μ₂ t ρ =
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 - 2 * ρ * (μ₁ * μ₂)) /
          (2 * (1 - ρ ^ 2)))) *
        (a * (x + x⁻¹) - a⁻¹ * (y + y⁻¹)) := by
    rw [bivariateRejectDeriv_def, ← zQuantile_def]
    dsimp only
    rw [one_div, mul_assoc (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹]
    congr 1
    dsimp only [a, x, y]
    have hdist (c p q x₁ x₂ y₁ y₂ : ℝ) :
        c * (p * (x₁ + x₂) - q * (y₁ + y₂)) =
          c * (p * x₁) + c * (p * x₂) - c * (q * y₂) - c * (q * y₁) := by ring
    conv_rhs =>
      rw [hdist]
      simp only [← Real.exp_neg, ← Real.exp_add]
    have ht1 : -((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 - 2 * ρ * (μ₁ * μ₂)) /
          (2 * (1 - ρ ^ 2))) +
        (z ^ 2 * ρ / (1 - ρ ^ 2) + -(z * (μ₁ + μ₂) * (1 - ρ)) / (1 - ρ ^ 2)) =
        -(((μ₁ + z) ^ 2 + (μ₂ + z) ^ 2 - 2 * ρ * (μ₁ + z) * (μ₂ + z)) /
          (2 * (1 - ρ ^ 2))) := by
      field_simp [h1ρ.ne']; ring
    have ht2 : -((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 - 2 * ρ * (μ₁ * μ₂)) /
          (2 * (1 - ρ ^ 2))) +
        (z ^ 2 * ρ / (1 - ρ ^ 2) + -(-(z * (μ₁ + μ₂) * (1 - ρ)) / (1 - ρ ^ 2))) =
        -(((μ₁ - z) ^ 2 + (μ₂ - z) ^ 2 - 2 * ρ * (μ₁ - z) * (μ₂ - z)) /
          (2 * (1 - ρ ^ 2))) := by
      field_simp [h1ρ.ne']; ring
    have ht3 : -((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 - 2 * ρ * (μ₁ * μ₂)) /
          (2 * (1 - ρ ^ 2))) +
        (-(z ^ 2 * ρ / (1 - ρ ^ 2)) + -(z * (μ₁ - μ₂) * (1 + ρ) / (1 - ρ ^ 2))) =
        -(((μ₁ + z) ^ 2 + (μ₂ - z) ^ 2 - 2 * ρ * (μ₁ + z) * (μ₂ - z)) /
          (2 * (1 - ρ ^ 2))) := by
      field_simp [h1ρ.ne']; ring
    have ht4 : -((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 - 2 * ρ * (μ₁ * μ₂)) /
          (2 * (1 - ρ ^ 2))) +
        (-(z ^ 2 * ρ / (1 - ρ ^ 2)) + z * (μ₁ - μ₂) * (1 + ρ) / (1 - ρ ^ 2)) =
        -(((μ₁ - z) ^ 2 + (μ₂ + z) ^ 2 - 2 * ρ * (μ₁ - z) * (μ₂ + z)) /
          (2 * (1 - ρ ^ 2))) := by
      field_simp [h1ρ.ne']; ring
    have he1' := congrArg Real.exp ht1
    have he2' := congrArg Real.exp ht2
    have he3' := congrArg Real.exp ht3
    have he4' := congrArg Real.exp ht4
    have hlhs :
        Real.exp (-(((μ₁ + zQuantile t) ^ 2 + (μ₂ + zQuantile t) ^ 2 -
            2 * ρ * (μ₁ + zQuantile t) * (μ₂ + zQuantile t)) / (2 * (1 - ρ ^ 2)))) +
          Real.exp (-(((μ₁ - zQuantile t) ^ 2 + (μ₂ - zQuantile t) ^ 2 -
            2 * ρ * (μ₁ - zQuantile t) * (μ₂ - zQuantile t)) / (2 * (1 - ρ ^ 2)))) -
          Real.exp (-(((μ₁ + zQuantile t) ^ 2 + (μ₂ - zQuantile t) ^ 2 -
            2 * ρ * (μ₁ + zQuantile t) * (μ₂ - zQuantile t)) / (2 * (1 - ρ ^ 2)))) -
          Real.exp (-(((μ₁ - zQuantile t) ^ 2 + (μ₂ + zQuantile t) ^ 2 -
            2 * ρ * (μ₁ - zQuantile t) * (μ₂ + zQuantile t)) / (2 * (1 - ρ ^ 2)))) =
        Real.exp (-((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 - 2 * ρ * (μ₁ * μ₂)) / (2 * (1 - ρ ^ 2))) +
            (z ^ 2 * ρ / (1 - ρ ^ 2) + -(z * (μ₁ + μ₂) * (1 - ρ)) / (1 - ρ ^ 2))) +
          Real.exp (-((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 - 2 * ρ * (μ₁ * μ₂)) / (2 * (1 - ρ ^ 2))) +
            (z ^ 2 * ρ / (1 - ρ ^ 2) + -(-(z * (μ₁ + μ₂) * (1 - ρ)) / (1 - ρ ^ 2)))) -
          Real.exp (-((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 - 2 * ρ * (μ₁ * μ₂)) / (2 * (1 - ρ ^ 2))) +
            (-(z ^ 2 * ρ / (1 - ρ ^ 2)) + -(z * (μ₁ - μ₂) * (1 + ρ) / (1 - ρ ^ 2)))) -
          Real.exp (-((μ₁ ^ 2 + μ₂ ^ 2 + 2 * z ^ 2 - 2 * ρ * (μ₁ * μ₂)) / (2 * (1 - ρ ^ 2))) +
            (-(z ^ 2 * ρ / (1 - ρ ^ 2)) + z * (μ₁ - μ₂) * (1 + ρ) / (1 - ρ ^ 2))) := by
      dsimp only [z] at he1' he2' he3' he4' ⊢
      rw [he1', he2', he3', he4']
    exact hlhs
  rw [hfactor]
  exact mul_pos (mul_pos hpref hC_pos) (sub_pos.mpr hmain)

/-- `bivariateRejectCov μ₁ μ₂ t ρ > 0` for `μ₁ ≠ 0`, `μ₂ ≠ 0`, `ρ ≠ 0`, `|ρ| ≤ 1`,
`|ρ| ≤ min |μ₁| |μ₂| / (max |μ₁| |μ₂| + zQuantile t)`, and `sign(ρ) = sign(μ₁ * μ₂)`. -/
theorem bivariateRejectCov_alt_alt_pos {t μ₁ μ₂ ρ : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hρ0 : ρ ≠ 0) (hρ1 : |ρ| ≤ 1)
    (hρ_bound : |ρ| ≤ min |μ₁| |μ₂| / (max |μ₁| |μ₂| + zQuantile t))
    (hsign : (0 < ρ ∧ 0 < μ₁ * μ₂) ∨ (ρ < 0 ∧ μ₁ * μ₂ < 0)) :
    0 < bivariateRejectCov μ₁ μ₂ t ρ := by
  suffices hpos : ∀ a b r : ℝ, 0 < a → a ≤ b → 0 < r → r ≤ 1 →
      r ≤ a / (b + zQuantile t) → 0 < bivariateRejectCov a b t r by
    have ha_pos : 0 < |μ₁| := abs_pos.mpr hμ₁
    have hb_pos : 0 < |μ₂| := abs_pos.mpr hμ₂
    have hr_pos : 0 < |ρ| := abs_pos.mpr hρ0
    have hreduce : bivariateRejectCov μ₁ μ₂ t ρ = bivariateRejectCov |μ₁| |μ₂| t |ρ| := by
      rcases hsign with ⟨hr, hprod⟩ | ⟨hr, hprod⟩
      · rw [abs_of_pos hr]
        rcases lt_or_gt_of_ne hμ₁ with h1 | h1
        · have h2 : μ₂ < 0 := by nlinarith
          rw [abs_of_neg h1, abs_of_neg h2, bivariateRejectCov_neg_neg μ₁ μ₂ t hρ1]
        · have h2 : 0 < μ₂ := by nlinarith
          rw [abs_of_pos h1, abs_of_pos h2]
      · rw [abs_of_neg hr]
        rcases lt_or_gt_of_ne hμ₁ with h1 | h1
        · have h2 : 0 < μ₂ := by nlinarith
          rw [abs_of_neg h1, abs_of_pos h2]
          have hstep := bivariateRejectCov_neg_fst_neg μ₁ μ₂ t hρ1
          exact hstep.symm
        · have h2 : μ₂ < 0 := by nlinarith
          rw [abs_of_pos h1, abs_of_neg h2]
          have hstep := bivariateRejectCov_neg_snd_neg μ₁ μ₂ t hρ1
          exact hstep.symm
    rw [hreduce]
    rcases le_total |μ₁| |μ₂| with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12] at hρ_bound
      exact hpos |μ₁| |μ₂| |ρ| ha_pos h12 hr_pos hρ1 hρ_bound
    · rw [min_eq_right h21, max_eq_left h21] at hρ_bound
      rw [bivariateRejectCov_comm |μ₁| |μ₂| t (by simpa using hρ1)]
      exact hpos |μ₂| |μ₁| |ρ| hb_pos h21 hr_pos hρ1 hρ_bound
  intro a b r ha hab hr0 hr1 hr_bound
  have hcont : ContinuousOn (bivariateRejectCov a b t) (Set.Icc 0 r) :=
    (continuousOn_bivariateRejectCov a b t).mono (Set.Icc_subset_Icc (by norm_num) hr1)
  have hderiv : ∀ x ∈ Set.Ioo 0 r, 0 < deriv (bivariateRejectCov a b t) x := fun x hx => by
    have hx1 : x < 1 := hx.2.trans_le hr1
    have hda := hasDerivAt_bivariateRejectCov (μ1 := a) (μ2 := b) ht
      (abs_lt.mpr ⟨by linarith [hx.1], hx1⟩)
    rw [hda.deriv]
    have hx_bound : x ≤ a / (b + zQuantile t) := hx.2.le.trans hr_bound
    exact bivariateRejectDeriv_alt_alt_pos ht ha hab hx.1 hx1 hx_bound
  have hmono : StrictMonoOn (bivariateRejectCov a b t) (Set.Icc 0 r) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r) hcont fun x hx =>
      hderiv x (by rwa [interior_Icc] at hx)
  have hlt := hmono (Set.left_mem_Icc.mpr hr0.le) (Set.right_mem_Icc.mpr hr0.le) hr0
  rwa [bivariateRejectCov_zero a b t] at hlt

/-- **Theorem 2(c)** (`FDP-JASA.tex:285`): for `i, j ∈ H1 μ` with `Sigma i j ≠ 0`,
`|Sigma i j| ≤ min |μ i| |μ j| / (max |μ i| |μ j| + zQuantile t)`, and
`realSign (Sigma i j) = realSign (μ i * μ j)`,
`cov[testInd t (Z ·) i, testInd t (Z ·) j; P] > 0`. -/
theorem thm2_part_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {i j : Fin p} (hi : i ∈ H1 μ) (hj : j ∈ H1 μ)
    (hσ : Sigma i j ≠ 0)
    (hbound : |Sigma i j| ≤ min |μ i| |μ j| / (max |μ i| |μ j| + zQuantile t))
    (hsign : realSign (Sigma i j) = realSign (μ i * μ j)) :
    0 < cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] := by
  have hμi : μ i ≠ 0 := (mem_H1_iff μ i).mp hi
  have hμj : μ j ≠ 0 := (mem_H1_iff μ j).mp hj
  have hsign' : (0 < Sigma i j ∧ 0 < μ i * μ j) ∨ (Sigma i j < 0 ∧ μ i * μ j < 0) := by
    rcases lt_or_gt_of_ne hσ with hneg | hpos
    · right
      refine ⟨hneg, ?_⟩
      have hs : realSign (μ i * μ j) = -1 := by
        rw [← hsign, realSign_of_neg hneg]
      by_contra hge
      push Not at hge
      rcases hge.eq_or_lt with heq | hgt
      · exact mul_ne_zero hμi hμj heq.symm
      · rw [realSign_of_pos hgt] at hs
        norm_num at hs
    · left
      refine ⟨hpos, ?_⟩
      have hs : realSign (μ i * μ j) = 1 := by
        rw [← hsign, realSign_of_pos hpos]
      by_contra hle
      push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · exact mul_ne_zero hμi hμj heq
      · rw [realSign_of_neg hlt] at hs
        norm_num at hs
  rw [cov_testInd_eq_bivariateRejectCov hZ hSigma hdiag t i j]
  exact bivariateRejectCov_alt_alt_pos ht hμi hμj hσ (abs_sigma_le_one hSigma hdiag i j)
    hbound hsign'

end Theorem2C

/-! ### Theorem 3: Positivity of `V2` Under Variance Inflation Conditions -/

section Theorem3

/-- **Theorem 3** (`FDP-JASA.tex:312-314`): under the conditions of Theorem 3 (with
`2 * |zQuantile t| ≤ |μ i|` for every `i ∈ H1 μ` and the Theorem 2(c) bound/sign condition on
correlated pairs in `H1 μ`) together with standing non-degeneracy (`0 < p0 μ`, `0 < p1 μ`, and
at least one nonzero off-diagonal correlation), `0 < V2 t μ Sigma`.

See `Papers.arxiv_2207_00926.CovarianceSignsErratum` (`erratum_thm3_single_alt`,
`erratum_thm3_no_nulls`, `V2_eq_zero_of_p0_eq_zero`, `V2_eq_zero_of_p1_eq_zero`,
`V2_eq_zero_of_offDiag_eq_zero`) for counterexamples when `p1 = 1` violates `|μ_i| ≥ 2 |z_{t/2}|`
vacuously under `i ≠ j ∈ H1` (`V2 < 0`) or when `p0 = 0`, `p1 = 0`, or `Sigma = 1` (`V2 = 0`). -/
theorem thm3_V2_pos {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    (hp0 : 0 < p0 μ) (hp1 : 0 < p1 μ)
    (hμ_alt : ∀ i ∈ H1 μ, 2 * Real.sqrt (Real.log 3 / 2) < 2 * |zQuantile t| ∧
      2 * |zQuantile t| ≤ |μ i|)
    (hcorr_alt : ∀ i ∈ H1 μ, ∀ j ∈ H1 μ, i ≠ j → Sigma i j ≠ 0 →
      |Sigma i j| ≤ min |μ i| |μ j| / (max |μ i| |μ j| + zQuantile t) ∧
        realSign (Sigma i j) = realSign (μ i * μ j))
    (hnonzero : ∃ a b : Fin p, a ≠ b ∧ Sigma a b ≠ 0) :
    0 < V2 t μ Sigma := by
  have ht_pos : 0 < t := ht.1
  have htb : t < thm2bThreshold := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rwa [← p1_def])
    have hlt := (hμ_alt i₀ hi₀).1
    have hlt2 : Real.sqrt (Real.log 3 / 2) < |zQuantile t| := by linarith
    exact (lt_thm2bThreshold_iff_sqrt_lt_abs_zQuantile ht).mpr hlt2
  have hp0_pos : (0 : ℝ) < p0 μ := Nat.cast_pos.mpr hp0
  have hp1_pos : (0 : ℝ) < p1 μ := Nat.cast_pos.mpr hp1
  have hxiBar_pos : 0 < xiBar t μ := xiBar_pos ht hp1
  have hD_pos : 0 < (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ := by positivity
  have hc00_pos : 0 < 2 * (p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 /
      ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 := by positivity
  have hc01_pos : 0 < 2 * (p0 μ : ℝ) * (p1 μ : ℝ) * t * xiBar t μ /
      ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 := by positivity
  have hc11_pos : 0 < 2 * (p0 μ : ℝ) ^ 2 * t ^ 2 /
      ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 := by positivity
  have hcov01_neg : ∀ i ∈ H0 μ, ∀ j ∈ H1 μ, Sigma i j ≠ 0 → covTest t μ Sigma i j < 0 := by
    intro i hi j hj hσ
    rw [covTest_eq_bivariateRejectCov t μ hSigma hdiag i j, (mem_H0_iff μ i).mp hi]
    exact bivariateRejectCov_null_alt_neg ht htb (hμ_alt j hj).2 hσ
      (abs_sigma_le_one hSigma hdiag i j)
  have hterm00 : ∀ i ∈ H0 μ, ∀ j ∈ H0 μ, i < j → 0 ≤ covTest t μ Sigma i j := by
    intro i hi j hj _hij
    by_cases hσ : Sigma i j = 0
    · rw [covTest_eq_bivariateRejectCov t μ hSigma hdiag i j, hσ, bivariateRejectCov_zero]
    · exact (thm2_part_a HasLaw.id hSigma hdiag ht hi hj hσ).le
  have hterm01 : ∀ i ∈ H0 μ, ∀ j ∈ H1 μ, covTest t μ Sigma i j ≤ 0 := by
    intro i hi j hj
    by_cases hσ : Sigma i j = 0
    · rw [covTest_eq_bivariateRejectCov t μ hSigma hdiag i j, hσ, bivariateRejectCov_zero]
    · exact (hcov01_neg i hi j hj hσ).le
  have hterm11 : ∀ i ∈ H1 μ, ∀ j ∈ H1 μ, i < j → 0 ≤ covTest t μ Sigma i j := by
    intro i hi j hj hij
    by_cases hσ : Sigma i j = 0
    · rw [covTest_eq_bivariateRejectCov t μ hSigma hdiag i j, hσ, bivariateRejectCov_zero]
    · exact (thm2_part_c HasLaw.id hSigma hdiag ht hi hj hσ
        (hcorr_alt i hi j hj hij.ne hσ).1 (hcorr_alt i hi j hj hij.ne hσ).2).le
  have hsum00_nn : 0 ≤ ∑ i ∈ H0 μ, ∑ j ∈ (H0 μ).filter (i < ·), covTest t μ Sigma i j :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      hterm00 i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  have hsum01_np : ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j ≤ 0 :=
    Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => hterm01 i hi j hj
  have hsum11_nn : 0 ≤ ∑ i ∈ H1 μ, ∑ j ∈ (H1 μ).filter (i < ·), covTest t μ Sigma i j :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      hterm11 i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  obtain ⟨a, b, hab, hσab⟩ := hnonzero
  have hsymm : Sigma b a = Sigma a b := by simpa using hSigma.isHermitian.apply a b
  rw [V2_def]
  have hflt : ∀ (S : Finset (Fin p)),
      (∑ i ∈ S, ∑ j ∈ S, if i < j then covTest t μ Sigma i j else 0) =
        ∑ i ∈ S, ∑ j ∈ S.filter (i < ·), covTest t μ Sigma i j := fun S => by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  rw [hflt (H0 μ), hflt (H1 μ)]
  have hpair_pos :
      (0 < ∑ i ∈ H0 μ, ∑ j ∈ (H0 μ).filter (i < ·), covTest t μ Sigma i j) ∨
      (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j < 0) ∨
      (0 < ∑ i ∈ H1 μ, ∑ j ∈ (H1 μ).filter (i < ·), covTest t μ Sigma i j) := by
    have hsplit : ∀ k : Fin p, k ∈ H0 μ ∨ k ∈ H1 μ := fun k => by
      by_cases hk : μ k = 0
      · left; exact (mem_H0_iff μ k).mpr hk
      · right; exact (mem_H1_iff μ k).mpr hk
    rcases hsplit a with ha0 | ha1 <;> rcases hsplit b with hb0 | hb1
    · left
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg fun j hj =>
          hterm00 i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
          ⟨a, ha0, Finset.sum_pos' (fun j hj =>
            hterm00 a ha0 j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
            ⟨b, Finset.mem_filter.mpr ⟨hb0, hlt⟩,
              thm2_part_a HasLaw.id hSigma hdiag ht ha0 hb0 hσab⟩⟩
      · refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg fun j hj =>
          hterm00 i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
          ⟨b, hb0, Finset.sum_pos' (fun j hj =>
            hterm00 b hb0 j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
            ⟨a, Finset.mem_filter.mpr ⟨ha0, hgt⟩,
              thm2_part_a HasLaw.id hSigma hdiag ht hb0 ha0 (by rwa [hsymm])⟩⟩
    · right; left
      refine Finset.sum_neg' (fun i hi => Finset.sum_nonpos fun j hj => hterm01 i hi j hj)
        ⟨a, ha0, Finset.sum_neg' (fun j hj => hterm01 a ha0 j hj)
          ⟨b, hb1, hcov01_neg a ha0 b hb1 hσab⟩⟩
    · right; left
      refine Finset.sum_neg' (fun i hi => Finset.sum_nonpos fun j hj => hterm01 i hi j hj)
        ⟨b, hb0, Finset.sum_neg' (fun j hj => hterm01 b hb0 j hj)
          ⟨a, ha1, hcov01_neg b hb0 a ha1 (by rwa [hsymm])⟩⟩
    · right; right
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg fun j hj =>
          hterm11 i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
          ⟨a, ha1, Finset.sum_pos' (fun j hj =>
            hterm11 a ha1 j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
            ⟨b, Finset.mem_filter.mpr ⟨hb1, hlt⟩,
              thm2_part_c HasLaw.id hSigma hdiag ht ha1 hb1 hσab
                (hcorr_alt a ha1 b hb1 hab hσab).1 (hcorr_alt a ha1 b hb1 hab hσab).2⟩⟩
      · have hσba : Sigma b a ≠ 0 := by rwa [hsymm]
        refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg fun j hj =>
          hterm11 i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
          ⟨b, hb1, Finset.sum_pos' (fun j hj =>
            hterm11 b hb1 j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
            ⟨a, Finset.mem_filter.mpr ⟨ha1, hgt⟩,
              thm2_part_c HasLaw.id hSigma hdiag ht hb1 ha1 hσba
                (hcorr_alt b hb1 a ha1 hab.symm hσba).1
                (hcorr_alt b hb1 a ha1 hab.symm hσba).2⟩⟩
  set s00 := ∑ i ∈ H0 μ, ∑ j ∈ (H0 μ).filter (i < ·), covTest t μ Sigma i j
  set s01 := ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j
  set s11 := ∑ i ∈ H1 μ, ∑ j ∈ (H1 μ).filter (i < ·), covTest t μ Sigma i j
  have ht1 : 0 ≤ 2 * (p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 /
      ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 * s00 := mul_nonneg hc00_pos.le hsum00_nn
  have ht2 : 0 ≤ -(2 * (p0 μ : ℝ) * (p1 μ : ℝ) * t * xiBar t μ /
      ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 * s01) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc01_pos.le hsum01_np)
  have ht3 : 0 ≤ 2 * (p0 μ : ℝ) ^ 2 * t ^ 2 /
      ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 * s11 := mul_nonneg hc11_pos.le hsum11_nn
  rcases hpair_pos with h1 | h2 | h3
  · have ht1_pos : 0 < 2 * (p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 /
        ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 * s00 := mul_pos hc00_pos h1
    linarith
  · have ht2_pos : 0 < -(2 * (p0 μ : ℝ) * (p1 μ : ℝ) * t * xiBar t μ /
        ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 * s01) :=
      neg_pos.mpr (mul_neg_of_pos_of_neg hc01_pos h2)
    linarith
  · have ht3_pos : 0 < 2 * (p0 μ : ℝ) ^ 2 * t ^ 2 /
        ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 * s11 := mul_pos hc11_pos h3
    linarith

end Theorem3

end Papers.arxiv_2207_00926

end
