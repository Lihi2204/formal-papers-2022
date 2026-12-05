module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MendelsonPajorCovariance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2204_12621.RKHSSetting

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Empirical Covariance Concentration for RKHS Importance Sampling

Formalization of Section 3 of Dolbeault, Krieg, and Ullrich (`arXiv:2204.12621v1`): the
importance sampling probability density $\rho_m$, tail normalization $\gamma_m$, feature vectors
$y_x \in \ell^2(\mathbb{I})$, covariance operator $E = \mathbb{E}(y_x y_x^*)$, the
Mendelson--Pajor concentration bound (`lemma_concentration`), and the existence of a good initial
sample of size $n = \lfloor 10000\, m \log(m + 1) \rfloor$ (`\eqref{eq_concentration}`).

## Main declarations

* `Papers.arxiv_2204_12621.rhoM`, `Papers.arxiv_2204_12621.rhoM_nonneg`,
  `Papers.arxiv_2204_12621.aestronglyMeasurable_rhoM`,
  `Papers.arxiv_2204_12621.lintegral_rhoM_eq_one`: the sampling density $\rho_m$ and its unit
  total integral without assuming $\sigma$-finiteness of $\mu$.
* `Papers.arxiv_2204_12621.gammaM`, `Papers.arxiv_2204_12621.gammaM_pos`,
  `Papers.arxiv_2204_12621.singVal_le_gammaM`,
  `Papers.arxiv_2204_12621.tsum_singVal_sq_div_gammaM_sq_le`: the tail scale $\gamma_m$ and its
  quadratic sum bound.
* `Papers.arxiv_2204_12621.rkhsSampleVec`, `Papers.arxiv_2204_12621.norm_sq_rkhsSampleVec_le`,
  `Papers.arxiv_2204_12621.nuMeasure`: the $\ell^2(\mathbb{I})$ feature vector $y_x$ bounded by
  $\|y_x\|_2^2 \le 2m$ and the induced probability measure $\nu = \rho_m \mu$.
* `Papers.arxiv_2204_12621.rkhsCovOp`, `Papers.arxiv_2204_12621.opNorm_rkhsCovOp_le_one`,
  `Papers.arxiv_2204_12621.isSelfAdjoint_rkhsCovOp`,
  `Papers.arxiv_2204_12621.inner_rkhsCovOp_eq_integral`: the diagonal covariance operator $E$
  and its weak identity $\langle u, E w\rangle = \int \langle u, y_x\rangle \langle y_x, w\rangle
  \, d\nu(x)$.
* `Papers.arxiv_2204_12621.lemma_concentration`,
  `Papers.arxiv_2204_12621.exists_good_initial_sample`: Mendelson--Pajor operator-norm tail
  concentration under $\nu^{\otimes n}$ and existence of a good sample in $D_0$.

## Source correspondence

From `main.tex` (`arXiv:2204.12621v1`, Section 3, L750--820):
* Density $\rho_m$ (L757): `rhoM`, `rhoM_nonneg`, `lintegral_rhoM_eq_one`, `nuMeasure`.
* Scale $\gamma_m$ and feature map $y_x$ (L763--779): `gammaM`, `rkhsSampleVec`,
  `norm_sq_rkhsSampleVec_le`.
* Covariance operator $E$ (L782--787): `rkhsCovOp`, `opNorm_rkhsCovOp_le_one`,
  `isSelfAdjoint_rkhsCovOp`, `inner_rkhsCovOp_eq_integral`.
*  (L794--803): `lemma_concentration`.
*  (L805--818): `exists_good_initial_sample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Tail Scale $\gamma_m$ and Sampling Density $\rho_m$ -/

section Gamma

variable (H : Type*) {D : Type*} {mD : MeasurableSpace D} (μ : Measure D)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
  (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)

/-- The tail scale $\gamma_m := \max\{\sigma_m, \sqrt{\frac{1}{m}\sum_{k \ge m} \sigma_k^2}\}$
from Section 3 (`main.tex` L769--771). -/
noncomputable def gammaM (m : ℕ) : ℝ :=
  max (rkhsSingVal H μ hmem m)
    (Real.sqrt ((m : ℝ)⁻¹ *
      ∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
        rkhsSingVal H μ hmem k.1 ^ 2))

theorem gammaM_def (m : ℕ) :
    gammaM H μ hmem m =
      max (rkhsSingVal H μ hmem m)
        (Real.sqrt ((m : ℝ)⁻¹ *
          ∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
            rkhsSingVal H μ hmem k.1 ^ 2)) := rfl

variable {H μ hmem}

theorem gammaM_nonneg (m : ℕ) : 0 ≤ gammaM H μ hmem m :=
  (rkhsSingVal_nonneg m).trans (le_max_left _ _)

theorem gammaM_pos {m : ℕ} (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    0 < gammaM H μ hmem m :=
  ((lt_rkhsEffRank_iff m).mp hmM).trans_le (le_max_left _ _)

theorem singVal_le_gammaM {m k : ℕ} (hmk : m ≤ k) :
    rkhsSingVal H μ hmem k ≤ gammaM H μ hmem m :=
  (rkhsSingVal_antitone hmk).trans (le_max_left _ _)

theorem tsum_singVal_sq_div_gammaM_sq_le {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    ∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
        rkhsSingVal H μ hmem k.1 ^ 2 / gammaM H μ hmem m ^ 2 ≤ m := by
  let S : ℝ := ∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
    rkhsSingVal H μ hmem k.1 ^ 2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hsqrt_le : Real.sqrt ((m : ℝ)⁻¹ * S) ≤ gammaM H μ hmem m := le_max_right _ _
  have hmul_le : (m : ℝ)⁻¹ * S ≤ gammaM H μ hmem m ^ 2 := by
    rw [← Real.sqrt_sq (gammaM_nonneg m)] at hsqrt_le
    exact (Real.sqrt_le_sqrt_iff (sq_nonneg _)).mp hsqrt_le
  have hS_le : S ≤ m * gammaM H μ hmem m ^ 2 := by
    calc S = m * ((m : ℝ)⁻¹ * S) := by field_simp
      _ ≤ m * gammaM H μ hmem m ^ 2 := mul_le_mul_of_nonneg_left hmul_le hm_pos.le
  have hγ_sq_pos : 0 < gammaM H μ hmem m ^ 2 := sq_pos_of_pos (gammaM_pos hmM)
  rw [tsum_div_const]
  exact (div_le_iff₀ hγ_sq_pos).mpr (by linarith)

end Gamma

section Density

private lemma inner_rightSingVec_kerFun_norm_sq {H D : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ}
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem))
    (k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) (x : D) :
    ‖⟪rkhsRightSingVec H μ hmem hcomp k.1, RKHS.kerFun H x 1⟫_ℂ‖ ^ 2 =
      rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 := by
  rw [rkhsRightSingVec_eq_smul_leftSingVec hcomp k.2, inner_smul_left, Complex.conj_ofReal,
    RKHS.inner_kerFun, RCLike.inner_apply, one_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (rkhsSingVal_nonneg k.1), RCLike.norm_conj]

private lemma summable_singVal_sq_mul_norm_sq_leftSingVec {H D : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ}
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) (x : D) :
    Summable fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
      rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 := by
  have hs := (orthonormal_rkhsRightSingVec hcomp).inner_products_summable (RKHS.kerFun H x 1)
  refine hs.congr fun k ↦ ?_
  exact inner_rightSingVec_kerFun_norm_sq hcomp k x

private lemma summable_tail_singVal_sq_mul_norm_sq {H D : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ}
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) (m : ℕ) (x : D) :
    Summable fun k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
      rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 := by
  have horth := (orthonormal_rkhsRightSingVec hcomp).comp
    (fun k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
      (⟨k.1, k.2.2⟩ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}))
    (fun _ _ h ↦ Subtype.ext (congrArg (·.1) h))
  refine (horth.inner_products_summable (RKHS.kerFun H x 1)).congr fun k ↦ ?_
  exact inner_rightSingVec_kerFun_norm_sq hcomp ⟨k.1, k.2.2⟩ x

private lemma summable_tail_singVal_sq {H D : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℂ H D ℂ] {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ}
    (htrace : rkhsFiniteTrace H μ) (m : ℕ) :
    Summable fun k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
      rkhsSingVal H μ hmem k.1 ^ 2 :=
  (summable_rkhsSingVal_sq htrace).comp_injective Subtype.val_injective

private lemma tail_singVal_sq_pos {H D : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℂ H D ℂ] {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ}
    (htrace : rkhsFiniteTrace H μ) {m : ℕ} (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    0 < ∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
      rkhsSingVal H μ hmem k.1 ^ 2 := by
  have hσm : 0 < rkhsSingVal H μ hmem m ^ 2 := sq_pos_of_pos ((lt_rkhsEffRank_iff m).mp hmM)
  exact hσm.trans_le ((summable_tail_singVal_sq htrace m).le_tsum ⟨m, le_rfl, hmM⟩
    fun _ _ ↦ sq_nonneg _)

variable (H : Type*) {D : Type*} {mD : MeasurableSpace D} (μ : Measure D)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ)

/-- The importance sampling probability density $\rho_m(x)$ from Section 3 (`main.tex` L757):
$$\rho_m(x) = \frac{1}{2}\left(\frac{1}{m}\sum_{k<m} |b_k(x)|^2 +
\frac{\sum_{k \ge m} \sigma_k^2 |b_k(x)|^2}{\sum_{k \ge m} \sigma_k^2}\right).$$ -/
noncomputable def rhoM (m : ℕ) (x : D) : ℝ :=
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let numHead : ℝ := ∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2
  let numTail : ℝ :=
    ∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
      rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2
  let denTail : ℝ :=
    ∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
      rkhsSingVal H μ hmem k.1 ^ 2
  (2 : ℝ)⁻¹ * ((m : ℝ)⁻¹ * numHead + numTail / denTail)

theorem rhoM_def (m : ℕ) (x : D) :
    rhoM H μ hmem htrace m x =
      let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
      (2 : ℝ)⁻¹ * ((m : ℝ)⁻¹ *
          (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) +
        (∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
            rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) /
          (∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
            rkhsSingVal H μ hmem k.1 ^ 2)) := rfl

variable {H μ hmem htrace}

theorem rhoM_nonneg (m : ℕ) (x : D) : 0 ≤ rhoM H μ hmem htrace m x := by
  rw [rhoM_def]
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact div_nonneg (tsum_nonneg fun _ ↦ by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- The sampling density `rhoM H μ hmem htrace m` is `AEStronglyMeasurable` with respect to
`μ`. -/
theorem aestronglyMeasurable_rhoM (m : ℕ) :
    AEStronglyMeasurable (rhoM H μ hmem htrace m) μ := by
  classical
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  have hterm : ∀ k : ℕ, AEStronglyMeasurable
      (fun x ↦ ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) μ := fun k ↦
    (hmem (rkhsLeftSingVec H μ hmem hcomp k)).aestronglyMeasurable.norm.pow 2
  have hhead : AEStronglyMeasurable
      (fun x ↦ ∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) μ := by
    simpa [Finset.sum_fn] using Finset.aestronglyMeasurable_sum (Finset.range m)
      fun k _ ↦ hterm k
  let P (k : ℕ) : Prop := m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem
  let g (k : ℕ) (x : D) : ℝ :=
    if P k then rkhsSingVal H μ hmem k ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2 else 0
  let S (N : ℕ) (x : D) : ℝ := ∑ k ∈ Finset.range N, g k x
  have hS_meas : ∀ N, AEStronglyMeasurable (S N) μ := fun N ↦ by
    have hg : ∀ k, AEStronglyMeasurable (g k) μ := fun k ↦ by
      by_cases hk : P k
      · simp only [g, hk, ↓reduceIte]
        exact (hterm k).const_mul _
      · simp only [g, hk, ↓reduceIte]
        exact aestronglyMeasurable_const
    simpa [S, Finset.sum_fn] using Finset.aestronglyMeasurable_sum (Finset.range N)
      fun k _ ↦ hg k
  have hS_lim : ∀ x : D, Tendsto (fun N ↦ S N x) atTop
      (𝓝 (∑' k : {k : ℕ // P k},
        rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2)) := by
    intro x
    have hs := summable_tail_singVal_sq_mul_norm_sq hcomp m x
    have hsub : Tendsto (fun N : ℕ ↦ (Finset.range N).subtype P) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup (fun k ↦ k.1 + 1), fun N hN k hk ↦ ?_⟩
      rw [Finset.mem_subtype, Finset.mem_range]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k.1)
        ((Finset.le_sup (f := fun j : {k : ℕ // P k} ↦ j.1 + 1) hk).trans hN)
    refine (hs.hasSum.comp hsub).congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp [S, g]
    rw [Finset.sum_subtype_eq_sum_filter (s := Finset.range N) (p := P)
      (f := fun k ↦ rkhsSingVal H μ hmem k ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2),
      Finset.sum_filter]
  have htail : AEStronglyMeasurable (fun x ↦ ∑' k : {k : ℕ // P k},
      rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hS_meas (ae_of_all μ hS_lim)
  have hfun : rhoM H μ hmem htrace m = fun x ↦ (2 : ℝ)⁻¹ * ((m : ℝ)⁻¹ *
      (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) +
      (∑' k : {k : ℕ // P k},
        rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) *
      (∑' k : {k : ℕ // P k}, rkhsSingVal H μ hmem k.1 ^ 2)⁻¹) := by
    ext x
    rw [rhoM_def]
    dsimp only [P]
    rw [div_eq_mul_inv]
  rw [hfun]
  exact ((hhead.const_mul _).add (htail.mul_const _)).const_mul _

theorem aemeasurable_rhoM (m : ℕ) : AEMeasurable (rhoM H μ hmem htrace m) μ :=
  (aestronglyMeasurable_rhoM m).aemeasurable

omit [SeparableSpace H] in
private lemma lintegral_enorm_sq_leftSingVec
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) :
    ∫⁻ x, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2 ∂μ = 1 := by
  rw [← rkhsToLpCLM_enorm_sq (H := H) (μ := μ) (hmem := hmem)
    (rkhsLeftSingVec H μ hmem hcomp k)]
  have hnorm : ‖rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k)‖ = 1 :=
    (orthonormal_rkhsToLpCLM_leftSingVec hcomp).norm_eq_one ⟨k, hk⟩
  rw [← ofReal_norm, hnorm, ENNReal.ofReal_one, one_pow]

/-- The sampling density `rhoM H μ hmem htrace m` integrates to `1` against `μ`, proved without
assuming `SigmaFinite μ`. -/
theorem lintegral_rhoM_eq_one {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    ∫⁻ x, ENNReal.ofReal (rhoM H μ hmem htrace m x) ∂μ = 1 := by
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let T := {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem}
  let denTail : ℝ := ∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2
  have hden_pos : 0 < denTail := tail_singVal_sq_pos htrace hmM
  have hterm_meas : ∀ k : ℕ, AEMeasurable
      (fun x ↦ ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2) μ := fun k ↦
    (hmem (rkhsLeftSingVec H μ hmem hcomp k)).aestronglyMeasurable.eNorm.pow_const 2
  have hhead_meas : AEMeasurable
      (fun x ↦ ∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2) μ := by
    have hsum : (fun x ↦ ∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2) =
        ∑ k ∈ Finset.range m, fun x ↦ ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2 := by
      ext x; simp
    rw [hsum]
    exact Finset.aemeasurable_sum (Finset.range m) fun k _ ↦ hterm_meas k
  have hsplit_pt (x : D) : ENNReal.ofReal (rhoM H μ hmem htrace m x) =
      (2 : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞)⁻¹ *
          (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2) +
        (ENNReal.ofReal denTail)⁻¹ *
          (∑' k : T, ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2) *
            ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ₑ ^ 2)) := by
    rw [rhoM_def]
    have hs := summable_tail_singVal_sq_mul_norm_sq hcomp m x
    have hhead_nonneg : 0 ≤ (m : ℝ)⁻¹ *
        (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have htail_nonneg : 0 ≤
        (∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2 *
          ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) / denTail :=
      div_nonneg (tsum_nonneg fun _ ↦ by positivity) hden_pos.le
    have hsum_head : ENNReal.ofReal
        (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) =
        ∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hsum_tail : ENNReal.ofReal
        (∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2 *
          ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) =
        ∑' k : T, ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2) *
          ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
      refine tsum_congr fun k ↦ ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_add hhead_nonneg htail_nonneg,
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast hm1), ENNReal.ofReal_natCast,
      hsum_head, div_eq_mul_inv, mul_comm _ denTail⁻¹, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hden_pos, hsum_tail]
  have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hden_ne0 : ENNReal.ofReal denTail ≠ 0 := (ENNReal.ofReal_pos.mpr hden_pos).ne'
  have hI1 : ∫⁻ x, ∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2 ∂μ = m := by
    rw [lintegral_finsetSum' _ fun k _ ↦ hterm_meas k]
    calc ∑ k ∈ Finset.range m, ∫⁻ x, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2 ∂μ
        = ∑ _k ∈ Finset.range m, (1 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact lintegral_enorm_sq_leftSingVec hcomp
            ((Nat.cast_lt.mpr (Finset.mem_range.mp hk)).trans hmM)
      _ = m := by simp
  have h_tail_meas : ∀ k : T, AEMeasurable (fun x ↦
      ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2) *
        ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ₑ ^ 2) μ :=
    fun k ↦ (hterm_meas k.1).const_mul (ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2))
  have hI2 : ∫⁻ x, ∑' k : T, ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2) *
        ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ₑ ^ 2 ∂μ = ENNReal.ofReal denTail := by
    rw [lintegral_tsum h_tail_meas]
    calc ∑' k : T, ∫⁻ x, ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2) *
          ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ₑ ^ 2 ∂μ
        = ∑' k : T, ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2) *
            ∫⁻ x, ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ₑ ^ 2 ∂μ := by
          refine tsum_congr fun k ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ∑' k : T, ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2) := by
          refine tsum_congr fun k ↦ by
            rw [lintegral_enorm_sq_leftSingVec hcomp k.2.2, mul_one]
      _ = ENNReal.ofReal denTail :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
            (summable_tail_singVal_sq htrace m)).symm
  calc ∫⁻ x, ENNReal.ofReal (rhoM H μ hmem htrace m x) ∂μ
      = ∫⁻ x, (2 : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞)⁻¹ *
          (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2) +
          (ENNReal.ofReal denTail)⁻¹ *
            (∑' k : T, ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2) *
              ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ₑ ^ 2)) ∂μ :=
          lintegral_congr hsplit_pt
    _ = (2 : ℝ≥0∞)⁻¹ *
          (∫⁻ x, (m : ℝ≥0∞)⁻¹ *
              (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ₑ ^ 2) ∂μ +
            ∫⁻ x, (ENNReal.ofReal denTail)⁻¹ *
              (∑' k : T, ENNReal.ofReal (rkhsSingVal H μ hmem k.1 ^ 2) *
                ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ₑ ^ 2) ∂μ) := by
          rw [lintegral_const_mul' _ _ (by norm_num),
            lintegral_add_left' (hhead_meas.const_mul _)]
    _ = (2 : ℝ≥0∞)⁻¹ *
          ((m : ℝ≥0∞)⁻¹ * m + (ENNReal.ofReal denTail)⁻¹ * ENNReal.ofReal denTail) := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm_ne0),
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hden_ne0), hI1, hI2]
    _ = 1 := by
          rw [ENNReal.inv_mul_cancel hm_ne0 hm_top,
            ENNReal.inv_mul_cancel hden_ne0 ENNReal.ofReal_ne_top]
          norm_num
          exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

theorem integrable_rhoM {m : ℕ} (hm1 : 1 ≤ m) (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    Integrable (rhoM H μ hmem htrace m) μ := by
  refine ⟨aestronglyMeasurable_rhoM m, ?_⟩
  have h_eq : (fun x ↦ ‖rhoM H μ hmem htrace m x‖ₑ) =
      fun x ↦ ENNReal.ofReal (rhoM H μ hmem htrace m x) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (rhoM_nonneg m x)]
  rw [hasFiniteIntegral_iff_eNorm, h_eq, lintegral_rhoM_eq_one hm1 hmM]
  exact ENNReal.one_lt_top

theorem integral_rhoM_eq_one {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    ∫ x, rhoM H μ hmem htrace m x ∂μ = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (rhoM_nonneg m))
    (aestronglyMeasurable_rhoM m), lintegral_rhoM_eq_one hm1 hmM, ENNReal.toReal_one]

end Density

/-! ### 2. Feature Map $y_x \in \ell^2(\mathbb{I})$ and Sampling Measure $\nu$ -/

section FeatureMapAndMeasure

variable (H : Type*) {D : Type*} {mD : MeasurableSpace D} (μ : Measure D)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ)

theorem memℓp_rkhsSampleVec {m : ℕ} (x : D) (ρ : ℝ) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    Memℓp (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
      if k.1 < m then ((Real.sqrt ρ)⁻¹ : ℂ) * rkhsLeftSingVec H μ hmem hcomp k.1 x
      else ((Real.sqrt ρ)⁻¹ * (gammaM H μ hmem m)⁻¹ * rkhsSingVal H μ hmem k.1 : ℂ) *
        rkhsLeftSingVec H μ hmem hcomp k.1 x) 2 := by
  classical
  dsimp only
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let II := {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}
  let c : ℝ := (Real.sqrt ρ)⁻¹ ^ 2 * (gammaM H μ hmem m)⁻¹ ^ 2
  have htail : Summable fun k : II ↦
      c * (rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) :=
    (summable_singVal_sq_mul_norm_sq_leftSingVec hcomp x).mul_left c
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.congr_cofinite htail ?_
  have hfin : {k : II | k.1 < m}.Finite :=
    ((Set.finite_lt_nat m).preimage Subtype.val_injective.injOn)
  refine hfin.eventually_cofinite_notMem.mono fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq] at hk
  dsimp only
  rw [ite_eq_right hk, norm_mul, mul_pow, norm_mul, norm_mul, mul_pow, mul_pow,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  dsimp [c]
  ring

/-- The $\ell^2(\mathbb{I})$ feature vector $y_x$ from Section 3 (`main.tex` L763--766), set to `0`
when $\rho_m(x) = 0$. -/
noncomputable def rkhsSampleVec (m : ℕ) (x : D) :
    lp (fun _ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦ ℂ) 2 :=
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let ρ := rhoM H μ hmem htrace m x
  if 0 < ρ then
    ⟨fun k ↦
      if k.1 < m then ((Real.sqrt ρ)⁻¹ : ℂ) * rkhsLeftSingVec H μ hmem hcomp k.1 x
      else ((Real.sqrt ρ)⁻¹ * (gammaM H μ hmem m)⁻¹ * rkhsSingVal H μ hmem k.1 : ℂ) *
        rkhsLeftSingVec H μ hmem hcomp k.1 x,
     memℓp_rkhsSampleVec H μ hmem htrace x ρ⟩
  else 0

/-- The importance sampling probability measure $\nu = \rho_m \, \mu$ on `D`. -/
noncomputable def nuMeasure (m : ℕ) : Measure D :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (rhoM H μ hmem htrace m x))

theorem nuMeasure_def (m : ℕ) :
    nuMeasure H μ hmem htrace m =
      μ.withDensity (fun x ↦ ENNReal.ofReal (rhoM H μ hmem htrace m x)) := rfl

variable {H μ hmem htrace}

@[simp]
theorem rkhsSampleVec_apply (m : ℕ) (x : D)
    (k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) :
    rkhsSampleVec H μ hmem htrace m x k =
      if 0 < rhoM H μ hmem htrace m x then
        if k.1 < m then
          ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ : ℂ) *
            rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1 x
        else
          ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ * (gammaM H μ hmem m)⁻¹ *
              rkhsSingVal H μ hmem k.1 : ℂ) *
            rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1 x
      else 0 := by
  dsimp only [rkhsSampleVec]
  split_ifs with hρ hkm
  · change (if k.1 < m then _ else _) = _; rw [ite_eq_left hkm]
  · change (if k.1 < m then _ else _) = _; rw [ite_eq_right hkm]
  · rfl

theorem rkhsSampleVec_apply_of_lt {m : ℕ} {x : D}
    (hx : 0 < rhoM H μ hmem htrace m x)
    {k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}} (hk : k.1 < m) :
    rkhsSampleVec H μ hmem htrace m x k =
      ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ : ℂ) *
        rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1 x := by
  rw [rkhsSampleVec_apply, ite_eq_left hx, ite_eq_left hk]

theorem rkhsSampleVec_apply_of_le {m : ℕ} {x : D}
    (hx : 0 < rhoM H μ hmem htrace m x)
    {k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}} (hk : m ≤ k.1) :
    rkhsSampleVec H μ hmem htrace m x k =
      ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ * (gammaM H μ hmem m)⁻¹ *
          rkhsSingVal H μ hmem k.1 : ℂ) *
        rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1 x := by
  rw [rkhsSampleVec_apply, ite_eq_left hx, ite_eq_right (not_lt.mpr hk)]

theorem rkhsSampleVec_eq_zero_of_rhoM_eq_zero {m : ℕ} {x : D}
    (hx : rhoM H μ hmem htrace m x = 0) :
    rkhsSampleVec H μ hmem htrace m x = 0 := by
  ext k
  rw [rkhsSampleVec_apply, hx, ite_eq_right (lt_irrefl (0 : ℝ)), lp.coeFn_zero, Pi.zero_apply]

/-- Uniform $\ell^2$ norm-squared bound $\|y_x\|_2^2 \le 2m$ for all `x : D` (`main.tex` L778). -/
theorem norm_sq_rkhsSampleVec_le {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) (x : D) :
    ‖rkhsSampleVec H μ hmem htrace m x‖ ^ 2 ≤ 2 * m := by
  classical
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let II := {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}
  let T := {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem}
  by_cases hx : 0 < rhoM H μ hmem htrace m x
  swap
  · have hy0 : rkhsSampleVec H μ hmem htrace m x = 0 :=
      rkhsSampleVec_eq_zero_of_rhoM_eq_zero
        (le_antisymm (not_lt.mp hx) (rhoM_nonneg m x))
    rw [hy0, norm_zero, zero_pow two_ne_zero]
    positivity
  have hnorm_hasSum : HasSum (fun k : II ↦ ‖rkhsSampleVec H μ hmem htrace m x k‖ ^ 2)
      (‖rkhsSampleVec H μ hmem htrace m x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) (rkhsSampleVec H μ hmem htrace m x)
  let ρ := rhoM H μ hmem htrace m x
  let fHead (k : II) : ℝ :=
    if k.1 < m then ρ⁻¹ * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 else 0
  let fTail (k : II) : ℝ :=
    if m ≤ k.1 then
      ρ⁻¹ * (gammaM H μ hmem m ^ 2)⁻¹ *
        (rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2)
    else 0
  have hHead_sum : HasSum fHead
      (ρ⁻¹ * ∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) := by
    let eH : Fin m ≃ {k : II // k.1 < m} :=
      ⟨fun k ↦ ⟨⟨k.1, (Nat.cast_lt.mpr k.2).trans hmM⟩, k.2⟩,
       fun k ↦ ⟨k.1.1, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hfin0 : HasSum (fun k : Fin m ↦
        ρ⁻¹ * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2)
        (ρ⁻¹ * ∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      exact hasSum_fintype _
    have hfin : HasSum (fun k : {k : II // k.1 < m} ↦
        ρ⁻¹ * ‖rkhsLeftSingVec H μ hmem hcomp k.1.1 x‖ ^ 2)
        (ρ⁻¹ * ∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) :=
      (eH.hasSum_iff (f := fun k : {k : II // k.1 < m} ↦
        ρ⁻¹ * ‖rkhsLeftSingVec H μ hmem hcomp k.1.1 x‖ ^ 2)).mp hfin0
    have hinj : Function.Injective (fun k : {k : II // k.1 < m} ↦ k.1) :=
      Subtype.val_injective
    refine (Function.Injective.hasSum_iff hinj (fun k hk ↦ ?_)).mp ?_
    · have hnot : ¬k.1 < m := fun h ↦ hk ⟨⟨k, h⟩, rfl⟩
      simp [fHead, hnot]
    · exact hfin.congr_fun fun k ↦ by simp [fHead, k.2]
  have hTail_sum : HasSum fTail
      (ρ⁻¹ * (gammaM H μ hmem m ^ 2)⁻¹ *
        ∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2 *
          ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) := by
    let emb : T → II := fun k ↦ ⟨k.1, k.2.2⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
    have hs : HasSum (fun k : T ↦ ρ⁻¹ * (gammaM H μ hmem m ^ 2)⁻¹ *
          (rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2))
        (ρ⁻¹ * (gammaM H μ hmem m ^ 2)⁻¹ *
          ∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2 *
            ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) := by
      rw [← tsum_mul_left]
      exact ((summable_tail_singVal_sq_mul_norm_sq hcomp m x).mul_left _).hasSum
    refine (Function.Injective.hasSum_iff hemb (fun k hk ↦ ?_)).mp ?_
    · have hnot : ¬m ≤ k.1 := fun h ↦ hk ⟨⟨k.1, h, k.2⟩, rfl⟩
      simp [fTail, hnot]
    · exact hs.congr_fun fun k ↦ by simp [fTail, emb, k.2.1]
  have hsqrt_inv_sq : (Real.sqrt ρ)⁻¹ ^ 2 = ρ⁻¹ := by
    have h0 : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hx.le
    calc (Real.sqrt ρ)⁻¹ ^ 2 = (Real.sqrt ρ ^ 2)⁻¹ := by
          field_simp [h0]
      _ = ρ⁻¹ := by rw [hsq]
  have hsum_eq : (fun k : II ↦ ‖rkhsSampleVec H μ hmem htrace m x k‖ ^ 2) =
      fun k ↦ fHead k + fTail k := by
    ext k
    by_cases hkm : k.1 < m
    · rw [rkhsSampleVec_apply_of_lt hx hkm]
      simp only [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
      rw [hsqrt_inv_sq]
      simp [fHead, fTail, hkm, not_le.mpr hkm]
    · have hmk : m ≤ k.1 := not_lt.mp hkm
      rw [rkhsSampleVec_apply_of_le hx hmk]
      simp only [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (gammaM_nonneg _),
        Real.norm_of_nonneg (rkhsSingVal_nonneg _), mul_pow]
      rw [hsqrt_inv_sq]
      simp only [fHead, fTail, hkm, ↓reduceIte, hmk, zero_add]
      field_simp
  have hnorm_eq : ‖rkhsSampleVec H μ hmem htrace m x‖ ^ 2 =
      ρ⁻¹ * ((∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) +
        (gammaM H μ hmem m ^ 2)⁻¹ *
          ∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2 *
            ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) := by
    have hadd := hHead_sum.add hTail_sum
    simp_rw [← hsum_eq] at hadd
    rw [hnorm_hasSum.unique hadd, mul_add, mul_assoc]
  rw [hnorm_eq]
  let denTail : ℝ := ∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2
  have hden_pos : 0 < denTail := tail_singVal_sq_pos htrace hmM
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hγ_le : (gammaM H μ hmem m ^ 2)⁻¹ ≤ (m : ℝ) * denTail⁻¹ := by
    have hsqrt : Real.sqrt ((m : ℝ)⁻¹ * denTail) ≤ gammaM H μ hmem m := le_max_right _ _
    rw [← Real.sqrt_sq (gammaM_nonneg m)] at hsqrt
    have hsq : (m : ℝ)⁻¹ * denTail ≤ gammaM H μ hmem m ^ 2 :=
      (Real.sqrt_le_sqrt_iff (sq_nonneg _)).mp hsqrt
    have hpos_lhs : 0 < (m : ℝ)⁻¹ * denTail := mul_pos (inv_pos.mpr hm_pos) hden_pos
    calc (gammaM H μ hmem m ^ 2)⁻¹
        ≤ ((m : ℝ)⁻¹ * denTail)⁻¹ := inv_anti₀ hpos_lhs hsq
      _ = (m : ℝ) * denTail⁻¹ := by rw [mul_inv, inv_inv]
  have htail_nonneg : 0 ≤ ∑' k : T,
      rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have hinner_le :
      (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) +
        (gammaM H μ hmem m ^ 2)⁻¹ *
          ∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2 *
            ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 ≤
      2 * (m : ℝ) * ρ := by
    have hstep := mul_le_mul_of_nonneg_right hγ_le htail_nonneg
    have hρ_def : ρ = (2 : ℝ)⁻¹ * ((m : ℝ)⁻¹ *
        (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) +
        (∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2 *
          ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2) / denTail) := rhoM_def _ _ _ _ m x
    have h2mρ : 2 * (m : ℝ) * ρ =
        (∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) +
          (m : ℝ) * denTail⁻¹ *
            ∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2 *
              ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 := by
      rw [hρ_def, div_eq_mul_inv]
      field_simp
    linarith
  calc ρ⁻¹ * ((∑ k ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp k x‖ ^ 2) +
          (gammaM H μ hmem m ^ 2)⁻¹ *
            ∑' k : T, rkhsSingVal H μ hmem k.1 ^ 2 *
              ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2)
      ≤ ρ⁻¹ * (2 * (m : ℝ) * ρ) := mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr hx.le)
    _ = 2 * (m : ℝ) := by field_simp [hx.ne']; exact div_self hx.ne'

theorem isProbabilityMeasure_nuMeasure {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    IsProbabilityMeasure (nuMeasure H μ hmem htrace m) := by
  refine ⟨?_⟩
  rw [nuMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_rhoM_eq_one hm1 hmM

theorem nuMeasure_absolutelyContinuous (m : ℕ) :
    nuMeasure H μ hmem htrace m ≪ μ :=
  withDensity_absolutelyContinuous _ _

theorem nuMeasure_compl_rkhsNullExcised_eq_zero (m : ℕ) :
    nuMeasure H μ hmem htrace m (rkhsNullExcised H μ hmem)ᶜ = 0 :=
  nuMeasure_absolutelyContinuous m measure_compl_rkhsNullExcised

theorem ae_mem_rkhsNullExcised_nuMeasure (m : ℕ) :
    ∀ᵐ x ∂nuMeasure H μ hmem htrace m, x ∈ rkhsNullExcised H μ hmem :=
  ae_iff.mpr (nuMeasure_compl_rkhsNullExcised_eq_zero m)

theorem ae_rhoM_pos_nuMeasure (m : ℕ) :
    ∀ᵐ x ∂nuMeasure H μ hmem htrace m, 0 < rhoM H μ hmem htrace m x := by
  rw [nuMeasure_def, ae_withDensity_iff' (aemeasurable_rhoM m).ennreal_ofReal]
  refine ae_of_all μ fun x hx ↦ ?_
  simpa [ENNReal.ofReal_ne_zero_iff] using hx

/-- The feature map `rkhsSampleVec H μ hmem htrace m` is `AEStronglyMeasurable` with respect to
`μ`. -/
theorem aestronglyMeasurable_rkhsSampleVec (m : ℕ) :
    AEStronglyMeasurable (rkhsSampleVec H μ hmem htrace m) μ := by
  classical
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let II := {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}
  have hsqrt_inv : AEStronglyMeasurable
      (fun x ↦ ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ : ℂ)) μ :=
    ((Complex.continuous_ofReal.measurable.comp
      Real.continuous_sqrt.measurable).comp_aemeasurable
      (aemeasurable_rhoM m)).inv.aestronglyMeasurable
  have hcoord : ∀ k : II, AEStronglyMeasurable
      (fun x ↦ rkhsSampleVec H μ hmem htrace m x k) μ := fun k ↦ by
    have h_eq : (fun x ↦ rkhsSampleVec H μ hmem htrace m x k) = fun x ↦
        if k.1 < m then
          ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ : ℂ) *
            rkhsLeftSingVec H μ hmem hcomp k.1 x
        else
          ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ : ℂ) *
            (((gammaM H μ hmem m)⁻¹ * rkhsSingVal H μ hmem k.1 : ℝ) : ℂ) *
            rkhsLeftSingVec H μ hmem hcomp k.1 x := by
      ext x
      rw [rkhsSampleVec_apply]
      by_cases hρ : 0 < rhoM H μ hmem htrace m x
      · rw [ite_eq_left hρ]
        split_ifs
        · rfl
        · push_cast; ring
      · have hρ0 : rhoM H μ hmem htrace m x = 0 :=
          le_antisymm (not_lt.mp hρ) (rhoM_nonneg m x)
        rw [ite_eq_right hρ]
        split_ifs <;> simp [hρ0]
    rw [h_eq]
    have hb : AEStronglyMeasurable (fun x ↦ rkhsLeftSingVec H μ hmem hcomp k.1 x) μ :=
      (hmem (rkhsLeftSingVec H μ hmem hcomp k.1)).aestronglyMeasurable
    split_ifs
    · exact hsqrt_inv.mul hb
    · exact (hsqrt_inv.mul_const _).mul hb
  let g (k : ℕ) (x : D) : lp (fun _ : II ↦ ℂ) 2 :=
    if hk : (k : ℕ∞) < rkhsEffRank H μ hmem then
      lp.single 2 ⟨k, hk⟩ (rkhsSampleVec H μ hmem htrace m x ⟨k, hk⟩)
    else 0
  let S (N : ℕ) (x : D) : lp (fun _ : II ↦ ℂ) 2 := ∑ k ∈ Finset.range N, g k x
  have hS_meas : ∀ N, AEStronglyMeasurable (S N) μ := fun N ↦ by
    have hg : ∀ k, AEStronglyMeasurable (g k) μ := fun k ↦ by
      by_cases hk : (k : ℕ∞) < rkhsEffRank H μ hmem
      · simp only [g, hk, ↓reduceDIte]
        exact (lp.isometry_single (E := fun _ : II ↦ ℂ) (p := 2) ⟨k, hk⟩).continuous
          |>.comp_aestronglyMeasurable (hcoord ⟨k, hk⟩)
      · simp only [g, hk, ↓reduceDIte]
        exact aestronglyMeasurable_const
    simpa [S, Finset.sum_fn] using Finset.aestronglyMeasurable_sum (Finset.range N)
      fun k _ ↦ hg k
  have hS_lim : ∀ x : D, Tendsto (fun N ↦ S N x) atTop
      (𝓝 (rkhsSampleVec H μ hmem htrace m x)) := by
    intro x
    have hs := lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top
      (rkhsSampleVec H μ hmem htrace m x)
    have hsub : Tendsto (fun N : ℕ ↦
        (Finset.range N).subtype (fun k : ℕ ↦ (k : ℕ∞) < rkhsEffRank H μ hmem)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup (fun k ↦ k.1 + 1), fun N hN k hk ↦ ?_⟩
      rw [Finset.mem_subtype, Finset.mem_range]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k.1)
        ((Finset.le_sup (f := fun j : II ↦ j.1 + 1) hk).trans hN)
    refine (hs.comp hsub).congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp [S]
    have hrhs : ∑ k ∈ Finset.range N, g k x =
        ∑ k ∈ (Finset.range N).filter (fun k : ℕ ↦ (k : ℕ∞) < rkhsEffRank H μ hmem),
          g k x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : (k : ℕ∞) < rkhsEffRank H μ hmem
      · rw [ite_eq_left hk]
      · dsimp only [g]; rw [ite_eq_right hk, dite_eq_right hk]
    rw [hrhs]
    refine Finset.sum_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ?_) (fun k _ ↦ by simp [g, k.2])
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_subtype.mp hk, k.2⟩
    · rw [Finset.mem_filter] at hb
      exact ⟨⟨b, hb.2⟩, Finset.mem_subtype.mpr hb.1, rfl⟩
  exact aestronglyMeasurable_of_tendsto_ae atTop hS_meas (ae_of_all μ hS_lim)

theorem aestronglyMeasurable_rkhsSampleVec_nuMeasure (m : ℕ) :
    AEStronglyMeasurable (rkhsSampleVec H μ hmem htrace m) (nuMeasure H μ hmem htrace m) :=
  (aestronglyMeasurable_rkhsSampleVec m).mono_ac (nuMeasure_absolutelyContinuous m)

theorem ae_norm_sq_rkhsSampleVec_le {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    ∀ᵐ x ∂nuMeasure H μ hmem htrace m, ‖rkhsSampleVec H μ hmem htrace m x‖ ^ 2 ≤ 2 * m :=
  ae_of_all _ (norm_sq_rkhsSampleVec_le hm1 hmM)

end FeatureMapAndMeasure

/-! ### 3. Covariance Operator $E = \mathbb{E}(y_x y_x^*)$ -/

section CovarianceOperator

variable (H : Type*) {D : Type*} {mD : MeasurableSpace D} (μ : Measure D)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
  (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)

theorem rkhsCovDiag_nonneg_le_one (m : ℕ)
    (k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) :
    let d : ℝ := if k.1 < m then 1 else (rkhsSingVal H μ hmem k.1 / gammaM H μ hmem m) ^ 2
    0 ≤ d ∧ d ≤ 1 := by
  dsimp only
  split_ifs with hk
  · exact ⟨zero_le_one, le_rfl⟩
  · have hmk : m ≤ k.1 := not_lt.mp hk
    have hmM : (m : ℕ∞) < rkhsEffRank H μ hmem :=
      lt_of_le_of_lt (Nat.cast_le.mpr hmk) k.2
    have hγ_pos : 0 < gammaM H μ hmem m := gammaM_pos hmM
    have hle : rkhsSingVal H μ hmem k.1 ≤ gammaM H μ hmem m := singVal_le_gammaM hmk
    have hdiv_nonneg : 0 ≤ rkhsSingVal H μ hmem k.1 / gammaM H μ hmem m :=
      div_nonneg (rkhsSingVal_nonneg k.1) hγ_pos.le
    have hdiv_le : rkhsSingVal H μ hmem k.1 / gammaM H μ hmem m ≤ 1 :=
      (div_le_one hγ_pos).mpr hle
    exact ⟨sq_nonneg _, pow_le_one₀ hdiv_nonneg hdiv_le⟩

/-- The expected covariance operator $E = \mathrm{diag}(1, \dots, 1, \sigma_m^2/\gamma_m^2,
\dots)$ on $\ell^2(\mathbb{I})$ (`main.tex` L782--787). -/
noncomputable def rkhsCovOp (m : ℕ) :
    lp (fun _ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦ ℂ) 2 :=
  let d (k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) : ℂ :=
    ((if k.1 < m then (1 : ℝ) else (rkhsSingVal H μ hmem k.1 / gammaM H μ hmem m) ^ 2 : ℝ) : ℂ)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ d k * u k, u.2.norm.mono fun k ↦ by
        have h := rkhsCovDiag_nonneg_le_one H μ hmem m k
        have hdk : ‖d k‖ ≤ 1 := by
          simpa [d, Complex.norm_real, Real.norm_of_nonneg h.1] using h.2
        simpa [norm_mul] using mul_le_mul_of_nonneg_right hdk (norm_nonneg (u k))⟩
      map_add' := fun u v ↦ lp.ext (funext fun k ↦ by
        change d k * (u k + v k) = d k * u k + d k * v k
        exact mul_add _ _ _)
      map_smul' := fun c u ↦ lp.ext (funext fun k ↦ by
        change d k * (c * u k) = c * (d k * u k)
        ring) }
    1
    fun u ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg u) fun s ↦ ?_
      have hle : ∑ k ∈ s, ‖d k * u k‖ ^ (2 : ℝ≥0∞).toReal ≤
          ∑ k ∈ s, ‖u k‖ ^ (2 : ℝ≥0∞).toReal := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h := rkhsCovDiag_nonneg_le_one H μ hmem m k
        have hdk : ‖d k‖ ≤ 1 := by
          simpa [d, Complex.norm_real, Real.norm_of_nonneg h.1] using h.2
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
        have hnorm : ‖d k * u k‖ ≤ ‖u k‖ := by
          simpa [norm_mul] using mul_le_mul_of_nonneg_right hdk (norm_nonneg (u k))
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      exact hle.trans (lp.sum_rpow_le_norm_rpow (by norm_num) u s)

variable {H μ hmem}

@[simp]
theorem rkhsCovOp_apply (m : ℕ)
    (u : lp (fun _ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦ ℂ) 2)
    (k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) :
    rkhsCovOp H μ hmem m u k =
      ((if k.1 < m then (1 : ℝ) else (rkhsSingVal H μ hmem k.1 / gammaM H μ hmem m) ^ 2 : ℝ) : ℂ) *
        u k := rfl

theorem rkhsCovOp_apply_of_lt {m : ℕ}
    (u : lp (fun _ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦ ℂ) 2)
    {k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}} (hk : k.1 < m) :
    rkhsCovOp H μ hmem m u k = u k := by
  rw [rkhsCovOp_apply, ite_eq_left hk, Complex.ofReal_one, one_mul]

theorem rkhsCovOp_apply_of_le {m : ℕ}
    (u : lp (fun _ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦ ℂ) 2)
    {k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}} (hk : m ≤ k.1) :
    rkhsCovOp H μ hmem m u k =
      (((rkhsSingVal H μ hmem k.1 / gammaM H μ hmem m) ^ 2 : ℝ) : ℂ) * u k := by
  rw [rkhsCovOp_apply, ite_eq_right (not_lt.mpr hk)]

theorem opNorm_rkhsCovOp_le_one (m : ℕ) : ‖rkhsCovOp H μ hmem m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg u) fun s ↦ ?_
  have hle : ∑ k ∈ s, ‖rkhsCovOp H μ hmem m u k‖ ^ (2 : ℝ≥0∞).toReal ≤
      ∑ k ∈ s, ‖u k‖ ^ (2 : ℝ≥0∞).toReal := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [rkhsCovOp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
    have h := rkhsCovDiag_nonneg_le_one H μ hmem m k
    have hdk : ‖((if k.1 < m then (1 : ℝ)
        else (rkhsSingVal H μ hmem k.1 / gammaM H μ hmem m) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg h.1] using h.2
    have hnorm : ‖((if k.1 < m then (1 : ℝ)
        else (rkhsSingVal H μ hmem k.1 / gammaM H μ hmem m) ^ 2 : ℝ) : ℂ) * u k‖ ≤ ‖u k‖ := by
      simpa [norm_mul] using mul_le_mul_of_nonneg_right hdk (norm_nonneg (u k))
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact hle.trans (lp.sum_rpow_le_norm_rpow (by norm_num) u s)

theorem opNorm_rkhsCovOp_eq_one {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) : ‖rkhsCovOp H μ hmem m‖ = 1 := by
  classical
  refine le_antisymm (opNorm_rkhsCovOp_le_one m) ?_
  let k₀ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} :=
    ⟨0, lt_of_le_of_lt (Nat.cast_le.mpr (Nat.zero_le m)) hmM⟩
  let e₀ := lp.single (E := fun _ ↦ ℂ) 2 k₀ (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  have he₀_fix : rkhsCovOp H μ hmem m e₀ = e₀ := by
    ext k
    rw [rkhsCovOp_apply]
    by_cases hk : k = k₀
    · subst hk
      have hk₀ : k₀.1 < m := by simp [k₀]; omega
      rw [ite_eq_left hk₀, Complex.ofReal_one, one_mul]
    · simp [e₀, lp.single_apply, Pi.single_eq_of_ne hk]
  simpa [he₀_fix, he₀_norm] using (rkhsCovOp H μ hmem m).le_opNorm e₀

theorem isSelfAdjoint_rkhsCovOp (m : ℕ) : IsSelfAdjoint (rkhsCovOp H μ hmem m) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u w
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, rkhsCovOp_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  ring

private lemma leftSingVec_eq_zero_of_rhoM_eq_zero [SeparableSpace H]
    (htrace : rkhsFiniteTrace H μ) {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) {x : D}
    (hρ : rhoM H μ hmem htrace m x = 0)
    (k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) :
    rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1 x = 0 := by
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let T := {j : ℕ // m ≤ j ∧ (j : ℕ∞) < rkhsEffRank H μ hmem}
  let head : ℝ := ∑ j ∈ Finset.range m, ‖rkhsLeftSingVec H μ hmem hcomp j x‖ ^ 2
  let numTail : ℝ := ∑' j : T,
    rkhsSingVal H μ hmem j.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp j.1 x‖ ^ 2
  let denTail : ℝ := ∑' j : T, rkhsSingVal H μ hmem j.1 ^ 2
  have hden_pos : 0 < denTail := tail_singVal_sq_pos htrace hmM
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hhead_nonneg : 0 ≤ (m : ℝ)⁻¹ * head :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htail_nonneg : 0 ≤ numTail / denTail :=
    div_nonneg (tsum_nonneg fun _ ↦ by positivity) hden_pos.le
  rw [rhoM_def] at hρ
  have hsum0 : (m : ℝ)⁻¹ * head + numTail / denTail = 0 := by linarith
  have hhead0 : (m : ℝ)⁻¹ * head = 0 :=
    le_antisymm (by linarith) hhead_nonneg
  have htail0 : numTail / denTail = 0 :=
    le_antisymm (by linarith) htail_nonneg
  by_cases hkm : k.1 < m
  · have hhead_zero : head = 0 := (mul_eq_zero.mp hhead0).resolve_left (inv_ne_zero hm_pos.ne')
    have hmem_range : k.1 ∈ Finset.range m := Finset.mem_range.mpr hkm
    have hsq0 : ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hhead_zero k.1 hmem_range
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · have hmk : m ≤ k.1 := not_lt.mp hkm
    have hnum0 : numTail = 0 := (div_eq_zero_iff.mp htail0).resolve_right hden_pos.ne'
    have hs := summable_tail_singVal_sq_mul_norm_sq hcomp m x
    have hterm_le : rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 ≤
        numTail :=
      hs.le_tsum ⟨k.1, hmk, k.2⟩ fun _ _ ↦ by positivity
    have hterm0 : rkhsSingVal H μ hmem k.1 ^ 2 *
        ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 = 0 :=
      le_antisymm (hterm_le.trans_eq hnum0) (by positivity)
    have hσ_pos : 0 < rkhsSingVal H μ hmem k.1 ^ 2 :=
      sq_pos_of_pos ((lt_rkhsEffRank_iff k.1).mp k.2)
    have hsq0 : ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left hσ_pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma integral_rkhsSampleVec_coord_mul_conj [SeparableSpace H]
    (htrace : rkhsFiniteTrace H μ) {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem)
    (i j : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) :
    ∫ x, rkhsSampleVec H μ hmem htrace m x i * star (rkhsSampleVec H μ hmem htrace m x j)
        ∂nuMeasure H μ hmem htrace m =
      if j = i then
        ((if i.1 < m then (1 : ℝ)
          else (rkhsSingVal H μ hmem i.1 / gammaM H μ hmem m) ^ 2 : ℝ) : ℂ)
      else 0 := by
  classical
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let c (k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) : ℝ :=
    if k.1 < m then 1 else rkhsSingVal H μ hmem k.1 / gammaM H μ hmem m
  have hpt : ∀ x : D,
      ((ENNReal.ofReal (rhoM H μ hmem htrace m x)).toReal •
          (rkhsSampleVec H μ hmem htrace m x i * star (rkhsSampleVec H μ hmem htrace m x j))) =
        ((c i * c j : ℝ) : ℂ) *
          (star (rkhsLeftSingVec H μ hmem hcomp j.1 x) *
            rkhsLeftSingVec H μ hmem hcomp i.1 x) := by
    intro x
    rw [ENNReal.toReal_ofReal (rhoM_nonneg m x), Complex.real_smul]
    by_cases hρ : 0 < rhoM H μ hmem htrace m x
    · have hi_eq : rkhsSampleVec H μ hmem htrace m x i =
          ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ * c i : ℂ) *
            rkhsLeftSingVec H μ hmem hcomp i.1 x := by
        rw [rkhsSampleVec_apply, ite_eq_left hρ]
        dsimp [c]
        split_ifs <;> push_cast <;> ring
      have hj_eq : rkhsSampleVec H μ hmem htrace m x j =
          ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ * c j : ℂ) *
            rkhsLeftSingVec H μ hmem hcomp j.1 x := by
        rw [rkhsSampleVec_apply, ite_eq_left hρ]
        dsimp [c]
        split_ifs <;> push_cast <;> ring
      rw [hi_eq, hj_eq, star_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.star_def,
        Complex.conj_ofReal]
      have hρ_sqrt : (rhoM H μ hmem htrace m x : ℂ) *
          ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ : ℂ) *
          ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ : ℂ) = 1 := by
        norm_cast
        rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hρ.le, mul_inv_cancel₀ hρ.ne']
      calc (rhoM H μ hmem htrace m x : ℂ) *
            ((((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ * c i : ℝ) : ℂ) *
              rkhsLeftSingVec H μ hmem hcomp i.1 x *
              (star (rkhsLeftSingVec H μ hmem hcomp j.1 x) *
                (((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ * c j : ℝ) : ℂ)))
          = ((rhoM H μ hmem htrace m x : ℂ) *
              ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ : ℂ) *
              ((Real.sqrt (rhoM H μ hmem htrace m x))⁻¹ : ℂ)) *
            ((c i * c j : ℝ) : ℂ) *
            (star (rkhsLeftSingVec H μ hmem hcomp j.1 x) *
              rkhsLeftSingVec H μ hmem hcomp i.1 x) := by push_cast; ring
        _ = ((c i * c j : ℝ) : ℂ) *
              (star (rkhsLeftSingVec H μ hmem hcomp j.1 x) *
                rkhsLeftSingVec H μ hmem hcomp i.1 x) := by rw [hρ_sqrt, one_mul]
    · have hρ0 : rhoM H μ hmem htrace m x = 0 :=
        le_antisymm (not_lt.mp hρ) (rhoM_nonneg m x)
      have hi0 := leftSingVec_eq_zero_of_rhoM_eq_zero htrace hm1 hmM hρ0 i
      simp [hρ0, hi0]
  rw [nuMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_rhoM m).ennreal_ofReal (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [hpt]
  rw [integral_const_mul, ← rkhsToLpCLM_inner (hmem := hmem)]
  have horth := orthonormal_rkhsToLpCLM_leftSingVec hcomp
  by_cases hji : j = i
  · subst hji
    have hn : ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp j.1),
        rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp j.1)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, horth.norm_eq_one j]; simp
    rw [ite_eq_left rfl, hn, mul_one]
    dsimp [c]
    split_ifs <;> simp [sq]
  · rw [ite_eq_right hji, horth.inner_eq_zero hji, mul_zero]

private lemma integral_inner_rkhsSampleVec_finset [SeparableSpace H]
    (htrace : rkhsFiniteTrace H μ) {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem)
    (s t : Finset {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem})
    (u w : lp (fun _ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦ ℂ) 2) :
    let u_s := ∑ i ∈ s, lp.single 2 i (u i)
    let w_t := ∑ j ∈ t, lp.single 2 j (w j)
    ⟪u_s, rkhsCovOp H μ hmem m w_t⟫_ℂ =
      ∫ x, ⟪u_s, rkhsSampleVec H μ hmem htrace m x⟫_ℂ *
          ⟪rkhsSampleVec H μ hmem htrace m x, w_t⟫_ℂ
        ∂nuMeasure H μ hmem htrace m := by
  classical
  let II := {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}
  let ν := nuMeasure H μ hmem htrace m
  let y := rkhsSampleVec H μ hmem htrace m
  have hPν : IsProbabilityMeasure ν := isProbabilityMeasure_nuMeasure hm1 hmM
  have hy_meas : AEStronglyMeasurable y ν := aestronglyMeasurable_rkhsSampleVec_nuMeasure m
  have hint_pair : ∀ i j : II,
      Integrable (fun x ↦ y x i * star (y x j)) ν := by
    intro i j
    have hyi : AEStronglyMeasurable (fun x ↦ y x i) ν :=
      (lp.evalCLM ℂ (fun _ : II ↦ ℂ) 2 i).continuous.comp_aestronglyMeasurable hy_meas
    have hyj : AEStronglyMeasurable (fun x ↦ star (y x j)) ν :=
      continuous_star.comp_aestronglyMeasurable
        ((lp.evalCLM ℂ (fun _ : II ↦ ℂ) 2 j).continuous.comp_aestronglyMeasurable hy_meas)
    refine Integrable.of_bound (hyi.mul hyj) (2 * (m : ℝ)) (ae_of_all ν fun x ↦ ?_)
    have hi_le : ‖y x i‖ ≤ ‖y x‖ := lp.norm_apply_le_norm (by norm_num) (y x) i
    have hj_le : ‖y x j‖ ≤ ‖y x‖ := lp.norm_apply_le_norm (by norm_num) (y x) j
    calc ‖y x i * star (y x j)‖
        = ‖y x i‖ * ‖y x j‖ := by rw [norm_mul, norm_star]
      _ ≤ ‖y x‖ * ‖y x‖ := mul_le_mul hi_le hj_le (norm_nonneg _) (norm_nonneg _)
      _ = ‖y x‖ ^ 2 := (sq _).symm
      _ ≤ 2 * m := norm_sq_rkhsSampleVec_le hm1 hmM x
  have hlhs : ⟪∑ i ∈ s, lp.single (E := fun _ : II ↦ ℂ) 2 i (u i),
      rkhsCovOp H μ hmem m (∑ j ∈ t, lp.single (E := fun _ : II ↦ ℂ) 2 j (w j))⟫_ℂ =
      ∑ i ∈ s, ∑ j ∈ t, star (u i) * w j *
        (if j = i then ((if i.1 < m then (1 : ℝ)
          else (rkhsSingVal H μ hmem i.1 / gammaM H μ hmem m) ^ 2 : ℝ) : ℂ) else 0) := by
    rw [sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lp.inner_single_left, rkhsCovOp_apply, RCLike.inner_apply, lp.single_apply,
      Complex.star_def]
    by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same, ite_eq_left rfl]; ring
    · rw [Pi.single_eq_of_ne (Ne.symm hji), ite_eq_right hji]; simp
  have hrhs_fn : (fun x : D ↦
        ⟪∑ i ∈ s, lp.single (E := fun _ : II ↦ ℂ) 2 i (u i), y x⟫_ℂ *
          ⟪y x, ∑ j ∈ t, lp.single (E := fun _ : II ↦ ℂ) 2 j (w j)⟫_ℂ) =
      fun x ↦ ∑ i ∈ s, ∑ j ∈ t, star (u i) * w j * (y x i * star (y x j)) := by
    ext x
    simp_rw [sum_inner, inner_sum, lp.inner_single_left, lp.inner_single_right,
      RCLike.inner_apply, Complex.star_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  dsimp only
  rw [hlhs, hrhs_fn, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_pair i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint_pair i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_rkhsSampleVec_coord_mul_conj htrace hm1 hmM i j]

/-- Weak covariance identity $\langle u, E w\rangle_{\ell^2} =
\int \langle u, y_x\rangle \langle y_x, w\rangle \, d\nu(x)$ (`main.tex` L782--787). -/
theorem inner_rkhsCovOp_eq_integral [SeparableSpace H] (htrace : rkhsFiniteTrace H μ)
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem)
    (u w : lp (fun _ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦ ℂ) 2) :
    ⟪u, rkhsCovOp H μ hmem m w⟫_ℂ =
      ∫ x, ⟪u, rkhsSampleVec H μ hmem htrace m x⟫_ℂ *
          ⟪rkhsSampleVec H μ hmem htrace m x, w⟫_ℂ
        ∂nuMeasure H μ hmem htrace m := by
  classical
  let II := {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}
  let H_II := lp (fun _ : II ↦ ℂ) 2
  let ν := nuMeasure H μ hmem htrace m
  let y := rkhsSampleVec H μ hmem htrace m
  have hPν : IsProbabilityMeasure ν := isProbabilityMeasure_nuMeasure hm1 hmM
  let sN (N : ℕ) : Finset II :=
    (Finset.range N).subtype (fun k : ℕ ↦ (k : ℕ∞) < rkhsEffRank H μ hmem)
  have hsN : Tendsto sN atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun k ↦ k.1 + 1), fun N hN k hk ↦ ?_⟩
    dsimp [sN]
    rw [Finset.mem_subtype, Finset.mem_range]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k.1)
      ((Finset.le_sup (f := fun j : II ↦ j.1 + 1) hk).trans hN)
  let uN (N : ℕ) : H_II := ∑ i ∈ sN N, lp.single 2 i (u i)
  let wN (N : ℕ) : H_II := ∑ j ∈ sN N, lp.single 2 j (w j)
  have huN_lim : Tendsto uN atTop (𝓝 u) :=
    (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top u).comp hsN
  have hwN_lim : Tendsto wN atTop (𝓝 w) :=
    (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top w).comp hsN
  have huN_norm : ∀ N, ‖uN N‖ ≤ ‖u‖ := fun N ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    calc ‖uN N‖ ^ 2
        = ∑ i ∈ sN N, ‖u i‖ ^ 2 := lp.norm_sum_single_sq (E := fun _ : II ↦ ℂ) (⇑u) (sN N)
      _ ≤ ‖u‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) u (sN N)
  have hwN_norm : ∀ N, ‖wN N‖ ≤ ‖w‖ := fun N ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    calc ‖wN N‖ ^ 2
        = ∑ j ∈ sN N, ‖w j‖ ^ 2 := lp.norm_sum_single_sq (E := fun _ : II ↦ ℂ) (⇑w) (sN N)
      _ ≤ ‖w‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) w (sN N)
  have hlhs_lim : Tendsto (fun N ↦ ⟪uN N, rkhsCovOp H μ hmem m (wN N)⟫_ℂ) atTop
      (𝓝 ⟪u, rkhsCovOp H μ hmem m w⟫_ℂ) :=
    huN_lim.inner ((rkhsCovOp H μ hmem m).continuous.tendsto w |>.comp hwN_lim)
  have hy_meas : AEStronglyMeasurable y ν := aestronglyMeasurable_rkhsSampleVec_nuMeasure m
  have hF_meas : ∀ N, AEStronglyMeasurable
      (fun x ↦ ⟪uN N, y x⟫_ℂ * ⟪y x, wN N⟫_ℂ) ν := fun N ↦
    ((innerSL ℂ (uN N)).continuous.comp_aestronglyMeasurable hy_meas).mul
      (((innerSL ℂ (wN N)).continuous.comp_aestronglyMeasurable hy_meas).star.congr
        (Eventually.of_forall fun x ↦ by simp [inner_conj_symm]))
  have hF_bound : ∀ N, ∀ᵐ x ∂ν, ‖⟪uN N, y x⟫_ℂ * ⟪y x, wN N⟫_ℂ‖ ≤ 2 * (m : ℝ) * ‖u‖ * ‖w‖ :=
    fun N ↦ ae_of_all ν fun x ↦ by
      have h1 : ‖⟪uN N, y x⟫_ℂ‖ ≤ ‖u‖ * ‖y x‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (huN_norm N) (norm_nonneg _))
      have h2 : ‖⟪y x, wN N⟫_ℂ‖ ≤ ‖y x‖ * ‖w‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hwN_norm N) (norm_nonneg _))
      calc ‖⟪uN N, y x⟫_ℂ * ⟪y x, wN N⟫_ℂ‖
          = ‖⟪uN N, y x⟫_ℂ‖ * ‖⟪y x, wN N⟫_ℂ‖ := norm_mul _ _
        _ ≤ (‖u‖ * ‖y x‖) * (‖y x‖ * ‖w‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = ‖y x‖ ^ 2 * ‖u‖ * ‖w‖ := by ring
        _ ≤ (2 * (m : ℝ)) * ‖u‖ * ‖w‖ := by
            gcongr; exact norm_sq_rkhsSampleVec_le hm1 hmM x
  have hF_lim : ∀ᵐ x ∂ν, Tendsto (fun N ↦ ⟪uN N, y x⟫_ℂ * ⟪y x, wN N⟫_ℂ) atTop
      (𝓝 (⟪u, y x⟫_ℂ * ⟪y x, w⟫_ℂ)) :=
    ae_of_all ν fun x ↦
      (huN_lim.inner tendsto_const_nhds).mul (tendsto_const_nhds.inner hwN_lim)
  have hrhs_lim : Tendsto
      (fun N ↦ ∫ x, ⟪uN N, y x⟫_ℂ * ⟪y x, wN N⟫_ℂ ∂ν) atTop
      (𝓝 (∫ x, ⟪u, y x⟫_ℂ * ⟪y x, w⟫_ℂ ∂ν)) :=
    tendsto_integral_filter_of_norm_le_const (Eventually.of_forall hF_meas)
      ⟨2 * (m : ℝ) * ‖u‖ * ‖w‖, Eventually.of_forall hF_bound⟩ hF_lim
  have heq : (fun N ↦ ⟪uN N, rkhsCovOp H μ hmem m (wN N)⟫_ℂ) =
      fun N ↦ ∫ x, ⟪uN N, y x⟫_ℂ * ⟪y x, wN N⟫_ℂ ∂ν :=
    funext fun N ↦ integral_inner_rkhsSampleVec_finset htrace hm1 hmM (sN N) (sN N) u w
  rw [heq] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

end CovarianceOperator

/-! ### 4. Mendelson--Pajor Concentration and Existence of a Good Sample -/

section Concentration

variable {H D : Type*} {mD : MeasurableSpace D} {μ : Measure D}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℂ H D ℂ] {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ}

/-- **Mendelson--Pajor Empirical Covariance Concentration (`main.tex`,
, L794--803).** Under the `n`-fold product probability measure
$\nu^{\otimes n}$ for $\nu = \rho_m \mu$, the empirical covariance of $(y_{x_i})_{i < n}$
deviates from $E$ in operator norm by more than $t \in [0, 1]$ with probability at most
$2^{3/4} n \exp(-n t^2 / (42 m))$. -/
theorem lemma_concentration (htrace : rkhsFiniteTrace H μ)
    {m n : ℕ} (hm1 : 1 ≤ m) (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) (hn : 3 ≤ n)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ nuMeasure H μ hmem htrace m).real
        {x | t < ‖((n : ℂ)⁻¹ • ∑ i : Fin n,
          InnerProductSpace.rankOne ℂ
            (rkhsSampleVec H μ hmem htrace m (x i))
            (rkhsSampleVec H μ hmem htrace m (x i))) -
          rkhsCovOp H μ hmem m‖} ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-((n : ℝ) * t ^ 2) / (42 * m)) := by
  let II := {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}
  let H_II := lp (fun _ : II ↦ ℂ) 2
  let mH : MeasurableSpace H_II := borel H_II
  have hBH : @BorelSpace H_II _ mH := ⟨rfl⟩
  have hSep : TopologicalSpace.SeparableSpace H_II := lp.separableSpace ENNReal.ofNat_ne_top
  let ν := nuMeasure H μ hmem htrace m
  have hPν : IsProbabilityMeasure ν := isProbabilityMeasure_nuMeasure hm1 hmM
  let νn : Measure (Fin n → D) := Measure.pi fun _ : Fin n ↦ ν
  let y : D → H_II := rkhsSampleVec H μ hmem htrace m
  let Y : Fin n → (Fin n → D) → H_II := fun i x ↦ y (x i)
  have hy_meas : AEStronglyMeasurable y ν := aestronglyMeasurable_rkhsSampleVec_nuMeasure m
  have hy_aem : AEMeasurable y ν := hy_meas.aemeasurable
  have hY_ind : iIndepFun Y νn := iIndepFun_pi fun _ ↦ hy_aem
  have hLaw : ∀ i : Fin n, HasLaw (Y i) (ν.map y) νn := fun i ↦
    (hasLaw_map hy_aem).comp (measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw
  have hY_id : ∀ i j : Fin n, IdentDistrib (Y i) (Y j) νn νn := fun i j ↦
    (hLaw i).identDistrib (hLaw j)
  have hY_bdd : ∀ i : Fin n, ∀ᵐ x ∂νn, ‖Y i x‖ ^ 2 ≤ 2 * (m : ℝ) := fun i ↦
    ae_of_all νn fun x ↦ norm_sq_rkhsSampleVec_le hm1 hmM (x i)
  have hE : ∀ u w : H_II,
      ⟪u, rkhsCovOp H μ hmem m w⟫_ℂ =
        ∫ x, ⟪u, Y ⟨0, by omega⟩ x⟫_ℂ * ⟪Y ⟨0, by omega⟩ x, w⟫_ℂ ∂νn := by
    intro u w
    rw [inner_rkhsCovOp_eq_integral htrace hm1 hmM u w]
    let i₀ : Fin n := ⟨0, by omega⟩
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i₀
    have hg_meas : AEStronglyMeasurable (fun z : D ↦ ⟪u, y z⟫_ℂ * ⟪y z, w⟫_ℂ)
        (νn.map (Function.eval i₀)) := by
      rw [hmp.map_eq]
      exact ((innerSL ℂ u).continuous.comp_aestronglyMeasurable hy_meas).mul
        (((innerSL ℂ w).continuous.comp_aestronglyMeasurable hy_meas).star.congr
          (Eventually.of_forall fun z ↦ by simp [inner_conj_symm]))
    have hmap_int : ∫ z, ⟪u, y z⟫_ℂ * ⟪y z, w⟫_ℂ ∂ν =
        ∫ x, ⟪u, Y i₀ x⟫_ℂ * ⟪Y i₀ x, w⟫_ℂ ∂νn := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map (measurable_pi_apply i₀).aemeasurable hg_meas
    exact hmap_int
  exact ProbabilityTheory.mendelsonPajor_empiricalCovariance_tail_two_mul
    hn (by exact_mod_cast hm1 : (0 : ℝ) < m) ht₀ ht₁ hY_ind hY_id hY_bdd
    (rkhsCovOp H μ hmem m) (opNorm_rkhsCovOp_le_one m) hE

/-- **Existence of a Good Initial Sample (`main.tex`, `\eqref{eq_concentration}`, L805--818).**
For $n = \lfloor 10000\, m \log(m + 1)\rfloor$, there exist sample points $x_0, \dots, x_{n-1} \in
D_0$ with $\rho_m(x_i) > 0$, $400 m < n$, $3 \le n$, and empirical covariance within $1/2$ of $E$
in operator norm. -/
theorem exists_good_initial_sample (htrace : rkhsFiniteTrace H μ)
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    let n := Nat.floor (10000 * (m : ℝ) * Real.log ((m : ℝ) + 1))
    ∃ x : Fin n → D,
      (∀ i, x i ∈ rkhsNullExcised H μ hmem) ∧
      (∀ i, 0 < rhoM H μ hmem htrace m (x i)) ∧
      400 * m < n ∧
      3 ≤ n ∧
      ‖((n : ℂ)⁻¹ • ∑ i : Fin n,
        InnerProductSpace.rankOne ℂ
          (rkhsSampleVec H μ hmem htrace m (x i))
          (rkhsSampleVec H μ hmem htrace m (x i))) -
        rkhsCovOp H μ hmem m‖ ≤ 1 / 2 := by
  intro n
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨hn3, hn_gt_real, hbound⟩ := ProbabilityTheory.natFloor_tenThousand_mul_log_props hm_real
  have hn_gt : 400 * m < n := by dsimp [n]; exact_mod_cast hn_gt_real
  let ν := nuMeasure H μ hmem htrace m
  have hPν : IsProbabilityMeasure ν := isProbabilityMeasure_nuMeasure hm1 hmM
  let νn : Measure (Fin n → D) := Measure.pi fun _ : Fin n ↦ ν
  have htail := lemma_concentration htrace hm1 hmM hn3
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have htail_lt : νn.real {x : Fin n → D | (1 / 2 : ℝ) < ‖((n : ℂ)⁻¹ • ∑ i : Fin n,
      InnerProductSpace.rankOne ℂ
        (rkhsSampleVec H μ hmem htrace m (x i))
        (rkhsSampleVec H μ hmem htrace m (x i))) -
      rkhsCovOp H μ hmem m‖} < 1 / 2 := by
    rw [show -((n : ℝ) * (1 / 2 : ℝ) ^ 2) / (42 * (m : ℝ)) =
      -(n : ℝ) / (168 * (m : ℝ)) by ring] at htail
    exact htail.trans_lt hbound
  have hae_good : ∀ᵐ x ∂νn,
      (∀ i : Fin n, x i ∈ rkhsNullExcised H μ hmem) ∧
      (∀ i : Fin n, 0 < rhoM H μ hmem htrace m (x i)) := by
    have hae_D₀ : ∀ i : Fin n, ∀ᵐ x ∂νn, x i ∈ rkhsNullExcised H μ hmem := fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ ν) i).ae
        (ae_mem_rkhsNullExcised_nuMeasure m)
    have hae_ρ : ∀ i : Fin n, ∀ᵐ x ∂νn, 0 < rhoM H μ hmem htrace m (x i) := fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ ν) i).ae
        (ae_rhoM_pos_nuMeasure m)
    exact (ae_all_iff.mpr hae_D₀).and (ae_all_iff.mpr hae_ρ)
  by_contra! hnone
  let A : Set (Fin n → D) := {x | (1 / 2 : ℝ) < ‖((n : ℂ)⁻¹ • ∑ i : Fin n,
    InnerProductSpace.rankOne ℂ
      (rkhsSampleVec H μ hmem htrace m (x i))
      (rkhsSampleVec H μ hmem htrace m (x i))) -
    rkhsCovOp H μ hmem m‖}
  have hA_ae : ∀ᵐ x ∂νn, x ∈ A := by
    filter_upwards [hae_good] with x ⟨hxD₀, hxρ⟩
    exact hnone x hxD₀ hxρ hn_gt hn3
  have hAc0 : νn Aᶜ = 0 := ae_iff.mp hA_ae
  have hA1 : νn A = 1 := le_antisymm prob_le_one (by
    calc (1 : ℝ≥0∞) = νn Set.univ := measure_univ.symm
      _ ≤ νn (A ∪ Aᶜ) := measure_mono (fun x _ ↦ em (x ∈ A))
      _ ≤ νn A + νn Aᶜ := measure_union_le A Aᶜ
      _ = νn A := by rw [hAc0, add_zero])
  have hA_real1 : νn.real A = 1 := by simp [measureReal_def, hA1]
  linarith [htail_lt]

end Concentration

end Papers.arxiv_2204_12621
