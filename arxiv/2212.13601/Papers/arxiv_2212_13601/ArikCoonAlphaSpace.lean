module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13601.ResolutionOfIdentity
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Generalized Arïk--Coon Space $\mathcal{A}_{q,\alpha}^2(\mathbb{C})$ and Reproducing Kernel

Formalization of the generalized Arïk--Coon Hilbert space $\mathcal{A}_{q,\alpha}^2(\mathbb{C})$
from Section 2 (Eqs. (221)--(229)) of El Moize, Mouayn, and Ahbli (`arXiv:2212.13601v1`):

1. **Subspace construction (`arikCoonAlphaSubmodule`, `ArikCoonAlphaSpace`)**:
   closed linear span in $L^2(\mathbb{C}, \nu_{q,\alpha})$ of the orthonormal monomials
   $\{z^n / \sqrt{x_n^{q,\alpha}!}\}_{n \ge 0}$, equipped with its orthonormal Hilbert basis
   `arikCoonAlphaBasis`.
2. **Reproducing kernel Hilbert space structure (`instRKHS`, `reproducingKernel`)**:
   pointwise Taylor evaluation on $\mathbb{C}_q$, reproducing property
   $\langle K_{q,\alpha}(\cdot, w), f \rangle = f(w)$ (`reproducing_property`), series expansion
   $K_{q,\alpha}(z, w) = \sum_{j=0}^\infty \frac{(z\bar{w})^j}{x_j^{q,\alpha}!}$
   (`reproducingKernel_eq_tsum`), and closed-form basic hypergeometric identity
   $K_{q,\alpha}(z, w) = {}_2\phi_1(0, 0; -\alpha \mid q; z \bar{w} (1 - q))$
   (`reproducingKernel_eq_phi21`, Eqs. (224)--(227)).

## Main declarations

* `Papers.arxiv_2212_13601.arikCoonAlphaSubmodule`,
  `Papers.arxiv_2212_13601.ArikCoonAlphaSpace`,
  `Papers.arxiv_2212_13601.arikCoonAlphaBasis`.
* `Papers.arxiv_2212_13601.reproducingKernel`,
  `Papers.arxiv_2212_13601.reproducingKernel_eq_tsum`,
  `Papers.arxiv_2212_13601.reproducingKernel_eq_phi21`,
  `Papers.arxiv_2212_13601.reproducing_property`.
-/

public section

namespace Papers.arxiv_2212_13601

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Auxiliary power-series and $L^2(\nu_{q,\alpha})$ lemmas -/

section NuMeasureHelpers

private lemma powerSeries_coeff_eq_zero' {d : ℕ → ℂ}
    (hd_sum : ∀ {t : ℂ}, ‖t‖ < 1 → Summable fun k : ℕ ↦ d k * t ^ k)
    (hd_zero : ∀ {t : ℂ}, ‖t‖ < 1 → ∑' k : ℕ, d k * t ^ k = 0) (k : ℕ) : d k = 0 := by
  have hfrom : ∀ m : ℕ, (∀ j < m, d j = 0) → d m = 0 := by
    intro m hprev
    by_contra hdm
    have hs_half : Summable fun r : ℕ ↦ d (m + 1 + r) * ((1 / 2 : ℂ)) ^ r := by
      have hs := hd_sum (t := (1 / 2 : ℂ)) (by norm_num)
      have hshift := (summable_nat_add_iff (m + 1)).mpr hs
      refine (hshift.mul_right ((2 : ℂ) ^ (m + 1))).congr fun r ↦ ?_
      rw [pow_add, Nat.add_comm r (m + 1)]
      calc d (m + 1 + r) * ((1 / 2 : ℂ) ^ r * (1 / 2 : ℂ) ^ (m + 1)) * (2 : ℂ) ^ (m + 1)
          = d (m + 1 + r) * (1 / 2 : ℂ) ^ r * (((1 / 2 : ℂ) * 2) ^ (m + 1)) := by
            rw [mul_pow]; ring
        _ = d (m + 1 + r) * (1 / 2 : ℂ) ^ r := by norm_num
    obtain ⟨B, hB⟩ := hs_half.tendsto_atTop_zero.norm.bddAbove_range
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB ⟨0, rfl⟩)
    let r : ℝ := min (1 / 4) (‖d m‖ / (2 * (B + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (div_pos (norm_pos_iff.mpr hdm) (by positivity))
    have hr_le_quarter : r ≤ 1 / 4 := min_le_left _ _
    have hr_lt : r < 1 := hr_le_quarter.trans_lt (by norm_num)
    have hrc_norm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
    have hz0 := hd_zero hrc_norm
    have hsplit := (hd_sum hrc_norm).sum_add_tsum_nat_add (m + 1)
    rw [hz0, Finset.sum_range_succ] at hsplit
    have hprev_sum : ∑ j ∈ Finset.range m, d j * (r : ℂ) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hprev j (Finset.mem_range.mp hj), zero_mul]
    rw [hprev_sum, zero_add] at hsplit
    simp_rw [Nat.add_comm _ (m + 1)] at hsplit
    have hgeom_sum : HasSum (fun n : ℕ ↦ (B * r ^ (m + 1)) * (1 / 2 : ℝ) ^ n)
        ((B * r ^ (m + 1)) * 2) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B * r ^ (m + 1))
      convert hg using 1; norm_num
    have hterm_le : ∀ n : ℕ,
        ‖d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)‖ ≤ (B * r ^ (m + 1)) * (1 / 2 : ℝ) ^ n := by
      intro n
      have hBm : ‖d (m + 1 + n)‖ * (1 / 2 : ℝ) ^ n ≤ B := by
        simpa [norm_mul, norm_pow] using hB ⟨n, rfl⟩
      have hr_split : r ^ n = (1 / 2 : ℝ) ^ n * (2 * r) ^ n := by
        rw [← mul_pow]; congr 1; ring
      have h2r : (2 * r) ^ n ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, pow_add,
        hr_split]
      calc ‖d (m + 1 + n)‖ * (r ^ (m + 1) * ((1 / 2 : ℝ) ^ n * (2 * r) ^ n))
          = r ^ (m + 1) * (‖d (m + 1 + n)‖ * (1 / 2 : ℝ) ^ n) * (2 * r) ^ n := by ring
        _ ≤ r ^ (m + 1) * B * (1 / 2 : ℝ) ^ n := by gcongr
        _ = (B * r ^ (m + 1)) * (1 / 2 : ℝ) ^ n := by ring
    have hs_tail : Summable fun n : ℕ ↦ ‖d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom_sum.summable
    have htail_bound : ‖∑' n : ℕ, d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)‖ ≤
        (B * r ^ (m + 1)) * 2 :=
      (norm_tsum_le_tsum_norm hs_tail).trans
        (hgeom_sum.tsum_eq ▸ hs_tail.tsum_le_tsum hterm_le hgeom_sum.summable)
    have heq_norm : ‖d m * (r : ℂ) ^ m‖ =
        ‖∑' n : ℕ, d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)‖ := by
      have heq_neg : d m * (r : ℂ) ^ m =
          -(∑' n : ℕ, d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [heq_neg, norm_neg]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at heq_norm
    have hlt_strict : (B * r ^ (m + 1)) * 2 < ‖d m‖ * r ^ m := by
      have hr_bound : r ≤ ‖d m‖ / (2 * (B + 1)) := min_le_right _ _
      have hmul_b : r * (2 * (B + 1)) ≤ ‖d m‖ := (le_div_iff₀ (by positivity)).mp hr_bound
      have hlt_b : 2 * B * r < ‖d m‖ := by linarith
      calc (B * r ^ (m + 1)) * 2 = (2 * B * r) * r ^ m := by rw [pow_succ]; ring
        _ < ‖d m‖ * r ^ m := mul_lt_mul_of_pos_right hlt_b (pow_pos hr_pos m)
    linarith
  exact Nat.strong_induction_on k hfrom

private lemma radialWeight_mul_radialPoint_pow_summable {q α : ℝ} (h : IsValidParam q α)
    (d : ℕ) :
    Summable fun m : ℕ ↦ radialWeight q α m * radialPoint q m ^ d := by
  have hs0 := (hasSum_radialMeasure_moment h 0).summable
  have hsd := (hasSum_radialMeasure_moment h d).summable
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (radialWeight_pos h m).le (pow_nonneg (radialPoint_nonneg m) d))
    (fun m ↦ ?_) (hs0.add hsd)
  have hpow : radialPoint q m ^ d ≤ 1 + radialPoint q m ^ (2 * d) := by
    rw [two_mul, pow_add]
    nlinarith [sq_nonneg (radialPoint q m ^ d - 1)]
  calc radialWeight q α m * radialPoint q m ^ d
      ≤ radialWeight q α m * (1 + radialPoint q m ^ (2 * d)) :=
        mul_le_mul_of_nonneg_left hpow (radialWeight_pos h m).le
    _ = radialWeight q α m * radialPoint q m ^ (2 * 0) +
          radialWeight q α m * radialPoint q m ^ (2 * d) := by simp [mul_add]

private lemma integrable_pow_nuMeasure {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    Integrable (fun z : ℂ ↦ z ^ n) (nuMeasure q α) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set μ_ang : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))
  have hmeas : Measurable fun z : ℂ ↦ z ^ n := measurable_id.pow_const n
  have hstrong : StronglyMeasurable ((fun z : ℂ ↦ z ^ n) ∘ polarToComplex) :=
    hmeas.stronglyMeasurable.comp_measurable continuous_polarToComplex.measurable
  rw [nuMeasure_def]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  rw [integrable_map_measure hmeas.aestronglyMeasurable continuous_polarToComplex.aemeasurable,
    integrable_prod_iff hstrong.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · rw [radialMeasure_def, Measure.ae_sum_iff]
    intro m
    have hint_m : Integrable (fun θ : ℝ ↦ polarToComplex (radialPoint q m, θ) ^ n) μ_ang := by
      refine Continuous.integrableOn_Ioc ?_
      have hc := continuous_polarToComplex
      fun_prop
    rw [ae_iff, smul_apply, Measure.dirac_apply,
      Set.indicator_of_notMem (by simpa using hint_m), smul_zero]
  · rw [radialMeasure_def]
    refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
    have hmom := (radialWeight_mul_radialPoint_pow_summable h n).mul_left (2 * Real.pi)
    refine hmom.congr fun m ↦ ?_
    have hnorm : (fun θ : ℝ ↦ ‖polarToComplex (radialPoint q m, θ) ^ n‖) =
        fun _ : ℝ ↦ radialPoint q m ^ n := by
      ext θ
      rw [norm_pow, norm_polarToComplex (radialPoint_nonneg m)]
    rw [ENNReal.toReal_ofReal (radialWeight_pos h m).le,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    symm
    change radialWeight q α m * ∫ θ : ℝ, ‖polarToComplex (radialPoint q m, θ) ^ n‖ ∂μ_ang = _
    rw [hnorm, integral_const]
    dsimp only [μ_ang]
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hpi.le, smul_eq_mul]
    ring

private lemma memLp_pow_nuMeasure {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    MemLp (fun z : ℂ ↦ z ^ n) 2 (nuMeasure q α) := by
  have hint := integrable_pow_nuMeasure h (2 * n)
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ z ^ n) (nuMeasure q α) :=
    (continuous_id.pow n).aestronglyMeasurable
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas]
  have hmeas2 : AEStronglyMeasurable (fun z : ℂ ↦ ‖z ^ n‖ ^ 2) (nuMeasure q α) := by
    have hc : Continuous fun z : ℂ ↦ ‖z ^ n‖ ^ 2 := by fun_prop
    exact hc.aestronglyMeasurable
  refine hint.norm.mono' hmeas2 (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_pow, norm_pow, ← pow_mul, mul_comm n 2]

private lemma memLp_monomial_nuMeasure {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    MemLp (fun z : ℂ ↦ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) 2 (nuMeasure q α) := by
  have h1 := (memLp_pow_nuMeasure h n).const_smul ((Real.sqrt (qAlphaFactorial q α n) : ℂ)⁻¹)
  refine h1.ae_eq (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [div_eq_mul_inv, smul_eq_mul, mul_comm]

private lemma summable_norm_arikCoon_term {q α : ℝ} (h : IsValidParam q α) {z : ℂ}
    (hz : z ∈ diskQ q) :
    Summable fun n : ℕ ↦ ‖z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)‖ ^ 2 := by
  have hnorm : |(1 - q) * Complex.normSq z| < 1 := by
    rw [abs_of_nonneg (mul_nonneg h.one_sub_q_pos.le (Complex.normSq_nonneg z))]
    exact hz
  refine (summable_normFactor_term h hnorm).congr fun n ↦ ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow,
    div_pow, ← pow_mul, mul_comm n 2, pow_mul, ← Complex.normSq_eq_norm_sq,
    Real.sq_sqrt (qAlphaFactorial_pos h n).le]

private lemma summable_arikCoon_coeff_mul_monomial {q α : ℝ} (h : IsValidParam q α)
    (c : lp (fun _ : ℕ ↦ ℂ) 2) {z : ℂ} (hz : z ∈ diskQ q) :
    Summable fun n : ℕ ↦ c n * (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) := by
  refine Summable.of_norm ?_
  have hs1 : Summable fun n : ℕ ↦ ‖c n‖ ^ 2 := by
    have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp c.2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
  have hs2 := summable_norm_arikCoon_term h hz
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hs1.add hs2).mul_left (1 / 2 : ℝ))
  rw [norm_mul]
  nlinarith [sq_nonneg (‖c n‖ - ‖z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)‖)]

private lemma norm_tsum_arikCoon_le {q α : ℝ} (h : IsValidParam q α) (c : lp (fun _ : ℕ ↦ ℂ) 2)
    {z : ℂ} (hz : z ∈ diskQ q) :
    ‖∑' n : ℕ, c n * (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))‖ ≤
      Real.sqrt (normFactor q α (Complex.normSq z)) * ‖c‖ := by
  have hs2 : Summable fun n : ℕ ↦ ‖z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)‖ ^ 2 :=
    summable_norm_arikCoon_term h hz
  let dFun : ℕ → ℂ := fun n ↦ (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))
  have hd_mem : Memℓp dFun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, dFun] using hs2
  let d : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨dFun, hd_mem⟩
  have hd_norm : ‖d‖ = Real.sqrt (normFactor q α (Complex.normSq z)) := by
    have hsq : ‖d‖ ^ 2 = normFactor q α (Complex.normSq z) := by
      rw [← Real.rpow_natCast ‖d‖ 2, show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) d, normFactor_eq_tsum h]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, d, dFun]
      refine tsum_congr fun n ↦ ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow,
        div_pow, ← pow_mul, mul_comm n 2, pow_mul, ← Complex.normSq_eq_norm_sq,
        Real.sq_sqrt (qAlphaFactorial_pos h n).le]
    rw [← hsq, Real.sqrt_sq (norm_nonneg d)]
  have hpq : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
    rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]
    norm_num
  have hcs := lp.tsum_mul_le_mul_norm' hpq c d
  calc ‖∑' n : ℕ, c n * (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))‖
      ≤ ∑' n : ℕ, ‖c n * (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))‖ :=
        norm_tsum_le_tsum_norm (summable_arikCoon_coeff_mul_monomial h c hz).norm
    _ = ∑' n : ℕ, ‖c n‖ * ‖d n‖ := by
        refine tsum_congr fun n ↦ norm_mul _ _
    _ ≤ ‖c‖ * ‖d‖ := hcs
    _ = Real.sqrt (normFactor q α (Complex.normSq z)) * ‖c‖ := by rw [hd_norm, mul_comm]

end NuMeasureHelpers

/-! ### Generalized Arïk--Coon space $\mathcal{A}_{q,\alpha}^2(\mathbb{C})$ and RKHS -/

section ArikCoonAlphaSpace

/-- The normalized monomial $z^n / \sqrt{x_n^{q,\alpha}!}$ in $L^2(\mathbb{C}, \nu_{q,\alpha})$. -/
noncomputable def monomialLp {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    Lp ℂ 2 (nuMeasure q α) :=
  (memLp_monomial_nuMeasure h n).toLp
    (fun z : ℂ ↦ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))

private lemma orthonormal_monomialLp {q α : ℝ} (h : IsValidParam q α) :
    Orthonormal ℂ (monomialLp h) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [monomialLp, monomialLp, L2.inner_def]
  have hcongr : (fun z : ℂ ↦
      ⟪((memLp_monomial_nuMeasure h m).toLp
        (fun w ↦ w ^ m / (Real.sqrt (qAlphaFactorial q α m) : ℂ))) z,
       ((memLp_monomial_nuMeasure h n).toLp
        (fun w ↦ w ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))) z⟫_ℂ) =ᵐ[nuMeasure q α]
      fun z : ℂ ↦ (starRingEnd ℂ z ^ m / (Real.sqrt (qAlphaFactorial q α m) : ℂ)) *
        (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) := by
    filter_upwards [(memLp_monomial_nuMeasure h m).coeFn_toLp,
      (memLp_monomial_nuMeasure h n).coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply', map_div₀, map_pow, Complex.conj_ofReal]
  rw [integral_congr_ae hcongr, resolution_of_identity_basis h m n]

/-- The closed linear span in $L^2(\mathbb{C}, \nu_{q,\alpha})$ of the orthonormal monomials
$\{z^n / \sqrt{x_n^{q,\alpha}!}\}_{n \ge 0}$ (Section 2, Eqs. (221)--(229)). -/
@[expose] noncomputable def arikCoonAlphaSubmodule (q α : ℝ) (h : IsValidParam q α) :
    Submodule ℂ (Lp ℂ 2 (nuMeasure q α)) :=
  (Submodule.span ℂ (Set.range (monomialLp h))).topologicalClosure

/-- The generalized Arïk--Coon Hilbert space $\mathcal{A}_{q,\alpha}^2(\mathbb{C})$
(Section 2, Eq. (229)). -/
@[expose] def ArikCoonAlphaSpace (q α : ℝ) (h : IsValidParam q α) : Type :=
  ↥(arikCoonAlphaSubmodule q α h)

namespace ArikCoonAlphaSpace

variable {q α : ℝ} {h : IsValidParam q α}

/-- Normed additive group structure on `ArikCoonAlphaSpace q α h`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ArikCoonAlphaSpace q α h) :=
  inferInstanceAs (NormedAddCommGroup ↥(arikCoonAlphaSubmodule q α h))

/-- Complex inner product space structure on `ArikCoonAlphaSpace q α h`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℂ (ArikCoonAlphaSpace q α h) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(arikCoonAlphaSubmodule q α h))

/-- Completeness of `ArikCoonAlphaSpace q α h` as a closed subspace of
`Lp ℂ 2 (nuMeasure q α)`. -/
noncomputable instance instCompleteSpace :
    CompleteSpace (ArikCoonAlphaSpace q α h) :=
  (Submodule.isClosed_topologicalClosure (Submodule.span ℂ (Set.range (monomialLp h)))
    : IsClosed ((arikCoonAlphaSubmodule q α h : Set (Lp ℂ 2 (nuMeasure q α))))).completeSpace_coe

/-- Embedding of `ArikCoonAlphaSpace q α h` into $L^2(\mathbb{C}, \nu_{q,\alpha})$. -/
@[expose] noncomputable def toLp (f : ArikCoonAlphaSpace q α h) : Lp ℂ 2 (nuMeasure q α) := f.1

theorem toLp_injective : Function.Injective (toLp (h := h)) := fun _ _ hf ↦ Subtype.ext hf

@[simp] theorem inner_toLp (f g : ArikCoonAlphaSpace q α h) :
    ⟪toLp f, toLp g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rfl

end ArikCoonAlphaSpace

private lemma monomialLp_mem_arikCoonAlphaSubmodule {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    monomialLp h n ∈ arikCoonAlphaSubmodule q α h :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

private lemma orthonormal_arikCoonMonomialVec {q α : ℝ} (h : IsValidParam q α) :
    Orthonormal ℂ (fun n : ℕ ↦ (⟨monomialLp h n,
      monomialLp_mem_arikCoonAlphaSubmodule h n⟩ : ArikCoonAlphaSpace q α h)) := by
  rw [orthonormal_iff_ite]
  intro m n
  change ⟪monomialLp h m, monomialLp h n⟫_ℂ = if m = n then 1 else 0
  exact orthonormal_iff_ite.mp (orthonormal_monomialLp h) m n

private lemma orthogonal_span_arikCoonMonomialVec_eq_bot {q α : ℝ} (h : IsValidParam q α) :
    (Submodule.span ℂ (Set.range (fun n : ℕ ↦ (⟨monomialLp h n,
      monomialLp_mem_arikCoonAlphaSubmodule h n⟩ : ArikCoonAlphaSpace q α h))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  apply Subtype.ext
  change f.1 = 0
  have hmem : f.1 ∈ (Submodule.span ℂ (Set.range (monomialLp h))).topologicalClosure := f.2
  have horth : f.1 ∈ (Submodule.span ℂ (Set.range (monomialLp h)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨n, rfl⟩
      exact hf ⟨monomialLp h n, monomialLp_mem_arikCoonAlphaSubmodule h n⟩
        (Submodule.subset_span ⟨n, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul c x _ hx => simp [inner_smul_left, hx]
  have horth' : f.1 ∈ ((Submodule.span ℂ (Set.range (monomialLp h))).topologicalClosure)ᗮ := by
    rwa [Submodule.orthogonal_closure]
  have hinner : ⟪f.1, f.1⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp horth' f.1 hmem
  exact inner_self_eq_zero.mp hinner

/-- Orthonormal monomial Hilbert basis $\bigl\{z^n / \sqrt{x_n^{q,\alpha}!}\bigr\}_{n \ge 0}$
of the generalized Arïk--Coon space $\mathcal{A}_{q,\alpha}^2(\mathbb{C})$. -/
noncomputable def arikCoonAlphaBasis {q α : ℝ} (h : IsValidParam q α) :
    HilbertBasis ℕ ℂ (ArikCoonAlphaSpace q α h) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_arikCoonMonomialVec h)
    (orthogonal_span_arikCoonMonomialVec_eq_bot h)

theorem coeFn_arikCoonAlphaBasis {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    ∀ᵐ z ∂(nuMeasure q α),
      ((arikCoonAlphaBasis h n).toLp : ℂ → ℂ) z =
        z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ) := by
  have hLp : (arikCoonAlphaBasis h n).toLp = monomialLp h n := by
    let hb := HilbertBasis.coe_mkOfOrthogonalEqBot (E := ArikCoonAlphaSpace q α h)
      (orthonormal_arikCoonMonomialVec h) (orthogonal_span_arikCoonMonomialVec_eq_bot h)
    have hbn := congrArg (fun f : ℕ → ArikCoonAlphaSpace q α h ↦ (f n).toLp) hb
    exact hbn
  rw [hLp, monomialLp]
  exact (memLp_monomial_nuMeasure h n).coeFn_toLp

/-- Scalar reproducing kernel Hilbert space instance on `ArikCoonAlphaSpace q α h`, evaluating
each element on `diskQ q` via its convergent Taylor series and taking `0` outside `diskQ q`. -/
noncomputable instance instRKHS {q α : ℝ} (h : IsValidParam q α) :
    RKHS ℂ (ArikCoonAlphaSpace q α h) ℂ ℂ where
  coeCLM := ContinuousLinearMap.pi fun z ↦ LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ by
        classical exact
          if z ∈ diskQ q then
            ∑' n : ℕ, ((arikCoonAlphaBasis h).repr f n) *
              (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))
          else 0
      map_add' := fun f g ↦ by
        classical
        by_cases hz : z ∈ diskQ q
        · simp only [hz, ↓reduceIte, map_add, lp.coeFn_add, Pi.add_apply, add_mul]
          exact (summable_arikCoon_coeff_mul_monomial h
            ((arikCoonAlphaBasis h).repr f) hz).tsum_add
            (summable_arikCoon_coeff_mul_monomial h ((arikCoonAlphaBasis h).repr g) hz)
        · simp [hz]
      map_smul' := fun c f ↦ by
        classical
        by_cases hz : z ∈ diskQ q
        · simp only [hz, ↓reduceIte, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            mul_assoc, tsum_mul_left, RingHom.id_apply]
        · simp [hz] }
    ⟨by classical exact
        if z ∈ diskQ q then Real.sqrt (normFactor q α (Complex.normSq z)) else 0,
      fun f ↦ by
        classical
        by_cases hz : z ∈ diskQ q
        · simp only [hz, ↓reduceIte]
          rw [← (arikCoonAlphaBasis h).repr.norm_map f]
          exact norm_tsum_arikCoon_le h ((arikCoonAlphaBasis h).repr f) hz
        · simp [hz]⟩
  coeCLM_injective := by
    classical
    intro f g hfg
    have hzero_coeff : ∀ n : ℕ, (arikCoonAlphaBasis h).repr (f - g) n = 0 := by
      let d : ℕ → ℂ := fun n ↦ ((arikCoonAlphaBasis h).repr (f - g) n) /
        ((Real.sqrt (qAlphaFactorial q α n) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n)
      have hr_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h.one_sub_q_pos
      have h1q_ne : ((Real.sqrt (1 - q) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hmem_z : ∀ {t : ℂ}, ‖t‖ < 1 → t / (Real.sqrt (1 - q) : ℂ) ∈ diskQ q := by
        intro t ht
        rw [mem_diskQ_iff, Complex.normSq_eq_norm_sq]
        have hnorm_z : ‖t / (Real.sqrt (1 - q) : ℂ)‖ < (Real.sqrt (1 - q))⁻¹ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_eq_mul_inv]
          simpa using mul_lt_mul_of_pos_right ht (inv_pos.mpr hr_pos)
        have hsq : ‖t / (Real.sqrt (1 - q) : ℂ)‖ ^ 2 < ((Real.sqrt (1 - q))⁻¹) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (t / (Real.sqrt (1 - q) : ℂ)), inv_pos.mpr hr_pos])
            hnorm_z
        rw [inv_pow, Real.sq_sqrt h.one_sub_q_pos.le] at hsq
        have hmul : (1 - q) * ‖t / (Real.sqrt (1 - q) : ℂ)‖ ^ 2 < (1 - q) * (1 - q)⁻¹ :=
          mul_lt_mul_of_pos_left hsq h.one_sub_q_pos
        rwa [mul_inv_cancel₀ h.one_sub_q_pos.ne'] at hmul
      have hterm_eq : ∀ (t : ℂ) (n : ℕ),
          d n * t ^ n =
            ((arikCoonAlphaBasis h).repr (f - g) n) *
              ((t / (Real.sqrt (1 - q) : ℂ)) ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) := by
        intro t n
        dsimp only [d]
        rw [div_pow]
        have hfac_ne : (Real.sqrt (qAlphaFactorial q α n) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (qAlphaFactorial_pos h n)).ne'
        field_simp [hfac_ne, pow_ne_zero n h1q_ne]
      have hd_sum : ∀ {t : ℂ}, ‖t‖ < 1 → Summable fun n : ℕ ↦ d n * t ^ n := by
        intro t ht
        simp_rw [hterm_eq t]
        exact summable_arikCoon_coeff_mul_monomial h _ (hmem_z ht)
      have hd_zero : ∀ {t : ℂ}, ‖t‖ < 1 → ∑' n : ℕ, d n * t ^ n = 0 := by
        intro t ht
        simp_rw [hterm_eq t]
        have hhz := hmem_z ht
        have heq_fg : (∑' n : ℕ, ((arikCoonAlphaBasis h).repr f n) *
              ((t / (Real.sqrt (1 - q) : ℂ)) ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))) =
            ∑' n : ℕ, ((arikCoonAlphaBasis h).repr g n) *
              ((t / (Real.sqrt (1 - q) : ℂ)) ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) := by
          have hc := congrFun hfg (t / (Real.sqrt (1 - q) : ℂ))
          simpa [hhz] using hc
        simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_mul]
        rw [(summable_arikCoon_coeff_mul_monomial h ((arikCoonAlphaBasis h).repr f) hhz).tsum_sub
          (summable_arikCoon_coeff_mul_monomial h ((arikCoonAlphaBasis h).repr g) hhz), heq_fg,
          sub_self]
      intro n
      have hdn := powerSeries_coeff_eq_zero' hd_sum hd_zero n
      dsimp only [d] at hdn
      have hden : (Real.sqrt (qAlphaFactorial q α n) : ℂ) *
          ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (qAlphaFactorial_pos h n)).ne')
          (pow_ne_zero n h1q_ne)
      exact (div_eq_zero_iff.mp hdn).resolve_right hden
    rw [← sub_eq_zero, ← (arikCoonAlphaBasis h).repr.map_eq_zero_iff]
    ext n
    exact hzero_coeff n

@[simp]
theorem ArikCoonAlphaSpace.apply_eq_eval {q α : ℝ} {h : IsValidParam q α}
    (f : ArikCoonAlphaSpace q α h) {z : ℂ} (hz : z ∈ diskQ q) :
    (f : ℂ → ℂ) z =
      ∑' n : ℕ, ((arikCoonAlphaBasis h).repr f n) *
        (z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) := by
  classical
  change (if z ∈ diskQ q then _ else 0) = _
  simp [hz]

theorem ArikCoonAlphaSpace.apply_eq_zero_of_notMem {q α : ℝ} {h : IsValidParam q α}
    (f : ArikCoonAlphaSpace q α h) {z : ℂ} (hz : z ∉ diskQ q) :
    (f : ℂ → ℂ) z = 0 := by
  classical
  change (if z ∈ diskQ q then _ else 0) = 0
  simp [hz]

theorem arikCoonAlphaBasis_apply {q α : ℝ} (h : IsValidParam q α) (n : ℕ) {z : ℂ}
    (hz : z ∈ diskQ q) :
    (arikCoonAlphaBasis h n : ℂ → ℂ) z =
      z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ) := by
  rw [ArikCoonAlphaSpace.apply_eq_eval _ hz]
  simp only [HilbertBasis.repr_self]
  rw [tsum_eq_single n]
  · simp [lp.single_apply]
  · intro m hmn
    rw [lp.single_apply_ne (p := (2 : ℝ≥0∞)) (E := fun _ : ℕ ↦ ℂ) n (1 : ℂ) hmn, zero_mul]

/-- The reproducing kernel
$K_{q,\alpha}(z, w) = \sum_{j=0}^\infty \frac{(z\bar{w})^j}{x_j^{q,\alpha}!}$
of the generalized Arïk--Coon space $\mathcal{A}_{q,\alpha}^2(\mathbb{C})$ (Eq. (224)). -/
noncomputable def reproducingKernel {q α : ℝ} (h : IsValidParam q α) (z w : ℂ) : ℂ :=
  RKHS.kernel (ArikCoonAlphaSpace q α h) z w 1

/-- Series expansion of `reproducingKernel`:
$K_{q,\alpha}(z, w) = \sum_{j=0}^\infty \frac{(z\bar{w})^j}{(-\alpha; q)_j [j]_q!}$
for $z, w \in \mathbb{C}_q$ (Eq. (225)). -/
theorem reproducingKernel_eq_tsum {q α : ℝ} (h : IsValidParam q α) {z w : ℂ}
    (hz : z ∈ diskQ q) (hw : w ∈ diskQ q) :
    reproducingKernel h z w =
      ∑' j : ℕ, (z * starRingEnd ℂ w) ^ j / (qAlphaFactorial q α j : ℂ) := by
  have hrepro : ∀ j : ℕ,
      (arikCoonAlphaBasis h).repr (RKHS.kerFun (ArikCoonAlphaSpace q α h) w 1) j =
        (starRingEnd ℂ w) ^ j / (Real.sqrt (qAlphaFactorial q α j) : ℂ) := by
    intro j
    rw [HilbertBasis.repr_apply_apply, RKHS.inner_kerFun,
      arikCoonAlphaBasis_apply h j hw, RCLike.inner_apply, map_div₀, map_pow,
      Complex.conj_ofReal]
    simp
  have hker_eq : reproducingKernel h z w =
      (RKHS.kerFun (ArikCoonAlphaSpace q α h) w 1 : ℂ → ℂ) z := by
    rw [reproducingKernel, RKHS.kerFun_apply]
  rw [hker_eq, ArikCoonAlphaSpace.apply_eq_eval _ hz]
  refine tsum_congr fun j ↦ ?_
  rw [hrepro j, mul_pow, div_mul_div_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (qAlphaFactorial_pos h j).le]
  ring

/-- Closed-form basic hypergeometric formula
$K_{q,\alpha}(z, w) = {}_2\phi_1(0, 0; -\alpha \mid q; z \bar{w} (1 - q))$
for $z, w \in \mathbb{C}_q$ (Eqs. (224)--(227)). -/
theorem reproducingKernel_eq_phi21 {q α : ℝ} (h : IsValidParam q α) {z w : ℂ}
    (hz : z ∈ diskQ q) (hw : w ∈ diskQ q) :
    reproducingKernel h z w =
      QCalculus.phi21 (0 : ℂ) 0 (-(α : ℂ)) q (z * starRingEnd ℂ w * ((1 - q : ℝ) : ℂ)) := by
  rw [reproducingKernel_eq_tsum h hz hw, QCalculus.phi21_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, mul_one,
    QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, qAlphaFactorial_def]
  have h1q : ((1 - q : ℝ) : ℂ) ^ j ≠ 0 :=
    pow_ne_zero j (Complex.ofReal_ne_zero.mpr h.one_sub_q_pos.ne')
  have h1q' : (1 - (q : ℂ)) ^ j ≠ 0 := by
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using h1q
  rw [Complex.ofReal_sub, Complex.ofReal_one, mul_pow, mul_pow]
  have hq_cast : ((QAnalogue.qFactorial q j : ℝ) : ℂ) = QAnalogue.qFactorial (q : ℂ) j := by
    simpa using QAnalogue.map_qFactorial (algebraMap ℝ ℂ) q j
  have hp_cast : ((TauCeti.qPochhammer (-α) q j : ℝ) : ℂ) =
      TauCeti.qPochhammer (-(α : ℂ)) (q : ℂ) j := by
    simpa using TauCeti.map_qPochhammer (algebraMap ℝ ℂ) (-α) q j
  rw [Complex.ofReal_mul, hq_cast, hp_cast]
  field_simp [h1q']
  ring

theorem reproducing_property {q α : ℝ} (h : IsValidParam q α)
    (f : ArikCoonAlphaSpace q α h) (w : ℂ) :
    ⟪RKHS.kerFun (ArikCoonAlphaSpace q α h) w 1, f⟫_ℂ = (f : ℂ → ℂ) w := by
  rw [RKHS.kerFun_inner, RCLike.inner_apply]
  simp

theorem kerFun_apply_eq_reproducingKernel {q α : ℝ} (h : IsValidParam q α) (z w : ℂ) :
    (RKHS.kerFun (ArikCoonAlphaSpace q α h) w 1 : ℂ → ℂ) z = reproducingKernel h z w := by
  rw [reproducingKernel, RKHS.kerFun_apply]

end ArikCoonAlphaSpace

end Papers.arxiv_2212_13601
