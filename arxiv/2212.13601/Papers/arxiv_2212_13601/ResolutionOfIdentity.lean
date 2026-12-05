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

public import Papers.arxiv_2212_13601.CoherentStates

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Resolution of the Identity for Generalized $q$-Deformed Coherent States

Formalization of Proposition 1 (, Eqs. (170)--(196)) of El Moize, Mouayn,
and Ahbli (`arXiv:2212.13601v1`):

1. **Angular orthogonality and polar integration against $\nu_{q,\alpha}$**:
   $\int_0^{2\pi} e^{i(m-n)\theta}\,d\theta = 2\pi \delta_{m,n}$ (`integral_exp_int_sub_mul_I`),
   polar Fubini formula `integral_nuMeasure_of_measurable`, and monomial orthogonality
   $\int_{\mathbb{C}} \bar{z}^n z^k \, d\nu_{q,\alpha}(z) = x_n^{q,\alpha}! \, \delta_{n,k}$
   (`integral_conj_pow_mul_pow_nuMeasure`).
2. **Resolution of the identity (Proposition 1)**:
   - Matrix elements and finite-rank expansions (`resolution_of_identity_basis`,
     `resolution_of_identity_finite`, Eq. (190)--Eq. (191)) on all circles $m \ge 0$ after
     cancelling $\mathcal{N}_{q,\alpha}(r^2)^{-1} \mathcal{N}_{q,\alpha}(r^2) = 1$, giving
     $\int_{\mathbb{C}} \overline{\tilde{\vartheta}_z^{q,\alpha}(u)}
     \tilde{\vartheta}_z^{q,\alpha}(v)\,d\nu_{q,\alpha}(z) = \langle u, v\rangle_{\mathcal{H}}$
     (`resolution_of_identity_span`).

## Main declarations

* `Papers.arxiv_2212_13601.integral_nuMeasure_of_measurable`
* `Papers.arxiv_2212_13601.integral_conj_pow_mul_pow_nuMeasure`
* `Papers.arxiv_2212_13601.resolution_of_identity_basis`
* `Papers.arxiv_2212_13601.resolution_of_identity_finite`
* `Papers.arxiv_2212_13601.resolution_of_identity_span`
-/

@[expose] public section

namespace Papers.arxiv_2212_13601

open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Angular orthogonality and polar integration against $\nu_{q,\alpha}$ -/

section PolarIntegration

theorem integral_exp_int_sub_mul_I (m n : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (((m : ℂ) - (n : ℂ)) * (θ : ℂ) * Complex.I)) =
      if m = n then (2 * Real.pi : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmn h))]
    have hsub : ((m : ℂ) - (n : ℂ)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
    have hk : ((m : ℂ) - (n : ℂ)) * Complex.I ≠ 0 :=
      mul_ne_zero hsub Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I) /
          (((m : ℂ) - (n : ℂ)) * Complex.I))
          (Complex.exp (((m : ℂ) - (n : ℂ)) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ ((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I)
          (((m : ℂ) - (n : ℂ)) * Complex.I) θ := by
        convert ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul
          (((m : ℂ) - (n : ℂ)) * Complex.I)) using 1
        · ext t; simp [Complex.ofRealCLM_apply]; ring
        · simp [Complex.ofRealCLM_apply]
      convert (Complex.hasDerivAt_exp _ |>.comp θ h1).div_const
        (((m : ℂ) - (n : ℂ)) * Complex.I) using 1
      · ext t; simp
      · field_simp [hk]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)) _ _)]
    have h2pi : Complex.exp (((m : ℂ) - (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show ((m : ℂ) - (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - (n : ℤ))
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, h2pi, sub_self]

private instance instSFiniteRadialMeasure (q α : ℝ) : SFinite (radialMeasure q α) := by
  have : ∀ m : ℕ, IsFiniteMeasure
      (ENNReal.ofReal (radialWeight q α m) • Measure.dirac (radialPoint q m)) :=
    fun m ↦ ⟨by simp⟩
  rw [radialMeasure_def]
  infer_instance

private lemma summable_radialWeight_mul_pow {q α : ℝ} (h : IsValidParam q α) (d : ℕ) :
    Summable fun m : ℕ ↦ radialWeight q α m * radialPoint q m ^ d := by
  have hs0 := (hasSum_radialMeasure_moment h 0).summable
  have hsd := (hasSum_radialMeasure_moment h d).summable
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (radialWeight_pos h m).le
    (pow_nonneg (radialPoint_nonneg m) d)) (fun m ↦ ?_) (hs0.add hsd)
  have hr : 0 ≤ radialPoint q m ^ d := pow_nonneg (radialPoint_nonneg m) d
  have hle : radialPoint q m ^ d ≤ 1 + radialPoint q m ^ (2 * d) := by
    rw [two_mul, pow_add]
    nlinarith [sq_nonneg (radialPoint q m ^ d - 1)]
  calc radialWeight q α m * radialPoint q m ^ d
      ≤ radialWeight q α m * (1 + radialPoint q m ^ (2 * d)) :=
        mul_le_mul_of_nonneg_left hle (radialWeight_pos h m).le
    _ = radialWeight q α m * radialPoint q m ^ (2 * 0) +
          radialWeight q α m * radialPoint q m ^ (2 * d) := by simp [mul_add]

/-- Polar Fubini integration against $\nu_{q,\alpha}(d^2z) = \frac{1}{2\pi}
\lambda_{[0,2\pi)}(d\theta) \rho_{q,\alpha}(dr)$. -/
theorem integral_nuMeasure_of_measurable {q α : ℝ} (h : IsValidParam q α)
    {G : ℂ → ℂ} (hG_meas : Measurable G)
    (hG_ang : ∀ m : ℕ, Integrable (fun θ : ℝ ↦ G (polarToComplex (radialPoint q m, θ)))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))))
    (hG_sum : Summable fun m : ℕ ↦ radialWeight q α m *
      ∫ θ : ℝ, ‖G (polarToComplex (radialPoint q m, θ))‖
        ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))) :
    ∫ z : ℂ, G z ∂(nuMeasure q α) =
      ((2 * Real.pi)⁻¹ : ℝ) • ∑' m : ℕ, (radialWeight q α m : ℂ) *
        ∫ θ : ℝ, G (polarToComplex (radialPoint q m, θ))
          ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))) := by
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  set μ_ang : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))
  have hstrong : StronglyMeasurable (fun x : ℝ × ℝ ↦ G (polarToComplex x)) :=
    hG_meas.stronglyMeasurable.comp_measurable continuous_polarToComplex.measurable
  have h_prod_int : Integrable (fun x : ℝ × ℝ ↦ G (polarToComplex x))
      ((radialMeasure q α).prod μ_ang) := by
    rw [integrable_prod_iff hstrong.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · rw [radialMeasure_def, Measure.ae_sum_iff]
      intro m
      simp [ae_iff, smul_apply, hG_ang m]
    · rw [radialMeasure_def]
      refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
      refine hG_sum.congr fun m ↦ ?_
      rw [ENNReal.toReal_ofReal (radialWeight_pos h m).le,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [nuMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpi),
    integral_map continuous_polarToComplex.aemeasurable hG_meas.aestronglyMeasurable,
    integral_prod (fun x : ℝ × ℝ ↦ G (polarToComplex x)) h_prod_int]
  congr 1
  have hsum_norm : Summable fun m : ℕ ↦ (ENNReal.ofReal (radialWeight q α m)).toReal *
      ‖∫ θ : ℝ, G (polarToComplex (radialPoint q m, θ)) ∂μ_ang‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hG_sum
    rw [ENNReal.toReal_ofReal (radialWeight_pos h m).le]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (radialWeight_pos h m).le
  have hint := integral_sum_dirac_eq_tsum
    (c := fun m ↦ ENNReal.ofReal (radialWeight q α m)) (x := radialPoint q)
    (f := fun r : ℝ ↦ ∫ θ : ℝ, G (polarToComplex (r, θ)) ∂μ_ang)
    (fun _ ↦ ENNReal.ofReal_ne_top) hsum_norm
  rw [radialMeasure_def, hint]
  refine tsum_congr fun m ↦ ?_
  rw [ENNReal.toReal_ofReal (radialWeight_pos h m).le, Complex.real_smul]

/-- Monomial orthogonality with respect to $\nu_{q,\alpha}$:
$\int_{\mathbb{C}} \bar{z}^n z^k \, d\nu_{q,\alpha}(z) = x_n^{q,\alpha}! \, \delta_{n,k}$. -/
theorem integral_conj_pow_mul_pow_nuMeasure {q α : ℝ} (h : IsValidParam q α) (n k : ℕ) :
    ∫ z : ℂ, starRingEnd ℂ z ^ n * z ^ k ∂(nuMeasure q α) =
      if n = k then (qAlphaFactorial q α n : ℂ) else 0 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  set μ_ang : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))
  have hmeas : Measurable fun z : ℂ ↦ starRingEnd ℂ z ^ n * z ^ k := by
    have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
    exact (hconj.pow_const n).mul (measurable_id.pow_const k)
  have hang_eq : ∀ m : ℕ,
      (∫ θ : ℝ, starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
        polarToComplex (radialPoint q m, θ) ^ k ∂μ_ang) =
        if n = k then (2 * Real.pi : ℂ) * ((radialPoint q m ^ (2 * n) : ℝ) : ℂ) else 0 := by
    intro m
    have heq : (fun θ : ℝ ↦ starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
        polarToComplex (radialPoint q m, θ) ^ k) =
        fun θ : ℝ ↦ ((radialPoint q m ^ (n + k) : ℝ) : ℂ) *
          Complex.exp (((k : ℂ) - (n : ℂ)) * (θ : ℂ) * Complex.I) := by
      ext θ
      rw [polarToComplex_def, map_mul, mul_pow, mul_pow, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul]
      push_cast
      rw [pow_add, mul_mul_mul_comm, ← Complex.exp_add]
      have hexp : (n : ℂ) * ((θ : ℂ) * -Complex.I) + (k : ℂ) * ((θ : ℂ) * Complex.I) =
          ((k : ℂ) - (n : ℂ)) * (θ : ℂ) * Complex.I := by ring
      rw [hexp]
    rw [heq, integral_const_mul, ← intervalIntegral.integral_of_le hpi.le,
      integral_exp_int_sub_mul_I k n]
    by_cases hnk : n = k
    · subst hnk
      simp only [↓reduceIte, two_mul, Complex.ofReal_pow]
      ring
    · have hkn : k ≠ n := Ne.symm hnk
      simp [hnk, hkn]
  have hang_int : ∀ m : ℕ,
      Integrable (fun θ : ℝ ↦ starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
        polarToComplex (radialPoint q m, θ) ^ k) μ_ang := fun m ↦ by
    refine Continuous.integrableOn_Ioc ?_
    have hc : Continuous polarToComplex := continuous_polarToComplex
    have hconj : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    fun_prop
  have hang_sum : Summable fun m : ℕ ↦ radialWeight q α m *
      ∫ θ : ℝ, ‖starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
        polarToComplex (radialPoint q m, θ) ^ k‖ ∂μ_ang := by
    have hmom := (summable_radialWeight_mul_pow h (n + k)).mul_left (2 * Real.pi)
    refine hmom.congr fun m ↦ ?_
    have hnorm : (fun θ : ℝ ↦ ‖starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
        polarToComplex (radialPoint q m, θ) ^ k‖) =
        fun _ : ℝ ↦ radialPoint q m ^ (n + k) := by
      ext θ
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj,
        norm_polarToComplex (radialPoint_nonneg m), ← pow_add]
    rw [hnorm, integral_const]
    dsimp only [μ_ang]
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hpi.le, smul_eq_mul]
    ring
  rw [integral_nuMeasure_of_measurable h hmeas hang_int hang_sum]
  change ((2 * Real.pi)⁻¹ : ℝ) • ∑' m : ℕ, (radialWeight q α m : ℂ) *
    ∫ θ : ℝ, starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
      polarToComplex (radialPoint q m, θ) ^ k ∂μ_ang = _
  simp_rw [hang_eq]
  by_cases hnk : n = k
  · subst hnk
    simp only [↓reduceIte]
    have hrew : (fun m : ℕ ↦ (radialWeight q α m : ℂ) *
        ((2 * Real.pi : ℂ) * ((radialPoint q m ^ (2 * n) : ℝ) : ℂ))) =
        fun m : ℕ ↦ (2 * Real.pi : ℂ) *
          ((radialWeight q α m * radialPoint q m ^ (2 * n) : ℝ) : ℂ) :=
      funext fun m ↦ by push_cast; ring
    rw [hrew, tsum_mul_left, ← Complex.ofReal_tsum,
      (hasSum_radialMeasure_moment h n).tsum_eq, Complex.real_smul]
    push_cast
    field_simp [hpi_ne]
  · have hzero : ∀ m : ℕ, (if n = k then (2 * Real.pi : ℂ) *
        ((radialPoint q m ^ (2 * n) : ℝ) : ℂ) else 0) = 0 :=
      fun m ↦ ite_eq_right_iff.mpr (fun h' ↦ False.elim (hnk h'))
    simp only [hzero, mul_zero, tsum_zero, smul_zero]
    exact (ite_eq_right_iff.mpr (fun h' ↦ False.elim (hnk h'))).symm

end PolarIntegration

/-! ### Resolution of the identity (Proposition 1) -/

section ResolutionOfIdentity

/-- **Proposition 1 (Basis Matrix Elements, Eq. (190)--Eq. (191))**:
$\int_{\mathbb{C}} \frac{\bar{z}^n}{\sqrt{x_n^{q,\alpha}!}}
\frac{z^k}{\sqrt{x_k^{q,\alpha}!}} \, d\nu_{q,\alpha}(z) = \delta_{n,k}$. -/
theorem resolution_of_identity_basis {q α : ℝ} (h : IsValidParam q α) (n k : ℕ) :
    ∫ z : ℂ, (starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
      (z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) ∂(nuMeasure q α) =
      if n = k then 1 else 0 := by
  have heq : (fun z : ℂ ↦ (starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
      (z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ))) =
      fun z : ℂ ↦ (((Real.sqrt (qAlphaFactorial q α n) : ℂ) *
        (Real.sqrt (qAlphaFactorial q α k) : ℂ))⁻¹) *
        (starRingEnd ℂ z ^ n * z ^ k) := by
    ext z; ring
  rw [heq, integral_const_mul, integral_conj_pow_mul_pow_nuMeasure h n k]
  by_cases hnk : n = k
  · subst hnk
    simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (qAlphaFactorial_pos h n).le]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (qAlphaFactorial_pos h n).ne')
  · simp [hnk]

private lemma integrable_finset_sum_nu {α : Type*} {μ : Measure ℂ}
    (s : Finset α) (f : α → ℂ → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_nu {α : Type*} {μ : Measure ℂ}
    (s : Finset α) (f : α → ℂ → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ z : ℂ, ∑ i ∈ s, f i z ∂μ) = ∑ i ∈ s, ∫ z : ℂ, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_nu s f hf'), ih hf']

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Proposition 1 (Finite-Rank Resolution of the Identity)**:
For any finite sets $s, t \subset \mathbb{N}$ and vectors $u, v \in \mathcal{H}$,
$\int_{\mathbb{C}} \left(\sum_{n \in s} \frac{\bar{z}^n}{\sqrt{x_n^{q,\alpha}!}}
\langle u, \varphi_n^{(q)}\rangle\right) \left(\sum_{k \in t}
\frac{z^k}{\sqrt{x_k^{q,\alpha}!}} \langle \varphi_k^{(q)}, v\rangle\right)
d\nu_{q,\alpha}(z) = \sum_{n \in s \cap t} \langle u, \varphi_n^{(q)}\rangle
\langle \varphi_n^{(q)}, v\rangle$. -/
theorem resolution_of_identity_finite {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) (s t : Finset ℕ) (u v : H) :
    ∫ z : ℂ, (∑ n ∈ s, ⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n /
        (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
      (∑ k ∈ t, (z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ)
      ∂(nuMeasure q α) =
      ∑ n ∈ s ∩ t, ⟪u, b n⟫_ℂ * ⟪b n, v⟫_ℂ := by
  have hint_term : ∀ (n k : ℕ),
      Integrable (fun z : ℂ ↦ (⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n /
        (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
        ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ))
        (nuMeasure q α) := by
    intro n k
    have hrew : (fun z : ℂ ↦ (⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n /
        (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
        ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ)) =
        fun z : ℂ ↦ (⟪u, b n⟫_ℂ * ⟪b k, v⟫_ℂ *
          ((Real.sqrt (qAlphaFactorial q α n) : ℂ) *
            (Real.sqrt (qAlphaFactorial q α k) : ℂ))⁻¹) *
          (starRingEnd ℂ z ^ n * z ^ k) := by
      ext z; ring
    rw [hrew]
    refine Integrable.const_mul ?_ _
    have hpi : 0 < 2 * Real.pi := by positivity
    set μ_ang : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))
    have hmeas : Measurable fun z : ℂ ↦ starRingEnd ℂ z ^ n * z ^ k :=
      (Complex.continuous_conj.measurable.pow_const n).mul (measurable_id.pow_const k)
    have hstrong : StronglyMeasurable
        ((fun z : ℂ ↦ starRingEnd ℂ z ^ n * z ^ k) ∘ polarToComplex) :=
      hmeas.stronglyMeasurable.comp_measurable continuous_polarToComplex.measurable
    rw [nuMeasure_def]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_measure hmeas.aestronglyMeasurable continuous_polarToComplex.aemeasurable,
      integrable_prod_iff hstrong.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · rw [radialMeasure_def, Measure.ae_sum_iff]
      intro m
      have hint_m : Integrable (fun y : ℝ ↦
          starRingEnd ℂ (polarToComplex (radialPoint q m, y)) ^ n *
            polarToComplex (radialPoint q m, y) ^ k) μ_ang := by
        refine Continuous.integrableOn_Ioc ?_
        have hc : Continuous polarToComplex := continuous_polarToComplex
        have hconj : Continuous (starRingEnd ℂ) := Complex.continuous_conj
        fun_prop
      rw [ae_iff, smul_apply, Measure.dirac_apply,
        Set.indicator_of_notMem (by simpa using hint_m), smul_zero]
    · rw [radialMeasure_def]
      refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
      have hmom := (summable_radialWeight_mul_pow h (n + k)).mul_left (2 * Real.pi)
      refine hmom.congr fun m ↦ ?_
      have hnorm : (fun θ : ℝ ↦ ‖starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
          polarToComplex (radialPoint q m, θ) ^ k‖) =
          fun _ : ℝ ↦ radialPoint q m ^ (n + k) := by
        ext θ
        rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj,
          norm_polarToComplex (radialPoint_nonneg m), ← pow_add]
      rw [ENNReal.toReal_ofReal (radialWeight_pos h m).le,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      symm
      change radialWeight q α m *
        ∫ θ : ℝ, ‖starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
          polarToComplex (radialPoint q m, θ) ^ k‖ ∂μ_ang = _
      rw [hnorm, integral_const]
      dsimp only [μ_ang]
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hpi.le, smul_eq_mul]
      ring
  have hint_s : ∀ n ∈ s, Integrable (fun z : ℂ ↦ ∑ k ∈ t,
      (⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
      ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ)) (nuMeasure q α) :=
    fun n _ ↦ integrable_finset_sum_nu t _ fun k _ ↦ hint_term n k
  have hexp : (fun z : ℂ ↦ (∑ n ∈ s, ⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n /
      (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
      (∑ k ∈ t, (z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ)) =
      fun z : ℂ ↦ ∑ n ∈ s, ∑ k ∈ t,
        (⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
        ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ) := by
    ext z; rw [Finset.sum_mul_sum]
  rw [hexp, integral_finset_sum_nu s _ hint_s]
  have hinner_t : ∀ n : ℕ,
      (∫ z : ℂ, ∑ k ∈ t,
        (⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
        ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ) ∂(nuMeasure q α)) =
        if n ∈ t then ⟪u, b n⟫_ℂ * ⟪b n, v⟫_ℂ else 0 := by
    intro n
    rw [integral_finset_sum_nu t _ fun k _ ↦ hint_term n k]
    have hterm_val : ∀ k : ℕ,
        (∫ z : ℂ, (⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n /
          (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
          ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ) ∂(nuMeasure q α)) =
          if n = k then ⟪u, b n⟫_ℂ * ⟪b n, v⟫_ℂ else 0 := by
      intro k
      have hrew : (fun z : ℂ ↦ (⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n /
          (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
          ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ)) =
          fun z : ℂ ↦ (⟪u, b n⟫_ℂ * ⟪b k, v⟫_ℂ) *
            ((starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
            (z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ))) := by
        ext z; ring
      rw [hrew, integral_const_mul, resolution_of_identity_basis h n k]
      by_cases hnk : n = k
      · subst hnk; simp
      · simp [hnk]
    simp_rw [hterm_val, Finset.sum_ite_eq]
  simp_rw [hinner_t, Finset.sum_ite_mem]

/-- **Proposition 1 on the Finite-Span Dense Subspace**:
For any finite linear combinations $u = \sum_{n \in s} c_n \varphi_n^{(q)}$ and
$v = \sum_{k \in t} d_k \varphi_k^{(q)}$ in $\mathcal{H}$, the unnormalized coherent state
expansions $\tilde{\vartheta}_z^{q,\alpha}(u) = \sum_{n \in s} \frac{z^n}{\sqrt{x_n^{q,\alpha}!}}
\langle \varphi_n^{(q)}, u\rangle$ satisfy
$\int_{\mathbb{C}} \overline{\tilde{\vartheta}_z^{q,\alpha}(u)} \,
\tilde{\vartheta}_z^{q,\alpha}(v) \, d\nu_{q,\alpha}(z) = \langle u, v\rangle_{\mathcal{H}}$. -/
theorem resolution_of_identity_span {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) (s t : Finset ℕ) (c d : ℕ → ℂ) :
    let u : H := ∑ n ∈ s, c n • b n
    let v : H := ∑ k ∈ t, d k • b k
    ∫ z : ℂ, (∑ n ∈ s, ⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n /
        (Real.sqrt (qAlphaFactorial q α n) : ℂ))) *
      (∑ k ∈ t, (z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ)
      ∂(nuMeasure q α) = ⟪u, v⟫_ℂ := by
  intro u v
  rw [resolution_of_identity_finite h b s t u v]
  have hu : ∀ n : ℕ, ⟪u, b n⟫_ℂ = if n ∈ s then starRingEnd ℂ (c n) else 0 := by
    intro n
    simp only [u, sum_inner, inner_smul_left]
    by_cases hns : n ∈ s
    · simp only [hns, ↓reduceIte]
      rw [Finset.sum_eq_single n]
      · simp [b.orthonormal.norm_eq_one n]
      · intro m _ hmn
        have horth : ⟪b m, b n⟫_ℂ = 0 := by
          simpa [hmn] using orthonormal_iff_ite.mp b.orthonormal m n
        simp [horth]
      · intro hnot; exact False.elim (hnot hns)
    · simp only [hns, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmn : m ≠ n := fun h' ↦ hns (h' ▸ hm)
      have horth : ⟪b m, b n⟫_ℂ = 0 := by
        simpa [hmn] using orthonormal_iff_ite.mp b.orthonormal m n
      simp [horth]
  have hv : ∀ n : ℕ, ⟪b n, v⟫_ℂ = if n ∈ t then d n else 0 := by
    intro n
    simp only [v, inner_sum, inner_smul_right]
    by_cases hnt : n ∈ t
    · simp only [hnt, ↓reduceIte]
      rw [Finset.sum_eq_single n]
      · simp [b.orthonormal.norm_eq_one n]
      · intro k _ hkn
        have horth : ⟪b n, b k⟫_ℂ = 0 := by
          simpa [Ne.symm hkn] using orthonormal_iff_ite.mp b.orthonormal n k
        simp [horth]
      · intro hnot; exact False.elim (hnot hnt)
    · simp only [hnt, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : n ≠ k := fun h' ↦ hnt (h' ▸ hk)
      have horth : ⟪b n, b k⟫_ℂ = 0 := by
        simpa [hkn] using orthonormal_iff_ite.mp b.orthonormal n k
      simp [horth]
  have huv : ⟪u, v⟫_ℂ = ∑ n ∈ s ∩ t, starRingEnd ℂ (c n) * d n := by
    simp only [u, v, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have hinner_s : ∀ k : ℕ,
        (∑ n ∈ s, starRingEnd ℂ (c n) * (d k * ⟪b n, b k⟫_ℂ)) =
          if k ∈ s then starRingEnd ℂ (c k) * d k else 0 := by
      intro k
      by_cases hks : k ∈ s
      · simp only [hks, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · simp [b.orthonormal.norm_eq_one k]
        · intro n _ hnk
          have horth : ⟪b n, b k⟫_ℂ = 0 := by
            simpa [hnk] using orthonormal_iff_ite.mp b.orthonormal n k
          simp [horth]
        · intro hnot; exact False.elim (hnot hks)
      · simp only [hks, ↓reduceIte]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hnk : n ≠ k := fun h' ↦ hks (h' ▸ hn)
        have horth : ⟪b n, b k⟫_ℂ = 0 := by
          simpa [hnk] using orthonormal_iff_ite.mp b.orthonormal n k
        simp [horth]
    simp_rw [Finset.mul_sum, mul_left_comm (d _), hinner_s]
    rw [Finset.sum_ite_mem, Finset.inter_comm]
  rw [huv]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rcases Finset.mem_inter.mp hn with ⟨hns, hnt⟩
  rw [hu n, hv n]
  simp only [hns, hnt, ↓reduceIte]

end ResolutionOfIdentity

end Papers.arxiv_2212_13601
