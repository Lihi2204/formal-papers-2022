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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2212_13601.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Generalized $q$-Deformed Coherent States and Radial/Planar Measures

Formalization of the generalized $q$-deformed coherent states and their radial and planar
measures from Section 2 of El Moize, Mouayn, and Ahbli (`arXiv:2212.13601v1`,
--, Remark 1, and Eq. (214)):

1. **Generalized $q$-deformed coherent states**:
   $\vartheta_z^{q,\alpha} = (\mathcal{N}_{q,\alpha}(|z|^2))^{-1/2} \sum_{n=0}^\infty
   \frac{\bar{z}^n}{\sqrt{x_n^{q,\alpha}!}} \varphi_n^{(q)}$ (`coherentState`), unit
   normalization `norm_coherentState_eq_one`, and basis inner-product formulas.
2. **Radial measure and Stieltjes moment problem**: the discrete radial measure
   $\rho_{q,\alpha} = (-\alpha, q; q)_\infty \sum_{m=0}^\infty \frac{q^m}{(q; q)_m}
   h_m(-\alpha q^{-1} \mid q) \delta_{(1-q)^{-1/2} q^{m/2}}$ (`radialMeasure`), the
   $\alpha = 0$ Arik--Coon weight reduction (`radialWeight_zero`, Remark 1), and the moment
   identity $\int_0^\infty r^{2n}\,d\rho_{q,\alpha}(r) = x_n^{q,\alpha}!$
   (`integral_pow_two_mul_radialMeasure`, Eq. (195)).
3. **Planar measures**: the normalized measure $\nu_{q,\alpha}(d^2z) = \frac{1}{2\pi}
   \lambda_{[0,2\pi)}(d\theta) \rho_{q,\alpha}(dr)$ (`nuMeasure`, Eq. (214)) and the
   coherent-state measure $\mu_{q,\alpha}(d^2z) = \mathcal{N}_{q,\alpha}(|z|^2)\,
   \nu_{q,\alpha}(d^2z)$ (`muMeasure`, Eq. (174)).

## Main declarations

* `Papers.arxiv_2212_13601.coherentCoeff`, `Papers.arxiv_2212_13601.coherentState`,
  `Papers.arxiv_2212_13601.norm_coherentState_eq_one`,
  `Papers.arxiv_2212_13601.inner_basis_coherentState`.
* `Papers.arxiv_2212_13601.radialPoint`, `Papers.arxiv_2212_13601.radialWeight`,
  `Papers.arxiv_2212_13601.radialWeight_zero`, `Papers.arxiv_2212_13601.radialMeasure`,
  `Papers.arxiv_2212_13601.integral_pow_two_mul_radialMeasure`.
* `Papers.arxiv_2212_13601.polarToComplex`, `Papers.arxiv_2212_13601.nuMeasure`,
  `Papers.arxiv_2212_13601.muMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13601

open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Generalized $q$-deformed coherent states $\vartheta_z^{q,\alpha}$ -/

section CoherentStates

/-- The $n$-th Fock-space expansion coefficient
$(\mathcal{N}_{q,\alpha}(|z|^2))^{-1/2} \bar{z}^n / \sqrt{x_n^{q,\alpha}!}$
of the coherent state $\vartheta_z^{q,\alpha}$. -/
noncomputable def coherentCoeff (q α : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ)⁻¹ *
    (starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ))

theorem coherentCoeff_def (q α : ℝ) (z : ℂ) (n : ℕ) :
    coherentCoeff q α z n =
      ((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ)⁻¹ *
        (starRingEnd ℂ z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) :=
  rfl

theorem norm_coherentCoeff_sq {q α : ℝ} (h : IsValidParam q α) {z : ℂ} (hz : z ∈ diskQ q)
    (n : ℕ) :
    ‖coherentCoeff q α z n‖ ^ 2 =
      (normFactor q α (Complex.normSq z))⁻¹ * (Complex.normSq z ^ n / qAlphaFactorial q α n) := by
  have hN : 0 ≤ normFactor q α (Complex.normSq z) :=
    (normFactor_pos h (Complex.normSq_nonneg z) hz).le
  have hF : 0 ≤ qAlphaFactorial q α n := (qAlphaFactorial_pos h n).le
  rw [coherentCoeff_def, norm_mul, norm_inv, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_pow, Complex.norm_conj, mul_pow, inv_pow, div_pow, Real.sq_sqrt hN, Real.sq_sqrt hF,
    ← pow_mul, mul_comm n 2, pow_mul, ← Complex.normSq_eq_norm_sq]

theorem hasSum_norm_coherentCoeff_sq {q α : ℝ} (h : IsValidParam q α) {z : ℂ} (hz : z ∈ diskQ q) :
    HasSum (fun n : ℕ ↦ ‖coherentCoeff q α z n‖ ^ 2) 1 := by
  have habs : |(1 - q) * Complex.normSq z| < 1 := by
    rw [abs_of_nonneg (mul_nonneg h.one_sub_q_pos.le (Complex.normSq_nonneg z))]
    exact hz
  have hs := (summable_normFactor_term h habs).hasSum
  rw [← normFactor_eq_tsum h (Complex.normSq z)] at hs
  have hN_ne : normFactor q α (Complex.normSq z) ≠ 0 :=
    (normFactor_pos h (Complex.normSq_nonneg z) hz).ne'
  have hmul := hs.mul_left (normFactor q α (Complex.normSq z))⁻¹
  rw [inv_mul_cancel₀ hN_ne] at hmul
  exact hmul.congr_fun fun n ↦ norm_coherentCoeff_sq h hz n

theorem memℓp_coherentCoeff {q α : ℝ} (h : IsValidParam q α) {z : ℂ} (hz : z ∈ diskQ q) :
    Memℓp (coherentCoeff q α z) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using (hasSum_norm_coherentCoeff_sq h hz).summable

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The generalized $q$-deformed coherent state
$\vartheta_z^{q,\alpha} = (\mathcal{N}_{q,\alpha}(|z|^2))^{-1/2}
\sum_{n=0}^\infty \frac{\bar{z}^n}{\sqrt{x_n^{q,\alpha}!}} \varphi_n^{(q)}$
in a complex Hilbert space `H` with Hilbert basis `b : HilbertBasis ℕ ℂ H`. -/
noncomputable def coherentState (q α : ℝ) (b : HilbertBasis ℕ ℂ H) (z : ℂ) : H := by
  classical exact
    if h : Memℓp (coherentCoeff q α z) 2 then b.repr.symm ⟨coherentCoeff q α z, h⟩ else 0

theorem coherentState_repr {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H)
    {z : ℂ} (hz : z ∈ diskQ q) :
    b.repr (coherentState q α b z) = ⟨coherentCoeff q α z, memℓp_coherentCoeff h hz⟩ := by
  classical
  simp [coherentState, memℓp_coherentCoeff h hz]

@[simp]
theorem coherentState_repr_apply {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H)
    {z : ℂ} (hz : z ∈ diskQ q) (n : ℕ) :
    b.repr (coherentState q α b z) n = coherentCoeff q α z n := by
  rw [coherentState_repr h b hz]

/-- Unit normalization $\lVert \vartheta_z^{q,\alpha} \rVert = 1$ for $z \in \mathbb{C}_q$. -/
theorem norm_coherentState_eq_one {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H)
    {z : ℂ} (hz : z ∈ diskQ q) :
    ‖coherentState q α b z‖ = 1 := by
  have hsq : ‖coherentState q α b z‖ ^ 2 = 1 := by
    rw [← b.repr.norm_map, coherentState_repr h b hz, ← Real.rpow_natCast,
      show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) _]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (hasSum_norm_coherentCoeff_sq h hz).tsum_eq
  nlinarith [norm_nonneg (coherentState q α b z)]

theorem coherentState_ne_zero {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H)
    {z : ℂ} (hz : z ∈ diskQ q) :
    coherentState q α b z ≠ 0 := by
  intro h0
  have hn := norm_coherentState_eq_one h b hz
  rw [h0, norm_zero] at hn
  norm_num at hn

theorem inner_basis_coherentState {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H)
    {z : ℂ} (hz : z ∈ diskQ q) (n : ℕ) :
    ⟪b n, coherentState q α b z⟫_ℂ = coherentCoeff q α z n := by
  rw [← b.repr_apply_apply, coherentState_repr_apply h b hz n]

theorem inner_coherentState_basis {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H)
    {z : ℂ} (hz : z ∈ diskQ q) (n : ℕ) :
    ⟪coherentState q α b z, b n⟫_ℂ = starRingEnd ℂ (coherentCoeff q α z n) := by
  rw [← inner_conj_symm, inner_basis_coherentState h b hz n]

theorem hasSum_coherentState {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H)
    {z : ℂ} (hz : z ∈ diskQ q) :
    HasSum (fun n : ℕ ↦ coherentCoeff q α z n • b n) (coherentState q α b z) := by
  simpa [coherentState_repr_apply h b hz] using b.hasSum_repr (coherentState q α b z)

theorem hasSum_coherent_factor_mul_inner {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) {z : ℂ} (hz : z ∈ diskQ q) (u : H) :
    HasSum (fun n : ℕ ↦ ⟪u, b n⟫_ℂ * (starRingEnd ℂ z ^ n /
      (Real.sqrt (qAlphaFactorial q α n) : ℂ)))
      (((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ) *
        ⟪u, coherentState q α b z⟫_ℂ) := by
  have hs := ((hasSum_coherentState h b hz).mapL (innerSL ℂ u)).mul_left
    ((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ)
  have hN_ne : ((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (normFactor_pos h (Complex.normSq_nonneg z) hz)).ne'
  refine hs.congr_fun fun n ↦ ?_
  simp only [innerSL_apply_apply, inner_smul_right, coherentCoeff_def]
  field_simp [hN_ne]

theorem hasSum_inner_mul_coherent_factor {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) {z : ℂ} (hz : z ∈ diskQ q) (v : H) :
    HasSum (fun k : ℕ ↦ (z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * ⟪b k, v⟫_ℂ)
      (((Real.sqrt (normFactor q α (Complex.normSq z)) : ℝ) : ℂ) *
        ⟪coherentState q α b z, v⟫_ℂ) := by
  have hs := (hasSum_coherent_factor_mul_inner h b hz v).star
  rw [starRingEnd_apply, star_mul, Complex.star_def, Complex.conj_ofReal, inner_conj_symm,
    mul_comm] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [starRingEnd_apply, star_mul, star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal,
    inner_conj_symm, starRingEnd_self_apply]

theorem summable_norm_inner_mul_div_sqrt {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : (1 - q) * r ^ 2 < 1) (v : H) :
    Summable fun k : ℕ ↦ ‖⟪v, b k⟫_ℂ‖ * (r ^ k / Real.sqrt (qAlphaFactorial q α k)) := by
  have habs : |(1 - q) * r ^ 2| < 1 := by
    rw [abs_of_nonneg (mul_nonneg h.one_sub_q_pos.le (sq_nonneg r))]
    exact hr1
  have hs1 : Summable fun k : ℕ ↦ ‖⟪v, b k⟫_ℂ‖ ^ 2 := by
    have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (b.repr v).2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] at hm
    refine hm.congr fun k ↦ ?_
    rw [← inner_conj_symm, Complex.norm_conj]
  have hs2 : Summable fun k : ℕ ↦ r ^ (2 * k) / qAlphaFactorial q α k := by
    refine (summable_normFactor_term h habs).congr fun k ↦ ?_
    rw [← pow_mul]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((hs1.add hs2).mul_left (1 / 2 : ℝ))
  have hle : ‖⟪v, b k⟫_ℂ‖ * (r ^ k / Real.sqrt (qAlphaFactorial q α k)) ≤
      (1 / 2 : ℝ) * (‖⟪v, b k⟫_ℂ‖ ^ 2 + (r ^ k / Real.sqrt (qAlphaFactorial q α k)) ^ 2) := by
    nlinarith [sq_nonneg (‖⟪v, b k⟫_ℂ‖ - r ^ k / Real.sqrt (qAlphaFactorial q α k))]
  refine hle.trans (le_of_eq ?_)
  rw [div_pow, ← pow_mul, mul_comm k 2, Real.sq_sqrt (qAlphaFactorial_pos h k).le]

end Hilbert

end CoherentStates

/-! ### Radial measure $\rho_{q,\alpha}$, moment problem, and planar measures -/

section MeasuresAndMoments

private lemma qPochhammerInf_pos_of_lt_one {a q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : -1 < a) (ha1 : a < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hnormq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hnorma : ‖a‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; exact ⟨ha0, ha1⟩
  have hne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq hnorma
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hnormq a) fun m ↦
      (TauCeti.qPochhammer_pos ha1 hq0.le hq1.le m).le
  exact lt_of_le_of_ne hnonneg hne.symm

/-- The discrete support points $r_m = (1 - q)^{-1/2} q^{m/2}$ of the radial measure
$\rho_{q,\alpha}$. -/
noncomputable def radialPoint (q : ℝ) (m : ℕ) : ℝ :=
  (Real.sqrt (1 - q))⁻¹ * (Real.sqrt q) ^ m

theorem radialPoint_def (q : ℝ) (m : ℕ) :
    radialPoint q m = (Real.sqrt (1 - q))⁻¹ * (Real.sqrt q) ^ m := rfl

theorem radialPoint_nonneg {q : ℝ} (m : ℕ) : 0 ≤ radialPoint q m :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) m)

theorem radialPoint_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    radialPoint q m ^ 2 = (1 - q)⁻¹ * q ^ m := by
  rw [radialPoint, mul_pow, inv_pow, ← pow_mul, mul_comm m 2, pow_mul,
    Real.sq_sqrt (sub_pos.mpr hq1).le, Real.sq_sqrt hq0.le]

/-- The discrete weights
$w_m^{q,\alpha} = (-\alpha, q; q)_\infty \frac{q^m}{(q; q)_m} h_m(-\alpha q^{-1} \mid q)$
of the radial measure $\rho_{q,\alpha}$. -/
noncomputable def radialWeight (q α : ℝ) (m : ℕ) : ℝ :=
  TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q *
    (q ^ m / TauCeti.qPochhammer q q m * rogersSzego m (-α * q⁻¹) q)

theorem radialWeight_def (q α : ℝ) (m : ℕ) :
    radialWeight q α m =
      TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q *
        (q ^ m / TauCeti.qPochhammer q q m * rogersSzego m (-α * q⁻¹) q) := rfl

theorem radialWeight_pos {q α : ℝ} (h : IsValidParam q α) (m : ℕ) :
    0 < radialWeight q α m := by
  have h1 : 0 < TauCeti.qPochhammerInf (-α) q :=
    qPochhammerInf_pos_of_lt_one h.q_pos h.q_lt_one
      (by linarith [h.alpha_lt_one]) h.neg_alpha_lt_one
  have h2 : 0 < TauCeti.qPochhammerInf q q :=
    qPochhammerInf_pos_of_lt_one h.q_pos h.q_lt_one (by linarith [h.q_pos]) h.q_lt_one
  have h3 : 0 < q ^ m := pow_pos h.q_pos m
  have h4 : 0 < TauCeti.qPochhammer q q m :=
    TauCeti.qPochhammer_pos h.q_lt_one h.q_pos.le h.q_lt_one.le m
  have h5 : 0 < rogersSzego m (-α * q⁻¹) q := rogersSzego_neg_alpha_div_q_pos h m
  rw [radialWeight]
  positivity

/-- Reduction of the radial weights at $\alpha = 0$ (Remark 1):
$w_m^{q,0} = (q; q)_\infty \frac{q^m}{(q; q)_m}$. -/
theorem radialWeight_zero (q : ℝ) (m : ℕ) :
    radialWeight q 0 m =
      TauCeti.qPochhammerInf q q * (q ^ m / TauCeti.qPochhammer q q m) := by
  simp [radialWeight]

/-- The positive radial measure
$\rho_{q,\alpha} = (-\alpha, q; q)_\infty \sum_{m=0}^\infty \frac{q^m}{(q; q)_m}
h_m(-\alpha q^{-1} \mid q) \delta_{(1-q)^{-1/2} q^{m/2}}$. -/
noncomputable def radialMeasure (q α : ℝ) : Measure ℝ :=
  Measure.sum fun m : ℕ ↦ ENNReal.ofReal (radialWeight q α m) • Measure.dirac (radialPoint q m)

theorem radialMeasure_def (q α : ℝ) :
    radialMeasure q α =
      Measure.sum fun m : ℕ ↦
        ENNReal.ofReal (radialWeight q α m) • Measure.dirac (radialPoint q m) :=
  rfl

theorem hasSum_radialMeasure_moment {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    HasSum (fun m : ℕ ↦ radialWeight q α m * radialPoint q m ^ (2 * n))
      (qAlphaFactorial q α n) := by
  have hu : |q ^ (n + 1)| < 1 := by
    rw [abs_of_pos (pow_pos h.q_pos (n + 1))]
    exact pow_lt_one₀ h.q_pos.le h.q_lt_one (Nat.succ_ne_zero n)
  have hzu : |(-α * q⁻¹) * q ^ (n + 1)| < 1 := by
    have heq : (-α * q⁻¹) * q ^ (n + 1) = -α * q ^ n := by
      rw [pow_succ']
      field_simp [h.q_ne_zero]
    rw [heq, abs_mul, abs_neg, abs_of_pos (pow_pos h.q_pos n)]
    have hqn1 : q ^ n ≤ 1 := pow_le_one₀ h.q_pos.le h.q_lt_one.le
    calc |α| * q ^ n ≤ |α| * 1 := by gcongr
      _ = ‖α‖ := by rw [mul_one, Real.norm_eq_abs]
      _ < 1 := h.norm_alpha_lt_one
  have hgen := hasSum_rogersSzego_div_qPochhammer h.q_pos h.q_lt_one hu hzu
  have heq_arg : (-α * q⁻¹) * q ^ (n + 1) = -α * q ^ n := by
    rw [pow_succ']; field_simp [h.q_ne_zero]
  rw [heq_arg] at hgen
  set C : ℝ := TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q * (1 - q)⁻¹ ^ n
  have hmul := hgen.mul_left C
  have hval : C * (TauCeti.qPochhammerInf (q ^ (n + 1)) q *
      TauCeti.qPochhammerInf (-α * q ^ n) q)⁻¹ = qAlphaFactorial q α n := by
    dsimp only [C]
    have hfac1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul h.norm_q_lt_one (-α) n
    have hfac2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul h.norm_q_lt_one q n
    rw [← pow_succ' q n] at hfac2
    have hinf1 : TauCeti.qPochhammerInf (-α * q ^ n) q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hfac1
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h.norm_q_lt_one
        (by simpa [Real.norm_eq_abs] using h.norm_alpha_lt_one) hfac1
    have hinf2 : TauCeti.qPochhammerInf (q ^ (n + 1)) q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hfac2
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h.norm_q_lt_one h.norm_q_lt_one hfac2
    rw [hfac1, hfac2, QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
      qAlphaFactorial_def]
    have h1q : (1 - q) ^ n ≠ 0 := pow_ne_zero n h.one_sub_q_pos.ne'
    simp only [neg_mul] at hinf1 ⊢
    field_simp [h1q, hinf1, hinf2]
    rw [one_div, inv_pow]
    calc TauCeti.qPochhammer (-α) q n * (1 - q) ^ n * QAnalogue.qFactorial q n * ((1 - q) ^ n)⁻¹
        = TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n *
            ((1 - q) ^ n * ((1 - q) ^ n)⁻¹) := by ring
      _ = TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n := by
          rw [mul_inv_cancel₀ h1q, mul_one]
  rw [hval] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  dsimp only [C, radialWeight]
  rw [pow_mul, radialPoint_sq h.q_pos h.q_lt_one m, mul_pow, ← pow_mul q m n,
    ← pow_mul q (n + 1) m]
  have hexp : q ^ m * q ^ (m * n) = q ^ ((n + 1) * m) := by
    rw [← pow_add]; congr 1; ring
  calc TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q *
        (q ^ m / TauCeti.qPochhammer q q m * rogersSzego m (-α * q⁻¹) q) *
        ((1 - q)⁻¹ ^ n * q ^ (m * n))
      = TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q *
          (rogersSzego m (-α * q⁻¹) q / TauCeti.qPochhammer q q m) *
          (1 - q)⁻¹ ^ n * (q ^ m * q ^ (m * n)) := by ring
    _ = TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q * (1 - q)⁻¹ ^ n *
          (rogersSzego m (-α * q⁻¹) q * q ^ ((n + 1) * m) / TauCeti.qPochhammer q q m) := by
        rw [hexp]; ring

/-- Solution of the Stieltjes moment problem for $\rho_{q,\alpha}$ (Eq. (195)):
$\int_0^\infty r^{2n}\,\rho_{q,\alpha}(dr) = (-\alpha; q)_n [n]_q! = x_n^{q,\alpha}!$. -/
theorem integral_pow_two_mul_radialMeasure {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    ∫ r : ℝ, r ^ (2 * n) ∂(radialMeasure q α) = qAlphaFactorial q α n := by
  have hs := hasSum_radialMeasure_moment h n
  have hsum_norm : Summable fun m : ℕ ↦
      (ENNReal.ofReal (radialWeight q α m)).toReal * ‖radialPoint q m ^ (2 * n)‖ := by
    refine hs.summable.congr fun m ↦ ?_
    rw [ENNReal.toReal_ofReal (radialWeight_pos h m).le,
      Real.norm_of_nonneg (pow_nonneg (radialPoint_nonneg m) (2 * n))]
  have hint := integral_sum_dirac_eq_tsum
    (c := fun m ↦ ENNReal.ofReal (radialWeight q α m)) (x := radialPoint q)
    (f := fun r : ℝ ↦ r ^ (2 * n)) (fun _ ↦ ENNReal.ofReal_ne_top) hsum_norm
  rw [radialMeasure, hint, hs.tsum_eq.symm]
  refine tsum_congr fun m ↦ ?_
  simp [ENNReal.toReal_ofReal (radialWeight_pos h m).le]

/-- Polar coordinate map $(r, \theta) \mapsto r e^{i\theta} \in \mathbb{C}$. -/
noncomputable def polarToComplex (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)

theorem polarToComplex_def (p : ℝ × ℝ) :
    polarToComplex p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
  rfl

theorem continuous_polarToComplex : Continuous polarToComplex :=
  (Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

theorem norm_polarToComplex {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarToComplex (r, θ)‖ = r := by
  rw [polarToComplex, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem normSq_polarToComplex (p : ℝ × ℝ) :
    Complex.normSq (polarToComplex p) = p.1 ^ 2 := by
  rw [polarToComplex, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, sq]

/-- For $m \ge 1$, the radial support point $r_m = (1-q)^{-1/2} q^{m/2}$ lies strictly inside
the open disk $\mathbb{C}_q = \{z \in \mathbb{C} : (1-q)|z|^2 < 1\}$. -/
theorem radialPoint_polarToComplex_mem_diskQ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    polarToComplex (radialPoint q m, θ) ∈ diskQ q := by
  rw [mem_diskQ_iff, normSq_polarToComplex, radialPoint_sq hq0 hq1 m,
    ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hq1).ne', one_mul]
  exact pow_lt_one₀ hq0.le hq1 (by omega)

/-- The angular-radial measure $\nu_{q,\alpha}(d^2z) = \frac{1}{2\pi} \lambda_{[0,2\pi)}(d\theta)
\rho_{q,\alpha}(dr)$ pushed forward to $\mathbb{C}$ (Eq. (214)). -/
noncomputable def nuMeasure (q α : ℝ) : Measure ℂ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) •
    Measure.map polarToComplex
      ((radialMeasure q α).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))))

theorem nuMeasure_def (q α : ℝ) :
    nuMeasure q α =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) •
        Measure.map polarToComplex
          ((radialMeasure q α).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))) :=
  rfl

/-- The coherent-state resolution measure
$\mu_{q,\alpha}(d^2z) = \frac{1}{2\pi} \mathcal{N}_{q,\alpha}(|z|^2) \lambda_{[0,2\pi)}(d\theta)
\rho_{q,\alpha}(dr)$ pushed forward to $\mathbb{C}$ (Eq. (174)). -/
noncomputable def muMeasure (q α : ℝ) : Measure ℂ :=
  (nuMeasure q α).withDensity fun z ↦ ENNReal.ofReal (normFactor q α (Complex.normSq z))

end MeasuresAndMoments

end Papers.arxiv_2212_13601
