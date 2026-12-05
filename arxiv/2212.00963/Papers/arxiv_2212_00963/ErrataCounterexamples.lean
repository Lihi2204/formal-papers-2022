module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, Ryosuke Uozumi, "Yang-Baxter
   maps and independence preserving property", arXiv:2212.00963,
   https://arxiv.org/abs/2212.00963, DOI: https://doi.org/10.1214/24-ejp1107. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00963.Maps
public import Papers.arxiv_2212_00963.ClassicalMaps
public import Papers.arxiv_2212_00963.Distributions
public import Papers.arxiv_2212_00963.IndependencePreserving

/-!
# Non-Vacuity Witnesses and Errata Counterexamples

This module establishes standing-hypothesis non-vacuity checks and formal Lean 4 counterexamples
for two typographical errata in Sasada & Uozumi (`arXiv:2212.00963`,
`Yang-Baxter_submit_ver2.tex`):

1. **Erratum 1 (`cor:ip (i)` for `F_{\mathrm{Be}}^{+,\delta}`)**: the literal parameter range
   `-\min\{a, b\} < \lambda / 2 < \min\{a, b\}` allows `\lambda \le 0`, where the claimed `Y` and
   `V` Beta-prime kernels `\mathrm{Be}'(-\lambda, \cdot, \cdot; 0, 1)` are non-integrable and fail
   to define probability measures (sharpened to `0 < \lambda / 2 < \min\{a, b\}`).
2. **Erratum 2 (`cor:ip (v)` for `F_{\mathrm{GIG}}^{\alpha,\beta}`)**: the third parameter of the
   right-hand side of `U \sim \mathrm{GIG}(\lambda, b, a; \alpha, 1)` is misprinted as `b`
   instead of `a`, falsifying both the marginal equality and the pushforward detailed balance
   identity whenever `a \neq b`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2212_00963

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! ### Standing-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for the standing parameter range of `thm:ip (i)` at
`α = 1, β = 2, a = 3, b = 4, λ = 1`: all four generalized Beta prime marginals are non-Dirac
probability measures. -/
theorem thm_ip_i_params_nonempty :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 4 ∧
      -min (3 : ℝ) 4 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < min (3 : ℝ) 4 ∧
      IsProbabilityMeasure (genBetaPrimeMeasure 1 3 4 1 1) ∧
      IsNonDirac (genBetaPrimeMeasure 1 3 4 1 1) ∧
      IsProbabilityMeasure (genBetaPrimeMeasure (-1) 3 4 2 1) ∧
      IsNonDirac (genBetaPrimeMeasure (-1) 3 4 2 1) ∧
      IsProbabilityMeasure (genBetaPrimeMeasure (-1) 3 4 1 1) ∧
      IsNonDirac (genBetaPrimeMeasure (-1) 3 4 1 1) ∧
      IsProbabilityMeasure (genBetaPrimeMeasure 1 3 4 2 1) ∧
      IsNonDirac (genBetaPrimeMeasure 1 3 4 2 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  refine ⟨(isProbabilityMeasure_genBetaPrimeMeasure_iff 1 3 4 1 1).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _,
    (isProbabilityMeasure_genBetaPrimeMeasure_iff (-1) 3 4 2 1).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _,
    (isProbabilityMeasure_genBetaPrimeMeasure_iff (-1) 3 4 1 1).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _,
    (isProbabilityMeasure_genBetaPrimeMeasure_iff 1 3 4 2 1).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _⟩

/-- Non-vacuity witness for the sharpened parameter range `0 < λ / 2 < min{a, b}` of
`cor:ip (i)` for `F_{\mathrm{Be}}^{+,\delta}` at `δ = 1, a = 2, b = 2, λ = 1`. -/
theorem cor_ip_i_sharp_params_nonempty :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < (1 : ℝ) / 2 ∧
      (1 : ℝ) / 2 < min (2 : ℝ) 2 ∧
      IsProbabilityMeasure (genBetaPrimeMeasure 1 2 2 1 1) ∧
      IsNonDirac (genBetaPrimeMeasure 1 2 2 1 1) ∧
      IsProbabilityMeasure (genBetaPrimeMeasure (-1) 2 2 0 1) ∧
      IsNonDirac (genBetaPrimeMeasure (-1) 2 2 0 1) ∧
      IsProbabilityMeasure (betaPrimeDeltaMeasure (2 + 1 / 2) (2 - 1 / 2) (-2 - 1 / 2) 1) ∧
      IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure (2 - 1 / 2) 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  refine ⟨(isProbabilityMeasure_genBetaPrimeMeasure_iff 1 2 2 1 1).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _,
    (isProbabilityMeasure_genBetaPrimeMeasure_iff (-1) 2 2 0 1).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _,
    (isProbabilityMeasure_betaPrimeDeltaMeasure_iff _ _ _ _).mpr (by norm_num),
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure_iff.mpr (by norm_num)⟩

/-- Non-vacuity witness for `cor:ip (v)` at `α = 1, β = 1, a = 1, b = 2, λ = 0`: both the true
GIG marginals and the misprinted target GIG measures are non-Dirac probability measures. -/
theorem cor_ip_v_params_nonempty :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      IsProbabilityMeasure (gig5Measure 0 1 2 1 1) ∧
      IsNonDirac (gig5Measure 0 1 2 1 1) ∧
      IsProbabilityMeasure (gig5Measure 0 2 1 1 1) ∧
      IsNonDirac (gig5Measure 0 2 1 1 1) ∧
      IsProbabilityMeasure (gigPaperMeasure 0 2 2) ∧
      IsNonDirac (gigPaperMeasure 0 2 2) ∧
      IsProbabilityMeasure (gigPaperMeasure 0 1 2) ∧
      IsNonDirac (gigPaperMeasure 0 1 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  refine ⟨(isProbabilityMeasure_gig5Measure_iff 0 1 2 1 1).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _,
    (isProbabilityMeasure_gig5Measure_iff 0 2 1 1 1).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _,
    (isProbabilityMeasure_gigPaperMeasure_iff 0 2 2).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _,
    (isProbabilityMeasure_gigPaperMeasure_iff 0 1 2).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _⟩

/-! ### Erratum 1: Literal parameter range of `cor:ip (i)` for `F_{\mathrm{Be}}^{+,\delta}` -/

/-- The literal parameter range stated in `cor:ip (i)` for `F_{\mathrm{Be}}^{+,\delta}` is
inhabited at the negative parameter `δ = 1, a = 2, b = 2, λ = -1`. -/
theorem cor_ip_i_literal_range_inhabited_neg :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 2 ∧
      -min (2 : ℝ) 2 < (-1 : ℝ) / 2 ∧ (-1 : ℝ) / 2 < min (2 : ℝ) 2 := by
  norm_num

/-- The literal parameter range stated in `cor:ip (i)` for `F_{\mathrm{Be}}^{+,\delta}` is
also inhabited at the boundary value `δ = 1, a = 2, b = 2, λ = 0`. -/
theorem cor_ip_i_literal_range_inhabited_zero :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 2 ∧
      -min (2 : ℝ) 2 < (0 : ℝ) / 2 ∧ (0 : ℝ) / 2 < min (2 : ℝ) 2 := by
  norm_num

/-- Whenever `λ ≤ 0`, the singular Beta prime kernel `\mathrm{Be}'(-\lambda, a, b; 0, 1)` is
not integrable on `(0, \infty)`. -/
theorem not_integrableOn_genBetaPrimeKernel_zero_one_of_nonpos {lam : ℝ} (a b : ℝ)
    (hlam : lam ≤ 0) :
    ¬ IntegrableOn (genBetaPrimeKernel (-lam) a b 0 1) (Ioi 0) := by
  rw [integrableOn_genBetaPrimeKernel_Ioi_iff (-lam) a b le_rfl zero_le_one]
  rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, hneg⟩)
  · exact lt_irrefl 0 h0
  · exact lt_irrefl 0 h0
  · linarith

/-- Concrete non-integrability counterexample at `δ = 1, a = 2, b = 2, λ = -1`. -/
theorem cor_ip_i_counterexample_not_integrable :
    ¬ IntegrableOn (genBetaPrimeKernel (-(-1)) 2 2 0 1) (Ioi 0) :=
  not_integrableOn_genBetaPrimeKernel_zero_one_of_nonpos 2 2 (by norm_num)

/-- Concrete non-integrability counterexample at the boundary `δ = 1, a = 2, b = 2, λ = 0`. -/
theorem cor_ip_i_counterexample_zero_not_integrable :
    ¬ IntegrableOn (genBetaPrimeKernel (-0) 2 2 0 1) (Ioi 0) :=
  not_integrableOn_genBetaPrimeKernel_zero_one_of_nonpos 2 2 le_rfl

/-- Whenever `λ ≤ 0`, the claimed `Y` marginal fails to be a probability measure (in both the
five-parameter and two-parameter representations), and the claimed detailed balance solution for
`F_{\mathrm{Be}}^{+,\delta}` fails unconditionally. -/
theorem not_isDetailedBalanceSolution_FBeDeltaPlus_of_nonpos {δ lam a b : ℝ}
    (hlam : lam ≤ 0) :
    ¬ IsProbabilityMeasure (genBetaPrimeMeasure (-lam) a b 0 1) ∧
      ¬ IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure (b - lam / 2) lam) ∧
      ¬ IsDetailedBalanceSolution (FBeDeltaPlus δ)
        (genBetaPrimeMeasure lam a b δ 1) (genBetaPrimeMeasure (-lam) a b 0 1)
        (genBetaPrimeMeasure lam b a δ 1) (genBetaPrimeMeasure (-lam) b a 0 1) := by
  have h1 : ¬ IsProbabilityMeasure (genBetaPrimeMeasure (-lam) a b 0 1) := by
    rw [isProbabilityMeasure_genBetaPrimeMeasure_iff]
    rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, hneg⟩)
    · exact lt_irrefl 0 h0
    · exact lt_irrefl 0 h0
    · linarith
  have h2 : ¬ IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure (b - lam / 2) lam) := by
    rw [TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure_iff]
    rintro ⟨_, hpos⟩
    linarith
  refine ⟨h1, h2, fun hDB ↦ ?_⟩
  rw [isDetailedBalanceSolution_def] at hDB
  exact h1 hDB.2.1

/-- Concrete counterexample to the literal range of `cor:ip (i)` for
`F_{\mathrm{Be}}^{+,\delta}` at `δ = 1, a = 2, b = 2, λ = -1`, where the `X` marginal is a valid
probability measure while the claimed `Y` and `V` distributions fail to be probability measures
and detailed balance fails. -/
theorem cor_ip_i_counterexample_not_probMeasure :
    ¬ IsProbabilityMeasure (genBetaPrimeMeasure (-(-1)) 2 2 0 1) ∧
      ¬ IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure (2 - (-1) / 2) (-1)) ∧
      ¬ IsProbabilityMeasure (genBetaPrimeMeasure (-(-1)) 2 2 0 1) ∧
      ¬ IsDetailedBalanceSolution (FBeDeltaPlus 1)
        (genBetaPrimeMeasure (-1) 2 2 1 1) (genBetaPrimeMeasure (-(-1)) 2 2 0 1)
        (genBetaPrimeMeasure (-1) 2 2 1 1) (genBetaPrimeMeasure (-(-1)) 2 2 0 1) := by
  obtain ⟨h1, h2, hDB⟩ := not_isDetailedBalanceSolution_FBeDeltaPlus_of_nonpos
    (δ := 1) (lam := -1) (a := 2) (b := 2) (by norm_num)
  exact ⟨h1, h2, h1, hDB⟩

/-- Boundary counterexample to the literal range of `cor:ip (i)` for `F_{\mathrm{Be}}^{+,\delta}`
at `δ = 1, a = 2, b = 2, λ = 0`. -/
theorem cor_ip_i_counterexample_zero_not_probMeasure :
    ¬ IsProbabilityMeasure (genBetaPrimeMeasure (-0) 2 2 0 1) ∧
      ¬ IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure (2 - 0 / 2) 0) ∧
      ¬ IsDetailedBalanceSolution (FBeDeltaPlus 1)
        (genBetaPrimeMeasure 0 2 2 1 1) (genBetaPrimeMeasure (-0) 2 2 0 1)
        (genBetaPrimeMeasure 0 2 2 1 1) (genBetaPrimeMeasure (-0) 2 2 0 1) :=
  not_isDetailedBalanceSolution_FBeDeltaPlus_of_nonpos
    (δ := 1) (lam := 0) (a := 2) (b := 2) le_rfl

/-- Even at `δ = 1, a = 2, b = 2, λ = -1`, the `X` marginal `\mathrm{Be}'(-1, 2, 2; 1, 1)` is
still a genuine non-Dirac probability measure, isolating the failure to `λ ≤ 0` in `Y` and `V`. -/
theorem cor_ip_i_counterexample_X_isProb :
    IsProbabilityMeasure (genBetaPrimeMeasure (-1) 2 2 1 1) ∧
      IsNonDirac (genBetaPrimeMeasure (-1) 2 2 1 1) :=
  ⟨(isProbabilityMeasure_genBetaPrimeMeasure_iff (-1) 2 2 1 1).mpr (by norm_num),
    isNonDirac_of_nullSingletonClass _⟩

/-! ### Erratum 2: Misprinted parameter in `cor:ip (v)` for `F_{\mathrm{GIG}}^{\alpha,\beta}` -/

private lemma eq_of_continuousAt_of_ae_eq {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (hae : f =ᵐ[volume] g) :
    f x₀ = g x₀ := by
  by_contra hne
  have hmem : {x : ℝ | f x ≠ g x} ∈ 𝓝 x₀ := by
    have h0 : {x : ℝ | f x - g x ≠ 0} ∈ 𝓝 x₀ :=
      (hf.sub hg).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))
    filter_upwards [h0] with x hx
    exact sub_ne_zero.mp hx
  have hpos : 0 < volume {x : ℝ | f x ≠ g x} :=
    Measure.measure_pos_of_mem_nhds volume hmem
  exact hpos.ne' (ae_iff.mp hae)

private lemma continuousAt_gigPDFReal_of_pos (q : ℝ) {a b x₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 < x₀) : ContinuousAt (ProbabilityTheory.gigPDFReal q a b) x₀ := by
  let g : ℝ → ℝ :=
    fun x ↦ x ^ (q - 1) * Real.exp (-(a * x + b / x) / 2) / ProbabilityTheory.gigNormConst q a b
  have hg : ContinuousAt g x₀ := by
    refine ContinuousAt.div_const ?_ _
    refine (continuousAt_id.rpow_const (Or.inl hx₀.ne')).mul ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    exact (((continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.div continuousAt_id hx₀.ne')).neg).div_const 2
  refine hg.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx₀] with x hx
  exact (ProbabilityTheory.gigPDFReal_of_pos q ha hb hx).symm

/-- Two valid GIG measures with the same `(q, a)` and distinct `b₁ ≠ b₂` are distinct measures,
proved via `rnDeriv_gigMeasure` and continuity of `gigPDFReal` at `x = 1` and `x = 2`. -/
theorem gigMeasure_ne_of_right_ne (q : ℝ) {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hne : b₁ ≠ b₂) :
    ProbabilityTheory.gigMeasure q a b₁ ≠ ProbabilityTheory.gigMeasure q a b₂ := by
  intro heq
  have hrn : (ProbabilityTheory.gigMeasure q a b₁).rnDeriv volume =
      (ProbabilityTheory.gigMeasure q a b₂).rnDeriv volume :=
    congrArg (fun μ ↦ μ.rnDeriv volume) heq
  have hpdf : ProbabilityTheory.gigPDF q a b₁ =ᵐ[volume] ProbabilityTheory.gigPDF q a b₂ :=
    (ProbabilityTheory.rnDeriv_gigMeasure q a b₁).symm.trans
      (hrn ▸ ProbabilityTheory.rnDeriv_gigMeasure q a b₂)
  have hreal :
      ProbabilityTheory.gigPDFReal q a b₁ =ᵐ[volume] ProbabilityTheory.gigPDFReal q a b₂ := by
    filter_upwards [hpdf] with x hx
    simpa only [ProbabilityTheory.toReal_gigPDF] using congrArg ENNReal.toReal hx
  have h1 := eq_of_continuousAt_of_ae_eq
    (continuousAt_gigPDFReal_of_pos q ha hb₁ zero_lt_one)
    (continuousAt_gigPDFReal_of_pos q ha hb₂ zero_lt_one) hreal
  have h2 := eq_of_continuousAt_of_ae_eq
    (continuousAt_gigPDFReal_of_pos q ha hb₁ two_pos)
    (continuousAt_gigPDFReal_of_pos q ha hb₂ two_pos) hreal
  rw [ProbabilityTheory.gigPDFReal_of_pos q ha hb₁ zero_lt_one,
    ProbabilityTheory.gigPDFReal_of_pos q ha hb₂ zero_lt_one] at h1
  simp only [Real.one_rpow, one_mul, mul_one, div_one] at h1
  rw [ProbabilityTheory.gigPDFReal_of_pos q ha hb₁ two_pos,
    ProbabilityTheory.gigPDFReal_of_pos q ha hb₂ two_pos] at h2
  set Z₁ := ProbabilityTheory.gigNormConst q a b₁
  set Z₂ := ProbabilityTheory.gigNormConst q a b₂
  have hZ₁ : 0 < Z₁ := ProbabilityTheory.gigNormConst_pos q ha hb₁
  have hZ₂ : 0 < Z₂ := ProbabilityTheory.gigNormConst_pos q ha hb₂
  have hc1 : Real.exp (-(a + b₁) / 2) * Z₂ = Real.exp (-(a + b₂) / 2) * Z₁ :=
    (div_eq_div_iff hZ₁.ne' hZ₂.ne').mp h1
  have hpow2 : (2 : ℝ) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [mul_div_assoc, mul_div_assoc] at h2
  have hc2 : Real.exp (-(a * 2 + b₁ / 2) / 2) * Z₂ =
      Real.exp (-(a * 2 + b₂ / 2) / 2) * Z₁ :=
    (div_eq_div_iff hZ₁.ne' hZ₂.ne').mp (mul_left_cancel₀ hpow2 h2)
  have hexpZ : Real.exp (-(a + b₁) / 2) * Real.exp (-(a * 2 + b₂ / 2) / 2) * Z₁ =
      Real.exp (-(a + b₂) / 2) * Real.exp (-(a * 2 + b₁ / 2) / 2) * Z₁ := by
    calc Real.exp (-(a + b₁) / 2) * Real.exp (-(a * 2 + b₂ / 2) / 2) * Z₁
        = Real.exp (-(a + b₁) / 2) * (Real.exp (-(a * 2 + b₂ / 2) / 2) * Z₁) := by ring
      _ = Real.exp (-(a + b₁) / 2) * (Real.exp (-(a * 2 + b₁ / 2) / 2) * Z₂) := by rw [hc2]
      _ = Real.exp (-(a * 2 + b₁ / 2) / 2) * (Real.exp (-(a + b₁) / 2) * Z₂) := by ring
      _ = Real.exp (-(a * 2 + b₁ / 2) / 2) * (Real.exp (-(a + b₂) / 2) * Z₁) := by rw [hc1]
      _ = Real.exp (-(a + b₂) / 2) * Real.exp (-(a * 2 + b₁ / 2) / 2) * Z₁ := by ring
  have hexp : Real.exp (-(a + b₁) / 2 + -(a * 2 + b₂ / 2) / 2) =
      Real.exp (-(a + b₂) / 2 + -(a * 2 + b₁ / 2) / 2) := by
    simpa only [Real.exp_add] using mul_right_cancel₀ hZ₁.ne' hexpZ
  have hlin := Real.exp_injective hexp
  apply hne
  linarith

/-- Distinctness of paper GIG distributions with the same `(λ, a)` and distinct `b₁ ≠ b₂`. -/
theorem gigPaperMeasure_ne_of_right_ne (lam : ℝ) {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hne : b₁ ≠ b₂) :
    gigPaperMeasure lam a b₁ ≠ gigPaperMeasure lam a b₂ := by
  rw [gigPaperMeasure_eq_gigMeasure ha hb₁, gigPaperMeasure_eq_gigMeasure ha hb₂]
  exact gigMeasure_ne_of_right_ne lam (by positivity) (by positivity) (by positivity)
    fun h ↦ hne (by linarith)

/-- For any `λ ∈ ℝ` and `α, a, b > 0` with `a ≠ b`, the actual `U` distribution
`\mathrm{GIG}(\lambda, b, a; \alpha, 1)` differs from the misprinted right-hand side
`\mathrm{GIG}(\lambda, b \alpha, b)` in `cor:ip (v)`. -/
theorem cor_ip_v_printed_RHS_ne (lam : ℝ) {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) :
    gig5Measure lam b a α 1 ≠ gigPaperMeasure lam (b * α) b := by
  rw [gig5Measure_eq_gigPaperMeasure hb.le ha.le hα.le zero_le_one, mul_one]
  exact gigPaperMeasure_ne_of_right_ne lam (mul_pos hb hα) ha hb hne

/-- Concrete marginal disproof for `cor:ip (v)` at `α = 1, β = 1, λ = 0, a = 1, b = 2`. -/
theorem cor_ip_v_counterexample_marginal :
    gig5Measure 0 2 1 1 1 ≠ gigPaperMeasure 0 (2 * 1) 2 ∧
      gigPaperMeasure 0 2 1 ≠ gigPaperMeasure 0 2 2 := by
  refine ⟨cor_ip_v_printed_RHS_ne 0 zero_lt_one one_pos two_pos (by norm_num),
    gigPaperMeasure_ne_of_right_ne 0 two_pos one_pos two_pos (by norm_num)⟩

/-- On `(0, \infty) \times (0, \infty)`, `F_{\mathrm{GIG}}^{1,1}` agrees with the coordinate swap
`\pi(x, y) = (y, x)`, so pushing forward any product measure supported on `(0, \infty)^2` yields
the transposed product measure. -/
theorem FGIG_one_one_map_prod {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Ioi 0) (hν : ∀ᵐ y ∂ν, y ∈ Ioi 0) :
    (μ.prod ν).map (FGIG 1 1) = ν.prod μ := by
  have hae : ∀ᵐ z ∂(μ.prod ν), FGIG 1 1 z = swapMap z := by
    have hz : ∀ᵐ z ∂(μ.prod ν), z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
      (Measure.quasiMeasurePreserving_fst.ae hμ).and
        (Measure.quasiMeasurePreserving_snd.ae hν)
    filter_upwards [hz] with z hz
    rcases z with ⟨x, y⟩
    have hx : 0 < x := hz.1
    have hy : 0 < y := hz.2
    have hden : 1 + 1 * x * y ≠ 0 := by positivity
    simp only [FGIG_apply, swapMap_apply]
    ext <;> field_simp
  rw [Measure.map_congr hae, swapMap_def]
  exact Measure.prod_swap

/-- General pushforward and detailed-balance disproof for the misprinted RHS of `cor:ip (v)` at
`α = 1, β = 1` for arbitrary `λ ∈ ℝ` and `a, b > 0` with `a ≠ b`. -/
theorem cor_ip_v_counterexample_map_of_ne (lam : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) :
    ((gig5Measure lam a b 1 1).prod (gig5Measure lam b a 1 1)).map (FGIG 1 1) ≠
        (gigPaperMeasure lam (b * 1) b).prod (gigPaperMeasure lam (a * 1) b) ∧
      ¬ IsDetailedBalanceSolution (FGIG 1 1)
        (gig5Measure lam a b 1 1) (gig5Measure lam b a 1 1)
        (gigPaperMeasure lam (b * 1) b) (gigPaperMeasure lam (a * 1) b) := by
  have hmap : ((gig5Measure lam a b 1 1).prod (gig5Measure lam b a 1 1)).map (FGIG 1 1) ≠
      (gigPaperMeasure lam (b * 1) b).prod (gigPaperMeasure lam (a * 1) b) := by
    intro h
    rw [FGIG_one_one_map_prod (ae_mem_Ioi_gig5Measure lam a b 1 1)
      (ae_mem_Ioi_gig5Measure lam b a 1 1)] at h
    have hfst := congrArg (Measure.map Prod.fst) h
    have _ : IsProbabilityMeasure (gig5Measure lam a b 1 1) :=
      (isProbabilityMeasure_gig5Measure_iff lam a b 1 1).mpr
        ⟨ha.le, hb.le, zero_le_one, zero_le_one, Or.inl ⟨by positivity, by positivity⟩⟩
    have _ : IsProbabilityMeasure (gigPaperMeasure lam (a * 1) b) :=
      (isProbabilityMeasure_gigPaperMeasure_iff lam (a * 1) b).mpr
        ⟨by positivity, hb.le, Or.inl ⟨by positivity, hb⟩⟩
    simp only [Measure.map_fst_prod, measure_univ, one_smul] at hfst
    exact (cor_ip_v_printed_RHS_ne lam zero_lt_one ha hb hne) hfst
  refine ⟨hmap, fun hDB ↦ ?_⟩
  rw [isDetailedBalanceSolution_def] at hDB
  exact hmap hDB.2.2.2.2.2.2.2.2

/-- Concrete pushforward and detailed-balance disproof for the misprinted RHS of `cor:ip (v)` at
`α = 1, β = 1, λ = 0, a = 1, b = 2`. -/
theorem cor_ip_v_counterexample_map :
    ((gig5Measure 0 1 2 1 1).prod (gig5Measure 0 2 1 1 1)).map (FGIG 1 1) ≠
        (gigPaperMeasure 0 2 2).prod (gigPaperMeasure 0 1 2) ∧
      ¬ IsDetailedBalanceSolution (FGIG 1 1)
        (gig5Measure 0 1 2 1 1) (gig5Measure 0 2 1 1 1)
        (gigPaperMeasure 0 (2 * 1) 2) (gigPaperMeasure 0 (1 * 1) 2) := by
  have h := cor_ip_v_counterexample_map_of_ne 0 one_pos two_pos (by norm_num)
  refine ⟨?_, h.2⟩
  simpa only [mul_one] using h.1

end

end Papers.arxiv_2212_00963
