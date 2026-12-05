module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric
public import Papers.arxiv_2206_11094.OddChiSqMixture

/-!
# Asymptotic Efficiency for the Mean Functional in Odd Chi-Squared Mixtures

Lean 4 formalization of Theorem 14 (`\label{thm:aseff}`) and its Appendix proof from Subsection 5.4
(`\label{subsec:aseff}`) of Ludwig Baringhaus and Rudolf Grübel, *Discrete mixture representations
of parametric distribution families: geometry and statistics* (`arXiv:2206.11094v1`), building on
the odd chi-squared mixture model (`\label{eq:classical}`, Eq. `(19)`) and moment-estimator CLT
(`\label{eq:unbiasedreg}`, Eq. `(26)`) in `Papers.«arxiv-2206.11094».OddChiSqMixture`.

## Main declarations

- `oddChiSqSubmodel`, `oddChiSqSubmodel_def`, `oddChiSqSubmodel_zero`: one-dimensional tilted
  submodels `P_{p,q;a,t}`.
- `oddChiSqScore`, `oddChiSqScore_def`, `oddChiSqScoreLp`, `oddChiSqScoreLp_def`,
  `coeFn_oddChiSqScoreLp`: submodel scores and their $L^2(P_p)$ classes.
- `oddChiSqMixturePDFReal_div_le`, `hasModelDQMScoreAt_oddChiSqSubmodel`: density-ratio
  boundedness and differentiability in quadratic mean (DQM) of `oddChiSqSubmodel`.
- `oddChiSqTangentCone`, `oddChiSqTangentCone_def`, `mem_oddChiSqTangentCone_iff`,
  `oddChiSqTangentCone_subset_tangentSet`: tangent cone inside `tangentSet`.
- `oddChiSqEffInfluence`, `oddChiSqEffInfluence_def`, `oddChiSqEffInfluenceLp`,
  `oddChiSqEffInfluenceLp_def`, `coeFn_oddChiSqEffInfluenceLp`,
  `integral_oddChiSqEffInfluence_eq_zero`, `norm_sq_oddChiSqEffInfluenceLp_eq`,
  `oddChiSqEffInfluenceCoeff`, `oddChiSqEffInfluenceLp_mem_closure_span_tangentCone`,
  `oddChiSqEffInfluenceLp_mem_semiparametricTangentSpace`: the efficient influence function and
  its membership in the semiparametric tangent space via telescoping single-component scores.
- `oddChiSqMeanFunctional_sub_eq_mul_integral`, `tendsto_oddChiSqMeanFunctional_submodel`,
  `semiparametricEfficiencyBound_eq_norm_sq`, `asymptoticEfficiency_momentEstimator_oddChiSq`:
  pathwise differentiability, efficiency variance lower bound, and asymptotic efficiency of
  `(X̄_n - 1) / 2`.

## Source correspondence

Source: `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):

- Subsection 5.2, Eq. `(19)` (`\label{eq:classical}`), and Subsection 5.4 (`\label{subsec:aseff}`),
  Eq. `(26)` (`\label{eq:unbiasedreg}`): model, mean functional, and CLT imported from
  `Papers.«arxiv-2206.11094».OddChiSqMixture`.
- Subsection 5.4, Theorem 14 (`\label{thm:aseff}`) and Appendix proof: `oddChiSqSubmodel`,
  `oddChiSqScore`, `oddChiSqScoreLp`, `oddChiSqMixturePDFReal_div_le`,
  `hasModelDQMScoreAt_oddChiSqSubmodel`, `oddChiSqTangentCone`,
  `oddChiSqTangentCone_subset_tangentSet`, `oddChiSqEffInfluence`, `oddChiSqEffInfluenceLp`,
  `oddChiSqEffInfluenceCoeff`, `oddChiSqEffInfluenceLp_mem_closure_span_tangentCone`,
  `oddChiSqEffInfluenceLp_mem_semiparametricTangentSpace`,
  `oddChiSqMeanFunctional_sub_eq_mul_integral`, `tendsto_oddChiSqMeanFunctional_submodel`,
  `semiparametricEfficiencyBound_eq_norm_sq`, `asymptoticEfficiency_momentEstimator_oddChiSq`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_11094

open MeasureTheory ProbabilityTheory Filter Real TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace Nat ProbabilityTheory

section AsymptoticEfficiency

/-- One-dimensional submodel $P_{p,q;a,t}$ tilting weights $p$ toward $q$ with rate $a$. -/
noncomputable def oddChiSqSubmodel (p q : ℕ → ℝ) (a t : ℝ) : Measure ℝ :=
  oddChiSqMixtureMeasure (fun k ↦ p k + a * t * (q k - p k))

/-- Definitional equality for `oddChiSqSubmodel`. -/
lemma oddChiSqSubmodel_def (p q : ℕ → ℝ) (a t : ℝ) :
    oddChiSqSubmodel p q a t = oddChiSqMixtureMeasure (fun k ↦ p k + a * t * (q k - p k)) := rfl

@[simp]
theorem oddChiSqSubmodel_zero (p q : ℕ → ℝ) (a : ℝ) :
    oddChiSqSubmodel p q a 0 = oddChiSqMixtureMeasure p := by simp [oddChiSqSubmodel_def]

/-- Score function `g_{p,q;a}(x) = a * (v_q(x) / v_p(x) - 1)` on `(0, ∞)` and `0` elsewhere. -/
noncomputable def oddChiSqScore (p q : ℕ → ℝ) (a x : ℝ) : ℝ :=
  if 0 < x then a * (oddChiSqMixturePDFReal q x / oddChiSqMixturePDFReal p x - 1) else 0

/-- Definitional equality for `oddChiSqScore`. -/
lemma oddChiSqScore_def (p q : ℕ → ℝ) (a x : ℝ) :
    oddChiSqScore p q a x =
      if 0 < x then a * (oddChiSqMixturePDFReal q x / oddChiSqMixturePDFReal p x - 1) else 0 := rfl

@[simp]
theorem oddChiSqScore_of_pos (p q : ℕ → ℝ) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    oddChiSqScore p q a x = a * (oddChiSqMixturePDFReal q x / oddChiSqMixturePDFReal p x - 1) :=
  ite_eq_left hx

@[simp]
theorem oddChiSqScore_of_nonpos (p q : ℕ → ℝ) (a : ℝ) {x : ℝ} (hx : x ≤ 0) :
    oddChiSqScore p q a x = 0 :=
  ite_eq_right (not_lt.mpr hx)

private lemma exists_bound_mixWeights_div {p q : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hq : IsFiniteSupportMixWeights q) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ k : ℕ, q k ≤ c * p k := by
  let S : Finset ℕ := hq.finite_support.toFinset
  have hS_nn : 0 ≤ ∑ k ∈ S, q k / p k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (hq.nonneg k) (hp.nonneg k)
  refine ⟨1 + ∑ k ∈ S, q k / p k, by linarith, fun k ↦ ?_⟩
  by_cases hk : k ∈ S
  · exact (div_le_iff₀ (hp.pos k)).mp
      ((Finset.single_le_sum (fun j _ ↦ div_nonneg (hq.nonneg j) (hp.nonneg j)) hk).trans
        (le_add_of_nonneg_left zero_le_one))
  · have hq0 : q k = 0 := by by_contra hne; exact hk (hq.finite_support.mem_toFinset.mpr hne)
    rw [hq0]; exact mul_nonneg (by linarith) (hp.nonneg k)

private lemma oddChiSqMixturePDFReal_le_mul_of_le {p q : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hq : IsFiniteSupportMixWeights q)
    {c : ℝ} (hc_le : ∀ k : ℕ, q k ≤ c * p k) (x : ℝ) :
    oddChiSqMixturePDFReal q x ≤ c * oddChiSqMixturePDFReal p x := by
  have hsum_p := summable_mul_chiSquaredPDFReal (abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum) x
  let S : Finset ℕ := hq.finite_support.toFinset
  have hsum_q : oddChiSqMixturePDFReal q x = ∑ k ∈ S, q k * chiSquaredPDFReal (2 * k + 1) x := by
    rw [oddChiSqMixturePDFReal_def]
    refine tsum_eq_sum fun k hk ↦ ?_
    have hq0 : q k = 0 := by by_contra hne; exact hk (hq.finite_support.mem_toFinset.mpr hne)
    simp [hq0]
  rw [hsum_q]
  calc ∑ k ∈ S, q k * chiSquaredPDFReal (2 * k + 1) x
      ≤ ∑ k ∈ S, (c * p k) * chiSquaredPDFReal (2 * k + 1) x := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (hc_le k) (chiSquaredPDFReal_nonneg (by positivity) x)
    _ = c * ∑ k ∈ S, p k * chiSquaredPDFReal (2 * k + 1) x := by
          simp_rw [mul_assoc]; rw [Finset.mul_sum]
    _ ≤ c * oddChiSqMixturePDFReal p x := mul_le_mul_of_nonneg_left
          (hsum_p.sum_le_tsum S fun k _ ↦
            mul_nonneg (hp.nonneg k) (chiSquaredPDFReal_nonneg (by positivity) x))
          (nonneg_of_mul_nonneg_left ((hc_le 0).trans' (hq.nonneg 0)) (hp.pos 0))

/-- Boundedness of the density ratio `v_q(x) / v_p(x)` on `(0, ∞)` for `q` with finite support
and strictly positive finite-variance weights `p`. -/
theorem oddChiSqMixturePDFReal_div_le {p q : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hq : IsFiniteSupportMixWeights q) :
    ∃ c : ℝ, ∀ x : ℝ, 0 < x →
      oddChiSqMixturePDFReal q x / oddChiSqMixturePDFReal p x ≤ c := by
  obtain ⟨c, _, hc_le⟩ := exists_bound_mixWeights_div hp hq
  exact ⟨c, fun x hx ↦ (div_le_iff₀ (oddChiSqMixturePDFReal_pos hp hx)).mpr
    (oddChiSqMixturePDFReal_le_mul_of_le hp hq hc_le x)⟩

private lemma memLp_oddChiSqScore {p q : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hq : IsFiniteSupportMixWeights q) (a : ℝ) :
    MemLp (oddChiSqScore p q a) 2 (oddChiSqMixtureMeasure p) := by
  obtain ⟨c, hc1, hc_le⟩ := exists_bound_mixWeights_div hp hq
  have hmeas : Measurable (oddChiSqScore p q a) := Measurable.ite measurableSet_Ioi
    (measurable_const.mul
      (((measurable_oddChiSqMixturePDFReal (abs_bound_of_nonneg_hasSum hq.nonneg hq.hasSum)).div
        (measurable_oddChiSqMixturePDFReal (abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum))).sub
        measurable_const)) measurable_const
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  refine MemLp.of_bound hmeas.aestronglyMeasurable (|a| * c) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : 0 < x
  · rw [oddChiSqScore_of_pos p q a hx, abs_mul]
    have hr0 : 0 ≤ oddChiSqMixturePDFReal q x / oddChiSqMixturePDFReal p x :=
      div_nonneg (oddChiSqMixturePDFReal_nonneg hq.nonneg x) (oddChiSqMixturePDFReal_pos hp hx).le
    have hr_le : oddChiSqMixturePDFReal q x / oddChiSqMixturePDFReal p x ≤ c :=
      (div_le_iff₀ (oddChiSqMixturePDFReal_pos hp hx)).mpr
        (oddChiSqMixturePDFReal_le_mul_of_le hp hq hc_le x)
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg a)
  · rw [oddChiSqScore_of_nonpos p q a (not_lt.mp hx), abs_zero]
    exact mul_nonneg (abs_nonneg a) (by linarith)

/-- The $L^2(P_p)$ equivalence class of the score function `oddChiSqScore p q a`. -/
noncomputable def oddChiSqScoreLp (p q : ℕ → ℝ) (a : ℝ) :
    Lp ℝ 2 (oddChiSqMixtureMeasure p) := by
  classical
  exact if h : MemLp (oddChiSqScore p q a) 2 (oddChiSqMixtureMeasure p) then
    h.toLp (oddChiSqScore p q a)
  else 0

/-- Definitional equality for `oddChiSqScoreLp`. -/
lemma oddChiSqScoreLp_def (p q : ℕ → ℝ) (a : ℝ) :
    oddChiSqScoreLp p q a = by
      classical
      exact if h : MemLp (oddChiSqScore p q a) 2 (oddChiSqMixtureMeasure p) then
        h.toLp (oddChiSqScore p q a)
      else 0 := rfl

/-- Almost-everywhere equality between `oddChiSqScoreLp p q a` and `oddChiSqScore p q a`. -/
theorem coeFn_oddChiSqScoreLp {p q : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p)
    (hq : IsFiniteSupportMixWeights q) (a : ℝ) :
    (oddChiSqScoreLp p q a : ℝ → ℝ) =ᵐ[oddChiSqMixtureMeasure p] oddChiSqScore p q a := by
  have hmem := memLp_oddChiSqScore hp hq a
  classical rw [oddChiSqScoreLp_def, dite_eq_left hmem]; exact hmem.coeFn_toLp

private lemma oddChiSqMixWeights_tilt_valid {p q : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hq : IsFiniteSupportMixWeights q)
    {a c : ℝ} (ha : 0 ≤ a) (hc1 : 1 ≤ c) (hc_le : ∀ k, q k ≤ c * p k)
    {t : ℝ} (ht : |t| < (2 * (a + 1) * c)⁻¹) :
    IsPositiveFiniteVarMixWeights (fun k ↦ p k + a * t * (q k - p k)) := by
  have hmul_lt : a * |t| * c < 1 / 2 := by
    have hne : (a + 1) * c ≠ 0 := by positivity
    calc a * |t| * c = a * c * |t| := by ring
      _ ≤ (a + 1) * c * |t| := mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg t)
      _ < (a + 1) * c * (2 * (a + 1) * c)⁻¹ := mul_lt_mul_of_pos_left ht (by positivity)
      _ = 1 / 2 := by field_simp [hne]
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · have hdiff : |q k - p k| ≤ c * p k := abs_le.mpr ⟨by
        linarith [hq.nonneg k, mul_le_mul_of_nonneg_right hc1 (hp.nonneg k)],
      by linarith [hc_le k, hp.nonneg k]⟩
    have hbound : |a * t * (q k - p k)| ≤ a * |t| * c * p k := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)
    linarith [(abs_le.mp hbound).1, mul_lt_mul_of_pos_right (by linarith : 1 / 2 < 1 - a * |t| * c)
      (hp.pos k), hp.pos k]
  · rw [show (fun k ↦ p k + a * t * (q k - p k)) =
      fun k ↦ (1 - a * t) * p k + (a * t) * q k from by ext k; ring]
    convert (hp.hasSum.mul_left (1 - a * t)).add (hq.hasSum.mul_left (a * t)) using 1; ring
  · rw [show (fun k : ℕ ↦ (k : ℝ) ^ 2 * (p k + a * t * (q k - p k))) = fun k : ℕ ↦
      (1 - a * t) * ((k : ℝ) ^ 2 * p k) + (a * t) * ((k : ℝ) ^ 2 * q k) from by ext k; ring]
    exact (hp.summable_sq_mul.mul_left _).add
      ((hq.summable_mul (fun k : ℕ ↦ (k : ℝ) ^ 2)).mul_left _)

private lemma sqrt_one_add_sub_one_sub_half_sq_le {h : ℝ} (hh : -1 / 2 < h) :
    (√(1 + h) - 1 - h / 2) ^ 2 ≤ h ^ 4 / 4 := by
  have hid : (√(1 + h) - 1 - h / 2) * (2 * (√(1 + h) + 1) ^ 2) = -(h ^ 2) := by
    have hsq : √(1 + h) ^ 2 = 1 + h := Real.sq_sqrt (by linarith)
    calc _ = (2 * √(1 + h) - 2 - h) * (√(1 + h) ^ 2 + 2 * √(1 + h) + 1) := by ring
      _ = (2 * √(1 + h) - 2 - h) * (1 + h + 2 * √(1 + h) + 1) := by rw [hsq]
      _ = 4 * √(1 + h) ^ 2 - (2 + h) ^ 2 := by ring
      _ = 4 * (1 + h) - (2 + h) ^ 2 := by rw [hsq]
      _ = -(h ^ 2) := by ring
  have habs : |√(1 + h) - 1 - h / 2| ≤ h ^ 2 / 2 := by
    rw [(eq_div_iff (by positivity)).mpr hid, abs_div, abs_neg, abs_of_nonneg (sq_nonneg h),
      abs_of_pos (by positivity : 0 < 2 * (√(1 + h) + 1) ^ 2)]
    exact div_le_div_of_nonneg_left (sq_nonneg h) (by norm_num)
      (by nlinarith [Real.sqrt_nonneg (1 + h)])
  calc _ = |√(1 + h) - 1 - h / 2| ^ 2 := (sq_abs _).symm
    _ ≤ (h ^ 2 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = h ^ 4 / 4 := by ring

private lemma dqm_pointwise_bound_of_pos {p q : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hq : IsFiniteSupportMixWeights q)
    {a c t : ℝ} (ha : 0 ≤ a) (hc1 : 1 ≤ c) (hc_le : ∀ k, q k ≤ c * p k)
    (ht_ball : |t| < (2 * (a + 1) * c)⁻¹) (ht_ne : t ≠ 0) {x : ℝ} (hx : 0 < x) :
    t⁻¹ ^ 2 * (√(oddChiSqMixturePDFReal (fun k ↦ p k + a * t * (q k - p k)) x) -
      √(oddChiSqMixturePDFReal p x) -
      (t / 2) * oddChiSqScore p q a x * √(oddChiSqMixturePDFReal p x)) ^ 2 ≤
      (t ^ 2 * (a * c) ^ 4 / 4) * oddChiSqMixturePDFReal p x := by
  have htilt : oddChiSqMixturePDFReal (fun k ↦ p k + a * t * (q k - p k)) x =
      oddChiSqMixturePDFReal p x +
        a * t * (oddChiSqMixturePDFReal q x - oddChiSqMixturePDFReal p x) := by
    have hsp := summable_mul_chiSquaredPDFReal (abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum) x
    have hsq := summable_mul_chiSquaredPDFReal (abs_bound_of_nonneg_hasSum hq.nonneg hq.hasSum) x
    rw [oddChiSqMixturePDFReal_def, show (fun k : ℕ ↦ (p k + a * t * (q k - p k)) *
        chiSquaredPDFReal (2 * k + 1) x) = fun k : ℕ ↦ p k * chiSquaredPDFReal (2 * k + 1) x +
        a * t * (q k * chiSquaredPDFReal (2 * k + 1) x - p k * chiSquaredPDFReal (2 * k + 1) x)
        from by ext k; ring, Summable.tsum_add hsp ((hsq.sub hsp).mul_left (a * t)), tsum_mul_left,
      Summable.tsum_sub hsq hsp, oddChiSqMixturePDFReal_def, oddChiSqMixturePDFReal_def]
  rw [oddChiSqScore_of_pos p q a hx, htilt]
  let vp := oddChiSqMixturePDFReal p x; let vq := oddChiSqMixturePDFReal q x
  have hvp_pos : 0 < vp := oddChiSqMixturePDFReal_pos hp hx
  let u : ℝ := a * (vq / vp - 1)
  have hu_le : |u| ≤ a * c := by
    have hr0 := div_nonneg (oddChiSqMixturePDFReal_nonneg hq.nonneg x) hvp_pos.le
    have hr_up := (div_le_iff₀ hvp_pos).mpr (oddChiSqMixturePDFReal_le_mul_of_le hp hq hc_le x)
    rw [show u = a * (vq / vp - 1) from rfl, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) ha
  have htu_gt : -1 / 2 < t * u := by
    have hac1 : 0 < (a + 1) * c := by positivity
    have h1 : |t * u| < 1 / 2 := by
      rw [abs_mul]
      calc |t| * |u| ≤ |t| * ((a + 1) * c) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg t)
        _ < (2 * (a + 1) * c)⁻¹ * ((a + 1) * c) := mul_lt_mul_of_pos_right ht_ball hac1
        _ = 1 / 2 := by field_simp [hac1.ne']
    linarith [(abs_lt.mp h1).1]
  have hvt_eq : vp + a * t * (vq - vp) = vp * (1 + t * u) := by dsimp [u]; field_simp [hvp_pos.ne']
  have hsq_eq : t⁻¹ ^ 2 * (√(vp * (1 + t * u)) - √vp - (t / 2) * u * √vp) ^ 2 =
      vp * (t⁻¹ * (√(1 + t * u) - 1 - (t * u) / 2)) ^ 2 := by
    rw [Real.sqrt_mul hvp_pos.le]
    calc _ = √vp ^ 2 * (t⁻¹ * (√(1 + t * u) - 1 - (t * u) / 2)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hvp_pos.le]
  have hu4 : u ^ 4 = |u| ^ 4 := by
    calc _ = (u ^ 2) ^ 2 := by ring
      _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |u| ^ 4 := by ring
  have htu_bound : (t⁻¹ * (√(1 + t * u) - 1 - (t * u) / 2)) ^ 2 ≤ t ^ 2 * (a * c) ^ 4 / 4 := by
    calc _ = t⁻¹ ^ 2 * (√(1 + t * u) - 1 - (t * u) / 2) ^ 2 := by ring
      _ ≤ t⁻¹ ^ 2 * ((t * u) ^ 4 / 4) :=
          mul_le_mul_of_nonneg_left (sqrt_one_add_sub_one_sub_half_sq_le htu_gt) (sq_nonneg _)
      _ ≤ t⁻¹ ^ 2 * (t ^ 4 * (a * c) ^ 4 / 4) := by
          gcongr; rw [mul_pow, hu4]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu_le 4) (by positivity)
      _ = t ^ 2 * (a * c) ^ 4 / 4 := by field_simp [ht_ne]
  rw [hvt_eq, hsq_eq]; exact (mul_le_mul_of_nonneg_left htu_bound hvp_pos.le).trans_eq (by ring)

/-- Two-sided differentiability in quadratic mean (DQM) of `oddChiSqSubmodel p q a` inside
`oddChiSqModel` at `oddChiSqMixtureMeasure p` with score `oddChiSqScoreLp p q a`. -/
theorem hasModelDQMScoreAt_oddChiSqSubmodel {p q : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hq : IsFiniteSupportMixWeights q)
    {a : ℝ} (ha : 0 ≤ a) :
    let _ : IsProbabilityMeasure (oddChiSqMixtureMeasure p) :=
      isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
    HasModelDQMScoreAt oddChiSqModel (oddChiSqSubmodel p q a)
      (oddChiSqMixtureMeasure p) (oddChiSqScoreLp p q a) := by
  intro _
  obtain ⟨c, hc1, hc_le⟩ := exists_bound_mixWeights_div hp hq
  let ε : ℝ := (2 * (a + 1) * c)⁻¹
  have hvalid : ∀ t ∈ Metric.ball (0 : ℝ) ε,
      IsPositiveFiniteVarMixWeights (fun k ↦ p k + a * t * (q k - p k)) := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact oddChiSqMixWeights_tilt_valid hp hq ha hc1 hc_le ht
  refine hasModelDQMScoreAt_iff.mpr
    ⟨Eventually.mono (Metric.ball_mem_nhds 0 (by positivity)) fun t ht ↦ ⟨_, hvalid t ht, rfl⟩,
      hasDQMScoreAt_iff.mpr ⟨oddChiSqSubmodel_zero p q a,
        Eventually.mono (Metric.ball_mem_nhds 0 (by positivity)) fun t ht ↦
          isProbabilityMeasure_oddChiSqMixtureMeasure (hvalid t ht).nonneg (hvalid t ht).hasSum,
        ?_⟩⟩
  let P := oddChiSqMixtureMeasure p; let g := oddChiSqScoreLp p q a
  have hbp := abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum
  have hP_with : P = volume.withDensity (fun x ↦ ENNReal.ofReal (oddChiSqMixturePDFReal p x)) :=
    oddChiSqMixtureMeasure_eq_withDensity hp.nonneg hp.summable
  have hP_rn := hP_with ▸ Measure.rnDeriv_withDensity volume
    (measurable_oddChiSqMixturePDFReal hbp).ennreal_ofReal
  have hg_ae_P : ∀ᵐ x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (oddChiSqMixturePDFReal p x))),
      g x = oddChiSqScore p q a x := hP_with ▸ coeFn_oddChiSqScoreLp hp hq a
  rw [ae_withDensity_iff (measurable_oddChiSqMixturePDFReal hbp).ennreal_ofReal] at hg_ae_P
  have hg_ae_vol : ∀ᵐ x ∂volume, 0 < x → g x = oddChiSqScore p q a x :=
    hg_ae_P.mono fun x hx hxpos ↦
      hx (ENNReal.ofReal_ne_zero_iff.mpr (oddChiSqMixturePDFReal_pos hp hxpos))
  have hrem_le : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      0 ≤ t⁻¹ ^ 2 * dqmRemainderSq P (oddChiSqSubmodel p q a t) t g ∧
        t⁻¹ ^ 2 * dqmRemainderSq P (oddChiSqSubmodel p q a t) t g ≤ t ^ 2 * (a * c) ^ 4 / 4 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε)),
      self_mem_nhdsWithin] with t ht_ball ht_ne
    have hpt := hvalid t ht_ball
    let _ : IsProbabilityMeasure (oddChiSqSubmodel p q a t) :=
      isProbabilityMeasure_oddChiSqMixtureMeasure hpt.nonneg hpt.hasSum
    have hQ_with : oddChiSqSubmodel p q a t = volume.withDensity (fun x ↦ ENNReal.ofReal
        (oddChiSqMixturePDFReal (fun k ↦ p k + a * t * (q k - p k)) x)) :=
      oddChiSqMixtureMeasure_eq_withDensity hpt.nonneg hpt.summable
    have hQ_rn := hQ_with ▸ Measure.rnDeriv_withDensity volume (measurable_oddChiSqMixturePDFReal
      (abs_bound_of_nonneg_hasSum hpt.nonneg hpt.hasSum)).ennreal_ofReal
    refine ⟨mul_nonneg (sq_nonneg _) (dqmRemainderSq_nonneg _ _ _ _), ?_⟩
    rw [dqmRemainderSq_eq_integral_of_ac (hP_with ▸ withDensity_absolutelyContinuous _ _)
      (hQ_with ▸ withDensity_absolutelyContinuous _ _) t g]
    have hpt_bound : ∀ᵐ x ∂volume,
        t⁻¹ ^ 2 * (√(((oddChiSqSubmodel p q a t).rnDeriv volume x).toReal) -
          √((P.rnDeriv volume x).toReal) - (t / 2) * g x * √((P.rnDeriv volume x).toReal)) ^ 2 ≤
        (t ^ 2 * (a * c) ^ 4 / 4) * oddChiSqMixturePDFReal p x := by
      filter_upwards [hP_rn, hQ_rn, hg_ae_vol] with x hxP hxQ hxg
      rw [hxP, hxQ, ENNReal.toReal_ofReal (oddChiSqMixturePDFReal_nonneg hp.nonneg x),
        ENNReal.toReal_ofReal (oddChiSqMixturePDFReal_nonneg hpt.nonneg x)]
      by_cases hx : 0 < x
      · rw [hxg hx]; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
        exact dqm_pointwise_bound_of_pos hp hq ha hc1 hc_le ht_ball ht_ne hx
      · have hxle : x ≤ 0 := not_lt.mp hx
        simp [oddChiSqMixturePDFReal_of_nonpos p hxle, oddChiSqMixturePDFReal_of_nonpos _ hxle]
    have hint_rhs := (integrable_oddChiSqMixturePDFReal hp.nonneg hp.hasSum).const_mul
      (t ^ 2 * (a * c) ^ 4 / 4)
    have hm1 := Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv (oddChiSqSubmodel p q a t) volume).ennreal_toReal
    have hm2 := Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv P volume).ennreal_toReal
    let remInt : ℝ → ℝ := fun x ↦
      t⁻¹ ^ 2 * (√(((oddChiSqSubmodel p q a t).rnDeriv volume x).toReal) -
        √((P.rnDeriv volume x).toReal) - (t / 2) * g x * √((P.rnDeriv volume x).toReal)) ^ 2
    have hrem_meas : Measurable remInt :=
      (measurable_const (a := t⁻¹ ^ 2)).mul (((hm1.sub hm2).sub
        (((measurable_const (a := t / 2)).mul g.1.measurable).mul hm2)).pow_const 2)
    have hint_lhs : Integrable remInt volume := hint_rhs.mono' hrem_meas.aestronglyMeasurable
      (hpt_bound.mono fun x hx ↦ by
        dsimp only [remInt]
        rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))])
    have hmono := integral_mono_ae hint_lhs hint_rhs hpt_bound
    rw [integral_const_mul (μ := volume) (t ^ 2 * (a * c) ^ 4 / 4) _,
      integral_oddChiSqMixturePDFReal hp.nonneg hp.hasSum, mul_one] at hmono
    rw [← integral_const_mul]; exact hmono
  have hlim0 : Tendsto (fun t : ℝ ↦ t ^ 2 * (a * c) ^ 4 / 4) (𝓝 0) (𝓝 0) := by
    simpa using (((continuous_pow 2).tendsto 0).mul_const ((a * c) ^ 4)).div_const 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hlim0.mono_left nhdsWithin_le_nhds) (hrem_le.mono fun _ h ↦ h.1) (hrem_le.mono fun _ h ↦ h.2)

/-- Tangent cone $\dot{\mathcal{P}}_{P_p} = \{g_{p,q;a} : q \in \Theta_d,\, a \ge 0\}$
inside $L^2(P_p)$. -/
def oddChiSqTangentCone (p : ℕ → ℝ) : Set (Lp ℝ 2 (oddChiSqMixtureMeasure p)) :=
  {g | ∃ q a, IsFiniteSupportMixWeights q ∧ 0 ≤ a ∧ g = oddChiSqScoreLp p q a}

/-- Definitional equality for `oddChiSqTangentCone`. -/
lemma oddChiSqTangentCone_def (p : ℕ → ℝ) :
    oddChiSqTangentCone p =
      {g | ∃ q a, IsFiniteSupportMixWeights q ∧ 0 ≤ a ∧ g = oddChiSqScoreLp p q a} := rfl

@[simp, grind =]
theorem mem_oddChiSqTangentCone_iff {p : ℕ → ℝ} {g : Lp ℝ 2 (oddChiSqMixtureMeasure p)} :
    g ∈ oddChiSqTangentCone p ↔
      ∃ q a, IsFiniteSupportMixWeights q ∧ 0 ≤ a ∧ g = oddChiSqScoreLp p q a := Iff.rfl

/-- Every element of `oddChiSqTangentCone p` belongs to the semiparametric tangent set of
`oddChiSqModel` at `oddChiSqMixtureMeasure p`. -/
theorem oddChiSqTangentCone_subset_tangentSet {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    let _ : IsProbabilityMeasure (oddChiSqMixtureMeasure p) :=
      isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
    oddChiSqTangentCone p ⊆ tangentSet oddChiSqModel (oddChiSqMixtureMeasure p) := by
  intro _ g hg
  obtain ⟨q, a, hq, ha, rfl⟩ := mem_oddChiSqTangentCone_iff.mp hg
  exact (hasModelDQMScoreAt_oddChiSqSubmodel hp hq ha).mem_tangentSet

/-- Efficient influence function $\tilde{\kappa}_{P_p}(x) = (x - 1)/2 - \kappa(P_p)$. -/
noncomputable def oddChiSqEffInfluence (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  (x - 1) / 2 - oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)

/-- Definitional equality for `oddChiSqEffInfluence`. -/
lemma oddChiSqEffInfluence_def (p : ℕ → ℝ) (x : ℝ) :
    oddChiSqEffInfluence p x =
      (x - 1) / 2 - oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) := rfl

private lemma memLp_oddChiSqEffInfluence {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    MemLp (oddChiSqEffInfluence p) 2 (oddChiSqMixtureMeasure p) := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  have hid := memLp_id_oddChiSqMixtureMeasure_of_summable hp.nonneg hp.hasSum hp.summable_sq_mul
  have hsplit : oddChiSqEffInfluence p = fun x : ℝ ↦
      (1 / 2 : ℝ) * x - (1 / 2 + oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)) := by
    ext x; rw [oddChiSqEffInfluence_def]; ring
  rw [hsplit]; exact (hid.const_mul _).sub (memLp_const _)

/-- The $L^2(P_p)$ equivalence class of `oddChiSqEffInfluence p`. -/
noncomputable def oddChiSqEffInfluenceLp (p : ℕ → ℝ) : Lp ℝ 2 (oddChiSqMixtureMeasure p) := by
  classical
  exact if h : MemLp (oddChiSqEffInfluence p) 2 (oddChiSqMixtureMeasure p) then
    h.toLp (oddChiSqEffInfluence p)
  else 0

/-- Definitional equality for `oddChiSqEffInfluenceLp`. -/
lemma oddChiSqEffInfluenceLp_def (p : ℕ → ℝ) :
    oddChiSqEffInfluenceLp p = by
      classical
      exact if h : MemLp (oddChiSqEffInfluence p) 2 (oddChiSqMixtureMeasure p) then
        h.toLp (oddChiSqEffInfluence p)
      else 0 := rfl

/-- Almost-everywhere equality between `oddChiSqEffInfluenceLp p` and `oddChiSqEffInfluence p`. -/
theorem coeFn_oddChiSqEffInfluenceLp {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    (oddChiSqEffInfluenceLp p : ℝ → ℝ) =ᵐ[oddChiSqMixtureMeasure p] oddChiSqEffInfluence p := by
  have hmem := memLp_oddChiSqEffInfluence hp
  classical
  rw [oddChiSqEffInfluenceLp_def, dite_eq_left hmem]
  exact hmem.coeFn_toLp

private lemma norm_sq_eq_integral_sq {P : Measure ℝ} (f : Lp ℝ 2 P) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The efficient influence function `oddChiSqEffInfluence p` has zero expectation under
`oddChiSqMixtureMeasure p`. -/
theorem integral_oddChiSqEffInfluence_eq_zero {p : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) :
    ∫ x, oddChiSqEffInfluence p x ∂(oddChiSqMixtureMeasure p) = 0 := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  have hid_int :=
    (memLp_id_oddChiSqMixtureMeasure_of_summable hp.nonneg hp.hasSum hp.summable_sq_mul).integrable
      one_le_two
  have hsplit : oddChiSqEffInfluence p = fun x : ℝ ↦
      (1 / 2 : ℝ) * x - (1 / 2 + oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)) := by
    ext x; rw [oddChiSqEffInfluence_def]; ring
  rw [hsplit, integral_sub (hid_int.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul, oddChiSqMeanFunctional_def]; ring

/-- The squared $L^2(P_p)$ norm of `oddChiSqEffInfluenceLp p` equals the asymptotic variance
$v(P_p) + \kappa(P_p) + 1/2$. -/
theorem norm_sq_oddChiSqEffInfluenceLp_eq {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    ‖oddChiSqEffInfluenceLp p‖ ^ 2 =
      (∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k) +
        (∑' k : ℕ, (k : ℝ) * p k) + 1 / 2 := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  have hid := memLp_id_oddChiSqMixtureMeasure_of_summable hp.nonneg hp.hasSum hp.summable_sq_mul
  have hT_memLp : MemLp (fun x : ℝ ↦ (x - 1) / 2) 2 (oddChiSqMixtureMeasure p) := by
    simpa [div_eq_mul_inv] using (hid.sub (memLp_const 1)).mul_const (2 : ℝ)⁻¹
  rw [norm_sq_eq_integral_sq, ← variance_momentEstimator_oddChiSq hp,
    variance_eq_integral hT_memLp.aestronglyMeasurable.aemeasurable,
    integral_half_sub_one_eq_meanFunctional (hid.integrable one_le_two)]
  exact integral_congr_ae ((coeFn_oddChiSqEffInfluenceLp hp).mono fun _ hx ↦ by
    dsimp only; rw [hx, oddChiSqEffInfluence_def])

/-- Telescoping coefficients `a_k` approximating `oddChiSqEffInfluence p` in the span of
elementary score functions `g_{p, δ_k; 1}`. -/
noncomputable def oddChiSqEffInfluenceCoeff (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => -(oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) + 1 / 2) * p 0
  | k + 1 =>
      (1 / 2 : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) - 1) * p k -
        (oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) + 1 / 2) * p (k + 1)

private lemma sum_oddChiSqEffInfluenceCoeff_mul_pdf (p : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (N + 1), oddChiSqEffInfluenceCoeff p k * chiSquaredPDFReal (2 * k + 1) x =
      (x / 2) * (∑ k ∈ Finset.range N, p k * chiSquaredPDFReal (2 * k + 1) x) -
        (oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) + 1 / 2) *
          (∑ k ∈ Finset.range (N + 1), p k * chiSquaredPDFReal (2 * k + 1) x) := by
  induction N with
  | zero => simp [oddChiSqEffInfluenceCoeff]; ring
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]; nth_rw 2 [Finset.sum_range_succ]
      rw [Finset.sum_range_succ (fun k ↦ p k * chiSquaredPDFReal (2 * k + 1) x) (N + 1)]
      have hrec : (2 * (N : ℝ) + 1) * chiSquaredPDFReal (2 * ((N + 1 : ℕ) : ℝ) + 1) x =
          x * chiSquaredPDFReal (2 * (N : ℝ) + 1) x := by
        simpa only [Nat.cast_add, Nat.cast_one] using chiSquaredPDFReal_odd_recurrence N x
      rw [show oddChiSqEffInfluenceCoeff p (N + 1) = (1 / 2 : ℝ) * (2 * (N : ℝ) + 1) * p N -
          (oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) + 1 / 2) * p (N + 1) by
        rw [oddChiSqEffInfluenceCoeff]; push_cast; ring]
      calc _ = (x / 2 * ∑ k ∈ Finset.range N, p k * chiSquaredPDFReal (2 * ↑k + 1) x -
            (oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) + 1 / 2) *
              ∑ k ∈ Finset.range (N + 1), p k * chiSquaredPDFReal (2 * ↑k + 1) x) +
          ((1 / 2 : ℝ) * p N * ((2 * (N : ℝ) + 1) * chiSquaredPDFReal (2 * ↑(N + 1) + 1) x) -
            (oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) + 1 / 2) *
              (p (N + 1) * chiSquaredPDFReal (2 * ↑(N + 1) + 1) x)) := by ring
        _ = _ := by rw [hrec]; ring

private lemma sum_oddChiSqEffInfluenceCoeff (p : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), oddChiSqEffInfluenceCoeff p k =
      (∑ k ∈ Finset.range N, ((k : ℝ) + 1 / 2) * p k) -
        (oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) + 1 / 2) *
          (∑ k ∈ Finset.range (N + 1), p k) := by
  induction N with
  | zero => simp [oddChiSqEffInfluenceCoeff]; ring
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]; nth_rw 2 [Finset.sum_range_succ]
      rw [Finset.sum_range_succ p (N + 1), show oddChiSqEffInfluenceCoeff p (N + 1) =
        ((N : ℝ) + 1 / 2) * p N - (oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) + 1 / 2) *
          p (N + 1) by rw [oddChiSqEffInfluenceCoeff]; push_cast; ring]
      ring

private lemma oddChiSqMixturePDFReal_single (k : ℕ) (x : ℝ) :
    oddChiSqMixturePDFReal (Pi.single k (1 : ℝ)) x = chiSquaredPDFReal (2 * k + 1) x := by
  rw [oddChiSqMixturePDFReal_def, tsum_eq_single k]; · simp
  · intro j hj; simp [hj]

private lemma oddChiSqEffInfluenceCoeff_partial_sum_eq {p : ℕ → ℝ} (N : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ k ∈ Finset.range (N + 1),
        oddChiSqEffInfluenceCoeff p k * oddChiSqScore p (Pi.single k 1) 1 x =
      (x / 2) * ((∑ k ∈ Finset.range N, p k * chiSquaredPDFReal (2 * k + 1) x) /
          oddChiSqMixturePDFReal p x) -
        (oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) + 1 / 2) *
          ((∑ k ∈ Finset.range (N + 1), p k * chiSquaredPDFReal (2 * k + 1) x) /
            oddChiSqMixturePDFReal p x) -
        (∑ k ∈ Finset.range (N + 1), oddChiSqEffInfluenceCoeff p k) := by
  have hscore : ∀ k : ℕ, oddChiSqScore p (Pi.single k 1) 1 x =
      chiSquaredPDFReal (2 * k + 1) x / oddChiSqMixturePDFReal p x - 1 := fun k ↦ by
    rw [oddChiSqScore_of_pos p _ 1 hx, one_mul, oddChiSqMixturePDFReal_single]
  simp_rw [hscore, mul_sub, mul_one, ← mul_div_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_oddChiSqEffInfluenceCoeff_mul_pdf p N x]; ring

private lemma partial_sum_coeff_tendsto_zero {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, oddChiSqEffInfluenceCoeff p k) atTop (𝓝 0) := by
  let κ := oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k : ℝ) + 1 / 2) * p k)
      atTop (𝓝 (κ + 1 / 2)) := by
    have hs : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * p k) (κ + 1 / 2) := by
      have hsplit : (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * p k) =
          fun k : ℕ ↦ (k : ℝ) * p k + (1 / 2) * p k := by ext k; ring
      rw [hsplit, show κ = ∑' k : ℕ, (k : ℝ) * p k from oddChiSqMeanFunctional_eq_tsum hp]
      convert hp.summable_mul.hasSum.add (hp.hasSum.mul_left (1 / 2)) using 1; ring
    exact hs.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ ↦ (κ + 1 / 2) * ∑ k ∈ Finset.range (N + 1), p k)
      atTop (𝓝 (κ + 1 / 2)) := by
    simpa using (hp.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (κ + 1 / 2)
  have hdiff := h1.sub h2; rw [sub_self] at hdiff
  exact hdiff.congr fun N ↦ (sum_oddChiSqEffInfluenceCoeff p N).symm

private lemma partial_sum_coeff_bound {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    ∃ B : ℝ, ∀ N : ℕ, |∑ k ∈ Finset.range N, oddChiSqEffInfluenceCoeff p k| ≤ B := by
  have hbdd : ∀ᶠ N in atTop, |∑ k ∈ Finset.range N, oddChiSqEffInfluenceCoeff p k| < 1 := by
    simpa [Real.dist_eq, sub_zero] using
      (partial_sum_coeff_tendsto_zero hp).eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbdd
  let B0 : ℝ := (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun N ↦ |∑ k ∈ Finset.range N, oddChiSqEffInfluenceCoeff p k|)
  refine ⟨max 1 B0, fun N ↦ ?_⟩
  by_cases hNM : M ≤ N
  · exact (hM N hNM).le.trans (le_max_left 1 B0)
  · exact (Finset.le_sup' (fun j ↦ |∑ k ∈ Finset.range j, oddChiSqEffInfluenceCoeff p k|)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right 1 B0)

private lemma coeFn_sum_scoreLp {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) (N : ℕ) :
    ((∑ k ∈ Finset.range N,
        oddChiSqEffInfluenceCoeff p k • oddChiSqScoreLp p (Pi.single k 1) 1 :
        Lp ℝ 2 (oddChiSqMixtureMeasure p)) : ℝ → ℝ) =ᵐ[oddChiSqMixtureMeasure p]
      fun x ↦ ∑ k ∈ Finset.range N,
        oddChiSqEffInfluenceCoeff p k * oddChiSqScore p (Pi.single k 1) 1 x := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 _
  | succ N ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add _ (oddChiSqEffInfluenceCoeff p N • oddChiSqScoreLp p
          (Pi.single N 1) 1), ih,
        Lp.coeFn_smul (oddChiSqEffInfluenceCoeff p N) (oddChiSqScoreLp p (Pi.single N 1) 1),
        coeFn_oddChiSqScoreLp hp (isFiniteSupportMixWeights_single N) 1] with x hxadd hxih hxs hxc
      rw [hxadd, Pi.add_apply, hxih, hxs, Pi.smul_apply, smul_eq_mul, hxc, Finset.sum_range_succ]

private lemma oddChiSqEffInfluence_dom_bound {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p)
    {B : ℝ} (hB : ∀ N, |∑ k ∈ Finset.range N, oddChiSqEffInfluenceCoeff p k| ≤ B)
    (N : ℕ) {x : ℝ} (hx : 0 < x) :
    (∑ k ∈ Finset.range N, oddChiSqEffInfluenceCoeff p k * oddChiSqScore p (Pi.single k 1) 1 x -
      oddChiSqEffInfluence p x) ^ 2 ≤
      (x + 2 * |oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)| + 1 + B) ^ 2 := by
  let κ := oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)
  have hsum_x := summable_mul_chiSquaredPDFReal (abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum) x
  have hv_pos : 0 < oddChiSqMixturePDFReal p x := oddChiSqMixturePDFReal_pos hp hx
  let V : ℕ → ℝ := fun M ↦
    (∑ k ∈ Finset.range M, p k * chiSquaredPDFReal (2 * k + 1) x) / oddChiSqMixturePDFReal p x
  have hV_le : ∀ M : ℕ, 0 ≤ V M ∧ V M ≤ 1 := fun M ↦
    ⟨div_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hp.nonneg k) (chiSquaredPDFReal_nonneg (by positivity) x)) hv_pos.le,
      (div_le_one hv_pos).mpr (oddChiSqMixturePDFReal_def p x ▸
        hsum_x.sum_le_tsum (Finset.range M) fun k _ ↦
          mul_nonneg (hp.nonneg k) (chiSquaredPDFReal_nonneg (by positivity) x))⟩
  have hSN_abs : |∑ k ∈ Finset.range N,
      oddChiSqEffInfluenceCoeff p k * oddChiSqScore p (Pi.single k 1) 1 x| ≤
      x / 2 + |κ| + 1 / 2 + B := by
    cases N with
    | zero => simp; linarith [hx.le, abs_nonneg κ, (abs_nonneg _).trans (hB 0)]
    | succ M =>
        rw [oddChiSqEffInfluenceCoeff_partial_sum_eq M hx]
        obtain ⟨hV0, hV1⟩ := hV_le M; obtain ⟨hV10, hV11⟩ := hV_le (M + 1)
        have ht1 : |(x / 2) * V M| ≤ x / 2 := by
          rw [abs_of_nonneg (mul_nonneg (by linarith) hV0)]; nlinarith
        have ht2 : |(κ + 1 / 2) * V (M + 1)| ≤ |κ| + 1 / 2 := by
          rw [abs_mul, abs_of_nonneg hV10]
          have hκ1 : |κ + 1 / 2| * V (M + 1) ≤ |κ + 1 / 2| :=
            (mul_le_mul_of_nonneg_left hV11 (abs_nonneg _)).trans_eq (mul_one _)
          linarith [abs_add_le κ (1 / 2), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        have h1 := abs_sub ((x / 2) * V M - (κ + 1 / 2) * V (M + 1))
          (∑ k ∈ Finset.range (M + 1), oddChiSqEffInfluenceCoeff p k)
        linarith [hB (M + 1), abs_sub ((x / 2) * V M) ((κ + 1 / 2) * V (M + 1))]
  have h_eff_abs : |oddChiSqEffInfluence p x| ≤ x / 2 + 1 / 2 + |κ| := by
    rw [oddChiSqEffInfluence_def]
    have h2 : |(x - 1) / 2| ≤ x / 2 + 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub x 1, abs_of_pos hx, show |(1 : ℝ)| = 1 by norm_num]
    linarith [abs_sub ((x - 1) / 2) κ]
  have hdiff_abs : |∑ k ∈ Finset.range N, oddChiSqEffInfluenceCoeff p k *
      oddChiSqScore p (Pi.single k 1) 1 x - oddChiSqEffInfluence p x| ≤ x + 2 * |κ| + 1 + B :=
    (abs_sub _ _).trans (by linarith)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2

/-- Pointwise convergence on `(0, ∞)` and $L^2(P_p)$ convergence of the telescoping finite linear
combinations of single-component scores to `oddChiSqEffInfluenceLp p`, placing it in the closure
of the span of `oddChiSqTangentCone p`. -/
theorem oddChiSqEffInfluenceLp_mem_closure_span_tangentCone {p : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) :
    (∀ x : ℝ, 0 < x →
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          oddChiSqEffInfluenceCoeff p k * oddChiSqScore p (Pi.single k 1) 1 x)
        atTop (𝓝 (oddChiSqEffInfluence p x))) ∧
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        oddChiSqEffInfluenceCoeff p k • oddChiSqScoreLp p (Pi.single k 1) 1)
      atTop (𝓝 (oddChiSqEffInfluenceLp p)) ∧
    oddChiSqEffInfluenceLp p ∈ (Submodule.span ℝ (oddChiSqTangentCone p)).topologicalClosure := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  let κ := oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)
  have hbp := abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum
  have hpt : ∀ x : ℝ, 0 < x →
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          oddChiSqEffInfluenceCoeff p k * oddChiSqScore p (Pi.single k 1) 1 x)
        atTop (𝓝 (oddChiSqEffInfluence p x)) := by
    intro x hx; rw [← tendsto_add_atTop_iff_nat 1]
    have hV : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, p k * chiSquaredPDFReal (2 * k + 1) x) /
        oddChiSqMixturePDFReal p x) atTop (𝓝 1) := by
      have hlim := ((summable_mul_chiSquaredPDFReal hbp x).hasSum.tendsto_sum_nat).div_const
        (oddChiSqMixturePDFReal p x)
      rwa [← oddChiSqMixturePDFReal_def, div_self (oddChiSqMixturePDFReal_pos hp hx).ne'] at hlim
    have hlim_all := ((hV.const_mul (x / 2)).sub
      ((hV.comp (tendsto_add_atTop_nat 1)).const_mul (κ + 1 / 2))).sub
      ((tendsto_add_atTop_iff_nat 1).mpr (partial_sum_coeff_tendsto_zero hp))
    rw [show (x / 2) * 1 - (κ + 1 / 2) * 1 - 0 = oddChiSqEffInfluence p x from by
      rw [oddChiSqEffInfluence_def]; ring] at hlim_all
    exact hlim_all.congr fun N ↦ (oddChiSqEffInfluenceCoeff_partial_sum_eq N hx).symm
  have hL2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      oddChiSqEffInfluenceCoeff p k • oddChiSqScoreLp p (Pi.single k 1) 1)
      atTop (𝓝 (oddChiSqEffInfluenceLp p)) := by
    obtain ⟨B, hB⟩ := partial_sum_coeff_bound hp
    let bound : ℝ → ℝ := fun x ↦ (x + 2 * |κ| + 1 + B) ^ 2
    let S : ℕ → ℝ → ℝ := fun N x ↦
      ∑ k ∈ Finset.range N, oddChiSqEffInfluenceCoeff p k * oddChiSqScore p (Pi.single k 1) 1 x
    have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (fun x ↦ (S N x - oddChiSqEffInfluence p x) ^ 2)
        (oddChiSqMixtureMeasure p) := fun N ↦
      (((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (Measurable.ite measurableSet_Ioi
        (measurable_const.mul (((measurable_oddChiSqMixturePDFReal ⟨1, fun j ↦ by
          by_cases hj : j = k <;> simp [hj]⟩).div
          (measurable_oddChiSqMixturePDFReal hbp)).sub measurable_const))
        measurable_const)).sub ((measurable_id.sub measurable_const).div_const 2 |>.sub
          measurable_const)).pow_const 2).aestronglyMeasurable
    have hL2_sq := tendsto_integral_of_dominated_convergence bound hS_meas
      ((((memLp_id_oddChiSqMixtureMeasure_of_summable hp.nonneg hp.hasSum
          hp.summable_sq_mul).add (memLp_const (2 * |κ| + 1 + B))).integrable_sq).congr
        (ae_of_all _ fun x ↦ by dsimp [bound]; ring))
      (fun N ↦ (ae_pos_oddChiSqMixtureMeasure p).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact oddChiSqEffInfluence_dom_bound hp hB N hx)
      ((ae_pos_oddChiSqMixtureMeasure p).mono fun x hx ↦ by
        simpa using ((hpt x hx).sub_const (oddChiSqEffInfluence p x)).pow 2)
    simp only [integral_zero] at hL2_sq
    have hnorm_sq : ∀ N : ℕ, ‖(∑ k ∈ Finset.range N,
          oddChiSqEffInfluenceCoeff p k • oddChiSqScoreLp p (Pi.single k 1) 1) -
        oddChiSqEffInfluenceLp p‖ ^ 2 =
        ∫ x, (S N x - oddChiSqEffInfluence p x) ^ 2 ∂oddChiSqMixtureMeasure p := fun N ↦ by
      rw [norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub _ (oddChiSqEffInfluenceLp p), coeFn_sum_scoreLp hp N,
        coeFn_oddChiSqEffInfluenceLp hp] with x hxsub hxS hxE
      rw [hxsub, Pi.sub_apply, hxS, hxE]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hL2_sq
    rw [Real.sqrt_zero] at hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun N ↦ by
      simp [← hnorm_sq N, Real.sqrt_sq (norm_nonneg _)])
  refine ⟨hpt, hL2, mem_closure_of_tendsto hL2 (Eventually.of_forall fun N ↦ ?_)⟩
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨Pi.single k 1, 1, isFiniteSupportMixWeights_single k, zero_le_one, rfl⟩)

/-- `oddChiSqEffInfluenceLp p` belongs to the semiparametric tangent space of `oddChiSqModel` at
`oddChiSqMixtureMeasure p`. -/
theorem oddChiSqEffInfluenceLp_mem_semiparametricTangentSpace {p : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) :
    let _ : IsProbabilityMeasure (oddChiSqMixtureMeasure p) :=
      isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
    oddChiSqEffInfluenceLp p ∈
      semiparametricTangentSpace oddChiSqModel (oddChiSqMixtureMeasure p) := by
  intro _; rw [semiparametricTangentSpace_def]
  exact Submodule.topologicalClosure_mono
    (Submodule.span_mono (oddChiSqTangentCone_subset_tangentSet hp))
    (oddChiSqEffInfluenceLp_mem_closure_span_tangentCone hp).2.2

private lemma integrable_and_integral_pdf_mul_effInfluence {p r : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hr0 : ∀ k, 0 ≤ r k) (hr1 : HasSum r 1)
    (hr1m : Summable (fun k : ℕ ↦ (k : ℝ) * r k))
    (hr2m : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * r k)) :
    Integrable (fun x : ℝ ↦ oddChiSqMixturePDFReal r x * oddChiSqEffInfluence p x) volume ∧
      ∫ x : ℝ, oddChiSqMixturePDFReal r x * oddChiSqEffInfluence p x =
        (∑' k : ℕ, (k : ℝ) * r k) - (∑' k : ℕ, (k : ℝ) * p k) := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hr0 hr1
  have hbr := abs_bound_of_nonneg_hasSum hr0 hr1
  have hsplit : oddChiSqEffInfluence p = fun x : ℝ ↦
      (1 / 2 : ℝ) * x - (1 / 2 + oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)) := by
    ext x; rw [oddChiSqEffInfluence_def]; ring
  have hidr := memLp_id_oddChiSqMixtureMeasure_of_summable hr0 hr1 hr2m
  have hr_memLp : MemLp (oddChiSqEffInfluence p) 2 (oddChiSqMixtureMeasure r) := by
    rw [hsplit]; exact (hidr.const_mul _).sub (memLp_const _)
  refine ⟨((integrable_withDensity_ofReal_iff (μ := (volume : Measure ℝ))
      (measurable_oddChiSqMixturePDFReal hbr).aemeasurable
      (ae_of_all _ (oddChiSqMixturePDFReal_nonneg hr0))).mp
      (by rw [← oddChiSqMixtureMeasure_eq_withDensity hr0 hr1.summable]
          exact hr_memLp.integrable one_le_two)).congr (ae_of_all _ fun x ↦ smul_eq_mul _ _), ?_⟩
  have h1 := integral_withDensity_ofReal (μ := (volume : Measure ℝ))
    (measurable_oddChiSqMixturePDFReal hbr).aemeasurable
    (ae_of_all _ (oddChiSqMixturePDFReal_nonneg hr0)) (oddChiSqEffInfluence p)
  simp only [smul_eq_mul] at h1
  rw [← h1, ← oddChiSqMixtureMeasure_eq_withDensity hr0 hr1.summable, hsplit,
    integral_sub ((hidr.integrable one_le_two).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hκr := oddChiSqMeanFunctional_eq_tsum_of_summable hr0 hr1 hr1m hr2m
  rw [oddChiSqMeanFunctional_def] at hκr
  linarith [oddChiSqMeanFunctional_eq_tsum hp]

/-- Exact pathwise increment identity along `oddChiSqSubmodel`:
$\kappa(P_{p,q;a,t}) - \kappa(P_p) = t \int \tilde{\kappa}_{P_p}\,g_{p,q;a}\,\mathrm{d}P_p$
whenever all tilted weights $p_k + a t (q_k - p_k)$ remain strictly positive. -/
theorem oddChiSqMeanFunctional_sub_eq_mul_integral {p q : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hq : IsFiniteSupportMixWeights q)
    {a t : ℝ} (ht : ∀ k, 0 < p k + a * t * (q k - p k)) :
    oddChiSqMeanFunctional (oddChiSqSubmodel p q a t) -
        oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) =
      t * ∫ x, oddChiSqEffInfluence p x * oddChiSqScore p q a x ∂(oddChiSqMixtureMeasure p) := by
  let pt : ℕ → ℝ := fun k ↦ p k + a * t * (q k - p k)
  have hpt : IsPositiveFiniteVarMixWeights pt := ⟨ht, by
      rw [show pt = fun k ↦ (1 - a * t) * p k + (a * t) * q k from by ext k; dsimp [pt]; ring]
      convert (hp.hasSum.mul_left (1 - a * t)).add (hq.hasSum.mul_left (a * t)) using 1; ring, by
      rw [show (fun k : ℕ ↦ (k : ℝ) ^ 2 * pt k) = fun k : ℕ ↦
          (1 - a * t) * ((k : ℝ) ^ 2 * p k) + (a * t) * ((k : ℝ) ^ 2 * q k) from by
        ext k; dsimp [pt]; ring]
      exact (hp.summable_sq_mul.mul_left _).add
        ((hq.summable_mul (fun k : ℕ ↦ (k : ℝ) ^ 2)).mul_left _)⟩
  have hq1 : Summable (fun k : ℕ ↦ (k : ℝ) * q k) := hq.summable_mul (fun k : ℕ ↦ (k : ℝ))
  have hlhs : oddChiSqMeanFunctional (oddChiSqSubmodel p q a t) -
      oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) =
        t * (a * ((∑' k : ℕ, (k : ℝ) * q k) - (∑' k : ℕ, (k : ℝ) * p k))) := by
    rw [oddChiSqSubmodel_def, oddChiSqMeanFunctional_eq_tsum hpt, oddChiSqMeanFunctional_eq_tsum hp,
      show (fun k : ℕ ↦ (k : ℝ) * pt k) = fun k : ℕ ↦
        (k : ℝ) * p k + (a * t) * ((k : ℝ) * q k - (k : ℝ) * p k) from by ext k; dsimp [pt]; ring,
      Summable.tsum_add hp.summable_mul ((hq1.sub hp.summable_mul).mul_left (a * t)),
      tsum_mul_left, Summable.tsum_sub hq1 hp.summable_mul]; ring
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  obtain ⟨hint_q, hIq⟩ := integrable_and_integral_pdf_mul_effInfluence hp hq.nonneg hq.hasSum hq1
    (hq.summable_mul (fun k : ℕ ↦ (k : ℝ) ^ 2))
  obtain ⟨hint_p, hIp⟩ := integrable_and_integral_pdf_mul_effInfluence hp hp.nonneg hp.hasSum
    hp.summable_mul hp.summable_sq_mul
  rw [hlhs]; congr 1
  rw [oddChiSqMixtureMeasure_eq_withDensity hp.nonneg hp.summable, integral_withDensity_ofReal
    (measurable_oddChiSqMixturePDFReal
      (abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum)).aemeasurable
    (ae_of_all _ (oddChiSqMixturePDFReal_nonneg hp.nonneg))]
  have hfun_eq : (fun x : ℝ ↦ oddChiSqMixturePDFReal p x •
        (oddChiSqEffInfluence p x * oddChiSqScore p q a x)) =
      fun x : ℝ ↦ a * (oddChiSqMixturePDFReal q x * oddChiSqEffInfluence p x -
        oddChiSqMixturePDFReal p x * oddChiSqEffInfluence p x) := by
    ext x; rw [smul_eq_mul]
    by_cases hx : 0 < x
    · rw [oddChiSqScore_of_pos p q a hx]; field_simp [(oddChiSqMixturePDFReal_pos hp hx).ne']
    · have hxle : x ≤ 0 := not_lt.mp hx
      simp [oddChiSqMixturePDFReal_of_nonpos p hxle, oddChiSqMixturePDFReal_of_nonpos q hxle]
  rw [hfun_eq, integral_const_mul, integral_sub hint_q hint_p, hIq, hIp]; ring

/-- Pathwise differentiability of `oddChiSqMeanFunctional` along every tangent-cone submodel
`oddChiSqSubmodel p q a` with gradient `oddChiSqEffInfluenceLp p`. -/
theorem tendsto_oddChiSqMeanFunctional_submodel {p q : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) (hq : IsFiniteSupportMixWeights q)
    {a : ℝ} (ha : 0 ≤ a) :
    Tendsto
      (fun t : ℝ ↦ t⁻¹ * (oddChiSqMeanFunctional (oddChiSqSubmodel p q a t) -
        oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)))
      (𝓝[≠] 0) (𝓝 ⟪oddChiSqEffInfluenceLp p, oddChiSqScoreLp p q a⟫_ℝ) := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  obtain ⟨c, hc1, hc_le⟩ := exists_bound_mixWeights_div hp hq
  have hinner_eq : ⟪oddChiSqEffInfluenceLp p, oddChiSqScoreLp p q a⟫_ℝ =
      ∫ x, oddChiSqEffInfluence p x * oddChiSqScore p q a x ∂(oddChiSqMixtureMeasure p) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_oddChiSqEffInfluenceLp hp, coeFn_oddChiSqScoreLp hp hq a] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [hinner_eq]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
      (by positivity : 0 < (2 * (a + 1) * c)⁻¹)), self_mem_nhdsWithin] with t ht_ball ht_ne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
  rw [oddChiSqMeanFunctional_sub_eq_mul_integral hp hq
    (oddChiSqMixWeights_tilt_valid hp hq ha hc1 hc_le ht_ball).1]
  have ht0 : t ≠ 0 := ht_ne; field_simp [ht0]

/-- The semiparametric efficiency variance lower bound over the linear span of
`oddChiSqTangentCone p` equals `‖oddChiSqEffInfluenceLp p‖ ^ 2`. -/
theorem semiparametricEfficiencyBound_eq_norm_sq {p : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) :
    sSup { (⟪oddChiSqEffInfluenceLp p, g⟫_ℝ) ^ 2 / ‖g‖ ^ 2 |
      (g : Lp ℝ 2 (oddChiSqMixtureMeasure p))
      (_ : g ∈ Submodule.span ℝ (oddChiSqTangentCone p)) (_ : g ≠ 0) } =
      ‖oddChiSqEffInfluenceLp p‖ ^ 2 := by
  let ψ := oddChiSqEffInfluenceLp p
  let S : Set ℝ := { (⟪ψ, g⟫_ℝ) ^ 2 / ‖g‖ ^ 2 | (g : Lp ℝ 2 (oddChiSqMixtureMeasure p))
    (_ : g ∈ Submodule.span ℝ (oddChiSqTangentCone p)) (_ : g ≠ 0) }
  have hψ_pos : 0 < ‖ψ‖ := by
    have hsq_pos : 0 < ‖ψ‖ ^ 2 := by
      rw [norm_sq_oddChiSqEffInfluenceLp_eq hp]
      have h1 : 0 ≤ ∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k :=
        tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (hp.nonneg k)
      have h2 : 0 ≤ ∑' k : ℕ, (k : ℝ) * p k :=
        tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hp.nonneg k)
      linarith
    exact lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm (sq_pos_iff.mp hsq_pos))
  have hbound : ∀ y ∈ S, y ≤ ‖ψ‖ ^ 2 := by
    rintro _ ⟨g, _, hg_ne, rfl⟩
    rw [div_le_iff₀ (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hg_ne))]
    calc (⟪ψ, g⟫_ℝ) ^ 2 = |⟪ψ, g⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖ψ‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ψ g) 2
      _ = ‖ψ‖ ^ 2 * ‖g‖ ^ 2 := by ring
  let seq : ℕ → Lp ℝ 2 (oddChiSqMixtureMeasure p) := fun N ↦
    ∑ k ∈ Finset.range N, oddChiSqEffInfluenceCoeff p k • oddChiSqScoreLp p (Pi.single k 1) 1
  have hseq_mem : ∀ N, seq N ∈ Submodule.span ℝ (oddChiSqTangentCone p) := fun N ↦
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨Pi.single k 1, 1, isFiniteSupportMixWeights_single k, zero_le_one, rfl⟩)
  have hseq_lim : Tendsto seq atTop (𝓝 ψ) :=
    (oddChiSqEffInfluenceLp_mem_closure_span_tangentCone hp).2.1
  have hseq_ne : ∀ᶠ N in atTop, seq N ≠ 0 :=
    hseq_lim.eventually (isOpen_ne.mem_nhds (norm_ne_zero_iff.mp hψ_pos.ne'))
  obtain ⟨N0, hN0⟩ := hseq_ne.exists
  refine le_antisymm (csSup_le ⟨_, seq N0, hseq_mem N0, hN0, rfl⟩ hbound) ?_
  have hnum : Tendsto (fun N ↦ (⟪ψ, seq N⟫_ℝ) ^ 2) atTop (𝓝 ((‖ψ‖ ^ 2) ^ 2)) := by
    have hi := (tendsto_const_nhds (x := ψ)).inner (𝕜 := ℝ) hseq_lim
    rw [real_inner_self_eq_norm_sq] at hi; exact hi.pow 2
  have hq := hnum.div (hseq_lim.norm.pow 2) (sq_pos_iff.mpr hψ_pos.ne').ne'
  rw [show (‖ψ‖ ^ 2) ^ 2 / ‖ψ‖ ^ 2 = ‖ψ‖ ^ 2 by field_simp [hψ_pos.ne']] at hq
  exact le_of_tendsto hq
    (hseq_ne.mono fun N hN ↦ le_csSup ⟨‖ψ‖ ^ 2, hbound⟩ ⟨seq N, hseq_mem N, hN, rfl⟩)

/-- **Asymptotic efficiency of the moment estimator**: at every $P_p \in \mathcal{P}_0$,
1. `oddChiSqEffInfluenceLp p` lies in the closed span of `oddChiSqTangentCone p` and in
   `semiparametricTangentSpace oddChiSqModel (oddChiSqMixtureMeasure p)`;
2. `oddChiSqMeanFunctional` is pathwise differentiable along every tangent-cone submodel
   `oddChiSqSubmodel p q a` with gradient `oddChiSqEffInfluenceLp p`;
3. the semiparametric efficiency lower bound equals `‖oddChiSqEffInfluenceLp p‖ ^ 2`, matching
   $v(P_p) + \kappa(P_p) + 1/2$; and
4. for i.i.d. observations `X` from $P_p$, $T_n = (\bar{X}_n - 1)/2$ is unbiased (`T_{n+1}`),
   admits the exact linear influence expansion with `oddChiSqEffInfluence p`, and converges in
   distribution at rate $\sqrt{n}$ to $N(0, \| \tilde{\kappa}_{P_p} \|_{L^2(P_p)}^2)$. -/
theorem asymptoticEfficiency_momentEstimator_oddChiSq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P₀)
    (hlaw : ∀ i, HasLaw (X i) (oddChiSqMixtureMeasure p) P₀)
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 ⟨‖oddChiSqEffInfluenceLp p‖ ^ 2, sq_nonneg _⟩) P') :
    let _ : IsProbabilityMeasure (oddChiSqMixtureMeasure p) :=
      isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
    (oddChiSqEffInfluenceLp p ∈ (Submodule.span ℝ (oddChiSqTangentCone p)).topologicalClosure ∧
      oddChiSqEffInfluenceLp p ∈
        semiparametricTangentSpace oddChiSqModel (oddChiSqMixtureMeasure p)) ∧
    (∀ (q : ℕ → ℝ) (a : ℝ), IsFiniteSupportMixWeights q → 0 ≤ a →
      Tendsto (fun t : ℝ ↦ t⁻¹ * (oddChiSqMeanFunctional (oddChiSqSubmodel p q a t) -
          oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)))
        (𝓝[≠] 0) (𝓝 ⟪oddChiSqEffInfluenceLp p, oddChiSqScoreLp p q a⟫_ℝ)) ∧
    (sSup { (⟪oddChiSqEffInfluenceLp p, g⟫_ℝ) ^ 2 / ‖g‖ ^ 2 |
        (g : Lp ℝ 2 (oddChiSqMixtureMeasure p))
        (_ : g ∈ Submodule.span ℝ (oddChiSqTangentCone p)) (_ : g ≠ 0) } =
        ‖oddChiSqEffInfluenceLp p‖ ^ 2 ∧
      ‖oddChiSqEffInfluenceLp p‖ ^ 2 =
        (∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k) +
          (∑' k : ℕ, (k : ℝ) * p k) + 1 / 2) ∧
    ((∀ n : ℕ,
        ∫ ω, (((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1), X i ω) - 1) / 2 ∂P₀ =
          oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)) ∧
      (∀ (n : ℕ) (ω : Ω),
        (((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1), X i ω) - 1) / 2 -
            oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), oddChiSqEffInfluence p (X i ω)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
          ((((n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω) - 1) / 2) -
            oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)))
        atTop Y (fun _ ↦ P₀) P') := by
  intro _
  have hnorm_sq := norm_sq_oddChiSqEffInfluenceLp_eq hp
  have hvar_nn : (⟨(∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k) +
        (∑' k : ℕ, (k : ℝ) * p k) + 1 / 2, add_nonneg (add_nonneg
          (tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (hp.nonneg k))
          (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hp.nonneg k)))
          (by positivity)⟩ : ℝ≥0) = ⟨‖oddChiSqEffInfluenceLp p‖ ^ 2, sq_nonneg _⟩ := by
    ext; exact hnorm_sq.symm
  have hclt := tendstoInDistribution_momentEstimator_oddChiSq hp hindep hlaw (by rwa [hvar_nn])
  refine ⟨⟨(oddChiSqEffInfluenceLp_mem_closure_span_tangentCone hp).2.2,
      oddChiSqEffInfluenceLp_mem_semiparametricTangentSpace hp⟩,
    fun q a hq ha ↦ tendsto_oddChiSqMeanFunctional_submodel hp hq ha,
    ⟨semiparametricEfficiencyBound_eq_norm_sq hp, hnorm_sq⟩, hclt.1, fun n ω ↦ ?_, hclt.2⟩
  have hsum : ∑ i ∈ Finset.range (n + 1), oddChiSqEffInfluence p (X i ω) =
      (∑ i ∈ Finset.range (n + 1), X i ω - ((n + 1 : ℕ) : ℝ)) / 2 -
        ((n + 1 : ℕ) : ℝ) * oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) := by
    simp only [oddChiSqEffInfluence_def, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum]; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

end AsymptoticEfficiency

end Papers.arxiv_2206_11094
