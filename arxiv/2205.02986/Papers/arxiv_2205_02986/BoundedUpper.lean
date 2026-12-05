module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.MercerRKHS
public import PaperLib.Probability.Concentration.MatrixBernstein.Operator
public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm
public import PaperLib.Probability.EmpiricalProcess.Bousquet
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# High-Probability Upper Bounds for Unweighted Kernel Ridge Regression under Covariate Shift

This module formalizes the concentration prerequisites, population and empirical covariance
operator comparisons, and high-probability $L^2(Q)$ prediction error bounds for unweighted kernel
ridge regression under both uniformly bounded and second-moment bounded likelihood ratios under
standard Lean axioms:

1. **Auxiliary concentration inequalities**: empirical-average dimension-free operator Bernstein
   concentration on separable Hilbert spaces (`operator_bernstein`), Klein–Rio / Bousquet upper
   tail concentration for suprema of centered uniformly bounded empirical processes
   (`talagrand_empirical_process`), and a finite-space counterexample showing that replacing the
   uniform envelope by the variance proxy in the linear denominator term fails
   (`not_talagrand_variance_typo`).
2. **Good covariance event and basic covariance bounds**: the regularized operator event
   `goodEventBounded`, its measurability (`measurableSet_goodEventBounded`), deterministic
   target-to-source domination (`lintegral_sq_ge_of_isBoundedLR`,
   `targetCovOp_le_covOp_of_isBoundedLR`), dimension-free concentration of `goodEventBounded`
   (`measureReal_goodEventBounded_ge`), and the combined covariance comparison (`lemBasicCov`).
3. **Unweighted KRR under bounded likelihood ratios**: general master bound with explicit
   constants (`unweightedKRR_bounded_upper`) and consequences for regular, finite-rank, and
   polynomially decaying Mercer spectra (`unweightedKRR_bounded_regular`,
   `unweightedKRR_bounded_finiteRank`, `unweightedKRR_bounded_polyDecay`).
4. **Unweighted KRR under moment-bounded likelihood ratios**: regularized Loewner domination
   (`targetCovOp_le_covOp_add_smul_of_isMomentBoundedLR`) and consistency at the $n^{-1/3}$ rate
   (`unweightedKRR_momentBounded_upper`).
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Auxiliary Concentration Inequalities -/

/-- Dimension-free empirical-average operator Bernstein inequality for independent centered
bounded self-adjoint random operators on a separable real Hilbert space. -/
theorem operator_bernstein {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {Z : Fin n → Ω → H →L[ℝ] H} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hZ_sa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Z i ω))
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ L)
    {V : H →L[ℝ] H} (hV_pos : 0 ≤ V) (hV_tc : V.nuclearENorm < ⊤)
    (hV_le : ∀ i, ∫ ω, (Z i ω ∘L Z i ω) ∂μ ≤ V)
    (hV_norm : ∀ i, ‖∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ ≤ R)
    {t : ℝ} (ht : Real.sqrt (R / (n : ℝ)) + L / (3 * (n : ℝ)) ≤ t) :
    μ.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖} ≤
      (28 * V.operatorTrace / R) *
        Real.exp (-((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3)) := by
  have h := ProbabilityTheory.operator_bernstein_norm_avg_minsker hn hZ_ind hZ_meas hL.le hR
    hZ_sa hZ_mean hZ_bdd hV_pos hV_tc hV_le hV_norm ht
  rwa [mul_div_assoc]

/-- Upper-tail Talagrand / Klein–Rio concentration inequality for the supremum of a countable
nonempty class of centered measurable functions uniformly bounded in absolute value by `b`. -/
theorem talagrand_empirical_process {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → S}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ) [Countable ι] [Nonempty ι]
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j)) {b : ℝ} (hb : 0 ≤ b)
    (hbound : ∀ j x, |f j x| ≤ b) (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0)
    {t : ℝ} (ht : 0 < t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
    let v_sq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤
      Real.exp (-(t ^ 2 / (2 * (v_sq + 2 * b * ∫ ω', Z ω' ∂μ) + 3 * b * t))) := by
  intro Z v_sq
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ by
      have h0 : ∀ j, ∑ i, f j (X i ω) = 0 := fun j ↦
        Finset.sum_eq_zero fun i _ ↦ abs_nonpos_iff.mp (hbound j (X i ω))
      simp [Z, h0]
    have he : {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} = ∅ := by ext ω; simp [hZ0]; linarith
    rw [he, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hbous := ProbabilityTheory.measureReal_iSup_sum_ge_le_bousquet hX h_indep hf hb
      hbound hmean ht.le
    obtain ⟨hEZ_nn, hv_nn⟩ :=
      ProbabilityTheory.integral_iSup_sum_nonneg_and_var_nonneg hX hf hbound hmean
    refine hbous.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hden_pos : 0 < 2 * (v_sq + 2 * b * ∫ ω', Z ω' ∂μ) + (2 / 3) * b * t := by positivity
    have hden_le :
        2 * (v_sq + 2 * b * ∫ ω', Z ω' ∂μ) + (2 / 3) * b * t ≤
          2 * (v_sq + 2 * b * ∫ ω', Z ω' ∂μ) + 3 * b * t := by nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le

/-- Concrete counterexample showing that replacing the uniform envelope `b` by the variance
scale `√v_sq` in the linear denominator term of `talagrand_empirical_process` fails on a
two-point probability space even for a singleton centered bounded class with `n = 1`. -/
theorem not_talagrand_variance_typo :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Fin 1 → Bool → Bool)
      (f : Unit → Bool → ℝ) (b t : ℝ),
      (∀ i, Measurable (X i)) ∧
      iIndepFun X μ ∧
      (∀ j, Measurable (f j)) ∧
      0 < b ∧
      (∀ j x, |f j x| ≤ b) ∧
      (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) ∧
      0 < t ∧
      let Z : Bool → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
      let v_sq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
      Real.exp
          (-(t ^ 2 / (2 * (v_sq + 2 * Real.sqrt v_sq * ∫ ω', Z ω' ∂μ) +
            3 * Real.sqrt v_sq * t))) <
        μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} := by
  let p : ℝ := 1 / 10000
  let μ : Measure Bool :=
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
  have hp0 : 0 ≤ p := by dsimp [p]; norm_num
  have hp1 : 0 ≤ 1 - p := by dsimp [p]; norm_num
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_add hp0 hp1]
    norm_num⟩
  let X : Fin 1 → Bool → Bool := fun _ ω ↦ ω
  let f : Unit → Bool → ℝ := fun _ x ↦ if x then 9999 / 100 else -1 / 100
  have hindep : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets _
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i₀, hi₀⟩
    · simp [-Bool.univ_eq]
    · have hs : s = {i₀} := by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim j i₀, fun h ↦ h ▸ hi₀⟩
      subst hs; simp
  have hint_bool (g : Bool → ℝ) : ∫ ω, g ω ∂μ = p * g true + (1 - p) * g false := by
    rw [show μ = _ from rfl,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hp1, smul_eq_mul, smul_eq_mul]
  have hmean : ∀ j (i : Fin 1), ∫ ω, f j (X i ω) ∂μ = 0 := fun _ _ ↦ by
    rw [hint_bool]; dsimp [p, X, f]; norm_num
  refine ⟨μ, hprob, X, f, 100, 99, fun _ ↦ measurable_id, hindep,
    fun _ ↦ measurable_of_finite _, by norm_num,
    fun _ x ↦ by cases x <;> dsimp [f] <;> norm_num, hmean, by norm_num, ?_⟩
  dsimp only
  let Z : Bool → ℝ := fun ω ↦ ⨆ j : Unit, ∑ i : Fin 1, f j (X i ω)
  let v_sq : ℝ := ⨆ j : Unit, ∑ i : Fin 1, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
  have hZ_eq : ∀ ω, Z ω = f () ω := fun ω ↦ by simp [Z, X]
  have hEZ : ∫ ω', Z ω' ∂μ = 0 := by rw [funext hZ_eq]; exact hmean () 0
  have hv_eq : v_sq = 9999 / 10000 := by
    simp only [v_sq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ciSup_unique]
    rw [hint_bool (fun ω ↦ f () (X 0 ω) ^ 2)]; dsimp [p, X, f]; norm_num
  have hset : {ω : Bool | ∫ ω', Z ω' ∂μ + 99 ≤ Z ω} = {true} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [hEZ, zero_add, hZ_eq]; cases ω <;> simp [f] <;> norm_num
  have hprob_true : μ.real {true} = 1 / 10000 := by
    rw [measureReal_def]; simp [μ, p, Measure.dirac_apply' _ (measurableSet_singleton true)]
  change Real.exp (-(99 ^ 2 / (2 * (v_sq + 2 * Real.sqrt v_sq * ∫ ω', Z ω' ∂μ) +
      3 * Real.sqrt v_sq * 99))) < μ.real {ω | ∫ ω', Z ω' ∂μ + 99 ≤ Z ω}
  rw [hset, hprob_true, hEZ, hv_eq]
  have hsqrt_pos : 0 < Real.sqrt (9999 / 10000) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_le : Real.sqrt (9999 / 10000) ≤ 1 :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  set D := 2 * (9999 / 10000 + 2 * Real.sqrt (9999 / 10000) * 0) +
    3 * Real.sqrt (9999 / 10000) * 99
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hdiv_ge : (32 : ℝ) < 99 ^ 2 / D := by rw [lt_div_iff₀ hD_pos]; dsimp [D]; linarith
  have he32 : (10000 : ℝ) < Real.exp 32 := by
    have hpow : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 32
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  have hlt1 : Real.exp (-(99 ^ 2 / D)) < Real.exp (-32) := Real.exp_lt_exp.mpr (by linarith)
  have hlt2 : Real.exp (-32) < 1 / 10000 := by
    rwa [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 32) (by norm_num)]
  exact hlt1.trans hlt2

/-! ### 2. Good Covariance Event and Basic Population-Empirical Bounds -/

/-- Regularized empirical-to-population operator domination event
$\frac{1}{2} (\Sigma_P + \lambda I) \preceq \widehat{\Sigma}_P + \lambda I$ on the RKHS `H`. -/
def goodEventBounded (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P : Measure X) (lam : ℝ) {n : ℕ} (x : Fin n → X) : Prop :=
  (2 : ℝ)⁻¹ • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H)) ≤
    RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)

/-- Definitional equivalence for `goodEventBounded`. -/
theorem goodEventBounded_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P : Measure X) (lam : ℝ) {n : ℕ} (x : Fin n → X) :
    goodEventBounded H P lam x ↔
      (2 : ℝ)⁻¹ • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H)) ≤
        RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H) :=
  Iff.rfl

private lemma isSelfAdjoint_covOp_uncond {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P : Measure X) : IsSelfAdjoint (RKHS.covOp H P) := by
  by_cases hint : Integrable (fun x : X ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) P
  · exact RKHS.isSelfAdjoint_covOp H hint
  · rw [RKHS.covOp_def, integral_undef hint]; exact IsSelfAdjoint.zero _

private lemma inner_empiricalCovOp_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ]
    {n : ℕ} (x : Fin n → X) (u : H) :
    ⟪RKHS.empiricalCovOp H x u, u⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, (u (x i)) ^ 2 := by
  rw [RKHS.empiricalCovOp_apply, real_inner_smul_left, sum_inner]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, sq]

private lemma loewner_le_iff_forall_inner_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ v : H, ⟪A v, v⟫_ℝ ≤ ⟪B v, v⟫_ℝ := by
  rw [ContinuousLinearMap.le_def, isPositive_def']
  simp only [hB.sub hA, true_and, reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply,
    inner_sub_left, sub_nonneg]

/-- Measurability of the covariate event `{x : Fin n → X | goodEventBounded H P lam x}` for any
Mercer RKHS `H`. -/
theorem measurableSet_goodEventBounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    (P : Measure X) (lam : ℝ) (n : ℕ) :
    MeasurableSet {x : Fin n → X | goodEventBounded H P lam x} := by
  have _ : TopologicalSpace.SeparableSpace H := hM.separableSpace
  let d : ℕ → H := TopologicalSpace.denseSeq H
  have hd_dense : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  set A : H →L[ℝ] H := (2 : ℝ)⁻¹ • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H))
  have hA_sa : IsSelfAdjoint A :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) ((isSelfAdjoint_covOp_uncond P).add
      (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _)))
  have hB_sa (x : Fin n → X) :
      IsSelfAdjoint (RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) :=
    (RKHS.isSelfAdjoint_empiricalCovOp H x).add
      (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _))
  have heq_set : {x : Fin n → X | goodEventBounded H P lam x} =
      ⋂ k : ℕ, {x : Fin n → X |
        ⟪A (d k), d k⟫_ℝ ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, (d k (x i)) ^ 2) + lam * ‖d k‖ ^ 2} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, goodEventBounded_def]
    rw [loewner_le_iff_forall_inner_of_isSelfAdjoint hA_sa (hB_sa x)]
    have hquad (v : H) :
        ⟪(RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) v, v⟫_ℝ =
          (n : ℝ)⁻¹ * (∑ i : Fin n, (v (x i)) ^ 2) + lam * ‖v‖ ^ 2 := by
      rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_empiricalCovOp_self,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    refine ⟨fun hx k ↦ (hquad (d k)) ▸ hx (d k), fun hx v ↦ ?_⟩
    let S : Set H := {u : H |
      ⟪A u, u⟫_ℝ ≤ ⟪(RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) u, u⟫_ℝ}
    have hS_closed : IsClosed S := isClosed_le
      (continuous_inner.comp (A.continuous.prodMk continuous_id))
      (continuous_inner.comp
        ((RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)).continuous.prodMk continuous_id))
    have hrange : Set.range d ⊆ S := by
      rintro _ ⟨k, rfl⟩; change ⟪A (d k), d k⟫_ℝ ≤ _; rw [hquad (d k)]; exact hx k
    exact (hd_dense.closure_eq ▸ closure_minimal hrange hS_closed) (Set.mem_univ v)
  rw [heq_set]
  refine MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const
    ((measurable_const.mul ?_).add measurable_const)
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((hM.measurable_apply (d k)).comp (measurable_pi_apply i)).pow_const 2

/-- Deterministic quadratic comparison under a `B`-bounded likelihood ratio (requiring no kernel
boundedness): unconditionally in `ℝ≥0∞` via Lebesgue integration, and in `ℝ` whenever `f^2` is
`P`-integrable. -/
theorem lintegral_sq_ge_of_isBoundedLR {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (f : H) :
    ENNReal.ofReal ⟪hM.targetCovOp f, f⟫_ℝ ≤
        ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂P ∧
      (Integrable (fun x ↦ (f x) ^ 2) P →
        B⁻¹ * ⟪hM.targetCovOp f, f⟫_ℝ ≤ l2ErrorSq P f 0) := by
  have hf_meas : Measurable (fun x : X ↦ ENNReal.ofReal ((f x) ^ 2)) :=
    ((hM.measurable_apply f).pow_const 2).ennreal_ofReal
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hLR.one_le_bound
  refine ⟨?_, fun hint ↦ ?_⟩
  · rw [hM.inner_targetCovOp_self, l2ErrorSq_zero_right,
      ofReal_integral_eq_lintegral_ofReal (hM.integrable_sq_apply f)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      hLR.hasLR.lintegral_eq_mul hf_meas, ← lintegral_const_mul _ hf_meas]
    refine lintegral_mono fun x ↦ ?_
    gcongr
    exact hLR.lr_le x
  · rw [hM.inner_targetCovOp_self, inv_mul_le_iff₀ hB_pos]
    have hle := hLR.l2ErrorSq_le_mul (f := f) (g := 0) (by simpa using hint)
    simpa using hle

/-- Deterministic population covariance lower bound `B⁻¹ • hM.targetCovOp ≤ RKHS.covOp H P`
under a `B`-bounded likelihood ratio and a `κ`-bounded kernel. -/
theorem targetCovOp_le_covOp_of_isBoundedLR {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) :
    B⁻¹ • hM.targetCovOp ≤ RKHS.covOp H P := by
  have hint_cov := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel (P := P) hκ
  have hsa_lhs : IsSelfAdjoint (B⁻¹ • hM.targetCovOp) :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) hM.isSelfAdjoint_targetCovOp
  rw [loewner_le_iff_forall_inner_of_isSelfAdjoint hsa_lhs (RKHS.isSelfAdjoint_covOp H hint_cov)]
  intro f
  have hint_f : Integrable (fun x : X ↦ (f x) ^ 2) P := by
    refine Integrable.of_bound (((hM.measurable_apply f).pow_const 2).aestronglyMeasurable)
      ((κ * ‖f‖) ^ 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hκ.abs_apply_le f x) 2
  rw [smul_apply, real_inner_smul_left, RKHS.inner_covOp_eq_integral H hint_cov]
  have hreal : (∫ x, ⟪f x, f x⟫_ℝ ∂P) = l2ErrorSq P f 0 := by
    rw [l2ErrorSq_zero_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [sq]
  rw [hreal]
  exact (lintegral_sq_ge_of_isBoundedLR hLR hM f).2 hint_f

private lemma positive_nuclearENorm_and_trace_le_of_finset_sum_le {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) {M : H →L[ℝ] H} (hM_nn : 0 ≤ M) {C : ℝ}
    (hsum_le : ∀ F : Finset ι, ∑ i ∈ F, ⟪b i, M (b i)⟫_ℝ ≤ C) :
    M.nuclearENorm < ⊤ ∧ M.operatorTrace ≤ C := by
  have hterm_eq (i : ι) : ‖CFC.sqrt M (b i)‖ ^ 2 = ⟪b i, M (b i)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_apply_eq_inner_cfcSqrt hM_nn]
  have hsum_sq : Summable (fun i : ι ↦ ‖CFC.sqrt M (b i)‖ ^ 2) :=
    summable_of_sum_le (fun i ↦ sq_nonneg _) fun F ↦ by
      simpa only [hterm_eq] using hsum_le F
  have hsqrt_hs : (CFC.sqrt M).IsHilbertSchmidt := by
    rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      hilbertSchmidtEnergy_ne_top_iff_summable _ b]
    exact hsum_sq
  have hMtc : M.nuclearENorm < ⊤ := by
    rw [← cfcSqrt_comp_cfcSqrt hM_nn]
    exact hsqrt_hs.nuclearENorm_comp_lt_top hsqrt_hs
  have hmem :
      M ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  refine ⟨hMtc, ?_⟩
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b]
  have hsum_diag : Summable (fun i : ι ↦ ⟪b i, M (b i)⟫_ℝ) := by
    simpa only [hterm_eq] using hsum_sq
  exact hsum_diag.tsum_le_of_sum_le hsum_le

/-- Dimension-free concentration of `goodEventBounded H P lam` under the sample-size condition
`10 * κ ^ 2 ≤ (n : ℝ) * lam`, requiring no likelihood-ratio assumption on `P`. -/
theorem measureReal_goodEventBounded_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn_lam : 10 * κ ^ 2 ≤ (n : ℝ) * lam) :
    (Measure.pi fun _ : Fin n ↦ P).real {x | goodEventBounded H P lam x}ᶜ ≤
        28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) ∧
      1 - 28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) ≤
        (Measure.pi fun _ : Fin n ↦ P).real {x | goodEventBounded H P lam x} := by
  have _ : TopologicalSpace.SeparableSpace H := hM.separableSpace
  have hκ_pos : 0 < κ := hκ.kappa_pos
  have hn_pos : 0 < n := by
    by_contra hle; have hn0 := Nat.eq_zero_of_not_pos hle
    subst hn0; simp at hn_lam; nlinarith [sq_pos_of_pos hκ_pos]
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set covP : H →L[ℝ] H := RKHS.covOp H P
  have hint_F : Integrable (fun z : X ↦ (RKHS.kerFun H z).comp (RKHS.eval H z)) P :=
    hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel hκ
  have hcov_pos : covP.IsPositive := RKHS.isPositive_covOp H hint_F
  have hcov_nn : 0 ≤ covP := nonneg_iff_isPositive.mpr hcov_pos
  set S_P : H →L[ℝ] H := covP + lam • (1 : H →L[ℝ] H)
  have hSP_sp : IsStrictlyPositive S_P := isStrictlyPositive_posAddSmulEquiv covP hcov_pos hlam
  have hSP_lo : lam • (1 : H →L[ℝ] H) ≤ S_P := by
    simpa only [zero_add] using add_le_add_left hcov_nn (lam • (1 : H →L[ℝ] H))
  set W : H →L[ℝ] H := invSqrt S_P
  have hW_sa : IsSelfAdjoint W := isSelfAdjoint_invSqrt S_P
  have hW_norm : ‖W‖ ≤ (Real.sqrt lam)⁻¹ := opNorm_invSqrt_le hlam hSP_lo
  set R : ℝ := κ ^ 2 / lam
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set L : ℝ := 2 * κ ^ 2 / lam
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let u : X → H := fun z ↦ W (RKHS.kerFun H z 1)
  have hu_sq (z : X) : ‖u z‖ ^ 2 ≤ R := by
    have h1 : ‖u z‖ ≤ (Real.sqrt lam)⁻¹ * κ :=
      (W.le_opNorm _).trans (mul_le_mul hW_norm (hκ.norm_kerFun_one_le z) (norm_nonneg _)
        (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    calc ‖u z‖ ^ 2 ≤ ((Real.sqrt lam)⁻¹ * κ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = R := by rw [mul_pow, inv_pow, Real.sq_sqrt hlam.le]; dsimp [R]; ring
  let conjW : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    (ContinuousLinearMap.compL ℝ H H H W).comp ((ContinuousLinearMap.compL ℝ H H H).flip W)
  have hconjW_apply (T : H →L[ℝ] H) : conjW T = W ∘L T ∘L W := rfl
  let A : X → H →L[ℝ] H := fun z ↦ conjW ((RKHS.kerFun H z).comp (RKHS.eval H z))
  have hA_apply (z : X) (v : H) : A z v = ⟪u z, v⟫_ℝ • u z := by
    dsimp only [A, conjW]; simp only [comp_apply, compL_apply, flip_apply, RKHS.eval_apply]
    have heval : (W v) z = ⟪u z, v⟫_ℝ := by
      calc (W v) z = ⟪RKHS.kerFun H z 1, W v⟫_ℝ := by
            rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
        _ = ⟪u z, v⟫_ℝ := by rw [← adjoint_inner_left, hW_sa.adjoint_eq]
    have hsmul : RKHS.kerFun H z ((W v) z) = ((W v) z) • RKHS.kerFun H z 1 := by
      conv_lhs => rw [show (W v) z = ((W v) z) • (1 : ℝ) by simp]
      exact (RKHS.kerFun H z).map_smul ((W v) z) 1
    rw [hsmul, map_smul, heval]
  have hA_sa (z : X) : IsSelfAdjoint (A z) := by
    rw [isSelfAdjoint_iff_isSymmetric]; intro v w; change ⟪A z v, w⟫_ℝ = ⟪v, A z w⟫_ℝ
    rw [hA_apply, hA_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm v (u z)]
    ring
  have hA_norm (z : X) : ‖A z‖ ≤ R := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖u z‖) fun v ↦ ?_).trans (hu_sq z)
    rw [hA_apply, norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (u z) v) (norm_nonneg (u z)),
      show (‖u z‖ * ‖v‖) * ‖u z‖ = ‖u z‖ ^ 2 * ‖v‖ by ring]
  have hA_sm : StronglyMeasurable A := by
    let rankOneMap : H → (H →L[ℝ] H) := fun k ↦ ContinuousLinearMap.smulRight (innerSL ℝ k) k
    have hcont : Continuous (fun k : H ↦ conjW (rankOneMap k)) :=
      conjW.continuous.comp ((ContinuousLinearMap.smulRightL ℝ H H).continuous₂.comp
        ((innerSL ℝ (E := H)).continuous.prodMk continuous_id))
    have heq : A = fun z ↦ conjW (rankOneMap (RKHS.kerFun H z 1)) := by
      ext z v; rw [hA_apply]; dsimp only [conjW, rankOneMap]
      simp only [comp_apply, compL_apply, flip_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
      rw [← adjoint_inner_left, hW_sa.adjoint_eq, map_smul]
    rw [heq]; exact hcont.comp_stronglyMeasurable hM.stronglyMeasurable_kerFun_one
  have hA_int : Integrable A P := conjW.integrable_comp hint_F
  set M₀ : H →L[ℝ] H := W ∘L covP ∘L W
  have hA_mean : ∫ z, A z ∂P = M₀ := by
    dsimp only [A, M₀]; rw [conjW.integral_comp_comm hint_F, ← RKHS.covOp_def]; rfl
  have hM₀_sa : IsSelfAdjoint M₀ := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, hW_sa.adjoint_eq,
      hcov_pos.isSelfAdjoint.adjoint_eq, comp_assoc]
  have hM₀_nn : 0 ≤ M₀ := by
    simpa only [M₀, hW_sa.adjoint_eq, comp_zero, zero_comp] using conj_le_conj_of_le hcov_nn W
  have h1_nn : (0 : H →L[ℝ] H) ≤ 1 := by
    rw [nonneg_iff_isPositive, isPositive_def']
    exact ⟨IsSelfAdjoint.one _, fun v ↦ by simp [reApplyInnerSelf_apply]⟩
  have hM₀_le_one : M₀ ≤ 1 := by
    have hle : covP ≤ S_P := by
      simpa only [add_zero] using add_le_add_right (smul_nonneg hlam.le h1_nn) covP
    have h1 : M₀ ≤ W ∘L S_P ∘L W := by simpa only [hW_sa.adjoint_eq] using conj_le_conj_of_le hle W
    exact h1.trans_eq (invSqrt_comp_self_comp_invSqrt hSP_sp)
  have hM₀_norm : ‖M₀‖ ≤ 1 := (opNorm_le_iff_le_smul_one_of_nonneg hM₀_nn zero_le_one).mpr
    (by rwa [one_smul])
  let quadCLM (v : H) : (H →L[ℝ] H) →L[ℝ] ℝ :=
    (innerSL ℝ v).comp ((ContinuousLinearMap.apply ℝ H v))
  have hquad_apply (v : H) (T : H →L[ℝ] H) : quadCLM v T = ⟪v, T v⟫_ℝ := rfl
  have hM₀_tc : M₀.nuclearENorm < ⊤ ∧ M₀.operatorTrace ≤ R := by
    refine positive_nuclearENorm_and_trace_le_of_finset_sum_le hM.basis hM₀_nn fun F ↦ ?_
    have hterm (j : {k : ℕ // 0 < μ k}) :
        ⟪hM.basis j, M₀ (hM.basis j)⟫_ℝ = ∫ z, ⟪hM.basis j, u z⟫_ℝ ^ 2 ∂P := by
      rw [← hA_mean, ← hquad_apply (hM.basis j),
        ← (quadCLM (hM.basis j)).integral_comp_comm hA_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hquad_apply, hA_apply, real_inner_smul_right, real_inner_comm (u z) (hM.basis j), sq]
    simp_rw [hterm]
    rw [← integral_finsetSum F fun j _ ↦ by
      refine Integrable.of_bound
        ((((innerSL ℝ (hM.basis j)).continuous.comp_stronglyMeasurable
          (W.continuous.comp_stronglyMeasurable
            hM.stronglyMeasurable_kerFun_one)).measurable.pow_const 2).aestronglyMeasurable)
        R (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
      rw [hM.basis.orthonormal.norm_eq_one j, one_mul]; exact hu_sq z]
    refine (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integrable_const R) (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq (by simp)
    dsimp only
    rw [show (∑ j ∈ F, ⟪hM.basis j, u z⟫_ℝ ^ 2) = ∑ j ∈ F, ‖⟪hM.basis j, u z⟫_ℝ‖ ^ 2 from
      Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
    exact (hM.basis.orthonormal.sum_inner_products_le (x := u z) (s := F)).trans (hu_sq z)
  set V : H →L[ℝ] H := R • M₀
  have hV_pos : 0 ≤ V := smul_nonneg hR_pos.le hM₀_nn
  have hV_tc : V.nuclearENorm < ⊤ := by
    rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hM₀_tc.1
  have hV_norm : ‖V‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
    exact mul_le_of_le_one_right hR_pos.le hM₀_norm
  have hV_trace : V.operatorTrace ≤ R ^ 2 := by
    rw [operatorTrace_smul, sq]; exact mul_le_mul_of_nonneg_left hM₀_tc.2 hR_pos.le
  let Z₀ : X → H →L[ℝ] H := fun z ↦ A z - M₀
  have hZ₀_sm : StronglyMeasurable Z₀ := hA_sm.sub stronglyMeasurable_const
  have hZ₀_sa (z : X) : IsSelfAdjoint (Z₀ z) := (hA_sa z).sub hM₀_sa
  have hZ₀_bdd (z : X) : ‖Z₀ z‖ ≤ L := by
    have hM₀_le_R : ‖M₀‖ ≤ R := by
      rw [← hA_mean]
      exact (norm_integral_le_integral_norm A).trans
        ((integral_mono hA_int.norm (integrable_const R) hA_norm).trans_eq (by simp))
    calc ‖A z - M₀‖ ≤ ‖A z‖ + ‖M₀‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hA_norm z) hM₀_le_R
      _ = L := by dsimp [R, L]; ring
  set Pn := Measure.pi fun _ : Fin n ↦ P
  let Z : Fin n → (Fin n → X) → H →L[ℝ] H := fun i x ↦ Z₀ (x i)
  have hZ_ind : iIndepFun Z Pn := iIndepFun_pi fun _ ↦ hZ₀_sm.measurable.aemeasurable
  have hZ_meas (i : Fin n) : AEStronglyMeasurable (Z i) Pn :=
    (hZ₀_sm.comp_measurable (measurable_pi_apply i)).aestronglyMeasurable
  have hmp (i : Fin n) : MeasurePreserving (Function.eval i) Pn P :=
    measurePreserving_eval (fun _ : Fin n ↦ P) i
  have hZ_mean (i : Fin n) : ∫ x, Z i x ∂Pn = 0 := by
    have hmap := integral_map (μ := Pn) (measurable_pi_apply i).aemeasurable
      (f := Z₀) (by rw [(hmp i).map_eq]; exact hZ₀_sm.aestronglyMeasurable)
    rw [(hmp i).map_eq] at hmap
    rw [← hmap, integral_sub hA_int (integrable_const M₀), hA_mean, integral_const,
      probReal_univ, one_smul, sub_self]
  have hZ₀_sq_int : Integrable (fun z ↦ Z₀ z ∘L Z₀ z) P := by
    refine Integrable.of_bound
      (((ContinuousLinearMap.compL ℝ H H H).continuous₂.comp_stronglyMeasurable
        (hZ₀_sm.prodMk hZ₀_sm)).aestronglyMeasurable) (L ^ 2)
      (Filter.Eventually.of_forall fun z ↦ (opNorm_comp_le _ _).trans ?_)
    rw [sq]; exact mul_le_mul (hZ₀_bdd z) (hZ₀_bdd z) (norm_nonneg _) hL_pos.le
  have hZ_var_eq (i : Fin n) :
      ∫ x, (Z i x ∘L Z i x) ∂Pn = ∫ z, (Z₀ z ∘L Z₀ z) ∂P := by
    have hmap := integral_map (μ := Pn) (measurable_pi_apply i).aemeasurable
      (f := fun z ↦ Z₀ z ∘L Z₀ z)
      (by rw [(hmp i).map_eq]; exact hZ₀_sq_int.aestronglyMeasurable)
    rw [(hmp i).map_eq] at hmap; exact hmap.symm
  have hZ₀_var_sa : IsSelfAdjoint (∫ z, (Z₀ z ∘L Z₀ z) ∂P) := by
    let adjLI : (H →L[ℝ] H) →ₗᵢ[ℝ] (H →L[ℝ] H) :=
      { toLinearMap := { toFun := ContinuousLinearMap.adjoint
                         map_add' := map_add ContinuousLinearMap.adjoint
                         map_smul' := fun c T ↦ by simp }
        norm_map' := ContinuousLinearMap.adjoint.norm_map }
    rw [isSelfAdjoint_iff']
    change adjLI.toContinuousLinearMap (∫ z, (Z₀ z ∘L Z₀ z) ∂P) = _
    rw [← adjLI.toContinuousLinearMap.integral_comp_comm hZ₀_sq_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      change (Z₀ z ∘L Z₀ z).adjoint = Z₀ z ∘L Z₀ z; rw [adjoint_comp, (hZ₀_sa z).adjoint_eq])
  have hZ₀_var_nn : 0 ≤ ∫ z, (Z₀ z ∘L Z₀ z) ∂P := by
    rw [nonneg_iff_isPositive, isPositive_def']; refine ⟨hZ₀_var_sa, fun v ↦ ?_⟩
    rw [reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
      ← hquad_apply v, ← (quadCLM v).integral_comp_comm hZ₀_sq_int]
    refine integral_nonneg fun z ↦ ?_; dsimp only [Function.comp_apply]
    rw [hquad_apply, comp_apply, ← (hZ₀_sa z).adjoint_eq,
      adjoint_inner_right, (hZ₀_sa z).adjoint_eq, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hZ₀_var_le : (∫ z, (Z₀ z ∘L Z₀ z) ∂P) ≤ V := by
    have hV_sa : IsSelfAdjoint V := IsSelfAdjoint.smul (IsSelfAdjoint.all R) hM₀_sa
    rw [loewner_le_iff_forall_inner_of_isSelfAdjoint hZ₀_var_sa hV_sa]; intro v
    rw [real_inner_comm v ((∫ z, (Z₀ z ∘L Z₀ z) ∂P) v), ← hquad_apply v,
      ← (quadCLM v).integral_comp_comm hZ₀_sq_int]
    have hquad_Z₀ (z : X) :
        quadCLM v (Z₀ z ∘L Z₀ z) = ‖A z v‖ ^ 2 - 2 * ⟪A z v, M₀ v⟫_ℝ + ‖M₀ v‖ ^ 2 := by
      rw [hquad_apply, comp_apply, ← (hZ₀_sa z).adjoint_eq, adjoint_inner_right,
        (hZ₀_sa z).adjoint_eq, real_inner_self_eq_norm_sq]
      dsimp [Z₀]; rw [sub_apply, norm_sub_sq_real]
    have hAv_sq (z : X) : ‖A z v‖ ^ 2 ≤ R * quadCLM v (A z) := by
      rw [hquad_apply, hA_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm v (u z)]
      nlinarith [hu_sq z, sq_nonneg ⟪u z, v⟫_ℝ]
    have hint_Av_sq : Integrable (fun z ↦ ‖A z v‖ ^ 2) P := by
      refine Integrable.of_bound
        ((((ContinuousLinearMap.apply ℝ H v).continuous.comp_stronglyMeasurable
          hA_sm).norm.measurable.pow_const 2).aestronglyMeasurable)
        ((R * ‖v‖) ^ 2) (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((A z).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hA_norm z) (norm_nonneg v))) 2
    let linMv : (H →L[ℝ] H) →L[ℝ] ℝ :=
      (innerSL ℝ (M₀ v)).comp (ContinuousLinearMap.apply ℝ H v)
    have h1 : (fun z ↦ ⟪A z v, M₀ v⟫_ℝ) = fun z ↦ linMv (A z) :=
      funext fun _ ↦ real_inner_comm _ _
    have hlin_int : Integrable (fun z ↦ 2 * ⟪A z v, M₀ v⟫_ℝ) P := by
      rw [show (fun z ↦ 2 * ⟪A z v, M₀ v⟫_ℝ) = fun z ↦ 2 * linMv (A z) from
        funext fun z ↦ congrArg (2 * ·) (congrFun h1 z)]
      exact (linMv.integrable_comp hA_int).const_mul 2
    have hlin_val : ∫ z, 2 * ⟪A z v, M₀ v⟫_ℝ ∂P = 2 * ‖M₀ v‖ ^ 2 := by
      rw [integral_const_mul, h1, linMv.integral_comp_comm hA_int, hA_mean]
      dsimp [linMv]; rw [real_inner_self_eq_norm_sq]
    have hsub_eq : ∫ z, (quadCLM v ∘ fun z ↦ Z₀ z ∘L Z₀ z) z ∂P =
        (∫ z, ‖A z v‖ ^ 2 ∂P) - ‖M₀ v‖ ^ 2 := by
      have hdiff_int : Integrable (fun z ↦ ‖A z v‖ ^ 2 - 2 * ⟪A z v, M₀ v⟫_ℝ) P :=
        hint_Av_sq.sub hlin_int
      rw [show (fun z ↦ (quadCLM v ∘ fun z ↦ Z₀ z ∘L Z₀ z) z) =
          fun z ↦ (‖A z v‖ ^ 2 - 2 * ⟪A z v, M₀ v⟫_ℝ) + ‖M₀ v‖ ^ 2 from funext hquad_Z₀,
        integral_add hdiff_int (integrable_const _),
        integral_sub hint_Av_sq hlin_int, hlin_val, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
      ring
    calc ∫ z, (quadCLM v ∘ fun z ↦ Z₀ z ∘L Z₀ z) z ∂P
        = (∫ z, ‖A z v‖ ^ 2 ∂P) - ‖M₀ v‖ ^ 2 := hsub_eq
      _ ≤ ∫ z, ‖A z v‖ ^ 2 ∂P := sub_le_self _ (sq_nonneg _)
      _ ≤ ∫ z, R * quadCLM v (A z) ∂P :=
          integral_mono hint_Av_sq (((quadCLM v).integrable_comp hA_int).const_mul R) hAv_sq
      _ = R * quadCLM v M₀ := by
          rw [integral_const_mul, (quadCLM v).integral_comp_comm hA_int, hA_mean]
      _ = ⟪V v, v⟫_ℝ := by
          dsimp [V]; rw [hquad_apply, smul_apply, real_inner_smul_left, real_inner_comm]
  have hZ_var_le (i : Fin n) : ∫ x, (Z i x ∘L Z i x) ∂Pn ≤ V := (hZ_var_eq i).trans_le hZ₀_var_le
  have hZ_var_norm (i : Fin n) : ‖∫ x, (Z i x ∘L Z i x) ∂Pn‖ ≤ R := by
    rw [hZ_var_eq]; exact (norm_le_norm_of_nonneg_le hZ₀_var_nn hZ₀_var_le).trans hV_norm
  have hthresh : Real.sqrt (R / (n : ℝ)) + L / (3 * (n : ℝ)) ≤ 1 / 2 := by
    have hu_le : R / (n : ℝ) ≤ 1 / 10 := by
      dsimp [R]; rw [div_div, div_le_iff₀ (by positivity)]; linarith
    have hsqrt_le : Real.sqrt (R / (n : ℝ)) ≤ 1 / 3 :=
      (Real.sqrt_le_sqrt (hu_le.trans (by norm_num : (1 / 10 : ℝ) ≤ (1 / 3) ^ 2))).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hL_le : L / (3 * (n : ℝ)) ≤ 1 / 15 := by
      rw [show L / (3 * (n : ℝ)) = (2 / 3) * (R / (n : ℝ)) by dsimp [L, R]; ring]; linarith
    linarith
  have hbern := operator_bernstein hn_pos hZ_ind hZ_meas hL_pos hR_pos
    (fun i ↦ Filter.Eventually.of_forall fun x ↦ hZ₀_sa (x i)) hZ_mean
    (fun i ↦ Filter.Eventually.of_forall fun x ↦ hZ₀_bdd (x i))
    hV_pos hV_tc hZ_var_le hZ_var_norm hthresh
  have hsub_compl :
      {x : Fin n → X | goodEventBounded H P lam x}ᶜ ⊆
        {x : Fin n → X | (1 / 2 : ℝ) ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i x‖} := by
    intro x hx; by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
    have havg : (n : ℝ)⁻¹ • ∑ i : Fin n, Z i x =
        W ∘L ((RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) - S_P) ∘L W := by
      have hsum_Z : ∑ i : Fin n, Z i x =
          W ∘L ((∑ i : Fin n, (RKHS.kerFun H (x i)).comp (RKHS.eval H (x i))) -
            (n : ℝ) • covP) ∘L W := by
        dsimp [Z, Z₀, A]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← map_sum conjW, hconjW_apply, ← Nat.cast_smul_eq_nsmul ℝ, sub_comp, comp_sub,
          smul_comp, comp_smul]
      rw [hsum_Z, ← comp_smul, ← smul_comp, smul_sub, ← RKHS.empiricalCovOp_def,
        inv_smul_smul₀ hn_real.ne']
      congr 2; dsimp [S_P]; abel
    have hB_sa : IsSelfAdjoint (RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) :=
      (RKHS.isSelfAdjoint_empiricalCovOp H x).add
        (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _))
    have hgood := smul_le_of_opNorm_invSqrt_conj_sub_le hSP_sp hB_sa
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by dsimp [W] at havg; rw [← havg]; exact hlt.le)
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num] at hgood; exact hx hgood
  have hcompl_le : Pn.real {x | goodEventBounded H P lam x}ᶜ ≤
      28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) := by
    refine (measureReal_mono hsub_compl).trans (hbern.trans ?_)
    have hpref : 28 * V.operatorTrace / R ≤ 28 * R := by
      rw [div_le_iff₀ hR_pos]; nlinarith [hV_trace]
    have hexp_le :
        Real.exp (-((n : ℝ) * (1 / 2) ^ 2 / 2) / (R + L * (1 / 2) / 3)) ≤
          Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show R + L * (1 / 2) / 3 = (4 / 3) * (κ ^ 2 / lam) by dsimp [R, L]; ring,
        show -((n : ℝ) * (1 / 2) ^ 2 / 2) / ((4 / 3) * (κ ^ 2 / lam)) =
          -(3 / 32) * ((n : ℝ) * lam / κ ^ 2) by field_simp [hκ_pos.ne', hlam.ne']; ring,
        show -(n : ℝ) * lam / (16 * κ ^ 2) = -(1 / 16) * ((n : ℝ) * lam / κ ^ 2) by ring]
      have hpos_ratio : 0 ≤ (n : ℝ) * lam / κ ^ 2 := by positivity
      linarith
    exact mul_le_mul hpref hexp_le (Real.exp_nonneg _) (by positivity)
  refine ⟨hcompl_le, ?_⟩
  linarith [probReal_compl_eq_one_sub (μ := Pn) (measurableSet_goodEventBounded hM P lam n)]

/-- Combined basic population-and-empirical covariance lemma under `IsBoundedLR` and
`IsKappaBoundedKernel`: deterministic Loewner lower bound `B⁻¹ • hM.targetCovOp ≤ RKHS.covOp H P`
together with high-probability concentration of `goodEventBounded H P lam`. -/
theorem lemBasicCov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn_lam : 10 * κ ^ 2 ≤ (n : ℝ) * lam) :
    B⁻¹ • hM.targetCovOp ≤ RKHS.covOp H P ∧
      1 - 28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) ≤
        (Measure.pi fun _ : Fin n ↦ P).real {x | goodEventBounded H P lam x} :=
  ⟨targetCovOp_le_covOp_of_isBoundedLR hLR hM hκ,
    (measureReal_goodEventBounded_ge hM hκ hlam hn_lam).2⟩

/-! ### 3. Master High-Probability Upper Bound under Bounded Likelihood Ratios -/

private lemma nat_pos_of_kappa_le {κ lam : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn_lam : 10 * κ ^ 2 ≤ (n : ℝ) * lam) : 0 < n := by
  by_contra hle
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hle
  subst hn0; simp at hn_lam; nlinarith [sq_pos_of_pos hκ]

private lemma empiricalResolvent_eq_posAddSmulEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ]
    {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    RKHS.empiricalResolvent H x hlam =
      posAddSmulEquiv (RKHS.empiricalCovOp H x) (RKHS.isPositive_empiricalCovOp H x) hlam := by
  ext f; rw [RKHS.empiricalResolvent_apply, posAddSmulEquiv_apply]

private lemma goodEventBounded_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : MercerRKHS H Q μ φ) {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) {lam : ℝ}
    {n : ℕ} {x : Fin n → X} (hx : goodEventBounded H P lam x) (g : H) :
    ⟪RKHS.covOp H P g, g⟫_ℝ + lam * ‖g‖ ^ 2 ≤
      2 * (⟪RKHS.empiricalCovOp H x g, g⟫_ℝ + lam * ‖g‖ ^ 2) := by
  have hint := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel (P := P) hκ
  have hsa_lhs : IsSelfAdjoint ((2 : ℝ)⁻¹ • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H))) :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) ((RKHS.isSelfAdjoint_covOp H hint).add
      (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _)))
  have hsa_rhs : IsSelfAdjoint (RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) :=
    (RKHS.isSelfAdjoint_empiricalCovOp H x).add
      (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _))
  have h := (loewner_le_iff_forall_inner_of_isSelfAdjoint hsa_lhs hsa_rhs).mp hx g
  simp only [smul_apply, add_apply, one_apply_eq_self, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq] at h
  linarith

private lemma stronglyMeasurable_comp_continuousAt {α β γ : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace.PseudoMetrizableSpace γ]
    {f : α → β} (hf : StronglyMeasurable f) {g : β → γ} (hg : ∀ a, ContinuousAt g (f a)) :
    StronglyMeasurable (fun a ↦ g (f a)) := by
  refine stronglyMeasurable_of_tendsto Filter.atTop (f := fun k a ↦ ((hf.approx k).map g) a)
    (fun k ↦ ((hf.approx k).map g).stronglyMeasurable) ?_
  rw [tendsto_pi_nhds]
  exact fun a ↦ (hg a).tendsto.comp (hf.tendsto_approx a)

private lemma measurableSet_l2ErrorSq_unweightedKRR_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    (f_star : H) {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    MeasurableSet {xw : (Fin n → X) × (Fin n → ℝ) |
      l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ≤ C} := by
  let rankOneMap : H → (H →L[ℝ] H) := fun k ↦ ContinuousLinearMap.smulRight (innerSL ℝ k) k
  have hro_cont : Continuous rankOneMap :=
    (ContinuousLinearMap.smulRightL ℝ H H).continuous₂.comp
      ((innerSL ℝ (E := H)).continuous.prodMk continuous_id)
  have hker_eq (z : X) :
      (RKHS.kerFun H z).comp (RKHS.eval H z) = rankOneMap (RKHS.kerFun H z 1) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    dsimp [rankOneMap]; simp only [RKHS.eval_apply]
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    conv_lhs => rw [show v z = (v z) • (1 : ℝ) by simp]
    exact (RKHS.kerFun H z).map_smul (v z) 1
  have hS_sm : StronglyMeasurable
      (fun x : Fin n → X ↦ RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) := by
    have heq : (fun x : Fin n → X ↦ RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) =
        fun x ↦ ((n : ℝ)⁻¹ • ∑ i : Fin n, rankOneMap (RKHS.kerFun H (x i) 1)) +
          lam • (1 : H →L[ℝ] H) := by
      refine funext fun x ↦ ?_
      rw [RKHS.empiricalCovOp_def]; simp_rw [hker_eq]
    rw [heq]
    exact ((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      hro_cont.comp_stronglyMeasurable
        (hM.stronglyMeasurable_kerFun_one.comp_measurable
          (measurable_pi_apply i))).const_smul (n : ℝ)⁻¹).add stronglyMeasurable_const
  have hR_sm : StronglyMeasurable
      (fun x : Fin n → X ↦ (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap) := by
    have heq : (fun x : Fin n → X ↦
        (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap) =
        fun x ↦ Ring.inverse (RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) := by
      refine funext fun x ↦ ?_
      rw [empiricalResolvent_eq_posAddSmulEquiv, posAddSmulEquiv_symm_eq_ringInverse]
    rw [heq]
    refine stronglyMeasurable_comp_continuousAt hS_sm fun x ↦ ?_
    have hunit_coe :
        ((RKHS.empiricalResolvent H x hlam).toUnit : H →L[ℝ] H) =
          RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change (RKHS.empiricalResolvent H x hlam) v = _
      rw [RKHS.empiricalResolvent_apply, add_apply, smul_apply, one_apply_eq_self]
    rw [← hunit_coe]
    exact NormedRing.inverse_continuousAt (RKHS.empiricalResolvent H x hlam).toUnit
  have hrhs_sm : StronglyMeasurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      RKHS.empiricalRHS H xw.1 (obsResponse f_star xw.1 xw.2)) := by
    have heq : (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        RKHS.empiricalRHS H xw.1 (obsResponse f_star xw.1 xw.2)) =
        fun xw ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
          (obsResponse f_star xw.1 xw.2 i) • RKHS.kerFun H (xw.1 i) 1 := by
      refine funext fun xw ↦ ?_
      rw [RKHS.empiricalRHS_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [show obsResponse f_star xw.1 xw.2 i =
        (obsResponse f_star xw.1 xw.2 i) • (1 : ℝ) by simp]
      exact (RKHS.kerFun H (xw.1 i)).map_smul _ 1
    rw [heq]
    refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
    have hy_meas : Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        obsResponse f_star xw.1 xw.2 i) := by
      simp only [obsResponse_apply]
      exact ((hM.measurable_apply f_star).comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)
    exact hy_meas.stronglyMeasurable.smul
      (hM.stronglyMeasurable_kerFun_one.comp_measurable
        ((measurable_pi_apply i).comp measurable_fst))
  have hkrr_sm : StronglyMeasurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) := by
    have heq : (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) =
        fun xw ↦ (RKHS.empiricalResolvent H xw.1 hlam).symm.toContinuousLinearMap
          (RKHS.empiricalRHS H xw.1 (obsResponse f_star xw.1 xw.2)) := by
      refine funext fun xw ↦ ?_
      rw [unweightedKRR_eq_krrEstimator, RKHS.krrEstimator_eq_empiricalResolvent_symm]; rfl
    rw [heq]
    exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((hR_sm.comp_measurable measurable_fst).prodMk hrhs_sm)
  exact measurableSet_le
    (((hM.continuous_l2ErrorSq_left f_star).comp_stronglyMeasurable hkrr_sm).measurable)
    measurable_const

private lemma cfcSqrt_targetCovOp_conj_nuclearENorm_lt_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {T : H →L[ℝ] H} (hT : 0 ≤ T) :
    (CFC.sqrt hM.targetCovOp ∘L T ∘L CFC.sqrt hM.targetCovOp).nuclearENorm < ⊤ := by
  set S : H →L[ℝ] H := CFC.sqrt hM.targetCovOp
  have hS_adj : S.adjoint = S := adjoint_cfcSqrt hM.targetCovOp
  have hSTS_nn : 0 ≤ S ∘L T ∘L S := by
    simpa only [hS_adj, comp_zero, zero_comp] using conj_le_conj_of_le hT S
  have hT_le : T ≤ ‖T‖ • (1 : H →L[ℝ] H) :=
    (opNorm_le_iff_le_smul_one_of_nonneg hT (norm_nonneg T)).mp le_rfl
  have hS1S : S ∘L (1 : H →L[ℝ] H) ∘L S = hM.targetCovOp := by
    rw [show (1 : H →L[ℝ] H) ∘L S = S from ContinuousLinearMap.ext fun _ ↦ rfl]
    exact cfcSqrt_comp_cfcSqrt hM.nonneg_targetCovOp
  have hSTS_le : S ∘L T ∘L S ≤ ‖T‖ • hM.targetCovOp := by
    calc S ∘L T ∘L S ≤ S ∘L (‖T‖ • (1 : H →L[ℝ] H)) ∘L S := by
          simpa only [hS_adj] using conj_le_conj_of_le hT_le S
      _ = ‖T‖ • hM.targetCovOp := by rw [smul_comp, comp_smul, hS1S]
  have htop : (‖T‖ • hM.targetCovOp).nuclearENorm < ⊤ := by
    rw [nuclearENorm_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hM.nuclearENorm_targetCovOp_lt_top
  exact (operatorTrace_le_of_le hSTS_nn hSTS_le htop).1

private lemma operatorTrace_conj_empirical_le_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam)
    {T : H →L[ℝ] H} (hT : 0 ≤ T)
    (hle : let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
      R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat ≤ T) :
    let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
    (CFC.sqrt hM.targetCovOp ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L
      CFC.sqrt hM.targetCovOp).operatorTrace ≤
        (CFC.sqrt hM.targetCovOp ∘L T ∘L CFC.sqrt hM.targetCovOp).operatorTrace := by
  intro R_hat
  set S : H →L[ℝ] H := CFC.sqrt hM.targetCovOp
  have hS_adj : S.adjoint = S := adjoint_cfcSqrt hM.targetCovOp
  have hR_sa : IsSelfAdjoint R_hat := by
    dsimp [R_hat]; rw [empiricalResolvent_eq_posAddSmulEquiv]
    exact isSelfAdjoint_posAddSmulEquiv_symm _ (RKHS.isPositive_empiricalCovOp H x) hlam
  have hK_nn : 0 ≤ R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat := by
    simpa only [hR_sa.adjoint_eq, comp_zero, zero_comp] using
      conj_le_conj_of_le (nonneg_iff_isPositive.mpr (RKHS.isPositive_empiricalCovOp H x)) R_hat
  have hSKS_nn : 0 ≤ S ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L S := by
    simpa only [hS_adj, comp_zero, zero_comp] using conj_le_conj_of_le hK_nn S
  have hSKS_le : S ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L S ≤ S ∘L T ∘L S := by
    simpa only [hS_adj] using conj_le_conj_of_le hle S
  exact (operatorTrace_le_of_le hSKS_nn hSKS_le
    (cfcSqrt_targetCovOp_conj_nuclearENorm_lt_top hM hT)).2

private lemma krr_bias_variance_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    (f_star : H) {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    let R_hat : H →L[ℝ] H := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
    ∃ (b_vec : H) (u : Fin n → H),
      ‖b_vec‖ ^ 2 = lam ^ 2 * ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ ∧
      ∑ i : Fin n, ‖u i‖ ^ 2 =
        (n : ℝ)⁻¹ * (CFC.sqrt hM.targetCovOp ∘L
          (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L
            CFC.sqrt hM.targetCovOp).operatorTrace ∧
      ∀ w : Fin n → ℝ,
        l2ErrorSq Q (unweightedKRR H x (obsResponse f_star x w) hlam) f_star =
          ‖b_vec + ∑ i : Fin n, w i • u i‖ ^ 2 := by
  intro R_hat
  set S : H →L[ℝ] H := CFC.sqrt hM.targetCovOp
  have hS_adj : S.adjoint = S := adjoint_cfcSqrt hM.targetCovOp
  have hR_sa : IsSelfAdjoint R_hat := by
    dsimp [R_hat]; rw [empiricalResolvent_eq_posAddSmulEquiv]
    exact isSelfAdjoint_posAddSmulEquiv_symm _ (RKHS.isPositive_empiricalCovOp H x) hlam
  let b_vec : H := -(lam • S (R_hat f_star))
  let u : Fin n → H := fun i ↦ (n : ℝ)⁻¹ • S (R_hat (RKHS.kerFun H (x i) 1))
  refine ⟨b_vec, u, ?_, ?_, fun w ↦ ?_⟩
  · dsimp [b_vec]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hM.norm_cfcSqrt_targetCovOp_sq, ← hM.inner_targetCovOp_self]
  · set K_sa : H →L[ℝ] H := R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat
    have hK_nn : 0 ≤ K_sa := by
      simpa only [K_sa, hR_sa.adjoint_eq, comp_zero, zero_comp] using
        conj_le_conj_of_le (nonneg_iff_isPositive.mpr (RKHS.isPositive_empiricalCovOp H x)) R_hat
    have hSKS_tc : (S ∘L K_sa ∘L S).nuclearENorm < ⊤ :=
      cfcSqrt_targetCovOp_conj_nuclearENorm_lt_top hM hK_nn
    have hmem : (S ∘L K_sa ∘L S) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
      rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
    have hsum_swap : HasSum (fun j ↦ ∑ i : Fin n, ⟪hM.basis j, u i⟫_ℝ ^ 2)
        (∑ i : Fin n, ‖u i‖ ^ 2) :=
      hasSum_sum fun i _ ↦ by
        simpa only [real_inner_comm (u i), ← sq, real_inner_self_eq_norm_sq] using
          hM.basis.hasSum_inner_mul_inner (u i) (u i)
    have hdiag (j : {k : ℕ // 0 < μ k}) :
        (∑ i : Fin n, ⟪hM.basis j, u i⟫_ℝ ^ 2) =
          (n : ℝ)⁻¹ * ⟪hM.basis j, (S ∘L K_sa ∘L S) (hM.basis j)⟫_ℝ := by
      have hcoord (i : Fin n) :
          ⟪hM.basis j, u i⟫_ℝ = (n : ℝ)⁻¹ * ((R_hat (S (hM.basis j))) (x i)) := by
        dsimp [u]; rw [real_inner_smul_right]; congr 1
        rw [← adjoint_inner_left, hS_adj, ← adjoint_inner_left, hR_sa.adjoint_eq,
          real_inner_comm, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
      simp_rw [hcoord, mul_pow]
      rw [← Finset.mul_sum, show ((n : ℝ)⁻¹) ^ 2 *
          (∑ i : Fin n, (R_hat (S (hM.basis j)) (x i)) ^ 2) =
          (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (R_hat (S (hM.basis j)) (x i)) ^ 2) by ring,
        ← inner_empiricalCovOp_self]
      congr 1; dsimp [K_sa]
      rw [← adjoint_inner_left, hR_sa.adjoint_eq, ← adjoint_inner_left, hS_adj, real_inner_comm]
    rw [← hsum_swap.tsum_eq]; simp_rw [hdiag]
    rw [tsum_mul_left, tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem hM.basis]
  · have hdiff : unweightedKRR H x (obsResponse f_star x w) hlam - f_star =
        -(lam • R_hat f_star) +
          ∑ i : Fin n, w i • ((n : ℝ)⁻¹ • R_hat (RKHS.kerFun H (x i) 1)) := by
      rw [unweightedKRR_eq_krrEstimator, RKHS.krrEstimator_eq_empiricalResolvent_symm]
      have hrhs : RKHS.empiricalRHS H x (obsResponse f_star x w) =
          (RKHS.empiricalResolvent H x hlam) f_star - lam • f_star +
            ∑ i : Fin n, w i • ((n : ℝ)⁻¹ • RKHS.kerFun H (x i) 1) := by
        rw [RKHS.empiricalRHS_def, RKHS.empiricalResolvent_apply]
        have hsplit : ∑ i : Fin n, RKHS.kerFun H (x i) (obsResponse f_star x w i) =
            (∑ i : Fin n, RKHS.kerFun H (x i) (f_star (x i))) +
              ∑ i : Fin n, w i • RKHS.kerFun H (x i) 1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [obsResponse_apply, map_add]; congr 1
          conv_lhs => rw [show w i = (w i) • (1 : ℝ) by simp]
          exact (RKHS.kerFun H (x i)).map_smul (w i) 1
        rw [hsplit, smul_add, ← RKHS.empiricalCovOp_apply, Finset.smul_sum,
          show (∑ i : Fin n, (n : ℝ)⁻¹ • w i • RKHS.kerFun H (x i) 1) =
            ∑ i : Fin n, w i • ((n : ℝ)⁻¹ • RKHS.kerFun H (x i) 1) from
              Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _]
        abel
      rw [hrhs, map_add, map_sub, (RKHS.empiricalResolvent H x hlam).symm_apply_apply,
        map_smul, map_sum]
      change f_star - lam • R_hat f_star +
        (∑ i : Fin n, R_hat (w i • ((n : ℝ)⁻¹ • RKHS.kerFun H (x i) 1))) - f_star = _
      simp only [map_smul]; abel
    rw [← hM.norm_cfcSqrt_targetCovOp_sub_sq, hdiff]
    congr 2
    simp only [b_vec, u, S, map_add, map_neg, map_smul, map_sum]

private lemma measureReal_sampleMeasure_krr_of_goodEvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn_lam : 10 * κ ^ 2 ≤ (n : ℝ) * lam)
    {B_bound V_trace C_total : ℝ} (hV_nn : 0 ≤ V_trace)
    (hbias : ∀ x : Fin n → X, goodEventBounded H P lam x →
      let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
      lam ^ 2 * ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ ≤ B_bound)
    (htrace : ∀ x : Fin n → X, goodEventBounded H P lam x →
      let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
      (CFC.sqrt hM.targetCovOp ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L
        CFC.sqrt hM.targetCovOp).operatorTrace ≤ V_trace)
    (hcomb : ∀ a b : H, ‖a‖ ^ 2 ≤ B_bound →
      ‖b‖ ^ 2 ≤ 30 * σ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) * V_trace →
      ‖a + b‖ ^ 2 ≤ C_total) :
    1 - 28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) - 1 / (n : ℝ) ^ 10 ≤
      (sampleMeasure P κ_w n).real {xw |
        l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ≤
          C_total} := by
  have hn_pos : 0 < n := nat_pos_of_kappa_le hκ.kappa_pos hn_lam
  rcases le_or_gt n 1 with hn1 | hn2
  · have hn_eq : n = 1 := le_antisymm hn1 hn_pos
    subst hn_eq
    refine le_trans ?_ measureReal_nonneg
    have hnn1 : 0 ≤ 28 * (κ ^ 2 / lam) * Real.exp (-(1 : ℝ) * lam / (16 * κ ^ 2)) := by positivity
    norm_num at hnn1 ⊢; linarith
  · have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlog_gt : 0.6931471803 < Real.log (n : ℝ) :=
      Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hn2))
    set t : ℝ := 10 * Real.log (n : ℝ)
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have hmult_le : 1 + 2 * Real.sqrt t + 2 * t ≤ 30 * Real.log (n : ℝ) := by
      have hsq : t - 4 * Real.sqrt t + 4 = (Real.sqrt t - 2) ^ 2 := by
        nlinarith [Real.sq_sqrt ht_pos.le]
      have hsqrt_amgm : 2 * Real.sqrt t ≤ t / 2 + 2 := by
        nlinarith [sq_nonneg (Real.sqrt t - 2), hsq]
      dsimp [t] at hsqrt_amgm ⊢; linarith
    have hexp_t : Real.exp (-t) = 1 / (n : ℝ) ^ 10 := by
      dsimp [t]
      rw [Real.exp_neg, show (10 : ℝ) * Real.log (n : ℝ) = (10 : ℕ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_real, one_div]
    refine (measureReal_sampleMeasure_le_of_cond_and_event P κ_w n
      (measurableSet_goodEventBounded hM P lam n)
      (measurableSet_l2ErrorSq_unweightedKRR_le hM f_star hlam C_total)
      (by positivity) (by positivity)
      (measureReal_goodEventBounded_ge hM hκ hlam hn_lam).1 ?_).2
    intro x hx
    obtain ⟨b_vec, u, hb_w, hsum_w, hl2_w⟩ := krr_bias_variance_decomp hM f_star x hlam
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hhkz := (hw.iIndepFun_coord x).measureReal_norm_sq_sum_smul_gt_le_of_hasSubgaussianMGF u
      (fun i ↦ hw.hasSubgaussianMGF_coord x i) ht_pos.le
    rw [hexp_t] at hhkz
    refine (measureReal_mono ?_).trans hhkz
    intro w hw_compl
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw_compl
    simp only [Set.mem_ofPred_eq]
    by_contra hle_noise
    rw [not_lt] at hle_noise
    have hvar_le : ‖∑ i : Fin n, w i • u i‖ ^ 2 ≤
        30 * σ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) * V_trace := by
      have hsum_le : ∑ i : Fin n, ‖u i‖ ^ 2 ≤ (n : ℝ)⁻¹ * V_trace := by
        rw [hsum_w]
        exact mul_le_mul_of_nonneg_left (htrace x hx) (inv_nonneg.mpr hn_real.le)
      have hv_coe : (v : ℝ) = σ ^ 2 := rfl
      calc ‖∑ i : Fin n, w i • u i‖ ^ 2
          ≤ (σ ^ 2 * ∑ i : Fin n, ‖u i‖ ^ 2) * (1 + 2 * Real.sqrt t + 2 * t) := by
            rwa [← hv_coe]
        _ ≤ (σ ^ 2 * ((n : ℝ)⁻¹ * V_trace)) * (30 * Real.log (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg σ)) hmult_le
              (by positivity) (by positivity)
        _ = 30 * σ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) * V_trace := by ring
    have htot : l2ErrorSq Q (unweightedKRR H x (obsResponse f_star x w) hlam) f_star ≤ C_total := by
      rw [hl2_w w]
      exact hcomb b_vec (∑ i : Fin n, w i • u i) (hb_w.trans_le (hbias x hx)) hvar_le
    exact hw_compl.not_ge htot

/-- High-probability $L^2(Q)$ prediction error bound for unweighted kernel ridge regression under
a uniformly `B`-bounded likelihood ratio, `κ`-bounded kernel, and conditional `σ`-sub-Gaussian
observation noise. -/
theorem unweightedKRR_bounded_upper {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn_lam : 10 * κ ^ 2 ≤ (n : ℝ) * lam) :
    1 - 28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) - 1 / (n : ℝ) ^ 10 ≤
      (sampleMeasure P κ_w n).real {xw |
        l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ≤
          4 * lam * B * ‖f_star‖ ^ 2 +
            80 * σ ^ 2 * B * (Real.log n / (n : ℝ)) * ∑' j : ℕ, μ j / (μ j + lam * B)} := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hLR.one_le_bound
  have hB_inv_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
  have hcM_pos : (B⁻¹ • hM.targetCovOp).IsPositive :=
    nonneg_iff_isPositive.mp (smul_nonneg hB_inv_pos.le hM.nonneg_targetCovOp)
  set S_sum : ℝ := ∑' j : ℕ, μ j / (μ j + lam * B)
  have hS_nn : 0 ≤ S_sum := tsum_nonneg fun j ↦
    div_nonneg (hM.mercer_eigenvalues.nonneg j)
      (add_nonneg (hM.mercer_eigenvalues.nonneg j) (mul_pos hlam hB_pos).le)
  have hcov_lo : B⁻¹ • hM.targetCovOp ≤ RKHS.covOp H P :=
    targetCovOp_le_covOp_of_isBoundedLR hLR hM hκ
  refine measureReal_sampleMeasure_krr_of_goodEvent hM hκ hw f_star hlam hn_lam
    (B_bound := lam * B * ‖f_star‖ ^ 2) (V_trace := 2 * B * S_sum) (by positivity) ?_ ?_ ?_
  · intro x hx
    set R_hat : H →L[ℝ] H := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
    set g : H := R_hat f_star
    set S_hat : H →L[ℝ] H := RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)
    have hShat_g : S_hat g = f_star := by
      have h1 := (RKHS.empiricalResolvent H x hlam).apply_symm_apply f_star
      rw [RKHS.empiricalResolvent_apply] at h1
      simpa [S_hat, g, R_hat, add_apply, smul_apply, one_apply_eq_self] using h1
    have hquad1 : lam * (2 * ⟪S_hat g, g⟫_ℝ - lam * ‖g‖ ^ 2) ≤ ‖f_star‖ ^ 2 := by
      have h0 : 0 ≤ ‖f_star - lam • g‖ ^ 2 := sq_nonneg _
      have hfg : ⟪f_star, g⟫_ℝ = ⟪S_hat g, g⟫_ℝ := by rw [hShat_g]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, hfg] at h0
      nlinarith
    have hgood := goodEventBounded_inner_le hM hκ hx g
    have hcov_g : B⁻¹ * ⟪hM.targetCovOp g, g⟫_ℝ ≤ ⟪RKHS.covOp H P g, g⟫_ℝ := by
      have hint := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel (P := P) hκ
      have h := (loewner_le_iff_forall_inner_of_isSelfAdjoint
        (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hM.isSelfAdjoint_targetCovOp)
        (RKHS.isSelfAdjoint_covOp H hint)).mp hcov_lo g
      rwa [smul_apply, real_inner_smul_left] at h
    have hShat_inner : ⟪S_hat g, g⟫_ℝ = ⟪RKHS.empiricalCovOp H x g, g⟫_ℝ + lam * ‖g‖ ^ 2 := by
      dsimp only [S_hat]
      rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hquad3 : B⁻¹ * ⟪hM.targetCovOp g, g⟫_ℝ ≤ 2 * ⟪S_hat g, g⟫_ℝ - lam * ‖g‖ ^ 2 := by
      linarith
    have hquad4 : lam * (B⁻¹ * ⟪hM.targetCovOp g, g⟫_ℝ) ≤ ‖f_star‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hquad3 hlam.le).trans hquad1
    have hmul := mul_le_mul_of_nonneg_left hquad4 (mul_pos hlam hB_pos).le
    calc lam ^ 2 * ⟪hM.targetCovOp g, g⟫_ℝ
        = (lam * B) * (lam * (B⁻¹ * ⟪hM.targetCovOp g, g⟫_ℝ)) := by field_simp [hB_pos.ne']
      _ ≤ (lam * B) * ‖f_star‖ ^ 2 := hmul
      _ = lam * B * ‖f_star‖ ^ 2 := by ring
  · intro x hx
    set E_cov : H →L[ℝ] H := RKHS.empiricalCovOp H x
    have hE_pos : E_cov.IsPositive := RKHS.isPositive_empiricalCovOp H x
    set R_hat : H →L[ℝ] H := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
    have hR_eq : R_hat = (E_cov.posAddSmulEquiv hE_pos hlam).symm.toContinuousLinearMap := by
      dsimp [R_hat]; rw [empiricalResolvent_eq_posAddSmulEquiv]
    have hR_sa : IsSelfAdjoint R_hat := by
      rw [hR_eq]; exact isSelfAdjoint_posAddSmulEquiv_symm E_cov hE_pos hlam
    have h1_nn : (0 : H →L[ℝ] H) ≤ 1 := by
      rw [nonneg_iff_isPositive, isPositive_def']
      exact ⟨IsSelfAdjoint.one _, fun v ↦ by simp [reApplyInnerSelf_apply]⟩
    have hRER_le_R : R_hat ∘L E_cov ∘L R_hat ≤ R_hat := by
      have hE_le : E_cov ≤ E_cov + lam • (1 : H →L[ℝ] H) := by
        simpa only [add_zero] using add_le_add_right (smul_nonneg hlam.le h1_nn) E_cov
      calc R_hat ∘L E_cov ∘L R_hat ≤ R_hat ∘L (E_cov + lam • (1 : H →L[ℝ] H)) ∘L R_hat := by
            simpa only [hR_sa.adjoint_eq] using conj_le_conj_of_le hE_le R_hat
        _ = R_hat := ContinuousLinearMap.ext fun v ↦ by
            change R_hat ((E_cov + lam • (1 : H →L[ℝ] H)) (R_hat v)) = R_hat v
            rw [add_apply, smul_apply, one_apply_eq_self, ← RKHS.empiricalResolvent_apply H x hlam]
            exact (RKHS.empiricalResolvent H x hlam).symm_apply_apply (R_hat v)
    let S_B : H →L[ℝ] H := B⁻¹ • hM.targetCovOp + lam • (1 : H →L[ℝ] H)
    let R_B : H →L[ℝ] H :=
      ((B⁻¹ • hM.targetCovOp).posAddSmulEquiv hcM_pos hlam).symm.toContinuousLinearMap
    have hSB_unit : IsUnit S_B := by
      have heq : (((B⁻¹ • hM.targetCovOp).posAddSmulEquiv hcM_pos hlam).toUnit : H →L[ℝ] H) =
          S_B := ContinuousLinearMap.ext fun v ↦ by
        dsimp only [S_B]
        change ((B⁻¹ • hM.targetCovOp).posAddSmulEquiv hcM_pos hlam) v = _
        rw [posAddSmulEquiv_apply, add_apply, smul_apply, smul_apply, one_apply_eq_self]
      rw [← heq]; exact Units.isUnit _
    have hhalf_SB_sp : IsStrictlyPositive ((2 : ℝ)⁻¹ • S_B) := by
      have heq : (2 : ℝ)⁻¹ • S_B =
          ((2 : ℝ)⁻¹ * B⁻¹) • hM.targetCovOp + ((2 : ℝ)⁻¹ * lam) • (1 : H →L[ℝ] H) := by
        dsimp [S_B]; rw [smul_add, smul_smul, smul_smul]
      rw [heq]
      exact isStrictlyPositive_posAddSmulEquiv _
        (nonneg_iff_isPositive.mp (smul_nonneg (by positivity) hM.nonneg_targetCovOp))
        (by positivity)
    have hlo_SB : (2 : ℝ)⁻¹ • S_B ≤ E_cov + lam • (1 : H →L[ℝ] H) := by
      have h1 : (2 : ℝ)⁻¹ • S_B ≤ (2 : ℝ)⁻¹ • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H)) := by
        rw [← sub_nonneg, ← smul_sub]
        refine smul_nonneg (by norm_num) ?_
        dsimp only [S_B]; rw [add_sub_add_right_eq_sub, sub_nonneg]; exact hcov_lo
      exact h1.trans hx
    have hR_le_2RB : R_hat ≤ (2 : ℝ) • R_B := by
      have hinv_le := ringInverse_le_ringInverse_of_le hhalf_SB_sp
        (isStrictlyPositive_posAddSmulEquiv E_cov hE_pos hlam) hlo_SB
      rw [ringInverse_pos_smul (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) hSB_unit,
        show ((2 : ℝ)⁻¹)⁻¹ = (2 : ℝ) by norm_num] at hinv_le
      have hinv_hat : Ring.inverse (E_cov + lam • (1 : H →L[ℝ] H)) = R_hat := by
        rw [hR_eq, posAddSmulEquiv_symm_eq_ringInverse]
      have hinv_SB : Ring.inverse S_B = R_B :=
        (posAddSmulEquiv_symm_eq_ringInverse _ hcM_pos hlam).symm
      rwa [hinv_hat, hinv_SB] at hinv_le
    have h2RB_nn : 0 ≤ (2 : ℝ) • R_B :=
      smul_nonneg (by norm_num) (isPositive_posAddSmulEquiv_symm _ hcM_pos hlam)
    have htr_le := operatorTrace_conj_empirical_le_of_le hM x hlam h2RB_nn
      (hRER_le_R.trans hR_le_2RB)
    rw [smul_comp, comp_smul, operatorTrace_smul,
      hM.operatorTrace_targetCovOp_resolvent hB_inv_pos hlam hcM_pos] at htr_le
    have htsum_eq : (∑' j : ℕ, μ j / (B⁻¹ * μ j + lam)) = B * S_sum := by
      have hterm (j : ℕ) : μ j / (B⁻¹ * μ j + lam) = B * (μ j / (μ j + lam * B)) := by
        field_simp [hB_pos.ne']
      simp_rw [hterm]; exact tsum_mul_left
    linarith [htr_le, htsum_eq]
  · intro a b ha hb
    have h0 : 0 ≤ ‖(3 : ℝ) • a - b‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left] at h0
    have hyoung : ‖a + b‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + (4 / 3) * ‖b‖ ^ 2 := by
      rw [norm_add_sq_real]; norm_num at h0; linarith
    nlinarith

/-! ### 4. Consequences for Regular, Finite-Rank, and Polynomially Decaying Spectra -/

/-- Consequence of `unweightedKRR_bounded_upper` for kernels whose Mercer eigenvalues satisfy
`RKHS.IsRegularEigenvalues μ c_reg`, expressed in terms of `δ = √(lam * B)` and the critical
dimension `RKHS.criticalDim μ δ`. -/
theorem unweightedKRR_bounded_regular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {c_reg : ℝ} (hreg : RKHS.IsRegularEigenvalues μ c_reg)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn_lam : 10 * κ ^ 2 ≤ (n : ℝ) * lam) :
    let δ : ℝ := Real.sqrt (lam * B)
    1 - 28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) - 1 / (n : ℝ) ^ 10 ≤
      (sampleMeasure P κ_w n).real {xw |
        l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ≤
          4 * δ ^ 2 * ‖f_star‖ ^ 2 +
            80 * (1 + c_reg) * σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) *
              (Real.log n / (n : ℝ))} := by
  intro δ
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hLR.one_le_bound
  have hn_pos : 0 < n := nat_pos_of_kappa_le hκ.kappa_pos hn_lam
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_le_of_lt hn_pos))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (mul_pos hlam hB_pos)
  have hδ_sq : δ ^ 2 = lam * B := Real.sq_sqrt (mul_pos hlam hB_pos).le
  have htsum : (∑' j : ℕ, μ j / (μ j + lam * B)) ≤
      (1 + c_reg) * (RKHS.criticalDim μ δ : ℝ) := by
    rw [← hδ_sq]; exact RKHS.tsum_eigenvalue_div_add_le_of_regular hreg hδ_pos
  refine (unweightedKRR_bounded_upper hLR hM hκ hw f_star hlam hn_lam).trans
    (measureReal_mono fun xw hxw ↦ show l2ErrorSq Q _ _ ≤ _ from le_trans hxw ?_)
  rw [hδ_sq]
  have hmul := mul_le_mul_of_nonneg_left htsum
    (show 0 ≤ 80 * σ ^ 2 * B * (Real.log (n : ℝ) / (n : ℝ)) by positivity)
  linarith

/-- High-probability $L^2(Q)$ rate `84 * σ ^ 2 * B * (D * log n / n)` for unweighted KRR on a
finite-rank Mercer kernel (`μ j = 0` for `D ≤ j`) with `‖f_star‖ ≤ 1` and regularization
`lam = σ ^ 2 * D * log n / n`. -/
theorem unweightedKRR_bounded_finiteRank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {D : ℕ} (hD : ∀ j : ℕ, D ≤ j → μ j = 0)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {f_star : H} (hf_star : ‖f_star‖ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (hn_D : 10 * κ ^ 2 ≤ σ ^ 2 * (D : ℝ) * Real.log n)
    {lam : ℝ} (hlam : 0 < lam) (hlam_eq : lam = σ ^ 2 * (D : ℝ) * Real.log n / (n : ℝ)) :
    1 - 28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) - 1 / (n : ℝ) ^ 10 ≤
      (sampleMeasure P κ_w n).real {xw |
        l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ≤
          84 * σ ^ 2 * B * ((D : ℝ) * Real.log n / (n : ℝ))} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hLR.one_le_bound
  have hn_lam : 10 * κ ^ 2 ≤ (n : ℝ) * lam := by
    rw [hlam_eq, mul_div_cancel₀ _ hn_pos.ne']; exact hn_D
  have htsum : (∑' j : ℕ, μ j / (μ j + lam * B)) ≤ (D : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range D) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; rw [hD j hj, zero_div]]
    exact (Finset.sum_le_sum fun j _ ↦ div_le_one_of_le₀
      (by linarith [mul_pos hlam hB_pos])
      (by linarith [hM.mercer_eigenvalues.nonneg j, mul_pos hlam hB_pos])).trans_eq (by simp)
  have hf_sq : ‖f_star‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f_star]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  refine (unweightedKRR_bounded_upper hLR hM hκ hw f_star hlam hn_lam).trans
    (measureReal_mono fun xw hxw ↦ show l2ErrorSq Q _ _ ≤ _ from le_trans hxw ?_)
  have hbias_le : 4 * lam * B * ‖f_star‖ ^ 2 ≤
      4 * σ ^ 2 * B * ((D : ℝ) * Real.log n / (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hf_sq (by positivity)).trans_eq (by rw [hlam_eq]; ring)
  have hvar_le : 80 * σ ^ 2 * B * (Real.log n / (n : ℝ)) * (∑' j : ℕ, μ j / (μ j + lam * B)) ≤
      80 * σ ^ 2 * B * ((D : ℝ) * Real.log n / (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left htsum (by positivity)).trans_eq (by ring)
  linarith

/-- High-probability $L^2(Q)$ rate `(σ ^ 2 * B * log n / n) ^ (2 * α / (2 * α + 1))` for
unweighted KRR under `α`-polynomial Mercer eigenvalue decay `μ j ≤ c₀ * (j + 1) ^ (-(2 * α))`
with `1 / 2 < α` and `‖f_star‖ ≤ 1`. -/
theorem unweightedKRR_bounded_polyDecay {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {α c₀ : ℝ} (hα : 1 / 2 < α) (hc₀ : 0 < c₀)
    (hdecay : ∀ j : ℕ, μ j ≤ c₀ * ((j + 1 : ℝ) ^ (-(2 * α))))
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {f_star : H} (hf_star : ‖f_star‖ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam)
    (hlam_eq : lam = B ^ (-1 / (2 * α + 1)) *
      (σ ^ 2 * Real.log n / (n : ℝ)) ^ (2 * α / (2 * α + 1)))
    (hn_lam : 10 * κ ^ 2 / (n : ℝ) ≤ lam) :
    1 - 28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) - 1 / (n : ℝ) ^ 10 ≤
      (sampleMeasure P κ_w n).real {xw |
        l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ≤
          (4 + 80 * (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α))) *
            (σ ^ 2 * B * Real.log n / (n : ℝ)) ^ (2 * α / (2 * α + 1))} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hLR.one_le_bound
  have hn_lam' : 10 * κ ^ 2 ≤ (n : ℝ) * lam := by
    have h1 := (div_le_iff₀ hn_pos).mp hn_lam; linarith
  have hα_pos : 0 < α := by linarith
  have h2α1_pos : 0 < 2 * α + 1 := by linarith
  have hexp_ne : (2 * α / (2 * α + 1) : ℝ) ≠ 0 := div_ne_zero (by linarith) h2α1_pos.ne'
  set A_base : ℝ := σ ^ 2 * Real.log n / (n : ℝ)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hA_pos : 0 < A_base := by
    rcases (show 0 ≤ A_base by dsimp [A_base]; positivity).eq_or_lt with hA0 | hlt
    · exfalso; rw [← hA0, Real.zero_rpow hexp_ne, mul_zero] at hlam_eq; linarith
    · exact hlt
  set S_rate : ℝ := σ ^ 2 * B * Real.log n / (n : ℝ)
  have hS_eq : S_rate = B * A_base := by dsimp [S_rate, A_base]; ring
  have hS_pos : 0 < S_rate := by rw [hS_eq]; exact mul_pos hB_pos hA_pos
  have hlamB : lam * B = S_rate ^ (2 * α / (2 * α + 1)) := by
    rw [hlam_eq, mul_right_comm, ← Real.rpow_add_one hB_pos.ne',
      show -1 / (2 * α + 1) + 1 = 2 * α / (2 * α + 1) by field_simp [h2α1_pos.ne']; ring,
      ← Real.mul_rpow hB_pos.le hA_pos.le, ← hS_eq]
  set δ : ℝ := Real.sqrt (lam * B)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (mul_pos hlam hB_pos)
  have hδ_sq : δ ^ 2 = lam * B := Real.sq_sqrt (mul_pos hlam hB_pos).le
  have htsum : (∑' j : ℕ, μ j / (μ j + lam * B)) ≤
      (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α)) * δ ^ (-(1 / α)) := by
    rw [← hδ_sq]
    exact RKHS.tsum_div_add_le_of_poly_decay hα hc₀ hδ_pos hM.mercer_eigenvalues.nonneg hdecay
  have hS_mul_δ : S_rate * δ ^ (-(1 / α)) = S_rate ^ (2 * α / (2 * α + 1)) := by
    have hδ_rpow : δ = S_rate ^ (α / (2 * α + 1)) := by
      dsimp [δ]; rw [hlamB, Real.sqrt_eq_rpow, ← Real.rpow_mul hS_pos.le]
      congr 1; field_simp [h2α1_pos.ne']
    rw [hδ_rpow, ← Real.rpow_mul hS_pos.le,
      show (α / (2 * α + 1)) * (-(1 / α)) = -1 / (2 * α + 1) by
        field_simp [hα_pos.ne', h2α1_pos.ne']]
    calc S_rate * S_rate ^ (-1 / (2 * α + 1))
        = S_rate ^ (1 : ℝ) * S_rate ^ (-1 / (2 * α + 1)) := by rw [Real.rpow_one]
      _ = S_rate ^ (1 + -1 / (2 * α + 1)) := (Real.rpow_add hS_pos _ _).symm
      _ = S_rate ^ (2 * α / (2 * α + 1)) := by congr 1; field_simp [h2α1_pos.ne']; ring
  have hf_sq : ‖f_star‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f_star]
  refine (unweightedKRR_bounded_upper hLR hM hκ hw f_star hlam hn_lam').trans
    (measureReal_mono fun xw hxw ↦ show l2ErrorSq Q _ _ ≤ _ from le_trans hxw ?_)
  have hbias_le : 4 * lam * B * ‖f_star‖ ^ 2 ≤ 4 * S_rate ^ (2 * α / (2 * α + 1)) :=
    (mul_le_mul_of_nonneg_left hf_sq (by positivity)).trans_eq
      (by rw [mul_one, mul_assoc 4 lam B, hlamB])
  have hvar_le : 80 * σ ^ 2 * B * (Real.log n / (n : ℝ)) * (∑' j : ℕ, μ j / (μ j + lam * B)) ≤
      80 * (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α)) * S_rate ^ (2 * α / (2 * α + 1)) := by
    rw [show 80 * σ ^ 2 * B * (Real.log n / (n : ℝ)) = 80 * S_rate by dsimp [S_rate]; ring]
    refine (mul_le_mul_of_nonneg_left htsum (by positivity)).trans_eq ?_
    calc 80 * S_rate * ((2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α)) * δ ^ (-(1 / α)))
        = 80 * (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α)) * (S_rate * δ ^ (-(1 / α))) := by ring
      _ = _ := by rw [hS_mul_δ]
  linarith

/-! ### 5. Unweighted KRR Consistency under Second-Moment Bounded Likelihood Ratios -/

private lemma sq_inner_targetCovOp_le_of_isMomentBoundedLR {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {ρ : X → ℝ} {V_sq : ℝ}
    (hLR : IsMomentBoundedLR P Q ρ V_sq) {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) (u : H) :
    (⟪hM.targetCovOp u, u⟫_ℝ) ^ 2 ≤ V_sq * κ ^ 2 * ‖u‖ ^ 2 * ⟪RKHS.covOp H P u, u⟫_ℝ := by
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hint_cov := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel (P := P) hκ
  have hint_u2 : Integrable (fun x : X ↦ (u x) ^ 2) P := by
    refine Integrable.of_bound (((hM.measurable_apply u).pow_const 2).aestronglyMeasurable)
      ((κ * ‖u‖) ^ 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hκ.abs_apply_le u x) 2
  have hint_ρu2 : Integrable (fun x : X ↦ ρ x * (u x) ^ 2) P :=
    (hLR.hasLR.integrable_iff (g := fun x : X ↦ (u x) ^ 2)).mp (hM.integrable_sq_apply u)
  set I : ℝ := ⟪hM.targetCovOp u, u⟫_ℝ
  have hI_eq : I = ∫ x, ρ x * (u x) ^ 2 ∂P := by
    dsimp [I]; rw [hM.inner_targetCovOp_self, l2ErrorSq_zero_right, hLR.hasLR.integral_eq_mul]
  have hcov_u : ⟪RKHS.covOp H P u, u⟫_ℝ = ∫ x, (u x) ^ 2 ∂P := by
    rw [RKHS.inner_covOp_eq_integral H hint_cov]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
  set t : ℝ := I / V_sq
  have hpt (x : X) : 2 * t * (ρ x * (u x) ^ 2) ≤
      t ^ 2 * ρ x ^ 2 + κ ^ 2 * ‖u‖ ^ 2 * (u x) ^ 2 := by
    have hu_sq : (u x) ^ 2 ≤ κ ^ 2 * ‖u‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hκ.abs_apply_le u x) 2
      rwa [sq_abs, mul_pow] at h1
    have hu4 : (u x) ^ 4 ≤ κ ^ 2 * ‖u‖ ^ 2 * (u x) ^ 2 := by
      calc (u x) ^ 4 = (u x) ^ 2 * (u x) ^ 2 := by ring
        _ ≤ κ ^ 2 * ‖u‖ ^ 2 * (u x) ^ 2 := mul_le_mul_of_nonneg_right hu_sq (sq_nonneg _)
    nlinarith [sq_nonneg (t * ρ x - (u x) ^ 2), hu4]
  have hint_add : Integrable (fun x : X ↦ t ^ 2 * ρ x ^ 2 + κ ^ 2 * ‖u‖ ^ 2 * (u x) ^ 2) P :=
    (hLR.integrable_sq.const_mul (t ^ 2)).add (hint_u2.const_mul (κ ^ 2 * ‖u‖ ^ 2))
  have hint_ineq := integral_mono (hint_ρu2.const_mul (2 * t)) hint_add hpt
  rw [integral_const_mul, ← hI_eq, integral_add (hLR.integrable_sq.const_mul _)
    (hint_u2.const_mul _), integral_const_mul, integral_const_mul, ← hcov_u] at hint_ineq
  have hstep : 2 * t * I ≤ t ^ 2 * V_sq + κ ^ 2 * ‖u‖ ^ 2 * ⟪RKHS.covOp H P u, u⟫_ℝ := by
    nlinarith [hint_ineq, hLR.integral_sq_le, sq_nonneg t]
  have halg : 2 * t * I - t ^ 2 * V_sq = I ^ 2 / V_sq := by
    dsimp [t]; field_simp [hV_pos.ne']; ring
  have hmul := (div_le_iff₀ hV_pos).mp (show I ^ 2 / V_sq ≤
    κ ^ 2 * ‖u‖ ^ 2 * ⟪RKHS.covOp H P u, u⟫_ℝ by linarith)
  linarith

/-- Regularized population covariance Loewner domination
`2 * √(lam / (V_sq * κ ^ 2)) • hM.targetCovOp ≤ RKHS.covOp H P + lam • 1` under a second-moment
bounded likelihood ratio `IsMomentBoundedLR P Q ρ V_sq` and `κ`-bounded kernel. -/
theorem targetCovOp_le_covOp_add_smul_of_isMomentBoundedLR {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {ρ : X → ℝ} {V_sq : ℝ}
    (hLR : IsMomentBoundedLR P Q ρ V_sq) {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (2 * Real.sqrt (lam / (V_sq * κ ^ 2))) • hM.targetCovOp ≤
      RKHS.covOp H P + lam • (1 : H →L[ℝ] H) := by
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hκ_pos : 0 < κ := hκ.kappa_pos
  have hint_cov := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel (P := P) hκ
  set c : ℝ := 2 * Real.sqrt (lam / (V_sq * κ ^ 2))
  have hsa_lhs : IsSelfAdjoint (c • hM.targetCovOp) :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all c) hM.isSelfAdjoint_targetCovOp
  have hsa_rhs : IsSelfAdjoint (RKHS.covOp H P + lam • (1 : H →L[ℝ] H)) :=
    (RKHS.isSelfAdjoint_covOp H hint_cov).add
      (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _))
  rw [loewner_le_iff_forall_inner_of_isSelfAdjoint hsa_lhs hsa_rhs]
  intro u
  simp only [smul_apply, add_apply, one_apply_eq_self, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq]
  have hcov_nn : 0 ≤ ⟪RKHS.covOp H P u, u⟫_ℝ := by
    have hpos := RKHS.isPositive_covOp H hint_cov
    rw [isPositive_def'] at hpos; simpa [reApplyInnerSelf_apply] using hpos.2 u
  have hrhs_nn : 0 ≤ ⟪RKHS.covOp H P u, u⟫_ℝ + lam * ‖u‖ ^ 2 := by positivity
  have hcs := sq_inner_targetCovOp_le_of_isMomentBoundedLR hLR hM hκ u
  have hsq_le : (c * ⟪hM.targetCovOp u, u⟫_ℝ) ^ 2 ≤
      (⟪RKHS.covOp H P u, u⟫_ℝ + lam * ‖u‖ ^ 2) ^ 2 := by
    have hc_sq : c ^ 2 = 4 * (lam / (V_sq * κ ^ 2)) := by
      dsimp [c]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    calc (c * ⟪hM.targetCovOp u, u⟫_ℝ) ^ 2
        = 4 * (lam / (V_sq * κ ^ 2)) * (⟪hM.targetCovOp u, u⟫_ℝ) ^ 2 := by rw [mul_pow, hc_sq]
      _ ≤ 4 * (lam / (V_sq * κ ^ 2)) * (V_sq * κ ^ 2 * ‖u‖ ^ 2 * ⟪RKHS.covOp H P u, u⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 4 * (lam * ‖u‖ ^ 2) * ⟪RKHS.covOp H P u, u⟫_ℝ := by field_simp [hV_pos.ne', hκ_pos.ne']
      _ ≤ (⟪RKHS.covOp H P u, u⟫_ℝ + lam * ‖u‖ ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (⟪RKHS.covOp H P u, u⟫_ℝ - lam * ‖u‖ ^ 2)]
  nlinarith [abs_le_of_sq_le_sq' hsq_le hrhs_nn]

/-- High-probability $L^2(Q)$ prediction error bound for unweighted kernel ridge regression under
a second-moment bounded likelihood ratio `IsMomentBoundedLR P Q ρ V_sq`, establishing consistency
without importance reweighting. -/
theorem unweightedKRR_momentBounded_upper {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn_lam : 10 * κ ^ 2 ≤ (n : ℝ) * lam) :
    1 - 28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) - 1 / (n : ℝ) ^ 10 ≤
      (sampleMeasure P κ_w n).real {xw |
        l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ≤
          2 * Real.sqrt (lam * V_sq * κ ^ 2) * ‖f_star‖ ^ 2 +
            40 * (σ ^ 2 * Real.log n / (n : ℝ)) * (κ ^ 2 / lam)} := by
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hκ_pos : 0 < κ := hκ.kappa_pos
  have hn_pos : 0 < n := nat_pos_of_kappa_le hκ_pos hn_lam
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_le_of_lt hn_pos))
  have hint_cov := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel (P := P) hκ
  refine measureReal_sampleMeasure_krr_of_goodEvent hM hκ hw f_star hlam hn_lam
    (B_bound := Real.sqrt (lam * V_sq * κ ^ 2) * ‖f_star‖ ^ 2)
    (V_trace := κ ^ 2 / (4 * lam)) (by positivity) ?_ ?_ ?_
  · intro x hx
    set R_hat : H →L[ℝ] H := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
    set g : H := lam • R_hat f_star
    have hg_eq : RKHS.empiricalCovOp H x g = lam • (f_star - g) := by
      have h1 : (RKHS.empiricalResolvent H x hlam) g = lam • f_star := by
        dsimp [g]; rw [map_smul]
        exact congrArg (lam • ·) ((RKHS.empiricalResolvent H x hlam).apply_symm_apply f_star)
      rw [RKHS.empiricalResolvent_apply] at h1
      rw [smul_sub]; exact eq_sub_of_add_eq h1
    have hpyth : 2 * ⟪RKHS.empiricalCovOp H x g, g⟫_ℝ + lam * ‖g‖ ^ 2 +
        lam * ‖f_star - g‖ ^ 2 = lam * ‖f_star‖ ^ 2 := by
      have hadd := norm_add_sq_real (f_star - g) g
      rw [sub_add_cancel] at hadd; rw [hg_eq, real_inner_smul_left]; nlinarith
    have hemp_nn : 0 ≤ ⟪RKHS.empiricalCovOp H x g, g⟫_ℝ := by
      rw [inner_empiricalCovOp_self]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hg_norm : ‖g‖ ^ 2 ≤ ‖f_star‖ ^ 2 :=
      le_of_mul_le_mul_left (by nlinarith [sq_nonneg ‖f_star - g‖]) hlam
    have hgood_g := goodEventBounded_inner_le hM hκ hx g
    have hcov_g : ⟪RKHS.covOp H P g, g⟫_ℝ ≤ lam * ‖f_star‖ ^ 2 := by
      nlinarith [sq_nonneg ‖f_star - g‖]
    have hcov_nn : 0 ≤ ⟪RKHS.covOp H P g, g⟫_ℝ := by
      have hpos := RKHS.isPositive_covOp H hint_cov
      rw [isPositive_def'] at hpos; simpa [reApplyInnerSelf_apply] using hpos.2 g
    have hcs := sq_inner_targetCovOp_le_of_isMomentBoundedLR hLR hM hκ g
    have hsq_le : (⟪hM.targetCovOp g, g⟫_ℝ) ^ 2 ≤
        (Real.sqrt (lam * V_sq * κ ^ 2) * ‖f_star‖ ^ 2) ^ 2 := by
      have hprod : ‖g‖ ^ 2 * ⟪RKHS.covOp H P g, g⟫_ℝ ≤ ‖f_star‖ ^ 2 * (lam * ‖f_star‖ ^ 2) :=
        mul_le_mul hg_norm hcov_g hcov_nn (sq_nonneg _)
      calc (⟪hM.targetCovOp g, g⟫_ℝ) ^ 2
          ≤ (V_sq * κ ^ 2) * (‖g‖ ^ 2 * ⟪RKHS.covOp H P g, g⟫_ℝ) := by linarith
        _ ≤ (V_sq * κ ^ 2) * (‖f_star‖ ^ 2 * (lam * ‖f_star‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (Real.sqrt (lam * V_sq * κ ^ 2) * ‖f_star‖ ^ 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hg_target_le : ⟪hM.targetCovOp g, g⟫_ℝ ≤
        Real.sqrt (lam * V_sq * κ ^ 2) * ‖f_star‖ ^ 2 := by
      nlinarith [abs_le_of_sq_le_sq' hsq_le (by positivity)]
    have hg_target_eq : ⟪hM.targetCovOp g, g⟫_ℝ =
        lam ^ 2 * ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ := by
      dsimp [g]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    linarith
  · intro x _
    have h1_nn : (0 : H →L[ℝ] H) ≤ 1 := by
      rw [nonneg_iff_isPositive, isPositive_def']
      exact ⟨IsSelfAdjoint.one _, fun v ↦ by simp [reApplyInnerSelf_apply]⟩
    have hT_nn : 0 ≤ (4 * lam)⁻¹ • (1 : H →L[ℝ] H) := smul_nonneg (by positivity) h1_nn
    have hinv4 :
        let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
        R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat ≤ (4 * lam)⁻¹ • (1 : H →L[ℝ] H) := by
      dsimp only; rw [empiricalResolvent_eq_posAddSmulEquiv]
      exact posAddSmulEquiv_symm_comp_self_comp_symm_le_inv_four_mul
        (RKHS.empiricalCovOp H x) (RKHS.isPositive_empiricalCovOp H x) hlam
    have htr_le := operatorTrace_conj_empirical_le_of_le hM x hlam hT_nn hinv4
    have hS1S : CFC.sqrt hM.targetCovOp ∘L (1 : H →L[ℝ] H) ∘L CFC.sqrt hM.targetCovOp =
        hM.targetCovOp := by
      rw [show (1 : H →L[ℝ] H) ∘L CFC.sqrt hM.targetCovOp = CFC.sqrt hM.targetCovOp from
        ContinuousLinearMap.ext fun _ ↦ rfl]
      exact cfcSqrt_comp_cfcSqrt hM.nonneg_targetCovOp
    rw [smul_comp, comp_smul, hS1S, operatorTrace_smul, hM.operatorTrace_targetCovOp] at htr_le
    exact (htr_le.trans (mul_le_mul_of_nonneg_left
      (hM.tsum_eigenvalues_le_sq_of_isKappaBoundedKernel hκ) (by positivity))).trans_eq (by ring)
  · intro a b ha hb
    have h0 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0
    have hyoung : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by rw [norm_add_sq_real]; linarith
    have hnonneg_term : 0 ≤ (σ ^ 2 * Real.log (n : ℝ) / (n : ℝ)) * (κ ^ 2 / lam) := by positivity
    nlinarith [show 2 * (30 * σ ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) * (κ ^ 2 / (4 * lam))) =
      15 * (σ ^ 2 * Real.log (n : ℝ) / (n : ℝ)) * (κ ^ 2 / lam) by ring]

end

end Papers.arxiv_2205_02986
