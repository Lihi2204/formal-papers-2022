module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.UpperBoundLift

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Regret Upper Bounds via Smooth PDE Supersolutions

Formalization of Section 4 (Eq. `\label{eq:forecasterstrategy}` and Proposition 4.1
`\label{prop:upperbound}`) of Bayraktar, Ekren, and Zhang, *A PDE approach for regret bounds under
partial monitoring* (`arXiv:2209.01256v1`, `arXiv:2209.01256`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.beliefAtHistory`,
  `Papers.arxiv_2209_01256.gradForecasterDist`,
  `Papers.arxiv_2209_01256.supersolutionStrategy`: feedback forecaster strategy
  $\beta^*_n(m) = D_m \Phi(t_n, \widetilde{m}, [\widetilde{m}])$.
- `Papers.arxiv_2209_01256.supersolutionStrategy_regret_le`,
  `Papers.arxiv_2209_01256.supersolutionStrategy_sup_regret_le`,
  `Papers.arxiv_2209_01256.tendsto_supersolutionStrategy_upperBound`: non-asymptotic and
  asymptotic regret upper bounds directly for $\beta^*$
  (Proposition 4.1).
- `Papers.arxiv_2209_01256.upperBound_of_simpleSupersolution`,
  `Papers.arxiv_2209_01256.tendsto_upperBound_of_simpleSupersolution`: resulting minimax value
  upper bounds for $v_T(m_0)$.

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  - Sec. 4, Eq. `\label{eq:forecasterstrategy}` & Prop. 4.1 `\label{prop:upperbound}` (L645–715):
    `beliefAtHistory`, `gradForecasterDist`, `supersolutionStrategy`,
    `supersolutionStrategy_regret_le`, `supersolutionStrategy_sup_regret_le`,
    `tendsto_supersolutionStrategy_upperBound`, `upperBound_of_simpleSupersolution`,
    `tendsto_upperBound_of_simpleSupersolution`.

## Formalization notes

See `Papers/arxiv_2209_01256/README.md` (`## Formalization Notes`, item 2) and `Errata.lean`
(`erratum_upperbound_nonneg_grad_counterexample`) for the coordinatewise nonnegativity
$\partial_{x^i}\phi \ge 0$ required so $\beta^*_n(m) = \partial_x \phi(t_n, [\widetilde{m}])$
lies in the probability simplex $\mathcal{P}([K])$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set intervalIntegral
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev P₂ (K : ℕ) : Type := TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))
private abbrev Prob (K : ℕ) : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
private abbrev Meas (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))
private abbrev Mat (K : ℕ) : Type := Matrix (Fin K) (Fin K) ℝ

/-! ### Section 2: Feedback Strategy and Regret Upper Bound (Proposition 4.1) -/

section SupersolutionUpperBound

/-- Accumulated Bayesian belief $m_n$ along an $n$-round history `h : History K n`. -/
def beliefAtHistory {K : ℕ} : {n : ℕ} → History K n →
    ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
  | 0, h => h.1
  | n + 1, h =>
      updateBelief (beliefAtHistory (h.1, Fin.init h.2))
        (h.2 (Fin.last n)).1 (h.2 (Fin.last n)).2

/-- `beliefAtHistory` at round `0` returns the initial belief `h.1`. -/
@[simp] lemma beliefAtHistory_zero {K : ℕ} (h : History K 0) :
    beliefAtHistory h = h.1 := rfl

/-- Updating belief along `prependHistory m a₀ y₀ h'` is identical to updating along
`(updateBelief m a₀ y₀, h'.2)`. -/
lemma beliefAtHistory_prependHistory {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a₀ : AdvDist K) (y₀ : Signal K) :
    ∀ {s : ℕ} (h' : History K s),
      beliefAtHistory (prependHistory m a₀ y₀ h') =
        beliefAtHistory (updateBelief m a₀ y₀, h'.2)
  | 0, h' => rfl
  | s + 1, h' => by
      have ih := beliefAtHistory_prependHistory m a₀ y₀ (h'.1, Fin.init h'.2)
      have hinit2 : Fin.init (prependHistory m a₀ y₀ h').2 =
          (prependHistory m a₀ y₀ (h'.1, Fin.init h'.2)).2 :=
        funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
      have hlast : (prependHistory m a₀ y₀ h').2 (Fin.last (s + 1)) = h'.2 (Fin.last s) := by
        have hfl : Fin.last (s + 1) = (Fin.last s).succ := by ext; simp
        rw [hfl]; rfl
      change updateBelief (beliefAtHistory (m, Fin.init (prependHistory m a₀ y₀ h').2))
          ((prependHistory m a₀ y₀ h').2 (Fin.last (s + 1))).1
          ((prependHistory m a₀ y₀ h').2 (Fin.last (s + 1))).2 =
        updateBelief (beliefAtHistory (updateBelief m a₀ y₀, Fin.init h'.2))
          (h'.2 (Fin.last s)).1 (h'.2 (Fin.last s)).2
      rw [hinit2, hlast]
      exact congrArg (fun μ ↦ updateBelief μ (h'.2 (Fin.last s)).1 (h'.2 (Fin.last s)).2) ih

private lemma measurable_to_prob {α : Type*} [MeasurableSpace α] {K : ℕ}
    {f : α → Prob K} (hf : Measurable (fun x ↦ (f x : Meas K))) : Measurable f := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  exact hf ht

private lemma measurable_scaleMeasure {K : ℕ} (r : ℝ) :
    Measurable (fun m : Prob K ↦ scaleMeasure m r) := by
  refine measurable_to_prob (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_)
  have heq : (fun m : Prob K ↦ (scaleMeasure m r : Meas K) A) =
      fun m : Prob K ↦ (m : Meas K) ((r • ·) ⁻¹' A) := funext fun m ↦ by
    rw [toMeasure_scaleMeasure, Measure.map_apply (continuous_const_smul r).measurable hA]
  rw [heq]
  exact (Measure.measurable_coe ((continuous_const_smul r).measurable hA)).comp
    measurable_subtype_coe

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma measurable_updateBelief_uncurry {K : ℕ} :
    Measurable (fun q : Prob K × AdvDist K × Signal K ↦ updateBelief q.1 q.2.1 q.2.2) := by
  refine measurable_to_prob (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_)
  have hy_const : ∀ y₀ : Signal K,
      Measurable (fun p : Prob K × AdvDist K ↦ (updateBelief p.1 p.2 y₀ : Meas K) A) := by
    intro y₀
    have hzero : MeasurableSet {p : Prob K × AdvDist K | hatAdv p.2 y₀ = 0} :=
      ((measurable_hatAdv y₀).comp measurable_snd) (measurableSet_singleton 0)
    have hbranch : Measurable (fun p : Prob K × AdvDist K ↦
        ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y₀.1 j = y₀),
          ENNReal.ofReal (p.2.1 j / hatAdv p.2 y₀) *
            (p.1 : Meas K) ((· + stepVec y₀.1 j) ⁻¹' A)) := by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      have hw : Measurable (fun p : Prob K × AdvDist K ↦
          ENNReal.ofReal (p.2.1 j / hatAdv p.2 y₀)) :=
        ENNReal.measurable_ofReal.comp
          (((measurable_advDist_apply j).comp measurable_snd).div
            ((measurable_hatAdv y₀).comp measurable_snd))
      have hm : Measurable (fun p : Prob K × AdvDist K ↦
          (p.1 : Meas K) ((· + stepVec y₀.1 j) ⁻¹' A)) :=
        (Measure.measurable_coe ((continuous_add_const _).measurable hA)).comp
          (measurable_subtype_coe.comp measurable_fst)
      exact hw.mul hm
    have heq : (fun p : Prob K × AdvDist K ↦ (updateBelief p.1 p.2 y₀ : Meas K) A) =
        fun p : Prob K × AdvDist K ↦
          if hatAdv p.2 y₀ = 0 then (Measure.dirac (0 : E K)) A
          else ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y₀.1 j = y₀),
            ENNReal.ofReal (p.2.1 j / hatAdv p.2 y₀) *
              (p.1 : Meas K) ((· + stepVec y₀.1 j) ⁻¹' A) := funext fun p ↦ by
      split_ifs with h0
      · rw [toMeasure_updateBelief_eq_zero p.1 h0]
      · rw [toMeasure_updateBelief_of_ne_zero p.1 h0, measure_finset_sum_apply]
        refine Finset.sum_congr (by ext j; simp) fun j _ ↦ ?_
        rw [smul_apply, smul_eq_mul, toMeasure_shiftMeasure,
          Measure.map_apply (continuous_add_const _).measurable hA]
    rw [heq]
    exact Measurable.ite hzero measurable_const hbranch
  have hprod : Measurable (fun p : Signal K × (Prob K × AdvDist K) ↦
      (updateBelief p.2.1 p.2.2 p.1 : Meas K) A) :=
    measurable_from_prod_countable_right hy_const
  have hcomp_eq : (fun q : Prob K × AdvDist K × Signal K ↦
      (updateBelief q.1 q.2.1 q.2.2 : Meas K) A) =
      (fun p : Signal K × (Prob K × AdvDist K) ↦ (updateBelief p.2.1 p.2.2 p.1 : Meas K) A) ∘
        (fun q : Prob K × AdvDist K × Signal K ↦ (q.2.2, (q.1, q.2.1))) :=
    funext fun _ ↦ rfl
  rw [hcomp_eq]
  exact hprod.comp ((measurable_snd.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- `beliefAtHistory` is measurable for every horizon `n`. -/
lemma measurable_beliefAtHistory {K : ℕ} :
    ∀ {n : ℕ}, Measurable (beliefAtHistory (K := K) (n := n))
  | 0 => measurable_fst
  | n + 1 => by
      have hinit : Measurable (fun h : History K (n + 1) ↦ (h.1, Fin.init h.2)) :=
        measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply (Fin.castSucc j)).comp measurable_snd)
      have hlast : Measurable (fun h : History K (n + 1) ↦ h.2 (Fin.last n)) :=
        (measurable_pi_apply (Fin.last n)).comp measurable_snd
      have heq : beliefAtHistory (K := K) (n := n + 1) =
          (fun q : Prob K × AdvDist K × Signal K ↦ updateBelief q.1 q.2.1 q.2.2) ∘
            (fun h : History K (n + 1) ↦
              (beliefAtHistory (h.1, Fin.init h.2), h.2 (Fin.last n))) :=
        funext fun _ ↦ rfl
      rw [heq]
      exact measurable_updateBelief_uncurry.comp
        ((measurable_beliefAtHistory.comp hinit).prodMk hlast)

/-- Forecaster action distribution
$\beta^*_n(m) = \int \partial_x \phi(t_n, x) \, d\widetilde{m}(x)$,
falling back to `diracForecaster ⟨0, hK⟩` outside the simplex. -/
def gradForecasterDist {K : ℕ} (hK : 0 < K) (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (T n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : ForecasterDist K :=
  @dite _ (ProbabilityTheory.IsProbDist
      (fun i : Fin K ↦ expectVec (spatialGrad φ ((n : ℝ) / (T : ℝ)))
        (scaleMeasure m ((Real.sqrt T)⁻¹)) i))
    (Classical.propDecidable _)
    (fun h ↦ ⟨fun i ↦ expectVec (spatialGrad φ ((n : ℝ) / (T : ℝ)))
      (scaleMeasure m ((Real.sqrt T)⁻¹)) i, h⟩)
    (fun _ ↦ diracForecaster ⟨0, hK⟩)

private lemma integral_finsetSum_eq_ub {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Under `IsSimplePDESupersolution φ` and `n < T`, `gradForecasterDist` agrees identically
with the expected spatial gradient `expectVec (spatialGrad φ (n / T)) (scaleMeasure m (√T)⁻¹)`. -/
lemma gradForecasterDist_apply_of_supersolution {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} (hsup : IsSimplePDESupersolution φ)
    {T n : ℕ} (hT : 0 < T) (hn : n < T)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) (i : Fin K) :
    (gradForecasterDist hK φ T n m).1 i =
      expectVec (spatialGrad φ ((n : ℝ) / (T : ℝ)))
        (scaleMeasure m ((Real.sqrt T)⁻¹)) i := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set tn : ℝ := (n : ℝ) / (T : ℝ)
  have htn : tn ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hTR).mpr (by exact_mod_cast hn)⟩
  have hcd2 : ContDiff ℝ 2 (φ tn) := hsup.1 tn htn
  have h1 : Differentiable ℝ (φ tn) := (hcd2.of_le one_le_two).differentiable one_ne_zero
  have hcont_g : ∀ k : Fin K, Continuous (fun x : E K ↦ spatialGrad φ tn x k) := fun k ↦ by
    simp_rw [spatialGrad_apply]
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec K k)).continuous.comp
      (hcd2.continuous_fderiv (by norm_num))
  have hnonneg_x : ∀ (x : E K) (k : Fin K), 0 ≤ spatialGrad φ tn x k := hsup.2.2.2.2.2 tn htn
  have hsum_x : ∀ x : E K, ∑ k : Fin K, spatialGrad φ tn x k = 1 := fun x ↦
    sum_spatialGrad_eq_one_of_shift (h1 x) (hsup.2.2.2.2.1 tn ⟨htn.1, htn.2.le⟩ x)
  have hle1_x : ∀ (x : E K) (k : Fin K), spatialGrad φ tn x k ≤ 1 := fun x k ↦ by
    rw [← hsum_x x]
    exact Finset.single_le_sum (fun j _ ↦ hnonneg_x x j) (Finset.mem_univ k)
  let μtilde : Prob K := scaleMeasure m ((Real.sqrt T)⁻¹)
  have hint_g : ∀ k : Fin K, Integrable (fun x : E K ↦ spatialGrad φ tn x k) (μtilde : Meas K) :=
    fun k ↦ Integrable.of_bound (hcont_g k).aestronglyMeasurable 1 (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg_x x k)]
      exact hle1_x x k)
  have hprob : ProbabilityTheory.IsProbDist
      (fun k : Fin K ↦ expectVec (spatialGrad φ tn) μtilde k) := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · dsimp only
      rw [expectVec_apply]
      exact integral_nonneg fun x ↦ hnonneg_x x k
    · simp_rw [expectVec_apply]
      rw [← integral_finsetSum_eq_ub Finset.univ _ fun k _ ↦ hint_g k]
      simp_rw [hsum_x, MeasureTheory.integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hgrad_eq : gradForecasterDist hK φ T n m =
      ⟨fun k ↦ expectVec (spatialGrad φ tn) μtilde k, hprob⟩ := by
    dsimp only [gradForecasterDist]
    generalize Classical.propDecidable
      (ProbabilityTheory.IsProbDist
        (fun i : Fin K ↦ expectVec (spatialGrad φ tn) μtilde i)) = dec
    cases dec with
    | isTrue _ => rfl
    | isFalse h => exact absurd hprob h
  rw [hgrad_eq]

/-- Measurability of the feedback gradient forecaster map `gradForecasterDist`. -/
lemma measurable_gradForecasterDist {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} (hsup : IsSimplePDESupersolution φ)
    {T n : ℕ} (hT : 0 < T) (hn : n < T) :
    Measurable (gradForecasterDist hK φ T n) := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set tn : ℝ := (n : ℝ) / (T : ℝ)
  have htn : tn ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hTR).mpr (by exact_mod_cast hn)⟩
  have hcd2 : ContDiff ℝ 2 (φ tn) := hsup.1 tn htn
  have hnonneg_x : ∀ (x : E K) (k : Fin K), 0 ≤ spatialGrad φ tn x k := hsup.2.2.2.2.2 tn htn
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i ↦ ?_)
  change Measurable (fun m : Prob K ↦ (gradForecasterDist hK φ T n m).1 i)
  have heq : (fun m : Prob K ↦ (gradForecasterDist hK φ T n m).1 i) =
      fun m : Prob K ↦
        ∫ x, spatialGrad φ tn x i ∂(scaleMeasure m ((Real.sqrt T)⁻¹) : Meas K) :=
    funext fun m ↦ gradForecasterDist_apply_of_supersolution hK hsup hT hn m i
  rw [heq]
  have hcont_g : Continuous (fun x : E K ↦ spatialGrad φ tn x i) := by
    simp_rw [spatialGrad_apply]
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec K i)).continuous.comp
      (hcd2.continuous_fderiv (by norm_num))
  have heq_lint : (fun m : Prob K ↦
      ∫ x, spatialGrad φ tn x i ∂(scaleMeasure m ((Real.sqrt T)⁻¹) : Meas K)) =
      fun m : Prob K ↦
        (∫⁻ x, ENNReal.ofReal (spatialGrad φ tn x i)
          ∂(scaleMeasure m ((Real.sqrt T)⁻¹) : Meas K)).toReal := funext fun m ↦
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ hnonneg_x x i)
      hcont_g.aestronglyMeasurable
  rw [heq_lint]
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hcont_g.measurable)).comp
      (measurable_subtype_coe.comp (measurable_scaleMeasure ((Real.sqrt T)⁻¹))))

/-- Feedback forecaster strategy $\beta^* = (\beta^*_0, \dots, \beta^*_{T-1})$ induced by a
smooth supersolution $\phi$ via `\label{eq:forecasterstrategy}`:
$\beta^*_n(h_n) = D_m \Phi(t_n, \widetilde{m}_n, [\widetilde{m}_n])$. -/
def supersolutionStrategy {K : ℕ} (hK : 0 < K) (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (hsup : IsSimplePDESupersolution φ) {T : ℕ} (hT : 0 < T) : ForecasterStrategy K T :=
  fun s ↦ ⟨fun h ↦ gradForecasterDist hK φ T s.1 (beliefAtHistory h),
    (measurable_gradForecasterDist hK hsup hT s.isLt).comp measurable_beliefAtHistory⟩

private def offsetSupersolutionStrategy {K : ℕ} (hK : 0 < K) (φ : ℝ → E K → ℝ)
    (hsup : IsSimplePDESupersolution φ) {T : ℕ} (hT : 0 < T) (k : ℕ) (hk : k ≤ T) :
    ForecasterStrategy K k :=
  fun s ↦ ⟨fun h ↦ gradForecasterDist hK φ T (T - k + s.1) (beliefAtHistory h),
    (measurable_gradForecasterDist hK hsup hT (by omega)).comp measurable_beliefAtHistory⟩

private lemma regret_congr_forecaster {K n : ℕ} (m : Prob K) (α : AdvStrategy K n)
    {β₁ β₂ : ForecasterStrategy K n}
    (hβ : ∀ (s : Fin n) (h : History K s), h.1 = m → (β₁ s).1 h = (β₂ s).1 h) :
    regret n m α β₁ = regret n m α β₂ := by
  have hpw : ∀ ω, pathWeight m α β₁ ω = pathWeight m α β₂ ω := fun ω ↦ by
    rw [pathWeight_def, pathWeight_def]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have h1 : ∀ (k : ℕ) (hk : k ≤ n), (pathHistory m α ω k hk).1 = m := by
      intro k hk; cases k <;> rfl
    dsimp only
    rw [hβ s _ (h1 s.1 s.isLt.le)]
  rw [regret_eq_sum_pathWeight, regret_eq_sum_pathWeight]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [hpw ω]

private lemma regret_tailForecaster_offsetSupersolutionStrategy {K : ℕ} (hK : 0 < K)
    {φ : ℝ → E K → ℝ} (hsup : IsSimplePDESupersolution φ) {T k : ℕ} (hT : 0 < T)
    (hk : k + 1 ≤ T) (m : Prob K) (a₀ : AdvDist K) (y₀ : Signal K) (α : AdvStrategy K k) :
    regret k (updateBelief m a₀ y₀) α
      (tailForecaster m a₀ y₀ (offsetSupersolutionStrategy hK φ hsup hT (k + 1) hk)) =
    regret k (updateBelief m a₀ y₀) α
      (offsetSupersolutionStrategy hK φ hsup hT k (by omega)) := by
  refine regret_congr_forecaster (updateBelief m a₀ y₀) α fun s h hh ↦ ?_
  change gradForecasterDist hK φ T (T - (k + 1) + (s.succ : ℕ))
      (beliefAtHistory (prependHistory m a₀ y₀ h)) =
    gradForecasterDist hK φ T (T - k + (s : ℕ)) (beliefAtHistory h)
  rw [beliefAtHistory_prependHistory]
  have hidx : T - (k + 1) + (s.succ : ℕ) = T - k + (s : ℕ) := by simp; omega
  have hh_eq : (updateBelief m a₀ y₀, h.2) = h := Prod.ext hh.symm rfl
  rw [hidx, hh_eq]

private lemma lipschitzWith_one_terminal_of_supersolution {K : ℕ}
    {φ : ℝ → E K → ℝ} (hsup : IsSimplePDESupersolution φ) {C : ℝ}
    (hgrowth : HasDerivativeGrowth φ C) (x z : E K) :
    |φ 1 x - φ 1 z| ≤ ‖x - z‖ := by
  have hcont : ContinuousOn (Function.uncurry φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    hgrowth.2.1
  have hlim_x : Tendsto (fun t : ℝ ↦ φ t x) (𝓝[<] 1) (𝓝 (φ 1 x)) := by
    have hc : ContinuousWithinAt (Function.uncurry φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (1, x) :=
      hcont (1, x) ⟨right_mem_Icc.mpr zero_le_one, mem_univ x⟩
    change Tendsto (Function.uncurry φ ∘ fun t : ℝ ↦ (t, x)) (𝓝[<] 1)
      (𝓝 (Function.uncurry φ (1, x)))
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact ⟨⟨ht.1.le, ht.2.le⟩, mem_univ x⟩
  have hlim_z : Tendsto (fun t : ℝ ↦ φ t z) (𝓝[<] 1) (𝓝 (φ 1 z)) := by
    have hc : ContinuousWithinAt (Function.uncurry φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (1, z) :=
      hcont (1, z) ⟨right_mem_Icc.mpr zero_le_one, mem_univ z⟩
    change Tendsto (Function.uncurry φ ∘ fun t : ℝ ↦ (t, z)) (𝓝[<] 1)
      (𝓝 (Function.uncurry φ (1, z)))
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact ⟨⟨ht.1.le, ht.2.le⟩, mem_univ z⟩
  have htend_abs : Tendsto (fun t : ℝ ↦ |φ t x - φ t z|) (𝓝[<] 1) (𝓝 |φ 1 x - φ 1 z|) :=
    (continuous_abs.tendsto _).comp (hlim_x.sub hlim_z)
  refine le_of_tendsto htend_abs
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ ?_)
  have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hdiff : Differentiable ℝ (φ t) :=
    ((hsup.1 t ht_ico).of_le one_le_two).differentiable one_ne_zero
  exact lipschitzWith_one_of_spatialGrad_nonneg_of_shift hdiff (hsup.2.2.2.2.2 t ht_ico)
    (hsup.2.2.2.2.1 t ⟨ht.1.le, ht.2.le⟩) x z

private lemma abs_phi_sub_zero_le_norm {K : ℕ} {φ : ℝ → E K → ℝ}
    (hsup : IsSimplePDESupersolution φ) {C : ℝ} (hgrowth : HasDerivativeGrowth φ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : E K) :
    |φ t x - φ t 0| ≤ ‖x‖ := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simpa using lipschitzWith_one_terminal_of_supersolution hsup hgrowth x 0
  · have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1, ht1⟩
    have hdiff : Differentiable ℝ (φ t) :=
      ((hsup.1 t ht_ico).of_le one_le_two).differentiable one_ne_zero
    simpa using lipschitzWith_one_of_spatialGrad_nonneg_of_shift hdiff (hsup.2.2.2.2.2 t ht_ico)
      (hsup.2.2.2.2.1 t ht) x 0

private lemma integrable_phi_of_norm {K : ℕ} {φ : ℝ → E K → ℝ}
    (hsup : IsSimplePDESupersolution φ) {C : ℝ} (hgrowth : HasDerivativeGrowth φ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖) (m : Meas K)) :
    Integrable (φ t) (m : Meas K) := by
  have hcont : Continuous (φ t) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε, hε, fun {z} hz ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hz
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact (lipschitzWith_one_terminal_of_supersolution hsup hgrowth z x).trans_lt hz
    · have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1, ht1⟩
      have hdiff : Differentiable ℝ (φ t) :=
        ((hsup.1 t ht_ico).of_le one_le_two).differentiable one_ne_zero
      exact (lipschitzWith_one_of_spatialGrad_nonneg_of_shift hdiff (hsup.2.2.2.2.2 t ht_ico)
        (hsup.2.2.2.2.1 t ht) z x).trans_lt hz
  refine ((integrable_const (|φ t 0|)).add hm).mono' hcont.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  have htri : |φ t x| ≤ |φ t x - φ t 0| + |φ t 0| := by
    simpa only [sub_add_cancel] using abs_add_le (φ t x - φ t 0) (φ t 0)
  linarith [abs_phi_sub_zero_le_norm hsup hgrowth ht x]

private lemma integrable_norm_shiftMeasure {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖) (m : Meas K)) (v : E K) :
    Integrable (fun x : E K ↦ ‖x‖) (shiftMeasure m v : Meas K) := by
  rw [toMeasure_shiftMeasure, integrable_map_measure continuous_norm.aestronglyMeasurable
    (continuous_add_const v).measurable.aemeasurable]
  refine ((integrable_const ‖v‖).add hm).mono'
    (continuous_norm.comp (continuous_add_const v)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  change ‖x + v‖ ≤ ‖v‖ + ‖x‖
  rw [add_comm ‖v‖]
  exact norm_add_le x v

private lemma integrable_phi_add_const {K : ℕ} {φ : ℝ → E K → ℝ}
    (hsup : IsSimplePDESupersolution φ) {C : ℝ} (hgrowth : HasDerivativeGrowth φ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖) (m : Meas K)) (v : E K) :
    Integrable (fun x : E K ↦ φ t (x + v)) (m : Meas K) := by
  have hint_sh := integrable_phi_of_norm hsup hgrowth ht (integrable_norm_shiftMeasure hm v)
  rw [toMeasure_shiftMeasure] at hint_sh
  exact (integrable_map_measure hint_sh.aestronglyMeasurable
    (continuous_add_const v).measurable.aemeasurable).mp hint_sh

private lemma integrable_norm_scaleMeasure {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖) (m : Meas K)) (r : ℝ) :
    Integrable (fun x : E K ↦ ‖x‖) (scaleMeasure m r : Meas K) := by
  rw [toMeasure_scaleMeasure, integrable_map_measure continuous_norm.aestronglyMeasurable
    (continuous_const_smul r).measurable.aemeasurable]
  have heq : ((fun x : E K ↦ ‖x‖) ∘ fun x ↦ r • x) = fun x ↦ |r| * ‖x‖ := funext fun x ↦ by
    simp [norm_smul, Real.norm_eq_abs]
  rw [heq]
  exact hm.const_mul |r|

private lemma integrable_norm_updateBelief {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖) (m : Meas K)) (a : AdvDist K) (y : Signal K) :
    Integrable (fun x : E K ↦ ‖x‖) (updateBelief m a y : Meas K) := by
  by_cases h0 : hatAdv a y = 0
  · rw [toMeasure_updateBelief_eq_zero m h0]
    exact integrable_dirac (by simp)
  · rw [toMeasure_updateBelief_of_ne_zero m h0]
    refine integrable_finsetSum_measure.mpr fun j _ ↦ ?_
    exact (integrable_norm_shiftMeasure hm (stepVec y.1 j)).smul_measure ENNReal.ofReal_ne_top

private lemma integrable_maxCoord_of_norm {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖) (m : Meas K)) :
    Integrable (maxCoord (K := K)) (m : Meas K) := by
  refine hm.mono' (continuous_maxCoord K).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hK : 0 < K
  · obtain ⟨i, hi⟩ := exists_eq_maxCoord hK x
    rw [hi, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x i
  · simp [maxCoord_def, hK]

private lemma scaleMeasure_updateBelief_eq_rescaledUpdate {K T : ℕ} (hT : 0 < T)
    (m : Prob K) (a : AdvDist K) (y : Signal K) :
    scaleMeasure (updateBelief m a y) ((Real.sqrt T)⁻¹) =
      rescaledUpdate (scaleMeasure m ((Real.sqrt T)⁻¹)) a y T := by
  have hsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  rw [rescaledUpdate_def, scaleMeasure_mul, mul_inv_cancel₀ hsqrt, scaleMeasure_one]

private lemma exists_abs_deriv_time_le_linear {K : ℕ} {φ : ℝ → E K → ℝ}
    (hsup : IsSimplePDESupersolution φ) {C : ℝ} (hgrowth : HasDerivativeGrowth φ C)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ M ≥ 0, ∀ x : E K, |deriv (fun τ ↦ φ τ x) t| ≤ M * (1 + ‖x‖) := by
  have ⟨_, _, ⟨ε, hε, hC3⟩, hbounds⟩ := hgrowth
  set h : ℝ := (1 - t) / 2
  have hh_pos : 0 < h := div_pos (sub_pos.mpr ht.2) (by norm_num)
  have hth_icc : t + h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by dsimp [h]; linarith [ht.2]⟩
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  let A : ℝ := |φ (t + h) 0| + |φ t 0| + C * h ^ (-(3 : ℝ) / 2) * h ^ 2
  refine ⟨max (2 / h) (A / h), by positivity, fun x ↦ ?_⟩
  let g : ℝ → ℝ := fun τ ↦ φ τ x
  have hg_c3 : ContDiffOn ℝ 3 g (Set.Ioo (-ε) 1) :=
    hC3.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun τ hτ ↦ ⟨hτ, mem_univ x⟩
  have hsub : Set.Icc (0 : ℝ) h ⊆ (fun s ↦ t + s) ⁻¹' Set.Ioo (-ε) 1 := fun s hs ↦
    ⟨by linarith [ht.1, hs.1], by dsimp [h] at hs; linarith [hs.2, ht.2]⟩
  have hf₀ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (fun r ↦ g (t + r)) (deriv g (t + s)) s := by
    intro s hs
    have hd : DifferentiableAt ℝ g (t + s) :=
      ((hg_c3.contDiffAt (isOpen_Ioo.mem_nhds (hsub hs))).of_le (by norm_num)).differentiableAt
        one_ne_zero
    have hcomp := hd.hasDerivAt.comp s ((hasDerivAt_id s).const_add t)
    simpa [Function.comp_def] using hcomp
  have hf₁ : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt (fun r ↦ deriv g (t + r)) (iteratedDeriv 2 g (t + s)) s := by
    intro s hs
    have hd1 : DifferentiableAt ℝ (deriv g) (t + s) := by
      have hc1 : ContDiffOn ℝ 2 (deriv g) (Set.Ioo (-ε) 1) :=
        hg_c3.deriv_of_isOpen isOpen_Ioo (by norm_num)
      exact ((hc1.contDiffAt (isOpen_Ioo.mem_nhds (hsub hs))).of_le one_le_two).differentiableAt
        one_ne_zero
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcomp := hd1.hasDerivAt.comp s ((hasDerivAt_id s).const_add t)
    simpa [Function.comp_def] using hcomp
  have hf₂_cont : ContinuousOn (fun s ↦ iteratedDeriv 2 g (t + s)) (Set.Icc (0 : ℝ) h) := by
    have hc_on : ContinuousOn (iteratedDeriv 2 g) (Set.Ioo (-ε) 1) :=
      (hg_c3.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn).congr
        (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm
    exact hc_on.comp (continuous_const.add continuous_id).continuousOn hsub
  have hint_f₀ : IntervalIntegrable (fun s ↦ deriv g (t + s)) volume 0 h :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hh_pos.le ▸ fun s hs ↦
      (hf₁ s hs).continuousAt.continuousWithinAt)
  have hint_f₁ : IntervalIntegrable (fun s ↦ iteratedDeriv 2 g (t + s)) volume 0 h :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hh_pos.le ▸ hf₂_cont)
  have hftc : ∫ s in (0 : ℝ)..h, deriv g (t + s) = g (t + h) - g t := by
    simpa using integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hf₀ s (uIcc_of_le hh_pos.le ▸ hs)) hint_f₀
  have hibp : ∫ s in (0 : ℝ)..h, deriv g (t + s) * 1 =
      deriv g (t + h) * (h - h) - deriv g (t + 0) * (0 - h) -
        ∫ s in (0 : ℝ)..h, iteratedDeriv 2 g (t + s) * (s - h) :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s hs ↦ hf₁ s (uIcc_of_le hh_pos.le ▸ hs))
      (fun s _ ↦ (hasDerivAt_id s).sub_const h) hint_f₁ intervalIntegrable_const
  have hrem_eq : g (t + h) - g t - h * deriv g t =
      ∫ s in (0 : ℝ)..h, (h - s) * iteratedDeriv 2 g (t + s) := by
    have heq1 : (∫ s in (0 : ℝ)..h, deriv g (t + s) * 1) = ∫ s in (0 : ℝ)..h, deriv g (t + s) := by
      simp
    have heq2 : (∫ s in (0 : ℝ)..h, iteratedDeriv 2 g (t + s) * (s - h)) =
        -∫ s in (0 : ℝ)..h, (h - s) * iteratedDeriv 2 g (t + s) := by
      rw [← intervalIntegral.integral_neg]
      exact integral_congr fun s _ ↦ by ring
    simp only [add_zero] at hibp
    linarith
  have hint_lhs : IntervalIntegrable
      (fun s ↦ (h - s) * iteratedDeriv 2 g (t + s)) volume 0 h :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hh_pos.le ▸
      (continuousOn_const.sub continuousOn_id).mul hf₂_cont)
  have hrem_bd : |g (t + h) - g t - h * deriv g t| ≤ C * h ^ (-(3 : ℝ) / 2) * h ^ 2 := by
    rw [hrem_eq]
    calc |∫ s in (0 : ℝ)..h, (h - s) * iteratedDeriv 2 g (t + s)|
        ≤ ∫ s in (0 : ℝ)..h, |(h - s) * iteratedDeriv 2 g (t + s)| :=
          intervalIntegral.abs_integral_le_integral_abs hh_pos.le
      _ ≤ ∫ _s in (0 : ℝ)..h, C * h ^ (-(3 : ℝ) / 2) * h := by
          refine intervalIntegral.integral_mono_on hh_pos.le hint_lhs.abs intervalIntegrable_const
            fun s hs ↦ ?_
          have hts_ico : t + s ∈ Set.Ico (0 : ℝ) 1 :=
            ⟨by linarith [ht.1, hs.1], by dsimp [h] at hs; linarith [hs.2, ht.2]⟩
          have hb := (hbounds (t + s) hts_ico x).1
          have hden : h ≤ 1 - (t + s) := by dsimp [h] at hs ⊢; linarith [hs.2]
          have hrpow : (1 - (t + s)) ^ (-(3 : ℝ) / 2) ≤ h ^ (-(3 : ℝ) / 2) := by
            rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
              Real.rpow_neg (by linarith [hts_ico.2]), Real.rpow_neg hh_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hh_pos _)
              (Real.rpow_le_rpow hh_pos.le hden (by norm_num))
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          calc (h - s) * |iteratedDeriv 2 g (t + s)|
              ≤ h * (C * h ^ (-(3 : ℝ) / 2)) :=
                mul_le_mul (by linarith [hs.1])
                  (hb.trans (mul_le_mul_of_nonneg_left hrpow hgrowth.1.le))
                  (abs_nonneg _) hh_pos.le
            _ = C * h ^ (-(3 : ℝ) / 2) * h := by ring
      _ = C * h ^ (-(3 : ℝ) / 2) * h ^ 2 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
  have hg_th : |g (t + h)| ≤ |φ (t + h) 0| + ‖x‖ := by
    have htri : |φ (t + h) x| ≤ |φ (t + h) x - φ (t + h) 0| + |φ (t + h) 0| := by
      simpa only [sub_add_cancel] using abs_add_le (φ (t + h) x - φ (t + h) 0) (φ (t + h) 0)
    linarith [abs_phi_sub_zero_le_norm hsup hgrowth hth_icc x]
  have hg_t : |g t| ≤ |φ t 0| + ‖x‖ := by
    have htri : |φ t x| ≤ |φ t x - φ t 0| + |φ t 0| := by
      simpa only [sub_add_cancel] using abs_add_le (φ t x - φ t 0) (φ t 0)
    linarith [abs_phi_sub_zero_le_norm hsup hgrowth ht_icc x]
  have hmul_deriv : h * |deriv g t| ≤ A + 2 * ‖x‖ := by
    have h1 : |h * deriv g t| ≤ |g (t + h) - g t - h * deriv g t| + |g (t + h) - g t| := by
      have heq_hd : h * deriv g t = (g (t + h) - g t) - (g (t + h) - g t - h * deriv g t) := by ring
      calc |h * deriv g t|
          = |(g (t + h) - g t) - (g (t + h) - g t - h * deriv g t)| := by
            conv_lhs => rw [heq_hd]
        _ ≤ |g (t + h) - g t| + |g (t + h) - g t - h * deriv g t| := abs_sub _ _
        _ = |g (t + h) - g t - h * deriv g t| + |g (t + h) - g t| := add_comm _ _
    have h2 : |g (t + h) - g t| ≤ |g (t + h)| + |g t| := abs_sub _ _
    rw [abs_mul, abs_of_pos hh_pos] at h1
    dsimp only [A]
    linarith
  have hdiv_deriv : |deriv g t| ≤ A / h + (2 / h) * ‖x‖ := by
    refine le_of_mul_le_mul_left ?_ hh_pos
    calc h * |deriv g t| ≤ A + 2 * ‖x‖ := hmul_deriv
      _ = h * (A / h + (2 / h) * ‖x‖) := by field_simp [hh_pos.ne']
  have h1 : A / h ≤ max (2 / h) (A / h) := le_max_right _ _
  have h2 : 2 / h ≤ max (2 / h) (A / h) := le_max_left _ _
  calc |deriv (fun τ ↦ φ τ x) t|
      ≤ A / h + (2 / h) * ‖x‖ := hdiv_deriv
    _ ≤ max (2 / h) (A / h) * (1 + ‖x‖) := by nlinarith [norm_nonneg x]

private lemma exists_abs_hessianMatrix_le_linear {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ M ≥ 0, ∀ (x : E K) (p q : Fin K), |hessianMatrix φ t x p q| ≤ M * (1 + ‖x‖) := by
  obtain ⟨hC0, _, ⟨ε, _, hC3⟩, hbounds⟩ := hgrowth
  have hg3 : ContDiff ℝ 3 (φ t) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hC3.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨by linarith [ht.1], ht.2⟩, mem_univ x⟩)).comp x
        (contDiff_const.prodMk contDiff_id).contDiffAt
  have hd2 : Differentiable ℝ (iteratedFDeriv ℝ 2 (φ t)) :=
    hg3.differentiable_iteratedFDeriv (by norm_num)
  have hbound3 : ∀ z : E K, ‖fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z‖ ≤ C * (1 - t)⁻¹ := fun z ↦ by
    rw [norm_fderiv_iteratedFDeriv]
    linarith [(hbounds t ht z).2, norm_nonneg (fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) z) t)]
  have hC_nn : 0 ≤ C * (1 - t)⁻¹ :=
    mul_nonneg hC0.le (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))
  refine ⟨max ‖iteratedFDeriv ℝ 2 (φ t) 0‖ (C * (1 - t)⁻¹),
    le_trans (norm_nonneg _) (le_max_left _ _), fun x p q ↦ ?_⟩
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd2 z)
    (fun z _ ↦ hbound3 z) (mem_univ (0 : E K)) (mem_univ x)
  rw [sub_zero] at hmv
  have hnorm_x : ‖iteratedFDeriv ℝ 2 (φ t) x‖ ≤
      ‖iteratedFDeriv ℝ 2 (φ t) 0‖ + C * (1 - t)⁻¹ * ‖x‖ := by
    have htri : ‖iteratedFDeriv ℝ 2 (φ t) x‖ ≤
        ‖iteratedFDeriv ℝ 2 (φ t) x - iteratedFDeriv ℝ 2 (φ t) 0‖ +
          ‖iteratedFDeriv ℝ 2 (φ t) 0‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (iteratedFDeriv ℝ 2 (φ t) x - iteratedFDeriv ℝ 2 (φ t) 0)
          (iteratedFDeriv ℝ 2 (φ t) 0)
    linarith
  have hep : ‖basisVec K p‖ ≤ 1 := by
    rw [basisVec_def, PiLp.norm_single, norm_one]
  have heq : ‖basisVec K q‖ ≤ 1 := by
    rw [basisVec_def, PiLp.norm_single, norm_one]
  have happ : |hessianMatrix φ t x p q| ≤ ‖iteratedFDeriv ℝ 2 (φ t) x‖ := by
    have happ_eq : hessianMatrix φ t x p q =
        iteratedFDeriv ℝ 2 (φ t) x ![basisVec K p, basisVec K q] := by
      rw [hessianMatrix_apply, iteratedFDeriv_two_apply]
      rfl
    rw [happ_eq, ← Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ 2 (φ t) x ![basisVec K p, basisVec K q]‖
        ≤ ‖iteratedFDeriv ℝ 2 (φ t) x‖ * ∏ i : Fin 2, ‖![basisVec K p, basisVec K q] i‖ :=
          (iteratedFDeriv ℝ 2 (φ t) x).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 (φ t) x‖ * (‖basisVec K p‖ * ‖basisVec K q‖) := by
          simp [Fin.prod_univ_two]
      _ ≤ ‖iteratedFDeriv ℝ 2 (φ t) x‖ * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hep heq (norm_nonneg _) zero_le_one) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 2 (φ t) x‖ := by ring
  have h1 : ‖iteratedFDeriv ℝ 2 (φ t) 0‖ ≤ max ‖iteratedFDeriv ℝ 2 (φ t) 0‖ (C * (1 - t)⁻¹) :=
    le_max_left _ _
  have h2 : C * (1 - t)⁻¹ ≤ max ‖iteratedFDeriv ℝ 2 (φ t) 0‖ (C * (1 - t)⁻¹) :=
    le_max_right _ _
  nlinarith [norm_nonneg x]

private lemma backward_inductive_upperBound {K : ℕ} (hK : 0 < K)
    {φ : ℝ → E K → ℝ} (hsup : IsSimplePDESupersolution φ) {C : ℝ}
    (hgrowth : HasDerivativeGrowth φ C) {T : ℕ} (hT : 0 < T) :
    ∀ (k : ℕ) (hk : k ≤ T) (m : Prob K),
      Integrable (fun x : E K ↦ ‖x‖) (m : Meas K) →
      ∀ α : AdvStrategy K k,
        (Real.sqrt T)⁻¹ *
          regret k m α (offsetSupersolutionStrategy hK φ hsup hT k hk) ≤
        (∫ x, φ (((T - k : ℕ) : ℝ) / (T : ℝ)) x
            ∂(scaleMeasure m ((Real.sqrt T)⁻¹) : Meas K)) +
          ∑ r ∈ Finset.Ico (T - k) T,
            taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T r
  | 0, hk, m, hm, α => by
      have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hT_ne : (T : ℝ) ≠ 0 := hTR.ne'
      have hsub : T - 0 = T := Nat.sub_zero T
      rw [hsub, Finset.Ico_self, Finset.sum_empty, add_zero, div_self hT_ne, regret_zero]
      have hint1 := integrable_phi_of_norm hsup hgrowth
        ⟨zero_le_one, le_rfl⟩ (integrable_norm_scaleMeasure hm ((Real.sqrt T)⁻¹))
      rw [← MeasureTheory.integral_const_mul]
      simp_rw [← maxCoord_smul_nonneg _ (inv_nonneg.mpr (Real.sqrt_nonneg T))]
      rw [← integral_scaleMeasure m ((Real.sqrt T)⁻¹) (continuous_maxCoord K).aestronglyMeasurable]
      exact integral_mono (integrable_maxCoord_of_norm (integrable_norm_scaleMeasure hm _))
        hint1 fun x ↦ hsup.2.2.2.1 x
  | k + 1, hk, m, hm, α => by
      have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hsqT : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hTR
      set n : ℕ := T - (k + 1)
      have hn_lt : n < T := by omega
      have hn1_eq : T - k = n + 1 := by omega
      set tn : ℝ := (n : ℝ) / (T : ℝ)
      set tn1 : ℝ := ((n + 1 : ℕ) : ℝ) / (T : ℝ)
      have htn_ico : tn ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by positivity, (div_lt_one hTR).mpr (by exact_mod_cast hn_lt)⟩
      have htn_icc : tn ∈ Set.Icc (0 : ℝ) 1 := ⟨htn_ico.1, htn_ico.2.le⟩
      have htn1_icc : tn1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hTR).mpr (by exact_mod_cast Nat.succ_le_of_lt hn_lt)⟩
      let β_cur := offsetSupersolutionStrategy hK φ hsup hT (k + 1) hk
      let a₀ : AdvDist K := (α 0).1 (initHistory m)
      let b_n : ForecasterDist K := gradForecasterDist hK φ T n m
      let μtilde : Prob K := scaleMeasure m ((Real.sqrt T)⁻¹)
      have : IsProbabilityMeasure (μtilde : Meas K) := μtilde.prop
      have hμtilde_norm : Integrable (fun x : E K ↦ ‖x‖) (μtilde : Meas K) :=
        integrable_norm_scaleMeasure hm ((Real.sqrt T)⁻¹)
      have hreg := regret_succ m α β_cur
      have hfirst_b : (β_cur 0).1 (initHistory m) = b_n := rfl
      have hterm_le : ∀ y : Signal K,
          (Real.sqrt T)⁻¹ * (b_n.1 y.1 * hatAdv a₀ y *
            regret k (updateBelief m a₀ y) (tailAdv m a₀ y α) (tailForecaster m a₀ y β_cur)) ≤
          b_n.1 y.1 * hatAdv a₀ y *
            ((∫ z, φ tn1 z ∂(rescaledUpdate μtilde a₀ y T : Meas K)) +
              ∑ r ∈ Finset.Ico (n + 1) T,
                taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T r) := by
        intro y
        have htail := regret_tailForecaster_offsetSupersolutionStrategy hK hsup hT hk m a₀ y
          (tailAdv m a₀ y α)
        have ih := backward_inductive_upperBound hK hsup hgrowth hT k (by omega)
          (updateBelief m a₀ y) (integrable_norm_updateBelief hm a₀ y) (tailAdv m a₀ y α)
        rw [← htail, hn1_eq, scaleMeasure_updateBelief_eq_rescaledUpdate hT m a₀ y] at ih
        have hnn : 0 ≤ b_n.1 y.1 * hatAdv a₀ y :=
          mul_nonneg (b_n.2.nonneg y.1) (hatAdv_nonneg a₀ y)
        calc (Real.sqrt T)⁻¹ * (b_n.1 y.1 * hatAdv a₀ y *
                regret k (updateBelief m a₀ y) (tailAdv m a₀ y α) (tailForecaster m a₀ y β_cur))
            = (b_n.1 y.1 * hatAdv a₀ y) *
                ((Real.sqrt T)⁻¹ * regret k (updateBelief m a₀ y) (tailAdv m a₀ y α)
                  (tailForecaster m a₀ y β_cur)) := by ring
          _ ≤ (b_n.1 y.1 * hatAdv a₀ y) *
                ((∫ z, φ tn1 z ∂(rescaledUpdate μtilde a₀ y T : Meas K)) +
                  ∑ r ∈ Finset.Ico (n + 1) T,
                    taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T r) :=
              mul_le_mul_of_nonneg_left ih hnn
      have hsum_ba : ∑ y : Signal K, b_n.1 y.1 * hatAdv a₀ y = 1 := by
        rw [sum_signal]
        simp_rw [← mul_add, hatAdv_true, hatAdv_false,
          Finset.sum_filter_add_sum_filter_not, a₀.2.2, mul_one, b_n.2.2]
      have hsum_y : (∑ y : Signal K, b_n.1 y.1 * hatAdv a₀ y *
          ((∫ z, φ tn1 z ∂(rescaledUpdate μtilde a₀ y T : Meas K)) +
            ∑ r ∈ Finset.Ico (n + 1) T,
              taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T r)) =
          (∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
            ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K)) +
          ∑ r ∈ Finset.Ico (n + 1) T,
            taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T r := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [sum_signal]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only
          rw [mul_assoc, mul_assoc, ← mul_add]
          congr 1
          have hbranch : ∀ b : Bool,
              hatAdv a₀ (i, b) *
                (∫ z, φ tn1 z ∂(rescaledUpdate μtilde a₀ (i, b) T : Meas K)) =
              ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, b)),
                a₀.1 j * ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K) := by
            intro b
            by_cases hy0 : hatAdv a₀ (i, b) = 0
            · rw [hy0, zero_mul]
              symm
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have ha0 : a₀.1 j = 0 := by
                rw [hatAdv_def] at hy0
                exact le_antisymm ((Finset.single_le_sum (fun j' _ ↦ a₀.2.nonneg j')
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).trans_eq hy0) (a₀.2.nonneg j)
              simp [ha0]
            · rw [toMeasure_rescaledUpdate_of_ne_zero hT μtilde a₀ hy0, integral_finsetSum_measure,
                Finset.mul_sum]
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [MeasureTheory.integral_smul_measure, smul_eq_mul,
                  ENNReal.toReal_ofReal (div_nonneg (a₀.2.nonneg j) (hatAdv_nonneg a₀ (i, b))),
                  ← mul_assoc, mul_div_cancel₀ _ hy0]
                congr 1
                have hφ_int := integrable_phi_of_norm hsup hgrowth htn1_icc
                  (integrable_norm_shiftMeasure hμtilde_norm ((Real.sqrt T)⁻¹ • stepVec i j))
                exact integral_shiftMeasure μtilde ((Real.sqrt T)⁻¹ • stepVec i j)
                  hφ_int.aestronglyMeasurable
              · intro j _
                exact (integrable_phi_of_norm hsup hgrowth htn1_icc
                  (integrable_norm_shiftMeasure hμtilde_norm _)).smul_measure ENNReal.ofReal_ne_top
          rw [hbranch true, hbranch false]
          have hfilt : Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)) =
              Finset.univ.filter (fun j : Finset (Fin K) ↦ ¬ signalOf i j = (i, true)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, signalOf_def, Prod.mk.injEq]
            by_cases h : i ∈ j <;> simp [h]
          rw [hfilt]
          exact Finset.sum_filter_add_sum_filter_not Finset.univ _ _
        · rw [← Finset.sum_mul, hsum_ba, one_mul]
      set C' : ℝ := (1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C
      have hcd2 : ContDiff ℝ 2 (φ tn) := hsup.1 tn htn_ico
      have h1_tn : Differentiable ℝ (φ tn) := (hcd2.of_le one_le_two).differentiable one_ne_zero
      have hgrad_cont : Continuous (spatialGrad φ tn) := by
        have hcoord : Continuous (fun x : E K ↦ (spatialGrad φ tn x).ofLp) :=
          continuous_pi fun p ↦ by
            simp_rw [spatialGrad_apply]
            exact (ContinuousLinearMap.apply ℝ ℝ (basisVec K p)).continuous.comp
              (hcd2.continuous_fderiv (by norm_num))
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).symm.continuous.comp hcoord
      have hhess_cont : Continuous (hessianMatrix φ tn) :=
        continuous_matrix fun p q ↦ by
          simp only [hessianMatrix_apply]
          exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec K q)).comp
            (ContinuousLinearMap.apply ℝ (E K →L[ℝ] ℝ) (basisVec K p))).continuous.comp
            ((hcd2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
      have hdt_cont : Continuous (fun x : E K ↦ deriv (fun τ ↦ φ τ x) tn) := by
        obtain ⟨ε, hε, hC3⟩ := hgrowth.2.2.1
        have hopen : IsOpen (Set.Ioo (-ε) 1 ×ˢ (Set.univ : Set (E K))) :=
          isOpen_Ioo.prod isOpen_univ
        have hcont_f : ContinuousOn (fderiv ℝ (Function.uncurry φ))
            (Set.Ioo (-ε) 1 ×ˢ (Set.univ : Set (E K))) :=
          hC3.continuousOn_fderiv_of_isOpen hopen (by norm_num)
        have heq_dt : (fun x : E K ↦ deriv (fun τ ↦ φ τ x) tn) =
            fun x ↦ fderiv ℝ (Function.uncurry φ) (tn, x) (1, 0) := funext fun x ↦ by
          have hd : DifferentiableAt ℝ (Function.uncurry φ) (tn, x) :=
            ((hC3.contDiffAt (hopen.mem_nhds
              ⟨⟨by linarith [htn_ico.1], htn_ico.2⟩, mem_univ x⟩)).of_le
              (by norm_num)).differentiableAt one_ne_zero
          have hp : HasDerivAt (fun u : ℝ ↦ (u, x)) ((1 : ℝ), (0 : E K)) tn :=
            (hasDerivAt_id tn).prodMk (hasDerivAt_const tn x)
          exact (hd.hasFDerivAt.comp_hasDerivAt tn hp).deriv
        rw [heq_dt]
        exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E K))).continuous.comp
          (hcont_f.comp_continuous (continuous_const.prodMk continuous_id)
            fun x ↦ ⟨⟨by linarith [htn_ico.1], htn_ico.2⟩, mem_univ x⟩)
      have hφ_tn_int : Integrable (φ tn) (μtilde : Meas K) :=
        integrable_phi_of_norm hsup hgrowth htn_icc hμtilde_norm
      have hgrad_int : ∀ p : Fin K, Integrable (fun x : E K ↦ spatialGrad φ tn x p)
          (μtilde : Meas K) := fun p ↦ by
        refine Integrable.of_bound
          ((EuclideanSpace.proj p).continuous.comp hgrad_cont).aestronglyMeasurable 1
          (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hsup.2.2.2.2.2 tn htn_ico x p)]
        have hsum1 := sum_spatialGrad_eq_one_of_shift (h1_tn x)
          (hsup.2.2.2.2.1 tn htn_icc x)
        rw [← hsum1]
        exact Finset.single_le_sum (fun q _ ↦ hsup.2.2.2.2.2 tn htn_ico x q) (Finset.mem_univ p)
      obtain ⟨M_dt, hM_dt, hdt_lin⟩ := exists_abs_deriv_time_le_linear hsup hgrowth htn_ico
      obtain ⟨M_H, hM_H, hH_lin⟩ := exists_abs_hessianMatrix_le_linear hgrowth htn_ico
      have hdt_int : Integrable (fun x : E K ↦ deriv (fun τ ↦ φ τ x) tn) (μtilde : Meas K) := by
        refine (((integrable_const (1 : ℝ)).add hμtilde_norm).const_mul M_dt).mono'
          hdt_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        simpa [Real.norm_eq_abs] using hdt_lin x
      have hH_int : ∀ p q : Fin K, Integrable (fun x : E K ↦ hessianMatrix φ tn x p q)
          (μtilde : Meas K) := fun p q ↦ by
        refine (((integrable_const (1 : ℝ)).add hμtilde_norm).const_mul M_H).mono'
          ((continuous_apply_apply p q).comp hhess_cont).aestronglyMeasurable
          (.of_forall fun x ↦ ?_)
        simpa [Real.norm_eq_abs] using hH_lin x p q
      have hstep_ij : ∀ (i : Fin K) (j : Finset (Fin K)),
          ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K) ≤
            (∫ x, φ tn x ∂(μtilde : Meas K)) +
            (Real.sqrt T)⁻¹ * ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ +
            (T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
              (1 / 2 : ℝ) * dotProduct (stepVec i j).ofLp
                ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec (stepVec i j).ofLp)) +
            taylorErrorTerm C' T n := by
        intro i j
        set v : E K := stepVec i j
        have hv : ‖v‖ ≤ Real.sqrt K := norm_stepVec_le i j
        have hpt : ∀ x : E K,
            φ tn1 (x + (Real.sqrt T)⁻¹ • v) ≤
              φ tn x + (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ +
              (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) tn +
                (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) +
              taylorErrorTerm C' T n := fun x ↦ by
          have hb := (abs_le.mp (abs_phi_step_taylor_sub_le hgrowth hT hn_lt x v hv)).2
          linarith
        have hlin1 : Integrable (fun x : E K ↦ ⟪spatialGrad φ tn x, v⟫_ℝ) (μtilde : Meas K) := by
          simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          exact integrable_finsetSum Finset.univ fun p _ ↦ (hgrad_int p).const_mul _
        have hquad_v : ∀ x : E K, ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ =
            ∑ p : Fin K, ∑ q : Fin K, v p * (hessianMatrix φ tn x p q * v q) := fun x ↦ by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
        have hquad_int : Integrable (fun x : E K ↦
            ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) (μtilde : Meas K) := by
          simp_rw [hquad_v]
          exact integrable_finsetSum Finset.univ fun p _ ↦
            integrable_finsetSum Finset.univ fun q _ ↦
              ((hH_int p q).mul_const _).const_mul _
        have hint_rhs : Integrable (fun x : E K ↦
            φ tn x + (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ +
              (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) tn +
                (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) +
              taylorErrorTerm C' T n) (μtilde : Meas K) :=
          ((hφ_tn_int.add (hlin1.const_mul _)).add
            ((hdt_int.add (hquad_int.const_mul _)).const_mul _)).add (integrable_const _)
        have hmono := MeasureTheory.integral_mono
          (integrable_phi_add_const hsup hgrowth htn1_icc hμtilde_norm ((Real.sqrt T)⁻¹ • v))
          hint_rhs hpt
        have heval_rhs : (∫ x, (φ tn x + (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ +
              (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) tn +
                (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) +
              taylorErrorTerm C' T n) ∂(μtilde : Meas K)) =
            (∫ x, φ tn x ∂(μtilde : Meas K)) +
            (Real.sqrt T)⁻¹ * ⟪expectVec (spatialGrad φ tn) μtilde, v⟫_ℝ +
            (T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
              (1 / 2 : ℝ) * dotProduct v.ofLp
                ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec v.ofLp)) +
            taylorErrorTerm C' T n := by
          have h1 : Integrable (fun x : E K ↦ (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ)
              (μtilde : Meas K) := hlin1.const_mul _
          have h2a : Integrable (fun x : E K ↦
              (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ)
              (μtilde : Meas K) := hquad_int.const_mul _
          have h2b : Integrable (fun x : E K ↦ deriv (fun τ ↦ φ τ x) tn +
              (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ)
              (μtilde : Meas K) := hdt_int.add h2a
          have h2 : Integrable (fun x : E K ↦ (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) tn +
              (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ))
              (μtilde : Meas K) := h2b.const_mul _
          have h01 : Integrable (fun x : E K ↦
              φ tn x + (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ) (μtilde : Meas K) :=
            hφ_tn_int.add h1
          have h012 : Integrable (fun x : E K ↦
              φ tn x + (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ +
                (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) tn +
                  (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ))
              (μtilde : Meas K) := h01.add h2
          rw [integral_add h012 (integrable_const _),
              integral_add h01 h2,
              integral_add hφ_tn_int h1,
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
              integral_add hdt_int h2a, MeasureTheory.integral_const_mul,
              MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul]
          congr 1
          congr 1
          · congr 2
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, expectVec_apply]
            rw [integral_finsetSum_eq_ub Finset.univ (fun p x ↦ v p * spatialGrad φ tn x p)
              fun p _ ↦ (hgrad_int p).const_mul _]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [MeasureTheory.integral_const_mul]
          · congr 3
            simp_rw [hquad_v]
            rw [integral_finsetSum_eq_ub Finset.univ
              (fun p x ↦ ∑ q : Fin K, v p * (hessianMatrix φ tn x p q * v q))
              fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦
                ((hH_int p q).mul_const _).const_mul _]
            simp only [dotProduct, Matrix.mulVec, expectMatrix_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [integral_finsetSum_eq_ub Finset.univ
              (fun q x ↦ v p * (hessianMatrix φ tn x p q * v q))
              fun q _ ↦ ((hH_int p q).mul_const _).const_mul _]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
        linarith
      have hfirst_vanish : ∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
          ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ = 0 := by
        have hb_eq : expectVec (spatialGrad φ tn) μtilde = WithLp.toLp 2 b_n.1 := by
          ext i
          exact (gradForecasterDist_apply_of_supersolution hK hsup hT hn_lt m i).symm
        rw [hb_eq]
        have heq_fof : (∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
            ⟪WithLp.toLp 2 b_n.1, stepVec i j⟫_ℝ) =
            firstOrderForm (WithLp.toLp 2 b_n.1) a₀ b_n := by
          rw [firstOrderForm_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hsmul_pos : hatAdv a₀ (i, true) • advMeanShiftPos a₀ i =
              ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
                a₀.1 j • subsetVec K jᶜ := by
            by_cases h0 : hatAdv a₀ (i, true) = 0
            · rw [h0, zero_smul]; symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
              rw [hatAdv_true] at h0
              have ha0 := le_antisymm ((Finset.single_le_sum (fun j' _ ↦ a₀.2.nonneg j')
                hj).trans_eq h0) (a₀.2.nonneg j)
              simp [ha0]
            · exact hatAdv_smul_advMeanShiftPos a₀ i
                (lt_of_le_of_ne (hatAdv_nonneg a₀ (i, true)) (Ne.symm h0))
          have hsmul_neg : hatAdv a₀ (i, false) • advMeanShiftNeg a₀ i =
              ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
                a₀.1 j • subsetVec K j := by
            by_cases h0 : hatAdv a₀ (i, false) = 0
            · rw [h0, zero_smul]; symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
              rw [hatAdv_false] at h0
              have ha0 := le_antisymm ((Finset.single_le_sum (fun j' _ ↦ a₀.2.nonneg j')
                hj).trans_eq h0) (a₀.2.nonneg j)
              simp [ha0]
            · exact hatAdv_smul_advMeanShiftNeg a₀ i
                (lt_of_le_of_ne (hatAdv_nonneg a₀ (i, false)) (Ne.symm h0))
          rw [← real_inner_smul_left, ← real_inner_smul_left,
            hsmul_neg, hsmul_pos, sum_inner, sum_inner]
          simp_rw [real_inner_smul_left]
          have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun j : Finset (Fin K) ↦ i ∈ j)
            (f := fun j ↦ a₀.1 j * ⟪WithLp.toLp 2 b_n.1, stepVec i j⟫_ℝ)).symm
          rw [hsplit]
          have hpos_j : (∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
              a₀.1 j * ⟪WithLp.toLp 2 b_n.1, stepVec i j⟫_ℝ) =
              -(∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
                a₀.1 j * ⟪subsetVec K jᶜ, WithLp.toLp 2 b_n.1⟫_ℝ) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [stepVec_of_mem hj, inner_neg_right, real_inner_comm]
            ring
          have hneg_j : (∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
              a₀.1 j * ⟪WithLp.toLp 2 b_n.1, stepVec i j⟫_ℝ) =
              ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
                a₀.1 j * ⟪subsetVec K j, WithLp.toLp 2 b_n.1⟫_ℝ := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [stepVec_of_not_mem hj, real_inner_comm]
          rw [hpos_j, hneg_j]; ring
        rw [heq_fof]
        exact firstOrderForm_self_eq_zero a₀ b_n
      have hsecond_nonpos : ∑ i : Fin K, b_n.1 i *
          ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
            (1 / 2 : ℝ) * Matrix.trace
              (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀)) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ ?_
        refine mul_nonpos_of_nonneg_of_nonpos (b_n.2.nonneg i) ?_
        rw [trace_expectMatrix_mul_stepSecondMoment hH_int i a₀, ← MeasureTheory.integral_const_mul,
          ← integral_add hdt_int]
        · calc ∫ x, (deriv (fun τ ↦ φ τ x) tn +
                (1 / 2 : ℝ) * Matrix.trace (hessianMatrix φ tn x * stepSecondMoment i a₀))
                ∂(μtilde : Meas K)
              ≤ ∫ _x : E K, (0 : ℝ) ∂(μtilde : Meas K) := by
                refine integral_mono (hdt_int.add ?_) (integrable_const 0) fun x ↦ ?_
                · refine Integrable.const_mul ?_ _
                  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
                  exact integrable_finsetSum Finset.univ fun p _ ↦
                    integrable_finsetSum Finset.univ fun q _ ↦ (hH_int p q).mul_const _
                · have hle_sup : Matrix.trace (hessianMatrix φ tn x * stepSecondMoment i a₀) ≤
                      ⨆ p : Fin K × AdvDist K,
                        Matrix.trace (hessianMatrix φ tn x * stepSecondMoment p.1 p.2) :=
                    le_ciSup (bddAbove_trace_stepSecondMoment (hessianMatrix φ tn x)) (i, a₀)
                  linarith [hsup.2.2.1 tn htn_ico x]
            _ = 0 := by simp
        · refine Integrable.const_mul ?_ _
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          exact integrable_finsetSum Finset.univ fun p _ ↦
            integrable_finsetSum Finset.univ fun q _ ↦ (hH_int p q).mul_const _
      have htr_stepVec : ∀ i : Fin K,
          ∑ j : Finset (Fin K), a₀.1 j * dotProduct (stepVec i j).ofLp
            ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec (stepVec i j).ofLp) =
          Matrix.trace (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀) := by
        intro i
        rw [trace_mul_stepSecondMoment]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        split_ifs with hi
        · rw [stepVec_of_mem hi, ← Finset.compl_eq_univ_sdiff, WithLp.ofLp_neg, Matrix.mulVec_neg,
            dotProduct_neg, neg_dotProduct, neg_neg]
        · rw [stepVec_of_not_mem hi]
      have hmain_step : (∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
          ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K)) ≤
          (∫ x, φ tn x ∂(μtilde : Meas K)) + taylorErrorTerm C' T n := by
        have hexpand : (∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
            ((∫ x, φ tn x ∂(μtilde : Meas K)) +
              (Real.sqrt T)⁻¹ * ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ +
              (T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                (1 / 2 : ℝ) * dotProduct (stepVec i j).ofLp
                  ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec (stepVec i j).ofLp)) +
              taylorErrorTerm C' T n)) =
            (∫ x, φ tn x ∂(μtilde : Meas K)) +
            (Real.sqrt T)⁻¹ * (∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
              ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ) +
            (T : ℝ)⁻¹ * (∑ i : Fin K, b_n.1 i *
              ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                (1 / 2 : ℝ) * Matrix.trace
                  (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀))) +
            taylorErrorTerm C' T n := by
          have hinner : ∀ i : Fin K,
              (∑ j : Finset (Fin K), a₀.1 j *
                ((∫ x, φ tn x ∂(μtilde : Meas K)) +
                  (Real.sqrt T)⁻¹ * ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ +
                  (T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                    (1 / 2 : ℝ) * dotProduct (stepVec i j).ofLp
                      ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec (stepVec i j).ofLp)) +
                  taylorErrorTerm C' T n)) =
              (∫ x, φ tn x ∂(μtilde : Meas K)) +
              (Real.sqrt T)⁻¹ * (∑ j : Finset (Fin K), a₀.1 j *
                ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ) +
              (T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                (1 / 2 : ℝ) * Matrix.trace
                  (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀)) +
              taylorErrorTerm C' T n := fun i ↦ by
            have hsplit_j : ∀ j : Finset (Fin K), a₀.1 j *
                ((∫ x, φ tn x ∂(μtilde : Meas K)) +
                  (Real.sqrt T)⁻¹ * ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ +
                  (T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                    (1 / 2 : ℝ) * dotProduct (stepVec i j).ofLp
                      ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec (stepVec i j).ofLp)) +
                  taylorErrorTerm C' T n) =
                ((a₀.1 j * ∫ x, φ tn x ∂(μtilde : Meas K)) +
                  a₀.1 j * ((Real.sqrt T)⁻¹ *
                    ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ)) +
                (a₀.1 j * ((T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                    (1 / 2 : ℝ) * dotProduct (stepVec i j).ofLp
                      ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec (stepVec i j).ofLp))) +
                  a₀.1 j * taylorErrorTerm C' T n) := fun j ↦ by ring
            have hA : (∑ j : Finset (Fin K), a₀.1 j * ∫ x, φ tn x ∂(μtilde : Meas K)) =
                ∫ x, φ tn x ∂(μtilde : Meas K) := by
              rw [← Finset.sum_mul, a₀.2.2, one_mul]
            have hE : (∑ j : Finset (Fin K), a₀.1 j * taylorErrorTerm C' T n) =
                taylorErrorTerm C' T n := by
              rw [← Finset.sum_mul, a₀.2.2, one_mul]
            have hB : (∑ j : Finset (Fin K), a₀.1 j *
                ((Real.sqrt T)⁻¹ * ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ)) =
                (Real.sqrt T)⁻¹ * ∑ j : Finset (Fin K), a₀.1 j *
                  ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            have hC : (∑ j : Finset (Fin K), a₀.1 j * ((T : ℝ)⁻¹ *
                ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                  (1 / 2 : ℝ) * dotProduct (stepVec i j).ofLp
                    ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec (stepVec i j).ofLp)))) =
                (T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                  (1 / 2 : ℝ) * Matrix.trace
                    (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀)) := by
              have h1 : (∑ j : Finset (Fin K), a₀.1 j * ((T : ℝ)⁻¹ *
                  ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                    (1 / 2 : ℝ) * dotProduct (stepVec i j).ofLp
                      ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec (stepVec i j).ofLp)))) =
                  (T : ℝ)⁻¹ * ∑ j : Finset (Fin K),
                    (a₀.1 j * (∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                      (1 / 2 : ℝ) * (a₀.1 j * dotProduct (stepVec i j).ofLp
                        ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec
                          (stepVec i j).ofLp))) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
              rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, a₀.2.2, one_mul,
                ← Finset.mul_sum, htr_stepVec i]
            rw [Finset.sum_congr rfl fun j _ ↦ hsplit_j j, Finset.sum_add_distrib,
              Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB, hC, hE, ← add_assoc]
          have hsplit_i : ∀ i : Fin K, b_n.1 i *
              ((∫ x, φ tn x ∂(μtilde : Meas K)) +
                (Real.sqrt T)⁻¹ * ∑ j : Finset (Fin K), a₀.1 j *
                  ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ +
                (T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                  (1 / 2 : ℝ) * Matrix.trace
                    (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀)) +
                taylorErrorTerm C' T n) =
              ((b_n.1 i * ∫ x, φ tn x ∂(μtilde : Meas K)) +
                b_n.1 i * ((Real.sqrt T)⁻¹ * ∑ j : Finset (Fin K), a₀.1 j *
                  ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ)) +
              (b_n.1 i * ((T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                  (1 / 2 : ℝ) * Matrix.trace
                    (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀))) +
                b_n.1 i * taylorErrorTerm C' T n) := fun i ↦ by ring
          have hA : (∑ i : Fin K, b_n.1 i * ∫ x, φ tn x ∂(μtilde : Meas K)) =
              ∫ x, φ tn x ∂(μtilde : Meas K) := by
            rw [← Finset.sum_mul, b_n.2.2, one_mul]
          have hE : (∑ i : Fin K, b_n.1 i * taylorErrorTerm C' T n) = taylorErrorTerm C' T n := by
            rw [← Finset.sum_mul, b_n.2.2, one_mul]
          have hB : (∑ i : Fin K, b_n.1 i * ((Real.sqrt T)⁻¹ * ∑ j : Finset (Fin K), a₀.1 j *
              ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ)) =
              (Real.sqrt T)⁻¹ * ∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
                ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hC : (∑ i : Fin K, b_n.1 i * ((T : ℝ)⁻¹ *
              ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                (1 / 2 : ℝ) * Matrix.trace
                  (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀)))) =
              (T : ℝ)⁻¹ * ∑ i : Fin K, b_n.1 i *
                ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                  (1 / 2 : ℝ) * Matrix.trace
                    (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [Finset.sum_congr rfl fun i _ ↦ by rw [hinner i, hsplit_i i],
            Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            hA, hB, hC, hE, ← add_assoc]
        calc (∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
              ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K))
            ≤ ∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
                ((∫ x, φ tn x ∂(μtilde : Meas K)) +
                  (Real.sqrt T)⁻¹ * ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ +
                  (T : ℝ)⁻¹ * ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                    (1 / 2 : ℝ) * dotProduct (stepVec i j).ofLp
                      ((expectMatrix (hessianMatrix φ tn) μtilde).mulVec (stepVec i j).ofLp)) +
                  taylorErrorTerm C' T n) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hstep_ij i j) (a₀.2.1 j)) (b_n.2.nonneg i)
          _ = (∫ x, φ tn x ∂(μtilde : Meas K)) +
              (Real.sqrt T)⁻¹ * (∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
                ⟪expectVec (spatialGrad φ tn) μtilde, stepVec i j⟫_ℝ) +
              (T : ℝ)⁻¹ * (∑ i : Fin K, b_n.1 i *
                ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                  (1 / 2 : ℝ) * Matrix.trace
                    (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀))) +
              taylorErrorTerm C' T n := hexpand
          _ ≤ (∫ x, φ tn x ∂(μtilde : Meas K)) + taylorErrorTerm C' T n := by
              rw [hfirst_vanish, mul_zero, add_zero]
              have h2_le : (T : ℝ)⁻¹ * (∑ i : Fin K, b_n.1 i *
                  ((∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)) +
                    (1 / 2 : ℝ) * Matrix.trace
                      (expectMatrix (hessianMatrix φ tn) μtilde * stepSecondMoment i a₀))) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hTR.le) hsecond_nonpos
              linarith
      have hico_split :
          taylorErrorTerm C' T n + ∑ r ∈ Finset.Ico (n + 1) T, taylorErrorTerm C' T r =
          ∑ r ∈ Finset.Ico n T, taylorErrorTerm C' T r := by
        rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ n) (Nat.succ_le_of_lt hn_lt),
          Nat.Ico_succ_singleton, Finset.sum_singleton]
      calc (Real.sqrt T)⁻¹ *
            regret (k + 1) m α (offsetSupersolutionStrategy hK φ hsup hT (k + 1) hk)
          = ∑ y : Signal K, (Real.sqrt T)⁻¹ * (b_n.1 y.1 * hatAdv a₀ y *
              regret k (updateBelief m a₀ y) (tailAdv m a₀ y α) (tailForecaster m a₀ y β_cur)) := by
            rw [hreg, hfirst_b, Finset.mul_sum]
        _ ≤ ∑ y : Signal K, b_n.1 y.1 * hatAdv a₀ y *
              ((∫ z, φ tn1 z ∂(rescaledUpdate μtilde a₀ y T : Meas K)) +
                ∑ r ∈ Finset.Ico (n + 1) T, taylorErrorTerm C' T r) :=
            Finset.sum_le_sum fun y _ ↦ hterm_le y
        _ = (∑ i : Fin K, b_n.1 i * ∑ j : Finset (Fin K), a₀.1 j *
              ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K)) +
            ∑ r ∈ Finset.Ico (n + 1) T, taylorErrorTerm C' T r := hsum_y
        _ ≤ (∫ x, φ tn x ∂(μtilde : Meas K)) +
            ∑ r ∈ Finset.Ico n T, taylorErrorTerm C' T r := by
            linarith [hmain_step, hico_split]

/-- Non-asymptotic per-adversary regret upper bound for the feedback forecaster strategy
$\beta^*$ (`\label{eq:forecasterstrategy}`, Proposition 4.1 `\label{prop:upperbound}`): for every
adversary strategy $\alpha \in \mathcal{A}$,
$T^{-1/2} \gamma_T(0, m_0, \alpha, \beta^*) \le \int \phi(0, x)\,d\widetilde{m}_0(x) +
\sum_{n=0}^{T-1} O(T, n)$. -/
theorem supersolutionStrategy_regret_le {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} (hsup : IsSimplePDESupersolution φ) {C : ℝ}
    (hgrowth : HasDerivativeGrowth φ C) {T : ℕ} (hT : 0 < T)
    {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K))))
    (α : AdvStrategy K T) :
    (Real.sqrt T)⁻¹ * regret T m₀ α (supersolutionStrategy hK φ hsup hT) ≤
      (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
        Measure (EuclideanSpace ℝ (Fin K)))) +
        ∑ n ∈ Finset.range T,
          taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T n := by
  have hβ_eq : offsetSupersolutionStrategy hK φ hsup hT T le_rfl =
      supersolutionStrategy hK φ hsup hT := by
    ext s h i
    simp [offsetSupersolutionStrategy, supersolutionStrategy]
  have hind := backward_inductive_upperBound hK hsup hgrowth hT T le_rfl m₀ hm₀ α
  rwa [hβ_eq, Nat.sub_self, Nat.cast_zero, zero_div, ← Finset.range_eq_Ico] at hind

/-- Non-asymptotic worst-case regret upper bound for the feedback forecaster strategy $\beta^*$
(`BEZ_verification_sep1.tex` L654–715, Proposition 4.1 `\label{prop:upperbound}`):
$T^{-1/2} \sup_\alpha \gamma_T(0, m_0, \alpha, \beta^*) \le \int \phi(0, x)\,d\widetilde{m}_0(x)
+ \sum_{n=0}^{T-1} O(T, n)$. -/
theorem supersolutionStrategy_sup_regret_le {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} (hsup : IsSimplePDESupersolution φ) {C : ℝ}
    (hgrowth : HasDerivativeGrowth φ C) {T : ℕ} (hT : 0 < T)
    {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K)))) :
    (Real.sqrt T)⁻¹ *
        sSup (Set.range fun α : AdvStrategy K T ↦
          regret T m₀ α (supersolutionStrategy hK φ hsup hT)) ≤
      (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
        Measure (EuclideanSpace ℝ (Fin K)))) +
        ∑ n ∈ Finset.range T,
          taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T n := by
  have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  rw [inv_mul_le_iff₀ hsq_pos]
  refine csSup_le ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracAdv ∅, measurable_const⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, rfl⟩
  exact (inv_mul_le_iff₀ hsq_pos).mp
    (supersolutionStrategy_regret_le hK hsup hgrowth hT hm₀ α)

/-- Proposition 4.1: asymptotic regret upper bound directly for the
feedback forecaster strategy $\beta^*$,
$\limsup_{T \to \infty} (T^{-1/2} \sup_\alpha \mathbb{E}^{\beta^*, \alpha}[f([m_T])] -
\int \phi(0, x)\,d\widetilde{m}_0(x)) \le 0$. -/
theorem tendsto_supersolutionStrategy_upperBound {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} (hsup : IsSimplePDESupersolution φ) {C : ℝ}
    (hgrowth : HasDerivativeGrowth φ C)
    {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K)))) :
    ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      ∃ hT : 0 < T,
        (Real.sqrt T)⁻¹ *
            sSup (Set.range fun α : AdvStrategy K T ↦
              regret T m₀ α (supersolutionStrategy hK φ hsup hT)) ≤
          (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
            Measure (EuclideanSpace ℝ (Fin K)))) + ε := by
  intro ε hε
  set C' : ℝ := (1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C
  have hev_err := (tendsto_order.mp (tendsto_sum_taylorErrorTerm_zero C')).2 ε hε
  filter_upwards [eventually_gt_atTop 0, hev_err] with T hT herr
  exact ⟨hT, by linarith [supersolutionStrategy_sup_regret_le hK hsup hgrowth hT hm₀]⟩

/-- Non-asymptotic minimax value upper bound corollary (Proposition 4.1):
for any smooth supersolution $\phi$ satisfying `\label{eq:simplepde}` and
`\label{eq:upperderivative}`,
$T^{-1/2} v_T(m_0) \le \int \phi(0, x)\,d\widetilde{m}_0(x) + \sum_{n=0}^{T-1} O(T, n)$. -/
theorem upperBound_of_simpleSupersolution {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} (hsup : IsSimplePDESupersolution φ) {C : ℝ}
    (hgrowth : HasDerivativeGrowth φ C) {T : ℕ} (hT : 0 < T)
    {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K)))) :
    (Real.sqrt T)⁻¹ * valueFun T m₀ ≤
      (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
        Measure (EuclideanSpace ℝ (Fin K)))) +
        ∑ n ∈ Finset.range T,
          taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T n := by
  have hsqT : 0 ≤ (Real.sqrt T)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg T)
  have hval_le : valueFun T m₀ ≤
      sSup (Set.range fun α : AdvStrategy K T ↦
        regret T m₀ α (supersolutionStrategy hK φ hsup hT)) :=
    csInf_le (bddBelow_sup_regret T m₀) ⟨supersolutionStrategy hK φ hsup hT, rfl⟩
  exact (mul_le_mul_of_nonneg_left hval_le hsqT).trans
    (supersolutionStrategy_sup_regret_le hK hsup hgrowth hT hm₀)

/-- Proposition 4.1: asymptotic minimax value upper bound corollary
$\limsup_{T \to \infty} (T^{-1/2} v_T(m_0) - \int \phi(0, x)\,d\widetilde{m}_0(x)) \le 0$. -/
theorem tendsto_upperBound_of_simpleSupersolution {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} (hsup : IsSimplePDESupersolution φ) {C : ℝ}
    (hgrowth : HasDerivativeGrowth φ C)
    {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K)))) :
    ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      (Real.sqrt T)⁻¹ * valueFun T m₀ ≤
        (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
          Measure (EuclideanSpace ℝ (Fin K)))) + ε := by
  intro ε hε
  filter_upwards [tendsto_supersolutionStrategy_upperBound hK hsup hgrowth hm₀ ε hε] with T hT
  obtain ⟨hT0, hsup_le⟩ := hT
  have hval_le : valueFun T m₀ ≤
      sSup (Set.range fun α : AdvStrategy K T ↦
        regret T m₀ α (supersolutionStrategy hK φ hsup hT0)) :=
    csInf_le (bddBelow_sup_regret T m₀) ⟨supersolutionStrategy hK φ hsup hT0, rfl⟩
  exact (mul_le_mul_of_nonneg_left hval_le (inv_nonneg.mpr (Real.sqrt_nonneg T))).trans hsup_le

end SupersolutionUpperBound

end Papers.arxiv_2209_01256
