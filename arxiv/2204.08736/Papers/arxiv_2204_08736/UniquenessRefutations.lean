module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, Aleksei Volkov, "Planning
   problem for continuous-time finite state mean field game with compact action space",
   arXiv:2204.08736v1, https://arxiv.org/abs/2204.08736v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08736.EquivalenceAndRegret

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Section 7 Counterexamples: Refutation of Uniqueness and Equality Claims Under `(U3)(i)`

This module constructs a 2-state, unit-horizon (`T = 1`), compact-action (`U = [0, 1]`)
mean field game planning problem satisfying every standing hypothesis `(C1)–(C4)` and Section 7
assumption `(U1)`, `(U2)`, `(U3)(i)`, continuous `g⁰, g¹`, `IsStrictlyPositive μ₀`, and
nonempty `classicalSolutionSet` from `PPMarkovMFG_a_arxiv.tex`
(`arXiv:2204.08736v1`), and uses it to refute claims of Section 7
(`PPMarkovMFG_a_arxiv.tex:662-723`):

1. `not_prop_uniqueness_phi_under_U3i` & `not_prop_uniqueness_phi_upToConst_under_U3i`:
   Proposition 7.1 (`φ¹ = φ²` under `(U3)(i)`) fails both because value
   functions are only determined up to constants and because distinct classical solutions
   `uniqExEta 0 ≠ uniqExEta 1` have value functions that do not even differ by a constant.
2. `not_corollary_unique_pair_under_U3i`: The Section 7 Corollary 7.2 part claiming a unique pair
   `(m, φ)` per `ν ∈ 𝐂` fails even for a single strategy `ν ∈ 𝐂`.
3. `not_corollary_MR_eq_C_under_U3i`: The Section 7 Corollary 7.2 part claiming `μ₀-𝐌𝐑 = 𝐂` under
   `(U3)(i)` fails: a sequence of classical solutions `uniqExEta k ∈ 𝐂` converges to the boundary
   strategy `uniqExGammaStar ∈ μ₀-𝐌𝐑 \ 𝐂`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2204_08736

noncomputable section

/-! ### 1. Concrete 2-State Counterexample Parameters and Standing Hypotheses -/

/-- Compact action space `U = [0, 1]` for the Section 7 counterexample. -/
@[nolint defsWithUnderscore]
abbrev uniqExU : Type := Set.Icc (0 : ℝ) 1

/-- Transition rate matrix `Q(t, m, u) = !![-u, u; 0, 0]`, independent of `(t, m)`. -/
@[nolint defsWithUnderscore]
def uniqExQ (_t : ℝ) (_m : Convexity.StdSimplex ℝ (Fin 2)) (u : uniqExU) :
    Matrix (Fin 2) (Fin 2) ℝ := !![-u.1, u.1; 0, 0]

theorem uniqExQ_def (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 2)) (u : uniqExU) :
    uniqExQ t m u = !![-u.1, u.1; 0, 0] := by rw [uniqExQ]

/-- Control-dependent payoff component `g⁰(t, u) = (√(1 - u), 0)`. -/
@[nolint defsWithUnderscore]
def uniqExG0 (_t : ℝ) (u : uniqExU) : Fin 2 → ℝ := ![Real.sqrt (1 - u.1), 0]

theorem uniqExG0_def (t : ℝ) (u : uniqExU) : uniqExG0 t u = ![Real.sqrt (1 - u.1), 0] := by
  rw [uniqExG0]

/-- Mean-field-dependent payoff component `g¹(t, m) = (-m₀, -m₁)`. -/
@[nolint defsWithUnderscore]
def uniqExG1 (_t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 2)) : Fin 2 → ℝ := fun i ↦ -m.weights i

theorem uniqExG1_def (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 2)) :
    uniqExG1 t m = fun i ↦ -m.weights i := by ext i; rw [uniqExG1]

/-- Separable running payoff `g(t, m, u) = g⁰(t, u) + g¹(t, m)`. -/
@[nolint defsWithUnderscore]
def uniqExG (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 2)) (u : uniqExU) : Fin 2 → ℝ :=
  uniqExG0 t u + uniqExG1 t m

theorem uniqExG_def (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 2)) (u : uniqExU) :
    uniqExG t m u = uniqExG0 t u + uniqExG1 t m := by rw [uniqExG]

private theorem isKolmogorov_uniqExQ_transpose (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 2))
    (u : uniqExU) : (uniqExQ t m u)ᵀ.IsKolmogorov := by
  rw [Matrix.isKolmogorov_iff]
  refine ⟨Matrix.isMetzler_iff.2 fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [Matrix.transpose_apply, uniqExQ_def, Matrix.of_apply] <;>
      first | exact absurd rfl hij | exact le_rfl | exact u.2.1
  · fin_cases j <;> simp [Fin.sum_univ_two, uniqExQ_def]

private theorem continuous_uniqExQ :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 2) × uniqExU ↦
      uniqExQ p.1.1 p.2.1 p.2.2) := by
  have hu : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 2) × uniqExU ↦
      p.2.2.1) := continuous_subtype_val.comp continuous_snd.snd
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [uniqExQ_def, Matrix.of_apply] <;>
    first | exact continuous_const | exact hu | exact hu.neg

/-- Continuity of `uniqExG0` on `[0, 1] × U`. -/
theorem continuous_uniqExG0 :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × uniqExU ↦ uniqExG0 p.1.1 p.2) := by
  have hu : Continuous (fun p : Set.Icc (0 : ℝ) 1 × uniqExU ↦ p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp only [uniqExG0_def]
  · exact Real.continuous_sqrt.comp (continuous_const.sub hu)
  · exact continuous_const

/-- Continuity of `uniqExG1` on `[0, 1] × Σ²`. -/
theorem continuous_uniqExG1 :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 2) ↦
      uniqExG1 p.1.1 p.2) :=
  ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous.comp
    continuous_snd).neg.congr fun _ ↦ rfl

/-- The 2-state, unit-horizon Section 7 counterexample `FiniteStateMFG 1 uniqExU 2`. -/
@[nolint defsWithUnderscore]
def uniqExGame : FiniteStateMFG 1 uniqExU 2 where
  Q := uniqExQ; g := uniqExG
  kolmogorov t _ m u := isKolmogorov_uniqExQ_transpose t m u
  continuous_Q := continuous_uniqExQ
  continuous_g := ((continuous_uniqExG0.comp (continuous_fst.prodMk continuous_snd.snd)).add
    (continuous_uniqExG1.comp (continuous_fst.prodMk continuous_snd.fst))).congr fun _ ↦ rfl
  lipschitz_Q := ⟨0, fun t _ u m₁ m₂ i j ↦ by simp [uniqExQ_def]⟩

/-- Alias for `uniqExGame`. -/
@[nolint defsWithUnderscore]
abbrev uniquenessCounterexample : FiniteStateMFG 1 uniqExU 2 := uniqExGame

@[simp] theorem uniqExGame_Q : uniqExGame.Q = uniqExQ := by rw [uniqExGame]
@[simp] theorem uniqExGame_g : uniqExGame.g = uniqExG := by rw [uniqExGame]

/-- Boundary distribution `m₀ = m_T = (0, 1)` supported on the absorbing state `1`. -/
@[nolint defsWithUnderscore]
def uniqExM0 : Convexity.StdSimplex ℝ (Fin 2) :=
  simplexOfVec ![0, 1] (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two])

@[simp] theorem uniqExM0_weights (i : Fin 2) :
    uniqExM0.weights i = (![0, 1] : Fin 2 → ℝ) i := by rw [uniqExM0]; simp

/-- Strictly positive representative-player initial distribution `μ₀ = (1/2, 1/2)`. -/
@[nolint defsWithUnderscore]
def uniqExMu0 : Convexity.StdSimplex ℝ (Fin 2) :=
  simplexOfVec ![1 / 2, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)

@[simp] theorem uniqExMu0_weights (i : Fin 2) :
    uniqExMu0.weights i = (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by rw [uniqExMu0]; simp

/-- Condition `(U1)`: transition rates `uniqExGame.Q` are state-independent. -/
theorem uniqExGame_isStateIndependentQ : uniqExGame.IsStateIndependentQ := by
  rw [FiniteStateMFG.isStateIndependentQ_iff]
  intro _ _ _ _ _
  simp [uniqExQ_def]

/-- Condition `(U2)`: running payoff `uniqExGame.g` splits as `uniqExG0 + uniqExG1`. -/
theorem uniqExGame_isSeparablePayoff : uniqExGame.IsSeparablePayoff uniqExG0 uniqExG1 := by
  rw [FiniteStateMFG.isSeparablePayoff_iff]
  intro _ _ _ _
  simp [uniqExG_def]

/-- Condition `(U3)(i)`: `uniqExG1` satisfies strict Lasry–Lions monotonicity on `[0, 1]`. -/
theorem isStrictLasryLionsMonotone_uniqExG1 : IsStrictLasryLionsMonotone 1 uniqExG1 := by
  rw [isStrictLasryLionsMonotone_iff]
  intro t _ m₁ m₂ hne
  have hdiff : ∃ i : Fin 2, m₁.weights i - m₂.weights i ≠ 0 := by
    by_contra h; push Not at h
    exact hne (Convexity.StdSimplex.ext (DFunLike.ext _ _ fun i ↦ sub_eq_zero.mp (h i)))
  obtain ⟨i, hi⟩ := hdiff
  have hsum_pos : 0 < ∑ j : Fin 2, (m₁.weights j - m₂.weights j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_iff.mpr hi)
      (Finset.single_le_sum (f := fun j : Fin 2 ↦ (m₁.weights j - m₂.weights j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hid : (⇑m₁.weights - ⇑m₂.weights) ⬝ᵥ (uniqExG1 t m₁ - uniqExG1 t m₂) =
      -∑ j : Fin 2, (m₁.weights j - m₂.weights j) ^ 2 := by
    simp only [dotProduct, Pi.sub_apply, uniqExG1_def]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- `uniqExMu0 = (1/2, 1/2)` has strictly positive coordinates. -/
theorem isStrictlyPositive_uniqExMu0 : IsStrictlyPositive uniqExMu0 := by
  rw [isStrictlyPositive_iff]; intro i; fin_cases i <;> simp

/-! ### 2. Deterministic Young Strategies and Constant Kolmogorov Trajectory -/

section DeterministicStrategies

private theorem ae_timeMeasure_to_ae_Ioc {P : ℝ → Prop}
    (h : ∀ᵐ t : Set.Icc (0 : ℝ) 1 ∂(timeMeasure 1), P t.1) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), P t := by
  rw [ae_iff] at h ⊢
  have hem := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have h1 : timeMeasure 1 {t : Set.Icc (0 : ℝ) 1 | ¬P t.1} = 0 := h
  rw [timeMeasure_def, hem.comap_apply, TauCeti.Probability.uniformMeasure_apply] at h1
  norm_num at h1
  have himg : (Subtype.val '' {t : Set.Icc (0 : ℝ) 1 | ¬P t.1}) ∩ Set.Ioc (0 : ℝ) 1 =
      {x : ℝ | ¬P x} ∩ Set.Ioc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨⟨_, _, hy, heq⟩, hx⟩ ↦ ⟨heq ▸ hy, hx⟩,
      fun ⟨hxP, hx⟩ ↦ ⟨⟨x, Set.Ioc_subset_Icc_self hx, hxP, rfl⟩, hx⟩⟩
  rwa [himg, ← Measure.restrict_apply' measurableSet_Ioc] at h1

private def detStrat (u : Set.Icc (0 : ℝ) 1 → uniqExU) (hu : Measurable u) :
    YoungStrategy 1 zero_lt_one uniqExU 2 where
  measure i := (timeProb 1 zero_lt_one).map fun t ↦
    (t, if i = 0 then u t else ⟨0, le_rfl, zero_le_one⟩)
  fst_eq i := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, toMeasure_timeProb]
    have hg : Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦
        (t, if i = 0 then u t else ⟨0, le_rfl, zero_le_one⟩)) := by
      by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte]
      · exact measurable_id.prodMk hu
      · exact measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst hg]; simp [Function.comp_def]

private theorem detStrat_kernel_ae (uExt : ℝ → uniqExU)
    (hu : Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ uExt t.1)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ((detStrat (fun t ↦ uExt t.1) hu).kernel t 0 : Measure uniqExU) =
        Measure.dirac (uExt t) := by
  have : IsProbabilityMeasure (timeMeasure 1) := isProbabilityMeasure_timeMeasure zero_lt_one
  let uIcc : Set.Icc (0 : ℝ) 1 → uniqExU := fun t ↦ uExt t.1
  let ρ : Measure (Set.Icc (0 : ℝ) 1 × uniqExU) :=
    ((detStrat uIcc hu).measure 0 : Measure (Set.Icc (0 : ℝ) 1 × uniqExU))
  have hρ_fst : ρ.fst = timeMeasure 1 := by
    have hfst := congrArg ProbabilityMeasure.toMeasure ((detStrat uIcc hu).fst_eq 0)
    simp only [ProbabilityMeasure.toMeasure_map, toMeasure_timeProb] at hfst
    exact hfst
  have hρ_eq : ρ = ρ.fst ⊗ₘ Kernel.deterministic uIcc hu := by
    rw [hρ_fst, Measure.compProd_deterministic hu]
    dsimp only [ρ, detStrat, uIcc]; simp
  have hcond := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (Kernel.deterministic uIcc hu) hρ_eq
  rw [hρ_fst] at hcond
  refine ae_timeMeasure_to_ae_Ioc (by filter_upwards [hcond] with t ht; rw [
    YoungStrategy.kernel_apply_of_mem _ t.2 0, ← ht, Kernel.deterministic_apply hu t])

/-- Constant mean-field flow `m(t) = uniqExM0 = (0, 1)`. -/
@[nolint defsWithUnderscore]
def uniqExMConst : ℝ → Convexity.StdSimplex ℝ (Fin 2) := fun _ ↦ uniqExM0

@[simp] theorem uniqExMConst_apply (t : ℝ) : uniqExMConst t = uniqExM0 := by rw [uniqExMConst]

private theorem isKolmogorovSolution_uniqExMConst (ν : ℝ → Fin 2 → ProbabilityMeasure uniqExU) :
    uniqExGame.IsKolmogorovSolution uniqExM0 ν uniqExMConst := by
  rw [FiniteStateMFG.isKolmogorovSolution_iff]
  have hac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (⇑uniqExM0.weights : Fin 2 → ℝ)) 0 1 :=
    (LipschitzWith.const (⇑uniqExM0.weights : Fin 2 → ℝ)).lipschitzOnWith
      |>.absolutelyContinuousOnInterval
  refine ⟨hac, rfl, Eventually.of_forall fun t ↦ ?_⟩
  have hvec : (⇑uniqExM0.weights) ᵥ* uniqExGame.relaxedQ t uniqExM0 (ν t) = 0 := by
    ext j; simp only [Matrix.vecMul, dotProduct, FiniteStateMFG.relaxedQ_apply, uniqExGame_Q,
      uniqExQ_def, Fin.sum_univ_two, uniqExM0_weights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Pi.zero_apply]
    fin_cases j <;> simp [integral_zero]
  simpa [uniqExMConst, hvec] using hasDerivAt_const t (⇑uniqExM0.weights : Fin 2 → ℝ)

/-- Condition `(C4)`: `uniqExM0` is reachable from `uniqExM0` in `uniqExGame`. -/
theorem uniqExGame_isReachable : uniqExGame.IsReachable zero_lt_one uniqExM0 uniqExM0 := by
  rw [FiniteStateMFG.isReachable_iff]
  exact ⟨detStrat (fun _ ↦ ⟨0, le_rfl, zero_le_one⟩) measurable_const, uniqExMConst,
    isKolmogorovSolution_uniqExMConst _, rfl⟩

end DeterministicStrategies

/-! ### 3. Hamiltonian Maximizer, Bellman Barrier Estimate, and Classical Solutions -/

section BellmanSolutions

private def pay0 (a x : ℝ) : ℝ := x * a + Real.sqrt (1 - x)
private def optU0 (a : ℝ) : ℝ := 1 - 1 / (4 * a ^ 2)

private theorem pay0_eq_sub_sq {a : ℝ} (ha : a ≠ 0) {x : ℝ} (hx : x ≤ 1) :
    pay0 a x = a + 1 / (4 * a) - a * (Real.sqrt (1 - x) - 1 / (2 * a)) ^ 2 := by
  set s := Real.sqrt (1 - x)
  have hsq : s ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hx)
  rw [pay0, show Real.sqrt (1 - x) = s from rfl, show x = 1 - s ^ 2 by linarith]
  field_simp [ha]; ring

private theorem optU0_mem_Icc {a : ℝ} (ha : 1 ≤ a) : optU0 a ∈ Set.Icc (0 : ℝ) 1 := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have h4 : (1 : ℝ) ≤ 4 * a ^ 2 := by nlinarith
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr h4), sub_le_self 1 (by positivity)⟩

private theorem pay0_le_of_one_le {a : ℝ} (ha : 1 ≤ a) {x : ℝ} (hx : x ≤ 1) :
    pay0 a x ≤ a + 1 / (4 * a) := by
  rw [pay0_eq_sub_sq (zero_lt_one.trans_le ha).ne' hx]
  linarith [mul_nonneg (zero_le_one.trans ha) (sq_nonneg (Real.sqrt (1 - x) - 1 / (2 * a)))]

private theorem pay0_optU0 {a : ℝ} (ha : 1 ≤ a) : pay0 a (optU0 a) = a + 1 / (4 * a) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  rw [pay0_eq_sub_sq ha0.ne' (optU0_mem_Icc ha).2]
  have hsqrt : Real.sqrt (1 - optU0 a) = 1 / (2 * a) := by
    rw [optU0, sub_sub_cancel, show 1 / (4 * a ^ 2) = (1 / (2 * a)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt, sub_self, sq, mul_zero, mul_zero, sub_zero]

private theorem hamiltonian_uniqExM0_one (t : ℝ) (φ : Fin 2 → ℝ) :
    uniqExGame.hamiltonian t uniqExM0 φ 1 = -1 := by
  rw [FiniteStateMFG.hamiltonian_apply, show (Set.range fun u : uniqExU ↦
    (∑ j : Fin 2, uniqExGame.Q t uniqExM0 u 1 j * φ j) + uniqExGame.g t uniqExM0 u 1) = {-1}
    from by ext y; simp [uniqExG_def, uniqExG0_def, uniqExG1_def, uniqExQ_def, Fin.sum_univ_two],
    csSup_singleton]

private theorem purePayoff_uniqExM0_zero (t : ℝ) (φ : Fin 2 → ℝ) (u : uniqExU) :
    (∑ j : Fin 2, uniqExGame.Q t uniqExM0 u 0 j * φ j) + uniqExGame.g t uniqExM0 u 0 =
      pay0 (φ 1 - φ 0) u.1 := by
  simp only [uniqExGame_Q, uniqExGame_g, uniqExG_def, uniqExG0_def, uniqExG1_def, uniqExQ_def,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    uniqExM0_weights, Pi.add_apply, pay0]; ring

private theorem hamiltonian_uniqExM0_zero_of_one_le (t : ℝ) {φ : Fin 2 → ℝ} (ha : 1 ≤ φ 1 - φ 0) :
    uniqExGame.hamiltonian t uniqExM0 φ 0 = (φ 1 - φ 0) + 1 / (4 * (φ 1 - φ 0)) := by
  rw [FiniteStateMFG.hamiltonian_apply]; simp_rw [purePayoff_uniqExM0_zero]
  refine le_antisymm (ciSup_le fun u ↦ pay0_le_of_one_le ha u.2.2) ?_
  rw [← pay0_optU0 ha]
  have hbdd : BddAbove (Set.range fun u : uniqExU ↦ pay0 (φ 1 - φ 0) u.1) :=
    ⟨(φ 1 - φ 0) + 1 / (4 * (φ 1 - φ 0)), by
      rintro _ ⟨(u : uniqExU), rfl⟩; exact pay0_le_of_one_le ha u.2.2⟩
  exact le_ciSup hbdd (⟨optU0 (φ 1 - φ 0), optU0_mem_Icc ha⟩ : uniqExU)

private theorem hamiltonian_uniqExM0_zero_le_of_nonneg (t : ℝ) {φ : Fin 2 → ℝ}
    (ha : 0 ≤ φ 1 - φ 0) : uniqExGame.hamiltonian t uniqExM0 φ 0 ≤ (φ 1 - φ 0) + 1 := by
  rw [FiniteStateMFG.hamiltonian_apply]; simp_rw [purePayoff_uniqExM0_zero]
  refine ciSup_le fun u ↦ ?_
  have h1 : u.1 * (φ 1 - φ 0) ≤ φ 1 - φ 0 := mul_le_of_le_one_left ha u.2.2
  have h2 : Real.sqrt (1 - u.1) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [u.2.1])
  dsimp only [pay0]; linarith

/-- Bellman value function `φ_k` solving `dφ/dt = -H(t, m₀, φ)` with `φ_k(1) = (0, k + 12)`. -/
@[nolint defsWithUnderscore]
def uniqExPhi (k : ℕ) : ℝ → Fin 2 → ℝ :=
  uniqExGame.bellmanSol zero_lt_one (fun _ ↦ uniqExM0) continuousOn_const
    ![0, ((k + 12 : ℕ) : ℝ)]

theorem uniqExPhi_def (k : ℕ) :
    uniqExPhi k = uniqExGame.bellmanSol zero_lt_one (fun _ ↦ uniqExM0) continuousOn_const
      ![0, ((k + 12 : ℕ) : ℝ)] := by rw [uniqExPhi]

@[simp] theorem uniqExPhi_one (k : ℕ) : uniqExPhi k 1 = ![0, ((k + 12 : ℕ) : ℝ)] := by
  rw [uniqExPhi_def, FiniteStateMFG.bellmanSol_terminal]

private theorem uniqExPhi_gap_barrier (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hnonneg : ∀ s ∈ Set.Ioc t 1, 0 ≤ uniqExPhi k s 1 - uniqExPhi k s 0) :
    ((k + 12 : ℕ) : ℝ) / 3 - 2 < uniqExPhi k t 1 - uniqExPhi k t 0 := by
  let δ : ℝ → ℝ := fun s ↦ uniqExPhi k s 1 - uniqExPhi k s 0
  let F : ℝ → ℝ := fun s ↦ δ s * Real.exp (-s)
  have hbell := uniqExGame.isBellmanSolution_bellmanSol zero_lt_one (fun _ ↦ uniqExM0)
    continuousOn_const ![0, ((k + 12 : ℕ) : ℝ)]
  rw [← uniqExPhi_def, FiniteStateMFG.isBellmanSolution_iff] at hbell
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hF_ac : AbsolutelyContinuousOnInterval F t 1 :=
    (((p1.lipschitzWith.comp_absolutelyContinuousOnInterval hbell.1).sub
      (p0.lipschitzWith.comp_absolutelyContinuousOnInterval hbell.1)).mul
      (((by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (-s))).contDiffOn
        (s := Set.uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval)).mono
      (by rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left ht.1)
  let F' : ℝ → ℝ := fun s ↦
    (1 + uniqExGame.hamiltonian s uniqExM0 (uniqExPhi k s) 0 - δ s) * Real.exp (-s)
  have hF_deriv : ∀ᵐ s, s ∈ Set.uIoc t 1 → HasDerivAt F (F' s) s := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le ht.2]
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left ht.1) le_rfl)
      hbell.2] with s hs
    have h1 := p1.hasFDerivAt.comp_hasDerivAt s hs
    change HasDerivAt (fun r ↦ uniqExPhi k r 1)
      (-(uniqExGame.hamiltonian s uniqExM0 (uniqExPhi k s) 1)) s at h1
    rw [hamiltonian_uniqExM0_one, neg_neg] at h1
    have h0 : HasDerivAt (fun r ↦ uniqExPhi k r 0)
        (-uniqExGame.hamiltonian s uniqExM0 (uniqExPhi k s) 0) s :=
      p0.hasFDerivAt.comp_hasDerivAt s hs
    have hδs : HasDerivAt δ (1 + uniqExGame.hamiltonian s uniqExM0 (uniqExPhi k s) 0) s := by
      convert h1.sub h0 using 1; ring
    convert hδs.mul (by simpa using (hasDerivAt_id s).neg.exp) using 1; dsimp only [F']; ring
  have hF_le : ∀ᵐ s ∂(volume.restrict (Set.Icc t 1)), F' s ≤ 2 * Real.exp (-s) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    have := hamiltonian_uniqExM0_zero_le_of_nonneg s (hnonneg s hs)
    dsimp only [F']; nlinarith [Real.exp_pos (-s)]
  have hG_int : IntervalIntegrable (fun s : ℝ ↦ 2 * Real.exp (-s)) volume t 1 :=
    (by fun_prop : Continuous (fun s : ℝ ↦ 2 * Real.exp (-s))).intervalIntegrable t 1
  have hmono := intervalIntegral.integral_mono_ae_restrict ht.2
    (hF_ac.intervalIntegrable_of_ae_hasDerivAt hF_deriv) hG_int hF_le
  rw [hF_ac.integral_eq_sub_of_ae_hasDerivAt hF_deriv, show ∫ s in t..1, 2 * Real.exp (-s) =
    2 * Real.exp (-t) - 2 * Real.exp (-1) from by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by convert (by simpa using (hasDerivAt_id s).neg.exp : HasDerivAt (fun r : ℝ ↦
        Real.exp (-r)) (-Real.exp (-s)) s).const_mul (-2) using 1; ring) hG_int]; ring,
    show F 1 = ((k + 12 : ℕ) : ℝ) * Real.exp (-1) by simp [F, δ]] at hmono
  have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr
      Real.exp_one_lt_three
  have h_et_le : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [ht.1])
  have hk_pos : (0 : ℝ) < ((k + 12 : ℕ) : ℝ) := by positivity
  have hmul_lt : ((k + 12 : ℕ) : ℝ) / 3 < ((k + 12 : ℕ) : ℝ) * Real.exp (-1) := by nlinarith
  have hsub1 : ((k + 12 : ℕ) : ℝ) / 3 * Real.exp (-t) ≤ ((k + 12 : ℕ) : ℝ) / 3 := by nlinarith
  exact (mul_lt_mul_iff_left₀ (Real.exp_pos (-t))).mp (by nlinarith [Real.exp_pos (-1)])

private theorem uniqExPhi_gap_lower (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((k + 12 : ℕ) : ℝ) / 3 - 2 ≤ uniqExPhi k t 1 - uniqExPhi k t 0 := by
  let δ : ℝ → ℝ := fun s ↦ uniqExPhi k s 1 - uniqExPhi k s 0
  have hδ_cont : ContinuousOn δ (Set.Icc 0 1) := by
    have hcont := uniqExGame.continuousOn_bellmanSol zero_lt_one (fun _ ↦ uniqExM0)
      continuousOn_const ![0, ((k + 12 : ℕ) : ℝ)]
    rw [← uniqExPhi_def] at hcont
    exact ((continuous_apply 1).comp_continuousOn hcont).sub
      ((continuous_apply 0).comp_continuousOn hcont)
  let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | δ s ≤ 2}
  have hS_empty : S = ∅ := by
    by_contra hne
    have hS_closed : IsClosed S := hδ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
    have ht₀_mem := hS_closed.csSup_mem (Set.nonempty_iff_ne_empty.mpr hne) hS_bdd
    have h_gt : ∀ s ∈ Set.Ioc (sSup S) 1, 0 ≤ δ s := fun s hs ↦ by
      have : 2 < δ s := lt_of_not_ge fun hle ↦
        (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩).not_gt hs.1
      linarith
    have hlt := uniqExPhi_gap_barrier k ht₀_mem.1 h_gt
    have hk12 : (12 : ℝ) ≤ ((k + 12 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 12 k
    linarith [ht₀_mem.2]
  exact (uniqExPhi_gap_barrier k ht fun s hs ↦ by
    have : 2 < δ s := lt_of_not_ge fun hle ↦
      (hS_empty.subset ⟨⟨ht.1.trans hs.1.le, hs.2⟩, hle⟩).elim
    linarith).le

private theorem two_le_uniqExPhi_gap (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 ≤ uniqExPhi k t 1 - uniqExPhi k t 0 := by
  have hk12 : (12 : ℝ) ≤ ((k + 12 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 12 k
  linarith [uniqExPhi_gap_lower k ht]

private def uOptReal (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (optU0 (uniqExPhi k t 1 - uniqExPhi k t 0)))

private theorem uOptReal_mem (k : ℕ) (t : ℝ) : uOptReal k t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem uOptReal_eq_optU0 (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    uOptReal k t = optU0 (uniqExPhi k t 1 - uniqExPhi k t 0) := by
  have hmem := optU0_mem_Icc (one_le_two.trans (two_le_uniqExPhi_gap k ht))
  rw [uOptReal, min_eq_right hmem.2, max_eq_right hmem.1]

private theorem continuous_uOpt (k : ℕ) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ (⟨uOptReal k t.1, uOptReal_mem k t.1⟩ : uniqExU)) := by
  have hcont : ContinuousOn (uniqExPhi k) (Set.Icc 0 1) := by
    rw [uniqExPhi_def]; exact uniqExGame.continuousOn_bellmanSol zero_lt_one (fun _ ↦ uniqExM0)
      continuousOn_const ![0, ((k + 12 : ℕ) : ℝ)]
  have hφ := continuousOn_iff_continuous_domRestrict.mp hcont
  have hδ : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ uniqExPhi k t.1 1 - uniqExPhi k t.1 0) :=
    ((continuous_apply 1).comp hφ).sub ((continuous_apply 0).comp hφ)
  have hne : ∀ t : Set.Icc (0 : ℝ) 1, 4 * (uniqExPhi k t.1 1 - uniqExPhi k t.1 0) ^ 2 ≠ 0 :=
    fun t ↦ by have := two_le_uniqExPhi_gap k t.2; positivity
  exact ((continuous_const (y := (0 : ℝ))).max ((continuous_const (y := (1 : ℝ))).min
    ((continuous_const (y := (1 : ℝ))).sub ((continuous_const (y := (1 : ℝ))).div
      ((continuous_const (y := (4 : ℝ))).mul (hδ.pow 2)) hne)))).subtype_mk _

/-- Sequence of classical planning solutions `uniqExEta k` corresponding to `uniqExPhi k`. -/
@[nolint defsWithUnderscore]
def uniqExEta (k : ℕ) : YoungStrategy 1 zero_lt_one uniqExU 2 :=
  detStrat (fun t : Set.Icc (0 : ℝ) 1 ↦ ⟨uOptReal k t.1, uOptReal_mem k t.1⟩)
    (continuous_uOpt k).measurable

theorem isClassicalSolutionWith_uniqExEta (k : ℕ) :
    uniqExGame.IsClassicalSolutionWith zero_lt_one uniqExM0 uniqExM0
      (uniqExEta k) uniqExMConst (uniqExPhi k) := by
  rw [FiniteStateMFG.isClassicalSolutionWith_iff]
  refine ⟨isKolmogorovSolution_uniqExMConst _, rfl, ?_, ?_⟩
  · have hbell := uniqExGame.isBellmanSolution_bellmanSol zero_lt_one (fun _ ↦ uniqExM0)
      continuousOn_const ![0, ((k + 12 : ℕ) : ℝ)]
    rw [← uniqExPhi_def] at hbell
    simpa [show uniqExMConst = fun _ ↦ uniqExM0 from funext uniqExMConst_apply] using hbell
  · let uExt : ℝ → uniqExU := fun t ↦ ⟨uOptReal k t, uOptReal_mem k t⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      detStrat_kernel_ae uExt (continuous_uOpt k).measurable] with t ht hk0
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    change uniqExGame.IsOptimalControl t uniqExM0 (uniqExPhi k t) ((uniqExEta k).kernel t)
    rw [FiniteStateMFG.isOptimalControl_iff_forall]; intro i; fin_cases i
    · change (uniqExGame.relaxedQ t uniqExM0 ((uniqExEta k).kernel t) *ᵥ uniqExPhi k t +
          uniqExGame.relaxedG t uniqExM0 ((uniqExEta k).kernel t)) 0 =
        uniqExGame.hamiltonian t uniqExM0 (uniqExPhi k t) 0
      rw [uniqExGame.relaxedPayoff_apply_eq_integral ht_Icc uniqExM0 (uniqExPhi k t) _ 0,
        show ((uniqExEta k).kernel t 0 : Measure uniqExU) = Measure.dirac (uExt t) from hk0,
        integral_dirac]
      have ha : 1 ≤ uniqExPhi k t 1 - uniqExPhi k t 0 :=
        one_le_two.trans (two_le_uniqExPhi_gap k ht_Icc)
      rw [purePayoff_uniqExM0_zero, hamiltonian_uniqExM0_zero_of_one_le t ha]
      simp only [uExt, uOptReal_eq_optU0 k ht_Icc, pay0_optU0 ha]
    · change (uniqExGame.relaxedQ t uniqExM0 ((uniqExEta k).kernel t) *ᵥ uniqExPhi k t +
          uniqExGame.relaxedG t uniqExM0 ((uniqExEta k).kernel t)) 1 =
        uniqExGame.hamiltonian t uniqExM0 (uniqExPhi k t) 1
      rw [uniqExGame.relaxedPayoff_apply_eq_integral ht_Icc uniqExM0 (uniqExPhi k t) _ 1,
        hamiltonian_uniqExM0_one, show (fun u : uniqExU ↦ (∑ j : Fin 2, uniqExGame.Q t uniqExM0 u
          1 j * uniqExPhi k t j) + uniqExGame.g t uniqExM0 u 1) = fun _ ↦ (-1 : ℝ) from by
          ext u; simp [uniqExG_def, uniqExG0_def, uniqExG1_def, uniqExQ_def, Fin.sum_univ_two],
        integral_const]; simp [measureReal_def]

/-- Every `uniqExEta k` is a classical planning solution of `uniqExGame`. -/
theorem isClassicalSolution_uniqExEta (k : ℕ) :
    uniqExGame.IsClassicalSolution zero_lt_one uniqExM0 uniqExM0 (uniqExEta k) :=
  (uniqExGame.isClassicalSolution_iff_exists_with zero_lt_one uniqExM0 uniqExM0 (uniqExEta k)).2
    ⟨uniqExMConst, uniqExPhi k, isClassicalSolutionWith_uniqExEta k⟩

/-- The classical solution set `𝐂` for `uniqExGame` is nonempty (`uniqExEta 0 ∈ 𝐂`). -/
theorem classicalSolutionSet_uniqExGame_nonempty :
    (uniqExGame.classicalSolutionSet zero_lt_one uniqExM0 uniqExM0).Nonempty :=
  ⟨uniqExEta 0, (uniqExGame.mem_classicalSolutionSet_iff _ _ _ _).2
    (isClassicalSolution_uniqExEta 0)⟩

/-- Standing-hypothesis non-vacuity witness for Section 7 of `arXiv:2204.08736v1`: `uniqExGame`
satisfies `(C1)–(C4)`, `(U1)`, `(U2)` (with continuous `g⁰, g¹`), `(U3)(i)`, `IsStrictlyPositive`,
and `(classicalSolutionSet ...).Nonempty`. -/
theorem uniquenessCounterexample_standing_hypotheses :
    uniqExGame.IsReachable zero_lt_one uniqExM0 uniqExM0 ∧
      uniqExGame.IsStateIndependentQ ∧ uniqExGame.IsSeparablePayoff uniqExG0 uniqExG1 ∧
      Continuous (fun p : Set.Icc (0 : ℝ) 1 × uniqExU ↦ uniqExG0 p.1.1 p.2) ∧
      Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 2) ↦
        uniqExG1 p.1.1 p.2) ∧
      IsStrictLasryLionsMonotone 1 uniqExG1 ∧ IsStrictlyPositive uniqExMu0 ∧
      (uniqExGame.classicalSolutionSet zero_lt_one uniqExM0 uniqExM0).Nonempty :=
  ⟨uniqExGame_isReachable, uniqExGame_isStateIndependentQ, uniqExGame_isSeparablePayoff,
    continuous_uniqExG0, continuous_uniqExG1, isStrictLasryLionsMonotone_uniqExG1,
    isStrictlyPositive_uniqExMu0, classicalSolutionSet_uniqExGame_nonempty⟩

end BellmanSolutions

/-! ### 4. Refutations of Proposition 7.1 and Corollary 7.2 Pair-Uniqueness (`§7`) -/

section RefutationsPhi

private theorem isClassicalSolutionWith_uniqExEta_add_one :
    uniqExGame.IsClassicalSolutionWith zero_lt_one uniqExM0 uniqExM0
      (uniqExEta 0) uniqExMConst (fun t i ↦ uniqExPhi 0 t i + 1) := by
  obtain ⟨hm, hmT, hφ, hopt⟩ :=
    (uniqExGame.isClassicalSolutionWith_iff _ _ _ _ _ _).mp (isClassicalSolutionWith_uniqExEta 0)
  rw [uniqExGame.isBellmanSolution_iff] at hφ
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ fun _ : Fin 2 ↦ (1 : ℝ)) 0 1 :=
    (LipschitzWith.const (fun _ : Fin 2 ↦ (1 : ℝ))).lipschitzOnWith.absolutelyContinuousOnInterval
  rw [FiniteStateMFG.isClassicalSolutionWith_iff]
  refine ⟨hm, hmT, (uniqExGame.isBellmanSolution_iff).2 ⟨hφ.1.add hconst, ?_⟩, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hφ.2] with t ht hder
    rw [show (fun t i ↦ uniqExPhi 0 t i + 1) = fun t ↦ uniqExPhi 0 t + fun _ ↦ 1 from rfl,
      show (fun i : Fin 2 ↦ uniqExPhi 0 t i + 1) = uniqExPhi 0 t + fun _ ↦ 1 from rfl,
      uniqExGame.hamiltonian_add_const ⟨ht.1.le, ht.2⟩ (uniqExMConst t) (uniqExPhi 0 t) 1]
    simpa [Pi.add_def] using hder.add (hasDerivAt_const t (fun _ : Fin 2 ↦ (1 : ℝ)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hopt] with t ht ho
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [FiniteStateMFG.isOptimalControl_iff] at ho ⊢
    rw [show (fun i : Fin 2 ↦ uniqExPhi 0 t i + 1) = uniqExPhi 0 t + fun _ ↦ 1 from rfl,
      uniqExGame.hamiltonian_add_const ht_Icc (uniqExMConst t) (uniqExPhi 0 t) 1]
    have hrow : uniqExGame.relaxedQ t (uniqExMConst t) ((uniqExEta 0).kernel t) *ᵥ
        (uniqExPhi 0 t + fun _ ↦ 1) =
        uniqExGame.relaxedQ t (uniqExMConst t) ((uniqExEta 0).kernel t) *ᵥ (uniqExPhi 0 t) := by
      ext i; have hsum := (uniqExGame.isKolmogorov_relaxedQ ht_Icc (uniqExMConst t)
        ((uniqExEta 0).kernel t)).colSum_eq_zero i
      simp only [Matrix.transpose_apply] at hsum
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, mul_one,
        Finset.sum_add_distrib, hsum, add_zero]
    rw [hrow]; exact ho

/-- Refutation of Proposition 7.1 (`PPMarkovMFG_a_arxiv.tex:685`) under `(U3)(i)`: even under all
standing hypotheses `(C1)–(C4)`, `(U1)`, `(U2)` (continuous `g⁰, g¹`), `(U3)(i)`, and nonempty
`𝐂`, value functions `φ` of classical solutions need not agree on `[0, T]`. -/
theorem not_prop_uniqueness_phi_under_U3i :
    ∃ (T : ℝ) (hT : 0 < T) (U : Type) (_ : MetricSpace U) (_ : CompactSpace U) (_ : Nonempty U)
      (_ : MeasurableSpace U) (_ : BorelSpace U) (d : ℕ) (_ : NeZero d)
      (G : FiniteStateMFG T U d) (m₀ mT : Convexity.StdSimplex ℝ (Fin d))
      (g₀ : ℝ → U → Fin d → ℝ) (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ),
      G.IsReachable hT m₀ mT ∧ G.IsStateIndependentQ ∧ G.IsSeparablePayoff g₀ g₁ ∧
        Continuous (fun p : Set.Icc (0 : ℝ) T × U ↦ g₀ p.1.1 p.2) ∧
        Continuous (fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) ↦ g₁ p.1.1 p.2) ∧
        IsStrictLasryLionsMonotone T g₁ ∧ (G.classicalSolutionSet hT m₀ mT).Nonempty ∧
        ∃ ν₁ ν₂ m₁ m₂ φ₁ φ₂,
          G.IsClassicalSolutionWith hT m₀ mT ν₁ m₁ φ₁ ∧
          G.IsClassicalSolutionWith hT m₀ mT ν₂ m₂ φ₂ ∧ ¬ Set.EqOn φ₁ φ₂ (Set.Icc 0 T) := by
  refine ⟨1, zero_lt_one, uniqExU, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 2, inferInstance, uniqExGame, uniqExM0, uniqExM0, uniqExG0, uniqExG1,
    uniqExGame_isReachable, uniqExGame_isStateIndependentQ, uniqExGame_isSeparablePayoff,
    continuous_uniqExG0, continuous_uniqExG1, isStrictLasryLionsMonotone_uniqExG1,
    classicalSolutionSet_uniqExGame_nonempty, uniqExEta 0, uniqExEta 0, uniqExMConst,
    uniqExMConst, uniqExPhi 0, (fun t i ↦ uniqExPhi 0 t i + 1),
    isClassicalSolutionWith_uniqExEta 0, isClassicalSolutionWith_uniqExEta_add_one, ?_⟩
  intro hEq; have h1 := congrFun (hEq ⟨zero_le_one, le_rfl⟩) 0; simp at h1

private theorem uniqExEta_zero_ne_one : uniqExEta 0 ≠ uniqExEta 1 := by
  intro heq
  let uExt : ℕ → ℝ → uniqExU := fun k t ↦ ⟨uOptReal k t, uOptReal_mem k t⟩
  have hker0 := detStrat_kernel_ae (uExt 0) (continuous_uOpt 0).measurable
  have hker1 := detStrat_kernel_ae (uExt 1) (continuous_uOpt 1).measurable
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), uOptReal 0 t = uOptReal 1 t := by
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hker0,
      ae_mono (Measure.restrict_mono hsub le_rfl) hker1] with t hk0 hk1
    have h0 : ((uniqExEta 0).kernel t 0 : Measure uniqExU) =
        Measure.dirac (uExt 0 t) := hk0
    have h1 : ((uniqExEta 1).kernel t 0 : Measure uniqExU) =
        Measure.dirac (uExt 1 t) := hk1
    rw [heq, h1] at h0
    have hint := congrArg (fun ν : Measure uniqExU ↦ ∫ u : uniqExU, u.1 ∂ν) h0
    simpa [uExt, integral_dirac' _ _ continuous_subtype_val.stronglyMeasurable] using hint.symm
  have hcont : ContinuousOn (fun t ↦ uOptReal 0 t - uOptReal 1 t) (Set.Icc 0 1) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp (continuous_uOpt 0)).sub
        (continuous_subtype_val.comp (continuous_uOpt 1)))
  have hneq : uOptReal 0 1 - uOptReal 1 1 ≠ 0 := by
    rw [uOptReal_eq_optU0 0 ⟨zero_le_one, le_rfl⟩, uOptReal_eq_optU0 1 ⟨zero_le_one, le_rfl⟩,
      optU0, optU0]
    simp only [uniqExPhi_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousOn_iff.mp hcont 1 ⟨zero_le_one, le_rfl⟩
    |(uOptReal 0 1 - uOptReal 1 1)| (abs_pos.mpr hneq)
  let l : ℝ := max 0 (1 - δ)
  have hl1 : l < 1 := max_lt zero_lt_one (by linarith)
  have hsub : Set.Ioo l 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  have hzero : volume (Set.Ioo l 1) = 0 := by
    have hf : ∀ᵐ t ∂(volume.restrict (Set.Ioo l 1)), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono hsub le_rfl) hae] with t ht hwt
      have hdt : dist t 1 < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (1 - δ), ht.1], by linarith [ht.2]⟩
      have h := hdist t ⟨(hsub ht).1.le, (hsub ht).2.le⟩ hdt
      rw [hwt, sub_self, Real.dist_eq, zero_sub, abs_neg] at h
      exact lt_irrefl _ h
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hf
    simpa using hf
  exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hl1) :
    0 < volume (Set.Ioo l 1)).ne' hzero

/-- Strengthened refutation of Proposition 7.1 (`PPMarkovMFG_a_arxiv.tex:685`) under `(U3)(i)`:
even for two distinct classical strategies `ν₁ ≠ ν₂`, their value functions `φ₁, φ₂` need not agree
even up to an additive constant on `[0, T]`. -/
theorem not_prop_uniqueness_phi_upToConst_under_U3i :
    ∃ (T : ℝ) (hT : 0 < T) (U : Type) (_ : MetricSpace U) (_ : CompactSpace U) (_ : Nonempty U)
      (_ : MeasurableSpace U) (_ : BorelSpace U) (d : ℕ) (_ : NeZero d)
      (G : FiniteStateMFG T U d) (m₀ mT : Convexity.StdSimplex ℝ (Fin d))
      (g₀ : ℝ → U → Fin d → ℝ) (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ),
      G.IsReachable hT m₀ mT ∧ G.IsStateIndependentQ ∧ G.IsSeparablePayoff g₀ g₁ ∧
        Continuous (fun p : Set.Icc (0 : ℝ) T × U ↦ g₀ p.1.1 p.2) ∧
        Continuous (fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) ↦ g₁ p.1.1 p.2) ∧
        IsStrictLasryLionsMonotone T g₁ ∧ (G.classicalSolutionSet hT m₀ mT).Nonempty ∧
        ∃ ν₁ ν₂ m₁ m₂ φ₁ φ₂, ν₁ ≠ ν₂ ∧
          G.IsClassicalSolutionWith hT m₀ mT ν₁ m₁ φ₁ ∧
          G.IsClassicalSolutionWith hT m₀ mT ν₂ m₂ φ₂ ∧
          ¬ ∃ c : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, φ₁ t i - φ₂ t i = c := by
  refine ⟨1, zero_lt_one, uniqExU, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 2, inferInstance, uniqExGame, uniqExM0, uniqExM0, uniqExG0, uniqExG1,
    uniqExGame_isReachable, uniqExGame_isStateIndependentQ, uniqExGame_isSeparablePayoff,
    continuous_uniqExG0, continuous_uniqExG1, isStrictLasryLionsMonotone_uniqExG1,
    classicalSolutionSet_uniqExGame_nonempty, uniqExEta 0, uniqExEta 1, uniqExMConst,
    uniqExMConst, uniqExPhi 0, uniqExPhi 1, uniqExEta_zero_ne_one,
    isClassicalSolutionWith_uniqExEta 0, isClassicalSolutionWith_uniqExEta 1, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := hc 1 ⟨zero_le_one, le_rfl⟩ 0
  have h1 := hc 1 ⟨zero_le_one, le_rfl⟩ 1
  simp only [uniqExPhi_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  norm_num at h0 h1
  linarith

/-- Refutation of the Section 7 `Corollary` pair-uniqueness claim under `(U3)(i)`: under all
standing and Section 7 hypotheses (including `IsStrictlyPositive μ₀` and nonempty `𝐂`), there can
exist `ν ∈ 𝐂` admitting multiple corresponding pairs `(m, φ)`. -/
theorem not_corollary_unique_pair_under_U3i :
    ∃ (T : ℝ) (hT : 0 < T) (U : Type) (_ : MetricSpace U) (_ : CompactSpace U) (_ : Nonempty U)
      (_ : MeasurableSpace U) (_ : BorelSpace U) (d : ℕ) (_ : NeZero d)
      (G : FiniteStateMFG T U d) (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d))
      (g₀ : ℝ → U → Fin d → ℝ) (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ),
      G.IsReachable hT m₀ mT ∧ G.IsStateIndependentQ ∧ G.IsSeparablePayoff g₀ g₁ ∧
        Continuous (fun p : Set.Icc (0 : ℝ) T × U ↦ g₀ p.1.1 p.2) ∧
        Continuous (fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) ↦ g₁ p.1.1 p.2) ∧
        IsStrictLasryLionsMonotone T g₁ ∧ IsStrictlyPositive μ₀ ∧
        (G.classicalSolutionSet hT m₀ mT).Nonempty ∧
        ∃ ν ∈ G.classicalSolutionSet hT m₀ mT,
          ¬ ∃! p : (ℝ → Convexity.StdSimplex ℝ (Fin d)) × (ℝ → Fin d → ℝ),
            G.IsClassicalSolutionWith hT m₀ mT ν p.1 p.2 := by
  refine ⟨1, zero_lt_one, uniqExU, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 2, inferInstance, uniqExGame, uniqExM0, uniqExM0, uniqExMu0, uniqExG0,
    uniqExG1, uniqExGame_isReachable, uniqExGame_isStateIndependentQ, uniqExGame_isSeparablePayoff,
    continuous_uniqExG0, continuous_uniqExG1, isStrictLasryLionsMonotone_uniqExG1,
    isStrictlyPositive_uniqExMu0, classicalSolutionSet_uniqExGame_nonempty, uniqExEta 0,
    (uniqExGame.mem_classicalSolutionSet_iff _ _ _ _).2 (isClassicalSolution_uniqExEta 0), ?_⟩
  rintro ⟨p, _, hp_uniq⟩
  have h1 := hp_uniq (uniqExMConst, uniqExPhi 0) (isClassicalSolutionWith_uniqExEta 0)
  have h2 := hp_uniq (uniqExMConst, fun t i ↦ uniqExPhi 0 t i + 1)
    isClassicalSolutionWith_uniqExEta_add_one
  have hφ : uniqExPhi 0 1 0 = uniqExPhi 0 1 0 + 1 :=
    congrFun (congrFun (congrArg Prod.snd (h1.trans h2.symm)) 1) 0
  linarith

end RefutationsPhi

/-! ### 5. Regret Identity, `uniqExGammaStar ∈ μ₀-𝐌𝐑 \ 𝐂`, and `μ₀-𝐌𝐑 ≠ 𝐂` -/

section RegretRefutation

private def uniqExMu (k : ℕ) : ℝ → Fin 2 → ℝ :=
  uniqExGame.linearKolmogorovSol zero_lt_one uniqExMu0 uniqExMConst continuousOn_const
    (uniqExEta k).kernel (uniqExEta k).isWeaklyMeasurableStrategy_kernel

private theorem isBoundedOptimalControlTuple_uniqExEta (k : ℕ) :
    uniqExGame.IsBoundedOptimalControlTuple zero_lt_one uniqExM0 uniqExM0 uniqExMu0
      ((k + 12 : ℕ) : ℝ) uniqExMConst (uniqExPhi k) (uniqExMu k) (uniqExEta k) := by
  have hsol := isClassicalSolutionWith_uniqExEta k
  have hsol' := (uniqExGame.isClassicalSolutionWith_iff _ _ _ _ _ _).mp hsol
  have hμ : uniqExGame.IsLinearKolmogorovSolution uniqExMu0 uniqExMConst (uniqExEta k).kernel
      (uniqExMu k) :=
    uniqExGame.isLinearKolmogorovSolution_linearKolmogorovSol zero_lt_one uniqExMu0 uniqExMConst
      continuousOn_const (uniqExEta k).kernel (uniqExEta k).isWeaklyMeasurableStrategy_kernel
  have hnorm : ‖uniqExPhi k 1‖ ≤ ((k + 12 : ℕ) : ℝ) := by
    rw [uniqExPhi_one]; refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, norm_zero, Nat.cast_nonneg]
    · simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 12)]
  rw [FiniteStateMFG.isBoundedOptimalControlTuple_iff]
  refine ⟨(uniqExGame.isAdmissibleControlTuple_iff _ _ _ _ _ _ _ _).2
    ⟨hsol'.1, hsol'.2.1, hsol'.2.2.1, hμ⟩, hnorm, fun _ _ _ _ hadm' _ ↦ ?_⟩
  rw [FiniteStateMFG.regret_eq_zero_of_isClassicalSolutionWith uniqExGame zero_lt_one hsol hμ]
  exact FiniteStateMFG.regret_nonneg_of_admissible uniqExGame zero_lt_one hadm'

/-- Limiting bang strategy `γ*` playing `u = 1` in state `0` and `u = 0` in state `1`. -/
@[nolint defsWithUnderscore]
def uniqExGammaStar : YoungStrategy 1 zero_lt_one uniqExU 2 :=
  detStrat (fun _ : Set.Icc (0 : ℝ) 1 ↦ ⟨1, zero_le_one, le_rfl⟩) measurable_const

private theorem tendsto_uOptReal_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ ↦ uOptReal k t) atTop (𝓝 (1 : ℝ)) := by
  have h_inv : Tendsto (fun k : ℕ ↦ 1 / (4 * (((k + 12 : ℕ) : ℝ) / 3 - 2) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 12)).atTop_div_const
        (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds) |>.const_mul_atTop (by norm_num))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h_inv)
  rw [uOptReal_eq_optU0 k ht, optU0, sub_sub_cancel_left, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hlow : (2 : ℝ) ≤ ((k + 12 : ℕ) : ℝ) / 3 - 2 := by
    have : (12 : ℝ) ≤ ((k + 12 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 12 k
    linarith
  have hsq : (((k + 12 : ℕ) : ℝ) / 3 - 2) ^ 2 ≤ (uniqExPhi k t 1 - uniqExPhi k t 0) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (uniqExPhi_gap_lower k ht) 2
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem tendsto_uniqExEta_uniqExGammaStar :
    Tendsto uniqExEta atTop (𝓝 uniqExGammaStar) := by
  rw [isEmbedding_youngStrategy_measure.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i; fin_cases i
  · change Tendsto (fun k ↦ (uniqExEta k).measure 0) atTop (𝓝 (uniqExGammaStar.measure 0))
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hint_map : ∀ {u : Set.Icc (0 : ℝ) 1 → uniqExU} (hu : Measurable u),
        ∫ p, f p ∂((detStrat u hu).measure 0 : Measure (Set.Icc (0 : ℝ) 1 × uniqExU)) =
          ∫ t : Set.Icc (0 : ℝ) 1, f (t, u t)
            ∂(timeProb 1 zero_lt_one : Measure (Set.Icc (0 : ℝ) 1)) := fun hu ↦ by
      simp only [detStrat, ProbabilityMeasure.toMeasure_map, ↓reduceIte]
      exact integral_map (measurable_id.prodMk hu).aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [show ∀ k : ℕ, ∫ p, f p ∂((uniqExEta k).measure 0 : Measure (Set.Icc (0 : ℝ) 1 ×
        uniqExU)) = ∫ t : Set.Icc (0 : ℝ) 1, f (t, ⟨uOptReal k t.1, uOptReal_mem k t.1⟩)
        ∂(timeProb 1 zero_lt_one : Measure (Set.Icc (0 : ℝ) 1)) from
      fun k ↦ hint_map (continuous_uOpt k).measurable,
      show ∫ p, f p ∂(uniqExGammaStar.measure 0 : Measure (Set.Icc (0 : ℝ) 1 × uniqExU)) =
        ∫ t : Set.Icc (0 : ℝ) 1, f (t, ⟨1, zero_le_one, le_rfl⟩)
          ∂(timeProb 1 zero_lt_one : Measure (Set.Icc (0 : ℝ) 1)) from hint_map measurable_const]
    have _ : IsProbabilityMeasure (timeProb 1 zero_lt_one : Measure (Set.Icc (0 : ℝ) 1)) :=
      (timeProb 1 zero_lt_one).prop
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun k ↦ (f.continuous.comp (continuous_id.prodMk (continuous_uOpt k))).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun t ↦ (f.continuous.tendsto (t, ⟨1, zero_le_one, le_rfl⟩)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.mpr (tendsto_uOptReal_one t.2))))
  · change Tendsto (fun k ↦ (uniqExEta k).measure 1) atTop (𝓝 (uniqExGammaStar.measure 1))
    exact tendsto_const_nhds

/-- `uniqExGammaStar` is a `uniqExMu0`-minimal regret solution of `uniqExGame`. -/
theorem uniqExGammaStar_mem_minimalRegretSolutionSet :
    uniqExGammaStar ∈
      uniqExGame.minimalRegretSolutionSet zero_lt_one uniqExM0 uniqExM0 uniqExMu0 := by
  rw [FiniteStateMFG.mem_minimalRegretSolutionSet_iff,
    FiniteStateMFG.isMinimalRegretSolution_iff]
  exact ⟨fun k ↦ ((k + 12 : ℕ) : ℝ), fun _ ↦ uniqExMConst, uniqExPhi, uniqExMu, uniqExEta,
    isBoundedOptimalControlTuple_uniqExEta,
    fun _ _ hab ↦ Nat.cast_lt.mpr (Nat.add_lt_add_right hab 12),
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 12), tendsto_uniqExEta_uniqExGammaStar⟩

/-- `uniqExGammaStar` is NOT a classical planning solution of `uniqExGame`. -/
theorem uniqExGammaStar_notMem_classicalSolutionSet :
    uniqExGammaStar ∉ uniqExGame.classicalSolutionSet zero_lt_one uniqExM0 uniqExM0 := by
  rw [FiniteStateMFG.mem_classicalSolutionSet_iff, FiniteStateMFG.isClassicalSolution_iff]
  rintro ⟨m, φ, _, _, _, hopt⟩
  have hker := detStrat_kernel_ae
    (fun _ : ℝ ↦ (⟨1, zero_le_one, le_rfl⟩ : uniqExU)) measurable_const
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioc (0 : ℝ) 1 ∧
      (uniqExGammaStar.kernel t 0 : Measure uniqExU) = Measure.dirac ⟨1, zero_le_one, le_rfl⟩ ∧
      uniqExGame.IsOptimalControl t (m t) (φ t) (uniqExGammaStar.kernel t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hker, hopt] with t ht hk ho
    exact ⟨ht, hk, ho⟩
  have _ : (ae (volume.restrict (Set.Ioc (0 : ℝ) 1))).NeBot := ae_neBot.2 fun h ↦ by
    have hu := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) h; simp [Real.volume_Ioc] at hu
  obtain ⟨t, ht_Ioc, hk0, hopt_t⟩ := hae.exists
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_Ioc.1.le, ht_Ioc.2⟩
  have h0 := (FiniteStateMFG.isOptimalControl_iff_forall _ _ _ _ _).mp hopt_t 0
  rw [uniqExGame.relaxedPayoff_apply_eq_integral ht_Icc (m t) (φ t) _ 0, hk0, integral_dirac] at h0
  have hpay_all (u : uniqExU) :
      (∑ j : Fin 2, uniqExGame.Q t (m t) u 0 j * φ t j) + uniqExGame.g t (m t) u 0 =
        pay0 (φ t 1 - φ t 0) u.1 - (m t).weights 0 := by
    simp only [uniqExGame_Q, uniqExGame_g, uniqExG_def, uniqExG0_def, uniqExG1_def, uniqExQ_def,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, pay0]; ring
  rw [hpay_all, show pay0 (φ t 1 - φ t 0) 1 - (m t).weights 0 =
    (φ t 1 - φ t 0) - (m t).weights 0 by simp [pay0]] at h0
  have h_upper (u' : uniqExU) : pay0 (φ t 1 - φ t 0) u'.1 ≤ φ t 1 - φ t 0 := by
    have hle := uniqExGame.purePayoff_le_hamiltonian ht_Icc (m t) (φ t) 0 u'
    rw [hpay_all, ← h0] at hle; linarith
  set a : ℝ := φ t 1 - φ t 0
  by_cases ha : a ≤ 0
  · have hle := h_upper ⟨0, le_rfl, zero_le_one⟩; simp [pay0] at hle; linarith
  · push Not at ha
    let s : ℝ := min (1 / 2) (1 / (2 * a))
    have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
    have hs_sq_le : s ^ 2 ≤ 1 / 4 := by have := min_le_left (1 / 2 : ℝ) (1 / (2 * a)); nlinarith
    have hle := h_upper ⟨1 - s ^ 2, ⟨by linarith, sub_le_self 1 (sq_nonneg s)⟩⟩
    have h_sa : s * a ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le).trans_eq (by field_simp [ha.ne'])
    simp only [pay0] at hle; rw [sub_sub_cancel, Real.sqrt_sq hs_pos.le] at hle; nlinarith

/-- Refutation of the Section 7 `Corollary` equality `μ₀-𝐌𝐑 = 𝐂` under `(U3)(i)`: even under
all standing and Section 7 hypotheses (`(C1)–(C4)`, `(U1)`, `(U2)` with continuous `g⁰, g¹`,
`(U3)(i)`, `IsStrictlyPositive μ₀`, and nonempty `𝐂`), `μ₀-𝐌𝐑 ≠ 𝐂` can occur because `𝐂` need not
be closed. -/
theorem not_corollary_MR_eq_C_under_U3i :
    ∃ (T : ℝ) (hT : 0 < T) (U : Type) (_ : MetricSpace U) (_ : CompactSpace U) (_ : Nonempty U)
      (_ : MeasurableSpace U) (_ : BorelSpace U) (d : ℕ) (_ : NeZero d)
      (G : FiniteStateMFG T U d) (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d))
      (g₀ : ℝ → U → Fin d → ℝ) (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ),
      G.IsReachable hT m₀ mT ∧ G.IsStateIndependentQ ∧ G.IsSeparablePayoff g₀ g₁ ∧
        Continuous (fun p : Set.Icc (0 : ℝ) T × U ↦ g₀ p.1.1 p.2) ∧
        Continuous (fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) ↦ g₁ p.1.1 p.2) ∧
        IsStrictLasryLionsMonotone T g₁ ∧ IsStrictlyPositive μ₀ ∧
        (G.classicalSolutionSet hT m₀ mT).Nonempty ∧
        G.minimalRegretSolutionSet hT m₀ mT μ₀ ≠ G.classicalSolutionSet hT m₀ mT := by
  refine ⟨1, zero_lt_one, uniqExU, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 2, inferInstance, uniqExGame, uniqExM0, uniqExM0, uniqExMu0, uniqExG0,
    uniqExG1, uniqExGame_isReachable, uniqExGame_isStateIndependentQ, uniqExGame_isSeparablePayoff,
    continuous_uniqExG0, continuous_uniqExG1, isStrictLasryLionsMonotone_uniqExG1,
    isStrictlyPositive_uniqExMu0, classicalSolutionSet_uniqExGame_nonempty, ?_⟩
  intro heq; have hmem := uniqExGammaStar_mem_minimalRegretSolutionSet; rw [heq] at hmem
  exact uniqExGammaStar_notMem_classicalSolutionSet hmem

end RegretRefutation

end

end Papers.arxiv_2204_08736
