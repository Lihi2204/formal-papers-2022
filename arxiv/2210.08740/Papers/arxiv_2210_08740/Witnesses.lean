module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Peter W. Glynn, "Risk-Sensitive
   Markov Decision Processes with Long-Run CVaR Criterion", arXiv:2210.08740 (v1),
   https://arxiv.org/abs/2210.08740v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08740.LocalOptimalityAndAlgorithm
public import Papers.arxiv_2210_08740.MeanCVaR
public import Papers.arxiv_2210_08740.CVaRMaximization

/-!
# Ergodic MDP Witnesses and Discrete-Quantile Counterexamples

Provides concrete ergodic finite MDP witnesses and compiling counterexamples for Li Xia and
Peter W. Glynn, *"Risk-Sensitive Markov Decision Processes with Long-Run CVaR Criterion"*
(`arXiv:2210.08740v1`):

- **Non-vacuity witness (`twoStateErgodicKernel`, `nonvacuity_witness_twoStateErgodic`)**:
  a strictly positive 2-state, 2-action ergodic MDP with $c(s, a) = s$ and $\alpha = 1/2$ where
  $d^*(s) \equiv 0$ satisfies $F^{d^*}(\mathrm{VaR}^{d^*}) = 3/4 > 1/2$, both Bellman local
  optimality equations, mixed-policy local optimality for $\mathrm{CVaR}$ and mean-$\mathrm{CVaR}$,
  and global optimality.
- **Occupancy-LP nonconvexity witness (`not_convexOn_occupancyPseudoCVaR`)**: concrete witness on
  `twoStateErgodicKernel` showing `occupancyPseudoCVaR` is not jointly convex in `(x, y)`
  (`CVaR_MDP_v16.tex:439-445`).
- **Time-marginal $\mathrm{VaR}$ oscillation counterexample (`varOscKernel`,
  `counterexample_eq_VaR1`)**: a strictly positive 2-state, 2-action ergodic MDP at
  $F^d(\mathrm{VaR}^d) = 1/2 = \alpha$ with $\nu = (1/4, 3/4)$ where $\mathrm{VaR}(C_{2k}^d) = 1$
  and $\mathrm{VaR}(C_{2k+1}^d) = 0$.
- **Discrete-quantile counterexamples (`counterexampleKernel`,
  `counterexample_lemma4_and_theorem5`, `counterexample_lemma4_deriv`, `counterexample_theorem6`,
  `counterexample_theorem6_strict_step`, `counterexample_meanCVaR_beta_pos`)**: a strictly positive
  3-state, 2-action ergodic MDP at $F^{d^*}(\mathrm{VaR}^{d^*}) = 1/2 = \alpha$ where $d^*$
  satisfies both Bellman local optimality equations and is a fixed point of Algorithm 1 (for both
  pure $\mathrm{CVaR}$ and mean-$\mathrm{CVaR}$ at $\beta = 1/4 > 0$), yet has negative right-hand
  mixed-policy derivative and fails local optimality.
-/

public section

namespace Papers.arxiv_2210_08740

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Topology

/-! ### 0. Internal Helpers for Explicit Finite Ergodic MDPs -/

private lemma matrix_pow_pos_of_pos {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {M : Matrix S S ℝ} (hpos : ∀ i j, 0 < M i j) :
    ∀ k : ℕ, 0 < k → ∀ i j, 0 < (M ^ k) i j
  | 0, hk, _, _ => absurd hk (lt_irrefl 0)
  | 1, _, i, j => by simpa using hpos i j
  | k + 2, _, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have h1 := matrix_pow_pos_of_pos hpos (k + 1) (Nat.succ_pos k) i s₀
    exact lt_of_lt_of_le (mul_pos h1 (hpos s₀ j)) (Finset.single_le_sum
      (fun w _ ↦ mul_nonneg
        (matrix_pow_pos_of_pos hpos (k + 1) (Nat.succ_pos k) i w).le (hpos w j).le)
      (Finset.mem_univ s₀))

private lemma isErgodicMDP_of_pos {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty S] [Nonempty A] {P : S → A → S → ℝ}
    (hpos : ∀ s a s', 0 < P s a s') (hsum : ∀ s a, ∑ s', P s a s' = 1) :
    IsErgodicMDP P := by
  rw [isErgodicMDP_iff]
  refine ⟨‹Nonempty S›, ‹Nonempty A›, isMDPTransitionKernel_iff.mpr
    fun a ↦ ⟨fun s s' ↦ (hpos s a s').le, fun s ↦ hsum s a⟩, fun d ↦ ?_⟩
  have hM_pos : ∀ i j,
      0 < mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) i j := fun i j ↦ by
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]; exact hpos i (d i) j
  refine ⟨(Matrix.isIrreducible_iff_exists_pow_pos fun i j ↦ (hM_pos i j).le).mpr
    fun i j ↦ ⟨1, one_pos, matrix_pow_pos_of_pos hM_pos 1 one_pos i j⟩, ?_⟩
  rw [Matrix.isAperiodic_iff]
  exact fun x ↦ ⟨1, fun k hk ↦ matrix_pow_pos_of_pos hM_pos k hk x x⟩

private lemma real_preimage_sum_dirac {I : Type*} [Fintype I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f : I → ℝ)
    (B : Set ℝ) [DecidablePred (· ∈ B)] :
    (Measure.sum fun i : I ↦ ENNReal.ofReal (w i) • Measure.dirac i).real (f ⁻¹' B) =
      ∑ i : I, if f i ∈ B then w i else 0 := by
  rw [Measure.real, Measure.sum_apply_of_countable, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
    by_cases hmem : f i ∈ B <;> simp [hmem, ENNReal.toReal_ofReal (hw i)]
  · intro i _; rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
    by_cases hmem : f i ∈ B <;> simp [hmem]

private lemma valueAtRisk_sum_dirac_eq {S A : Type*} [Fintype S] [Fintype A]
    (w : S × A → ℝ) (hw_nn : ∀ sa, 0 ≤ w sa) (hw_sum : ∑ sa, w sa = 1)
    (c : S → A → ℝ) {α x : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (∑ sa : S × A, if c sa.1 sa.2 < x then w sa else 0) < α)
    (hle : α ≤ ∑ sa : S × A, if c sa.1 sa.2 ≤ x then w sa else 0) :
    valueAtRisk
      (Measure.sum fun sa : S × A ↦ ENNReal.ofReal (w sa) • Measure.dirac (c sa.1 sa.2))
      α = x := by
  classical
  let _ : MeasurableSpace (S × A) := ⊤
  have _ : DiscreteMeasurableSpace (S × A) := ⟨fun _ ↦ trivial⟩
  let μSA : Measure (S × A) :=
    Measure.sum fun sa : S × A ↦ ENNReal.ofReal (w sa) • Measure.dirac sa
  have hμSA : IsProbabilityMeasure μSA := by
    refine ⟨?_⟩
    rw [Measure.sum_apply_of_countable, tsum_fintype]
    simp_rw [smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun sa _ ↦ hw_nn sa), hw_sum, ENNReal.ofReal_one]
  have hmeas : Measurable (fun sa : S × A ↦ c sa.1 sa.2) := measurable_of_finite _
  have hmap :
      (Measure.sum fun sa : S × A ↦ ENNReal.ofReal (w sa) • Measure.dirac (c sa.1 sa.2)) =
        μSA.map (fun sa : S × A ↦ c sa.1 sa.2) := by
    rw [Measure.map_sum hmeas.aemeasurable]; congr 1; funext sa
    rw [Measure.map_smul, Measure.map_dirac' hmeas sa]; exact hmeas.aemeasurable
  rw [valueAtRisk_apply, hmap,
    Measure.quantile_map_finite_eq_iff μSA (fun sa : S × A ↦ c sa.1 sa.2) hα]
  have h1 := real_preimage_sum_dirac w hw_nn (fun sa : S × A ↦ c sa.1 sa.2) (Set.Iio x)
  have h2 := real_preimage_sum_dirac w hw_nn (fun sa : S × A ↦ c sa.1 sa.2) (Set.Iic x)
  simp only [Set.mem_Iio, Set.mem_Iic] at h1 h2
  exact ⟨h1 ▸ hlt, h2 ▸ hle⟩

private lemma longRunVaR_eq_of_sum {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (c : S → A → ℝ) {α x : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hlt : (∑ sa : S × A, if c sa.1 sa.2 < x then policyStateActionOccupancy hPπ sa else 0) < α)
    (hle : α ≤ ∑ sa : S × A, if c sa.1 sa.2 ≤ x then policyStateActionOccupancy hPπ sa else 0) :
    longRunVaR c α hPπ = x := by
  rw [longRunVaR_def, steadyCostMeasure_def]
  exact valueAtRisk_sum_dirac_eq (policyStateActionOccupancy hPπ)
    (policyStateActionOccupancy_nonneg hπ hPπ) (sum_policyStateActionOccupancy hπ hPπ)
    c hα hlt hle

private lemma pseudoPotential_eq_of_isPolicyPoisson {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (y : ℝ) {g : S → ℝ}
    (hPoiss : IsPolicyPoisson P (pseudoCost c α y) (deterministicPolicyMatrix d)
      (pseudoCVaR c α hPd y) g)
    (hdot : policyStationary hPd ⬝ᵥ g = 0) :
    pseudoPotential c α hPd y = g := by
  rw [pseudoCVaR_eq_policyAverageCost] at hPoiss
  have h := eq_policyBias_add_dotProduct_of_isPolicyPoisson hPd hPoiss
  rw [hdot, zero_smul, add_zero] at h
  rw [pseudoPotential_def]
  exact h.symm

private lemma not_isLocalOptimal_of_mixed_lt {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (d d' : S → A)
    (obj : ∀ {π : Matrix S A ℝ}, (mdpPolicyTransitionMatrix P π).IsUnichain → ℝ)
    (hlt : ∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), 0 < δ →
      obj (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) <
        obj (hU.isUnichain_deterministic d)) :
    ¬ ∃ ε > 0, ∀ (d'' : S → A) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), δ ≤ ε →
      obj (hU.isUnichain_deterministic d) ≤
        obj (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d'' hδ)) := by
  rintro ⟨ε, hε, hloc⟩
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le, min_le_right _ _⟩
  exact absurd (hloc d' hδ_mem ((min_le_left _ _).trans (half_lt_self hε).le))
    (not_le_of_gt (hlt hδ_mem hδ_pos))

/-! ### 1. Two-State Ergodic MDP Non-Vacuity Witness -/

/-- Strictly positive 2-state, 2-action ergodic MDP transition kernel: action `0` transitions to
`(3/4, 1/4)` and action `1` transitions to `(1/4, 3/4)` from every state. -/
noncomputable def twoStateErgodicKernel (_s : Fin 2) (a : Fin 2) (s' : Fin 2) : ℝ :=
  if a = 0 then (if s' = 0 then 3 / 4 else 1 / 4) else (if s' = 0 then 1 / 4 else 3 / 4)

@[simp, grind =]
lemma twoStateErgodicKernel_apply (s a s' : Fin 2) :
    twoStateErgodicKernel s a s' =
      if a = 0 then (if s' = 0 then 3 / 4 else 1 / 4) else (if s' = 0 then 1 / 4 else 3 / 4) :=
  by rfl

/-- State-dependent cost $c(s, a) = s$ on `Fin 2 × Fin 2`. -/
def twoStateCost (s : Fin 2) (_a : Fin 2) : ℝ := (s.val : ℝ)

@[simp, grind =]
lemma twoStateCost_apply (s a : Fin 2) : twoStateCost s a = (s.val : ℝ) := by rfl

/-- `twoStateErgodicKernel` defines a finite ergodic MDP. -/
theorem isErgodicMDP_twoStateErgodicKernel : IsErgodicMDP twoStateErgodicKernel := by
  refine isErgodicMDP_of_pos (fun s a s' ↦ ?_) (fun s a ↦ ?_)
  · fin_cases a <;> fin_cases s' <;> simp only [twoStateErgodicKernel_apply] <;> norm_num
  · fin_cases a <;> simp only [Fin.sum_univ_two, twoStateErgodicKernel_apply] <;> norm_num

/-- Non-vacuity witness on `twoStateErgodicKernel`: at $\alpha = 1/2$, $d^*(s) \equiv 0$ satisfies
$F^{d^*}(\mathrm{VaR}^{d^*}) = 3/4 > 1/2$, both Bellman local optimality equations, mixed-policy
local optimality for $\mathrm{CVaR}$ and mean-$\mathrm{CVaR}$, and global optimality. -/
theorem nonvacuity_witness_twoStateErgodic :
    let dStar : Fin 2 → Fin 2 := fun _ ↦ 0
    let hE := isErgodicMDP_twoStateErgodicKernel
    let hPdStar := hE.isUnichainMDP.isUnichain_deterministic dStar
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
    longRunVaR twoStateCost (1 / 2) hPdStar = 0 ∧
    longRunCVaR twoStateCost (1 / 2) hPdStar = 1 / 2 ∧
    (1 / 2 : ℝ) <
      (steadyCostMeasure twoStateCost hPdStar).real
        (Set.Iic (longRunVaR twoStateCost (1 / 2) hPdStar)) ∧
    IsBellmanLocalOptimalCVaR twoStateCost (1 / 2) hPdStar ∧
    IsBellmanLocalOptimalCVaREq twoStateCost (1 / 2) hPdStar ∧
    IsLocalOptimalCVaR hE.isUnichainMDP twoStateCost (1 / 2) dStar ∧
    IsLocalOptimalMeanCVaR hE.isUnichainMDP twoStateCost (1 / 2) 1 dStar ∧
    IsLeast (randomizedLongRunCVaRSet hE.isUnichainMDP twoStateCost (1 / 2))
      (longRunCVaR twoStateCost (1 / 2) hPdStar) := by
  intro dStar hE hPdStar
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hstat_dStar :
      policyStationary hPdStar = fun s : Fin 2 ↦ if s = 0 then (3 / 4 : ℝ) else 1 / 4 := by
    refine (eq_policyStationary hPdStar ⟨fun s ↦ ?_, ?_⟩ ?_).symm
    · fin_cases s <;> norm_num
    · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte]; norm_num
    · ext s'; fin_cases s' <;>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          mdpPolicyTransitionMatrix_deterministicPolicyMatrix, twoStateErgodicKernel_apply,
          Fin.isValue, ↓reduceIte, dStar] <;> norm_num
  have hvar0 : longRunVaR twoStateCost (1 / 2) hPdStar = 0 := by
    refine longRunVaR_eq_of_sum twoStateCost hα
      (isStochasticMatrix_deterministicPolicyMatrix dStar) hPdStar ?_ ?_ <;>
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, policyStateActionOccupancy_apply,
        deterministicPolicyMatrix_apply, twoStateCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      dsimp only [dStar]; rw [hstat_dStar]; norm_num
  have hcdf0 :
      (steadyCostMeasure twoStateCost hPdStar).real
        (Set.Iic (longRunVaR twoStateCost (1 / 2) hPdStar)) = 3 / 4 := by
    rw [hvar0, steadyCostMeasure_real_Iic twoStateCost
      (isStochasticMatrix_deterministicPolicyMatrix dStar) hPdStar 0]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, policyStateActionOccupancy_apply,
      deterministicPolicyMatrix_apply, twoStateCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
    dsimp only [dStar]; rw [hstat_dStar]; norm_num
  have hcvar0 : longRunCVaR twoStateCost (1 / 2) hPdStar = 1 / 2 := by
    rw [longRunCVaR_eq_pseudoCVaR_longRunVaR twoStateCost hα
      (isStochasticMatrix_deterministicPolicyMatrix dStar) hPdStar, hvar0, pseudoCVaR_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, policyStateActionOccupancy_apply,
      deterministicPolicyMatrix_apply, pseudoCost_apply, twoStateCost_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one]
    dsimp only [dStar]; rw [hstat_dStar]; norm_num
  have hstat0_le : ∀ {π : Matrix (Fin 2) (Fin 2) ℝ} (hπ : IsStochasticMatrix π),
      policyStationary (hE.isUnichainMDP.isUnichain_stochastic hπ) 0 ≤ 3 / 4 := by
    intro π hπ
    let hPπ := hE.isUnichainMDP.isUnichain_stochastic hπ
    have hstat := congrFun (isStationaryMeasure_policyStationary hPπ) 0
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hstat
    have hrow (s : Fin 2) : mdpPolicyTransitionMatrix twoStateErgodicKernel π s 0 ≤ 3 / 4 := by
      rw [mdpPolicyTransitionMatrix_apply, Fin.sum_univ_two]
      simp only [twoStateErgodicKernel_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      have h1 := hπ.row_sum s; rw [Fin.sum_univ_two] at h1
      linarith [hπ.nonneg s 1]
    have hp := isProbDist_policyStationary hPπ
    have hsum1 := hp.sum_eq_one; rw [Fin.sum_univ_two] at hsum1
    linarith [mul_le_mul_of_nonneg_left (hrow 0) (hp.nonneg 0),
      mul_le_mul_of_nonneg_left (hrow 1) (hp.nonneg 1)]
  have hcvar_lb : ∀ {π : Matrix (Fin 2) (Fin 2) ℝ} (hπ : IsStochasticMatrix π),
      1 / 2 ≤ longRunCVaR twoStateCost (1 / 2) (hE.isUnichainMDP.isUnichain_stochastic hπ) := by
    intro π hπ
    let hPπ := hE.isUnichainMDP.isUnichain_stochastic hπ
    obtain ⟨s, a, hsa⟩ :=
      (mem_costRange_iff _ _).mp (longRunVaR_mem_costRange twoStateCost hα hπ hPπ)
    have hy_cases : longRunVaR twoStateCost (1 / 2) hPπ = 0 ∨
        longRunVaR twoStateCost (1 / 2) hPπ = 1 := by
      fin_cases s <;> simp only [twoStateCost_apply,
        Nat.cast_zero, Nat.cast_one] at hsa <;> [exact Or.inl hsa.symm; exact Or.inr hsa.symm]
    rw [longRunCVaR_eq_pseudoCVaR_longRunVaR twoStateCost hα hπ hPπ, pseudoCVaR_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, policyStateActionOccupancy_apply,
      pseudoCost_apply, twoStateCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, policyStationary_apply]
    have hr0 := hπ.row_sum 0; have hr1 := hπ.row_sum 1; rw [Fin.sum_univ_two] at hr0 hr1
    have hsum1 := (isProbDist_policyStationary hPπ).sum_eq_one
    have h0le := hstat0_le hπ
    rw [Fin.sum_univ_two] at hsum1
    simp only [policyStationary_apply] at hsum1 h0le
    rcases hy_cases with hy0 | hy1
    · rw [hy0]
      have h0 : hPπ.stationary 0 * π 0 0 * (0 + (1 - 1 / 2)⁻¹ * max (0 - 0) 0) +
          hPπ.stationary 0 * π 0 1 * (0 + (1 - 1 / 2)⁻¹ * max (0 - 0) 0) = 0 := by norm_num
      have h1 : hPπ.stationary 1 * π 1 0 * (0 + (1 - 1 / 2)⁻¹ * max (1 - 0) 0) +
          hPπ.stationary 1 * π 1 1 * (0 + (1 - 1 / 2)⁻¹ * max (1 - 0) 0) =
          2 * hPπ.stationary 1 * (π 1 0 + π 1 1) := by norm_num; ring
      rw [h0, h1, hr1]; linarith
    · rw [hy1]
      have h0 : hPπ.stationary 0 * π 0 0 * (1 + (1 - 1 / 2)⁻¹ * max (0 - 1) 0) +
          hPπ.stationary 0 * π 0 1 * (1 + (1 - 1 / 2)⁻¹ * max (0 - 1) 0) =
          hPπ.stationary 0 * (π 0 0 + π 0 1) := by norm_num; ring
      have h1 : hPπ.stationary 1 * π 1 0 * (1 + (1 - 1 / 2)⁻¹ * max (1 - 1) 0) +
          hPπ.stationary 1 * π 1 1 * (1 + (1 - 1 / 2)⁻¹ * max (1 - 1) 0) =
          hPπ.stationary 1 * (π 1 0 + π 1 1) := by norm_num; ring
      rw [h0, h1, hr0, hr1]; linarith
  have havg_lb : ∀ {π : Matrix (Fin 2) (Fin 2) ℝ} (hπ : IsStochasticMatrix π),
      1 / 4 ≤ policyAverageCost twoStateCost (hE.isUnichainMDP.isUnichain_stochastic hπ) := by
    intro π hπ
    let hPπ := hE.isUnichainMDP.isUnichain_stochastic hπ
    rw [policyAverageCost_def, Fin.sum_univ_two]
    simp only [mdpPolicyCost_apply, Fin.sum_univ_two, twoStateCost_apply, Fin.isValue, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, policyStationary_apply]
    have hr1 := hπ.row_sum 1; rw [Fin.sum_univ_two] at hr1
    have hsum1 := (isProbDist_policyStationary hPπ).sum_eq_one
    have h0le := hstat0_le hπ
    rw [Fin.sum_univ_two] at hsum1
    simp only [policyStationary_apply] at hsum1 h0le
    have h0 : hPπ.stationary 0 * (0 * π 0 0 + 0 * π 0 1) = 0 := by ring
    have h1 : hPπ.stationary 1 * (1 * π 1 0 + 1 * π 1 1) =
        hPπ.stationary 1 * (π 1 0 + π 1 1) := by ring
    rw [h0, h1, hr1]; linarith
  have hleast :
      IsLeast (randomizedLongRunCVaRSet hE.isUnichainMDP twoStateCost (1 / 2))
        (longRunCVaR twoStateCost (1 / 2) hPdStar) := by
    rw [randomizedLongRunCVaRSet_def]
    refine ⟨⟨deterministicPolicyMatrix dStar, isStochasticMatrix_deterministicPolicyMatrix dStar,
      rfl⟩, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    rw [hcvar0]; exact hcvar_lb hπ
  have hbell := isBellmanLocalOptimalCVaR_of_optimal hE twoStateCost hα fun d' ↦
    hleast.2 (by rw [randomizedLongRunCVaRSet_def]; exact
      ⟨deterministicPolicyMatrix d', isStochasticMatrix_deterministicPolicyMatrix d', rfl⟩)
  have hloc : IsLocalOptimalCVaR hE.isUnichainMDP twoStateCost (1 / 2) dStar := by
    rw [isLocalOptimalCVaR_def]
    exact ⟨1, zero_lt_one, fun d' {δ} hδ _ ↦
      hleast.2 (by rw [randomizedLongRunCVaRSet_def]; exact
        ⟨mixedPolicy dStar d' δ, isStochasticMatrix_mixedPolicy dStar d' hδ, rfl⟩)⟩
  have hmeanloc : IsLocalOptimalMeanCVaR hE.isUnichainMDP twoStateCost (1 / 2) 1 dStar := by
    rw [isLocalOptimalMeanCVaR_def]
    refine ⟨1, zero_lt_one, fun d' {δ} hδ _ ↦ ?_⟩
    rw [longRunMeanCVaR_def, longRunMeanCVaR_def, one_mul, one_mul, hcvar0]
    have havg0 : policyAverageCost twoStateCost hPdStar = 1 / 4 := by
      rw [policyAverageCost_deterministic, Fin.sum_univ_two]
      simp only [twoStateCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      rw [hstat_dStar]; norm_num
    rw [havg0]
    linarith [hcvar_lb (isStochasticMatrix_mixedPolicy dStar d' hδ),
      havg_lb (isStochasticMatrix_mixedPolicy dStar d' hδ)]
  refine ⟨hα, hvar0, hcvar0, ?_, hbell.1, hbell.2, hloc, hmeanloc, hleast⟩
  rw [hcdf0]; norm_num

/-- Nonconvexity witness (`CVaR_MDP_v16.tex:439-445`): on `twoStateErgodicKernel` with
`twoStateCost` and $\alpha = 1/2$, the bilinear occupancy-LP objective
$(x, y) \mapsto \mathrm{occupancyPseudoCVaR}\, c\, (1/2)\, x\, y$ is not jointly convex on
$\mathbb{X} \times \mathbb{R}$, as witnessed by the deterministic occupancies $x_1$ (for
$d_0 \equiv 0$) at $y_1 = 0$ and $x_2$ (for $d_1 \equiv 1$) at $y_2 = 1$ with midpoint
$\frac{1}{2}(x_1, 0) + \frac{1}{2}(x_2, 1)$ having objective $1 > \frac{3}{4} =
\frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot 1$. -/
theorem not_convexOn_occupancyPseudoCVaR :
    ¬ ConvexOn ℝ ((occupancyFeasibleSet twoStateErgodicKernel) ×ˢ Set.univ)
      (fun p ↦ occupancyPseudoCVaR twoStateCost (1 / 2) p.1 p.2) := by
  intro hconv
  let hE := isErgodicMDP_twoStateErgodicKernel
  let d₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let d₁ : Fin 2 → Fin 2 := fun _ ↦ 1
  let hPd₀ := hE.isUnichainMDP.isUnichain_deterministic d₀
  let hPd₁ := hE.isUnichainMDP.isUnichain_deterministic d₁
  let x₁ : Fin 2 × Fin 2 → ℝ := policyStateActionOccupancy hPd₀
  let x₂ : Fin 2 × Fin 2 → ℝ := policyStateActionOccupancy hPd₁
  have hstat₀ :
      policyStationary hPd₀ = fun s : Fin 2 ↦ if s = 0 then (3 / 4 : ℝ) else 1 / 4 := by
    refine (eq_policyStationary hPd₀ ⟨fun s ↦ ?_, ?_⟩ ?_).symm
    · fin_cases s <;> norm_num
    · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte]; norm_num
    · ext s'; fin_cases s' <;>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          mdpPolicyTransitionMatrix_deterministicPolicyMatrix, twoStateErgodicKernel_apply,
          Fin.isValue, ↓reduceIte, d₀] <;> norm_num
  have hstat₁ :
      policyStationary hPd₁ = fun s : Fin 2 ↦ if s = 0 then (1 / 4 : ℝ) else 3 / 4 := by
    refine (eq_policyStationary hPd₁ ⟨fun s ↦ ?_, ?_⟩ ?_).symm
    · fin_cases s <;> norm_num
    · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte]; norm_num
    · ext s'; fin_cases s' <;>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          mdpPolicyTransitionMatrix_deterministicPolicyMatrix, twoStateErgodicKernel_apply,
          Fin.isValue, one_ne_zero, ↓reduceIte, d₁] <;> norm_num
  have hx₁ : x₁ ∈ occupancyFeasibleSet twoStateErgodicKernel :=
    (mem_occupancyFeasibleSet_iff _ _).mpr
      (isPrimalFeasible_policyStateActionOccupancy hE.isMDPTransitionKernel
        (isStochasticMatrix_deterministicPolicyMatrix d₀) hPd₀)
  have hx₂ : x₂ ∈ occupancyFeasibleSet twoStateErgodicKernel :=
    (mem_occupancyFeasibleSet_iff _ _).mpr
      (isPrimalFeasible_policyStateActionOccupancy hE.isMDPTransitionKernel
        (isStochasticMatrix_deterministicPolicyMatrix d₁) hPd₁)
  have hp₁ : (x₁, (0 : ℝ)) ∈ (occupancyFeasibleSet twoStateErgodicKernel) ×ˢ Set.univ :=
    ⟨hx₁, Set.mem_univ _⟩
  have hp₂ : (x₂, (1 : ℝ)) ∈ (occupancyFeasibleSet twoStateErgodicKernel) ×ˢ Set.univ :=
    ⟨hx₂, Set.mem_univ _⟩
  have hj := hconv.2 hp₁ hp₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hf₁ : occupancyPseudoCVaR twoStateCost (1 / 2) x₁ 0 = 1 / 2 := by
    rw [occupancyPseudoCVaR_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, policyStateActionOccupancy_apply,
      deterministicPolicyMatrix_apply, twoStateCost_apply, x₁, d₀, Fin.isValue, ↓reduceIte,
      Fin.val_zero, Fin.val_one]
    rw [hstat₀]; norm_num
  have hf₂ : occupancyPseudoCVaR twoStateCost (1 / 2) x₂ 1 = 1 := by
    rw [occupancyPseudoCVaR_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, policyStateActionOccupancy_apply,
      deterministicPolicyMatrix_apply, twoStateCost_apply, x₂, d₁, Fin.isValue, ↓reduceIte,
      Fin.val_zero, Fin.val_one]
    rw [hstat₁]; norm_num
  have hf_mid :
      occupancyPseudoCVaR twoStateCost (1 / 2)
        ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ((1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • 1) = 1 := by
    rw [occupancyPseudoCVaR_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      policyStateActionOccupancy_apply, deterministicPolicyMatrix_apply, twoStateCost_apply,
      x₁, x₂, d₀, d₁, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Fin.val_zero, Fin.val_one]
    rw [hstat₀, hstat₁]; norm_num
  dsimp only at hj
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hj
  rw [hf₁, hf₂, hf_mid] at hj
  simp only [smul_eq_mul] at hj
  linarith

/-- Discrete-atom witness for the informal conditional-expectation definition at
`CVaR_MDP_v16.tex:305-308`: on `twoStateErgodicKernel` with `twoStateCost`, $d^* \equiv 0$, and
$\alpha = 1/2$, the steady-state cost law has an atom at $\mathrm{VaR} = 0$
($F^{d^*}(0) = 3/4 > 1/2$), so the naive conditional expectation $\mathbb{E}[C \mid C \ge
\mathrm{VaR}]$ equals $1/4$, whereas Rockafellar–Uryasev `longRunCVaR` (`expectedShortfall`)
equals $1/2 = \widetilde{\mathrm{CVaR}}^{d^*}(\mathrm{VaR}^{d^*})$, matching Eq. (6)
(`CVaR_MDP_v16.tex:365-367`) and Lemma 1 (`CVaR_MDP_v16.tex:389-397`). -/
theorem counterexample_conditionalExpectation_eq_CVaR3 :
    let dStar : Fin 2 → Fin 2 := fun _ ↦ 0
    let hE := isErgodicMDP_twoStateErgodicKernel
    let hPdStar := hE.isUnichainMDP.isUnichain_deterministic dStar
    let μ := steadyCostMeasure twoStateCost hPdStar
    let v := longRunVaR twoStateCost (1 / 2) hPdStar
    v = 0 ∧
    (∫ x in Set.Ici v, x ∂μ) / μ.real (Set.Ici v) = 1 / 4 ∧
    longRunCVaR twoStateCost (1 / 2) hPdStar = 1 / 2 ∧
    pseudoCVaR twoStateCost (1 / 2) hPdStar v = 1 / 2 ∧
    (∫ x in Set.Ici v, x ∂μ) / μ.real (Set.Ici v) ≠
      longRunCVaR twoStateCost (1 / 2) hPdStar := by
  intro dStar hE hPdStar μ v
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hπ : IsStochasticMatrix (deterministicPolicyMatrix dStar) :=
    isStochasticMatrix_deterministicPolicyMatrix dStar
  have : IsProbabilityMeasure μ := isProbabilityMeasure_steadyCostMeasure twoStateCost hπ hPdStar
  obtain ⟨_, hvar, hcvar, _, _, _, _, _, _⟩ := nonvacuity_witness_twoStateErgodic
  have hv0 : v = 0 := hvar
  have hreal1 : μ.real (Set.Ici v) = 1 := by
    rw [hv0, steadyCostMeasure_real_eq_sum twoStateCost hπ hPdStar (Set.Ici 0)]
    have hsum_all :
        (∑ sa : Fin 2 × Fin 2,
          if twoStateCost sa.1 sa.2 ∈ Set.Ici (0 : ℝ) then
            policyStateActionOccupancy hPdStar sa
          else 0) = ∑ sa : Fin 2 × Fin 2, policyStateActionOccupancy hPdStar sa := by
      refine Finset.sum_congr rfl fun sa _ ↦ ?_
      simp only [twoStateCost_apply, Set.mem_Ici, Nat.cast_nonneg, ↓reduceIte]
    rw [hsum_all, sum_policyStateActionOccupancy hπ hPdStar]
  have hmeas_ici : μ (Set.Ici v) = 1 := by
    have hne : μ (Set.Ici v) ≠ ⊤ := measure_ne_top μ _
    have htoReal : (μ (Set.Ici v)).toReal = 1 := hreal1
    rw [← ENNReal.ofReal_toReal hne, htoReal, ENNReal.ofReal_one]
  have hcompl_zero : μ (Set.Ici v)ᶜ = 0 := by
    rw [measure_compl measurableSet_Ici (measure_ne_top μ _), measure_univ, hmeas_ici, tsub_self]
  have hae_univ : (Set.Ici v : Set ℝ) =ᵐ[μ] Set.univ := ae_eq_univ.mpr hcompl_zero
  have hstat :
      policyStationary hPdStar = fun s : Fin 2 ↦ if s = 0 then (3 / 4 : ℝ) else 1 / 4 := by
    refine (eq_policyStationary hPdStar ⟨fun s ↦ ?_, ?_⟩ ?_).symm
    · fin_cases s <;> norm_num
    · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte]; norm_num
    · ext s'; fin_cases s' <;>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          mdpPolicyTransitionMatrix_deterministicPolicyMatrix, twoStateErgodicKernel_apply,
          Fin.isValue, ↓reduceIte, dStar] <;> norm_num
  have hint : ∫ x in Set.Ici v, x ∂μ = 1 / 4 := by
    rw [setIntegral_congr_set hae_univ, setIntegral_univ,
      integral_id_steadyCostMeasure_eq_policyAverageCost twoStateCost hπ hPdStar,
      policyAverageCost_deterministic, Fin.sum_univ_two]
    simp only [twoStateCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
    rw [hstat]; norm_num
  have hpseudo : pseudoCVaR twoStateCost (1 / 2) hPdStar v = 1 / 2 := by
    rw [← longRunCVaR_eq_pseudoCVaR_longRunVaR twoStateCost hα hπ hPdStar, hcvar]
  refine ⟨hv0, ?_, hcvar, hpseudo, ?_⟩
  · rw [hint, hreal1, div_one]
  · rw [hint, hreal1, div_one, hcvar]; norm_num

/-! ### 2. Time-Marginal VaR Oscillation Counterexample -/

/-- Strictly positive 2-state, 2-action ergodic MDP kernel with transition probabilities `1/3` on
the diagonal and `2/3` off the diagonal. -/
noncomputable def varOscKernel (s : Fin 2) (_a : Fin 2) (s' : Fin 2) : ℝ :=
  if s = s' then 1 / 3 else 2 / 3

@[simp, grind =]
lemma varOscKernel_apply (s a s' : Fin 2) :
    varOscKernel s a s' = if s = s' then 1 / 3 else 2 / 3 :=
  by rfl

/-- State-dependent cost $c(s, a) = s$ on `Fin 2 × Fin 2`. -/
def varOscCost (s : Fin 2) (_a : Fin 2) : ℝ := (s.val : ℝ)

@[simp, grind =]
lemma varOscCost_apply (s a : Fin 2) : varOscCost s a = (s.val : ℝ) := by rfl

/-- Strictly positive initial state distribution $\nu = (1/4, 3/4)$ on `Fin 2`. -/
noncomputable def varOscInit (s : Fin 2) : ℝ := if s = 0 then 1 / 4 else 3 / 4

@[simp, grind =]
lemma varOscInit_apply (s : Fin 2) : varOscInit s = if s = 0 then 1 / 4 else 3 / 4 := by rfl

/-- `varOscKernel` defines a finite ergodic MDP. -/
theorem isErgodicMDP_varOscKernel : IsErgodicMDP varOscKernel := by
  refine isErgodicMDP_of_pos (fun s a s' ↦ ?_) (fun s a ↦ ?_)
  · fin_cases s <;> fin_cases s' <;> simp only [varOscKernel_apply] <;> norm_num
  · fin_cases s <;> simp only [Fin.sum_univ_two, varOscKernel_apply] <;> norm_num

private lemma varOsc_vecMul_pow (t : ℕ) :
    let π := deterministicPolicyMatrix (fun _ : Fin 2 ↦ (0 : Fin 2))
    (varOscInit ᵥ* (mdpPolicyTransitionMatrix varOscKernel π) ^ t) 0 =
      1 / 2 - (1 / 4 : ℝ) * (-1 / 3 : ℝ) ^ t ∧
    (varOscInit ᵥ* (mdpPolicyTransitionMatrix varOscKernel π) ^ t) 1 =
      1 / 2 + (1 / 4 : ℝ) * (-1 / 3 : ℝ) ^ t := by
  induction t with
  | zero =>
    simp only [pow_zero, Matrix.vecMul_one, varOscInit_apply, Fin.isValue, ↓reduceIte]
    norm_num
  | succ n ih =>
    dsimp only at ih ⊢
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at ih ⊢
    simp only [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, varOscKernel_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    rw [ih.1, ih.2]
    constructor <;> ring

/-- Counterexample to unguarded Eq. (2) (`CVaR_MDP_v16.tex:327-329`): on `varOscKernel`,
$\mathrm{VaR}^d = 0$ and $F^d(\mathrm{VaR}^d) = 1/2 = \alpha$, while $\mathrm{VaR}(C_{2k}^d) = 1$
and $\mathrm{VaR}(C_{2k+1}^d) = 0$ for all $k \in \mathbb{N}$, so $\mathrm{VaR}(C_t^d)$ diverges.
-/
theorem counterexample_eq_VaR1 :
    let d : Fin 2 → Fin 2 := fun _ ↦ 0
    let π := deterministicPolicyMatrix d
    let hE := isErgodicMDP_varOscKernel
    let hPπ := hE.isUnichainMDP.isUnichain_stochastic
      (isStochasticMatrix_deterministicPolicyMatrix d)
    (IsProbDist varOscInit ∧ ∀ s : Fin 2, 0 < varOscInit s) ∧
    longRunVaR varOscCost (1 / 2) hPπ = 0 ∧
    (steadyCostMeasure varOscCost hPπ).real
      (Set.Iic (longRunVaR varOscCost (1 / 2) hPπ)) = 1 / 2 ∧
    (∀ k : ℕ,
      valueAtRisk (timeMarginalCostMeasure varOscKernel varOscCost varOscInit π (2 * k))
        (1 / 2) = 1) ∧
    (∀ k : ℕ,
      valueAtRisk (timeMarginalCostMeasure varOscKernel varOscCost varOscInit π (2 * k + 1))
        (1 / 2) = 0) ∧
    (¬ ∃ L : ℝ, Tendsto
      (fun t : ℕ ↦ valueAtRisk (timeMarginalCostMeasure varOscKernel varOscCost varOscInit π t)
        (1 / 2))
      atTop (𝓝 L)) ∧
    ¬ Tendsto
      (fun t : ℕ ↦ valueAtRisk (timeMarginalCostMeasure varOscKernel varOscCost varOscInit π t)
        (1 / 2))
      atTop (𝓝 (longRunVaR varOscCost (1 / 2) hPπ)) := by
  intro d π hE hPπ
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinit : IsProbDist varOscInit ∧ ∀ s : Fin 2, 0 < varOscInit s := by
    refine ⟨⟨fun s ↦ ?_, ?_⟩, fun s ↦ ?_⟩
    · fin_cases s <;> simp only [varOscInit_apply] <;> norm_num
    · simp only [Fin.sum_univ_two, varOscInit_apply, Fin.isValue, ↓reduceIte]; norm_num
    · fin_cases s <;> simp only [varOscInit_apply] <;> norm_num
  have hstat : policyStationary hPπ = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    refine (eq_policyStationary hPπ
      ⟨fun _ ↦ by norm_num, by simp only [Fin.sum_univ_two]; norm_num⟩ ?_).symm
    ext s'; fin_cases s' <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        mdpPolicyTransitionMatrix_deterministicPolicyMatrix, varOscKernel_apply, Fin.isValue,
        d] <;> norm_num
  have hvar0 : longRunVaR varOscCost (1 / 2) hPπ = 0 := by
    refine longRunVaR_eq_of_sum varOscCost hα
      (isStochasticMatrix_deterministicPolicyMatrix d) hPπ ?_ ?_ <;>
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, policyStateActionOccupancy_apply,
        deterministicPolicyMatrix_apply, varOscCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      dsimp only [d]; rw [hstat]; norm_num
  have hcdf0 :
      (steadyCostMeasure varOscCost hPπ).real
        (Set.Iic (longRunVaR varOscCost (1 / 2) hPπ)) = 1 / 2 := by
    rw [hvar0, steadyCostMeasure_real_Iic varOscCost
      (isStochasticMatrix_deterministicPolicyMatrix d) hPπ 0]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, policyStateActionOccupancy_apply,
      deterministicPolicyMatrix_apply, varOscCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
    dsimp only [d]; rw [hstat]; norm_num
  have hπ_eq : π = deterministicPolicyMatrix fun _ : Fin 2 ↦ (0 : Fin 2) := rfl
  have heven : ∀ k : ℕ,
      valueAtRisk (timeMarginalCostMeasure varOscKernel varOscCost varOscInit π (2 * k))
        (1 / 2) = 1 := by
    intro k
    have hpow := varOsc_vecMul_pow (2 * k)
    dsimp only at hpow
    have hpow_pos : (0 : ℝ) < (-1 / 3 : ℝ) ^ (2 * k) := by
      rw [pow_mul]; exact pow_pos (by norm_num) k
    have hle1 : (-1 / 3 : ℝ) ^ (2 * k) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [hπ_eq, timeMarginalCostMeasure_def]
    refine valueAtRisk_sum_dirac_eq _ (fun sa ↦ ?_) ?_ varOscCost hα ?_ ?_
    · rcases sa with ⟨s, a⟩
      rw [timeMarginalStateAction_apply]
      refine mul_nonneg ?_ ((isStochasticMatrix_deterministicPolicyMatrix _).nonneg s a)
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> linarith [hpow.1, hpow.2]
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, timeMarginalStateAction_apply,
        deterministicPolicyMatrix_apply, Fin.isValue, ↓reduceIte,
        zero_ne_one, mul_one, mul_zero, add_zero]
      linarith [hpow.1, hpow.2]
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, timeMarginalStateAction_apply,
        deterministicPolicyMatrix_apply, varOscCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      norm_num; linarith [hpow.1]
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, timeMarginalStateAction_apply,
        deterministicPolicyMatrix_apply, varOscCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      norm_num; linarith [hpow.1, hpow.2]
  have hodd : ∀ k : ℕ,
      valueAtRisk (timeMarginalCostMeasure varOscKernel varOscCost varOscInit π (2 * k + 1))
        (1 / 2) = 0 := by
    intro k
    have hpow := varOsc_vecMul_pow (2 * k + 1)
    dsimp only at hpow
    have hpow_neg : (-1 / 3 : ℝ) ^ (2 * k + 1) < 0 := by
      rw [pow_succ, pow_mul]; exact mul_neg_of_pos_of_neg (pow_pos (by norm_num) k) (by norm_num)
    have hge1 : (-1 : ℝ) ≤ (-1 / 3 : ℝ) ^ (2 * k + 1) := by
      rw [pow_succ, pow_mul]
      have h1 : (0 : ℝ) ≤ (1 / 9 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have h2 : (1 / 9 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    rw [hπ_eq, timeMarginalCostMeasure_def]
    refine valueAtRisk_sum_dirac_eq _ (fun sa ↦ ?_) ?_ varOscCost hα ?_ ?_
    · rcases sa with ⟨s, a⟩
      rw [timeMarginalStateAction_apply]
      refine mul_nonneg ?_ ((isStochasticMatrix_deterministicPolicyMatrix _).nonneg s a)
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> linarith [hpow.1, hpow.2]
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, timeMarginalStateAction_apply,
        deterministicPolicyMatrix_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
        mul_one, mul_zero, add_zero]
      linarith [hpow.1, hpow.2]
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, timeMarginalStateAction_apply,
        deterministicPolicyMatrix_apply, varOscCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      norm_num
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, timeMarginalStateAction_apply,
        deterministicPolicyMatrix_apply, varOscCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      norm_num; linarith [hpow.1]
  have hno_lim : ¬ ∃ L : ℝ, Tendsto
      (fun t : ℕ ↦ valueAtRisk (timeMarginalCostMeasure varOscKernel varOscCost varOscInit π t)
        (1 / 2))
      atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have ht1 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have ht0 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have h1 := (hL.comp ht1).congr fun k ↦ heven k
    have h0 := (hL.comp ht0).congr fun k ↦ hodd k
    have h10 : (1 : ℝ) = 0 :=
      (tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 : ℝ)))).symm.trans
        (tendsto_nhds_unique h0 (tendsto_const_nhds (x := (0 : ℝ))))
    norm_num at h10
  exact ⟨hinit, hvar0, hcdf0, heven, hodd, hno_lim, fun hlim ↦ hno_lim ⟨_, hlim⟩⟩

/-! ### 3. Three-State Counterexample for Lemma 4, Theorem 4, and Theorem 5 -/

/-- Strictly positive 3-state, 2-action ergodic MDP kernel: transition probabilities are
`(1/8, 3/4, 1/8)` at `(0, 1)` and `(1/2, 1/4, 1/4)` at all other state-action pairs. -/
noncomputable def counterexampleKernel (s : Fin 3) (a : Fin 2) (s' : Fin 3) : ℝ :=
  if s = 0 ∧ a = 1 then
    (if s' = 0 then 1 / 8 else if s' = 1 then 3 / 4 else 1 / 8)
  else
    (if s' = 0 then 1 / 2 else if s' = 1 then 1 / 4 else 1 / 4)

@[simp, grind =]
lemma counterexampleKernel_apply (s : Fin 3) (a : Fin 2) (s' : Fin 3) :
    counterexampleKernel s a s' =
      if s = 0 ∧ a = 1 then
        (if s' = 0 then 1 / 8 else if s' = 1 then 3 / 4 else 1 / 8)
      else
        (if s' = 0 then 1 / 2 else if s' = 1 then 1 / 4 else 1 / 4) :=
  by rfl

/-- State-dependent cost $c(s, a) = s$ on `Fin 3 × Fin 2`. -/
def counterexampleCost (s : Fin 3) (_a : Fin 2) : ℝ := (s.val : ℝ)

@[simp, grind =]
lemma counterexampleCost_apply (s : Fin 3) (a : Fin 2) :
    counterexampleCost s a = (s.val : ℝ) :=
  by rfl

/-- Stationary policy $d^*(s) \equiv 0$ on `Fin 3`. -/
def counterexampleDStar (_s : Fin 3) : Fin 2 := 0

@[simp, grind =]
lemma counterexampleDStar_apply (s : Fin 3) : counterexampleDStar s = 0 := by rfl

/-- Perturbation policy $d'(0) = 1$, $d'(1) = d'(2) = 0$ on `Fin 3`. -/
def counterexampleDPrime (s : Fin 3) : Fin 2 := if s = 0 then 1 else 0

@[simp, grind =]
lemma counterexampleDPrime_apply (s : Fin 3) :
    counterexampleDPrime s = if s = 0 then 1 else 0 :=
  by rfl

/-- `counterexampleKernel` defines a finite ergodic MDP. -/
theorem isErgodicMDP_counterexampleKernel : IsErgodicMDP counterexampleKernel := by
  refine isErgodicMDP_of_pos (fun s a s' ↦ ?_) (fun s a ↦ ?_)
  · fin_cases s <;> fin_cases a <;> fin_cases s' <;>
      simp only [counterexampleKernel_apply] <;> norm_num
  · fin_cases s <;> fin_cases a <;>
      simp only [Fin.sum_univ_three, counterexampleKernel_apply] <;> norm_num

private lemma counterexample_stationary_mixed {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    let hPδ := isErgodicMDP_counterexampleKernel.isUnichainMDP.isUnichain_stochastic
      (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ)
    policyStationary hPδ = fun s : Fin 3 ↦
      if s = 0 then 4 / (8 + 3 * δ)
      else if s = 1 then (8 + 11 * δ) / (4 * (8 + 3 * δ))
      else (8 + δ) / (4 * (8 + 3 * δ)) := by
  intro hPδ
  obtain ⟨hδ0, _⟩ := hδ
  have hden : 0 < 8 + 3 * δ := by linarith
  refine (eq_policyStationary hPδ ⟨fun s ↦ ?_, ?_⟩ ?_).symm
  · fin_cases s <;> dsimp only <;> positivity
  · simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte]
    norm_num; field_simp; ring
  · ext s'; fin_cases s' <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, mdpPolicyTransitionMatrix_apply,
        Fin.sum_univ_two, mixedPolicy_apply, deterministicPolicyMatrix_apply,
        counterexampleKernel_apply, counterexampleDStar_apply, counterexampleDPrime_apply,
        Fin.isValue, ↓reduceIte] <;>
      norm_num <;> field_simp <;> ring

private lemma counterexample_stationary_of_zero {d : Fin 3 → Fin 2} (hd0 : d 0 = 0) :
    let hPd := isErgodicMDP_counterexampleKernel.isUnichainMDP.isUnichain_deterministic d
    policyStationary hPd = fun s : Fin 3 ↦ if s = 0 then (1 / 2 : ℝ) else 1 / 4 := by
  intro hPd
  refine (eq_policyStationary hPd ⟨fun s ↦ ?_, ?_⟩ ?_).symm
  · fin_cases s <;> norm_num
  · simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte]; norm_num
  · ext s'; fin_cases s' <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        mdpPolicyTransitionMatrix_deterministicPolicyMatrix, counterexampleKernel_apply,
        hd0, Fin.isValue, ↓reduceIte, one_ne_zero, false_and] <;> norm_num

private lemma counterexample_mixed_var_cvar {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hδ_pos : 0 < δ) :
    let hPδ := isErgodicMDP_counterexampleKernel.isUnichainMDP.isUnichain_stochastic
      (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ)
    longRunVaR counterexampleCost (1 / 2) hPδ = 1 ∧
    longRunCVaR counterexampleCost (1 / 2) hPδ = (24 + 7 * δ) / (2 * (8 + 3 * δ)) := by
  intro hPδ
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hπδ := isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ
  have hstat := counterexample_stationary_mixed hδ
  dsimp only at hstat
  have hden : 0 < 8 + 3 * δ := by linarith [hδ.1]
  have hvar : longRunVaR counterexampleCost (1 / 2) hPδ = 1 := by
    refine longRunVaR_eq_of_sum counterexampleCost hα hπδ hPδ ?_ ?_
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        policyStateActionOccupancy_apply, mixedPolicy_apply, deterministicPolicyMatrix_apply,
        counterexampleCost_apply, counterexampleDStar_apply, counterexampleDPrime_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hstat]; norm_num
      rw [show 4 / (8 + 3 * δ) * (1 - δ) + 4 / (8 + 3 * δ) * δ = 4 / (8 + 3 * δ) by ring,
        div_lt_div_iff₀ hden two_pos]
      linarith
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        policyStateActionOccupancy_apply, mixedPolicy_apply, deterministicPolicyMatrix_apply,
        counterexampleCost_apply, counterexampleDStar_apply, counterexampleDPrime_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hstat]; norm_num
      rw [show 4 / (8 + 3 * δ) * (1 - δ) + 4 / (8 + 3 * δ) * δ +
          (8 + 11 * δ) / (4 * (8 + 3 * δ)) = (24 + 11 * δ) / (4 * (8 + 3 * δ)) by
          field_simp; ring,
        div_le_div_iff₀ two_pos (by positivity)]
      linarith
  refine ⟨hvar, ?_⟩
  rw [longRunCVaR_eq_pseudoCVaR_longRunVaR counterexampleCost hα hπδ hPδ, hvar, pseudoCVaR_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    policyStateActionOccupancy_apply, mixedPolicy_apply, deterministicPolicyMatrix_apply,
    pseudoCost_apply, counterexampleCost_apply, counterexampleDStar_apply,
    counterexampleDPrime_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hstat]; norm_num; field_simp; ring

private lemma counterexample_zero_var_cdf_cvar :
    let hPdStar :=
      isErgodicMDP_counterexampleKernel.isUnichainMDP.isUnichain_deterministic counterexampleDStar
    longRunVaR counterexampleCost (1 / 2) hPdStar = 0 ∧
    (steadyCostMeasure counterexampleCost hPdStar).real (Set.Iic 0) = 1 / 2 ∧
    longRunCVaR counterexampleCost (1 / 2) hPdStar = 3 / 2 ∧
    pseudoPotential counterexampleCost (1 / 2) hPdStar 0 =
      fun s : Fin 3 ↦ (2 : ℝ) * (s.val : ℝ) - 3 / 2 := by
  intro hPdStar
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hπ0 := isStochasticMatrix_deterministicPolicyMatrix counterexampleDStar
  have hstat := counterexample_stationary_of_zero (d := counterexampleDStar) rfl
  dsimp only at hstat
  have hvar : longRunVaR counterexampleCost (1 / 2) hPdStar = 0 := by
    refine longRunVaR_eq_of_sum counterexampleCost hα hπ0 hPdStar ?_ ?_ <;>
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        policyStateActionOccupancy_apply, deterministicPolicyMatrix_apply, counterexampleCost_apply,
        counterexampleDStar_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hstat]; norm_num
  have hcdf : (steadyCostMeasure counterexampleCost hPdStar).real (Set.Iic 0) = 1 / 2 := by
    rw [steadyCostMeasure_real_Iic counterexampleCost hπ0 hPdStar 0]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      policyStateActionOccupancy_apply, deterministicPolicyMatrix_apply, counterexampleCost_apply,
      counterexampleDStar_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hstat]; norm_num
  have hcvar : longRunCVaR counterexampleCost (1 / 2) hPdStar = 3 / 2 := by
    rw [longRunCVaR_eq_pseudoCVaR_longRunVaR counterexampleCost hα hπ0 hPdStar, hvar,
      pseudoCVaR_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      policyStateActionOccupancy_apply, deterministicPolicyMatrix_apply, pseudoCost_apply,
      counterexampleCost_apply, counterexampleDStar_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two]
    rw [hstat]; norm_num
  have hpseudo : pseudoCVaR counterexampleCost (1 / 2) hPdStar 0 = 3 / 2 := by
    rw [← hvar, ← longRunCVaR_eq_pseudoCVaR_longRunVaR counterexampleCost hα hπ0 hPdStar, hcvar]
  have hpot : pseudoPotential counterexampleCost (1 / 2) hPdStar 0 =
      fun s : Fin 3 ↦ (2 : ℝ) * (s.val : ℝ) - 3 / 2 := by
    refine pseudoPotential_eq_of_isPolicyPoisson counterexampleCost (1 / 2) hPdStar 0 ?_ ?_
    · intro s; rw [hpseudo]
      fin_cases s <;>
        simp only [mdpPolicyCost_deterministicPolicyMatrix,
          mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, pseudoCost_apply, counterexampleCost_apply,
            counterexampleKernel_apply,
          counterexampleDStar_apply, Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one,
          Fin.val_two] <;> norm_num
    · simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      rw [hstat]; norm_num
  exact ⟨hvar, hcdf, hcvar, hpot⟩

/-- Counterexample to unguarded Lemma 4 and Theorem 4 (`CVaR_MDP_v16.tex:718-745`): on
`counterexampleKernel` with $\alpha = 1/2$, $d^*(s) \equiv 0$ satisfies both Bellman local
optimality equations (`IsBellmanLocalOptimalCVaR` and `IsBellmanLocalOptimalCVaREq`) with
$\mathrm{VaR}^{d^*} = 0$, $F^{d^*}(0) = 1/2$, and $\mathrm{CVaR}^{d^*} = 3/2$, yet for every
$\delta \in (0, 1]$ the mixed policy $d^{\delta, d'}$ has $\mathrm{VaR}^{d^{\delta, d'}} = 1$ and
$\mathrm{CVaR}^{d^{\delta, d'}} = \frac{24 + 7\delta}{2(8 + 3\delta)} < \frac{3}{2}$, so
`¬ IsLocalOptimalCVaR`. -/
theorem counterexample_lemma4_and_theorem5 :
    let hE := isErgodicMDP_counterexampleKernel
    let hPdStar := hE.isUnichainMDP.isUnichain_deterministic counterexampleDStar
    IsBellmanLocalOptimalCVaR counterexampleCost (1 / 2) hPdStar ∧
    IsBellmanLocalOptimalCVaREq counterexampleCost (1 / 2) hPdStar ∧
    longRunVaR counterexampleCost (1 / 2) hPdStar = 0 ∧
    (steadyCostMeasure counterexampleCost hPdStar).real (Set.Iic 0) = 1 / 2 ∧
    longRunCVaR counterexampleCost (1 / 2) hPdStar = 3 / 2 ∧
    (∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), 0 < δ →
      let hPδ := hE.isUnichainMDP.isUnichain_stochastic
        (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ)
      longRunVaR counterexampleCost (1 / 2) hPδ = 1 ∧
      longRunCVaR counterexampleCost (1 / 2) hPδ = (24 + 7 * δ) / (2 * (8 + 3 * δ)) ∧
      longRunCVaR counterexampleCost (1 / 2) hPδ < 3 / 2) ∧
    ¬ IsLocalOptimalCVaR hE.isUnichainMDP counterexampleCost (1 / 2) counterexampleDStar := by
  intro hE hPdStar
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hvar0, hcdf0, hcvar0, hpot0⟩ := counterexample_zero_var_cdf_cvar
  have hbell1 : IsBellmanLocalOptimalCVaR counterexampleCost (1 / 2) hPdStar := by
    rw [isBellmanLocalOptimalCVaR_def]
    intro i a
    rw [hvar0, hpot0]
    fin_cases i <;> fin_cases a <;>
      simp only [pseudoQValue_apply, Fin.sum_univ_three, pseudoCost_apply, counterexampleCost_apply,
        counterexampleKernel_apply, counterexampleDStar_apply, Fin.isValue, ↓reduceIte,
        Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num
  have hbell2 : IsBellmanLocalOptimalCVaREq counterexampleCost (1 / 2) hPdStar :=
    (isBellmanLocalOptimalCVaR_iff_eq counterexampleCost hα hPdStar).mp hbell1
  have hmix : ∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), 0 < δ →
      let hPδ := hE.isUnichainMDP.isUnichain_stochastic
        (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ)
      longRunVaR counterexampleCost (1 / 2) hPδ = 1 ∧
      longRunCVaR counterexampleCost (1 / 2) hPδ = (24 + 7 * δ) / (2 * (8 + 3 * δ)) ∧
      longRunCVaR counterexampleCost (1 / 2) hPδ < 3 / 2 := by
    intro δ hδ hδ_pos hPδ
    obtain ⟨hv, hc⟩ := counterexample_mixed_var_cvar hδ hδ_pos
    refine ⟨hv, hc, ?_⟩
    rw [hc, div_lt_div_iff₀ (by linarith [hδ.1]) two_pos]; linarith
  have hnotloc :
      ¬ IsLocalOptimalCVaR hE.isUnichainMDP counterexampleCost (1 / 2) counterexampleDStar := by
    rw [isLocalOptimalCVaR_def]
    exact not_isLocalOptimal_of_mixed_lt hE.isUnichainMDP counterexampleDStar counterexampleDPrime
      (fun {_} hP ↦ longRunCVaR counterexampleCost (1 / 2) hP) fun hδ hδ_pos ↦ by
        linarith [hcvar0, (hmix hδ hδ_pos).2.2]
  exact ⟨hbell1, hbell2, hvar0, hcdf0, hcvar0, hmix, hnotloc⟩

/-- Counterexample to the derivative value in Lemma 4 (`CVaR_MDP_v16.tex:718-728`): at
$\delta = 0^+$, the true right-hand derivative of $\delta \mapsto \mathrm{CVaR}^{d^{\delta, d'}}$
is $-1/8$, whereas the Lemma 4 right-hand side evaluates to $1/4 \ne -1/8$. -/
theorem counterexample_lemma4_deriv :
    let hE := isErgodicMDP_counterexampleKernel
    let hPdStar := hE.isUnichainMDP.isUnichain_deterministic counterexampleDStar
    let y₀ := longRunVaR counterexampleCost (1 / 2) hPdStar
    let g₀ := pseudoPotential counterexampleCost (1 / 2) hPdStar y₀
    let lemma4RHS : ℝ :=
      ∑ i : Fin 3, policyStationary hPdStar i *
        ((∑ j : Fin 3,
            (counterexampleKernel i (counterexampleDPrime i) j -
              counterexampleKernel i (counterexampleDStar i) j) * g₀ j) +
          pseudoCost counterexampleCost (1 / 2) y₀ i (counterexampleDPrime i) -
          pseudoCost counterexampleCost (1 / 2) y₀ i (counterexampleDStar i))
    HasDerivWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          longRunCVaR counterexampleCost (1 / 2)
            (hE.isUnichainMDP.isUnichain_stochastic
              (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ))
        else 0)
      (-1 / 8) (Set.Icc (0 : ℝ) 1) 0 ∧
    lemma4RHS = 1 / 4 ∧
    ¬ HasDerivWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          longRunCVaR counterexampleCost (1 / 2)
            (hE.isUnichainMDP.isUnichain_stochastic
              (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ))
        else 0)
      lemma4RHS (Set.Icc (0 : ℝ) 1) 0 := by
  intro hE hPdStar y₀ g₀ lemma4RHS
  obtain ⟨hvar0, _, hcvar0, hpot0⟩ := counterexample_zero_var_cdf_cvar
  have hstat := counterexample_stationary_of_zero (d := counterexampleDStar) rfl
  let f : ℝ → ℝ := fun δ ↦
    if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
      longRunCVaR counterexampleCost (1 / 2)
        (hE.isUnichainMDP.isUnichain_stochastic
          (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ))
    else 0
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf0 : f 0 = 3 / 2 := by
    simp only [f, h0, ↓reduceDIte]
    rw [← hcvar0]; congr 1; ext s a; simp only [mixedPolicy_zero]
  have hderiv : HasDerivWithinAt f (-1 / 8) (Set.Icc (0 : ℝ) 1) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hlim : Tendsto (fun δ : ℝ ↦ -1 / (8 + 3 * δ))
        (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (-1 / 8)) := by
      have hcont : ContinuousAt (fun δ : ℝ ↦ -1 / (8 + 3 * δ)) 0 :=
        ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
      simpa using hcont.continuousWithinAt.tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ_mem
    obtain ⟨hδ, hδ_ne⟩ := hδ_mem
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ_ne)
    rw [slope_def_field, sub_zero, hf0]
    simp only [f, hδ, ↓reduceDIte]
    rw [(counterexample_mixed_var_cvar hδ hδ_pos).2]
    have hden : 8 + 3 * δ ≠ 0 := by linarith
    field_simp [hden, hδ_pos.ne']; ring
  have hrhs : lemma4RHS = 1 / 4 := by
    dsimp only [lemma4RHS, g₀, y₀]
    rw [hvar0, hpot0, hstat]
    simp only [Fin.sum_univ_three, pseudoCost_apply, counterexampleCost_apply,
      counterexampleKernel_apply, counterexampleDStar_apply, counterexampleDPrime_apply,
      Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  refine ⟨hderiv, hrhs, fun hderiv_rhs ↦ ?_⟩
  rw [hrhs] at hderiv_rhs
  have heq := UniqueDiffWithinAt.eq_deriv (Set.Icc (0 : ℝ) 1)
    (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩) hderiv hderiv_rhs
  norm_num at heq

/-- Counterexample to unguarded Theorem 5 (`CVaR_MDP_v16.tex:848-878`): $d^*(s) \equiv 0$ is a
fixed point of Algorithm 1 (`cvarPolicyIterStep`), so `cvarPolicyIter` remains at $d^*$ for all
$L \in \mathbb{N}$ while failing `IsLocalOptimalCVaR`. -/
theorem counterexample_theorem6 :
    let hE := isErgodicMDP_counterexampleKernel
    cvarPolicyIterStep counterexampleKernel counterexampleCost (1 / 2)
      hE.isUnichainMDP counterexampleDStar = counterexampleDStar ∧
    ∀ L : ℕ,
      cvarPolicyIter counterexampleKernel counterexampleCost (1 / 2)
        hE.isUnichainMDP counterexampleDStar L = counterexampleDStar ∧
      ¬ IsLocalOptimalCVaR hE.isUnichainMDP counterexampleCost (1 / 2)
        (cvarPolicyIter counterexampleKernel counterexampleCost (1 / 2)
          hE.isUnichainMDP counterexampleDStar L) := by
  intro hE
  obtain ⟨hbell1, _, _, _, _, _, hnotloc⟩ := counterexample_lemma4_and_theorem5
  have hstep :
      cvarPolicyIterStep counterexampleKernel counterexampleCost (1 / 2)
        hE.isUnichainMDP counterexampleDStar = counterexampleDStar :=
    (cvarPolicyIterStep_eq_self_iff counterexampleKernel counterexampleCost (1 / 2)
      hE.isUnichainMDP counterexampleDStar).mpr hbell1
  have hiter : ∀ L : ℕ,
      cvarPolicyIter counterexampleKernel counterexampleCost (1 / 2)
        hE.isUnichainMDP counterexampleDStar L = counterexampleDStar := by
    intro L
    induction L with
    | zero => simp only [cvarPolicyIter_zero]
    | succ n ih => rw [cvarPolicyIter_succ, ih, hstep]
  exact ⟨hstep, fun L ↦ ⟨hiter L, (hiter L).symm ▸ hnotloc⟩⟩

/-- Modified cost on `Fin 3 × Fin 2` raising $c(1, 1)$ from $1$ to $3$ so that Algorithm 1
performs a strict improvement step from $d^{(0)} = (0, 1, 0)$ to $d^{(1)} = d^*$ and terminates
at the non-local-optimum $d^*$. -/
def counterexampleStepCost (s : Fin 3) (a : Fin 2) : ℝ :=
  if s = 1 ∧ a = 1 then 3 else (s.val : ℝ)

@[simp, grind =]
lemma counterexampleStepCost_apply (s : Fin 3) (a : Fin 2) :
    counterexampleStepCost s a = if s = 1 ∧ a = 1 then 3 else (s.val : ℝ) :=
  by rfl

/-- Strict-step counterexample to unguarded Theorem 5 (`CVaR_MDP_v16.tex:848-878`): starting from
$d^{(0)} = (0, 1, 0)$ under `counterexampleStepCost`, Algorithm 1 takes a strict improvement step
($\mathrm{CVaR}^{d^*} = 3/2 < 5/2 = \mathrm{CVaR}^{d^{(0)}}$) to $d^{(1)} = d^*$ and terminates
at $d^*$ for all $L \ge 1$, where $d^*$ fails `IsLocalOptimalCVaR`. -/
theorem counterexample_theorem6_strict_step :
    let hE := isErgodicMDP_counterexampleKernel
    let d₀ : Fin 3 → Fin 2 := fun s ↦ if s = 1 then 1 else 0
    d₀ ≠ counterexampleDStar ∧
    cvarPolicyIter counterexampleKernel counterexampleStepCost (1 / 2)
      hE.isUnichainMDP d₀ 1 = counterexampleDStar ∧
    longRunCVaR counterexampleStepCost (1 / 2)
      (hE.isUnichainMDP.isUnichain_deterministic counterexampleDStar) <
      longRunCVaR counterexampleStepCost (1 / 2)
        (hE.isUnichainMDP.isUnichain_deterministic d₀) ∧
    ∀ L ≥ 1,
      cvarPolicyIter counterexampleKernel counterexampleStepCost (1 / 2)
        hE.isUnichainMDP d₀ L = counterexampleDStar ∧
      ¬ IsLocalOptimalCVaR hE.isUnichainMDP counterexampleStepCost (1 / 2)
        (cvarPolicyIter counterexampleKernel counterexampleStepCost (1 / 2)
          hE.isUnichainMDP d₀ L) := by
  intro hE d₀
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : d₀ ≠ counterexampleDStar := by
    intro heq
    have h1 := congrFun heq 1
    simp only [Fin.isValue, ↓reduceIte, counterexampleDStar_apply, one_ne_zero, d₀] at h1
  let hPd₀ := hE.isUnichainMDP.isUnichain_deterministic d₀
  let hPdStar := hE.isUnichainMDP.isUnichain_deterministic counterexampleDStar
  have hstat_d₀ := counterexample_stationary_of_zero (d := d₀) rfl
  have hvar_d₀ : longRunVaR counterexampleStepCost (1 / 2) hPd₀ = 0 := by
    refine longRunVaR_eq_of_sum counterexampleStepCost hα
      (isStochasticMatrix_deterministicPolicyMatrix d₀) hPd₀ ?_ ?_ <;>
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        policyStateActionOccupancy_apply, deterministicPolicyMatrix_apply,
          counterexampleStepCost_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      dsimp only [d₀]; rw [hstat_d₀]; norm_num
  have hcvar_d₀ : longRunCVaR counterexampleStepCost (1 / 2) hPd₀ = 5 / 2 := by
    rw [longRunCVaR_eq_pseudoCVaR_longRunVaR counterexampleStepCost hα
      (isStochasticMatrix_deterministicPolicyMatrix d₀) hPd₀, hvar_d₀, pseudoCVaR_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      policyStateActionOccupancy_apply, deterministicPolicyMatrix_apply, pseudoCost_apply,
      counterexampleStepCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    dsimp only [d₀]; rw [hstat_d₀]; norm_num
  let g₀ : Fin 3 → ℝ := fun s ↦ if s = 0 then -5 / 2 else if s = 1 then 7 / 2 else 3 / 2
  have hpot_d₀ : pseudoPotential counterexampleStepCost (1 / 2) hPd₀ 0 = g₀ := by
    refine pseudoPotential_eq_of_isPolicyPoisson counterexampleStepCost (1 / 2) hPd₀ 0 ?_ ?_
    · intro s
      have hpseudo_d₀ : pseudoCVaR counterexampleStepCost (1 / 2) hPd₀ 0 = 5 / 2 := by
        rw [← hvar_d₀, ← longRunCVaR_eq_pseudoCVaR_longRunVaR counterexampleStepCost hα
          (isStochasticMatrix_deterministicPolicyMatrix d₀) hPd₀, hcvar_d₀]
      rw [hpseudo_d₀]
      fin_cases s <;>
        simp only [g₀, mdpPolicyCost_deterministicPolicyMatrix,
          mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, pseudoCost_apply, counterexampleStepCost_apply,
          counterexampleKernel_apply, Fin.isValue, ↓reduceIte, d₀] <;> norm_num
    · simp only [g₀, dotProduct, Fin.sum_univ_three, Fin.isValue, ↓reduceIte]
      rw [hstat_d₀]; norm_num
  have hQ_d₀ : ∀ (i : Fin 3) (a : Fin 2),
      pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2) 0 g₀ i a =
        if i = 0 then (if a = 0 then 0 else 5 / 2)
        else if i = 1 then (if a = 0 then 2 else 6)
        else 4 := by
    intro i a
    fin_cases i <;> fin_cases a <;>
      simp only [g₀, pseudoQValue_apply, Fin.sum_univ_three, pseudoCost_apply,
        counterexampleStepCost_apply, counterexampleKernel_apply, Fin.isValue, ↓reduceIte] <;>
      norm_num
  have hstep_d₀ :
      cvarPolicyIterStep counterexampleKernel counterexampleStepCost (1 / 2)
        hE.isUnichainMDP d₀ = counterexampleDStar := by
    funext i
    have hsp (s : Fin 3) :
        pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2) 0 g₀ s
          (cvarPolicyIterStep counterexampleKernel counterexampleStepCost (1 / 2)
            hE.isUnichainMDP d₀ s) =
        Finset.univ.inf' Finset.univ_nonempty (fun a : Fin 2 ↦
          pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2) 0 g₀ s a) := by
      have hspec := cvarPolicyIterStep_spec counterexampleKernel counterexampleStepCost (1 / 2)
        hE.isUnichainMDP d₀ s
      dsimp only at hspec
      rwa [hvar_d₀, hpot_d₀] at hspec
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have hinf :
          Finset.univ.inf' Finset.univ_nonempty (fun a : Fin 2 ↦
            pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2) 0 g₀ 0 a) ≤
          pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2) 0 g₀ 0 0 :=
        Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))
      rw [hQ_d₀ 0 0] at hinf
      simp only [Fin.isValue, ↓reduceIte] at hinf
      have hle := (hsp 0).le.trans hinf
      rcases (by omega :
          cvarPolicyIterStep counterexampleKernel counterexampleStepCost (1 / 2)
              hE.isUnichainMDP d₀ 0 = 0 ∨
            cvarPolicyIterStep counterexampleKernel counterexampleStepCost (1 / 2)
              hE.isUnichainMDP d₀ 0 = 1) with ha | ha
      · rw [ha]; rfl
      · rw [ha, hQ_d₀] at hle; norm_num at hle
    · have hinf :
          Finset.univ.inf' Finset.univ_nonempty (fun a : Fin 2 ↦
            pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2) 0 g₀ 1 a) ≤
          pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2) 0 g₀ 1 0 :=
        Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))
      rw [hQ_d₀ 1 0] at hinf
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hinf
      have hle := (hsp 1).le.trans hinf
      rcases (by omega :
          cvarPolicyIterStep counterexampleKernel counterexampleStepCost (1 / 2)
              hE.isUnichainMDP d₀ 1 = 0 ∨
            cvarPolicyIterStep counterexampleKernel counterexampleStepCost (1 / 2)
              hE.isUnichainMDP d₀ 1 = 1) with ha | ha
      · rw [ha]; rfl
      · rw [ha, hQ_d₀] at hle; norm_num at hle
    · have hle :
          pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2)
            (longRunVaR counterexampleStepCost (1 / 2) hPd₀)
            (pseudoPotential counterexampleStepCost (1 / 2) hPd₀
              (longRunVaR counterexampleStepCost (1 / 2) hPd₀)) 2 (d₀ 2) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun a : Fin 2 ↦
            pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2)
              (longRunVaR counterexampleStepCost (1 / 2) hPd₀)
              (pseudoPotential counterexampleStepCost (1 / 2) hPd₀
                (longRunVaR counterexampleStepCost (1 / 2) hPd₀)) 2 a) := by
        rw [hvar_d₀, hpot_d₀, Finset.le_inf'_iff]
        intro a _
        fin_cases a <;> simp only [hQ_d₀, Fin.isValue, d₀] <;> norm_num
      rw [cvarPolicyIterStep_def]
      change (if pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2)
          (longRunVaR counterexampleStepCost (1 / 2) hPd₀)
          (pseudoPotential counterexampleStepCost (1 / 2) hPd₀
            (longRunVaR counterexampleStepCost (1 / 2) hPd₀)) 2 (d₀ 2) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun a : Fin 2 ↦
            pseudoQValue counterexampleKernel counterexampleStepCost (1 / 2)
              (longRunVaR counterexampleStepCost (1 / 2) hPd₀)
              (pseudoPotential counterexampleStepCost (1 / 2) hPd₀
                (longRunVaR counterexampleStepCost (1 / 2) hPd₀)) 2 a) then d₀ 2
        else _) = counterexampleDStar 2
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot
  have hmeas_eq : ∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1),
      let hPδ := hE.isUnichainMDP.isUnichain_stochastic
        (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ)
      steadyCostMeasure counterexampleStepCost hPδ = steadyCostMeasure counterexampleCost hPδ := by
    intro δ hδ hPδ
    rw [steadyCostMeasure_def, steadyCostMeasure_def]
    congr 1; funext ⟨s, a⟩
    by_cases h11 : s = 1 ∧ a = 1
    · obtain ⟨hs, ha⟩ := h11
      rw [hs, ha]
      simp only [policyStateActionOccupancy_apply, mixedPolicy_apply,
        deterministicPolicyMatrix_apply,
        counterexampleDStar_apply, counterexampleDPrime_apply, Fin.isValue, one_ne_zero,
        zero_ne_one, ↓reduceIte, mul_zero, add_zero, ENNReal.ofReal_zero, zero_smul]
    · simp only [counterexampleStepCost_apply, h11, ↓reduceIte, counterexampleCost_apply]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmeas_dStar :
      steadyCostMeasure counterexampleStepCost hPdStar =
        steadyCostMeasure counterexampleCost
          (hE.isUnichainMDP.isUnichain_deterministic counterexampleDStar) := by
    have hm := hmeas_eq h0
    convert hm using 2 <;> ext s a <;> simp only [mixedPolicy_zero]
  have hvar_dStar : longRunVaR counterexampleStepCost (1 / 2) hPdStar = 0 := by
    rw [longRunVaR_def, hmeas_dStar, ← longRunVaR_def]; exact counterexample_zero_var_cdf_cvar.1
  have hcvar_dStar : longRunCVaR counterexampleStepCost (1 / 2) hPdStar = 3 / 2 := by
    rw [longRunCVaR_def, hmeas_dStar, ← longRunCVaR_def]
    exact counterexample_zero_var_cdf_cvar.2.2.1
  have hpot_dStar : pseudoPotential counterexampleStepCost (1 / 2) hPdStar 0 =
      fun s : Fin 3 ↦ (2 : ℝ) * (s.val : ℝ) - 3 / 2 := by
    have heq_pot : pseudoPotential counterexampleStepCost (1 / 2) hPdStar 0 =
        pseudoPotential counterexampleCost (1 / 2)
          (hE.isUnichainMDP.isUnichain_deterministic counterexampleDStar) 0 := by
      simp only [pseudoPotential_def, policyBias_def]
      congr 1; ext s
      simp only [mdpPolicyCost_deterministicPolicyMatrix, pseudoCost_apply,
        counterexampleStepCost_apply, counterexampleCost_apply, counterexampleDStar_apply,
        Fin.isValue, zero_ne_one, and_false, ↓reduceIte]
    exact heq_pot.trans counterexample_zero_var_cdf_cvar.2.2.2
  have hbell_dStar : IsBellmanLocalOptimalCVaR counterexampleStepCost (1 / 2) hPdStar := by
    rw [isBellmanLocalOptimalCVaR_def]
    intro i a
    rw [hvar_dStar, hpot_dStar]
    fin_cases i <;> fin_cases a <;>
      simp only [pseudoQValue_apply, Fin.sum_univ_three, pseudoCost_apply,
        counterexampleStepCost_apply, counterexampleKernel_apply, counterexampleDStar_apply,
        Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num
  have hstep_dStar :
      cvarPolicyIterStep counterexampleKernel counterexampleStepCost (1 / 2)
        hE.isUnichainMDP counterexampleDStar = counterexampleDStar :=
    (cvarPolicyIterStep_eq_self_iff counterexampleKernel counterexampleStepCost (1 / 2)
      hE.isUnichainMDP counterexampleDStar).mpr hbell_dStar
  have hiter : ∀ L ≥ 1,
      cvarPolicyIter counterexampleKernel counterexampleStepCost (1 / 2)
        hE.isUnichainMDP d₀ L = counterexampleDStar := by
    intro L hL
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
    induction m with
    | zero => simpa only [zero_add, cvarPolicyIter_succ, cvarPolicyIter_zero] using hstep_d₀
    | succ k ih =>
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, cvarPolicyIter_succ, ih (by omega), hstep_dStar]
  have hnotloc :
      ¬ IsLocalOptimalCVaR hE.isUnichainMDP counterexampleStepCost (1 / 2) counterexampleDStar := by
    rw [isLocalOptimalCVaR_def]
    exact not_isLocalOptimal_of_mixed_lt hE.isUnichainMDP counterexampleDStar counterexampleDPrime
      (fun {_} hP ↦ longRunCVaR counterexampleStepCost (1 / 2) hP) fun hδ hδ_pos ↦ by
        let hPδ := hE.isUnichainMDP.isUnichain_stochastic
          (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ)
        have hcvar_eq :
            longRunCVaR counterexampleStepCost (1 / 2) hPδ =
              longRunCVaR counterexampleCost (1 / 2) hPδ := by
          rw [longRunCVaR_def, longRunCVaR_def, hmeas_eq hδ]
        have hlt_cvar : longRunCVaR counterexampleCost (1 / 2) hPδ < 3 / 2 := by
          rw [(counterexample_mixed_var_cvar hδ hδ_pos).2,
            div_lt_div_iff₀ (by linarith [hδ.1]) two_pos]
          linarith
        linarith [hcvar_dStar]
  refine ⟨hne, hiter 1 le_rfl, ?_, fun L hL ↦ ⟨hiter L hL, (hiter L hL).symm ▸ hnotloc⟩⟩
  rw [hcvar_dStar, hcvar_d₀]
  norm_num

/-! ### 4. Mean-CVaR Discrete-Quantile Counterexample (`β > 0`, Remark 4) -/

/-- Counterexample to unguarded Remark 4 (Lemma 4, Theorem 5, and Theorem 6 analogs for
mean-$\mathrm{CVaR}$ with $\beta = 1/4 > 0$): on `counterexampleKernel` with `counterexampleCost`
and $\alpha = 1/2$, $d^*(s) \equiv 0$ satisfies `IsBellmanLocalOptimalMeanCVaR` and is a fixed
point of `meanCVaRPolicyIterStep`, yet for every $\delta \in (0, 1]$ the mixed policy
$d^{\delta, d'}$ has $\mathrm{CVaR}_\beta^{d^{\delta, d'}} =
\frac{216 + 69\delta}{16(8 + 3\delta)} < \frac{27}{16} = \mathrm{CVaR}_\beta^{d^*}$, with
right-hand derivative $-3/32 < 0$ at $\delta = 0^+$, so `¬ IsLocalOptimalMeanCVaR`. -/
theorem counterexample_meanCVaR_beta_pos :
    let hE := isErgodicMDP_counterexampleKernel
    let hPdStar := hE.isUnichainMDP.isUnichain_deterministic counterexampleDStar
    (0 : ℝ) < 1 / 4 ∧
    IsBellmanLocalOptimalMeanCVaR counterexampleCost (1 / 2) (1 / 4) hPdStar ∧
    IsBellmanLocalOptimalMeanCVaREq counterexampleCost (1 / 2) (1 / 4) hPdStar ∧
    meanCVaRPolicyIterStep counterexampleKernel counterexampleCost (1 / 2) (1 / 4)
      hE.isUnichainMDP counterexampleDStar = counterexampleDStar ∧
    (∀ L : ℕ, meanCVaRPolicyIter counterexampleKernel counterexampleCost (1 / 2) (1 / 4)
      hE.isUnichainMDP counterexampleDStar L = counterexampleDStar) ∧
    longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4) hPdStar = 27 / 16 ∧
    (∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), 0 < δ →
      let hPδ := hE.isUnichainMDP.isUnichain_stochastic
        (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ)
      longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4) hPδ =
        (216 + 69 * δ) / (16 * (8 + 3 * δ)) ∧
      longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4) hPδ < 27 / 16) ∧
    HasDerivWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4)
            (hE.isUnichainMDP.isUnichain_stochastic
              (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ))
        else 0)
      (-3 / 32) (Set.Icc (0 : ℝ) 1) 0 ∧
    (-3 / 32 : ℝ) < 0 ∧
    ¬ IsLocalOptimalMeanCVaR hE.isUnichainMDP counterexampleCost (1 / 2) (1 / 4)
      counterexampleDStar := by
  intro hE hPdStar
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hvar0, _, hcvar0, _⟩ := counterexample_zero_var_cdf_cvar
  have hstat := counterexample_stationary_of_zero (d := counterexampleDStar) rfl
  have havg0 : policyAverageCost counterexampleCost hPdStar = 3 / 4 := by
    rw [policyAverageCost_deterministic, Fin.sum_univ_three]
    simp only [counterexampleCost_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hstat]; norm_num
  have hmc0 : longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4) hPdStar = 27 / 16 := by
    rw [longRunMeanCVaR_def, hcvar0, havg0]; norm_num
  let g₀ : Fin 3 → ℝ := fun s ↦ (9 / 4 : ℝ) * (s.val : ℝ) - 27 / 16
  have hpot0 : meanCVaRPotential counterexampleCost (1 / 2) (1 / 4) hPdStar 0 = g₀ := by
    have hPoiss :
        IsPolicyPoisson counterexampleKernel (meanCVaRCost counterexampleCost (1 / 2) (1 / 4) 0)
          (deterministicPolicyMatrix counterexampleDStar) (27 / 16) g₀ := by
      intro s
      fin_cases s <;>
        simp only [g₀, mdpPolicyCost_deterministicPolicyMatrix,
          mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, meanCVaRCost_apply, pseudoCost_apply, counterexampleCost_apply,
          counterexampleKernel_apply, counterexampleDStar_apply, Fin.isValue, ↓reduceIte,
          Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num
    have hdot : policyStationary hPdStar ⬝ᵥ g₀ = 0 := by
      simp only [g₀, dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      rw [hstat]; norm_num
    have h := eq_policyBias_add_dotProduct_of_isPolicyPoisson hPdStar hPoiss
    rw [hdot, zero_smul, add_zero] at h
    rw [meanCVaRPotential_def]
    exact h.symm
  have hbell1 : IsBellmanLocalOptimalMeanCVaR counterexampleCost (1 / 2) (1 / 4) hPdStar := by
    rw [isBellmanLocalOptimalMeanCVaR_def]
    intro i a
    rw [hvar0, hpot0]
    fin_cases i <;> fin_cases a <;>
      simp only [meanCVaRQValue_apply, Fin.sum_univ_three, meanCVaRCost_apply, pseudoCost_apply,
        counterexampleCost_apply, counterexampleKernel_apply, counterexampleDStar_apply, g₀,
        Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num
  have hbell2 : IsBellmanLocalOptimalMeanCVaREq counterexampleCost (1 / 2) (1 / 4) hPdStar :=
    (isBellmanLocalOptimalMeanCVaR_iff_eq counterexampleCost hα (1 / 4) hPdStar).mp hbell1
  have hstep :
      meanCVaRPolicyIterStep counterexampleKernel counterexampleCost (1 / 2) (1 / 4)
        hE.isUnichainMDP counterexampleDStar = counterexampleDStar :=
    (meanCVaRPolicyIterStep_eq_self_iff counterexampleKernel counterexampleCost (1 / 2) (1 / 4)
      hE.isUnichainMDP counterexampleDStar).mpr hbell1
  have hiter : ∀ L : ℕ,
      meanCVaRPolicyIter counterexampleKernel counterexampleCost (1 / 2) (1 / 4)
        hE.isUnichainMDP counterexampleDStar L = counterexampleDStar := by
    intro L
    induction L with
    | zero => simp only [meanCVaRPolicyIter_zero]
    | succ n ih => rw [meanCVaRPolicyIter_succ, ih, hstep]
  have hmix : ∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), 0 < δ →
      let hPδ := hE.isUnichainMDP.isUnichain_stochastic
        (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ)
      longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4) hPδ =
        (216 + 69 * δ) / (16 * (8 + 3 * δ)) ∧
      longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4) hPδ < 27 / 16 := by
    intro δ hδ hδ_pos hPδ
    have hden : 8 + 3 * δ ≠ 0 := by linarith [hδ.1]
    have hc := (counterexample_mixed_var_cvar hδ hδ_pos).2
    have havgδ :
        policyAverageCost counterexampleCost hPδ = (24 + 13 * δ) / (4 * (8 + 3 * δ)) := by
      rw [policyAverageCost_def, Fin.sum_univ_three]
      simp only [mdpPolicyCost_apply, Fin.sum_univ_two, mixedPolicy_apply,
        deterministicPolicyMatrix_apply, counterexampleCost_apply, counterexampleDStar_apply,
        counterexampleDPrime_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [counterexample_stationary_mixed hδ]
      norm_num; field_simp [hden]; ring
    have hmcδ :
        longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4) hPδ =
          (216 + 69 * δ) / (16 * (8 + 3 * δ)) := by
      rw [longRunMeanCVaR_def, hc, havgδ]
      field_simp [hden]; ring
    refine ⟨hmcδ, ?_⟩
    rw [hmcδ, div_lt_div_iff₀ (by linarith [hδ.1]) (by norm_num)]
    linarith
  let f : ℝ → ℝ := fun δ ↦
    if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
      longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4)
        (hE.isUnichainMDP.isUnichain_stochastic
          (isStochasticMatrix_mixedPolicy counterexampleDStar counterexampleDPrime hδ))
    else 0
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf0 : f 0 = 27 / 16 := by
    simp only [f, h0, ↓reduceDIte]
    rw [← hmc0]; congr 1; ext s a; simp only [mixedPolicy_zero]
  have hderiv : HasDerivWithinAt f (-3 / 32) (Set.Icc (0 : ℝ) 1) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hlim : Tendsto (fun δ : ℝ ↦ -3 / (4 * (8 + 3 * δ)))
        (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (-3 / 32)) := by
      have hcont : ContinuousAt (fun δ : ℝ ↦ -3 / (4 * (8 + 3 * δ))) 0 :=
        ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
      have ht := (hcont.continuousWithinAt (s := Set.Icc (0 : ℝ) 1 \ {0})).tendsto
      rwa [show (-3 : ℝ) / (4 * (8 + 3 * (0 : ℝ))) = -3 / 32 by norm_num] at ht
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ ⟨hδ, hδ_ne⟩
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ_ne)
    rw [slope_def_field, sub_zero, hf0]
    simp only [f, hδ, ↓reduceDIte]
    rw [(hmix hδ hδ_pos).1]
    have hden : 8 + 3 * δ ≠ 0 := by linarith
    field_simp [hden, hδ_pos.ne']; ring
  have hnotloc :
      ¬ IsLocalOptimalMeanCVaR hE.isUnichainMDP counterexampleCost (1 / 2) (1 / 4)
        counterexampleDStar := by
    rw [isLocalOptimalMeanCVaR_def]
    exact not_isLocalOptimal_of_mixed_lt hE.isUnichainMDP counterexampleDStar counterexampleDPrime
      (fun {_} hP ↦ longRunMeanCVaR counterexampleCost (1 / 2) (1 / 4) hP) fun hδ hδ_pos ↦ by
        linarith [hmc0, (hmix hδ hδ_pos).2]
  exact ⟨by norm_num, hbell1, hbell2, hstep, hiter, hmc0, hmix, hderiv, by norm_num, hnotloc⟩

end Papers.arxiv_2210_08740
