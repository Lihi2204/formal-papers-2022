module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "On Relations Between
   Tight Bounds for Symmetric $f$-Divergences and Binary Divergences", arXiv:2210.09571 (v1),
   https://arxiv.org/abs/2210.09571. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2210_09571.MainTheorems

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Thermodynamic-Kinetic Uncertainty Relation via Binary KL Divergence (Section 4.2)

Formalizes Section 4.2 (`Application for nonequilibrium physics`,
eqs. 353–385) of Tomohiro Nishiyama, *On Relations Between Tight Bounds for Symmetric
$f$-Divergences and Binary Divergences* (`arXiv:2210.09571v1`):

* `ctmcStateProb`, `hasDerivAt_ctmcStateProb`: continuous-time Markov jump process evolution
  `p_n(t) = (p₀ ᵥ* exp(t Q))_n` satisfying the master equation
  `dp_n(t)/dt = ∑_m p_m(t) R_{nm}` (`\label{tkur_1_1}`, eqs. 353–355).
* `probFlux`, `jumpFreq`, `totalEntropyProd`, `pseudoEntropyProd`, `dynamicalActivity`:
  one-way probability fluxes `K_{nm}(t) = p_m(t) R_{nm}`, jump frequencies
  `a_{nm}(t) = K_{nm}(t) + K_{mn}(t)`, total entropy production `Σ_τ`, pseudo-entropy
  production `Σ_τ^{ps}`, and dynamical activity `𝒜_τ` (`\label{tkur_1_2}`,
  eqs. 359–375).
* `JumpTimeSpace`, `jumpTimeBaseMeasure`, `forwardJumpMeasure`, `reverseJumpMeasure`:
  forward and time-reversed jump-time probability measures `P` and `P†` on
  `{(n, m, t) | n ≠ m, t ∈ [0, τ]}` (`\label{tkur_1_3}`, eqs. 366–369).
* `totalEntropyProd_eq_dynamicalActivity_mul_toReal_klDiv`,
  `pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc`: divergence
  identities `Σ_τ = 𝒜_τ D(P ‖ P†)` and `Σ_τ^{ps} = 2 𝒜_τ Δ(P, P†)` (`\label{tkur_1_6}`,
  eqs. 380–381).
* `klGen`, `binaryFDivReal_klGen`, `monotoneOn_deriv_binaryFDivReal_klGen_div`,
  `unified_thermo_kinetic_ineq`, `ennreal_unified_thermo_kinetic_ineq`: closed-form binary KL
  divergence `g(t) = t ln((1 + t) / (1 - t))`, monotonicity of `g'(t) / t` on `(0, 1)`, and the
  unified thermodynamic-kinetic inequality `Σ_τ ≥ 𝒜_τ g(√(Σ_τ^{ps} / (2 𝒜_τ)))` (eqs. 383–385).
* `thermoWitnessGenerator`, `thermoWitnessInitProb`, `exists_nonvacuous_thermo_kinetic_witness`:
  explicit non-vacuity witness on `Fin 2`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2210_09571

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Continuous-time Markov jump process and master equation -/

section MasterEquation

/-- State probability `p_n(t) = (p₀ ᵥ* exp(t • Q))_n` at time `t` for a continuous-time Markov
jump process with generator `Q` (where `Q m n = R_{nm}` is the transition rate from `m` to `n`)
and initial distribution `p₀` (eq. 353). -/
noncomputable def ctmcStateProb {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (p₀ : S → ℝ)
    (t : ℝ) (n : S) : ℝ :=
  have : DecidableEq S := Classical.decEq S
  (p₀ ᵥ* NormedSpace.exp (t • Q)) n

/-- Definitional unfolding of `ctmcStateProb`. -/
theorem ctmcStateProb_def {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (p₀ : S → ℝ)
    (t : ℝ) (n : S) :
    ctmcStateProb Q p₀ t n =
      have : DecidableEq S := Classical.decEq S
      (p₀ ᵥ* NormedSpace.exp (t • Q)) n := by rfl

/-- Coordinate expansion `ctmcStateProb Q p₀ t n = ∑ m, p₀ m * exp(t • Q) m n`. -/
theorem ctmcStateProb_apply {S : Type*} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ)
    (p₀ : S → ℝ) (t : ℝ) (n : S) :
    ctmcStateProb Q p₀ t n = ∑ m, p₀ m * NormedSpace.exp (t • Q) m n := by
  simp only [ctmcStateProb_def, Matrix.vecMul, dotProduct]
  cases Subsingleton.elim (Classical.decEq S) ‹DecidableEq S›
  rfl

/-- At `t = 0`, `ctmcStateProb Q p₀ 0 n = p₀ n`. -/
@[simp]
theorem ctmcStateProb_zero {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (p₀ : S → ℝ) (n : S) :
    ctmcStateProb Q p₀ 0 n = p₀ n := by
  classical
  rw [ctmcStateProb_apply]
  simp [Matrix.one_apply]

/-- Nonnegativity `0 ≤ ctmcStateProb Q p₀ t n` for `0 ≤ t` when `Q` is a Markov generator and
`0 ≤ p₀`. -/
theorem ctmcStateProb_nonneg {S : Type*} [Fintype S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {p₀ : S → ℝ} (hp₀ : ∀ m, 0 ≤ p₀ m) {t : ℝ} (ht : 0 ≤ t) (n : S) :
    0 ≤ ctmcStateProb Q p₀ t n := by
  classical
  rw [ctmcStateProb_apply]
  have hstoch := (ProbabilityTheory.isStochasticMatrix_iff _).mp
    (Matrix.isStochasticMatrix_exp_smul hQ ht)
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hp₀ m) (hstoch.1 m n)

/-- Probability conservation `∑ n, ctmcStateProb Q p₀ t n = 1` whenever every row of `Q` sums to
`0` and `∑ m, p₀ m = 1` (eq. 355). -/
theorem sum_ctmcStateProb_eq_one {S : Type*} [Fintype S] {Q : Matrix S S ℝ}
    (hrow : ∀ i, ∑ j, Q i j = 0) {p₀ : S → ℝ} (hsum : ∑ m, p₀ m = 1) (t : ℝ) :
    ∑ n, ctmcStateProb Q p₀ t n = 1 := by
  classical
  calc ∑ n, ctmcStateProb Q p₀ t n
      = ∑ n, ∑ m, p₀ m * NormedSpace.exp (t • Q) m n := by simp [ctmcStateProb_apply]
    _ = ∑ m, ∑ n, p₀ m * NormedSpace.exp (t • Q) m n := Finset.sum_comm
    _ = ∑ m, p₀ m * ∑ n, NormedSpace.exp (t • Q) m n := by simp_rw [← Finset.mul_sum]
    _ = ∑ m, p₀ m * 1 := by simp_rw [Matrix.sum_exp_smul_row_eq_one hrow t]
    _ = 1 := by simpa using hsum

/-- Continuity of `t ↦ ctmcStateProb Q p₀ t n` on `ℝ`. -/
theorem continuous_ctmcStateProb {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (p₀ : S → ℝ) (n : S) :
    Continuous (fun t ↦ ctmcStateProb Q p₀ t n) := by
  classical
  simp only [ctmcStateProb_apply]
  refine continuous_sum_finset Finset.univ _ fun m _ ↦ continuous_const.mul ?_
  exact (continuous_apply_apply m n).comp (Matrix.continuous_exp_smul Q)

/-- **Master equation (`\label{tkur_1_1}`, eq. 353)**:
`d/dt p_n(t) = ∑_m p_m(t) R_{nm}` where `Q m n = R_{nm}`. -/
theorem hasDerivAt_ctmcStateProb {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (p₀ : S → ℝ)
    (t : ℝ) (n : S) :
    HasDerivAt (fun s ↦ ctmcStateProb Q p₀ s n) (∑ m, ctmcStateProb Q p₀ t m * Q m n) t := by
  classical
  have : DecidableEq S := Classical.decEq S
  open scoped Matrix.Norms.Operator in
  have hderiv : HasDerivAt (fun s : ℝ ↦ (p₀ ᵥ* NormedSpace.exp (s • Q)) n)
      ((p₀ ᵥ* (NormedSpace.exp (t • Q) * Q)) n) t := by
    let eval : Matrix S S ℝ →L[ℝ] ℝ :=
      { toFun := fun A ↦ (p₀ ᵥ* A) n
        map_add' := fun A B ↦ by simp [Matrix.vecMul_add]
        map_smul' := fun c A ↦ by simp [Matrix.vecMul_smul] }
    exact eval.hasFDerivAt.comp_hasDerivAt t (Matrix.hasDerivAt_exp_smul Q t)
  have hfun : (fun s ↦ ctmcStateProb Q p₀ s n) =
      fun s ↦ (p₀ ᵥ* NormedSpace.exp (s • Q)) n := by
    ext s
    rw [ctmcStateProb_apply, Matrix.vecMul, dotProduct]
  rw [hfun]
  refine hderiv.congr_deriv ?_
  rw [← Matrix.vecMul_vecMul]
  simp [ctmcStateProb_apply, Matrix.vecMul, dotProduct]

private lemma uniformizedChain_pow_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) :
    ∀ i j, 0 ≤ (P ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih i r) (hP r j)

/-- Strict positivity of diagonal transition probabilities `exp(t • Q) m m > 0` for `0 ≤ t`
when `Q` is a Markov generator (proved from the `n = 0` term of Poisson uniformization). -/
theorem exp_smul_diag_pos {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (m : S) :
    0 < NormedSpace.exp (t • Q) m m := by
  have : Nonempty S := ⟨m⟩
  set Λ : ℝ := Matrix.maxDepartureRate Q + 1
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  have hbound : ∀ i, Matrix.departureRate Q i ≤ Λ := fun i ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate Q i]
  have hstoch := (ProbabilityTheory.isStochasticMatrix_iff _).mp
    (Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hbound)
  set f : ℕ → ℝ := fun k ↦
    Real.exp (-(Λ * t)) * ((Λ * t) ^ k / (k.factorial : ℝ)) *
      (Matrix.uniformizedChain Q Λ ^ k) m m
  have hf_sum : HasSum f (NormedSpace.exp (t • Q) m m) :=
    Matrix.hasSum_exp_smul_uniformizedChain_apply Q hΛ.ne' t m m
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg (by positivity) _)
      (Nat.cast_nonneg _))) (uniformizedChain_pow_nonneg hstoch.1 k m m)
  have hf0 : 0 < f 0 := by simp [f, Real.exp_pos]
  exact lt_of_lt_of_le hf0 (le_hasSum hf_sum 0 fun k _ ↦ hf_nonneg k)

/-- Strict positivity `0 < ctmcStateProb Q p₀ t m` for all `0 ≤ t` whenever `0 < p₀ i` for all
`i : S`. -/
theorem ctmcStateProb_pos {S : Type*} [Fintype S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 < p₀ i) {t : ℝ} (ht : 0 ≤ t) (m : S) :
    0 < ctmcStateProb Q p₀ t m := by
  classical
  rw [ctmcStateProb_apply]
  have hstoch := (ProbabilityTheory.isStochasticMatrix_iff _).mp
    (Matrix.isStochasticMatrix_exp_smul hQ ht)
  have hterm : p₀ m * NormedSpace.exp (t • Q) m m ≤ ∑ i, p₀ i * NormedSpace.exp (t • Q) i m :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp₀ i).le (hstoch.1 i m)) (Finset.mem_univ m)
  exact lt_of_lt_of_le (mul_pos (hp₀ m) (exp_smul_diag_pos hQ ht m)) hterm

end MasterEquation

/-! ### 2. Fluxes, entropy production, pseudo-entropy production, and dynamical activity -/

section FluxesAndEntropy

section FluxDefs

variable {S : Type*} [Fintype S]

/-- One-way probability flux `K_{nm}(t) := p_m(t) R_{nm}` from `m` to `n` at time `t`
(eq. 362). -/
noncomputable def probFlux (Q : Matrix S S ℝ) (p₀ : S → ℝ) (t : ℝ) (n m : S) : ℝ :=
  ctmcStateProb Q p₀ t m * Q m n

/-- Definitional unfolding of `probFlux`. -/
theorem probFlux_def (Q : Matrix S S ℝ) (p₀ : S → ℝ) (t : ℝ) (n m : S) :
    probFlux Q p₀ t n m = ctmcStateProb Q p₀ t m * Q m n := by rfl

/-- Jump frequency `a_{nm}(t) := K_{nm}(t) + K_{mn}(t)` associated with transitions between `m`
and `n` at time `t` (eq. 362). -/
noncomputable def jumpFreq (Q : Matrix S S ℝ) (p₀ : S → ℝ) (t : ℝ) (n m : S) : ℝ :=
  probFlux Q p₀ t n m + probFlux Q p₀ t m n

/-- Definitional unfolding of `jumpFreq`. -/
theorem jumpFreq_def (Q : Matrix S S ℝ) (p₀ : S → ℝ) (t : ℝ) (n m : S) :
    jumpFreq Q p₀ t n m = probFlux Q p₀ t n m + probFlux Q p₀ t m n := by rfl

/-- Symmetry `a_{nm}(t) = a_{mn}(t)` of the jump frequency. -/
theorem jumpFreq_comm (Q : Matrix S S ℝ) (p₀ : S → ℝ) (t : ℝ) (n m : S) :
    jumpFreq Q p₀ t n m = jumpFreq Q p₀ t m n := by
  rw [jumpFreq_def, jumpFreq_def, add_comm]

/-- Nonnegativity `0 ≤ probFlux Q p₀ t n m` for `n ≠ m` and `0 ≤ t`. -/
theorem probFlux_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 ≤ p₀ i) {t : ℝ} (ht : 0 ≤ t) {n m : S} (hnm : n ≠ m) :
    0 ≤ probFlux Q p₀ t n m :=
  mul_nonneg (ctmcStateProb_nonneg hQ hp₀ ht m) (hQ.offDiag hnm.symm)

/-- Continuity of `t ↦ probFlux Q p₀ t n m`. -/
theorem continuous_probFlux (Q : Matrix S S ℝ) (p₀ : S → ℝ) (n m : S) :
    Continuous (fun t ↦ probFlux Q p₀ t n m) :=
  (continuous_ctmcStateProb Q p₀ m).mul continuous_const

/-- Continuity of `t ↦ jumpFreq Q p₀ t n m`. -/
theorem continuous_jumpFreq (Q : Matrix S S ℝ) (p₀ : S → ℝ) (n m : S) :
    Continuous (fun t ↦ jumpFreq Q p₀ t n m) :=
  (continuous_probFlux Q p₀ n m).add (continuous_probFlux Q p₀ m n)

end FluxDefs

variable {S : Type*} [Fintype S] [LinearOrder S]

/-- Total entropy production `Σ_τ` over `[0, τ]` (eq. 359):
`∫_0^τ dt ∑_{n < m} (K_{nm}(t) - K_{mn}(t)) ln(K_{nm}(t) / K_{mn}(t))`. -/
noncomputable def totalEntropyProd (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
    (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
      Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)

/-- Definitional unfolding of `totalEntropyProd`. -/
theorem totalEntropyProd_def (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) :
    totalEntropyProd Q p₀ τ =
      ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
        (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
          Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1) := by rfl

/-- Pseudo-entropy production `Σ_τ^{ps}` over `[0, τ]` (eq. 360):
`2 ∫_0^τ dt ∑_{n < m} (K_{nm}(t) - K_{mn}(t))^2 / a_{nm}(t)`. -/
noncomputable def pseudoEntropyProd (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
    (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 / jumpFreq Q p₀ t p.1 p.2

/-- Definitional unfolding of `pseudoEntropyProd`. -/
theorem pseudoEntropyProd_def (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) :
    pseudoEntropyProd Q p₀ τ =
      2 * ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
        (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 / jumpFreq Q p₀ t p.1 p.2 := by
  rfl

/-- Dynamical activity `𝒜_τ` over `[0, τ]` (eq. 374):
`∫_0^τ dt ∑_{n < m} a_{nm}(t)`. -/
noncomputable def dynamicalActivity (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
    jumpFreq Q p₀ t p.1 p.2

/-- Definitional unfolding of `dynamicalActivity`. -/
theorem dynamicalActivity_def (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) :
    dynamicalActivity Q p₀ τ =
      ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
        jumpFreq Q p₀ t p.1 p.2 := by rfl

private lemma sum_offDiag_eq_sum_lt_add (F : S × S → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2), F p =
      ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2), (F p + F p.swap) := by
  classical
  set S_ne := Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2)
  set S_lt := Finset.univ.filter (fun p : S × S ↦ p.1 < p.2)
  set S_gt := Finset.univ.filter (fun p : S × S ↦ p.2 < p.1)
  have hunion : S_ne = S_lt ∪ S_gt := by
    ext p
    simp only [S_ne, S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hswap : ∑ p ∈ S_gt, F p = ∑ p ∈ S_lt, F p.swap := by
    refine Finset.sum_nbij Prod.swap (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · simpa [S_gt, S_lt] using hp
    · simp only [S_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.swap, by simpa [S_gt] using hp, Prod.swap_swap p⟩
  rw [hunion, Finset.sum_union hdisj, hswap, ← Finset.sum_add_distrib]

/-- Alternative representation of `dynamicalActivity` as the off-diagonal sum
`∫_0^τ dt ∑_{n ≠ m} K_{nm}(t)` (comparing eqs. 369 and 374). -/
theorem dynamicalActivity_eq_integral_offDiag (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) :
    dynamicalActivity Q p₀ τ =
      ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2),
        probFlux Q p₀ t p.1 p.2 := by
  rw [dynamicalActivity_def]
  congr 1 with t
  rw [sum_offDiag_eq_sum_lt_add (fun p : S × S ↦ probFlux Q p₀ t p.1 p.2)]
  rfl

/-- Nonnegativity `0 ≤ dynamicalActivity Q p₀ τ` for `0 ≤ τ`. -/
theorem dynamicalActivity_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 ≤ p₀ i) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ dynamicalActivity Q p₀ τ := by
  rw [dynamicalActivity_def]
  refine intervalIntegral.integral_nonneg hτ fun t ht ↦ Finset.sum_nonneg fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact add_nonneg (probFlux_nonneg hQ hp₀ ht.1 hlt.ne) (probFlux_nonneg hQ hp₀ ht.1 hlt.ne')

/-- Strict positivity `0 < dynamicalActivity Q p₀ τ` when `0 < τ`, `0 < p₀`, and at least one
off-diagonal jump rate is positive. -/
theorem dynamicalActivity_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    0 < dynamicalActivity Q p₀ τ := by
  rw [dynamicalActivity_def]
  set f : ℝ → ℝ := fun t ↦ ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
    jumpFreq Q p₀ t p.1 p.2
  have hf_cont : Continuous f :=
    continuous_sum_finset _ _ fun p _ ↦ continuous_jumpFreq Q p₀ p.1 p.2
  have hf_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) τ, 0 ≤ f t := fun t ht ↦
    Finset.sum_nonneg fun p hp ↦ by
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact add_nonneg (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) ht.1.le hlt.ne)
        (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) ht.1.le hlt.ne')
  obtain ⟨m₀, n₀, hne, hQpos⟩ := hact
  have hf0_pos : 0 < f 0 := by
    have hKpos : 0 < probFlux Q p₀ 0 n₀ m₀ := by
      rw [probFlux_def, ctmcStateProb_zero]
      exact mul_pos (hp₀ m₀) hQpos
    have hterm_nn : ∀ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
        0 ≤ jumpFreq Q p₀ 0 p.1 p.2 := fun p hp ↦ by
      have hlt' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact add_nonneg (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) le_rfl hlt'.ne)
        (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) le_rfl hlt'.ne')
    rcases lt_trichotomy m₀ n₀ with hlt | rfl | hgt
    · have hmem : (m₀, n₀) ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hterm : 0 < jumpFreq Q p₀ 0 m₀ n₀ := by
        rw [jumpFreq_def]
        linarith [probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) le_rfl hlt.ne]
      exact lt_of_lt_of_le hterm (Finset.single_le_sum hterm_nn hmem)
    · exact False.elim (hne rfl)
    · have hmem : (n₀, m₀) ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hterm : 0 < jumpFreq Q p₀ 0 n₀ m₀ := by
        rw [jumpFreq_def]
        linarith [probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) le_rfl hgt.ne']
      exact lt_of_lt_of_le hterm (Finset.single_le_sum hterm_nn hmem)
  exact intervalIntegral.integral_pos hτ hf_cont.continuousOn hf_nonneg
    ⟨0, ⟨le_rfl, hτ.le⟩, hf0_pos⟩

end FluxesAndEntropy

/-! ### 3. Jump-time measures `P`, `P†` and divergence identities (`\label{tkur_1_3}`–`1_6`) -/

section JumpTimeMeasures

/-- State-transition jump-time domain `{(n, m, t) | n, m ∈ S, n ≠ m, t ∈ [0, τ]}` (eq. 363). -/
@[ext]
structure JumpTimeSpace (S : Type*) (τ : ℝ) : Type _ where
  /-- Underlying `(n, m, t)` triple. -/
  val : (S × S) × ℝ
  /-- Distinct states `n ≠ m` and time `t ∈ [0, τ]`. -/
  property : val.1.1 ≠ val.1.2 ∧ val.2 ∈ Set.Icc (0 : ℝ) τ

/-- Canonical measurable space structure on `JumpTimeSpace S τ` induced by the discrete measurable
space on `S × S` and the Borel measurable space on `ℝ`. -/
instance instMeasurableSpaceJumpTimeSpace (S : Type*) (τ : ℝ) :
    MeasurableSpace (JumpTimeSpace S τ) :=
  let _ : MeasurableSpace S := ⊤
  MeasurableSpace.comap JumpTimeSpace.val inferInstance

/-- Injectivity of `JumpTimeSpace.val`. -/
theorem JumpTimeSpace.val_injective {S : Type*} {τ : ℝ} :
    Function.Injective (JumpTimeSpace.val (S := S) (τ := τ)) :=
  fun _ _ h ↦ JumpTimeSpace.ext h

/-- Time-reversal swap involution `(n, m, t) ↦ (m, n, t)` on `JumpTimeSpace S τ` (eq. 368). -/
def jumpTimeSwap {S : Type*} {τ : ℝ} (x : JumpTimeSpace S τ) : JumpTimeSpace S τ :=
  ⟨((x.1.1.2, x.1.1.1), x.1.2), ⟨x.2.1.symm, x.2.2⟩⟩

/-- Involution property `jumpTimeSwap (jumpTimeSwap x) = x`. -/
@[simp]
theorem jumpTimeSwap_involutive {S : Type*} {τ : ℝ} (x : JumpTimeSpace S τ) :
    jumpTimeSwap (jumpTimeSwap x) = x :=
  JumpTimeSpace.ext (Prod.ext (Prod.swap_swap _) rfl)

/-- Measurability of `jumpTimeSwap`. -/
theorem measurable_jumpTimeSwap (S : Type*) (τ : ℝ) :
    Measurable (jumpTimeSwap (S := S) (τ := τ)) := by
  let _ : MeasurableSpace S := ⊤
  have hval : Measurable (JumpTimeSpace.val (S := S) (τ := τ)) := comap_measurable _
  exact measurable_iff_comap_le.mpr (by
    rw [instMeasurableSpaceJumpTimeSpace, MeasurableSpace.comap_comp]
    exact ((((measurable_snd.comp (measurable_fst.comp hval)).prodMk
      (measurable_fst.comp (measurable_fst.comp hval))).prodMk
      (measurable_snd.comp hval))).comap_le)

/-- Base measure `∑_{n ≠ m} dt` on `JumpTimeSpace S τ` (eq. 369). -/
noncomputable def jumpTimeBaseMeasure (S : Type*) (τ : ℝ) : Measure (JumpTimeSpace S τ) :=
  let _ : MeasurableSpace S := ⊤
  Measure.comap JumpTimeSpace.val ((Measure.count : Measure (S × S)).prod volume)

/-- Definitional unfolding of `jumpTimeBaseMeasure`. -/
theorem jumpTimeBaseMeasure_def (S : Type*) (τ : ℝ) :
    jumpTimeBaseMeasure S τ =
      let _ : MeasurableSpace S := ⊤
      Measure.comap JumpTimeSpace.val ((Measure.count : Measure (S × S)).prod volume) := by rfl

/-- Forward jump-time measure `P(n, m, t) := K_{nm}(t) / 𝒜_τ` (eq. 366). -/
noncomputable def forwardJumpMeasure {S : Type*} [Fintype S] [LinearOrder S]
    (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) : Measure (JumpTimeSpace S τ) :=
  (jumpTimeBaseMeasure S τ).withDensity fun x ↦
    ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ)

/-- Definitional unfolding of `forwardJumpMeasure`. -/
theorem forwardJumpMeasure_def {S : Type*} [Fintype S] [LinearOrder S]
    (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) :
    forwardJumpMeasure Q p₀ τ =
      (jumpTimeBaseMeasure S τ).withDensity fun x ↦
        ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ) := by rfl

/-- Time-reversed jump-time measure `P†(n, m, t) := P(m, n, t) = K_{mn}(t) / 𝒜_τ` (eq. 368). -/
noncomputable def reverseJumpMeasure {S : Type*} [Fintype S] [LinearOrder S]
    (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) : Measure (JumpTimeSpace S τ) :=
  (jumpTimeBaseMeasure S τ).withDensity fun x ↦
    ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ)

/-- Definitional unfolding of `reverseJumpMeasure`. -/
theorem reverseJumpMeasure_def {S : Type*} [Fintype S] [LinearOrder S]
    (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) :
    reverseJumpMeasure Q p₀ τ =
      (jumpTimeBaseMeasure S τ).withDensity fun x ↦
        ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ) := by rfl

private lemma measurable_jumpTimeCoord {S : Type*} [Countable S] (τ : ℝ)
    (f : S → S → ℝ → ℝ) (hf : ∀ n m, Continuous (fun t ↦ f n m t)) :
    Measurable (fun x : JumpTimeSpace S τ ↦ f x.1.1.1 x.1.1.2 x.1.2) := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hprod : Measurable (fun y : (S × S) × ℝ ↦ f y.1.1 y.1.2 y.2) := by
    rw [measurable_iff_comap_le]
    rintro _ ⟨s, hs, rfl⟩
    have hpre : (fun y : (S × S) × ℝ ↦ f y.1.1 y.1.2 y.2) ⁻¹' s =
        ⋃ p : S × S, ({p} ×ˢ ((fun t ↦ f p.1 p.2 t) ⁻¹' s)) := by
      ext ⟨p, t⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun p ↦
      (MeasurableSet.singleton p).prod ((hf p.1 p.2).measurable hs)
  exact hprod.comp (comap_measurable JumpTimeSpace.val)

private lemma range_jumpTimeVal (S : Type*) (τ : ℝ) :
    Set.range (JumpTimeSpace.val (S := S) (τ := τ)) =
      {x : (S × S) × ℝ | x.1.1 ≠ x.1.2 ∧ x.2 ∈ Set.Icc (0 : ℝ) τ} := by
  ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

private lemma measurableEmbedding_jumpTimeVal (S : Type*) [Countable S] (τ : ℝ) :
    let _ : MeasurableSpace S := ⊤
    MeasurableEmbedding (JumpTimeSpace.val (S := S) (τ := τ)) := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hE : MeasurableSet (Set.range (JumpTimeSpace.val (S := S) (τ := τ))) := by
    rw [range_jumpTimeVal]
    exact (MeasurableSet.of_discrete (s := {p : S × S | p.1 ≠ p.2})).prod
      (measurableSet_Icc (a := (0 : ℝ)) (b := τ))
  refine ⟨JumpTimeSpace.val_injective, comap_measurable _, fun s hs ↦ ?_⟩
  rcases hs with ⟨t, ht, rfl⟩
  rw [Set.image_preimage_eq_inter_range]
  exact ht.inter hE

private lemma isFiniteMeasure_jumpTimeBaseMeasure (S : Type*) [Finite S] (τ : ℝ) :
    IsFiniteMeasure (jumpTimeBaseMeasure S τ) := by
  let _ : MeasurableSpace S := ⊤
  have hEmb := measurableEmbedding_jumpTimeVal S τ
  refine ⟨?_⟩
  rw [jumpTimeBaseMeasure_def, hEmb.comap_apply, Set.image_univ, range_jumpTimeVal]
  have hrange : {x : (S × S) × ℝ | x.1.1 ≠ x.1.2 ∧ x.2 ∈ Set.Icc (0 : ℝ) τ} =
      {p : S × S | p.1 ≠ p.2} ×ˢ Set.Icc (0 : ℝ) τ := by
    ext ⟨p, t⟩; rfl
  rw [hrange, Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (by simp)

private lemma map_jumpTimeSwap_jumpTimeBaseMeasure (S : Type*) [Countable S] (τ : ℝ) :
    (jumpTimeBaseMeasure S τ).map jumpTimeSwap = jumpTimeBaseMeasure S τ := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hEmb := measurableEmbedding_jumpTimeVal S τ
  let E : Set ((S × S) × ℝ) := {x | x.1.1 ≠ x.1.2 ∧ x.2 ∈ Set.Icc (0 : ℝ) τ}
  have hrange : Set.range (JumpTimeSpace.val (S := S) (τ := τ)) = E := range_jumpTimeVal S τ
  let swapProd : (S × S) × ℝ → (S × S) × ℝ := Prod.map Prod.swap id
  have hswapProd_meas : Measurable swapProd := measurable_swap.prodMap measurable_id
  have hcount_swap : (Measure.count : Measure (S × S)).map Prod.swap = Measure.count := by
    refine Measure.ext fun s _ ↦ ?_
    rw [Measure.map_apply measurable_swap MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
    congr 1
    exact Set.encard_preimage_of_bijective Prod.swap_bijective s
  have hprod_swap : ((Measure.count : Measure (S × S)).prod volume).map swapProd =
      (Measure.count : Measure (S × S)).prod volume := by
    symm
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    have hpre : swapProd ⁻¹' (A ×ˢ B) = (Prod.swap ⁻¹' A) ×ˢ B := by ext ⟨p, t⟩; simp [swapProd]
    rw [Measure.map_apply hswapProd_meas (hA.prod hB), hpre, Measure.prod_prod,
      ← Measure.map_apply measurable_swap hA, hcount_swap]
  have hpreE : swapProd ⁻¹' E = E := by
    ext ⟨⟨n, m⟩, t⟩
    simp only [E, swapProd, Prod.map_apply, Prod.swap_prod_mk, id_eq, mem_preimage, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.symm, h.2⟩, fun h ↦ ⟨h.1.symm, h.2⟩⟩
  refine Measure.ext fun s hs ↦ ?_
  have hval_s : MeasurableSet (JumpTimeSpace.val '' s) := hEmb.measurableSet_image.mpr hs
  have hpre_val : JumpTimeSpace.val ⁻¹' (JumpTimeSpace.val '' s) = s :=
    JumpTimeSpace.val_injective.preimage_image s
  have hmap_base : (jumpTimeBaseMeasure S τ).map JumpTimeSpace.val =
      ((Measure.count : Measure (S × S)).prod volume).restrict E := by
    rw [jumpTimeBaseMeasure_def, hEmb.map_comap, hrange]
  have hcomm : JumpTimeSpace.val ∘ (jumpTimeSwap (S := S) (τ := τ)) =
      swapProd ∘ JumpTimeSpace.val := by ext x <;> rfl
  rw [← hpre_val, ← Measure.map_apply hEmb.measurable hval_s,
    Measure.map_map hEmb.measurable (measurable_jumpTimeSwap S τ), hcomm,
    ← Measure.map_map hswapProd_meas hEmb.measurable, hmap_base,
    Measure.map_apply hswapProd_meas hval_s, Measure.restrict_apply (hswapProd_meas hval_s),
    ← hpreE, ← Set.preimage_inter,
    ← Measure.map_apply hswapProd_meas (hval_s.inter (hrange ▸ hEmb.measurableSet_range)),
    hprod_swap, ← Measure.restrict_apply hval_s, ← hmap_base,
    Measure.map_apply hEmb.measurable hval_s, hpre_val]

/-- Pushforward relation `P† = P.map jumpTimeSwap` between the forward and time-reversed
jump-time measures (eq. 368). -/
theorem reverseJumpMeasure_eq_map_swap {S : Type*} [Fintype S] [LinearOrder S]
    (Q : Matrix S S ℝ) (p₀ : S → ℝ) (τ : ℝ) :
    reverseJumpMeasure Q p₀ τ = (forwardJumpMeasure Q p₀ τ).map jumpTimeSwap := by
  have hw_r : Measurable (fun x : JumpTimeSpace S τ ↦
      ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ)) :=
    (measurable_jumpTimeCoord τ (fun n m t ↦ probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q p₀ m n).div_const _).ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  rw [reverseJumpMeasure_def, forwardJumpMeasure_def,
    Measure.map_apply (measurable_jumpTimeSwap S τ) hs,
    withDensity_apply _ hs, withDensity_apply _ ((measurable_jumpTimeSwap S τ) hs),
    ← lintegral_indicator hs, ← lintegral_indicator ((measurable_jumpTimeSwap S τ) hs)]
  have hcomp : ((jumpTimeSwap ⁻¹' s).indicator fun x : JumpTimeSpace S τ ↦
      ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ)) =
      (s.indicator fun x : JumpTimeSpace S τ ↦
        ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ)) ∘
        jumpTimeSwap := by
    ext x
    by_cases hx : jumpTimeSwap x ∈ s
    · rw [Function.comp_apply, Set.indicator_of_mem (Set.mem_preimage.mpr hx),
        Set.indicator_of_mem hx]; rfl
    · rw [Function.comp_apply, Set.indicator_of_notMem (mt Set.mem_preimage.mp hx),
        Set.indicator_of_notMem hx]
  rw [hcomp]
  simp only [Function.comp_apply]
  rw [← lintegral_map (hw_r.indicator hs) (measurable_jumpTimeSwap S τ),
    map_jumpTimeSwap_jumpTimeBaseMeasure]

private lemma integral_jumpTimeBaseMeasure {S : Type*} [Fintype S] [DecidableEq S]
    {τ : ℝ} (hτ : 0 ≤ τ) (g : (S × S) × ℝ → ℝ)
    (hg_cont : ∀ p : S × S, p.1 ≠ p.2 → ContinuousOn (fun t : ℝ ↦ g (p, t)) (Set.Icc 0 τ)) :
    ∫ x : JumpTimeSpace S τ, g x.1 ∂(jumpTimeBaseMeasure S τ) =
      ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2), g (p, t) := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hEmb := measurableEmbedding_jumpTimeVal S τ
  let E : Set ((S × S) × ℝ) := {x | x.1.1 ≠ x.1.2 ∧ x.2 ∈ Set.Icc (0 : ℝ) τ}
  have hrange : Set.range (JumpTimeSpace.val (S := S) (τ := τ)) = E := range_jumpTimeVal S τ
  let g₀ : (S × S) × ℝ → ℝ := fun y ↦ if y ∈ E then g y else 0
  have hg₀_eq : ∀ x : JumpTimeSpace S τ, g x.1 = g₀ (JumpTimeSpace.val x) := fun x ↦ by
    have hxE : JumpTimeSpace.val x ∈ E := x.2
    simp only [g₀, hxE, ↓reduceIte]
  have hslice_of_ne : ∀ p : S × S, p.1 ≠ p.2 →
      (fun t : ℝ ↦ g₀ (p, t)) = (Set.Icc (0 : ℝ) τ).indicator (fun t ↦ g (p, t)) := fun p hp ↦ by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) τ
    · have hy : (p, t) ∈ E := ⟨hp, ht⟩
      simp only [g₀, hy, ↓reduceIte, Set.indicator_of_mem ht]
    · have hy : (p, t) ∉ E := fun h ↦ ht h.2
      simp only [g₀, hy, ↓reduceIte, Set.indicator_of_notMem ht]
  have hg₀_meas : Measurable g₀ := by
    rw [measurable_iff_comap_le]
    rintro _ ⟨s, hs, rfl⟩
    have hpre : g₀ ⁻¹' s = ⋃ p : S × S, ({p} ×ˢ ((fun t ↦ g₀ (p, t)) ⁻¹' s)) := by
      ext ⟨p, t⟩; simp
    rw [hpre]
    refine MeasurableSet.iUnion fun p ↦ (MeasurableSet.singleton p).prod ?_
    by_cases hp : p.1 ≠ p.2
    · have hEmbIcc := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := τ))
      have himg : MeasurableSet
          (Subtype.val '' (((Set.Icc (0 : ℝ) τ).domRestrict (fun t ↦ g (p, t))) ⁻¹' s)) :=
        hEmbIcc.measurableSet_image.mpr ((hg_cont p hp).domRestrict.measurable hs)
      rw [hslice_of_ne p hp]
      by_cases h0 : (0 : ℝ) ∈ s
      · have hpre_ind : ((Set.Icc (0 : ℝ) τ).indicator (fun t ↦ g (p, t))) ⁻¹' s =
            (Subtype.val '' (((Set.Icc (0 : ℝ) τ).domRestrict (fun t ↦ g (p, t))) ⁻¹' s)) ∪
              (Set.Icc (0 : ℝ) τ)ᶜ := by
          ext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) τ
          · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
              Set.domRestrict_apply, Set.indicator_of_mem ht, ht, not_true_eq_false, or_false]
            exact ⟨fun h ↦ ⟨⟨t, ht⟩, h, rfl⟩, fun ⟨_, hx, hxt⟩ ↦ hxt ▸ hx⟩
          · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
              Set.domRestrict_apply, Set.indicator_of_notMem ht, ht, h0, not_false_eq_true, or_true]
        rw [hpre_ind]; exact himg.union measurableSet_Icc.compl
      · have hpre_ind : ((Set.Icc (0 : ℝ) τ).indicator (fun t ↦ g (p, t))) ⁻¹' s =
            Subtype.val '' (((Set.Icc (0 : ℝ) τ).domRestrict (fun t ↦ g (p, t))) ⁻¹' s) := by
          ext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) τ
          · simp only [Set.mem_preimage, Set.mem_image, Set.domRestrict_apply,
              Set.indicator_of_mem ht]
            exact ⟨fun h ↦ ⟨⟨t, ht⟩, h, rfl⟩, fun ⟨_, hx, hxt⟩ ↦ hxt ▸ hx⟩
          · simp only [Set.mem_preimage, Set.mem_image, Set.domRestrict_apply,
              Set.indicator_of_notMem ht, h0]
            exact ⟨False.elim, fun ⟨x, _, hxt⟩ ↦ ht (hxt ▸ x.2)⟩
        rw [hpre_ind]; exact himg
    · have hslice : (fun t : ℝ ↦ g₀ (p, t)) = fun _ ↦ 0 := by ext t; simp [g₀, E, hp]
      rw [hslice]; exact measurable_const hs
  have hpair : ∀ p : S × S, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖g₀ (p, t)‖ ≤ C := by
    intro p
    by_cases hp : p.1 ≠ p.2
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont p hp)
      refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
      by_cases ht : t ∈ Set.Icc (0 : ℝ) τ
      · have hyE : (p, t) ∈ E := ⟨hp, ht⟩
        simp only [g₀, hyE, ↓reduceIte]; exact (hC t ht).trans (le_max_left _ _)
      · have hyE : (p, t) ∉ E := fun h ↦ ht h.2
        simp [g₀, hyE]
    · exact ⟨0, le_rfl, fun t ↦ by have hyE : (p, t) ∉ E := fun h ↦ hp h.1; simp [g₀, hyE]⟩
  choose C hC0 hC using hpair
  have hmap : (jumpTimeBaseMeasure S τ).map JumpTimeSpace.val =
      ((Measure.count : Measure (S × S)).prod volume).restrict E := by
    rw [jumpTimeBaseMeasure_def, hEmb.map_comap, hrange]
  have : IsFiniteMeasure (((Measure.count : Measure (S × S)).prod volume).restrict E) := by
    have := isFiniteMeasure_jumpTimeBaseMeasure S τ
    refine ⟨?_⟩
    rw [← hmap, Measure.map_apply hEmb.measurable MeasurableSet.univ]
    exact measure_lt_top _ _
  have hg₀_int : Integrable g₀ (((Measure.count : Measure (S × S)).prod volume).restrict E) :=
    Integrable.of_bound hg₀_meas.aestronglyMeasurable (∑ p : S × S, C p)
      (Filter.Eventually.of_forall fun ⟨p, t⟩ ↦
        (hC p t).trans (Finset.single_le_sum (fun q _ ↦ hC0 q) (Finset.mem_univ p)))
  have h1 : ∫ x : JumpTimeSpace S τ, g x.1 ∂(jumpTimeBaseMeasure S τ) =
      ∫ y in E, g₀ y ∂((Measure.count : Measure (S × S)).prod volume) := by
    simp_rw [hg₀_eq]
    rw [← hmap, integral_map hEmb.measurable.aemeasurable hg₀_meas.aestronglyMeasurable]
  rw [h1, ← integral_indicator (hrange ▸ hEmb.measurableSet_range)]
  have hind_eq : E.indicator g₀ = g₀ := by ext y; by_cases hy : y ∈ E <;> simp [g₀, hy]
  have hg₀_int_prod : Integrable g₀ ((Measure.count : Measure (S × S)).prod volume) :=
    hind_eq ▸ (integrable_indicator_iff (hrange ▸ hEmb.measurableSet_range)).mpr hg₀_int
  rw [hind_eq, MeasureTheory.integral_prod g₀ hg₀_int_prod, integral_fintype]
  · have hsum_eq : ∑ p : S × S, Measure.count.real {p} • ∫ t : ℝ, g₀ (p, t) =
        ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2), ∫ t in (0 : ℝ)..τ, g (p, t) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : S × S ↦ p.1 ≠ p.2)]
      have hzero : ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ ¬ p.1 ≠ p.2),
          Measure.count.real {p} • ∫ t : ℝ, g₀ (p, t) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpeq : ¬ p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hslice : (fun t : ℝ ↦ g₀ (p, t)) = fun _ ↦ 0 := by ext t; simp [g₀, E, hpeq]
        simp [hslice]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hslice_of_ne p (Finset.mem_filter.mp hp).2, Measure.real, Measure.count_singleton',
        ENNReal.toReal_one, one_smul, integral_indicator measurableSet_Icc,
        intervalIntegral.integral_of_le hτ, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
      exact MeasurableSet.of_discrete
    rw [hsum_eq]; simp_rw [intervalIntegral.integral_of_le hτ]
    exact (MeasureTheory.integral_finsetSum _ fun p hp ↦
      ((hg_cont p (Finset.mem_filter.mp hp).2).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self).symm
  · exact hg₀_int_prod.integral_prod_left

private lemma integrable_jumpTimeCoord_of_continuous {S : Type*} [Finite S] (τ : ℝ)
    (g : S → S → ℝ → ℝ) (hg : ∀ n m, Continuous (fun t ↦ g n m t)) :
    Integrable (fun x : JumpTimeSpace S τ ↦ g x.1.1.1 x.1.1.2 x.1.2)
      (jumpTimeBaseMeasure S τ) := by
  have : Fintype S := Fintype.ofFinite S
  have : IsFiniteMeasure (jumpTimeBaseMeasure S τ) := isFiniteMeasure_jumpTimeBaseMeasure S τ
  have hmeas := measurable_jumpTimeCoord τ g hg
  have hpair : ∀ p : S × S, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Set.Icc (0 : ℝ) τ, ‖g p.1 p.2 t‖ ≤ C := by
    intro p
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg p.1 p.2).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
  choose C hC0 hC using hpair
  exact Integrable.of_bound hmeas.aestronglyMeasurable (∑ p : S × S, C p)
    (Filter.Eventually.of_forall fun x ↦
      (hC x.1.1 x.1.2 x.2.2).trans (Finset.single_le_sum (fun q _ ↦ hC0 q) (Finset.mem_univ _)))

/-- Normalization `∫_0^τ dt ∑_{n ≠ m} P(n, m, t) = 1` (`IsProbabilityMeasure P`, eq. 369). -/
theorem isProbabilityMeasure_forwardJumpMeasure {S : Type*} [Fintype S]
    [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    IsProbabilityMeasure (forwardJumpMeasure Q p₀ τ) := by
  classical
  have hA : 0 < dynamicalActivity Q p₀ τ := dynamicalActivity_pos hQ hp₀ hτ hact
  refine ⟨?_⟩
  rw [forwardJumpMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  set w : JumpTimeSpace S τ → ℝ := fun x ↦
    probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
    div_nonneg (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) x.2.2.1 x.2.1) hA.le
  have hw_int : Integrable w (jumpTimeBaseMeasure S τ) :=
    integrable_jumpTimeCoord_of_continuous τ
      (fun n m t ↦ probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q p₀ n m).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hw_int (Filter.Eventually.of_forall hw_nn)]
  have hint_eq : ∫ x : JumpTimeSpace S τ, w x ∂(jumpTimeBaseMeasure S τ) = 1 := by
    rw [integral_jumpTimeBaseMeasure hτ.le
      (fun y : (S × S) × ℝ ↦ probFlux Q p₀ y.2 y.1.1 y.1.2 / dynamicalActivity Q p₀ τ)
      fun p _ ↦ ((continuous_probFlux Q p₀ p.1 p.2).div_const _).continuousOn]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, intervalIntegral.integral_mul_const,
      ← div_eq_mul_inv, ← dynamicalActivity_eq_integral_offDiag]
    exact div_self hA.ne'
  rw [hint_eq, ENNReal.ofReal_one]

/-- Normalization `IsProbabilityMeasure P†` for the time-reversed jump-time measure (eq. 369). -/
theorem isProbabilityMeasure_reverseJumpMeasure {S : Type*} [Fintype S]
    [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    IsProbabilityMeasure (reverseJumpMeasure Q p₀ τ) := by
  have := isProbabilityMeasure_forwardJumpMeasure hQ hp₀ hτ hact
  rw [reverseJumpMeasure_eq_map_swap]
  have := (measurable_jumpTimeSwap S τ).aemeasurable (μ := forwardJumpMeasure Q p₀ τ)
  infer_instance

/-- Symmetry `D(P ‖ P†) = D(P† ‖ P)` of Kullback–Leibler divergence between `P` and `P†`
(eq. 383), proved via the measurable swap involution `jumpTimeSwap`. -/
theorem klDiv_forwardJumpMeasure_reverseJumpMeasure_symm {S : Type*} [Fintype S]
    [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) =
      klDiv (reverseJumpMeasure Q p₀ τ) (forwardJumpMeasure Q p₀ τ) := by
  have := isProbabilityMeasure_forwardJumpMeasure hQ hp₀ hτ hact
  have := isProbabilityMeasure_reverseJumpMeasure hQ hp₀ hτ hact
  set P := forwardJumpMeasure Q p₀ τ
  set P_rev := reverseJumpMeasure Q p₀ τ
  have hrev : P_rev = P.map jumpTimeSwap := reverseJumpMeasure_eq_map_swap Q p₀ τ
  have hfwd : P = P_rev.map jumpTimeSwap := by
    rw [hrev, Measure.map_map (measurable_jumpTimeSwap S τ) (measurable_jumpTimeSwap S τ)]
    have hid : jumpTimeSwap (S := S) (τ := τ) ∘ jumpTimeSwap = id := by
      funext x; exact jumpTimeSwap_involutive x
    rw [hid, Measure.map_id]
  apply le_antisymm
  · calc klDiv P P_rev
        = klDiv (P_rev.map jumpTimeSwap) (P.map jumpTimeSwap) := by rw [← hfwd, ← hrev]
      _ ≤ klDiv P_rev P := klDiv_map_le P_rev P (measurable_jumpTimeSwap S τ)
  · calc klDiv P_rev P
        = klDiv (P.map jumpTimeSwap) (P_rev.map jumpTimeSwap) := by rw [← hrev, ← hfwd]
      _ ≤ klDiv P P_rev := klDiv_map_le P P_rev (measurable_jumpTimeSwap S τ)

private lemma ldb_flux_pos_iff {S : Type*} [Fintype S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {t τ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) τ) {n m : S} (hnm : n ≠ m) :
    0 < probFlux Q p₀ t n m ↔ 0 < probFlux Q p₀ t m n := by
  simp only [probFlux_def]
  rw [mul_pos_iff_of_pos_left (ctmcStateProb_pos hQ hp₀ ht.1 m),
    mul_pos_iff_of_pos_left (ctmcStateProb_pos hQ hp₀ ht.1 n)]
  exact hldb m n hnm.symm

private lemma ldb_flux_eq_zero_iff {S : Type*} [Fintype S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {t τ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) τ) {n m : S} (hnm : n ≠ m) :
    probFlux Q p₀ t n m = 0 ↔ probFlux Q p₀ t m n = 0 := by
  have h1 := probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) ht.1 hnm
  have h2 := probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) ht.1 hnm.symm
  have hiff := ldb_flux_pos_iff hQ hp₀ hldb ht hnm
  exact ⟨fun h0 ↦ by_contra fun hne ↦ (hiff.mpr (lt_of_le_of_ne h2 (Ne.symm hne))).ne' h0,
    fun h0 ↦ by_contra fun hne ↦ (hiff.mp (lt_of_le_of_ne h1 (Ne.symm hne))).ne' h0⟩

private lemma rnDeriv_forwardJumpMeasure {S : Type*} [Fintype S] [LinearOrder S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    (fun x ↦ ((forwardJumpMeasure Q p₀ τ).rnDeriv (jumpTimeBaseMeasure S τ) x).toReal) =ᵐ[
      jumpTimeBaseMeasure S τ] fun x ↦
        probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ := by
  have : IsFiniteMeasure (jumpTimeBaseMeasure S τ) := isFiniteMeasure_jumpTimeBaseMeasure S τ
  have hA : 0 < dynamicalActivity Q p₀ τ := dynamicalActivity_pos hQ hp₀ hτ hact
  have hmeas : Measurable (fun x : JumpTimeSpace S τ ↦
      probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ) :=
    measurable_jumpTimeCoord τ (fun n m t ↦ probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q p₀ n m).div_const _
  have h := (jumpTimeBaseMeasure S τ).rnDeriv_withDensity hmeas.ennreal_ofReal
  change (forwardJumpMeasure Q p₀ τ).rnDeriv (jumpTimeBaseMeasure S τ) =ᵐ[_] _ at h
  filter_upwards [h] with x hx
  rw [hx]
  exact ENNReal.toReal_ofReal
    (div_nonneg (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) x.2.2.1 x.2.1) hA.le)

private lemma rnDeriv_reverseJumpMeasure {S : Type*} [Fintype S] [LinearOrder S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    (fun x ↦ ((reverseJumpMeasure Q p₀ τ).rnDeriv (jumpTimeBaseMeasure S τ) x).toReal) =ᵐ[
      jumpTimeBaseMeasure S τ] fun x ↦
        probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ := by
  have : IsFiniteMeasure (jumpTimeBaseMeasure S τ) := isFiniteMeasure_jumpTimeBaseMeasure S τ
  have hA : 0 < dynamicalActivity Q p₀ τ := dynamicalActivity_pos hQ hp₀ hτ hact
  have hmeas : Measurable (fun x : JumpTimeSpace S τ ↦
      probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ) :=
    measurable_jumpTimeCoord τ (fun n m t ↦ probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q p₀ m n).div_const _
  have h := (jumpTimeBaseMeasure S τ).rnDeriv_withDensity hmeas.ennreal_ofReal
  change (reverseJumpMeasure Q p₀ τ).rnDeriv (jumpTimeBaseMeasure S τ) =ᵐ[_] _ at h
  filter_upwards [h] with x hx
  rw [hx]
  exact ENNReal.toReal_ofReal
    (div_nonneg (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) x.2.2.1 x.2.1.symm) hA.le)

private lemma klDiv_forwardJumpMeasure_reverseJumpMeasure_eq_ofReal {S : Type*} [Fintype S]
    [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) =
      ENNReal.ofReal ((1 / dynamicalActivity Q p₀ τ) * totalEntropyProd Q p₀ τ) ∧
    0 ≤ (1 / dynamicalActivity Q p₀ τ) * totalEntropyProd Q p₀ τ := by
  classical
  have := isProbabilityMeasure_forwardJumpMeasure hQ hp₀ hτ hact
  have := isProbabilityMeasure_reverseJumpMeasure hQ hp₀ hτ hact
  have := isFiniteMeasure_jumpTimeBaseMeasure S τ
  have hA : 0 < dynamicalActivity Q p₀ τ := dynamicalActivity_pos hQ hp₀ hτ hact
  set μ₀ := jumpTimeBaseMeasure S τ
  set wf : JumpTimeSpace S τ → ℝ := fun x ↦
    probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ
  set wr : JumpTimeSpace S τ → ℝ := fun x ↦
    probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ
  have hwf_nn : ∀ x, 0 ≤ wf x := fun x ↦
    div_nonneg (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) x.2.2.1 x.2.1) hA.le
  have hwr_nn : ∀ x, 0 ≤ wr x := fun x ↦
    div_nonneg (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) x.2.2.1 x.2.1.symm) hA.le
  have hwf_zero_iff : ∀ x, wf x = 0 ↔ wr x = 0 := fun x ↦ by
    simp only [wf, wr, div_eq_zero_iff, hA.ne', or_false]
    exact ldb_flux_eq_zero_iff hQ hp₀ hldb x.2.2 x.2.1
  have hwf_pos_iff : ∀ x, 0 < wf x ↔ 0 < wr x := fun x ↦ by
    simp only [wf, wr, div_pos_iff_of_pos_right hA]
    exact ldb_flux_pos_iff hQ hp₀ hldb x.2.2 x.2.1
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  set a := fDivSubgrad (fun t : ℝ ↦ t * Real.log t)
  have ha : ∀ u > 0, a * (u - 1) ≤ u * Real.log u := fun u hu ↦
    fDivSubgrad_spec hcvx (by simp) hu
  have hac_f : forwardJumpMeasure Q p₀ τ ≪ μ₀ := by
    rw [forwardJumpMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hac_r : reverseJumpMeasure Q p₀ τ ≪ μ₀ := by
    rw [reverseJumpMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hkl_lint : klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) =
      ∫⁻ x, perspectiveFDivIntegrand (fun t : ℝ ↦ t * Real.log t) a
        (wf x) (wr x) ∂μ₀ := by
    rw [← perspectiveFDiv_mul_log_eq_klDiv,
      perspectiveFDiv_eq_lintegral_of_ac hcvx hac_f hac_r]
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_forwardJumpMeasure hQ hp₀ hτ hact,
      rnDeriv_reverseJumpMeasure hQ hp₀ hτ hact] with x hxf hxr
    rw [hxf, hxr]
  set g_ent : JumpTimeSpace S τ → ℝ := fun x ↦
    wf x * Real.log (wf x / wr x) - a * (wf x - wr x)
  have hg_pt : ∀ x,
      perspectiveFDivIntegrand (fun t : ℝ ↦ t * Real.log t) a (wf x) (wr x) =
        ENNReal.ofReal (g_ent x) := by
    intro x
    rcases (hwf_nn x).eq_or_lt with hwf0 | hwf_pos
    · have hwr0 : wr x = 0 := (hwf_zero_iff x).mp hwf0.symm
      rw [← hwf0, hwr0, perspectiveFDivIntegrand_zero_zero]
      simp [g_ent, ← hwf0, hwr0]
    · have hwr_pos : 0 < wr x := (hwf_pos_iff x).mp hwf_pos
      rw [perspectiveFDivIntegrand_of_pos_of_pos _ a hwf_pos hwr_pos]
      congr 1
      dsimp [g_ent]
      have hmul : wr x * ((wf x / wr x) * Real.log (wf x / wr x)) =
          wf x * Real.log (wf x / wr x) := by field_simp [hwr_pos.ne']
      rw [hmul]
  have hg_nn : ∀ x, 0 ≤ g_ent x := by
    intro x
    rcases (hwf_nn x).eq_or_lt with hwf0 | hwf_pos
    · have hwr0 : wr x = 0 := (hwf_zero_iff x).mp hwf0.symm
      simp [g_ent, ← hwf0, hwr0]
    · have hwr_pos : 0 < wr x := (hwf_pos_iff x).mp hwf_pos
      have hmul := mul_le_mul_of_nonneg_left (ha (wf x / wr x) (div_pos hwf_pos hwr_pos)) hwr_pos.le
      have hlhs : wr x * (a * (wf x / wr x - 1)) = a * (wf x - wr x) := by field_simp [hwr_pos.ne']
      have hrhs : wr x * ((wf x / wr x) * Real.log (wf x / wr x)) =
          wf x * Real.log (wf x / wr x) := by field_simp [hwr_pos.ne']
      dsimp [g_ent]; linarith
  have hg_cont_pair : ∀ p : S × S, p.1 ≠ p.2 →
      ContinuousOn (fun t : ℝ ↦
        (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) *
          Real.log ((probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) /
            (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ))) (Set.Icc 0 τ) := by
    intro p hp
    by_cases hQ0 : Q p.2 p.1 = 0
    · have hzero : (fun t : ℝ ↦
          (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) *
            Real.log ((probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) /
              (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ))) = fun _ ↦ 0 := by
        ext t; simp [probFlux_def, hQ0]
      rw [hzero]; exact continuousOn_const
    · have hQ1_pos : 0 < Q p.2 p.1 := lt_of_le_of_ne (hQ.offDiag hp.symm) (Ne.symm hQ0)
      have hQ2_pos : 0 < Q p.1 p.2 := (hldb p.2 p.1 hp.symm).mp hQ1_pos
      refine (((continuous_probFlux Q p₀ p.1 p.2).div_const _).continuousOn).mul ?_
      refine Real.continuousOn_log.comp ?_ ?_
      · refine (((continuous_probFlux Q p₀ p.1 p.2).div_const _).continuousOn).div
          (((continuous_probFlux Q p₀ p.2 p.1).div_const _).continuousOn) ?_
        intro t ht
        exact (div_pos (mul_pos (ctmcStateProb_pos hQ hp₀ ht.1 p.1) hQ2_pos) hA).ne'
      · intro t ht
        simp only [mem_compl_iff, mem_singleton_iff]
        have hpos1 : 0 < probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ :=
          div_pos (mul_pos (ctmcStateProb_pos hQ hp₀ ht.1 p.2) hQ1_pos) hA
        have hpos2 : 0 < probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ :=
          div_pos (mul_pos (ctmcStateProb_pos hQ hp₀ ht.1 p.1) hQ2_pos) hA
        exact (div_pos hpos1 hpos2).ne'
  have hwf_int : Integrable wf μ₀ := integrable_jumpTimeCoord_of_continuous τ
    (fun n m t ↦ probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
    fun n m ↦ (continuous_probFlux Q p₀ n m).div_const _
  have hwr_int : Integrable wr μ₀ := integrable_jumpTimeCoord_of_continuous τ
    (fun n m t ↦ probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)
    fun n m ↦ (continuous_probFlux Q p₀ m n).div_const _
  have hlog_int : Integrable (fun x : JumpTimeSpace S τ ↦ wf x * Real.log (wf x / wr x)) μ₀ := by
    have hwf_meas := measurable_jumpTimeCoord τ
      (fun n m t ↦ probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q p₀ n m).div_const _
    have hwr_meas := measurable_jumpTimeCoord τ
      (fun n m t ↦ probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q p₀ m n).div_const _
    have hpair : ∀ p : S × S, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) τ,
        ‖(probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) *
          Real.log ((probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) /
            (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ))‖ ≤ C := by
      intro p
      by_cases hp : p.1 ≠ p.2
      · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont_pair p hp)
        exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
      · have hp' : p.1 = p.2 := not_not.mp hp
        exact ⟨0, le_rfl, fun _ _ ↦ by simp [hp']⟩
    choose C hC0 hC using hpair
    exact Integrable.of_bound
      (hwf_meas.mul (Real.measurable_log.comp (hwf_meas.div hwr_meas))).aestronglyMeasurable
      (∑ p : S × S, C p) (Filter.Eventually.of_forall fun x ↦
        (hC x.1.1 x.1.2 x.2.2).trans (Finset.single_le_sum (fun q _ ↦ hC0 q) (Finset.mem_univ _)))
  have hsub_int : Integrable (fun x : JumpTimeSpace S τ ↦ a * (wf x - wr x)) μ₀ :=
    (hwf_int.sub hwr_int).const_mul a
  have hg_int : Integrable g_ent μ₀ := hlog_int.sub hsub_int
  have hwf_mass : ∫ x, wf x ∂μ₀ = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hwf_nn) zero_le_one).mp (by
      rw [ofReal_integral_eq_lintegral_ofReal hwf_int (Filter.Eventually.of_forall hwf_nn),
        ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
      change forwardJumpMeasure Q p₀ τ Set.univ = ENNReal.ofReal 1
      rw [measure_univ, ENNReal.ofReal_one])
  have hwr_mass : ∫ x, wr x ∂μ₀ = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hwr_nn) zero_le_one).mp (by
      rw [ofReal_integral_eq_lintegral_ofReal hwr_int (Filter.Eventually.of_forall hwr_nn),
        ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
      change reverseJumpMeasure Q p₀ τ Set.univ = ENNReal.ofReal 1
      rw [measure_univ, ENNReal.ofReal_one])
  have hg_int_eq : ∫ x, g_ent x ∂μ₀ =
      (1 / dynamicalActivity Q p₀ τ) * totalEntropyProd Q p₀ τ := by
    change ∫ x, (wf x * Real.log (wf x / wr x) - a * (wf x - wr x)) ∂μ₀ = _
    rw [integral_sub hlog_int hsub_int, integral_const_mul,
      integral_sub hwf_int hwr_int, hwf_mass, hwr_mass, sub_self, mul_zero, sub_zero]
    rw [integral_jumpTimeBaseMeasure hτ.le
      (fun y : (S × S) × ℝ ↦
        (probFlux Q p₀ y.2 y.1.1 y.1.2 / dynamicalActivity Q p₀ τ) *
          Real.log ((probFlux Q p₀ y.2 y.1.1 y.1.2 / dynamicalActivity Q p₀ τ) /
            (probFlux Q p₀ y.2 y.1.2 y.1.1 / dynamicalActivity Q p₀ τ)))
      hg_cont_pair]
    have hint_congr : ∫ t in (0 : ℝ)..τ,
        ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2),
          (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) *
            Real.log ((probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) /
              (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ)) =
        ∫ t in (0 : ℝ)..τ, (1 / dynamicalActivity Q p₀ τ) *
          (∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
            (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
              Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hτ.le] at ht
      rw [sum_offDiag_eq_sum_lt_add (fun p : S × S ↦
        (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) *
          Real.log ((probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) /
            (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hdiv1 : (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) /
          (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) =
          probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1 := div_div_div_cancel_right₀ hA.ne' _ _
      have hdiv2 : (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) /
          (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) =
          probFlux Q p₀ t p.2 p.1 / probFlux Q p₀ t p.1 p.2 := div_div_div_cancel_right₀ hA.ne' _ _
      simp only [Prod.fst_swap, Prod.snd_swap, hdiv1, hdiv2]
      rcases (probFlux_nonneg hQ (fun i ↦ (hp₀ i).le) ht.1 hlt.ne).eq_or_lt with hK1 | hK1
      · have hK2 : probFlux Q p₀ t p.2 p.1 = 0 :=
          (ldb_flux_eq_zero_iff hQ hp₀ hldb ht hlt.ne).mp hK1.symm
        simp [← hK1, hK2]
      · have hK2 : 0 < probFlux Q p₀ t p.2 p.1 :=
          (ldb_flux_pos_iff hQ hp₀ hldb ht hlt.ne).mp hK1
        have hinv : probFlux Q p₀ t p.2 p.1 / probFlux Q p₀ t p.1 p.2 =
            (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)⁻¹ := (inv_div _ _).symm
        rw [hinv, Real.log_inv]; ring
    rw [hint_congr, intervalIntegral.integral_const_mul, ← totalEntropyProd_def]
  refine ⟨?_, hg_int_eq ▸ integral_nonneg hg_nn⟩
  rw [hkl_lint]
  simp_rw [hg_pt]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn), hg_int_eq]

/-- **Entropy production–KL divergence identity (`\label{tkur_1_6}`, eq. 380)**:
`Σ_τ = 𝒜_τ D(P ‖ P†)`. -/
theorem totalEntropyProd_eq_dynamicalActivity_mul_toReal_klDiv {S : Type*} [Fintype S]
    [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    totalEntropyProd Q p₀ τ =
      dynamicalActivity Q p₀ τ *
        (klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal := by
  have hA : 0 < dynamicalActivity Q p₀ τ := dynamicalActivity_pos hQ hp₀ hτ hact
  obtain ⟨hkl_eq, htot_nn⟩ :=
    klDiv_forwardJumpMeasure_reverseJumpMeasure_eq_ofReal hQ hp₀ hldb hτ hact
  rw [hkl_eq, ENNReal.toReal_ofReal htot_nn]
  field_simp [hA.ne']

/-- **Pseudo-entropy production–triangular discrimination identity (`\label{tkur_1_6}`, eq. 381)**:
`Σ_τ^{ps} = 2 𝒜_τ Δ(P, P†)`. -/
theorem pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc {S : Type*}
    [Fintype S] [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    pseudoEntropyProd Q p₀ τ =
      2 * dynamicalActivity Q p₀ τ *
        (triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal := by
  classical
  have := isProbabilityMeasure_forwardJumpMeasure hQ hp₀ hτ hact
  have := isProbabilityMeasure_reverseJumpMeasure hQ hp₀ hτ hact
  have := isFiniteMeasure_jumpTimeBaseMeasure S τ
  have hA : 0 < dynamicalActivity Q p₀ τ := dynamicalActivity_pos hQ hp₀ hτ hact
  set μ₀ := jumpTimeBaseMeasure S τ
  have hac_f : forwardJumpMeasure Q p₀ τ ≪ μ₀ := by
    rw [forwardJumpMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hac_r : reverseJumpMeasure Q p₀ τ ≪ μ₀ := by
    rw [reverseJumpMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have htd_int : (triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal =
      ∫ x : JumpTimeSpace S τ,
        (probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ -
          probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ) ^ 2 /
          (2 * (probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ +
            probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ)) ∂μ₀ := by
    rw [toReal_triangularDisc_eq_integral (by rw [measure_univ, measure_univ]) hac_f hac_r]
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_forwardJumpMeasure hQ hp₀ hτ hact,
      rnDeriv_reverseJumpMeasure hQ hp₀ hτ hact] with x hxf hxr
    rw [hxf, hxr]
  have htd_cont_pair : ∀ p : S × S, p.1 ≠ p.2 →
      ContinuousOn (fun t : ℝ ↦
        (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ -
          probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) ^ 2 /
          (2 * (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ +
            probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ))) (Set.Icc 0 τ) := by
    intro p hp
    by_cases hQ0 : Q p.2 p.1 = 0
    · have hQ0' : Q p.1 p.2 = 0 := by
        by_contra hne
        have hpos : 0 < Q p.1 p.2 := lt_of_le_of_ne (hQ.offDiag hp) (Ne.symm hne)
        exact absurd ((hldb p.2 p.1 hp.symm).mpr hpos).ne' (not_not.mpr hQ0)
      have hzero : (fun t : ℝ ↦
          (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ -
            probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) ^ 2 /
            (2 * (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ +
              probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ))) = fun _ ↦ 0 := by
        ext t; simp [probFlux_def, hQ0, hQ0']
      rw [hzero]; exact continuousOn_const
    · have hQ1_pos : 0 < Q p.2 p.1 := lt_of_le_of_ne (hQ.offDiag hp.symm) (Ne.symm hQ0)
      have hQ2_pos : 0 < Q p.1 p.2 := (hldb p.2 p.1 hp.symm).mp hQ1_pos
      refine (((((continuous_probFlux Q p₀ p.1 p.2).div_const _).sub
        ((continuous_probFlux Q p₀ p.2 p.1).div_const _)).pow 2).continuousOn).div
        ((continuous_const.mul (((continuous_probFlux Q p₀ p.1 p.2).div_const _).add
          ((continuous_probFlux Q p₀ p.2 p.1).div_const _))).continuousOn) ?_
      intro t ht
      have hpos1 : 0 < probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ :=
        div_pos (mul_pos (ctmcStateProb_pos hQ hp₀ ht.1 p.2) hQ1_pos) hA
      have hpos2 : 0 < probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ :=
        div_pos (mul_pos (ctmcStateProb_pos hQ hp₀ ht.1 p.1) hQ2_pos) hA
      linarith
  rw [htd_int, integral_jumpTimeBaseMeasure hτ.le
    (fun y : (S × S) × ℝ ↦
      (probFlux Q p₀ y.2 y.1.1 y.1.2 / dynamicalActivity Q p₀ τ -
        probFlux Q p₀ y.2 y.1.2 y.1.1 / dynamicalActivity Q p₀ τ) ^ 2 /
        (2 * (probFlux Q p₀ y.2 y.1.1 y.1.2 / dynamicalActivity Q p₀ τ +
          probFlux Q p₀ y.2 y.1.2 y.1.1 / dynamicalActivity Q p₀ τ)))
    htd_cont_pair]
  have hint_congr : ∫ t in (0 : ℝ)..τ,
      ∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2),
        (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ -
          probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) ^ 2 /
          (2 * (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ +
            probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ)) =
      ∫ t in (0 : ℝ)..τ, (1 / dynamicalActivity Q p₀ τ) *
        (∑ p ∈ Finset.univ.filter (fun p : S × S ↦ p.1 < p.2),
          (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 /
            jumpFreq Q p₀ t p.1 p.2) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [sum_offDiag_eq_sum_lt_add (fun p : S × S ↦
      (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ -
        probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) ^ 2 /
        (2 * (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ +
          probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap, jumpFreq_def]
    by_cases hsum0 : probFlux Q p₀ t p.1 p.2 + probFlux Q p₀ t p.2 p.1 = 0
    · have hsum0' : probFlux Q p₀ t p.2 p.1 + probFlux Q p₀ t p.1 p.2 = 0 := by linarith
      have hden1 : 2 * (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ +
          probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) = 0 := by
        rw [← add_div, hsum0, zero_div, mul_zero]
      have hden2 : 2 * (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ +
          probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) = 0 := by
        rw [← add_div, hsum0', zero_div, mul_zero]
      simp [hden1, hden2, hsum0]
    · have hsum0' : probFlux Q p₀ t p.2 p.1 + probFlux Q p₀ t p.1 p.2 ≠ 0 := fun h ↦
        hsum0 (by linarith)
      have hden1 : 2 * (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ +
          probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) ≠ 0 := by
        rw [← add_div]; exact mul_ne_zero two_ne_zero (div_ne_zero hsum0 hA.ne')
      have hden2 : 2 * (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ +
          probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) ≠ 0 := by
        rw [← add_div]; exact mul_ne_zero two_ne_zero (div_ne_zero hsum0' hA.ne')
      field_simp [hA.ne', hsum0, hsum0', hden1, hden2]
      ring
  rw [hint_congr, intervalIntegral.integral_const_mul, pseudoEntropyProd_def]
  field_simp [hA.ne']

end JumpTimeMeasures

/-! ### 4. Binary KL divergence, unified thermodynamic-kinetic inequality, and witness -/

section UnifiedInequality

/-- Standard Kullback–Leibler generator `f(t) := t ln t` (eq. 383). -/
noncomputable def klGen (t : ℝ) : ℝ := t * Real.log t

/-- Definitional unfolding of `klGen`. -/
theorem klGen_def (t : ℝ) : klGen t = t * Real.log t := by rfl

/-- Normalization `klGen 1 = 0`. -/
@[simp]
theorem klGen_one : klGen 1 = 0 := by simp [klGen_def]

/-- Strict convexity of `klGen` on `(0, ∞)`. -/
theorem strictConvexOn_klGen : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) klGen :=
  Real.strictConvexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))

/-- Differentiability of `klGen` on `(0, ∞)`. -/
theorem differentiableOn_klGen : DifferentiableOn ℝ klGen (Set.Ioi (0 : ℝ)) := fun _ hx ↦
  (differentiableAt_id.mul (Real.differentiableAt_log hx.ne')).differentiableWithinAt

private lemma hasDerivAt_klGen {x : ℝ} (hx : 0 < x) : HasDerivAt klGen (Real.log x + 1) x :=
  ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).congr_deriv
    (by simp [mul_inv_cancel₀ hx.ne'])

/-- Second differentiability: `deriv klGen` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_deriv_klGen : DifferentiableOn ℝ (deriv klGen) (Set.Ioi (0 : ℝ)) :=
  (DifferentiableOn.congr (fun _ hx ↦
    ((Real.differentiableAt_log hx.ne').add (differentiableAt_const _)).differentiableWithinAt)
    fun _ hx ↦ (hasDerivAt_klGen hx).deriv)

private lemma binaryFDivReal_klGen_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    binaryFDivReal klGen t = t * Real.log ((1 + t) / (1 - t)) := by
  rw [binaryFDivReal_def, klGen_def, klGen_def]
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  rw [show (1 - t) / (1 + t) = ((1 + t) / (1 - t))⁻¹ from (inv_div _ _).symm, Real.log_inv]
  field_simp [h1mt.ne', h1pt.ne']; ring

/-- **Closed-form binary KL divergence (eq. 383)**:
`g(t) = binaryFDivReal klGen t = t ln((1 + t) / (1 - t))` for `t ∈ [0, 1)`. -/
theorem binaryFDivReal_klGen {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    binaryFDivReal klGen t = t * Real.log ((1 + t) / (1 - t)) :=
  binaryFDivReal_klGen_of_mem_Ioo ⟨by linarith, ht1⟩

private lemma hasDerivAt_one_sub_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t :=
  ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).congr_deriv (by simp)

private lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hratio : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
    refine (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) h1mt.ne').congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, id_eq]; field_simp [h1mt.ne']; ring
  refine ((Real.hasDerivAt_log (div_pos h1pt h1mt).ne').comp t hratio).congr_deriv ?_
  field_simp [h1mt.ne', h1pt.ne', h1mt2]; ring

private lemma hasDerivAt_binaryFDivReal_klGen {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (binaryFDivReal klGen)
      (Real.log ((1 + t) / (1 - t)) + 2 * t / (1 - t ^ 2)) t := by
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have hcongr : binaryFDivReal klGen =ᶠ[𝓝 t] fun s : ℝ ↦ s * Real.log ((1 + s) / (1 - s)) :=
    eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ binaryFDivReal_klGen_of_mem_Ioo hs
  refine (((hasDerivAt_id t).mul (hasDerivAt_log_one_add_div_one_sub ht)).congr_of_eventuallyEq
    hcongr).congr_deriv ?_
  simp only [id_eq, one_mul]; field_simp [h1mt2]

/-- Closed-form ratio `g'(t) / t = (1 / t) ln((1 + t) / (1 - t)) + 2 / (1 - t^2)` for
`t ∈ (0, 1)` (eq. 383). -/
theorem deriv_binaryFDivReal_klGen_div_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (binaryFDivReal klGen) t / t =
      Real.log ((1 + t) / (1 - t)) / t + 2 / (1 - t ^ 2) := by
  rw [(hasDerivAt_binaryFDivReal_klGen ⟨by linarith [ht.1], ht.2⟩).deriv]
  field_simp [ht.1.ne']

/-- **Monotonicity condition for binary KL divergence (eq. 383)**:
`t ↦ g'(t) / t` is monotone non-decreasing on `(0, 1)`. -/
theorem monotoneOn_deriv_binaryFDivReal_klGen_div :
    MonotoneOn (fun t ↦ deriv (binaryFDivReal klGen) t / t) (Set.Ioo (0 : ℝ) 1) := by
  set h : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) / t + 2 / (1 - t ^ 2)
  set ψ : ℝ → ℝ := fun t ↦
    2 * t / (1 - t ^ 2) + 4 * t ^ 3 / (1 - t ^ 2) ^ 2 - Real.log ((1 + t) / (1 - t))
  have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ψ (16 * t ^ 2 / (1 - t ^ 2) ^ 3) t := by
    intro t ht
    have ht_sym : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have ht1 : HasDerivAt (fun s : ℝ ↦ 2 * s / (1 - s ^ 2))
        (2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2) t := by
      refine (((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)).div
        (hasDerivAt_one_sub_sq t) h1mt2).congr_deriv ?_
      simp only [Pi.mul_apply, id_eq]; field_simp [h1mt2]; ring
    have ht2 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 / (1 - s ^ 2) ^ 2)
        ((12 * t ^ 2 + 4 * t ^ 4) / (1 - t ^ 2) ^ 3) t := by
      refine (((hasDerivAt_const t (4 : ℝ)).mul ((hasDerivAt_id t).pow 3)).div
        ((hasDerivAt_one_sub_sq t).pow 2) (pow_ne_zero 2 h1mt2)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply, id_eq]; field_simp [h1mt2]; ring
    refine ((ht1.add ht2).sub (hasDerivAt_log_one_add_div_one_sub ht_sym)).congr_deriv ?_
    field_simp [h1mt2]; ring
  have hψ_cont : ContinuousOn ψ (Set.Ico (0 : ℝ) 1) := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    exact (((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_id.pow 2)) h1mt2).add
      ((continuousAt_const.mul (continuousAt_id.pow 3)).div
        ((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2) (pow_ne_zero 2 h1mt2)) |>.sub
      ((Real.continuousAt_log (div_pos h1pt h1mt).ne').comp
        (f := fun s : ℝ ↦ (1 + s) / (1 - s))
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) h1mt.ne'))).continuousWithinAt
  have hψ_mono : StrictMonoOn ψ (Set.Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hψ_cont fun t ht ↦ ?_
    rw [interior_Ico] at ht; rw [(hψ_deriv t ht).deriv]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos ht.1))
      (pow_pos (by nlinarith [ht.1, ht.2]) 3)
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (ψ t / t ^ 2) t := by
    intro t ht
    have ht_sym : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hterm1 : HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s)) / s)
        ((2 / (1 - t ^ 2) * t - Real.log ((1 + t) / (1 - t))) / t ^ 2) t :=
      ((hasDerivAt_log_one_add_div_one_sub ht_sym).div (hasDerivAt_id t) ht.1.ne').congr_deriv
        (by simp only [id_eq, mul_one])
    have hterm2 : HasDerivAt (fun s : ℝ ↦ 2 / (1 - s ^ 2)) (4 * t / (1 - t ^ 2) ^ 2) t := by
      refine ((hasDerivAt_const t (2 : ℝ)).div (hasDerivAt_one_sub_sq t) h1mt2).congr_deriv ?_
      field_simp [h1mt2]; ring
    refine (hterm1.add hterm2).congr_deriv ?_
    dsimp [ψ]; field_simp [ht.1.ne', h1mt2]; ring
  have hh_mono : MonotoneOn h (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun _ ht ↦
        (hh_deriv _ (by simpa [interior_Ioo] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioo] at ht; rw [(hh_deriv t ht).deriv]
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ_pos : 0 < ψ t := hψ0 ▸ hψ_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1
    exact div_nonneg hψ_pos.le (sq_nonneg t)
  exact hh_mono.congr fun _ ht ↦ (deriv_binaryFDivReal_klGen_div_eq ht).symm

private lemma perspectiveFDiv_klGen_eq_klDiv {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    perspectiveFDiv klGen P Q = klDiv P Q :=
  perspectiveFDiv_mul_log_eq_klDiv P Q

private lemma binaryFDiv_klGen_one_eq_top : binaryFDiv klGen 1 = ⊤ := by
  rw [binaryFDiv_def, perspectiveFDiv_klGen_eq_klDiv]
  refine klDiv_of_not_ac fun hac ↦ ?_
  have hr : binaryMeasureRight 1 ({false} : Set Bool) = 0 := by
    rw [binaryMeasureRight_def,
      bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by decide) rfl,
      ENNReal.coe_eq_zero]
    ext
    simp [unitInterval.coe_symm_eq]
  have hl := hac hr
  have hl1 : binaryMeasureLeft 1 ({false} : Set Bool) = 1 := by
    rw [binaryMeasureLeft_def,
      bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by decide) rfl,
      ENNReal.coe_eq_one]
    ext
    simp [unitInterval.coe_symm_eq]
  rw [hl1] at hl
  exact one_ne_zero hl

private lemma binaryFDiv_klGen_sqrt_pseudo_le_klDiv {S : Type*} [Fintype S]
    [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    binaryFDiv klGen
        (Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ))) ≤
      klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) := by
  have := isProbabilityMeasure_forwardJumpMeasure hQ hp₀ hτ hact
  have := isProbabilityMeasure_reverseJumpMeasure hQ hp₀ hτ hact
  have hA : 0 < dynamicalActivity Q p₀ τ := dynamicalActivity_pos hQ hp₀ hτ hact
  have hth1 := symmFDiv_ge_binaryFDiv_sqrt_triangularDisc strictConvexOn_klGen klGen_one
    differentiableOn_klGen differentiableOn_deriv_klGen monotoneOn_deriv_binaryFDivReal_klGen_div
    (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)
  rw [symmFDiv_def, perspectiveFDiv_klGen_eq_klDiv, perspectiveFDiv_klGen_eq_klDiv,
    ← klDiv_forwardJumpMeasure_reverseJumpMeasure_symm hQ hp₀ hτ hact,
    ENNReal.add_div, ENNReal.add_halves] at hth1
  have harg : (triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal =
      pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ) := by
    rw [pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc
      hQ hp₀ hldb hτ hact]
    field_simp [hA.ne']
  rwa [harg] at hth1

private lemma sqrt_pseudoEntropyProd_div_lt_one {S : Type*} [Fintype S]
    [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ)) < 1 := by
  have := isProbabilityMeasure_forwardJumpMeasure hQ hp₀ hτ hact
  have := isProbabilityMeasure_reverseJumpMeasure hQ hp₀ hτ hact
  have hA : 0 < dynamicalActivity Q p₀ τ := dynamicalActivity_pos hQ hp₀ hτ hact
  have hle : Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ)) ≤ 1 := by
    rw [pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc
      hQ hp₀ hldb hτ hact,
      show 2 * dynamicalActivity Q p₀ τ *
        (triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal /
        (2 * dynamicalActivity Q p₀ τ) =
        (triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal by
        field_simp [hA.ne'], Real.sqrt_le_one]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (triangularDisc_le_one (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ))
  refine lt_of_le_of_ne hle fun hr1 ↦ ?_
  have hth1 := binaryFDiv_klGen_sqrt_pseudo_le_klDiv hQ hp₀ hldb hτ hact
  rw [hr1, binaryFDiv_klGen_one_eq_top, top_le_iff,
    (klDiv_forwardJumpMeasure_reverseJumpMeasure_eq_ofReal hQ hp₀ hldb hτ hact).1] at hth1
  exact ENNReal.ofReal_ne_top hth1

/-- **Unified Thermodynamic-Kinetic Inequality (`ENNReal` form, eq. 385)**:
`ENNReal.ofReal 𝒜_τ * binaryFDiv klGen (√(Σ_τ^{ps} / (2 𝒜_τ))) ≤ ENNReal.ofReal Σ_τ`. -/
theorem ennreal_unified_thermo_kinetic_ineq {S : Type*} [Fintype S]
    [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    ENNReal.ofReal (dynamicalActivity Q p₀ τ) *
        binaryFDiv klGen (Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ))) ≤
      ENNReal.ofReal (totalEntropyProd Q p₀ τ) := by
  rw [totalEntropyProd_eq_dynamicalActivity_mul_toReal_klDiv hQ hp₀ hldb hτ hact,
    ENNReal.ofReal_mul (dynamicalActivity_pos hQ hp₀ hτ hact).le, ENNReal.ofReal_toReal (by
      rw [(klDiv_forwardJumpMeasure_reverseJumpMeasure_eq_ofReal hQ hp₀ hldb hτ hact).1]
      exact ENNReal.ofReal_ne_top)]
  exact mul_le_mul_right (binaryFDiv_klGen_sqrt_pseudo_le_klDiv hQ hp₀ hldb hτ hact) _

/-- **Unified Thermodynamic-Kinetic Inequality (eq. 385)**:
`𝒜_τ g(√(Σ_τ^{ps} / (2 𝒜_τ))) ≤ Σ_τ`, where `g(t) = t ln((1 + t) / (1 - t))` is the binary
Kullback–Leibler divergence. -/
theorem unified_thermo_kinetic_ineq {S : Type*} [Fintype S]
    [LinearOrder S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {τ : ℝ} (hτ : 0 < τ) (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    dynamicalActivity Q p₀ τ *
        binaryFDivReal klGen
          (Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ))) ≤
      totalEntropyProd Q p₀ τ := by
  have hth1 := binaryFDiv_klGen_sqrt_pseudo_le_klDiv hQ hp₀ hldb hτ hact
  rw [binaryFDiv_eq_ofReal_binaryFDivReal strictConvexOn_klGen.convexOn klGen_one
    (Real.sqrt_nonneg _) (sqrt_pseudoEntropyProd_div_lt_one hQ hp₀ hldb hτ hact)] at hth1
  rw [totalEntropyProd_eq_dynamicalActivity_mul_toReal_klDiv hQ hp₀ hldb hτ hact]
  refine mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal ?_).mp hth1)
    (dynamicalActivity_pos hQ hp₀ hτ hact).le
  rw [(klDiv_forwardJumpMeasure_reverseJumpMeasure_eq_ofReal hQ hp₀ hldb hτ hact).1]
  exact ENNReal.ofReal_ne_top

/-- Concrete asymmetric 2-state Markov generator `Q = !![-1, 1; 2, -2]` witnessing non-vacuity
of the thermodynamic-kinetic inequality. -/
def thermoWitnessGenerator : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 2, -2]

/-- Uniform initial distribution `p₀ = (1 / 2, 1 / 2)` on `Fin 2`. -/
noncomputable def thermoWitnessInitProb : Fin 2 → ℝ := fun _ ↦ 1 / 2

private lemma thermoWitnessGenerator_isMarkovGenerator :
    thermoWitnessGenerator.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [thermoWitnessGenerator] at hij ⊢
  · fin_cases i <;> simp [thermoWitnessGenerator, Fin.sum_univ_two]

private lemma pseudoEntropyProd_thermoWitness_pos :
    0 < pseudoEntropyProd thermoWitnessGenerator thermoWitnessInitProb 1 := by
  have hQ := thermoWitnessGenerator_isMarkovGenerator
  have hp₀ : ∀ i : Fin 2, 0 < thermoWitnessInitProb i := fun _ ↦ by simp [thermoWitnessInitProb]
  rw [pseudoEntropyProd_def]
  refine mul_pos zero_lt_two ?_
  have hfilt : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
  simp only [hfilt, Finset.sum_singleton]
  set φ : ℝ → ℝ := fun t ↦
    (probFlux thermoWitnessGenerator thermoWitnessInitProb t 0 1 -
      probFlux thermoWitnessGenerator thermoWitnessInitProb t 1 0) ^ 2 /
      jumpFreq thermoWitnessGenerator thermoWitnessInitProb t 0 1
  have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < jumpFreq thermoWitnessGenerator thermoWitnessInitProb t 0 1 := fun t ht ↦ by
    rw [jumpFreq_def, probFlux_def, probFlux_def]
    linarith [mul_pos (ctmcStateProb_pos hQ hp₀ ht.1 1) (show (0 : ℝ) < thermoWitnessGenerator 1 0
      by simp [thermoWitnessGenerator]), mul_pos (ctmcStateProb_pos hQ hp₀ ht.1 0)
      (show (0 : ℝ) < thermoWitnessGenerator 0 1 by simp [thermoWitnessGenerator])]
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    ((((continuous_probFlux _ _ 0 1).sub (continuous_probFlux _ _ 1 0)).pow 2).continuousOn).div
      (continuous_jumpFreq _ _ 0 1).continuousOn fun t ht ↦ (hden_pos t ht).ne'
  have hφ0 : 0 < φ 0 := by
    dsimp [φ]; rw [jumpFreq_def, probFlux_def, probFlux_def, ctmcStateProb_zero, ctmcStateProb_zero]
    norm_num [thermoWitnessGenerator, thermoWitnessInitProb]
  exact intervalIntegral.integral_pos zero_lt_one hφ_cont
    (fun t ht ↦ div_nonneg (sq_nonneg _) (hden_pos t ⟨ht.1.le, ht.2⟩).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hφ0⟩

/-- **Non-vacuity witness**: the 2-state Markov jump process with `Q = !![-1, 1; 2, -2]`,
`p₀ = (1/2, 1/2)`, and `τ = 1` satisfies all hypotheses of Section 4.2 with strictly positive
dynamical activity, pseudo-entropy production, and total entropy production. -/
theorem exists_nonvacuous_thermo_kinetic_witness :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (p₀ : Fin 2 → ℝ),
      Q.IsMarkovGenerator ∧ (∀ i, 0 < p₀ i) ∧ ∑ i, p₀ i = 1 ∧
      (∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m)) ∧ (∃ m n, m ≠ n ∧ 0 < Q m n) ∧
      0 < dynamicalActivity Q p₀ 1 ∧ 0 < pseudoEntropyProd Q p₀ 1 ∧
      0 < totalEntropyProd Q p₀ 1 := by
  have hQ := thermoWitnessGenerator_isMarkovGenerator
  have hp₀ : ∀ i : Fin 2, 0 < thermoWitnessInitProb i := fun _ ↦ by simp [thermoWitnessInitProb]
  have hldb : ∀ m n : Fin 2, m ≠ n →
      (0 < thermoWitnessGenerator m n ↔ 0 < thermoWitnessGenerator n m) := fun m n hne ↦ by
    fin_cases m <;> fin_cases n <;> simp [thermoWitnessGenerator] at hne ⊢
  have hact : ∃ m n : Fin 2, m ≠ n ∧ 0 < thermoWitnessGenerator m n :=
    ⟨0, 1, by decide, by simp [thermoWitnessGenerator]⟩
  have hA := dynamicalActivity_pos hQ hp₀ zero_lt_one hact
  have h_ps := pseudoEntropyProd_thermoWitness_pos
  refine ⟨thermoWitnessGenerator, thermoWitnessInitProb, hQ, hp₀,
    by simp [thermoWitnessInitProb], hldb, hact, hA, h_ps, ?_⟩
  have hr_pos : 0 < Real.sqrt (pseudoEntropyProd thermoWitnessGenerator thermoWitnessInitProb 1 /
      (2 * dynamicalActivity thermoWitnessGenerator thermoWitnessInitProb 1)) :=
    Real.sqrt_pos.mpr (div_pos h_ps (mul_pos zero_lt_two hA))
  have hg_pos : 0 < binaryFDivReal klGen (Real.sqrt
      (pseudoEntropyProd thermoWitnessGenerator thermoWitnessInitProb 1 /
        (2 * dynamicalActivity thermoWitnessGenerator thermoWitnessInitProb 1))) := by
    rw [← binaryFDivReal_zero klGen_one]
    exact (strictMonoOn_binaryFDivReal strictConvexOn_klGen differentiableOn_klGen)
      ⟨le_rfl, zero_lt_one⟩
      ⟨hr_pos.le, sqrt_pseudoEntropyProd_div_lt_one hQ hp₀ hldb zero_lt_one hact⟩ hr_pos
  exact lt_of_lt_of_le (mul_pos hA hg_pos)
    (unified_thermo_kinetic_ineq hQ hp₀ hldb zero_lt_one hact)

end UnifiedInequality

end Papers.arxiv_2210_09571
