module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Górecki, Alberto Riccardi, Lorenzo
   Maccone, "Quantum metrology of noisy spreading channels", arXiv:2208.09386,
   https://arxiv.org/abs/2208.09386, DOI: https://doi.org/10.1103/PhysRevLett.129.240503.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09386.FisherInfo
public import Papers.arxiv_2208_09386.QuantumFisher
public import Papers.arxiv_2208_09386.SpreadingChannel
public import Papers.arxiv_2208_09386.BosonicMode
public import Papers.arxiv_2208_09386.OpticalMetrology
public import Papers.arxiv_2208_09386.SqueezedMetrology
public import Papers.arxiv_2208_09386.QuadratureMoments
public import Papers.arxiv_2208_09386.RayleighCurse

import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Joint Non-Vacuity Witnesses for `arXiv:2208.09386`

This module constructs unconditional, concrete, non-degenerate intended-domain witnesses
simultaneously inhabiting all hypotheses of the paper's main theorems:

* `qubit_spreading_witness`: a non-degenerate `Fin 2` qubit spreading channel with Pauli-`Z`
  generator `G = diag(1, -1)`, `|+⟩` probe, and uniform two-point unitary mixture
  `{I, R_{π/4}}`, jointly inhabiting `spreadingChannel_selfProjection_isBigO`,
  `classicalFisherInfo_spectralPOVM_eq_quantumFisherInfo`, and `quantumFisherInfo_pureUnitary`.
* `appendixA_concrete_witness`: concrete evaluation of the Appendix A discontinuity family at
  `α = 1/2` (`F_Q = 16/3`) and `α = 0` (`F_Q = 0`) with right-limit `4`.
* `optical_metrology_concrete_witness`: concrete non-degenerate optical witnesses for the `N = 2`
  Fock state (`F̄_Q = 20`, 5× quantum advantage over coherent state `|1 + i⟩`, zero overlap,
  Rayleigh's curse) and the `r = 1` squeezed vacuum (unique global MLE for `(3, 2)` counts,
  small-`α` self-projection optimality, Rayleigh's curse).
* `bernoulli_cramer_rao_witness`: concrete `M = 3` i.i.d. Bernoulli model at `α = 1/3` jointly
  inhabiting `cramer_rao_rmse_iid`.
-/

public section

namespace Papers.arxiv_2208_09386

open MeasureTheory Complex Filter Topology Cslib.Quantum
open scoped Matrix Real Topology

/-- Pauli-`Z` generator `diag(1, -1)` on `Fin 2`. -/
noncomputable def witnessPauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), -1]

/-- Probe state `|+⟩ = (|0⟩ + |1⟩) / √2` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def witnessPlusState : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]

/-- Two-element unitary family `{I, R_{π/4}}` on `Fin 2`, where `R_{π/4} |+⟩ = |1⟩`. -/
noncomputable def witnessUnitaryFamily : Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false => 1
  | true =>
    !![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), -((Real.sqrt 2 : ℝ)⁻¹ : ℂ);
       ((Real.sqrt 2 : ℝ)⁻¹ : ℂ),  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]

/-- Uniform probability measure on `Bool` (`1/2` weight on `false` and `true`). -/
noncomputable def witnessBoolMeasure : Measure Bool :=
  (ENNReal.ofReal (1 / 2)) • Measure.dirac false +
    (ENNReal.ofReal (1 / 2)) • Measure.dirac true

/-- `witnessBoolMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_witnessBoolMeasure :
    IsProbabilityMeasure witnessBoolMeasure := by
  refine ⟨?_⟩
  simp only [witnessBoolMeasure, add_apply, smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- **Concrete non-degenerate qubit spreading-channel witness**: jointly inhabits all hypotheses of
`spreadingChannel_selfProjection_isBigO`, `quantumFisherInfo_pureUnitary`, and
`classicalFisherInfo_spectralPOVM_eq_quantumFisherInfo` with `F̄_Q = 2 > 0` and pure-state
`F_Q = 4`. -/
theorem qubit_spreading_witness :
    IsProbabilityMeasure witnessBoolMeasure ∧
    ∃ (hG : witnessPauliZ.IsHermitian) (hψ : ‖witnessPlusState‖ = 1),
      (∀ b, witnessUnitaryFamily b ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ i j, Measurable fun b ↦ witnessUnitaryFamily b i j) ∧
      spreadingAvgQFI witnessBoolMeasure witnessPauliZ witnessUnitaryFamily witnessPlusState = 2 ∧
      ((fun α ↦
          binaryFisherInfo
            (spreadingSurvivalProb witnessBoolMeasure hG witnessUnitaryFamily witnessPlusState) α -
          2) =O[𝓝[>] (0 : ℝ)] id) ∧
      (∀ α : ℝ,
        classicalFisherInfo
          (fun k t ↦
            (spectralPOVM (isSLD_pureUnitarySLD hG hψ α).isHermitian).densityProb
              (unitaryPureState hG witnessPlusState t) k) α = 4) := by
  let _ : IsProbabilityMeasure witnessBoolMeasure := isProbabilityMeasure_witnessBoolMeasure
  have hG : witnessPauliZ.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessPauliZ, Matrix.conjTranspose_apply]
  have hs2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2c : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, ← sq, hs2]
    push_cast; rfl
  have hnorm_s2 : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), inv_pow, hs2]
  have hψ : ‖witnessPlusState‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [witnessPlusState, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, hnorm_s2]
    norm_num
  have hU_unitary (b : Bool) : witnessUnitaryFamily b ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    cases b
    · exact one_mem _
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessUnitaryFamily, Matrix.mul_apply, Fin.sum_univ_two, hs2c] <;>
        ring
  have hU_meas (i j : Fin 2) : Measurable fun b ↦ witnessUnitaryFamily b i j :=
    measurable_of_countable _
  have hvar_false : matrixVariance witnessPauliZ (applyMatrix (witnessUnitaryFamily false)
      witnessPlusState) = 1 := by
    have hv : applyMatrix (witnessUnitaryFamily false) witnessPlusState = witnessPlusState := by
      ext i; simp [applyMatrix_ofLp, witnessUnitaryFamily]
    rw [hv, matrixVariance_eq, matrixExpect_eq, matrixExpect_eq]
    have h1 : star witnessPlusState.ofLp ⬝ᵥ (witnessPauliZ *ᵥ witnessPlusState.ofLp) = 0 := by
      simp [witnessPlusState, witnessPauliZ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have h2 : star witnessPlusState.ofLp ⬝ᵥ
        ((witnessPauliZ * witnessPauliZ) *ᵥ witnessPlusState.ofLp) = 1 := by
      simp only [witnessPlusState, witnessPauliZ, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        Pi.star_apply, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        mul_one, mul_neg, neg_neg, zero_mul, add_zero, zero_add, one_mul]
      rw [hs2c]
      norm_num
    rw [h1, h2]
    norm_num
  have hvar_true : matrixVariance witnessPauliZ (applyMatrix (witnessUnitaryFamily true)
      witnessPlusState) = 0 := by
    have hv : (applyMatrix (witnessUnitaryFamily true) witnessPlusState).ofLp =
        ![(0 : ℂ), (1 : ℂ)] := by
      ext i
      fin_cases i <;>
        simp [applyMatrix_ofLp, witnessUnitaryFamily, witnessPlusState, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hs2c]
      norm_num
    rw [matrixVariance_eq, matrixExpect_eq, matrixExpect_eq, hv]
    simp [witnessPauliZ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have havg : spreadingAvgQFI witnessBoolMeasure witnessPauliZ witnessUnitaryFamily
      witnessPlusState = 2 := by
    rw [spreadingAvgQFI_eq_integral, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hm_t : witnessBoolMeasure.real {true} = 1 / 2 := by
      simp [Measure.real, witnessBoolMeasure]
    have hm_f : witnessBoolMeasure.real {false} = 1 / 2 := by
      simp [Measure.real, witnessBoolMeasure]
    rw [smul_eq_mul, smul_eq_mul, hm_t, hm_f, hvar_true, hvar_false]
    norm_num
  have hF_pos : 0 < spreadingAvgQFI witnessBoolMeasure witnessPauliZ witnessUnitaryFamily
      witnessPlusState := by rw [havg]; norm_num
  have hbigO := spreadingChannel_selfProjection_isBigO hG hU_unitary hU_meas hψ hF_pos
  rw [havg] at hbigO
  refine ⟨isProbabilityMeasure_witnessBoolMeasure, hG, hψ, hU_unitary, hU_meas, havg, hbigO,
    fun α ↦ ?_⟩
  rw [classicalFisherInfo_spectralPOVM_eq_quantumFisherInfo
    (isDensityMatrix_unitaryPureState hG hψ α).posSemidef (isSLD_pureUnitarySLD hG hψ α),
    quantumFisherInfo_pureUnitary hG hψ α]
  have hvar0 : matrixVariance witnessPauliZ witnessPlusState = 1 := by
    have hv : applyMatrix (witnessUnitaryFamily false) witnessPlusState = witnessPlusState := by
      ext i; simp [applyMatrix_ofLp, witnessUnitaryFamily]
    rwa [← hv]
  rw [hvar0]
  norm_num

/-- **Concrete non-degenerate Appendix A witness**: evaluates the discontinuity example
`ρ_α = α² |0⟩⟨0| + (1 - α²) |1⟩⟨1|` at `α = 1/2` (`F_Q = 16/3`) and `α = 0` (`F_Q = 0`) together
with its nonzero right-limit `lim_{α → 0⁺} F_Q(ρ_α) = 4`. -/
theorem appendixA_concrete_witness :
    IsDensityMatrix (appendixAState (1 / 2)) ∧
    IsSLD appendixAState (appendixASLD (1 / 2)) (1 / 2) ∧
    quantumFisherInfo (appendixAState (1 / 2)) (appendixASLD (1 / 2)) = 16 / 3 ∧
    quantumFisherInfo (appendixAState 0) 0 = 0 ∧
    Tendsto (fun α ↦ quantumFisherInfo (appendixAState α) (appendixASLD α))
      (𝓝[>] (0 : ℝ)) (𝓝 4) := by
  have hmem : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have h1 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h2 : 1 - (1 / 2 : ℝ) ^ 2 ≠ 0 := by norm_num
  refine ⟨isDensityMatrix_appendixAState hmem, isSLD_appendixASLD h1 h2, ?_,
    appendixA_qfi_at_zero 0 appendixA_isSLD_zero, appendixA_tendsto_four⟩
  rw [appendixA_qfi_eq h1 h2]
  norm_num

/-- **Concrete non-degenerate optical metrology witness**: simultaneously verifies the `N = 2`
Fock state (`F̄_Q = 20`, 5× quantum advantage over `|1 + i⟩`, zero-overlap point, Rayleigh's curse)
and the `r = 1` squeezed vacuum (unique global MLE for `(m₀, m₁) = (3, 2)`, asymptotic
self-projection optimality, Rayleigh's curse). -/
theorem optical_metrology_concrete_witness :
    bosonicMeanPhoton (fockSchwartz 2) = 2 ∧
    dispAvgQFI (fockSchwartz 2) = 20 ∧
    dispAvgQFI (fockSchwartz 2) / dispAvgQFI (coherentSchwartz (1 + Complex.I)) = 5 ∧
    (∃ α₀ : ℝ, 0 < α₀ ∧ fockOverlap 2 α₀ = 0) ∧
    Tendsto (fun α ↦ continuousFisherInfo
        (fun x t ↦ phaseAvgQuadratureDensity (fockSchwartz 2) t x) α)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
    (∃! α_ML : ℝ, 0 < α_ML ∧
      squeezedAvgOverlap 1 α_ML = (3 : ℝ) / ((3 : ℝ) + (2 : ℝ)) ∧
      ∀ α : ℝ, 0 ≤ α → α ≠ α_ML →
        binomialLikelihood 3 2 (squeezedAvgOverlap 1 α) <
          binomialLikelihood 3 2 (squeezedAvgOverlap 1 α_ML)) ∧
    ((fun α ↦ binaryFisherInfo (squeezedAvgOverlap 1) α - 8 * (Real.sinh 1 ^ 2 + 1 / 2))
      =O[𝓝[>] (0 : ℝ)] id) ∧
    Tendsto (fun α ↦ continuousFisherInfo
        (fun x t ↦ phaseAvgQuadratureDensity (squeezedVacuumSchwartz 1) t x) α)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨α₀, hα₀, h0, _⟩ := fock_overlap_has_zero_and_not_antitone (by norm_num : 1 ≤ 2)
  refine ⟨bosonicMeanPhoton_fock 2, ?_, ?_, ⟨α₀, hα₀, h0⟩, rayleigh_curse_fock 2,
    squeezedAvgOverlap_unique_mle 1 (by norm_num : 0 < 3) (by norm_num : 0 < 2),
    squeezed_selfProjection_isBigO 1, rayleigh_curse_squeezedVacuum 1⟩
  · rw [dispAvgQFI_fock]; norm_num
  · rw [quantum_advantage_fock_qfi_ratio, bosonicMeanPhoton_fock]; norm_num

/-- **Concrete non-degenerate `M = 3` i.i.d. Cramér–Rao witness**: for a Bernoulli model
`p(false | t) = t`, `p(true | t) = 1 - t` at `α = 1/3`, the empirical frequency estimator
`T(x) = (1/3) ∑ k, 1_{x_k = false}` is unbiased near `1/3` and satisfies `cramer_rao_rmse_iid`
with `F_C(1/3) = 9/2`. -/
theorem bernoulli_cramer_rao_witness :
    let p : Bool → ℝ → ℝ := fun b t ↦ bif b then 1 - t else t
    let T : (Fin 3 → Bool) → ℝ := fun x ↦ (∑ k : Fin 3, if x k then (0 : ℝ) else 1) / 3
    classicalFisherInfo p (1 / 3) = 9 / 2 ∧
    1 / (Real.sqrt 3 * Real.sqrt (classicalFisherInfo p (1 / 3))) ≤
      Real.sqrt (∑ x : Fin 3 → Bool, (T x - 1 / 3) ^ 2 * iidDist 3 p x (1 / 3)) := by
  intro p T
  have hdp_f : deriv (p false) (1 / 3) = 1 := by
    have : p false = fun t ↦ t := rfl
    rw [this]; exact (hasDerivAt_id' (1 / 3 : ℝ)).deriv
  have hdp_t : deriv (p true) (1 / 3) = -1 := by
    have : p true = fun t ↦ 1 - t := rfl
    rw [this]
    have hd := (hasDerivAt_const (1 / 3 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (1 / 3 : ℝ))
    rw [hd.deriv]
    norm_num
  have hF : classicalFisherInfo p (1 / 3) = 9 / 2 := by
    rw [classicalFisherInfo_eq_sum, Fintype.sum_bool, hdp_f, hdp_t]
    simp [p]
    norm_num
  refine ⟨hF, ?_⟩
  let p' : Bool → ℝ → ℝ := fun b t ↦ max 0 (min 1 (p b t))
  have hagree : ∀ᶠ t in 𝓝 (1 / 3 : ℝ), ∀ b : Bool, p' b t = p b t := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)
      (show (1 / 3 : ℝ) < 1 by norm_num)] with t ht b
    cases b <;> simp only [p', p, Bool.cond_false, Bool.cond_true]
    · rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
    · rw [min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
  have hp'_nonneg (b : Bool) (t : ℝ) : 0 ≤ p' b t := le_max_left _ _
  have hp'_sum : ∀ᶠ t in 𝓝 (1 / 3 : ℝ), ∑ b : Bool, p' b t = 1 := by
    filter_upwards [hagree] with t ht
    rw [Fintype.sum_bool, ht true, ht false]
    simp [p]
  have hp'_diff (b : Bool) : DifferentiableAt ℝ (p' b) (1 / 3) := by
    have heq : p' b =ᶠ[𝓝 (1 / 3 : ℝ)] p b := hagree.mono fun t ht ↦ ht b
    refine heq.differentiableAt_iff.mpr ?_
    cases b
    · exact (hasDerivAt_id' (1 / 3 : ℝ)).differentiableAt
    · exact ((hasDerivAt_const (1 / 3 : ℝ) (1 : ℝ)).fun_sub
        (hasDerivAt_id' (1 / 3 : ℝ))).differentiableAt
  have hF_eq : classicalFisherInfo p' (1 / 3) = classicalFisherInfo p (1 / 3) := by
    rw [classicalFisherInfo_eq_sum, classicalFisherInfo_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have heq : p' b =ᶠ[𝓝 (1 / 3 : ℝ)] p b := hagree.mono fun t ht ↦ ht b
    rw [heq.deriv_eq, heq.self_of_nhds]
  have hunbiased : ∀ᶠ t in 𝓝 (1 / 3 : ℝ), ∑ x : Fin 3 → Bool, T x * iidDist 3 p' x t = t := by
    filter_upwards [hagree] with t ht
    have hiid_eq (x : Fin 3 → Bool) : iidDist 3 p' x t = ∏ k : Fin 3, p (x k) t := by
      rw [iidDist_eq_prod]
      exact Finset.prod_congr rfl fun k _ ↦ ht (x k)
    simp_rw [hiid_eq]
    have hsum_single (k : Fin 3) :
        ∑ x : Fin 3 → Bool, (if x k then (0 : ℝ) else 1) * ∏ j : Fin 3, p (x j) t = t := by
      let g : Fin 3 → Bool → ℝ := fun j b ↦ (if j = k then (if b then 0 else 1) else 1) * p b t
      have hfac (x : Fin 3 → Bool) :
          (if x k then (0 : ℝ) else 1) * ∏ j : Fin 3, p (x j) t = ∏ j : Fin 3, g j (x j) := by
        dsimp only [g]
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_ite_eq']
      simp_rw [hfac]
      rw [← Fintype.prod_sum g]
      have hval (j : Fin 3) : (∑ b : Bool, g j b) = if j = k then t else 1 := by
        dsimp only [g]
        split_ifs with hjk
        · rw [Fintype.sum_bool]; simp [p]
        · rw [Fintype.sum_bool]; simp [p]
      simp_rw [hval]
      simp
    calc
      ∑ x : Fin 3 → Bool, T x * ∏ j : Fin 3, p (x j) t
        = (∑ x : Fin 3 → Bool, ∑ k : Fin 3,
            (if x k then (0 : ℝ) else 1) * ∏ j : Fin 3, p (x j) t) / 3 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [T]
          rw [div_mul_eq_mul_div, Finset.sum_mul]
      _ = (∑ k : Fin 3, ∑ x : Fin 3 → Bool,
            (if x k then (0 : ℝ) else 1) * ∏ j : Fin 3, p (x j) t) / 3 := by
          rw [Finset.sum_comm]
      _ = t := by simp_rw [hsum_single]; simp
  have hcr := cramer_rao_rmse_iid (M := 3) (by norm_num) hp'_nonneg hp'_sum hp'_diff hunbiased
    (by rw [hF_eq, hF]; norm_num)
  rw [hF_eq] at hcr
  have hiid_at (x : Fin 3 → Bool) : iidDist 3 p' x (1 / 3) = iidDist 3 p x (1 / 3) := by
    rw [iidDist_eq_prod, iidDist_eq_prod]
    exact Finset.prod_congr rfl fun k _ ↦ hagree.self_of_nhds (x k)
  simpa only [hiid_at, Nat.cast_ofNat] using hcr

end Papers.arxiv_2208_09386
