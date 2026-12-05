module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Chong He, Shaodan
   Ma, Wen Chen, "Joint Active and Passive Beamforming Design for IRS-Aided
   Radar-Communication", arXiv:2203.14532 (v1), https://arxiv.org/abs/2203.14532. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14532.SystemModel
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Topology.Order.IntermediateValue

/-!
# Case I Penalty-Based Algorithm and Subproblem Optimality

Formalizes the penalty decomposition `(P2)` and `(P2_penalty)`, all three inner-layer block
subproblems, dual boundedness characterizations (with boundary repairs), KKT optimality, outer
penalty decay, termination indicator, and inner-layer monotone descent for Case I from Section III
and Appendix B of Hua et al. (`arXiv:2203.14532v1`).

## Main declarations

- `(P2)` and `(P2_penalty)`: `IsP2UserSinrFeasible`, `IsP2RadarFeasible`, `IsP2Coupling`,
  `IsP2Feasible`, `IsP2PenaltyFeasible`, `penaltyObj`.
- Beamformer subproblem: `optBeamformerMatrix`, `optBeamformer`, `optBeamformerMatrix_posDef`,
  `penaltyObj_optBeamformer_le`, `eq_optBeamformer_of_penaltyObj_le`.
- Phase subproblem & Erratum: `phaseQueryVec`, `phaseResidual`, `optPhaseCorrected`,
  `optPhasePaper`, `optPhaseCorrected_min_penalty2`, `optPhasePaper_counterexample`.
- `x` subproblem: `lagrangian2`, `optAuxX`, `caseI_lemma2_bddBelow_iff`,
  `caseI_lemma2_boundary_counterexample`, `optAuxXBoundary`, `optAuxXSol`, `optAuxXSol_optimal`.
- `y` subproblem: `lagrangian3`, `optAuxY`, `gamma3`, `optLam3`, `optAuxYSol`,
  `caseI_lemma3_bddBelow_iff`, `caseI_lemma3_boundary_counterexample`, `optAuxYSol_optimal`.
- Outer loop & descent: `outerPenaltySeq`, `terminationIndicator`, `phaseUpdateSweep`,
  `optAuxXBlock`, `alg1_inner_monotone_descent`.
-/

public section

namespace Papers.arxiv_2203_14532

open scoped ComplexConjugate ComplexOrder Matrix

section

variable {K L M Nt Nr : ℕ}

/-! ### Problem `(P2)` and Penalty Formulation `(P2_penalty)` -/

/-- Auxiliary per-user SINR constraint `\eqref{P2_const1}` for block `xk : Fin K → ℂ`. -/
def IsP2UserSinrFeasible (ch : IrsRadcomChannels K L M Nt Nr) (k : Fin K) (xk : Fin K → ℂ) :
    Prop :=
  ch.commSinrMin k ≤ ‖xk k‖ ^ 2 / ((∑ i ∈ Finset.univ.erase k, ‖xk i‖ ^ 2) + ch.noiseVar)
lemma isP2UserSinrFeasible_def (ch : IrsRadcomChannels K L M Nt Nr) (k : Fin K)
    (xk : Fin K → ℂ) : IsP2UserSinrFeasible ch k xk = (ch.commSinrMin k ≤
      ‖xk k‖ ^ 2 / ((∑ i ∈ Finset.univ.erase k, ‖xk i‖ ^ 2) + ch.noiseVar)) := by rfl
@[simp, grind =] lemma isP2UserSinrFeasible_iff {ch : IrsRadcomChannels K L M Nt Nr}
    {k : Fin K} {xk : Fin K → ℂ} : IsP2UserSinrFeasible ch k xk ↔ ch.commSinrMin k ≤
      ‖xk k‖ ^ 2 / ((∑ i ∈ Finset.univ.erase k, ‖xk i‖ ^ 2) + ch.noiseVar) := by rfl

/-- Cleared-denominator characterization of `\eqref{P2_const1}` under positive noise variance. -/
theorem isP2UserSinrFeasible_iff_mul {ch : IrsRadcomChannels K L M Nt Nr} (hσ : 0 < ch.noiseVar)
    {k : Fin K} {xk : Fin K → ℂ} : IsP2UserSinrFeasible ch k xk ↔
      ch.commSinrMin k * ((∑ i ∈ Finset.univ.erase k, ‖xk i‖ ^ 2) + ch.noiseVar) ≤ ‖xk k‖ ^ 2 := by
  have hden : 0 < (∑ i ∈ Finset.univ.erase k, ‖xk i‖ ^ 2) + ch.noiseVar := by positivity
  rw [isP2UserSinrFeasible_iff, le_div_iff₀ hden]

/-- Auxiliary radar SINR constraint `\eqref{P2_const2}` on `{y_i^c}`. -/
def IsP2RadarFeasible (ch : IrsRadcomChannels K L M Nt Nr)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : Prop :=
  ch.radarSinrMin * ch.noiseVar ≤ ∑ i : Fin K, ‖y i‖ ^ 2
lemma isP2RadarFeasible_def (ch : IrsRadcomChannels K L M Nt Nr)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    IsP2RadarFeasible ch y = (ch.radarSinrMin * ch.noiseVar ≤ ∑ i : Fin K, ‖y i‖ ^ 2) := by rfl
@[simp, grind =] lemma isP2RadarFeasible_iff {ch : IrsRadcomChannels K L M Nt Nr}
    {y : Fin K → EuclideanSpace ℂ (Fin Nr)} :
    IsP2RadarFeasible ch y ↔ ch.radarSinrMin * ch.noiseVar ≤ ∑ i : Fin K, ‖y i‖ ^ 2 := by rfl

/-- Auxiliary equality coupling `\eqref{P2_const3}` between beamformers, channels, and `(x, y)`. -/
def IsP2Coupling (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : Prop :=
  (∀ k i : Fin K, inner ℂ (effUserChannel ch v k) (wc i) = x k i) ∧
    ∀ i : Fin K, WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) = y i
lemma isP2Coupling_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : IsP2Coupling ch v wc x y =
      ((∀ k i : Fin K, inner ℂ (effUserChannel ch v k) (wc i) = x k i) ∧
        ∀ i : Fin K, WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) = y i) := by rfl
@[simp, grind =] lemma isP2Coupling_iff {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {x : Fin K → Fin K → ℂ}
    {y : Fin K → EuclideanSpace ℂ (Fin Nr)} : IsP2Coupling ch v wc x y ↔
      (∀ k i : Fin K, inner ℂ (effUserChannel ch v k) (wc i) = x k i) ∧
        ∀ i : Fin K, WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) = y i := by rfl

/-- Feasibility predicate for reformulated problem `\eqref{P2}` (`ISACV4.tex:269-277`). -/
def IsP2Feasible (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : Prop :=
  isUnitModulus v ∧ (∀ k : Fin K, IsP2UserSinrFeasible ch k (x k)) ∧
    IsP2RadarFeasible ch y ∧ IsP2Coupling ch v wc x y
lemma isP2Feasible_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : IsP2Feasible ch v wc x y = (isUnitModulus v ∧
      (∀ k : Fin K, IsP2UserSinrFeasible ch k (x k)) ∧
      IsP2RadarFeasible ch y ∧ IsP2Coupling ch v wc x y) := by rfl
@[simp, grind =] lemma isP2Feasible_iff {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {x : Fin K → Fin K → ℂ}
    {y : Fin K → EuclideanSpace ℂ (Fin Nr)} : IsP2Feasible ch v wc x y ↔ isUnitModulus v ∧
      (∀ k : Fin K, IsP2UserSinrFeasible ch k (x k)) ∧
      IsP2RadarFeasible ch y ∧ IsP2Coupling ch v wc x y := by rfl

/-- Feasibility predicate for penalized problem `\eqref{P2_penalty}` (`ISACV4.tex:280-285`). -/
def IsP2PenaltyFeasible (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (x : Fin K → Fin K → ℂ) (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : Prop :=
  isUnitModulus v ∧ (∀ k : Fin K, IsP2UserSinrFeasible ch k (x k)) ∧ IsP2RadarFeasible ch y
lemma isP2PenaltyFeasible_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (x : Fin K → Fin K → ℂ) (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    IsP2PenaltyFeasible ch v x y = (isUnitModulus v ∧
      (∀ k : Fin K, IsP2UserSinrFeasible ch k (x k)) ∧ IsP2RadarFeasible ch y) := by rfl
@[simp, grind =] lemma isP2PenaltyFeasible_iff {ch : IrsRadcomChannels K L M Nt Nr}
    {v : Fin M → ℂ} {x : Fin K → Fin K → ℂ} {y : Fin K → EuclideanSpace ℂ (Fin Nr)} :
    IsP2PenaltyFeasible ch v x y ↔ isUnitModulus v ∧
      (∀ k : Fin K, IsP2UserSinrFeasible ch k (x k)) ∧ IsP2RadarFeasible ch y := by rfl

section
variable (ch : IrsRadcomChannels K L M Nt Nr)

/-- Objective function `\eqref{P2_penalty_obj}` of the penalized problem with coefficient `ρ`. -/
noncomputable def penaltyObj (ρ : ℝ) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : ℝ :=
  (∑ k : Fin K, ‖wc k‖ ^ 2) + (1 / (2 * ρ)) *
    ((∑ k : Fin K, ∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - x k i‖ ^ 2) +
      ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - y i‖ ^ 2)
lemma penaltyObj_def (ρ : ℝ) (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    penaltyObj ch ρ v wc x y = (∑ k : Fin K, ‖wc k‖ ^ 2) + (1 / (2 * ρ)) *
      ((∑ k : Fin K, ∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - x k i‖ ^ 2) +
        ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - y i‖ ^ 2) := by rfl

/-- Nonnegativity of `penaltyObj` when `0 ≤ ρ`. -/
theorem penaltyObj_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : 0 ≤ penaltyObj ch ρ v wc x y := by
  rw [penaltyObj_def]; positivity

/-- Trace identity `(A R Aᴴ).trace.re = ∑ i, ‖A w_{c,i}‖²` when `wr = 0`. -/
theorem trace_target_txCovariance_noRadar (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    (ch.targetMatrix * txCovariance wc 0 * ch.targetMatrixᴴ).trace.re =
      ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2 := by
  have htx : txCovariance wc (0 : Fin Nt → EuclideanSpace ℂ (Fin Nt)) =
      ∑ i : Fin K, outerVec (wc i) := by simp [txCovariance_def]
  rw [htx, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : ch.targetMatrix * outerVec (wc i) * ch.targetMatrixᴴ =
      outerVec (WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)) := by
    ext r s; simp only [Matrix.mul_apply, outerVec_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hmul, outerVec_trace_re]

/-- Total transmit power when radar beamformers vanish. -/
theorem totalTxPower_noRadar (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    totalTxPower wc 0 = ∑ k : Fin K, ‖wc k‖ ^ 2 := by simp [totalTxPower_def]

/-- Equivalence between `IsCaseIFeasibleNoRadar` and `IsP2Feasible` given `IsP2Coupling`. -/
theorem isCaseIFeasibleNoRadar_iff_isP2Feasible (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) (hcoupl : IsP2Coupling ch v wc x y) :
    IsCaseIFeasibleNoRadar ch v wc ↔ IsP2Feasible ch v wc x y := by
  rw [isCaseIFeasibleNoRadar_iff, isCaseIFeasible_iff, isP2Feasible_iff]
  have hy : y = fun i ↦ WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) :=
    funext fun i ↦ (hcoupl.2 i).symm
  refine ⟨fun ⟨hv, hsinr, hrad⟩ ↦ ⟨hv, fun k ↦ ?_, ?_, hcoupl⟩,
    fun ⟨hv, hsinr, hrad, _⟩ ↦ ⟨hv, fun k ↦ ?_, ?_⟩⟩
  · simpa [commSinr_def, hcoupl.1] using hsinr k
  · rwa [isP2RadarFeasible_iff, hy, ← trace_target_txCovariance_noRadar ch wc]
  · simpa [commSinr_def, hcoupl.1] using hsinr k
  · rw [trace_target_txCovariance_noRadar ch wc]; simpa [hy] using hrad

/-- Existential equivalence between `IsCaseIFeasibleNoRadar` and `(P2)` feasibility. -/
theorem isCaseIFeasibleNoRadar_iff_exists_isP2Feasible (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    IsCaseIFeasibleNoRadar ch v wc ↔ ∃ x y, IsP2Feasible ch v wc x y :=
  ⟨fun h ↦ ⟨_, _, (isCaseIFeasibleNoRadar_iff_isP2Feasible ch v wc _ _
    ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩).mp h⟩,
   fun ⟨x, y, h⟩ ↦ (isCaseIFeasibleNoRadar_iff_isP2Feasible ch v wc x y h.2.2.2).mpr h⟩

/-- Splitting `(P2)` feasibility into `(P2_penalty)` feasibility and coupling equality. -/
theorem isP2Feasible_iff_isP2PenaltyFeasible_and_coupling (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    IsP2Feasible ch v wc x y ↔ IsP2PenaltyFeasible ch v x y ∧ IsP2Coupling ch v wc x y := by
  simp only [isP2Feasible_iff, isP2PenaltyFeasible_iff, and_assoc]

/-- Under coupling equality, `penaltyObj` equals `totalTxPower wc 0`. -/
theorem penaltyObj_eq_totalTxPower_of_coupling (ρ : ℝ) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) (hcoupl : IsP2Coupling ch v wc x y) :
    penaltyObj ch ρ v wc x y = totalTxPower wc 0 := by
  simp [penaltyObj_def, totalTxPower_noRadar, hcoupl.1, hcoupl.2]

/-! ### Transmit Beamformer Subproblem `\eqref{P2_penalty_1}` -/

/-- Matrix `I_{N_t} + (1 / (2ρ)) (∑_k h_k h_k^H + A^H A)` in `\eqref{optimalbeamform1}`. -/
noncomputable def optBeamformerMatrix (ρ : ℝ) (v : Fin M → ℂ) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  1 + ((1 / (2 * ρ) : ℝ) : ℂ) •
    ((∑ k : Fin K, outerVec (effUserChannel ch v k)) + ch.targetMatrixᴴ * ch.targetMatrix)
lemma optBeamformerMatrix_def (ρ : ℝ) (v : Fin M → ℂ) : optBeamformerMatrix ch ρ v = 1 +
    ((1 / (2 * ρ) : ℝ) : ℂ) • ((∑ k : Fin K, outerVec (effUserChannel ch v k)) +
      ch.targetMatrixᴴ * ch.targetMatrix) := by rfl

/-- Closed-form transmit beamformer `\eqref{optimalbeamform1}` solving `\eqref{P2_penalty_1}`. -/
noncomputable def optBeamformer (ρ : ℝ) (v : Fin M → ℂ) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : Fin K → EuclideanSpace ℂ (Fin Nt) :=
  fun i ↦ WithLp.toLp 2 (((1 / (2 * ρ) : ℝ) : ℂ) • ((optBeamformerMatrix ch ρ v)⁻¹ *ᵥ
    ((∑ k : Fin K, x k i • (effUserChannel ch v k).ofLp) + ch.targetMatrixᴴ *ᵥ (y i).ofLp)))
lemma optBeamformer_def (ρ : ℝ) (v : Fin M → ℂ) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : optBeamformer ch ρ v x y = fun i ↦ WithLp.toLp 2
      (((1 / (2 * ρ) : ℝ) : ℂ) • ((optBeamformerMatrix ch ρ v)⁻¹ *ᵥ
        ((∑ k : Fin K, x k i • (effUserChannel ch v k).ofLp) +
          ch.targetMatrixᴴ *ᵥ (y i).ofLp))) := by rfl
@[simp, grind =] lemma optBeamformer_apply (ρ : ℝ) (v : Fin M → ℂ) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) (i : Fin K) :
    optBeamformer ch ρ v x y i = WithLp.toLp 2 (((1 / (2 * ρ) : ℝ) : ℂ) •
      ((optBeamformerMatrix ch ρ v)⁻¹ *ᵥ ((∑ k : Fin K, x k i • (effUserChannel ch v k).ofLp) +
        ch.targetMatrixᴴ *ᵥ (y i).ofLp))) := by rfl

/-- Positive definiteness (hence invertibility) of `optBeamformerMatrix` for `0 < ρ`. -/
theorem optBeamformerMatrix_posDef {ρ : ℝ} (hρ : 0 < ρ) (v : Fin M → ℂ) :
    (optBeamformerMatrix ch ρ v).PosDef := by
  have hpsd := (Matrix.posSemidef_sum Finset.univ fun k _ ↦
    outerVec_posSemidef (effUserChannel ch v k)).add
    (Matrix.posSemidef_conjTranspose_mul_self ch.targetMatrix)
  have hsm : ((1 / (2 * ρ) : ℝ) : ℂ) • ((∑ k : Fin K, outerVec (effUserChannel ch v k)) +
      ch.targetMatrixᴴ * ch.targetMatrix) = (1 / (2 * ρ)) •
      ((∑ k : Fin K, outerVec (effUserChannel ch v k)) + ch.targetMatrixᴴ * ch.targetMatrix) := by
    ext i j; simp [Complex.real_smul]; ring
  rw [optBeamformerMatrix_def, hsm]
  exact Matrix.PosDef.one.add_posSemidef (hpsd.smul (by positivity))

private lemma herm_quad_re_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (a b : Fin n → ℂ) : (star a ⬝ᵥ M *ᵥ b).re = (star b ⬝ᵥ M *ᵥ a).re := by
  have hstar : star (star a ⬝ᵥ M *ᵥ b) = star b ⬝ᵥ M *ᵥ a := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
      star_star]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : star (M i j) = M j i := by
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq j) i
    rw [hij]; ring
  rw [← hstar, Complex.star_def, Complex.conj_re]

private lemma complex_norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_sq_inner_sub_expand {n : ℕ} (h u : EuclideanSpace ℂ (Fin n)) (z : ℂ) :
    ‖inner ℂ h u - z‖ ^ 2 = (star u.ofLp ⬝ᵥ outerVec h *ᵥ u.ofLp).re -
      2 * (star u.ofLp ⬝ᵥ (z • h.ofLp)).re + ‖z‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_inner_symm h u, outerVec_quadForm_re, Complex.inner]
  have hdot : z * star (inner ℂ h u) = star u.ofLp ⬝ᵥ (z • h.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
      star_star, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← Complex.star_def, hdot]

private lemma norm_sq_mulVec_sub_expand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) (y : EuclideanSpace ℂ (Fin m)) :
    ‖WithLp.toLp 2 (A *ᵥ u.ofLp) - y‖ ^ 2 = (star u.ofLp ⬝ᵥ (Aᴴ * A) *ᵥ u.ofLp).re -
      2 * (star u.ofLp ⬝ᵥ (Aᴴ *ᵥ y.ofLp)).re + ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real]
  have h1 : ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 = (star u.ofLp ⬝ᵥ (Aᴴ * A) *ᵥ u.ofLp).re := by
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [complex_norm_sq_eq_re, ← Complex.re_sum]; congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : inner ℝ (WithLp.toLp 2 (A *ᵥ u.ofLp)) y = (star u.ofLp ⬝ᵥ (Aᴴ *ᵥ y.ofLp)).re := by
    rw [PiLp.inner_apply]; simp only [Complex.inner, ← Complex.star_def, ← Complex.re_sum]
    congr 1; simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]

private lemma norm_sq_euclid_eq_quad_one {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) :
    ‖u‖ ^ 2 = (star u.ofLp ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ u.ofLp).re := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ complex_norm_sq_eq_re (u i)

/-- Completing-the-square identity for the beamformer subproblem `\eqref{P2_penalty_1}`. -/
theorem penaltyObj_eq_optBeamformer_add {ρ : ℝ} (hρ : 0 < ρ) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    penaltyObj ch ρ v wc x y = penaltyObj ch ρ v (optBeamformer ch ρ v x y) x y +
      ∑ i : Fin K, (star ((wc - optBeamformer ch ρ v x y) i).ofLp ⬝ᵥ
        optBeamformerMatrix ch ρ v *ᵥ ((wc - optBeamformer ch ρ v x y) i).ofLp).re := by
  let Mmat := optBeamformerMatrix ch ρ v; let w0 := optBeamformer ch ρ v x y
  have hMpd := optBeamformerMatrix_posDef ch hρ v; let c : ℝ := 1 / (2 * ρ)
  have hMinv : Mmat * Mmat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Mmat (isUnit_iff_ne_zero.mpr hMpd.det_pos.ne')
  let rhs : Fin K → Fin Nt → ℂ := fun i ↦
    (∑ k : Fin K, x k i • (effUserChannel ch v k).ofLp) + ch.targetMatrixᴴ *ᵥ (y i).ofLp
  have hMw0 (i : Fin K) : Mmat *ᵥ (w0 i).ofLp = (c : ℂ) • rhs i := by
    rw [show (w0 i).ofLp = (c : ℂ) • (Mmat⁻¹ *ᵥ rhs i) from rfl, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
  have hterm (i : Fin K) (u : EuclideanSpace ℂ (Fin Nt)) :
      ‖u‖ ^ 2 + c * ((∑ k : Fin K, ‖inner ℂ (effUserChannel ch v k) u - x k i‖ ^ 2) +
          ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ u.ofLp) - y i‖ ^ 2) =
        (star u.ofLp ⬝ᵥ Mmat *ᵥ u.ofLp).re - 2 * (star u.ofLp ⬝ᵥ ((c : ℂ) • rhs i)).re +
          c * ((∑ k : Fin K, ‖x k i‖ ^ 2) + ‖y i‖ ^ 2) := by
    simp_rw [norm_sq_inner_sub_expand, norm_sq_mulVec_sub_expand]; rw [norm_sq_euclid_eq_quad_one u]
    have hq : (star u.ofLp ⬝ᵥ Mmat *ᵥ u.ofLp).re =
        (star u.ofLp ⬝ᵥ (1 : Matrix (Fin Nt) (Fin Nt) ℂ) *ᵥ u.ofLp).re +
          c * ((∑ k : Fin K, (star u.ofLp ⬝ᵥ outerVec (effUserChannel ch v k) *ᵥ u.ofLp).re) +
            (star u.ofLp ⬝ᵥ (ch.targetMatrixᴴ * ch.targetMatrix) *ᵥ u.ofLp).re) := by
      simp only [Mmat, optBeamformerMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.sum_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sum, Complex.add_re,
        Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, c]
    have hlin : (star u.ofLp ⬝ᵥ ((c : ℂ) • rhs i)).re = c * ((∑ k : Fin K,
        (star u.ofLp ⬝ᵥ (x k i • (effUserChannel ch v k).ofLp)).re) +
        (star u.ofLp ⬝ᵥ (ch.targetMatrixᴴ *ᵥ (y i).ofLp)).re) := by
      simp only [rhs, dotProduct_smul, dotProduct_add, dotProduct_sum, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.add_re, Complex.re_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hq, hlin]; ring
  have hdiff (i : Fin K) : (star ((wc - w0) i).ofLp ⬝ᵥ Mmat *ᵥ ((wc - w0) i).ofLp).re =
      (star (wc i).ofLp ⬝ᵥ Mmat *ᵥ (wc i).ofLp).re - 2 * (star (wc i).ofLp ⬝ᵥ Mmat *ᵥ
        (w0 i).ofLp).re + (star (w0 i).ofLp ⬝ᵥ Mmat *ᵥ (w0 i).ofLp).re := by
    rw [show ((wc - w0) i).ofLp = (wc i).ofLp - (w0 i).ofLp from rfl, Matrix.mulVec_sub,
      star_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, Complex.sub_re, Complex.sub_re,
      Complex.sub_re, herm_quad_re_symm hMpd.isHermitian (w0 i).ofLp (wc i).ofLp]; ring
  have hpen (u : Fin K → EuclideanSpace ℂ (Fin Nt)) : penaltyObj ch ρ v u x y = ∑ i : Fin K,
      (‖u i‖ ^ 2 + c * ((∑ k : Fin K, ‖inner ℂ (effUserChannel ch v k) (u i) - x k i‖ ^ 2) +
        ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (u i).ofLp) - y i‖ ^ 2)) := by
    rw [penaltyObj_def, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [hpen wc, hpen w0, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i (wc i), hterm i (w0 i), hdiff i, hMw0 i]; ring

/-- Global optimality of `optBeamformer` for `\eqref{P2_penalty_1}` when `0 < ρ`. -/
theorem penaltyObj_optBeamformer_le {ρ : ℝ} (hρ : 0 < ρ) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    penaltyObj ch ρ v (optBeamformer ch ρ v x y) x y ≤ penaltyObj ch ρ v wc x y := by
  rw [penaltyObj_eq_optBeamformer_add ch hρ v wc x y]
  have hq : 0 ≤ ∑ i : Fin K, (star ((wc - optBeamformer ch ρ v x y) i).ofLp ⬝ᵥ
      optBeamformerMatrix ch ρ v *ᵥ ((wc - optBeamformer ch ρ v x y) i).ofLp).re :=
    Finset.sum_nonneg fun i _ ↦
      (optBeamformerMatrix_posDef ch hρ v).posSemidef.re_dotProduct_nonneg _
  linarith

/-- Uniqueness of the global minimizer `optBeamformer` for `\eqref{P2_penalty_1}`. -/
theorem eq_optBeamformer_of_penaltyObj_le {ρ : ℝ} (hρ : 0 < ρ) (v : Fin M → ℂ)
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {x : Fin K → Fin K → ℂ}
    {y : Fin K → EuclideanSpace ℂ (Fin Nr)}
    (hle : penaltyObj ch ρ v wc x y ≤ penaltyObj ch ρ v (optBeamformer ch ρ v x y) x y) :
    wc = optBeamformer ch ρ v x y := by
  rw [penaltyObj_eq_optBeamformer_add ch hρ v wc x y] at hle
  have hM := optBeamformerMatrix_posDef ch hρ v
  have hsum0 : ∑ i : Fin K, (star ((wc - optBeamformer ch ρ v x y) i).ofLp ⬝ᵥ
      optBeamformerMatrix ch ρ v *ᵥ ((wc - optBeamformer ch ρ v x y) i).ofLp).re ≤ 0 := by linarith
  ext i j; by_contra hij
  have hne : ((wc - optBeamformer ch ρ v x y) i).ofLp ≠ 0 := fun h0 ↦
    hij (sub_eq_zero.mp (congrFun h0 j))
  have hpos := hM.re_dotProduct_pos hne; rw [RCLike.re_eq_complex_re] at hpos
  have hother : 0 ≤ ∑ k ∈ Finset.univ.erase i, (star ((wc - optBeamformer ch ρ v x y) k).ofLp ⬝ᵥ
      optBeamformerMatrix ch ρ v *ᵥ ((wc - optBeamformer ch ρ v x y) k).ofLp).re :=
    Finset.sum_nonneg fun k _ ↦ hM.posSemidef.re_dotProduct_nonneg _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum0; linarith

/-- Characterization of minimizers of `\eqref{P2_penalty_1}` as `wc = optBeamformer`. -/
theorem penaltyObj_eq_optBeamformer_iff {ρ : ℝ} (hρ : 0 < ρ) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    penaltyObj ch ρ v wc x y = penaltyObj ch ρ v (optBeamformer ch ρ v x y) x y ↔
      wc = optBeamformer ch ρ v x y :=
  ⟨fun h ↦ eq_optBeamformer_of_penaltyObj_le ch hρ v h.le, fun h ↦ by subst h; rfl⟩

/-! ### IRS Phase-Shift Subproblem `\eqref{P2_penalty_2}` and Conjugate Correction -/

/-- Query vector `q_{k,i}^c = \mathrm{diag}(h_{r,k}^H) G_t w_{c,i}` (`ISACV4.tex:314`). -/
noncomputable def phaseQueryVec (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k i : Fin K) :
    EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (Matrix.diagonal (star (ch.irsUserChannel k).ofLp) *ᵥ
    (ch.bsIrsTxChannel *ᵥ (wc i).ofLp))
lemma phaseQueryVec_def (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k i : Fin K) :
    phaseQueryVec ch wc k i = WithLp.toLp 2 (Matrix.diagonal (star (ch.irsUserChannel k).ofLp) *ᵥ
      (ch.bsIrsTxChannel *ᵥ (wc i).ofLp)) := by rfl
@[simp, grind =] lemma phaseQueryVec_apply (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k i : Fin K)
    (m : Fin M) : phaseQueryVec ch wc k i m =
      star (ch.irsUserChannel k m) * ∑ n : Fin Nt, ch.bsIrsTxChannel m n * wc i n := by
  simp [phaseQueryVec_def, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Residual `a_{k,i,\bar m}^c` excluding coordinate `m` (`ISACV4.tex:318`). -/
noncomputable def phaseResidual (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (k i : Fin K) (m : Fin M) : ℂ :=
  (∑ j ∈ Finset.univ.erase m, v j * phaseQueryVec ch wc k i j) +
    inner ℂ (ch.directUserChannel k) (wc i) - x k i
lemma phaseResidual_def (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (k i : Fin K) (m : Fin M) : phaseResidual ch v wc x k i m =
      (∑ j ∈ Finset.univ.erase m, v j * phaseQueryVec ch wc k i j) +
        inner ℂ (ch.directUserChannel k) (wc i) - x k i := by rfl
@[simp] lemma phaseResidual_update (v : Fin M → ℂ) (m : Fin M) (u : ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ) (k i : Fin K) :
    phaseResidual ch (Function.update v m u) wc x k i m = phaseResidual ch v wc x k i m := by
  rw [phaseResidual_def, phaseResidual_def]; congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Coordinate decomposition of `h_k^H w_{c,i} - x_{k,i}^c` in phase entry `v_m`. -/
theorem inner_effUserChannel_sub_eq (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (k i : Fin K) (m : Fin M) :
    inner ℂ (effUserChannel ch v k) (wc i) - x k i =
      v m * phaseQueryVec ch wc k i m + phaseResidual ch v wc x k i m := by
  rw [inner_effUserChannel_eq, phaseResidual_def]; simp_rw [← phaseQueryVec_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]; ring

/-- Expansion `\eqref{319}` of `|h_k^H w_{c,i} - x_{k,i}^c|²` in `v_m` when `|v_m| = 1`. -/
theorem norm_sq_inner_effUserChannel_sub_eq (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ) (k i : Fin K)
    (m : Fin M) (hvm : ‖v m‖ = 1) :
    ‖inner ℂ (effUserChannel ch v k) (wc i) - x k i‖ ^ 2 = ‖phaseQueryVec ch wc k i m‖ ^ 2 +
      2 * (v m * phaseQueryVec ch wc k i m * star (phaseResidual ch v wc x k i m)).re +
      ‖phaseResidual ch v wc x k i m‖ ^ 2 := by
  have hre : inner ℝ (v m * phaseQueryVec ch wc k i m) (phaseResidual ch v wc x k i m) =
      (v m * phaseQueryVec ch wc k i m * star (phaseResidual ch v wc x k i m)).re := by
    rw [Complex.inner, ← Complex.conj_re]; congr 1; simp [mul_comm, mul_left_comm]
  rw [inner_effUserChannel_sub_eq ch v wc x k i m, norm_add_sq_real, norm_mul, hvm, one_mul, hre]

/-- Corrected closed-form phase update minimizing `\eqref{P2_penalty_2_mth}`, with `star` on `a`. -/
noncomputable def optPhaseCorrected (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (m : Fin M) : ℂ :=
  -Complex.exp (Complex.I * (Complex.arg (star (∑ k : Fin K, ∑ i : Fin K,
    phaseQueryVec ch wc k i m * star (phaseResidual ch v wc x k i m))) : ℂ))
lemma optPhaseCorrected_def (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (m : Fin M) : optPhaseCorrected ch v wc x m = -Complex.exp (Complex.I *
      (Complex.arg (star (∑ k : Fin K, ∑ i : Fin K,
        phaseQueryVec ch wc k i m * star (phaseResidual ch v wc x k i m))) : ℂ)) := by rfl

/-- Literal phase formula `\eqref{P2_optimal_phase}` (`ISACV4.tex:329`), omitting the conjugate on
`a_{k,i,\bar m}^c`. -/
noncomputable def optPhasePaper (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (m : Fin M) : ℂ :=
  -Complex.exp (Complex.I * (Complex.arg (star (∑ k : Fin K, ∑ i : Fin K,
    phaseQueryVec ch wc k i m * phaseResidual ch v wc x k i m)) : ℂ))
lemma optPhasePaper_def (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (m : Fin M) : optPhasePaper ch v wc x m = -Complex.exp (Complex.I *
      (Complex.arg (star (∑ k : Fin K, ∑ i : Fin K,
        phaseQueryVec ch wc k i m * phaseResidual ch v wc x k i m)) : ℂ)) := by rfl

/-- Unit-modulus property of `optPhaseCorrected`. -/
@[simp] theorem norm_optPhaseCorrected (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (m : Fin M) : ‖optPhaseCorrected ch v wc x m‖ = 1 := by
  rw [optPhaseCorrected_def, norm_neg, mul_comm Complex.I _]; exact Complex.norm_exp_ofReal_mul_I _

/-- Unit-modulus property of `optPhasePaper`. -/
@[simp] theorem norm_optPhasePaper (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (m : Fin M) : ‖optPhasePaper ch v wc x m‖ = 1 := by
  rw [optPhasePaper_def, norm_neg, mul_comm Complex.I _]; exact Complex.norm_exp_ofReal_mul_I _

private lemma re_neg_exp_arg_star_mul (c : ℂ) :
    (-Complex.exp (Complex.I * (Complex.arg (star c) : ℂ)) * c).re = -‖c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · have hexp : Complex.exp (Complex.I * (Complex.arg (star c) : ℂ)) = star c / (‖c‖ : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I (star c)
      rw [norm_star, mul_comm (Complex.arg (star c) : ℂ) Complex.I] at h
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))).mpr
        (by rw [mul_comm, h])
    rw [neg_mul, Complex.neg_re, hexp, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, sq,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)]

/-- Global optimality of `optPhaseCorrected` for `\eqref{P2_penalty_2_mth}`. -/
theorem optPhaseCorrected_min_mth (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (m : Fin M) {u : ℂ} (hu : ‖u‖ = 1) :
    (optPhaseCorrected ch v wc x m * ∑ k : Fin K, ∑ i : Fin K,
        phaseQueryVec ch wc k i m * star (phaseResidual ch v wc x k i m)).re ≤
      (u * ∑ k : Fin K, ∑ i : Fin K,
        phaseQueryVec ch wc k i m * star (phaseResidual ch v wc x k i m)).re := by
  set c := ∑ k : Fin K, ∑ i : Fin K,
    phaseQueryVec ch wc k i m * star (phaseResidual ch v wc x k i m)
  rw [optPhaseCorrected_def, re_neg_exp_arg_star_mul c]
  have h1 : -(u * c).re ≤ ‖u * c‖ := (neg_le_abs (u * c).re).trans (Complex.abs_re_le_norm _)
  rw [norm_mul, hu, one_mul] at h1; linarith

/-- Coordinate optimality of `optPhaseCorrected` for `\eqref{P2_penalty_2}`. -/
theorem optPhaseCorrected_min_penalty2 (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (m : Fin M) {u : ℂ} (hu : ‖u‖ = 1) :
    (∑ k : Fin K, ∑ i : Fin K, ‖inner ℂ (effUserChannel ch
        (Function.update v m (optPhaseCorrected ch v wc x m)) k) (wc i) - x k i‖ ^ 2) ≤
      ∑ k : Fin K, ∑ i : Fin K, ‖inner ℂ (effUserChannel ch
        (Function.update v m u) k) (wc i) - x k i‖ ^ 2 := by
  have hexp (z : ℂ) (hz : ‖z‖ = 1) : (∑ k : Fin K, ∑ i : Fin K, ‖inner ℂ (effUserChannel ch
        (Function.update v m z) k) (wc i) - x k i‖ ^ 2) =
      (∑ k : Fin K, ∑ i : Fin K, ‖phaseQueryVec ch wc k i m‖ ^ 2) + 2 * (z * ∑ k : Fin K,
        ∑ i : Fin K, phaseQueryVec ch wc k i m * star (phaseResidual ch v wc x k i m)).re +
        ∑ k : Fin K, ∑ i : Fin K, ‖phaseResidual ch v wc x k i m‖ ^ 2 := by
    have hpt (k i : Fin K) : ‖inner ℂ (effUserChannel ch (Function.update v m z) k)
          (wc i) - x k i‖ ^ 2 = ‖phaseQueryVec ch wc k i m‖ ^ 2 + 2 * (z * (phaseQueryVec ch
            wc k i m * star (phaseResidual ch v wc x k i m))).re +
            ‖phaseResidual ch v wc x k i m‖ ^ 2 := by
      have hup : Function.update v m z m = z := Function.update_self m z v
      rw [norm_sq_inner_effUserChannel_sub_eq ch (Function.update v m z) wc x k i m (by rwa [hup]),
        hup, phaseResidual_update, mul_assoc]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, Finset.mul_sum]
  rw [hexp (optPhaseCorrected ch v wc x m) (norm_optPhaseCorrected ch v wc x m), hexp u hu]
  linarith [optPhaseCorrected_min_mth ch v wc x m hu]

/-- Coordinate optimality of `optPhaseCorrected` for `penaltyObj` when `0 < ρ`. -/
theorem optPhaseCorrected_min_penaltyObj {ρ : ℝ} (hρ : 0 < ρ) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) (m : Fin M) {u : ℂ} (hu : ‖u‖ = 1) :
    penaltyObj ch ρ (Function.update v m (optPhaseCorrected ch v wc x m)) wc x y ≤
      penaltyObj ch ρ (Function.update v m u) wc x y := by
  simp only [penaltyObj_def]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (optPhaseCorrected_min_penalty2 ch v wc x m hu) le_rfl) (by positivity))

/-- Counterexample showing `\eqref{P2_optimal_phase}` (`optPhasePaper`) yields the maximizer `I`
(objective `4`) rather than the true minimizer `-I` (objective `0`) when `q * a` is imaginary. -/
theorem optPhasePaper_counterexample :
    let ch : IrsRadcomChannels 1 0 1 1 1 :=
      { directUserChannel := 0, irsUserChannel := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1),
        bsIrsTxChannel := 1, irsBsRxChannel := 1, targetMatrix := 1,
        targetSteer := fun i ↦ Fin.elim0 i, noiseVar := 1, commSinrMin := fun _ ↦ 1,
        radarSinrMin := 1, crossCorrBound := 1 }
    let v : Fin 1 → ℂ := fun _ ↦ 1
    let wc : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let x : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ -Complex.I
    ch.IsWellPosed ∧ isUnitModulus v ∧ phaseQueryVec ch wc 0 0 0 = 1 ∧
      phaseResidual ch v wc x 0 0 0 = Complex.I ∧ optPhasePaper ch v wc x 0 = Complex.I ∧
      optPhaseCorrected ch v wc x 0 = -Complex.I ∧
      (∑ k : Fin 1, ∑ i : Fin 1, ‖inner ℂ (effUserChannel ch
        (Function.update v 0 (optPhasePaper ch v wc x 0)) k) (wc i) - x k i‖ ^ 2) = 4 ∧
      (∑ k : Fin 1, ∑ i : Fin 1, ‖inner ℂ (effUserChannel ch
        (Function.update v 0 (optPhaseCorrected ch v wc x 0)) k) (wc i) - x k i‖ ^ 2) = 0 := by
  intro ch v wc x
  have hwp : ch.IsWellPosed := by simp [IrsRadcomChannels.isWellPosed_iff, ch]
  have hv : isUnitModulus v := by rw [isUnitModulus_iff]; intro _; simp [v]
  have hq : phaseQueryVec ch wc 0 0 0 = 1 := by simp [ch, wc]
  have ha : phaseResidual ch v wc x 0 0 0 = Complex.I := by simp [phaseResidual_def, ch, wc, x]
  have hpaper : optPhasePaper ch v wc x 0 = Complex.I := by
    rw [optPhasePaper_def]; simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hq, ha, one_mul, Complex.star_def, Complex.conj_I, Complex.arg_neg_I,
      Complex.ofReal_neg, mul_neg]; rw [mul_comm Complex.I _, Complex.exp_neg]; push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I, neg_neg]
  have hcorr : optPhaseCorrected ch v wc x 0 = -Complex.I := by
    rw [optPhaseCorrected_def]; simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hq, ha, one_mul, Complex.star_def, Complex.conj_I, star_neg, neg_neg,
      Complex.arg_I]; push_cast; rw [mul_comm Complex.I _, Complex.exp_pi_div_two_mul_I]
  refine ⟨hwp, hv, hq, ha, hpaper, hcorr, ?_, ?_⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hpaper]
    rw [inner_effUserChannel_sub_eq ch _ wc x 0 0 0, Function.update_self, phaseResidual_update,
      hq, ha, mul_one, show Complex.I + Complex.I = (2 : ℂ) * Complex.I by ring, norm_mul,
      Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]; norm_num
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcorr]
    rw [inner_effUserChannel_sub_eq ch _ wc x 0 0 0, Function.update_self, phaseResidual_update,
      hq, ha, mul_one, neg_add_cancel, norm_zero, sq, mul_zero]

/-! ### Auxiliary `x` Subproblem `\eqref{P2_penalty_31}`, Dual Boundedness, and KKT Optimality -/

/-- Lagrangian `\eqref{Lagrangian}` of the `k`-th auxiliary `x` subproblem `\eqref{P2_penalty_31}`.
-/
noncomputable def lagrangian2 (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) (xk : Fin K → ℂ) (lam2 : ℝ) : ℝ :=
  (∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - xk i‖ ^ 2) +
    lam2 * (ch.commSinrMin k * ((∑ i ∈ Finset.univ.erase k, ‖xk i‖ ^ 2) + ch.noiseVar) -
      ‖xk k‖ ^ 2)
lemma lagrangian2_def (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K)
    (xk : Fin K → ℂ) (lam2 : ℝ) : lagrangian2 ch v wc k xk lam2 =
      (∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - xk i‖ ^ 2) +
        lam2 * (ch.commSinrMin k * ((∑ i ∈ Finset.univ.erase k, ‖xk i‖ ^ 2) + ch.noiseVar) -
          ‖xk k‖ ^ 2) := by rfl

/-- Primal minimizer `x_{k,i}^{c,\mathrm{opt}}(\lambda_{2,k})` of `lagrangian2`
(`ISACV4.tex:378`). -/
noncomputable def optAuxX (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K)
    (lam2 : ℝ) : Fin K → ℂ := fun i ↦ let u := inner ℂ (effUserChannel ch v k) (wc i)
  if i = k then u / ((1 - lam2 : ℝ) : ℂ) else u / ((1 + lam2 * ch.commSinrMin k : ℝ) : ℂ)
lemma optAuxX_def (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K)
    (lam2 : ℝ) : optAuxX ch v wc k lam2 = fun i ↦ let u := inner ℂ (effUserChannel ch v k) (wc i)
      if i = k then u / ((1 - lam2 : ℝ) : ℂ)
      else u / ((1 + lam2 * ch.commSinrMin k : ℝ) : ℂ) := by rfl
@[simp] lemma optAuxX_self (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K)
    (lam2 : ℝ) : optAuxX ch v wc k lam2 k =
      inner ℂ (effUserChannel ch v k) (wc k) / ((1 - lam2 : ℝ) : ℂ) := by simp [optAuxX_def]
@[simp] lemma optAuxX_ne (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) {k i : Fin K}
    (hik : i ≠ k) (lam2 : ℝ) : optAuxX ch v wc k lam2 i =
      inner ℂ (effUserChannel ch v k) (wc i) / ((1 + lam2 * ch.commSinrMin k : ℝ) : ℂ) := by
  simp [optAuxX_def, hik]

private lemma quad_complete_sq_complex (u z : ℂ) {α : ℝ} (hα : α ≠ 0) :
    ‖u - z‖ ^ 2 + (α - 1) * ‖z‖ ^ 2 = α * ‖z - u / (α : ℂ)‖ ^ 2 + (1 - 1 / α) * ‖u‖ ^ 2 := by
  have hre : (z * starRingEnd ℂ u).re = (star z * u).re := by
    rw [← Complex.conj_re]; congr 1; rw [Complex.star_def, map_mul, Complex.conj_conj, mul_comm]
  have hre2 : ((u / (α : ℂ)) * starRingEnd ℂ z).re = (star z * u).re / α := by
    rw [show (u / (α : ℂ)) * starRingEnd ℂ z = ((α⁻¹ : ℝ) : ℂ) * (star z * u) by
      rw [Complex.ofReal_inv, Complex.star_def]; ring, Complex.re_ofReal_mul, div_eq_inv_mul]
  have h1 : ‖u - z‖ ^ 2 = ‖u‖ ^ 2 - 2 * (star z * u).re + ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, Complex.inner, hre]
  have h2 : ‖z - u / (α : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * (star z * u).re / α + ‖u‖ ^ 2 / α ^ 2 := by
    rw [norm_sub_sq_real, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
      Complex.inner, hre2]; ring
  rw [h1, h2]; field_simp [hα]; ring

private lemma lagrangian2_split (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) (xk : Fin K → ℂ) (lam2 : ℝ) : lagrangian2 ch v wc k xk lam2 =
      (‖inner ℂ (effUserChannel ch v k) (wc k) - xk k‖ ^ 2 - lam2 * ‖xk k‖ ^ 2) +
        (∑ i ∈ Finset.univ.erase k, (‖inner ℂ (effUserChannel ch v k) (wc i) - xk i‖ ^ 2 +
          (lam2 * ch.commSinrMin k) * ‖xk i‖ ^ 2)) + lam2 * ch.commSinrMin k * ch.noiseVar := by
  rw [lagrangian2_def, ← Finset.add_sum_erase Finset.univ
    (fun i ↦ ‖inner ℂ (effUserChannel ch v k) (wc i) - xk i‖ ^ 2) (Finset.mem_univ k)]
  simp_rw [mul_sub, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]; ring

private lemma lagrangian2_erase_sq (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) (z : Fin K → ℂ) {lam2 : ℝ} (hb : 1 + lam2 * ch.commSinrMin k ≠ 0) :
    ∑ i ∈ Finset.univ.erase k, (‖inner ℂ (effUserChannel ch v k) (wc i) - z i‖ ^ 2 +
      lam2 * ch.commSinrMin k * ‖z i‖ ^ 2) = ∑ i ∈ Finset.univ.erase k,
        ((1 + lam2 * ch.commSinrMin k) * ‖z i - optAuxX ch v wc k lam2 i‖ ^ 2 +
          (1 - 1 / (1 + lam2 * ch.commSinrMin k)) *
            ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2) := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simpa [optAuxX_ne ch v wc (Finset.mem_erase.mp hi).1 lam2, add_sub_cancel_left] using
    quad_complete_sq_complex (inner ℂ (effUserChannel ch v k) (wc i)) (z i) hb

private lemma lagrangian2_update_zero (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) (z : ℂ) (lam2 : ℝ) :
    lagrangian2 ch v wc k (Function.update (0 : Fin K → ℂ) k z) lam2 =
      (‖inner ℂ (effUserChannel ch v k) (wc k) - z‖ ^ 2 - lam2 * ‖z‖ ^ 2) +
        (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2) +
        lam2 * ch.commSinrMin k * ch.noiseVar := by
  rw [lagrangian2_split, Function.update_self]
  have her : ∑ i ∈ Finset.univ.erase k,
      (‖inner ℂ (effUserChannel ch v k) (wc i) - Function.update (0 : Fin K → ℂ) k z i‖ ^ 2 +
        lam2 * ch.commSinrMin k * ‖Function.update (0 : Fin K → ℂ) k z i‖ ^ 2) =
      ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [her]

/-- Completing-the-square identity for `lagrangian2` when `0 ≤ lam2 < 1`. -/
theorem lagrangian2_eq_optAuxX_add (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) (xk : Fin K → ℂ) {lam2 : ℝ}
    (h0 : 0 ≤ lam2) (h1 : lam2 < 1) :
    lagrangian2 ch v wc k xk lam2 = lagrangian2 ch v wc k (optAuxX ch v wc k lam2) lam2 +
      (1 - lam2) * ‖xk k - optAuxX ch v wc k lam2 k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k,
        (1 + lam2 * ch.commSinrMin k) * ‖xk i - optAuxX ch v wc k lam2 i‖ ^ 2 := by
  have ha : 1 - lam2 ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hrk : 0 ≤ ch.commSinrMin k := ((IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k).le
  have hb : 1 + lam2 * ch.commSinrMin k ≠ 0 := by positivity
  have hconst (z : Fin K → ℂ) : lagrangian2 ch v wc k z lam2 =
      (1 - lam2) * ‖z k - optAuxX ch v wc k lam2 k‖ ^ 2 +
        (1 - 1 / (1 - lam2)) * ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 +
        (∑ i ∈ Finset.univ.erase k, ((1 + lam2 * ch.commSinrMin k) *
          ‖z i - optAuxX ch v wc k lam2 i‖ ^ 2 + (1 - 1 / (1 + lam2 * ch.commSinrMin k)) *
            ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2)) +
        lam2 * ch.commSinrMin k * ch.noiseVar := by
    rw [lagrangian2_split, lagrangian2_erase_sq ch v wc k z hb]; congr 1; congr 1
    simpa [sub_eq_add_neg, add_sub_cancel_left] using
      quad_complete_sq_complex (inner ℂ (effUserChannel ch v k) (wc k)) (z k) ha
  rw [hconst xk, hconst (optAuxX ch v wc k lam2)]
  simp only [sub_self, norm_zero, sq, mul_zero, zero_add, Finset.sum_add_distrib]; ring

/-- Global optimality of `optAuxX` for `lagrangian2` when `0 ≤ lam2 < 1`. -/
theorem lagrangian2_optAuxX_le (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) (xk : Fin K → ℂ) {lam2 : ℝ}
    (h0 : 0 ≤ lam2) (h1 : lam2 < 1) :
    lagrangian2 ch v wc k (optAuxX ch v wc k lam2) lam2 ≤ lagrangian2 ch v wc k xk lam2 := by
  rw [lagrangian2_eq_optAuxX_add ch hwp v wc k xk h0 h1]
  have hrk : 0 ≤ ch.commSinrMin k := ((IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k).le
  have h1t : 0 ≤ (1 - lam2) * ‖xk k - optAuxX ch v wc k lam2 k‖ ^ 2 := by
    exact mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg _)
  have h2t : 0 ≤ ∑ i ∈ Finset.univ.erase k, (1 + lam2 * ch.commSinrMin k) *
      ‖xk i - optAuxX ch v wc k lam2 i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- Uniqueness of the minimizer `optAuxX` of `lagrangian2` when `0 ≤ lam2 < 1`. -/
theorem eq_optAuxX_of_lagrangian2_le (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) {xk : Fin K → ℂ} {lam2 : ℝ}
    (h0 : 0 ≤ lam2) (h1 : lam2 < 1)
    (hle : lagrangian2 ch v wc k xk lam2 ≤ lagrangian2 ch v wc k (optAuxX ch v wc k lam2) lam2) :
    xk = optAuxX ch v wc k lam2 := by
  rw [lagrangian2_eq_optAuxX_add ch hwp v wc k xk h0 h1] at hle
  have hrk : 0 ≤ ch.commSinrMin k := ((IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k).le
  have hpos : 0 ≤ 1 + lam2 * ch.commSinrMin k := by positivity
  have h1t : 0 ≤ (1 - lam2) * ‖xk k - optAuxX ch v wc k lam2 k‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg _)
  have h2t : 0 ≤ ∑ i ∈ Finset.univ.erase k, (1 + lam2 * ch.commSinrMin k) *
      ‖xk i - optAuxX ch v wc k lam2 i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg hpos (sq_nonneg _)
  ext i; by_cases hik : i = k
  · subst hik; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr h1)) (sq_nonneg _))))
  · have hs := Finset.single_le_sum (f := fun j ↦ (1 + lam2 * ch.commSinrMin k) *
      ‖xk j - optAuxX ch v wc k lam2 j‖ ^ 2) (fun j _ ↦ mul_nonneg hpos (sq_nonneg _))
      (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (hs.trans (by linarith)) (by positivity)) (sq_nonneg _))))

/-- Sufficient half of `\eqref{Lagrangian}` dual boundedness (`0 ≤ λ_{2,k} < 1`). -/
theorem caseI_lemma2_sufficient (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) {lam2 : ℝ} (h0 : 0 ≤ lam2)
    (h1 : lam2 < 1) : BddBelow (Set.range fun xk ↦ lagrangian2 ch v wc k xk lam2) :=
  ⟨lagrangian2 ch v wc k (optAuxX ch v wc k lam2) lam2,
    by rintro _ ⟨xk, rfl⟩; exact lagrangian2_optAuxX_le ch hwp v wc k xk h0 h1⟩

private lemma false_of_lin_neg {a c B : ℝ} (ha : 0 < a)
    (h : ∀ κ : ℝ, 0 ≤ κ → B ≤ -2 * κ * a + c) : False := by
  let κ : ℝ := (|B| + |c| + 1) / (2 * a); have hle := h κ (by positivity)
  have hmul : 2 * κ * a = |B| + |c| + 1 := by
    dsimp [κ]; rw [mul_comm 2, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  rw [show -2 * κ * a = -(2 * κ * a) by ring, hmul] at hle; linarith [neg_le_abs B, le_abs_self c]

private lemma false_of_quad_neg {a b c B : ℝ} (ha : 0 < a)
    (h : ∀ κ : ℝ, 1 ≤ κ → B ≤ -a * κ ^ 2 + b * κ + c) : False := by
  let κ : ℝ := max 1 ((b + |B| + |c| + 1) / a); have hκ1 : 1 ≤ κ := le_max_left _ _
  have hle := h κ hκ1
  have hκsq : (b + |B| + |c| + 1) * κ ≤ a * κ ^ 2 := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀' ha).mp (le_max_right _ _)) (zero_le_one.trans hκ1)
  have h1 : |B| + |c| + 1 ≤ (|B| + |c| + 1) * κ := le_mul_of_one_le_right (by positivity) hκ1
  rw [neg_mul] at hle; linarith [neg_le_abs B, le_abs_self c,
    show (b + |B| + |c| + 1) * κ = b * κ + (|B| + |c| + 1) * κ by ring]

/-- Exact dual boundedness characterization for `lagrangian2` when `0 ≤ λ_{2,k}`, including the
boundary case `λ_{2,k} = 1, h_k^H w_{c,k} = 0` omitted in Appendix B (`ISACV4.tex:892-898`). -/
theorem caseI_lemma2_bddBelow_iff (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) {lam2 : ℝ} (h0 : 0 ≤ lam2) :
    BddBelow (Set.range fun xk ↦ lagrangian2 ch v wc k xk lam2) ↔
      lam2 < 1 ∨ (lam2 = 1 ∧ inner ℂ (effUserChannel ch v k) (wc k) = 0) := by
  have hrk : 0 < ch.commSinrMin k := (IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k
  constructor
  · rintro ⟨B, hB⟩; by_contra hnot; push Not at hnot
    set hk := effUserChannel ch v k; set u := inner ℂ hk (wc k)
    rcases eq_or_lt_of_le hnot.1 with rfl | hgt1
    · have hu : u ≠ 0 := hnot.2 rfl
      let c : ℝ := (∑ i ∈ Finset.univ.erase k, ‖inner ℂ hk (wc i)‖ ^ 2) +
        ch.commSinrMin k * ch.noiseVar + ‖u‖ ^ 2
      refine false_of_lin_neg (B := B) (c := c) (sq_pos_of_pos (norm_pos_iff.mpr hu)) fun κ _ ↦ ?_
      have hself : ‖u - (κ : ℂ) * u‖ ^ 2 - 1 * ‖(κ : ℂ) * u‖ ^ 2 = -2 * κ * ‖u‖ ^ 2 + ‖u‖ ^ 2 := by
        rw [norm_sub_sq_real, Complex.inner, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re, one_mul]; ring
      have hval := lagrangian2_update_zero ch v wc k ((κ : ℂ) * u) 1
      have hle := hB ⟨Function.update 0 k ((κ : ℂ) * u), rfl⟩
      rw [hself] at hval; dsimp only [c, u, hk] at *; linarith
    · let c : ℝ := (∑ i ∈ Finset.univ.erase k, ‖inner ℂ hk (wc i)‖ ^ 2) +
        lam2 * ch.commSinrMin k * ch.noiseVar + ‖u‖ ^ 2
      refine false_of_quad_neg (B := B) (b := 2 * |u.re|) (c := c) (sub_pos.mpr hgt1) fun κ hκ1 ↦ ?_
      have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
      have hself : ‖u - (κ : ℂ)‖ ^ 2 - lam2 * ‖(κ : ℂ)‖ ^ 2 =
          -(lam2 - 1) * κ ^ 2 - 2 * κ * u.re + ‖u‖ ^ 2 := by
        rw [norm_sub_sq_real, Complex.norm_real, Real.norm_of_nonneg hκ0, Complex.inner,
          Complex.re_ofReal_mul, Complex.conj_re]; ring
      have hval := lagrangian2_update_zero ch v wc k (κ : ℂ) lam2
      have hle := hB ⟨Function.update 0 k (κ : ℂ), rfl⟩
      have hre : -2 * κ * u.re ≤ 2 * |u.re| * κ := by
        nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs u.re) hκ0]
      rw [hself] at hval; dsimp only [c, u, hk] at *; linarith
  · rintro (h1 | ⟨rfl, hu0⟩)
    · exact caseI_lemma2_sufficient ch hwp v wc k h0 h1
    · refine ⟨ch.commSinrMin k * ch.noiseVar, ?_⟩; rintro _ ⟨xk, rfl⟩
      dsimp only; rw [lagrangian2_split, hu0]
      have h1 : ‖(0 : ℂ) - xk k‖ ^ 2 - 1 * ‖xk k‖ ^ 2 = 0 := by simp
      have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase k, (‖inner ℂ (effUserChannel ch v k) (wc i) -
          xk i‖ ^ 2 + 1 * ch.commSinrMin k * ‖xk i‖ ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith

/-- Boundary witness showing `lagrangian2` is bounded below at `λ_{2,k} = 1` when
`h_k^H w_{c,k} = 0`, refuting the necessity of `λ_{2,k} < 1`. -/
theorem caseI_lemma2_boundary_counterexample :
    let ch : IrsRadcomChannels 1 0 1 1 1 :=
      { directUserChannel := 0, irsUserChannel := 0, bsIrsTxChannel := 0, irsBsRxChannel := 0,
        targetMatrix := 0, targetSteer := fun i ↦ Fin.elim0 i, noiseVar := 1,
        commSinrMin := fun _ ↦ 1, radarSinrMin := 0, crossCorrBound := 0 }
    let v : Fin 1 → ℂ := fun _ ↦ 1
    let wc : Fin 1 → EuclideanSpace ℂ (Fin 1) := 0
    ch.IsWellPosed ∧ isUnitModulus v ∧ inner ℂ (effUserChannel ch v 0) (wc 0) = 0 ∧
      BddBelow (Set.range fun xk ↦ lagrangian2 ch v wc 0 xk 1) := by
  intro ch v wc
  have hwp : ch.IsWellPosed := by simp [IrsRadcomChannels.isWellPosed_iff, ch]
  have hv : isUnitModulus v := by rw [isUnitModulus_iff]; intro _; simp [v]
  have hu : inner ℂ (effUserChannel ch v 0) (wc 0) = 0 := by simp [wc]
  exact ⟨hwp, hv, hu, (caseI_lemma2_bddBelow_iff ch hwp v wc 0 zero_le_one).mpr (Or.inr ⟨rfl, hu⟩)⟩

/-- Monotonicity of `‖optAuxX ... i‖` for `i ≠ k` (antitone in `λ_{2,k}`). -/
theorem norm_optAuxX_ne_antitone (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) {k i : Fin K} (hik : i ≠ k) {lamA lamB : ℝ}
    (hA : 0 ≤ lamA) (hAB : lamA ≤ lamB) :
    ‖optAuxX ch v wc k lamB i‖ ≤ ‖optAuxX ch v wc k lamA i‖ := by
  have hrk : 0 ≤ ch.commSinrMin k := ((IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k).le
  have dA : 0 < 1 + lamA * ch.commSinrMin k := by positivity
  have dB : 0 < 1 + lamB * ch.commSinrMin k := by have := hA.trans hAB; positivity
  rw [optAuxX_ne ch v wc hik lamB, optAuxX_ne ch v wc hik lamA, norm_div, norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg dA.le, Real.norm_of_nonneg dB.le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) dA (by nlinarith)

/-- Monotonicity of `‖optAuxX ... k‖` in `λ_{2,k} < 1`. -/
theorem norm_optAuxX_self_monotone (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) {lamA lamB : ℝ} (hAB : lamA ≤ lamB) (hB : lamB < 1) :
    ‖optAuxX ch v wc k lamA k‖ ≤ ‖optAuxX ch v wc k lamB k‖ := by
  have dA : 0 < 1 - lamA := by linarith
  have dB : 0 < 1 - lamB := sub_pos.mpr hB
  rw [optAuxX_self, optAuxX_self, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg dA.le, Real.norm_of_nonneg dB.le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) dB (by linarith)

/-- Strict monotonicity of `‖optAuxX ... k‖` in `λ_{2,k} < 1` when `h_k^H w_{c,k} ≠ 0`. -/
theorem norm_optAuxX_self_strictMono (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) (hu : inner ℂ (effUserChannel ch v k) (wc k) ≠ 0) {lamA lamB : ℝ}
    (hAB : lamA < lamB) (hB : lamB < 1) :
    ‖optAuxX ch v wc k lamA k‖ < ‖optAuxX ch v wc k lamB k‖ := by
  have dA : 0 < 1 - lamA := by linarith
  have dB : 0 < 1 - lamB := sub_pos.mpr hB
  rw [optAuxX_self, optAuxX_self, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg dA.le, Real.norm_of_nonneg dB.le]
  exact div_lt_div_of_pos_left (norm_pos_iff.mpr hu) dB (by linarith)

/-- Complementary-slackness constraint residual evaluated at `optAuxX ch v wc k lam2`. -/
noncomputable def auxXConstraintGap (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) (lam2 : ℝ) : ℝ :=
  ch.commSinrMin k * ((∑ i ∈ Finset.univ.erase k, ‖optAuxX ch v wc k lam2 i‖ ^ 2) + ch.noiseVar) -
    ‖optAuxX ch v wc k lam2 k‖ ^ 2
lemma auxXConstraintGap_def (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K)
    (lam2 : ℝ) : auxXConstraintGap ch v wc k lam2 = ch.commSinrMin k *
      ((∑ i ∈ Finset.univ.erase k, ‖optAuxX ch v wc k lam2 i‖ ^ 2) + ch.noiseVar) -
      ‖optAuxX ch v wc k lam2 k‖ ^ 2 := by rfl

/-- Explicit boundary optimal solution to `\eqref{P2_penalty_31}` when `h_k^H w_{c,k} = 0`
(dual variable `λ_{2,k} = 1`). -/
noncomputable def optAuxXBoundary (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) : Fin K → ℂ :=
  fun i ↦ if i = k then (Real.sqrt (ch.commSinrMin k * ((∑ j ∈ Finset.univ.erase k,
    ‖inner ℂ (effUserChannel ch v k) (wc j) / ((1 + ch.commSinrMin k : ℝ) : ℂ)‖ ^ 2) +
      ch.noiseVar)) : ℂ)
  else inner ℂ (effUserChannel ch v k) (wc i) / ((1 + ch.commSinrMin k : ℝ) : ℂ)
lemma optAuxXBoundary_def (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    optAuxXBoundary ch v wc k = fun i ↦ if i = k then (Real.sqrt (ch.commSinrMin k *
      ((∑ j ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc j) /
        ((1 + ch.commSinrMin k : ℝ) : ℂ)‖ ^ 2) + ch.noiseVar)) : ℂ)
    else inner ℂ (effUserChannel ch v k) (wc i) / ((1 + ch.commSinrMin k : ℝ) : ℂ) := by rfl
@[simp] lemma optAuxXBoundary_self (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) : optAuxXBoundary ch v wc k k = (Real.sqrt (ch.commSinrMin k *
      ((∑ j ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc j) /
        ((1 + ch.commSinrMin k : ℝ) : ℂ)‖ ^ 2) + ch.noiseVar)) : ℂ) := by
  simp [optAuxXBoundary_def]
@[simp] lemma optAuxXBoundary_ne (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    {k i : Fin K} (hik : i ≠ k) : optAuxXBoundary ch v wc k i =
      inner ℂ (effUserChannel ch v k) (wc i) / ((1 + ch.commSinrMin k : ℝ) : ℂ) := by
  simp [optAuxXBoundary_def, hik]

private lemma weak_duality_single {α : Type*} (f g : α → ℝ) {xOpt : α} {lam : ℝ}
    (hlam : 0 ≤ lam) (hcomp : lam * g xOpt = 0)
    (hmin : ∀ x, f xOpt + lam * g xOpt ≤ f x + lam * g x) :
    (∀ x, g x ≤ 0 → f xOpt ≤ f x) ∧ f xOpt = sInf (Set.range fun x ↦ f x + lam * g x) := by
  have heq : f xOpt = f xOpt + lam * g xOpt := by rw [hcomp, add_zero]
  refine ⟨fun x hx ↦ heq.symm ▸ (hmin x).trans (by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hlam hx]), ?_⟩
  rw [heq]; exact le_antisymm (le_csInf ⟨_, xOpt, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hmin x))
    (csInf_le ⟨f xOpt + lam * g xOpt, by rintro _ ⟨x, rfl⟩; exact hmin x⟩ ⟨xOpt, rfl⟩)

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Existence, global optimality, and strong duality of the KKT bisection root for
`\eqref{P2_penalty_31}` when `h_k^H w_{c,k} ≠ 0`. -/
theorem exists_kkt_optAuxX_of_ne_zero (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K)
    (hu : inner ℂ (effUserChannel ch v k) (wc k) ≠ 0) :
    ∃ lam2 : ℝ, 0 ≤ lam2 ∧ lam2 < 1 ∧ IsP2UserSinrFeasible ch k (optAuxX ch v wc k lam2) ∧
      lam2 * auxXConstraintGap ch v wc k lam2 = 0 ∧
      (∀ xk, IsP2UserSinrFeasible ch k xk →
        (∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - optAuxX ch v wc k lam2 i‖ ^ 2) ≤
          ∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - xk i‖ ^ 2) ∧
      (∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - optAuxX ch v wc k lam2 i‖ ^ 2) =
        sInf (Set.range fun xk ↦ lagrangian2 ch v wc k xk lam2) := by
  have hσ : 0 < ch.noiseVar := (IrsRadcomChannels.isWellPosed_iff.mp hwp).1
  have hrk : 0 < ch.commSinrMin k := (IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k
  let f : (Fin K → ℂ) → ℝ := fun xk ↦
    ∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - xk i‖ ^ 2
  let g : (Fin K → ℂ) → ℝ := fun xk ↦
    ch.commSinrMin k * ((∑ i ∈ Finset.univ.erase k, ‖xk i‖ ^ 2) + ch.noiseVar) - ‖xk k‖ ^ 2
  have hg_iff (xk : Fin K → ℂ) : g xk ≤ 0 ↔ IsP2UserSinrFeasible ch k xk := by
    rw [isP2UserSinrFeasible_iff_mul hσ, sub_nonpos]
  by_cases hg0 : auxXConstraintGap ch v wc k 0 ≤ 0
  · obtain ⟨hopt, hdual⟩ := weak_duality_single f g le_rfl (zero_mul _)
      fun xk ↦ lagrangian2_optAuxX_le ch hwp v wc k xk le_rfl zero_lt_one
    exact ⟨0, le_rfl, zero_lt_one, (hg_iff _).mp hg0, zero_mul _,
      fun xk hxk ↦ hopt xk ((hg_iff xk).mpr hxk), hdual⟩
  · push Not at hg0; set hk := effUserChannel ch v k; set u := inner ℂ hk (wc k)
    let C0 : ℝ := ch.commSinrMin k *
      ((∑ i ∈ Finset.univ.erase k, ‖inner ℂ hk (wc i)‖ ^ 2) + ch.noiseVar)
    have hC0 : 0 < C0 := by positivity
    let δ : ℝ := min (1 / 2) (‖u‖ / (2 * Real.sqrt C0))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    let b : ℝ := 1 - δ; have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have hb0 : 0 < b := by linarith
    have hb1 : b < 1 := by linarith
    have hcont : ContinuousOn (auxXConstraintGap ch v wc k) (Set.Icc 0 b) := by
      have hterm (i : Fin K) (hi : i ∈ Finset.univ.erase k) :
          ContinuousOn (fun t : ℝ ↦ ‖optAuxX ch v wc k t i‖ ^ 2) (Set.Icc 0 b) := by
        rw [show (fun t : ℝ ↦ ‖optAuxX ch v wc k t i‖ ^ 2) = fun t : ℝ ↦
            ‖inner ℂ hk (wc i)‖ ^ 2 / (1 + t * ch.commSinrMin k) ^ 2 by
          ext t; rw [optAuxX_ne ch v wc (Finset.mem_erase.mp hi).1 t, norm_div, Complex.norm_real,
            Real.norm_eq_abs, div_pow, sq_abs]]
        exact ContinuousOn.div continuousOn_const
          ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).continuousOn
          fun t ht ↦ pow_ne_zero 2 (by have := ht.1; positivity)
      have hself : ContinuousOn (fun t : ℝ ↦ ‖optAuxX ch v wc k t k‖ ^ 2) (Set.Icc 0 b) := by
        rw [show (fun t : ℝ ↦ ‖optAuxX ch v wc k t k‖ ^ 2) = fun t : ℝ ↦ ‖u‖ ^ 2 / (1 - t) ^ 2 by
          ext t; rw [optAuxX_self, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]]
        exact ContinuousOn.div continuousOn_const
          ((continuous_const.sub continuous_id).pow 2).continuousOn
          fun t ht ↦ pow_ne_zero 2 (by linarith [ht.2])
      rw [show auxXConstraintGap ch v wc k = fun t ↦ ch.commSinrMin k * ((∑ i ∈
        Finset.univ.erase k, ‖optAuxX ch v wc k t i‖ ^ 2) + ch.noiseVar) -
        ‖optAuxX ch v wc k t k‖ ^ 2 by ext; rfl]
      exact (continuousOn_const.mul
        ((continuousOn_sum_finset _ _ _ hterm).add continuousOn_const)).sub hself
    have hgb : auxXConstraintGap ch v wc k b ≤ 0 := by
      have hsum_le : ∑ i ∈ Finset.univ.erase k, ‖optAuxX ch v wc k b i‖ ^ 2 ≤
          ∑ i ∈ Finset.univ.erase k, ‖inner ℂ hk (wc i)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [optAuxX_ne ch v wc (Finset.mem_erase.mp hi).1 b, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        refine sq_le_sq' ?_ (div_le_self (norm_nonneg _) (by nlinarith))
        have := div_nonneg (norm_nonneg (inner ℂ hk (wc i)))
          (show 0 ≤ 1 + b * ch.commSinrMin k by positivity)
        linarith [norm_nonneg (inner ℂ hk (wc i))]
      have hself_ge : C0 ≤ ‖optAuxX ch v wc k b k‖ ^ 2 := by
        rw [optAuxX_self, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_pow,
          show 1 - b = δ by dsimp [b]; ring, le_div_iff₀ (sq_pos_of_pos hδ_pos)]
        have hsq : C0 * δ ^ 2 ≤ C0 * (‖u‖ / (2 * Real.sqrt C0)) ^ 2 := mul_le_mul_of_nonneg_left
          (sq_le_sq' (le_trans (neg_nonpos.mpr (by positivity)) hδ_pos.le) (min_le_right _ _))
          hC0.le
        have hcalc : C0 * (‖u‖ / (2 * Real.sqrt C0)) ^ 2 = ‖u‖ ^ 2 / 4 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hC0.le]; field_simp [hC0.ne']; ring
        linarith [sq_nonneg ‖u‖]
      have hC0ge := mul_le_mul_of_nonneg_left (add_le_add hsum_le (le_refl ch.noiseVar)) hrk.le
      rw [auxXConstraintGap_def]; linarith
    obtain ⟨lam2, hmem, hroot⟩ := intermediate_value_Icc' hb0.le hcont ⟨hgb, hg0.le⟩
    have hlam0 : 0 ≤ lam2 := hmem.1; have hlam1 : lam2 < 1 := lt_of_le_of_lt hmem.2 hb1
    obtain ⟨hopt, hdual⟩ := weak_duality_single f g hlam0
      (by rw [show g _ = auxXConstraintGap ch v wc k lam2 from rfl, hroot, mul_zero])
      fun xk ↦ lagrangian2_optAuxX_le ch hwp v wc k xk hlam0 hlam1
    exact ⟨lam2, hlam0, hlam1, (hg_iff _).mp hroot.le, by rw [hroot, mul_zero],
      fun xk hxk ↦ hopt xk ((hg_iff xk).mpr hxk), hdual⟩

/-- Boundary optimality and strong duality at `λ_{2,k} = 1` for `\eqref{P2_penalty_31}` when
`h_k^H w_{c,k} = 0`. -/
theorem optAuxXBoundary_optimal_of_eq_zero (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K)
    (hu : inner ℂ (effUserChannel ch v k) (wc k) = 0) :
    IsP2UserSinrFeasible ch k (optAuxXBoundary ch v wc k) ∧
      (∀ xk, IsP2UserSinrFeasible ch k xk →
        (∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) -
          optAuxXBoundary ch v wc k i‖ ^ 2) ≤
          ∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - xk i‖ ^ 2) ∧
      (∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) -
          optAuxXBoundary ch v wc k i‖ ^ 2) =
        sInf (Set.range fun xk ↦ lagrangian2 ch v wc k xk 1) := by
  let xB := optAuxXBoundary ch v wc k; set hk := effUserChannel ch v k
  have hσ : 0 < ch.noiseVar := (IrsRadcomChannels.isWellPosed_iff.mp hwp).1
  have hrk : 0 < ch.commSinrMin k := (IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k
  have hnorm_self : ‖xB k‖ ^ 2 = ch.commSinrMin k *
      ((∑ j ∈ Finset.univ.erase k, ‖xB j‖ ^ 2) + ch.noiseVar) := by
    have hsum : (∑ j ∈ Finset.univ.erase k, ‖xB j‖ ^ 2) = ∑ j ∈ Finset.univ.erase k,
        ‖inner ℂ hk (wc j) / ((1 + ch.commSinrMin k : ℝ) : ℂ)‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [xB, hk, (Finset.mem_erase.mp hj).1]
    dsimp only [hk] at hsum
    simp only [xB, optAuxXBoundary_self, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sq_sqrt (by positivity), hsum]
  let f : (Fin K → ℂ) → ℝ := fun xk ↦ ∑ i : Fin K, ‖inner ℂ hk (wc i) - xk i‖ ^ 2
  let g : (Fin K → ℂ) → ℝ := fun xk ↦
    ch.commSinrMin k * ((∑ i ∈ Finset.univ.erase k, ‖xk i‖ ^ 2) + ch.noiseVar) - ‖xk k‖ ^ 2
  have hcomp : 1 * g xB = 0 := by dsimp [g]; rw [hnorm_self, sub_self, mul_zero]
  have hmin : ∀ xk, lagrangian2 ch v wc k xB 1 ≤ lagrangian2 ch v wc k xk 1 := fun xk ↦ by
    have hb : 1 + 1 * ch.commSinrMin k ≠ 0 := by positivity
    have hconst (z : Fin K → ℂ) : lagrangian2 ch v wc k z 1 = (∑ i ∈ Finset.univ.erase k,
        ((1 + 1 * ch.commSinrMin k) * ‖z i - optAuxX ch v wc k 1 i‖ ^ 2 +
          (1 - 1 / (1 + 1 * ch.commSinrMin k)) * ‖inner ℂ hk (wc i)‖ ^ 2)) +
        ch.commSinrMin k * ch.noiseVar := by
      rw [lagrangian2_split, hu, show ‖0 - z k‖ ^ 2 - 1 * ‖z k‖ ^ 2 = 0 by simp, zero_add,
        lagrangian2_erase_sq ch v wc k z hb, one_mul]
    rw [hconst xB, hconst xk]; gcongr with i hi
    have hne := (Finset.mem_erase.mp hi).1
    simp [xB, optAuxXBoundary_ne ch v wc hne, optAuxX_ne ch v wc hne]
  obtain ⟨hopt, hdual⟩ := weak_duality_single f g zero_le_one hcomp hmin
  exact ⟨(isP2UserSinrFeasible_iff_mul hσ).mpr (le_of_eq hnorm_self.symm),
    fun xk hxk ↦ hopt xk (sub_nonpos.mpr ((isP2UserSinrFeasible_iff_mul hσ).mp hxk)), hdual⟩

private lemma exists_optAuxX_solution (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    ∃ xkOpt : Fin K → ℂ, IsP2UserSinrFeasible ch k xkOpt ∧ ∀ xk, IsP2UserSinrFeasible ch k xk →
      (∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - xkOpt i‖ ^ 2) ≤
        ∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - xk i‖ ^ 2 := by
  by_cases hu : inner ℂ (effUserChannel ch v k) (wc k) = 0
  · obtain ⟨hfeas, hopt, _⟩ := optAuxXBoundary_optimal_of_eq_zero ch hwp v wc k hu
    exact ⟨optAuxXBoundary ch v wc k, hfeas, hopt⟩
  · obtain ⟨lam2, _, _, hfeas, _, hopt, _⟩ := exists_kkt_optAuxX_of_ne_zero ch hwp v wc k hu
    exact ⟨optAuxX ch v wc k lam2, hfeas, hopt⟩

/-- Globally optimal solution to `\eqref{P2_penalty_31}` selected from the KKT bisection root
(when `h_k^H w_{c,k} ≠ 0`) or the boundary solution (when `h_k^H w_{c,k} = 0`). -/
noncomputable def optAuxXSol (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) : Fin K → ℂ :=
  Classical.choose (exists_optAuxX_solution ch hwp v wc k)

/-- Feasibility of `optAuxXSol` for `\eqref{P2_const1}`. -/
theorem optAuxXSol_feasible (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    IsP2UserSinrFeasible ch k (optAuxXSol ch hwp v wc k) :=
  (Classical.choose_spec (exists_optAuxX_solution ch hwp v wc k)).1

/-- Global optimality of `optAuxXSol` for `\eqref{P2_penalty_31}`. -/
theorem optAuxXSol_optimal (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) {xk : Fin K → ℂ}
    (hxk : IsP2UserSinrFeasible ch k xk) :
    (∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - optAuxXSol ch hwp v wc k i‖ ^ 2) ≤
      ∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - xk i‖ ^ 2 :=
  (Classical.choose_spec (exists_optAuxX_solution ch hwp v wc k)).2 xk hxk

/-! ### Auxiliary `y` Subproblem `\eqref{P2_penalty_32}`, Closed-Form Dual Root, and Optimality -/

/-- Lagrangian `\eqref{P2_penalty_32_larg}` of the auxiliary `y` subproblem `\eqref{P2_penalty_32}`.
-/
noncomputable def lagrangian3 (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) (lam3 : ℝ) : ℝ :=
  (∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - y i‖ ^ 2) +
    lam3 * (ch.radarSinrMin * ch.noiseVar - ∑ i : Fin K, ‖y i‖ ^ 2)
lemma lagrangian3_def (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) (lam3 : ℝ) : lagrangian3 ch wc y lam3 =
      (∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - y i‖ ^ 2) +
        lam3 * (ch.radarSinrMin * ch.noiseVar - ∑ i : Fin K, ‖y i‖ ^ 2) := by rfl

/-- Closed-form primal candidate `y_i^{c,\mathrm{opt}}(\lambda_3)` (`\eqref{P2_penalty_opt3}`). -/
noncomputable def optAuxY (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (lam3 : ℝ) :
    Fin K → EuclideanSpace ℂ (Fin Nr) :=
  fun i ↦ (1 - lam3)⁻¹ • WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)
lemma optAuxY_def (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (lam3 : ℝ) : optAuxY ch wc lam3 =
    fun i ↦ (1 - lam3)⁻¹ • WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) := by rfl
@[simp, grind =] lemma optAuxY_apply (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (lam3 : ℝ)
    (i : Fin K) : optAuxY ch wc lam3 i =
      (1 - lam3)⁻¹ • WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) := by rfl

private lemma euclid_complete_sq {n : ℕ} (a z : EuclideanSpace ℂ (Fin n)) {α : ℝ}
    (hα : α ≠ 0) :
    ‖a - z‖ ^ 2 + (α - 1) * ‖z‖ ^ 2 = α * ‖z - α⁻¹ • a‖ ^ 2 + (1 - 1 / α) * ‖a‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hα]; ring

/-- Completing-the-square identity for `lagrangian3` when `lam3 < 1`. -/
theorem lagrangian3_eq_optAuxY_add (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) {lam3 : ℝ} (h1 : lam3 < 1) :
    lagrangian3 ch wc y lam3 = lagrangian3 ch wc (optAuxY ch wc lam3) lam3 +
      (1 - lam3) * ∑ i : Fin K, ‖y i - optAuxY ch wc lam3 i‖ ^ 2 := by
  have ha : 1 - lam3 ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hreord : ∀ A B C : ℝ, A + (C - B) = (A - B) + C := fun _ _ _ ↦ by ring
  have hconst (z : Fin K → EuclideanSpace ℂ (Fin Nr)) : lagrangian3 ch wc z lam3 =
      (∑ i : Fin K, ((1 - lam3) * ‖z i - optAuxY ch wc lam3 i‖ ^ 2 +
        (1 - 1 / (1 - lam3)) * ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2)) +
        lam3 * ch.radarSinrMin * ch.noiseVar := by
    rw [lagrangian3_def, mul_sub, Finset.mul_sum, hreord, ← Finset.sum_sub_distrib]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [sub_eq_add_neg, add_sub_cancel_left] using
        euclid_complete_sq (WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)) (z i) ha
    · ring
  rw [hconst y, hconst (optAuxY ch wc lam3)]
  simp only [sub_self, norm_zero, sq, mul_zero, zero_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- Global optimality of `optAuxY` for `lagrangian3` when `lam3 < 1`. -/
theorem lagrangian3_optAuxY_le (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) {lam3 : ℝ} (h1 : lam3 < 1) :
    lagrangian3 ch wc (optAuxY ch wc lam3) lam3 ≤ lagrangian3 ch wc y lam3 := by
  rw [lagrangian3_eq_optAuxY_add ch wc y h1]
  have hpos : 0 ≤ (1 - lam3) * ∑ i : Fin K, ‖y i - optAuxY ch wc lam3 i‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr h1.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Sufficient half of `\eqref{P2_penalty_32_larg}` dual boundedness (`lam3 < 1`). -/
theorem caseI_lemma3_sufficient (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) {lam3 : ℝ}
    (h1 : lam3 < 1) : BddBelow (Set.range fun y ↦ lagrangian3 ch wc y lam3) :=
  ⟨lagrangian3 ch wc (optAuxY ch wc lam3) lam3,
    by rintro _ ⟨y, rfl⟩; exact lagrangian3_optAuxY_le ch wc y h1⟩

private lemma lagrangian3_update_zero (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (i₀ : Fin K)
    (z : EuclideanSpace ℂ (Fin Nr)) (lam3 : ℝ) :
    lagrangian3 ch wc (Function.update (0 : Fin K → EuclideanSpace ℂ (Fin Nr)) i₀ z) lam3 =
      (‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i₀).ofLp) - z‖ ^ 2 - lam3 * ‖z‖ ^ 2) +
        (∑ i ∈ Finset.univ.erase i₀, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2) +
        lam3 * ch.radarSinrMin * ch.noiseVar := by
  have hreord : ∀ A B C : ℝ, A + (C - B) = (A - B) + C := fun _ _ _ ↦ by ring
  rw [lagrangian3_def, mul_sub, Finset.mul_sum, hreord, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
  have her : ∑ i ∈ Finset.univ.erase i₀,
      (‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) -
        Function.update (0 : Fin K → EuclideanSpace ℂ (Fin Nr)) i₀ z i‖ ^ 2 -
        lam3 * ‖Function.update (0 : Fin K → EuclideanSpace ℂ (Fin Nr)) i₀ z i‖ ^ 2) =
      ∑ i ∈ Finset.univ.erase i₀, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [her]; ring

/-- Exact dual boundedness characterization for `lagrangian3`, including the boundary case
`λ_3 = 1, ∀ i, A w_{c,i} = 0` omitted in `ISACV4.tex:416-420`. -/
theorem caseI_lemma3_bddBelow_iff [NeZero K] [NeZero Nr] (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (lam3 : ℝ) : BddBelow (Set.range fun y ↦ lagrangian3 ch wc y lam3) ↔
      lam3 < 1 ∨ (lam3 = 1 ∧ ∀ i : Fin K, ch.targetMatrix *ᵥ (wc i).ofLp = 0) := by
  set a : Fin K → EuclideanSpace ℂ (Fin Nr) :=
    fun i ↦ WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)
  constructor
  · rintro ⟨B, hB⟩; by_contra hnot; push Not at hnot
    rcases eq_or_lt_of_le hnot.1 with rfl | hgt1
    · obtain ⟨i₀, hi₀⟩ := hnot.2 rfl
      have ha2 : 0 < ‖a i₀‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hi₀ (congrArg WithLp.ofLp h))
      refine false_of_lin_neg (B := B)
        (c := (∑ i : Fin K, ‖a i‖ ^ 2) + ch.radarSinrMin * ch.noiseVar) ha2 fun κ _ ↦ ?_
      have hself : ‖a i₀ - κ • a i₀‖ ^ 2 - 1 * ‖κ • a i₀‖ ^ 2 =
          -2 * κ * ‖a i₀‖ ^ 2 + ‖a i₀‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hval := lagrangian3_update_zero ch wc i₀ (κ • a i₀) 1
      have hsum_all := Finset.add_sum_erase Finset.univ (fun i ↦ ‖a i‖ ^ 2) (Finset.mem_univ i₀)
      have hle := hB ⟨Function.update 0 i₀ (κ • a i₀), rfl⟩
      rw [one_mul] at hself hval; rw [hself] at hval; dsimp only [a] at *; linarith
    · let i₀ : Fin K := 0
      let e₀ : EuclideanSpace ℂ (Fin Nr) := EuclideanSpace.single (0 : Fin Nr) (1 : ℂ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      refine false_of_quad_neg (B := B) (b := 2 * ‖a i₀‖)
        (c := (∑ i : Fin K, ‖a i‖ ^ 2) + lam3 * ch.radarSinrMin * ch.noiseVar)
        (sub_pos.mpr hgt1) fun κ hκ1 ↦ ?_
      have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
      have hself : ‖a i₀ - κ • e₀‖ ^ 2 - lam3 * ‖κ • e₀‖ ^ 2 =
          -(lam3 - 1) * κ ^ 2 - 2 * κ * inner ℝ (a i₀) e₀ + ‖a i₀‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, he₀, mul_one, Real.norm_of_nonneg hκ0, inner_smul_right]
        ring
      have hval := lagrangian3_update_zero ch wc i₀ (κ • e₀) lam3
      have hsum_all := Finset.add_sum_erase Finset.univ (fun i ↦ ‖a i‖ ^ 2) (Finset.mem_univ i₀)
      have hle := hB ⟨Function.update 0 i₀ (κ • e₀), rfl⟩
      have hin : -inner ℝ (a i₀) e₀ ≤ ‖a i₀‖ := (neg_le_abs _).trans
        (by simpa [he₀, mul_one] using abs_real_inner_le_norm (a i₀) e₀)
      have hlin : -2 * κ * inner ℝ (a i₀) e₀ ≤ 2 * ‖a i₀‖ * κ := by
        nlinarith [mul_le_mul_of_nonneg_left hin hκ0]
      rw [hself] at hval; dsimp only [a] at *; linarith
  · rintro (h1 | ⟨rfl, hzero⟩)
    · exact caseI_lemma3_sufficient ch wc h1
    · refine ⟨ch.radarSinrMin * ch.noiseVar, ?_⟩; rintro _ ⟨y, rfl⟩
      have hAW : ∀ i : Fin K, a i = 0 := fun i ↦ WithLp.ofLp_injective 2 (hzero i)
      dsimp only; rw [lagrangian3_def, one_mul]; simp [a] at hAW; simp [hAW]

/-- Boundary witness showing `lagrangian3` is constant and bounded below at `λ_3 = 1` when
`A w_{c,i} = 0` for all `i`. -/
theorem caseI_lemma3_boundary_counterexample :
    let ch : IrsRadcomChannels 1 0 1 1 1 :=
      { directUserChannel := 0, irsUserChannel := 0, bsIrsTxChannel := 0, irsBsRxChannel := 0,
        targetMatrix := 0, targetSteer := fun i ↦ Fin.elim0 i, noiseVar := 1,
        commSinrMin := fun _ ↦ 1, radarSinrMin := 1, crossCorrBound := 0 }
    let wc : Fin 1 → EuclideanSpace ℂ (Fin 1) := 0
    ch.IsWellPosed ∧ (∀ i : Fin 1, ch.targetMatrix *ᵥ (wc i).ofLp = 0) ∧
      BddBelow (Set.range fun y ↦ lagrangian3 ch wc y 1) := by
  intro ch wc
  have hwp : ch.IsWellPosed := by simp [IrsRadcomChannels.isWellPosed_iff, ch]
  have h0 : ∀ i : Fin 1, ch.targetMatrix *ᵥ (wc i).ofLp = 0 := fun _ ↦ by simp [ch]
  exact ⟨hwp, h0, (caseI_lemma3_bddBelow_iff ch wc 1).mpr (Or.inr ⟨rfl, h0⟩)⟩

/-- Power sum `Γ(λ_3) = ∑_i ‖y_i^{c,\mathrm{opt}}(\lambda_3)‖²` (`\eqref{P2_penalty_32_Gmama}`).
-/
noncomputable def gamma3 (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (lam3 : ℝ) : ℝ :=
  ∑ i : Fin K, ‖optAuxY ch wc lam3 i‖ ^ 2
lemma gamma3_def (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (lam3 : ℝ) :
    gamma3 ch wc lam3 = ∑ i : Fin K, ‖optAuxY ch wc lam3 i‖ ^ 2 := by rfl

/-- Closed-form expression `\eqref{P2_penalty_32_Gmama}` for `gamma3` when `lam3 ≠ 1`. -/
theorem gamma3_eq (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) {lam3 : ℝ} (h1 : lam3 ≠ 1) :
    gamma3 ch wc lam3 =
      (∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2) / (1 - lam3) ^ 2 := by
  rw [gamma3_def, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : 1 - lam3 ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [optAuxY_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]; field_simp [hne]

/-- Monotonicity of `gamma3` on `(-∞, 1)`. -/
theorem gamma3_mono_on (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) {lamA lamB : ℝ}
    (hAB : lamA ≤ lamB) (hB : lamB < 1) : gamma3 ch wc lamA ≤ gamma3 ch wc lamB := by
  rw [gamma3_eq ch wc (by linarith : lamA ≠ 1), gamma3_eq ch wc hB.ne]
  have hs : 0 ≤ ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact div_le_div_of_nonneg_left hs (sq_pos_of_pos (sub_pos.mpr hB))
    (sq_le_sq' (by linarith) (by linarith))

/-- Closed-form optimal dual variable `λ_3^{\mathrm{opt}}` for `\eqref{P2_penalty_32}` (returning
`1` in the boundary case `A w_{c,i} = 0` and `σ² r_{r,th} > 0`). -/
noncomputable def optLam3 (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) : ℝ :=
  let s := ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2
  let t := ch.radarSinrMin * ch.noiseVar; if t ≤ s then 0 else 1 - Real.sqrt (s / t)
lemma optLam3_def (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) : optLam3 ch wc =
    let s := ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2
    let t := ch.radarSinrMin * ch.noiseVar; if t ≤ s then 0 else 1 - Real.sqrt (s / t) := by rfl

/-- Nonnegativity of `optLam3`. -/
theorem optLam3_nonneg (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) : 0 ≤ optLam3 ch wc := by
  rw [optLam3_def]; dsimp only; split_ifs with h
  · exact le_rfl
  · have hs : 0 ≤ ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ht : 0 < ch.radarSinrMin * ch.noiseVar := lt_of_le_of_lt hs (lt_of_not_ge h)
    rw [sub_nonneg]; exact Real.sqrt_le_one.mpr ((div_le_one ht).mpr (lt_of_not_ge h).le)

/-- Closed-form globally optimal solution `y^*` to `\eqref{P2_penalty_32}`, handling both the
interior branch (`optAuxY`) and the boundary branch (`A w_{c,i} = 0`, `σ² r_{r,th} > 0`). -/
noncomputable def optAuxYSol [NeZero K] [NeZero Nr] (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    Fin K → EuclideanSpace ℂ (Fin Nr) :=
  let s := ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2
  let t := ch.radarSinrMin * ch.noiseVar
  if s = 0 ∧ 0 < t then Function.update (0 : Fin K → EuclideanSpace ℂ (Fin Nr)) (0 : Fin K)
    ((Real.sqrt t) • EuclideanSpace.single (0 : Fin Nr) (1 : ℂ))
  else optAuxY ch wc (optLam3 ch wc)
lemma optAuxYSol_def [NeZero K] [NeZero Nr] (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    optAuxYSol ch wc = let s := ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2
      let t := ch.radarSinrMin * ch.noiseVar
      if s = 0 ∧ 0 < t then Function.update (0 : Fin K → EuclideanSpace ℂ (Fin Nr)) (0 : Fin K)
        ((Real.sqrt t) • EuclideanSpace.single (0 : Fin Nr) (1 : ℂ))
      else optAuxY ch wc (optLam3 ch wc) := by rfl

private lemma norm_sq_optAuxY_boundary [NeZero K] [NeZero Nr] {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin K, ‖Function.update (0 : Fin K → EuclideanSpace ℂ (Fin Nr)) (0 : Fin K)
      ((Real.sqrt t) • EuclideanSpace.single (0 : Fin Nr) (1 : ℂ)) i‖ ^ 2 = t := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin K)), Function.update_self]
  have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin K),
      ‖Function.update (0 : Fin K → EuclideanSpace ℂ (Fin Nr)) (0 : Fin K)
        ((Real.sqrt t) • EuclideanSpace.single (0 : Fin Nr) (1 : ℂ)) i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]; simp
  rw [hrest, add_zero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t),
    PiLp.norm_single, norm_one, mul_one, Real.sq_sqrt ht]

private lemma optLam3_interior_props (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (hnbd : ¬ ((∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2) = 0 ∧
      0 < ch.radarSinrMin * ch.noiseVar)) :
    optLam3 ch wc < 1 ∧ ch.radarSinrMin * ch.noiseVar ≤ gamma3 ch wc (optLam3 ch wc) ∧
      optLam3 ch wc * (ch.radarSinrMin * ch.noiseVar - gamma3 ch wc (optLam3 ch wc)) = 0 := by
  set s := ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)‖ ^ 2
  set t := ch.radarSinrMin * ch.noiseVar
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hts : t ≤ s
  · have hl0 : optLam3 ch wc = 0 := by simp [optLam3_def, s, t, hts]
    exact ⟨hl0 ▸ zero_lt_one, by simpa [gamma3_def, hl0] using hts, by rw [hl0, zero_mul]⟩
  · push Not at hts; have ht0 : 0 < t := lt_of_le_of_lt hs0 hts
    have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm fun hs ↦ hnbd ⟨hs, ht0⟩)
    have hlval : optLam3 ch wc = 1 - Real.sqrt (s / t) := by
      simp [optLam3_def, s, t, not_le.mpr hts]
    have hl1 : optLam3 ch wc < 1 := by
      rw [hlval, sub_lt_self_iff]; exact Real.sqrt_pos.mpr (div_pos hspos ht0)
    have hgam : gamma3 ch wc (optLam3 ch wc) = t := by
      rw [gamma3_eq ch wc hl1.ne, hlval,
        show 1 - (1 - Real.sqrt (s / t)) = Real.sqrt (s / t) by ring,
        Real.sq_sqrt (div_nonneg hs0 ht0.le), div_div_cancel₀ hspos.ne']
    exact ⟨hl1, le_of_eq hgam.symm, by rw [hgam, sub_self, mul_zero]⟩

/-- Feasibility of `optAuxYSol` for `\eqref{P2_const2}`. -/
theorem optAuxYSol_feasible [NeZero K] [NeZero Nr] (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    IsP2RadarFeasible ch (optAuxYSol ch wc) := by
  rw [optAuxYSol_def, isP2RadarFeasible_iff]; dsimp only; split_ifs with hbd
  · rw [norm_sq_optAuxY_boundary hbd.2.le]
  · exact (optLam3_interior_props ch wc hbd).2.1

/-- Joint global optimality and strong duality of `optAuxYSol` for `\eqref{P2_penalty_32}`. -/
theorem optAuxYSol_optimal_and_strong_duality [NeZero K] [NeZero Nr]
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    (∀ y, IsP2RadarFeasible ch y →
      (∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - optAuxYSol ch wc i‖ ^ 2) ≤
        ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - y i‖ ^ 2) ∧
      (∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - optAuxYSol ch wc i‖ ^ 2) =
        sInf (Set.range fun y ↦ lagrangian3 ch wc y (optLam3 ch wc)) := by
  set a : Fin K → EuclideanSpace ℂ (Fin Nr) :=
    fun i ↦ WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp)
  set s := ∑ i : Fin K, ‖a i‖ ^ 2; set t := ch.radarSinrMin * ch.noiseVar
  let f : (Fin K → EuclideanSpace ℂ (Fin Nr)) → ℝ := fun y ↦ ∑ i : Fin K, ‖a i - y i‖ ^ 2
  let g : (Fin K → EuclideanSpace ℂ (Fin Nr)) → ℝ := fun y ↦ t - ∑ i : Fin K, ‖y i‖ ^ 2
  by_cases hbd : s = 0 ∧ 0 < t
  · have hl1 : optLam3 ch wc = 1 := by
      rw [optLam3_def]; dsimp only; split_ifs with hts
      · linarith [hbd.1, hbd.2]
      · rw [show ∑ i, ‖a i‖ ^ 2 = s from rfl, hbd.1, zero_div, Real.sqrt_zero, sub_zero]
    have hcomp : optLam3 ch wc * g (optAuxYSol ch wc) = 0 := by
      dsimp [g]; rw [optAuxYSol_def]; simp only [s, t, a, hbd, and_self, ↓reduceIte]
      rw [norm_sq_optAuxY_boundary hbd.2.le, sub_self, mul_zero]
    have hzero : ∀ i : Fin K, a i = 0 := fun i ↦ by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]
      exact le_antisymm ((Finset.single_le_sum (f := fun j ↦ ‖a j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hbd.1.le) (sq_nonneg _)
    have hmin : ∀ y, lagrangian3 ch wc (optAuxYSol ch wc) (optLam3 ch wc) ≤
        lagrangian3 ch wc y (optLam3 ch wc) := fun y ↦ by
      simp only [lagrangian3_def, hl1, one_mul]; simp [a] at hzero; simp [hzero]
    obtain ⟨hopt, hdual⟩ := weak_duality_single f g (optLam3_nonneg ch wc) hcomp hmin
    exact ⟨fun y hy ↦ hopt y (sub_nonpos.mpr (isP2RadarFeasible_iff.mp hy)), hdual⟩
  · obtain ⟨hl1, _, hcomp0⟩ := optLam3_interior_props ch wc hbd
    have hysol : optAuxYSol ch wc = optAuxY ch wc (optLam3 ch wc) := by
      rw [optAuxYSol_def]; simp only [s, t, a, hbd, ↓reduceIte]
    have hcomp : optLam3 ch wc * g (optAuxYSol ch wc) = 0 := by dsimp [g]; rwa [hysol]
    have hmin : ∀ y, lagrangian3 ch wc (optAuxYSol ch wc) (optLam3 ch wc) ≤
        lagrangian3 ch wc y (optLam3 ch wc) := fun y ↦ by
      rw [hysol]; exact lagrangian3_optAuxY_le ch wc y hl1
    obtain ⟨hopt, hdual⟩ := weak_duality_single f g (optLam3_nonneg ch wc) hcomp hmin
    exact ⟨fun y hy ↦ hopt y (sub_nonpos.mpr (isP2RadarFeasible_iff.mp hy)), hdual⟩

/-- Global optimality of `optAuxYSol` for `\eqref{P2_penalty_32}`. -/
theorem optAuxYSol_optimal [NeZero K] [NeZero Nr] (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    {y : Fin K → EuclideanSpace ℂ (Fin Nr)} (hy : IsP2RadarFeasible ch y) :
    (∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - optAuxYSol ch wc i‖ ^ 2) ≤
      ∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - y i‖ ^ 2 :=
  (optAuxYSol_optimal_and_strong_duality ch wc).1 y hy

/-- Strong duality for `optAuxYSol` and `optLam3` in `\eqref{P2_penalty_32}`. -/
theorem optAuxYSol_strong_duality [NeZero K] [NeZero Nr]
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    (∑ i : Fin K, ‖WithLp.toLp 2 (ch.targetMatrix *ᵥ (wc i).ofLp) - optAuxYSol ch wc i‖ ^ 2) =
      sInf (Set.range fun y ↦ lagrangian3 ch wc y (optLam3 ch wc)) :=
  (optAuxYSol_optimal_and_strong_duality ch wc).2

/-! ### Outer Penalty Update, Termination Indicator, and Algorithm 1 Monotonicity -/

/-- Outer penalty coefficient sequence `\rho^t = c \rho^{t-1}` (`\eqref{updatecoefficient}`). -/
def outerPenaltySeq (ρ₀ c : ℝ) (t : ℕ) : ℝ := c ^ t * ρ₀
lemma outerPenaltySeq_def (ρ₀ c : ℝ) (t : ℕ) : outerPenaltySeq ρ₀ c t = c ^ t * ρ₀ := by rfl

/-- Recurrence `ρ^{t+1} = c ρ^t` (`\eqref{updatecoefficient}`). -/
theorem outerPenaltySeq_succ (ρ₀ c : ℝ) (t : ℕ) :
    outerPenaltySeq ρ₀ c (t + 1) = c * outerPenaltySeq ρ₀ c t := by
  rw [outerPenaltySeq_def, outerPenaltySeq_def, pow_succ', mul_assoc]

/-- Positivity of `outerPenaltySeq` for positive `ρ₀` and `c`. -/
theorem outerPenaltySeq_pos {ρ₀ c : ℝ} (hρ : 0 < ρ₀) (hc : 0 < c) (t : ℕ) :
    0 < outerPenaltySeq ρ₀ c t := by rw [outerPenaltySeq_def]; positivity

/-- Convergence `ρ^t → 0` as `t → ∞` when `0 ≤ c < 1`. -/
theorem outerPenaltySeq_tendsto_zero (ρ₀ : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Filter.Tendsto (outerPenaltySeq ρ₀ c) Filter.atTop (nhds 0) := by
  rw [show outerPenaltySeq ρ₀ c = fun t : ℕ ↦ c ^ t * ρ₀ from funext (outerPenaltySeq_def ρ₀ c)]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ρ₀

/-- Termination indicator `ξ` (`\eqref{terminationindicator}`, `ISACV4.tex:456`). -/
noncomputable def terminationIndicator (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) : ℝ :=
  ((max (Finset.univ.sup fun p : Fin K × Fin K ↦
      ‖inner ℂ (effUserChannel ch v p.1) (wc p.2) - x p.1 p.2‖₊ ^ 2)
    (Finset.univ.sup fun i : Fin K ↦
      ‖ch.targetMatrix *ᵥ (wc i).ofLp - (y i).ofLp‖₊ ^ 2) : NNReal) : ℝ)
lemma terminationIndicator_def (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    terminationIndicator ch v wc x y = ((max (Finset.univ.sup fun p : Fin K × Fin K ↦
        ‖inner ℂ (effUserChannel ch v p.1) (wc p.2) - x p.1 p.2‖₊ ^ 2)
      (Finset.univ.sup fun i : Fin K ↦
        ‖ch.targetMatrix *ᵥ (wc i).ofLp - (y i).ofLp‖₊ ^ 2) : NNReal) : ℝ) := by rfl

/-- Nonnegativity of `terminationIndicator`. -/
theorem terminationIndicator_nonneg (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    0 ≤ terminationIndicator ch v wc x y := NNReal.coe_nonneg _

/-- Exact equivalence `terminationIndicator = 0 ↔ IsP2Coupling`. -/
theorem terminationIndicator_eq_zero_iff (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (y : Fin K → EuclideanSpace ℂ (Fin Nr)) :
    terminationIndicator ch v wc x y = 0 ↔ IsP2Coupling ch v wc x y := by
  rw [terminationIndicator_def, NNReal.coe_eq_zero, ← le_zero_iff, max_le_iff,
    Finset.sup_le_iff, Finset.sup_le_iff, isP2Coupling_iff]
  simp only [Finset.mem_univ, forall_true_left, le_zero_iff, sq_eq_zero_iff, nnNorm_eq_zero,
    sub_eq_zero, Prod.forall]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ WithLp.ofLp_injective 2 (h2 i)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ congrArg WithLp.ofLp (h2 i)⟩⟩

/-- Sequential coordinate sweep over `m : Fin M` applying `optPhaseCorrected`. -/
noncomputable def phaseUpdateSweep (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) : Fin M → ℂ := (List.finRange M).foldl
  (fun vCur m ↦ Function.update vCur m (optPhaseCorrected ch vCur wc x m)) v
lemma phaseUpdateSweep_def (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) : phaseUpdateSweep ch v wc x = (List.finRange M).foldl
      (fun vCur m ↦ Function.update vCur m (optPhaseCorrected ch vCur wc x m)) v := by rfl

private lemma foldl_phaseUpdate_unit_and_le {ρ : ℝ} (hρ : 0 < ρ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) (ms : List (Fin M)) :
    ∀ v : Fin M → ℂ, isUnitModulus v →
      let v' := ms.foldl (fun vCur m ↦ Function.update vCur m (optPhaseCorrected ch vCur wc x m)) v
      isUnitModulus v' ∧ penaltyObj ch ρ v' wc x y ≤ penaltyObj ch ρ v wc x y := by
  induction ms with
  | nil => intro v hv; exact ⟨hv, le_rfl⟩
  | cons m tl ih =>
    intro v hv; let v1 := Function.update v m (optPhaseCorrected ch v wc x m)
    have hv1 : isUnitModulus v1 := by
      rw [isUnitModulus_iff]; intro j; by_cases hjm : j = m
      · subst hjm; simp [v1]
      · simp [v1, hjm, isUnitModulus_iff.mp hv j]
    have hstep : penaltyObj ch ρ v1 wc x y ≤ penaltyObj ch ρ v wc x y := by
      conv_rhs => rw [(Function.update_eq_self m v).symm]
      exact optPhaseCorrected_min_penaltyObj ch hρ v wc x y m (isUnitModulus_iff.mp hv m)
    obtain ⟨hv2, hle2⟩ := ih v1 hv1; exact ⟨hv2, hle2.trans hstep⟩

/-- Unit-modulus preservation under `phaseUpdateSweep`. -/
theorem isUnitModulus_phaseUpdateSweep (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (hv : isUnitModulus v) : isUnitModulus (phaseUpdateSweep ch v wc x) :=
  (foldl_phaseUpdate_unit_and_le ch zero_lt_one wc x 0 (List.finRange M) v hv).1

/-- Monotone descent of `penaltyObj` across `phaseUpdateSweep` when `0 < ρ`. -/
theorem penaltyObj_phaseUpdateSweep_le {ρ : ℝ} (hρ : 0 < ρ) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) (hv : isUnitModulus v) :
    penaltyObj ch ρ (phaseUpdateSweep ch v wc x) wc x y ≤ penaltyObj ch ρ v wc x y :=
  (foldl_phaseUpdate_unit_and_le ch hρ wc x y (List.finRange M) v hv).2

/-- Parallel block update for `{x_{k,i}^c}` solving `\eqref{P2_penalty_31}` for each user `k`. -/
noncomputable def optAuxXBlock (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) : Fin K → Fin K → ℂ :=
  fun k ↦ optAuxXSol ch hwp v wc k
lemma optAuxXBlock_def (hwp : ch.IsWellPosed) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    optAuxXBlock ch hwp v wc = fun k ↦ optAuxXSol ch hwp v wc k := by rfl

/-- Monotone descent of `penaltyObj` across the `x` block update `optAuxXBlock`. -/
theorem penaltyObj_optAuxXBlock_le (hwp : ch.IsWellPosed) {ρ : ℝ} (hρ : 0 < ρ)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr))
    (hx : ∀ k : Fin K, IsP2UserSinrFeasible ch k (x k)) :
    penaltyObj ch ρ v wc (optAuxXBlock ch hwp v wc) y ≤ penaltyObj ch ρ v wc x y := by
  simp only [penaltyObj_def]
  have hsum : ∑ k : Fin K, ∑ i : Fin K,
      ‖inner ℂ (effUserChannel ch v k) (wc i) - optAuxXBlock ch hwp v wc k i‖ ^ 2 ≤
      ∑ k : Fin K, ∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i) - x k i‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ optAuxXSol_optimal ch hwp v wc k (hx k)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl) (by positivity))

/-- Monotone descent of `penaltyObj` across the `y` block update `optAuxYSol`. -/
theorem penaltyObj_optAuxYSol_le [NeZero K] [NeZero Nr] {ρ : ℝ} (hρ : 0 < ρ) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (x : Fin K → Fin K → ℂ)
    (y : Fin K → EuclideanSpace ℂ (Fin Nr)) (hy : IsP2RadarFeasible ch y) :
    penaltyObj ch ρ v wc x (optAuxYSol ch wc) ≤ penaltyObj ch ρ v wc x y := by
  simp only [penaltyObj_def]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (optAuxYSol_optimal ch wc hy)) (by positivity))

/-- Inner-layer monotone descent across one full cycle (`optBeamformer` → `phaseUpdateSweep` →
`optAuxXBlock` → `optAuxYSol`), preserving `IsP2PenaltyFeasible`. -/
theorem alg1_inner_monotone_descent [NeZero K] [NeZero Nr] (hwp : ch.IsWellPosed) {ρ : ℝ}
    (hρ : 0 < ρ) (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (x : Fin K → Fin K → ℂ) (y : Fin K → EuclideanSpace ℂ (Fin Nr))
    (hfeas : IsP2PenaltyFeasible ch v x y) :
    let wc' := optBeamformer ch ρ v x y
    let v' := phaseUpdateSweep ch v wc' x
    let x' := optAuxXBlock ch hwp v' wc'
    let y' := optAuxYSol ch wc'
    IsP2PenaltyFeasible ch v' x' y' ∧
      penaltyObj ch ρ v' wc' x' y' ≤ penaltyObj ch ρ v' wc' x' y ∧
      penaltyObj ch ρ v' wc' x' y ≤ penaltyObj ch ρ v' wc' x y ∧
      penaltyObj ch ρ v' wc' x y ≤ penaltyObj ch ρ v wc' x y ∧
      penaltyObj ch ρ v wc' x y ≤ penaltyObj ch ρ v wc x y ∧
      penaltyObj ch ρ v' wc' x' y' ≤ penaltyObj ch ρ v wc x y := by
  intro wc' v' x' y'; rw [isP2PenaltyFeasible_iff] at hfeas ⊢
  have h1 := penaltyObj_optBeamformer_le ch hρ v wc x y
  have h2 := penaltyObj_phaseUpdateSweep_le ch hρ v wc' x y hfeas.1
  have h3 := penaltyObj_optAuxXBlock_le ch hwp hρ v' wc' x y hfeas.2.1
  have h4 := penaltyObj_optAuxYSol_le ch hρ v' wc' x' y hfeas.2.2
  exact ⟨⟨isUnitModulus_phaseUpdateSweep ch v wc' x hfeas.1,
    fun k ↦ optAuxXSol_feasible ch hwp v' wc' k, optAuxYSol_feasible ch wc'⟩,
    h4, h3, h2, h1, h4.trans (h3.trans (h2.trans h1))⟩

end

end

end Papers.arxiv_2203_14532
