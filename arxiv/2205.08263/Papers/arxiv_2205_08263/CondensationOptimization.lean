module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Kariminezhad, Soheil Gherekhloo,
Aydin Sezgin, "Contact-less Material Probing with Distributed Sensors: Joint Sensing and
Communication Optimization", arXiv:2205.08263 (v1), https://arxiv.org/abs/2205.08263.
Original paper copyright (c) 2022 Ali Kariminezhad, Soheil Gherekhloo, Aydin Sezgin,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_08263.Optimization
import Mathlib.Tactic.FinCases

/-!
# Contact-less Material Probing with Distributed Sensors: Monomial Condensation and Algorithm 1

Formalization of Section V-A (Eqs. (31)–(36), `\eqref{SigPosy}`, `\eqref{INSR1}`, `\eqref{SigmaD}`,
`\eqref{def2}`, `\eqref{cjk}`, Problem (35) `\eqref{A2}`, and Algorithm 1 `\label{alg:MRC}`) of
Ali Kariminezhad, Soheil Gherekhloo, and Aydin Sezgin, *Contact-less Material Probing with
Distributed Sensors: Joint Sensing and Communication Optimization* (`arXiv:2205.08263v1`) in
`namespace Papers.arxiv_2205_08263`.

All declarations are proved under standard Lean axioms.

## Main declarations

- **Signomial Splitting & Complementary GP (Eqs. (31)–(32))**: `mrcInterferencePosPart`,
  `mrcInterferenceNegPart`, `mrcInterferencePower_eq_posPart_sub_negPart`,
  `isPosynomialFun_mrcInterferencePosPart`, `isPosynomialFun_mrcInterferenceNegPart`,
  `invSinr_le_one_iff_complementaryRatio_le_one`, `mrcInvSinr_le_one_iff_complementaryRatio_le_one`,
  `mrcSinr_ge_iff_complementaryRatio_le_one`.
- **Target/Clutter Complementary GP & Abstract Condensation (Eqs. (34)–(36))**:
  `mrcComplementaryNum`, `mrcSigmaD`, `mrcDesiredMonomial`, `mrcCondensedSigmaD`,
  `mrcCondensationWeight`, `mrcCondensedSigmaD_le_mrcSigmaD`, `mrcCondensedSigmaD_self`,
  `mrcResourceSet`, `IsMrcCondensedGPFeasible`, `isComplementaryGPFeasible_iff_isMrcJointFeasible`,
  `IsMrcCondensedGPFeasible.isMrcJointFeasible`, `IsMrcJointFeasible.isMrcCondensedGPFeasible_self`,
  `mrcAlg1_iterates_feasible`, `mrcAlg1_totalPowerCost_antitone`, `mrcAlg1_totalPowerCost_tendsto`.
- **Explicit Eq. (34) Monomial Decomposition & Concrete Algorithm 1**:
  `mrcSigmaDPosTermCoeff`, `mrcSigmaDMonomialIdx`, `mrcSigmaDMonomial`,
  `isMonomialFun_mrcSigmaDMonomial`, `sum_mrcSigmaDMonomial_eq_mrcSigmaD`,
  `nonempty_mrcSigmaDMonomialIdx`, `mrcCondensedSigmaDConcrete`, `mrcCondensationWeightConcrete`,
  `IsMrcAlg1SubproblemFeasible`, `isPosynomialFun_mrcAlg1Constraint`,
  `convexOn_expVec_mrcAlg1Constraint`, `mrcCondensedSigmaDConcrete_le_mrcSigmaD`,
  `mrcCondensedSigmaDConcrete_self`, `IsMrcAlg1SubproblemFeasible.isMrcJointFeasible`,
  `IsMrcJointFeasible.isMrcAlg1SubproblemFeasible_self`, `mrcAlg1_concrete_iterates_feasible`,
  `mrcAlg1_concrete_totalPowerCost_antitone`, `mrcAlg1_concrete_totalPowerCost_tendsto`,
  `mrcAlg1_concrete_nonvacuity_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08263

open Filter Finset Matrix Set
open scoped InnerProductSpace

/-! ### 1. Signomial Splitting and Complementary GP Ratio (Eqs. (31)–(32)) -/

section SignomialSplitting

variable {K R N : ℕ} (δ Q : Fin N → ℝ) (α : Fin K → ℝ)
  (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))

/-- Positive-coefficient posynomial component $\Sigma_{j, \mathrm{int}}^{(1)}$ in the signomial
splitting $\Sigma_{j_{\mathrm{int}}} = \Sigma_{j, \mathrm{int}}^{(1)} -
\Sigma_{j, \mathrm{int}}^{(2)}$ (Eq. (31), `\eqref{SigPosy}`). -/
noncomputable def mrcInterferencePosPart (j : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.erase j,
    δ i * Q i * ∑ k : Fin K, ∑ l : Fin K, α k * α l * max (mrcCrossCoeff g f j i k l) 0

/-- Definitional expansion of `mrcInterferencePosPart`. -/
theorem mrcInterferencePosPart_def (j : Fin N) :
    mrcInterferencePosPart δ Q α g f j =
      ∑ i ∈ Finset.univ.erase j,
        δ i * Q i * ∑ k : Fin K, ∑ l : Fin K, α k * α l * max (mrcCrossCoeff g f j i k l) 0 := rfl

/-- Negative-coefficient posynomial component $\Sigma_{j, \mathrm{int}}^{(2)}$ in the signomial
splitting $\Sigma_{j_{\mathrm{int}}} = \Sigma_{j, \mathrm{int}}^{(1)} -
\Sigma_{j, \mathrm{int}}^{(2)}$ (Eq. (31), `\eqref{SigPosy}`). -/
noncomputable def mrcInterferenceNegPart (j : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.erase j,
    δ i * Q i * ∑ k : Fin K, ∑ l : Fin K, α k * α l * max (-mrcCrossCoeff g f j i k l) 0

/-- Definitional expansion of `mrcInterferenceNegPart`. -/
theorem mrcInterferenceNegPart_def (j : Fin N) :
    mrcInterferenceNegPart δ Q α g f j =
      ∑ i ∈ Finset.univ.erase j,
        δ i * Q i * ∑ k : Fin K, ∑ l : Fin K, α k * α l * max (-mrcCrossCoeff g f j i k l) 0 := rfl

/-- **Difference-of-Posynomials Decomposition of $\Sigma_{j_{\mathrm{int}}}$** (Eq. (31),
`\eqref{SigPosy}`): $\Sigma_{j_{\mathrm{int}}} = \Sigma_{j, \mathrm{int}}^{(1)} -
\Sigma_{j, \mathrm{int}}^{(2)}$. -/
theorem mrcInterferencePower_eq_posPart_sub_negPart (j : Fin N) :
    mrcInterferencePower δ Q α g f j =
      mrcInterferencePosPart δ Q α g f j - mrcInterferenceNegPart δ Q α g f j := by
  rw [mrcInterferencePower_eq_sum_mrcCrossCoeff, mrcInterferencePosPart_def,
    mrcInterferenceNegPart_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmax : max (mrcCrossCoeff g f j i k l) 0 - max (-mrcCrossCoeff g f j i k l) 0 =
      mrcCrossCoeff g f j i k l := by
    rcases le_total 0 (mrcCrossCoeff g f j i k l) with hc | hc
    · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), sub_zero]
    · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc), zero_sub, neg_neg]
  rw [← mul_sub, hmax]

end SignomialSplitting

/-- Nonnegativity of `mrcInterferencePosPart` when $\delta_i, Q_i, \alpha_k \ge 0$. -/
theorem mrcInterferencePosPart_nonneg {K R N : ℕ} {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hQ : ∀ i, 0 ≤ Q i) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) :
    0 ≤ mrcInterferencePosPart δ Q α g f j :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hδ i) (hQ i)) <|
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (hα k) (hα l)) (le_max_right _ _)

/-- Nonnegativity of `mrcInterferenceNegPart` when $\delta_i, Q_i, \alpha_k \ge 0$. -/
theorem mrcInterferenceNegPart_nonneg {K R N : ℕ} {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hQ : ∀ i, 0 ≤ Q i) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) :
    0 ≤ mrcInterferenceNegPart δ Q α g f j :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hδ i) (hQ i)) <|
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (hα k) (hα l)) (le_max_right _ _)

/-- Under `SatisfiesPhasePosynomialCond g j`, `mrcInterferenceNegPart` vanishes identically. -/
theorem mrcInterferenceNegPart_eq_zero_of_satisfiesPhasePosynomialCond {K R N : ℕ}
    (δ Q : Fin N → ℝ) (α : Fin K → ℝ) {g : Fin N → Fin K → ℂ}
    (f : Fin K → EuclideanSpace ℂ (Fin R)) {j : Fin N}
    (hphase : SatisfiesPhasePosynomialCond g j) :
    mrcInterferenceNegPart δ Q α g f j = 0 := by
  rw [mrcInterferenceNegPart_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have h0 : (∑ k : Fin K, ∑ l : Fin K, α k * α l * max (-mrcCrossCoeff g f j i k l) 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      have hnonneg := mrcCrossCoeff_nonneg_of_satisfiesPhasePosynomialCond f hphase
        (Finset.ne_of_mem_erase hi) k l
      rw [max_eq_right (neg_nonpos.mpr hnonneg), mul_zero]
  rw [h0, mul_zero]

/-- When $G_{i, m} \ge 0$ and $Q_i \ge 0$, `mrcInterferencePosPart` is a posynomial. -/
theorem isPosynomialFun_mrcInterferencePosPart {K R N N_t : ℕ}
    {G : Fin N → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m) {Q : Fin N → ℝ} (hQ : ∀ i, 0 ≤ Q i)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) :
    Optimization.IsPosynomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦
        mrcInterferencePosPart (linearIncidentPower G (txPowerOf x)) Q (sensorAmpOf x) g f j) := by
  refine (Optimization.IsPosynomialFun.sum (Finset.univ.erase j) fun i _ ↦
    ((isPosynomialFun_linearIncidentPower (hG i)).smul_nonneg (hQ i)).mul
      (Optimization.IsPosynomialFun.sum Finset.univ fun k _ ↦
        Optimization.IsPosynomialFun.sum Finset.univ fun l _ ↦
          ((isPosynomialFun_sensorAmpOf k).mul (isPosynomialFun_sensorAmpOf l)).smul_nonneg
            (le_max_right (mrcCrossCoeff g f j i k l) 0))).congr fun x _ ↦ ?_
  rw [mrcInterferencePosPart_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; · ring
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- When $G_{i, m} \ge 0$ and $Q_i \ge 0$, `mrcInterferenceNegPart` is a posynomial. -/
theorem isPosynomialFun_mrcInterferenceNegPart {K R N N_t : ℕ}
    {G : Fin N → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m) {Q : Fin N → ℝ} (hQ : ∀ i, 0 ≤ Q i)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) :
    Optimization.IsPosynomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦
        mrcInterferenceNegPart (linearIncidentPower G (txPowerOf x)) Q (sensorAmpOf x) g f j) := by
  refine (Optimization.IsPosynomialFun.sum (Finset.univ.erase j) fun i _ ↦
    ((isPosynomialFun_linearIncidentPower (hG i)).smul_nonneg (hQ i)).mul
      (Optimization.IsPosynomialFun.sum Finset.univ fun k _ ↦
        Optimization.IsPosynomialFun.sum Finset.univ fun l _ ↦
          ((isPosynomialFun_sensorAmpOf k).mul (isPosynomialFun_sensorAmpOf l)).smul_nonneg
            (le_max_right (-mrcCrossCoeff g f j i k l) 0))).congr fun x _ ↦ ?_
  rw [mrcInterferenceNegPart_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; · ring
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Algebraic equivalence between the inverse-SINR inequality (Eq. (29), `\eqref{INSR}`) and the
complementary GP ratio inequality (Eq. (32), `\eqref{INSR1}`). -/
theorem invSinr_le_one_iff_complementaryRatio_le_one
    {ψ s_des s_int_pos s_int_neg s_ns s_nfc : ℝ}
    (hdes : 0 < s_des) (hden : 0 < s_des + ψ * s_int_neg) :
    ψ * ((s_int_pos - s_int_neg) + s_ns + s_nfc) / s_des ≤ 1 ↔
      ψ * (s_int_pos + s_ns + s_nfc) / (s_des + ψ * s_int_neg) ≤ 1 := by
  rw [div_le_iff₀ hdes, div_le_iff₀ hden]; constructor <;> intro h <;> linarith

/-- Equivalence between the MRC inverse-SINR constraint (Eq. (29), `\eqref{INSR}`) and the
complementary GP ratio constraint (Eq. (32), `\eqref{INSR1}`). -/
theorem mrcInvSinr_le_one_iff_complementaryRatio_le_one {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (σ_sq_s : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) {ψ_j : ℝ} (hψ : 0 ≤ ψ_j) (j : Fin N)
    (hdes : 0 < mrcDesiredPower (δ j) (Q j) α (g j) f) :
    ψ_j * (mrcInterferencePower δ Q α g f j + mrcSensorNoisePower α σ_sq_s (g j) f +
        mrcFcNoisePower σ_fc_sq α (g j) f) / mrcDesiredPower (δ j) (Q j) α (g j) f ≤ 1 ↔
      ψ_j * (mrcInterferencePosPart δ Q α g f j + mrcSensorNoisePower α σ_sq_s (g j) f +
        mrcFcNoisePower σ_fc_sq α (g j) f) /
        (mrcDesiredPower (δ j) (Q j) α (g j) f +
          ψ_j * mrcInterferenceNegPart δ Q α g f j) ≤ 1 := by
  rw [mrcInterferencePower_eq_posPart_sub_negPart]
  have hneg : 0 ≤ mrcInterferenceNegPart δ Q α g f j :=
    mrcInterferenceNegPart_nonneg hδ hQ hα g f j
  exact invSinr_le_one_iff_complementaryRatio_le_one hdes (by positivity)

/-- Direct equivalence between the MRC SINR constraint $\psi_j \le \rho_j^{(\mathrm{MR})}$
(`\eqref{A11}`) and the complementary GP ratio constraint (Eq. (32), `\eqref{INSR1}`). -/
theorem mrcSinr_ge_iff_complementaryRatio_le_one {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (σ_sq_s : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) {ψ_j : ℝ} (hψ : 0 ≤ ψ_j) (j : Fin N)
    (hdes : 0 < mrcDesiredPower (δ j) (Q j) α (g j) f)
    (hden : 0 < mrcInterferencePower δ Q α g f j + mrcSensorNoisePower α σ_sq_s (g j) f +
      mrcFcNoisePower σ_fc_sq α (g j) f) :
    ψ_j ≤ mrcSinr δ Q α σ_sq_s g f σ_fc_sq j ↔
      ψ_j * (mrcInterferencePosPart δ Q α g f j + mrcSensorNoisePower α σ_sq_s (g j) f +
        mrcFcNoisePower σ_fc_sq α (g j) f) /
        (mrcDesiredPower (δ j) (Q j) α (g j) f +
          ψ_j * mrcInterferenceNegPart δ Q α g f j) ≤ 1 :=
  (mrcSinr_ge_iff_invSinr_le_one δ Q α σ_sq_s g f σ_fc_sq ψ_j j hdes hden).trans
    (mrcInvSinr_le_one_iff_complementaryRatio_le_one hδ hQ hα σ_sq_s g f σ_fc_sq hψ j hdes)

/-! ### 2. Target/Clutter Complementary GP and Abstract Monomial Condensation (Eqs. (34)–(36)) -/

section ComplementaryNumDen

variable {K R N_t N_c : ℕ}
  (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)

/-- Posynomial numerator $\psi_j (\Sigma_{j, \mathrm{int}}^{(1)} + \Sigma_{j_{n_{\mathrm{s}}}} +
\Sigma_{j_{n_{\mathrm{fc}}}})$ of the complementary GP SINR constraint for target
$j \in \mathcal{N}^t$ (evaluated at `Fin.castAdd N_c j`; numerator of Eq. (32), `\eqref{INSR1}`). -/
noncomputable def mrcComplementaryNum (σ_sq_s : Fin K → ℝ) (g : Fin (N_t + N_c) → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ) (j : Fin N_t)
    (x : Fin N_t ⊕ Fin K → ℝ) : ℝ :=
  ψ j * (mrcInterferencePosPart (linearIncidentPower G (txPowerOf x)) Q (sensorAmpOf x) g f
      (Fin.castAdd N_c j) +
    mrcSensorNoisePower (sensorAmpOf x) σ_sq_s (g (Fin.castAdd N_c j)) f +
    mrcFcNoisePower σ_fc_sq (sensorAmpOf x) (g (Fin.castAdd N_c j)) f)

/-- Definitional expansion of `mrcComplementaryNum`. -/
theorem mrcComplementaryNum_def (σ_sq_s : Fin K → ℝ) (g : Fin (N_t + N_c) → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ) (j : Fin N_t)
    (x : Fin N_t ⊕ Fin K → ℝ) :
    mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq j x =
      ψ j * (mrcInterferencePosPart (linearIncidentPower G (txPowerOf x)) Q (sensorAmpOf x) g f
          (Fin.castAdd N_c j) +
        mrcSensorNoisePower (sensorAmpOf x) σ_sq_s (g (Fin.castAdd N_c j)) f +
        mrcFcNoisePower σ_fc_sq (sensorAmpOf x) (g (Fin.castAdd N_c j)) f) := rfl

/-- Posynomial denominator
$\Sigma_{j_D} = \Sigma_{j_{\mathrm{des}}} + \psi_j \Sigma_{j, \mathrm{int}}^{(2)}$ for target
$j \in \mathcal{N}^t$ (evaluated at `Fin.castAdd N_c j`; Eq. (34), `\eqref{SigmaD}`). -/
noncomputable def mrcSigmaD (g : Fin (N_t + N_c) → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N_t) (x : Fin N_t ⊕ Fin K → ℝ) : ℝ :=
  mrcDesiredPower (linearIncidentPower G (txPowerOf x) (Fin.castAdd N_c j))
      (Q (Fin.castAdd N_c j)) (sensorAmpOf x) (g (Fin.castAdd N_c j)) f +
    ψ j * mrcInterferenceNegPart (linearIncidentPower G (txPowerOf x)) Q (sensorAmpOf x) g f
      (Fin.castAdd N_c j)

/-- Definitional expansion of `mrcSigmaD`. -/
theorem mrcSigmaD_def (g : Fin (N_t + N_c) → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N_t) (x : Fin N_t ⊕ Fin K → ℝ) :
    mrcSigmaD G Q ψ g f j x =
      mrcDesiredPower (linearIncidentPower G (txPowerOf x) (Fin.castAdd N_c j))
          (Q (Fin.castAdd N_c j)) (sensorAmpOf x) (g (Fin.castAdd N_c j)) f +
        ψ j * mrcInterferenceNegPart (linearIncidentPower G (txPowerOf x)) Q (sensorAmpOf x) g f
          (Fin.castAdd N_c j) := rfl

end ComplementaryNumDen

/-- When $G_{i, m}, Q_i, \psi_j, \sigma_{n_k}^2, \sigma_{\mathrm{fc}}^2 \ge 0$,
`mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq j` is a posynomial. -/
theorem isPosynomialFun_mrcComplementaryNum {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) {ψ : Fin N_t → ℝ} {j : Fin N_t} (hψ : 0 ≤ ψ j)
    {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k) (g : Fin (N_t + N_c) → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) {σ_fc_sq : ℝ} (hfc : 0 ≤ σ_fc_sq) :
    Optimization.IsPosynomialFun (mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq j) :=
  (((isPosynomialFun_mrcInterferencePosPart hG hQ g f (Fin.castAdd N_c j)).add
    (isPosynomialFun_mrcSensorNoisePower hσ (g (Fin.castAdd N_c j)) f)).add
    (isPosynomialFun_mrcFcNoisePower hfc (g (Fin.castAdd N_c j)) f)).smul_nonneg hψ

/-- Nonnegativity of `mrcComplementaryNum` on `StrictPosOrthant (Fin N_t ⊕ Fin K)`. -/
theorem mrcComplementaryNum_nonneg {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) {ψ : Fin N_t → ℝ} {j : Fin N_t} (hψ : 0 ≤ ψ j)
    {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k) (g : Fin (N_t + N_c) → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) {σ_fc_sq : ℝ} (hfc : 0 ≤ σ_fc_sq)
    {x : Fin N_t ⊕ Fin K → ℝ} (hx : Optimization.IsPositiveVec x) :
    0 ≤ mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq j x :=
  (isPosynomialFun_mrcComplementaryNum hG hQ hψ hσ g f hfc).nonneg hx

/-- When $G_{i, m}, Q_i, \psi_j \ge 0$, `mrcSigmaD G Q ψ g f j` (Eq. (34), `\eqref{SigmaD}`) is a
posynomial on `StrictPosOrthant (Fin N_t ⊕ Fin K)`. -/
theorem isPosynomialFun_mrcSigmaD {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) {ψ : Fin N_t → ℝ} {j : Fin N_t} (hψ : 0 ≤ ψ j)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    Optimization.IsPosynomialFun (mrcSigmaD G Q ψ g f j) :=
  (isPosynomialFun_mrcDesiredPower (hG (Fin.castAdd N_c j)) (hQ (Fin.castAdd N_c j))
      (g (Fin.castAdd N_c j)) f).add
    ((isPosynomialFun_mrcInterferenceNegPart hG hQ g f (Fin.castAdd N_c j)).smul_nonneg hψ)

section DesiredMonomial

variable {K R N N_t : ℕ} (G : Fin N → Fin N_t → ℝ) (Q : Fin N → ℝ)
  (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))

/-- Individual generalized monomial term in $\Sigma_{j_{\mathrm{des}}}$
(Eq. (25) `\eqref{des}` and Eq. (34) `\eqref{SigmaD}`). -/
noncomputable def mrcDesiredMonomial (j : Fin N) (mkl : Fin N_t × Fin K × Fin K)
    (x : Fin N_t ⊕ Fin K → ℝ) : ℝ :=
  (G j mkl.1 * Q j * ‖g j mkl.2.1‖ ^ 2 * ‖f mkl.2.1‖ ^ 2 * ‖g j mkl.2.2‖ ^ 2 * ‖f mkl.2.2‖ ^ 2) *
    (txPowerOf x mkl.1 * sensorAmpOf x mkl.2.1 * sensorAmpOf x mkl.2.2)

/-- Definitional expansion of `mrcDesiredMonomial`. -/
theorem mrcDesiredMonomial_def (j : Fin N) (mkl : Fin N_t × Fin K × Fin K)
    (x : Fin N_t ⊕ Fin K → ℝ) :
    mrcDesiredMonomial G Q g f j mkl x =
      (G j mkl.1 * Q j * ‖g j mkl.2.1‖ ^ 2 * ‖f mkl.2.1‖ ^ 2 *
          ‖g j mkl.2.2‖ ^ 2 * ‖f mkl.2.2‖ ^ 2) *
        (txPowerOf x mkl.1 * sensorAmpOf x mkl.2.1 * sensorAmpOf x mkl.2.2) := rfl

/-- The sum of `mrcDesiredMonomial G Q g f j mkl x` over all $(m, k, l)$ equals
`mrcDesiredPower`. -/
theorem sum_mrcDesiredMonomial_eq_mrcDesiredPower (j : Fin N) (x : Fin N_t ⊕ Fin K → ℝ) :
    (∑ mkl : Fin N_t × Fin K × Fin K, mrcDesiredMonomial G Q g f j mkl x) =
      mrcDesiredPower (linearIncidentPower G (txPowerOf x) j) (Q j) (sensorAmpOf x) (g j) f := by
  rw [mrcDesiredPower_def, linearIncidentPower_apply, sq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, mrcDesiredMonomial_def]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end DesiredMonomial

/-- When $G_{j, m}, Q_j > 0$ and $g_{j k}, g_{j l}, \mathbf{f}_k, \mathbf{f}_l \neq 0$,
`mrcDesiredMonomial G Q g f j (m, k, l)` is a generalized monomial. -/
theorem isMonomialFun_mrcDesiredMonomial {K R N N_t : ℕ}
    {G : Fin N → Fin N_t → ℝ} {Q : Fin N → ℝ} {g : Fin N → Fin K → ℂ}
    {f : Fin K → EuclideanSpace ℂ (Fin R)} {j : Fin N} {mkl : Fin N_t × Fin K × Fin K}
    (hG : 0 < G j mkl.1) (hQ : 0 < Q j) (hgk : g j mkl.2.1 ≠ 0) (hfk : f mkl.2.1 ≠ 0)
    (hgl : g j mkl.2.2 ≠ 0) (hfl : f mkl.2.2 ≠ 0) :
    Optimization.IsMonomialFun (mrcDesiredMonomial G Q g f j mkl) := by
  have hcoeff : 0 < G j mkl.1 * Q j * ‖g j mkl.2.1‖ ^ 2 * ‖f mkl.2.1‖ ^ 2 *
      ‖g j mkl.2.2‖ ^ 2 * ‖f mkl.2.2‖ ^ 2 := by
    have := norm_pos_iff.mpr hgk; have := norm_pos_iff.mpr hfk
    have := norm_pos_iff.mpr hgl; have := norm_pos_iff.mpr hfl; positivity
  exact (((isMonomialFun_txPowerOf mkl.1).mul (isMonomialFun_sensorAmpOf mkl.2.1)).mul
    (isMonomialFun_sensorAmpOf mkl.2.2)).smul_pos hcoeff

section CondensedAbstract

variable {κ : Type*} [Fintype κ] {N_t K : ℕ}

/-- Monomial condensation approximation
$\tilde{\Sigma}_{j_D}(c_j, x) = \prod_k (\hat{\mu}_{j k}(x) / c_{j k})^{c_{j k}}$
(Eq. (35), `\eqref{def2}`). -/
noncomputable def mrcCondensedSigmaD (c_j : κ → ℝ) (μ_j : κ → (Fin N_t ⊕ Fin K → ℝ) → ℝ)
    (x : Fin N_t ⊕ Fin K → ℝ) : ℝ :=
  Optimization.condensedSum c_j (fun k ↦ μ_j k x)

/-- Definitional expansion of `mrcCondensedSigmaD`. -/
theorem mrcCondensedSigmaD_def (c_j : κ → ℝ) (μ_j : κ → (Fin N_t ⊕ Fin K → ℝ) → ℝ)
    (x : Fin N_t ⊕ Fin K → ℝ) :
    mrcCondensedSigmaD c_j μ_j x = Optimization.condensedSum c_j (fun k ↦ μ_j k x) := rfl

/-- Optimal anchor condensation weights
$c_{j k}^\star(x_0) = \hat{\mu}_{j k}(x_0) / \sum_l \hat{\mu}_{j l}(x_0)$
(Eq. (36), `\eqref{cjk}`). -/
noncomputable def mrcCondensationWeight (μ_j : κ → (Fin N_t ⊕ Fin K → ℝ) → ℝ)
    (x₀ : Fin N_t ⊕ Fin K → ℝ) (k : κ) : ℝ :=
  Optimization.condensationWeight (fun l ↦ μ_j l x₀) k

/-- Definitional expansion of `mrcCondensationWeight`. -/
theorem mrcCondensationWeight_def (μ_j : κ → (Fin N_t ⊕ Fin K → ℝ) → ℝ)
    (x₀ : Fin N_t ⊕ Fin K → ℝ) :
    mrcCondensationWeight μ_j x₀ = Optimization.condensationWeight (fun l ↦ μ_j l x₀) := rfl

/-- Evaluating `mrcCondensedSigmaD` at `mrcCondensationWeight μ_j x₀` yields
`Optimization.condensedApprox μ_j x₀ x` (Eqs. (35)–(36)). -/
@[simp, grind =]
theorem mrcCondensedSigmaD_mrcCondensationWeight (μ_j : κ → (Fin N_t ⊕ Fin K → ℝ) → ℝ)
    (x₀ x : Fin N_t ⊕ Fin K → ℝ) :
    mrcCondensedSigmaD (mrcCondensationWeight μ_j x₀) μ_j x =
      Optimization.condensedApprox μ_j x₀ x := rfl

end CondensedAbstract

/-- Anchor weight equals $\hat{\mu}_{j k}(x_0) / \Sigma_{j_D}(x_0)$ (Eq. (36), `\eqref{cjk}`). -/
theorem mrcCondensationWeight_eq_div_mrcSigmaD {κ : Type*} [Fintype κ] {K R N_t N_c : ℕ}
    (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N_t)
    (μ_j : κ → (Fin N_t ⊕ Fin K → ℝ) → ℝ) (x₀ : Fin N_t ⊕ Fin K → ℝ)
    (hsum : ∑ l : κ, μ_j l x₀ = mrcSigmaD G Q ψ g f j x₀) (k : κ) :
    mrcCondensationWeight μ_j x₀ k = μ_j k x₀ / mrcSigmaD G Q ψ g f j x₀ := by
  rw [mrcCondensationWeight_def, Optimization.condensationWeight_apply, hsum]

/-- **Monomial Condensation Lower Bound for $\Sigma_{j_D}$** (Eq. (35), `\eqref{def2}`):
$\tilde{\Sigma}_{j_D}(c_j^\star(x_0), x) \le \Sigma_{j_D}(x)$. -/
theorem mrcCondensedSigmaD_le_mrcSigmaD {κ : Type*} [Nonempty κ] [Fintype κ] {K R N_t N_c : ℕ}
    (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N_t)
    {μ_j : κ → (Fin N_t ⊕ Fin K → ℝ) → ℝ} (hμ : ∀ k, Optimization.IsMonomialFun (μ_j k))
    (hSigmaD : ∀ x, Optimization.IsPositiveVec x → mrcSigmaD G Q ψ g f j x = ∑ k, μ_j k x)
    {x₀ x : Fin N_t ⊕ Fin K → ℝ}
    (hx₀ : Optimization.IsPositiveVec x₀) (hx : Optimization.IsPositiveVec x) :
    Optimization.condensedApprox μ_j x₀ x ≤ mrcSigmaD G Q ψ g f j x := by
  rw [hSigmaD x hx]; exact Optimization.condensedApprox_le_sum hμ hx₀ hx

/-- **Anchor Tightness of Monomial Condensation for $\Sigma_{j_D}$** (Eqs. (35)–(36)):
$\tilde{\Sigma}_{j_D}(c_j^\star(x_0), x_0) = \Sigma_{j_D}(x_0)$. -/
theorem mrcCondensedSigmaD_self {κ : Type*} [Nonempty κ] [Fintype κ] {K R N_t N_c : ℕ}
    (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N_t)
    {μ_j : κ → (Fin N_t ⊕ Fin K → ℝ) → ℝ} (hμ : ∀ k, Optimization.IsMonomialFun (μ_j k))
    (hSigmaD : ∀ x, Optimization.IsPositiveVec x → mrcSigmaD G Q ψ g f j x = ∑ k, μ_j k x)
    {x₀ : Fin N_t ⊕ Fin K → ℝ} (hx₀ : Optimization.IsPositiveVec x₀) :
    Optimization.condensedApprox μ_j x₀ x₀ = mrcSigmaD G Q ψ g f j x₀ := by
  rw [hSigmaD x₀ hx₀]; exact Optimization.condensedApprox_self hμ hx₀

/-- Resource box-and-budget constraint set in the strictly positive orthant for Problems (24) and
(35) (`\eqref{A12}`–`\eqref{A13}` and `\eqref{A22}`–`\eqref{A23}`). -/
def mrcResourceSet {N_t K : ℕ} (P_max α_max : ℝ) : Set (Fin N_t ⊕ Fin K → ℝ) :=
  {x | Optimization.IsPositiveVec x ∧
    (∑ m : Fin N_t, txPowerOf x m ≤ P_max) ∧ (∀ k : Fin K, sensorAmpOf x k ≤ α_max)}

/-- Definitional expansion of `mrcResourceSet`. -/
theorem mrcResourceSet_def {N_t K : ℕ} (P_max α_max : ℝ) :
    mrcResourceSet (N_t := N_t) (K := K) P_max α_max =
      {x | Optimization.IsPositiveVec x ∧
        (∑ m : Fin N_t, txPowerOf x m ≤ P_max) ∧ (∀ k : Fin K, sensorAmpOf x k ≤ α_max)} := rfl

/-- Membership characterization for `mrcResourceSet`. -/
@[simp, grind =]
theorem mem_mrcResourceSet_iff {N_t K : ℕ} {P_max α_max : ℝ} {x : Fin N_t ⊕ Fin K → ℝ} :
    x ∈ mrcResourceSet P_max α_max ↔
      Optimization.IsPositiveVec x ∧
        (∑ m : Fin N_t, txPowerOf x m ≤ P_max) ∧ (∀ k : Fin K, sensorAmpOf x k ≤ α_max) := Iff.rfl

/-- `mrcResourceSet P_max α_max` is a subset of `Optimization.StrictPosOrthant`. -/
theorem mrcResourceSet_subset_posOrthant {N_t K : ℕ} (P_max α_max : ℝ) :
    mrcResourceSet P_max α_max ⊆ Optimization.StrictPosOrthant (Fin N_t ⊕ Fin K) :=
  fun _ hx ↦ hx.1

section CondensedFeasDef

variable {K R N_t N_c : ℕ} {κ : Fin N_t → Type*} [∀ j, Fintype (κ j)]
  (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)
  (σ_sq_s : Fin K → ℝ) (g : Fin (N_t + N_c) → Fin K → ℂ)
  (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq P_max α_max : ℝ)

/-- Feasibility predicate for the condensed GP subproblem Problem (35) (`\eqref{A2}`) at iteration
$q$ of Algorithm 1, with constraints enforced over targets
$j \in \mathcal{N}^t$. -/
def IsMrcCondensedGPFeasible (μ : (j : Fin N_t) → κ j → (Fin N_t ⊕ Fin K → ℝ) → ℝ)
    (x₀ x : Fin N_t ⊕ Fin K → ℝ) : Prop :=
  Optimization.IsCondensedSubproblemFeasible (mrcResourceSet P_max α_max)
    (mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq) μ x₀ x

/-- Definitional expansion of `IsMrcCondensedGPFeasible`. -/
theorem isMrcCondensedGPFeasible_def (μ : (j : Fin N_t) → κ j → (Fin N_t ⊕ Fin K → ℝ) → ℝ)
    (x₀ x : Fin N_t ⊕ Fin K → ℝ) :
    IsMrcCondensedGPFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max μ x₀ x =
      Optimization.IsCondensedSubproblemFeasible (mrcResourceSet P_max α_max)
        (mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq) μ x₀ x := rfl

end CondensedFeasDef

/-- Positivity of $\Sigma_{j_{\mathrm{des}}}$ and the MRC SINR denominator on
`StrictPosOrthant (Fin N_t ⊕ Fin K)`. -/
theorem mrcDesiredPower_and_denom_pos_of_isPositiveVec {K R N N_t : ℕ}
    {G : Fin N → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m) {Q : Fin N → ℝ} (hQ : ∀ i, 0 ≤ Q i)
    {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k) {g : Fin N → Fin K → ℂ}
    {f : Fin K → EuclideanSpace ℂ (Fin R)} {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) {j : Fin N}
    (hQj : 0 < Q j) {m₀ : Fin N_t} (hGm₀ : 0 < G j m₀) {k₀ : Fin K}
    (hgk₀ : g j k₀ ≠ 0) (hfk₀ : f k₀ ≠ 0) {x : Fin N_t ⊕ Fin K → ℝ}
    (hx : Optimization.IsPositiveVec x) :
    0 < mrcDesiredPower (linearIncidentPower G (txPowerOf x) j) (Q j) (sensorAmpOf x) (g j) f ∧
      0 < mrcInterferencePower (linearIncidentPower G (txPowerOf x)) Q (sensorAmpOf x) g f j +
        mrcSensorNoisePower (sensorAmpOf x) σ_sq_s (g j) f +
        mrcFcNoisePower σ_fc_sq (sensorAmpOf x) (g j) f := by
  obtain ⟨hp, hα⟩ := isPositiveVec_sum_iff.mp hx
  have hδ (i) : 0 ≤ linearIncidentPower G (txPowerOf x) i :=
    linearIncidentPower_nonneg (hG i) fun m ↦ (hp m).le
  have hδj : 0 < linearIncidentPower G (txPowerOf x) j := linearIncidentPower_pos (hG j) hGm₀ hp
  have hchan_pos : 0 < ∑ k : Fin K, sensorAmpOf x k * ‖g j k‖ ^ 2 * ‖f k‖ ^ 2 :=
    lt_of_lt_of_le
      (by
        have := hα k₀; have := norm_pos_iff.mpr hgk₀; have := norm_pos_iff.mpr hfk₀
        positivity)
      (Finset.single_le_sum (f := fun k ↦ sensorAmpOf x k * ‖g j k‖ ^ 2 * ‖f k‖ ^ 2)
        (fun k _ ↦ by have := (hα k).le; positivity) (Finset.mem_univ k₀))
  have hint : 0 ≤ mrcInterferencePower (linearIncidentPower G (txPowerOf x)) Q
      (sensorAmpOf x) g f j := Finset.sum_nonneg fun i _ ↦ by have := hδ i; have := hQ i; positivity
  have hns : 0 ≤ mrcSensorNoisePower (sensorAmpOf x) σ_sq_s (g j) f :=
    Finset.sum_nonneg fun k _ ↦ by have := hσ k; positivity
  have hnfc : 0 < mrcFcNoisePower σ_fc_sq (sensorAmpOf x) (g j) f := mul_pos hfc hchan_pos
  exact ⟨by rw [mrcDesiredPower_def]; positivity, by linarith⟩

/-- Equivalence between `Optimization.IsComplementaryGPFeasible` (Eq. (32), `\eqref{INSR1}`) and
`IsMrcJointFeasible` (Problem (24), `\eqref{A1}`), with $N_t$ targets and $N_c$ clutters. -/
theorem isComplementaryGPFeasible_iff_isMrcJointFeasible
    {K R N_t N_c : ℕ} {κ : Fin N_t → Type*} [∀ j, Fintype (κ j)]
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) {ψ : Fin N_t → ℝ} (hψ : ∀ j, 0 ≤ ψ j)
    {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k) {g : Fin (N_t + N_c) → Fin K → ℂ}
    {f : Fin K → EuclideanSpace ℂ (Fin R)} {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (P_max α_max : ℝ)
    (hQj : ∀ j : Fin N_t, 0 < Q (Fin.castAdd N_c j))
    (hGm : ∀ j : Fin N_t, ∃ m₀, 0 < G (Fin.castAdd N_c j) m₀)
    (hchan : ∀ j : Fin N_t, ∃ k₀, g (Fin.castAdd N_c j) k₀ ≠ 0 ∧ f k₀ ≠ 0)
    {μ : (j : Fin N_t) → κ j → (Fin N_t ⊕ Fin K → ℝ) → ℝ}
    (hSigmaD : ∀ j x, Optimization.IsPositiveVec x → mrcSigmaD G Q ψ g f j x = ∑ k, μ j k x)
    (x : Fin N_t ⊕ Fin K → ℝ) :
    Optimization.IsComplementaryGPFeasible (mrcResourceSet P_max α_max)
        (mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq) μ x ↔
      IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (txPowerOf x) (sensorAmpOf x) := by
  rw [Optimization.isComplementaryGPFeasible_iff, mem_mrcResourceSet_iff, isMrcJointFeasible_def,
    isPositiveVec_sum_iff]
  have hiff (hp : ∀ m, 0 < txPowerOf x m) (hα : ∀ k, 0 < sensorAmpOf x k) (j : Fin N_t) :
      mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq j x / (∑ k, μ j k x) ≤ 1 ↔
        ψ j ≤ mrcSinr (linearIncidentPower G (txPowerOf x)) Q (sensorAmpOf x) σ_sq_s g f σ_fc_sq
          (Fin.castAdd N_c j) := by
    have hx : Optimization.IsPositiveVec x := isPositiveVec_sum_iff.mpr ⟨hp, hα⟩
    obtain ⟨m₀, hGm₀⟩ := hGm j; obtain ⟨k₀, hgk₀, hfk₀⟩ := hchan j
    obtain ⟨hdes, hden⟩ :=
      mrcDesiredPower_and_denom_pos_of_isPositiveVec hG hQ hσ hfc (hQj j) hGm₀ hgk₀ hfk₀ hx
    have hδ (i) : 0 ≤ linearIncidentPower G (txPowerOf x) i :=
      linearIncidentPower_nonneg (hG i) fun m ↦ (hp m).le
    rw [← hSigmaD j x hx, mrcComplementaryNum_def, mrcSigmaD_def]
    exact (mrcSinr_ge_iff_complementaryRatio_le_one hδ hQ (fun k ↦ (hα k).le)
      σ_sq_s g f σ_fc_sq (hψ j) (Fin.castAdd N_c j) hdes hden).symm
  exact ⟨fun ⟨⟨⟨hp, hα⟩, hP, hA⟩, hcomp⟩ ↦ ⟨hp, hα, fun j ↦ (hiff hp hα j).mp (hcomp j), hP, hA⟩,
    fun ⟨hp, hα, hsinr, hP, hA⟩ ↦ ⟨⟨⟨hp, hα⟩, hP, hA⟩, fun j ↦ (hiff hp hα j).mpr (hsinr j)⟩⟩

section AbstractAlg1

variable {K R N_t N_c : ℕ} {κ : Fin N_t → Type*} [∀ j, Nonempty (κ j)] [∀ j, Fintype (κ j)]
  {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
  {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i)
  {ψ : Fin N_t → ℝ} (hψ : ∀ j, 0 ≤ ψ j)
  {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k)
  {g : Fin (N_t + N_c) → Fin K → ℂ} {f : Fin K → EuclideanSpace ℂ (Fin R)}
  {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) {P_max α_max : ℝ}
  (hQj : ∀ j : Fin N_t, 0 < Q (Fin.castAdd N_c j))
  (hGm : ∀ j : Fin N_t, ∃ m₀, 0 < G (Fin.castAdd N_c j) m₀)
  (hchan : ∀ j : Fin N_t, ∃ k₀, g (Fin.castAdd N_c j) k₀ ≠ 0 ∧ f k₀ ≠ 0)
  {μ : (j : Fin N_t) → κ j → (Fin N_t ⊕ Fin K → ℝ) → ℝ}
  (hμ : ∀ j k, Optimization.IsMonomialFun (μ j k))
  (hSigmaD : ∀ j x, Optimization.IsPositiveVec x → mrcSigmaD G Q ψ g f j x = ∑ k, μ j k x)

include hG hQ hψ hσ hfc hQj hGm hchan hμ hSigmaD

/-- **Conservative Inner Approximation of Problem (35) (`\eqref{A2}`) for Problem (24)
(`\eqref{A1}`)**: every feasible point of `IsMrcCondensedGPFeasible` anchored at
$x_0 \in \mathrm{mrcResourceSet}$ is feasible for `IsMrcJointFeasible`. -/
theorem IsMrcCondensedGPFeasible.isMrcJointFeasible
    {x₀ x : Fin N_t ⊕ Fin K → ℝ} (hx₀ : x₀ ∈ mrcResourceSet P_max α_max)
    (hfeas : IsMrcCondensedGPFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max μ x₀ x) :
    IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (txPowerOf x) (sensorAmpOf x) := by
  have hcomp := hfeas.isComplementaryGPFeasible (mrcResourceSet_subset_posOrthant P_max α_max)
    (fun j z hz ↦ mrcComplementaryNum_nonneg hG hQ (hψ j) hσ g f hfc.le hz.1) hμ hx₀
  exact (isComplementaryGPFeasible_iff_isMrcJointFeasible
    hG hQ hψ hσ hfc P_max α_max hQj hGm hchan hSigmaD x).mp hcomp

/-- **Anchor Self-Feasibility for Problem (35) (`\eqref{A2}`)**: every feasible point $x_0$ of
Problem (24) (`IsMrcJointFeasible`) is feasible for its own condensed GP subproblem anchored at
$x_0$. -/
theorem IsMrcJointFeasible.isMrcCondensedGPFeasible_self {x₀ : Fin N_t ⊕ Fin K → ℝ}
    (hfeas : IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf x₀) (sensorAmpOf x₀)) :
    IsMrcCondensedGPFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max μ x₀ x₀ := by
  have hcomp := (isComplementaryGPFeasible_iff_isMrcJointFeasible
    hG hQ hψ hσ hfc P_max α_max hQj hGm hchan hSigmaD x₀).mpr hfeas
  exact hcomp.isCondensedSubproblemFeasible_self (mrcResourceSet_subset_posOrthant P_max α_max) hμ

/-- **Algorithm 1 All-Time Feasibility**: if $x^{(0)}$ is feasible for
Problem (24) and each $x^{(q+1)}$ is feasible for Problem (35) anchored at $x^{(q)}$, then every
iterate $x^{(q)}$ is feasible for Problem (24). -/
theorem mrcAlg1_iterates_feasible {x : ℕ → Fin N_t ⊕ Fin K → ℝ}
    (hx₀ : IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf (x 0)) (sensorAmpOf (x 0)))
    (hstep : ∀ q,
      IsMrcCondensedGPFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max μ (x q) (x (q + 1))) :
    ∀ q, IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf (x q)) (sensorAmpOf (x q)) := by
  have hcomp₀ := (isComplementaryGPFeasible_iff_isMrcJointFeasible
    hG hQ hψ hσ hfc P_max α_max hQj hGm hchan hSigmaD (x 0)).mpr hx₀
  have hcomp_all := Optimization.condensation_iterates_feasible
    (mrcResourceSet_subset_posOrthant P_max α_max)
    (fun j z hz ↦ mrcComplementaryNum_nonneg hG hQ (hψ j) hσ g f hfc.le hz.1) hμ hcomp₀ hstep
  exact fun q ↦ (isComplementaryGPFeasible_iff_isMrcJointFeasible
    hG hQ hψ hσ hfc P_max α_max hQj hGm hchan hSigmaD (x q)).mp (hcomp_all q)

/-- **Algorithm 1 Monotonic Total Power Descent**: when each iterate
$x^{(q+1)}$ minimizes `jointTotalPowerCost` over Problem (35) (`\eqref{A2}`) anchored at
$x^{(q)}$, $q \mapsto E^{(q)}$ is `Antitone`. -/
theorem mrcAlg1_totalPowerCost_antitone {x : ℕ → Fin N_t ⊕ Fin K → ℝ}
    (hx₀ : IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf (x 0)) (sensorAmpOf (x 0)))
    (hstep : ∀ q,
      IsMrcCondensedGPFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max μ (x q) (x (q + 1)))
    (hmin : ∀ q, IsMinOn jointTotalPowerCost
      {z | IsMrcCondensedGPFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max μ (x q) z} (x (q + 1))) :
    Antitone (fun q ↦ jointTotalPowerCost (x q)) := by
  have hcomp₀ := (isComplementaryGPFeasible_iff_isMrcJointFeasible
    hG hQ hψ hσ hfc P_max α_max hQj hGm hchan hSigmaD (x 0)).mpr hx₀
  exact Optimization.condensation_iterates_antitone_of_isMinOn
    (mrcResourceSet_subset_posOrthant P_max α_max)
    (fun j z hz ↦ mrcComplementaryNum_nonneg hG hQ (hψ j) hσ g f hfc.le hz.1)
    hμ jointTotalPowerCost hcomp₀ hstep hmin

/-- **Algorithm 1 Total Power Convergence**: under successive condensed GP
minimization of Problem (35) (`\eqref{A2}`), $E^{(q)}$ converges to a finite nonnegative limit
$L \ge 0$ with $L \le E^{(q)}$ for all $q$. -/
theorem mrcAlg1_totalPowerCost_tendsto {x : ℕ → Fin N_t ⊕ Fin K → ℝ}
    (hx₀ : IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf (x 0)) (sensorAmpOf (x 0)))
    (hstep : ∀ q,
      IsMrcCondensedGPFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max μ (x q) (x (q + 1)))
    (hmin : ∀ q, IsMinOn jointTotalPowerCost
      {z | IsMrcCondensedGPFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max μ (x q) z} (x (q + 1))) :
    ∃ L : ℝ,
      Tendsto (fun q ↦ jointTotalPowerCost (x q)) atTop (nhds L) ∧
        0 ≤ L ∧ ∀ q, L ≤ jointTotalPowerCost (x q) := by
  have hcomp₀ := (isComplementaryGPFeasible_iff_isMrcJointFeasible
    hG hQ hψ hσ hfc P_max α_max hQj hGm hchan hSigmaD (x 0)).mpr hx₀
  exact Optimization.condensation_iterates_tendsto_of_isMinOn
    (mrcResourceSet_subset_posOrthant P_max α_max)
    (fun j z hz ↦ mrcComplementaryNum_nonneg hG hQ (hψ j) hσ g f hfc.le hz.1)
    hμ jointTotalPowerCost hcomp₀ hstep hmin (fun z hz ↦ jointTotalPowerCost_nonneg hz.1.1)

end AbstractAlg1

/-! ### 3. Explicit Eq. (34) Monomial Decomposition and Concrete Algorithm 1 -/

section ConcreteDecomp

variable {K R N_t N_c : ℕ}
  (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)
  (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))

/-- Explicit nonnegative coefficient of every candidate monomial term in the Eq. (34)
(`\eqref{SigmaD}`) expansion of $\Sigma_{j_D} = \Sigma_{j_{\mathrm{des}}} +
\psi_j \Sigma_{j, \mathrm{int}}^{(2)}$ for target $j \in \mathcal{N}^t$:
- `Sum.inl (m, k, l)` is the desired-signal monomial $p_m \alpha_k \alpha_l$ in
  $\Sigma_{j_{\mathrm{des}}}$;
- `Sum.inr (i, m, k, l)` is the negative-interference monomial $p_m \alpha_k \alpha_l$ from
  interferer $i \neq \mathrm{castAdd}\,N_c\,j$ in $\psi_j \Sigma_{j, \mathrm{int}}^{(2)}$. -/
noncomputable def mrcSigmaDPosTermCoeff (j : Fin N_t) :
    (Fin N_t × Fin K × Fin K) ⊕ (Fin (N_t + N_c) × Fin N_t × Fin K × Fin K) → ℝ
  | Sum.inl (m, k, l) =>
      G (Fin.castAdd N_c j) m * Q (Fin.castAdd N_c j) *
        ‖g (Fin.castAdd N_c j) k‖ ^ 2 * ‖f k‖ ^ 2 *
        ‖g (Fin.castAdd N_c j) l‖ ^ 2 * ‖f l‖ ^ 2
  | Sum.inr (i, m, k, l) =>
      if i = Fin.castAdd N_c j then 0
      else ψ j * G i m * Q i * max (-mrcCrossCoeff g f (Fin.castAdd N_c j) i k l) 0

/-- Evaluation of `mrcSigmaDPosTermCoeff` on a desired-signal index `Sum.inl (m, k, l)`. -/
@[simp, grind =]
theorem mrcSigmaDPosTermCoeff_inl (j : Fin N_t) (m : Fin N_t) (k l : Fin K) :
    mrcSigmaDPosTermCoeff G Q ψ g f j (Sum.inl (m, k, l)) =
      G (Fin.castAdd N_c j) m * Q (Fin.castAdd N_c j) *
        ‖g (Fin.castAdd N_c j) k‖ ^ 2 * ‖f k‖ ^ 2 *
        ‖g (Fin.castAdd N_c j) l‖ ^ 2 * ‖f l‖ ^ 2 := rfl

/-- Evaluation of `mrcSigmaDPosTermCoeff` on an interference index `Sum.inr (i, m, k, l)`. -/
@[simp, grind =]
theorem mrcSigmaDPosTermCoeff_inr (j : Fin N_t) (i : Fin (N_t + N_c)) (m : Fin N_t) (k l : Fin K) :
    mrcSigmaDPosTermCoeff G Q ψ g f j (Sum.inr (i, m, k, l)) =
      if i = Fin.castAdd N_c j then 0
      else ψ j * G i m * Q i * max (-mrcCrossCoeff g f (Fin.castAdd N_c j) i k l) 0 := rfl

/-- Finite index subtype of strictly positive monomial terms in the explicit Eq. (34)
(`\eqref{SigmaD}`) decomposition of `mrcSigmaD G Q ψ g f j`. -/
noncomputable abbrev mrcSigmaDMonomialIdx (j : Fin N_t) : Type :=
  ↥(@Finset.filter _ (fun t ↦ 0 < mrcSigmaDPosTermCoeff G Q ψ g f j t) (Classical.decPred _)
    Finset.univ)

/-- Concrete generalized monomial term $\hat{\mu}_{j, t}(p, \alpha)$ in the explicit Eq. (34)
(`\eqref{SigmaD}`) posynomial expansion of `mrcSigmaD G Q ψ g f j`. -/
noncomputable def mrcSigmaDMonomial (j : Fin N_t) (t : mrcSigmaDMonomialIdx G Q ψ g f j)
    (x : Fin N_t ⊕ Fin K → ℝ) : ℝ :=
  mrcSigmaDPosTermCoeff G Q ψ g f j t.1 *
    (match t.1 with
      | Sum.inl (m, k, l) => txPowerOf x m * sensorAmpOf x k * sensorAmpOf x l
      | Sum.inr (_, m, k, l) => txPowerOf x m * sensorAmpOf x k * sensorAmpOf x l)

/-- Definitional expansion of `mrcSigmaDMonomial`. -/
theorem mrcSigmaDMonomial_def (j : Fin N_t) (t : mrcSigmaDMonomialIdx G Q ψ g f j)
    (x : Fin N_t ⊕ Fin K → ℝ) :
    mrcSigmaDMonomial G Q ψ g f j t x =
      mrcSigmaDPosTermCoeff G Q ψ g f j t.1 *
        (match t.1 with
          | Sum.inl (m, k, l) => txPowerOf x m * sensorAmpOf x k * sensorAmpOf x l
          | Sum.inr (_, m, k, l) => txPowerOf x m * sensorAmpOf x k * sensorAmpOf x l) := rfl

/-- Every term `mrcSigmaDMonomial G Q ψ g f j t` is a generalized monomial. -/
theorem isMonomialFun_mrcSigmaDMonomial (j : Fin N_t) (t : mrcSigmaDMonomialIdx G Q ψ g f j) :
    Optimization.IsMonomialFun (mrcSigmaDMonomial G Q ψ g f j t) := by
  rcases t with ⟨⟨m, k, l⟩ | ⟨i, m, k, l⟩, ht⟩ <;>
    exact (((isMonomialFun_txPowerOf m).mul (isMonomialFun_sensorAmpOf k)).mul
      (isMonomialFun_sensorAmpOf l)).smul_pos (Finset.mem_filter.mp ht).2

/-- Concrete monomial condensation approximation $\tilde{\Sigma}_{j_D}(c_j^\star(x_0), x)$ of
$\Sigma_{j_D}$ built directly from `mrcSigmaDMonomial` (Eqs. (34)–(36)). -/
noncomputable def mrcCondensedSigmaDConcrete (j : Fin N_t) (x₀ x : Fin N_t ⊕ Fin K → ℝ) : ℝ :=
  Optimization.condensedApprox (mrcSigmaDMonomial G Q ψ g f j) x₀ x

/-- Definitional expansion of `mrcCondensedSigmaDConcrete`. -/
theorem mrcCondensedSigmaDConcrete_def (j : Fin N_t) (x₀ x : Fin N_t ⊕ Fin K → ℝ) :
    mrcCondensedSigmaDConcrete G Q ψ g f j x₀ x =
      Optimization.condensedApprox (mrcSigmaDMonomial G Q ψ g f j) x₀ x := rfl

/-- Concrete optimal anchor condensation weight
$c_{j, t}^\star(x_0) = \hat{\mu}_{j, t}(x_0) / \Sigma_{j_D}(x_0)$ (Eq. (36), `\eqref{cjk}`). -/
noncomputable def mrcCondensationWeightConcrete (j : Fin N_t) (x₀ : Fin N_t ⊕ Fin K → ℝ)
    (t : mrcSigmaDMonomialIdx G Q ψ g f j) : ℝ :=
  Optimization.condensationWeight (fun l ↦ mrcSigmaDMonomial G Q ψ g f j l x₀) t

/-- Definitional expansion of `mrcCondensationWeightConcrete`. -/
theorem mrcCondensationWeightConcrete_def (j : Fin N_t) (x₀ : Fin N_t ⊕ Fin K → ℝ) :
    mrcCondensationWeightConcrete G Q ψ g f j x₀ =
      Optimization.condensationWeight (fun l ↦ mrcSigmaDMonomial G Q ψ g f j l x₀) := rfl

end ConcreteDecomp

private theorem mrcSigmaDPosTermCoeff_nonneg {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) {ψ : Fin N_t → ℝ} {j : Fin N_t} (hψ : 0 ≤ ψ j)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (t : (Fin N_t × Fin K × Fin K) ⊕ (Fin (N_t + N_c) × Fin N_t × Fin K × Fin K)) :
    0 ≤ mrcSigmaDPosTermCoeff G Q ψ g f j t := by
  rcases t with ⟨m, k, l⟩ | ⟨i, m, k, l⟩
  · have := hG (Fin.castAdd N_c j) m; have := hQ (Fin.castAdd N_c j)
    rw [mrcSigmaDPosTermCoeff_inl]; positivity
  · rw [mrcSigmaDPosTermCoeff_inr]; split_ifs
    · exact le_rfl
    · have := hG i m; have := hQ i
      have : 0 ≤ max (-mrcCrossCoeff g f (Fin.castAdd N_c j) i k l) 0 := le_max_right _ _
      positivity

/-- **Explicit Eq. (34) (`\eqref{SigmaD}`) Monomial Decomposition**: when $G_{i, m}, Q_i, \psi_j
\ge 0$, the sum of `mrcSigmaDMonomial G Q ψ g f j t` over `mrcSigmaDMonomialIdx G Q ψ g f j`
equals `mrcSigmaD G Q ψ g f j x` identically. -/
theorem sum_mrcSigmaDMonomial_eq_mrcSigmaD {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) {ψ : Fin N_t → ℝ} {j : Fin N_t} (hψ : 0 ≤ ψ j)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (x : Fin N_t ⊕ Fin K → ℝ) :
    (∑ t : mrcSigmaDMonomialIdx G Q ψ g f j, mrcSigmaDMonomial G Q ψ g f j t x) =
      mrcSigmaD G Q ψ g f j x := by
  let F : (Fin N_t × Fin K × Fin K) ⊕ (Fin (N_t + N_c) × Fin N_t × Fin K × Fin K) → ℝ :=
    fun t ↦ mrcSigmaDPosTermCoeff G Q ψ g f j t *
      (match t with
        | Sum.inl (m, k, l) => txPowerOf x m * sensorAmpOf x k * sensorAmpOf x l
        | Sum.inr (_, m, k, l) => txPowerOf x m * sensorAmpOf x k * sensorAmpOf x l)
  let s := @Finset.filter _ (fun t ↦ 0 < mrcSigmaDPosTermCoeff G Q ψ g f j t) (Classical.decPred _)
    Finset.univ
  have hfilt : (∑ t ∈ s, F t) = ∑ t, F t :=
    Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ by
      have hzero : mrcSigmaDPosTermCoeff G Q ψ g f j t = 0 := le_antisymm
        (not_lt.mp fun hpos ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpos⟩))
        (mrcSigmaDPosTermCoeff_nonneg hG hQ hψ g f t)
      simp only [F, hzero, zero_mul]
  have hsum : (∑ t : mrcSigmaDMonomialIdx G Q ψ g f j, mrcSigmaDMonomial G Q ψ g f j t x) =
      ∑ t : mrcSigmaDMonomialIdx G Q ψ g f j, F t.1 :=
    Finset.sum_congr rfl fun t _ ↦ mrcSigmaDMonomial_def G Q ψ g f j t x
  rw [hsum, Finset.sum_coe_sort s F, hfilt, Fintype.sum_sum_type, mrcSigmaD_def]
  congr 1
  · exact (Finset.sum_congr rfl fun ⟨_, _, _⟩ _ ↦ rfl).trans
      (sum_mrcDesiredMonomial_eq_mrcDesiredPower G Q g f (Fin.castAdd N_c j) x)
  · rw [mrcInterferenceNegPart_def, Finset.mul_sum]
    simp only [F, Fintype.sum_prod_type, mrcSigmaDPosTermCoeff_inr]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.castAdd N_c j))]
    simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ Fin.castAdd N_c j := Finset.ne_of_mem_erase hi
    rw [linearIncidentPower_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]; ring

/-- When $Q_j > 0$, some $G_{j, m_0} > 0$, and some $k_0$ has $g_{j k_0}, \mathbf{f}_{k_0} \neq 0$,
`mrcSigmaDMonomialIdx G Q ψ g f j` is nonempty. -/
theorem nonempty_mrcSigmaDMonomialIdx {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} {Q : Fin (N_t + N_c) → ℝ} (ψ : Fin N_t → ℝ)
    {g : Fin (N_t + N_c) → Fin K → ℂ} {f : Fin K → EuclideanSpace ℂ (Fin R)}
    {j : Fin N_t} (hQj : 0 < Q (Fin.castAdd N_c j))
    (hGm : ∃ m₀, 0 < G (Fin.castAdd N_c j) m₀)
    (hchan : ∃ k₀, g (Fin.castAdd N_c j) k₀ ≠ 0 ∧ f k₀ ≠ 0) :
    Nonempty (mrcSigmaDMonomialIdx G Q ψ g f j) := by
  obtain ⟨m₀, hGm₀⟩ := hGm; obtain ⟨k₀, hgk₀, hfk₀⟩ := hchan
  have hpos : 0 < mrcSigmaDPosTermCoeff G Q ψ g f j (Sum.inl (m₀, k₀, k₀)) := by
    rw [mrcSigmaDPosTermCoeff_inl]
    have := norm_pos_iff.mpr hgk₀; have := norm_pos_iff.mpr hfk₀; positivity
  exact ⟨⟨Sum.inl (m₀, k₀, k₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩⟩

/-- Concrete evaluation of `mrcCondensationWeightConcrete` as
$\hat{\mu}_{j, t}(x_0) / \Sigma_{j_D}(x_0)$ (Eq. (36), `\eqref{cjk}`). -/
theorem mrcCondensationWeightConcrete_eq_div_mrcSigmaD {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) {ψ : Fin N_t → ℝ} {j : Fin N_t} (hψ : 0 ≤ ψ j)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (x₀ : Fin N_t ⊕ Fin K → ℝ) (t : mrcSigmaDMonomialIdx G Q ψ g f j) :
    mrcCondensationWeightConcrete G Q ψ g f j x₀ t =
      mrcSigmaDMonomial G Q ψ g f j t x₀ / mrcSigmaD G Q ψ g f j x₀ := by
  rw [mrcCondensationWeightConcrete_def, Optimization.condensationWeight_apply,
    sum_mrcSigmaDMonomial_eq_mrcSigmaD hG hQ hψ g f x₀]

section ConcreteFeasDef

variable {K R N_t N_c : ℕ}
  (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)
  (σ_sq_s : Fin K → ℝ) (g : Fin (N_t + N_c) → Fin K → ℂ)
  (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq P_max α_max : ℝ)

/-- Concrete feasibility predicate for the Algorithm 1 condensed GP subproblem
Problem (35) (`\eqref{A2}`) anchored at $x_0$, using `mrcSigmaDMonomial` directly with zero
abstract decomposition parameters. -/
def IsMrcAlg1SubproblemFeasible (x₀ x : Fin N_t ⊕ Fin K → ℝ) : Prop :=
  Optimization.IsCondensedSubproblemFeasible (mrcResourceSet P_max α_max)
    (mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq) (mrcSigmaDMonomial G Q ψ g f) x₀ x

/-- Definitional expansion of `IsMrcAlg1SubproblemFeasible`. -/
theorem isMrcAlg1SubproblemFeasible_def (x₀ x : Fin N_t ⊕ Fin K → ℝ) :
    IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max x₀ x =
      Optimization.IsCondensedSubproblemFeasible (mrcResourceSet P_max α_max)
        (mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq) (mrcSigmaDMonomial G Q ψ g f) x₀ x := rfl

end ConcreteFeasDef

section ConcreteAlg1Local

variable {K R N_t N_c : ℕ}
  {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
  {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i)
  {ψ : Fin N_t → ℝ} {j : Fin N_t} (hψ : 0 ≤ ψ j)
  {σ_sq_s : Fin K → ℝ} {g : Fin (N_t + N_c) → Fin K → ℂ}
  {f : Fin K → EuclideanSpace ℂ (Fin R)} {σ_fc_sq : ℝ}

include hG hQ hψ

/-- **Posynomiality of the Concrete Algorithm 1 Condensed SINR Constraint** (Problem (35),
`\eqref{A21}`). -/
theorem isPosynomialFun_mrcAlg1Constraint (hσ : ∀ k, 0 ≤ σ_sq_s k) (hfc : 0 ≤ σ_fc_sq)
    {x₀ : Fin N_t ⊕ Fin K → ℝ} (hx₀ : Optimization.IsPositiveVec x₀) :
    Optimization.IsPosynomialFun
      (fun x ↦ mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq j x /
        mrcCondensedSigmaDConcrete G Q ψ g f j x₀ x) :=
  Optimization.isPosynomialFun_div_condensedApprox (isMonomialFun_mrcSigmaDMonomial G Q ψ g f j)
    (isPosynomialFun_mrcComplementaryNum hG hQ hψ hσ g f hfc) hx₀

/-- **Log-Domain Convexity of the Concrete Algorithm 1 Condensed SINR Constraint** (Problem (35),
`\eqref{A21}`): under $y \mapsto \exp(y)$, the condensed constraint function is convex. -/
theorem convexOn_expVec_mrcAlg1Constraint (hσ : ∀ k, 0 ≤ σ_sq_s k) (hfc : 0 ≤ σ_fc_sq)
    {x₀ : Fin N_t ⊕ Fin K → ℝ} (hx₀ : Optimization.IsPositiveVec x₀) :
    ConvexOn ℝ Set.univ
      (fun y : Fin N_t ⊕ Fin K → ℝ ↦
        mrcComplementaryNum G Q ψ σ_sq_s g f σ_fc_sq j (Optimization.expVec y) /
          mrcCondensedSigmaDConcrete G Q ψ g f j x₀ (Optimization.expVec y)) :=
  Optimization.convexOn_expVec_div_condensedApprox (isMonomialFun_mrcSigmaDMonomial G Q ψ g f j)
    (isPosynomialFun_mrcComplementaryNum hG hQ hψ hσ g f hfc) hx₀

/-- **Concrete Monomial Condensation Lower Bound for $\Sigma_{j_D}$** (Eq. (35), `\eqref{def2}`). -/
theorem mrcCondensedSigmaDConcrete_le_mrcSigmaD
    (hQj : 0 < Q (Fin.castAdd N_c j)) (hGm : ∃ m₀, 0 < G (Fin.castAdd N_c j) m₀)
    (hchan : ∃ k₀, g (Fin.castAdd N_c j) k₀ ≠ 0 ∧ f k₀ ≠ 0) {x₀ x : Fin N_t ⊕ Fin K → ℝ}
    (hx₀ : Optimization.IsPositiveVec x₀) (hx : Optimization.IsPositiveVec x) :
    mrcCondensedSigmaDConcrete G Q ψ g f j x₀ x ≤ mrcSigmaD G Q ψ g f j x := by
  have := nonempty_mrcSigmaDMonomialIdx ψ hQj hGm hchan
  exact mrcCondensedSigmaD_le_mrcSigmaD G Q ψ g f j (isMonomialFun_mrcSigmaDMonomial G Q ψ g f j)
    (fun z _ ↦ (sum_mrcSigmaDMonomial_eq_mrcSigmaD hG hQ hψ g f z).symm) hx₀ hx

/-- **Concrete Anchor Tightness of Monomial Condensation for $\Sigma_{j_D}$** (Eqs. (35)–(36)). -/
theorem mrcCondensedSigmaDConcrete_self
    (hQj : 0 < Q (Fin.castAdd N_c j)) (hGm : ∃ m₀, 0 < G (Fin.castAdd N_c j) m₀)
    (hchan : ∃ k₀, g (Fin.castAdd N_c j) k₀ ≠ 0 ∧ f k₀ ≠ 0)
    {x₀ : Fin N_t ⊕ Fin K → ℝ} (hx₀ : Optimization.IsPositiveVec x₀) :
    mrcCondensedSigmaDConcrete G Q ψ g f j x₀ x₀ = mrcSigmaD G Q ψ g f j x₀ := by
  have := nonempty_mrcSigmaDMonomialIdx ψ hQj hGm hchan
  exact mrcCondensedSigmaD_self G Q ψ g f j (isMonomialFun_mrcSigmaDMonomial G Q ψ g f j)
    (fun z _ ↦ (sum_mrcSigmaDMonomial_eq_mrcSigmaD hG hQ hψ g f z).symm) hx₀

end ConcreteAlg1Local

section ConcreteAlg1Main

variable {K R N_t N_c : ℕ}
  {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
  {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i)
  {ψ : Fin N_t → ℝ} (hψ : ∀ j, 0 ≤ ψ j)
  {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k)
  {g : Fin (N_t + N_c) → Fin K → ℂ} {f : Fin K → EuclideanSpace ℂ (Fin R)}
  {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) {P_max α_max : ℝ}
  (hQj : ∀ j : Fin N_t, 0 < Q (Fin.castAdd N_c j))
  (hGm : ∀ j : Fin N_t, ∃ m₀, 0 < G (Fin.castAdd N_c j) m₀)
  (hchan : ∀ j : Fin N_t, ∃ k₀, g (Fin.castAdd N_c j) k₀ ≠ 0 ∧ f k₀ ≠ 0)

include hG hQ hψ hσ hfc hQj hGm hchan

/-- **Concrete Conservative Inner Approximation of Problem (35) (`\eqref{A2}`) for Problem (24)
(`\eqref{A1}`)**: every feasible point of `IsMrcAlg1SubproblemFeasible` anchored at
$x_0 \in \mathrm{mrcResourceSet}$ is feasible for `IsMrcJointFeasible`. -/
theorem IsMrcAlg1SubproblemFeasible.isMrcJointFeasible
    {x₀ x : Fin N_t ⊕ Fin K → ℝ} (hx₀ : x₀ ∈ mrcResourceSet P_max α_max)
    (hfeas : IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max x₀ x) :
    IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (txPowerOf x) (sensorAmpOf x) := by
  have := fun j ↦ nonempty_mrcSigmaDMonomialIdx ψ (hQj j) (hGm j) (hchan j)
  exact IsMrcCondensedGPFeasible.isMrcJointFeasible hG hQ hψ hσ hfc hQj hGm hchan
    (isMonomialFun_mrcSigmaDMonomial G Q ψ g f)
    (fun j z _ ↦ (sum_mrcSigmaDMonomial_eq_mrcSigmaD hG hQ (hψ j) g f z).symm) hx₀ hfeas

/-- **Concrete Anchor Self-Feasibility for Problem (35) (`\eqref{A2}`)**: every feasible point
$x_0$ of Problem (24) is feasible for its own concrete condensed GP subproblem anchored at $x_0$. -/
theorem IsMrcJointFeasible.isMrcAlg1SubproblemFeasible_self {x₀ : Fin N_t ⊕ Fin K → ℝ}
    (hfeas : IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf x₀) (sensorAmpOf x₀)) :
    IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max x₀ x₀ := by
  have := fun j ↦ nonempty_mrcSigmaDMonomialIdx ψ (hQj j) (hGm j) (hchan j)
  exact hfeas.isMrcCondensedGPFeasible_self hG hQ hψ hσ hfc hQj hGm hchan
    (isMonomialFun_mrcSigmaDMonomial G Q ψ g f)
    (fun j z _ ↦ (sum_mrcSigmaDMonomial_eq_mrcSigmaD hG hQ (hψ j) g f z).symm)

/-- **Concrete Algorithm 1 All-Time Feasibility**: with the explicit Eq. (34)
monomial decomposition, every iterate $x^{(q)}$ remains feasible for Problem (24). -/
theorem mrcAlg1_concrete_iterates_feasible {x : ℕ → Fin N_t ⊕ Fin K → ℝ}
    (hx₀ : IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf (x 0)) (sensorAmpOf (x 0)))
    (hstep : ∀ q,
      IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (x q) (x (q + 1))) :
    ∀ q, IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf (x q)) (sensorAmpOf (x q)) := by
  have := fun j ↦ nonempty_mrcSigmaDMonomialIdx ψ (hQj j) (hGm j) (hchan j)
  exact mrcAlg1_iterates_feasible hG hQ hψ hσ hfc hQj hGm hchan
    (isMonomialFun_mrcSigmaDMonomial G Q ψ g f)
    (fun j z _ ↦ (sum_mrcSigmaDMonomial_eq_mrcSigmaD hG hQ (hψ j) g f z).symm) hx₀ hstep

/-- **Concrete Algorithm 1 Monotonic Total Power Descent**: with the explicit
Eq. (34) monomial decomposition, $q \mapsto E^{(q)}$ is `Antitone`. -/
theorem mrcAlg1_concrete_totalPowerCost_antitone {x : ℕ → Fin N_t ⊕ Fin K → ℝ}
    (hx₀ : IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf (x 0)) (sensorAmpOf (x 0)))
    (hstep : ∀ q,
      IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (x q) (x (q + 1)))
    (hmin : ∀ q, IsMinOn jointTotalPowerCost
      {z | IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (x q) z}
      (x (q + 1))) :
    Antitone (fun q ↦ jointTotalPowerCost (x q)) := by
  have := fun j ↦ nonempty_mrcSigmaDMonomialIdx ψ (hQj j) (hGm j) (hchan j)
  exact mrcAlg1_totalPowerCost_antitone hG hQ hψ hσ hfc hQj hGm hchan
    (isMonomialFun_mrcSigmaDMonomial G Q ψ g f)
    (fun j z _ ↦ (sum_mrcSigmaDMonomial_eq_mrcSigmaD hG hQ (hψ j) g f z).symm) hx₀ hstep hmin

/-- **Concrete Algorithm 1 Total Power Convergence**: with the explicit
Eq. (34) monomial decomposition, $E^{(q)}$ converges to a finite nonnegative limit $L \ge 0$ with
$L \le E^{(q)}$ for all $q$. -/
theorem mrcAlg1_concrete_totalPowerCost_tendsto {x : ℕ → Fin N_t ⊕ Fin K → ℝ}
    (hx₀ : IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf (x 0)) (sensorAmpOf (x 0)))
    (hstep : ∀ q,
      IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (x q) (x (q + 1)))
    (hmin : ∀ q, IsMinOn jointTotalPowerCost
      {z | IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (x q) z}
      (x (q + 1))) :
    ∃ L : ℝ,
      Tendsto (fun q ↦ jointTotalPowerCost (x q)) atTop (nhds L) ∧
        0 ≤ L ∧ ∀ q, L ≤ jointTotalPowerCost (x q) := by
  have := fun j ↦ nonempty_mrcSigmaDMonomialIdx ψ (hQj j) (hGm j) (hchan j)
  exact mrcAlg1_totalPowerCost_tendsto hG hQ hψ hσ hfc hQj hGm hchan
    (isMonomialFun_mrcSigmaDMonomial G Q ψ g f)
    (fun j z _ ↦ (sum_mrcSigmaDMonomial_eq_mrcSigmaD hG hQ (hψ j) g f z).symm) hx₀ hstep hmin

end ConcreteAlg1Main

/-- **Concrete Non-Vacuity Witness for Algorithm 1**: on a two-target,
one-clutter ($N_t = 2, N_c = 1, K = 2, R = 1$) sensing system with active clutter interference,
strictly positive noise ($\sigma_{n_k}^2 = 1, \sigma_{\mathrm{fc}}^2 = 2$), and negative
cross-sensor coefficients, all hypotheses of `mrcAlg1_concrete_totalPowerCost_tendsto` hold
jointly at a global optimum $x_0$ of Problem (35) with $E^\star = 5$. -/
theorem mrcAlg1_concrete_nonvacuity_witness :
    ∃ (G : Fin (2 + 1) → Fin 2 → ℝ) (Q : Fin (2 + 1) → ℝ) (ψ : Fin 2 → ℝ)
      (σ_sq_s : Fin 2 → ℝ) (g : Fin (2 + 1) → Fin 2 → ℂ)
      (f : Fin 2 → EuclideanSpace ℂ (Fin 1)) (σ_fc_sq P_max α_max : ℝ)
      (x : ℕ → Fin 2 ⊕ Fin 2 → ℝ),
      (∀ i m, 0 ≤ G i m) ∧ (∀ i, 0 ≤ Q i) ∧ (∀ j, 0 ≤ ψ j) ∧ (∀ k, 0 ≤ σ_sq_s k) ∧
        0 < σ_fc_sq ∧ (∀ j, 0 < Q (Fin.castAdd 1 j)) ∧
        (∀ j, ∃ m₀, 0 < G (Fin.castAdd 1 j) m₀) ∧
        (∀ j, ∃ k₀, g (Fin.castAdd 1 j) k₀ ≠ 0 ∧ f k₀ ≠ 0) ∧
        IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
          (txPowerOf (x 0)) (sensorAmpOf (x 0)) ∧
        (∀ q,
          IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (x q) (x (q + 1))) ∧
        (∀ q, IsMinOn jointTotalPowerCost
          {z | IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (x q) z}
          (x (q + 1))) ∧
        (∃ L : ℝ, Tendsto (fun q ↦ jointTotalPowerCost (x q)) atTop (nhds L) ∧
          0 ≤ L ∧ ∀ q, L ≤ jointTotalPowerCost (x q)) := by
  let G : Fin (2 + 1) → Fin 2 → ℝ := fun _ _ ↦ 1; let Q : Fin (2 + 1) → ℝ := fun _ ↦ 1
  let ψ : Fin 2 → ℝ := fun _ ↦ 1; let σ_sq_s : Fin 2 → ℝ := fun _ ↦ 1
  let g : Fin (2 + 1) → Fin 2 → ℂ := ![![1, 1], ![1, -1], ![1, Complex.I]]
  let f : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  let σ_fc_sq : ℝ := 2; let P_max : ℝ := 4; let α_max : ℝ := 2
  let x₀ : Fin 2 ⊕ Fin 2 → ℝ := jointParam ![1, 2] ![1, 1]
  let x : ℕ → Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ x₀
  have hG : ∀ i m, 0 ≤ G i m := fun _ _ ↦ zero_le_one; have hQ : ∀ i, 0 ≤ Q i := fun _ ↦ zero_le_one
  have hψ : ∀ j, 0 ≤ ψ j := fun _ ↦ zero_le_one; have hσ : ∀ k, 0 ≤ σ_sq_s k := fun _ ↦ zero_le_one
  have hfc : 0 < σ_fc_sq := by norm_num [σ_fc_sq]
  have hQj : ∀ j : Fin 2, 0 < Q (Fin.castAdd 1 j) := fun _ ↦ zero_lt_one
  have hGm : ∀ j : Fin 2, ∃ m₀, 0 < G (Fin.castAdd 1 j) m₀ := fun _ ↦ ⟨0, zero_lt_one⟩
  have hfk_norm (k : Fin 2) : ‖f k‖ = 1 := by
    have : ‖f k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; change ‖(1 : ℂ)‖ ^ 2 = 1; norm_num
    nlinarith [norm_nonneg (f k)]
  have hchan : ∀ j : Fin 2, ∃ k₀, g (Fin.castAdd 1 j) k₀ ≠ 0 ∧ f k₀ ≠ 0 := fun j ↦
    ⟨0, by fin_cases j <;> simp [g],
      fun h0 ↦ by have := hfk_norm 0; rw [h0, norm_zero] at this; norm_num at this⟩
  have hnorm_g (j k : Fin 2) : ‖g (Fin.castAdd 1 j) k‖ = 1 := by
    fin_cases j <;> fin_cases k <;> simp [g]
  have hnorm_sub (a b : ℝ) : ‖(a : ℂ) - (b : ℂ)‖ ^ 2 = (a - b) ^ 2 := by
    rw [show (a : ℂ) - (b : ℂ) = ((a - b : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hnorm_I (s a b : ℝ) : ‖(a : ℂ) + (s : ℂ) * (b : ℂ) * Complex.I‖ ^ 2 =
      a ^ 2 + (s * b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring
  have h00 : g 0 0 = 1 := rfl; have h01 : g 0 1 = 1 := rfl; have h10 : g 1 0 = 1 := rfl
  have h11 : g 1 1 = -1 := rfl; have h20 : g 2 0 = 1 := rfl; have h21 : g 2 1 = Complex.I := rfl
  have hsinr_eval (p α : Fin 2 → ℝ) (j : Fin 2) :
      mrcSinr (linearIncidentPower G p) Q α σ_sq_s g f σ_fc_sq (Fin.castAdd 1 j) =
        ((p 0 + p 1) * (α 0 + α 1) ^ 2) /
          (((p 0 + p 1) * (α 0 - α 1) ^ 2 + (p 0 + p 1) * (α 0 ^ 2 + α 1 ^ 2)) +
            (α 0 ^ 2 + α 1 ^ 2) + 2 * (α 0 + α 1)) := by
    have hdes : mrcDesiredPower (linearIncidentPower G p (Fin.castAdd 1 j))
        (Q (Fin.castAdd 1 j)) α (g (Fin.castAdd 1 j)) f = (p 0 + p 1) * (α 0 + α 1) ^ 2 := by
      rw [mrcDesiredPower_def, linearIncidentPower_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [G, Q, hnorm_g, hfk_norm]
    have hns : mrcSensorNoisePower α σ_sq_s (g (Fin.castAdd 1 j)) f = α 0 ^ 2 + α 1 ^ 2 := by
      rw [mrcSensorNoisePower_def, Fin.sum_univ_two]; simp [σ_sq_s, hnorm_g, hfk_norm]
    have hnfc : mrcFcNoisePower σ_fc_sq α (g (Fin.castAdd 1 j)) f = 2 * (α 0 + α 1) := by
      rw [mrcFcNoisePower_def, Fin.sum_univ_two]; simp [σ_fc_sq, hnorm_g, hfk_norm]
    have hint : mrcInterferencePower (linearIncidentPower G p) Q α g f (Fin.castAdd 1 j) =
        (p 0 + p 1) * (α 0 - α 1) ^ 2 + (p 0 + p 1) * (α 0 ^ 2 + α 1 ^ 2) := by
      fin_cases j
      · change mrcInterferencePower (linearIncidentPower G p) Q α g f (0 : Fin 3) = _
        rw [mrcInterferencePower_def, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
          Finset.sum_pair (by decide)]
        simp only [linearIncidentPower_apply, Fin.sum_univ_two, G, Q, one_mul, mul_one, hfk_norm,
          one_pow, Complex.ofReal_one, h00, h01, h10, h11, h20, h21, Complex.star_def,
          Complex.conj_I, map_one, map_neg]
        rw [show (α 0 : ℂ) + (α 1 : ℂ) * (-1) = (α 0 : ℂ) - (α 1 : ℂ) by ring,
          show (α 0 : ℂ) + (α 1 : ℂ) * (-Complex.I) =
              (α 0 : ℂ) + ((-1 : ℝ) : ℂ) * (α 1 : ℂ) * Complex.I by push_cast; ring,
          hnorm_sub, hnorm_I]; ring
      · change mrcInterferencePower (linearIncidentPower G p) Q α g f (1 : Fin 3) = _
        rw [mrcInterferencePower_def, show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
          Finset.sum_pair (by decide)]
        simp only [linearIncidentPower_apply, Fin.sum_univ_two, G, Q, one_mul, mul_one, hfk_norm,
          one_pow, Complex.ofReal_one, h00, h01, h10, h11, h20, h21, Complex.star_def,
          Complex.conj_I, map_one]
        rw [show (α 0 : ℂ) + (α 1 : ℂ) * (-1) = (α 0 : ℂ) - (α 1 : ℂ) by ring,
          show (α 0 : ℂ) + (α 1 : ℂ) * (-1) * (-Complex.I) =
              (α 0 : ℂ) + ((1 : ℝ) : ℂ) * (α 1 : ℂ) * Complex.I by push_cast; ring,
          hnorm_sub, hnorm_I]; ring
    rw [mrcSinr_def, hdes, hint, hns, hnfc]
  have hx₀_feas : IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max
      (txPowerOf x₀) (sensorAmpOf x₀) := by
    rw [isMrcJointFeasible_def]
    refine ⟨fun m ↦ by fin_cases m <;> norm_num [x₀], fun k ↦ by fin_cases k <;> norm_num [x₀],
      fun j ↦ by rw [hsinr_eval]; norm_num [ψ, x₀],
      by rw [Fin.sum_univ_two]; norm_num [x₀, P_max],
      fun k ↦ by fin_cases k <;> norm_num [x₀, α_max]⟩
  have hstep : ∀ q,
      IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (x q) (x (q + 1)) :=
    fun _ ↦ hx₀_feas.isMrcAlg1SubproblemFeasible_self hG hQ hψ hσ hfc hQj hGm hchan
  have hx₀_mem : x₀ ∈ mrcResourceSet P_max α_max :=
    ⟨isPositiveVec_sum_iff.mpr ⟨hx₀_feas.1, hx₀_feas.2.1⟩, hx₀_feas.2.2.2.1, hx₀_feas.2.2.2.2⟩
  have hmin : ∀ q, IsMinOn jointTotalPowerCost
      {z | IsMrcAlg1SubproblemFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max (x q) z}
      (x (q + 1)) := by
    intro _ z hz
    have hz_joint := hz.isMrcJointFeasible hG hQ hψ hσ hfc hQj hGm hchan hx₀_mem
    have hsinr0 := hz_joint.2.2.1 0; rw [hsinr_eval] at hsinr0
    set P : ℝ := txPowerOf z 0 + txPowerOf z 1
    set A : ℝ := sensorAmpOf z 0 + sensorAmpOf z 1
    set D : ℝ := sensorAmpOf z 0 - sensorAmpOf z 1
    have hP : 0 < P := add_pos (hz_joint.1 0) (hz_joint.1 1)
    have hA : 0 < A := add_pos (hz_joint.2.1 0) (hz_joint.2.1 1)
    have hden : 0 < (P * D ^ 2 + P * (sensorAmpOf z 0 ^ 2 + sensorAmpOf z 1 ^ 2)) +
        (sensorAmpOf z 0 ^ 2 + sensorAmpOf z 1 ^ 2) + 2 * A := by positivity
    have hle : (P * D ^ 2 + P * (sensorAmpOf z 0 ^ 2 + sensorAmpOf z 1 ^ 2)) +
        (sensorAmpOf z 0 ^ 2 + sensorAmpOf z 1 ^ 2) + 2 * A ≤ P * A ^ 2 := by
      simpa [ψ] using (le_div_iff₀ hden).mp hsinr0
    have hsq_id : 2 * (sensorAmpOf z 0 ^ 2 + sensorAmpOf z 1 ^ 2) = A ^ 2 + D ^ 2 := by
      dsimp [A, D]; ring
    have hPA : 4 ≤ (P - 1) * A := by nlinarith [sq_nonneg D, hA]
    have hcost_ge : 5 ≤ P + A := by nlinarith [sq_nonneg ((P - 1) - A), hPA, hA]
    have hx₀_cost : jointTotalPowerCost x₀ = 5 := by
      rw [jointTotalPowerCost_def, totalPowerCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [x₀]
    have hz_cost : jointTotalPowerCost z = P + A := by
      rw [jointTotalPowerCost_def, totalPowerCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
    change jointTotalPowerCost x₀ ≤ jointTotalPowerCost z; linarith
  exact ⟨G, Q, ψ, σ_sq_s, g, f, σ_fc_sq, P_max, α_max, x, hG, hQ, hψ, hσ, hfc, hQj, hGm, hchan,
    hx₀_feas, hstep, hmin,
    mrcAlg1_concrete_totalPowerCost_tendsto hG hQ hψ hσ hfc hQj hGm hchan hx₀_feas hstep hmin⟩

end Papers.arxiv_2205_08263
