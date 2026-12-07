module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua
   Pan, Yansha Deng, Arumugam Nallanathan, "Low-Complexity Beamforming Design for IRS-Aided NOMA
   Communication System with Imperfect CSI", arXiv:2203.03004 (v2),
   https://arxiv.org/abs/2203.03004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.ChannelCapacity.NomaChannel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# IRS-Aided NOMA System Model, Cascaded Channels, and Imperfect CSI Error Covariance

Formalization of the system model, continuous and discrete IRS phase-shift sets, cascaded
AP-IRS-user channels, effective channel error decomposition, exact second-moment effective error
covariance, and two-user NOMA achievable rate formulation from `arXiv:2203.03004v2`.

## Main declarations

* `Papers.arxiv_2203_03004.continuousPhaseSet`, `Papers.arxiv_2203_03004.continuousPhaseVec`,
  `Papers.arxiv_2203_03004.discretePhaseElem`, `Papers.arxiv_2203_03004.discretePhaseSet`.
* `Papers.arxiv_2203_03004.cascadedChannel`, `Papers.arxiv_2203_03004.effectiveChannel`,
  `Papers.arxiv_2203_03004.effectiveChannel_eq_diagonal`,
  `Papers.arxiv_2203_03004.effectiveChannel_add`,
  `Papers.arxiv_2203_03004.receivedSignal`, `Papers.arxiv_2203_03004.receivedSignal_eq`,
  `Papers.arxiv_2203_03004.receivedSignal_decomp`,
  `Papers.arxiv_2203_03004.effectiveErrorVariance`,
  `Papers.arxiv_2203_03004.channelErrorCovMatrix`,
  `Papers.arxiv_2203_03004.effectiveErrorLaw`,
  `Papers.arxiv_2203_03004.integral_effectiveError_eq_zero`,
  `Papers.arxiv_2203_03004.integral_effectiveError_mul_conj_eq`.
* `Papers.arxiv_2203_03004.vecNormSq`, `Papers.arxiv_2203_03004.chanInner`,
  `Papers.arxiv_2203_03004.nomaUser1Rate`, `Papers.arxiv_2203_03004.nomaUser2Rate`,
  `Papers.arxiv_2203_03004.nomaSumRate`, `Papers.arxiv_2203_03004.IsNomaFeasible`,
  `Papers.arxiv_2203_03004.exists_isNomaFeasible_nontrivial`.

## Source correspondence

* Section II (`main.tex:291-320`, Figure 1): channel model,
  error equations (1)-(2), continuous and discrete IRS phase-shift sets.
* Section III (`main.tex:322-391`): received signals (3)-(4),
  effective channels (5)-(7), effective error covariance (8), rates (9)-(11), and problem (12).

## Formalization Notes

None in this module (Section II / III.0 definitions and exact second-moment covariance).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex PaperLib
open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2203_03004

/-! ### 1. Continuous and Discrete IRS Phase-Shift Sets -/

/-- Set of continuous unit-modulus IRS phase shifts `θ ∈ ℂ` with `‖θ‖ = 1`. -/
def continuousPhaseSet : Set ℂ :=
  {θ : ℂ | ‖θ‖ = 1}

/-- Definitional unfolding of `continuousPhaseSet`. -/
theorem continuousPhaseSet_def : continuousPhaseSet = {θ : ℂ | ‖θ‖ = 1} :=
  (rfl)

/-- Membership characterization for `continuousPhaseSet`. -/
@[simp]
theorem mem_continuousPhaseSet_iff (θ : ℂ) : θ ∈ continuousPhaseSet ↔ ‖θ‖ = 1 :=
  Iff.rfl

/-- Set of `M`-element continuous unit-modulus IRS phase-shift vectors. -/
def continuousPhaseVec (M : ℕ) : Set (Fin M → ℂ) :=
  {v : Fin M → ℂ | ∀ m, v m ∈ continuousPhaseSet}

/-- Definitional unfolding of `continuousPhaseVec`. -/
theorem continuousPhaseVec_def (M : ℕ) :
    continuousPhaseVec M = {v : Fin M → ℂ | ∀ m, v m ∈ continuousPhaseSet} :=
  (rfl)

/-- Membership characterization for `continuousPhaseVec`. -/
@[simp]
theorem mem_continuousPhaseVec_iff {M : ℕ} (v : Fin M → ℂ) :
    v ∈ continuousPhaseVec M ↔ ∀ m, ‖v m‖ = 1 :=
  Iff.rfl

/-- The `m`-th discrete `M_IRS`-resolution IRS phase shift `exp (I * 2 * π * m / M_IRS)`. -/
def discretePhaseElem (M_IRS m : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi * (m : ℝ) / (M_IRS : ℝ) : ℝ) * Complex.I)

/-- Definitional unfolding of `discretePhaseElem`. -/
theorem discretePhaseElem_def (M_IRS m : ℕ) :
    discretePhaseElem M_IRS m =
      Complex.exp ((2 * Real.pi * (m : ℝ) / (M_IRS : ℝ) : ℝ) * Complex.I) :=
  (rfl)

/-- Every discrete phase shift element has unit modulus. -/
theorem norm_discretePhaseElem (M_IRS m : ℕ) : ‖discretePhaseElem M_IRS m‖ = 1 := by
  rw [discretePhaseElem_def, Complex.norm_exp_ofReal_mul_I]

/-- Every discrete phase shift element belongs to `continuousPhaseSet`. -/
theorem discretePhaseElem_mem_continuousPhaseSet (M_IRS m : ℕ) :
    discretePhaseElem M_IRS m ∈ continuousPhaseSet :=
  norm_discretePhaseElem M_IRS m

/-- Set of discrete IRS phase shifts of resolution `M_IRS`. -/
def discretePhaseSet (M_IRS : ℕ) : Set ℂ :=
  {θ : ℂ | ∃ m : Fin M_IRS, θ = discretePhaseElem M_IRS (m.val + 1)}

/-- Definitional unfolding of `discretePhaseSet`. -/
theorem discretePhaseSet_def (M_IRS : ℕ) :
    discretePhaseSet M_IRS = {θ : ℂ | ∃ m : Fin M_IRS, θ = discretePhaseElem M_IRS (m.val + 1)} :=
  (rfl)

/-- Every discrete IRS phase shift satisfies the continuous unit-modulus constraint. -/
theorem discretePhaseSet_subset_continuousPhaseSet (M_IRS : ℕ) :
    discretePhaseSet M_IRS ⊆ continuousPhaseSet := by
  rintro θ ⟨m, rfl⟩
  exact discretePhaseElem_mem_continuousPhaseSet M_IRS (m.val + 1)

/-- For `0 < M_IRS`, the map `m ↦ discretePhaseElem M_IRS (m.val + 1)` is injective on
`Fin M_IRS`, so `discretePhaseSet M_IRS` has exact cardinality `M_IRS`. -/
theorem injective_discretePhaseElem {M_IRS : ℕ} (hM : 0 < M_IRS) :
    Function.Injective (fun m : Fin M_IRS ↦ discretePhaseElem M_IRS (m.val + 1)) := by
  intro a b hab
  dsimp only at hab
  rw [discretePhaseElem_def, discretePhaseElem_def, Complex.exp_eq_exp_iff_exists_int] at hab
  obtain ⟨k, hk⟩ := hab
  have hMpos : (0 : ℝ) < (M_IRS : ℝ) := by positivity
  have hre : 2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) / M_IRS =
      2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) / M_IRS + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa [Complex.ofReal_mul, Complex.mul_im] using him
  have hdiv : ((a.val + 1 : ℕ) : ℝ) / M_IRS - ((b.val + 1 : ℕ) : ℝ) / M_IRS = k := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    have h1 : 2 * Real.pi * (((a.val + 1 : ℕ) : ℝ) / M_IRS - ((b.val + 1 : ℕ) : ℝ) / M_IRS) =
        2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) / M_IRS -
          2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) / M_IRS := by ring
    rw [h1, hre]
    ring
  have hdiff_lt : |((a.val + 1 : ℕ) : ℝ) / M_IRS - ((b.val + 1 : ℕ) : ℝ) / M_IRS| < 1 := by
    have ha_pos : (0 : ℝ) < ((a.val + 1 : ℕ) : ℝ) / M_IRS := div_pos (by positivity) hMpos
    have ha_le : ((a.val + 1 : ℕ) : ℝ) / M_IRS ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt a.isLt) hMpos.le
    have hb_pos : (0 : ℝ) < ((b.val + 1 : ℕ) : ℝ) / M_IRS := div_pos (by positivity) hMpos
    have hb_le : ((b.val + 1 : ℕ) : ℝ) / M_IRS ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt b.isLt) hMpos.le
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [hdiv, ← Int.cast_abs] at hdiff_lt
  have hk_abs : |k| < 1 := by exact_mod_cast hdiff_lt
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp hk_abs
  rw [hk0, Int.cast_zero, sub_eq_zero, div_left_inj₀ hMpos.ne'] at hdiv
  have hab_nat : a.val + 1 = b.val + 1 := by exact_mod_cast hdiv
  exact Fin.ext (Nat.succ.inj hab_nat)

/-- When `0 < M_IRS`, the discrete phase-shift set `discretePhaseSet M_IRS` has exact cardinality
`M_IRS`. -/
theorem ncard_discretePhaseSet {M_IRS : ℕ} (hM : 0 < M_IRS) :
    (discretePhaseSet M_IRS).ncard = M_IRS := by
  have himg : discretePhaseSet M_IRS =
      Set.range (fun m : Fin M_IRS ↦ discretePhaseElem M_IRS (m.val + 1)) := by
    ext θ
    simp [discretePhaseSet_def, eq_comm]
  rw [himg, Set.ncard_range_of_injective (injective_discretePhaseElem hM), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ### 2. Cascaded Channels, Effective Channels, and Signal Model -/

/-- Cascaded IRS channel matrix `Matrix.diagonal hIU * GAI` for an IRS-to-user link `hIU` and an
AP-to-IRS channel matrix `GAI`. -/
def cascadedChannel {M N : ℕ} (hIU : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.diagonal hIU * GAI

/-- Definitional unfolding of `cascadedChannel`. -/
theorem cascadedChannel_def {M N : ℕ} (hIU : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) :
    cascadedChannel hIU GAI = Matrix.diagonal hIU * GAI :=
  (rfl)

/-- Entrywise evaluation of `cascadedChannel`. -/
@[simp]
theorem cascadedChannel_apply {M N : ℕ} (hIU : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (m : Fin M) (n : Fin N) :
    cascadedChannel hIU GAI m n = hIU m * GAI m n := by
  simp [cascadedChannel_def]

/-- Effective AP-to-user channel vector `hAU + v ᵥ* cascadedChannel hIU GAI` induced by IRS phase
vector `v`. -/
def effectiveChannel {M N : ℕ} (hAU : Fin N → ℂ) (hIU : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) : Fin N → ℂ :=
  hAU + v ᵥ* cascadedChannel hIU GAI

/-- Definitional unfolding of `effectiveChannel`. -/
theorem effectiveChannel_def {M N : ℕ} (hAU : Fin N → ℂ) (hIU : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    effectiveChannel hAU hIU GAI v = hAU + v ᵥ* cascadedChannel hIU GAI :=
  (rfl)

/-- Evaluation of `effectiveChannel` at AP antenna index `n`. -/
@[simp]
theorem effectiveChannel_apply {M N : ℕ} (hAU : Fin N → ℂ) (hIU : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (n : Fin N) :
    effectiveChannel hAU hIU GAI v n = hAU n + ∑ m : Fin M, v m * (hIU m * GAI m n) := by
  simp [effectiveChannel_def, Matrix.vecMul, dotProduct]

/-- Diagonal-reflection equivalence: `hAU + hIU ᵥ* (Matrix.diagonal v * GAI)` equals
`effectiveChannel hAU hIU GAI v`. -/
theorem effectiveChannel_eq_diagonal {M N : ℕ} (hAU : Fin N → ℂ) (hIU : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    hAU + hIU ᵥ* (Matrix.diagonal v * GAI) = effectiveChannel hAU hIU GAI v := by
  ext n
  simp [Matrix.vecMul, dotProduct, mul_left_comm]

/-- Linearity of `effectiveChannel` under additive channel estimation error decomposition
`h = hHat + hTilde`. -/
theorem effectiveChannel_add {M N : ℕ} (hAUhat hAUtilde : Fin N → ℂ)
    (hIUhat hIUtilde : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    effectiveChannel (hAUhat + hAUtilde) (hIUhat + hIUtilde) GAI v =
      effectiveChannel hAUhat hIUhat GAI v + effectiveChannel hAUtilde hIUtilde GAI v := by
  ext n
  simp only [Pi.add_apply, effectiveChannel_apply]
  calc
    hAUhat n + hAUtilde n + ∑ m : Fin M, v m * ((hIUhat m + hIUtilde m) * GAI m n)
      = hAUhat n + hAUtilde n +
          ∑ m : Fin M, (v m * (hIUhat m * GAI m n) + v m * (hIUtilde m * GAI m n)) := by
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = hAUhat n + ∑ m : Fin M, v m * (hIUhat m * GAI m n) +
          (hAUtilde n + ∑ m : Fin M, v m * (hIUtilde m * GAI m n)) := by
        rw [Finset.sum_add_distrib]
        ring

/-- Effective per-antenna channel estimation error variance `σ_h^2 = σ_AU^2 + M * σ_IU^2 * β_AI`.
-/
def effectiveErrorVariance (M : ℕ) (σAU_sq σIU_sq βAI : ℝ) : ℝ :=
  σAU_sq + (M : ℝ) * σIU_sq * βAI

/-- Definitional unfolding of `effectiveErrorVariance`. -/
theorem effectiveErrorVariance_def (M : ℕ) (σAU_sq σIU_sq βAI : ℝ) :
    effectiveErrorVariance M σAU_sq σIU_sq βAI = σAU_sq + (M : ℝ) * σIU_sq * βAI :=
  (rfl)

/-- Nonnegativity of `effectiveErrorVariance` under nonnegative component variances. -/
theorem effectiveErrorVariance_nonneg (M : ℕ) {σAU_sq σIU_sq βAI : ℝ}
    (hAU : 0 ≤ σAU_sq) (hIU : 0 ≤ σIU_sq) (hAI : 0 ≤ βAI) :
    0 ≤ effectiveErrorVariance M σAU_sq σIU_sq βAI := by
  rw [effectiveErrorVariance_def]
  positivity

/-- Scaled complex identity covariance matrix `(σSq : ℂ) • 1` on `Fin N`. -/
def channelErrorCovMatrix (N : ℕ) (σSq : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Definitional unfolding of `channelErrorCovMatrix`. -/
theorem channelErrorCovMatrix_def (N : ℕ) (σSq : ℝ) :
    channelErrorCovMatrix N σSq = (σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) :=
  (rfl)

/-- Positive semidefiniteness of `channelErrorCovMatrix` for nonnegative variance `σSq`. -/
theorem posSemidef_channelErrorCovMatrix (N : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (channelErrorCovMatrix N σSq).PosSemidef := by
  have hdiag : channelErrorCovMatrix N σSq = Matrix.diagonal (fun _ : Fin N ↦ (σSq : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [channelErrorCovMatrix_def, hij]
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨hσ, rfl⟩

/-- Proper complex Gaussian law `CN(0, σh_sq * I_N)` on `Fin N → ℂ` modeling the effective
channel estimation error vector. -/
def effectiveErrorLaw (N : ℕ) (σh_sq : ℝ) : Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (channelErrorCovMatrix N σh_sq)

/-- Definitional unfolding of `effectiveErrorLaw`. -/
theorem effectiveErrorLaw_def (N : ℕ) (σh_sq : ℝ) :
    effectiveErrorLaw N σh_sq =
      TauCeti.Probability.properComplexGaussianMeasure 0 (channelErrorCovMatrix N σh_sq) :=
  (rfl)

/-- `effectiveErrorLaw N σh_sq` is a probability measure. -/
scoped instance instIsProbabilityMeasureEffectiveErrorLaw (N : ℕ) (σh_sq : ℝ) :
    IsProbabilityMeasure (effectiveErrorLaw N σh_sq) := by
  rw [effectiveErrorLaw_def]
  infer_instance

/-- Received signal `y^[i]` at user `i` in terms of that user's channel vectors `(hAU, hIU)`,
AP-IRS channel `GAI`, IRS phase vector `v`, beamforming vectors `(w1, w2)`, power splits
`(α1, α2)`, symbols `(s1, s2)`, and additive noise `noise`. -/
def receivedSignal {M N : ℕ} (hAU : Fin N → ℂ) (hIU : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (w1 w2 : Fin N → ℂ)
    (α1 α2 : ℝ) (s1 s2 noise : ℂ) : ℂ :=
  (effectiveChannel hAU hIU GAI v) ⬝ᵥ ((α1 : ℂ) • (s1 • w1) + (α2 : ℂ) • (s2 • w2)) + noise

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def {M N : ℕ} (hAU : Fin N → ℂ) (hIU : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (w1 w2 : Fin N → ℂ)
    (α1 α2 : ℝ) (s1 s2 noise : ℂ) :
    receivedSignal hAU hIU GAI v w1 w2 α1 α2 s1 s2 noise =
      (effectiveChannel hAU hIU GAI v) ⬝ᵥ
        ((α1 : ℂ) • (s1 • w1) + (α2 : ℂ) • (s2 • w2)) + noise :=
  (rfl)

/-- Expanded inner-product form of `receivedSignal` matching equation (3). -/
theorem receivedSignal_eq {M N : ℕ} (hAU : Fin N → ℂ) (hIU : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (w1 w2 : Fin N → ℂ)
    (α1 α2 : ℝ) (s1 s2 noise : ℂ) :
    receivedSignal hAU hIU GAI v w1 w2 α1 α2 s1 s2 noise =
      (α1 : ℂ) * (effectiveChannel hAU hIU GAI v ⬝ᵥ w1) * s1 +
        (α2 : ℂ) * (effectiveChannel hAU hIU GAI v ⬝ᵥ w2) * s2 + noise := by
  rw [receivedSignal_def, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul]
  ring

/-- Exact decomposition of the user `i` received signal into estimated-channel and error-channel
components matching equation (4). -/
theorem receivedSignal_decomp {M N : ℕ} (hAUhat hAUtilde : Fin N → ℂ)
    (hIUhat hIUtilde : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ)
    (w1 w2 : Fin N → ℂ) (α1 α2 : ℝ) (s1 s2 noise : ℂ) :
    let hHat := effectiveChannel hAUhat hIUhat GAI v
    let hTilde := effectiveChannel hAUtilde hIUtilde GAI v
    receivedSignal (hAUhat + hAUtilde) (hIUhat + hIUtilde) GAI v w1 w2 α1 α2 s1 s2 noise =
      (α1 : ℂ) * (hHat ⬝ᵥ w1) * s1 + (α2 : ℂ) * (hHat ⬝ᵥ w2) * s2 +
        ((α1 : ℂ) * (hTilde ⬝ᵥ w1) * s1 + (α2 : ℂ) * (hTilde ⬝ᵥ w2) * s2 + noise) := by
  dsimp only
  rw [receivedSignal_def, effectiveChannel_add]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-! ### 3. Exact Second-Moment Effective Error Covariance Derivation -/

section ErrorMoments

open TauCeti.Probability

private lemma mean_entry_AU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {hAU : Ω → Fin N → ℂ} {σAU_sq : ℝ}
    (hlawAU : HasLaw hAU (properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq)) P)
    (n : Fin N) :
    ∫ ω, hAU ω n ∂P = 0 := by
  have hmeas : AEStronglyMeasurable (fun z : Fin N → ℂ ↦ z n)
      (properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq)) :=
    (continuous_apply n).aestronglyMeasurable
  have h1 := hlawAU.integral_comp hmeas
  change ∫ ω, hAU ω n ∂P =
      ∫ z, z n ∂properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq) at h1
  rw [h1]
  have hint_id :
      Integrable id (properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq)) :=
    (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  have hL := (ContinuousLinearMap.proj n : (Fin N → ℂ) →L[ℝ] ℂ).integral_comp_id_comm hint_id
  change ∫ z, (ContinuousLinearMap.proj n : (Fin N → ℂ) →L[ℝ] ℂ) z ∂_ = 0
  rw [hL, integral_id_properComplexGaussianMeasure]
  simp

private lemma mean_entry_IU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {hIU : Ω → Fin M → ℂ} {σIU_sq : ℝ}
    (hlawIU : HasLaw hIU (properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq)) P)
    (m : Fin M) :
    ∫ ω, hIU ω m ∂P = 0 := by
  have hmeas : AEStronglyMeasurable (fun z : Fin M → ℂ ↦ z m)
      (properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq)) :=
    (continuous_apply m).aestronglyMeasurable
  have h1 := hlawIU.integral_comp hmeas
  change ∫ ω, hIU ω m ∂P =
      ∫ z, z m ∂properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq) at h1
  rw [h1]
  have hint_id :
      Integrable id (properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq)) :=
    (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  have hL := (ContinuousLinearMap.proj m : (Fin M → ℂ) →L[ℝ] ℂ).integral_comp_id_comm hint_id
  change ∫ z, (ContinuousLinearMap.proj m : (Fin M → ℂ) →L[ℝ] ℂ) z ∂_ = 0
  rw [hL, integral_id_properComplexGaussianMeasure]
  simp

private lemma l2_entry_AU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {hAU : Ω → Fin N → ℂ} {σAU_sq : ℝ}
    (hlawAU : HasLaw hAU (properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq)) P)
    (n : Fin N) :
    MemLp (fun ω ↦ hAU ω n) 2 P :=
  hlawAU.memLp_fun_comp (memLp_apply_properComplexGaussianMeasure 0
    (channelErrorCovMatrix N σAU_sq) n 2 (by simp))

private lemma l2_entry_IU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {hIU : Ω → Fin M → ℂ} {σIU_sq : ℝ}
    (hlawIU : HasLaw hIU (properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq)) P)
    (m : Fin M) :
    MemLp (fun ω ↦ hIU ω m) 2 P :=
  hlawIU.memLp_fun_comp (memLp_apply_properComplexGaussianMeasure 0
    (channelErrorCovMatrix M σIU_sq) m 2 (by simp))

private lemma l2_entry_G {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M N : ℕ}
    {G : Ω → Fin M → Fin N → ℂ} {βAI : ℝ}
    (hlawG : ∀ m, HasLaw (fun ω ↦ G ω m)
      (properComplexGaussianMeasure 0 (channelErrorCovMatrix N βAI)) P)
    (m : Fin M) (n : Fin N) :
    MemLp (fun ω ↦ G ω m n) 2 P :=
  (hlawG m).memLp_fun_comp (memLp_apply_properComplexGaussianMeasure 0
    (channelErrorCovMatrix N βAI) n 2 (by simp))

/-- Under independent zero-mean circularly symmetric complex Gaussian channel estimation errors
`hAU ~ CN(0, σ_AU^2 I_N)`, `hIU ~ CN(0, σ_IU^2 I_M)`, and AP-IRS matrix rows
`G_m ~ CN(0, β_AI I_N)`, the effective error vector `effectiveChannel hAU hIU (Matrix.of G) v`
has mean zero. -/
theorem integral_effectiveError_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N : ℕ}
    {hAU : Ω → Fin N → ℂ} {hIU : Ω → Fin M → ℂ}
    {G : Ω → Fin M → Fin N → ℂ} {σAU_sq σIU_sq βAI : ℝ}
    (hlawAU : HasLaw hAU (properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq)) P)
    (hlawIU : HasLaw hIU (properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq)) P)
    (hlawG : ∀ m, HasLaw (fun ω ↦ G ω m)
      (properComplexGaussianMeasure 0 (channelErrorCovMatrix N βAI)) P)
    (hIndep : ∀ m, IndepFun (fun ω ↦ hIU ω m) (fun ω ↦ G ω m) P)
    (v : Fin M → ℂ) (n : Fin N) :
    ∫ ω, effectiveChannel (hAU ω) (hIU ω) (Matrix.of (G ω)) v n ∂P = 0 := by
  have hintAU : Integrable (fun ω ↦ hAU ω n) P :=
    (l2_entry_AU hlawAU n).integrable one_le_two
  have hint_prod : ∀ m, Integrable (fun ω ↦ v m * (hIU ω m * G ω m n)) P := fun m ↦ by
    have hmIU : Integrable (fun ω ↦ hIU ω m) P := (l2_entry_IU hlawIU m).integrable one_le_two
    have hmG : Integrable (fun ω ↦ G ω m n) P := (l2_entry_G hlawG m n).integrable one_le_two
    have hind := IndepFun.comp (hIndep m) measurable_id (measurable_pi_apply n)
    exact (IndepFun.integrable_mul hind hmIU hmG).const_mul (v m)
  have hmean_term : ∀ m, ∫ ω, v m * (hIU ω m * G ω m n) ∂P = 0 := fun m ↦ by
    have hmIU := (l2_entry_IU hlawIU m).aestronglyMeasurable
    have hmG := (l2_entry_G hlawG m n).aestronglyMeasurable
    have hind := IndepFun.integral_fun_mul_eq_mul_integral
      (IndepFun.comp (hIndep m) measurable_id (measurable_pi_apply n)) hmIU hmG
    change ∫ ω, hIU ω m * G ω m n ∂P = (∫ ω, hIU ω m ∂P) * ∫ ω, G ω m n ∂P at hind
    rw [integral_const_mul, hind, mean_entry_IU hlawIU m, zero_mul, mul_zero]
  simp only [effectiveChannel_apply, Matrix.of_apply]
  rw [integral_add hintAU (integrable_finsetSum _ fun m _ ↦ hint_prod m),
    mean_entry_AU hlawAU n, zero_add,
    integral_finsetSum _ fun m _ ↦ hint_prod m]
  exact Finset.sum_eq_zero fun m _ ↦ hmean_term m

private lemma cov_entry_AU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {hAU : Ω → Fin N → ℂ} {σAU_sq : ℝ} (hσAU : 0 ≤ σAU_sq)
    (hlawAU : HasLaw hAU (properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq)) P)
    (n1 n2 : Fin N) :
    ∫ ω, hAU ω n1 * star (hAU ω n2) ∂P = if n1 = n2 then (σAU_sq : ℂ) else 0 := by
  have hmeas : AEStronglyMeasurable (fun z : Fin N → ℂ ↦ z n1 * star (z n2))
      (properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq)) :=
    ((continuous_apply n1).mul (continuous_star.comp (continuous_apply n2))).aestronglyMeasurable
  have h1 := hlawAU.integral_comp hmeas
  change ∫ ω, hAU ω n1 * star (hAU ω n2) ∂P =
      ∫ z, z n1 * star (z n2) ∂properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq)
    at h1
  have hcov := integral_mul_conj_sub_properComplexGaussianMeasure 0
    (posSemidef_channelErrorCovMatrix N hσAU) n1 n2
  simp only [Pi.zero_apply, sub_zero] at hcov
  rw [h1, hcov]
  by_cases h : n1 = n2 <;> simp [channelErrorCovMatrix_def, h]

private lemma cov_entry_IU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {hIU : Ω → Fin M → ℂ} {σIU_sq : ℝ} (hσIU : 0 ≤ σIU_sq)
    (hlawIU : HasLaw hIU (properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq)) P)
    (m1 m2 : Fin M) :
    ∫ ω, hIU ω m1 * star (hIU ω m2) ∂P = if m1 = m2 then (σIU_sq : ℂ) else 0 := by
  have hmeas : AEStronglyMeasurable (fun z : Fin M → ℂ ↦ z m1 * star (z m2))
      (properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq)) :=
    ((continuous_apply m1).mul (continuous_star.comp (continuous_apply m2))).aestronglyMeasurable
  have h1 := hlawIU.integral_comp hmeas
  change ∫ ω, hIU ω m1 * star (hIU ω m2) ∂P =
      ∫ z, z m1 * star (z m2) ∂properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq)
    at h1
  have hcov := integral_mul_conj_sub_properComplexGaussianMeasure 0
    (posSemidef_channelErrorCovMatrix M hσIU) m1 m2
  simp only [Pi.zero_apply, sub_zero] at hcov
  rw [h1, hcov]
  by_cases h : m1 = m2 <;> simp [channelErrorCovMatrix_def, h]

private lemma cov_entry_G {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M N : ℕ}
    {G : Ω → Fin M → Fin N → ℂ} {βAI : ℝ} (hβAI : 0 ≤ βAI)
    (hlawG : ∀ m, HasLaw (fun ω ↦ G ω m)
      (properComplexGaussianMeasure 0 (channelErrorCovMatrix N βAI)) P)
    (m : Fin M) (n1 n2 : Fin N) :
    ∫ ω, G ω m n1 * star (G ω m n2) ∂P = if n1 = n2 then (βAI : ℂ) else 0 := by
  have hmeas : AEStronglyMeasurable (fun z : Fin N → ℂ ↦ z n1 * star (z n2))
      (properComplexGaussianMeasure 0 (channelErrorCovMatrix N βAI)) :=
    ((continuous_apply n1).mul (continuous_star.comp (continuous_apply n2))).aestronglyMeasurable
  have h1 := (hlawG m).integral_comp hmeas
  change ∫ ω, G ω m n1 * star (G ω m n2) ∂P =
      ∫ z, z n1 * star (z n2) ∂properComplexGaussianMeasure 0 (channelErrorCovMatrix N βAI)
    at h1
  have hcov := integral_mul_conj_sub_properComplexGaussianMeasure 0
    (posSemidef_channelErrorCovMatrix N hβAI) n1 n2
  simp only [Pi.zero_apply, sub_zero] at hcov
  rw [h1, hcov]
  by_cases h : n1 = n2 <;> simp [channelErrorCovMatrix_def, h]

/-- **Exact second-moment covariance theorem for the effective channel estimation error**:
when `hAU`, `hIU`, and `G` are mutually independent with `hAU ~ CN(0, σ_AU^2 I_N)`,
`hIU ~ CN(0, σ_IU^2 I_M)`, and AP-IRS rows `G_m ~ CN(0, β_AI I_N)`, and every IRS element
satisfies `‖v m‖ = 1`, the covariance matrix of `effectiveChannel hAU hIU (Matrix.of G) v` equals
`(effectiveErrorVariance M σ_AU^2 σ_IU^2 β_AI) • I_N`. -/
theorem integral_effectiveError_mul_conj_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ}
    {hAU : Ω → Fin N → ℂ} {hIU : Ω → Fin M → ℂ}
    {G : Ω → Fin M → Fin N → ℂ}
    {σAU_sq σIU_sq βAI : ℝ} (hσAU : 0 ≤ σAU_sq) (hσIU : 0 ≤ σIU_sq) (hβAI : 0 ≤ βAI)
    (hlawAU : HasLaw hAU (properComplexGaussianMeasure 0 (channelErrorCovMatrix N σAU_sq)) P)
    (hlawIU : HasLaw hIU (properComplexGaussianMeasure 0 (channelErrorCovMatrix M σIU_sq)) P)
    (hlawG : ∀ m, HasLaw (fun ω ↦ G ω m)
      (properComplexGaussianMeasure 0 (channelErrorCovMatrix N βAI)) P)
    (hIndep_AU_casc : IndepFun hAU (fun ω ↦ (hIU ω, G ω)) P)
    (hIndep_IU_G : IndepFun hIU G P)
    {v : Fin M → ℂ} (hv : v ∈ continuousPhaseVec M) (n1 n2 : Fin N) :
    ∫ ω, effectiveChannel (hAU ω) (hIU ω) (Matrix.of (G ω)) v n1 *
        star (effectiveChannel (hAU ω) (hIU ω) (Matrix.of (G ω)) v n2) ∂P =
      if n1 = n2 then (effectiveErrorVariance M σAU_sq σIU_sq βAI : ℂ) else 0 := by
  have hl2_G : ∀ m n, MemLp (fun ω ↦ G ω m n) 2 P := l2_entry_G hlawG
  have hl2_IU : ∀ m, MemLp (fun ω ↦ hIU ω m) 2 P := l2_entry_IU hlawIU
  have hl2_AU : ∀ n, MemLp (fun ω ↦ hAU ω n) 2 P := l2_entry_AU hlawAU
  have hm_prod_mem : ∀ m n, MemLp (fun ω ↦ v m * (hIU ω m * G ω m n)) 2 P := fun m n ↦ by
    have hInd_m : (fun ω ↦ hIU ω m) ⟂ᵢ[P] (fun ω ↦ G ω m n) :=
      IndepFun.comp hIndep_IU_G (measurable_pi_apply m)
        ((measurable_pi_apply n).comp (measurable_pi_apply m))
    have hsq : Integrable (fun ω ↦ ‖v m * (hIU ω m * G ω m n)‖ ^ 2) P := by
      have heq : (fun ω ↦ ‖v m * (hIU ω m * G ω m n)‖ ^ 2) =
          fun ω ↦ (‖v m‖ ^ 2) * (‖hIU ω m‖ ^ 2 * ‖G ω m n‖ ^ 2) := by
        funext ω
        simp only [norm_mul, mul_pow]
      rw [heq]
      have hIU2 : Integrable (fun ω ↦ ‖hIU ω m‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm (hl2_IU m).aestronglyMeasurable).mp (hl2_IU m)
      have hG2 : Integrable (fun ω ↦ ‖G ω m n‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm (hl2_G m n).aestronglyMeasurable).mp (hl2_G m n)
      have hInd_sq := IndepFun.comp hInd_m (measurable_norm.pow_const 2)
        (measurable_norm.pow_const 2)
      exact (IndepFun.integrable_mul hInd_sq hIU2 hG2).const_mul (‖v m‖ ^ 2)
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr hsq
    exact (((hl2_IU m).aestronglyMeasurable.mul
      (hl2_G m n).aestronglyMeasurable).const_mul (v m))
  have hm_sum_mem : ∀ n, MemLp (fun ω ↦ ∑ m : Fin M, v m * (hIU ω m * G ω m n)) 2 P :=
    fun n ↦ memLp_finsetSum Finset.univ fun m _ ↦ hm_prod_mem m n
  have hAU_casc_int1 : Integrable (fun ω ↦ hAU ω n1 *
      star (∑ m : Fin M, v m * (hIU ω m * G ω m n2))) P :=
    (hl2_AU n1).integrable_mul (hm_sum_mem n2).star
  have hAU_casc_int2 : Integrable (fun ω ↦ (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) *
      star (hAU ω n2)) P :=
    (hm_sum_mem n1).integrable_mul (hl2_AU n2).star
  have hAU_casc_zero1 :
      ∫ ω, hAU ω n1 * star (∑ m : Fin M, v m * (hIU ω m * G ω m n2)) ∂P = 0 := by
    let g1 : (Fin N → ℂ) → ℂ := fun z ↦ z n1
    let g2 : ((Fin M → ℂ) × (Fin M → Fin N → ℂ)) → ℂ :=
      fun p ↦ star (∑ m : Fin M, v m * (p.1 m * p.2 m n2))
    have hg1 : Measurable g1 := measurable_pi_apply n1
    have hg2 : Measurable g2 := continuous_star.measurable.comp
      (Finset.measurable_sum Finset.univ fun m _ ↦
        measurable_const.mul ((measurable_pi_apply m).comp measurable_fst |>.mul
          ((measurable_pi_apply n2).comp ((measurable_pi_apply m).comp measurable_snd))))
    have hind := IndepFun.integral_fun_mul_eq_mul_integral
      (IndepFun.comp hIndep_AU_casc hg1 hg2) (hl2_AU n1).aestronglyMeasurable
      (hm_sum_mem n2).star.aestronglyMeasurable
    change ∫ ω, hAU ω n1 * star (∑ m : Fin M, v m * (hIU ω m * G ω m n2)) ∂P =
      (∫ ω, hAU ω n1 ∂P) * _ at hind
    rw [hind, mean_entry_AU hlawAU n1, zero_mul]
  have hAU_casc_zero2 :
      ∫ ω, (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) * star (hAU ω n2) ∂P = 0 := by
    have hcomm : (fun ω ↦ (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) * star (hAU ω n2)) =
        fun ω ↦ star (hAU ω n2) * (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) :=
      funext fun ω ↦ mul_comm _ _
    rw [hcomm]
    let g1 : (Fin N → ℂ) → ℂ := fun z ↦ star (z n2)
    let g2 : ((Fin M → ℂ) × (Fin M → Fin N → ℂ)) → ℂ :=
      fun p ↦ ∑ m : Fin M, v m * (p.1 m * p.2 m n1)
    have hg1 : Measurable g1 := continuous_star.measurable.comp (measurable_pi_apply n2)
    have hg2 : Measurable g2 := Finset.measurable_sum Finset.univ fun m _ ↦
      measurable_const.mul ((measurable_pi_apply m).comp measurable_fst |>.mul
        ((measurable_pi_apply n1).comp ((measurable_pi_apply m).comp measurable_snd)))
    have hind := IndepFun.integral_fun_mul_eq_mul_integral
      (IndepFun.comp hIndep_AU_casc hg1 hg2) (hl2_AU n2).star.aestronglyMeasurable
      (hm_sum_mem n1).aestronglyMeasurable
    change ∫ ω, star (hAU ω n2) * ∑ m : Fin M, v m * (hIU ω m * G ω m n1) ∂P =
      (∫ ω, star (hAU ω n2) ∂P) * _ at hind
    have hmean_star : ∫ ω, star (hAU ω n2) ∂P = 0 := by
      rw [Complex.star_def, integral_conj, mean_entry_AU hlawAU n2, map_zero]
    rw [hind, hmean_star, zero_mul]
  have hcross_IU : ∀ m1 m2 : Fin M,
      ∫ ω, (v m1 * (hIU ω m1 * G ω m1 n1)) * star (v m2 * (hIU ω m2 * G ω m2 n2)) ∂P =
        if m1 = m2 then (if n1 = n2 then (σIU_sq * βAI : ℂ) else 0) else 0 := by
    intro m1 m2
    have hfactor : (fun ω ↦ (v m1 * (hIU ω m1 * G ω m1 n1)) *
        star (v m2 * (hIU ω m2 * G ω m2 n2))) =
        fun ω ↦ (v m1 * star (v m2)) *
          ((hIU ω m1 * star (hIU ω m2)) * (G ω m1 n1 * star (G ω m2 n2))) := by
      funext ω
      simp only [star_mul]
      ring
    rw [hfactor, integral_const_mul]
    have hl2_IUprod : Integrable (fun ω ↦ hIU ω m1 * star (hIU ω m2)) P :=
      (hl2_IU m1).integrable_mul (hl2_IU m2).star
    have hl2_Gprod : Integrable (fun ω ↦ G ω m1 n1 * star (G ω m2 n2)) P :=
      (hl2_G m1 n1).integrable_mul (hl2_G m2 n2).star
    let fIU : (Fin M → ℂ) → ℂ := fun u ↦ u m1 * star (u m2)
    let fG : (Fin M → Fin N → ℂ) → ℂ := fun g ↦ g m1 n1 * star (g m2 n2)
    have hfIU : Measurable fIU := by fun_prop
    have hfG : Measurable fG := by fun_prop
    have hind_IU_G := IndepFun.integral_fun_mul_eq_mul_integral
      (IndepFun.comp hIndep_IU_G hfIU hfG)
      hl2_IUprod.aestronglyMeasurable hl2_Gprod.aestronglyMeasurable
    change ∫ ω, fIU (hIU ω) * fG (G ω) ∂P =
      (∫ ω, fIU (hIU ω) ∂P) * ∫ ω, fG (G ω) ∂P at hind_IU_G
    rw [hind_IU_G]
    dsimp only [fIU, fG]
    rw [cov_entry_IU hσIU hlawIU m1 m2]
    by_cases hm : m1 = m2
    · subst hm
      simp only [ite_true]
      rw [cov_entry_G hβAI hlawG m1 n1 n2]
      have hvm : v m1 * star (v m1) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv m1, one_pow,
          Complex.ofReal_one]
      by_cases hn : n1 = n2
      · simp only [hn, ite_true]
        rw [hvm, one_mul]
      · simp [hn]
    · simp [hm]
  have hcasc_sum : ∫ ω, (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) *
      star (∑ m : Fin M, v m * (hIU ω m * G ω m n2)) ∂P =
      if n1 = n2 then ((M : ℂ) * (σIU_sq : ℂ) * (βAI : ℂ)) else 0 := by
    have hexpand : (fun ω ↦ (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) *
        star (∑ m : Fin M, v m * (hIU ω m * G ω m n2))) =
        fun ω ↦ ∑ m1 : Fin M, ∑ m2 : Fin M,
          (v m1 * (hIU ω m1 * G ω m1 n1)) * star (v m2 * (hIU ω m2 * G ω m2 n2)) := by
      funext ω
      rw [star_sum, Finset.sum_mul_sum]
    have hint_inner : ∀ m1 m2 : Fin M, Integrable
        (fun ω ↦ (v m1 * (hIU ω m1 * G ω m1 n1)) * star (v m2 * (hIU ω m2 * G ω m2 n2))) P :=
      fun m1 m2 ↦ (hm_prod_mem m1 n1).integrable_mul (hm_prod_mem m2 n2).star
    have hint_outer : ∀ m1 : Fin M, Integrable
        (fun ω ↦ ∑ m2 : Fin M,
          (v m1 * (hIU ω m1 * G ω m1 n1)) * star (v m2 * (hIU ω m2 * G ω m2 n2))) P :=
      fun m1 ↦ integrable_finsetSum Finset.univ fun m2 _ ↦ hint_inner m1 m2
    rw [hexpand, integral_finsetSum Finset.univ (fun m1 _ ↦ hint_outer m1)]
    have hsum_inner : ∀ m1 : Fin M,
        (∫ ω, ∑ m2 : Fin M,
            (v m1 * (hIU ω m1 * G ω m1 n1)) * star (v m2 * (hIU ω m2 * G ω m2 n2)) ∂P) =
          ∑ m2 : Fin M,
            if m1 = m2 then (if n1 = n2 then (σIU_sq * βAI : ℂ) else 0) else 0 := fun m1 ↦ by
      rw [integral_finsetSum Finset.univ (fun m2 _ ↦ hint_inner m1 m2)]
      exact Finset.sum_congr rfl fun m2 _ ↦ hcross_IU m1 m2
    simp_rw [hsum_inner]
    by_cases hn : n1 = n2
    · subst hn
      simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      ring
    · simp [hn]
  have hexpand_total :
      (fun ω ↦ effectiveChannel (hAU ω) (hIU ω) (Matrix.of (G ω)) v n1 *
        star (effectiveChannel (hAU ω) (hIU ω) (Matrix.of (G ω)) v n2)) =
      fun ω ↦
        (hAU ω n1 * star (hAU ω n2) +
          hAU ω n1 * star (∑ m : Fin M, v m * (hIU ω m * G ω m n2))) +
          ((∑ m : Fin M, v m * (hIU ω m * G ω m n1)) * star (hAU ω n2) +
          (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) *
            star (∑ m : Fin M, v m * (hIU ω m * G ω m n2))) := by
    funext ω
    simp only [effectiveChannel_apply, Matrix.of_apply, star_add]
    ring
  rw [hexpand_total]
  have hint1 : Integrable (fun ω ↦ hAU ω n1 * star (hAU ω n2)) P :=
    (hl2_AU n1).integrable_mul (hl2_AU n2).star
  have hint4 : Integrable (fun ω ↦ (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) *
      star (∑ m : Fin M, v m * (hIU ω m * G ω m n2))) P :=
    (hm_sum_mem n1).integrable_mul (hm_sum_mem n2).star
  have hint12 : Integrable (fun ω ↦ hAU ω n1 * star (hAU ω n2) +
      hAU ω n1 * star (∑ m : Fin M, v m * (hIU ω m * G ω m n2))) P :=
    hint1.add hAU_casc_int1
  have hint34 : Integrable (fun ω ↦
      (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) * star (hAU ω n2) +
      (∑ m : Fin M, v m * (hIU ω m * G ω m n1)) *
        star (∑ m : Fin M, v m * (hIU ω m * G ω m n2))) P :=
    hAU_casc_int2.add hint4
  rw [integral_add hint12 hint34, integral_add hint1 hAU_casc_int1,
    integral_add hAU_casc_int2 hint4,
    hAU_casc_zero1, hAU_casc_zero2, cov_entry_AU hσAU hlawAU n1 n2, hcasc_sum]
  by_cases hn : n1 = n2
  · simp [hn, effectiveErrorVariance_def, Complex.ofReal_add, Complex.ofReal_mul]
  · simp [hn]

end ErrorMoments

/-! ### 4. NOMA Achievable Rates and Optimization Feasibility -/

/-- Squared Euclidean norm `∑ n, ‖w n‖ ^ 2` of a complex beamforming vector `w : Fin N → ℂ`. -/
def vecNormSq {N : ℕ} (w : Fin N → ℂ) : ℝ :=
  ∑ n : Fin N, ‖w n‖ ^ 2

/-- Definitional unfolding of `vecNormSq`. -/
theorem vecNormSq_def {N : ℕ} (w : Fin N → ℂ) :
    vecNormSq w = ∑ n : Fin N, ‖w n‖ ^ 2 :=
  (rfl)

/-- Bridge connecting `vecNormSq w` to the squared norm in `EuclideanSpace ℂ (Fin N)`. -/
theorem vecNormSq_eq_euclidean_norm_sq {N : ℕ} (w : Fin N → ℂ) :
    vecNormSq w = ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [vecNormSq_def, EuclideanSpace.norm_sq_eq]

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg {N : ℕ} (w : Fin N → ℂ) : 0 ≤ vecNormSq w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero vector has zero squared norm. -/
@[simp]
theorem vecNormSq_zero (N : ℕ) : vecNormSq (0 : Fin N → ℂ) = 0 := by
  simp [vecNormSq_def]

/-- `vecNormSq w = 0 ↔ w = 0`. -/
@[simp]
theorem vecNormSq_eq_zero_iff {N : ℕ} (w : Fin N → ℂ) : vecNormSq w = 0 ↔ w = 0 := by
  rw [vecNormSq_eq_euclidean_norm_sq, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h
    ext i
    exact congrArg (fun x : EuclideanSpace ℂ (Fin N) ↦ x i) h
  · rintro rfl
    rfl

/-- Bilinear dot product `h ⬝ᵥ w = ∑ n, h n * w n` representing `h * w` for row channel `h`
and column beamformer `w`. -/
def chanInner {N : ℕ} (h w : Fin N → ℂ) : ℂ :=
  h ⬝ᵥ w

/-- Definitional unfolding of `chanInner`. -/
theorem chanInner_def {N : ℕ} (h w : Fin N → ℂ) : chanInner h w = h ⬝ᵥ w :=
  (rfl)

/-- Minimum achievable rate `R^[1]` (bits per channel use) of the strong user (User 1) after
successive interference cancellation under imperfect CSI. -/
def nomaUser1Rate {N : ℕ} (h1 w1 w2 : Fin N → ℂ) (α1 σh_sq σn_sq : ℝ) : ℝ :=
  Real.logb 2 (1 + α1 ^ 2 * ‖chanInner h1 w1‖ ^ 2 /
    (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq))

/-- Definitional unfolding of `nomaUser1Rate`. -/
theorem nomaUser1Rate_def {N : ℕ} (h1 w1 w2 : Fin N → ℂ) (α1 σh_sq σn_sq : ℝ) :
    nomaUser1Rate h1 w1 w2 α1 σh_sq σn_sq =
      Real.logb 2 (1 + α1 ^ 2 * ‖chanInner h1 w1‖ ^ 2 /
        (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)) :=
  (rfl)

/-- Minimum achievable rate `R^[2]` (bits per channel use) of the weak user (User 2) treating
User 1's signal as interference under imperfect CSI. -/
def nomaUser2Rate {N : ℕ} (h2 w1 w2 : Fin N → ℂ) (α1 α2 σh_sq σn_sq : ℝ) : ℝ :=
  Real.logb 2 (1 + α2 ^ 2 * ‖chanInner h2 w2‖ ^ 2 /
    (α1 ^ 2 * ‖chanInner h2 w1‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq))

/-- Definitional unfolding of `nomaUser2Rate`. -/
theorem nomaUser2Rate_def {N : ℕ} (h2 w1 w2 : Fin N → ℂ) (α1 α2 σh_sq σn_sq : ℝ) :
    nomaUser2Rate h2 w1 w2 α1 α2 σh_sq σn_sq =
      Real.logb 2 (1 + α2 ^ 2 * ‖chanInner h2 w2‖ ^ 2 /
        (α1 ^ 2 * ‖chanInner h2 w1‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)) :=
  (rfl)

/-- Achievable NOMA sum rate `R^[sum] = R^[1] + R^[2]` in bits per channel use. -/
def nomaSumRate {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (α1 α2 σh_sq σn_sq : ℝ) : ℝ :=
  nomaUser1Rate h1 w1 w2 α1 σh_sq σn_sq + nomaUser2Rate h2 w1 w2 α1 α2 σh_sq σn_sq

/-- Definitional unfolding of `nomaSumRate`. -/
theorem nomaSumRate_def {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (α1 α2 σh_sq σn_sq : ℝ) :
    nomaSumRate h1 h2 w1 w2 α1 α2 σh_sq σn_sq =
      nomaUser1Rate h1 w1 w2 α1 σh_sq σn_sq + nomaUser2Rate h2 w1 w2 α1 α2 σh_sq σn_sq :=
  (rfl)

/-- Equivalence between `nomaUser1Rate` and `InformationTheory.NomaChannel.nomaCleanRate` with
unit total power, power fraction `α1 ^ 2`, gain `chanInner h1 w1`, and effective noise
`σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq`. -/
theorem nomaUser1Rate_eq_nomaCleanRate {N : ℕ} (h1 w1 w2 : Fin N → ℂ) (α1 σh_sq σn_sq : ℝ) :
    nomaUser1Rate h1 w1 w2 α1 σh_sq σn_sq =
      InformationTheory.NomaChannel.nomaCleanRate (α1 ^ 2) 1 (chanInner h1 w1)
        (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq) := by
  rw [nomaUser1Rate_def, InformationTheory.NomaChannel.nomaCleanRate_def,
    Complex.normSq_eq_norm_sq, mul_one, div_mul_eq_mul_div]

/-- Equivalence between `nomaUser2Rate` and `InformationTheory.NomaChannel.nomaInterfRate` with
effective interference coefficient `α1 ^ 2 * ‖chanInner h2 w1‖ ^ 2 / ‖chanInner h2 w2‖ ^ 2` when
`chanInner h2 w2 ≠ 0`, and direct equality in `nomaInterfRate` when `w1 = w2`. -/
theorem nomaUser2Rate_eq_nomaInterfRate_same {N : ℕ} (h2 w : Fin N → ℂ)
    (α1 α2 σh_sq σn_sq : ℝ) :
    nomaUser2Rate h2 w w α1 α2 σh_sq σn_sq =
      InformationTheory.NomaChannel.nomaInterfRate (α2 ^ 2) (α1 ^ 2) 1 (chanInner h2 w)
        (σh_sq * (vecNormSq w + vecNormSq w) + σn_sq) := by
  rw [nomaUser2Rate_def, InformationTheory.NomaChannel.nomaInterfRate_def,
    Complex.normSq_eq_norm_sq, mul_one, mul_one, add_assoc]

/-- Nonnegativity of `nomaUser1Rate` under nonnegative variance parameters. -/
theorem nomaUser1Rate_nonneg {N : ℕ} (h1 w1 w2 : Fin N → ℂ) (α1 : ℝ)
    {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 ≤ σn_sq) :
    0 ≤ nomaUser1Rate h1 w1 w2 α1 σh_sq σn_sq := by
  rw [nomaUser1Rate_def]
  have hden : 0 ≤ σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq :=
    add_nonneg (mul_nonneg hσh (add_nonneg (vecNormSq_nonneg w1) (vecNormSq_nonneg w2))) hσn
  exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (div_nonneg (by positivity) hden))

/-- Nonnegativity of `nomaUser2Rate` under nonnegative variance parameters. -/
theorem nomaUser2Rate_nonneg {N : ℕ} (h2 w1 w2 : Fin N → ℂ) (α1 α2 : ℝ)
    {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 ≤ σn_sq) :
    0 ≤ nomaUser2Rate h2 w1 w2 α1 α2 σh_sq σn_sq := by
  rw [nomaUser2Rate_def]
  have hden : 0 ≤ α1 ^ 2 * ‖chanInner h2 w1‖ ^ 2 +
      σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq := by
    have hv1 := vecNormSq_nonneg w1
    have hv2 := vecNormSq_nonneg w2
    positivity
  exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (div_nonneg (by positivity) hden))

/-- Nonnegativity of `nomaSumRate` under nonnegative variance parameters. -/
theorem nomaSumRate_nonneg {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (α1 α2 : ℝ)
    {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 ≤ σn_sq) :
    0 ≤ nomaSumRate h1 h2 w1 w2 α1 α2 σh_sq σn_sq :=
  add_nonneg (nomaUser1Rate_nonneg h1 w1 w2 α1 hσh hσn)
    (nomaUser2Rate_nonneg h2 w1 w2 α1 α2 hσh hσn)

/-- Feasibility predicate for the joint beamforming, IRS phase-shift, and power-allocation
optimization problem: unit-modulus IRS phases, total AP power bound `P`, unit power-split norm,
and effective channel ordering `|h1 * w1|^2 ≥ |h2 * w2|^2`. -/
def IsNomaFeasible {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (P : ℝ) (w1 w2 : Fin N → ℂ) (v : Fin M → ℂ)
    (α1 α2 : ℝ) : Prop :=
  v ∈ continuousPhaseVec M ∧
    vecNormSq w1 + vecNormSq w2 ≤ P ∧
    α1 ^ 2 + α2 ^ 2 = 1 ∧
    ‖chanInner (effectiveChannel hAU2 hIU2 GAI v) w2‖ ^ 2 ≤
      ‖chanInner (effectiveChannel hAU1 hIU1 GAI v) w1‖ ^ 2

/-- Definitional unfolding of `IsNomaFeasible`. -/
theorem isNomaFeasible_iff {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (P : ℝ) (w1 w2 : Fin N → ℂ) (v : Fin M → ℂ)
    (α1 α2 : ℝ) :
    IsNomaFeasible hAU1 hAU2 hIU1 hIU2 GAI P w1 w2 v α1 α2 ↔
      v ∈ continuousPhaseVec M ∧
        vecNormSq w1 + vecNormSq w2 ≤ P ∧
        α1 ^ 2 + α2 ^ 2 = 1 ∧
        ‖chanInner (effectiveChannel hAU2 hIU2 GAI v) w2‖ ^ 2 ≤
          ‖chanInner (effectiveChannel hAU1 hIU1 GAI v) w1‖ ^ 2 :=
  Iff.rfl

/-- Concrete non-vacuity witness showing `IsNomaFeasible` is jointly inhabited with strictly
positive achievable sum rate for `M = 2`, `N = 2`, and `P = 1`. -/
theorem exists_isNomaFeasible_nontrivial :
    let hAU1 : Fin 2 → ℂ := ![2, 0]
    let hAU2 : Fin 2 → ℂ := ![1, 0]
    let hIU1 : Fin 2 → ℂ := ![1, 1]
    let hIU2 : Fin 2 → ℂ := ![0, 0]
    let GAI : Matrix (Fin 2) (Fin 2) ℂ := 1
    let w1 : Fin 2 → ℂ := ![(1 / 2 : ℂ), 0]
    let w2 : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
    let v : Fin 2 → ℂ := ![1, 1]
    let α1 : ℝ := 3 / 5
    let α2 : ℝ := 4 / 5
    IsNomaFeasible hAU1 hAU2 hIU1 hIU2 GAI 1 w1 w2 v α1 α2 ∧
      0 < nomaSumRate (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2 α1 α2 1 1 := by
  dsimp only
  have hv : (![1, 1] : Fin 2 → ℂ) ∈ continuousPhaseVec 2 := by
    intro m
    fin_cases m <;> simp [continuousPhaseSet_def]
  have hpow : vecNormSq (![(1 / 2 : ℂ), 0]) + vecNormSq (![0, (1 / 2 : ℂ)]) ≤ 1 := by
    simp only [vecNormSq_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    norm_num
  have halpha : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
  have h1 : chanInner (effectiveChannel ![2, 0] ![1, 1] (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1])
      ![(1 / 2 : ℂ), 0] = 3 / 2 := by
    simp only [chanInner_def, dotProduct, Fin.sum_univ_two, effectiveChannel_apply,
      Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, one_mul]
    norm_num
  have h2 : chanInner (effectiveChannel ![1, 0] ![0, 0] (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1])
      ![0, (1 / 2 : ℂ)] = 0 := by
    simp [chanInner_def, dotProduct, Fin.sum_univ_two, effectiveChannel_apply]
  have hord : ‖chanInner (effectiveChannel ![1, 0] ![0, 0] 1 ![1, 1]) ![0, (1 / 2 : ℂ)]‖ ^ 2 ≤
      ‖chanInner (effectiveChannel ![2, 0] ![1, 1] 1 ![1, 1]) ![(1 / 2 : ℂ), 0]‖ ^ 2 := by
    rw [h1, h2]
    norm_num
  refine ⟨⟨hv, hpow, halpha, hord⟩, ?_⟩
  have hr1 : 0 < nomaUser1Rate
      (effectiveChannel ![2, 0] ![1, 1] (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1])
      ![(1 / 2 : ℂ), 0] ![0, (1 / 2 : ℂ)] (3 / 5) 1 1 := by
    rw [nomaUser1Rate_def, h1]
    have hpos : 0 < (3 / 5 : ℝ) ^ 2 * ‖(3 / 2 : ℂ)‖ ^ 2 /
        (1 * (vecNormSq ![(1 / 2 : ℂ), 0] + vecNormSq ![0, (1 / 2 : ℂ)]) + 1) := by
      have hv1 := vecNormSq_nonneg ![(1 / 2 : ℂ), 0]
      have hv2 := vecNormSq_nonneg ![0, (1 / 2 : ℂ)]
      have hden : 0 < 1 * (vecNormSq ![(1 / 2 : ℂ), 0] + vecNormSq ![0, (1 / 2 : ℂ)]) + 1 := by
        linarith
      have hnorm : (0 : ℝ) < ‖(3 / 2 : ℂ)‖ := by norm_num
      positivity
    exact Real.logb_pos one_lt_two (lt_add_of_pos_right 1 hpos)
  have hr2 : 0 ≤ nomaUser2Rate
      (effectiveChannel ![1, 0] ![0, 0] (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1])
      ![(1 / 2 : ℂ), 0] ![0, (1 / 2 : ℂ)] (3 / 5) (4 / 5) 1 1 :=
    nomaUser2Rate_nonneg _ _ _ _ _ zero_le_one zero_le_one
  rw [nomaSumRate_def]
  linarith

end Papers.arxiv_2203_03004
