module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03582.SystemModel
public import Papers.arxiv_2208_03582.ComplexGaussianRayleigh
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.IntermediateValue

/-! # Active RIS Power Consumption, Gain Bounds, and Outage Optimization

This module formalizes the active reconfigurable intelligent surface (RIS) power amplifier (PA)
consumption model, expected channel vector norm, active RIS amplifier gain and uniform amplification
factor with practical `[0, 30]` dB bounds, system-level SINR coupling via
`HybridRISSystem.withAlpha`, and the outage optimization problems P1 and P2 of Arslan et al.
(`arXiv:2208.03582v1`) under standard Lean axioms.

## Main declarations

* `paPowerConsumption`, `elementOutputPower`, `paPowerConsumption_one_eff`,
  `paPowerConsumption_pos`, `paPowerConsumption_nonneg`, `paPowerConsumption_strictMono_Po`,
  `paPowerConsumption_strictAnti_nu`: PA power consumption `P_a = P_o / ν`, per-element output
  power `P_o = P_t^{RIS} / M`, and monotonicity properties.
* `expectedChannelVecNormSq`, `activeAmplifierGain`, `uniformActiveAlpha`,
  `activeAmplifierGain_sq_eq`, `activeAmplifierGain_sq_eq_uniformActiveAlpha`,
  `activeAmplifierGain_sq_expectedChannelVecNormSq`: expected squared norm `M * σ_h^2` of an
  i.i.d. `CN(0, σ_h^2)` channel vector on `Fin M → ℂ` and active RIS amplifier gain bounds.
* `gainDBToLinear`, `gainDBToLinear_zero`, `gainDBToLinear_thirty`, `gainDBToLinear_mem_Icc`,
  `HybridRISSystem.withAlpha`, `sinrOne_withAlpha_uniformActiveAlpha`,
  `sinrTwo_withAlpha_uniformActiveAlpha`, `defaultSystem_practicalGainDB_witness`: linear-to-dB
  gain conversion over `[0, 30]` dB (`[1, 1000]` linear) and coupling to user SINRs.
* `p1Feasible`, `mem_p1Feasible_iff`, `isLeast_p1Feasible_iff_isLeast_max`,
  `isMinOn_max_iff_p1Feasible`, `isMinOn_snd_p1Feasible_iff`: exact equivalence between the
  epigraph formulation P1 and minimax outage minimization.
* `isMinOn_max_of_antitoneOn_of_monotoneOn`, `isMinOn_abs_sub_of_antitoneOn_of_monotoneOn`,
  `eq_of_isMinOn_max_of_strict`, `eq_of_isMinOn_abs_sub_of_strict`,
  `isMinOn_max_iff_isMinOn_abs_sub_of_strict`, `exists_crossing_Icc_of_continuousOn`,
  `exists_unique_p1_p2_solution_Icc`: positive P1–P2 equivalence and uniqueness when user 1 and
  user 2 outage curves have opposite monotonicity and cross.
* `counterexample_p1_ne_p2_strictMono`, `counterexample_p1_ne_p2_unimodalSaturation`: explicit
  counterexamples showing that P1 and P2 disagree in general when both curves decrease or when the
  second user's outage curve exhibits unimodal saturation.

## Source correspondence

* **Section IV (`RIS Power Consumption and Amplification Factor`, `arXiv:2208.03582v1`)**:
  * Eq.: `paPowerConsumption`, `elementOutputPower`,
    `paPowerConsumption_one_eff`, `paPowerConsumption_pos`, `paPowerConsumption_nonneg`,
    `paPowerConsumption_strictMono_Po`, `paPowerConsumption_strictAnti_nu`.
  * Eq.: `expectedChannelVecNormSq`, `activeAmplifierGain`,
    `uniformActiveAlpha`, `activeAmplifierGain_nonneg`, `activeAmplifierGain_le_max`,
    `activeAmplifierGain_eq_max_of_ge`, `activeAmplifierGain_eq_sqrt_of_le`,
    `activeAmplifierGain_monotone_Po`, `activeAmplifierGain_sq_eq`,
    `activeAmplifierGain_sq_eq_uniformActiveAlpha`,
    `activeAmplifierGain_sq_expectedChannelVecNormSq`.
  * Practical `[0, 30]` dB gain bounds and SINR coupling: `gainDBToLinear`,
    `gainDBToLinear_zero`, `gainDBToLinear_thirty`, `gainDBToLinear_mem_Icc`,
    `HybridRISSystem.withAlpha`, `sinrOne_withAlpha_uniformActiveAlpha`,
    `sinrTwo_withAlpha_uniformActiveAlpha`, `defaultSystem_practicalGainDB_witness`.
* **Section IV-A (`Problem Formulation`, `arXiv:2208.03582v1`)**:
  * Eq.: `p1Feasible`, `mem_p1Feasible_iff`, `isLeast_p1Feasible_iff_isLeast_max`,
    `isMinOn_max_iff_p1Feasible`, `isMinOn_snd_p1Feasible_iff`.
  * Eq. and P1–P2 equivalence vs. counterexamples:
    `isMinOn_max_of_antitoneOn_of_monotoneOn`, `isMinOn_abs_sub_of_antitoneOn_of_monotoneOn`,
    `eq_of_isMinOn_max_of_strict`, `eq_of_isMinOn_abs_sub_of_strict`,
    `isMinOn_max_iff_isMinOn_abs_sub_of_strict`, `exists_crossing_Icc_of_continuousOn`,
    `exists_unique_p1_p2_solution_Icc`, `counterexample_p1_ne_p2_strictMono`,
    `counterexample_p1_ne_p2_unimodalSaturation`.

## Formalization Notes

* In `arXiv:2208.03582v1`, Section IV (prose following Eq.), the per-element
  active RIS output power is printed as `P_o = P_t^{RIS} / N` whereas `M` denotes the number of
  active elements (`N` denotes the passive elements, and the subsequent formula for `α` in Section
  IV uses `P_t^{RIS} / M`). `elementOutputPower` uses `M`.
* Substituting `P_o = P_t^{RIS} / M` and `E[‖h_k‖^2] = M * σ^2` into literal Eq.
  yields `P_t^{RIS} / (M^2 * P_t * σ^2)` (`activeAmplifierGain_sq_expectedChannelVecNormSq`),
  whereas Section IV (`main.tex:339`) writes `α = (P_t^{RIS} / M) / (P_t * C_h)` with a single
  factor of `M` (`uniformActiveAlpha`, `activeAmplifierGain_sq_eq_uniformActiveAlpha`).
* In `arXiv:2208.03582v1`, Section IV-A, Eqs.–, the minimax
  problem P1 is stated to be equivalent to minimizing the absolute outage difference P2. While
  this holds whenever the two outage curves are continuous with opposite strict monotonicity and
  cross (`exists_unique_p1_p2_solution_Icc`), `counterexample_p1_ne_p2_strictMono` and
  `counterexample_p1_ne_p2_unimodalSaturation` establish that P1 and P2 have distinct global
  minimizers in general.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2208_03582

/-! ### Amplifier Power Consumption Model -/

/-- Power consumption `P_a = P_o / ν` of a single active RIS element's power amplifier with
efficiency `nu` and output signal power `Po`. -/
def paPowerConsumption (nu Po : ℝ) : ℝ :=
  Po / nu

/-- Definitional unfolding lemma for `paPowerConsumption`. -/
theorem paPowerConsumption_def (nu Po : ℝ) :
    paPowerConsumption nu Po = Po / nu :=
  rfl

/-- Output signal power `P_o = P_t^{RIS} / M` per active RIS element under uniform power
allocation across `M` active elements. -/
def elementOutputPower (PtRIS : ℝ) (M : ℕ) : ℝ :=
  PtRIS / M

/-- Definitional unfolding lemma for `elementOutputPower`. -/
theorem elementOutputPower_def (PtRIS : ℝ) (M : ℕ) :
    elementOutputPower PtRIS M = PtRIS / M :=
  rfl

/-- Under unit PA efficiency (`nu = 1`), consumed power equals output signal power. -/
@[simp]
theorem paPowerConsumption_one_eff (Po : ℝ) :
    paPowerConsumption 1 Po = Po := by
  simp [paPowerConsumption_def]

/-- Positivity of `paPowerConsumption` for positive efficiency `nu` and positive output power
`Po`. -/
theorem paPowerConsumption_pos {nu Po : ℝ} (hnu : 0 < nu) (hPo : 0 < Po) :
    0 < paPowerConsumption nu Po := by
  rw [paPowerConsumption_def]
  exact div_pos hPo hnu

/-- Non-negativity of `paPowerConsumption` for non-negative `nu` and `Po`. -/
theorem paPowerConsumption_nonneg {nu Po : ℝ} (hnu : 0 ≤ nu) (hPo : 0 ≤ Po) :
    0 ≤ paPowerConsumption nu Po := by
  rw [paPowerConsumption_def]
  exact div_nonneg hPo hnu

/-- For any positive PA efficiency `nu`, `paPowerConsumption nu` is strictly increasing in output
power `Po`. -/
theorem paPowerConsumption_strictMono_Po {nu : ℝ} (hnu : 0 < nu) :
    StrictMono (paPowerConsumption nu) := by
  intro Po₁ Po₂ hlt
  rw [paPowerConsumption_def, paPowerConsumption_def]
  exact div_lt_div_of_pos_right hlt hnu

/-- Restriction of `paPowerConsumption_strictMono_Po` to non-negative output powers
`{Po : ℝ | 0 ≤ Po}`. -/
theorem paPowerConsumption_strictMonoOn_Po {nu : ℝ} (hnu : 0 < nu) :
    StrictMonoOn (paPowerConsumption nu) {Po : ℝ | 0 ≤ Po} :=
  (paPowerConsumption_strictMono_Po hnu).strictMonoOn _

/-- For any positive output power `Po`, `nu ↦ paPowerConsumption nu Po` is strictly decreasing on
positive PA efficiencies `{nu : ℝ | 0 < nu}`. -/
theorem paPowerConsumption_strictAnti_nu {Po : ℝ} (hPo : 0 < Po) :
    StrictAntiOn (fun nu ↦ paPowerConsumption nu Po) {nu : ℝ | 0 < nu} := by
  intro nu₁ hnu₁ nu₂ hnu₂ hlt
  simp only [Set.mem_ofPred_eq] at hnu₁ hnu₂
  dsimp only
  rw [paPowerConsumption_def, paPowerConsumption_def]
  exact div_lt_div_of_pos_left hPo hnu₁ hlt

/-- Non-negativity of per-element active RIS output power for non-negative `PtRIS`. -/
theorem elementOutputPower_nonneg {PtRIS : ℝ} (M : ℕ) (hPtRIS : 0 ≤ PtRIS) :
    0 ≤ elementOutputPower PtRIS M := by
  rw [elementOutputPower_def]
  exact div_nonneg hPtRIS (Nat.cast_nonneg M)

/-- Positivity of per-element active RIS output power for `0 < M` and `0 < PtRIS`. -/
theorem elementOutputPower_pos {PtRIS : ℝ} {M : ℕ} (hM : 0 < M) (hPtRIS : 0 < PtRIS) :
    0 < elementOutputPower PtRIS M := by
  rw [elementOutputPower_def]
  exact div_pos hPtRIS (Nat.cast_pos.mpr hM)

/-- Consumed PA power expressed in terms of total active RIS transmit power `PtRIS`, active element
count `M`, and PA efficiency `nu`. -/
theorem paPowerConsumption_elementOutputPower (nu PtRIS : ℝ) (M : ℕ) :
    paPowerConsumption nu (elementOutputPower PtRIS M) = PtRIS / (M * nu) := by
  rw [paPowerConsumption_def, elementOutputPower_def, div_div]

/-! ### Active RIS Amplifier Gain and Uniform Amplification Factor -/

/-- Expected squared Euclidean norm `E[‖h‖^2] = M * sigmaSq` of an `M`-element i.i.d.
`CN(0, sigmaSq)` channel vector (`0 ≤ sigmaSq`) under the product measure `Measure.pi`. -/
theorem expectedChannelVecNormSq (M : ℕ) {sigmaSq : ℝ} (hSigma : 0 ≤ sigmaSq) :
    ∫ h : Fin M → ℂ, ∑ m : Fin M, ‖h m‖ ^ 2
        ∂(Measure.pi fun _ : Fin M ↦ complexGaussianLaw sigmaSq) =
      (M : ℝ) * sigmaSq := by
  let μ : Measure (Fin M → ℂ) := Measure.pi fun _ : Fin M ↦ complexGaussianLaw sigmaSq
  have hLaw : ∀ m : Fin M, HasLaw (fun h : Fin M → ℂ ↦ h m) (complexGaussianLaw sigmaSq) μ :=
    fun m ↦ (measurePreserving_eval (fun _ : Fin M ↦ complexGaussianLaw sigmaSq) m).hasLaw
  have hIntBase : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (complexGaussianLaw sigmaSq) :=
    (memLp_norm_complexGaussianLaw sigmaSq 2 (by simp)).integrable_sq
  have hInt : ∀ m : Fin M, Integrable (fun h : Fin M → ℂ ↦ ‖h m‖ ^ 2) μ := fun m ↦
    (hLaw m).integrable_comp hIntBase
  have hTerm : ∀ m : Fin M, (∫ h : Fin M → ℂ, ‖h m‖ ^ 2 ∂μ) = sigmaSq := fun m ↦
    integral_norm_sq_of_hasLaw_complexGaussianLaw (hLaw m) hSigma
  have hSum : ∀ s : Finset (Fin M),
      (∫ h : Fin M → ℂ, ∑ m ∈ s, ‖h m‖ ^ 2 ∂μ) = (s.card : ℝ) * sigmaSq ∧
        Integrable (fun h : Fin M → ℂ ↦ ∑ m ∈ s, ‖h m‖ ^ 2) μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one]
      exact ⟨by rw [integral_add (hInt a) ih.2, ih.1, hTerm a]; ring, (hInt a).add ih.2⟩
  simpa using (hSum Finset.univ).1

/-- Active RIS amplifier amplitude gain `G = min (sqrt (Po / (Pt * expectedNormSq))) Gmax`
capped at the maximum amplifier gain `Gmax`. -/
def activeAmplifierGain (Po Pt expectedNormSq Gmax : ℝ) : ℝ :=
  min (Real.sqrt (Po / (Pt * expectedNormSq))) Gmax

/-- Definitional unfolding lemma for `activeAmplifierGain`. -/
theorem activeAmplifierGain_def (Po Pt expectedNormSq Gmax : ℝ) :
    activeAmplifierGain Po Pt expectedNormSq Gmax =
      min (Real.sqrt (Po / (Pt * expectedNormSq))) Gmax :=
  rfl

/-- Uniform active RIS power amplification factor `α = min (PtRIS / (M * Pt * chPow)) alphaMax`
across `M` active elements with per-user transmit power `Pt`, average channel power `chPow`, and
maximum power amplification `alphaMax`. -/
def uniformActiveAlpha (PtRIS Pt chPow alphaMax : ℝ) (M : ℕ) : ℝ :=
  min (PtRIS / (M * Pt * chPow)) alphaMax

/-- Definitional unfolding lemma for `uniformActiveAlpha`. -/
theorem uniformActiveAlpha_def (PtRIS Pt chPow alphaMax : ℝ) (M : ℕ) :
    uniformActiveAlpha PtRIS Pt chPow alphaMax M =
      min (PtRIS / (M * Pt * chPow)) alphaMax :=
  rfl

/-- Non-negativity of `activeAmplifierGain` whenever `0 ≤ Gmax`. -/
theorem activeAmplifierGain_nonneg {Po Pt expectedNormSq Gmax : ℝ} (hGmax : 0 ≤ Gmax) :
    0 ≤ activeAmplifierGain Po Pt expectedNormSq Gmax := by
  rw [activeAmplifierGain_def]
  exact le_min (Real.sqrt_nonneg _) hGmax

/-- Upper bound `activeAmplifierGain Po Pt expectedNormSq Gmax ≤ Gmax`. -/
theorem activeAmplifierGain_le_max (Po Pt expectedNormSq Gmax : ℝ) :
    activeAmplifierGain Po Pt expectedNormSq Gmax ≤ Gmax := by
  rw [activeAmplifierGain_def]
  exact min_le_right _ _

/-- Upper bound `activeAmplifierGain Po Pt expectedNormSq Gmax ≤ Real.sqrt (...)`. -/
theorem activeAmplifierGain_le_sqrt (Po Pt expectedNormSq Gmax : ℝ) :
    activeAmplifierGain Po Pt expectedNormSq Gmax ≤ Real.sqrt (Po / (Pt * expectedNormSq)) := by
  rw [activeAmplifierGain_def]
  exact min_le_left _ _

/-- Saturation regime where `activeAmplifierGain` attains its ceiling `Gmax`. -/
theorem activeAmplifierGain_eq_max_of_ge {Po Pt expectedNormSq Gmax : ℝ}
    (h : Gmax ≤ Real.sqrt (Po / (Pt * expectedNormSq))) :
    activeAmplifierGain Po Pt expectedNormSq Gmax = Gmax := by
  rw [activeAmplifierGain_def]
  exact min_eq_right h

/-- Unsaturated regime where `activeAmplifierGain` equals
`Real.sqrt (Po / (Pt * expectedNormSq))`. -/
theorem activeAmplifierGain_eq_sqrt_of_le {Po Pt expectedNormSq Gmax : ℝ}
    (h : Real.sqrt (Po / (Pt * expectedNormSq)) ≤ Gmax) :
    activeAmplifierGain Po Pt expectedNormSq Gmax = Real.sqrt (Po / (Pt * expectedNormSq)) := by
  rw [activeAmplifierGain_def]
  exact min_eq_left h

/-- Monotonicity of `activeAmplifierGain` in PA output power `Po` for non-negative `Pt` and
`expectedNormSq`. -/
theorem activeAmplifierGain_monotone_Po {Pt expectedNormSq Gmax : ℝ}
    (hPt : 0 ≤ Pt) (hNorm : 0 ≤ expectedNormSq) :
    Monotone (fun Po ↦ activeAmplifierGain Po Pt expectedNormSq Gmax) := by
  intro Po₁ Po₂ hPo
  dsimp only
  rw [activeAmplifierGain_def, activeAmplifierGain_def]
  refine min_le_min_right Gmax (Real.sqrt_le_sqrt ?_)
  exact div_le_div_of_nonneg_right hPo (mul_nonneg hPt hNorm)

/-- Squared amplifier gain identity `G^2 = min (Po / (Pt * chPow)) (Gmax^2)` for non-negative
parameters. -/
theorem activeAmplifierGain_sq_eq {Po Pt chPow Gmax : ℝ}
    (hPo : 0 ≤ Po) (hPt : 0 ≤ Pt) (hCh : 0 ≤ chPow) (hGmax : 0 ≤ Gmax) :
    activeAmplifierGain Po Pt chPow Gmax ^ 2 =
      min (Po / (Pt * chPow)) (Gmax ^ 2) := by
  rw [activeAmplifierGain_def]
  set r : ℝ := Real.sqrt (Po / (Pt * chPow))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrSq : r ^ 2 = Po / (Pt * chPow) :=
    Real.sq_sqrt (div_nonneg hPo (mul_nonneg hPt hCh))
  rcases le_total r Gmax with hle | hge
  · rw [min_eq_left hle, hrSq, min_eq_left]
    rw [← hrSq]
    exact pow_le_pow_left₀ hr hle 2
  · rw [min_eq_right hge, min_eq_right]
    rw [← hrSq]
    exact pow_le_pow_left₀ hGmax hge 2

/-- Setting `Po = elementOutputPower PtRIS M` and single-element channel power `chPow = sigmaSq`
in `activeAmplifierGain ^ 2` yields `uniformActiveAlpha PtRIS Pt sigmaSq (Gmax ^ 2) M`. -/
theorem activeAmplifierGain_sq_eq_uniformActiveAlpha {PtRIS Pt sigmaSq Gmax : ℝ} (M : ℕ)
    (hPtRIS : 0 ≤ PtRIS) (hPt : 0 ≤ Pt) (hSigma : 0 ≤ sigmaSq) (hGmax : 0 ≤ Gmax) :
    activeAmplifierGain (elementOutputPower PtRIS M) Pt sigmaSq Gmax ^ 2 =
      uniformActiveAlpha PtRIS Pt sigmaSq (Gmax ^ 2) M := by
  rw [elementOutputPower_def,
    activeAmplifierGain_sq_eq (div_nonneg hPtRIS (Nat.cast_nonneg M)) hPt hSigma hGmax,
    uniformActiveAlpha_def, div_div, mul_assoc]

/-- Setting `Po = elementOutputPower PtRIS M` and total vector norm squared `M * sigmaSq` in
`activeAmplifierGain ^ 2` yields `min (PtRIS / (M^2 * Pt * sigmaSq)) (Gmax^2)`. -/
theorem activeAmplifierGain_sq_vecNorm {PtRIS Pt sigmaSq Gmax : ℝ} (M : ℕ)
    (hPtRIS : 0 ≤ PtRIS) (hPt : 0 ≤ Pt) (hSigma : 0 ≤ sigmaSq) (hGmax : 0 ≤ Gmax) :
    activeAmplifierGain (elementOutputPower PtRIS M) Pt ((M : ℝ) * sigmaSq) Gmax ^ 2 =
      min (PtRIS / ((M : ℝ) ^ 2 * Pt * sigmaSq)) (Gmax ^ 2) := by
  rw [elementOutputPower_def,
    activeAmplifierGain_sq_eq (div_nonneg hPtRIS (Nat.cast_nonneg M)) hPt
      (mul_nonneg (Nat.cast_nonneg M) hSigma) hGmax,
    div_div]
  ring_nf

/-- Direct substitution of `expectedChannelVecNormSq` into `activeAmplifierGain ^ 2`. -/
theorem activeAmplifierGain_sq_expectedChannelVecNormSq {PtRIS Pt sigmaSq Gmax : ℝ} (M : ℕ)
    (hPtRIS : 0 ≤ PtRIS) (hPt : 0 ≤ Pt) (hSigma : 0 ≤ sigmaSq) (hGmax : 0 ≤ Gmax) :
    activeAmplifierGain (elementOutputPower PtRIS M) Pt
        (∫ h : Fin M → ℂ, ∑ m : Fin M, ‖h m‖ ^ 2
          ∂(Measure.pi fun _ : Fin M ↦ complexGaussianLaw sigmaSq)) Gmax ^ 2 =
      min (PtRIS / ((M : ℝ) ^ 2 * Pt * sigmaSq)) (Gmax ^ 2) := by
  rw [expectedChannelVecNormSq M hSigma]
  exact activeAmplifierGain_sq_vecNorm M hPtRIS hPt hSigma hGmax

/-- Non-negativity of `uniformActiveAlpha` for non-negative inputs. -/
theorem uniformActiveAlpha_nonneg {PtRIS Pt chPow alphaMax : ℝ} (M : ℕ)
    (hPtRIS : 0 ≤ PtRIS) (hPt : 0 ≤ Pt) (hCh : 0 ≤ chPow) (hMax : 0 ≤ alphaMax) :
    0 ≤ uniformActiveAlpha PtRIS Pt chPow alphaMax M := by
  rw [uniformActiveAlpha_def]
  exact le_min (div_nonneg hPtRIS (mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hPt) hCh)) hMax

/-- Upper bound `uniformActiveAlpha PtRIS Pt chPow alphaMax M ≤ alphaMax`. -/
theorem uniformActiveAlpha_le_max (PtRIS Pt chPow alphaMax : ℝ) (M : ℕ) :
    uniformActiveAlpha PtRIS Pt chPow alphaMax M ≤ alphaMax := by
  rw [uniformActiveAlpha_def]
  exact min_le_right _ _

/-- Monotonicity of `uniformActiveAlpha` in total active RIS power `PtRIS`. -/
theorem uniformActiveAlpha_monotone_PtRIS {Pt chPow alphaMax : ℝ} (M : ℕ)
    (hPt : 0 ≤ Pt) (hCh : 0 ≤ chPow) :
    Monotone (fun PtRIS ↦ uniformActiveAlpha PtRIS Pt chPow alphaMax M) := by
  intro P₁ P₂ hP
  dsimp only
  rw [uniformActiveAlpha_def, uniformActiveAlpha_def]
  refine min_le_min_right alphaMax (div_le_div_of_nonneg_right hP ?_)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hPt) hCh

/-! ### Practical `[0, 30]` dB Amplifier Gain Range and System SINR Coupling -/

/-- Converts an active RIS amplifier power gain in decibels `gdB` to linear scale
`10 ^ (gdB / 10)`. -/
def gainDBToLinear (gdB : ℝ) : ℝ :=
  (10 : ℝ) ^ (gdB / 10)

/-- Definitional unfolding lemma for `gainDBToLinear`. -/
theorem gainDBToLinear_def (gdB : ℝ) :
    gainDBToLinear gdB = (10 : ℝ) ^ (gdB / 10) :=
  rfl

/-- `0` dB corresponds to unit linear amplification `1`. -/
@[simp]
theorem gainDBToLinear_zero : gainDBToLinear 0 = 1 := by
  rw [gainDBToLinear_def]
  norm_num

/-- `30` dB corresponds to linear amplification `1000`. -/
@[simp]
theorem gainDBToLinear_thirty : gainDBToLinear 30 = 1000 := by
  rw [gainDBToLinear_def, show (30 : ℝ) / 10 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Positivity of `gainDBToLinear gdB` for all `gdB : ℝ`. -/
theorem gainDBToLinear_pos (gdB : ℝ) : 0 < gainDBToLinear gdB := by
  rw [gainDBToLinear_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Strict monotonicity of `gainDBToLinear` with respect to gain in dB. -/
theorem gainDBToLinear_strictMono : StrictMono gainDBToLinear := by
  intro a b hab
  rw [gainDBToLinear_def, gainDBToLinear_def]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- Practical `[0, 30]` dB amplifier gain range maps onto `[1, 1000]` in linear scale. -/
theorem gainDBToLinear_mem_Icc {gdB : ℝ} (h0 : 0 ≤ gdB) (h30 : gdB ≤ 30) :
    1 ≤ gainDBToLinear gdB ∧ gainDBToLinear gdB ≤ 1000 := by
  refine ⟨?_, ?_⟩
  · rw [← gainDBToLinear_zero]
    exact gainDBToLinear_strictMono.monotone h0
  · rw [← gainDBToLinear_thirty]
    exact gainDBToLinear_strictMono.monotone h30

/-- Returns a copy of `sys` with active RIS amplification factor set to `max alpha 0`. -/
def HybridRISSystem.withAlpha (sys : HybridRISSystem) (alpha : ℝ) : HybridRISSystem :=
  { sys with alpha := max alpha 0, hAlpha := le_max_right alpha 0 }

/-- Definitional unfolding lemma for `HybridRISSystem.withAlpha`. -/
theorem HybridRISSystem.withAlpha_def (sys : HybridRISSystem) (alpha : ℝ) :
    sys.withAlpha alpha = { sys with alpha := max alpha 0, hAlpha := le_max_right alpha 0 } :=
  rfl

/-- Amplification factor field of `sys.withAlpha alpha`. -/
@[simp]
theorem HybridRISSystem.withAlpha_alpha (sys : HybridRISSystem) (alpha : ℝ) :
    (sys.withAlpha alpha).alpha = max alpha 0 :=
  rfl

/-- For non-negative `alpha`, `(sys.withAlpha alpha).alpha = alpha`. -/
theorem HybridRISSystem.withAlpha_alpha_of_nonneg (sys : HybridRISSystem) {alpha : ℝ}
    (hAlpha : 0 ≤ alpha) :
    (sys.withAlpha alpha).alpha = alpha :=
  max_eq_left hAlpha

/-- Effective channel of user 1 under `sys.withAlpha alpha`. -/
theorem coherentUserOneChannel_withAlpha (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (alpha : ℝ) :
    coherentUserOneChannel (sys.withAlpha alpha) ch =
      ((Real.sqrt (max alpha 0) * ∑ m : Fin sys.M, ‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) +
        passiveCascadeSum ch.g1 (coherentPassiveBeta ch) ch.gBS :=
  rfl

/-- Effective channel of user 2 under `sys.withAlpha alpha`. -/
theorem coherentUserTwoChannel_withAlpha (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (alpha : ℝ) :
    coherentUserTwoChannel (sys.withAlpha alpha) ch =
      (Real.sqrt (max alpha 0) : ℂ) * activeCascadeSum ch.h2 (coherentActiveTheta ch) ch.hBS +
        ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ) :=
  rfl

/-- Total effective noise power under `sys.withAlpha alpha`. -/
theorem totalEffectiveNoisePower_withAlpha (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (alpha : ℝ) :
    totalEffectiveNoisePower (sys.withAlpha alpha) ch =
      sys.sigmaZSq * max alpha 0 * ∑ m : Fin sys.M, ‖ch.hBS m‖ ^ 2 + sys.W0 :=
  totalEffectiveNoisePower_eq (sys.withAlpha alpha) ch

/-- User 1 instantaneous SINR under `sys.withAlpha alpha`. -/
theorem sinrOne_withAlpha (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (alpha : ℝ) :
    sinrOne (sys.withAlpha alpha) ch =
      sys.Pt * ‖coherentUserOneChannel (sys.withAlpha alpha) ch‖ ^ 2 /
        (sys.Pt * ‖coherentUserTwoChannel (sys.withAlpha alpha) ch‖ ^ 2 +
          totalEffectiveNoisePower (sys.withAlpha alpha) ch) := by
  exact sinrOne_def (sys.withAlpha alpha) ch

/-- User 2 instantaneous SINR under `sys.withAlpha alpha`. -/
theorem sinrTwo_withAlpha (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (alpha : ℝ) :
    sinrTwo (sys.withAlpha alpha) ch =
      sys.Pt * ‖coherentUserTwoChannel (sys.withAlpha alpha) ch‖ ^ 2 /
        totalEffectiveNoisePower (sys.withAlpha alpha) ch := by
  exact sinrTwo_def (sys.withAlpha alpha) ch

/-- User 1 instantaneous SINR evaluated at the uniform active RIS amplification factor induced by
total active RIS transmit power `PtRIS`. -/
theorem sinrOne_withAlpha_uniformActiveAlpha (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) {PtRIS chPow alphaMax : ℝ}
    (hPtRIS : 0 ≤ PtRIS) (hCh : 0 ≤ chPow) (hMax : 0 ≤ alphaMax) :
    let α := uniformActiveAlpha PtRIS sys.Pt chPow alphaMax sys.M
    sinrOne (sys.withAlpha α) ch =
      sys.Pt *
          ‖((Real.sqrt α * ∑ m : Fin sys.M, ‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) +
            passiveCascadeSum ch.g1 (coherentPassiveBeta ch) ch.gBS‖ ^ 2 /
        (sys.Pt *
            ‖(Real.sqrt α : ℂ) * activeCascadeSum ch.h2 (coherentActiveTheta ch) ch.hBS +
              ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ)‖ ^ 2 +
          (sys.sigmaZSq * α * ∑ m : Fin sys.M, ‖ch.hBS m‖ ^ 2 + sys.W0)) := by
  intro α
  have hα : 0 ≤ α := uniformActiveAlpha_nonneg sys.M hPtRIS sys.hPt hCh hMax
  rw [sinrOne_withAlpha, coherentUserOneChannel_withAlpha, coherentUserTwoChannel_withAlpha,
    totalEffectiveNoisePower_withAlpha, max_eq_left hα]

/-- User 2 instantaneous SINR evaluated at the uniform active RIS amplification factor induced by
total active RIS transmit power `PtRIS`. -/
theorem sinrTwo_withAlpha_uniformActiveAlpha (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) {PtRIS chPow alphaMax : ℝ}
    (hPtRIS : 0 ≤ PtRIS) (hCh : 0 ≤ chPow) (hMax : 0 ≤ alphaMax) :
    let α := uniformActiveAlpha PtRIS sys.Pt chPow alphaMax sys.M
    sinrTwo (sys.withAlpha α) ch =
      sys.Pt *
          ‖(Real.sqrt α : ℂ) * activeCascadeSum ch.h2 (coherentActiveTheta ch) ch.hBS +
            ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ)‖ ^ 2 /
        (sys.sigmaZSq * α * ∑ m : Fin sys.M, ‖ch.hBS m‖ ^ 2 + sys.W0) := by
  intro α
  have hα : 0 ≤ α := uniformActiveAlpha_nonneg sys.M hPtRIS sys.hPt hCh hMax
  rw [sinrTwo_withAlpha, coherentUserTwoChannel_withAlpha, totalEffectiveNoisePower_withAlpha,
    max_eq_left hα]

private lemma defaultWitness_ch1_withAlpha_ne_zero (alpha : ℝ) :
    coherentUserOneChannel (defaultHybridRISSystem.withAlpha alpha) defaultChannelWitness ≠ 0 := by
  intro hZero
  have hRe := congrArg Complex.re hZero
  rw [coherentUserOneChannel_withAlpha] at hRe
  have hh1 : ∀ m, defaultChannelWitness.h1 m = 1 + Complex.I := fun _ ↦ rfl
  have hhBS : ∀ m, defaultChannelWitness.hBS m = 1 - Complex.I := fun _ ↦ rfl
  have hg1 : ∀ n, defaultChannelWitness.g1 n = 1 + 2 * Complex.I := fun _ ↦ rfl
  have hg2 : ∀ n, defaultChannelWitness.g2 n = 1 + Complex.I := fun _ ↦ rfl
  have hgBS : ∀ n, defaultChannelWitness.gBS n = 1 - Complex.I := fun _ ↦ rfl
  have hN : defaultHybridRISSystem.N = 512 := rfl
  have hProd : (1 + Complex.I) * (1 - Complex.I) = ((2 : ℝ) : ℂ) := by
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hBeta : ∀ n : Fin defaultHybridRISSystem.N,
      coherentPassiveBeta defaultChannelWitness n = 1 := fun n ↦ by
    rw [coherentPassiveBeta_def, hg2 n, hgBS n, hProd]
    exact coherentPhase_of_pos (by norm_num)
  have hProd2 : (1 + 2 * Complex.I) * (1 - Complex.I) = 3 + Complex.I := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hSum : passiveCascadeSum defaultChannelWitness.g1
      (coherentPassiveBeta defaultChannelWitness) defaultChannelWitness.gBS =
      ((defaultHybridRISSystem.N : ℝ) : ℂ) * (3 + Complex.I) := by
    rw [passiveCascadeSum_def]
    have hTerm : ∀ n : Fin defaultHybridRISSystem.N,
        defaultChannelWitness.g1 n * coherentPassiveBeta defaultChannelWitness n *
          defaultChannelWitness.gBS n = 3 + Complex.I := fun n ↦ by
      rw [hg1 n, hgBS n, hBeta n, mul_one]
      exact hProd2
    rw [Finset.sum_congr rfl fun n _ ↦ hTerm n, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hSum] at hRe
  simp_rw [hh1, hhBS] at hRe
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hRe
  rw [hN] at hRe
  have hRe' : Real.sqrt (max alpha 0) *
      ((defaultHybridRISSystem.M : ℝ) * (‖(1 + Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖)) +
      (512 : ℝ) * 3 = 0 := by
    simpa using hRe
  have hLeft : 0 ≤ Real.sqrt (max alpha 0) *
      ((defaultHybridRISSystem.M : ℝ) * (‖(1 + Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖)) := by
    positivity
  linarith

private lemma defaultWitness_ch2_withAlpha_ne_zero (alpha : ℝ) :
    coherentUserTwoChannel (defaultHybridRISSystem.withAlpha alpha) defaultChannelWitness ≠ 0 := by
  intro hZero
  have hRe := congrArg Complex.re hZero
  rw [coherentUserTwoChannel_withAlpha] at hRe
  have hh1 : ∀ m, defaultChannelWitness.h1 m = 1 + Complex.I := fun _ ↦ rfl
  have hh2 : ∀ m, defaultChannelWitness.h2 m = 1 + 2 * Complex.I := fun _ ↦ rfl
  have hhBS : ∀ m, defaultChannelWitness.hBS m = 1 - Complex.I := fun _ ↦ rfl
  have hg2 : ∀ n, defaultChannelWitness.g2 n = 1 + Complex.I := fun _ ↦ rfl
  have hgBS : ∀ n, defaultChannelWitness.gBS n = 1 - Complex.I := fun _ ↦ rfl
  have hN : defaultHybridRISSystem.N = 512 := rfl
  have hProd : (1 + Complex.I) * (1 - Complex.I) = ((2 : ℝ) : ℂ) := by
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hTheta : ∀ m : Fin defaultHybridRISSystem.M,
      coherentActiveTheta defaultChannelWitness m = 1 := fun m ↦ by
    rw [coherentActiveTheta_def, hh1 m, hhBS m, hProd]
    exact coherentPhase_of_pos (by norm_num)
  have hProd2 : (1 + 2 * Complex.I) * (1 - Complex.I) = 3 + Complex.I := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hSum : activeCascadeSum defaultChannelWitness.h2
      (coherentActiveTheta defaultChannelWitness) defaultChannelWitness.hBS =
      ((defaultHybridRISSystem.M : ℝ) : ℂ) * (3 + Complex.I) := by
    rw [activeCascadeSum_def]
    have hTerm : ∀ m : Fin defaultHybridRISSystem.M,
        defaultChannelWitness.h2 m * coherentActiveTheta defaultChannelWitness m *
          defaultChannelWitness.hBS m = 3 + Complex.I := fun m ↦ by
      rw [hh2 m, hhBS m, hTheta m, mul_one]
      exact hProd2
    rw [Finset.sum_congr rfl fun m _ ↦ hTerm m, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hSum] at hRe
  simp_rw [hg2, hgBS] at hRe
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hRe
  rw [hN] at hRe
  have hRe' : Real.sqrt (max alpha 0) * ((defaultHybridRISSystem.M : ℝ) * 3) +
      (512 : ℝ) * (‖(1 + Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖) = 0 := by
    simpa using hRe
  have hLeft : 0 ≤ Real.sqrt (max alpha 0) * ((defaultHybridRISSystem.M : ℝ) * 3) := by
    positivity
  have hNorm1 : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have hR := congrArg Complex.re h
    simp at hR
  have hNorm2 : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have hR := congrArg Complex.re h
    simp at hR
  have hRight : 0 < (512 : ℝ) * (‖(1 + Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖) :=
    mul_pos (by norm_num) (mul_pos (norm_pos_iff.mpr hNorm1) (norm_pos_iff.mpr hNorm2))
  linarith

/-- Non-degenerate instantiation on `defaultHybridRISSystem` and `defaultChannelWitness`: for any
practical amplifier gain `gdB ∈ [0, 30]` dB, the linear amplification factor lies in `[1, 1000]`
and both users achieve strictly positive instantaneous SINRs. -/
theorem defaultSystem_practicalGainDB_witness {gdB : ℝ} (h0 : 0 ≤ gdB) (h30 : gdB ≤ 30) :
    let sys := defaultHybridRISSystem.withAlpha (gainDBToLinear gdB)
    (1 ≤ sys.alpha ∧ sys.alpha ≤ 1000) ∧
      0 < sinrOne sys defaultChannelWitness ∧
      0 < sinrTwo sys defaultChannelWitness := by
  intro sys
  have hRange := gainDBToLinear_mem_Icc h0 h30
  have hAlphaNonneg : 0 ≤ gainDBToLinear gdB := (gainDBToLinear_pos gdB).le
  have hAlphaEq : sys.alpha = gainDBToLinear gdB :=
    HybridRISSystem.withAlpha_alpha_of_nonneg defaultHybridRISSystem hAlphaNonneg
  have hPt : 0 < defaultHybridRISSystem.Pt := Real.rpow_pos_of_pos (by norm_num) _
  have hW0 : 0 < defaultHybridRISSystem.W0 := Real.rpow_pos_of_pos (by norm_num) _
  have hNoise : 0 < totalEffectiveNoisePower sys defaultChannelWitness := by
    change 0 < totalEffectiveNoisePower (defaultHybridRISSystem.withAlpha (gainDBToLinear gdB))
      defaultChannelWitness
    rw [totalEffectiveNoisePower_withAlpha]
    have hAct : 0 ≤ defaultHybridRISSystem.sigmaZSq * max (gainDBToLinear gdB) 0 *
        ∑ m : Fin defaultHybridRISSystem.M, ‖defaultChannelWitness.hBS m‖ ^ 2 :=
      mul_nonneg (mul_nonneg defaultHybridRISSystem.hSigmaZSq (le_max_right _ _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  refine ⟨⟨hAlphaEq ▸ hRange.1, hAlphaEq ▸ hRange.2⟩, ?_, ?_⟩
  · change 0 < sinrOne (defaultHybridRISSystem.withAlpha (gainDBToLinear gdB)) defaultChannelWitness
    rw [sinrOne_withAlpha]
    have hNum : 0 < defaultHybridRISSystem.Pt *
        ‖coherentUserOneChannel (defaultHybridRISSystem.withAlpha (gainDBToLinear gdB))
          defaultChannelWitness‖ ^ 2 :=
      mul_pos hPt
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (defaultWitness_ch1_withAlpha_ne_zero _)))
    have hDen : 0 < defaultHybridRISSystem.Pt *
        ‖coherentUserTwoChannel (defaultHybridRISSystem.withAlpha (gainDBToLinear gdB))
          defaultChannelWitness‖ ^ 2 +
        totalEffectiveNoisePower (defaultHybridRISSystem.withAlpha (gainDBToLinear gdB))
          defaultChannelWitness :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg defaultHybridRISSystem.hPt (sq_nonneg _)) hNoise
    exact div_pos hNum hDen
  · change 0 < sinrTwo (defaultHybridRISSystem.withAlpha (gainDBToLinear gdB)) defaultChannelWitness
    rw [sinrTwo_withAlpha]
    have hNum : 0 < defaultHybridRISSystem.Pt *
        ‖coherentUserTwoChannel (defaultHybridRISSystem.withAlpha (gainDBToLinear gdB))
          defaultChannelWitness‖ ^ 2 :=
      mul_pos hPt
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (defaultWitness_ch2_withAlpha_ne_zero _)))
    exact div_pos hNum hNoise

/-! ### Epigraph Formulation of P1 and Minimax Equivalence -/

/-- Feasible set `{(P_t^{RIS}, Δ) | P_t^{RIS} ∈ S ∧ p1 P_t^{RIS} ≤ Δ ∧ p2 P_t^{RIS} ≤ Δ}` of
the epigraph optimization problem P1. -/
def p1Feasible (p1 p2 : ℝ → ℝ) (S : Set ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ S ∧ p1 x.1 ≤ x.2 ∧ p2 x.1 ≤ x.2}

/-- Definitional unfolding lemma for `p1Feasible`. -/
theorem p1Feasible_def (p1 p2 : ℝ → ℝ) (S : Set ℝ) :
    p1Feasible p1 p2 S = {x | x.1 ∈ S ∧ p1 x.1 ≤ x.2 ∧ p2 x.1 ≤ x.2} :=
  rfl

/-- Membership in `p1Feasible` characterized via `max (p1 x.1) (p2 x.1) ≤ x.2`. -/
@[simp]
theorem mem_p1Feasible_iff (p1 p2 : ℝ → ℝ) (S : Set ℝ) (x : ℝ × ℝ) :
    x ∈ p1Feasible p1 p2 S ↔ x.1 ∈ S ∧ max (p1 x.1) (p2 x.1) ≤ x.2 := by
  rw [p1Feasible_def, Set.mem_ofPred_eq, max_le_iff]

/-- Exact value equivalence between the epigraph problem P1 and minimax outage minimization over
`S`: `v` is the least achievable threshold `Δ` in `p1Feasible p1 p2 S` if and only if `v` is the
least value of `max (p1 p) (p2 p)` over `p ∈ S`. -/
theorem isLeast_p1Feasible_iff_isLeast_max (p1 p2 : ℝ → ℝ) (S : Set ℝ) (v : ℝ) :
    IsLeast (Prod.snd '' p1Feasible p1 p2 S) v ↔
      IsLeast ((fun p ↦ max (p1 p) (p2 p)) '' S) v := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hv⟩
    rcases (mem_p1Feasible_iff p1 p2 S x).mp hx with ⟨hx1, hmax⟩
    have hMem : max (p1 x.1) (p2 x.1) ∈ Prod.snd '' p1Feasible p1 p2 S :=
      ⟨(x.1, max (p1 x.1) (p2 x.1)), (mem_p1Feasible_iff _ _ _ _).mpr ⟨hx1, le_rfl⟩, rfl⟩
    have hEq : x.2 = max (p1 x.1) (p2 x.1) := le_antisymm (hv hMem) hmax
    refine ⟨⟨x.1, hx1, hEq.symm⟩, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    exact hv ⟨(p, max (p1 p) (p2 p)), (mem_p1Feasible_iff _ _ _ _).mpr ⟨hp, le_rfl⟩, rfl⟩
  · rintro ⟨⟨p, hp, rfl⟩, hv⟩
    refine ⟨⟨(p, max (p1 p) (p2 p)), (mem_p1Feasible_iff _ _ _ _).mpr ⟨hp, le_rfl⟩, rfl⟩, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rcases (mem_p1Feasible_iff p1 p2 S x).mp hx with ⟨hx1, hmax⟩
    exact (hv ⟨x.1, hx1, rfl⟩).trans hmax

/-- `IsMinOn (fun p ↦ max (p1 p) (p2 p)) S pStar` holds if and only if `max (p1 pStar) (p2 pStar)`
lower-bounds `x.2` for all `x ∈ p1Feasible p1 p2 S`. -/
theorem isMinOn_max_iff_forall_p1Feasible (p1 p2 : ℝ → ℝ) (S : Set ℝ) (pStar : ℝ) :
    IsMinOn (fun p ↦ max (p1 p) (p2 p)) S pStar ↔
      ∀ x ∈ p1Feasible p1 p2 S, max (p1 pStar) (p2 pStar) ≤ x.2 := by
  constructor
  · intro hMin x hx
    rcases (mem_p1Feasible_iff p1 p2 S x).mp hx with ⟨hx1, hmax⟩
    exact (hMin hx1).trans hmax
  · intro h p hp
    exact h (p, max (p1 p) (p2 p)) ((mem_p1Feasible_iff _ _ _ _).mpr ⟨hp, le_rfl⟩)

/-- Feasible minimizer characterization of P1: `pStar ∈ S` minimizes `max (p1 p) (p2 p)` on `S`
if and only if `pStar ∈ S` and `max (p1 pStar) (p2 pStar) ≤ x.2` for every `(p, Δ)` in
`p1Feasible p1 p2 S`. -/
theorem isMinOn_max_iff_p1Feasible (p1 p2 : ℝ → ℝ) (S : Set ℝ) (pStar : ℝ) :
    pStar ∈ S ∧ IsMinOn (fun p ↦ max (p1 p) (p2 p)) S pStar ↔
      (∀ x ∈ p1Feasible p1 p2 S, max (p1 pStar) (p2 pStar) ≤ x.2) ∧ pStar ∈ S := by
  rw [isMinOn_max_iff_forall_p1Feasible, and_comm]

/-- Full optimal pair characterization for P1: `(pStar, deltaStar)` is an optimal solution in
`p1Feasible p1 p2 S` if and only if `pStar ∈ S`, `deltaStar = max (p1 pStar) (p2 pStar)`, and
`pStar` minimizes `max (p1 p) (p2 p)` on `S`. -/
theorem isMinOn_snd_p1Feasible_iff (p1 p2 : ℝ → ℝ) (S : Set ℝ) (pStar deltaStar : ℝ) :
    (pStar, deltaStar) ∈ p1Feasible p1 p2 S ∧
        IsMinOn Prod.snd (p1Feasible p1 p2 S) (pStar, deltaStar) ↔
      pStar ∈ S ∧ deltaStar = max (p1 pStar) (p2 pStar) ∧
        IsMinOn (fun p ↦ max (p1 p) (p2 p)) S pStar := by
  constructor
  · rintro ⟨hMem, hMin⟩
    rcases (mem_p1Feasible_iff p1 p2 S (pStar, deltaStar)).mp hMem with ⟨hpStar, hmax⟩
    have hMemMax : (pStar, max (p1 pStar) (p2 pStar)) ∈ p1Feasible p1 p2 S :=
      (mem_p1Feasible_iff _ _ _ _).mpr ⟨hpStar, le_rfl⟩
    have hEq : deltaStar = max (p1 pStar) (p2 pStar) := le_antisymm (hMin hMemMax) hmax
    refine ⟨hpStar, hEq, fun p hp ↦ ?_⟩
    have hpMem : (p, max (p1 p) (p2 p)) ∈ p1Feasible p1 p2 S :=
      (mem_p1Feasible_iff _ _ _ _).mpr ⟨hp, le_rfl⟩
    change max (p1 pStar) (p2 pStar) ≤ max (p1 p) (p2 p)
    rw [← hEq]
    exact hMin hpMem
  · rintro ⟨hpStar, rfl, hMin⟩
    refine ⟨(mem_p1Feasible_iff _ _ _ _).mpr ⟨hpStar, le_rfl⟩, fun x hx ↦ ?_⟩
    rcases (mem_p1Feasible_iff p1 p2 S x).mp hx with ⟨hx1, hmax⟩
    exact (hMin hx1).trans hmax

/-! ### Positive P1–P2 Equivalence Under Opposite Monotonicity and Crossing -/

/-- When `p1` is antitone on `S`, `p2` is monotone on `S`, and `p1 pStar = p2 pStar` at
`pStar ∈ S`, `pStar` minimizes `max (p1 p) (p2 p)` over `S`. -/
theorem isMinOn_max_of_antitoneOn_of_monotoneOn {p1 p2 : ℝ → ℝ} {S : Set ℝ} {pStar : ℝ}
    (hpStar : pStar ∈ S) (h1 : AntitoneOn p1 S) (h2 : MonotoneOn p2 S)
    (hCross : p1 pStar = p2 pStar) :
    IsMinOn (fun p ↦ max (p1 p) (p2 p)) S pStar := by
  intro p hp
  change max (p1 pStar) (p2 pStar) ≤ max (p1 p) (p2 p)
  rcases le_total p pStar with hle | hge
  · have hp1 : p1 pStar ≤ p1 p := h1 hp hpStar hle
    have hmaxStar : max (p1 pStar) (p2 pStar) = p1 pStar := max_eq_left hCross.symm.le
    rw [hmaxStar]
    exact hp1.trans (le_max_left _ _)
  · have hp2 : p2 pStar ≤ p2 p := h2 hpStar hp hge
    have hmaxStar : max (p1 pStar) (p2 pStar) = p2 pStar := max_eq_right hCross.le
    rw [hmaxStar]
    exact hp2.trans (le_max_right _ _)

/-- When `p1` is antitone on `S`, `p2` is monotone on `S`, and `p1 pStar = p2 pStar` at
`pStar ∈ S`, `pStar` minimizes `|p1 p - p2 p|` over `S` with minimum value `0`. -/
theorem isMinOn_abs_sub_of_antitoneOn_of_monotoneOn {p1 p2 : ℝ → ℝ} {S : Set ℝ} {pStar : ℝ}
    (hpStar : pStar ∈ S) (h1 : AntitoneOn p1 S) (h2 : MonotoneOn p2 S)
    (hCross : p1 pStar = p2 pStar) :
    IsMinOn (fun p ↦ |p1 p - p2 p|) S pStar := by
  intro p hp
  change |p1 pStar - p2 pStar| ≤ |p1 p - p2 p|
  rw [hCross, sub_self, abs_zero]
  rcases le_total p pStar with hle | hge
  · have hp1 : p1 pStar ≤ p1 p := h1 hp hpStar hle
    have hp2 : p2 p ≤ p2 pStar := h2 hp hpStar hle
    exact (sub_nonneg.mpr (by linarith)).trans (le_abs_self _)
  · have hp1 : p1 p ≤ p1 pStar := h1 hpStar hp hge
    have hp2 : p2 pStar ≤ p2 p := h2 hpStar hp hge
    have hNonneg : 0 ≤ -(p1 p - p2 p) := by linarith
    exact hNonneg.trans (neg_le_abs _)

/-- Under strict opposite monotonicity (`StrictAntiOn p1 S`, `StrictMonoOn p2 S`) and a crossing
`p1 pStar = p2 pStar` in `S`, `pStar` is the unique minimizer of P1 on `S`. -/
theorem eq_of_isMinOn_max_of_strict {p1 p2 : ℝ → ℝ} {S : Set ℝ} {pStar p : ℝ}
    (hpStar : pStar ∈ S) (h1 : StrictAntiOn p1 S) (h2 : StrictMonoOn p2 S)
    (hCross : p1 pStar = p2 pStar) (hp : p ∈ S)
    (hMin : IsMinOn (fun q ↦ max (p1 q) (p2 q)) S p) :
    p = pStar := by
  have hle : max (p1 p) (p2 p) ≤ max (p1 pStar) (p2 pStar) := hMin hpStar
  have hmaxStar : max (p1 pStar) (p2 pStar) = p1 pStar := max_eq_left hCross.symm.le
  rcases lt_trichotomy p pStar with hlt | rfl | hgt
  · have hp1 : p1 pStar < p1 p := h1 hp hpStar hlt
    have hle1 : p1 p ≤ max (p1 p) (p2 p) := le_max_left _ _
    linarith
  · rfl
  · have hp2 : p2 pStar < p2 p := h2 hpStar hp hgt
    have hle2 : p2 p ≤ max (p1 p) (p2 p) := le_max_right _ _
    linarith

/-- Under strict opposite monotonicity (`StrictAntiOn p1 S`, `StrictMonoOn p2 S`) and a crossing
`p1 pStar = p2 pStar` in `S`, `pStar` is the unique minimizer of P2 on `S`. -/
theorem eq_of_isMinOn_abs_sub_of_strict {p1 p2 : ℝ → ℝ} {S : Set ℝ} {pStar p : ℝ}
    (hpStar : pStar ∈ S) (h1 : StrictAntiOn p1 S) (h2 : StrictMonoOn p2 S)
    (hCross : p1 pStar = p2 pStar) (hp : p ∈ S)
    (hMin : IsMinOn (fun q ↦ |p1 q - p2 q|) S p) :
    p = pStar := by
  have hle : |p1 p - p2 p| ≤ |p1 pStar - p2 pStar| := hMin hpStar
  rw [hCross, sub_self, abs_zero] at hle
  have hEq : p1 p = p2 p := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  rcases lt_trichotomy p pStar with hlt | rfl | hgt
  · have hp1 : p1 pStar < p1 p := h1 hp hpStar hlt
    have hp2 : p2 p < p2 pStar := h2 hp hpStar hlt
    linarith
  · rfl
  · have hp1 : p1 p < p1 pStar := h1 hpStar hp hgt
    have hp2 : p2 pStar < p2 p := h2 hpStar hp hgt
    linarith

/-- Exact equivalence between P1 and P2 minimizers on `S` when `p1` is strictly antitone, `p2` is
strictly monotone, and `p1 pStar = p2 pStar` at `pStar ∈ S`. -/
theorem isMinOn_max_iff_isMinOn_abs_sub_of_strict {p1 p2 : ℝ → ℝ} {S : Set ℝ} {pStar p : ℝ}
    (hpStar : pStar ∈ S) (h1 : StrictAntiOn p1 S) (h2 : StrictMonoOn p2 S)
    (hCross : p1 pStar = p2 pStar) (hp : p ∈ S) :
    IsMinOn (fun q ↦ max (p1 q) (p2 q)) S p ↔
      IsMinOn (fun q ↦ |p1 q - p2 q|) S p := by
  constructor
  · intro hMin
    rcases eq_of_isMinOn_max_of_strict hpStar h1 h2 hCross hp hMin with rfl
    exact isMinOn_abs_sub_of_antitoneOn_of_monotoneOn
      hpStar h1.antitoneOn h2.monotoneOn hCross
  · intro hMin
    rcases eq_of_isMinOn_abs_sub_of_strict hpStar h1 h2 hCross hp hMin with rfl
    exact isMinOn_max_of_antitoneOn_of_monotoneOn
      hpStar h1.antitoneOn h2.monotoneOn hCross

/-- Intermediate Value Theorem existence of a crossing point `pStar ∈ Set.Icc a b` where
`p1 pStar = p2 pStar` whenever `p1` and `p2` are continuous on `[a, b]` with `p2 a ≤ p1 a` and
`p1 b ≤ p2 b`. -/
theorem exists_crossing_Icc_of_continuousOn {a b : ℝ} (hab : a ≤ b) {p1 p2 : ℝ → ℝ}
    (hp1 : ContinuousOn p1 (Set.Icc a b)) (hp2 : ContinuousOn p2 (Set.Icc a b))
    (ha : p2 a ≤ p1 a) (hb : p1 b ≤ p2 b) :
    ∃ pStar ∈ Set.Icc a b, p1 pStar = p2 pStar := by
  obtain ⟨pStar, hpStar, heq⟩ := isPreconnected_Icc.intermediate_value₂
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hp2 hp1 ha hb
  exact ⟨pStar, hpStar, heq.symm⟩

/-- Joint existence and uniqueness of the simultaneous P1 and P2 optimal power `pStar ∈ [a, b]`
for continuous, strictly opposite-monotone outage curves with boundary sign reversal. -/
theorem exists_unique_p1_p2_solution_Icc {a b : ℝ} (hab : a ≤ b) {p1 p2 : ℝ → ℝ}
    (hp1 : ContinuousOn p1 (Set.Icc a b)) (hp2 : ContinuousOn p2 (Set.Icc a b))
    (h1 : StrictAntiOn p1 (Set.Icc a b)) (h2 : StrictMonoOn p2 (Set.Icc a b))
    (ha : p2 a ≤ p1 a) (hb : p1 b ≤ p2 b) :
    ∃! pStar, pStar ∈ Set.Icc a b ∧
      IsMinOn (fun p ↦ max (p1 p) (p2 p)) (Set.Icc a b) pStar ∧
      IsMinOn (fun p ↦ |p1 p - p2 p|) (Set.Icc a b) pStar := by
  obtain ⟨pStar, hpStar, hCross⟩ := exists_crossing_Icc_of_continuousOn hab hp1 hp2 ha hb
  refine ⟨pStar, ⟨hpStar,
    isMinOn_max_of_antitoneOn_of_monotoneOn hpStar h1.antitoneOn h2.monotoneOn hCross,
    isMinOn_abs_sub_of_antitoneOn_of_monotoneOn hpStar h1.antitoneOn h2.monotoneOn hCross⟩,
    fun p ⟨hp, hMinMax, _⟩ ↦ eq_of_isMinOn_max_of_strict hpStar h1 h2 hCross hp hMinMax⟩

/-! ### General Non-Equivalence Counterexamples Between P1 and P2 -/

/-- Algebraic counterexample showing P1 and P2 have disjoint unique global minimizers when both
outage curves are strictly decreasing: on `S = [1, 2]` with `p1 x = 1 - (x - 1) / 2` and
`p2 x = 2 - x` (taking values in `[0, 1]`), `x = 1` uniquely minimizes P2 (`|p1 x - p2 x|`),
whereas `x = 2` uniquely minimizes P1 (`max (p1 x) (p2 x)`). -/
theorem counterexample_p1_ne_p2_strictMono :
    let S : Set ℝ := Set.Icc 1 2
    let p1 : ℝ → ℝ := fun x ↦ 1 - (x - 1) / 2
    let p2 : ℝ → ℝ := fun x ↦ 2 - x
    (∀ x ∈ S, p1 x ∈ Set.Icc 0 1 ∧ p2 x ∈ Set.Icc 0 1) ∧
      (1 : ℝ) ∈ S ∧
      (2 : ℝ) ∈ S ∧
      (∀ x ∈ S, IsMinOn (fun y ↦ |p1 y - p2 y|) S x ↔ x = 1) ∧
      (∀ x ∈ S, IsMinOn (fun y ↦ max (p1 y) (p2 y)) S x ↔ x = 2) ∧
      max (p1 2) (p2 2) < max (p1 1) (p2 1) := by
  intro S p1 p2
  dsimp only [S, p1, p2]
  refine ⟨fun x hx ↦ ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩,
      ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩⟩,
    ⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩, ?_, ?_, by norm_num⟩
  · intro x hx
    constructor
    · intro hMin
      have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
      have hle : |(1 - (x - 1) / 2) - (2 - x)| ≤ |(1 - ((1 : ℝ) - 1) / 2) - (2 - 1)| := hMin h1
      have hZero : |(1 - ((1 : ℝ) - 1) / 2) - (2 - 1)| = 0 := by norm_num
      have hAbs : |(1 - (x - 1) / 2) - (2 - x)| = (x - 1) / 2 := by
        rw [show (1 - (x - 1) / 2) - (2 - x) = (x - 1) / 2 by ring,
          abs_of_nonneg (by linarith [hx.1])]
      rw [hAbs, hZero] at hle
      linarith [hx.1]
    · rintro rfl y _
      change |(1 - ((1 : ℝ) - 1) / 2) - (2 - 1)| ≤ |(1 - (y - 1) / 2) - (2 - y)|
      have hZero : |(1 - ((1 : ℝ) - 1) / 2) - (2 - 1)| = 0 := by norm_num
      rw [hZero]
      exact abs_nonneg _
  · intro x hx
    constructor
    · intro hMin
      have h2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
      have hle : max (1 - (x - 1) / 2) (2 - x) ≤ max (1 - ((2 : ℝ) - 1) / 2) (2 - 2) := hMin h2
      have hVal2 : max (1 - ((2 : ℝ) - 1) / 2) (2 - 2) = 1 / 2 := by norm_num
      have hValX : max (1 - (x - 1) / 2) (2 - x) = 1 - (x - 1) / 2 :=
        max_eq_left (by linarith [hx.1])
      rw [hValX, hVal2] at hle
      linarith [hx.2]
    · rintro rfl y hy
      change max (1 - ((2 : ℝ) - 1) / 2) (2 - 2) ≤ max (1 - (y - 1) / 2) (2 - y)
      have hVal2 : max (1 - ((2 : ℝ) - 1) / 2) (2 - 2) = 1 / 2 := by norm_num
      have hValY : max (1 - (y - 1) / 2) (2 - y) = 1 - (y - 1) / 2 :=
        max_eq_left (by linarith [hy.1])
      rw [hVal2, hValY]
      linarith [hy.2]

/-- Algebraic counterexample modeling unimodal saturation on a positive interval `S = [1, 3]`: with
`p1 x = (3 - x) / 4` (strictly decreasing from `1/2` to `0`) and `p2 x = (x - 1) * (3 - x) / 2`
(unimodal, rising to `1/2` at `x = 2` and returning to `0` at `x = 3`), the interior crossing
`x = 3 / 2` minimizes P2 (`|p1 (3/2) - p2 (3/2)| = 0`) while being strictly suboptimal for P1
(`max (p1 3) (p2 3) = 0 < 3 / 8 = max (p1 (3/2)) (p2 (3/2))`). -/
theorem counterexample_p1_ne_p2_unimodalSaturation :
    let S : Set ℝ := Set.Icc 1 3
    let p1 : ℝ → ℝ := fun x ↦ (3 - x) / 4
    let p2 : ℝ → ℝ := fun x ↦ (x - 1) * (3 - x) / 2
    (∀ x ∈ S, p1 x ∈ Set.Icc 0 1 ∧ p2 x ∈ Set.Icc 0 1) ∧
      (3 / 2 : ℝ) ∈ S ∧
      (3 : ℝ) ∈ S ∧
      IsMinOn (fun x ↦ |p1 x - p2 x|) S (3 / 2) ∧
      max (p1 3) (p2 3) < max (p1 (3 / 2)) (p2 (3 / 2)) ∧
      ¬ IsMinOn (fun x ↦ max (p1 x) (p2 x)) S (3 / 2) := by
  intro S p1 p2
  dsimp only [S, p1, p2]
  refine ⟨fun x hx ↦ ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩, ?_⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, by norm_num, ?_⟩
  · refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) (by norm_num), ?_⟩
    have hSq : 0 ≤ (x - 2) ^ 2 := sq_nonneg (x - 2)
    have hPoly : (x - 1) * (3 - x) / 2 = 1 / 2 - (x - 2) ^ 2 / 2 := by ring
    linarith
  · intro x _
    change |(3 - (3 / 2 : ℝ)) / 4 - ((3 / 2 : ℝ) - 1) * (3 - 3 / 2) / 2| ≤
      |(3 - x) / 4 - (x - 1) * (3 - x) / 2|
    have hZero : |(3 - (3 / 2 : ℝ)) / 4 - ((3 / 2 : ℝ) - 1) * (3 - 3 / 2) / 2| = 0 := by norm_num
    rw [hZero]
    exact abs_nonneg _
  · intro hMin
    have hle : max ((3 - (3 / 2 : ℝ)) / 4) (((3 / 2 : ℝ) - 1) * (3 - 3 / 2) / 2) ≤
        max ((3 - (3 : ℝ)) / 4) (((3 : ℝ) - 1) * (3 - 3) / 2) :=
      hMin ⟨by norm_num, by norm_num⟩
    norm_num at hle

end Papers.arxiv_2208_03582
