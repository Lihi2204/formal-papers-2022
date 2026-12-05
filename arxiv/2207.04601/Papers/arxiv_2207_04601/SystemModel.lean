module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Hao Xu, Xujie Zang,
   Hongwen Yang, "Some Discussions on PHY Security in DF Relay", arXiv:2207.04601 (v1),
   https://arxiv.org/abs/2207.04601. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.Probability.Distributions.ExponentialThreshold
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Decode-and-Forward Relay Wiretap System Model

This module formalizes Section II and the outage probability definitions of Section III of
Chongjun Ouyang, Hao Xu, Xujie Zang, and Hongwen Yang, *Some Discussions on PHY Security in DF
Relay* (`arXiv:2207.04601v1`).

## Main declarations

* `Papers.«arxiv-2207.04601».DFLink`: index type `{sr, rd, se, re}` for the four wireless links.
* `Papers.«arxiv-2207.04601».avgSNR`, `Papers.«arxiv-2207.04601».channelCapacity`,
  `Papers.«arxiv-2207.04601».linkSecrecyCapacity`: average equal-power link SNR and Shannon/wiretap
  link capacities (linked to `InformationTheory.complexAWGNCapacityBits`).
* `Papers.«arxiv-2207.04601».secrecyCapacitySR1`, `secrecyCapacityRD1`,
  `secrecyCapacityI`, `conventionalCapacityI`: Case I secrecy capacity and the conventional formula
  from literature, plus `secrecyCapacityI_ne_conventionalCapacityI` proving they differ.
* `Papers.«arxiv-2207.04601».secrecyCapacitySR2`, `secrecyCapacityRD2`, `secrecyCapacityII`:
  Case II secrecy capacities.
* `Papers.«arxiv-2207.04601».secrecyCapacitySR3`, `secrecyCapacityRD3`, `secrecyCapacityIII`:
  Case III secrecy capacities.
* `Papers.«arxiv-2207.04601».sopI`, `sopII`, `sopIII`: secrecy outage probabilities for Cases
  I–III.
* `Papers.«arxiv-2207.04601».hasLaw_normSq_rayleigh`,
  `Papers.«arxiv-2207.04601».iIndepFun_rayleigh`,
  `Papers.«arxiv-2207.04601».iIndepFun_normSq_rayleigh`: derivation of unit-rate exponential
  power gains and joint independence from `properComplexGaussianMeasure 0 1`.

## Source correspondence

`conference_101719.tex` (`arXiv:2207.04601v1`):
* `\label{sec2}` (System Model, Eq. (1)): `DFLink`, `avgSNR`, `channelCapacity`,
  `linkSecrecyCapacity`.
* `\label{sec3a}` (Case I, Eqs. (2)–(5)): `secrecyCapacityRD1`, `secrecyCapacitySR1`,
  `secrecyCapacityI`, `conventionalCapacityI`, `conventionalCapacityI_eq_min`,
  `secrecyCapacityI_ne_conventionalCapacityI`.
* `\label{sec3b}` (Case II, Eq. (6)): `secrecyCapacitySR2`, `secrecyCapacityRD2`,
  `secrecyCapacityII`.
* `\label{sec3c}` (Case III, Eq. (7)): `secrecyCapacitySR3`, `secrecyCapacityRD3`,
  `secrecyCapacityIII`.
* `\label{sec4}` (Eq. (8)): `sopI`, `sopII`, `sopIII`.
-/

public section

namespace Papers.arxiv_2207_04601

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder

/-- Wireless links in the four-node decode-and-forward relay wiretap network (source `S`, relay
`R`, destination `D`, eavesdropper `E`). -/
inductive DFLink : Type
  | sr
  | rd
  | se
  | re
  deriving DecidableEq, Repr

/-- Finite type instance for `DFLink`. -/
instance instFintypeDFLink : Fintype DFLink :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | 0 => .sr
        | 1 => .rd
        | 2 => .se
        | 3 => .re
      invFun := fun
        | .sr => 0
        | .rd => 1
        | .se => 2
        | .re => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun l ↦ by cases l <;> rfl }

/-- `DFLink` has cardinality `4`. -/
@[simp]
theorem card_dfLink : Fintype.card DFLink = 4 := by
  have h : (DFLink ≃ Fin 4) :=
    { toFun := fun
        | .sr => 0
        | .rd => 1
        | .se => 2
        | .re => 3
      invFun := fun
        | 0 => .sr
        | 1 => .rd
        | 2 => .se
        | 3 => .re
      left_inv := fun l ↦ by cases l <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [Fintype.card_congr h, Fintype.card_fin]

/-- Average equal-power link SNR `P / (2 * σSq)` when total transmit power `P` is split equally
between the source `S` and relay `R`. -/
noncomputable def avgSNR (P σSq : ℝ) : ℝ :=
  P / (2 * σSq)

/-- Definitional unfolding of `avgSNR`. -/
theorem avgSNR_def (P σSq : ℝ) : avgSNR P σSq = P / (2 * σSq) := by
  rfl

/-- `avgSNR` is strictly positive when `0 < P` and `0 < σSq`. -/
theorem avgSNR_pos {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) : 0 < avgSNR P σSq := by
  rw [avgSNR_def]
  positivity

/-- Channel capacity (in bits per channel use) `log₂(1 + γ * ‖h‖²)` for mean SNR `γ` and
complex Rayleigh channel gain `h`. -/
noncomputable def channelCapacity (γ : ℝ) (h : ℂ) : ℝ :=
  Real.logb 2 (1 + γ * ‖h‖ ^ 2)

/-- Definitional unfolding of `channelCapacity`. -/
theorem channelCapacity_def (γ : ℝ) (h : ℂ) :
    channelCapacity γ h = Real.logb 2 (1 + γ * ‖h‖ ^ 2) := by
  rfl

/-- `channelCapacity` agrees with `InformationTheory.complexAWGNCapacityBits` at power budget `γ`
and unit noise variance. -/
theorem channelCapacity_eq_complexAWGNCapacityBits (γ : ℝ) (h : ℂ) :
    channelCapacity γ h = InformationTheory.complexAWGNCapacityBits h γ 1 := by
  rw [channelCapacity_def, InformationTheory.complexAWGNCapacityBits_def, div_one]

/-- Under equal power splitting (`P / 2` per transmitter) and receiver noise variance `σSq`,
`channelCapacity (avgSNR P σSq) h` equals `InformationTheory.complexAWGNCapacityBits h (P / 2) σSq`.
-/
theorem channelCapacity_avgSNR_eq_complexAWGNCapacityBits (P σSq : ℝ) (h : ℂ) :
    channelCapacity (avgSNR P σSq) h =
      InformationTheory.complexAWGNCapacityBits h (P / 2) σSq := by
  rw [channelCapacity_def, avgSNR_def, InformationTheory.complexAWGNCapacityBits_def]
  congr 2
  ring

/-- `channelCapacity` is nonnegative when `0 ≤ γ`. -/
theorem channelCapacity_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (h : ℂ) : 0 ≤ channelCapacity γ h := by
  rw [channelCapacity_eq_complexAWGNCapacityBits]
  exact InformationTheory.complexAWGNCapacityBits_nonneg hγ zero_le_one

/-- Gaussian wiretap link secrecy capacity `max (log₂((1 + γ_M * ‖h_M‖²) / (1 + γ_E * ‖h_E‖²))) 0`.
-/
noncomputable def linkSecrecyCapacity (γMain γEve : ℝ) (hMain hEve : ℂ) : ℝ :=
  max (Real.logb 2 ((1 + γMain * ‖hMain‖ ^ 2) / (1 + γEve * ‖hEve‖ ^ 2))) 0

/-- Definitional unfolding of `linkSecrecyCapacity`. -/
theorem linkSecrecyCapacity_def (γMain γEve : ℝ) (hMain hEve : ℂ) :
    linkSecrecyCapacity γMain γEve hMain hEve =
      max (Real.logb 2 ((1 + γMain * ‖hMain‖ ^ 2) / (1 + γEve * ‖hEve‖ ^ 2))) 0 := by
  rfl

/-- `linkSecrecyCapacity` is always nonnegative. -/
theorem linkSecrecyCapacity_nonneg (γMain γEve : ℝ) (hMain hEve : ℂ) :
    0 ≤ linkSecrecyCapacity γMain γEve hMain hEve := by
  rw [linkSecrecyCapacity_def]
  exact le_max_right _ _

/-- `linkSecrecyCapacity` equals `max (channelCapacity γMain hMain - channelCapacity γEve hEve) 0`
when `0 ≤ γMain` and `0 ≤ γEve`. -/
theorem linkSecrecyCapacity_eq_sub {γMain γEve : ℝ} (hM : 0 ≤ γMain) (hE : 0 ≤ γEve)
    (hMain hEve : ℂ) :
    linkSecrecyCapacity γMain γEve hMain hEve =
      max (channelCapacity γMain hMain - channelCapacity γEve hEve) 0 := by
  have hm : 0 < 1 + γMain * ‖hMain‖ ^ 2 := by positivity
  have he : 0 < 1 + γEve * ‖hEve‖ ^ 2 := by positivity
  rw [linkSecrecyCapacity_def, channelCapacity_def, channelCapacity_def,
    Real.logb_div hm.ne' he.ne']

/-- When the eavesdropper link is absent (`γEve = 0`, `hEve = 0`), `linkSecrecyCapacity` reduces to
`channelCapacity`. -/
@[simp]
theorem linkSecrecyCapacity_zero_eve {γMain : ℝ} (hM : 0 ≤ γMain) (hMain : ℂ) :
    linkSecrecyCapacity γMain 0 hMain 0 = channelCapacity γMain hMain := by
  rw [linkSecrecyCapacity_eq_sub hM le_rfl]
  have hzero : channelCapacity 0 (0 : ℂ) = 0 := by
    simp [channelCapacity_def]
  rw [hzero, sub_zero, max_eq_left (channelCapacity_nonneg hM hMain)]

/-! ### Case I: Eavesdropper overhears Relay (R) only -/

/-- R-D link secrecy capacity in Case I. -/
noncomputable def secrecyCapacityRD1 (γD γE : ℝ) (h : DFLink → ℂ) : ℝ :=
  linkSecrecyCapacity γD γE (h DFLink.rd) (h DFLink.re)

/-- Definitional unfolding of `secrecyCapacityRD1`. -/
theorem secrecyCapacityRD1_def (γD γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacityRD1 γD γE h = linkSecrecyCapacity γD γE (h DFLink.rd) (h DFLink.re) := by
  rfl

/-- S-R link secrecy capacity in Case I (degenerates to channel capacity since E does not overhear
S). -/
noncomputable def secrecyCapacitySR1 (γR : ℝ) (h : DFLink → ℂ) : ℝ :=
  channelCapacity γR (h DFLink.sr)

/-- Definitional unfolding of `secrecyCapacitySR1`. -/
theorem secrecyCapacitySR1_def (γR : ℝ) (h : DFLink → ℂ) :
    secrecyCapacitySR1 γR h = channelCapacity γR (h DFLink.sr) := by
  rfl

/-- End-to-end secrecy capacity of the DF relay channel under Case I. -/
noncomputable def secrecyCapacityI (γD γR γE : ℝ) (h : DFLink → ℂ) : ℝ :=
  max (min (secrecyCapacityRD1 γD γE h) (secrecyCapacitySR1 γR h)) 0

/-- Definitional unfolding of `secrecyCapacityI`. -/
theorem secrecyCapacityI_def (γD γR γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacityI γD γR γE h =
      max (min (secrecyCapacityRD1 γD γE h) (secrecyCapacitySR1 γR h)) 0 := by
  rfl

/-- When `0 ≤ γR`, `secrecyCapacityI` simplifies to `min secrecyCapacityRD1 secrecyCapacitySR1`. -/
theorem secrecyCapacityI_eq_min {γD γR γE : ℝ} (hγR : 0 ≤ γR) (h : DFLink → ℂ) :
    secrecyCapacityI γD γR γE h =
      min (secrecyCapacityRD1 γD γE h) (secrecyCapacitySR1 γR h) := by
  rw [secrecyCapacityI_def, max_eq_left]
  exact le_min (linkSecrecyCapacity_nonneg γD γE _ _) (channelCapacity_nonneg hγR _)

/-- Conventional (inexact) Case I secrecy capacity expression from prior literature. -/
noncomputable def conventionalCapacityI (γD γR γE : ℝ) (h : DFLink → ℂ) : ℝ :=
  max (Real.logb 2
    ((1 + min (γD * ‖h DFLink.rd‖ ^ 2) (γR * ‖h DFLink.sr‖ ^ 2)) /
      (1 + γE * ‖h DFLink.re‖ ^ 2))) 0

/-- Definitional unfolding of `conventionalCapacityI`. -/
theorem conventionalCapacityI_def (γD γR γE : ℝ) (h : DFLink → ℂ) :
    conventionalCapacityI γD γR γE h =
      max (Real.logb 2
        ((1 + min (γD * ‖h DFLink.rd‖ ^ 2) (γR * ‖h DFLink.sr‖ ^ 2)) /
          (1 + γE * ‖h DFLink.re‖ ^ 2))) 0 := by
  rfl

private lemma max_min_max_zero (a b : ℝ) : max (min (max a 0) b) 0 = max (min a b) 0 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    have hmin : min a b ≤ 0 := (min_le_left a b).trans ha
    rw [max_eq_right hmin]
    rcases le_total b 0 with hb | hb
    · rw [min_eq_right hb, max_eq_right hb]
    · rw [min_eq_left hb, max_self]
  · rw [max_eq_left ha]

/-- Under `0 ≤ γD`, `0 ≤ γR`, and `0 ≤ γE`, `conventionalCapacityI` equals
`max (min secrecyCapacityRD1 (log₂((1 + γR ‖h .sr‖²)/(1 + γE ‖h .re‖²)))) 0`. -/
theorem conventionalCapacityI_eq_min {γD γR γE : ℝ} (hD : 0 ≤ γD) (hR : 0 ≤ γR) (hE : 0 ≤ γE)
    (h : DFLink → ℂ) :
    conventionalCapacityI γD γR γE h =
      max (min (secrecyCapacityRD1 γD γE h)
        (Real.logb 2 ((1 + γR * ‖h DFLink.sr‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2)))) 0 := by
  rw [conventionalCapacityI_def, secrecyCapacityRD1_def, linkSecrecyCapacity_def]
  have hden : 0 < 1 + γE * ‖h DFLink.re‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hE (sq_nonneg _))
  have h1 : 0 < (1 + γD * ‖h DFLink.rd‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2) :=
    div_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hD (sq_nonneg _))) hden
  have h2 : 0 < (1 + γR * ‖h DFLink.sr‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2) :=
    div_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hR (sq_nonneg _))) hden
  have hmin : (1 + min (γD * ‖h DFLink.rd‖ ^ 2) (γR * ‖h DFLink.sr‖ ^ 2)) /
        (1 + γE * ‖h DFLink.re‖ ^ 2) =
      min ((1 + γD * ‖h DFLink.rd‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2))
        ((1 + γR * ‖h DFLink.sr‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2)) := by
    rw [← min_add_add_left, min_div_div_right hden.le]
  rw [hmin]
  have hlog : Real.logb 2 (min ((1 + γD * ‖h DFLink.rd‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2))
        ((1 + γR * ‖h DFLink.sr‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2))) =
      min (Real.logb 2 ((1 + γD * ‖h DFLink.rd‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2)))
        (Real.logb 2 ((1 + γR * ‖h DFLink.sr‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2))) := by
    rcases le_total ((1 + γD * ‖h DFLink.rd‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2))
        ((1 + γR * ‖h DFLink.sr‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2)) with hle | hle
    · rw [min_eq_left hle, min_eq_left (Real.logb_le_logb_of_le one_lt_two h1 hle)]
    · rw [min_eq_right hle, min_eq_right (Real.logb_le_logb_of_le one_lt_two h2 hle)]
  rw [hlog, max_min_max_zero]

/-- Proof that the exact Case I secrecy capacity `secrecyCapacityI` strictly differs from the
conventional expression `conventionalCapacityI` whenever `0 < γD`, `0 < γR`, and `0 < γE`. -/
theorem secrecyCapacityI_ne_conventionalCapacityI {γD γR γE : ℝ}
    (hD : 0 < γD) (hR : 0 < γR) (hE : 0 < γE) :
    ∃ h : DFLink → ℂ, secrecyCapacityI γD γR γE h ≠ conventionalCapacityI γD γR γE h := by
  let h : DFLink → ℂ := fun l ↦ match l with
    | .sr => (Real.sqrt (1 / γR) : ℝ)
    | .rd => (Real.sqrt (3 / γD) : ℝ)
    | .se => 0
    | .re => (Real.sqrt (1 / γE) : ℝ)
  refine ⟨h, ?_⟩
  have hsr : γR * ‖h DFLink.sr‖ ^ 2 = 1 := by
    simp only [h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_pos one_pos hR).le]
    field_simp [hR.ne']
  have hrd : γD * ‖h DFLink.rd‖ ^ 2 = 3 := by
    simp only [h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sq_sqrt (div_pos (by positivity) hD).le]
    field_simp [hD.ne']
  have hre : γE * ‖h DFLink.re‖ ^ 2 = 1 := by
    simp only [h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_pos one_pos hE).le]
    field_simp [hE.ne']
  rw [secrecyCapacityI_eq_min hR.le, secrecyCapacityRD1_def, secrecyCapacitySR1_def,
    linkSecrecyCapacity_def, channelCapacity_def, conventionalCapacityI_def, hsr, hrd, hre]
  norm_num [Real.logb_self_eq_one one_lt_two]

/-! ### Case II: Eavesdropper overhears Source (S) only -/

/-- S-R link secrecy capacity in Case II. -/
noncomputable def secrecyCapacitySR2 (γR γE : ℝ) (h : DFLink → ℂ) : ℝ :=
  linkSecrecyCapacity γR γE (h DFLink.sr) (h DFLink.se)

/-- Definitional unfolding of `secrecyCapacitySR2`. -/
theorem secrecyCapacitySR2_def (γR γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacitySR2 γR γE h = linkSecrecyCapacity γR γE (h DFLink.sr) (h DFLink.se) := by
  rfl

/-- R-D link secrecy capacity in Case II (degenerates to channel capacity since E does not overhear
R). -/
noncomputable def secrecyCapacityRD2 (γD : ℝ) (h : DFLink → ℂ) : ℝ :=
  channelCapacity γD (h DFLink.rd)

/-- Definitional unfolding of `secrecyCapacityRD2`. -/
theorem secrecyCapacityRD2_def (γD : ℝ) (h : DFLink → ℂ) :
    secrecyCapacityRD2 γD h = channelCapacity γD (h DFLink.rd) := by
  rfl

/-- End-to-end secrecy capacity of the DF relay channel under Case II. -/
noncomputable def secrecyCapacityII (γD γR γE : ℝ) (h : DFLink → ℂ) : ℝ :=
  max (min (secrecyCapacitySR2 γR γE h) (secrecyCapacityRD2 γD h)) 0

/-- Definitional unfolding of `secrecyCapacityII`. -/
theorem secrecyCapacityII_def (γD γR γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacityII γD γR γE h =
      max (min (secrecyCapacitySR2 γR γE h) (secrecyCapacityRD2 γD h)) 0 := by
  rfl

/-- `secrecyCapacityII` equals
`max (min (log₂((1 + γR |h_{S,R}|²)/(1 + γE |h_{S,E}|²))) (channelCapacity γD h_{R,D})) 0`. -/
theorem secrecyCapacityII_eq_unclipped (γD γR γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacityII γD γR γE h =
      max (min (Real.logb 2 ((1 + γR * ‖h DFLink.sr‖ ^ 2) / (1 + γE * ‖h DFLink.se‖ ^ 2)))
        (channelCapacity γD (h DFLink.rd))) 0 := by
  rw [secrecyCapacityII_def, secrecyCapacitySR2_def, linkSecrecyCapacity_def,
    secrecyCapacityRD2_def]
  exact max_min_max_zero _ _

/-- When `0 ≤ γD`, `secrecyCapacityII` simplifies to `min secrecyCapacitySR2 secrecyCapacityRD2`. -/
theorem secrecyCapacityII_eq_min {γD γR γE : ℝ} (hγD : 0 ≤ γD) (h : DFLink → ℂ) :
    secrecyCapacityII γD γR γE h =
      min (secrecyCapacitySR2 γR γE h) (secrecyCapacityRD2 γD h) := by
  rw [secrecyCapacityII_def, max_eq_left]
  exact le_min (linkSecrecyCapacity_nonneg γR γE _ _) (channelCapacity_nonneg hγD _)

/-! ### Case III: Eavesdropper overhears both Source (S) and Relay (R) -/

/-- S-R link secrecy capacity in Case III. -/
noncomputable def secrecyCapacitySR3 (γR γE : ℝ) (h : DFLink → ℂ) : ℝ :=
  linkSecrecyCapacity γR γE (h DFLink.sr) (h DFLink.se)

/-- Definitional unfolding of `secrecyCapacitySR3`. -/
theorem secrecyCapacitySR3_def (γR γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacitySR3 γR γE h = linkSecrecyCapacity γR γE (h DFLink.sr) (h DFLink.se) := by
  rfl

/-- R-D link secrecy capacity in Case III. -/
noncomputable def secrecyCapacityRD3 (γD γE : ℝ) (h : DFLink → ℂ) : ℝ :=
  linkSecrecyCapacity γD γE (h DFLink.rd) (h DFLink.re)

/-- Definitional unfolding of `secrecyCapacityRD3`. -/
theorem secrecyCapacityRD3_def (γD γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacityRD3 γD γE h = linkSecrecyCapacity γD γE (h DFLink.rd) (h DFLink.re) := by
  rfl

/-- End-to-end secrecy capacity of the DF relay channel under Case III. -/
noncomputable def secrecyCapacityIII (γD γR γE : ℝ) (h : DFLink → ℂ) : ℝ :=
  max (min (secrecyCapacitySR3 γR γE h) (secrecyCapacityRD3 γD γE h)) 0

/-- Definitional unfolding of `secrecyCapacityIII`. -/
theorem secrecyCapacityIII_def (γD γR γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacityIII γD γR γE h =
      max (min (secrecyCapacitySR3 γR γE h) (secrecyCapacityRD3 γD γE h)) 0 := by
  rfl

/-- `secrecyCapacityIII` equals the minimum of the two clipped link secrecy capacities. -/
theorem secrecyCapacityIII_eq_min (γD γR γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacityIII γD γR γE h =
      min (secrecyCapacitySR3 γR γE h) (secrecyCapacityRD3 γD γE h) := by
  rw [secrecyCapacityIII_def, max_eq_left]
  exact le_min (linkSecrecyCapacity_nonneg γR γE _ _) (linkSecrecyCapacity_nonneg γD γE _ _)

/-- `secrecyCapacityIII` equals `max (min unclippedSR unclippedRD) 0`. -/
theorem secrecyCapacityIII_eq_unclipped (γD γR γE : ℝ) (h : DFLink → ℂ) :
    secrecyCapacityIII γD γR γE h =
      max (min
        (Real.logb 2 ((1 + γR * ‖h DFLink.sr‖ ^ 2) / (1 + γE * ‖h DFLink.se‖ ^ 2)))
        (Real.logb 2 ((1 + γD * ‖h DFLink.rd‖ ^ 2) / (1 + γE * ‖h DFLink.re‖ ^ 2)))) 0 := by
  rw [secrecyCapacityIII_def, secrecyCapacitySR3_def, secrecyCapacityRD3_def,
    linkSecrecyCapacity_def, linkSecrecyCapacity_def, max_min_max_zero, min_comm,
    max_min_max_zero, min_comm]

/-! ### Secrecy Outage Probabilities (Eq. (8)) -/

/-- Secrecy outage probability `Pr(R_1 < R)` for Case I. -/
noncomputable def sopI {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → DFLink → ℂ) (γD γR γE R : ℝ) : ℝ :=
  P.real {ω | secrecyCapacityI γD γR γE (h ω) < R}

/-- Definitional unfolding of `sopI`. -/
theorem sopI_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → DFLink → ℂ) (γD γR γE R : ℝ) :
    sopI P h γD γR γE R = P.real {ω | secrecyCapacityI γD γR γE (h ω) < R} := by
  rfl

/-- Secrecy outage probability `Pr(R_2 < R)` for Case II. -/
noncomputable def sopII {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → DFLink → ℂ) (γD γR γE R : ℝ) : ℝ :=
  P.real {ω | secrecyCapacityII γD γR γE (h ω) < R}

/-- Definitional unfolding of `sopII`. -/
theorem sopII_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → DFLink → ℂ) (γD γR γE R : ℝ) :
    sopII P h γD γR γE R = P.real {ω | secrecyCapacityII γD γR γE (h ω) < R} := by
  rfl

/-- Secrecy outage probability `Pr(R_3 < R)` for Case III. -/
noncomputable def sopIII {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → DFLink → ℂ) (γD γR γE R : ℝ) : ℝ :=
  P.real {ω | secrecyCapacityIII γD γR γE (h ω) < R}

/-- Definitional unfolding of `sopIII`. -/
theorem sopIII_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → DFLink → ℂ) (γD γR γE R : ℝ) :
    sopIII P h γD γR γE R = P.real {ω | secrecyCapacityIII γD γR γE (h ω) < R} := by
  rfl

/-! ### Rayleigh Fading Law and Link Independence -/

/-- Under the standard proper complex Gaussian Rayleigh fading model
`HasLaw h (properComplexGaussianMeasure 0 1) P`, each link's channel power gain `‖h ω l‖²`
follows the unit-rate exponential distribution `expMeasure 1`. -/
theorem hasLaw_normSq_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (l : DFLink) :
    HasLaw (fun ω ↦ ‖h ω l‖ ^ 2) (expMeasure 1) P := by
  have h1 := ProbabilityTheory.hasLaw_normSq_properComplexGaussian hh Matrix.PosSemidef.one l
    (by simp)
  simpa using h1

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P`, the four complex channel gains
`h · l` (`l ∈ DFLink`) are mutually independent. -/
theorem iIndepFun_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    iIndepFun (fun l ω ↦ h ω l) P := by
  let _ : IsProbabilityMeasure P := hh.isProbabilityMeasure
  let μ := multivariateGaussian
    (TauCeti.complexToRealEuclidean DFLink 0)
    (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix DFLink DFLink ℂ))
  have hS : (TauCeti.Probability.complexGaussianRealCovariance
      (1 : Matrix DFLink DFLink ℂ)).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2
      Matrix.PosSemidef.one
  let X : DFLink → Bool → Ω → ℝ := fun l b ω ↦ if b then (h ω l).re else (h ω l).im
  have hcoord : HasLaw (fun ω ↦ TauCeti.complexToRealEuclidean DFLink (h ω)) μ P :=
    hh.complexToRealEuclidean_properComplexGaussianMeasure
  have hgauss_X : HasGaussianLaw (fun ω l b ↦ X l b ω) P := by
    let L : EuclideanSpace ℝ (DFLink ⊕ DFLink) →L[ℝ] (DFLink → Bool → ℝ) :=
      { toFun := fun v l b ↦ if b then v (Sum.inl l) else v (Sum.inr l)
        map_add' := fun u v ↦ funext fun l ↦ funext fun b ↦ by cases b <;> rfl
        map_smul' := fun r v ↦ funext fun l ↦ funext fun b ↦ by cases b <;> rfl
        cont := continuous_pi fun l ↦ continuous_pi fun b ↦ by
          cases b <;> exact (EuclideanSpace.proj _).continuous }
    have hL : (fun ω l b ↦ X l b ω) = L ∘ fun ω ↦ TauCeti.complexToRealEuclidean DFLink (h ω) := by
      funext ω l b
      cases b <;> simp [X, L]
    rw [hL]
    exact hcoord.hasGaussianLaw.map L
  have hind_X : iIndepFun (fun l ω b ↦ X l b ω) P := by
    refine hgauss_X.iIndepFun_of_covariance_eval fun i j hij k l ↦ ?_
    have hcov_coord : ∀ a b : DFLink ⊕ DFLink,
        cov[fun ω ↦ TauCeti.complexToRealEuclidean DFLink (h ω) a,
          fun ω ↦ TauCeti.complexToRealEuclidean DFLink (h ω) b; P] =
          TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix DFLink DFLink ℂ) a b := by
      intro a b
      have hev := ProbabilityTheory.covariance_eval_multivariateGaussian
        (μ := TauCeti.complexToRealEuclidean DFLink 0) hS a b
      rw [← hcoord.covariance_comp (by fun_prop) (by fun_prop)] at hev
      exact hev
    cases k <;> cases l
    · simpa [X] using hcov_coord (Sum.inr i) (Sum.inr j) |>.trans (by simp [hij])
    · simpa [X] using hcov_coord (Sum.inr i) (Sum.inl j) |>.trans (by simp [hij])
    · simpa [X] using hcov_coord (Sum.inl i) (Sum.inr j) |>.trans (by simp [hij])
    · simpa [X] using hcov_coord (Sum.inl i) (Sum.inl j) |>.trans (by simp [hij])
  let reconstruct : DFLink → (Bool → ℝ) → ℂ := fun _ p ↦ (p true : ℂ) + (p false : ℂ) * Complex.I
  have hcomp : (fun l ω ↦ h ω l) = fun l ω ↦ reconstruct l (fun b ↦ X l b ω) := by
    funext l ω
    simp [reconstruct, X]
  rw [hcomp]
  exact hind_X.comp reconstruct fun l ↦
    (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply true)).add
      ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply false)).mul
        measurable_const)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P`, the four channel power gains
`‖h ω l‖²` (`l ∈ DFLink`) are mutually independent. -/
theorem iIndepFun_normSq_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    iIndepFun (fun l ω ↦ ‖h ω l‖ ^ 2) P :=
  (iIndepFun_rayleigh hh).comp (fun _ z ↦ ‖z‖ ^ 2)
    (fun _ ↦ continuous_norm.measurable.pow_const 2)

end Papers.arxiv_2207_04601
